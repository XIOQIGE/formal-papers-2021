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

public import Papers.arxiv_2112_14980.WordRAM.MergeSort

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.Perm.Basic

/-!
# Certified Order-Preserving Coordinate Rank Compression

## Main definitions

* `compressProg`: order-preserving coordinate compression of `keys[0..n)` into `{0, …, n - 1}`
  in `O(n · (log₂(n + 1) + 1))` Word-RAM operations and zero dynamic allocation.

## Main results

* `compressProg_spec`, `compressProg_realizesBounded`: exact rank bounds, equality preservation,
  strict `signedLt` preservation, framing, and `O(n log n)` cost.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Coordinate Rank Compression (`compressProg`) -/

/-- Arguments `(keys, ord, tmp, rank, n)` for order-preserving coordinate rank compression of
`keys[0..n)` into `rank[0..n) ⊆ {0, …, n - 1}`. -/
structure CompressArgs where
  /-- Input signed-encoded key array base address (length `n`). -/
  keys : ℕ
  /-- Scratch sorted-index array base address (length `n`). -/
  ord : ℕ
  /-- Scratch merge buffer base address (length `n`). -/
  tmp : ℕ
  /-- Output compressed-rank array base address (length `n`). -/
  rank : ℕ
  /-- Number of elements `n`. -/
  n : ℕ

/-- Word-encoding equivalence for `CompressArgs`. -/
@[expose] def CompressArgs.equiv : CompressArgs ≃ (((ℕ × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := ((((a.keys, a.ord), a.tmp), a.rank), a.n)
  invFun := fun ((((k, o), t), r), n) ↦ ⟨k, o, t, r, n⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding CompressArgs := .ofEquiv CompressArgs.equiv

private def assignRankStep (env : CompressArgs × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let i := env.2.1
  let curR := env.2.2.1
  let prevK := env.2.2.2
  let v ← Memory.read (env.1.ord + i)
  let k ← Memory.read (env.1.keys + v)
  if k = prevK then
    Memory.write (env.1.rank + v) curR
    pure (i + 1, (curR, k))
  else
    Memory.write (env.1.rank + v) (curR + 1)
    pure (i + 1, (curR + 1, k))

/-- Order-preserving coordinate compression of `args.keys[0..args.n)` into `args.rank[0..args.n)`
using `O(n · (log₂(n + 1) + 1))` Word-RAM operations and zero dynamic allocation. -/
def compressProg (args : CompressArgs) : Memory.Prog Unit := do
  initIotaProg ⟨args.ord, args.n⟩
  mergeSortProg ⟨args.keys, args.ord, args.tmp, args.n⟩
  if args.n = 0 then
    pure ()
  else
    let v0 ← Memory.read args.ord
    let k0 ← Memory.read (args.keys + v0)
    Memory.write (args.rank + v0) 0
    let _ ← iterate assignRankStep args (args.n - 1) (1, (0, k0))
    pure ()

/-- Entry preconditions for `compressProg`: bounds and pairwise disjointness of `keys`, `ord`,
`tmp`, and `rank`. -/
@[expose] def CompressValid (args : CompressArgs) (s : Memory.State) : Prop :=
  0 < s.frontier ∧
  args.keys + args.n ≤ s.frontier ∧
  args.ord + args.n ≤ s.frontier ∧
  args.tmp + args.n ≤ s.frontier ∧
  args.rank + args.n ≤ s.frontier ∧
  (args.keys + args.n ≤ args.ord ∨ args.ord + args.n ≤ args.keys) ∧
  (args.keys + args.n ≤ args.tmp ∨ args.tmp + args.n ≤ args.keys) ∧
  (args.keys + args.n ≤ args.rank ∨ args.rank + args.n ≤ args.keys) ∧
  (args.ord + args.n ≤ args.tmp ∨ args.tmp + args.n ≤ args.ord) ∧
  (args.ord + args.n ≤ args.rank ∨ args.rank + args.n ≤ args.ord) ∧
  (args.tmp + args.n ≤ args.rank ∨ args.rank + args.n ≤ args.tmp)

theorem CompressValid.of_bounds {args : CompressArgs} {s : Memory.State}
    (h1 : 0 < s.frontier) (h2 : args.keys + args.n ≤ s.frontier)
    (h3 : args.ord + args.n ≤ s.frontier) (h4 : args.tmp + args.n ≤ s.frontier)
    (h5 : args.rank + args.n ≤ s.frontier)
    (h6 : args.keys + args.n ≤ args.ord ∨ args.ord + args.n ≤ args.keys)
    (h7 : args.keys + args.n ≤ args.tmp ∨ args.tmp + args.n ≤ args.keys)
    (h8 : args.keys + args.n ≤ args.rank ∨ args.rank + args.n ≤ args.keys)
    (h9 : args.ord + args.n ≤ args.tmp ∨ args.tmp + args.n ≤ args.ord)
    (h10 : args.ord + args.n ≤ args.rank ∨ args.rank + args.n ≤ args.ord)
    (h11 : args.tmp + args.n ≤ args.rank ∨ args.rank + args.n ≤ args.tmp) :
    CompressValid args s :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

private theorem perm_iota_props {mem : ℕ → ℕ} {base n : ℕ}
    (hperm : List.Perm (memSlice mem base 0 n) (List.ofFn (fun i : Fin n ↦ i.1))) :
    (∀ i < n, mem (base + i) < n) ∧
    (∀ i < n, ∀ j < n, mem (base + i) = mem (base + j) → i = j) ∧
    (∀ v < n, ∃ i < n, mem (base + i) = v) := by
  have hnodup_iota : (List.ofFn (fun i : Fin n ↦ i.1)).Nodup :=
    List.nodup_ofFn_ofInjective (fun _ _ h ↦ Fin.ext h)
  have hnodup : (memSlice mem base 0 n).Nodup := hperm.nodup_iff.mpr hnodup_iota
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hmem : mem (base + i) ∈ List.ofFn (fun k : Fin n ↦ k.1) :=
      hperm.subset (memSlice_mem (Nat.zero_le _) hi)
    rw [List.mem_ofFn] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [← hk]
    exact k.2
  · intro i hi j hj heq
    have h1 : (memSlice mem base 0 n)[i]'(by rw [memSlice_length]; omega) = mem (base + i) := by
      simpa using memSlice_getElem mem base 0 n i (by omega)
    have h2 : (memSlice mem base 0 n)[j]'(by rw [memSlice_length]; omega) = mem (base + j) := by
      simpa using memSlice_getElem mem base 0 n j (by omega)
    exact (List.Nodup.getElem_inj_iff hnodup).mp (by rw [h1, h2, heq])
  · intro v hv
    have hmem : v ∈ memSlice mem base 0 n :=
      hperm.symm.subset (by rw [List.mem_ofFn]; exact ⟨⟨v, hv⟩, rfl⟩)
    obtain ⟨i, _, hi, hieq⟩ := exists_of_mem_memSlice hmem
    exact ⟨i, hi, hieq⟩

private theorem compress_phase12 {w : ℕ} (args : CompressArgs) {s : Memory.State}
    (hv : CompressValid args s) (hwf : Memory.WellFormed w s) (hn_fit : Fits w args.n) :
    let s₁ := (Memory.spec 0).clientState s (initIotaProg ⟨args.ord, args.n⟩)
    let s₂ := (Memory.spec 0).clientState s₁ (mergeSortProg ⟨args.keys, args.ord, args.tmp, args.n⟩)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (initIotaProg ⟨args.ord, args.n⟩)) ∧
    MergeSortValid ⟨args.keys, args.ord, args.tmp, args.n⟩ s₁ ∧
    (Memory.spec w).ValidHistory s₁
      ((Memory.spec w).clientHistory s₁ (mergeSortProg ⟨args.keys, args.ord, args.tmp, args.n⟩)) ∧
    ModifiesThreeRanges args.ord args.n args.tmp args.n args.rank args.n s s₂ ∧
    (∀ i < args.n, s₂.mem (args.ord + i) < args.n) ∧
    (∀ i < args.n, ∀ j < args.n, s₂.mem (args.ord + i) = s₂.mem (args.ord + j) → i = j) ∧
    (∀ v < args.n, ∃ i < args.n, s₂.mem (args.ord + i) = v) ∧
    (∀ v < args.n, s₂.mem (args.keys + v) = s.mem (args.keys + v)) ∧
    (∀ p q, p < q → q < args.n →
      signedLe (s.mem (args.keys + s₂.mem (args.ord + p)))
        (s.mem (args.keys + s₂.mem (args.ord + q)))) ∧
    memoryCost (initIotaProg ⟨args.ord, args.n⟩) s ≤ args.n ∧
    memoryCost (mergeSortProg ⟨args.keys, args.ord, args.tmp, args.n⟩) s₁ ≤
      (Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) := by
  obtain ⟨hfr0, hk_fr, ho_fr, ht_fr, hr_fr, hko, hkt, hkr, hot, hor, htr⟩ := hv
  obtain ⟨hv1, hmod1, hiota1, hc1⟩ := initIotaProg_spec (w := w) ⟨args.ord, args.n⟩ ho_fr hn_fit
  dsimp only at hmod1 hiota1 hc1
  let s₁ := (Memory.spec 0).clientState s (initIotaProg ⟨args.ord, args.n⟩)
  have hwf1 : Memory.WellFormed w s₁ := wellFormed_clientState _ hwf hv1
  have hmsv : MergeSortValid ⟨args.keys, args.ord, args.tmp, args.n⟩ s₁ := by
    refine ⟨by rw [hmod1.1]; exact hfr0,
      by rw [hmod1.1]; exact ho_fr,
      by rw [hmod1.1]; exact ht_fr, hot, ?_, ?_, ?_⟩
    · intro i hi; dsimp only at hi ⊢; rw [hiota1 i hi, hmod1.1]; omega
    · intro i hi; dsimp only at hi ⊢; rw [hiota1 i hi]
      rcases hko with h | h <;> [left; right] <;> omega
    · intro i hi; dsimp only at hi ⊢; rw [hiota1 i hi]
      rcases hkt with h | h <;> [left; right] <;> omega
  obtain ⟨hv2, hmod2, hperm2, hsort2, hc2⟩ :=
    mergeSortProg_spec (w := w) ⟨args.keys, args.ord, args.tmp, args.n⟩ hmsv hwf1
  dsimp only at hmod2 hperm2 hsort2 hc2
  let s₂ := (Memory.spec 0).clientState s₁ (mergeSortProg ⟨args.keys, args.ord, args.tmp, args.n⟩)
  have hmod12 : ModifiesThreeRanges args.ord args.n args.tmp args.n args.rank args.n s s₂ :=
    hmod1.toThreeFirst.trans ⟨hmod2.1, fun a h1 h2 _ ↦ hmod2.2 a h1 h2⟩
  have hslice_s1 : memSlice s₁.mem args.ord 0 args.n = List.ofFn (fun i : Fin args.n ↦ i.1) := by
    apply List.ext_getElem (by simp [memSlice_length])
    intro k hk1 _
    rw [memSlice_length] at hk1
    rw [memSlice_getElem _ _ _ _ _ hk1, Nat.zero_add, List.getElem_ofFn]
    exact hiota1 k (by omega)
  rw [hslice_s1] at hperm2
  obtain ⟨hord_lt, hord_inj, hord_surj⟩ := perm_iota_props hperm2
  have hkey_s1 : ∀ v < args.n, s₁.mem (args.keys + v) = s.mem (args.keys + v) :=
    fun v hv ↦ hmod1.2 _ (by omega)
  have hkey_s2 : ∀ v < args.n, s₂.mem (args.keys + v) = s.mem (args.keys + v) :=
    fun v hv ↦ hmod12.2 _ (by omega) (by omega) (by omega)
  have hsort_s : ∀ p q, p < q → q < args.n →
      signedLe (s.mem (args.keys + s₂.mem (args.ord + p)))
        (s.mem (args.keys + s₂.mem (args.ord + q))) := by
    intro p q hpq hq
    have hp_lt := hord_lt p (by omega)
    have hq_lt := hord_lt q hq
    rw [← hkey_s1 _ hp_lt, ← hkey_s1 _ hq_lt]
    exact hsort2 p q hpq hq
  exact ⟨hv1, hmsv, hv2, hmod12, hord_lt, hord_inj, hord_surj, hkey_s2, hsort_s, hc1, hc2⟩

private theorem assignRankLoop_spec {w : ℕ} (args : CompressArgs) {s s₂ : Memory.State}
    (hv : CompressValid args s) (hn_fit : Fits w args.n)
    (hfr2 : s₂.frontier = s.frontier)
    (hord_lt : ∀ i < args.n, s₂.mem (args.ord + i) < args.n)
    (hord_inj : ∀ i < args.n, ∀ j < args.n, s₂.mem (args.ord + i) = s₂.mem (args.ord + j) → i = j)
    (hkey_s2 : ∀ v < args.n, s₂.mem (args.keys + v) = s.mem (args.keys + v))
    (hsort_s : ∀ p q, p < q → q < args.n →
      signedLe (s.mem (args.keys + s₂.mem (args.ord + p)))
        (s.mem (args.keys + s₂.mem (args.ord + q)))) :
    ∀ k i₀ curR t,
      1 ≤ i₀ → i₀ + k = args.n → curR < i₀ →
      ModifiesRange args.rank args.n s₂ t →
      (∀ p < i₀, t.mem (args.rank + s₂.mem (args.ord + p)) ≤ curR) →
      t.mem (args.rank + s₂.mem (args.ord + (i₀ - 1))) = curR →
      (∀ p q, p < q → q < i₀ →
        (t.mem (args.rank + s₂.mem (args.ord + p)) =
          t.mem (args.rank + s₂.mem (args.ord + q)) ↔
          s.mem (args.keys + s₂.mem (args.ord + p)) =
            s.mem (args.keys + s₂.mem (args.ord + q))) ∧
        (t.mem (args.rank + s₂.mem (args.ord + p)) <
          t.mem (args.rank + s₂.mem (args.ord + q)) ↔
          signedLt (s.mem (args.keys + s₂.mem (args.ord + p)))
            (s.mem (args.keys + s₂.mem (args.ord + q))))) →
      let prevK := s.mem (args.keys + s₂.mem (args.ord + (i₀ - 1)))
      let t' := (Memory.spec 0).clientState t (iterate assignRankStep args k (i₀, (curR, prevK)))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate assignRankStep args k (i₀, (curR, prevK)))) ∧
      ModifiesRange args.rank args.n s₂ t' ∧
      (∀ p < args.n, t'.mem (args.rank + s₂.mem (args.ord + p)) < args.n) ∧
      (∀ p q, p < q → q < args.n →
        (t'.mem (args.rank + s₂.mem (args.ord + p)) =
          t'.mem (args.rank + s₂.mem (args.ord + q)) ↔
          s.mem (args.keys + s₂.mem (args.ord + p)) =
            s.mem (args.keys + s₂.mem (args.ord + q))) ∧
        (t'.mem (args.rank + s₂.mem (args.ord + p)) <
          t'.mem (args.rank + s₂.mem (args.ord + q)) ↔
          signedLt (s.mem (args.keys + s₂.mem (args.ord + p)))
            (s.mem (args.keys + s₂.mem (args.ord + q))))) ∧
      memoryCost (iterate assignRankStep args k (i₀, (curR, prevK))) t ≤ 3 * k := by
  obtain ⟨_, hk_fr, ho_fr, _, hr_fr, _, _, hkr, _, hor, _⟩ := hv
  intro k
  induction k with
  | zero =>
    intro i₀ curR t _ hik hcr hmod hle _ hord_rel
    have hi_eq : i₀ = args.n := by omega
    subst hi_eq
    refine ⟨validHistory_pure w t _, hmod, fun p hp ↦ lt_of_le_of_lt (hle p hp) hcr, hord_rel,
      by simp [iterate]⟩
  | succ k ih =>
    intro i₀ curR t hi1 hik hcr hmod hle hlast hord_rel
    have hi₀ : i₀ < args.n := by omega
    let prevK := s.mem (args.keys + s₂.mem (args.ord + (i₀ - 1)))
    let v := s₂.mem (args.ord + i₀)
    have hv_lt : v < args.n := hord_lt i₀ hi₀
    have hv_t : t.mem (args.ord + i₀) = v := hmod.2 _ (by omega)
    have hk_t : t.mem (args.keys + v) = s.mem (args.keys + v) := by
      rw [hmod.2 _ (by omega)]; exact hkey_s2 v hv_lt
    let kVal := s.mem (args.keys + v)
    let r' := if kVal = prevK then curR else curR + 1
    have hr'_lt : r' < i₀ + 1 := by dsimp only [r']; split_ifs <;> omega
    let t₁ : Memory.State := ⟨Function.update t.mem (args.rank + v) r', t.frontier⟩
    have hstep_val : (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (assignRankStep (args, (i₀, (curR, prevK))))) := by
      unfold assignRankStep; dsimp only
      refine validHistory_read_bind (by rw [hmod.1, hfr2]; omega) ?_
      rw [hv_t]
      refine validHistory_read_bind (by rw [hmod.1, hfr2]; omega) ?_
      rw [hk_t]
      split_ifs with heqk
      · exact validHistory_write_bind (by rw [hmod.1, hfr2]; omega)
          (hn_fit.of_le (by omega)) (validHistory_pure w _ _)
      · exact validHistory_write_bind (by rw [hmod.1, hfr2]; omega)
          (hn_fit.of_le (by omega)) (validHistory_pure w _ _)
    have hstep_st : (Memory.spec 0).clientState t
        (assignRankStep (args, (i₀, (curR, prevK)))) = t₁ := by
      unfold assignRankStep; dsimp only
      rw [clientState_bind_read, hv_t, clientState_bind_read, hk_t]
      by_cases heqk : kVal = prevK
      · simp only [kVal] at heqk; simp only [heqk, ↓reduceIte]
        rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
        simp [t₁, r', kVal, heqk]
      · simp only [kVal] at heqk; simp only [heqk, ↓reduceIte]
        rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
        simp [t₁, r', kVal, heqk]
    have hstep_res : (Memory.spec 0).clientResult t
        (assignRankStep (args, (i₀, (curR, prevK)))) = (i₀ + 1, (r', kVal)) := by
      unfold assignRankStep; dsimp only
      rw [clientResult_bind_read, hv_t, clientResult_bind_read, hk_t]
      by_cases heqk : kVal = prevK
      · simp only [kVal] at heqk; simp only [heqk, ↓reduceIte]
        rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
        simp [r', kVal, heqk]
      · simp only [kVal] at heqk; simp only [heqk, ↓reduceIte]
        rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
        simp [r', kVal, heqk]
    have hmod1' : ModifiesRange args.rank args.n s₂ t₁ :=
      hmod.trans (ModifiesRange.write (by omega) (by omega))
    have hne_prev : ∀ p < i₀, s₂.mem (args.ord + p) ≠ v := by
      intro p hp heq; have := hord_inj p (by omega) i₀ hi₀ heq; omega
    have hle1 : ∀ p < i₀ + 1, t₁.mem (args.rank + s₂.mem (args.ord + p)) ≤ r' := by
      intro p hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
      · have hne : args.rank + s₂.mem (args.ord + p) ≠ args.rank + v := by
          have := hne_prev p hlt; omega
        simp only [t₁, Function.update_of_ne hne]
        have := hle p hlt
        dsimp only [r']; split_ifs <;> omega
      · simp only [t₁, v, Function.update_self]; exact le_rfl
    have hlast1 : t₁.mem (args.rank + s₂.mem (args.ord + (i₀ + 1 - 1))) = r' := by
      have : i₀ + 1 - 1 = i₀ := by omega
      rw [this]; simp [t₁, v]
    have hord_rel1 : ∀ p q, p < q → q < i₀ + 1 →
        (t₁.mem (args.rank + s₂.mem (args.ord + p)) =
          t₁.mem (args.rank + s₂.mem (args.ord + q)) ↔
          s.mem (args.keys + s₂.mem (args.ord + p)) =
            s.mem (args.keys + s₂.mem (args.ord + q))) ∧
        (t₁.mem (args.rank + s₂.mem (args.ord + p)) <
          t₁.mem (args.rank + s₂.mem (args.ord + q)) ↔
          signedLt (s.mem (args.keys + s₂.mem (args.ord + p)))
            (s.mem (args.keys + s₂.mem (args.ord + q)))) := by
      intro p q hpq hq
      have hp_lt : p < i₀ := by omega
      have hnep : args.rank + s₂.mem (args.ord + p) ≠ args.rank + v := by
        have := hne_prev p hp_lt; omega
      simp only [t₁, Function.update_of_ne hnep]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq_lt | hq_eq
      · have hneq : args.rank + s₂.mem (args.ord + q) ≠ args.rank + v := by
          have := hne_prev q hq_lt; omega
        simp only [Function.update_of_ne hneq]
        exact hord_rel p q hpq hq_lt
      · rw [hq_eq]
        simp only [v, Function.update_self]
        have hle_p_prev : signedLe (s.mem (args.keys + s₂.mem (args.ord + p))) prevK := by
          rcases eq_or_lt_of_le (show p ≤ i₀ - 1 by omega) with rfl | hlt
          · exact signedLe_refl _
          · exact hsort_s p (i₀ - 1) hlt (by omega)
        have hle_prev_q : signedLe prevK kVal := hsort_s (i₀ - 1) i₀ (by omega) hi₀
        have hrp_le : t.mem (args.rank + s₂.mem (args.ord + p)) ≤ curR := hle p hp_lt
        by_cases heqk : kVal = prevK
        · have hr'_eq : r' = curR := by dsimp only [r']; simp [heqk]
          rw [hr'_eq]
          have hkey_eq_iff : s.mem (args.keys + s₂.mem (args.ord + p)) = prevK ↔
              t.mem (args.rank + s₂.mem (args.ord + p)) = curR := by
            rcases eq_or_lt_of_le (show p ≤ i₀ - 1 by omega) with rfl | hlt
            · simp [prevK, hlast]
            · rw [← hlast]; exact (hord_rel p (i₀ - 1) hlt (by omega)).1.symm
          constructor
          · rw [← hkey_eq_iff]; change _ ↔ _ = kVal; rw [heqk]
          · constructor
            · intro hlt_r
              have hne_k : s.mem (args.keys + s₂.mem (args.ord + p)) ≠ prevK :=
                fun h ↦ by have := hkey_eq_iff.mp h; omega
              exact ⟨signedLe_trans hle_p_prev hle_prev_q,
                by change _ ≠ kVal; rw [heqk]; exact hne_k⟩
            · intro ⟨_, hne_k⟩
              have hne_r : t.mem (args.rank + s₂.mem (args.ord + p)) ≠ curR :=
                fun h ↦ hne_k (by change _ = kVal; rw [heqk]; exact hkey_eq_iff.mpr h)
              omega
        · have hr'_eq : r' = curR + 1 := by dsimp only [r']; simp [heqk]
          rw [hr'_eq]
          have hne_pk : s.mem (args.keys + s₂.mem (args.ord + p)) ≠ kVal := by
            intro heq_pk
            have hle_q_prev : signedLe kVal prevK := by rw [← heq_pk]; exact hle_p_prev
            exact heqk (signedLe_antisymm hle_q_prev hle_prev_q)
          constructor
          · constructor
            · intro h; omega
            · intro h; exact (hne_pk h).elim
          · constructor
            · intro _; exact ⟨signedLe_trans hle_p_prev hle_prev_q, hne_pk⟩
            · intro _; omega
    have hprev_eq : s.mem (args.keys + s₂.mem (args.ord + (i₀ + 1 - 1))) = kVal := by
      have : i₀ + 1 - 1 = i₀ := by omega
      rw [this]
    obtain ⟨hv2, hm2, hlt2, hrel2, hc2⟩ :=
      ih (i₀ + 1) r' t₁ (by omega) (by omega) hr'_lt hmod1' hle1 hlast1 hord_rel1
    rw [hprev_eq] at hv2 hm2 hlt2 hrel2 hc2
    refine ⟨(validHistory_bind w _ _ t).mpr
        ⟨hstep_val, by
          rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
      by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
      by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hlt2,
      by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hrel2, ?_⟩
    rw [show iterate assignRankStep args (k + 1) (i₀, (curR, prevK)) =
        (assignRankStep (args, (i₀, (curR, prevK)))).bind (iterate assignRankStep args k)
        from rfl,
      memoryCost_bind, hstep_res, hstep_st]
    have hcw : memoryCost (assignRankStep (args, (i₀, (curR, prevK)))) t = 3 := by
      unfold assignRankStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hv_t,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hk_t]
      split_ifs <;> rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
    omega

/-- Exact order-preserving specification, framing, and `O(n log n)` cost of `compressProg`. -/
theorem compressProg_spec {w : ℕ} (args : CompressArgs) {s : Memory.State}
    (hv : CompressValid args s) (hwf : Memory.WellFormed w s) (hn_fit : Fits w args.n) :
    let s' := (Memory.spec 0).clientState s (compressProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (compressProg args)) ∧
    ModifiesThreeRanges args.ord args.n args.tmp args.n args.rank args.n s s' ∧
    (∀ i < args.n, s'.mem (args.rank + i) < args.n) ∧
    (∀ i < args.n, ∀ j < args.n,
      s'.mem (args.rank + i) = s'.mem (args.rank + j) ↔
        s.mem (args.keys + i) = s.mem (args.keys + j)) ∧
    (∀ i < args.n, ∀ j < args.n,
      s'.mem (args.rank + i) < s'.mem (args.rank + j) ↔
        signedLt (s.mem (args.keys + i)) (s.mem (args.keys + j))) ∧
    memoryCost (compressProg args) s ≤
      (Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) + 4 * args.n + 3 := by
  obtain ⟨hv1, _, hv2, hmod12, hord_lt, hord_inj, hord_surj, hkey_s2, hsort_s, hc1, hc2⟩ :=
    compress_phase12 args hv hwf hn_fit
  have ⟨_, hk_fr, ho_fr, _, hr_fr, _, _, _, _, _, _⟩ := hv
  let s₁ := (Memory.spec 0).clientState s (initIotaProg ⟨args.ord, args.n⟩)
  let s₂ := (Memory.spec 0).clientState s₁ (mergeSortProg ⟨args.keys, args.ord, args.tmp, args.n⟩)
  by_cases hn0 : args.n = 0
  · have hprog0 : compressProg args = (do
        initIotaProg ⟨args.ord, args.n⟩
        mergeSortProg ⟨args.keys, args.ord, args.tmp, args.n⟩
        pure ()) := by
      unfold compressProg
      congr 1; funext _; congr 1; funext _
      simp [hn0]
    have hv_all : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (compressProg args)) := by
      rw [hprog0]
      refine validHistory_bind_step hv1 ?_
      rw [clientState_width]
      exact validHistory_bind_step hv2 (validHistory_pure w _ _)
    have hst_all : (Memory.spec 0).clientState s (compressProg args) = s₂ := by
      rw [hprog0, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_pure]
    have hcost_0 : memoryCost (compressProg args) s ≤
        (Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) + 4 * args.n + 3 := by
      rw [hprog0, memoryCost_bind', memoryCost_bind', memoryCost_pure]
      omega
    refine ⟨hv_all, by rw [hst_all]; exact hmod12,
      fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, hcost_0⟩
  · have hv0_lt : s₂.mem args.ord < args.n := by simpa using hord_lt 0 (by omega)
    have hk0_eq : s₂.mem (args.keys + s₂.mem args.ord) = s.mem (args.keys + s₂.mem args.ord) :=
      hkey_s2 _ hv0_lt
    let s₃ : Memory.State := ⟨Function.update s₂.mem (args.rank + s₂.mem args.ord) 0, s₂.frontier⟩
    have hmod_s3 : ModifiesRange args.rank args.n s₂ s₃ :=
      ModifiesRange.write (by omega) (by omega)
    obtain ⟨hv_as, hmod_as, hlt_as, hrel_as, hc_as⟩ :=
      assignRankLoop_spec args hv hn_fit hmod12.1 hord_lt hord_inj hkey_s2 hsort_s
        (args.n - 1) 1 0 s₃ le_rfl (by omega) Nat.zero_lt_one hmod_s3
        (fun p hp ↦ by
          have hp0 : p = 0 := by omega
          subst hp0; simp [s₃, s₂, s₁])
        (by simp [s₃, s₂, s₁]) (fun _ _ h1 h2 ↦ by omega)
    have hprev0 : s.mem (args.keys + s₂.mem (args.ord + (1 - 1))) =
        s.mem (args.keys + s₂.mem args.ord) := by simp
    rw [hprev0] at hv_as hmod_as hlt_as hrel_as hc_as
    have hv_all : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (compressProg args)) := by
      unfold compressProg
      refine validHistory_bind_step hv1 ?_
      rw [clientState_width]
      refine validHistory_bind_step hv2 ?_
      rw [clientState_width]
      simp only [hn0, ↓reduceIte]
      dsimp only [s₂, s₁] at hv0_lt
      refine validHistory_read_bind (by rw [hmod12.1]; omega) ?_
      refine validHistory_read_bind (by rw [hmod12.1]; omega) ?_
      rw [hk0_eq]
      refine validHistory_write_bind (by rw [hmod12.1]; omega) (fits_zero w) ?_
      exact validHistory_bind_step hv_as (validHistory_pure w _ _)
    let s_final := (Memory.spec 0).clientState s₃
      (iterate assignRankStep args (args.n - 1) (1, (0, s.mem (args.keys + s₂.mem args.ord))))
    have hst_all : (Memory.spec 0).clientState s (compressProg args) = s_final := by
      unfold compressProg
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
      change (Memory.spec 0).clientState s₂ (if args.n = 0 then pure () else _) = _
      simp only [hn0, ↓reduceIte]
      rw [clientState_bind_read, clientState_bind_read, hk0_eq, clientState_bind_write,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    have hcost_all : memoryCost (compressProg args) s ≤
        (Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) + 4 * args.n + 3 := by
      unfold compressProg
      rw [memoryCost_bind', memoryCost_bind']
      change memoryCost (initIotaProg ⟨args.ord, args.n⟩) s +
        (memoryCost (mergeSortProg ⟨args.keys, args.ord, args.tmp, args.n⟩)
          ((Memory.spec 0).clientState s (initIotaProg ⟨args.ord, args.n⟩)) +
          memoryCost (if args.n = 0 then pure () else _) s₂) ≤ _
      simp only [hn0, ↓reduceIte]
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hk0_eq,
        memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_pure, Nat.add_zero]
      change memoryCost (initIotaProg ⟨args.ord, args.n⟩) s +
        (memoryCost (mergeSortProg ⟨args.keys, args.ord, args.tmp, args.n⟩)
          ((Memory.spec 0).clientState s (initIotaProg ⟨args.ord, args.n⟩)) +
          (1 + (1 + (1 + memoryCost (iterate assignRankStep args (args.n - 1)
            (1, (0, s.mem (args.keys + s₂.mem args.ord)))) s₃)))) ≤ _
      omega
    refine ⟨hv_all, ?_, ?_, ?_, ?_, hcost_all⟩
    · rw [hst_all]
      exact hmod12.trans ⟨hmod_as.1, fun a _ _ h3 ↦ hmod_as.2 a h3⟩
    · intro i hi
      rw [hst_all]
      obtain ⟨p, hp, hpeq⟩ := hord_surj i hi
      rw [← hpeq]; exact hlt_as p hp
    · intro i hi j hj
      rw [hst_all]
      obtain ⟨p, hp, hpeq⟩ := hord_surj i hi
      obtain ⟨q, hq, hqeq⟩ := hord_surj j hj
      rw [← hpeq, ← hqeq]
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · exact (hrel_as p q hlt hq).1
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ ((hrel_as q p hgt hp).1.mp h.symm).symm,
          fun h ↦ ((hrel_as q p hgt hp).1.mpr h.symm).symm⟩
    · intro i hi j hj
      rw [hst_all]
      obtain ⟨p, hp, hpeq⟩ := hord_surj i hi
      obtain ⟨q, hq, hqeq⟩ := hord_surj j hj
      rw [← hpeq, ← hqeq]
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · exact (hrel_as p q hlt hq).2
      · exact ⟨fun h ↦ by omega, fun h ↦ (h.2 rfl).elim⟩
      · constructor
        · intro hlt_r
          have hlt_r' : s_final.mem (args.rank + s₂.mem (args.ord + p)) <
              s_final.mem (args.rank + s₂.mem (args.ord + q)) := hlt_r
          have hgt_r : ¬ s_final.mem (args.rank + s₂.mem (args.ord + q)) <
              s_final.mem (args.rank + s₂.mem (args.ord + p)) := by omega
          have heq_r : s_final.mem (args.rank + s₂.mem (args.ord + q)) ≠
              s_final.mem (args.rank + s₂.mem (args.ord + p)) := by omega
          have hne_k : s.mem (args.keys + s₂.mem (args.ord + q)) ≠
              s.mem (args.keys + s₂.mem (args.ord + p)) :=
            fun h ↦ heq_r ((hrel_as q p hgt hp).1.mpr h)
          exact (hgt_r ((hrel_as q p hgt hp).2.mpr ⟨hsort_s q p hgt hp, hne_k⟩)).elim
        · intro ⟨hle_pq, hne_pq⟩
          exact (hne_pq (signedLe_antisymm hle_pq (hsort_s q p hgt hp))).elim

/-- Frontier-bounded Word-RAM realization certificate for `compressProg`. -/
theorem compressProg_realizesBounded :
    RealizesBounded .exact compressProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 2 ∧
        Fits w (args.keys + args.n) ∧
        Fits w (args.ord + args.n) ∧
        Fits w (args.tmp + args.n) ∧
        Fits w (args.rank + args.n) ∧
        Fits w (3 * args.n) ∧
        CompressValid args s)
      (fun _ _ ↦ 0) := by
  have hiota := initIotaProg_realizesBounded
  have hms := mergeSortProg_realizesBounded
  unfold compressProg
  realize
  · exact h.2.2.1
  · exact h.1.of_le (by omega)
  · exact h.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact (compress_phase12 d h.2.2.2.2.2.2 hmem (h.2.2.2.2.2.1.of_le (by omega))).2.1
  · obtain ⟨_, hkF, _, _, _, h3nF, hcv⟩ := h
    have hord_lt := (compress_phase12 d hcv hmem (h3nF.of_le (by omega))).2.2.2.2.1
    have hv0_lt := hord_lt 0 (by omega)
    rw [Nat.add_zero] at hv0_lt
    exact hkF.of_le (by omega)
  · obtain ⟨_, _, _, _, hrF, h3nF, hcv⟩ := h
    have hord_lt := (compress_phase12 d hcv hmem (h3nF.of_le (by omega))).2.2.2.2.1
    have hv0_lt := hord_lt 0 (by omega)
    rw [Nat.add_zero] at hv0_lt
    exact hrF.of_le (by omega)
  · exact h.1.of_le (by omega)
  · omega
  · obtain ⟨_, hkF, hoF, _, hrF, h3nF, hcv⟩ := h
    obtain ⟨_, _, _, _, hord_lt, _, _, _, _, _, _⟩ :=
      compress_phase12 d hcv hmem (h3nF.of_le (by omega))
    obtain ⟨_, _, _, _, _, _, _, hkr, _, hor, _⟩ := hcv
    let s₁ := (Memory.spec 0).clientState s (initIotaProg ⟨d.ord, d.n⟩)
    let s₂ := (Memory.spec 0).clientState s₁ (mergeSortProg ⟨d.keys, d.ord, d.tmp, d.n⟩)
    have hv0_lt : s₂.mem d.ord < d.n := by simpa [s₂, s₁] using hord_lt 0 (by omega)
    refine iterationSafe_of_stepInv _ _ w _
      (fun k st t ↦ st.1 + k = d.n ∧ st.2.1 < st.1 ∧ ModifiesRange d.rank d.n s₂ t)
      (fun k st t ⟨hik, hcr, hmod⟩ ↦ ?_)
      ⟨by omega, Nat.zero_lt_one, ModifiesRange.write (by omega) (by simpa [s₂, s₁] using hv0_lt)⟩
    have hi : st.1 < d.n := by omega
    have hv_eq : t.mem (d.ord + st.1) = s₂.mem (d.ord + st.1) := hmod.2 _ (by omega)
    have hv_lt : t.mem (d.ord + st.1) < d.n := by rw [hv_eq]; exact hord_lt st.1 hi
    dsimp only [assignRankStep]
    refine ⟨?_, ?_⟩
    · refine ⟨hoF.of_le (by omega), hkF.of_le (by omega), ?_⟩
      split_ifs
      · exact ⟨hrF.of_le (by omega), hoF.of_le (by omega)⟩
      · exact ⟨⟨hrF.of_le (by omega), h3nF.of_le (by omega)⟩,
          ⟨hoF.of_le (by omega), h3nF.of_le (by omega)⟩⟩
    · rw [clientResult_bind_read, clientResult_bind_read, clientState_bind_read,
        clientState_bind_read]
      split_ifs <;>
        rw [clientResult_bind_write, clientState_bind_write,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure] <;>
        dsimp only <;>
        exact ⟨by omega, by omega, hmod.trans (ModifiesRange.write (by omega) (by omega))⟩

end Papers.arxiv_2112_14980

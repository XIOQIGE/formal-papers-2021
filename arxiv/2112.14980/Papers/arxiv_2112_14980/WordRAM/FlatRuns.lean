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

public import Papers.arxiv_2112_14980.WordRAM.LookupD

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Certified Multi-Key Flat-Run Marking and Next-Heavy Jumps

This module provides the nested-flat run decomposition and reverse next-heavy scan
subroutines for general-dimension (`d ≥ 2`) scaled copy enumeration (`main.tex:294–296`):

## Main definitions

* `flatEndFn`, `flatStartFn`: exact run endpoints and starts for any adjacency predicate `eqAdj`.
* `markFlatRunsProg`: two-pass `O(p · n)` scan over a key-grouped index array `ord[0..n)`
  computing exact `p`-flat endpoints `runEnd[0..n)`, heavy-flat membership flags
  `isHeavy[ord[i]] ∈ {0, 1}`, and heavy-flat representative flags `isHeavyRep[i] ∈ {0, 1}`.
* `maskHeavyEndProg`: masks `gEnd[i] := i` whenever `isHeavy[ord[i]] = 1` (skipping heavy flats).
* `nextHeavyFn`, `buildNextHeavyProg`: reverse linear scan computing next heavy representative
  `nextHeavy[t] ∈ [t, n]` for `0 ≤ t ≤ n`.

## Main results

* `markFlatRunsProg_spec`, `markFlatRunsProg_realizesBounded`
* `maskHeavyEndProg_spec`, `maskHeavyEndProg_realizesBounded`
* `buildNextHeavyProg_spec`, `buildNextHeavyProg_realizesBounded`
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Pure Run-Endpoint and Next-Heavy Functions -/

/-- Exact run endpoint `flatEndFn eqAdj n fuel i`: smallest `e > i` with
`e = n ∨ eqAdj (e - 1) ≠ true`. -/
@[expose] def flatEndFn (eqAdj : ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i + 1
  | fuel + 1, i =>
      if i + 1 < n ∧ eqAdj i = true then flatEndFn eqAdj n fuel (i + 1) else i + 1

theorem flatEndFn_zero (eqAdj : ℕ → Bool) (n i : ℕ) : flatEndFn eqAdj n 0 i = i + 1 := rfl

theorem flatEndFn_succ (eqAdj : ℕ → Bool) (n fuel i : ℕ) :
    flatEndFn eqAdj n (fuel + 1) i =
      if i + 1 < n ∧ eqAdj i = true then flatEndFn eqAdj n fuel (i + 1) else i + 1 := rfl

/-- Exact run start `flatStartFn eqAdj i`: smallest `a ≤ i` with `eqAdj t = true` on `[a, i)`. -/
@[expose] def flatStartFn (eqAdj : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if eqAdj i = true then flatStartFn eqAdj i else i + 1

theorem flatStartFn_zero (eqAdj : ℕ → Bool) : flatStartFn eqAdj 0 = 0 := rfl

theorem flatStartFn_succ (eqAdj : ℕ → Bool) (i : ℕ) :
    flatStartFn eqAdj (i + 1) = if eqAdj i = true then flatStartFn eqAdj i else i + 1 := rfl

theorem flatEndFn_spec (eqAdj : ℕ → Bool) (n : ℕ) :
    ∀ fuel i, i < n → n - i ≤ fuel + 1 →
      i < flatEndFn eqAdj n fuel i ∧ flatEndFn eqAdj n fuel i ≤ n ∧
      (∀ t, i ≤ t → t + 1 < flatEndFn eqAdj n fuel i → eqAdj t = true) ∧
      (flatEndFn eqAdj n fuel i < n → eqAdj (flatEndFn eqAdj n fuel i - 1) ≠ true) ∧
      (∀ t, i ≤ t → t < flatEndFn eqAdj n fuel i →
        flatEndFn eqAdj n fuel i = flatEndFn eqAdj n (n - t) t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi hfm
    have heq : i + 1 = n := by omega
    refine ⟨by simp [flatEndFn], by simp [flatEndFn]; omega,
      fun t h1 h2 ↦ by simp only [flatEndFn] at h2; omega,
      fun hlt ↦ by simp only [flatEndFn] at hlt; omega, ?_⟩
    intro t h1 h2
    simp only [flatEndFn] at h2 ⊢
    have hti : t = i := by omega
    rw [hti, show n - i = 1 by omega]
    unfold flatEndFn; simp [show ¬ (i + 1 < n) by omega]
  | succ fuel ih =>
    intro i hi hfm
    by_cases hstep : i + 1 < n ∧ eqAdj i = true
    · have hred : flatEndFn eqAdj n (fuel + 1) i = flatEndFn eqAdj n fuel (i + 1) := by
        conv_lhs => unfold flatEndFn
        simp [hstep]
      rw [hred]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (i + 1) hstep.1 (by omega)
      refine ⟨by omega, h2, ?_, h4, ?_⟩
      · intro t ht1 ht2
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · exact hstep.2
        · exact h3 t (by omega) ht2
      · intro t ht1 ht2
        rcases eq_or_lt_of_le ht1 with hti | hlt
        · rw [← hti, show n - i = (n - (i + 1)) + 1 by omega]
          conv_rhs => unfold flatEndFn
          simp only [hstep, and_self, ↓reduceIte]
          exact h5 (i + 1) le_rfl h1
        · exact h5 t (by omega) ht2
    · have hred : flatEndFn eqAdj n (fuel + 1) i = i + 1 := by
        conv_lhs => unfold flatEndFn
        simp [hstep]
      rw [hred]
      refine ⟨by omega, by omega, fun t h1 h2 ↦ by omega,
        fun hlt heq ↦ hstep ⟨hlt, by simpa using heq⟩, ?_⟩
      intro t h1 h2
      have hti : t = i := by omega
      rw [hti]
      cases hm : n - i with
      | zero => omega
      | succ k => conv_rhs => unfold flatEndFn; simp [hstep]

theorem flatEndFn_eq_of_true {eqAdj : ℕ → Bool} {n i : ℕ} (hi : i + 1 < n)
    (heq : eqAdj i = true) :
    flatEndFn eqAdj n (n - i) i = flatEndFn eqAdj n (n - (i + 1)) (i + 1) := by
  rw [show n - i = (n - (i + 1)) + 1 by omega]
  conv_lhs => unfold flatEndFn
  simp [hi, heq]

theorem flatEndFn_eq_succ_of_false {eqAdj : ℕ → Bool} {n i : ℕ} (hi : i + 1 < n)
    (hne : eqAdj i ≠ true) :
    flatEndFn eqAdj n (n - i) i = i + 1 := by
  rw [show n - i = (n - (i + 1)) + 1 by omega]
  conv_lhs => unfold flatEndFn
  simp [hi, hne]

theorem flatStartFn_spec (eqAdj : ℕ → Bool) :
    ∀ i, flatStartFn eqAdj i ≤ i ∧
      (∀ t, flatStartFn eqAdj i ≤ t → t < i → eqAdj t = true) ∧
      (0 < flatStartFn eqAdj i → eqAdj (flatStartFn eqAdj i - 1) ≠ true) := by
  intro i
  induction i with
  | zero => exact ⟨le_rfl, fun _ _ h ↦ by omega, fun h ↦ by simp [flatStartFn] at h⟩
  | succ i ih =>
    unfold flatStartFn
    split_ifs with heq
    · obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by omega, ?_, h3⟩
      intro t ht1 ht2
      rcases eq_or_lt_of_le (show t ≤ i by omega) with rfl | hlt
      · exact heq
      · exact h2 t ht1 hlt
    · exact ⟨le_rfl, fun _ h1 h2 ↦ by omega, fun _ ↦ by simpa using heq⟩

/-- Next index `u ∈ [t, n]` with `isRep u = 1`, or `n` if none exists. -/
@[expose] def nextHeavyFn (isRep : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, t =>
      if t < n then if isRep t = 1 then t else nextHeavyFn isRep n fuel (t + 1) else n

theorem nextHeavyFn_zero (isRep : ℕ → ℕ) (n t : ℕ) : nextHeavyFn isRep n 0 t = n := rfl

theorem nextHeavyFn_succ (isRep : ℕ → ℕ) (n fuel t : ℕ) :
    nextHeavyFn isRep n (fuel + 1) t =
      if t < n then if isRep t = 1 then t else nextHeavyFn isRep n fuel (t + 1) else n := rfl

theorem nextHeavyFn_spec (isRep : ℕ → ℕ) (n : ℕ) :
    ∀ fuel t, t ≤ n → n - t ≤ fuel →
      t ≤ nextHeavyFn isRep n fuel t ∧ nextHeavyFn isRep n fuel t ≤ n ∧
      (nextHeavyFn isRep n fuel t < n → isRep (nextHeavyFn isRep n fuel t) = 1) ∧
      (∀ u, t ≤ u → u < nextHeavyFn isRep n fuel t → isRep u ≠ 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t ht hft
    have htn : t = n := by omega
    subst htn
    exact ⟨le_rfl, le_rfl, fun h ↦ by simp [nextHeavyFn] at h, fun _ h1 h2 ↦ by
      simp [nextHeavyFn] at h2; omega⟩
  | succ fuel ih =>
    intro t ht hft
    by_cases hlt : t < n
    · by_cases hr : isRep t = 1
      · simp only [nextHeavyFn, hlt, hr, ↓reduceIte]
        exact ⟨le_rfl, by omega, fun _ ↦ trivial, fun _ h1 h2 ↦ by omega⟩
      · simp only [nextHeavyFn, hlt, hr, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih (t + 1) (by omega) (by omega)
        refine ⟨by omega, h2, h3, fun u hu1 hu2 ↦ ?_⟩
        rcases eq_or_lt_of_le hu1 with rfl | hgt
        · exact hr
        · exact h4 u (by omega) hu2
    · have htn : t = n := by omega
      subst htn
      exact ⟨by simp [nextHeavyFn], by simp [nextHeavyFn],
        fun h ↦ by simp [nextHeavyFn] at h, fun _ h1 h2 ↦ by simp [nextHeavyFn] at h2; omega⟩

theorem nextHeavyFn_eq_of_one {isRep : ℕ → ℕ} {n t : ℕ} (ht : t < n) (h1 : isRep t = 1) :
    nextHeavyFn isRep n (n - t) t = t := by
  rw [show n - t = (n - (t + 1)) + 1 by omega]
  unfold nextHeavyFn; simp [ht, h1]

theorem nextHeavyFn_eq_of_ne_one {isRep : ℕ → ℕ} {n t : ℕ} (ht : t < n) (h0 : isRep t ≠ 1) :
    nextHeavyFn isRep n (n - t) t = nextHeavyFn isRep n (n - (t + 1)) (t + 1) := by
  rw [show n - t = (n - (t + 1)) + 1 by omega]
  conv_lhs => unfold nextHeavyFn
  simp [ht, h0]

theorem nextHeavyFn_at_n (isRep : ℕ → ℕ) (n : ℕ) :
    nextHeavyFn isRep n (n - n) n = n := by
  simp [nextHeavyFn]

/-! ### Two-Pass Multi-Key Heavy-Flat Run Marking (`markFlatRunsProg`) -/

/-- Arguments for `markFlatRunsProg`. -/
structure MarkFlatArgs where
  /-- Sorted point-index array base address. -/ ord : ℕ
  /-- Key-pointer array base address. -/ keyPtrs : ℕ
  /-- Heavy-point indicator output array base address. -/ isHeavy : ℕ
  /-- Heavy-run representative output array base address. -/ isHeavyRep : ℕ
  /-- Run-end output array base address. -/ runEnd : ℕ
  /-- Number of leading keys defining flat equivalence. -/ p : ℕ
  /-- Number of points `n`. -/ n : ℕ
  /-- Heavy-flat size threshold `T`. -/ thresh : ℕ

/-- Word-encoding equivalence for `MarkFlatArgs`. -/
@[expose] def MarkFlatArgs.equiv :
    MarkFlatArgs ≃ ((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((((a.ord, a.keyPtrs), a.isHeavy), a.isHeavyRep), a.runEnd), a.p), a.n), a.thresh)
  invFun := fun (((((((o, kp), ih), ihr), re), p), n), th) ↦ ⟨o, kp, ih, ihr, re, p, n, th⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding MarkFlatArgs := .ofEquiv MarkFlatArgs.equiv

private def markFlatEndStep (env : MarkFlatArgs × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let i := env.2.1 - 1
  let curEnd := env.2.2.1
  let nextV := env.2.2.2
  let v ← Memory.read (env.1.ord + i)
  let eq ← eqTupleProg ⟨env.1.keyPtrs, env.1.p, v, nextV⟩
  if eq = 1 then
    Memory.write (env.1.runEnd + i) curEnd
    pure (i, (curEnd, v))
  else
    Memory.write (env.1.runEnd + i) env.2.1
    pure (i, (env.2.1, v))

private def markFlatHeavyStep (env : MarkFlatArgs × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let i := env.2.1
  let runStart := env.2.2.1
  let curEnd := env.2.2.2
  let e0 ← Memory.read (env.1.runEnd + i)
  let v ← Memory.read (env.1.ord + i)
  let rs := if i = curEnd then i else runStart
  let re := if i = curEnd then e0 else curEnd
  if env.1.thresh ≤ re - rs then
    Memory.write (env.1.isHeavy + v) 1
    if i = curEnd then
      Memory.write (env.1.isHeavyRep + i) 1
      pure (i + 1, (rs, re))
    else
      Memory.write (env.1.isHeavyRep + i) 0
      pure (i + 1, (rs, re))
  else
    Memory.write (env.1.isHeavy + v) 0
    Memory.write (env.1.isHeavyRep + i) 0
    pure (i + 1, (rs, re))

/-- Two-pass `O(p · n)` multi-key flat-run marker computing exact `runEnd[0..n)`,
`isHeavy[ord[i]]`, and `isHeavyRep[i]`. -/
def markFlatRunsProg (args : MarkFlatArgs) : Memory.Prog Unit := do
  if args.n = 0 then
    pure ()
  else
    Memory.write (args.runEnd + (args.n - 1)) args.n
    let vLast ← Memory.read (args.ord + (args.n - 1))
    let _ ← iterate markFlatEndStep args (args.n - 1) (args.n - 1, (args.n, vLast))
    let _ ← iterate markFlatHeavyStep args args.n (0, (0, 0))
    pure ()

/-- Entry preconditions for `markFlatRunsProg`. -/
@[expose] def MarkFlatValid (args : MarkFlatArgs) (s : Memory.State) : Prop :=
  args.ord + args.n ≤ s.frontier ∧
  args.keyPtrs + args.p ≤ s.frontier ∧
  args.isHeavy + args.n ≤ s.frontier ∧
  args.isHeavyRep + args.n ≤ s.frontier ∧
  args.runEnd + args.n ≤ s.frontier ∧
  (args.ord + args.n ≤ args.isHeavy ∨ args.isHeavy + args.n ≤ args.ord) ∧
  (args.ord + args.n ≤ args.isHeavyRep ∨ args.isHeavyRep + args.n ≤ args.ord) ∧
  (args.ord + args.n ≤ args.runEnd ∨ args.runEnd + args.n ≤ args.ord) ∧
  (args.keyPtrs + args.p ≤ args.isHeavy ∨ args.isHeavy + args.n ≤ args.keyPtrs) ∧
  (args.keyPtrs + args.p ≤ args.isHeavyRep ∨ args.isHeavyRep + args.n ≤ args.keyPtrs) ∧
  (args.keyPtrs + args.p ≤ args.runEnd ∨ args.runEnd + args.n ≤ args.keyPtrs) ∧
  (args.isHeavy + args.n ≤ args.isHeavyRep ∨ args.isHeavyRep + args.n ≤ args.isHeavy) ∧
  (args.isHeavy + args.n ≤ args.runEnd ∨ args.runEnd + args.n ≤ args.isHeavy) ∧
  (args.isHeavyRep + args.n ≤ args.runEnd ∨ args.runEnd + args.n ≤ args.isHeavyRep) ∧
  (∀ c < args.p,
    let kp := s.mem (args.keyPtrs + c)
    kp + args.n ≤ s.frontier ∧
    (kp + args.n ≤ args.runEnd ∨ args.runEnd + args.n ≤ kp)) ∧
  (∀ i < args.n, s.mem (args.ord + i) < args.n) ∧
  (∀ i < args.n, ∀ j < args.n, s.mem (args.ord + i) = s.mem (args.ord + j) → i = j)

/-- Exact adjacency predicate for `p`-key runs on `ord[0..n)`. -/
@[expose] def flatEqAdj (s : Memory.State) (ord keyPtrs p : ℕ) (i : ℕ) : Bool :=
  (List.range p).all (fun c ↦
    decide (s.mem (s.mem (keyPtrs + c) + s.mem (ord + i)) =
      s.mem (s.mem (keyPtrs + c) + s.mem (ord + (i + 1)))))

theorem flatEqAdj_eq_true_iff (s : Memory.State) (ord keyPtrs p i : ℕ) :
    flatEqAdj s ord keyPtrs p i = true ↔
      KeyEqFrom (fun c v ↦ s.mem (s.mem (keyPtrs + c) + v)) p 0
        (s.mem (ord + i)) (s.mem (ord + (i + 1))) := by
  simp [flatEqAdj, keyEqFrom_iff]

theorem flatEqAdj_eq_all (s : Memory.State) (ord keyPtrs p i : ℕ) :
    flatEqAdj s ord keyPtrs p i =
      (List.range p).all (fun c ↦
        decide (s.mem (s.mem (keyPtrs + c) + s.mem (ord + i)) =
          s.mem (s.mem (keyPtrs + c) + s.mem (ord + (i + 1))))) := rfl

private theorem markFlat_pass1_spec {w : ℕ} (args : MarkFlatArgs) {s : Memory.State}
    (hv : MarkFlatValid args s) (hn_fit : Fits w args.n) :
    let eqAdj := flatEqAdj s args.ord args.keyPtrs args.p
    ∀ k posNext curEnd t,
      posNext < args.n → k = posNext →
      curEnd = flatEndFn eqAdj args.n (args.n - posNext) posNext →
      ModifiesRange args.runEnd args.n s t →
      (∀ i, posNext ≤ i → i < args.n →
        t.mem (args.runEnd + i) = flatEndFn eqAdj args.n (args.n - i) i) →
      let t' := (Memory.spec 0).clientState t
        (iterate markFlatEndStep args k (posNext, (curEnd, s.mem (args.ord + posNext))))
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (iterate markFlatEndStep args k (posNext, (curEnd, s.mem (args.ord + posNext))))) ∧
      ModifiesRange args.runEnd args.n s t' ∧
      (∀ i < args.n, t'.mem (args.runEnd + i) = flatEndFn eqAdj args.n (args.n - i) i) ∧
      memoryCost (iterate markFlatEndStep args k
        (posNext, (curEnd, s.mem (args.ord + posNext)))) t ≤ k * (3 * args.p + 2) := by
  intro eqAdj k
  obtain ⟨hord_fr, hkp_fr, _, _, hre_fr, _, _, hore, _, _, hkpre, _, _, _, hk_all, hord_lt, _⟩ := hv
  induction k with
  | zero =>
    intro posNext curEnd t _ hk _ hmod hdone
    have hp0 : posNext = 0 := by omega
    subst hp0
    exact ⟨validHistory_pure w t _, hmod, fun i hi ↦ hdone i (Nat.zero_le _) hi, by simp [iterate]⟩
  | succ k ih =>
    intro posNext curEnd t hpn hk hcur hmod hdone
    have hi_lt : k < args.n := by omega
    have hpn_eq : posNext = k + 1 := by omega
    have hord_t : t.mem (args.ord + k) = s.mem (args.ord + k) :=
      hmod.2 _ (by rcases hore with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have hkp_t : ∀ c < args.p, t.mem (args.keyPtrs + c) = s.mem (args.keyPtrs + c) := fun c hc ↦
      hmod.2 _ (by rcases hkpre with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have hkey_t : ∀ c < args.p, ∀ x < args.n,
        t.mem (t.mem (args.keyPtrs + c) + x) = s.mem (s.mem (args.keyPtrs + c) + x) := by
      intro c hc x hx
      rw [hkp_t c hc]
      rcases (hk_all c hc).2 with h | h
      · exact hmod.2 _ (Or.inl (by omega))
      · exact hmod.2 _ (Or.inr (by omega))
    have hv_lt : s.mem (args.ord + k) < args.n := hord_lt k hi_lt
    have hvn_lt : s.mem (args.ord + posNext) < args.n := hord_lt posNext hpn
    obtain ⟨hv_eq, hst_eq, hres_eq, hc_eq⟩ := eqTupleProg_spec (w := w)
      ⟨args.keyPtrs, args.p, s.mem (args.ord + k), s.mem (args.ord + posNext)⟩ (s := t)
      (by rw [hmod.1]; exact hkp_fr)
      (fun c hc ↦ by dsimp only at hc ⊢; rw [hmod.1, hkp_t c hc]; have := (hk_all c hc).1; omega)
      (fun c hc ↦ by dsimp only at hc ⊢; rw [hmod.1, hkp_t c hc]; have := (hk_all c hc).1; omega)
    let eqVal := (Memory.spec 0).clientResult t
      (eqTupleProg ⟨args.keyPtrs, args.p, s.mem (args.ord + k), s.mem (args.ord + posNext)⟩)
    have heq_iff : eqVal = 1 ↔ eqAdj k = true := by
      rw [hres_eq, flatEqAdj_eq_true_iff]
      constructor
      · intro h c _ hc
        have hc' := h c (Nat.zero_le _) hc
        dsimp only at hc'
        rw [hkey_t c hc _ hv_lt, hkey_t c hc _ hvn_lt, hpn_eq] at hc'
        exact hc'
      · intro h c _ hc
        dsimp only
        rw [hkey_t c hc _ hv_lt, hkey_t c hc _ hvn_lt, hpn_eq]
        exact h c (Nat.zero_le _) hc
    let newEnd := if eqVal = 1 then curEnd else posNext
    have hnewEnd_eq : newEnd = flatEndFn eqAdj args.n (args.n - k) k := by
      dsimp only [newEnd]
      split_ifs with he1
      · rw [hcur, hpn_eq]; exact (flatEndFn_eq_of_true (by omega) (heq_iff.mp he1)).symm
      · rw [hpn_eq]
        exact (flatEndFn_eq_succ_of_false (by omega) (fun ht ↦ he1 (heq_iff.mpr ht))).symm
    have hnewEnd_le : newEnd ≤ args.n := by
      rw [hnewEnd_eq]; exact (flatEndFn_spec eqAdj args.n (args.n - k) k hi_lt (by omega)).2.1
    let t₁ : Memory.State := ⟨Function.update t.mem (args.runEnd + k) newEnd, t.frontier⟩
    have hv1 : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (markFlatEndStep (args, (posNext, (curEnd, s.mem (args.ord + posNext)))))) := by
      unfold markFlatEndStep
      have hsub : posNext - 1 = k := by omega
      dsimp only; rw [hsub]
      refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
      rw [hord_t]
      refine validHistory_bind_step hv_eq ?_
      rw [clientState_width, clientResult_width, hst_eq]
      change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (if eqVal = 1 then _ else _))
      split_ifs with he1
      · exact validHistory_write_bind (by rw [hmod.1]; omega)
          (hn_fit.of_le (by dsimp only [newEnd] at hnewEnd_le; simp only [he1,
            ↓reduceIte] at hnewEnd_le; exact hnewEnd_le))
          (validHistory_pure w _ _)
      · exact validHistory_write_bind (by rw [hmod.1]; omega)
          (hn_fit.of_le (by omega)) (validHistory_pure w _ _)
    have hst1 : (Memory.spec 0).clientState t
        (markFlatEndStep (args, (posNext, (curEnd, s.mem (args.ord + posNext))))) = t₁ := by
      unfold markFlatEndStep; dsimp only; rw [show posNext - 1 = k by omega]
      rw [clientState_bind_read, hord_t, StateTransitionSpec.clientState_bind, hst_eq]
      change (Memory.spec 0).clientState t (if eqVal = 1 then _ else _) = t₁
      split_ifs with he1 <;>
        rw [clientState_bind_write, StateTransitionSpec.clientState_pure] <;>
        simp [t₁, newEnd, he1]
    have hres1 : (Memory.spec 0).clientResult t
        (markFlatEndStep (args, (posNext, (curEnd, s.mem (args.ord + posNext))))) =
        (k, (newEnd, s.mem (args.ord + k))) := by
      unfold markFlatEndStep; dsimp only; rw [show posNext - 1 = k by omega]
      rw [clientResult_bind_read, hord_t, StateTransitionSpec.clientResult_bind, hst_eq]
      change (Memory.spec 0).clientResult t (if eqVal = 1 then _ else _) = _
      split_ifs with he1 <;>
        rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;>
        simp [newEnd, he1]
    have hc1 : memoryCost
        (markFlatEndStep (args, (posNext, (curEnd, s.mem (args.ord + posNext))))) t ≤
        3 * args.p + 2 := by
      unfold markFlatEndStep; dsimp only; rw [show posNext - 1 = k by omega]
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hord_t,
        memoryCost_bind', hst_eq]
      have hif : memoryCost (if eqVal = 1 then
          (Memory.write (args.runEnd + k) curEnd >>= fun _ ↦ pure (k, (curEnd, s.mem (args.ord +
            k))))
        else
          (Memory.write (args.runEnd + k) posNext >>= fun _ ↦ pure (k, (posNext, s.mem (args.ord +
            k))))) t = 1 := by
        split_ifs <;> rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      change 1 + (memoryCost (eqTupleProg ⟨args.keyPtrs, args.p, s.mem (args.ord + k),
        s.mem (args.ord + posNext)⟩) t + _) ≤ 3 * args.p + 2
      rw [hif]; dsimp only at hc_eq; omega
    have hmod1 : ModifiesRange args.runEnd args.n s t₁ :=
      hmod.trans (ModifiesRange.write (by omega) (by omega))
    have hdone1 : ∀ i, k ≤ i → i < args.n →
        t₁.mem (args.runEnd + i) = flatEndFn eqAdj args.n (args.n - i) i := fun i hik hin ↦ by
      by_cases hik' : i = k
      · subst hik'; simp [t₁, hnewEnd_eq]
      · simp only [t₁, Function.update_of_ne (by omega : args.runEnd + i ≠ args.runEnd + k)]
        exact hdone i (by omega) hin
    obtain ⟨hv2, hm2, hd2, hc2⟩ := ih k newEnd t₁ hi_lt rfl hnewEnd_eq hmod1 hdone1
    refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
        rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
      by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
      by rw [clientState_iterate_succ, hres1, hst1]; exact hd2, ?_⟩
    rw [show iterate markFlatEndStep args (k + 1) (posNext, (curEnd, s.mem (args.ord + posNext))) =
        (markFlatEndStep (args, (posNext, (curEnd, s.mem (args.ord + posNext))))).bind
          (iterate markFlatEndStep args k) from rfl,
      memoryCost_bind, hres1, hst1]
    have hmul : (k + 1) * (3 * args.p + 2) = k * (3 * args.p + 2) + (3 * args.p + 2) := by ring
    omega

private theorem markFlat_pass2_spec {w : ℕ} (args : MarkFlatArgs) {s s₁ : Memory.State}
    (hv : MarkFlatValid args s) (h1_fit : Fits w 1)
    (hmod1 : ModifiesRange args.runEnd args.n s s₁)
    (hre_eq : ∀ i < args.n,
      s₁.mem (args.runEnd + i) =
        flatEndFn (flatEqAdj s args.ord args.keyPtrs args.p) args.n (args.n - i) i) :
    let eqAdj := flatEqAdj s args.ord args.keyPtrs args.p
    ∀ k i₀ rs ce t,
      i₀ + k = args.n →
      (i₀ < args.n →
        (i₀ = ce ∧ i₀ = flatStartFn eqAdj i₀) ∨
        (rs = flatStartFn eqAdj i₀ ∧ ce = flatEndFn eqAdj args.n (args.n - i₀) i₀ ∧
          i₀ < ce ∧ rs < i₀)) →
      ModifiesTwoRanges args.isHeavy args.n args.isHeavyRep args.n s₁ t →
      (∀ i < i₀,
        t.mem (args.isHeavy + s.mem (args.ord + i)) =
          (if args.thresh ≤
              flatEndFn eqAdj args.n (args.n - i) i - flatStartFn eqAdj i then 1 else 0) ∧
        t.mem (args.isHeavyRep + i) =
          (if args.thresh ≤ flatEndFn eqAdj args.n (args.n - i) i - flatStartFn eqAdj i ∧
              i = flatStartFn eqAdj i then 1 else 0)) →
      let t' := (Memory.spec 0).clientState t (iterate markFlatHeavyStep args k (i₀, (rs, ce)))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate markFlatHeavyStep args k (i₀, (rs, ce)))) ∧
      ModifiesTwoRanges args.isHeavy args.n args.isHeavyRep args.n s₁ t' ∧
      (∀ i < args.n,
        t'.mem (args.isHeavy + s.mem (args.ord + i)) =
          (if args.thresh ≤
              flatEndFn eqAdj args.n (args.n - i) i - flatStartFn eqAdj i then 1 else 0) ∧
        t'.mem (args.isHeavyRep + i) =
          (if args.thresh ≤ flatEndFn eqAdj args.n (args.n - i) i - flatStartFn eqAdj i ∧
              i = flatStartFn eqAdj i then 1 else 0)) ∧
      memoryCost (iterate markFlatHeavyStep args k (i₀, (rs, ce))) t ≤ 4 * k := by
  intro eqAdj k
  obtain ⟨hord_fr, _, hih_fr, hihr_fr, hre_fr, hoih, hoihr, hore, _, _, _, hihihr, hihre,
    hihrre, _, hord_lt, hord_inj⟩ := hv
  have hs1_ord : ∀ i < args.n, s₁.mem (args.ord + i) = s.mem (args.ord + i) := fun i hi ↦
    hmod1.2 _ (by rcases hore with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
  induction k with
  | zero =>
    intro i₀ rs ce t hik _ hm hd
    exact ⟨validHistory_pure w t _, hm, fun i hi ↦ hd i (by omega), by simp [iterate]⟩
  | succ k ih =>
    intro i₀ rs ce t hik hrc hm hd
    have hi₀ : i₀ < args.n := by omega
    have ht_re : t.mem (args.runEnd + i₀) = flatEndFn eqAdj args.n (args.n - i₀) i₀ := by
      rw [hm.2 _
        (by rcases hihre with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
        (by rcases hihrre with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
      exact hre_eq i₀ hi₀
    have ht_ord : t.mem (args.ord + i₀) = s.mem (args.ord + i₀) := by
      rw [hm.2 _
        (by rcases hoih with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases hoihr with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
      exact hs1_ord i₀ hi₀
    have hv_lt : s.mem (args.ord + i₀) < args.n := hord_lt i₀ hi₀
    have hsp_e := flatEndFn_spec eqAdj args.n (args.n - i₀) i₀ hi₀ (by omega)
    have hrs_eq : (if i₀ = ce then i₀ else rs) = flatStartFn eqAdj i₀ := by
      rcases hrc hi₀ with ⟨rfl, hs0⟩ | ⟨hrs, _, hlt, _⟩
      · simp [← hs0]
      · simp [show i₀ ≠ ce by omega, hrs]
    have hre_val : (if i₀ = ce then flatEndFn eqAdj args.n (args.n - i₀) i₀ else ce) =
        flatEndFn eqAdj args.n (args.n - i₀) i₀ := by
      rcases hrc hi₀ with ⟨rfl, _⟩ | ⟨_, hce, hlt, _⟩
      · simp
      · simp only [show i₀ ≠ ce by omega, ↓reduceIte]; exact hce
    have hstart_iff : i₀ = ce ↔ i₀ = flatStartFn eqAdj i₀ := by
      rcases hrc hi₀ with ⟨h1, h2⟩ | ⟨hrs, _, hlt, hrs_lt⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    let rs' := flatStartFn eqAdj i₀
    let re' := flatEndFn eqAdj args.n (args.n - i₀) i₀
    let v := s.mem (args.ord + i₀)
    let hbit := if args.thresh ≤ re' - rs' then 1 else 0
    let rbit := if args.thresh ≤ re' - rs' ∧ i₀ = rs' then 1 else 0
    let t₁ : Memory.State :=
      ⟨Function.update (Function.update t.mem (args.isHeavy + v) hbit) (args.isHeavyRep + i₀) rbit,
        t.frontier⟩
    have hv1 : (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (markFlatHeavyStep (args, (i₀, (rs, ce))))) := by
      unfold markFlatHeavyStep; dsimp only
      refine validHistory_read_bind (by rw [hm.1, hmod1.1]; omega) ?_
      rw [ht_re]
      refine validHistory_read_bind (by rw [hm.1, hmod1.1]; omega) ?_
      rw [ht_ord]
      by_cases hth : args.thresh ≤
          (if i₀ = ce then flatEndFn eqAdj args.n (args.n - i₀) i₀ else ce) -
          (if i₀ = ce then i₀ else rs)
      · simp only [hth, ↓reduceIte]
        refine validHistory_write_bind (by rw [hm.1, hmod1.1]; omega) h1_fit ?_
        by_cases hce : i₀ = ce
        · simp only [hce, ↓reduceIte]
          exact validHistory_write_bind (by dsimp only; rw [hm.1, hmod1.1]; omega) h1_fit
            (validHistory_pure w _ _)
        · simp only [hce, ↓reduceIte]
          exact validHistory_write_bind (by dsimp only; rw [hm.1, hmod1.1]; omega) (fits_zero w)
            (validHistory_pure w _ _)
      · simp only [hth, ↓reduceIte]
        refine validHistory_write_bind (by rw [hm.1, hmod1.1]; omega) (fits_zero w) ?_
        exact validHistory_write_bind (by dsimp only; rw [hm.1, hmod1.1]; omega) (fits_zero w)
          (validHistory_pure w _ _)
    have hst1 : (Memory.spec 0).clientState t (markFlatHeavyStep (args, (i₀, (rs, ce)))) = t₁ := by
      unfold markFlatHeavyStep; dsimp only
      rw [clientState_bind_read, ht_re, clientState_bind_read, ht_ord, hrs_eq, hre_val]
      by_cases hth : args.thresh ≤ re' - rs'
      · have hth' : args.thresh ≤
            flatEndFn eqAdj args.n (args.n - i₀) i₀ - flatStartFn eqAdj i₀ := hth
        simp only [hth', ↓reduceIte]
        by_cases hce : i₀ = ce
        · subst hce
          have hs0 : i₀ = rs' := hstart_iff.mp rfl
          simp only [↓reduceIte]
          rw [clientState_bind_write, clientState_bind_write, StateTransitionSpec.clientState_pure]
          simp [t₁, hbit, rbit, hth, hs0, v]
        · have hs0 : i₀ ≠ rs' := fun h ↦ hce (hstart_iff.mpr h)
          simp only [hce, ↓reduceIte]
          rw [clientState_bind_write, clientState_bind_write, StateTransitionSpec.clientState_pure]
          simp [t₁, hbit, rbit, hth, hs0, v]
      · have hth' : ¬ args.thresh ≤
            flatEndFn eqAdj args.n (args.n - i₀) i₀ - flatStartFn eqAdj i₀ := hth
        simp only [hth', ↓reduceIte]
        rw [clientState_bind_write, clientState_bind_write, StateTransitionSpec.clientState_pure]
        simp [t₁, hbit, rbit, hth, v]
    have hres1 : (Memory.spec 0).clientResult t (markFlatHeavyStep (args, (i₀, (rs, ce)))) =
        (i₀ + 1, (rs', re')) := by
      unfold markFlatHeavyStep; dsimp only
      rw [clientResult_bind_read, ht_re, clientResult_bind_read, ht_ord, hrs_eq, hre_val]
      split_ifs <;>
        rw [clientResult_bind_write, clientResult_bind_write, StateTransitionSpec.clientResult_pure]
    have hc1 : memoryCost (markFlatHeavyStep (args, (i₀, (rs, ce)))) t ≤ 4 := by
      unfold markFlatHeavyStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
      split_ifs <;>
        rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
          memoryCost_write, memoryCost_pure]
    have hm1 : ModifiesTwoRanges args.isHeavy args.n args.isHeavyRep args.n s₁ t₁ :=
      hm.trans ((ModifiesRange.write (by omega) (by omega)).toTwoLeft.trans
        (ModifiesRange.write (by omega) (by omega)).toTwoRight)
    have hrc1 : i₀ + 1 < args.n →
        (i₀ + 1 = re' ∧ i₀ + 1 = flatStartFn eqAdj (i₀ + 1)) ∨
        (rs' = flatStartFn eqAdj (i₀ + 1) ∧
          re' = flatEndFn eqAdj args.n (args.n - (i₀ + 1)) (i₀ + 1) ∧
          i₀ + 1 < re' ∧ rs' < i₀ + 1) := by
      intro hi1
      rcases eq_or_lt_of_le (show i₀ + 1 ≤ re' by have := hsp_e.1; omega) with heq | hlt
      · refine Or.inl ⟨heq, ?_⟩
        have hne : eqAdj i₀ ≠ true := by
          have := hsp_e.2.2.2.1 (by omega)
          rwa [show re' - 1 = i₀ by omega] at this
        unfold flatStartFn; simp [hne]
      · refine Or.inr ⟨?_, hsp_e.2.2.2.2 (i₀ + 1) (by omega) hlt, hlt,
          by have := (flatStartFn_spec eqAdj i₀).1; omega⟩
        have htrue : eqAdj i₀ = true := hsp_e.2.2.1 i₀ le_rfl hlt
        unfold flatStartFn; simp [htrue, rs']
    have hd1 : ∀ i < i₀ + 1,
        t₁.mem (args.isHeavy + s.mem (args.ord + i)) =
          (if args.thresh ≤
              flatEndFn eqAdj args.n (args.n - i) i - flatStartFn eqAdj i then 1 else 0) ∧
        t₁.mem (args.isHeavyRep + i) =
          (if args.thresh ≤ flatEndFn eqAdj args.n (args.n - i) i - flatStartFn eqAdj i ∧
              i = flatStartFn eqAdj i then 1 else 0) := by
      intro i hi
      have hne_cross : ∀ x < args.n, ∀ y < args.n, args.isHeavy + x ≠ args.isHeavyRep + y := by
        intro x hx y hy; rcases hihihr with h | h <;> omega
      rcases eq_or_lt_of_le (show i ≤ i₀ by omega) with rfl | hlt_i
      · refine ⟨?_, ?_⟩
        · dsimp only [t₁, hbit, rs', re']
          rw [Function.update_of_ne (hne_cross v hv_lt i hi₀), Function.update_self]
        · dsimp only [t₁, rbit, rs', re']
          rw [Function.update_self]
      · have hne_v : s.mem (args.ord + i) ≠ v := fun heq ↦ by
          have := hord_inj i (by omega) i₀ hi₀ heq; omega
        refine ⟨?_, ?_⟩
        · simp only [t₁, Function.update_of_ne (hne_cross _ (hord_lt i (by omega)) i₀ hi₀),
            Function.update_of_ne (by omega : args.isHeavy + s.mem (args.ord + i) ≠
              args.isHeavy + v)]
          exact (hd i hlt_i).1
        · simp only [t₁, Function.update_of_ne (by omega :
              args.isHeavyRep + i ≠ args.isHeavyRep + i₀),
            Function.update_of_ne (Ne.symm (hne_cross v hv_lt i (by omega)))]
          exact (hd i hlt_i).2
    obtain ⟨hv2, hm2, hd2, hc2⟩ := ih (i₀ + 1) rs' re' t₁ (by omega) hrc1 hm1 hd1
    refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
        rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
      by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
      by rw [clientState_iterate_succ, hres1, hst1]; exact hd2, ?_⟩
    rw [show iterate markFlatHeavyStep args (k + 1) (i₀, (rs, ce)) =
        (markFlatHeavyStep (args, (i₀, (rs, ce)))).bind (iterate markFlatHeavyStep args k) from rfl,
      memoryCost_bind, hres1, hst1]
    omega

/-- Exact specification, framing, and `O(p · n)` cost of `markFlatRunsProg`. -/
theorem markFlatRunsProg_spec {w : ℕ} (args : MarkFlatArgs) {s : Memory.State}
    (hv : MarkFlatValid args s) (hn_fit : Fits w args.n) (h1_fit : Fits w 1) :
    let eqAdj := flatEqAdj s args.ord args.keyPtrs args.p
    let s' := (Memory.spec 0).clientState s (markFlatRunsProg args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (markFlatRunsProg args)) ∧
    ModifiesThreeRanges args.isHeavy args.n args.isHeavyRep args.n args.runEnd args.n s s' ∧
    (∀ i < args.n,
      s'.mem (args.runEnd + i) = flatEndFn eqAdj args.n (args.n - i) i ∧
      s'.mem (args.isHeavy + s.mem (args.ord + i)) =
        (if args.thresh ≤
            flatEndFn eqAdj args.n (args.n - i) i - flatStartFn eqAdj i then 1 else 0) ∧
      s'.mem (args.isHeavyRep + i) =
        (if args.thresh ≤ flatEndFn eqAdj args.n (args.n - i) i - flatStartFn eqAdj i ∧
            i = flatStartFn eqAdj i then 1 else 0)) ∧
    memoryCost (markFlatRunsProg args) s ≤ args.n * (3 * args.p + 6) + 2 := by
  intro eqAdj
  by_cases hn0 : args.n = 0
  · unfold markFlatRunsProg; simp only [hn0, ↓reduceIte]
    exact ⟨validHistory_pure w s _, ModifiesThreeRanges.refl _ _ _ _ _ _ _,
      fun _ h ↦ by omega, by simp⟩
  · have hpos : 0 < args.n := by omega
    have hv' := hv
    obtain ⟨hord_fr, _, _, _, hre_fr, _, _, hore, _, _, _, _, hihre, hihrre, _, _, _⟩ := hv
    let s0 : Memory.State := ⟨Function.update s.mem (args.runEnd + (args.n - 1)) args.n, s.frontier⟩
    have hm0 : ModifiesRange args.runEnd args.n s s0 := ModifiesRange.write (by omega) (by omega)
    have hlast_end : flatEndFn eqAdj args.n (args.n - (args.n - 1)) (args.n - 1) = args.n := by
      rw [show args.n - (args.n - 1) = 1 by omega]; unfold flatEndFn
      simp [show ¬ (args.n - 1 + 1 < args.n) by omega]; omega
    have hdone0 : ∀ i, args.n - 1 ≤ i → i < args.n →
        s0.mem (args.runEnd + i) = flatEndFn eqAdj args.n (args.n - i) i := fun i h1 h2 ↦ by
      have hi : i = args.n - 1 := by omega
      subst hi; simp [s0, hlast_end]
    have hs0_ord : s0.mem (args.ord + (args.n - 1)) = s.mem (args.ord + (args.n - 1)) :=
      hm0.2 _ (by rcases hore with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    obtain ⟨hv_p1, hm_p1, hre_p1, hc_p1⟩ := markFlat_pass1_spec (w := w) args hv' hn_fit
      (args.n - 1) (args.n - 1) args.n s0 (by omega) rfl hlast_end.symm hm0 hdone0
    let s1 := (Memory.spec 0).clientState s0
      (iterate markFlatEndStep args (args.n - 1)
        (args.n - 1, (args.n, s.mem (args.ord + (args.n - 1)))))
    obtain ⟨hv_p2, hm_p2, hres_p2, hc_p2⟩ := markFlat_pass2_spec (w :=
      w) args hv' h1_fit hm_p1 hre_p1
      args.n 0 0 0 s1 (by omega) (fun _ ↦ Or.inl ⟨rfl, rfl⟩)
      (ModifiesRange.refl _ _ _).toTwoLeft (fun _ h ↦ by omega)
    let s2 := (Memory.spec 0).clientState s1 (iterate markFlatHeavyStep args args.n (0, (0, 0)))
    have hst_all : (Memory.spec 0).clientState s (markFlatRunsProg args) = s2 := by
      unfold markFlatRunsProg; simp only [hn0, ↓reduceIte]
      rw [clientState_bind_write, clientState_bind_read, hs0_ord,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_pure]
    have hv_all : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (markFlatRunsProg args)) := by
      unfold markFlatRunsProg; simp only [hn0, ↓reduceIte]
      refine validHistory_write_bind (by omega) hn_fit ?_
      refine validHistory_read_bind (by dsimp only; omega) ?_
      rw [hs0_ord]
      refine validHistory_bind_step hv_p1 ?_; rw [clientState_width]
      exact validHistory_bind_step hv_p2 (validHistory_pure w _ _)
    have hc_all : memoryCost (markFlatRunsProg args) s ≤ args.n * (3 * args.p + 6) + 2 := by
      unfold markFlatRunsProg; simp only [hn0, ↓reduceIte]
      rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_read,
        clientState_read, clientResult_read, hs0_ord, memoryCost_bind', memoryCost_bind',
        memoryCost_pure, Nat.add_zero]
      have hmul1 : (args.n - 1) * (3 * args.p + 2) ≤ args.n * (3 * args.p + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmul2 : args.n * (3 * args.p + 6) = args.n * (3 * args.p + 2) + 4 * args.n := by ring
      change 1 + (1 + (memoryCost (iterate markFlatEndStep args (args.n - 1)
          (args.n - 1, (args.n, s.mem (args.ord + (args.n - 1))))) s0 +
        (memoryCost (iterate markFlatHeavyStep args args.n (0, (0, 0))) s1 + 0))) ≤ _
      omega
    refine ⟨hv_all, ?_, ?_, hc_all⟩
    · rw [hst_all]
      exact ⟨hm_p2.1.trans hm_p1.1, fun a h1 h2 h3 ↦ by rw [hm_p2.2 a h1 h2, hm_p1.2 a h3]⟩
    · intro i hi
      rw [hst_all]
      have hre_s2 : s2.mem (args.runEnd + i) = flatEndFn eqAdj args.n (args.n - i) i := by
        rw [hm_p2.2 _
          (by rcases hihre with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
          (by rcases hihrre with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
        exact hre_p1 i hi
      exact ⟨hre_s2, (hres_p2 i hi).1, (hres_p2 i hi).2⟩

/-- Precondition for `markFlatRunsProg_realizesBounded`. -/
@[expose] def MarkFlatPre (w : ℕ) (args : MarkFlatArgs) (s : Memory.State) : Prop :=
  Fits w 1 ∧
  Fits w (args.ord + args.n) ∧
  Fits w (args.keyPtrs + args.p) ∧
  Fits w (args.isHeavy + args.n) ∧
  Fits w (args.isHeavyRep + args.n) ∧
  Fits w (args.runEnd + args.n) ∧
  MarkFlatValid args s

private theorem markFlat_pass1_runEnd_le {w : ℕ} (d : MarkFlatArgs) {s : Memory.State}
    (hn : d.n ≠ 0) (hmv : MarkFlatValid d s) (hordF : Fits w (d.ord + d.n)) :
    let s0 : Memory.State := ⟨Function.update s.mem (d.runEnd + (d.n - 1)) d.n, s.frontier⟩
    let s1 := (Memory.spec 0).clientState s0
      (iterate markFlatEndStep d (d.n - 1) (d.n - 1, (d.n, s0.mem (d.ord + (d.n - 1)))))
    ModifiesRange d.runEnd d.n s s1 ∧
    ∀ i < d.n, i < s1.mem (d.runEnd + i) ∧ s1.mem (d.runEnd + i) ≤ d.n := by
  have hore := hmv.2.2.2.2.2.2.2.1
  let s0 : Memory.State := ⟨Function.update s.mem (d.runEnd + (d.n - 1)) d.n, s.frontier⟩
  have hm0 : ModifiesRange d.runEnd d.n s s0 := ModifiesRange.write (by omega) (by omega)
  have hs0_ord : Function.update s.mem (d.runEnd + (d.n - 1)) d.n (d.ord + (d.n - 1)) =
      s.mem (d.ord + (d.n - 1)) :=
    hm0.2 _ (by rcases hore with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
  have hlast_end : flatEndFn (flatEqAdj s d.ord d.keyPtrs d.p) d.n
      (d.n - (d.n - 1)) (d.n - 1) = d.n := by
    have h1' : d.n - (d.n - 1) = 1 := by omega
    have h2' : ¬ (d.n - 1 + 1 < d.n) := by omega
    rw [h1']; unfold flatEndFn; simp only [h2', false_and, ↓reduceIte]; omega
  obtain ⟨_, hm_p1, hre_p1, _⟩ := markFlat_pass1_spec (w := w) d hmv (hordF.of_le (by omega))
    (d.n - 1) (d.n - 1) d.n s0 (by omega) rfl hlast_end.symm hm0 (fun i h1' h2' ↦ by
      have hi : i = d.n - 1 := by omega
      subst hi; simp only [s0, Function.update_self]; exact hlast_end.symm)
  dsimp only
  rw [hs0_ord]
  refine ⟨hm_p1, fun i hi ↦ ?_⟩
  rw [hre_p1 i hi]
  have hsp := flatEndFn_spec (flatEqAdj s d.ord d.keyPtrs d.p) d.n (d.n - i) i hi (by omega)
  exact ⟨hsp.1, hsp.2.1⟩

theorem markFlatRunsProg_realizesBounded :
    RealizesBounded .exact markFlatRunsProg WordEncoding.encode WordEncoding.encode
      MarkFlatPre (fun _ _ ↦ 0) := by
  have heq := eqTupleProg_realizesBounded
  unfold markFlatRunsProg
  realize
  all_goals
    try
      first
      | omega
      | exact h.2.2.2.2.2.1.of_le (by omega)
      | exact h.2.1.of_le (by omega)
  · obtain ⟨h1, hordF, hkpF, _, _, hreF, hmv⟩ := h
    have hmv_kp : d.keyPtrs + d.p ≤ s.frontier := hmv.2.1
    obtain ⟨_, _, _, _, _, _, _, hore, _, _, hkpre, _, _, _, hk_all, hord_lt, _⟩ := hmv
    let s0 : Memory.State := ⟨Function.update s.mem (d.runEnd + (d.n - 1)) d.n, s.frontier⟩
    have hm0 : ModifiesRange d.runEnd d.n s s0 := ModifiesRange.write (by omega) (by omega)
    refine iterationSafe_of_stepInv _ _ w _
      (fun k st t ↦ st.1 = k ∧ k < d.n ∧ st.2.1 ≤ d.n ∧ st.2.2 < d.n ∧
        ModifiesRange d.runEnd d.n s t)
      (fun k st t ⟨hk, hkn, hce, hnv, hm⟩ ↦ ?_)
      ⟨rfl, by omega, le_rfl,
        by
          change s0.mem (d.ord + (d.n - 1)) < d.n
          rw [hm0.2 _ (by
            rcases hore with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          exact hord_lt (d.n - 1) (by omega),
        hm0⟩
    have ht_ord : t.mem (d.ord + (st.1 - 1)) = s.mem (d.ord + (st.1 - 1)) :=
      hm.2 _ (by rcases hore with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have hv_lt : t.mem (d.ord + (st.1 - 1)) < d.n := by
      rw [ht_ord]; exact hord_lt (st.1 - 1) (by omega)
    have ht_kp : ∀ c < d.p, t.mem (d.keyPtrs + c) = s.mem (d.keyPtrs + c) := fun c hc ↦
      hm.2 _ (by rcases hkpre with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have hst_eq := (eqTupleProg_spec (w := w) ⟨d.keyPtrs, d.p, t.mem (d.ord + (st.1 - 1)), st.2.2⟩
      (s := t) (by rw [hm.1]; exact hmv_kp)
      (fun c hc ↦ by dsimp only at hc ⊢; rw [hm.1, ht_kp c hc]; have := (hk_all c hc).1; omega)
      (fun c hc ↦ by dsimp only at hc ⊢; rw [hm.1, ht_kp c hc]; have := (hk_all c hc).1; omega)).2.1
    dsimp only [markFlatEndStep]
    refine ⟨?_, ?_, by omega, ?_, ?_, ?_⟩
    · refine ⟨⟨by omega, hordF.of_le (by omega)⟩, ⟨h1, hkpF,
        fun c hc ↦ by rw [ht_kp c hc]; exact hmem.1.of_le (by have := (hk_all c hc).1; omega),
        fun c hc ↦ by rw [ht_kp c hc]; exact hmem.1.of_le (by have := (hk_all c hc).1; omega)⟩, ?_⟩
      split_ifs
      · exact ⟨h1, ⟨by omega, hreF.of_le (by omega)⟩, by omega⟩
      · exact ⟨h1, ⟨by omega, hreF.of_le (by omega)⟩, by omega⟩
    · rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_eq]
      split_ifs <;>
        rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;> dsimp only <;> omega
    · rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_eq]
      split_ifs <;>
        rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;> dsimp only <;> omega
    · rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_eq]
      split_ifs <;>
        rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;> exact hv_lt
    · rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst_eq]
      split_ifs <;> rw [clientState_bind_write, StateTransitionSpec.clientState_pure] <;>
        exact hm.trans (ModifiesRange.write (by omega) (by omega))
  · obtain ⟨h1, hordF, _, hihF, hihrF, hreF, hmv⟩ := h
    obtain ⟨hm_p1, hre_p1'⟩ := markFlat_pass1_runEnd_le (w := w) d (by assumption) hmv hordF
    obtain ⟨_, _, _, _, _, hoih, hoihr, hore, _, _, _, _, hihre, hihrre, _, hord_lt, _⟩ := hmv
    refine iterationSafe_of_stepInv _ _ w _
      (fun k st t ↦ st.1 + k = d.n ∧ st.2.1 ≤ st.1 ∧ st.1 ≤ st.2.2 ∧ st.2.2 ≤ d.n ∧
        ModifiesTwoRanges d.isHeavy d.n d.isHeavyRep d.n _ t)
      (fun k st t ⟨hik, hrs, hic, hce, hm⟩ ↦ ?_)
      ⟨by omega, le_rfl, le_rfl, Nat.zero_le _, (ModifiesRange.refl _ _ _).toTwoLeft⟩
    have ht_ord : t.mem (d.ord + st.1) = s.mem (d.ord + st.1) := by
      rw [hm.2 _
        (by rcases hoih with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases hoihr with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
        hm_p1.2 _ (by
          rcases hore with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
    obtain ⟨ht_re_gt, ht_re_le⟩ :
        st.1 < t.mem (d.runEnd + st.1) ∧ t.mem (d.runEnd + st.1) ≤ d.n := by
      rw [hm.2 _
        (by rcases hihre with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
        (by rcases hihrre with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
      exact hre_p1' st.1 (by omega)
    have hv_lt : t.mem (d.ord + st.1) < d.n := by rw [ht_ord]; exact hord_lt st.1 (by omega)
    dsimp only [markFlatHeavyStep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hreF.of_le (by omega), hordF.of_le (by omega), ?_⟩
      repeat' apply And.intro
      all_goals split_ifs
      all_goals repeat' apply And.intro
      all_goals first
        | omega
        | exact hihF.of_le (by omega)
        | exact hihrF.of_le (by omega)
    · rw [clientResult_bind_read, clientResult_bind_read]
      split_ifs <;>
        rw [clientResult_bind_write, clientResult_bind_write,
          StateTransitionSpec.clientResult_pure] <;> dsimp only <;> omega
    · rw [clientResult_bind_read, clientResult_bind_read]
      split_ifs <;>
        rw [clientResult_bind_write, clientResult_bind_write,
          StateTransitionSpec.clientResult_pure] <;> dsimp only <;> omega
    · rw [clientResult_bind_read, clientResult_bind_read]
      split_ifs <;>
        rw [clientResult_bind_write, clientResult_bind_write,
          StateTransitionSpec.clientResult_pure] <;> dsimp only <;> omega
    · rw [clientResult_bind_read, clientResult_bind_read]
      split_ifs <;>
        rw [clientResult_bind_write, clientResult_bind_write,
          StateTransitionSpec.clientResult_pure] <;> dsimp only <;> omega
    · rw [clientState_bind_read, clientState_bind_read]
      split_ifs <;>
        rw [clientState_bind_write, clientState_bind_write,
          StateTransitionSpec.clientState_pure] <;>
        exact hm.trans ((ModifiesRange.write (by omega) (by omega)).toTwoLeft.trans
          (ModifiesRange.write (by omega) (by omega)).toTwoRight)

/-! ### Masking Heavy `(k + 1)`-Flats (`maskHeavyEndProg`) -/

/-- Arguments for `maskHeavyEndProg`. -/
structure MaskHeavyArgs where
  /-- Sorted point-index array base address. -/ ord : ℕ
  /-- Heavy-point indicator array base address. -/ isHeavy : ℕ
  /-- Group-end array base address to mask in place. -/ gEnd : ℕ
  /-- Number of points `n`. -/ n : ℕ

/-- Word-encoding equivalence for `MaskHeavyArgs`. -/
@[expose] def MaskHeavyArgs.equiv : MaskHeavyArgs ≃ ((ℕ × ℕ) × ℕ) × ℕ where
  toFun a := (((a.ord, a.isHeavy), a.gEnd), a.n)
  invFun := fun (((o, ih), g), n) ↦ ⟨o, ih, g, n⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding MaskHeavyArgs := .ofEquiv MaskHeavyArgs.equiv

private def maskHeavyEndStep (env : MaskHeavyArgs × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (env.1.ord + env.2)
  let h ← Memory.read (env.1.isHeavy + v)
  if h = 1 then
    Memory.write (env.1.gEnd + env.2) env.2
    pure (env.2 + 1)
  else
    pure (env.2 + 1)

/-- Overwrite `gEnd[i] := i` whenever `isHeavy[ord[i]] = 1`
(so heavy `(k + 1)`-flats emit 0 pairs). -/
def maskHeavyEndProg (args : MaskHeavyArgs) : Memory.Prog Unit := do
  let _ ← iterate maskHeavyEndStep args args.n 0
  pure ()

theorem maskHeavyEndProg_spec {w : ℕ} (args : MaskHeavyArgs) {s : Memory.State}
    (hord_fr : args.ord + args.n ≤ s.frontier)
    (hih_fr : args.isHeavy + args.n ≤ s.frontier)
    (hge_fr : args.gEnd + args.n ≤ s.frontier)
    (hdo : args.ord + args.n ≤ args.gEnd ∨ args.gEnd + args.n ≤ args.ord)
    (hdh : args.isHeavy + args.n ≤ args.gEnd ∨ args.gEnd + args.n ≤ args.isHeavy)
    (hord_lt : ∀ i < args.n, s.mem (args.ord + i) < args.n)
    (hn_fit : Fits w args.n) :
    let s' := (Memory.spec 0).clientState s (maskHeavyEndProg args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (maskHeavyEndProg args)) ∧
    ModifiesRange args.gEnd args.n s s' ∧
    (∀ i < args.n, s'.mem (args.gEnd + i) =
      if s.mem (args.isHeavy + s.mem (args.ord + i)) = 1 then i else s.mem (args.gEnd + i)) ∧
    memoryCost (maskHeavyEndProg args) s ≤ 3 * args.n := by
  have hloop : ∀ k i₀ t, i₀ + k = args.n →
      ModifiesRange args.gEnd args.n s t →
      (∀ i < i₀, t.mem (args.gEnd + i) =
        if s.mem (args.isHeavy + s.mem (args.ord + i)) = 1 then i else s.mem (args.gEnd + i)) →
      (∀ i, i₀ ≤ i → i < args.n → t.mem (args.gEnd + i) = s.mem (args.gEnd + i)) →
      let t' := (Memory.spec 0).clientState t (iterate maskHeavyEndStep args k i₀)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate maskHeavyEndStep args k i₀)) ∧
      ModifiesRange args.gEnd args.n s t' ∧
      (∀ i < args.n, t'.mem (args.gEnd + i) =
        if s.mem (args.isHeavy + s.mem (args.ord + i)) = 1 then i else s.mem (args.gEnd + i)) ∧
      memoryCost (iterate maskHeavyEndStep args k i₀) t ≤ 3 * k := by
    intro k; induction k with
    | zero =>
      intro i₀ t hik hm hd _
      exact ⟨validHistory_pure w t _, hm, fun i hi ↦ hd i (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro i₀ t hik hm hd hrest
      have hi₀ : i₀ < args.n := by omega
      have ht_ord : t.mem (args.ord + i₀) = s.mem (args.ord + i₀) :=
        hm.2 _ (by rcases hdo with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      have hv_lt : s.mem (args.ord + i₀) < args.n := hord_lt i₀ hi₀
      have ht_ih : t.mem (args.isHeavy + s.mem (args.ord + i₀)) =
          s.mem (args.isHeavy + s.mem (args.ord + i₀)) :=
        hm.2 _ (by rcases hdh with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      let t₁ : Memory.State :=
        if s.mem (args.isHeavy + s.mem (args.ord + i₀)) = 1 then
          ⟨Function.update t.mem (args.gEnd + i₀) i₀, t.frontier⟩
        else t
      have hv1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (maskHeavyEndStep (args, i₀))) := by
        unfold maskHeavyEndStep; dsimp only
        refine validHistory_read_bind (by rw [hm.1]; omega) ?_
        rw [ht_ord]
        refine validHistory_read_bind (by rw [hm.1]; omega) ?_
        rw [ht_ih]
        split_ifs
        · exact validHistory_write_bind (by rw [hm.1]; omega) (hn_fit.of_le (by omega))
            (validHistory_pure w _ _)
        · exact validHistory_pure w _ _
      have hst1 : (Memory.spec 0).clientState t (maskHeavyEndStep (args, i₀)) = t₁ := by
        unfold maskHeavyEndStep; dsimp only
        rw [clientState_bind_read, ht_ord, clientState_bind_read, ht_ih]
        split_ifs with hh
        · rw [clientState_bind_write, StateTransitionSpec.clientState_pure]; simp [t₁, hh]
        · rw [StateTransitionSpec.clientState_pure]; simp [t₁, hh]
      have hres1 : (Memory.spec 0).clientResult t (maskHeavyEndStep (args, i₀)) = i₀ + 1 := by
        unfold maskHeavyEndStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
        · rfl
      have hc1 : memoryCost (maskHeavyEndStep (args, i₀)) t ≤ 3 := by
        unfold maskHeavyEndStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
        · rw [memoryCost_pure]; omega
      have hm1 : ModifiesRange args.gEnd args.n s t₁ := by
        dsimp only [t₁]; split_ifs
        · exact hm.trans (ModifiesRange.write (by omega) (by omega))
        · exact hm
      have hd1 : ∀ i < i₀ + 1, t₁.mem (args.gEnd + i) =
          if s.mem (args.isHeavy + s.mem (args.ord + i)) = 1 then i else s.mem (args.gEnd + i) := by
        intro i hi
        rcases eq_or_lt_of_le (show i ≤ i₀ by omega) with rfl | hlt
        · dsimp only [t₁]
          by_cases hh : s.mem (args.isHeavy + s.mem (args.ord + i)) = 1
          · simp [hh]
          · simp [hh, hrest i le_rfl hi₀]
        · dsimp only [t₁]
          by_cases hh : s.mem (args.isHeavy + s.mem (args.ord + i₀)) = 1
          · simp only [hh, ↓reduceIte,
              Function.update_of_ne (by omega : args.gEnd + i ≠ args.gEnd + i₀)]
            exact hd i hlt
          · simp only [hh, ↓reduceIte]
            exact hd i hlt
      have hrest1 : ∀ i, i₀ + 1 ≤ i → i < args.n → t₁.mem (args.gEnd + i) = s.mem (args.gEnd + i) :=
        fun i h1 h2 ↦ by
          dsimp only [t₁]; split_ifs
          · simp only [Function.update_of_ne (by omega : args.gEnd + i ≠ args.gEnd + i₀)]
            exact hrest i (by omega) h2
          · exact hrest i (by omega) h2
      obtain ⟨hv2, hm2, hd2, hc2⟩ := ih (i₀ + 1) t₁ (by omega) hm1 hd1 hrest1
      refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hd2, ?_⟩
      rw [show iterate maskHeavyEndStep args (k + 1) i₀ =
          (maskHeavyEndStep (args, i₀)).bind (iterate maskHeavyEndStep args k) from rfl,
        memoryCost_bind, hres1, hst1]
      omega
  obtain ⟨hv, hm, hd, hc⟩ :=
    hloop args.n 0 s (by omega) (ModifiesRange.refl _ _ _) (fun _ h ↦ by omega) (fun _ _ _ ↦ rfl)
  unfold maskHeavyEndProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hm,
    by intro i hi; rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hd i hi,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hc⟩

/-- Precondition for `maskHeavyEndProg_realizesBounded`. -/
@[expose] def MaskHeavyPre (w : ℕ) (args : MaskHeavyArgs) (s : Memory.State) : Prop :=
  Fits w 1 ∧
  Fits w (args.ord + args.n) ∧
  Fits w (args.isHeavy + args.n) ∧
  Fits w (args.gEnd + args.n) ∧
  (args.ord + args.n ≤ args.gEnd ∨ args.gEnd + args.n ≤ args.ord) ∧
  (∀ i < args.n, s.mem (args.ord + i) < args.n)

theorem maskHeavyEndProg_realizesBounded :
    RealizesBounded .exact maskHeavyEndProg WordEncoding.encode WordEncoding.encode
      MaskHeavyPre (fun _ _ ↦ 0) := by
  unfold maskHeavyEndProg
  realize
  obtain ⟨h1, hordF, hihF, hgeF, hdo, hord_lt⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun k i t ↦ i + k = d.n ∧ ModifiesRange d.gEnd d.n s t)
    (fun k i t ⟨hik, hm⟩ ↦ ?_) ⟨by omega, ModifiesRange.refl _ _ _⟩
  have ht_ord : t.mem (d.ord + i) = s.mem (d.ord + i) :=
    hm.2 _ (by rcases hdo with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
  have hv_lt : t.mem (d.ord + i) < d.n := by rw [ht_ord]; exact hord_lt i (by omega)
  dsimp only [maskHeavyEndStep]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hordF.of_le (by omega), hihF.of_le (by omega), h1, ?_⟩
    split_ifs
    · exact ⟨hgeF.of_le (by omega), hordF.of_le (by omega)⟩
    · exact hordF.of_le (by omega)
  · rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]; omega
    · rw [StateTransitionSpec.clientResult_pure]; omega
  · rw [clientState_bind_read, clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
      exact hm.trans (ModifiesRange.write (by omega) (by omega))
    · exact hm

/-! ### Reverse Next-Heavy Scan (`buildNextHeavyProg`) -/

/-- Arguments for `buildNextHeavyProg`. -/
structure NextHeavyArgs where
  /-- Heavy-run representative indicator array base address. -/ isHeavyRep : ℕ
  /-- Next-heavy index output array base address. -/ nextHeavy : ℕ
  /-- Number of points `n`. -/ n : ℕ

/-- Word-encoding equivalence for `NextHeavyArgs`. -/
@[expose] def NextHeavyArgs.equiv : NextHeavyArgs ≃ (ℕ × ℕ) × ℕ where
  toFun a := ((a.isHeavyRep, a.nextHeavy), a.n)
  invFun := fun ((r, nh), n) ↦ ⟨r, nh, n⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding NextHeavyArgs := .ofEquiv NextHeavyArgs.equiv

private def nextHeavyStep (env : NextHeavyArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let t := env.2.1 - 1
  let cur := env.2.2
  let rep ← Memory.read (env.1.isHeavyRep + t)
  if rep = 1 then
    Memory.write (env.1.nextHeavy + t) t
    pure (t, t)
  else
    Memory.write (env.1.nextHeavy + t) cur
    pure (t, cur)

/-- Fill `nextHeavy[0..n]` with `nextHeavyFn (isHeavyRep) n (n - t) t` in `2 * n + 1` ops. -/
def buildNextHeavyProg (args : NextHeavyArgs) : Memory.Prog Unit := do
  Memory.write (args.nextHeavy + args.n) args.n
  let _ ← iterate nextHeavyStep args args.n (args.n, args.n)
  pure ()

theorem buildNextHeavyProg_spec {w : ℕ} (args : NextHeavyArgs) {s : Memory.State}
    (hr_fr : args.isHeavyRep + args.n ≤ s.frontier)
    (hnh_fr : args.nextHeavy + (args.n + 1) ≤ s.frontier)
    (hdisj : args.isHeavyRep + args.n ≤ args.nextHeavy ∨
      args.nextHeavy + (args.n + 1) ≤ args.isHeavyRep)
    (hn_fit : Fits w args.n) :
    let isRep : ℕ → ℕ := fun u ↦ s.mem (args.isHeavyRep + u)
    let s' := (Memory.spec 0).clientState s (buildNextHeavyProg args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildNextHeavyProg args)) ∧
    ModifiesRange args.nextHeavy (args.n + 1) s s' ∧
    (∀ t ≤ args.n, s'.mem (args.nextHeavy + t) = nextHeavyFn isRep args.n (args.n - t) t) ∧
    memoryCost (buildNextHeavyProg args) s ≤ 2 * args.n + 1 := by
  intro isRep
  have hloop : ∀ k cur u, k ≤ args.n →
      cur = nextHeavyFn isRep args.n (args.n - k) k →
      ModifiesRange args.nextHeavy (args.n + 1) s u →
      (∀ t, k ≤ t → t ≤ args.n →
        u.mem (args.nextHeavy + t) = nextHeavyFn isRep args.n (args.n - t) t) →
      let u' := (Memory.spec 0).clientState u (iterate nextHeavyStep args k (k, cur))
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate nextHeavyStep args k (k, cur))) ∧
      ModifiesRange args.nextHeavy (args.n + 1) s u' ∧
      (∀ t ≤ args.n, u'.mem (args.nextHeavy + t) = nextHeavyFn isRep args.n (args.n - t) t) ∧
      memoryCost (iterate nextHeavyStep args k (k, cur)) u ≤ 2 * k := by
    intro k; induction k with
    | zero =>
      intro cur u _ _ hm hd
      exact ⟨validHistory_pure w u _, hm, fun t ht ↦ hd t (Nat.zero_le _) ht, by simp [iterate]⟩
    | succ k ih =>
      intro cur u hkn hcur hm hd
      have hu_rep : u.mem (args.isHeavyRep + k) = isRep k :=
        hm.2 _ (by rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      let nxt := if isRep k = 1 then k else cur
      have hnxt_eq : nxt = nextHeavyFn isRep args.n (args.n - k) k := by
        dsimp only [nxt]
        split_ifs with h1
        · exact (nextHeavyFn_eq_of_one (by omega) h1).symm
        · rw [hcur]; exact (nextHeavyFn_eq_of_ne_one (by omega) h1).symm
      have hnxt_le : nxt ≤ args.n := by
        rw [hnxt_eq]; exact (nextHeavyFn_spec isRep args.n (args.n - k) k (by omega) le_rfl).2.1
      let u₁ : Memory.State := ⟨Function.update u.mem (args.nextHeavy + k) nxt, u.frontier⟩
      have hv1 : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (nextHeavyStep (args, (k + 1, cur)))) := by
        unfold nextHeavyStep; dsimp only; rw [Nat.add_sub_cancel]
        refine validHistory_read_bind (by rw [hm.1]; omega) ?_
        rw [hu_rep]
        split_ifs with h1
        · exact validHistory_write_bind (by rw [hm.1]; omega) (hn_fit.of_le (by omega))
            (validHistory_pure w _ _)
        · exact validHistory_write_bind (by rw [hm.1]; omega)
            (hn_fit.of_le (by dsimp only [nxt] at hnxt_le; simp only [h1,
              ↓reduceIte] at hnxt_le; exact hnxt_le))
            (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState u (nextHeavyStep (args, (k + 1, cur))) = u₁ := by
        unfold nextHeavyStep; dsimp only; rw [Nat.add_sub_cancel, clientState_bind_read, hu_rep]
        split_ifs with h1 <;>
          rw [clientState_bind_write, StateTransitionSpec.clientState_pure] <;>
          simp [u₁, nxt, h1]
      have hres1 : (Memory.spec 0).clientResult u (nextHeavyStep (args, (k + 1, cur))) =
        (k, nxt) := by
        unfold nextHeavyStep; dsimp only; rw [Nat.add_sub_cancel, clientResult_bind_read, hu_rep]
        split_ifs with h1 <;>
          rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;>
          simp [nxt, h1]
      have hc1 : memoryCost (nextHeavyStep (args, (k + 1, cur))) u = 2 := by
        unfold nextHeavyStep; dsimp only; rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read,
          clientState_read, clientResult_read]
        split_ifs <;> rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hm1 : ModifiesRange args.nextHeavy (args.n + 1) s u₁ :=
        hm.trans (ModifiesRange.write (by omega) (by omega))
      have hd1 : ∀ t, k ≤ t → t ≤ args.n →
          u₁.mem (args.nextHeavy + t) = nextHeavyFn isRep args.n (args.n - t) t := fun t h1 h2 ↦ by
        by_cases htk : t = k
        · subst htk; simp [u₁, hnxt_eq]
        · simp only [u₁, Function.update_of_ne (by omega : args.nextHeavy + t ≠ args.nextHeavy + k)]
          exact hd t (by omega) h2
      obtain ⟨hv2, hm2, hd2, hc2⟩ := ih nxt u₁ (by omega) hnxt_eq hm1 hd1
      refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hd2, ?_⟩
      rw [show iterate nextHeavyStep args (k + 1) (k + 1, cur) =
          (nextHeavyStep (args, (k + 1, cur))).bind (iterate nextHeavyStep args k) from rfl,
        memoryCost_bind, hres1, hst1]
      omega
  let s0 : Memory.State := ⟨Function.update s.mem (args.nextHeavy + args.n) args.n, s.frontier⟩
  have hm0 : ModifiesRange args.nextHeavy (args.n + 1) s s0 :=
    ModifiesRange.write (by omega) (by omega)
  obtain ⟨hv, hm, hd, hc⟩ := hloop args.n args.n s0 le_rfl (nextHeavyFn_at_n isRep args.n).symm hm0
    (fun t h1 h2 ↦ by
      have ht : t = args.n := by omega
      subst ht; rw [Nat.sub_self]; simp [s0, nextHeavyFn])
  unfold buildNextHeavyProg
  refine ⟨validHistory_write_bind (by omega) hn_fit
      (validHistory_bind_step hv (validHistory_pure w _ _)),
    by rw [clientState_bind_write, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_pure]; exact hm,
    by intro t ht; rw [clientState_bind_write, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_pure]; exact hd t ht,
    by
      rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
        memoryCost_pure, Nat.add_zero]
      change 1 + (memoryCost (iterate nextHeavyStep args args.n (args.n, args.n)) s0 + 0) ≤ _
      omega⟩

/-- Precondition for `buildNextHeavyProg_realizesBounded`. -/
@[expose] def BuildNextHeavyPre (w : ℕ) (args : NextHeavyArgs) (_ : Memory.State) : Prop :=
  Fits w 1 ∧
  Fits w (args.isHeavyRep + args.n) ∧
  Fits w (args.nextHeavy + (args.n + 1))

theorem buildNextHeavyProg_realizesBounded :
    RealizesBounded .exact buildNextHeavyProg WordEncoding.encode WordEncoding.encode
      BuildNextHeavyPre (fun _ _ ↦ 0) := by
  unfold buildNextHeavyProg
  realize
  · exact h.2.2.of_le (by omega)
  · obtain ⟨h1, hrF, hnhF⟩ := h
    refine iterationSafe_of_stepInv _ _ w _
      (fun k st _ ↦ st.1 = k ∧ k ≤ d.n ∧ st.2 ≤ d.n)
      (fun k st _ ⟨hk, hkn, hcur⟩ ↦ ?_) ⟨rfl, le_rfl, le_rfl⟩
    dsimp only [nextHeavyStep]
    refine ⟨?_, ?_, by omega, ?_⟩
    · repeat' apply And.intro
      all_goals try split_ifs
      all_goals repeat' apply And.intro
      all_goals first
        | omega
        | exact hrF.of_le (by omega)
        | exact hnhF.of_le (by omega)
    · rw [clientResult_bind_read]
      split_ifs <;> rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;> omega
    · rw [clientResult_bind_read]
      split_ifs <;> rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;> omega

end Papers.arxiv_2112_14980

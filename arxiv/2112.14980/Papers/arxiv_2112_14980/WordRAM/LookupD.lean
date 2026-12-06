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

public import Papers.arxiv_2112_14980.WordRAM.BatchLookup

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified Linear Functional Evaluation, Multi-Functional Compression, and `d`-Key Lookup

This module provides the general-dimension (`d ≥ 1`) Word-RAM primitives needed by Theorem 3.2
(`main.tex:294–296`) and Proposition 3.1 (`main.tex:241–243`):

## Main definitions

* `evalLinComb`, `evalLinCombMag`, `evalLinCombProg`: exact compile-time integer linear functional
  evaluator on `Signed.encode`-encoded point coordinates.
* `fillRawFuncProg`, `compressAllFuncsProg`: evaluates and rank-compresses a compile-time list of
  linear functionals into stride-`2 * n` label tables (`[0..n)` point labels, `[n..2*n)` query
  scratch).
* `fillQueryFromIdxProg`, `fillQueryFromMatchProg`: populates the query half `[n..n+q)` of a
  compressed label table from raw point indices or 1-based match outputs.
* `lookupDProg`: exact `d`-key batched lookup (`initIota` + `d`-pass `radixSortMulti` +
  `sweepMatch`) resolving `q` queries against `n` points in `O(d · (n + q))` operations.

## Main results

* `evalLinCombProg_spec`, `evalLinCombProg_realizesBounded`
* `fillRawFuncProg_spec`, `fillRawFuncProg_realizesBounded`
* `compressAllFuncsProg_spec`, `compressAllFuncsProg_realizesBounded`
* `fillQueryFromIdxProg_spec`, `fillQueryFromIdxProg_realizesBounded`
* `fillQueryFromMatchProg_spec`, `fillQueryFromMatchProg_realizesBounded`
* `lookupDProg_spec`, `lookupDProg_realizesBounded`
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Compile-Time Integer Linear Functional Evaluation (`evalLinCombProg`) -/

/-- Exact integer linear combination `∑ (j, c) ∈ pairs, c * p j`. -/
@[expose] def evalLinComb {d : ℕ} : List (ℕ × ℤ) → (Fin d → ℤ) → ℤ
  | [], _ => 0
  | (j, c) :: rest, p => (if hj : j < d then c * p ⟨j, hj⟩ else 0) + evalLinComb rest p

theorem evalLinComb_nil {d : ℕ} (p : Fin d → ℤ) : evalLinComb [] p = 0 := rfl

theorem evalLinComb_cons {d : ℕ} (j : ℕ) (c : ℤ) (rest : List (ℕ × ℤ)) (p : Fin d → ℤ) :
    evalLinComb ((j, c) :: rest) p =
      (if hj : j < d then c * p ⟨j, hj⟩ else 0) + evalLinComb rest p := rfl

/-- L¹ coefficient norm `∑ (_, c) ∈ pairs, |c|`. -/
@[expose] def evalLinCombMag : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (_, c) :: rest => c.natAbs + evalLinCombMag rest

theorem evalLinCombMag_nil : evalLinCombMag [] = 0 := rfl

theorem evalLinCombMag_cons (j : ℕ) (c : ℤ) (rest : List (ℕ × ℤ)) :
    evalLinCombMag ((j, c) :: rest) = c.natAbs + evalLinCombMag rest := rfl

/-- Evaluate a compile-time integer linear combination on `Signed.encode`-encoded coordinates
stored starting at `ptBase`. -/
@[expose] def evalLinCombProg : List (ℕ × ℤ) → ℕ → Memory.Prog ℕ
  | [], _ => pure 0
  | (j, c) :: rest, ptBase => do
    let raw ← Memory.read (ptBase + j)
    let scaled ← signedScaleProg ⟨c.natAbs, if c < 0 then 1 else 0, raw⟩
    let tail ← evalLinCombProg rest ptBase
    signedAddProg (scaled, tail)

private theorem signed_encode_ne_one_ld (x : ℤ) : Signed.encode x ≠ 1 := by
  unfold Signed.encode; split_ifs <;> omega

private theorem exists_signed_encode_of_ne_one_ld {u : ℕ} (hu : u ≠ 1) :
    ∃ x : ℤ, Signed.encode x = u := by
  refine ⟨if u % 2 = 0 then (u / 2 : ℕ) else -((u / 2 : ℕ) : ℤ), ?_⟩
  by_cases h0 : u % 2 = 0
  · simp only [h0, ↓reduceIte, Signed.encode]; split_ifs <;> omega
  · simp only [h0, ↓reduceIte, Signed.encode]
    have hpos : 0 < u / 2 := by omega
    have hneg : -((u / 2 : ℕ) : ℤ) < 0 := by omega
    simp only [hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]; omega

private theorem signedScaleProg_state_and_bound (c : ℤ) {u : ℕ} (hu : u ≠ 1) (s : Memory.State) :
    let args : SignedScaleArgs := ⟨c.natAbs, if c < 0 then 1 else 0, u⟩
    (Memory.spec 0).clientState s (signedScaleProg args) = s ∧
    (Memory.spec 0).clientResult s (signedScaleProg args) ≠ 1 ∧
    (Memory.spec 0).clientResult s (signedScaleProg args) / 2 ≤ c.natAbs * (u / 2) ∧
    (Memory.spec 0).clientResult s (signedScaleProg args) ≤ 2 * (c.natAbs * (u / 2)) + 1 := by
  obtain ⟨x, rfl⟩ := exists_signed_encode_of_ne_one_ld hu
  obtain ⟨_, hst, hres, _⟩ := signedScaleProg_spec (w := 0) c x s
  refine ⟨hst, by rw [hres]; exact signed_encode_ne_one_ld _, ?_, ?_⟩
  · rw [hres, Signed.encode_div_two, Signed.encode_div_two, Int.natAbs_mul]
  · rw [hres, Signed.encode_div_two]
    have hna : (c * x).natAbs = c.natAbs * x.natAbs := Int.natAbs_mul c x
    unfold Signed.encode; rw [hna]; split_ifs <;> omega

private theorem signedAddProg_state_and_bound {a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (signedAddProg (a, b)) = s ∧
    (Memory.spec 0).clientResult s (signedAddProg (a, b)) ≠ 1 ∧
    (Memory.spec 0).clientResult s (signedAddProg (a, b)) / 2 ≤ a / 2 + b / 2 ∧
    (Memory.spec 0).clientResult s (signedAddProg (a, b)) ≤ 2 * (a / 2 + b / 2) + 1 := by
  obtain ⟨x, rfl⟩ := exists_signed_encode_of_ne_one_ld ha
  obtain ⟨y, rfl⟩ := exists_signed_encode_of_ne_one_ld hb
  obtain ⟨_, hst, hres, _⟩ := signedAddProg_spec (w := 0) x y s
  refine ⟨hst, by rw [hres]; exact signed_encode_ne_one_ld _, ?_, ?_⟩
  · rw [hres, Signed.encode_div_two, Signed.encode_div_two, Signed.encode_div_two]
    exact Int.natAbs_add_le x y
  · rw [hres, Signed.encode_div_two, Signed.encode_div_two]
    have hle := Int.natAbs_add_le x y
    unfold Signed.encode; split_ifs <;> omega

private theorem evalLinCombProg_state_and_bound (pairs : List (ℕ × ℤ)) (ptBase M : ℕ)
    (s : Memory.State)
    (hM : ∀ jc ∈ pairs, s.mem (ptBase + jc.1) ≠ 1 ∧ s.mem (ptBase + jc.1) / 2 ≤ M) :
    (Memory.spec 0).clientState s (evalLinCombProg pairs ptBase) = s ∧
    (Memory.spec 0).clientResult s (evalLinCombProg pairs ptBase) ≠ 1 ∧
    (Memory.spec 0).clientResult s (evalLinCombProg pairs ptBase) / 2 ≤ evalLinCombMag pairs * M ∧
    (Memory.spec 0).clientResult s (evalLinCombProg pairs ptBase) ≤
      2 * (evalLinCombMag pairs * M) + 1 := by
  induction pairs with
  | nil =>
    exact ⟨rfl, by simp [evalLinCombProg, StateTransitionSpec.clientResult_pure],
      by simp [evalLinCombProg, evalLinCombMag, StateTransitionSpec.clientResult_pure],
      by simp [evalLinCombProg, evalLinCombMag, StateTransitionSpec.clientResult_pure]⟩
  | cons jc rest ih =>
    rcases jc with ⟨j, c⟩
    have ⟨hne_hd, hM_hd⟩ := hM (j, c) (by simp)
    have ⟨hst_tl, hne_tl, hdiv_tl, _⟩ := ih (fun x hx ↦ hM x (by simp [hx]))
    have ⟨hst_sc, hne_sc, hdiv_sc, _⟩ := signedScaleProg_state_and_bound c hne_hd s
    let sc := (Memory.spec 0).clientResult s
      (signedScaleProg ⟨c.natAbs, if c < 0 then 1 else 0, s.mem (ptBase + j)⟩)
    let tl := (Memory.spec 0).clientResult s (evalLinCombProg rest ptBase)
    have ⟨hst_ad, hne_ad, hdiv_ad, hle_ad⟩ := signedAddProg_state_and_bound hne_sc hne_tl s
    unfold evalLinCombProg evalLinCombMag
    rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst_sc,
      StateTransitionSpec.clientState_bind, hst_tl,
      clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_sc,
      StateTransitionSpec.clientResult_bind, hst_tl]
    have hmul : c.natAbs * (s.mem (ptBase + j) / 2) ≤ c.natAbs * M := Nat.mul_le_mul_left _ hM_hd
    have hadd_mul : (c.natAbs + evalLinCombMag rest) * M = c.natAbs * M + evalLinCombMag rest * M :=
      Nat.add_mul _ _ _
    have hdiv_sc' : sc / 2 ≤ c.natAbs * (s.mem (ptBase + j) / 2) := hdiv_sc
    have hdiv_tl' : tl / 2 ≤ evalLinCombMag rest * M := hdiv_tl
    exact ⟨hst_ad, hne_ad, by dsimp only [sc, tl] at hdiv_ad ⊢; omega,
      by dsimp only [sc, tl] at hle_ad ⊢; omega⟩

theorem evalLinCombProg_spec {w d : ℕ} (pairs : List (ℕ × ℤ)) (ptBase : ℕ) (p : Fin d → ℤ)
    {s : Memory.State}
    (hidx : ∀ jc ∈ pairs, jc.1 < d)
    (hfr : ptBase + d ≤ s.frontier)
    (hmem : ∀ j (hj : j < d), s.mem (ptBase + j) = Signed.encode (p ⟨j, hj⟩)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (evalLinCombProg pairs ptBase)) ∧
    (Memory.spec 0).clientState s (evalLinCombProg pairs ptBase) = s ∧
    (Memory.spec 0).clientResult s (evalLinCombProg pairs ptBase) =
      Signed.encode (evalLinComb pairs p) ∧
    memoryCost (evalLinCombProg pairs ptBase) s ≤ pairs.length := by
  induction pairs with
  | nil =>
    refine ⟨validHistory_pure w s _, rfl, ?_, by simp [evalLinCombProg]⟩
    simp [evalLinCombProg, evalLinComb, Signed.encode, StateTransitionSpec.clientResult_pure]
  | cons jc rest ih =>
    rcases jc with ⟨j, c⟩
    have hj : j < d := hidx (j, c) (by simp)
    obtain ⟨hv_tl, hst_tl, hres_tl, hc_tl⟩ := ih (fun x hx ↦ hidx x (by simp [hx]))
    obtain ⟨hv_sc, hst_sc, hres_sc, hc_sc⟩ := signedScaleProg_spec (w := w) c (p ⟨j, hj⟩) s
    obtain ⟨hv_ad, hst_ad, hres_ad, hc_ad⟩ :=
      signedAddProg_spec (w := w) (c * p ⟨j, hj⟩) (evalLinComb rest p) s
    have hm_j : s.mem (ptBase + j) = Signed.encode (p ⟨j, hj⟩) := hmem j hj
    unfold evalLinCombProg evalLinComb
    simp only [hj, ↓reduceDIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine validHistory_read_bind (by omega) ?_
      rw [hm_j]
      refine validHistory_bind_step hv_sc ?_
      rw [clientState_width, clientResult_width, hst_sc, hres_sc]
      refine validHistory_bind_step hv_tl ?_
      rw [clientState_width, clientResult_width, hst_tl, hres_tl]
      exact hv_ad
    · rw [clientState_bind_read, hm_j, StateTransitionSpec.clientState_bind, hst_sc, hres_sc,
        StateTransitionSpec.clientState_bind, hst_tl, hres_tl]
      exact hst_ad
    · rw [clientResult_bind_read, hm_j, StateTransitionSpec.clientResult_bind, hst_sc, hres_sc,
        StateTransitionSpec.clientResult_bind, hst_tl, hres_tl]
      exact hres_ad
    · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hm_j,
        memoryCost_bind', hc_sc, hst_sc, hres_sc, memoryCost_bind', hst_tl, hres_tl, hc_ad]
      simp only [List.length_cons]
      omega

theorem evalLinCombProg_realizesBounded (pairs : List (ℕ × ℤ)) :
    RealizesBounded .exact (evalLinCombProg pairs) WordEncoding.encode WordEncoding.encode
      (fun w ptBase s ↦
        ∃ M : ℕ, Fits w (2 * (evalLinCombMag pairs * (M + 1)) + 4) ∧ Fits w 2 ∧
          ∀ jc ∈ pairs, Fits w (ptBase + jc.1) ∧
            s.mem (ptBase + jc.1) ≠ 1 ∧ s.mem (ptBase + jc.1) / 2 ≤ M)
      (fun _ _ ↦ 0) := by
  induction pairs with
  | nil =>
    change RealizesBounded .exact (fun _ ↦ pure 0) WordEncoding.encode WordEncoding.encode _ _
    realize
  | cons jc rest ih =>
    rcases jc with ⟨j, c⟩
    have hsc := signedScaleProg_realizesBounded
    have htl := ih
    have had := signedAddProg_realizesBounded
    change RealizesBounded .exact (fun ptBase ↦ do
        let raw ← Memory.read (ptBase + j)
        let scaled ← signedScaleProg ⟨c.natAbs, if c < 0 then 1 else 0, raw⟩
        let tail ← evalLinCombProg rest ptBase
        signedAddProg (scaled, tail))
      WordEncoding.encode WordEncoding.encode _ _
    realize
    all_goals
      obtain ⟨M, hMfit, h2, hpair⟩ := h
      have hhd := hpair (j, c) (by simp)
      have hmag : evalLinCombMag ((j, c) :: rest) = c.natAbs + evalLinCombMag rest := rfl
      have hmul_c : c.natAbs * (s.mem (d + j) / 2) ≤ c.natAbs * M :=
        Nat.mul_le_mul_left _ hhd.2.2
      have hadd_M : evalLinCombMag ((j, c) :: rest) * (M + 1) =
          c.natAbs * (M + 1) + evalLinCombMag rest * (M + 1) := by rw [hmag, Nat.add_mul]
      have hsc_b := signedScaleProg_state_and_bound c hhd.2.1 s
      have htl_b := evalLinCombProg_state_and_bound rest d M s
        (fun x hx ↦ (hpair x (by simp [hx])).2)
    · exact hhd.1
    · exact hMfit.of_le (by nlinarith)
    · exact h2.of_le (by split_ifs <;> omega)
    · exact hMfit.of_le (by nlinarith)
    · exact h2
    · exact ⟨M, hMfit.of_le (by omega), h2,
        fun x hx ↦ by rw [hsc_b.1]; exact hpair x (by simp [hx])⟩
    · rw [hsc_b.1]
      exact hMfit.of_le (by nlinarith [hsc_b.2.2.2, htl_b.2.2.2])

/-! ### Batch Evaluation and Stride-`2 * n` Rank Compression (`fillRawFuncProg`,
  `compressAllFuncsProg`) -/

/-- Arguments for `fillRawFuncProg`: write `raw[i] = evalLinComb pairs P[i]` for `i < n`. -/
structure FillFuncArgs where
  /-- Output raw-value array base address. -/ raw : ℕ
  /-- Ambient dimension `d`. -/ d : ℕ
  /-- Number of input points `n`. -/ n : ℕ

/-- Word-encoding equivalence for `FillFuncArgs`. -/
@[expose] def FillFuncArgs.equiv : FillFuncArgs ≃ (ℕ × ℕ) × ℕ where
  toFun a := ((a.raw, a.d), a.n)
  invFun := fun ((r, d), n) ↦ ⟨r, d, n⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding FillFuncArgs := .ofEquiv FillFuncArgs.equiv

private def fillRawFuncStep (pairs : List (ℕ × ℤ)) (env : FillFuncArgs × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  let v ← evalLinCombProg pairs (2 + env.1.d * env.2)
  Memory.write (env.1.raw + env.2) v
  pure (env.2 + 1)

/-- Evaluate linear functional `pairs` on all `n` input points into `raw[0..n)`. -/
def fillRawFuncProg (pairs : List (ℕ × ℤ)) (args : FillFuncArgs) : Memory.Prog Unit := do
  let _ ← iterate (fillRawFuncStep pairs) args args.n 0
  pure ()

theorem fillRawFuncProg_spec {w d : ℕ} (pairs : List (ℕ × ℤ)) (args : FillFuncArgs)
    {P : List (Fin d → ℤ)} {s : Memory.State}
    (hd : args.d = d) (hn : args.n = P.length)
    (hidx : ∀ jc ∈ pairs, jc.1 < d)
    (hin_fr : 2 + d * P.length ≤ s.frontier)
    (hraw_fr : args.raw + args.n ≤ s.frontier)
    (hdisj : 2 + d * P.length ≤ args.raw)
    (hmem : ∀ p (hp : p < P.length), ∀ j (hj : j < d),
      s.mem (2 + d * p + j) = Signed.encode ((P[p]'hp) ⟨j, hj⟩))
    (hval_fit : ∀ p (hp : p < P.length), Fits w (Signed.encode (evalLinComb pairs (P[p]'hp)))) :
    let s' := (Memory.spec 0).clientState s (fillRawFuncProg pairs args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRawFuncProg pairs args)) ∧
    ModifiesRange args.raw args.n s s' ∧
    (∀ p (hp : p < P.length), s'.mem (args.raw + p) = Signed.encode (evalLinComb pairs (P[p]'hp))) ∧
    memoryCost (fillRawFuncProg pairs args) s ≤ args.n * (pairs.length + 2) := by
  have hloop : ∀ k i₀ t, (hik : i₀ + k = args.n) →
      ModifiesRange args.raw args.n s t →
      (∀ p (hp : p < i₀), t.mem (args.raw + p) =
        Signed.encode (evalLinComb pairs (P[p]'(by omega)))) →
      let t' := (Memory.spec 0).clientState t (iterate (fillRawFuncStep pairs) args k i₀)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate (fillRawFuncStep pairs) args k i₀)) ∧
      ModifiesRange args.raw args.n s t' ∧
      (∀ p (hp : p < P.length),
        t'.mem (args.raw + p) = Signed.encode (evalLinComb pairs (P[p]'hp))) ∧
      memoryCost (iterate (fillRawFuncStep pairs) args k i₀) t ≤ k * (pairs.length + 2) := by
    intro k
    induction k with
    | zero =>
      intro i₀ t hik hmod hpre
      exact ⟨validHistory_pure w t _, hmod, fun p hp ↦ hpre p (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro i₀ t hik hmod hpre
      have hi₀ : i₀ < P.length := by omega
      have hpt_fr : 2 + args.d * i₀ + d ≤ t.frontier := by
        rw [hmod.1, hd]
        have hmul : d * (i₀ + 1) ≤ d * P.length := Nat.mul_le_mul_left d (by omega)
        rw [Nat.mul_succ] at hmul; omega
      have hpt_mem : ∀ j (hj : j < d),
          t.mem (2 + args.d * i₀ + j) = Signed.encode ((P[i₀]'hi₀) ⟨j, hj⟩) := fun j hj ↦ by
        rw [hd]
        have hlt : 2 + d * i₀ + j < 2 + d * P.length := by
          have hmul : d * (i₀ + 1) ≤ d * P.length := Nat.mul_le_mul_left d (by omega)
          rw [Nat.mul_succ] at hmul; omega
        rw [hmod.2 _ (Or.inl (by omega))]
        exact hmem i₀ hi₀ j hj
      obtain ⟨hv_ev, hst_ev, hres_ev, hc_ev⟩ :=
        evalLinCombProg_spec (w := w) pairs (2 + args.d * i₀) (P[i₀]'hi₀) hidx hpt_fr hpt_mem
      let v := Signed.encode (evalLinComb pairs (P[i₀]'hi₀))
      let t₁ : Memory.State := ⟨Function.update t.mem (args.raw + i₀) v, t.frontier⟩
      have hv1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (fillRawFuncStep pairs (args, i₀))) := by
        unfold fillRawFuncStep; dsimp only
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        refine validHistory_bind_step hv_ev ?_
        rw [clientState_width, clientResult_width, hst_ev, hres_ev]
        exact validHistory_write_bind (by rw [hmod.1]; omega) (hval_fit i₀ hi₀)
          (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState t (fillRawFuncStep pairs (args, i₀)) = t₁ := by
        unfold fillRawFuncStep; dsimp only
        rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst_ev, hres_ev,
          clientState_bind_write, StateTransitionSpec.clientState_pure]
      have hres1 : (Memory.spec 0).clientResult t (fillRawFuncStep pairs (args, i₀)) = i₀ + 1 := by
        unfold fillRawFuncStep; dsimp only
        rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_ev, hres_ev,
          clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      have hc1 : memoryCost (fillRawFuncStep pairs (args, i₀)) t ≤ pairs.length + 2 := by
        unfold fillRawFuncStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read,
          memoryCost_bind', hst_ev, memoryCost_bind', memoryCost_write, memoryCost_pure]
        omega
      have hmod1 : ModifiesRange args.raw args.n s t₁ :=
        hmod.trans (ModifiesRange.write (by omega) (by omega))
      have hpre1 : ∀ p (hp : p < i₀ + 1), t₁.mem (args.raw + p) =
          Signed.encode (evalLinComb pairs (P[p]'(by omega))) := fun p hp ↦ by
        by_cases hp_eq : p = i₀
        · subst hp_eq; simp [t₁, v]
        · simp only [t₁, Function.update_of_ne (by omega : args.raw + p ≠ args.raw + i₀)]
          exact hpre p (by omega)
      obtain ⟨hv2, hmod2, hval2, hc2⟩ := ih (i₀ + 1) t₁ (by omega) hmod1 hpre1
      refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hmod2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hval2, ?_⟩
      rw [show iterate (fillRawFuncStep pairs) args (k + 1) i₀ =
          (fillRawFuncStep pairs (args, i₀)).bind (iterate (fillRawFuncStep pairs) args k) from rfl,
        memoryCost_bind, hres1, hst1]
      have hmul : (k + 1) * (pairs.length + 2) = k * (pairs.length + 2) + (pairs.length + 2) := by
        ring
      omega
  obtain ⟨hv, hmod, hval, hc⟩ :=
    hloop args.n 0 s (by omega) (ModifiesRange.refl _ _ _) (fun _ h ↦ by omega)
  unfold fillRawFuncProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hmod,
    by intro p hp; rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hval p hp,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hc⟩

theorem fillRawFuncProg_realizesBounded (pairs : List (ℕ × ℤ)) :
    RealizesBounded .exact (fillRawFuncProg pairs) WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        ∃ M : ℕ,
          (∀ jc ∈ pairs, jc.1 < args.d) ∧
          2 + args.d * args.n ≤ args.raw ∧
          Fits w (2 + args.d * args.n) ∧
          Fits w (args.raw + args.n) ∧
          Fits w (2 * (evalLinCombMag pairs * (M + 1)) + 4) ∧
          Fits w 2 ∧
          (∀ a < 2 + args.d * args.n, 2 ≤ a → s.mem a ≠ 1 ∧ s.mem a / 2 ≤ M))
      (fun _ _ ↦ 0) := by
  have hev := evalLinCombProg_realizesBounded pairs
  unfold fillRawFuncProg
  realize
  obtain ⟨M, hidx, hdisj, hinF, hrawF, hMfit, h2, hM⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun k i t ↦ i + k = d.n ∧ ModifiesRange d.raw d.n s t)
    (fun k i t ⟨hik, hmod⟩ ↦ ?_) ⟨by omega, ModifiesRange.refl _ _ _⟩
  have hlt_i : i < d.n := by omega
  have hbase_le : 2 + d.d * (i + 1) ≤ 2 + d.d * d.n :=
    Nat.add_le_add_left (Nat.mul_le_mul_left d.d (by omega)) 2
  have hmul_s : d.d * (i + 1) = d.d * i + d.d := Nat.mul_succ _ _
  have hM_t : ∀ jc ∈ pairs, Fits w (2 + d.d * i + jc.1) ∧
      t.mem (2 + d.d * i + jc.1) ≠ 1 ∧ t.mem (2 + d.d * i + jc.1) / 2 ≤ M := by
    intro jc hjc
    have hlt := hidx jc hjc
    refine ⟨hinF.of_le (by omega), ?_⟩
    rw [hmod.2 _ (Or.inl (by omega))]
    exact hM (2 + d.d * i + jc.1) (by omega) (by omega)
  have hev_st := (evalLinCombProg_state_and_bound pairs (2 + d.d * i) M t
    (fun jc hjc ↦ (hM_t jc hjc).2)).1
  dsimp only [fillRawFuncStep]
  refine ⟨?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | exact hinF.of_le (by omega)
      | exact hrawF.of_le (by omega)
      | exact ⟨M, hMfit, h2, hM_t⟩
  · rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hev_st,
      clientResult_bind_write, StateTransitionSpec.clientResult_pure]
    omega
  · rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hev_st,
      clientState_bind_write, StateTransitionSpec.clientState_pure]
    exact hmod.trans (ModifiesRange.write (by omega) (by omega))

/-- Arguments for `compressAllFuncsProg`: shared scratch `raw, ord, tmp` (size `n` each) and
output label table block `lblBase` holding `funcs.length` stride-`2 * n` arrays. -/
structure CompressAllArgs where
  /-- Scratch raw-value array base address. -/ raw : ℕ
  /-- Scratch sorted-index array base address. -/ ord : ℕ
  /-- Scratch merge-sort array base address. -/ tmp : ℕ
  /-- Base address for compressed label tables. -/ lblBase : ℕ
  /-- Ambient dimension `d`. -/ d : ℕ
  /-- Number of input points `n`. -/ n : ℕ

/-- Word-encoding equivalence for `CompressAllArgs`. -/
@[expose] def CompressAllArgs.equiv : CompressAllArgs ≃ ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((a.raw, a.ord), a.tmp), a.lblBase), a.d), a.n)
  invFun := fun (((((r, o), t), l), d), n) ↦ ⟨r, o, t, l, d, n⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding CompressAllArgs := .ofEquiv CompressAllArgs.equiv

/-- Evaluate and compress a compile-time list of linear functionals into consecutive stride-`2 * n`
tables starting at `args.lblBase`. -/
def compressAllFuncsProg : List (List (ℕ × ℤ)) → CompressAllArgs → Memory.Prog Unit
  | [], _ => pure ()
  | f :: rest, args => do
    fillRawFuncProg f ⟨args.raw, args.d, args.n⟩
    compressProg ⟨args.raw, args.ord, args.tmp, args.lblBase, args.n⟩
    compressAllFuncsProg rest ⟨args.raw, args.ord, args.tmp, args.lblBase +
      2 * args.n, args.d, args.n⟩

/-- Maximum coefficient L¹ norm over a list of linear functionals. -/
@[expose] def maxLinCombMag : List (List (ℕ × ℤ)) → ℕ
  | [] => 0
  | f :: rest => max (evalLinCombMag f) (maxLinCombMag rest)

/-- Maximum term count over a list of linear functionals. -/
@[expose] def maxLinCombLen : List (List (ℕ × ℤ)) → ℕ
  | [] => 0
  | f :: rest => max f.length (maxLinCombLen rest)

theorem maxLinCombLen_nil : maxLinCombLen [] = 0 := rfl

theorem maxLinCombLen_cons (f : List (ℕ × ℤ)) (rest : List (List (ℕ × ℤ))) :
    maxLinCombLen (f :: rest) = max f.length (maxLinCombLen rest) := rfl

/-- Layout preconditions for `compressAllFuncsProg`. -/
@[expose] def CompressAllValid (funcs : List (List (ℕ × ℤ))) (args : CompressAllArgs)
    (s : Memory.State) : Prop :=
  (∀ f ∈ funcs, ∀ jc ∈ f, jc.1 < args.d) ∧
  2 + args.d * args.n ≤ args.raw ∧
  args.raw + args.n ≤ args.ord ∧
  args.ord + args.n ≤ args.tmp ∧
  args.tmp + args.n ≤ args.lblBase ∧
  args.lblBase + funcs.length * (2 * args.n) ≤ s.frontier

theorem compressAllFuncsProg_spec {w d : ℕ} (funcs : List (List (ℕ × ℤ)))
    (args : CompressAllArgs) {P : List (Fin d → ℤ)} {s : Memory.State}
    (hd : args.d = d) (hn : args.n = P.length)
    (hv : CompressAllValid funcs args s)
    (hwf : Memory.WellFormed w s)
    (hn_fit : Fits w args.n)
    (hmem : ∀ p (hp : p < P.length), ∀ j (hj : j < d),
      s.mem (2 + d * p + j) = Signed.encode ((P[p]'hp) ⟨j, hj⟩))
    (hval_fit : ∀ f ∈ funcs, ∀ p (hp : p < P.length),
      Fits w (Signed.encode (evalLinComb f (P[p]'hp)))) :
    let s' := (Memory.spec 0).clientState s (compressAllFuncsProg funcs args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (compressAllFuncsProg funcs args)) ∧
    s'.frontier = s.frontier ∧
    (∀ a,
      (a < args.raw ∨ args.raw + args.n ≤ a) →
      (a < args.ord ∨ args.ord + args.n ≤ a) →
      (a < args.tmp ∨ args.tmp + args.n ≤ a) →
      (a < args.lblBase ∨ args.lblBase + funcs.length * (2 * args.n) ≤ a) →
      s'.mem a = s.mem a) ∧
    (∀ l < funcs.length, ∀ p < P.length,
      s'.mem (args.lblBase + l * (2 * args.n) + p) < P.length) ∧
    (∀ l (hl : l < funcs.length), ∀ p (hp : p < P.length), ∀ q (hq : q < P.length),
      (s'.mem (args.lblBase + l * (2 * args.n) + p) =
          s'.mem (args.lblBase + l * (2 * args.n) + q) ↔
        evalLinComb (funcs[l]'hl) (P[p]'hp) = evalLinComb (funcs[l]'hl) (P[q]'hq)) ∧
      (s'.mem (args.lblBase + l * (2 * args.n) + p) <
          s'.mem (args.lblBase + l * (2 * args.n) + q) ↔
        evalLinComb (funcs[l]'hl) (P[p]'hp) < evalLinComb (funcs[l]'hl) (P[q]'hq))) ∧
    memoryCost (compressAllFuncsProg funcs args) s ≤
      funcs.length * ((Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) +
        (maxLinCombLen funcs + 6) * args.n + 3) := by
  induction funcs generalizing args s with
  | nil =>
    refine ⟨validHistory_pure w s _, rfl, fun _ _ _ _ _ ↦ rfl,
      fun _ hl ↦ by simp at hl, fun _ hl ↦ by simp at hl, by simp [compressAllFuncsProg]⟩
  | cons f rest ih =>
    obtain ⟨hidx_all, hdisj_in, hro, hot, htl, hfr⟩ := hv
    have hdn_eq : args.d * args.n = d * P.length := by rw [hd, hn]
    have hlen_c : (f :: rest).length * (2 * args.n) = 2 * args.n + rest.length * (2 * args.n) := by
      simp only [List.length_cons, Nat.add_mul, one_mul]; omega
    obtain ⟨hv_ff, hmod_ff, hraw_v, hc_ff⟩ := fillRawFuncProg_spec (w :=
      w) f ⟨args.raw, args.d, args.n⟩
      hd hn (fun jc hjc ↦ hd ▸ hidx_all f (by simp) jc hjc)
      (by omega) (by dsimp only; omega) (by dsimp only; omega) hmem
      (fun p hp ↦ hval_fit f (by simp) p hp)
    dsimp only at hmod_ff hraw_v hc_ff
    let s₁ := (Memory.spec 0).clientState s (fillRawFuncProg f ⟨args.raw, args.d, args.n⟩)
    have hs1_wf : Memory.WellFormed w s₁ := wellFormed_clientState _ hwf hv_ff
    have hcv : CompressValid ⟨args.raw, args.ord, args.tmp, args.lblBase, args.n⟩ s₁ :=
      ⟨by rw [hmod_ff.1]; omega, by dsimp only; rw [hmod_ff.1]; omega,
        by dsimp only; rw [hmod_ff.1]; omega, by dsimp only; rw [hmod_ff.1]; omega,
        by dsimp only; rw [hmod_ff.1]; omega, Or.inl hro, Or.inl (by dsimp only; omega),
        Or.inl (by dsimp only; omega), Or.inl hot, Or.inl (by dsimp only; omega), Or.inl htl⟩
    obtain ⟨hv_cp, hmod_cp, hrk_lt, hrk_eq, hrk_lt_iff, hc_cp⟩ :=
      compressProg_spec (w :=
        w) ⟨args.raw, args.ord, args.tmp, args.lblBase, args.n⟩ hcv hs1_wf hn_fit
    dsimp only at hmod_cp hrk_lt hrk_eq hrk_lt_iff hc_cp
    let s₂ := (Memory.spec 0).clientState s₁
      (compressProg ⟨args.raw, args.ord, args.tmp, args.lblBase, args.n⟩)
    have hs2_wf : Memory.WellFormed w s₂ := wellFormed_clientState _ hs1_wf hv_cp
    have hs2_fr : s₂.frontier = s.frontier := hmod_cp.1.trans hmod_ff.1
    have hs2_in : ∀ p (hp : p < P.length), ∀ j (hj : j < d),
        s₂.mem (2 + d * p + j) = Signed.encode ((P[p]'hp) ⟨j, hj⟩) := fun p hp j hj ↦ by
      have hlt : 2 + d * p + j < 2 + d * P.length := by
        have hmul : d * (p + 1) ≤ d * P.length := Nat.mul_le_mul_left d (by omega)
        rw [Nat.mul_succ] at hmul; omega
      rw [hmod_cp.2 _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        hmod_ff.2 _ (Or.inl (by omega))]
      exact hmem p hp j hj
    let args' : CompressAllArgs :=
      ⟨args.raw, args.ord, args.tmp, args.lblBase + 2 * args.n, args.d, args.n⟩
    have hv_rest : CompressAllValid rest args' s₂ :=
      ⟨fun g hg jc hjc ↦ hidx_all g (by simp [hg]) jc hjc, hdisj_in, hro, hot,
        by dsimp only [args']; omega, by rw [hs2_fr]; dsimp only [args']; omega⟩
    obtain ⟨hv_r, hfr_r, hframe_r, hlt_r, hrel_r, hc_r⟩ :=
      ih args' hd hn hv_rest hs2_wf hn_fit hs2_in (fun g hg p hp ↦ hval_fit g (by simp [hg]) p hp)
    dsimp only [args'] at hfr_r hframe_r hlt_r hrel_r hc_r
    let s₃ := (Memory.spec 0).clientState s₂ (compressAllFuncsProg rest args')
    have hst_all : (Memory.spec 0).clientState s (compressAllFuncsProg (f :: rest) args) = s₃ := by
      unfold compressAllFuncsProg
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
    have hval_all : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (compressAllFuncsProg (f :: rest) args)) := by
      unfold compressAllFuncsProg
      refine validHistory_bind_step hv_ff ?_; rw [clientState_width]
      refine validHistory_bind_step hv_cp ?_; rw [clientState_width]
      exact hv_r
    have hs3_lbl0 : ∀ p < P.length, s₃.mem (args.lblBase + p) = s₂.mem (args.lblBase + p) :=
      fun p hp ↦ hframe_r (args.lblBase + p) (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inr (by omega)) (Or.inl (by omega))
    refine ⟨hval_all, by rw [hst_all, hfr_r, hs2_fr], ?_, ?_, ?_, ?_⟩
    · intro a h1 h2 h3 h4
      have h4a : a < args.lblBase + 2 * args.n ∨
          args.lblBase + 2 * args.n + rest.length * (2 * args.n) ≤ a := by
        rcases h4 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      have h4b : a < args.lblBase ∨ args.lblBase + args.n ≤ a := by
        rcases h4 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      rw [hst_all, hframe_r a h1 h2 h3 h4a, hmod_cp.2 a h2 h3 h4b, hmod_ff.2 a h1]
    · intro l hl p hp
      rw [hst_all]
      cases l with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero]
        rw [hs3_lbl0 p hp, ← hn]
        exact hrk_lt p (hn ▸ hp)
      | succ l =>
        have haddr : args.lblBase + (l + 1) * (2 * args.n) + p =
            args.lblBase + 2 * args.n + l * (2 * args.n) + p := by ring
        rw [haddr]
        exact hlt_r l (by simpa using hl) p hp
    · intro l hl p hp q hq
      rw [hst_all]
      cases l with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
        rw [hs3_lbl0 p hp, hs3_lbl0 q hq]
        have heq_iff := hrk_eq p (hn ▸ hp) q (hn ▸ hq)
        have hlt_iff := hrk_lt_iff p (hn ▸ hp) q (hn ▸ hq)
        rw [hraw_v p hp, hraw_v q hq] at heq_iff hlt_iff
        exact ⟨heq_iff.trans Signed.encode_injective.eq_iff,
          hlt_iff.trans (signedLt_encode_iff _ _)⟩
      | succ l =>
        have haddrP : args.lblBase + (l + 1) * (2 * args.n) + p =
            args.lblBase + 2 * args.n + l * (2 * args.n) + p := by ring
        have haddrQ : args.lblBase + (l + 1) * (2 * args.n) + q =
            args.lblBase + 2 * args.n + l * (2 * args.n) + q := by ring
        rw [haddrP, haddrQ]
        exact hrel_r l (by simpa using hl) p hp q hq
    · unfold compressAllFuncsProg
      rw [memoryCost_bind', memoryCost_bind']
      have hf_len : f.length ≤ maxLinCombLen (f :: rest) := Nat.le_max_left _ _
      have hr_len : maxLinCombLen rest ≤ maxLinCombLen (f :: rest) := Nat.le_max_right _ _
      have hmul_f : args.n * (f.length + 2) ≤ (maxLinCombLen (f :: rest) + 2) * args.n := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right args.n (by omega)
      have hmul_r : rest.length * ((Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) +
            (maxLinCombLen rest + 6) * args.n + 3) ≤
          rest.length * ((Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) +
            (maxLinCombLen (f :: rest) + 6) * args.n + 3) :=
        Nat.mul_le_mul_left _ (by
          have := Nat.mul_le_mul_right args.n
            (show maxLinCombLen rest + 6 ≤ maxLinCombLen (f :: rest) + 6 by omega)
          omega)
      have hstep_sum : (f :: rest).length * ((Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) +
            (maxLinCombLen (f :: rest) + 6) * args.n + 3) =
          ((Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) +
            (maxLinCombLen (f :: rest) + 6) * args.n + 3) +
          rest.length * ((Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) +
            (maxLinCombLen (f :: rest) + 6) * args.n + 3) := by
        simp only [List.length_cons, Nat.add_mul, one_mul]; omega
      have hmul6 : (maxLinCombLen (f :: rest) + 6) * args.n =
          (maxLinCombLen (f :: rest) + 2) * args.n + 4 * args.n := by ring
      change memoryCost (fillRawFuncProg f ⟨args.raw, args.d, args.n⟩) s +
        (memoryCost (compressProg ⟨args.raw, args.ord, args.tmp, args.lblBase, args.n⟩) s₁ +
          memoryCost (compressAllFuncsProg rest
            ⟨args.raw, args.ord, args.tmp, args.lblBase + 2 * args.n, args.d, args.n⟩) s₂) ≤ _
      omega

theorem compressAllFuncsProg_realizesBounded (funcs : List (List (ℕ × ℤ))) :
    RealizesBounded .exact (compressAllFuncsProg funcs) WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        ∃ M : ℕ,
          CompressAllValid funcs args s ∧
          Fits w (args.lblBase + funcs.length * (2 * args.n)) ∧
          Fits w (3 * args.n + 2) ∧
          Fits w (2 * (maxLinCombMag funcs * (M + 1)) + 4) ∧
          (∀ a < 2 + args.d * args.n, 2 ≤ a → s.mem a ≠ 1 ∧ s.mem a / 2 ≤ M))
      (fun _ _ ↦ 0) := by
  induction funcs with
  | nil =>
    change RealizesBounded .exact (fun _ ↦ pure ()) WordEncoding.encode WordEncoding.encode _ _
    realize
  | cons f rest ih =>
    have hff := fillRawFuncProg_realizesBounded f
    have hcp := compressProg_realizesBounded
    have hrec := ih
    change RealizesBounded .exact (fun (args : CompressAllArgs) ↦ do
        fillRawFuncProg f ⟨args.raw, args.d, args.n⟩
        compressProg ⟨args.raw, args.ord, args.tmp, args.lblBase, args.n⟩
        compressAllFuncsProg rest
          ⟨args.raw, args.ord, args.tmp, args.lblBase + 2 * args.n, args.d, args.n⟩)
      WordEncoding.encode WordEncoding.encode _ _
    realize
    all_goals
      obtain ⟨M, ⟨hidx, hdisj, hro, hot, htl, hfr⟩, hlblF, h3nF, hMF, hM⟩ := h
      have hlen_c : (f :: rest).length * (2 * d.n) = 2 * d.n + rest.length * (2 * d.n) := by
        simp only [List.length_cons, Nat.add_mul, one_mul]; omega
      have hf_mag : evalLinCombMag f ≤ maxLinCombMag (f :: rest) := Nat.le_max_left _ _
      have hr_mag : maxLinCombMag rest ≤ maxLinCombMag (f :: rest) := Nat.le_max_right _ _
    · exact ⟨M, hidx f (by simp), hdisj, hlblF.of_le (by omega), hlblF.of_le (by omega),
        hMF.of_le (by nlinarith), h3nF.of_le (by omega), hM⟩
    · exact h3nF.of_le (by omega)
    · exact hlblF.of_le (by omega)
    · exact hlblF.of_le (by omega)
    · exact hlblF.of_le (by omega)
    · exact hlblF.of_le (by omega)
    · exact h3nF.of_le (by omega)
    · have hmod_ff : ModifiesRange d.raw d.n s
          ((Memory.spec 0).clientState s (fillRawFuncProg f ⟨d.raw, d.d, d.n⟩)) := by
        have hloop_m : ∀ k i t, i + k = d.n → ModifiesRange d.raw d.n s t →
            ModifiesRange d.raw d.n s
              ((Memory.spec 0).clientState t (iterate (fillRawFuncStep f) ⟨d.raw, d.d,
                d.n⟩ k i)) := by
          intro k; induction k with
          | zero => intro _ _ _ hm; exact hm
          | succ k ihk =>
            intro i t hik hm
            rw [clientState_iterate_succ]
            have hst_ev := (evalLinCombProg_state_and_bound f (2 + d.d * i) M t
              (fun jc hjc ↦ by
                have hlt := hidx f (by simp) jc hjc
                have hm_le : d.d * (i + 1) ≤ d.d * d.n := Nat.mul_le_mul_left d.d (by omega)
                rw [Nat.mul_succ] at hm_le
                rw [hm.2 _ (Or.inl (by omega))]
                exact hM (2 + d.d * i + jc.1) (by omega) (by omega))).1
            have hstep_m : ModifiesRange d.raw d.n t
                ((Memory.spec 0).clientState t (fillRawFuncStep f (⟨d.raw, d.d, d.n⟩, i))) := by
              unfold fillRawFuncStep; dsimp only
              rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst_ev,
                clientState_bind_write, StateTransitionSpec.clientState_pure]
              exact ModifiesRange.write (by omega) (by omega)
            have hstep_r : (Memory.spec 0).clientResult t
                (fillRawFuncStep f (⟨d.raw, d.d, d.n⟩, i)) = i + 1 := by
              unfold fillRawFuncStep; dsimp only
              rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_ev,
                clientResult_bind_write, StateTransitionSpec.clientResult_pure]
            rw [hstep_r]
            exact ihk (i + 1) _ (by omega) (hm.trans hstep_m)
        unfold fillRawFuncProg
        rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        exact hloop_m d.n 0 s (by omega) (ModifiesRange.refl _ _ _)
      exact ⟨by rw [hmod_ff.1]; omega, by dsimp only; rw [hmod_ff.1]; omega,
        by dsimp only; rw [hmod_ff.1]; omega, by dsimp only; rw [hmod_ff.1]; omega,
        by dsimp only; rw [hmod_ff.1]; omega, Or.inl hro, Or.inl (by dsimp only; omega),
        Or.inl (by dsimp only; omega), Or.inl hot, Or.inl (by dsimp only; omega), Or.inl htl⟩
    · exact hlblF.of_le (by omega)
    · let s₁ := (Memory.spec 0).clientState s (fillRawFuncProg f ⟨d.raw, d.d, d.n⟩)
      have hff_res : ModifiesRange d.raw d.n s s₁ ∧ Memory.WellFormed w s₁ := by
        have hloop_m : ∀ k i t, i + k = d.n → ModifiesRange d.raw d.n s t →
            Memory.WellFormed w t →
            ModifiesRange d.raw d.n s
              ((Memory.spec 0).clientState t (iterate (fillRawFuncStep f) ⟨d.raw, d.d,
                d.n⟩ k i)) ∧
            Memory.WellFormed w
              ((Memory.spec 0).clientState t (iterate (fillRawFuncStep f) ⟨d.raw, d.d,
                d.n⟩ k i)) := by
          intro k; induction k with
          | zero => intro _ _ _ hm hwf; exact ⟨hm, hwf⟩
          | succ k ihk =>
            intro i t hik hm hwf
            rw [clientState_iterate_succ]
            have hev_b := evalLinCombProg_state_and_bound f (2 + d.d * i) M t
              (fun jc hjc ↦ by
                have hlt := hidx f (by simp) jc hjc
                have hm_le : d.d * (i + 1) ≤ d.d * d.n := Nat.mul_le_mul_left d.d (by omega)
                rw [Nat.mul_succ] at hm_le
                rw [hm.2 _ (Or.inl (by omega))]
                exact hM (2 + d.d * i + jc.1) (by omega) (by omega))
            have hstep_m : ModifiesRange d.raw d.n t
                ((Memory.spec 0).clientState t (fillRawFuncStep f (⟨d.raw, d.d, d.n⟩, i))) := by
              unfold fillRawFuncStep; dsimp only
              rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hev_b.1,
                clientState_bind_write, StateTransitionSpec.clientState_pure]
              exact ModifiesRange.write (by omega) (by omega)
            have hstep_wf : Memory.WellFormed w
                ((Memory.spec 0).clientState t (fillRawFuncStep f (⟨d.raw, d.d, d.n⟩, i))) := by
              unfold fillRawFuncStep; dsimp only
              rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hev_b.1,
                clientState_bind_write, StateTransitionSpec.clientState_pure]
              refine ⟨hwf.1, fun a ↦ ?_⟩
              by_cases ha : a = d.raw + i
              · subst ha; simp only [Function.update_self]
                exact hMF.of_le (by nlinarith [hev_b.2.2.2])
              · simp only [Function.update_of_ne ha]; exact hwf.2 a
            have hstep_r : (Memory.spec 0).clientResult t
                (fillRawFuncStep f (⟨d.raw, d.d, d.n⟩, i)) = i + 1 := by
              unfold fillRawFuncStep; dsimp only
              rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hev_b.1,
                clientResult_bind_write, StateTransitionSpec.clientResult_pure]
            rw [hstep_r]
            exact ihk (i + 1) _ (by omega) (hm.trans hstep_m) hstep_wf
        dsimp only [s₁]; unfold fillRawFuncProg
        rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        exact hloop_m d.n 0 s (by omega) (ModifiesRange.refl _ _ _) hmem
      have hmod_ff : ModifiesRange d.raw d.n s s₁ := hff_res.1
      have hs1_wf : Memory.WellFormed w s₁ := hff_res.2
      have hcv : CompressValid ⟨d.raw, d.ord, d.tmp, d.lblBase, d.n⟩ s₁ :=
        ⟨by rw [hmod_ff.1]; omega, by dsimp only; rw [hmod_ff.1]; omega,
          by dsimp only; rw [hmod_ff.1]; omega, by dsimp only; rw [hmod_ff.1]; omega,
          by dsimp only; rw [hmod_ff.1]; omega, Or.inl hro, Or.inl (by dsimp only; omega),
          Or.inl (by dsimp only; omega), Or.inl hot, Or.inl (by dsimp only; omega), Or.inl htl⟩
      obtain ⟨_, hmod_cp, _, _, _, _⟩ :=
        compressProg_spec (w := w) ⟨d.raw, d.ord, d.tmp, d.lblBase, d.n⟩ hcv hs1_wf
          (h3nF.of_le (by dsimp only; omega))
      dsimp only at hmod_cp
      refine ⟨M, ⟨fun g hg jc hjc ↦ hidx g (by simp [hg]) jc hjc, hdisj, hro, hot,
          by dsimp only; omega, by dsimp only; rw [hmod_cp.1, hmod_ff.1]; omega⟩,
        hlblF.of_le (by omega), h3nF, hMF.of_le (by nlinarith), fun a ha1 ha2 ↦ ?_⟩
      rw [hmod_cp.2 a (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        hmod_ff.2 a (Or.inl (by omega))]
      exact hM a ha1 ha2

/-! ### Query-Half Population Helpers (`fillQueryFromIdxProg`, `fillQueryFromMatchProg`) -/

/-- Arguments for populating the query half `lbl[n..n+q)` from a source array `src[0..q)`. -/
structure FillQueryArgs where
  /-- Source index/match array base address. -/ src : ℕ
  /-- Target label table base address. -/ lbl : ℕ
  /-- Number of input points `n`. -/ n : ℕ
  /-- Number of queries `q`. -/ q : ℕ

/-- Word-encoding equivalence for `FillQueryArgs`. -/
@[expose] def FillQueryArgs.equiv : FillQueryArgs ≃ ((ℕ × ℕ) × ℕ) × ℕ where
  toFun a := (((a.src, a.lbl), a.n), a.q)
  invFun := fun (((s, l), n), q) ↦ ⟨s, l, n, q⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding FillQueryArgs := .ofEquiv FillQueryArgs.equiv

private def fillQueryIdxStep (env : FillQueryArgs × ℕ) : Memory.Prog ℕ := do
  let p ← Memory.read (env.1.src + env.2)
  let key ← Memory.read (env.1.lbl + p)
  Memory.write (env.1.lbl + (env.1.n + env.2)) key
  pure (env.2 + 1)

/-- Copy `lbl[src[t]]` into `lbl[n + t]` for `0 ≤ t < q`. -/
def fillQueryFromIdxProg (args : FillQueryArgs) : Memory.Prog Unit := do
  let _ ← iterate fillQueryIdxStep args args.q 0
  pure ()

theorem fillQueryFromIdxProg_spec {w : ℕ} (args : FillQueryArgs) {s : Memory.State}
    (hsrc_fr : args.src + args.q ≤ s.frontier)
    (hlbl_fr : args.lbl + (args.n + args.q) ≤ s.frontier)
    (hdisj : args.src + args.q ≤ args.lbl + args.n ∨ args.lbl + (args.n + args.q) ≤ args.src)
    (hsrc_lt : ∀ t < args.q, s.mem (args.src + t) < args.n)
    (hwf : Memory.WellFormed w s) :
    let s' := (Memory.spec 0).clientState s (fillQueryFromIdxProg args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillQueryFromIdxProg args)) ∧
    ModifiesRange (args.lbl + args.n) args.q s s' ∧
    (∀ t < args.q, s'.mem (args.lbl + (args.n + t)) = s.mem (args.lbl + s.mem (args.src + t))) ∧
    memoryCost (fillQueryFromIdxProg args) s ≤ 3 * args.q := by
  have hloop : ∀ k t₀ u, t₀ + k = args.q →
      ModifiesRange (args.lbl + args.n) args.q s u →
      (∀ t < t₀, u.mem (args.lbl + (args.n + t)) = s.mem (args.lbl + s.mem (args.src + t))) →
      let u' := (Memory.spec 0).clientState u (iterate fillQueryIdxStep args k t₀)
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate fillQueryIdxStep args k t₀)) ∧
      ModifiesRange (args.lbl + args.n) args.q s u' ∧
      (∀ t < args.q, u'.mem (args.lbl + (args.n + t)) = s.mem (args.lbl + s.mem (args.src + t))) ∧
      memoryCost (iterate fillQueryIdxStep args k t₀) u ≤ 3 * k := by
    intro k
    induction k with
    | zero =>
      intro t₀ u ht hm hp
      exact ⟨validHistory_pure w u _, hm, fun t h ↦ hp t (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro t₀ u ht hm hp
      have ht₀ : t₀ < args.q := by omega
      have hsrc_u : u.mem (args.src + t₀) = s.mem (args.src + t₀) :=
        hm.2 _ (by rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      have hp_lt : s.mem (args.src + t₀) < args.n := hsrc_lt t₀ ht₀
      have hlbl_u : u.mem (args.lbl + s.mem (args.src + t₀)) =
          s.mem (args.lbl + s.mem (args.src + t₀)) := hm.2 _ (Or.inl (by omega))
      let v := s.mem (args.lbl + s.mem (args.src + t₀))
      let u₁ : Memory.State := ⟨Function.update u.mem (args.lbl + (args.n + t₀)) v, u.frontier⟩
      have hv1 : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (fillQueryIdxStep (args, t₀))) := by
        unfold fillQueryIdxStep; dsimp only
        refine validHistory_read_bind (by rw [hm.1]; omega) ?_
        rw [hsrc_u]
        refine validHistory_read_bind (by rw [hm.1]; omega) ?_
        rw [hlbl_u]
        exact validHistory_write_bind (by rw [hm.1]; omega) (hwf.2 _) (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState u (fillQueryIdxStep (args, t₀)) = u₁ := by
        unfold fillQueryIdxStep
        rw [clientState_bind_read, hsrc_u, clientState_bind_read, hlbl_u,
          clientState_bind_write, StateTransitionSpec.clientState_pure]
      have hres1 : (Memory.spec 0).clientResult u (fillQueryIdxStep (args, t₀)) = t₀ + 1 := rfl
      have hc1 : memoryCost (fillQueryIdxStep (args, t₀)) u = 3 := by
        unfold fillQueryIdxStep
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hm1 : ModifiesRange (args.lbl + args.n) args.q s u₁ :=
        hm.trans (ModifiesRange.write (by omega) (by omega))
      have hp1 : ∀ t < t₀ + 1, u₁.mem (args.lbl + (args.n + t)) =
          s.mem (args.lbl + s.mem (args.src + t)) := fun t h ↦ by
        by_cases hteq : t = t₀
        · subst hteq; simp [u₁, v]
        · simp only [u₁, Function.update_of_ne (by omega :
            args.lbl + (args.n + t) ≠ args.lbl + (args.n + t₀))]
          exact hp t (by omega)
      obtain ⟨hv2, hm2, hp2, hc2⟩ := ih (t₀ + 1) u₁ (by omega) hm1 hp1
      refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hp2, ?_⟩
      rw [show iterate fillQueryIdxStep args (k + 1) t₀ =
          (fillQueryIdxStep (args, t₀)).bind (iterate fillQueryIdxStep args k) from rfl,
        memoryCost_bind, hres1, hst1]
      omega
  obtain ⟨hv, hm, hp, hc⟩ :=
    hloop args.q 0 s (by omega) (ModifiesRange.refl _ _ _) (fun _ h ↦ by omega)
  unfold fillQueryFromIdxProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hm,
    by intro t ht; rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hp t ht,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hc⟩

theorem fillQueryFromIdxProg_realizesBounded :
    RealizesBounded .exact fillQueryFromIdxProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w (args.src + args.q) ∧
        Fits w (args.lbl + (args.n + args.q)) ∧
        (args.src + args.q ≤ args.lbl + args.n ∨ args.lbl + (args.n + args.q) ≤ args.src) ∧
        (∀ t < args.q, s.mem (args.src + t) < args.n))
      (fun _ _ ↦ 0) := by
  unfold fillQueryFromIdxProg
  realize
  obtain ⟨hsrcF, hlblF, hdisj, hlt⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun k t u ↦ t + k = d.q ∧ ModifiesRange (d.lbl + d.n) d.q s u)
    (fun k t u ⟨htk, hm⟩ ↦ ?_) ⟨by omega, ModifiesRange.refl _ _ _⟩
  have hu_src : u.mem (d.src + t) = s.mem (d.src + t) :=
    hm.2 _ (by rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
  have hp_lt : u.mem (d.src + t) < d.n := by rw [hu_src]; exact hlt t (by omega)
  dsimp only [fillQueryIdxStep]
  refine ⟨?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hsrcF.of_le (by omega) | exact hlblF.of_le (by omega)
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
      StateTransitionSpec.clientResult_pure]; omega
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
      StateTransitionSpec.clientState_pure]
    exact hm.trans (ModifiesRange.write (by omega) (by omega))

private def fillQueryMatchStep (env : FillQueryArgs × ℕ) : Memory.Prog ℕ := do
  let m ← Memory.read (env.1.src + env.2)
  if m = 0 then
    Memory.write (env.1.lbl + (env.1.n + env.2)) 0
    pure (env.2 + 1)
  else
    let key ← Memory.read (env.1.lbl + (m - 1))
    Memory.write (env.1.lbl + (env.1.n + env.2)) key
    pure (env.2 + 1)

/-- Copy `if src[t] = 0 then 0 else lbl[src[t] - 1]` into `lbl[n + t]` for `0 ≤ t < q`. -/
def fillQueryFromMatchProg (args : FillQueryArgs) : Memory.Prog Unit := do
  let _ ← iterate fillQueryMatchStep args args.q 0
  pure ()

theorem fillQueryFromMatchProg_spec {w : ℕ} (args : FillQueryArgs) {s : Memory.State}
    (hsrc_fr : args.src + args.q ≤ s.frontier)
    (hlbl_fr : args.lbl + (args.n + args.q) ≤ s.frontier)
    (hdisj : args.src + args.q ≤ args.lbl + args.n ∨ args.lbl + (args.n + args.q) ≤ args.src)
    (hsrc_le : ∀ t < args.q, s.mem (args.src + t) ≤ args.n)
    (hwf : Memory.WellFormed w s) :
    let s' := (Memory.spec 0).clientState s (fillQueryFromMatchProg args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillQueryFromMatchProg args)) ∧
    ModifiesRange (args.lbl + args.n) args.q s s' ∧
    (∀ t < args.q, s'.mem (args.lbl + (args.n + t)) =
      if s.mem (args.src + t) = 0 then 0 else s.mem (args.lbl + (s.mem (args.src + t) - 1))) ∧
    memoryCost (fillQueryFromMatchProg args) s ≤ 3 * args.q := by
  have hloop : ∀ k t₀ u, t₀ + k = args.q →
      ModifiesRange (args.lbl + args.n) args.q s u →
      (∀ t < t₀, u.mem (args.lbl + (args.n + t)) =
        if s.mem (args.src + t) = 0 then 0 else s.mem (args.lbl + (s.mem (args.src + t) - 1))) →
      let u' := (Memory.spec 0).clientState u (iterate fillQueryMatchStep args k t₀)
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate fillQueryMatchStep args k t₀)) ∧
      ModifiesRange (args.lbl + args.n) args.q s u' ∧
      (∀ t < args.q, u'.mem (args.lbl + (args.n + t)) =
        if s.mem (args.src + t) = 0 then 0 else s.mem (args.lbl + (s.mem (args.src + t) - 1))) ∧
      memoryCost (iterate fillQueryMatchStep args k t₀) u ≤ 3 * k := by
    intro k
    induction k with
    | zero =>
      intro t₀ u ht hm hp
      exact ⟨validHistory_pure w u _, hm, fun t h ↦ hp t (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro t₀ u ht hm hp
      have ht₀ : t₀ < args.q := by omega
      have hsrc_u : u.mem (args.src + t₀) = s.mem (args.src + t₀) :=
        hm.2 _ (by rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      have hm_le : s.mem (args.src + t₀) ≤ args.n := hsrc_le t₀ ht₀
      let v := if s.mem (args.src + t₀) = 0 then 0
        else s.mem (args.lbl + (s.mem (args.src + t₀) - 1))
      let u₁ : Memory.State := ⟨Function.update u.mem (args.lbl + (args.n + t₀)) v, u.frontier⟩
      have hv1 : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (fillQueryMatchStep (args, t₀))) := by
        unfold fillQueryMatchStep; dsimp only
        refine validHistory_read_bind (by rw [hm.1]; omega) ?_
        rw [hsrc_u]
        split_ifs with hm0
        · exact validHistory_write_bind (by rw [hm.1]; omega) (fits_zero w)
            (validHistory_pure w _ _)
        · have hlbl_u : u.mem (args.lbl + (s.mem (args.src + t₀) - 1)) =
              s.mem (args.lbl + (s.mem (args.src + t₀) - 1)) := hm.2 _ (Or.inl (by omega))
          refine validHistory_read_bind (by rw [hm.1]; omega) ?_
          rw [hlbl_u]
          exact validHistory_write_bind (by rw [hm.1]; omega) (hwf.2 _) (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState u (fillQueryMatchStep (args, t₀)) = u₁ := by
        unfold fillQueryMatchStep
        rw [clientState_bind_read, hsrc_u]
        split_ifs with hm0
        · rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
          simp [u₁, v, hm0]
        · have hlbl_u : u.mem (args.lbl + (s.mem (args.src + t₀) - 1)) =
              s.mem (args.lbl + (s.mem (args.src + t₀) - 1)) := hm.2 _ (Or.inl (by omega))
          rw [clientState_bind_read, hlbl_u, clientState_bind_write,
            StateTransitionSpec.clientState_pure]
          simp [u₁, v, hm0]
      have hres1 : (Memory.spec 0).clientResult u (fillQueryMatchStep (args, t₀)) = t₀ + 1 := by
        unfold fillQueryMatchStep
        rw [clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
        · rw [clientResult_bind_read, clientResult_bind_write,
            StateTransitionSpec.clientResult_pure]
      have hc1 : memoryCost (fillQueryMatchStep (args, t₀)) u ≤ 3 := by
        unfold fillQueryMatchStep
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs <;>
          simp only [memoryCost_bind', memoryCost_read, clientResult_read,
            memoryCost_write, memoryCost_pure] <;>
          omega
      have hm1 : ModifiesRange (args.lbl + args.n) args.q s u₁ :=
        hm.trans (ModifiesRange.write (by omega) (by omega))
      have hp1 : ∀ t < t₀ + 1, u₁.mem (args.lbl + (args.n + t)) =
          if s.mem (args.src + t) = 0 then 0 else s.mem (args.lbl + (s.mem (args.src + t) - 1)) :=
        fun t h ↦ by
          by_cases hteq : t = t₀
          · subst hteq; simp [u₁, v]
          · simp only [u₁, Function.update_of_ne (by omega :
              args.lbl + (args.n + t) ≠ args.lbl + (args.n + t₀))]
            exact hp t (by omega)
      obtain ⟨hv2, hm2, hp2, hc2⟩ := ih (t₀ + 1) u₁ (by omega) hm1 hp1
      refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hp2, ?_⟩
      rw [show iterate fillQueryMatchStep args (k + 1) t₀ =
          (fillQueryMatchStep (args, t₀)).bind (iterate fillQueryMatchStep args k) from rfl,
        memoryCost_bind, hres1, hst1]
      omega
  obtain ⟨hv, hm, hp, hc⟩ :=
    hloop args.q 0 s (by omega) (ModifiesRange.refl _ _ _) (fun _ h ↦ by omega)
  unfold fillQueryFromMatchProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hm,
    by intro t ht; rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hp t ht,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hc⟩

theorem fillQueryFromMatchProg_realizesBounded :
    RealizesBounded .exact fillQueryFromMatchProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w (args.src + args.q) ∧
        Fits w (args.lbl + (args.n + args.q)) ∧
        Fits w 1 ∧
        (args.src + args.q ≤ args.lbl + args.n ∨ args.lbl + (args.n + args.q) ≤ args.src) ∧
        (∀ t < args.q, s.mem (args.src + t) ≤ args.n))
      (fun _ _ ↦ 0) := by
  unfold fillQueryFromMatchProg
  realize
  obtain ⟨hsrcF, hlblF, h1, hdisj, hle⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun k t u ↦ t + k = d.q ∧ ModifiesRange (d.lbl + d.n) d.q s u)
    (fun k t u ⟨htk, hm⟩ ↦ ?_) ⟨by omega, ModifiesRange.refl _ _ _⟩
  have hu_src : u.mem (d.src + t) = s.mem (d.src + t) :=
    hm.2 _ (by rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
  have hm_le : u.mem (d.src + t) ≤ d.n := by rw [hu_src]; exact hle t (by omega)
  dsimp only [fillQueryMatchStep]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hsrcF.of_le (by omega), ?_⟩
    split_ifs
    · repeat' apply And.intro
      all_goals first | exact hsrcF.of_le (by omega) | exact hlblF.of_le (by omega)
    · repeat' apply And.intro
      all_goals first
        | exact hsrcF.of_le (by omega) | exact hlblF.of_le (by omega) | omega
  · rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]; omega
    · rw [clientResult_bind_read, clientResult_bind_write,
        StateTransitionSpec.clientResult_pure]; omega
  · rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
      exact hm.trans (ModifiesRange.write (by omega) (by omega))
    · rw [clientState_bind_read, clientState_bind_write, StateTransitionSpec.clientState_pure]
      exact hm.trans (ModifiesRange.write (by omega) (by omega))

/-! ### General `d`-Key Batched Dictionary Lookup (`lookupDProg`) -/

/-- Arguments for `lookupDProg`: caller pre-populates `keyPtrs[0..d)` with base addresses of
`d` key arrays of length `n + q` (values `< n`). -/
structure LookupDArgs where
  /-- Radix-sort index buffer base address. -/ arr : ℕ
  /-- Radix-sort scratch buffer base address. -/ tmp : ℕ
  /-- Counting-sort histogram buffer base address. -/ cnt : ℕ
  /-- Key-pointer array base address. -/ keyPtrs : ℕ
  /-- Output match array base address. -/ matchOut : ℕ
  /-- Number of lookup keys `d`. -/ d : ℕ
  /-- Number of input points `n`. -/ n : ℕ
  /-- Number of queries `q`. -/ q : ℕ

/-- Word-encoding equivalence for `LookupDArgs`. -/
@[expose] def LookupDArgs.equiv :
    LookupDArgs ≃ ((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((((a.arr, a.tmp), a.cnt), a.keyPtrs), a.matchOut), a.d), a.n), a.q)
  invFun := fun (((((((a, t), c), kp), mo), d), n), q) ↦ ⟨a, t, c, kp, mo, d, n, q⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding LookupDArgs := .ofEquiv LookupDArgs.equiv

/-- Resolve `q` `d`-key queries (`n .. n + q - 1`) against `n` input points (`0 .. n - 1`)
in `O(d · (n + q))` memory operations and zero dynamic allocation. -/
def lookupDProg (args : LookupDArgs) : Memory.Prog Unit := do
  initIotaProg ⟨args.arr, args.n + args.q⟩
  radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, args.n + args.q, args.n⟩
  sweepMatchProg ⟨args.arr, args.keyPtrs, args.matchOut, args.d, args.n, args.q⟩

/-- Entry preconditions for `lookupDProg`. -/
@[expose] def LookupDValid (args : LookupDArgs) (s : Memory.State) : Prop :=
  let m := args.n + args.q
  args.arr + m ≤ s.frontier ∧
  args.tmp + m ≤ s.frontier ∧
  args.cnt + args.n ≤ s.frontier ∧
  args.keyPtrs + args.d ≤ s.frontier ∧
  args.matchOut + args.q ≤ s.frontier ∧
  (args.arr + m ≤ args.tmp ∨ args.tmp + m ≤ args.arr) ∧
  (args.arr + m ≤ args.cnt ∨ args.cnt + args.n ≤ args.arr) ∧
  (args.tmp + m ≤ args.cnt ∨ args.cnt + args.n ≤ args.tmp) ∧
  (args.arr + m ≤ args.keyPtrs ∨ args.keyPtrs + args.d ≤ args.arr) ∧
  (args.tmp + m ≤ args.keyPtrs ∨ args.keyPtrs + args.d ≤ args.tmp) ∧
  (args.cnt + args.n ≤ args.keyPtrs ∨ args.keyPtrs + args.d ≤ args.cnt) ∧
  (args.arr + m ≤ args.matchOut ∨ args.matchOut + args.q ≤ args.arr) ∧
  (args.keyPtrs + args.d ≤ args.matchOut ∨ args.matchOut + args.q ≤ args.keyPtrs) ∧
  (∀ c < args.d,
    let kp := s.mem (args.keyPtrs + c)
    kp + m ≤ s.frontier ∧
    (kp + m ≤ args.arr ∨ args.arr + m ≤ kp) ∧
    (kp + m ≤ args.tmp ∨ args.tmp + m ≤ kp) ∧
    (kp + m ≤ args.cnt ∨ args.cnt + args.n ≤ kp) ∧
    (kp + m ≤ args.matchOut ∨ args.matchOut + args.q ≤ kp) ∧
    (∀ x < m, s.mem (kp + x) < args.n))

private theorem lookupD_phases {w : ℕ} (args : LookupDArgs) {s : Memory.State}
    (hv : LookupDValid args s) (hwf : Memory.WellFormed w s)
    (hm_fit : Fits w (args.n + args.q)) :
    let m := args.n + args.q
    let s₁ := (Memory.spec 0).clientState s (initIotaProg ⟨args.arr, m⟩)
    let s₂ := (Memory.spec 0).clientState s₁
      (radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, m, args.n⟩)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (initIotaProg ⟨args.arr, m⟩)) ∧
    RadixSortValid ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, m, args.n⟩ s₁ ∧
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁
      (radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, m, args.n⟩)) ∧
    SweepMatchValid ⟨args.arr, args.keyPtrs, args.matchOut, args.d, args.n, args.q⟩ s₂ ∧
    s₂.frontier = s.frontier ∧
    (∀ a,
      (a < args.arr ∨ args.arr + m ≤ a) →
      (a < args.tmp ∨ args.tmp + m ≤ a) →
      (a < args.cnt ∨ args.cnt + args.n ≤ a) →
      s₂.mem a = s.mem a) ∧
    (∀ c < args.d, s₂.mem (args.keyPtrs + c) = s.mem (args.keyPtrs + c)) ∧
    (∀ c < args.d, ∀ x < m,
      s₂.mem (s₂.mem (args.keyPtrs + c) + x) = s.mem (s.mem (args.keyPtrs + c) + x)) ∧
    memoryCost (initIotaProg ⟨args.arr, m⟩) s ≤ m ∧
    memoryCost (radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, m,
      args.n⟩) s₁
      ≤ args.d * (3 * args.n + 11 * m + 1) := by
  intro m
  obtain ⟨ha_fr, ht_fr, hc_fr, hkp_fr, hmo_fr, hat, hac, htc, hakp, htkp, hckp, hamo, hkpmo,
    hk_all⟩ :=
    hv
  dsimp only [m] at *
  obtain ⟨hv_io, hmod_io, hio_val, hc_io⟩ :=
    initIotaProg_spec (w := w) ⟨args.arr, m⟩ ha_fr hm_fit
  dsimp only at hmod_io hio_val hc_io
  let s₁ := (Memory.spec 0).clientState s (initIotaProg ⟨args.arr, m⟩)
  have hwf1 : Memory.WellFormed w s₁ := wellFormed_clientState _ hwf hv_io
  have hkp_s1 : ∀ c < args.d, s₁.mem (args.keyPtrs + c) = s.mem (args.keyPtrs + c) := fun c hc ↦
    hmod_io.2 _ (by rcases hakp with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
  have hkey_s1 : ∀ c < args.d, ∀ x < m,
      s₁.mem (s₁.mem (args.keyPtrs + c) + x) = s.mem (s.mem (args.keyPtrs + c) + x) := by
    intro c hc x hx
    rw [hkp_s1 c hc]
    have hda := (hk_all c hc).2.1
    exact hmod_io.2 _ (by
      rcases hda with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
  have hrsv : RadixSortValid ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, m,
    args.n⟩ s₁ := by
    refine ⟨by rw [hmod_io.1]; exact ha_fr, by rw [hmod_io.1]; exact ht_fr,
      by rw [hmod_io.1]; exact hc_fr, by rw [hmod_io.1]; exact hkp_fr,
      hat, hac, htc, Or.symm hakp, Or.symm htkp, Or.symm hckp, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp_s1 c hc, hio_val i hi, hmod_io.1]
      have := (hk_all c hc).1; omega
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp_s1 c hc, hio_val i hi]
      rcases (hk_all c hc).2.1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp_s1 c hc, hio_val i hi]
      rcases (hk_all c hc).2.2.1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp_s1 c hc, hio_val i hi]
      rcases (hk_all c hc).2.2.2.1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hio_val i hi, hkey_s1 c hc i hi]
      exact (hk_all c hc).2.2.2.2.2 i hi
  obtain ⟨hv_rs, hmod_rs, ⟨σ, hσ_eq, hσ_sort⟩, hc_rs⟩ :=
    radixSortMultiProg_spec (w := w) ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, m, args.n⟩
      hrsv hwf1 hm_fit
  dsimp only at hmod_rs hσ_eq hσ_sort hc_rs
  let s₂ := (Memory.spec 0).clientState s₁
    (radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, m, args.n⟩)
  have hkp_s2 : ∀ c < args.d, s₂.mem (args.keyPtrs + c) = s.mem (args.keyPtrs + c) := fun c hc ↦ by
    rw [hmod_rs.2 _
        (by rcases hakp with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
        (by rcases hckp with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
        (by rcases htkp with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)]),
      hkp_s1 c hc]
  have hkey_s2 : ∀ c < args.d, ∀ x < m,
      s₂.mem (s₂.mem (args.keyPtrs + c) + x) = s.mem (s.mem (args.keyPtrs + c) + x) := by
    intro c hc x hx
    rw [hkp_s2 c hc]
    obtain ⟨_, hda, hdt, hdc, _, _⟩ := hk_all c hc
    rw [hmod_rs.2 _
        (by rcases hda with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases hdc with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases hdt with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
    have h1 := hkey_s1 c hc x hx
    rwa [hkp_s1 c hc] at h1
  have hsmv : SweepMatchValid ⟨args.arr, args.keyPtrs, args.matchOut, args.d, args.n,
    args.q⟩ s₂ := by
    refine ⟨by rw [hmod_rs.1, hmod_io.1]; exact ha_fr,
      by rw [hmod_rs.1, hmod_io.1]; exact hkp_fr,
      by rw [hmod_rs.1, hmod_io.1]; exact hmo_fr,
      hamo, hkpmo, ?_, ?_, σ, ?_, ?_⟩
    · intro c hc x hx; dsimp only at hc hx ⊢; rw [hkp_s2 c hc, hmod_rs.1, hmod_io.1]
      have := (hk_all c hc).1; omega
    · intro c hc x hx; dsimp only at hc hx ⊢; rw [hkp_s2 c hc]
      have := (hk_all c hc).2.2.2.2.1
      rcases this with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · intro i; rw [hσ_eq i, hio_val (σ i).1 (σ i).2]
    · intro i j hij
      have hs := hσ_sort i j hij
      rw [hσ_eq i, hσ_eq j, hio_val (σ i).1 (σ i).2, hio_val (σ j).1 (σ j).2] at hs
      have hkeq : ∀ c < args.d, ∀ x < m,
          s₂.mem (s₂.mem (args.keyPtrs + c) + x) = s₁.mem (s₁.mem (args.keyPtrs + c) + x) :=
        fun c hc x hx ↦ by rw [hkey_s2 c hc x hx, hkey_s1 c hc x hx]
      rcases hs with ⟨c, hc1, hc2, hpre, hlt⟩ | ⟨heq, hle⟩
      · refine Or.inl ⟨c, hc1, hc2, fun k hk1 hk2 ↦ ?_, ?_⟩
        · dsimp only at hk1 hk2 ⊢
          rw [hkeq k (by omega) (σ i).1 (σ i).2, hkeq k (by omega) (σ j).1 (σ j).2]
          exact hpre k hk1 hk2
        · dsimp only
          rw [hkeq c hc2 (σ i).1 (σ i).2, hkeq c hc2 (σ j).1 (σ j).2]; exact hlt
      · refine Or.inr ⟨fun k hk1 hk2 ↦ ?_, hle⟩
        dsimp only at hk1 hk2 ⊢
        rw [hkeq k hk2 (σ i).1 (σ i).2, hkeq k hk2 (σ j).1 (σ j).2]
        exact heq k hk1 hk2
  refine ⟨hv_io, hrsv, hv_rs, hsmv, by rw [hmod_rs.1, hmod_io.1],
    fun a h1 h2 h3 ↦ by rw [hmod_rs.2 a h1 h3 h2, hmod_io.2 a h1],
    hkp_s2, hkey_s2, hc_io, hc_rs⟩

/-- Exact correctness, framing, and `O(d · (n + q))` cost of `lookupDProg`. -/
theorem lookupDProg_spec {w : ℕ} (args : LookupDArgs) {s : Memory.State}
    (hv : LookupDValid args s) (hwf : Memory.WellFormed w s)
    (hm_fit : Fits w (args.n + args.q)) :
    let s' := (Memory.spec 0).clientState s (lookupDProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (lookupDProg args)) ∧
    s'.frontier = s.frontier ∧
    (∀ a,
      (a < args.arr ∨ args.arr + (args.n + args.q) ≤ a) →
      (a < args.tmp ∨ args.tmp + (args.n + args.q) ≤ a) →
      (a < args.cnt ∨ args.cnt + args.n ≤ a) →
      (a < args.matchOut ∨ args.matchOut + args.q ≤ a) →
      s'.mem a = s.mem a) ∧
    (∀ k < args.q,
      (s'.mem (args.matchOut + k) = 0 →
        ∀ p < args.n,
          ¬ ∀ c < args.d,
            s.mem (s.mem (args.keyPtrs + c) + (args.n + k)) =
              s.mem (s.mem (args.keyPtrs + c) + p)) ∧
      (∀ p, s'.mem (args.matchOut + k) = p + 1 →
        p < args.n ∧
        ∀ c < args.d,
          s.mem (s.mem (args.keyPtrs + c) + (args.n + k)) =
            s.mem (s.mem (args.keyPtrs + c) + p))) ∧
    memoryCost (lookupDProg args) s ≤
      (17 * args.d + 3) * args.n + (14 * args.d + 3) * args.q + args.d := by
  obtain ⟨hv_io, _, hv_rs, hsmv, hfr2, hmem2, _, hkey_s2, hc_io, hc_rs⟩ :=
    lookupD_phases args hv hwf hm_fit
  let s₁ := (Memory.spec 0).clientState s (initIotaProg ⟨args.arr, args.n + args.q⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, args.n +
      args.q, args.n⟩)
  obtain ⟨hv_sm, hmod_sm, hres_sm, hc_sm⟩ :=
    sweepMatchProg_spec (w := w) ⟨args.arr, args.keyPtrs, args.matchOut, args.d, args.n, args.q⟩
      hsmv (hm_fit.of_le (Nat.le_add_right args.n args.q))
  dsimp only at hmod_sm hres_sm hc_sm
  have hv_all : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (lookupDProg args)) := by
    unfold lookupDProg
    refine validHistory_bind_step hv_io ?_; rw [clientState_width]
    refine validHistory_bind_step hv_rs ?_; rw [clientState_width]
    exact hv_sm
  have hst_all : (Memory.spec 0).clientState s (lookupDProg args) =
      (Memory.spec 0).clientState s₂
        (sweepMatchProg ⟨args.arr, args.keyPtrs, args.matchOut, args.d, args.n, args.q⟩) := by
    unfold lookupDProg
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
  have hcost_all : memoryCost (lookupDProg args) s ≤
      (17 * args.d + 3) * args.n + (14 * args.d + 3) * args.q + args.d := by
    unfold lookupDProg
    rw [memoryCost_bind', memoryCost_bind']
    change memoryCost (initIotaProg ⟨args.arr, args.n + args.q⟩) s +
      (memoryCost
        (radixSortMultiProg
          ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, args.n + args.q, args.n⟩) s₁ +
       memoryCost (sweepMatchProg ⟨args.arr, args.keyPtrs, args.matchOut, args.d, args.n,
         args.q⟩) s₂)
      ≤ _
    have hc_rs' : memoryCost
        (radixSortMultiProg
          ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, args.d, args.n + args.q, args.n⟩) s₁ ≤
        args.d * (3 * args.n + 11 * (args.n + args.q) + 1) := hc_rs
    have hc_sm' : memoryCost (sweepMatchProg ⟨args.arr, args.keyPtrs, args.matchOut, args.d, args.n,
        args.q⟩) s₂ ≤ (args.n + args.q) * (3 * args.d + 2) := hc_sm
    have h1 : args.d * (3 * args.n + 11 * (args.n + args.q) + 1) +
        (args.n + args.q) * (3 * args.d + 2) + (args.n + args.q) =
        (17 * args.d + 3) * args.n + (14 * args.d + 3) * args.q + args.d := by ring
    omega
  refine ⟨hv_all, by rw [hst_all, hmod_sm.1, hfr2], ?_, ?_, hcost_all⟩
  · intro a h1 h2 h3 h4
    rw [hst_all, hmod_sm.2 a h4, hmem2 a h1 h2 h3]
  · intro k hk
    rw [hst_all]
    have hkeq_iff : ∀ p < args.n,
        KeyEqFrom (fun c v ↦ s₂.mem (s₂.mem (args.keyPtrs + c) + v)) args.d 0 (args.n + k) p ↔
        ∀ c < args.d,
          s.mem (s.mem (args.keyPtrs + c) + (args.n + k)) =
            s.mem (s.mem (args.keyPtrs + c) + p) := fun p hp ↦ by
      constructor
      · intro h c hc
        have h' := h c (Nat.zero_le _) hc
        change s₂.mem (s₂.mem (args.keyPtrs + c) + (args.n + k)) =
          s₂.mem (s₂.mem (args.keyPtrs + c) + p) at h'
        rwa [hkey_s2 c hc (args.n + k) (by omega), hkey_s2 c hc p (by omega)] at h'
      · intro h c _ hc
        change s₂.mem (s₂.mem (args.keyPtrs + c) + (args.n + k)) =
          s₂.mem (s₂.mem (args.keyPtrs + c) + p)
        rw [hkey_s2 c hc (args.n + k) (by omega), hkey_s2 c hc p (by omega)]
        exact h c hc
    obtain ⟨h0, h1⟩ := hres_sm k hk
    exact ⟨fun hz p hp hall ↦ h0 hz p hp ((hkeq_iff p hp).mpr hall),
      fun p hp ↦ let ⟨hp_lt, hke⟩ := h1 p hp; ⟨hp_lt, (hkeq_iff p hp_lt).mp hke⟩⟩

theorem lookupDProg_realizesBounded :
    RealizesBounded .exact lookupDProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 1 ∧
        Fits w (args.arr + (args.n + args.q)) ∧
        Fits w (args.tmp + (args.n + args.q)) ∧
        Fits w (args.cnt + args.n) ∧
        Fits w (args.keyPtrs + args.d) ∧
        Fits w (args.matchOut + args.q) ∧
        LookupDValid args s)
      (fun _ _ ↦ 0) := by
  have hio := initIotaProg_realizesBounded
  have hrs := radixSortMultiProg_realizesBounded
  have hsm := sweepMatchProg_realizesBounded
  unfold lookupDProg
  realize
  · exact h.2.1.of_le (by omega)
  · exact h.2.1
  · exact h.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact (lookupD_phases d h.2.2.2.2.2.2 hmem (h.2.1.of_le (by omega))).2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.1.of_le (by omega)
  · exact (lookupD_phases d h.2.2.2.2.2.2 hmem (h.2.1.of_le (by omega))).2.2.2.1

end Papers.arxiv_2112_14980

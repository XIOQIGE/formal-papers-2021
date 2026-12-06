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

public import Papers.arxiv_2112_14980.WordRAM.Compress

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize

/-!
# Certified Linear Run Marking and Zero-Flag Filtering

## Main definitions

* `markRunsProg`: two-pass linear scan over a key-grouped index array `ord[0..m)` computing
  per-element run endpoints `runEnd[0..m)` and short/long indicators `isShort[ord[i]] ∈ {0, 1}`
  against threshold `thresh`.
* `filterZeroProg`: linear filter collecting all indices `p < n` with `flag[p] = 0` in order.

## Main results

* `markRunsProg_spec`, `markRunsProg_realizesBounded`
* `filterZeroProg_spec`, `filterZeroProg_realizesBounded`
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Two-Pass Short-Run Marking (`markRunsProg`) -/

/-- Arguments for `markRunsProg`. -/
structure MarkRunsArgs where
  /-- Sorted index array base address (length `m`, values `< n`). -/
  ord : ℕ
  /-- Key array base address (length `n`). -/
  key : ℕ
  /-- Output short-run flag array base address (length `n`). -/
  isShort : ℕ
  /-- Output run-end array base address (length `m`). -/
  runEnd : ℕ
  /-- Active length `m` of `ord`. -/
  m : ℕ
  /-- Domain bound `n` of point indices. -/
  n : ℕ
  /-- Short-run size threshold `thresh`. -/
  thresh : ℕ

/-- Word-encoding equivalence for `MarkRunsArgs`. -/
@[expose] def MarkRunsArgs.equiv : MarkRunsArgs ≃ (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := ((((((a.ord, a.key), a.isShort), a.runEnd), a.m), a.n), a.thresh)
  invFun := fun ((((((o, k), s), r), m), n), t) ↦ ⟨o, k, s, r, m, n, t⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding MarkRunsArgs := .ofEquiv MarkRunsArgs.equiv

private def markRunEndStep (env : MarkRunsArgs × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let i := env.2.1 - 1
  let curEnd := env.2.2.1
  let nextKey := env.2.2.2
  let v ← Memory.read (env.1.ord + i)
  let k ← Memory.read (env.1.key + v)
  if k = nextKey then
    Memory.write (env.1.runEnd + i) curEnd
    pure (i, (curEnd, k))
  else
    Memory.write (env.1.runEnd + i) env.2.1
    pure (i, (env.2.1, k))

private def markShortStep (env : MarkRunsArgs × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let i := env.2.1
  let runStart := env.2.2.1
  let curEnd := env.2.2.2
  let e0 ← Memory.read (env.1.runEnd + i)
  let v ← Memory.read (env.1.ord + i)
  let rs := if i = curEnd then i else runStart
  let re := if i = curEnd then e0 else curEnd
  if re - rs ≤ env.1.thresh then
    Memory.write (env.1.isShort + v) 1
    pure (i + 1, (rs, re))
  else
    Memory.write (env.1.isShort + v) 0
    Memory.write (env.1.runEnd + i) (i + 1)
    pure (i + 1, (rs, re))

/-- Two-pass linear scan computing `runEnd[0..m)` and `isShort[ord[i]]` against `thresh`. -/
def markRunsProg (args : MarkRunsArgs) : Memory.Prog Unit := do
  if args.m = 0 then
    pure ()
  else
    Memory.write (args.runEnd + (args.m - 1)) args.m
    let vLast ← Memory.read (args.ord + (args.m - 1))
    let kLast ← Memory.read (args.key + vLast)
    let _ ← iterate markRunEndStep args (args.m - 1) (args.m - 1, (args.m, kLast))
    let _ ← iterate markShortStep args args.m (0, (0, 0))
    pure ()

/-- Entry preconditions for `markRunsProg`. -/
@[expose] def MarkRunsValid (args : MarkRunsArgs) (s : Memory.State) : Prop :=
  args.ord + args.m ≤ s.frontier ∧
  args.key + args.n ≤ s.frontier ∧
  args.isShort + args.n ≤ s.frontier ∧
  args.runEnd + args.m ≤ s.frontier ∧
  (args.ord + args.m ≤ args.isShort ∨ args.isShort + args.n ≤ args.ord) ∧
  (args.ord + args.m ≤ args.runEnd ∨ args.runEnd + args.m ≤ args.ord) ∧
  (args.key + args.n ≤ args.isShort ∨ args.isShort + args.n ≤ args.key) ∧
  (args.key + args.n ≤ args.runEnd ∨ args.runEnd + args.m ≤ args.key) ∧
  (args.isShort + args.n ≤ args.runEnd ∨ args.runEnd + args.m ≤ args.isShort) ∧
  (∀ i < args.m, s.mem (args.ord + i) < args.n) ∧
  (∀ i < args.m, ∀ j < args.m, s.mem (args.ord + i) = s.mem (args.ord + j) → i = j)

/-- Exact run endpoint `runEndFn f m fuel i`: smallest `e > i` with `e = m ∨ f e ≠ f i`. -/
@[expose] def runEndFn (f : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i + 1
  | fuel + 1, i =>
      if i + 1 < m ∧ f (i + 1) = f i then runEndFn f m fuel (i + 1) else i + 1

/-- Exact run start `runStartFn f i`: smallest `a ≤ i` with `f` constant on `[a, i]`. -/
@[expose] def runStartFn (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if f i = f (i + 1) then runStartFn f i else i + 1

theorem runEndFn_spec (f : ℕ → ℕ) (m : ℕ) :
    ∀ fuel i, i < m → m - i ≤ fuel + 1 →
      i < runEndFn f m fuel i ∧ runEndFn f m fuel i ≤ m ∧
      (∀ t, i ≤ t → t < runEndFn f m fuel i → f t = f i) ∧
      (runEndFn f m fuel i < m → f (runEndFn f m fuel i) ≠ f i) ∧
      (∀ t, i ≤ t → t < runEndFn f m fuel i → runEndFn f m fuel i = runEndFn f m (m - t) t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi hfm
    have heq : i + 1 = m := by omega
    refine ⟨by simp [runEndFn], by simp [runEndFn]; omega, ?_, ?_, ?_⟩
    · intro t h1 h2
      simp only [runEndFn] at h2
      have hti : t = i := by omega
      rw [hti]
    · intro hlt
      simp only [runEndFn] at hlt
      omega
    · intro t h1 h2
      simp only [runEndFn] at h2 ⊢
      have hti : t = i := by omega
      rw [hti]
      have hm : m - i = 1 := by omega
      rw [hm]
      unfold runEndFn
      simp [show ¬ (i + 1 < m) by omega]
  | succ fuel ih =>
    intro i hi hfm
    by_cases hstep : i + 1 < m ∧ f (i + 1) = f i
    · have hred : runEndFn f m (fuel + 1) i = runEndFn f m fuel (i + 1) := by
        conv_lhs => unfold runEndFn
        simp [hstep]
      rw [hred]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (i + 1) hstep.1 (by omega)
      refine ⟨by omega, h2, ?_, ?_, ?_⟩
      · intro t ht1 ht2
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · rfl
        · rw [h3 t (by omega) ht2, hstep.2]
      · intro hlt; rw [← hstep.2]; exact h4 hlt
      · intro t ht1 ht2
        rcases eq_or_lt_of_le ht1 with hti | hlt
        · rw [← hti]
          have hm : m - i = (m - (i + 1)) + 1 := by omega
          rw [hm]
          conv_rhs => unfold runEndFn
          simp only [hstep, and_self, ↓reduceIte]
          exact h5 (i + 1) le_rfl h1
        · exact h5 t (by omega) ht2
    · have hred : runEndFn f m (fuel + 1) i = i + 1 := by
        conv_lhs => unfold runEndFn
        simp [hstep]
      rw [hred]
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro t ht1 ht2
        have hti : t = i := by omega
        rw [hti]
      · intro hlt heq; exact hstep ⟨hlt, heq⟩
      · intro t ht1 ht2
        have hti : t = i := by omega
        rw [hti]
        cases hm : m - i with
        | zero => omega
        | succ k =>
          conv_rhs => unfold runEndFn
          simp [hstep]

theorem runEndFn_eq_of_eq_next {f : ℕ → ℕ} {m i : ℕ} (hi : i + 1 < m) (heq : f i = f (i + 1)) :
    runEndFn f m (m - i) i = runEndFn f m (m - (i + 1)) (i + 1) := by
  have hm : m - i = (m - (i + 1)) + 1 := by omega
  rw [hm]
  have hc : i + 1 < m ∧ f (i + 1) = f i := ⟨hi, heq.symm⟩
  conv_lhs => unfold runEndFn
  simp [hc]

theorem runEndFn_eq_succ_of_ne {f : ℕ → ℕ} {m i : ℕ} (hi : i + 1 < m) (hne : f i ≠ f (i + 1)) :
    runEndFn f m (m - i) i = i + 1 := by
  have hm : m - i = (m - (i + 1)) + 1 := by omega
  rw [hm]
  have hc : ¬ (i + 1 < m ∧ f (i + 1) = f i) := fun h ↦ hne h.2.symm
  conv_lhs => unfold runEndFn
  simp [hc]

theorem runStartFn_spec (f : ℕ → ℕ) :
    ∀ i, runStartFn f i ≤ i ∧
      (∀ t, runStartFn f i ≤ t → t ≤ i → f t = f i) ∧
      (0 < runStartFn f i → f (runStartFn f i - 1) ≠ f i) := by
  intro i
  induction i with
  | zero =>
    refine ⟨le_rfl, fun t h1 h2 ↦ ?_, fun h ↦ ?_⟩
    · have ht0 : t = 0 := by omega
      rw [ht0]
    · simp [runStartFn] at h
  | succ i ih =>
    unfold runStartFn
    split_ifs with heq
    · obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by omega, ?_, ?_⟩
      · intro t ht1 ht2
        rcases eq_or_lt_of_le ht2 with rfl | hlt
        · rfl
        · rw [h2 t ht1 (by omega), heq]
      · intro hpos; rw [← heq]; exact h3 hpos
    · refine ⟨le_rfl, fun t ht1 ht2 ↦ ?_, fun _ ↦ by simpa using heq⟩
      have hti : t = i + 1 := by omega
      rw [hti]

private theorem markRuns_pass1_spec {w : ℕ} (args : MarkRunsArgs) {s : Memory.State}
    (hv : MarkRunsValid args s) (hm_fit : Fits w args.m) :
    let keyAt : ℕ → ℕ := fun i ↦ s.mem (args.key + s.mem (args.ord + i))
    ∀ k posNext curEnd t,
      posNext < args.m → k = posNext →
      curEnd = runEndFn keyAt args.m (args.m - posNext) posNext →
      ModifiesRange args.runEnd args.m s t →
      (∀ j, posNext ≤ j → j < args.m →
        t.mem (args.runEnd + j) = runEndFn keyAt args.m (args.m - j) j) →
      let t' := (Memory.spec 0).clientState t
        (iterate markRunEndStep args k (posNext, (curEnd, keyAt posNext)))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate markRunEndStep args k (posNext, (curEnd, keyAt posNext)))) ∧
      ModifiesRange args.runEnd args.m s t' ∧
      (∀ j < args.m, t'.mem (args.runEnd + j) = runEndFn keyAt args.m (args.m - j) j) ∧
      memoryCost (iterate markRunEndStep args k (posNext, (curEnd, keyAt posNext))) t ≤
        3 * k := by
  intro keyAt
  obtain ⟨hord_fr, hkey_fr, _, hre_fr, _, hor, _, hkr, _, hord_lt, _⟩ := hv
  intro k
  induction k with
  | zero =>
    intro posNext _ t _ hk _ hmod hge
    refine ⟨validHistory_pure w t _, hmod, fun j hj ↦ hge j (by omega) hj, by simp [iterate]⟩
  | succ k ih =>
    intro posNext curEnd t hpm hk hce hmod hge
    have hi_lt : posNext - 1 < args.m := by omega
    have hi_succ : (posNext - 1) + 1 = posNext := by omega
    have hvi_t : t.mem (args.ord + (posNext - 1)) = s.mem (args.ord + (posNext - 1)) :=
      hmod.2 _ (by omega)
    have hki_t : t.mem (args.key + s.mem (args.ord + (posNext - 1))) = keyAt (posNext - 1) :=
      hmod.2 _ (by have := hord_lt (posNext - 1) hi_lt; omega)
    let eVal := if keyAt (posNext - 1) = keyAt posNext then curEnd else posNext
    have he_eq : eVal = runEndFn keyAt args.m (args.m - (posNext - 1)) (posNext - 1) := by
      dsimp only [eVal]
      by_cases heq : keyAt (posNext - 1) = keyAt posNext
      · simp only [heq, ↓reduceIte, hce]
        have h1 := runEndFn_eq_of_eq_next (f := keyAt) (m := args.m) (i := posNext - 1)
          (by omega) (by rw [hi_succ]; exact heq)
        rw [hi_succ] at h1; exact h1.symm
      · simp only [heq, ↓reduceIte]
        have h1 := runEndFn_eq_succ_of_ne (f := keyAt) (m := args.m) (i := posNext - 1)
          (by omega) (by rw [hi_succ]; exact heq)
        omega
    have he_le : eVal ≤ args.m := by
      rw [he_eq]
      exact (runEndFn_spec keyAt args.m (args.m - (posNext - 1)) (posNext - 1) hi_lt
        (by omega)).2.1
    let t₁ : Memory.State := ⟨Function.update t.mem (args.runEnd + (posNext - 1)) eVal, t.frontier⟩
    have hstep_val : (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (markRunEndStep (args, (posNext, (curEnd, keyAt posNext))))) := by
      unfold markRunEndStep; dsimp only
      refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
      rw [hvi_t]
      refine validHistory_read_bind
        (by rw [hmod.1]; have := hord_lt (posNext - 1) hi_lt; omega) ?_
      rw [hki_t]
      split_ifs with heq
      · exact validHistory_write_bind (by rw [hmod.1]; omega)
          (hm_fit.of_le (by
            dsimp only [eVal] at he_le; simp only [heq, ↓reduceIte] at he_le; omega))
          (validHistory_pure w _ _)
      · exact validHistory_write_bind (by rw [hmod.1]; omega) (hm_fit.of_le (by omega))
          (validHistory_pure w _ _)
    have hstep_st : (Memory.spec 0).clientState t
        (markRunEndStep (args, (posNext, (curEnd, keyAt posNext)))) = t₁ := by
      unfold markRunEndStep; dsimp only
      rw [clientState_bind_read, hvi_t, clientState_bind_read, hki_t]
      by_cases heq : keyAt (posNext - 1) = keyAt posNext <;>
        simp only [heq, ↓reduceIte] <;>
        rw [clientState_bind_write, StateTransitionSpec.clientState_pure] <;>
        simp [t₁, eVal, heq]
    have hstep_res : (Memory.spec 0).clientResult t
        (markRunEndStep (args, (posNext, (curEnd, keyAt posNext)))) =
        (posNext - 1, (eVal, keyAt (posNext - 1))) := by
      unfold markRunEndStep; dsimp only
      rw [clientResult_bind_read, hvi_t, clientResult_bind_read, hki_t]
      by_cases heq : keyAt (posNext - 1) = keyAt posNext <;>
        simp only [heq, ↓reduceIte] <;>
        rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;>
        simp [eVal, heq]
    have hmod1 : ModifiesRange args.runEnd args.m s t₁ :=
      hmod.trans (ModifiesRange.write (by omega) (by omega))
    have hge1 : ∀ j, posNext - 1 ≤ j → j < args.m →
        t₁.mem (args.runEnd + j) = runEndFn keyAt args.m (args.m - j) j := by
      intro j hj1 hj2
      rcases eq_or_lt_of_le hj1 with rfl | hgt
      · simp [t₁, he_eq]
      · simp only [t₁, Function.update_of_ne (by omega : args.runEnd + j ≠
          args.runEnd + (posNext - 1))]
        exact hge j (by omega) hj2
    obtain ⟨hv2, hm2, hall2, hc2⟩ := ih (posNext - 1) eVal t₁ (by omega) (by omega) he_eq hmod1 hge1
    refine ⟨(validHistory_bind w _ _ t).mpr
        ⟨hstep_val, by
          rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
      by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
      by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hall2, ?_⟩
    rw [show iterate markRunEndStep args (k + 1) (posNext, (curEnd, keyAt posNext)) =
        (markRunEndStep (args, (posNext, (curEnd, keyAt posNext)))).bind
          (iterate markRunEndStep args k) from rfl,
      memoryCost_bind, hstep_res, hstep_st]
    have hcw : memoryCost (markRunEndStep (args, (posNext, (curEnd, keyAt posNext)))) t = 3 := by
      unfold markRunEndStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hvi_t,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hki_t]
      split_ifs <;> rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
    omega

private theorem markRuns_pass2_spec {w : ℕ} (args : MarkRunsArgs) {s s₂ : Memory.State}
    (hv : MarkRunsValid args s) (hm_fit : Fits w args.m) (h1_fit : Fits w 1)
    (hmod_p1 : ModifiesRange args.runEnd args.m s s₂) :
    let keyAt : ℕ → ℕ := fun i ↦ s.mem (args.key + s.mem (args.ord + i))
    ∀ k i₀ rs re t,
      i₀ + k = args.m → rs ≤ i₀ → i₀ ≤ re → re ≤ args.m →
      (i₀ = re ∨ (rs < re ∧ (rs = 0 ∨ keyAt (rs - 1) ≠ keyAt rs) ∧
        re = runEndFn keyAt args.m (args.m - rs) rs)) →
      (i₀ = re → i₀ = 0 ∨ i₀ = args.m ∨ keyAt (i₀ - 1) ≠ keyAt i₀) →
      ModifiesTwoRanges args.isShort args.n args.runEnd args.m s₂ t →
      (∀ j, i₀ ≤ j → j < args.m →
        t.mem (args.runEnd + j) = runEndFn keyAt args.m (args.m - j) j) →
      (∀ j < i₀,
        let rsj := runStartFn keyAt j
        let rej := runEndFn keyAt args.m (args.m - j) j
        t.mem (args.isShort + s.mem (args.ord + j)) = (if rej - rsj ≤ args.thresh then 1 else 0) ∧
        t.mem (args.runEnd + j) = (if rej - rsj ≤ args.thresh then rej else j + 1)) →
      let t' := (Memory.spec 0).clientState t (iterate markShortStep args k (i₀, (rs, re)))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate markShortStep args k (i₀, (rs, re)))) ∧
      ModifiesTwoRanges args.isShort args.n args.runEnd args.m s₂ t' ∧
      (∀ j < args.m,
        let rsj := runStartFn keyAt j
        let rej := runEndFn keyAt args.m (args.m - j) j
        t'.mem (args.isShort + s.mem (args.ord + j)) = (if rej - rsj ≤ args.thresh then 1 else 0) ∧
        t'.mem (args.runEnd + j) = (if rej - rsj ≤ args.thresh then rej else j + 1)) ∧
      memoryCost (iterate markShortStep args k (i₀, (rs, re))) t ≤ 4 * k := by
  intro keyAt
  obtain ⟨hord_fr, _, his_fr, hre_fr, hoi, hor, _, _, hir, hord_lt, hord_inj⟩ := hv
  have hrun_const : ∀ i < args.m,
      let re := runEndFn keyAt args.m (args.m - i) i
      (i = 0 ∨ keyAt (i - 1) ≠ keyAt i) →
      ∀ t, i ≤ t → t < re →
        runStartFn keyAt t = i ∧ runEndFn keyAt args.m (args.m - t) t = re := by
    intro i hi re hstart t ht1 ht2
    obtain ⟨_, _, h3, _, h5⟩ := runEndFn_spec keyAt args.m (args.m - i) i hi (by omega)
    refine ⟨?_, (h5 t ht1 ht2).symm⟩
    obtain ⟨hs1, hs2, hs3⟩ := runStartFn_spec keyAt t
    have hge : i ≤ runStartFn keyAt t := by
      rcases hstart with rfl | hne
      · exact Nat.zero_le _
      · by_contra hlt
        have hlt' : runStartFn keyAt t ≤ i - 1 := by omega
        exact hne ((hs2 (i - 1) hlt' (by omega)).trans (h3 t ht1 ht2))
    have hle : runStartFn keyAt t ≤ i := by
      by_contra hgt
      exact hs3 (by omega) ((h3 _ (by omega) (by omega)).trans (h3 t ht1 ht2).symm)
    omega
  intro k
  induction k with
  | zero =>
    intro i₀ _ _ t hik _ _ _ _ _ hmod _ hdone
    have hi_eq : i₀ = args.m := by omega
    subst hi_eq
    refine ⟨validHistory_pure w t _, hmod, hdone, by simp [iterate]⟩
  | succ k ih =>
    intro i₀ rs re t hik hrs hre hre_m hrun hbound hmod hrem hdone
    have hi₀ : i₀ < args.m := by omega
    have he0_eq : t.mem (args.runEnd + i₀) = runEndFn keyAt args.m (args.m - i₀) i₀ :=
      hrem i₀ le_rfl hi₀
    have hv_eq : t.mem (args.ord + i₀) = s.mem (args.ord + i₀) := by
      rw [hmod.2 _ (by omega) (by omega), hmod_p1.2 _ (by omega)]
    have hv_lt : s.mem (args.ord + i₀) < args.n := hord_lt i₀ hi₀
    let rs' := if i₀ = re then i₀ else rs
    let re' := if i₀ = re then runEndFn keyAt args.m (args.m - i₀) i₀ else re
    have hrs'_re'_spec : rs' ≤ i₀ ∧ i₀ < re' ∧ re' ≤ args.m ∧
        (rs' = 0 ∨ keyAt (rs' - 1) ≠ keyAt rs') ∧
        re' = runEndFn keyAt args.m (args.m - rs') rs' := by
      by_cases heq : i₀ = re
      · have hrs_e : rs' = i₀ := by simp [rs', heq]
        have hre_e : re' = runEndFn keyAt args.m (args.m - i₀) i₀ := by simp [re', heq]
        rw [hrs_e, hre_e]
        obtain ⟨h1, h2, _, _, _⟩ := runEndFn_spec keyAt args.m (args.m - i₀) i₀ hi₀ (by omega)
        have hb : i₀ = 0 ∨ keyAt (i₀ - 1) ≠ keyAt i₀ := by
          rcases hbound heq with h0 | h1' | h2'
          · exact Or.inl h0
          · omega
          · exact Or.inr h2'
        exact ⟨le_rfl, h1, h2, hb, rfl⟩
      · have hrs_e : rs' = rs := by simp [rs', heq]
        have hre_e : re' = re := by simp [re', heq]
        rw [hrs_e, hre_e]
        rcases hrun with hcontra | ⟨_, hst, hre_eq⟩
        · exact (heq hcontra).elim
        · exact ⟨hrs, by omega, hre_m, hst, hre_eq⟩
    have ⟨hrs'_i, hi_re', hre'_m, hrs'_start, hre'_eq⟩ := hrs'_re'_spec
    have hi_run := hrun_const rs' (by omega) hrs'_start i₀ hrs'_i (by rw [← hre'_eq]; exact hi_re')
    have hrs_i₀ : runStartFn keyAt i₀ = rs' := hi_run.1
    have hre_i₀ : runEndFn keyAt args.m (args.m - i₀) i₀ = re' := by rw [hi_run.2, ← hre'_eq]
    have hbound_next : i₀ + 1 = re' → i₀ + 1 = 0 ∨ i₀ + 1 = args.m ∨
        keyAt (i₀ + 1 - 1) ≠ keyAt (i₀ + 1) := by
      intro hnext
      by_cases hm_eq : i₀ + 1 = args.m
      · exact Or.inr (Or.inl hm_eq)
      · refine Or.inr (Or.inr ?_)
        obtain ⟨_, _, h3, h4, _⟩ :=
          runEndFn_spec keyAt args.m (args.m - rs') rs' (by omega) (by omega)
        rw [← hre'_eq] at h3 h4
        have hne := h4 (by omega)
        have heq_i : keyAt i₀ = keyAt rs' := h3 i₀ hrs'_i hi_re'
        simp only [Nat.add_sub_cancel]
        rw [heq_i, hnext]; exact fun h ↦ hne h.symm
    let t₁a : Memory.State :=
      ⟨Function.update t.mem (args.isShort + s.mem (args.ord + i₀))
        (if re' - rs' ≤ args.thresh then 1 else 0), t.frontier⟩
    let t₁ : Memory.State :=
      if re' - rs' ≤ args.thresh then t₁a
      else ⟨Function.update t₁a.mem (args.runEnd + i₀) (i₀ + 1), t.frontier⟩
    have hstep_val : (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (markShortStep (args, (i₀, (rs, re))))) := by
      unfold markShortStep; dsimp only
      refine validHistory_read_bind (by rw [hmod.1, hmod_p1.1]; omega) ?_
      rw [he0_eq]
      refine validHistory_read_bind (by rw [hmod.1, hmod_p1.1]; omega) ?_
      rw [hv_eq]
      change (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (if re' - rs' ≤ args.thresh then
            (Memory.write (args.isShort + s.mem (args.ord + i₀)) 1 >>= fun _ ↦
              pure (i₀ + 1, (rs', re')))
          else
            (Memory.write (args.isShort + s.mem (args.ord + i₀)) 0 >>= fun _ ↦
              Memory.write (args.runEnd + i₀) (i₀ + 1) >>= fun _ ↦
                pure (i₀ + 1, (rs', re')))))
      split_ifs
      · exact validHistory_write_bind (by rw [hmod.1, hmod_p1.1]; omega) h1_fit
          (validHistory_pure w _ _)
      · refine validHistory_write_bind (by rw [hmod.1, hmod_p1.1]; omega) (fits_zero w) ?_
        exact validHistory_write_bind (by rw [hmod.1, hmod_p1.1]; omega)
          (hm_fit.of_le (by omega)) (validHistory_pure w _ _)
    have hstep_st : (Memory.spec 0).clientState t (markShortStep (args, (i₀, (rs, re)))) = t₁ := by
      unfold markShortStep; dsimp only
      rw [clientState_bind_read, he0_eq, clientState_bind_read, hv_eq]
      change (Memory.spec 0).clientState t
        (if re' - rs' ≤ args.thresh then
          (Memory.write (args.isShort + s.mem (args.ord + i₀)) 1 >>= fun _ ↦
            pure (i₀ + 1, (rs', re')))
        else
          (Memory.write (args.isShort + s.mem (args.ord + i₀)) 0 >>= fun _ ↦
            Memory.write (args.runEnd + i₀) (i₀ + 1) >>= fun _ ↦
              pure (i₀ + 1, (rs', re')))) = t₁
      by_cases hth : re' - rs' ≤ args.thresh
      · simp only [hth, ↓reduceIte, t₁, t₁a]
        rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
      · simp only [hth, ↓reduceIte, t₁, t₁a]
        rw [clientState_bind_write, clientState_bind_write, StateTransitionSpec.clientState_pure]
    have hstep_res : (Memory.spec 0).clientResult t (markShortStep (args, (i₀, (rs, re)))) =
        (i₀ + 1, (rs', re')) := by
      unfold markShortStep; dsimp only
      rw [clientResult_bind_read, he0_eq, clientResult_bind_read, hv_eq]
      change (Memory.spec 0).clientResult t
        (if re' - rs' ≤ args.thresh then
          (Memory.write (args.isShort + s.mem (args.ord + i₀)) 1 >>= fun _ ↦
            pure (i₀ + 1, (rs', re')))
        else
          (Memory.write (args.isShort + s.mem (args.ord + i₀)) 0 >>= fun _ ↦
            Memory.write (args.runEnd + i₀) (i₀ + 1) >>= fun _ ↦
              pure (i₀ + 1, (rs', re')))) = _
      split_ifs
      · rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      · rw [clientResult_bind_write, clientResult_bind_write, StateTransitionSpec.clientResult_pure]
    have hmod1 : ModifiesTwoRanges args.isShort args.n args.runEnd args.m s₂ t₁ := by
      by_cases hth : re' - rs' ≤ args.thresh
      · simp only [t₁, hth, ↓reduceIte]
        exact hmod.trans (ModifiesRange.write (by omega) (by omega)).toTwoLeft
      · simp only [t₁, hth, ↓reduceIte]
        exact (hmod.trans (ModifiesRange.write (by omega) (by omega)).toTwoLeft).trans
          (ModifiesRange.write (by omega) (by omega)).toTwoRight
    have hrem1 : ∀ j, i₀ + 1 ≤ j → j < args.m →
        t₁.mem (args.runEnd + j) = runEndFn keyAt args.m (args.m - j) j := by
      intro j hj1 hj2
      have hne_is : args.runEnd + j ≠ args.isShort + s.mem (args.ord + i₀) := by omega
      have hne_re : args.runEnd + j ≠ args.runEnd + i₀ := by omega
      by_cases hth : re' - rs' ≤ args.thresh
      · simp only [t₁, t₁a, hth, ↓reduceIte, Function.update_of_ne hne_is]
        exact hrem j (by omega) hj2
      · simp only [t₁, t₁a, hth, ↓reduceIte, Function.update_of_ne hne_re,
          Function.update_of_ne hne_is]
        exact hrem j (by omega) hj2
    have hdone1 : ∀ j < i₀ + 1,
        let rsj := runStartFn keyAt j
        let rej := runEndFn keyAt args.m (args.m - j) j
        t₁.mem (args.isShort + s.mem (args.ord + j)) = (if rej - rsj ≤ args.thresh then 1 else 0) ∧
        t₁.mem (args.runEnd + j) = (if rej - rsj ≤ args.thresh then rej else j + 1) := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have hne_ord : s.mem (args.ord + j) ≠ s.mem (args.ord + i₀) :=
          fun h ↦ by have := hord_inj j (Nat.lt_trans hlt hi₀) i₀ hi₀ h; exact Nat.ne_of_lt hlt this
        have hj_ord_lt : s.mem (args.ord + j) < args.n := hord_lt j (Nat.lt_trans hlt hi₀)
        have hne_is : args.isShort + s.mem (args.ord + j) ≠
            args.isShort + s.mem (args.ord + i₀) :=
          fun h ↦ hne_ord (Nat.add_left_cancel h)
        have hne_is_re : args.isShort + s.mem (args.ord + j) ≠ args.runEnd + i₀ := by
          rcases hir with h1 | h1
          · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_ord_lt _)
              (Nat.le_trans h1 (Nat.le_add_right _ _)))
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi₀ _)
              (Nat.le_trans h1 (Nat.le_add_right _ _)))
        have hne_re_is : args.runEnd + j ≠ args.isShort + s.mem (args.ord + i₀) := by
          have hj_m : j < args.m := Nat.lt_trans hlt hi₀
          rcases hir with h1 | h1
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv_lt _)
              (Nat.le_trans h1 (Nat.le_add_right _ _)))
          · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_m _)
              (Nat.le_trans h1 (Nat.le_add_right _ _)))
        have hne_re : args.runEnd + j ≠ args.runEnd + i₀ :=
          fun h ↦ Nat.ne_of_lt hlt (Nat.add_left_cancel h)
        by_cases hth : re' - rs' ≤ args.thresh
        · have ht1 : t₁ = t₁a := by simp [t₁, hth]
          rw [ht1]
          dsimp only [t₁a]
          rw [Function.update_of_ne hne_is, Function.update_of_ne hne_re_is]
          exact hdone j hlt
        · have ht1 : t₁ = ⟨Function.update t₁a.mem (args.runEnd + i₀) (i₀ + 1), t.frontier⟩ := by
            simp [t₁, hth]
          rw [ht1]
          dsimp only [t₁a]
          rw [Function.update_of_ne hne_is_re, Function.update_of_ne hne_is,
            Function.update_of_ne hne_re, Function.update_of_ne hne_re_is]
          exact hdone j hlt
      · have hne_is_re : args.isShort + s.mem (args.ord + j) ≠ args.runEnd + j := by
          rcases hir with h1 | h1
          · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv_lt _)
              (Nat.le_trans h1 (Nat.le_add_right _ _)))
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi₀ _)
              (Nat.le_trans h1 (Nat.le_add_right _ _)))
        have hne_re_is : args.runEnd + j ≠ args.isShort + s.mem (args.ord + j) := hne_is_re.symm
        dsimp only
        rw [hrs_i₀, hre_i₀]
        by_cases hth : re' - rs' ≤ args.thresh
        · have ht1 : t₁ = t₁a := by simp [t₁, hth]
          rw [ht1]
          dsimp only [t₁a]
          rw [Function.update_self, Function.update_of_ne hne_re_is, he0_eq, hre_i₀]
          exact ⟨rfl, by simp [hth]⟩
        · have ht1 : t₁ = ⟨Function.update t₁a.mem (args.runEnd + j) (j + 1), t.frontier⟩ := by
            simp [t₁, hth]
          rw [ht1]
          dsimp only [t₁a]
          rw [Function.update_of_ne hne_is_re, Function.update_self, Function.update_self]
          exact ⟨rfl, by simp [hth]⟩
    have hrun_next : i₀ + 1 = re' ∨ (rs' < re' ∧ (rs' = 0 ∨ keyAt (rs' - 1) ≠ keyAt rs') ∧
        re' = runEndFn keyAt args.m (args.m - rs') rs') :=
      Or.inr ⟨by omega, hrs'_start, hre'_eq⟩
    obtain ⟨hv2, hm2, hd2, hc2⟩ :=
      ih (i₀ + 1) rs' re' t₁ (by omega) (by omega) (by omega) hre'_m hrun_next hbound_next
        hmod1 hrem1 hdone1
    refine ⟨(validHistory_bind w _ _ t).mpr
        ⟨hstep_val, by
          rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
      by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
      by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hd2, ?_⟩
    rw [show iterate markShortStep args (k + 1) (i₀, (rs, re)) =
        (markShortStep (args, (i₀, (rs, re)))).bind (iterate markShortStep args k) from rfl,
      memoryCost_bind, hstep_res, hstep_st]
    have hcw : memoryCost (markShortStep (args, (i₀, (rs, re)))) t ≤ 4 := by
      unfold markShortStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, he0_eq,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hv_eq]
      change 1 + (1 + memoryCost
        (if re' - rs' ≤ args.thresh then
          (Memory.write (args.isShort + s.mem (args.ord + i₀)) 1 >>= fun _ ↦
            pure (i₀ + 1, (rs', re')))
        else
          (Memory.write (args.isShort + s.mem (args.ord + i₀)) 0 >>= fun _ ↦
            Memory.write (args.runEnd + i₀) (i₀ + 1) >>= fun _ ↦
              pure (i₀ + 1, (rs', re')))) t) ≤ 4
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
      · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
          memoryCost_pure]
    omega

/-- Exact specification, framing, and `O(m)` cost of `markRunsProg`. -/
theorem markRunsProg_spec {w : ℕ} (args : MarkRunsArgs) {s : Memory.State}
    (hv : MarkRunsValid args s) (hm_fit : Fits w args.m) (h1_fit : Fits w 1) :
    let keyAt : ℕ → ℕ := fun i ↦ s.mem (args.key + s.mem (args.ord + i))
    let s' := (Memory.spec 0).clientState s (markRunsProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (markRunsProg args)) ∧
    ModifiesTwoRanges args.isShort args.n args.runEnd args.m s s' ∧
    (∀ i < args.m,
      let rs := runStartFn keyAt i
      let re := runEndFn keyAt args.m (args.m - i) i
      (s'.mem (args.isShort + s.mem (args.ord + i)) = if re - rs ≤ args.thresh then 1 else 0) ∧
      (s'.mem (args.runEnd + i) = if re - rs ≤ args.thresh then re else i + 1)) ∧
    memoryCost (markRunsProg args) s ≤ 10 * args.m + 3 := by
  intro keyAt
  have ⟨hord_fr, hkey_fr, _, hre_fr, _, hor, _, hkr, _, hord_lt, _⟩ := hv
  by_cases hm0 : args.m = 0
  · unfold markRunsProg
    simp only [hm0, ↓reduceIte]
    exact ⟨validHistory_pure w s _, (ModifiesRange.refl _ _ _).toTwoLeft,
      fun _ h ↦ by omega, by simp [memoryCost_pure]⟩
  · have hm_pos : 0 < args.m := by omega
    let s₁ : Memory.State := ⟨Function.update s.mem (args.runEnd + (args.m - 1)) args.m, s.frontier⟩
    have hmod_s1 : ModifiesRange args.runEnd args.m s s₁ :=
      ModifiesRange.write (by omega) (by omega)
    have hre_last : runEndFn keyAt args.m (args.m - (args.m - 1)) (args.m - 1) = args.m := by
      have h1 : args.m - (args.m - 1) = 1 := by omega
      rw [h1]
      have hcond : ¬ (args.m - 1 + 1 < args.m ∧ keyAt (args.m - 1 + 1) = keyAt (args.m - 1)) := by
        omega
      simp only [runEndFn, hcond, ↓reduceIte]
      omega
    obtain ⟨hv_p1, hmod_p1, hre_p1, hc_p1⟩ :=
      markRuns_pass1_spec args hv hm_fit (args.m - 1) (args.m - 1) args.m s₁ (by omega) rfl
        hre_last.symm hmod_s1
        (fun j hj1 hj2 ↦ by
          have hj : j = args.m - 1 := by omega
          subst hj
          change s₁.mem (args.runEnd + (args.m - 1)) =
            runEndFn keyAt args.m (args.m - (args.m - 1)) (args.m - 1)
          rw [hre_last]; simp [s₁])
    let s₂ := (Memory.spec 0).clientState s₁
      (iterate markRunEndStep args (args.m - 1) (args.m - 1, (args.m, keyAt (args.m - 1))))
    obtain ⟨hv_p2, hmod_p2, hdone_p2, hc_p2⟩ :=
      markRuns_pass2_spec args hv hm_fit h1_fit hmod_p1 args.m 0 0 0 s₂ (by omega) le_rfl le_rfl
        (Nat.zero_le _) (Or.inl rfl) (fun _ ↦ Or.inl rfl) (ModifiesRange.refl _ _ _).toTwoLeft
        (fun j _ hj ↦ hre_p1 j hj) (fun _ h ↦ by omega)
    have hvk_last : s₁.mem (args.ord + (args.m - 1)) = s.mem (args.ord + (args.m - 1)) :=
      hmod_s1.2 _ (by omega)
    have hk_last : s₁.mem (args.key + s.mem (args.ord + (args.m - 1))) = keyAt (args.m - 1) :=
      hmod_s1.2 _ (by have := hord_lt (args.m - 1) (by omega); omega)
    have hv_all : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (markRunsProg args)) := by
      unfold markRunsProg
      simp only [hm0, ↓reduceIte]
      refine validHistory_write_bind (by omega) hm_fit ?_
      refine validHistory_read_bind (by dsimp only [s₁]; omega) ?_
      rw [hvk_last]
      refine validHistory_read_bind
        (by dsimp only [s₁]; have := hord_lt (args.m - 1) (by omega); omega) ?_
      rw [hk_last]
      refine validHistory_bind_step hv_p1 ?_
      rw [clientState_width]
      exact validHistory_bind_step hv_p2 (validHistory_pure w _ _)
    have hst_all : (Memory.spec 0).clientState s (markRunsProg args) =
        (Memory.spec 0).clientState s₂ (iterate markShortStep args args.m (0, (0, 0))) := by
      unfold markRunsProg
      simp only [hm0, ↓reduceIte]
      rw [clientState_bind_write, clientState_bind_read, hvk_last, clientState_bind_read,
        hk_last, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_pure]
    have hcost_all : memoryCost (markRunsProg args) s ≤ 10 * args.m + 3 := by
      unfold markRunsProg
      simp only [hm0, ↓reduceIte]
      rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_read,
        clientState_read, clientResult_read, hvk_last, memoryCost_bind', memoryCost_read,
        clientState_read, clientResult_read, hk_last, memoryCost_bind', memoryCost_bind',
        memoryCost_pure]
      have hc_p1' : memoryCost
          (iterate markRunEndStep args (args.m - 1) (args.m - 1, (args.m, keyAt (args.m - 1)))) s₁
          ≤ 3 * (args.m - 1) := hc_p1
      change 1 + (1 + (1 + (memoryCost
        (iterate markRunEndStep args (args.m - 1) (args.m - 1, (args.m, keyAt (args.m - 1)))) s₁ +
        (memoryCost (iterate markShortStep args args.m (0, (0, 0))) s₂ + 0)))) ≤ 10 * args.m + 3
      omega
    refine ⟨hv_all, ?_, ?_, hcost_all⟩
    · rw [hst_all]; exact hmod_p1.toTwoRight.trans hmod_p2
    · rw [hst_all]; exact hdone_p2

/-- Frontier-bounded Word-RAM realization certificate for `markRunsProg`. -/
theorem markRunsProg_realizesBounded :
    RealizesBounded .exact markRunsProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 1 ∧
        Fits w (args.ord + args.m) ∧
        Fits w (args.key + args.n) ∧
        Fits w (args.isShort + args.n) ∧
        Fits w (args.runEnd + args.m) ∧
        MarkRunsValid args s)
      (fun _ _ ↦ 0) := by
  unfold markRunsProg
  realize
  · omega
  · exact h.2.2.2.2.1.of_le (by omega)
  · exact h.2.1.of_le (by omega)
  · obtain ⟨_, _, hkeyF, _, _, hmv⟩ := h
    have hmod_s1 : ModifiesRange d.runEnd d.m s
        ⟨Function.update s.mem (d.runEnd + (d.m - 1)) d.m, s.frontier⟩ :=
      ModifiesRange.write (by omega) (by omega)
    have hor := hmv.2.2.2.2.2.1
    have hlt := hmv.2.2.2.2.2.2.2.2.2.1 (d.m - 1) (by omega)
    have hord_eq : Function.update s.mem (d.runEnd + (d.m - 1)) d.m (d.ord + (d.m - 1)) =
        s.mem (d.ord + (d.m - 1)) := hmod_s1.2 _ (by omega)
    rw [hord_eq]
    exact hkeyF.of_le (by omega)
  · obtain ⟨h1, hordF, hkeyF, _, hreF, hmv⟩ := h
    obtain ⟨_, _, _, _, _, hor, _, hkr, _, hord_lt, _⟩ := hmv
    refine iterationSafe_of_stepInv _ _ w _
      (fun k st t ↦ st.1 = k ∧ st.1 < d.m ∧ ModifiesRange d.runEnd d.m s t)
      (fun k st t ⟨hk, hlt, hmod⟩ ↦ ?_)
      ⟨rfl, by omega, ModifiesRange.write (by omega) (by omega)⟩
    have hv_eq : t.mem (d.ord + (st.1 - 1)) = s.mem (d.ord + (st.1 - 1)) := hmod.2 _ (by omega)
    have hv_lt : t.mem (d.ord + (st.1 - 1)) < d.n := by rw [hv_eq]; exact hord_lt _ (by omega)
    dsimp only [markRunEndStep]
    refine ⟨?_, ?_⟩
    · repeat (first | constructor | exact hordF.of_le (by omega) |
        exact hkeyF.of_le (by omega) | exact hreF.of_le (by omega) | omega | split_ifs)
    · rw [clientResult_bind_read, clientResult_bind_read, clientState_bind_read,
        clientState_bind_read]
      split_ifs <;>
        rw [clientResult_bind_write, clientState_bind_write,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure] <;>
        dsimp only <;>
        exact ⟨by omega, by omega, hmod.trans (ModifiesRange.write (by omega) (by omega))⟩
  · obtain ⟨h1, hordF, _, hisF, hreF, hmv⟩ := h
    have ⟨_, _, _, _, hoi, hor, _, hkr, hir, hord_lt, _⟩ := hmv
    let keyAt : ℕ → ℕ := fun i ↦ s.mem (d.key + s.mem (d.ord + i))
    let s₁ : Memory.State := ⟨Function.update s.mem (d.runEnd + (d.m - 1)) d.m, s.frontier⟩
    have hm_pos : 0 < d.m := by omega
    have hvk : s₁.mem (d.ord + (d.m - 1)) = s.mem (d.ord + (d.m - 1)) := by
      simp only [s₁]
      exact Function.update_of_ne (by omega) _ _
    have hkk : s₁.mem (d.key + s.mem (d.ord + (d.m - 1))) = keyAt (d.m - 1) := by
      simp only [s₁, keyAt]
      have := hord_lt (d.m - 1) (by omega)
      exact Function.update_of_ne (by omega) _ _
    have hre_last : runEndFn keyAt d.m (d.m - (d.m - 1)) (d.m - 1) = d.m := by
      have h1' : d.m - (d.m - 1) = 1 := by omega
      rw [h1']
      have hcond : ¬ (d.m - 1 + 1 < d.m ∧ keyAt (d.m - 1 + 1) = keyAt (d.m - 1)) := by omega
      simp only [runEndFn, hcond, ↓reduceIte]
      omega
    obtain ⟨_, hmod_p1, hre_p1, _⟩ :=
      markRuns_pass1_spec (w := w) d hmv (hreF.of_le (by omega)) (d.m - 1) (d.m - 1) d.m s₁
        (by omega) rfl hre_last.symm (ModifiesRange.write (by omega) (by omega))
        (fun j hj1 hj2 ↦ by
          have hj : j = d.m - 1 := by omega
          subst hj
          change s₁.mem (d.runEnd + (d.m - 1)) =
            runEndFn keyAt d.m (d.m - (d.m - 1)) (d.m - 1)
          rw [hre_last]; simp [s₁])
    have hk_eq_full : s₁.mem (d.key + s₁.mem (d.ord + (d.m - 1))) =
        (fun i ↦ s.mem (d.key + s.mem (d.ord + i))) (d.m - 1) := by
      rw [hvk, hkk]
    rw [← hk_eq_full] at hmod_p1 hre_p1
    refine iterationSafe_of_stepInv _ _ w _
      (fun k st t ↦ st.1 + k = d.m ∧ st.2.1 ≤ st.1 ∧ st.1 ≤ st.2.2 ∧
        ModifiesTwoRanges d.isShort d.n d.runEnd d.m s t ∧
        ∀ j, st.1 ≤ j → j < d.m → j < t.mem (d.runEnd + j))
      (fun k st t ⟨hik, hrs, hre, hmod, hrem⟩ ↦ ?_)
      ⟨by omega, le_rfl, le_rfl, hmod_p1.toTwoRight, fun j _ hj ↦ by
        rw [hre_p1 j hj]
        exact (runEndFn_spec keyAt d.m (d.m - j) j hj (by omega)).1⟩
    have hi : st.1 < d.m := by omega
    have hv_eq : t.mem (d.ord + st.1) = s.mem (d.ord + st.1) := hmod.2 _ (by omega) (by omega)
    have hv_lt : t.mem (d.ord + st.1) < d.n := by rw [hv_eq]; exact hord_lt st.1 hi
    have he0_gt : st.1 < t.mem (d.runEnd + st.1) := hrem st.1 le_rfl hi
    dsimp only [markShortStep]
    refine ⟨?_, ?_⟩
    · repeat (first | constructor | exact h1 | exact hordF.of_le (by omega) |
        exact hisF.of_le (by omega) | exact hreF.of_le (by omega) | omega | split_ifs)
    · rw [clientResult_bind_read, clientResult_bind_read, clientState_bind_read,
        clientState_bind_read]
      split_ifs <;>
        first
        | (rw [clientResult_bind_write, clientState_bind_write,
            StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
           dsimp only
           refine ⟨by omega, by omega, by omega,
             hmod.trans (ModifiesRange.write (by omega) (by omega)).toTwoLeft,
             fun j hj1 hj2 ↦ ?_⟩
           rw [Function.update_of_ne (by omega : d.runEnd + j ≠ d.isShort + t.mem (d.ord + st.1))]
           exact hrem j (by omega) hj2)
        | (rw [clientResult_bind_write, clientResult_bind_write, clientState_bind_write,
            clientState_bind_write, StateTransitionSpec.clientResult_pure,
            StateTransitionSpec.clientState_pure]
           dsimp only
           refine ⟨by omega, by omega, by omega,
             (hmod.trans (ModifiesRange.write (by omega) (by omega)).toTwoLeft).trans
               (ModifiesRange.write (by omega) (by omega)).toTwoRight,
             fun j hj1 hj2 ↦ ?_⟩
           rw [Function.update_of_ne (by omega : d.runEnd + j ≠ d.runEnd + st.1),
             Function.update_of_ne (by omega : d.runEnd + j ≠ d.isShort + t.mem (d.ord + st.1))]
           exact hrem j (by omega) hj2)

/-! ### Linear Zero-Flag Filter (`filterZeroProg`) -/

/-- Arguments `(flag, dst, n)` for collecting all `p < n` with `flag[p] = 0` into `dst[0..m)`. -/
structure FilterZeroArgs where
  /-- Input flag array base address (length `n`). -/
  flag : ℕ
  /-- Output index array base address (length `n`). -/
  dst : ℕ
  /-- Domain length `n`. -/
  n : ℕ

/-- Word-encoding equivalence for `FilterZeroArgs`. -/
@[expose] def FilterZeroArgs.equiv : FilterZeroArgs ≃ (ℕ × ℕ) × ℕ where
  toFun a := ((a.flag, a.dst), a.n)
  invFun := fun ((f, d), n) ↦ ⟨f, d, n⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding FilterZeroArgs := .ofEquiv FilterZeroArgs.equiv

private def filterZeroStep (env : FilterZeroArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let i := env.2.1
  let cnt := env.2.2
  let fl ← Memory.read (env.1.flag + i)
  if fl = 0 then
    Memory.write (env.1.dst + cnt) i
    pure (i + 1, cnt + 1)
  else
    pure (i + 1, cnt)

/-- Collect all indices `p < args.n` with `args.flag[p] = 0` in ascending order into
`args.dst[0..m)`, returning `m`. -/
def filterZeroProg (args : FilterZeroArgs) : Memory.Prog ℕ := do
  let st ← iterate filterZeroStep args args.n (0, 0)
  pure st.2

/-- Exact specification, framing, and `O(n)` cost of `filterZeroProg`. -/
theorem filterZeroProg_spec {w : ℕ} (args : FilterZeroArgs) {s : Memory.State}
    (hfl_fr : args.flag + args.n ≤ s.frontier)
    (hdst_fr : args.dst + args.n ≤ s.frontier)
    (hdisj : args.flag + args.n ≤ args.dst ∨ args.dst + args.n ≤ args.flag)
    (hn_fit : Fits w args.n) :
    let m := (Memory.spec 0).clientResult s (filterZeroProg args)
    let s' := (Memory.spec 0).clientState s (filterZeroProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (filterZeroProg args)) ∧
    ModifiesRange args.dst args.n s s' ∧
    m ≤ args.n ∧
    (∀ a < m, ∀ b < m, a < b → s'.mem (args.dst + a) < s'.mem (args.dst + b)) ∧
    (∀ a < m, s'.mem (args.dst + a) < args.n ∧ s.mem (args.flag + s'.mem (args.dst + a)) = 0) ∧
    (∀ p < args.n, s.mem (args.flag + p) = 0 → ∃ a < m, s'.mem (args.dst + a) = p) ∧
    memoryCost (filterZeroProg args) s ≤ 2 * args.n := by
  have hloop : ∀ k i₀ cnt t,
      i₀ + k = args.n → cnt ≤ i₀ →
      ModifiesRange args.dst args.n s t →
      (∀ a < cnt, ∀ b < cnt, a < b → t.mem (args.dst + a) < t.mem (args.dst + b)) →
      (∀ a < cnt, t.mem (args.dst + a) < i₀ ∧ s.mem (args.flag + t.mem (args.dst + a)) = 0) →
      (∀ p < i₀, s.mem (args.flag + p) = 0 → ∃ a < cnt, t.mem (args.dst + a) = p) →
      let res := (Memory.spec 0).clientResult t (iterate filterZeroStep args k (i₀, cnt))
      let t' := (Memory.spec 0).clientState t (iterate filterZeroStep args k (i₀, cnt))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate filterZeroStep args k (i₀, cnt))) ∧
      ModifiesRange args.dst args.n s t' ∧
      res.2 ≤ args.n ∧
      (∀ a < res.2, ∀ b < res.2, a < b → t'.mem (args.dst + a) < t'.mem (args.dst + b)) ∧
      (∀ a < res.2, t'.mem (args.dst + a) < args.n ∧
        s.mem (args.flag + t'.mem (args.dst + a)) = 0) ∧
      (∀ p < args.n, s.mem (args.flag + p) = 0 → ∃ a < res.2, t'.mem (args.dst + a) = p) ∧
      memoryCost (iterate filterZeroStep args k (i₀, cnt)) t ≤ 2 * k := by
    intro k
    induction k with
    | zero =>
      intro i₀ cnt t hik hci hmod hinc hmem hsurj
      have hi_eq : i₀ = args.n := by omega
      subst hi_eq
      refine ⟨validHistory_pure w t _, hmod, hci, hinc, hmem, hsurj, by simp [iterate]⟩
    | succ k ih =>
      intro i₀ cnt t hik hci hmod hinc hmem hsurj
      have hi₀ : i₀ < args.n := by omega
      have hfl_t : t.mem (args.flag + i₀) = s.mem (args.flag + i₀) := hmod.2 _ (by omega)
      by_cases hfl0 : s.mem (args.flag + i₀) = 0
      · let t₁ : Memory.State := ⟨Function.update t.mem (args.dst + cnt) i₀, t.frontier⟩
        have hstep_val : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (filterZeroStep (args, (i₀, cnt)))) := by
          unfold filterZeroStep; dsimp only
          refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
          rw [hfl_t]; simp only [hfl0, ↓reduceIte]
          exact validHistory_write_bind (by rw [hmod.1]; omega) (hn_fit.of_le (by omega))
            (validHistory_pure w _ _)
        have hstep_st : (Memory.spec 0).clientState t (filterZeroStep (args, (i₀, cnt))) = t₁ := by
          unfold filterZeroStep; dsimp only
          rw [clientState_bind_read, hfl_t]; simp only [hfl0, ↓reduceIte]
          rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
        have hstep_res : (Memory.spec 0).clientResult t (filterZeroStep (args, (i₀, cnt))) =
            (i₀ + 1, cnt + 1) := by
          unfold filterZeroStep; dsimp only
          rw [clientResult_bind_read, hfl_t]; simp only [hfl0, ↓reduceIte]
          rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
        have hmod1 : ModifiesRange args.dst args.n s t₁ :=
          hmod.trans (ModifiesRange.write (by omega) (by omega))
        have hinc1 : ∀ a < cnt + 1, ∀ b < cnt + 1, a < b →
            t₁.mem (args.dst + a) < t₁.mem (args.dst + b) := by
          intro a ha b hb hab
          have ha_lt : a < cnt := by omega
          simp only [t₁, Function.update_of_ne (by omega : args.dst + a ≠ args.dst + cnt)]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb_lt | rfl
          · simp only [Function.update_of_ne (by omega : args.dst + b ≠ args.dst + cnt)]
            exact hinc a ha_lt b hb_lt hab
          · simp only [Function.update_self]; exact (hmem a ha_lt).1
        have hmem1 : ∀ a < cnt + 1, t₁.mem (args.dst + a) < i₀ + 1 ∧
            s.mem (args.flag + t₁.mem (args.dst + a)) = 0 := by
          intro a ha
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha_lt | rfl
          · simp only [t₁, Function.update_of_ne (by omega : args.dst + a ≠ args.dst + cnt)]
            have := hmem a ha_lt; exact ⟨by omega, this.2⟩
          · simp only [t₁, Function.update_self]; exact ⟨by omega, hfl0⟩
        have hsurj1 : ∀ p < i₀ + 1, s.mem (args.flag + p) = 0 →
            ∃ a < cnt + 1, t₁.mem (args.dst + a) = p := by
          intro p hp hfp
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp_lt | rfl
          · obtain ⟨a, ha, haeq⟩ := hsurj p hp_lt hfp
            exact ⟨a, by omega,
              by simp [t₁, Function.update_of_ne (by omega : args.dst + a ≠ args.dst + cnt), haeq]⟩
          · exact ⟨cnt, by omega, by simp [t₁]⟩
        obtain ⟨hv2, hm2, hle2, hinc2, hmem2, hsurj2, hc2⟩ :=
          ih (i₀ + 1) (cnt + 1) t₁ (by omega) (by omega) hmod1 hinc1 hmem1 hsurj1
        refine ⟨(validHistory_bind w _ _ t).mpr
            ⟨hstep_val, by
              rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
          by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
          by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hle2,
          by rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
             exact hinc2,
          by rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
             exact hmem2,
          by rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
             exact hsurj2, ?_⟩
        rw [show iterate filterZeroStep args (k + 1) (i₀, cnt) =
            (filterZeroStep (args, (i₀, cnt))).bind (iterate filterZeroStep args k) from rfl,
          memoryCost_bind, hstep_res, hstep_st]
        have hcw : memoryCost (filterZeroStep (args, (i₀, cnt))) t = 2 := by
          unfold filterZeroStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hfl_t]
          simp only [hfl0, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
        omega
      · have hstep_val : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (filterZeroStep (args, (i₀, cnt)))) := by
          unfold filterZeroStep; dsimp only
          refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
          rw [hfl_t]; simp only [hfl0, ↓reduceIte]; exact validHistory_pure w t _
        have hstep_st : (Memory.spec 0).clientState t (filterZeroStep (args, (i₀, cnt))) = t := by
          unfold filterZeroStep; dsimp only
          rw [clientState_bind_read, hfl_t]; simp only [hfl0, ↓reduceIte]; rfl
        have hstep_res : (Memory.spec 0).clientResult t (filterZeroStep (args, (i₀, cnt))) =
            (i₀ + 1, cnt) := by
          unfold filterZeroStep; dsimp only
          rw [clientResult_bind_read, hfl_t]; simp only [hfl0, ↓reduceIte]; rfl
        have hmem1 : ∀ a < cnt, t.mem (args.dst + a) < i₀ + 1 ∧
            s.mem (args.flag + t.mem (args.dst + a)) = 0 :=
          fun a ha ↦ let ⟨h1, h2⟩ := hmem a ha; ⟨by omega, h2⟩
        have hsurj1 : ∀ p < i₀ + 1, s.mem (args.flag + p) = 0 →
            ∃ a < cnt, t.mem (args.dst + a) = p := by
          intro p hp hfp
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp_lt | rfl
          · exact hsurj p hp_lt hfp
          · exact (hfl0 hfp).elim
        obtain ⟨hv2, hm2, hle2, hinc2, hmem2, hsurj2, hc2⟩ :=
          ih (i₀ + 1) cnt t (by omega) (by omega) hmod hinc hmem1 hsurj1
        refine ⟨(validHistory_bind w _ _ t).mpr
            ⟨hstep_val, by
              rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
          by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
          by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hle2,
          by rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
             exact hinc2,
          by rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
             exact hmem2,
          by rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
             exact hsurj2, ?_⟩
        rw [show iterate filterZeroStep args (k + 1) (i₀, cnt) =
            (filterZeroStep (args, (i₀, cnt))).bind (iterate filterZeroStep args k) from rfl,
          memoryCost_bind, hstep_res, hstep_st]
        have hcw : memoryCost (filterZeroStep (args, (i₀, cnt))) t = 1 := by
          unfold filterZeroStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hfl_t]
          simp only [hfl0, ↓reduceIte, memoryCost_pure]
        omega
  obtain ⟨hv_all, hmod_all, hle_all, hinc_all, hmem_all, hsurj_all, hc_all⟩ :=
    hloop args.n 0 0 s (by omega) le_rfl (ModifiesRange.refl _ _ _) (fun _ h ↦ by omega)
      (fun _ h ↦ by omega) (fun _ h ↦ by omega)
  unfold filterZeroProg
  refine ⟨validHistory_bind_step hv_all (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hmod_all,
    by rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
       exact hle_all,
    by rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
       exact hinc_all,
    by rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
       exact hmem_all,
    by rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
       exact hsurj_all,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hc_all⟩

/-- Frontier-bounded Word-RAM realization certificate for `filterZeroProg`. -/
theorem filterZeroProg_realizesBounded :
    RealizesBounded .exact filterZeroProg WordEncoding.encode WordEncoding.encode
      (fun w args _ ↦
        Fits w 1 ∧
        Fits w (args.flag + args.n) ∧
        Fits w (args.dst + args.n))
      (fun _ _ ↦ 0) := by
  unfold filterZeroProg
  realize
  · obtain ⟨h1, hflF, hdstF⟩ := h
    refine iterationSafe_of_stepInv _ _ w _
      (fun k st _ ↦ st.1 + k = d.n ∧ st.2 ≤ st.1)
      (fun k st t ⟨hik, hle⟩ ↦ ?_)
      ⟨by omega, le_rfl⟩
    dsimp only [filterZeroStep]
    refine ⟨?_, ?_⟩
    · refine ⟨hflF.of_le (by omega), ?_⟩
      split_ifs
      · exact ⟨hdstF.of_le (by omega), hflF.of_le (by omega), hdstF.of_le (by omega)⟩
      · exact hflF.of_le (by omega)
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]; dsimp only; omega
      · rw [StateTransitionSpec.clientResult_pure]; dsimp only; omega

end Papers.arxiv_2112_14980

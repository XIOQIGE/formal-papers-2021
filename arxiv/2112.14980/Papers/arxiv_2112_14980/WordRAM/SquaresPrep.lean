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

/-!
# Certified Preprocessing and Query-Building Sub-Programs for Square Enumeration

## Main definitions

* `fillRawSquaresProg`: extracts `(x, y, x + y, y - x)` for all `n` input points.
* `sortBy2KeysProg`: stably radix-sorts `ord[0..m)` by a pair of key arrays `(key0, key1)`.
* `buildDualQueriesProg`: populates input + dual pair-query keys for `lookup2Prog`.

## Main results

* `fillRawSquaresProg_spec`, `fillRawSquaresProg_realizesBounded`
* `sortBy2KeysProg_spec`, `sortBy2KeysProg_realizesBounded`
* `buildDualQueriesProg_spec`, `buildDualQueriesProg_realizesBounded`
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private theorem sq_range_disj {a n b m x : ℕ} (h : a + n ≤ b ∨ b + m ≤ a) (hx : x < n) :
    a + x < b ∨ b + m ≤ a + x := by omega

/-! ### 1. Raw Coordinate and Diagonal Extraction (`fillRawSquaresProg`) -/

private def fillRawSqStep (env : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let base := env.1.1
  let n := env.1.2
  let i := env.2
  let x ← Memory.read (2 + 2 * i)
  let y ← Memory.read (2 + 2 * i + 1)
  let s ← signedAddProg (x, y)
  let d ← signedSubProg (y, x)
  Memory.write (base + i) x
  Memory.write (base + n + i) y
  Memory.write (base + 2 * n + i) s
  Memory.write (base + 3 * n + i) d
  pure (i + 1)

/-- Extract `x, y, x + y, y - x` for `i < args.2` from input slots `[2, 2 + 2n)` into four
contiguous length-`n` arrays starting at `args.1`. -/
def fillRawSquaresProg (args : ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate fillRawSqStep args args.2 0
  pure ()

theorem fillRawSquaresProg_spec {w : ℕ} (base n : ℕ) {s : Memory.State}
    (px py : ℕ → ℤ)
    (hbase : 2 + 2 * n ≤ base) (hfr : base + 4 * n ≤ s.frontier)
    (hin : ∀ i < n, s.mem (2 + 2 * i) = Signed.encode (px i) ∧
      s.mem (2 + 2 * i + 1) = Signed.encode (py i))
    (hfit : ∀ i < n,
      Fits w (Signed.encode (px i)) ∧ Fits w (Signed.encode (py i)) ∧
      Fits w (Signed.encode (px i + py i)) ∧ Fits w (Signed.encode (py i - px i))) :
    let s' := (Memory.spec 0).clientState s (fillRawSquaresProg (base, n))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRawSquaresProg (base, n))) ∧
    ModifiesRange base (4 * n) s s' ∧
    (∀ i < n,
      s'.mem (base + i) = Signed.encode (px i) ∧
      s'.mem (base + n + i) = Signed.encode (py i) ∧
      s'.mem (base + 2 * n + i) = Signed.encode (px i + py i) ∧
      s'.mem (base + 3 * n + i) = Signed.encode (py i - px i)) ∧
    memoryCost (fillRawSquaresProg (base, n)) s ≤ 6 * n := by
  have hloop : ∀ k i₀ t, i₀ + k = n →
      ModifiesRange base (4 * n) s t →
      (∀ j < i₀,
        t.mem (base + j) = Signed.encode (px j) ∧
        t.mem (base + n + j) = Signed.encode (py j) ∧
        t.mem (base + 2 * n + j) = Signed.encode (px j + py j) ∧
        t.mem (base + 3 * n + j) = Signed.encode (py j - px j)) →
      let t' := (Memory.spec 0).clientState t (iterate fillRawSqStep (base, n) k i₀)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate fillRawSqStep (base, n) k i₀)) ∧
      ModifiesRange base (4 * n) s t' ∧
      (∀ j < n,
        t'.mem (base + j) = Signed.encode (px j) ∧
        t'.mem (base + n + j) = Signed.encode (py j) ∧
        t'.mem (base + 2 * n + j) = Signed.encode (px j + py j) ∧
        t'.mem (base + 3 * n + j) = Signed.encode (py j - px j)) ∧
      memoryCost (iterate fillRawSqStep (base, n) k i₀) t ≤ 6 * k := by
    intro k
    induction k with
    | zero =>
      intro i₀ t hik hmod hpre
      have hi : i₀ = n := by omega
      subst hi
      exact ⟨validHistory_pure w t _, hmod, hpre, by simp [iterate]⟩
    | succ k ih =>
      intro i₀ t hik hmod hpre
      have hi : i₀ < n := by omega
      have hx_eq : t.mem (2 + 2 * i₀) = Signed.encode (px i₀) := by
        rw [hmod.2 _ (by omega)]; exact (hin i₀ hi).1
      have hy_eq : t.mem (2 + 2 * i₀ + 1) = Signed.encode (py i₀) := by
        rw [hmod.2 _ (by omega)]; exact (hin i₀ hi).2
      obtain ⟨hva, hsa, hra, hca⟩ := signedAddProg_spec (w := w) (px i₀) (py i₀) t
      obtain ⟨hvs, hss, hrs, hcs⟩ := signedSubProg_spec (w := w) (py i₀) (px i₀) t
      obtain ⟨hfx, hfy, hfs, hfd⟩ := hfit i₀ hi
      let t₁ : Memory.State :=
        ⟨Function.update (Function.update (Function.update (Function.update t.mem
          (base + i₀) (Signed.encode (px i₀)))
          (base + n + i₀) (Signed.encode (py i₀)))
          (base + 2 * n + i₀) (Signed.encode (px i₀ + py i₀)))
          (base + 3 * n + i₀) (Signed.encode (py i₀ - px i₀)), t.frontier⟩
      have hstep_val : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (fillRawSqStep ((base, n), i₀))) := by
        unfold fillRawSqStep; dsimp only
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hx_eq]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hy_eq]
        refine validHistory_bind_step hva ?_
        rw [clientState_width, hsa, clientResult_width, hra]
        refine validHistory_bind_step hvs ?_
        rw [clientState_width, hss, clientResult_width, hrs]
        refine validHistory_write_bind (by rw [hmod.1]; omega) hfx ?_
        refine validHistory_write_bind (by rw [hmod.1]; omega) hfy ?_
        refine validHistory_write_bind (by rw [hmod.1]; omega) hfs ?_
        exact validHistory_write_bind (by rw [hmod.1]; omega) hfd (validHistory_pure w _ _)
      have hstep_st :
          (Memory.spec 0).clientState t (fillRawSqStep ((base, n), i₀)) = t₁ := by
        unfold fillRawSqStep; dsimp only
        rw [clientState_bind_read, hx_eq, clientState_bind_read, hy_eq,
          StateTransitionSpec.clientState_bind, hsa, hra,
          StateTransitionSpec.clientState_bind, hss, hrs,
          clientState_bind_write, clientState_bind_write, clientState_bind_write,
          clientState_bind_write, StateTransitionSpec.clientState_pure]
      have hstep_res :
          (Memory.spec 0).clientResult t (fillRawSqStep ((base, n), i₀)) = i₀ + 1 := by
        unfold fillRawSqStep; dsimp only
        rw [clientResult_bind_read, hx_eq, clientResult_bind_read, hy_eq,
          StateTransitionSpec.clientResult_bind, hsa, hra,
          StateTransitionSpec.clientResult_bind, hss, hrs,
          clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
          clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      have hmod1 : ModifiesRange base (4 * n) s t₁ :=
        hmod.trans ⟨rfl, fun a ha ↦ by
          simp only [t₁, Function.update_of_ne (by omega : a ≠ base + 3 * n + i₀),
            Function.update_of_ne (by omega : a ≠ base + 2 * n + i₀),
            Function.update_of_ne (by omega : a ≠ base + n + i₀),
            Function.update_of_ne (by omega : a ≠ base + i₀)]⟩
      have hpre1 : ∀ j < i₀ + 1,
          t₁.mem (base + j) = Signed.encode (px j) ∧
          t₁.mem (base + n + j) = Signed.encode (py j) ∧
          t₁.mem (base + 2 * n + j) = Signed.encode (px j + py j) ∧
          t₁.mem (base + 3 * n + j) = Signed.encode (py j - px j) := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
        · obtain ⟨h1, h2, h3, h4⟩ := hpre j hjlt
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [t₁, Function.update_of_ne (by omega : base + j ≠ base + 3 * n + i₀),
              Function.update_of_ne (by omega : base + j ≠ base + 2 * n + i₀),
              Function.update_of_ne (by omega : base + j ≠ base + n + i₀),
              Function.update_of_ne (by omega : base + j ≠ base + i₀), h1]
          · simp [t₁, Function.update_of_ne (by omega : base + n + j ≠ base + 3 * n + i₀),
              Function.update_of_ne (by omega : base + n + j ≠ base + 2 * n + i₀),
              Function.update_of_ne (by omega : base + n + j ≠ base + n + i₀),
              Function.update_of_ne (by omega : base + n + j ≠ base + i₀), h2]
          · simp [t₁, Function.update_of_ne (by omega : base + 2 * n + j ≠ base + 3 * n + i₀),
              Function.update_of_ne (by omega : base + 2 * n + j ≠ base + 2 * n + i₀),
              Function.update_of_ne (by omega : base + 2 * n + j ≠ base + n + i₀),
              Function.update_of_ne (by omega : base + 2 * n + j ≠ base + i₀), h3]
          · simp [t₁, Function.update_of_ne (by omega : base + 3 * n + j ≠ base + 3 * n + i₀),
              Function.update_of_ne (by omega : base + 3 * n + j ≠ base + 2 * n + i₀),
              Function.update_of_ne (by omega : base + 3 * n + j ≠ base + n + i₀),
              Function.update_of_ne (by omega : base + 3 * n + j ≠ base + i₀), h4]
        · rw [hjeq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [t₁, Function.update_of_ne (by omega : base + i₀ ≠ base + 3 * n + i₀),
              Function.update_of_ne (by omega : base + i₀ ≠ base + 2 * n + i₀),
              Function.update_of_ne (by omega : base + i₀ ≠ base + n + i₀)]
          · simp [t₁, Function.update_of_ne (by omega : base + n + i₀ ≠ base + 3 * n + i₀),
              Function.update_of_ne (by omega : base + n + i₀ ≠ base + 2 * n + i₀)]
          · simp [t₁, Function.update_of_ne (by omega : base + 2 * n + i₀ ≠ base + 3 * n + i₀)]
          · simp [t₁]
      obtain ⟨hv2, hm2, hpre2, hc2⟩ := ih (i₀ + 1) t₁ (by omega) hmod1 hpre1
      refine ⟨(validHistory_bind w _ _ t).mpr
          ⟨hstep_val, by
            rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
        by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
        by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hpre2, ?_⟩
      rw [show iterate fillRawSqStep (base, n) (k + 1) i₀ =
          (fillRawSqStep ((base, n), i₀)).bind (iterate fillRawSqStep (base, n) k) from rfl,
        memoryCost_bind, hstep_res, hstep_st]
      have hcw : memoryCost (fillRawSqStep ((base, n), i₀)) t = 6 := by
        unfold fillRawSqStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hx_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hy_eq,
          memoryCost_bind', hca, hsa, hra, memoryCost_bind', hcs, hss, hrs,
          memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
          memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write, memoryCost_pure]
      omega
  obtain ⟨hv, hmod, hout, hcost⟩ :=
    hloop n 0 s (by omega) (ModifiesRange.refl _ _ _) (fun _ h ↦ by omega)
  unfold fillRawSquaresProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hmod,
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hout,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hcost⟩

theorem fillRawSquaresProg_realizesBounded :
    RealizesBounded .exact fillRawSquaresProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 3 ∧
        Fits w (args.1 + 4 * args.2) ∧
        2 + 2 * args.2 ≤ args.1 ∧
        ∀ i < args.2,
          (∃ x y : ℤ, s.mem (2 + 2 * i) = Signed.encode x ∧
            s.mem (2 + 2 * i + 1) = Signed.encode y) ∧
          Fits w (s.mem (2 + 2 * i) + s.mem (2 + 2 * i + 1) + 3))
      (fun _ _ ↦ 0) := by
  have ha := signedAddProg_realizesBounded
  have hs := signedSubProg_realizesBounded
  unfold fillRawSquaresProg
  realize
  obtain ⟨h3, hfrF, hbase, hinF⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun k i t ↦ i + k = d.2 ∧ ModifiesRange d.1 (4 * d.2) s t)
    (fun k i t ⟨hik, hmod⟩ ↦ ?_)
    ⟨by omega, ModifiesRange.refl _ _ _⟩
  have hi : i < d.2 := by omega
  have hx_eq : t.mem (2 + 2 * i) = s.mem (2 + 2 * i) := hmod.2 _ (by omega)
  have hy_eq : t.mem (2 + 2 * i + 1) = s.mem (2 + 2 * i + 1) := hmod.2 _ (by omega)
  obtain ⟨⟨px, py, hpx, hpy⟩, hxy_s⟩ := hinF i hi
  have hxy : Fits w (t.mem (2 + 2 * i) + t.mem (2 + 2 * i + 1) + 3) := by
    rw [hx_eq, hy_eq]; exact hxy_s
  have hsa_st : (Memory.spec 0).clientState t
      (signedAddProg (t.mem (2 + 2 * i), t.mem (2 + 2 * i + 1))) = t := by
    rw [hx_eq, hy_eq, hpx, hpy]; exact (signedAddProg_spec (w := w) px py t).2.1
  have hss_st : (Memory.spec 0).clientState t
      (signedSubProg (t.mem (2 + 2 * i + 1), t.mem (2 + 2 * i))) = t := by
    rw [hx_eq, hy_eq, hpx, hpy]; exact (signedSubProg_spec (w := w) py px t).2.1
  dsimp only [fillRawSqStep]
  refine ⟨?_, ?_, ?_⟩
  · repeat (first | constructor | exact hxy.of_le (by omega) | exact hfrF.of_le (by omega))
  · rw [clientResult_bind_read, clientResult_bind_read, StateTransitionSpec.clientResult_bind,
      hsa_st, StateTransitionSpec.clientResult_bind, hss_st,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, StateTransitionSpec.clientResult_pure]
    omega
  · rw [clientState_bind_read, clientState_bind_read, StateTransitionSpec.clientState_bind,
      hsa_st, StateTransitionSpec.clientState_bind, hss_st,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, StateTransitionSpec.clientState_pure]
    exact hmod.trans ⟨rfl, fun a ha' ↦ by
      simp only [Function.update_of_ne (by omega : a ≠ d.1 + 3 * d.2 + i),
        Function.update_of_ne (by omega : a ≠ d.1 + 2 * d.2 + i),
        Function.update_of_ne (by omega : a ≠ d.1 + d.2 + i),
        Function.update_of_ne (by omega : a ≠ d.1 + i)]⟩

/-! ### 2. Two-Key Radix Sort Wrapper (`sortBy2KeysProg`) -/

/-- Arguments for `sortBy2KeysProg`: stably sorts `ord[0..m)` by `(key0, key1)`. -/
structure SortBy2KeysArgs where
  /-- Point-index array to sort in place. -/ ord : ℕ
  /-- Scratch array for radix sort. -/ tmp : ℕ
  /-- Histogram/count scratch array of length `n`. -/ cnt : ℕ
  /-- Two-word key-pointer table base address. -/ keyPtrs : ℕ
  /-- Primary key array base address. -/ key0 : ℕ
  /-- Secondary key array base address. -/ key1 : ℕ
  /-- Number of items `m` to sort. -/ m : ℕ
  /-- Key alphabet size `n`. -/ n : ℕ

/-- Word-encoding equivalence for `SortBy2KeysArgs`. -/
@[expose] def SortBy2KeysArgs.equiv :
    SortBy2KeysArgs ≃ ((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((((a.ord, a.tmp), a.cnt), a.keyPtrs), a.key0), a.key1), a.m), a.n)
  invFun := fun (((((((o, t), c), kp), k0), k1), m), n) ↦ ⟨o, t, c, kp, k0, k1, m, n⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding SortBy2KeysArgs := .ofEquiv SortBy2KeysArgs.equiv

/-- Write `(key0, key1)` into `keyPtrs[0..1]` and run 2-pass `radixSortMultiProg` on `ord[0..m)`. -/
def sortBy2KeysProg (args : SortBy2KeysArgs) : Memory.Prog Unit := do
  Memory.write args.keyPtrs args.key0
  Memory.write (args.keyPtrs + 1) args.key1
  radixSortMultiProg ⟨args.ord, args.tmp, args.cnt, args.keyPtrs, 2, args.m, args.n⟩

/-- Layout and key-range preconditions for `sortBy2KeysProg`. -/
@[expose] def SortBy2KeysValid (args : SortBy2KeysArgs) (s : Memory.State) : Prop :=
  args.ord + args.m ≤ s.frontier ∧
  args.tmp + args.m ≤ s.frontier ∧
  args.cnt + args.n ≤ s.frontier ∧
  args.keyPtrs + 2 ≤ s.frontier ∧
  args.key0 + args.n ≤ s.frontier ∧
  args.key1 + args.n ≤ s.frontier ∧
  (args.ord + args.m ≤ args.tmp ∨ args.tmp + args.m ≤ args.ord) ∧
  (args.ord + args.m ≤ args.cnt ∨ args.cnt + args.n ≤ args.ord) ∧
  (args.tmp + args.m ≤ args.cnt ∨ args.cnt + args.n ≤ args.tmp) ∧
  (args.keyPtrs + 2 ≤ args.ord ∨ args.ord + args.m ≤ args.keyPtrs) ∧
  (args.keyPtrs + 2 ≤ args.tmp ∨ args.tmp + args.m ≤ args.keyPtrs) ∧
  (args.keyPtrs + 2 ≤ args.cnt ∨ args.cnt + args.n ≤ args.keyPtrs) ∧
  (args.key0 + args.n ≤ args.ord ∨ args.ord + args.m ≤ args.key0) ∧
  (args.key0 + args.n ≤ args.tmp ∨ args.tmp + args.m ≤ args.key0) ∧
  (args.key0 + args.n ≤ args.cnt ∨ args.cnt + args.n ≤ args.key0) ∧
  (args.key0 + args.n ≤ args.keyPtrs ∨ args.keyPtrs + 2 ≤ args.key0) ∧
  (args.key1 + args.n ≤ args.ord ∨ args.ord + args.m ≤ args.key1) ∧
  (args.key1 + args.n ≤ args.tmp ∨ args.tmp + args.m ≤ args.key1) ∧
  (args.key1 + args.n ≤ args.cnt ∨ args.cnt + args.n ≤ args.key1) ∧
  (args.key1 + args.n ≤ args.keyPtrs ∨ args.keyPtrs + 2 ≤ args.key1) ∧
  (∀ i < args.m, s.mem (args.ord + i) < args.n) ∧
  (∀ v < args.n, s.mem (args.key0 + v) < args.n ∧ s.mem (args.key1 + v) < args.n)

private theorem sortBy2Keys_phase1 (args : SortBy2KeysArgs) {s : Memory.State}
    (hv : SortBy2KeysValid args s) :
    let s₁ : Memory.State :=
      ⟨Function.update (Function.update s.mem args.keyPtrs args.key0) (args.keyPtrs + 1) args.key1,
        s.frontier⟩
    RadixSortValid ⟨args.ord, args.tmp, args.cnt, args.keyPtrs, 2, args.m, args.n⟩ s₁ ∧
    (∀ i < args.m, s₁.mem (args.ord + i) = s.mem (args.ord + i)) ∧
    (∀ c < 2, ∀ v < args.n, s₁.mem (s₁.mem (args.keyPtrs + c) + v) =
      if c = 0 then s.mem (args.key0 + v) else s.mem (args.key1 + v)) := by
  obtain ⟨ho_fr, ht_fr, hc_fr, hkp_fr, hk0_fr, hk1_fr, hot, hoc, htc, hkpo, hkpt, hkpc,
    hk0o, hk0t, hk0c, hk0kp, hk1o, hk1t, hk1c, hk1kp, hord_lt, hkeys_lt⟩ := hv
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update s.mem args.keyPtrs args.key0) (args.keyPtrs + 1) args.key1,
      s.frontier⟩
  have hmod1 : ModifiesRange args.keyPtrs 2 s s₁ :=
    ⟨rfl, fun a ha ↦ by
      simp only [s₁, Function.update_of_ne (by omega : a ≠ args.keyPtrs + 1),
        Function.update_of_ne (by omega : a ≠ args.keyPtrs)]⟩
  have hord1 : ∀ i < args.m, s₁.mem (args.ord + i) = s.mem (args.ord + i) :=
    fun i hi ↦ hmod1.2 _ (sq_range_disj (Or.symm hkpo) hi)
  have hkp1 : ∀ c < 2, s₁.mem (args.keyPtrs + c) = if c = 0 then args.key0 else args.key1 := by
    intro c hc; interval_cases c <;> simp [s₁]
  have hkey1 : ∀ c < 2, ∀ v < args.n, s₁.mem (s₁.mem (args.keyPtrs + c) + v) =
      if c = 0 then s.mem (args.key0 + v) else s.mem (args.key1 + v) := by
    intro c hc v hv'; rw [hkp1 c hc]
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]; exact hmod1.2 _ (sq_range_disj hk0kp hv')
    · simp only [hc0, ↓reduceIte]; exact hmod1.2 _ (sq_range_disj hk1kp hv')
  refine ⟨⟨ho_fr, ht_fr, hc_fr, hkp_fr, hot, hoc, htc, hkpo, hkpt, hkpc,
    ?_, ?_, ?_, ?_, ?_⟩, hord1, hkey1⟩
  · intro c hc i hi
    change s₁.mem (args.keyPtrs + c) + s₁.mem (args.ord + i) < s₁.frontier
    rw [hkp1 c hc, hord1 i hi]
    have hv' := hord_lt i hi
    split_ifs
    · exact lt_of_lt_of_le (Nat.add_lt_add_left hv' _) hk0_fr
    · exact lt_of_lt_of_le (Nat.add_lt_add_left hv' _) hk1_fr
  · intro c hc i hi
    change s₁.mem (args.keyPtrs + c) + s₁.mem (args.ord + i) < args.ord ∨
      args.ord + args.m ≤ s₁.mem (args.keyPtrs + c) + s₁.mem (args.ord + i)
    rw [hkp1 c hc, hord1 i hi]
    have hv' := hord_lt i hi
    split_ifs
    · exact sq_range_disj hk0o hv'
    · exact sq_range_disj hk1o hv'
  · intro c hc i hi
    change s₁.mem (args.keyPtrs + c) + s₁.mem (args.ord + i) < args.tmp ∨
      args.tmp + args.m ≤ s₁.mem (args.keyPtrs + c) + s₁.mem (args.ord + i)
    rw [hkp1 c hc, hord1 i hi]
    have hv' := hord_lt i hi
    split_ifs
    · exact sq_range_disj hk0t hv'
    · exact sq_range_disj hk1t hv'
  · intro c hc i hi
    change s₁.mem (args.keyPtrs + c) + s₁.mem (args.ord + i) < args.cnt ∨
      args.cnt + args.n ≤ s₁.mem (args.keyPtrs + c) + s₁.mem (args.ord + i)
    rw [hkp1 c hc, hord1 i hi]
    have hv' := hord_lt i hi
    split_ifs
    · exact sq_range_disj hk0c hv'
    · exact sq_range_disj hk1c hv'
  · intro c hc i hi
    change s₁.mem (s₁.mem (args.keyPtrs + c) + s₁.mem (args.ord + i)) < args.n
    rw [hord1 i hi, hkey1 c hc _ (hord_lt i hi)]
    split_ifs
    · exact (hkeys_lt _ (hord_lt i hi)).1
    · exact (hkeys_lt _ (hord_lt i hi)).2

theorem sortBy2KeysProg_spec {w : ℕ} (args : SortBy2KeysArgs) {s : Memory.State}
    (hv : SortBy2KeysValid args s) (hwf : Memory.WellFormed w s)
    (hm_fit : Fits w args.m) (hk0_fit : Fits w args.key0) (hk1_fit : Fits w args.key1) :
    let s' := (Memory.spec 0).clientState s (sortBy2KeysProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (sortBy2KeysProg args)) ∧
    s'.frontier = s.frontier ∧
    (∀ a,
      (a < args.ord ∨ args.ord + args.m ≤ a) →
      (a < args.tmp ∨ args.tmp + args.m ≤ a) →
      (a < args.cnt ∨ args.cnt + args.n ≤ a) →
      (a < args.keyPtrs ∨ args.keyPtrs + 2 ≤ a) →
      s'.mem a = s.mem a) ∧
    (∃ σ : Equiv.Perm (Fin args.m),
      (∀ i : Fin args.m, s'.mem (args.ord + i.1) = s.mem (args.ord + (σ i).1)) ∧
      (∀ p q : Fin args.m, p.1 < q.1 →
        let vp := s'.mem (args.ord + p.1)
        let vq := s'.mem (args.ord + q.1)
        s.mem (args.key0 + vp) < s.mem (args.key0 + vq) ∨
        (s.mem (args.key0 + vp) = s.mem (args.key0 + vq) ∧
          s.mem (args.key1 + vp) < s.mem (args.key1 + vq)) ∨
        (s.mem (args.key0 + vp) = s.mem (args.key0 + vq) ∧
          s.mem (args.key1 + vp) = s.mem (args.key1 + vq) ∧
          (σ p).1 < (σ q).1))) ∧
    memoryCost (sortBy2KeysProg args) s ≤ 2 * (3 * args.n + 11 * args.m + 1) + 2 := by
  have hkp_fr : args.keyPtrs + 2 ≤ s.frontier := hv.2.2.2.1
  have hord_lt : ∀ i < args.m, s.mem (args.ord + i) < args.n :=
    hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update s.mem args.keyPtrs args.key0) (args.keyPtrs + 1) args.key1,
      s.frontier⟩
  obtain ⟨hrsv, hord1, hkey1⟩ := sortBy2Keys_phase1 args hv
  have hord1' : ∀ i < args.m, s₁.mem (args.ord + i) = s.mem (args.ord + i) := hord1
  have hkey1' : ∀ c < 2, ∀ v < args.n, s₁.mem (s₁.mem (args.keyPtrs + c) + v) =
      if c = 0 then s.mem (args.key0 + v) else s.mem (args.key1 + v) := hkey1
  have hwf1 : Memory.WellFormed w s₁ := by
    refine ⟨hwf.1, fun a ↦ ?_⟩
    by_cases h1 : a = args.keyPtrs + 1
    · subst h1; simpa [s₁] using hk1_fit
    · by_cases h0 : a = args.keyPtrs
      · subst h0; simp only [s₁, Function.update_of_ne h1, Function.update_self]; exact hk0_fit
      · simp only [s₁, Function.update_of_ne h1, Function.update_of_ne h0]; exact hwf.2 a
  obtain ⟨hv_rs, hmod_rs, ⟨σ, hσ_eq, hσ_sort⟩, hc_rs⟩ :=
    radixSortMultiProg_spec (w := w) ⟨args.ord, args.tmp, args.cnt, args.keyPtrs, 2, args.m, args.n⟩
      hrsv hwf1 hm_fit
  dsimp only at hmod_rs hσ_eq hσ_sort hc_rs
  have hst : (Memory.spec 0).clientState s (sortBy2KeysProg args) =
      (Memory.spec 0).clientState s₁
        (radixSortMultiProg ⟨args.ord, args.tmp, args.cnt, args.keyPtrs, 2, args.m, args.n⟩) := by
    unfold sortBy2KeysProg; rw [clientState_bind_write, clientState_bind_write]
  refine ⟨?_, by rw [hst, hmod_rs.1], ?_, ⟨σ, ?_, ?_⟩, ?_⟩
  · unfold sortBy2KeysProg
    refine validHistory_write_bind (by omega) hk0_fit ?_
    refine validHistory_write_bind (by dsimp only; omega) hk1_fit ?_
    exact hv_rs
  · intro a h1 h2 h3 h4
    rw [hst, hmod_rs.2 a h1 h3 h2]
    simp only [Function.update_of_ne (by omega : a ≠ args.keyPtrs + 1),
      Function.update_of_ne (by omega : a ≠ args.keyPtrs)]
  · intro i
    rw [hst]
    exact (hσ_eq i).trans (hord1' (σ i).1 (σ i).2)
  · intro p q hpq
    rw [hst]
    let s₂ := (Memory.spec 0).clientState s₁
      (radixSortMultiProg ⟨args.ord, args.tmp, args.cnt, args.keyPtrs, 2, args.m, args.n⟩)
    have hvp : s₂.mem (args.ord + p.1) < args.n := by
      change ((Memory.spec 0).clientState s₁ _).mem (args.ord + p.1) < args.n
      rw [hσ_eq p]
      change s₁.mem (args.ord + (σ p).1) < args.n
      rw [hord1' (σ p).1 (σ p).2]
      exact hord_lt (σ p).1 (σ p).2
    have hvq : s₂.mem (args.ord + q.1) < args.n := by
      change ((Memory.spec 0).clientState s₁ _).mem (args.ord + q.1) < args.n
      rw [hσ_eq q]
      change s₁.mem (args.ord + (σ q).1) < args.n
      rw [hord1' (σ q).1 (σ q).2]
      exact hord_lt (σ q).1 (σ q).2
    have hk_eq : ∀ c < 2, ∀ v < args.n,
        (fun c v ↦ s₁.mem (s₁.mem (args.keyPtrs + c) + v)) c v =
        if c = 0 then s.mem (args.key0 + v) else s.mem (args.key1 + v) := hkey1'
    rcases hσ_sort p q hpq with ⟨c, _, hc2, hpre, hlt⟩ | ⟨heq, hle⟩
    · interval_cases c
      · left
        have h0 : s₁.mem (s₁.mem (args.keyPtrs + 0) + s₂.mem (args.ord + p.1)) <
            s₁.mem (s₁.mem (args.keyPtrs + 0) + s₂.mem (args.ord + q.1)) := hlt
        rw [hkey1' 0 (by omega) _ hvp, hkey1' 0 (by omega) _ hvq] at h0
        simpa using h0
      · right; left
        have h0 : s₁.mem (s₁.mem (args.keyPtrs + 0) + s₂.mem (args.ord + p.1)) =
            s₁.mem (s₁.mem (args.keyPtrs + 0) + s₂.mem (args.ord + q.1)) :=
          hpre 0 (Nat.zero_le _) (by omega)
        have h1 : s₁.mem (s₁.mem (args.keyPtrs + 1) + s₂.mem (args.ord + p.1)) <
            s₁.mem (s₁.mem (args.keyPtrs + 1) + s₂.mem (args.ord + q.1)) := hlt
        rw [hkey1' 0 (by omega) _ hvp, hkey1' 0 (by omega) _ hvq] at h0
        rw [hkey1' 1 (by omega) _ hvp, hkey1' 1 (by omega) _ hvq] at h1
        exact ⟨by simpa using h0, by simpa using h1⟩
    · right; right
      have h0 : s₁.mem (s₁.mem (args.keyPtrs + 0) + s₂.mem (args.ord + p.1)) =
          s₁.mem (s₁.mem (args.keyPtrs + 0) + s₂.mem (args.ord + q.1)) :=
        heq 0 (Nat.zero_le _) (by omega)
      have h1 : s₁.mem (s₁.mem (args.keyPtrs + 1) + s₂.mem (args.ord + p.1)) =
          s₁.mem (s₁.mem (args.keyPtrs + 1) + s₂.mem (args.ord + q.1)) :=
        heq 1 (Nat.zero_le _) (by omega)
      rw [hkey1' 0 (by omega) _ hvp, hkey1' 0 (by omega) _ hvq] at h0
      rw [hkey1' 1 (by omega) _ hvp, hkey1' 1 (by omega) _ hvq] at h1
      exact ⟨by simpa using h0, by simpa using h1, hle⟩
  · unfold sortBy2KeysProg
    rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write,
      clientState_write]
    have hcr : memoryCost
        (radixSortMultiProg ⟨args.ord, args.tmp, args.cnt, args.keyPtrs, 2, args.m, args.n⟩) s₁ ≤
        2 * (3 * args.n + 11 * args.m + 1) := hc_rs
    change 1 + (1 + memoryCost
      (radixSortMultiProg ⟨args.ord, args.tmp, args.cnt, args.keyPtrs, 2, args.m, args.n⟩) s₁) ≤ _
    omega

theorem sortBy2KeysProg_realizesBounded :
    RealizesBounded .exact sortBy2KeysProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 2 ∧
        Fits w (args.ord + args.m) ∧
        Fits w (args.tmp + args.m) ∧
        Fits w (args.cnt + args.n) ∧
        Fits w (args.keyPtrs + 2) ∧
        Fits w args.key0 ∧
        Fits w args.key1 ∧
        SortBy2KeysValid args s)
      (fun _ _ ↦ 0) := by
  have hrs := radixSortMultiProg_realizesBounded
  unfold sortBy2KeysProg
  realize
  · exact h.2.2.2.2.1.of_le (by omega)
  · exact h.1
  · exact h.1.of_le (by omega)
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.1.of_le (by omega)
  · exact (sortBy2Keys_phase1 d h.2.2.2.2.2.2.2).1

/-! ### 3. Dual Pair-Query Builder (`buildDualQueriesProg`) -/

/-- Arguments for `buildDualQueriesProg`: copies `src0[0..n), src1[0..n)` to `key0, key1`
and writes `2 * q` dual queries `(src0[qA[t]], src1[qB[t]])` and `(src0[qB[t]], src1[qA[t]])`. -/
structure BuildDualArgs where
  /-- Source array for key coordinate `0`. -/ src0 : ℕ
  /-- Source array for key coordinate `1`. -/ src1 : ℕ
  /-- First pair-endpoint index buffer. -/ qA : ℕ
  /-- Second pair-endpoint index buffer. -/ qB : ℕ
  /-- Output key-`0` table (input + `2 * q` queries). -/ key0 : ℕ
  /-- Output key-`1` table (input + `2 * q` queries). -/ key1 : ℕ
  /-- Number of input points `n`. -/ n : ℕ
  /-- Number of candidate pairs `q`. -/ q : ℕ

/-- Word-encoding equivalence for `BuildDualArgs`. -/
@[expose] def BuildDualArgs.equiv :
    BuildDualArgs ≃ ((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((((a.src0, a.src1), a.qA), a.qB), a.key0), a.key1), a.n), a.q)
  invFun := fun (((((((s0, s1), a), b), k0), k1), n), q) ↦ ⟨s0, s1, a, b, k0, k1, n, q⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding BuildDualArgs := .ofEquiv BuildDualArgs.equiv

private def buildDualStep (env : BuildDualArgs × ℕ) : Memory.Prog ℕ := do
  let t := env.2
  let a ← Memory.read (env.1.qA + t)
  let b ← Memory.read (env.1.qB + t)
  let v0a ← Memory.read (env.1.src0 + a)
  let v1b ← Memory.read (env.1.src1 + b)
  let v0b ← Memory.read (env.1.src0 + b)
  let v1a ← Memory.read (env.1.src1 + a)
  Memory.write (env.1.key0 + env.1.n + 2 * t) v0a
  Memory.write (env.1.key1 + env.1.n + 2 * t) v1b
  Memory.write (env.1.key0 + env.1.n + 2 * t + 1) v0b
  Memory.write (env.1.key1 + env.1.n + 2 * t + 1) v1a
  pure (t + 1)

/-- Copy base keys and populate `2 * args.q` dual-pair queries into `key0` and `key1`. -/
def buildDualQueriesProg (args : BuildDualArgs) : Memory.Prog Unit := do
  copyRangeProg ⟨args.src0, args.key0, args.n⟩
  copyRangeProg ⟨args.src1, args.key1, args.n⟩
  let _ ← iterate buildDualStep args args.q 0
  pure ()

/-- Layout preconditions for `buildDualQueriesProg`. -/
@[expose] def BuildDualValid (args : BuildDualArgs) (s : Memory.State) : Prop :=
  let m := args.n + 2 * args.q
  args.src0 + args.n ≤ s.frontier ∧
  args.src1 + args.n ≤ s.frontier ∧
  args.qA + args.q ≤ s.frontier ∧
  args.qB + args.q ≤ s.frontier ∧
  args.key0 + m ≤ s.frontier ∧
  args.key1 + m ≤ s.frontier ∧
  (args.src0 + args.n ≤ args.key0 ∨ args.key0 + m ≤ args.src0) ∧
  (args.src0 + args.n ≤ args.key1 ∨ args.key1 + m ≤ args.src0) ∧
  (args.src1 + args.n ≤ args.key0 ∨ args.key0 + m ≤ args.src1) ∧
  (args.src1 + args.n ≤ args.key1 ∨ args.key1 + m ≤ args.src1) ∧
  (args.qA + args.q ≤ args.key0 ∨ args.key0 + m ≤ args.qA) ∧
  (args.qA + args.q ≤ args.key1 ∨ args.key1 + m ≤ args.qA) ∧
  (args.qB + args.q ≤ args.key0 ∨ args.key0 + m ≤ args.qB) ∧
  (args.qB + args.q ≤ args.key1 ∨ args.key1 + m ≤ args.qB) ∧
  (args.key0 + m ≤ args.key1 ∨ args.key1 + m ≤ args.key0) ∧
  (∀ t < args.q, s.mem (args.qA + t) < args.n ∧ s.mem (args.qB + t) < args.n)

theorem buildDualQueriesProg_spec {w : ℕ} (args : BuildDualArgs) {s : Memory.State}
    (hv : BuildDualValid args s) (hwf : Memory.WellFormed w s) :
    let m := args.n + 2 * args.q
    let s' := (Memory.spec 0).clientState s (buildDualQueriesProg args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildDualQueriesProg args)) ∧
    ModifiesTwoRanges args.key0 m args.key1 m s s' ∧
    (∀ p < args.n,
      s'.mem (args.key0 + p) = s.mem (args.src0 + p) ∧
      s'.mem (args.key1 + p) = s.mem (args.src1 + p)) ∧
    (∀ t < args.q,
      let a := s.mem (args.qA + t)
      let b := s.mem (args.qB + t)
      s'.mem (args.key0 + (args.n + 2 * t)) = s.mem (args.src0 + a) ∧
      s'.mem (args.key1 + (args.n + 2 * t)) = s.mem (args.src1 + b) ∧
      s'.mem (args.key0 + (args.n + 2 * t + 1)) = s.mem (args.src0 + b) ∧
      s'.mem (args.key1 + (args.n + 2 * t + 1)) = s.mem (args.src1 + a)) ∧
    memoryCost (buildDualQueriesProg args) s ≤ 4 * args.n + 10 * args.q := by
  let m := args.n + 2 * args.q
  obtain ⟨hs0_fr, hs1_fr, hqa_fr, hqb_fr, hk0_fr, hk1_fr,
    hs0k0, hs0k1, hs1k0, hs1k1, hqak0, hqak1, hqbk0, hqbk1, hk0k1, hq_lt⟩ := hv
  obtain ⟨hv1, hmod1, hcp1, hc1⟩ := copyRangeProg_spec (w := w) ⟨args.src0, args.key0, args.n⟩
    hs0_fr (by dsimp only; omega) (by dsimp only; omega) hwf
  dsimp only at hmod1 hcp1 hc1
  let s₁ := (Memory.spec 0).clientState s (copyRangeProg ⟨args.src0, args.key0, args.n⟩)
  have hwf1 : Memory.WellFormed w s₁ := wellFormed_clientState _ hwf hv1
  obtain ⟨hv2, hmod2, hcp2, hc2⟩ := copyRangeProg_spec (w := w) ⟨args.src1, args.key1, args.n⟩
    (by rw [hmod1.1]; exact hs1_fr) (by dsimp only; rw [hmod1.1]; omega) (by dsimp only; omega) hwf1
  dsimp only at hmod2 hcp2 hc2
  let s₂ := (Memory.spec 0).clientState s₁ (copyRangeProg ⟨args.src1, args.key1, args.n⟩)
  have hmod1w : ModifiesRange args.key0 m s s₁ :=
    ⟨hmod1.1, fun a ha ↦ hmod1.2 a (by omega)⟩
  have hmod2w : ModifiesRange args.key1 m s₁ s₂ :=
    ⟨hmod2.1, fun a ha ↦ hmod2.2 a (by omega)⟩
  have hmod12 : ModifiesTwoRanges args.key0 m args.key1 m s s₂ :=
    hmod1w.toTwoLeft.trans hmod2w.toTwoRight
  have hbase_s2 : ∀ p < args.n,
      s₂.mem (args.key0 + p) = s.mem (args.src0 + p) ∧
      s₂.mem (args.key1 + p) = s.mem (args.src1 + p) := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [hmod2.2 _ (by have := sq_range_disj hk0k1 (by omega : p < m); omega)]; exact hcp1 p hp
    · rw [hcp2 p hp, hmod1.2 _ (by have := sq_range_disj hs1k0 hp; omega)]
  have hloop : ∀ k t₀ t, t₀ + k = args.q →
      ModifiesTwoRanges args.key0 m args.key1 m s t →
      (∀ p < args.n,
        t.mem (args.key0 + p) = s.mem (args.src0 + p) ∧
        t.mem (args.key1 + p) = s.mem (args.src1 + p)) →
      (∀ j < t₀,
        let a := s.mem (args.qA + j)
        let b := s.mem (args.qB + j)
        t.mem (args.key0 + (args.n + 2 * j)) = s.mem (args.src0 + a) ∧
        t.mem (args.key1 + (args.n + 2 * j)) = s.mem (args.src1 + b) ∧
        t.mem (args.key0 + (args.n + 2 * j + 1)) = s.mem (args.src0 + b) ∧
        t.mem (args.key1 + (args.n + 2 * j + 1)) = s.mem (args.src1 + a)) →
      let t' := (Memory.spec 0).clientState t (iterate buildDualStep args k t₀)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate buildDualStep args k t₀)) ∧
      ModifiesTwoRanges args.key0 m args.key1 m s t' ∧
      (∀ p < args.n,
        t'.mem (args.key0 + p) = s.mem (args.src0 + p) ∧
        t'.mem (args.key1 + p) = s.mem (args.src1 + p)) ∧
      (∀ j < args.q,
        let a := s.mem (args.qA + j)
        let b := s.mem (args.qB + j)
        t'.mem (args.key0 + (args.n + 2 * j)) = s.mem (args.src0 + a) ∧
        t'.mem (args.key1 + (args.n + 2 * j)) = s.mem (args.src1 + b) ∧
        t'.mem (args.key0 + (args.n + 2 * j + 1)) = s.mem (args.src0 + b) ∧
        t'.mem (args.key1 + (args.n + 2 * j + 1)) = s.mem (args.src1 + a)) ∧
      memoryCost (iterate buildDualStep args k t₀) t ≤ 10 * k := by
    intro k
    induction k with
    | zero =>
      intro t₀ t htk hmod hb hqpre
      have htq : t₀ = args.q := by omega
      subst htq
      exact ⟨validHistory_pure w t _, hmod, hb, hqpre, by simp [iterate]⟩
    | succ k ih =>
      intro t₀ t htk hmod hb hqpre
      have ht₀ : t₀ < args.q := by omega
      have ha_eq : t.mem (args.qA + t₀) = s.mem (args.qA + t₀) :=
        hmod.2 _ (sq_range_disj hqak0 ht₀) (sq_range_disj hqak1 ht₀)
      have hb_eq : t.mem (args.qB + t₀) = s.mem (args.qB + t₀) :=
        hmod.2 _ (sq_range_disj hqbk0 ht₀) (sq_range_disj hqbk1 ht₀)
      have ha_lt : s.mem (args.qA + t₀) < args.n := (hq_lt t₀ ht₀).1
      have hb_lt : s.mem (args.qB + t₀) < args.n := (hq_lt t₀ ht₀).2
      have hv0a : t.mem (args.src0 + s.mem (args.qA + t₀)) =
          s.mem (args.src0 + s.mem (args.qA + t₀)) :=
        hmod.2 _ (sq_range_disj hs0k0 ha_lt) (sq_range_disj hs0k1 ha_lt)
      have hv1b : t.mem (args.src1 + s.mem (args.qB + t₀)) =
          s.mem (args.src1 + s.mem (args.qB + t₀)) :=
        hmod.2 _ (sq_range_disj hs1k0 hb_lt) (sq_range_disj hs1k1 hb_lt)
      have hv0b : t.mem (args.src0 + s.mem (args.qB + t₀)) =
          s.mem (args.src0 + s.mem (args.qB + t₀)) :=
        hmod.2 _ (sq_range_disj hs0k0 hb_lt) (sq_range_disj hs0k1 hb_lt)
      have hv1a : t.mem (args.src1 + s.mem (args.qA + t₀)) =
          s.mem (args.src1 + s.mem (args.qA + t₀)) :=
        hmod.2 _ (sq_range_disj hs1k0 ha_lt) (sq_range_disj hs1k1 ha_lt)
      let a := s.mem (args.qA + t₀)
      let b := s.mem (args.qB + t₀)
      let t₁ : Memory.State :=
        ⟨Function.update (Function.update (Function.update (Function.update t.mem
          (args.key0 + args.n + 2 * t₀) (s.mem (args.src0 + a)))
          (args.key1 + args.n + 2 * t₀) (s.mem (args.src1 + b)))
          (args.key0 + args.n + 2 * t₀ + 1) (s.mem (args.src0 + b)))
          (args.key1 + args.n + 2 * t₀ + 1) (s.mem (args.src1 + a)), t.frontier⟩
      have hstep_val : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (buildDualStep (args, t₀))) := by
        unfold buildDualStep; dsimp only
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [ha_eq]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hb_eq]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hv0a]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hv1b]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hv0b]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hv1a]
        refine validHistory_write_bind (by rw [hmod.1]; omega) (hwf.2 _) ?_
        refine validHistory_write_bind (by rw [hmod.1]; omega) (hwf.2 _) ?_
        refine validHistory_write_bind (by rw [hmod.1]; omega) (hwf.2 _) ?_
        exact validHistory_write_bind (by rw [hmod.1]; omega) (hwf.2 _) (validHistory_pure w _ _)
      have hstep_st : (Memory.spec 0).clientState t (buildDualStep (args, t₀)) = t₁ := by
        unfold buildDualStep; dsimp only
        rw [clientState_bind_read, ha_eq, clientState_bind_read, hb_eq,
          clientState_bind_read, hv0a, clientState_bind_read, hv1b,
          clientState_bind_read, hv0b, clientState_bind_read, hv1a,
          clientState_bind_write, clientState_bind_write, clientState_bind_write,
          clientState_bind_write, StateTransitionSpec.clientState_pure]
      have hstep_res : (Memory.spec 0).clientResult t (buildDualStep (args, t₀)) = t₀ + 1 := by
        unfold buildDualStep; dsimp only
        rw [clientResult_bind_read, ha_eq, clientResult_bind_read, hb_eq,
          clientResult_bind_read, hv0a, clientResult_bind_read, hv1b,
          clientResult_bind_read, hv0b, clientResult_bind_read, hv1a,
          clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
          clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      have hmod_next : ModifiesTwoRanges args.key0 m args.key1 m s t₁ :=
        hmod.trans ⟨rfl, fun x hx1 hx2 ↦ by
          simp only [t₁, Function.update_of_ne (by omega : x ≠ args.key1 + args.n + 2 * t₀ + 1),
            Function.update_of_ne (by omega : x ≠ args.key0 + args.n + 2 * t₀ + 1),
            Function.update_of_ne (by omega : x ≠ args.key1 + args.n + 2 * t₀),
            Function.update_of_ne (by omega : x ≠ args.key0 + args.n + 2 * t₀)]⟩
      have hb1 : ∀ p < args.n,
          t₁.mem (args.key0 + p) = s.mem (args.src0 + p) ∧
          t₁.mem (args.key1 + p) = s.mem (args.src1 + p) := by
        intro p hp
        obtain ⟨h1, h2⟩ := hb p hp
        refine ⟨?_, ?_⟩
        · simp [t₁, Function.update_of_ne (by omega :
              args.key0 + p ≠ args.key1 + args.n + 2 * t₀ + 1),
            Function.update_of_ne (by omega : args.key0 + p ≠ args.key0 + args.n + 2 * t₀ + 1),
            Function.update_of_ne (by omega : args.key0 + p ≠ args.key1 + args.n + 2 * t₀),
            Function.update_of_ne (by omega : args.key0 + p ≠ args.key0 + args.n + 2 * t₀), h1]
        · simp [t₁, Function.update_of_ne (by omega :
              args.key1 + p ≠ args.key1 + args.n + 2 * t₀ + 1),
            Function.update_of_ne (by omega : args.key1 + p ≠ args.key0 + args.n + 2 * t₀ + 1),
            Function.update_of_ne (by omega : args.key1 + p ≠ args.key1 + args.n + 2 * t₀),
            Function.update_of_ne (by omega : args.key1 + p ≠ args.key0 + args.n + 2 * t₀), h2]
      have hq1 : ∀ j < t₀ + 1,
          let aj := s.mem (args.qA + j)
          let bj := s.mem (args.qB + j)
          t₁.mem (args.key0 + (args.n + 2 * j)) = s.mem (args.src0 + aj) ∧
          t₁.mem (args.key1 + (args.n + 2 * j)) = s.mem (args.src1 + bj) ∧
          t₁.mem (args.key0 + (args.n + 2 * j + 1)) = s.mem (args.src0 + bj) ∧
          t₁.mem (args.key1 + (args.n + 2 * j + 1)) = s.mem (args.src1 + aj) := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
        · obtain ⟨h1, h2, h3, h4⟩ := hqpre j hjlt
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [t₁, Function.update_of_ne (by omega :
                args.key0 + (args.n + 2 * j) ≠ args.key1 + args.n + 2 * t₀ + 1),
              Function.update_of_ne (by omega :
                args.key0 + (args.n + 2 * j) ≠ args.key0 + args.n + 2 * t₀ + 1),
              Function.update_of_ne (by omega :
                args.key0 + (args.n + 2 * j) ≠ args.key1 + args.n + 2 * t₀),
              Function.update_of_ne (by omega :
                args.key0 + (args.n + 2 * j) ≠ args.key0 + args.n + 2 * t₀), h1]
          · simp [t₁, Function.update_of_ne (by omega :
                args.key1 + (args.n + 2 * j) ≠ args.key1 + args.n + 2 * t₀ + 1),
              Function.update_of_ne (by omega :
                args.key1 + (args.n + 2 * j) ≠ args.key0 + args.n + 2 * t₀ + 1),
              Function.update_of_ne (by omega :
                args.key1 + (args.n + 2 * j) ≠ args.key1 + args.n + 2 * t₀),
              Function.update_of_ne (by omega :
                args.key1 + (args.n + 2 * j) ≠ args.key0 + args.n + 2 * t₀), h2]
          · simp [t₁, Function.update_of_ne (by omega :
                args.key0 + (args.n + 2 * j + 1) ≠ args.key1 + args.n + 2 * t₀ + 1),
              Function.update_of_ne (by omega :
                args.key0 + (args.n + 2 * j + 1) ≠ args.key0 + args.n + 2 * t₀ + 1),
              Function.update_of_ne (by omega :
                args.key0 + (args.n + 2 * j + 1) ≠ args.key1 + args.n + 2 * t₀),
              Function.update_of_ne (by omega :
                args.key0 + (args.n + 2 * j + 1) ≠ args.key0 + args.n + 2 * t₀), h3]
          · simp [t₁, Function.update_of_ne (by omega :
                args.key1 + (args.n + 2 * j + 1) ≠ args.key1 + args.n + 2 * t₀ + 1),
              Function.update_of_ne (by omega :
                args.key1 + (args.n + 2 * j + 1) ≠ args.key0 + args.n + 2 * t₀ + 1),
              Function.update_of_ne (by omega :
                args.key1 + (args.n + 2 * j + 1) ≠ args.key1 + args.n + 2 * t₀),
              Function.update_of_ne (by omega :
                args.key1 + (args.n + 2 * j + 1) ≠ args.key0 + args.n + 2 * t₀), h4]
        · rw [hjeq]
          have ha0 : args.key0 + (args.n + 2 * t₀) = args.key0 + args.n + 2 * t₀ := by omega
          have ha1 : args.key1 + (args.n + 2 * t₀) = args.key1 + args.n + 2 * t₀ := by omega
          have ha2 : args.key0 + (args.n + 2 * t₀ + 1) = args.key0 + args.n + 2 * t₀ + 1 := by omega
          have ha3 : args.key1 + (args.n + 2 * t₀ + 1) = args.key1 + args.n + 2 * t₀ + 1 := by omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [ha0]
            simp [t₁, a, Function.update_of_ne (by omega :
                args.key0 + args.n + 2 * t₀ ≠ args.key1 + args.n + 2 * t₀ + 1),
              Function.update_of_ne (by omega :
                args.key0 + args.n + 2 * t₀ ≠ args.key1 + args.n + 2 * t₀)]
          · rw [ha1]
            simp [t₁, b, Function.update_of_ne (by omega :
                args.key1 + args.n + 2 * t₀ ≠ args.key0 + args.n + 2 * t₀ + 1)]
          · rw [ha2]
            simp [t₁, b, Function.update_of_ne (by omega :
                args.key0 + args.n + 2 * t₀ + 1 ≠ args.key1 + args.n + 2 * t₀ + 1)]
          · rw [ha3]; simp [t₁, a]
      obtain ⟨hv_r, hmod_r, hb_r, hq_r, hc_r⟩ := ih (t₀ + 1) t₁ (by omega) hmod_next hb1 hq1
      refine ⟨(validHistory_bind w _ _ t).mpr
          ⟨hstep_val, by
            rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv_r⟩,
        by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hmod_r,
        by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hb_r,
        by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hq_r, ?_⟩
      rw [show iterate buildDualStep args (k + 1) t₀ =
          (buildDualStep (args, t₀)).bind (iterate buildDualStep args k) from rfl,
        memoryCost_bind, hstep_res, hstep_st]
      have hcw : memoryCost (buildDualStep (args, t₀)) t = 10 := by
        unfold buildDualStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, ha_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hb_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hv0a,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hv1b,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hv0b,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hv1a,
          memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
          memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write, memoryCost_pure]
      omega
  obtain ⟨hv3, hmod3, hb3, hq3, hc3⟩ :=
    hloop args.q 0 s₂ (by omega) hmod12 hbase_s2 (fun _ h ↦ by omega)
  have hst : (Memory.spec 0).clientState s (buildDualQueriesProg args) =
      (Memory.spec 0).clientState s₂ (iterate buildDualStep args args.q 0) := by
    unfold buildDualQueriesProg
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  refine ⟨?_, by rw [hst]; exact hmod3, by rw [hst]; exact hb3, by rw [hst]; exact hq3, ?_⟩
  · unfold buildDualQueriesProg
    refine validHistory_bind_step hv1 ?_
    rw [clientState_width]
    refine validHistory_bind_step hv2 ?_
    rw [clientState_width]
    exact validHistory_bind_step hv3 (validHistory_pure w _ _)
  · unfold buildDualQueriesProg
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
    change memoryCost (copyRangeProg ⟨args.src0, args.key0, args.n⟩) s +
      (memoryCost (copyRangeProg ⟨args.src1, args.key1, args.n⟩) s₁ +
        memoryCost (iterate buildDualStep args args.q 0) s₂) ≤ 4 * args.n + 10 * args.q
    omega

theorem buildDualQueriesProg_realizesBounded :
    RealizesBounded .exact buildDualQueriesProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 2 ∧
        Fits w (args.src0 + args.n) ∧
        Fits w (args.src1 + args.n) ∧
        Fits w (args.qA + args.q) ∧
        Fits w (args.qB + args.q) ∧
        Fits w (args.key0 + (args.n + 2 * args.q)) ∧
        Fits w (args.key1 + (args.n + 2 * args.q)) ∧
        BuildDualValid args s)
      (fun _ _ ↦ 0) := by
  have hcp := copyRangeProg_realizesBounded
  unfold buildDualQueriesProg
  realize
  · exact h.2.1
  · exact h.2.2.2.2.2.1.of_le (by omega)
  · exact h.1.of_le (by omega)
  · exact h.2.2.1
  · exact h.2.2.2.2.2.2.1.of_le (by omega)
  · obtain ⟨h2, hs0F, hs1F, hqaF, hqbF, hk0F, hk1F, hbv⟩ := h
    obtain ⟨hs0_fr, hs1_fr, _, _, hk0_fr, hk1_fr,
      hs0k0, hs0k1, hs1k0, hs1k1, hqak0, hqak1, hqbk0, hqbk1, hk0k1, hq_lt⟩ := hbv
    obtain ⟨hv1, hmod1, _, _⟩ := copyRangeProg_spec (w := w) ⟨d.src0, d.key0, d.n⟩
      hs0_fr (by dsimp only; omega) (by dsimp only; omega) hmem
    dsimp only at hmod1
    have hwf1 : Memory.WellFormed w _ := wellFormed_clientState _ hmem hv1
    obtain ⟨_, hmod2, _, _⟩ := copyRangeProg_spec (w := w) ⟨d.src1, d.key1, d.n⟩
      (by rw [hmod1.1]; exact hs1_fr) (by dsimp only; rw [hmod1.1]; omega)
      (by dsimp only; omega) hwf1
    dsimp only at hmod2
    have hmod1w : ModifiesRange d.key0 (d.n + 2 * d.q) s _ :=
      ⟨hmod1.1, fun a ha ↦ hmod1.2 a (by omega)⟩
    have hmod2w : ModifiesRange d.key1 (d.n + 2 * d.q) _ _ :=
      ⟨hmod2.1, fun a ha ↦ hmod2.2 a (by omega)⟩
    have hmod12 : ModifiesTwoRanges d.key0 (d.n + 2 * d.q) d.key1 (d.n + 2 * d.q) s _ :=
      hmod1w.toTwoLeft.trans hmod2w.toTwoRight
    refine iterationSafe_of_stepInv _ _ w _
      (fun k i t ↦ i + k = d.q ∧
        ModifiesTwoRanges d.key0 (d.n + 2 * d.q) d.key1 (d.n + 2 * d.q) s t)
      (fun k i t ⟨hik, hmod⟩ ↦ ?_)
      ⟨by omega, hmod12⟩
    have hi : i < d.q := by omega
    have ha_eq : t.mem (d.qA + i) = s.mem (d.qA + i) :=
      hmod.2 _ (sq_range_disj hqak0 hi) (sq_range_disj hqak1 hi)
    have hb_eq : t.mem (d.qB + i) = s.mem (d.qB + i) :=
      hmod.2 _ (sq_range_disj hqbk0 hi) (sq_range_disj hqbk1 hi)
    have ha_lt : t.mem (d.qA + i) < d.n := by rw [ha_eq]; exact (hq_lt i hi).1
    have hb_lt : t.mem (d.qB + i) < d.n := by rw [hb_eq]; exact (hq_lt i hi).2
    dsimp only [buildDualStep]
    refine ⟨?_, ?_, ?_⟩
    · repeat (first | constructor | exact hqaF.of_le (by omega) | exact hqbF.of_le (by omega) |
        exact hs0F.of_le (by omega) | exact hs1F.of_le (by omega) |
        exact hk0F.of_le (by omega) | exact hk1F.of_le (by omega))
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      omega
    · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_write, clientState_bind_write, clientState_bind_write,
        clientState_bind_write, StateTransitionSpec.clientState_pure]
      exact hmod.trans ⟨rfl, fun x hx1 hx2 ↦ by
        simp only [Function.update_of_ne (by omega : x ≠ d.key1 + d.n + 2 * i + 1),
          Function.update_of_ne (by omega : x ≠ d.key0 + d.n + 2 * i + 1),
          Function.update_of_ne (by omega : x ≠ d.key1 + d.n + 2 * i),
          Function.update_of_ne (by omega : x ≠ d.key0 + d.n + 2 * i)]⟩


end Papers.arxiv_2112_14980

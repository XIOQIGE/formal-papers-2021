module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.GeneralPatternLookups2
public import Papers.arxiv_2112_14980.WordRAM.Streaming

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Dimension (`d ≥ 2`) Heavy-Flat Table Precomputation

This module implements and certifies `precomputeHeavyProg` for the `d ≥ 2` nested-flat enumerator
(Theorem 3.2, `main.tex:294–296`): populates `patIsHeavy b d e n k0` for `k0 = 0 .. d - 1`
(`k = k0 + 1`) using `markFlatRunsProg` with `p = d - k0` keys and threshold `(root + 1) ^ k0`.

## Main definitions

* `PrecompHeavyArgs`, `precomputeHeavyAux`, `precomputeHeavyProg`, `PrecompHeavyPre`,
  `PrecompHeavyTopPre`.

## Main results

* `precomputeHeavyProg_spec`, `precomputeHeavyProg_realizesBounded`.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Heavy-Flat Table Precomputation (`precomputeHeavyProg`) -/

/-- Arguments for `precomputeHeavyAux`. -/
structure PrecompHeavyArgs where
  /-- Workspace base address. -/ b : ℕ
  /-- Input point count `n`. -/ n : ℕ
  /-- Integer `d`-th root `⌊n^(1/d)⌋`. -/ root : ℕ
  /-- Current flat-size threshold `(root + 1)^k0`. -/ thresh : ℕ

/-- Word-encoding equivalence for `PrecompHeavyArgs`. -/
@[expose] def PrecompHeavyArgs.equiv : PrecompHeavyArgs ≃ ((ℕ × ℕ) × ℕ) × ℕ where
  toFun a := (((a.b, a.n), a.root), a.thresh)
  invFun := fun (((b, n), r), th) ↦ ⟨b, n, r, th⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding PrecompHeavyArgs := .ofEquiv PrecompHeavyArgs.equiv

/-- Precompute `patIsHeavy b d e n k0` for the remaining `rem` levels `k0 = d - rem .. d - 1`. -/
def precomputeHeavyAux (d e : ℕ) : ℕ → PrecompHeavyArgs → Memory.Prog Unit
  | 0, _ => pure ()
  | rem + 1, args => do
      let k0 := d - (rem + 1)
      markFlatRunsProg ⟨patOrd args.b args.n, patKeyPtrs args.b d e args.n,
        patIsHeavy args.b d e args.n k0, patDummyRep args.b d e args.n,
        patFlatEnd args.b d e args.n, d - k0, args.n, args.thresh⟩
      if rem = 0 then
        pure ()
      else
        precomputeHeavyAux d e rem ⟨args.b, args.n, args.root, args.thresh * (args.root + 1)⟩

/-- Precompute all `d` heavy-flat membership tables `patIsHeavy b d e n 0 .. d - 1`. -/
@[expose] def precomputeHeavyProg (d e : ℕ) (args : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  precomputeHeavyAux d e d ⟨args.1.1, args.1.2, args.2, 1⟩

private theorem mk_markFlatValid_precomp {b d e n k0 thresh : ℕ} {s : Memory.State}
    (hk0 : k0 < d) (hfr : b + patAllocSz d e n ≤ s.frontier)
    (hkp : ∀ c < d, s.mem (patKeyPtrs b d e n + c) = patLbl b n (2 * d - 1 - c))
    (hord_lt : ∀ i < n, s.mem (patOrd b n + i) < n)
    (hord_inj : ∀ i < n, ∀ j < n, s.mem (patOrd b n + i) = s.mem (patOrd b n + j) → i = j) :
    MarkFlatValid ⟨patOrd b n, patKeyPtrs b d e n, patIsHeavy b d e n k0, patDummyRep b d e n,
      patFlatEnd b d e n, d - k0, n, thresh⟩ s := by
  have hih_end : patIsHeavy b d e n k0 + n ≤ patFlatEnd b d e n := by
    have hmul : (k0 + 1) * n ≤ d * n := Nat.mul_le_mul_right n hk0
    rw [Nat.add_mul, one_mul] at hmul
    simp only [patFlatEnd_addr, patIsHeavy_addr]; omega
  have hih_ge : patIsHeavyBase b d e n ≤ patIsHeavy b d e n k0 := by
    simp only [patIsHeavy_addr, patIsHeavyBase_addr]; omega
  have hord_end : patOrd b n + n ≤ patIsHeavyBase b d e n := by
    simp only [patOrd_addr]; omega
  have hfe_al : patFlatEnd b d e n ≤ b + patAllocSz d e n := by
    simp only [patFlatEnd_addr, patAllocSz_size]; omega
  have hfe_kp : patFlatEnd b d e n ≤ patKeyPtrs b d e n := by
    simp only [patKeyPtrs_addr, patFlatEnd_addr]; omega
  have hfe_dr : patFlatEnd b d e n ≤ patDummyRep b d e n := by
    simp only [patDummyRep_addr, patFlatEnd_addr]; omega
  have hib_fe : patIsHeavyBase b d e n ≤ patFlatEnd b d e n := by
    simp only [patFlatEnd_addr, patIsHeavyBase_addr]; omega
  have hib_al : patIsHeavyBase b d e n ≤ b + patAllocSz d e n := by
    simp only [patIsHeavyBase_addr, patAllocSz_size]; omega
  refine ⟨by dsimp only; simp only [patOrd_addr, patAllocSz_size] at *; omega,
    by dsimp only; simp only [patKeyPtrs_addr, patAllocSz_size] at *; omega,
    by dsimp only; omega,
    by dsimp only; simp only [patDummyRep_addr, patAllocSz_size] at *; omega,
    by dsimp only; simp only [patFlatEnd_addr, patAllocSz_size] at *; omega,
    Or.inl (by dsimp only; omega),
    Or.inl (by dsimp only; simp only [patOrd_addr]; omega),
    Or.inl (by dsimp only; simp only [patOrd_addr]; omega),
    Or.inr (by dsimp only; omega),
    Or.inr (by dsimp only; simp only [patKeyPtrs_addr, patDummyRep_addr]; omega),
    Or.inr (by dsimp only; simp only [patKeyPtrs_addr, patFlatEnd_addr]; omega),
    Or.inl (by dsimp only; omega),
    Or.inl (by dsimp only; exact hih_end),
    Or.inr (by dsimp only; simp only [patDummyRep_addr, patFlatEnd_addr]; omega),
    fun c hc ↦ by
      dsimp only at hc ⊢
      rw [hkp c (by omega)]
      have hl_lt : 2 * d - 1 - c < patNumFuncs d e := by
        have := two_mul_le_patNumFuncs d e; omega
      have hl_end := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl_lt
      exact ⟨by omega, Or.inl (by omega)⟩,
    hord_lt, hord_inj⟩

/-- State preservation for `precomputeHeavyAux`: only touches `patIsHeavy k0` (`k0 ≥ startK`),
`patFlatEnd`, and `patDummyRep`. -/
@[expose] def PrecompPreserve (b d e n startK : ℕ) (s s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧
  (∀ a < patIsHeavy b d e n startK, s'.mem a = s.mem a) ∧
  (∀ a, patKeyPtrs b d e n ≤ a → s'.mem a = s.mem a)

theorem PrecompPreserve.refl (b d e n startK : ℕ) (s : Memory.State) :
    PrecompPreserve b d e n startK s s :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem PrecompPreserve.trans {b d e n k₁ k₂ : ℕ} {s₁ s₂ s₃ : Memory.State}
    (h1 : PrecompPreserve b d e n k₁ s₁ s₂) (h2 : PrecompPreserve b d e n k₂ s₂ s₃)
    (hk : k₁ ≤ k₂) : PrecompPreserve b d e n k₁ s₁ s₃ :=
  ⟨h2.1.trans h1.1,
    fun a ha ↦ by
      have hle : patIsHeavy b d e n k₁ ≤ patIsHeavy b d e n k₂ := by
        simp only [patIsHeavy_addr]; have := Nat.mul_le_mul_right n hk; omega
      exact (h2.2.1 a (by omega)).trans (h1.2.1 a ha),
    fun a ha ↦ (h2.2.2 a ha).trans (h1.2.2 a ha)⟩

private theorem markFlat_precomp_preserve {b d e n k0 : ℕ} {s s' : Memory.State}
    (hk0 : k0 < d)
    (hfr : s'.frontier = s.frontier)
    (hmem : ∀ a,
      (a < patIsHeavy b d e n k0 ∨ patIsHeavy b d e n k0 + n ≤ a) →
      (a < patDummyRep b d e n ∨ patDummyRep b d e n + n ≤ a) →
      (a < patFlatEnd b d e n ∨ patFlatEnd b d e n + n ≤ a) →
      s'.mem a = s.mem a) :
    PrecompPreserve b d e n k0 s s' := by
  have hih_end : patIsHeavy b d e n k0 + n ≤ patFlatEnd b d e n := by
    have hmul : (k0 + 1) * n ≤ d * n := Nat.mul_le_mul_right n hk0
    rw [Nat.add_mul, one_mul] at hmul; simp only [patFlatEnd_addr, patIsHeavy_addr]; omega
  refine ⟨hfr, fun a ha ↦ hmem a (Or.inl ha)
      (Or.inl (by have : patFlatEnd b d e n ≤ patDummyRep b d e n := by
                    simp only [patDummyRep_addr, patFlatEnd_addr]; omega
                  omega))
      (Or.inl (by omega)),
    fun a ha ↦ hmem a
      (Or.inr (by have : patFlatEnd b d e n ≤ patKeyPtrs b d e n := by
                    simp only [patKeyPtrs_addr, patFlatEnd_addr]; omega
                  omega))
      (Or.inr (by simp only [patKeyPtrs_addr, patDummyRep_addr] at ha ⊢; omega))
      (Or.inr (by simp only [patKeyPtrs_addr, patFlatEnd_addr] at ha ⊢; omega))⟩

private theorem flatEndFn_congr' {f g : ℕ → Bool} {n : ℕ}
    (h : ∀ u, u + 1 < n → f u = g u) :
    ∀ fuel i, i < n → flatEndFn f n fuel i = flatEndFn g n fuel i
  | 0, _, _ => rfl
  | fuel + 1, i, hi => by
    unfold flatEndFn
    by_cases hi1 : i + 1 < n
    · rw [h i hi1]; split_ifs
      · exact flatEndFn_congr' h fuel (i + 1) hi1
      · rfl
    · simp only [hi1, false_and, ↓reduceIte]

private theorem flatStartFn_congr' {f g : ℕ → Bool} {n : ℕ}
    (h : ∀ u, u + 1 < n → f u = g u) :
    ∀ i, i < n → flatStartFn f i = flatStartFn g i
  | 0, _ => rfl
  | i + 1, hi => by
    unfold flatStartFn
    rw [h i hi, flatStartFn_congr' h i (by omega)]

theorem precomputeHeavyAux_spec {w d e : ℕ} :
    ∀ rem, rem ≤ d → ∀ (args : PrecompHeavyArgs) {s : Memory.State},
      args.thresh = (args.root + 1) ^ (d - rem) →
      args.b + patAllocSz d e args.n ≤ s.frontier →
      Fits w (args.b + patAllocSz d e args.n) →
      (∀ c < d, s.mem (patKeyPtrs args.b d e args.n + c) = patLbl args.b args.n (2 * d - 1 - c)) →
      (∀ i < args.n, s.mem (patOrd args.b args.n + i) < args.n) →
      (∀ i < args.n, ∀ j < args.n,
        s.mem (patOrd args.b args.n + i) = s.mem (patOrd args.b args.n + j) → i = j) →
      let s' := (Memory.spec 0).clientState s (precomputeHeavyAux d e rem args)
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (precomputeHeavyAux d e rem args)) ∧
      PrecompPreserve args.b d e args.n (d - rem) s s' ∧
      (∀ k0, d - rem ≤ k0 → k0 < d → ∀ i < args.n,
        let eqA := flatEqAdj s (patOrd args.b args.n) (patKeyPtrs args.b d e args.n) (d - k0)
        s'.mem (patIsHeavy args.b d e args.n k0 + s.mem (patOrd args.b args.n + i)) =
          if (args.root + 1) ^ k0 ≤
              flatEndFn eqA args.n (args.n - i) i - flatStartFn eqA i then 1 else 0) ∧
      memoryCost (precomputeHeavyAux d e rem args) s ≤ rem * ((3 * d + 6) * args.n + 2) := by
  intro rem; induction rem with
  | zero =>
    intro _ args s _ _ _ _ _ _
    exact ⟨validHistory_pure w s _, PrecompPreserve.refl _ _ _ _ _ _,
      fun _ h1 h2 ↦ by omega, by simp [precomputeHeavyAux]⟩
  | succ rem ih =>
    intro hrem args s hth hfr hfit hkp hord_lt hord_inj
    let k0 := d - (rem + 1)
    have hk0 : k0 < d := by dsimp only [k0]; omega
    have hmv := mk_markFlatValid_precomp (e := e) (thresh := args.thresh) hk0 hfr hkp hord_lt
      hord_inj
    have hn_fit : Fits w args.n := hfit.of_le (by simp only [patAllocSz_size]; omega)
    have h1_fit : Fits w 1 := hfit.of_le (by simp only [patAllocSz_size]; omega)
    obtain ⟨hv1, hmod1, hres1, hc1⟩ := markFlatRunsProg_spec (w := w) (s := s)
      ⟨patOrd args.b args.n, patKeyPtrs args.b d e args.n, patIsHeavy args.b d e args.n k0,
        patDummyRep args.b d e args.n, patFlatEnd args.b d e args.n, d - k0, args.n, args.thresh⟩
      hmv hn_fit h1_fit
    dsimp only at hmod1 hres1 hc1
    let s₁ := (Memory.spec 0).clientState s
      (markFlatRunsProg ⟨patOrd args.b args.n, patKeyPtrs args.b d e args.n,
        patIsHeavy args.b d e args.n k0, patDummyRep args.b d e args.n,
        patFlatEnd args.b d e args.n, d - k0, args.n, args.thresh⟩)
    have hp1 : PrecompPreserve args.b d e args.n k0 s s₁ :=
      markFlat_precomp_preserve hk0 hmod1.1 hmod1.2
    have hord_lt_ih : patOrd args.b args.n + args.n ≤ patIsHeavy args.b d e args.n k0 := by
      simp only [patOrd_addr]; omega
    have hlbl_lt_ih : ∀ l < patNumFuncs d e,
        patLbl args.b args.n l + args.n ≤ patIsHeavy args.b d e args.n k0 := fun l hl ↦ by
      have := patLbl_end_le_isHeavyBase (b := args.b) (d := d) (e := e) (n := args.n) hl
      simp only [patIsHeavy_addr, patIsHeavyBase_addr] at *; omega
    by_cases hrem0 : rem = 0
    · subst hrem0
      unfold precomputeHeavyAux; simp only [↓reduceIte]
      refine ⟨validHistory_bind_step hv1 (validHistory_pure w _ _),
        by rw [StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_pure]; exact hp1,
        ?_, ?_⟩
      · intro k' hk1 hk2 i hi
        have hk_eq : k' = k0 := by dsimp only [k0] at hk1 ⊢; omega
        subst hk_eq
        rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        have h2 := (hres1 i hi).2.1
        conv_rhs at h2 => rw [hth]
        exact h2
      · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
        dsimp only [k0] at hc1
        have hle : args.n * (3 * (d - (d - (0 + 1))) + 6) + 2 ≤ (3 * d + 6) * args.n + 2 := by
          have : d - (d - (0 + 1)) ≤ d := Nat.sub_le _ _; nlinarith
        omega
    · have hk1_eq : d - rem = k0 + 1 := by dsimp only [k0]; omega
      have hth_nxt : args.thresh * (args.root + 1) = (args.root + 1) ^ (d - rem) := by
        rw [hk1_eq, pow_succ, hth]
      have hs1_kp : ∀ c < d, s₁.mem (patKeyPtrs args.b d e args.n + c) =
          patLbl args.b args.n (2 * d - 1 - c) := fun c hc ↦ by
        rw [hp1.2.2 _ (by omega)]; exact hkp c hc
      have hs1_ord : ∀ i < args.n, s₁.mem (patOrd args.b args.n + i) =
          s.mem (patOrd args.b args.n + i) := fun i hi ↦ hp1.2.1 _ (by omega)
      obtain ⟨hv2, hp2, hres2, hc2⟩ := ih (by omega)
        ⟨args.b, args.n, args.root, args.thresh * (args.root + 1)⟩ (s := s₁)
        hth_nxt (by rw [hp1.1]; exact hfr) hfit hs1_kp
        (fun i hi ↦ by rw [hs1_ord i hi]; exact hord_lt i hi)
        (fun i hi j hj h ↦ by rw [hs1_ord i hi, hs1_ord j hj] at h; exact hord_inj i hi j hj h)
      unfold precomputeHeavyAux; simp only [hrem0, ↓reduceIte]
      refine ⟨validHistory_bind_step hv1 (by rw [clientState_width]; exact hv2),
        by rw [StateTransitionSpec.clientState_bind]
           exact hp1.trans hp2 (by dsimp only [k0]; omega), ?_, ?_⟩
      · intro k' hk1 hk2 i hi
        rw [StateTransitionSpec.clientState_bind]
        rcases eq_or_lt_of_le hk1 with rfl | hgt
        · have hpres : ((Memory.spec 0).clientState s₁ (precomputeHeavyAux d e rem
              ⟨args.b, args.n, args.root, args.thresh * (args.root + 1)⟩)).mem
              (patIsHeavy args.b d e args.n k0 + s.mem (patOrd args.b args.n + i)) =
              s₁.mem (patIsHeavy args.b d e args.n k0 + s.mem (patOrd args.b args.n + i)) := by
            apply hp2.2.1
            have hmul : (k0 + 1) * args.n ≤ (d - rem) * args.n :=
              Nat.mul_le_mul_right args.n (by omega)
            rw [Nat.add_mul, one_mul] at hmul
            have := hord_lt i hi; simp only [patIsHeavy_addr]; omega
          rw [hpres]; have h2 := (hres1 i hi).2.1; conv_rhs at h2 => rw [hth]
          exact h2
        · have h2 := hres2 k' (by omega) hk2 i hi
          rw [hs1_ord i hi] at h2
          have heq_adj : ∀ u, u + 1 < args.n →
              flatEqAdj s₁ (patOrd args.b args.n) (patKeyPtrs args.b d e args.n) (d - k') u =
              flatEqAdj s (patOrd args.b args.n) (patKeyPtrs args.b d e args.n) (d - k') u := by
            intro u hu; apply Bool.eq_iff_iff.mpr; rw [flatEqAdj_eq_all, flatEqAdj_eq_all]
            simp only [List.all_eq_true, List.mem_range]
            refine forall_congr' fun c ↦ imp_congr_right fun hc ↦ ?_
            rw [hs1_kp c (by omega), hkp c (by omega), hs1_ord u (by omega), hs1_ord (u + 1) hu]
            have hl_lt : 2 * d - 1 - c < patNumFuncs d e := by
              have := two_mul_le_patNumFuncs d e; omega
            have h1 := hlbl_lt_ih _ hl_lt
            rw [hp1.2.1 _ (by have := hord_lt u (by omega); omega),
              hp1.2.1 _ (by have := hord_lt (u + 1) hu; omega)]
          dsimp only at h2
          rw [flatEndFn_congr' heq_adj (args.n - i) i hi, flatStartFn_congr' heq_adj i hi] at h2
          exact h2
      · rw [memoryCost_bind']
        change memoryCost (markFlatRunsProg _) s +
          memoryCost (precomputeHeavyAux d e rem _) s₁ ≤ _
        dsimp only [k0] at hc1 hc2
        have hle1 : args.n * (3 * (d - (d - (rem + 1))) + 6) + 2 ≤ (3 * d + 6) * args.n + 2 := by
          have : d - (d - (rem + 1)) ≤ d := Nat.sub_le _ _; nlinarith
        have hmul : (rem + 1) * ((3 * d + 6) * args.n + 2) =
            rem * ((3 * d + 6) * args.n + 2) + ((3 * d + 6) * args.n + 2) := by ring
        omega

/-- Named precondition for `precomputeHeavyAux_realizesBounded`. -/
@[expose] def PrecompHeavyPre (d e rem w : ℕ) (args : PrecompHeavyArgs) (s : Memory.State) : Prop :=
  rem ≤ d ∧
  args.thresh = (args.root + 1) ^ (d - rem) ∧
  Fits w ((args.root + 1) ^ (d - 1)) ∧
  Fits w (args.root + 1) ∧
  args.b + patAllocSz d e args.n ≤ s.frontier ∧
  Fits w (args.b + patAllocSz d e args.n) ∧
  (∀ c < d, s.mem (patKeyPtrs args.b d e args.n + c) = patLbl args.b args.n (2 * d - 1 - c)) ∧
  (∀ i < args.n, s.mem (patOrd args.b args.n + i) < args.n) ∧
  (∀ i < args.n, ∀ j < args.n,
    s.mem (patOrd args.b args.n + i) = s.mem (patOrd args.b args.n + j) → i = j)

private theorem precomputeHeavyAux_realizesBounded (dim e : ℕ) :
    ∀ rem, rem ≤ dim →
      RealizesBounded .exact (precomputeHeavyAux dim e rem)
        WordEncoding.encode WordEncoding.encode (PrecompHeavyPre dim e rem) (fun _ _ ↦ 0) := by
  intro rem; induction rem with
  | zero =>
    intro _
    rw [show precomputeHeavyAux dim e 0 = fun _ ↦ pure () from funext fun _ ↦ rfl]
    realize
  | succ rem ih =>
    intro hrem
    have hmf := markFlatRunsProg_realizesBounded
    by_cases hrem0 : rem = 0
    · subst hrem0
      rw [show precomputeHeavyAux dim e 1 = fun args ↦ do
          markFlatRunsProg ⟨patOrd args.b args.n, patKeyPtrs args.b dim e args.n,
            patIsHeavy args.b dim e args.n (dim - 1), patDummyRep args.b dim e args.n,
            patFlatEnd args.b dim e args.n, dim - (dim - 1), args.n, args.thresh⟩
          pure () from funext fun _ ↦ by unfold precomputeHeavyAux; simp]
      realize
      all_goals
        obtain ⟨_, _, _, _, hfr, hfit, hkp, hord_lt, hord_inj⟩ := h
        have h2d := two_mul_le_patNumFuncs dim e
        have hih_end : patIsHeavy d.b dim e d.n (dim - 1) + d.n ≤ patFlatEnd d.b dim e d.n := by
          have hmul : (dim - 1 + 1) * d.n ≤ dim * d.n := Nat.mul_le_mul_right d.n (by omega)
          rw [Nat.add_mul, one_mul] at hmul; simp only [patFlatEnd_addr, patIsHeavy_addr]; omega
        first
        | exact hfit.of_le (by
            simp only [patAllocSz_size, patOrd_addr] at *
            omega)
        | exact ⟨hfit.of_le (by simp only [patAllocSz_size]; omega),
            hfit.of_le (by simp only [patOrd_addr, patAllocSz_size]; omega),
            hfit.of_le (by simp only [patKeyPtrs_addr, patAllocSz_size]; omega),
            hfit.of_le (by simp only [patFlatEnd_addr, patAllocSz_size] at *; omega),
            hfit.of_le (by simp only [patDummyRep_addr, patAllocSz_size]; omega),
            hfit.of_le (by simp only [patFlatEnd_addr, patAllocSz_size]; omega),
            mk_markFlatValid_precomp (e := e) (by omega) hfr hkp hord_lt hord_inj⟩
    · have hnxt := ih (by omega)
      rw [show precomputeHeavyAux dim e (rem + 1) = fun args ↦ do
          markFlatRunsProg ⟨patOrd args.b args.n, patKeyPtrs args.b dim e args.n,
            patIsHeavy args.b dim e args.n (dim - (rem + 1)), patDummyRep args.b dim e args.n,
            patFlatEnd args.b dim e args.n, dim - (dim - (rem + 1)), args.n, args.thresh⟩
          precomputeHeavyAux dim e rem ⟨args.b, args.n, args.root, args.thresh * (args.root + 1)⟩
          from funext fun _ ↦ by
            conv_lhs => unfold precomputeHeavyAux
            simp only [hrem0, ↓reduceIte]]
      realize
      all_goals
        obtain ⟨_, hth, hpow, hr1, hfr, hfit, hkp, hord_lt, hord_inj⟩ := h
        have h2d := two_mul_le_patNumFuncs dim e
        have hih_end : patIsHeavy d.b dim e d.n (dim - (rem + 1)) + d.n ≤
            patFlatEnd d.b dim e d.n := by
          have hmul : (dim - (rem + 1) + 1) * d.n ≤ dim * d.n :=
            Nat.mul_le_mul_right d.n (by omega)
          rw [Nat.add_mul, one_mul] at hmul; simp only [patFlatEnd_addr, patIsHeavy_addr]; omega
        first
        | exact hr1
        | (rw [hth, ← pow_succ]
           exact hpow.of_le (Nat.pow_le_pow_right (by omega) (by omega)))
        | exact hfit.of_le (by
            simp only [patAllocSz_size, patOrd_addr] at *
            omega)
        | exact ⟨hfit.of_le (by simp only [patAllocSz_size]; omega),
            hfit.of_le (by simp only [patOrd_addr, patAllocSz_size]; omega),
            hfit.of_le (by simp only [patKeyPtrs_addr, patAllocSz_size]; omega),
            hfit.of_le (by simp only [patFlatEnd_addr, patAllocSz_size] at *; omega),
            hfit.of_le (by simp only [patDummyRep_addr, patAllocSz_size]; omega),
            hfit.of_le (by simp only [patFlatEnd_addr, patAllocSz_size]; omega),
            mk_markFlatValid_precomp (e := e) (k0 := dim - (rem + 1)) (by omega) hfr hkp hord_lt
              hord_inj⟩
        | (have hmv := mk_markFlatValid_precomp (e := e) (k0 := dim - (rem + 1))
             (thresh := d.thresh) (by omega) hfr hkp hord_lt hord_inj
           obtain ⟨_, hmod1, _, _⟩ := markFlatRunsProg_spec (w := w) (s := s)
             ⟨patOrd d.b d.n, patKeyPtrs d.b dim e d.n,
               patIsHeavy d.b dim e d.n (dim - (rem + 1)), patDummyRep d.b dim e d.n,
               patFlatEnd d.b dim e d.n, dim - (dim - (rem + 1)), d.n, d.thresh⟩
             hmv (hfit.of_le (by simp only [patAllocSz_size]; omega))
             (hfit.of_le (by simp only [patAllocSz_size]; omega))
           dsimp only at hmod1
           have hp1 := markFlat_precomp_preserve (k0 := dim - (rem + 1)) (by omega)
             hmod1.1 hmod1.2
           have hord_lt_ih : patOrd d.b d.n + d.n ≤
               patIsHeavy d.b dim e d.n (dim - (rem + 1)) := by
             simp only [patOrd_addr]; omega
           exact ⟨by omega, by rw [show dim - rem = dim - (rem + 1) + 1 by omega, pow_succ, hth],
             hpow, hr1, by rw [hp1.1]; exact hfr, hfit,
             fun c hc ↦ by dsimp only at hc ⊢; rw [hp1.2.2 _ (by omega)]; exact hkp c hc,
             fun i hi ↦ by dsimp only at hi ⊢; rw [hp1.2.1 _ (by omega)]; exact hord_lt i hi,
             fun i hi j hj heq ↦ by
               dsimp only at hi hj heq
               rw [hp1.2.1 _ (by omega), hp1.2.1 _ (by omega)] at heq
               exact hord_inj i hi j hj heq⟩)

/-- Named precondition for `precomputeHeavyProg_realizesBounded`. -/
@[expose] def PrecompHeavyTopPre (d e w : ℕ) (args : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  Fits w ((args.2 + 1) ^ (d - 1)) ∧
  Fits w (args.2 + 1) ∧
  args.1.1 + patAllocSz d e args.1.2 ≤ s.frontier ∧
  Fits w (args.1.1 + patAllocSz d e args.1.2) ∧
  (∀ c < d, s.mem (patKeyPtrs args.1.1 d e args.1.2 + c) =
    patLbl args.1.1 args.1.2 (2 * d - 1 - c)) ∧
  (∀ i < args.1.2, s.mem (patOrd args.1.1 args.1.2 + i) < args.1.2) ∧
  (∀ i < args.1.2, ∀ j < args.1.2,
    s.mem (patOrd args.1.1 args.1.2 + i) = s.mem (patOrd args.1.1 args.1.2 + j) → i = j)

theorem precomputeHeavyProg_realizesBounded (dim e : ℕ) :
    RealizesBounded .exact (precomputeHeavyProg dim e) WordEncoding.encode WordEncoding.encode
      (PrecompHeavyTopPre dim e) (fun _ _ ↦ 0) := by
  have haux := precomputeHeavyAux_realizesBounded dim e dim le_rfl
  unfold precomputeHeavyProg
  realize
  · exact h.2.2.2.1.of_le (by simp only [patAllocSz_size]; omega)
  · obtain ⟨hpow, hr1, hfr, hfit, hkp, hord_lt, hord_inj⟩ := h
    exact ⟨le_rfl, by simp, hpow, hr1, hfr, hfit, hkp, hord_lt, hord_inj⟩


end Papers.arxiv_2112_14980

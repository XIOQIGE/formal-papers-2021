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

public import CslibFrontier.Algorithms.Sorting.Counting
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
public import Papers.arxiv_2112_14980.Combinatorics

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Certified Word-RAM Primitives: Integer Root, Range Ops, and Stable Counting Sort

This module implements and certifies (`RealizesBounded .exact`) the reusable `O(n)`-space Word-RAM
subroutines shared by all geometric pattern-enumeration algorithms in `arXiv:2112.14980v1`:

## Main definitions

* `ModifiesRange`, `ModifiesTwoRanges`: fixed-frontier memory framing predicates (`s₁.frontier =
  s₀.frontier` and cells outside the target range(s) are unchanged).
* `intRootProg`: overflow-free binary-search integer `d`-th root in `O(d · (log₂(n + 1) + 1))`
  operations and `O(1)` space.
* `zeroRangeProg`, `copyRangeProg`, `countingSortProg`: in-place zeroing, disjoint range copying,
  and stable base-`B` counting sort in `O(m + B)` Word-RAM operations and zero dynamic allocation.

## Main results

* `intRootProg_spec`, `intRootProg_realizesBounded`: exact computation of `intRoot d n` with
  `memoryCost ≤ (Nat.log 2 (n + 1) + 1) * (d + 1)`.
* `zeroRangeProg_spec`, `zeroRangeProg_realizesBounded`, `copyRangeProg_spec`,
  `copyRangeProg_realizesBounded`: certified zero-allocation range helpers.
* `countingSortProg_spec`, `countingSortProg_realizesBounded`: permutation, sortedness, and
  stability proved via `Cslib.Algorithms.CountingSort.position`.
* `clientState_iterate_succ`, `clientState_freeM_bind`: state-unfolding helpers for `iterate` and
  `PFunctor.FreeM.bind` reused across all Word-RAM specification modules.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Fixed-Frontier Memory Framing -/

/-- `s₁` has the same allocation frontier as `s₀` and agrees with `s₀` on every address outside
`[base, base + len)`. -/
@[expose] def ModifiesRange (base len : ℕ) (s₀ s₁ : Memory.State) : Prop :=
  s₁.frontier = s₀.frontier ∧ ∀ a, a < base ∨ base + len ≤ a → s₁.mem a = s₀.mem a

/-- `s₁` has the same frontier as `s₀` and agrees with `s₀` on every address outside the union of
two ranges `[b₁, b₁ + l₁)` and `[b₂, b₂ + l₂)`. -/
@[expose] def ModifiesTwoRanges (b₁ l₁ b₂ l₂ : ℕ) (s₀ s₁ : Memory.State) : Prop :=
  s₁.frontier = s₀.frontier ∧
  ∀ a, (a < b₁ ∨ b₁ + l₁ ≤ a) → (a < b₂ ∨ b₂ + l₂ ≤ a) → s₁.mem a = s₀.mem a

theorem ModifiesRange.refl (base len : ℕ) (s : Memory.State) : ModifiesRange base len s s :=
  ⟨rfl, fun _ _ ↦ rfl⟩

theorem ModifiesRange.trans {base len : ℕ} {s₀ s₁ s₂ : Memory.State}
    (h₁ : ModifiesRange base len s₀ s₁) (h₂ : ModifiesRange base len s₁ s₂) :
    ModifiesRange base len s₀ s₂ :=
  ⟨h₂.1.trans h₁.1, fun a ha ↦ (h₂.2 a ha).trans (h₁.2 a ha)⟩

theorem ModifiesRange.write {base len a v : ℕ} {s : Memory.State}
    (hlo : base ≤ a) (hhi : a < base + len) :
    ModifiesRange base len s ⟨Function.update s.mem a v, s.frontier⟩ :=
  ⟨rfl, fun x hx ↦ Function.update_of_ne (by omega) v s.mem⟩

theorem ModifiesRange.toTwoLeft {b₁ l₁ b₂ l₂ : ℕ} {s₀ s₁ : Memory.State}
    (h : ModifiesRange b₁ l₁ s₀ s₁) : ModifiesTwoRanges b₁ l₁ b₂ l₂ s₀ s₁ :=
  ⟨h.1, fun a ha _ ↦ h.2 a ha⟩

theorem ModifiesRange.toTwoRight {b₁ l₁ b₂ l₂ : ℕ} {s₀ s₁ : Memory.State}
    (h : ModifiesRange b₂ l₂ s₀ s₁) : ModifiesTwoRanges b₁ l₁ b₂ l₂ s₀ s₁ :=
  ⟨h.1, fun a _ hb ↦ h.2 a hb⟩

theorem ModifiesTwoRanges.trans {b₁ l₁ b₂ l₂ : ℕ} {s₀ s₁ s₂ : Memory.State}
    (h₁ : ModifiesTwoRanges b₁ l₁ b₂ l₂ s₀ s₁)
    (h₂ : ModifiesTwoRanges b₁ l₁ b₂ l₂ s₁ s₂) :
    ModifiesTwoRanges b₁ l₁ b₂ l₂ s₀ s₂ :=
  ⟨h₂.1.trans h₁.1, fun a ha hb ↦ (h₂.2 a ha hb).trans (h₁.2 a ha hb)⟩

/-- Unfold one step of `iterate` under `(Memory.spec 0).clientState`. -/
theorem clientState_iterate_succ {δ α : Type} (step : δ × α → Memory.Prog α)
    (d : δ) (k : ℕ) (a : α) (s : Memory.State) :
    (Memory.spec 0).clientState s (iterate step d (k + 1) a) =
      (Memory.spec 0).clientState ((Memory.spec 0).clientState s (step (d, a)))
        (iterate step d k ((Memory.spec 0).clientResult s (step (d, a)))) :=
  StateTransitionSpec.clientState_bind (D := Memory.spec 0) (step (d, a)) (iterate step d k) s

/-- Unfold `PFunctor.FreeM.bind` under `(Memory.spec 0).clientState`. -/
theorem clientState_freeM_bind {α β : Type} (p : Memory.Prog α) (k : α → Memory.Prog β)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (p.bind k) =
      (Memory.spec 0).clientState ((Memory.spec 0).clientState s p)
        (k ((Memory.spec 0).clientResult s p)) :=
  StateTransitionSpec.clientState_bind (D := Memory.spec 0) p k s

/-! ### Overflow-Free Integer `d`-th Root (`intRootProg`) -/

private structure QuotPowArgs where
  n : ℕ
  mid : ℕ
  d : ℕ

private def QuotPowArgs.equiv : QuotPowArgs ≃ (ℕ × ℕ) × ℕ where
  toFun a := ((a.n, a.mid), a.d)
  invFun := fun ((n, mid), d) ↦ ⟨n, mid, d⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instWordEncodingQuotPowArgs : WordEncoding QuotPowArgs :=
  .ofEquiv QuotPowArgs.equiv

private def quotPowStep (env : ℕ × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  pure (env.2 / env.1)

/-- Compute `n / mid ^ d` by `d` repeated divisions so every intermediate value stays `≤ n`. -/
private def quotPowProg (args : QuotPowArgs) : Memory.Prog ℕ :=
  iterate quotPowStep args.mid args.d args.n

private theorem quotPowProg_spec {w : ℕ} (args : QuotPowArgs) {s : Memory.State}
    (hs : 0 < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (quotPowProg args)) ∧
    (Memory.spec 0).clientState s (quotPowProg args) = s ∧
    (Memory.spec 0).clientResult s (quotPowProg args) = args.n / args.mid ^ args.d ∧
    memoryCost (quotPowProg args) s ≤ args.d := by
  have hval : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (quotPowProg args)) :=
    validHistory_iterate_inv (fun t ↦ 0 < t.frontier) quotPowStep args.mid
      (fun _ t ht ↦ validHistory_read_bind ht (validHistory_pure w t _)) args.d args.n hs
  have hst : (Memory.spec 0).clientState s (quotPowProg args) = s :=
    clientState_iterate_eq_of quotPowStep args.mid (fun _ _ ↦ rfl) args.d args.n s
  have hres : (Memory.spec 0).clientResult s (quotPowProg args) = args.n / args.mid ^ args.d := by
    have h := iterate_invariant_of quotPowStep args.mid
      (fun j acc _ ↦ acc / args.mid ^ j = args.n / args.mid ^ args.d)
      (fun j acc _ hacc ↦ by
        change (acc / args.mid) / args.mid ^ j = args.n / args.mid ^ args.d
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hacc)
      (n := args.d) (a := args.n) (s := s) rfl
    simpa only [quotPowProg, pow_zero, Nat.div_one] using h
  have hcost : memoryCost (quotPowProg args) s ≤ args.d := by
    simpa only [quotPowProg, Nat.one_mul] using
      memoryCost_iterate_le_of quotPowStep 1 args.mid (fun _ _ ↦ le_rfl) args.d args.n s
  exact ⟨hval, hst, hres, hcost⟩

private theorem quotPowProg_realizesBounded :
    RealizesBounded .exact quotPowProg WordEncoding.encode WordEncoding.encode
      (fun _ args _ ↦ 1 ≤ args.mid)
      (fun _ _ ↦ 0) := by
  unfold quotPowProg
  realize
  refine iterationSafe_of_stepInv _ _ w _
    (fun (_ : ℕ) (acc : ℕ) (_ : Memory.State) ↦ acc ≤ d.n)
    (fun _ acc _ hacc ↦ ?_) le_rfl
  dsimp only [quotPowStep]
  exact ⟨by omega, Nat.div_le_self acc d.mid |>.trans hacc⟩

/-- Arguments `(d, n)` for `intRootProg`. -/
structure IntRootArgs where
  /-- Root degree `d`. -/
  d : ℕ
  /-- Radicand `n`. -/
  n : ℕ

/-- Register tuple equivalence for `IntRootArgs`. -/
@[expose] def IntRootArgs.equiv : IntRootArgs ≃ ℕ × ℕ where
  toFun a := (a.d, a.n)
  invFun := fun (d, n) ↦ ⟨d, n⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding IntRootArgs := .ofEquiv IntRootArgs.equiv

private def intRootStep (env : IntRootArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let _ ← Memory.read 0
  let lo := env.2.1
  let hi' := env.2.2
  let mid := (lo + hi' + 1) / 2
  let q ← quotPowProg ⟨env.1.n, mid, env.1.d⟩
  if 1 ≤ q then pure (mid, hi') else pure (lo, mid - 1)

/-- Compute `intRoot args.d args.n` by overflow-free binary search in `O(d · (log₂(n + 1) + 1))`
Word-RAM steps and zero memory allocation. -/
def intRootProg (args : IntRootArgs) : Memory.Prog ℕ := do
  if args.d = 0 then
    pure 0
  else
    let res ← boundedWhile (fun (_ : IntRootArgs) (st : ℕ × ℕ) ↦ st.1 < st.2)
      intRootStep args (args.n + 1) (0, args.n)
    pure res.1

private theorem intRootLoop_spec {w : ℕ} (d n : ℕ) (hd : 1 ≤ d) {s : Memory.State}
    (hs : 0 < s.frontier) :
    ∀ fuel lo hi', lo ≤ hi' → lo ^ d ≤ n → n < (hi' + 1) ^ d → hi' - lo ≤ fuel →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s
          (boundedWhile (fun (_ : IntRootArgs) (st : ℕ × ℕ) ↦ st.1 < st.2)
            intRootStep ⟨d, n⟩ fuel (lo, hi'))) ∧
      (Memory.spec 0).clientState s
        (boundedWhile (fun (_ : IntRootArgs) (st : ℕ × ℕ) ↦ st.1 < st.2)
          intRootStep ⟨d, n⟩ fuel (lo, hi')) = s ∧
      ((Memory.spec 0).clientResult s
        (boundedWhile (fun (_ : IntRootArgs) (st : ℕ × ℕ) ↦ st.1 < st.2)
          intRootStep ⟨d, n⟩ fuel (lo, hi'))).1 = intRoot d n ∧
      memoryCost (boundedWhile (fun (_ : IntRootArgs) (st : ℕ × ℕ) ↦ st.1 < st.2)
        intRootStep ⟨d, n⟩ fuel (lo, hi')) s ≤
        (if hi' ≤ lo then 0 else (Nat.log 2 (hi' - lo) + 1) * (d + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi' hle hlo hhi hgap
    have heq : hi' = lo := by omega
    rw [heq] at hhi
    refine ⟨validHistory_pure w s _, rfl, (intRoot_unique hd hlo hhi).symm, ?_⟩
    simp [boundedWhile, memoryCost_pure]
  | succ fuel ih =>
    intro lo hi' hle hlo hhi hgap
    by_cases hcond : lo < hi'
    · let mid := (lo + hi' + 1) / 2
      have hmid_pos : 1 ≤ mid := by omega
      have hpow_pos : 0 < mid ^ d := Nat.pow_pos hmid_pos
      obtain ⟨hvq, hsq, hrq, hcq⟩ := quotPowProg_spec (w := w) ⟨n, mid, d⟩ hs
      have hstep_val : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (intRootStep (⟨d, n⟩, (lo, hi')))) := by
        unfold intRootStep
        refine validHistory_read_bind hs (validHistory_bind_step hvq ?_)
        rw [clientState_width, hsq]
        split_ifs <;> exact validHistory_pure w s _
      have hstep_st :
          (Memory.spec 0).clientState s (intRootStep (⟨d, n⟩, (lo, hi'))) = s := by
        unfold intRootStep
        rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hsq]
        split_ifs <;> rfl
      have hstep_res : (Memory.spec 0).clientResult s (intRootStep (⟨d, n⟩, (lo, hi'))) =
          if 1 ≤ n / mid ^ d then (mid, hi') else (lo, mid - 1) := by
        unfold intRootStep
        rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hrq, hsq]
        split_ifs <;> rfl
      have hstep_cost : memoryCost (intRootStep (⟨d, n⟩, (lo, hi'))) s ≤ d + 1 := by
        unfold intRootStep
        rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind', hsq]
        have hif : memoryCost (if 1 ≤ (Memory.spec 0).clientResult s (quotPowProg ⟨n, mid, d⟩)
            then pure (mid, hi') else pure (lo, mid - 1)) s = 0 := by
          split_ifs <;> rfl
        rw [hif]
        dsimp only [mid] at hcq ⊢
        omega
      have hiff : 1 ≤ n / mid ^ d ↔ mid ^ d ≤ n := by
        rw [Nat.le_div_iff_mul_le hpow_pos, one_mul]
      have hgap_half : ∀ g', g' ≤ (hi' - lo) / 2 →
          (if g' = 0 then 0 else Nat.log 2 g' + 1) + 1 ≤ Nat.log 2 (hi' - lo) + 1 := by
        intro g' hg'
        by_cases hg0 : g' = 0
        · simp [hg0]
        · simp only [hg0, ↓reduceIte]
          have hge2 : 2 ≤ hi' - lo := by omega
          have hmono := Nat.log_mono_right hg' (b := 2)
          have hlog_div : Nat.log 2 ((hi' - lo) / 2) + 1 ≤ Nat.log 2 (hi' - lo) := by
            have hdiv_ne : (hi' - lo) / 2 ≠ 0 := by omega
            have hmul : (hi' - lo) / 2 * 2 ≤ hi' - lo := by omega
            have h1 := Nat.log_mono_right hmul (b := 2)
            rw [Nat.log_mul_base (by omega) hdiv_ne] at h1
            exact h1
          omega
      simp only [boundedWhile, hcond, ↓reduceIte]
      by_cases hq : 1 ≤ n / mid ^ d
      · have hmid_le : mid ^ d ≤ n := hiff.mp hq
        obtain ⟨hv2, hs2, hr2, hc2⟩ := ih mid hi' (by omega) hmid_le hhi (by omega)
        have hres_eq :
            (Memory.spec 0).clientResult s (intRootStep (⟨d, n⟩, (lo, hi'))) = (mid, hi') := by
          rw [hstep_res]; simp only [hq, ↓reduceIte]
        refine ⟨(validHistory_bind w _ _ s).mpr
            ⟨hstep_val, by
              rw [clientResult_width, clientState_width, hres_eq, hstep_st]; exact hv2⟩,
          by rw [StateTransitionSpec.clientState_bind, hres_eq, hstep_st]; exact hs2,
          by rw [StateTransitionSpec.clientResult_bind, hres_eq, hstep_st]; exact hr2, ?_⟩
        rw [memoryCost_bind', hres_eq, hstep_st]
        have hnotle : ¬ hi' ≤ lo := by omega
        simp only [hnotle, ↓reduceIte]
        have hg' : hi' - mid ≤ (hi' - lo) / 2 := by dsimp only [mid]; omega
        have hstep_log := hgap_half (hi' - mid) hg'
        by_cases hdone2 : hi' ≤ mid
        · simp only [hdone2, ↓reduceIte] at hc2
          have hpos_m : 1 * (d + 1) ≤ (Nat.log 2 (hi' - lo) + 1) * (d + 1) :=
            Nat.mul_le_mul_right _ (Nat.succ_pos _)
          omega
        · simp only [hdone2, ↓reduceIte] at hc2
          have hne0 : hi' - mid ≠ 0 := by omega
          simp only [hne0, ↓reduceIte] at hstep_log
          have hmul := Nat.mul_le_mul_right (d + 1) hstep_log
          rw [Nat.add_mul, one_mul] at hmul
          omega
      · have hmid_gt : n < mid ^ d := not_le.mp (fun h ↦ hq (hiff.mpr h))
        have hmid_eq : mid - 1 + 1 = mid := by omega
        obtain ⟨hv2, hs2, hr2, hc2⟩ :=
          ih lo (mid - 1) (by omega) hlo (by rw [hmid_eq]; exact hmid_gt) (by omega)
        have hres_eq :
            (Memory.spec 0).clientResult s (intRootStep (⟨d, n⟩, (lo, hi'))) = (lo, mid - 1) := by
          rw [hstep_res]; simp only [hq, ↓reduceIte]
        refine ⟨(validHistory_bind w _ _ s).mpr
            ⟨hstep_val, by
              rw [clientResult_width, clientState_width, hres_eq, hstep_st]; exact hv2⟩,
          by rw [StateTransitionSpec.clientState_bind, hres_eq, hstep_st]; exact hs2,
          by rw [StateTransitionSpec.clientResult_bind, hres_eq, hstep_st]; exact hr2, ?_⟩
        rw [memoryCost_bind', hres_eq, hstep_st]
        have hnotle : ¬ hi' ≤ lo := by omega
        simp only [hnotle, ↓reduceIte]
        have hg' : mid - 1 - lo ≤ (hi' - lo) / 2 := by dsimp only [mid]; omega
        have hstep_log := hgap_half (mid - 1 - lo) hg'
        by_cases hdone2 : mid - 1 ≤ lo
        · simp only [hdone2, ↓reduceIte] at hc2
          have hpos_m : 1 * (d + 1) ≤ (Nat.log 2 (hi' - lo) + 1) * (d + 1) :=
            Nat.mul_le_mul_right _ (Nat.succ_pos _)
          omega
        · simp only [hdone2, ↓reduceIte] at hc2
          have hne0 : mid - 1 - lo ≠ 0 := by omega
          simp only [hne0, ↓reduceIte] at hstep_log
          have hmul := Nat.mul_le_mul_right (d + 1) hstep_log
          rw [Nat.add_mul, one_mul] at hmul
          omega
    · have heq : hi' = lo := by omega
      rw [heq] at hhi
      simp only [boundedWhile, hcond, ↓reduceIte]
      refine ⟨validHistory_pure w s _, rfl, (intRoot_unique hd hlo hhi).symm, ?_⟩
      simp [memoryCost_pure]

/-- Exact specification of `intRootProg`: computes `intRoot args.d args.n` without modifying
memory in at most `(Nat.log 2 (args.n + 1) + 1) * (args.d + 1)` memory operations. -/
theorem intRootProg_spec {w : ℕ} (args : IntRootArgs) {s : Memory.State} (hs : 0 < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (intRootProg args)) ∧
    (Memory.spec 0).clientState s (intRootProg args) = s ∧
    (Memory.spec 0).clientResult s (intRootProg args) = intRoot args.d args.n ∧
    memoryCost (intRootProg args) s ≤ (Nat.log 2 (args.n + 1) + 1) * (args.d + 1) := by
  by_cases hd0 : args.d = 0
  · simp only [intRootProg, hd0, intRoot_zero_left, ↓reduceIte]
    exact ⟨validHistory_pure w s _, rfl, rfl, by simp [memoryCost_pure]⟩
  · have hd : 1 ≤ args.d := by omega
    have hlo : 0 ^ args.d ≤ args.n := by rw [Nat.zero_pow (by omega)]; exact Nat.zero_le _
    have hhi : args.n < (args.n + 1) ^ args.d := by
      calc args.n < args.n + 1 := Nat.lt_succ_self _
        _ = (args.n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (args.n + 1) ^ args.d := Nat.pow_le_pow_right (Nat.succ_pos _) hd
    obtain ⟨hv, hst, hres, hcost⟩ :=
      intRootLoop_spec (w := w) args.d args.n hd hs (args.n + 1) 0 args.n (Nat.zero_le _) hlo hhi
        (by omega)
    unfold intRootProg
    simp only [hd0, ↓reduceIte]
    refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
      by rw [StateTransitionSpec.clientState_bind, hst]; rfl,
      by rw [StateTransitionSpec.clientResult_bind, hst]; exact hres, ?_⟩
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    refine hcost.trans ?_
    split_ifs
    · exact Nat.zero_le _
    · have hlog : Nat.log 2 (args.n - 0) ≤ Nat.log 2 (args.n + 1) :=
        Nat.log_mono_right (by omega)
      exact Nat.mul_le_mul_right _ (by omega)

/-- Frontier-bounded Word-RAM realization certificate for `intRootProg`. -/
theorem intRootProg_realizesBounded :
    RealizesBounded .exact intRootProg WordEncoding.encode WordEncoding.encode
      (fun w args _ ↦ Fits w (2 * (args.n + 1)) ∧ Fits w 2)
      (fun _ _ ↦ 0) := by
  have hq := quotPowProg_realizesBounded
  unfold intRootProg
  realize
  obtain ⟨hfit, h2⟩ := h
  intro hv
  refine whileSafe_of_measure _ _ _ w d
    (fun (st : ℕ × ℕ) (_ : Memory.State) ↦ st.1 ≤ st.2 ∧ st.2 ≤ d.n)
    (fun (st : ℕ × ℕ) (_ : Memory.State) ↦ st.2 - st.1)
    (fun st _ ⟨_, _⟩ h0 ↦ by omega)
    (fun st t ⟨hle, hbd⟩ hguard _ ↦ ?_)
    ⟨Nat.zero_le _, le_rfl⟩ (by omega) hv
  dsimp only [intRootStep] at hguard ⊢
  have hmid_pos : 1 ≤ (st.1 + st.2 + 1) / 2 := by omega
  have hsum_fit : Fits w (st.1 + st.2 + 1) := hfit.of_le (by omega)
  have h1_fit : Fits w 1 := h2.of_le (by omega)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨⟨by omega, hsum_fit, h2⟩, hmid_pos⟩, h1_fit, ?_⟩
    split_ifs
    · exact ⟨⟨by omega, hmid_pos⟩, hsum_fit, h2⟩
    · exact ⟨by omega, hsum_fit, h2⟩
  · rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind]
    split_ifs <;> simp only [StateTransitionSpec.clientResult_pure] <;> omega
  · rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind]
    split_ifs <;> simp only [StateTransitionSpec.clientResult_pure] <;> omega

/-! ### Range Zeroing and Range Copying (`zeroRangeProg`, `copyRangeProg`) -/

/-- Arguments `(base, len)` for `zeroRangeProg`. -/
structure ZeroRangeArgs where
  /-- Base address to clear. -/
  base : ℕ
  /-- Number of consecutive words to set to `0`. -/
  len : ℕ

/-- Register tuple equivalence for `ZeroRangeArgs`. -/
@[expose] def ZeroRangeArgs.equiv : ZeroRangeArgs ≃ ℕ × ℕ where
  toFun a := (a.base, a.len)
  invFun := fun (b, l) ↦ ⟨b, l⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ZeroRangeArgs := .ofEquiv ZeroRangeArgs.equiv

private def zeroRangeStep (env : ZeroRangeArgs × ℕ) : Memory.Prog ℕ := do
  Memory.write (env.1.base + env.2) 0
  pure (env.2 + 1)

/-- Zero `args.len` consecutive words starting at `args.base` without allocating memory. -/
def zeroRangeProg (args : ZeroRangeArgs) : Memory.Prog Unit := do
  let _ ← iterate zeroRangeStep args args.len 0
  pure ()

theorem zeroRangeProg_spec {w : ℕ} (args : ZeroRangeArgs) {s : Memory.State}
    (hb : args.base + args.len ≤ s.frontier) :
    let s' := (Memory.spec 0).clientState s (zeroRangeProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (zeroRangeProg args)) ∧
    ModifiesRange args.base args.len s s' ∧
    (∀ i < args.len, s'.mem (args.base + i) = 0) ∧
    memoryCost (zeroRangeProg args) s ≤ args.len := by
  have hloop : ∀ k i₀ t, i₀ + k = args.len → t.frontier = s.frontier →
      (∀ j < i₀, t.mem (args.base + j) = 0) →
      ModifiesRange args.base args.len s t →
      let t' := (Memory.spec 0).clientState t (iterate zeroRangeStep args k i₀)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate zeroRangeStep args k i₀)) ∧
      ModifiesRange args.base args.len s t' ∧
      (∀ i < args.len, t'.mem (args.base + i) = 0) ∧
      memoryCost (iterate zeroRangeStep args k i₀) t ≤ k := by
    intro k
    induction k with
    | zero =>
      intro i₀ t hik _ hzero hmod
      refine ⟨validHistory_pure w t _, hmod, fun i hi ↦ hzero i (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro i₀ t hik hfr hzero hmod
      have hlt : args.base + i₀ < t.frontier := by omega
      have hw : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (zeroRangeStep (args, i₀))) := by
        unfold zeroRangeStep
        exact validHistory_write_bind hlt (fits_zero w) (validHistory_pure w _ _)
      let t₁ : Memory.State := ⟨Function.update t.mem (args.base + i₀) 0, t.frontier⟩
      have hst1 : (Memory.spec 0).clientState t (zeroRangeStep (args, i₀)) = t₁ := rfl
      have hres1 : (Memory.spec 0).clientResult t (zeroRangeStep (args, i₀)) = i₀ + 1 := rfl
      have hmod1 : ModifiesRange args.base args.len s t₁ :=
        hmod.trans (ModifiesRange.write (by omega) (by omega))
      have hzero1 : ∀ j < i₀ + 1, t₁.mem (args.base + j) = 0 := by
        intro j hj
        by_cases heq : j = i₀
        · subst heq; simp [t₁]
        · simp only [t₁, Function.update_of_ne (by omega : args.base + j ≠ args.base + i₀)]
          exact hzero j (by omega)
      obtain ⟨hv2, hm2, hz2, hc2⟩ := ih (i₀ + 1) t₁ (by omega) hfr hzero1 hmod1
      refine ⟨(validHistory_bind w _ _ t).mpr
          ⟨hw, by rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hz2, ?_⟩
      rw [show iterate zeroRangeStep args (k + 1) i₀ =
          (zeroRangeStep (args, i₀)).bind (iterate zeroRangeStep args k) from rfl,
        memoryCost_bind, hres1, hst1]
      have hcw : memoryCost (zeroRangeStep (args, i₀)) t = 1 := by
        unfold zeroRangeStep; rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      omega
  obtain ⟨hv, hmod, hzero, hcost⟩ := hloop args.len 0 s (by omega) rfl (fun _ h ↦ by omega)
    (ModifiesRange.refl _ _ _)
  unfold zeroRangeProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind]; exact hmod,
    by rw [StateTransitionSpec.clientState_bind]; exact hzero,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hcost⟩

theorem zeroRangeProg_realizesBounded :
    RealizesBounded .exact zeroRangeProg WordEncoding.encode WordEncoding.encode
      (fun w args _ ↦ Fits w (args.base + args.len) ∧ Fits w 1)
      (fun _ _ ↦ 0) := by
  unfold zeroRangeProg
  realize
  obtain ⟨hfit, _⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun (j : ℕ) (i : ℕ) (_ : Memory.State) ↦ i + j = d.len)
    (fun j i _ hij ↦ ?_) (by omega)
  dsimp only [zeroRangeStep]
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩,
    by rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]; omega⟩

/-- Arguments `(src, dst, len)` for `copyRangeProg`. -/
structure CopyRangeArgs where
  /-- Source base address. -/
  src : ℕ
  /-- Destination base address. -/
  dst : ℕ
  /-- Number of consecutive words to copy. -/
  len : ℕ

/-- Register tuple equivalence for `CopyRangeArgs`. -/
@[expose] def CopyRangeArgs.equiv : CopyRangeArgs ≃ (ℕ × ℕ) × ℕ where
  toFun a := ((a.src, a.dst), a.len)
  invFun := fun ((s, d), l) ↦ ⟨s, d, l⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding CopyRangeArgs := .ofEquiv CopyRangeArgs.equiv

private def copyRangeStep (env : CopyRangeArgs × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (env.1.src + env.2)
  Memory.write (env.1.dst + env.2) v
  pure (env.2 + 1)

/-- Copy `args.len` words from `args.src` to disjoint range `args.dst` in `2 * args.len` ops. -/
def copyRangeProg (args : CopyRangeArgs) : Memory.Prog Unit := do
  let _ ← iterate copyRangeStep args args.len 0
  pure ()

theorem copyRangeProg_spec {w : ℕ} (args : CopyRangeArgs) {s : Memory.State}
    (hsrc : args.src + args.len ≤ s.frontier)
    (hdst : args.dst + args.len ≤ s.frontier)
    (hdisj : args.src + args.len ≤ args.dst ∨ args.dst + args.len ≤ args.src)
    (hwf : Memory.WellFormed w s) :
    let s' := (Memory.spec 0).clientState s (copyRangeProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (copyRangeProg args)) ∧
    ModifiesRange args.dst args.len s s' ∧
    (∀ i < args.len, s'.mem (args.dst + i) = s.mem (args.src + i)) ∧
    memoryCost (copyRangeProg args) s ≤ 2 * args.len := by
  have hloop : ∀ k i₀ t, i₀ + k = args.len → t.frontier = s.frontier →
      (∀ j < i₀, t.mem (args.dst + j) = s.mem (args.src + j)) →
      ModifiesRange args.dst args.len s t →
      let t' := (Memory.spec 0).clientState t (iterate copyRangeStep args k i₀)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate copyRangeStep args k i₀)) ∧
      ModifiesRange args.dst args.len s t' ∧
      (∀ i < args.len, t'.mem (args.dst + i) = s.mem (args.src + i)) ∧
      memoryCost (iterate copyRangeStep args k i₀) t ≤ 2 * k := by
    intro k
    induction k with
    | zero =>
      intro i₀ t hik _ hcp hmod
      refine ⟨validHistory_pure w t _, hmod, fun i hi ↦ hcp i (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro i₀ t hik hfr hcp hmod
      have hsrc_lt : args.src + i₀ < t.frontier := by omega
      have hdst_lt : args.dst + i₀ < t.frontier := by omega
      have hsrc_eq : t.mem (args.src + i₀) = s.mem (args.src + i₀) :=
        hmod.2 (args.src + i₀) (by omega)
      have hv_fit : Fits w (t.mem (args.src + i₀)) := by
        rw [hsrc_eq]; exact hwf.2 (args.src + i₀)
      have hstep_val : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (copyRangeStep (args, i₀))) := by
        unfold copyRangeStep
        exact validHistory_read_bind hsrc_lt
          (validHistory_write_bind hdst_lt hv_fit (validHistory_pure w _ _))
      let t₁ : Memory.State :=
        ⟨Function.update t.mem (args.dst + i₀) (t.mem (args.src + i₀)), t.frontier⟩
      have hst1 : (Memory.spec 0).clientState t (copyRangeStep (args, i₀)) = t₁ := rfl
      have hres1 : (Memory.spec 0).clientResult t (copyRangeStep (args, i₀)) = i₀ + 1 := rfl
      have hmod1 : ModifiesRange args.dst args.len s t₁ :=
        hmod.trans (ModifiesRange.write (by omega) (by omega))
      have hcp1 : ∀ j < i₀ + 1, t₁.mem (args.dst + j) = s.mem (args.src + j) := by
        intro j hj
        by_cases heq : j = i₀
        · subst heq; simp [t₁, hsrc_eq]
        · simp only [t₁, Function.update_of_ne (by omega : args.dst + j ≠ args.dst + i₀)]
          exact hcp j (by omega)
      obtain ⟨hv2, hm2, hc_eq, hcost2⟩ := ih (i₀ + 1) t₁ (by omega) hfr hcp1 hmod1
      refine ⟨(validHistory_bind w _ _ t).mpr
          ⟨hstep_val, by rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hc_eq, ?_⟩
      rw [show iterate copyRangeStep args (k + 1) i₀ =
          (copyRangeStep (args, i₀)).bind (iterate copyRangeStep args k) from rfl,
        memoryCost_bind, hres1, hst1]
      have hcw : memoryCost (copyRangeStep (args, i₀)) t = 2 := by
        unfold copyRangeStep
        rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
          memoryCost_write, memoryCost_pure]
      omega
  obtain ⟨hv, hmod, hcp, hcost⟩ := hloop args.len 0 s (by omega) rfl (fun _ h ↦ by omega)
    (ModifiesRange.refl _ _ _)
  unfold copyRangeProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind]; exact hmod,
    by rw [StateTransitionSpec.clientState_bind]; exact hcp,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hcost⟩

theorem copyRangeProg_realizesBounded :
    RealizesBounded .exact copyRangeProg WordEncoding.encode WordEncoding.encode
      (fun w args _ ↦ Fits w (args.src + args.len) ∧ Fits w (args.dst + args.len) ∧ Fits w 1)
      (fun _ _ ↦ 0) := by
  unfold copyRangeProg
  realize
  obtain ⟨hsrc, hdst, _⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun (j : ℕ) (i : ℕ) (_ : Memory.State) ↦ i + j = d.len)
    (fun j i _ hij ↦ ?_) (by omega)
  dsimp only [copyRangeStep]
  exact ⟨⟨hsrc.of_le (by omega), hdst.of_le (by omega), hsrc.of_le (by omega)⟩,
    by rw [clientResult_bind_read, clientResult_bind_write, StateTransitionSpec.clientResult_pure]
       omega⟩

/-! ### Stable Base-`B` Counting Sort (`countingSortProg`) -/

/-- Arguments for stable base-`B` counting sort of `m` items in `src[0..m)` keyed by `keyPtr[v]`,
writing the stably sorted result into `dst[0..m)` using scratch counts `cnt[0..B)`. -/
structure CountingSortArgs where
  /-- Source item array base address (length `m`). -/
  src : ℕ
  /-- Destination item array base address (length `m`). -/
  dst : ℕ
  /-- Key lookup array base address: item `v` has key `mem (key + v) < B`. -/
  key : ℕ
  /-- Bucket count / write-cursor array base address (length `B`). -/
  cnt : ℕ
  /-- Number of items `m`. -/
  m : ℕ
  /-- Number of buckets `B`. -/
  B : ℕ

/-- Register tuple equivalence for `CountingSortArgs`. -/
@[expose] def CountingSortArgs.equiv : CountingSortArgs ≃ ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((a.src, a.dst), a.key), a.cnt), a.m), a.B)
  invFun := fun (((((s, d), k), c), m), b) ↦ ⟨s, d, k, c, m, b⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding CountingSortArgs := .ofEquiv CountingSortArgs.equiv

private def countFreqStep (env : CountingSortArgs × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (env.1.src + env.2)
  let k ← Memory.read (env.1.key + v)
  let c ← Memory.read (env.1.cnt + k)
  Memory.write (env.1.cnt + k) (c + 1)
  pure (env.2 + 1)

private def prefixSumStep (env : CountingSortArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let b := env.2.1
  let acc := env.2.2
  let c ← Memory.read (env.1.cnt + b)
  Memory.write (env.1.cnt + b) acc
  pure (b + 1, acc + c)

private def scatterStep (env : CountingSortArgs × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (env.1.src + env.2)
  let k ← Memory.read (env.1.key + v)
  let pos ← Memory.read (env.1.cnt + k)
  Memory.write (env.1.dst + pos) v
  Memory.write (env.1.cnt + k) (pos + 1)
  pure (env.2 + 1)

/-- Stable base-`args.B` counting sort of `args.m` items in `args.src` into `args.dst`, keyed by
`mem (args.key + v) < args.B`, using scratch `args.cnt[0 .. args.B - 1]`. -/
def countingSortProg (args : CountingSortArgs) : Memory.Prog Unit := do
  zeroRangeProg ⟨args.cnt, args.B⟩
  let _ ← iterate countFreqStep args args.m 0
  let _ ← iterate prefixSumStep args args.B (0, 0)
  let _ ← iterate scatterStep args args.m 0
  pure ()

private theorem nat_count_succ_eq {p : ℕ → Prop} [DecidablePred p] (n : ℕ) :
    Nat.count p (n + 1) = Nat.count p n + if p n then 1 else 0 := by
  rw [Nat.count_succ]

private theorem nat_count_le (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    Nat.count p n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nat_count_succ_eq]
    split_ifs <;> omega

private theorem countFreqLoop_spec {w : ℕ} (args : CountingSortArgs) {s : Memory.State}
    (hsrc_fr : args.src + args.m ≤ s.frontier)
    (hcnt_fr : args.cnt + args.B ≤ s.frontier)
    (hdisj_sc : args.src + args.m ≤ args.cnt ∨ args.cnt + args.B ≤ args.src)
    (hkey_fr : ∀ i < args.m, args.key + s.mem (args.src + i) < s.frontier)
    (hkey_disj_c : ∀ i < args.m,
      args.key + s.mem (args.src + i) < args.cnt ∨
      args.cnt + args.B ≤ args.key + s.mem (args.src + i))
    (hkey_lt : ∀ i < args.m, s.mem (args.key + s.mem (args.src + i)) < args.B)
    (hm_fit : Fits w args.m) :
    let keyFn : ℕ → ℕ := fun i ↦ s.mem (args.key + s.mem (args.src + i))
    ∀ k i₀ t, i₀ + k = args.m →
      ModifiesRange args.cnt args.B s t →
      (∀ b < args.B, t.mem (args.cnt + b) = Nat.count (fun j ↦ keyFn j = b) i₀) →
      let t' := (Memory.spec 0).clientState t (iterate countFreqStep args k i₀)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate countFreqStep args k i₀)) ∧
      ModifiesRange args.cnt args.B s t' ∧
      (∀ b < args.B, t'.mem (args.cnt + b) = Nat.count (fun j ↦ keyFn j = b) args.m) ∧
      memoryCost (iterate countFreqStep args k i₀) t ≤ 4 * k := by
  intro keyFn k
  induction k with
  | zero =>
    intro i₀ t hik hmod hcnt
    refine ⟨validHistory_pure w t _, hmod, fun b hb ↦ ?_, by simp [iterate]⟩
    change t.mem (args.cnt + b) = Nat.count (fun j ↦ keyFn j = b) args.m
    rw [hcnt b hb, show i₀ = args.m by omega]
  | succ k ih =>
    intro i₀ t hik hmod hcnt
    have hi₀ : i₀ < args.m := by omega
    have hv_eq : t.mem (args.src + i₀) = s.mem (args.src + i₀) := hmod.2 _ (by omega)
    have hk_eq : t.mem (args.key + t.mem (args.src + i₀)) = keyFn i₀ := by
      rw [hv_eq]
      exact hmod.2 _ (hkey_disj_c i₀ hi₀)
    have hk_lt : keyFn i₀ < args.B := hkey_lt i₀ hi₀
    have hc_eq : t.mem (args.cnt + keyFn i₀) = Nat.count (fun j ↦ keyFn j = keyFn i₀) i₀ :=
      hcnt (keyFn i₀) hk_lt
    have hc_le : Nat.count (fun j ↦ keyFn j = keyFn i₀) i₀ + 1 ≤ args.m := by
      have hle := nat_count_le (fun j ↦ keyFn j = keyFn i₀) i₀
      omega
    have hstep_val : (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (countFreqStep (args, i₀))) := by
      unfold countFreqStep
      refine validHistory_read_bind (by dsimp only; rw [hmod.1]; omega) ?_
      dsimp only
      rw [hv_eq]
      refine validHistory_read_bind (by rw [hmod.1]; exact hkey_fr i₀ hi₀) ?_
      have hkv : t.mem (args.key + s.mem (args.src + i₀)) = keyFn i₀ :=
        hmod.2 _ (hkey_disj_c i₀ hi₀)
      rw [hkv]
      refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
      rw [hc_eq]
      exact validHistory_write_bind (by rw [hmod.1]; omega) (hm_fit.of_le hc_le)
        (validHistory_pure w _ _)
    let t₁ : Memory.State :=
      ⟨Function.update t.mem (args.cnt + keyFn i₀) (t.mem (args.cnt + keyFn i₀) + 1), t.frontier⟩
    have hst1 : (Memory.spec 0).clientState t (countFreqStep (args, i₀)) = t₁ := by
      unfold countFreqStep
      rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_write]
      simp only [t₁, hk_eq]
      rfl
    have hres1 : (Memory.spec 0).clientResult t (countFreqStep (args, i₀)) = i₀ + 1 := by
      unfold countFreqStep
      rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_write]
      rfl
    have hmod1 : ModifiesRange args.cnt args.B s t₁ :=
      hmod.trans (ModifiesRange.write (by omega) (by omega))
    have hcnt1 : ∀ b < args.B, t₁.mem (args.cnt + b) =
        Nat.count (fun j ↦ keyFn j = b) (i₀ + 1) := by
      intro b hb
      rw [nat_count_succ_eq]
      by_cases hbk : keyFn i₀ = b
      · subst hbk
        simp only [t₁, Function.update_self, ↓reduceIte, hc_eq]
      · simp only [t₁, Function.update_of_ne (by omega : args.cnt + b ≠ args.cnt + keyFn i₀),
          hbk, ↓reduceIte, Nat.add_zero]
        exact hcnt b hb
    obtain ⟨hv2, hm2, hcnt2, hcost2⟩ := ih (i₀ + 1) t₁ (by omega) hmod1 hcnt1
    refine ⟨(validHistory_bind w _ _ t).mpr
        ⟨hstep_val, by rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
      by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
      by rw [clientState_iterate_succ, hres1, hst1]; exact hcnt2, ?_⟩
    rw [show iterate countFreqStep args (k + 1) i₀ =
        (countFreqStep (args, i₀)).bind (iterate countFreqStep args k) from rfl,
      memoryCost_bind, hres1, hst1]
    have hcw : memoryCost (countFreqStep (args, i₀)) t = 4 := by
      unfold countFreqStep
      rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind', memoryCost_read,
        clientState_read, memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
        memoryCost_write, memoryCost_pure]
    omega

private theorem prefixSumLoop_spec {w : ℕ} (args : CountingSortArgs) {s : Memory.State}
    (hcnt_fr : args.cnt + args.B ≤ s.frontier) (hm_fit : Fits w args.m) (keyFn : ℕ → ℕ) :
    ∀ k b₀ t, b₀ + k = args.B →
      ModifiesRange args.cnt args.B s t →
      (∀ b < b₀, t.mem (args.cnt + b) = Nat.count (fun j ↦ keyFn j < b) args.m) →
      (∀ b, b₀ ≤ b → b < args.B →
        t.mem (args.cnt + b) = Nat.count (fun j ↦ keyFn j = b) args.m) →
      let acc₀ := Nat.count (fun j ↦ keyFn j < b₀) args.m
      let t' := (Memory.spec 0).clientState t (iterate prefixSumStep args k (b₀, acc₀))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate prefixSumStep args k (b₀, acc₀))) ∧
      ModifiesRange args.cnt args.B s t' ∧
      (∀ b < args.B, t'.mem (args.cnt + b) = Nat.count (fun j ↦ keyFn j < b) args.m) ∧
      memoryCost (iterate prefixSumStep args k (b₀, acc₀)) t ≤ 2 * k := by
  intro k
  induction k with
  | zero =>
    intro b₀ t hbk hmod hlt_inv _
    refine ⟨validHistory_pure w t _, hmod, fun b hb ↦ hlt_inv b (by omega), by simp [iterate]⟩
  | succ k ih =>
    intro b₀ t hbk hmod hlt_inv hge_inv
    let acc₀ := Nat.count (fun j ↦ keyFn j < b₀) args.m
    have hb₀ : b₀ < args.B := by omega
    have hacc_le : acc₀ ≤ args.m := nat_count_le _ _
    have hstep_val : (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (prefixSumStep (args, (b₀, acc₀)))) := by
      unfold prefixSumStep
      exact validHistory_read_bind (by dsimp only; rw [hmod.1]; omega)
        (validHistory_write_bind (by dsimp only; rw [hmod.1]; omega) (hm_fit.of_le hacc_le)
          (validHistory_pure w _ _))
    have hc_eq : t.mem (args.cnt + b₀) = Nat.count (fun j ↦ keyFn j = b₀) args.m :=
      hge_inv b₀ le_rfl hb₀
    have hnext_acc : acc₀ + t.mem (args.cnt + b₀) =
        Nat.count (fun j ↦ keyFn j < b₀ + 1) args.m := by
      rw [hc_eq]
      exact (Cslib.Algorithms.CountingSort.count_lt_succ keyFn args.m b₀).symm
    let t₁ : Memory.State := ⟨Function.update t.mem (args.cnt + b₀) acc₀, t.frontier⟩
    have hst1 : (Memory.spec 0).clientState t (prefixSumStep (args, (b₀, acc₀))) = t₁ := rfl
    have hres1 : (Memory.spec 0).clientResult t (prefixSumStep (args, (b₀, acc₀))) =
        (b₀ + 1, Nat.count (fun j ↦ keyFn j < b₀ + 1) args.m) := by
      unfold prefixSumStep
      rw [clientResult_bind_read, clientResult_bind_write]
      simp only [StateTransitionSpec.clientResult_pure, hnext_acc]
    have hmod1 : ModifiesRange args.cnt args.B s t₁ :=
      hmod.trans (ModifiesRange.write (by omega) (by omega))
    have hlt1 : ∀ b < b₀ + 1, t₁.mem (args.cnt + b) = Nat.count (fun j ↦ keyFn j < b) args.m := by
      intro b hb
      by_cases heq : b = b₀
      · subst heq; simp [t₁, acc₀]
      · simp only [t₁, Function.update_of_ne (by omega : args.cnt + b ≠ args.cnt + b₀)]
        exact hlt_inv b (by omega)
    have hge1 : ∀ b, b₀ + 1 ≤ b → b < args.B →
        t₁.mem (args.cnt + b) = Nat.count (fun j ↦ keyFn j = b) args.m := by
      intro b h1 h2
      simp only [t₁, Function.update_of_ne (by omega : args.cnt + b ≠ args.cnt + b₀)]
      exact hge_inv b (by omega) h2
    obtain ⟨hv3, hm3, hlt3, hc3⟩ := ih (b₀ + 1) t₁ (by omega) hmod1 hlt1 hge1
    refine ⟨(validHistory_bind w _ _ t).mpr
        ⟨hstep_val, by rw [clientResult_width, clientState_width, hres1, hst1]; exact hv3⟩,
      by rw [clientState_iterate_succ, hres1, hst1]; exact hm3,
      by rw [clientState_iterate_succ, hres1, hst1]; exact hlt3, ?_⟩
    rw [show iterate prefixSumStep args (k + 1) (b₀, acc₀) =
        (prefixSumStep (args, (b₀, acc₀))).bind (iterate prefixSumStep args k) from rfl,
      memoryCost_bind, hres1, hst1]
    have hcw : memoryCost (prefixSumStep (args, (b₀, acc₀))) t = 2 := by
      unfold prefixSumStep
      rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
        memoryCost_write, memoryCost_pure]
    omega

/-- Exact correctness, stability, framing, and `O(m + B)` cost of `countingSortProg`, proved via
`Cslib.Algorithms.CountingSort.position`. -/
theorem countingSortProg_spec {w : ℕ} (args : CountingSortArgs) {s : Memory.State}
    (hsrc_fr : args.src + args.m ≤ s.frontier)
    (hdst_fr : args.dst + args.m ≤ s.frontier)
    (hcnt_fr : args.cnt + args.B ≤ s.frontier)
    (hdisj_sc : args.src + args.m ≤ args.cnt ∨ args.cnt + args.B ≤ args.src)
    (hdisj_sd : args.src + args.m ≤ args.dst ∨ args.dst + args.m ≤ args.src)
    (hdisj_dc : args.dst + args.m ≤ args.cnt ∨ args.cnt + args.B ≤ args.dst)
    (hkey_fr : ∀ i < args.m, args.key + s.mem (args.src + i) < s.frontier)
    (hkey_disj_c : ∀ i < args.m,
      args.key + s.mem (args.src + i) < args.cnt ∨
      args.cnt + args.B ≤ args.key + s.mem (args.src + i))
    (hkey_disj_d : ∀ i < args.m,
      args.key + s.mem (args.src + i) < args.dst ∨
      args.dst + args.m ≤ args.key + s.mem (args.src + i))
    (hkey_lt : ∀ i < args.m, s.mem (args.key + s.mem (args.src + i)) < args.B)
    (hwf : Memory.WellFormed w s) (hm_fit : Fits w args.m) :
    let keyFn : ℕ → ℕ := fun i ↦ s.mem (args.key + s.mem (args.src + i))
    let s' := (Memory.spec 0).clientState s (countingSortProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (countingSortProg args)) ∧
    ModifiesTwoRanges args.cnt args.B args.dst args.m s s' ∧
    (∀ i < args.m,
      s'.mem (args.dst + Cslib.Algorithms.CountingSort.position keyFn args.m i) =
        s.mem (args.src + i)) ∧
    memoryCost (countingSortProg args) s ≤ 3 * args.B + 9 * args.m := by
  intro keyFn
  obtain ⟨hv1, hmod1, hzero1, hc1⟩ := zeroRangeProg_spec (w := w) ⟨args.cnt, args.B⟩ hcnt_fr
  let s₁ := (Memory.spec 0).clientState s (zeroRangeProg ⟨args.cnt, args.B⟩)
  obtain ⟨hv2, hmod2, hcnt2, hc2⟩ :=
    countFreqLoop_spec (w := w) args hsrc_fr hcnt_fr hdisj_sc hkey_fr hkey_disj_c hkey_lt hm_fit
      args.m 0 s₁ (by omega) hmod1 (fun b hb ↦ by rw [hzero1 b hb]; simp)
  let s₂ := (Memory.spec 0).clientState s₁ (iterate countFreqStep args args.m 0)
  obtain ⟨hv3, hmod3, hcnt3, hc3⟩ :=
    prefixSumLoop_spec (w := w) args hcnt_fr hm_fit keyFn args.B 0 s₂ (by omega) hmod2
      (fun _ h ↦ by omega) (fun b _ hb ↦ hcnt2 b hb)
  have hacc0 : Nat.count (fun j ↦ keyFn j < 0) args.m = 0 := by simp
  rw [hacc0] at hv3 hmod3 hcnt3 hc3
  let s₃ := (Memory.spec 0).clientState s₂ (iterate prefixSumStep args args.B (0, 0))
  have hscat : ∀ k i₀ t, i₀ + k = args.m →
      ModifiesTwoRanges args.cnt args.B args.dst args.m s t →
      (∀ b < args.B, t.mem (args.cnt + b) =
        Nat.count (fun j ↦ keyFn j < b) args.m + Nat.count (fun j ↦ keyFn j = b) i₀) →
      (∀ j < i₀,
        t.mem (args.dst + Cslib.Algorithms.CountingSort.position keyFn args.m j) =
          s.mem (args.src + j)) →
      let t' := (Memory.spec 0).clientState t (iterate scatterStep args k i₀)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate scatterStep args k i₀)) ∧
      ModifiesTwoRanges args.cnt args.B args.dst args.m s t' ∧
      (∀ i < args.m,
        t'.mem (args.dst + Cslib.Algorithms.CountingSort.position keyFn args.m i) =
          s.mem (args.src + i)) ∧
      memoryCost (iterate scatterStep args k i₀) t ≤ 5 * k := by
    intro k
    induction k with
    | zero =>
      intro i₀ t hik hmod _ hdst_inv
      refine ⟨validHistory_pure w t _, hmod, fun i hi ↦ hdst_inv i (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro i₀ t hik hmod hcur_inv hdst_inv
      have hi₀ : i₀ < args.m := by omega
      have hv_eq : t.mem (args.src + i₀) = s.mem (args.src + i₀) :=
        hmod.2 _ (by omega) (by omega)
      have hk_eq : t.mem (args.key + s.mem (args.src + i₀)) = keyFn i₀ :=
        hmod.2 _ (hkey_disj_c i₀ hi₀) (hkey_disj_d i₀ hi₀)
      have hk_lt : keyFn i₀ < args.B := hkey_lt i₀ hi₀
      have hpos_eq : t.mem (args.cnt + keyFn i₀) =
          Cslib.Algorithms.CountingSort.position keyFn args.m i₀ :=
        hcur_inv (keyFn i₀) hk_lt
      have hpos_lt : Cslib.Algorithms.CountingSort.position keyFn args.m i₀ < args.m :=
        Cslib.Algorithms.CountingSort.position_lt keyFn hi₀
      have hv_fit : Fits w (s.mem (args.src + i₀)) := hwf.2 (args.src + i₀)
      have hstep_val : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (scatterStep (args, i₀))) := by
        unfold scatterStep
        refine validHistory_read_bind (by dsimp only; rw [hmod.1]; omega) ?_
        dsimp only
        rw [hv_eq]
        refine validHistory_read_bind (by rw [hmod.1]; exact hkey_fr i₀ hi₀) ?_
        rw [hk_eq]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hpos_eq]
        refine validHistory_write_bind (by rw [hmod.1]; omega) hv_fit ?_
        exact validHistory_write_bind (by rw [hmod.1]; omega) (hm_fit.of_le (by omega))
          (validHistory_pure w _ _)
      let pos₀ := Cslib.Algorithms.CountingSort.position keyFn args.m i₀
      let t₁a : Memory.State :=
        ⟨Function.update t.mem (args.dst + pos₀) (s.mem (args.src + i₀)), t.frontier⟩
      let t₁ : Memory.State :=
        ⟨Function.update t₁a.mem (args.cnt + keyFn i₀) (pos₀ + 1), t.frontier⟩
      have hst1 : (Memory.spec 0).clientState t (scatterStep (args, i₀)) = t₁ := by
        unfold scatterStep
        rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
          clientState_bind_write, clientState_bind_write]
        simp only [t₁, t₁a, pos₀, hv_eq, hk_eq, hpos_eq]
        rfl
      have hres1 : (Memory.spec 0).clientResult t (scatterStep (args, i₀)) = i₀ + 1 := by
        unfold scatterStep
        rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
          clientResult_bind_write, clientResult_bind_write]
        rfl
      have hmod1 : ModifiesTwoRanges args.cnt args.B args.dst args.m s t₁ :=
        (hmod.trans (ModifiesRange.write (by omega) (by omega)).toTwoRight).trans
          (ModifiesRange.write (by omega) (by omega)).toTwoLeft
      have hcur1 : ∀ b < args.B, t₁.mem (args.cnt + b) =
          Nat.count (fun j ↦ keyFn j < b) args.m + Nat.count (fun j ↦ keyFn j = b) (i₀ + 1) := by
        intro b hb
        rw [nat_count_succ_eq]
        by_cases hbk : keyFn i₀ = b
        · subst hbk
          simp only [t₁, Function.update_self, ↓reduceIte, pos₀,
            Cslib.Algorithms.CountingSort.position]
          omega
        · have hne1 : args.cnt + b ≠ args.cnt + keyFn i₀ := by omega
          have hne2 : args.cnt + b ≠ args.dst + pos₀ := by omega
          simp only [t₁, t₁a, Function.update_of_ne hne1, Function.update_of_ne hne2, hbk,
            ↓reduceIte, Nat.add_zero]
          exact hcur_inv b hb
      have hdst1 : ∀ j < i₀ + 1,
          t₁.mem (args.dst + Cslib.Algorithms.CountingSort.position keyFn args.m j) =
            s.mem (args.src + j) := by
        intro j hj
        have hpos_j_lt : Cslib.Algorithms.CountingSort.position keyFn args.m j < args.m :=
          Cslib.Algorithms.CountingSort.position_lt keyFn (by omega)
        have hne_cnt : args.dst + Cslib.Algorithms.CountingSort.position keyFn args.m j ≠
            args.cnt + keyFn i₀ := by omega
        simp only [t₁, Function.update_of_ne hne_cnt]
        by_cases hjeq : j = i₀
        · subst hjeq; simp [t₁a, pos₀]
        · have hpos_ne : Cslib.Algorithms.CountingSort.position keyFn args.m j ≠ pos₀ := by
            intro hpeq
            have hinj := Cslib.Algorithms.CountingSort.position_injective keyFn args.m
              (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i₀, hi₀⟩) hpeq
            exact hjeq (congrArg Fin.val hinj)
          simp only [t₁a, Function.update_of_ne (by omega :
            args.dst + Cslib.Algorithms.CountingSort.position keyFn args.m j ≠ args.dst + pos₀)]
          exact hdst_inv j (by omega)
      obtain ⟨hv4, hm4, hdst4, hc4⟩ := ih (i₀ + 1) t₁ (by omega) hmod1 hcur1 hdst1
      refine ⟨(validHistory_bind w _ _ t).mpr
          ⟨hstep_val, by rw [clientResult_width, clientState_width, hres1, hst1]; exact hv4⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm4,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hdst4, ?_⟩
      rw [show iterate scatterStep args (k + 1) i₀ =
          (scatterStep (args, i₀)).bind (iterate scatterStep args k) from rfl,
        memoryCost_bind, hres1, hst1]
      have hcw : memoryCost (scatterStep (args, i₀)) t = 5 := by
        unfold scatterStep
        rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind', memoryCost_read,
          clientState_read, memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
          memoryCost_write, memoryCost_bind', memoryCost_write, memoryCost_pure]
      omega
  obtain ⟨hv4, hmod4, hdst4, hc4⟩ :=
    hscat args.m 0 s₃ (by omega) hmod3.toTwoLeft (fun b hb ↦ by rw [hcnt3 b hb]; simp)
      (fun _ h ↦ by omega)
  have hv_all : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (countingSortProg args)) := by
    unfold countingSortProg
    refine validHistory_bind_step hv1 ?_
    rw [clientState_width]
    refine validHistory_bind_step hv2 ?_
    rw [clientState_width]
    refine validHistory_bind_step hv3 ?_
    rw [clientState_width]
    exact validHistory_bind_step hv4 (validHistory_pure w _ _)
  have hst_all : (Memory.spec 0).clientState s (countingSortProg args) =
      (Memory.spec 0).clientState s₃ (iterate scatterStep args args.m 0) := by
    unfold countingSortProg
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
    rfl
  have hcost_all : memoryCost (countingSortProg args) s ≤ 3 * args.B + 9 * args.m := by
    unfold countingSortProg
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
    change memoryCost (zeroRangeProg ⟨args.cnt, args.B⟩) s +
      (memoryCost (iterate countFreqStep args args.m 0) s₁ +
        (memoryCost (iterate prefixSumStep args args.B (0, 0)) s₂ +
          (memoryCost (iterate scatterStep args args.m 0) s₃ + 0))) ≤ 3 * args.B + 9 * args.m
    dsimp only at hc1
    omega
  exact ⟨hv_all, hst_all ▸ hmod4, hst_all ▸ hdst4, hcost_all⟩

/-- Frontier-bounded Word-RAM realization certificate for `countingSortProg`. -/
theorem countingSortProg_realizesBounded :
    RealizesBounded .exact countingSortProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 1 ∧
        Fits w (args.src + args.m) ∧
        Fits w (args.dst + args.m) ∧
        Fits w (args.cnt + args.B) ∧
        Fits w args.m ∧
        args.src + args.m ≤ s.frontier ∧
        args.dst + args.m ≤ s.frontier ∧
        args.cnt + args.B ≤ s.frontier ∧
        (args.src + args.m ≤ args.cnt ∨ args.cnt + args.B ≤ args.src) ∧
        (args.src + args.m ≤ args.dst ∨ args.dst + args.m ≤ args.src) ∧
        (args.dst + args.m ≤ args.cnt ∨ args.cnt + args.B ≤ args.dst) ∧
        (∀ i < args.m, args.key + s.mem (args.src + i) < s.frontier) ∧
        (∀ i < args.m,
          args.key + s.mem (args.src + i) < args.cnt ∨
          args.cnt + args.B ≤ args.key + s.mem (args.src + i)) ∧
        (∀ i < args.m,
          args.key + s.mem (args.src + i) < args.dst ∨
          args.dst + args.m ≤ args.key + s.mem (args.src + i)) ∧
        (∀ i < args.m, s.mem (args.key + s.mem (args.src + i)) < args.B))
      (fun _ _ ↦ 0) := by
  have hz := zeroRangeProg_realizesBounded
  unfold countingSortProg
  realize
  · exact h.2.2.2.1
  · exact h.1
  · obtain ⟨h1, hsrcF, hdstF, hcntF, hmF, hsrcFr, _, hcntFr, hsc, _, _, hkf, hkc, _, hklt⟩ := h
    obtain ⟨_, hmod1, hzero1, _⟩ := zeroRangeProg_spec (w := w) ⟨d.cnt, d.B⟩ hcntFr
    refine iterationSafe_of_stepInv _ _ w _
      (fun j i t ↦ i + j = d.m ∧ ModifiesRange d.cnt d.B s t ∧
        ∀ b < d.B,
          t.mem (d.cnt + b) = Nat.count (fun l ↦ s.mem (d.key + s.mem (d.src + l)) = b) i)
      (fun j i t ⟨hij, hmod, hcnt⟩ ↦ ?_)
      ⟨by omega, hmod1, fun b hb ↦ by rw [hzero1 b hb]; simp⟩
    dsimp only [countFreqStep]
    have hi : i < d.m := by omega
    have hv_eq : t.mem (d.src + i) = s.mem (d.src + i) := hmod.2 _ (by omega)
    have hk_eq : t.mem (d.key + t.mem (d.src + i)) = s.mem (d.key + s.mem (d.src + i)) := by
      rw [hv_eq]; exact hmod.2 _ (hkc i hi)
    have hk_lt : s.mem (d.key + s.mem (d.src + i)) < d.B := hklt i hi
    have hc_eq : t.mem (d.cnt + t.mem (d.key + t.mem (d.src + i))) =
        Nat.count (fun l ↦ s.mem (d.key + s.mem (d.src + l)) =
          s.mem (d.key + s.mem (d.src + i))) i := by
      rw [hk_eq]; exact hcnt _ hk_lt
    have hc_le : Nat.count (fun l ↦ s.mem (d.key + s.mem (d.src + l)) =
        s.mem (d.key + s.mem (d.src + i))) i + 1 ≤ d.m := by
      have := nat_count_le
        (fun l ↦ s.mem (d.key + s.mem (d.src + l)) = s.mem (d.key + s.mem (d.src + i))) i
      omega
    have hkey_fit : Fits w (d.key + t.mem (d.src + i)) := by
      rw [hv_eq]; exact hmem.1.of_le (le_of_lt (hkf i hi))
    have hcntk_fit : Fits w (d.cnt + t.mem (d.key + t.mem (d.src + i))) := by
      rw [hk_eq]; exact hcntF.of_le (by omega)
    refine ⟨⟨hsrcF.of_le (by omega), hkey_fit, hcntk_fit,
        ⟨hcntk_fit, hmF.of_le (by rw [hc_eq]; exact hc_le)⟩, hsrcF.of_le (by omega)⟩,
      ?_, ?_, ?_⟩
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_write, StateTransitionSpec.clientResult_pure]; omega
    · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_write, StateTransitionSpec.clientState_pure]
      exact hmod.trans (ModifiesRange.write (by omega) (by rw [hk_eq]; omega))
    · intro b hb
      rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_write, StateTransitionSpec.clientState_pure,
        clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      rw [nat_count_succ_eq]
      by_cases hbk : s.mem (d.key + s.mem (d.src + i)) = b
      · rw [hk_eq, hbk]; simp [hcnt b hb]
      · rw [hk_eq]
        simp only [Function.update_of_ne
            (by omega : d.cnt + b ≠ d.cnt + s.mem (d.key + s.mem (d.src + i))),
          hbk, ↓reduceIte, Nat.add_zero]
        exact hcnt b hb
  · obtain ⟨h1, _, _, hcntF, hmF, hsrcFr, _, hcntFr, hsc, _, _, hkf, hkc, _, hklt⟩ := h
    obtain ⟨_, hmod1, hzero1, _⟩ := zeroRangeProg_spec (w := w) ⟨d.cnt, d.B⟩ hcntFr
    let s₁ := (Memory.spec 0).clientState s (zeroRangeProg ⟨d.cnt, d.B⟩)
    let keyFn := fun i ↦ s.mem (d.key + s.mem (d.src + i))
    obtain ⟨_, hmod2, hcnt2, _⟩ :=
      countFreqLoop_spec (w := w) d hsrcFr hcntFr hsc hkf hkc hklt hmF
        d.m 0 s₁ (by omega) hmod1 (fun b hb ↦ by rw [hzero1 b hb]; simp)
    refine iterationSafe_of_stepInv _ _ w _
      (fun j st t ↦ st.1 + j = d.B ∧ st.2 = Nat.count (fun l ↦ keyFn l < st.1) d.m ∧
        ModifiesRange d.cnt d.B s t ∧
        ∀ b, st.1 ≤ b → b < d.B → t.mem (d.cnt + b) = Nat.count (fun l ↦ keyFn l = b) d.m)
      (fun j st t ⟨hj, hacc, hmod, hge⟩ ↦ ?_)
      ⟨by omega, by simp, hmod2, fun b _ hb ↦ hcnt2 b hb⟩
    dsimp only [prefixSumStep]
    have hb : st.1 < d.B := by omega
    have hc_eq : t.mem (d.cnt + st.1) = Nat.count (fun l ↦ keyFn l = st.1) d.m :=
      hge st.1 le_rfl hb
    have hnext_acc : st.2 + t.mem (d.cnt + st.1) = Nat.count (fun l ↦ keyFn l < st.1 + 1) d.m := by
      rw [hacc, hc_eq]
      exact (Cslib.Algorithms.CountingSort.count_lt_succ keyFn d.m st.1).symm
    have hnext_le : st.2 + t.mem (d.cnt + st.1) ≤ d.m := by
      rw [hnext_acc]; exact nat_count_le _ _
    refine ⟨⟨hcntF.of_le (by omega), hcntF.of_le (by omega),
        ⟨hcntF.of_le (by omega), hmF.of_le hnext_le⟩⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [clientResult_bind_read, clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      omega
    · simp only [clientResult_bind_read, clientResult_bind_write,
        StateTransitionSpec.clientResult_pure]
      exact hnext_acc
    · rw [clientState_bind_read, clientState_bind_write, StateTransitionSpec.clientState_pure]
      exact hmod.trans (ModifiesRange.write (by omega) (by omega))
    · intro b h1b h2b
      rw [clientState_bind_read, clientState_bind_write, StateTransitionSpec.clientState_pure]
      rw [clientResult_bind_read, clientResult_bind_write,
        StateTransitionSpec.clientResult_pure] at h1b
      simp only [Function.update_of_ne (by omega : d.cnt + b ≠ d.cnt + st.1)]
      exact hge b (by omega) h2b
  · obtain ⟨h1, hsrcF, hdstF, hcntF, hmF, hsrcFr, _, hcntFr, hsc, hsd, hdc, hkf, hkc, hkd, hklt⟩ :=
      h
    obtain ⟨_, hmod1, hzero1, _⟩ := zeroRangeProg_spec (w := w) ⟨d.cnt, d.B⟩ hcntFr
    let s₁ := (Memory.spec 0).clientState s (zeroRangeProg ⟨d.cnt, d.B⟩)
    let keyFn := fun i ↦ s.mem (d.key + s.mem (d.src + i))
    obtain ⟨_, hmod2, hcnt2, _⟩ :=
      countFreqLoop_spec (w := w) d hsrcFr hcntFr hsc hkf hkc hklt hmF
        d.m 0 s₁ (by omega) hmod1 (fun b hb ↦ by rw [hzero1 b hb]; simp)
    let s₂ := (Memory.spec 0).clientState s₁ (iterate countFreqStep d d.m 0)
    obtain ⟨_, hmod3, hcnt3, _⟩ :=
      prefixSumLoop_spec (w := w) d hcntFr hmF keyFn d.B 0 s₂ (by omega) hmod2
        (fun _ h ↦ by omega) (fun b _ hb ↦ hcnt2 b hb)
    have hacc0 : Nat.count (fun j ↦ keyFn j < 0) d.m = 0 := by simp
    rw [hacc0] at hmod3 hcnt3
    refine iterationSafe_of_stepInv _ _ w _
      (fun j i t ↦ i + j = d.m ∧ ModifiesTwoRanges d.cnt d.B d.dst d.m s t ∧
        ∀ b < d.B, t.mem (d.cnt + b) =
          Nat.count (fun l ↦ keyFn l < b) d.m + Nat.count (fun l ↦ keyFn l = b) i)
      (fun j i t ⟨hij, hmod, hcur⟩ ↦ ?_)
      ⟨by omega, hmod3.toTwoLeft, fun b hb ↦ by rw [hcnt3 b hb]; simp⟩
    dsimp only [scatterStep]
    have hi : i < d.m := by omega
    have hv_eq : t.mem (d.src + i) = s.mem (d.src + i) := hmod.2 _ (by omega) (by omega)
    have hk_eq : t.mem (d.key + t.mem (d.src + i)) = keyFn i := by
      rw [hv_eq]; exact hmod.2 _ (hkc i hi) (hkd i hi)
    have hk_lt : keyFn i < d.B := hklt i hi
    have hpos_eq : t.mem (d.cnt + t.mem (d.key + t.mem (d.src + i))) =
        Cslib.Algorithms.CountingSort.position keyFn d.m i := by
      rw [hk_eq]; exact hcur (keyFn i) hk_lt
    have hpos_lt : Cslib.Algorithms.CountingSort.position keyFn d.m i < d.m :=
      Cslib.Algorithms.CountingSort.position_lt keyFn hi
    have hkey_fit : Fits w (d.key + t.mem (d.src + i)) := by
      rw [hv_eq]; exact hmem.1.of_le (le_of_lt (hkf i hi))
    have hcntk_fit : Fits w (d.cnt + t.mem (d.key + t.mem (d.src + i))) := by
      rw [hk_eq]; exact hcntF.of_le (by omega)
    have hdstp_fit : Fits w (d.dst + t.mem (d.cnt + t.mem (d.key + t.mem (d.src + i)))) := by
      rw [hpos_eq]; exact hdstF.of_le (by omega)
    refine ⟨⟨hsrcF.of_le (by omega), hkey_fit, hcntk_fit, hdstp_fit,
        ⟨hcntk_fit, hmF.of_le (by rw [hpos_eq]; omega)⟩, hsrcF.of_le (by omega)⟩,
      ?_, ?_, ?_⟩
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_write, clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      omega
    · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_write, clientState_bind_write, StateTransitionSpec.clientState_pure]
      exact (hmod.trans (ModifiesRange.write (by omega) (by rw [hpos_eq]; omega)).toTwoRight).trans
        (ModifiesRange.write (by omega) (by rw [hk_eq]; omega)).toTwoLeft
    · intro b hb
      rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_write, clientState_bind_write, StateTransitionSpec.clientState_pure,
        clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_write, clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      rw [nat_count_succ_eq]
      by_cases hbk : keyFn i = b
      · rw [hpos_eq, hk_eq]; subst hbk; simp [Cslib.Algorithms.CountingSort.position]; omega
      · rw [hpos_eq, hk_eq]
        have hne1 : d.cnt + b ≠ d.cnt + keyFn i := by omega
        have hne2 : d.cnt + b ≠ d.dst + Cslib.Algorithms.CountingSort.position keyFn d.m i := by
          omega
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2, hbk, ↓reduceIte,
          Nat.add_zero]
        exact hcur b hb

end Papers.arxiv_2112_14980

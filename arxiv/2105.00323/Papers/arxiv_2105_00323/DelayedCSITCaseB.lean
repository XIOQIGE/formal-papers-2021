module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00323.DelayedCSITProtocols

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# One-Sided Delayed-CSIT (DN) Case B Operational Achievability and ARQ-Fountain Alignment

This module establishes the shared ARQ-fountain interference-alignment involution, finite-horizon
concentration of uncached hit excursions, and operational achievability of the delayed-CSIT
capacity region in Case B ($\epsilon_1 = 0$, one-sided delayed CSIT from $\mathsf{Rx}_1$) of
Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang, and Yi-Chun Lai, *"Content Delivery over Broadcast
Erasure Channels with Distributed Random Cache"* (`arXiv:2105.00323v1`), under standard Lean
axioms:

1. **ARQ-fountain row-alignment involution and uniform kernel bounds**: `arqExcursionFirstS2`,
   `arqAlignedActive`, `cachedBitCount_arqAlignedActive_add`, `arqFirstS2Slot`, `arqAlignMatrix`,
   `arqAlignMatrix_involutive`, `arqAlignedObs`, `arqAlignedObs_eq`,
   `f2_aligned_matrix_kernel_failure_prob_le_pow`, and
   `f2_two_block_aligned_kernel_failure_prob_le_pow`.
2. **Concentration of uncached hit excursions**: `arq_uncached_hit_excursions_tail` and
   `sum_iidBernoulliPMF_disjoint_slices`.
3. **Case B operational achievability**: `dnCaseBEnc`, `dnCaseBDec`,
   `dnCaseBCorner_mem_operationalCapacityOneSidedDelayedCSITBlind`,
   `delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITBlind_of_eps1_zero`,
   `delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITSemiBlind_of_eps1_zero`,
   and `delayedCSITOuterRegion_subset_operationalCapacityDelayedCSITSemiBlindRx2_of_eps1_zero`.

## Source correspondence

In `Hetro_BIC.tex` (`\label{Section:Section:Achievability_BIC_DN}`,
lines 6–45) and `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Shared ARQ-Fountain Row-Alignment Involution and Kernel Bounds -/

section ARQAlignmentInvolution

/-- Indicator of the first `s₂ = true` reception inside an `s₁`-excursion, expressed via
`prevSeenS2`. -/
def arqExcursionFirstS2 {T : ℕ} (s₁ s₂ : Fin T → Bool) (t : Fin T) : Bool :=
  !prevSeenS2 s₁ s₂ t.1 && s₂ t

lemma arqExcursionFirstS2_def {T : ℕ} (s₁ s₂ : Fin T → Bool) (t : Fin T) :
    arqExcursionFirstS2 s₁ s₂ t = (!prevSeenS2 s₁ s₂ t.1 && s₂ t) := by rfl

private lemma s2_eq_true_of_arqExcursionFirstS2 {T : ℕ} {s₁ s₂ : Fin T → Bool} {t : Fin T}
    (h : arqExcursionFirstS2 s₁ s₂ t = true) : s₂ t = true := by
  rw [arqExcursionFirstS2_def, Bool.and_eq_true] at h
  exact h.2

private lemma arqExcursionFirstS2_unique_in_excursion {T : ℕ} (s₁ s₂ : Fin T → Bool)
    {t₁ t₂ : Fin T} (hk : arqStepIndex s₁ t₁ = arqStepIndex s₁ t₂)
    (h1 : arqExcursionFirstS2 s₁ s₂ t₁ = true)
    (h2 : arqExcursionFirstS2 s₁ s₂ t₂ = true) : t₁ = t₂ := by
  simp only [arqExcursionFirstS2_def, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hp := (prevSeenS2_eq_true_iff_excursion s₁ s₂ t₂).mpr ⟨t₁, hlt, hk, h1.2⟩
    rw [h2.1] at hp
    exact Bool.noConfusion hp
  · rfl
  · have hp := (prevSeenS2_eq_true_iff_excursion s₁ s₂ t₁).mpr ⟨t₂, hgt, hk.symm, h2.2⟩
    rw [h1.1] at hp
    exact Bool.noConfusion hp

private lemma exists_s2_iff_exists_arqExcursionFirstS2 {T : ℕ} (s₁ s₂ : Fin T → Bool) (j : ℕ) :
    (∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true) ↔
      (∃ t : Fin T, arqStepIndex s₁ t = j ∧ arqExcursionFirstS2 s₁ s₂ t = true) := by
  refine ⟨fun ⟨t₀, ht₀⟩ ↦ ?_, fun ⟨t, hk, hf⟩ ↦
    ⟨t, hk, s2_eq_true_of_arqExcursionFirstS2 hf⟩⟩
  let A := Finset.univ.filter fun t : Fin T ↦ arqStepIndex s₁ t = j ∧ s₂ t = true
  have hne : A.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  have htMin := Finset.min'_mem A hne
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at htMin
  refine ⟨A.min' hne, htMin.1, ?_⟩
  simp only [arqExcursionFirstS2_def, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, htMin.2⟩
  by_contra hprev
  obtain ⟨τ, hlt, hkτ, hs2τ⟩ :=
    (prevSeenS2_eq_true_iff_excursion s₁ s₂ (A.min' hne)).mp
      (Bool.eq_true_of_not_eq_false hprev)
  exact not_le_of_gt hlt (Finset.min'_le A τ
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkτ.trans htMin.1, hs2τ⟩))

/-- Active aligned-equation indicator at $\mathsf{Rx}_2$: slot `t` yields a pure equation for
message 2 iff the active ARQ index is below `m`, `s₂ t = true`, and either the interference bit is
cached (`knownA = true`) or `t` is not the first `s₂ = true` reception of its `s₁`-excursion. -/
def arqAlignedActive {T m : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool)
    (t : Fin T) : Bool :=
  if h : arqStepIndex s₁ t < m then
    s₂ t && (knownA ⟨arqStepIndex s₁ t, h⟩ || !arqExcursionFirstS2 s₁ s₂ t)
  else false

lemma arqAlignedActive_def {T m : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool)
    (t : Fin T) :
    arqAlignedActive s₁ s₂ knownA t =
      if h : arqStepIndex s₁ t < m then
        s₂ t && (knownA ⟨arqStepIndex s₁ t, h⟩ || !arqExcursionFirstS2 s₁ s₂ t)
      else false := by rfl

@[simp, grind =]
theorem arqAlignedActive_eq_true_iff {T m : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool)
    (t : Fin T) :
    arqAlignedActive s₁ s₂ knownA t = true ↔
      ∃ h : arqStepIndex s₁ t < m,
        s₂ t = true ∧
          (knownA ⟨arqStepIndex s₁ t, h⟩ = true ∨ arqExcursionFirstS2 s₁ s₂ t = false) := by
  rw [arqAlignedActive_def]
  split_ifs with h
  · simp [h, Bool.and_eq_true, Bool.or_eq_true]
  · simp [h]

/-- Exact cardinality partition for `arqAlignedActive`: the number of aligned pure equations plus
the number of uncached interference indices hit by `s₂` equals the total number of `s₂ = true`
slots with `arqStepIndex s₁ t < m`. -/
theorem cachedBitCount_arqAlignedActive_add {T m : ℕ} (s₁ s₂ : Fin T → Bool)
    (knownA : Fin m → Bool) :
    cachedBitCount (arqAlignedActive s₁ s₂ knownA) +
      (Finset.univ.filter fun j : Fin m ↦
        knownA j = false ∧ ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true).card =
      (Finset.univ.filter fun t : Fin T ↦ arqStepIndex s₁ t < m ∧ s₂ t = true).card := by
  let A := Finset.univ.filter fun t : Fin T ↦ arqStepIndex s₁ t < m ∧ s₂ t = true
  let Aact := Finset.univ.filter fun t : Fin T ↦ arqAlignedActive s₁ s₂ knownA t = true
  let Aexc := Finset.univ.filter fun t : Fin T ↦
    ∃ h : arqStepIndex s₁ t < m,
      s₂ t = true ∧ knownA ⟨arqStepIndex s₁ t, h⟩ = false ∧
        arqExcursionFirstS2 s₁ s₂ t = true
  have hpart : Aact.card + Aexc.card = A.card := by
    have hunion : Aact ∪ Aexc = A := by
      ext t
      simp only [Finset.mem_union, Aact, Aexc, A, Finset.mem_filter, Finset.mem_univ, true_and,
        arqAlignedActive_eq_true_iff]
      constructor
      · rintro (⟨h, hs2, _⟩ | ⟨h, hs2, _, _⟩) <;> exact ⟨h, hs2⟩
      · rintro ⟨h, hs2⟩
        by_cases hk : knownA ⟨arqStepIndex s₁ t, h⟩ = true
        · exact Or.inl ⟨h, hs2, Or.inl hk⟩
        · have hkf : knownA ⟨arqStepIndex s₁ t, h⟩ = false := Bool.eq_false_iff.mpr hk
          by_cases hf : arqExcursionFirstS2 s₁ s₂ t = true
          · exact Or.inr ⟨h, hs2, hkf, hf⟩
          · exact Or.inl ⟨h, hs2, Or.inr (Bool.eq_false_iff.mpr hf)⟩
    have hdisj : Disjoint Aact Aexc := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [Aact, Aexc, Finset.mem_filter, Finset.mem_univ, true_and,
        arqAlignedActive_eq_true_iff] at ht1 ht2
      rcases ht1 with ⟨h, _, hk | hf⟩ <;> rcases ht2 with ⟨_, _, hkf, hft⟩
      · rw [hk] at hkf; exact Bool.noConfusion hkf
      · rw [hf] at hft; exact Bool.noConfusion hft
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbij : Aexc.card =
      (Finset.univ.filter fun j : Fin m ↦
        knownA j = false ∧ ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true).card := by
    refine Finset.card_bij
      (fun t ht ↦ ⟨arqStepIndex s₁ t,
        (Finset.mem_filter.mp ht).2.choose⟩) ?_ ?_ ?_
    · intro t ht
      obtain ⟨h, hs2, hkf, _⟩ := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkf, t, rfl, hs2⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      obtain ⟨_, _, _, hf₁⟩ := (Finset.mem_filter.mp ht₁).2
      obtain ⟨_, _, _, hf₂⟩ := (Finset.mem_filter.mp ht₂).2
      exact arqExcursionFirstS2_unique_in_excursion s₁ s₂ (congrArg Fin.val heq) hf₁ hf₂
    · intro j hj
      obtain ⟨hkf, hex⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨t, hkt, hft⟩ := (exists_s2_iff_exists_arqExcursionFirstS2 s₁ s₂ j.1).mp hex
      have htm : arqStepIndex s₁ t < m := hkt ▸ j.2
      have hkf' : knownA ⟨arqStepIndex s₁ t, htm⟩ = false := by
        rw [show (⟨arqStepIndex s₁ t, htm⟩ : Fin m) = j from Fin.ext hkt]
        exact hkf
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        htm, s2_eq_true_of_arqExcursionFirstS2 hft, hkf', hft⟩, Fin.ext hkt⟩
  rw [cachedBitCount_def, ← hbij]
  exact hpart

/-- Canonical first `s₂ = true` slot in the `s₁`-excursion of `t` (defaulting to `t` if none). -/
noncomputable def arqFirstS2Slot {T : ℕ} (s₁ s₂ : Fin T → Bool) (t : Fin T) : Fin T :=
  if h : ∃ t₀ : Fin T,
      arqStepIndex s₁ t₀ = arqStepIndex s₁ t ∧ arqExcursionFirstS2 s₁ s₂ t₀ = true then
    Classical.choose h
  else t

theorem arqFirstS2Slot_spec {T : ℕ} (s₁ s₂ : Fin T → Bool) {t : Fin T} (hs₂ : s₂ t = true) :
    arqStepIndex s₁ (arqFirstS2Slot s₁ s₂ t) = arqStepIndex s₁ t ∧
      arqExcursionFirstS2 s₁ s₂ (arqFirstS2Slot s₁ s₂ t) = true ∧
      s₂ (arqFirstS2Slot s₁ s₂ t) = true := by
  have hex : ∃ t₀ : Fin T,
      arqStepIndex s₁ t₀ = arqStepIndex s₁ t ∧ arqExcursionFirstS2 s₁ s₂ t₀ = true :=
    (exists_s2_iff_exists_arqExcursionFirstS2 s₁ s₂ (arqStepIndex s₁ t)).mp ⟨t, rfl, hs₂⟩
  simp only [arqFirstS2Slot, hex, ↓reduceDIte]
  obtain ⟨hk, hf⟩ := Classical.choose_spec hex
  exact ⟨hk, hf, s2_eq_true_of_arqExcursionFirstS2 hf⟩

/-- Indicator that row `t` requires interference-alignment subtraction against its excursion's
first `s₂ = true` slot. -/
def arqNeedsAlign {T m : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool)
    (t : Fin T) : Bool :=
  if h : arqStepIndex s₁ t < m then
    s₂ t && !knownA ⟨arqStepIndex s₁ t, h⟩ && !arqExcursionFirstS2 s₁ s₂ t
  else false

lemma arqNeedsAlign_def {T m : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool) (t : Fin T) :
    arqNeedsAlign s₁ s₂ knownA t =
      if h : arqStepIndex s₁ t < m then
        s₂ t && !knownA ⟨arqStepIndex s₁ t, h⟩ && !arqExcursionFirstS2 s₁ s₂ t
      else false := by rfl

private lemma arqNeedsAlign_eq_false_of_arqExcursionFirstS2 {T m : ℕ} (s₁ s₂ : Fin T → Bool)
    (knownA : Fin m → Bool) {t : Fin T} (hf : arqExcursionFirstS2 s₁ s₂ t = true) :
    arqNeedsAlign s₁ s₂ knownA t = false := by
  rw [arqNeedsAlign_def]; split_ifs with h <;> simp [hf]

/-- Row-alignment matrix transform replacing each aligned uncached row `G t` by
`G t + G (arqFirstS2Slot s₁ s₂ t)` while leaving all other rows unchanged. -/
noncomputable def arqAlignMatrix {T m K : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool)
    (G : Fin T → Fin K → ZMod 2) : Fin T → Fin K → ZMod 2 :=
  fun t ↦ if arqNeedsAlign s₁ s₂ knownA t then G t + G (arqFirstS2Slot s₁ s₂ t) else G t

lemma arqAlignMatrix_def {T m K : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool)
    (G : Fin T → Fin K → ZMod 2) :
    arqAlignMatrix s₁ s₂ knownA G =
      fun t ↦ if arqNeedsAlign s₁ s₂ knownA t then G t + G (arqFirstS2Slot s₁ s₂ t) else G t := by
  rfl

@[simp, grind =]
theorem arqAlignMatrix_apply {T m K : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool)
    (G : Fin T → Fin K → ZMod 2) (t : Fin T) :
    arqAlignMatrix s₁ s₂ knownA G t =
      if arqNeedsAlign s₁ s₂ knownA t then G t + G (arqFirstS2Slot s₁ s₂ t) else G t := by rfl

/-- **Row-alignment involution**: applying `arqAlignMatrix s₁ s₂ knownA` twice recovers `G`. -/
theorem arqAlignMatrix_involutive {T m K : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool) :
    Function.Involutive (arqAlignMatrix s₁ s₂ knownA (K := K)) := by
  intro G
  ext t j
  rw [arqAlignMatrix_apply, arqAlignMatrix_apply]
  cases ha : arqNeedsAlign s₁ s₂ knownA t with
  | false => simp
  | true =>
    have hs2 : s₂ t = true := by
      rw [arqNeedsAlign_def] at ha
      split_ifs at ha with h
      simp only [Bool.and_eq_true] at ha
      exact ha.1.1
    obtain ⟨_, hf0, _⟩ := arqFirstS2Slot_spec s₁ s₂ hs2
    have hna0 : arqNeedsAlign s₁ s₂ knownA (arqFirstS2Slot s₁ s₂ t) = false :=
      arqNeedsAlign_eq_false_of_arqExcursionFirstS2 s₁ s₂ knownA hf0
    simp [hna0]

/-- Aligned observation vector formed by $\mathsf{Rx}_2$ from `(s₁, s₂, knownA, cachedA, y₂)`. -/
noncomputable def arqAlignedObs {T m : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool)
    (cachedA : Fin m → ZMod 2) (y₂ : Fin T → ZMod 2) : Fin T → ZMod 2 :=
  fun t ↦
    if h : arqStepIndex s₁ t < m then
      if knownA ⟨arqStepIndex s₁ t, h⟩ then
        y₂ t + cachedA ⟨arqStepIndex s₁ t, h⟩
      else
        y₂ t + y₂ (arqFirstS2Slot s₁ s₂ t)
    else 0

lemma arqAlignedObs_def {T m : ℕ} (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool)
    (cachedA : Fin m → ZMod 2) (y₂ : Fin T → ZMod 2) :
    arqAlignedObs s₁ s₂ knownA cachedA y₂ = fun t ↦
      if h : arqStepIndex s₁ t < m then
        if knownA ⟨arqStepIndex s₁ t, h⟩ then y₂ t + cachedA ⟨arqStepIndex s₁ t, h⟩
        else y₂ t + y₂ (arqFirstS2Slot s₁ s₂ t)
      else 0 := by rfl

/-- **Aligned observation identity**: on every active aligned slot `t`, `arqAlignedObs` cancels the
ARQ interference bit and yields `f2LinearComb (arqAlignMatrix s₁ s₂ knownA G t) b`. -/
theorem arqAlignedObs_eq {T m K : ℕ} {s₁ s₂ : Fin T → Bool} {knownA : Fin m → Bool}
    {a : Fin m → ZMod 2} {G : Fin T → Fin K → ZMod 2} {b : Fin K → ZMod 2}
    {y₂ : Fin T → ZMod 2}
    (hy₂ : ∀ t : Fin T, s₂ t = true →
      y₂ t = (if h : arqStepIndex s₁ t < m then a ⟨arqStepIndex s₁ t, h⟩ else 0) +
        f2LinearComb (G t) b)
    {t : Fin T} (ht : arqAlignedActive s₁ s₂ knownA t = true) :
    arqAlignedObs s₁ s₂ knownA (cachedMsg knownA a) y₂ t =
      f2LinearComb (arqAlignMatrix s₁ s₂ knownA G t) b := by
  obtain ⟨h, hs2, hcase⟩ := (arqAlignedActive_eq_true_iff s₁ s₂ knownA t).mp ht
  rw [arqAlignedObs_def]
  dsimp only
  simp only [h, ↓reduceDIte]
  cases hk : knownA ⟨arqStepIndex s₁ t, h⟩ with
  | true =>
    have hna : arqNeedsAlign s₁ s₂ knownA t = false := by
      rw [arqNeedsAlign_def]
      simp only [h, ↓reduceDIte, hk, Bool.not_true, Bool.and_false, Bool.false_and]
    simp only [↓reduceIte, hy₂ t hs2, h, ↓reduceDIte, cachedMsg_apply, hk, erasureSymbol_true,
      arqAlignMatrix_apply, hna, Bool.false_eq_true]
    exact f2XorCancelLeft (a ⟨arqStepIndex s₁ t, h⟩) (f2LinearComb (G t) b)
  | false =>
    have hf : arqExcursionFirstS2 s₁ s₂ t = false := by
      rcases hcase with hkt | hf
      · rw [hk] at hkt; exact Bool.noConfusion hkt
      · exact hf
    have hna : arqNeedsAlign s₁ s₂ knownA t = true := by
      rw [arqNeedsAlign_def]
      simp only [h, ↓reduceDIte, hs2, hk, hf, Bool.not_false, Bool.and_self]
    obtain ⟨hk0, _, hs20⟩ := arqFirstS2Slot_spec s₁ s₂ hs2
    have h0 : arqStepIndex s₁ (arqFirstS2Slot s₁ s₂ t) < m := hk0 ▸ h
    have haeq : a ⟨arqStepIndex s₁ (arqFirstS2Slot s₁ s₂ t), h0⟩ = a ⟨arqStepIndex s₁ t, h⟩ := by
      congr 1; exact Fin.ext hk0
    simp only [Bool.false_eq_true, ↓reduceIte, hy₂ t hs2, hy₂ (arqFirstS2Slot s₁ s₂ t) hs20,
      h, h0, ↓reduceDIte, haeq, arqAlignMatrix_apply, hna]
    have halign := arqFountainXor_rx2_interference_align (a ⟨arqStepIndex s₁ t, h⟩)
      (G t) (G (arqFirstS2Slot s₁ s₂ t)) b
    rw [arqFountainXor_def, arqFountainXor_def] at halign
    exact halign

/-- Triviality of the restricted kernel is automatic whenever all coordinates are known. -/
theorem f2HasTrivialRestrictedKernel_of_uncachedBitCount_zero {T m : ℕ} (active : Fin T → Bool)
    (M : Fin T → Fin m → ZMod 2) (known : Fin m → Bool) (h0 : uncachedBitCount known = 0) :
    f2HasTrivialRestrictedKernel active M known := by
  rw [f2HasTrivialRestrictedKernel_def]
  intro v hvk _
  have hall : ∀ i : Fin m, known i = true := by
    intro i
    cases hk : known i with
    | true => rfl
    | false =>
      have hpos : 0 < uncachedBitCount known := by
        rw [uncachedBitCount_def]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      omega
  ext i
  have hvi := congrFun hvk i
  rw [cachedMsg_apply, hall i, erasureSymbol_true, Pi.zero_apply] at hvi
  exact hvi

/-- **Uniform aligned kernel bound (1-block)**: because `arqAlignMatrix s₁ s₂ knownA` is a
bijection on `Fin T → Fin K → ZMod 2`, the fraction of random generator matrices `G` whose aligned
active submatrix has a nontrivial restricted kernel is at most `(1 / 2) ^ d` whenever
`uncachedBitCount knownB + d ≤ cachedBitCount (arqAlignedActive s₁ s₂ knownA)`. -/
theorem f2_aligned_matrix_kernel_failure_prob_le_pow {T m K d : ℕ}
    (s₁ s₂ : Fin T → Bool) (knownA : Fin m → Bool) (knownB : Fin K → Bool)
    (hd : uncachedBitCount knownB + d ≤ cachedBitCount (arqAlignedActive s₁ s₂ knownA)) :
    (Fintype.card (Fin T → Fin K → ZMod 2) : ℝ)⁻¹ *
      ((Finset.univ.filter fun G : Fin T → Fin K → ZMod 2 ↦
        ¬f2HasTrivialRestrictedKernel (arqAlignedActive s₁ s₂ knownA)
          (arqAlignMatrix s₁ s₂ knownA G) knownB).card : ℝ) ≤
      (1 / 2 : ℝ) ^ d := by
  have hinv := arqAlignMatrix_involutive (K := K) s₁ s₂ knownA
  have hcard : (Finset.univ.filter fun G : Fin T → Fin K → ZMod 2 ↦
      ¬f2HasTrivialRestrictedKernel (arqAlignedActive s₁ s₂ knownA)
        (arqAlignMatrix s₁ s₂ knownA G) knownB).card =
      (Finset.univ.filter fun M : Fin T → Fin K → ZMod 2 ↦
        ¬f2HasTrivialRestrictedKernel (arqAlignedActive s₁ s₂ knownA) M knownB).card := by
    refine Finset.card_bij (fun G _ ↦ arqAlignMatrix s₁ s₂ knownA G)
      (fun G hG ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢; exact hG)
      (fun _ _ _ _ h ↦ hinv.injective h)
      (fun M hM ↦ ⟨arqAlignMatrix s₁ s₂ knownA M, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv M] at hM ⊢; exact hM,
        hinv M⟩)
  rw [hcard]
  exact f2_random_matrix_kernel_failure_prob_le_pow (arqAlignedActive s₁ s₂ knownA) knownB hd

lemma cachedBitCount_fin_append {T₁ T₂ : ℕ} (a : Fin T₁ → Bool) (b : Fin T₂ → Bool) :
    cachedBitCount (Fin.append a b) = cachedBitCount a + cachedBitCount b := by
  simp only [cachedBitCount_def, Finset.card_filter]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- **Uniform aligned kernel bound (2-block, for Case C)**: combining a fixed unaligned block `G₃`
with active mask `act₃` and an ARQ-aligned block `arqAlignMatrix s₁₄ s₂₄ knownA G₄`, the fraction
of pairs `(G₃, G₄)` failing `f2HasTrivialRestrictedKernel` is at most `(1 / 2) ^ d` whenever
`uncachedBitCount knownB + d ≤ cachedBitCount act₃ + cachedBitCount (arqAlignedActive ...)`. -/
theorem f2_two_block_aligned_kernel_failure_prob_le_pow {T₃ T₄ m K d : ℕ}
    (act₃ : Fin T₃ → Bool) (s₁₄ s₂₄ : Fin T₄ → Bool) (knownA : Fin m → Bool)
    (knownB : Fin K → Bool)
    (hd : uncachedBitCount knownB + d ≤
      cachedBitCount act₃ + cachedBitCount (arqAlignedActive s₁₄ s₂₄ knownA)) :
    (Fintype.card ((Fin T₃ → Fin K → ZMod 2) × (Fin T₄ → Fin K → ZMod 2)) : ℝ)⁻¹ *
      ((Finset.univ.filter fun p : (Fin T₃ → Fin K → ZMod 2) × (Fin T₄ → Fin K → ZMod 2) ↦
        ¬f2HasTrivialRestrictedKernel (Fin.append act₃ (arqAlignedActive s₁₄ s₂₄ knownA))
          (Fin.append p.1 (arqAlignMatrix s₁₄ s₂₄ knownA p.2)) knownB).card : ℝ) ≤
      (1 / 2 : ℝ) ^ d := by
  have hinv := arqAlignMatrix_involutive (K := K) s₁₄ s₂₄ knownA
  let e : ((Fin T₃ → Fin K → ZMod 2) × (Fin T₄ → Fin K → ZMod 2)) ≃
      (Fin (T₃ + T₄) → Fin K → ZMod 2) :=
    { toFun := fun p ↦ Fin.append p.1 (arqAlignMatrix s₁₄ s₂₄ knownA p.2)
      invFun := fun M ↦
        (fun i ↦ M (Fin.castAdd T₄ i),
          arqAlignMatrix s₁₄ s₂₄ knownA (fun j ↦ M (Fin.natAdd T₃ j)))
      left_inv := fun ⟨G₃, G₄⟩ ↦ by
        refine Prod.ext (by ext i k; simp) ?_
        dsimp only
        have hright : (fun j ↦ Fin.append G₃ (arqAlignMatrix s₁₄ s₂₄ knownA G₄)
            (Fin.natAdd T₃ j)) = arqAlignMatrix s₁₄ s₂₄ knownA G₄ := by ext j k; simp
        rw [hright, hinv G₄]
      right_inv := fun M ↦ by
        ext t k
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective t
        · simp [finSumFinEquiv_apply_left]
        · have := congrFun (congrFun (hinv (fun j ↦ M (Fin.natAdd T₃ j))) j) k
          simpa [finSumFinEquiv_apply_right] using this }
  have hcard_ty : Fintype.card ((Fin T₃ → Fin K → ZMod 2) × (Fin T₄ → Fin K → ZMod 2)) =
      Fintype.card (Fin (T₃ + T₄) → Fin K → ZMod 2) := Fintype.card_congr e
  have hcard_filt : (Finset.univ.filter fun
      p : (Fin T₃ → Fin K → ZMod 2) × (Fin T₄ → Fin K → ZMod 2) ↦
        ¬f2HasTrivialRestrictedKernel (Fin.append act₃ (arqAlignedActive s₁₄ s₂₄ knownA))
          (Fin.append p.1 (arqAlignMatrix s₁₄ s₂₄ knownA p.2)) knownB).card =
      (Finset.univ.filter fun M : Fin (T₃ + T₄) → Fin K → ZMod 2 ↦
        ¬f2HasTrivialRestrictedKernel (Fin.append act₃ (arqAlignedActive s₁₄ s₂₄ knownA))
          M knownB).card := by
    refine Finset.card_bij (fun p _ ↦ e p)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun M hM ↦ ⟨e.symm M, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
        rw [show Fin.append (e.symm M).1 (arqAlignMatrix s₁₄ s₂₄ knownA (e.symm M).2) =
            e (e.symm M) from rfl, e.apply_symm_apply]
        exact hM, e.apply_symm_apply M⟩)
  rw [hcard_ty, hcard_filt]
  refine f2_random_matrix_kernel_failure_prob_le_pow
    (Fin.append act₃ (arqAlignedActive s₁₄ s₂₄ knownA)) knownB ?_
  rwa [cachedBitCount_fin_append]

end ARQAlignmentInvolution

/-! ### 2. Concentration of Uncached Hit Excursions and Disjoint-Slice Factorization -/

section UncachedHitExcursionConcentration

/-- Independent factorization of `iidBernoulliPMF` across two disjoint coordinate embeddings. -/
theorem sum_iidBernoulliPMF_disjoint_slices {n T₁ T₂ : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (emb₁ : Fin T₁ ↪ Fin n) (emb₂ : Fin T₂ ↪ Fin n)
    (hdisj : ∀ a b, emb₁ a ≠ emb₂ b) (φ : (Fin T₁ → Bool) → (Fin T₂ → Bool) → ℝ) :
    ∑ s : Fin n → Bool, (iidBernoulliPMF n δ hδ0 hδ1 s).toReal *
        φ (fun a ↦ s (emb₁ a)) (fun b ↦ s (emb₂ b)) =
      ∑ s₁ : Fin T₁ → Bool, (iidBernoulliPMF T₁ δ hδ0 hδ1 s₁).toReal *
        ∑ s₂ : Fin T₂ → Bool, (iidBernoulliPMF T₂ δ hδ0 hδ1 s₂).toReal * φ s₁ s₂ := by
  let emb : Fin T₁ ⊕ Fin T₂ ↪ Fin n :=
    ⟨Sum.elim emb₁ emb₂, fun x y hxy ↦ by
      cases x <;> cases y
      · exact congrArg Sum.inl (emb₁.injective hxy)
      · exact absurd hxy (hdisj _ _)
      · exact absurd hxy.symm (hdisj _ _)
      · exact congrArg Sum.inr (emb₂.injective hxy)⟩
  let ψ : (Fin T₁ ⊕ Fin T₂ → Bool) → ℝ := fun u ↦ φ (fun a ↦ u (Sum.inl a)) (fun b ↦ u (Sum.inr b))
  have h1 := sum_pmf_pi_const_comp_emb (bernoulliBoolPMF δ hδ0 hδ1) emb ψ
  have hlhs : ∑ s : Fin n → Bool, (iidBernoulliPMF n δ hδ0 hδ1 s).toReal *
      φ (fun a ↦ s (emb₁ a)) (fun b ↦ s (emb₂ b)) =
      ∑ u : Fin T₁ ⊕ Fin T₂ → Bool,
        (PMF.pi (fun _ : Fin T₁ ⊕ Fin T₂ ↦ bernoulliBoolPMF δ hδ0 hδ1) u).toReal * ψ u := by
    rw [iidBernoulliPMF_def]; exact h1
  rw [hlhs, ← (Equiv.sumArrowEquivProdArrow (Fin T₁) (Fin T₂) Bool).symm.sum_comp,
    Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  let u := (Equiv.sumArrowEquivProdArrow (Fin T₁) (Fin T₂) Bool).symm (s₁, s₂)
  have hu1 : ∀ a, u (Sum.inl a) = s₁ a := fun a ↦ by simp [u]
  have hu2 : ∀ b, u (Sum.inr b) = s₂ b := fun b ↦ by simp [u]
  have hpmf : (PMF.pi (fun _ : Fin T₁ ⊕ Fin T₂ ↦ bernoulliBoolPMF δ hδ0 hδ1) u).toReal =
      (iidBernoulliPMF T₁ δ hδ0 hδ1 s₁).toReal * (iidBernoulliPMF T₂ δ hδ0 hδ1 s₂).toReal := by
    rw [PMF.pi_apply, iidBernoulliPMF_apply, iidBernoulliPMF_apply,
      Fintype.prod_sum_type, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_prod, hu1, hu2]
  change (PMF.pi (fun _ : Fin T₁ ⊕ Fin T₂ ↦ bernoulliBoolPMF δ hδ0 hδ1) u).toReal * ψ u = _
  rw [hpmf, mul_assoc]; simp [ψ, hu1, hu2]

private lemma card_hitSet_fin_eq_range {T m : ℕ} (s₁ s₂ : Fin T → Bool) :
    (Finset.univ.filter fun j : Fin m ↦ ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true).card =
      ((Finset.range m).filter fun j ↦ ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card :=
  Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)

/-- **Upper-tail concentration of uncached hit excursions**: under independent
`s₁ ~ iidBernoulliPMF T δ₁`, `s₂ ~ iidBernoulliPMF T δ₂`, and `knownA ~ iidBernoulliPMF m ε`, the
probability that `#{j : Fin m | knownA j = false ∧ ∃ t, arqStepIndex s₁ t = j.1 ∧ s₂ t = true}`
is at least `ε * ((1 - δ₂) / (1 - δ₁ * δ₂)) * m + Δ₁ + Δ₂ + 1` is at most
`m / (4 * Δ₁ ^ 2) + T / Δ₂ ^ 2`. -/
theorem arq_uncached_hit_excursions_tail {T m : ℕ} {δ₁ δ₂ ε : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    let q : ℝ := (1 - δ₂) / (1 - δ₁ * δ₂)
    ∑ s₁ : Fin T → Bool, (iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le s₁).toReal *
      ∑ s₂ : Fin T → Bool, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal *
        ∑ knownA : Fin m → Bool, (iidBernoulliPMF m ε hε0 hε1 knownA).toReal *
          (if ε * q * (m : ℝ) + Δ₁ + Δ₂ + 1 ≤
              ((Finset.univ.filter fun j : Fin m ↦
                knownA j = false ∧
                  ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true).card : ℝ)
            then (1 : ℝ) else 0) ≤
      (m : ℝ) / (4 * Δ₁ ^ 2) + (T : ℝ) / Δ₂ ^ 2 := by
  classical
  intro q
  have h12_pos : 0 < 1 - δ₁ * δ₂ := by nlinarith
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hδ₂1) h12_pos.le
  let P₁ := iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le
  let P₂ := iidBernoulliPMF T δ₂ hδ₂0 hδ₂1
  let Pe := iidBernoulliPMF m ε hε0 hε1
  let hitSet (s₁ s₂ : Fin T → Bool) : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true
  have hinner (s₁ s₂ : Fin T → Bool) :
      ∑ knownA : Fin m → Bool, (Pe knownA).toReal *
          (if ε * q * (m : ℝ) + Δ₁ + Δ₂ + 1 ≤
              ((Finset.univ.filter fun j : Fin m ↦
                knownA j = false ∧
                  ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true).card : ℝ)
            then (1 : ℝ) else 0) ≤
        (m : ℝ) / (4 * Δ₁ ^ 2) +
          (if Δ₂ + 1 ≤ |((((Finset.range m).filter fun j ↦
                ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card : ℝ) -
              q * ((min m (cachedBitCount s₁) : ℕ) : ℝ))| then (1 : ℝ) else 0) := by
    by_cases hhit : Δ₂ + 1 ≤ |((((Finset.range m).filter fun j ↦
        ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card : ℝ) -
      q * ((min m (cachedBitCount s₁) : ℕ) : ℝ))|
    · simp only [hhit, ↓reduceIte]
      have hle1 : ∑ knownA : Fin m → Bool, (Pe knownA).toReal *
          (if ε * q * (m : ℝ) + Δ₁ + Δ₂ + 1 ≤
              ((Finset.univ.filter fun j : Fin m ↦
                knownA j = false ∧
                  ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true).card : ℝ)
            then (1 : ℝ) else 0) ≤ 1 := by
        calc
          _ ≤ ∑ knownA : Fin m → Bool, (Pe knownA).toReal :=
            Finset.sum_le_sum fun knownA _ ↦ by
              split_ifs <;> simp [ENNReal.toReal_nonneg]
          _ = 1 := Pe.sum_toReal_eq_one
      linarith [div_nonneg (Nat.cast_nonneg m) (by positivity : (0 : ℝ) ≤ 4 * Δ₁ ^ 2)]
    · simp only [hhit, ↓reduceIte, add_zero]
      have hcard_lt : ((hitSet s₁ s₂).card : ℝ) < q * (m : ℝ) + Δ₂ + 1 := by
        rw [card_hitSet_fin_eq_range]
        have hlt := lt_of_not_ge hhit
        have habs := (abs_lt.mp hlt).2
        have hmin : ((min m (cachedBitCount s₁) : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.min_le_left m (cachedBitCount s₁)
        nlinarith
      have hcheb := pmf_pairwise_bernoulli_chebyshev Pe (hitSet s₁ s₂)
        (fun j knownA ↦ !knownA j) (q := ε) hΔ₁
        (fun j _ ↦ by
          rw [sum_iidBernoulliPMF_coord hε0 hε1 j (fun b ↦ if (!b) = true then (1 : ℝ) else 0)]
          simp)
        (fun j₁ _ j₂ _ hne ↦ by
          rw [sum_iidBernoulliPMF_pair hε0 hε1 hne
            (fun b₁ b₂ ↦ if (!b₁ && !b₂) = true then (1 : ℝ) else 0)]
          simp)
      have hsub : ∑ knownA : Fin m → Bool, (Pe knownA).toReal *
          (if ε * q * (m : ℝ) + Δ₁ + Δ₂ + 1 ≤
              ((Finset.univ.filter fun j : Fin m ↦
                knownA j = false ∧
                  ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true).card : ℝ)
            then (1 : ℝ) else 0) ≤
          ∑ knownA : Fin m → Bool,
            (if Δ₁ ≤ |((((hitSet s₁ s₂).filter fun j ↦ (!knownA j) = true).card : ℝ) -
                ((hitSet s₁ s₂).card : ℝ) * ε)| then (Pe knownA).toReal else 0) := by
        refine Finset.sum_le_sum fun knownA _ ↦ ?_
        have hfilt_eq : ((hitSet s₁ s₂).filter fun j ↦ (!knownA j) = true) =
            Finset.univ.filter fun j : Fin m ↦
              knownA j = false ∧ ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true := by
          ext j; simp [hitSet, and_comm]
        rw [hfilt_eq]
        split_ifs with h1 h2
        · simp
        · exfalso; apply h2
          have hεΔ : ε * (Δ₂ + 1) ≤ Δ₂ + 1 := by nlinarith
          have hdiff : Δ₁ ≤ ((Finset.univ.filter fun j : Fin m ↦
              knownA j = false ∧ ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true).card : ℝ) -
              ((hitSet s₁ s₂).card : ℝ) * ε := by nlinarith
          exact hdiff.trans (le_abs_self _)
        · simp [ENNReal.toReal_nonneg]
        · simp
      refine hsub.trans (hcheb.trans ?_)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (hitSet s₁ s₂).card_le_univ.trans (by simp)
  have hcheb_ex := arq_excursion_s2_chebyshev (T := T) hδ₁0 hδ₁1 hδ₂0 hδ₂1 m hΔ₂
  have houter :
      ∑ s₁ : Fin T → Bool, (P₁ s₁).toReal *
        ∑ s₂ : Fin T → Bool, (P₂ s₂).toReal *
          ∑ knownA : Fin m → Bool, (Pe knownA).toReal *
            (if ε * q * (m : ℝ) + Δ₁ + Δ₂ + 1 ≤
                ((Finset.univ.filter fun j : Fin m ↦
                  knownA j = false ∧
                    ∃ t : Fin T, arqStepIndex s₁ t = j.1 ∧ s₂ t = true).card : ℝ)
              then (1 : ℝ) else 0) ≤
      ∑ s₁ : Fin T → Bool, (P₁ s₁).toReal *
        ∑ s₂ : Fin T → Bool, (P₂ s₂).toReal *
          ((m : ℝ) / (4 * Δ₁ ^ 2) +
            (if Δ₂ + 1 ≤ |((((Finset.range m).filter fun j ↦
                  ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card : ℝ) -
                q * ((min m (cachedBitCount s₁) : ℕ) : ℝ))| then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun s₁ _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s₂ _ ↦ mul_le_mul_of_nonneg_left (hinner s₁ s₂) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  refine houter.trans ?_
  have hsplit :
      ∑ s₁ : Fin T → Bool, (P₁ s₁).toReal *
        ∑ s₂ : Fin T → Bool, (P₂ s₂).toReal *
          ((m : ℝ) / (4 * Δ₁ ^ 2) +
            (if Δ₂ + 1 ≤ |((((Finset.range m).filter fun j ↦
                  ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card : ℝ) -
                q * ((min m (cachedBitCount s₁) : ℕ) : ℝ))| then (1 : ℝ) else 0)) =
      (m : ℝ) / (4 * Δ₁ ^ 2) +
        ∑ s₁ : Fin T → Bool, (P₁ s₁).toReal *
          ∑ s₂ : Fin T → Bool, (P₂ s₂).toReal *
            (if Δ₂ + 1 ≤ |((((Finset.range m).filter fun j ↦
                  ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card : ℝ) -
                q * ((min m (cachedBitCount s₁) : ℕ) : ℝ))| then (1 : ℝ) else 0) := by
    have hinner_split (s₁ : Fin T → Bool) :
        ∑ s₂ : Fin T → Bool, (P₂ s₂).toReal *
          ((m : ℝ) / (4 * Δ₁ ^ 2) +
            (if Δ₂ + 1 ≤ |((((Finset.range m).filter fun j ↦
                  ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card : ℝ) -
                q * ((min m (cachedBitCount s₁) : ℕ) : ℝ))| then (1 : ℝ) else 0)) =
          (m : ℝ) / (4 * Δ₁ ^ 2) +
          ∑ s₂ : Fin T → Bool, (P₂ s₂).toReal *
            (if Δ₂ + 1 ≤ |((((Finset.range m).filter fun j ↦
                  ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card : ℝ) -
                q * ((min m (cachedBitCount s₁) : ℕ) : ℝ))| then (1 : ℝ) else 0) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P₂.sum_toReal_eq_one, one_mul]
    simp_rw [hinner_split, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      P₁.sum_toReal_eq_one, one_mul]
  rw [hsplit]
  linarith

end UncachedHitExcursionConcentration

/-! ### 3. Case B Protocol, Ensemble Bound, and Operational Capacity Theorems -/

section CaseBProtocol

/-- **Case B DN-blind encoder** (`Hetro_BIC.tex` lines 6–18): at slot `t`, repeats bit
`j = arqPrefixCount sp₁` of `w₁` (using only delayed feedback $S_1^{t-1}$) XORed with a random
linear combination `f2LinearComb (G t) w₂`. -/
def dnCaseBEnc (n m₁ m₂ : ℕ) (G : Fin n → Fin m₂ → ZMod 2) :
    OneSidedDelayedCSITBlindEncoder n m₁ m₂ where
  encode t w₁ w₂ sp₁ :=
    let j := arqPrefixCount sp₁
    (if h : j < m₁ then w₁ ⟨j, h⟩ else 0) + f2LinearComb (G t) w₂

@[simp, grind =]
theorem dnCaseBEnc_encode (n m₁ m₂ : ℕ) (G : Fin n → Fin m₂ → ZMod 2) (t : Fin n)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (sp₁ : {ℓ : Fin n // ℓ < t} → Bool) :
    (dnCaseBEnc n m₁ m₂ G).encode t w₁ w₂ sp₁ =
      (if h : arqPrefixCount sp₁ < m₁ then w₁ ⟨arqPrefixCount sp₁, h⟩ else 0) +
        f2LinearComb (G t) w₂ := by rfl

/-- **Case B DN block decoder** (`Hetro_BIC.tex` lines 9–39): $\mathsf{Rx}_1$ subtracts
`f2LinearComb (G t) w₂c` and runs `arqDecodeSeq`, while $\mathsf{Rx}_2$ forms the aligned
observations `arqAlignedObs` and solves the aligned linear system for `w₂`. -/
noncomputable def dnCaseBDec (n m₁ m₂ : ℕ) (G : Fin n → Fin m₂ → ZMod 2) :
    OneSidedDelayedCSITBlockDecoder n m₁ m₂ where
  decode₁ y₁ s₁ w₂c _ _ :=
    arqDecodeSeq s₁ (fun t ↦ y₁ t + f2LinearComb (G t) w₂c)
  decode₂ y₂ s₁ s₂ w₁c _ e₂ :=
    f2SolveLinearSystem (arqAlignedActive s₁ s₂ e₂) (arqAlignMatrix s₁ s₂ e₂ G)
      (arqAlignedObs s₁ s₂ e₂ w₁c y₂) (fun _ ↦ false) 0

private lemma dnCaseB_estimateW1_eq {n m₁ m₂ : ℕ} (G : Fin n → Fin m₂ → ZMod 2)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (he₁ : g.e₁ = fun _ ↦ true) (hm₁ : m₁ ≤ cachedBitCount g.s₁) :
    (dnCaseBDec n m₁ m₂ G).toDelayedCSITBlockDecoder.estimateW1
      ((dnCaseBEnc n m₁ m₂ G).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder.transmittedWord
        w₁ w₂ g) w₂ g = w₁ := by
  rw [OneSidedDelayedCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder,
    DelayedCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
    OneSidedDelayedCSITBlindEncoder.transmittedWord_toDelayedCSITBlindEncoder,
    OneSidedDelayedCSITBlockDecoder.estimateW1_def]
  dsimp only [dnCaseBDec]
  have hw2c : cachedMsg g.e₁ w₂ = w₂ := by ext ℓ; simp [he₁]
  rw [hw2c]
  refine arqDecodeSeq_eq hm₁ fun t ht ↦ ?_
  simp only [blockErasureOutput_apply, ht, erasureSymbol_true,
    OneSidedDelayedCSITBlindEncoder.transmittedWord_apply, dnCaseBEnc_encode,
    arqPrefixCount_statePrefix]
  exact f2XorCancelRight _ _

private lemma dnCaseB_estimateW2_eq {n m₁ m₂ : ℕ} (G : Fin n → Fin m₂ → ZMod 2)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (hker : f2HasTrivialRestrictedKernel (arqAlignedActive g.s₁ g.s₂ g.e₂)
      (arqAlignMatrix g.s₁ g.s₂ g.e₂ G) (fun _ ↦ false)) :
    (dnCaseBDec n m₁ m₂ G).toDelayedCSITBlockDecoder.estimateW2
      ((dnCaseBEnc n m₁ m₂ G).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder.transmittedWord
        w₁ w₂ g) w₁ g = w₂ := by
  rw [OneSidedDelayedCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder,
    DelayedCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
    OneSidedDelayedCSITBlindEncoder.transmittedWord_toDelayedCSITBlindEncoder,
    OneSidedDelayedCSITBlockDecoder.estimateW2_def]
  dsimp only [dnCaseBDec]
  refine f2SolveLinearSystem_eq_of_trivialKernel hker (by simp) fun t ht ↦ ?_
  refine arqAlignedObs_eq (a := w₁) (G := G) (b := w₂) (fun τ hτ ↦ ?_) ht
  simp [blockErasureOutput_apply, hτ, arqPrefixCount_statePrefix]

private lemma dnCaseB_ensemble_error_le {n m₁ m₂ d : ℕ} (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (he₁ : g.e₁ = fun _ ↦ true) (hm₁ : m₁ ≤ cachedBitCount g.s₁)
    (hd : m₂ + d ≤ cachedBitCount (arqAlignedActive g.s₁ g.s₂ g.e₂)) :
    (Fintype.card (Fin n → Fin m₂ → ZMod 2) : ℝ)⁻¹ *
      ∑ G : Fin n → Fin m₂ → ZMod 2,
        (rx1ErrorIndicator
            (dnCaseBEnc n m₁ m₂ G).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder
            (dnCaseBDec n m₁ m₂ G).toDelayedCSITBlockDecoder w₁ w₂ g +
          rx2ErrorIndicator
            (dnCaseBEnc n m₁ m₂ G).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder
            (dnCaseBDec n m₁ m₂ G).toDelayedCSITBlockDecoder w₁ w₂ g) ≤
      (1 / 2 : ℝ) ^ d := by
  have hpt (G : Fin n → Fin m₂ → ZMod 2) :
      rx1ErrorIndicator
          (dnCaseBEnc n m₁ m₂ G).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder
          (dnCaseBDec n m₁ m₂ G).toDelayedCSITBlockDecoder w₁ w₂ g +
        rx2ErrorIndicator
          (dnCaseBEnc n m₁ m₂ G).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder
          (dnCaseBDec n m₁ m₂ G).toDelayedCSITBlockDecoder w₁ w₂ g ≤
        if ¬f2HasTrivialRestrictedKernel (arqAlignedActive g.s₁ g.s₂ g.e₂)
          (arqAlignMatrix g.s₁ g.s₂ g.e₂ G) (fun _ ↦ false) then 1 else 0 := by
    rw [rx1ErrorIndicator_eq_zero_of_estimateW1 _ _ w₁ w₂ g
        (dnCaseB_estimateW1_eq G w₁ w₂ g he₁ hm₁), zero_add]
    by_cases hker : f2HasTrivialRestrictedKernel (arqAlignedActive g.s₁ g.s₂ g.e₂)
        (arqAlignMatrix g.s₁ g.s₂ g.e₂ G) (fun _ ↦ false)
    · simp only [hker, not_true_eq_false, ↓reduceIte]
      rw [rx2ErrorIndicator_eq_zero_of_estimateW2 _ _ w₁ w₂ g
        (dnCaseB_estimateW2_eq G w₁ w₂ g hker)]
    · simp only [hker, not_false_eq_true, ↓reduceIte]
      exact rx2ErrorIndicator_le_one _ _ w₁ w₂ g
  have hsum : ∑ G : Fin n → Fin m₂ → ZMod 2,
      (rx1ErrorIndicator
          (dnCaseBEnc n m₁ m₂ G).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder
          (dnCaseBDec n m₁ m₂ G).toDelayedCSITBlockDecoder w₁ w₂ g +
        rx2ErrorIndicator
          (dnCaseBEnc n m₁ m₂ G).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder
          (dnCaseBDec n m₁ m₂ G).toDelayedCSITBlockDecoder w₁ w₂ g) ≤
      ((Finset.univ.filter fun G : Fin n → Fin m₂ → ZMod 2 ↦
        ¬f2HasTrivialRestrictedKernel (arqAlignedActive g.s₁ g.s₂ g.e₂)
          (arqAlignMatrix g.s₁ g.s₂ g.e₂ G) (fun _ ↦ false)).card : ℝ) := by
    rw [← Finset.sum_boole]
    exact Finset.sum_le_sum fun G _ ↦ hpt G
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  exact f2_aligned_matrix_kernel_failure_prob_le_pow g.s₁ g.s₂ g.e₂ (fun _ ↦ false)
    (by simpa using hd)

private lemma sum_bad_e1_ne_true_zero {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    ∑ g : GlobalStateCache n m₁ m₂,
      (if g.e₁ = fun _ ↦ true then 0 else
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ 0 ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 le_rfl (by norm_num) hε₂0 hε₂1 g).toReal) = 0 := by
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  by_cases he : g.e₁ = fun _ ↦ true
  · simp [he]
  · simp only [he, ↓reduceIte]
    have hex : ∃ ℓ : Fin m₂, g.e₁ ℓ = false := by
      by_contra hall; push Not at hall
      exact he (funext fun ℓ ↦ Bool.eq_true_of_not_eq_false (hall ℓ))
    obtain ⟨ℓ, hℓ⟩ := hex
    have hpi0 : iidBernoulliPMF m₂ 0 le_rfl (by norm_num) g.e₁ = 0 := by
      rw [iidBernoulliPMF_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ])
    simp [globalStateCachePMF_apply, hpi0]

lemma dnSumIteNotAndLe {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (P₁ P₂ : Ω → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ ω : Ω, (if P₁ ω ∧ P₂ ω then 0 else w ω) ≤
      (∑ ω : Ω, if P₁ ω then 0 else w ω) + (∑ ω : Ω, if P₂ ω then 0 else w ω) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h1 : P₁ ω <;> by_cases h2 : P₂ ω <;> simp [h1, h2, hw ω]

lemma dnSumBadLeOfAbsDev {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (good : Ω → Prop) [DecidablePred good] (X μ : Ω → ℝ) {Δ B : ℝ}
    (himp : ∀ ω, ¬good ω → Δ ≤ |X ω - μ ω|)
    (hcheb : ∑ ω : Ω, (if Δ ≤ |X ω - μ ω| then w ω else 0) ≤ B) :
    ∑ ω : Ω, (if good ω then 0 else w ω) ≤ B := by
  refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans hcheb
  by_cases hg : good ω
  · simp only [hg, ↓reduceIte]; split_ifs <;> [exact hw ω; exact le_rfl]
  · simp only [hg, ↓reduceIte, himp ω hg]; exact le_rfl

lemma dnCardFilterLtEq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun t : Fin n ↦ t.1 < k).card = k := by
  simpa using Finset.card_bij (s := Finset.univ.filter fun t : Fin n ↦ t.1 < k)
    (t := (Finset.univ : Finset (Fin k)))
    (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.1, i.2.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)

lemma dnCardFilterS2LeOfLtBound {n m₁ Tlow : ℕ} (s₁ s₂ : Fin n → Bool)
    (hlt : ((Finset.univ.filter fun t : Fin n ↦ t.1 < Tlow).filter
        fun t ↦ s₁ t = true).card < m₁) :
    ((Finset.univ.filter fun t : Fin n ↦ t.1 < Tlow).filter fun t ↦ s₂ t = true).card ≤
      (Finset.univ.filter fun t : Fin n ↦ arqStepIndex s₁ t < m₁ ∧ s₂ t = true).card := by
  refine Finset.card_le_card fun t ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  refine ⟨?_, ht.2⟩
  have hsub : (Finset.univ.filter fun τ : Fin n ↦ τ < t ∧ s₁ τ = true) ⊆
      (Finset.univ.filter fun τ : Fin n ↦ τ.1 < Tlow).filter fun τ ↦ s₁ τ = true := fun τ hτ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact ⟨lt_trans hτ.1 ht.1, hτ.2⟩
  exact lt_of_le_of_lt (by rw [arqStepIndex_def]; exact Finset.card_le_card hsub) hlt

/-- **Operational achievability of the Case B corner point**
under the weakest one-sided delayed-CSIT model `operationalCapacityOneSidedDelayedCSITBlind` when
$\epsilon_1 = 0$. -/
theorem dnCaseBCorner_mem_operationalCapacityOneSidedDelayedCSITBlind
    {δ₁ δ₂ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    dnCaseBCorner δ₁ δ₂ ε₂ ∈
      operationalCapacityOneSidedDelayedCSITBlind δ₁ δ₂ 0 ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1 := by
  classical
  have h1_δ₁ : 0 < 1 - δ₁ := sub_pos.mpr hδ₁1
  have h1_δ₂ : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  have h12_pos : 0 < 1 - δ₁ * δ₂ := by nlinarith
  set R₁ := (dnCaseBCorner δ₁ δ₂ ε₂).1
  set R₂ := (dnCaseBCorner δ₁ δ₂ ε₂).2
  have hR₁_eq : R₁ = 1 - δ₁ := by dsimp [R₁]; rw [dnCaseBCorner_def]
  have hR₂_nn : 0 ≤ R₂ := by
    dsimp [R₂]; rw [dnCaseBCorner_def]
    have hfrac : (1 - δ₁) / (1 - δ₁ * δ₂) ≤ 1 := (div_le_one h12_pos).mpr (by nlinarith)
    have hmul : ε₂ * ((1 - δ₁) / (1 - δ₁ * δ₂)) ≤ 1 := by
      nlinarith [div_nonneg h1_δ₁.le h12_pos.le]
    exact mul_nonneg h1_δ₂.le (sub_nonneg.mpr hmul)
  rcases eq_or_lt_of_le hR₂_nn with hR₂0 | hR₂_pos
  · have hcorner : dnCaseBCorner δ₁ δ₂ ε₂ = (1 - δ₁, (0 : ℝ)) :=
      Prod.ext hR₁_eq hR₂0.symm
    rw [hcorner]
    exact operationalCapacityNoCSITBlind_subset_oneSidedBlind δ₁ δ₂ 0 ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1
      (bec_rx1_corner_mem_operationalCapacityNoCSITBlind δ₁ δ₂ 0 ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1)
  · rw [operationalCapacityOneSidedDelayedCSITBlind_def]
    let τ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
    have hτ_lim : Filter.Tendsto τ Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      refine ⟨Nat.ceil (1 / ε), fun k hk ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hk_pos), div_lt_iff₀ hk_pos]
      have h1 : 1 / ε ≤ (k : ℝ) := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hk)
      have h2 : 1 ≤ ε * (k : ℝ) := by have := (div_le_iff₀ hε).mp h1; linarith
      nlinarith
    have hseq_lim : Filter.Tendsto (fun k : ℕ ↦ ((1 - τ k) * R₁, (1 - 2 * τ k) * R₂))
        Filter.atTop (nhds (dnCaseBCorner δ₁ δ₂ ε₂)) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 - τ k) * R₁) Filter.atTop (nhds R₁) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hτ_lim).mul
          (tendsto_const_nhds (x := R₁))
      have h2 : Filter.Tendsto (fun k : ℕ ↦ (1 - 2 * τ k) * R₂) Filter.atTop (nhds R₂) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hτ_lim)).mul (tendsto_const_nhds (x := R₂))
      exact h1.prodMk_nhds h2
    refine mem_closure_of_tendsto hseq_lim (Filter.Eventually.of_forall fun k ↦ ?_)
    have hτ0 : 0 < τ k := by dsimp [τ]; positivity
    have hτ_lt : τ k < 1 / 3 := by
      dsimp [τ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    let t := τ k
    let r₁ := (1 - t) * R₁
    let r₂ := (1 - 2 * t) * R₂
    let η := min (t / 2) (t * R₂ / (2 * (1 - δ₂)))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos (mul_pos hτ0 hR₂_pos) (by linarith))
    have hη_le1 : η ≤ t / 2 := min_le_left _ _
    have hη_le2 : η * (1 - δ₂) ≤ t * R₂ / 2 := by
      calc
        η * (1 - δ₂) ≤ (t * R₂ / (2 * (1 - δ₂))) * (1 - δ₂) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) h1_δ₂.le
        _ = t * R₂ / 2 := by field_simp [h1_δ₂.ne']
    let αlow := 1 - t - η
    have hαlow0 : 0 ≤ αlow := by dsimp [αlow]; linarith
    have hαlow1 : αlow ≤ 1 := by dsimp [αlow]; linarith
    have hr₁0 : 0 ≤ r₁ := mul_nonneg (by linarith) (by rw [hR₁_eq]; exact h1_δ₁.le)
    have hr₁1 : r₁ ≤ 1 := by dsimp [r₁]; rw [hR₁_eq]; nlinarith
    have hr₂0 : 0 ≤ r₂ := mul_nonneg (by linarith) hR₂_pos.le
    let γ := min (min (t * (1 - δ₁) / 2) (η * (1 - δ₁) / 4)) (t * R₂ / 12)
    have hγ : 0 < γ :=
      lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hγ1 : γ ≤ t * (1 - δ₁) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hγ2 : γ ≤ η * (1 - δ₁) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hγ3 : γ ≤ t * R₂ / 12 := min_le_right _ _
    let q : ℝ := (1 - δ₂) / (1 - δ₁ * δ₂)
    have hR₂_eq : R₂ = (1 - δ₂) - ε₂ * q * (1 - δ₁) := by
      dsimp [R₂, q]; rw [dnCaseBCorner_def]; field_simp [h12_pos.ne']
    let N₀ : ℕ := Nat.ceil (2 / γ) + 1
    let m₁ : ℕ → ℕ := fun n ↦ Nat.floor (r₁ * (n : ℝ))
    let m₂ : ℕ → ℕ := fun n ↦ Nat.floor (r₂ * (n : ℝ))
    let d : ℕ → ℕ := fun n ↦ Nat.floor (γ * (n : ℝ))
    have hex : ∀ n : ℕ, N₀ ≤ n →
        ∃ G : Fin n → Fin (m₂ n) → ZMod 2,
          rx1AvgErrorProb
              (dnCaseBEnc n (m₁ n) (m₂ n) G).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder
              (dnCaseBDec n (m₁ n) (m₂ n) G).toDelayedCSITBlockDecoder
              δ₁ δ₂ 0 ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1 ≤
            (1 / 2 : ℝ) ^ d n + 2 * ((2 / γ ^ 2) / (n : ℝ)) ∧
          rx2AvgErrorProb
              (dnCaseBEnc n (m₁ n) (m₂ n) G).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder
              (dnCaseBDec n (m₁ n) (m₂ n) G).toDelayedCSITBlockDecoder
              δ₁ δ₂ 0 ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1 ≤
            (1 / 2 : ℝ) ^ d n + 2 * ((2 / γ ^ 2) / (n : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have h2_le_γn : 2 ≤ γ * (n : ℝ) := by
        have hceil := (Nat.le_ceil (2 / γ)).trans (Nat.cast_le.mpr (Nat.le_of_succ_le hn))
        have := (div_le_iff₀ hγ).mp hceil; linarith
      let Tlow := Nat.floor (αlow * (n : ℝ))
      have hTlow_le_n : Tlow ≤ n :=
        Nat.floor_le_of_le (mul_le_of_le_one_left hn_pos.le hαlow1)
      have hTlow_le : (Tlow : ℝ) ≤ αlow * (n : ℝ) := Nat.floor_le (mul_nonneg hαlow0 hn_pos.le)
      have hTlow_ge : αlow * (n : ℝ) - 1 ≤ (Tlow : ℝ) := (Nat.sub_one_lt_floor _).le
      have hm₁_le_n : m₁ n ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left hn_pos.le hr₁1)
      have hm₁_le : (m₁ n : ℝ) ≤ r₁ * (n : ℝ) := Nat.floor_le (mul_nonneg hr₁0 hn_pos.le)
      have hm₁_ge : r₁ * (n : ℝ) - 1 < (m₁ n : ℝ) := Nat.sub_one_lt_floor _
      have hm₂_le : (m₂ n : ℝ) ≤ r₂ * (n : ℝ) := Nat.floor_le (mul_nonneg hr₂0 hn_pos.le)
      have hd_le : (d n : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (mul_nonneg hγ.le hn_pos.le)
      let Ilow : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.1 < Tlow
      have hIlow_card : Ilow.card = Tlow := dnCardFilterLtEq hTlow_le_n
      let P0 (g : GlobalStateCache n (m₁ n) (m₂ n)) : Prop := g.e₁ = fun _ ↦ true
      let P1 (g : GlobalStateCache n (m₁ n) (m₂ n)) : Prop :=
        (n : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤ (cachedBitCount g.s₁ : ℝ)
      let P2 (g : GlobalStateCache n (m₁ n) (m₂ n)) : Prop :=
        ((Ilow.filter fun u ↦ g.s₁ u = true).card : ℝ) ≤ (Tlow : ℝ) * (1 - δ₁) + γ * (n : ℝ)
      let P3 (g : GlobalStateCache n (m₁ n) (m₂ n)) : Prop :=
        (Tlow : ℝ) * (1 - δ₂) - γ * (n : ℝ) ≤ ((Ilow.filter fun u ↦ g.s₂ u = true).card : ℝ)
      let P4 (g : GlobalStateCache n (m₁ n) (m₂ n)) : Prop :=
        ((Finset.univ.filter fun j : Fin (m₁ n) ↦
            g.e₂ j = false ∧
              ∃ u : Fin n, arqStepIndex g.s₁ u = j.1 ∧ g.s₂ u = true).card : ℝ) ≤
          ε₂ * q * (m₁ n : ℝ) + 2 * γ * (n : ℝ) + 1
      let good (g : GlobalStateCache n (m₁ n) (m₂ n)) : Prop :=
        (P0 g ∧ P1 g) ∧ ((P2 g ∧ P3 g) ∧ P4 g)
      refine exists_code_of_typical_ensemble_bound
        (fun G ↦ (dnCaseBEnc n (m₁ n) (m₂ n) G).toDelayedCSITBlindEncoder
          |>.toDelayedCSITNonBlindEncoder)
        (fun G ↦ (dnCaseBDec n (m₁ n) (m₂ n) G).toDelayedCSITBlockDecoder)
        δ₁ δ₂ 0 ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1
        good (by positivity) ?_ ?_
      · intro w₁ w₂ g ⟨⟨hp0, hp1⟩, ⟨⟨hp2, hp3⟩, hp4⟩⟩
        have hγn1 : γ * (n : ℝ) ≤ (t * (1 - δ₁) / 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hγ1 hn_pos.le
        have hγn2 : γ * (n : ℝ) ≤ (η * (1 - δ₁) / 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hγ2 hn_pos.le
        have hγn3 : γ * (n : ℝ) ≤ (t * R₂ / 12) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hγ3 hn_pos.le
        have hr₁_eq : r₁ * (n : ℝ) = (n : ℝ) * (1 - δ₁) - t * (1 - δ₁) * (n : ℝ) := by
          dsimp [r₁]; rw [hR₁_eq]; ring
        have hm₁_ok : m₁ n ≤ cachedBitCount g.s₁ := by
          have hreal : (m₁ n : ℝ) ≤ (cachedBitCount g.s₁ : ℝ) := by
            have hcmp : r₁ * (n : ℝ) ≤ (n : ℝ) * (1 - δ₁) - γ * (n : ℝ) := by linarith
            linarith [hm₁_le, hcmp, (hp1 : (n : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤ _)]
          exact_mod_cast hreal
        have hlt_s1 : (Ilow.filter fun u ↦ g.s₁ u = true).card < m₁ n := by
          have hTlow_mul : (Tlow : ℝ) * (1 - δ₁) ≤ αlow * (n : ℝ) * (1 - δ₁) :=
            mul_le_mul_of_nonneg_right hTlow_le h1_δ₁.le
          have hα_eq : αlow * (n : ℝ) * (1 - δ₁) =
              r₁ * (n : ℝ) - η * (1 - δ₁) * (n : ℝ) := by
            dsimp [αlow, r₁]; rw [hR₁_eq]; ring
          have hreal : ((Ilow.filter fun u ↦ g.s₁ u = true).card : ℝ) < (m₁ n : ℝ) := by
            have hp2' : ((Ilow.filter fun u ↦ g.s₁ u = true).card : ℝ) ≤
                (Tlow : ℝ) * (1 - δ₁) + γ * (n : ℝ) := hp2
            linarith
          exact_mod_cast hreal
        have hs2_ge : ((Ilow.filter fun u ↦ g.s₂ u = true).card : ℝ) ≤
            ((Finset.univ.filter fun u : Fin n ↦
              arqStepIndex g.s₁ u < m₁ n ∧ g.s₂ u = true).card : ℝ) := by
          exact_mod_cast dnCardFilterS2LeOfLtBound g.s₁ g.s₂ hlt_s1
        have hpart : (cachedBitCount (arqAlignedActive g.s₁ g.s₂ g.e₂) : ℝ) +
            ((Finset.univ.filter fun j : Fin (m₁ n) ↦
              g.e₂ j = false ∧
                ∃ u : Fin n, arqStepIndex g.s₁ u = j.1 ∧ g.s₂ u = true).card : ℝ) =
            ((Finset.univ.filter fun u : Fin n ↦
              arqStepIndex g.s₁ u < m₁ n ∧ g.s₂ u = true).card : ℝ) := by
          exact_mod_cast cachedBitCount_arqAlignedActive_add g.s₁ g.s₂ g.e₂
        have hq0 : 0 ≤ q := div_nonneg h1_δ₂.le h12_pos.le
        have hbal : (m₂ n : ℝ) + (d n : ℝ) ≤
            (cachedBitCount (arqAlignedActive g.s₁ g.s₂ g.e₂) : ℝ) := by
          have hm1_mul : ε₂ * q * (m₁ n : ℝ) ≤ ε₂ * q * ((1 - t) * (1 - δ₁) * (n : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hm₁_le (mul_nonneg hε₂0 hq0)
            simpa [r₁, hR₁_eq, mul_assoc] using this
          have hmain : αlow * (1 - δ₂) - ε₂ * q * ((1 - t) * (1 - δ₁)) - r₂ ≥ t * R₂ / 2 := by
            have h1 : αlow * (1 - δ₂) = (1 - t) * (1 - δ₂) - η * (1 - δ₂) := by
              dsimp [αlow]; ring
            have h2 : (1 - t) * ((1 - δ₂) - ε₂ * q * (1 - δ₁)) = (1 - t) * R₂ := by
              rw [← hR₂_eq]
            have h3 : r₂ = (1 - 2 * t) * R₂ := rfl
            linarith [h1, h2, h3, hη_le2]
          have hmain_n : (t * R₂ / 2) * (n : ℝ) ≤
              (αlow * (1 - δ₂) - ε₂ * q * ((1 - t) * (1 - δ₁)) - r₂) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hmain hn_pos.le
          have hTlow_mul2 : (αlow * (n : ℝ) - 1) * (1 - δ₂) ≤ (Tlow : ℝ) * (1 - δ₂) :=
            mul_le_mul_of_nonneg_right hTlow_ge h1_δ₂.le
          have hδ₂_le1 : 1 - δ₂ ≤ 1 := by linarith
          have hp3' : (Tlow : ℝ) * (1 - δ₂) - γ * (n : ℝ) ≤
              ((Ilow.filter fun u ↦ g.s₂ u = true).card : ℝ) := hp3
          have hp4' : ((Finset.univ.filter fun j : Fin (m₁ n) ↦
                g.e₂ j = false ∧
                  ∃ u : Fin n, arqStepIndex g.s₁ u = j.1 ∧ g.s₂ u = true).card : ℝ) ≤
              ε₂ * q * (m₁ n : ℝ) + 2 * γ * (n : ℝ) + 1 := hp4
          linarith
        exact dnCaseB_ensemble_error_le w₁ w₂ g hp0 hm₁_ok (by exact_mod_cast hbal)
      · let PG := globalStateCachePMF n (m₁ n) (m₂ n) δ₁ δ₂ 0 ε₂
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1
        have hB_card (K : ℕ) (hK : K ≤ n) :
            (K : ℝ) / (4 * (γ * (n : ℝ)) ^ 2) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
          refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (by positivity)).trans_eq ?_
          field_simp [hn_pos.ne', hγ.ne']
        have ht0 : ∑ g : GlobalStateCache n (m₁ n) (m₂ n),
            (if P0 g then 0 else (PG g).toReal) ≤ 0 :=
          (sum_bad_e1_ne_true_zero hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₂0 hε₂1).le
        have ht1 : ∑ g : GlobalStateCache n (m₁ n) (m₂ n),
            (if P1 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
          have hc := globalStateCachePMF_s1_s2_chebyshev (n := n) (m₁ := m₁ n) (m₂ := m₂ n)
            hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1 Finset.univ
            (fun b₁ _ ↦ b₁) (mul_pos hγ hn_pos)
          have hq1 : (∑ b₁ : Bool, ∑ b₂ : Bool,
              (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
                (if b₁ then (1 : ℝ) else 0)) = 1 - δ₁ := by simp; ring
          rw [hq1] at hc
          simp only [Finset.card_univ, Fintype.card_fin, ← cachedBitCount_def] at hc
          refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
            P1 _ _ (fun g hg ↦ ?_) (hc.trans (hB_card n le_rfl))
          rw [abs_sub_comm]; dsimp [P1] at hg
          exact (by linarith : γ * (n : ℝ) ≤ (n : ℝ) * (1 - δ₁) - _).trans (le_abs_self _)
        have ht2 : ∑ g : GlobalStateCache n (m₁ n) (m₂ n),
            (if P2 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
          have hc := globalStateCachePMF_s1_s2_chebyshev (n := n) (m₁ := m₁ n) (m₂ := m₂ n)
            hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1 Ilow
            (fun b₁ _ ↦ b₁) (mul_pos hγ hn_pos)
          have hq1 : (∑ b₁ : Bool, ∑ b₂ : Bool,
              (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
                (if b₁ then (1 : ℝ) else 0)) = 1 - δ₁ := by simp; ring
          rw [hq1, hIlow_card] at hc
          refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
            P2 _ _ (fun g hg ↦ ?_) (hc.trans (hB_card Tlow hTlow_le_n))
          dsimp [P2] at hg
          exact (by linarith : γ * (n : ℝ) ≤ _ - (Tlow : ℝ) * (1 - δ₁)).trans (le_abs_self _)
        have ht3 : ∑ g : GlobalStateCache n (m₁ n) (m₂ n),
            (if P3 g then 0 else (PG g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
          have hc := globalStateCachePMF_s1_s2_chebyshev (n := n) (m₁ := m₁ n) (m₂ := m₂ n)
            hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1 Ilow
            (fun _ b₂ ↦ b₂) (mul_pos hγ hn_pos)
          have hq2 : (∑ b₁ : Bool, ∑ b₂ : Bool,
              (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
                (if b₂ then (1 : ℝ) else 0)) = 1 - δ₂ := by simp; ring
          rw [hq2, hIlow_card] at hc
          refine dnSumBadLeOfAbsDev (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
            P3 _ _ (fun g hg ↦ ?_) (hc.trans (hB_card Tlow hTlow_le_n))
          rw [abs_sub_comm]; dsimp [P3] at hg
          exact (by linarith : γ * (n : ℝ) ≤ (Tlow : ℝ) * (1 - δ₂) - _).trans (le_abs_self _)
        have ht4 : ∑ g : GlobalStateCache n (m₁ n) (m₂ n),
            (if P4 g then 0 else (PG g).toReal) ≤ (5 / (4 * γ ^ 2)) / (n : ℝ) := by
          have hrewrite : ∑ g : GlobalStateCache n (m₁ n) (m₂ n),
              (if P4 g then 0 else (PG g).toReal) ≤
              ∑ g : GlobalStateCache n (m₁ n) (m₂ n), (PG g).toReal *
                (if ε₂ * q * (m₁ n : ℝ) + γ * (n : ℝ) + γ * (n : ℝ) + 1 ≤
                    ((Finset.univ.filter fun j : Fin (m₁ n) ↦
                      g.e₂ j = false ∧
                        ∃ u : Fin n, arqStepIndex g.s₁ u = j.1 ∧ g.s₂ u = true).card : ℝ)
                  then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun g _ ↦ ?_
            by_cases hp : P4 g
            · simp only [hp, ↓reduceIte]
              split_ifs <;> simp [ENNReal.toReal_nonneg]
            · dsimp [P4] at hp
              have hge : ε₂ * q * (m₁ n : ℝ) + γ * (n : ℝ) + γ * (n : ℝ) + 1 ≤
                  ((Finset.univ.filter fun j : Fin (m₁ n) ↦
                    g.e₂ j = false ∧
                      ∃ u : Fin n, arqStepIndex g.s₁ u = j.1 ∧ g.s₂ u = true).card : ℝ) := by
                linarith
              simp [P4, hp, hge]
          refine hrewrite.trans ?_
          rw [sum_globalStateCachePMF_eq (F := fun s₁ s₂ _ e₂ ↦
            if ε₂ * q * (m₁ n : ℝ) + γ * (n : ℝ) + γ * (n : ℝ) + 1 ≤
                ((Finset.univ.filter fun j : Fin (m₁ n) ↦
                  e₂ j = false ∧
                    ∃ u : Fin n, arqStepIndex s₁ u = j.1 ∧ s₂ u = true).card : ℝ)
              then (1 : ℝ) else 0)]
          simp_rw [← Finset.sum_mul,
            (iidBernoulliPMF (m₂ n) 0 le_rfl (by norm_num)).sum_toReal_eq_one, one_mul]
          refine (arq_uncached_hit_excursions_tail hδ₁0 hδ₁1 hδ₂0 hδ₂1.le hε₂0 hε₂1
            (mul_pos hγ hn_pos) (mul_pos hγ hn_pos)).trans ?_
          have h2 : (n : ℝ) / (γ * (n : ℝ)) ^ 2 = (1 / γ ^ 2) / (n : ℝ) := by
            field_simp [hn_pos.ne', hγ.ne']
          have hsum4 : (1 / (4 * γ ^ 2)) / (n : ℝ) + (1 / γ ^ 2) / (n : ℝ) =
              (5 / (4 * γ ^ 2)) / (n : ℝ) := by
            field_simp [hn_pos.ne', hγ.ne']; ring
          linarith [hB_card (m₁ n) hm₁_le_n, h2, hsum4]
        have htot : ∑ g : GlobalStateCache n (m₁ n) (m₂ n),
            (if good g then 0 else (PG g).toReal) ≤
            (∑ g, if P0 g then 0 else (PG g).toReal) +
            (∑ g, if P1 g then 0 else (PG g).toReal) +
            (∑ g, if P2 g then 0 else (PG g).toReal) +
            (∑ g, if P3 g then 0 else (PG g).toReal) +
            (∑ g, if P4 g then 0 else (PG g).toReal) := by
          linarith [dnSumIteNotAndLe (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
              (fun g ↦ P0 g ∧ P1 g) (fun g ↦ (P2 g ∧ P3 g) ∧ P4 g),
            dnSumIteNotAndLe (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg) P0 P1,
            dnSumIteNotAndLe (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
              (fun g ↦ P2 g ∧ P3 g) P4,
            dnSumIteNotAndLe (fun g ↦ (PG g).toReal) (fun _ ↦ ENNReal.toReal_nonneg) P2 P3]
        refine htot.trans ?_
        have hsum_eq : (1 / (4 * γ ^ 2)) / (n : ℝ) + (1 / (4 * γ ^ 2)) / (n : ℝ) +
            (1 / (4 * γ ^ 2)) / (n : ℝ) + (5 / (4 * γ ^ 2)) / (n : ℝ) = (2 / γ ^ 2) / (n : ℝ) := by
          field_simp [hn_pos.ne', hγ.ne']; ring
        linarith
    let Gsel (n : ℕ) : Fin n → Fin (m₂ n) → ZMod 2 :=
      if hn : N₀ ≤ n then Classical.choose (hex n hn) else 0
    have herr_lim : Filter.Tendsto
        (fun n : ℕ ↦ (1 / 2 : ℝ) ^ d n + 2 * ((2 / γ ^ 2) / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa [d] using (tendsto_pow_half_floor_atTop hγ).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_const_div_nat_atTop (2 / γ ^ 2)))
    refine ⟨m₁, m₂, fun n ↦ dnCaseBEnc n (m₁ n) (m₂ n) (Gsel n),
      fun n ↦ dnCaseBDec n (m₁ n) (m₂ n) (Gsel n),
      tendsto_floor_mul_div_atTop hr₁0, tendsto_floor_mul_div_atTop hr₂0, ?_, ?_⟩
    · refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ rx1AvgErrorProb_nonneg _ _
          δ₁ δ₂ 0 ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1)
        (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ by
          simpa [Gsel, hn] using (Classical.choose_spec (hex n hn)).1⟩) herr_lim
    · refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ rx2AvgErrorProb_nonneg _ _
          δ₁ δ₂ 0 ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1)
        (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ by
          simpa [Gsel, hn] using (Classical.choose_spec (hex n hn)).2⟩) herr_lim

/-- **Operational achievability of the full delayed-CSIT capacity region in Case B**
($\epsilon_1 = 0$) under one-sided blind delayed CSIT `operationalCapacityOneSidedDelayedCSITBlind`
(`\label{THM:Capacity_Out_BIC_Delayed}`, Case B). -/
theorem delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITBlind_of_eps1_zero
    {δ₁ δ₂ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    delayedCSITOuterRegion δ₁ δ₂ 0 ε₂ ⊆
      operationalCapacityOneSidedDelayedCSITBlind δ₁ δ₂ 0 ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1 := by
  have hsub := operationalCapacityNoCSITBlind_subset_oneSidedBlind δ₁ δ₂ 0 ε₂
    hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1
  refine delayedCSITOuterRegion_subset_of_convex
    (convex_operationalCapacityOneSidedDelayedCSITBlind δ₁ δ₂ 0 ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1)
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 le_rfl (by norm_num) hε₂0 hε₂1
    (hsub (zero_mem_operationalCapacityNoCSITBlind δ₁ δ₂ 0 ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1))
    (hsub (bec_rx1_corner_mem_operationalCapacityNoCSITBlind δ₁ δ₂ 0 ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1))
    (hsub (bec_rx2_corner_mem_operationalCapacityNoCSITBlind δ₁ δ₂ 0 ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1))
    (fun _ ↦ by
      rw [delayedCSITCorner_eps1_zero]
      exact dnCaseBCorner_mem_operationalCapacityOneSidedDelayedCSITBlind
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₂0 hε₂1)

/-- **Case B operational achievability under one-sided semi-blind delayed CSIT**
(`operationalCapacityOneSidedDelayedCSITSemiBlind`). -/
theorem delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITSemiBlind_of_eps1_zero
    {δ₁ δ₂ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    delayedCSITOuterRegion δ₁ δ₂ 0 ε₂ ⊆
      operationalCapacityOneSidedDelayedCSITSemiBlind δ₁ δ₂ 0 ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1 :=
  (delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITBlind_of_eps1_zero
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₂0 hε₂1).trans
    (operationalCapacityOneSidedBlind_subset_oneSidedSemiBlind δ₁ δ₂ 0 ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1)

/-- **Case B operational achievability under global semi-blind delayed CSIT**
(`operationalCapacityDelayedCSITSemiBlindRx2`). -/
theorem delayedCSITOuterRegion_subset_operationalCapacityDelayedCSITSemiBlindRx2_of_eps1_zero
    {δ₁ δ₂ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    delayedCSITOuterRegion δ₁ δ₂ 0 ε₂ ⊆
      operationalCapacityDelayedCSITSemiBlindRx2 δ₁ δ₂ 0 ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1 :=
  (delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITSemiBlind_of_eps1_zero
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₂0 hε₂1).trans
    (operationalCapacityOneSidedSemiBlind_subset_delayedSemiBlindRx2 δ₁ δ₂ 0 ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl (by norm_num) hε₂0 hε₂1)

end CaseBProtocol

end Papers.arxiv_2105_00323

end

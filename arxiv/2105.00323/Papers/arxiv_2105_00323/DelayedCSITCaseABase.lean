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
public import Papers.arxiv_2105_00323.NoCSITCapacity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blind Delayed-CSIT Helpers, Concentration Bounds, and Phase I Combinatorics

This module provides the foundational lemmas and Phase I causal ARQ combinatorics used in the
symmetric blind delayed-CSIT (DD) achievability proof of Alireza Vahid, Shih-Chun Lin, I-Hsiang
Wang, and Yi-Chun Lai, *"Content Delivery over Broadcast Erasure Channels with Distributed Random
Cache"* (`arXiv:2105.00323v1`), proved under standard Lean axioms:

1. `operationalCapacityNoCSITBlind_subset_delayedCSITBlind`: inclusion of no-CSIT blind capacity
   into global delayed-CSIT blind capacity.
2. Finite-horizon slicing (`sliceState`, `orState`, `phaseIOfPrefix`), Chebyshev slice and mask
   concentration bounds (`tail_slice_both_cached_lower`), and ensemble averaging helpers
   (`ddErrBound`, `isAchievableDelayedCSITBlind_of_eventually_bound`, `ddSym_param_facts`).
3. Phase I causal ARQ combinatorics (`ddMask`, `rx1Mask`, `rx2Mask`, `rxMask_cov`, `phaseIRecover`,
   `phaseIRecover_eq_cachedMsg`, `phaseIGood`, `phaseIGood_tail_le`, `phaseIGood_bounds`).

## Source correspondence

`main.tex`: `\label{THM:Capacity_Out_BIC_Delayed}` (Case A),
`\label{Section:Achievability_BIC_DDSymmetric}` (lines 747–869), `\label{Eq:knownatother}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal

/-! ### 1. No-CSIT blind inclusion, slicing, concentration, and averaging helpers -/

section InclusionAndHelpers

/-- Any rate pair achievable blindly without CSIT is achievable blindly with delayed CSIT. -/
theorem operationalCapacityNoCSITBlind_subset_delayedCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityDelayedCSITBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  rw [operationalCapacityNoCSITBlind_def, operationalCapacityDelayedCSITBlind_def]
  refine closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toOneSidedDelayedCSITBlindEncoder.toDelayedCSITBlindEncoder,
      fun n ↦ (dec n).toDelayedCSITBlockDecoder, hR₁, hR₂, ?_, ?_⟩
  · convert herr₁ using 2 with n
    exact rx1AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun _ _ _ ↦ by simp
  · convert herr₂ using 2 with n
    exact rx2AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun _ _ _ ↦ by simp

/-- Contiguous slice of length `T` starting at `offset` from a channel-state sequence. -/
def sliceState {n : ℕ} (offset T : ℕ) (h : offset + T ≤ n) (s : Fin n → Bool) :
    Fin T → Bool :=
  fun u ↦ s ⟨offset + u.1, by omega⟩

lemma sliceState_def {n : ℕ} (offset T : ℕ) (h : offset + T ≤ n) (s : Fin n → Bool) :
    sliceState offset T h s = fun u ↦ s ⟨offset + u.1, by omega⟩ := by rfl

@[simp, grind =]
theorem sliceState_apply {n : ℕ} (offset T : ℕ) (h : offset + T ≤ n) (s : Fin n → Bool)
    (u : Fin T) :
    sliceState offset T h s u = s ⟨offset + u.1, by omega⟩ := by rfl

/-- Pointwise Boolean disjunction of two channel-state sequences. -/
def orState {T : ℕ} (s₁ s₂ : Fin T → Bool) : Fin T → Bool :=
  fun u ↦ s₁ u || s₂ u

lemma orState_def {T : ℕ} (s₁ s₂ : Fin T → Bool) :
    orState s₁ s₂ = fun u ↦ s₁ u || s₂ u := by rfl

@[simp, grind =]
theorem orState_apply {T : ℕ} (s₁ s₂ : Fin T → Bool) (u : Fin T) :
    orState s₁ s₂ u = (s₁ u || s₂ u) := by rfl

/-- Extract the Phase I channel-state prefix of length `T₁` from a causal prefix at slot `t ≥ T₁`.
-/
def phaseIOfPrefix {n T₁ : ℕ} {t : Fin n} (ht : T₁ ≤ t.1)
    (sp : {ℓ : Fin n // ℓ < t} → Bool) : Fin T₁ → Bool :=
  fun u ↦ sp ⟨⟨0 + u.1, by omega⟩, Fin.mk_lt_mk.mpr (by omega)⟩

lemma phaseIOfPrefix_def {n T₁ : ℕ} {t : Fin n} (ht : T₁ ≤ t.1)
    (sp : {ℓ : Fin n // ℓ < t} → Bool) :
    phaseIOfPrefix ht sp = fun u ↦ sp ⟨⟨0 + u.1, by omega⟩, Fin.mk_lt_mk.mpr (by omega)⟩ := by
  rfl

@[simp, grind =]
theorem phaseIOfPrefix_apply {n T₁ : ℕ} {t : Fin n} (ht : T₁ ≤ t.1)
    (sp : {ℓ : Fin n // ℓ < t} → Bool) (u : Fin T₁) :
    phaseIOfPrefix ht sp u = sp ⟨⟨0 + u.1, by omega⟩, Fin.mk_lt_mk.mpr (by omega)⟩ := by rfl

theorem phaseIOfPrefix_statePrefix {n T₁ : ℕ} (hT₁ : 0 + T₁ ≤ n) {t : Fin n}
    (ht : T₁ ≤ t.1) (s : Fin n → Bool) :
    phaseIOfPrefix ht (statePrefix s t) = sliceState 0 T₁ hT₁ s := by
  ext u; simp [phaseIOfPrefix_apply, sliceState_apply, statePrefix_apply]

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), (hasSum_fintype p).unique p.2,
    ENNReal.toReal_one]

theorem one_le_mul_of_ceil_lt {γ : ℝ} (hγ : 0 < γ) {n : ℕ}
    (hn : Nat.ceil (1 / γ) + 1 ≤ n) : 1 ≤ γ * (n : ℝ) := by
  have := (div_le_iff₀ hγ).mp
    ((Nat.le_ceil (1 / γ)).trans (Nat.cast_le.mpr (Nat.le_of_succ_le hn)))
  linarith

theorem sum_ite_not_and_le {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    {P₁ P₂ : Ω → Prop} [DecidablePred P₁] [DecidablePred P₂]
    [DecidablePred fun ω ↦ P₁ ω ∧ P₂ ω] {B₁ B₂ : ℝ}
    (h1 : ∑ ω : Ω, (if P₁ ω then 0 else w ω) ≤ B₁)
    (h2 : ∑ ω : Ω, (if P₂ ω then 0 else w ω) ≤ B₂) :
    ∑ ω : Ω, (if P₁ ω ∧ P₂ ω then 0 else w ω) ≤ B₁ + B₂ := by
  have hle : ∑ ω : Ω, (if P₁ ω ∧ P₂ ω then 0 else w ω) ≤
      (∑ ω : Ω, if P₁ ω then 0 else w ω) + (∑ ω : Ω, if P₂ ω then 0 else w ω) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ω _ ↦ by
      by_cases hp1 : P₁ ω <;> by_cases hp2 : P₂ ω <;> simp [hp1, hp2, hw ω]
  linarith

private lemma sum_bad_le_of_abs_dev {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (good : Ω → Prop) [DecidablePred good] (X μ : Ω → ℝ) {Δ B : ℝ}
    (himp : ∀ ω, ¬good ω → Δ ≤ |X ω - μ ω|)
    (hcheb : ∑ ω : Ω, (if Δ ≤ |X ω - μ ω| then w ω else 0) ≤ B) :
    ∑ ω : Ω, (if good ω then 0 else w ω) ≤ B := by
  refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans hcheb
  by_cases hg : good ω
  · simp only [hg, ↓reduceIte]; split_ifs <;> [exact hw ω; exact le_rfl]
  · simp only [hg, ↓reduceIte, himp ω hg]; exact le_rfl

private lemma card_div_four_mul_sq_le {K n : ℕ} {γ : ℝ} (hK : K ≤ n) (hn : 1 ≤ n)
    (hγ : 0 < γ) : (K : ℝ) / (4 * (γ * (n : ℝ)) ^ 2) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (by positivity)).trans_eq ?_
  field_simp [hn_pos.ne', hγ.ne']

private lemma tail_slice_pred_bounds {n m offset T : ℕ} {δ ε γ : ℝ} (q : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : offset + T ≤ n) (hn : 1 ≤ n) (hγ : 0 < γ) (pred : Bool → Bool → Bool)
    (hq : (∑ b₁ : Bool, ∑ b₂ : Bool, (if b₁ then 1 - δ else δ) *
      (if b₂ then 1 - δ else δ) * (if pred b₁ b₂ then (1 : ℝ) else 0)) = q) :
    (∑ g : GlobalStateCache n m m,
      (if ((Finset.univ.filter fun u : Fin T ↦
            pred (sliceState offset T h g.s₁ u) (sliceState offset T h g.s₂ u) = true).card : ℝ) ≤
          (T : ℝ) * q + γ * (n : ℝ) then 0
        else (globalStateCachePMF n m m δ δ ε ε hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 g).toReal) ≤
      (1 / (4 * γ ^ 2)) / (n : ℝ)) ∧
    (∑ g : GlobalStateCache n m m,
      (if (T : ℝ) * q - γ * (n : ℝ) ≤
          ((Finset.univ.filter fun u : Fin T ↦
            pred (sliceState offset T h g.s₁ u) (sliceState offset T h g.s₂ u) = true).card : ℝ)
        then 0
        else (globalStateCachePMF n m m δ δ ε ε hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 g).toReal) ≤
      (1 / (4 * γ ^ 2)) / (n : ℝ)) := by
  classical
  let f : Fin T → Fin n := fun u ↦ ⟨offset + u.1, by omega⟩
  have hfinj : Function.Injective f := fun _ _ heq ↦
    Fin.ext (by have := congrArg Fin.val heq; dsimp [f] at this; omega)
  let I : Finset (Fin n) := Finset.univ.image f
  have hIcard : I.card = T := by rw [Finset.card_image_of_injective _ hfinj]; simp
  have hfilt (g : GlobalStateCache n m m) :
      (I.filter fun t ↦ pred (g.s₁ t) (g.s₂ t) = true).card =
        (Finset.univ.filter fun u : Fin T ↦
          pred (sliceState offset T h g.s₁ u) (sliceState offset T h g.s₂ u) = true).card :=
    (Finset.card_bij (fun u _ ↦ f u)
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Finset.mem_image] at hu ⊢
        refine ⟨⟨u, rfl⟩, ?_⟩
        dsimp only [f]; simpa [sliceState_apply] using hu)
      (fun _ _ _ _ heq ↦ hfinj heq)
      (fun t ht ↦ by
        simp only [Finset.mem_filter, I, Finset.mem_image, Finset.mem_univ, true_and] at ht
        obtain ⟨⟨u, rfl⟩, hp⟩ := ht
        dsimp only [f] at hp
        exact ⟨u, by simpa [Finset.mem_filter, Finset.mem_univ, true_and,
          sliceState_apply] using hp, rfl⟩)).symm
  have hcheb := globalStateCachePMF_s1_s2_chebyshev (n := n) (m₁ := m) (m₂ := m)
    hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 I pred (mul_pos hγ (Nat.cast_pos.mpr hn))
  rw [hq, hIcard] at hcheb; simp_rw [hfilt] at hcheb
  have hcb := hcheb.trans (card_div_four_mul_sq_le (by omega) hn hγ)
  exact ⟨sum_bad_le_of_abs_dev _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ _
      (fun _ _ ↦ (by linarith : γ * (n : ℝ) ≤ _ - (T : ℝ) * q).trans (le_abs_self _)) hcb,
    sum_bad_le_of_abs_dev _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ _ (fun _ _ ↦ by
      rw [abs_sub_comm]; exact (by linarith : γ * (n : ℝ) ≤ (T : ℝ) * q - _).trans (le_abs_self _))
      hcb⟩

/-- Typicality event for a channel-state slice of length `T`: both receivers see at least
`T * (1 - δ) - γ * n` non-erased slots. -/
def sliceGood {n m : ℕ} (offset T : ℕ) (h : offset + T ≤ n) (δ γ : ℝ)
    (g : GlobalStateCache n m m) : Prop :=
  (T : ℝ) * (1 - δ) - γ * (n : ℝ) ≤ (cachedBitCount (sliceState offset T h g.s₁) : ℝ) ∧
  (T : ℝ) * (1 - δ) - γ * (n : ℝ) ≤ (cachedBitCount (sliceState offset T h g.s₂) : ℝ)

lemma sliceGood_def {n m : ℕ} (offset T : ℕ) (h : offset + T ≤ n) (δ γ : ℝ)
    (g : GlobalStateCache n m m) :
    sliceGood offset T h δ γ g =
      ((T : ℝ) * (1 - δ) - γ * (n : ℝ) ≤ (cachedBitCount (sliceState offset T h g.s₁) : ℝ) ∧
      (T : ℝ) * (1 - δ) - γ * (n : ℝ) ≤ (cachedBitCount (sliceState offset T h g.s₂) : ℝ)) := by
  rfl

@[simp, grind =]
theorem sliceGood_iff {n m : ℕ} (offset T : ℕ) (h : offset + T ≤ n) (δ γ : ℝ)
    (g : GlobalStateCache n m m) :
    sliceGood offset T h δ γ g ↔
      (T : ℝ) * (1 - δ) - γ * (n : ℝ) ≤ (cachedBitCount (sliceState offset T h g.s₁) : ℝ) ∧
      (T : ℝ) * (1 - δ) - γ * (n : ℝ) ≤ (cachedBitCount (sliceState offset T h g.s₂) : ℝ) :=
  Iff.rfl

noncomputable instance instDecidableSliceGood {n m : ℕ} (offset T : ℕ) (h : offset + T ≤ n)
    (δ γ : ℝ) (g : GlobalStateCache n m m) : Decidable (sliceGood offset T h δ γ g) := by
  rw [sliceGood_def]; infer_instance

theorem tail_slice_both_cached_lower {n m offset T : ℕ} {δ ε γ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : offset + T ≤ n) (hn : 1 ≤ n) (hγ : 0 < γ) :
    ∑ g : GlobalStateCache n m m,
      (if sliceGood offset T h δ γ g then 0
        else (globalStateCachePMF n m m δ δ ε ε hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 g).toReal) ≤
      2 * ((1 / (4 * γ ^ 2)) / (n : ℝ)) := by
  have h1 := (tail_slice_pred_bounds (m := m) (1 - δ) hδ0 hδ1 hε0 hε1 h hn hγ
    (fun b₁ _ ↦ b₁) (by simp; ring)).2
  have h2 := (tail_slice_pred_bounds (m := m) (1 - δ) hδ0 hδ1 hε0 hε1 h hn hγ
    (fun _ b₂ ↦ b₂) (by simp; ring)).2
  simp_rw [← cachedBitCount_def] at h1 h2
  simp_rw [sliceGood_def]
  exact (sum_ite_not_and_le _ (fun _ ↦ ENNReal.toReal_nonneg) h1 h2).trans (by linarith)

private lemma iidBernoulliPMF_subset_false_upper {m : ℕ} {ε Δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hΔ : 0 < Δ) (I : Finset (Fin m)) :
    ∑ e : Fin m → Bool,
      (if ((I.filter fun j ↦ e j = false).card : ℝ) ≤ (I.card : ℝ) * ε + Δ then 0
        else (iidBernoulliPMF m ε hε0 hε1 e).toReal) ≤ (m : ℝ) / (4 * Δ ^ 2) := by
  have hcheb : ∑ e : Fin m → Bool,
      (if Δ ≤ |(((I.filter fun j ↦ (!e j) = true).card : ℝ) - (I.card : ℝ) * ε)| then
        (iidBernoulliPMF m ε hε0 hε1 e).toReal else 0) ≤ (I.card : ℝ) / (4 * Δ ^ 2) :=
    pmf_pairwise_bernoulli_chebyshev (iidBernoulliPMF m ε hε0 hε1) I (fun j e ↦ !e j) hΔ
      (fun j _ ↦ by
        rw [sum_iidBernoulliPMF_coord (n := m) hε0 hε1 j
          (fun b ↦ if (!b) = true then (1 : ℝ) else 0)]
        simp)
      (fun j₁ _ j₂ _ hne ↦ by
        rw [sum_iidBernoulliPMF_pair (n := m) hε0 hε1 hne
          (fun b₁ b₂ ↦ if (!b₁ && !b₂) = true then (1 : ℝ) else 0)]
        simp)
  simp_rw [show ∀ e : Fin m → Bool,
      (I.filter fun j ↦ (!e j) = true) = I.filter fun j ↦ e j = false
    from fun _ ↦ by ext j; simp] at hcheb
  refine (sum_bad_le_of_abs_dev _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ _
    (fun _ _ ↦ (by linarith : Δ ≤ _ - (I.card : ℝ) * ε).trans (le_abs_self _)) hcheb).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast I.card_le_univ.trans_eq (Fintype.card_fin m)

/-- Number of coordinates where mask `r` is `true` and cache mask `e` is `false`. -/
def uncachedOnMask {m : ℕ} (r e : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ r j = true ∧ e j = false).card

lemma uncachedOnMask_def {m : ℕ} (r e : Fin m → Bool) :
    uncachedOnMask r e = (Finset.univ.filter fun j : Fin m ↦ r j = true ∧ e j = false).card := by
  rfl

private lemma tail_mask_e_uncached_upper {n m : ℕ} {δ ε γ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hm : m ≤ n) (hn : 1 ≤ n) (hγ : 0 < γ) (isE1 : Bool)
    (mask : (Fin n → Bool) → (Fin n → Bool) → Fin m → Bool) :
    ∑ g : GlobalStateCache n m m,
      (if (uncachedOnMask (mask g.s₁ g.s₂) (if isE1 then g.e₁ else g.e₂) : ℝ) ≤
          (cachedBitCount (mask g.s₁ g.s₂) : ℝ) * ε + γ * (n : ℝ) then 0
        else (globalStateCachePMF n m m δ δ ε ε hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 g).toReal) ≤
      (1 / (4 * γ ^ 2)) / (n : ℝ) := by
  let B : ℝ := (m : ℝ) / (4 * (γ * (n : ℝ)) ^ 2)
  let ind (s₁ s₂ : Fin n → Bool) (e : Fin m → Bool) : ℝ :=
    if (uncachedOnMask (mask s₁ s₂) e : ℝ) ≤
      (cachedBitCount (mask s₁ s₂) : ℝ) * ε + γ * (n : ℝ) then 0 else 1
  let F s₁ s₂ e₁ e₂ : ℝ := ind s₁ s₂ (if isE1 then e₁ else e₂)
  rw [Finset.sum_congr rfl fun g _ ↦ show (if _ then 0 else _) =
      (globalStateCachePMF n m m δ δ ε ε hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 g).toReal *
        F g.s₁ g.s₂ g.e₁ g.e₂ by dsimp only [F, ind]; split_ifs <;> ring,
    sum_globalStateCachePMF_eq (F := F)]
  have hinner (s₁ s₂ : Fin n → Bool) :
      ∑ e₁, (iidBernoulliPMF m ε hε0 hε1 e₁).toReal *
        ∑ e₂, (iidBernoulliPMF m ε hε0 hε1 e₂).toReal * F s₁ s₂ e₁ e₂ ≤ B := by
    let I := Finset.univ.filter fun j : Fin m ↦ mask s₁ s₂ j = true
    have h1d : ∑ e, (iidBernoulliPMF m ε hε0 hε1 e).toReal * ind s₁ s₂ e ≤ B := by
      have hcard : cachedBitCount (mask s₁ s₂) = I.card := cachedBitCount_def _
      have hfilt (e : Fin m → Bool) :
          uncachedOnMask (mask s₁ s₂) e = (I.filter fun j ↦ e j = false).card :=
        congrArg Finset.card (by ext j; simp [I])
      rw [Finset.sum_congr rfl fun e _ ↦ show _ = if ((I.filter fun j ↦ e j = false).card : ℝ) ≤
          (I.card : ℝ) * ε + γ * (n : ℝ) then 0 else (iidBernoulliPMF m ε hε0 hε1 e).toReal by
        simp only [ind, hcard, hfilt]; split_ifs <;> ring]
      exact iidBernoulliPMF_subset_false_upper hε0 hε1 (mul_pos hγ (Nat.cast_pos.mpr hn)) I
    cases isE1
    · simp only [F, Bool.false_eq_true, ↓reduceIte]
      exact (Finset.sum_le_sum fun _ _ ↦
        mul_le_mul_of_nonneg_left h1d ENNReal.toReal_nonneg).trans_eq
          (by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul])
    · simp only [F, ↓reduceIte]; simp_rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
      exact h1d
  exact ((Finset.sum_le_sum fun s₁ _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s₂ _ ↦ mul_le_mul_of_nonneg_left (hinner s₁ s₂) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg).trans_eq (by
    simp_rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]; rfl)).trans
      (card_div_four_mul_sq_le hm hn hγ)

/-- Finite-blocklength error bound combining exponential code failure and Chebyshev tail terms. -/
noncomputable def ddErrBound (γ C₁ C₂ : ℝ) (n : ℕ) : ℝ :=
  C₁ * (1 / 2 : ℝ) ^ Nat.floor (γ * (n : ℝ)) + C₂ * ((1 / (4 * γ ^ 2)) / (n : ℝ))

lemma ddErrBound_def (γ C₁ C₂ : ℝ) (n : ℕ) :
    ddErrBound γ C₁ C₂ n =
      C₁ * (1 / 2 : ℝ) ^ Nat.floor (γ * (n : ℝ)) + C₂ * ((1 / (4 * γ ^ 2)) / (n : ℝ)) := by rfl

theorem isAchievableDelayedCSITBlind_of_eventually_bound {δ ε r γ C₁ C₂ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hr0 : 0 ≤ r) (hγ : 0 < γ)
    {N₀ : ℕ}
    (hex : ∀ n : ℕ, N₀ ≤ n →
      ∃ (enc : DelayedCSITBlindEncoder n (Nat.floor (r * (n : ℝ))) (Nat.floor (r * (n : ℝ))))
        (dec : DelayedCSITBlockDecoder n (Nat.floor (r * (n : ℝ))) (Nat.floor (r * (n : ℝ)))),
        rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder dec δ δ ε ε
          hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 ≤ ddErrBound γ C₁ C₂ n ∧
        rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder dec δ δ ε ε
          hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 ≤ ddErrBound γ C₁ C₂ n) :
    IsAchievableDelayedCSITBlind δ δ ε ε hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 (r, r) := by
  classical
  have hlim : Filter.Tendsto (ddErrBound γ C₁ C₂) Filter.atTop (nhds 0) := by
    have hfun : ddErrBound γ C₁ C₂ = fun n : ℕ ↦
        C₁ * (1 / 2 : ℝ) ^ Nat.floor (γ * (n : ℝ)) + C₂ * ((1 / (4 * γ ^ 2)) / (n : ℝ)) :=
      funext (ddErrBound_def γ C₁ C₂)
    rw [hfun, show (0 : ℝ) = C₁ * 0 + C₂ * 0 by ring]
    exact ((tendsto_const_nhds (x := C₁)).mul (tendsto_pow_half_floor_atTop hγ)).add
      ((tendsto_const_nhds (x := C₂)).mul (tendsto_const_div_nat_atTop (1 / (4 * γ ^ 2))))
  let encSel (n : ℕ) := if hn : N₀ ≤ n then Classical.choose (hex n hn) else default
  let decSel (n : ℕ) :=
    if hn : N₀ ≤ n then Classical.choose (Classical.choose_spec (hex n hn)) else default
  exact ⟨_, _, encSel, decSel, tendsto_floor_mul_div_atTop hr0, tendsto_floor_mul_div_atTop hr0,
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ rx1AvgErrorProb_nonneg ..)
      (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ by
        simpa [encSel, decSel, hn] using
          (Classical.choose_spec (Classical.choose_spec (hex n hn))).1⟩) hlim,
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ rx2AvgErrorProb_nonneg ..)
      (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ by
        simpa [encSel, decSel, hn] using
          (Classical.choose_spec (Classical.choose_spec (hex n hn))).2⟩) hlim⟩

theorem le_boole_of_imp {x : ℝ} {P : Prop} [Decidable P] (hx : x ≤ 1) (h0 : P → x = 0) :
    x ≤ if ¬P then 1 else 0 := by
  by_cases hP : P
  · simp only [hP, not_true_eq_false, ↓reduceIte]; exact (h0 hP).le
  · simp only [hP, not_false_eq_true, ↓reduceIte]; exact hx

theorem le_boole₂_of_imp {x : ℝ} {P Q : Prop} [Decidable P] [Decidable Q]
    (hx : x ≤ 1) (h0 : P → Q → x = 0) :
    x ≤ (if ¬P then 1 else 0) + (if ¬Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp only [hP, hQ, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, zero_add]
  · exact (h0 hP hQ).le
  · exact hx
  · exact hx
  · linarith

theorem cachedBitCount_append {Tₐ T_b : ℕ} (a : Fin Tₐ → Bool) (b : Fin T_b → Bool) :
    cachedBitCount (Fin.append a b) = cachedBitCount a + cachedBitCount b := by
  simp only [cachedBitCount_def, Finset.card_filter, Fin.sum_univ_add]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp

theorem avg_not_trivialKernel_le_pow {T m d : ℕ} (active : Fin T → Bool)
    (known : Fin m → Bool) (hd : uncachedBitCount known + d ≤ cachedBitCount active) :
    (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ)⁻¹ * ∑ M : Fin T → Fin m → ZMod 2,
        (if ¬f2HasTrivialRestrictedKernel active M known then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ d := by
  rw [Finset.sum_boole]; exact f2_random_matrix_kernel_failure_prob_le_pow active known hd

theorem avg_not_trivialKernel_append_le_pow {Tₐ T_b m d : ℕ}
    (active : Fin (Tₐ + T_b) → Bool) (known : Fin m → Bool)
    (hd : uncachedBitCount known + d ≤ cachedBitCount active) :
    (Fintype.card ((Fin Tₐ → Fin m → ZMod 2) × (Fin T_b → Fin m → ZMod 2)) : ℝ)⁻¹ *
      ∑ p : (Fin Tₐ → Fin m → ZMod 2) × (Fin T_b → Fin m → ZMod 2),
        (if ¬f2HasTrivialRestrictedKernel active (Fin.append p.1 p.2) known then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ d := by
  let e : (Fin Tₐ → Fin m → ZMod 2) × (Fin T_b → Fin m → ZMod 2) ≃
      (Fin (Tₐ + T_b) → Fin m → ZMod 2) :=
    ⟨fun p ↦ Fin.append p.1 p.2,
      fun f ↦ (fun i ↦ f (Fin.castAdd T_b i), fun j ↦ f (Fin.natAdd Tₐ j)),
      fun _ ↦ Prod.ext (by ext i; simp) (by ext j; simp),
      fun _ ↦ by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp⟩
  change _ * ∑ p, (if ¬f2HasTrivialRestrictedKernel active (e p) known then (1 : ℝ) else 0) ≤ _
  rw [Fintype.card_congr e, e.sum_comp
    (fun M ↦ if ¬f2HasTrivialRestrictedKernel active M known then (1 : ℝ) else 0)]
  exact avg_not_trivialKernel_le_pow active known hd

theorem univ_avg_prod_fst' {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℝ) :
    (Fintype.card (α × β) : ℝ)⁻¹ * ∑ p : α × β, f p.1 = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a := by
  have hb : (Fintype.card β : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hb]

theorem univ_avg_prod_snd' {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (f : β → ℝ) :
    (Fintype.card (α × β) : ℝ)⁻¹ * ∑ p : α × β, f p.2 = (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f b := by
  have ha : (Fintype.card α : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [ha]

theorem ddSym_param_facts {δ ε τ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let r := (1 - τ) * ((1 - δ ^ 2) / (1 + δ + ε))
    let α₁ := r / (1 - δ ^ 2) + τ / 10; let γ := (τ / 10) * (1 - δ ^ 2) / 10
    0 ≤ r ∧ r ≤ 1 ∧ 0 < γ ∧ 10 * γ ≤ (τ / 5) * (1 - δ) ∧
      α₁ * (1 - δ ^ 2) = r + 10 * γ ∧ (1 + δ + ε) * r / (1 - δ ^ 2) = 1 - τ := by
  have h1δ2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hden : 0 < 1 + δ + ε := by linarith
  have hle : (1 - δ ^ 2) / (1 + δ + ε) ≤ 1 := (div_le_one hden).mpr (by nlinarith)
  refine ⟨mul_nonneg (by linarith) (div_nonneg h1δ2.le hden.le), by nlinarith, by positivity,
    ?_, by field_simp [h1δ2.ne'], by field_simp [h1δ2.ne', hden.ne']⟩
  have := mul_le_mul_of_nonneg_left (by nlinarith : 1 - δ ^ 2 ≤ 2 * (1 - δ))
    (by positivity : (0 : ℝ) ≤ τ / 10)
  linarith

theorem floor_phaseI_m_gap {r α₁ δ γ : ℝ} {n m T₁ : ℕ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hγn : 1 ≤ γ * (n : ℝ))
    (hm : (m : ℝ) ≤ r * (n : ℝ)) (hT1 : α₁ * (n : ℝ) - 1 ≤ (T₁ : ℝ))
    (hgap : α₁ * (1 - δ ^ 2) = r + 10 * γ) :
    (m : ℝ) ≤ (T₁ : ℝ) * (1 - δ ^ 2) - γ * (n : ℝ) := by
  linarith only [hm, mul_le_mul_of_nonneg_right hT1 (by nlinarith : 0 ≤ 1 - δ ^ 2),
    (by nlinarith : 1 - δ ^ 2 ≤ 1), hγn, show (α₁ * (n : ℝ) - 1) * (1 - δ ^ 2) =
      (r + 10 * γ) * (n : ℝ) - (1 - δ ^ 2) by linear_combination (n : ℝ) * hgap]

theorem floor_slice_gap₁ {α₁ α₂ c δ γ K : ℝ} {n T₁ T₂ : ℕ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c) (hγn : 1 ≤ γ * (n : ℝ))
    (hT1 : (T₁ : ℝ) ≤ α₁ * (n : ℝ)) (hT2 : α₂ * (n : ℝ) - 1 ≤ (T₂ : ℝ))
    (hgap : (K + 2) * γ ≤ (α₂ - c * α₁) * (1 - δ)) :
    c * ((T₁ : ℝ) * (1 - δ)) + K * γ * (n : ℝ) ≤ (T₂ : ℝ) * (1 - δ) - γ * (n : ℝ) := by
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hT1 (by linarith : 0 ≤ 1 - δ)) hc
  linarith only [h1, mul_le_mul_of_nonneg_right hT2 (by linarith : 0 ≤ 1 - δ),
    mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg n), hγn, hδ0,
    show (α₂ * (n : ℝ) - 1) * (1 - δ) - c * (α₁ * (n : ℝ) * (1 - δ)) =
      (α₂ - c * α₁) * (1 - δ) * (n : ℝ) - (1 - δ) by ring]

theorem floor_slice_gap₂ {α₁ α₂ α₃ c δ γ K : ℝ} {n T₁ T₂ T₃ : ℕ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c) (hγn : 1 ≤ γ * (n : ℝ))
    (hT1 : (T₁ : ℝ) ≤ α₁ * (n : ℝ))
    (hT2 : α₂ * (n : ℝ) - 1 ≤ (T₂ : ℝ)) (hT3 : α₃ * (n : ℝ) - 1 ≤ (T₃ : ℝ))
    (hgap : (K + 4) * γ ≤ (α₂ + α₃ - c * α₁) * (1 - δ)) :
    c * ((T₁ : ℝ) * (1 - δ)) + K * γ * (n : ℝ) ≤
      ((T₂ : ℝ) * (1 - δ) - γ * (n : ℝ)) + ((T₃ : ℝ) * (1 - δ) - γ * (n : ℝ)) := by
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hT1 (by linarith : 0 ≤ 1 - δ)) hc
  linarith only [h1, mul_le_mul_of_nonneg_right hT2 (by linarith : 0 ≤ 1 - δ),
    mul_le_mul_of_nonneg_right hT3 (by linarith : 0 ≤ 1 - δ),
    mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg n), hγn, hδ0,
    show (α₂ * (n : ℝ) - 1) * (1 - δ) + (α₃ * (n : ℝ) - 1) * (1 - δ) -
      c * (α₁ * (n : ℝ) * (1 - δ)) = (α₂ + α₃ - c * α₁) * (1 - δ) * (n : ℝ) - 2 * (1 - δ) by ring]

end InclusionAndHelpers

/-! ### 2. Phase I causal ARQ combinatorics, packet recovery, and shared typicality -/

section PhaseICombinatorics

/-- Indicator mask of the first `m` ARQ XOR packets delivered on `s` when stepping on `sOr`. -/
def ddMask {T₁ : ℕ} (sOr s : Fin T₁ → Bool) (m : ℕ) : Fin m → Bool :=
  fun j ↦ decide (∃ t : Fin T₁, arqStepIndex sOr t = j.1 ∧ s t = true)

lemma ddMask_def {T₁ : ℕ} (sOr s : Fin T₁ → Bool) (m : ℕ) :
    ddMask sOr s m = fun j ↦ decide (∃ t : Fin T₁, arqStepIndex sOr t = j.1 ∧ s t = true) := by
  rfl

/-- Receiver 1 Phase I delivery mask on the first `T₁` slots. -/
def rx1Mask {n : ℕ} (T₁ m : ℕ) (hT₁ : 0 + T₁ ≤ n) (s₁ s₂ : Fin n → Bool) : Fin m → Bool :=
  ddMask (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂)) (sliceState 0 T₁ hT₁ s₁) m

lemma rx1Mask_def {n : ℕ} (T₁ m : ℕ) (hT₁ : 0 + T₁ ≤ n) (s₁ s₂ : Fin n → Bool) :
    rx1Mask T₁ m hT₁ s₁ s₂ =
      ddMask (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂))
        (sliceState 0 T₁ hT₁ s₁) m := by rfl

/-- Receiver 2 Phase I delivery mask on the first `T₁` slots. -/
def rx2Mask {n : ℕ} (T₁ m : ℕ) (hT₁ : 0 + T₁ ≤ n) (s₁ s₂ : Fin n → Bool) : Fin m → Bool :=
  ddMask (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂)) (sliceState 0 T₁ hT₁ s₂) m

lemma rx2Mask_def {n : ℕ} (T₁ m : ℕ) (hT₁ : 0 + T₁ ≤ n) (s₁ s₂ : Fin n → Bool) :
    rx2Mask T₁ m hT₁ s₁ s₂ =
      ddMask (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂))
        (sliceState 0 T₁ hT₁ s₂) m := by rfl

private lemma ddMask_eq_true_iff {T₁ m : ℕ} (sOr s : Fin T₁ → Bool) (j : Fin m) :
    ddMask sOr s m j = true ↔ ∃ t : Fin T₁, arqStepIndex sOr t = j.1 ∧ s t = true := by
  simp [ddMask]

private lemma ddMask_cov {T₁ m : ℕ} {s₁ s₂ : Fin T₁ → Bool}
    (hm : m ≤ cachedBitCount (orState s₁ s₂)) (j : Fin m) :
    ddMask (orState s₁ s₂) s₁ m j = true ∨ ddMask (orState s₁ s₂) s₂ m j = true := by
  obtain ⟨t, ⟨hor, hstep⟩, _⟩ :=
    exists_unique_slot_of_lt_cachedBitCount (orState s₁ s₂) (j.2.trans_le hm)
  simp only [orState, Bool.or_eq_true] at hor
  exact hor.imp (fun h1 ↦ (ddMask_eq_true_iff _ _ _).mpr ⟨t, hstep, h1⟩)
    (fun h2 ↦ (ddMask_eq_true_iff _ _ _).mpr ⟨t, hstep, h2⟩)

theorem rxMask_cov {n T₁ m : ℕ} {hT₁ : 0 + T₁ ≤ n} {s₁ s₂ : Fin n → Bool}
    (hm : m ≤ cachedBitCount (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂)))
    (j : Fin m) :
    rx1Mask T₁ m hT₁ s₁ s₂ j = true ∨ rx2Mask T₁ m hT₁ s₁ s₂ j = true :=
  ddMask_cov hm j

private lemma cachedBitCount_ddMask_eq {T₁ m : ℕ} {sOr s : Fin T₁ → Bool}
    (himp : ∀ t, s t = true → sOr t = true) :
    cachedBitCount (ddMask sOr s m) =
      (Finset.univ.filter fun t : Fin T₁ ↦ s t = true ∧ arqStepIndex sOr t < m).card := by
  rw [cachedBitCount_def]
  refine (Finset.card_bij (fun t ht ↦ (⟨arqStepIndex sOr t,
      (Finset.mem_filter.mp ht).2.2⟩ : Fin m))
    (fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ddMask_eq_true_iff] at ht ⊢
      exact ⟨t, rfl, ht.1⟩)
    (fun t₁ ht₁ t₂ ht₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      have hval : arqStepIndex sOr t₁ = arqStepIndex sOr t₂ := congrArg Fin.val heq
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact absurd hval (arqStepIndex_lt_of_lt_true sOr hlt (himp t₁ ht₁.1)).ne
      · rfl
      · exact absurd hval.symm (arqStepIndex_lt_of_lt_true sOr hgt (himp t₂ ht₂.1)).ne)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ddMask_eq_true_iff] at hj
      obtain ⟨t, hstep, hst⟩ := hj
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hst, hstep ▸ j.2⟩,
        Fin.ext hstep⟩)).symm

private lemma cachedBitCount_ddMask_le {T₁ m : ℕ} {sOr s : Fin T₁ → Bool}
    (himp : ∀ t, s t = true → sOr t = true) :
    cachedBitCount (ddMask sOr s m) ≤ cachedBitCount s := by
  rw [cachedBitCount_ddMask_eq himp, cachedBitCount_def]
  exact Finset.card_le_card fun _ ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.1

private lemma cachedBitCount_ddMask_ge {T₁ m : ℕ} {sOr s : Fin T₁ → Bool}
    (himp : ∀ t, s t = true → sOr t = true) (hm : m ≤ cachedBitCount sOr) :
    cachedBitCount s ≤ cachedBitCount (ddMask sOr s m) + (cachedBitCount sOr - m) := by
  have hsplit (f : Fin T₁ → Bool) : cachedBitCount f =
      (Finset.univ.filter fun t : Fin T₁ ↦ f t = true ∧ arqStepIndex sOr t < m).card +
      (Finset.univ.filter fun t : Fin T₁ ↦ f t = true ∧ ¬(arqStepIndex sOr t < m)).card := by
    rw [cachedBitCount_def, ← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun t : Fin T₁ ↦ f t = true) (fun t ↦ arqStepIndex sOr t < m)]
    simp only [Finset.filter_filter]
  have hor_lt : (Finset.univ.filter fun t : Fin T₁ ↦
      sOr t = true ∧ arqStepIndex sOr t < m).card = m := by
    rw [← cachedBitCount_ddMask_eq (sOr := sOr) (s := sOr) (fun _ h ↦ h), cachedBitCount_def]
    have hall : ∀ j : Fin m, ddMask sOr sOr m j = true := fun j ↦ by
      obtain ⟨t, ⟨hst, hstep⟩, _⟩ := exists_unique_slot_of_lt_cachedBitCount sOr (j.2.trans_le hm)
      exact (ddMask_eq_true_iff _ _ _).mpr ⟨t, hstep, hst⟩
    simp [hall]
  have hge_le :
      (Finset.univ.filter fun t : Fin T₁ ↦ s t = true ∧ ¬(arqStepIndex sOr t < m)).card ≤
      (Finset.univ.filter fun t : Fin T₁ ↦ sOr t = true ∧ ¬(arqStepIndex sOr t < m)).card :=
    Finset.card_le_card fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ⟨himp t ht.1, ht.2⟩
  have hs := hsplit s; have hor := hsplit sOr; rw [hor_lt] at hor
  rw [cachedBitCount_ddMask_eq himp]; omega

private lemma uncachedBitCount_ddMask_rx1_le {T₁ m : ℕ} {s₁ s₂ : Fin T₁ → Bool}
    (hm : m ≤ cachedBitCount (orState s₁ s₂)) :
    uncachedBitCount (ddMask (orState s₁ s₂) s₁ m) ≤
      (Finset.univ.filter fun u : Fin T₁ ↦ (!s₁ u && s₂ u) = true).card := by
  have hge := cachedBitCount_ddMask_ge (sOr := orState s₁ s₂) (s := s₁)
    (fun _ h ↦ by simp [orState, h]) hm
  have hsum := cachedBitCount_add_uncachedBitCount (ddMask (orState s₁ s₂) s₁ m)
  have hor : cachedBitCount (orState s₁ s₂) =
      cachedBitCount s₁ + (Finset.univ.filter fun u : Fin T₁ ↦ (!s₁ u && s₂ u) = true).card := by
    simp only [cachedBitCount_def, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by
      cases h1 : s₁ u <;> cases h2 : s₂ u <;> simp [orState, h1, h2]
  omega

private lemma uncachedBitCount_ddMask_rx2_le {T₁ m : ℕ} {s₁ s₂ : Fin T₁ → Bool}
    (hm : m ≤ cachedBitCount (orState s₁ s₂)) :
    uncachedBitCount (ddMask (orState s₁ s₂) s₂ m) ≤
      (Finset.univ.filter fun u : Fin T₁ ↦ (s₁ u && !s₂ u) = true).card := by
  have hcomm : orState s₁ s₂ = orState s₂ s₁ := funext fun u ↦ Bool.or_comm _ _
  rw [hcomm] at hm ⊢
  exact (uncachedBitCount_ddMask_rx1_le hm).trans_eq
    (congrArg Finset.card (by ext u; simp [Bool.and_comm]))

theorem arqPrefixCount_or_eq_phaseI {n T₁ : ℕ} (hT₁ : 0 + T₁ ≤ n)
    (s₁ s₂ : Fin n → Bool) (u : Fin T₁) :
    arqPrefixCount (fun ℓ : {ℓ : Fin n // ℓ < ⟨u.1, by omega⟩} ↦
      statePrefix s₁ ⟨u.1, by omega⟩ ℓ || statePrefix s₂ ⟨u.1, by omega⟩ ℓ) =
    arqStepIndex (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂)) u := by
  have hpref : (fun ℓ : {ℓ : Fin n // ℓ < ⟨u.1, by omega⟩} ↦
      statePrefix s₁ ⟨u.1, by omega⟩ ℓ || statePrefix s₂ ⟨u.1, by omega⟩ ℓ) =
      statePrefix (orState s₁ s₂) ⟨u.1, by omega⟩ := by ext ℓ; simp [orState, statePrefix_apply]
  rw [hpref, arqPrefixCount_statePrefix, arqStepIndex_def, arqStepIndex_def]
  refine Finset.card_bij (fun τ hτ ↦ (⟨τ.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      have : τ.1 < u.1 := Fin.lt_def.mp hτ.1; omega⟩ : Fin T₁))
    (fun τ hτ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨Fin.mk_lt_mk.mpr (Fin.lt_def.mp hτ.1), ?_⟩
      simpa [orState, sliceState] using hτ.2)
    (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin T₁ → ℕ) heq))
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨⟨v.1, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.mk_lt_mk.mpr (Fin.lt_def.mp hv.1), by simpa [orState, sliceState] using hv.2⟩)

/-- Recover the received Phase I XOR packet bits from channel output `y`. -/
noncomputable def phaseIRecover {n T₁ m : ℕ} (hT₁ : 0 + T₁ ≤ n)
    (y : Fin n → ZMod 2) (s₁ s₂ : Fin n → Bool) (isRx1 : Bool) : Fin m → ZMod 2 :=
  let sOr := orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂)
  let s := if isRx1 then sliceState 0 T₁ hT₁ s₁ else sliceState 0 T₁ hT₁ s₂
  fun j ↦ if h : ∃ t : Fin T₁, arqStepIndex sOr t = j.1 ∧ s t = true then
    y ⟨(Classical.choose h).1,
      (Classical.choose h).2.trans_le (Nat.le_of_add_left_le hT₁)⟩ else 0

lemma phaseIRecover_def {n T₁ m : ℕ} (hT₁ : 0 + T₁ ≤ n)
    (y : Fin n → ZMod 2) (s₁ s₂ : Fin n → Bool) (isRx1 : Bool) :
    phaseIRecover (m := m) hT₁ y s₁ s₂ isRx1 =
      let sOr := orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂)
      let s := if isRx1 then sliceState 0 T₁ hT₁ s₁ else sliceState 0 T₁ hT₁ s₂
      fun j : Fin m ↦ if h : ∃ t : Fin T₁, arqStepIndex sOr t = j.1 ∧ s t = true then
        y ⟨(Classical.choose h).1,
          (Classical.choose h).2.trans_le (Nat.le_of_add_left_le hT₁)⟩ else 0 := by rfl

theorem phaseIRecover_eq_cachedMsg {n T₁ m : ℕ} (hT₁ : 0 + T₁ ≤ n)
    {x : Fin n → ZMod 2} {w₁ w₂ : Fin m → ZMod 2} {s₁ s₂ : Fin n → Bool}
    (hx : ∀ u : Fin T₁,
      let k := arqStepIndex (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂)) u
      x ⟨u.1, by omega⟩ = if hk : k < m then w₁ ⟨k, hk⟩ + w₂ ⟨k, hk⟩ else 0) (isRx1 : Bool) :
    phaseIRecover hT₁ (blockErasureOutput (if isRx1 then s₁ else s₂) x) s₁ s₂ isRx1 =
      cachedMsg (if isRx1 then rx1Mask T₁ m hT₁ s₁ s₂ else rx2Mask T₁ m hT₁ s₁ s₂) (w₁ + w₂) := by
  ext j; dsimp only [phaseIRecover]
  rw [show (if isRx1 then rx1Mask T₁ m hT₁ s₁ s₂ else rx2Mask T₁ m hT₁ s₁ s₂) =
      ddMask (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂))
        (if isRx1 then sliceState 0 T₁ hT₁ s₁ else sliceState 0 T₁ hT₁ s₂) m by
    cases isRx1 <;> rfl]
  by_cases hex : ∃ t : Fin T₁,
      arqStepIndex (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂)) t = j.1 ∧
        (if isRx1 then sliceState 0 T₁ hT₁ s₁ else sliceState 0 T₁ hT₁ s₂) t = true
  · have hmask : ddMask (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂))
        (if isRx1 then sliceState 0 T₁ hT₁ s₁ else sliceState 0 T₁ hT₁ s₂) m j = true :=
      (ddMask_eq_true_iff _ _ _).mpr hex
    simp only [hex, ↓reduceDIte, cachedMsg_apply, hmask, erasureSymbol_true, Pi.add_apply]
    obtain ⟨hstep, hs⟩ := Classical.choose_spec hex
    have hs' : (if isRx1 then s₁ else s₂) ⟨(Classical.choose hex).1, by omega⟩ = true := by
      cases isRx1 <;> simpa [sliceState] using hs
    rw [blockErasureOutput_apply, hs', erasureSymbol_true, hx (Classical.choose hex)]
    simp [hstep, j.2]
  · have hmask : ddMask (orState (sliceState 0 T₁ hT₁ s₁) (sliceState 0 T₁ hT₁ s₂))
        (if isRx1 then sliceState 0 T₁ hT₁ s₁ else sliceState 0 T₁ hT₁ s₂) m j = false :=
      Bool.eq_false_iff.mpr fun h ↦ hex ((ddMask_eq_true_iff _ _ _).mp h)
    simp [hex, hmask]

theorem cachedMsg_cachedMsg_id {m : ℕ} (a b : Fin m → Bool) (w : Fin m → ZMod 2) :
    cachedMsg a (cachedMsg b (cachedMsg a w)) = cachedMsg a (cachedMsg b w) := by
  ext j; cases ha : a j <;> cases hb : b j <;> simp [ha, hb]

theorem cachedMsg_add_uncachedMsg_of_cov {m : ℕ} {r₁ r₂ : Fin m → Bool}
    (hcov : ∀ j, r₁ j = true ∨ r₂ j = true) (w : Fin m → ZMod 2) :
    cachedMsg r₁ w + uncachedMsg r₁ (cachedMsg r₂ w) = w := by
  ext j; rcases hcov j with h1 | h2
  · simp [h1]
  · cases h1 : r₁ j <;> simp [h1, h2]

theorem cachedMsg_known_mask_eq {m : ℕ} (r e : Fin m → Bool) (w : Fin m → ZMod 2) :
    cachedMsg (fun j ↦ !r j || e j) (cachedMsg r (cachedMsg e w)) =
      cachedMsg (fun j ↦ !r j || e j) (cachedMsg r w) := by
  ext j; cases hr : r j <;> cases he : e j <;> simp [hr, he]

theorem uncachedBitCount_not_or {m : ℕ} (r e : Fin m → Bool) :
    uncachedBitCount (fun j ↦ !r j || e j) = uncachedOnMask r e := by
  rw [uncachedBitCount_def, uncachedOnMask_def]
  exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ by cases r j <;> cases e j <;> simp)

/-- Shared Phase I typicality event (7 Chebyshev conditions) used by both Scenario 1 and 2. -/
def phaseIGood {n m T₁ : ℕ} (hT₁ : 0 + T₁ ≤ n) (δ ε γ : ℝ)
    (g : GlobalStateCache n m m) : Prop :=
  ((T₁ : ℝ) * (1 - δ ^ 2) - γ * (n : ℝ) ≤
      ((Finset.univ.filter fun u : Fin T₁ ↦
        (sliceState 0 T₁ hT₁ g.s₁ u || sliceState 0 T₁ hT₁ g.s₂ u) = true).card : ℝ)) ∧
  (((Finset.univ.filter fun u : Fin T₁ ↦ sliceState 0 T₁ hT₁ g.s₁ u = true).card : ℝ) ≤
      (T₁ : ℝ) * (1 - δ) + γ * (n : ℝ)) ∧
  (((Finset.univ.filter fun u : Fin T₁ ↦ sliceState 0 T₁ hT₁ g.s₂ u = true).card : ℝ) ≤
      (T₁ : ℝ) * (1 - δ) + γ * (n : ℝ)) ∧
  (((Finset.univ.filter fun u : Fin T₁ ↦
      (!sliceState 0 T₁ hT₁ g.s₁ u && sliceState 0 T₁ hT₁ g.s₂ u) = true).card : ℝ) ≤
      (T₁ : ℝ) * (δ * (1 - δ)) + γ * (n : ℝ)) ∧
  (((Finset.univ.filter fun u : Fin T₁ ↦
      (sliceState 0 T₁ hT₁ g.s₁ u && !sliceState 0 T₁ hT₁ g.s₂ u) = true).card : ℝ) ≤
      (T₁ : ℝ) * (δ * (1 - δ)) + γ * (n : ℝ)) ∧
  ((uncachedOnMask (rx1Mask T₁ m hT₁ g.s₁ g.s₂) g.e₁ : ℝ) ≤
      (cachedBitCount (rx1Mask T₁ m hT₁ g.s₁ g.s₂) : ℝ) * ε + γ * (n : ℝ)) ∧
  ((uncachedOnMask (rx2Mask T₁ m hT₁ g.s₁ g.s₂) g.e₂ : ℝ) ≤
      (cachedBitCount (rx2Mask T₁ m hT₁ g.s₁ g.s₂) : ℝ) * ε + γ * (n : ℝ))

lemma phaseIGood_def {n m T₁ : ℕ} (hT₁ : 0 + T₁ ≤ n) (δ ε γ : ℝ)
    (g : GlobalStateCache n m m) :
    phaseIGood hT₁ δ ε γ g =
      (((T₁ : ℝ) * (1 - δ ^ 2) - γ * (n : ℝ) ≤
          ((Finset.univ.filter fun u : Fin T₁ ↦
            (sliceState 0 T₁ hT₁ g.s₁ u || sliceState 0 T₁ hT₁ g.s₂ u) = true).card : ℝ)) ∧
      (((Finset.univ.filter fun u : Fin T₁ ↦ sliceState 0 T₁ hT₁ g.s₁ u = true).card : ℝ) ≤
          (T₁ : ℝ) * (1 - δ) + γ * (n : ℝ)) ∧
      (((Finset.univ.filter fun u : Fin T₁ ↦ sliceState 0 T₁ hT₁ g.s₂ u = true).card : ℝ) ≤
          (T₁ : ℝ) * (1 - δ) + γ * (n : ℝ)) ∧
      (((Finset.univ.filter fun u : Fin T₁ ↦
          (!sliceState 0 T₁ hT₁ g.s₁ u && sliceState 0 T₁ hT₁ g.s₂ u) = true).card : ℝ) ≤
          (T₁ : ℝ) * (δ * (1 - δ)) + γ * (n : ℝ)) ∧
      (((Finset.univ.filter fun u : Fin T₁ ↦
          (sliceState 0 T₁ hT₁ g.s₁ u && !sliceState 0 T₁ hT₁ g.s₂ u) = true).card : ℝ) ≤
          (T₁ : ℝ) * (δ * (1 - δ)) + γ * (n : ℝ)) ∧
      ((uncachedOnMask (rx1Mask T₁ m hT₁ g.s₁ g.s₂) g.e₁ : ℝ) ≤
          (cachedBitCount (rx1Mask T₁ m hT₁ g.s₁ g.s₂) : ℝ) * ε + γ * (n : ℝ)) ∧
      ((uncachedOnMask (rx2Mask T₁ m hT₁ g.s₁ g.s₂) g.e₂ : ℝ) ≤
          (cachedBitCount (rx2Mask T₁ m hT₁ g.s₁ g.s₂) : ℝ) * ε + γ * (n : ℝ))) := by rfl

noncomputable instance instDecidablePhaseIGood {n m T₁ : ℕ} (hT₁ : 0 + T₁ ≤ n) (δ ε γ : ℝ)
    (g : GlobalStateCache n m m) : Decidable (phaseIGood hT₁ δ ε γ g) := by
  rw [phaseIGood_def]; infer_instance

theorem phaseIGood_tail_le {n m T₁ : ℕ} (hT₁ : 0 + T₁ ≤ n) {δ ε γ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hm : m ≤ n) (hn : 1 ≤ n) (hγ : 0 < γ) :
    ∑ g : GlobalStateCache n m m,
      (if phaseIGood hT₁ δ ε γ g then 0
        else (globalStateCachePMF n m m δ δ ε ε hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 g).toReal) ≤
      7 * ((1 / (4 * γ ^ 2)) / (n : ℝ)) := by
  classical
  have h1 := (tail_slice_pred_bounds (m := m) (1 - δ ^ 2) hδ0 hδ1 hε0 hε1 hT₁ hn hγ
    (fun b₁ b₂ ↦ b₁ || b₂) (by simp; ring)).2
  have h2 := (tail_slice_pred_bounds (m := m) (1 - δ) hδ0 hδ1 hε0 hε1 hT₁ hn hγ
    (fun b₁ _ ↦ b₁) (by simp; ring)).1
  have h3 := (tail_slice_pred_bounds (m := m) (1 - δ) hδ0 hδ1 hε0 hε1 hT₁ hn hγ
    (fun _ b₂ ↦ b₂) (by simp; ring)).1
  have h4 := (tail_slice_pred_bounds (m := m) (δ * (1 - δ)) hδ0 hδ1 hε0 hε1 hT₁ hn hγ
    (fun b₁ b₂ ↦ !b₁ && b₂) (by simp)).1
  have h5 := (tail_slice_pred_bounds (m := m) (δ * (1 - δ)) hδ0 hδ1 hε0 hε1 hT₁ hn hγ
    (fun b₁ b₂ ↦ b₁ && !b₂) (by simp; ring)).1
  have h6 := tail_mask_e_uncached_upper hδ0 hδ1 hε0 hε1 hm hn hγ true (rx1Mask T₁ m hT₁)
  have h7 := tail_mask_e_uncached_upper hδ0 hδ1 hε0 hε1 hm hn hγ false (rx2Mask T₁ m hT₁)
  simp only [↓reduceIte, Bool.false_eq_true] at h6 h7
  have hw : ∀ g : GlobalStateCache n m m,
      0 ≤ (globalStateCachePMF n m m δ δ ε ε hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 g).toReal :=
    fun _ ↦ ENNReal.toReal_nonneg
  simp_rw [phaseIGood_def]
  exact (sum_ite_not_and_le _ hw h1 (sum_ite_not_and_le _ hw h2 (sum_ite_not_and_le _ hw h3
    (sum_ite_not_and_le _ hw h4 (sum_ite_not_and_le _ hw h5
      (sum_ite_not_and_le _ hw h6 h7)))))).trans (by linarith)

theorem phaseIGood_bounds {n m T₁ : ℕ} {hT₁ : 0 + T₁ ≤ n} {δ ε γ : ℝ}
    {g : GlobalStateCache n m m} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hγ0 : 0 ≤ γ)
    (hm_gap : (m : ℝ) ≤ (T₁ : ℝ) * (1 - δ ^ 2) - γ * (n : ℝ)) (hg : phaseIGood hT₁ δ ε γ g) :
    m ≤ cachedBitCount (orState (sliceState 0 T₁ hT₁ g.s₁) (sliceState 0 T₁ hT₁ g.s₂)) ∧
    (uncachedOnMask (rx1Mask T₁ m hT₁ g.s₁ g.s₂) g.e₁ : ℝ) ≤
      ε * ((T₁ : ℝ) * (1 - δ)) + 2 * γ * (n : ℝ) ∧
    (uncachedOnMask (rx2Mask T₁ m hT₁ g.s₁ g.s₂) g.e₂ : ℝ) ≤
      ε * ((T₁ : ℝ) * (1 - δ)) + 2 * γ * (n : ℝ) ∧
    (uncachedBitCount (rx1Mask T₁ m hT₁ g.s₁ g.s₂) : ℝ) ≤ (T₁ : ℝ) * (δ * (1 - δ)) + γ * (n : ℝ) ∧
    (uncachedBitCount (rx2Mask T₁ m hT₁ g.s₁ g.s₂) : ℝ) ≤
      (T₁ : ℝ) * (δ * (1 - δ)) + γ * (n : ℝ) := by
  obtain ⟨hOr, hs1u, hs2u, h01, h10, he1, he2⟩ := hg
  have hm_or : m ≤ cachedBitCount (orState (sliceState 0 T₁ hT₁ g.s₁)
      (sliceState 0 T₁ hT₁ g.s₂)) := by rw [cachedBitCount_def]; exact_mod_cast (hm_gap.trans hOr)
  have hr1_le : (cachedBitCount (rx1Mask T₁ m hT₁ g.s₁ g.s₂) : ℝ) ≤
      (T₁ : ℝ) * (1 - δ) + γ * (n : ℝ) :=
    (Nat.cast_le.mpr ((cachedBitCount_ddMask_le (fun _ h ↦ by
      rw [orState_apply, h, Bool.true_or])).trans_eq (cachedBitCount_def _))).trans hs1u
  have hr2_le : (cachedBitCount (rx2Mask T₁ m hT₁ g.s₁ g.s₂) : ℝ) ≤
      (T₁ : ℝ) * (1 - δ) + γ * (n : ℝ) :=
    (Nat.cast_le.mpr ((cachedBitCount_ddMask_le (fun _ h ↦ by
      rw [orState_apply, h, Bool.or_true])).trans_eq (cachedBitCount_def _))).trans hs2u
  have hεg : γ * (n : ℝ) * ε ≤ γ * (n : ℝ) := by nlinarith [mul_nonneg hγ0 (Nat.cast_nonneg n)]
  exact ⟨hm_or, by linarith [mul_le_mul_of_nonneg_right hr1_le hε0],
    by linarith [mul_le_mul_of_nonneg_right hr2_le hε0],
    (Nat.cast_le.mpr (uncachedBitCount_ddMask_rx1_le hm_or)).trans h01,
    (Nat.cast_le.mpr (uncachedBitCount_ddMask_rx2_le hm_or)).trans h10⟩

end PhaseICombinatorics

end Papers.arxiv_2105_00323

end

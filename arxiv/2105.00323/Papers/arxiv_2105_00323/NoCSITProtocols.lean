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

public import Papers.arxiv_2105_00323.RateRegions
public import Papers.arxiv_2105_00323.TimeSharing

/-!
# No-CSIT Achievability Protocols, Phase Equations, and Ensemble Error Bounds

This module formalizes the three no-CSIT finite-blocklength random $\mathbb{F}_2$ linear coding
protocols and phase-duration equation balances of Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang,
and Yi-Chun Lai, *"Content Delivery over Broadcast Erasure Channels with Distributed Random
Cache"* (`arXiv:2105.00323v1`), under standard Lean axioms:

1. **Concatenated message algebra and product-ensemble union bounds**: `cachedMsg_append`,
   `uncachedBitCount_append`, `uncachedBitCount_not`, `f2LinearComb_append`, `card_filter_val_lt`,
   `card_filter_not_val_lt`.
2. **Section V semi-blind two-phase protocol** (`\label{Section:Achievability_NonBlind}`,
   Figure 5): warm-up ($\epsilon_2 = 0$) and general ($\epsilon_2 \in [0, 1]$) phase durations and
   rate balances (`nonBlindRatioWarmup`, `nonBlindSegTa`, `nonBlindSegTb`, `nonBlindEta`,
   `nonBlindPhase2Len`), together with `semiBlindTwoPhaseEnc`, `semiBlindTwoPhaseDec`, exact
   recovery, and `semiBlindTwoPhase_ensemble_error_le`.
3. **Appendix B single-phase blind protocol**:
   `nonBlindNNCorner_symmetric`, `blindSinglePhaseEnc`, `blindSinglePhaseDec`, exact recovery, and
   `blindSinglePhase_ensemble_error_le`.
4. **Appendix C two-phase blind inner-bound protocol**:
   `blindInnerEta`, `blindInnerT1`, `blindInnerT2`, `blindInnerEnc`, `blindInnerDec`, exact
   recovery under $\epsilon_1 = 0$, and `blindInner_ensemble_error_le`.

## Source correspondence

In `main.tex`:
- `\label{Section:Achievability_NonBlind}` (lines 640–752),
  `\label{Fig:Protocol-BICN}`: `nonBlindRatioWarmup`, `nonBlindSegTa`, `nonBlindSegTb`,
  `nonBlindEta`, `nonBlindPhase2Len`, `semiBlindTwoPhaseEnc`, `semiBlindTwoPhaseDec`.
- `\label{Section:Achievability_Blind}` (lines 899–916), `\label{Eq:Symmetric_Rates}`:
  `nonBlindNNCorner_symmetric`, `blindSinglePhaseEnc`, `blindSinglePhaseDec`.
- `\label{Section:Achievability_BlindInner}` (lines 917–972),
  `\label{Eq:FullSideInfo_Stronger_Rates_Inner}`:
  `blindInnerEta`, `blindInnerT1`, `blindInnerT2`, `blindInnerEnc`, `blindInnerDec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators

/-! ### 1. Concatenated message algebra, phase slot counts, and product-ensemble helpers -/

section AppendCodingAndProductEnsemble

/-- `cachedMsg` distributes over `Fin.append` of masks and vectors. -/
@[simp]
theorem cachedMsg_append {m₁ m₂ : ℕ} (e₁ : Fin m₁ → Bool) (e₂ : Fin m₂ → Bool)
    (u : Fin m₁ → ZMod 2) (v : Fin m₂ → ZMod 2) :
    cachedMsg (Fin.append e₁ e₂) (Fin.append u v) =
      Fin.append (cachedMsg e₁ u) (cachedMsg e₂ v) := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- `uncachedBitCount` is additive across `Fin.append` of Boolean masks. -/
@[simp]
theorem uncachedBitCount_append {m₁ m₂ : ℕ} (e₁ : Fin m₁ → Bool) (e₂ : Fin m₂ → Bool) :
    uncachedBitCount (Fin.append e₁ e₂) = uncachedBitCount e₁ + uncachedBitCount e₂ := by
  simp only [uncachedBitCount_def, Finset.card_filter]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- Uncached bit count of the pointwise negated mask equals `cachedBitCount` of the mask. -/
@[simp]
theorem uncachedBitCount_not {m : ℕ} (e : Fin m → Bool) :
    uncachedBitCount (fun ℓ ↦ !e ℓ) = cachedBitCount e := by
  simp only [uncachedBitCount_def, cachedBitCount_def]
  congr 1; ext ℓ; cases e ℓ <;> simp

/-- `f2LinearComb` on `Fin.append` splits as the XOR sum of the two sub-block combinations. -/
theorem f2LinearComb_append {m₁ m₂ : ℕ} (c₁ : Fin m₁ → ZMod 2) (c₂ : Fin m₂ → ZMod 2)
    (u : Fin m₁ → ZMod 2) (v : Fin m₂ → ZMod 2) :
    f2LinearComb (Fin.append c₁ c₂) (Fin.append u v) =
      f2LinearComb c₁ u + f2LinearComb c₂ v := by
  rw [f2LinearComb_def, f2LinearComb_def, f2LinearComb_def,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- Number of time indices `t : Fin n` with `t.1 < k` when `k ≤ n`. -/
theorem card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun t : Fin n ↦ t.1 < k).card = k := by
  simpa using Finset.card_bij (s := Finset.univ.filter fun t : Fin n ↦ t.1 < k)
    (t := (Finset.univ : Finset (Fin k)))
    (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.1, i.2.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)

/-- Number of time indices `t : Fin n` with `¬(t.1 < k)` when `k ≤ n`. -/
theorem card_filter_not_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun t : Fin n ↦ ¬(t.1 < k)).card = n - k := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun t : Fin n ↦ t.1 < k)
  rw [card_filter_val_lt hk, Finset.card_univ, Fintype.card_fin] at hsum
  omega

private lemma univ_avg_prod_fst {Θ₁ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂] [Nonempty Θ₂]
    (φ : Θ₁ → ℝ) :
    (Fintype.card (Θ₁ × Θ₂) : ℝ)⁻¹ * ∑ p : Θ₁ × Θ₂, φ p.1 =
      (Fintype.card Θ₁ : ℝ)⁻¹ * ∑ a : Θ₁, φ a := by
  have hc₂ : (0 : ℝ) < Fintype.card Θ₂ := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  calc
    ((Fintype.card Θ₁ : ℝ)⁻¹ * (Fintype.card Θ₂ : ℝ)⁻¹) *
        ((Fintype.card Θ₂ : ℝ) * ∑ a : Θ₁, φ a) =
        ((Fintype.card Θ₂ : ℝ)⁻¹ * (Fintype.card Θ₂ : ℝ)) *
          ((Fintype.card Θ₁ : ℝ)⁻¹ * ∑ a : Θ₁, φ a) := by ring
    _ = (Fintype.card Θ₁ : ℝ)⁻¹ * ∑ a : Θ₁, φ a := by rw [inv_mul_cancel₀ hc₂.ne', one_mul]

private lemma univ_avg_prod_snd {Θ₁ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂] [Nonempty Θ₁]
    (ψ : Θ₂ → ℝ) :
    (Fintype.card (Θ₁ × Θ₂) : ℝ)⁻¹ * ∑ p : Θ₁ × Θ₂, ψ p.2 =
      (Fintype.card Θ₂ : ℝ)⁻¹ * ∑ b : Θ₂, ψ b := by
  rw [Fintype.card_congr (Equiv.prodComm Θ₁ Θ₂), ← (Equiv.prodComm Θ₂ Θ₁).sum_comp]
  exact univ_avg_prod_fst ψ

private lemma rx1ErrorIndicator_le_boole {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    {P : Prop} [Decidable P]
    (h : P → dec.estimateW1 (enc.transmittedWord w₁ w₂ g) w₂ g = w₁) :
    rx1ErrorIndicator enc dec w₁ w₂ g ≤ if ¬P then 1 else 0 := by
  by_cases hP : P
  · rw [rx1ErrorIndicator_eq_zero_of_estimateW1 _ _ _ _ _ (h hP)]; simp [hP]
  · simp only [hP, not_false_eq_true, ↓reduceIte]; exact rx1ErrorIndicator_le_one _ _ _ _ _

private lemma rx1ErrorIndicator_le_boole₂ {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P → Q → dec.estimateW1 (enc.transmittedWord w₁ w₂ g) w₂ g = w₁) :
    rx1ErrorIndicator enc dec w₁ w₂ g ≤ (if ¬P then 1 else 0) + (if ¬Q then 1 else 0) := by
  by_cases hP : P
  · simpa [hP] using rx1ErrorIndicator_le_boole enc dec w₁ w₂ g (h hP)
  · have hQ : (0 : ℝ) ≤ if ¬Q then 1 else 0 := by split_ifs <;> norm_num
    simp only [hP, not_false_eq_true, ↓reduceIte]
    linarith [rx1ErrorIndicator_le_one enc dec w₁ w₂ g]

private lemma rx2ErrorIndicator_le_boole {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    {P : Prop} [Decidable P]
    (h : P → dec.estimateW2 (enc.transmittedWord w₁ w₂ g) w₁ g = w₂) :
    rx2ErrorIndicator enc dec w₁ w₂ g ≤ if ¬P then 1 else 0 := by
  by_cases hP : P
  · rw [rx2ErrorIndicator_eq_zero_of_estimateW2 _ _ _ _ _ (h hP)]; simp [hP]
  · simp only [hP, not_false_eq_true, ↓reduceIte]; exact rx2ErrorIndicator_le_one _ _ _ _ _

private lemma avg_not_trivialKernel_le_pow {T m d : ℕ} (active : Fin T → Bool)
    (known : Fin m → Bool) (hd : uncachedBitCount known + d ≤ cachedBitCount active) :
    (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ)⁻¹ *
      ∑ M : Fin T → Fin m → ZMod 2,
        (if ¬f2HasTrivialRestrictedKernel active M known then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ d := by
  rw [Finset.sum_boole]
  exact f2_random_matrix_kernel_failure_prob_le_pow active known hd

private lemma avg_le_of_pointwise_sum₂ {Θ : Type*} [Fintype Θ] {u : ℝ}
    (E f₁ f₂ : Θ → ℝ) (hpt : ∀ θ, E θ ≤ f₁ θ + f₂ θ)
    (h1 : (Fintype.card Θ : ℝ)⁻¹ * ∑ θ : Θ, f₁ θ ≤ u)
    (h2 : (Fintype.card Θ : ℝ)⁻¹ * ∑ θ : Θ, f₂ θ ≤ u) :
    (Fintype.card Θ : ℝ)⁻¹ * ∑ θ : Θ, E θ ≤ 2 * u := by
  have hle : (Fintype.card Θ : ℝ)⁻¹ * ∑ θ : Θ, E θ ≤
      (Fintype.card Θ : ℝ)⁻¹ * ∑ θ : Θ, (f₁ θ + f₂ θ) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ ↦ hpt θ)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.sum_add_distrib, mul_add] at hle
  linarith

private lemma avg_prod_le_two {Θ₁ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂]
    [Nonempty Θ₁] [Nonempty Θ₂] {u : ℝ} (E : Θ₁ × Θ₂ → ℝ) (f₁ : Θ₂ → ℝ) (f₂ : Θ₁ → ℝ)
    (hpt : ∀ p : Θ₁ × Θ₂, E p ≤ f₁ p.2 + f₂ p.1)
    (h1 : (Fintype.card Θ₂ : ℝ)⁻¹ * ∑ b : Θ₂, f₁ b ≤ u)
    (h2 : (Fintype.card Θ₁ : ℝ)⁻¹ * ∑ a : Θ₁, f₂ a ≤ u) :
    (Fintype.card (Θ₁ × Θ₂) : ℝ)⁻¹ * ∑ p : Θ₁ × Θ₂, E p ≤ 2 * u :=
  avg_le_of_pointwise_sum₂ E (fun p ↦ f₁ p.2) (fun p ↦ f₂ p.1) hpt
    ((univ_avg_prod_snd f₁).trans_le h1) ((univ_avg_prod_fst f₂).trans_le h2)

private lemma avg_prod_le_three {Θ₁ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂]
    [Nonempty Θ₁] [Nonempty Θ₂] {u : ℝ} (E : Θ₁ × Θ₂ → ℝ) (fA : Θ₁ → ℝ) (fB1 fB2 : Θ₂ → ℝ)
    (hpt : ∀ p : Θ₁ × Θ₂, E p ≤ fA p.1 + fB1 p.2 + fB2 p.2)
    (hA : (Fintype.card Θ₁ : ℝ)⁻¹ * ∑ a : Θ₁, fA a ≤ u)
    (hB1 : (Fintype.card Θ₂ : ℝ)⁻¹ * ∑ b : Θ₂, fB1 b ≤ u)
    (hB2 : (Fintype.card Θ₂ : ℝ)⁻¹ * ∑ b : Θ₂, fB2 b ≤ u) :
    (Fintype.card (Θ₁ × Θ₂) : ℝ)⁻¹ * ∑ p : Θ₁ × Θ₂, E p ≤ 3 * u := by
  have hle : (Fintype.card (Θ₁ × Θ₂) : ℝ)⁻¹ * ∑ p : Θ₁ × Θ₂, E p ≤
      (Fintype.card (Θ₁ × Θ₂) : ℝ)⁻¹ * ∑ p : Θ₁ × Θ₂, (fA p.1 + fB1 p.2 + fB2 p.2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  simp_rw [Finset.sum_add_distrib, mul_add] at hle
  rw [univ_avg_prod_fst fA, univ_avg_prod_snd fB1, univ_avg_prod_snd fB2] at hle
  linarith

end AppendCodingAndProductEnsemble

/-! ### 2. Section V: Semi-Blind Two-Phase Protocol -/

section SectionVSemiBlindProtocol

/-- Warm-up ($\epsilon_2 = 0$) corner point. -/
theorem nonBlindNNCorner_eps2_zero (δ₁ δ₂ ε₁ : ℝ) :
    nonBlindNNCorner δ₁ δ₂ ε₁ 0 = ((1 - δ₁) - ε₁ * (1 - δ₂), 1 - δ₂) := by
  simp [nonBlindNNCorner_def, quadCorner_def]

/-- Warm-up ($\epsilon_2 = 0$) message ratio $\eta = \frac{1 - \delta_1}{1 - \delta_2} - \epsilon_1$
(`main.tex` line 663). -/
noncomputable def nonBlindRatioWarmup (δ₁ δ₂ ε₁ : ℝ) : ℝ := (1 - δ₁) / (1 - δ₂) - ε₁

lemma nonBlindRatioWarmup_def (δ₁ δ₂ ε₁ : ℝ) :
    nonBlindRatioWarmup δ₁ δ₂ ε₁ = (1 - δ₁) / (1 - δ₂) - ε₁ := by rfl

/-- Segment `a` average length $t_a = \frac{\epsilon_1 m}{1 - \delta_1}$. -/
noncomputable def nonBlindSegTa (δ₁ ε₁ m : ℝ) : ℝ := ε₁ * m / (1 - δ₁)

lemma nonBlindSegTa_def (δ₁ ε₁ m : ℝ) : nonBlindSegTa δ₁ ε₁ m = ε₁ * m / (1 - δ₁) := by rfl

/-- Segment `b` average length. -/
noncomputable def nonBlindSegTb (δ₁ δ₂ ε₁ m : ℝ) : ℝ :=
  ((1 - δ₁) - ε₁ * (1 - δ₂)) * m / ((1 - δ₁) * (1 - δ₂))

lemma nonBlindSegTb_def (δ₁ δ₂ ε₁ m : ℝ) :
    nonBlindSegTb δ₁ δ₂ ε₁ m =
      ((1 - δ₁) - ε₁ * (1 - δ₂)) * m / ((1 - δ₁) * (1 - δ₂)) := by rfl

/-- Section V warm-up ($\epsilon_2 = 0$) equation-balance identities (`main.tex` lines 671–692). -/
theorem nonBlind_warmup_equations {δ₁ δ₂ ε₁ m : ℝ} (hδ₁ : δ₁ < 1) (hδ₂ : δ₂ < 1) :
    (1 - δ₁) * nonBlindSegTa δ₁ ε₁ m = ε₁ * m ∧
      nonBlindSegTa δ₁ ε₁ m + nonBlindSegTb δ₁ δ₂ ε₁ m = m / (1 - δ₂) ∧
      (1 - δ₁) * nonBlindSegTb δ₁ δ₂ ε₁ m = nonBlindRatioWarmup δ₁ δ₂ ε₁ * m ∧
      (1 - δ₂) * (nonBlindSegTa δ₁ ε₁ m + nonBlindSegTb δ₁ δ₂ ε₁ m) = m := by
  have h1 : 1 - δ₁ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  have h2 : 1 - δ₂ ≠ 0 := (sub_pos.mpr hδ₂).ne'
  simp only [nonBlindSegTa_def, nonBlindSegTb_def, nonBlindRatioWarmup_def]
  exact ⟨by field_simp [h1], by field_simp [h1, h2]; ring,
    by field_simp [h1, h2], by field_simp [h1, h2]; ring⟩

/-- General Section V corner point (`\label{Eq:GeneralRates}`, `main.tex` lines 696–699). -/
theorem nonBlindNNCorner_eq {δ₁ : ℝ} (hδ₁ : δ₁ < 1) (δ₂ ε₁ ε₂ : ℝ) :
    nonBlindNNCorner δ₁ δ₂ ε₁ ε₂ =
      (((1 - δ₁) - ε₁ * (1 - δ₂)) / (1 - ε₁ * ε₂ * (1 - δ₂) / (1 - δ₁)),
        (1 - ε₂) * (1 - δ₂) / (1 - ε₁ * ε₂ * (1 - δ₂) / (1 - δ₁))) := by
  have h1 : 1 - δ₁ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  simp only [nonBlindNNCorner_def, quadCorner_def, Prod.mk.injEq]
  exact ⟨by field_simp [h1], by field_simp [h1]⟩

/-- General Section V message ratio $\eta$ (`main.tex` line 703). -/
noncomputable def nonBlindEta (δ₁ δ₂ ε₁ ε₂ : ℝ) : ℝ :=
  ((1 - δ₁) - ε₁ * (1 - δ₂)) / ((1 - ε₂) * (1 - δ₂))

lemma nonBlindEta_def (δ₁ δ₂ ε₁ ε₂ : ℝ) :
    nonBlindEta δ₁ δ₂ ε₁ ε₂ = ((1 - δ₁) - ε₁ * (1 - δ₂)) / ((1 - ε₂) * (1 - δ₂)) := by rfl

/-- Section V condition (`main.tex` lines 706–710) under which $\eta < 1$. -/
theorem nonBlindEta_lt_one_iff {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₂ : δ₂ < 1) (hε₂ : ε₂ < 1) :
    nonBlindEta δ₁ δ₂ ε₁ ε₂ < 1 ↔ (1 - δ₁) / (1 - δ₂) < 1 - ε₂ + ε₁ := by
  have h2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  have he : 0 < 1 - ε₂ := sub_pos.mpr hε₂
  rw [nonBlindEta_def, div_lt_one (mul_pos he h2), div_lt_iff₀ h2]
  constructor <;> intro h <;> nlinarith

/-- Phase II average length $t_2 = \frac{\epsilon_2 \eta m}{1 - \delta_1}$. -/
noncomputable def nonBlindPhase2Len (δ₁ δ₂ ε₁ ε₂ m : ℝ) : ℝ :=
  ε₂ * nonBlindEta δ₁ δ₂ ε₁ ε₂ * m / (1 - δ₁)

lemma nonBlindPhase2Len_def (δ₁ δ₂ ε₁ ε₂ m : ℝ) :
    nonBlindPhase2Len δ₁ δ₂ ε₁ ε₂ m = ε₂ * nonBlindEta δ₁ δ₂ ε₁ ε₂ * m / (1 - δ₁) := by rfl

/-- Section V general total communication time (`main.tex` line 749) and exact rate recovery of
`nonBlindNNCorner`. -/
theorem nonBlind_general_total_time_and_rates {δ₁ δ₂ ε₁ ε₂ m : ℝ}
    (hδ₁ : δ₁ < 1) (hδ₂ : δ₂ < 1) (hε₂ : ε₂ < 1)
    (hden : ε₂ * ((1 - δ₂) / (1 - δ₁)) * ε₁ < 1) (hm : m ≠ 0) :
    let T := nonBlindSegTa δ₁ ε₁ m + nonBlindSegTb δ₁ δ₂ ε₁ m +
      nonBlindPhase2Len δ₁ δ₂ ε₁ ε₂ m
    T = ((1 - δ₁) - ε₁ * ε₂ * (1 - δ₂)) * m / ((1 - ε₂) * (1 - δ₁) * (1 - δ₂)) ∧
      (nonBlindEta δ₁ δ₂ ε₁ ε₂ * m / T, m / T) = nonBlindNNCorner δ₁ δ₂ ε₁ ε₂ := by
  intro T
  have h1 : 0 < 1 - δ₁ := sub_pos.mpr hδ₁
  have h2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  have he : 0 < 1 - ε₂ := sub_pos.mpr hε₂
  have hnum : (1 - δ₁) - ε₁ * ε₂ * (1 - δ₂) ≠ 0 := by
    have hmul := mul_lt_mul_of_pos_right hden h1
    have heq : (ε₂ * ((1 - δ₂) / (1 - δ₁)) * ε₁) * (1 - δ₁) = ε₁ * ε₂ * (1 - δ₂) := by
      field_simp [h1.ne']
    linarith
  have hT : T = ((1 - δ₁) - ε₁ * ε₂ * (1 - δ₂)) * m / ((1 - ε₂) * (1 - δ₁) * (1 - δ₂)) := by
    dsimp [T]
    simp only [nonBlindSegTa_def, nonBlindSegTb_def, nonBlindPhase2Len_def, nonBlindEta_def]
    field_simp [h1.ne', h2.ne', he.ne']; ring
  refine ⟨hT, ?_⟩
  rw [hT, nonBlindNNCorner_def, quadCorner_def, nonBlindEta_def]
  ext <;> dsimp <;> field_simp [h1.ne', h2.ne', he.ne', hnum, hm]

/-- Active slot indicator on `{t : Fin n | t.1 < n₁}` for channel state `s`. -/
def semiBlindActiveA (n n₁ : ℕ) (s : Fin n → Bool) : Fin n → Bool :=
  fun t ↦ decide (t.1 < n₁) && s t

@[simp, grind =]
theorem semiBlindActiveA_apply (n n₁ : ℕ) (s : Fin n → Bool) (t : Fin n) :
    semiBlindActiveA n n₁ s t = (decide (t.1 < n₁) && s t) := by rfl

/-- Active slot indicator on `{t : Fin n | ¬(t.1 < n₁)}` for channel state `s`. -/
def semiBlindActiveB (n n₁ : ℕ) (s : Fin n → Bool) : Fin n → Bool :=
  fun t ↦ decide (¬(t.1 < n₁)) && s t

@[simp, grind =]
theorem semiBlindActiveB_apply (n n₁ : ℕ) (s : Fin n → Bool) (t : Fin n) :
    semiBlindActiveB n n₁ s t = (decide (¬(t.1 < n₁)) && s t) := by rfl

theorem cachedBitCount_semiBlindActiveA (n n₁ : ℕ) (s : Fin n → Bool) :
    cachedBitCount (semiBlindActiveA n n₁ s) =
      ((Finset.univ.filter fun t : Fin n ↦ t.1 < n₁).filter fun t ↦ s t = true).card := by
  simp [cachedBitCount_def, Finset.filter_filter]

theorem cachedBitCount_semiBlindActiveB (n n₁ : ℕ) (s : Fin n → Bool) :
    cachedBitCount (semiBlindActiveB n n₁ s) =
      ((Finset.univ.filter fun t : Fin n ↦ ¬(t.1 < n₁)).filter fun t ↦ s t = true).card := by
  simp [cachedBitCount_def, Finset.filter_filter]

/-- Known-bit mask at $\mathsf{Rx}_1$ for $z = (W_{1|2}, W_2) \in \mathbb{F}_2^{m_1 + m_2}$. -/
def semiBlindMaskRx1 {m₁ m₂ : ℕ} (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) :
    Fin (m₁ + m₂) → Bool := Fin.append (fun ℓ ↦ !e₂ ℓ) e₁

lemma semiBlindMaskRx1_def {m₁ m₂ : ℕ} (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) :
    semiBlindMaskRx1 e₁ e₂ = Fin.append (fun ℓ ↦ !e₂ ℓ) e₁ := by rfl

@[simp]
theorem uncachedBitCount_semiBlindMaskRx1 {m₁ m₂ : ℕ} (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) :
    uncachedBitCount (semiBlindMaskRx1 e₁ e₂) = cachedBitCount e₂ + uncachedBitCount e₁ := by
  simp [semiBlindMaskRx1_def]

/-- Known-bit mask at $\mathsf{Rx}_2$ for $z = (W_{1|2}, W_2) \in \mathbb{F}_2^{m_1 + m_2}$. -/
def semiBlindMaskRx2 (m₁ m₂ : ℕ) : Fin (m₁ + m₂) → Bool :=
  Fin.append (fun _ ↦ true) (fun _ ↦ false)

lemma semiBlindMaskRx2_def (m₁ m₂ : ℕ) :
    semiBlindMaskRx2 m₁ m₂ = Fin.append (fun _ ↦ true) (fun _ ↦ false) := by rfl

@[simp]
theorem uncachedBitCount_semiBlindMaskRx2 (m₁ m₂ : ℕ) :
    uncachedBitCount (semiBlindMaskRx2 m₁ m₂) = m₂ := by simp [semiBlindMaskRx2_def]

/-- Section V two-phase semi-blind random $\mathbb{F}_2$ linear encoder. -/
def semiBlindTwoPhaseEnc (n m₁ m₂ n₁ : ℕ) (A : Fin n → Fin m₁ → ZMod 2)
    (B : Fin n → Fin (m₁ + m₂) → ZMod 2) : NoCSITSemiBlindRx2Encoder n m₁ m₂ where
  encode t w₁c w₁u w₂ _ :=
    if t.1 < n₁ then f2LinearComb (A t) w₁u else f2LinearComb (B t) (Fin.append w₁c w₂)

@[simp, grind =]
theorem semiBlindTwoPhaseEnc_encode (n m₁ m₂ n₁ : ℕ) (A : Fin n → Fin m₁ → ZMod 2)
    (B : Fin n → Fin (m₁ + m₂) → ZMod 2) (t : Fin n) (w₁c w₁u : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₂ : Fin m₁ → Bool) :
    (semiBlindTwoPhaseEnc n m₁ m₂ n₁ A B).encode t w₁c w₁u w₂ e₂ =
      if t.1 < n₁ then f2LinearComb (A t) w₁u else f2LinearComb (B t) (Fin.append w₁c w₂) := by
  rfl

/-- **Section V two-phase semi-blind block decoder** (`NoCSITBlockDecoder`). -/
noncomputable def semiBlindTwoPhaseDec (n m₁ m₂ n₁ : ℕ) (A : Fin n → Fin m₁ → ZMod 2)
    (B : Fin n → Fin (m₁ + m₂) → ZMod 2) : NoCSITBlockDecoder n m₁ m₂ where
  decode₁ y₁ s₁ w₂c e₁ e₂ :=
    let w₁uHat := f2SolveLinearSystem (semiBlindActiveA n n₁ s₁) A y₁ e₂ 0
    let zHat := f2SolveLinearSystem (semiBlindActiveB n n₁ s₁) B y₁
      (semiBlindMaskRx1 e₁ e₂) (Fin.append 0 w₂c)
    (fun ℓ ↦ zHat (Fin.castAdd m₂ ℓ)) + w₁uHat
  decode₂ y₂ s₂ w₁c _e₁ _e₂ :=
    let zHat := f2SolveLinearSystem (semiBlindActiveB n n₁ s₂) B y₂
      (semiBlindMaskRx2 m₁ m₂) (Fin.append w₁c 0)
    fun j ↦ zHat (Fin.natAdd m₁ j)

/-- Exact recovery at $\mathsf{Rx}_1$ for the Section V two-phase semi-blind protocol. -/
theorem semiBlindTwoPhase_estimateW1_eq {n m₁ m₂ n₁ : ℕ}
    {A : Fin n → Fin m₁ → ZMod 2} {B : Fin n → Fin (m₁ + m₂) → ZMod 2}
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (hkerA : f2HasTrivialRestrictedKernel (semiBlindActiveA n n₁ g.s₁) A g.e₂)
    (hkerB : f2HasTrivialRestrictedKernel (semiBlindActiveB n n₁ g.s₁) B
      (semiBlindMaskRx1 g.e₁ g.e₂)) :
    (semiBlindTwoPhaseDec n m₁ m₂ n₁ A B).toDelayedCSITBlockDecoder.estimateW1
      ((semiBlindTwoPhaseEnc n m₁ m₂ n₁ A B).toNoCSITNonBlindEncoder
        |>.toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g) w₂ g = w₁ := by
  rw [NoCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder,
    NoCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
    NoCSITSemiBlindRx2Encoder.transmittedWord_toNoCSITNonBlindEncoder,
    NoCSITBlockDecoder.estimateW1_def]
  dsimp only [semiBlindTwoPhaseDec]
  have hw₁u : f2SolveLinearSystem (semiBlindActiveA n n₁ g.s₁) A
      (blockErasureOutput g.s₁ ((semiBlindTwoPhaseEnc n m₁ m₂ n₁ A B).transmittedWord w₁ w₂ g.e₂))
      g.e₂ 0 = uncachedMsg g.e₂ w₁ := by
    refine f2SolveLinearSystem_eq_of_trivialKernel hkerA (by simp) fun t ht ↦ ?_
    simp only [semiBlindActiveA_apply, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp [ht.1, ht.2]
  have hknownB : cachedMsg (semiBlindMaskRx1 g.e₁ g.e₂) (Fin.append 0 (cachedMsg g.e₁ w₂)) =
      cachedMsg (semiBlindMaskRx1 g.e₁ g.e₂) (Fin.append (cachedMsg g.e₂ w₁) w₂) := by
    rw [semiBlindMaskRx1_def, cachedMsg_append, cachedMsg_append, cachedMsg_zero,
      cachedMsg_cachedMsg]
    congr 1; ext ℓ; simp
  have hz : f2SolveLinearSystem (semiBlindActiveB n n₁ g.s₁) B
      (blockErasureOutput g.s₁ ((semiBlindTwoPhaseEnc n m₁ m₂ n₁ A B).transmittedWord w₁ w₂ g.e₂))
      (semiBlindMaskRx1 g.e₁ g.e₂) (Fin.append 0 (cachedMsg g.e₁ w₂)) =
      Fin.append (cachedMsg g.e₂ w₁) w₂ := by
    refine f2SolveLinearSystem_eq_of_trivialKernel hkerB hknownB fun t ht ↦ ?_
    simp only [semiBlindActiveB_apply, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp [ht.1, ht.2]
  rw [hw₁u, hz]; ext ℓ
  simp only [Pi.add_apply, Fin.append_left]
  exact congrFun (cachedMsg_add_uncachedMsg g.e₂ w₁) ℓ

/-- Exact recovery at $\mathsf{Rx}_2$ for the Section V two-phase semi-blind protocol. -/
theorem semiBlindTwoPhase_estimateW2_eq {n m₁ m₂ n₁ : ℕ}
    {A : Fin n → Fin m₁ → ZMod 2} {B : Fin n → Fin (m₁ + m₂) → ZMod 2}
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (hkerB : f2HasTrivialRestrictedKernel (semiBlindActiveB n n₁ g.s₂) B
      (semiBlindMaskRx2 m₁ m₂)) :
    (semiBlindTwoPhaseDec n m₁ m₂ n₁ A B).toDelayedCSITBlockDecoder.estimateW2
      ((semiBlindTwoPhaseEnc n m₁ m₂ n₁ A B).toNoCSITNonBlindEncoder
        |>.toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g) w₁ g = w₂ := by
  rw [NoCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder,
    NoCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
    NoCSITSemiBlindRx2Encoder.transmittedWord_toNoCSITNonBlindEncoder,
    NoCSITBlockDecoder.estimateW2_def]
  dsimp only [semiBlindTwoPhaseDec]
  have hz : f2SolveLinearSystem (semiBlindActiveB n n₁ g.s₂) B
      (blockErasureOutput g.s₂ ((semiBlindTwoPhaseEnc n m₁ m₂ n₁ A B).transmittedWord w₁ w₂ g.e₂))
      (semiBlindMaskRx2 m₁ m₂) (Fin.append (cachedMsg g.e₂ w₁) 0) =
      Fin.append (cachedMsg g.e₂ w₁) w₂ := by
    refine f2SolveLinearSystem_eq_of_trivialKernel hkerB (by simp [semiBlindMaskRx2_def])
      fun t ht ↦ ?_
    simp only [semiBlindActiveB_apply, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp [ht.1, ht.2]
  rw [hz]; ext j; simp

/-- Uniform product-ensemble error bound `3 * (1 / 2) ^ d` for the Section V semi-blind protocol. -/
theorem semiBlindTwoPhase_ensemble_error_le {n m₁ m₂ n₁ d : ℕ}
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (hd1A : uncachedBitCount g.e₂ + d ≤ cachedBitCount (semiBlindActiveA n n₁ g.s₁))
    (hd1B : cachedBitCount g.e₂ + uncachedBitCount g.e₁ + d ≤
      cachedBitCount (semiBlindActiveB n n₁ g.s₁))
    (hd2B : m₂ + d ≤ cachedBitCount (semiBlindActiveB n n₁ g.s₂)) :
    (Fintype.card ((Fin n → Fin m₁ → ZMod 2) × (Fin n → Fin (m₁ + m₂) → ZMod 2)) : ℝ)⁻¹ *
      ∑ p : (Fin n → Fin m₁ → ZMod 2) × (Fin n → Fin (m₁ + m₂) → ZMod 2),
        (rx1ErrorIndicator
            ((semiBlindTwoPhaseEnc n m₁ m₂ n₁ p.1 p.2).toNoCSITNonBlindEncoder
              |>.toDelayedCSITNonBlindEncoder)
            (semiBlindTwoPhaseDec n m₁ m₂ n₁ p.1 p.2).toDelayedCSITBlockDecoder w₁ w₂ g +
          rx2ErrorIndicator
            ((semiBlindTwoPhaseEnc n m₁ m₂ n₁ p.1 p.2).toNoCSITNonBlindEncoder
              |>.toDelayedCSITNonBlindEncoder)
            (semiBlindTwoPhaseDec n m₁ m₂ n₁ p.1 p.2).toDelayedCSITBlockDecoder w₁ w₂ g) ≤
      3 * (1 / 2 : ℝ) ^ d := by
  classical
  exact avg_prod_le_three _ _ _ _
    (fun p ↦ add_le_add
      (rx1ErrorIndicator_le_boole₂ _ _ w₁ w₂ g (semiBlindTwoPhase_estimateW1_eq w₁ w₂ g))
      (rx2ErrorIndicator_le_boole _ _ w₁ w₂ g (semiBlindTwoPhase_estimateW2_eq w₁ w₂ g)))
    (avg_not_trivialKernel_le_pow _ g.e₂ hd1A)
    (avg_not_trivialKernel_le_pow _ (semiBlindMaskRx1 g.e₁ g.e₂) (by simpa using hd1B))
    (avg_not_trivialKernel_le_pow _ (semiBlindMaskRx2 m₁ m₂) (by simpa using hd2B))

end SectionVSemiBlindProtocol

/-! ### 3. Appendix B: Single-Phase Blind Protocol -/

section AppendixBBlindProtocol

/-- Appendix B symmetric corner formula (`\label{Eq:Symmetric_Rates}`, `main.tex` line 913). -/
theorem nonBlindNNCorner_symmetric {δ ε : ℝ} (hδ : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    nonBlindNNCorner δ δ ε ε = ((1 - δ) / (1 + ε), (1 - δ) / (1 + ε)) := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ).ne'
  have h1ε : 1 + ε ≠ 0 := by linarith
  rw [nonBlindNNCorner_def, quadCorner_def, div_self h1δ]
  ext <;> simp only [div_eq_div_iff (by nlinarith : 1 - ε * 1 * ε ≠ 0) h1ε] <;> ring

/-- Known-bit mask at $\mathsf{Rx}_1$ for $(W_1, W_2)$ in the single-phase blind protocol. -/
def blindMaskRx1 (m₁ : ℕ) {m₂ : ℕ} (e₁ : Fin m₂ → Bool) : Fin (m₁ + m₂) → Bool :=
  Fin.append (fun _ ↦ false) e₁

lemma blindMaskRx1_def (m₁ : ℕ) {m₂ : ℕ} (e₁ : Fin m₂ → Bool) :
    blindMaskRx1 m₁ e₁ = Fin.append (fun _ ↦ false) e₁ := by rfl

@[simp]
theorem uncachedBitCount_blindMaskRx1 (m₁ : ℕ) {m₂ : ℕ} (e₁ : Fin m₂ → Bool) :
    uncachedBitCount (blindMaskRx1 m₁ e₁) = m₁ + uncachedBitCount e₁ := by
  simp [blindMaskRx1_def]

/-- Known-bit mask at $\mathsf{Rx}_2$ for $(W_1, W_2)$ in the single-phase blind protocol. -/
def blindMaskRx2 {m₁ : ℕ} (m₂ : ℕ) (e₂ : Fin m₁ → Bool) : Fin (m₁ + m₂) → Bool :=
  Fin.append e₂ (fun _ ↦ false)

lemma blindMaskRx2_def {m₁ : ℕ} (m₂ : ℕ) (e₂ : Fin m₁ → Bool) :
    blindMaskRx2 m₂ e₂ = Fin.append e₂ (fun _ ↦ false) := by rfl

@[simp]
theorem uncachedBitCount_blindMaskRx2 {m₁ : ℕ} (m₂ : ℕ) (e₂ : Fin m₁ → Bool) :
    uncachedBitCount (blindMaskRx2 m₂ e₂) = uncachedBitCount e₂ + m₂ := by
  simp [blindMaskRx2_def]

/-- Single-phase blind random $\mathbb{F}_2$ linear encoder (`NoCSITBlindEncoder`). -/
def blindSinglePhaseEnc (n m₁ m₂ : ℕ) (B : Fin n → Fin (m₁ + m₂) → ZMod 2) :
    NoCSITBlindEncoder n m₁ m₂ where
  encode t w₁ w₂ := f2LinearComb (B t) (Fin.append w₁ w₂)

@[simp, grind =]
theorem blindSinglePhaseEnc_encode (n m₁ m₂ : ℕ) (B : Fin n → Fin (m₁ + m₂) → ZMod 2)
    (t : Fin n) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) :
    (blindSinglePhaseEnc n m₁ m₂ B).encode t w₁ w₂ = f2LinearComb (B t) (Fin.append w₁ w₂) := by
  rfl

/-- **Appendix B single-phase blind block decoder** (`NoCSITBlockDecoder`). -/
noncomputable def blindSinglePhaseDec (n m₁ m₂ : ℕ) (B : Fin n → Fin (m₁ + m₂) → ZMod 2) :
    NoCSITBlockDecoder n m₁ m₂ where
  decode₁ y₁ s₁ w₂c e₁ _e₂ :=
    let zHat := f2SolveLinearSystem s₁ B y₁ (blindMaskRx1 m₁ e₁) (Fin.append 0 w₂c)
    fun ℓ ↦ zHat (Fin.castAdd m₂ ℓ)
  decode₂ y₂ s₂ w₁c _e₁ e₂ :=
    let zHat := f2SolveLinearSystem s₂ B y₂ (blindMaskRx2 m₂ e₂) (Fin.append w₁c 0)
    fun j ↦ zHat (Fin.natAdd m₁ j)

/-- Exact recovery at $\mathsf{Rx}_1$ for `blindSinglePhaseEnc` / `blindSinglePhaseDec`. -/
theorem blindSinglePhase_estimateW1_eq {n m₁ m₂ : ℕ} {B : Fin n → Fin (m₁ + m₂) → ZMod 2}
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (hker : f2HasTrivialRestrictedKernel g.s₁ B (blindMaskRx1 m₁ g.e₁)) :
    (blindSinglePhaseDec n m₁ m₂ B).toDelayedCSITBlockDecoder.estimateW1
      ((blindSinglePhaseEnc n m₁ m₂ B).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g)
      w₂ g = w₁ := by
  rw [NoCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder,
    NoCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
    NoCSITBlockDecoder.estimateW1_def]
  dsimp only [blindSinglePhaseDec]
  have hz : f2SolveLinearSystem g.s₁ B
      (blockErasureOutput g.s₁ ((blindSinglePhaseEnc n m₁ m₂ B).transmittedWord w₁ w₂))
      (blindMaskRx1 m₁ g.e₁) (Fin.append 0 (cachedMsg g.e₁ w₂)) = Fin.append w₁ w₂ := by
    refine f2SolveLinearSystem_eq_of_trivialKernel hker (by simp [blindMaskRx1_def]) fun t ht ↦ ?_
    simp [ht]
  rw [hz]; ext ℓ; simp

/-- Exact recovery at $\mathsf{Rx}_2$ for `blindSinglePhaseEnc` / `blindSinglePhaseDec`. -/
theorem blindSinglePhase_estimateW2_eq {n m₁ m₂ : ℕ} {B : Fin n → Fin (m₁ + m₂) → ZMod 2}
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (hker : f2HasTrivialRestrictedKernel g.s₂ B (blindMaskRx2 m₂ g.e₂)) :
    (blindSinglePhaseDec n m₁ m₂ B).toDelayedCSITBlockDecoder.estimateW2
      ((blindSinglePhaseEnc n m₁ m₂ B).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g)
      w₁ g = w₂ := by
  rw [NoCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder,
    NoCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
    NoCSITBlockDecoder.estimateW2_def]
  dsimp only [blindSinglePhaseDec]
  have hz : f2SolveLinearSystem g.s₂ B
      (blockErasureOutput g.s₂ ((blindSinglePhaseEnc n m₁ m₂ B).transmittedWord w₁ w₂))
      (blindMaskRx2 m₂ g.e₂) (Fin.append (cachedMsg g.e₂ w₁) 0) = Fin.append w₁ w₂ := by
    refine f2SolveLinearSystem_eq_of_trivialKernel hker (by simp [blindMaskRx2_def]) fun t ht ↦ ?_
    simp [ht]
  rw [hz]; ext j; simp

/-- Uniform-ensemble error bound `2 * (1 / 2) ^ d` for the single-phase blind random linear code. -/
theorem blindSinglePhase_ensemble_error_le {n m₁ m₂ d : ℕ}
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (hd1 : m₁ + uncachedBitCount g.e₁ + d ≤ cachedBitCount g.s₁)
    (hd2 : uncachedBitCount g.e₂ + m₂ + d ≤ cachedBitCount g.s₂) :
    (Fintype.card (Fin n → Fin (m₁ + m₂) → ZMod 2) : ℝ)⁻¹ *
      ∑ B : Fin n → Fin (m₁ + m₂) → ZMod 2,
        (rx1ErrorIndicator (blindSinglePhaseEnc n m₁ m₂ B).toDelayedCSITNonBlindEncoder
            (blindSinglePhaseDec n m₁ m₂ B).toDelayedCSITBlockDecoder w₁ w₂ g +
          rx2ErrorIndicator (blindSinglePhaseEnc n m₁ m₂ B).toDelayedCSITNonBlindEncoder
            (blindSinglePhaseDec n m₁ m₂ B).toDelayedCSITBlockDecoder w₁ w₂ g) ≤
      2 * (1 / 2 : ℝ) ^ d := by
  classical
  exact avg_le_of_pointwise_sum₂ _ _ _
    (fun B ↦ add_le_add
      (rx1ErrorIndicator_le_boole _ _ w₁ w₂ g (blindSinglePhase_estimateW1_eq w₁ w₂ g))
      (rx2ErrorIndicator_le_boole _ _ w₁ w₂ g (blindSinglePhase_estimateW2_eq w₁ w₂ g)))
    (avg_not_trivialKernel_le_pow g.s₁ (blindMaskRx1 m₁ g.e₁) (by simpa using hd1))
    (avg_not_trivialKernel_le_pow g.s₂ (blindMaskRx2 m₂ g.e₂) (by simpa using hd2))

end AppendixBBlindProtocol

/-! ### 4. Appendix C: Blind Inner-Bound Protocol -/

section AppendixCBlindInnerProtocol

/-- Outer-bound corner point at $\epsilon_1 = 0$. -/
theorem nonBlindNNCorner_eps1_zero {δ₁ : ℝ} (hδ₁ : δ₁ < 1) (δ₂ ε₂ : ℝ) :
    nonBlindNNCorner δ₁ δ₂ 0 ε₂ = (1 - δ₁, (1 - ε₂) * (1 - δ₂)) := by
  have h1 : 1 - δ₁ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  simp only [nonBlindNNCorner_def, quadCorner_def, mul_zero, zero_mul, sub_zero, div_one,
    Prod.mk.injEq, true_and]
  field_simp [h1]

/-- Blind inner-bound message ratio $\eta = \frac{1}{(1 - \epsilon_2)(1 - \delta_2)}$. -/
noncomputable def blindInnerEta (δ₂ ε₂ : ℝ) : ℝ := 1 / ((1 - ε₂) * (1 - δ₂))

lemma blindInnerEta_def (δ₂ ε₂ : ℝ) : blindInnerEta δ₂ ε₂ = 1 / ((1 - ε₂) * (1 - δ₂)) := by rfl

/-- Phase I duration $t_1 = \eta m$ for the blind inner-bound protocol. -/
noncomputable def blindInnerT1 (δ₂ ε₂ m : ℝ) : ℝ := blindInnerEta δ₂ ε₂ * m

lemma blindInnerT1_def (δ₂ ε₂ m : ℝ) : blindInnerT1 δ₂ ε₂ m = blindInnerEta δ₂ ε₂ * m := by rfl

/-- Phase II duration $t_2 = \frac{\delta_1}{1 - \delta_1} \eta m$ for the blind inner bound. -/
noncomputable def blindInnerT2 (δ₁ δ₂ ε₂ m : ℝ) : ℝ :=
  (δ₁ / (1 - δ₁)) * blindInnerEta δ₂ ε₂ * m

lemma blindInnerT2_def (δ₁ δ₂ ε₂ m : ℝ) :
    blindInnerT2 δ₁ δ₂ ε₂ m = (δ₁ / (1 - δ₁)) * blindInnerEta δ₂ ε₂ * m := by rfl

/-- Appendix C equation balances (`main.tex` lines 957–971) and achieved corner
`blindNNInnerCorner δ₁ δ₂ ε₂`. -/
theorem blindInner_total_time_and_rates {δ₁ δ₂ ε₂ m : ℝ}
    (hδ₁ : δ₁ < 1) (hδ₂ : δ₂ < 1) (hε₂ : ε₂ < 1) (hm : m ≠ 0) :
    let T := blindInnerT1 δ₂ ε₂ m + blindInnerT2 δ₁ δ₂ ε₂ m
    (1 - ε₂) * (1 - δ₂) * blindInnerT1 δ₂ ε₂ m = m ∧
      T = blindInnerEta δ₂ ε₂ * m / (1 - δ₁) ∧
      (blindInnerEta δ₂ ε₂ * m / T, m / T) = blindNNInnerCorner δ₁ δ₂ ε₂ := by
  intro T
  have h1 : 1 - δ₁ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  have h2 : 1 - δ₂ ≠ 0 := (sub_pos.mpr hδ₂).ne'
  have he : 1 - ε₂ ≠ 0 := (sub_pos.mpr hε₂).ne'
  have hT : T = blindInnerEta δ₂ ε₂ * m / (1 - δ₁) := by
    dsimp [T]; simp only [blindInnerT1_def, blindInnerT2_def]; field_simp [h1]; ring
  refine ⟨?_, hT, ?_⟩
  · simp only [blindInnerT1_def, blindInnerEta_def]; field_simp [h2, he]
  · rw [hT, blindInnerEta_def, blindNNInnerCorner_def]
    ext <;> dsimp <;> field_simp [h1, h2, he, hm]

/-- Phase I known-bit mask at $\mathsf{Rx}_1$ in Appendix C (`m₁ ≤ n`). -/
def blindInnerKnown1 {n m₁ : ℕ} (hm₁ : m₁ ≤ n) (s₁ : Fin n → Bool) : Fin m₁ → Bool :=
  fun ℓ ↦ s₁ (Fin.castLE hm₁ ℓ)

@[simp, grind =]
theorem blindInnerKnown1_apply {n m₁ : ℕ} (hm₁ : m₁ ≤ n) (s₁ : Fin n → Bool) (ℓ : Fin m₁) :
    blindInnerKnown1 hm₁ s₁ ℓ = s₁ (Fin.castLE hm₁ ℓ) := by rfl

/-- Phase I active-equation mask at $\mathsf{Rx}_2$ in Appendix C (`m₁ ≤ n`). -/
def blindInnerActive2 {n m₁ : ℕ} (hm₁ : m₁ ≤ n) (e₂ : Fin m₁ → Bool) (s₂ : Fin n → Bool) :
    Fin m₁ → Bool := fun ℓ ↦ e₂ ℓ && s₂ (Fin.castLE hm₁ ℓ)

@[simp, grind =]
theorem blindInnerActive2_apply {n m₁ : ℕ} (hm₁ : m₁ ≤ n) (e₂ : Fin m₁ → Bool)
    (s₂ : Fin n → Bool) (ℓ : Fin m₁) :
    blindInnerActive2 hm₁ e₂ s₂ ℓ = (e₂ ℓ && s₂ (Fin.castLE hm₁ ℓ)) := by rfl

theorem uncachedBitCount_blindInnerKnown1 {n m₁ : ℕ} (hm₁ : m₁ ≤ n) (s₁ : Fin n → Bool) :
    uncachedBitCount (blindInnerKnown1 hm₁ s₁) =
      (Finset.univ.filter fun ℓ : Fin m₁ ↦ (!s₁ (Fin.castLE hm₁ ℓ)) = true).card := by
  simp [uncachedBitCount_def]

theorem cachedBitCount_blindInnerActive2 {n m₁ : ℕ} (hm₁ : m₁ ≤ n) (e₂ : Fin m₁ → Bool)
    (s₂ : Fin n → Bool) :
    cachedBitCount (blindInnerActive2 hm₁ e₂ s₂) =
      (Finset.univ.filter fun ℓ : Fin m₁ ↦
        (e₂ ℓ && s₂ (Fin.castLE hm₁ ℓ)) = true).card := by
  simp only [cachedBitCount_def, blindInnerActive2_apply]

/-- **Appendix C two-phase blind encoder** (`NoCSITBlindEncoder`). -/
def blindInnerEnc {n m₁ m₂ : ℕ} (_hm₁ : m₁ ≤ n) (A : Fin m₁ → Fin m₂ → ZMod 2)
    (B : Fin n → Fin m₁ → ZMod 2) : NoCSITBlindEncoder n m₁ m₂ where
  encode t w₁ w₂ :=
    if ht : t.1 < m₁ then w₁ ⟨t.1, ht⟩ + f2LinearComb (A ⟨t.1, ht⟩) w₂
    else f2LinearComb (B t) w₁

@[simp, grind =]
theorem blindInnerEnc_encode {n m₁ m₂ : ℕ} (hm₁ : m₁ ≤ n) (A : Fin m₁ → Fin m₂ → ZMod 2)
    (B : Fin n → Fin m₁ → ZMod 2) (t : Fin n) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) :
    (blindInnerEnc hm₁ A B).encode t w₁ w₂ =
      if ht : t.1 < m₁ then w₁ ⟨t.1, ht⟩ + f2LinearComb (A ⟨t.1, ht⟩) w₂
      else f2LinearComb (B t) w₁ := by rfl

/-- **Appendix C two-phase blind block decoder** (`NoCSITBlockDecoder`). -/
noncomputable def blindInnerDec {n m₁ m₂ : ℕ} (hm₁ : m₁ ≤ n) (A : Fin m₁ → Fin m₂ → ZMod 2)
    (B : Fin n → Fin m₁ → ZMod 2) : NoCSITBlockDecoder n m₁ m₂ where
  decode₁ y₁ s₁ w₂c _e₁ _e₂ :=
    let knownVal₁ : Fin m₁ → ZMod 2 := fun ℓ ↦
      if s₁ (Fin.castLE hm₁ ℓ) then y₁ (Fin.castLE hm₁ ℓ) + f2LinearComb (A ℓ) w₂c else 0
    f2SolveLinearSystem (semiBlindActiveB n m₁ s₁) B y₁ (blindInnerKnown1 hm₁ s₁) knownVal₁
  decode₂ y₂ s₂ w₁c _e₁ e₂ :=
    let rhs₂ : Fin m₁ → ZMod 2 := fun ℓ ↦ y₂ (Fin.castLE hm₁ ℓ) + w₁c ℓ
    f2SolveLinearSystem (blindInnerActive2 hm₁ e₂ s₂) A rhs₂ (fun _ ↦ false) 0

/-- Exact recovery at $\mathsf{Rx}_1$ for `blindInnerEnc` / `blindInnerDec` when $W_{2|1} = W_2$. -/
theorem blindInner_estimateW1_eq {n m₁ m₂ : ℕ} (hm₁ : m₁ ≤ n)
    {A : Fin m₁ → Fin m₂ → ZMod 2} {B : Fin n → Fin m₁ → ZMod 2}
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (he₁ : g.e₁ = fun _ ↦ true)
    (hkerB : f2HasTrivialRestrictedKernel (semiBlindActiveB n m₁ g.s₁) B
      (blindInnerKnown1 hm₁ g.s₁)) :
    (blindInnerDec hm₁ A B).toDelayedCSITBlockDecoder.estimateW1
      ((blindInnerEnc hm₁ A B).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g) w₂ g =
      w₁ := by
  rw [NoCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder,
    NoCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
    NoCSITBlockDecoder.estimateW1_def]
  dsimp only [blindInnerDec]
  refine f2SolveLinearSystem_eq_of_trivialKernel hkerB ?_ fun t ht ↦ ?_
  · ext ℓ
    rw [he₁, cachedMsg_const_true]
    cases hs : g.s₁ (Fin.castLE hm₁ ℓ) with
    | false => simp [hs]
    | true =>
      have hlt : (Fin.castLE hm₁ ℓ).1 < m₁ := ℓ.2
      have hfin : (⟨(Fin.castLE hm₁ ℓ).1, hlt⟩ : Fin m₁) = ℓ := Fin.ext rfl
      simp only [cachedMsg_apply, blindInnerKnown1_apply, hs, erasureSymbol_true, ↓reduceIte,
        blockErasureOutput_apply, NoCSITBlindEncoder.transmittedWord_apply,
        blindInnerEnc_encode, hlt, ↓reduceDIte, hfin]
      exact f2XorCancelRight (w₁ ℓ) (f2LinearComb (A ℓ) w₂)
  · simp only [semiBlindActiveB_apply, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp [ht.1, ht.2]

/-- Exact recovery at $\mathsf{Rx}_2$ for `blindInnerEnc` / `blindInnerDec`. -/
theorem blindInner_estimateW2_eq {n m₁ m₂ : ℕ} (hm₁ : m₁ ≤ n)
    {A : Fin m₁ → Fin m₂ → ZMod 2} {B : Fin n → Fin m₁ → ZMod 2}
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (hkerA : f2HasTrivialRestrictedKernel (blindInnerActive2 hm₁ g.e₂ g.s₂) A (fun _ ↦ false)) :
    (blindInnerDec hm₁ A B).toDelayedCSITBlockDecoder.estimateW2
      ((blindInnerEnc hm₁ A B).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g) w₁ g =
      w₂ := by
  rw [NoCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder,
    NoCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
    NoCSITBlockDecoder.estimateW2_def]
  dsimp only [blindInnerDec]
  refine f2SolveLinearSystem_eq_of_trivialKernel hkerA (by simp) fun ℓ hℓ ↦ ?_
  simp only [blindInnerActive2_apply, Bool.and_eq_true] at hℓ
  have hlt : (Fin.castLE hm₁ ℓ).1 < m₁ := ℓ.2
  have hfin : (⟨(Fin.castLE hm₁ ℓ).1, hlt⟩ : Fin m₁) = ℓ := Fin.ext rfl
  simp only [blockErasureOutput_apply, hℓ.2, erasureSymbol_true,
    NoCSITBlindEncoder.transmittedWord_apply, blindInnerEnc_encode, hlt, ↓reduceDIte, hfin,
    cachedMsg_apply, hℓ.1]
  exact f2XorCancelLeft (w₁ ℓ) (f2LinearComb (A ℓ) w₂)

/-- Uniform product-ensemble error bound `2 * (1 / 2) ^ d` for the Appendix C two-phase blind
protocol on any channel/cache realization `g` with `g.e₁ = fun _ ↦ true` and rank margins `d`. -/
theorem blindInner_ensemble_error_le {n m₁ m₂ d : ℕ} (hm₁ : m₁ ≤ n)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (he₁ : g.e₁ = fun _ ↦ true)
    (hd1 : uncachedBitCount (blindInnerKnown1 hm₁ g.s₁) + d ≤
      cachedBitCount (semiBlindActiveB n m₁ g.s₁))
    (hd2 : m₂ + d ≤ cachedBitCount (blindInnerActive2 hm₁ g.e₂ g.s₂)) :
    (Fintype.card ((Fin m₁ → Fin m₂ → ZMod 2) × (Fin n → Fin m₁ → ZMod 2)) : ℝ)⁻¹ *
      ∑ p : (Fin m₁ → Fin m₂ → ZMod 2) × (Fin n → Fin m₁ → ZMod 2),
        (rx1ErrorIndicator (blindInnerEnc hm₁ p.1 p.2).toDelayedCSITNonBlindEncoder
            (blindInnerDec hm₁ p.1 p.2).toDelayedCSITBlockDecoder w₁ w₂ g +
          rx2ErrorIndicator (blindInnerEnc hm₁ p.1 p.2).toDelayedCSITNonBlindEncoder
            (blindInnerDec hm₁ p.1 p.2).toDelayedCSITBlockDecoder w₁ w₂ g) ≤
      2 * (1 / 2 : ℝ) ^ d := by
  classical
  exact avg_prod_le_two _ _ _
    (fun p ↦ add_le_add
      (rx1ErrorIndicator_le_boole _ _ w₁ w₂ g (blindInner_estimateW1_eq hm₁ w₁ w₂ g he₁))
      (rx2ErrorIndicator_le_boole _ _ w₁ w₂ g (blindInner_estimateW2_eq hm₁ w₁ w₂ g)))
    (avg_not_trivialKernel_le_pow _ (blindInnerKnown1 hm₁ g.s₁) hd1)
    (avg_not_trivialKernel_le_pow _ (fun _ : Fin m₂ ↦ false) (by simpa using hd2))

end AppendixCBlindInnerProtocol

end Papers.arxiv_2105_00323

end

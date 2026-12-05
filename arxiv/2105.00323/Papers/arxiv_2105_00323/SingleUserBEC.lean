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

public import Papers.arxiv_2105_00323.Concentration

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asymptotic Rate-Backoff Helpers and Single-User BEC Axial Corner Achievability

This module establishes:

1. **Asymptotic rate-backoff and limit helpers**: `tendsto_const_div_nat_atTop`,
   `tendsto_floor_mul_div_atTop`, `tendsto_pow_half_floor_atTop`, and
   `mem_closure_of_scale_one_sub_mem`.
2. **Operational single-user BEC axial corners**: `(1 - δ₁, 0)` and `(0, 1 - δ₂)` belong to the
   weakest operational capacity region `operationalCapacityNoCSITBlind` (and hence to all 10
   operational capacity regions by the Section II hierarchy inclusions).

## Source correspondence

In `main.tex`:
- `\label{Section:Problem_BIC}` (lines 302–310) and `\label{Section:Achievability_NonBlind}`
  (lines 689–693): operational achievability of the single-user BEC corner points
  $(1 - \delta_1, 0)$ and $(0, 1 - \delta_2)$ without CSIT or cache-index knowledge.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Asymptotic scaling and limit helpers -/

section LimitHelpers

/-- For any constant `K : ℝ`, `K / n → 0` as `n → ∞` in `ℕ`. -/
theorem tendsto_const_div_nat_atTop (K : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ K / (n : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (|K| / ε) + 1, fun n hn ↦ ?_⟩
  have hceil : |K| / ε ≤ (Nat.ceil (|K| / ε) : ℝ) := Nat.le_ceil _
  have hn_ge : (Nat.ceil (|K| / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) ≤ (Nat.ceil (|K| / ε) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
  have hmul : |K| ≤ ε * (Nat.ceil (|K| / ε) : ℝ) := by
    have := (div_le_iff₀ hε).mp hceil
    linarith
  nlinarith

/-- For `0 ≤ r`, `⌊r * n⌋₊ / n → r` as `n → ∞`. -/
theorem tendsto_floor_mul_div_atTop {r : ℝ} (hr : 0 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦ ((Nat.floor (r * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds r) := by
  have hlow_lim : Filter.Tendsto (fun n : ℕ ↦ r - 1 / (n : ℝ)) Filter.atTop (nhds r) := by
    simpa using (tendsto_const_nhds (x := r)).sub (tendsto_const_div_nat_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfl : r * (n : ℝ) - 1 ≤ ((Nat.floor (r * (n : ℝ)) : ℕ) : ℝ) :=
      (Nat.sub_one_lt_floor (r * (n : ℝ))).le
    calc
      r - 1 / (n : ℝ) = (r * (n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ ((Nat.floor (r * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hfl hn_pos.le
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfu : ((Nat.floor (r * (n : ℝ)) : ℕ) : ℝ) ≤ r * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hr hn_pos.le)
    exact (div_le_iff₀ hn_pos).mpr hfu

/-- For `0 < c`, `(1 / 2) ^ ⌊c * n⌋₊ → 0` as `n → ∞`. -/
theorem tendsto_pow_half_floor_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ Nat.floor (c * (n : ℝ)))
      Filter.atTop (nhds 0) := by
  have hgeom : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hfl : Filter.Tendsto (fun n : ℕ ↦ Nat.floor (c * (n : ℝ))) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil ((B : ℝ) / c), fun n hn ↦ Nat.le_floor ?_⟩
    have h1 : (B : ℝ) / c ≤ (Nat.ceil ((B : ℝ) / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((B : ℝ) / c) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have := (div_le_iff₀ hc).mp (h1.trans h2)
    linarith
  exact hgeom.comp hfl

/-- Radial backoff closure criterion: if `((1 - τ) * R.1, (1 - τ) * R.2) ∈ S` for all
`τ ∈ (0, 1)`, then `R ∈ closure S`. -/
theorem mem_closure_of_scale_one_sub_mem {S : Set (ℝ × ℝ)} {R : ℝ × ℝ}
    (hscale : ∀ τ : ℝ, 0 < τ → τ < 1 → ((1 - τ) * R.1, (1 - τ) * R.2) ∈ S) :
    R ∈ closure S := by
  let τ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hτ_lim : Filter.Tendsto τ Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (1 / ε), fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hk_pos), div_lt_iff₀ hk_pos]
    have h1 : 1 / ε ≤ (k : ℝ) := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hk)
    have h2 : 1 ≤ ε * (k : ℝ) := by
      have := (div_le_iff₀ hε).mp h1
      linarith
    nlinarith
  have hseq_lim :
      Filter.Tendsto (fun k : ℕ ↦ ((1 - τ k) * R.1, (1 - τ k) * R.2)) Filter.atTop (nhds R) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 - τ k) * R.1) Filter.atTop (nhds R.1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hτ_lim).mul
        (tendsto_const_nhds (x := R.1))
      simpa using h
    have h2 : Filter.Tendsto (fun k : ℕ ↦ (1 - τ k) * R.2) Filter.atTop (nhds R.2) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hτ_lim).mul
        (tendsto_const_nhds (x := R.2))
      simpa using h
    exact h1.prodMk_nhds h2
  refine mem_closure_of_tendsto hseq_lim (Filter.Eventually.of_forall fun k ↦ hscale (τ k) ?_ ?_)
  · dsimp [τ]; positivity
  · dsimp [τ]
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

end LimitHelpers

/-! ### 2. Single-user BEC axial corners `(1 - δ₁, 0)` and `(0, 1 - δ₂)` -/

section BECCorners

/-- Operational NN-blind achievability of `(r, 0)` for every `0 ≤ r < 1 - δ₁` via random
$\mathbb{F}_2$ linear coding over `Fin n → Fin ⌊r n⌋₊ → ZMod 2` and Chebyshev concentration on
`g.s₁`. -/
theorem isAchievableNoCSITBlind_rx1_lt {δ₁ δ₂ ε₁ ε₂ r : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1 - δ₁) :
    IsAchievableNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 (r, 0) := by
  let γ : ℝ := (1 - δ₁ - r) / 3
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let m₁ : ℕ → ℕ := fun n ↦ Nat.floor (r * (n : ℝ))
  let d : ℕ → ℕ := fun n ↦ Nat.floor (γ * (n : ℝ))
  let mkEnc (n : ℕ) (M : Fin n → Fin (m₁ n) → ZMod 2) : NoCSITBlindEncoder n (m₁ n) 0 :=
    ⟨fun t w₁ _ ↦ f2LinearComb (M t) w₁⟩
  let mkDec (n : ℕ) (M : Fin n → Fin (m₁ n) → ZMod 2) : NoCSITBlockDecoder n (m₁ n) 0 :=
    ⟨fun y₁ s₁ _ _ _ ↦ f2SolveLinearSystem s₁ M y₁ (fun _ ↦ false) 0, fun _ _ _ _ _ ↦ 0⟩
  have hex_code : ∀ n : ℕ, 1 ≤ n →
      ∃ M : Fin n → Fin (m₁ n) → ZMod 2,
        rx1AvgErrorProb (mkEnc n M).toDelayedCSITNonBlindEncoder
          (mkDec n M).toDelayedCSITBlockDecoder
          δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤
          (1 / 2 : ℝ) ^ d n + 2 * ((1 / (4 * γ ^ 2)) / (n : ℝ)) ∧
        rx2AvgErrorProb (mkEnc n M).toDelayedCSITNonBlindEncoder
          (mkDec n M).toDelayedCSITBlockDecoder
          δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤
          (1 / 2 : ℝ) ^ d n + 2 * ((1 / (4 * γ ^ 2)) / (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let good : GlobalStateCache n (m₁ n) 0 → Prop := fun g ↦ m₁ n + d n ≤ cachedBitCount g.s₁
    refine exists_code_of_typical_ensemble_bound
      (fun M ↦ (mkEnc n M).toDelayedCSITNonBlindEncoder)
      (fun M ↦ (mkDec n M).toDelayedCSITBlockDecoder)
      δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 good (by positivity) ?_ ?_
    · intro w₁ w₂ g hg
      have hrx2_zero (M : Fin n → Fin (m₁ n) → ZMod 2) :
          rx2ErrorIndicator (mkEnc n M).toDelayedCSITNonBlindEncoder
            (mkDec n M).toDelayedCSITBlockDecoder w₁ w₂ g = 0 := by
        refine rx2ErrorIndicator_eq_zero_of_estimateW2 _ _ w₁ w₂ g ?_
        ext i; exact i.elim0
      have hrx1_le (M : Fin n → Fin (m₁ n) → ZMod 2) :
          rx1ErrorIndicator (mkEnc n M).toDelayedCSITNonBlindEncoder
            (mkDec n M).toDelayedCSITBlockDecoder w₁ w₂ g ≤
            if ¬f2HasTrivialRestrictedKernel g.s₁ M (fun _ ↦ false) then 1 else 0 := by
        by_cases hker : f2HasTrivialRestrictedKernel g.s₁ M (fun _ ↦ false)
        · simp only [hker, not_true_eq_false, ↓reduceIte]
          suffices rx1ErrorIndicator (mkEnc n M).toDelayedCSITNonBlindEncoder
              (mkDec n M).toDelayedCSITBlockDecoder w₁ w₂ g = 0 by linarith
          refine rx1ErrorIndicator_eq_zero_of_estimateW1 _ _ w₁ w₂ g ?_
          rw [NoCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder,
            NoCSITBlockDecoder.estimateW1_def]
          dsimp only [mkDec]
          refine f2SolveLinearSystem_eq_of_trivialKernel hker (by simp) fun t ht ↦ ?_
          simp [mkEnc, ht]
        · simp only [hker, not_false_eq_true, ↓reduceIte]
          exact rx1ErrorIndicator_le_one _ _ w₁ w₂ g
      have hsum_le :
          ∑ M : Fin n → Fin (m₁ n) → ZMod 2,
            (rx1ErrorIndicator (mkEnc n M).toDelayedCSITNonBlindEncoder
              (mkDec n M).toDelayedCSITBlockDecoder w₁ w₂ g +
              rx2ErrorIndicator (mkEnc n M).toDelayedCSITNonBlindEncoder
                (mkDec n M).toDelayedCSITBlockDecoder w₁ w₂ g) ≤
          ((Finset.univ.filter fun M : Fin n → Fin (m₁ n) → ZMod 2 ↦
            ¬f2HasTrivialRestrictedKernel g.s₁ M (fun _ ↦ false)).card : ℝ) := by
        rw [← Finset.sum_boole]
        refine Finset.sum_le_sum fun M _ ↦ ?_
        rw [hrx2_zero M, add_zero]
        exact hrx1_le M
      have hd_ker : uncachedBitCount (fun _ : Fin (m₁ n) ↦ false) + d n ≤ cachedBitCount g.s₁ := by
        simpa using hg
      calc
        (Fintype.card (Fin n → Fin (m₁ n) → ZMod 2) : ℝ)⁻¹ *
            ∑ M, (rx1ErrorIndicator (mkEnc n M).toDelayedCSITNonBlindEncoder
                (mkDec n M).toDelayedCSITBlockDecoder w₁ w₂ g +
              rx2ErrorIndicator (mkEnc n M).toDelayedCSITNonBlindEncoder
                (mkDec n M).toDelayedCSITBlockDecoder w₁ w₂ g) ≤
          (Fintype.card (Fin n → Fin (m₁ n) → ZMod 2) : ℝ)⁻¹ *
            ((Finset.univ.filter fun M : Fin n → Fin (m₁ n) → ZMod 2 ↦
              ¬f2HasTrivialRestrictedKernel g.s₁ M (fun _ ↦ false)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ (1 / 2 : ℝ) ^ d n := f2_random_matrix_kernel_failure_prob_le_pow g.s₁ _ hd_ker
    · have hΔ : 0 < γ * (n : ℝ) := mul_pos hγ hn_pos
      have hcheb := globalStateCachePMF_s1_s2_chebyshev (n := n) (m₁ := m₁ n) (m₂ := 0)
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 Finset.univ (fun b₁ _ ↦ b₁) hΔ
      have hq : (∑ b₁ : Bool, ∑ b₂ : Bool,
          (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
            (if b₁ then (1 : ℝ) else 0)) = 1 - δ₁ := by
        simp; ring
      rw [hq] at hcheb
      refine (Finset.sum_le_sum fun g _ ↦ ?_).trans (hcheb.trans ?_)
      · by_cases hg : good g
        · simp only [hg, ↓reduceIte]
          split_ifs
          · exact ENNReal.toReal_nonneg
          · exact le_rfl
        · have hlt : cachedBitCount g.s₁ < m₁ n + d n := Nat.lt_of_not_ge hg
          have hle_c : (cachedBitCount g.s₁ : ℝ) ≤ (m₁ n : ℝ) + (d n : ℝ) := by
            exact_mod_cast hlt.le
          have hm₁_le : (m₁ n : ℝ) ≤ r * (n : ℝ) := Nat.floor_le (mul_nonneg hr0 hn_pos.le)
          have hd_le : (d n : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (mul_nonneg hγ.le hn_pos.le)
          have hcard_u : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
          have hdev : γ * (n : ℝ) ≤
              |(((Finset.univ.filter fun t : Fin n ↦ g.s₁ t = true).card : ℝ) -
                ((Finset.univ : Finset (Fin n)).card : ℝ) * (1 - δ₁))| := by
            rw [hcard_u, ← cachedBitCount_def, abs_sub_comm]
            have hdiff : γ * (n : ℝ) ≤ (n : ℝ) * (1 - δ₁) - (cachedBitCount g.s₁ : ℝ) := by
              dsimp [γ] at hd_le ⊢
              nlinarith
            exact hdiff.trans (le_abs_self _)
          simp only [hg, ↓reduceIte, hdev]
          exact le_rfl
      · have hcard_u : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
        rw [hcard_u]
        have : ((n : ℝ) / (4 * (γ * (n : ℝ)) ^ 2)) = (1 / (4 * γ ^ 2)) / (n : ℝ) := by
          field_simp [hn_pos.ne', hγ.ne']
        exact this.le
  let M_sel (n : ℕ) : Fin n → Fin (m₁ n) → ZMod 2 :=
    if hn : 1 ≤ n then Classical.choose (hex_code n hn) else 0
  have herr_lim : Filter.Tendsto
      (fun n : ℕ ↦ (1 / 2 : ℝ) ^ d n + 2 * ((1 / (4 * γ ^ 2)) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_half_floor_atTop hγ).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_const_div_nat_atTop (1 / (4 * γ ^ 2))))
    simpa [d] using h
  refine ⟨m₁, fun _ ↦ 0, fun n ↦ mkEnc n (M_sel n), fun n ↦ mkDec n (M_sel n),
    tendsto_floor_mul_div_atTop hr0, by simp, ?_, ?_⟩
  · refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ rx1AvgErrorProb_nonneg _ _
      δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) ?_ herr_lim
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    simpa [M_sel, hn] using (Classical.choose_spec (hex_code n hn)).1
  · refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ rx2AvgErrorProb_nonneg _ _
      δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) ?_ herr_lim
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    simpa [M_sel, hn] using (Classical.choose_spec (hex_code n hn)).2

/-- **Receiver 1 single-user BEC corner**: `(1 - δ₁, 0)` belongs to
`operationalCapacityNoCSITBlind`. -/
theorem bec_rx1_corner_mem_operationalCapacityNoCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    (1 - δ₁, (0 : ℝ)) ∈
      operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  rcases eq_or_lt_of_le hδ₁1 with rfl | hlt
  · simpa using zero_mem_operationalCapacityNoCSITBlind
      1 δ₂ ε₁ ε₂ hδ₁0 le_rfl hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  · rw [operationalCapacityNoCSITBlind_def]
    refine mem_closure_of_scale_one_sub_mem fun τ hτ0 hτ1 ↦ ?_
    rw [mul_zero]
    exact isAchievableNoCSITBlind_rx1_lt hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

/-- **Receiver 2 single-user BEC corner**: `(0, 1 - δ₂)` belongs to
`operationalCapacityNoCSITBlind`. -/
theorem bec_rx2_corner_mem_operationalCapacityNoCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    ((0 : ℝ), 1 - δ₂) ∈
      operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  simpa using swap_mem_operationalCapacityNoCSITBlind
    (bec_rx1_corner_mem_operationalCapacityNoCSITBlind
      δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1)

end BECCorners

end Papers.arxiv_2105_00323

end

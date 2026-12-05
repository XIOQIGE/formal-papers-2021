module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.PoolBalance

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Macroscopic Inter-Compartment Stub-Count Balance

This module formalizes exponential concentration and asymptotic probability `1` for macroscopic
directional stub-count balance `IsMacroBalancedMatching` under `compartmentModelMeasure`, building
on `MatchingTrace` and `PoolBalance` for Ivan Kryven and Rik Versendaal, *Giant component in the
configuration model under geometric constraints* (`arXiv:2108.04112`), under standard Lean axioms:

1. **Non-asymptotic and asymptotic exponential concentration**: combining the bad-pool tail bound
   `prob_hasBadPool_le` and stopped directional score bound `prob_stoppedScore_ge_le` yields
   `exists_macroBalancedMatching_prob` and `tendsto_macroBalancedMatching_prob`.
2. **Non-vacuity witness**: `exists_isMacroBalancedMatching_witness` on a `d = 1, k = 3, m = 3`
   torus with constant degree `2`.

## Main declarations

- `Papers.arxiv_2108_04112.exists_macroBalancedMatching_prob`
- `Papers.arxiv_2108_04112.tendsto_macroBalancedMatching_prob`
- `Papers.arxiv_2108_04112.exists_isMacroBalancedMatching_witness`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4):
- Macroscopic directional stub balance and inter-compartment edge-count concentration supporting
  Sections 4.1–4.4: `exists_macroBalancedMatching_prob`, `tendsto_macroBalancedMatching_prob`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04112

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Sym2

/-! ### 1. Non-asymptotic and asymptotic macroscopic balance concentration -/

private lemma pair_prob_le_of_bounds {d k m_val : ℕ} [NeZero k] (hk : 3 ≤ k)
    {deg : CompartmentVertex d k m_val → ℕ} {θ μD ε₁ uMin ε₂ β c₂ : ℝ} {mCut : ℕ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hμD : 0 < μD) (hε₁_pos : 0 < ε₁) (hε₁_le14 : ε₁ ≤ 1 / 4)
    (hε₁_leθ : ε₁ ≤ θ / 32) (huMin_eq : uMin = ε₁ * μD / 2) (huMin_pos : 0 < uMin)
    (hε₂_pos : 0 < ε₂) (hε₂_3 : ε₂ ≤ uMin / (4 * (2 * (d : ℝ) + 1)))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hβ_gap : 4 * β ≤ θ / (4 * (2 * (d : ℝ) + 1)))
    (hc₂_eq : c₂ = β * (θ * μD / (16 * (2 * (d : ℝ) + 1))))
    (hm_μ : 4 / μD ≤ (m_val : ℝ)) (hm_θμ : 64 / (θ * μD) ≤ (m_val : ℝ))
    (hdeg_lo : ∀ i : CompartmentIdx d k, (μD / 2) * (m_val : ℝ) ≤ 2 * halfTotalDeg deg i)
    (hmCut_lt :
      (mCut : ℝ) < ε₁ * (#(Finset.univ : Finset (SimpleGraph.HalfEdge deg)) : ℝ) + 1)
    (huRem_le : ((mCut + 1 : ℕ) : ℝ) / ((k ^ d : ℕ) : ℝ) + ε₂ * (m_val : ℝ) ≤
      (2 * ε₁ * μD + ε₂) * (m_val : ℝ) + 2)
    (hu_cut : ∀ U : Finset (SimpleGraph.HalfEdge deg), mCut ≤ #U →
      2 * (ε₂ * (m_val : ℝ)) + 1 ≤ (θ / 4) * ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) ∧
        4 ≤ (#U : ℝ) / ((k ^ d : ℕ) : ℝ) ∧
        ε₂ * (m_val : ℝ) ≤ ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) / 4)
    {i j : CompartmentIdx d k} (hij : AreAllowedCompartments i j) :
    (sequentialMatchingTracePMF (Finset.univ : Finset (SimpleGraph.HalfEdge deg))).toMeasure.real
        {L | ¬ HasBadPool mCut (ε₂ * (m_val : ℝ)) Finset.univ L ∧
          ((L.map (fun e ↦ pairDirCount e i j)).sum : ℝ) <
            ((1 - θ) / (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i)} ≤
      Real.exp (-c₂ * (m_val : ℝ)) := by
  let U0 : Finset (SimpleGraph.HalfEdge deg) := Finset.univ
  let B : ℝ := 2 * (d : ℝ) + 1; let M0 : ℝ := ε₂ * (m_val : ℝ)
  let p0 : ℝ := (1 - θ / 2) / B; let thr : ℝ := (θ * μD / (16 * B)) * (m_val : ℝ)
  let uRem : ℝ := ((mCut + 1 : ℕ) : ℝ) / ((k ^ d : ℕ) : ℝ) + M0
  have hm_pos : 0 < (m_val : ℝ) := lt_of_lt_of_le (by positivity) hm_μ
  have hM0_pos : 0 < M0 := mul_pos hε₂_pos hm_pos
  have hB1 : 1 ≤ B := by simp only [B]; linarith [show (0 : ℝ) ≤ d by positivity]
  have hB_pos : 0 < B := by linarith
  have hp0_nn : 0 ≤ p0 := div_nonneg (by linarith [hθ.2]) hB_pos.le
  have hsub_event : ∀ L ∈ (sequentialMatchingTracePMF U0).support,
      L ∈ {L | ¬ HasBadPool mCut M0 U0 L ∧ ((L.map (fun e ↦ pairDirCount e i j)).sum : ℝ) <
        ((1 - θ) / B) * (2 * halfTotalDeg deg i)} →
      L ∈ {L | thr ≤ stoppedScore mCut M0 p0 i j U0 L} := by
    intro L hL ⟨hnobad, hlt⟩
    have hcomp_ge :
        2 * halfTotalDeg deg i - 1 ≤ ((L.map (fun e ↦ pairCompCount e i)).sum : ℝ) := by
      have hnat := (trace_support_spec #U0 U0 rfl hL).2.2.2.2 i
      have hcast : (#(U0.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i)) : ℝ) ≤
          ((L.map (fun e ↦ pairCompCount e i)).sum : ℝ) + 1 := by
        exact_mod_cast (by omega : #(U0.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i)) ≤
          (L.map (fun e ↦ pairCompCount e i)).sum + 1)
      linarith [card_halfEdge_compartment_eq deg i]
    have hcut_univ : ¬ #U0 < mCut := by
      rw [not_lt]
      have hcomp_ge2 : (2 : ℝ) ≤ (#U0 : ℝ) := by
        have hle :
            (#(U0.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = 0)) : ℝ) ≤ (#U0 : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (2 : ℝ) ≤ (μD / 2) * (m_val : ℝ) := by
          have := mul_le_mul_of_nonneg_left hm_μ (show 0 ≤ μD / 2 by positivity)
          rwa [show μD / 2 * (4 / μD) = 2 by field_simp [hμD.ne']; norm_num] at this
        linarith [hdeg_lo 0, card_halfEdge_compartment_eq deg 0]
      have : (mCut : ℝ) < (#U0 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hε₁_le14 (Nat.cast_nonneg #U0); linarith
      exact Nat.le_of_lt (Nat.cast_lt.mp this)
    have hsc := stoppedScore_ge_of_not_hasBadPool hp0_nn i j #U0 U0 rfl hL hnobad
    simp only [hcut_univ, ↓reduceIte] at hsc
    have hlow1 : p0 * (2 * halfTotalDeg deg i - 1 - uRem) -
        ((1 - θ) / B) * (2 * halfTotalDeg deg i) ≤ stoppedScore mCut M0 p0 i j U0 L := by
      linarith [mul_le_mul_of_nonneg_left hcomp_ge hp0_nn]
    have hgap_coeff : 2 * ε₁ * μD + ε₂ ≤ θ * μD / 8 := by
      have h1 : 2 * ε₁ * μD ≤ θ * μD / 16 := by
        have := mul_le_mul_of_nonneg_right hε₁_leθ (show 0 ≤ 2 * μD by positivity); linarith
      have h1' : uMin ≤ θ * μD / 64 := by
        rw [huMin_eq]; have := mul_le_mul_of_nonneg_right hε₁_leθ hμD.le; linarith
      have h2 : ε₂ ≤ θ * μD / 16 :=
        hε₂_3.trans ((div_le_self huMin_pos.le (by linarith)).trans (by linarith))
      linarith
    have hlow2 : (θ * μD / (8 * B)) * (m_val : ℝ) - 3 / B ≤
        p0 * (2 * halfTotalDeg deg i - 1 - uRem) - ((1 - θ) / B) * (2 * halfTotalDeg deg i) := by
      have hp0_diff : p0 - (1 - θ) / B = θ / (2 * B) := by
        simp only [p0]; field_simp [hB_pos.ne']; ring
      have hp0_le : p0 ≤ 1 / B := div_le_div_of_nonneg_right (by linarith [hθ.1]) hB_pos.le
      have h1 : (θ / (2 * B)) * (μD / 2 * (m_val : ℝ)) ≤
          (p0 - (1 - θ) / B) * (2 * halfTotalDeg deg i) := by
        rw [hp0_diff]; exact mul_le_mul_of_nonneg_left (hdeg_lo i)
          (div_nonneg hθ.1.le (by positivity))
      have h2 : p0 * (1 + uRem) ≤ (1 / B) * ((θ * μD / 8) * (m_val : ℝ) + 3) := by
        have hu_nn : 0 ≤ 1 + uRem := add_nonneg zero_le_one (add_nonneg
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg hε₂_pos.le hm_pos.le))
        have h2a := mul_le_mul_of_nonneg_right hp0_le hu_nn
        have h2b := mul_le_mul_of_nonneg_right hgap_coeff hm_pos.le
        have h2c : 1 + uRem ≤ (θ * μD / 8) * (m_val : ℝ) + 3 := by
          have : uRem ≤ (2 * ε₁ * μD + ε₂) * (m_val : ℝ) + 2 := huRem_le
          linarith
        exact h2a.trans (mul_le_mul_of_nonneg_left h2c (by positivity))
      have halg : (θ / (2 * B)) * (μD / 2 * (m_val : ℝ)) -
          (1 / B) * ((θ * μD / 8) * (m_val : ℝ) + 3) =
          (θ * μD / (8 * B)) * (m_val : ℝ) - 3 / B := by field_simp [hB_pos.ne']; ring
      linarith
    have hlow3 : thr ≤ (θ * μD / (8 * B)) * (m_val : ℝ) - 3 / B := by
      have hθμ : 0 < θ * μD := mul_pos hθ.1 hμD
      have h1 : 4 ≤ (θ * μD / 16) * (m_val : ℝ) := by
        have := mul_le_mul_of_nonneg_left hm_θμ hθμ.le
        rw [show θ * μD * (64 / (θ * μD)) = 64 by field_simp [hθ.1.ne', hμD.ne']] at this
        linarith
      have h2 := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ θ * μD / 16 * (m_val : ℝ))
        (show 0 ≤ 1 / B by positivity)
      have h3 : (θ * μD / 16 * (m_val : ℝ)) * (1 / B) = thr := by
        simp only [thr]; field_simp [hB_pos.ne']
      have h4 : (3 : ℝ) * (1 / B) = 3 / B := by ring
      have hhalf : (θ * μD / (8 * B)) * (m_val : ℝ) = thr + thr := by
        simp only [thr]; field_simp [hB_pos.ne']; ring
      linarith
    exact hlow3.trans (hlow2.trans hlow1)
  have hmono := trace_pmf_measureReal_mono_support (sequentialMatchingTracePMF U0) hsub_event
  have hsc_prob := prob_stoppedScore_ge_le hk (deg := deg) (mCut := mCut) hθ hβ0 hβ1 hβ_gap
    hM0_pos hu_cut hij #U0 U0 rfl thr
  refine hmono.trans (hsc_prob.trans (Real.exp_le_exp.mpr (le_of_eq ?_)))
  rw [hc₂_eq]; simp only [thr, B]; ring

private lemma prob_not_macroBalanced_of_bounds {d k m_val : ℕ} (hd : 1 ≤ d) [NeZero k]
    (hk : 3 ≤ k) {deg : CompartmentVertex d k m_val → ℕ} {θ μD ε₁ uMin ε₂ α β c₁ c₂ δ_conv : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hμD : 0 < μD)
    (hε₁_pos : 0 < ε₁) (hε₁_le14 : ε₁ ≤ 1 / 4) (hε₁_leθ : ε₁ ≤ θ / 32)
    (huMin_eq : uMin = ε₁ * μD / 2) (huMin_pos : 0 < uMin)
    (hε₂_pos : 0 < ε₂) (hε₂_2 : ε₂ ≤ θ * uMin / 16) (hε₂_3 : ε₂ ≤ uMin / (4 * (2 * (d : ℝ) + 1)))
    (hε₂_4 : ε₂ ≤ uMin ^ 2 / (32 * μD))
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hα_rate : α ≤ ε₂ / (116 * μD))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hβ_gap : 4 * β ≤ θ / (4 * (2 * (d : ℝ) + 1)))
    (hc₁_eq : c₁ = α * ε₂ / 4) (hc₂_eq : c₂ = β * (θ * μD / (16 * (2 * (d : ℝ) + 1))))
    (hδ_1 : δ_conv ≤ μD / 4) (hδ_2 : δ_conv ≤ ε₂ / 16)
    (hm_μ : 4 / μD ≤ (m_val : ℝ)) (hm_uMin : 4 ≤ uMin * (m_val : ℝ))
    (hm_θuMin : 1 ≤ (θ / 8) * (uMin * (m_val : ℝ))) (hm_θμ : 64 / (θ * μD) ≤ (m_val : ℝ))
    (hdeg_conv : ∀ i : CompartmentIdx d k,
      |halfTotalDeg deg i / (m_val : ℝ) - μD / 2| < δ_conv) :
    (compartmentModelMeasure deg).real {σ | ¬ IsMacroBalancedMatching deg θ σ} ≤
      (2 + (2 * (d : ℝ) + 1)) * ((k : ℝ) ^ d) * Real.exp (-min c₁ c₂ * (m_val : ℝ)) := by
  let U0 : Finset (SimpleGraph.HalfEdge deg) := Finset.univ
  let B : ℝ := 2 * (d : ℝ) + 1; let K : ℝ := ((k ^ d : ℕ) : ℝ)
  have hB3 : 3 ≤ B := by simp only [B]; linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have hB_pos : 0 < B := by linarith
  have hK_ge1 : 1 ≤ (k : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hK_eq : K = (k : ℝ) ^ d := by push_cast [K]; rfl
  have hK_pos : 0 < K := by rw [hK_eq]; positivity
  have hm_pos : 0 < (m_val : ℝ) := lt_of_lt_of_le (by positivity) hm_μ
  have hpool_univ : ∀ i : CompartmentIdx d k, (poolCount U0 i : ℝ) = 2 * halfTotalDeg deg i :=
    fun i ↦ poolCount_univ_eq deg i
  have hdeg_bounds : ∀ i : CompartmentIdx d k,
      |2 * halfTotalDeg deg i / (m_val : ℝ) - μD| < 2 * δ_conv := fun i ↦ by
    rw [mul_div_assoc]; have hi := abs_lt.mp (hdeg_conv i); rw [abs_lt]; constructor <;> linarith
  have hdeg_lo : ∀ i : CompartmentIdx d k, (μD / 2) * (m_val : ℝ) ≤ 2 * halfTotalDeg deg i := by
    intro i; have h3 := mul_le_mul_of_nonneg_right
      (by linarith [(abs_lt.mp (hdeg_bounds i)).1] : μD / 2 ≤ 2 * halfTotalDeg deg i / (m_val : ℝ))
      hm_pos.le
    rwa [div_mul_cancel₀ _ hm_pos.ne'] at h3
  have hdeg_hi : ∀ i : CompartmentIdx d k, 2 * halfTotalDeg deg i ≤ 2 * μD * (m_val : ℝ) := by
    intro i; have h3 := mul_le_mul_of_nonneg_right
      (by linarith [(abs_lt.mp (hdeg_bounds i)).2] : 2 * halfTotalDeg deg i / (m_val : ℝ) ≤ 2 * μD)
      hm_pos.le
    rwa [div_mul_cancel₀ _ hm_pos.ne'] at h3
  have hcard_univ : (#U0 : ℝ) = ∑ i : CompartmentIdx d k, 2 * halfTotalDeg deg i := by
    have h1 : (#U0 : ℝ) = ∑ i : CompartmentIdx d k, (poolCount U0 i : ℝ) := by
      exact_mod_cast (sum_poolCount U0).symm
    rw [h1]; exact Finset.sum_congr rfl fun i _ ↦ hpool_univ i
  have hcard_univ_lo : (μD / 2) * K * (m_val : ℝ) ≤ (#U0 : ℝ) := by
    rw [hcard_univ]; calc
      _ = ∑ _i : CompartmentIdx d k, (μD / 2) * (m_val : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, card_compartmentIdx, nsmul_eq_mul]
          simp only [K]; push_cast; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hdeg_lo i
  have hcard_univ_hi : (#U0 : ℝ) ≤ 2 * μD * K * (m_val : ℝ) := by
    rw [hcard_univ]; calc
      _ ≤ ∑ _i : CompartmentIdx d k, 2 * μD * (m_val : ℝ) := Finset.sum_le_sum fun i _ ↦ hdeg_hi i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, card_compartmentIdx, nsmul_eq_mul]
          simp only [K]; push_cast; ring
  let mCut : ℕ := Nat.ceil (ε₁ * (#U0 : ℝ))
  let M0 : ℝ := ε₂ * (m_val : ℝ); have hM0_pos : 0 < M0 := mul_pos hε₂_pos hm_pos
  have hu_cut_fn : ∀ U : Finset (SimpleGraph.HalfEdge deg), mCut ≤ #U →
      uMin * (m_val : ℝ) ≤ (#U : ℝ) / K ∧ 4 ≤ (#U : ℝ) / K ∧ B * M0 ≤ ((#U : ℝ) / K) / 4 ∧
        2 * M0 + 1 ≤ (θ / 4) * ((#U : ℝ) / K) ∧ M0 ≤ ((#U : ℝ) / K) / 4 := fun U hU ↦ by
    have hU_real : ε₁ * (#U0 : ℝ) ≤ (#U : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hU)
    have hUu : uMin * (m_val : ℝ) ≤ (#U : ℝ) / K := by
      rw [le_div_iff₀ hK_pos]; have := mul_le_mul_of_nonneg_left hcard_univ_lo hε₁_pos.le
      have hmul : ε₁ * (μD / 2 * K * (m_val : ℝ)) = uMin * (m_val : ℝ) * K := by
        rw [huMin_eq]; ring
      linarith
    have hBM0 : B * M0 ≤ ((#U : ℝ) / K) / 4 := by
      have hBε : B * ε₂ ≤ uMin / 4 := by
        have := mul_le_mul_of_nonneg_left hε₂_3 hB_pos.le
        rw [show B * (uMin / (4 * B)) = uMin / 4 by field_simp [hB_pos.ne']] at this; linarith
      have := mul_le_mul_of_nonneg_right hBε hm_pos.le; simp only [M0]; linarith
    have hM0_4 : M0 ≤ ((#U : ℝ) / K) / 4 :=
      (le_mul_of_one_le_left hM0_pos.le (by linarith)).trans hBM0
    have h2M : 2 * M0 + 1 ≤ (θ / 4) * ((#U : ℝ) / K) := by
      have h1 : 2 * M0 ≤ (θ / 8) * (uMin * (m_val : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hε₂_2 hm_pos.le; simp only [M0]; linarith
      have h2 := mul_le_mul_of_nonneg_left hUu (show 0 ≤ θ / 4 by linarith [hθ.1]); linarith
    exact ⟨hUu, hm_uMin.trans hUu, hBM0, h2M, hM0_4⟩
  have hdev_univ : ∀ c : CompartmentIdx d k,
      |(poolCount U0 c : ℝ) - (#U0 : ℝ) / K| ≤ (ε₂ / 4) * (m_val : ℝ) := fun c ↦ by
    have hsum_err : ∑ i : CompartmentIdx d k, (2 * halfTotalDeg deg i / (m_val : ℝ) - μD) =
        K * ((#U0 : ℝ) / K / (m_val : ℝ) - μD) := by
      rw [hcard_univ, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, card_compartmentIdx, nsmul_eq_mul]
      change (∑ i, 2 * halfTotalDeg deg i) / (m_val : ℝ) - K * μD = _
      field_simp [hK_pos.ne', hm_pos.ne']
    have hubar_err : |(#U0 : ℝ) / K / (m_val : ℝ) - μD| ≤ 2 * δ_conv := by
      refine le_of_mul_le_mul_left ?_ hK_pos
      calc
        K * |(#U0 : ℝ) / K / (m_val : ℝ) - μD| =
            |∑ i : CompartmentIdx d k, (2 * halfTotalDeg deg i / (m_val : ℝ) - μD)| := by
            nth_rw 1 [← abs_of_pos hK_pos]; rw [← abs_mul, hsum_err]
        _ ≤ ∑ i : CompartmentIdx d k, |2 * halfTotalDeg deg i / (m_val : ℝ) - μD| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : CompartmentIdx d k, 2 * δ_conv :=
            Finset.sum_le_sum fun i _ ↦ (hdeg_bounds i).le
        _ = K * (2 * δ_conv) := by
            rw [Finset.sum_const, Finset.card_univ, card_compartmentIdx, nsmul_eq_mul]
    have htri :
        |2 * halfTotalDeg deg c / (m_val : ℝ) - (#U0 : ℝ) / K / (m_val : ℝ)| ≤ 4 * δ_conv := by
      have hsub :=
        abs_sub_le (2 * halfTotalDeg deg c / (m_val : ℝ)) μD ((#U0 : ℝ) / K / (m_val : ℝ))
      rw [abs_sub_comm μD] at hsub; linarith [(hdeg_bounds c).le]
    have hmul := mul_le_mul_of_nonneg_right htri hm_pos.le
    have hdiv_eq : |2 * halfTotalDeg deg c / (m_val : ℝ) - (#U0 : ℝ) / K / (m_val : ℝ)| *
          (m_val : ℝ) = |(poolCount U0 c : ℝ) - (#U0 : ℝ) / K| := by
      rw [← abs_of_pos hm_pos, ← abs_mul, abs_of_pos hm_pos, hpool_univ c]
      congr 1; field_simp [hm_pos.ne']
    linarith [mul_le_mul_of_nonneg_right (show 4 * δ_conv ≤ ε₂ / 4 by linarith) hm_pos.le]
  have hcompPot_univ : compPot α U0 ≤ 2 * K * Real.exp (α * (ε₂ / 4) * (m_val : ℝ)) :=
    (compPot_le_two_mul_card_exp hα0.le U0 hdev_univ).trans_eq (by simp only [K, mul_assoc])
  have hbad_pool_prob : (sequentialMatchingTracePMF U0).toMeasure.real
      {L | HasBadPool mCut M0 U0 L} ≤ 2 * K * Real.exp (-c₁ * (m_val : ℝ)) := by
    let γ : ℝ := (4 * α * (M0 / (uMin * (m_val : ℝ))) ^ 2 + (29 / 2) * α ^ 2) / K
    have hprob_raw := prob_hasBadPool_le hk (deg := deg) (mCut := mCut) hα0 hα1
      (mul_pos huMin_pos hm_pos)
      (fun U hU ↦ ⟨(hu_cut_fn U hU).1, (hu_cut_fn U hU).2.1, (hu_cut_fn U hU).2.2.1⟩)
      hM0_pos #U0 U0 rfl
    have hγ_card : γ * (#U0 : ℝ) ≤
        2 * μD * (4 * α * (ε₂ / uMin) ^ 2 + (29 / 2) * α ^ 2) * (m_val : ℝ) := by
      have hM0_div : M0 / (uMin * (m_val : ℝ)) = ε₂ / uMin := by
        simp only [M0]; field_simp [hm_pos.ne']
      calc _ ≤ γ * (2 * μD * K * (m_val : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard_univ_hi (by positivity)
        _ = _ := by simp only [γ, hM0_div]; field_simp [hK_pos.ne']
    have hrate1 : 2 * μD * (4 * α * (ε₂ / uMin) ^ 2) ≤ α * ε₂ / 4 := by
      have hsq : 8 * μD * ε₂ ≤ uMin ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left hε₂_4 (show 0 ≤ 32 * μD by positivity)
        rw [show 32 * μD * (uMin ^ 2 / (32 * μD)) = uMin ^ 2 by field_simp [hμD.ne']] at this
        linarith
      have hdiv : 8 * μD * (ε₂ / uMin) ^ 2 ≤ ε₂ / 4 := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos huMin_pos)]
        calc 8 * μD * ε₂ ^ 2 = (8 * μD * ε₂) * ε₂ := by ring
          _ ≤ (uMin ^ 2 / 4) * ε₂ := mul_le_mul_of_nonneg_right hsq hε₂_pos.le
          _ = _ := by ring
      calc _ = α * (8 * μD * (ε₂ / uMin) ^ 2) := by ring
        _ ≤ α * (ε₂ / 4) := mul_le_mul_of_nonneg_left hdiv hα0.le
        _ = _ := by ring
    have hrate2 : 2 * μD * ((29 / 2) * α ^ 2) ≤ α * ε₂ / 4 := by
      have h1 : 29 * μD * α ≤ ε₂ / 4 := by
        have := mul_le_mul_of_nonneg_left hα_rate (show 0 ≤ 116 * μD by positivity)
        rw [show 116 * μD * (ε₂ / (116 * μD)) = ε₂ by field_simp [hμD.ne']] at this; linarith
      calc _ = α * (29 * μD * α) := by ring
        _ ≤ α * (ε₂ / 4) := mul_le_mul_of_nonneg_left h1 hα0.le
        _ = _ := by ring
    have hexp_comb : (2 * K * Real.exp (α * (ε₂ / 4) * (m_val : ℝ))) *
          Real.exp (γ * (#U0 : ℝ) - α * M0) ≤ 2 * K * Real.exp (-c₁ * (m_val : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 := mul_le_mul_of_nonneg_right (by linarith :
        2 * μD * (4 * α * (ε₂ / uMin) ^ 2 + (29 / 2) * α ^ 2) ≤ α * ε₂ / 2) hm_pos.le
      have hM0_eq : α * M0 = α * ε₂ * (m_val : ℝ) := by simp only [M0]; ring
      rw [hc₁_eq]; linarith
    refine hprob_raw.trans ?_
    exact (mul_le_mul_of_nonneg_right hcompPot_univ (Real.exp_pos _).le).trans hexp_comb
  have huRem_le : ((mCut + 1 : ℕ) : ℝ) / K + M0 ≤ (2 * ε₁ * μD + ε₂) * (m_val : ℝ) + 2 := by
    have hmcut_le := (Nat.ceil_lt_add_one (mul_nonneg hε₁_pos.le (Nat.cast_nonneg #U0))).le
    have hnum : ((mCut + 1 : ℕ) : ℝ) ≤ 2 * ε₁ * μD * K * (m_val : ℝ) + 2 := by
      have : ((mCut + 1 : ℕ) : ℝ) = (mCut : ℝ) + 1 := by push_cast; rfl
      have := mul_le_mul_of_nonneg_left hcard_univ_hi hε₁_pos.le; linarith
    have hdiv : ((mCut + 1 : ℕ) : ℝ) / K ≤ 2 * ε₁ * μD * (m_val : ℝ) + 2 / K := by
      rw [div_le_iff₀ hK_pos]; calc _ ≤ 2 * ε₁ * μD * K * (m_val : ℝ) + 2 := hnum
        _ = (2 * ε₁ * μD * (m_val : ℝ) + 2 / K) * K := by field_simp [hK_pos.ne']
    have h2K : 2 / K ≤ 2 := div_le_self (by norm_num) (hK_eq ▸ hK_ge1)
    simp only [M0]; linarith
  let fold : List (Sym2 (SimpleGraph.HalfEdge deg)) → Equiv.Perm (SimpleGraph.HalfEdge deg) :=
    List.foldr (fun e τ ↦ sym2Swap e * τ) 1
  have hmeas_eq : (compartmentModelMeasure deg).real {σ | ¬ IsMacroBalancedMatching deg θ σ} =
      (sequentialMatchingTracePMF U0).toMeasure.real
        (fold ⁻¹' {σ | ¬ IsMacroBalancedMatching deg θ σ}) := by
    rw [compartmentModelMeasure_def, compartmentModelPMF_def,
      ← map_foldr_sequentialMatchingTracePMF, Measure.real, Measure.real,
      ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  let Pset := (Finset.univ : Finset (CompartmentIdx d k)).biUnion (fun i ↦
    (ProbabilityTheory.torusBall i 1).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).2⟩)
  have htrace_sub : (sequentialMatchingTracePMF U0).toMeasure.real
        (fold ⁻¹' {σ | ¬ IsMacroBalancedMatching deg θ σ}) ≤
      (sequentialMatchingTracePMF U0).toMeasure.real ({L | HasBadPool mCut M0 U0 L} ∪ ⋃ p ∈ Pset,
        {L | ¬ HasBadPool mCut M0 U0 L ∧ ((L.map (fun e ↦ pairDirCount e p.1 p.2)).sum : ℝ) <
          ((1 - θ) / B) * (2 * halfTotalDeg deg p.1)}) := by
    refine trace_pmf_measureReal_mono_support _ fun L hL hnot ↦ ?_
    by_cases hbad : HasBadPool mCut M0 U0 L
    · exact Or.inl hbad
    · right; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Pset, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_map]
      have hmax : IsMaximalAllowedMatching (fold L) := by
        refine isMaximalAllowedMatching_of_mem_support_compartmentModelPMF ?_
        rw [compartmentModelPMF_def, ← map_foldr_sequentialMatchingTracePMF,
          PMF.mem_support_map_iff]
        exact ⟨L, hL, rfl⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, isMacroBalancedMatching_iff, not_and,
        not_forall, not_le] at hnot
      obtain ⟨i, j, hij, hlt⟩ := hnot hmax
      refine ⟨(i, j), ⟨i, j, mem_torusBall_one_iff_areAllowedCompartments.mpr hij, rfl⟩, hbad, ?_⟩
      rwa [← directedStubCount_foldr_of_mem_support hL i j]
  have hPset_card : (#Pset : ℝ) = B * K := by
    have hnat : #Pset = ∑ _i : CompartmentIdx d k, (2 * d + 1) := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.card_map, torusBall_one_card_eq hk i]
      · intro i₁ _ i₂ _ hne; refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
        rw [Finset.mem_map] at hp1 hp2; rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
        exact (Prod.mk.injEq .. ▸ heq).1.symm
    have hcast : (#Pset : ℝ) = ((k ^ d : ℕ) : ℝ) * (2 * (d : ℝ) + 1) := by
      exact_mod_cast (by rw [hnat, Finset.sum_const, Finset.card_univ, card_compartmentIdx,
        smul_eq_mul] : #Pset = (k ^ d) * (2 * d + 1))
    linarith
  let μ := (sequentialMatchingTracePMF U0).toMeasure
  have h1 := measureReal_union_le (μ := μ) {L | HasBadPool mCut M0 U0 L}
    (⋃ p ∈ Pset, {L | ¬ HasBadPool mCut M0 U0 L ∧
      ((L.map (fun e ↦ pairDirCount e p.1 p.2)).sum : ℝ) <
        ((1 - θ) / B) * (2 * halfTotalDeg deg p.1)})
  have h2 := measureReal_biUnion_finset_le Pset (μ := μ) (fun p ↦
    {L | ¬ HasBadPool mCut M0 U0 L ∧ ((L.map (fun e ↦ pairDirCount e p.1 p.2)).sum : ℝ) <
      ((1 - θ) / B) * (2 * halfTotalDeg deg p.1)})
  have h3 : ∑ p ∈ Pset, μ.real {L | ¬ HasBadPool mCut M0 U0 L ∧
        ((L.map (fun e ↦ pairDirCount e p.1 p.2)).sum : ℝ) <
          ((1 - θ) / B) * (2 * halfTotalDeg deg p.1)} ≤ (B * K) * Real.exp (-c₂ * (m_val : ℝ)) :=
    calc _ ≤ ∑ _p ∈ Pset, Real.exp (-c₂ * (m_val : ℝ)) := Finset.sum_le_sum fun p hp ↦ by
          rcases Finset.mem_biUnion.mp hp with ⟨i, -, hp_map⟩
          rcases Finset.mem_map.mp hp_map with ⟨j, hj, rfl⟩
          exact pair_prob_le_of_bounds hk hθ hμD hε₁_pos hε₁_le14 hε₁_leθ huMin_eq huMin_pos
            hε₂_pos hε₂_3 hβ0 hβ1 hβ_gap hc₂_eq hm_μ hm_θμ hdeg_lo
            (Nat.ceil_lt_add_one (mul_nonneg hε₁_pos.le (Nat.cast_nonneg #U0))) huRem_le
            (fun U hU ↦ ⟨(hu_cut_fn U hU).2.2.2.1, (hu_cut_fn U hU).2.1,
              (hu_cut_fn U hU).2.2.2.2⟩)
            (mem_torusBall_one_iff_areAllowedCompartments.mp hj)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hPset_card]
  have hfin_bound : 2 * K * Real.exp (-c₁ * (m_val : ℝ)) + (B * K) * Real.exp (-c₂ * (m_val : ℝ)) ≤
      (2 + B) * ((k : ℝ) ^ d) * Real.exp (-min c₁ c₂ * (m_val : ℝ)) := by
    have he1 : Real.exp (-c₁ * (m_val : ℝ)) ≤ Real.exp (-min c₁ c₂ * (m_val : ℝ)) :=
      Real.exp_le_exp.mpr <| by
        rw [neg_mul, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hm_pos.le)
    have he2 : Real.exp (-c₂ * (m_val : ℝ)) ≤ Real.exp (-min c₁ c₂ * (m_val : ℝ)) :=
      Real.exp_le_exp.mpr <| by
        rw [neg_mul, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hm_pos.le)
    rw [← hK_eq]; calc
      _ ≤ 2 * K * Real.exp (-min c₁ c₂ * (m_val : ℝ)) +
            (B * K) * Real.exp (-min c₁ c₂ * (m_val : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left he1 (by positivity))
            (mul_le_mul_of_nonneg_left he2 (by positivity))
      _ = _ := by ring
  exact hmeas_eq ▸ htrace_sub.trans ((h1.trans (add_le_add hbad_pool_prob (h2.trans h3))).trans
    hfin_bound)

/-- Non-asymptotic and asymptotic exponential concentration for macroscopic directional stub
balance: for every `θ ∈ (0, 1)`, the probability that `compartmentModelMeasure (deg n)` fails to
be `θ`-balanced decays like `C * (k n ^ d) * exp (-c * m n)`. -/
theorem exists_macroBalancedMatching_prob {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ}
    {D : Measure ℕ} (hconv : ConvergentDegreeSeq k m deg D)
    (_hInt : Integrable (fun r : ℕ ↦ (r : ℝ)) D) (hmean : 0 < ∫ r : ℕ, (r : ℝ) ∂D)
    (hk_top : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ k n) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ≤
        C * ((k n : ℝ) ^ d) * Real.exp (-c * (m n : ℝ)) := by
  let μD : ℝ := ∫ r : ℕ, (r : ℝ) ∂D; let B : ℝ := 2 * (d : ℝ) + 1
  have hB3 : 3 ≤ B := by simp only [B]; linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have hB_pos : 0 < B := by linarith
  let ε₁ : ℝ := min (1 / 4) (θ / 32)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by linarith [hθ.1])
  let uMin : ℝ := ε₁ * μD / 2; have huMin_pos : 0 < uMin := by positivity
  let ε₂ : ℝ := min (θ * μD / 16) (min (θ * uMin / 16) (min (uMin / (4 * B))
    (uMin ^ 2 / (32 * μD))))
  have hε₂_pos : 0 < ε₂ :=
    lt_min (div_pos (mul_pos hθ.1 hmean) (by norm_num)) (lt_min
      (div_pos (mul_pos hθ.1 huMin_pos) (by norm_num)) (lt_min (by positivity) (by positivity)))
  let α : ℝ := min (1 / 2) (ε₂ / (116 * μD))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  let β : ℝ := min (1 / 2) (θ / (16 * B))
  have hβ_pos : 0 < β := lt_min (by norm_num) (div_pos hθ.1 (by positivity))
  have hβ_gap : 4 * β ≤ θ / (4 * B) := by
    have hle : β ≤ θ / (16 * B) := min_le_right _ _
    have heq : 4 * (θ / (16 * B)) = θ / (4 * B) := by field_simp [hB_pos.ne']; ring
    linarith
  let c₁ : ℝ := α * ε₂ / 4; let c₂ : ℝ := β * (θ * μD / (16 * B)); let c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := lt_min (by positivity)
    (mul_pos hβ_pos (div_pos (mul_pos hθ.1 hmean) (by positivity)))
  let M_small : ℝ := max (4 / uMin) (max (8 / (θ * uMin)) (max (64 / (θ * μD)) (4 / μD)))
  let C : ℝ := max (2 + B) (Real.exp (c * M_small))
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let δ_conv : ℝ := min (μD / 4) (ε₂ / 16)
  obtain ⟨N, hN⟩ :=
    (convergentDegreeSeq_iff.mp hconv).2 δ_conv (lt_min (by positivity) (by positivity))
  refine ⟨C, hC_pos, c, hc_pos, ?_⟩
  filter_upwards [hk_top, Filter.eventually_atTop.mpr ⟨N, fun _ hn ↦ hn⟩] with n hn_k hn_N
  have hK_ge1 : (1 : ℝ) ≤ ((k n : ℝ) ^ d) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k n))
  by_cases hm_small : (m n : ℝ) < M_small
  · calc
      (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ σ} ≤ 1 := by
          rw [compartmentModelMeasure_def]; exact trace_pmf_measureReal_le_one _ _
      _ = Real.exp (c * M_small) * Real.exp (-c * M_small) := by rw [← Real.exp_add]; simp
      _ ≤ C * ((k n : ℝ) ^ d) * Real.exp (-c * (m n : ℝ)) := by
          have h1 : Real.exp (c * M_small) ≤ C := le_max_right _ _
          have h2 : Real.exp (-c * M_small) ≤ Real.exp (-c * (m n : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h3 : C ≤ C * ((k n : ℝ) ^ d) := le_mul_of_one_le_right hC_pos.le hK_ge1
          nlinarith [Real.exp_pos (-c * M_small), Real.exp_pos (-c * (m n : ℝ))]
  have hm_large : M_small ≤ (m n : ℝ) := not_lt.mp hm_small
  have hm_μ : 4 / μD ≤ (m n : ℝ) :=
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans hm_large
  have hm_uMin : 4 ≤ uMin * (m n : ℝ) := by
    have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hm_large) huMin_pos.le
    rwa [mul_div_cancel₀ _ huMin_pos.ne'] at this
  have hm_θuMin : 1 ≤ (θ / 8) * (uMin * (m n : ℝ)) := by
    have hθu : 0 < θ * uMin := mul_pos hθ.1 huMin_pos
    have := mul_le_mul_of_nonneg_left
      ((le_max_of_le_right (le_max_left (8 / (θ * uMin)) _)).trans hm_large) hθu.le
    rw [mul_div_cancel₀ _ hθu.ne'] at this; linarith
  have hm_θμ : 64 / (θ * μD) ≤ (m n : ℝ) :=
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hm_large
  have hbound := prob_not_macroBalanced_of_bounds hd hn_k (deg := deg n) hθ hmean hε₁_pos
    (min_le_left _ _) (min_le_right _ _) rfl huMin_pos hε₂_pos
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    hα_pos (min_le_left _ _) (min_le_right _ _) hβ_pos (min_le_left _ _) hβ_gap rfl rfl
    (min_le_left _ _) (min_le_right _ _) hm_μ hm_uMin hm_θuMin hm_θμ (fun i ↦ hN n hn_N i)
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.exp_pos _).le)

/-- Asymptotic macroscopic balance: when `(k n ^ d * m n) / n → 1` and `n / (m n) ^ K → 0` for
some `K : ℕ`, the failure probability of `IsMacroBalancedMatching (deg n) θ` converges to `0`. -/
theorem tendsto_macroBalancedMatching_prob {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ}
    {D : Measure ℕ} (hconv : ConvergentDegreeSeq k m deg D)
    (hInt : Integrable (fun r : ℕ ↦ (r : ℝ)) D) (hmean : 0 < ∫ r : ℕ, (r : ℝ) ∂D)
    (hk_top : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ k n)
    (hkmn : Filter.Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 1))
    (hm_poly : ∃ K : ℕ, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ K))
      Filter.atTop (nhds 0)) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ (compartmentModelMeasure (deg n)).real
      {σ | ¬ IsMacroBalancedMatching (deg n) θ σ}) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC_pos, c, hc_pos, hprob⟩ :=
    exists_macroBalancedMatching_prob hd hconv hInt hmean hk_top hθ
  rcases hm_poly with ⟨K, hK_tend⟩
  have hratio_gt : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) < ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) ∧
        ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) < 2 := by
    filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1
      (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [Real.dist_eq, abs_lt] at hn; exact ⟨by linarith, by linarith⟩
  have hpoly_lt : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / ((m n : ℝ) ^ K) < 1 :=
    hK_tend.eventually (gt_mem_nhds one_pos)
  have hm_top : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro M
    have hnat_M : ∀ᶠ n : ℕ in Filter.atTop, (max M 1) ^ K < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop ((max M 1) ^ K)
    obtain ⟨N, hN⟩ := (hratio_gt.and (hpoly_lt.and (hnat_M.and
      (Filter.eventually_ge_atTop 1)))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩; rcases hN n hn with ⟨⟨hgt, _⟩, hdiv1, hbig, _⟩
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by
      by_contra hle; have h0 : (m n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
      simp [h0] at hgt; linarith
    have hlt_pow : (max M 1) ^ K < (m n : ℝ) ^ K :=
      hbig.trans ((div_lt_one (pow_pos hm_pos K)).mp hdiv1)
    by_contra hltM
    exact not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((not_le.mp hltM).le.trans (le_max_left M 1)) K) hlt_pow
  have hexp_lim : Filter.Tendsto (fun x : ℝ ↦ (2 * C) * (x ^ K * Real.exp (-c * x)))
      Filter.atTop (nhds 0) := by
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp
      (Filter.Tendsto.const_mul_atTop hc_pos Filter.tendsto_id)
    have hscaled : Filter.Tendsto
        (fun x : ℝ ↦ ((2 * C) * (c⁻¹) ^ K) * ((c * x) ^ K * Real.exp (-(c * x))))
        Filter.atTop (nhds 0) := by simpa using hbase.const_mul ((2 * C) * (c⁻¹) ^ K)
    refine hscaled.congr fun x ↦ ?_; rw [mul_pow]; calc
      _ = 2 * C * ((c⁻¹ * c) ^ K * (x ^ K * Real.exp (-c * x))) := by rw [mul_pow]; ring_nf
      _ = _ := by rw [inv_mul_cancel₀ hc_pos.ne', one_pow, one_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hexp_lim.comp hm_top)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards
    [hprob, hratio_gt, hpoly_lt, Filter.eventually_ge_atTop 1] with n hn hrat hpoly hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hm_ge1 : (1 : ℝ) ≤ (m n : ℝ) := by
    by_contra h0
    have hm0 : m n = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast (not_le.mp h0))
    simp [hm0] at hrat; linarith
  have hk_le : (k n : ℝ) ^ d ≤ 2 * (n : ℝ) := by
    have h1 : (k n : ℝ) ^ d * (m n : ℝ) ≤ 2 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hrat.2 |>.le
    nlinarith [show (0 : ℝ) ≤ (k n : ℝ) ^ d by positivity]
  have hn_le_mK : (n : ℝ) ≤ (m n : ℝ) ^ K :=
    ((div_lt_one (pow_pos (by linarith) K)).mp hpoly).le
  calc
    _ ≤ C * ((k n : ℝ) ^ d) * Real.exp (-c * (m n : ℝ)) := hn
    _ ≤ C * (2 * (m n : ℝ) ^ K) * Real.exp (-c * (m n : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk_le.trans (by linarith))
          hC_pos.le) (Real.exp_pos _).le
    _ = (2 * C) * ((m n : ℝ) ^ K * Real.exp (-c * (m n : ℝ))) := by ring

/-! ### 2. Non-vacuity witness -/

private abbrev witnessDeg (_ : CompartmentVertex 1 3 3) : ℕ := 2

private def witnessSwap : SimpleGraph.HalfEdge witnessDeg → SimpleGraph.HalfEdge witnessDeg
  | ⟨⟨i, s⟩, t⟩ =>
    if s = 0 then ⟨⟨i, 0⟩, Fin.rev t⟩
    else if s = 1 then ⟨⟨i + fun _ ↦ 1, 2⟩, t⟩
    else ⟨⟨i - fun _ ↦ 1, 1⟩, t⟩

/-- Non-vacuity witness for `IsMacroBalancedMatching`: on the `1`-dimensional `3`-compartment
torus with `m = 3` vertices per compartment and constant degree `2`, there exists an explicit
involutive matching that is `θ`-balanced for every `θ ∈ [0, 1]` and has cross-compartment
edges. -/
theorem exists_isMacroBalancedMatching_witness :
    ∃ (deg : CompartmentVertex 1 3 3 → ℕ) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)),
      (∀ x, deg x = 2) ∧ (∀ θ ∈ Set.Icc (0 : ℝ) 1, IsMacroBalancedMatching deg θ σ) ∧
      (∃ x y, x.1 ≠ y.1 ∧ (toCompartmentGraph σ).Adj x y) := by
  have hz1 : ∀ a : ZMod 3, a + 1 ≠ a := by decide
  have hz2 : ∀ a : ZMod 3, a - 1 ≠ a := by decide
  have hz3 : ∀ a : ZMod 3, a - 1 ≠ a + 1 := by decide
  have hz_cases : ∀ a b : ZMod 3, b = a ∨ b = a + 1 ∨ b = a - 1 := by decide
  have hf_inv : Function.Involutive witnessSwap := by
    rintro ⟨⟨i, ⟨s, hs⟩⟩, ⟨t, ht⟩⟩
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · rcases (by dsimp [witnessDeg] at ht; omega : t = 0 ∨ t = 1) with rfl | rfl <;> rfl
    · dsimp [witnessSwap]; simp [add_sub_cancel_right]
    · dsimp [witnessSwap]; simp [sub_add_cancel]
  let σ : Equiv.Perm (SimpleGraph.HalfEdge witnessDeg) :=
    ⟨witnessSwap, witnessSwap, hf_inv, hf_inv⟩
  have hσ_ne : ∀ h : SimpleGraph.HalfEdge witnessDeg, σ h ≠ h := by
    rintro ⟨⟨i, ⟨s, hs⟩⟩, ⟨t, ht⟩⟩ heq
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · rcases (by dsimp [witnessDeg] at ht; omega : t = 0 ∨ t = 1) with rfl | rfl
      · have h' := congrArg (fun x : SimpleGraph.HalfEdge witnessDeg ↦ x.2.1) heq
        change (Fin.rev (0 : Fin 2)).1 = 0 at h'; simp at h'
      · have h' := congrArg (fun x : SimpleGraph.HalfEdge witnessDeg ↦ x.2.1) heq
        change (Fin.rev (1 : Fin 2)).1 = 1 at h'; simp at h'
    · have h' := congrArg (fun x : SimpleGraph.HalfEdge witnessDeg ↦ x.1.2.1) heq
      change (2 : ℕ) = 1 at h'; omega
    · have h' := congrArg (fun x : SimpleGraph.HalfEdge witnessDeg ↦ x.1.2.1) heq
      change (1 : ℕ) = 2 at h'; omega
  have hmax : IsMaximalAllowedMatching σ := by
    rw [isMaximalAllowedMatching_iff, isAllowedPartialMatching_iff]
    refine ⟨⟨hf_inv, fun _ _ ↦ ?_⟩, fun h₁ _ hh₁ ↦ (hσ_ne h₁ hh₁).elim⟩
    rw [areAllowedCompartments_iff, ProbabilityTheory.torusLeeDist_def, Fin.sum_univ_one]
    exact (by decide : ∀ a b : ZMod 3, ProbabilityTheory.torusCoordDist 3 a b ≤ 1) _ _
  have hhalf : ∀ i : CompartmentIdx 1 3, halfTotalDeg witnessDeg i = 3 := fun i ↦ by
    rw [halfTotalDeg_def]
    simp only [witnessDeg, Finset.sum_const, card_compartmentFinset, nsmul_eq_mul]; norm_num
  have hdir : ∀ i j : CompartmentIdx 1 3, directedStubCount σ i j = 2 := by
    intro i j; rw [directedStubCount_def]
    let s₀ : Fin 3 := if j 0 = i 0 then 0 else if j 0 = i 0 + 1 then 1 else 2
    have hiff : ∀ h : SimpleGraph.HalfEdge witnessDeg,
        (h.1.1 = i ∧ σ h ≠ h ∧ (σ h).1.1 = j) ↔ h.1 = (i, s₀) := by
      rintro ⟨⟨i', ⟨s, hs⟩⟩, t⟩; constructor
      · rintro ⟨rfl, _, hσj⟩
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
        · have h0 : i' 0 = j 0 := congrFun hσj 0; simp [s₀, h0]
        · have h0 : i' 0 + 1 = j 0 := congrFun hσj 0; simp [s₀, ← h0, hz1 (i' 0)]
        · have h0 : i' 0 - 1 = j 0 := congrFun hσj 0
          simp [s₀, ← h0, hz2 (i' 0), hz3 (i' 0)]
      · intro hs'; have hi' : i' = i := congrArg Prod.fst hs'
        have hs'' : (⟨s, hs⟩ : Fin 3) = s₀ := congrArg Prod.snd hs'
        refine ⟨hi', hσ_ne _, ?_⟩
        rcases hz_cases (i 0) (j 0) with hj0 | hj0 | hj0
        · have hs0 : s = 0 := congrArg Fin.val (hs''.trans (show s₀ = 0 by simp [s₀, hj0]))
          subst hs0; rw [hi']; ext r; fin_cases r; exact hj0.symm
        · have hs1 : s = 1 :=
            congrArg Fin.val (hs''.trans (show s₀ = 1 by simp [s₀, hj0, hz1 (i 0)]))
          subst hs1; rw [hi']; ext r; fin_cases r; exact hj0.symm
        · have hs2 : s = 2 :=
            congrArg Fin.val (hs''.trans (show s₀ = 2 by simp [s₀, hj0, hz2 (i 0), hz3 (i 0)]))
          subst hs2; rw [hi']; ext r; fin_cases r; exact hj0.symm
    have hcard_eq : #(Finset.univ.filter (fun h : SimpleGraph.HalfEdge witnessDeg ↦
        h.1 = (i, s₀))) = #(Finset.univ : Finset (Fin 2)) := by
      symm; refine Finset.card_bij (fun t _ ↦ ⟨(i, s₀), t⟩)
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ heq ↦ by cases heq; rfl) ?_
      rintro ⟨v, t⟩ hh; obtain rfl := (Finset.mem_filter.mp hh).2
      exact ⟨t, Finset.mem_univ t, rfl⟩
    rw [Finset.filter_congr (fun h _ ↦ hiff h), hcard_eq, Finset.card_fin]
  refine ⟨witnessDeg, σ, fun _ ↦ rfl,
    fun θ hθ ↦ isMacroBalancedMatching_iff.mpr ⟨hmax, fun i j _ ↦ ?_⟩, ?_⟩
  · rw [hhalf i, hdir i j]; push_cast; nlinarith [hθ.1]
  · let h₁ : SimpleGraph.HalfEdge witnessDeg := ⟨⟨0, 1⟩, 0⟩
    refine ⟨h₁.1, (σ h₁).1, ?_, (toCompartmentGraph_adj_of_involutive hf_inv _ _).mpr
      ⟨h₁, hσ_ne h₁, rfl, rfl⟩⟩
    intro heq
    have hσ1 : (σ h₁).1.1 = (0 : CompartmentIdx 1 3) + fun _ ↦ 1 := rfl
    have h0 : (0 : ZMod 3) = 1 := by simpa [h₁, hσ1] using congrFun heq 0
    exact (by decide : (0 : ZMod 3) ≠ 1) h0

end Papers.arxiv_2108_04112

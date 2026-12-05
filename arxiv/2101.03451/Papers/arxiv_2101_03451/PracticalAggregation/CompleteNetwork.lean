module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2101_03451.PracticalAggregation.GeneralNetwork

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2101_03451.WellPosednessSpecial

/-!
# Practical Synchronization and Aggregation on Complete Networks

This module formalizes `Lemmas L4.1, L4.3–L4.5` and `Theorem T4.1` of `arXiv:2101.03451v1`
(Ha–Hwang–Park, Section 4.1), establishing the complete-graph zero-free-flow pairwise Gram
derivative (`complete_pairGram_hasDerivAt`), delay-deficit Lipschitz bound
(`complete_norm_pairDeficit_sub_delayed_le`), squared-deficit differential inequality
(`complete_norm_sq_pairDeficit_hasDerivAt_le`), ensemble upper right Dini derivative bound
(`complete_ensemblePairDeficit_upperRightDini_le`), and practical synchronization and
`IsPracticalAggregation` (`complete_practicalPairDeficit`, `complete_practicalAggregation`, with
solution-conditioned variants `complete_practicalPairDeficit_of_sol`,
`complete_practicalAggregation_of_sol`) whenever `2 * |κ₁| < κ₀` and
`ensemblePairDeficit hN (fun _ ↦ z0) 0 < 1 - 2 * |κ₁| / κ₀`.

## Main declarations

* `complete_pairGram_hasDerivAt`, `complete_norm_pairDeficit_sub_delayed_le`,
  `complete_norm_sq_pairDeficit_hasDerivAt_le`, `complete_ensemblePairDeficit_upperRightDini_le`
* `complete_practicalPairDeficit_of_sol`, `complete_practicalPairDeficit`
* `complete_practicalAggregation_of_sol`, `complete_practicalAggregation`

## Source correspondence

* `arXiv:2101.03451v1`, Section 4.1 (`Lemma L4.1`, `Lemma L4.3`, `Lemma L4.4`, `Lemma L4.5`,
  `Theorem T4.1`): `complete_pairGram_hasDerivAt`, `complete_norm_pairDeficit_sub_delayed_le`,
  `complete_norm_sq_pairDeficit_hasDerivAt_le`, `complete_ensemblePairDeficit_upperRightDini_le`,
  `complete_practicalPairDeficit`, `complete_practicalAggregation`.

## Formalization notes

* In `arXiv:2101.03451v1`, Lemma `L4.3` (and consequently Lemmas `L4.4` and `L4.5`) omits the
  delay-step domain condition `τ ≤ t`.
* In `arXiv:2101.03451v1`, Theorem `T4.1` (line 933) prints `L(0) < 1 = 2|κ₁|/κ₀` alongside
  `2|κ₁| < κ₀`, where `=` is a typographical slip for `-` (cf. Section 4.1.2, line 1223:
  `L(0) < 1 - 2|κ₁|/κ₀`).
-/

@[expose] public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451


/-! ### 4. Complete Network Topology Specialization
(`Section 4.1`, `Lemmas L4.1–L4.5`, `Theorem T4.1`) -/

private lemma complete_mem_skewAdjoint_zero {d N : ℕ} :
    ∀ _ : Fin N, (0 : Matrix (Fin d) (Fin d) ℂ) ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
  fun _ ↦ zero_mem _

private lemma generalOpDelayConst_complete_eq (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N) :
    generalOpDelayConst κ₀ κ₁ (fun _ _ ↦ 1) (fun _ : Fin N ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) =
      completeDelayConst κ₀ κ₁ N := by
  rw [generalOpDelayConst_def, completeDelayConst_def]
  have hsup0 : ((Finset.univ.sup
      (fun _ : Fin N ↦ ‖(0 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin.toContinuousLinearMap‖₊) :
      ℝ≥0) : ℝ) = 0 := by
    have hle : Finset.univ.sup
        (fun _ : Fin N ↦ ‖(0 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin.toContinuousLinearMap‖₊) ≤
        0 := Finset.sup_le fun _ _ ↦ by simp
    exact NNReal.coe_eq_zero.mpr (le_antisymm hle bot_le)
  have hmax1 : Matrix.entryMaxNorm (Matrix.of fun _ _ : Fin N ↦ (1 : ℝ)) = 1 := by
    refine le_antisymm ((Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun _ _ ↦ by norm_num⟩) ?_
    simpa using Matrix.abs_entry_le_entryMaxNorm
      (Matrix.of fun _ _ : Fin N ↦ (1 : ℝ)) ⟨0, hN⟩ ⟨0, hN⟩
  rw [hsup0, hmax1]
  ring

/-- Exact time derivative of `pairGram z i j` along a global solution to the complete-graph
zero-free-flow delayed LHS system at any `t > 0`. -/
theorem complete_pairGram_hasDerivAt (κ₀ κ₁ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCompleteLHSSol κ₀ κ₁ φ τ z)
    (i j : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (pairGram z i j)
      (((κ₀ / (N : ℝ) : ℝ) : ℂ) *
         ∑ k ∈ Finset.univ.erase i,
           (delayedPairGram z τ k j t -
             starRingEnd ℂ (delayedPairGram z τ k i t) * pairGram z i j t) +
       ((κ₀ / (N : ℝ) : ℝ) : ℂ) *
         ∑ k ∈ Finset.univ.erase j,
           (starRingEnd ℂ (delayedPairGram z τ k i t) -
             delayedPairGram z τ k j t * pairGram z i j t) +
       ((κ₁ / (N : ℝ) : ℝ) : ℂ) *
         ∑ k ∈ Finset.univ.erase i,
           (delayedPairGram z τ k i t -
             starRingEnd ℂ (delayedPairGram z τ k i t)) * pairGram z i j t +
       ((κ₁ / (N : ℝ) : ℝ) : ℂ) *
         ∑ k ∈ Finset.univ.erase j,
           (starRingEnd ℂ (delayedPairGram z τ k j t) -
             delayedPairGram z τ k j t) * pairGram z i j t) t := by
  have hgen := general_pairGram_hasDerivAt κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0)
    complete_mem_skewAdjoint_zero φ τ hτ hφ ((isGlobalCompleteLHSSol_iff κ₀ κ₁ φ τ z).mp hz)
    i j ht
  simpa [sub_zero, map_zero, LinearMap.zero_apply, inner_zero_left, zero_add] using hgen

/-- Delay-deficit Lipschitz bound for the complete-graph zero-free-flow delayed LHS system:
`‖pairDeficit z i j t - delayedPairDeficit z τ i j t‖ ≤ τ * completeDelayConst κ₀ κ₁ N` for all
`t ≥ τ`. -/
theorem complete_norm_pairDeficit_sub_delayed_le (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCompleteLHSSol κ₀ κ₁ φ τ z)
    (i j : Fin N) {t : ℝ} (ht : τ ≤ t) :
    ‖pairDeficit z i j t - delayedPairDeficit z τ i j t‖ ≤ τ * completeDelayConst κ₀ κ₁ N := by
  have hgen := general_norm_pairDeficit_sub_delayed_le_op κ₀ κ₁ (fun _ _ ↦ 1)
    (fun _ _ ↦ zero_le_one) (fun _ ↦ 0) complete_mem_skewAdjoint_zero φ τ hτ hκ₀ hφ
    ((isGlobalCompleteLHSSol_iff κ₀ κ₁ φ τ z).mp hz) i j ht
  rwa [generalOpDelayConst_complete_eq κ₀ κ₁ hN] at hgen

/-- Pairwise squared-deficit differential inequality along a global solution to the complete-graph
zero-free-flow delayed LHS system. -/
theorem complete_norm_sq_pairDeficit_hasDerivAt_le (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCompleteLHSSol κ₀ κ₁ φ τ z)
    (i j : Fin N) {t : ℝ} (ht : τ ≤ t) (ht_pos : 0 < t) :
    HasDerivAt (fun s ↦ ‖pairDeficit z i j s‖ ^ 2)
      (deriv (fun s ↦ ‖pairDeficit z i j s‖ ^ 2) t) t ∧
    deriv (fun s ↦ ‖pairDeficit z i j s‖ ^ 2) t ≤
      -(2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
        ‖pairDeficit z i j t‖ ^ 2 * (inner ℂ (z (t - τ) k) (z t i + z t j)).re +
      4 * |κ₁| * ‖pairDeficit z i j t‖ *
        (‖1 - inner ℂ (ensembleCenter (z t)) (z t i)‖ +
         ‖1 - inner ℂ (ensembleCenter (z t)) (z t j)‖ +
         2 * completeDelayConst κ₀ κ₁ N * τ) +
      ‖pairDeficit z i j t‖ * (8 * completeDelayConst κ₀ κ₁ N * τ / (N : ℝ)) * (κ₀ + |κ₁|) +
      ‖pairDeficit z i j t‖ ^ 2 * (4 * κ₀ * completeDelayConst κ₀ κ₁ N * τ / (N : ℝ)) := by
  have hz' := (isGlobalCompleteLHSSol_iff κ₀ κ₁ φ τ z).mp hz
  have hd := general_norm_sq_pairDeficit_hasDerivAt κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0)
    complete_mem_skewAdjoint_zero φ τ hτ hφ hz' i j ht_pos
  refine ⟨hd.deriv ▸ hd, ?_⟩
  rw [hd.deriv]
  simp only [map_zero, LinearMap.zero_apply, inner_zero_left,
    mul_zero, Complex.zero_re, zero_sub, Complex.ofReal_one, one_mul, sub_self, zero_mul, add_zero]
  set C2 := completeDelayConst κ₀ κ₁ N
  have hC2_nn : 0 ≤ C2 := by
    dsimp [C2]; rw [← generalOpDelayConst_complete_eq κ₀ κ₁ (d := d) hN]
    exact generalOpDelayConst_nonneg κ₀ κ₁ hN _ _ hκ₀
  set Lij := pairDeficit z i j t
  set Lji := pairDeficit z j i t
  have hdel : ∀ p q : Fin N, ‖delayedPairDeficit z τ p q t‖ ≤ ‖pairDeficit z p q t‖ + τ * C2 :=
    fun p q ↦ by
      have hsub : ‖pairDeficit z p q t - delayedPairDeficit z τ p q t‖ ≤ τ * C2 :=
        complete_norm_pairDeficit_sub_delayed_le κ₀ κ₁ hN φ τ hτ hκ₀ hφ hz p q ht
      dsimp only [C2]
      calc ‖delayedPairDeficit z τ p q t‖
          = ‖pairDeficit z p q t - (pairDeficit z p q t - delayedPairDeficit z τ p q t)‖ := by
              ring_nf
        _ ≤ ‖pairDeficit z p q t‖ + ‖pairDeficit z p q t - delayedPairDeficit z τ p q t‖ :=
              norm_sub_le _ _
        _ ≤ ‖pairDeficit z p q t‖ + τ * completeDelayConst κ₀ κ₁ N :=
              add_le_add le_rfl hsub
  have hdiag_zero : ∀ p : Fin N, pairDeficit z p p t = 0 := fun p ↦ by
    have hzp := norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0)
      complete_mem_skewAdjoint_zero φ τ hτ hφ hz' p t (hτ.trans ht)
    rw [pairDeficit_def, inner_self_eq_norm_sq_to_K, hzp]; norm_num
  have hdel_diag : ∀ p : Fin N, ‖delayedPairDeficit z τ p p t‖ ≤ τ * C2 := fun p ↦ by
    simpa [hdiag_zero p] using hdel p p
  have hk0_main :
      -(2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
        ((2 - starRingEnd ℂ (delayedPairDeficit z τ k i t) -
            delayedPairDeficit z τ k j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ)).re =
      -(2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
        ‖Lij‖ ^ 2 * (inner ℂ (z (t - τ) k) (z t i + z t j)).re := by
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : (inner ℂ (z (t - τ) k) (z t i + z t j)).re =
        2 - (delayedPairDeficit z τ k i t).re - (delayedPairDeficit z τ k j t).re := by
      rw [inner_add_right, Complex.add_re]
      simp only [delayedPairDeficit_def, Complex.sub_re, Complex.one_re]
      ring
    rw [hinner]
    simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, sub_zero, mul_zero]
    ring
  have hk0_diag :
      (2 * κ₀ / (N : ℝ)) *
        ((2 - starRingEnd ℂ (delayedPairDeficit z τ i i t) -
            delayedPairDeficit z τ j j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ) +
          (delayedPairDeficit z τ j j t - delayedPairDeficit z τ i j t +
            starRingEnd ℂ (delayedPairDeficit z τ i i t) -
            starRingEnd ℂ (delayedPairDeficit z τ j i t)) * Lji).re ≤
      ‖Lij‖ * (8 * C2 * κ₀ * τ / (N : ℝ)) + ‖Lij‖ ^ 2 * (4 * κ₀ * C2 * τ / (N : ℝ)) := by
    have h0 := pairDeficit_hk0_diag_le (fun _ _ : Fin N ↦ (1 : ℝ)) zero_le_one zero_le_one κ₀ C2 τ
      hκ₀ z t (complete_norm_pairDeficit_sub_delayed_le κ₀ κ₁ hN φ τ hτ hκ₀ hφ hz i j ht)
      (complete_norm_pairDeficit_sub_delayed_le κ₀ κ₁ hN φ τ hτ hκ₀ hφ hz j i ht)
      (hdel_diag i) (hdel_diag j)
    change (2 * κ₀ / (N : ℝ)) *
        ((((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) -
            ((1 : ℝ) : ℂ) * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
            ((1 : ℝ) : ℂ) * delayedPairDeficit z τ j j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ) +
          (((1 : ℝ) : ℂ) * delayedPairDeficit z τ j j t -
            ((1 : ℝ) : ℂ) * delayedPairDeficit z τ i j t +
            ((1 : ℝ) : ℂ) * starRingEnd ℂ (delayedPairDeficit z τ i i t) -
            ((1 : ℝ) : ℂ) * starRingEnd ℂ (delayedPairDeficit z τ j i t)) * Lji).re ≤
      2 * C2 * κ₀ * τ / (N : ℝ) * (1 + 1) * ‖Lij‖ +
        2 * C2 * κ₀ * τ / (N : ℝ) * (1 + 1) * (‖Lij‖ ^ 2 + ‖Lij‖) at h0
    simp_rw [Complex.ofReal_one, one_mul] at h0
    rw [show (1 : ℂ) + 1 = 2 by norm_num] at h0
    exact h0.trans_eq (by ring)
  have hk1_main :
      (4 * κ₁ / (N : ℝ)) * ∑ k : Fin N,
        ((delayedPairDeficit z τ k i t).im - (delayedPairDeficit z τ k j t).im) * Lij.im ≤
      4 * |κ₁| * ‖Lij‖ *
        (‖1 - inner ℂ (ensembleCenter (z t)) (z t i)‖ +
         ‖1 - inner ℂ (ensembleCenter (z t)) (z t j)‖ + 2 * C2 * τ) := by
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    let Lci_tau : ℂ := 1 - inner ℂ (ensembleCenter (z (t - τ))) (z t i)
    let Lcj_tau : ℂ := 1 - inner ℂ (ensembleCenter (z (t - τ))) (z t j)
    have hcenter_sum : ∀ p : Fin N,
        ((1 : ℂ) / (N : ℂ)) * ∑ k : Fin N, delayedPairDeficit z τ k p t =
          1 - inner ℂ (ensembleCenter (z (t - τ))) (z t p) := fun p ↦ by
      rw [ensembleCenter_def, inner_smul_left, sum_inner]
      simp only [delayedPairDeficit_def, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Complex.conj_ofReal]
      have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast
      field_simp [hN_c]
    have hsum_eq : (4 * κ₁ / (N : ℝ)) * ∑ k : Fin N,
        ((delayedPairDeficit z τ k i t).im - (delayedPairDeficit z τ k j t).im) * Lij.im =
        4 * κ₁ * (Lci_tau - Lcj_tau).im * Lij.im := by
      have h1 : (∑ k : Fin N,
          ((delayedPairDeficit z τ k i t).im - (delayedPairDeficit z τ k j t).im) * Lij.im) =
          (∑ k : Fin N, (delayedPairDeficit z τ k i t - delayedPairDeficit z τ k j t)).im *
            Lij.im := by
        rw [← Finset.sum_mul, Complex.im_sum]
        rfl
      have h2 : (∑ k : Fin N, (delayedPairDeficit z τ k i t - delayedPairDeficit z τ k j t)).im =
          (N : ℝ) * (Lci_tau - Lcj_tau).im := by
        have hc : ∑ k : Fin N, (delayedPairDeficit z τ k i t - delayedPairDeficit z τ k j t) =
            (N : ℂ) * (Lci_tau - Lcj_tau) := by
          rw [Finset.sum_sub_distrib]
          have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          have hi : ∑ k : Fin N, delayedPairDeficit z τ k i t = (N : ℂ) * Lci_tau := by
            have h0 := congr_arg (fun w : ℂ ↦ (N : ℂ) * w) (hcenter_sum i)
            dsimp [Lci_tau]; rw [← h0]; field_simp [hN_c]
          have hj : ∑ k : Fin N, delayedPairDeficit z τ k j t = (N : ℂ) * Lcj_tau := by
            have h0 := congr_arg (fun w : ℂ ↦ (N : ℂ) * w) (hcenter_sum j)
            dsimp [Lcj_tau]; rw [← h0]; field_simp [hN_c]
          rw [hi, hj]; ring
        rw [hc]; simp [Complex.mul_im]
      rw [h1, h2]; field_simp [hN_ne]
    have hcenter_diff : ∀ q : Fin N,
        ‖(1 - inner ℂ (ensembleCenter (z t)) (z t q)) -
          (1 - inner ℂ (ensembleCenter (z (t - τ))) (z t q))‖ ≤ τ * C2 := fun q ↦ by
      have hdiff : (1 - inner ℂ (ensembleCenter (z t)) (z t q)) -
          (1 - inner ℂ (ensembleCenter (z (t - τ))) (z t q)) =
          (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin N,
            (pairDeficit z k q t - delayedPairDeficit z τ k q t) := by
        rw [show (1 - inner ℂ (ensembleCenter (z t)) (z t q)) -
            (1 - inner ℂ (ensembleCenter (z (t - τ))) (z t q)) =
            inner ℂ (ensembleCenter (z (t - τ))) (z t q) -
            inner ℂ (ensembleCenter (z t)) (z t q) by ring]
        rw [ensembleCenter_def, ensembleCenter_def, inner_smul_left, inner_smul_left, sum_inner,
          sum_inner]
        simp only [Complex.conj_ofReal]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [pairDeficit_def, delayedPairDeficit_def]; ring
      rw [hdiff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      have hsum_le : ‖∑ k : Fin N, (pairDeficit z k q t - delayedPairDeficit z τ k q t)‖ ≤
          (N : ℝ) * (τ * C2) :=
        (norm_sum_le _ _).trans (calc
          ∑ k : Fin N, ‖pairDeficit z k q t - delayedPairDeficit z τ k q t‖
              ≤ ∑ _k : Fin N, (τ * C2) := Finset.sum_le_sum fun k _ ↦
                  complete_norm_pairDeficit_sub_delayed_le κ₀ κ₁ hN φ τ hτ hκ₀ hφ hz k q ht
          _ = (N : ℝ) * (τ * C2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      calc (N : ℝ)⁻¹ * ‖_‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (τ * C2)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = τ * C2 := by field_simp [hN_ne]
    have hci_le : ‖Lci_tau‖ ≤ ‖1 - inner ℂ (ensembleCenter (z t)) (z t i)‖ + τ * C2 := by
      have hd := hcenter_diff i; dsimp [Lci_tau]
      have hsub : ‖1 - inner ℂ (ensembleCenter (z (t - τ))) (z t i)‖ ≤
          ‖1 - inner ℂ (ensembleCenter (z t)) (z t i)‖ +
            ‖(1 - inner ℂ (ensembleCenter (z t)) (z t i)) -
              (1 - inner ℂ (ensembleCenter (z (t - τ))) (z t i))‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (1 - inner ℂ (ensembleCenter (z t)) (z t i))
          ((1 - inner ℂ (ensembleCenter (z t)) (z t i)) -
            (1 - inner ℂ (ensembleCenter (z (t - τ))) (z t i)))
      linarith
    have hcj_le : ‖Lcj_tau‖ ≤ ‖1 - inner ℂ (ensembleCenter (z t)) (z t j)‖ + τ * C2 := by
      have hd := hcenter_diff j; dsimp [Lcj_tau]
      have hsub : ‖1 - inner ℂ (ensembleCenter (z (t - τ))) (z t j)‖ ≤
          ‖1 - inner ℂ (ensembleCenter (z t)) (z t j)‖ +
            ‖(1 - inner ℂ (ensembleCenter (z t)) (z t j)) -
              (1 - inner ℂ (ensembleCenter (z (t - τ))) (z t j))‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (1 - inner ℂ (ensembleCenter (z t)) (z t j))
          ((1 - inner ℂ (ensembleCenter (z t)) (z t j)) -
            (1 - inner ℂ (ensembleCenter (z (t - τ))) (z t j)))
      linarith
    rw [hsum_eq]
    calc 4 * κ₁ * (Lci_tau - Lcj_tau).im * Lij.im
        ≤ |4 * κ₁ * (Lci_tau - Lcj_tau).im * Lij.im| := le_abs_self _
      _ = 4 * |κ₁| * |(Lci_tau - Lcj_tau).im| * |Lij.im| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4)]
      _ ≤ 4 * |κ₁| * (‖Lci_tau‖ + ‖Lcj_tau‖) * ‖Lij‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
            (norm_sub_le _ _)) (mul_nonneg (by positivity) (abs_nonneg κ₁)))
            (Complex.abs_im_le_norm Lij) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg κ₁))
              (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ ≤ 4 * |κ₁| * (‖1 - inner ℂ (ensembleCenter (z t)) (z t i)‖ +
            ‖1 - inner ℂ (ensembleCenter (z t)) (z t j)‖ + 2 * C2 * τ) * ‖Lij‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (by positivity) (abs_nonneg κ₁))) (norm_nonneg _)
      _ = _ := by ring
  have hk1_diag :
      -(4 * κ₁ / (N : ℝ)) *
        ((delayedPairDeficit z τ i i t).im - (delayedPairDeficit z τ j j t).im) * Lij.im ≤
      ‖Lij‖ * (8 * C2 * |κ₁| * τ / (N : ℝ)) := by
    have h0 := pairDeficit_hk1_diag_le (fun _ _ : Fin N ↦ (1 : ℝ)) zero_le_one zero_le_one κ₁ C2 τ
      hτ hC2_nn z t (hdel_diag i) (hdel_diag j)
    simpa only [one_mul] using h0.trans_eq (by ring)
  have hdiag_comb :
      ‖Lij‖ * (8 * C2 * κ₀ * τ / (N : ℝ)) + ‖Lij‖ * (8 * C2 * |κ₁| * τ / (N : ℝ)) =
      ‖Lij‖ * (8 * C2 * τ / (N : ℝ)) * (κ₀ + |κ₁|) := by ring
  linarith

private lemma complete_ensemblePairDeficit_upperRightDini_le_of_pos (κ₀ κ₁ : ℝ) {d N : ℕ}
    (hN : 0 < N) (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 < τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCompleteLHSSol κ₀ κ₁ φ τ z)
    {t : ℝ} (ht : τ ≤ t) (hL : 0 < ensemblePairDeficit hN z t) :
    Real.upperRightDini (ensemblePairDeficit hN z) t ≤
      ((2 * κ₀ * ensemblePairDeficit hN z t ^ 2 +
        (-2 * κ₀ + 2 * completeDelayConst κ₀ κ₁ N * κ₀ * τ + 4 * |κ₁| +
          2 * completeDelayConst κ₀ κ₁ N * κ₀ * τ / (N : ℝ)) *
          ensemblePairDeficit hN z t +
        (4 * completeDelayConst κ₀ κ₁ N * |κ₁| * τ +
          4 * completeDelayConst κ₀ κ₁ N * τ / (N : ℝ) * (κ₀ + 2 * |κ₁|)) : ℝ) : EReal) := by
  have ht_pos : 0 < t := hτ.trans_le ht
  have hz' := (isGlobalCompleteLHSSol_iff κ₀ κ₁ φ τ z).mp hz
  have hcont_z : ContinuousOn z (Set.Ici (-τ)) :=
    continuousOn_pi.mpr ((isGlobalLHSSol_iff κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0) φ τ z).mp hz').2.1
  have hcont_pair : ∀ p : Fin N × Fin N,
      ContinuousWithinAt (fun s ↦ ‖pairDeficit z p.1 p.2 s‖) (Set.Ici t) t := fun p ↦
    ((continuousOn_const.sub ((continuousOn_pi.mp hcont_z p.1).inner
      (continuousOn_pi.mp hcont_z p.2))).norm.mono
      (Set.Ici_subset_Ici.mpr (by linarith))) t self_mem_Ici
  rw [show ensemblePairDeficit hN z = fun s ↦ Finset.univ.sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun p : Fin N × Fin N ↦ ‖pairDeficit z p.1 p.2 s‖)
    from funext fun s ↦ ensemblePairDeficit_def hN z s]
  refine Real.upperRightDini_finset_sup'_le ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    (fun p _ ↦ hcont_pair p) fun p _ hp ↦ ?_
  obtain ⟨hderiv_sq, hle_sq⟩ := complete_norm_sq_pairDeficit_hasDerivAt_le κ₀ κ₁ hN φ τ hτ.le
    hκ₀ hφ hz p.1 p.2 ht ht_pos
  set L := ensemblePairDeficit hN z t
  change ‖pairDeficit z p.1 p.2 t‖ = L at hp
  set C2 := completeDelayConst κ₀ κ₁ N
  have hC2_nn : 0 ≤ C2 := by
    dsimp [C2]; rw [← generalOpDelayConst_complete_eq κ₀ κ₁ (d := d) hN]
    exact generalOpDelayConst_nonneg κ₀ κ₁ hN _ _ hκ₀
  have hderiv_norm : HasDerivAt (fun s ↦ ‖pairDeficit z p.1 p.2 s‖)
      (deriv (fun s ↦ ‖pairDeficit z p.1 p.2 s‖ ^ 2) t / (2 * L)) t := by
    have hsqrt := hderiv_sq.sqrt (sq_pos_of_pos (hp.symm ▸ hL)).ne'
    have hfun : (fun s ↦ Real.sqrt (‖pairDeficit z p.1 p.2 s‖ ^ 2)) =
        fun s ↦ ‖pairDeficit z p.1 p.2 s‖ := funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
    rw [hfun, Real.sqrt_sq (norm_nonneg _), hp] at hsqrt
    exact hsqrt
  have hcenter_le : ∀ q : Fin N, ‖1 - inner ℂ (ensembleCenter (z t)) (z t q)‖ ≤ L := fun q ↦ by
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hdiff : 1 - inner ℂ (ensembleCenter (z t)) (z t q) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin N, pairDeficit z k q t := by
      rw [ensembleCenter_def, inner_smul_left, sum_inner]
      simp only [Complex.conj_ofReal]
      have h1 : (1 : ℂ) = ∑ _k : Fin N, (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
        have h : (1 : ℝ) = ∑ _k : Fin N, (N : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_inv_cancel₀ hN_ne]
        exact_mod_cast h
      calc 1 - (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin N, inner ℂ (z t k) (z t q)
          = (∑ _k : Fin N, (((N : ℝ)⁻¹ : ℝ) : ℂ)) -
              ∑ k : Fin N, (((N : ℝ)⁻¹ : ℝ) : ℂ) * inner ℂ (z t k) (z t q) := by
              rw [h1, Finset.mul_sum]
        _ = ∑ k : Fin N, (((N : ℝ)⁻¹ : ℝ) : ℂ) * pairDeficit z k q t := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [pairDeficit_def]; ring
        _ = (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin N, pairDeficit z k q t := by
              rw [← Finset.mul_sum]
    rw [hdiff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, pairDeficit z k q t‖
        ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, L := mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_pairDeficit_le hN z t k q))
            (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = L := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  have hre_sum :
      2 * (N : ℝ) * (1 - L - τ * C2) ≤
        ∑ k : Fin N, (inner ℂ (z (t - τ) k) (z t p.1 + z t p.2)).re := by
    have hterm : ∀ k : Fin N,
        2 * (1 - L - τ * C2) ≤ (inner ℂ (z (t - τ) k) (z t p.1 + z t p.2)).re := fun k ↦ by
      have hinner : (inner ℂ (z (t - τ) k) (z t p.1 + z t p.2)).re =
          2 - (delayedPairDeficit z τ k p.1 t).re - (delayedPairDeficit z τ k p.2 t).re := by
        rw [inner_add_right, Complex.add_re]
        simp only [delayedPairDeficit_def, Complex.sub_re, Complex.one_re]
        ring
      have h1 : (delayedPairDeficit z τ k p.1 t).re ≤ L + τ * C2 :=
        (Complex.re_le_norm _).trans <| calc
          ‖delayedPairDeficit z τ k p.1 t‖
              = ‖pairDeficit z k p.1 t -
                  (pairDeficit z k p.1 t - delayedPairDeficit z τ k p.1 t)‖ := by ring_nf
            _ ≤ ‖pairDeficit z k p.1 t‖ +
                  ‖pairDeficit z k p.1 t - delayedPairDeficit z τ k p.1 t‖ := norm_sub_le _ _
            _ ≤ L + τ * C2 := add_le_add (norm_pairDeficit_le hN z t k p.1)
                  (complete_norm_pairDeficit_sub_delayed_le κ₀ κ₁ hN φ τ hτ.le hκ₀ hφ hz k p.1 ht)
      have h2 : (delayedPairDeficit z τ k p.2 t).re ≤ L + τ * C2 :=
        (Complex.re_le_norm _).trans <| calc
          ‖delayedPairDeficit z τ k p.2 t‖
              = ‖pairDeficit z k p.2 t -
                  (pairDeficit z k p.2 t - delayedPairDeficit z τ k p.2 t)‖ := by ring_nf
            _ ≤ ‖pairDeficit z k p.2 t‖ +
                  ‖pairDeficit z k p.2 t - delayedPairDeficit z τ k p.2 t‖ := norm_sub_le _ _
            _ ≤ L + τ * C2 := add_le_add (norm_pairDeficit_le hN z t k p.2)
                  (complete_norm_pairDeficit_sub_delayed_le κ₀ κ₁ hN φ τ hτ.le hκ₀ hφ hz k p.2 ht)
      linarith
    calc 2 * (N : ℝ) * (1 - L - τ * C2)
        = ∑ _k : Fin N, 2 * (1 - L - τ * C2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ k : Fin N, (inner ℂ (z (t - τ) k) (z t p.1 + z t p.2)).re :=
          Finset.sum_le_sum fun k _ ↦ hterm k
  have hterm1 :
      -(2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
          L ^ 2 * (inner ℂ (z (t - τ) k) (z t p.1 + z t p.2)).re ≤
        4 * κ₀ * L ^ 3 + (-4 * κ₀ + 4 * C2 * κ₀ * τ) * L ^ 2 := by
    rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hre_sum
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hκ₀) (Nat.cast_nonneg N)) (sq_nonneg L))
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have heq : (2 * κ₀ / (N : ℝ)) * L ^ 2 * (2 * (N : ℝ) * (1 - L - τ * C2)) =
        -(4 * κ₀ * L ^ 3 + (-4 * κ₀ + 4 * C2 * κ₀ * τ) * L ^ 2) := by field_simp [hN_ne]; ring
    linarith
  have hterm2 :
      4 * |κ₁| * L *
          (‖1 - inner ℂ (ensembleCenter (z t)) (z t p.1)‖ +
           ‖1 - inner ℂ (ensembleCenter (z t)) (z t p.2)‖ + 2 * C2 * τ) ≤
        8 * |κ₁| * L ^ 2 + 8 * C2 * |κ₁| * τ * L := by
    have hc1 := hcenter_le p.1
    have hc2 := hcenter_le p.2
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
        ‖1 - inner ℂ (ensembleCenter (z t)) (z t p.1)‖ +
          ‖1 - inner ℂ (ensembleCenter (z t)) (z t p.2)‖ + 2 * C2 * τ ≤ L + L + 2 * C2 * τ)
      (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4) (abs_nonneg κ₁)) hL.le)
    linarith
  have hterm3 :
      L * (8 * C2 * τ / (N : ℝ)) * (κ₀ + |κ₁|) ≤
        L * (8 * C2 * τ / (N : ℝ)) * (κ₀ + 2 * |κ₁|) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg κ₁])
      (mul_nonneg hL.le (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hC2_nn) hτ.le)
        (Nat.cast_nonneg N)))
  rw [hp] at hle_sq
  have hle_L : deriv (fun s ↦ ‖pairDeficit z p.1 p.2 s‖ ^ 2) t ≤
      2 * L * (2 * κ₀ * L ^ 2 +
        (-2 * κ₀ + 2 * C2 * κ₀ * τ + 4 * |κ₁| + 2 * C2 * κ₀ * τ / (N : ℝ)) * L +
        (4 * C2 * |κ₁| * τ + 4 * C2 * τ / (N : ℝ) * (κ₀ + 2 * |κ₁|))) := by
    have hcomb : deriv (fun s ↦ ‖pairDeficit z p.1 p.2 s‖ ^ 2) t ≤
        (4 * κ₀ * L ^ 3 + (-4 * κ₀ + 4 * C2 * κ₀ * τ) * L ^ 2) +
        (8 * |κ₁| * L ^ 2 + 8 * C2 * |κ₁| * τ * L) +
        L * (8 * C2 * τ / (N : ℝ)) * (κ₀ + 2 * |κ₁|) +
        L ^ 2 * (4 * κ₀ * C2 * τ / (N : ℝ)) := by linarith
    exact hcomb.trans_eq (by ring)
  rw [Real.upperRightDini_eq_of_hasDerivAt hderiv_norm, EReal.coe_le_coe_iff,
    div_le_iff₀ (mul_pos zero_lt_two hL)]
  exact hle_L.trans_eq (mul_comm _ _)

/-- Ensemble upper right Dini derivative bound along a global solution to the complete-graph
zero-free-flow delayed LHS system whenever `0 < τ ≤ t`. -/
theorem complete_ensemblePairDeficit_upperRightDini_le (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 < τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCompleteLHSSol κ₀ κ₁ φ τ z)
    {t : ℝ} (ht : τ ≤ t) :
    Real.upperRightDini (ensemblePairDeficit hN z) t ≤
      ((2 * κ₀ * ensemblePairDeficit hN z t ^ 2 +
        (-2 * κ₀ + 2 * completeDelayConst κ₀ κ₁ N * κ₀ * τ + 4 * |κ₁| +
          2 * completeDelayConst κ₀ κ₁ N * κ₀ * τ / (N : ℝ)) *
          ensemblePairDeficit hN z t +
        (4 * completeDelayConst κ₀ κ₁ N * |κ₁| * τ +
          4 * completeDelayConst κ₀ κ₁ N * τ / (N : ℝ) * (κ₀ + 2 * |κ₁|)) : ℝ) : EReal) := by
  have hz' := (isGlobalCompleteLHSSol_iff κ₀ κ₁ φ τ z).mp hz
  have hcont_z : ContinuousOn z (Set.Ici (-τ)) :=
    continuousOn_pi.mpr ((isGlobalLHSSol_iff κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0) φ τ z).mp hz').2.1
  have hcont_L : ContinuousOn (ensemblePairDeficit hN z) (Set.Ici t) :=
    (continuousOn_ensemblePairDeficit hN hcont_z).mono (Set.Ici_subset_Ici.mpr (by linarith))
  have hC2_nn : 0 ≤ completeDelayConst κ₀ κ₁ N := by
    rw [← generalOpDelayConst_complete_eq κ₀ κ₁ (d := d) hN]
    exact generalOpDelayConst_nonneg κ₀ κ₁ hN _ _ hκ₀
  have hR_cont : ContinuousOn
      (fun s ↦ 2 * κ₀ * ensemblePairDeficit hN z s ^ 2 +
        (-2 * κ₀ + 2 * completeDelayConst κ₀ κ₁ N * κ₀ * τ + 4 * |κ₁| +
          2 * completeDelayConst κ₀ κ₁ N * κ₀ * τ / (N : ℝ)) *
          ensemblePairDeficit hN z s +
        (4 * completeDelayConst κ₀ κ₁ N * |κ₁| * τ +
          4 * completeDelayConst κ₀ κ₁ N * τ / (N : ℝ) * (κ₀ + 2 * |κ₁|)))
      (Set.Ici t) :=
    ((continuousOn_const.mul (hcont_L.pow 2)).add
      (continuousOn_const.mul hcont_L)).add continuousOn_const
  refine upperRightDini_le_of_pos_nhdsGT hcont_L (fun s _ ↦ ensemblePairDeficit_nonneg hN z s)
    (hR_cont t self_mem_Ici) (fun h0 ↦ ?_) (fun s hs hL ↦
      complete_ensemblePairDeficit_upperRightDini_le_of_pos κ₀ κ₁ hN φ τ hτ hκ₀ hφ hz
        (ht.trans hs) hL)
  rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero, add_zero, zero_add]
  positivity

/-- Solution-conditioned practical synchronization for the complete-graph zero-free-flow delayed LHS
system: if `2 * |κ₁| < κ₀` and `ensemblePairDeficit hN (fun _ ↦ z0) 0 < 1 - 2 * |κ₁| / κ₀`,
then `lim_{τ → 0⁺} limsup_{t → ∞} ensemblePairDeficit hN (z τ) t = 0`. -/
theorem complete_practicalPairDeficit_of_sol (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (hκ₁ : 2 * |κ₁| < κ₀) (z0 : Ensemble d N)
    (hinit : ensemblePairDeficit hN (fun _ ↦ z0) 0 < 1 - 2 * |κ₁| / κ₀)
    (φ z : ℝ → ℝ → Ensemble d N)
    (hz : ∀ τ : ℝ, 0 < τ →
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ τ t j‖ = 1) ∧
      φ τ 0 = z0 ∧
      IsGlobalCompleteLHSSol κ₀ κ₁ (φ τ) τ (z τ)) :
    Tendsto (fun τ ↦ limsup (fun t ↦ ensemblePairDeficit hN (z τ) t) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hκ₀ : 0 < κ₀ := by linarith [abs_nonneg κ₁]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let θ : ℝ := 1 - 2 * |κ₁| / κ₀
  have hθ_pos : 0 < θ := sub_pos.mpr ((div_lt_one hκ₀).mpr hκ₁)
  let L0 : ℝ := ensemblePairDeficit hN (fun _ ↦ z0) 0
  let M : ℝ := (L0 + θ) / 2
  have hL0_lt_M : L0 < M := by dsimp [M]; linarith [hinit, hθ_pos]
  have hM_lt_θ : M < θ := by dsimp [M]; linarith [hinit, hθ_pos]
  have hM_pos : 0 < M := (ensemblePairDeficit_nonneg hN (fun _ ↦ z0) 0).trans_lt hL0_lt_M
  let ε' : ℝ := min (ε / 2) ((θ - M) / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos (sub_pos.mpr hM_lt_θ))
  have hε'M_lt_θ : ε' + M < θ := by linarith [min_le_right (ε / 2) ((θ - M) / 2)]
  let C2 : ℝ := completeDelayConst κ₀ κ₁ N
  have hC2_nn : 0 ≤ C2 := by
    dsimp [C2]; rw [← generalOpDelayConst_complete_eq κ₀ κ₁ (d := d) hN]
    exact generalOpDelayConst_nonneg κ₀ κ₁ hN _ _ hκ₀.le
  let η : ℝ := κ₀ * ε' * (θ - (ε' + M))
  have hη_pos : 0 < η := mul_pos (mul_pos hκ₀ hε'_pos) (sub_pos.mpr hε'M_lt_θ)
  let B : ℝ := C2 * (2 * κ₀ * (1 + 1 / (N : ℝ)) * (ε' + M) + 4 * |κ₁| +
    4 / (N : ℝ) * (κ₀ + 2 * |κ₁|))
  have hB_nn : 0 ≤ B := by
    dsimp [B]
    have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hEM_nn : 0 ≤ ε' + M := (add_pos hε'_pos hM_pos).le
    positivity
  let τ₀ : ℝ := min ((M - L0) / (2 * C2 + 1)) (η / (B + 1))
  have hτ₀_pos : 0 < τ₀ :=
    lt_min (div_pos (sub_pos.mpr hL0_lt_M) (by linarith)) (div_pos hη_pos (by linarith))
  refine ⟨τ₀, hτ₀_pos, fun τ (hτ_pos : 0 < τ) hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hdist
  obtain ⟨hφ_norm, hφ0, hz_sol⟩ := hz τ hτ_pos
  have hz_gen := (isGlobalCompleteLHSSol_iff κ₀ κ₁ (φ τ) τ (z τ)).mp hz_sol
  have hz0_eq : z τ 0 = z0 := by
    rw [((isGlobalLHSSol_iff κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0) (φ τ) τ (z τ)).mp hz_gen).1 0
      ⟨neg_nonpos.mpr hτ_pos.le, le_rfl⟩, hφ0]
  have hL_tau_lt : ensemblePairDeficit hN (z τ) τ < ε' + M := by
    have h1 := ensemblePairDeficit_apply_le_add κ₀ κ₁ hN (fun _ _ ↦ 1)
      (fun _ _ ↦ zero_le_one) (fun _ ↦ 0) complete_mem_skewAdjoint_zero (φ τ) τ hτ_pos.le
      hκ₀.le hφ_norm hz_gen
    rw [generalOpDelayConst_complete_eq κ₀ κ₁ hN, ensemblePairDeficit_zero_eq hN hz0_eq] at h1
    have hτ1 : τ < (M - L0) / (2 * C2 + 1) := hdist.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ (by linarith)] at hτ1
    nlinarith [hτ_pos]
  have hcont_L : ContinuousOn (fun t ↦ ensemblePairDeficit hN (z τ) t) (Set.Ici (-τ)) :=
    continuousOn_ensemblePairDeficit hN (continuousOn_pi.mpr
      ((isGlobalLHSSol_iff κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0) (φ τ) τ (z τ)).mp hz_gen).2.1)
  have hdini_L : ∀ t ≥ τ, ε' < ensemblePairDeficit hN (z τ) t →
      ensemblePairDeficit hN (z τ) t ≤ ε' + M →
      Real.upperRightDini (fun s ↦ ensemblePairDeficit hN (z τ) s) t ≤ ((-η : ℝ) : EReal) := by
    intro t ht hgt hle
    have hL_pos : 0 < ensemblePairDeficit hN (z τ) t := hε'_pos.trans hgt
    refine (complete_ensemblePairDeficit_upperRightDini_le κ₀ κ₁ hN (φ τ) τ hτ_pos hκ₀.le
      hφ_norm hz_sol ht).trans (EReal.coe_le_coe_iff.mpr ?_)
    set x := ensemblePairDeficit hN (z τ) t
    have hquad :
        2 * κ₀ * x ^ 2 +
          (-2 * κ₀ + 2 * C2 * κ₀ * τ + 4 * |κ₁| + 2 * C2 * κ₀ * τ / (N : ℝ)) * x +
          (4 * C2 * |κ₁| * τ + 4 * C2 * τ / (N : ℝ) * (κ₀ + 2 * |κ₁|)) =
        -2 * κ₀ * x * (θ - x) +
          τ * (C2 * (2 * κ₀ * (1 + 1 / (N : ℝ)) * x + 4 * |κ₁| +
            4 / (N : ℝ) * (κ₀ + 2 * |κ₁|))) := by
      dsimp [θ]; field_simp [hκ₀.ne']; ring
    have hmain : -2 * κ₀ * x * (θ - x) ≤ -2 * η := by
      have h1 : η ≤ κ₀ * x * (θ - x) := mul_le_mul (mul_le_mul_of_nonneg_left hgt.le hκ₀.le)
        (by linarith) (sub_pos.mpr hε'M_lt_θ).le (mul_pos hκ₀ hL_pos).le
      linarith
    have herr : τ * (C2 * (2 * κ₀ * (1 + 1 / (N : ℝ)) * x + 4 * |κ₁| +
        4 / (N : ℝ) * (κ₀ + 2 * |κ₁|))) ≤ η := by
      have h1 : C2 * (2 * κ₀ * (1 + 1 / (N : ℝ)) * x + 4 * |κ₁| +
          4 / (N : ℝ) * (κ₀ + 2 * |κ₁|)) ≤ B := by
        dsimp [B]
        refine mul_le_mul_of_nonneg_left ?_ hC2_nn
        have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * κ₀ * (1 + 1 / (N : ℝ)))]
      have hτ2 : τ < η / (B + 1) := hdist.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by linarith)] at hτ2
      calc τ * (C2 * _) ≤ τ * B := mul_le_mul_of_nonneg_left h1 hτ_pos.le
        _ ≤ τ * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
        _ ≤ η := hτ2.le
    change 2 * κ₀ * x ^ 2 +
      (-2 * κ₀ + 2 * C2 * κ₀ * τ + 4 * |κ₁| + 2 * C2 * κ₀ * τ / (N : ℝ)) * x +
      (4 * C2 * |κ₁| * τ + 4 * C2 * τ / (N : ℝ) * (κ₀ + 2 * |κ₁|)) ≤ -η
    linarith
  have hsup_le := limsup_le_of_upperRightDini_le_neg hτ_pos hM_pos hη_pos hcont_L
    (fun t _ ↦ ensemblePairDeficit_nonneg hN (z τ) t) hL_tau_lt hdini_L
  have hsup_nn := (limsup_pairDeficit_bounds hN fun t ht j ↦
    norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0)
      complete_mem_skewAdjoint_zero (φ τ) τ hτ_pos.le hφ_norm hz_gen j t ht).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith [min_le_left (ε / 2) ((θ - M) / 2)]

/-- Practical synchronization for the complete-graph zero-free-flow delayed LHS system
(`Theorem T4.1`), unconditional in continuous unit-sphere initial data `φ`: if `2 * |κ₁| < κ₀`
and `ensemblePairDeficit hN (fun _ ↦ z0) 0 < 1 - 2 * |κ₁| / κ₀`, then
`lim_{τ → 0⁺} limsup_{t → ∞} ensemblePairDeficit hN (z τ) t = 0`. -/
theorem complete_practicalPairDeficit (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (hκ₁ : 2 * |κ₁| < κ₀) (z0 : Ensemble d N)
    (hinit : ensemblePairDeficit hN (fun _ ↦ z0) 0 < 1 - 2 * |κ₁| / κ₀)
    (φ : ℝ → ℝ → Ensemble d N)
    (hφ : ∀ τ : ℝ, 0 < τ →
      ContinuousOn (φ τ) (Set.Icc (-τ) 0) ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ τ t j‖ = 1) ∧
      φ τ 0 = z0) :
    ∃ z : ℝ → ℝ → Ensemble d N,
      (∀ τ : ℝ, 0 < τ →
        IsGlobalCompleteLHSSol κ₀ κ₁ (φ τ) τ (z τ) ∧
        ∀ w : ℝ → Ensemble d N, IsGlobalCompleteLHSSol κ₀ κ₁ (φ τ) τ w →
          Set.EqOn w (z τ) (Set.Ici (-τ))) ∧
      Tendsto (fun τ ↦ limsup (fun t ↦ ensemblePairDeficit hN (z τ) t) atTop)
        (𝓝[>] 0) (𝓝 0) := by
  classical
  let z : ℝ → ℝ → Ensemble d N := fun τ ↦
    if hτ : 0 < τ then
      (existsUnique_isGlobalCompleteLHSSol κ₀ κ₁ (φ τ) hτ (hφ τ hτ).1).choose
    else fun _ ↦ z0
  have hz : ∀ τ : ℝ, 0 < τ →
      IsGlobalCompleteLHSSol κ₀ κ₁ (φ τ) τ (z τ) ∧
      ∀ w : ℝ → Ensemble d N, IsGlobalCompleteLHSSol κ₀ κ₁ (φ τ) τ w →
        Set.EqOn w (z τ) (Set.Ici (-τ)) := fun τ hτ ↦ by
    dsimp [z]; rw [dite_eq_left hτ]
    exact (existsUnique_isGlobalCompleteLHSSol κ₀ κ₁ (φ τ) hτ (hφ τ hτ).1).choose_spec
  exact ⟨z, hz, complete_practicalPairDeficit_of_sol κ₀ κ₁ hN hκ₁ z0 hinit φ z
    fun τ hτ ↦ ⟨(hφ τ hτ).2.1, (hφ τ hτ).2.2, (hz τ hτ).1⟩⟩

/-- Solution-conditioned practical aggregation for the complete-graph zero-free-flow delayed LHS
system: `lim_{τ → 0⁺} limsup_{t → ∞} ensembleDiam hN (z τ t) = 0`. -/
theorem complete_practicalAggregation_of_sol (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (hκ₁ : 2 * |κ₁| < κ₀) (z0 : Ensemble d N)
    (hinit : ensemblePairDeficit hN (fun _ ↦ z0) 0 < 1 - 2 * |κ₁| / κ₀)
    (φ z : ℝ → ℝ → Ensemble d N)
    (hz : ∀ τ : ℝ, 0 < τ →
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ τ t j‖ = 1) ∧
      φ τ 0 = z0 ∧
      IsGlobalCompleteLHSSol κ₀ κ₁ (φ τ) τ (z τ)) :
    IsPracticalAggregation hN z := by
  have hκ₀ : 0 < κ₀ := by linarith [abs_nonneg κ₁]
  rw [isPracticalAggregation_iff]
  have hL_tend := complete_practicalPairDeficit_of_sol κ₀ κ₁ hN hκ₁ z0 hinit φ z hz
  have hsqrt_tend : Tendsto
      (fun τ ↦ Real.sqrt (2 * limsup (fun t ↦ ensemblePairDeficit hN (z τ) t) atTop))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ Real.sqrt (2 * r)) :=
      (continuous_const.mul continuous_id).sqrt
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using (hcont.tendsto 0).comp hL_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    obtain ⟨hφ_norm, -, hz_sol⟩ := hz τ hτ
    exact (limsup_diam_bounds hN fun t ht j ↦
      norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0)
        complete_mem_skewAdjoint_zero (φ τ) τ hτ.le hφ_norm
        ((isGlobalCompleteLHSSol_iff κ₀ κ₁ (φ τ) τ (z τ)).mp hz_sol) j t ht).1
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    obtain ⟨hφ_norm, -, hz_sol⟩ := hz τ hτ
    exact (limsup_diam_bounds hN fun t ht j ↦
      norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0)
        complete_mem_skewAdjoint_zero (φ τ) τ hτ.le hφ_norm
        ((isGlobalCompleteLHSSol_iff κ₀ κ₁ (φ τ) τ (z τ)).mp hz_sol) j t ht).2

/-- Practical aggregation for the complete-graph zero-free-flow delayed LHS system
(`Theorem T4.1`), unconditional in continuous unit-sphere initial data `φ`:
`lim_{τ → 0⁺} limsup_{t → ∞} ensembleDiam hN (z τ t) = 0`. -/
theorem complete_practicalAggregation (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (hκ₁ : 2 * |κ₁| < κ₀) (z0 : Ensemble d N)
    (hinit : ensemblePairDeficit hN (fun _ ↦ z0) 0 < 1 - 2 * |κ₁| / κ₀)
    (φ : ℝ → ℝ → Ensemble d N)
    (hφ : ∀ τ : ℝ, 0 < τ →
      ContinuousOn (φ τ) (Set.Icc (-τ) 0) ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ τ t j‖ = 1) ∧
      φ τ 0 = z0) :
    ∃ z : ℝ → ℝ → Ensemble d N,
      (∀ τ : ℝ, 0 < τ →
        IsGlobalCompleteLHSSol κ₀ κ₁ (φ τ) τ (z τ) ∧
        ∀ w : ℝ → Ensemble d N, IsGlobalCompleteLHSSol κ₀ κ₁ (φ τ) τ w →
          Set.EqOn w (z τ) (Set.Ici (-τ))) ∧
      IsPracticalAggregation hN z := by
  classical
  let z : ℝ → ℝ → Ensemble d N := fun τ ↦
    if hτ : 0 < τ then
      (existsUnique_isGlobalCompleteLHSSol κ₀ κ₁ (φ τ) hτ (hφ τ hτ).1).choose
    else fun _ ↦ z0
  have hz : ∀ τ : ℝ, 0 < τ →
      IsGlobalCompleteLHSSol κ₀ κ₁ (φ τ) τ (z τ) ∧
      ∀ w : ℝ → Ensemble d N, IsGlobalCompleteLHSSol κ₀ κ₁ (φ τ) τ w →
        Set.EqOn w (z τ) (Set.Ici (-τ)) := fun τ hτ ↦ by
    dsimp [z]; rw [dite_eq_left hτ]
    exact (existsUnique_isGlobalCompleteLHSSol κ₀ κ₁ (φ τ) hτ (hφ τ hτ).1).choose_spec
  exact ⟨z, hz, complete_practicalAggregation_of_sol κ₀ κ₁ hN hκ₁ z0 hinit φ z
    fun τ hτ ↦ ⟨(hφ τ hτ).2.1, (hφ τ hτ).2.2, (hz τ hτ).1⟩⟩

end Papers.arxiv_2101_03451

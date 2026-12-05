module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "New identities for the
   Shannon function and applications", arXiv:2102.12692 (v1), https://arxiv.org/abs/2102.12692.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Papers.arxiv_2102_12692.ParityExchangeDistillation
public import Papers.arxiv_2102_12692.PublicDiscussionCapacity

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.Hamming

/-!
# Numerical Example ($n = 100, p = 0.7$) and Linear-Code Reconciliation

Numerical evaluation of the block-size 2 parity-exchange distillation example for $n = 100$ and
$p = 0.7$, specialization of the public-discussion secret-key capacity bound to $k \le 11$, and
linear-code dual-minimum-distance hash and syndrome reconciliation (`BruenNewIdentities.tex`,
`arXiv:2102.12692v1`, Section 6).

## Main declarations

- `Papers.«arxiv-2102.12692».cryptography_example_n100_p07`.
- `Papers.«arxiv-2102.12692».secretKey_length_le_eleven_of_n100_p07`.
- `Papers.«arxiv-2102.12692».linearCode_hash_sub_mem_euclideanDual`,
  `Papers.«arxiv-2102.12692».linearCode_reconcile_eq_of_hammingDist_lt_dualMinDist`,
  `Papers.«arxiv-2102.12692».linearCode_syndrome_unique_correction_of_dualMinDist`.

## Source correspondence

From `BruenNewIdentities.tex` (`arXiv:2102.12692v1`, Section 6,
`\label{section:ShannonLimitAppnsCrypt}`):
- Lines 761–816: `cryptography_example_n100_p07`.
- Lines 767–772: `secretKey_length_le_eleven_of_n100_p07`.
- Lines 855–871: `linearCode_hash_sub_mem_euclideanDual`,
  `linearCode_reconcile_eq_of_hammingDist_lt_dualMinDist`,
  `linearCode_syndrome_unique_correction_of_dualMinDist`.

## Formalization notes

None in Section 6.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_12692

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory

private lemma log_two_pos_nlc : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma log_two_ne_zero_nlc : Real.log (2 : ℝ) ≠ 0 := log_two_pos_nlc.ne'

section NumericalExample

private lemma log_seven_bounds : 1.94591014 < Real.log 7 ∧ Real.log 7 < 1.94591016 := by
  have hx : |(1 / 49 : ℝ)| < 1 := by norm_num
  have happrox := Real.abs_log_sub_add_sum_range_le hx 5
  have h1sub : Real.log (1 - (1 / 49 : ℝ)) = Real.log 48 - Real.log 49 := by
    rw [show (1 - (1 / 49 : ℝ)) = 48 / 49 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  have h48 : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
    have h : Real.log ((2 : ℝ) ^ 4 * 3) = 4 * Real.log 2 + Real.log 3 := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    simpa [show ((2 : ℝ) ^ 4 * 3) = 48 by norm_num] using h
  have h49 : Real.log 49 = 2 * Real.log 7 := by
    have h : Real.log ((7 : ℝ) ^ 2) = 2 * Real.log 7 := by
      rw [Real.log_pow]; norm_num
    simpa [show ((7 : ℝ) ^ 2) = 49 by norm_num] using h
  rw [h1sub, h48, h49, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 49)] at happrox
  norm_num [Finset.sum_range_succ] at happrox
  obtain ⟨hlo, hhi⟩ := abs_le.mp happrox
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h3a := Real.log_three_gt_d9
  have h3b := Real.log_three_lt_d9
  exact ⟨by linarith, by linarith⟩

private lemma log_twentynine_bounds : 3.3672957 < Real.log 29 ∧ Real.log 29 < 3.3672959 := by
  have hx : |(1 / 29 : ℝ)| < 1 := by norm_num
  have happrox := Real.abs_log_sub_add_sum_range_le hx 5
  have h1sub : Real.log (1 - (1 / 29 : ℝ)) = Real.log 28 - Real.log 29 := by
    rw [show (1 - (1 / 29 : ℝ)) = 28 / 29 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  have h28 : Real.log 28 = 2 * Real.log 2 + Real.log 7 := by
    have h : Real.log ((2 : ℝ) ^ 2 * 7) = 2 * Real.log 2 + Real.log 7 := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    simpa [show ((2 : ℝ) ^ 2 * 7) = 28 by norm_num] using h
  rw [h1sub, h28, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 29)] at happrox
  norm_num [Finset.sum_range_succ] at happrox
  obtain ⟨hlo, hhi⟩ := abs_le.mp happrox
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h7a := log_seven_bounds.1
  have h7b := log_seven_bounds.2
  exact ⟨by linarith, by linarith⟩

private lemma cap_n100_p07_tight :
    (118709 / 10000 : ℝ) < 100 * (1 - Real.qaryEntropyBase 2 (7 / 10)) ∧
      100 * (1 - Real.qaryEntropyBase 2 (7 / 10)) < 118710 / 10000 := by
  have hform : 100 * (1 - Real.qaryEntropyBase 2 (7 / 10)) =
      (70 * Real.log 7 + 30 * Real.log 3 - 100 * Real.log 5) / Real.log 2 := by
    rw [Real.qaryEntropyBase_eq_logb]
    simp only [Nat.cast_ofNat, Real.logb, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one,
      show 1 - (7 / 10 : ℝ) = 3 / 10 by norm_num]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_ten_eq]
    field_simp [log_two_ne_zero_nlc]
    ring
  rw [hform, lt_div_iff₀ log_two_pos_nlc, div_lt_iff₀ log_two_pos_nlc]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h3a := Real.log_three_gt_d9
  have h3b := Real.log_three_lt_d9
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  have h7a := log_seven_bounds.1
  have h7b := log_seven_bounds.2
  exact ⟨by linarith, by linarith⟩

private lemma cap_n29_p49_58_tight :
    (109435 / 10000 : ℝ) < 29 * (1 - Real.qaryEntropyBase 2 (49 / 58)) ∧
      29 * (1 - Real.qaryEntropyBase 2 (49 / 58)) < 109437 / 10000 := by
  have hform : 29 * (1 - Real.qaryEntropyBase 2 (49 / 58)) =
      (49 * Real.log 7 + 9 * Real.log 3 - 29 * Real.log 29) / Real.log 2 := by
    rw [Real.qaryEntropyBase_eq_logb]
    simp only [Nat.cast_ofNat, Real.logb, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one,
      show 1 - (49 / 58 : ℝ) = 9 / 58 by norm_num]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    have h49 : Real.log 49 = 2 * Real.log 7 := by
      simpa [show ((7 : ℝ) ^ 2) = 49 by norm_num] using Real.log_pow (7 : ℝ) 2
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      simpa [show ((3 : ℝ) ^ 2) = 9 by norm_num] using Real.log_pow (3 : ℝ) 2
    have h58 : Real.log 58 = Real.log 2 + Real.log 29 := by
      simpa [show (2 : ℝ) * 29 = 58 by norm_num] using
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (29 : ℝ) ≠ 0)
    rw [h49, h9, h58]
    field_simp [log_two_ne_zero_nlc]
    ring
  rw [hform, lt_div_iff₀ log_two_pos_nlc, div_lt_iff₀ log_two_pos_nlc]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h3a := Real.log_three_gt_d9
  have h3b := Real.log_three_lt_d9
  have h7a := log_seven_bounds.1
  have h7b := log_seven_bounds.2
  have h29a := log_twentynine_bounds.1
  have h29b := log_twentynine_bounds.2
  exact ⟨by linarith, by linarith⟩

/-- Numerical evaluation of the block-size 2 parity-exchange distillation step for $n = 100$ and
$p = 0.7$ (`BruenNewIdentities.tex` lines 761–816). -/
theorem cryptography_example_n100_p07 :
    let p : ℝ := 7 / 10
    let q : ℝ := 1 - p
    p ^ 2 + q ^ 2 = 58 / 100 ∧
    (50 : ℝ) * (p ^ 2 + q ^ 2) = 29 ∧
    p ^ 2 / (p ^ 2 + q ^ 2) = 49 / 58 ∧
    ((8448 / 10000 : ℝ) < 49 / 58 ∧ (49 / 58 : ℝ) < 845 / 1000) ∧
    ((1187 / 100 : ℝ) < 100 * (1 - Real.qaryEntropyBase 2 (7 / 10)) ∧
      100 * (1 - Real.qaryEntropyBase 2 (7 / 10)) < 1188 / 100) ∧
    ((1094 / 100 : ℝ) < 29 * (1 - Real.qaryEntropyBase 2 (49 / 58)) ∧
      29 * (1 - Real.qaryEntropyBase 2 (49 / 58)) < 1096 / 100) ∧
    parityExchangeWastage 100 (7 / 10) = 50 * (1 - Real.qaryEntropyBase 2 (58 / 100)) ∧
    ((92 / 100 : ℝ) < parityExchangeWastage 100 (7 / 10) ∧
      parityExchangeWastage 100 (7 / 10) < 93 / 100) := by
  intro p q
  have hid := parityExchange_wastage_identity 100 (7 / 10)
  have hw_eq : parityExchangeWastage 100 (7 / 10) =
      50 * (1 - Real.qaryEntropyBase 2 (58 / 100)) := by
    rw [parityExchangeWastage_def]; norm_num
  have hw_diff : parityExchangeWastage 100 (7 / 10) =
      100 * (1 - Real.qaryEntropyBase 2 (7 / 10)) -
        29 * (1 - Real.qaryEntropyBase 2 (49 / 58)) := by
    norm_num at hid
    linarith
  have hc1 := cap_n100_p07_tight.1
  have hc2 := cap_n100_p07_tight.2
  have hr1 := cap_n29_p49_58_tight.1
  have hr2 := cap_n29_p49_58_tight.2
  refine ⟨by norm_num [p, q], by norm_num [p, q], by norm_num [p, q], ⟨by norm_num, by norm_num⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hw_eq,
    ⟨by linarith, by linarith⟩⟩

private lemma qaryEntropyBase_two_le_one_fortieth {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 1000) :
    Real.qaryEntropyBase 2 ε ≤ 1 / 40 := by
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · simp
  · have h1m_nn : 0 ≤ 1 - ε := by linarith
    have hneg2 : Real.negMulLog (1 - ε) ≤ ε := by
      have h := Real.negMulLog_le_one_sub_self h1m_nn
      linarith
    have hc_pos : (0 : ℝ) < 1 / 100 := by norm_num
    have hlog_div : Real.log ((1 / 100 : ℝ) / ε) ≤ (1 / 100 : ℝ) / ε - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hc_pos hε_pos)
    have hneg1 : Real.negMulLog ε ≤ 1 / 100 + ε * Real.log 100 := by
      have hdiv_eq : Real.log ((1 / 100 : ℝ) / ε) = -Real.log 100 - Real.log ε := by
        rw [Real.log_div hc_pos.ne' hε_pos.ne', one_div, Real.log_inv]
      have hbound : -Real.log ε ≤ (1 / 100 : ℝ) / ε + Real.log 100 := by linarith
      calc Real.negMulLog ε = ε * (-Real.log ε) := by rw [Real.negMulLog_def]; ring
        _ ≤ ε * ((1 / 100 : ℝ) / ε + Real.log 100) :=
            mul_le_mul_of_nonneg_left hbound hε_pos.le
        _ = 1 / 100 + ε * Real.log 100 := by field_simp [hε_pos.ne']
    have hlog100 : Real.log (100 : ℝ) ≤ 5 := by
      have h2b := Real.log_two_lt_d9
      have h5b := Real.log_five_lt_d9
      have h100 : Real.log (100 : ℝ) = 2 * Real.log 2 + 2 * Real.log 5 := by
        have h : (100 : ℝ) = (2 : ℝ) ^ 2 * (5 : ℝ) ^ 2 := by norm_num
        rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
        norm_num
      linarith
    have hbin : Real.binEntropy ε ≤ 16 / 1000 := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      nlinarith
    rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
      div_le_iff₀ log_two_pos_nlc]
    have h2a := Real.log_two_gt_d9
    linarith

/-- Specialization of `secretKey_length_le_bsc_capacity` to $n = 100$ and $p = 0.7$
(`BruenNewIdentities.tex` lines 767–772): any uniform secret-key protocol with agreement error
`ε ≤ 1 / 1000` has key length `k ≤ 11`. -/
theorem secretKey_length_le_eleven_of_n100_p07 {k : ℕ}
    {τ : Type*} [Finite τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
    (d : PublicDiscussion (Fin 100 → Bool) (Fin 100 → Bool) τ)
    (K_A K_B : (Fin 100 → Bool) → τ → (Fin k → Bool))
    (herr : (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).toMeasure.real
      {ω | K_A ω.1 (d.eval ω.1 ω.2) ≠ K_B ω.2 (d.eval ω.1 ω.2)} ≤ 1 / 1000)
    (hunif : (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).map
        (fun ω ↦ K_A ω.1 (d.eval ω.1 ω.2)) =
      PMF.uniformFintype (Fin k → Bool))
    (hsec : (fun ω ↦ K_A ω.1 (d.eval ω.1 ω.2))
        ⟂ᵢ[(bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).toMeasure]
      (fun ω ↦ d.eval ω.1 ω.2)) :
    k ≤ 11 := by
  have hk_real := secretKey_length_le_bsc_capacity (by norm_num) (by norm_num) d K_A K_B hunif hsec
  dsimp only at hk_real
  have hε0 : 0 ≤ (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).toMeasure.real
      {ω | K_A ω.1 (d.eval ω.1 ω.2) ≠ K_B ω.2 (d.eval ω.1 ω.2)} := measureReal_nonneg
  have hent := qaryEntropyBase_two_le_one_fortieth hε0 herr
  have hnum := cryptography_example_n100_p07.2.2.2.2.1.2
  by_contra hnot
  have hk12 : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_of_not_le hnot
  have hmul : (12 : ℝ) * (1 - 1 / 1000) ≤
      (k : ℝ) * (1 - (bscJointPMF 100 (7 / 10) (by norm_num) (by norm_num)).toMeasure.real
        {ω | K_A ω.1 (d.eval ω.1 ω.2) ≠ K_B ω.2 (d.eval ω.1 ω.2)}) :=
    mul_le_mul hk12 (by linarith) (by norm_num) (by linarith)
  linarith

end NumericalExample

section LinearCodeHashReconciliation

private lemma hammingNorm_sub_eq_hammingDist_nlc {m : ℕ} (x y : Fin m → ZMod 2) :
    hammingNorm (x - y) = hammingDist x y :=
  (TauCeti.hammingDist_eq_hammingNorm_sub x y).symm

/-- Linear-code hash collision characterization (`BruenNewIdentities.tex` lines 855–868):
if `G` is a generator matrix for a binary linear code `C`, then `G *ᵥ k_A = G *ᵥ k_B` iff
`k_A - k_B` lies in the Euclidean dual code `Submodule.euclideanDual C`. -/
theorem linearCode_hash_sub_mem_euclideanDual {m r : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin m)) (G : Matrix (Fin r) (Fin m) (ZMod 2))
    (hG : C.IsGeneratorMatrix G) (k_A k_B : Fin m → ZMod 2) :
    G *ᵥ k_A = G *ᵥ k_B ↔ k_A - k_B ∈ Submodule.euclideanDual C := by
  have hH : TauCeti.LinearCode.IsParityCheckMatrix (Submodule.euclideanDual C) G := by
    rw [Submodule.euclideanDual_eq_orthogonalBilin]
    exact hG.isParityCheckMatrix_orthogonal
  exact (hH.sub_mem_iff_mulVec_eq k_A k_B).symm

/-- Error-detection reconciliation (`BruenNewIdentities.tex` lines 860–868): if
`G *ᵥ k_A = G *ᵥ k_B` and the Hamming distance between `k_A` and `k_B` is strictly less than the
minimum distance of `Submodule.euclideanDual C`, then `k_A = k_B`. -/
theorem linearCode_reconcile_eq_of_hammingDist_lt_dualMinDist {m r : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin m)) (G : Matrix (Fin r) (Fin m) (ZMod 2))
    (hG : C.IsGeneratorMatrix G) {k_A k_B : Fin m → ZMod 2}
    (hhash : G *ᵥ k_A = G *ᵥ k_B)
    (hdist : hammingDist k_A k_B <
      (Submodule.euclideanDual C : Set (Fin m → ZMod 2)).hammingMinDist) :
    k_A = k_B := by
  by_contra hne
  have hmem : k_A - k_B ∈ Submodule.euclideanDual C :=
    (linearCode_hash_sub_mem_euclideanDual C G hG k_A k_B).mp hhash
  have hsub_ne : k_A - k_B ≠ 0 := sub_ne_zero.mpr hne
  have hle := Set.hammingMinDist_le_hammingNorm
    (Submodule.euclideanDual C).zero_mem hmem hsub_ne
  rw [hammingNorm_sub_eq_hammingDist_nlc] at hle
  omega

/-- Unique bounded-weight syndrome error correction (`BruenNewIdentities.tex` lines 860–868):
if `2 * t + 1 ≤ (Submodule.euclideanDual C : Set (Fin m → ZMod 2)).hammingMinDist` and
`hammingDist k_A k_B ≤ t`, then there exists a unique `e` with `hammingNorm e ≤ t` and
`G *ᵥ e = G *ᵥ k_A - G *ᵥ k_B`, and this unique `e` equals `k_A - k_B` (so `k_A = k_B + e`). -/
theorem linearCode_syndrome_unique_correction_of_dualMinDist {m r t : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin m)) (G : Matrix (Fin r) (Fin m) (ZMod 2))
    (hG : C.IsGeneratorMatrix G)
    (hd : 2 * t + 1 ≤ (Submodule.euclideanDual C : Set (Fin m → ZMod 2)).hammingMinDist)
    {k_A k_B : Fin m → ZMod 2} (hdist : hammingDist k_A k_B ≤ t) :
    (∃! e : Fin m → ZMod 2, hammingNorm e ≤ t ∧ G *ᵥ e = G *ᵥ k_A - G *ᵥ k_B) ∧
      (∀ e : Fin m → ZMod 2, hammingNorm e ≤ t ∧ G *ᵥ e = G *ᵥ k_A - G *ᵥ k_B →
        e = k_A - k_B ∧ k_A = k_B + e) := by
  have he0_norm : hammingNorm (k_A - k_B) ≤ t := by
    rwa [hammingNorm_sub_eq_hammingDist_nlc]
  have he0_syn : G *ᵥ (k_A - k_B) = G *ᵥ k_A - G *ᵥ k_B := Matrix.mulVec_sub G k_A k_B
  have huniq : ∀ e : Fin m → ZMod 2, hammingNorm e ≤ t ∧ G *ᵥ e = G *ᵥ k_A - G *ᵥ k_B →
      e = k_A - k_B := fun e ⟨he_norm, he_syn⟩ ↦ by
    have hcoset : e - (k_A - k_B) ∈ Submodule.euclideanDual C :=
      (linearCode_hash_sub_mem_euclideanDual C G hG e (k_A - k_B)).mp (he_syn.trans he0_syn.symm)
    rcases le_total (hammingNorm e) (hammingNorm (k_A - k_B)) with hle | hle
    · exact TauCeti.LinearCode.eq_of_sub_mem_of_hammingNorm_le
        (C := Submodule.euclideanDual C) hd he0_norm hcoset hle
    · have hcoset' : (k_A - k_B) - e ∈ Submodule.euclideanDual C := by
        simpa [neg_sub] using (Submodule.euclideanDual C).neg_mem hcoset
      exact (TauCeti.LinearCode.eq_of_sub_mem_of_hammingNorm_le
        (C := Submodule.euclideanDual C) hd he_norm hcoset' hle).symm
  exact ⟨⟨k_A - k_B, ⟨he0_norm, he0_syn⟩, huniq⟩,
    fun e he ↦ ⟨huniq e he, by rw [huniq e he, add_sub_cancel]⟩⟩

end LinearCodeHashReconciliation

end Papers.arxiv_2102_12692

end

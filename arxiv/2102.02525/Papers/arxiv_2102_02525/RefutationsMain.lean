module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02525.RefutationsConfig

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete and Asymptotic Refutations of Theorem 2, Remark 1, and Remark 3 for $Q_{\mathrm{Pro}}$

This module establishes concrete (`n = 1000`, `d = 16`, `r = 16`) and unbounded $\Theta(n)$
asymptotic formal disproofs of Theorem 2 (`\label{final}`, `\eqref{OurBound}`), Eq.
`\eqref{bounds}`, Remark 1, and Remark 3 for the proposed
shared-randomness chain estimator $Q_{\mathrm{Pro}}$ under Algorithm 2 (`algoTwoChains`), as
well as the universal standing-hypothesis non-vacuity witness `refutation_standing_nonvacuity`,
from Liang and Wu (`arXiv:2102.02525v1`, Sections IV and V), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators ENNReal

/-! ### Concrete and Asymptotic Refutations of Theorem 2, Remark 1, and Remark 3 -/

private theorem wynerZivBits_1000 : wynerZivBits 1000 = 4 := by
  rw [wynerZivBits_def, Nat.ceil_eq_iff (by norm_num)]
  refine ⟨?_, ?_⟩
  · have hpow : ((2 : ℝ) ^ (9 : ℕ)) ≤ (1000 : ℕ) := by norm_num
    have hlog : 9 * Real.log 2 ≤ Real.log ((1000 : ℕ) : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
    have hlog2 := Real.log_two_gt_d9
    have hsqrt : (8 : ℝ) < Real.sqrt (12 * Real.log ((1000 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have h8eq : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow]; simp
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 8)
      (by linarith : (8 : ℝ) < 2 + Real.sqrt (12 * Real.log ((1000 : ℕ) : ℝ)))
    rw [h8eq] at hlt
    have hcast : ((4 - 1 : ℕ) : ℝ) = 3 := by norm_num
    linarith
  · have hpow : ((1000 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have hlog : Real.log ((1000 : ℕ) : ℝ) ≤ 10 * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
    have hlog2 := Real.log_two_lt_d9
    have hsqrt : Real.sqrt (12 * Real.log ((1000 : ℕ) : ℝ)) ≤ 14 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]; exact Real.sqrt_le_sqrt (by linarith)
    have h16eq : Real.logb 2 16 = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow]; simp
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by linarith : 2 + Real.sqrt (12 * Real.log ((1000 : ℕ) : ℝ)) ≤ 16)
    rwa [h16eq] at hle

/-- On `improvedRegion L Δs Δc`, the Theorem 2 upper bound (with `B = wynerZivBits n / 8`) is
strictly smaller than the Theorem 1 baseline upper bound. -/
theorem theorem2_bound_lt_baseline {n d r : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hr : 1 ≤ r)
    {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ} {L : ∀ i : Fin n, ClientChain n i}
    (himp : improvedRegion L Δs Δc) :
    (79 * (wynerZivBits n : ℝ) + 26) *
        ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) +
      ((wynerZivBits n : ℝ) / 8) *
        ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) /
          ((n : ℝ) ^ 2 * (r : ℝ)) <
      (79 * (wynerZivBits n : ℝ) + 26) *
        ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) := by
  rw [improvedRegion_def] at himp
  have hb_pos : (0 : ℝ) < wynerZivBits n := Nat.cast_pos.mpr (one_le_wynerZivBits n)
  have hscale_pos : (0 : ℝ) < (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ)) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    positivity
  have hsum_neg : ∑ i : Fin n,
      (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) / ((n : ℝ) ^ 2 * (r : ℝ)) < 0 := by
    have heq : (∑ i : Fin n,
        (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) / ((n : ℝ) ^ 2 * (r : ℝ))) =
        ((d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) *
          ((∑ i : Fin n, chainDistSq n Δs Δc (L i)) - ∑ i : Fin n, (Δs i) ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]; exact mul_neg_of_pos_of_neg hscale_pos (sub_neg.mpr himp)
  nlinarith

private theorem concrete_baseline_lt_mse_bounds :
    let n : ℕ := 1000
    let d : ℕ := 2 ^ 4
    let r : ℕ := 16
    let Δ : ℝ := 4 * (n : ℝ) + 60
    let Δs := refutationSideBounds n 1 Δ
    let baseline := (79 * (wynerZivBits n : ℝ) + 26) *
      ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ))
    baseline < (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * (1 - (4 : ℝ) / (16 : ℝ)) * Δ ^ 2 ∧
    baseline < (((n : ℝ) - 1) / (n : ℝ)) ^ 2 *
      ((1 - (4 : ℝ) / (16 : ℝ)) / ((4 : ℝ) / (16 : ℝ))) * Δ ^ 2 := by
  intro n d r Δ Δs baseline
  have hb4 : (wynerZivBits n : ℝ) = 4 := by exact_mod_cast wynerZivBits_1000
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ, n]; norm_num
  have hbase_le : baseline ≤ (342 / 1000 : ℝ) * Δ ^ 2 := by
    dsimp [baseline, d, r]; rw [hb4]
    have hterm : ∀ i : Fin n, (16 : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * 16) ≤
        Δ ^ 2 / (n : ℝ) ^ 2 := fun i ↦ by
      have hle1 : (Δs i) ^ 2 ≤ Δ ^ 2 := by
        dsimp only [Δs]; rw [refutationSideBounds_def]; dsimp only [Δ, n]; split_ifs <;> norm_num
      have hdiv : (16 : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * 16) = (Δs i) ^ 2 / (n : ℝ) ^ 2 := by
        dsimp [n]; ring
      rw [hdiv]; exact div_le_div_of_nonneg_right hle1 (sq_nonneg _)
    have hsum : ∑ i : Fin n, (16 : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * 16) ≤
        (1 / 1000 : ℝ) * Δ ^ 2 := by
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [n]; norm_num
    nlinarith
  have hsq : (0 : ℝ) < Δ ^ 2 := sq_pos_of_pos hΔ_pos
  refine ⟨?_, ?_⟩
  · dsimp [n]; nlinarith
  · dsimp [n]; nlinarith

/-- Universal standing-hypothesis non-vacuity witness for the refutation family: for all
`n ≥ 2`, `m ≥ 1` (`d = 2 ^ m`), and `r` with `2 * wynerZivBits n ≤ r ≤ d`, the concrete
configuration `(refutationX n d, refutationY _ (4 * n + 60))` and strictly positive monotone
bounds `(refutationSideBounds n 1 (4 * n + 60), refutationPairBounds n 1)` jointly satisfy
`ValidDistances`, positivity, monotonicity, `pairRegionTwo`, `sharpPairRegionTwo`, and
`improvedRegion (algoTwoChains n Δs Δc)`. -/
theorem refutation_standing_nonvacuity {n m r : ℕ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hbr : 2 * wynerZivBits n ≤ r) (hrd : r ≤ 2 ^ m) :
    let d : ℕ := 2 ^ m
    let hd0 : 0 < d := Nat.one_le_pow m 2 (by norm_num)
    let Δ : ℝ := 4 * (n : ℝ) + 60
    let x := refutationX n d
    let y := refutationY hd0 Δ
    let Δs := refutationSideBounds n 1 Δ
    let Δc := refutationPairBounds n 1
    let L := algoTwoChains n Δs Δc
    ValidDistances x y Δs Δc ∧
    (∀ i, 0 < Δs i) ∧
    (∀ i j, 0 < Δc i j) ∧
    Monotone Δs ∧
    2 * wynerZivBits n ≤ r ∧
    r ≤ d ∧
    1 ≤ m ∧
    (∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      pairRegionTwo n (Δs ⟨0, by omega⟩) (Δc ⟨0, by omega⟩ i) (Δs i)) ∧
    (∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      sharpPairRegionTwo n (Δs ⟨0, by omega⟩) (Δc ⟨0, by omega⟩ i) (Δs i)) ∧
    improvedRegion L Δs Δc := by
  intro d hd0 Δ x y Δs Δc L
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; positivity
  have h1Δ : (1 : ℝ) ≤ Δ := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [Δ]; linarith
  rcases refutation_improvedRegion hn with ⟨hpair, himp⟩
  exact ⟨refutation_validDistances hd0 zero_le_one hΔ_pos.le,
    fun i ↦ refutationSideBounds_pos n zero_lt_one hΔ_pos i,
    fun _ _ ↦ by dsimp only [Δc]; rw [refutationPairBounds_def]; exact zero_lt_one,
    refutationSideBounds_monotone n h1Δ,
    hbr, hrd, hm, hpair,
    fun i hi ↦ pairRegionTwo_implies_sharp (hpair i hi),
    himp⟩

/-- **Concrete refutation of Theorem 2 (`\label{final}`, `\eqref{OurBound}`), Eq. `\eqref{bounds}`,
Remark 1, and Remark 3 for rescaled ($c = \mu^{-1}$)
$Q_{\mathrm{Pro}}$ under Algorithm 2**. -/
theorem theorem2_and_remark3_refutation_QPro_rescaled :
    let n : ℕ := 1000
    let m : ℕ := 4
    let d : ℕ := 2 ^ m
    let r : ℕ := 16
    let s : ℕ := r / wynerZivBits n
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let W := sylvesterHadamard m
    let Δ : ℝ := 4 * (n : ℝ) + 60
    let x := refutationX n d
    let y := refutationY (by norm_num : 1 ≤ 2 ^ 4) Δ
    let Δs := refutationSideBounds n 1 Δ
    let Δc := refutationPairBounds n 1
    let L := algoTwoChains n Δs Δc
    let protoPro := chainSMPProtocolProShared n d d r s (le_refl d)
      (Nat.div_mul_le_self r (wynerZivBits n)) μ⁻¹ Δs Δc W L
    let ourBound := (79 * (wynerZivBits n : ℝ) + 26) *
        ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) +
      ((wynerZivBits n : ℝ) / 8) *
        ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) /
          ((n : ℝ) ^ 2 * (r : ℝ))
    let baseline := (79 * (wynerZivBits n : ℝ) + 26) *
      ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ))
    ValidDistances x y Δs Δc ∧
    (∀ i, 0 < Δs i) ∧
    (∀ i j, 0 < Δc i j) ∧
    Monotone Δs ∧
    2 * wynerZivBits n ≤ r ∧ r ≤ d ∧
    (∀ i : Fin n, i ≠ 0 → pairRegionTwo n (Δs 0) (Δc 0 i) (Δs i)) ∧
    improvedRegion L Δs Δc ∧
    ourBound < baseline ∧
    ENNReal.ofReal baseline < protocolMSE (clientRandMeasure d s) protoPro x y ∧
    protocolMSE (wynerZivRandMeasure n (nextPowTwo d) (r / wynerZivBits n))
      (wynerZivProtocol n d r Δs) x y < protocolMSE (clientRandMeasure d s) protoPro x y := by
  intro n m d r s μ W Δ x y Δs Δc L protoPro ourBound baseline
  have hb4 : wynerZivBits n = 4 := wynerZivBits_1000
  have hs4 : s = 4 := by dsimp [s, r]; rw [hb4]
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ, n]; norm_num
  have hvalid : ValidDistances x y Δs Δc :=
    refutation_validDistances (by norm_num : 1 ≤ 2 ^ 4) zero_le_one hΔ_pos.le
  rcases refutation_improvedRegion (by dsimp [n]; omega : 2 ≤ n) with ⟨hpair, himp⟩
  have hmse_pro : protocolMSE (clientRandMeasure d s) protoPro x y =
      ENNReal.ofReal ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ((1 - μ) / μ) * Δ ^ 2) :=
    chainSMPProtocolProShared_algoTwo_mse_rescaled (n := n) (d := d) (s := s) (r := r)
      (by dsimp [n]; omega) (by rw [hs4]; omega) (by rw [hs4]; dsimp [d, m]; norm_num)
      (Nat.div_mul_le_self r (wynerZivBits n)) (isHadamard_sylvesterHadamard m) hΔ_pos
  have hμ_eq : μ = (4 : ℝ) / (16 : ℝ) := by dsimp [μ, d, m]; rw [hs4]; norm_num
  have hbase_lt : ENNReal.ofReal baseline < protocolMSE (clientRandMeasure d s) protoPro x y := by
    rw [hmse_pro, hμ_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [n, Δ]; norm_num)).mpr
      (concrete_baseline_lt_mse_bounds).2
  have hwz_le : protocolMSE (wynerZivRandMeasure n (nextPowTwo d) (r / wynerZivBits n))
      (wynerZivProtocol n d r Δs) x y ≤ ENNReal.ofReal baseline := by
    have h := wynerZivProtocol_mse_le_baseline (r := r) (by dsimp [n]; omega)
      (by dsimp [d, m]; norm_num) (by rw [hb4]; dsimp [r]; omega)
      (by dsimp [r, d, m]; norm_num) hvalid
    have hsum : (∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) =
        ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    exact h.trans_eq (by dsimp [baseline]; rw [hsum])
  refine ⟨hvalid, fun i ↦ refutationSideBounds_pos n zero_lt_one hΔ_pos i,
    fun _ _ ↦ by dsimp only [Δc]; rw [refutationPairBounds_def]; exact zero_lt_one,
    refutationSideBounds_monotone n (by dsimp [Δ, n]; norm_num),
    by dsimp [r]; rw [hb4]; omega, by dsimp [r, d, m]; norm_num, hpair, himp,
    theorem2_bound_lt_baseline (by dsimp [n]; omega) (by dsimp [d, m]; norm_num)
      (by norm_num) himp,
    hbase_lt, lt_of_le_of_lt hwz_le hbase_lt⟩

/-- **Concrete refutation of Theorem 2, Eq. `\eqref{bounds}`, Remark 1, and Remark 3 for
unscaled ($c = 1$, Eq. (9)) $Q_{\mathrm{Pro}}$ under Algorithm 2**. -/
theorem theorem2_and_remark3_refutation_QPro_unscaled :
    let n : ℕ := 1000
    let m : ℕ := 4
    let d : ℕ := 2 ^ m
    let r : ℕ := 16
    let s : ℕ := r / wynerZivBits n
    let W := sylvesterHadamard m
    let Δ : ℝ := 4 * (n : ℝ) + 60
    let x := refutationX n d
    let y := refutationY (by norm_num : 1 ≤ 2 ^ 4) Δ
    let Δs := refutationSideBounds n 1 Δ
    let Δc := refutationPairBounds n 1
    let L := algoTwoChains n Δs Δc
    let protoPro := chainSMPProtocolProShared n d d r s (le_refl d)
      (Nat.div_mul_le_self r (wynerZivBits n)) 1 Δs Δc W L
    let ourBound := (79 * (wynerZivBits n : ℝ) + 26) *
        ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) +
      ((wynerZivBits n : ℝ) / 8) *
        ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) /
          ((n : ℝ) ^ 2 * (r : ℝ))
    let baseline := (79 * (wynerZivBits n : ℝ) + 26) *
      ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ))
    ValidDistances x y Δs Δc ∧
    (∀ i, 0 < Δs i) ∧
    (∀ i j, 0 < Δc i j) ∧
    Monotone Δs ∧
    2 * wynerZivBits n ≤ r ∧ r ≤ d ∧
    (∀ i : Fin n, i ≠ 0 → pairRegionTwo n (Δs 0) (Δc 0 i) (Δs i)) ∧
    improvedRegion L Δs Δc ∧
    ourBound < baseline ∧
    ENNReal.ofReal baseline < protocolMSE (clientRandMeasure d s) protoPro x y ∧
    protocolMSE (wynerZivRandMeasure n (nextPowTwo d) (r / wynerZivBits n))
      (wynerZivProtocol n d r Δs) x y < protocolMSE (clientRandMeasure d s) protoPro x y := by
  intro n m d r s W Δ x y Δs Δc L protoPro ourBound baseline
  have hb4 : wynerZivBits n = 4 := wynerZivBits_1000
  have hs4 : s = 4 := by dsimp [s, r]; rw [hb4]
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ, n]; norm_num
  have hvalid : ValidDistances x y Δs Δc :=
    refutation_validDistances (by norm_num : 1 ≤ 2 ^ 4) zero_le_one hΔ_pos.le
  rcases refutation_improvedRegion (by dsimp [n]; omega : 2 ≤ n) with ⟨hpair, himp⟩
  have hmse_pro : protocolMSE (clientRandMeasure d s) protoPro x y =
      ENNReal.ofReal ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 * (1 - (s : ℝ) / (d : ℝ)) * Δ ^ 2) :=
    chainSMPProtocolProShared_algoTwo_mse_unscaled (n := n) (d := d) (s := s) (r := r)
      (by dsimp [n]; omega) (by rw [hs4]; omega) (by rw [hs4]; dsimp [d, m]; norm_num)
      (Nat.div_mul_le_self r (wynerZivBits n)) (isHadamard_sylvesterHadamard m) hΔ_pos
  have hμ_eq : (s : ℝ) / (d : ℝ) = (4 : ℝ) / (16 : ℝ) := by dsimp [d, m]; rw [hs4]; norm_num
  have hbase_lt : ENNReal.ofReal baseline < protocolMSE (clientRandMeasure d s) protoPro x y := by
    rw [hmse_pro, hμ_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [n, Δ]; norm_num)).mpr
      (concrete_baseline_lt_mse_bounds).1
  have hwz_le : protocolMSE (wynerZivRandMeasure n (nextPowTwo d) (r / wynerZivBits n))
      (wynerZivProtocol n d r Δs) x y ≤ ENNReal.ofReal baseline := by
    have h := wynerZivProtocol_mse_le_baseline (r := r) (by dsimp [n]; omega)
      (by dsimp [d, m]; norm_num) (by rw [hb4]; dsimp [r]; omega)
      (by dsimp [r, d, m]; norm_num) hvalid
    have hsum : (∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) =
        ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    exact h.trans_eq (by dsimp [baseline]; rw [hsum])
  refine ⟨hvalid, fun i ↦ refutationSideBounds_pos n zero_lt_one hΔ_pos i,
    fun _ _ ↦ by dsimp only [Δc]; rw [refutationPairBounds_def]; exact zero_lt_one,
    refutationSideBounds_monotone n (by dsimp [Δ, n]; norm_num),
    by dsimp [r]; rw [hb4]; omega, by dsimp [r, d, m]; norm_num, hpair, himp,
    theorem2_bound_lt_baseline (by dsimp [n]; omega) (by dsimp [d, m]; norm_num)
      (by norm_num) himp,
    hbase_lt, lt_of_le_of_lt hwz_le hbase_lt⟩

private theorem sq_le_two_pow_of_four_le {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left (by nlinarith) _
        _ = 2 * k ^ 2 := by ring
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- **Unbounded $\Theta(n)$ asymptotic separation refuting Theorem 2 for $Q_{\mathrm{Pro}}$**:
For every real factor $M$, there exist $n \ge 4$, $m \ge 1$ ($d = 2^m$), $r$ with
$2 \lceil \log_2(2 + \sqrt{12 \ln n}) \rceil \le r \le d$, strictly positive monotone
$(\boldsymbol{\Delta_s}, \boldsymbol{\Delta_c})$ with every pair $(0, i)$ ($i \ne 0$) in
$\mathcal{R}_2$, and valid $(\boldsymbol{x}, \boldsymbol{y})$ such that the actual MSE of
rescaled ($c = \mu^{-1}$) $Q_{\mathrm{Pro}}$ under Algorithm 2 exceeds $M$ times the baseline
upper bound (and hence $M$ times Theorem 2's bound `\eqref{OurBound}`). -/
theorem theorem2_QPro_asymptotic_separation (M : ℝ) :
    ∃ (n m r : ℕ),
      4 ≤ n ∧
      2 * wynerZivBits n ≤ r ∧
      r ≤ 2 ^ m ∧
      let d : ℕ := 2 ^ m
      let s : ℕ := r / wynerZivBits n
      let μ : ℝ := (s : ℝ) / (d : ℝ)
      let Δ : ℝ := 4 * (n : ℝ) + 60
      let Δs := refutationSideBounds n 1 Δ
      let Δc := refutationPairBounds n 1
      let x := refutationX n d
      let y := refutationY (Nat.one_le_pow m 2 (by norm_num)) Δ
      ValidDistances x y Δs Δc ∧
      (∀ i, 0 < Δs i) ∧
      (∀ i j, 0 < Δc i j) ∧
      Monotone Δs ∧
      (∀ i : Fin n, i ≠ ⟨0, Fin.pos i⟩ →
        pairRegionTwo n (Δs ⟨0, Fin.pos i⟩) (Δc ⟨0, Fin.pos i⟩ i) (Δs i)) ∧
      ENNReal.ofReal (M * ((79 * (wynerZivBits n : ℝ) + 26) *
          ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)))) <
        protocolMSE (clientRandMeasure d s)
          (chainSMPProtocolProShared n d d r s (le_refl d)
            (Nat.div_mul_le_self r (wynerZivBits n)) μ⁻¹ Δs Δc (sylvesterHadamard m)
            (algoTwoChains n Δs Δc)) x y := by
  obtain ⟨k0, hk0⟩ := exists_nat_ge (max 4 (144 * (105 / 2) * (max M 0 + 1) * (64 / 27) + 1))
  let n : ℕ := 2 ^ k0
  have hk0_ge4 : 4 ≤ k0 := by exact_mod_cast le_trans (le_max_left _ _) hk0
  have hn_ge16 : 16 ≤ n :=
    (by norm_num : 16 = 2 ^ 4).trans_le (Nat.pow_le_pow_right (by norm_num) hk0_ge4)
  let b : ℕ := wynerZivBits n
  have hb3 : 3 ≤ b := three_le_wynerZivBits (by omega)
  let m : ℕ := 2 * b; let r : ℕ := 2 * b
  have hbr : 2 * wynerZivBits n ≤ r := le_rfl
  have hrd : r ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  refine ⟨n, m, r, by omega, hbr, hrd, ?_⟩
  intro d s μ Δ Δs Δc x y
  have hs2 : s = 2 := by
    dsimp [s, r, b]; exact Nat.mul_div_cancel 2 (by omega : 0 < wynerZivBits n)
  have hd_pos : 0 < d := Nat.one_le_pow m 2 (by norm_num)
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; positivity
  have hvalid : ValidDistances x y Δs Δc := refutation_validDistances hd_pos zero_le_one hΔ_pos.le
  rcases refutation_improvedRegion (by omega : 2 ≤ n) with ⟨hpair, _⟩
  refine ⟨hvalid, fun i ↦ refutationSideBounds_pos n zero_lt_one hΔ_pos i,
    fun _ _ ↦ by dsimp only [Δc]; rw [refutationPairBounds_def]; exact zero_lt_one,
    refutationSideBounds_monotone n
      (by dsimp [Δ]; linarith [show (4 : ℝ) ≤ n by exact_mod_cast (by omega : 4 ≤ n)]),
    fun i hi ↦ hpair i (fun h ↦ hi (Fin.ext (congrArg Fin.val h))), ?_⟩
  have hk0_real : (4 : ℝ) ≤ k0 := by exact_mod_cast hk0_ge4
  have hsqrt_k0 : (2 : ℝ) ≤ Real.sqrt k0 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hlog_n : Real.log (n : ℝ) ≤ k0 := by
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ k0 := by dsimp [n]; norm_cast
    rw [hn_eq, Real.log_pow]; nlinarith [Real.log_two_lt_d9]
  have h2b_le : (2 ^ b : ℝ) ≤ 12 * Real.sqrt k0 := by
    have hpos_arg : 0 < 2 + Real.sqrt (12 * Real.log (n : ℝ)) := by
      linarith [Real.sqrt_nonneg (12 * Real.log (n : ℝ))]
    have hb_lt : (b : ℝ) ≤ Real.logb 2 (2 + Real.sqrt (12 * Real.log (n : ℝ))) + 1 := by
      dsimp [b]; rw [wynerZivBits_def]
      exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num)
        (by linarith [Real.sqrt_nonneg (12 * Real.log (n : ℝ))]))).le
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb_lt
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos_arg,
      Real.rpow_one, Real.rpow_natCast] at hpow
    have hsqrt12 : Real.sqrt (12 * Real.log (n : ℝ)) ≤ 4 * Real.sqrt k0 := by
      rw [show (4 * Real.sqrt k0) = Real.sqrt (16 * (k0 : ℝ)) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt
        (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)])
    linarith
  have hd_le : (d : ℝ) ≤ 144 * (k0 : ℝ) := by
    have hd_eq : (d : ℝ) = (2 ^ b : ℝ) ^ 2 := by dsimp [d, m]; rw [pow_mul']; push_cast; ring
    rw [hd_eq]
    calc (2 ^ b : ℝ) ^ 2 ≤ (12 * Real.sqrt k0) ^ 2 := pow_le_pow_left₀ (by positivity) h2b_le 2
      _ = 144 * (k0 : ℝ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hdn_le : (d : ℝ) / (n : ℝ) ≤ 144 / (k0 : ℝ) := by
    have hk2 : (k0 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast sq_le_two_pow_of_four_le hk0_ge4
    calc (d : ℝ) / (n : ℝ) ≤ (144 * (k0 : ℝ)) / (k0 : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hd_le (by positivity) hk2
      _ = 144 / (k0 : ℝ) := by field_simp [show (k0 : ℝ) ≠ 0 by linarith]
  let baseline := (79 * (wynerZivBits n : ℝ) + 26) *
    ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ))
  have hbase_nn : 0 ≤ baseline := by dsimp [baseline]; positivity
  have hbase_le : baseline ≤ (105 / 2) * (144 / (k0 : ℝ)) * Δ ^ 2 := by
    have hb_real : (3 : ℝ) ≤ b := by exact_mod_cast hb3
    have hr_eq : (r : ℝ) = 2 * (b : ℝ) := by dsimp [r]; push_cast; ring
    have hcoeff : (79 * (b : ℝ) + 26) / (r : ℝ) ≤ 105 / 2 := by
      rw [hr_eq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsum : ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) =
        (r : ℝ)⁻¹ * ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / (n : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / (n : ℝ) ^ 2 ≤ ((d : ℝ) / (n : ℝ)) * Δ ^ 2 := by
      have hterm : ∀ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / (n : ℝ) ^ 2 ≤
          (d : ℝ) * Δ ^ 2 / (n : ℝ) ^ 2 := fun i ↦ by
        have hle1 : (Δs i) ^ 2 ≤ Δ ^ 2 := by
          dsimp only [Δs]; rw [refutationSideBounds_def]; dsimp only [Δ]; split_ifs
          · nlinarith [show (4 : ℝ) ≤ n by exact_mod_cast (by omega : 4 ≤ n)]
          · exact le_rfl
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle1 (by positivity)) (sq_nonneg _)
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [show (n : ℝ) ≠ 0 by positivity]
    have hbase_eq : baseline = ((79 * (b : ℝ) + 26) / (r : ℝ)) *
        ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / (n : ℝ) ^ 2 := by
      change (79 * (b : ℝ) + 26) * _ = _; rw [hsum]; ring
    rw [hbase_eq]
    calc ((79 * (b : ℝ) + 26) / (r : ℝ)) * ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / (n : ℝ) ^ 2
        ≤ (105 / 2) * (((d : ℝ) / (n : ℝ)) * Δ ^ 2) :=
          mul_le_mul hcoeff hsum2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
      _ ≤ (105 / 2) * ((144 / (k0 : ℝ)) * Δ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdn_le (sq_nonneg Δ)) (by norm_num)
      _ = (105 / 2) * (144 / (k0 : ℝ)) * Δ ^ 2 := by ring
  have hs1 : 1 ≤ s := by rw [hs2]; omega
  have hsd : s ≤ d := by
    rw [hs2]; exact (by norm_num : 2 ≤ 2 ^ 6).trans
      (Nat.pow_le_pow_right (by norm_num) (by dsimp [m]; omega))
  have hmse_eq := chainSMPProtocolProShared_algoTwo_mse_rescaled
    (n := n) (d := d) (s := s) (r := r) (δ := 1) (by omega) hs1 hsd
    (Nat.div_mul_le_self r (wynerZivBits n)) (isHadamard_sylvesterHadamard m) hΔ_pos
  have hd_ge64 : (64 : ℝ) ≤ d := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) (by dsimp [m]; omega : 6 ≤ m)
  have hμ_pos : 0 < μ := by dsimp [μ, s, d]; positivity
  have hμ_le_inv : 3 ≤ (1 - μ) / μ := by
    have hμ_eq : μ = 2 / (d : ℝ) := by dsimp [μ]; rw [hs2]; norm_num
    have hμ_le_quarter : 2 / (d : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [hμ_eq, le_div_iff₀ (by positivity)]; linarith
  have hn_ratio : (3 / 4 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (4 : ℝ) ≤ n by exact_mod_cast (by omega : 4 ≤ n)]
  have hmse_ge : ENNReal.ofReal ((27 / 64 : ℝ) * Δ ^ 2) ≤ protocolMSE (clientRandMeasure d s)
      (chainSMPProtocolProShared n d d r s (le_refl d)
        (Nat.div_mul_le_self r (wynerZivBits n)) μ⁻¹ Δs Δc (sylvesterHadamard m)
        (algoTwoChains n Δs Δc)) x y := by
    rw [hmse_eq]
    apply ENNReal.ofReal_le_ofReal
    change (27 / 64 : ℝ) * Δ ^ 2 ≤ (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ((1 - μ) / μ) * Δ ^ 2
    have hsq_ge : (9 / 16 : ℝ) ≤ (((n : ℝ) - 1) / (n : ℝ)) ^ 2 :=
      (by norm_num : (9 / 16 : ℝ) =
        (3 / 4) ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hn_ratio 2)
    have hprod : (27 / 64 : ℝ) ≤ (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ((1 - μ) / μ) := by nlinarith
    exact mul_le_mul_of_nonneg_right hprod (sq_nonneg Δ)
  have hk0_large : 144 * (105 / 2) * (max M 0 + 1) * (64 / 27) < (k0 : ℝ) := by
    have hmax := le_max_right (4 : ℝ) (144 * (105 / 2) * (max M 0 + 1) * (64 / 27) + 1); linarith
  have hM_lt : M * baseline < (27 / 64 : ℝ) * Δ ^ 2 := by
    have hM1 : M ≤ max M 0 + 1 := by linarith [le_max_left M 0]
    have hprod : (max M 0 + 1) * ((105 / 2) * (144 / (k0 : ℝ)) * Δ ^ 2) =
        (144 * (105 / 2) * (max M 0 + 1)) * (k0 : ℝ)⁻¹ * Δ ^ 2 := by rw [div_eq_mul_inv]; ring
    calc M * baseline ≤ (max M 0 + 1) * baseline := mul_le_mul_of_nonneg_right hM1 hbase_nn
      _ ≤ (max M 0 + 1) * ((105 / 2) * (144 / (k0 : ℝ)) * Δ ^ 2) :=
          mul_le_mul_of_nonneg_left hbase_le (by linarith [le_max_right M 0])
      _ < (27 / 64 : ℝ) * Δ ^ 2 := by
          rw [hprod]; refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hΔ_pos)
          rw [mul_inv_lt_iff₀ (by positivity)]; linarith
  exact lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hM_lt) hmse_ge

end Papers.arxiv_2102_02525

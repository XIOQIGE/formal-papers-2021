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


public import Papers.arxiv_2101_03451.PracticalAggregation.PairwiseCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2101_03451.WellPosedness

/-!
# Practical Synchronization and Aggregation on General Nonnegative Networks

This module formalizes `Lemma L4.8` and `Theorem T4.2` of `arXiv:2101.03451v1`
(Ha–Hwang–Park, Section 4.2), establishing pairwise and ensemble upper right Dini derivative
estimates (`general_norm_sq_pairDeficit_hasDerivAt_le`,
`general_ensemblePairDeficit_upperRightDini_le`), quantitative practical synchronization and
practical aggregation (`general_practicalPairDeficit_quant`,
`general_practicalAggregation_quant`, with solution-conditioned variants
`general_practicalPairDeficit_quant_of_sol`, `general_practicalAggregation_quant_of_sol`), and
iterated asymptotic practical synchronization and aggregation in `limsup_{τ → 0⁺}` form
(`general_practicalPairDeficit`, `general_practicalAggregation`, with solution-conditioned
variants `general_practicalPairDeficit_of_sol`, `general_practicalAggregation_of_sol`) for delayed
LHS ensembles with general nonnegative interaction weights `a_{ij} ≥ 0`.

## Main declarations

* `general_norm_sq_pairDeficit_hasDerivAt_le`, `general_norm_sq_pairDeficit_hasDerivAt_le_entry`,
  `general_ensemblePairDeficit_upperRightDini_le`
* `general_practicalPairDeficit_quant_of_sol`, `general_practicalPairDeficit_quant`
* `general_practicalAggregation_quant_of_sol`, `general_practicalAggregation_quant`
* `general_practicalPairDeficit_of_sol`, `general_practicalPairDeficit`
* `general_practicalAggregation_of_sol`, `general_practicalAggregation`

## Source correspondence

* `arXiv:2101.03451v1`, Section 4.2 (`Lemma L4.8`, `Theorem T4.2`):
  `general_norm_sq_pairDeficit_hasDerivAt_le`, `general_norm_sq_pairDeficit_hasDerivAt_le_entry`,
  `general_ensemblePairDeficit_upperRightDini_le`,
  `general_practicalPairDeficit_quant`, `general_practicalAggregation_quant`,
  `general_practicalPairDeficit`, `general_practicalAggregation`.

## Formalization notes

* In `arXiv:2101.03451v1`, Lemma `L4.8` invokes Lemma `L4.7` without restricting to `τ ≤ t` and
  writes `𝒟(Ω) := max_{i,j} ‖Ω_i - Ω_j‖_∞` without the dimension factor `d` needed for the
  entrywise maximum norm. Both the `ℓ²` operator-norm bound
  (`general_norm_sq_pairDeficit_hasDerivAt_le`) and the `d`-scaled entrywise bound
  (`general_norm_sq_pairDeficit_hasDerivAt_le_entry`) are proved here for `τ ≤ t`.
* In `arXiv:2101.03451v1`, Theorem `T4.2` states `lim_{κ₀ → ∞} lim_{τ → 0⁺} limsup_{t → ∞}
  L(t) = 0`. However, because `T4.2` allows arbitrary `τ`-dependent continuous unit-sphere initial
  histories `φ(κ₀, τ)` and only ensures `limsup_{t → ∞} L(t) ≤ x₋(κ₀, τ)` with positive residual
  `x₋(κ₀, 0) > 0`, the inner ordinary limit `lim_{τ → 0⁺}` need not exist (refuted on `HS 3`
  with `N = 2` in `Counterexamples/GeneralLimit.lean`). The sharp true statements are the
  quantitative `(κ₀, τ)`-threshold theorems (`general_practicalPairDeficit_quant`,
  `general_practicalAggregation_quant`) and the `limsup_{τ → 0⁺}` iterated-limit formulations
  (`general_practicalPairDeficit`, `general_practicalAggregation`).
-/

@[expose] public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

/-- Pairwise squared-deficit differential inequality along a global solution to the general delayed
LHS system. -/
theorem general_norm_sq_pairDeficit_hasDerivAt_le (κ₀ κ₁ : ℝ) {d N : ℕ}
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    (i j : Fin N) {t : ℝ} (ht : τ ≤ t) (ht_pos : 0 < t) :
    HasDerivAt (fun s ↦ ‖pairDeficit z i j s‖ ^ 2)
      (deriv (fun s ↦ ‖pairDeficit z i j s‖ ^ 2) t) t ∧
    deriv (fun s ↦ ‖pairDeficit z i j s‖ ^ 2) t ≤
      2 * ‖pairDeficit z i j t‖ * omegaOpDiam Ω +
      (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
        |a i k - a j k| * (‖pairDeficit z k i t‖ + ‖pairDeficit z k j t‖ +
          2 * τ * generalOpDelayConst κ₀ κ₁ a Ω) * ‖pairDeficit z i j t‖ +
      (4 * generalOpDelayConst κ₀ κ₁ a Ω * |κ₁| * τ / (N : ℝ)) *
        (a i i + a j j) * ‖pairDeficit z i j t‖ -
      (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N, (a i k + a j k) * ‖pairDeficit z i j t‖ ^ 2 +
      (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
        (a i k * (‖pairDeficit z k i t‖ + τ * generalOpDelayConst κ₀ κ₁ a Ω) +
         a j k * (‖pairDeficit z k j t‖ + τ * generalOpDelayConst κ₀ κ₁ a Ω)) *
        ‖pairDeficit z i j t‖ ^ 2 +
      (2 * generalOpDelayConst κ₀ κ₁ a Ω * κ₀ * τ / (N : ℝ)) *
        (a i i + a j j) * ‖pairDeficit z i j t‖ +
      (2 * generalOpDelayConst κ₀ κ₁ a Ω * κ₀ * τ / (N : ℝ)) *
        (a i i + a j j) * (‖pairDeficit z i j t‖ ^ 2 + ‖pairDeficit z i j t‖) +
      (4 * |κ₁| / (N : ℝ)) * ∑ k : Fin N,
        ‖pairDeficit z i j t‖ *
          (a i k * (‖pairDeficit z k i t‖ + τ * generalOpDelayConst κ₀ κ₁ a Ω) +
           a j k * (‖pairDeficit z k j t‖ + τ * generalOpDelayConst κ₀ κ₁ a Ω)) := by
  have hd := general_norm_sq_pairDeficit_hasDerivAt κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz i j ht_pos
  refine ⟨hd.deriv ▸ hd, ?_⟩
  rw [hd.deriv]
  set C3 := generalOpDelayConst κ₀ κ₁ a Ω
  have hN : 0 < N := Fin.pos i
  have hC3_nn : 0 ≤ C3 := by
    dsimp [C3]; rw [generalOpDelayConst_def]
    exact add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (Matrix.entryMaxNorm_nonneg (Matrix.of a)))
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hN))
      (Nat.cast_nonneg N))) (add_nonneg hκ₀ (abs_nonneg κ₁)))
  set Lij := pairDeficit z i j t
  set Lji := pairDeficit z j i t
  have hnorm_ji : ‖Lji‖ = ‖Lij‖ := by
    have hconj : Lji = starRingEnd ℂ Lij := by
      dsimp only [Lij, Lji]
      rw [pairDeficit_def, pairDeficit_def, map_sub, map_one, inner_conj_symm]
    rw [hconj, Complex.norm_conj]
  have hdel : ∀ p q : Fin N, ‖delayedPairDeficit z τ p q t‖ ≤ ‖pairDeficit z p q t‖ + τ * C3 :=
    fun p q ↦ by
      have hsub : ‖pairDeficit z p q t - delayedPairDeficit z τ p q t‖ ≤ τ * C3 :=
        general_norm_pairDeficit_sub_delayed_le_op κ₀ κ₁ a ha Ω hΩ φ τ hτ hκ₀ hφ hz p q ht
      dsimp only [C3]
      calc ‖delayedPairDeficit z τ p q t‖
          = ‖pairDeficit z p q t - (pairDeficit z p q t - delayedPairDeficit z τ p q t)‖ := by
              ring_nf
        _ ≤ ‖pairDeficit z p q t‖ + ‖pairDeficit z p q t - delayedPairDeficit z τ p q t‖ :=
              norm_sub_le _ _
        _ ≤ ‖pairDeficit z p q t‖ + τ * generalOpDelayConst κ₀ κ₁ a Ω :=
              add_le_add le_rfl hsub
  have hdiag_zero : ∀ p : Fin N, pairDeficit z p p t = 0 := fun p ↦ by
    have hzp := norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz p t (hτ.trans ht)
    rw [pairDeficit_def, inner_self_eq_norm_sq_to_K, hzp]; norm_num
  have hdel_diag : ∀ p : Fin N, ‖delayedPairDeficit z τ p p t‖ ≤ τ * C3 := fun p ↦ by
    simpa [hdiag_zero p] using hdel p p
  have hzi := norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz i t (hτ.trans ht)
  have hzj := norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz j t (hτ.trans ht)
  have hfree : -2 * (Lji * inner ℂ ((Ω i - Ω j).toEuclideanLin (z t i)) (z t j)).re ≤
      2 * ‖Lij‖ * omegaOpDiam Ω := by
    calc -2 * (Lji * inner ℂ ((Ω i - Ω j).toEuclideanLin (z t i)) (z t j)).re
        ≤ 2 * (‖Lji‖ * ‖inner ℂ ((Ω i - Ω j).toEuclideanLin (z t i)) (z t j)‖) := by
          rw [← norm_mul]
          linarith [neg_le_abs (Lji * inner ℂ ((Ω i - Ω j).toEuclideanLin (z t i)) (z t j)).re,
            Complex.abs_re_le_norm (Lji * inner ℂ ((Ω i - Ω j).toEuclideanLin (z t i)) (z t j))]
      _ ≤ 2 * (‖Lij‖ * omegaOpDiam Ω) := by
          rw [hnorm_ji]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) zero_le_two
          calc ‖inner ℂ ((Ω i - Ω j).toEuclideanLin (z t i)) (z t j)‖
              ≤ ‖(Ω i - Ω j).toEuclideanLin (z t i)‖ * ‖z t j‖ := norm_inner_le_norm _ _
            _ = ‖(Ω i - Ω j).toEuclideanLin.toContinuousLinearMap (z t i)‖ := by
                rw [hzj, mul_one]; rfl
            _ ≤ ‖(Ω i - Ω j).toEuclideanLin.toContinuousLinearMap‖ * ‖z t i‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ omegaOpDiam Ω := by
                rw [hzi, mul_one, omegaOpDiam_def]
                exact NNReal.coe_le_coe.mpr (Finset.le_sup
                  (f := fun p : Fin N × Fin N ↦
                    ‖(Ω p.1 - Ω p.2).toEuclideanLin.toContinuousLinearMap‖₊)
                  (Finset.mem_univ (i, j)))
      _ = 2 * ‖Lij‖ * omegaOpDiam Ω := by ring
  have hk0_main :
      -(2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
        ((a i k + a j k - a i k * starRingEnd ℂ (delayedPairDeficit z τ k i t) -
            a j k * delayedPairDeficit z τ k j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ) +
          (a i k - a j k) * (starRingEnd ℂ (delayedPairDeficit z τ k i t) -
            delayedPairDeficit z τ k j t) * Lji).re ≤
      (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
        |a i k - a j k| * (‖pairDeficit z k i t‖ + ‖pairDeficit z k j t‖ + 2 * τ * C3) * ‖Lij‖ -
      (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N, (a i k + a j k) * ‖Lij‖ ^ 2 +
      (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
        (a i k * (‖pairDeficit z k i t‖ + τ * C3) +
         a j k * (‖pairDeficit z k j t‖ + τ * C3)) * ‖Lij‖ ^ 2 := by
    have hcoeff : 0 ≤ 2 * κ₀ / (N : ℝ) :=
      div_nonneg (mul_nonneg zero_le_two hκ₀) (Nat.cast_nonneg N)
    have hterm : ∀ k : Fin N,
        -((a i k + a j k - a i k * starRingEnd ℂ (delayedPairDeficit z τ k i t) -
            a j k * delayedPairDeficit z τ k j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ) +
          (a i k - a j k) * (starRingEnd ℂ (delayedPairDeficit z τ k i t) -
            delayedPairDeficit z τ k j t) * Lji).re ≤
        |a i k - a j k| * (‖pairDeficit z k i t‖ + ‖pairDeficit z k j t‖ + 2 * τ * C3) * ‖Lij‖ -
        (a i k + a j k) * ‖Lij‖ ^ 2 +
        (a i k * (‖pairDeficit z k i t‖ + τ * C3) +
         a j k * (‖pairDeficit z k j t‖ + τ * C3)) * ‖Lij‖ ^ 2 := by
      intro k
      have hre1 : ((a i k + a j k - a i k * starRingEnd ℂ (delayedPairDeficit z τ k i t) -
          a j k * delayedPairDeficit z τ k j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ)).re =
          (a i k + a j k - a i k * (delayedPairDeficit z τ k i t).re -
            a j k * (delayedPairDeficit z τ k j t).re) * ‖Lij‖ ^ 2 := by
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_re,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, mul_zero]
        ring
      have h1 : -((a i k + a j k - a i k * starRingEnd ℂ (delayedPairDeficit z τ k i t) -
          a j k * delayedPairDeficit z τ k j t) * ((‖Lij‖ ^ 2 : ℝ) : ℂ)).re ≤
          -(a i k + a j k) * ‖Lij‖ ^ 2 +
          (a i k * (‖pairDeficit z k i t‖ + τ * C3) +
           a j k * (‖pairDeficit z k j t‖ + τ * C3)) * ‖Lij‖ ^ 2 := by
        rw [hre1]
        have hmul_i := mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hdel k i)) (ha i k)
        have hmul_j := mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hdel k j)) (ha j k)
        nlinarith [sq_nonneg ‖Lij‖]
      have h2 : -((a i k - a j k) * (starRingEnd ℂ (delayedPairDeficit z τ k i t) -
          delayedPairDeficit z τ k j t) * Lji).re ≤
          |a i k - a j k| * (‖pairDeficit z k i t‖ + ‖pairDeficit z k j t‖ + 2 * τ * C3) *
            ‖Lij‖ := by
        calc -((a i k - a j k) * (starRingEnd ℂ (delayedPairDeficit z τ k i t) -
              delayedPairDeficit z τ k j t) * Lji).re
            ≤ ‖(a i k - a j k : ℂ) * (starRingEnd ℂ (delayedPairDeficit z τ k i t) -
                delayedPairDeficit z τ k j t) * Lji‖ :=
              (neg_le_abs _).trans (Complex.abs_re_le_norm _)
          _ ≤ |a i k - a j k| * (‖pairDeficit z k i t‖ + ‖pairDeficit z k j t‖ + 2 * τ * C3) *
                ‖Lij‖ := by
              rw [← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                hnorm_ji]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans
                  (by rw [Complex.norm_conj]; linarith [hdel k i, hdel k j]))
                (abs_nonneg _)) (norm_nonneg _)
      rw [Complex.add_re]; linarith
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun k _ ↦ hterm k
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hcoeff
    rw [mul_neg, ← neg_mul, mul_add, mul_sub] at hmul
    exact hmul
  have hk0_diag := pairDeficit_hk0_diag_le a (ha i i) (ha j j) κ₀ C3 τ hκ₀ z t
    (general_norm_pairDeficit_sub_delayed_le_op κ₀ κ₁ a ha Ω hΩ φ τ hτ hκ₀ hφ hz i j ht)
    (general_norm_pairDeficit_sub_delayed_le_op κ₀ κ₁ a ha Ω hΩ φ τ hτ hκ₀ hφ hz j i ht)
    (hdel_diag i) (hdel_diag j)
  have hk1_main :
      (4 * κ₁ / (N : ℝ)) * ∑ k : Fin N,
        (a i k * (delayedPairDeficit z τ k i t).im -
          a j k * (delayedPairDeficit z τ k j t).im) * Lij.im ≤
      (4 * |κ₁| / (N : ℝ)) * ∑ k : Fin N, ‖Lij‖ *
        (a i k * (‖pairDeficit z k i t‖ + τ * C3) +
         a j k * (‖pairDeficit z k j t‖ + τ * C3)) := by
    set S_im : ℝ := ∑ k : Fin N,
      (a i k * (delayedPairDeficit z τ k i t).im -
        a j k * (delayedPairDeficit z τ k j t).im) * Lij.im
    have h3 : |S_im| ≤ ∑ k : Fin N, ‖Lij‖ *
        (a i k * (‖pairDeficit z k i t‖ + τ * C3) +
         a j k * (‖pairDeficit z k j t‖ + τ * C3)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]
      have him_diff : |a i k * (delayedPairDeficit z τ k i t).im -
          a j k * (delayedPairDeficit z τ k j t).im| ≤
          a i k * (‖pairDeficit z k i t‖ + τ * C3) +
          a j k * (‖pairDeficit z k j t‖ + τ * C3) :=
        (abs_sub _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_nonneg (ha i k), abs_of_nonneg (ha j k)]
          linarith [mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hdel k i))
            (ha i k), mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hdel k j))
            (ha j k)])
      exact (mul_le_mul him_diff (Complex.abs_im_le_norm Lij) (abs_nonneg _)
        (add_nonneg (mul_nonneg (ha i k) (add_nonneg (norm_nonneg _) (mul_nonneg hτ hC3_nn)))
          (mul_nonneg (ha j k) (add_nonneg (norm_nonneg _) (mul_nonneg hτ hC3_nn))))).trans_eq
        (mul_comm _ _)
    calc (4 * κ₁ / (N : ℝ)) * S_im
        = (4 / (N : ℝ)) * κ₁ * S_im := by ring
      _ ≤ |(4 / (N : ℝ)) * κ₁ * S_im| := le_abs_self _
      _ = (4 * |κ₁| / (N : ℝ)) * |S_im| := by
          simp only [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4), Nat.abs_cast]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3
          (div_nonneg (mul_nonneg (by positivity) (abs_nonneg κ₁)) (Nat.cast_nonneg N))
  have hk1_diag := pairDeficit_hk1_diag_le a (ha i i) (ha j j) κ₁ C3 τ hτ hC3_nn z t
    (hdel_diag i) (hdel_diag j)
  linarith

/-- Entrywise-norm pairwise squared-deficit differential inequality (`d`-scaled `Lemma L4.8`)
along a global solution to the general delayed LHS system. -/
theorem general_norm_sq_pairDeficit_hasDerivAt_le_entry (κ₀ κ₁ : ℝ) {d N : ℕ}
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    (i j : Fin N) {t : ℝ} (ht : τ ≤ t) (ht_pos : 0 < t) :
    HasDerivAt (fun s ↦ ‖pairDeficit z i j s‖ ^ 2)
      (deriv (fun s ↦ ‖pairDeficit z i j s‖ ^ 2) t) t ∧
    deriv (fun s ↦ ‖pairDeficit z i j s‖ ^ 2) t ≤
      2 * ‖pairDeficit z i j t‖ * ((d : ℝ) * omegaEntryDiam Ω) +
      (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
        |a i k - a j k| * (‖pairDeficit z k i t‖ + ‖pairDeficit z k j t‖ +
          2 * τ * generalEntryDelayConst κ₀ κ₁ a Ω) * ‖pairDeficit z i j t‖ +
      (4 * generalEntryDelayConst κ₀ κ₁ a Ω * |κ₁| * τ / (N : ℝ)) *
        (a i i + a j j) * ‖pairDeficit z i j t‖ -
      (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N, (a i k + a j k) * ‖pairDeficit z i j t‖ ^ 2 +
      (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
        (a i k * (‖pairDeficit z k i t‖ + τ * generalEntryDelayConst κ₀ κ₁ a Ω) +
         a j k * (‖pairDeficit z k j t‖ + τ * generalEntryDelayConst κ₀ κ₁ a Ω)) *
        ‖pairDeficit z i j t‖ ^ 2 +
      (2 * generalEntryDelayConst κ₀ κ₁ a Ω * κ₀ * τ / (N : ℝ)) *
        (a i i + a j j) * ‖pairDeficit z i j t‖ +
      (2 * generalEntryDelayConst κ₀ κ₁ a Ω * κ₀ * τ / (N : ℝ)) *
        (a i i + a j j) * (‖pairDeficit z i j t‖ ^ 2 + ‖pairDeficit z i j t‖) +
      (4 * |κ₁| / (N : ℝ)) * ∑ k : Fin N,
        ‖pairDeficit z i j t‖ *
          (a i k * (‖pairDeficit z k i t‖ + τ * generalEntryDelayConst κ₀ κ₁ a Ω) +
           a j k * (‖pairDeficit z k j t‖ + τ * generalEntryDelayConst κ₀ κ₁ a Ω)) := by
  obtain ⟨hd, hle⟩ := general_norm_sq_pairDeficit_hasDerivAt_le κ₀ κ₁ a ha Ω hΩ φ τ hτ hκ₀ hφ hz
    i j ht ht_pos
  have hω := omegaOpDiam_le_mul_omegaEntryDiam Ω
  have hC := generalOpDelayConst_le_generalEntryDelayConst κ₀ κ₁ a Ω
  have haa : 0 ≤ a i i + a j j := add_nonneg (ha i i) (ha j j)
  refine ⟨hd, hle.trans ?_⟩
  gcongr with k _ k _ k _
  · exact ha i k
  · exact ha j k
  · exact ha i k
  · exact ha j k

private lemma continuousOn_finset_sup'_real {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → ℝ → ℝ} {A : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun t ↦ s.sup' hs (fun i ↦ f i t)) A := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_cons_self a ∅)
    · have hfn : (fun t ↦ (Finset.cons a s has).sup' hs (fun i ↦ f i t)) =
          fun t ↦ f a t ⊔ s.sup' hne (fun i ↦ f i t) :=
        funext fun t ↦ Finset.sup'_cons hne _
      rw [hfn]
      exact (hf a (Finset.mem_cons_self a s)).sup
        (ih hne fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private noncomputable def generalDiniPairBound (κ₀ κ₁ : ℝ) {d N : ℕ}
    (a : Fin N → Fin N → ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (τ L : ℝ)
    (p : Fin N × Fin N) : ℝ :=
  let C3 := generalOpDelayConst κ₀ κ₁ a Ω
  (κ₀ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) * L ^ 2 +
  (-(κ₀ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) +
    (2 * κ₀ / (N : ℝ)) * (∑ k : Fin N, |a p.1 k - a p.2 k|) +
    (2 * C3 * κ₀ * τ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) +
    (C3 * κ₀ * τ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) +
    (2 * |κ₁| / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k))) * L +
  (omegaOpDiam Ω +
    (2 * C3 * κ₀ * τ / (N : ℝ)) * (∑ k : Fin N, |a p.1 k - a p.2 k|) +
    (2 * C3 * τ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (κ₀ + |κ₁|) +
    (2 * C3 * |κ₁| * τ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)))

private lemma general_active_pair_upperRightDini_le (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 < τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    {t : ℝ} (ht : τ ≤ t) (hL : 0 < ensemblePairDeficit hN z t)
    (p : Fin N × Fin N) (hp : ‖pairDeficit z p.1 p.2 t‖ = ensemblePairDeficit hN z t) :
    Real.upperRightDini (fun s ↦ ‖pairDeficit z p.1 p.2 s‖) t ≤
      ((generalDiniPairBound κ₀ κ₁ a Ω τ (ensemblePairDeficit hN z t) p : ℝ) : EReal) := by
  obtain ⟨hderiv_sq, hle_sq⟩ := general_norm_sq_pairDeficit_hasDerivAt_le κ₀ κ₁ a ha Ω hΩ φ τ
    hτ.le hκ₀ hφ hz p.1 p.2 ht (hτ.trans_le ht)
  set L := ensemblePairDeficit hN z t
  set C3 := generalOpDelayConst κ₀ κ₁ a Ω
  have hC3_nn : 0 ≤ C3 := generalOpDelayConst_nonneg κ₀ κ₁ hN a Ω hκ₀
  have hderiv_norm : HasDerivAt (fun s ↦ ‖pairDeficit z p.1 p.2 s‖)
      (deriv (fun s ↦ ‖pairDeficit z p.1 p.2 s‖ ^ 2) t / (2 * L)) t := by
    have hsqrt := hderiv_sq.sqrt (sq_pos_of_pos (hp.symm ▸ hL)).ne'
    have hfun : (fun s ↦ Real.sqrt (‖pairDeficit z p.1 p.2 s‖ ^ 2)) =
        fun s ↦ ‖pairDeficit z p.1 p.2 s‖ := funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
    rw [hfun, Real.sqrt_sq (norm_nonneg _), hp] at hsqrt
    exact hsqrt
  have hki : ∀ k : Fin N, ‖pairDeficit z k p.1 t‖ ≤ L := fun k ↦ norm_pairDeficit_le hN z t k p.1
  have hkj : ∀ k : Fin N, ‖pairDeficit z k p.2 t‖ ≤ L := fun k ↦ norm_pairDeficit_le hN z t k p.2
  have ht1 : (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
      |a p.1 k - a p.2 k| * (‖pairDeficit z k p.1 t‖ + ‖pairDeficit z k p.2 t‖ + 2 * τ * C3) * L ≤
      (2 * κ₀ / (N : ℝ)) * (∑ k : Fin N, |a p.1 k - a p.2 k|) * (L + L + 2 * τ * C3) * L := by
    calc (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
          |a p.1 k - a p.2 k| *
            (‖pairDeficit z k p.1 t‖ + ‖pairDeficit z k p.2 t‖ + 2 * τ * C3) * L
        ≤ (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
            |a p.1 k - a p.2 k| * (L + L + 2 * τ * C3) * L :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hki k, hkj k]) (abs_nonneg _)) hL.le)
            (div_nonneg (mul_nonneg zero_le_two hκ₀) (Nat.cast_nonneg N))
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  have ht2 : (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
      (a p.1 k * (‖pairDeficit z k p.1 t‖ + τ * C3) +
       a p.2 k * (‖pairDeficit z k p.2 t‖ + τ * C3)) * L ^ 2 ≤
      (2 * κ₀ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) * (L + τ * C3) * L ^ 2 := by
    calc (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
          (a p.1 k * (‖pairDeficit z k p.1 t‖ + τ * C3) +
           a p.2 k * (‖pairDeficit z k p.2 t‖ + τ * C3)) * L ^ 2
        ≤ (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
            ((a p.1 k + a p.2 k) * (L + τ * C3)) * L ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (by linarith [mul_le_mul_of_nonneg_left (hki k) (ha p.1 k),
              mul_le_mul_of_nonneg_left (hkj k) (ha p.2 k)]) (sq_nonneg L))
            (div_nonneg (mul_nonneg zero_le_two hκ₀) (Nat.cast_nonneg N))
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  have ht3 : (4 * |κ₁| / (N : ℝ)) * ∑ k : Fin N,
      L * (a p.1 k * (‖pairDeficit z k p.1 t‖ + τ * C3) +
         a p.2 k * (‖pairDeficit z k p.2 t‖ + τ * C3)) ≤
      (4 * |κ₁| / (N : ℝ)) * L * (∑ k : Fin N, (a p.1 k + a p.2 k)) * (L + τ * C3) := by
    have hsum : ∑ k : Fin N, L * (a p.1 k * (‖pairDeficit z k p.1 t‖ + τ * C3) +
        a p.2 k * (‖pairDeficit z k p.2 t‖ + τ * C3)) ≤
        L * ((∑ k : Fin N, (a p.1 k + a p.2 k)) * (L + τ * C3)) := by
      rw [← Finset.mul_sum, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
        by linarith [mul_le_mul_of_nonneg_left (hki k) (ha p.1 k),
          mul_le_mul_of_nonneg_left (hkj k) (ha p.2 k)]) hL.le
    exact (mul_le_mul_of_nonneg_left hsum
      (div_nonneg (mul_nonneg (by positivity) (abs_nonneg κ₁)) (Nat.cast_nonneg N))).trans_eq
      (by ring)
  have hsum2 : ∑ k : Fin N, (a p.1 k + a p.2 k) * L ^ 2 =
      (∑ k : Fin N, (a p.1 k + a p.2 k)) * L ^ 2 := by rw [← Finset.sum_mul]
  have hextra : 0 ≤ (2 * C3 * κ₀ * τ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) * L ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC3_nn) hκ₀)
      hτ.le) (Nat.cast_nonneg N)) (Finset.sum_nonneg fun k _ ↦ add_nonneg (ha p.1 k) (ha p.2 k)))
      (sq_nonneg L)
  have hle' : deriv (fun s ↦ ‖pairDeficit z p.1 p.2 s‖ ^ 2) t ≤
      2 * L * generalDiniPairBound κ₀ κ₁ a Ω τ L p := by
    have h0 : deriv (fun s ↦ ‖pairDeficit z p.1 p.2 s‖ ^ 2) t ≤
        2 * ‖pairDeficit z p.1 p.2 t‖ * omegaOpDiam Ω +
        (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
          |a p.1 k - a p.2 k| * (‖pairDeficit z k p.1 t‖ + ‖pairDeficit z k p.2 t‖ +
            2 * τ * C3) * ‖pairDeficit z p.1 p.2 t‖ +
        (4 * C3 * |κ₁| * τ / (N : ℝ)) *
          (a p.1 p.1 + a p.2 p.2) * ‖pairDeficit z p.1 p.2 t‖ -
        (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N, (a p.1 k + a p.2 k) * ‖pairDeficit z p.1 p.2 t‖ ^ 2 +
        (2 * κ₀ / (N : ℝ)) * ∑ k : Fin N,
          (a p.1 k * (‖pairDeficit z k p.1 t‖ + τ * C3) +
           a p.2 k * (‖pairDeficit z k p.2 t‖ + τ * C3)) *
          ‖pairDeficit z p.1 p.2 t‖ ^ 2 +
        (2 * C3 * κ₀ * τ / (N : ℝ)) *
          (a p.1 p.1 + a p.2 p.2) * ‖pairDeficit z p.1 p.2 t‖ +
        (2 * C3 * κ₀ * τ / (N : ℝ)) *
          (a p.1 p.1 + a p.2 p.2) * (‖pairDeficit z p.1 p.2 t‖ ^ 2 + ‖pairDeficit z p.1 p.2 t‖) +
        (4 * |κ₁| / (N : ℝ)) * ∑ k : Fin N,
          ‖pairDeficit z p.1 p.2 t‖ *
            (a p.1 k * (‖pairDeficit z k p.1 t‖ + τ * C3) +
             a p.2 k * (‖pairDeficit z k p.2 t‖ + τ * C3)) := hle_sq
    rw [hp, hsum2] at h0
    have hcomb : deriv (fun s ↦ ‖pairDeficit z p.1 p.2 s‖ ^ 2) t ≤
        2 * L * omegaOpDiam Ω +
        (2 * κ₀ / (N : ℝ)) * (∑ k : Fin N, |a p.1 k - a p.2 k|) * (L + L + 2 * τ * C3) * L +
        (4 * C3 * |κ₁| * τ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * L -
        (2 * κ₀ / (N : ℝ)) * ((∑ k : Fin N, (a p.1 k + a p.2 k)) * L ^ 2) +
        (2 * κ₀ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) * (L + τ * C3) * L ^ 2 +
        (2 * C3 * κ₀ * τ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * L +
        (2 * C3 * κ₀ * τ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (L ^ 2 + L) +
        (4 * |κ₁| / (N : ℝ)) * L * (∑ k : Fin N, (a p.1 k + a p.2 k)) * (L + τ * C3) +
        (2 * C3 * κ₀ * τ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) * L ^ 2 := by
      linarith
    exact hcomb.trans_eq (by dsimp [generalDiniPairBound]; ring)
  rw [Real.upperRightDini_eq_of_hasDerivAt hderiv_norm, EReal.coe_le_coe_iff,
    div_le_iff₀ (mul_pos zero_lt_two hL)]
  exact hle'.trans_eq (mul_comm _ _)

/-- Ensemble upper right Dini derivative bound along a global solution to the general delayed LHS
system whenever `0 < τ ≤ t`. -/
theorem general_ensemblePairDeficit_upperRightDini_le (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 < τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    {t : ℝ} (ht : τ ≤ t) :
    Real.upperRightDini (ensemblePairDeficit hN z) t ≤
      ((Finset.univ.sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        (fun p : Fin N × Fin N ↦
          let C3 := generalOpDelayConst κ₀ κ₁ a Ω
          let L := ensemblePairDeficit hN z t
          (κ₀ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) * L ^ 2 +
          (-(κ₀ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) +
            (2 * κ₀ / (N : ℝ)) * (∑ k : Fin N, |a p.1 k - a p.2 k|) +
            (2 * C3 * κ₀ * τ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) +
            (C3 * κ₀ * τ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) +
            (2 * |κ₁| / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k))) * L +
          (omegaOpDiam Ω +
            (2 * C3 * κ₀ * τ / (N : ℝ)) * (∑ k : Fin N, |a p.1 k - a p.2 k|) +
            (2 * C3 * τ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (κ₀ + |κ₁|) +
            (2 * C3 * |κ₁| * τ / (N : ℝ)) *
              (∑ k : Fin N, (a p.1 k + a p.2 k)))) : ℝ) : EReal) := by
  have hcont_z : ContinuousOn z (Set.Ici (-τ)) :=
    continuousOn_pi.mpr ((isGlobalLHSSol_iff κ₀ κ₁ a Ω φ τ z).mp hz).2.1
  have hcont_L : ContinuousOn (ensemblePairDeficit hN z) (Set.Ici t) :=
    (continuousOn_ensemblePairDeficit hN hcont_z).mono (Set.Ici_subset_Ici.mpr (by linarith))
  set p0 : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  have hR_cont : ContinuousOn
      (fun s ↦ Finset.univ.sup' ⟨p0, Finset.mem_univ p0⟩
        (fun p ↦ generalDiniPairBound κ₀ κ₁ a Ω τ (ensemblePairDeficit hN z s) p))
      (Set.Ici t) :=
    continuousOn_finset_sup'_real _ fun p _ ↦ by
      dsimp only [generalDiniPairBound]
      exact ((continuousOn_const.mul (hcont_L.pow 2)).add
        (continuousOn_const.mul hcont_L)).add continuousOn_const
  refine upperRightDini_le_of_pos_nhdsGT hcont_L (fun s _ ↦ ensemblePairDeficit_nonneg hN z s)
    (hR_cont t self_mem_Ici) (fun h0 ↦ ?_) (fun s hs hL ↦ ?_)
  · refine le_trans ?_ (Finset.le_sup'
      (f := fun p ↦ generalDiniPairBound κ₀ κ₁ a Ω τ (ensemblePairDeficit hN z t) p)
      (Finset.mem_univ p0))
    dsimp only [generalDiniPairBound]
    rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero, add_zero, zero_add]
    have hC3_nn : 0 ≤ generalOpDelayConst κ₀ κ₁ a Ω :=
      generalOpDelayConst_nonneg κ₀ κ₁ hN a Ω hκ₀
    have hω_nn : 0 ≤ omegaOpDiam Ω := omegaOpDiam_nonneg Ω
    have hsum1 : 0 ≤ ∑ k : Fin N, |a p0.1 k - a p0.2 k| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsum2 : 0 ≤ ∑ k : Fin N, (a p0.1 k + a p0.2 k) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg (ha p0.1 k) (ha p0.2 k)
    have haa : 0 ≤ a p0.1 p0.1 + a p0.2 p0.2 := add_nonneg (ha p0.1 p0.1) (ha p0.2 p0.2)
    positivity
  · have hcont_pair : ∀ p : Fin N × Fin N,
        ContinuousWithinAt (fun u ↦ ‖pairDeficit z p.1 p.2 u‖) (Set.Ici s) s := fun p ↦
      ((continuousOn_const.sub ((continuousOn_pi.mp hcont_z p.1).inner
        (continuousOn_pi.mp hcont_z p.2))).norm.mono
        (Set.Ici_subset_Ici.mpr (by linarith))) s self_mem_Ici
    rw [show ensemblePairDeficit hN z = fun u ↦ Finset.univ.sup'
      ⟨p0, Finset.mem_univ p0⟩ (fun p : Fin N × Fin N ↦ ‖pairDeficit z p.1 p.2 u‖)
      from funext fun u ↦ ensemblePairDeficit_def hN z u]
    refine Real.upperRightDini_finset_sup'_le ⟨p0, Finset.mem_univ p0⟩
      (fun p _ ↦ hcont_pair p) fun p _ hp ↦ ?_
    exact (general_active_pair_upperRightDini_le κ₀ κ₁ hN a ha Ω hΩ φ τ hτ hκ₀ hφ hz
      (ht.trans hs) hL p hp).trans (EReal.coe_le_coe_iff.mpr (Finset.le_sup'
        (f := generalDiniPairBound κ₀ κ₁ a Ω τ (ensemblePairDeficit hN z s))
        (Finset.mem_univ p)))

/-- Delay-window growth bound `ensemblePairDeficit hN z τ ≤ ensemblePairDeficit hN z 0 + ...`
along a global solution to the general delayed LHS system. -/
lemma ensemblePairDeficit_apply_le_add (κ₀ κ₁ : ℝ) {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z) :
    ensemblePairDeficit hN z τ ≤
      ensemblePairDeficit hN z 0 + 2 * τ * generalOpDelayConst κ₀ κ₁ a Ω := by
  refine ensemblePairDeficit_le hN fun i j ↦ ?_
  have hzj0 := norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz j 0 le_rfl
  have hziτ := norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ φ τ hτ hφ hz i τ hτ
  have hdiff : pairDeficit z i j τ - pairDeficit z i j 0 =
      inner ℂ (z 0 i - z τ i) (z 0 j) + inner ℂ (z τ i) (z 0 j - z τ j) := by
    rw [pairDeficit_def, pairDeficit_def, inner_sub_left, inner_sub_right]; ring
  have hbound : ‖pairDeficit z i j τ - pairDeficit z i j 0‖ ≤
      2 * τ * generalOpDelayConst κ₀ κ₁ a Ω := by
    have h1 : ‖inner ℂ (z 0 i - z τ i) (z 0 j)‖ ≤ ‖z τ i - z 0 i‖ := by
      simpa [hzj0, norm_sub_rev] using norm_inner_le_norm (z 0 i - z τ i) (z 0 j)
    have h2 : ‖inner ℂ (z τ i) (z 0 j - z τ j)‖ ≤ ‖z τ j - z 0 j‖ := by
      simpa [hziτ, norm_sub_rev] using norm_inner_le_norm (z τ i) (z 0 j - z τ j)
    calc ‖pairDeficit z i j τ - pairDeficit z i j 0‖
        ≤ ‖inner ℂ (z 0 i - z τ i) (z 0 j)‖ + ‖inner ℂ (z τ i) (z 0 j - z τ j)‖ := by
          rw [hdiff]; exact norm_add_le _ _
      _ ≤ ‖z τ i - z 0 i‖ + ‖z τ j - z 0 j‖ := add_le_add h1 h2
      _ ≤ 2 * τ * generalOpDelayConst κ₀ κ₁ a Ω := by
          linarith [norm_sub_le_mul_generalOpDelayConst κ₀ κ₁ a ha Ω hΩ φ τ hτ hκ₀ hφ hz
            i le_rfl hτ,
            norm_sub_le_mul_generalOpDelayConst κ₀ κ₁ a ha Ω hΩ φ τ hτ hκ₀ hφ hz j le_rfl hτ]
  calc ‖pairDeficit z i j τ‖
      = ‖pairDeficit z i j 0 + (pairDeficit z i j τ - pairDeficit z i j 0)‖ := by ring_nf
    _ ≤ ‖pairDeficit z i j 0‖ + ‖pairDeficit z i j τ - pairDeficit z i j 0‖ := norm_add_le _ _
    _ ≤ ensemblePairDeficit hN z 0 + 2 * τ * generalOpDelayConst κ₀ κ₁ a Ω :=
        add_le_add (norm_pairDeficit_le hN z 0 i j) hbound

/-- Initial-value rewrite `ensemblePairDeficit hN z 0 = ensemblePairDeficit hN (fun _ ↦ z0) 0`
when `z 0 = z0`. -/
lemma ensemblePairDeficit_zero_eq {d N : ℕ} (hN : 0 < N)
    {z : ℝ → Ensemble d N} {z0 : Ensemble d N} (hz0 : z 0 = z0) :
    ensemblePairDeficit hN z 0 = ensemblePairDeficit hN (fun _ ↦ z0) 0 := by
  simp only [ensemblePairDeficit_def, pairDeficit_def, hz0]

/-- Solution-conditioned quantitative practical synchronization under nonnegative interaction
weights: for every `ε > 0` there exists `K₀ > 0` such that for all `κ₀ ≥ K₀` there exists
`τ₀ > 0` with `limsup_{t → ∞} ensemblePairDeficit hN (z κ₀ τ) t ≤ ε` for all `τ ∈ (0, τ₀)`. -/
theorem general_practicalPairDeficit_quant_of_sol {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (ha_pos : ∀ i j : Fin N, 0 < ∑ k : Fin N, (a i k + a j k))
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N)
    (hinit : ∀ i j : Fin N,
      ensemblePairDeficit hN (fun _ ↦ z0) 0 <
        1 - (2 * ∑ k : Fin N, |a i k - a j k|) / (∑ k : Fin N, (a i k + a j k)))
    (κ₁ : ℝ) (φ z : ℝ → ℝ → ℝ → Ensemble d N)
    (hz : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      φ κ₀ τ 0 = z0 ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1) ∧
      IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ K₀ > 0, ∀ κ₀ : ℝ, K₀ ≤ κ₀ →
        ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀,
          limsup (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) atTop ≤ ε := by
  intro ε hε
  let L0 : ℝ := ensemblePairDeficit hN (fun _ ↦ z0) 0
  let p0 : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  let thresh : Fin N × Fin N → ℝ := fun p ↦
    1 - (2 * ∑ k : Fin N, |a p.1 k - a p.2 k|) / (∑ k : Fin N, (a p.1 k + a p.2 k))
  obtain ⟨pMin, -, hpMin⟩ := Finset.exists_mem_eq_inf'
    (⟨p0, Finset.mem_univ p0⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty) thresh
  let θ : ℝ := thresh pMin
  have hθ_le : ∀ p : Fin N × Fin N, θ ≤ thresh p := fun p ↦
    hpMin.symm.trans_le (Finset.inf'_le thresh (Finset.mem_univ p))
  let M : ℝ := (L0 + θ) / 2
  have hL0_lt_M : L0 < M := by dsimp [M]; linarith [hinit pMin.1 pMin.2]
  have hM_lt_θ : M < θ := by dsimp [M]; linarith [hinit pMin.1 pMin.2]
  have hM_pos : 0 < M := (ensemblePairDeficit_nonneg hN (fun _ ↦ z0) 0).trans_lt hL0_lt_M
  let ε' : ℝ := min ε ((θ - M) / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos (sub_pos.mpr hM_lt_θ))
  have hε'M_lt_θ : ε' + M < θ := by linarith [min_le_right ε ((θ - M) / 2)]
  let S : Fin N × Fin N → ℝ := fun p ↦ ∑ k : Fin N, (a p.1 k + a p.2 k)
  let Δ : Fin N × Fin N → ℝ := fun p ↦ ∑ k : Fin N, |a p.1 k - a p.2 k|
  have hS_pos : ∀ p : Fin N × Fin N, 0 < S p := fun p ↦ ha_pos p.1 p.2
  have hδ_pos : ∀ p : Fin N × Fin N, 0 < S p * (1 - (ε' + M)) - 2 * Δ p := fun p ↦ by
    have h1 : 2 * Δ p / S p < 1 - (ε' + M) := by linarith [hε'M_lt_θ.trans_le (hθ_le p)]
    rw [div_lt_iff₀ (hS_pos p)] at h1; linarith
  let r : Fin N × Fin N → ℝ := fun p ↦ ε' * (S p * (1 - (ε' + M)) - 2 * Δ p) / (N : ℝ)
  have hr_pos : ∀ p : Fin N × Fin N, 0 < r p := fun p ↦
    div_pos (mul_pos hε'_pos (hδ_pos p)) (Nat.cast_pos.mpr hN)
  let C0 : Fin N × Fin N → ℝ := fun p ↦
    omegaOpDiam Ω + (2 * |κ₁| / (N : ℝ)) * S p * (ε' + M)
  let reqK : Fin N × Fin N → ℝ := fun p ↦ (C0 p + 2) / r p
  let K₀ : ℝ := Finset.univ.sup' ⟨p0, Finset.mem_univ p0⟩ reqK + 1
  have hK₀_pos : 0 < K₀ := by
    have h0 : 0 ≤ reqK p0 := div_nonneg (add_nonneg (add_nonneg (omegaOpDiam_nonneg Ω)
      (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (abs_nonneg κ₁))
        (Nat.cast_nonneg N)) (hS_pos p0).le) (add_pos hε'_pos hM_pos).le)) zero_le_two)
      (hr_pos p0).le
    linarith [Finset.le_sup' reqK (Finset.mem_univ p0)]
  refine ⟨K₀, hK₀_pos, fun κ₀ hκ₀ ↦ ?_⟩
  have hκ₀_pos : 0 < κ₀ := hK₀_pos.trans_le hκ₀
  let C3 : ℝ := generalOpDelayConst κ₀ κ₁ a Ω
  have hC3_nn : 0 ≤ C3 := generalOpDelayConst_nonneg κ₀ κ₁ hN a Ω hκ₀_pos.le
  let B : Fin N × Fin N → ℝ := fun p ↦
    C3 * ((2 * κ₀ / (N : ℝ)) * S p * (ε' + M) +
      (κ₀ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (ε' + M) +
      (2 * κ₀ / (N : ℝ)) * Δ p +
      (2 / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (κ₀ + |κ₁|) +
      (2 * |κ₁| / (N : ℝ)) * S p)
  let Bmax : ℝ := Finset.univ.sup' ⟨p0, Finset.mem_univ p0⟩ B + 1
  have hBmax_pos : 0 < Bmax := by
    have hEM_nn : 0 ≤ ε' + M := (add_pos hε'_pos hM_pos).le
    have haa_nn : 0 ≤ a p0.1 p0.1 + a p0.2 p0.2 := add_nonneg (ha p0.1 p0.1) (ha p0.2 p0.2)
    have hΔ_nn : 0 ≤ Δ p0 := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    have h0 : 0 ≤ B p0 := mul_nonneg hC3_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hκ₀_pos.le) (Nat.cast_nonneg N))
        (hS_pos p0).le) hEM_nn)
      (mul_nonneg (mul_nonneg (div_nonneg hκ₀_pos.le (Nat.cast_nonneg N)) haa_nn) hEM_nn))
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hκ₀_pos.le) (Nat.cast_nonneg N)) hΔ_nn))
      (mul_nonneg (mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg N)) haa_nn)
        (add_nonneg hκ₀_pos.le (abs_nonneg κ₁))))
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (abs_nonneg κ₁)) (Nat.cast_nonneg N))
        (hS_pos p0).le))
    linarith [Finset.le_sup' B (Finset.mem_univ p0)]
  let τ₀ : ℝ := min ((M - L0) / (2 * C3 + 1)) (1 / Bmax)
  have hτ₀_pos : 0 < τ₀ :=
    lt_min (div_pos (sub_pos.mpr hL0_lt_M) (by linarith)) (div_pos zero_lt_one hBmax_pos)
  refine ⟨τ₀, hτ₀_pos, fun τ ⟨hτ_pos, hτ_lt⟩ ↦ ?_⟩
  obtain ⟨hφ0, hφ_norm, hz_sol⟩ := hz κ₀ τ hκ₀_pos hτ_pos
  have hz0_eq : z κ₀ τ 0 = z0 := by
    rw [((isGlobalLHSSol_iff κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ)).mp hz_sol).1 0
      ⟨neg_nonpos.mpr hτ_pos.le, le_rfl⟩, hφ0]
  have hL_tau_lt : ensemblePairDeficit hN (z κ₀ τ) τ < ε' + M := by
    have h1 := ensemblePairDeficit_apply_le_add κ₀ κ₁ hN a ha Ω hΩ (φ κ₀ τ) τ hτ_pos.le
      hκ₀_pos.le hφ_norm hz_sol
    rw [ensemblePairDeficit_zero_eq hN hz0_eq] at h1
    have hτ1 : τ < (M - L0) / (2 * C3 + 1) := hτ_lt.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ (by linarith)] at hτ1
    nlinarith [hτ_pos]
  have hcont_L : ContinuousOn (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) (Set.Ici (-τ)) :=
    continuousOn_ensemblePairDeficit hN
      (continuousOn_pi.mpr ((isGlobalLHSSol_iff κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ)).mp hz_sol).2.1)
  have hdini_L : ∀ t ≥ τ, ε' < ensemblePairDeficit hN (z κ₀ τ) t →
      ensemblePairDeficit hN (z κ₀ τ) t ≤ ε' + M →
      Real.upperRightDini (fun s ↦ ensemblePairDeficit hN (z κ₀ τ) s) t ≤ ((-1 : ℝ) : EReal) := by
    intro t ht hgt hle
    have hL_pos : 0 < ensemblePairDeficit hN (z κ₀ τ) t := hε'_pos.trans hgt
    refine (general_ensemblePairDeficit_upperRightDini_le κ₀ κ₁ hN a ha Ω hΩ (φ κ₀ τ) τ
      hτ_pos hκ₀_pos.le hφ_norm hz_sol ht).trans
      (EReal.coe_le_coe_iff.mpr (Finset.sup'_le _ _ fun p _ ↦ ?_))
    set x := ensemblePairDeficit hN (z κ₀ τ) t
    have hδ_le : S p * (1 - (ε' + M)) - 2 * Δ p ≤ S p * (1 - x) - 2 * Δ p :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith) (hS_pos p).le) _
    have hmain_neg : -(κ₀ / (N : ℝ)) * x * (S p * (1 - x) - 2 * Δ p) ≤ -κ₀ * r p := by
      have h1 : r p ≤ x * (S p * (1 - x) - 2 * Δ p) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul hgt.le hδ_le (hδ_pos p).le hL_pos.le)
          (Nat.cast_nonneg N)
      have h2 : κ₀ * r p ≤ (κ₀ / (N : ℝ)) * x * (S p * (1 - x) - 2 * Δ p) :=
        (mul_le_mul_of_nonneg_left h1 hκ₀_pos.le).trans_eq (by ring)
      linarith
    have hC0_le : omegaOpDiam Ω + (2 * |κ₁| / (N : ℝ)) * S p * x ≤ C0 p := by
      dsimp [C0]
      linarith [mul_le_mul_of_nonneg_left hle (mul_nonneg (div_nonneg (mul_nonneg zero_le_two
        (abs_nonneg κ₁)) (Nat.cast_nonneg N)) (hS_pos p).le)]
    have hκ0_dom : -κ₀ * r p + C0 p ≤ -2 := by
      have hreq' : (C0 p + 2) / r p ≤ κ₀ :=
        ((Finset.le_sup' reqK (Finset.mem_univ p)).trans (by linarith)).trans hκ₀
      rw [div_le_iff₀ (hr_pos p)] at hreq'; linarith
    have hB_le :
        τ * C3 * ((2 * κ₀ / (N : ℝ)) * S p * x +
          (κ₀ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * x +
          (2 * κ₀ / (N : ℝ)) * Δ p +
          (2 / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (κ₀ + |κ₁|) +
          (2 * |κ₁| / (N : ℝ)) * S p) ≤ 1 := by
      have hterm_le :
          (2 * κ₀ / (N : ℝ)) * S p * x +
            (κ₀ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * x +
            (2 * κ₀ / (N : ℝ)) * Δ p +
            (2 / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (κ₀ + |κ₁|) +
            (2 * |κ₁| / (N : ℝ)) * S p ≤
          (2 * κ₀ / (N : ℝ)) * S p * (ε' + M) +
            (κ₀ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (ε' + M) +
            (2 * κ₀ / (N : ℝ)) * Δ p +
            (2 / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (κ₀ + |κ₁|) +
            (2 * |κ₁| / (N : ℝ)) * S p := by
        have h1 := mul_le_mul_of_nonneg_left hle (mul_nonneg (div_nonneg (mul_nonneg zero_le_two
          hκ₀_pos.le) (Nat.cast_nonneg N)) (hS_pos p).le)
        have h2 := mul_le_mul_of_nonneg_left hle (mul_nonneg (div_nonneg hκ₀_pos.le
          (Nat.cast_nonneg N)) (add_nonneg (ha p.1 p.1) (ha p.2 p.2)))
        linarith
      have hτ2 : τ < 1 / Bmax := hτ_lt.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hBmax_pos] at hτ2
      calc τ * C3 * ((2 * κ₀ / (N : ℝ)) * S p * x +
            (κ₀ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * x +
            (2 * κ₀ / (N : ℝ)) * Δ p +
            (2 / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (κ₀ + |κ₁|) +
            (2 * |κ₁| / (N : ℝ)) * S p)
          = τ * (C3 * ((2 * κ₀ / (N : ℝ)) * S p * x +
              (κ₀ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * x +
              (2 * κ₀ / (N : ℝ)) * Δ p +
              (2 / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (κ₀ + |κ₁|) +
              (2 * |κ₁| / (N : ℝ)) * S p)) := by ring
        _ ≤ τ * B p := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hterm_le hC3_nn) hτ_pos.le
        _ ≤ τ * Bmax := mul_le_mul_of_nonneg_left
              ((Finset.le_sup' B (Finset.mem_univ p)).trans (by dsimp [Bmax]; linarith)) hτ_pos.le
        _ ≤ 1 := hτ2.le
    have hquad :
        (κ₀ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) * x ^ 2 +
        (-(κ₀ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) +
          (2 * κ₀ / (N : ℝ)) * (∑ k : Fin N, |a p.1 k - a p.2 k|) +
          (2 * C3 * κ₀ * τ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k)) +
          (C3 * κ₀ * τ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) +
          (2 * |κ₁| / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k))) * x +
        (omegaOpDiam Ω +
          (2 * C3 * κ₀ * τ / (N : ℝ)) * (∑ k : Fin N, |a p.1 k - a p.2 k|) +
          (2 * C3 * τ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (κ₀ + |κ₁|) +
          (2 * C3 * |κ₁| * τ / (N : ℝ)) * (∑ k : Fin N, (a p.1 k + a p.2 k))) =
        -(κ₀ / (N : ℝ)) * x * (S p * (1 - x) - 2 * Δ p) +
        (omegaOpDiam Ω + (2 * |κ₁| / (N : ℝ)) * S p * x) +
        τ * C3 * ((2 * κ₀ / (N : ℝ)) * S p * x +
          (κ₀ / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * x +
          (2 * κ₀ / (N : ℝ)) * Δ p +
          (2 / (N : ℝ)) * (a p.1 p.1 + a p.2 p.2) * (κ₀ + |κ₁|) +
          (2 * |κ₁| / (N : ℝ)) * S p) := by dsimp [S, Δ]; ring
    linarith
  exact (limsup_le_of_upperRightDini_le_neg hτ_pos hM_pos zero_lt_one hcont_L
    (fun t _ ↦ ensemblePairDeficit_nonneg hN (z κ₀ τ) t) hL_tau_lt hdini_L).trans
    (min_le_left _ _)

private lemma existsUnique_generalLHSSol_family {d N : ℕ}
    (a : Fin N → Fin N → ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N) (κ₁ : ℝ) (φ : ℝ → ℝ → ℝ → Ensemble d N)
    (hφ : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      ContinuousOn (φ κ₀ τ) (Set.Icc (-τ) 0) ∧
      φ κ₀ τ 0 = z0 ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1)) :
    ∃ z : ℝ → ℝ → ℝ → Ensemble d N,
      (∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
        IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ) ∧
        ∀ w : ℝ → Ensemble d N, IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ w →
          Set.EqOn w (z κ₀ τ) (Set.Ici (-τ))) ∧
      (∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
        φ κ₀ τ 0 = z0 ∧
        (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1) ∧
        IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ)) := by
  classical
  let z : ℝ → ℝ → ℝ → Ensemble d N := fun κ₀ τ ↦
    if h : 0 < κ₀ ∧ 0 < τ then
      (existsUnique_isGlobalLHSSol κ₀ κ₁ a Ω hΩ (φ κ₀ τ) h.2 (hφ κ₀ τ h.1 h.2).1).choose
    else fun _ ↦ z0
  have hz : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ) ∧
      ∀ w : ℝ → Ensemble d N, IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ w →
        Set.EqOn w (z κ₀ τ) (Set.Ici (-τ)) := fun κ₀ τ hκ₀ hτ ↦ by
    dsimp [z]; rw [dite_eq_left ⟨hκ₀, hτ⟩]
    exact (existsUnique_isGlobalLHSSol κ₀ κ₁ a Ω hΩ (φ κ₀ τ) hτ (hφ κ₀ τ hκ₀ hτ).1).choose_spec
  exact ⟨z, hz, fun κ₀ τ hκ₀ hτ ↦ ⟨(hφ κ₀ τ hκ₀ hτ).2.1, (hφ κ₀ τ hκ₀ hτ).2.2, (hz κ₀ τ hκ₀ hτ).1⟩⟩

/-- Quantitative practical synchronization under nonnegative interaction weights (`Theorem T4.2`),
unconditional in continuous unit-sphere initial data `φ`. -/
theorem general_practicalPairDeficit_quant {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (ha_pos : ∀ i j : Fin N, 0 < ∑ k : Fin N, (a i k + a j k))
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N)
    (hinit : ∀ i j : Fin N,
      ensemblePairDeficit hN (fun _ ↦ z0) 0 <
        1 - (2 * ∑ k : Fin N, |a i k - a j k|) / (∑ k : Fin N, (a i k + a j k)))
    (κ₁ : ℝ) (φ : ℝ → ℝ → ℝ → Ensemble d N)
    (hφ : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      ContinuousOn (φ κ₀ τ) (Set.Icc (-τ) 0) ∧
      φ κ₀ τ 0 = z0 ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1)) :
    ∃ z : ℝ → ℝ → ℝ → Ensemble d N,
      (∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
        IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ) ∧
        ∀ w : ℝ → Ensemble d N, IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ w →
          Set.EqOn w (z κ₀ τ) (Set.Ici (-τ))) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ K₀ > 0, ∀ κ₀ : ℝ, K₀ ≤ κ₀ →
          ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀,
            limsup (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) atTop ≤ ε := by
  obtain ⟨z, hz, hz_sol⟩ := existsUnique_generalLHSSol_family a Ω hΩ z0 κ₁ φ hφ
  exact ⟨z, hz, general_practicalPairDeficit_quant_of_sol hN a ha ha_pos Ω hΩ z0 hinit κ₁ φ z
    hz_sol⟩

private lemma ensemblePairDeficit_le_two_of_unit {d N : ℕ} (hN : 0 < N)
    {z : ℝ → Ensemble d N} {t : ℝ} (hz : ∀ j : Fin N, ‖z t j‖ = 1) :
    ensemblePairDeficit hN z t ≤ 2 := by
  refine ensemblePairDeficit_le hN fun i j ↦ ?_
  rw [pairDeficit_def]
  calc ‖(1 : ℂ) - inner ℂ (z t i) (z t j)‖
      ≤ ‖(1 : ℂ)‖ + ‖inner ℂ (z t i) (z t j)‖ := norm_sub_le _ _
    _ ≤ 1 + ‖z t i‖ * ‖z t j‖ :=
        add_le_add (by simp) ((norm_inner_le_norm _ _).trans (by rw [hz i, hz j, mul_one]))
    _ = 2 := by rw [hz i, hz j]; norm_num

private lemma ensembleDiam_le_two_of_unit {d N : ℕ} (hN : 0 < N)
    {z : ℝ → Ensemble d N} {t : ℝ} (hz : ∀ j : Fin N, ‖z t j‖ = 1) :
    ensembleDiam hN (z t) ≤ 2 :=
  ensembleDiam_le hN fun i j ↦ (norm_sub_le (z t i) (z t j)).trans (by rw [hz i, hz j]; norm_num)

/-- Nonnegativity and `≤ 2` upper bound on
`Filter.limsup (fun t ↦ ensemblePairDeficit hN z t) atTop` for unit-norm trajectories. -/
lemma limsup_pairDeficit_bounds {d N : ℕ} (hN : 0 < N)
    {z : ℝ → Ensemble d N} {a : ℝ} (hz : ∀ t ≥ a, ∀ j : Fin N, ‖z t j‖ = 1) :
    0 ≤ limsup (fun t ↦ ensemblePairDeficit hN z t) atTop ∧
      limsup (fun t ↦ ensemblePairDeficit hN z t) atTop ≤ 2 := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ensemblePairDeficit hN z t) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      (eventually_atTop.mpr ⟨0, fun t _ ↦ ensemblePairDeficit_nonneg hN z t⟩)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ensemblePairDeficit hN z t) :=
    ⟨2, Filter.eventually_map.mpr (eventually_atTop.mpr ⟨a, fun t ht ↦
      ensemblePairDeficit_le_two_of_unit hN (hz t ht)⟩)⟩
  exact ⟨Filter.le_limsup_of_frequently_le
    (eventually_atTop.mpr ⟨0, fun t _ ↦ ensemblePairDeficit_nonneg hN z t⟩).frequently hbdd,
    Filter.limsup_le_of_le hcobdd
      (eventually_atTop.mpr ⟨a, fun t ht ↦ ensemblePairDeficit_le_two_of_unit hN (hz t ht)⟩)⟩

/-- Nonnegativity and `√(2 * limsup ensemblePairDeficit)` bound on
`Filter.limsup (fun t ↦ ensembleDiam hN (z t)) atTop` for unit-norm trajectories. -/
lemma limsup_diam_bounds {d N : ℕ} (hN : 0 < N)
    {z : ℝ → Ensemble d N} {a : ℝ} (hz : ∀ t ≥ a, ∀ j : Fin N, ‖z t j‖ = 1) :
    0 ≤ limsup (fun t ↦ ensembleDiam hN (z t)) atTop ∧
      limsup (fun t ↦ ensembleDiam hN (z t)) atTop ≤
        Real.sqrt (2 * limsup (fun t ↦ ensemblePairDeficit hN z t) atTop) := by
  have hbdd_f : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ensemblePairDeficit hN z t) :=
    ⟨2, Filter.eventually_map.mpr (eventually_atTop.mpr ⟨a, fun t ht ↦
      ensemblePairDeficit_le_two_of_unit hN (hz t ht)⟩)⟩
  exact limsup_le_sqrt_two_mul hbdd_f
    (eventually_atTop.mpr ⟨0, fun t _ ↦ ensembleDiam_nonneg hN (z t)⟩)
    (eventually_atTop.mpr ⟨a, fun t ht ↦
      ensembleDiam_le_sqrt_two_mul_ensemblePairDeficit hN (hz t ht)⟩)

/-- Solution-conditioned quantitative practical aggregation under nonnegative interaction weights:
for every `ε > 0` there exists `K₀ > 0` such that for all `κ₀ ≥ K₀` there exists `τ₀ > 0` with
`limsup_{t → ∞} ensembleDiam hN (z κ₀ τ t) ≤ ε` for all `τ ∈ (0, τ₀)`. -/
theorem general_practicalAggregation_quant_of_sol {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (ha_pos : ∀ i j : Fin N, 0 < ∑ k : Fin N, (a i k + a j k))
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N)
    (hinit : ∀ i j : Fin N,
      ensemblePairDeficit hN (fun _ ↦ z0) 0 <
        1 - (2 * ∑ k : Fin N, |a i k - a j k|) / (∑ k : Fin N, (a i k + a j k)))
    (κ₁ : ℝ) (φ z : ℝ → ℝ → ℝ → Ensemble d N)
    (hz : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      φ κ₀ τ 0 = z0 ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1) ∧
      IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ K₀ > 0, ∀ κ₀ : ℝ, K₀ ≤ κ₀ →
        ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀,
          limsup (fun t ↦ ensembleDiam hN (z κ₀ τ t)) atTop ≤ ε := by
  intro ε hε
  obtain ⟨K₀, hK₀, hquant⟩ := general_practicalPairDeficit_quant_of_sol hN a ha ha_pos Ω hΩ z0
    hinit κ₁ φ z hz (ε ^ 2 / 2) (by positivity)
  refine ⟨K₀, hK₀, fun κ₀ hκ₀ ↦ ?_⟩
  obtain ⟨τ₀, hτ₀, htau⟩ := hquant κ₀ hκ₀
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  obtain ⟨-, hφ_norm, hz_sol⟩ := hz κ₀ τ (hK₀.trans_le hκ₀) hτ.1
  have hdiam := (limsup_diam_bounds hN fun t ht j ↦
    norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ (φ κ₀ τ) τ hτ.1.le hφ_norm hz_sol j t ht).2
  calc limsup (fun t ↦ ensembleDiam hN (z κ₀ τ t)) atTop
      ≤ Real.sqrt (2 * limsup (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) atTop) := hdiam
    _ ≤ Real.sqrt (2 * (ε ^ 2 / 2)) := Real.sqrt_le_sqrt (by linarith [htau τ hτ])
    _ = ε := by rw [show 2 * (ε ^ 2 / 2) = ε ^ 2 by ring, Real.sqrt_sq hε.le]

/-- Quantitative practical aggregation under nonnegative interaction weights (`Theorem T4.2`),
unconditional in continuous unit-sphere initial data `φ`. -/
theorem general_practicalAggregation_quant {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (ha_pos : ∀ i j : Fin N, 0 < ∑ k : Fin N, (a i k + a j k))
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N)
    (hinit : ∀ i j : Fin N,
      ensemblePairDeficit hN (fun _ ↦ z0) 0 <
        1 - (2 * ∑ k : Fin N, |a i k - a j k|) / (∑ k : Fin N, (a i k + a j k)))
    (κ₁ : ℝ) (φ : ℝ → ℝ → ℝ → Ensemble d N)
    (hφ : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      ContinuousOn (φ κ₀ τ) (Set.Icc (-τ) 0) ∧
      φ κ₀ τ 0 = z0 ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1)) :
    ∃ z : ℝ → ℝ → ℝ → Ensemble d N,
      (∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
        IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ) ∧
        ∀ w : ℝ → Ensemble d N, IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ w →
          Set.EqOn w (z κ₀ τ) (Set.Ici (-τ))) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ K₀ > 0, ∀ κ₀ : ℝ, K₀ ≤ κ₀ →
          ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀,
            limsup (fun t ↦ ensembleDiam hN (z κ₀ τ t)) atTop ≤ ε := by
  obtain ⟨z, hz, hz_sol⟩ := existsUnique_generalLHSSol_family a Ω hΩ z0 κ₁ φ hφ
  exact ⟨z, hz, general_practicalAggregation_quant_of_sol hN a ha ha_pos Ω hΩ z0 hinit κ₁ φ z
    hz_sol⟩

/-- Solution-conditioned iterated-limit practical synchronization under nonnegative interaction
weights: `lim_{κ₀ → ∞} limsup_{τ → 0⁺} limsup_{t → ∞} ensemblePairDeficit hN (z κ₀ τ) t = 0`. -/
theorem general_practicalPairDeficit_of_sol {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (ha_pos : ∀ i j : Fin N, 0 < ∑ k : Fin N, (a i k + a j k))
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N)
    (hinit : ∀ i j : Fin N,
      ensemblePairDeficit hN (fun _ ↦ z0) 0 <
        1 - (2 * ∑ k : Fin N, |a i k - a j k|) / (∑ k : Fin N, (a i k + a j k)))
    (κ₁ : ℝ) (φ z : ℝ → ℝ → ℝ → Ensemble d N)
    (hz : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      φ κ₀ τ 0 = z0 ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1) ∧
      IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ)) :
    Tendsto
      (fun κ₀ ↦ limsup (fun τ ↦ limsup (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) atTop) (𝓝[>] 0))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀, hquant⟩ := general_practicalPairDeficit_quant_of_sol hN a ha ha_pos Ω hΩ z0
    hinit κ₁ φ z hz (ε / 2) (half_pos hε)
  refine ⟨K₀, fun κ₀ hκ₀ ↦ ?_⟩
  have hκ₀_pos : 0 < κ₀ := hK₀.trans_le hκ₀
  obtain ⟨τ₀, hτ₀, htau⟩ := hquant κ₀ hκ₀
  have hinner_nn : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      0 ≤ limsup (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) atTop := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    obtain ⟨-, hφ_norm, hz_sol⟩ := hz κ₀ τ hκ₀_pos hτ
    exact (limsup_pairDeficit_bounds hN fun t ht j ↦
      norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ (φ κ₀ τ) τ hτ.le hφ_norm hz_sol j t ht).1
  have hinner_bdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun τ ↦ limsup (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) atTop) :=
    ⟨ε / 2, Filter.eventually_map.mpr (eventually_of_mem (Ioo_mem_nhdsGT hτ₀) htau)⟩
  have hsup_le := Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ)) hinner_nn)
    (eventually_of_mem (Ioo_mem_nhdsGT hτ₀) htau)
  have hsup_nn := Filter.le_limsup_of_frequently_le hinner_nn.frequently hinner_bdd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

/-- Iterated-limit practical synchronization under nonnegative interaction weights (`Theorem T4.2`),
unconditional in continuous unit-sphere initial data `φ`. -/
theorem general_practicalPairDeficit {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (ha_pos : ∀ i j : Fin N, 0 < ∑ k : Fin N, (a i k + a j k))
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N)
    (hinit : ∀ i j : Fin N,
      ensemblePairDeficit hN (fun _ ↦ z0) 0 <
        1 - (2 * ∑ k : Fin N, |a i k - a j k|) / (∑ k : Fin N, (a i k + a j k)))
    (κ₁ : ℝ) (φ : ℝ → ℝ → ℝ → Ensemble d N)
    (hφ : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      ContinuousOn (φ κ₀ τ) (Set.Icc (-τ) 0) ∧
      φ κ₀ τ 0 = z0 ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1)) :
    ∃ z : ℝ → ℝ → ℝ → Ensemble d N,
      (∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
        IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ) ∧
        ∀ w : ℝ → Ensemble d N, IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ w →
          Set.EqOn w (z κ₀ τ) (Set.Ici (-τ))) ∧
      Tendsto
        (fun κ₀ ↦ limsup (fun τ ↦ limsup (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) atTop)
          (𝓝[>] 0))
        atTop (𝓝 0) := by
  obtain ⟨z, hz, hz_sol⟩ := existsUnique_generalLHSSol_family a Ω hΩ z0 κ₁ φ hφ
  exact ⟨z, hz, general_practicalPairDeficit_of_sol hN a ha ha_pos Ω hΩ z0 hinit κ₁ φ z hz_sol⟩

/-- Solution-conditioned iterated-limit practical aggregation under nonnegative interaction
weights: `lim_{κ₀ → ∞} limsup_{τ → 0⁺} limsup_{t → ∞} ensembleDiam hN (z κ₀ τ t) = 0`. -/
theorem general_practicalAggregation_of_sol {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (ha_pos : ∀ i j : Fin N, 0 < ∑ k : Fin N, (a i k + a j k))
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N)
    (hinit : ∀ i j : Fin N,
      ensemblePairDeficit hN (fun _ ↦ z0) 0 <
        1 - (2 * ∑ k : Fin N, |a i k - a j k|) / (∑ k : Fin N, (a i k + a j k)))
    (κ₁ : ℝ) (φ z : ℝ → ℝ → ℝ → Ensemble d N)
    (hz : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      φ κ₀ τ 0 = z0 ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1) ∧
      IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ)) :
    Tendsto
      (fun κ₀ ↦ limsup (fun τ ↦ limsup (fun t ↦ ensembleDiam hN (z κ₀ τ t)) atTop) (𝓝[>] 0))
      atTop (𝓝 0) := by
  have hL_tend := general_practicalPairDeficit_of_sol hN a ha ha_pos Ω hΩ z0 hinit κ₁ φ z hz
  have hsqrt_tend : Tendsto (fun κ₀ ↦ Real.sqrt (2 *
      limsup (fun τ ↦ limsup (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) atTop) (𝓝[>] 0)))
      atTop (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ Real.sqrt (2 * r)) :=
      (continuous_const.mul continuous_id).sqrt
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using (hcont.tendsto 0).comp hL_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun κ₀ (hκ₀ : 1 ≤ κ₀) ↦ ?_⟩
    have hκ₀_pos : 0 < κ₀ := by linarith
    have hnn : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        0 ≤ limsup (fun t ↦ ensembleDiam hN (z κ₀ τ t)) atTop := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      obtain ⟨-, hφ_norm, hz_sol⟩ := hz κ₀ τ hκ₀_pos hτ
      exact (limsup_diam_bounds hN fun t ht j ↦
        norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ (φ κ₀ τ) τ hτ.le hφ_norm hz_sol j t ht).1
    have hbdd_tau : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
        (fun τ ↦ limsup (fun t ↦ ensembleDiam hN (z κ₀ τ t)) atTop) := by
      refine ⟨2, Filter.eventually_map.mpr ?_⟩
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      obtain ⟨-, hφ_norm, hz_sol⟩ := hz κ₀ τ hκ₀_pos hτ
      exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le atTop
        (eventually_atTop.mpr ⟨0, fun t _ ↦ ensembleDiam_nonneg hN (z κ₀ τ t)⟩))
        (eventually_atTop.mpr ⟨0, fun t ht ↦ ensembleDiam_le_two_of_unit hN fun j ↦
          norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ (φ κ₀ τ) τ hτ.le hφ_norm hz_sol j t ht⟩)
    exact Filter.le_limsup_of_frequently_le hnn.frequently hbdd_tau
  · refine eventually_atTop.mpr ⟨1, fun κ₀ (hκ₀ : 1 ≤ κ₀) ↦ ?_⟩
    have hκ₀_pos : 0 < κ₀ := by linarith
    have hf_bdd : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        limsup (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) atTop ≤ 2 := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      obtain ⟨-, hφ_norm, hz_sol⟩ := hz κ₀ τ hκ₀_pos hτ
      exact (limsup_pairDeficit_bounds hN fun t ht j ↦
        norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ (φ κ₀ τ) τ hτ.le hφ_norm hz_sol j t ht).2
    have hg_nn : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        0 ≤ limsup (fun t ↦ ensembleDiam hN (z κ₀ τ t)) atTop := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      obtain ⟨-, hφ_norm, hz_sol⟩ := hz κ₀ τ hκ₀_pos hτ
      exact (limsup_diam_bounds hN fun t ht j ↦
        norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ (φ κ₀ τ) τ hτ.le hφ_norm hz_sol j t ht).1
    have hle_tau : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        limsup (fun t ↦ ensembleDiam hN (z κ₀ τ t)) atTop ≤
          Real.sqrt (2 * limsup (fun t ↦ ensemblePairDeficit hN (z κ₀ τ) t) atTop) := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      obtain ⟨-, hφ_norm, hz_sol⟩ := hz κ₀ τ hκ₀_pos hτ
      exact (limsup_diam_bounds hN fun t ht j ↦
        norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a Ω hΩ (φ κ₀ τ) τ hτ.le hφ_norm hz_sol j t ht).2
    exact (limsup_le_sqrt_two_mul ⟨2, Filter.eventually_map.mpr hf_bdd⟩ hg_nn hle_tau).2

/-- Iterated-limit practical aggregation under nonnegative interaction weights (`Theorem T4.2`),
unconditional in continuous unit-sphere initial data `φ`. -/
theorem general_practicalAggregation {d N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) (ha : ∀ i j : Fin N, 0 ≤ a i j)
    (ha_pos : ∀ i j : Fin N, 0 < ∑ k : Fin N, (a i k + a j k))
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z0 : Ensemble d N)
    (hinit : ∀ i j : Fin N,
      ensemblePairDeficit hN (fun _ ↦ z0) 0 <
        1 - (2 * ∑ k : Fin N, |a i k - a j k|) / (∑ k : Fin N, (a i k + a j k)))
    (κ₁ : ℝ) (φ : ℝ → ℝ → ℝ → Ensemble d N)
    (hφ : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      ContinuousOn (φ κ₀ τ) (Set.Icc (-τ) 0) ∧
      φ κ₀ τ 0 = z0 ∧
      (∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ κ₀ τ t j‖ = 1)) :
    ∃ z : ℝ → ℝ → ℝ → Ensemble d N,
      (∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
        IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ (z κ₀ τ) ∧
        ∀ w : ℝ → Ensemble d N, IsGlobalLHSSol κ₀ κ₁ a Ω (φ κ₀ τ) τ w →
          Set.EqOn w (z κ₀ τ) (Set.Ici (-τ))) ∧
      Tendsto
        (fun κ₀ ↦ limsup (fun τ ↦ limsup (fun t ↦ ensembleDiam hN (z κ₀ τ t)) atTop) (𝓝[>] 0))
        atTop (𝓝 0) := by
  obtain ⟨z, hz, hz_sol⟩ := existsUnique_generalLHSSol_family a Ω hΩ z0 κ₁ φ hφ
  exact ⟨z, hz, general_practicalAggregation_of_sol hN a ha ha_pos Ω hΩ z0 hinit κ₁ φ z hz_sol⟩

end Papers.arxiv_2101_03451

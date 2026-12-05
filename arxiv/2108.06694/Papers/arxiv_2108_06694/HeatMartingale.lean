module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mania and R. Tevzadze, "Martingale
   Transformations of Brownian Motion with Application to Functional Equations",
   arXiv:2108.06694v1, https://arxiv.org/abs/2108.06694. Original paper copyright (c) 2021
   M. Mania and R. Tevzadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Papers.arxiv_2108_06694.HeatPolynomial

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Moments.SampleMean
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeIntegral

/-!
# Brownian Martingales and Predictable Quadratic Variation of Backward Heat Polynomials

This module proves integrability, centered martingale structure, predictable quadratic variation,
and parabolic quadratic-variation growth monotonicity for backward heat polynomials evaluated along
filtered Brownian motion `W`, supporting Section 4 of M. Mania and R. Tevzadze,
*Martingale Transformations of Brownian Motion with Application to Functional Equations*
(`arXiv:2108.06694v1`):

1. **Spatial derivative bounds and parabolic monotonicity**: bounds on `|∂_x H_k(t, x)|` and
   `((∂_x Q)(t, x))^2 ≤ C (1 + t + x^2)^{n - 1}` for any backward heat polynomial `Q` of degree at
   most `n ≥ 1`, together with pathwise antitone differences
   `t ↦ itoQuadVar (fun s ω' ↦ deriv (Q s) (W s ω')) t ω - C ∫_0^t (1 + s + W_s^2)^{n-1} ds`.
2. **Itô representation of space-time Hermite and heat polynomials**: the stochastic-integral
   identity `H_{k+1}(t, W_t) = ∫_0^t (k + 1) H_k(s, W_s) dW_s` and its linear extension to
   `Q(t, W_t) - E[Q(t, W_t)] = ∫_0^t (∂_x Q)(s, W_s) dW_s` up to indistinguishability.
3. **Brownian martingale and predictable quadratic variation theorems**:
   `Papers.«arxiv-2108.06694».exists_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE`,
   `Papers.«arxiv-2108.06694».martingale_and_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE`,
   and
   `Papers.«arxiv-2108.06694».martingale_and_isPredictableQuadVar_of_continuous`.

## Main declarations

* `Papers.«arxiv-2108.06694».exists_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE`,
  `Papers.«arxiv-2108.06694».martingale_and_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE`,
  `Papers.«arxiv-2108.06694».martingale_and_isPredictableQuadVar_of_continuous`.

## Source correspondence

* Section 4 (Theorem 5, Eq. (45); Corollary 2, Eq. (47); Remark 4):
  `Papers.«arxiv-2108.06694».exists_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE`,
  `Papers.«arxiv-2108.06694».martingale_and_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE`,
  `Papers.«arxiv-2108.06694».martingale_and_isPredictableQuadVar_of_continuous`.

## Formalization notes

See `Papers/arxiv-2108.06694/HeatPolynomial.lean` for the Remark 4 degree convention note.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory
open Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2108_06694


/-! ### 1. Spatial derivative growth bounds and pathwise parabolic monotonicity -/

section ParabolicBounds

private lemma abs_deriv_scaledHermite_le_pow (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0) (x : ℝ),
      |deriv (scaledHermite k (t : ℝ)) x| ≤ C * (1 + (t : ℝ) + x ^ 2) ^ ((k - 1 : ℕ) / 2 : ℝ) := by
  rcases k with _ | m
  · refine ⟨0, le_rfl, fun t x ↦ ?_⟩
    have h0 : deriv (scaledHermite 0 (t : ℝ)) = 0 := by
      have heq : scaledHermite 0 (t : ℝ) = fun _ ↦ 1 := funext (scaledHermite_zero (t : ℝ))
      ext y; rw [heq, deriv_const]; rfl
    rw [h0, Pi.zero_apply, abs_zero, zero_mul]
  · have hderiv (t : ℝ≥0) : deriv (scaledHermite (m + 1) (t : ℝ)) =
        fun x ↦ ((m + 1 : ℕ) : ℝ) * scaledHermite m (t : ℝ) x :=
      funext (deriv_scaledHermite_right m (t : ℝ))
    let coeffSum : ℝ := ∑ r ∈ Finset.range (m / 2 + 1),
      |(-1 : ℝ) ^ r * (m ! : ℝ) / ((r ! : ℝ) * ((m - 2 * r)! : ℝ) * 2 ^ r)|
    refine ⟨((m + 1 : ℕ) : ℝ) * coeffSum, by positivity, fun t x ↦ ?_⟩
    rw [hderiv t]
    dsimp only
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)),
      scaledHermite_eq_sum_factorial]
    have hsum_bd :
        |∑ r ∈ Finset.range (m / 2 + 1),
            ((-1 : ℝ) ^ r * (m ! : ℝ) / ((r ! : ℝ) * ((m - 2 * r)! : ℝ) * 2 ^ r)) *
              (t : ℝ) ^ r * x ^ (m - 2 * r)| ≤
          coeffSum * (1 + (t : ℝ) + x ^ 2) ^ ((m : ℝ) / 2) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      rw [Finset.mem_range] at hr
      have h2r : 2 * r ≤ m := by omega
      have ht_le : (t : ℝ) ≤ 1 + (t : ℝ) + x ^ 2 := by linarith [sq_nonneg x]
      have hx2_le : x ^ 2 ≤ 1 + (t : ℝ) + x ^ 2 := by linarith [t.coe_nonneg]
      have ht_r : (t : ℝ) ^ r ≤ (1 + (t : ℝ) + x ^ 2) ^ (r : ℝ) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_left₀ t.coe_nonneg ht_le r
      have hx_r : |x| ^ (m - 2 * r) ≤ (1 + (t : ℝ) + x ^ 2) ^ (((m - 2 * r : ℕ) : ℝ) / 2) := by
        have heq_abs : |x| ^ (m - 2 * r) = (x ^ 2) ^ (((m - 2 * r : ℕ) : ℝ) / 2) := by
          have h1 : x ^ 2 = |x| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
          rw [h1, ← Real.rpow_mul (abs_nonneg x), ← Real.rpow_natCast |x| (m - 2 * r)]
          congr 1; ring
        rw [heq_abs]
        exact Real.rpow_le_rpow (sq_nonneg x) hx2_le (by positivity)
      have hprod_pow :
          (1 + (t : ℝ) + x ^ 2) ^ (r : ℝ) *
              (1 + (t : ℝ) + x ^ 2) ^ (((m - 2 * r : ℕ) : ℝ) / 2) =
            (1 + (t : ℝ) + x ^ 2) ^ ((m : ℝ) / 2) := by
        rw [← Real.rpow_add (by linarith [t.coe_nonneg, sq_nonneg x])]
        congr 1
        have hcast : (2 : ℝ) * r + ((m - 2 * r : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast (show 2 * r + (m - 2 * r) = m by omega)
        linarith
      have hterm_abs :
          |((-1 : ℝ) ^ r * (m ! : ℝ) / ((r ! : ℝ) * ((m - 2 * r)! : ℝ) * 2 ^ r)) *
              (t : ℝ) ^ r * x ^ (m - 2 * r)| =
            |(-1 : ℝ) ^ r * (m ! : ℝ) / ((r ! : ℝ) * ((m - 2 * r)! : ℝ) * 2 ^ r)| *
              ((t : ℝ) ^ r * |x| ^ (m - 2 * r)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg t.coe_nonneg r), abs_pow]; ring
      rw [hterm_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc (t : ℝ) ^ r * |x| ^ (m - 2 * r)
          ≤ (1 + (t : ℝ) + x ^ 2) ^ (r : ℝ) *
              (1 + (t : ℝ) + x ^ 2) ^ (((m - 2 * r : ℕ) : ℝ) / 2) :=
            mul_le_mul ht_r hx_r (pow_nonneg (abs_nonneg x) _) (by positivity)
        _ = (1 + (t : ℝ) + x ^ 2) ^ ((m : ℝ) / 2) := hprod_pow
    rw [Nat.add_sub_cancel]
    calc ((m + 1 : ℕ) : ℝ) * _
        ≤ ((m + 1 : ℕ) : ℝ) * (coeffSum * (1 + (t : ℝ) + x ^ 2) ^ ((m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * coeffSum * (1 + (t : ℝ) + x ^ 2) ^ ((m : ℝ) / 2) := by ring

private lemma deriv_heatPoly_eq_sum {n : ℕ} {Q : ℝ → ℝ → ℝ} {coeff : Fin (n + 1) → ℝ}
    (hcoeff : ∀ t x : ℝ, Q t x = ∑ k : Fin (n + 1), coeff k * scaledHermite k t x)
    (t x : ℝ) :
    deriv (Q t) x = ∑ k : Fin (n + 1), coeff k *
      match (k : ℕ) with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : ℝ) * scaledHermite m t x := by
  have hQt : Q t = fun y ↦ ∑ k : Fin (n + 1), coeff k * scaledHermite k t y := funext (hcoeff t)
  rw [hQt]
  have hdiff (k : Fin (n + 1)) : DifferentiableAt ℝ (fun y ↦ coeff k * scaledHermite k t y) x :=
    (contDiff_const.mul ((contDiff_scaledHermite k).comp
      (contDiff_const.prodMk contDiff_id))).differentiable (by simp) x
  have hsum_d := HasDerivAt.sum (u := Finset.univ)
    (A := fun (k : Fin (n + 1)) (y : ℝ) ↦ coeff k * scaledHermite k t y)
    fun k _ ↦ (hdiff k).hasDerivAt
  have hfun : (∑ k : Fin (n + 1), fun y ↦ coeff k * scaledHermite k t y) =
      fun y ↦ ∑ k : Fin (n + 1), coeff k * scaledHermite k t y := by ext y; simp
  rw [← hfun, hsum_d.deriv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deriv_const_mul_field (coeff k)]
  cases hk : (k : ℕ) with
  | zero =>
    have h0 : scaledHermite 0 t = fun _ ↦ 1 := funext (scaledHermite_zero t)
    simp [h0]
  | succ m => rw [deriv_scaledHermite_right m t x]

private lemma sq_deriv_le_of_isHeatPolynomialOfDegreeLE {n : ℕ} (hn : 1 ≤ n)
    {Q : ℝ → ℝ → ℝ} (hQ : IsHeatPolynomialOfDegreeLE n Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ≥0) (x : ℝ),
      (deriv (Q (t : ℝ)) x) ^ 2 ≤ C * (1 + (t : ℝ) + x ^ 2) ^ (n - 1) := by
  obtain ⟨coeff, hcoeff⟩ := (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n Q).mp hQ
  choose Ck hCk_nn hCk using fun k : Fin (n + 1) ↦ abs_deriv_scaledHermite_le_pow (k : ℕ)
  let M : ℝ := ∑ k : Fin (n + 1), |coeff k| * Ck k
  refine ⟨M ^ 2 + 1, by positivity, fun t x ↦ ?_⟩
  have hbase : 1 ≤ 1 + (t : ℝ) + x ^ 2 := by linarith [t.coe_nonneg, sq_nonneg x]
  have habs_le : |deriv (Q (t : ℝ)) x| ≤ M * (1 + (t : ℝ) + x ^ 2) ^ (((n - 1 : ℕ) : ℝ) / 2) := by
    rw [deriv_heatPoly_eq_sum hcoeff (t : ℝ) x]
    dsimp [M]
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hk_bd :
        |(match (k : ℕ) with
          | 0 => (0 : ℝ)
          | m + 1 => ((m + 1 : ℕ) : ℝ) * scaledHermite m (t : ℝ) x)| =
        |deriv (scaledHermite (k : ℕ) (t : ℝ)) x| := by
      cases hk : (k : ℕ) with
      | zero =>
        have h0 : scaledHermite 0 (t : ℝ) = fun _ ↦ 1 := funext (scaledHermite_zero (t : ℝ))
        simp [h0]
      | succ m => rw [deriv_scaledHermite_right m (t : ℝ) x]
    rw [hk_bd]
    have hpow_le : (1 + (t : ℝ) + x ^ 2) ^ ((((k : ℕ) - 1 : ℕ) : ℝ) / 2) ≤
        (1 + (t : ℝ) + x ^ 2) ^ (((n - 1 : ℕ) : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le hbase ?_
      have hk_le : (k : ℕ) - 1 ≤ n - 1 := by omega
      have hcast : (((k : ℕ) - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk_le
      linarith
    exact (hCk k t x).trans (mul_le_mul_of_nonneg_left hpow_le (hCk_nn k))
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hCk_nn k)
  have hsq : (deriv (Q (t : ℝ)) x) ^ 2 ≤
      M ^ 2 * ((1 + (t : ℝ) + x ^ 2) ^ (((n - 1 : ℕ) : ℝ) / 2)) ^ 2 := by
    rw [← sq_abs (deriv (Q (t : ℝ)) x), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hpow2 : ((1 + (t : ℝ) + x ^ 2) ^ (((n - 1 : ℕ) : ℝ) / 2)) ^ 2 =
      (1 + (t : ℝ) + x ^ 2) ^ (n - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by linarith),
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  rw [hpow2] at hsq
  have hpow_nn : 0 ≤ (1 + (t : ℝ) + x ^ 2) ^ (n - 1) := pow_nonneg (by linarith) _
  exact hsq.trans (mul_le_mul_of_nonneg_right (by linarith) hpow_nn)

private lemma continuous_deriv_heatPoly_comp {n : ℕ} {Q : ℝ → ℝ → ℝ}
    (hQ : IsHeatPolynomialOfDegreeLE n Q) {W : ℝ → ℝ} (hW : Continuous W) :
    Continuous (fun t : ℝ ↦ deriv (Q t) (W t)) := by
  obtain ⟨coeff, hcoeff⟩ := (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n Q).mp hQ
  have hderiv_eq : (fun t : ℝ ↦ deriv (Q t) (W t)) =
      fun t : ℝ ↦ ∑ k : Fin (n + 1), coeff k *
        match (k : ℕ) with
        | 0 => 0
        | m + 1 => ((m + 1 : ℕ) : ℝ) * scaledHermite m t (W t) := by
    ext t; exact deriv_heatPoly_eq_sum hcoeff t (W t)
  rw [hderiv_eq]
  have hsum_cont : ∀ s : Finset (Fin (n + 1)),
      Continuous (fun t : ℝ ↦ ∑ k ∈ s, coeff k *
        match (k : ℕ) with
        | 0 => 0
        | m + 1 => ((m + 1 : ℕ) : ℝ) * scaledHermite m t (W t)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine (continuous_const.mul ?_).add ih
      cases (a : ℕ) with
      | zero => exact continuous_const
      | succ m =>
        exact continuous_const.mul
          ((contDiff_scaledHermite m).continuous.comp (continuous_id.prodMk hW))
  exact hsum_cont Finset.univ

private lemma antitone_itoQuadVar_sub_of_le {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : IsHeatPolynomialOfDegreeLE n Q) {C : ℝ}
    (hbd : ∀ (t : ℝ≥0) (x : ℝ), (deriv (Q (t : ℝ)) x) ^ 2 ≤ C * (1 + (t : ℝ) + x ^ 2) ^ (n - 1))
    {ω : Ω} (hcont : Continuous (fun t ↦ W t ω)) :
    Antitone (fun t : ℝ≥0 ↦ itoQuadVar (fun s ω' ↦ deriv (Q (s : ℝ)) (W s ω')) t ω -
      C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume) := by
  intro s t hst
  have hcont_ext : Continuous (fun r : ℝ ↦ W r.toNNReal ω) := hcont.comp continuous_real_toNNReal
  have hQ_cont : Continuous (fun r : ℝ≥0 ↦ deriv (Q (r : ℝ)) (W r ω)) := by
    have heq : (fun r : ℝ≥0 ↦ deriv (Q (r : ℝ)) (W r ω)) =
        (fun r : ℝ ↦ deriv (Q r) (W r.toNNReal ω)) ∘ ((↑) : ℝ≥0 → ℝ) := by ext r; simp
    rw [heq]; exact (continuous_deriv_heatPoly_comp hQ hcont_ext).comp NNReal.continuous_coe
  have h1_int (T : ℝ≥0) :
      IntegrableOn (fun r : ℝ≥0 ↦ (deriv (Q (r : ℝ)) (W r ω)) ^ 2) (Ioc 0 T) nnvolume :=
    (hQ_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2_cont : Continuous (fun r : ℝ≥0 ↦ (1 + (r : ℝ) + W r ω ^ 2) ^ (n - 1)) := by fun_prop
  have h2_int (T : ℝ≥0) :
      IntegrableOn (fun r : ℝ≥0 ↦ (1 + (r : ℝ) + W r ω ^ 2) ^ (n - 1)) (Ioc 0 T) nnvolume :=
    h2_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdiff1 : itoQuadVar (fun r ω' ↦ deriv (Q (r : ℝ)) (W r ω')) t ω -
      itoQuadVar (fun r ω' ↦ deriv (Q (r : ℝ)) (W r ω')) s ω =
      ∫ r in Ioc s t, (deriv (Q (r : ℝ)) (W r ω)) ^ 2 ∂nnvolume := by
    simp only [itoQuadVar_apply]
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hst, setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 s) (h2 : _ ∈ Ioc s t) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioc (h1_int s) ((h1_int t).mono_set (Ioc_subset_Ioc_left zero_le)),
      add_sub_cancel_left]
  have hdiff2 :
      (∫ r in Ioc 0 t, (1 + (r : ℝ) + W r ω ^ 2) ^ (n - 1) ∂nnvolume) -
        (∫ r in Ioc 0 s, (1 + (r : ℝ) + W r ω ^ 2) ^ (n - 1) ∂nnvolume) =
        ∫ r in Ioc s t, (1 + (r : ℝ) + W r ω ^ 2) ^ (n - 1) ∂nnvolume := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hst, setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 s) (h2 : _ ∈ Ioc s t) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioc (h2_int s) ((h2_int t).mono_set (Ioc_subset_Ioc_left zero_le)),
      add_sub_cancel_left]
  have hint_le : ∫ r in Ioc s t, (deriv (Q (r : ℝ)) (W r ω)) ^ 2 ∂nnvolume ≤
      C * ∫ r in Ioc s t, (1 + (r : ℝ) + W r ω ^ 2) ^ (n - 1) ∂nnvolume := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((h1_int t).mono_set (Ioc_subset_Ioc_left zero_le))
      (((h2_int t).mono_set (Ioc_subset_Ioc_left zero_le)).const_mul C) measurableSet_Ioc
      fun r _ ↦ hbd r (W r ω)
  have hle :
      itoQuadVar (fun r ω' ↦ deriv (Q (r : ℝ)) (W r ω')) t ω -
        itoQuadVar (fun r ω' ↦ deriv (Q (r : ℝ)) (W r ω')) s ω ≤
      C * ∫ r in Ioc 0 t, (1 + (r : ℝ) + W r ω ^ 2) ^ (n - 1) ∂nnvolume -
        C * ∫ r in Ioc 0 s, (1 + (r : ℝ) + W r ω ^ 2) ^ (n - 1) ∂nnvolume := by
    rw [hdiff1, ← mul_sub, hdiff2]; exact hint_le
  change itoQuadVar (fun r ω' ↦ deriv (Q (r : ℝ)) (W r ω')) t ω -
      C * ∫ r in Ioc 0 t, (1 + (r : ℝ) + W r ω ^ 2) ^ (n - 1) ∂nnvolume ≤
    itoQuadVar (fun r ω' ↦ deriv (Q (r : ℝ)) (W r ω')) s ω -
      C * ∫ r in Ioc 0 s, (1 + (r : ℝ) + W r ω ^ 2) ^ (n - 1) ∂nnvolume
  linarith [hle]

end ParabolicBounds

/-! ### 2. Itô representations of Hermite and backward heat polynomials -/

section HeatPolyIto

private lemma integrable_heatPoly_eval {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {n : ℕ} {Q : ℝ → ℝ → ℝ}
    (hQ : IsHeatPolynomialOfDegreeLE n Q) (t : ℝ≥0) :
    Integrable (fun ω ↦ Q (t : ℝ) (W t ω)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨coeff, hcoeff⟩ := (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n Q).mp hQ
  have heq : (fun ω ↦ Q (t : ℝ) (W t ω)) =
      fun ω ↦ ∑ k : Fin (n + 1), coeff k * hermiteProcess k W t ω := by
    ext ω; simp [hcoeff (t : ℝ) (W t ω), hermiteProcess_apply]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    ((hW.memLp_hermiteProcess k t (by simp)).integrable one_le_two).const_mul (coeff k)

private lemma brownianIntegrable_hermiteProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWp : IsStronglyPredictable ℱ W) (m : ℕ) :
    BrownianIntegrable ℱ P (hermiteProcess m W) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hpred : IsStronglyPredictable ℱ (hermiteProcess m W) := by
    have hcont : Continuous (fun z : ℝ≥0 × ℝ ↦ scaledHermite m (z.1 : ℝ) z.2) :=
      (contDiff_scaledHermite m).continuous.comp (NNReal.continuous_coe.prodMap continuous_id)
    have hpair : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1, W p.1 p.2)) :=
      ℱ.measurable_fst_predictable.prodMk hWp.measurable
    have heq : Function.uncurry (hermiteProcess m W) =
        (fun z : ℝ≥0 × ℝ ↦ scaledHermite m (z.1 : ℝ) z.2) ∘ fun p ↦ (p.1, W p.1 p.2) := by
      ext ⟨t, ω⟩; simp [hermiteProcess_apply]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry (hermiteProcess m W))
    rw [heq]; exact (hcont.measurable.comp hpair).stronglyMeasurable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have haesm := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (μ := (nnvolume.restrict (Ioc 0 T)).prod P)
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
    lintegral_prod _ (haesm.aemeasurable.pow_const 2).ennreal_ofReal]
  have hbd (s : ℝ≥0) (hs : s ∈ Ioc 0 T) :
      (∫⁻ ω, ENNReal.ofReal ((hermiteProcess m W s ω) ^ 2) ∂P) ≤
        ENNReal.ofReal ((m ! : ℝ) * (T : ℝ) ^ m) := by
    have hint : Integrable (fun ω ↦ (hermiteProcess m W s ω) ^ 2) P :=
      (hW.memLp_hermiteProcess m s (by simp)).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul_eq : (fun ω ↦ (hermiteProcess m W s ω) ^ 2) =
        fun ω ↦ hermiteProcess m W s ω * hermiteProcess m W s ω := by ext ω; ring
    rw [hmul_eq, hW.toIsPreBrownianReal.integral_hermiteProcess_mul m m s, ite_eq_left rfl]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ s.coe_nonneg (NNReal.coe_le_coe.mpr hs.2) m) (by positivity)
  refine (setLIntegral_mono measurable_const hbd).trans_lt ?_
  rw [setLIntegral_const, nnvolume_Ioc, tsub_zero]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top

private lemma memLp_deriv_heatPoly_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWp : IsStronglyPredictable ℱ W) {n : ℕ} {Q : ℝ → ℝ → ℝ}
    (hQ : IsHeatPolynomialOfDegreeLE n Q) :
    BrownianIntegrable ℱ P (fun s ω ↦ deriv (Q (s : ℝ)) (W s ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨coeff, hcoeff⟩ := (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n Q).mp hQ
  let term (k : Fin (n + 1)) (s : ℝ≥0) (ω : Ω) : ℝ :=
    coeff k * match (k : ℕ) with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : ℝ) * hermiteProcess m W s ω
  have hterm_eq : (fun (s : ℝ≥0) ω ↦ deriv (Q (s : ℝ)) (W s ω)) =
      fun s ω ↦ ∑ k : Fin (n + 1), term k s ω := by
    ext s ω; simpa [term, hermiteProcess_apply] using deriv_heatPoly_eq_sum hcoeff (s : ℝ) (W s ω)
  have hterm_bi (k : Fin (n + 1)) : BrownianIntegrable ℱ P (term k) := by
    cases hk : (k : ℕ) with
    | zero =>
      simpa [term, hk] using
        (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
    | succ m =>
      simpa [term, hk] using ((brownianIntegrable_hermiteProcess hW hWp m).const_mul
        ((m + 1 : ℕ) : ℝ)).const_mul (coeff k)
  rw [hterm_eq]
  have hsum_bi : ∀ s : Finset (Fin (n + 1)),
      BrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, term k t ω) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (brownianIntegrable_const_iff (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩
    | insert a s ha ih => simpa [Finset.sum_insert ha] using (hterm_bi a).add ih
  exact hsum_bi Finset.univ

private lemma hermiteProcess_mart_orth_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (r : ℕ) {u v : ℝ≥0} (huv : u ≤ v) :
    ∫ ω, (hermiteProcess r W v ω - hermiteProcess r W u ω) ^ 2 ∂P =
      (r ! : ℝ) * ((v : ℝ) ^ r - (u : ℝ) ^ r) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmart := hW.martingale_hermiteProcess r
  have hLu := hW.memLp_hermiteProcess r u (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hLv := hW.memLp_hermiteProcess r v (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hce_sub : P[hermiteProcess r W v - hermiteProcess r W u | ℱ u] =ᵐ[P] 0 := by
    filter_upwards [MeasureTheory.condExp_sub (m := ℱ u) (hLv.integrable one_le_two)
        (hLu.integrable one_le_two), hmart.condExp_ae_eq huv] with ω hlin hce
    rw [condExp_of_stronglyMeasurable (ℱ.le u) (hmart.stronglyAdapted u)
      (hLu.integrable one_le_two)] at hlin
    dsimp at hlin hce ⊢; linarith
  have hcross_ce : P[fun ω ↦ hermiteProcess r W u ω *
      (hermiteProcess r W v ω - hermiteProcess r W u ω) | ℱ u] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ u) (hmart.stronglyAdapted u)
      (hLu.integrable_mul (hLv.sub hLu)) ((hLv.sub hLu).integrable one_le_two),
      hce_sub] with ω hp hz
    change P[hermiteProcess r W u * (hermiteProcess r W v - hermiteProcess r W u) | ℱ u] ω = 0
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  have hcross0 : ∫ ω, hermiteProcess r W u ω *
      (hermiteProcess r W v ω - hermiteProcess r W u ω) ∂P = 0 := by
    rw [← integral_condExp (ℱ.le u), integral_congr_ae hcross_ce]; exact integral_zero Ω ℝ
  have hsq_split : ∫ ω, (hermiteProcess r W v ω) ^ 2 ∂P =
      ∫ ω, (hermiteProcess r W u ω) ^ 2 ∂P +
        ∫ ω, (hermiteProcess r W v ω - hermiteProcess r W u ω) ^ 2 ∂P := by
    have heq : (fun ω ↦ (hermiteProcess r W v ω) ^ 2) = fun ω ↦ ((hermiteProcess r W u ω) ^ 2 +
        2 * (hermiteProcess r W u ω * (hermiteProcess r W v ω - hermiteProcess r W u ω))) +
        (hermiteProcess r W v ω - hermiteProcess r W u ω) ^ 2 := by ext ω; ring
    have h1i : Integrable (fun ω ↦ (hermiteProcess r W u ω) ^ 2) P := hLu.integrable_sq
    have h2i : Integrable (fun ω ↦
        2 * (hermiteProcess r W u ω * (hermiteProcess r W v ω - hermiteProcess r W u ω))) P :=
      (hLu.integrable_mul (hLv.sub hLu)).const_mul 2
    have h3i : Integrable (fun ω ↦ (hermiteProcess r W v ω - hermiteProcess r W u ω) ^ 2) P :=
      (hLv.sub hLu).integrable_sq
    rw [heq, integral_add (f := fun ω ↦ (hermiteProcess r W u ω) ^ 2 +
        2 * (hermiteProcess r W u ω * (hermiteProcess r W v ω - hermiteProcess r W u ω)))
        (g := fun ω ↦ (hermiteProcess r W v ω - hermiteProcess r W u ω) ^ 2) (h1i.add h2i) h3i,
      integral_add (f := fun ω ↦ (hermiteProcess r W u ω) ^ 2)
        (g := fun ω ↦ 2 * (hermiteProcess r W u ω *
          (hermiteProcess r W v ω - hermiteProcess r W u ω))) h1i h2i,
      integral_const_mul, hcross0, mul_zero, add_zero]
  have hEu : ∫ ω, (hermiteProcess r W u ω) ^ 2 ∂P = (r ! : ℝ) * (u : ℝ) ^ r := by
    simpa [sq] using hW.toIsPreBrownianReal.integral_hermiteProcess_mul r r u
  have hEv : ∫ ω, (hermiteProcess r W v ω) ^ 2 ∂P = (r ! : ℝ) * (v : ℝ) ^ r := by
    simpa [sq] using hW.toIsPreBrownianReal.integral_hermiteProcess_mul r r v
  linarith [hsq_split, hEu, hEv]

private noncomputable def unifGridTime (t : ℝ≥0) (m j : ℕ) : ℝ≥0 :=
  (min j (m + 1) : ℝ≥0) * t / ((m + 1 : ℕ) : ℝ≥0)

private lemma unifGridTime_mono (t : ℝ≥0) (m : ℕ) : Monotone (unifGridTime t m) := fun _ _ hij ↦
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_min_right (m + 1) hij) zero_le)
    (by positivity)

private lemma unifGridTime_step (t : ℝ≥0) {m j : ℕ} (hj : j < m + 1) :
    ((unifGridTime t m (j + 1) - unifGridTime t m j : ℝ≥0) : ℝ) =
      (t : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  have h1 : unifGridTime t m (j + 1) = ((j + 1 : ℕ) : ℝ≥0) * t / ((m + 1 : ℕ) : ℝ≥0) := by
    simp only [unifGridTime]; rw [min_eq_left (by exact_mod_cast Nat.succ_le_of_lt hj)]
  have h2 : unifGridTime t m j = (j : ℝ≥0) * t / ((m + 1 : ℕ) : ℝ≥0) := by
    simp only [unifGridTime]; rw [min_eq_left (by exact_mod_cast hj.le)]
  rw [NNReal.coe_sub (unifGridTime_mono t m (Nat.le_succ j)), h1, h2]
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
  push_cast; ring

private lemma hermiteProcess_simpleHolding_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWp : IsStronglyPredictable ℱ W) (k : ℕ)
    {t : ℝ≥0} (ht_pos : 0 < t) :
    Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ simpleHolding (unifGridTime t m) (m + 1)
      (fun j ω ↦ ((k + 1 : ℕ) : ℝ) * hermiteProcess k W (unifGridTime t m j) ω) p.1 p.2 -
      ((k + 1 : ℕ) : ℝ) * hermiteProcess k W p.1 p.2) 2 ((timeMeasure t).prod P))
      atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let a (m j : ℕ) (ω : Ω) : ℝ :=
    ((k + 1 : ℕ) : ℝ) * hermiteProcess k W (unifGridTime t m j) ω
  have hbi_k1 := (brownianIntegrable_hermiteProcess hW hWp k).const_mul ((k + 1 : ℕ) : ℝ)
  have hHm_bi (m : ℕ) : BrownianIntegrable ℱ P (simpleHolding (unifGridTime t m) (m + 1) (a m)) :=
    brownianIntegrable_simpleHolding (fun j _ ↦ (hW.stronglyAdapted_hermiteProcess k _).const_mul _)
      fun j _ ↦ (hW.memLp_hermiteProcess k _ (by norm_num)).const_mul _
  have hdiff_lp (m : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦
      simpleHolding (unifGridTime t m) (m + 1) (a m) p.1 p.2 -
        ((k + 1 : ℕ) : ℝ) * hermiteProcess k W p.1 p.2) 2 ((timeMeasure t).prod P) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Pi.sub_def,
      Function.uncurry_def] using ((hHm_bi m).sub hbi_k1).memLp t
  refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hdiff_lp ?_
  let B_bound : ℝ := ((k + 1 : ℕ) : ℝ) ^ 2 * ((k ! : ℝ) * (k : ℝ) * (t : ℝ) ^ (k + 1))
  have hbd_int (m : ℕ) : ∫ p : ℝ≥0 × Ω,
      (simpleHolding (unifGridTime t m) (m + 1) (a m) p.1 p.2 -
        ((k + 1 : ℕ) : ℝ) * hermiteProcess k W p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤
      B_bound / ((m + 1 : ℕ) : ℝ) := by
    have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦
        (simpleHolding (unifGridTime t m) (m + 1) (a m) p.1 p.2 -
          ((k + 1 : ℕ) : ℝ) * hermiteProcess k W p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
      (hdiff_lp m).integrable_sq
    rw [integral_prod _ hint_sq, timeMeasure_def, ← nnvolume_def]
    have hτ_zero : unifGridTime t m 0 = 0 := by simp [unifGridTime]
    have hτ_last : unifGridTime t m (m + 1) = t := by simp [unifGridTime]
    have hsec_bound (s : ℝ≥0) (hs : s ∈ Ioc 0 t) :
        ∫ ω, (simpleHolding (unifGridTime t m) (m + 1) (a m) s ω -
          ((k + 1 : ℕ) : ℝ) * hermiteProcess k W s ω) ^ 2 ∂P ≤
          B_bound / ((m + 1 : ℕ) : ℝ) / (t : ℝ) := by
      obtain ⟨j, hj, hsj⟩ := exists_lt_mem_Ioc_of_mem_Ioc
        (by rwa [hτ_zero, hτ_last] : s ∈ Ioc (unifGridTime t m 0) (unifGridTime t m (m + 1)))
      have heq_s : (fun ω ↦ (simpleHolding (unifGridTime t m) (m + 1) (a m) s ω -
          ((k + 1 : ℕ) : ℝ) * hermiteProcess k W s ω) ^ 2) = fun ω ↦ ((k + 1 : ℕ) : ℝ) ^ 2 *
          (hermiteProcess k W s ω - hermiteProcess k W (unifGridTime t m j) ω) ^ 2 := by
        ext ω; rw [simpleHolding_of_mem_Ioc ((unifGridTime_mono t m).monotoneOn _) hj hsj]
        dsimp [a]; ring
      rw [heq_s, integral_const_mul, hermiteProcess_mart_orth_sq hW k hsj.1.le]
      have hpow_diff : (s : ℝ) ^ k - (unifGridTime t m j : ℝ) ^ k ≤
          (k : ℝ) * (t : ℝ) ^ (k - 1) * ((t : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        rcases k with _ | k'
        · simp
        · have hsub_le : (s : ℝ) - (unifGridTime t m j : ℝ) ≤ (t : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            have hstep : (unifGridTime t m (j + 1) : ℝ) - (unifGridTime t m j : ℝ) =
                (t : ℝ) / ((m + 1 : ℕ) : ℝ) := by
              simpa [NNReal.coe_sub (unifGridTime_mono t m (Nat.le_succ j))] using
                unifGridTime_step t hj
            linarith [NNReal.coe_le_coe.mpr hsj.2]
          have hst_le : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
          have hgeom : (s : ℝ) ^ (k' + 1) - (unifGridTime t m j : ℝ) ^ (k' + 1) =
              ((s : ℝ) - (unifGridTime t m j : ℝ)) *
                ∑ i ∈ Finset.range (k' + 1), (s : ℝ) ^ i * (unifGridTime t m j : ℝ) ^ (k' - i) := by
            rw [mul_comm, ← geom_sum₂_mul (s : ℝ) (unifGridTime t m j : ℝ) (k' + 1)]
            refine congrArg (· * ((s : ℝ) - (unifGridTime t m j : ℝ)))
              (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [Nat.add_sub_cancel, mul_comm]
          have hsum_le :
              ∑ i ∈ Finset.range (k' + 1), (s : ℝ) ^ i * (unifGridTime t m j : ℝ) ^ (k' - i) ≤
                ((k' + 1 : ℕ) : ℝ) * (t : ℝ) ^ k' := by
            have hτ_le : (unifGridTime t m j : ℝ) ≤ (t : ℝ) :=
              (NNReal.coe_le_coe.mpr hsj.1.le).trans hst_le
            have hterm (i : ℕ) (hi : i ∈ Finset.range (k' + 1)) :
                (s : ℝ) ^ i * (unifGridTime t m j : ℝ) ^ (k' - i) ≤ (t : ℝ) ^ k' := by
              calc (s : ℝ) ^ i * (unifGridTime t m j : ℝ) ^ (k' - i)
                  ≤ (t : ℝ) ^ i * (t : ℝ) ^ (k' - i) :=
                    mul_le_mul (pow_le_pow_left₀ s.coe_nonneg hst_le i)
                      (pow_le_pow_left₀ (unifGridTime t m j).coe_nonneg hτ_le (k' - i))
                      (pow_nonneg (unifGridTime t m j).coe_nonneg _) (by positivity)
                _ = (t : ℝ) ^ k' := by
                    rw [← pow_add]; congr 1
                    exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
            exact (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
          rw [hgeom]
          exact (mul_le_mul hsub_le hsum_le (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (pow_nonneg s.coe_nonneg _) (pow_nonneg (unifGridTime t m j).coe_nonneg _))
            (by positivity)).trans_eq (by simp [mul_comm, mul_left_comm])
      have hrhs_eq : B_bound / ((m + 1 : ℕ) : ℝ) / (t : ℝ) =
          ((k + 1 : ℕ) : ℝ) ^ 2 * ((k ! : ℝ) *
            ((k : ℝ) * (t : ℝ) ^ (k - 1) * ((t : ℝ) / ((m + 1 : ℕ) : ℝ)))) := by
        dsimp [B_bound]
        rcases k with _ | k'
        · simp
        · have ht_ne : (t : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht_pos).ne'
          rw [Nat.succ_sub_one, pow_succ (t : ℝ) (k' + 1), pow_succ (t : ℝ) k']
          field_simp [ht_ne]
      rw [hrhs_eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow_diff (by positivity)) (by positivity)
    have hint_right : IntegrableOn (fun s ↦ ∫ ω,
        (simpleHolding (unifGridTime t m) (m + 1) (a m) s ω -
          ((k + 1 : ℕ) : ℝ) * hermiteProcess k W s ω) ^ 2 ∂P) (Ioc 0 t) nnvolume := by
      simpa only [timeMeasure_def, ← nnvolume_def, IntegrableOn] using hint_sq.integral_prod_left
    have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ B_bound / ((m + 1 : ℕ) : ℝ) / (t : ℝ))
        (Ioc 0 t) nnvolume :=
      integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    refine (setIntegral_mono_on hint_right hconst_int measurableSet_Ioc hsec_bound).trans_eq ?_
    rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
      smul_eq_mul]
    field_simp [(NNReal.coe_pos.mpr ht_pos).ne']
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd_int ?_
  have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  simpa [div_eq_mul_inv] using hinv.const_mul B_bound

private noncomputable def hermiteRemTerm {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (t : ℝ≥0)
    (m j : ℕ) (ω : Ω) : ℝ :=
  ∑ r ∈ Finset.range k, ((k + 1).choose r : ℝ) * hermiteProcess r W (unifGridTime t m j) ω *
    scaledHermite (k + 1 - r) ((unifGridTime t m (j + 1) - unifGridTime t m j : ℝ≥0) : ℝ)
      (W (unifGridTime t m (j + 1)) ω - W (unifGridTime t m j) ω)

private lemma hermiteRemTerm_tel {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (t : ℝ≥0) (m : ℕ)
    (ω : Ω) :
    hermiteProcess (k + 1) W t ω - hermiteProcess (k + 1) W 0 ω -
      simpleGains (unifGridTime t m) (m + 1)
        (fun j ω' ↦ ((k + 1 : ℕ) : ℝ) * hermiteProcess k W (unifGridTime t m j) ω') W t ω =
      ∑ j ∈ Finset.range (m + 1), hermiteRemTerm W k t m j ω := by
  let τ := unifGridTime t m
  have hτ_mono : Monotone τ := unifGridTime_mono t m
  have hτ_zero : τ 0 = 0 := by simp [τ, unifGridTime]
  have hτ_last : τ (m + 1) = t := by simp [τ, unifGridTime]
  have htel_step : hermiteProcess (k + 1) W t ω - hermiteProcess (k + 1) W 0 ω =
      ∑ j ∈ Finset.range (m + 1), (hermiteProcess (k + 1) W (τ (j + 1)) ω -
        hermiteProcess (k + 1) W (τ j) ω) := by
    rw [Finset.sum_range_sub (fun j ↦ hermiteProcess (k + 1) W (τ j) ω), hτ_last, hτ_zero]
  have hsg_eq : simpleGains τ (m + 1)
      (fun j ω' ↦ ((k + 1 : ℕ) : ℝ) * hermiteProcess k W (τ j) ω') W t ω =
      ∑ j ∈ Finset.range (m + 1),
        (((k + 1 : ℕ) : ℝ) * hermiteProcess k W (τ j) ω) * (W (τ (j + 1)) ω - W (τ j) ω) := by
    rw [simpleGains_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    rw [min_eq_left (hτ_last ▸ hτ_mono hj'),
      min_eq_left (hτ_last ▸ hτ_mono ((Nat.le_succ j).trans hj'))]
  rw [htel_step, hsg_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle_step : τ j ≤ τ (j + 1) := hτ_mono (Nat.le_succ j)
  have hadd := scaledHermite_add (k + 1) (τ j : ℝ) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
    (W (τ j) ω) (W (τ (j + 1)) ω - W (τ j) ω)
  rw [← NNReal.coe_add, add_tsub_cancel_of_le hle_step, add_sub_cancel] at hadd
  have hadd' : hermiteProcess (k + 1) W (τ (j + 1)) ω = ∑ r ∈ Finset.range (k + 2),
      ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω *
        scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
          (W (τ (j + 1)) ω - W (τ j) ω) := by
    simpa only [hermiteProcess_apply] using hadd
  rw [hadd', Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, scaledHermite_zero,
    mul_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, scaledHermite_one]
  dsimp only [hermiteRemTerm, τ]; ring

private lemma hermiteRemTerm_memLp_and_cond0 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (k : ℕ) (t : ℝ≥0) (m j : ℕ) :
    MemLp (hermiteRemTerm W k t m j) 2 P ∧
    StronglyMeasurable[ℱ (unifGridTime t m (j + 1))] (hermiteRemTerm W k t m j) ∧
    P[hermiteRemTerm W k t m j | ℱ (unifGridTime t m j)] =ᵐ[P] 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := unifGridTime t m
  have hτ_mono : Monotone τ := unifGridTime_mono t m
  have hinc_shift (r : ℕ) :
      (fun ω ↦ scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
        (W (τ (j + 1)) ω - W (τ j) ω)) =
        hermiteProcess (k + 1 - r) (fun u ω ↦ W (τ j + u) ω - W (τ j) ω) (τ (j + 1) - τ j) := by
    ext ω; simp [add_tsub_cancel_of_le (hτ_mono (Nat.le_succ j))]
  have hterm_lp2 (r : ℕ) :
      MemLp (fun ω ↦ ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω *
        scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
          (W (τ (j + 1)) ω - W (τ j) ω)) 2 P := by
    have hL1 : MemLp (fun ω ↦ ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω) 4 P :=
      (hW.memLp_hermiteProcess r (τ j) (by norm_num)).const_mul _
    have hL2 : MemLp (fun ω ↦ scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
        (W (τ (j + 1)) ω - W (τ j) ω)) 4 P := by
      rw [hinc_shift r]
      exact (hW.toIsPreBrownianReal.shift (τ j)).memLp_hermiteProcess (k + 1 - r) _ (by norm_num)
    let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    simpa only [Pi.mul_def] using hL1.mul hL2
  refine ⟨memLp_finsetSum _ fun r _ ↦ hterm_lp2 r, ?_, ?_⟩
  · refine Finset.stronglyMeasurable_fun_sum _ fun r _ ↦ ?_
    have h1 : StronglyMeasurable[ℱ (τ (j + 1))]
        (fun ω ↦ ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω) :=
      ((hW.stronglyAdapted_hermiteProcess r (τ j)).mono
        (ℱ.mono (hτ_mono (Nat.le_succ j)))).const_mul _
    have hinc_m : Measurable[ℱ (τ (j + 1))] (fun ω ↦ W (τ (j + 1)) ω - W (τ j) ω) :=
      (hW.adapted.stronglyAdapted (τ (j + 1))).measurable.sub
        (((hW.adapted.stronglyAdapted (τ j)).mono (ℱ.mono (hτ_mono (Nat.le_succ j)))).measurable)
    exact h1.mul ((continuous_scaledHermite_right _ _).stronglyMeasurable.comp_measurable hinc_m)
  · have hterm_cond (r : ℕ) (hr : r ∈ Finset.range k) :
        P[fun ω ↦ ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω *
          scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
            (W (τ (j + 1)) ω - W (τ j) ω) | ℱ (τ j)] =ᵐ[P] 0 := by
      have hshift := hW.toIsPreBrownianReal.shift (τ j)
      have hle_step := hτ_mono (Nat.le_succ j)
      have hr_lt : r < k := Finset.mem_range.mp hr
      have hL1 : MemLp (fun ω ↦ ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω) 2 P :=
        (hW.memLp_hermiteProcess r (τ j) (by norm_num)).const_mul _
      have hL2 : MemLp (fun ω ↦ scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
          (W (τ (j + 1)) ω - W (τ j) ω)) 2 P := by
        rw [hinc_shift r]; exact hshift.memLp_hermiteProcess (k + 1 - r) _ (by norm_num)
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ (τ j))
        ((hW.stronglyAdapted_hermiteProcess r (τ j)).const_mul _)
        (hL1.integrable_mul hL2) (hL2.integrable one_le_two)
      have hind := hW.condExp_comp_sub_eq_integral hle_step
        (continuous_scaledHermite_right (k + 1 - r)
          ((τ (j + 1) - τ j : ℝ≥0) : ℝ)).stronglyMeasurable
      have hmean : ∫ ω, scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
          (W (τ (j + 1)) ω - W (τ j) ω) ∂P = 0 := by
        have hi := hshift.integral_hermiteProcess (k + 1 - r) (τ (j + 1) - τ j)
        rw [← hinc_shift r] at hi
        simpa [show k + 1 - r ≠ 0 by omega] using hi
      filter_upwards [hpull, hind] with ω hp hi
      have h1 : P[(fun x ↦ ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) x) * fun ω ↦
          scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
            (W (τ (j + 1)) ω - W (τ j) ω) | ℱ (τ j)] ω =
          ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω *
            P[fun ω ↦ scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
              (W (τ (j + 1)) ω - W (τ j) ω) | ℱ (τ j)] ω := hp
      have h2 : P[fun ω ↦ scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
          (W (τ (j + 1)) ω - W (τ j) ω) | ℱ (τ j)] ω =
          ∫ ω', scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
            (W (τ (j + 1)) ω' - W (τ j) ω') ∂P := hi
      change P[(fun x ↦ ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) x) * fun ω ↦
          scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
            (W (τ (j + 1)) ω - W (τ j) ω) | ℱ (τ j)] ω = 0
      rw [h1, h2, hmean, mul_zero]
    have hcond_sum := condExp_finsetSum (μ := P) (s := Finset.range k)
      (fun r _ ↦ (hterm_lp2 r).integrable one_le_two) (ℱ (τ j))
    have hae_all : ∀ᵐ ω ∂P, ∀ r ∈ Finset.range k,
        P[fun ω' ↦ ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω' *
          scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
            (W (τ (j + 1)) ω' - W (τ j) ω') | ℱ (τ j)] ω = 0 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hterm_cond
    filter_upwards [hcond_sum, hae_all] with ω hcs hall
    have hR_sum : hermiteRemTerm W k t m j = ∑ r ∈ Finset.range k, fun ω' ↦
        ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω' *
          scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
            (W (τ (j + 1)) ω' - W (τ j) ω') := by
      ext ω'; dsimp [hermiteRemTerm, τ]; simp [Finset.sum_apply]
    change P[hermiteRemTerm W k t m j | ℱ (τ j)] ω = 0
    rw [hR_sum, hcs, Finset.sum_apply, Finset.sum_eq_zero]
    intro r hr; exact hall r hr

private lemma hermiteRemTerm_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (k : ℕ) (t : ℝ≥0) (m j : ℕ) (hj : j < m + 1) :
    ∫ ω, (hermiteRemTerm W k t m j ω) ^ 2 ∂P ≤
      (k * ∑ r ∈ Finset.range k, (((k + 1).choose r : ℝ) ^ 2 * (r ! : ℝ) * (t : ℝ) ^ r *
        (((k + 1 - r)! : ℝ) * (t : ℝ) ^ (k + 1 - r)))) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := unifGridTime t m
  have hτ_mono : Monotone τ := unifGridTime_mono t m
  have hτ_last : τ (m + 1) = t := by simp [τ, unifGridTime]
  have hinc_shift (r : ℕ) :
      (fun ω ↦ scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
        (W (τ (j + 1)) ω - W (τ j) ω)) =
        hermiteProcess (k + 1 - r) (fun u ω ↦ W (τ j + u) ω - W (τ j) ω) (τ (j + 1) - τ j) := by
    ext ω; simp [add_tsub_cancel_of_le (hτ_mono (Nat.le_succ j))]
  have hterm_lp2 (r : ℕ) :
      MemLp (fun ω ↦ ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω *
        scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
          (W (τ (j + 1)) ω - W (τ j) ω)) 2 P := by
    have hL1 : MemLp (fun ω ↦ ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω) 4 P :=
      (hW.memLp_hermiteProcess r (τ j) (by norm_num)).const_mul _
    have hL2 : MemLp (fun ω ↦ scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
        (W (τ (j + 1)) ω - W (τ j) ω)) 4 P := by
      rw [hinc_shift r]
      exact (hW.toIsPreBrownianReal.shift (τ j)).memLp_hermiteProcess (k + 1 - r) _ (by norm_num)
    let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    simpa only [Pi.mul_def] using hL1.mul hL2
  have hshift := hW.toIsPreBrownianReal.shift (τ j)
  have hle_step := hτ_mono (Nat.le_succ j)
  have hterm_sq (r : ℕ) (hr : r ∈ Finset.range k) :
      ∫ ω, (((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω *
        scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
          (W (τ (j + 1)) ω - W (τ j) ω)) ^ 2 ∂P ≤
        (((k + 1).choose r : ℝ) ^ 2 * (r ! : ℝ) * (t : ℝ) ^ r *
          (((k + 1 - r)! : ℝ) * (t : ℝ) ^ (k + 1 - r))) *
          (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
    have hr_lt : r < k := Finset.mem_range.mp hr
    let X1 : Ω → ℝ := fun ω ↦ (((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω) ^ 2
    let X2 : Ω → ℝ := fun ω ↦ (scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
      (W (τ (j + 1)) ω - W (τ j) ω)) ^ 2
    have hindep : IndepFun X1 X2 P := by
      have hsm_l : StronglyMeasurable[ℱ (τ j)] X1 :=
        (((hW.stronglyAdapted_hermiteProcess r (τ j)).const_mul _).pow 2)
      have h2_meas : Measurable[MeasurableSpace.comap (W (τ (j + 1)) - W (τ j))
          inferInstance] X2 :=
        ((continuous_scaledHermite_right _ _).pow 2).measurable.comp (comap_measurable _)
      exact (IndepFun_iff_Indep _ _ _).mpr
        ((indep_of_indep_of_le_left (indep_of_indep_of_le_right (hW.indep_sub hle_step)
          hsm_l.measurable.comap_le) h2_meas.comap_le).symm)
    have hX1_int : Integrable X1 P :=
      ((hW.memLp_hermiteProcess r (τ j) (by norm_num)).const_mul _).integrable_sq
    have hX2_int : Integrable X2 P := by
      have heq2 : X2 = fun ω ↦ (hermiteProcess (k + 1 - r)
          (fun u ω ↦ W (τ j + u) ω - W (τ j) ω) (τ (j + 1) - τ j) ω) ^ 2 := by
        ext ω; dsimp [X2]; rw [← hinc_shift r]
      rw [heq2]; exact (hshift.memLp_hermiteProcess (k + 1 - r) _ (by norm_num)).integrable_sq
    have hmul_int : ∫ ω, X1 ω * X2 ω ∂P = (∫ ω, X1 ω ∂P) * ∫ ω, X2 ω ∂P :=
      hindep.integral_fun_mul_eq_mul_integral hX1_int.aestronglyMeasurable
        hX2_int.aestronglyMeasurable
    have hprod_eq : (fun ω ↦ (((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω *
        scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
          (W (τ (j + 1)) ω - W (τ j) ω)) ^ 2) = fun ω ↦ X1 ω * X2 ω := by
      ext ω; dsimp [X1, X2]; ring
    rw [hprod_eq, hmul_int]
    have hEX1 : ∫ ω, X1 ω ∂P =
        ((k + 1).choose r : ℝ) ^ 2 * ((r ! : ℝ) * (τ j : ℝ) ^ r) := by
      dsimp [X1]; simp_rw [mul_pow]; rw [integral_const_mul]; congr 1
      simpa [sq] using hW.toIsPreBrownianReal.integral_hermiteProcess_mul r r (τ j)
    have hEX2 : ∫ ω, X2 ω ∂P =
        ((k + 1 - r)! : ℝ) * ((t : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (k + 1 - r) := by
      have heq2 : X2 = fun ω ↦ hermiteProcess (k + 1 - r)
          (fun u ω ↦ W (τ j + u) ω - W (τ j) ω) (τ (j + 1) - τ j) ω *
          hermiteProcess (k + 1 - r) (fun u ω ↦ W (τ j + u) ω - W (τ j) ω)
            (τ (j + 1) - τ j) ω := by
        ext ω; dsimp [X2]; rw [← hinc_shift r, sq]
      rw [heq2, hshift.integral_hermiteProcess_mul (k + 1 - r) (k + 1 - r) _, ite_eq_left rfl,
        unifGridTime_step t hj]
    rw [hEX1, hEX2]
    have hτ_le_t : (τ j : ℝ) ≤ (t : ℝ) :=
      NNReal.coe_le_coe.mpr (hτ_last ▸ hτ_mono (by omega))
    have hEX1_le : ((k + 1).choose r : ℝ) ^ 2 * ((r ! : ℝ) * (τ j : ℝ) ^ r) ≤
        ((k + 1).choose r : ℝ) ^ 2 * (r ! : ℝ) * (t : ℝ) ^ r := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (τ j).coe_nonneg hτ_le_t r)
          (by positivity)) (by positivity)
    have hN_pow_le : (1 / ((m + 1 : ℕ) : ℝ)) ^ (k + 1 - r) ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      refine pow_le_pow_of_le_one (by positivity) ?_ (by omega)
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hEX2_le : ((k + 1 - r)! : ℝ) * ((t : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (k + 1 - r) ≤
        (((k + 1 - r)! : ℝ) * (t : ℝ) ^ (k + 1 - r)) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [div_eq_mul_inv, mul_pow]
      have hN' : (((m + 1 : ℕ) : ℝ)⁻¹) ^ (k + 1 - r) ≤ (((m + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
        simpa [one_div] using hN_pow_le
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hN') (by positivity)
    calc ((k + 1).choose r : ℝ) ^ 2 * ((r ! : ℝ) * (τ j : ℝ) ^ r) *
          (((k + 1 - r)! : ℝ) * ((t : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (k + 1 - r))
        ≤ (((k + 1).choose r : ℝ) ^ 2 * (r ! : ℝ) * (t : ℝ) ^ r) *
            ((((k + 1 - r)! : ℝ) * (t : ℝ) ^ (k + 1 - r)) *
              (1 / ((m + 1 : ℕ) : ℝ)) ^ 2) :=
          mul_le_mul hEX1_le hEX2_le (by positivity) (by positivity)
      _ = _ := by ring
  rcases eq_or_ne k 0 with rfl | _
  · simp [hermiteRemTerm]
  · have hsq_sum : ∀ ω, (hermiteRemTerm W k t m j ω) ^ 2 ≤ (k : ℝ) * ∑ r ∈ Finset.range k,
        (((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω *
          scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
            (W (τ (j + 1)) ω - W (τ j) ω)) ^ 2 := fun ω ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ ↦ (1 : ℝ)) (fun r ↦
        ((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω *
          scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
            (W (τ (j + 1)) ω - W (τ j) ω))
      simpa [Finset.card_range, hermiteRemTerm] using hcs
    have hsum_int : Integrable (fun ω ↦ ∑ r ∈ Finset.range k,
        (((k + 1).choose r : ℝ) * hermiteProcess r W (τ j) ω *
          scaledHermite (k + 1 - r) ((τ (j + 1) - τ j : ℝ≥0) : ℝ)
            (W (τ (j + 1)) ω - W (τ j) ω)) ^ 2) P :=
      integrable_finsetSum _ fun r _ ↦ (hterm_lp2 r).integrable_sq
    refine (integral_mono (hermiteRemTerm_memLp_and_cond0 hW k t m j).1.integrable_sq
      (hsum_int.const_mul (k : ℝ)) hsq_sum).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ (hterm_lp2 r).integrable_sq]
    have hle_s := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_sq) (Nat.cast_nonneg k)
    refine hle_s.trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma hermiteProcess_succ_eq_itoIntegral_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (k : ℕ) :
    hermiteProcess (k + 1) W ≡ᵐ[P]
      hW.itoIntegral (fun s ω ↦ ((k + 1 : ℕ) : ℝ) * hermiteProcess k W s ω) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi_k := brownianIntegrable_hermiteProcess hW hWp k
  have hbi_k1 := hbi_k.const_mul ((k + 1 : ℕ) : ℝ)
  have hcont_lhs : ∀ᵐ ω ∂P, Continuous (fun t ↦ hermiteProcess (k + 1) W t ω) :=
    hc.mono fun ω hω ↦ by
      simp only [hermiteProcess_apply]
      exact (contDiff_scaledHermite (k + 1)).continuous.comp (NNReal.continuous_coe.prodMk hω)
  rw [indist_iff_forall_ae_eq hcont_lhs (hW.ae_continuous_itoIntegral hc hbi_k1)]
  intro t
  by_cases ht0 : t = 0
  · subst ht0
    filter_upwards [hW.eval_zero_ae_eq_zero, hW.itoIntegral_zero_ae_eq hc hbi_k1] with ω h0 hi0
    have hi0' : hW.itoIntegral (fun s ω ↦ ((k + 1 : ℕ) : ℝ) * hermiteProcess k W s ω) 0 ω = 0 :=
      hi0
    rw [hermiteProcess_apply, NNReal.coe_zero, h0, scaledHermite_zero_left,
      zero_pow (Nat.succ_ne_zero k), hi0']
  have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
  let N (m : ℕ) : ℕ := m + 1
  let τ := unifGridTime t
  have hτ_mono (m : ℕ) : Monotone (τ m) := unifGridTime_mono t m
  have hτ (m : ℕ) : MonotoneOn (τ m) (Set.Iic (N m)) := (hτ_mono m).monotoneOn _
  let a (m j : ℕ) (ω : Ω) : ℝ := ((k + 1 : ℕ) : ℝ) * hermiteProcess k W (τ m j) ω
  have ha_sm (m j : ℕ) : StronglyMeasurable[ℱ (τ m j)] (a m j) :=
    (hW.stronglyAdapted_hermiteProcess k (τ m j)).const_mul _
  have ha_lp (m j : ℕ) : MemLp (a m j) 2 P :=
    (hW.memLp_hermiteProcess k (τ m j) (by norm_num)).const_mul _
  have hsg_lim := (hW.isBrownianItoIntegral_itoIntegral hc hbi_k1).tendsto_simpleGains t
    N τ a hτ (fun m j _ ↦ ha_sm m j) (fun m j _ ↦ ha_lp m j)
    (hermiteProcess_simpleHolding_tendsto hW hWp k ht_pos)
  have hR_pair (m j₁ j₂ : ℕ) (hne : j₁ ≠ j₂) :
      ∫ ω, hermiteRemTerm W k t m j₁ ω * hermiteRemTerm W k t m j₂ ω ∂P = 0 := by
    have horth {a b : ℕ} (hab : a < b) :
        ∫ ω, hermiteRemTerm W k t m a ω * hermiteRemTerm W k t m b ω ∂P = 0 := by
      have ha_info := hermiteRemTerm_memLp_and_cond0 hW k t m a
      have hb_info := hermiteRemTerm_memLp_and_cond0 hW k t m b
      have hsm1 : StronglyMeasurable[ℱ (τ m b)] (hermiteRemTerm W k t m a) :=
        ha_info.2.1.mono (ℱ.mono (hτ_mono m (Nat.succ_le_of_lt hab)))
      have hce : P[hermiteRemTerm W k t m a * hermiteRemTerm W k t m b | ℱ (τ m b)] =ᵐ[P] 0 := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ (τ m b)) hsm1
          (ha_info.1.integrable_mul hb_info.1) (hb_info.1.integrable one_le_two),
          hb_info.2.2] with ω hp hz
        rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
      change ∫ ω, (hermiteRemTerm W k t m a * hermiteRemTerm W k t m b) ω ∂P = 0
      rw [← integral_condExp (ℱ.le (τ m b)), integral_congr_ae hce]
      exact integral_zero Ω ℝ
    rcases hne.lt_or_gt with h | h
    · exact horth h
    · simpa only [mul_comm] using horth h
  let C_rem : ℝ := k * ∑ r ∈ Finset.range k,
    (((k + 1).choose r : ℝ) ^ 2 * (r ! : ℝ) * (t : ℝ) ^ r *
      (((k + 1 - r)! : ℝ) * (t : ℝ) ^ (k + 1 - r)))
  have hrem_lim : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) (N m) (a m) W t - hermiteProcess (k + 1) W t) 2 P) atTop (𝓝 0) := by
    have hdiff_lp (m : ℕ) : MemLp
        (simpleGains (τ m) (N m) (a m) W t - hermiteProcess (k + 1) W t) 2 P :=
      (hW.memLp_simpleGains (hτ m) (fun j _ ↦ ha_sm m j) (fun j _ ↦ ha_lp m j) t).sub
        (hW.memLp_hermiteProcess (k + 1) t (by norm_num))
    refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hdiff_lp ?_
    have hsq_eq (m : ℕ) :
        ∫ ω, (simpleGains (τ m) (N m) (a m) W t ω - hermiteProcess (k + 1) W t ω) ^ 2 ∂P =
          ∑ j ∈ Finset.range (N m), ∫ ω, (hermiteRemTerm W k t m j ω) ^ 2 ∂P := by
      have hae0 : (fun ω ↦ simpleGains (τ m) (N m) (a m) W t ω -
            hermiteProcess (k + 1) W t ω) =ᵐ[P]
          fun ω ↦ -(∑ j ∈ Finset.range (N m), hermiteRemTerm W k t m j ω) := by
        filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
        have hz : hermiteProcess (k + 1) W 0 ω = 0 := by
          rw [hermiteProcess_apply, NNReal.coe_zero, h0, scaledHermite_zero_left,
            zero_pow (Nat.succ_ne_zero k)]
        linarith [hermiteRemTerm_tel W k t m ω, hz]
      have hsq_congr :
          (fun ω ↦ (simpleGains (τ m) (N m) (a m) W t ω - hermiteProcess (k + 1) W t ω) ^ 2) =ᵐ[P]
            fun ω ↦ (∑ j ∈ Finset.range (N m), hermiteRemTerm W k t m j ω) ^ 2 :=
        hae0.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω, neg_sq]
      rw [integral_congr_ae hsq_congr]
      simpa only [Real.norm_eq_abs, sq_abs] using
        TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
          (X := hermiteRemTerm W k t m) (s := Finset.range (N m))
          (fun i _ j _ ↦ by
            simpa only [Real.inner_apply, Pi.mul_def] using
              (hermiteRemTerm_memLp_and_cond0 hW k t m i).1.integrable_mul
                (hermiteRemTerm_memLp_and_cond0 hW k t m j).1)
          (fun i _ j _ hij ↦ by simpa only [Real.inner_apply] using hR_pair m i j hij)
    have hbd (m : ℕ) :
        ∫ ω, (simpleGains (τ m) (N m) (a m) W t ω - hermiteProcess (k + 1) W t ω) ^ 2 ∂P ≤
          C_rem / ((N m : ℕ) : ℝ) := by
      rw [hsq_eq m]
      refine (Finset.sum_le_sum fun j hj ↦
        hermiteRemTerm_sq_le hW k t m j (Finset.mem_range.mp hj)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [C_rem, N]
      have hN_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hN_ne]
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd ?_
    have hinv : Tendsto (fun m : ℕ ↦ ((N m : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa [div_eq_mul_inv] using hinv.const_mul C_rem
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ m) (fun j _ ↦ ha_sm m j) (fun j _ ↦ ha_lp m j) t)
    (hW.memLp_hermiteProcess (k + 1) t (by norm_num))
    (hW.memLp_itoIntegral hc hbi_k1 t)
    hrem_lim hsg_lim

private lemma heatPoly_eq_itoIntegral_indist {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {n : ℕ} {Q : ℝ → ℝ → ℝ} (hQ : IsHeatPolynomialOfDegreeLE n Q) :
    (fun (t : ℝ≥0) ω ↦ Q (t : ℝ) (W t ω) - ∫ ω', Q (t : ℝ) (W t ω') ∂P) ≡ᵐ[P]
      hW.itoIntegral (fun s ω ↦ deriv (Q (s : ℝ)) (W s ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨coeff, hcoeff⟩ := (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n Q).mp hQ
  have hmean_eq (t : ℝ≥0) : ∫ ω', Q (t : ℝ) (W t ω') ∂P = coeff 0 := by
    have heq : (fun ω' ↦ Q (t : ℝ) (W t ω')) =
        fun ω' ↦ ∑ k : Fin (n + 1), coeff k * hermiteProcess (k : ℕ) W t ω' := by
      ext ω'; simp [hcoeff (t : ℝ) (W t ω'), hermiteProcess_apply]
    rw [heq, integral_finsetSum Finset.univ fun (k : Fin (n + 1)) _ ↦
      ((hW.memLp_hermiteProcess (k : ℕ) t (by norm_num)).integrable one_le_two).const_mul (coeff k)]
    have hterm_int (k : Fin (n + 1)) :
        ∫ ω', coeff k * hermiteProcess (k : ℕ) W t ω' ∂P = if k = 0 then coeff 0 else 0 := by
      rw [integral_const_mul, hW.toIsPreBrownianReal.integral_hermiteProcess (k : ℕ) t]
      by_cases hk : k = 0
      · subst hk; simp
      · have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [hk, hk0]
    simp_rw [hterm_int]; simp
  let H_term (k : Fin (n + 1)) (s : ℝ≥0) (ω : Ω) : ℝ :=
    coeff k * match (k : ℕ) with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : ℝ) * hermiteProcess m W s ω
  have hH_bi_term (k : Fin (n + 1)) : BrownianIntegrable ℱ P (H_term k) := by
    cases hk : (k : ℕ) with
    | zero =>
      simpa [H_term, hk] using
        (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
    | succ m =>
      simpa [H_term, hk] using ((brownianIntegrable_hermiteProcess hW hWp m).const_mul
        ((m + 1 : ℕ) : ℝ)).const_mul (coeff k)
  have hM_term (k : Fin (n + 1)) :
      (fun (t : ℝ≥0) ω ↦ coeff k *
        (if (k : ℕ) = 0 then (0 : ℝ) else hermiteProcess (k : ℕ) W t ω)) ≡ᵐ[P]
        hW.itoIntegral (H_term k) := by
    by_cases hk0 : (k : ℕ) = 0
    · have h0 : H_term k = 0 := by ext s ω; simp [H_term, hk0]
      rw [h0]
      exact (hW.itoIntegral_zero_indist hc).symm.mono fun ω hω (t : ℝ≥0) ↦ by
        simp only [hk0, ↓reduceIte, mul_zero]; exact hω t
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hstep := hermiteProcess_succ_eq_itoIntegral_indist hW hc hWp m
      have hscale := hW.itoIntegral_const_mul_indist hc
        ((brownianIntegrable_hermiteProcess hW hWp m).const_mul ((m + 1 : ℕ) : ℝ)) (coeff k)
      have hfn : H_term k = fun s ω ↦ coeff k * (((m + 1 : ℕ) : ℝ) * hermiteProcess m W s ω) := by
        ext s ω; simp [H_term, hm]
      rw [hfn]
      have hleft :
          (fun (t : ℝ≥0) ω ↦ coeff k *
            (if (k : ℕ) = 0 then (0 : ℝ) else hermiteProcess (k : ℕ) W t ω)) ≡ᵐ[P]
            fun t ω ↦ coeff k * hW.itoIntegral (fun s ω ↦ ((m + 1 : ℕ) : ℝ) *
              hermiteProcess m W s ω) t ω :=
        hstep.mono fun ω hω t ↦ by
          change coeff k * (if (k : ℕ) = 0 then 0 else hermiteProcess (k : ℕ) W t ω) =
            coeff k * hW.itoIntegral (fun s ω ↦ ((m + 1 : ℕ) : ℝ) * hermiteProcess m W s ω) t ω
          rw [ite_eq_right hk0, hm]; exact congrArg (coeff k * ·) (hω t)
      exact hleft.trans hscale.symm
  have hsum_ind (s : Finset (Fin (n + 1))) :
      (fun (t : ℝ≥0) ω ↦ ∑ k ∈ s, coeff k *
        (if (k : ℕ) = 0 then (0 : ℝ) else hermiteProcess (k : ℕ) W t ω)) ≡ᵐ[P]
      hW.itoIntegral (fun t ω ↦ ∑ k ∈ s, H_term k t ω) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact (hW.itoIntegral_zero_indist hc).symm.mono fun ω hω (t : ℝ≥0) ↦ by
        change 0 = hW.itoIntegral 0 t ω; exact hω t
    | insert a s ha ih =>
      have hbi_s : BrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H_term k t ω) := by
        clear ih ha a
        induction s using Finset.induction_on with
        | empty =>
          simpa using (brownianIntegrable_const_iff (P := P)).mpr
            ⟨stronglyMeasurable_const, memLp_const 0⟩
        | insert b s hb ihb =>
          have hadd_b :
              (fun t ω ↦ ∑ k ∈ insert b s, H_term k t ω) =
                H_term b + fun t ω ↦ ∑ k ∈ s, H_term k t ω := by
            ext t ω; simp [Finset.sum_insert hb]
          rw [hadd_b]
          exact (hH_bi_term b).add ihb
      have hadd := hW.itoIntegral_add_indist hc (hH_bi_term a) hbi_s
      filter_upwards [(hM_term a).add ih, hadd] with ω h1 h2 (t : ℝ≥0)
      have h1t : coeff a * (if (a : ℕ) = 0 then 0 else hermiteProcess (a : ℕ) W t ω) +
          ∑ k ∈ s, coeff k * (if (k : ℕ) = 0 then 0 else hermiteProcess (k : ℕ) W t ω) =
          hW.itoIntegral (H_term a) t ω +
            hW.itoIntegral (fun t ω ↦ ∑ k ∈ s, H_term k t ω) t ω := h1 t
      have h2t : hW.itoIntegral (H_term a + fun t ω ↦ ∑ k ∈ s, H_term k t ω) t ω =
          hW.itoIntegral (H_term a) t ω +
            hW.itoIntegral (fun t ω ↦ ∑ k ∈ s, H_term k t ω) t ω := h2 t
      have heq_sum : (fun t ω ↦ ∑ k ∈ insert a s, H_term k t ω) =
          H_term a + fun t ω ↦ ∑ k ∈ s, H_term k t ω := by
        ext t ω; simp [Finset.sum_insert ha]
      rw [heq_sum, Finset.sum_insert ha, h1t, h2t]
  have hderiv_eq : (fun (s : ℝ≥0) ω ↦ deriv (Q (s : ℝ)) (W s ω)) =
      fun s ω ↦ ∑ k : Fin (n + 1), H_term k s ω := by
    ext s ω; simpa [H_term, hermiteProcess_apply] using deriv_heatPoly_eq_sum hcoeff (s : ℝ) (W s ω)
  have hlhs_eq : (fun (t : ℝ≥0) ω ↦ Q (t : ℝ) (W t ω) - ∫ ω', Q (t : ℝ) (W t ω') ∂P) =
      fun t ω ↦ ∑ k : Fin (n + 1), coeff k *
        (if (k : ℕ) = 0 then (0 : ℝ) else hermiteProcess (k : ℕ) W t ω) := by
    ext t ω
    rw [hcoeff (t : ℝ) (W t ω), hmean_eq t,
      ← Finset.add_sum_erase Finset.univ
        (fun k : Fin (n + 1) ↦ coeff k * scaledHermite k (t : ℝ) (W t ω)) (Finset.mem_univ 0),
      ← Finset.add_sum_erase Finset.univ
        (fun k : Fin (n + 1) ↦ coeff k * (if (k : ℕ) = 0 then 0 else hermiteProcess (k : ℕ) W t ω))
        (Finset.mem_univ 0)]
    simp only [Fin.val_zero, ↓reduceIte, mul_zero, zero_add, scaledHermite_zero, mul_one]
    have hrem :
        ∑ x ∈ Finset.univ.erase (0 : Fin (n + 1)),
            coeff x * scaledHermite (x : ℕ) (t : ℝ) (W t ω) =
          ∑ x ∈ Finset.univ.erase (0 : Fin (n + 1)),
            coeff x * (if (x : ℕ) = 0 then 0 else hermiteProcess (x : ℕ) W t ω) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn0 : (k : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      simp [hkn0, hermiteProcess_apply]
    rw [hrem]; ring
  rw [hlhs_eq, hderiv_eq]
  exact hsum_ind Finset.univ

end HeatPolyIto

/-! ### 3. Public martingale and predictable quadratic-variation theorems -/

section BrownianMartingaleAndQuadVar

/-- **Predictable quadratic variation and growth bound for backward heat polynomials (raw filtered
Brownian motion)**: given `hW : IsBrownianReal W P` and `hWF : IsFilteredPreBrownianReal ℱ W P`,
`1 ≤ n`, and `hQ : IsHeatPolynomialOfDegreeLE n Q`, the centered process
`M t ω = Q t (W t ω) - ∫ ω', Q t (W t ω') ∂P` is an `ℱ`-martingale admitting a strongly predictable
predictable quadratic variation `A` indistinguishable from
`itoQuadVar (fun s ω ↦ deriv (Q s) (W s ω))` satisfying the parabolic growth monotonicity
condition of degree `n - 1`. -/
theorem exists_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {n : ℕ} (hn : 1 ≤ n) {Q : ℝ → ℝ → ℝ} (hQ : IsHeatPolynomialOfDegreeLE n Q) :
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q (t : ℝ) (W t ω) - ∫ ω', Q (t : ℝ) (W t ω') ∂P
    let A_raw : ℝ≥0 → Ω → ℝ := itoQuadVar (fun s ω ↦ deriv (Q (s : ℝ)) (W s ω))
    (∀ t : ℝ≥0, Integrable (fun ω ↦ Q (t : ℝ) (W t ω)) P) ∧
    Martingale M ℱ P ∧
    ∃ A : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ A ∧ (A ≡ᵐ[P] A_raw) ∧
      IsPredictableQuadVar ℱ P M A ∧
      ∃ C > 0,
        (∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume)) ∧
        (∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A_raw t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W', hW'_pred, hW'_bm, hW'_filt, hW'_indist⟩ :=
    hWF.exists_isStronglyPredictable_isBrownianReal_indist hW.cont
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q (t : ℝ) (W t ω) - ∫ ω', Q (t : ℝ) (W t ω') ∂P
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q (t : ℝ) (W' t ω) - ∫ ω', Q (t : ℝ) (W' t ω') ∂P
  let H' : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv (Q (s : ℝ)) (W' s ω)
  let A : ℝ≥0 → Ω → ℝ := itoQuadVar H'
  let A_raw : ℝ≥0 → Ω → ℝ := itoQuadVar (fun s ω ↦ deriv (Q (s : ℝ)) (W s ω))
  have hQ_int (t : ℝ≥0) : Integrable (fun ω ↦ Q (t : ℝ) (W t ω)) P :=
    integrable_heatPoly_eval hW.toIsPreBrownianReal hQ t
  have hH'_bi : BrownianIntegrable ℱ P H' := memLp_deriv_heatPoly_prod hW'_filt hW'_pred hQ
  have hM'_eq : M' ≡ᵐ[P] hW'_filt.itoIntegral H' :=
    heatPoly_eq_itoIntegral_indist hW'_filt hW'_bm.cont hW'_pred hQ
  have hM_sa : StronglyAdapted ℱ M := fun t ↦ by
    obtain ⟨coeff, hcoeff⟩ := (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n Q).mp hQ
    have hQ_cont : Continuous (Q (t : ℝ)) := by
      have heq : Q (t : ℝ) = fun x ↦ ∑ k : Fin (n + 1), coeff k * scaledHermite k (t : ℝ) x :=
        funext (hcoeff (t : ℝ))
      rw [heq]
      exact (ContDiff.sum (s := Finset.univ) fun (k : Fin (n + 1)) _ ↦
        (contDiff_const (c := coeff k)).mul ((contDiff_scaledHermite (k : ℕ)).comp
          ((contDiff_const (c := (t : ℝ))).prodMk contDiff_id))).continuous
    exact (hQ_cont.stronglyMeasurable.comp_measurable (hWF.adapted t)).sub stronglyMeasurable_const
  have hMM'_ind : M ≡ᵐ[P] M' := by
    have hmean_eq (t : ℝ≥0) : ∫ ω', Q (t : ℝ) (W t ω') ∂P = ∫ ω', Q (t : ℝ) (W' t ω') ∂P :=
      integral_congr_ae ((hW'_indist.ae_eq_eval t).symm.mono fun ω hω ↦ by simp [hω])
    filter_upwards [hW'_indist] with ω hω t
    dsimp only [M, M']; rw [hω t, hmean_eq t]
  have hM_eq_I : M ≡ᵐ[P] hW'_filt.itoIntegral H' := hMM'_ind.trans hM'_eq
  have hM_mart : Martingale M ℱ P :=
    (hW'_filt.martingale_itoIntegral hW'_bm.cont hH'_bi).congr hM_sa
      fun t ↦ (hM_eq_I.ae_eq_eval t).symm
  have hqv : IsPredictableQuadVar ℱ P M A :=
    (hW'_filt.isPredictableQuadVar_itoIntegral hW'_bm.cont hH'_bi).congr
      (isStronglyPredictable_itoQuadVar hH'_bi.isStronglyPredictable).stronglyAdapted
      ((ae_continuous_itoQuadVar hH'_bi.locallyBrownianIntegrable).and
        (ae_monotone_itoQuadVar hH'_bi.locallyBrownianIntegrable))
      (fun t ↦ (hM_eq_I.ae_eq_eval t).symm) (fun _ ↦ EventuallyEq.rfl)
      (fun t ↦ (hM_sa t).pow 2)
  have hAA_ind : A ≡ᵐ[P] A_raw := by
    filter_upwards [hW'_indist] with ω hω t
    simp only [A, A_raw, itoQuadVar_apply, H']
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hω s]
  obtain ⟨C, hC, hbd⟩ := sq_deriv_le_of_isHeatPolynomialOfDegreeLE hn hQ
  have hanti_raw : ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A_raw t ω -
      C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume) :=
    hW.cont.mono fun _ hcω ↦ antitone_itoQuadVar_sub_of_le W hQ hbd hcω
  have hanti_A : ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
      C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume) := by
    filter_upwards [hanti_raw, hAA_ind] with ω hraw hAA s t hst
    simpa [hAA s, hAA t] using hraw hst
  refine ⟨hQ_int, hM_mart, A, isStronglyPredictable_itoQuadVar hH'_bi.isStronglyPredictable,
    hAA_ind, hqv, C, hC, hanti_A, hanti_raw⟩

/-- **Brownian martingale and literal predictable quadratic variation for heat polynomials**
(assuming `IsStronglyProgressive ℱ W` so `itoQuadVar (fun s ω ↦ deriv (Q s) (W s ω))` is
literally strongly adapted to `ℱ`): for `hW : IsBrownianReal W P`,
`hWF : IsFilteredPreBrownianReal ℱ W P`, `1 ≤ n`, and `hQ : IsHeatPolynomialOfDegreeLE n Q`,
`M t ω = Q t (W t ω) - ∫ ω', Q t (W t ω') ∂P` is an `ℱ`-martingale with predictable quadratic
variation `A t ω = itoQuadVar (fun s ω ↦ deriv (Q s) (W s ω)) t ω` satisfying the parabolic
growth bound of degree `n - 1`. -/
theorem martingale_and_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hW_prog : IsStronglyProgressive ℱ W)
    {n : ℕ} (hn : 1 ≤ n) {Q : ℝ → ℝ → ℝ} (hQ : IsHeatPolynomialOfDegreeLE n Q) :
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q (t : ℝ) (W t ω) - ∫ ω', Q (t : ℝ) (W t ω') ∂P
    let A : ℝ≥0 → Ω → ℝ := itoQuadVar (fun s ω ↦ deriv (Q (s : ℝ)) (W s ω))
    (∀ t : ℝ≥0, Integrable (fun ω ↦ Q (t : ℝ) (W t ω)) P) ∧
    Martingale M ℱ P ∧
    IsPredictableQuadVar ℱ P M A ∧
    ∃ C > 0, ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
      C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hQ_int, hM_mart, A', -, hAA', hqv', C, hC, -, hanti_raw⟩ :=
    exists_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE hW hWF hn hQ
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q (t : ℝ) (W t ω) - ∫ ω', Q (t : ℝ) (W t ω') ∂P
  let H_raw : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv (Q (s : ℝ)) (W s ω)
  let A : ℝ≥0 → Ω → ℝ := itoQuadVar H_raw
  have hH_prog : IsStronglyProgressive ℱ (fun s ω ↦ (H_raw s ω) ^ 2) := by
    obtain ⟨coeff, hcoeff⟩ := (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n Q).mp hQ
    intro T
    let : MeasurableSpace Ω := ℱ T
    have hW_T : Measurable (fun p : Iic T × Ω ↦ W p.1 p.2) := (hW_prog T).measurable
    have hsm_k (k : Fin (n + 1)) : StronglyMeasurable (fun p : Iic T × Ω ↦
        coeff k * match (k : ℕ) with
          | 0 => (0 : ℝ)
          | m + 1 => ((m + 1 : ℕ) : ℝ) * scaledHermite m (p.1 : ℝ) (W p.1 p.2)) := by
      by_cases hk0 : (k : ℕ) = 0
      · have heq : (fun p : Iic T × Ω ↦ coeff k * match (k : ℕ) with
            | 0 => (0 : ℝ)
            | m + 1 => ((m + 1 : ℕ) : ℝ) * scaledHermite m (p.1 : ℝ) (W p.1 p.2)) = 0 := by
          ext p; simp [hk0]
        rw [heq]; exact stronglyMeasurable_const
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have heq : (fun p : Iic T × Ω ↦ coeff k * match (k : ℕ) with
            | 0 => (0 : ℝ)
            | m + 1 => ((m + 1 : ℕ) : ℝ) * scaledHermite m (p.1 : ℝ) (W p.1 p.2)) =
            fun p : Iic T × Ω ↦ coeff k * (((m + 1 : ℕ) : ℝ) *
              scaledHermite m (p.1 : ℝ) (W p.1 p.2)) := by
          ext p; simp [hm]
        rw [heq]
        have hcont : Continuous (fun z : ℝ≥0 × ℝ ↦
            coeff k * (((m + 1 : ℕ) : ℝ) * scaledHermite m (z.1 : ℝ) z.2)) :=
          continuous_const.mul (continuous_const.mul
            ((contDiff_scaledHermite m).continuous.comp
              ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd)))
        have hfst : Measurable (fun p : Iic T × Ω ↦ (p.1 : ℝ≥0)) :=
          measurable_subtype_coe.comp measurable_fst
        exact (hcont.measurable.comp (hfst.prodMk hW_T)).stronglyMeasurable
    have hH_T : StronglyMeasurable (fun p : Iic T × Ω ↦ H_raw p.1 p.2) := by
      have heq : (fun p : Iic T × Ω ↦ H_raw p.1 p.2) =
          fun p : Iic T × Ω ↦ ∑ k : Fin (n + 1), coeff k *
            match (k : ℕ) with
            | 0 => 0
            | m + 1 => ((m + 1 : ℕ) : ℝ) * scaledHermite m (p.1 : ℝ) (W p.1 p.2) := by
        ext p; exact deriv_heatPoly_eq_sum hcoeff (p.1 : ℝ) (W p.1 p.2)
      rw [heq]; exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ hsm_k k
    exact hH_T.pow 2
  have hA_sa : StronglyAdapted ℱ A := by
    have hprog_int : IsStronglyProgressive ℱ A := by
      simpa only [A, itoQuadVar_def] using hH_prog.integral_Ioc nnvolume 0
    exact hprog_int.stronglyAdapted
  have hA_path : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω) := by
    filter_upwards [hqv'.ae_continuous_and_monotone, hAA'] with ω ⟨hcA, hmA⟩ hω
    refine ⟨hcA.congr (fun t ↦ hω t), fun s t hst ↦ ?_⟩
    simpa only [hω s, hω t] using hmA hst
  have hqv : IsPredictableQuadVar ℱ P M A :=
    hqv'.congr hA_sa hA_path (fun _ ↦ EventuallyEq.rfl) (fun t ↦ hAA'.ae_eq_eval t)
      (fun t ↦ (hM_mart.stronglyAdapted t).pow 2)
  exact ⟨hQ_int, hM_mart, hqv, C, hC, hanti_raw⟩

/-- Everywhere-continuous specialization of
`martingale_and_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE`: when every sample path of
`W` is continuous (and `W` is `ℱ`-adapted), `W` is strongly progressive on `ℱ`, so the literal
bracket `itoQuadVar (fun s ω ↦ deriv (Q s) (W s ω))` is a predictable quadratic variation. -/
theorem martingale_and_isPredictableQuadVar_of_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 1 ≤ n) {Q : ℝ → ℝ → ℝ} (hQ : IsHeatPolynomialOfDegreeLE n Q) :
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q (t : ℝ) (W t ω) - ∫ ω', Q (t : ℝ) (W t ω') ∂P
    let A : ℝ≥0 → Ω → ℝ := itoQuadVar (fun s ω ↦ deriv (Q (s : ℝ)) (W s ω))
    (∀ t : ℝ≥0, Integrable (fun ω ↦ Q (t : ℝ) (W t ω)) P) ∧
    Martingale M ℱ P ∧
    IsPredictableQuadVar ℱ P M A ∧
    ∃ C > 0, ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
      C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume) :=
  martingale_and_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE
    ⟨hW, .of_forall hc⟩ hWF
    (hWF.adapted.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hc ω).isRightContinuous)
    hn hQ

end BrownianMartingaleAndQuadVar


end Papers.arxiv_2108_06694

end
end

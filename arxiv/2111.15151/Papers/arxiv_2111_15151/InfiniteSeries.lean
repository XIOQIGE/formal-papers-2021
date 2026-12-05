module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Jongkyum Kwon, "On Some Summation Formulas", arXiv:2111.15151v1,
   https://arxiv.org/abs/2111.15151. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Multidimensional Unit-Cube Integrals and Infinite Alternating Odd-Power Series

This module formalizes the multidimensional unit-cube integral representation and infinite series
evaluation for alternating binomial sums of reciprocal odd powers.

## Main declarations

- `Papers.arxiv_2111_15151.unitCubeMeasure`,
  `Papers.arxiv_2111_15151.unitCubeMeasure_def`,
  `Papers.arxiv_2111_15151.instIsProbabilityMeasureUnitCubeMeasure`: product Lebesgue measure on
  the $m$-dimensional unit cube $(0, 1]^m$ as a probability measure on `Fin m → ℝ`.
- `Papers.arxiv_2111_15151.alternating_odd_pow_sum_eq_cube_integral`: expresses the finite
  alternating binomial sum $\sum_{k=0}^{n} \binom{n}{k} (-1)^k (2k + 1)^{-m}$ as the
  $m$-dimensional unit-cube integral $\int_{(0,1]^m} (1 - \prod_{i=1}^m x_i^2)^n \, dx$.
- `Papers.arxiv_2111_15151.alternating_odd_pow_sum_nonneg`: non-negativity of the finite
  alternating binomial sum for all $n, m \in \mathbb{N}$.
- `Papers.arxiv_2111_15151.hasSum_inv_mul_alternating_odd_pow_sum` and
  `Papers.arxiv_2111_15151.tsum_inv_mul_alternating_odd_pow_sum`: evaluates the infinite series
  $\sum_{n=0}^{\infty} \frac{1}{n + 1} \sum_{k=0}^{n+1} \binom{n+1}{k} (-1)^k (2k + 1)^{-m} = 2m$
  for every $m \in \mathbb{N}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.15151v1`), Section 2:
- Compiled Eqs. (9) (`\label{5}`), (12) (`\label{8}`), (19)–(20) (`\label{15}`–`\label{16}`),
  (26) (`\label{22}`), and (35) (`\label{31}`) (with index shift $n \mapsto n + 1$ for $n \ge 1$
  and dimension $m = r + 1 \ge 1$).
-/

public section

namespace Papers.arxiv_2111_15151

open MeasureTheory

/-- The Lebesgue product measure on the $m$-dimensional unit cube $(0, 1]^m \subseteq \mathbb{R}^m$.
-/
@[expose]
noncomputable def unitCubeMeasure (m : ℕ) : MeasureTheory.Measure (Fin m → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin m => MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))

/-- Unfolding lemma for `unitCubeMeasure`. -/
theorem unitCubeMeasure_def (m : ℕ) :
    unitCubeMeasure m =
      MeasureTheory.Measure.pi
        (fun _ : Fin m => MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  rfl

/-- The unit cube measure `unitCubeMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureUnitCubeMeasure (m : ℕ) :
    MeasureTheory.IsProbabilityMeasure (unitCubeMeasure m) := by
  have : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  rw [unitCubeMeasure_def]
  exact MeasureTheory.Measure.pi.instIsProbabilityMeasure _

private lemma integrable_term (n m k : ℕ) :
    Integrable
      (fun x : Fin m → ℝ ↦ ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * ∏ i : Fin m, x i ^ (2 * k))
      (unitCubeMeasure m) := by
  refine Integrable.const_mul ?_ _
  rw [unitCubeMeasure_def]
  exact Integrable.fintype_prod fun _ ↦ (continuous_pow (2 * k)).integrableOn_Ioc

private lemma one_sub_prod_sq_pow_eq_sum (n m : ℕ) (x : Fin m → ℝ) :
    (1 - ∏ i : Fin m, x i ^ 2) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * ∏ i : Fin m, x i ^ (2 * k) := by
  rw [sub_eq_neg_add, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow, one_pow, mul_one, ← Finset.prod_pow]
  simp_rw [← pow_mul, mul_comm 2 k]
  ring

private lemma integrable_one_sub_prod_sq_pow (n m : ℕ) :
    Integrable (fun x : Fin m → ℝ ↦ (1 - ∏ i : Fin m, x i ^ 2) ^ n) (unitCubeMeasure m) := by
  simp_rw [one_sub_prod_sq_pow_eq_sum]
  exact integrable_finsetSum _ fun k _ ↦ integrable_term n m k

/-- Expresses the finite alternating binomial sum of reciprocal odd powers as an integral over the
$m$-dimensional unit cube $(0, 1]^m$. -/
theorem alternating_odd_pow_sum_eq_cube_integral (n m : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ m) =
      ∫ x : Fin m → ℝ, (1 - ∏ i : Fin m, x i ^ 2) ^ n ∂(unitCubeMeasure m) := by
  simp_rw [one_sub_prod_sq_pow_eq_sum]
  rw [integral_finsetSum _ fun k _ ↦ integrable_term n m k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, unitCubeMeasure_def]
  have h_prod :
      ∫ x : Fin m → ℝ, ∏ i : Fin m, x i ^ (2 * k) ∂(Measure.pi
        (fun _ : Fin m ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))) =
        (∫ t : ℝ, t ^ (2 * k) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) ^ m := by
    simpa using integral_fintype_prod_eq_pow (ι := Fin m) (fun t : ℝ ↦ t ^ (2 * k))
      (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
  rw [h_prod]
  have hint : ∫ x : ℝ, x ^ (2 * k) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      1 / (2 * (k : ℝ) + 1) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  rw [hint, one_div_pow, mul_one_div]

private lemma ae_mem_unitCube (m : ℕ) :
    ∀ᵐ x ∂(unitCubeMeasure m), ∀ i : Fin m, x i ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  rw [unitCubeMeasure_def, ae_iff,
    show {a : Fin m → ℝ | a i ∉ Set.Ioc (0 : ℝ) 1} =
      Function.eval i ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ from rfl]
  exact Measure.pi_eval_preimage_null
    (fun _ : Fin m ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))
    (by simp [Measure.restrict_apply measurableSet_Ioc.compl])

private lemma ae_one_sub_prod_sq_mem_Ico (m : ℕ) :
    ∀ᵐ x ∂(unitCubeMeasure m),
      0 ≤ 1 - ∏ i : Fin m, x i ^ 2 ∧ 1 - ∏ i : Fin m, x i ^ 2 < 1 := by
  filter_upwards [ae_mem_unitCube m] with x hx
  have hpos : 0 < ∏ i : Fin m, x i ^ 2 :=
    Finset.prod_pos fun i _ ↦ sq_pos_of_pos (hx i).1
  have hle : ∏ i : Fin m, x i ^ 2 ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ sq_nonneg (x i)) fun i _ ↦
      pow_le_one₀ (hx i).1.le (hx i).2
  exact ⟨sub_nonneg.mpr hle, sub_lt_self 1 hpos⟩

/-- The finite alternating binomial sum of reciprocal odd powers is non-negative for all
$n, m \in \mathbb{N}$. -/
theorem alternating_odd_pow_sum_nonneg (n m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ m := by
  rw [alternating_odd_pow_sum_eq_cube_integral]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_one_sub_prod_sq_mem_Ico m] with x hx
  exact pow_nonneg hx.1 n

private lemma lintegral_neg_two_sum_log_unitCube (m : ℕ) :
    ∫⁻ x : Fin m → ℝ, ENNReal.ofReal (-2 * ∑ i : Fin m, Real.log (x i)) ∂(unitCubeMeasure m) =
      ENNReal.ofReal (2 * (m : ℝ)) := by
  let μ := unitCubeMeasure m
  have hμ : μ = Measure.pi (fun _ : Fin m ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    unitCubeMeasure_def m
  have hμ₀ : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  let g : (Fin m → ℝ) → ℝ := fun x ↦ -2 * ∑ i : Fin m, Real.log (x i)
  have hlog_ioc : Integrable Real.log (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  have hlog_int : ∀ i : Fin m, Integrable (fun x : Fin m → ℝ ↦ Real.log (x i)) μ := by
    intro i
    rw [hμ]
    exact integrable_comp_eval hlog_ioc
  have hg_int : Integrable g μ :=
    Integrable.const_mul (integrable_finsetSum _ fun i _ ↦ hlog_int i) _
  have hg_nonneg : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_mem_unitCube m] with x hx
    have hsum : ∑ i : Fin m, Real.log (x i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ Real.log_nonpos (hx i).1.le (hx i).2
    dsimp [g]
    nlinarith
  have hg_val : ∫ x, g x ∂μ = 2 * (m : ℝ) := by
    dsimp [g]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hlog_int i]
    have hlog : ∀ i : Fin m, ∫ x : Fin m → ℝ, Real.log (x i) ∂μ = -1 := by
      intro i
      have h_eval := integral_comp_eval (ι := Fin m) (X := fun _ ↦ ℝ)
        (μ := fun _ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) (i := i)
        hlog_ioc.aestronglyMeasurable
      rw [hμ, h_eval, ← intervalIntegral.integral_of_le zero_le_one, integral_log]
      simp
    simp [hlog]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg, hg_val]

/-- Evaluates the infinite series of scaled alternating binomial sums via `HasSum` to $2m$ for any
$m \in \mathbb{N}$. -/
theorem hasSum_inv_mul_alternating_odd_pow_sum (m : ℕ) :
    HasSum (fun n : ℕ => (1 / ((n : ℝ) + 1)) *
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ m)
      (2 * (m : ℝ)) := by
  let μ := unitCubeMeasure m
  let y : (Fin m → ℝ) → ℝ := fun x ↦ 1 - ∏ i : Fin m, x i ^ 2
  let f : ℕ → (Fin m → ℝ) → ℝ := fun n x ↦ (1 / ((n : ℝ) + 1)) * (y x) ^ (n + 1)
  have hf_int : ∀ n : ℕ, Integrable (f n) μ := fun n ↦
    (integrable_one_sub_prod_sq_pow (n + 1) m).const_mul _
  have hf_nonneg : ∀ n : ℕ, 0 ≤ᵐ[μ] f n := by
    intro n
    filter_upwards [ae_one_sub_prod_sq_mem_Ico m] with x hx
    exact mul_nonneg (by positivity) (pow_nonneg hx.1 (n + 1))
  have h_tonelli : ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal (f n x) ∂μ =
      ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ :=
    lintegral_tsum fun n ↦ (hf_int n).aemeasurable.ennreal_ofReal
  have h_rhs : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ =
      ENNReal.ofReal ((1 / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n + 2),
          ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ m) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (hf_nonneg n)]
    congr 1
    rw [integral_const_mul, ← alternating_odd_pow_sum_eq_cube_integral (n + 1) m]
  have h_lhs : ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal (f n x) ∂μ = ENNReal.ofReal (2 * (m : ℝ)) := by
    have h_ae_eq : (fun x ↦ ∑' n : ℕ, ENNReal.ofReal (f n x)) =ᵐ[μ]
        (fun x ↦ ENNReal.ofReal (-2 * ∑ i : Fin m, Real.log (x i))) := by
      filter_upwards [ae_mem_unitCube m, ae_one_sub_prod_sq_mem_Ico m] with x hx hy
      have habs : |y x| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
      have hhas : HasSum (fun n : ℕ ↦ f n x) (-Real.log (1 - y x)) := by
        simpa [f, div_eq_inv_mul] using Real.hasSum_pow_div_log_of_abs_lt_one habs
      have hnonneg : ∀ n : ℕ, 0 ≤ f n x := fun n ↦
        mul_nonneg (by positivity) (pow_nonneg hy.1 (n + 1))
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hhas.summable, hhas.tsum_eq]
      congr 1
      have h1y : 1 - y x = ∏ i : Fin m, x i ^ 2 := by simp [y]
      rw [h1y, Real.log_prod (fun i _ ↦ pow_ne_zero 2 (hx i).1.ne')]
      simp_rw [Real.log_pow, Nat.cast_ofNat]
      rw [← Finset.mul_sum]
      ring
    rw [lintegral_congr_ae h_ae_eq, lintegral_neg_two_sum_log_unitCube]
  let a : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) *
    ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ m
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦
    mul_nonneg (by positivity) (alternating_odd_pow_sum_nonneg (n + 1) m)
  have h_tsum_ennreal : ∑' n : ℕ, ENNReal.ofReal (a n) = ENNReal.ofReal (2 * (m : ℝ)) := by
    rw [show (∑' n : ℕ, ENNReal.ofReal (a n)) = ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ from
      tsum_congr fun n ↦ (h_rhs n).symm, ← h_tonelli, h_lhs]
  have ha_summable : Summable a := by
    have hne : ∑' n : ℕ, ((a n).toNNReal : ENNReal) ≠ ⊤ :=
      h_tsum_ennreal ▸ ENNReal.ofReal_ne_top
    have hb0 : Summable fun n : ℕ ↦ (a n).toNNReal :=
      (ENNReal.tsum_coe_ne_top_iff_summable (f := fun n ↦ (a n).toNNReal)).mp hne
    have hb : Summable fun n : ℕ ↦ ((a n).toNNReal : ℝ) :=
      NNReal.summable_coe.mpr hb0
    simpa [Real.coe_toNNReal _ (ha_nonneg _)] using hb
  have h_tsum_eq : ∑' n : ℕ, a n = 2 * (m : ℝ) := by
    have h1 : ENNReal.ofReal (∑' n : ℕ, a n) = ENNReal.ofReal (2 * (m : ℝ)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_summable, h_tsum_ennreal]
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha_nonneg) (by positivity)).mp h1
  exact h_tsum_eq ▸ ha_summable.hasSum

/-- Evaluates the infinite series of scaled alternating binomial sums via `tsum` to $2m$ for any
$m \in \mathbb{N}$. -/
theorem tsum_inv_mul_alternating_odd_pow_sum (m : ℕ) :
    (∑' n : ℕ, (1 / ((n : ℝ) + 1)) *
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ m) =
      2 * (m : ℝ) :=
  (hasSum_inv_mul_alternating_odd_pow_sum m).tsum_eq

end Papers.arxiv_2111_15151

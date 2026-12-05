module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2111_01433.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2111_01433.WeakSolution

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Test-Function Derivative Bounds and Space-Time Comparison Profiles

Pointwise derivative bounds, product-measure `ε`-Young and Hölder helpers, and space-time
comparison profiles `G₁, …, G₄` supporting the test-function blow-up proof for
`u_{tt} - Δu - (1 + t)^{-β} Δu_t = |u|^p` on `(0, T) × ℝⁿ`.

## Main declarations

* `conjExp`: Hölder conjugate exponent `p' = p / (p - 1)`.
* `cutoffSpatialExp`, `cutoffTemporalExp`: sufficiently large cutoff exponents `ℓ, η`.
* `weakTestDtt_blowUpTestFun_abs_le`, `weakTestLap_blowUpTestFun_abs_le`,
  `damping_weakTestLapDt_blowUpTestFun_abs_le`: pointwise derivative bounds weighted by `ψ^{1/p}`.
* `young_prod_bound`, `holder_prod_bound`: space-time `ε`-Young and Hölder bounds.
* `compFun1`, `compFun2`, `compFun3`, `compFun4`: space-time comparison profiles and their `p'`
  integral bounds.

## Source correspondence

* Equations `\eqref{3}`–`\eqref{9}` in Section 4 (`\label{bmain}`) of `arXiv:2111.01433v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2111_01433

/-! ### Conjugate exponent, cutoff powers, and Euclidean ball volume bound -/

/-- Hölder conjugate exponent `p' = p / (p - 1)` for `p > 1`. -/
@[expose] def conjExp (p : ℝ) : ℝ := p / (p - 1)

/-- Unfolding lemma for `conjExp`. -/
theorem conjExp_def (p : ℝ) : conjExp p = p / (p - 1) := rfl

/-- Positivity of the conjugate exponent `p' = p / (p - 1)` when `1 < p`. -/
theorem conjExp_pos {p : ℝ} (hp : 1 < p) : 0 < conjExp p := by
  dsimp only [conjExp]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  positivity

/-- `p` and `conjExp p` are Hölder conjugate exponents for `1 < p`. -/
theorem holderConjugate_conjExp {p : ℝ} (hp : 1 < p) : p.HolderConjugate (conjExp p) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  dsimp only [conjExp]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp
  ring

/-- Spatial cutoff exponent `ℓ = ⌈2 p'⌉ + 2`. -/
@[expose] def cutoffSpatialExp (p : ℝ) : ℕ := Nat.ceil (2 * conjExp p) + 2

/-- Unfolding lemma for `cutoffSpatialExp`. -/
theorem cutoffSpatialExp_def (p : ℝ) : cutoffSpatialExp p = Nat.ceil (2 * conjExp p) + 2 := rfl

/-- Temporal cutoff exponent `η = max 3 (⌈2 p'⌉ + 2)`. -/
@[expose] def cutoffTemporalExp (p : ℝ) : ℕ := max 3 (Nat.ceil (2 * conjExp p) + 2)

/-- Unfolding lemma for `cutoffTemporalExp`. -/
theorem cutoffTemporalExp_def (p : ℝ) :
    cutoffTemporalExp p = max 3 (Nat.ceil (2 * conjExp p) + 2) := rfl

/-- Lower bound `2 ≤ cutoffSpatialExp p`. -/
theorem two_le_cutoffSpatialExp (p : ℝ) : 2 ≤ cutoffSpatialExp p := by
  dsimp only [cutoffSpatialExp]; omega

/-- Lower bound `3 ≤ cutoffTemporalExp p`. -/
theorem three_le_cutoffTemporalExp (p : ℝ) : 3 ≤ cutoffTemporalExp p :=
  le_max_left 3 _

private lemma two_mul_conjExp_le_cutoffSpatialExp (p : ℝ) :
    2 * conjExp p ≤ (cutoffSpatialExp p : ℝ) := by
  dsimp only [cutoffSpatialExp]
  push_cast
  linarith [Nat.le_ceil (2 * conjExp p)]

private lemma two_mul_conjExp_le_cutoffTemporalExp (p : ℝ) :
    2 * conjExp p ≤ (cutoffTemporalExp p : ℝ) := by
  have h1 : 2 * conjExp p ≤ (cutoffSpatialExp p : ℝ) := two_mul_conjExp_le_cutoffSpatialExp p
  have h2 : (cutoffSpatialExp p : ℝ) ≤ (cutoffTemporalExp p : ℝ) := by
    exact_mod_cast le_max_right 3 (Nat.ceil (2 * conjExp p) + 2)
  exact h1.trans h2

private lemma rpow_sub_nat_le_rpow_div {a p : ℝ} {k q : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 1 < p) (hq : 1 ≤ q) (hkq : (q : ℝ) * conjExp p ≤ (k : ℝ)) :
    a ^ (k - q) ≤ a ^ ((k : ℝ) / p) := by
  have hcp : 0 < conjExp p := conjExp_pos hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hk_gt_q : (q : ℝ) < (k : ℝ) := by
    have h1 : (q : ℝ) * 1 < (q : ℝ) * conjExp p := by
      have : 1 < conjExp p := (holderConjugate_conjExp hp).symm.lt
      exact mul_lt_mul_of_pos_left this hq_pos
    linarith
  have hkq_nat : q < k := by exact_mod_cast hk_gt_q
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [zero_pow (by omega), Real.zero_rpow (div_pos hk_pos hp0).ne']
  · rw [← Real.rpow_natCast a (k - q)]
    refine Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 ?_
    have hconj := (holderConjugate_conjExp hp).inv_add_inv_eq_one
    have hq_le : (q : ℝ) ≤ (k : ℝ) / conjExp p := (le_div_iff₀ hcp).mpr hkq
    have hdiv : (k : ℝ) / p = (k : ℝ) - (k : ℝ) / conjExp p := by
      have h1 : (k : ℝ) * (p⁻¹ + (conjExp p)⁻¹) = (k : ℝ) * 1 := congrArg ((k : ℝ) * ·) hconj
      simp only [div_eq_mul_inv] at h1 ⊢
      linarith
    rw [hdiv, Nat.cast_sub hkq_nat.le]
    linarith

private lemma rpow_nat_le_rpow_div {a p : ℝ} {k : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 1 < p) (hk : 1 ≤ k) :
    a ^ k ≤ a ^ ((k : ℝ) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [zero_pow (by omega), Real.zero_rpow (div_pos hk_pos hp0).ne']
  · rw [← Real.rpow_natCast a k]
    refine Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 ?_
    exact div_le_self (Nat.cast_nonneg k) hp.le

/-- Dimensional volume constant bounding `vol(B(0, R)) ≤ ballVolumeConst n * R^n`. -/
@[expose] def ballVolumeConst (n : ℕ) : ℝ :=
  max 1 (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1))

/-- Unfolding lemma for `ballVolumeConst`. -/
theorem ballVolumeConst_def (n : ℕ) :
    ballVolumeConst n = max 1 (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) := rfl

/-- Positivity of `ballVolumeConst n`. -/
theorem ballVolumeConst_pos (n : ℕ) : 0 < ballVolumeConst n :=
  lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

private lemma volume_closedBall_toReal_le {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    (volume (Metric.closedBall (0 : Space n) R)).toReal ≤ ballVolumeConst n * R ^ n := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
  have hG : 0 ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
    have hpi : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
    have hgam : 0 ≤ Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_nonneg_of_nonneg (by positivity)
    positivity
  rw [ENNReal.toReal_ofReal hG, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (pow_nonneg hR n)

/-! ### Pointwise bounds on derivatives of `blowUpTestFun` -/

/-- Spatial annulus `{x ∈ ℝⁿ : T^d / 2 ≤ ‖x‖ ≤ T^d}` containing `supp(Δ ψ₁)`. -/
@[expose] def spatialAnnulus (n : ℕ) (T d : ℝ) : Set (Space n) :=
  {x : Space n | T ^ d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ T ^ d}

/-- Unfolding lemma for `spatialAnnulus`. -/
theorem spatialAnnulus_def (n : ℕ) (T d : ℝ) :
    spatialAnnulus n T d = {x : Space n | T ^ d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ T ^ d} := rfl

/-- Measurability of `spatialAnnulus n T d`. -/
theorem measurableSet_spatialAnnulus (n : ℕ) (T d : ℝ) :
    MeasurableSet (spatialAnnulus n T d) :=
  (measurableSet_Ici.preimage measurable_norm).inter
    (measurableSet_Iic.preimage measurable_norm)

private lemma spatialAnnulus_subset_closedBall (n : ℕ) (T d : ℝ) :
    spatialAnnulus n T d ⊆ Metric.closedBall (0 : Space n) (T ^ d) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2

private lemma rpow_neg_one_sq {T : ℝ} (hT : 0 < T) : (T⁻¹) ^ 2 = T ^ (-2 : ℝ) := by
  rw [← Real.rpow_neg_one T, ← Real.rpow_natCast (T ^ (-1 : ℝ)) 2, ← Real.rpow_mul hT.le]
  norm_num

private lemma rpow_neg_sq {T : ℝ} (hT : 0 < T) (d : ℝ) : (T ^ (-d)) ^ 2 = T ^ (-2 * d) := by
  rw [← Real.rpow_natCast (T ^ (-d)) 2, ← Real.rpow_mul hT.le]
  ring_nf

private lemma one_add_rpow_neg_le_of_mem_Icc {T β t : ℝ} (hT : 1 < T) (ht : t ∈ Icc (T / 2) T) :
    (1 + t) ^ (-β) ≤ (2 : ℝ) ^ |β| * T ^ (-β) := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  by_cases hβ : 0 ≤ β
  · rw [abs_of_nonneg hβ]
    have h1 : (1 + t) ^ (-β) ≤ (T / 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [ht.1]) (by linarith)
    have h2 : (T / 2) ^ (-β) = (2⁻¹ * T) ^ (-β) := by ring_nf
    rw [h2, Real.mul_rpow (by positivity) hT0.le, ← Real.rpow_neg_one (2 : ℝ),
      ← Real.rpow_mul (by positivity)] at h1
    simpa only [neg_one_mul, neg_neg] using h1
  · push Not at hβ
    rw [abs_of_neg hβ]
    have h1 : (1 + t) ^ (-β) ≤ (2 * T) ^ (-β) :=
      Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) (by linarith)
    rwa [Real.mul_rpow (by positivity) hT0.le] at h1

/-- Pointwise bound on `|∂_{tt} ψ|` in terms of `ψ^{1/p}` and `T^{-2}`. -/
theorem weakTestDtt_blowUpTestFun_abs_le {n : ℕ} {T d p M₁ M₂ : ℝ} (hT : 1 < T) (hp : 1 < p)
    (hbd₁ : ∀ r, |deriv cutoffProfile r| ≤ M₁)
    (hbd₂ : ∀ r, |iteratedDeriv 2 cutoffProfile r| ≤ M₂)
    (t : ℝ) (x : Space n) (ht : t ∈ Ioo 0 T) :
    |weakTestDtt (blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p)) t x| ≤
      blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p) (t, x) ^ (1 / p) *
        (((cutoffTemporalExp p : ℝ) * M₂ +
            (cutoffTemporalExp p : ℝ) * ((cutoffTemporalExp p : ℝ) - 1) * M₁ ^ 2) *
          T ^ (-2 : ℝ) * (Icc (T / 2) T).indicator 1 t *
          (Metric.closedBall (0 : Space n) (T ^ d)).indicator 1 x) := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hbd₁ 0)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hbd₂ 0)
  let ℓ := cutoffSpatialExp p
  let η := cutoffTemporalExp p
  let C₁ : ℝ := (η : ℝ) * M₂ + (η : ℝ) * ((η : ℝ) - 1) * M₁ ^ 2
  have hη3 : 3 ≤ η := three_le_cutoffTemporalExp p
  have hℓ2 : 2 ≤ ℓ := two_le_cutoffSpatialExp p
  have hη_ge : (3 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη3
  have hη_sub : 0 ≤ (η : ℝ) * ((η : ℝ) - 1) := by nlinarith
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  change _ ≤ _ * (C₁ * _ * _ * _)
  have hT0 : 0 < T := zero_lt_one.trans hT
  by_cases hmem : (T / 2 ≤ |t| ∧ |t| ≤ T) ∧ ‖x‖ < T ^ d
  · have ht_icc : t ∈ Icc (T / 2) T := by
      rw [abs_of_pos ht.1] at hmem; exact hmem.1
    have hx_ball : x ∈ Metric.closedBall (0 : Space n) (T ^ d) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hmem.2.le
    rw [weakTestDtt_blowUpTestFun_eq T d (by omega), abs_mul,
      abs_of_nonneg (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ)]
    have hψ₁ : spatialCutoff n T d x ^ ℓ ≤ (spatialCutoff n T d x ^ ℓ) ^ (1 / p) := by
      rw [← Real.rpow_natCast (spatialCutoff n T d x) ℓ,
        ← Real.rpow_mul (spatialCutoff_nonneg n T d x), mul_one_div, Real.rpow_natCast]
      exact rpow_nat_le_rpow_div (spatialCutoff_nonneg n T d x) (spatialCutoff_le_one n T d x)
        hp (by omega)
    have h2η : (2 : ℕ) * conjExp p ≤ (η : ℝ) := by
      simpa only [Nat.cast_ofNat] using two_mul_conjExp_le_cutoffTemporalExp p
    have h1η : (1 : ℕ) * conjExp p ≤ (η : ℝ) := by
      rw [Nat.cast_one]
      have h2η' := two_mul_conjExp_le_cutoffTemporalExp p
      nlinarith [conjExp_pos hp]
    have hψ₂1 : temporalCutoff T t ^ (η - 1) ≤ (temporalCutoff T t ^ η) ^ (1 / p) := by
      rw [← Real.rpow_natCast (temporalCutoff T t) η,
        ← Real.rpow_mul (temporalCutoff_nonneg T t), mul_one_div]
      exact rpow_sub_nat_le_rpow_div (temporalCutoff_nonneg T t) (temporalCutoff_le_one T t)
        hp le_rfl h1η
    have hψ₂2 : temporalCutoff T t ^ (η - 2) ≤ (temporalCutoff T t ^ η) ^ (1 / p) := by
      rw [← Real.rpow_natCast (temporalCutoff T t) η,
        ← Real.rpow_mul (temporalCutoff_nonneg T t), mul_one_div]
      exact rpow_sub_nat_le_rpow_div (temporalCutoff_nonneg T t) (temporalCutoff_le_one T t)
        hp (by decide) h2η
    have hd1 : |deriv (temporalCutoff T) t| ^ 2 ≤ M₁ ^ 2 * T ^ (-2 : ℝ) := by
      rw [deriv_temporalCutoff, abs_mul, abs_of_pos (inv_pos.mpr hT0), mul_pow,
        rpow_neg_one_sq hT0, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hbd₁ _) 2) (Real.rpow_nonneg hT0.le _)
    have hd2 : |iteratedDeriv 2 (temporalCutoff T) t| ≤ M₂ * T ^ (-2 : ℝ) := by
      rw [iteratedDeriv_two_temporalCutoff, abs_mul, abs_of_nonneg (sq_nonneg _),
        rpow_neg_one_sq hT0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd₂ _) (Real.rpow_nonneg hT0.le _)
    have ha : 0 ≤ (η : ℝ) * temporalCutoff T t ^ (η - 1) :=
      mul_nonneg (by positivity) (pow_nonneg (temporalCutoff_nonneg T t) _)
    have hb : 0 ≤ (η : ℝ) * ((η : ℝ) - 1) * temporalCutoff T t ^ (η - 2) :=
      mul_nonneg hη_sub (pow_nonneg (temporalCutoff_nonneg T t) _)
    have habs1 :
        abs ((η : ℝ) * temporalCutoff T t ^ (η - 1) * iteratedDeriv 2 (temporalCutoff T) t) =
          (η : ℝ) * temporalCutoff T t ^ (η - 1) * |iteratedDeriv 2 (temporalCutoff T) t| := by
      rw [abs_mul, abs_of_nonneg ha]
    have habs2 :
        abs ((η : ℝ) * ((η : ℝ) - 1) * temporalCutoff T t ^ (η - 2) *
          deriv (temporalCutoff T) t ^ 2) =
        (η : ℝ) * ((η : ℝ) - 1) * temporalCutoff T t ^ (η - 2) *
          |deriv (temporalCutoff T) t| ^ 2 := by
      rw [abs_mul, abs_of_nonneg hb, abs_sq, sq_abs]
    have hterm1 :
        (η : ℝ) * temporalCutoff T t ^ (η - 1) * |iteratedDeriv 2 (temporalCutoff T) t| ≤
          (η : ℝ) * (temporalCutoff T t ^ η) ^ (1 / p) * (M₂ * T ^ (-2 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hψ₂1 (by positivity)) hd2 (abs_nonneg _)
        (mul_nonneg (by positivity)
          (Real.rpow_nonneg (pow_nonneg (temporalCutoff_nonneg T t) η) _))
    have hterm2 :
        (η : ℝ) * ((η : ℝ) - 1) * temporalCutoff T t ^ (η - 2) *
          |deriv (temporalCutoff T) t| ^ 2 ≤
        (η : ℝ) * ((η : ℝ) - 1) * (temporalCutoff T t ^ η) ^ (1 / p) *
          (M₁ ^ 2 * T ^ (-2 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hψ₂2 hη_sub) hd1 (sq_nonneg _)
        (mul_nonneg hη_sub (Real.rpow_nonneg (pow_nonneg (temporalCutoff_nonneg T t) η) _))
    have htime :
        abs ((η : ℝ) * temporalCutoff T t ^ (η - 1) * iteratedDeriv 2 (temporalCutoff T) t +
          (η : ℝ) * ((η : ℝ) - 1) * temporalCutoff T t ^ (η - 2) *
            deriv (temporalCutoff T) t ^ 2) ≤
        (temporalCutoff T t ^ η) ^ (1 / p) * (C₁ * T ^ (-2 : ℝ)) := by
      calc
        abs ((η : ℝ) * temporalCutoff T t ^ (η - 1) * iteratedDeriv 2 (temporalCutoff T) t +
            (η : ℝ) * ((η : ℝ) - 1) * temporalCutoff T t ^ (η - 2) *
              deriv (temporalCutoff T) t ^ 2)
          ≤ abs ((η : ℝ) * temporalCutoff T t ^ (η - 1) * iteratedDeriv 2 (temporalCutoff T) t) +
              abs ((η : ℝ) * ((η : ℝ) - 1) * temporalCutoff T t ^ (η - 2) *
                deriv (temporalCutoff T) t ^ 2) := abs_add_le _ _
        _ = (η : ℝ) * temporalCutoff T t ^ (η - 1) * |iteratedDeriv 2 (temporalCutoff T) t| +
              (η : ℝ) * ((η : ℝ) - 1) * temporalCutoff T t ^ (η - 2) *
                |deriv (temporalCutoff T) t| ^ 2 := by rw [habs1, habs2]
        _ ≤ (η : ℝ) * (temporalCutoff T t ^ η) ^ (1 / p) * (M₂ * T ^ (-2 : ℝ)) +
              (η : ℝ) * ((η : ℝ) - 1) * (temporalCutoff T t ^ η) ^ (1 / p) *
                (M₁ ^ 2 * T ^ (-2 : ℝ)) := add_le_add hterm1 hterm2
        _ = (temporalCutoff T t ^ η) ^ (1 / p) * (C₁ * T ^ (-2 : ℝ)) := by
            dsimp only [C₁]; ring
    rw [blowUpTestFun_def,
      Real.mul_rpow (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ)
        (pow_nonneg (temporalCutoff_nonneg T t) η),
      indicator_of_mem ht_icc, indicator_of_mem hx_ball]
    simp only [Pi.one_apply, mul_one]
    calc
      spatialCutoff n T d x ^ ℓ *
          abs ((η : ℝ) * temporalCutoff T t ^ (η - 1) * iteratedDeriv 2 (temporalCutoff T) t +
            (η : ℝ) * ((η : ℝ) - 1) * temporalCutoff T t ^ (η - 2) *
              deriv (temporalCutoff T) t ^ 2)
        ≤ (spatialCutoff n T d x ^ ℓ) ^ (1 / p) *
            ((temporalCutoff T t ^ η) ^ (1 / p) * (C₁ * T ^ (-2 : ℝ))) :=
          mul_le_mul hψ₁ htime (abs_nonneg _)
            (Real.rpow_nonneg (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ) _)
      _ = (spatialCutoff n T d x ^ ℓ) ^ (1 / p) * (temporalCutoff T t ^ η) ^ (1 / p) *
            (C₁ * T ^ (-2 : ℝ)) := by ring
  · have hor : ¬ (T / 2 ≤ |t| ∧ |t| ≤ T) ∨ T ^ d ≤ ‖x‖ := by
      rw [not_and_or, not_lt] at hmem; exact hmem
    rw [weakTestDtt_blowUpTestFun_eq_zero_of_notMem hT0 (by omega) (by omega) hor, abs_zero]
    have h1 : 0 ≤ blowUpTestFun n T d ℓ η (t, x) ^ (1 / p) :=
      Real.rpow_nonneg (blowUpTestFun_nonneg n T d ℓ η (t, x)) _
    have h2 : 0 ≤ (Icc (T / 2) T).indicator (1 : ℝ → ℝ) t :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) t
    have h3 : 0 ≤ (Metric.closedBall (0 : Space n) (T ^ d)).indicator (1 : Space n → ℝ) x :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have h4 : 0 ≤ T ^ (-2 : ℝ) := Real.rpow_nonneg hT0.le _
    positivity

private lemma spatialLaplacianFactor_abs_le {n : ℕ} {T d p Mg MΔ : ℝ} (hT : 1 < T) (hp : 1 < p)
    (hbdg : ∀ x : Space n, ‖∇ (baseSpatialCutoff n) x‖ ≤ Mg)
    (hbdΔ : ∀ x : Space n, |Δ (baseSpatialCutoff n) x| ≤ MΔ) (x : Space n) :
    abs ((cutoffSpatialExp p : ℝ) * ((cutoffSpatialExp p : ℝ) - 1) *
        spatialCutoff n T d x ^ (cutoffSpatialExp p - 2) *
        ‖∇ (spatialCutoff n T d) x‖ ^ 2 +
      (cutoffSpatialExp p : ℝ) * spatialCutoff n T d x ^ (cutoffSpatialExp p - 1) *
        Δ (spatialCutoff n T d) x) ≤
    (spatialCutoff n T d x ^ cutoffSpatialExp p) ^ (1 / p) *
      (((cutoffSpatialExp p : ℝ) * ((cutoffSpatialExp p : ℝ) - 1) * Mg ^ 2 +
          (cutoffSpatialExp p : ℝ) * MΔ) *
        T ^ (-2 * d) * (spatialAnnulus n T d).indicator 1 x) := by
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hbdg 0)
  have hMΔ : 0 ≤ MΔ := (abs_nonneg _).trans (hbdΔ 0)
  let ℓ := cutoffSpatialExp p
  let C₂ : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Mg ^ 2 + (ℓ : ℝ) * MΔ
  have hℓ2 : 2 ≤ ℓ := two_le_cutoffSpatialExp p
  have hℓ_ge : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hℓ_sub : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  change _ ≤ _ * (C₂ * _ * _)
  have hT0 : 0 < T := zero_lt_one.trans hT
  by_cases hx : T ^ d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ T ^ d
  · have hx_ann : x ∈ spatialAnnulus n T d := hx
    have h2ℓ : (2 : ℕ) * conjExp p ≤ (ℓ : ℝ) := by
      simpa only [Nat.cast_ofNat] using two_mul_conjExp_le_cutoffSpatialExp p
    have h1ℓ : (1 : ℕ) * conjExp p ≤ (ℓ : ℝ) := by
      rw [Nat.cast_one]
      have h2ℓ' := two_mul_conjExp_le_cutoffSpatialExp p
      nlinarith [conjExp_pos hp]
    have hψ₁1 : spatialCutoff n T d x ^ (ℓ - 1) ≤ (spatialCutoff n T d x ^ ℓ) ^ (1 / p) := by
      rw [← Real.rpow_natCast (spatialCutoff n T d x) ℓ,
        ← Real.rpow_mul (spatialCutoff_nonneg n T d x), mul_one_div]
      exact rpow_sub_nat_le_rpow_div (spatialCutoff_nonneg n T d x) (spatialCutoff_le_one n T d x)
        hp le_rfl h1ℓ
    have hψ₁2 : spatialCutoff n T d x ^ (ℓ - 2) ≤ (spatialCutoff n T d x ^ ℓ) ^ (1 / p) := by
      rw [← Real.rpow_natCast (spatialCutoff n T d x) ℓ,
        ← Real.rpow_mul (spatialCutoff_nonneg n T d x), mul_one_div]
      exact rpow_sub_nat_le_rpow_div (spatialCutoff_nonneg n T d x) (spatialCutoff_le_one n T d x)
        hp (by decide) h2ℓ
    have hgrad : ‖∇ (spatialCutoff n T d) x‖ ^ 2 ≤ Mg ^ 2 * T ^ (-2 * d) := by
      rw [norm_gradient_spatialCutoff hT0 x, mul_pow, rpow_neg_sq hT0 d, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hbdg _) 2) (Real.rpow_nonneg hT0.le _)
    have hlap : |Δ (spatialCutoff n T d) x| ≤ MΔ * T ^ (-2 * d) := by
      rw [laplacian_spatialCutoff n T d x, abs_mul, abs_of_nonneg (sq_nonneg _),
        rpow_neg_sq hT0 d, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbdΔ _) (Real.rpow_nonneg hT0.le _)
    have ha : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) :=
      mul_nonneg hℓ_sub (pow_nonneg (spatialCutoff_nonneg n T d x) _)
    have hb : 0 ≤ (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) :=
      mul_nonneg (by positivity) (pow_nonneg (spatialCutoff_nonneg n T d x) _)
    have habs1 :
        abs ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
          ‖∇ (spatialCutoff n T d) x‖ ^ 2) =
        (ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
          ‖∇ (spatialCutoff n T d) x‖ ^ 2 :=
      abs_of_nonneg (mul_nonneg ha (sq_nonneg _))
    have habs2 :
        abs ((ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * Δ (spatialCutoff n T d) x) =
          (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * |Δ (spatialCutoff n T d) x| := by
      rw [abs_mul, abs_of_nonneg hb]
    have hterm1 :
        (ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
          ‖∇ (spatialCutoff n T d) x‖ ^ 2 ≤
        (ℓ : ℝ) * ((ℓ : ℝ) - 1) * (spatialCutoff n T d x ^ ℓ) ^ (1 / p) *
          (Mg ^ 2 * T ^ (-2 * d)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hψ₁2 hℓ_sub) hgrad (sq_nonneg _)
        (mul_nonneg hℓ_sub (Real.rpow_nonneg (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ) _))
    have hterm2 :
        (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * |Δ (spatialCutoff n T d) x| ≤
          (ℓ : ℝ) * (spatialCutoff n T d x ^ ℓ) ^ (1 / p) * (MΔ * T ^ (-2 * d)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hψ₁1 (by positivity)) hlap (abs_nonneg _)
        (mul_nonneg (by positivity)
          (Real.rpow_nonneg (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ) _))
    rw [indicator_of_mem hx_ann, Pi.one_apply, mul_one]
    calc
      abs ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
          ‖∇ (spatialCutoff n T d) x‖ ^ 2 +
        (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * Δ (spatialCutoff n T d) x)
        ≤ abs ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
            ‖∇ (spatialCutoff n T d) x‖ ^ 2) +
          abs ((ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * Δ (spatialCutoff n T d) x) :=
            abs_add_le _ _
      _ = (ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
            ‖∇ (spatialCutoff n T d) x‖ ^ 2 +
          (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * |Δ (spatialCutoff n T d) x| := by
          rw [habs1, habs2]
      _ ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) * (spatialCutoff n T d x ^ ℓ) ^ (1 / p) *
            (Mg ^ 2 * T ^ (-2 * d)) +
          (ℓ : ℝ) * (spatialCutoff n T d x ^ ℓ) ^ (1 / p) * (MΔ * T ^ (-2 * d)) :=
          add_le_add hterm1 hterm2
      _ = (spatialCutoff n T d x ^ ℓ) ^ (1 / p) * (C₂ * T ^ (-2 * d)) := by
          dsimp only [C₂]; ring
  · rw [gradient_spatialCutoff_eq_zero_of_notMem hT0 hx,
      laplacian_spatialCutoff_eq_zero_of_notMem hT0 hx]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, abs_zero]
    have h1 : 0 ≤ (spatialCutoff n T d x ^ ℓ) ^ (1 / p) :=
      Real.rpow_nonneg (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ) _
    have h2 : 0 ≤ T ^ (-2 * d) := Real.rpow_nonneg hT0.le _
    have h3 : 0 ≤ (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) x
    positivity

/-- Pointwise bound on `|Δ_x ψ|` in terms of `ψ^{1/p}` and `T^{-2d}`. -/
theorem weakTestLap_blowUpTestFun_abs_le {n : ℕ} {T d p Mg MΔ : ℝ} (hT : 1 < T) (hp : 1 < p)
    (hbdg : ∀ x : Space n, ‖∇ (baseSpatialCutoff n) x‖ ≤ Mg)
    (hbdΔ : ∀ x : Space n, |Δ (baseSpatialCutoff n) x| ≤ MΔ)
    (t : ℝ) (x : Space n) (ht : t ∈ Ioo 0 T) :
    |weakTestLap (blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p)) t x| ≤
      blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p) (t, x) ^ (1 / p) *
        (((cutoffSpatialExp p : ℝ) * ((cutoffSpatialExp p : ℝ) - 1) * Mg ^ 2 +
            (cutoffSpatialExp p : ℝ) * MΔ) *
          T ^ (-2 * d) * (Icc 0 T).indicator 1 t *
          (spatialAnnulus n T d).indicator 1 x) := by
  let ℓ := cutoffSpatialExp p
  let η := cutoffTemporalExp p
  let C₂ : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Mg ^ 2 + (ℓ : ℝ) * MΔ
  have hℓ2 : 2 ≤ ℓ := two_le_cutoffSpatialExp p
  have hη3 : 3 ≤ η := three_le_cutoffTemporalExp p
  change _ ≤ _ * (C₂ * _ * _ * _)
  rw [weakTestLap_blowUpTestFun_eq T d hℓ2 t x, abs_mul,
    abs_of_nonneg (pow_nonneg (temporalCutoff_nonneg T t) η), blowUpTestFun_def,
    Real.mul_rpow (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ)
      (pow_nonneg (temporalCutoff_nonneg T t) η),
    indicator_of_mem (Ioo_subset_Icc_self ht), Pi.one_apply, mul_one]
  have hψ₂ : temporalCutoff T t ^ η ≤ (temporalCutoff T t ^ η) ^ (1 / p) := by
    rw [← Real.rpow_natCast (temporalCutoff T t) η,
      ← Real.rpow_mul (temporalCutoff_nonneg T t), mul_one_div, Real.rpow_natCast]
    exact rpow_nat_le_rpow_div (temporalCutoff_nonneg T t) (temporalCutoff_le_one T t) hp (by omega)
  calc
    temporalCutoff T t ^ η *
        abs ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
          ‖∇ (spatialCutoff n T d) x‖ ^ 2 +
        (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * Δ (spatialCutoff n T d) x)
      ≤ (temporalCutoff T t ^ η) ^ (1 / p) *
          ((spatialCutoff n T d x ^ ℓ) ^ (1 / p) *
            (C₂ * T ^ (-2 * d) * (spatialAnnulus n T d).indicator 1 x)) :=
        mul_le_mul hψ₂ (spatialLaplacianFactor_abs_le (T := T) (d := d) hT hp hbdg hbdΔ x)
          (abs_nonneg _) (Real.rpow_nonneg (pow_nonneg (temporalCutoff_nonneg T t) η) _)
    _ = (spatialCutoff n T d x ^ ℓ) ^ (1 / p) * (temporalCutoff T t ^ η) ^ (1 / p) *
          (C₂ * T ^ (-2 * d) * (spatialAnnulus n T d).indicator 1 x) := by ring

/-- Uniform spatial bound on `|Δ_x ψ(0, x)|` of order `O(T^{-2d})`. -/
theorem weakTestLap_blowUpTestFun_zero_abs_le {n : ℕ} {T d p Mg MΔ : ℝ} (hT : 1 < T) (hp : 1 < p)
    (hbdg : ∀ x : Space n, ‖∇ (baseSpatialCutoff n) x‖ ≤ Mg)
    (hbdΔ : ∀ x : Space n, |Δ (baseSpatialCutoff n) x| ≤ MΔ) (x : Space n) :
    |weakTestLap (blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p)) 0 x| ≤
      ((cutoffSpatialExp p : ℝ) * ((cutoffSpatialExp p : ℝ) - 1) * Mg ^ 2 +
        (cutoffSpatialExp p : ℝ) * MΔ) * T ^ (-2 * d) := by
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hbdg 0)
  have hMΔ : 0 ≤ MΔ := (abs_nonneg _).trans (hbdΔ 0)
  let ℓ := cutoffSpatialExp p
  let η := cutoffTemporalExp p
  let C₂ : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Mg ^ 2 + (ℓ : ℝ) * MΔ
  have hℓ2 : 2 ≤ ℓ := two_le_cutoffSpatialExp p
  have hℓ_ge : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hℓ_sub : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hT0 : 0 < T := zero_lt_one.trans hT
  change _ ≤ C₂ * _
  rw [weakTestLap_blowUpTestFun_eq T d hℓ2 0 x, temporalCutoff_zero, one_pow, one_mul]
  have h1 : (spatialCutoff n T d x ^ ℓ) ^ (1 / p) ≤ 1 :=
    Real.rpow_le_one (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ)
      (pow_le_one₀ (spatialCutoff_nonneg n T d x) (spatialCutoff_le_one n T d x))
      (by positivity)
  have h2 : (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x ≤ 1 :=
    indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x
  have h3 : 0 ≤ C₂ * T ^ (-2 * d) := mul_nonneg hC₂ (Real.rpow_nonneg hT0.le _)
  have h4 : 0 ≤ (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) x
  calc
    abs ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
        ‖∇ (spatialCutoff n T d) x‖ ^ 2 +
      (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * Δ (spatialCutoff n T d) x)
      ≤ (spatialCutoff n T d x ^ ℓ) ^ (1 / p) *
          (C₂ * T ^ (-2 * d) * (spatialAnnulus n T d).indicator 1 x) :=
        spatialLaplacianFactor_abs_le (T := T) (d := d) hT hp hbdg hbdΔ x
    _ ≤ 1 * (C₂ * T ^ (-2 * d) * 1) := by gcongr
    _ = C₂ * T ^ (-2 * d) := by ring

/-- Pointwise bound on `(1 + t)^{-β} |Δ_x ∂_t ψ|` in terms of `ψ^{1/p}` and
`T^{-β - 1 - 2d}`. -/
theorem damping_weakTestLapDt_blowUpTestFun_abs_le {n : ℕ} {T d β p M₁ Mg MΔ : ℝ}
    (hT : 1 < T) (hp : 1 < p)
    (hbd₁ : ∀ r, |deriv cutoffProfile r| ≤ M₁)
    (hbdg : ∀ x : Space n, ‖∇ (baseSpatialCutoff n) x‖ ≤ Mg)
    (hbdΔ : ∀ x : Space n, |Δ (baseSpatialCutoff n) x| ≤ MΔ)
    (t : ℝ) (x : Space n) (ht : t ∈ Ioo 0 T) :
    (1 + t) ^ (-β) *
      |weakTestLapDt (blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p)) t x| ≤
    blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p) (t, x) ^ (1 / p) *
      ((2 : ℝ) ^ |β| * ((cutoffTemporalExp p : ℝ) * M₁ *
          ((cutoffSpatialExp p : ℝ) * ((cutoffSpatialExp p : ℝ) - 1) * Mg ^ 2 +
            (cutoffSpatialExp p : ℝ) * MΔ)) *
        T ^ (-β - 1 - 2 * d) * (Icc (T / 2) T).indicator 1 t *
        (spatialAnnulus n T d).indicator 1 x) := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hbd₁ 0)
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hbdg 0)
  have hMΔ : 0 ≤ MΔ := (abs_nonneg _).trans (hbdΔ 0)
  have hsp := spatialLaplacianFactor_abs_le (T := T) (d := d) hT hp hbdg hbdΔ
  let ℓ := cutoffSpatialExp p
  let η := cutoffTemporalExp p
  let C₂ : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Mg ^ 2 + (ℓ : ℝ) * MΔ
  let C₃ : ℝ := (2 : ℝ) ^ |β| * ((η : ℝ) * M₁ * C₂)
  have hℓ2 : 2 ≤ ℓ := two_le_cutoffSpatialExp p
  have hη3 : 3 ≤ η := three_le_cutoffTemporalExp p
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hℓ_ge : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hℓ_sub : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  change _ ≤ _ * (C₃ * _ * _ * _)
  by_cases ht_ann : T / 2 ≤ |t| ∧ |t| ≤ T
  · have ht_icc : t ∈ Icc (T / 2) T := by
      rw [abs_of_pos ht.1] at ht_ann; exact ht_ann
    have h1η : (1 : ℕ) * conjExp p ≤ (η : ℝ) := by
      have h2η := two_mul_conjExp_le_cutoffTemporalExp p
      rw [Nat.cast_one]
      nlinarith [conjExp_pos hp]
    have hψ₂1 : temporalCutoff T t ^ (η - 1) ≤ (temporalCutoff T t ^ η) ^ (1 / p) := by
      rw [← Real.rpow_natCast (temporalCutoff T t) η,
        ← Real.rpow_mul (temporalCutoff_nonneg T t), mul_one_div]
      exact rpow_sub_nat_le_rpow_div (temporalCutoff_nonneg T t) (temporalCutoff_le_one T t)
        hp le_rfl h1η
    have hd : |deriv (temporalCutoff T) t| ≤ M₁ * T ^ (-1 : ℝ) := by
      rw [deriv_temporalCutoff, abs_mul, abs_of_pos (inv_pos.mpr hT0), Real.rpow_neg_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd₁ _) (inv_nonneg.mpr hT0.le)
    have hdt_bound :
        abs ((η : ℝ) * temporalCutoff T t ^ (η - 1) * deriv (temporalCutoff T) t) ≤
          (temporalCutoff T t ^ η) ^ (1 / p) * ((η : ℝ) * M₁ * T ^ (-1 : ℝ)) := by
      have ha : 0 ≤ (η : ℝ) * temporalCutoff T t ^ (η - 1) :=
        mul_nonneg (by positivity) (pow_nonneg (temporalCutoff_nonneg T t) _)
      rw [abs_mul, abs_of_nonneg ha]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hψ₂1 (by positivity)) hd (abs_nonneg _)
        (mul_nonneg (by positivity)
          (Real.rpow_nonneg (pow_nonneg (temporalCutoff_nonneg T t) η) _))).trans_eq ?_
      ring
    have hdamp := one_add_rpow_neg_le_of_mem_Icc (β := β) hT ht_icc
    have hexp : T ^ (-β) * T ^ (-1 : ℝ) * T ^ (-2 * d) = T ^ (-β - 1 - 2 * d) := by
      rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]; ring_nf
    rw [weakTestLapDt_blowUpTestFun_eq T d hℓ2 t x, abs_mul, blowUpTestFun_def,
      Real.mul_rpow (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ)
        (pow_nonneg (temporalCutoff_nonneg T t) η),
      indicator_of_mem ht_icc, Pi.one_apply, mul_one]
    have hsp' := hsp x
    change abs ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
        ‖∇ (spatialCutoff n T d) x‖ ^ 2 +
      (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * Δ (spatialCutoff n T d) x) ≤
      (spatialCutoff n T d x ^ ℓ) ^ (1 / p) *
        (C₂ * T ^ (-2 * d) * (spatialAnnulus n T d).indicator 1 x) at hsp'
    have hdt_nn :
        0 ≤ (temporalCutoff T t ^ η) ^ (1 / p) * ((η : ℝ) * M₁ * T ^ (-1 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg (pow_nonneg (temporalCutoff_nonneg T t) η) _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hT0.le _))
    calc
      (1 + t) ^ (-β) *
          (abs ((η : ℝ) * temporalCutoff T t ^ (η - 1) * deriv (temporalCutoff T) t) *
            abs ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * spatialCutoff n T d x ^ (ℓ - 2) *
              ‖∇ (spatialCutoff n T d) x‖ ^ 2 +
            (ℓ : ℝ) * spatialCutoff n T d x ^ (ℓ - 1) * Δ (spatialCutoff n T d) x))
        ≤ ((2 : ℝ) ^ |β| * T ^ (-β)) *
            (((temporalCutoff T t ^ η) ^ (1 / p) * ((η : ℝ) * M₁ * T ^ (-1 : ℝ))) *
              ((spatialCutoff n T d x ^ ℓ) ^ (1 / p) *
                (C₂ * T ^ (-2 * d) * (spatialAnnulus n T d).indicator 1 x))) := by
          gcongr
      _ = (spatialCutoff n T d x ^ ℓ) ^ (1 / p) * (temporalCutoff T t ^ η) ^ (1 / p) *
            ((2 : ℝ) ^ |β| * ((η : ℝ) * M₁ * C₂) * (T ^ (-β) * T ^ (-1 : ℝ) * T ^ (-2 * d)) *
              (spatialAnnulus n T d).indicator 1 x) := by ring
      _ = (spatialCutoff n T d x ^ ℓ) ^ (1 / p) * (temporalCutoff T t ^ η) ^ (1 / p) *
            (C₃ * T ^ (-β - 1 - 2 * d) * (spatialAnnulus n T d).indicator 1 x) := by
          dsimp only [C₃]; rw [hexp]
  · rw [weakTestLapDt_blowUpTestFun_eq_zero_of_notMem hT0 (by omega) (Or.inl ht_ann),
      abs_zero, mul_zero]
    have h1 : 0 ≤ blowUpTestFun n T d ℓ η (t, x) ^ (1 / p) :=
      Real.rpow_nonneg (blowUpTestFun_nonneg n T d ℓ η (t, x)) _
    have h2 : 0 ≤ (Icc (T / 2) T).indicator (1 : ℝ → ℝ) t :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) t
    have h3 : 0 ≤ (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have h4 : 0 ≤ T ^ (-β - 1 - 2 * d) := Real.rpow_nonneg hT0.le _
    positivity

/-! ### Product-measure `ε`-Young, Hölder, and indicator-integral helpers -/

/-- Finite space-time product measure `(volume.restrict (0, T)) × volume` on `(0, T) × ℝⁿ`. -/
@[expose] def prodMeas (n : ℕ) (T : ℝ) : Measure (ℝ × Space n) :=
  (volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))

/-- Unfolding lemma for `prodMeas`. -/
theorem prodMeas_def (n : ℕ) (T : ℝ) :
    prodMeas n T = (volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n)) := rfl

/-- Global space-time product measure `(volume.restrict (0, ∞)) × volume` on `(0, ∞) × ℝⁿ`. -/
@[expose] def globalProdMeas (n : ℕ) : Measure (ℝ × Space n) :=
  (volume.restrict (Ioi 0)).prod (volume : Measure (Space n))

/-- Unfolding lemma for `globalProdMeas`. -/
theorem globalProdMeas_def (n : ℕ) :
    globalProdMeas n = (volume.restrict (Ioi 0)).prod (volume : Measure (Space n)) := rfl

/-- Product-measure `ε`-Young inequality with `ε = 1/8` absorbing `|u|^p ψ`. -/
theorem young_prod_bound {n : ℕ} {T p : ℝ} (hp : 1 < p)
    {u : ℝ → Space n → ℝ} {ψ f g : ℝ × Space n → ℝ}
    (hψ_nonneg : ∀ q, 0 ≤ ψ q)
    (hf_int : Integrable f (prodMeas n T))
    (hup_int : Integrable (fun q ↦ |u q.1 q.2| ^ p * ψ q) (prodMeas n T))
    (hgp_int : Integrable (fun q ↦ g q ^ conjExp p) (prodMeas n T))
    (hg_nonneg : ∀ q, 0 ≤ g q)
    (hpt : ∀ᵐ q ∂(prodMeas n T), f q ≤ |u q.1 q.2| * ψ q ^ (1 / p) * g q) :
    ∫ q, f q ∂(prodMeas n T) ≤
      (1 / 8 : ℝ) * ∫ q, |u q.1 q.2| ^ p * ψ q ∂(prodMeas n T) +
        ((p / 8) ^ (-(conjExp p / p)) / conjExp p) *
          ∫ q, g q ^ conjExp p ∂(prodMeas n T) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcp : 0 < conjExp p := conjExp_pos hp
  have hconj := holderConjugate_conjExp hp
  let c : ℝ := (p / 8) ^ (1 / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hc_pow : c ^ p = p / 8 := by
    dsimp only [c]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hcinv_pow : (c⁻¹) ^ conjExp p = (p / 8) ^ (-(conjExp p / p)) := by
    dsimp only [c]
    rw [← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
    ring_nf
  have hdom : ∀ᵐ q ∂(prodMeas n T),
      f q ≤ (1 / 8 : ℝ) * (|u q.1 q.2| ^ p * ψ q) +
        ((p / 8) ^ (-(conjExp p / p)) / conjExp p) * g q ^ conjExp p := by
    filter_upwards [hpt] with q hq
    have hA : 0 ≤ c * (|u q.1 q.2| * ψ q ^ (1 / p)) :=
      mul_nonneg hc_pos.le (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hψ_nonneg q) _))
    have hB : 0 ≤ c⁻¹ * g q := mul_nonneg (inv_nonneg.mpr hc_pos.le) (hg_nonneg q)
    have hy := Real.young_inequality_of_nonneg hA hB hconj
    have hAB : (c * (|u q.1 q.2| * ψ q ^ (1 / p))) * (c⁻¹ * g q) =
        |u q.1 q.2| * ψ q ^ (1 / p) * g q := by
      have : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
      calc
        (c * (|u q.1 q.2| * ψ q ^ (1 / p))) * (c⁻¹ * g q)
          = (c * c⁻¹) * (|u q.1 q.2| * ψ q ^ (1 / p) * g q) := by ring
        _ = |u q.1 q.2| * ψ q ^ (1 / p) * g q := by rw [this, one_mul]
    have hAp : (c * (|u q.1 q.2| * ψ q ^ (1 / p))) ^ p / p =
        (1 / 8 : ℝ) * (|u q.1 q.2| ^ p * ψ q) := by
      rw [Real.mul_rpow hc_pos.le (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hψ_nonneg q) _)),
        Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (hψ_nonneg q) _),
        ← Real.rpow_mul (hψ_nonneg q), one_div_mul_cancel hp0.ne', Real.rpow_one, hc_pow]
      field_simp
    have hBq : (c⁻¹ * g q) ^ conjExp p / conjExp p =
        ((p / 8) ^ (-(conjExp p / p)) / conjExp p) * g q ^ conjExp p := by
      rw [Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (hg_nonneg q), hcinv_pow]
      ring
    linarith [hq, hAB, hAp, hBq]
  have hint_rhs := (hup_int.const_mul (1 / 8 : ℝ)).add
    (hgp_int.const_mul ((p / 8) ^ (-(conjExp p / p)) / conjExp p))
  refine (integral_mono_ae hf_int hint_rhs hdom).trans_eq ?_
  have hadd := integral_add (hup_int.const_mul (1 / 8 : ℝ))
    (hgp_int.const_mul ((p / 8) ^ (-(conjExp p / p)) / conjExp p))
  simp only [integral_const_mul] at hadd
  exact hadd

/-- Product-measure Hölder inequality for nonnegative measurable functions. -/
theorem holder_prod_bound {n : ℕ} {T p : ℝ} (hp : 1 < p)
    {f g h : ℝ × Space n → ℝ}
    (hf0 : ∀ q, 0 ≤ f q) (hg0 : ∀ q, 0 ≤ g q)
    (hf_meas : AEStronglyMeasurable f (prodMeas n T))
    (hg_meas : AEStronglyMeasurable g (prodMeas n T))
    (hfp_int : Integrable (fun q ↦ f q ^ p) (prodMeas n T))
    (hgp_int : Integrable (fun q ↦ g q ^ conjExp p) (prodMeas n T))
    (hh_int : Integrable h (prodMeas n T))
    (hpt : ∀ᵐ q ∂(prodMeas n T), h q ≤ f q * g q) :
    ∫ q, h q ∂(prodMeas n T) ≤
      (∫ q, f q ^ p ∂(prodMeas n T)) ^ (1 / p) *
        (∫ q, g q ^ conjExp p ∂(prodMeas n T)) ^ (1 / conjExp p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcp : 0 < conjExp p := conjExp_pos hp
  have hflp : MemLp f (ENNReal.ofReal p) (prodMeas n T) := by
    rw [← integrable_norm_rpow_iff hf_meas (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    exact hfp_int.congr
      (Eventually.of_forall fun q ↦ by dsimp only; rw [Real.norm_of_nonneg (hf0 q)])
  have hglp : MemLp g (ENNReal.ofReal (conjExp p)) (prodMeas n T) := by
    rw [← integrable_norm_rpow_iff hg_meas (ENNReal.ofReal_pos.mpr hcp).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hcp.le]
    exact hgp_int.congr
      (Eventually.of_forall fun q ↦ by dsimp only; rw [Real.norm_of_nonneg (hg0 q)])
  have := (holderConjugate_conjExp hp).ennrealOfReal
  have hmul_int : Integrable (fun q ↦ f q * g q) (prodMeas n T) :=
    hflp.integrable_mul hglp
  exact (integral_mono_ae hh_int hmul_int hpt).trans
    (integral_mul_le_Lp_mul_Lq_of_nonneg (holderConjugate_conjExp hp)
      (Eventually.of_forall hf0) (Eventually.of_forall hg0) hflp hglp)

private lemma integrable_indicator_closedBall (n : ℕ) (R : ℝ) :
    Integrable ((Metric.closedBall (0 : Space n) R).indicator (1 : Space n → ℝ)) volume :=
  (integrableOn_const
    (hs := (isCompact_closedBall (0 : Space n) R).measure_lt_top.ne)).integrable_indicator
    measurableSet_closedBall

private lemma integrable_indicator_annulus (n : ℕ) (T d : ℝ) :
    Integrable ((spatialAnnulus n T d).indicator (1 : Space n → ℝ)) volume := by
  have hmeas := measurableSet_spatialAnnulus n T d
  exact (integrable_indicator_closedBall n (T ^ d)).mono'
    ((aemeasurable_const.indicator hmeas).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg
        (indicator_nonneg (f := (1 : Space n → ℝ)) (fun _ _ ↦ zero_le_one) x)]
      exact indicator_le_indicator_of_subset (spatialAnnulus_subset_closedBall n T d)
        (fun _ ↦ zero_le_one) x)

private lemma integral_indicator_closedBall_le {n : ℕ} (hn : 1 ≤ n) {T d : ℝ} (hT : 0 < T) :
    ∫ x : Space n, (Metric.closedBall (0 : Space n) (T ^ d)).indicator (1 : Space n → ℝ) x ≤
      ballVolumeConst n * T ^ ((n : ℝ) * d) := by
  rw [integral_indicator measurableSet_closedBall]
  simp only [Pi.one_apply, integral_const, MeasurableSet.univ, Measure.restrict_apply,
    univ_inter, smul_eq_mul, mul_one, Measure.real]
  have hTd : 0 ≤ T ^ d := Real.rpow_nonneg hT.le d
  refine (volume_closedBall_toReal_le hn hTd).trans_eq ?_
  rw [← Real.rpow_natCast (T ^ d) n, ← Real.rpow_mul hT.le, mul_comm d (n : ℝ)]

private lemma integral_indicator_annulus_le {n : ℕ} (hn : 1 ≤ n) {T d : ℝ} (hT : 0 < T) :
    ∫ x : Space n, (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x ≤
      ballVolumeConst n * T ^ ((n : ℝ) * d) := by
  have hle : ∫ x : Space n, (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x ≤
      ∫ x : Space n, (Metric.closedBall (0 : Space n) (T ^ d)).indicator (1 : Space n → ℝ) x :=
    integral_mono (integrable_indicator_annulus n T d)
      (integrable_indicator_closedBall n (T ^ d))
      (fun x ↦ indicator_le_indicator_of_subset (spatialAnnulus_subset_closedBall n T d)
        (fun _ ↦ zero_le_one) x)
  exact hle.trans (integral_indicator_closedBall_le hn hT)

private lemma integrable_indicator_Icc_Ioo (a b T : ℝ) :
    Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) (volume.restrict (Ioo 0 T)) :=
  (integrable_const (1 : ℝ)).indicator measurableSet_Icc

private lemma integral_indicator_Icc_Ioo_le (a b : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioo 0 T, (Icc a b).indicator (1 : ℝ → ℝ) t ≤ T := by
  have hle : ∫ t in Ioo 0 T, (Icc a b).indicator (1 : ℝ → ℝ) t ≤ ∫ _ in Ioo 0 T, (1 : ℝ) :=
    integral_mono (integrable_indicator_Icc_Ioo a b T) (integrable_const (1 : ℝ))
      (fun t ↦ indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) t)
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hT.le]

/-- Integrability of `t ↦ (1 + t)^γ` on `(0, T)`. -/
theorem integrable_one_add_rpow_Ioo (γ T : ℝ) :
    Integrable (fun t : ℝ ↦ (1 + t) ^ γ) (volume.restrict (Ioo 0 T)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ γ) (Icc 0 T) :=
    ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
      fun _ ht ↦ Or.inl (by linarith [ht.1])
  exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Interval integrability of `t ↦ (1 + t)^γ` on `0..T`. -/
theorem intervalIntegrable_one_add_rpow {T : ℝ} (hT : 0 < T) (γ : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 + t) ^ γ) volume 0 T := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ γ) (Icc 0 T) :=
    ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
      fun _ ht ↦ Or.inl (by linarith [ht.1])
  exact hcont.intervalIntegrable_of_Icc hT.le

/-- Almost everywhere `q.1 ∈ (0, T)` under `prodMeas n T`. -/
theorem prodMeas_ae_fst_mem_Ioo (n : ℕ) (T : ℝ) :
    ∀ᵐ q ∂(prodMeas n T), q.1 ∈ Ioo 0 T := by
  rw [prodMeas, ← Measure.restrict_univ (μ := (volume : Measure (Space n))),
    Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)]
  exact Eventually.of_forall fun _ hq ↦ hq.1

/-- Almost everywhere `q.1 ∈ (0, ∞)` under `globalProdMeas n`. -/
theorem globalProdMeas_ae_fst_mem_Ioi (n : ℕ) :
    ∀ᵐ q ∂(globalProdMeas n), q.1 ∈ Ioi (0 : ℝ) := by
  rw [globalProdMeas, ← Measure.restrict_univ (μ := (volume : Measure (Space n))),
    Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
  exact Eventually.of_forall fun _ hq ↦ hq.1

/-! ### Reusable comparison functions `G₁..G₄` and their `p'`-integrals -/

/-- Comparison profile `G₁` controlling the `∂_{tt} ψ` term in the test-function bound. -/
@[expose] def compFun1 (n : ℕ) (T d C₁ : ℝ) (q : ℝ × Space n) : ℝ :=
  C₁ * T ^ (-2 : ℝ) * (Icc (T / 2) T).indicator 1 q.1 *
    (Metric.closedBall (0 : Space n) (T ^ d)).indicator 1 q.2

/-- Comparison profile `G₂` controlling the `Δ_x ψ` term in the test-function bound. -/
@[expose] def compFun2 (n : ℕ) (T d C₂ : ℝ) (q : ℝ × Space n) : ℝ :=
  C₂ * T ^ (-2 * d) * (Icc 0 T).indicator 1 q.1 *
    (spatialAnnulus n T d).indicator 1 q.2

/-- Comparison profile `G₃` controlling the `(1 + t)^{-β} Δ_x ∂_t ψ` term. -/
@[expose] def compFun3 (n : ℕ) (T d β C₃ : ℝ) (q : ℝ × Space n) : ℝ :=
  C₃ * T ^ (-β - 1 - 2 * d) * (Icc (T / 2) T).indicator 1 q.1 *
    (spatialAnnulus n T d).indicator 1 q.2

/-- Comparison profile `G₄` controlling the `β (1 + t)^{-(β+1)} Δ_x ψ` term. -/
@[expose] def compFun4 (n : ℕ) (T d β C₄ : ℝ) (q : ℝ × Space n) : ℝ :=
  C₄ * T ^ (-2 * d) * (1 + q.1) ^ (-(β + 1)) * (Icc 0 T).indicator 1 q.1 *
    (spatialAnnulus n T d).indicator 1 q.2

/-- Unfolding lemma for `compFun1`. -/
theorem compFun1_def (n : ℕ) (T d C₁ : ℝ) (q : ℝ × Space n) :
    compFun1 n T d C₁ q =
      C₁ * T ^ (-2 : ℝ) * (Icc (T / 2) T).indicator 1 q.1 *
        (Metric.closedBall (0 : Space n) (T ^ d)).indicator 1 q.2 := rfl

/-- Unfolding lemma for `compFun2`. -/
theorem compFun2_def (n : ℕ) (T d C₂ : ℝ) (q : ℝ × Space n) :
    compFun2 n T d C₂ q =
      C₂ * T ^ (-2 * d) * (Icc 0 T).indicator 1 q.1 *
        (spatialAnnulus n T d).indicator 1 q.2 := rfl

/-- Unfolding lemma for `compFun3`. -/
theorem compFun3_def (n : ℕ) (T d β C₃ : ℝ) (q : ℝ × Space n) :
    compFun3 n T d β C₃ q =
      C₃ * T ^ (-β - 1 - 2 * d) * (Icc (T / 2) T).indicator 1 q.1 *
        (spatialAnnulus n T d).indicator 1 q.2 := rfl

/-- Unfolding lemma for `compFun4`. -/
theorem compFun4_def (n : ℕ) (T d β C₄ : ℝ) (q : ℝ × Space n) :
    compFun4 n T d β C₄ q =
      C₄ * T ^ (-2 * d) * (1 + q.1) ^ (-(β + 1)) * (Icc 0 T).indicator 1 q.1 *
        (spatialAnnulus n T d).indicator 1 q.2 := rfl

/-- Nonnegativity of `compFun1`. -/
theorem compFun1_nonneg {n : ℕ} {T d C₁ : ℝ} (hT : 0 < T) (hC₁ : 0 ≤ C₁)
    (q : ℝ × Space n) : 0 ≤ compFun1 n T d C₁ q := by
  dsimp only [compFun1]
  have : 0 ≤ (Icc (T / 2) T).indicator (1 : ℝ → ℝ) q.1 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) q.1
  have : 0 ≤ (Metric.closedBall (0 : Space n) (T ^ d)).indicator (1 : Space n → ℝ) q.2 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) q.2
  have : 0 ≤ T ^ (-2 : ℝ) := Real.rpow_nonneg hT.le _
  positivity

/-- Nonnegativity of `compFun2`. -/
theorem compFun2_nonneg {n : ℕ} {T d C₂ : ℝ} (hT : 0 < T) (hC₂ : 0 ≤ C₂)
    (q : ℝ × Space n) : 0 ≤ compFun2 n T d C₂ q := by
  dsimp only [compFun2]
  have : 0 ≤ (Icc 0 T).indicator (1 : ℝ → ℝ) q.1 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) q.1
  have : 0 ≤ (spatialAnnulus n T d).indicator (1 : Space n → ℝ) q.2 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) q.2
  have : 0 ≤ T ^ (-2 * d) := Real.rpow_nonneg hT.le _
  positivity

/-- Nonnegativity of `compFun3`. -/
theorem compFun3_nonneg {n : ℕ} {T d β C₃ : ℝ} (hT : 0 < T) (hC₃ : 0 ≤ C₃)
    (q : ℝ × Space n) : 0 ≤ compFun3 n T d β C₃ q := by
  dsimp only [compFun3]
  have : 0 ≤ (Icc (T / 2) T).indicator (1 : ℝ → ℝ) q.1 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) q.1
  have : 0 ≤ (spatialAnnulus n T d).indicator (1 : Space n → ℝ) q.2 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) q.2
  have : 0 ≤ T ^ (-β - 1 - 2 * d) := Real.rpow_nonneg hT.le _
  positivity

/-- Nonnegativity of `compFun4`. -/
theorem compFun4_nonneg {n : ℕ} {T d β C₄ : ℝ} (hT : 0 < T) (hC₄ : 0 ≤ C₄)
    (q : ℝ × Space n) : 0 ≤ compFun4 n T d β C₄ q := by
  dsimp only [compFun4]
  by_cases hq1 : q.1 ∈ Icc 0 T
  · rw [indicator_of_mem hq1, Pi.one_apply, mul_one]
    have : 0 ≤ (spatialAnnulus n T d).indicator (1 : Space n → ℝ) q.2 :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) q.2
    have : 0 ≤ T ^ (-2 * d) := Real.rpow_nonneg hT.le _
    have : 0 ≤ (1 + q.1) ^ (-(β + 1)) := Real.rpow_nonneg (by linarith [hq1.1]) _
    positivity
  · simp [hq1]

private lemma compFun1_rpow_eq {n : ℕ} {T d p C₁ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hC₁ : 0 ≤ C₁) (q : ℝ × Space n) :
    compFun1 n T d C₁ q ^ conjExp p =
      (C₁ ^ conjExp p * T ^ (-2 * conjExp p)) *
        ((Icc (T / 2) T).indicator 1 q.1 *
          (Metric.closedBall (0 : Space n) (T ^ d)).indicator 1 q.2) := by
  have hcp := conjExp_pos hp
  dsimp only [compFun1]
  have h1 : ((Icc (T / 2) T).indicator (1 : ℝ → ℝ) q.1) ^ conjExp p =
      (Icc (T / 2) T).indicator 1 q.1 := by
    by_cases hq1 : q.1 ∈ Icc (T / 2) T <;> simp [hq1, Real.one_rpow, Real.zero_rpow hcp.ne']
  have h2 : ((Metric.closedBall (0 : Space n) (T ^ d)).indicator (1 : Space n → ℝ) q.2) ^
      conjExp p = (Metric.closedBall (0 : Space n) (T ^ d)).indicator 1 q.2 := by
    by_cases hq2 : q.2 ∈ Metric.closedBall (0 : Space n) (T ^ d) <;>
      simp [hq2, Real.one_rpow, Real.zero_rpow hcp.ne']
  have ha1 : 0 ≤ C₁ * T ^ (-2 : ℝ) := mul_nonneg hC₁ (Real.rpow_nonneg hT.le _)
  have ha2 : 0 ≤ (Icc (T / 2) T).indicator (1 : ℝ → ℝ) q.1 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have ha3 : 0 ≤ (Metric.closedBall (0 : Space n) (T ^ d)).indicator (1 : Space n → ℝ) q.2 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [Real.mul_rpow (mul_nonneg ha1 ha2) ha3, Real.mul_rpow ha1 ha2,
    Real.mul_rpow hC₁ (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le, h1, h2]
  ring

/-- Integrability of `compFun1^{p'}` on `(0, T) × ℝⁿ`. -/
theorem integrable_compFun1_rpow {n : ℕ} {T d p C₁ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hC₁ : 0 ≤ C₁) :
    Integrable (fun q ↦ compFun1 n T d C₁ q ^ conjExp p) (prodMeas n T) := by
  simp_rw [compFun1_rpow_eq hT hp hC₁]
  exact ((integrable_indicator_Icc_Ioo (T / 2) T T).mul_prod
    (integrable_indicator_closedBall n (T ^ d))).const_mul _

/-- Space-time integral bound `∫ G₁^{p'} ≤ C T^{-2p' + 1 + nd}`. -/
theorem integral_compFun1_rpow_le {n : ℕ} (hn : 1 ≤ n) {T d p C₁ : ℝ} (hT : 0 < T)
    (hp : 1 < p) (hC₁ : 0 ≤ C₁) :
    ∫ q, compFun1 n T d C₁ q ^ conjExp p ∂(prodMeas n T) ≤
      (C₁ ^ conjExp p * ballVolumeConst n) * T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) := by
  simp_rw [compFun1_rpow_eq hT hp hC₁]
  rw [integral_const_mul, prodMeas, integral_prod_mul]
  have ht_le := integral_indicator_Icc_Ioo_le (T / 2) T hT
  have hx_le := integral_indicator_closedBall_le hn (d := d) hT
  have ht_nn : 0 ≤ ∫ t in Ioo 0 T, (Icc (T / 2) T).indicator (1 : ℝ → ℝ) t :=
    integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hx_nn : 0 ≤ ∫ x : Space n,
      (Metric.closedBall (0 : Space n) (T ^ d)).indicator (1 : Space n → ℝ) x :=
    integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  calc
    C₁ ^ conjExp p * T ^ (-2 * conjExp p) *
        ((∫ t in Ioo 0 T, (Icc (T / 2) T).indicator (1 : ℝ → ℝ) t) *
          ∫ x : Space n, (Metric.closedBall (0 : Space n) (T ^ d)).indicator (1 : Space n → ℝ) x)
      ≤ C₁ ^ conjExp p * T ^ (-2 * conjExp p) *
          (T * (ballVolumeConst n * T ^ ((n : ℝ) * d))) := by gcongr
    _ = C₁ ^ conjExp p * ballVolumeConst n *
          (T ^ (-2 * conjExp p) * T ^ (1 : ℝ) * T ^ ((n : ℝ) * d)) := by
        rw [Real.rpow_one]; ring
    _ = (C₁ ^ conjExp p * ballVolumeConst n) * T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) := by
        rw [← Real.rpow_add hT, ← Real.rpow_add hT]

private lemma compFun2_rpow_eq {n : ℕ} {T d p C₂ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hC₂ : 0 ≤ C₂) (q : ℝ × Space n) :
    compFun2 n T d C₂ q ^ conjExp p =
      (C₂ ^ conjExp p * T ^ (-2 * d * conjExp p)) *
        ((Icc 0 T).indicator 1 q.1 * (spatialAnnulus n T d).indicator 1 q.2) := by
  have hcp := conjExp_pos hp
  dsimp only [compFun2]
  have h1 : ((Icc 0 T).indicator (1 : ℝ → ℝ) q.1) ^ conjExp p =
      (Icc 0 T).indicator 1 q.1 := by
    by_cases hq1 : q.1 ∈ Icc 0 T <;> simp [hq1, Real.one_rpow, Real.zero_rpow hcp.ne']
  have h2 : ((spatialAnnulus n T d).indicator (1 : Space n → ℝ) q.2) ^ conjExp p =
      (spatialAnnulus n T d).indicator 1 q.2 := by
    by_cases hq2 : q.2 ∈ spatialAnnulus n T d <;> simp [hq2, Real.one_rpow, Real.zero_rpow hcp.ne']
  have ha1 : 0 ≤ C₂ * T ^ (-2 * d) := mul_nonneg hC₂ (Real.rpow_nonneg hT.le _)
  have ha2 : 0 ≤ (Icc 0 T).indicator (1 : ℝ → ℝ) q.1 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have ha3 : 0 ≤ (spatialAnnulus n T d).indicator (1 : Space n → ℝ) q.2 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [Real.mul_rpow (mul_nonneg ha1 ha2) ha3, Real.mul_rpow ha1 ha2,
    Real.mul_rpow hC₂ (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le, h1, h2]
  ring

/-- Integrability of `compFun2^{p'}` on `(0, T) × ℝⁿ`. -/
theorem integrable_compFun2_rpow {n : ℕ} {T d p C₂ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hC₂ : 0 ≤ C₂) :
    Integrable (fun q ↦ compFun2 n T d C₂ q ^ conjExp p) (prodMeas n T) := by
  simp_rw [compFun2_rpow_eq hT hp hC₂]
  exact ((integrable_indicator_Icc_Ioo 0 T T).mul_prod
    (integrable_indicator_annulus n T d)).const_mul _

/-- Space-time integral bound `∫ G₂^{p'} ≤ C T^{-2dp' + 1 + nd}`. -/
theorem integral_compFun2_rpow_le {n : ℕ} (hn : 1 ≤ n) {T d p C₂ : ℝ} (hT : 0 < T)
    (hp : 1 < p) (hC₂ : 0 ≤ C₂) :
    ∫ q, compFun2 n T d C₂ q ^ conjExp p ∂(prodMeas n T) ≤
      (C₂ ^ conjExp p * ballVolumeConst n) * T ^ (-2 * d * conjExp p + 1 + (n : ℝ) * d) := by
  simp_rw [compFun2_rpow_eq hT hp hC₂]
  rw [integral_const_mul, prodMeas, integral_prod_mul]
  have ht_le := integral_indicator_Icc_Ioo_le 0 T hT
  have hx_le := integral_indicator_annulus_le hn (d := d) hT
  have ht_nn : 0 ≤ ∫ t in Ioo 0 T, (Icc 0 T).indicator (1 : ℝ → ℝ) t :=
    integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hx_nn : 0 ≤ ∫ x : Space n, (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x :=
    integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  calc
    C₂ ^ conjExp p * T ^ (-2 * d * conjExp p) *
        ((∫ t in Ioo 0 T, (Icc 0 T).indicator (1 : ℝ → ℝ) t) *
          ∫ x : Space n, (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x)
      ≤ C₂ ^ conjExp p * T ^ (-2 * d * conjExp p) *
          (T * (ballVolumeConst n * T ^ ((n : ℝ) * d))) := by gcongr
    _ = C₂ ^ conjExp p * ballVolumeConst n *
          (T ^ (-2 * d * conjExp p) * T ^ (1 : ℝ) * T ^ ((n : ℝ) * d)) := by
        rw [Real.rpow_one]; ring
    _ = (C₂ ^ conjExp p * ballVolumeConst n) * T ^ (-2 * d * conjExp p + 1 + (n : ℝ) * d) := by
        rw [← Real.rpow_add hT, ← Real.rpow_add hT]

private lemma compFun3_rpow_eq {n : ℕ} {T d β p C₃ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hC₃ : 0 ≤ C₃) (q : ℝ × Space n) :
    compFun3 n T d β C₃ q ^ conjExp p =
      (C₃ ^ conjExp p * T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p)) *
        ((Icc (T / 2) T).indicator 1 q.1 * (spatialAnnulus n T d).indicator 1 q.2) := by
  have hcp := conjExp_pos hp
  dsimp only [compFun3]
  have h1 : ((Icc (T / 2) T).indicator (1 : ℝ → ℝ) q.1) ^ conjExp p =
      (Icc (T / 2) T).indicator 1 q.1 := by
    by_cases hq1 : q.1 ∈ Icc (T / 2) T <;> simp [hq1, Real.one_rpow, Real.zero_rpow hcp.ne']
  have h2 : ((spatialAnnulus n T d).indicator (1 : Space n → ℝ) q.2) ^ conjExp p =
      (spatialAnnulus n T d).indicator 1 q.2 := by
    by_cases hq2 : q.2 ∈ spatialAnnulus n T d <;> simp [hq2, Real.one_rpow, Real.zero_rpow hcp.ne']
  have ha1 : 0 ≤ C₃ * T ^ (-β - 1 - 2 * d) := mul_nonneg hC₃ (Real.rpow_nonneg hT.le _)
  have ha2 : 0 ≤ (Icc (T / 2) T).indicator (1 : ℝ → ℝ) q.1 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have ha3 : 0 ≤ (spatialAnnulus n T d).indicator (1 : Space n → ℝ) q.2 :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [Real.mul_rpow (mul_nonneg ha1 ha2) ha3, Real.mul_rpow ha1 ha2,
    Real.mul_rpow hC₃ (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le, h1, h2]
  have hexp : (-β - 1 - 2 * d) * conjExp p = -(β + 1) * conjExp p - 2 * d * conjExp p := by ring
  rw [hexp]; ring

/-- Integrability of `compFun3^{p'}` on `(0, T) × ℝⁿ`. -/
theorem integrable_compFun3_rpow {n : ℕ} {T d β p C₃ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hC₃ : 0 ≤ C₃) :
    Integrable (fun q ↦ compFun3 n T d β C₃ q ^ conjExp p) (prodMeas n T) := by
  simp_rw [compFun3_rpow_eq hT hp hC₃]
  exact ((integrable_indicator_Icc_Ioo (T / 2) T T).mul_prod
    (integrable_indicator_annulus n T d)).const_mul _

/-- Space-time integral bound `∫ G₃^{p'} ≤ C T^{-(β+1)p' - 2dp' + 1 + nd}`. -/
theorem integral_compFun3_rpow_le {n : ℕ} (hn : 1 ≤ n) {T d β p C₃ : ℝ} (hT : 0 < T)
    (hp : 1 < p) (hC₃ : 0 ≤ C₃) :
    ∫ q, compFun3 n T d β C₃ q ^ conjExp p ∂(prodMeas n T) ≤
      (C₃ ^ conjExp p * ballVolumeConst n) *
        T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p + 1 + (n : ℝ) * d) := by
  simp_rw [compFun3_rpow_eq hT hp hC₃]
  rw [integral_const_mul, prodMeas, integral_prod_mul]
  have ht_le := integral_indicator_Icc_Ioo_le (T / 2) T hT
  have hx_le := integral_indicator_annulus_le hn (d := d) hT
  have ht_nn : 0 ≤ ∫ t in Ioo 0 T, (Icc (T / 2) T).indicator (1 : ℝ → ℝ) t :=
    integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hx_nn : 0 ≤ ∫ x : Space n, (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x :=
    integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  calc
    C₃ ^ conjExp p * T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p) *
        ((∫ t in Ioo 0 T, (Icc (T / 2) T).indicator (1 : ℝ → ℝ) t) *
          ∫ x : Space n, (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x)
      ≤ C₃ ^ conjExp p * T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p) *
          (T * (ballVolumeConst n * T ^ ((n : ℝ) * d))) := by gcongr
    _ = C₃ ^ conjExp p * ballVolumeConst n *
          (T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p) * T ^ (1 : ℝ) *
            T ^ ((n : ℝ) * d)) := by rw [Real.rpow_one]; ring
    _ = (C₃ ^ conjExp p * ballVolumeConst n) *
          T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p + 1 + (n : ℝ) * d) := by
        rw [← Real.rpow_add hT, ← Real.rpow_add hT]

private lemma compFun4_rpow_eq {n : ℕ} {T d β p C₄ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hC₄ : 0 ≤ C₄) (q : ℝ × Space n) :
    compFun4 n T d β C₄ q ^ conjExp p =
      (C₄ ^ conjExp p * T ^ (-2 * d * conjExp p)) *
        (((1 + q.1) ^ (-(β + 1) * conjExp p) * (Icc 0 T).indicator 1 q.1) *
          (spatialAnnulus n T d).indicator 1 q.2) := by
  have hcp := conjExp_pos hp
  dsimp only [compFun4]
  by_cases hq1 : q.1 ∈ Icc 0 T
  · rw [indicator_of_mem hq1, Pi.one_apply, mul_one, mul_one]
    have h2 : ((spatialAnnulus n T d).indicator (1 : Space n → ℝ) q.2) ^ conjExp p =
        (spatialAnnulus n T d).indicator 1 q.2 := by
      by_cases hq2 :
        q.2 ∈ spatialAnnulus n T d <;> simp [hq2, Real.one_rpow, Real.zero_rpow hcp.ne']
    have ha1 : 0 ≤ C₄ * T ^ (-2 * d) := mul_nonneg hC₄ (Real.rpow_nonneg hT.le _)
    have ha2 : 0 ≤ (1 + q.1) ^ (-(β + 1)) := Real.rpow_nonneg (by linarith [hq1.1]) _
    have ha3 : 0 ≤ (spatialAnnulus n T d).indicator (1 : Space n → ℝ) q.2 :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [Real.mul_rpow (mul_nonneg ha1 ha2) ha3, Real.mul_rpow ha1 ha2,
      Real.mul_rpow hC₄ (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le,
      ← Real.rpow_mul (by linarith [hq1.1]), h2]
    ring
  · simp [hq1, Real.zero_rpow hcp.ne']

/-- Integrability of `compFun4^{p'}` on `(0, T) × ℝⁿ`. -/
theorem integrable_compFun4_rpow {n : ℕ} {T d β p C₄ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hC₄ : 0 ≤ C₄) :
    Integrable (fun q ↦ compFun4 n T d β C₄ q ^ conjExp p) (prodMeas n T) := by
  simp_rw [compFun4_rpow_eq hT hp hC₄]
  have ht_int : Integrable
      (fun t : ℝ ↦ (1 + t) ^ (-(β + 1) * conjExp p) * (Icc 0 T).indicator 1 t)
      (volume.restrict (Ioo 0 T)) :=
    ((integrable_one_add_rpow_Ioo (-(β + 1) * conjExp p) T).indicator measurableSet_Icc).congr
      (Eventually.of_forall fun t ↦ by
        dsimp only
        by_cases ht : t ∈ Icc 0 T
        · rw [indicator_of_mem ht, indicator_of_mem ht, Pi.one_apply, mul_one]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero])
  exact (ht_int.mul_prod (integrable_indicator_annulus n T d)).const_mul _

/-- Space-time integral bound `∫ G₄^{p'} ≤ C T^{-2dp' + nd} ∫_0^T (1 + t)^{-(β+1)p'} dt`. -/
theorem integral_compFun4_rpow_le {n : ℕ} (hn : 1 ≤ n) {T d β p C₄ : ℝ} (hT : 0 < T)
    (hp : 1 < p) (hC₄ : 0 ≤ C₄) :
    ∫ q, compFun4 n T d β C₄ q ^ conjExp p ∂(prodMeas n T) ≤
      (C₄ ^ conjExp p * ballVolumeConst n) * T ^ (-2 * d * conjExp p + (n : ℝ) * d) *
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) := by
  simp_rw [compFun4_rpow_eq hT hp hC₄]
  rw [integral_const_mul, prodMeas,
    integral_prod_mul
      (f := fun t : ℝ ↦ (1 + t) ^ (-(β + 1) * conjExp p) * (Icc 0 T).indicator 1 t)
      (g := (spatialAnnulus n T d).indicator (1 : Space n → ℝ))]
  have ht_eq :
      (∫ t in Ioo 0 T, (1 + t) ^ (-(β + 1) * conjExp p) * (Icc 0 T).indicator 1 t) =
        ∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p) := by
    rw [intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [indicator_of_mem (Ioo_subset_Icc_self ht), Pi.one_apply, mul_one]
  have hx_le := integral_indicator_annulus_le hn (d := d) hT
  have ht_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p) :=
    intervalIntegral.integral_nonneg hT.le fun t ht ↦ Real.rpow_nonneg (by linarith [ht.1]) _
  have hx_nn : 0 ≤ ∫ x : Space n, (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x :=
    integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [ht_eq]
  calc
    C₄ ^ conjExp p * T ^ (-2 * d * conjExp p) *
        ((∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) *
          ∫ x : Space n, (spatialAnnulus n T d).indicator (1 : Space n → ℝ) x)
      ≤ C₄ ^ conjExp p * T ^ (-2 * d * conjExp p) *
          ((∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) *
            (ballVolumeConst n * T ^ ((n : ℝ) * d))) := by gcongr
    _ = (C₄ ^ conjExp p * ballVolumeConst n) * (T ^ (-2 * d * conjExp p) * T ^ ((n : ℝ) * d)) *
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) := by ring
    _ = (C₄ ^ conjExp p * ballVolumeConst n) * T ^ (-2 * d * conjExp p + (n : ℝ) * d) *
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) := by
        rw [← Real.rpow_add hT]

end Papers.arxiv_2111_01433

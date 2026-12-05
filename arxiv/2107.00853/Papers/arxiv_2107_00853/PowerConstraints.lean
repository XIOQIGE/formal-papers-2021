module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_00853.QualityMeasures
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Transmit Power Constraints, Normalizations, and MSE Objective

Formalization of total and per-antenna transmit power constraints, scaling normalizations, sum
spectral efficiency optimization predicates, and stochastic mean-squared error (MSE) equivalence
from Section 2.1.6 (`\label{sec_PC}`, lines 432–473) of Bobrov, Chinyaev, Kuznetsov, Lu,
Minenkov, Troshin, Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Transmit power constraints and normalizations**:
  `Papers.arxiv_2107_00853.antennaPowerSq` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.sum_antennaPowerSq_eq_frobenius_sq`,
  `Papers.arxiv_2107_00853.maxAntennaPowerSq` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.antennaPowerSq_le_maxAntennaPowerSq`,
  `Papers.arxiv_2107_00853.maxAntennaPowerSq_pos_iff`,
  `Papers.arxiv_2107_00853.HasTotalPower` (`_def`, `_iff`, `_iff_frobenius_sq_le`),
  `Papers.arxiv_2107_00853.HasPerAntennaPower` (`_def`, `_iff`, `.hasTotalPower`),
  `Papers.arxiv_2107_00853.totalPowerScale` (`_def`, `_apply`, `_eq_div_frobenius`),
  `Papers.arxiv_2107_00853.hasTotalPower_totalPowerScale_smul`,
  `Papers.arxiv_2107_00853.totalPowerScale_smul_normSq_eq`,
  `Papers.arxiv_2107_00853.perAntennaScale` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.hasPerAntennaPower_perAntennaScale_smul`,
  `Papers.arxiv_2107_00853.exists_antennaPowerSq_perAntennaScale_smul_eq`,
  `Papers.arxiv_2107_00853.totalPowerNormalize` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.hasTotalPower_totalPowerNormalize`,
  `Papers.arxiv_2107_00853.perAntennaNormalize` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.hasPerAntennaPower_perAntennaNormalize`.
- **Sum-SE optimization predicates and MSE objective**:
  `Papers.arxiv_2107_00853.IsSumSEMaximizer` (`_def`, `_iff`),
  `Papers.arxiv_2107_00853.IsPerAntennaSumSEMaximizer` (`_def`, `_iff`),
  `Papers.arxiv_2107_00853.mseObjective` (`_def`, `_apply`, `_eq_frobenius`),
  `Papers.arxiv_2107_00853.integral_mimoOutput_sub_sq_eq_mseObjective`.
- **Concrete 2-user witness verification**:
  `Papers.arxiv_2107_00853.witness_sumSE_eq_conjSumSE`,
  `Papers.arxiv_2107_00853.witness_integral_mimoOutput_sub_sq_eq_mseObjective`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex`
(`arXiv:2107.00853v6`), Section 2.1.6 (`\label{sec_PC}`, lines 432–473):
- Total and per-antenna power constraints (`\eqref{power_antenna}`, lines 441–444):
  `antennaPowerSq`, `HasTotalPower`, `HasPerAntennaPower`, and `HasPerAntennaPower.hasTotalPower`.
- Normalization scalars and precoder normalizations (`\eqref{mu}`, lines 458–461):
  `totalPowerScale`, `perAntennaScale`, `totalPowerNormalize`, and `perAntennaNormalize`.
- Sum spectral efficiency problem (`\eqref{prob_phys}`, lines 451–454): `IsSumSEMaximizer` and
  `IsPerAntennaSumSEMaximizer`.
- Mean-squared error objective (`\eqref{prob_constr}`, lines 465–470): `mseObjective`,
  `mseObjective_eq_frobenius`, and `integral_mimoOutput_sub_sq_eq_mseObjective`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Power constraints, normalization factors, and MSE objective -/

section PowerAndMSE

/-- Squared Euclidean norm of row `t` of precoder `W` (transmit power on antenna `t`). -/
def antennaPowerSq {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (t : Fin T) : ℝ :=
  ∑ l : ιL, Complex.normSq (W t l)

/-- Definitional equality for `antennaPowerSq`. -/
theorem antennaPowerSq_def {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (t : Fin T) :
    antennaPowerSq W t = ∑ l : ιL, Complex.normSq (W t l) := rfl

/-- Evaluation of `antennaPowerSq`. -/
@[simp, grind =]
theorem antennaPowerSq_apply {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (t : Fin T) :
    antennaPowerSq W t = ∑ l : ιL, Complex.normSq (W t l) := rfl

private theorem antennaPowerSq_nonneg {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (t : Fin T) : 0 ≤ antennaPowerSq W t :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private theorem antennaPowerSq_real_smul {ιL : Type*} [Fintype ιL] {T : ℕ}
    (c : ℝ) (W : Matrix (Fin T) ιL ℂ) (t : Fin T) :
    antennaPowerSq ((c : ℂ) • W) t = c ^ 2 * antennaPowerSq W t := by
  simp only [antennaPowerSq_apply, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, ← Finset.mul_sum, ← sq]

/-- Total transmit power summed over all `T` antennas equals the squared Frobenius norm. -/
theorem sum_antennaPowerSq_eq_frobenius_sq {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) :
    ∑ t : Fin T, antennaPowerSq W t = ‖W‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  rfl

/-- Maximum per-antenna squared power `max_t ∑_l |W_{t,l}|^2`. -/
def maxAntennaPowerSq {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W : Matrix (Fin T) ιL ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (antennaPowerSq W)

/-- Definitional equality for `maxAntennaPowerSq`. -/
theorem maxAntennaPowerSq_def {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W : Matrix (Fin T) ιL ℂ) :
    maxAntennaPowerSq W = Finset.univ.sup' Finset.univ_nonempty (antennaPowerSq W) := rfl

/-- Evaluation of `maxAntennaPowerSq`. -/
@[simp, grind =]
theorem maxAntennaPowerSq_apply {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W : Matrix (Fin T) ιL ℂ) :
    maxAntennaPowerSq W = Finset.univ.sup' Finset.univ_nonempty (antennaPowerSq W) := rfl

private theorem maxAntennaPowerSq_nonneg {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W : Matrix (Fin T) ιL ℂ) : 0 ≤ maxAntennaPowerSq W :=
  (antennaPowerSq_nonneg W 0).trans (Finset.le_sup' (antennaPowerSq W) (Finset.mem_univ 0))

/-- Every antenna's squared power is bounded above by `maxAntennaPowerSq W`. -/
theorem antennaPowerSq_le_maxAntennaPowerSq {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W : Matrix (Fin T) ιL ℂ) (t : Fin T) :
    antennaPowerSq W t ≤ maxAntennaPowerSq W :=
  Finset.le_sup' (antennaPowerSq W) (Finset.mem_univ t)

/-- `maxAntennaPowerSq W` is strictly positive if and only if `W` is nonzero. -/
theorem maxAntennaPowerSq_pos_iff {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W : Matrix (Fin T) ιL ℂ) :
    0 < maxAntennaPowerSq W ↔ W ≠ 0 := by
  rw [maxAntennaPowerSq_def, Finset.lt_sup'_iff]
  constructor
  · rintro ⟨t, _, ht⟩ hW
    subst hW
    simp [antennaPowerSq_apply] at ht
  · intro hW
    by_contra hnot
    push Not at hnot
    apply hW
    ext t l
    have hle : antennaPowerSq W t ≤ 0 := hnot t (Finset.mem_univ t)
    have hzero : antennaPowerSq W t = 0 := le_antisymm hle (antennaPowerSq_nonneg W t)
    rw [antennaPowerSq_apply,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _] at hzero
    exact Complex.normSq_eq_zero.mp (hzero l (Finset.mem_univ l))

/-- Total transmit power constraint `‖W‖^2 ≤ P` (`\eqref{power_antenna}`). -/
def HasTotalPower {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (P : ℝ) : Prop :=
  (∑ t : Fin T, antennaPowerSq W t) ≤ P

/-- Definitional equality for `HasTotalPower`. -/
theorem hasTotalPower_def {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    HasTotalPower W P = ((∑ t : Fin T, antennaPowerSq W t) ≤ P) := rfl

/-- Characterization of `HasTotalPower`. -/
@[simp, grind =]
theorem hasTotalPower_iff {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    HasTotalPower W P ↔ (∑ t : Fin T, antennaPowerSq W t) ≤ P := Iff.rfl

/-- Total power constraint expressed via the squared Frobenius norm `‖W‖ ^ 2 ≤ P`. -/
theorem hasTotalPower_iff_frobenius_sq_le {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    HasTotalPower W P ↔ ‖W‖ ^ 2 ≤ P := by
  rw [hasTotalPower_def, sum_antennaPowerSq_eq_frobenius_sq]

/-- Per-antenna transmit power constraint `∀ t, ∑_l |W_{t,l}|^2 ≤ P / T`
(`\eqref{power_antenna}`). -/
def HasPerAntennaPower {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (P : ℝ) : Prop :=
  ∀ t : Fin T, antennaPowerSq W t ≤ P / (T : ℝ)

/-- Definitional equality for `HasPerAntennaPower`. -/
theorem hasPerAntennaPower_def {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    HasPerAntennaPower W P = (∀ t : Fin T, antennaPowerSq W t ≤ P / (T : ℝ)) := rfl

/-- Characterization of `HasPerAntennaPower`. -/
@[simp]
theorem hasPerAntennaPower_iff {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    HasPerAntennaPower W P ↔ ∀ t : Fin T, antennaPowerSq W t ≤ P / (T : ℝ) := Iff.rfl

/-- For `0 < T`, per-antenna power constraints imply the total power constraint. -/
theorem HasPerAntennaPower.hasTotalPower {ιL : Type*} [Fintype ιL] {T : ℕ}
    {W : Matrix (Fin T) ιL ℂ} {P : ℝ} (hT : 0 < T) (hW : HasPerAntennaPower W P) :
    HasTotalPower W P := by
  rw [hasTotalPower_def]
  calc (∑ t : Fin T, antennaPowerSq W t)
      ≤ ∑ _t : Fin T, P / (T : ℝ) := Finset.sum_le_sum fun t _ ↦ hW t
    _ = (T : ℝ) * (P / (T : ℝ)) := by simp
    _ = P := mul_div_cancel₀ P (Nat.cast_ne_zero.mpr hT.ne')

/-- Total-power normalization scalar `μ = √P / √(∑_t ∑_l |W₀_{t,l}|^2)` (`\eqref{mu}`). -/
noncomputable def totalPowerScale {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) : ℝ :=
  Real.sqrt P / Real.sqrt (∑ t : Fin T, antennaPowerSq W₀ t)

/-- Definitional equality for `totalPowerScale`. -/
theorem totalPowerScale_def {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    totalPowerScale W₀ P = Real.sqrt P / Real.sqrt (∑ t : Fin T, antennaPowerSq W₀ t) := rfl

/-- Evaluation of `totalPowerScale`. -/
@[simp, grind =]
theorem totalPowerScale_apply {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    totalPowerScale W₀ P = Real.sqrt P / Real.sqrt (∑ t : Fin T, antennaPowerSq W₀ t) := rfl

/-- Total-power normalization scalar expressed via the Frobenius norm `√P / ‖W₀‖`. -/
theorem totalPowerScale_eq_div_frobenius {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    totalPowerScale W₀ P = Real.sqrt P / ‖W₀‖ := by
  rw [totalPowerScale_def, sum_antennaPowerSq_eq_frobenius_sq, Real.sqrt_sq (norm_nonneg W₀)]

/-- Scaling `W₀` by `totalPowerScale W₀ P` satisfies the total power constraint when `0 ≤ P`. -/
theorem hasTotalPower_totalPowerScale_smul {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower ((totalPowerScale W₀ P : ℂ) • W₀) P := by
  rw [hasTotalPower_def, totalPowerScale_def]
  set S : ℝ := ∑ t : Fin T, antennaPowerSq W₀ t
  have hS : 0 ≤ S := Finset.sum_nonneg fun t _ ↦ antennaPowerSq_nonneg W₀ t
  calc (∑ t : Fin T, antennaPowerSq (((Real.sqrt P / Real.sqrt S : ℝ) : ℂ) • W₀) t)
      = (Real.sqrt P / Real.sqrt S) ^ 2 * S := by
        simp_rw [antennaPowerSq_real_smul, ← Finset.mul_sum]
        rfl
    _ = (P / S) * S := by
        rw [div_pow, Real.sq_sqrt hP, Real.sq_sqrt hS]
    _ ≤ P := by
        by_cases hS0 : S = 0
        · simp [hS0, hP]
        · rw [div_mul_cancel₀ P hS0]

/-- Scaling a nonzero matrix `W₀` by `totalPowerScale W₀ P` achieves exact total power `P`. -/
theorem totalPowerScale_smul_normSq_eq {ιL : Type*} [Fintype ιL] {T : ℕ}
    {W₀ : Matrix (Fin T) ιL ℂ} (hW₀ : W₀ ≠ 0) {P : ℝ} (hP : 0 ≤ P) :
    ‖(totalPowerScale W₀ P : ℂ) • W₀‖ ^ 2 = P := by
  rw [← sum_antennaPowerSq_eq_frobenius_sq, totalPowerScale_eq_div_frobenius]
  have hnorm_pos : 0 < ‖W₀‖ := norm_pos_iff.mpr hW₀
  calc (∑ t : Fin T, antennaPowerSq (((Real.sqrt P / ‖W₀‖ : ℝ) : ℂ) • W₀) t)
      = (Real.sqrt P / ‖W₀‖) ^ 2 * ∑ t : Fin T, antennaPowerSq W₀ t := by
        simp_rw [antennaPowerSq_real_smul, ← Finset.mul_sum]
    _ = (P / ‖W₀‖ ^ 2) * ‖W₀‖ ^ 2 := by
        rw [sum_antennaPowerSq_eq_frobenius_sq, div_pow, Real.sq_sqrt hP]
    _ = P := div_mul_cancel₀ P (pow_ne_zero 2 hnorm_pos.ne')

/-- Per-antenna normalization scalar `μ = √(P / T) / √(max_t ∑_l |W₀_{t,l}|^2)`
(`\eqref{mu}`). -/
noncomputable def perAntennaScale {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) : ℝ :=
  Real.sqrt (P / (T : ℝ)) / Real.sqrt (maxAntennaPowerSq W₀)

/-- Definitional equality for `perAntennaScale`. -/
theorem perAntennaScale_def {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    perAntennaScale W₀ P =
      Real.sqrt (P / (T : ℝ)) / Real.sqrt (maxAntennaPowerSq W₀) := rfl

/-- Evaluation of `perAntennaScale`. -/
@[simp, grind =]
theorem perAntennaScale_apply {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    perAntennaScale W₀ P =
      Real.sqrt (P / (T : ℝ)) / Real.sqrt (maxAntennaPowerSq W₀) := rfl

/-- Scaling `W₀` by `perAntennaScale W₀ P` satisfies the per-antenna power constraint when
`0 ≤ P`. -/
theorem hasPerAntennaPower_perAntennaScale_smul {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₀ : Matrix (Fin T) ιL ℂ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower ((perAntennaScale W₀ P : ℂ) • W₀) P := by
  rw [hasPerAntennaPower_def]
  intro t
  have hPT : 0 ≤ P / (T : ℝ) := div_nonneg hP (Nat.cast_nonneg T)
  have hM : 0 ≤ maxAntennaPowerSq W₀ := maxAntennaPowerSq_nonneg W₀
  rw [perAntennaScale_def, antennaPowerSq_real_smul, div_pow, Real.sq_sqrt hPT, Real.sq_sqrt hM]
  by_cases hM0 : maxAntennaPowerSq W₀ = 0
  · rw [hM0, div_zero, zero_mul]
    exact hPT
  · calc ((P / (T : ℝ)) / maxAntennaPowerSq W₀) * antennaPowerSq W₀ t
        ≤ ((P / (T : ℝ)) / maxAntennaPowerSq W₀) * maxAntennaPowerSq W₀ :=
          mul_le_mul_of_nonneg_left (antennaPowerSq_le_maxAntennaPowerSq W₀ t)
            (div_nonneg hPT hM)
      _ = P / (T : ℝ) := div_mul_cancel₀ _ hM0

/-- For a nonzero matrix `W₀` and `0 ≤ P`, scaling by `perAntennaScale W₀ P` saturates the
per-antenna power bound on at least one transmit antenna. -/
theorem exists_antennaPowerSq_perAntennaScale_smul_eq {ιL : Type*} [Fintype ιL] {T : ℕ}
    [NeZero T] {W₀ : Matrix (Fin T) ιL ℂ} (hW₀ : W₀ ≠ 0) {P : ℝ} (hP : 0 ≤ P) :
    ∃ t : Fin T, antennaPowerSq ((perAntennaScale W₀ P : ℂ) • W₀) t = P / (T : ℝ) := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (antennaPowerSq W₀)
  refine ⟨t, ?_⟩
  have hPT : 0 ≤ P / (T : ℝ) := div_nonneg hP (Nat.cast_nonneg T)
  have hM_pos : 0 < maxAntennaPowerSq W₀ := (maxAntennaPowerSq_pos_iff W₀).mpr hW₀
  have hmax : maxAntennaPowerSq W₀ = antennaPowerSq W₀ t := ht
  rw [perAntennaScale_def, antennaPowerSq_real_smul, div_pow, Real.sq_sqrt hPT,
    Real.sq_sqrt hM_pos.le, ← hmax, div_mul_cancel₀ _ hM_pos.ne']

/-- Total-power normalized precoder `totalPowerScale W₀ P • W₀`. -/
noncomputable def totalPowerNormalize {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) : Matrix (Fin T) ιL ℂ :=
  (totalPowerScale W₀ P : ℂ) • W₀

/-- Definitional equality for `totalPowerNormalize`. -/
theorem totalPowerNormalize_def {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    totalPowerNormalize W₀ P = (totalPowerScale W₀ P : ℂ) • W₀ := rfl

/-- Entrywise evaluation of `totalPowerNormalize`. -/
@[simp, grind =]
theorem totalPowerNormalize_apply {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) (t : Fin T) (l : ιL) :
    totalPowerNormalize W₀ P t l = (totalPowerScale W₀ P : ℂ) * W₀ t l := rfl

/-- Total-power normalization satisfies `HasTotalPower` whenever `0 ≤ P`. -/
theorem hasTotalPower_totalPowerNormalize {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W₀ : Matrix (Fin T) ιL ℂ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (totalPowerNormalize W₀ P) P :=
  hasTotalPower_totalPowerScale_smul W₀ hP

/-- Per-antenna normalized precoder `perAntennaScale W₀ P • W₀`. -/
noncomputable def perAntennaNormalize {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) : Matrix (Fin T) ιL ℂ :=
  (perAntennaScale W₀ P : ℂ) • W₀

/-- Definitional equality for `perAntennaNormalize`. -/
theorem perAntennaNormalize_def {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) :
    perAntennaNormalize W₀ P = (perAntennaScale W₀ P : ℂ) • W₀ := rfl

/-- Entrywise evaluation of `perAntennaNormalize`. -/
@[simp, grind =]
theorem perAntennaNormalize_apply {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₀ : Matrix (Fin T) ιL ℂ) (P : ℝ) (t : Fin T) (l : ιL) :
    perAntennaNormalize W₀ P t l = (perAntennaScale W₀ P : ℂ) * W₀ t l := rfl

/-- Per-antenna normalization satisfies `HasPerAntennaPower` whenever `0 ≤ P`. -/
theorem hasPerAntennaPower_perAntennaNormalize {ιL : Type*} [Fintype ιL] {T : ℕ} [NeZero T]
    (W₀ : Matrix (Fin T) ιL ℂ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (perAntennaNormalize W₀ P) P :=
  hasPerAntennaPower_perAntennaScale_smul W₀ hP

/-- Optimality predicate for sum spectral efficiency maximization under total transmit power
constraint `HasTotalPower W P` (`\eqref{prob_phys}`). -/
def IsSumSEMaximizer {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ P : ℝ) : Prop :=
  HasTotalPower W P ∧
    ∀ W' : Matrix (Fin T) (Σ k, Fin (L k)) ℂ,
      HasTotalPower W' P → conjSumSE W' V s σ ≤ conjSumSE W V s σ

/-- Definitional equality for `IsSumSEMaximizer`. -/
theorem isSumSEMaximizer_def {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ P : ℝ) :
    IsSumSEMaximizer W V s σ P =
      (HasTotalPower W P ∧
        ∀ W' : Matrix (Fin T) (Σ k, Fin (L k)) ℂ,
          HasTotalPower W' P → conjSumSE W' V s σ ≤ conjSumSE W V s σ) := rfl

/-- Characterization of `IsSumSEMaximizer`. -/
@[simp, grind =]
theorem isSumSEMaximizer_iff {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ P : ℝ) :
    IsSumSEMaximizer W V s σ P ↔
      HasTotalPower W P ∧
        ∀ W' : Matrix (Fin T) (Σ k, Fin (L k)) ℂ,
          HasTotalPower W' P → conjSumSE W' V s σ ≤ conjSumSE W V s σ := Iff.rfl

/-- Optimality predicate for sum spectral efficiency maximization under per-antenna power
constraints `HasPerAntennaPower W P` (`\eqref{prob_phys}`). -/
def IsPerAntennaSumSEMaximizer {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ P : ℝ) : Prop :=
  HasPerAntennaPower W P ∧
    ∀ W' : Matrix (Fin T) (Σ k, Fin (L k)) ℂ,
      HasPerAntennaPower W' P → conjSumSE W' V s σ ≤ conjSumSE W V s σ

/-- Definitional equality for `IsPerAntennaSumSEMaximizer`. -/
theorem isPerAntennaSumSEMaximizer_def {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ P : ℝ) :
    IsPerAntennaSumSEMaximizer W V s σ P =
      (HasPerAntennaPower W P ∧
        ∀ W' : Matrix (Fin T) (Σ k, Fin (L k)) ℂ,
          HasPerAntennaPower W' P → conjSumSE W' V s σ ≤ conjSumSE W V s σ) := rfl

/-- Characterization of `IsPerAntennaSumSEMaximizer`. -/
@[simp, grind =]
theorem isPerAntennaSumSEMaximizer_iff {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ)
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ) (σ P : ℝ) :
    IsPerAntennaSumSEMaximizer W V s σ P ↔
      HasPerAntennaPower W P ∧
        ∀ W' : Matrix (Fin T) (Σ k, Fin (L k)) ℂ,
          HasPerAntennaPower W' P → conjSumSE W' V s σ ≤ conjSumSE W V s σ := Iff.rfl

/-- Deterministic MSE objective `‖G H W - I‖^2 + σ^2 ‖G‖^2` (`\eqref{prob_constr}`). -/
def mseObjective {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ)
    (W : Matrix (Fin T) ιL ℂ) (σ : ℝ) : ℝ :=
  (∑ i : ιL, ∑ j : ιL, Complex.normSq ((G * H * W - (1 : Matrix ιL ιL ℂ)) i j)) +
    σ ^ 2 * (∑ i : ιL, ∑ r : ιR, Complex.normSq (G i r))

/-- Definitional equality for `mseObjective`. -/
theorem mseObjective_def {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ)
    (W : Matrix (Fin T) ιL ℂ) (σ : ℝ) :
    mseObjective G H W σ =
      (∑ i : ιL, ∑ j : ιL, Complex.normSq ((G * H * W - (1 : Matrix ιL ιL ℂ)) i j)) +
        σ ^ 2 * (∑ i : ιL, ∑ r : ιR, Complex.normSq (G i r)) := rfl

/-- Evaluation of `mseObjective`. -/
@[simp, grind =]
theorem mseObjective_apply {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ)
    (W : Matrix (Fin T) ιL ℂ) (σ : ℝ) :
    mseObjective G H W σ =
      (∑ i : ιL, ∑ j : ιL, Complex.normSq ((G * H * W - (1 : Matrix ιL ιL ℂ)) i j)) +
        σ ^ 2 * (∑ i : ιL, ∑ r : ιR, Complex.normSq (G i r)) := rfl

/-- Frobenius-norm form `‖G * H * W - 1‖ ^ 2 + σ ^ 2 * ‖G‖ ^ 2` of `mseObjective`. -/
theorem mseObjective_eq_frobenius {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] [DecidableEq ιL]
    {T : ℕ} (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ)
    (W : Matrix (Fin T) ιL ℂ) (σ : ℝ) :
    mseObjective G H W σ = ‖G * H * W - (1 : Matrix ιL ιL ℂ)‖ ^ 2 + σ ^ 2 * ‖G‖ ^ 2 := by
  rw [mseObjective_def, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.frobenius_norm_sq_eq_sum_normSq]

section GaussianMSE

open MeasureTheory TauCeti.Probability

private theorem integrable_and_integral_normSq_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (a : ι → ℂ) (c : ℂ) :
    Integrable (fun z ↦ Complex.normSq ((∑ i : ι, a i * z i) + c))
        (properComplexGaussianMeasure 0 C) ∧
      (∫ z, Complex.normSq ((∑ i : ι, a i * z i) + c)
          ∂properComplexGaussianMeasure 0 C) =
        (∑ i : ι, ∑ j : ι, (a i * star (a j) * C i j).re) + Complex.normSq c := by
  set μ := properComplexGaussianMeasure (0 : ι → ℂ) C
  have hz_int : ∀ i : ι, Integrable (fun z : ι → ℂ ↦ z i) μ := fun i ↦
    (memLp_apply_properComplexGaussianMeasure 0 C i 1 ENNReal.one_ne_top).integrable le_rfl
  have hz_conj_int : ∀ i : ι, Integrable (fun z : ι → ℂ ↦ star (z i)) μ := fun i ↦
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hz_int i)
  have hij_int : ∀ i j : ι, Integrable (fun z : ι → ℂ ↦ z i * star (z j)) μ := by
    intro i j
    simpa using integrable_mul_conj_sub_properComplexGaussianMeasure 0 C i j
  have hz_mean : ∀ i : ι, ∫ z : ι → ℂ, z i ∂μ = 0 := by
    intro i
    have hid_int : Integrable (fun z : ι → ℂ ↦ z) μ := by
      have hid_eq : (fun z : ι → ℂ ↦ z) = fun z : ι → ℂ ↦ ∑ j : ι, Pi.single j (z j) := by
        ext z j
        simp [Pi.single_apply]
      rw [hid_eq]
      exact integrable_finsetSum Finset.univ fun j _ ↦
        (ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℂ) j).integrable_comp (hz_int j)
    have hproj := (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).integral_comp_comm hid_int
    rw [integral_id_properComplexGaussianMeasure] at hproj
    simpa only [ContinuousLinearMap.proj_apply, Pi.zero_apply] using hproj
  let f1 : (ι → ℂ) → ℂ := fun z ↦ ∑ i : ι, ∑ j : ι, (a i * star (a j)) * (z i * star (z j))
  let f2 : (ι → ℂ) → ℂ := fun z ↦ ∑ i : ι, (a i * star c) * z i
  let f3 : (ι → ℂ) → ℂ := fun z ↦ ∑ i : ι, (c * star (a i)) * star (z i)
  let f4 : (ι → ℂ) → ℂ := fun _ ↦ (Complex.normSq c : ℂ)
  have h1_int : Integrable f1 μ :=
    integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hij_int i j).const_mul _
  have h2_int : Integrable f2 μ :=
    integrable_finsetSum _ fun i _ ↦ (hz_int i).const_mul _
  have h3_int : Integrable f3 μ :=
    integrable_finsetSum _ fun i _ ↦ (hz_conj_int i).const_mul _
  have h4_int : Integrable f4 μ :=
    integrable_const _
  have hexpand : ∀ z : ι → ℂ,
      ((∑ i : ι, a i * z i) + c) * star ((∑ i : ι, a i * z i) + c) =
        f1 z + f2 z + f3 z + f4 z := by
    intro z
    have hc : c * star c = (Complex.normSq c : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj]
    have hstar : star (∑ i : ι, a i * z i) = ∑ j : ι, star (a j) * star (z j) := by
      simp only [star_sum, star_mul]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    calc ((∑ i : ι, a i * z i) + c) * star ((∑ i : ι, a i * z i) + c)
        = (∑ i : ι, a i * z i) * (∑ j : ι, star (a j) * star (z j)) +
            (∑ i : ι, a i * z i) * star c +
            c * (∑ j : ι, star (a j) * star (z j)) + c * star c := by
          rw [star_add, hstar]
          ring
      _ = f1 z + f2 z + f3 z + f4 z := by
          rw [hc]
          simp only [f1, f2, f3, f4]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) rfl
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
  have hprod_int : Integrable (fun z : ι → ℂ ↦
      ((∑ i : ι, a i * z i) + c) * star ((∑ i : ι, a i * z i) + c)) μ := by
    simp_rw [hexpand]
    exact ((h1_int.add h2_int).add h3_int).add h4_int
  have hnormSq_eq : ∀ z : ι → ℂ,
      Complex.normSq ((∑ i : ι, a i * z i) + c) =
        (((∑ i : ι, a i * z i) + c) * star ((∑ i : ι, a i * z i) + c)).re := by
    intro z
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · simp_rw [hnormSq_eq]
    exact hprod_int.re
  · simp_rw [hnormSq_eq]
    change (∫ z : ι → ℂ, RCLike.re (((∑ i : ι, a i * z i) + c) *
      star ((∑ i : ι, a i * z i) + c)) ∂μ) = _
    rw [integral_re hprod_int, RCLike.re_eq_complex_re]
    have hint_eq : (∫ z : ι → ℂ,
        ((∑ i : ι, a i * z i) + c) * star ((∑ i : ι, a i * z i) + c) ∂μ) =
        (∫ z : ι → ℂ, f1 z ∂μ) + (∫ z : ι → ℂ, f2 z ∂μ) +
          (∫ z : ι → ℂ, f3 z ∂μ) + (∫ z : ι → ℂ, f4 z ∂μ) := by
      simp_rw [hexpand]
      have h12_int : Integrable (fun z : ι → ℂ ↦ f1 z + f2 z) μ := h1_int.add h2_int
      have h123_int : Integrable (fun z : ι → ℂ ↦ f1 z + f2 z + f3 z) μ := h12_int.add h3_int
      rw [integral_add h123_int h4_int, integral_add h12_int h3_int, integral_add h1_int h2_int]
    have h1_val : (∫ z : ι → ℂ, f1 z ∂μ) =
        ∑ i : ι, ∑ j : ι, (a i * star (a j)) * C i j := by
      simp only [f1]
      rw [integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hij_int i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hij_int i j).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      simpa using integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j
    have h2_val : (∫ z : ι → ℂ, f2 z ∂μ) = 0 := by
      simp only [f2]
      rw [integral_finsetSum _ fun i _ ↦ (hz_int i).const_mul _]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hz_mean i, mul_zero]
    have h3_val : (∫ z : ι → ℂ, f3 z ∂μ) = 0 := by
      simp only [f3]
      rw [integral_finsetSum _ fun i _ ↦ (hz_conj_int i).const_mul _]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hconj_mean : ∫ z : ι → ℂ, star (z i) ∂μ = 0 := by
        have hc_eq := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm (hz_int i)
        rw [hz_mean i, map_zero] at hc_eq
        simpa using hc_eq
      rw [integral_const_mul, hconj_mean, mul_zero]
    have h4_val : (∫ z : ι → ℂ, f4 z ∂μ) = (Complex.normSq c : ℂ) := by
      simp [f4]
    rw [hint_eq, h1_val, h2_val, h3_val, h4_val, add_zero, add_zero, Complex.add_re,
      Complex.ofReal_re]
    congr 1
    simp only [← Complex.reCLM_apply, map_sum]

/-- Expected squared output error `𝔼[‖G(HWx + n) - x‖^2]` for independent standard proper
complex Gaussian symbols `x ~ 𝒞𝒩(0, I)` and receiver noise `n ~ 𝒞𝒩(0, σ^2 I)` equals
`mseObjective G H W σ` (`\eqref{prob_constr}`). -/
theorem integral_mimoOutput_sub_sq_eq_mseObjective
    {ιR ιL : Type*} [Fintype ιR] [DecidableEq ιR] [Fintype ιL] [DecidableEq ιL] {T : ℕ}
    (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ)
    (W : Matrix (Fin T) ιL ℂ) (σ : ℝ) :
    (∫ p : (ιL → ℂ) × (ιR → ℂ),
        ∑ l : ιL, Complex.normSq (mimoOutput G H W p.1 p.2 l - p.1 l)
        ∂((properComplexGaussianMeasure (0 : ιL → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : ιR → ℂ) (((σ ^ 2 : ℝ) : ℂ) • 1)))) =
      mseObjective G H W σ := by
  set μx := properComplexGaussianMeasure (0 : ιL → ℂ) 1
  set C₂ : Matrix ιR ιR ℂ := ((σ ^ 2 : ℝ) : ℂ) • 1
  set μn := properComplexGaussianMeasure (0 : ιR → ℂ) C₂
  have hC₁ : (1 : Matrix ιL ιL ℂ).PosSemidef := Matrix.PosSemidef.one
  have hC₂_eq : C₂ = (σ ^ 2 : ℝ) • (1 : Matrix ιR ιR ℂ) := by
    ext i j
    simp [C₂, Complex.real_smul]
  have hC₂ : C₂.PosSemidef := by
    rw [hC₂_eq]
    exact Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hsplit : ∀ (x : ιL → ℂ) (n : ιR → ℂ) (l : ιL),
      mimoOutput G H W x n l - x l =
        (∑ r : ιR, G l r * n r) +
          (∑ j : ιL, (G * H * W - (1 : Matrix ιL ιL ℂ)) l j * x j) := by
    intro x n l
    rw [mimoOutput_apply, Matrix.mulVec_apply, dotProduct]
    simp only [Matrix.row_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hsig : (∑ r : ιR, G l r * (H *ᵥ (W *ᵥ x)) r) - x l =
        ∑ j : ιL, (G * H * W - (1 : Matrix ιL ιL ℂ)) l j * x j := by
      have h1 : (∑ r : ιR, G l r * (H *ᵥ (W *ᵥ x)) r) =
          ∑ j : ιL, (G * H * W) l j * x j := by
        calc (∑ r : ιR, G l r * (H *ᵥ (W *ᵥ x)) r)
            = ∑ r : ιR, ∑ t : Fin T, ∑ j : ιL, G l r * H r t * W t j * x j := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
          _ = ∑ t : Fin T, ∑ r : ιR, ∑ j : ιL, G l r * H r t * W t j * x j :=
              Finset.sum_comm
          _ = ∑ t : Fin T, ∑ j : ιL, ∑ r : ιR, G l r * H r t * W t j * x j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ j : ιL, ∑ t : Fin T, ∑ r : ιR, G l r * H r t * W t j * x j :=
              Finset.sum_comm
          _ = ∑ j : ιL, (G * H * W) l j * x j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Matrix.mul_apply, Finset.sum_mul]
      have h2 : x l = ∑ j : ιL, (1 : Matrix ιL ιL ℂ) l j * x j := by
        simp [Matrix.one_apply]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sub_mul]
    rw [add_sub_right_comm, hsig, add_comm]
  have hterm_int : ∀ l : ιL, Integrable
      (fun p : (ιL → ℂ) × (ιR → ℂ) ↦
        Complex.normSq (mimoOutput G H W p.1 p.2 l - p.1 l)) (μx.prod μn) := by
    intro l
    have hu := (integrable_and_integral_normSq_affine hC₁
      (fun j ↦ (G * H * W - (1 : Matrix ιL ιL ℂ)) l j) 0).1
    have hv := (integrable_and_integral_normSq_affine hC₂ (fun r ↦ G l r) 0).1
    simp only [add_zero] at hu hv
    have hbound_int : Integrable (fun p : (ιL → ℂ) × (ιR → ℂ) ↦
        2 * Complex.normSq (∑ r : ιR, G l r * p.2 r) +
          2 * Complex.normSq (∑ j : ιL, (G * H * W - (1 : Matrix ιL ιL ℂ)) l j * p.1 j))
        (μx.prod μn) :=
      ((hv.comp_snd μx).const_mul 2).add ((hu.comp_fst μn).const_mul 2)
    have hcont : Continuous (fun p : (ιL → ℂ) × (ιR → ℂ) ↦
        Complex.normSq (mimoOutput G H W p.1 p.2 l - p.1 l)) := by
      simp_rw [fun p : (ιL → ℂ) × (ιR → ℂ) ↦ hsplit p.1 p.2 l]
      fun_prop
    refine hbound_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [hsplit p.1 p.2 l, Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    set z : ℂ := ∑ r : ιR, G l r * p.2 r
    set w : ℂ := ∑ j : ιL, (G * H * W - (1 : Matrix ιL ιL ℂ)) l j * p.1 j
    have hpar : Complex.normSq (z + w) + Complex.normSq (z - w) =
        2 * Complex.normSq z + 2 * Complex.normSq w := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im]
      ring
    linarith [Complex.normSq_nonneg (z - w)]
  rw [integral_prod _ (integrable_finsetSum _ fun l _ ↦ hterm_int l)]
  have hinner : ∀ x : ιL → ℂ,
      (∫ n : ιR → ℂ, ∑ l : ιL, Complex.normSq (mimoOutput G H W x n l - x l) ∂μn) =
        ∑ l : ιL, (σ ^ 2 * (∑ r : ιR, Complex.normSq (G l r)) +
          Complex.normSq (∑ j : ιL, (G * H * W - (1 : Matrix ιL ιL ℂ)) l j * x j)) := by
    intro x
    simp_rw [hsplit x _ _]
    rw [integral_finsetSum _ fun l _ ↦
      (integrable_and_integral_normSq_affine hC₂ (fun r ↦ G l r) _).1]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(integrable_and_integral_normSq_affine hC₂ (fun r ↦ G l r) _).2]
    congr 1
    calc (∑ r : ιR, ∑ r' : ιR, (G l r * star (G l r') * C₂ r r').re)
        = ∑ r : ιR, (G l r * star (G l r) * ((σ ^ 2 : ℝ) : ℂ)).re := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single r
            (fun r' _ hr' ↦ by simp [C₂, Ne.symm hr'])
            (fun hr ↦ absurd (Finset.mem_univ r) hr)]
          simp [C₂]
      _ = ∑ r : ιR, σ ^ 2 * Complex.normSq (G l r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
      _ = σ ^ 2 * ∑ r : ιR, Complex.normSq (G l r) := (Finset.mul_sum _ _ _).symm
  simp_rw [hinner]
  have houter_term : ∀ l : ιL, Integrable (fun x : ιL → ℂ ↦
      σ ^ 2 * (∑ r : ιR, Complex.normSq (G l r)) +
        Complex.normSq (∑ j : ιL, (G * H * W - (1 : Matrix ιL ιL ℂ)) l j * x j)) μx := by
    intro l
    have hu := (integrable_and_integral_normSq_affine hC₁
      (fun j ↦ (G * H * W - (1 : Matrix ιL ιL ℂ)) l j) 0).1
    simp only [add_zero] at hu
    exact (integrable_const _).add hu
  rw [integral_finsetSum _ fun l _ ↦ houter_term l]
  have houter_eval : ∀ l : ιL,
      (∫ x : ιL → ℂ, (σ ^ 2 * (∑ r : ιR, Complex.normSq (G l r)) +
        Complex.normSq (∑ j : ιL, (G * H * W - (1 : Matrix ιL ιL ℂ)) l j * x j)) ∂μx) =
        σ ^ 2 * (∑ r : ιR, Complex.normSq (G l r)) +
          ∑ j : ιL, Complex.normSq ((G * H * W - (1 : Matrix ιL ιL ℂ)) l j) := by
    intro l
    have hu := integrable_and_integral_normSq_affine hC₁
      (fun j ↦ (G * H * W - (1 : Matrix ιL ιL ℂ)) l j) 0
    simp only [add_zero, Complex.normSq_zero] at hu
    rw [integral_add (integrable_const _) hu.1, integral_const, probReal_univ, one_smul, hu.2]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j
      (fun j' _ hj' ↦ by simp [Ne.symm hj'])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
      Matrix.one_apply_eq, mul_one, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [Finset.sum_congr rfl fun l _ ↦ houter_eval l, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_comm]
  rfl

end GaussianMSE

end PowerAndMSE

/-! ### Concrete 2-user witness verification -/

section Witness

private lemma witness_truncSingVals_ne_zero :
    ∀ (k : Fin 2) (l : Fin (witnessL k)),
      truncSingVals witnessSing witnessL_le_witnessR k l ≠ 0 := by
  intro k l
  fin_cases k <;> fin_cases l <;> simp

/-- Under Conjugate Detection, `sumSE` equals `conjSumSE` on the concrete 2-user witness. -/
theorem witness_sumSE_eq_conjSumSE
    (W : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ) (σ : ℝ) :
    sumSE W witnessH
        (fun k ↦ userConjDetector (witnessSing k) (witnessU k) (witnessL_le_witnessR k)) σ =
      conjSumSE W (truncRightSing witnessV witnessL_le_witnessR)
        (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2) σ :=
  sumSE_eq_conjSumSE W witnessH
    (fun k ↦ userConjDetector (witnessSing k) (witnessU k) (witnessL_le_witnessR k))
    (truncRightSing witnessV witnessL_le_witnessR)
    (fun kl ↦ truncSingVals witnessSing witnessL_le_witnessR kl.1 kl.2)
    σ witnessU witnessSing witnessV witness_isUserReducedSVD witnessL_le_witnessR
    witness_truncSingVals_ne_zero (fun _ l r ↦ userConjDetector_apply _ _ _ l r)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Stochastic MSE equivalence instantiated on the concrete 2-user witness. -/
theorem witness_integral_mimoOutput_sub_sq_eq_mseObjective
    (G : Matrix (Σ k, Fin (witnessL k)) (Σ k, Fin (witnessR k)) ℂ)
    (W : Matrix (Fin 4) (Σ k, Fin (witnessL k)) ℂ) (σ : ℝ) :
    (∫ p : ((Σ k, Fin (witnessL k)) → ℂ) × ((Σ k, Fin (witnessR k)) → ℂ),
        ∑ l : Σ k, Fin (witnessL k),
          Complex.normSq (mimoOutput G (rowStackChannel witnessH) W p.1 p.2 l - p.1 l)
        ∂((TauCeti.Probability.properComplexGaussianMeasure
            (0 : (Σ k, Fin (witnessL k)) → ℂ) 1).prod
          (TauCeti.Probability.properComplexGaussianMeasure
            (0 : (Σ k, Fin (witnessR k)) → ℂ) (((σ ^ 2 : ℝ) : ℂ) • 1)))) =
      mseObjective G (rowStackChannel witnessH) W σ :=
  integral_mimoOutput_sub_sq_eq_mseObjective G (rowStackChannel witnessH) W σ

end Witness

end Papers.arxiv_2107_00853

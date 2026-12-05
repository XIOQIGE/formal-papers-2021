module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charao, Alessandra Piske, Ryo
   Ikehata, "A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and
   decay rates", arXiv:2104.08468, https://arxiv.org/abs/2104.08468, DOI:
   https://doi.org/10.3934/dcds.2021189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_08468.BasicEstimates
public import «Papers».arxiv_2104_08468.CharacteristicRoots
public import «Papers».arxiv_2104_08468.FourierSolution
public import «Papers».arxiv_2104_08468.LogSobolevSpaces

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# High-Frequency Asymptotic Profile `φ₂` and Proposition 4.2

High-frequency asymptotic profile `profilePhi2` ($\varphi_2$), auxiliary function `highFreqR`
($R(\xi)$), six remainders `highFreqG1`--`highFreqG6` ($G_1, \dots, G_6$), Proposition 4.2
(``) in both fixed-`l` and uniform-in-`l` forms, and the low-frequency
exponential decay estimates `\eqref{varphi_2baixafrequencia}` and `\eqref{estimatevarphi_2low}` for
$\varphi_2$ (`arXiv:2104.08468`).

## Main declarations

- **High-frequency profile**: `profilePhi2`, `memLp_profilePhi2`, `profilePhi2Lp`,
  `coeFn_profilePhi2Lp`.
- **Auxiliary function `R(ξ)` & algebraic bounds**: `highFreqR`, `highFreqR_nonneg`,
  `charB_eq_sqrt_logWeight_mul_highFreqR`, `highFreqR_sq_bounds`, `sqrt_logWeight_sub_charB_eq`,
  `sqrt_logWeight_sub_charB_le`, `inv_charB_sub_inv_sqrt_logWeight_eq`,
  `inv_charB_sub_inv_sqrt_logWeight_sq_le`, `charB_sub_sqrt_logWeight_div_charB_eq`,
  `charB_sub_sqrt_logWeight_div_charB_sq_le`.
- **Remainders `G₁..G₆` & identity `\eqref{u-perfil}`**: `highFreqG1`, `highFreqG2`,
  `highFreqG3`, `highFreqG4`, `highFreqG5`, `highFreqG6`, `highFreqG2_eq_mvt`,
  `highFreqG6_eq_mvt`, `fourierSol_sub_profilePhi2_eq_sum_G`.
- **Individual remainder bounds & Proposition 4.2**: `integral_norm_sq_highFreqG1_le`,
  `integral_norm_sq_highFreqG2_le`, `integral_norm_sq_highFreqG3_le`,
  `integral_norm_sq_highFreqG4_le`, `integral_norm_sq_highFreqG5_le`,
  `integral_norm_sq_highFreqG6_le`, `proposition_highFrequency`,
  `proposition_highFrequency_uniform`.
- **Low-frequency exponential decay of `φ₂`**: `profilePhi2_lowFreq_decay_fourier`,
  `profilePhi2_lowFreq_decay`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - High-frequency profile `\eqref{defvarphi_2}`, remainders $G_1, \dots, G_6$, and identity
    `\eqref{u-perfil}` (Section 4.2(ii), lines 1205–1247): `profilePhi2`, `highFreqG1`--
    `highFreqG6`, `highFreqG2_eq_mvt`, `highFreqG6_eq_mvt`,
    `fourierSol_sub_profilePhi2_eq_sum_G`.
  - Auxiliary function $R(\xi)$ `\eqref{defR(t,xi)}` and `\eqref{ineq16/15}` (lines 1276–1301,
    1333–1335, 1356–1359): `highFreqR`, `highFreqR_sq_bounds`, and the algebraic estimates.
  - Individual remainder estimates and Proposition 4.2 (``, lines
    1258–1374): `integral_norm_sq_highFreqG1_le`--`integral_norm_sq_highFreqG6_le`,
    `proposition_highFrequency`, `proposition_highFrequency_uniform`.
  - Low-frequency decay of $\varphi_2$ in `\eqref{varphi_2baixafrequencia}` and
    `\eqref{estimatevarphi_2low}` (Section 4.3, lines 1407–1414, 1570–1572):
    `profilePhi2_lowFreq_decay_fourier`, `profilePhi2_lowFreq_decay`.

## Formalization Notes

- `\eqref{varphi_2baixafrequencia}` (`main.tex:1409–1414`, `t ≥ 0`) and
  `\eqref{estimatevarphi_2low}` (`main.tex:1570–1572`, `t > 0`) omit the unnormalized Plancherel
  factor $(2\pi)^n$ on the right-hand side, and `main.tex:1411–1412` shrinks the second integral
  domain from $|\xi| \le \sqrt{e-1}$ to $|\xi| \le 1 < \sqrt{e-1}$. The sharp spatial-norm repair
  is `profilePhi2_lowFreq_decay`, and compiling counterexamples to all three literal inequalities
  appear in `ErrataCounterexamples.lean` (`README.md` `## Formalization Notes` §3).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2104_08468

/-! ### High-frequency asymptotic profile `φ₂` (`\eqref{defvarphi_2}`) -/

/-- High-frequency asymptotic profile $\varphi_2(t, \xi)$ from `\eqref{defvarphi_2}`
(`main.tex:1226`), guarded at $\xi = 0$ so pointwise bounds hold everywhere and agree a.e. with
the unguarded formula. -/
def profilePhi2 {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if ξ = 0 then 0 else
    ((Real.exp (-t / (2 * logWeight ξ)) *
      (Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)) : ℝ) : ℂ) *
      paperFourierLp n u₁ ξ +
    ((Real.exp (-t / (2 * logWeight ξ)) *
      Real.cos (Real.sqrt (logWeight ξ) * t) : ℝ) : ℂ) *
      paperFourierLp n u₀ ξ

/-- Value of `profilePhi2` at `ξ = 0`. -/
@[simp, grind =]
theorem profilePhi2_zero {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    profilePhi2 u₀ u₁ t 0 = 0 := by
  simp [profilePhi2]

/-- Evaluation of `profilePhi2` for `ξ ≠ 0`. -/
theorem profilePhi2_of_ne_zero {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    profilePhi2 u₀ u₁ t ξ =
      ((Real.exp (-t / (2 * logWeight ξ)) *
        (Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)) : ℝ) : ℂ) *
        paperFourierLp n u₁ ξ +
      ((Real.exp (-t / (2 * logWeight ξ)) *
        Real.cos (Real.sqrt (logWeight ξ) * t) : ℝ) : ℂ) *
        paperFourierLp n u₀ ξ := by
  simp [profilePhi2, hξ]

private lemma abs_sin_sqrt_div_sqrt_le {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) :
    |Real.sin (Real.sqrt w * t) / Real.sqrt w| ≤ t := by
  have hsq : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
  calc
    |Real.sin (Real.sqrt w * t)| ≤ |Real.sqrt w * t| := Real.abs_sin_le_abs
    _ = t * Real.sqrt w := by rw [abs_of_nonneg (mul_nonneg hsq.le ht), mul_comm]

/-- For every `t ≥ 0` and `u₀, u₁ ∈ L²(ℝⁿ)`, `profilePhi2 u₀ u₁ t` belongs to `L²(ℝⁿ)`. -/
theorem memLp_profilePhi2 {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (profilePhi2 u₀ u₁ t) 2 volume := by
  let m₁ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    if ξ = 0 then 0 else
      ((Real.exp (-t / (2 * logWeight ξ)) *
        (Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)) : ℝ) : ℂ)
  let m₀ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    if ξ = 0 then 0 else
      ((Real.exp (-t / (2 * logWeight ξ)) *
        Real.cos (Real.sqrt (logWeight ξ) * t) : ℝ) : ℂ)
  have hm0_set : MeasurableSet ({ξ : EuclideanSpace ℝ (Fin n) | ξ = 0}) :=
    measurableSet_singleton 0
  have hw_meas : Measurable (logWeight (n := n)) := (continuous_logWeight n).measurable
  have hm₁_meas : AEStronglyMeasurable m₁ volume := by
    refine (Measurable.ite hm0_set measurable_const ?_).aestronglyMeasurable
    exact Complex.continuous_ofReal.measurable.comp
      ((((measurable_const.div (measurable_const.mul hw_meas)).exp).mul
        (((hw_meas.sqrt.mul_const t).sin).div hw_meas.sqrt)))
  have hm₀_meas : AEStronglyMeasurable m₀ volume := by
    refine (Measurable.ite hm0_set measurable_const ?_).aestronglyMeasurable
    exact Complex.continuous_ofReal.measurable.comp
      ((((measurable_const.div (measurable_const.mul hw_meas)).exp).mul
        ((hw_meas.sqrt.mul_const t).cos)))
  have hm₁_bd : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), ‖m₁ ξ‖ ≤ t :=
    Eventually.of_forall fun ξ ↦ by
      dsimp only [m₁]
      split_ifs with hξ
      · simpa using ht
      · have hw : 0 < logWeight ξ := logWeight_pos hξ
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-t / (2 * logWeight ξ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (by positivity))
        calc
          Real.exp (-t / (2 * logWeight ξ)) *
              |Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)|
            ≤ 1 * t := mul_le_mul hexp (abs_sin_sqrt_div_sqrt_le hw ht) (abs_nonneg _) zero_le_one
          _ = t := one_mul t
  have hm₀_bd : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), ‖m₀ ξ‖ ≤ 1 :=
    Eventually.of_forall fun ξ ↦ by
      dsimp only [m₀]
      split_ifs with hξ
      · simp
      · have hw : 0 < logWeight ξ := logWeight_pos hξ
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-t / (2 * logWeight ξ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (by positivity))
        calc
          Real.exp (-t / (2 * logWeight ξ)) * |Real.cos (Real.sqrt (logWeight ξ) * t)|
            ≤ 1 * 1 := mul_le_mul hexp (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
  have h1 : MemLp (fun ξ ↦ m₁ ξ * paperFourierLp n u₁ ξ) 2 volume :=
    memLp_mul_of_ae_norm_le hm₁_meas hm₁_bd (paperFourierLp n u₁)
  have h0 : MemLp (fun ξ ↦ m₀ ξ * paperFourierLp n u₀ ξ) 2 volume :=
    memLp_mul_of_ae_norm_le hm₀_meas hm₀_bd (paperFourierLp n u₀)
  have heq : profilePhi2 u₀ u₁ t =
      fun ξ ↦ m₁ ξ * paperFourierLp n u₁ ξ + m₀ ξ * paperFourierLp n u₀ ξ := by
    ext ξ
    dsimp only [profilePhi2, m₁, m₀]
    split_ifs <;> simp
  rw [heq]
  exact h1.add h0

/-- The high-frequency profile `profilePhi2 u₀ u₁ t` packaged as an `Lp ℂ 2 volume` element
for `t ≥ 0`. -/
def profilePhi2Lp {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_profilePhi2 u₀ u₁ ht).toLp (profilePhi2 u₀ u₁ t)

/-- Almost-everywhere evaluation of `profilePhi2Lp`. -/
theorem coeFn_profilePhi2Lp {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) :
    (⇑(profilePhi2Lp u₀ u₁ ht) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      profilePhi2 u₀ u₁ t :=
  MemLp.coeFn_toLp (memLp_profilePhi2 u₀ u₁ ht)

/-! ### Auxiliary function `R(ξ)` (`\eqref{defR(t,xi)}`) and algebraic bounds -/

/-- Auxiliary function
$R(\xi) = \sqrt{1 - \frac{1}{4\log(1+|\xi|^2)(1+\log(1+|\xi|^2))^2}}$
from `\eqref{defR(t,xi)}` (`main.tex:1277`). -/
def highFreqR {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (1 - 1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2))

/-- `highFreqR ξ` is nonnegative for every `ξ`. -/
theorem highFreqR_nonneg {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ highFreqR ξ :=
  Real.sqrt_nonneg _

/-- For `freqDelta ≤ ‖ξ‖`, `ξ ≠ 0` and `0 < logWeight ξ`. -/
private lemma logWeight_pos_of_freqDelta_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta ≤ ‖ξ‖) : 0 < logWeight ξ := by
  have hne : ξ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hξ
    linarith [freqDelta_pos]
  exact logWeight_pos hne

/-- For `freqDelta ≤ ‖ξ‖`, `1 ≤ 4 * logWeight ξ * shiftedLogWeight ξ ^ 2`. -/
private lemma one_le_four_mul_logWeight_mul_shifted_sq {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta ≤ ‖ξ‖) :
    1 ≤ 4 * logWeight ξ * shiftedLogWeight ξ ^ 2 := by
  have hD : charDisc ξ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    linarith [(charDisc_pos_iff ξ).1 hpos]
  unfold charDisc at hD
  linarith

/-- For `freqDelta ≤ ‖ξ‖`, the square of `highFreqR ξ` equals
`1 - 1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2)`. -/
theorem highFreqR_sq {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : freqDelta ≤ ‖ξ‖) :
    highFreqR ξ ^ 2 = 1 - 1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2) := by
  have hw := logWeight_pos_of_freqDelta_le hξ
  have hs := shiftedLogWeight_pos ξ
  have hge := one_le_four_mul_logWeight_mul_shifted_sq hξ
  have hnn : 0 ≤ 1 - 1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2) := by
    have hle : 1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2) ≤ 1 :=
      div_le_one_of_le₀ hge (by positivity)
    linarith
  exact Real.sq_sqrt hnn

/-- For `freqDelta < ‖ξ‖`, `highFreqR ξ > 0`. -/
theorem highFreqR_pos_of_freqDelta_lt {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta < ‖ξ‖) : 0 < highFreqR ξ := by
  have hw := logWeight_pos_of_freqDelta_le hξ.le
  have hs := shiftedLogWeight_pos ξ
  have hD : charDisc ξ < 0 := (charDisc_neg_iff ξ).2 hξ
  unfold charDisc at hD
  have hlt : 1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  exact Real.sqrt_pos.2 (by linarith)

/-- Factorization `b(ξ) = √(log(1+|ξ|²)) * R(ξ)` for `freqDelta ≤ ‖ξ‖`. -/
theorem charB_eq_sqrt_logWeight_mul_highFreqR {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta ≤ ‖ξ‖) :
    charB ξ = Real.sqrt (logWeight ξ) * highFreqR ξ := by
  have hw := logWeight_pos_of_freqDelta_le hξ
  have hs := shiftedLogWeight_pos ξ
  have hsq : charB ξ ^ 2 = (Real.sqrt (logWeight ξ) * highFreqR ξ) ^ 2 := by
    have hab := charA_sq_add_charB_sq hξ
    rw [mul_pow, Real.sq_sqrt hw.le, highFreqR_sq hξ]
    have hA : charA ξ ^ 2 = 1 / (4 * shiftedLogWeight ξ ^ 2) := by
      unfold charA
      field_simp [hs.ne']
      ring
    have hB : charB ξ ^ 2 = logWeight ξ - 1 / (4 * shiftedLogWeight ξ ^ 2) := by linarith
    rw [hB]
    field_simp [hw.ne', hs.ne']
  exact (sq_eq_sq₀ (charB_nonneg ξ) (mul_nonneg (Real.sqrt_nonneg _) (highFreqR_nonneg ξ))).1 hsq

/-- Two-sided bounds `\eqref{ineq16/15}` (`main.tex:1299`) on `highFreqR ξ ^ 2` for
`√(e - 1) ≤ ‖ξ‖`: `15 / 16 ≤ R(ξ)² ≤ 1` and `1 ≤ 1 / R(ξ)² ≤ 16 / 15`. -/
theorem highFreqR_sq_bounds {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) :
    15 / 16 ≤ highFreqR ξ ^ 2 ∧ highFreqR ξ ^ 2 ≤ 1 ∧
      1 ≤ 1 / highFreqR ξ ^ 2 ∧ 1 / highFreqR ξ ^ 2 ≤ 16 / 15 := by
  have hδ : freqDelta < ‖ξ‖ := lt_of_lt_of_le freqDelta_lt_sqrt_exp_sub_one hξ
  have hw1 : 1 ≤ logWeight ξ := one_le_logWeight_of_sqrt_exp_sub_one_le hξ
  have hs2 : 2 ≤ shiftedLogWeight ξ := by
    rw [shiftedLogWeight_def, ← logWeight_def]; linarith
  have hprod : 16 ≤ 4 * logWeight ξ * shiftedLogWeight ξ ^ 2 := by nlinarith
  have hsq := highFreqR_sq hδ.le
  have hinv_le : 1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2) ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) hprod
  have hinv_pos : 0 < 1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2) := by positivity
  have hlow : 15 / 16 ≤ highFreqR ξ ^ 2 := by linarith
  have hupp : highFreqR ξ ^ 2 ≤ 1 := by linarith
  have hR2_pos : 0 < highFreqR ξ ^ 2 := by linarith
  refine ⟨hlow, hupp, ?_, ?_⟩
  · rw [one_le_div hR2_pos]; exact hupp
  · rw [div_le_div_iff₀ hR2_pos (by norm_num)]; linarith

/-- Exact identity for `√(log(1+|ξ|²)) - b(ξ)` (`main.tex:1282`) on `freqDelta ≤ ‖ξ‖`. -/
theorem sqrt_logWeight_sub_charB_eq {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta ≤ ‖ξ‖) :
    Real.sqrt (logWeight ξ) - charB ξ =
      1 / (4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ) * (1 + highFreqR ξ)) := by
  have hw := logWeight_pos_of_freqDelta_le hξ
  have hsw : 0 < Real.sqrt (logWeight ξ) := Real.sqrt_pos.2 hw
  have hs := shiftedLogWeight_pos ξ
  have h1R : 0 < 1 + highFreqR ξ := by linarith [highFreqR_nonneg ξ]
  rw [charB_eq_sqrt_logWeight_mul_highFreqR hξ]
  have hdiff : (1 - highFreqR ξ) * (1 + highFreqR ξ) =
      1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2) := by
    have hsq := highFreqR_sq hξ
    linarith [show (1 - highFreqR ξ) * (1 + highFreqR ξ) = 1 - highFreqR ξ ^ 2 by ring]
  have hmul : (Real.sqrt (logWeight ξ) - Real.sqrt (logWeight ξ) * highFreqR ξ) *
      (1 + highFreqR ξ) =
      1 / (4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ)) := by
    calc
      (Real.sqrt (logWeight ξ) - Real.sqrt (logWeight ξ) * highFreqR ξ) * (1 + highFreqR ξ)
        = Real.sqrt (logWeight ξ) * ((1 - highFreqR ξ) * (1 + highFreqR ξ)) := by ring
      _ = Real.sqrt (logWeight ξ) * (1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2)) := by
            rw [hdiff]
      _ = 1 / (4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ)) := by
            have hsqw : Real.sqrt (logWeight ξ) * Real.sqrt (logWeight ξ) = logWeight ξ :=
              Real.mul_self_sqrt hw.le
            field_simp [hw.ne', hsw.ne', hs.ne']
            linarith
  rw [eq_div_iff (by positivity)]
  have : (Real.sqrt (logWeight ξ) - Real.sqrt (logWeight ξ) * highFreqR ξ) *
      (4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ) * (1 + highFreqR ξ)) =
      (4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ)) *
        ((Real.sqrt (logWeight ξ) - Real.sqrt (logWeight ξ) * highFreqR ξ) *
          (1 + highFreqR ξ)) := by ring
  rw [this, hmul]
  field_simp [hsw.ne', hs.ne']

/-- Upper bound `√(log(1+|ξ|²)) - b(ξ) ≤ 1 / (4 (1+w)² √w)` (`main.tex:1283`) on
`freqDelta ≤ ‖ξ‖`. -/
theorem sqrt_logWeight_sub_charB_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta ≤ ‖ξ‖) :
    Real.sqrt (logWeight ξ) - charB ξ ≤
      1 / (4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ)) := by
  rw [sqrt_logWeight_sub_charB_eq hξ]
  have hw := logWeight_pos_of_freqDelta_le hξ
  have hsw : 0 < Real.sqrt (logWeight ξ) := Real.sqrt_pos.2 hw
  have hs := shiftedLogWeight_pos ξ
  have hden : 4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ) ≤
      4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ) * (1 + highFreqR ξ) :=
    le_mul_of_one_le_right (by positivity) (by linarith [highFreqR_nonneg ξ])
  exact one_div_le_one_div_of_le (by positivity) hden

/-- Exact identity for `1 / b(ξ) - 1 / √(log(1+|ξ|²))` (`main.tex:1333–1334`) on
`freqDelta < ‖ξ‖`. -/
theorem inv_charB_sub_inv_sqrt_logWeight_eq {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta < ‖ξ‖) :
    1 / charB ξ - 1 / Real.sqrt (logWeight ξ) =
      1 / (4 * logWeight ξ * Real.sqrt (logWeight ξ) * shiftedLogWeight ξ ^ 2 *
        highFreqR ξ * (1 + highFreqR ξ)) := by
  have hw := logWeight_pos_of_freqDelta_le hξ.le
  have hsw : 0 < Real.sqrt (logWeight ξ) := Real.sqrt_pos.2 hw
  have hs := shiftedLogWeight_pos ξ
  have hR : 0 < highFreqR ξ := highFreqR_pos_of_freqDelta_lt hξ
  have hB : 0 < charB ξ := charB_pos_of_freqDelta_lt hξ
  have h1R : 0 < 1 + highFreqR ξ := by linarith
  have hsub : 1 / charB ξ - 1 / Real.sqrt (logWeight ξ) =
      (Real.sqrt (logWeight ξ) - charB ξ) / (charB ξ * Real.sqrt (logWeight ξ)) := by
    field_simp [hB.ne', hsw.ne']
  rw [hsub, sqrt_logWeight_sub_charB_eq hξ.le, charB_eq_sqrt_logWeight_mul_highFreqR hξ.le]
  field_simp [hw.ne', hsw.ne', hs.ne', hR.ne', h1R.ne']
  exact (Real.sq_sqrt hw.le).symm

/-- Quadratic bound on `1 / b(ξ) - 1 / √(log(1+|ξ|²))` (`main.tex:1342`) for `√(e - 1) ≤ ‖ξ‖`. -/
theorem inv_charB_sub_inv_sqrt_logWeight_sq_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) :
    (1 / charB ξ - 1 / Real.sqrt (logWeight ξ)) ^ 2 ≤
      1 / (15 * logWeight ξ ^ 3 * shiftedLogWeight ξ ^ 4) := by
  have hδ : freqDelta < ‖ξ‖ := lt_of_lt_of_le freqDelta_lt_sqrt_exp_sub_one hξ
  have hw : 0 < logWeight ξ :=
    lt_of_lt_of_le zero_lt_one (one_le_logWeight_of_sqrt_exp_sub_one_le hξ)
  have hs := shiftedLogWeight_pos ξ
  have hR_bounds := highFreqR_sq_bounds hξ
  have h1R : 1 ≤ (1 + highFreqR ξ) ^ 2 := by nlinarith [highFreqR_nonneg ξ]
  have hcoeff : 15 ≤ 16 * highFreqR ξ ^ 2 * (1 + highFreqR ξ) ^ 2 := by nlinarith [hR_bounds.1]
  rw [inv_charB_sub_inv_sqrt_logWeight_eq hδ, div_pow, one_pow]
  have hden_eq : (4 * logWeight ξ * Real.sqrt (logWeight ξ) * shiftedLogWeight ξ ^ 2 *
      highFreqR ξ * (1 + highFreqR ξ)) ^ 2 =
      (16 * highFreqR ξ ^ 2 * (1 + highFreqR ξ) ^ 2) *
        (logWeight ξ ^ 3 * shiftedLogWeight ξ ^ 4) := by
    have hsq : Real.sqrt (logWeight ξ) ^ 2 = logWeight ξ := Real.sq_sqrt hw.le
    calc
      (4 * logWeight ξ * Real.sqrt (logWeight ξ) * shiftedLogWeight ξ ^ 2 *
          highFreqR ξ * (1 + highFreqR ξ)) ^ 2
        = 16 * highFreqR ξ ^ 2 * (1 + highFreqR ξ) ^ 2 *
            (logWeight ξ ^ 2 * Real.sqrt (logWeight ξ) ^ 2 * shiftedLogWeight ξ ^ 4) := by ring
      _ = (16 * highFreqR ξ ^ 2 * (1 + highFreqR ξ) ^ 2) *
            (logWeight ξ ^ 3 * shiftedLogWeight ξ ^ 4) := by rw [hsq]; ring
  rw [hden_eq]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hpos : 0 ≤ logWeight ξ ^ 3 * shiftedLogWeight ξ ^ 4 := by positivity
  nlinarith

/-- Exact identity for `(b(ξ) - √(log(1+|ξ|²))) / b(ξ)` (`main.tex:1356`) on
`freqDelta < ‖ξ‖`. -/
theorem charB_sub_sqrt_logWeight_div_charB_eq {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta < ‖ξ‖) :
    (charB ξ - Real.sqrt (logWeight ξ)) / charB ξ =
      -1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2 * highFreqR ξ * (1 + highFreqR ξ)) := by
  have hw := logWeight_pos_of_freqDelta_le hξ.le
  have hsw : 0 < Real.sqrt (logWeight ξ) := Real.sqrt_pos.2 hw
  have hs := shiftedLogWeight_pos ξ
  have hR : 0 < highFreqR ξ := highFreqR_pos_of_freqDelta_lt hξ
  have h1R : 0 < 1 + highFreqR ξ := by linarith
  have hneg : charB ξ - Real.sqrt (logWeight ξ) = -(Real.sqrt (logWeight ξ) - charB ξ) := by ring
  rw [hneg, neg_div, sqrt_logWeight_sub_charB_eq hξ.le, charB_eq_sqrt_logWeight_mul_highFreqR hξ.le]
  field_simp [hw.ne', hsw.ne', hs.ne', hR.ne', h1R.ne']
  rw [Real.sq_sqrt hw.le]

/-- Quadratic bound on `(b(ξ) - √(log(1+|ξ|²))) / b(ξ)` (`main.tex:1359`) for
`√(e - 1) ≤ ‖ξ‖`. -/
theorem charB_sub_sqrt_logWeight_div_charB_sq_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) :
    ((charB ξ - Real.sqrt (logWeight ξ)) / charB ξ) ^ 2 ≤
      1 / (15 * logWeight ξ ^ 2 * shiftedLogWeight ξ ^ 4) := by
  have hδ : freqDelta < ‖ξ‖ := lt_of_lt_of_le freqDelta_lt_sqrt_exp_sub_one hξ
  have hw : 0 < logWeight ξ :=
    lt_of_lt_of_le zero_lt_one (one_le_logWeight_of_sqrt_exp_sub_one_le hξ)
  have hs := shiftedLogWeight_pos ξ
  have hR_bounds := highFreqR_sq_bounds hξ
  have h1R : 1 ≤ (1 + highFreqR ξ) ^ 2 := by nlinarith [highFreqR_nonneg ξ]
  have hcoeff : 15 ≤ 16 * highFreqR ξ ^ 2 * (1 + highFreqR ξ) ^ 2 := by nlinarith [hR_bounds.1]
  rw [charB_sub_sqrt_logWeight_div_charB_eq hδ, div_pow, neg_one_sq]
  have hden_eq : (4 * logWeight ξ * shiftedLogWeight ξ ^ 2 * highFreqR ξ * (1 + highFreqR ξ)) ^ 2 =
      (16 * highFreqR ξ ^ 2 * (1 + highFreqR ξ) ^ 2) *
        (logWeight ξ ^ 2 * shiftedLogWeight ξ ^ 4) := by ring
  rw [hden_eq]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hpos : 0 ≤ logWeight ξ ^ 2 * shiftedLogWeight ξ ^ 4 := by positivity
  nlinarith

/-! ### Six high-frequency remainders `G₁..G₆` and identity `\eqref{u-perfil}` -/

/-- First high-frequency remainder $G_1(t, \xi)$ (`main.tex:1240`). -/
def highFreqG1 {n : ℕ}
    (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((Real.exp (-charA ξ * t) - Real.exp (-t / (2 * logWeight ξ))) *
    Real.cos (Real.sqrt (logWeight ξ) * t) : ℝ) : ℂ) * paperFourierLp n u₀ ξ

/-- Second high-frequency remainder $G_2(t, \xi)$ (`main.tex:1241`), written in exact difference
form (equivalent to the mean-value representation by `highFreqG2_eq_mvt`). -/
def highFreqG2 {n : ℕ}
    (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((Real.exp (-charA ξ * t) *
    (Real.cos (charB ξ * t) - Real.cos (Real.sqrt (logWeight ξ) * t)) : ℝ) : ℂ) *
    paperFourierLp n u₀ ξ

/-- Third high-frequency remainder $G_3(t, \xi)$ (`main.tex:1242`). -/
def highFreqG3 {n : ℕ}
    (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((charA ξ / charB ξ) * Real.exp (-charA ξ * t) * Real.sin (charB ξ * t) : ℝ) : ℂ) *
    paperFourierLp n u₀ ξ

/-- Fourth high-frequency remainder $G_4(t, \xi)$ (`main.tex:1243`). -/
def highFreqG4 {n : ℕ}
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((Real.exp (-charA ξ * t) * (1 / charB ξ - 1 / Real.sqrt (logWeight ξ)) *
    Real.sin (Real.sqrt (logWeight ξ) * t) : ℝ) : ℂ) * paperFourierLp n u₁ ξ

/-- Fifth high-frequency remainder $G_5(t, \xi)$ (`main.tex:1244`). -/
def highFreqG5 {n : ℕ}
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((1 / Real.sqrt (logWeight ξ)) *
    (Real.exp (-charA ξ * t) - Real.exp (-t / (2 * logWeight ξ))) *
    Real.sin (Real.sqrt (logWeight ξ) * t) : ℝ) : ℂ) * paperFourierLp n u₁ ξ

/-- Sixth high-frequency remainder $G_6(t, \xi)$ (`main.tex:1245`), written in exact difference
form (equivalent to the mean-value representation by `highFreqG6_eq_mvt`). -/
def highFreqG6 {n : ℕ}
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((1 / charB ξ) * Real.exp (-charA ξ * t) *
    (Real.sin (charB ξ * t) - Real.sin (Real.sqrt (logWeight ξ) * t)) : ℝ) : ℂ) *
    paperFourierLp n u₁ ξ

/-- Strict inequality `charB ξ < √(log(1+|ξ|²))` for `freqDelta ≤ ‖ξ‖`. -/
private lemma charB_lt_sqrt_logWeight {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : freqDelta ≤ ‖ξ‖) : charB ξ < Real.sqrt (logWeight ξ) := by
  have hab := charA_sq_add_charB_sq hξ
  have ha : 0 < charA ξ := charA_pos ξ
  have hsq : charB ξ ^ 2 < logWeight ξ := by nlinarith
  rw [← Real.sqrt_sq (charB_nonneg ξ)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Mean-value representation of `highFreqG2` (`main.tex:1208, 1241`): for `freqDelta ≤ ‖ξ‖` and
`0 < t`, there exists `θ ∈ (b(ξ) t, √(log(1+|ξ|²)) t)` with
`G₂(t,ξ) = t e^{-a(ξ)t} sin(θ) (√(log(1+|ξ|²)) - b(ξ)) û₀(ξ)`. -/
theorem highFreqG2_eq_mvt {n : ℕ}
    (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 < t) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : freqDelta ≤ ‖ξ‖) :
    ∃ θ ∈ Set.Ioo (charB ξ * t) (Real.sqrt (logWeight ξ) * t),
      highFreqG2 u₀ t ξ =
        ((t * Real.exp (-charA ξ * t) * Real.sin θ *
          (Real.sqrt (logWeight ξ) - charB ξ) : ℝ) : ℂ) * paperFourierLp n u₀ ξ := by
  have hlt : charB ξ * t < Real.sqrt (logWeight ξ) * t :=
    mul_lt_mul_of_pos_right (charB_lt_sqrt_logWeight hξ) ht
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x ↦ -Real.sin x) hlt
    Real.continuous_cos.continuousOn (fun x _ ↦ Real.hasDerivAt_cos x)
  have hdiff : Real.cos (charB ξ * t) - Real.cos (Real.sqrt (logWeight ξ) * t) =
      t * Real.sin θ * (Real.sqrt (logWeight ξ) - charB ξ) := by
    have hne : Real.sqrt (logWeight ξ) * t - charB ξ * t ≠ 0 := sub_ne_zero.2 hlt.ne'
    have h1 := (eq_div_iff hne).1 hθ_eq
    linarith
  refine ⟨θ, hθ_mem, ?_⟩
  unfold highFreqG2
  rw [hdiff]
  push_cast
  ring

/-- Mean-value representation of `highFreqG6` (`main.tex:1212, 1245`): for `freqDelta ≤ ‖ξ‖` and
`0 < t`, there exists `η ∈ (b(ξ) t, √(log(1+|ξ|²)) t)` with
`G₆(t,ξ) = t e^{-a(ξ)t} (1/b(ξ)) cos(η) (b(ξ) - √(log(1+|ξ|²))) û₁(ξ)`. -/
theorem highFreqG6_eq_mvt {n : ℕ}
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 < t) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : freqDelta ≤ ‖ξ‖) :
    ∃ η ∈ Set.Ioo (charB ξ * t) (Real.sqrt (logWeight ξ) * t),
      highFreqG6 u₁ t ξ =
        ((t * Real.exp (-charA ξ * t) * (1 / charB ξ) * Real.cos η *
          (charB ξ - Real.sqrt (logWeight ξ)) : ℝ) : ℂ) * paperFourierLp n u₁ ξ := by
  have hlt : charB ξ * t < Real.sqrt (logWeight ξ) * t :=
    mul_lt_mul_of_pos_right (charB_lt_sqrt_logWeight hξ) ht
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
    Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x)
  have hdiff : Real.sin (charB ξ * t) - Real.sin (Real.sqrt (logWeight ξ) * t) =
      t * Real.cos η * (charB ξ - Real.sqrt (logWeight ξ)) := by
    have hne : Real.sqrt (logWeight ξ) * t - charB ξ * t ≠ 0 := sub_ne_zero.2 hlt.ne'
    have h1 := (eq_div_iff hne).1 hη_eq
    linarith
  refine ⟨η, hη_mem, ?_⟩
  unfold highFreqG6
  rw [hdiff]
  push_cast
  ring

/-- Exact decomposition `\eqref{u-perfil}` (`main.tex:1230–1247`): for `freqDelta < ‖ξ‖` (and in
particular for `√(e - 1) ≤ ‖ξ‖`), `û(t,ξ) - φ₂(t,ξ) = G₁ + G₂ + G₃ + G₄ + G₅ + G₆`. -/
theorem fourierSol_sub_profilePhi2_eq_sum_G {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : freqDelta < ‖ξ‖) :
    fourierSol (paperFourierLp n u₀ ξ) (paperFourierLp n u₁ ξ) t ξ - profilePhi2 u₀ u₁ t ξ =
      highFreqG1 u₀ t ξ + highFreqG2 u₀ t ξ + highFreqG3 u₀ t ξ +
        highFreqG4 u₁ t ξ + highFreqG5 u₁ t ξ + highFreqG6 u₁ t ξ := by
  have hne : ξ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hξ
    linarith [freqDelta_pos]
  rw [fourierSol_eq_highFreq _ _ hξ, profilePhi2_of_ne_zero u₀ u₁ hne]
  unfold highFreqG1 highFreqG2 highFreqG3 highFreqG4 highFreqG5 highFreqG6
  push_cast
  ring

/-! ### Pointwise and integral estimates for `G₁..G₆` and Proposition 4.2 -/

private lemma exp_neg_div_rpow_of_mul_le {ν B t : ℝ} {n : ℕ}
    (ξ : EuclideanSpace ℝ (Fin n)) (ht : 0 < t)
    (h : t ^ ν * Real.exp (-1 * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ (-1 : ℝ) * t) ≤
      B * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ (-(-1 : ℝ) * ν)) :
    Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ ν ≤ B * t ^ (-ν) := by
  have hw := shiftedLogWeight_pos ξ
  rw [neg_neg, one_mul, ← shiftedLogWeight_def] at h
  have hexp : -1 * shiftedLogWeight ξ ^ (-1 : ℝ) * t = -t / shiftedLogWeight ξ := by
    rw [Real.rpow_neg_one]; ring
  rw [hexp] at h
  have htν : 0 < t ^ ν := Real.rpow_pos_of_pos ht ν
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hw ν), Real.rpow_neg ht.le]
  have h1 : Real.exp (-t / shiftedLogWeight ξ) * t ^ ν ≤
      (B * (t ^ ν)⁻¹ * shiftedLogWeight ξ ^ ν) * t ^ ν := by
    rw [show B * (t ^ ν)⁻¹ * shiftedLogWeight ξ ^ ν * t ^ ν = B * shiftedLogWeight ξ ^ ν by
      field_simp [htν.ne'], mul_comm]
    exact h
  exact le_of_mul_le_mul_right h1 htν

/-- Decay inequality `\eqref{decay-nu}` (`main.tex:1254`) from `rpow_mul_exp_shiftedLog_le`:
for `ν > 0`, `t > 0`, and any `ξ`,
`exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ ν ≤ (ν / exp 1) ^ ν * t ^ (-ν)`. -/
theorem exp_neg_div_shiftedLogWeight_rpow_le {ν : ℝ} (hν : 0 < ν) {n : ℕ}
    (ξ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ ν ≤
      (ν / Real.exp 1) ^ ν * t ^ (-ν) :=
  exp_neg_div_rpow_of_mul_le ξ ht <| by
    simpa only [inv_one, one_mul] using rpow_mul_exp_shiftedLog_le zero_lt_one hν (-1) ξ ht.le

/-- Uniform-in-`ν` version of `exp_neg_div_shiftedLogWeight_rpow_le` on `ν ∈ Set.Icc ν₀ ν₁`
with `0 < ν₀`. -/
theorem exp_neg_div_shiftedLogWeight_rpow_le_of_mem_Icc {ν₀ ν₁ ν : ℝ} (hν₀ : 0 < ν₀)
    (hν : ν ∈ Set.Icc ν₀ ν₁) {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ ν ≤
      (max 1 (ν₁ / Real.exp 1)) ^ ν₁ * t ^ (-ν) :=
  exp_neg_div_rpow_of_mul_le ξ ht <| by
    simpa only [inv_one, one_mul] using
      rpow_mul_exp_shiftedLog_le_of_mem_Icc zero_lt_one hν₀ hν (-1) ξ ht.le

private lemma sin_sq_le_one (x : ℝ) : Real.sin x ^ 2 ≤ 1 := by
  nlinarith [Real.abs_sin_le_one x, sq_abs (Real.sin x), abs_nonneg (Real.sin x)]

private lemma cos_sq_le_one (x : ℝ) : Real.cos x ^ 2 ≤ 1 := by
  nlinarith [Real.abs_cos_le_one x, sq_abs (Real.cos x), abs_nonneg (Real.cos x)]

private lemma exp_neg_charA_sq {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Real.exp (-charA ξ * t) ^ 2 = Real.exp (-t / shiftedLogWeight ξ) := by
  rw [sq, ← Real.exp_add, charA]; congr 1; ring

private lemma exp_neg_charA_sub_exp_neg_div_sq_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp (-charA ξ * t) - Real.exp (-t / (2 * logWeight ξ))) ^ 2 ≤
      t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) /
        (4 * logWeight ξ ^ 2 * shiftedLogWeight ξ ^ 2)) := by
  have hw := logWeight_pos hξ
  have hs := shiftedLogWeight_pos ξ
  have hs_eq : shiftedLogWeight ξ = 1 + logWeight ξ := by rw [shiftedLogWeight_def, logWeight_def]
  set x : ℝ := t / (2 * logWeight ξ * shiftedLogWeight ξ)
  have hx : 0 ≤ x := by positivity
  have hexp_split : -t / (2 * logWeight ξ) = -charA ξ * t + (-x) := by
    dsimp only [x]; unfold charA; field_simp [hw.ne', hs.ne']; rw [hs_eq]; ring
  have hfactor : Real.exp (-charA ξ * t) - Real.exp (-t / (2 * logWeight ξ)) =
      Real.exp (-charA ξ * t) * (1 - Real.exp (-x)) := by
    rw [hexp_split, Real.exp_add]; ring
  have h1sub_nn : 0 ≤ 1 - Real.exp (-x) := by
    linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hx)]
  have hsq_le : (1 - Real.exp (-x)) ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀ h1sub_nn (by linarith [Real.add_one_le_exp (-x)]) 2
  rw [hfactor, mul_pow, exp_neg_charA_sq]
  calc
    Real.exp (-t / shiftedLogWeight ξ) * (1 - Real.exp (-x)) ^ 2
      ≤ Real.exp (-t / shiftedLogWeight ξ) * x ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le
    _ = t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) /
          (4 * logWeight ξ ^ 2 * shiftedLogWeight ξ ^ 2)) := by dsimp only [x]; ring

private lemma norm_sq_highFreqG1_le {n : ℕ}
    (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) :
    ‖highFreqG1 u₀ t ξ‖ ^ 2 ≤
      1 * t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 4) *
        ‖paperFourierLp n u₀ ξ‖ ^ 2 := by
  have hδ : freqDelta < ‖ξ‖ := lt_of_lt_of_le freqDelta_lt_sqrt_exp_sub_one hξ
  have hne : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at hδ; linarith [freqDelta_pos]
  have hw := logWeight_pos hne
  have hs := shiftedLogWeight_pos ξ
  have hs_le := shiftedLogWeight_le_two_mul_logWeight hξ
  unfold highFreqG1
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hden : shiftedLogWeight ξ ^ 4 ≤ 4 * logWeight ξ ^ 2 * shiftedLogWeight ξ ^ 2 := by
    have hsq : shiftedLogWeight ξ ^ 2 ≤ 4 * logWeight ξ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (shiftedLogWeight ξ)]
  calc
    (Real.exp (-charA ξ * t) - Real.exp (-t / (2 * logWeight ξ))) ^ 2 *
        Real.cos (Real.sqrt (logWeight ξ) * t) ^ 2
      ≤ (Real.exp (-charA ξ * t) - Real.exp (-t / (2 * logWeight ξ))) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (cos_sq_le_one _) (sq_nonneg _)
    _ = (Real.exp (-charA ξ * t) - Real.exp (-t / (2 * logWeight ξ))) ^ 2 := mul_one _
    _ ≤ t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) /
          (4 * logWeight ξ ^ 2 * shiftedLogWeight ξ ^ 2)) :=
          exp_neg_charA_sub_exp_neg_div_sq_le hne ht
    _ ≤ t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 4) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden) (sq_nonneg t)

private lemma norm_sq_highFreqG2_le {n : ℕ}
    (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) :
    ‖highFreqG2 u₀ t ξ‖ ^ 2 ≤
      (1 / 8) * t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 5) *
        ‖paperFourierLp n u₀ ξ‖ ^ 2 := by
  have hδ : freqDelta < ‖ξ‖ := lt_of_lt_of_le freqDelta_lt_sqrt_exp_sub_one hξ
  have hw := logWeight_pos_of_freqDelta_le hδ.le
  have hs := shiftedLogWeight_pos ξ
  have hs_le := shiftedLogWeight_le_two_mul_logWeight hξ
  unfold highFreqG2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, exp_neg_charA_sq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hcos_abs : |Real.cos (charB ξ * t) - Real.cos (Real.sqrt (logWeight ξ) * t)| ≤
      t * (1 / (4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ))) := by
    have hdiff_nn : 0 ≤ Real.sqrt (logWeight ξ) - charB ξ :=
      sub_nonneg.2 (charB_le_sqrt_logWeight hδ.le)
    calc
      |Real.cos (charB ξ * t) - Real.cos (Real.sqrt (logWeight ξ) * t)|
        ≤ |charB ξ * t - Real.sqrt (logWeight ξ) * t| := Real.abs_cos_sub_cos_le _ _
      _ = t * (Real.sqrt (logWeight ξ) - charB ξ) := by
          rw [show charB ξ * t - Real.sqrt (logWeight ξ) * t =
              -(t * (Real.sqrt (logWeight ξ) - charB ξ)) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg ht hdiff_nn)]
      _ ≤ t * (1 / (4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ))) :=
          mul_le_mul_of_nonneg_left (sqrt_logWeight_sub_charB_le hδ.le) ht
  have hcos_sq : (Real.cos (charB ξ * t) - Real.cos (Real.sqrt (logWeight ξ) * t)) ^ 2 ≤
      t ^ 2 * (1 / (16 * shiftedLogWeight ξ ^ 4 * logWeight ξ)) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcos_abs 2
    rw [sq_abs, mul_pow, div_pow, one_pow] at hsq
    have hden : (4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ)) ^ 2 =
        16 * shiftedLogWeight ξ ^ 4 * logWeight ξ := by
      have := Real.sq_sqrt hw.le
      calc
        (4 * shiftedLogWeight ξ ^ 2 * Real.sqrt (logWeight ξ)) ^ 2
          = 16 * shiftedLogWeight ξ ^ 4 * Real.sqrt (logWeight ξ) ^ 2 := by ring
        _ = 16 * shiftedLogWeight ξ ^ 4 * logWeight ξ := by rw [this]
    rwa [hden] at hsq
  have hden2 : 8 * shiftedLogWeight ξ ^ 5 ≤ 16 * shiftedLogWeight ξ ^ 4 * logWeight ξ := by
    nlinarith [show (0 : ℝ) ≤ 8 * shiftedLogWeight ξ ^ 4 by positivity]
  calc
    Real.exp (-t / shiftedLogWeight ξ) *
        (Real.cos (charB ξ * t) - Real.cos (Real.sqrt (logWeight ξ) * t)) ^ 2
      ≤ Real.exp (-t / shiftedLogWeight ξ) *
          (t ^ 2 * (1 / (16 * shiftedLogWeight ξ ^ 4 * logWeight ξ))) :=
            mul_le_mul_of_nonneg_left hcos_sq (Real.exp_pos _).le
    _ ≤ Real.exp (-t / shiftedLogWeight ξ) * (t ^ 2 * (1 / (8 * shiftedLogWeight ξ ^ 5))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden2)
              (sq_nonneg t)) (Real.exp_pos _).le
    _ = (1 / 8) * t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 5) := by ring

private lemma norm_sq_highFreqG3_le {n : ℕ}
    (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) :
    ‖highFreqG3 u₀ t ξ‖ ^ 2 ≤
      (8 / 15) * t ^ 0 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 3) *
        ‖paperFourierLp n u₀ ξ‖ ^ 2 := by
  have hδ : freqDelta < ‖ξ‖ := lt_of_lt_of_le freqDelta_lt_sqrt_exp_sub_one hξ
  have hw := logWeight_pos_of_freqDelta_le hδ.le
  have hs := shiftedLogWeight_pos ξ
  have hs_le := shiftedLogWeight_le_two_mul_logWeight hξ
  have hR_bd := highFreqR_sq_bounds hξ
  unfold highFreqG3
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
    exp_neg_charA_sq, pow_zero, mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hab_sq : (charA ξ / charB ξ) ^ 2 =
      (1 / highFreqR ξ ^ 2) * (1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2)) := by
    rw [charB_eq_sqrt_logWeight_mul_highFreqR hδ.le, charA, div_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hw.le]
    have hR2 : highFreqR ξ ^ 2 ≠ 0 := (by linarith [hR_bd.1] : 0 < highFreqR ξ ^ 2).ne'
    field_simp [hw.ne', hs.ne', hR2]; ring
  have hden : 2 * shiftedLogWeight ξ ^ 3 ≤ 4 * logWeight ξ * shiftedLogWeight ξ ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ 2 * shiftedLogWeight ξ ^ 2 by positivity]
  calc
    (charA ξ / charB ξ) ^ 2 * Real.exp (-t / shiftedLogWeight ξ) * Real.sin (charB ξ * t) ^ 2
      ≤ (charA ξ / charB ξ) ^ 2 * Real.exp (-t / shiftedLogWeight ξ) * 1 :=
          mul_le_mul_of_nonneg_left (sin_sq_le_one _) (by positivity)
    _ = (1 / highFreqR ξ ^ 2) * (1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2)) *
          Real.exp (-t / shiftedLogWeight ξ) := by rw [mul_one, hab_sq]
    _ ≤ (16 / 15) * (1 / (4 * logWeight ξ * shiftedLogWeight ξ ^ 2)) *
          Real.exp (-t / shiftedLogWeight ξ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hR_bd.2.2.2 (by positivity)) (Real.exp_pos _).le
    _ ≤ (16 / 15) * (1 / (2 * shiftedLogWeight ξ ^ 3)) * Real.exp (-t / shiftedLogWeight ξ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden)
              (by norm_num)) (Real.exp_pos _).le
    _ = (8 / 15) * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 3) := by ring

private lemma norm_sq_highFreqG4_le {n : ℕ}
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) :
    ‖highFreqG4 u₁ t ξ‖ ^ 2 ≤
      (8 / 15) * t ^ 0 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 7) *
        ‖paperFourierLp n u₁ ξ‖ ^ 2 := by
  have hδ : freqDelta < ‖ξ‖ := lt_of_lt_of_le freqDelta_lt_sqrt_exp_sub_one hξ
  have hw := logWeight_pos_of_freqDelta_le hδ.le
  have hs := shiftedLogWeight_pos ξ
  have hs_le := shiftedLogWeight_le_two_mul_logWeight hξ
  unfold highFreqG4
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
    exp_neg_charA_sq, pow_zero, mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hcube : shiftedLogWeight ξ ^ 3 ≤ 8 * logWeight ξ ^ 3 := by
    have := pow_le_pow_left₀ hs.le hs_le 3
    linarith [show (2 * logWeight ξ) ^ 3 = 8 * logWeight ξ ^ 3 by ring]
  have hinv : 1 / (15 * logWeight ξ ^ 3 * shiftedLogWeight ξ ^ 4) ≤
      8 / (15 * shiftedLogWeight ξ ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 0 ≤ shiftedLogWeight ξ ^ 4 := by positivity
    have h7 : shiftedLogWeight ξ ^ 7 = shiftedLogWeight ξ ^ 3 * shiftedLogWeight ξ ^ 4 := by ring
    nlinarith
  calc
    Real.exp (-t / shiftedLogWeight ξ) * (1 / charB ξ - 1 / Real.sqrt (logWeight ξ)) ^ 2 *
        Real.sin (Real.sqrt (logWeight ξ) * t) ^ 2
      ≤ Real.exp (-t / shiftedLogWeight ξ) * (1 / charB ξ - 1 / Real.sqrt (logWeight ξ)) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (sin_sq_le_one _) (by positivity)
    _ ≤ Real.exp (-t / shiftedLogWeight ξ) *
          (1 / (15 * logWeight ξ ^ 3 * shiftedLogWeight ξ ^ 4)) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (inv_charB_sub_inv_sqrt_logWeight_sq_le hξ)
            (Real.exp_pos _).le
    _ ≤ Real.exp (-t / shiftedLogWeight ξ) * (8 / (15 * shiftedLogWeight ξ ^ 7)) :=
          mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
    _ = (8 / 15) * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 7) := by ring

private lemma norm_sq_highFreqG5_le {n : ℕ}
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) :
    ‖highFreqG5 u₁ t ξ‖ ^ 2 ≤
      2 * t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 5) *
        ‖paperFourierLp n u₁ ξ‖ ^ 2 := by
  have hδ : freqDelta < ‖ξ‖ := lt_of_lt_of_le freqDelta_lt_sqrt_exp_sub_one hξ
  have hne : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at hδ; linarith [freqDelta_pos]
  have hw := logWeight_pos hne
  have hs := shiftedLogWeight_pos ξ
  have hs_le := shiftedLogWeight_le_two_mul_logWeight hξ
  unfold highFreqG5
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, div_pow,
    one_pow, Real.sq_sqrt hw.le]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hcube : shiftedLogWeight ξ ^ 3 ≤ 8 * logWeight ξ ^ 3 := by
    have := pow_le_pow_left₀ hs.le hs_le 3
    linarith [show (2 * logWeight ξ) ^ 3 = 8 * logWeight ξ ^ 3 by ring]
  have hinv : 1 / (4 * logWeight ξ ^ 3 * shiftedLogWeight ξ ^ 2) ≤ 2 / shiftedLogWeight ξ ^ 5 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 0 ≤ shiftedLogWeight ξ ^ 2 := by positivity
    have h5 : shiftedLogWeight ξ ^ 5 = shiftedLogWeight ξ ^ 3 * shiftedLogWeight ξ ^ 2 := by ring
    nlinarith
  calc
    (1 / logWeight ξ) * (Real.exp (-charA ξ * t) - Real.exp (-t / (2 * logWeight ξ))) ^ 2 *
        Real.sin (Real.sqrt (logWeight ξ) * t) ^ 2
      ≤ (1 / logWeight ξ) * (Real.exp (-charA ξ * t) - Real.exp (-t / (2 * logWeight ξ))) ^ 2 *
          1 := mul_le_mul_of_nonneg_left (sin_sq_le_one _) (by positivity)
    _ ≤ (1 / logWeight ξ) * (t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) /
          (4 * logWeight ξ ^ 2 * shiftedLogWeight ξ ^ 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (exp_neg_charA_sub_exp_neg_div_sq_le hne ht)
            (by positivity)
    _ = t ^ 2 * Real.exp (-t / shiftedLogWeight ξ) *
          (1 / (4 * logWeight ξ ^ 3 * shiftedLogWeight ξ ^ 2)) := by ring
    _ ≤ t ^ 2 * Real.exp (-t / shiftedLogWeight ξ) * (2 / shiftedLogWeight ξ ^ 5) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 5) := by ring

private lemma norm_sq_highFreqG6_le {n : ℕ}
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) :
    ‖highFreqG6 u₁ t ξ‖ ^ 2 ≤
      (4 / 15) * t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 6) *
        ‖paperFourierLp n u₁ ξ‖ ^ 2 := by
  have hδ : freqDelta < ‖ξ‖ := lt_of_lt_of_le freqDelta_lt_sqrt_exp_sub_one hξ
  have hw := logWeight_pos_of_freqDelta_le hδ.le
  have hs := shiftedLogWeight_pos ξ
  have hs_le := shiftedLogWeight_le_two_mul_logWeight hξ
  unfold highFreqG6
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
    exp_neg_charA_sq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsin_sq : (Real.sin (charB ξ * t) - Real.sin (Real.sqrt (logWeight ξ) * t)) ^ 2 ≤
      t ^ 2 * (charB ξ - Real.sqrt (logWeight ξ)) ^ 2 := by
    have h1 : |Real.sin (charB ξ * t) - Real.sin (Real.sqrt (logWeight ξ) * t)| ≤
        t * |charB ξ - Real.sqrt (logWeight ξ)| := by
      calc
        |Real.sin (charB ξ * t) - Real.sin (Real.sqrt (logWeight ξ) * t)|
          ≤ |charB ξ * t - Real.sqrt (logWeight ξ) * t| := Real.abs_sin_sub_sin_le _ _
        _ = t * |charB ξ - Real.sqrt (logWeight ξ)| := by
            rw [← sub_mul, abs_mul, abs_of_nonneg ht, mul_comm]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, mul_pow, sq_abs] at hsq
  have hinv : 1 / (15 * logWeight ξ ^ 2 * shiftedLogWeight ξ ^ 4) ≤
      4 / (15 * shiftedLogWeight ξ ^ 6) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq_le : shiftedLogWeight ξ ^ 2 ≤ 4 * logWeight ξ ^ 2 := by nlinarith
    have h4 : 0 ≤ shiftedLogWeight ξ ^ 4 := by positivity
    have h6 : shiftedLogWeight ξ ^ 6 = shiftedLogWeight ξ ^ 2 * shiftedLogWeight ξ ^ 4 := by ring
    nlinarith
  calc
    (1 / charB ξ) ^ 2 * Real.exp (-t / shiftedLogWeight ξ) *
        (Real.sin (charB ξ * t) - Real.sin (Real.sqrt (logWeight ξ) * t)) ^ 2
      ≤ (1 / charB ξ) ^ 2 * Real.exp (-t / shiftedLogWeight ξ) *
          (t ^ 2 * (charB ξ - Real.sqrt (logWeight ξ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsin_sq (by positivity)
    _ = t ^ 2 * Real.exp (-t / shiftedLogWeight ξ) *
          ((charB ξ - Real.sqrt (logWeight ξ)) / charB ξ) ^ 2 := by rw [div_pow]; ring
    _ ≤ t ^ 2 * Real.exp (-t / shiftedLogWeight ξ) *
          (1 / (15 * logWeight ξ ^ 2 * shiftedLogWeight ξ ^ 4)) :=
            mul_le_mul_of_nonneg_left (charB_sub_sqrt_logWeight_div_charB_sq_le hξ) (by positivity)
    _ ≤ t ^ 2 * Real.exp (-t / shiftedLogWeight ξ) * (4 / (15 * shiftedLogWeight ξ ^ 6)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (4 / 15) * t ^ 2 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ 6) := by ring

private lemma pow_mul_exp_div_shiftedLogWeight_le {n : ℕ} {B δ ν t : ℝ} {k m : ℕ}
    (ht : 0 < t) (hν_le : ν ≤ (m : ℝ) + δ) (ξ : EuclideanSpace ℝ (Fin n))
    (hdecay : Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ ν ≤ B * t ^ (-ν)) :
    t ^ k * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ m) ≤
      B * t ^ ((k : ℝ) - ν) * shiftedLogWeight ξ ^ δ := by
  have hw1 := one_le_shiftedLogWeight ξ
  have hw_pos := shiftedLogWeight_pos ξ
  have hpow_le : shiftedLogWeight ξ ^ ν ≤ shiftedLogWeight ξ ^ δ * shiftedLogWeight ξ ^ m := by
    rw [mul_comm, ← Real.rpow_natCast (shiftedLogWeight ξ) m, ← Real.rpow_add hw_pos]
    exact Real.rpow_le_rpow_of_exponent_le hw1 hν_le
  have hinv_le : 1 / shiftedLogWeight ξ ^ m ≤
      shiftedLogWeight ξ ^ δ / shiftedLogWeight ξ ^ ν := by
    rw [div_le_div_iff₀ (pow_pos hw_pos m) (Real.rpow_pos_of_pos hw_pos ν), one_mul]
    exact hpow_le
  have ht_eq : t ^ k * t ^ (-ν) = t ^ ((k : ℝ) - ν) := by
    rw [← Real.rpow_natCast t k, ← Real.rpow_add ht, sub_eq_add_neg]
  calc
    t ^ k * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ m)
      = t ^ k * (Real.exp (-t / shiftedLogWeight ξ) * (1 / shiftedLogWeight ξ ^ m)) := by ring
    _ ≤ t ^ k * (Real.exp (-t / shiftedLogWeight ξ) *
          (shiftedLogWeight ξ ^ δ / shiftedLogWeight ξ ^ ν)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le) (by positivity)
    _ = t ^ k * ((Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ ν) *
          shiftedLogWeight ξ ^ δ) := by ring
    _ ≤ t ^ k * ((B * t ^ (-ν)) * shiftedLogWeight ξ ^ δ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdecay (Real.rpow_nonneg hw_pos.le δ)) (by positivity)
    _ = B * (t ^ k * t ^ (-ν)) * shiftedLogWeight ξ ^ δ := by ring
    _ = B * t ^ ((k : ℝ) - ν) * shiftedLogWeight ξ ^ δ := by rw [ht_eq]

private lemma setIntegral_highFreq_le_of_pointwise {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ}
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {C₀ B δ ν t : ℝ} {k m : ℕ}
    (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (ht : 0 < t) (hν_le : ν ≤ (m : ℝ) + δ)
    (hu : MemY δ u) (hmeas : AEStronglyMeasurable g volume)
    (hdecay : ∀ ξ : EuclideanSpace ℝ (Fin n),
      Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ ν ≤ B * t ^ (-ν))
    (hpw : ∀ ξ : EuclideanSpace ℝ (Fin n), Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖ →
      ‖g ξ‖ ^ 2 ≤ C₀ * t ^ k * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ m) *
        ‖paperFourierLp n u ξ‖ ^ 2) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖}, ‖g ξ‖ ^ 2 ≤
      C₀ * B * t ^ ((k : ℝ) - ν) * yNormSq δ u := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable
  have hpw_dom : ∀ ξ ∈ S, ‖g ξ‖ ^ 2 ≤ (C₀ * B * t ^ ((k : ℝ) - ν)) *
      (shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u ξ‖ ^ 2) := fun ξ hξ ↦ by
    have hpt := pow_mul_exp_div_shiftedLogWeight_le (k := k) (m := m) ht hν_le ξ (hdecay ξ)
    calc
      ‖g ξ‖ ^ 2 ≤ C₀ * (t ^ k * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ m)) *
          ‖paperFourierLp n u ξ‖ ^ 2 := by simpa only [mul_assoc] using hpw ξ hξ
      _ ≤ C₀ * (B * t ^ ((k : ℝ) - ν) * shiftedLogWeight ξ ^ δ) * ‖paperFourierLp n u ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpt hC₀) (sq_nonneg _)
      _ = (C₀ * B * t ^ ((k : ℝ) - ν)) *
            (shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u ξ‖ ^ 2) := by ring
  have hint_dom : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (C₀ * B * t ^ ((k : ℝ) - ν)) *
        (shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u ξ‖ ^ 2)) S := (hu.const_mul _).integrableOn
  have hint_g : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖g ξ‖ ^ 2) S :=
    hint_dom.mono' (hmeas.restrict.norm.pow 2) <| by
      filter_upwards [ae_restrict_mem hS] with ξ hξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw_dom ξ hξ
  calc
    (∫ ξ in S, ‖g ξ‖ ^ 2)
      ≤ ∫ ξ in S, (C₀ * B * t ^ ((k : ℝ) - ν)) *
          (shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u ξ‖ ^ 2) :=
            setIntegral_mono_on hint_g hint_dom hS hpw_dom
    _ = (C₀ * B * t ^ ((k : ℝ) - ν)) *
          ∫ ξ in S, shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u ξ‖ ^ 2 := integral_const_mul _ _
    _ ≤ (C₀ * B * t ^ ((k : ℝ) - ν)) * yNormSq δ u := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral hu <| Eventually.of_forall fun ξ ↦
            mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le δ) (sq_nonneg _)

/-- Individual `L²` decay estimate for $G_1$ (`main.tex:1270`):
$\int_{|\xi| \ge \sqrt{e-1}} |G_1(t,\xi)|^2\,d\xi \le C t^{-(l+3)} \|u_0\|_{Y^{l+1}}^2$. -/
theorem integral_norm_sq_highFreqG1_le (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemY (l + 1) u₀ → ∀ t > 0,
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
          ‖highFreqG1 u₀ t ξ‖ ^ 2 ≤ C * yNormSq (l + 1) u₀ * t ^ (-(l + 3)) := by
  have hν : 0 < l + 5 := by linarith
  refine ⟨((l + 5) / Real.exp 1) ^ (l + 5), by positivity, fun u₀ hu₀ t ht ↦ ?_⟩
  have ha := (continuous_charA n).measurable
  have hw := (continuous_logWeight n).measurable
  have hm : AEStronglyMeasurable (highFreqG1 u₀ t) volume :=
    (Complex.continuous_ofReal.measurable.comp
      ((((ha.neg.mul_const t).exp).sub ((measurable_const.div (measurable_const.mul hw)).exp)).mul
        ((hw.sqrt.mul_const t).cos))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (paperFourierLp n u₀))
  have hres := setIntegral_highFreq_le_of_pointwise (k := 2) (m := 4) (ν := l + 5) (δ := l + 1)
    zero_le_one (by positivity) ht (by push_cast; linarith) hu₀ hm
    (fun ξ ↦ exp_neg_div_shiftedLogWeight_rpow_le hν ξ ht)
    (fun ξ hξ ↦ norm_sq_highFreqG1_le u₀ ht.le hξ)
  rw [one_mul, show ((2 : ℕ) : ℝ) - (l + 5) = -(l + 3) by push_cast; ring] at hres
  linarith

/-- Individual `L²` decay estimate for $G_2$ (`main.tex:1293`):
$\int_{|\xi| \ge \sqrt{e-1}} |G_2(t,\xi)|^2\,d\xi \le C t^{-(l+4)} \|u_0\|_{Y^{l+1}}^2$. -/
theorem integral_norm_sq_highFreqG2_le (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemY (l + 1) u₀ → ∀ t > 0,
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
          ‖highFreqG2 u₀ t ξ‖ ^ 2 ≤ C * yNormSq (l + 1) u₀ * t ^ (-(l + 4)) := by
  have hν : 0 < l + 6 := by linarith
  refine ⟨(1 / 8) * ((l + 6) / Real.exp 1) ^ (l + 6), by positivity, fun u₀ hu₀ t ht ↦ ?_⟩
  have ha := (continuous_charA n).measurable
  have hb := (continuous_charB n).measurable
  have hw := (continuous_logWeight n).measurable
  have hm : AEStronglyMeasurable (highFreqG2 u₀ t) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (((ha.neg.mul_const t).exp).mul
        (((hb.mul_const t).cos).sub ((hw.sqrt.mul_const t).cos)))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (paperFourierLp n u₀))
  have hres := setIntegral_highFreq_le_of_pointwise (k := 2) (m := 5) (ν := l + 6) (δ := l + 1)
    (by norm_num) (by positivity) ht (by push_cast; linarith) hu₀ hm
    (fun ξ ↦ exp_neg_div_shiftedLogWeight_rpow_le hν ξ ht)
    (fun ξ hξ ↦ norm_sq_highFreqG2_le u₀ ht.le hξ)
  rw [show ((2 : ℕ) : ℝ) - (l + 6) = -(l + 4) by push_cast; ring] at hres
  linarith

/-- Individual `L²` decay estimate for $G_3$ (`main.tex:1311`):
$\int_{|\xi| \ge \sqrt{e-1}} |G_3(t,\xi)|^2\,d\xi \le C t^{-(l+4)} \|u_0\|_{Y^{l+1}}^2$. -/
theorem integral_norm_sq_highFreqG3_le (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemY (l + 1) u₀ → ∀ t > 0,
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
          ‖highFreqG3 u₀ t ξ‖ ^ 2 ≤ C * yNormSq (l + 1) u₀ * t ^ (-(l + 4)) := by
  have hν : 0 < l + 4 := by linarith
  refine ⟨(8 / 15) * ((l + 4) / Real.exp 1) ^ (l + 4), by positivity, fun u₀ hu₀ t ht ↦ ?_⟩
  have ha := (continuous_charA n).measurable
  have hb := (continuous_charB n).measurable
  have hm : AEStronglyMeasurable (highFreqG3 u₀ t) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (((ha.div hb).mul ((ha.neg.mul_const t).exp)).mul
        ((hb.mul_const t).sin))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (paperFourierLp n u₀))
  have hres := setIntegral_highFreq_le_of_pointwise (k := 0) (m := 3) (ν := l + 4) (δ := l + 1)
    (by norm_num) (by positivity) ht (by push_cast; linarith) hu₀ hm
    (fun ξ ↦ exp_neg_div_shiftedLogWeight_rpow_le hν ξ ht)
    (fun ξ hξ ↦ norm_sq_highFreqG3_le u₀ t hξ)
  rw [show ((0 : ℕ) : ℝ) - (l + 4) = -(l + 4) by push_cast; ring] at hres
  linarith

/-- Individual `L²` decay estimate for $G_4$ (`main.tex:1344`):
$\int_{|\xi| \ge \sqrt{e-1}} |G_4(t,\xi)|^2\,d\xi \le C t^{-(l+7)} \|u_1\|_{Y^l}^2$. -/
theorem integral_norm_sq_highFreqG4_le (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemY l u₁ → ∀ t > 0,
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
          ‖highFreqG4 u₁ t ξ‖ ^ 2 ≤ C * yNormSq l u₁ * t ^ (-(l + 7)) := by
  have hν : 0 < l + 7 := by linarith
  refine ⟨(8 / 15) * ((l + 7) / Real.exp 1) ^ (l + 7), by positivity, fun u₁ hu₁ t ht ↦ ?_⟩
  have ha := (continuous_charA n).measurable
  have hb := (continuous_charB n).measurable
  have hw := (continuous_logWeight n).measurable
  have hm : AEStronglyMeasurable (highFreqG4 u₁ t) volume :=
    (Complex.continuous_ofReal.measurable.comp
      ((((ha.neg.mul_const t).exp).mul
        ((measurable_const.div hb).sub (measurable_const.div hw.sqrt))).mul
        ((hw.sqrt.mul_const t).sin))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (paperFourierLp n u₁))
  have hres := setIntegral_highFreq_le_of_pointwise (k := 0) (m := 7) (ν := l + 7) (δ := l)
    (by norm_num) (by positivity) ht (by push_cast; linarith) hu₁ hm
    (fun ξ ↦ exp_neg_div_shiftedLogWeight_rpow_le hν ξ ht)
    (fun ξ hξ ↦ norm_sq_highFreqG4_le u₁ t hξ)
  rw [show ((0 : ℕ) : ℝ) - (l + 7) = -(l + 7) by push_cast; ring] at hres
  linarith

/-- Individual `L²` decay estimate for $G_5$ (`main.tex:1352`):
$\int_{|\xi| \ge \sqrt{e-1}} |G_5(t,\xi)|^2\,d\xi \le C t^{-(l+3)} \|u_1\|_{Y^l}^2$. -/
theorem integral_norm_sq_highFreqG5_le (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemY l u₁ → ∀ t > 0,
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
          ‖highFreqG5 u₁ t ξ‖ ^ 2 ≤ C * yNormSq l u₁ * t ^ (-(l + 3)) := by
  have hν : 0 < l + 5 := by linarith
  refine ⟨2 * ((l + 5) / Real.exp 1) ^ (l + 5), by positivity, fun u₁ hu₁ t ht ↦ ?_⟩
  have ha := (continuous_charA n).measurable
  have hw := (continuous_logWeight n).measurable
  have hm : AEStronglyMeasurable (highFreqG5 u₁ t) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (((measurable_const.div hw.sqrt).mul
        (((ha.neg.mul_const t).exp).sub
          ((measurable_const.div (measurable_const.mul hw)).exp))).mul
        ((hw.sqrt.mul_const t).sin))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (paperFourierLp n u₁))
  have hres := setIntegral_highFreq_le_of_pointwise (k := 2) (m := 5) (ν := l + 5) (δ := l)
    zero_le_two (by positivity) ht (by push_cast; linarith) hu₁ hm
    (fun ξ ↦ exp_neg_div_shiftedLogWeight_rpow_le hν ξ ht)
    (fun ξ hξ ↦ norm_sq_highFreqG5_le u₁ ht.le hξ)
  rw [show ((2 : ℕ) : ℝ) - (l + 5) = -(l + 3) by push_cast; ring] at hres
  linarith

/-- Individual `L²` decay estimate for $G_6$ (`main.tex:1365`):
$\int_{|\xi| \ge \sqrt{e-1}} |G_6(t,\xi)|^2\,d\xi \le C t^{-(l+4)} \|u_1\|_{Y^l}^2$. -/
theorem integral_norm_sq_highFreqG6_le (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemY l u₁ → ∀ t > 0,
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
          ‖highFreqG6 u₁ t ξ‖ ^ 2 ≤ C * yNormSq l u₁ * t ^ (-(l + 4)) := by
  have hν : 0 < l + 6 := by linarith
  refine ⟨(4 / 15) * ((l + 6) / Real.exp 1) ^ (l + 6), by positivity, fun u₁ hu₁ t ht ↦ ?_⟩
  have ha := (continuous_charA n).measurable
  have hb := (continuous_charB n).measurable
  have hw := (continuous_logWeight n).measurable
  have hm : AEStronglyMeasurable (highFreqG6 u₁ t) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (((measurable_const.div hb).mul ((ha.neg.mul_const t).exp)).mul
        (((hb.mul_const t).sin).sub ((hw.sqrt.mul_const t).sin)))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (paperFourierLp n u₁))
  have hres := setIntegral_highFreq_le_of_pointwise (k := 2) (m := 6) (ν := l + 6) (δ := l)
    (by norm_num) (by positivity) ht (by push_cast; linarith) hu₁ hm
    (fun ξ ↦ exp_neg_div_shiftedLogWeight_rpow_le hν ξ ht)
    (fun ξ hξ ↦ norm_sq_highFreqG6_le u₁ ht.le hξ)
  rw [show ((2 : ℕ) : ℝ) - (l + 6) = -(l + 4) by push_cast; ring] at hres
  linarith

private lemma norm_sum6_sq_le (z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆‖ ^ 2 ≤
      6 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2 + ‖z₅‖ ^ 2 + ‖z₆‖ ^ 2) := by
  have htri : ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆‖ ≤
      ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ := by
    have h1 := norm_add_le (z₁ + z₂ + z₃ + z₄ + z₅) z₆
    have h2 := norm_add_le (z₁ + z₂ + z₃ + z₄) z₅
    have h3 := norm_add_le (z₁ + z₂ + z₃) z₄
    have h4 := norm_add_le (z₁ + z₂) z₃
    have h5 := norm_add_le z₁ z₂
    linarith
  have hcs : (‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖) ^ 2 ≤
      6 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2 + ‖z₅‖ ^ 2 + ‖z₆‖ ^ 2) := by
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₄‖),
      sq_nonneg (‖z₁‖ - ‖z₅‖), sq_nonneg (‖z₁‖ - ‖z₆‖), sq_nonneg (‖z₂‖ - ‖z₃‖),
      sq_nonneg (‖z₂‖ - ‖z₄‖), sq_nonneg (‖z₂‖ - ‖z₅‖), sq_nonneg (‖z₂‖ - ‖z₆‖),
      sq_nonneg (‖z₃‖ - ‖z₄‖), sq_nonneg (‖z₃‖ - ‖z₅‖), sq_nonneg (‖z₃‖ - ‖z₆‖),
      sq_nonneg (‖z₄‖ - ‖z₅‖), sq_nonneg (‖z₄‖ - ‖z₆‖), sq_nonneg (‖z₅‖ - ‖z₆‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

/-- **Uniform-in-`l` Proposition 4.2** (``, `main.tex:1369–1374`):
for any `L ≥ 0`, there exists a constant `C > 0` depending only on `L` such that for all
`l ∈ Set.Icc 0 L`, `(u₀, u₁) ∈ Y^{l+1} × Y^l`, and `t > 0`,
$\int_{|\xi| \ge \sqrt{e-1}} |\hat{u}(t,\xi) - \varphi_2(t,\xi)|^2\,d\xi
  \le C (\|u_0\|_{Y^{l+1}}^2 + \|u_1\|_{Y^l}^2) t^{-(l+3)}$. -/
theorem proposition_highFrequency_uniform (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C > 0, ∀ l ∈ Set.Icc (0 : ℝ) L,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemY (l + 1) u₀ → MemY l u₁ → ∀ t > 0,
          ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
            ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi2 u₀ u₁ t ξ‖ ^ 2 ≤
            C * (yNormSq (l + 1) u₀ + yNormSq l u₁) * t ^ (-(l + 3)) := by
  set B : ℝ := (max 1 ((L + 5) / Real.exp 1)) ^ (L + 5)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos
    (lt_of_lt_of_le (div_pos (by linarith : 0 < L + 5) (Real.exp_pos 1)) (le_max_right _ _)) _
  refine ⟨18 * B, by positivity, fun l hl u₀ u₁ hu₀ hu₁ t ht ↦ ?_⟩
  set S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable
  have hint_lhs : IntegrableOn
      (fun ξ ↦ ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi2 u₀ u₁ t ξ‖ ^ 2) S :=
    ((Lp.memLp (paperFourierLp n (plateSolution u₀ u₁ t))).sub
      (memLp_profilePhi2 u₀ u₁ ht.le)).norm.integrable_sq.integrableOn
  have hdec5 : ∀ ξ : EuclideanSpace ℝ (Fin n),
      Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ (l + 5) ≤ B * t ^ (-(l + 5)) :=
    fun ξ ↦ exp_neg_div_shiftedLogWeight_rpow_le_of_mem_Icc (ν₀ := 3) (ν₁ := L + 5) (by norm_num)
      ⟨by linarith [hl.1], by linarith [hl.2]⟩ ξ ht
  have hdec3 : ∀ ξ : EuclideanSpace ℝ (Fin n),
      Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ (l + 3) ≤ B * t ^ (-(l + 3)) :=
    fun ξ ↦ exp_neg_div_shiftedLogWeight_rpow_le_of_mem_Icc (ν₀ := 3) (ν₁ := L + 5) (by norm_num)
      ⟨by linarith [hl.1], by linarith [hl.2]⟩ ξ ht
  have hae_le : ∀ᵐ ξ ∂(volume.restrict S),
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi2 u₀ u₁ t ξ‖ ^ 2 ≤
        (18 * B * t ^ (-(l + 3))) *
          (shiftedLogWeight ξ ^ (l + 1) * ‖paperFourierLp n u₀ ξ‖ ^ 2 +
            shiftedLogWeight ξ ^ l * ‖paperFourierLp n u₁ ξ‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae (coeFn_paperFourierLp_plateSolution u₀ u₁ t),
      ae_restrict_mem hS] with ξ hsol hξ
    have hδ : freqDelta < ‖ξ‖ := lt_of_lt_of_le freqDelta_lt_sqrt_exp_sub_one hξ
    rw [hsol, fourierSol_sub_profilePhi2_eq_sum_G u₀ u₁ hδ]
    have hsum6 := norm_sum6_sq_le (highFreqG1 u₀ t ξ) (highFreqG2 u₀ t ξ) (highFreqG3 u₀ t ξ)
      (highFreqG4 u₁ t ξ) (highFreqG5 u₁ t ξ) (highFreqG6 u₁ t ξ)
    have hmk : ∀ (c : ℝ) (k m : ℕ) (δ ν : ℝ) (z : ℂ) (u : Lp ℂ 2 volume),
        0 ≤ c → ν ≤ (m : ℝ) + δ → (k : ℝ) - ν = -(l + 3) →
        Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ ν ≤ B * t ^ (-ν) →
        ‖z‖ ^ 2 ≤ c * t ^ k * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ m) *
          ‖paperFourierLp n u ξ‖ ^ 2 →
        ‖z‖ ^ 2 ≤ c * (B * t ^ (-(l + 3)) * shiftedLogWeight ξ ^ δ *
          ‖paperFourierLp n u ξ‖ ^ 2) := by
      intro c k m δ ν z u hc hle heq hdec hbd
      have hpt := pow_mul_exp_div_shiftedLogWeight_le (k := k) (m := m) ht hle ξ hdec
      rw [heq] at hpt
      calc
        ‖z‖ ^ 2 ≤ c * (t ^ k * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ m)) *
            ‖paperFourierLp n u ξ‖ ^ 2 := by simpa only [mul_assoc] using hbd
        _ ≤ c * (B * t ^ (-(l + 3)) * shiftedLogWeight ξ ^ δ) * ‖paperFourierLp n u ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpt hc) (sq_nonneg _)
        _ = c * (B * t ^ (-(l + 3)) * shiftedLogWeight ξ ^ δ * ‖paperFourierLp n u ξ‖ ^ 2) := by
              ring
    have hg1 := hmk 1 2 4 (l + 1) (l + 5) _ u₀ zero_le_one (by push_cast; linarith)
      (by push_cast; ring) (hdec5 ξ) (norm_sq_highFreqG1_le u₀ ht.le hξ)
    have hg2 := hmk (1 / 8) 2 5 (l + 1) (l + 5) _ u₀ (by norm_num) (by push_cast; linarith)
      (by push_cast; ring) (hdec5 ξ) (norm_sq_highFreqG2_le u₀ ht.le hξ)
    have hg3 := hmk (8 / 15) 0 3 (l + 1) (l + 3) _ u₀ (by norm_num) (by push_cast; linarith)
      (by push_cast; ring) (hdec3 ξ) (norm_sq_highFreqG3_le u₀ t hξ)
    have hg4 := hmk (8 / 15) 0 7 l (l + 3) _ u₁ (by norm_num) (by push_cast; linarith)
      (by push_cast; ring) (hdec3 ξ) (norm_sq_highFreqG4_le u₁ t hξ)
    have hg5 := hmk 2 2 5 l (l + 5) _ u₁ zero_le_two (by push_cast; linarith)
      (by push_cast; ring) (hdec5 ξ) (norm_sq_highFreqG5_le u₁ ht.le hξ)
    have hg6 := hmk (4 / 15) 2 6 l (l + 5) _ u₁ (by norm_num) (by push_cast; linarith)
      (by push_cast; ring) (hdec5 ξ) (norm_sq_highFreqG6_le u₁ ht.le hξ)
    have hA0 : 0 ≤ B * t ^ (-(l + 3)) * shiftedLogWeight ξ ^ (l + 1) *
        ‖paperFourierLp n u₀ ξ‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hB_pos.le (Real.rpow_nonneg ht.le _))
        (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _)) (sq_nonneg _)
    have hA1 : 0 ≤ B * t ^ (-(l + 3)) * shiftedLogWeight ξ ^ l *
        ‖paperFourierLp n u₁ ξ‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hB_pos.le (Real.rpow_nonneg ht.le _))
        (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _)) (sq_nonneg _)
    linarith
  have hint_rhs : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (18 * B * t ^ (-(l + 3))) *
        (shiftedLogWeight ξ ^ (l + 1) * ‖paperFourierLp n u₀ ξ‖ ^ 2 +
          shiftedLogWeight ξ ^ l * ‖paperFourierLp n u₁ ξ‖ ^ 2)) S :=
    ((hu₀.add hu₁).const_mul _).integrableOn
  calc
    (∫ ξ in S, ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi2 u₀ u₁ t ξ‖ ^ 2)
      ≤ ∫ ξ in S, (18 * B * t ^ (-(l + 3))) *
          (shiftedLogWeight ξ ^ (l + 1) * ‖paperFourierLp n u₀ ξ‖ ^ 2 +
            shiftedLogWeight ξ ^ l * ‖paperFourierLp n u₁ ξ‖ ^ 2) :=
              integral_mono_ae hint_lhs hint_rhs hae_le
    _ = (18 * B * t ^ (-(l + 3))) *
          ∫ ξ in S, (shiftedLogWeight ξ ^ (l + 1) * ‖paperFourierLp n u₀ ξ‖ ^ 2 +
            shiftedLogWeight ξ ^ l * ‖paperFourierLp n u₁ ξ‖ ^ 2) := integral_const_mul _ _
    _ ≤ (18 * B * t ^ (-(l + 3))) *
          ∫ ξ : EuclideanSpace ℝ (Fin n),
            (shiftedLogWeight ξ ^ (l + 1) * ‖paperFourierLp n u₀ ξ‖ ^ 2 +
              shiftedLogWeight ξ ^ l * ‖paperFourierLp n u₁ ξ‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral (hu₀.add hu₁) <| Eventually.of_forall fun ξ ↦
            add_nonneg
              (mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _) (sq_nonneg _))
              (mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _) (sq_nonneg _))
    _ = (18 * B * t ^ (-(l + 3))) * (yNormSq (l + 1) u₀ + yNormSq l u₁) := by
          rw [integral_add hu₀ hu₁]; rfl
    _ = 18 * B * (yNormSq (l + 1) u₀ + yNormSq l u₁) * t ^ (-(l + 3)) := by ring

/-- **Proposition 4.2** (``, `main.tex:1369–1374`):
for any `l ≥ 0`, there exists `C > 0` independent of `t, u₀, u₁` such that for all
`(u₀, u₁) ∈ Y^{l+1} × Y^l` and `t > 0`,
$\int_{|\xi| \ge \sqrt{e-1}} |\hat{u}(t,\xi) - \varphi_2(t,\xi)|^2\,d\xi
  \le C (\|u_0\|_{Y^{l+1}}^2 + \|u_1\|_{Y^l}^2) t^{-(l+3)}$. -/
theorem proposition_highFrequency (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemY (l + 1) u₀ → MemY l u₁ → ∀ t > 0,
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
          ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi2 u₀ u₁ t ξ‖ ^ 2 ≤
          C * (yNormSq (l + 1) u₀ + yNormSq l u₁) * t ^ (-(l + 3)) := by
  obtain ⟨C, hC, h⟩ := proposition_highFrequency_uniform n hl
  exact ⟨C, hC, h l ⟨hl, le_rfl⟩⟩

/-! ### Low-frequency exponential decay of `φ₂` (`\eqref{varphi_2baixafrequencia}`) -/

private lemma logWeight_le_one_of_le_sqrt_exp_sub_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)) : logWeight ξ ≤ 1 := by
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsq : ‖ξ‖ ^ 2 ≤ Real.exp 1 - 1 := by nlinarith [Real.sq_sqrt he, norm_nonneg ξ]
  calc
    logWeight ξ = Real.log (1 + ‖ξ‖ ^ 2) := logWeight_def ξ
    _ ≤ Real.log (Real.exp 1) := Real.log_le_log (by positivity) (by linarith)
    _ = 1 := Real.log_exp 1

/-- Low-frequency exponential decay of $\varphi_2$ in Fourier-norm form
(`\eqref{varphi_2baixafrequencia}`, `main.tex:1409–1413`): for all `t ≥ 0` and `u₀, u₁ ∈ L²(ℝⁿ)`,
$\int_{|\xi| \le \sqrt{e-1}} |\varphi_2(t,\xi)|^2\,d\xi
  \le 2 t^2 e^{-t} \|\hat{u}_1\|_{L^2}^2 + 2 e^{-t} \|\hat{u}_0\|_{L^2}^2$. -/
theorem profilePhi2_lowFreq_decay_fourier {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
      ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2 ≤
      2 * t ^ 2 * Real.exp (-t) * ‖paperFourierLp n u₁‖ ^ 2 +
        2 * Real.exp (-t) * ‖paperFourierLp n u₀‖ ^ 2 := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)}
  have hS : MeasurableSet S :=
    measurableSet_le (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable measurable_const
  have hint_lhs : IntegrableOn (fun ξ ↦ ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) S :=
    (memLp_profilePhi2 u₀ u₁ ht).norm.integrable_sq.integrableOn
  have hint_rhs : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      2 * t ^ 2 * Real.exp (-t) * ‖paperFourierLp n u₁ ξ‖ ^ 2 +
        2 * Real.exp (-t) * ‖paperFourierLp n u₀ ξ‖ ^ 2) :=
    ((integrable_norm_sq_lp (paperFourierLp n u₁)).const_mul _).add
      ((integrable_norm_sq_lp (paperFourierLp n u₀)).const_mul _)
  have hpw : ∀ ξ ∈ S, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2 ≤
      2 * t ^ 2 * Real.exp (-t) * ‖paperFourierLp n u₁ ξ‖ ^ 2 +
        2 * Real.exp (-t) * ‖paperFourierLp n u₀ ξ‖ ^ 2 := fun ξ hξ ↦ by
    by_cases h0 : ξ = 0
    · rw [h0, profilePhi2_zero, norm_zero, zero_pow two_ne_zero]; positivity
    · rw [profilePhi2_of_ne_zero u₀ u₁ h0]
      have hw_pos : 0 < logWeight ξ := logWeight_pos h0
      have hw_le : logWeight ξ ≤ 1 := logWeight_le_one_of_le_sqrt_exp_sub_one hξ
      have hexp_sq : Real.exp (-t / (2 * logWeight ξ)) ^ 2 ≤ Real.exp (-t) := by
        rw [sq, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [show -t / (2 * logWeight ξ) + -t / (2 * logWeight ξ) = -t / logWeight ξ by ring,
          div_le_iff₀ hw_pos]
        nlinarith
      have hsin_sq : (Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)) ^ 2 ≤
          t ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (abs_sin_sqrt_div_sqrt_le hw_pos ht) 2
      set a : ℂ := ((Real.exp (-t / (2 * logWeight ξ)) *
        (Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)) : ℝ) : ℂ) *
        paperFourierLp n u₁ ξ
      set b : ℂ := ((Real.exp (-t / (2 * logWeight ξ)) *
        Real.cos (Real.sqrt (logWeight ξ) * t) : ℝ) : ℂ) * paperFourierLp n u₀ ξ
      have htri : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
          (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)])
      have ha_sq : ‖a‖ ^ 2 ≤ t ^ 2 * Real.exp (-t) * ‖paperFourierLp n u₁ ξ‖ ^ 2 := by
        dsimp only [a]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (mul_le_mul hexp_sq hsin_sq (sq_nonneg _) (Real.exp_pos _).le).trans_eq
          (mul_comm _ _)
      have hb_sq : ‖b‖ ^ 2 ≤ Real.exp (-t) * ‖paperFourierLp n u₀ ξ‖ ^ 2 := by
        dsimp only [b]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (mul_le_mul hexp_sq (cos_sq_le_one _) (sq_nonneg _) (Real.exp_pos _).le).trans_eq
          (mul_one _)
      linarith
  calc
    (∫ ξ in S, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2)
      ≤ ∫ ξ in S, (2 * t ^ 2 * Real.exp (-t) * ‖paperFourierLp n u₁ ξ‖ ^ 2 +
          2 * Real.exp (-t) * ‖paperFourierLp n u₀ ξ‖ ^ 2) :=
            setIntegral_mono_on hint_lhs hint_rhs.integrableOn hS hpw
    _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin n),
          (2 * t ^ 2 * Real.exp (-t) * ‖paperFourierLp n u₁ ξ‖ ^ 2 +
            2 * Real.exp (-t) * ‖paperFourierLp n u₀ ξ‖ ^ 2) :=
          setIntegral_le_integral hint_rhs (Eventually.of_forall fun ξ ↦ by positivity)
    _ = 2 * t ^ 2 * Real.exp (-t) * ‖paperFourierLp n u₁‖ ^ 2 +
          2 * Real.exp (-t) * ‖paperFourierLp n u₀‖ ^ 2 := by
          rw [integral_add ((integrable_norm_sq_lp _).const_mul _)
            ((integrable_norm_sq_lp _).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_norm_sq_eq_norm_sq, integral_norm_sq_eq_norm_sq]

/-- Low-frequency exponential decay of $\varphi_2$ in spatial-norm form
(`\eqref{varphi_2baixafrequencia}`, `main.tex:1409–1414`), retaining the Plancherel factor
$(2\pi)^n$:
$\int_{|\xi| \le \sqrt{e-1}} |\varphi_2(t,\xi)|^2\,d\xi
  \le 2 (2\pi)^n (t^2 e^{-t} \|u_1\|_{L^2}^2 + e^{-t} \|u_0\|_{L^2}^2)$. -/
theorem profilePhi2_lowFreq_decay {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
      ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2 ≤
      2 * (2 * Real.pi) ^ n *
        (t ^ 2 * Real.exp (-t) * ‖u₁‖ ^ 2 + Real.exp (-t) * ‖u₀‖ ^ 2) := by
  have h := profilePhi2_lowFreq_decay_fourier u₀ u₁ ht
  rw [norm_paperFourierLp_sq, norm_paperFourierLp_sq] at h
  linarith

end Papers.arxiv_2104_08468

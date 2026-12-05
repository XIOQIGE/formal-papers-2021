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

public import «Papers».arxiv_2104_08468.FourierSolution

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Low-Frequency Profile, Proposition 4.1, and Middle-Frequency Exponential Decay

Low-frequency asymptotic profile `profilePhi1` ($\varphi_1$), the Chill--Haraux six-term
decomposition `lowFreqF1`--`lowFreqF6`, Proposition 4.1 (``), the
repaired low-middle frequency estimate Lemma 4.2 (``), the repaired
high-middle frequency estimate `(4.14)`, combined middle-zone decay, and the exponential tail
estimate for $\varphi_1$ (`arXiv:2104.08468`, Sections 4.1, 4.2(i), and 4.3).

## Main declarations

- **Low-frequency profile**: `profilePhi1`, `continuous_profilePhi1`,
  `norm_profilePhi1_le`, `norm_sq_profilePhi1_le`, `integrable_norm_sq_profilePhi1`,
  `memLp_profilePhi1`, `profilePhi1Lp`, `coeFn_profilePhi1Lp`.
- **Chill--Haraux decomposition & Proposition 4.1**: `lowFreqH1`, `lowFreqH2`,
  `lowFreqF1`, `lowFreqF2`, `lowFreqF3`, `lowFreqF4`, `lowFreqF5`, `lowFreqF6`,
  `fourierSol_sub_profilePhi1_eq_sum_F`, `proposition_lowFrequency`,
  `proposition_lowFrequency_le`.
- **Middle-frequency exponential decay**: `cDelta`, `cDelta_pos`, `cDelta_le_half`,
  `norm_sq_fourierSol_le_lowMid`, `lemma_lowMidFrequency_decay_fourier`,
  `lemma_lowMidFrequency_decay`, `norm_sq_fourierSol_le_highMid`,
  `highMidFrequency_decay_fourier`, `highMidFrequency_decay`, `midFrequency_decay`.
- **Exponential tail of `φ₁`**: `profilePhi1_tail_decay`, `profilePhi1_tail_decay_rpow`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Low-frequency decomposition $H_1, H_2, F_1, \dots, F_6$, profile $\varphi_1$
    (`\eqref{defvarphi_1}`), and Proposition 4.1 (``,
    Section 4.1(i), lines 963--1101): `profilePhi1`, `lowFreqH1`--`lowFreqF6`,
    `fourierSol_sub_profilePhi1_eq_sum_F`, `proposition_lowFrequency`.
  - Low-middle frequency estimate Lemma 4.2 (``,
    Section 4.1(ii), lines 1113--1164): `cDelta`, `lemma_lowMidFrequency_decay`.
  - High-middle frequency estimate `(4.14)` (Section 4.2(i), lines 1180--1191):
    `highMidFrequency_decay`.
  - Exponential tail of $\varphi_1$ on $|\xi| \ge \eta$ (Section 4.3, lines 1422--1431):
    `profilePhi1_tail_decay`, `profilePhi1_tail_decay_rpow`.

## Formalization Notes

- Lemma 4.2 (``, `main.tex:1156-1164`) and display `(4.14)`
  (`main.tex:1190`) omit the Cauchy--Schwarz factor `3` from `|a + b + c|² ≤ 3(|a|² + |b|² + |c|²)`
  and the Plancherel factor `(2π)^n` under the unnormalized Fourier convention `main.tex:98`. Both
  are stated and proved here in their repaired form (with `3` on the Fourier-side norms and
  `3 * (2π)^n` on the spatial `L²` norms).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2104_08468

/-! ### Auxiliary scalar, continuity, and ball-integral lemmas -/

private lemma abs_exp_neg_sub_one_le {a : ℝ} (ha : 0 ≤ a) :
    |Real.exp (-a) - 1| ≤ a := by
  have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ha)
  have h2 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  rw [abs_of_nonpos (sub_nonpos.2 h1)]
  linarith

private lemma norm_add_two_sq_le (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma norm_add_three_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_add_le (a + b) c, norm_add_le a b]
  have h2 : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma norm_add_six_sq_le (a₁ a₂ a₃ a₄ a₅ a₆ : ℂ) :
    ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆‖ ^ 2 ≤
      6 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2 + ‖a₅‖ ^ 2 + ‖a₆‖ ^ 2) := by
  have h1 : ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆‖ ≤
      ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := by
    linarith [norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅) a₆, norm_add_le (a₁ + a₂ + a₃ + a₄) a₅,
      norm_add_le (a₁ + a₂ + a₃) a₄, norm_add_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
  have h2 : (‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖) ^ 2 ≤
      6 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2 + ‖a₅‖ ^ 2 + ‖a₆‖ ^ 2) := by
    have hs : 0 ≤ (‖a₁‖ - ‖a₂‖) ^ 2 + (‖a₁‖ - ‖a₃‖) ^ 2 + (‖a₁‖ - ‖a₄‖) ^ 2 +
        (‖a₁‖ - ‖a₅‖) ^ 2 + (‖a₁‖ - ‖a₆‖) ^ 2 + (‖a₂‖ - ‖a₃‖) ^ 2 +
        (‖a₂‖ - ‖a₄‖) ^ 2 + (‖a₂‖ - ‖a₅‖) ^ 2 + (‖a₂‖ - ‖a₆‖) ^ 2 +
        (‖a₃‖ - ‖a₄‖) ^ 2 + (‖a₃‖ - ‖a₅‖) ^ 2 + (‖a₃‖ - ‖a₆‖) ^ 2 +
        (‖a₄‖ - ‖a₅‖) ^ 2 + (‖a₄‖ - ‖a₆‖) ^ 2 + (‖a₅‖ - ‖a₆‖) ^ 2 := by positivity
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma exp_neg_mul_logWeight_mul_shifted_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-t) := by
  rw [Real.rpow_def_of_pos (by positivity), ← logWeight_def]
  apply Real.exp_le_exp.2
  have hmul := le_mul_of_one_le_right (logWeight_nonneg ξ) (one_le_shiftedLogWeight ξ)
  nlinarith

private lemma exp_neg_two_mul_logWeight_mul_shifted_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ (-2 * t) := by
  have h1 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  calc
    Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) ^ 2
      ≤ ((1 + ‖ξ‖ ^ 2) ^ (-t)) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_mul_logWeight_mul_shifted_le ht ξ) 2
    _ = (1 + ‖ξ‖ ^ 2) ^ (-2 * t) := by
        rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-t)) 2, ← Real.rpow_mul h1.le]
        congr 1; ring

private lemma continuous_paperFourier {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) : Continuous (paperFourier f) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun x ↦ ‖f x‖)
    (fun ξ ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    (fun ξ ↦ Eventually.of_forall fun x ↦ ?_) hf.norm (Eventually.of_forall fun x ↦ by fun_prop)
  rw [norm_mul, show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma continuous_fourierCosDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) : Continuous (fourierCosDiff f) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun x ↦ 2 * ‖f x‖)
    (fun ξ ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    (fun ξ ↦ Eventually.of_forall fun x ↦ ?_) (hf.norm.const_mul 2)
    (Eventually.of_forall fun x ↦ by fun_prop)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := Real.neg_one_le_cos ⟪x, ξ⟫_ℝ
  have h2 := Real.cos_le_one ⟪x, ξ⟫_ℝ
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (norm_nonneg _)

private lemma continuous_fourierSinPart {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) : Continuous (fourierSinPart f) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun x ↦ ‖f x‖)
    (fun ξ ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    (fun ξ ↦ Eventually.of_forall fun x ↦ ?_) hf.norm (Eventually.of_forall fun x ↦ by fun_prop)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)

private lemma continuous_charLambdaPlus (n : ℕ) : Continuous (charLambdaPlus (n := n)) :=
  (show (charLambdaPlus (n := n)) = fun ξ ↦ -charA ξ + charC ξ from
    funext charLambdaPlus_eq_neg_add) ▸ (continuous_charA n).neg.add (continuous_charC n)

private lemma continuous_charLambdaMinus (n : ℕ) : Continuous (charLambdaMinus (n := n)) :=
  (show (charLambdaMinus (n := n)) = fun ξ ↦ -charA ξ - charC ξ from
    funext charLambdaMinus_eq_neg_sub) ▸ (continuous_charA n).neg.sub (continuous_charC n)

private lemma continuous_exp_lowFreq (n : ℕ) (t : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) : ℂ)) :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_logWeight n)).mul (continuous_shiftedLogWeight n)))

private lemma isCompact_norm_le {n : ℕ} (R : ℝ) :
    IsCompact {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ R} :=
  (show {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ R} = Metric.closedBall 0 R by
    ext ξ; simp [Metric.mem_closedBall, dist_zero_right]) ▸ isCompact_closedBall 0 R

private lemma measurableSet_norm_le {n : ℕ} (R : ℝ) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ R} :=
  measurableSet_le (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable measurable_const

private lemma measurableSet_norm_Icc {n : ℕ} (r₁ r₂ : ℝ) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂} :=
  (measurableSet_le measurable_const
    (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable).inter (measurableSet_norm_le r₂)

private lemma measurableSet_norm_ge {n : ℕ} (R : ℝ) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | R ≤ ‖ξ‖} :=
  measurableSet_le measurable_const (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable

private lemma integrableOn_lowFreqBall_weight {n : ℕ} (k : ℕ) (t : ℝ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (-2 * t) * ‖ξ‖ ^ k)
      {ξ | ‖ξ‖ ≤ freqEta} :=
  ((Continuous.rpow_const (by fun_prop) fun _ ↦
    Or.inl (by positivity)).mul (by fun_prop)).continuousOn.integrableOn_compact
    (isCompact_norm_le freqEta)

private lemma exists_lowFreqBall_integral_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t →
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta},
        (1 + ‖ξ‖ ^ 2) ^ (-2 * t) * ‖ξ‖ ^ k) ≤ C * t ^ (-((n : ℝ) + k) / 2) := by
  have hnp : -1 < (n : ℝ) - 1 + (k : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨C₀, hC₀, hlow⟩ := exists_lowFreqIntegral_le hnp
  have hω : 0 < MvPolynomial.sphereSurfaceArea n := MvPolynomial.sphereSurfaceArea_pos hn
  refine ⟨MvPolynomial.sphereSurfaceArea n * C₀ * (2 : ℝ) ^ (-((n : ℝ) + k) / 2),
    by positivity, fun t ht ↦ ?_⟩
  rw [setIntegral_radial_norm_le_rpow hn (R := freqEta)
    (fun r : ℝ ↦ (1 + r ^ 2) ^ (-2 * t) * r ^ k)]
  have hcongr : (∫ r in Set.Icc (0 : ℝ) freqEta,
      r ^ ((n : ℝ) - 1) * ((1 + r ^ 2) ^ (-2 * t) * r ^ k)) =
      ∫ r in Set.Icc (0 : ℝ) freqEta, (1 + r ^ 2) ^ (-(2 * t)) * r ^ ((n : ℝ) - 1 + k) := by
    refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
    rw [neg_mul]
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hnp_pos : (n : ℝ) - 1 + (k : ℝ) ≠ 0 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
          linarith
        rw [zero_pow hk, Real.zero_rpow hnp_pos, mul_zero, mul_zero]
    · rw [Real.rpow_add hr_pos, Real.rpow_natCast]; ring
  rw [hcongr]
  have hle1 := setIntegral_Icc_le_lowFreqIntegral hnp freqEta_lt_one.le (2 * t)
  have hle2 := hlow (2 * t) (by linarith)
  rw [show -((n : ℝ) - 1 + k + 1) / 2 = -((n : ℝ) + k) / 2 by ring,
    Real.mul_rpow zero_le_two ht.le] at hle2
  exact (mul_le_mul_of_nonneg_left (hle1.trans hle2) hω.le).trans_eq (by ring)

private lemma charLambdaPlus_sub_minus_pos_of_le_freqEta {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ≤ freqEta) :
    0 < charLambdaPlus ξ - charLambdaMinus ξ := by
  linarith [(charLambdaPlus_sub_minus_bounds hξ).1,
    div_pos one_pos (mul_pos two_pos kDelta_pos)]

private lemma inv_charLambda_diff_sq_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqEta) :
    1 / (charLambdaPlus ξ - charLambdaMinus ξ) ^ 2 ≤ 4 * kDelta ^ 2 := by
  have hd_pos := charLambdaPlus_sub_minus_pos_of_le_freqEta hξ
  have hinv : 1 / (charLambdaPlus ξ - charLambdaMinus ξ) ≤ 2 * kDelta := by
    rw [div_le_iff₀ hd_pos]
    have h1 := mul_le_mul_of_nonneg_left (charLambdaPlus_sub_minus_bounds hξ).1
      (show 0 ≤ 2 * kDelta by have := kDelta_pos; positivity)
    have h2 : (2 * kDelta) * (1 / (2 * kDelta)) = 1 := by field_simp [kDelta_pos.ne']
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hinv 2
  rw [div_pow, one_pow] at hsq
  linarith [show (2 * kDelta) ^ 2 = 4 * kDelta ^ 2 by ring]

private lemma charLambdaPlus_sq_le_of_le_freqEta {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqEta) :
    charLambdaPlus ξ ^ 2 ≤ 4 * kDelta ^ 2 * ‖ξ‖ ^ 4 := by
  have hlp := lemma_charRoot_equivalences.1 ξ (le_trans hξ freqEta_lt_freqDelta.le)
  have h1 : |charLambdaPlus ξ| ≤ 2 * kDelta * logWeight ξ := by
    rw [abs_le]; have := logWeight_nonneg ξ; have := kDelta_pos; constructor <;> nlinarith
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (logWeight_le_norm_sq ξ)
    (by have := kDelta_pos; positivity))
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3
  linarith [show (2 * kDelta * ‖ξ‖ ^ 2) ^ 2 = 4 * kDelta ^ 2 * ‖ξ‖ ^ 4 by ring]

private lemma abs_exp_lambdaPlus_sub_one_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ freqEta) {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) - 1| ≤
      4 * kDelta ^ 2 * kEta * t * ‖ξ‖ ^ 4 := by
  have h1 : |Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) - 1| ≤
      t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2 := by
    rw [show -t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2 =
      -(t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) by ring]
    exact abs_exp_neg_sub_one_le (by have := shiftedLogWeight_pos ξ; positivity)
  exact h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (shiftedLogWeight_le_kEta hξ) ht)
    (charLambdaPlus_sq_le_of_le_freqEta hξ) (sq_nonneg _)
    (by have := kEta_pos; positivity)).trans_eq (by ring))

/-! ### Low-frequency asymptotic profile `φ₁` (`\eqref{defvarphi_1}`, `main.tex:985`) -/

/-- Low-frequency asymptotic profile
$\varphi_1(t, \xi) = (P_0 + P_1) e^{-t \log(1+|\xi|^2)(1 + \log(1+|\xi|^2))}$
from `\eqref{defvarphi_1}` (`main.tex:985`). -/
def profilePhi1 {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (fourierMass u₀ + fourierMass u₁) *
    (Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) : ℂ)

/-- Definitional unfolding of `profilePhi1`. -/
theorem profilePhi1_def {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    profilePhi1 u₀ u₁ t ξ =
      (fourierMass u₀ + fourierMass u₁) *
        (Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) : ℂ) :=
  rfl

/-- Continuity of `profilePhi1 u₀ u₁ t` in the frequency variable `ξ`. -/
theorem continuous_profilePhi1 {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) :
    Continuous (profilePhi1 u₀ u₁ t) :=
  continuous_const.mul (continuous_exp_lowFreq n t)

/-- Pointwise norm upper bound for `profilePhi1` at `t ≥ 0`:
`‖φ₁(t, ξ)‖ ≤ ‖P₀ + P₁‖ * (1 + ‖ξ‖²) ^ (-t)`. -/
theorem norm_profilePhi1_le {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖profilePhi1 u₀ u₁ t ξ‖ ≤ ‖fourierMass u₀ + fourierMass u₁‖ * (1 + ‖ξ‖ ^ 2) ^ (-t) := by
  rw [profilePhi1_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (exp_neg_mul_logWeight_mul_shifted_le ht ξ) (norm_nonneg _)

/-- Pointwise squared-norm upper bound for `profilePhi1` at `t ≥ 0`:
`‖φ₁(t, ξ)‖² ≤ ‖P₀ + P₁‖² * (1 + ‖ξ‖²) ^ (-2t)`. -/
theorem norm_sq_profilePhi1_le {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2 ≤
      ‖fourierMass u₀ + fourierMass u₁‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-2 * t) := by
  rw [profilePhi1_def, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (exp_neg_two_mul_logWeight_mul_shifted_le ht ξ) (sq_nonneg _)

private lemma integrable_one_add_norm_sq_rpow_neg_two_mul {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (-2 * t)) := by
  rw [integrable_radial_rpow_iff hn (g := fun r : ℝ ↦ (1 + r ^ 2) ^ (-2 * t))]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hr ↦ if h1 : r ≤ 1 then Or.inl ⟨hr, h1⟩ else Or.inr (lt_of_not_ge h1),
      fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ zero_lt_one.trans h)⟩
  rw [hsplit, integrableOn_union]
  have hp : -1 < (n : ℝ) - 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ht' : ((n : ℝ) - 1 + 1) / 2 < 2 * t := by linarith
  refine ⟨?_, ?_⟩
  · have hlow := (integrableOn_Icc_iff_integrableOn_Ioc).1
      (integrableOn_lowFreqIntegrand_Icc hp (2 * t))
    refine hlow.congr_fun (fun r _ ↦ ?_) measurableSet_Ioc
    dsimp only; rw [neg_mul, mul_comm]
  · refine (integrableOn_highFreqIntegrand_Ioi ht').congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [neg_mul, mul_comm]

/-- For `1 ≤ n` and `t > n / 4`, `ξ ↦ ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2` is integrable on `ℝⁿ`. -/
theorem integrable_norm_sq_profilePhi1 {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) {t : ℝ} (ht : (n : ℝ) / 4 < t) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2) := by
  have ht0 : 0 ≤ t := by
    have h : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
    linarith
  refine ((integrable_one_add_norm_sq_rpow_neg_two_mul hn ht).const_mul
    (‖fourierMass u₀ + fourierMass u₁‖ ^ 2)).mono'
    (((continuous_profilePhi1 u₀ u₁ t).norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sq_profilePhi1_le u₀ u₁ ht0 ξ

/-- For `1 ≤ n` and `t > n / 4`, `profilePhi1 u₀ u₁ t` belongs to `L²(ℝⁿ, ℂ)`. -/
theorem memLp_profilePhi1 {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) {t : ℝ} (ht : (n : ℝ) / 4 < t) :
    MemLp (profilePhi1 u₀ u₁ t) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_profilePhi1 u₀ u₁ t).aestronglyMeasurable).2
    (integrable_norm_sq_profilePhi1 hn u₀ u₁ ht)

/-- `L²(ℝⁿ, ℂ)` element corresponding to `profilePhi1 u₀ u₁ t` for `1 ≤ n` and `t > n / 4`. -/
def profilePhi1Lp {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) {t : ℝ} (ht : (n : ℝ) / 4 < t) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_profilePhi1 hn u₀ u₁ ht).toLp (profilePhi1 u₀ u₁ t)

/-- Almost-everywhere evaluation of `profilePhi1Lp`. -/
theorem coeFn_profilePhi1Lp {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) {t : ℝ} (ht : (n : ℝ) / 4 < t) :
    (⇑(profilePhi1Lp hn u₀ u₁ ht) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      profilePhi1 u₀ u₁ t :=
  MemLp.coeFn_toLp (memLp_profilePhi1 hn u₀ u₁ ht)

/-! ### Low-frequency Chill--Haraux decomposition `H₁, H₂, F₁..F₆` (`main.tex:963-999`) -/

/-- Auxiliary low-frequency term $H_1(t, \xi)$ from `main.tex:967`. -/
def lowFreqH1 {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((charLambdaMinus ξ : ℂ) * paperFourier u₀ ξ - paperFourier u₁ ξ) /
      ((charLambdaMinus ξ - charLambdaPlus ξ : ℝ) : ℂ)) *
    (Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) : ℂ)

/-- Auxiliary low-frequency term $H_2(t, \xi)$ from `main.tex:968`. -/
def lowFreqH2 {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((paperFourier u₁ ξ - (charLambdaPlus ξ : ℂ) * paperFourier u₀ ξ) /
      ((charLambdaMinus ξ - charLambdaPlus ξ : ℝ) : ℂ)) *
    (Real.exp (-t * shiftedLogWeight ξ * charLambdaMinus ξ ^ 2) : ℂ)

/-- First low-frequency remainder $F_1(t, \xi) = e^{-t w(1+w)} (A_0(\xi) - i B_0(\xi))$
(`main.tex:989`). -/
def lowFreqF1 {n : ℕ} (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) : ℂ) *
    (fourierCosDiff u₀ ξ - Complex.I * fourierSinPart u₀ ξ)

/-- Second low-frequency remainder $F_2(t, \xi) = e^{-t w(1+w)} (A_1(\xi) - i B_1(\xi))$
(`main.tex:990`). -/
def lowFreqF2 {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) : ℂ) *
    (fourierCosDiff u₁ ξ - Complex.I * fourierSinPart u₁ ξ)

/-- Third low-frequency remainder
$F_3(t, \xi) = -e^{-t w(1+w)} \frac{\lambda_+}{\lambda_+ - \lambda_-} \hat{u}_0(\xi)$
(`main.tex:991`). -/
def lowFreqF3 {n : ℕ} (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  -(Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) : ℂ) *
    (((charLambdaPlus ξ / (charLambdaPlus ξ - charLambdaMinus ξ) : ℝ) : ℂ) * paperFourier u₀ ξ)

/-- Fourth low-frequency remainder
$F_4(t, \xi) = e^{-t w(1+w)} \frac{\lambda_- (e^{-t(1+w)\lambda_+^2} - 1)}{\lambda_- - \lambda_+}
\hat{u}_0(\xi)$ (`main.tex:992`). -/
def lowFreqF4 {n : ℕ} (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) : ℂ) *
    (((charLambdaMinus ξ * (Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) - 1) /
      (charLambdaMinus ξ - charLambdaPlus ξ) : ℝ) : ℂ) * paperFourier u₀ ξ)

/-- Fifth low-frequency remainder
$F_5(t, \xi) = e^{-t w(1+w)} \frac{e^{-t(1+w)\lambda_+^2} - (\lambda_+ - \lambda_-)}
{\lambda_+ - \lambda_-} \hat{u}_1(\xi)$ (`main.tex:993`). -/
def lowFreqF5 {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) : ℂ) *
    ((((Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) -
        (charLambdaPlus ξ - charLambdaMinus ξ)) /
      (charLambdaPlus ξ - charLambdaMinus ξ) : ℝ) : ℂ) * paperFourier u₁ ξ)

/-- Sixth low-frequency remainder $F_6(t, \xi) = e^{-t w(1+w)} H_2(t, \xi)$ (`main.tex:994`). -/
def lowFreqF6 {n : ℕ} (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) : ℂ) * lowFreqH2 u₀ u₁ t ξ

/-- Low-frequency algebraic identity `\eqref{expansaobaixafreq}` (`main.tex:998`): for
`‖ξ‖ ≤ freqEta` and integrable `u₀, u₁`,
`fourierSol (paperFourier u₀ ξ) (paperFourier u₁ ξ) t ξ - profilePhi1 u₀ u₁ t ξ = ∑_{j=1}^6 F_j`. -/
theorem fourierSol_sub_profilePhi1_eq_sum_F {n : ℕ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ} (hu₀ : Integrable u₀) (hu₁ : Integrable u₁)
    (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ≤ freqEta) :
    fourierSol (paperFourier u₀ ξ) (paperFourier u₁ ξ) t ξ - profilePhi1 u₀ u₁ t ξ =
      lowFreqF1 u₀ t ξ + lowFreqF2 u₁ t ξ + lowFreqF3 u₀ t ξ +
        lowFreqF4 u₀ t ξ + lowFreqF5 u₁ t ξ + lowFreqF6 u₀ u₁ t ξ := by
  have hξδ : ‖ξ‖ < freqDelta := lt_of_le_of_lt hξ freqEta_lt_freqDelta
  have hd_pos := charLambdaPlus_sub_minus_pos_of_le_freqEta hξ
  have hd_ne' : (charLambdaPlus ξ : ℂ) - (charLambdaMinus ξ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 hd_pos.ne'
  have hmd_ne' : (charLambdaMinus ξ : ℂ) - (charLambdaPlus ξ : ℂ) ≠ 0 := by
    intro h; exact hd_ne' (by linear_combination -h)
  have hexp_p : Real.exp (t * charLambdaPlus ξ) =
      Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) *
        Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) := by
    rw [← Real.exp_add]; congr 1
    conv_lhs => rw [charLambdaPlus_eq_charPoly hξδ.le]
    ring
  have hexp_m : Real.exp (t * charLambdaMinus ξ) =
      Real.exp (-t * logWeight ξ * shiftedLogWeight ξ) *
        Real.exp (-t * shiftedLogWeight ξ * charLambdaMinus ξ ^ 2) := by
    rw [← Real.exp_add]; congr 1
    conv_lhs => rw [charLambdaMinus_eq_charPoly hξδ.le]
    ring
  have hcos0 : fourierCosDiff u₀ ξ - Complex.I * fourierSinPart u₀ ξ =
      paperFourier u₀ ξ - fourierMass u₀ := by rw [paperFourier_decomp hu₀ ξ]; ring
  have hcos1 : fourierCosDiff u₁ ξ - Complex.I * fourierSinPart u₁ ξ =
      paperFourier u₁ ξ - fourierMass u₁ := by rw [paperFourier_decomp hu₁ ξ]; ring
  rw [fourierSol_eq_lowFreq _ _ hξδ, hexp_p, hexp_m]
  unfold profilePhi1 lowFreqF1 lowFreqF2 lowFreqF3 lowFreqF4 lowFreqF5 lowFreqF6 lowFreqH2
  rw [hcos0, hcos1]
  push_cast
  field_simp [hd_ne', hmd_ne']
  ring

/-! ### Continuity and individual `L²` estimates for `F₁..F₆` (`main.tex:1008-1090`) -/

private lemma continuousOn_lowFreqF1 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (t : ℝ) : ContinuousOn (lowFreqF1 f t) {ξ | ‖ξ‖ ≤ freqEta} :=
  ((continuous_exp_lowFreq n t).mul ((continuous_fourierCosDiff hf).sub
    (continuous_const.mul (continuous_fourierSinPart hf)))).continuousOn

private lemma continuousOn_lowFreqF2 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (t : ℝ) : ContinuousOn (lowFreqF2 f t) {ξ | ‖ξ‖ ≤ freqEta} :=
  continuousOn_lowFreqF1 hf t

private lemma continuousOn_lowFreqF3 {n : ℕ} {u₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu₀ : Integrable u₀) (t : ℝ) : ContinuousOn (lowFreqF3 u₀ t) {ξ | ‖ξ‖ ≤ freqEta} := by
  have hq : ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      charLambdaPlus ξ / (charLambdaPlus ξ - charLambdaMinus ξ)) {ξ | ‖ξ‖ ≤ freqEta} :=
    (continuous_charLambdaPlus n).continuousOn.div
      ((continuous_charLambdaPlus n).sub (continuous_charLambdaMinus n)).continuousOn
      fun _ hξ ↦ (charLambdaPlus_sub_minus_pos_of_le_freqEta hξ).ne'
  exact (continuous_exp_lowFreq n t).neg.continuousOn.mul
    ((Complex.continuous_ofReal.comp_continuousOn hq).mul
      (continuous_paperFourier hu₀).continuousOn)

private lemma continuousOn_lowFreqF4 {n : ℕ} {u₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu₀ : Integrable u₀) (t : ℝ) : ContinuousOn (lowFreqF4 u₀ t) {ξ | ‖ξ‖ ≤ freqEta} := by
  have hnum : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      charLambdaMinus ξ * (Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) - 1)) :=
    (continuous_charLambdaMinus n).mul ((Real.continuous_exp.comp
      ((continuous_const.mul (continuous_shiftedLogWeight n)).mul
        ((continuous_charLambdaPlus n).pow 2))).sub continuous_const)
  have hq : ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      charLambdaMinus ξ * (Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) - 1) /
        (charLambdaMinus ξ - charLambdaPlus ξ)) {ξ | ‖ξ‖ ≤ freqEta} :=
    hnum.continuousOn.div
      ((continuous_charLambdaMinus n).sub (continuous_charLambdaPlus n)).continuousOn
      fun _ hξ ↦ by linarith [charLambdaPlus_sub_minus_pos_of_le_freqEta hξ]
  exact (continuous_exp_lowFreq n t).continuousOn.mul
    ((Complex.continuous_ofReal.comp_continuousOn hq).mul
      (continuous_paperFourier hu₀).continuousOn)

private lemma continuousOn_lowFreqF5 {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu₁ : Integrable u₁) (t : ℝ) : ContinuousOn (lowFreqF5 u₁ t) {ξ | ‖ξ‖ ≤ freqEta} := by
  have hnum : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) -
        (charLambdaPlus ξ - charLambdaMinus ξ)) :=
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_shiftedLogWeight n)).mul
      ((continuous_charLambdaPlus n).pow 2))).sub
      ((continuous_charLambdaPlus n).sub (continuous_charLambdaMinus n))
  have hq : ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) -
        (charLambdaPlus ξ - charLambdaMinus ξ)) /
          (charLambdaPlus ξ - charLambdaMinus ξ)) {ξ | ‖ξ‖ ≤ freqEta} :=
    hnum.continuousOn.div
      ((continuous_charLambdaPlus n).sub (continuous_charLambdaMinus n)).continuousOn
      fun _ hξ ↦ (charLambdaPlus_sub_minus_pos_of_le_freqEta hξ).ne'
  exact (continuous_exp_lowFreq n t).continuousOn.mul
    ((Complex.continuous_ofReal.comp_continuousOn hq).mul
      (continuous_paperFourier hu₁).continuousOn)

private lemma continuousOn_lowFreqF6 {n : ℕ} {u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu₀ : Integrable u₀) (hu₁ : Integrable u₁) (t : ℝ) :
    ContinuousOn (lowFreqF6 u₀ u₁ t) {ξ | ‖ξ‖ ≤ freqEta} := by
  have hnum := (continuous_paperFourier hu₁).sub
    ((Complex.continuous_ofReal.comp (continuous_charLambdaPlus n)).mul
      (continuous_paperFourier hu₀))
  have hden := Complex.continuous_ofReal.comp
    ((continuous_charLambdaMinus n).sub (continuous_charLambdaPlus n))
  have hexp2 : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (Real.exp (-t * shiftedLogWeight ξ * charLambdaMinus ξ ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_shiftedLogWeight n)).mul
        ((continuous_charLambdaMinus n).pow 2)))
  have hq : ContinuousOn (fun ξ ↦
      (paperFourier u₁ ξ - (charLambdaPlus ξ : ℂ) * paperFourier u₀ ξ) /
        ((charLambdaMinus ξ - charLambdaPlus ξ : ℝ) : ℂ)) {ξ | ‖ξ‖ ≤ freqEta} :=
    hnum.continuousOn.div hden.continuousOn fun _ hξ ↦
      Complex.ofReal_ne_zero.2 (by linarith [charLambdaPlus_sub_minus_pos_of_le_freqEta hξ])
  exact (continuous_exp_lowFreq n t).continuousOn.mul (hq.mul hexp2.continuousOn)

private lemma lowFreqBall_mono_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (k : ℕ) {A C₀ t : ℝ} (hA : 0 ≤ A) (hg : ContinuousOn g {ξ | ‖ξ‖ ≤ freqEta})
    (hball : (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta},
        (1 + ‖ξ‖ ^ 2) ^ (-2 * t) * ‖ξ‖ ^ k) ≤ C₀ * t ^ (-((n : ℝ) + k) / 2))
    (hpw : ∀ ξ, ‖ξ‖ ≤ freqEta → ‖g ξ‖ ^ 2 ≤ A * ((1 + ‖ξ‖ ^ 2) ^ (-2 * t) * ‖ξ‖ ^ k)) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta}, ‖g ξ‖ ^ 2) ≤
      C₀ * A * t ^ (-((n : ℝ) + k) / 2) := by
  have hint_l : IntegrableOn (fun ξ ↦ ‖g ξ‖ ^ 2) {ξ | ‖ξ‖ ≤ freqEta} :=
    (hg.norm.pow 2).integrableOn_compact (isCompact_norm_le freqEta)
  have hint_r := (integrableOn_lowFreqBall_weight (n := n) k t).const_mul A
  have h1 := setIntegral_mono_on hint_l hint_r (measurableSet_norm_le freqEta) fun ξ hξ ↦ hpw ξ hξ
  rw [integral_const_mul] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left hball hA).trans_eq (by ring))

private lemma lowFreqBall_mono_add_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (k₁ k₂ : ℕ) {A₁ A₂ C₁ C₂ t : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hg : ContinuousOn g {ξ | ‖ξ‖ ≤ freqEta})
    (hb₁ : (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta},
        (1 + ‖ξ‖ ^ 2) ^ (-2 * t) * ‖ξ‖ ^ k₁) ≤ C₁ * t ^ (-((n : ℝ) + k₁) / 2))
    (hb₂ : (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta},
        (1 + ‖ξ‖ ^ 2) ^ (-2 * t) * ‖ξ‖ ^ k₂) ≤ C₂ * t ^ (-((n : ℝ) + k₂) / 2))
    (hpw : ∀ ξ, ‖ξ‖ ≤ freqEta →
      ‖g ξ‖ ^ 2 ≤ A₁ * ((1 + ‖ξ‖ ^ 2) ^ (-2 * t) * ‖ξ‖ ^ k₁) +
        A₂ * ((1 + ‖ξ‖ ^ 2) ^ (-2 * t) * ‖ξ‖ ^ k₂)) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta}, ‖g ξ‖ ^ 2) ≤
      C₁ * A₁ * t ^ (-((n : ℝ) + k₁) / 2) + C₂ * A₂ * t ^ (-((n : ℝ) + k₂) / 2) := by
  have hint_l : IntegrableOn (fun ξ ↦ ‖g ξ‖ ^ 2) {ξ | ‖ξ‖ ≤ freqEta} :=
    (hg.norm.pow 2).integrableOn_compact (isCompact_norm_le freqEta)
  have hr₁ := (integrableOn_lowFreqBall_weight (n := n) k₁ t).const_mul A₁
  have hr₂ := (integrableOn_lowFreqBall_weight (n := n) k₂ t).const_mul A₂
  have hr : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      A₁ * ((1 + ‖ξ‖ ^ 2) ^ (-2 * t) * ‖ξ‖ ^ k₁) +
        A₂ * ((1 + ‖ξ‖ ^ 2) ^ (-2 * t) * ‖ξ‖ ^ k₂)) {ξ | ‖ξ‖ ≤ freqEta} := hr₁.add hr₂
  have h1 := setIntegral_mono_on hint_l hr (measurableSet_norm_le freqEta) fun ξ hξ ↦ hpw ξ hξ
  rw [integral_add hr₁ hr₂, integral_const_mul, integral_const_mul] at h1
  exact h1.trans (add_le_add ((mul_le_mul_of_nonneg_left hb₁ hA₁).trans_eq (by ring))
    ((mul_le_mul_of_nonneg_left hb₂ hA₂).trans_eq (by ring)))

private lemma lowFreq_F1_F2_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ), MemL1Weighted 1 f → ∀ t : ℝ, 0 < t →
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta}, ‖lowFreqF1 f t ξ‖ ^ 2) ≤
        C * l1WeightedNorm 1 f ^ 2 * t ^ (-((n : ℝ) + 2) / 2) := by
  obtain ⟨C₀, hC₀, hball⟩ := exists_lowFreqBall_integral_le hn 2
  refine ⟨9 * C₀, by positivity, fun f hf t ht ↦ ?_⟩
  refine (lowFreqBall_mono_le 2 (A := 9 * l1WeightedNorm 1 f ^ 2) (by positivity)
    (continuousOn_lowFreqF1 hf.1 t) (hball t ht) fun ξ _ ↦ ?_).trans_eq (by push_cast; ring)
  have hcos := norm_fourierCosDiff_le_rpow zero_lt_one le_rfl hf ξ
  have hsin := norm_fourierSinPart_le_rpow zero_lt_one le_rfl hf ξ
  rw [Real.rpow_one] at hcos hsin
  have hAB : ‖fourierCosDiff f ξ - Complex.I * fourierSinPart f ξ‖ ≤
      3 * ‖ξ‖ * l1WeightedNorm 1 f := by
    have h1 := norm_sub_le (fourierCosDiff f ξ) (Complex.I * fourierSinPart f ξ)
    rw [norm_mul, Complex.norm_I, one_mul] at h1; linarith
  have hAB_sq : ‖fourierCosDiff f ξ - Complex.I * fourierSinPart f ξ‖ ^ 2 ≤
      9 * l1WeightedNorm 1 f ^ 2 * ‖ξ‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hAB 2
    linarith [show (3 * ‖ξ‖ * l1WeightedNorm 1 f) ^ 2 =
      9 * l1WeightedNorm 1 f ^ 2 * ‖ξ‖ ^ 2 by ring]
  unfold lowFreqF1
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul (exp_neg_two_mul_logWeight_mul_shifted_le ht.le ξ) hAB_sq
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

private lemma lowFreq_F3_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₀ : EuclideanSpace ℝ (Fin n) → ℂ), Integrable u₀ → ∀ t : ℝ, 0 < t →
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta}, ‖lowFreqF3 u₀ t ξ‖ ^ 2) ≤
        C * l1Norm u₀ ^ 2 * t ^ (-((n : ℝ) + 4) / 2) := by
  obtain ⟨C₀, hC₀, hball⟩ := exists_lowFreqBall_integral_le hn 4
  set K : ℝ := 16 * kDelta ^ 4
  have hK : 0 < K := by have := kDelta_pos; positivity
  refine ⟨K * C₀, by positivity, fun u₀ hu₀ t ht ↦ ?_⟩
  refine (lowFreqBall_mono_le 4 (A := K * l1Norm u₀ ^ 2) (by positivity)
    (continuousOn_lowFreqF3 hu₀ t) (hball t ht) fun ξ hξ ↦ ?_).trans_eq (by push_cast; ring)
  have hq_sq : |charLambdaPlus ξ / (charLambdaPlus ξ - charLambdaMinus ξ)| ^ 2 ≤ K * ‖ξ‖ ^ 4 := by
    rw [sq_abs, div_pow, div_eq_mul_inv, ← one_div]
    exact (mul_le_mul (charLambdaPlus_sq_le_of_le_freqEta hξ) (inv_charLambda_diff_sq_le hξ)
      (by positivity) (by positivity)).trans_eq (by dsimp only [K]; ring)
  have hu_sq := pow_le_pow_left₀ (norm_nonneg _) (norm_paperFourier_le_l1Norm (f := u₀) ξ) 2
  unfold lowFreqF3
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_pow, mul_pow]
  exact (mul_le_mul (exp_neg_two_mul_logWeight_mul_shifted_le ht.le ξ)
    (mul_le_mul hq_sq hu_sq (sq_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq
    (by ring)

private lemma lowFreq_F4_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₀ : EuclideanSpace ℝ (Fin n) → ℂ), Integrable u₀ → ∀ t : ℝ, 0 < t →
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta}, ‖lowFreqF4 u₀ t ξ‖ ^ 2) ≤
        C * l1Norm u₀ ^ 2 * t ^ (-((n : ℝ) + 4) / 2) := by
  obtain ⟨C₀, hC₀, hball⟩ := exists_lowFreqBall_integral_le hn 8
  set K : ℝ := 64 * kDelta ^ 6 * kEta ^ 2
  have hK : 0 < K := by have := kDelta_pos; have := kEta_pos; positivity
  refine ⟨K * C₀, by positivity, fun u₀ hu₀ t ht ↦ ?_⟩
  have htpow : t ^ 2 * t ^ (-((n : ℝ) + (8 : ℕ)) / 2) = t ^ (-((n : ℝ) + 4) / 2) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; push_cast; ring
  refine (lowFreqBall_mono_le 8 (A := K * t ^ 2 * l1Norm u₀ ^ 2) (by positivity)
    (continuousOn_lowFreqF4 hu₀ t) (hball t ht) fun ξ hξ ↦ ?_).trans_eq ?_
  · have hlm := lemma_charRoot_equivalences.2.1 ξ (le_trans hξ freqEta_lt_freqDelta.le)
    have hlm_sq : charLambdaMinus ξ ^ 2 ≤ 1 := by
      have := div_nonpos_of_nonpos_of_nonneg (show (-1 : ℝ) ≤ 0 by norm_num)
        (show 0 ≤ 2 * kDelta by have := kDelta_pos; positivity)
      nlinarith
    have hexp_sq : (Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) - 1) ^ 2 ≤
        16 * kDelta ^ 4 * kEta ^ 2 * t ^ 2 * ‖ξ‖ ^ 8 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_lambdaPlus_sub_one_le hξ ht.le) 2
      rw [sq_abs] at h1
      linarith [show (4 * kDelta ^ 2 * kEta * t * ‖ξ‖ ^ 4) ^ 2 =
        16 * kDelta ^ 4 * kEta ^ 2 * t ^ 2 * ‖ξ‖ ^ 8 by ring]
    have hq_sq : |charLambdaMinus ξ *
        (Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) - 1) /
          (charLambdaMinus ξ - charLambdaPlus ξ)| ^ 2 ≤ K * t ^ 2 * ‖ξ‖ ^ 8 := by
      rw [sq_abs, div_pow, mul_pow, show (charLambdaMinus ξ - charLambdaPlus ξ) ^ 2 =
        (charLambdaPlus ξ - charLambdaMinus ξ) ^ 2 by ring, div_eq_mul_inv, ← one_div]
      exact (mul_le_mul (mul_le_mul hlm_sq hexp_sq (sq_nonneg _) zero_le_one)
        (inv_charLambda_diff_sq_le hξ) (by positivity) (by positivity)).trans_eq
        (by dsimp only [K]; ring)
    have hu_sq := pow_le_pow_left₀ (norm_nonneg _) (norm_paperFourier_le_l1Norm (f := u₀) ξ) 2
    unfold lowFreqF4
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_pow, mul_pow]
    exact (mul_le_mul (exp_neg_two_mul_logWeight_mul_shifted_le ht.le ξ)
      (mul_le_mul hq_sq hu_sq (sq_nonneg _) (by positivity)) (by positivity)
      (by positivity)).trans_eq (by ring)
  · rw [show C₀ * (K * t ^ 2 * l1Norm u₀ ^ 2) * t ^ (-((n : ℝ) + (8 : ℕ)) / 2) =
      K * C₀ * l1Norm u₀ ^ 2 * (t ^ 2 * t ^ (-((n : ℝ) + (8 : ℕ)) / 2)) by ring, htpow]

private lemma lowFreq_F5_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₁ : EuclideanSpace ℝ (Fin n) → ℂ), Integrable u₁ → ∀ t : ℝ, 0 < t →
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta}, ‖lowFreqF5 u₁ t ξ‖ ^ 2) ≤
        C * l1Norm u₁ ^ 2 * t ^ (-((n : ℝ) + 4) / 2) := by
  obtain ⟨C₈, hC₈, hball8⟩ := exists_lowFreqBall_integral_le hn 8
  obtain ⟨C₄, hC₄, hball4⟩ := exists_lowFreqBall_integral_le hn 4
  set K₁ : ℝ := 128 * kDelta ^ 6 * kEta ^ 2
  set K₂ : ℝ := 8 * kDelta ^ 2 * (2 + 4 * kEta) ^ 2
  have hK₁ : 0 < K₁ := by have := kDelta_pos; have := kEta_pos; positivity
  have hK₂ : 0 < K₂ := by have := kDelta_pos; have := kEta_pos; positivity
  refine ⟨K₁ * C₈ + K₂ * C₄, by positivity, fun u₁ hu₁ t ht ↦ ?_⟩
  have htpow : t ^ 2 * t ^ (-((n : ℝ) + (8 : ℕ)) / 2) = t ^ (-((n : ℝ) + 4) / 2) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; push_cast; ring
  refine (lowFreqBall_mono_add_le 8 4 (A₁ := K₁ * t ^ 2 * l1Norm u₁ ^ 2)
    (A₂ := K₂ * l1Norm u₁ ^ 2) (by positivity) (by positivity)
    (continuousOn_lowFreqF5 hu₁ t) (hball8 t ht) (hball4 t ht) fun ξ hξ ↦ ?_).trans_eq ?_
  · set A : ℝ := Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) - 1
    set B : ℝ := 1 - (charLambdaPlus ξ - charLambdaMinus ξ)
    have hsplit : Real.exp (-t * shiftedLogWeight ξ * charLambdaPlus ξ ^ 2) -
        (charLambdaPlus ξ - charLambdaMinus ξ) = A + B := by dsimp only [A, B]; ring
    have hA_sq : A ^ 2 ≤ 16 * kDelta ^ 4 * kEta ^ 2 * t ^ 2 * ‖ξ‖ ^ 8 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg A) (abs_exp_lambdaPlus_sub_one_le hξ ht.le) 2
      rw [sq_abs] at h1
      linarith [show (4 * kDelta ^ 2 * kEta * t * ‖ξ‖ ^ 4) ^ 2 =
        16 * kDelta ^ 4 * kEta ^ 2 * t ^ 2 * ‖ξ‖ ^ 8 by ring]
    have hB_sq : B ^ 2 ≤ (2 + 4 * kEta) ^ 2 * ‖ξ‖ ^ 4 := by
      have hb := one_sub_charLambdaPlus_sub_minus_bounds hξ
      have h2 := pow_le_pow_left₀ hb.1 (hb.2.trans (mul_le_mul_of_nonneg_left
        (logWeight_le_norm_sq ξ) (by have := kEta_pos; positivity))) 2
      linarith [show ((2 + 4 * kEta) * ‖ξ‖ ^ 2) ^ 2 = (2 + 4 * kEta) ^ 2 * ‖ξ‖ ^ 4 by ring]
    have hq_sq : |((A + B) / (charLambdaPlus ξ - charLambdaMinus ξ))| ^ 2 ≤
        K₁ * t ^ 2 * ‖ξ‖ ^ 8 + K₂ * ‖ξ‖ ^ 4 := by
      rw [sq_abs, div_pow, div_eq_mul_inv, ← one_div]
      have h1 := mul_le_mul
        (show (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 by nlinarith [sq_nonneg (A - B)])
        (inv_charLambda_diff_sq_le hξ) (by positivity) (by positivity)
      have hk := sq_nonneg kDelta; dsimp only [K₁, K₂]; nlinarith
    have hu_sq := pow_le_pow_left₀ (norm_nonneg _) (norm_paperFourier_le_l1Norm (f := u₁) ξ) 2
    unfold lowFreqF5
    rw [hsplit, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_pow, mul_pow]
    exact (mul_le_mul (exp_neg_two_mul_logWeight_mul_shifted_le ht.le ξ)
      (mul_le_mul hq_sq hu_sq (sq_nonneg _) (by positivity)) (by positivity)
      (by positivity)).trans_eq (by ring)
  · have h4 : -((n : ℝ) + (4 : ℕ)) / 2 = -((n : ℝ) + 4) / 2 := by norm_num
    rw [h4, show C₈ * (K₁ * t ^ 2 * l1Norm u₁ ^ 2) * t ^ (-((n : ℝ) + (8 : ℕ)) / 2) =
      K₁ * C₈ * l1Norm u₁ ^ 2 * (t ^ 2 * t ^ (-((n : ℝ) + (8 : ℕ)) / 2)) by ring, htpow]
    ring

private lemma lowFreq_F6_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ), Integrable u₀ → Integrable u₁ →
      ∀ t : ℝ, 0 < t →
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta}, ‖lowFreqF6 u₀ u₁ t ξ‖ ^ 2) ≤
        C * (l1Norm u₁ ^ 2 * t ^ (-(n : ℝ) / 2) * Real.exp (-(1 / (2 * kDelta ^ 2)) * t) +
          l1Norm u₀ ^ 2 * t ^ (-((n : ℝ) + 4) / 2) * Real.exp (-(1 / (2 * kDelta ^ 2)) * t)) := by
  obtain ⟨C₀, hC₀, hball0⟩ := exists_lowFreqBall_integral_le hn 0
  obtain ⟨C₄, hC₄, hball4⟩ := exists_lowFreqBall_integral_le hn 4
  set c₂ : ℝ := 1 / (2 * kDelta ^ 2)
  set K₁ : ℝ := 8 * kDelta ^ 2
  set K₂ : ℝ := 32 * kDelta ^ 4
  have hK₁ : 0 < K₁ := by have := kDelta_pos; positivity
  have hK₂ : 0 < K₂ := by have := kDelta_pos; positivity
  refine ⟨max (K₁ * C₀) (K₂ * C₄), by positivity, fun u₀ u₁ hu₀ hu₁ t ht ↦ ?_⟩
  have hstep := lowFreqBall_mono_add_le 0 4
    (A₁ := K₁ * Real.exp (-c₂ * t) * l1Norm u₁ ^ 2)
    (A₂ := K₂ * Real.exp (-c₂ * t) * l1Norm u₀ ^ 2) (by positivity) (by positivity)
    (continuousOn_lowFreqF6 hu₀ hu₁ t) (hball0 t ht) (hball4 t ht) fun ξ hξ ↦ ?_
  · have h0 : -((n : ℝ) + (0 : ℕ)) / 2 = -(n : ℝ) / 2 := by norm_num
    have h4 : -((n : ℝ) + (4 : ℕ)) / 2 = -((n : ℝ) + 4) / 2 := by norm_num
    rw [h0, h4] at hstep
    refine hstep.trans ?_
    rw [mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (le_max_left (K₁ * C₀) (K₂ * C₄)) (by positivity)).trans_eq'
        (by ring))
      ((mul_le_mul_of_nonneg_right (le_max_right (K₁ * C₀) (K₂ * C₄)) (by positivity)).trans_eq'
        (by ring))
  · have hlm := (lemma_charRoot_equivalences.2.1 ξ (le_trans hξ freqEta_lt_freqDelta.le)).2
    have hlm_sq : 1 / (4 * kDelta ^ 2) ≤ charLambdaMinus ξ ^ 2 := by
      have hneg : 1 / (2 * kDelta) ≤ -charLambdaMinus ξ := by rw [neg_div] at hlm; linarith
      have h1 := pow_le_pow_left₀ (by have := kDelta_pos; positivity) hneg 2
      rw [neg_sq] at h1
      linarith [show (1 / (2 * kDelta)) ^ 2 = 1 / (4 * kDelta ^ 2) by ring]
    have hexp_m : Real.exp (-t * shiftedLogWeight ξ * charLambdaMinus ξ ^ 2) ^ 2 ≤
        Real.exp (-c₂ * t) := by
      rw [sq, ← Real.exp_add]; apply Real.exp_le_exp.2
      have h1 := mul_le_mul (one_le_shiftedLogWeight ξ) hlm_sq
        (by have := kDelta_pos; positivity) (shiftedLogWeight_pos ξ).le
      have h2eq : c₂ = 2 * (1 / (4 * kDelta ^ 2)) := by dsimp only [c₂]; ring
      nlinarith
    have hnum_sq : ‖paperFourier u₁ ξ - (charLambdaPlus ξ : ℂ) * paperFourier u₀ ξ‖ ^ 2 ≤
        2 * l1Norm u₁ ^ 2 + 2 * (4 * kDelta ^ 2 * ‖ξ‖ ^ 4) * l1Norm u₀ ^ 2 := by
      have htri := norm_add_two_sq_le (paperFourier u₁ ξ)
        (-((charLambdaPlus ξ : ℂ) * paperFourier u₀ ξ))
      rw [← sub_eq_add_neg, norm_neg, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] at htri
      have hu1 := pow_le_pow_left₀ (norm_nonneg _) (norm_paperFourier_le_l1Norm (f := u₁) ξ) 2
      have hu0 := pow_le_pow_left₀ (norm_nonneg _) (norm_paperFourier_le_l1Norm (f := u₀) ξ) 2
      have hprod := mul_le_mul (charLambdaPlus_sq_le_of_le_freqEta hξ) hu0
        (sq_nonneg _) (by positivity)
      linarith
    have hden_sq : ‖((charLambdaMinus ξ - charLambdaPlus ξ : ℝ) : ℂ)‖ ^ 2 =
        (charLambdaPlus ξ - charLambdaMinus ξ) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    unfold lowFreqF6 lowFreqH2
    rw [norm_mul, norm_mul, norm_div, mul_pow, mul_pow, div_pow, hden_sq,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      div_eq_mul_inv, ← one_div]
    exact (mul_le_mul (exp_neg_two_mul_logWeight_mul_shifted_le ht.le ξ)
      (mul_le_mul (mul_le_mul hnum_sq (inv_charLambda_diff_sq_le hξ)
        (by positivity) (by positivity))
        hexp_m (sq_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq
      (by rw [pow_zero, mul_one]; dsimp only [K₁, K₂]; ring)

/-! ### Proposition 4.1 (``, `main.tex:1095-1101`) -/

private lemma integral_add_six {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ f₅ f₆ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ)
    (h₆ : Integrable f₆ μ) :
    (∫ x, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x) ∂μ) =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) +
        (∫ x, f₄ x ∂μ) + (∫ x, f₅ x ∂μ) + (∫ x, f₆ x ∂μ) := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  have h123 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) μ := h12.add h₃
  have h1234 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) μ := h123.add h₄
  have h12345 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) μ := h1234.add h₅
  rw [integral_add h12345 h₆, integral_add h1234 h₅, integral_add h123 h₄,
    integral_add h12 h₃, integral_add h₁ h₂]

private lemma integrableOn_norm_sq_lowFreqBall {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : ContinuousOn g {ξ | ‖ξ‖ ≤ freqEta}) :
    IntegrableOn (fun ξ ↦ ‖g ξ‖ ^ 2) {ξ | ‖ξ‖ ≤ freqEta} :=
  (hg.norm.pow 2).integrableOn_compact (isCompact_norm_le freqEta)

/-- **Proposition 4.1** (``, `main.tex:1095-1101`): low-frequency
asymptotic approximation of `plateSolution u₀ u₁ t` by `profilePhi1 u₀ u₁ t` on
`{ξ | ‖ξ‖ ≤ freqEta}` for `n ≥ 1` and `u₀, u₁ ∈ L²(ℝⁿ) ∩ L^{1,1}(ℝⁿ)`. -/
theorem proposition_lowFrequency {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∃ c₂ > 0, ∃ T₀ > 0,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        ∀ t ≥ T₀,
          (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta},
            ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ -
              profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
                (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) ≤
            C * (l1WeightedNorm 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 *
                  t ^ (-((n : ℝ) + 2) / 2) +
                l1WeightedNorm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 *
                  t ^ (-((n : ℝ) + 2) / 2) +
                l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 *
                  t ^ (-((n : ℝ) + 4) / 2) +
                l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 *
                  t ^ (-((n : ℝ) + 4) / 2) +
                l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 *
                  t ^ (-((n : ℝ) + 2) / 2) +
                l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 *
                  t ^ (-(n : ℝ) / 2) * Real.exp (-c₂ * t) +
                l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 *
                  t ^ (-((n : ℝ) + 4) / 2) * Real.exp (-c₂ * t)) := by
  obtain ⟨C₁₂, hC₁₂, hF₁₂⟩ := lowFreq_F1_F2_bound hn
  obtain ⟨C₃, hC₃, hF₃⟩ := lowFreq_F3_bound hn
  obtain ⟨C₄, hC₄, hF₄⟩ := lowFreq_F4_bound hn
  obtain ⟨C₅, hC₅, hF₅⟩ := lowFreq_F5_bound hn
  obtain ⟨C₆, hC₆, hF₆⟩ := lowFreq_F6_bound hn
  set c₂ : ℝ := 1 / (2 * kDelta ^ 2)
  have hc₂ : 0 < c₂ := by have := kDelta_pos; positivity
  set M : ℝ := max (max C₁₂ (C₃ + C₄)) (max C₅ C₆)
  have hM : 0 < M := lt_of_lt_of_le hC₁₂ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨6 * M, by positivity, c₂, hc₂, 1, zero_lt_one, fun u₀ u₁ hu₀ hu₁ t ht ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set f₀ : EuclideanSpace ℝ (Fin n) → ℂ := (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
  set f₁ : EuclideanSpace ℝ (Fin n) → ℂ := (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
  rw [setIntegral_congr_ae (measurableSet_norm_le freqEta) (by
    filter_upwards [coeFn_paperFourierLp_plateSolution u₀ u₁ t,
      coeFn_paperFourierLp_of_integrable hu₀.1,
      coeFn_paperFourierLp_of_integrable hu₁.1] with ξ hsol h0 h1 hξ
    rw [hsol, h0, h1, fourierSol_sub_profilePhi1_eq_sum_F hu₀.1 hu₁.1 t hξ])]
  have hc1 := continuousOn_lowFreqF1 hu₀.1 t
  have hc2 := continuousOn_lowFreqF2 hu₁.1 t
  have hc3 := continuousOn_lowFreqF3 hu₀.1 t
  have hc4 := continuousOn_lowFreqF4 hu₀.1 t
  have hc5 := continuousOn_lowFreqF5 hu₁.1 t
  have hc6 := continuousOn_lowFreqF6 hu₀.1 hu₁.1 t
  have hi1 := integrableOn_norm_sq_lowFreqBall hc1
  have hi2 := integrableOn_norm_sq_lowFreqBall hc2
  have hi3 := integrableOn_norm_sq_lowFreqBall hc3
  have hi4 := integrableOn_norm_sq_lowFreqBall hc4
  have hi5 := integrableOn_norm_sq_lowFreqBall hc5
  have hi6 := integrableOn_norm_sq_lowFreqBall hc6
  have hisum : IntegrableOn (fun ξ ↦
      ‖lowFreqF1 f₀ t ξ + lowFreqF2 f₁ t ξ + lowFreqF3 f₀ t ξ +
        lowFreqF4 f₀ t ξ + lowFreqF5 f₁ t ξ + lowFreqF6 f₀ f₁ t ξ‖ ^ 2) {ξ | ‖ξ‖ ≤ freqEta} :=
    integrableOn_norm_sq_lowFreqBall (((((hc1.add hc2).add hc3).add hc4).add hc5).add hc6)
  have hdom : IntegrableOn (fun ξ ↦
      6 * (‖lowFreqF1 f₀ t ξ‖ ^ 2 + ‖lowFreqF2 f₁ t ξ‖ ^ 2 + ‖lowFreqF3 f₀ t ξ‖ ^ 2 +
        ‖lowFreqF4 f₀ t ξ‖ ^ 2 + ‖lowFreqF5 f₁ t ξ‖ ^ 2 + ‖lowFreqF6 f₀ f₁ t ξ‖ ^ 2))
      {ξ | ‖ξ‖ ≤ freqEta} := (((((hi1.add hi2).add hi3).add hi4).add hi5).add hi6).const_mul 6
  have hstep1 := (setIntegral_mono_on hisum hdom (measurableSet_norm_le freqEta)
    fun ξ _ ↦ norm_add_six_sq_le _ _ _ _ _ _).trans_eq (by
      rw [integral_const_mul, integral_add_six hi1 hi2 hi3 hi4 hi5 hi6])
  have hb1 := hF₁₂ f₀ hu₀ t ht0
  have hb2 : (∫ ξ in {ξ | ‖ξ‖ ≤ freqEta}, ‖lowFreqF2 f₁ t ξ‖ ^ 2) ≤
      C₁₂ * l1WeightedNorm 1 f₁ ^ 2 * t ^ (-((n : ℝ) + 2) / 2) := hF₁₂ f₁ hu₁ t ht0
  have hb3 := hF₃ f₀ hu₀.1 t ht0
  have hb4 := hF₄ f₀ hu₀.1 t ht0
  have hb5 := hF₅ f₁ hu₁.1 t ht0
  have hb6 := hF₆ f₀ f₁ hu₀.1 hu₁.1 t ht0
  have h1 := mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _) : C₁₂ ≤ M)
    (show 0 ≤ l1WeightedNorm 1 f₀ ^ 2 * t ^ (-((n : ℝ) + 2) / 2) by positivity)
  have h2 := mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _) : C₁₂ ≤ M)
    (show 0 ≤ l1WeightedNorm 1 f₁ ^ 2 * t ^ (-((n : ℝ) + 2) / 2) by positivity)
  have h34 := mul_le_mul_of_nonneg_right
    (le_trans (le_max_right _ _) (le_max_left _ _) : C₃ + C₄ ≤ M)
    (show 0 ≤ l1Norm f₀ ^ 2 * t ^ (-((n : ℝ) + 4) / 2) by positivity)
  have h5 := mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _) : C₅ ≤ M)
    (show 0 ≤ l1Norm f₁ ^ 2 * t ^ (-((n : ℝ) + 4) / 2) by positivity)
  have h6 := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _) : C₆ ≤ M)
    (show 0 ≤ l1Norm f₁ ^ 2 * t ^ (-(n : ℝ) / 2) * Real.exp (-c₂ * t) +
      l1Norm f₀ ^ 2 * t ^ (-((n : ℝ) + 4) / 2) * Real.exp (-c₂ * t) by positivity)
  have hnn_extra : 0 ≤ M * (l1Norm f₁ ^ 2 * t ^ (-((n : ℝ) + 2) / 2)) := by positivity
  linarith

/-- Simplified large-time form of Proposition 4.1: for `n ≥ 1`, there exist `C > 0` and `T₀ > 0`
(depending only on `n`) such that on `{ξ | ‖ξ‖ ≤ freqEta}`, the squared `L²` approximation error is
bounded by `C * (‖u₀‖_{1,1}² + ‖u₁‖_{1,1}²) * t^{-(n+2)/2}` for all `t ≥ T₀`. -/
theorem proposition_lowFrequency_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∃ T₀ > 0,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        ∀ t ≥ T₀,
          (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta},
            ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ -
              profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
                (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) ≤
            C * (l1WeightedNorm 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
                l1WeightedNorm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2) *
              t ^ (-((n : ℝ) + 2) / 2) := by
  obtain ⟨C₀, hC₀, c₂, hc₂, T₀, hT₀, hprop⟩ := proposition_lowFrequency hn
  set Kexp : ℝ := 1 / (c₂ * Real.exp 1)
  refine ⟨C₀ * (3 + Kexp), by positivity, max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun u₀ u₁ hu₀ hu₁ t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  set f₀ : EuclideanSpace ℝ (Fin n) → ℂ := (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
  set f₁ : EuclideanSpace ℝ (Fin n) → ℂ := (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
  have h0_sq := pow_le_pow_left₀ (l1Norm_nonneg f₀) (l1Norm_le_l1WeightedNorm hu₀) 2
  have h1_sq := pow_le_pow_left₀ (l1Norm_nonneg f₁) (l1Norm_le_l1WeightedNorm hu₁) 2
  have ht_dec : t ^ (-((n : ℝ) + 4) / 2) ≤ t ^ (-((n : ℝ) + 2) / 2) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hexp_le1 : Real.exp (-c₂ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hexp_t : t * Real.exp (-c₂ * t) ≤ Kexp := by
    have h1 := rpow_mul_exp_neg_le zero_lt_one (mul_nonneg hc₂.le ht0.le)
    rw [Real.rpow_one, Real.rpow_one, show -(c₂ * t) = -c₂ * t by ring] at h1
    rw [show Kexp = 1 / (c₂ * Real.exp 1) from rfl, le_div_iff₀ (by positivity)]
    have h3 : (1 / Real.exp 1) * Real.exp 1 = 1 := one_div_mul_cancel (Real.exp_pos 1).ne'
    nlinarith [Real.exp_pos 1]
  have ht_exp : t ^ (-(n : ℝ) / 2) * Real.exp (-c₂ * t) ≤ Kexp * t ^ (-((n : ℝ) + 2) / 2) := by
    have hsplit : t ^ (-(n : ℝ) / 2) = t * t ^ (-((n : ℝ) + 2) / 2) := by
      conv_lhs => rw [show -(n : ℝ) / 2 = 1 + (-((n : ℝ) + 2) / 2) by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    rw [hsplit, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hexp_t (by positivity)
  have h1 := mul_le_mul h0_sq ht_dec (by positivity) (sq_nonneg _)
  have h2 := mul_le_mul h1_sq ht_dec (by positivity) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right h1_sq (show 0 ≤ t ^ (-((n : ℝ) + 2) / 2) by positivity)
  have h4 : l1Norm f₁ ^ 2 * t ^ (-(n : ℝ) / 2) * Real.exp (-c₂ * t) ≤
      Kexp * (l1WeightedNorm 1 f₁ ^ 2 * t ^ (-((n : ℝ) + 2) / 2)) := by
    rw [mul_assoc]; exact (mul_le_mul h1_sq ht_exp (by positivity) (sq_nonneg _)).trans_eq (by ring)
  have h5 : l1Norm f₀ ^ 2 * t ^ (-((n : ℝ) + 4) / 2) * Real.exp (-c₂ * t) ≤
      l1WeightedNorm 1 f₀ ^ 2 * t ^ (-((n : ℝ) + 2) / 2) :=
    ((mul_le_mul_of_nonneg_left hexp_le1 (by positivity)).trans_eq (mul_one _)).trans h1
  have h0_nn : 0 ≤ Kexp * (l1WeightedNorm 1 f₀ ^ 2 * t ^ (-((n : ℝ) + 2) / 2)) := by positivity
  exact (hprop u₀ u₁ hu₀ hu₁ t (le_trans (le_max_left _ _) ht)).trans
    ((mul_le_mul_of_nonneg_left (show _ ≤ (3 + Kexp) *
      (l1WeightedNorm 1 f₀ ^ 2 + l1WeightedNorm 1 f₁ ^ 2) * t ^ (-((n : ℝ) + 2) / 2) by nlinarith)
      hC₀.le).trans_eq (by ring))

/-! ### Repaired Lemma 4.2: low-middle frequency decay (`main.tex:1113-1164`) -/

/-- Exponential decay rate $C_\delta = \frac{1}{2(1 + \log(1 + \delta^2))} = \frac{1}{2 K_\delta}$
on the low-middle frequency zone $\eta \le |\xi| \le \delta$ (`main.tex:1135`). -/
def cDelta : ℝ := 1 / (2 * kDelta)

/-- `cDelta` is strictly positive. -/
theorem cDelta_pos : 0 < cDelta := div_pos one_pos (mul_pos two_pos kDelta_pos)

/-- `cDelta ≤ 1 / 2` since `1 ≤ kDelta`. -/
theorem cDelta_le_half : cDelta ≤ 1 / 2 := by
  unfold cDelta
  rw [div_le_div_iff₀ (mul_pos two_pos kDelta_pos) two_pos]
  linarith [one_le_kDelta]

private lemma cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
  linarith

private lemma sinh_mul_div_le_mul_exp' {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    Real.sinh (c * t) / c ≤ t * Real.exp (c * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have h1 := sinh_div_le_exp (mul_pos hc ht_pos)
    rw [show Real.sinh (c * t) / c = t * (Real.sinh (c * t) / (c * t)) by
      field_simp [hc.ne', ht_pos.ne']]
    exact mul_le_mul_of_nonneg_left h1 ht_pos.le

private lemma setIntegral_plateSolution_le_of_pointwise {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {t A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpw : ∀ (u₀hat u₁hat : ℂ) (ξ : EuclideanSpace ℝ (Fin n)), ξ ∈ S →
      ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 ≤ A * ‖u₀hat‖ ^ 2 + B * ‖u₁hat‖ ^ 2)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (∫ ξ in S, ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
      A * ‖paperFourierLp n u₀‖ ^ 2 + B * ‖paperFourierLp n u₁‖ ^ 2 := by
  have hint_sol : IntegrableOn (fun ξ ↦ ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) S :=
    (integrable_norm_sq_lp _).integrableOn
  have hint0 : Integrable (fun ξ ↦ A * ‖paperFourierLp n u₀ ξ‖ ^ 2) :=
    (integrable_norm_sq_lp _).const_mul A
  have hint1 : Integrable (fun ξ ↦ B * ‖paperFourierLp n u₁ ξ‖ ^ 2) :=
    (integrable_norm_sq_lp _).const_mul B
  have hint_dom : Integrable (fun ξ ↦
      A * ‖paperFourierLp n u₀ ξ‖ ^ 2 + B * ‖paperFourierLp n u₁ ξ‖ ^ 2) := hint0.add hint1
  have hae : ∀ᵐ ξ ∂(volume.restrict S),
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2 ≤
        A * ‖paperFourierLp n u₀ ξ‖ ^ 2 + B * ‖paperFourierLp n u₁ ξ‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae (coeFn_paperFourierLp_plateSolution u₀ u₁ t),
      ae_restrict_mem hS] with ξ hsol hξ
    rw [hsol]
    exact hpw _ _ ξ hξ
  calc
    (∫ ξ in S, ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2)
      ≤ ∫ ξ in S, (A * ‖paperFourierLp n u₀ ξ‖ ^ 2 + B * ‖paperFourierLp n u₁ ξ‖ ^ 2) :=
        integral_mono_ae hint_sol hint_dom.integrableOn hae
    _ ≤ ∫ ξ, (A * ‖paperFourierLp n u₀ ξ‖ ^ 2 + B * ‖paperFourierLp n u₁ ξ‖ ^ 2) :=
        setIntegral_le_integral hint_dom (Eventually.of_forall fun ξ ↦ by positivity)
    _ = A * ‖paperFourierLp n u₀‖ ^ 2 + B * ‖paperFourierLp n u₁‖ ^ 2 := by
        rw [integral_add hint0 hint1, integral_const_mul, integral_const_mul,
          integral_norm_sq_eq_norm_sq, integral_norm_sq_eq_norm_sq]

private lemma norm_sq_fourierSol_le_of_eq_freqDelta {n : ℕ} (u₀hat u₁hat : ℂ) {t r : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (heq : ‖ξ‖ = freqDelta)
    (hexp : Real.exp (-charA ξ * t) ^ 2 ≤ Real.exp (-r)) :
    ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 ≤
      3 * Real.exp (-r) * ‖u₀hat‖ ^ 2 +
        (3 / 4) * t ^ 2 * Real.exp (-r) * ‖u₀hat‖ ^ 2 +
        3 * t ^ 2 * Real.exp (-r) * ‖u₁hat‖ ^ 2 := by
  rw [fourierSol_eq_critFreq u₀hat u₁hat heq, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,
    show (((1 + charA ξ * t : ℝ) : ℂ) * u₀hat + (t : ℂ) * u₁hat) =
      u₀hat + ((charA ξ * t : ℝ) : ℂ) * u₀hat + (t : ℂ) * u₁hat by push_cast; ring]
  have htri := norm_add_three_sq_le u₀hat (((charA ξ * t : ℝ) : ℂ) * u₀hat) ((t : ℂ) * u₁hat)
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at htri
  have hA_sq : charA ξ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (charA_pos ξ).le (charA_le_half ξ) 2
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  have hmid : ‖u₀hat‖ ^ 2 + charA ξ ^ 2 * t ^ 2 * ‖u₀hat‖ ^ 2 + t ^ 2 * ‖u₁hat‖ ^ 2 ≤
      ‖u₀hat‖ ^ 2 + (1 / 4) * t ^ 2 * ‖u₀hat‖ ^ 2 + t ^ 2 * ‖u₁hat‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hA_sq (mul_nonneg (sq_nonneg t) (sq_nonneg ‖u₀hat‖))]
  linarith [mul_le_mul hexp (htri.trans (mul_le_mul_of_nonneg_left hmid (by norm_num)))
    (sq_nonneg _) (Real.exp_pos _).le]

/-- Pointwise low-middle frequency bound on `freqEta ≤ ‖ξ‖ ≤ freqDelta` for `t ≥ 0`
(handling both `‖ξ‖ < freqDelta` and the critical sphere `‖ξ‖ = freqDelta`). -/
theorem norm_sq_fourierSol_le_lowMid {n : ℕ} (u₀hat u₁hat : ℂ) {t : ℝ} (ht : 0 ≤ t)
    {ξ : EuclideanSpace ℝ (Fin n)} (hη : freqEta ≤ ‖ξ‖) (hδ : ‖ξ‖ ≤ freqDelta) :
    ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 ≤
      3 * Real.exp (-cDelta * t) * ‖u₀hat‖ ^ 2 +
        (3 / 4) * t ^ 2 * Real.exp (-cDelta * t) * ‖u₀hat‖ ^ 2 +
        3 * t ^ 2 * Real.exp (-cDelta * t) * ‖u₁hat‖ ^ 2 := by
  have hw_pos := shiftedLogWeight_pos ξ
  have hw_ge := one_le_shiftedLogWeight ξ
  have hw_le := shiftedLogWeight_le_kDelta hδ
  have hcDelta_le : cDelta ≤ 1 / (2 * shiftedLogWeight ξ) := by
    unfold cDelta; exact one_div_le_one_div_of_le (mul_pos two_pos hw_pos) (by linarith)
  rcases lt_or_eq_of_le hδ with hlt | heq
  · have hC_pos := charC_pos_of_lt_freqDelta hlt
    have hC_le := charC_le_quarter_div_of_freqEta_le hη
    have hexp_comb : Real.exp (-t / (2 * shiftedLogWeight ξ)) ^ 2 *
        Real.exp (charC ξ * t) ^ 2 ≤ Real.exp (-cDelta * t) := by
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2
      have h1 : 2 * charC ξ ≤ 1 / (2 * shiftedLogWeight ξ) := by
        linarith [show 2 * (1 / (4 * shiftedLogWeight ξ)) = 1 / (2 * shiftedLogWeight ξ) by ring]
      rw [show -t / (2 * shiftedLogWeight ξ) + -t / (2 * shiftedLogWeight ξ) +
        (charC ξ * t + charC ξ * t) =
        (-(1 / (2 * shiftedLogWeight ξ)) + (2 * charC ξ - 1 / (2 * shiftedLogWeight ξ))) * t by
          ring]
      nlinarith
    have hcosh_sq : Real.cosh (charC ξ * t) ^ 2 ≤ Real.exp (charC ξ * t) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_of_nonneg (mul_nonneg hC_pos.le ht)) 2
    have hsinh_nn : 0 ≤ Real.sinh (charC ξ * t) / charC ξ := div_nonneg (by
      rw [Real.sinh_eq]
      linarith [Real.exp_le_exp.2 (show -(charC ξ * t) ≤ charC ξ * t by nlinarith)]) hC_pos.le
    have hsinh_sq : (Real.sinh (charC ξ * t) / charC ξ) ^ 2 ≤
        t ^ 2 * Real.exp (charC ξ * t) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hsinh_nn (sinh_mul_div_le_mul_exp' hC_pos ht) 2
    have hinv_w : (1 / (2 * shiftedLogWeight ξ)) ^ 2 ≤ 1 / 4 := by
      have h1 : 1 / (2 * shiftedLogWeight ξ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (mul_pos two_pos hw_pos) two_pos]; linarith
      linarith [pow_le_pow_left₀ (by positivity) h1 2, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    have hsinh_w_sq : (Real.sinh (charC ξ * t) / (2 * shiftedLogWeight ξ * charC ξ)) ^ 2 ≤
        (1 / 4) * t ^ 2 * Real.exp (charC ξ * t) ^ 2 := by
      rw [show Real.sinh (charC ξ * t) / (2 * shiftedLogWeight ξ * charC ξ) =
        (1 / (2 * shiftedLogWeight ξ)) * (Real.sinh (charC ξ * t) / charC ξ) by ring, mul_pow]
      exact (mul_le_mul hinv_w hsinh_sq (sq_nonneg _) (by norm_num)).trans_eq (by ring)
    rw [fourierSol_eq_midFreq u₀hat u₁hat hlt, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have htri := norm_add_three_sq_le ((Real.cosh (charC ξ * t) : ℂ) * u₀hat)
      (((Real.sinh (charC ξ * t) / (2 * shiftedLogWeight ξ * charC ξ) : ℝ) : ℂ) * u₀hat)
      (((Real.sinh (charC ξ * t) / charC ξ : ℝ) : ℂ) * u₁hat)
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at htri
    set E := Real.exp (-t / (2 * shiftedLogWeight ξ)) ^ 2
    have hE_nn : 0 ≤ E := sq_nonneg _
    have ht1 := (mul_le_mul_of_nonneg_left hcosh_sq hE_nn).trans hexp_comb
    have ht2 : E * (Real.sinh (charC ξ * t) / (2 * shiftedLogWeight ξ * charC ξ)) ^ 2 ≤
        (1 / 4) * t ^ 2 * Real.exp (-cDelta * t) :=
      (mul_le_mul_of_nonneg_left hsinh_w_sq hE_nn).trans
        ((mul_le_mul_of_nonneg_left hexp_comb (by positivity)).trans_eq' (by ring))
    have ht3 : E * (Real.sinh (charC ξ * t) / charC ξ) ^ 2 ≤ t ^ 2 * Real.exp (-cDelta * t) :=
      (mul_le_mul_of_nonneg_left hsinh_sq hE_nn).trans
        ((mul_le_mul_of_nonneg_left hexp_comb (sq_nonneg t)).trans_eq' (by ring))
    linarith [mul_le_mul_of_nonneg_right ht1 (sq_nonneg ‖u₀hat‖),
      mul_le_mul_of_nonneg_right ht2 (sq_nonneg ‖u₀hat‖),
      mul_le_mul_of_nonneg_right ht3 (sq_nonneg ‖u₁hat‖),
      mul_le_mul_of_nonneg_left htri hE_nn]
  · refine (norm_sq_fourierSol_le_of_eq_freqDelta u₀hat u₁hat heq (r := cDelta * t) ?_).trans_eq
      (by rw [neg_mul])
    rw [sq, ← Real.exp_add]; apply Real.exp_le_exp.2
    have hA : cDelta ≤ charA ξ := hcDelta_le
    nlinarith [cDelta_pos]

/-- Fourier-side form of repaired **Lemma 4.2** (``,
`main.tex:1156-1164`): exponential decay on `{ξ | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ freqDelta}` for `t ≥ 0`. -/
theorem lemma_lowMidFrequency_decay_fourier {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ freqDelta},
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
      3 * Real.exp (-cDelta * t) * ‖paperFourierLp n u₀‖ ^ 2 +
        (3 / 4) * t ^ 2 * Real.exp (-cDelta * t) * ‖paperFourierLp n u₀‖ ^ 2 +
        3 * t ^ 2 * Real.exp (-cDelta * t) * ‖paperFourierLp n u₁‖ ^ 2 := by
  have h := setIntegral_plateSolution_le_of_pointwise (measurableSet_norm_Icc freqEta freqDelta)
    (t := t) (A := 3 * Real.exp (-cDelta * t) + (3 / 4) * t ^ 2 * Real.exp (-cDelta * t))
    (B := 3 * t ^ 2 * Real.exp (-cDelta * t)) (by positivity) (by positivity)
    (fun a b ξ hξ ↦ (norm_sq_fourierSol_le_lowMid a b ht hξ.1 hξ.2).trans_eq (by ring)) u₀ u₁
  linarith

/-- Repaired **Lemma 4.2** (``, `main.tex:1156-1164`): low-middle
frequency exponential decay in terms of the spatial `L²` norms `‖u₀‖` and `‖u₁‖`, restoring the
Cauchy--Schwarz factor `3` and the Plancherel factor `(2π)^n`. -/
theorem lemma_lowMidFrequency_decay {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ freqDelta},
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
      3 * (2 * Real.pi) ^ n * Real.exp (-cDelta * t) * ‖u₀‖ ^ 2 +
        (3 / 4) * (2 * Real.pi) ^ n * t ^ 2 * Real.exp (-cDelta * t) * ‖u₀‖ ^ 2 +
        3 * (2 * Real.pi) ^ n * t ^ 2 * Real.exp (-cDelta * t) * ‖u₁‖ ^ 2 := by
  have h := lemma_lowMidFrequency_decay_fourier u₀ u₁ ht
  rw [norm_paperFourierLp_sq u₀, norm_paperFourierLp_sq u₁] at h
  linarith

/-! ### Repaired high-middle decay `(4.14)` (`main.tex:1180-1191`) & combined middle zone -/

/-- Pointwise high-middle frequency bound on `freqDelta ≤ ‖ξ‖ ≤ √(e - 1)` for `t ≥ 0`
(handling both `freqDelta < ‖ξ‖` and the critical sphere `‖ξ‖ = freqDelta`). -/
theorem norm_sq_fourierSol_le_highMid {n : ℕ} (u₀hat u₁hat : ℂ) {t : ℝ} (ht : 0 ≤ t)
    {ξ : EuclideanSpace ℝ (Fin n)} (hδ : freqDelta ≤ ‖ξ‖)
    (hhi : ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)) :
    ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 ≤
      3 * Real.exp (-t / 2) * ‖u₀hat‖ ^ 2 +
        (3 / 4) * t ^ 2 * Real.exp (-t / 2) * ‖u₀hat‖ ^ 2 +
        3 * t ^ 2 * Real.exp (-t / 2) * ‖u₁hat‖ ^ 2 := by
  have hA_lo := quarter_le_charA_of_le_sqrt_exp_sub_one hhi
  have hexp_le : Real.exp (-charA ξ * t) ^ 2 ≤ Real.exp (-t / 2) := by
    rw [sq, ← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  have hA_sq : charA ξ ^ 2 ≤ 1 / 4 := by
    linarith [pow_le_pow_left₀ (charA_pos ξ).le (charA_le_half ξ) 2,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  rcases lt_or_eq_of_le hδ with hgt | heq
  · have hB_pos := charB_pos_of_freqDelta_lt hgt
    have hsin_div : |Real.sin (charB ξ * t) / charB ξ| ≤ t := by
      rw [abs_div, abs_of_pos hB_pos, div_le_iff₀ hB_pos]
      exact Real.abs_sin_le_abs.trans_eq
        (by rw [abs_of_nonneg (mul_nonneg hB_pos.le ht), mul_comm])
    have hsin_sq : (Real.sin (charB ξ * t) / charB ξ) ^ 2 ≤ t ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin_div 2
    have hcos_sq : Real.cos (charB ξ * t) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one (charB ξ * t)) 2
    rw [fourierSol_eq_highFreq u₀hat u₁hat hgt]
    have htri := norm_add_three_sq_le
      ((Real.exp (-charA ξ * t) : ℂ) * (Real.cos (charB ξ * t) : ℂ) * u₀hat)
      (((charA ξ / charB ξ : ℝ) : ℂ) * (Real.exp (-charA ξ * t) : ℂ) *
        (Real.sin (charB ξ * t) : ℂ) * u₀hat)
      (((1 / charB ξ : ℝ) : ℂ) * (Real.exp (-charA ξ * t) : ℂ) *
        (Real.sin (charB ξ * t) : ℂ) * u₁hat)
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at htri
    have ht1 : Real.exp (-charA ξ * t) ^ 2 * Real.cos (charB ξ * t) ^ 2 * ‖u₀hat‖ ^ 2 ≤
        Real.exp (-t / 2) * ‖u₀hat‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((mul_le_mul hexp_le hcos_sq (sq_nonneg _)
        (Real.exp_pos _).le).trans_eq (mul_one _)) (sq_nonneg _)
    have ht2 : (charA ξ / charB ξ) ^ 2 * Real.exp (-charA ξ * t) ^ 2 *
        Real.sin (charB ξ * t) ^ 2 * ‖u₀hat‖ ^ 2 ≤
        (1 / 4) * t ^ 2 * Real.exp (-t / 2) * ‖u₀hat‖ ^ 2 := by
      rw [show (charA ξ / charB ξ) ^ 2 * Real.exp (-charA ξ * t) ^ 2 *
        Real.sin (charB ξ * t) ^ 2 = charA ξ ^ 2 * (Real.sin (charB ξ * t) / charB ξ) ^ 2 *
        Real.exp (-charA ξ * t) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hA_sq hsin_sq (sq_nonneg _)
        (by norm_num)) hexp_le (sq_nonneg _) (by positivity)) (sq_nonneg _)
    have ht3 : (1 / charB ξ) ^ 2 * Real.exp (-charA ξ * t) ^ 2 *
        Real.sin (charB ξ * t) ^ 2 * ‖u₁hat‖ ^ 2 ≤ t ^ 2 * Real.exp (-t / 2) * ‖u₁hat‖ ^ 2 := by
      rw [show (1 / charB ξ) ^ 2 * Real.exp (-charA ξ * t) ^ 2 * Real.sin (charB ξ * t) ^ 2 =
        (Real.sin (charB ξ * t) / charB ξ) ^ 2 * Real.exp (-charA ξ * t) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hsin_sq hexp_le (sq_nonneg _) (sq_nonneg t)) (sq_nonneg _)
    linarith
  · exact (norm_sq_fourierSol_le_of_eq_freqDelta u₀hat u₁hat heq.symm (r := t / 2)
      (by rwa [← neg_div])).trans_eq (by rw [neg_div])

/-- Fourier-side form of repaired high-middle decay `(4.14)` (`main.tex:1190`). -/
theorem highMidFrequency_decay_fourier {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqDelta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
      3 * Real.exp (-t / 2) * ‖paperFourierLp n u₀‖ ^ 2 +
        (3 / 4) * t ^ 2 * Real.exp (-t / 2) * ‖paperFourierLp n u₀‖ ^ 2 +
        3 * t ^ 2 * Real.exp (-t / 2) * ‖paperFourierLp n u₁‖ ^ 2 := by
  have h := setIntegral_plateSolution_le_of_pointwise
    (measurableSet_norm_Icc freqDelta (Real.sqrt (Real.exp 1 - 1))) (t := t)
    (A := 3 * Real.exp (-t / 2) + (3 / 4) * t ^ 2 * Real.exp (-t / 2))
    (B := 3 * t ^ 2 * Real.exp (-t / 2)) (by positivity) (by positivity)
    (fun a b ξ hξ ↦ (norm_sq_fourierSol_le_highMid a b ht hξ.1 hξ.2).trans_eq (by ring)) u₀ u₁
  linarith

/-- Repaired high-middle frequency decay `(4.14)` (`main.tex:1190`) in terms of spatial `L²`
norms, restoring the Cauchy--Schwarz factor `3` and the Plancherel factor `(2π)^n`. -/
theorem highMidFrequency_decay {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqDelta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
      3 * (2 * Real.pi) ^ n * Real.exp (-t / 2) * ‖u₀‖ ^ 2 +
        (3 / 4) * (2 * Real.pi) ^ n * t ^ 2 * Real.exp (-t / 2) * ‖u₀‖ ^ 2 +
        3 * (2 * Real.pi) ^ n * t ^ 2 * Real.exp (-t / 2) * ‖u₁‖ ^ 2 := by
  have h := highMidFrequency_decay_fourier u₀ u₁ ht
  rw [norm_paperFourierLp_sq u₀, norm_paperFourierLp_sq u₁] at h
  linarith

/-- Combined middle-frequency exponential decay on `{ξ | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ √(e - 1)}`
with decay rate `cDelta = min cDelta (1 / 2)` for all `t ≥ 0`. -/
theorem midFrequency_decay {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
      3 * (1 + t ^ 2) * Real.exp (-cDelta * t) *
        (‖paperFourierLp n u₀‖ ^ 2 + ‖paperFourierLp n u₁‖ ^ 2) := by
  have h := setIntegral_plateSolution_le_of_pointwise
    (measurableSet_norm_Icc freqEta (Real.sqrt (Real.exp 1 - 1))) (t := t)
    (A := 3 * (1 + t ^ 2) * Real.exp (-cDelta * t))
    (B := 3 * (1 + t ^ 2) * Real.exp (-cDelta * t)) (by positivity) (by positivity)
    (fun a b ξ hξ ↦ ?_) u₀ u₁
  · linarith
  · have hnn0 : 0 ≤ t ^ 2 * Real.exp (-cDelta * t) * ‖a‖ ^ 2 := by positivity
    have hnn1 : 0 ≤ Real.exp (-cDelta * t) * ‖b‖ ^ 2 := by positivity
    rcases le_total ‖ξ‖ freqDelta with hle | hge
    · linarith [norm_sq_fourierSol_le_lowMid a b ht hξ.1 hle]
    · have hb := norm_sq_fourierSol_le_highMid a b ht hge hξ.2
      have hexp : Real.exp (-t / 2) ≤ Real.exp (-cDelta * t) :=
        Real.exp_le_exp.2 (by nlinarith [cDelta_le_half])
      have h1 := mul_le_mul_of_nonneg_right hexp (sq_nonneg ‖a‖)
      have h2 := mul_le_mul_of_nonneg_right hexp (mul_nonneg (sq_nonneg t) (sq_nonneg ‖a‖))
      have h3 := mul_le_mul_of_nonneg_right hexp (mul_nonneg (sq_nonneg t) (sq_nonneg ‖b‖))
      linarith

/-! ### Exponential tail of `φ₁` on `{ξ | freqEta ≤ ‖ξ‖}` (`main.tex:1422-1431`) -/

private lemma rpow_neg_le_mul_rpow_neg {a ν t : ℝ} (ha : 1 < a) (hν : 0 < ν) (ht : 0 < t) :
    a ^ (-t) ≤ (ν / (Real.log a * Real.exp 1)) ^ ν * t ^ (-ν) := by
  have hlog : 0 < Real.log a := Real.log_pos ha
  have h1 := rpow_mul_exp_neg_le hν (mul_nonneg hlog.le ht.le)
  rw [Real.mul_rpow hlog.le ht.le] at h1
  have hpow : a ^ (-t) = Real.exp (-(Real.log a * t)) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans ha)]; congr 1; ring
  have hdiv : (ν / (Real.log a * Real.exp 1)) ^ ν =
      (Real.log a) ^ (-ν) * (ν / Real.exp 1) ^ ν := by
    rw [show ν / (Real.log a * Real.exp 1) = (Real.log a)⁻¹ * (ν / Real.exp 1) by ring,
      Real.mul_rpow (inv_nonneg.2 hlog.le) (by positivity), Real.inv_rpow hlog.le,
      Real.rpow_neg hlog.le]
  rw [hpow, hdiv]
  refine le_of_mul_le_mul_left (h1.trans_eq ?_)
    (mul_pos (Real.rpow_pos_of_pos hlog ν) (Real.rpow_pos_of_pos ht ν))
  have ht_inv : t ^ (-ν) * t ^ ν = 1 := by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  have hlog_inv : (Real.log a) ^ (-ν) * (Real.log a) ^ ν = 1 := by
    rw [← Real.rpow_add hlog, neg_add_cancel, Real.rpow_zero]
  linear_combination (-(ν / Real.exp 1) ^ ν * (t ^ (-ν) * t ^ ν)) * hlog_inv -
    (ν / Real.exp 1) ^ ν * ht_inv

/-- Exponential tail estimate for `profilePhi1` on `{ξ | freqEta ≤ ‖ξ‖}` (`main.tex:1422-1431`):
for `n ≥ 1`, there exist `C > 0` and `T₀ > 1` (depending only on `n`) such that for all integrable
`u₀, u₁` and all `t ≥ T₀`,
`∫_{|ξ| ≥ η} ‖φ₁(t, ξ)‖² ≤ C * (‖u₀‖₁² + ‖u₁‖₁²) * ((1 + η²)^{-t} + 2^{-t} / (t - 1))`. -/
theorem profilePhi1_tail_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∃ T₀ > 1,
      ∀ (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ), Integrable u₀ → Integrable u₁ → ∀ t ≥ T₀,
        (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖},
          ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2) ≤
          C * (l1Norm u₀ ^ 2 + l1Norm u₁ ^ 2) *
            ((1 + freqEta ^ 2) ^ (-t) + (2 : ℝ) ^ (-t) / (t - 1)) := by
  obtain ⟨C_mid, hC_mid, hmid⟩ :=
    exists_midFreqIntegral_le ((n : ℝ) - 1) freqEta_pos freqEta_lt_one.le
  obtain ⟨_, _, C_hi, hC_hi, T_hi, hT_hi, hhi⟩ := exists_highFreqIntegral_asymp ((n : ℝ) - 1)
  have hω := MvPolynomial.sphereSurfaceArea_pos hn
  set T₀ : ℝ := max T_hi ((n : ℝ) / 2 + 1)
  have hT₀ : 1 < T₀ := lt_of_lt_of_le hT_hi (le_max_left _ _)
  refine ⟨2 * MvPolynomial.sphereSurfaceArea n * max C_mid C_hi, by positivity, T₀, hT₀,
    fun u₀ u₁ _ _ t ht ↦ ?_⟩
  have ht_hi : T_hi ≤ t := le_trans (le_max_left _ _) ht
  have ht_n : (n : ℝ) / 2 < t := by linarith [le_trans (le_max_right _ _) ht]
  have ht_n4 : (n : ℝ) / 4 < t := by linarith [show (0 : ℝ) ≤ (n : ℝ) / 4 by positivity]
  have ht0 : 0 ≤ t := by linarith [zero_lt_one.trans (lt_of_lt_of_le hT₀ ht)]
  have hmass_sq : ‖fourierMass u₀ + fourierMass u₁‖ ^ 2 ≤ 2 * (l1Norm u₀ ^ 2 + l1Norm u₁ ^ 2) := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_fourierMass_le_l1Norm u₀) 2,
      pow_le_pow_left₀ (norm_nonneg _) (norm_fourierMass_le_l1Norm u₁) 2,
      norm_add_two_sq_le (fourierMass u₀) (fourierMass u₁)]
  have hmono : (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖},
        ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2) ≤
      (2 * (l1Norm u₀ ^ 2 + l1Norm u₁ ^ 2)) *
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖}, (1 + ‖ξ‖ ^ 2) ^ (-2 * t) :=
    (setIntegral_mono_on (integrable_norm_sq_profilePhi1 hn u₀ u₁ ht_n4).integrableOn
      ((integrable_one_add_norm_sq_rpow_neg_two_mul hn ht_n4).const_mul _).integrableOn
      (measurableSet_norm_ge freqEta) fun ξ _ ↦ (norm_sq_profilePhi1_le u₀ u₁ ht0 ξ).trans
        (mul_le_mul_of_nonneg_right hmass_sq (by positivity))).trans_eq (integral_const_mul _ _)
  have hsplit : Set.Ici freqEta = Set.Icc freqEta 1 ∪ Set.Ioi (1 : ℝ) := by
    ext r; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    exact ⟨fun hr ↦ if h1 : r ≤ 1 then Or.inl ⟨hr, h1⟩ else Or.inr (lt_of_not_ge h1),
      fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ freqEta_lt_one.le.trans h.le)⟩
  have hdisj : Disjoint (Set.Icc freqEta 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hi_mid2 : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * (1 + r ^ 2) ^ (-2 * t))
      (Set.Icc freqEta 1) :=
    (integrableOn_midFreqIntegrand_Icc ((n : ℝ) - 1) freqEta_pos (2 * t)).congr_fun
      (fun r _ ↦ by dsimp only; rw [neg_mul, mul_comm]) measurableSet_Icc
  have hi_hi2 : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * (1 + r ^ 2) ^ (-2 * t))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_highFreqIntegrand_Ioi (p := (n : ℝ) - 1) (t := 2 * t) (by linarith)).congr_fun
      (fun r _ ↦ by dsimp only; rw [neg_mul, mul_comm]) measurableSet_Ioi
  have hmid_le : (∫ r in Set.Icc freqEta 1, r ^ ((n : ℝ) - 1) * (1 + r ^ 2) ^ (-2 * t)) ≤
      C_mid * (1 + freqEta ^ 2) ^ (-t) :=
    (setIntegral_mono_on hi_mid2
      (integrableOn_midFreqIntegrand_Icc ((n : ℝ) - 1) freqEta_pos t) measurableSet_Icc
      fun r hr ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith))
          (Real.rpow_nonneg (freqEta_pos.le.trans hr.1) _)).trans (hmid t ht0)
  have hhi_le : (∫ r in Set.Ioi (1 : ℝ), r ^ ((n : ℝ) - 1) * (1 + r ^ 2) ^ (-2 * t)) ≤
      C_hi * ((2 : ℝ) ^ (-t) / (t - 1)) := by
    have hstep := setIntegral_mono_on hi_hi2
      (integrableOn_highFreqIntegrand_Ioi (p := (n : ℝ) - 1) (t := t) (by linarith))
      measurableSet_Ioi fun r hr ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith))
          (Real.rpow_nonneg (zero_le_one.trans hr.le) _)
    rw [← highFreqIntegral_eq_integral_Ioi] at hstep
    exact hstep.trans (hhi t ht_hi).2
  have hrad_le : (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖},
        (1 + ‖ξ‖ ^ 2) ^ (-2 * t)) ≤
      MvPolynomial.sphereSurfaceArea n * max C_mid C_hi *
        ((1 + freqEta ^ 2) ^ (-t) + (2 : ℝ) ^ (-t) / (t - 1)) := by
    rw [setIntegral_radial_norm_ge_rpow hn freqEta_pos.le (fun r : ℝ ↦ (1 + r ^ 2) ^ (-2 * t)),
      hsplit, setIntegral_union hdisj measurableSet_Ioi hi_mid2 hi_hi2]
    have ht1 : 0 < t - 1 := sub_pos.2 (lt_of_lt_of_le hT₀ ht)
    have hsum := add_le_add
      (hmid_le.trans (mul_le_mul_of_nonneg_right (le_max_left C_mid C_hi) (by positivity)))
      (hhi_le.trans (mul_le_mul_of_nonneg_right (le_max_right C_mid C_hi) (by positivity)))
    rw [← mul_add] at hsum
    exact (mul_le_mul_of_nonneg_left hsum hω.le).trans_eq (by ring)
  exact hmono.trans ((mul_le_mul_of_nonneg_left hrad_le (by positivity)).trans_eq (by ring))

/-- Polynomial-decay corollary of `profilePhi1_tail_decay`: the exponential tail of `φ₁` on
`{ξ | freqEta ≤ ‖ξ‖}` is dominated by `C * (‖u₀‖₁² + ‖u₁‖₁²) * t^{-(n+2)/2}` for `t ≥ T₀`. -/
theorem profilePhi1_tail_decay_rpow {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∃ T₀ > 1,
      ∀ (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ), Integrable u₀ → Integrable u₁ → ∀ t ≥ T₀,
        (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖},
          ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2) ≤
          C * (l1Norm u₀ ^ 2 + l1Norm u₁ ^ 2) * t ^ (-((n : ℝ) + 2) / 2) := by
  obtain ⟨C₀, hC₀, T₀, hT₀, htail⟩ := profilePhi1_tail_decay hn
  set ν : ℝ := ((n : ℝ) + 2) / 2
  have hν : 0 < ν := by positivity
  have hη1 : 1 < 1 + freqEta ^ 2 := by nlinarith [freqEta_pos]
  have hlogη : 0 < Real.log (1 + freqEta ^ 2) := Real.log_pos hη1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K₁ : ℝ := (ν / (Real.log (1 + freqEta ^ 2) * Real.exp 1)) ^ ν
  set K₂ : ℝ := (ν / (Real.log 2 * Real.exp 1)) ^ ν
  refine ⟨C₀ * (K₁ + K₂), by positivity, max T₀ 2, lt_of_lt_of_le hT₀ (le_max_left _ _),
    fun u₀ u₁ hu₀ hu₁ t ht ↦ ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := by linarith
  have h1 : (1 + freqEta ^ 2) ^ (-t) ≤ K₁ * t ^ (-ν) := rpow_neg_le_mul_rpow_neg hη1 hν ht0
  have h2 : (2 : ℝ) ^ (-t) / (t - 1) ≤ K₂ * t ^ (-ν) :=
    (div_le_self (by positivity) (by linarith)).trans (rpow_neg_le_mul_rpow_neg one_lt_two hν ht0)
  rw [show -ν = -((n : ℝ) + 2) / 2 by dsimp only [ν]; ring] at h1 h2
  exact (htail u₀ u₁ hu₀ hu₁ t (le_trans (le_max_left _ _) ht)).trans
    ((mul_le_mul_of_nonneg_left (show (1 + freqEta ^ 2) ^ (-t) + (2 : ℝ) ^ (-t) / (t - 1) ≤
      (K₁ + K₂) * t ^ (-((n : ℝ) + 2) / 2) by linarith) (by positivity)).trans_eq (by ring))

end Papers.arxiv_2104_08468

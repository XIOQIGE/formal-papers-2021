module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Barletta, Alex Dytso, "Scalar Gaussian
   Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving
   Distribution", arXiv:2109.01566 (v1), https://arxiv.org/abs/2109.01566. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2109_01566.ComplexModulusBounds
public import Papers.arxiv_2109_01566.ZeroConcentration

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Main Support-Size Upper Bounds for the Scalar Gaussian Wiretap Channel

This module assembles the unconditional real and complex zero-finiteness theorems, the implicit
support-size upper bounds via Karlin's Oscillation Theorem and Rolle's inequality, the explicit
non-asymptotic and asymptotic $O(\log \mathsf{A})$ zero-count and support-size upper bounds via
Tijdeman's Number of Zeros Lemma, and the joint intended-domain non-vacuity verification on the
binary antipodal capacity-achieving distribution from Sections II and III of Barletta and Dytso,
*Scalar Gaussian Wiretap Channel: Properties of the Support Size of the
Secrecy-Capacity-Achieving Distribution* (`arXiv:2109.01566v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_01566.complexAuxFunctionH_ofReal_eq_auxFunctionH`: real-axis agreement
  $\breve{h}(y) = h(y)$ between the entire complex extension `complexAuxFunctionH` and the real
  Tweedie score-difference function `auxFunctionH`.
- `Papers.arxiv_2109_01566.modulusLowerLinear_zeroConcentrationRadius_eq`,
  `Papers.arxiv_2109_01566.threshold_lt_zeroConcentrationRadius`,
  `Papers.arxiv_2109_01566.le_zeroConcentrationRadius`,
  `Papers.arxiv_2109_01566.zeroConcentrationRadius_pos`: verification that the zero-concentration
  radius $R = \mathsf{A} d_1 + d_2$ strictly exceeds the Lemma 5 lower-bound threshold
  $\mathsf{A} \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$ and $\mathsf{A}$.
- `Papers.arxiv_2109_01566.finite_zeroSet_complexAuxFunctionH`,
  `Papers.arxiv_2109_01566.zeroCountOn_auxFunctionH_Icc_lt_top`,
  `Papers.arxiv_2109_01566.zeroCountOn_auxFunctionH_Icc_le_encard_complex_closedBall`,
  `Papers.arxiv_2109_01566.zeroCountOn_auxFunctionH_Icc_toNat_le_complex_closedBall`,
  `Papers.arxiv_2109_01566.lemma2_zero_concentration_unconditional`,
  `Papers.arxiv_2109_01566.theorem1_part1_implicit_support_upper_bound`,
  `Papers.arxiv_2109_01566.lemma_support_encard_le_zeroCountOn_auxFunctionH_add_one`:
  unconditional finiteness of the zeros of $\breve{h}$, $h$, $g + \kappa_1$, and
  $\mathsf{supp}(P_{X^\star})$, together with Lemma 2 and Theorem 1 Part 1.
- `Papers.arxiv_2109_01566.paperExplicitRho`, `Papers.arxiv_2109_01566.repairedExplicitRho`,
  `Papers.arxiv_2109_01566.paperBoundCoeffB2`, `Papers.arxiv_2109_01566.repairedBoundCoeffB2`,
  `Papers.arxiv_2109_01566.explicitBoundCoeffB3`,
  `Papers.arxiv_2109_01566.explicitBoundCoeffB4`,
  `Papers.arxiv_2109_01566.explicitBoundCoeffB5`,
  `Papers.arxiv_2109_01566.explicitBoundCoeffB6`,
  `Papers.arxiv_2109_01566.explicitBoundCoeffB7`: explicit coefficients $\rho, \tilde{\rho},
  b_2, \tilde{b}_2, b_3, b_4, b_5, b_6, b_7$ in the non-asymptotic zero-count bound.
- `Papers.arxiv_2109_01566.complex_closedBall_ncard_complexAuxFunctionH_le_inserting_R`,
  `Papers.arxiv_2109_01566.zeroCountOn_auxFunctionH_le_square_bound`,
  `Papers.arxiv_2109_01566.theorem1_part2_explicit_nonasymptotic_bound`,
  `Papers.arxiv_2109_01566.theorem1_part2_support_explicit_bound`,
  `Papers.arxiv_2109_01566.avgPowerSecrecyCapacityBound_le_log_div`,
  `Papers.arxiv_2109_01566.theorem1_part2_uniform_log_bound`,
  `Papers.arxiv_2109_01566.theorem1_part2_isBigO_bound`,
  `Papers.arxiv_2109_01566.theorem1_part2_support_isBigO_bound`: Tijdeman zero-count chain,
  explicit non-asymptotic bounds, uniform $\mathsf{A}$-independence of
  $C_s \le \log(\sigma_2 / \sigma_1)$, and asymptotic $O(\log \mathsf{A})$ bounds
  (Theorem 1 Part 2).
- `Papers.arxiv_2109_01566.posteriorMeanX_binaryAntipodalMeasure_eq`,
  `Papers.arxiv_2109_01566.theorem1_nonvacuity_binaryAntipodalMeasure`: intended-domain joint
  non-vacuity verification of Theorem 1 on `binaryAntipodalMeasure A`.

## Source correspondence

- `arxiv.tex`, Section II, Theorem 1 (`\label{thm:Main_Results}`, lines 306–320):
  `theorem1_part1_implicit_support_upper_bound`, `paperExplicitRho`, `repairedExplicitRho`,
  `theorem1_part2_explicit_nonasymptotic_bound`, `theorem1_part2_support_explicit_bound`,
  `theorem1_part2_uniform_log_bound`, `theorem1_part2_isBigO_bound`,
  `theorem1_part2_support_isBigO_bound`.
- `arxiv.tex`, Section III-A, Lemma 2 (`\label{Lem:boundedsupport}`,
  lines 332–354) and lines 420–435: `lemma2_zero_concentration_unconditional`.
- `arxiv.tex`, Section III-B, Unlabelled Lemma
  (`\label{eq:productfy1}`, lines 451–463):
  `lemma_support_encard_le_zeroCountOn_auxFunctionH_add_one`.
- `arxiv.tex`, Section III-B, lines 622–663:
  `zeroCountOn_auxFunctionH_Icc_le_encard_complex_closedBall`,
  `zeroCountOn_auxFunctionH_Icc_toNat_le_complex_closedBall`,
  `complex_closedBall_ncard_complexAuxFunctionH_le_inserting_R`,
  `zeroCountOn_auxFunctionH_le_square_bound`, `paperBoundCoeffB2`, `repairedBoundCoeffB2`,
  `explicitBoundCoeffB3`–`explicitBoundCoeffB7`, `paperBoundCoeffB2_eq`, `repairedBoundCoeffB2_eq`,
  `explicitBoundCoeffB6_eq`, `avgPowerSecrecyCapacityBound_le_log_div`.

## Formalization Notes

In `arxiv.tex`, Theorem 1 Part 2 (`\label{eq:Upper_Bound_Explicit}`,
lines 317–319) and eqs. (80)–(89) (lines 630–648) substitute the un-repaired exponential factor
$\exp(\mathsf{B}^2 / (2\sigma_1^2))$ from Lemma 4 at
$\mathsf{B} = (2\mathrm{e} + 1) R$, obtaining the leading quadratic coefficient
$\rho = b_1 = (2\mathrm{e} + 1)^2 d_1^2 + (d_1 + 1)^2$ and constant term
$b_2 = ((2\mathrm{e} + 1)^2 + 1) d_2^2 / \sigma_1^2$. Substituting the repaired Lemma 4 factor
$\exp(\mathsf{B}^2 / (2\sigma_1^2) + \mathsf{B}^2 / (2(\sigma_2^2 - \sigma_1^2))) =
\exp(\frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} \frac{\mathsf{B}^2}{2\sigma_1^2})$ from
`lemma4_sSup_modulus_upper_bound_repaired` yields the repaired leading coefficient
`repairedExplicitRho`
$$\tilde{\rho} = (2\mathrm{e} + 1)^2 \frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} d_1^2 +
  (d_1 + 1)^2$$
and repaired constant term `repairedBoundCoeffB2`
$$\tilde{b}_2 = \left((2\mathrm{e} + 1)^2 \frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} + 1\right)
  \frac{d_2^2}{\sigma_1^2},$$
preserving the $\tilde{\rho} \frac{\mathsf{A}^2}{\sigma_1^2} + O(\log \mathsf{A})$ asymptotic
scaling of Theorem 1 Part 2 (the paper abstract, line 218, also prints $\mathsf{A} / \sigma_1^2$
as a prose typo for the quadratic scaling $\mathsf{A}^2 / \sigma_1^2$ in eq.
`\label{eq:Upper_Bound_Explicit}`). Both the paper's coefficients (`paperExplicitRho`,
`paperBoundCoeffB2`) and the repaired coefficients (`repairedExplicitRho`,
`repairedBoundCoeffB2`) are defined below.
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set Asymptotics
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2109_01566

/-! ### 1. Real–Complex Bridge and Unconditional Zero-Set Finiteness -/

section RealComplexBridgeAndFiniteness

/-- On the real axis, the entire complex extension `complexAuxFunctionH P_X σ₁ σ₂` agrees with the
real auxiliary function `auxFunctionH P_X σ₁ σ₂` cast to $\mathbb{C}$ for any
amplitude-constrained input distribution $P_X$ and $0 < \sigma_1 < \sigma_2$. -/
theorem complexAuxFunctionH_ofReal_eq_auxFunctionH {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    complexAuxFunctionH P_X σ₁ σ₂ (y : ℂ) = (auxFunctionH P_X σ₁ σ₂ y : ℂ) := by
  rw [complexAuxFunctionH_ofReal P_X hσ₁ hσ₁₂ y, auxFunctionH_eq_tweedie_form hP hσ₁ hσ₁₂ y]

/-- Linear combination identity at
$B = R = \mathrm{zeroConcentrationRadius}\ \sigma_1\ \sigma_2\ A$:
$c_1 R - c_2 A = 2 \frac{\sigma_1}{\sigma_2} A + c_1 d_2$. -/
theorem modulusLowerLinear_zeroConcentrationRadius_eq {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (A : ℝ) :
    modulusLowerCoeffC1 σ₁ σ₂ * zeroConcentrationRadius σ₁ σ₂ A -
        modulusLowerCoeffC2 σ₁ σ₂ * A =
      2 * (σ₁ / σ₂) * A + modulusLowerCoeffC1 σ₁ σ₂ * radiusConstD2 σ₁ σ₂ A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hsub : σ₂ - σ₁ ≠ 0 := (sub_pos.mpr hσ₁₂).ne'
  rw [zeroConcentrationRadius_def, radiusCoeffD1_def, modulusLowerCoeffC1_def,
    modulusLowerCoeffC2_def]
  field_simp [hσ₂.ne', hsub]
  ring

/-- For $0 < \sigma_1 < \sigma_2$, the Lemma 5 radius threshold factor satisfies
$\frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2} < \frac{\sigma_2 + \sigma_1}{\sigma_2 -
\sigma_1} = d_1$. -/
private lemma threshold_factor_lt_radiusCoeffD1 {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    (σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2) < radiusCoeffD1 σ₁ σ₂ := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hsub : 0 < σ₂ - σ₁ := sub_pos.mpr hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 :=
    sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos hσ₁, abs_of_pos hσ₂]))
  have hpos : 0 < 2 * σ₁ * σ₂ * (σ₂ - σ₁) := by positivity
  have hid : (σ₂ + σ₁) * (σ₂ ^ 2 - σ₁ ^ 2) - (σ₂ ^ 2 + σ₁ ^ 2) * (σ₂ - σ₁) =
      2 * σ₁ * σ₂ * (σ₂ - σ₁) := by ring
  rw [radiusCoeffD1_def, div_lt_div_iff₀ hdiff hsub]
  linarith

/-- For $A \ge 0$ and $0 < \sigma_1 < \sigma_2$, the zero-concentration radius $R$ strictly exceeds
the Lemma 5 threshold $A \frac{\sigma_2^2 + \sigma_1^2}{\sigma_2^2 - \sigma_1^2}$. -/
theorem threshold_lt_zeroConcentrationRadius {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2)) < zeroConcentrationRadius σ₁ σ₂ A := by
  rw [zeroConcentrationRadius_def]
  have hfac : A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2)) ≤ A * radiusCoeffD1 σ₁ σ₂ :=
    mul_le_mul_of_nonneg_left (threshold_factor_lt_radiusCoeffD1 hσ₁ hσ₁₂).le hA
  have hd2 : 0 < radiusConstD2 σ₁ σ₂ A := radiusConstD2_pos hA hσ₁ hσ₁₂
  linarith

/-- For $A \ge 0$ and $0 < \sigma_1 < \sigma_2$, $A \le \mathrm{zeroConcentrationRadius}\ \sigma_1\
\sigma_2\ A$. -/
theorem le_zeroConcentrationRadius {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    A ≤ zeroConcentrationRadius σ₁ σ₂ A :=
  (lt_zeroConcentrationRadius hA hσ₁ hσ₁₂).le

/-- For $A \ge 0$ and $0 < \sigma_1 < \sigma_2$, $\mathrm{zeroConcentrationRadius}\ \sigma_1\
\sigma_2\ A$ is strictly positive. -/
theorem zeroConcentrationRadius_pos {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    0 < zeroConcentrationRadius σ₁ σ₂ A :=
  lt_of_le_of_lt hA (lt_zeroConcentrationRadius hA hσ₁ hσ₁₂)

/-- For any amplitude-constrained input distribution $P_X$, $0 < \sigma_1 < \sigma_2$, and any disk
radius $B \in \mathbb{R}$, the complex zero set of $\breve{h}$ on $\mathcal{D}_B = \{z \in
\mathbb{C} : |z| \le B\}$ is finite. -/
theorem finite_zeroSet_complexAuxFunctionH {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (B : ℝ) :
    {z ∈ Metric.closedBall (0 : ℂ) B | complexAuxFunctionH P_X σ₁ σ₂ z = 0}.Finite := by
  set R_big := max B (zeroConcentrationRadius σ₁ σ₂ A)
  have hB_le : B ≤ R_big := le_max_left _ _
  have hthresh_lt : A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2)) < R_big :=
    (threshold_lt_zeroConcentrationRadius hP.nonneg hσ₁ hσ₁₂).trans_le (le_max_right _ _)
  refine (Complex.finite_zeroSet_closedBall (z₀ := (0 : ℂ)) (R := R_big) (U := Set.univ)
    (Set.subset_univ _) isPreconnected_univ
    ((analyticOnNhd_complexAuxFunctionH hP hσ₁ hσ₁₂).mono (Set.subset_univ _)) ?_).subset ?_
  · obtain ⟨z, _, hnz⟩ := exists_complexAuxFunctionH_ne_zero_on_closedBall hP hσ₁ hσ₁₂ hthresh_lt
    exact ⟨z, Set.mem_univ z, hnz⟩
  · intro z hz
    exact ⟨Metric.closedBall_subset_closedBall hB_le hz.1, hz.2⟩

/-- For any amplitude-constrained input distribution $P_X$, $0 < \sigma_1 < \sigma_2$, and any
compact interval $[a, b] \subseteq \mathbb{R}$, the real zero count of $h = \sigma_1^2 f_{Y_1} g'$
on $[a, b]$ is finite (`< ⊤`). -/
theorem zeroCountOn_auxFunctionH_Icc_lt_top {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (a b : ℝ) :
    Real.zeroCountOn (Set.Icc a b) (auxFunctionH P_X σ₁ σ₂) < ⊤ := by
  set B := max |a| |b|
  have hlt : Real.zeroCountOn (Set.Icc (-B) B) (auxFunctionH P_X σ₁ σ₂) < ⊤ :=
    (zeroCountOn_Icc_lt_top_and_toNat_le_complex_closedBall
      (fun y _ ↦ complexAuxFunctionH_ofReal_eq_auxFunctionH hP hσ₁ hσ₁₂ y)
      (finite_zeroSet_complexAuxFunctionH hP hσ₁ hσ₁₂ B)).1
  have ha_le : -B ≤ a := by
    have h1 : -a ≤ |a| := neg_le_abs a
    have h2 : |a| ≤ B := le_max_left |a| |b|
    linarith
  have hb_le : b ≤ B := (le_abs_self b).trans (le_max_right |a| |b|)
  have hsub : Set.Icc a b ⊆ Set.Icc (-B) B := fun y hy ↦ ⟨ha_le.trans hy.1, hy.2.trans hb_le⟩
  exact (Real.zeroCountOn_mono hsub _).trans_lt hlt

/-- Extended real-to-complex zero-count bound (`ℕ∞` form):
$\mathrm{N}([-B, B], h) \le \mathrm{N}(\mathcal{D}_B, \breve{h})$ for any amplitude-constrained
input distribution $P_X$, $0 < \sigma_1 < \sigma_2$, and $B \in \mathbb{R}$. -/
theorem zeroCountOn_auxFunctionH_Icc_le_encard_complex_closedBall
    {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (B : ℝ) :
    Real.zeroCountOn (Set.Icc (-B) B) (auxFunctionH P_X σ₁ σ₂) ≤
      {z ∈ Metric.closedBall (0 : ℂ) B | complexAuxFunctionH P_X σ₁ σ₂ z = 0}.encard :=
  zeroCountOn_Icc_le_encard_complex_closedBall
    (fun y _ ↦ complexAuxFunctionH_ofReal_eq_auxFunctionH hP hσ₁ hσ₁₂ y)

/-- Real-to-complex zero-count bound (`< ⊤` + `toNat` form):
$\mathrm{N}([-B, B], h) < \infty$ and $\mathrm{N}([-B, B], h) \le \mathrm{N}(\mathcal{D}_B,
\breve{h})$ for any amplitude-constrained input distribution $P_X$, $0 < \sigma_1 < \sigma_2$, and
$B \in \mathbb{R}$. -/
theorem zeroCountOn_auxFunctionH_Icc_toNat_le_complex_closedBall
    {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (B : ℝ) :
    Real.zeroCountOn (Set.Icc (-B) B) (auxFunctionH P_X σ₁ σ₂) < ⊤ ∧
      (Real.zeroCountOn (Set.Icc (-B) B) (auxFunctionH P_X σ₁ σ₂)).toNat ≤
        {z ∈ Metric.closedBall (0 : ℂ) B | complexAuxFunctionH P_X σ₁ σ₂ z = 0}.ncard :=
  zeroCountOn_Icc_lt_top_and_toNat_le_complex_closedBall
    (fun y _ ↦ complexAuxFunctionH_ofReal_eq_auxFunctionH hP hσ₁ hσ₁₂ y)
    (finite_zeroSet_complexAuxFunctionH hP hσ₁ hσ₁₂ B)

/-- Unconditional finiteness (`< ⊤`) of `Real.zeroCountOn` of $g(\cdot) + \kappa_1$ on $[-R, R]$
for any amplitude-constrained input distribution $P_X$ and $0 < \sigma_1 < \sigma_2$. -/
theorem zeroCountOn_auxFunctionG_add_kktThresholdKappa1_Icc_lt_top
    {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Real.zeroCountOn
      (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
      (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) < ⊤ := by
  have hlt := zeroCountOn_auxFunctionH_Icc_lt_top hP hσ₁ hσ₁₂
    (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A)
  exact (zeroCountOn_auxFunctionG_le_auxFunctionH_add_one hP hσ₁ hσ₁₂).trans_lt
    (lt_top_iff_ne_top.mpr (by simp [hlt.ne]))

/-- Unconditional finiteness (`< ⊤`) of `Real.zeroCountOn` of $g(\cdot) + \kappa_1$ on $\mathbb{R}$
for any amplitude-constrained input distribution $P_X$ and $0 < \sigma_1 < \sigma_2$. -/
theorem zeroCountOn_auxFunctionG_add_kktThresholdKappa1_univ_lt_top
    {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Real.zeroCountOn Set.univ
      (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) < ⊤ := by
  rw [zeroCountOn_auxFunctionG_add_kktThresholdKappa1_univ_eq_Icc hP hσ₁ hσ₁₂]
  exact zeroCountOn_auxFunctionG_add_kktThresholdKappa1_Icc_lt_top hP hσ₁ hσ₁₂

/-- **Lemma 2 (Unconditional Zero Concentration and Average-Power Secrecy-Capacity Bound)**:
for any amplitude-constrained input distribution $P_X$ ($|X| \le A$) and $0 < \sigma_1 < \sigma_2$,
the secrecy capacity satisfies $C_s \le \bar{C}_s$, the real zero count of $g(\cdot) + \kappa_1$ on
$\mathbb{R}$ is finite and concentrated in $[-R, R]$ with
$\mathrm{N}(\mathbb{R}, g + \kappa_1) = \mathrm{N}([-R, R], g + \kappa_1) < \infty$ where
$R = A d_1 + d_2$, and $d_2 \le \bar{d}_2$. -/
theorem lemma2_zero_concentration_unconditional {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    secrecyCapacity σ₁ σ₂ A ≤ avgPowerSecrecyCapacityBound σ₁ σ₂ A ∧
      Real.zeroCountOn Set.univ
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) < ⊤ ∧
      Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) < ⊤ ∧
      Real.zeroCountOn Set.univ
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) =
      Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) ∧
      radiusConstD2 σ₁ σ₂ A ≤ radiusConstD2Bar σ₁ σ₂ A :=
  ⟨secrecyCapacity_le_avgPowerSecrecyCapacityBound hP.nonneg hσ₁ hσ₁₂.le,
    zeroCountOn_auxFunctionG_add_kktThresholdKappa1_univ_lt_top hP hσ₁ hσ₁₂,
    zeroCountOn_auxFunctionG_add_kktThresholdKappa1_Icc_lt_top hP hσ₁ hσ₁₂,
    zeroCountOn_auxFunctionG_add_kktThresholdKappa1_univ_eq_Icc hP hσ₁ hσ₁₂,
    radiusConstD2_le_radiusConstD2Bar hP.nonneg hσ₁ hσ₁₂⟩

/-- **Theorem 1 Part 1 (Implicit Support-Size Upper Bound)**:
for any secrecy-capacity-achieving input distribution $P_{X^\star}$ with amplitude constraint
$A > 0$ and noise parameters $0 < \sigma_1 < \sigma_2$, the topological support
$\mathsf{supp}(P_{X^\star})$ and the zero set of $g(\cdot) + \kappa_1$ on $[-R, R]$ are both finite
and satisfy
$$|\mathsf{supp}(P_{X^\star})| \le \mathrm{N}([-R, R], g(\cdot) + \kappa_1) < \infty.$$ -/
theorem theorem1_part1_implicit_support_upper_bound {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hA : 0 < A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    P_X.support.Finite ∧
      Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) < ⊤ ∧
      P_X.support.encard ≤
        Real.zeroCountOn
          (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
          (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) := by
  set R := zeroConcentrationRadius σ₁ σ₂ A
  have hfin_c :
      {z ∈ Metric.closedBall (0 : ℂ) R | complexAuxFunctionH P_X σ₁ σ₂ z = 0}.Finite := by
    refine Complex.finite_zeroSet_closedBall (z₀ := (0 : ℂ)) (R := R) (U := Set.univ)
      (Set.subset_univ _) isPreconnected_univ
      ((analyticOnNhd_complexAuxFunctionH hP.1 hσ₁ hσ₁₂).mono (Set.subset_univ _)) ?_
    obtain ⟨z, _, hnz⟩ := exists_complexAuxFunctionH_ne_zero_on_closedBall hP.1 hσ₁ hσ₁₂
      (threshold_lt_zeroConcentrationRadius hA.le hσ₁ hσ₁₂)
    exact ⟨z, Set.mem_univ z, hnz⟩
  have hlt_h : Real.zeroCountOn (Set.Icc (-R) R) (auxFunctionH P_X σ₁ σ₂) < ⊤ :=
    (zeroCountOn_Icc_lt_top_and_toNat_le_complex_closedBall
      (fun y _ ↦ complexAuxFunctionH_ofReal_eq_auxFunctionH hP.1 hσ₁ hσ₁₂ y) hfin_c).1
  have hlt : Real.zeroCountOn (Set.Icc (-R) R)
      (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) < ⊤ :=
    (zeroCountOn_auxFunctionG_le_auxFunctionH_add_one hP.1 hσ₁ hσ₁₂).trans_lt
      (lt_top_iff_ne_top.mpr (by simpa [R] using hlt_h.ne))
  have hle := support_encard_le_zeroCountOn_auxFunctionG_add_kktThresholdKappa1 hP hσ₁ hσ₁₂
  exact ⟨Set.encard_lt_top_iff.mp (hle.trans_lt hlt), hlt, hle⟩

/-- **Unlabelled Lemma (Support-Size Upper Bound via Auxiliary Function $h$)**:
for any secrecy-capacity-achieving input distribution $P_{X^\star}$ with amplitude constraint
$A > 0$ and noise parameters $0 < \sigma_1 < \sigma_2$, the topological support
$\mathsf{supp}(P_{X^\star})$ and the zero set of $h = \sigma_1^2 f_{Y_1} g'$ on $[-R, R]$ are both
finite and satisfy
$$|\mathsf{supp}(P_{X^\star})| \le \mathrm{N}([-R, R], h(\cdot)) + 1 < \infty.$$ -/
theorem lemma_support_encard_le_zeroCountOn_auxFunctionH_add_one
    {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hA : 0 < A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    P_X.support.Finite ∧
      Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (auxFunctionH P_X σ₁ σ₂) < ⊤ ∧
      P_X.support.encard ≤
        Real.zeroCountOn
          (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
          (auxFunctionH P_X σ₁ σ₂) + 1 := by
  obtain ⟨hsupp_fin, _, hsupp_le⟩ := theorem1_part1_implicit_support_upper_bound hP hA hσ₁ hσ₁₂
  have hlt_h := zeroCountOn_auxFunctionH_Icc_lt_top hP.1 hσ₁ hσ₁₂
    (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A)
  exact ⟨hsupp_fin, hlt_h, hsupp_le.trans
    (zeroCountOn_auxFunctionG_le_auxFunctionH_add_one hP.1 hσ₁ hσ₁₂)⟩

end RealComplexBridgeAndFiniteness

/-! ### 2. Explicit Non-Asymptotic and Asymptotic Zero-Count Bounds (Theorem 1 Part 2) -/

section ExplicitZeroCountBounds

/-- The paper's stated leading quadratic coefficient
$\rho = b_1 = (2\mathrm{e} + 1)^2 \left(\frac{\sigma_2 + \sigma_1}{\sigma_2 - \sigma_1}\right)^2 +
\left(\frac{\sigma_2 + \sigma_1}{\sigma_2 - \sigma_1} + 1\right)^2$. -/
@[expose] noncomputable def paperExplicitRho (σ₁ σ₂ : ℝ) : ℝ :=
  (2 * Real.exp 1 + 1) ^ 2 * ((σ₂ + σ₁) / (σ₂ - σ₁)) ^ 2 + ((σ₂ + σ₁) / (σ₂ - σ₁) + 1) ^ 2

/-- Definitional unfolding of `paperExplicitRho`. -/
lemma paperExplicitRho_def (σ₁ σ₂ : ℝ) :
    paperExplicitRho σ₁ σ₂ =
      (2 * Real.exp 1 + 1) ^ 2 * ((σ₂ + σ₁) / (σ₂ - σ₁)) ^ 2 +
        ((σ₂ + σ₁) / (σ₂ - σ₁) + 1) ^ 2 := rfl

/-- Expression of `paperExplicitRho` in terms of `radiusCoeffD1`. -/
lemma paperExplicitRho_eq_radiusCoeffD1 (σ₁ σ₂ : ℝ) :
    paperExplicitRho σ₁ σ₂ =
      (2 * Real.exp 1 + 1) ^ 2 * (radiusCoeffD1 σ₁ σ₂) ^ 2 + (radiusCoeffD1 σ₁ σ₂ + 1) ^ 2 := rfl

/-- Repaired leading quadratic coefficient
$\tilde{\rho} = \tilde{b}_1 = (2\mathrm{e} + 1)^2 \frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} d_1^2 +
(d_1 + 1)^2$ accounting for the repaired Lemma 4 exponential factor
$\exp\left(\frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} \frac{B^2}{2\sigma_1^2}\right)$. -/
@[expose] noncomputable def repairedExplicitRho (σ₁ σ₂ : ℝ) : ℝ :=
  (2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) * (radiusCoeffD1 σ₁ σ₂) ^ 2 +
    (radiusCoeffD1 σ₁ σ₂ + 1) ^ 2

/-- Definitional unfolding of `repairedExplicitRho`. -/
lemma repairedExplicitRho_def (σ₁ σ₂ : ℝ) :
    repairedExplicitRho σ₁ σ₂ =
      (2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) * (radiusCoeffD1 σ₁ σ₂) ^ 2 +
        (radiusCoeffD1 σ₁ σ₂ + 1) ^ 2 := rfl

/-- The paper's stated constant term $b_2 = \frac{((2\mathrm{e} + 1)^2 + 1) d_2^2}{\sigma_1^2}$. -/
@[expose] noncomputable def paperBoundCoeffB2 (σ₁ σ₂ A : ℝ) : ℝ :=
  ((2 * Real.exp 1 + 1) ^ 2 + 1) * (radiusConstD2 σ₁ σ₂ A) ^ 2 / σ₁ ^ 2

/-- Definitional unfolding of `paperBoundCoeffB2`. -/
lemma paperBoundCoeffB2_def (σ₁ σ₂ A : ℝ) :
    paperBoundCoeffB2 σ₁ σ₂ A =
      ((2 * Real.exp 1 + 1) ^ 2 + 1) * (radiusConstD2 σ₁ σ₂ A) ^ 2 / σ₁ ^ 2 := rfl

/-- Repaired constant term $\tilde{b}_2 = \left((2\mathrm{e} + 1)^2 \frac{\sigma_2^2}{\sigma_2^2 -
\sigma_1^2} + 1\right) \frac{d_2^2}{\sigma_1^2}$. -/
@[expose] noncomputable def repairedBoundCoeffB2 (σ₁ σ₂ A : ℝ) : ℝ :=
  ((2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) + 1) *
    (radiusConstD2 σ₁ σ₂ A) ^ 2 / σ₁ ^ 2

/-- Definitional unfolding of `repairedBoundCoeffB2`. -/
lemma repairedBoundCoeffB2_def (σ₁ σ₂ A : ℝ) :
    repairedBoundCoeffB2 σ₁ σ₂ A =
      ((2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) + 1) *
        (radiusConstD2 σ₁ σ₂ A) ^ 2 / σ₁ ^ 2 := rfl

/-- Quadratic numerator coefficient $b_3 = 2 (2\mathrm{e} + 1)^2 a_1 d_1^2$ inside the logarithmic
term of the explicit zero-count bound. -/
@[expose] noncomputable def explicitBoundCoeffB3 (σ₁ σ₂ : ℝ) : ℝ :=
  2 * (2 * Real.exp 1 + 1) ^ 2 * modulusUpperCoeffA1 σ₁ σ₂ * (radiusCoeffD1 σ₁ σ₂) ^ 2

/-- Definitional unfolding of `explicitBoundCoeffB3`. -/
lemma explicitBoundCoeffB3_def (σ₁ σ₂ : ℝ) :
    explicitBoundCoeffB3 σ₁ σ₂ =
      2 * (2 * Real.exp 1 + 1) ^ 2 * modulusUpperCoeffA1 σ₁ σ₂ * (radiusCoeffD1 σ₁ σ₂) ^ 2 := rfl

/-- Linear numerator coefficient $b_4 = (2\mathrm{e} + 1) d_1 a_2$ inside the logarithmic term of
the explicit zero-count bound. -/
@[expose] noncomputable def explicitBoundCoeffB4 (σ₁ σ₂ : ℝ) : ℝ :=
  (2 * Real.exp 1 + 1) * radiusCoeffD1 σ₁ σ₂ * modulusUpperCoeffA2 σ₁ σ₂

/-- Definitional unfolding of `explicitBoundCoeffB4`. -/
lemma explicitBoundCoeffB4_def (σ₁ σ₂ : ℝ) :
    explicitBoundCoeffB4 σ₁ σ₂ =
      (2 * Real.exp 1 + 1) * radiusCoeffD1 σ₁ σ₂ * modulusUpperCoeffA2 σ₁ σ₂ := rfl

/-- Constant numerator term $b_5 = 2 (2\mathrm{e} + 1)^2 a_1 d_2^2 + (2\mathrm{e} + 1) a_2 d_2 +
a_3$ inside the logarithmic term of the explicit zero-count bound. -/
@[expose] noncomputable def explicitBoundCoeffB5 (σ₁ σ₂ A : ℝ) : ℝ :=
  2 * (2 * Real.exp 1 + 1) ^ 2 * modulusUpperCoeffA1 σ₁ σ₂ * (radiusConstD2 σ₁ σ₂ A) ^ 2 +
    (2 * Real.exp 1 + 1) * modulusUpperCoeffA2 σ₁ σ₂ * radiusConstD2 σ₁ σ₂ A +
    modulusUpperCoeffA3 σ₁ σ₂

/-- Definitional unfolding of `explicitBoundCoeffB5`. -/
lemma explicitBoundCoeffB5_def (σ₁ σ₂ A : ℝ) :
    explicitBoundCoeffB5 σ₁ σ₂ A =
      2 * (2 * Real.exp 1 + 1) ^ 2 * modulusUpperCoeffA1 σ₁ σ₂ * (radiusConstD2 σ₁ σ₂ A) ^ 2 +
        (2 * Real.exp 1 + 1) * modulusUpperCoeffA2 σ₁ σ₂ * radiusConstD2 σ₁ σ₂ A +
        modulusUpperCoeffA3 σ₁ σ₂ := rfl

/-- Linear denominator coefficient $b_6 = 2 \frac{\sigma_1}{\sigma_2}$ inside the logarithmic term
of the explicit zero-count bound. -/
@[expose] noncomputable def explicitBoundCoeffB6 (σ₁ σ₂ : ℝ) : ℝ :=
  2 * (σ₁ / σ₂)

/-- Definitional unfolding of `explicitBoundCoeffB6`. -/
lemma explicitBoundCoeffB6_def (σ₁ σ₂ : ℝ) :
    explicitBoundCoeffB6 σ₁ σ₂ = 2 * (σ₁ / σ₂) := rfl

/-- Constant denominator term $b_7 = c_1 d_2$ inside the logarithmic term of the explicit
zero-count bound. -/
@[expose] noncomputable def explicitBoundCoeffB7 (σ₁ σ₂ A : ℝ) : ℝ :=
  modulusLowerCoeffC1 σ₁ σ₂ * radiusConstD2 σ₁ σ₂ A

/-- Definitional unfolding of `explicitBoundCoeffB7`. -/
lemma explicitBoundCoeffB7_def (σ₁ σ₂ A : ℝ) :
    explicitBoundCoeffB7 σ₁ σ₂ A = modulusLowerCoeffC1 σ₁ σ₂ * radiusConstD2 σ₁ σ₂ A := rfl

/-- Algebraic simplification of $d_2^2 / \sigma_1^2$:
$\frac{d_2^2}{\sigma_1^2} = 1 + 2 \frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} C_s(\sigma_1, \sigma_2,
A)$ for $A \ge 0$ and $0 < \sigma_1 < \sigma_2$. -/
theorem radiusConstD2_sq_div_sq_eq {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    (radiusConstD2 σ₁ σ₂ A) ^ 2 / σ₁ ^ 2 =
      1 + 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) * secrecyCapacity σ₁ σ₂ A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hinv : 0 < 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2 := one_div_sq_sub_one_div_sq_pos hσ₁ hσ₁₂
  have hCs : 0 ≤ secrecyCapacity σ₁ σ₂ A := secrecyCapacity_nonneg hA hσ₁ hσ₁₂.le
  rw [radiusConstD2_def, Real.sq_sqrt (by positivity)]
  field_simp [hσ₁.ne', hσ₂.ne', hdiff.ne', hinv.ne']

/-- Simplified secrecy-capacity expression for `paperBoundCoeffB2`:
$b_2 = ((2\mathrm{e} + 1)^2 + 1) \left(1 + 2 \frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} C_s\right)$.
-/
theorem paperBoundCoeffB2_eq {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    paperBoundCoeffB2 σ₁ σ₂ A =
      ((2 * Real.exp 1 + 1) ^ 2 + 1) *
        (1 + 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) * secrecyCapacity σ₁ σ₂ A) := by
  rw [paperBoundCoeffB2_def, mul_div_assoc, radiusConstD2_sq_div_sq_eq hA hσ₁ hσ₁₂]

/-- Simplified secrecy-capacity expression for `repairedBoundCoeffB2`:
$\tilde{b}_2 = \left((2\mathrm{e} + 1)^2 \frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} + 1\right)
\left(1 + 2 \frac{\sigma_2^2}{\sigma_2^2 - \sigma_1^2} C_s\right)$. -/
theorem repairedBoundCoeffB2_eq {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    repairedBoundCoeffB2 σ₁ σ₂ A =
      ((2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) + 1) *
        (1 + 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) * secrecyCapacity σ₁ σ₂ A) := by
  rw [repairedBoundCoeffB2_def, mul_div_assoc, radiusConstD2_sq_div_sq_eq hA hσ₁ hσ₁₂]

/-- Algebraic identity $c_1 d_1 - c_2 = 2 \frac{\sigma_1}{\sigma_2} = b_6$ for
$0 < \sigma_1 < \sigma_2$. -/
theorem explicitBoundCoeffB6_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    modulusLowerCoeffC1 σ₁ σ₂ * radiusCoeffD1 σ₁ σ₂ - modulusLowerCoeffC2 σ₁ σ₂ =
      explicitBoundCoeffB6 σ₁ σ₂ := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hsub : σ₂ - σ₁ ≠ 0 := (sub_pos.mpr hσ₁₂).ne'
  rw [modulusLowerCoeffC1_def, radiusCoeffD1_def, modulusLowerCoeffC2_def, explicitBoundCoeffB6_def]
  field_simp [hσ₂.ne', hsub]
  ring

/-- Complex disk zero-count upper bound obtained by applying Tijdeman's Number of Zeros Lemma with
$s = \mathrm{e}$, $t = 1$, and $R = \mathrm{zeroConcentrationRadius}\ \sigma_1\ \sigma_2\ A$,
together with the repaired Lemma 4 upper bound on $\mathcal{D}_{(2\mathrm{e}+1)R}$ and the Lemma 5
lower bound on $\mathcal{D}_R$. -/
theorem complex_closedBall_ncard_complexAuxFunctionH_le_inserting_R
    {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    let R := zeroConcentrationRadius σ₁ σ₂ A
    ({z ∈ Metric.closedBall (0 : ℂ) R |
        complexAuxFunctionH P_X σ₁ σ₂ z = 0}.ncard : ℝ) ≤
      (2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) * R ^ 2 / (2 * σ₁ ^ 2) +
        (R + A) ^ 2 / (2 * σ₁ ^ 2) +
        Real.log
          ((modulusUpperCoeffA1 σ₁ σ₂ * (2 * Real.exp 1 + 1) ^ 2 * R ^ 2 +
              modulusUpperCoeffA2 σ₁ σ₂ * (2 * Real.exp 1 + 1) * R +
              modulusUpperCoeffA3 σ₁ σ₂) /
            (modulusLowerCoeffC1 σ₁ σ₂ * R - modulusLowerCoeffC2 σ₁ σ₂ * A)) := by
  intro R
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hA : 0 ≤ A := hP.nonneg
  have hR_pos : 0 < R := zeroConcentrationRadius_pos hA hσ₁ hσ₁₂
  have hAR : A ≤ R := le_zeroConcentrationRadius hA hσ₁ hσ₁₂
  have hthresh : A * ((σ₂ ^ 2 + σ₁ ^ 2) / (σ₂ ^ 2 - σ₁ ^ 2)) < R :=
    threshold_lt_zeroConcentrationRadius hA hσ₁ hσ₁₂
  set s := Real.exp 1
  set t : ℝ := 1
  have hs : 1 < s := Real.one_lt_exp_iff.mpr zero_lt_one
  have ht : 0 < t := zero_lt_one
  have hst_eq : (s * t + s + t) * R = (2 * Real.exp 1 + 1) * R := by dsimp [s, t]; ring
  have htR_eq : t * R = R := one_mul R
  set B_big := (2 * Real.exp 1 + 1) * R
  have h2e1_gt : 1 < 2 * Real.exp 1 + 1 := by linarith [Real.exp_pos 1]
  have hAB_big : A ≤ B_big := hAR.trans (le_mul_of_one_le_left hR_pos.le h2e1_gt.le)
  have h_tij := (Complex.tijdeman_zeroSet_ncard_le (z₀ := (0 : ℂ)) hR_pos hs ht
    (f := complexAuxFunctionH P_X σ₁ σ₂)
    ((analyticOnNhd_complexAuxFunctionH hP hσ₁ hσ₁₂).mono (Set.subset_univ _))
    (by
      rw [htR_eq]
      exact exists_complexAuxFunctionH_ne_zero_on_closedBall hP hσ₁ hσ₁₂ hthresh)).2
  rw [show Real.log s = 1 from Real.log_exp 1, div_one, one_mul, hst_eq, htR_eq] at h_tij
  set M_sup := sSup ((fun z ↦ ‖complexAuxFunctionH P_X σ₁ σ₂ z‖) '' Metric.closedBall 0 B_big)
  set m_sup := sSup ((fun z ↦ ‖complexAuxFunctionH P_X σ₁ σ₂ z‖) '' Metric.closedBall 0 R)
  set C_norm := (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹
  have hC_pos : 0 < C_norm := by dsimp [C_norm]; positivity
  set P_upper := modulusUpperCoeffA1 σ₁ σ₂ * B_big ^ 2 +
    modulusUpperCoeffA2 σ₁ σ₂ * B_big + modulusUpperCoeffA3 σ₁ σ₂
  set L_lower := modulusLowerCoeffC1 σ₁ σ₂ * R - modulusLowerCoeffC2 σ₁ σ₂ * A
  have hL_pos : 0 < L_lower := modulusLowerLinear_pos hσ₁ hσ₁₂ hthresh
  have hP_pos : 0 < P_upper := by
    have ha1 := modulusUpperCoeffA1_pos hσ₁ hσ₁₂
    have ha2 := zero_lt_two.trans (two_lt_modulusUpperCoeffA2 hσ₁ hσ₁₂)
    have ha3 := modulusUpperCoeffA3_pos hσ₁ hσ₁₂
    dsimp [P_upper]; positivity
  set E_upper := B_big ^ 2 / (2 * σ₁ ^ 2) + B_big ^ 2 / (2 * (σ₂ ^ 2 - σ₁ ^ 2))
  set E_lower := -(R + A) ^ 2 / (2 * σ₁ ^ 2)
  have hM_le : M_sup ≤ C_norm * Real.exp E_upper * P_upper :=
    lemma4_sSup_modulus_upper_bound_repaired hP hσ₁ hσ₁₂ hAB_big
  have hm_ge : L_lower * (C_norm * Real.exp E_lower) ≤ m_sup :=
    lemma5_modulus_lower_bound hP hσ₁ hσ₁₂ hthresh.le
  have hm_pos : 0 < L_lower * (C_norm * Real.exp E_lower) := by positivity
  have hm_sup_pos : 0 < m_sup := hm_pos.trans_le hm_ge
  have hM_sup_pos : 0 < M_sup := by
    have hcont : ContinuousOn (fun z ↦ ‖complexAuxFunctionH P_X σ₁ σ₂ z‖)
        (Metric.closedBall (0 : ℂ) B_big) :=
      (differentiable_complexAuxFunctionH hP hσ₁ hσ₁₂).continuous.norm.continuousOn
    have hbdd : BddAbove
        ((fun z ↦ ‖complexAuxFunctionH P_X σ₁ σ₂ z‖) '' Metric.closedBall (0 : ℂ) B_big) :=
      ((isCompact_closedBall (0 : ℂ) B_big).image_of_continuousOn hcont).bddAbove
    have hR_le_big : R ≤ B_big := le_mul_of_one_le_left hR_pos.le h2e1_gt.le
    have hm_le_M : m_sup ≤ M_sup := csSup_le_csSup hbdd
      ⟨‖complexAuxFunctionH P_X σ₁ σ₂ 0‖, ⟨0, Metric.mem_closedBall_self hR_pos.le, rfl⟩⟩
      (Set.image_mono (Metric.closedBall_subset_closedBall hR_le_big))
    exact hm_sup_pos.trans_le hm_le_M
  have hlog_M : Real.log M_sup ≤ Real.log (C_norm * Real.exp E_upper * P_upper) :=
    Real.log_le_log hM_sup_pos hM_le
  have hlog_m : Real.log (L_lower * (C_norm * Real.exp E_lower)) ≤ Real.log m_sup :=
    Real.log_le_log hm_pos hm_ge
  have hE_upper_eq : E_upper =
      (2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) * R ^ 2 / (2 * σ₁ ^ 2) := by
    dsimp [E_upper, B_big]
    field_simp [hσ₁.ne', hdiff.ne']
    ring
  have hP_upper_eq : P_upper =
      modulusUpperCoeffA1 σ₁ σ₂ * (2 * Real.exp 1 + 1) ^ 2 * R ^ 2 +
        modulusUpperCoeffA2 σ₁ σ₂ * (2 * Real.exp 1 + 1) * R +
        modulusUpperCoeffA3 σ₁ σ₂ := by
    dsimp [P_upper, B_big]; ring
  have hlog_diff :
      Real.log (C_norm * Real.exp E_upper * P_upper) -
          Real.log (L_lower * (C_norm * Real.exp E_lower)) =
        E_upper - E_lower + Real.log (P_upper / L_lower) := by
    rw [Real.log_mul (mul_pos hC_pos (Real.exp_pos E_upper)).ne' hP_pos.ne',
      Real.log_mul hC_pos.ne' (Real.exp_pos E_upper).ne',
      Real.log_mul hL_pos.ne' (mul_pos hC_pos (Real.exp_pos E_lower)).ne',
      Real.log_mul hC_pos.ne' (Real.exp_pos E_lower).ne',
      Real.log_exp, Real.log_exp, Real.log_div hP_pos.ne' hL_pos.ne']
    ring
  refine h_tij.trans ((sub_le_sub hlog_M hlog_m).trans_eq ?_)
  rw [hlog_diff, hE_upper_eq, hP_upper_eq]
  dsimp [E_lower, L_lower]
  ring

/-- Non-asymptotic upper bound on $\mathrm{N}([-R, R], h)$ in terms of the explicit coefficients
$\tilde{\rho}, \tilde{b}_2, b_3, b_4, b_5, b_6, b_7$ obtained via $(u + v)^2 \le 2(u^2 + v^2)$. -/
theorem zeroCountOn_auxFunctionH_le_square_bound {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (auxFunctionH P_X σ₁ σ₂) < ⊤ ∧
      ((Real.zeroCountOn
          (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
          (auxFunctionH P_X σ₁ σ₂)).toNat : ℝ) ≤
        repairedExplicitRho σ₁ σ₂ * (A ^ 2 / σ₁ ^ 2) +
          repairedBoundCoeffB2 σ₁ σ₂ A +
          Real.log
            ((explicitBoundCoeffB3 σ₁ σ₂ * A ^ 2 + explicitBoundCoeffB4 σ₁ σ₂ * A +
                explicitBoundCoeffB5 σ₁ σ₂ A) /
              (explicitBoundCoeffB6 σ₁ σ₂ * A + explicitBoundCoeffB7 σ₁ σ₂ A)) := by
  set R := zeroConcentrationRadius σ₁ σ₂ A
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hA : 0 ≤ A := hP.nonneg
  obtain ⟨hlt_h, htoNat_le⟩ :=
    zeroCountOn_auxFunctionH_Icc_toNat_le_complex_closedBall hP hσ₁ hσ₁₂ R
  refine ⟨hlt_h, ?_⟩
  have h_ext : ((Real.zeroCountOn (Set.Icc (-R) R) (auxFunctionH P_X σ₁ σ₂)).toNat : ℝ) ≤
      ({z ∈ Metric.closedBall (0 : ℂ) R |
          complexAuxFunctionH P_X σ₁ σ₂ z = 0}.ncard : ℝ) :=
    Nat.cast_le.mpr htoNat_le
  refine h_ext.trans ((complex_closedBall_ncard_complexAuxFunctionH_le_inserting_R
    hP hσ₁ hσ₁₂).trans ?_)
  set d₁ := radiusCoeffD1 σ₁ σ₂
  set d₂ := radiusConstD2 σ₁ σ₂ A
  have hR_eq : R = A * d₁ + d₂ := rfl
  have hR_sq : R ^ 2 ≤ 2 * (d₁ ^ 2 * A ^ 2 + d₂ ^ 2) := by
    rw [hR_eq]; nlinarith [sq_nonneg (d₁ * A - d₂)]
  have hRA_sq : (R + A) ^ 2 ≤ 2 * ((d₁ + 1) ^ 2 * A ^ 2 + d₂ ^ 2) := by
    rw [hR_eq]; nlinarith [sq_nonneg ((d₁ + 1) * A - d₂)]
  have h_quad_le :
      (2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) * R ^ 2 / (2 * σ₁ ^ 2) +
          (R + A) ^ 2 / (2 * σ₁ ^ 2) ≤
        repairedExplicitRho σ₁ σ₂ * (A ^ 2 / σ₁ ^ 2) + repairedBoundCoeffB2 σ₁ σ₂ A := by
    have hcoeff_pos : 0 ≤ (2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) := by positivity
    have h1 : (2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) * R ^ 2 / (2 * σ₁ ^ 2) ≤
        (2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) *
          (2 * (d₁ ^ 2 * A ^ 2 + d₂ ^ 2)) / (2 * σ₁ ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR_sq hcoeff_pos) (by positivity)
    have h2 : (R + A) ^ 2 / (2 * σ₁ ^ 2) ≤
        2 * ((d₁ + 1) ^ 2 * A ^ 2 + d₂ ^ 2) / (2 * σ₁ ^ 2) :=
      div_le_div_of_nonneg_right hRA_sq (by positivity)
    refine (add_le_add h1 h2).trans_eq ?_
    rw [repairedExplicitRho_def, repairedBoundCoeffB2_def]
    dsimp [d₁, d₂]
    field_simp [hσ₁.ne']
    ring
  have h_denom_eq : modulusLowerCoeffC1 σ₁ σ₂ * R - modulusLowerCoeffC2 σ₁ σ₂ * A =
      explicitBoundCoeffB6 σ₁ σ₂ * A + explicitBoundCoeffB7 σ₁ σ₂ A := by
    rw [modulusLowerLinear_zeroConcentrationRadius_eq hσ₁ hσ₁₂ A,
      explicitBoundCoeffB6_def, explicitBoundCoeffB7_def]
  have h_denom_pos : 0 < modulusLowerCoeffC1 σ₁ σ₂ * R - modulusLowerCoeffC2 σ₁ σ₂ * A :=
    modulusLowerLinear_pos hσ₁ hσ₁₂ (threshold_lt_zeroConcentrationRadius hA hσ₁ hσ₁₂)
  have ha1 : 0 < modulusUpperCoeffA1 σ₁ σ₂ := modulusUpperCoeffA1_pos hσ₁ hσ₁₂
  have ha2 : 0 < modulusUpperCoeffA2 σ₁ σ₂ :=
    zero_lt_two.trans (two_lt_modulusUpperCoeffA2 hσ₁ hσ₁₂)
  have ha3 : 0 < modulusUpperCoeffA3 σ₁ σ₂ := modulusUpperCoeffA3_pos hσ₁ hσ₁₂
  have hR_pos : 0 < R := zeroConcentrationRadius_pos hA hσ₁ hσ₁₂
  have h_num_pos : 0 < modulusUpperCoeffA1 σ₁ σ₂ * (2 * Real.exp 1 + 1) ^ 2 * R ^ 2 +
      modulusUpperCoeffA2 σ₁ σ₂ * (2 * Real.exp 1 + 1) * R +
      modulusUpperCoeffA3 σ₁ σ₂ := by positivity
  have h_num_le : modulusUpperCoeffA1 σ₁ σ₂ * (2 * Real.exp 1 + 1) ^ 2 * R ^ 2 +
        modulusUpperCoeffA2 σ₁ σ₂ * (2 * Real.exp 1 + 1) * R +
        modulusUpperCoeffA3 σ₁ σ₂ ≤
      explicitBoundCoeffB3 σ₁ σ₂ * A ^ 2 + explicitBoundCoeffB4 σ₁ σ₂ * A +
        explicitBoundCoeffB5 σ₁ σ₂ A := by
    have h1 : modulusUpperCoeffA1 σ₁ σ₂ * (2 * Real.exp 1 + 1) ^ 2 * R ^ 2 ≤
        modulusUpperCoeffA1 σ₁ σ₂ * (2 * Real.exp 1 + 1) ^ 2 *
          (2 * (d₁ ^ 2 * A ^ 2 + d₂ ^ 2)) :=
      mul_le_mul_of_nonneg_left hR_sq (by positivity)
    have h2 : modulusUpperCoeffA1 σ₁ σ₂ * (2 * Real.exp 1 + 1) ^ 2 *
          (2 * (d₁ ^ 2 * A ^ 2 + d₂ ^ 2)) +
        modulusUpperCoeffA2 σ₁ σ₂ * (2 * Real.exp 1 + 1) * R +
        modulusUpperCoeffA3 σ₁ σ₂ =
      explicitBoundCoeffB3 σ₁ σ₂ * A ^ 2 + explicitBoundCoeffB4 σ₁ σ₂ * A +
        explicitBoundCoeffB5 σ₁ σ₂ A := by
      rw [hR_eq, explicitBoundCoeffB3_def, explicitBoundCoeffB4_def, explicitBoundCoeffB5_def]
      dsimp [d₁, d₂]; ring
    linarith
  have h_log_le : Real.log
        ((modulusUpperCoeffA1 σ₁ σ₂ * (2 * Real.exp 1 + 1) ^ 2 * R ^ 2 +
            modulusUpperCoeffA2 σ₁ σ₂ * (2 * Real.exp 1 + 1) * R +
            modulusUpperCoeffA3 σ₁ σ₂) /
          (modulusLowerCoeffC1 σ₁ σ₂ * R - modulusLowerCoeffC2 σ₁ σ₂ * A)) ≤
      Real.log
        ((explicitBoundCoeffB3 σ₁ σ₂ * A ^ 2 + explicitBoundCoeffB4 σ₁ σ₂ * A +
            explicitBoundCoeffB5 σ₁ σ₂ A) /
          (explicitBoundCoeffB6 σ₁ σ₂ * A + explicitBoundCoeffB7 σ₁ σ₂ A)) := by
    rw [← h_denom_eq]
    exact Real.log_le_log (div_pos h_num_pos h_denom_pos)
      (div_le_div_of_nonneg_right h_num_le h_denom_pos.le)
  linarith

/-- **Theorem 1 Part 2 (Explicit Non-Asymptotic Zero-Count Upper Bound)**:
for any amplitude-constrained input distribution $P_X$ ($|X| \le A$) and $0 < \sigma_1 < \sigma_2$,
$$\mathrm{N}([-R, R], g(\cdot) + \kappa_1) \le
  \tilde{\rho} \frac{A^2}{\sigma_1^2} + \tilde{b}_2 +
  \log \frac{b_3 A^2 + b_4 A + b_5}{b_6 A + b_7} + 1.$$ -/
theorem theorem1_part2_explicit_nonasymptotic_bound {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) < ⊤ ∧
      ((Real.zeroCountOn
          (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
          (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A)).toNat : ℝ) ≤
        repairedExplicitRho σ₁ σ₂ * (A ^ 2 / σ₁ ^ 2) +
          repairedBoundCoeffB2 σ₁ σ₂ A +
          Real.log
            ((explicitBoundCoeffB3 σ₁ σ₂ * A ^ 2 + explicitBoundCoeffB4 σ₁ σ₂ * A +
                explicitBoundCoeffB5 σ₁ σ₂ A) /
              (explicitBoundCoeffB6 σ₁ σ₂ * A + explicitBoundCoeffB7 σ₁ σ₂ A)) + 1 := by
  obtain ⟨hlt_h, hsq_h⟩ := zeroCountOn_auxFunctionH_le_square_bound hP hσ₁ hσ₁₂
  have h_rolle_enat := zeroCountOn_auxFunctionG_le_auxFunctionH_add_one hP hσ₁ hσ₁₂
  have hlt_g :
      Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) < ⊤ :=
    h_rolle_enat.trans_lt (lt_top_iff_ne_top.mpr (by simp [hlt_h.ne]))
  refine ⟨hlt_g, ?_⟩
  have h_rolle_nat :
      (Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A)).toNat ≤
      (Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (auxFunctionH P_X σ₁ σ₂)).toNat + 1 := by
    rw [← ENat.natCast_toNat hlt_h.ne] at h_rolle_enat
    exact ENat.toNat_le_of_le_natCast (by simpa [Nat.cast_add, Nat.cast_one] using h_rolle_enat)
  have h_rolle :
      ((Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A)).toNat : ℝ) ≤
      ((Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (auxFunctionH P_X σ₁ σ₂)).toNat : ℝ) + 1 := by
    exact_mod_cast h_rolle_nat
  linarith

/-- **Theorem 1 Part 2 (Explicit Non-Asymptotic Support-Size Upper Bound)**:
for any secrecy-capacity-achieving input distribution $P_{X^\star}$ with amplitude constraint
$A > 0$ and noise parameters $0 < \sigma_1 < \sigma_2$, $\mathsf{supp}(P_{X^\star})$ is finite
and satisfies
$$|\mathsf{supp}(P_{X^\star})| \le
  \tilde{\rho} \frac{A^2}{\sigma_1^2} + \tilde{b}_2 +
  \log \frac{b_3 A^2 + b_4 A + b_5}{b_6 A + b_7} + 1.$$ -/
theorem theorem1_part2_support_explicit_bound {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) (hA : 0 < A) (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ < σ₂) :
    P_X.support.Finite ∧
      (P_X.support.ncard : ℝ) ≤
        repairedExplicitRho σ₁ σ₂ * (A ^ 2 / σ₁ ^ 2) +
          repairedBoundCoeffB2 σ₁ σ₂ A +
          Real.log
            ((explicitBoundCoeffB3 σ₁ σ₂ * A ^ 2 + explicitBoundCoeffB4 σ₁ σ₂ * A +
                explicitBoundCoeffB5 σ₁ σ₂ A) /
              (explicitBoundCoeffB6 σ₁ σ₂ * A + explicitBoundCoeffB7 σ₁ σ₂ A)) + 1 := by
  obtain ⟨hfin, hlt, hle⟩ := theorem1_part1_implicit_support_upper_bound hP hA hσ₁ hσ₁₂
  have h_ncard_le : P_X.support.ncard ≤
      (Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A)).toNat := by
    rw [← hfin.cast_ncard_eq, ← ENat.natCast_toNat hlt.ne] at hle
    exact Nat.cast_le.mp hle
  refine ⟨hfin, (Nat.cast_le.mpr h_ncard_le).trans ?_⟩
  exact (theorem1_part2_explicit_nonasymptotic_bound hP.1 hσ₁ hσ₁₂).2

/-- Uniform $A$-independent upper bound $\bar{C}_s(\sigma_1, \sigma_2, A) \le \log(\sigma_2 /
\sigma_1)$ for $0 < \sigma_1 < \sigma_2$ and all $A \in \mathbb{R}$. -/
theorem avgPowerSecrecyCapacityBound_le_log_div {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (A : ℝ) :
    avgPowerSecrecyCapacityBound σ₁ σ₂ A ≤ Real.log (σ₂ / σ₁) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have h1 : 0 < 1 + A ^ 2 / σ₁ ^ 2 := by positivity
  have h2 : 0 < 1 + A ^ 2 / σ₂ ^ 2 := by positivity
  have hsq : σ₁ ^ 2 ≤ σ₂ ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hσ₁, abs_of_pos hσ₂]; exact hσ₁₂.le)
  have hratio : (1 + A ^ 2 / σ₁ ^ 2) / (1 + A ^ 2 / σ₂ ^ 2) ≤ (σ₂ / σ₁) ^ 2 := by
    rw [div_le_iff₀ h2]
    have hexp : (σ₂ / σ₁) ^ 2 * (1 + A ^ 2 / σ₂ ^ 2) - (1 + A ^ 2 / σ₁ ^ 2) =
        (σ₂ ^ 2 - σ₁ ^ 2) / σ₁ ^ 2 := by
      field_simp [hσ₁.ne', hσ₂.ne']; ring
    have hnn : 0 ≤ (σ₂ ^ 2 - σ₁ ^ 2) / σ₁ ^ 2 := div_nonneg (sub_nonneg.mpr hsq) (by positivity)
    linarith
  rw [avgPowerSecrecyCapacityBound_def]
  have hlog := Real.log_le_log (div_pos h1 h2) hratio
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- Uniform $A$-independent upper bound $C_s(\sigma_1, \sigma_2, A) \le \log(\sigma_2 / \sigma_1)$
for $A \ge 0$ and $0 < \sigma_1 < \sigma_2$. -/
theorem secrecyCapacity_le_log_div {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    secrecyCapacity σ₁ σ₂ A ≤ Real.log (σ₂ / σ₁) :=
  (secrecyCapacity_le_avgPowerSecrecyCapacityBound hA hσ₁ hσ₁₂.le).trans
    (avgPowerSecrecyCapacityBound_le_log_div hσ₁ hσ₁₂ A)

/-- Uniform $A$-independent upper bound on `radiusConstD2 σ₁ σ₂ A` for $A \ge 0$ and
$0 < \sigma_1 < \sigma_2$. -/
private lemma radiusConstD2_le_uniform {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    radiusConstD2 σ₁ σ₂ A ≤
      Real.sqrt (((σ₂ ^ 2 - σ₁ ^ 2) / σ₂ ^ 2 + 2 * Real.log (σ₂ / σ₁)) /
        (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2)) := by
  have hinv : 0 < 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2 := one_div_sq_sub_one_div_sq_pos hσ₁ hσ₁₂
  rw [radiusConstD2_def]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hinv.le)
  linarith [secrecyCapacity_le_log_div hA hσ₁ hσ₁₂]

/-- **Theorem 1 Part 2 (Uniform Logarithmic Remainder Form)**:
for any $0 < \sigma_1 < \sigma_2$, there exists an explicit constant $C > 0$ depending only on
$(\sigma_1, \sigma_2)$ such that for all $A \ge 2$ and every amplitude-constrained input
distribution $P_X$ ($|X| \le A$),
$$\mathrm{N}([-R, R], g(\cdot) + \kappa_1) \le
  \tilde{\rho} \frac{A^2}{\sigma_1^2} + C \log A.$$ -/
theorem theorem1_part2_uniform_log_bound {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    ∃ C > 0, ∀ (A : ℝ) (P_X : Measure ℝ), 2 ≤ A → IsAmplitudeConstrained P_X A →
      Real.zeroCountOn
          (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
          (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) < ⊤ ∧
        ((Real.zeroCountOn
            (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
            (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A)).toNat : ℝ) ≤
          repairedExplicitRho σ₁ σ₂ * (A ^ 2 / σ₁ ^ 2) + C * Real.log A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hinv : 0 < 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2 := one_div_sq_sub_one_div_sq_pos hσ₁ hσ₁₂
  have hlog_div_pos : 0 < Real.log (σ₂ / σ₁) :=
    Real.log_pos ((one_lt_div hσ₁).mpr hσ₁₂)
  set D₂_max := Real.sqrt (((σ₂ ^ 2 - σ₁ ^ 2) / σ₂ ^ 2 + 2 * Real.log (σ₂ / σ₁)) /
    (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2))
  have hD₂_max_pos : 0 < D₂_max := Real.sqrt_pos.mpr (by positivity)
  set B₂_max := ((2 * Real.exp 1 + 1) ^ 2 * (σ₂ ^ 2 / (σ₂ ^ 2 - σ₁ ^ 2)) + 1) *
    D₂_max ^ 2 / σ₁ ^ 2
  have hB₂_max_pos : 0 < B₂_max := by dsimp [B₂_max]; positivity
  set B₃ := explicitBoundCoeffB3 σ₁ σ₂
  set B₄ := explicitBoundCoeffB4 σ₁ σ₂
  set B₅_max := 2 * (2 * Real.exp 1 + 1) ^ 2 * modulusUpperCoeffA1 σ₁ σ₂ * D₂_max ^ 2 +
    (2 * Real.exp 1 + 1) * modulusUpperCoeffA2 σ₁ σ₂ * D₂_max +
    modulusUpperCoeffA3 σ₁ σ₂
  set B₆ := explicitBoundCoeffB6 σ₁ σ₂
  have hd1_pos : 0 < radiusCoeffD1 σ₁ σ₂ := zero_lt_one.trans (one_lt_radiusCoeffD1 hσ₁ hσ₁₂)
  have ha1_pos : 0 < modulusUpperCoeffA1 σ₁ σ₂ := modulusUpperCoeffA1_pos hσ₁ hσ₁₂
  have ha2_pos : 0 < modulusUpperCoeffA2 σ₁ σ₂ :=
    zero_lt_two.trans (two_lt_modulusUpperCoeffA2 hσ₁ hσ₁₂)
  have ha3_pos : 0 < modulusUpperCoeffA3 σ₁ σ₂ := modulusUpperCoeffA3_pos hσ₁ hσ₁₂
  have hB₃_pos : 0 < B₃ := by dsimp [B₃, explicitBoundCoeffB3]; positivity
  have hB₄_pos : 0 < B₄ := by dsimp [B₄, explicitBoundCoeffB4]; positivity
  have hB₅_max_pos : 0 < B₅_max := by dsimp [B₅_max]; positivity
  have hB₆_pos : 0 < B₆ := by dsimp [B₆, explicitBoundCoeffB6]; positivity
  set K_ratio := (B₃ + B₄ + B₅_max) / B₆
  have hK_ratio_pos : 0 < K_ratio := by dsimp [K_ratio]; positivity
  set K_const := B₂_max + |Real.log K_ratio| + 1
  have hK_const_pos : 0 < K_const := by dsimp [K_const]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K_const / Real.log 2 + 1, by positivity, fun A P_X hA2 hP ↦ ?_⟩
  have hA_pos : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hlogA_ge : Real.log 2 ≤ Real.log A := Real.log_le_log zero_lt_two hA2
  have hd2_le : radiusConstD2 σ₁ σ₂ A ≤ D₂_max := radiusConstD2_le_uniform hA_pos.le hσ₁ hσ₁₂
  have hd2_nn : 0 ≤ radiusConstD2 σ₁ σ₂ A := radiusConstD2_nonneg σ₁ σ₂ A
  have hd2_sq_le : (radiusConstD2 σ₁ σ₂ A) ^ 2 ≤ D₂_max ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hd2_nn, abs_of_pos hD₂_max_pos]; exact hd2_le)
  have hB2_le : repairedBoundCoeffB2 σ₁ σ₂ A ≤ B₂_max := by
    rw [repairedBoundCoeffB2_def]; dsimp [B₂_max]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2_sq_le (by positivity))
      (by positivity)
  have hB5_le : explicitBoundCoeffB5 σ₁ σ₂ A ≤ B₅_max := by
    rw [explicitBoundCoeffB5_def]; dsimp [B₅_max]
    have h1 : 2 * (2 * Real.exp 1 + 1) ^ 2 * modulusUpperCoeffA1 σ₁ σ₂ *
          (radiusConstD2 σ₁ σ₂ A) ^ 2 ≤
        2 * (2 * Real.exp 1 + 1) ^ 2 * modulusUpperCoeffA1 σ₁ σ₂ * D₂_max ^ 2 :=
      mul_le_mul_of_nonneg_left hd2_sq_le (by positivity)
    have h2 : (2 * Real.exp 1 + 1) * modulusUpperCoeffA2 σ₁ σ₂ * radiusConstD2 σ₁ σ₂ A ≤
        (2 * Real.exp 1 + 1) * modulusUpperCoeffA2 σ₁ σ₂ * D₂_max :=
      mul_le_mul_of_nonneg_left hd2_le (by positivity)
    linarith
  have hB7_nn : 0 ≤ explicitBoundCoeffB7 σ₁ σ₂ A := by
    rw [explicitBoundCoeffB7_def, modulusLowerCoeffC1_def]
    have hc1 : 0 ≤ 1 - σ₁ ^ 2 / σ₂ ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hσ₂)]
      exact sq_le_sq.mpr (by rw [abs_of_pos hσ₁, abs_of_pos hσ₂]; exact hσ₁₂.le)
    exact mul_nonneg hc1 hd2_nn
  have hA_le_sq : A ≤ A ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ A ^ 2 := by nlinarith
  have hB5_pos : 0 < explicitBoundCoeffB5 σ₁ σ₂ A := by
    rw [explicitBoundCoeffB5_def]; positivity
  have h_num_pos : 0 < B₃ * A ^ 2 + B₄ * A + explicitBoundCoeffB5 σ₁ σ₂ A := by positivity
  have h_num_le : B₃ * A ^ 2 + B₄ * A + explicitBoundCoeffB5 σ₁ σ₂ A ≤
      (B₃ + B₄ + B₅_max) * A ^ 2 := by nlinarith
  have h_den_ge : B₆ * A ≤ B₆ * A + explicitBoundCoeffB7 σ₁ σ₂ A := by linarith
  have h_den_pos : 0 < B₆ * A := mul_pos hB₆_pos hA_pos
  have h_frac_le :
      (B₃ * A ^ 2 + B₄ * A + explicitBoundCoeffB5 σ₁ σ₂ A) /
          (B₆ * A + explicitBoundCoeffB7 σ₁ σ₂ A) ≤
        K_ratio * A := by
    have h1 : (B₃ * A ^ 2 + B₄ * A + explicitBoundCoeffB5 σ₁ σ₂ A) /
          (B₆ * A + explicitBoundCoeffB7 σ₁ σ₂ A) ≤
        (B₃ * A ^ 2 + B₄ * A + explicitBoundCoeffB5 σ₁ σ₂ A) / (B₆ * A) :=
      div_le_div_of_nonneg_left h_num_pos.le h_den_pos h_den_ge
    have h2 : (B₃ * A ^ 2 + B₄ * A + explicitBoundCoeffB5 σ₁ σ₂ A) / (B₆ * A) ≤
        ((B₃ + B₄ + B₅_max) * A ^ 2) / (B₆ * A) :=
      div_le_div_of_nonneg_right h_num_le h_den_pos.le
    have h3 : ((B₃ + B₄ + B₅_max) * A ^ 2) / (B₆ * A) = K_ratio * A := by
      dsimp [K_ratio]; field_simp [hB₆_pos.ne', hA_pos.ne']
    exact (h1.trans h2).trans_eq h3
  have h_log_le :
      Real.log
          ((B₃ * A ^ 2 + B₄ * A + explicitBoundCoeffB5 σ₁ σ₂ A) /
            (B₆ * A + explicitBoundCoeffB7 σ₁ σ₂ A)) ≤
        |Real.log K_ratio| + Real.log A := by
    have h1 := Real.log_le_log (div_pos h_num_pos (h_den_pos.trans_le h_den_ge)) h_frac_le
    rw [Real.log_mul hK_ratio_pos.ne' hA_pos.ne'] at h1
    linarith [le_abs_self (Real.log K_ratio)]
  have h_const_le_log : K_const ≤ (K_const / Real.log 2) * Real.log A := by
    have h1 := mul_le_mul_of_nonneg_left hlogA_ge (div_pos hK_const_pos hlog2_pos).le
    rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at h1
  obtain ⟨hlt_main, h_main⟩ := theorem1_part2_explicit_nonasymptotic_bound hP hσ₁ hσ₁₂
  refine ⟨hlt_main, ?_⟩
  dsimp only [B₃, B₄, B₆] at h_log_le
  have h_rem : repairedBoundCoeffB2 σ₁ σ₂ A +
        Real.log
          ((explicitBoundCoeffB3 σ₁ σ₂ * A ^ 2 + explicitBoundCoeffB4 σ₁ σ₂ * A +
              explicitBoundCoeffB5 σ₁ σ₂ A) /
            (explicitBoundCoeffB6 σ₁ σ₂ * A + explicitBoundCoeffB7 σ₁ σ₂ A)) + 1 ≤
      (K_const / Real.log 2 + 1) * Real.log A := by
    calc repairedBoundCoeffB2 σ₁ σ₂ A +
            Real.log
              ((explicitBoundCoeffB3 σ₁ σ₂ * A ^ 2 + explicitBoundCoeffB4 σ₁ σ₂ * A +
                  explicitBoundCoeffB5 σ₁ σ₂ A) /
                (explicitBoundCoeffB6 σ₁ σ₂ * A + explicitBoundCoeffB7 σ₁ σ₂ A)) + 1
        ≤ B₂_max + (|Real.log K_ratio| + Real.log A) + 1 := by linarith
      _ = K_const + Real.log A := by dsimp [K_const]; ring
      _ ≤ (K_const / Real.log 2) * Real.log A + Real.log A := by linarith
      _ = (K_const / Real.log 2 + 1) * Real.log A := by ring
  linarith

/-- **Theorem 1 Part 2 (Asymptotic `IsBigO` Form)**:
for any $0 < \sigma_1 < \sigma_2$ and any family of input distributions $P_X : \mathbb{R} \to
\mathrm{Measure}\ \mathbb{R}$ satisfying $\forall^\infty A \text{ in } \mathrm{atTop},
\mathrm{IsAmplitudeConstrained}\ (P_X\ A)\ A$, there exists a remainder function
$E : \mathbb{R} \to \mathbb{R}$ with $E =O[\mathrm{atTop}] \log$ such that eventually as
$A \to \infty$,
$$\mathrm{N}([-R, R], g_{P_X(A)}(\cdot) + \kappa_1) \le
  \tilde{\rho} \frac{A^2}{\sigma_1^2} + E(A).$$ -/
theorem theorem1_part2_isBigO_bound {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (P_X : ℝ → Measure ℝ)
    (hP : ∀ᶠ A in atTop, IsAmplitudeConstrained (P_X A) A) :
    ∃ E : ℝ → ℝ, E =O[atTop] Real.log ∧
      ∀ᶠ A in atTop,
        Real.zeroCountOn
            (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
            (fun y ↦ auxFunctionG (P_X A) σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) < ⊤ ∧
          ((Real.zeroCountOn
              (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
              (fun y ↦ auxFunctionG (P_X A) σ₁ σ₂ y +
                kktThresholdKappa1 σ₁ σ₂ A)).toNat : ℝ) ≤
            repairedExplicitRho σ₁ σ₂ * (A ^ 2 / σ₁ ^ 2) + E A := by
  obtain ⟨C, _, hC⟩ := theorem1_part2_uniform_log_bound hσ₁ hσ₁₂
  refine ⟨fun A ↦ C * Real.log A, (isBigO_refl Real.log atTop).const_mul_left C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hP] with A hA2 hPA
  exact hC A (P_X A) hA2 hPA

/-- **Theorem 1 Part 2 (Asymptotic `IsBigO` Support-Size Bound)**:
for any $0 < \sigma_1 < \sigma_2$ and any family of secrecy-capacity-achieving input
distributions $P_X : \mathbb{R} \to \mathrm{Measure}\ \mathbb{R}$ satisfying
$\forall^\infty A \text{ in } \mathrm{atTop},
\mathrm{IsSecrecyCapacityAchieving}\ (P_X\ A)\ \sigma_1\ \sigma_2\ A$, there exists a remainder
function $E : \mathbb{R} \to \mathbb{R}$ with $E =O[\mathrm{atTop}] \log$ such that eventually as
$A \to \infty$, $\mathsf{supp}(P_X(A))$ is finite and
$$|\mathsf{supp}(P_X(A))| \le \tilde{\rho} \frac{A^2}{\sigma_1^2} + E(A).$$ -/
theorem theorem1_part2_support_isBigO_bound {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (P_X : ℝ → Measure ℝ)
    (hP : ∀ᶠ A in atTop, IsSecrecyCapacityAchieving (P_X A) σ₁ σ₂ A) :
    ∃ E : ℝ → ℝ, E =O[atTop] Real.log ∧
      ∀ᶠ A in atTop,
        (P_X A).support.Finite ∧
        ((P_X A).support.ncard : ℝ) ≤
          repairedExplicitRho σ₁ σ₂ * (A ^ 2 / σ₁ ^ 2) + E A := by
  obtain ⟨C, _, hC⟩ := theorem1_part2_uniform_log_bound hσ₁ hσ₁₂
  refine ⟨fun A ↦ C * Real.log A, (isBigO_refl Real.log atTop).const_mul_left C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hP] with A hA2 hPA
  have hA_pos : 0 < A := by linarith
  obtain ⟨hfin, hlt, hle⟩ := theorem1_part1_implicit_support_upper_bound hPA hA_pos hσ₁ hσ₁₂
  obtain ⟨_, h_ub⟩ := hC A (P_X A) hA2 hPA.1
  have h_ncard_le : (P_X A).support.ncard ≤
      (Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG (P_X A) σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A)).toNat := by
    rw [← hfin.cast_ncard_eq, ← ENat.natCast_toNat hlt.ne] at hle
    exact Nat.cast_le.mp hle
  exact ⟨hfin, (Nat.cast_le.mpr h_ncard_le).trans h_ub⟩

end ExplicitZeroCountBounds

/-! ### 3. Intended-Domain Joint Non-Vacuity Verification on `binaryAntipodalMeasure A` -/

section NonVacuityVerification

/-- Closed-form conditional expectation (posterior mean)
$\mathbb{E}[X^\star \mid Y_\sigma = u] = A \frac{\sinh(A u / \sigma^2)}{\cosh(A u / \sigma^2)}$
under `binaryAntipodalMeasure A` for $\sigma > 0$. -/
theorem posteriorMeanX_binaryAntipodalMeasure_eq (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    posteriorMeanX (binaryAntipodalMeasure A) σ u =
      A * Real.sinh (A * u / σ ^ 2) / Real.cosh (A * u / σ ^ 2) :=
  posteriorMeanX_binaryAntipodalMeasure A hσ u

/-- **Intended-Domain Joint Non-Vacuity of Theorem 1**:
in the small-amplitude regime $0 < A \le \sigma_1 \sqrt{1 - \sigma_1^2 / \sigma_2^2}$ with
$0 < \sigma_1 < \sigma_2$, the 2-point binary antipodal distribution `binaryAntipodalMeasure A`
jointly satisfies all hypotheses and conclusions of Theorem 1: it achieves secrecy capacity, has
$|\mathsf{supp}(P_A)| = 2$, and satisfies both the implicit and explicit zero-count upper bounds. -/
theorem theorem1_nonvacuity_binaryAntipodalMeasure {σ₁ σ₂ A : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hA : 0 < A)
    (hA_le : A ≤ σ₁ * Real.sqrt (1 - σ₁ ^ 2 / σ₂ ^ 2)) :
    IsSecrecyCapacityAchieving (binaryAntipodalMeasure A) σ₁ σ₂ A ∧
      (binaryAntipodalMeasure A).support.ncard = 2 ∧
      (binaryAntipodalMeasure A).support.encard ≤
        Real.zeroCountOn
          (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
          (fun y ↦ auxFunctionG (binaryAntipodalMeasure A) σ₁ σ₂ y +
            kktThresholdKappa1 σ₁ σ₂ A) ∧
      Real.zeroCountOn
          (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
          (fun y ↦ auxFunctionG (binaryAntipodalMeasure A) σ₁ σ₂ y +
            kktThresholdKappa1 σ₁ σ₂ A) < ⊤ ∧
      ((Real.zeroCountOn
          (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
          (fun y ↦ auxFunctionG (binaryAntipodalMeasure A) σ₁ σ₂ y +
            kktThresholdKappa1 σ₁ σ₂ A)).toNat : ℝ) ≤
        repairedExplicitRho σ₁ σ₂ * (A ^ 2 / σ₁ ^ 2) +
          repairedBoundCoeffB2 σ₁ σ₂ A +
          Real.log
            ((explicitBoundCoeffB3 σ₁ σ₂ * A ^ 2 + explicitBoundCoeffB4 σ₁ σ₂ * A +
                explicitBoundCoeffB5 σ₁ σ₂ A) /
              (explicitBoundCoeffB6 σ₁ σ₂ * A + explicitBoundCoeffB7 σ₁ σ₂ A)) + 1 := by
  have hcap := isSecrecyCapacityAchieving_binaryAntipodalMeasure hA hσ₁ hσ₁₂ hA_le
  have hpart1 := theorem1_part1_implicit_support_upper_bound hcap hA hσ₁ hσ₁₂
  have hpart2 := theorem1_part2_explicit_nonasymptotic_bound hcap.1 hσ₁ hσ₁₂
  exact ⟨hcap, support_ncard_binaryAntipodalMeasure hA, hpart1.2.2, hpart2.1, hpart2.2⟩

end NonVacuityVerification

end Papers.arxiv_2109_01566

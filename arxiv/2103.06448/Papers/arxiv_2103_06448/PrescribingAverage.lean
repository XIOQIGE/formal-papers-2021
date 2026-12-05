module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Ho Tsai, "Prescribing Oscillation
   Behavior of Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its
   Average Integral", arXiv:2103.06448 (v1), https://arxiv.org/abs/2103.06448. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06448.Defs
public import Papers.arxiv_2103_06448.MellinGaussian

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2103_06448.OscillationTools

/-!
# Prescribing Oscillation of the Origin Ball Average and Heat Solution

This module formalizes Section 2.1 and the related remarks and three-number corollaries of
Dong-Ho Tsai, *Prescribing Oscillation Behavior of Solutions to the Heat Equation on
$\mathbb{R}^n$ via the Initial Data and its Average Integral* (`arXiv:2103.06448v1`), stated on a
nontrivial finite-dimensional real inner product space `E` under standard Lean axioms:

* **Model logarithmic radial profile (`modelLogRadialProfile`)**: explicit radial profile
  $\varphi_m(\tau) = \sin(m \log(\tau + 1)) + \frac{m \tau}{n (\tau + 1)} \cos(m \log(\tau + 1))$
  whose origin ball average equals $\sin(m \log(\tau + 1))$ for all $\tau \ge 0$, together with
  continuity on $[0, \infty)$, $L^\infty([0, \infty))$ membership, slow oscillation, asymptotic
  heat-potential representation via `mellinA` and `mellinB`, and strict oscillation bounds
  $-1 < \alpha < \beta < 1$ for $m > 0$.
* **Affine-scaled radial profile and four-number prescription (`prescribedAverageProfile`,
  `thm_main_1`, `thm_main_1_explicit`)**: construction of a continuous bounded radial initial
  datum achieving prescribed asymptotic oscillation values $p < \alpha < \beta < q$ satisfying
  $p + q = \alpha + \beta$, via intermediate-value selection of the frequency $m > 0$ solving
  $A(m)^2 + B(m)^2 = \left(\frac{\beta - \alpha}{q - p}\right)^2$.
* **Impossibility of $p < \alpha = \beta < q$ and three-number corollaries**: non-existence of a
  bounded continuous initial datum with $p < \alpha = \beta < q$, and prescription of any three
  ordered numbers $(p, \alpha, \beta)$, $(\alpha, \beta, q)$, $(p, \alpha, q)$ with
  $\alpha < (p + q)/2$, or $(p, \beta, q)$ with $\beta > (p + q)/2$.

## Main declarations

* `Papers.«arxiv-2103.06448».modelLogRadialProfile`: unscaled logarithmic oscillatory radial
  profile with exact sine-logarithmic origin ball average.
* `Papers.«arxiv-2103.06448».originBallAverage_modelLogRadialProfile`,
  `Papers.«arxiv-2103.06448».tendsto_heat_modelLogRadialProfile_sub`,
  `Papers.«arxiv-2103.06448».oscillation_modelLogRadialProfile`: ball-average reconstruction,
  heat-potential asymptotic formula, and strict unit-interval oscillation bounds for `m > 0`.
* `Papers.«arxiv-2103.06448».prescribedAverageProfile`: affine-rescaled radial profile for
  prescribing $(p, \alpha, \beta, q)$.
* `Papers.«arxiv-2103.06448».thm_main_1`, `Papers.«arxiv-2103.06448».thm_main_1_explicit`:
  prescribing `p < α < β < q` with `p + q = α + β`.
* `Papers.«arxiv-2103.06448».not_exists_continuous_memLp_of_p_lt_alpha_eq_beta_lt_q`,
  `Papers.«arxiv-2103.06448».cor_2_left`, `Papers.«arxiv-2103.06448».cor_2_right`,
  `Papers.«arxiv-2103.06448».cor_3_left`, `Papers.«arxiv-2103.06448».cor_3_right`:
  impossibility of `p < α = β < q` in $C^0(E) \cap L^\infty(E)$ and three-number prescription
  corollaries.

## Source correspondence

* `main.tex` (`arXiv:2103.06448v1`):
  * Eqs. (23)–(24) (lines 527–551):
    `modelLogRadialProfile`, `continuousOn_modelLogRadialProfile`,
    `memLp_modelLogRadialProfile_top`, `hasSlowOscillation_modelLogRadialProfile`,
    `originBallAverage_modelLogRadialProfile`.
  * Eqs. (29)–(30) (lines 620–635):
    `tendsto_heat_modelLogRadialProfile_sub`, `oscP_modelLogRadialProfile`,
    `oscQ_modelLogRadialProfile`, `oscAlpha_modelLogRadialProfile`,
    `oscBeta_modelLogRadialProfile`, `oscillation_modelLogRadialProfile`.
  * Theorem 5, Eqs. (15)–(17) and (37)–(38) (lines 355–386, 710–762):
    `prescribedAverageProfile`, `prescribedAverageProfile_eq_affine`,
    `originBallAverage_prescribedAverageProfile`, `tendsto_heat_prescribedAverageProfile_sub`,
    `thm_main_1_explicit`, `thm_main_1`.
  * Remark 12 (lines 764–775): `not_exists_continuous_memLp_of_p_lt_alpha_eq_beta_lt_q`.
  * Corollary 15, Eq. (42) (lines 814–829): `cor_2_left`, `cor_2_right`.
  * Corollary 16 (lines 831–838): `cor_3_left`, `cor_3_right`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_06448

open Filter InnerProductSpace MeasureTheory Metric Module Real Set
open scoped Topology

/-! ### Helper derivatives for logarithmic trigonometric phases -/

private lemma hasDerivAt_sin_mul_log_add_one (m : ℝ) {r : ℝ} (hr : -1 < r) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (m * Real.log (s + 1)))
      (Real.cos (m * Real.log (r + 1)) * (m / (r + 1))) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 r := (hasDerivAt_id r).add_const 1
  have hr1 : r + 1 ≠ 0 := by linarith
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (1 / (r + 1)) r := h1.log hr1
  have hθ : HasDerivAt (fun s : ℝ ↦ m * Real.log (s + 1)) (m / (r + 1)) r :=
    (hlog.const_mul m).congr_deriv (by ring)
  exact hθ.sin

private lemma hasDerivAt_cos_mul_log_add_one (m : ℝ) {r : ℝ} (hr : -1 < r) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (m * Real.log (s + 1)))
      (-Real.sin (m * Real.log (r + 1)) * (m / (r + 1))) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 r := (hasDerivAt_id r).add_const 1
  have hr1 : r + 1 ≠ 0 := by linarith
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (1 / (r + 1)) r := h1.log hr1
  have hθ : HasDerivAt (fun s : ℝ ↦ m * Real.log (s + 1)) (m / (r + 1)) r :=
    (hlog.const_mul m).congr_deriv (by ring)
  exact hθ.cos

/-! ### Model logarithmic radial profile -/

/-- Model logarithmic oscillatory radial profile associated to frequency `m` and ambient space
`E`, given by `sin (m * log (τ + 1)) + (m * τ / (dim E * (τ + 1))) * cos (m * log (τ + 1))`. -/
def modelLogRadialProfile (E : Type*) [AddCommGroup E] [Module ℝ E] (m τ : ℝ) : ℝ :=
  Real.sin (m * Real.log (τ + 1)) +
    (m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) * Real.cos (m * Real.log (τ + 1))

theorem modelLogRadialProfile_def (E : Type*) [AddCommGroup E] [Module ℝ E] (m : ℝ) :
    modelLogRadialProfile E m = fun τ ↦
      Real.sin (m * Real.log (τ + 1)) +
        (m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) * Real.cos (m * Real.log (τ + 1)) := by
  rfl

@[simp, grind =]
theorem modelLogRadialProfile_apply (E : Type*) [AddCommGroup E] [Module ℝ E] (m τ : ℝ) :
    modelLogRadialProfile E m τ =
      Real.sin (m * Real.log (τ + 1)) +
        (m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) * Real.cos (m * Real.log (τ + 1)) := by
  rfl

/-- At `τ = 0`, `modelLogRadialProfile E m 0 = 0`. -/
theorem modelLogRadialProfile_zero (E : Type*) [AddCommGroup E] [Module ℝ E] (m : ℝ) :
    modelLogRadialProfile E m 0 = 0 := by
  simp

section ModelVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma continuousOn_sin_mul_log_add_one (m : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ Real.sin (m * Real.log (τ + 1))) (Set.Ici 0) :=
  Real.continuous_sin.comp_continuousOn
    (continuousOn_const.mul ((Real.continuousOn_log.comp
      (continuous_id.add continuous_const).continuousOn)
      fun τ (hτ : 0 ≤ τ) ↦ (add_pos_of_nonneg_of_pos hτ zero_lt_one).ne'))

private lemma continuousOn_cos_mul_log_add_one (m : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ Real.cos (m * Real.log (τ + 1))) (Set.Ici 0) :=
  Real.continuous_cos.comp_continuousOn
    (continuousOn_const.mul ((Real.continuousOn_log.comp
      (continuous_id.add continuous_const).continuousOn)
      fun τ (hτ : 0 ≤ τ) ↦ (add_pos_of_nonneg_of_pos hτ zero_lt_one).ne'))

/-- For every `m : ℝ`, `modelLogRadialProfile E m` is continuous on `[0, ∞)`. -/
theorem continuousOn_modelLogRadialProfile (m : ℝ) :
    ContinuousOn (modelLogRadialProfile E m) (Set.Ici 0) := by
  rw [modelLogRadialProfile_def]
  have heq :
      (fun τ : ℝ ↦ Real.sin (m * Real.log (τ + 1)) +
        (m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) * Real.cos (m * Real.log (τ + 1))) =
      fun τ : ℝ ↦ Real.sin (m * Real.log (τ + 1)) +
        ((m / (Module.finrank ℝ E : ℝ)) * (τ / (τ + 1))) *
          Real.cos (m * Real.log (τ + 1)) := by
    ext τ
    rw [div_mul_div_comm]
  rw [heq]
  have hrat : ContinuousOn (fun τ : ℝ ↦ τ / (τ + 1)) (Set.Ici 0) :=
    continuousOn_id.div (continuous_id.add continuous_const).continuousOn
      fun τ (hτ : 0 ≤ τ) ↦ (add_pos_of_nonneg_of_pos hτ zero_lt_one).ne'
  exact (continuousOn_sin_mul_log_add_one m).add
    ((continuousOn_const.mul hrat).mul (continuousOn_cos_mul_log_add_one m))

/-- For every `m : ℝ`, `modelLogRadialProfile E m` belongs to `L^∞([0, ∞))`. -/
theorem memLp_modelLogRadialProfile_top (m : ℝ) :
    MemLp (modelLogRadialProfile E m) ⊤ (volume.restrict (Set.Ici 0)) := by
  refine (PDE.memLp_top_Ici_iff_exists_abs_le (continuousOn_modelLogRadialProfile m)).mpr ?_
  set c : ℝ := m / (Module.finrank ℝ E : ℝ)
  refine ⟨1 + |c|, by positivity, fun τ (hτ : 0 ≤ τ) ↦ ?_⟩
  rw [modelLogRadialProfile_apply]
  have hrat_eq : m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1)) = c * (τ / (τ + 1)) := by
    dsimp only [c]; rw [div_mul_div_comm]
  have hrat_le : |τ / (τ + 1)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hτ (by linarith)), div_le_one (by linarith)]
    linarith
  have h1 : |Real.sin (m * Real.log (τ + 1))| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |c * (τ / (τ + 1)) * Real.cos (m * Real.log (τ + 1))| ≤ |c| := by
    rw [abs_mul, abs_mul]
    calc |c| * |τ / (τ + 1)| * |Real.cos (m * Real.log (τ + 1))|
        ≤ |c| * 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = |c| := by ring
  rw [hrat_eq]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- For every `m : ℝ`, `modelLogRadialProfile E m` satisfies the slow-oscillation bound
`f'(τ) = O(1 / τ)` as `τ → ∞`. -/
theorem hasSlowOscillation_modelLogRadialProfile (m : ℝ) :
    HasSlowOscillation (modelLogRadialProfile E m) := by
  rw [hasSlowOscillation_iff]
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := m / n
  refine ⟨|m| + |c| + |c| * |m|, by positivity, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with τ (hτ : 0 < τ)
  have hτ1 : 0 < τ + 1 := by linarith
  have heq : modelLogRadialProfile E m = fun s : ℝ ↦
      Real.sin (m * Real.log (s + 1)) + c * (s / (s + 1)) * Real.cos (m * Real.log (s + 1)) := by
    ext s; rw [modelLogRadialProfile_apply]; dsimp only [c]; rw [div_mul_div_comm]
  have hsin := hasDerivAt_sin_mul_log_add_one m (by linarith : (-1 : ℝ) < τ)
  have hcos := hasDerivAt_cos_mul_log_add_one m (by linarith : (-1 : ℝ) < τ)
  have hrat : HasDerivAt (fun s : ℝ ↦ s / (s + 1)) (1 / (τ + 1) ^ 2) τ := by
    have hd := (hasDerivAt_id' τ).div ((hasDerivAt_id' τ).add_const 1) hτ1.ne'
    exact hd.congr_deriv (by field_simp [hτ1.ne']; ring)
  have hprod := (hrat.const_mul c).mul hcos
  have hfull : HasDerivAt (modelLogRadialProfile E m)
      (Real.cos (m * Real.log (τ + 1)) * (m / (τ + 1)) +
        (c * (1 / (τ + 1) ^ 2) * Real.cos (m * Real.log (τ + 1)) +
          c * (τ / (τ + 1)) * (-Real.sin (m * Real.log (τ + 1)) * (m / (τ + 1))))) τ := by
    rw [heq]
    exact hsin.add hprod
  refine ⟨hfull.differentiableAt, ?_⟩
  rw [hfull.deriv]
  have hinv1 : (τ + 1)⁻¹ ≤ τ⁻¹ := by
    rw [inv_le_inv₀ hτ1 hτ]; linarith
  have hinv2 : ((τ + 1) ^ 2)⁻¹ ≤ τ⁻¹ := by
    rw [inv_le_inv₀ (sq_pos_of_pos hτ1) hτ]
    nlinarith
  have hinv3 : τ / (τ + 1) ^ 2 ≤ τ⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hτ1) hτ]
    nlinarith
  have ht1 : |Real.cos (m * Real.log (τ + 1)) * (m / (τ + 1))| ≤ |m| / τ := by
    rw [abs_mul, abs_div, abs_of_pos hτ1, div_eq_mul_inv, div_eq_mul_inv]
    calc |Real.cos (m * Real.log (τ + 1))| * (|m| * (τ + 1)⁻¹)
        ≤ 1 * (|m| * τ⁻¹) := by gcongr; exact Real.abs_cos_le_one _
      _ = |m| * τ⁻¹ := one_mul _
  have ht2 : |c * (1 / (τ + 1) ^ 2) * Real.cos (m * Real.log (τ + 1))| ≤ |c| / τ := by
    rw [abs_mul, abs_mul, one_div, abs_inv, abs_of_pos (sq_pos_of_pos hτ1), div_eq_mul_inv]
    calc |c| * ((τ + 1) ^ 2)⁻¹ * |Real.cos (m * Real.log (τ + 1))|
        ≤ |c| * τ⁻¹ * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = |c| * τ⁻¹ := mul_one _
  have ht3 : |c * (τ / (τ + 1)) * (-Real.sin (m * Real.log (τ + 1)) * (m / (τ + 1)))| ≤
      |c| * |m| / τ := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg hτ.le hτ1.le), abs_div m (τ + 1), abs_of_pos hτ1]
    calc |c| * (τ / (τ + 1)) * (|Real.sin (m * Real.log (τ + 1))| * (|m| / (τ + 1)))
        ≤ |c| * (τ / (τ + 1)) * (1 * (|m| / (τ + 1))) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = |c| * |m| * (τ / (τ + 1) ^ 2) := by field_simp
      _ ≤ |c| * |m| * τ⁻¹ := by gcongr
      _ = |c| * |m| / τ := by rw [div_eq_mul_inv]
  calc |Real.cos (m * Real.log (τ + 1)) * (m / (τ + 1)) +
        (c * (1 / (τ + 1) ^ 2) * Real.cos (m * Real.log (τ + 1)) +
          c * (τ / (τ + 1)) * (-Real.sin (m * Real.log (τ + 1)) * (m / (τ + 1))))|
      ≤ |Real.cos (m * Real.log (τ + 1)) * (m / (τ + 1))| +
          |c * (1 / (τ + 1) ^ 2) * Real.cos (m * Real.log (τ + 1)) +
            c * (τ / (τ + 1)) * (-Real.sin (m * Real.log (τ + 1)) * (m / (τ + 1)))| :=
        abs_add_le _ _
    _ ≤ |Real.cos (m * Real.log (τ + 1)) * (m / (τ + 1))| +
          (|c * (1 / (τ + 1) ^ 2) * Real.cos (m * Real.log (τ + 1))| +
            |c * (τ / (τ + 1)) * (-Real.sin (m * Real.log (τ + 1)) * (m / (τ + 1)))|) :=
        add_le_add le_rfl (abs_add_le _ _)
    _ ≤ |m| / τ + (|c| / τ + |c| * |m| / τ) := add_le_add ht1 (add_le_add ht2 ht3)
    _ = (|m| + |c| + |c| * |m|) / τ := by ring

end ModelVectorSpace

/-! ### Affine-scaled prescribed radial profile -/

/-- Affine-scaled logarithmic oscillatory radial profile associated to target endpoints `p, q`
and frequency `m`, whose origin ball average equals `((q - p) / 2) * sin (m * log (τ + 1)) +
(q + p) / 2` for all `τ ≥ 0`. -/
def prescribedAverageProfile (E : Type*) [AddCommGroup E] [Module ℝ E]
    (p q m τ : ℝ) : ℝ :=
  ((q - p) / 2) * Real.sin (m * Real.log (τ + 1)) +
    ((q - p) / 2) * (m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
      Real.cos (m * Real.log (τ + 1)) + (q + p) / 2

theorem prescribedAverageProfile_def (E : Type*) [AddCommGroup E] [Module ℝ E]
    (p q m : ℝ) :
    prescribedAverageProfile E p q m = fun τ ↦
      ((q - p) / 2) * Real.sin (m * Real.log (τ + 1)) +
        ((q - p) / 2) * (m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
          Real.cos (m * Real.log (τ + 1)) + (q + p) / 2 := by
  rfl

@[simp, grind =]
theorem prescribedAverageProfile_apply (E : Type*) [AddCommGroup E] [Module ℝ E]
    (p q m τ : ℝ) :
    prescribedAverageProfile E p q m τ =
      ((q - p) / 2) * Real.sin (m * Real.log (τ + 1)) +
        ((q - p) / 2) * (m * τ / ((Module.finrank ℝ E : ℝ) * (τ + 1))) *
          Real.cos (m * Real.log (τ + 1)) + (q + p) / 2 := by
  rfl

section PrescribedVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine decomposition of `prescribedAverageProfile` in terms of `modelLogRadialProfile`. -/
theorem prescribedAverageProfile_eq_affine (p q m τ : ℝ) :
    prescribedAverageProfile E p q m τ =
      ((q - p) / 2) * modelLogRadialProfile E m τ + (q + p) / 2 := by
  rw [prescribedAverageProfile_apply, modelLogRadialProfile_apply]
  ring

/-- For all `p, q, m : ℝ`, `prescribedAverageProfile E p q m` is continuous on `[0, ∞)`. -/
theorem continuousOn_prescribedAverageProfile (p q m : ℝ) :
    ContinuousOn (prescribedAverageProfile E p q m) (Set.Ici 0) := by
  have heq : prescribedAverageProfile E p q m =
      fun τ ↦ ((q - p) / 2) * modelLogRadialProfile E m τ + (q + p) / 2 :=
    funext (prescribedAverageProfile_eq_affine p q m)
  rw [heq]
  exact ((continuousOn_modelLogRadialProfile m).const_mul _).add continuousOn_const

/-- For all `p, q, m : ℝ`, `prescribedAverageProfile E p q m` belongs to `L^∞([0, ∞))`. -/
theorem memLp_prescribedAverageProfile_top (p q m : ℝ) :
    MemLp (prescribedAverageProfile E p q m) ⊤ (volume.restrict (Set.Ici 0)) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_Ici_iff_exists_abs_le
    (continuousOn_modelLogRadialProfile (E := E) m)).mp (memLp_modelLogRadialProfile_top m)
  refine (PDE.memLp_top_Ici_iff_exists_abs_le
    (continuousOn_prescribedAverageProfile p q m)).mpr ?_
  refine ⟨|(q - p) / 2| * M + |(q + p) / 2|, by positivity, fun τ hτ ↦ ?_⟩
  rw [prescribedAverageProfile_eq_affine]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM τ hτ) (abs_nonneg _)

end PrescribedVectorSpace

/-! ### Continuity and boundedness of radial lifts -/

section ContinuousRadial

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]

/-- For all `p, q, m : ℝ`, the radial lift
`radialInitialData E (prescribedAverageProfile E p q m)` is continuous on `E`. -/
theorem continuous_radialInitialData_prescribedAverageProfile (p q m : ℝ) :
    Continuous (radialInitialData E (prescribedAverageProfile E p q m)) :=
  continuous_radialInitialData (continuousOn_prescribedAverageProfile p q m)

end ContinuousRadial

section BoundedRadial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For all `p, q, m : ℝ`, the radial lift
`radialInitialData E (prescribedAverageProfile E p q m)` belongs to `L^∞(E)`. -/
theorem memLp_radialInitialData_prescribedAverageProfile_top (p q m : ℝ) :
    MemLp (radialInitialData E (prescribedAverageProfile E p q m)) ⊤ (volume : Measure E) :=
  memLp_radialInitialData_top (continuousOn_prescribedAverageProfile p q m)
    (memLp_prescribedAverageProfile_top p q m)

end BoundedRadial

/-! ### Origin ball averages, heat asymptotics, and Theorem 5 -/

section NontrivialAmbient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Exact origin ball-average formula for `modelLogRadialProfile`: for every `m : ℝ` and
`τ ≥ 0`, `originBallAverage (radialInitialData E (modelLogRadialProfile E m)) τ =
sin (m * log (τ + 1))`. -/
theorem originBallAverage_modelLogRadialProfile (m : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    originBallAverage (radialInitialData E (modelLogRadialProfile E m)) τ =
      Real.sin (m * Real.log (τ + 1)) := by
  let G : ℝ → ℝ := fun r ↦ Real.sin (m * Real.log (r + 1))
  refine originBallAverage_radial_eq_of_ode (G := G) (continuousOn_sin_mul_log_add_one m)
    (fun r hr ↦ (hasDerivAt_sin_mul_log_add_one m (by linarith)).differentiableAt)
    (continuousOn_modelLogRadialProfile m) (by simp [G]) (fun r hr ↦ ?_) hτ
  have hd : deriv G r = Real.cos (m * Real.log (r + 1)) * (m / (r + 1)) :=
    (hasDerivAt_sin_mul_log_add_one m (by linarith)).deriv
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hr1 : r + 1 ≠ 0 := by linarith
  dsimp only [G] at hd ⊢
  rw [hd, modelLogRadialProfile_apply]
  field_simp [hn, hr1]
  ring

/-- Asymptotic Cauchy heat potential formula at the origin for `modelLogRadialProfile` as
`t → ∞`. -/
theorem tendsto_heat_modelLogRadialProfile_sub (m : ℝ) :
    Tendsto (fun t : ℝ ↦
      |TauCeti.heatCauchyPotential (radialInitialData E (modelLogRadialProfile E m)) t 0 -
        (mellinA E m * Real.sin (m * Real.log √(4 * t)) +
          mellinB E m * Real.cos (m * Real.log √(4 * t)))|)
      atTop (𝓝 0) := by
  let φ : E → ℝ := radialInitialData E (modelLogRadialProfile E m)
  have hφ_cont : Continuous φ :=
    continuous_radialInitialData (continuousOn_modelLogRadialProfile m)
  have hφ_bdd : MemLp φ ⊤ (volume : Measure E) :=
    memLp_radialInitialData_top (continuousOn_modelLogRadialProfile m)
      (memLp_modelLogRadialProfile_top m)
  refine (tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinA_mellinB E m).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
  have hfub := fubini_originBallAverage_eq hφ_cont hφ_bdd ht
  have hcongr :
      (∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
          originBallAverage φ (√(4 * t) * z)) =
      ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
          Real.sin (m * Real.log (√(4 * t) * z + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    rw [originBallAverage_modelLogRadialProfile m (mul_nonneg (Real.sqrt_nonneg _) hz.le)]
  change |((2 * volume.real (Metric.ball (0 : E) 1) /
      Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
            Real.sin (m * Real.log (√(4 * t) * z + 1))) -
      (mellinA E m * Real.sin (m * Real.log √(4 * t)) +
        mellinB E m * Real.cos (m * Real.log √(4 * t)))| =
    |TauCeti.heatCauchyPotential φ t 0 -
      (mellinA E m * Real.sin (m * Real.log √(4 * t)) +
        mellinB E m * Real.cos (m * Real.log √(4 * t)))|
  rw [← hcongr, ← hfub]

/-- Lower ball-average oscillation of `modelLogRadialProfile E m` equals `-1` for `m > 0`. -/
theorem oscP_modelLogRadialProfile {m : ℝ} (hm : 0 < m) :
    oscP (radialInitialData E (modelLogRadialProfile E m)) = -1 := by
  rw [oscP_eq_of_eqOn_Ici fun τ hτ ↦ originBallAverage_modelLogRadialProfile (E := E) m hτ]
  have h := liminf_sin_cos_mul_log_add_one hm 1 0 0
  simpa using h

/-- Upper ball-average oscillation of `modelLogRadialProfile E m` equals `1` for `m > 0`. -/
theorem oscQ_modelLogRadialProfile {m : ℝ} (hm : 0 < m) :
    oscQ (radialInitialData E (modelLogRadialProfile E m)) = 1 := by
  rw [oscQ_eq_of_eqOn_Ici fun τ hτ ↦ originBallAverage_modelLogRadialProfile (E := E) m hτ]
  have h := limsup_sin_cos_mul_log_add_one hm 1 0 0
  simpa using h

private lemma eventually_abs_sin_cos_mul_log_sqrt_four_mul_le (m a b c : ℝ) :
    ∃ M : ℝ, ∀ᶠ t in atTop,
      |a * Real.sin (m * Real.log √(4 * t)) +
        b * Real.cos (m * Real.log √(4 * t)) + c| ≤ M := by
  refine ⟨|a| + |b| + |c|, Filter.Eventually.of_forall fun t ↦ ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Lower origin heat-potential oscillation of `modelLogRadialProfile E m` equals
`-√(mellinA E m ^ 2 + mellinB E m ^ 2)` for `m > 0`. -/
theorem oscAlpha_modelLogRadialProfile {m : ℝ} (hm : 0 < m) :
    oscAlpha (radialInitialData E (modelLogRadialProfile E m)) =
      -√(mellinA E m ^ 2 + mellinB E m ^ 2) := by
  rw [oscAlpha_apply]
  have hg_bdd := eventually_abs_sin_cos_mul_log_sqrt_four_mul_le m (mellinA E m) (mellinB E m) 0
  have htend : Tendsto (fun t : ℝ ↦
      |TauCeti.heatCauchyPotential (radialInitialData E (modelLogRadialProfile E m)) t 0 -
        (mellinA E m * Real.sin (m * Real.log √(4 * t)) +
          mellinB E m * Real.cos (m * Real.log √(4 * t)) + 0)|) atTop (𝓝 0) := by
    simpa only [add_zero] using tendsto_heat_modelLogRadialProfile_sub (E := E) m
  rw [liminf_eq_of_tendsto_abs_sub_zero htend hg_bdd]
  simpa using liminf_sin_cos_mul_log_sqrt_four_mul hm (mellinA E m) (mellinB E m) 0

/-- Upper origin heat-potential oscillation of `modelLogRadialProfile E m` equals
`√(mellinA E m ^ 2 + mellinB E m ^ 2)` for `m > 0`. -/
theorem oscBeta_modelLogRadialProfile {m : ℝ} (hm : 0 < m) :
    oscBeta (radialInitialData E (modelLogRadialProfile E m)) =
      √(mellinA E m ^ 2 + mellinB E m ^ 2) := by
  rw [oscBeta_apply]
  have hg_bdd := eventually_abs_sin_cos_mul_log_sqrt_four_mul_le m (mellinA E m) (mellinB E m) 0
  have htend : Tendsto (fun t : ℝ ↦
      |TauCeti.heatCauchyPotential (radialInitialData E (modelLogRadialProfile E m)) t 0 -
        (mellinA E m * Real.sin (m * Real.log √(4 * t)) +
          mellinB E m * Real.cos (m * Real.log √(4 * t)) + 0)|) atTop (𝓝 0) := by
    simpa only [add_zero] using tendsto_heat_modelLogRadialProfile_sub (E := E) m
  rw [limsup_eq_of_tendsto_abs_sub_zero htend hg_bdd]
  simpa using limsup_sin_cos_mul_log_sqrt_four_mul hm (mellinA E m) (mellinB E m) 0

/-- Strict oscillation chain `-1 < α < β < 1` for `modelLogRadialProfile E m` when `m > 0`. -/
theorem oscillation_modelLogRadialProfile {m : ℝ} (hm : 0 < m) :
    -1 < oscAlpha (radialInitialData E (modelLogRadialProfile E m)) ∧
      oscAlpha (radialInitialData E (modelLogRadialProfile E m)) <
        oscBeta (radialInitialData E (modelLogRadialProfile E m)) ∧
      oscBeta (radialInitialData E (modelLogRadialProfile E m)) < 1 := by
  obtain ⟨hpos, hlt⟩ := mellinA_sq_add_mellinB_sq_mem_Ioo E hm
  have hR_pos : 0 < √(mellinA E m ^ 2 + mellinB E m ^ 2) := Real.sqrt_pos.mpr hpos
  have hR_lt : √(mellinA E m ^ 2 + mellinB E m ^ 2) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hpos.le hlt
  rw [oscAlpha_modelLogRadialProfile hm, oscBeta_modelLogRadialProfile hm]
  exact ⟨by linarith, by linarith, hR_lt⟩

/-- Exact origin ball-average formula for `prescribedAverageProfile`: for all `p, q, m : ℝ` and
`τ ≥ 0`, `originBallAverage (radialInitialData E (prescribedAverageProfile E p q m)) τ` equals
`((q - p) / 2) * sin (m * log (τ + 1)) + (q + p) / 2`. -/
theorem originBallAverage_prescribedAverageProfile (p q m : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    originBallAverage (radialInitialData E (prescribedAverageProfile E p q m)) τ =
      ((q - p) / 2) * Real.sin (m * Real.log (τ + 1)) + (q + p) / 2 := by
  let G : ℝ → ℝ := fun r ↦ ((q - p) / 2) * Real.sin (m * Real.log (r + 1)) + (q + p) / 2
  refine originBallAverage_radial_eq_of_ode (G := G)
    (((continuousOn_sin_mul_log_add_one m).const_mul _).add continuousOn_const)
    (fun r hr ↦ (((hasDerivAt_sin_mul_log_add_one m (by linarith)).const_mul
      ((q - p) / 2)).add_const ((q + p) / 2)).differentiableAt)
    (continuousOn_prescribedAverageProfile p q m) (by simp [G]) (fun r hr ↦ ?_) hτ
  have hd : deriv G r =
      ((q - p) / 2) * (Real.cos (m * Real.log (r + 1)) * (m / (r + 1))) :=
    (((hasDerivAt_sin_mul_log_add_one m (by linarith)).const_mul
      ((q - p) / 2)).add_const ((q + p) / 2)).deriv
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hr1 : r + 1 ≠ 0 := by linarith
  dsimp only [G] at hd ⊢
  rw [hd, prescribedAverageProfile_apply]
  field_simp [hn, hr1]
  ring

/-- Asymptotic Cauchy heat potential formula at the origin for `prescribedAverageProfile` as
`t → ∞`. -/
theorem tendsto_heat_prescribedAverageProfile_sub (p q m : ℝ) :
    Tendsto (fun t : ℝ ↦
      |TauCeti.heatCauchyPotential
          (radialInitialData E (prescribedAverageProfile E p q m)) t 0 -
        (((q - p) / 2) *
          (mellinA E m * Real.sin (m * Real.log √(4 * t)) +
            mellinB E m * Real.cos (m * Real.log √(4 * t))) +
          (q + p) / 2)|)
      atTop (𝓝 0) := by
  let φ₁ : E → ℝ := radialInitialData E (modelLogRadialProfile E m)
  have hφ₁_cont : Continuous φ₁ :=
    continuous_radialInitialData (continuousOn_modelLogRadialProfile m)
  obtain ⟨M₁, _, hM₁⟩ := exists_abs_radialInitialData_le (E := E)
    (continuousOn_modelLogRadialProfile m) (memLp_modelLogRadialProfile_top (E := E) m)
  let c : ℝ := (q - p) / 2
  let d : ℝ := (q + p) / 2
  have hsum : radialInitialData E (prescribedAverageProfile E p q m) =
      (c • φ₁) + fun _ : E ↦ d := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, radialInitialData_apply,
      prescribedAverageProfile_apply, modelLogRadialProfile_apply, φ₁, c, d]
    ring
  have hlin : ∀ t : ℝ,
      TauCeti.heatCauchyPotential (radialInitialData E (prescribedAverageProfile E p q m)) t 0 =
        c * TauCeti.heatCauchyPotential φ₁ t 0 + d := fun t ↦ by
    rw [hsum, TauCeti.heatCauchyPotential_add (hφ₁_cont.const_smul c)
      (fun y ↦ by
        rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM₁ y) (abs_nonneg c))
      continuous_const (fun _ ↦ le_rfl (a := |d|)) t 0,
      TauCeti.heatCauchyPotential_smul, smul_eq_mul, heatCauchyPotential_const]
  have heq :
      (fun t : ℝ ↦
        |TauCeti.heatCauchyPotential
            (radialInitialData E (prescribedAverageProfile E p q m)) t 0 -
          (c * (mellinA E m * Real.sin (m * Real.log √(4 * t)) +
            mellinB E m * Real.cos (m * Real.log √(4 * t))) + d)|) =
      fun t : ℝ ↦ |c| *
        |TauCeti.heatCauchyPotential φ₁ t 0 -
          (mellinA E m * Real.sin (m * Real.log √(4 * t)) +
            mellinB E m * Real.cos (m * Real.log √(4 * t)))| := by
    ext t
    rw [hlin t, ← abs_mul]
    congr 1
    ring
  change Tendsto (fun t : ℝ ↦
    |TauCeti.heatCauchyPotential
        (radialInitialData E (prescribedAverageProfile E p q m)) t 0 -
      (c * (mellinA E m * Real.sin (m * Real.log √(4 * t)) +
        mellinB E m * Real.cos (m * Real.log √(4 * t))) + d)|) atTop (𝓝 0)
  rw [heq]
  have hmul := (tendsto_heat_modelLogRadialProfile_sub (E := E) m).const_mul |c|
  simpa only [mul_zero] using hmul

/-- Lower ball-average oscillation of `prescribedAverageProfile E p q m` equals `p` when
`p ≤ q` and `m > 0`. -/
theorem oscP_prescribedAverageProfile {p q m : ℝ} (hpq : p ≤ q) (hm : 0 < m) :
    oscP (radialInitialData E (prescribedAverageProfile E p q m)) = p := by
  rw [oscP_eq_of_eqOn_Ici fun τ hτ ↦ originBallAverage_prescribedAverageProfile (E := E) p q m hτ]
  have h := liminf_sin_cos_mul_log_add_one hm ((q - p) / 2) 0 ((q + p) / 2)
  have hsq : √(((q - p) / 2) ^ 2 + 0 ^ 2) = (q - p) / 2 := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
  rw [hsq] at h
  have heq : (q + p) / 2 - (q - p) / 2 = p := by ring
  rw [heq] at h
  simpa using h

/-- Upper ball-average oscillation of `prescribedAverageProfile E p q m` equals `q` when
`p ≤ q` and `m > 0`. -/
theorem oscQ_prescribedAverageProfile {p q m : ℝ} (hpq : p ≤ q) (hm : 0 < m) :
    oscQ (radialInitialData E (prescribedAverageProfile E p q m)) = q := by
  rw [oscQ_eq_of_eqOn_Ici fun τ hτ ↦ originBallAverage_prescribedAverageProfile (E := E) p q m hτ]
  have h := limsup_sin_cos_mul_log_add_one hm ((q - p) / 2) 0 ((q + p) / 2)
  have hsq : √(((q - p) / 2) ^ 2 + 0 ^ 2) = (q - p) / 2 := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
  rw [hsq] at h
  have heq : (q + p) / 2 + (q - p) / 2 = q := by ring
  rw [heq] at h
  simpa using h

private lemma tendsto_heat_prescribedAverageProfile_sub_lincomb (p q m : ℝ) :
    Tendsto (fun t : ℝ ↦
      |TauCeti.heatCauchyPotential
          (radialInitialData E (prescribedAverageProfile E p q m)) t 0 -
        ((((q - p) / 2) * mellinA E m) * Real.sin (m * Real.log √(4 * t)) +
          (((q - p) / 2) * mellinB E m) * Real.cos (m * Real.log √(4 * t)) +
          (q + p) / 2)|)
      atTop (𝓝 0) := by
  refine (tendsto_heat_prescribedAverageProfile_sub (E := E) p q m).congr fun t ↦ ?_
  congr 1; ring

/-- Lower origin heat-potential oscillation of `prescribedAverageProfile E p q m` when `p ≤ q`
and `m > 0`. -/
theorem oscAlpha_prescribedAverageProfile {p q m : ℝ} (hpq : p ≤ q) (hm : 0 < m) :
    oscAlpha (radialInitialData E (prescribedAverageProfile E p q m)) =
      (q + p) / 2 - ((q - p) / 2) * √(mellinA E m ^ 2 + mellinB E m ^ 2) := by
  rw [oscAlpha_apply]
  let a : ℝ := ((q - p) / 2) * mellinA E m
  let b : ℝ := ((q - p) / 2) * mellinB E m
  let c : ℝ := (q + p) / 2
  rw [liminf_eq_of_tendsto_abs_sub_zero
      (tendsto_heat_prescribedAverageProfile_sub_lincomb (E := E) p q m)
      (eventually_abs_sin_cos_mul_log_sqrt_four_mul_le m a b c),
    liminf_sin_cos_mul_log_sqrt_four_mul hm a b c]
  have hsq : √(a ^ 2 + b ^ 2) = ((q - p) / 2) * √(mellinA E m ^ 2 + mellinB E m ^ 2) := by
    rw [show a ^ 2 + b ^ 2 = ((q - p) / 2) ^ 2 * (mellinA E m ^ 2 + mellinB E m ^ 2) by
        dsimp only [a, b]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [hsq]

/-- Upper origin heat-potential oscillation of `prescribedAverageProfile E p q m` when `p ≤ q`
and `m > 0`. -/
theorem oscBeta_prescribedAverageProfile {p q m : ℝ} (hpq : p ≤ q) (hm : 0 < m) :
    oscBeta (radialInitialData E (prescribedAverageProfile E p q m)) =
      (q + p) / 2 + ((q - p) / 2) * √(mellinA E m ^ 2 + mellinB E m ^ 2) := by
  rw [oscBeta_apply]
  let a : ℝ := ((q - p) / 2) * mellinA E m
  let b : ℝ := ((q - p) / 2) * mellinB E m
  let c : ℝ := (q + p) / 2
  rw [limsup_eq_of_tendsto_abs_sub_zero
      (tendsto_heat_prescribedAverageProfile_sub_lincomb (E := E) p q m)
      (eventually_abs_sin_cos_mul_log_sqrt_four_mul_le m a b c),
    limsup_sin_cos_mul_log_sqrt_four_mul hm a b c]
  have hsq : √(a ^ 2 + b ^ 2) = ((q - p) / 2) * √(mellinA E m ^ 2 + mellinB E m ^ 2) := by
    rw [show a ^ 2 + b ^ 2 = ((q - p) / 2) ^ 2 * (mellinA E m ^ 2 + mellinB E m ^ 2) by
        dsimp only [a, b]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [hsq]

private theorem thm_main_1_explicit_aux {p α β q : ℝ} (hpq : p < q) (hαβ : α < β)
    (hgap : β - α < q - p) (hsym : p + q = α + β) :
    ∃ m > 0,
      mellinA E m ^ 2 + mellinB E m ^ 2 = ((β - α) / (q - p)) ^ 2 ∧
      ((β - α) / (q - p)) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      Continuous (radialInitialData E (prescribedAverageProfile E p q m)) ∧
      MemLp (radialInitialData E (prescribedAverageProfile E p q m)) ⊤ (volume : Measure E) ∧
      oscP (radialInitialData E (prescribedAverageProfile E p q m)) = p ∧
      oscAlpha (radialInitialData E (prescribedAverageProfile E p q m)) = α ∧
      oscBeta (radialInitialData E (prescribedAverageProfile E p q m)) = β ∧
      oscQ (radialInitialData E (prescribedAverageProfile E p q m)) = q := by
  have hqp_pos : 0 < q - p := sub_pos.mpr hpq
  have hβα_pos : 0 < β - α := sub_pos.mpr hαβ
  have hγ_pos : 0 < (β - α) / (q - p) := div_pos hβα_pos hqp_pos
  have hγ_lt : (β - α) / (q - p) < 1 := (div_lt_one hqp_pos).mpr hgap
  have hγ_mem : (β - α) / (q - p) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ_pos, hγ_lt⟩
  have hγ2_mem : ((β - α) / (q - p)) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos hγ_pos, by nlinarith⟩
  obtain ⟨m, hm, hsqrt⟩ := exists_pos_mellinA_mellinB_sqrt_eq E hγ_mem
  have hsq : mellinA E m ^ 2 + mellinB E m ^ 2 = ((β - α) / (q - p)) ^ 2 := by
    rw [← hsqrt, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine ⟨m, hm, hsq, hγ2_mem,
    continuous_radialInitialData_prescribedAverageProfile p q m,
    memLp_radialInitialData_prescribedAverageProfile_top p q m,
    oscP_prescribedAverageProfile hpq.le hm, ?_, ?_, oscQ_prescribedAverageProfile hpq.le hm⟩
  · rw [oscAlpha_prescribedAverageProfile hpq.le hm, hsqrt, add_comm q p, hsym]
    field_simp [hqp_pos.ne']
    ring
  · rw [oscBeta_prescribedAverageProfile hpq.le hm, hsqrt, add_comm q p, hsym]
    field_simp [hqp_pos.ne']
    ring

/-- Explicit frequency-witnessed prescription of `p < α < β < q` with `p + q = α + β` via
`prescribedAverageProfile E p q m`. -/
theorem thm_main_1_explicit {p α β q : ℝ} (hpα : p < α) (hαβ : α < β) (hβq : β < q)
    (hsym : p + q = α + β) :
    ∃ m > 0,
      mellinA E m ^ 2 + mellinB E m ^ 2 = ((β - α) / (q - p)) ^ 2 ∧
      ((β - α) / (q - p)) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      Continuous (radialInitialData E (prescribedAverageProfile E p q m)) ∧
      MemLp (radialInitialData E (prescribedAverageProfile E p q m)) ⊤ (volume : Measure E) ∧
      oscP (radialInitialData E (prescribedAverageProfile E p q m)) = p ∧
      oscAlpha (radialInitialData E (prescribedAverageProfile E p q m)) = α ∧
      oscBeta (radialInitialData E (prescribedAverageProfile E p q m)) = β ∧
      oscQ (radialInitialData E (prescribedAverageProfile E p q m)) = q :=
  thm_main_1_explicit_aux (hpα.trans (hαβ.trans hβq)) hαβ (by linarith) hsym

/-- Prescribing asymptotic oscillation `p < α < β < q` of the origin ball average and origin
Cauchy heat potential under the symmetry condition `p + q = α + β`. -/
theorem thm_main_1 {p α β q : ℝ} (hpα : p < α) (hαβ : α < β) (hβq : β < q)
    (hsym : p + q = α + β) :
    ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧
      MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E φ₀) ∧
      MemLp (radialInitialData E φ₀) ⊤ (volume : Measure E) ∧
      Filter.liminf (originBallAverage (radialInitialData E φ₀)) atTop = p ∧
      Filter.liminf (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0)
        atTop = α ∧
      Filter.limsup (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0)
        atTop = β ∧
      Filter.limsup (originBallAverage (radialInitialData E φ₀)) atTop = q := by
  obtain ⟨m, -, -, -, hcont, hmemLp, hP, hA, hB, hQ⟩ :=
    thm_main_1_explicit (E := E) hpα hαβ hβq hsym
  refine ⟨prescribedAverageProfile E p q m,
    continuousOn_prescribedAverageProfile p q m,
    memLp_prescribedAverageProfile_top p q m,
    hcont, hmemLp, ?_, ?_, ?_, ?_⟩
  · rwa [← oscP_def]
  · rwa [← oscAlpha_apply]
  · rwa [← oscBeta_apply]
  · rwa [← oscQ_def]

/-! ### Impossibility of `p < α = β < q` and three-number corollaries -/

/-- No continuous bounded initial datum `φ ∈ C^0(E) ∩ L^∞(E)` can realize strict ball-average
oscillation together with stabilization of the origin heat potential (`p < α = β < q`). -/
theorem not_exists_continuous_memLp_of_p_lt_alpha_eq_beta_lt_q :
    ¬∃ φ : E → ℝ,
      Continuous φ ∧
      MemLp φ ⊤ (volume : Measure E) ∧
      oscP φ < oscAlpha φ ∧ oscAlpha φ = oscBeta φ ∧ oscBeta φ < oscQ φ := by
  rintro ⟨φ, hφ_cont, hφ_bdd, hpα, hαβ, hβq⟩
  have hpq : oscP φ = oscQ φ := (oscAlpha_eq_oscBeta_iff hφ_cont hφ_bdd).mp hαβ
  linarith

/-- Three-number prescription from `p < α < β`, setting `q := α + β - p`. -/
theorem cor_2_left {p α β : ℝ} (hpα : p < α) (hαβ : α < β) :
    β < α + β - p ∧
      ∃ φ₀ : ℝ → ℝ,
        ContinuousOn φ₀ (Set.Ici 0) ∧
        MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
        Continuous (radialInitialData E φ₀) ∧
        MemLp (radialInitialData E φ₀) ⊤ (volume : Measure E) ∧
        oscP (radialInitialData E φ₀) = p ∧
        oscAlpha (radialInitialData E φ₀) = α ∧
        oscBeta (radialInitialData E φ₀) = β ∧
        oscQ (radialInitialData E φ₀) = α + β - p := by
  have hβq : β < α + β - p := by linarith
  obtain ⟨m, -, -, -, hcont, hmemLp, hP, hA, hB, hQ⟩ :=
    thm_main_1_explicit (E := E) hpα hαβ hβq (by ring)
  exact ⟨hβq, prescribedAverageProfile E p (α + β - p) m,
    continuousOn_prescribedAverageProfile p (α + β - p) m,
    memLp_prescribedAverageProfile_top p (α + β - p) m,
    hcont, hmemLp, hP, hA, hB, hQ⟩

/-- Three-number prescription from `α < β < q`, setting `p := α + β - q`. -/
theorem cor_2_right {α β q : ℝ} (hαβ : α < β) (hβq : β < q) :
    α + β - q < α ∧
      ∃ φ₀ : ℝ → ℝ,
        ContinuousOn φ₀ (Set.Ici 0) ∧
        MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
        Continuous (radialInitialData E φ₀) ∧
        MemLp (radialInitialData E φ₀) ⊤ (volume : Measure E) ∧
        oscP (radialInitialData E φ₀) = α + β - q ∧
        oscAlpha (radialInitialData E φ₀) = α ∧
        oscBeta (radialInitialData E φ₀) = β ∧
        oscQ (radialInitialData E φ₀) = q := by
  have hpα : α + β - q < α := by linarith
  obtain ⟨m, -, -, -, hcont, hmemLp, hP, hA, hB, hQ⟩ :=
    thm_main_1_explicit (E := E) hpα hαβ hβq (by ring)
  exact ⟨hpα, prescribedAverageProfile E (α + β - q) q m,
    continuousOn_prescribedAverageProfile (α + β - q) q m,
    memLp_prescribedAverageProfile_top (α + β - q) q m,
    hcont, hmemLp, hP, hA, hB, hQ⟩

/-- Three-number prescription from `p < α < q` with `α < (p + q) / 2`, setting
`β := p + q - α`. -/
theorem cor_3_left {p α q : ℝ} (hpα : p < α) (hαq : α < q) (hmid : α < (p + q) / 2) :
    α < p + q - α ∧ p + q - α < q ∧
      ∃ φ₀ : ℝ → ℝ,
        ContinuousOn φ₀ (Set.Ici 0) ∧
        MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
        Continuous (radialInitialData E φ₀) ∧
        MemLp (radialInitialData E φ₀) ⊤ (volume : Measure E) ∧
        oscP (radialInitialData E φ₀) = p ∧
        oscAlpha (radialInitialData E φ₀) = α ∧
        oscBeta (radialInitialData E φ₀) = p + q - α ∧
        oscQ (radialInitialData E φ₀) = q := by
  have hαβ : α < p + q - α := by linarith
  have hβq : p + q - α < q := by linarith
  obtain ⟨m, -, -, -, hcont, hmemLp, hP, hA, hB, hQ⟩ :=
    thm_main_1_explicit_aux (E := E) (hpα.trans hαq) hαβ (by linarith) (by ring)
  exact ⟨hαβ, hβq, prescribedAverageProfile E p q m,
    continuousOn_prescribedAverageProfile p q m,
    memLp_prescribedAverageProfile_top p q m,
    hcont, hmemLp, hP, hA, hB, hQ⟩

/-- Three-number prescription from `p < β < q` with `(p + q) / 2 < β`, setting
`α := p + q - β`. -/
theorem cor_3_right {p β q : ℝ} (hpβ : p < β) (hβq : β < q) (hmid : (p + q) / 2 < β) :
    p < p + q - β ∧ p + q - β < β ∧
      ∃ φ₀ : ℝ → ℝ,
        ContinuousOn φ₀ (Set.Ici 0) ∧
        MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
        Continuous (radialInitialData E φ₀) ∧
        MemLp (radialInitialData E φ₀) ⊤ (volume : Measure E) ∧
        oscP (radialInitialData E φ₀) = p ∧
        oscAlpha (radialInitialData E φ₀) = p + q - β ∧
        oscBeta (radialInitialData E φ₀) = β ∧
        oscQ (radialInitialData E φ₀) = q := by
  have hpα : p < p + q - β := by linarith
  have hαβ : p + q - β < β := by linarith
  obtain ⟨m, -, -, -, hcont, hmemLp, hP, hA, hB, hQ⟩ :=
    thm_main_1_explicit_aux (E := E) (hpβ.trans hβq) hαβ (by linarith) (by ring)
  exact ⟨hpα, hαβ, prescribedAverageProfile E p q m,
    continuousOn_prescribedAverageProfile p q m,
    memLp_prescribedAverageProfile_top p q m,
    hcont, hmemLp, hP, hA, hB, hQ⟩

end NontrivialAmbient

/-- Concrete closed-context witness for `thm_main_1` at `(-3, -1, 1, 3)` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem thm_main_1_euclideanSpace_fin_three :
    let E3 := EuclideanSpace ℝ (Fin 3)
    ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧
      MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E3 φ₀) ∧
      MemLp (radialInitialData E3 φ₀) ⊤ (volume : Measure E3) ∧
      Filter.liminf (originBallAverage (radialInitialData E3 φ₀)) atTop = -3 ∧
      Filter.liminf (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E3 φ₀) t 0) atTop =
        -1 ∧
      Filter.limsup (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E3 φ₀) t 0) atTop =
        1 ∧
      Filter.limsup (originBallAverage (radialInitialData E3 φ₀)) atTop = 3 :=
  thm_main_1 (E := EuclideanSpace ℝ (Fin 3)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2103_06448

end

end

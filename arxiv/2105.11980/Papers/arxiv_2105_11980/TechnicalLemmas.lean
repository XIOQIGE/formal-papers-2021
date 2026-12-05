module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Polekhin, "The Spherical
   Kapitza-Whitney Pendulum", arXiv:2105.11980, https://arxiv.org/abs/2105.11980, DOI:
   https://doi.org/10.1134/s1560354722010075. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11980.EquationsOfMotion
public import Papers.arxiv_2105_11980.HemisphereBlock

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Technical Lemmas and Smooth Spatial Cutoffs for the Kapitza–Whitney Pendulum

This module formalizes Section 5 (Lemmas 1–4) of Ivan Polekhin, *The Spherical Kapitza-Whitney
Pendulum* (`arXiv:2105.11980`) together with the global $C^1$ spatial cutoff extensions needed to
apply isolating-block periodic-orbit continuation and finite-time periodic averaging:

1. **Boundary concavity and momentum-dissipation algebraic identities**: exact algebraic
   expansions for `rodHeightSecondDerivExpr` and `momentumEnergyDerivExpr` along `modifiedField`,
   `averagedField`, `unforcedPendulumField`, and their convex homotopy combinations.
2. **Lemmas 1–4 (`main.tex` lines 350–400)**: uniform choice of $\delta \in (0, 1)$ and $c > 0$
   ensuring strictly negative second derivative of $\cos\theta\sin\varphi$ at grazing points
   ($\cos\theta\sin\varphi = \delta$, $(\cos\theta\sin\varphi)' = 0$) and strictly negative first
   derivative of $\frac{1}{2}(p_\theta^2 + p_\varphi^2/\cos^2\theta)$ on the sphere
   $\frac{1}{2}(p_\theta^2 + p_\varphi^2/\cos^2\theta) = c^2$ for both the modified system
   `\eqref{eq6}`, the averaged system `\eqref{eq8}`, and the homotopy to `unforcedPendulumField`.
   Note that Lemmas 1 and 3 hold without assuming an upper momentum bound $c^2$ because the
   quadratic momentum contribution $-(p_\theta^2 + p_\varphi^2/\cos^2\theta)\delta$ is always
   nonpositive for $\delta > 0$.
3. **Smooth spatial cutoff extensions**: $C^\infty$ compactly supported cutoff `blockCutoff c δ`
   equal to $1$ on an open neighborhood `hemisphereSafeOpen c δ` of `closedHemisphereBlock c δ`,
   yielding globally $C^1$, uniformly bounded, uniformly spatially Lipschitz extensions
   `blockCutField` and `blockCutTwoTimeField` whose fast-time average equals
   `blockCutField c δ (averagedField μ a T Px Pz)`.

## Main declarations

- `Papers.arxiv_2105_11980.rodHeightSecondDerivExpr`,
  `Papers.arxiv_2105_11980.momentumEnergyDerivExpr`.
- `Papers.arxiv_2105_11980.lemma1_modified_second_deriv`,
  `Papers.arxiv_2105_11980.lemma2_modified_momentum_deriv`,
  `Papers.arxiv_2105_11980.lemma3_averaged_second_deriv`,
  `Papers.arxiv_2105_11980.lemma4_averaged_momentum_deriv`.
- `Papers.arxiv_2105_11980.exists_delta_and_c_for_systems`.
- `Papers.arxiv_2105_11980.blockRadiusSq`, `Papers.arxiv_2105_11980.hemisphereSafeOpen`,
  `Papers.arxiv_2105_11980.blockCutoff`, `Papers.arxiv_2105_11980.blockCutField`,
  `Papers.arxiv_2105_11980.modifiedTwoTimeField`,
  `Papers.arxiv_2105_11980.blockCutTwoTimeField`,
  `Papers.arxiv_2105_11980.contDiff_blockCutField`,
  `Papers.arxiv_2105_11980.contDiff_blockCutTwoTimeField`,
  `Papers.arxiv_2105_11980.periodTimeAverage_blockCutTwoTimeField`,
  `Papers.arxiv_2105_11980.exists_uniform_bounds_blockCutTwoTimeField`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2105.11980`).
- Section 4 (`\section{Technical Lemmas}`, `lines 348–400`, cited as Section 5 in `main.tex:162`):
  - Lemma 1 (`lines 350–373`): `lemma1_modified_second_deriv` (generalized without redundant $c^2$
    momentum bound).
  - Lemma 2 (`lines 375–393`): `lemma2_modified_momentum_deriv`.
  - Lemma 3 (`lines 394–397`): `lemma3_averaged_second_deriv` (generalized without redundant $c^2$
    momentum bound).
  - Lemma 4 (`lines 398–400`): `lemma4_averaged_momentum_deriv`.
-/

@[expose] public section

namespace Papers.arxiv_2105_11980

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff

/-! ## 1. Algebraic Boundary Identities -/

section AlgebraicIdentities

/-- Second-derivative expression of `cos θ sin φ` along a kinematic vector field `v` at `q`. -/
noncomputable def rodHeightSecondDerivExpr (v q : PhasePoint) : ℝ :=
  -(v 2) * Real.sin (q 0) * Real.sin (q 1) + (v 3 / Real.cos (q 0)) * Real.cos (q 1) -
    q 2 ^ 2 * Real.cos (q 0) * Real.sin (q 1) - q 3 ^ 2 * Real.sin (q 1) / Real.cos (q 0) ^ 3

theorem rodHeightSecondDerivExpr_def (v q : PhasePoint) :
    rodHeightSecondDerivExpr v q = -(v 2) * Real.sin (q 0) * Real.sin (q 1) +
      (v 3 / Real.cos (q 0)) * Real.cos (q 1) - q 2 ^ 2 * Real.cos (q 0) * Real.sin (q 1) -
      q 3 ^ 2 * Real.sin (q 1) / Real.cos (q 0) ^ 3 := rfl

/-- First-derivative expression of `(p_θ^2 + p_φ^2 / cos^2 θ) / 2` along `v` at `q`. -/
noncomputable def momentumEnergyDerivExpr (v q : PhasePoint) : ℝ :=
  q 2 * v 2 + q 3 * v 3 / Real.cos (q 0) ^ 2 +
    q 3 ^ 2 * Real.sin (q 0) * v 0 / Real.cos (q 0) ^ 3

theorem momentumEnergyDerivExpr_def (v q : PhasePoint) :
    momentumEnergyDerivExpr v q = q 2 * v 2 + q 3 * v 3 / Real.cos (q 0) ^ 2 +
      q 3 ^ 2 * Real.sin (q 0) * v 0 / Real.cos (q 0) ^ 3 := rfl

/-- Convex combination law for `rodHeightSecondDerivExpr`. -/
theorem rodHeightSecondDerivExpr_convex_combo (lam : ℝ) (v₀ v₁ q : PhasePoint) :
    rodHeightSecondDerivExpr ((1 - lam) • v₀ + lam • v₁) q =
      (1 - lam) * rodHeightSecondDerivExpr v₀ q + lam * rodHeightSecondDerivExpr v₁ q := by
  simp only [rodHeightSecondDerivExpr_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Convex combination law for `momentumEnergyDerivExpr`. -/
theorem momentumEnergyDerivExpr_convex_combo (lam : ℝ) (v₀ v₁ q : PhasePoint) :
    momentumEnergyDerivExpr ((1 - lam) • v₀ + lam • v₁) q =
      (1 - lam) * momentumEnergyDerivExpr v₀ q + lam * momentumEnergyDerivExpr v₁ q := by
  simp only [momentumEnergyDerivExpr_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Exact simplified form of `rodHeightSecondDerivExpr` for `modifiedFieldWithChi` when `χ q = 0`
and `cos (q 0) ≠ 0`. -/
theorem rodHeightSecondDerivExpr_modifiedFieldWithChi_of_chi_zero {μ : ℝ} {χ : PhasePoint → ℝ}
    {hDot Px Pz : ℝ → ℝ} {t : ℝ} {q : PhasePoint} (hχ : χ q = 0) (hcos : Real.cos (q 0) ≠ 0) :
    rodHeightSecondDerivExpr (modifiedFieldWithChi μ χ hDot Px Pz t q) q =
      -1 + rodHeight (q 0) (q 1) * (rodHeight (q 0) (q 1) -
          Px t * Real.cos (q 0) * Real.cos (q 1) - Pz t * Real.sin (q 0) +
          hDot t ^ 2 * (Real.cos (q 1) ^ 2 + Real.sin (q 0) ^ 2 * Real.sin (q 1) ^ 2) -
          (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2)) -
        μ * (-(q 2) * Real.sin (q 0) * Real.sin (q 1) +
          (q 3 / Real.cos (q 0)) * Real.cos (q 1)) := by
  rw [rodHeightSecondDerivExpr_def, modifiedFieldWithChi_of_chi_eq_zero hχ hcos,
    mkPhasePoint_two, mkPhasePoint_three, rodHeight_def]
  field_simp [hcos]
  linear_combination
    (q 3 ^ 2 * Real.sin (q 1) -
        Real.cos (q 0) ^ 2 * hDot t ^ 2 * Real.cos (q 1) ^ 2 * Real.sin (q 1) +
        Real.cos (q 0) ^ 3 * Real.cos (q 1) * Real.sin (q 1) * Px t -
        Real.cos (q 0) ^ 3 * Real.sin (q 1) ^ 2) * Real.sin_sq_add_cos_sq (q 0) +
      (-Real.cos (q 0) ^ 3) * Real.sin_sq_add_cos_sq (q 1)

/-- Exact simplified form of `momentumEnergyDerivExpr` for `modifiedFieldWithChi` when `χ q = 0`
and `cos (q 0) ≠ 0`. -/
theorem momentumEnergyDerivExpr_modifiedFieldWithChi_of_chi_zero {μ : ℝ} {χ : PhasePoint → ℝ}
    {hDot Px Pz : ℝ → ℝ} {t : ℝ} {q : PhasePoint} (hχ : χ q = 0) (hcos : Real.cos (q 0) ≠ 0) :
    momentumEnergyDerivExpr (modifiedFieldWithChi μ χ hDot Px Pz t q) q =
      -2 * μ * momentumEnergy (q 0) (q 2) (q 3) +
        q 2 * (Real.sin (q 0) * Real.sin (q 1) - Px t * Real.sin (q 0) * Real.cos (q 1) +
          Pz t * Real.cos (q 0) -
          hDot t ^ 2 * Real.sin (q 0) * Real.cos (q 0) * Real.sin (q 1) ^ 2) +
        (q 3 / Real.cos (q 0)) * (-Real.cos (q 1) - Px t * Real.sin (q 1) +
          hDot t ^ 2 * Real.cos (q 0) * Real.cos (q 1) * Real.sin (q 1)) := by
  rw [momentumEnergyDerivExpr_def, modifiedFieldWithChi_of_chi_eq_zero hχ hcos,
    mkPhasePoint_zero, mkPhasePoint_two, mkPhasePoint_three, momentumEnergy_def]
  field_simp [hcos]
  linear_combination
    (-hDot t ^ 2 * q 3 * Real.cos (q 0) * Real.cos (q 1) * Real.sin (q 1)) *
      Real.sin_sq_add_cos_sq (q 0)

private lemma averagedField_eq_modifiedFieldWithChi_zero (μ a T : ℝ)
    (Px Pz : ℝ → ℝ) (s : ℝ) {q : PhasePoint} (hcos : Real.cos (q 0) ≠ 0) :
    averagedField μ a T Px Pz s q =
      modifiedFieldWithChi μ (fun _ ↦ 0) (fun _ ↦ Real.sqrt (1 / 2) * a * (2 * Real.pi / T))
        Px Pz s q := by
  rw [modifiedFieldWithChi_of_chi_eq_zero rfl hcos, averagedField_def]
  have hsq : (Real.sqrt (1 / 2) * a * (2 * Real.pi / T)) ^ 2 =
      (1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine phasePoint_ext rfl rfl ?_ ?_
  · simp only [mkPhasePoint_two, averagedField_two]; rw [hsq]
  · simp only [mkPhasePoint_three, averagedField_three]; rw [hsq]

private lemma unforcedPendulumField_eq_modifiedFieldWithChi_zero (μ : ℝ) {q : PhasePoint}
    (hcos : Real.cos (q 0) ≠ 0) :
    unforcedPendulumField μ q =
      modifiedFieldWithChi μ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 0 q := by
  rw [modifiedFieldWithChi_of_chi_eq_zero rfl hcos]
  refine phasePoint_ext (by simp) (by simp) ?_ ?_ <;> simp

private lemma rodHeightSecondDerivExpr_bound_of_chi_zero {μ δ M_Px M_Pz K_hd : ℝ}
    {χ : PhasePoint → ℝ} {hDot Px Pz : ℝ → ℝ} {t : ℝ} {q : PhasePoint}
    (hχ : χ q = 0) (hδ : 0 < δ) (hrod : rodHeight (q 0) (q 1) = δ)
    (hvel : -(q 2) * Real.sin (q 0) * Real.sin (q 1) +
      (q 3 / Real.cos (q 0)) * Real.cos (q 1) = 0)
    (hPx : |Px t| ≤ M_Px) (hPz : |Pz t| ≤ M_Pz) (hhd : hDot t ^ 2 ≤ K_hd) :
    rodHeightSecondDerivExpr (modifiedFieldWithChi μ χ hDot Px Pz t q) q ≤
      -1 + δ * (1 + M_Px + M_Pz + K_hd) := by
  have hcos : Real.cos (q 0) ≠ 0 := cos_ne_zero_of_pos_le_rodHeight hδ hrod.ge
  rw [rodHeightSecondDerivExpr_modifiedFieldWithChi_of_chi_zero hχ hcos, hrod, hvel, mul_zero,
    sub_zero]
  have h1 : Real.cos (q 0) * Real.cos (q 1) ≤ 1 := by
    nlinarith [Real.abs_cos_le_one (q 0), Real.abs_cos_le_one (q 1),
      abs_le.mp (Real.abs_cos_le_one (q 0)), abs_le.mp (Real.abs_cos_le_one (q 1))]
  have hPx_le : -(Px t * Real.cos (q 0) * Real.cos (q 1)) ≤ M_Px := by
    have ha : |-(Px t * Real.cos (q 0) * Real.cos (q 1))| ≤ M_Px := by
      rw [abs_neg, abs_mul, abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one (q 1))).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (q 0))).trans hPx)
    exact (le_abs_self _).trans ha
  have hPz_le : -(Pz t * Real.sin (q 0)) ≤ M_Pz := by
    have ha : |-(Pz t * Real.sin (q 0))| ≤ M_Pz := by
      rw [abs_neg, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one (q 0))).trans hPz
    exact (le_abs_self _).trans ha
  have hhd_fac : Real.cos (q 1) ^ 2 + Real.sin (q 0) ^ 2 * Real.sin (q 1) ^ 2 ≤ 1 := by
    have hs0 : Real.sin (q 0) ^ 2 ≤ 1 := Real.sin_sq_le_one (q 0)
    nlinarith [Real.sin_sq_add_cos_sq (q 1), sq_nonneg (Real.sin (q 1))]
  have hhd_le : hDot t ^ 2 * (Real.cos (q 1) ^ 2 + Real.sin (q 0) ^ 2 * Real.sin (q 1) ^ 2) ≤
      K_hd := (mul_le_of_le_one_right (sq_nonneg _) hhd_fac).trans hhd
  have hmom_nn : 0 ≤ q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2 := by positivity
  have hδ1 : δ ≤ 1 := hrod ▸ (le_abs_self _).trans (abs_rodHeight_le_one (q 0) (q 1))
  have hbr : δ - Px t * Real.cos (q 0) * Real.cos (q 1) - Pz t * Real.sin (q 0) +
      hDot t ^ 2 * (Real.cos (q 1) ^ 2 + Real.sin (q 0) ^ 2 * Real.sin (q 1) ^ 2) -
      (q 2 ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) ≤ 1 + M_Px + M_Pz + K_hd := by linarith
  linarith [mul_le_mul_of_nonneg_left hbr hδ.le]

private lemma momentumEnergyDerivExpr_bound_of_chi_zero {μ c M_Px M_Pz K_hd : ℝ}
    {χ : PhasePoint → ℝ} {hDot Px Pz : ℝ → ℝ} {t : ℝ} {q : PhasePoint}
    (hχ : χ q = 0) (hc : 0 ≤ c) (hcos : Real.cos (q 0) ≠ 0)
    (hmom : momentumEnergy (q 0) (q 2) (q 3) = c ^ 2)
    (hPx : |Px t| ≤ M_Px) (hPz : |Pz t| ≤ M_Pz) (hhd : hDot t ^ 2 ≤ K_hd) :
    momentumEnergyDerivExpr (modifiedFieldWithChi μ χ hDot Px Pz t q) q ≤
      -2 * μ * c ^ 2 + Real.sqrt 2 * c * (2 + 2 * M_Px + M_Pz + 2 * K_hd) := by
  rw [momentumEnergyDerivExpr_modifiedFieldWithChi_of_chi_zero hχ hcos, hmom]
  have hsum : q 2 ^ 2 + (q 3 / Real.cos (q 0)) ^ 2 = 2 * c ^ 2 := by
    rw [momentumEnergy_def, ← div_pow] at hmom; linarith
  have hq2_abs : |q 2| ≤ Real.sqrt 2 * c := by
    have hsq : |q 2| ^ 2 ≤ (Real.sqrt 2 * c) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
      linarith [sq_nonneg (q 3 / Real.cos (q 0))]
    nlinarith [abs_nonneg (q 2), Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) hc]
  have hq3_abs : |q 3 / Real.cos (q 0)| ≤ Real.sqrt 2 * c := by
    have hsq : |q 3 / Real.cos (q 0)| ^ 2 ≤ (Real.sqrt 2 * c) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
      linarith [sq_nonneg (q 2)]
    nlinarith [abs_nonneg (q 3 / Real.cos (q 0)), Real.sqrt_nonneg 2,
      mul_nonneg (Real.sqrt_nonneg 2) hc]
  have hb1 : |Real.sin (q 0) * Real.sin (q 1) - Px t * Real.sin (q 0) * Real.cos (q 1) +
      Pz t * Real.cos (q 0) - hDot t ^ 2 * Real.sin (q 0) * Real.cos (q 0) * Real.sin (q 1) ^ 2| ≤
      1 + M_Px + M_Pz + K_hd := by
    have hs1 : |Real.sin (q 0) * Real.sin (q 1)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (Real.abs_sin_le_one _)
    have hs2 : |Px t * Real.sin (q 0) * Real.cos (q 1)| ≤ M_Px := by
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hPx)
    have hs3 : |Pz t * Real.cos (q 0)| ≤ M_Pz := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hPz
    have hs4 : |hDot t ^ 2 * Real.sin (q 0) * Real.cos (q 0) * Real.sin (q 1) ^ 2| ≤ K_hd := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (hDot t)),
        abs_of_nonneg (sq_nonneg (Real.sin (q 1)))]
      exact (mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)).trans
        ((mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
          ((mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sin_le_one _)).trans hhd))
    calc |Real.sin (q 0) * Real.sin (q 1) - Px t * Real.sin (q 0) * Real.cos (q 1) +
          Pz t * Real.cos (q 0) -
          hDot t ^ 2 * Real.sin (q 0) * Real.cos (q 0) * Real.sin (q 1) ^ 2|
      _ ≤ |Real.sin (q 0) * Real.sin (q 1) - Px t * Real.sin (q 0) * Real.cos (q 1) +
            Pz t * Real.cos (q 0)| +
          |hDot t ^ 2 * Real.sin (q 0) * Real.cos (q 0) * Real.sin (q 1) ^ 2| := abs_sub _ _
      _ ≤ |Real.sin (q 0) * Real.sin (q 1) - Px t * Real.sin (q 0) * Real.cos (q 1)| +
          |Pz t * Real.cos (q 0)| + K_hd := by
            gcongr; exact abs_add_le _ _
      _ ≤ (|Real.sin (q 0) * Real.sin (q 1)| + |Px t * Real.sin (q 0) * Real.cos (q 1)|) +
          M_Pz + K_hd := by gcongr; exact abs_sub _ _
      _ ≤ 1 + M_Px + M_Pz + K_hd := by linarith
  have hb2 : |-Real.cos (q 1) - Px t * Real.sin (q 1) +
      hDot t ^ 2 * Real.cos (q 0) * Real.cos (q 1) * Real.sin (q 1)| ≤ 1 + M_Px + K_hd := by
    have ht2 : |Px t * Real.sin (q 1)| ≤ M_Px := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hPx
    have ht3 : |hDot t ^ 2 * Real.cos (q 0) * Real.cos (q 1) * Real.sin (q 1)| ≤ K_hd := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
        ((mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
          ((mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)).trans hhd))
    calc |-Real.cos (q 1) - Px t * Real.sin (q 1) +
          hDot t ^ 2 * Real.cos (q 0) * Real.cos (q 1) * Real.sin (q 1)|
      _ ≤ |-Real.cos (q 1) - Px t * Real.sin (q 1)| +
          |hDot t ^ 2 * Real.cos (q 0) * Real.cos (q 1) * Real.sin (q 1)| := abs_add_le _ _
      _ ≤ (|-Real.cos (q 1)| + |Px t * Real.sin (q 1)|) + K_hd := by
            gcongr; exact abs_sub _ _
      _ ≤ (1 + M_Px) + K_hd := by rw [abs_neg]; gcongr; exact Real.abs_cos_le_one _
      _ = 1 + M_Px + K_hd := by ring
  have ht1 : q 2 * (Real.sin (q 0) * Real.sin (q 1) - Px t * Real.sin (q 0) * Real.cos (q 1) +
      Pz t * Real.cos (q 0) -
      hDot t ^ 2 * Real.sin (q 0) * Real.cos (q 0) * Real.sin (q 1) ^ 2) ≤
      Real.sqrt 2 * c * (1 + M_Px + M_Pz + K_hd) :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hq2_abs hb1 (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) hc))
  have ht2 : (q 3 / Real.cos (q 0)) * (-Real.cos (q 1) - Px t * Real.sin (q 1) +
      hDot t ^ 2 * Real.cos (q 0) * Real.cos (q 1) * Real.sin (q 1)) ≤
      Real.sqrt 2 * c * (1 + M_Px + K_hd) :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hq3_abs hb2 (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) hc))
  linarith

end AlgebraicIdentities

/-! ## 2. Technical Lemmas 1–4 and Shared Parameter Selection -/

section TechnicalLemmas

private lemma periodic_continuous_abs_bound {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) T) (f := f) hf_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  let σ := Int.fract (t / T) * T
  have hσ : σ ∈ Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T t hT)
  have hshift := (hf_per.zsmul ⌊t / T⌋) σ
  rw [Int.fract_div_mul_self_add_zsmul_eq T t hT.ne'] at hshift
  rw [hshift]
  exact (hM σ hσ).trans (le_max_left _ _)

private lemma choose_delta_and_c {μ a T : ℝ} {Px Pz : ℝ → ℝ} (hμ : 0 < μ) (hT : 0 < T)
    (hPx_cont : Continuous Px) (hPz_cont : Continuous Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ c > 0, ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∃ M_Px ≥ 0, ∃ M_Pz ≥ 0,
        (∀ t, |Px t| ≤ M_Px) ∧ (∀ t, |Pz t| ≤ M_Pz) ∧
        δ * (1 + M_Px + M_Pz + a ^ 2 * (2 * Real.pi / T) ^ 2) < 1 ∧
        Real.sqrt 2 * c * (2 + 2 * M_Px + M_Pz + 2 * (a ^ 2 * (2 * Real.pi / T) ^ 2)) <
          2 * μ * c ^ 2 := by
  obtain ⟨M_Px, hMPx0, hMPx⟩ := periodic_continuous_abs_bound hT hPx_cont hPx_per
  obtain ⟨M_Pz, hMPz0, hMPz⟩ := periodic_continuous_abs_bound hT hPz_cont hPz_per
  let K_hd : ℝ := a ^ 2 * (2 * Real.pi / T) ^ 2
  have hK_nn : 0 ≤ K_hd := by positivity
  let A_d : ℝ := 1 + M_Px + M_Pz + K_hd
  have hA_d : 1 ≤ A_d := by dsimp [A_d]; linarith
  let B_c : ℝ := 2 + 2 * M_Px + M_Pz + 2 * K_hd
  have hB_c : 0 < B_c := by dsimp [B_c]; linarith
  let δ : ℝ := 1 / (2 * A_d)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hδ_lt : δ * A_d < 1 := by
    dsimp [δ]; rw [one_div, inv_mul_eq_div, div_lt_one (by linarith)]; linarith
  let c : ℝ := (Real.sqrt 2 * B_c + 1) / (2 * μ)
  have hc0 : 0 < c := by positivity
  have hc_lt : Real.sqrt 2 * c * B_c < 2 * μ * c ^ 2 := by
    have hmul : Real.sqrt 2 * B_c < 2 * μ * c := by
      dsimp [c]; field_simp [hμ.ne']; linarith
    calc Real.sqrt 2 * c * B_c = c * (Real.sqrt 2 * B_c) := by ring
      _ < c * (2 * μ * c) := mul_lt_mul_of_pos_left hmul hc0
      _ = 2 * μ * c ^ 2 := by ring
  exact ⟨c, hc0, δ, ⟨hδ0, hδ1⟩, M_Px, hMPx0, M_Pz, hMPz0, hMPx, hMPz, hδ_lt, hc_lt⟩

/-- Algebraic boundary concavity inequality (`rodHeightSecondDerivExpr < 0`) for
`modifiedField`. -/
theorem rodHeightSecondDerivExpr_modifiedField_lt {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hT : 0 < T) (hPx_cont : Continuous Px) (hPz_cont : Continuous Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (c Δ ε t₀ : ℝ), 0 < Δ → ∀ q : PhasePoint,
      rodHeight (q 0) (q 1) = δ →
      -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1) = 0 →
      rodHeightSecondDerivExpr (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t₀ q) q < 0 := by
  obtain ⟨M_Px, hMPx0, hMPx⟩ := periodic_continuous_abs_bound hT hPx_cont hPx_per
  obtain ⟨M_Pz, hMPz0, hMPz⟩ := periodic_continuous_abs_bound hT hPz_cont hPz_per
  let A_d : ℝ := 1 + M_Px + M_Pz + a ^ 2 * (2 * Real.pi / T) ^ 2
  have hA_d : 1 ≤ A_d := by
    have hsq1 : 0 ≤ a ^ 2 := sq_nonneg a
    have hsq2 : 0 ≤ (2 * Real.pi / T) ^ 2 := sq_nonneg (2 * Real.pi / T)
    dsimp [A_d]; linarith [mul_nonneg hsq1 hsq2]
  refine ⟨1 / (2 * A_d), ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩,
    fun c Δ ε t₀ hΔ q hrod hvel ↦ ?_⟩
  rw [modifiedField_apply]
  have hbd := rodHeightSecondDerivExpr_bound_of_chi_zero (μ := μ)
    (χ := chiCutoff c (1 / (2 * A_d)) Δ) (hDot := pivotVelocity a T ε) (Px := Px) (Pz := Pz)
    (t := t₀) (chiCutoff_eq_zero_of_sigma hΔ (by rw [hrod, sub_self, abs_zero]; exact hΔ.le))
    (by positivity) hrod hvel (hMPx t₀) (hMPz t₀) (sq_pivotVelocity_le a T ε t₀)
  have hlt : (1 / (2 * A_d)) * A_d < 1 := by
    rw [one_div, inv_mul_eq_div, div_lt_one (by linarith)]; linarith
  linarith

/-- **Lemma 1 (`main.tex` lines 350–373)**: for the modified system `\eqref{eq6}`, there exists
$\delta \in (0, 1)$ (independent of $c$, $\Delta > 0$, $\varepsilon$, and $t_0$) such that any
local solution tangent to $\cos\theta\sin\varphi = \delta$ at $t_0$ satisfies
$\left.\frac{d^2}{dt^2}(\cos\theta(t)\sin\varphi(t))\right|_{t=t_0} < 0$.
(The result holds without needing a momentum energy upper bound $c^2$.) -/
theorem lemma1_modified_second_deriv {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hT : 0 < T) (hPx_cont : Continuous Px) (hPz_cont : Continuous Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (c Δ ε t₀ : ℝ), 0 < Δ → ∀ γ : ℝ → PhasePoint,
      (∀ᶠ r in 𝓝 t₀,
        HasDerivAt γ (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz r (γ r)) r) →
      rodHeight (γ t₀ 0) (γ t₀ 1) = δ →
      deriv (fun r ↦ rodHeight (γ r 0) (γ r 1)) t₀ = 0 →
      deriv (deriv (fun r ↦ rodHeight (γ r 0) (γ r 1))) t₀ < 0 := by
  obtain ⟨δ, hδ, hlt⟩ := rodHeightSecondDerivExpr_modifiedField_lt (μ := μ) (a := a) hT
    hPx_cont hPz_cont hPx_per hPz_per
  refine ⟨δ, hδ, fun c Δ ε t₀ hΔ γ hγ hrod hvel ↦ ?_⟩
  have hγ₀ := hγ.self_of_nhds
  have hcont_rod : ContinuousAt (fun r ↦ |rodHeight (γ r 0) (γ r 1) - δ|) t₀ :=
    (((Real.continuous_cos.comp ((EuclideanSpace.proj (0 : Fin 4)).continuous)).mul
      (Real.continuous_sin.comp ((EuclideanSpace.proj (1 : Fin 4)).continuous))).sub
      continuous_const).abs.continuousAt.comp hγ₀.continuousAt
  have h0 : |rodHeight (γ t₀ 0) (γ t₀ 1) - δ| = 0 := by rw [hrod, sub_self, abs_zero]
  have hclose : ∀ᶠ r in 𝓝 t₀, |rodHeight (γ r 0) (γ r 1) - δ| < Δ :=
    hcont_rod.eventually (p := (· < Δ)) (by dsimp only; rw [h0]; exact Iio_mem_nhds hΔ)
  have hcos : Real.cos (γ t₀ 0) ≠ 0 := cos_ne_zero_of_pos_le_rodHeight hδ.1 hrod.ge
  have hkin : ∀ᶠ r in 𝓝 t₀,
      HasDerivAt γ (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz r (γ r)) r ∧
        modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz r (γ r) 0 = γ r 2 ∧
        modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz r (γ r) 1 =
          γ r 3 / Real.cos (γ r 0) ^ 2 := by
    filter_upwards [hγ, hclose] with r hr hcr
    have hχ : chiCutoff c δ Δ (γ r) = 0 := chiCutoff_eq_zero_of_sigma hΔ hcr.le
    exact ⟨hr, by simp [modifiedField_apply, hχ], by simp [modifiedField_apply, hχ]⟩
  have hdd := hasDerivAt_deriv_cos_mul_sin_of_kinematic hkin hcos
  have hvel' : -(γ t₀ 2) * Real.sin (γ t₀ 0) * Real.sin (γ t₀ 1) +
      (γ t₀ 3 / Real.cos (γ t₀ 0)) * Real.cos (γ t₀ 1) = 0 := by
    have ⟨_, hk0, hk1⟩ := hkin.self_of_nhds
    have hd1 := hasDerivAt_cos_mul_sin_of_kinematic hγ₀ hcos hk0 hk1
    exact hd1.deriv.symm.trans hvel
  rw [show (fun r ↦ rodHeight (γ r 0) (γ r 1)) = fun r ↦ Real.cos (γ r 0) * Real.sin (γ r 1) from
    rfl, hdd.deriv]
  exact hlt c Δ ε t₀ hΔ (γ t₀) hrod hvel'

/-- Algebraic momentum-dissipation inequality (`momentumEnergyDerivExpr < 0`) for
`modifiedField`. -/
theorem momentumEnergyDerivExpr_modifiedField_lt {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hμ : 0 < μ) (hT : 0 < T) (hPx_cont : Continuous Px) (hPz_cont : Continuous Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ c > 0, ∀ (δ Δ ε t₀ : ℝ), 0 < Δ → ∀ q : PhasePoint, Real.cos (q 0) ≠ 0 →
      momentumEnergy (q 0) (q 2) (q 3) = c ^ 2 →
      momentumEnergyDerivExpr (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t₀ q) q < 0 := by
  obtain ⟨c, hc0, _, _, M_Px, _, M_Pz, _, hMPx, hMPz, _, hc_lt⟩ :=
    choose_delta_and_c (a := a) hμ hT hPx_cont hPz_cont hPx_per hPz_per
  refine ⟨c, hc0, fun δ Δ ε t₀ hΔ q hcos hmom ↦ ?_⟩
  rw [modifiedField_apply]
  have hbd := momentumEnergyDerivExpr_bound_of_chi_zero (μ := μ)
    (χ := chiCutoff c δ Δ) (hDot := pivotVelocity a T ε) (Px := Px) (Pz := Pz) (t := t₀)
    (chiCutoff_eq_zero_of_rho hΔ (by rw [hmom, sub_self, abs_zero]; exact hΔ.le))
    hc0.le hcos hmom (hMPx t₀) (hMPz t₀) (sq_pivotVelocity_le a T ε t₀)
  linarith

/-- **Lemma 2 (`main.tex` lines 375–393)**: for $\mu > 0$ and the modified system `\eqref{eq6}`,
there exists $c > 0$ such that for any $\Delta > 0$, $\delta$, $\varepsilon$, $t_0$, and any
solution passing through $\frac{1}{2}(p_\theta^2 + p_\varphi^2/\cos^2\theta) = c^2$ with
$\cos\theta \ne 0$, $\frac{d}{dt}\frac{1}{2}(p_\theta^2 + p_\varphi^2/\cos^2\theta)|_{t=t_0} < 0$.
-/
theorem lemma2_modified_momentum_deriv {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hμ : 0 < μ) (hT : 0 < T) (hPx_cont : Continuous Px) (hPz_cont : Continuous Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ c > 0, ∀ (δ Δ ε t₀ : ℝ), 0 < Δ → ∀ γ : ℝ → PhasePoint,
      HasDerivAt γ (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t₀ (γ t₀)) t₀ →
      Real.cos (γ t₀ 0) ≠ 0 → momentumEnergy (γ t₀ 0) (γ t₀ 2) (γ t₀ 3) = c ^ 2 →
      deriv (fun r ↦ momentumEnergy (γ r 0) (γ r 2) (γ r 3)) t₀ < 0 := by
  obtain ⟨c, hc0, hlt⟩ := momentumEnergyDerivExpr_modifiedField_lt (a := a) hμ hT hPx_cont hPz_cont
    hPx_per hPz_per
  refine ⟨c, hc0, fun δ Δ ε t₀ hΔ γ hγ hcos hmom ↦ ?_⟩
  have hd := hasDerivAt_momentumQuad hγ hcos
  rw [show (fun r ↦ momentumEnergy (γ r 0) (γ r 2) (γ r 3)) =
      fun r ↦ (1 / 2 : ℝ) * (γ r 2 ^ 2 + γ r 3 ^ 2 / Real.cos (γ r 0) ^ 2) by
    ext r; rw [momentumEnergy_def]; ring, hd.deriv]
  exact hlt δ Δ ε t₀ hΔ (γ t₀) hcos hmom

private lemma sq_averagedPivotScale_le (a T : ℝ) :
    (Real.sqrt (1 / 2) * a * (2 * Real.pi / T)) ^ 2 ≤ a ^ 2 * (2 * Real.pi / T) ^ 2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg a, sq_nonneg (2 * Real.pi / T)]

/-- Algebraic boundary concavity inequality (`rodHeightSecondDerivExpr < 0`) for
`averagedField`. -/
theorem rodHeightSecondDerivExpr_averagedField_lt {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hT : 0 < T) (hPx_cont : Continuous Px) (hPz_cont : Continuous Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (s₀ : ℝ) (q : PhasePoint),
      rodHeight (q 0) (q 1) = δ →
      -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1) = 0 →
      rodHeightSecondDerivExpr (averagedField μ a T Px Pz s₀ q) q < 0 := by
  obtain ⟨M_Px, hMPx0, hMPx⟩ := periodic_continuous_abs_bound hT hPx_cont hPx_per
  obtain ⟨M_Pz, hMPz0, hMPz⟩ := periodic_continuous_abs_bound hT hPz_cont hPz_per
  let A_d : ℝ := 1 + M_Px + M_Pz + a ^ 2 * (2 * Real.pi / T) ^ 2
  have hA_d : 1 ≤ A_d := by
    have hsq1 : 0 ≤ a ^ 2 := sq_nonneg a
    have hsq2 : 0 ≤ (2 * Real.pi / T) ^ 2 := sq_nonneg (2 * Real.pi / T)
    dsimp [A_d]; linarith [mul_nonneg hsq1 hsq2]
  refine ⟨1 / (2 * A_d), ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩,
    fun s₀ q hrod hvel ↦ ?_⟩
  have hcos : Real.cos (q 0) ≠ 0 :=
    cos_ne_zero_of_pos_le_rodHeight (by positivity : (0 : ℝ) < 1 / (2 * A_d)) hrod.ge
  rw [averagedField_eq_modifiedFieldWithChi_zero μ a T Px Pz s₀ hcos]
  have hbd := rodHeightSecondDerivExpr_bound_of_chi_zero (μ := μ)
    (χ := fun _ ↦ 0) (hDot := fun _ ↦ Real.sqrt (1 / 2) * a * (2 * Real.pi / T))
    (Px := Px) (Pz := Pz) (t := s₀) rfl (by positivity : (0 : ℝ) < 1 / (2 * A_d)) hrod hvel
    (hMPx s₀) (hMPz s₀) (sq_averagedPivotScale_le a T)
  have hlt : (1 / (2 * A_d)) * A_d < 1 := by
    rw [one_div, inv_mul_eq_div, div_lt_one (by linarith)]; linarith
  linarith

/-- **Lemma 3 (`main.tex` lines 394–397)**: for the averaged system `\eqref{eq8}`, there exists
$\delta \in (0, 1)$ such that any solution tangent to $\cos\theta\sin\varphi = \delta$ at $t = 0$
satisfies $\left.\frac{d^2}{dt^2}(\cos\theta(t)\sin\varphi(t))\right|_{t=0} < 0$. -/
theorem lemma3_averaged_second_deriv {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hT : 0 < T) (hPx_cont : Continuous Px) (hPz_cont : Continuous Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (s₀ : ℝ) (γ : ℝ → PhasePoint) (σ : ℝ → ℝ),
      σ 0 = s₀ →
      (∀ᶠ r in 𝓝 0,
        HasDerivAt (fun t ↦ (γ t, σ t)) (averagedExtendedField μ a T Px Pz (γ r, σ r)) r) →
      rodHeight (γ 0 0) (γ 0 1) = δ →
      deriv (fun r ↦ rodHeight (γ r 0) (γ r 1)) 0 = 0 →
      deriv (deriv (fun r ↦ rodHeight (γ r 0) (γ r 1))) 0 < 0 := by
  obtain ⟨δ, hδ, hlt⟩ := rodHeightSecondDerivExpr_averagedField_lt (μ := μ) (a := a) hT
    hPx_cont hPz_cont hPx_per hPz_per
  refine ⟨δ, hδ, fun s₀ γ σ hσ₀ hγσ hrod hvel ↦ ?_⟩
  have hcos : Real.cos (γ 0 0) ≠ 0 := cos_ne_zero_of_pos_le_rodHeight hδ.1 hrod.ge
  have hkin : ∀ᶠ r in 𝓝 0,
      HasDerivAt γ (averagedField μ a T Px Pz (σ r) (γ r)) r ∧
        averagedField μ a T Px Pz (σ r) (γ r) 0 = γ r 2 ∧
        averagedField μ a T Px Pz (σ r) (γ r) 1 = γ r 3 / Real.cos (γ r 0) ^ 2 := by
    filter_upwards [hγσ] with r hr
    exact ⟨(hasDerivAt_averagedExtendedField_iff.mp hr).1, rfl, rfl⟩
  have hdd := hasDerivAt_deriv_cos_mul_sin_of_kinematic hkin hcos
  have hvel' : -(γ 0 2) * Real.sin (γ 0 0) * Real.sin (γ 0 1) +
      (γ 0 3 / Real.cos (γ 0 0)) * Real.cos (γ 0 1) = 0 := by
    have ⟨hγ₀, hk0, hk1⟩ := hkin.self_of_nhds
    exact (hasDerivAt_cos_mul_sin_of_kinematic hγ₀ hcos hk0 hk1).deriv.symm.trans hvel
  rw [show (fun r ↦ rodHeight (γ r 0) (γ r 1)) = fun r ↦ Real.cos (γ r 0) * Real.sin (γ r 1) from
    rfl, hdd.deriv, hσ₀]
  exact hlt s₀ (γ 0) hrod hvel'

/-- Algebraic momentum-dissipation inequality (`momentumEnergyDerivExpr < 0`) for
`averagedField`. -/
theorem momentumEnergyDerivExpr_averagedField_lt {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hμ : 0 < μ) (hT : 0 < T) (hPx_cont : Continuous Px) (hPz_cont : Continuous Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ c > 0, ∀ (s₀ : ℝ) (q : PhasePoint), Real.cos (q 0) ≠ 0 →
      momentumEnergy (q 0) (q 2) (q 3) = c ^ 2 →
      momentumEnergyDerivExpr (averagedField μ a T Px Pz s₀ q) q < 0 := by
  obtain ⟨c, hc0, _, _, M_Px, _, M_Pz, _, hMPx, hMPz, _, hc_lt⟩ :=
    choose_delta_and_c (a := a) hμ hT hPx_cont hPz_cont hPx_per hPz_per
  refine ⟨c, hc0, fun s₀ q hcos hmom ↦ ?_⟩
  rw [averagedField_eq_modifiedFieldWithChi_zero μ a T Px Pz s₀ hcos]
  have hbd := momentumEnergyDerivExpr_bound_of_chi_zero (μ := μ)
    (χ := fun _ ↦ 0) (hDot := fun _ ↦ Real.sqrt (1 / 2) * a * (2 * Real.pi / T))
    (Px := Px) (Pz := Pz) (t := s₀) rfl hc0.le hcos hmom (hMPx s₀) (hMPz s₀)
    (sq_averagedPivotScale_le a T)
  linarith

/-- **Lemma 4 (`main.tex` lines 398–400)**: for $\mu > 0$ and the averaged system `\eqref{eq8}`,
there exists $c > 0$ such that any solution with
$\frac{1}{2}(p_\theta^2 + p_\varphi^2/\cos^2\theta) = c^2$ and $\cos\theta \ne 0$ satisfies
$\left.\frac{d}{dt}\frac{1}{2}(p_\theta^2 + p_\varphi^2/\cos^2\theta)\right|_{t=0} < 0$. -/
theorem lemma4_averaged_momentum_deriv {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hμ : 0 < μ) (hT : 0 < T) (hPx_cont : Continuous Px) (hPz_cont : Continuous Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ c > 0, ∀ (s₀ : ℝ) (γ : ℝ → PhasePoint) (σ : ℝ → ℝ), σ 0 = s₀ →
      HasDerivAt (fun t ↦ (γ t, σ t)) (averagedExtendedField μ a T Px Pz (γ 0, σ 0)) 0 →
      Real.cos (γ 0 0) ≠ 0 → momentumEnergy (γ 0 0) (γ 0 2) (γ 0 3) = c ^ 2 →
      deriv (fun r ↦ momentumEnergy (γ r 0) (γ r 2) (γ r 3)) 0 < 0 := by
  obtain ⟨c, hc0, hlt⟩ := momentumEnergyDerivExpr_averagedField_lt (a := a) hμ hT hPx_cont hPz_cont
    hPx_per hPz_per
  refine ⟨c, hc0, fun s₀ γ σ hσ₀ hγσ hcos hmom ↦ ?_⟩
  have hd := hasDerivAt_momentumQuad (hasDerivAt_averagedExtendedField_iff.mp hγσ).1 hcos
  rw [show (fun r ↦ momentumEnergy (γ r 0) (γ r 2) (γ r 3)) =
      fun r ↦ (1 / 2 : ℝ) * (γ r 2 ^ 2 + γ r 3 ^ 2 / Real.cos (γ r 0) ^ 2) by
    ext r; rw [momentumEnergy_def]; ring, hd.deriv, hσ₀]
  exact hlt s₀ (γ 0) hcos hmom

/-- **Joint parameter witness** producing a single pair $(c, \delta)$ ($c > 0$, $\delta \in (0, 1)$)
satisfying Lemmas 1–4 simultaneously for `\eqref{eq6}`, `\eqref{eq8}`, `unforcedPendulumField μ`,
and every convex homotopy combination $(1 - \lambda) \cdot \mathrm{modified} + \lambda \cdot
\mathrm{unforced}$ ($\lambda \in [0, 1]$). -/
theorem exists_delta_and_c_for_systems {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hμ : 0 < μ) (hT : 0 < T) (hPx_cont : Continuous Px) (hPz_cont : Continuous Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ c > 0, ∃ δ ∈ Ioo (0 : ℝ) 1,
      (∀ (Δ ε t₀ : ℝ), 0 < Δ → ∀ q : PhasePoint, rodHeight (q 0) (q 1) = δ →
        -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1) = 0 →
        rodHeightSecondDerivExpr (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t₀ q) q < 0 ∧
        ∀ lam ∈ Icc (0 : ℝ) 1, rodHeightSecondDerivExpr ((1 - lam) •
          modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t₀ q +
          lam • unforcedPendulumField μ q) q < 0) ∧
      (∀ (Δ ε t₀ : ℝ), 0 < Δ → ∀ q : PhasePoint, Real.cos (q 0) ≠ 0 →
        momentumEnergy (q 0) (q 2) (q 3) = c ^ 2 →
        momentumEnergyDerivExpr (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t₀ q) q < 0 ∧
        ∀ lam ∈ Icc (0 : ℝ) 1, momentumEnergyDerivExpr ((1 - lam) •
          modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t₀ q +
          lam • unforcedPendulumField μ q) q < 0) ∧
      (∀ (s₀ : ℝ) (q : PhasePoint), rodHeight (q 0) (q 1) = δ →
        -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1) = 0 →
        rodHeightSecondDerivExpr (averagedField μ a T Px Pz s₀ q) q < 0) ∧
      (∀ (s₀ : ℝ) (q : PhasePoint), Real.cos (q 0) ≠ 0 →
        momentumEnergy (q 0) (q 2) (q 3) = c ^ 2 →
        momentumEnergyDerivExpr (averagedField μ a T Px Pz s₀ q) q < 0) := by
  obtain ⟨c, hc0, δ, ⟨hδ0, hδ1⟩, M_Px, hMPx0, M_Pz, hMPz0, hMPx, hMPz, hδ_lt, hc_lt⟩ :=
    choose_delta_and_c (a := a) hμ hT hPx_cont hPz_cont hPx_per hPz_per
  have hhd_nn : 0 ≤ a ^ 2 * (2 * Real.pi / T) ^ 2 :=
    mul_nonneg (sq_nonneg a) (sq_nonneg (2 * Real.pi / T))
  refine ⟨c, hc0, δ, ⟨hδ0, hδ1⟩, ?_, ?_, ?_, ?_⟩
  · intro Δ ε t₀ hΔ q hrod hvel
    have hcos := cos_ne_zero_of_pos_le_rodHeight hδ0 hrod.ge
    have hm1 : rodHeightSecondDerivExpr
        (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t₀ q) q < 0 := by
      rw [modifiedField_apply]
      have hbd := rodHeightSecondDerivExpr_bound_of_chi_zero (μ := μ)
        (χ := chiCutoff c δ Δ) (hDot := pivotVelocity a T ε) (Px := Px) (Pz := Pz) (t := t₀)
        (chiCutoff_eq_zero_of_sigma hΔ (by rw [hrod, sub_self, abs_zero]; exact hΔ.le))
        hδ0 hrod hvel (hMPx t₀) (hMPz t₀) (sq_pivotVelocity_le a T ε t₀)
      linarith
    have hu1 : rodHeightSecondDerivExpr (unforcedPendulumField μ q) q < 0 := by
      rw [unforcedPendulumField_eq_modifiedFieldWithChi_zero μ hcos]
      have hbd := rodHeightSecondDerivExpr_bound_of_chi_zero (μ := μ) (M_Px := 0) (M_Pz := 0)
        (K_hd := 0) (χ := fun _ ↦ 0) (hDot := fun _ ↦ 0) (Px := fun _ ↦ 0) (Pz := fun _ ↦ 0)
        (t := 0) rfl hδ0 hrod hvel (by simp) (by simp) (by simp)
      have hδA : δ * (1 + 0 + 0 + 0) ≤ δ * (1 + M_Px + M_Pz + a ^ 2 * (2 * Real.pi / T) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      linarith
    refine ⟨hm1, fun lam hlam ↦ ?_⟩
    rw [rodHeightSecondDerivExpr_convex_combo]
    rcases hlam.1.eq_or_lt with rfl | hlp
    · simpa using hm1
    · rcases hlam.2.eq_or_lt with rfl | hl1
      · simpa using hu1
      · linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hl1) hm1, mul_neg_of_pos_of_neg hlp hu1]
  · intro Δ ε t₀ hΔ q hcos hmom
    have hm2 : momentumEnergyDerivExpr
        (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t₀ q) q < 0 := by
      rw [modifiedField_apply]
      have hbd := momentumEnergyDerivExpr_bound_of_chi_zero (μ := μ)
        (χ := chiCutoff c δ Δ) (hDot := pivotVelocity a T ε) (Px := Px) (Pz := Pz) (t := t₀)
        (chiCutoff_eq_zero_of_rho hΔ (by rw [hmom, sub_self, abs_zero]; exact hΔ.le))
        hc0.le hcos hmom (hMPx t₀) (hMPz t₀) (sq_pivotVelocity_le a T ε t₀)
      linarith
    have hu2 : momentumEnergyDerivExpr (unforcedPendulumField μ q) q < 0 := by
      rw [unforcedPendulumField_eq_modifiedFieldWithChi_zero μ hcos]
      have hbd := momentumEnergyDerivExpr_bound_of_chi_zero (μ := μ) (M_Px := 0) (M_Pz := 0)
        (K_hd := 0) (χ := fun _ ↦ 0) (hDot := fun _ ↦ 0) (Px := fun _ ↦ 0) (Pz := fun _ ↦ 0)
        (t := 0) rfl hc0.le hcos hmom (by simp) (by simp) (by simp)
      have hlin : Real.sqrt 2 * c * (2 + 2 * 0 + 0 + 2 * 0) ≤
          Real.sqrt 2 * c * (2 + 2 * M_Px + M_Pz + 2 * (a ^ 2 * (2 * Real.pi / T) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    refine ⟨hm2, fun lam hlam ↦ ?_⟩
    rw [momentumEnergyDerivExpr_convex_combo]
    rcases hlam.1.eq_or_lt with rfl | hlp
    · simpa using hm2
    · rcases hlam.2.eq_or_lt with rfl | hl1
      · simpa using hu2
      · linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hl1) hm2, mul_neg_of_pos_of_neg hlp hu2]
  · intro s₀ q hrod hvel
    have hcos := cos_ne_zero_of_pos_le_rodHeight hδ0 hrod.ge
    rw [averagedField_eq_modifiedFieldWithChi_zero μ a T Px Pz s₀ hcos]
    have hbd := rodHeightSecondDerivExpr_bound_of_chi_zero (μ := μ)
      (χ := fun _ ↦ 0) (hDot := fun _ ↦ Real.sqrt (1 / 2) * a * (2 * Real.pi / T))
      (Px := Px) (Pz := Pz) (t := s₀) rfl hδ0 hrod hvel (hMPx s₀) (hMPz s₀)
      (sq_averagedPivotScale_le a T)
    linarith
  · intro s₀ q hcos hmom
    rw [averagedField_eq_modifiedFieldWithChi_zero μ a T Px Pz s₀ hcos]
    have hbd := momentumEnergyDerivExpr_bound_of_chi_zero (μ := μ)
      (χ := fun _ ↦ 0) (hDot := fun _ ↦ Real.sqrt (1 / 2) * a * (2 * Real.pi / T))
      (Px := Px) (Pz := Pz) (t := s₀) rfl hc0.le hcos hmom (hMPx s₀) (hMPz s₀)
      (sq_averagedPivotScale_le a T)
    linarith

end TechnicalLemmas

/-! ## 3. Smooth Spatial Cutoff Extension and Uniform Compactness Bounds -/

section CutoffExtension

/-- Squared Euclidean radius bound `(π/2)^2 + π^2 + 2 c^2` enclosing `closedHemisphereBlock c δ`. -/
noncomputable def blockRadiusSq (c : ℝ) : ℝ := (Real.pi / 2) ^ 2 + Real.pi ^ 2 + 2 * c ^ 2

theorem blockRadiusSq_def (c : ℝ) :
    blockRadiusSq c = (Real.pi / 2) ^ 2 + Real.pi ^ 2 + 2 * c ^ 2 := rfl

theorem blockRadiusSq_pos (c : ℝ) : 0 < blockRadiusSq c := by
  rw [blockRadiusSq_def]; positivity

/-- Every `q ∈ closedHemisphereBlock c δ` (`0 < δ`) satisfies `‖q‖ ^ 2 ≤ blockRadiusSq c`. -/
theorem norm_sq_le_blockRadiusSq_of_mem_closedHemisphereBlock {c δ : ℝ} (hδ : 0 < δ)
    {q : PhasePoint} (hq : q ∈ closedHemisphereBlock c δ) : ‖q‖ ^ 2 ≤ blockRadiusSq c := by
  rw [mem_closedHemisphereBlock_iff] at hq
  have hcos_pos := hδ.trans_le (cos_ge_of_mem_closedHemisphereBlock hδ
    ((mem_closedHemisphereBlock_iff).mpr hq)).1
  have h0 : |q 0| ≤ Real.pi / 2 := abs_le.mpr hq.1
  have h1 : |q 1| ≤ Real.pi := abs_le.mpr ⟨by linarith [hq.2.1.1, Real.pi_pos], hq.2.1.2⟩
  have hcos_sq_le : Real.cos (q 0) ^ 2 ≤ 1 := by
    nlinarith [Real.abs_cos_le_one (q 0), sq_abs (Real.cos (q 0)), abs_nonneg (Real.cos (q 0))]
  have hq3_le := (le_div_iff₀ (sq_pos_of_pos hcos_pos)).mpr
    (mul_le_of_le_one_right (sq_nonneg (q 3)) hcos_sq_le)
  rw [norm_sq_eq, blockRadiusSq_def]
  have h0_sq : q 0 ^ 2 ≤ (Real.pi / 2) ^ 2 := by
    nlinarith [sq_abs (q 0), abs_nonneg (q 0), Real.pi_pos]
  have h1_sq : q 1 ^ 2 ≤ Real.pi ^ 2 := by
    nlinarith [sq_abs (q 1), abs_nonneg (q 1), Real.pi_pos]
  linarith [hq.2.2.2]

/-- Open neighborhood `{q | (3/4) * δ < cos (q 0) ∧ ‖q‖ ^ 2 < blockRadiusSq c + 1}` of
`closedHemisphereBlock c δ`. -/
def hemisphereSafeOpen (c δ : ℝ) : Set PhasePoint :=
  {q : PhasePoint | (3 / 4 : ℝ) * δ < Real.cos (q 0) ∧ ‖q‖ ^ 2 < blockRadiusSq c + 1}

theorem hemisphereSafeOpen_def (c δ : ℝ) :
    hemisphereSafeOpen c δ =
      {q : PhasePoint | (3 / 4 : ℝ) * δ < Real.cos (q 0) ∧ ‖q‖ ^ 2 < blockRadiusSq c + 1} := rfl

@[simp, grind =] theorem mem_hemisphereSafeOpen_iff {c δ : ℝ} {q : PhasePoint} :
    q ∈ hemisphereSafeOpen c δ ↔
      (3 / 4 : ℝ) * δ < Real.cos (q 0) ∧ ‖q‖ ^ 2 < blockRadiusSq c + 1 := Iff.rfl

theorem isOpen_hemisphereSafeOpen (c δ : ℝ) : IsOpen (hemisphereSafeOpen c δ) :=
  (isOpen_lt continuous_const
    (Real.continuous_cos.comp (contDiff_coord (n := 0) (0 : Fin 4)).continuous)).inter
    (isOpen_lt (continuous_norm.pow 2) continuous_const)

theorem closedHemisphereBlock_subset_hemisphereSafeOpen (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    closedHemisphereBlock c δ ⊆ hemisphereSafeOpen c δ := fun q hq ↦
  ⟨by linarith [(cos_ge_of_mem_closedHemisphereBlock hδ hq).1],
    by linarith [norm_sq_le_blockRadiusSq_of_mem_closedHemisphereBlock hδ hq]⟩

/-- $C^\infty$ compactly supported spatial bump on `PhasePoint` equal to $1$ on
`hemisphereSafeOpen c δ` and $0$ whenever `cos (q 0) ≤ δ / 2` or `blockRadiusSq c + 2 ≤ ‖q‖^2`. -/
noncomputable def blockCutoff (c δ : ℝ) (q : PhasePoint) : ℝ :=
  Real.smoothTransition ((Real.cos (q 0) - δ / 2) / (δ / 4)) *
    Real.smoothTransition (blockRadiusSq c + 2 - ‖q‖ ^ 2)

theorem blockCutoff_def (c δ : ℝ) (q : PhasePoint) :
    blockCutoff c δ q = Real.smoothTransition ((Real.cos (q 0) - δ / 2) / (δ / 4)) *
      Real.smoothTransition (blockRadiusSq c + 2 - ‖q‖ ^ 2) := rfl

private lemma contDiff_norm_sq_phasePoint {n : ℕ∞} :
    ContDiff ℝ n (fun q : PhasePoint ↦ ‖q‖ ^ 2) := by
  have heq : (fun q : PhasePoint ↦ ‖q‖ ^ 2) =
      fun q : PhasePoint ↦ ((q 0) ^ 2 + (q 1) ^ 2) + ((q 2) ^ 2 + (q 3) ^ 2) := by
    ext q; rw [norm_sq_eq]; ring
  rw [heq]
  exact (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).add
    (((contDiff_coord 2).pow 2).add ((contDiff_coord 3).pow 2))

theorem contDiff_blockCutoff (c δ : ℝ) {n : ℕ∞} : ContDiff ℝ n (blockCutoff c δ) := by
  have heq : blockCutoff c δ = fun q : PhasePoint ↦
      Real.smoothTransition ((Real.cos (q 0) - δ / 2) / (δ / 4)) *
        Real.smoothTransition (blockRadiusSq c + 2 - ‖q‖ ^ 2) := funext (blockCutoff_def c δ)
  rw [heq]
  have h1 : ContDiff ℝ n (fun q : PhasePoint ↦ (Real.cos (q 0) - δ / 2) / (δ / 4)) :=
    ((Real.contDiff_cos.comp (contDiff_coord 0)).sub contDiff_const).div_const _
  have h2 : ContDiff ℝ n (fun q : PhasePoint ↦ blockRadiusSq c + 2 - ‖q‖ ^ 2) :=
    contDiff_const.sub contDiff_norm_sq_phasePoint
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

theorem blockCutoff_eq_one_of_mem {c δ : ℝ} (hδ : 0 < δ) {q : PhasePoint}
    (hq : q ∈ hemisphereSafeOpen c δ) : blockCutoff c δ q = 1 := by
  rw [mem_hemisphereSafeOpen_iff] at hq
  rw [blockCutoff_def,
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem blockCutoff_eq_zero_of_outside {c δ : ℝ} (hδ : 0 < δ) {q : PhasePoint}
    (hq : Real.cos (q 0) ≤ δ / 2 ∨ blockRadiusSq c + 2 ≤ ‖q‖ ^ 2) :
    blockCutoff c δ q = 0 := by
  rw [blockCutoff_def]
  rcases hq with hc | hn
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : blockRadiusSq c + 2 - ‖q‖ ^ 2 ≤ 0),
      mul_zero]

/-- Smooth spatial cutoff extension of a vector field `F : ℝ → PhasePoint → PhasePoint`,
agreeing with `F` on `hemisphereSafeOpen c δ` and vanishing for `cos (q 0) ≤ δ / 2` or
`blockRadiusSq c + 2 ≤ ‖q‖ ^ 2`. -/
noncomputable def blockCutField (c δ : ℝ) (F : ℝ → PhasePoint → PhasePoint)
    (t : ℝ) (q : PhasePoint) : PhasePoint :=
  if Real.cos (q 0) ≤ δ / 2 ∨ blockRadiusSq c + 2 ≤ ‖q‖ ^ 2 then 0 else blockCutoff c δ q • F t q

theorem blockCutField_def (c δ : ℝ) (F : ℝ → PhasePoint → PhasePoint) (t : ℝ) (q : PhasePoint) :
    blockCutField c δ F t q = if Real.cos (q 0) ≤ δ / 2 ∨ blockRadiusSq c + 2 ≤ ‖q‖ ^ 2 then 0
      else blockCutoff c δ q • F t q := rfl

theorem blockCutField_eq_of_mem_hemisphereSafeOpen {c δ : ℝ} (hδ : 0 < δ)
    (F : ℝ → PhasePoint → PhasePoint) (t : ℝ) {q : PhasePoint}
    (hq : q ∈ hemisphereSafeOpen c δ) : blockCutField c δ F t q = F t q := by
  have hnot : ¬ (Real.cos (q 0) ≤ δ / 2 ∨ blockRadiusSq c + 2 ≤ ‖q‖ ^ 2) := by
    rw [mem_hemisphereSafeOpen_iff] at hq; push Not; constructor <;> linarith
  rw [blockCutField_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    blockCutoff_eq_one_of_mem hδ hq, one_smul]

theorem blockCutField_eq_zero_of_outside (c δ : ℝ) (F : ℝ → PhasePoint → PhasePoint) (t : ℝ)
    {q : PhasePoint} (hq : Real.cos (q 0) ≤ δ / 2 ∨ blockRadiusSq c + 2 ≤ ‖q‖ ^ 2) :
    blockCutField c δ F t q = 0 := by
  rw [blockCutField_def, ite_eq_left_iff.mpr fun h ↦ absurd hq h]

theorem periodic_blockCutField (c δ T : ℝ) {F : ℝ → PhasePoint → PhasePoint}
    (hF : ∀ q, Function.Periodic (fun t ↦ F t q) T) (q : PhasePoint) :
    Function.Periodic (fun t ↦ blockCutField c δ F t q) T := fun t ↦ by
  simp only [blockCutField_def, hF q t]

private lemma contDiff_param_cutoff {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {c δ : ℝ} (hδ : 0 < δ) {F : α → PhasePoint → PhasePoint} {n : ℕ∞}
    (hF : ContDiffOn ℝ n (fun p : α × PhasePoint ↦ F p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0})) :
    ContDiff ℝ n (fun p : α × PhasePoint ↦
      if Real.cos (p.2 0) ≤ δ / 2 ∨ blockRadiusSq c + 2 ≤ ‖p.2‖ ^ 2 then 0
      else blockCutoff c δ p.2 • F p.1 p.2) := by
  let U₁ : Set (α × PhasePoint) :=
    univ ×ˢ {q : PhasePoint | δ / 3 < Real.cos (q 0) ∧ ‖q‖ ^ 2 < blockRadiusSq c + 3}
  let U₂ : Set (α × PhasePoint) :=
    univ ×ˢ {q : PhasePoint | Real.cos (q 0) < δ / 2 ∨ blockRadiusSq c + 2 < ‖q‖ ^ 2}
  have hU₁ : IsOpen U₁ := isOpen_univ.prod
    ((isOpen_lt continuous_const
      (Real.continuous_cos.comp (contDiff_coord (n := 0) 0).continuous)).inter
      (isOpen_lt (continuous_norm.pow 2) continuous_const))
  have hU₂ : IsOpen U₂ := isOpen_univ.prod
    ((isOpen_lt (Real.continuous_cos.comp (contDiff_coord (n := 0) 0).continuous)
      continuous_const).union (isOpen_lt continuous_const (continuous_norm.pow 2)))
  have hcov : U₁ ∪ U₂ = univ := eq_univ_iff_forall.mpr fun ⟨_, q⟩ ↦ by
    rcases lt_or_ge (δ / 3) (Real.cos (q 0)) with hc | hc
    · rcases lt_or_ge (‖q‖ ^ 2) (blockRadiusSq c + 3) with hn | hn
      · exact Or.inl ⟨mem_univ _, hc, hn⟩
      · exact Or.inr ⟨mem_univ _, Or.inr (by linarith)⟩
    · exact Or.inr ⟨mem_univ _, Or.inl (by linarith)⟩
  have hsub : U₁ ⊆ univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0} := fun ⟨_, q⟩ hq ↦
    ⟨mem_univ _, (by linarith [hq.2.1] : (0 : ℝ) < Real.cos (q 0)).ne'⟩
  have hcut : ContDiffOn ℝ n (fun p : α × PhasePoint ↦ blockCutoff c δ p.2 • F p.1 p.2) U₁ :=
    ((contDiff_blockCutoff c δ (n := n)).comp contDiff_snd).contDiffOn.smul (hF.mono hsub)
  rw [contDiff_iff_contDiffAt]; intro x
  rcases (show x ∈ U₁ ∪ U₂ from hcov ▸ mem_univ x) with h1 | h2
  · refine (hcut.contDiffAt (hU₁.mem_nhds h1)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU₁.mem_nhds h1) fun p _ ↦ ?_)
    dsimp only
    split_ifs with hout
    · rw [blockCutoff_eq_zero_of_outside hδ hout, zero_smul]
    · rfl
  · refine (contDiffAt_const (c := (0 : PhasePoint))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU₂.mem_nhds h2) fun p hp ↦ ?_)
    have hout : Real.cos (p.2 0) ≤ δ / 2 ∨ blockRadiusSq c + 2 ≤ ‖p.2‖ ^ 2 :=
      hp.2.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)
    dsimp only; split_ifs with h; · rfl
    exact absurd hout h

/-- Global `ContDiff ℝ n` smoothness on `ℝ × PhasePoint` of `blockCutField c δ F` when `F` is
`ContDiffOn ℝ n` on `ℝ × {q | cos (q 0) ≠ 0}`. -/
theorem contDiff_blockCutField {c δ : ℝ} (hδ : 0 < δ) {F : ℝ → PhasePoint → PhasePoint} {n : ℕ∞}
    (hF : ContDiffOn ℝ n (fun p : ℝ × PhasePoint ↦ F p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0})) :
    ContDiff ℝ n (fun p : ℝ × PhasePoint ↦ blockCutField c δ F p.1 p.2) :=
  contDiff_param_cutoff hδ hF

/-- Two-time modified vector field separating slow time `s` (entering `P_x, P_z`) and fast phase
`u` (entering `hDot(u) = a (2π/T) cos(2π u / T)`), coinciding with `modifiedField` at
`u = s / ε`. -/
noncomputable def modifiedTwoTimeField (μ c δ Δ a T : ℝ) (Px Pz : ℝ → ℝ) (s u : ℝ)
    (q : PhasePoint) : PhasePoint :=
  modifiedField μ c δ Δ (fun _ ↦ a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * u))
    Px Pz s q

theorem modifiedTwoTimeField_def (μ c δ Δ a T : ℝ) (Px Pz : ℝ → ℝ) (s u : ℝ) (q : PhasePoint) :
    modifiedTwoTimeField μ c δ Δ a T Px Pz s u q =
      modifiedField μ c δ Δ (fun _ ↦ a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * u))
        Px Pz s q := rfl

@[simp, grind =] theorem modifiedTwoTimeField_eval_div (μ c δ Δ a T ε : ℝ) (Px Pz : ℝ → ℝ)
    (s : ℝ) (q : PhasePoint) :
    modifiedTwoTimeField μ c δ Δ a T Px Pz s (s / ε) q =
      modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz s q := by
  simp only [modifiedTwoTimeField_def, modifiedField_apply]; rfl

theorem periodic_modifiedTwoTimeField_fast (μ c δ Δ a T : ℝ) (Px Pz : ℝ → ℝ) (s : ℝ)
    (q : PhasePoint) :
    Function.Periodic (fun u ↦ modifiedTwoTimeField μ c δ Δ a T Px Pz s u q) T := fun u ↦ by
  by_cases hT : T = 0
  · subst hT; simp [modifiedTwoTimeField_def]
  · have hcos : Real.cos (2 * Real.pi / T * (u + T)) = Real.cos (2 * Real.pi / T * u) := by
      rw [show 2 * Real.pi / T * (u + T) = 2 * Real.pi / T * u + 2 * Real.pi by field_simp [hT],
        Real.cos_add_two_pi]
    simp only [modifiedTwoTimeField_def, hcos]

theorem periodic_modifiedTwoTimeField_slow (μ c δ Δ a T : ℝ) {Px Pz : ℝ → ℝ}
    (hPx : Function.Periodic Px T) (hPz : Function.Periodic Pz T) (u : ℝ) (q : PhasePoint) :
    Function.Periodic (fun s ↦ modifiedTwoTimeField μ c δ Δ a T Px Pz s u q) T := fun s ↦ by
  simp only [modifiedTwoTimeField_def, modifiedField_apply]
  exact phasePoint_ext rfl rfl (by simp [hPx s, hPz s]) (by simp [hPx s])

/-- Smooth spatial cutoff extension of `modifiedTwoTimeField`. -/
noncomputable def blockCutTwoTimeField (μ c δ Δ a T : ℝ) (Px Pz : ℝ → ℝ) (s u : ℝ)
    (q : PhasePoint) : PhasePoint :=
  blockCutField c δ (fun t q' ↦ modifiedTwoTimeField μ c δ Δ a T Px Pz t u q') s q

theorem blockCutTwoTimeField_def (μ c δ Δ a T : ℝ) (Px Pz : ℝ → ℝ) (s u : ℝ) (q : PhasePoint) :
    blockCutTwoTimeField μ c δ Δ a T Px Pz s u q =
      blockCutField c δ (fun t q' ↦ modifiedTwoTimeField μ c δ Δ a T Px Pz t u q') s q := rfl

@[simp, grind =] theorem blockCutTwoTimeField_eval_div (μ c δ Δ a T ε : ℝ) (Px Pz : ℝ → ℝ)
    (s : ℝ) (q : PhasePoint) :
    blockCutTwoTimeField μ c δ Δ a T Px Pz s (s / ε) q =
      blockCutField c δ (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz) s q := by
  simp [blockCutTwoTimeField_def, blockCutField_def]

theorem blockCutTwoTimeField_eq_of_mem_hemisphereSafeOpen (μ c : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (Δ a T : ℝ) (Px Pz : ℝ → ℝ) (s u : ℝ) {q : PhasePoint} (hq : q ∈ hemisphereSafeOpen c δ) :
    blockCutTwoTimeField μ c δ Δ a T Px Pz s u q =
      modifiedTwoTimeField μ c δ Δ a T Px Pz s u q :=
  blockCutField_eq_of_mem_hemisphereSafeOpen hδ _ s hq

theorem periodic_blockCutTwoTimeField_fast (μ c δ Δ a T : ℝ) (Px Pz : ℝ → ℝ) (s : ℝ)
    (q : PhasePoint) :
    Function.Periodic (fun u ↦ blockCutTwoTimeField μ c δ Δ a T Px Pz s u q) T := fun u ↦ by
  simp only [blockCutTwoTimeField_def, blockCutField_def,
    periodic_modifiedTwoTimeField_fast μ c δ Δ a T Px Pz s q u]

theorem periodic_blockCutTwoTimeField_slow (μ c δ Δ a T : ℝ) {Px Pz : ℝ → ℝ}
    (hPx : Function.Periodic Px T) (hPz : Function.Periodic Pz T) (u : ℝ) (q : PhasePoint) :
    Function.Periodic (fun s ↦ blockCutTwoTimeField μ c δ Δ a T Px Pz s u q) T :=
  periodic_blockCutField c δ T
    (fun q' ↦ periodic_modifiedTwoTimeField_slow μ c δ Δ a T hPx hPz u q') q

/-- Fast-time period average of `blockCutTwoTimeField` equals the spatially cut `averagedField`
everywhere on `ℝ × PhasePoint`. -/
theorem periodTimeAverage_blockCutTwoTimeField (μ c : ℝ) {δ : ℝ} (hδ : 0 < δ) (Δ a : ℝ)
    {T : ℝ} (hT : 0 < T) (Px Pz : ℝ → ℝ) (s : ℝ) (q : PhasePoint) :
    ODE.periodTimeAverage T (blockCutTwoTimeField μ c δ Δ a T Px Pz) s q =
      blockCutField c δ (averagedField μ a T Px Pz) s q := by
  rw [blockCutField_def]
  by_cases hout : Real.cos (q 0) ≤ δ / 2 ∨ blockRadiusSq c + 2 ≤ ‖q‖ ^ 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hout h]
    have hzero : ∀ u, blockCutTwoTimeField μ c δ Δ a T Px Pz s u q = 0 := fun u ↦
      blockCutField_eq_zero_of_outside c δ _ s hout
    simp [ODE.periodTimeAverage_apply, hzero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hout]
    have hcos : Real.cos (q 0) ≠ 0 := by
      have : δ / 2 < Real.cos (q 0) := not_le.mp fun h ↦ hout (Or.inl h)
      linarith
    have hrew : (fun u ↦ blockCutTwoTimeField μ c δ Δ a T Px Pz s u q) =
        fun u ↦ blockCutoff c δ q • modifiedTwoTimeField μ c δ Δ a T Px Pz s u q := by
      ext u
      rw [blockCutTwoTimeField_def, blockCutField_def, ite_eq_right_iff.mpr fun h ↦ absurd h hout]
    rw [ODE.periodTimeAverage_apply, hrew, intervalIntegral.integral_smul,
      smul_comm T⁻¹ (blockCutoff c δ q)]
    have havg := periodTimeAverage_modifiedField_eq_averagedField μ c δ Δ a hT Px Pz s hcos
    rw [ODE.periodTimeAverage_apply] at havg
    exact congrArg (blockCutoff c δ q • ·) havg

/-- Global `ContDiff ℝ 1` joint smoothness of `blockCutTwoTimeField` in `((s, u), q)`. -/
theorem contDiff_blockCutTwoTimeField {μ c δ Δ a T : ℝ} (hδ : 0 < δ) {Px Pz : ℝ → ℝ}
    (hPx : ContDiff ℝ (1 : ℕ∞) Px) (hPz : ContDiff ℝ (1 : ℕ∞) Pz) :
    ContDiff ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × PhasePoint ↦
      blockCutTwoTimeField μ c δ Δ a T Px Pz p.1.1 p.1.2 p.2) := by
  let S : Set ((ℝ × ℝ) × PhasePoint) := univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}
  have hc (i : Fin 4) : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × PhasePoint ↦ p.2 i) S :=
    ((contDiff_coord i).comp contDiff_snd).contDiffOn
  have hs0 := Real.contDiff_sin.comp_contDiffOn (hc 0)
  have hcs0 := Real.contDiff_cos.comp_contDiffOn (hc 0)
  have hs1 := Real.contDiff_sin.comp_contDiffOn (hc 1)
  have hcs1 := Real.contDiff_cos.comp_contDiffOn (hc 1)
  have hchi : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × PhasePoint ↦ chiCutoff c δ Δ p.2) S :=
    (contDiffOn_chiCutoff c δ Δ).comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2
  have hhd : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × PhasePoint ↦
      a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * p.1.2)) S :=
    (contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_snd.comp contDiff_fst)))).contDiffOn
  have hpx : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × PhasePoint ↦ Px p.1.1) S :=
    (hPx.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
  have hpz : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × PhasePoint ↦ Pz p.1.1) S :=
    (hPz.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
  have hne (k : ℕ) : ∀ p ∈ S, Real.cos (p.2 0) ^ k ≠ 0 := fun _ hp ↦ pow_ne_zero k hp.2
  have hf0 := (hc 2).add (((hchi.mul hhd).mul hs0).mul hs1)
  have hf1 := ((hc 3).sub (((hchi.mul hhd).mul hcs0).mul hcs1)).div (hcs0.pow 2) (hne 2)
  have hmod : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × PhasePoint ↦
      modifiedTwoTimeField μ c δ Δ a T Px Pz p.1.1 p.1.2 p.2) S := by
    refine contDiffOn_mkPhasePoint hf0 hf1 ?_ ?_
    · exact ((((((((((((hc 3).pow 2).sub (((((contDiffOn_const.mul hchi).mul (hc 3)).mul hhd).mul
          hcs1).mul hcs0)).add (((hhd.pow 2).mul (hcs1.pow 2)).mul (hcs0.pow 2))).neg.mul hs0).div
          (hcs0.pow 3) (hne 3)).sub (contDiffOn_const.mul hf0)).add (hs0.mul hs1)).sub
          ((hpx.mul hs0).mul hcs1)).add (hpz.mul hcs0)).sub
          ((((hhd.pow 2).mul hs0).mul hcs0).mul (hs1.pow 2))).add
          ((((hhd.pow 2).mul hs0).mul (hcs1.pow 2)).div hcs0 fun _ hp ↦ hp.2)).sub
          ((((hchi.mul hhd).mul (hc 2)).mul hcs0).mul hs1) |>.sub
          (((((hchi.mul hhd).mul (hc 3)).mul hs0).mul hcs1).div (hcs0.pow 2) (hne 2))
    · exact (((((((hcs0.neg.mul hcs1).sub ((contDiffOn_const.mul hf1).mul (hcs0.pow 2))).sub
          ((hpx.mul hcs0).mul hs1)).sub
          ((((hhd.pow 2).mul (hs0.pow 2)).mul hcs1).mul hs1)).add
          (((hhd.pow 2).mul hcs1).mul hs1)).sub
          ((((hchi.mul hhd).mul (hc 2)).mul hs0).mul hcs1)).sub
          ((((hchi.mul hhd).mul (hc 3)).mul hs1).div hcs0 fun _ hp ↦ hp.2))
  simpa only [blockCutTwoTimeField_def, blockCutField_def] using
    contDiff_param_cutoff (α := ℝ × ℝ) (n := (1 : ℕ∞)) hδ
      (F := fun p q ↦ modifiedTwoTimeField μ c δ Δ a T Px Pz p.1 p.2 q) hmod

private lemma periodic_fract_shift_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ (k : ℤ) (σ : ℝ), σ ∈ Icc 0 T ∧ t = σ + (k : ℝ) * T :=
  ⟨⌊t / T⌋, Int.fract (t / T) * T, mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T t hT),
    by rw [← zsmul_eq_mul, Int.fract_div_mul_self_add_zsmul_eq T t hT.ne']⟩

/-- Uniform global bounds (`‖f‖ ≤ M_f`, `‖∂_s f‖ ≤ M_t`, and `L`-Lipschitzness in space) for any
globally `C¹`, doubly `T`-periodic (`0 < T`), compactly spatially supported field `G`. -/
theorem exists_uniform_bounds_of_contDiff_twoTime {G : ℝ → ℝ → PhasePoint → PhasePoint}
    {T R : ℝ} (hT : 0 < T)
    (hG : ContDiff ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × PhasePoint ↦ G p.1.1 p.1.2 p.2))
    (hper_s : ∀ u q, Function.Periodic (fun s ↦ G s u q) T)
    (hper_u : ∀ s q, Function.Periodic (fun u ↦ G s u q) T)
    (hsupp : ∀ s u q, R < ‖q‖ → G s u q = 0) :
    ∃ (M_f M_t L : ℝ), 0 ≤ M_f ∧ 0 ≤ M_t ∧ 0 ≤ L ∧
      (∀ s u q, ‖G s u q‖ ≤ M_f) ∧
      (∀ s u q, ‖deriv (fun r ↦ G r u q) s‖ ≤ M_t) ∧
      (∀ s u q₁ q₂, ‖G s u q₁ - G s u q₂‖ ≤ L * ‖q₁ - q₂‖) := by
  let Gp : (ℝ × ℝ) × PhasePoint → PhasePoint := fun p ↦ G p.1.1 p.1.2 p.2
  let K : Set ((ℝ × ℝ) × PhasePoint) := (Icc 0 T ×ˢ Icc 0 T) ×ˢ closedBall (0 : PhasePoint) R
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (hG.continuous_fderiv one_ne_zero).continuousOn
  let M_f : ℝ := max M₀ 0
  let L : ℝ := max M₁ 0
  let M_t : ℝ := L * ‖(((1 : ℝ), (0 : ℝ)), (0 : PhasePoint))‖
  have hMf : ∀ s u q, ‖G s u q‖ ≤ M_f := fun s u q ↦ by
    by_cases hq : ‖q‖ ≤ R
    · obtain ⟨k, σ₁, hσ₁, hs⟩ := periodic_fract_shift_Icc hT s
      obtain ⟨m, σ₂, hσ₂, hu⟩ := periodic_fract_shift_Icc hT u
      have heq : G s u q = G σ₁ σ₂ q := by
        rw [hs, hu]
        exact ((hper_u (σ₁ + (k : ℝ) * T) q).int_mul m σ₂).trans
          ((hper_s σ₂ q).int_mul k σ₁)
      rw [heq]
      exact (hM₀ ((σ₁, σ₂), q) ⟨⟨hσ₁, hσ₂⟩, by
        simpa [mem_closedBall, dist_zero_right] using hq⟩).trans (le_max_left _ _)
    · rw [hsupp s u q (not_le.mp hq), norm_zero]; exact le_max_right _ _
  have hdf : ∀ s u q, ‖fderiv ℝ Gp ((s, u), q)‖ ≤ L := fun s u q ↦ by
    by_cases hq : R < ‖q‖
    · have hev : Gp =ᶠ[𝓝 ((s, u), q)] fun _ ↦ (0 : PhasePoint) := Filter.eventually_of_mem
        ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds hq)
        fun p hp ↦ hsupp p.1.1 p.1.2 p.2 hp
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _
    · obtain ⟨k, σ₁, hσ₁, hs⟩ := periodic_fract_shift_Icc hT s
      obtain ⟨m, σ₂, hσ₂, hu⟩ := periodic_fract_shift_Icc hT u
      let shift : (ℝ × ℝ) × PhasePoint := ((-(k : ℝ) * T, -(m : ℝ) * T), (0 : PhasePoint))
      have hshift : Gp = fun p ↦ Gp (p + shift) := by
        ext ⟨⟨r, v⟩, z⟩ i
        have h1 : G (r + -(k : ℝ) * T) (v + -(m : ℝ) * T) z =
            G (r + (-k : ℤ) * T) (v + (-m : ℤ) * T) z := by push_cast; rfl
        have hper : G (r + (-k : ℤ) * T) (v + (-m : ℤ) * T) z = G r v z :=
          ((hper_u (r + (-k : ℤ) * T) z).int_mul (-m) v).trans ((hper_s v z).int_mul (-k) r)
        dsimp only [Gp, shift]
        simp only [Prod.fst_add, Prod.snd_add, add_zero]
        rw [h1, hper]
      have hfd : fderiv ℝ Gp ((s, u), q) = fderiv ℝ Gp ((σ₁, σ₂), q) := by
        nth_rw 1 [hshift]
        rw [fderiv_comp_add_right (f := Gp) (a := shift) (x := ((s, u), q))]
        congr 2; ext <;> simp [shift, hs, hu]
      rw [hfd]
      exact (hM₁ ((σ₁, σ₂), q) ⟨⟨hσ₁, hσ₂⟩, by
        simpa [mem_closedBall, dist_zero_right] using not_lt.mp hq⟩).trans (le_max_left _ _)
  refine ⟨M_f, M_t, L, le_max_right _ _, mul_nonneg (le_max_right _ _) (norm_nonneg _),
    le_max_right _ _, hMf, fun s u q ↦ ?_, fun s u q₁ q₂ ↦ ?_⟩
  · have hcomp : HasDerivAt (fun r ↦ G r u q)
        (fderiv ℝ Gp ((s, u), q) (((1 : ℝ), (0 : ℝ)), (0 : PhasePoint))) s := by
      have hg : HasFDerivAt Gp (fderiv ℝ Gp ((s, u), q)) ((s, u), q) :=
        (hG.differentiable one_ne_zero _).hasFDerivAt
      have harg : HasDerivAt (fun r ↦ ((r, u), q)) (((1 : ℝ), (0 : ℝ)), (0 : PhasePoint)) s :=
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s u)).prodMk (hasDerivAt_const s q)
      exact hg.comp_hasDerivAt s harg
    rw [hcomp.deriv]
    exact ((fderiv ℝ Gp ((s, u), q)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hdf s u q) (norm_nonneg _))
  · have hdiff : ∀ z : PhasePoint, DifferentiableAt ℝ (fun y ↦ G s u y) z := fun z ↦
      (hG.differentiable one_ne_zero ((s, u), z)).comp z
        ((differentiableAt_const (s, u)).prodMk differentiableAt_id)
    have hfd_le : ∀ z : PhasePoint, ‖fderiv ℝ (fun y ↦ G s u y) z‖ ≤ L := fun z ↦ by
      have heq : fderiv ℝ (fun y ↦ G s u y) z =
          (fderiv ℝ Gp ((s, u), z)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) PhasePoint) :=
        ((hG.differentiable one_ne_zero ((s, u), z)).hasFDerivAt.comp z
          ((hasFDerivAt_const (s, u) z).prodMk (hasFDerivAt_id z))).fderiv
      rw [heq]
      have hinr : ‖ContinuousLinearMap.inr ℝ (ℝ × ℝ) PhasePoint‖ ≤ 1 :=
        ContinuousLinearMap.norm_inr_le_one (𝕜 := ℝ) (E := ℝ × ℝ) (F := PhasePoint)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hinr).trans (hdf s u z))
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ hfd_le z) (mem_univ q₂) (mem_univ q₁)

/-- Combined regularity, periodicity, and uniform bounds for `blockCutTwoTimeField`. -/
theorem exists_uniform_bounds_blockCutTwoTimeField {μ c δ Δ a T : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    {Px Pz : ℝ → ℝ} (hPx_c : ContDiff ℝ (1 : ℕ∞) Px) (hPz_c : ContDiff ℝ (1 : ℕ∞) Pz)
    (hPx_p : Function.Periodic Px T) (hPz_p : Function.Periodic Pz T) :
    ∃ (M_f M_t L : ℝ), 0 ≤ M_f ∧ 0 ≤ M_t ∧ 0 ≤ L ∧
      (∀ s u q, ‖blockCutTwoTimeField μ c δ Δ a T Px Pz s u q‖ ≤ M_f) ∧
      (∀ s u q, ‖deriv (fun r ↦ blockCutTwoTimeField μ c δ Δ a T Px Pz r u q) s‖ ≤ M_t) ∧
      (∀ s u q₁ q₂, ‖blockCutTwoTimeField μ c δ Δ a T Px Pz s u q₁ -
        blockCutTwoTimeField μ c δ Δ a T Px Pz s u q₂‖ ≤ L * ‖q₁ - q₂‖) := by
  refine exists_uniform_bounds_of_contDiff_twoTime hT (R := Real.sqrt (blockRadiusSq c + 2))
    (contDiff_blockCutTwoTimeField hδ hPx_c hPz_c)
    (periodic_blockCutTwoTimeField_slow μ c δ Δ a T hPx_p hPz_p)
    (periodic_blockCutTwoTimeField_fast μ c δ Δ a T Px Pz) fun s u q hq ↦ ?_
  have hsq : blockRadiusSq c + 2 < ‖q‖ ^ 2 := by
    have hlt := pow_lt_pow_left₀ hq (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (by linarith [blockRadiusSq_pos c])] at hlt
  exact blockCutField_eq_zero_of_outside c δ _ s (Or.inr hsq.le)

/-- Uniform global spatial Lipschitz constant for `blockCutField c δ F` for any `T`-periodic
(`0 < T`) field `F` that is `ContDiffOn ℝ 1` on `univ ×ˢ {cos (q 0) ≠ 0}`. -/
theorem exists_lipschitz_blockCutField {c δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    {F : ℝ → PhasePoint → PhasePoint}
    (hF_c : ContDiffOn ℝ (1 : ℕ∞) (fun p : ℝ × PhasePoint ↦ F p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}))
    (hF_p : ∀ q, Function.Periodic (fun t ↦ F t q) T) :
    ∃ L ≥ 0, ∀ t q₁ q₂,
      ‖blockCutField c δ F t q₁ - blockCutField c δ F t q₂‖ ≤ L * ‖q₁ - q₂‖ := by
  let G : ℝ → ℝ → PhasePoint → PhasePoint := fun s _ q ↦ blockCutField c δ F s q
  have hG : ContDiff ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × PhasePoint ↦ G p.1.1 p.1.2 p.2) :=
    (contDiff_blockCutField hδ hF_c).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨_, _, L, _, _, hL0, _, _, hLip⟩ :=
    exists_uniform_bounds_of_contDiff_twoTime hT (R := Real.sqrt (blockRadiusSq c + 2)) hG
      (fun _ q ↦ periodic_blockCutField c δ T hF_p q) (fun _ _ _ ↦ rfl) fun s _ q hq ↦ by
        have hsq : blockRadiusSq c + 2 < ‖q‖ ^ 2 := by
          have hlt := pow_lt_pow_left₀ hq (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
          rwa [Real.sq_sqrt (by linarith [blockRadiusSq_pos c])] at hlt
        exact blockCutField_eq_zero_of_outside c δ F s (Or.inr hsq.le)
  exact ⟨L, hL0, fun t q₁ q₂ ↦ hLip t 0 q₁ q₂⟩

end CutoffExtension

end Papers.arxiv_2105_11980

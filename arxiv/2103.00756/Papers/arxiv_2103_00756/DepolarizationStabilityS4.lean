module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00756.DepolarizationStabilityS3
public import Papers.arxiv_2103_00756.EvansStabilityS2

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Wave S2 PDE–Evans Equivalence, $T_2$ Stability Transfer to Wave S4, and Four-Wave Synthesis

This module formalizes under standard Lean axioms the remaining cross-wave equivalences and
spectral-stability synthesis for Nizhum Rahman, Robert Marangell, and Dietmar Oelz,
*Classification and stability analysis of polarising and depolarising travelling wave solutions for
a model of collective cell migration* (`arXiv:2103.00756v1`):

1. **Essential-spectrum coincidence of S2 and S1** (`Appendix B`, `line 744`), completing the
   asymptotic spectral equivalence alongside `absoluteSpectrumS2_eq_absoluteSpectrumS1`.
2. **Bidirectional inverse $T_1$ and $T_2$ bridges across all four edges of `Fig. 3`**
   (`Section 3`, `lines 185–192`; `Section 6`, `lines 670–671`): exact involutivity
   $\bar{z}_{R_2}(\bar{z}_{R_1}(z)) = z$ and $\bar{z}_{R_4}(\bar{z}_{R_3}(z)) = z$, reverse $T_1$
   profile bridges $\mathrm{S2} \to \mathrm{S1}$ and $\mathrm{S4} \to \mathrm{S3}$, and reverse
   $T_2$ profile bridges $\mathrm{S3} \to \mathrm{S1}$ and $\mathrm{S4} \to \mathrm{S2}$.
3. **Two-way PDE–Evans equivalence and PDE-level zero-mode / $C_2$ stability for waves S1 and S2**
   (`Section 5`, `lines 292–330, 618–665`; `Appendix B`, `lines 729–878`): lifting and projection
   between `IsLinearizedPDEEigenmode` and `IsSmoothHalfLineEigenmodeS2`, PDE-level translational
   zero modes at $\zeta = 0$, two-way $L^2(\mathbb{R})$ and bounded PDE point-spectrum
   characterizations of `evansFunctionS2`, and PDE-level $C_2$ stability for S1 and S2.
4. **Depolarisation wave S4 velocity, $T_2$ eigenmode conjugacy ($\mathrm{S4} \leftrightarrow
   \mathrm{S2}$), translational zero mode, point-spectrum characterizations, and $C_2$ stability**
   (`Section 3`, `lines 224–239, 248`; `Section 6`, `line 677`; `Appendix B`, `line 877`).
5. **Master four-wave intended-domain non-vacuity theorem** at $(\alpha, \kappa) = (1/2, 4)$
   simultaneously inhabiting the physical speeds, positive densities, continuum PDE solutions,
   absolute- and essential-spectrum bounds, holomorphic Evans functions, and $L^2(\mathbb{R})$
   linearised PDE translational zero modes of all four waves S1, S2, S3, and S4.

## Main declarations

- **S1/S2 essential-spectrum coincidence & reverse `Fig. 3` bridges**:
  `essentialSpectrumSet_S2_eq_S1`, `transformT1Coord_comp_S2_S1`,
  `bijOn_transformT1Coord_densityS2`, `densityS1_transformT1Coord_S2`,
  `polarityS1_transformT1Coord_S2`, `transformT1Coord_densityS4_eq`,
  `transformT1Coord_comp_S4_S3`, `bijOn_transformT1Coord_densityS4`,
  `densityS3_transformT1Coord_S4`, `polarityS3_transformT1Coord_S4`,
  `densityS1_eq_transformT2WaveDensity_S3`, `polarityS1_eq_transformT2WavePolarity_S3`,
  `densityS2_eq_transformT2WaveDensity_S4`, `polarityS2_eq_transformT2WavePolarity_S4`.
- **Two-way PDE–Evans equivalence & PDE stability for waves S1 and S2**:
  `isLinearizedPDEEigenmode_S1_zero`, `waveS1_contourC2_no_pdeEigenmode`,
  `isSmoothHalfLineEigenmodeS2_of_isLinearizedPDEEigenmode`,
  `isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS2`,
  `isLinearizedPDEEigenmode_S2_zero`,
  `evansFunctionS2_eq_zero_iff_exists_memLp_pdeEigenmode`,
  `evansFunctionS2_eq_zero_iff_exists_bdd_pdeEigenmode`,
  `waveS2_contourC2_no_pdeEigenmode`.
- **Depolarisation wave S4 velocity, zero mode, point spectrum, and $C_2$ stability**:
  `velocityS4`, `velocityS4_def`, `velocityS4_eq_speedS4_add_div`,
  `velocityS4_eq_continuumVelocity`, `isLinearizedPDEEigenmode_S4_iff_S2`,
  `isLinearizedPDEEigenmode_S4_zero`,
  `exists_memLp_pdeEigenmode_S4_iff_evansFunctionS2_eq_zero`,
  `exists_bdd_pdeEigenmode_S4_iff_evansFunctionS2_eq_zero`,
  `waveS4_contourC2_no_pdeEigenmode`.
- **Master four-wave synthesis**: `all_four_waves_spectral_synthesis_half_four`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Section 3 (``, `lines 185–192, 224–239, 248`, ``)
  and Section 6 (`lines 670–678`): bidirectional $T_1$ and $T_2$ transformation square, wave S4
  moving-frame velocity, and $T_2$ spectral-stability transfer between S2 and S4.
- Appendix B (``, `lines 729–745, 808–878`, ``):
  essential-spectrum coincidence of S2 and S1, two-way PDE–Evans equivalence for S2, and $C_2$
  spectral stability of S2 and S4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix Real

namespace Papers.arxiv_2103_00756

/-! ### 1. Essential-Spectrum Coincidence of S2 and S1 and Bidirectional `Fig. 3` Bridges -/

/-- Exact S1/S2 essential-spectrum coincidence in the physical S2 regime ($s_1 < -1$,
$s_2 = -s_1 > 1$, $\kappa \ne 0$, `Appendix B`, `line 744`). -/
theorem essentialSpectrumSet_S2_eq_S1 {s₁ s₂ κ : ℝ} (hs₁ : s₁ < -1) (hs₂ : s₂ = -s₁)
    (hκ : κ ≠ 0) :
    essentialSpectrumSet s₂ κ = essentialSpectrumSet s₁ κ := by
  rw [essentialSpectrumSet_eq_dispersionSet (.inr (by linarith)) hκ,
    essentialSpectrumSet_eq_dispersionSet (.inl (by linarith)) hκ,
    hs₂, dispersionSet_neg_speed]

/-- Exact coordinate involutivity $\bar{z}_{R_2}(\bar{z}_{R_1}(z)) = z$ for $\alpha \in (0, 1)$,
$\kappa > 0$, and $1 < s_2(\alpha, \kappa)$. -/
theorem transformT1Coord_comp_S2_S1 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (z : ℝ) :
    transformT1Coord (densityS2 α κ) (transformT1Coord (densityS1 α κ) z) = z := by
  have hcont₁ : Continuous (densityS1 α κ) := continuous_densityS1 hα₀ hα₁ hκ
  have hcont₂ : Continuous (densityS2 α κ) := continuous_densityS2 hκ hs₂
  let f : ℝ → ℝ := fun u ↦ transformT1Coord (densityS2 α κ) (transformT1Coord (densityS1 α κ) u)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f 1 u := fun u ↦ by
    have hd1 := hasDerivAt_transformT1Coord hcont₁ u
    have hd2 := hasDerivAt_transformT1Coord hcont₂ (transformT1Coord (densityS1 α κ) u)
    refine (hd2.comp u hd1).congr_deriv ?_
    rw [densityS2_transformT1Coord_S1 hα₀ hα₁ hκ hs₂ u, transformT1RecipDensity_def]
    have hgt : 1 / 2 < densityS1 α κ u := half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂ u
    have hR_ne : densityS1 α κ u ≠ 0 := (by linarith : 0 < densityS1 α κ u).ne'
    have h2R_ne : 2 * densityS1 α κ u - 1 ≠ 0 := by linarith
    have hsub_eq : 2 - 1 / densityS1 α κ u = (2 * densityS1 α κ u - 1) / densityS1 α κ u := by
      field_simp [hR_ne]
    rw [hsub_eq, one_div_div]
    field_simp [h2R_ne]
    ring
  have hftc : ∫ u in (0 : ℝ)..z, (1 : ℝ) = f z - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hf_deriv u) intervalIntegrable_const
  have h0 : f 0 = 0 := by simp [f]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, h0, sub_zero] at hftc
  exact hftc.symm

/-- Global bijectivity of $\bar{z}_{R_2}$ onto $\mathbb{R}$ when $\alpha \in (0, 1)$, $\kappa > 0$,
and $1 < s_2(\alpha, \kappa)$. -/
theorem bijOn_transformT1Coord_densityS2 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    Set.BijOn (transformT1Coord (densityS2 α κ)) Set.univ Set.univ := by
  have hbij₁ := bijOn_transformT1Coord_densityS1 hα₀ hα₁ hκ hs₂
  refine ⟨Set.mapsTo_univ _ _, ?_, fun z _ ↦
    ⟨transformT1Coord (densityS1 α κ) z, trivial, transformT1Coord_comp_S2_S1 hα₀ hα₁ hκ hs₂ z⟩⟩
  intro w₁ _ w₂ _ heq
  rcases hbij₁.surjOn (Set.mem_univ w₁) with ⟨z₁, _, rfl⟩
  rcases hbij₁.surjOn (Set.mem_univ w₂) with ⟨z₂, _, rfl⟩
  rw [transformT1Coord_comp_S2_S1 hα₀ hα₁ hκ hs₂ z₁,
    transformT1Coord_comp_S2_S1 hα₀ hα₁ hκ hs₂ z₂] at heq
  rw [heq]

/-- Reverse $T_1$ density bridge $\mathrm{S2} \to \mathrm{S1}$ (`Fig. 3`, top arrow): for
$\alpha \in (0, 1)$, $\kappa > 0$, and $1 < s_2(\alpha, \kappa)$,
$R_1(\bar{z}_{R_2}(w)) = 1 / (2 - 1 / R_2(w))$ for all $w \in \mathbb{R}$. -/
theorem densityS1_transformT1Coord_S2 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (w : ℝ) :
    densityS1 α κ (transformT1Coord (densityS2 α κ) w) =
      transformT1RecipDensity (densityS2 α κ w) := by
  rcases (bijOn_transformT1Coord_densityS1 hα₀ hα₁ hκ hs₂).surjOn (Set.mem_univ w) with
    ⟨z, _, rfl⟩
  rw [transformT1Coord_comp_S2_S1 hα₀ hα₁ hκ hs₂ z,
    densityS2_transformT1Coord_S1 hα₀ hα₁ hκ hs₂ z,
    transformT1RecipDensity_involutive (half_lt_densityS1_of_one_lt_speedS2 hα₀ hα₁ hκ hs₂ z)]

/-- Reverse $T_1$ polarity bridge $\mathrm{S2} \to \mathrm{S1}$ (`Fig. 3`, top arrow): for
$\alpha \in (0, 1)$, $\kappa > 0$, and $1 < s_2(\alpha, \kappa)$,
$A_1(\bar{z}_{R_2}(w)) = A_2(w)$ for all $w \in \mathbb{R}$. -/
theorem polarityS1_transformT1Coord_S2 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (w : ℝ) :
    polarityS1 α κ (transformT1Coord (densityS2 α κ) w) = polarityS2 α κ w := by
  rcases (bijOn_transformT1Coord_densityS1 hα₀ hα₁ hκ hs₂).surjOn (Set.mem_univ w) with
    ⟨z, _, rfl⟩
  rw [transformT1Coord_comp_S2_S1 hα₀ hα₁ hκ hs₂ z,
    polarityS2_transformT1Coord_S1 hα₀ hα₁ hκ hs₂ z]

/-- Odd conjugation $\bar{z}_{R_4}(w) = -\bar{z}_{R_2(1 - \alpha)}(-w)$ when $s_4(\alpha, \kappa)
< 0$. -/
theorem transformT1Coord_densityS4_eq {α κ : ℝ} (hs₄ : speedS4 α κ < 0) (w : ℝ) :
    transformT1Coord (densityS4 α κ) w = -transformT1Coord (densityS2 (1 - α) κ) (-w) := by
  rw [transformT1Coord_def, transformT1Coord_def, densityS4_eq_transformT2WaveDensity_S2 hs₄]
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun v ↦ 1 - 2 * densityS2 (1 - α) κ v) (a := (0 : ℝ)) (b := w)
  simp only [transformT2WaveDensity_def]
  rw [hcomp, neg_zero, intervalIntegral.integral_symm]

/-- Exact coordinate involutivity $\bar{z}_{R_4}(\bar{z}_{R_3}(z)) = z$ when $\alpha \in (0, 1)$,
$\kappa > 0$, and $s_4(\alpha, \kappa) < 0$. -/
theorem transformT1Coord_comp_S4_S3 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) (z : ℝ) :
    transformT1Coord (densityS4 α κ) (transformT1Coord (densityS3 α κ) z) = z := by
  rw [transformT1Coord_densityS4_eq hs₄, transformT1Coord_densityS3_eq hα₀ hα₁ hκ z, neg_neg,
    transformT1Coord_comp_S2_S1 (sub_pos.mpr hα₁) (by linarith) hκ (speedS4_neg_iff.mp hs₄) (-z),
    neg_neg]

/-- Global bijectivity of $\bar{z}_{R_4}$ onto $\mathbb{R}$ when $\alpha \in (0, 1)$, $\kappa > 0$,
and $s_4(\alpha, \kappa) < 0$. -/
theorem bijOn_transformT1Coord_densityS4 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) :
    Set.BijOn (transformT1Coord (densityS4 α κ)) Set.univ Set.univ := by
  have hbij₂ := bijOn_transformT1Coord_densityS2 (sub_pos.mpr hα₁) (by linarith) hκ
    (speedS4_neg_iff.mp hs₄)
  have hfun : transformT1Coord (densityS4 α κ) =
      Neg.neg ∘ transformT1Coord (densityS2 (1 - α) κ) ∘ Neg.neg :=
    funext (transformT1Coord_densityS4_eq hs₄)
  have hneg : Set.BijOn (Neg.neg : ℝ → ℝ) Set.univ Set.univ :=
    ⟨Set.mapsTo_univ _ _, neg_injective.injOn, fun w _ ↦ ⟨-w, trivial, neg_neg w⟩⟩
  exact hfun ▸ hneg.comp (hbij₂.comp hneg)

/-- Reverse $T_1$ density bridge $\mathrm{S4} \to \mathrm{S3}$ (`Fig. 3`, bottom arrow): for
$\alpha \in (0, 1)$, $\kappa > 0$, and $s_4(\alpha, \kappa) < 0$,
$R_3(\bar{z}_{R_4}(w)) = 1 / (2 - 1 / R_4(w))$ for all $w \in \mathbb{R}$. -/
theorem densityS3_transformT1Coord_S4 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) (w : ℝ) :
    densityS3 α κ (transformT1Coord (densityS4 α κ) w) =
      transformT1RecipDensity (densityS4 α κ w) := by
  rcases (bijOn_transformT1Coord_densityS3 hα₀ hα₁ hκ hs₄).surjOn (Set.mem_univ w) with
    ⟨z, _, rfl⟩
  rw [transformT1Coord_comp_S4_S3 hα₀ hα₁ hκ hs₄ z,
    densityS4_transformT1Coord_S3 hα₀ hα₁ hκ hs₄ z,
    transformT1RecipDensity_involutive (half_lt_densityS3_of_speedS4_neg hα₀ hα₁ hκ hs₄ z)]

/-- Reverse $T_1$ polarity bridge $\mathrm{S4} \to \mathrm{S3}$ (`Fig. 3`, bottom arrow): for
$\alpha \in (0, 1)$, $\kappa > 0$, and $s_4(\alpha, \kappa) < 0$,
$A_3(\bar{z}_{R_4}(w)) = A_4(w)$ for all $w \in \mathbb{R}$. -/
theorem polarityS3_transformT1Coord_S4 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) (w : ℝ) :
    polarityS3 α κ (transformT1Coord (densityS4 α κ) w) = polarityS4 α κ w := by
  rcases (bijOn_transformT1Coord_densityS3 hα₀ hα₁ hκ hs₄).surjOn (Set.mem_univ w) with
    ⟨z, _, rfl⟩
  rw [transformT1Coord_comp_S4_S3 hα₀ hα₁ hκ hs₄ z,
    polarityS4_transformT1Coord_S3 hα₀ hα₁ hκ hs₄ z]

/-- Reverse $T_2$ density bridge $\mathrm{S3} \to \mathrm{S1}$ (`Fig. 3`, left arrow): for
$\alpha \in (0, 1)$ and $\kappa > 0$,
`densityS1 α κ = transformT2WaveDensity (densityS3 (1 - α) κ)`. -/
theorem densityS1_eq_transformT2WaveDensity_S3 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) :
    densityS1 α κ = transformT2WaveDensity (densityS3 (1 - α) κ) := by
  ext z
  rw [densityS3_eq_transformT2WaveDensity_S1 (sub_pos.mpr hα₁) (by linarith) hκ,
    transformT2WaveDensity_def, transformT2WaveDensity_def, sub_sub_cancel, neg_neg]

/-- Reverse $T_2$ polarity bridge $\mathrm{S3} \to \mathrm{S1}$ (`Fig. 3`, left arrow): for
$\alpha \in (0, 1)$ and $\kappa > 0$,
`polarityS1 α κ = transformT2WavePolarity (polarityS3 (1 - α) κ)`. -/
theorem polarityS1_eq_transformT2WavePolarity_S3 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) :
    polarityS1 α κ = transformT2WavePolarity (polarityS3 (1 - α) κ) := by
  ext z
  rw [polarityS3_eq_transformT2WavePolarity_S1 (sub_pos.mpr hα₁) (by linarith) hκ,
    transformT2WavePolarity_def, transformT2WavePolarity_def, sub_sub_cancel, neg_neg,
    sub_sub_cancel]

/-- Reverse $T_2$ density bridge $\mathrm{S4} \to \mathrm{S2}$ (`Fig. 3`, right arrow): when
$1 < s_2(\alpha, \kappa)$, `densityS2 α κ = transformT2WaveDensity (densityS4 (1 - α) κ)`. -/
theorem densityS2_eq_transformT2WaveDensity_S4 {α κ : ℝ} (hs₂ : 1 < speedS2 α κ) :
    densityS2 α κ = transformT2WaveDensity (densityS4 (1 - α) κ) := by
  have hs₄' : speedS4 (1 - α) κ < 0 := speedS4_neg_iff.mpr (by simpa using hs₂)
  ext z
  rw [densityS4_eq_transformT2WaveDensity_S2 hs₄',
    transformT2WaveDensity_def, transformT2WaveDensity_def, sub_sub_cancel, neg_neg]

/-- Reverse $T_2$ polarity bridge $\mathrm{S4} \to \mathrm{S2}$ (`Fig. 3`, right arrow): when
$1 < s_2(\alpha, \kappa)$, `polarityS2 α κ = transformT2WavePolarity (polarityS4 (1 - α) κ)`. -/
theorem polarityS2_eq_transformT2WavePolarity_S4 {α κ : ℝ} (hs₂ : 1 < speedS2 α κ) :
    polarityS2 α κ = transformT2WavePolarity (polarityS4 (1 - α) κ) := by
  have hs₄' : speedS4 (1 - α) κ < 0 := speedS4_neg_iff.mpr (by simpa using hs₂)
  ext z
  rw [polarityS4_eq_transformT2WavePolarity_S2 hs₄',
    transformT2WavePolarity_def, transformT2WavePolarity_def, sub_sub_cancel, neg_neg,
    sub_sub_cancel]

/-! ### 2. PDE-Level Zero Mode and $C_2$ Stability for Wave S1, and PDE–Evans Equivalence for S2 -/

private theorem pdeEigenmodeStateVec_eq_of_eqOn_ne_zero' {κ : ℝ} {R : ℝ → ℝ}
    {δρ₁ δa₁ δρ₂ δa₂ : ℝ → ℂ} (hρ : ∀ z ≠ 0, δρ₁ z = δρ₂ z) (ha : ∀ z ≠ 0, δa₁ z = δa₂ z)
    {z : ℝ} (hz : z ≠ 0) :
    pdeEigenmodeStateVec κ R δρ₁ δa₁ z = pdeEigenmodeStateVec κ R δρ₂ δa₂ z := by
  have hvel : linearizedVelocity κ R (fun _ ↦ 0) δρ₁ δa₁ z =
      linearizedVelocity κ R (fun _ ↦ 0) δρ₂ δa₂ z := by
    have hev : (fun u : ℝ ↦ (((R u) ^ 3 : ℝ) : ℂ)⁻¹ * δρ₁ u) =ᶠ[𝓝 z]
        fun u : ℝ ↦ (((R u) ^ 3 : ℝ) : ℂ)⁻¹ * δρ₂ u := by
      filter_upwards [isOpen_ne.mem_nhds hz] with u hu; rw [hρ u hu]
    rw [linearizedVelocity_def, linearizedVelocity_def, hev.deriv_eq]; simp
  rw [pdeEigenmodeStateVec_def, pdeEigenmodeStateVec_def]
  ext i; fin_cases i
  · exact hρ z hz
  · exact hvel
  · exact ha z hz

private theorem isLinearizedPDEEigenmode_congr_ne_zero' {s κ : ℝ} {R A V : ℝ → ℝ} {ζ : ℂ}
    {δρ₁ δa₁ δρ₂ δa₂ : ℝ → ℂ} (hρ : ∀ z ≠ 0, δρ₁ z = δρ₂ z) (ha : ∀ z ≠ 0, δa₁ z = δa₂ z)
    (h : IsLinearizedPDEEigenmode s κ R A V ζ δρ₁ δa₁) :
    IsLinearizedPDEEigenmode s κ R A V ζ δρ₂ δa₂ := by
  rw [isLinearizedPDEEigenmode_def] at h ⊢
  rcases h with ⟨hdiff, heig, y_minus, y_plus, hlim_neg, hlim_pos, ha_cont, hj0, hj1⟩
  have hev_ρ : ∀ z ≠ 0, δρ₂ =ᶠ[𝓝 z] δρ₁ := fun _ hz ↦ by
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu; exact (hρ u hu).symm
  have hev_a : ∀ z ≠ 0, δa₂ =ᶠ[𝓝 z] δa₁ := fun _ hz ↦ by
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu; exact (ha u hu).symm
  have hvel_eq : ∀ z ≠ 0, linearizedVelocity κ R (fun _ ↦ 0) δρ₁ δa₁ z =
      linearizedVelocity κ R (fun _ ↦ 0) δρ₂ δa₂ z := fun z hz ↦ by
    simpa using congrFun (pdeEigenmodeStateVec_eq_of_eqOn_ne_zero' hρ ha hz) 1
  refine ⟨fun z hz ↦ ⟨(hdiff z hz).1.congr_of_eventuallyEq (hev_ρ z hz),
      (hdiff z hz).2.1.congr_of_eventuallyEq (hev_a z hz),
      (hdiff z hz).2.2.congr_of_eventuallyEq ?_⟩,
    fun z hz ↦ ?_, y_minus, y_plus, ?_, ?_, ha_cont, hj0, hj1⟩
  · filter_upwards [isOpen_ne.mem_nhds hz] with u hu; exact (hvel_eq u hu).symm
  · have hev_flux : (fun u : ℝ ↦ ((V u : ℝ) : ℂ) * δρ₂ u +
        ((R u : ℝ) : ℂ) * linearizedVelocity κ R (fun _ ↦ 0) δρ₂ δa₂ u) =ᶠ[𝓝 z]
        fun u : ℝ ↦ ((V u : ℝ) : ℂ) * δρ₁ u +
          ((R u : ℝ) : ℂ) * linearizedVelocity κ R (fun _ ↦ 0) δρ₁ δa₁ u := by
      filter_upwards [isOpen_ne.mem_nhds hz] with u hu
      rw [hρ u hu, hvel_eq u hu]
    rw [linearizedOperatorL_def, (hev_ρ z hz).deriv_eq, hev_flux.deriv_eq, (hev_a z hz).deriv_eq,
      ← hvel_eq z hz, ← ha z hz, ← hρ z hz, ← linearizedOperatorL_def, heig z hz]
  · refine hlim_neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
    exact pdeEigenmodeStateVec_eq_of_eqOn_ne_zero' hρ ha hu.ne
  · refine hlim_pos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact pdeEigenmodeStateVec_eq_of_eqOn_ne_zero' hρ ha hu.ne'

/-- **Spatial Translational Zero Mode of Wave S1 ($\zeta = 0$)**: for $\alpha \in (0, 1)$ and
$\kappa > 0$, $(R_1', A_1')$ is a nontrivial $L^2(\mathbb{R})$ moving-frame linearised PDE
eigenmode of wave S1 at $\zeta = 0$ whose lifted state vector equals `translationalModeS1 α κ` on
$\{z \in \mathbb{R} \mid z \ne 0\}$. -/
theorem isLinearizedPDEEigenmode_S1_zero {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    let δρ₁ : ℝ → ℂ := fun z ↦ ((deriv (densityS1 α κ) z : ℝ) : ℂ)
    let δa₁ : ℝ → ℂ := fun z ↦ ((deriv (polarityS1 α κ) z : ℝ) : ℂ)
    IsLinearizedPDEEigenmode (speedS1 α κ) κ (densityS1 α κ) (polarityS1 α κ)
      (waveVelocity (speedS1 α κ) (densityS1 α κ)) 0 δρ₁ δa₁ ∧
    MemLp (pdeEigenmodeStateVec κ (densityS1 α κ) δρ₁ δa₁) 2 volume ∧
    (∀ z ≠ 0, pdeEigenmodeStateVec κ (densityS1 α κ) δρ₁ δa₁ z = translationalModeS1 α κ z) ∧
    ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS1 α κ) δρ₁ δa₁ z ≠ 0 := by
  intro δρ₁ δa₁
  obtain ⟨hpde₀, hstate₀⟩ := isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS1 hα₀ hα₁ hκ
    (isSmoothHalfLineEigenmodeS1_translationalModeS1 hα₀ hα₁ hκ)
  have hρ_eq : ∀ z ≠ 0, translationalModeS1 α κ z 0 = δρ₁ z := by
    intro z hz; dsimp only [δρ₁]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [translationalModeS1_def, ite_eq_left hlt, translationalModeS1Neg_def]
      simp [deriv_densityS1Neg_eq_of_lt_zero hα₀ hα₁ hκ hlt]
    · rw [translationalModeS1_def, ite_eq_right (not_lt.mpr hgt.le),
        (hasDerivAt_densityS1_of_gt hgt).deriv]
      simp
  have ha_eq : ∀ z ≠ 0, translationalModeS1 α κ z 2 = δa₁ z := by
    intro z hz; dsimp only [δa₁]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [translationalModeS1_def, ite_eq_left hlt, translationalModeS1Neg_def]
      simp [deriv_polarityS1Neg_eq_of_lt_zero hα₀ hα₁ hκ hlt]
    · rw [translationalModeS1_def, ite_eq_right (not_lt.mpr hgt.le),
        (hasDerivAt_polarityS1_of_gt hgt).deriv]
      simp
  have hpde := isLinearizedPDEEigenmode_congr_ne_zero' hρ_eq ha_eq hpde₀
  have hstate : ∀ z ≠ 0,
      pdeEigenmodeStateVec κ (densityS1 α κ) δρ₁ δa₁ z = translationalModeS1 α κ z := fun z hz ↦
    (pdeEigenmodeStateVec_eq_of_eqOn_ne_zero' hρ_eq ha_eq hz).symm.trans (hstate₀ z hz)
  have hLp : MemLp (pdeEigenmodeStateVec κ (densityS1 α κ) δρ₁ δa₁) 2 volume := by
    refine (memLp_two_translationalModeS1 hα₀ hα₁ hκ).ae_eq ?_
    have hne_ae : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne_ae] with z hz; exact (hstate z hz).symm
  have hne : ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS1 α κ) δρ₁ δa₁ z ≠ 0 := by
    refine ⟨1, one_ne_zero, fun h0 ↦ ?_⟩
    have h2 := congrFun h0 2
    rw [pdeEigenmodeStateVec_two] at h2
    simp only [Pi.zero_apply, δa₁, Complex.ofReal_eq_zero] at h2
    exact (deriv_polarityS1_pos hα₀ hα₁ hκ 1).ne' h2
  exact ⟨hpde, hLp, hstate, hne⟩

/-- **PDE-Level $C_2$ Argument Principle Spectral-Stability Theorem for Wave S1**:
if `evansFunctionS1 α κ` avoids $0$ on `contourC2 r_i r_o` and its logarithmic-derivative contour
integral along `contourC2 r_i r_o` vanishes, then wave S1 admits neither nontrivial
$L^2(\mathbb{R})$ nor nontrivial bounded linearised PDE eigenmodes in
`openHalfAnnulusC2 r_i r_o`. -/
theorem waveS1_contourC2_no_pdeEigenmode {α κ r_i r_o : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hri : 0 < r_i) (hio : r_i < r_o)
    (havoid : ∀ t ∈ Set.uIcc 0 (2 * Real.pi + 2 * (r_o - r_i)),
      evansFunctionS1 α κ (contourC2 r_i r_o t) ≠ 0)
    (harg : ∫ t in (0 : ℝ)..(2 * Real.pi + 2 * (r_o - r_i)),
      deriv (contourC2 r_i r_o) t • logDeriv (evansFunctionS1 α κ) (contourC2 r_i r_o t) = 0) :
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o, evansFunctionS1 α κ ζ ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS1 α κ) κ (densityS1 α κ) (polarityS1 α κ)
          (waveVelocity (speedS1 α κ) (densityS1 α κ)) ζ δρ δa ∧
        MemLp (pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa) 2 volume ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa z ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS1 α κ) κ (densityS1 α κ) (polarityS1 α κ)
          (waveVelocity (speedS1 α κ) (densityS1 α κ)) ζ δρ δa ∧
        (∃ B : ℝ, ∀ z ≠ 0, ‖pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa z‖ ≤ B) ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS1 α κ) δρ δa z ≠ 0) := by
  have hno_zeros := (evansFunctionS1_contourC2_no_eigenmode hα₀ hα₁ hκ hri hio havoid harg).1
  refine ⟨hno_zeros, fun ζ hζ hex ↦ hno_zeros ζ hζ ?_, fun ζ hζ hex ↦ hno_zeros ζ hζ ?_⟩
  · exact (evansFunctionS1_eq_zero_iff_exists_memLp_pdeEigenmode hα₀ hα₁ hκ
      (mem_openHalfAnnulusC2_iff.mp hζ).1).mpr hex
  · exact (evansFunctionS1_eq_zero_iff_exists_bdd_pdeEigenmode hα₀ hα₁ hκ
      (mem_openHalfAnnulusC2_iff.mp hζ).1).mpr hex

private theorem differentiableAt_densityS2_of_ne_zero {α κ z : ℝ} (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (hz : z ≠ 0) :
    DifferentiableAt ℝ (densityS2 α κ) z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact (hasDerivAt_densityS2_of_lt hlt).differentiableAt
  · exact (hasDerivAt_densityS2_of_gt hκ hs₂ hgt).differentiableAt

private theorem interfaceJump_S2_iff {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) (y_minus y_plus : Fin 3 → ℂ) :
    (y_minus 2 = y_plus 2 ∧
      y_plus 0 - y_minus 0 =
        (((densityS2 α κ 0) ^ 3 / (κ * |deriv (polarityS2 α κ) 0|) : ℝ) : ℂ) * y_plus 2 ∧
      ((waveVelocity (speedS2 α κ) (densityS2 α κ) 0 - speedS2 α κ : ℝ) : ℂ) *
          (y_plus 0 - y_minus 0) +
        ((densityS2 α κ 0 : ℝ) : ℂ) * (y_plus 1 - y_minus 1) = 0) ↔
    (y_minus 2 = y_plus 2 ∧
      y_plus - y_minus =
        jumpVector (speedS2 α κ) κ (densityS2 α κ 0) (deriv (polarityS2 α κ) 0) (y_plus 2)) := by
  let s := speedS2 α κ
  let R₀ := densityS2 α κ 0
  let A'₀ := deriv (polarityS2 α κ) 0
  have hR₀_pos : 0 < R₀ := densityS2_pos hκ hs₂ 0
  have hA'₀_neg : A'₀ < 0 := deriv_polarityS2_neg hα₀ hα₁ hκ hs₂ 0
  have hR₀c : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀_pos.ne'
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hA'₀c : ((|A'₀| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hA'₀_neg.ne).ne'
  have hV_sub : waveVelocity s (densityS2 α κ) 0 - s = -s / R₀ := by
    rw [waveVelocity_def]; change s * (1 - 1 / R₀) - s = -s / R₀
    field_simp [hR₀_pos.ne']; ring
  change (y_minus 2 = y_plus 2 ∧
      y_plus 0 - y_minus 0 = ((R₀ ^ 3 / (κ * |A'₀|) : ℝ) : ℂ) * y_plus 2 ∧
      ((waveVelocity s (densityS2 α κ) 0 - s : ℝ) : ℂ) * (y_plus 0 - y_minus 0) +
        (R₀ : ℂ) * (y_plus 1 - y_minus 1) = 0) ↔
    (y_minus 2 = y_plus 2 ∧ y_plus - y_minus = jumpVector s κ R₀ A'₀ (y_plus 2))
  rw [hV_sub]
  constructor
  · rintro ⟨h2, hj0, hflux⟩
    refine ⟨h2, ?_⟩
    ext i; rw [Pi.sub_apply, jumpVector_def]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      rw [hj0]; push_cast; field_simp [hκc, hA'₀c]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        smul_eq_mul]
      rw [hj0] at hflux; push_cast at hflux ⊢
      field_simp [hR₀c, hκc, hA'₀c] at hflux
      have hflux' : -((s : ℂ) * (R₀ : ℂ) * y_plus 2) +
          (κ : ℂ) * ((|A'₀| : ℝ) : ℂ) * (y_plus 1 - y_minus 1) = 0 :=
        (mul_eq_zero.mp (by linear_combination hflux)).resolve_left hR₀c
      field_simp [hκc, hA'₀c]
      linear_combination hflux'
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, smul_eq_mul, mul_zero]
      exact sub_eq_zero.mpr h2.symm
  · rintro ⟨h2, hjump⟩
    have hj0 := congrFun hjump 0
    have hj1 := congrFun hjump 1
    rw [Pi.sub_apply, jumpVector_def] at hj0 hj1
    simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul] at hj0 hj1
    refine ⟨h2, ?_, ?_⟩
    · rw [hj0]; push_cast; field_simp [hκc, hA'₀c]
    · rw [hj0, hj1]; push_cast; field_simp [hR₀c, hκc, hA'₀c]; ring

/-- **PDE-to-ODE Eigenmode Reduction for Wave S2**: for $\alpha \in (0, 1)$, $\kappa > 0$, and
$1 < s_2(\alpha, \kappa)$, every moving-frame linearised PDE eigenmode $(\delta\rho, \delta a)$ of
wave S2 lifts via `pdeEigenmodeStateVec` to a smooth half-line Evans ODE eigenmode satisfying
`IsSmoothHalfLineEigenmodeS2`. -/
theorem isSmoothHalfLineEigenmodeS2_of_isLinearizedPDEEigenmode {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) {ζ : ℂ} {δρ δa : ℝ → ℂ}
    (hpde : IsLinearizedPDEEigenmode (speedS2 α κ) κ (densityS2 α κ) (polarityS2 α κ)
      (waveVelocity (speedS2 α κ) (densityS2 α κ)) ζ δρ δa) :
    IsSmoothHalfLineEigenmodeS2 α κ ζ (pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa) := by
  rw [isLinearizedPDEEigenmode_def] at hpde
  rcases hpde with ⟨hdiff, heig, y_minus, y_plus, hlim_neg, hlim_pos, h2, hj0, hflux⟩
  have hs : speedS2 α κ ≠ 0 := (zero_lt_one.trans hs₂).ne'
  have hy_ode := hasDerivAt_evansMatrix_of_linearizedEigenmode (U := {z : ℝ | z ≠ 0}) isOpen_ne
    hs hκ.ne' (fun z _ ↦ (densityS2_pos hκ hs₂ z).ne') (fun _ _ ↦ rfl)
    (fun _ hz ↦ differentiableAt_densityS2_of_ne_zero hκ hs₂ hz)
    (fun z hz ↦ (hdiff z hz).1) (fun z hz ↦ (hdiff z hz).2.1) (fun z hz ↦ (hdiff z hz).2.2) heig
  have hy_eq : (fun z ↦ ![δρ z, linearizedVelocity κ (densityS2 α κ) (fun _ ↦ 0) δρ δa z, δa z]) =
      pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa := funext fun z ↦
    (pdeEigenmodeStateVec_def κ (densityS2 α κ) δρ δa z).symm
  rw [hy_eq] at hy_ode
  rw [isSmoothHalfLineEigenmodeS2_def]
  obtain ⟨h2', hjump⟩ := (interfaceJump_S2_iff hα₀ hα₁ hκ hs₂ y_minus y_plus).mp ⟨h2, hj0, hflux⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, y_minus, y_plus, hlim_neg, hlim_pos, h2', hjump⟩
  · rw [← evansMatrix_S2_eq_constDensityMatrix_of_lt hs₂ hz ζ]; exact hy_ode z hz.ne
  · rw [evansGeneratorS2Pos_eq_evansMatrix_of_gt hα₀ hα₁ hκ hs₂ hz ζ]; exact hy_ode z hz.ne'

/-- **ODE-to-PDE Eigenmode Equivalence for Wave S2**: for $\alpha \in (0, 1)$, $\kappa > 0$, and
$1 < s_2(\alpha, \kappa)$, every smooth half-line Evans ODE eigenmode $y$ satisfying
`IsSmoothHalfLineEigenmodeS2 α κ ζ y` projects to a moving-frame linearised PDE eigenmode
$(y_0, y_2)$ whose lifted state vector agrees identically with $y$ for all $z \ne 0$. -/
theorem isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS2 {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) {ζ : ℂ}
    {y : ℝ → Fin 3 → ℂ} (hode : IsSmoothHalfLineEigenmodeS2 α κ ζ y) :
    IsLinearizedPDEEigenmode (speedS2 α κ) κ (densityS2 α κ) (polarityS2 α κ)
      (waveVelocity (speedS2 α κ) (densityS2 α κ)) ζ (fun z ↦ y z 0) (fun z ↦ y z 2) ∧
    ∀ z ≠ 0, pdeEigenmodeStateVec κ (densityS2 α κ) (fun u ↦ y u 0) (fun u ↦ y u 2) z = y z := by
  rw [isSmoothHalfLineEigenmodeS2_def] at hode
  rcases hode with ⟨hy_neg, hy_pos, y_minus, y_plus, hlim_neg, hlim_pos, h2, hjump⟩
  have hs : speedS2 α κ ≠ 0 := (zero_lt_one.trans hs₂).ne'
  have hy_all : ∀ z ∈ ({u : ℝ | u ≠ 0} : Set ℝ), HasDerivAt y
      (evansMatrix (speedS2 α κ) κ (densityS2 α κ z) (deriv (densityS2 α κ) z)
        (deriv (polarityS2 α κ) z) 0 ζ *ᵥ y z) z := by
    intro z (hz : z ≠ 0)
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [evansMatrix_S2_eq_constDensityMatrix_of_lt hs₂ hlt ζ]; exact hy_neg z hlt
    · rw [← evansGeneratorS2Pos_eq_evansMatrix_of_gt hα₀ hα₁ hκ hs₂ hgt ζ]; exact hy_pos z hgt
  have hpde := linearizedEigenmode_of_hasDerivAt_evansMatrix (A := polarityS2 α κ)
    (mDeriv := fun _ ↦ 0) isOpen_ne hs hκ.ne' (fun z _ ↦ (densityS2_pos hκ hs₂ z).ne')
    (fun _ _ ↦ rfl) (fun _ hz ↦ differentiableAt_densityS2_of_ne_zero hκ hs₂ hz) hy_all
  have hstate : ∀ z ≠ 0,
      pdeEigenmodeStateVec κ (densityS2 α κ) (fun u ↦ y u 0) (fun u ↦ y u 2) z = y z := by
    intro z hz; rw [pdeEigenmodeStateVec_def]; ext i; fin_cases i
    · rfl
    · simpa using (hpde z hz).1
    · rfl
  refine ⟨?_, hstate⟩
  obtain ⟨_, hj0, hflux⟩ := (interfaceJump_S2_iff hα₀ hα₁ hκ hs₂ y_minus y_plus).mpr ⟨h2, hjump⟩
  rw [isLinearizedPDEEigenmode_def]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ (hpde z hz).2, y_minus, y_plus, ?_, ?_, h2, hj0, hflux⟩
  · have hcoord := differentiableAt_pi.mp (hy_all z hz).differentiableAt
    have hev_v : linearizedVelocity κ (densityS2 α κ) (fun _ ↦ 0)
        (fun u ↦ y u 0) (fun u ↦ y u 2) =ᶠ[𝓝 z] fun u ↦ y u 1 := by
      filter_upwards [isOpen_ne.mem_nhds hz] with u hu; exact (hpde u hu).1
    exact ⟨hcoord 0, hcoord 2, (hcoord 1).congr_of_eventuallyEq hev_v⟩
  · refine hlim_neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0); exact (hstate u hu.ne).symm
  · refine hlim_pos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); exact (hstate u hu.ne').symm

/-- **Spatial Translational Zero Mode of Wave S2 ($\zeta = 0$)**: for $\alpha \in (0, 1)$,
$\kappa > 0$, and $1 < s_2(\alpha, \kappa)$, $(R_2', A_2')$ is a nontrivial $L^2(\mathbb{R})$
moving-frame linearised PDE eigenmode of wave S2 at $\zeta = 0$ whose lifted state vector equals
`translationalModeS2 α κ` on $\{z \in \mathbb{R} \mid z \ne 0\}$. -/
theorem isLinearizedPDEEigenmode_S2_zero {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    let δρ₂ : ℝ → ℂ := fun z ↦ ((deriv (densityS2 α κ) z : ℝ) : ℂ)
    let δa₂ : ℝ → ℂ := fun z ↦ ((deriv (polarityS2 α κ) z : ℝ) : ℂ)
    IsLinearizedPDEEigenmode (speedS2 α κ) κ (densityS2 α κ) (polarityS2 α κ)
      (waveVelocity (speedS2 α κ) (densityS2 α κ)) 0 δρ₂ δa₂ ∧
    MemLp (pdeEigenmodeStateVec κ (densityS2 α κ) δρ₂ δa₂) 2 volume ∧
    (∀ z ≠ 0, pdeEigenmodeStateVec κ (densityS2 α κ) δρ₂ δa₂ z = translationalModeS2 α κ z) ∧
    ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS2 α κ) δρ₂ δa₂ z ≠ 0 := by
  intro δρ₂ δa₂
  obtain ⟨hpde₀, hstate₀⟩ := isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS2 hα₀ hα₁ hκ hs₂
    (isSmoothHalfLineEigenmodeS2_translationalModeS2 hα₀ hα₁ hκ hs₂)
  have hρ_eq : ∀ z ≠ 0, translationalModeS2 α κ z 0 = δρ₂ z := by
    intro z hz; dsimp only [δρ₂]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [translationalModeS2_def, ite_eq_left hlt]
      simp [(hasDerivAt_densityS2_of_lt hlt).deriv]
    · rw [translationalModeS2_def, ite_eq_right (not_lt.mpr hgt.le), translationalModeS2Pos_def]
      simp [deriv_densityS2Right_eq_of_gt_zero hgt]
  have ha_eq : ∀ z ≠ 0, translationalModeS2 α κ z 2 = δa₂ z := by
    intro z hz; dsimp only [δa₂]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [translationalModeS2_def, ite_eq_left hlt]
      simp [(hasDerivAt_polarityS2_of_lt hlt).deriv]
    · rw [translationalModeS2_def, ite_eq_right (not_lt.mpr hgt.le), translationalModeS2Pos_def]
      simp [deriv_polarityS2Right_eq_of_gt_zero hgt]
  have hpde := isLinearizedPDEEigenmode_congr_ne_zero' hρ_eq ha_eq hpde₀
  have hstate : ∀ z ≠ 0,
      pdeEigenmodeStateVec κ (densityS2 α κ) δρ₂ δa₂ z = translationalModeS2 α κ z := fun z hz ↦
    (pdeEigenmodeStateVec_eq_of_eqOn_ne_zero' hρ_eq ha_eq hz).symm.trans (hstate₀ z hz)
  have hLp : MemLp (pdeEigenmodeStateVec κ (densityS2 α κ) δρ₂ δa₂) 2 volume := by
    refine (memLp_two_translationalModeS2 hα₀ hα₁ hκ hs₂).ae_eq ?_
    have hne_ae : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne_ae] with z hz; exact (hstate z hz).symm
  have hne : ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS2 α κ) δρ₂ δa₂ z ≠ 0 := by
    refine ⟨-1, by norm_num, fun h0 ↦ ?_⟩
    have h2 := congrFun h0 2
    rw [pdeEigenmodeStateVec_two] at h2
    simp only [Pi.zero_apply, δa₂, Complex.ofReal_eq_zero] at h2
    exact (deriv_polarityS2_neg hα₀ hα₁ hκ hs₂ (-1)).ne h2
  exact ⟨hpde, hLp, hstate, hne⟩

/-- **Two-way $L^2(\mathbb{R})$ PDE point-spectrum characterization of `evansFunctionS2`**: for
$\alpha \in (0, 1)$, $\kappa > 0$, $1 < s_2(\alpha, \kappa)$, and $\mathrm{Re}(\zeta) > 0$,
`evansFunctionS2 α κ ζ = 0` holds if and only if wave S2 admits a nontrivial linearised PDE
eigenmode $(\delta\rho, \delta a)$ whose state vector lies in $L^2(\mathbb{R}, \mathbb{C}^3)$. -/
theorem evansFunctionS2_eq_zero_iff_exists_memLp_pdeEigenmode {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    evansFunctionS2 α κ ζ = 0 ↔
      ∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS2 α κ) κ (densityS2 α κ) (polarityS2 α κ)
          (waveVelocity (speedS2 α κ) (densityS2 α κ)) ζ δρ δa ∧
        MemLp (pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa) 2 volume ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa z ≠ 0 := by
  rw [evansFunctionS2_eq_zero_iff_exists_memLp_eigenmode hα₀ hα₁ hκ hs₂ hζ]
  constructor
  · rintro ⟨y, hode, hLp, z₀, hz₀, hyz₀⟩
    obtain ⟨hpde, hstate⟩ :=
      isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS2 hα₀ hα₁ hκ hs₂ hode
    have hae : y =ᵐ[volume] pdeEigenmodeStateVec κ (densityS2 α κ)
        (fun u ↦ y u 0) (fun u ↦ y u 2) := by
      have hne_ae : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hne_ae] with z hz; exact (hstate z hz).symm
    exact ⟨fun z ↦ y z 0, fun z ↦ y z 2, hpde, hLp.ae_eq hae, z₀, hz₀, by rwa [hstate z₀ hz₀]⟩
  · rintro ⟨δρ, δa, hpde, hLp, z₀, hz₀, hyz₀⟩
    exact ⟨pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa,
      isSmoothHalfLineEigenmodeS2_of_isLinearizedPDEEigenmode hα₀ hα₁ hκ hs₂ hpde, hLp,
      z₀, hz₀, hyz₀⟩

/-- **Two-way bounded PDE point-spectrum characterization of `evansFunctionS2`**: for
$\alpha \in (0, 1)$, $\kappa > 0$, $1 < s_2(\alpha, \kappa)$, and $\mathrm{Re}(\zeta) > 0$,
`evansFunctionS2 α κ ζ = 0` holds if and only if wave S2 admits a nontrivial linearised PDE
eigenmode $(\delta\rho, \delta a)$ whose state vector is uniformly bounded on $z \ne 0$. -/
theorem evansFunctionS2_eq_zero_iff_exists_bdd_pdeEigenmode {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    evansFunctionS2 α κ ζ = 0 ↔
      ∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS2 α κ) κ (densityS2 α κ) (polarityS2 α κ)
          (waveVelocity (speedS2 α κ) (densityS2 α κ)) ζ δρ δa ∧
        (∃ B : ℝ, ∀ z ≠ 0, ‖pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa z‖ ≤ B) ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa z ≠ 0 := by
  rw [evansFunctionS2_eq_zero_iff_exists_bdd_eigenmode hα₀ hα₁ hκ hs₂ hζ]
  constructor
  · rintro ⟨y, hode, ⟨B, hB⟩, z₀, hz₀, hyz₀⟩
    obtain ⟨hpde, hstate⟩ :=
      isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS2 hα₀ hα₁ hκ hs₂ hode
    exact ⟨fun z ↦ y z 0, fun z ↦ y z 2, hpde,
      ⟨B, fun z hz ↦ by rw [hstate z hz]; exact hB z hz⟩,
      z₀, hz₀, by rwa [hstate z₀ hz₀]⟩
  · rintro ⟨δρ, δa, hpde, hbdd, z₀, hz₀, hyz₀⟩
    exact ⟨pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa,
      isSmoothHalfLineEigenmodeS2_of_isLinearizedPDEEigenmode hα₀ hα₁ hκ hs₂ hpde, hbdd,
      z₀, hz₀, hyz₀⟩

/-- **PDE-Level $C_2$ Argument Principle Spectral-Stability Theorem for Wave S2**:
if `evansFunctionS2 α κ` avoids $0$ on `contourC2 r_i r_o` and its logarithmic-derivative contour
integral along `contourC2 r_i r_o` vanishes, then wave S2 admits neither nontrivial
$L^2(\mathbb{R})$ nor nontrivial bounded linearised PDE eigenmodes in
`openHalfAnnulusC2 r_i r_o`. -/
theorem waveS2_contourC2_no_pdeEigenmode {α κ r_i r_o : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₂ : 1 < speedS2 α κ)
    (hri : 0 < r_i) (hio : r_i < r_o)
    (havoid : ∀ t ∈ Set.uIcc 0 (2 * Real.pi + 2 * (r_o - r_i)),
      evansFunctionS2 α κ (contourC2 r_i r_o t) ≠ 0)
    (harg : ∫ t in (0 : ℝ)..(2 * Real.pi + 2 * (r_o - r_i)),
      deriv (contourC2 r_i r_o) t • logDeriv (evansFunctionS2 α κ) (contourC2 r_i r_o t) = 0) :
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o, evansFunctionS2 α κ ζ ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS2 α κ) κ (densityS2 α κ) (polarityS2 α κ)
          (waveVelocity (speedS2 α κ) (densityS2 α κ)) ζ δρ δa ∧
        MemLp (pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa) 2 volume ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa z ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS2 α κ) κ (densityS2 α κ) (polarityS2 α κ)
          (waveVelocity (speedS2 α κ) (densityS2 α κ)) ζ δρ δa ∧
        (∃ B : ℝ, ∀ z ≠ 0, ‖pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa z‖ ≤ B) ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS2 α κ) δρ δa z ≠ 0) := by
  have hno_zeros := (evansFunctionS2_contourC2_no_eigenmode hα₀ hα₁ hκ hs₂ hri hio havoid harg).1
  refine ⟨hno_zeros, fun ζ hζ hex ↦ hno_zeros ζ hζ ?_, fun ζ hζ hex ↦ hno_zeros ζ hζ ?_⟩
  · exact (evansFunctionS2_eq_zero_iff_exists_memLp_pdeEigenmode hα₀ hα₁ hκ hs₂
      (mem_openHalfAnnulusC2_iff.mp hζ).1).mpr hex
  · exact (evansFunctionS2_eq_zero_iff_exists_bdd_pdeEigenmode hα₀ hα₁ hκ hs₂
      (mem_openHalfAnnulusC2_iff.mp hζ).1).mpr hex

/-! ### 3. Depolarisation Wave S4 Velocity, $T_2$ Transfer, Zero Mode, and Spectral Stability -/

/-- Moving-frame velocity profile $V_4(z) = 1 - V_{2, 1 - \alpha}(-z)$ of the colliding-sheet
depolarisation wave S4. -/
noncomputable def velocityS4 (α κ z : ℝ) : ℝ :=
  1 - waveVelocity (speedS2 (1 - α) κ) (densityS2 (1 - α) κ) (-z)

/-- Definitional unfolding of `velocityS4`. -/
theorem velocityS4_def (α κ z : ℝ) :
    velocityS4 α κ z = 1 - waveVelocity (speedS2 (1 - α) κ) (densityS2 (1 - α) κ) (-z) := by rfl

/-- Explicit mass-conservation formula $V_4(z) = s_4 + (1 - s_4) / R_4(z)$ when
$s_4(\alpha, \kappa) < 0$. -/
theorem velocityS4_eq_speedS4_add_div {α κ : ℝ} (hs₄ : speedS4 α κ < 0) (z : ℝ) :
    velocityS4 α κ z = speedS4 α κ + (1 - speedS4 α κ) / densityS4 α κ z := by
  have hs2' : speedS2 (1 - α) κ = 1 - speedS4 α κ := by
    rw [speedS4_eq_transformT2WaveSpeed_S2, transformT2WaveSpeed_def]; ring
  have hR4 : densityS2 (1 - α) κ (-z) = densityS4 α κ z := by
    rw [densityS4_eq_transformT2WaveDensity_S2 hs₄, transformT2WaveDensity_def]
  rw [velocityS4_def, waveVelocity_def, hs2', hR4]; ring

/-- Away from the threshold interface $z = 0$, `velocityS4` agrees identically with the physical
continuum cell velocity `continuumVelocity` of wave S4 evaluated at $t = 0$. -/
theorem velocityS4_eq_continuumVelocity {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) (hz : z ≠ 0) :
    velocityS4 α κ z = continuumVelocity α κ
      (fun x t ↦ densityS4 α κ (x - speedS4 α κ * t))
      (fun x t ↦ polarityS4 α κ (x - speedS4 α κ * t)) z 0 := by
  have hα'₀ : 0 < 1 - α := sub_pos.mpr hα₁
  have hα'₁ : 1 - α < 1 := by linarith
  have hs₂' : 1 < speedS2 (1 - α) κ := speedS4_neg_iff.mp hs₄
  let ρ₂ : ℝ → ℝ → ℝ := fun y τ ↦ densityS2 (1 - α) κ (y - speedS2 (1 - α) κ * τ)
  let a₂ : ℝ → ℝ → ℝ := fun y τ ↦ polarityS2 (1 - α) κ (y - speedS2 (1 - α) κ * τ)
  have hρ_eq : (fun x t ↦ densityS4 α κ (x - speedS4 α κ * t)) = transformT2Density ρ₂ := by
    ext x t
    rw [densityS4_eq_transformT2WaveDensity_S2 hs₄, speedS4_eq_transformT2WaveSpeed_S2]
    exact (transformT2Density_travellingWave (densityS2 (1 - α) κ) (speedS2 (1 - α) κ) x t).symm
  have ha_eq : (fun x t ↦ polarityS4 α κ (x - speedS4 α κ * t)) = transformT2Polarity a₂ := by
    ext x t
    rw [polarityS4_eq_transformT2WavePolarity_S2 hs₄, speedS4_eq_transformT2WaveSpeed_S2]
    exact (transformT2Polarity_travellingWave (polarityS2 (1 - α) κ) (speedS2 (1 - α) κ) x t).symm
  have hnz : (0 : ℝ) - z ≠ 0 := by simpa using neg_ne_zero.mpr hz
  have hρ₂_diff : DifferentiableAt ℝ (fun y ↦ ρ₂ y 0) (0 - z) := by
    simpa [ρ₂] using differentiableAt_densityS2_of_ne_zero hκ hs₂' hnz
  have ha₂_ne : a₂ (0 - z) 0 ≠ 1 - α := by
    dsimp [a₂]; rw [mul_zero, sub_zero, zero_sub]
    intro heq
    exact neg_ne_zero.mpr hz
      ((strictAnti_polarityS2 hα'₀ hα'₁ hκ hs₂').injective (by rwa [polarityS2_zero hs₂']))
  have hsol₂ := isTravellingWaveODESolutionOn_ne_zero_S2 hα'₀ hα'₁ hκ hs₂'
  rw [hρ_eq, ha_eq]
  nth_rw 2 [← sub_sub_cancel 1 α]
  rw [continuumVelocity_transformT2 hρ₂_diff ha₂_ne]
  have hcw := continuumVelocity_travellingWave (A := polarityS2 (1 - α) κ) hκ.ne' hsol₂
    (x := -z) (t := 0) (by simpa using neg_ne_zero.mpr hz)
  dsimp only [ρ₂, a₂]
  rw [zero_sub, hcw, mul_zero, sub_zero, velocityS4_def]

/-- **Exact Two-Way $T_2$ Eigenmode Equivalence ($\mathrm{S4} \leftrightarrow \mathrm{S2}$)**:
for $\alpha \in (0, 1)$, $\kappa > 0$, and $s_4(\alpha, \kappa) < 0$, $(\delta\rho, \delta a)$ is a
moving-frame linearised PDE eigenmode of the depolarisation wave S4 at $(\alpha, \kappa)$ if and
only if $(T_2 \delta\rho, T_2 \delta a)$ is a moving-frame linearised PDE eigenmode of the
polarisation wave S2 at $(1 - \alpha, \kappa)$ with the same spectral parameter
$\zeta \in \mathbb{C}$. -/
theorem isLinearizedPDEEigenmode_S4_iff_S2 {α κ : ℝ} (hκ : 0 < κ) (hs₄ : speedS4 α κ < 0)
    (ζ : ℂ) (δρ δa : ℝ → ℂ) :
    IsLinearizedPDEEigenmode (speedS4 α κ) κ (densityS4 α κ) (polarityS4 α κ) (velocityS4 α κ)
      ζ δρ δa ↔
    IsLinearizedPDEEigenmode (speedS2 (1 - α) κ) κ (densityS2 (1 - α) κ) (polarityS2 (1 - α) κ)
      (waveVelocity (speedS2 (1 - α) κ) (densityS2 (1 - α) κ)) ζ
      (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa) := by
  have hs₂' : 1 < speedS2 (1 - α) κ := speedS4_neg_iff.mp hs₄
  have hR₂ : ∀ z ≠ 0, DifferentiableAt ℝ (densityS2 (1 - α) κ) z :=
    fun _ hz ↦ differentiableAt_densityS2_of_ne_zero hκ hs₂' hz
  have hV₂ : ∀ z ≠ 0,
      DifferentiableAt ℝ (waveVelocity (speedS2 (1 - α) κ) (densityS2 (1 - α) κ)) z :=
    fun z hz ↦ (hasDerivAt_waveVelocity
      (densityS2_pos hκ hs₂' z).ne' (hR₂ z hz).hasDerivAt |>.differentiableAt)
  have hiff := isLinearizedPDEEigenmode_transformT2_iff (s := speedS2 (1 - α) κ) (κ := κ)
    (A := polarityS2 (1 - α) κ) hR₂ hV₂ ζ
    (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa)
  rwa [← speedS4_eq_transformT2WaveSpeed_S2, ← densityS4_eq_transformT2WaveDensity_S2 hs₄,
    ← polarityS4_eq_transformT2WavePolarity_S2 hs₄, ← funext (velocityS4_def α κ),
    transformT2PerturbDensity_involutive, transformT2PerturbPolarity_involutive] at hiff

private theorem pdeEigenmodeStateVec_S4_eq {α κ : ℝ} (hs₄ : speedS4 α κ < 0)
    (δρ δa : ℝ → ℂ) :
    pdeEigenmodeStateVec κ (densityS4 α κ) δρ δa =
      transformT2StateVec (pdeEigenmodeStateVec κ (densityS2 (1 - α) κ)
        (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa)) := by
  nth_rw 1 [densityS4_eq_transformT2WaveDensity_S2 hs₄,
    ← transformT2PerturbDensity_involutive δρ, ← transformT2PerturbPolarity_involutive δa]
  rw [pdeEigenmodeStateVec_transformT2]

/-- **Spatial Translational Zero Mode of Wave S4 ($\zeta = 0$)**: for $\alpha \in (0, 1)$,
$\kappa > 0$, and $s_4(\alpha, \kappa) < 0$, the spatial profile derivative $(R_4', A_4')$ obtained
by applying $T_2$ to `-translationalModeS2 (1 - α) κ` is a nontrivial $L^2(\mathbb{R})$
moving-frame linearised PDE eigenmode of S4 at $\zeta = 0$ whose lifted state vector equals
$(R_4'(z), V_4'(z), A_4'(z))^T = -\mathcal{J}(y_{0, \mathrm{S2}}(1 - \alpha, \kappa))(z)$ for all
$z \ne 0$. -/
theorem isLinearizedPDEEigenmode_S4_zero {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) :
    let δρ₄ : ℝ → ℂ := fun z ↦ ((deriv (densityS4 α κ) z : ℝ) : ℂ)
    let δa₄ : ℝ → ℂ := fun z ↦ ((deriv (polarityS4 α κ) z : ℝ) : ℂ)
    IsLinearizedPDEEigenmode (speedS4 α κ) κ (densityS4 α κ) (polarityS4 α κ) (velocityS4 α κ)
      0 δρ₄ δa₄ ∧
    MemLp (pdeEigenmodeStateVec κ (densityS4 α κ) δρ₄ δa₄) 2 volume ∧
    (∀ z ≠ 0, pdeEigenmodeStateVec κ (densityS4 α κ) δρ₄ δa₄ z =
      -transformT2StateVec (translationalModeS2 (1 - α) κ) z) ∧
    (∀ z ≠ 0, pdeEigenmodeStateVec κ (densityS4 α κ) δρ₄ δa₄ z =
      ![((deriv (densityS4 α κ) z : ℝ) : ℂ),
        ((deriv (velocityS4 α κ) z : ℝ) : ℂ),
        ((deriv (polarityS4 α κ) z : ℝ) : ℂ)]) ∧
    ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS4 α κ) δρ₄ δa₄ z ≠ 0 := by
  intro δρ₄ δa₄
  have hα'₀ : 0 < 1 - α := sub_pos.mpr hα₁
  have hα'₁ : 1 - α < 1 := by linarith
  have hs₂' : 1 < speedS2 (1 - α) κ := speedS4_neg_iff.mp hs₄
  let Y₂ : ℝ → Fin 3 → ℂ := -translationalModeS2 (1 - α) κ
  have hode_neg : IsSmoothHalfLineEigenmodeS2 (1 - α) κ 0 Y₂ := by
    have h0 := isSmoothHalfLineEigenmodeS2_translationalModeS2 hα'₀ hα'₁ hκ hs₂'
    rw [isSmoothHalfLineEigenmodeS2_def] at h0 ⊢
    rcases h0 with ⟨hn, hp, ym, yp, hln, hlp, h2, hj⟩
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, -ym, -yp, hln.neg, hlp.neg, by simp [h2], ?_⟩
    · exact (hn z hz).neg.congr_deriv (by simp [Y₂, Matrix.mulVec_neg])
    · exact (hp z hz).neg.congr_deriv (by simp [Y₂, Matrix.mulVec_neg])
    · ext i
      have hi := congrFun hj i
      rw [Pi.sub_apply, jumpVector_def] at hi ⊢
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [neg_div]; linear_combination -hi
  obtain ⟨hpde_Y₂, hstate_Y₂⟩ :=
    isLinearizedPDEEigenmode_of_isSmoothHalfLineEigenmodeS2 hα'₀ hα'₁ hκ hs₂' hode_neg
  let δρ_t2 := transformT2PerturbDensity (fun u ↦ Y₂ u 0)
  let δa_t2 := transformT2PerturbPolarity (fun u ↦ Y₂ u 2)
  have hpde_t2 : IsLinearizedPDEEigenmode (speedS4 α κ) κ (densityS4 α κ) (polarityS4 α κ)
      (velocityS4 α κ) 0 δρ_t2 δa_t2 := by
    rw [isLinearizedPDEEigenmode_S4_iff_S2 hκ hs₄]
    simpa [δρ_t2, δa_t2] using hpde_Y₂
  have hρ_eq : ∀ z ≠ 0, δρ_t2 z = δρ₄ z := by
    intro z hz; dsimp [δρ_t2, δρ₄, Y₂]
    rw [transformT2PerturbDensity_def, densityS4_eq_transformT2WaveDensity_S2 hs₄,
      funext (transformT2WaveDensity_def (densityS2 (1 - α) κ)), deriv_comp_neg]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hnz : 0 < -z := neg_pos.mpr hlt
      rw [translationalModeS2_def, ite_eq_right (not_lt.mpr hnz.le), translationalModeS2Pos_def,
        deriv_densityS2Right_eq_of_gt_zero hnz]; simp
    · have hnz : -z < 0 := neg_neg_of_pos hgt
      rw [translationalModeS2_def, ite_eq_left hnz, (hasDerivAt_densityS2_of_lt hnz).deriv]; simp
  have ha_eq : ∀ z ≠ 0, δa_t2 z = δa₄ z := by
    intro z hz; dsimp [δa_t2, δa₄, Y₂]
    rw [transformT2PerturbPolarity_def, neg_neg,
      polarityS4_eq_transformT2WavePolarity_S2 hs₄,
      funext (transformT2WavePolarity_def (polarityS2 (1 - α) κ)),
      deriv_const_sub, deriv_comp_neg, neg_neg]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hnz : 0 < -z := neg_pos.mpr hlt
      rw [translationalModeS2_def, ite_eq_right (not_lt.mpr hnz.le), translationalModeS2Pos_def,
        deriv_polarityS2Right_eq_of_gt_zero hnz]; simp
    · have hnz : -z < 0 := neg_neg_of_pos hgt
      rw [translationalModeS2_def, ite_eq_left hnz, (hasDerivAt_polarityS2_of_lt hnz).deriv]; simp
  have hpde₄ := isLinearizedPDEEigenmode_congr_ne_zero' hρ_eq ha_eq hpde_t2
  have hY₂_t2 : transformT2StateVec Y₂ = -transformT2StateVec (translationalModeS2 (1 - α) κ) := by
    ext z i; rw [transformT2StateVec_def, Pi.neg_apply, transformT2StateVec_def]
    fin_cases i <;> simp [Y₂]
  have hstate_eq_t2 : ∀ z ≠ 0, pdeEigenmodeStateVec κ (densityS4 α κ) δρ₄ δa₄ z =
      transformT2StateVec Y₂ z := by
    intro z hz
    rw [← pdeEigenmodeStateVec_eq_of_eqOn_ne_zero' hρ_eq ha_eq hz,
      densityS4_eq_transformT2WaveDensity_S2 hs₄]
    have hc := congrFun (pdeEigenmodeStateVec_transformT2 κ (densityS2 (1 - α) κ)
      (fun u ↦ Y₂ u 0) (fun u ↦ Y₂ u 2)) z
    dsimp only [δρ_t2, δa_t2]
    rw [hc, transformT2StateVec_def, transformT2StateVec_def, hstate_Y₂ (-z) (neg_ne_zero.mpr hz)]
  have hvec_deriv : ∀ z ≠ 0, transformT2StateVec Y₂ z =
      ![((deriv (densityS4 α κ) z : ℝ) : ℂ),
        ((deriv (velocityS4 α κ) z : ℝ) : ℂ),
        ((deriv (polarityS4 α κ) z : ℝ) : ℂ)] := by
    intro z hz; ext i; fin_cases i
    · rw [transformT2StateVec_def]
      have h := hρ_eq z hz; dsimp only [δρ_t2] at h
      rwa [transformT2PerturbDensity_def] at h
    · rw [transformT2StateVec_def]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Y₂,
        Pi.neg_apply, neg_neg]
      rw [funext (velocityS4_def α κ), deriv_const_sub, deriv_comp_neg, neg_neg]
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hnz : 0 < -z := neg_pos.mpr hlt
        have hdV := hasDerivAt_waveVelocity (s := speedS2 (1 - α) κ)
          (densityS2_pos hκ hs₂' (-z)).ne' (hasDerivAt_densityS2_of_gt hκ hs₂' hnz)
        rw [translationalModeS2_def, ite_eq_right (not_lt.mpr hnz.le), translationalModeS2Pos_def,
          hdV.deriv, ← (hasDerivAt_densityS2_of_gt hκ hs₂' hnz).deriv,
          deriv_densityS2Right_eq_of_gt_zero hnz, densityS2Right_eq_densityS2_of_nonneg hnz.le]
        simp
      · have hnz : -z < 0 := neg_neg_of_pos hgt
        have hdV : HasDerivAt (waveVelocity (speedS2 (1 - α) κ) (densityS2 (1 - α) κ)) 0 (-z) := by
          simpa using hasDerivAt_waveVelocity (s := speedS2 (1 - α) κ)
            (densityS2_pos hκ hs₂' (-z)).ne' (hasDerivAt_densityS2_of_lt hnz)
        rw [translationalModeS2_def, ite_eq_left hnz, hdV.deriv]; simp
    · rw [transformT2StateVec_def]
      have h := ha_eq z hz; dsimp only [δa_t2] at h
      rwa [transformT2PerturbPolarity_def] at h
  have hLp₄ : MemLp (pdeEigenmodeStateVec κ (densityS4 α κ) δρ₄ δa₄) 2 volume := by
    have hLp_Y₂ : MemLp (transformT2StateVec Y₂) 2 volume :=
      memLp_two_transformT2StateVec_iff.mpr (memLp_two_translationalModeS2 hα'₀ hα'₁ hκ hs₂').neg
    have hne_ae : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
    refine hLp_Y₂.ae_eq ?_
    filter_upwards [hne_ae] with z hz; exact (hstate_eq_t2 z hz).symm
  have hne₄ : ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS4 α κ) δρ₄ δa₄ z ≠ 0 := by
    refine ⟨1, one_ne_zero, fun h0 ↦ ?_⟩
    have h2 := congrFun ((hstate_eq_t2 1 one_ne_zero).symm.trans h0) 2
    rw [hvec_deriv 1 one_ne_zero] at h2
    simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Pi.zero_apply, Complex.ofReal_eq_zero] at h2
    rw [polarityS4_eq_transformT2WavePolarity_S2 hs₄,
      funext (transformT2WavePolarity_def (polarityS2 (1 - α) κ)),
      deriv_const_sub, deriv_comp_neg, neg_neg] at h2
    exact (deriv_polarityS2_neg hα'₀ hα'₁ hκ hs₂' (-1)).ne h2
  exact ⟨hpde₄, hLp₄, fun z hz ↦ by rw [hstate_eq_t2 z hz, hY₂_t2]; rfl,
    fun z hz ↦ (hstate_eq_t2 z hz).trans (hvec_deriv z hz), hne₄⟩

/-- **Two-way $L^2(\mathbb{R})$ PDE point-spectrum characterization for Wave S4**: for
$\alpha \in (0, 1)$, $\kappa > 0$, $s_4(\alpha, \kappa) < 0$, and $\mathrm{Re}(\zeta) > 0$, wave S4
at $(\alpha, \kappa)$ admits a nontrivial $L^2(\mathbb{R})$ linearised PDE eigenmode at $\zeta$ if
and only if `evansFunctionS2 (1 - α) κ ζ = 0`. -/
theorem exists_memLp_pdeEigenmode_S4_iff_evansFunctionS2_eq_zero {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₄ : speedS4 α κ < 0) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (∃ δρ δa : ℝ → ℂ,
      IsLinearizedPDEEigenmode (speedS4 α κ) κ (densityS4 α κ) (polarityS4 α κ)
        (velocityS4 α κ) ζ δρ δa ∧
      MemLp (pdeEigenmodeStateVec κ (densityS4 α κ) δρ δa) 2 volume ∧
      ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS4 α κ) δρ δa z ≠ 0) ↔
    evansFunctionS2 (1 - α) κ ζ = 0 := by
  have hs₂' : 1 < speedS2 (1 - α) κ := speedS4_neg_iff.mp hs₄
  rw [evansFunctionS2_eq_zero_iff_exists_memLp_pdeEigenmode (sub_pos.mpr hα₁) (by linarith)
    hκ hs₂' hζ]
  constructor
  · rintro ⟨δρ, δa, hpde, hLp, z₀, hz₀, hyz₀⟩
    rw [pdeEigenmodeStateVec_S4_eq hs₄ δρ δa] at hLp hyz₀
    refine ⟨transformT2PerturbDensity δρ, transformT2PerturbPolarity δa,
      (isLinearizedPDEEigenmode_S4_iff_S2 hκ hs₄ ζ δρ δa).mp hpde,
      memLp_two_transformT2StateVec_iff.mp hLp, -z₀, neg_ne_zero.mpr hz₀, ?_⟩
    rwa [← norm_ne_zero_iff, ← norm_transformT2StateVec, norm_ne_zero_iff]
  · rintro ⟨δρ₂, δa₂, hpde₂, hLp₂, z₀, hz₀, hyz₀⟩
    let δρ := transformT2PerturbDensity δρ₂
    let δa := transformT2PerturbPolarity δa₂
    refine ⟨δρ, δa, ?_, ?_, -z₀, neg_ne_zero.mpr hz₀, ?_⟩
    · rw [isLinearizedPDEEigenmode_S4_iff_S2 hκ hs₄]; simpa [δρ, δa] using hpde₂
    · rw [pdeEigenmodeStateVec_S4_eq hs₄ δρ δa]
      simpa [δρ, δa] using memLp_two_transformT2StateVec_iff.mpr hLp₂
    · rw [pdeEigenmodeStateVec_S4_eq hs₄ δρ δa, ← norm_ne_zero_iff,
        norm_transformT2StateVec, neg_neg, norm_ne_zero_iff]
      simpa [δρ, δa] using hyz₀

/-- **Two-way bounded PDE point-spectrum characterization for Wave S4**: for $\alpha \in (0, 1)$,
$\kappa > 0$, $s_4(\alpha, \kappa) < 0$, and $\mathrm{Re}(\zeta) > 0$, wave S4 at $(\alpha, \kappa)$
admits a nontrivial bounded linearised PDE eigenmode at $\zeta$ if and only if
`evansFunctionS2 (1 - α) κ ζ = 0`. -/
theorem exists_bdd_pdeEigenmode_S4_iff_evansFunctionS2_eq_zero {α κ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₄ : speedS4 α κ < 0) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (∃ δρ δa : ℝ → ℂ,
      IsLinearizedPDEEigenmode (speedS4 α κ) κ (densityS4 α κ) (polarityS4 α κ)
        (velocityS4 α κ) ζ δρ δa ∧
      (∃ B : ℝ, ∀ z ≠ 0, ‖pdeEigenmodeStateVec κ (densityS4 α κ) δρ δa z‖ ≤ B) ∧
      ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS4 α κ) δρ δa z ≠ 0) ↔
    evansFunctionS2 (1 - α) κ ζ = 0 := by
  have hs₂' : 1 < speedS2 (1 - α) κ := speedS4_neg_iff.mp hs₄
  rw [evansFunctionS2_eq_zero_iff_exists_bdd_pdeEigenmode (sub_pos.mpr hα₁) (by linarith)
    hκ hs₂' hζ]
  constructor
  · rintro ⟨δρ, δa, hpde, ⟨B, hB⟩, z₀, hz₀, hyz₀⟩
    rw [pdeEigenmodeStateVec_S4_eq hs₄ δρ δa] at hB hyz₀
    refine ⟨transformT2PerturbDensity δρ, transformT2PerturbPolarity δa,
      (isLinearizedPDEEigenmode_S4_iff_S2 hκ hs₄ ζ δρ δa).mp hpde, ⟨B, fun z hz ↦ ?_⟩,
      -z₀, neg_ne_zero.mpr hz₀, ?_⟩
    · have hb := hB (-z) (neg_ne_zero.mpr hz)
      rwa [norm_transformT2StateVec, neg_neg] at hb
    · rwa [← norm_ne_zero_iff, ← norm_transformT2StateVec, norm_ne_zero_iff]
  · rintro ⟨δρ₂, δa₂, hpde₂, ⟨B, hB₂⟩, z₀, hz₀, hyz₀⟩
    let δρ := transformT2PerturbDensity δρ₂
    let δa := transformT2PerturbPolarity δa₂
    refine ⟨δρ, δa, ?_, ⟨B, fun z hz ↦ ?_⟩, -z₀, neg_ne_zero.mpr hz₀, ?_⟩
    · rw [isLinearizedPDEEigenmode_S4_iff_S2 hκ hs₄]; simpa [δρ, δa] using hpde₂
    · rw [pdeEigenmodeStateVec_S4_eq hs₄ δρ δa, norm_transformT2StateVec]
      simpa [δρ, δa] using hB₂ (-z) (neg_ne_zero.mpr hz)
    · rw [pdeEigenmodeStateVec_S4_eq hs₄ δρ δa, ← norm_ne_zero_iff,
        norm_transformT2StateVec, neg_neg, norm_ne_zero_iff]
      simpa [δρ, δa] using hyz₀

/-- **$C_2$ Argument Principle Spectral-Stability Theorem for Depolarisation Wave S4**
(`main.tex` lines 248, 677, 877):
let $\alpha \in (0, 1)$, $\kappa > 0$, $s_4(\alpha, \kappa) < 0$, and $0 < r_i < r_o$. Suppose
`evansFunctionS2 (1 - α) κ` avoids $0$ along `contourC2 r_i r_o` and its logarithmic-derivative
contour integral along `contourC2 r_i r_o` equals $0$. Then for every
$\zeta \in \mathrm{openHalfAnnulusC2}(r_i, r_o)$:
1. `evansFunctionS2 (1 - α) κ ζ ≠ 0`;
2. Wave S4 at $(\alpha, \kappa)$ admits **no** nontrivial $L^2(\mathbb{R})$ linearised PDE
   eigenmode at $\zeta$;
3. Wave S4 at $(\alpha, \kappa)$ admits **no** nontrivial bounded linearised PDE eigenmode at
   $\zeta$. -/
theorem waveS4_contourC2_no_pdeEigenmode {α κ r_i r_o : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hs₄ : speedS4 α κ < 0)
    (hri : 0 < r_i) (hio : r_i < r_o)
    (havoid : ∀ t ∈ Set.uIcc 0 (2 * Real.pi + 2 * (r_o - r_i)),
      evansFunctionS2 (1 - α) κ (contourC2 r_i r_o t) ≠ 0)
    (harg : ∫ t in (0 : ℝ)..(2 * Real.pi + 2 * (r_o - r_i)),
      deriv (contourC2 r_i r_o) t •
        logDeriv (evansFunctionS2 (1 - α) κ) (contourC2 r_i r_o t) = 0) :
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o, evansFunctionS2 (1 - α) κ ζ ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS4 α κ) κ (densityS4 α κ) (polarityS4 α κ)
          (velocityS4 α κ) ζ δρ δa ∧
        MemLp (pdeEigenmodeStateVec κ (densityS4 α κ) δρ δa) 2 volume ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS4 α κ) δρ δa z ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ δρ δa : ℝ → ℂ,
        IsLinearizedPDEEigenmode (speedS4 α κ) κ (densityS4 α κ) (polarityS4 α κ)
          (velocityS4 α κ) ζ δρ δa ∧
        (∃ B : ℝ, ∀ z ≠ 0, ‖pdeEigenmodeStateVec κ (densityS4 α κ) δρ δa z‖ ≤ B) ∧
        ∃ z ≠ 0, pdeEigenmodeStateVec κ (densityS4 α κ) δρ δa z ≠ 0) := by
  have hs₂' : 1 < speedS2 (1 - α) κ := speedS4_neg_iff.mp hs₄
  have hno_zeros := (evansFunctionS2_contourC2_no_eigenmode (sub_pos.mpr hα₁) (by linarith)
    hκ hs₂' hri hio havoid harg).1
  refine ⟨hno_zeros, fun ζ hζ hex ↦ hno_zeros ζ hζ ?_, fun ζ hζ hex ↦ hno_zeros ζ hζ ?_⟩
  · exact (exists_memLp_pdeEigenmode_S4_iff_evansFunctionS2_eq_zero hα₀ hα₁ hκ hs₄
      (mem_openHalfAnnulusC2_iff.mp hζ).1).mp hex
  · exact (exists_bdd_pdeEigenmode_S4_iff_evansFunctionS2_eq_zero hα₀ hα₁ hκ hs₄
      (mem_openHalfAnnulusC2_iff.mp hζ).1).mp hex

/-! ### 4. Master Four-Wave Intended-Domain Synthesis at $(\alpha, \kappa) = (1/2, 4)$ -/

/-- **Master Four-Wave Intended-Domain Synthesis at $(\alpha, \kappa) = (1/2, 4)$**:
simultaneously verifies on a concrete non-degenerate parameter pair where all four waves S1, S2, S3,
and S4 are physical ($s_1 = -2 < 0$, $s_2 = 2 > 1$, $s_3 = 3 > 1$, $s_4 = -1 < 0$):
1. Essential- and absolute-spectrum coincidence of S1 and S2, with strict absolute stability
   $\mathrm{Re}(\zeta) \le -1 / 4 < 0$ for every $\zeta \in \Sigma_{\mathrm{abs}}$;
2. Complex analyticity on `evansDomain (-2) 4` and vanishing at $\zeta = 0$ of both genuine Evans
   functions `evansFunctionS1 (1/2) 4` and `evansFunctionS2 (1/2) 4`;
3. Existence of nontrivial $L^2(\mathbb{R})$ moving-frame linearised PDE translational zero modes
   (`IsLinearizedPDEEigenmode ... 0`) for **all four** travelling waves S1, S2, S3, and S4. -/
theorem all_four_waves_spectral_synthesis_half_four :
    essentialSpectrumSet (speedS2 (1 / 2) 4) 4 = essentialSpectrumSet (speedS1 (1 / 2) 4) 4 ∧
    absoluteSpectrumS2 (speedS2 (1 / 2) 4) 4 = absoluteSpectrumS1 (speedS1 (1 / 2) 4) 4 ∧
    (∀ ζ ∈ absoluteSpectrumS1 (speedS1 (1 / 2) 4) 4, ζ.re ≤ -1 / 4) ∧
    AnalyticOnNhd ℂ (evansFunctionS1 (1 / 2) 4) (evansDomain (speedS1 (1 / 2) 4) 4) ∧
    AnalyticOnNhd ℂ (evansFunctionS2 (1 / 2) 4) (evansDomain (speedS1 (1 / 2) 4) 4) ∧
    evansFunctionS1 (1 / 2) 4 0 = 0 ∧
    evansFunctionS2 (1 / 2) 4 0 = 0 ∧
    (∃ δρ δa : ℝ → ℂ,
      IsLinearizedPDEEigenmode (speedS1 (1 / 2) 4) 4 (densityS1 (1 / 2) 4) (polarityS1 (1 / 2) 4)
        (waveVelocity (speedS1 (1 / 2) 4) (densityS1 (1 / 2) 4)) 0 δρ δa ∧
      MemLp (pdeEigenmodeStateVec 4 (densityS1 (1 / 2) 4) δρ δa) 2 volume ∧
      ∃ z ≠ 0, pdeEigenmodeStateVec 4 (densityS1 (1 / 2) 4) δρ δa z ≠ 0) ∧
    (∃ δρ δa : ℝ → ℂ,
      IsLinearizedPDEEigenmode (speedS2 (1 / 2) 4) 4 (densityS2 (1 / 2) 4) (polarityS2 (1 / 2) 4)
        (waveVelocity (speedS2 (1 / 2) 4) (densityS2 (1 / 2) 4)) 0 δρ δa ∧
      MemLp (pdeEigenmodeStateVec 4 (densityS2 (1 / 2) 4) δρ δa) 2 volume ∧
      ∃ z ≠ 0, pdeEigenmodeStateVec 4 (densityS2 (1 / 2) 4) δρ δa z ≠ 0) ∧
    (∃ δρ δa : ℝ → ℂ,
      IsLinearizedPDEEigenmode (speedS3 (1 / 2) 4) 4 (densityS3 (1 / 2) 4) (polarityS3 (1 / 2) 4)
        (velocityS3 (1 / 2) 4) 0 δρ δa ∧
      MemLp (pdeEigenmodeStateVec 4 (densityS3 (1 / 2) 4) δρ δa) 2 volume ∧
      ∃ z ≠ 0, pdeEigenmodeStateVec 4 (densityS3 (1 / 2) 4) δρ δa z ≠ 0) ∧
    (∃ δρ δa : ℝ → ℂ,
      IsLinearizedPDEEigenmode (speedS4 (1 / 2) 4) 4 (densityS4 (1 / 2) 4) (polarityS4 (1 / 2) 4)
        (velocityS4 (1 / 2) 4) 0 δρ δa ∧
      MemLp (pdeEigenmodeStateVec 4 (densityS4 (1 / 2) 4) δρ δa) 2 volume ∧
      ∃ z ≠ 0, pdeEigenmodeStateVec 4 (densityS4 (1 / 2) 4) δρ δa z ≠ 0) := by
  obtain ⟨hs1, hs2, _, hs4, _⟩ := all_four_waves_physical_half_four
  have hs1_lt : speedS1 (1 / 2) 4 < -1 := by linarith
  have hs2_gt : 1 < speedS2 (1 / 2) 4 := by linarith
  have hs4_lt : speedS4 (1 / 2) 4 < 0 := by linarith
  have hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hκ : (0 : ℝ) < 4 := by norm_num
  obtain ⟨h1_pde, h1_Lp, _, h1_ne⟩ := isLinearizedPDEEigenmode_S1_zero hα₀ hα₁ hκ
  obtain ⟨h2_pde, h2_Lp, _, h2_ne⟩ := isLinearizedPDEEigenmode_S2_zero hα₀ hα₁ hκ hs2_gt
  obtain ⟨h3_pde, h3_Lp, _, _, h3_ne⟩ := isLinearizedPDEEigenmode_S3_zero hα₀ hα₁ hκ
  obtain ⟨h4_pde, h4_Lp, _, _, h4_ne⟩ := isLinearizedPDEEigenmode_S4_zero hα₀ hα₁ hκ hs4_lt
  refine ⟨essentialSpectrumSet_S2_eq_S1 hs1_lt (speedS2_eq_neg_speedS1 (1 / 2) 4) (by norm_num),
    absoluteSpectrumS2_eq_absoluteSpectrumS1 hs1_lt (speedS2_eq_neg_speedS1 (1 / 2) 4) 4,
    fun ζ hζ ↦ ?_,
    analyticOnNhd_evansFunctionS1 hα₀ hα₁ hκ,
    analyticOnNhd_evansFunctionS2 hα₀ hα₁ hκ hs2_gt,
    evansFunctionS1_zero hα₀ hα₁ hκ,
    evansFunctionS2_zero hα₀ hα₁ hκ hs2_gt,
    ⟨_, _, h1_pde, h1_Lp, h1_ne⟩,
    ⟨_, _, h2_pde, h2_Lp, h2_ne⟩,
    ⟨_, _, h3_pde, h3_Lp, h3_ne⟩,
    ⟨_, _, h4_pde, h4_Lp, h4_ne⟩⟩
  have hle := re_le_branchPoint_of_mem_absoluteSpectrumS1
    (by linarith : speedS1 (1 / 2) 4 < 0) hκ hζ
  rw [hs1] at hle
  linarith

end Papers.arxiv_2103_00756

end

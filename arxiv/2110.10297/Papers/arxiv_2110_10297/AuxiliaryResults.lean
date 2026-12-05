module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Danielyan, Spyros Pasias, "On a
   boundary property of Blaschke products", arXiv:2110.10297, https://arxiv.org/abs/2110.10297.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.InnerFunction.PrescribedRadial
public import Papers.arxiv_2110_10297.Defs
public import Papers.arxiv_2110_10297.FatouPotential

import PaperLib.Analysis.Complex.InnerFunction.Radial

/-!
# Section 2 Auxiliary Results: Theorems D and E and Remarks

This module formalizes Section 2 of Arthur A. Danielyan and Spyros Pasias, *On a boundary property
of Blaschke products* (`arXiv:2110.10297`), connecting Berman's theorem (Theorem D), Nicolau's
theorem (Theorem E), the Lebesgue-nullity remark for Theorem E, the $F_\sigma \cap G_\delta$
hypothesis satisfaction remark, and the Fatou disc-algebra remark from Section 3:

* `Papers.arxiv_2110_10297.theorem_D`: Berman's theorem on prescribed radial zero and radial one
  Blaschke products for measure-zero $F_\sigma \cap G_\delta$ sets.
* `Papers.arxiv_2110_10297.theorem_E`: Nicolau's prescribed radial-limit Blaschke approximation
  theorem for $g \in H^\infty(\Delta)$ with $\|g\| \le 1$.
* `Papers.arxiv_2110_10297.remark_theorem_E_measure_zero`: proof under standard Lean axioms that
  the hypothesis of Theorem E forces `circleLebesgueMeasure E = 0` via F. Riesz's Theorem B.
* `Papers.arxiv_2110_10297.theorem_D_implies_hypotheses_of_theorem_E`: proof that Theorem D
  supplies the hypotheses of Theorem E for every measure-zero $F_\sigma \cap G_\delta$ set $E$
  (using `theorem_D`).
* `Papers.arxiv_2110_10297.fatou_remark_for_theorem_E`: proof under standard Lean axioms that
  Fatou's disc-algebra peak theorem supplies the $f_1$ hypothesis of Theorem E whenever $E$ is
  closed and of Lebesgue measure zero.

## Source correspondence

Corresponds to `main.tex`:
- Section 2, lines 158–164: `theorem_D`.
- Section 2, lines 173–180: `theorem_E`.
- Section 2, lines 184–186: `remark_theorem_E_measure_zero`.
- Section 2, lines 189–190: `theorem_D_implies_hypotheses_of_theorem_E`.
- Section 3, lines 237–239: `fatou_remark_for_theorem_E`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10297

open Complex Filter MeasureTheory Metric PaperLib Set Topology

/-- **Theorem D** (Berman; `arXiv:2110.10297`, Section 2): for every subset `E ⊆ T` of Lebesgue
measure zero that is both $F_\sigma$ and $G_\delta$, there exist Blaschke products `B₀` and `B₁`
such that `B₀` extends analytically to `T \ closure E` with radial limit `0` precisely on `E`, and
`B₁` has radial limit `1` precisely on `E`. -/
theorem theorem_D {E : Set Circle}
    (hE_null : circleLebesgueMeasure E = 0)
    (hE_fsigma : Descriptive.IsBoldfaceSigma0 2 E)
    (hE_gdelta : IsGδ E) :
    ∃ B₀ B₁ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      Complex.IsBlaschkeElement B₀ ∧
      Complex.IsBlaschkeElement B₁ ∧
      ExtendsAnalyticallyToCircleSet B₀ (closure E)ᶜ ∧
      (∀ ζ : Circle, HasCircleRadialLimitAt B₀ ζ 0 ↔ ζ ∈ E) ∧
      (∀ ζ : Circle, HasCircleRadialLimitAt B₁ ζ 1 ↔ ζ ∈ E) := by
  have hE_null' : Complex.unitCircleMeasure (((↑) : Circle → ℂ) '' E) = 0 := by
    rwa [unitCircleMeasure_image_coe]
  obtain ⟨B₀, B₁, hB₀, hB₁, hB₀_ext, hB₀_rad, hB₁_rad⟩ :=
    Complex.berman_exists_blaschke_radial_zero_and_one hE_null' hE_fsigma hE_gdelta
  exact ⟨B₀, B₁, hB₀, hB₁, extendsAnalyticallyToCircleSet_iff.mpr hB₀_ext,
    fun ζ ↦ hasCircleRadialLimitAt_iff.trans (hB₀_rad ζ),
    fun ζ ↦ hasCircleRadialLimitAt_iff.trans (hB₁_rad ζ)⟩

/-- **Theorem E** (Nicolau; `arXiv:2110.10297`, Section 2): given `E ⊆ T`, a Blaschke product `B₀`
extending analytically across `T \ closure E` with radial limit `0` on `E`, and `f₁ ∈ H^\infty`
with `‖f₁‖ ≤ 1`, `f₁ ≠ 1`, and radial limit `1` on `E`, every `g ∈ H^\infty` with `‖g‖ ≤ 1`
admits a Blaschke product `I` extending analytically across `T \ closure E` such that
`lim_{r → 1⁻} (I(r ζ) - g(r ζ)) = 0` for all `ζ ∈ E`. -/
theorem theorem_E {E : Set Circle}
    {B₀ f₁ g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hB₀ : Complex.IsBlaschkeElement B₀)
    (hB₀_ext : ExtendsAnalyticallyToCircleSet B₀ (closure E)ᶜ)
    (hB₀_rad : ∀ ζ ∈ E, HasCircleRadialLimitAt B₀ ζ 0)
    (hf₁_norm : ‖f₁‖ ≤ 1) (hf₁_ne : f₁ ≠ 1)
    (hf₁_rad : ∀ ζ ∈ E, HasCircleRadialLimitAt f₁ ζ 1)
    (hg_norm : ‖g‖ ≤ 1) :
    ∃ I : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      Complex.IsBlaschkeElement I ∧
      ExtendsAnalyticallyToCircleSet I (closure E)ᶜ ∧
      ∀ ζ ∈ E, HasCircleRadialLimitAt (I - g) ζ 0 := by
  obtain ⟨I, hI, hI_ext, hI_diff⟩ :=
    Complex.nicolau_exists_blaschke_prescribed_radial_diff hB₀
      (extendsAnalyticallyComplClosure_iff.mpr (extendsAnalyticallyToCircleSet_iff.mp hB₀_ext))
      (fun ζ hζ ↦ hasCircleRadialLimitAt_iff.mp (hB₀_rad ζ hζ))
      hf₁_norm hf₁_ne
      (fun ζ hζ ↦ hasCircleRadialLimitAt_iff.mp (hf₁_rad ζ hζ))
      hg_norm
  exact ⟨I, hI,
    extendsAnalyticallyToCircleSet_iff.mpr (extendsAnalyticallyComplClosure_iff.mp hI_ext),
    fun ζ hζ ↦ hasCircleRadialLimitAt_sub_iff_hasFiniteRadialLimitAt.mpr (hI_diff ζ hζ)⟩

/-- Remark following Theorem E (`arXiv:2110.10297`, Section 2, lines 184–186): if a Blaschke
product `B₀` has radial limit `0` at every point of `E ⊆ T`, then `circleLebesgueMeasure E = 0`
(because by Theorem B the radial limit of `B₀` has modulus `1` a.e. on `T`). -/
theorem remark_theorem_E_measure_zero {E : Set Circle}
    {B₀ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hB₀ : Complex.IsBlaschkeElement B₀)
    (hB₀_rad : ∀ ζ ∈ E, HasCircleRadialLimitAt B₀ ζ 0) :
    circleLebesgueMeasure E = 0 := by
  have hB := theorem_B hB₀
  rw [ae_iff] at hB
  refine measure_mono_null ?_ hB
  rintro ζ hζE ⟨L, hL, hnorm⟩
  have hL0 : L = 0 := hL.unique (hB₀_rad ζ hζE)
  rw [hL0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Remark following Theorem E (`arXiv:2110.10297`, Section 2, lines 189–190): when `E ⊆ T` is a
Lebesgue-null $F_\sigma \cap G_\delta$ set, Theorem D produces Blaschke products `B₀` and `B₁`
satisfying all hypotheses of Theorem E (`IsBlaschkeElement B₀`, analytic extension across
`T \ closure E`, radial limit `0` on `E`, `‖B₁‖ ≤ 1`, `B₁ ≠ 1`, and radial limit `1` on `E`). -/
theorem theorem_D_implies_hypotheses_of_theorem_E {E : Set Circle}
    (hE_null : circleLebesgueMeasure E = 0)
    (hE_fsigma : Descriptive.IsBoldfaceSigma0 2 E)
    (hE_gdelta : IsGδ E) :
    ∃ B₀ f₁ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      Complex.IsBlaschkeElement B₀ ∧
      ExtendsAnalyticallyToCircleSet B₀ (closure E)ᶜ ∧
      (∀ ζ ∈ E, HasCircleRadialLimitAt B₀ ζ 0) ∧
      ‖f₁‖ ≤ 1 ∧ f₁ ≠ 1 ∧ (∀ ζ ∈ E, HasCircleRadialLimitAt f₁ ζ 1) := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hB₀_ext, hB₀_rad, hB₁_rad⟩ :=
    theorem_D hE_null hE_fsigma hE_gdelta
  have hex : ∃ ζ₀ : Circle, ζ₀ ∉ E := by
    by_contra h
    push Not at h
    have hE_univ : E = Set.univ := Set.eq_univ_of_forall h
    rw [hE_univ, measure_univ] at hE_null
    exact one_ne_zero hE_null
  obtain ⟨ζ₀, hζ₀⟩ := hex
  have hB₁_ne : B₁ ≠ 1 := by
    intro hEq
    exact hζ₀ ((hB₁_rad ζ₀).mp (hEq ▸ HasCircleRadialLimitAt.const 1 ζ₀))
  exact ⟨B₀, B₁, hB₀, hB₀_ext, fun ζ hζ ↦ (hB₀_rad ζ).mpr hζ,
    hB₁.norm_le_one, hB₁_ne, fun ζ hζ ↦ (hB₁_rad ζ).mpr hζ⟩

/-- Remark in Section 3 (`arXiv:2110.10297`, lines 237–239): when `E ⊆ T` is closed and of
Lebesgue measure zero, Fatou's disc-algebra peak-set theorem independently supplies `f₁` in the unit
ball of `H^\infty` with `f₁ ≠ 1` and radial limit `1` on `E` (in fact, iff on `E`). -/
theorem fatou_remark_for_theorem_E {E : Set Circle}
    (hE_closed : IsClosed E) (hE_null : circleLebesgueMeasure E = 0) :
    ∃ f₁ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      ‖f₁‖ ≤ 1 ∧ f₁ ≠ 1 ∧ ∀ ζ ∈ E, HasCircleRadialLimitAt f₁ ζ 1 := by
  obtain ⟨f₁, hf₁_norm, hf₁_ne, hf₁_rad⟩ :=
    fatou_hInfty_peak_of_isClosed_null hE_closed hE_null
  exact ⟨f₁, hf₁_norm, hf₁_ne, fun ζ hζ ↦ (hf₁_rad ζ).mpr hζ⟩

end Papers.arxiv_2110_10297

end

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Matt Hohertz, "An extension of the Geometric Modulus Principle to holomorphic and harmonic
functions", arXiv:2102.07842 (GeoMod-2021Mar.tex), https://arxiv.org/abs/2102.07842.
Original paper copyright (c) 2021 Matt Hohertz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Ascent/Descent Cones, First Nonvanishing Derivative Order, and Alternating Sectors

Foundational definitions and structural APIs for Matt Hohertz's extension of Kalantari's Geometric
Modulus Principle to holomorphic and harmonic functions (`arXiv:2102.07842`).

Given a complex-valued function `p : ℂ → ℂ` (or real-valued function `u : ℂ → ℝ`) and a basepoint
`z₀ : ℂ`, an angle `θ : ℝ` is an argument of ascent (respectively, descent) at `z₀` if
`‖p (z₀ + t e^{i θ})‖ > ‖p z₀‖` (respectively, `<`, or the corresponding strict inequality for `u`)
for all sufficiently small `t > 0`. Intersecting with `[0, 2π)` yields the cones of ascent and
descent `C_a` and `C_d`. Near a non-stationary point where `k ≥ 1` is the least positive order of a
nonvanishing derivative at `z₀`, the unit circle decomposes into `2k` open sectors of angle `π / k`
separated by `2k` boundary rays where `cos(α + k θ) = 0`.

## Main declarations

- **Modulus ascent and descent arguments and cones**:
  - `Papers.arxiv_2102_07842.IsModulusAscentArg`,
    `Papers.arxiv_2102_07842.IsModulusDescentArg`,
    `Papers.arxiv_2102_07842.modulusAscentCone`,
    `Papers.arxiv_2102_07842.modulusDescentCone`.
  - Filter characterizations (`Papers.arxiv_2102_07842.isModulusAscentArg_iff_eventually`,
    `Papers.arxiv_2102_07842.isModulusDescentArg_iff_eventually`), disjointness
    (`Papers.arxiv_2102_07842.IsModulusAscentArg.not_isModulusDescentArg`,
    `Papers.arxiv_2102_07842.disjoint_modulusAscentCone_modulusDescentCone`), `2π`-periodicity
    (`Papers.arxiv_2102_07842.isModulusAscentArg_add_two_pi`,
    `Papers.arxiv_2102_07842.isModulusAscentArg_add_int_mul_two_pi`,
    `Papers.arxiv_2102_07842.nonempty_modulusAscentCone_iff`), and local germ congruence
    (`Papers.arxiv_2102_07842.isModulusAscentArg_congr`,
    `Papers.arxiv_2102_07842.modulusAscentCone_congr`).
- **Real-valued / harmonic ascent and descent arguments and cones**:
  - `Papers.arxiv_2102_07842.IsRealAscentArg`,
    `Papers.arxiv_2102_07842.IsRealDescentArg`,
    `Papers.arxiv_2102_07842.realAscentCone`,
    `Papers.arxiv_2102_07842.realDescentCone`.
  - Filter characterizations, disjointness, `2π`-periodicity, negation duality
    (`Papers.arxiv_2102_07842.isRealAscentArg_neg_iff`,
    `Papers.arxiv_2102_07842.isRealDescentArg_neg_iff`,
    `Papers.arxiv_2102_07842.realAscentCone_neg`,
    `Papers.arxiv_2102_07842.realDescentCone_neg`), and local germ congruence
    (`Papers.arxiv_2102_07842.isRealAscentArg_congr`,
    `Papers.arxiv_2102_07842.realAscentCone_congr`).
- **Order of first nonvanishing derivative and squared radial modulus**:
  - `Papers.arxiv_2102_07842.firstNonzeroDerivOrder`,
    `Papers.arxiv_2102_07842.one_le_firstNonzeroDerivOrder`,
    `Papers.arxiv_2102_07842.iteratedDeriv_firstNonzeroDerivOrder_ne_zero`,
    `Papers.arxiv_2102_07842.iteratedDeriv_eq_zero_of_lt_firstNonzeroDerivOrder`,
    `Papers.arxiv_2102_07842.firstNonzeroDerivOrder_eq_iff`,
    `Papers.arxiv_2102_07842.firstNonzeroDerivOrder_congr`.
  - `Papers.arxiv_2102_07842.radialModulusSq`,
    `Papers.arxiv_2102_07842.radialModulusSq_apply`,
    `Papers.arxiv_2102_07842.radialModulusSq_zero`,
    `Papers.arxiv_2102_07842.isModulusAscentArg_iff_radialModulusSq`,
    `Papers.arxiv_2102_07842.isModulusDescentArg_iff_radialModulusSq`.
- **Alternating open sector predicates and cosine geometry**:
  - `Papers.arxiv_2102_07842.InAscentSector`,
    `Papers.arxiv_2102_07842.InDescentSector`,
    `Papers.arxiv_2102_07842.IsSectorBoundary`.
  - Exact cosine characterizations (`Papers.arxiv_2102_07842.inAscentSector_iff_cos_pos`,
    `Papers.arxiv_2102_07842.inDescentSector_iff_cos_neg`,
    `Papers.arxiv_2102_07842.isSectorBoundary_iff_cos_eq_zero`), exhaustive
    trichotomy (`Papers.arxiv_2102_07842.inAscentSector_or_inDescentSector_or_isSectorBoundary`),
    existence in `[0, 2π)` (`Papers.arxiv_2102_07842.exists_mem_Ico_inAscentSector`,
    `Papers.arxiv_2102_07842.exists_mem_Ico_inDescentSector`), and exact boundary cardinality
    `2k` in `[0, 2π)` (`Papers.arxiv_2102_07842.ncard_isSectorBoundary_inter_Ico`).
- **Canonical sanity checks**:
  - `Papers.arxiv_2102_07842.modulusAscentCone_const`,
    `Papers.arxiv_2102_07842.modulusDescentCone_const`,
    `Papers.arxiv_2102_07842.realAscentCone_const`,
    `Papers.arxiv_2102_07842.realDescentCone_const`,
    `Papers.arxiv_2102_07842.isModulusAscentArg_id_zero`,
    `Papers.arxiv_2102_07842.modulusAscentCone_id_zero`,
    `Papers.arxiv_2102_07842.modulusDescentCone_id_zero`,
    `Papers.arxiv_2102_07842.firstNonzeroDerivOrder_id`,
    `Papers.arxiv_2102_07842.isRealAscentArg_re_iff`,
    `Papers.arxiv_2102_07842.isRealDescentArg_re_iff`.

## Source correspondence

- `GeoMod-2021Mar.tex` (`arXiv:2102.07842`):
  - Introduction (lines 41–51): `Papers.arxiv_2102_07842.IsModulusAscentArg`,
    `Papers.arxiv_2102_07842.IsModulusDescentArg`,
    `Papers.arxiv_2102_07842.modulusAscentCone`,
    `Papers.arxiv_2102_07842.modulusDescentCone`.
  - Introduction (``, ``, ``, lines 54–68):
    `Papers.arxiv_2102_07842.firstNonzeroDerivOrder`,
    `Papers.arxiv_2102_07842.radialModulusSq`,
    `Papers.arxiv_2102_07842.InAscentSector`,
    `Papers.arxiv_2102_07842.InDescentSector`,
    `Papers.arxiv_2102_07842.IsSectorBoundary`.
  - Section 2 (``, lines 127, 175–179):
    `Papers.arxiv_2102_07842.IsRealAscentArg`,
    `Papers.arxiv_2102_07842.IsRealDescentArg`,
    `Papers.arxiv_2102_07842.realAscentCone`,
    `Papers.arxiv_2102_07842.realDescentCone`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_07842

open Complex

/-! ### Private analytic and arithmetic helpers -/

private lemma exists_Ioo_iff_eventually_nhdsWithin_Ioi {P : ℝ → Prop} :
    (∃ tStar > 0, ∀ t ∈ Set.Ioo 0 tStar, P t) ↔ ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), P t := by
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
  rfl

private lemma exp_add_int_mul_two_pi_I (θ : ℝ) (m : ℤ) :
    Complex.exp (↑(θ + (m : ℝ) * (2 * Real.pi)) * Complex.I) =
      Complex.exp (↑θ * Complex.I) := by
  push_cast
  rw [add_mul, mul_assoc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_add_two_pi_I (θ : ℝ) :
    Complex.exp (↑(θ + 2 * Real.pi) * Complex.I) = Complex.exp (↑θ * Complex.I) := by
  simpa using exp_add_int_mul_two_pi_I θ 1

private lemma eventually_ray_eq_of_eventuallyEq_nhds {α : Type*} {f g : ℂ → α} {z₀ : ℂ} {θ : ℝ}
    (h : f =ᶠ[nhds z₀] g) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      f (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) =
        g (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) := by
  have hcont : Continuous (fun t : ℝ ↦ z₀ + ↑t * Complex.exp (↑θ * Complex.I)) := by fun_prop
  have htend : Filter.Tendsto (fun t : ℝ ↦ z₀ + ↑t * Complex.exp (↑θ * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds z₀) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact htend.eventually h

private lemma exists_mem_Ico_two_pi_add_int_mul (θ : ℝ) :
    ∃ θ' ∈ Set.Ico 0 (2 * Real.pi), ∃ m : ℤ, θ' = θ + (m : ℝ) * (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  let m : ℤ := -⌊θ / (2 * Real.pi)⌋
  refine ⟨θ + (m : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, m, rfl⟩
  · have hle : (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ θ :=
      (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
    simp only [m, Int.cast_neg, neg_mul]
    linarith
  · have hlt : θ < ((⌊θ / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
    simp only [m, Int.cast_neg, neg_mul]
    linarith

/-! ### 1. Modulus ascent and descent arguments and cones -/

/-- An angle `θ : ℝ` is an argument of modulus ascent of `p : ℂ → ℂ` at `z₀ : ℂ` if there exists
`tStar > 0` such that `‖p z₀‖ < ‖p (z₀ + t e^{i θ})‖` for all `t ∈ (0, tStar)`. -/
def IsModulusAscentArg (p : ℂ → ℂ) (z₀ : ℂ) (θ : ℝ) : Prop :=
  ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
    ‖p z₀‖ < ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖

/-- An angle `θ : ℝ` is an argument of modulus descent of `p : ℂ → ℂ` at `z₀ : ℂ` if there exists
`tStar > 0` such that `‖p (z₀ + t e^{i θ})‖ < ‖p z₀‖` for all `t ∈ (0, tStar)`. -/
def IsModulusDescentArg (p : ℂ → ℂ) (z₀ : ℂ) (θ : ℝ) : Prop :=
  ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
    ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ < ‖p z₀‖

/-- The cone of modulus ascent `C_a(p, z₀)` of `p : ℂ → ℂ` at `z₀ : ℂ`, defined as the set of
arguments of modulus ascent lying in `[0, 2π)`. -/
noncomputable def modulusAscentCone (p : ℂ → ℂ) (z₀ : ℂ) : Set ℝ :=
  {θ : ℝ | IsModulusAscentArg p z₀ θ} ∩ Set.Ico 0 (2 * Real.pi)

/-- The cone of modulus descent `C_d(p, z₀)` of `p : ℂ → ℂ` at `z₀ : ℂ`, defined as the set of
arguments of modulus descent lying in `[0, 2π)`. -/
noncomputable def modulusDescentCone (p : ℂ → ℂ) (z₀ : ℂ) : Set ℝ :=
  {θ : ℝ | IsModulusDescentArg p z₀ θ} ∩ Set.Ico 0 (2 * Real.pi)

/-- Definitional unfolding of `Papers.arxiv_2102_07842.IsModulusAscentArg`. -/
theorem isModulusAscentArg_def (p : ℂ → ℂ) (z₀ : ℂ) (θ : ℝ) :
    IsModulusAscentArg p z₀ θ =
      (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        ‖p z₀‖ < ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖) :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2102_07842.IsModulusDescentArg`. -/
theorem isModulusDescentArg_def (p : ℂ → ℂ) (z₀ : ℂ) (θ : ℝ) :
    IsModulusDescentArg p z₀ θ =
      (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ < ‖p z₀‖) :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2102_07842.modulusAscentCone`. -/
theorem modulusAscentCone_def (p : ℂ → ℂ) (z₀ : ℂ) :
    modulusAscentCone p z₀ = {θ : ℝ | IsModulusAscentArg p z₀ θ} ∩ Set.Ico 0 (2 * Real.pi) := rfl

/-- Definitional unfolding of `Papers.arxiv_2102_07842.modulusDescentCone`. -/
theorem modulusDescentCone_def (p : ℂ → ℂ) (z₀ : ℂ) :
    modulusDescentCone p z₀ = {θ : ℝ | IsModulusDescentArg p z₀ θ} ∩ Set.Ico 0 (2 * Real.pi) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2102_07842.IsModulusAscentArg`. -/
@[grind =]
theorem isModulusAscentArg_iff {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsModulusAscentArg p z₀ θ ↔
      ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        ‖p z₀‖ < ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ := Iff.rfl

/-- Unfolding equivalence for `Papers.arxiv_2102_07842.IsModulusDescentArg`. -/
@[grind =]
theorem isModulusDescentArg_iff {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsModulusDescentArg p z₀ θ ↔
      ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ < ‖p z₀‖ := Iff.rfl

/-- Membership in `Papers.arxiv_2102_07842.modulusAscentCone p z₀` holds iff `θ` is an argument of
modulus ascent
in `[0, 2π)`. -/
@[simp, grind =]
theorem mem_modulusAscentCone_iff {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    θ ∈ modulusAscentCone p z₀ ↔ IsModulusAscentArg p z₀ θ ∧ θ ∈ Set.Ico 0 (2 * Real.pi) :=
  Iff.rfl

/-- Membership in `Papers.arxiv_2102_07842.modulusDescentCone p z₀` holds iff `θ` is an argument
of modulus descent
in `[0, 2π)`. -/
@[simp, grind =]
theorem mem_modulusDescentCone_iff {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    θ ∈ modulusDescentCone p z₀ ↔ IsModulusDescentArg p z₀ θ ∧ θ ∈ Set.Ico 0 (2 * Real.pi) :=
  Iff.rfl

/-- Filter characterization of `Papers.arxiv_2102_07842.IsModulusAscentArg` along `nhdsWithin 0
(Set.Ioi 0)`. -/
theorem isModulusAscentArg_iff_eventually {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsModulusAscentArg p z₀ θ ↔
      ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖p z₀‖ < ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ :=
  exists_Ioo_iff_eventually_nhdsWithin_Ioi

/-- Filter characterization of `Papers.arxiv_2102_07842.IsModulusDescentArg` along `nhdsWithin 0
(Set.Ioi 0)`. -/
theorem isModulusDescentArg_iff_eventually {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsModulusDescentArg p z₀ θ ↔
      ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ < ‖p z₀‖ :=
  exists_Ioo_iff_eventually_nhdsWithin_Ioi

/-- No angle can be simultaneously an argument of modulus ascent and an argument of modulus descent
at the same point. -/
theorem IsModulusAscentArg.not_isModulusDescentArg {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (h : IsModulusAscentArg p z₀ θ) : ¬ IsModulusDescentArg p z₀ θ := by
  rintro ⟨t₂, ht₂, h₂⟩; obtain ⟨t₁, ht₁, h₁⟩ := h
  exact lt_asymm (h₁ (min t₁ t₂ / 2) ⟨by positivity, by linarith [min_le_left t₁ t₂]⟩)
    (h₂ (min t₁ t₂ / 2) ⟨by positivity, by linarith [min_le_right t₁ t₂]⟩)

/-- No angle can be simultaneously an argument of modulus descent and an argument of modulus ascent
at the same point. -/
theorem IsModulusDescentArg.not_isModulusAscentArg {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (h : IsModulusDescentArg p z₀ θ) : ¬ IsModulusAscentArg p z₀ θ :=
  fun ha ↦ ha.not_isModulusDescentArg h

/-- The cones of modulus ascent and modulus descent at `z₀` are disjoint. -/
theorem disjoint_modulusAscentCone_modulusDescentCone (p : ℂ → ℂ) (z₀ : ℂ) :
    Disjoint (modulusAscentCone p z₀) (modulusDescentCone p z₀) :=
  Set.disjoint_left.mpr fun _ ha hd ↦ ha.1.not_isModulusDescentArg hd.1

/-- The cone of modulus ascent is contained in `[0, 2π)`. -/
theorem modulusAscentCone_subset_Ico (p : ℂ → ℂ) (z₀ : ℂ) :
    modulusAscentCone p z₀ ⊆ Set.Ico 0 (2 * Real.pi) := Set.inter_subset_right

/-- The cone of modulus descent is contained in `[0, 2π)`. -/
theorem modulusDescentCone_subset_Ico (p : ℂ → ℂ) (z₀ : ℂ) :
    modulusDescentCone p z₀ ⊆ Set.Ico 0 (2 * Real.pi) := Set.inter_subset_right

/-- `Papers.arxiv_2102_07842.IsModulusAscentArg` is invariant under shifting the angle by an
integer multiple of
`2π`. -/
@[simp]
theorem isModulusAscentArg_add_int_mul_two_pi {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} (m : ℤ) :
    IsModulusAscentArg p z₀ (θ + (m : ℝ) * (2 * Real.pi)) ↔ IsModulusAscentArg p z₀ θ := by
  simp only [isModulusAscentArg_iff, exp_add_int_mul_two_pi_I]

/-- `Papers.arxiv_2102_07842.IsModulusDescentArg` is invariant under shifting the angle by an
integer multiple of
`2π`. -/
@[simp]
theorem isModulusDescentArg_add_int_mul_two_pi {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} (m : ℤ) :
    IsModulusDescentArg p z₀ (θ + (m : ℝ) * (2 * Real.pi)) ↔ IsModulusDescentArg p z₀ θ := by
  simp only [isModulusDescentArg_iff, exp_add_int_mul_two_pi_I]

/-- `Papers.arxiv_2102_07842.IsModulusAscentArg` is `2π`-periodic in the angle `θ`. -/
@[simp]
theorem isModulusAscentArg_add_two_pi {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsModulusAscentArg p z₀ (θ + 2 * Real.pi) ↔ IsModulusAscentArg p z₀ θ := by
  simp only [isModulusAscentArg_iff, exp_add_two_pi_I]

/-- `Papers.arxiv_2102_07842.IsModulusDescentArg` is `2π`-periodic in the angle `θ`. -/
@[simp]
theorem isModulusDescentArg_add_two_pi {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsModulusDescentArg p z₀ (θ + 2 * Real.pi) ↔ IsModulusDescentArg p z₀ θ := by
  simp only [isModulusDescentArg_iff, exp_add_two_pi_I]

/-- The cone of modulus ascent at `z₀` is nonempty if and only if some real angle is an argument of
modulus ascent at `z₀`. -/
theorem nonempty_modulusAscentCone_iff {p : ℂ → ℂ} {z₀ : ℂ} :
    (modulusAscentCone p z₀).Nonempty ↔ ∃ θ : ℝ, IsModulusAscentArg p z₀ θ := by
  refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.1⟩, fun ⟨θ, hθ⟩ ↦ ?_⟩
  obtain ⟨θ', hθ'Ico, m, rfl⟩ := exists_mem_Ico_two_pi_add_int_mul θ
  exact ⟨_, ⟨(isModulusAscentArg_add_int_mul_two_pi m).mpr hθ, hθ'Ico⟩⟩

/-- The cone of modulus descent at `z₀` is nonempty if and only if some real angle is an argument
of modulus descent at `z₀`. -/
theorem nonempty_modulusDescentCone_iff {p : ℂ → ℂ} {z₀ : ℂ} :
    (modulusDescentCone p z₀).Nonempty ↔ ∃ θ : ℝ, IsModulusDescentArg p z₀ θ := by
  refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.1⟩, fun ⟨θ, hθ⟩ ↦ ?_⟩
  obtain ⟨θ', hθ'Ico, m, rfl⟩ := exists_mem_Ico_two_pi_add_int_mul θ
  exact ⟨_, ⟨(isModulusDescentArg_add_int_mul_two_pi m).mpr hθ, hθ'Ico⟩⟩

/-- `Papers.arxiv_2102_07842.IsModulusAscentArg` depends only on the germ of `p` at `z₀`. -/
theorem isModulusAscentArg_congr {p q : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} (h : p =ᶠ[nhds z₀] q) :
    IsModulusAscentArg p z₀ θ ↔ IsModulusAscentArg q z₀ θ := by
  rw [isModulusAscentArg_iff_eventually, isModulusAscentArg_iff_eventually, h.eq_of_nhds]
  exact Filter.eventually_congr
    ((eventually_ray_eq_of_eventuallyEq_nhds h).mono fun _ ht ↦ by rw [ht])

/-- `Papers.arxiv_2102_07842.IsModulusDescentArg` depends only on the germ of `p` at `z₀`. -/
theorem isModulusDescentArg_congr {p q : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} (h : p =ᶠ[nhds z₀] q) :
    IsModulusDescentArg p z₀ θ ↔ IsModulusDescentArg q z₀ θ := by
  rw [isModulusDescentArg_iff_eventually, isModulusDescentArg_iff_eventually, h.eq_of_nhds]
  exact Filter.eventually_congr
    ((eventually_ray_eq_of_eventuallyEq_nhds h).mono fun _ ht ↦ by rw [ht])

/-- `Papers.arxiv_2102_07842.modulusAscentCone` depends only on the germ of `p` at `z₀`. -/
theorem modulusAscentCone_congr {p q : ℂ → ℂ} {z₀ : ℂ} (h : p =ᶠ[nhds z₀] q) :
    modulusAscentCone p z₀ = modulusAscentCone q z₀ := by
  ext θ; simp only [mem_modulusAscentCone_iff, isModulusAscentArg_congr h]

/-- `Papers.arxiv_2102_07842.modulusDescentCone` depends only on the germ of `p` at `z₀`. -/
theorem modulusDescentCone_congr {p q : ℂ → ℂ} {z₀ : ℂ} (h : p =ᶠ[nhds z₀] q) :
    modulusDescentCone p z₀ = modulusDescentCone q z₀ := by
  ext θ; simp only [mem_modulusDescentCone_iff, isModulusDescentArg_congr h]

/-! ### 2. Real-valued / harmonic ascent and descent arguments and cones -/

/-- An angle `θ : ℝ` is an argument of ascent of a real-valued function `u : ℂ → ℝ` at `z₀ : ℂ`
if there exists `tStar > 0` such that `u z₀ < u (z₀ + t e^{i θ})` for all `t ∈ (0, tStar)`. -/
def IsRealAscentArg (u : ℂ → ℝ) (z₀ : ℂ) (θ : ℝ) : Prop :=
  ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar, u z₀ < u (z₀ + ↑t * Complex.exp (↑θ * Complex.I))

/-- An angle `θ : ℝ` is an argument of descent of a real-valued function `u : ℂ → ℝ` at `z₀ : ℂ`
if there exists `tStar > 0` such that `u (z₀ + t e^{i θ}) < u z₀` for all `t ∈ (0, tStar)`. -/
def IsRealDescentArg (u : ℂ → ℝ) (z₀ : ℂ) (θ : ℝ) : Prop :=
  ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar, u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) < u z₀

/-- The cone of ascent `C_a(u, z₀)` of a real-valued function `u : ℂ → ℝ` at `z₀ : ℂ`, defined as
the set of arguments of ascent lying in `[0, 2π)`. -/
noncomputable def realAscentCone (u : ℂ → ℝ) (z₀ : ℂ) : Set ℝ :=
  {θ : ℝ | IsRealAscentArg u z₀ θ} ∩ Set.Ico 0 (2 * Real.pi)

/-- The cone of descent `C_d(u, z₀)` of a real-valued function `u : ℂ → ℝ` at `z₀ : ℂ`, defined as
the set of arguments of descent lying in `[0, 2π)`. -/
noncomputable def realDescentCone (u : ℂ → ℝ) (z₀ : ℂ) : Set ℝ :=
  {θ : ℝ | IsRealDescentArg u z₀ θ} ∩ Set.Ico 0 (2 * Real.pi)

/-- Definitional unfolding of `Papers.arxiv_2102_07842.IsRealAscentArg`. -/
theorem isRealAscentArg_def (u : ℂ → ℝ) (z₀ : ℂ) (θ : ℝ) :
    IsRealAscentArg u z₀ θ =
      (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        u z₀ < u (z₀ + ↑t * Complex.exp (↑θ * Complex.I))) :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2102_07842.IsRealDescentArg`. -/
theorem isRealDescentArg_def (u : ℂ → ℝ) (z₀ : ℂ) (θ : ℝ) :
    IsRealDescentArg u z₀ θ =
      (∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) < u z₀) :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2102_07842.realAscentCone`. -/
theorem realAscentCone_def (u : ℂ → ℝ) (z₀ : ℂ) :
    realAscentCone u z₀ = {θ : ℝ | IsRealAscentArg u z₀ θ} ∩ Set.Ico 0 (2 * Real.pi) := rfl

/-- Definitional unfolding of `Papers.arxiv_2102_07842.realDescentCone`. -/
theorem realDescentCone_def (u : ℂ → ℝ) (z₀ : ℂ) :
    realDescentCone u z₀ = {θ : ℝ | IsRealDescentArg u z₀ θ} ∩ Set.Ico 0 (2 * Real.pi) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2102_07842.IsRealAscentArg`. -/
@[grind =]
theorem isRealAscentArg_iff {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} :
    IsRealAscentArg u z₀ θ ↔
      ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        u z₀ < u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) := Iff.rfl

/-- Unfolding equivalence for `Papers.arxiv_2102_07842.IsRealDescentArg`. -/
@[grind =]
theorem isRealDescentArg_iff {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} :
    IsRealDescentArg u z₀ θ ↔
      ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) < u z₀ := Iff.rfl

/-- Membership in `Papers.arxiv_2102_07842.realAscentCone u z₀` holds iff `θ` is an argument of
ascent of `u` in
`[0, 2π)`. -/
@[simp, grind =]
theorem mem_realAscentCone_iff {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} :
    θ ∈ realAscentCone u z₀ ↔ IsRealAscentArg u z₀ θ ∧ θ ∈ Set.Ico 0 (2 * Real.pi) := Iff.rfl

/-- Membership in `Papers.arxiv_2102_07842.realDescentCone u z₀` holds iff `θ` is an argument of
descent of `u` in
`[0, 2π)`. -/
@[simp, grind =]
theorem mem_realDescentCone_iff {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} :
    θ ∈ realDescentCone u z₀ ↔ IsRealDescentArg u z₀ θ ∧ θ ∈ Set.Ico 0 (2 * Real.pi) := Iff.rfl

/-- Modulus ascent of `p` coincides with real ascent of `z ↦ ‖p z‖`. -/
theorem isModulusAscentArg_iff_isRealAscentArg_norm {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsModulusAscentArg p z₀ θ ↔ IsRealAscentArg (fun z ↦ ‖p z‖) z₀ θ := Iff.rfl

/-- Modulus descent of `p` coincides with real descent of `z ↦ ‖p z‖`. -/
theorem isModulusDescentArg_iff_isRealDescentArg_norm {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsModulusDescentArg p z₀ θ ↔ IsRealDescentArg (fun z ↦ ‖p z‖) z₀ θ := Iff.rfl

/-- The modulus ascent cone of `p` coincides with the real ascent cone of `z ↦ ‖p z‖`. -/
theorem modulusAscentCone_eq_realAscentCone_norm (p : ℂ → ℂ) (z₀ : ℂ) :
    modulusAscentCone p z₀ = realAscentCone (fun z ↦ ‖p z‖) z₀ := rfl

/-- The modulus descent cone of `p` coincides with the real descent cone of `z ↦ ‖p z‖`. -/
theorem modulusDescentCone_eq_realDescentCone_norm (p : ℂ → ℂ) (z₀ : ℂ) :
    modulusDescentCone p z₀ = realDescentCone (fun z ↦ ‖p z‖) z₀ := rfl

/-- Filter characterization of `Papers.arxiv_2102_07842.IsRealAscentArg` along `nhdsWithin 0
(Set.Ioi 0)`. -/
theorem isRealAscentArg_iff_eventually {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} :
    IsRealAscentArg u z₀ θ ↔
      ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        u z₀ < u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) :=
  exists_Ioo_iff_eventually_nhdsWithin_Ioi

/-- Filter characterization of `Papers.arxiv_2102_07842.IsRealDescentArg` along `nhdsWithin 0
(Set.Ioi 0)`. -/
theorem isRealDescentArg_iff_eventually {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} :
    IsRealDescentArg u z₀ θ ↔
      ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        u (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) < u z₀ :=
  exists_Ioo_iff_eventually_nhdsWithin_Ioi

/-- Negation swaps real ascent and real descent arguments. -/
@[simp]
theorem isRealAscentArg_neg_iff {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} :
    IsRealAscentArg (-u) z₀ θ ↔ IsRealDescentArg u z₀ θ := by
  simp only [isRealAscentArg_iff, isRealDescentArg_iff, Pi.neg_apply, neg_lt_neg_iff]

/-- Negation swaps real descent and real ascent arguments. -/
@[simp]
theorem isRealDescentArg_neg_iff {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} :
    IsRealDescentArg (-u) z₀ θ ↔ IsRealAscentArg u z₀ θ := by
  simp only [isRealDescentArg_iff, isRealAscentArg_iff, Pi.neg_apply, neg_lt_neg_iff]

/-- The real ascent cone of `-u` equals the real descent cone of `u`. -/
@[simp]
theorem realAscentCone_neg (u : ℂ → ℝ) (z₀ : ℂ) :
    realAscentCone (-u) z₀ = realDescentCone u z₀ := by ext θ; simp

/-- The real descent cone of `-u` equals the real ascent cone of `u`. -/
@[simp]
theorem realDescentCone_neg (u : ℂ → ℝ) (z₀ : ℂ) :
    realDescentCone (-u) z₀ = realAscentCone u z₀ := by ext θ; simp

/-- No angle can be simultaneously an argument of ascent and an argument of descent of `u` at `z₀`.
-/
theorem IsRealAscentArg.not_isRealDescentArg {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ}
    (h : IsRealAscentArg u z₀ θ) : ¬ IsRealDescentArg u z₀ θ := by
  rintro ⟨t₂, ht₂, h₂⟩; obtain ⟨t₁, ht₁, h₁⟩ := h
  exact lt_asymm (h₁ (min t₁ t₂ / 2) ⟨by positivity, by linarith [min_le_left t₁ t₂]⟩)
    (h₂ (min t₁ t₂ / 2) ⟨by positivity, by linarith [min_le_right t₁ t₂]⟩)

/-- No angle can be simultaneously an argument of descent and an argument of ascent of `u` at `z₀`.
-/
theorem IsRealDescentArg.not_isRealAscentArg {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ}
    (h : IsRealDescentArg u z₀ θ) : ¬ IsRealAscentArg u z₀ θ :=
  fun ha ↦ ha.not_isRealDescentArg h

/-- The cones of ascent and descent of `u` at `z₀` are disjoint. -/
theorem disjoint_realAscentCone_realDescentCone (u : ℂ → ℝ) (z₀ : ℂ) :
    Disjoint (realAscentCone u z₀) (realDescentCone u z₀) :=
  Set.disjoint_left.mpr fun _ ha hd ↦ ha.1.not_isRealDescentArg hd.1

/-- The real ascent cone is contained in `[0, 2π)`. -/
theorem realAscentCone_subset_Ico (u : ℂ → ℝ) (z₀ : ℂ) :
    realAscentCone u z₀ ⊆ Set.Ico 0 (2 * Real.pi) := Set.inter_subset_right

/-- The real descent cone is contained in `[0, 2π)`. -/
theorem realDescentCone_subset_Ico (u : ℂ → ℝ) (z₀ : ℂ) :
    realDescentCone u z₀ ⊆ Set.Ico 0 (2 * Real.pi) := Set.inter_subset_right

/-- `Papers.arxiv_2102_07842.IsRealAscentArg` is invariant under shifting the angle by an integer
multiple of
`2π`. -/
@[simp]
theorem isRealAscentArg_add_int_mul_two_pi {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} (m : ℤ) :
    IsRealAscentArg u z₀ (θ + (m : ℝ) * (2 * Real.pi)) ↔ IsRealAscentArg u z₀ θ := by
  simp only [isRealAscentArg_iff, exp_add_int_mul_two_pi_I]

/-- `Papers.arxiv_2102_07842.IsRealDescentArg` is invariant under shifting the angle by an integer
multiple of
`2π`. -/
@[simp]
theorem isRealDescentArg_add_int_mul_two_pi {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} (m : ℤ) :
    IsRealDescentArg u z₀ (θ + (m : ℝ) * (2 * Real.pi)) ↔ IsRealDescentArg u z₀ θ := by
  simp only [isRealDescentArg_iff, exp_add_int_mul_two_pi_I]

/-- `Papers.arxiv_2102_07842.IsRealAscentArg` is `2π`-periodic in the angle `θ`. -/
@[simp]
theorem isRealAscentArg_add_two_pi {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} :
    IsRealAscentArg u z₀ (θ + 2 * Real.pi) ↔ IsRealAscentArg u z₀ θ := by
  simp only [isRealAscentArg_iff, exp_add_two_pi_I]

/-- `Papers.arxiv_2102_07842.IsRealDescentArg` is `2π`-periodic in the angle `θ`. -/
@[simp]
theorem isRealDescentArg_add_two_pi {u : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} :
    IsRealDescentArg u z₀ (θ + 2 * Real.pi) ↔ IsRealDescentArg u z₀ θ := by
  simp only [isRealDescentArg_iff, exp_add_two_pi_I]

/-- The real ascent cone at `z₀` is nonempty if and only if some real angle is an argument of
ascent of `u` at `z₀`. -/
theorem nonempty_realAscentCone_iff {u : ℂ → ℝ} {z₀ : ℂ} :
    (realAscentCone u z₀).Nonempty ↔ ∃ θ : ℝ, IsRealAscentArg u z₀ θ := by
  refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ.1⟩, fun ⟨θ, hθ⟩ ↦ ?_⟩
  obtain ⟨θ', hθ'Ico, m, rfl⟩ := exists_mem_Ico_two_pi_add_int_mul θ
  exact ⟨_, ⟨(isRealAscentArg_add_int_mul_two_pi m).mpr hθ, hθ'Ico⟩⟩

/-- The real descent cone at `z₀` is nonempty if and only if some real angle is an argument of
descent of `u` at `z₀`. -/
theorem nonempty_realDescentCone_iff {u : ℂ → ℝ} {z₀ : ℂ} :
    (realDescentCone u z₀).Nonempty ↔ ∃ θ : ℝ, IsRealDescentArg u z₀ θ := by
  rw [← realAscentCone_neg, nonempty_realAscentCone_iff]; simp only [isRealAscentArg_neg_iff]

/-- `Papers.arxiv_2102_07842.IsRealAscentArg` depends only on the germ of `u` at `z₀`. -/
theorem isRealAscentArg_congr {u v : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} (h : u =ᶠ[nhds z₀] v) :
    IsRealAscentArg u z₀ θ ↔ IsRealAscentArg v z₀ θ := by
  rw [isRealAscentArg_iff_eventually, isRealAscentArg_iff_eventually, h.eq_of_nhds]
  exact Filter.eventually_congr
    ((eventually_ray_eq_of_eventuallyEq_nhds h).mono fun _ ht ↦ by rw [ht])

/-- `Papers.arxiv_2102_07842.IsRealDescentArg` depends only on the germ of `u` at `z₀`. -/
theorem isRealDescentArg_congr {u v : ℂ → ℝ} {z₀ : ℂ} {θ : ℝ} (h : u =ᶠ[nhds z₀] v) :
    IsRealDescentArg u z₀ θ ↔ IsRealDescentArg v z₀ θ := by
  rw [← isRealAscentArg_neg_iff, ← isRealAscentArg_neg_iff]; exact isRealAscentArg_congr h.neg

/-- `Papers.arxiv_2102_07842.realAscentCone` depends only on the germ of `u` at `z₀`. -/
theorem realAscentCone_congr {u v : ℂ → ℝ} {z₀ : ℂ} (h : u =ᶠ[nhds z₀] v) :
    realAscentCone u z₀ = realAscentCone v z₀ := by
  ext θ; simp only [mem_realAscentCone_iff, isRealAscentArg_congr h]

/-- `Papers.arxiv_2102_07842.realDescentCone` depends only on the germ of `u` at `z₀`. -/
theorem realDescentCone_congr {u v : ℂ → ℝ} {z₀ : ℂ} (h : u =ᶠ[nhds z₀] v) :
    realDescentCone u z₀ = realDescentCone v z₀ := by
  ext θ; simp only [mem_realDescentCone_iff, isRealDescentArg_congr h]

/-! ### 3. Order of first nonvanishing derivative and squared radial modulus -/

/-- The order `k = min {ℓ ≥ 1 | p^{(ℓ)}(z₀) ≠ 0}` of the first nonvanishing positive-order
iterated derivative of `p : ℂ → ℂ` at `z₀ : ℂ`. -/
noncomputable def firstNonzeroDerivOrder (p : ℂ → ℂ) (z₀ : ℂ) : ℕ :=
  sInf {ℓ : ℕ | 1 ≤ ℓ ∧ iteratedDeriv ℓ p z₀ ≠ 0}

/-- Definitional unfolding of `Papers.arxiv_2102_07842.firstNonzeroDerivOrder`. -/
theorem firstNonzeroDerivOrder_def (p : ℂ → ℂ) (z₀ : ℂ) :
    firstNonzeroDerivOrder p z₀ = sInf {ℓ : ℕ | 1 ≤ ℓ ∧ iteratedDeriv ℓ p z₀ ≠ 0} := rfl

/-- If `p` has at least one nonvanishing derivative of order `≥ 1` at `z₀`, then
`1 ≤ firstNonzeroDerivOrder p z₀`. -/
theorem one_le_firstNonzeroDerivOrder {p : ℂ → ℂ} {z₀ : ℂ}
    (h : ∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0) : 1 ≤ firstNonzeroDerivOrder p z₀ :=
  let ⟨ℓ, h1, h2⟩ := h; (Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ iteratedDeriv m p z₀ ≠ 0})
    ⟨ℓ, h1, h2⟩).1

/-- If `p` has at least one nonvanishing derivative of order `≥ 1` at `z₀`, then the iterated
derivative of order `firstNonzeroDerivOrder p z₀` at `z₀` is nonzero. -/
theorem iteratedDeriv_firstNonzeroDerivOrder_ne_zero {p : ℂ → ℂ} {z₀ : ℂ}
    (h : ∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0) :
    iteratedDeriv (firstNonzeroDerivOrder p z₀) p z₀ ≠ 0 :=
  let ⟨ℓ, h1, h2⟩ := h; (Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ iteratedDeriv m p z₀ ≠ 0})
    ⟨ℓ, h1, h2⟩).2

/-- Every positive-order derivative of `p` at `z₀` of order strictly below
`firstNonzeroDerivOrder p z₀` vanishes. -/
theorem iteratedDeriv_eq_zero_of_lt_firstNonzeroDerivOrder {p : ℂ → ℂ} {z₀ : ℂ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hlt : ℓ < firstNonzeroDerivOrder p z₀) : iteratedDeriv ℓ p z₀ = 0 := by
  by_contra hne
  exact Nat.notMem_of_lt_sInf hlt ⟨hℓ, hne⟩

/-- Characterization of `firstNonzeroDerivOrder p z₀ = k` for `1 ≤ k`: the `k`-th derivative at
`z₀` is nonzero and all derivatives of orders `1 ≤ ℓ < k` at `z₀` vanish. -/
theorem firstNonzeroDerivOrder_eq_iff {p : ℂ → ℂ} {z₀ : ℂ} {k : ℕ} (hk : 1 ≤ k) :
    firstNonzeroDerivOrder p z₀ = k ↔
      iteratedDeriv k p z₀ ≠ 0 ∧ ∀ ℓ, 1 ≤ ℓ → ℓ < k → iteratedDeriv ℓ p z₀ = 0 := by
  constructor
  · intro heq
    have hne_set : ({ℓ : ℕ | 1 ≤ ℓ ∧ iteratedDeriv ℓ p z₀ ≠ 0}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [firstNonzeroDerivOrder_def, hempty, Nat.sInf_empty] at heq; omega
    obtain ⟨ℓ₀, hℓ₀1, hℓ₀ne⟩ := hne_set
    have hex : ∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0 := ⟨ℓ₀, hℓ₀1, hℓ₀ne⟩
    exact ⟨heq ▸ iteratedDeriv_firstNonzeroDerivOrder_ne_zero hex,
      fun ℓ hℓ hlt ↦ iteratedDeriv_eq_zero_of_lt_firstNonzeroDerivOrder hℓ (heq ▸ hlt)⟩
  · rintro ⟨hkne, hlow⟩
    have hle : firstNonzeroDerivOrder p z₀ ≤ k := Nat.sInf_le ⟨hk, hkne⟩
    have hex : ∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0 := ⟨k, hk, hkne⟩
    by_contra hne
    exact iteratedDeriv_firstNonzeroDerivOrder_ne_zero hex
      (hlow _ (one_le_firstNonzeroDerivOrder hex) (lt_of_le_of_ne hle hne))

/-- `Papers.arxiv_2102_07842.firstNonzeroDerivOrder` depends only on the germ of `p` at `z₀`. -/
theorem firstNonzeroDerivOrder_congr {p q : ℂ → ℂ} {z₀ : ℂ} (h : p =ᶠ[nhds z₀] q) :
    firstNonzeroDerivOrder p z₀ = firstNonzeroDerivOrder q z₀ := by
  simp only [firstNonzeroDerivOrder_def, h.iteratedDeriv_eq]

/-- The squared modulus `F_θ(t) = ‖p (z₀ + t e^{i θ})‖²` along the ray from `z₀` in direction
`θ`. -/
noncomputable def radialModulusSq (p : ℂ → ℂ) (z₀ : ℂ) (θ : ℝ) (t : ℝ) : ℝ :=
  ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ ^ 2

/-- Function-level definitional unfolding of `Papers.arxiv_2102_07842.radialModulusSq`. -/
theorem radialModulusSq_def (p : ℂ → ℂ) (z₀ : ℂ) (θ : ℝ) :
    radialModulusSq p z₀ θ = fun t : ℝ ↦ ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ ^ 2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2102_07842.radialModulusSq`. -/
@[simp, grind =]
theorem radialModulusSq_apply (p : ℂ → ℂ) (z₀ : ℂ) (θ t : ℝ) :
    radialModulusSq p z₀ θ t = ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ ^ 2 := rfl

/-- Evaluation of `Papers.arxiv_2102_07842.radialModulusSq` at `t = 0`. -/
theorem radialModulusSq_zero (p : ℂ → ℂ) (z₀ : ℂ) (θ : ℝ) :
    radialModulusSq p z₀ θ 0 = ‖p z₀‖ ^ 2 := by simp

/-- `Papers.arxiv_2102_07842.radialModulusSq` is everywhere nonnegative. -/
theorem radialModulusSq_nonneg (p : ℂ → ℂ) (z₀ : ℂ) (θ t : ℝ) :
    0 ≤ radialModulusSq p z₀ θ t := sq_nonneg _

/-- Characterization of `Papers.arxiv_2102_07842.IsModulusAscentArg` via strict increase of
`Papers.arxiv_2102_07842.radialModulusSq` on `(0, tStar)`. -/
theorem isModulusAscentArg_iff_radialModulusSq {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsModulusAscentArg p z₀ θ ↔
      ∃ tStar > 0, ∀ t ∈ Set.Ioo 0 tStar,
        radialModulusSq p z₀ θ 0 < radialModulusSq p z₀ θ t := by
  simp only [isModulusAscentArg_iff, radialModulusSq_apply, ofReal_zero, zero_mul, add_zero,
    sq_lt_sq, abs_norm]

/-- Characterization of `Papers.arxiv_2102_07842.IsModulusDescentArg` via strict decrease of
`Papers.arxiv_2102_07842.radialModulusSq` on `(0, tStar)`. -/
theorem isModulusDescentArg_iff_radialModulusSq {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} :
    IsModulusDescentArg p z₀ θ ↔
      ∃ tStar > 0, ∀ t ∈ Set.Ioo 0 tStar,
        radialModulusSq p z₀ θ t < radialModulusSq p z₀ θ 0 := by
  simp only [isModulusDescentArg_iff, radialModulusSq_apply, ofReal_zero, zero_mul, add_zero,
    sq_lt_sq, abs_norm]

/-- `Papers.arxiv_2102_07842.radialModulusSq` near `t = 0` depends only on the germ of `p` at
`z₀`. -/
theorem radialModulusSq_eventuallyEq_nhds_zero {p q : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (h : p =ᶠ[nhds z₀] q) : radialModulusSq p z₀ θ =ᶠ[nhds 0] radialModulusSq q z₀ θ := by
  have hcont : Continuous (fun t : ℝ ↦ z₀ + ↑t * Complex.exp (↑θ * Complex.I)) := by fun_prop
  have htend : Filter.Tendsto (fun t : ℝ ↦ z₀ + ↑t * Complex.exp (↑θ * Complex.I))
      (nhds 0) (nhds z₀) := by simpa using hcont.tendsto 0
  exact (htend.eventually h).mono fun t ht ↦ by simp only [radialModulusSq_apply, ht]

/-! ### 4. Alternating open sector predicates and cosine geometry -/

/-- Predicate asserting that `θ : ℝ` lies in one of the open ascent sectors of angular width
`π / k` determined by phase `α : ℝ` and positive integer order `k : ℕ`, i.e.,
`(-2α - π) / (2k) < θ - m (2π / k) < (-2α + π) / (2k)` for some `m : ℤ`. -/
def InAscentSector (α : ℝ) (k : ℕ) (θ : ℝ) : Prop :=
  ∃ m : ℤ,
    (-2 * α - Real.pi) / (2 * (k : ℝ)) < θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) ∧
    θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) < (-2 * α + Real.pi) / (2 * (k : ℝ))

/-- Predicate asserting that `θ : ℝ` lies in one of the open descent sectors of angular width
`π / k` determined by phase `α : ℝ` and positive integer order `k : ℕ`, i.e.,
`(-2α + π) / (2k) < θ - m (2π / k) < (-2α + 3π) / (2k)` for some `m : ℤ`. -/
def InDescentSector (α : ℝ) (k : ℕ) (θ : ℝ) : Prop :=
  ∃ m : ℤ,
    (-2 * α + Real.pi) / (2 * (k : ℝ)) < θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) ∧
    θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) < (-2 * α + 3 * Real.pi) / (2 * (k : ℝ))

/-- Predicate asserting that `θ : ℝ` is a boundary angle between adjacent ascent and descent
sectors for phase `α : ℝ` and order `k : ℕ`, i.e., `θ = (-2α + π) / (2k) + m (π / k)` for some
`m : ℤ`. -/
def IsSectorBoundary (α : ℝ) (k : ℕ) (θ : ℝ) : Prop :=
  ∃ m : ℤ, θ = (-2 * α + Real.pi) / (2 * (k : ℝ)) + (m : ℝ) * (Real.pi / (k : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2102_07842.InAscentSector`. -/
theorem inAscentSector_def (α : ℝ) (k : ℕ) (θ : ℝ) :
    InAscentSector α k θ =
      (∃ m : ℤ,
        (-2 * α - Real.pi) / (2 * (k : ℝ)) < θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) ∧
        θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) < (-2 * α + Real.pi) / (2 * (k : ℝ))) :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2102_07842.InDescentSector`. -/
theorem inDescentSector_def (α : ℝ) (k : ℕ) (θ : ℝ) :
    InDescentSector α k θ =
      (∃ m : ℤ,
        (-2 * α + Real.pi) / (2 * (k : ℝ)) < θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) ∧
        θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) < (-2 * α + 3 * Real.pi) / (2 * (k : ℝ))) :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2102_07842.IsSectorBoundary`. -/
theorem isSectorBoundary_def (α : ℝ) (k : ℕ) (θ : ℝ) :
    IsSectorBoundary α k θ =
      (∃ m : ℤ, θ = (-2 * α + Real.pi) / (2 * (k : ℝ)) + (m : ℝ) * (Real.pi / (k : ℝ))) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2102_07842.InAscentSector`. -/
@[grind =]
theorem inAscentSector_iff {α : ℝ} {k : ℕ} {θ : ℝ} :
    InAscentSector α k θ ↔
      ∃ m : ℤ,
        (-2 * α - Real.pi) / (2 * (k : ℝ)) < θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) ∧
        θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) < (-2 * α + Real.pi) / (2 * (k : ℝ)) :=
  Iff.rfl

/-- Unfolding equivalence for `Papers.arxiv_2102_07842.InDescentSector`. -/
@[grind =]
theorem inDescentSector_iff {α : ℝ} {k : ℕ} {θ : ℝ} :
    InDescentSector α k θ ↔
      ∃ m : ℤ,
        (-2 * α + Real.pi) / (2 * (k : ℝ)) < θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) ∧
        θ - (m : ℝ) * (2 * Real.pi / (k : ℝ)) < (-2 * α + 3 * Real.pi) / (2 * (k : ℝ)) :=
  Iff.rfl

/-- Unfolding equivalence for `Papers.arxiv_2102_07842.IsSectorBoundary`. -/
@[grind =]
theorem isSectorBoundary_iff {α : ℝ} {k : ℕ} {θ : ℝ} :
    IsSectorBoundary α k θ ↔
      ∃ m : ℤ, θ = (-2 * α + Real.pi) / (2 * (k : ℝ)) + (m : ℝ) * (Real.pi / (k : ℝ)) :=
  Iff.rfl

private lemma inDescentSector_iff_inAscentSector_sub_pi {α : ℝ} {k : ℕ} {θ : ℝ} :
    InDescentSector α k θ ↔ InAscentSector (α - Real.pi) k θ := by
  rw [inDescentSector_iff, inAscentSector_iff]
  refine exists_congr fun m ↦ ?_
  have h₁ : -2 * (α - Real.pi) - Real.pi = -2 * α + Real.pi := by ring
  have h₂ : -2 * (α - Real.pi) + Real.pi = -2 * α + 3 * Real.pi := by ring
  rw [h₁, h₂]

/-- For `1 ≤ k`, `θ` lies in an open ascent sector if and only if `0 < cos (α + k θ)`. -/
theorem inAscentSector_iff_cos_pos {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) :
    InAscentSector α k θ ↔ 0 < Real.cos (α + (k : ℝ) * θ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  rw [inAscentSector_iff]
  constructor
  · rintro ⟨m, hleft, hright⟩
    have hl' : -2 * α - Real.pi < (θ - (m : ℝ) * (2 * Real.pi / (k : ℝ))) * (2 * (k : ℝ)) :=
      (div_lt_iff₀ h2k_pos).mp hleft
    have hr' : (θ - (m : ℝ) * (2 * Real.pi / (k : ℝ))) * (2 * (k : ℝ)) < -2 * α + Real.pi :=
      (lt_div_iff₀ h2k_pos).mp hright
    have hexpand : (θ - (m : ℝ) * (2 * Real.pi / (k : ℝ))) * (2 * (k : ℝ)) =
        2 * (k : ℝ) * θ - 2 * ((m : ℝ) * (2 * Real.pi)) := by
      field_simp [hk_pos.ne']
    rw [hexpand] at hl' hr'
    have hIoo : (α + (k : ℝ) * θ) + ((-m : ℤ) : ℝ) * (2 * Real.pi) ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      simp only [Int.cast_neg, neg_mul, Set.mem_Ioo]
      constructor <;> linarith
    have hcos := Real.cos_pos_of_mem_Ioo hIoo
    rwa [Real.cos_add_int_mul_two_pi] at hcos
  · intro hcos
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    let φ : ℝ := α + (k : ℝ) * θ
    let m : ℤ := ⌊(φ + Real.pi) / (2 * Real.pi)⌋
    let δ : ℝ := φ - (m : ℝ) * (2 * Real.pi)
    have hδ_low : -Real.pi ≤ δ := by
      have hfl := (le_div_iff₀ h2pi).mp (Int.floor_le ((φ + Real.pi) / (2 * Real.pi)))
      dsimp only [δ]; linarith
    have hδ_high : δ < Real.pi := by
      have hfl := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((φ + Real.pi) / (2 * Real.pi)))
      dsimp only [δ]; linarith
    have hcos_δ : 0 < Real.cos δ := by
      have hper : δ = φ + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by dsimp only [δ]; push_cast; ring
      rwa [hper, Real.cos_add_int_mul_two_pi]
    have habs_mem : |δ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg δ, abs_le.mpr ⟨hδ_low, hδ_high.le⟩⟩
    have hhalf_mem : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have habs_lt : |δ| < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hle_cos := Real.strictAntiOn_cos.antitoneOn hhalf_mem habs_mem hge
      rw [Real.cos_abs, Real.cos_pi_div_two] at hle_cos
      linarith
    obtain ⟨hδ_gt, hδ_lt⟩ := abs_lt.mp habs_lt
    have hexpand : (θ - (m : ℝ) * (2 * Real.pi / (k : ℝ))) * (2 * (k : ℝ)) = 2 * δ - 2 * α := by
      dsimp only [δ, φ]; field_simp [hk_pos.ne']; ring
    exact ⟨m, (div_lt_iff₀ h2k_pos).mpr (by linarith), (lt_div_iff₀ h2k_pos).mpr (by linarith)⟩

/-- For `1 ≤ k`, `θ` lies in an open descent sector if and only if `cos (α + k θ) < 0`. -/
theorem inDescentSector_iff_cos_neg {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) :
    InDescentSector α k θ ↔ Real.cos (α + (k : ℝ) * θ) < 0 := by
  rw [inDescentSector_iff_inAscentSector_sub_pi, inAscentSector_iff_cos_pos hk]
  have harg : α - Real.pi + (k : ℝ) * θ = α + (k : ℝ) * θ - Real.pi := by ring
  rw [harg, Real.cos_sub_pi, neg_pos]

/-- For `1 ≤ k`, `θ` is a sector boundary angle if and only if `cos (α + k θ) = 0`. -/
theorem isSectorBoundary_iff_cos_eq_zero {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) :
    IsSectorBoundary α k θ ↔ Real.cos (α + (k : ℝ) * θ) = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [isSectorBoundary_iff, Real.cos_eq_zero_iff]
  refine exists_congr fun m ↦ ⟨fun h ↦ by rw [h]; field_simp [hk_ne]; ring, fun h ↦ ?_⟩
  field_simp [hk_ne] at h ⊢; linarith

/-- Exhaustive trichotomy: for `1 ≤ k`, every angle `θ : ℝ` lies in an ascent sector, lies in a
descent sector, or is a sector boundary angle. -/
theorem inAscentSector_or_inDescentSector_or_isSectorBoundary (α : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (θ : ℝ) : InAscentSector α k θ ∨ InDescentSector α k θ ∨ IsSectorBoundary α k θ := by
  rw [inAscentSector_iff_cos_pos hk, inDescentSector_iff_cos_neg hk,
    isSectorBoundary_iff_cos_eq_zero hk]
  rcases lt_trichotomy 0 (Real.cos (α + (k : ℝ) * θ)) with hpos | heq | hneg
  · exact Or.inl hpos
  · exact Or.inr (Or.inr heq.symm)
  · exact Or.inr (Or.inl hneg)

/-- For `1 ≤ k`, an angle in an ascent sector does not lie in a descent sector. -/
theorem InAscentSector.not_inDescentSector {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k)
    (h : InAscentSector α k θ) : ¬ InDescentSector α k θ :=
  (inDescentSector_iff_cos_neg hk).not.mpr (not_lt_of_gt ((inAscentSector_iff_cos_pos hk).mp h))

/-- For `1 ≤ k`, an angle in an ascent sector is not a sector boundary angle. -/
theorem InAscentSector.not_isSectorBoundary {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k)
    (h : InAscentSector α k θ) : ¬ IsSectorBoundary α k θ :=
  (isSectorBoundary_iff_cos_eq_zero hk).not.mpr ((inAscentSector_iff_cos_pos hk).mp h).ne'

/-- For `1 ≤ k`, an angle in a descent sector does not lie in an ascent sector. -/
theorem InDescentSector.not_inAscentSector {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k)
    (h : InDescentSector α k θ) : ¬ InAscentSector α k θ :=
  fun ha ↦ ha.not_inDescentSector hk h

/-- For `1 ≤ k`, an angle in a descent sector is not a sector boundary angle. -/
theorem InDescentSector.not_isSectorBoundary {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k)
    (h : InDescentSector α k θ) : ¬ IsSectorBoundary α k θ :=
  (isSectorBoundary_iff_cos_eq_zero hk).not.mpr ((inDescentSector_iff_cos_neg hk).mp h).ne

/-- For `1 ≤ k`, a sector boundary angle does not lie in an ascent sector. -/
theorem IsSectorBoundary.not_inAscentSector {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k)
    (h : IsSectorBoundary α k θ) : ¬ InAscentSector α k θ :=
  fun ha ↦ ha.not_isSectorBoundary hk h

/-- For `1 ≤ k`, a sector boundary angle does not lie in a descent sector. -/
theorem IsSectorBoundary.not_inDescentSector {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k)
    (h : IsSectorBoundary α k θ) : ¬ InDescentSector α k θ :=
  fun hd ↦ hd.not_isSectorBoundary hk h

/-- For `1 ≤ k`, an angle is not a sector boundary angle if and only if it lies in an open ascent
sector or an open descent sector. -/
theorem not_isSectorBoundary_iff {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) :
    ¬ IsSectorBoundary α k θ ↔ InAscentSector α k θ ∨ InDescentSector α k θ := by
  refine ⟨fun hnb ↦ ?_, fun h ↦ h.elim (fun ha ↦ ha.not_isSectorBoundary hk)
    (fun hd ↦ hd.not_isSectorBoundary hk)⟩
  rcases inAscentSector_or_inDescentSector_or_isSectorBoundary α hk θ with ha | hd | hb
  · exact Or.inl ha
  · exact Or.inr hd
  · exact absurd hb hnb

/-- `2π`-periodicity of `Papers.arxiv_2102_07842.InAscentSector` for `1 ≤ k`. -/
theorem inAscentSector_add_two_pi {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) :
    InAscentSector α k (θ + 2 * Real.pi) ↔ InAscentSector α k θ := by
  rw [inAscentSector_iff_cos_pos hk, inAscentSector_iff_cos_pos hk]
  have hper : α + (k : ℝ) * (θ + 2 * Real.pi) =
      (α + (k : ℝ) * θ) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [hper, Real.cos_add_int_mul_two_pi]

/-- `2π`-periodicity of `Papers.arxiv_2102_07842.InDescentSector` for `1 ≤ k`. -/
theorem inDescentSector_add_two_pi {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) :
    InDescentSector α k (θ + 2 * Real.pi) ↔ InDescentSector α k θ := by
  rw [inDescentSector_iff_cos_neg hk, inDescentSector_iff_cos_neg hk]
  have hper : α + (k : ℝ) * (θ + 2 * Real.pi) =
      (α + (k : ℝ) * θ) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [hper, Real.cos_add_int_mul_two_pi]

/-- `2π`-periodicity of `Papers.arxiv_2102_07842.IsSectorBoundary` for `1 ≤ k`. -/
theorem isSectorBoundary_add_two_pi {α : ℝ} {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) :
    IsSectorBoundary α k (θ + 2 * Real.pi) ↔ IsSectorBoundary α k θ := by
  rw [isSectorBoundary_iff_cos_eq_zero hk, isSectorBoundary_iff_cos_eq_zero hk]
  have hper : α + (k : ℝ) * (θ + 2 * Real.pi) =
      (α + (k : ℝ) * θ) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [hper, Real.cos_add_int_mul_two_pi]

/-- For `1 ≤ k` and any phase `α : ℝ`, there exists an angle in `[0, 2π)` lying in an open ascent
sector. -/
theorem exists_mem_Ico_inAscentSector (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), InAscentSector α k θ := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  obtain ⟨θ, hθIco, m, hm⟩ := exists_mem_Ico_two_pi_add_int_mul (-α / (k : ℝ))
  refine ⟨θ, hθIco, (inAscentSector_iff_cos_pos hk).mpr ?_⟩
  have harg : α + (k : ℝ) * θ = ((m * (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hm]; push_cast; field_simp [hk_ne]; ring
  rw [harg, ← zero_add (((m * (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi)),
    Real.cos_add_int_mul_two_pi, Real.cos_zero]
  exact zero_lt_one

/-- For `1 ≤ k` and any phase `α : ℝ`, there exists an angle in `[0, 2π)` lying in an open descent
sector. -/
theorem exists_mem_Ico_inDescentSector (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), InDescentSector α k θ := by
  obtain ⟨θ, hθIco, hsec⟩ := exists_mem_Ico_inAscentSector (α - Real.pi) hk
  exact ⟨θ, hθIco, inDescentSector_iff_inAscentSector_sub_pi.mpr hsec⟩

/-- For `1 ≤ k` and any phase `α : ℝ`, `[0, 2π)` contains exactly `2k` sector boundary angles. -/
theorem ncard_isSectorBoundary_inter_Ico {α : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    ({θ : ℝ | IsSectorBoundary α k θ} ∩ Set.Ico 0 (2 * Real.pi)).ncard = 2 * k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hstep_pos : 0 < Real.pi / (k : ℝ) := div_pos Real.pi_pos hk_pos
  let θ₀ : ℝ := (-2 * α + Real.pi) / (2 * (k : ℝ))
  let step : ℝ := Real.pi / (k : ℝ)
  let x : ℝ := -θ₀ / step
  let m₀ : ℤ := ⌈x⌉
  let g : ℕ → ℝ := fun j ↦ θ₀ + ((m₀ + (j : ℤ) : ℤ) : ℝ) * step
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hint := Int.cast_injective (mul_right_cancel₀ hstep_pos.ne' (add_left_cancel hij))
    omega
  have hset : {θ : ℝ | IsSectorBoundary α k θ} ∩ Set.Ico 0 (2 * Real.pi) =
      g '' (Finset.range (2 * k) : Set ℕ) := by
    have h2pi_step : 2 * Real.pi = ((2 * k : ℕ) : ℝ) * step := by
      dsimp only [step]; push_cast; field_simp [hk_pos.ne']
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isSectorBoundary_iff, Set.mem_Ico,
      Set.mem_image, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨⟨m, rfl⟩, hlow, hhigh⟩
      change 0 ≤ θ₀ + (m : ℝ) * step at hlow
      change θ₀ + (m : ℝ) * step < 2 * Real.pi at hhigh
      have hm₀_le : m₀ ≤ m := Int.ceil_le.mpr ((div_le_iff₀ hstep_pos).mpr (by linarith))
      have hm_sub_lt : ((m - (2 * k : ℕ) : ℤ) : ℝ) < x := by
        change ((m - (2 * k : ℕ) : ℤ) : ℝ) < -θ₀ / step
        rw [lt_div_iff₀ hstep_pos]; rw [h2pi_step] at hhigh
        have hcast : ((m - (2 * k : ℕ) : ℤ) : ℝ) * step =
            (m : ℝ) * step - ((2 * k : ℕ) : ℝ) * step := by push_cast; ring
        linarith
      have hnot_le : ¬ (m₀ ≤ m - (2 * k : ℕ)) := Int.ceil_le.not.mpr (not_le_of_gt hm_sub_lt)
      refine ⟨(m - m₀).toNat, by omega, ?_⟩
      dsimp only [g]; congr 2; exact Int.cast_inj.mpr (by omega)
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨m₀ + (j : ℤ), rfl⟩, ?_, ?_⟩
      · have hx_le : x ≤ ((m₀ + (j : ℤ) : ℤ) : ℝ) := Int.ceil_le.mp (by omega)
        have hmul := (div_le_iff₀ hstep_pos).mp (show -θ₀ / step ≤ _ from hx_le)
        dsimp only [g]; linarith
      · have hnot_le : ¬ (x ≤ ((m₀ + (j : ℤ) - (2 * k : ℕ) : ℤ) : ℝ)) := by
          rw [← Int.ceil_le]; change ¬ (m₀ ≤ m₀ + (j : ℤ) - (2 * k : ℕ)); omega
        have hmul := (lt_div_iff₀ hstep_pos).mp (show _ < -θ₀ / step from lt_of_not_ge hnot_le)
        have hcast : ((m₀ + (j : ℤ) - (2 * k : ℕ) : ℤ) : ℝ) * step =
            ((m₀ + (j : ℤ) : ℤ) : ℝ) * step - ((2 * k : ℕ) : ℝ) * step := by push_cast; ring
        rw [h2pi_step]; dsimp only [g]; linarith
  rw [hset, Set.ncard_image_of_injective _ hg_inj, Set.ncard_coe_finset, Finset.card_range]

/-! ### 5. Canonical benchmark sanity checks -/

/-- A constant complex-valued function `fun _ ↦ c` has no arguments of modulus ascent. -/
@[simp]
theorem not_isModulusAscentArg_const (c z₀ : ℂ) (θ : ℝ) :
    ¬ IsModulusAscentArg (fun _ ↦ c) z₀ θ := fun ⟨tStar, htStar, h⟩ ↦
  lt_irrefl ‖c‖ (h (tStar / 2) ⟨half_pos htStar, half_lt_self htStar⟩)

/-- A constant complex-valued function `fun _ ↦ c` has no arguments of modulus descent. -/
@[simp]
theorem not_isModulusDescentArg_const (c z₀ : ℂ) (θ : ℝ) :
    ¬ IsModulusDescentArg (fun _ ↦ c) z₀ θ := fun ⟨tStar, htStar, h⟩ ↦
  lt_irrefl ‖c‖ (h (tStar / 2) ⟨half_pos htStar, half_lt_self htStar⟩)

/-- The cone of modulus ascent of any constant complex-valued function `fun _ ↦ c` is empty. -/
@[simp]
theorem modulusAscentCone_const (c z₀ : ℂ) : modulusAscentCone (fun _ ↦ c) z₀ = ∅ := by
  ext θ; simp

/-- The cone of modulus descent of any constant complex-valued function `fun _ ↦ c` is empty. -/
@[simp]
theorem modulusDescentCone_const (c z₀ : ℂ) : modulusDescentCone (fun _ ↦ c) z₀ = ∅ := by
  ext θ; simp

/-- A constant real-valued function `fun _ ↦ c` has no arguments of ascent. -/
@[simp]
theorem not_isRealAscentArg_const (c : ℝ) (z₀ : ℂ) (θ : ℝ) :
    ¬ IsRealAscentArg (fun _ ↦ c) z₀ θ := fun ⟨tStar, htStar, h⟩ ↦
  lt_irrefl c (h (tStar / 2) ⟨half_pos htStar, half_lt_self htStar⟩)

/-- A constant real-valued function `fun _ ↦ c` has no arguments of descent. -/
@[simp]
theorem not_isRealDescentArg_const (c : ℝ) (z₀ : ℂ) (θ : ℝ) :
    ¬ IsRealDescentArg (fun _ ↦ c) z₀ θ := fun ⟨tStar, htStar, h⟩ ↦
  lt_irrefl c (h (tStar / 2) ⟨half_pos htStar, half_lt_self htStar⟩)

/-- The real ascent cone of any constant real-valued function `fun _ ↦ c` is empty. -/
@[simp]
theorem realAscentCone_const (c : ℝ) (z₀ : ℂ) : realAscentCone (fun _ ↦ c) z₀ = ∅ := by
  ext θ; simp

/-- The real descent cone of any constant real-valued function `fun _ ↦ c` is empty. -/
@[simp]
theorem realDescentCone_const (c : ℝ) (z₀ : ℂ) : realDescentCone (fun _ ↦ c) z₀ = ∅ := by
  ext θ; simp

/-- Every real angle `θ` is an argument of modulus ascent of `id : ℂ → ℂ` at `0`. -/
theorem isModulusAscentArg_id_zero (θ : ℝ) : IsModulusAscentArg id 0 θ := by
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  simp only [id_eq, norm_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht.1, Complex.norm_exp_ofReal_mul_I, mul_one, ht.1]

/-- At the zero `0` of `id : ℂ → ℂ`, the cone of modulus ascent equals the full interval
`[0, 2π)`. -/
@[simp]
theorem modulusAscentCone_id_zero : modulusAscentCone id 0 = Set.Ico 0 (2 * Real.pi) := by
  ext θ; simp [isModulusAscentArg_id_zero]

/-- At the zero `0` of `id : ℂ → ℂ`, the cone of modulus descent is empty. -/
@[simp]
theorem modulusDescentCone_id_zero : modulusDescentCone id 0 = ∅ := by
  ext θ; simp [(isModulusAscentArg_id_zero θ).not_isModulusDescentArg]

/-- At every point `z₀ : ℂ`, the first nonvanishing derivative order of `id : ℂ → ℂ` is `1`. -/
@[simp]
theorem firstNonzeroDerivOrder_id (z₀ : ℂ) : firstNonzeroDerivOrder id z₀ = 1 := by
  rw [firstNonzeroDerivOrder_eq_iff le_rfl]
  exact ⟨by rw [iteratedDeriv_one, deriv_id]; exact one_ne_zero, fun ℓ h1 hlt ↦ by omega⟩

/-- For the harmonic coordinate `Complex.re : ℂ → ℝ`, an angle `θ` is an argument of ascent at
`z₀` if and only if `0 < cos θ`. -/
theorem isRealAscentArg_re_iff {z₀ : ℂ} {θ : ℝ} :
    IsRealAscentArg Complex.re z₀ θ ↔ 0 < Real.cos θ := by
  have hre : ∀ t : ℝ, (z₀ + ↑t * Complex.exp (↑θ * Complex.I)).re = z₀.re + t * Real.cos θ := by
    intro t
    rw [add_re, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, zero_mul, sub_zero]
  rw [isRealAscentArg_iff]
  constructor
  · rintro ⟨tStar, htStar, h⟩
    have hmem : tStar / 2 ∈ Set.Ioo 0 tStar := ⟨half_pos htStar, half_lt_self htStar⟩
    have hlt := h _ hmem
    rw [hre] at hlt
    have hmul : 0 < tStar / 2 * Real.cos θ := by linarith
    exact (mul_pos_iff_of_pos_left (half_pos htStar)).mp hmul
  · intro hcos
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    rw [hre]
    have hmul : 0 < t * Real.cos θ := mul_pos ht.1 hcos
    linarith

/-- For the harmonic coordinate `Complex.re : ℂ → ℝ`, an angle `θ` is an argument of descent at
`z₀` if and only if `cos θ < 0`. -/
theorem isRealDescentArg_re_iff {z₀ : ℂ} {θ : ℝ} :
    IsRealDescentArg Complex.re z₀ θ ↔ Real.cos θ < 0 := by
  have hshift : IsRealDescentArg Complex.re z₀ θ ↔ IsRealAscentArg Complex.re z₀ (θ + Real.pi) := by
    rw [isRealDescentArg_iff, isRealAscentArg_iff]
    refine exists_congr fun tStar ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
    have hexp : Complex.exp (↑(θ + Real.pi) * Complex.I) = -Complex.exp (↑θ * Complex.I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [hexp, mul_neg, ← sub_eq_add_neg, sub_re, add_re]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hshift, isRealAscentArg_re_iff, Real.cos_add_pi, neg_pos]

end Papers.arxiv_2102_07842

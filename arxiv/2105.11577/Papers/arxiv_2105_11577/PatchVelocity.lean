module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Easton, Rodney Anderson, Martin Lo,
   "An elementary solution to Lambert's problem", arXiv:2105.11577 (v1),
   https://arxiv.org/abs/2105.11577. Original paper copyright (c) 2021 California Institute of
   Technology (Government sponsorship acknowledged), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2105_11577.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Appendix: Tangent Angles, Vis-Viva Velocity, and Outward Spirals

Formalization of the Appendix ("Velocity Changes at Patch Points") of Easton, Anderson, and Lo
(`arXiv:2105.11577v1`), proving all results under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Complex position `q(θ) = r(θ) exp(i θ)`, radial derivative `ṙ(θ)`, angular speed
  `s(θ) = √(ṙ(θ)^2 + r(θ)^2)`, and uniform repaired tangent angle
  `Φ(θ) = θ + arccos(ṙ(θ) / s(θ))` together with its branch identities via `arcsin`.
- Conic orbital energy `E = μ(e^2 - 1)/(2p)`, equivalence with `Dynamics.specificEnergy`,
  repaired vis-viva speed `conicSpeed`, polar velocity `conicVelocityPolar`, exact Kepler
  trajectory velocity matching, and patch impulse `patchDeltaV` with cosine-law norm squared.
- Outward spiral patched conics `spiralParam`, `spiralOmega`, exact radius and Cartesian
  continuity across all patch points, plus concrete Figure 10 (`main.tex:1054-1061`) and exact
  spiral witnesses.

## Main declarations

- `Papers.arxiv_2105_11577.conicDerivRadius`,
  `Papers.arxiv_2105_11577.hasDerivAt_conicRadius`,
  `Papers.arxiv_2105_11577.conicDerivRadius_div_conicRadius`,
  `Papers.arxiv_2105_11577.conicComplexPos`,
  `Papers.arxiv_2105_11577.hasDerivAt_conicComplexPos`,
  `Papers.arxiv_2105_11577.conicAngleSpeed`,
  `Papers.arxiv_2105_11577.conicTangentAngle`,
  `Papers.arxiv_2105_11577.hasDerivAt_conicComplexPos_polar`:
  radial derivative, complex polar velocity vector, and tangent angle formulas.
- `Papers.arxiv_2105_11577.conicOrbitalEnergy`,
  `Papers.arxiv_2105_11577.specificEnergy_eq_conicOrbitalEnergy`,
  `Papers.arxiv_2105_11577.conicSpeed`, `Papers.arxiv_2105_11577.norm_vel_eq_conicSpeed`,
  `Papers.arxiv_2105_11577.conicVelocityPolar`,
  `Papers.arxiv_2105_11577.kepler_velocity_eq_conicVelocityPolar`,
  `Papers.arxiv_2105_11577.patchDeltaV`, `Papers.arxiv_2105_11577.norm_sq_patchDeltaV`:
  vis-viva speed, Kepler velocity identification, and patch `Δv`.
- `Papers.arxiv_2105_11577.spiralParam`, `Papers.arxiv_2105_11577.spiralOmega`,
  `Papers.arxiv_2105_11577.conicRadius_spiral_start`,
  `Papers.arxiv_2105_11577.conicRadius_spiral_end`,
  `Papers.arxiv_2105_11577.conicPoint_spiral_patch`,
  `Papers.arxiv_2105_11577.norm_patchDeltaV_spiral`,
  `Papers.arxiv_2105_11577.fig7_spiral_mem_ellipticParamInterior`,
  `Papers.arxiv_2105_11577.exact_spiral_witness`:
  outward spiral patched conics and concrete witnesses.

## Source correspondence

From `main.tex` (`arXiv:2105.11577v1`, Appendix, lines 995-1061):
- Eqs. (18)-(27) (`main.tex:1000-1036`): `conicDerivRadius`, `conicComplexPos`, `conicAngleSpeed`,
  `conicTangentAngle`, `hasDerivAt_conicComplexPos_polar`, `sin_conicTangentAngle_sub`,
  `conicRadius_div_conicAngleSpeed`, `conicTangentAngle_eq_add_arcsin`,
  `conicTangentAngle_eq_add_pi_sub_arcsin`, `conicTangentAngle_eq_add_arcsin_trig`,
  `conicTangentAngle_eq_add_pi_sub_arcsin_trig`.
- Energy, vis-viva Eq. (28), and patch `Δv` (`main.tex:1037-1048`): `conicOrbitalEnergy`,
  `specificEnergy_eq_conicOrbitalEnergy`, `conicSpeed`, `norm_vel_eq_conicSpeed`,
  `conicVelocityPolar`, `kepler_velocity_eq_conicVelocityPolar`, `patchDeltaV`,
  `norm_sq_patchDeltaV`.
- Outward spiral and Figure 10 (`main.tex:1050-1061`): `spiralParam`,
  `spiralOmega`, `conicRadius_spiral_start`, `conicRadius_spiral_end`, `conicPoint_spiral_patch`,
  `fig7_spiral_mem_ellipticParamInterior`, `exact_spiral_witness`.

## Formalization Notes

See `README.md#formalization-notes`:
- `main.tex:1017` (Eq. (22)): prints `sin(Δν - θ)` instead of `sin(Φ - θ)`.
- `main.tex:1020, 1034` (Eqs. (23), (27)): prints `Φ = θ + asin(r/s)`, which only holds when
  `ṙ(θ) ≥ 0` (when `ṙ(θ) ≤ 0`, `Φ = θ + π - asin(r/s)`); `main.tex:1034` also writes `r^2(θ)` in
  place of `(1 + e cos(θ - ω))^2` from Eq. (26) (`main.tex:1029`).
- `main.tex:1043` (Eq. (28)): prints `√(2μ) √((e^2 - 1)/p + r⁻¹)` instead of
  `√(μ ((e^2 - 1)/p + 2 r⁻¹))`.
-/

public section

namespace Papers.arxiv_2105_11577

open scoped InnerProductSpace

/-! ### Conic radial derivative, complex velocity, and tangent angle -/

section TangentAngle

/-- Derivative `ṙ(θ) = (e / p) r(θ)^2 sin(θ - ω)` of `conicRadius p e ω` with respect to the
polar angle `θ`. -/
@[nolint defsWithUnderscore]
noncomputable def conicDerivRadius (p e ω θ : ℝ) : ℝ :=
  (e / p) * conicRadius p e ω θ ^ 2 * Real.sin (θ - ω)

/-- Definitional formula for `conicDerivRadius`. -/
lemma conicDerivRadius_def (p e ω θ : ℝ) :
    conicDerivRadius p e ω θ = (e / p) * conicRadius p e ω θ ^ 2 * Real.sin (θ - ω) := by rfl

/-- Strict positivity of `conicRadius p e ω θ` when `0 < p` and `0 < 1 + e cos(θ - ω)`. -/
lemma conicRadius_pos {p e ω θ : ℝ} (hp : 0 < p) (hden : 0 < 1 + e * Real.cos (θ - ω)) :
    0 < conicRadius p e ω θ := by
  rw [conicRadius_def]
  exact div_pos hp hden

/-- Nonvanishing of `conicRadius p e ω θ` when `p ≠ 0` and `1 + e cos(θ - ω) ≠ 0`. -/
lemma conicRadius_ne_zero {p e ω θ : ℝ} (hp : p ≠ 0) (hden : 1 + e * Real.cos (θ - ω) ≠ 0) :
    conicRadius p e ω θ ≠ 0 := by
  rw [conicRadius_def]
  exact div_ne_zero hp hden

/-- Polar-angle derivative of `conicRadius p e ω`: `HasDerivAt` equals `conicDerivRadius`. -/
theorem hasDerivAt_conicRadius {p e ω θ : ℝ} (hp : p ≠ 0)
    (hden : 1 + e * Real.cos (θ - ω) ≠ 0) :
    HasDerivAt (conicRadius p e ω) (conicDerivRadius p e ω θ) θ := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - ω) 1 θ := (hasDerivAt_id θ).sub_const ω
  have hcos : HasDerivAt (Real.cos ∘ fun s : ℝ ↦ s - ω) (-Real.sin (θ - ω) * 1) θ :=
    (Real.hasDerivAt_cos (θ - ω)).comp θ hsub
  have hd := (hcos.const_mul e).const_add 1
  have hdiv := ((hd.inv hden).const_mul p).congr_of_eventuallyEq
    (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hfun : conicRadius p e ω =
      fun s : ℝ ↦ p / (1 + e * (Real.cos ∘ fun u ↦ u - ω) s) :=
    funext fun s ↦ conicRadius_def p e ω s
  rw [hfun]
  refine hdiv.congr_deriv ?_
  rw [conicDerivRadius_def, conicRadius_def]
  dsimp only [Function.comp_apply]
  field_simp [hp, hden]

/-- Logarithmic derivative `ṙ(θ) / r(θ) = (1 + e cos(θ - ω))⁻¹ (e sin(θ - ω))`. -/
theorem conicDerivRadius_div_conicRadius {p e ω θ : ℝ} (hp : p ≠ 0)
    (hden : 1 + e * Real.cos (θ - ω) ≠ 0) :
    conicDerivRadius p e ω θ / conicRadius p e ω θ =
      (1 + e * Real.cos (θ - ω))⁻¹ * (e * Real.sin (θ - ω)) := by
  rw [conicDerivRadius_def, conicRadius_def]
  field_simp [hp, hden]

/-- Complex planar position `q(θ) = r(θ) exp(i θ)` along the conic `(p, e, ω)`. -/
@[nolint defsWithUnderscore]
noncomputable def conicComplexPos (p e ω θ : ℝ) : ℂ :=
  (conicRadius p e ω θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- Definitional formula for `conicComplexPos`. -/
lemma conicComplexPos_def (p e ω θ : ℝ) :
    conicComplexPos p e ω θ = (conicRadius p e ω θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rfl

/-- Derivative `q̇(θ) = (ṙ(θ) + i r(θ)) exp(i θ)` of the complex conic position. -/
theorem hasDerivAt_conicComplexPos {p e ω θ : ℝ} (hp : p ≠ 0)
    (hden : 1 + e * Real.cos (θ - ω) ≠ 0) :
    HasDerivAt (conicComplexPos p e ω)
      (((conicDerivRadius p e ω θ : ℂ) + (conicRadius p e ω θ : ℂ) * Complex.I) *
        Complex.exp ((θ : ℂ) * Complex.I)) θ := by
  have hr : HasDerivAt (fun s : ℝ ↦ (conicRadius p e ω s : ℂ))
      (conicDerivRadius p e ω θ : ℂ) θ :=
    (hasDerivAt_conicRadius hp hden).ofReal_comp
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * ((1 : ℝ) * Complex.I)) θ :=
    ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
  have hfun : conicComplexPos p e ω =
      fun s : ℝ ↦ (conicRadius p e ω s : ℂ) * Complex.exp ((s : ℂ) * Complex.I) :=
    funext fun s ↦ conicComplexPos_def p e ω s
  rw [hfun]
  refine (hr.mul hexp).congr_deriv ?_
  simp only [Complex.ofReal_one, one_mul]
  ring

/-- Polar-angle speed `s(θ) = √(ṙ(θ)^2 + r(θ)^2)`. -/
@[nolint defsWithUnderscore]
noncomputable def conicAngleSpeed (p e ω θ : ℝ) : ℝ :=
  Real.sqrt (conicDerivRadius p e ω θ ^ 2 + conicRadius p e ω θ ^ 2)

/-- Definitional formula for `conicAngleSpeed`. -/
lemma conicAngleSpeed_def (p e ω θ : ℝ) :
    conicAngleSpeed p e ω θ =
      Real.sqrt (conicDerivRadius p e ω θ ^ 2 + conicRadius p e ω θ ^ 2) := by rfl

/-- Nonnegativity of `conicAngleSpeed`. -/
lemma conicAngleSpeed_nonneg (p e ω θ : ℝ) : 0 ≤ conicAngleSpeed p e ω θ :=
  Real.sqrt_nonneg _

/-- Squared angular speed identity `s(θ)^2 = ṙ(θ)^2 + r(θ)^2`. -/
lemma conicAngleSpeed_sq (p e ω θ : ℝ) :
    conicAngleSpeed p e ω θ ^ 2 = conicDerivRadius p e ω θ ^ 2 + conicRadius p e ω θ ^ 2 := by
  rw [conicAngleSpeed_def, Real.sq_sqrt (by positivity)]

/-- Strict positivity of `conicAngleSpeed` whenever `conicRadius p e ω θ ≠ 0`. -/
lemma conicAngleSpeed_pos_of_radius_ne_zero {p e ω θ : ℝ} (hr : conicRadius p e ω θ ≠ 0) :
    0 < conicAngleSpeed p e ω θ := by
  rw [conicAngleSpeed_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Strict positivity of `conicAngleSpeed` when `p ≠ 0` and `1 + e cos(θ - ω) ≠ 0`. -/
lemma conicAngleSpeed_pos {p e ω θ : ℝ} (hp : p ≠ 0) (hden : 1 + e * Real.cos (θ - ω) ≠ 0) :
    0 < conicAngleSpeed p e ω θ :=
  conicAngleSpeed_pos_of_radius_ne_zero (conicRadius_ne_zero hp hden)

/-- Uniform tangent angle `Φ(θ) = θ + arccos(ṙ(θ) / s(θ))` of the unit tangent vector to the
conic `(p, e, ω)` at polar angle `θ`. -/
@[nolint defsWithUnderscore]
noncomputable def conicTangentAngle (p e ω θ : ℝ) : ℝ :=
  θ + Real.arccos (conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ)

/-- Definitional formula for `conicTangentAngle`. -/
lemma conicTangentAngle_def (p e ω θ : ℝ) :
    conicTangentAngle p e ω θ =
      θ + Real.arccos (conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ) := by rfl

private lemma abs_derivRadius_div_angleSpeed_le_one {p e ω θ : ℝ}
    (hr : conicRadius p e ω θ ≠ 0) :
    |conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ| ≤ 1 := by
  have hs : 0 < conicAngleSpeed p e ω θ := conicAngleSpeed_pos_of_radius_ne_zero hr
  have hsq : (conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ) ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, div_pow, conicAngleSpeed_sq, div_le_one (by positivity)]
    linarith [sq_nonneg (conicRadius p e ω θ)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)

/-- Cosine of the relative tangent angle `Φ(θ) - θ`: `cos(Φ(θ) - θ) = ṙ(θ) / s(θ)`. -/
lemma cos_conicTangentAngle_sub {p e ω θ : ℝ} (hr : conicRadius p e ω θ ≠ 0) :
    Real.cos (conicTangentAngle p e ω θ - θ) =
      conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ := by
  have hab := abs_le.mp (abs_derivRadius_div_angleSpeed_le_one hr)
  rw [conicTangentAngle_def, add_sub_cancel_left]
  exact Real.cos_arccos hab.1 hab.2

private lemma sqrt_one_sub_derivRadius_div_angleSpeed_sq {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 0 < 1 + e * Real.cos (θ - ω)) :
    Real.sqrt (1 - (conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ) ^ 2) =
      conicRadius p e ω θ / conicAngleSpeed p e ω θ := by
  have hr_pos : 0 < conicRadius p e ω θ := conicRadius_pos hp hden
  have hs_pos : 0 < conicAngleSpeed p e ω θ := conicAngleSpeed_pos_of_radius_ne_zero hr_pos.ne'
  have hsub : 1 - (conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ) ^ 2 =
      (conicRadius p e ω θ / conicAngleSpeed p e ω θ) ^ 2 := by
    have hsq := conicAngleSpeed_sq p e ω θ
    field_simp [hs_pos.ne']
    linarith [hsq]
  rw [hsub, Real.sqrt_sq (div_nonneg hr_pos.le hs_pos.le)]

/-- Sine of the relative tangent angle `Φ(θ) - θ`: `sin(Φ(θ) - θ) = r(θ) / s(θ)`. -/
theorem sin_conicTangentAngle_sub {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 0 < 1 + e * Real.cos (θ - ω)) :
    Real.sin (conicTangentAngle p e ω θ - θ) =
      conicRadius p e ω θ / conicAngleSpeed p e ω θ := by
  rw [conicTangentAngle_def, add_sub_cancel_left, Real.sin_arccos,
    sqrt_one_sub_derivRadius_div_angleSpeed_sq hp hden]

/-- Complex radial-tangent polar factorization `ṙ(θ) + i r(θ) = s(θ) exp(i (Φ(θ) - θ))`. -/
theorem conicDerivRadius_add_conicRadius_mul_I {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 0 < 1 + e * Real.cos (θ - ω)) :
    (conicDerivRadius p e ω θ : ℂ) + (conicRadius p e ω θ : ℂ) * Complex.I =
      (conicAngleSpeed p e ω θ : ℂ) *
        Complex.exp (((conicTangentAngle p e ω θ - θ : ℝ) : ℂ) * Complex.I) := by
  have hr_pos : 0 < conicRadius p e ω θ := conicRadius_pos hp hden
  have hs_pos : 0 < conicAngleSpeed p e ω θ := conicAngleSpeed_pos_of_radius_ne_zero hr_pos.ne'
  rw [Complex.exp_ofReal_mul_I, cos_conicTangentAngle_sub hr_pos.ne',
    sin_conicTangentAngle_sub hp hden]
  push_cast
  have hs_ne : (conicAngleSpeed p e ω θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  field_simp [hs_ne]

/-- Polar velocity formula `q̇(θ) = s(θ) exp(i Φ(θ))` for the complex conic curve. -/
theorem hasDerivAt_conicComplexPos_polar {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 0 < 1 + e * Real.cos (θ - ω)) :
    HasDerivAt (conicComplexPos p e ω)
      ((conicAngleSpeed p e ω θ : ℂ) * Complex.exp ((conicTangentAngle p e ω θ : ℂ) * Complex.I))
      θ := by
  refine (hasDerivAt_conicComplexPos hp.ne' hden.ne').congr_deriv ?_
  rw [conicDerivRadius_add_conicRadius_mul_I hp hden, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Trigonometric quotient formula for `r(θ) / s(θ)`. -/
theorem conicRadius_div_conicAngleSpeed {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 0 < 1 + e * Real.cos (θ - ω)) :
    conicRadius p e ω θ / conicAngleSpeed p e ω θ =
      1 / Real.sqrt (e ^ 2 * Real.sin (θ - ω) ^ 2 / (1 + e * Real.cos (θ - ω)) ^ 2 + 1) := by
  have hr_pos : 0 < conicRadius p e ω θ := conicRadius_pos hp hden
  have hratio := conicDerivRadius_div_conicRadius hp.ne' hden.ne'
  have hrad : conicDerivRadius p e ω θ ^ 2 + conicRadius p e ω θ ^ 2 =
      conicRadius p e ω θ ^ 2 *
        (e ^ 2 * Real.sin (θ - ω) ^ 2 / (1 + e * Real.cos (θ - ω)) ^ 2 + 1) := by
    have hsq : (conicDerivRadius p e ω θ / conicRadius p e ω θ) ^ 2 =
        e ^ 2 * Real.sin (θ - ω) ^ 2 / (1 + e * Real.cos (θ - ω)) ^ 2 := by
      rw [hratio]; field_simp [hden.ne']
    rw [← hsq]
    field_simp [hr_pos.ne']
  have hs_eq : conicAngleSpeed p e ω θ = conicRadius p e ω θ *
      Real.sqrt (e ^ 2 * Real.sin (θ - ω) ^ 2 / (1 + e * Real.cos (θ - ω)) ^ 2 + 1) := by
    rw [conicAngleSpeed_def, hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr_pos.le]
  have hsqrt_pos :
      0 < Real.sqrt (e ^ 2 * Real.sin (θ - ω) ^ 2 / (1 + e * Real.cos (θ - ω)) ^ 2 + 1) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [hs_eq]
  field_simp [hr_pos.ne', hsqrt_pos.ne']

/-- Sign equivalence `0 ≤ ṙ(θ) ↔ 0 ≤ e sin(θ - ω)` when `0 < p` and `1 + e cos(θ - ω) ≠ 0`. -/
lemma conicDerivRadius_nonneg_iff {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 1 + e * Real.cos (θ - ω) ≠ 0) :
    0 ≤ conicDerivRadius p e ω θ ↔ 0 ≤ e * Real.sin (θ - ω) := by
  have hr_ne : conicRadius p e ω θ ≠ 0 := conicRadius_ne_zero hp.ne' hden
  have hfac : conicDerivRadius p e ω θ =
      (conicRadius p e ω θ ^ 2 / p) * (e * Real.sin (θ - ω)) := by
    rw [conicDerivRadius_def]; ring
  have hc_pos : 0 < conicRadius p e ω θ ^ 2 / p := div_pos (sq_pos_of_ne_zero hr_ne) hp
  rw [hfac]
  exact mul_nonneg_iff_of_pos_left hc_pos

/-- Sign equivalence `ṙ(θ) ≤ 0 ↔ e sin(θ - ω) ≤ 0` when `0 < p` and `1 + e cos(θ - ω) ≠ 0`. -/
lemma conicDerivRadius_nonpos_iff {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 1 + e * Real.cos (θ - ω) ≠ 0) :
    conicDerivRadius p e ω θ ≤ 0 ↔ e * Real.sin (θ - ω) ≤ 0 := by
  have hr_ne : conicRadius p e ω θ ≠ 0 := conicRadius_ne_zero hp.ne' hden
  have hfac : conicDerivRadius p e ω θ =
      (conicRadius p e ω θ ^ 2 / p) * (e * Real.sin (θ - ω)) := by
    rw [conicDerivRadius_def]; ring
  have hc_pos : 0 < conicRadius p e ω θ ^ 2 / p := div_pos (sq_pos_of_ne_zero hr_ne) hp
  rw [hfac]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hc_pos,
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc_pos.le h⟩

/-- First-quadrant branch `Φ(θ) = θ + arcsin(r(θ) / s(θ))` when `0 ≤ ṙ(θ)`. -/
theorem conicTangentAngle_eq_add_arcsin {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 0 < 1 + e * Real.cos (θ - ω)) (hdr : 0 ≤ conicDerivRadius p e ω θ) :
    conicTangentAngle p e ω θ =
      θ + Real.arcsin (conicRadius p e ω θ / conicAngleSpeed p e ω θ) := by
  have hs_nonneg : 0 ≤ conicAngleSpeed p e ω θ := conicAngleSpeed_nonneg p e ω θ
  have hx_nonneg : 0 ≤ conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ :=
    div_nonneg hdr hs_nonneg
  rw [conicTangentAngle_def, Real.arccos_eq_arcsin hx_nonneg,
    sqrt_one_sub_derivRadius_div_angleSpeed_sq hp hden]

/-- Second-quadrant branch `Φ(θ) = θ + π - arcsin(r(θ) / s(θ))` when `ṙ(θ) ≤ 0`. -/
theorem conicTangentAngle_eq_add_pi_sub_arcsin {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 0 < 1 + e * Real.cos (θ - ω)) (hdr : conicDerivRadius p e ω θ ≤ 0) :
    conicTangentAngle p e ω θ =
      θ + Real.pi - Real.arcsin (conicRadius p e ω θ / conicAngleSpeed p e ω θ) := by
  have hs_nonneg : 0 ≤ conicAngleSpeed p e ω θ := conicAngleSpeed_nonneg p e ω θ
  have hx_nonpos : conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hdr hs_nonneg
  have hneg_nonneg : 0 ≤ -(conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ) :=
    neg_nonneg.mpr hx_nonpos
  have harccos : Real.arccos (conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ) =
      Real.pi - Real.arcsin (conicRadius p e ω θ / conicAngleSpeed p e ω θ) := by
    conv_lhs => rw [← neg_neg (conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ)]
    rw [Real.arccos_neg, Real.arccos_eq_arcsin hneg_nonneg, neg_sq,
      sqrt_one_sub_derivRadius_div_angleSpeed_sq hp hden]
  rw [conicTangentAngle_def, harccos, add_sub_assoc]

/-- Trigonometric form of the first-quadrant tangent-angle branch when `0 ≤ e sin(θ - ω)`. -/
theorem conicTangentAngle_eq_add_arcsin_trig {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 0 < 1 + e * Real.cos (θ - ω)) (hesin : 0 ≤ e * Real.sin (θ - ω)) :
    conicTangentAngle p e ω θ =
      θ + Real.arcsin
        (1 / Real.sqrt (e ^ 2 * Real.sin (θ - ω) ^ 2 / (1 + e * Real.cos (θ - ω)) ^ 2 + 1)) := by
  rw [conicTangentAngle_eq_add_arcsin hp hden
      ((conicDerivRadius_nonneg_iff hp hden.ne').mpr hesin),
    conicRadius_div_conicAngleSpeed hp hden]

/-- Trigonometric form of the second-quadrant tangent-angle branch when `e sin(θ - ω) ≤ 0`. -/
theorem conicTangentAngle_eq_add_pi_sub_arcsin_trig {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 0 < 1 + e * Real.cos (θ - ω)) (hesin : e * Real.sin (θ - ω) ≤ 0) :
    conicTangentAngle p e ω θ =
      θ + Real.pi - Real.arcsin
        (1 / Real.sqrt (e ^ 2 * Real.sin (θ - ω) ^ 2 / (1 + e * Real.cos (θ - ω)) ^ 2 + 1)) := by
  rw [conicTangentAngle_eq_add_pi_sub_arcsin hp hden
    ((conicDerivRadius_nonpos_iff hp hden.ne').mpr hesin),
    conicRadius_div_conicAngleSpeed hp hden]

/-- For a circular orbit (`e = 0`, `p ≠ 0`), the tangent angle is `θ + π / 2`. -/
lemma conicTangentAngle_zero_ecc {p : ℝ} (hp : p ≠ 0) (ω θ : ℝ) :
    conicTangentAngle p 0 ω θ = θ + Real.pi / 2 := by
  have _ := hp
  have hdr : conicDerivRadius p 0 ω θ = 0 := by simp [conicDerivRadius_def]
  rw [conicTangentAngle_def, hdr, zero_div, Real.arccos_zero]

end TangentAngle

/-! ### Orbital energy, vis-viva speed, Kepler velocity match, and patch `Δv` -/

section VisVivaAndDeltaV

/-- Conic orbital specific mechanical energy `E = μ (e^2 - 1) / (2 p)`. -/
@[nolint defsWithUnderscore]
noncomputable def conicOrbitalEnergy (μ p e : ℝ) : ℝ :=
  μ * (e ^ 2 - 1) / (2 * p)

/-- Definitional formula for `conicOrbitalEnergy`. -/
lemma conicOrbitalEnergy_def (μ p e : ℝ) :
    conicOrbitalEnergy μ p e = μ * (e ^ 2 - 1) / (2 * p) := by rfl

/-- Bridge to `Dynamics.specificEnergy`: for any state `(r, v)` with `μ ≠ 0`, `r ≠ 0`, and
`specificAngMom r v ≠ 0`, `Dynamics.specificEnergy μ r v = conicOrbitalEnergy μ p e`. -/
theorem specificEnergy_eq_conicOrbitalEnergy {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) (hh : Dynamics.specificAngMom r v ≠ 0) :
    Dynamics.specificEnergy μ r v =
      conicOrbitalEnergy μ (Dynamics.orbitalParameter μ r v) (Dynamics.eccentricity μ r v) := by
  have he2 := Dynamics.eccentricity_sq_eq_one_add_specificEnergy (v := v) hμ hr
  rw [conicOrbitalEnergy_def, Dynamics.orbitalParameter_def, he2]
  field_simp [hμ, hh]
  ring

/-- Repaired vis-viva orbital speed `s(μ, p, e, r) = √(μ ((e^2 - 1)/p + 2/r))`. -/
@[nolint defsWithUnderscore]
noncomputable def conicSpeed (μ p e r : ℝ) : ℝ :=
  Real.sqrt (μ * ((e ^ 2 - 1) / p + 2 / r))

/-- Definitional formula for `conicSpeed`. -/
lemma conicSpeed_def (μ p e r : ℝ) :
    conicSpeed μ p e r = Real.sqrt (μ * ((e ^ 2 - 1) / p + 2 / r)) := by rfl

/-- Nonnegativity of `conicSpeed`. -/
lemma conicSpeed_nonneg (μ p e r : ℝ) : 0 ≤ conicSpeed μ p e r :=
  Real.sqrt_nonneg _

/-- Energy form `conicSpeed μ p e r = √(2 (E + μ / r))` of the vis-viva formula. -/
theorem conicSpeed_eq_sqrt_two_mul_energy {μ p e r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) :
    conicSpeed μ p e r = Real.sqrt (2 * (conicOrbitalEnergy μ p e + μ / r)) := by
  rw [conicSpeed_def, conicOrbitalEnergy_def]
  congr 1
  field_simp [hp, hr]

/-- Exact vis-viva speed match: for `0 < μ`, `r ≠ 0`, and `specificAngMom r v ≠ 0`,
`‖v‖ = conicSpeed μ (orbitalParameter μ r v) (eccentricity μ r v) ‖r‖`. -/
theorem norm_vel_eq_conicSpeed {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : 0 < μ) (hr : r ≠ 0) (hh : Dynamics.specificAngMom r v ≠ 0) :
    ‖v‖ = conicSpeed μ (Dynamics.orbitalParameter μ r v) (Dynamics.eccentricity μ r v) ‖r‖ := by
  have hp_ne : Dynamics.orbitalParameter μ r v ≠ 0 := by
    rw [Dynamics.orbitalParameter_def]
    exact div_ne_zero (pow_ne_zero 2 hh) hμ.ne'
  have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hv2 : ‖v‖ ^ 2 = 2 * (Dynamics.specificEnergy μ r v + μ / ‖r‖) := by
    rw [Dynamics.specificEnergy_def]; ring
  rw [← Real.sqrt_sq (norm_nonneg v), hv2, specificEnergy_eq_conicOrbitalEnergy hμ.ne' hr hh,
    conicSpeed_eq_sqrt_two_mul_energy hp_ne hr_ne]

/-- Polar Cartesian velocity `s(r) (cos Φ, sin Φ)` on the conic `(p, e, ω)` at polar angle `θ`. -/
@[nolint defsWithUnderscore]
noncomputable def conicVelocityPolar (μ p e ω θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  conicSpeed μ p e (conicRadius p e ω θ) •
    !₂[Real.cos (conicTangentAngle p e ω θ), Real.sin (conicTangentAngle p e ω θ)]

/-- Definitional formula for `conicVelocityPolar`. -/
lemma conicVelocityPolar_def (μ p e ω θ : ℝ) :
    conicVelocityPolar μ p e ω θ = conicSpeed μ p e (conicRadius p e ω θ) •
      !₂[Real.cos (conicTangentAngle p e ω θ), Real.sin (conicTangentAngle p e ω θ)] := by rfl

/-- Zeroth coordinate of `conicVelocityPolar`. -/
@[simp, grind =]
lemma conicVelocityPolar_apply_zero (μ p e ω θ : ℝ) :
    conicVelocityPolar μ p e ω θ 0 =
      conicSpeed μ p e (conicRadius p e ω θ) * Real.cos (conicTangentAngle p e ω θ) := by rfl

/-- First coordinate of `conicVelocityPolar`. -/
@[simp, grind =]
lemma conicVelocityPolar_apply_one (μ p e ω θ : ℝ) :
    conicVelocityPolar μ p e ω θ 1 =
      conicSpeed μ p e (conicRadius p e ω θ) * Real.sin (conicTangentAngle p e ω θ) := by rfl

/-- Euclidean norm of `conicVelocityPolar` equals `conicSpeed`. -/
@[simp, grind =]
theorem norm_conicVelocityPolar (μ p e ω θ : ℝ) :
    ‖conicVelocityPolar μ p e ω θ‖ = conicSpeed μ p e (conicRadius p e ω θ) := by
  have hunit : ‖(!₂[Real.cos (conicTangentAngle p e ω θ),
      Real.sin (conicTangentAngle p e ω θ)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  rw [conicVelocityPolar_def, norm_smul, Real.norm_of_nonneg (conicSpeed_nonneg _ _ _ _), hunit,
    mul_one]

/-- Specialization of `conicVelocityPolar` to a circular orbit (`e = 0`, `0 < p`). -/
theorem conicVelocityPolar_zero_ecc {μ p ω θ : ℝ} (hp : 0 < p) :
    conicVelocityPolar μ p 0 ω θ = Real.sqrt (μ / p) • !₂[-Real.sin θ, Real.cos θ] := by
  have hrad : conicRadius p 0 ω θ = p := by simp [conicRadius_def]
  have hspd : conicSpeed μ p 0 p = Real.sqrt (μ / p) := by
    rw [conicSpeed_def]
    congr 1
    field_simp [hp.ne']
    ring
  rw [conicVelocityPolar_def, hrad, hspd, conicTangentAngle_zero_ecc hp.ne' ω θ,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma unit_tangent_frame_decomp {p e ω θ : ℝ} (hp : 0 < p)
    (hden : 0 < 1 + e * Real.cos (θ - ω)) :
    !₂[Real.cos (conicTangentAngle p e ω θ), Real.sin (conicTangentAngle p e ω θ)] =
      (conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ) • !₂[Real.cos θ, Real.sin θ] +
        (conicRadius p e ω θ / conicAngleSpeed p e ω θ) • !₂[-Real.sin θ, Real.cos θ] := by
  have hr_ne : conicRadius p e ω θ ≠ 0 := (conicRadius_pos hp hden).ne'
  have hc := cos_conicTangentAngle_sub hr_ne
  have hs := sin_conicTangentAngle_sub hp hden
  have hsplit : conicTangentAngle p e ω θ = θ + (conicTangentAngle p e ω θ - θ) := by ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, mul_neg]
    rw [hsplit, Real.cos_add, hc, hs]; ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hsplit, Real.sin_add, hc, hs]; ring

/-- **Exact Kepler trajectory velocity match**: along an unperturbed Kepler trajectory `(q, v)`,
the Cartesian velocity `v t` at any `t ∈ I` with `0 < μ` and `0 < specificAngMom (q t) (v t)`
equals `conicVelocityPolar μ p e ω θ`. -/
theorem kepler_velocity_eq_conicVelocityPolar
    {μ : ℝ} {q v : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {t p e ω θ : ℝ}
    (hsol : Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) I) (ht : t ∈ I)
    (hμ : 0 < μ) (hh : 0 < Dynamics.specificAngMom (q t) (v t))
    (hp : p = Dynamics.orbitalParameter μ (q t) (v t))
    (he : e = Dynamics.eccentricity μ (q t) (v t))
    (hθ : ‖q t‖⁻¹ • q t = !₂[Real.cos θ, Real.sin θ])
    (hω : Dynamics.eccentricityVec μ (q t) (v t) = e • !₂[Real.cos ω, Real.sin ω]) :
    v t = conicVelocityPolar μ p e ω θ := by
  have hq_ne : q t ≠ 0 := hsol.ne_zero ht
  have hp_pos : 0 < p := by
    rw [hp, Dynamics.orbitalParameter_def]
    exact div_pos (sq_pos_of_ne_zero hh.ne') hμ
  have hcos_e : Dynamics.eccentricityCos μ (q t) (v t) = e * Real.cos (θ - ω) := by
    by_cases he0 : e = 0
    · rw [he0, zero_mul, Dynamics.eccentricityCos_def, hω, he0, zero_smul, inner_zero_left,
        zero_div]
    · have he_vec_ne : Dynamics.eccentricityVec μ (q t) (v t) ≠ 0 :=
        (Dynamics.eccentricity_eq_zero_iff μ (q t) (v t)).not.mp (by rwa [← he])
      have hω_unit : ‖Dynamics.eccentricityVec μ (q t) (v t)‖⁻¹ •
          Dynamics.eccentricityVec μ (q t) (v t) = !₂[Real.cos ω, Real.sin ω] := by
        rw [← Dynamics.eccentricity_def, ← he, hω, smul_smul, inv_mul_cancel₀ he0, one_smul]
      simpa [← he] using Dynamics.eccentricityCos_eq_mul_cos_of_trueAnomaly he_vec_ne hω_unit hθ
  have hsin_e : Dynamics.eccentricitySin μ (q t) (v t) = e * Real.sin (θ - ω) := by
    by_cases he0 : e = 0
    · rw [he0, zero_mul, Dynamics.eccentricitySin_def, hω, he0, zero_smul,
        Dynamics.planarCross_zero_left, zero_div]
    · have he_vec_ne : Dynamics.eccentricityVec μ (q t) (v t) ≠ 0 :=
        (Dynamics.eccentricity_eq_zero_iff μ (q t) (v t)).not.mp (by rwa [← he])
      have hω_unit : ‖Dynamics.eccentricityVec μ (q t) (v t)‖⁻¹ •
          Dynamics.eccentricityVec μ (q t) (v t) = !₂[Real.cos ω, Real.sin ω] := by
        rw [← Dynamics.eccentricity_def, ← he, hω, smul_smul, inv_mul_cancel₀ he0, one_smul]
      simpa [← he] using Dynamics.eccentricitySin_eq_mul_sin_of_trueAnomaly he_vec_ne hω_unit hθ
  have hden_pos : 0 < 1 + e * Real.cos (θ - ω) := by
    rw [← hcos_e]
    exact Dynamics.one_add_eccentricityCos_pos hμ hq_ne hh.ne'
  have hnorm_q : ‖q t‖ = conicRadius p e ω θ := by
    have hmul := Dynamics.norm_mul_one_add_eccentricityCos (v := v t) hμ.ne' hq_ne
    rw [hcos_e, ← hp] at hmul
    rw [conicRadius_def, ← hmul, mul_div_cancel_right₀ _ hden_pos.ne']
  set r := conicRadius p e ω θ
  set r' := conicDerivRadius p e ω θ
  set s := conicAngleSpeed p e ω θ
  set h := Dynamics.specificAngMom (q t) (v t)
  have hr_pos : 0 < r := conicRadius_pos hp_pos hden_pos
  have hs_pos : 0 < s := conicAngleSpeed_pos_of_radius_ne_zero hr_pos.ne'
  have hp_eq : p = h ^ 2 / μ := by rw [hp, Dynamics.orbitalParameter_def]
  have hr_den : 1 + e * Real.cos (θ - ω) = p / r := by
    rw [show r = conicRadius p e ω θ from rfl, conicRadius_def]
    field_simp [hden_pos.ne']
  have hrv : ⟪q t, v t⟫_ℝ / ‖q t‖ = (h / r ^ 2) * r' := by
    rw [Dynamics.radial_velocity_eq hμ.ne' hq_ne hh.ne', hsin_e]
    have hratio := conicDerivRadius_div_conicRadius hp_pos.ne' hden_pos.ne'
    change (μ / h) * (e * Real.sin (θ - ω)) = (h / r ^ 2) * r'
    have hr' : r' = r * (e * Real.sin (θ - ω)) / (1 + e * Real.cos (θ - ω)) := by
      have hm := congrArg (· * r) hratio
      rw [div_mul_cancel₀ _ hr_pos.ne'] at hm
      change r' = _ at hm
      rw [hm]
      ring
    rw [hr', hr_den, hp_eq]
    field_simp [hμ.ne', hh.ne', hr_pos.ne']
  have hcross : Dynamics.planarCross (q t) (v t) / ‖q t‖ = (h / r ^ 2) * r := by
    rw [← Dynamics.specificAngMom_def, hnorm_q]
    change h / r = (h / r ^ 2) * r
    field_simp [hr_pos.ne']
  have hrot_θ : ‖q t‖⁻¹ • Dynamics.rot90 (q t) = !₂[-Real.sin θ, Real.cos θ] := by
    rw [← map_smul, hθ]
    ext i
    fin_cases i <;> simp [Dynamics.rot90_apply_zero, Dynamics.rot90_apply_one]
  have hv_decomp : v t = ((h / r ^ 2) * r') • !₂[Real.cos θ, Real.sin θ] +
      ((h / r ^ 2) * r) • !₂[-Real.sin θ, Real.cos θ] := by
    conv_lhs => rw [Dynamics.ortho_decomp_unit hq_ne (v t), hrv, hcross, hθ, hrot_θ]
  have hspd : conicSpeed μ p e r = (h / r ^ 2) * s := by
    have hv_norm : ‖v t‖ = conicSpeed μ p e r := by
      rw [← hnorm_q, hp, he]
      exact norm_vel_eq_conicSpeed hμ hq_ne hh.ne'
    rw [← hv_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), hv_decomp,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, conicAngleSpeed_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hcos_sin : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linear_combination ((h / r ^ 2) ^ 2 * r' ^ 2 + (h / r ^ 2) ^ 2 * r ^ 2) * hcos_sin
  rw [conicVelocityPolar_def, hspd, unit_tangent_frame_decomp hp_pos hden_pos, hv_decomp,
    smul_add, smul_smul, smul_smul]
  congr 2
  · change h / r ^ 2 * r' = h / r ^ 2 * s * (r' / s); field_simp [hs_pos.ne']
  · change h / r ^ 2 * r = h / r ^ 2 * s * (r / s); field_simp [hs_pos.ne']

/-- Circular-orbit Kepler velocity specialization (`eccentricity = 0`). -/
theorem kepler_velocity_eq_circular
    {μ : ℝ} {q v : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {t p θ : ℝ}
    (hsol : Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) I) (ht : t ∈ I)
    (hμ : 0 < μ) (hh : 0 < Dynamics.specificAngMom (q t) (v t))
    (hp : p = Dynamics.orbitalParameter μ (q t) (v t))
    (he : Dynamics.eccentricity μ (q t) (v t) = 0)
    (hθ : ‖q t‖⁻¹ • q t = !₂[Real.cos θ, Real.sin θ]) :
    v t = Real.sqrt (μ / p) • !₂[-Real.sin θ, Real.cos θ] := by
  have hp_pos : 0 < p := by
    rw [hp, Dynamics.orbitalParameter_def]
    exact div_pos (sq_pos_of_ne_zero hh.ne') hμ
  have he_vec :
      Dynamics.eccentricityVec μ (q t) (v t) = (0 : ℝ) • !₂[Real.cos 0, Real.sin 0] := by
    rw [zero_smul, ← Dynamics.eccentricity_eq_zero_iff]
    exact he
  have hmatch := kepler_velocity_eq_conicVelocityPolar hsol ht hμ hh hp he.symm hθ he_vec
  rwa [conicVelocityPolar_zero_ecc hp_pos] at hmatch

/-- Impulse vector `Δv = v₂ - v₁` at a patch point `(r, θ)` between incoming `(p₁, e₁, ω₁)` and
outgoing `(p₂, e₂, ω₂)` conics. -/
@[nolint defsWithUnderscore]
noncomputable def patchDeltaV (μ p₁ e₁ ω₁ p₂ e₂ ω₂ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  conicVelocityPolar μ p₂ e₂ ω₂ θ - conicVelocityPolar μ p₁ e₁ ω₁ θ

/-- Definitional formula for `patchDeltaV`. -/
lemma patchDeltaV_def (μ p₁ e₁ ω₁ p₂ e₂ ω₂ θ : ℝ) :
    patchDeltaV μ p₁ e₁ ω₁ p₂ e₂ ω₂ θ =
      conicVelocityPolar μ p₂ e₂ ω₂ θ - conicVelocityPolar μ p₁ e₁ ω₁ θ := by rfl

/-- Cosine-law norm squared `‖Δv‖^2 = s₁^2 + s₂^2 - 2 s₁ s₂ cos(Φ₂ - Φ₁)` for `patchDeltaV`. -/
theorem norm_sq_patchDeltaV (μ p₁ e₁ ω₁ p₂ e₂ ω₂ θ : ℝ) :
    ‖patchDeltaV μ p₁ e₁ ω₁ p₂ e₂ ω₂ θ‖ ^ 2 =
      conicSpeed μ p₁ e₁ (conicRadius p₁ e₁ ω₁ θ) ^ 2 +
        conicSpeed μ p₂ e₂ (conicRadius p₂ e₂ ω₂ θ) ^ 2 -
        2 * conicSpeed μ p₁ e₁ (conicRadius p₁ e₁ ω₁ θ) *
          conicSpeed μ p₂ e₂ (conicRadius p₂ e₂ ω₂ θ) *
          Real.cos (conicTangentAngle p₂ e₂ ω₂ θ - conicTangentAngle p₁ e₁ ω₁ θ) := by
  rw [patchDeltaV_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, conicVelocityPolar_apply_zero, conicVelocityPolar_apply_one]
  set s₁ := conicSpeed μ p₁ e₁ (conicRadius p₁ e₁ ω₁ θ)
  set s₂ := conicSpeed μ p₂ e₂ (conicRadius p₂ e₂ ω₂ θ)
  set φ₁ := conicTangentAngle p₁ e₁ ω₁ θ
  set φ₂ := conicTangentAngle p₂ e₂ ω₂ θ
  have h1 : Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₁
  have h2 : Real.cos φ₂ ^ 2 + Real.sin φ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₂
  rw [Real.cos_sub]
  linear_combination s₁ ^ 2 * h1 + s₂ ^ 2 * h2

end VisVivaAndDeltaV

/-! ### Outward spiral patched conics and Figure 10 (`main.tex:1054-1061`) witnesses -/

section OutwardSpiral

/-- Scale parameter `p_k = γ^k p₀` of the `k`-th arc in an outward spiral patched conic. -/
@[nolint defsWithUnderscore]
def spiralParam (γ p₀ : ℝ) (k : ℕ) : ℝ :=
  γ ^ k * p₀

/-- Definitional formula for `spiralParam`. -/
lemma spiralParam_def (γ p₀ : ℝ) (k : ℕ) : spiralParam γ p₀ k = γ ^ k * p₀ := by rfl

/-- Zeroth spiral scale parameter equals `p₀`. -/
@[simp, grind =]
lemma spiralParam_zero (γ p₀ : ℝ) : spiralParam γ p₀ 0 = p₀ := by
  simp [spiralParam_def]

/-- Recurrence `spiralParam γ p₀ (k + 1) = γ * spiralParam γ p₀ k`. -/
@[simp, grind =]
lemma spiralParam_succ (γ p₀ : ℝ) (k : ℕ) :
    spiralParam γ p₀ (k + 1) = γ * spiralParam γ p₀ k := by
  simp only [spiralParam_def, pow_succ']
  ring

/-- Argument of periapse `ω_k = ω₀ + k Δν` of the `k`-th arc in an outward spiral patched
conic. -/
@[nolint defsWithUnderscore]
def spiralOmega (ω₀ Δν : ℝ) (k : ℕ) : ℝ :=
  ω₀ + (k : ℝ) * Δν

/-- Definitional formula for `spiralOmega`. -/
lemma spiralOmega_def (ω₀ Δν : ℝ) (k : ℕ) : spiralOmega ω₀ Δν k = ω₀ + (k : ℝ) * Δν := by rfl

/-- Zeroth spiral argument of periapse equals `ω₀`. -/
@[simp, grind =]
lemma spiralOmega_zero (ω₀ Δν : ℝ) : spiralOmega ω₀ Δν 0 = ω₀ := by
  simp [spiralOmega_def]

/-- Recurrence `spiralOmega ω₀ Δν (k + 1) = spiralOmega ω₀ Δν k + Δν`. -/
@[simp, grind =]
lemma spiralOmega_succ (ω₀ Δν : ℝ) (k : ℕ) :
    spiralOmega ω₀ Δν (k + 1) = spiralOmega ω₀ Δν k + Δν := by
  simp only [spiralOmega_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Scaling-and-rotation invariance of the spiral conic radius at angle `θ + k Δν`. -/
lemma conicRadius_spiral (γ p₀ e₀ ω₀ Δν : ℝ) (k : ℕ) (θ : ℝ) :
    conicRadius (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (θ + (k : ℝ) * Δν) =
      γ ^ k * conicRadius p₀ e₀ ω₀ θ := by
  rw [spiralParam_def, spiralOmega_def, conicRadius_def, conicRadius_def]
  have hang : θ + (k : ℝ) * Δν - (ω₀ + (k : ℝ) * Δν) = θ - ω₀ := by ring
  rw [hang, mul_div_assoc]

/-- Start radius of arc `k` in an outward spiral equals `γ^k`. -/
theorem conicRadius_spiral_start {γ p₀ e₀ ω₀ Δν α : ℝ}
    (h₀ : conicRadius p₀ e₀ ω₀ α = 1) (k : ℕ) :
    conicRadius (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (α + (k : ℝ) * Δν) = γ ^ k := by
  rw [conicRadius_spiral, h₀, mul_one]

/-- End radius of arc `k` in an outward spiral equals `γ^(k + 1)`. -/
theorem conicRadius_spiral_end {γ p₀ e₀ ω₀ Δν α : ℝ}
    (h₁ : conicRadius p₀ e₀ ω₀ (α + Δν) = γ) (k : ℕ) :
    conicRadius (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (α + (k + 1) * Δν) =
      γ ^ (k + 1) := by
  have hang : α + ((k : ℝ) + 1) * Δν = (α + Δν) + (k : ℝ) * Δν := by ring
  rw [hang, conicRadius_spiral, h₁, pow_succ]

/-- Consecutive outward-spiral arcs meet at the exact same Cartesian point `conicPoint` at every
patch point `k + 1`. -/
theorem conicPoint_spiral_patch {γ p₀ e₀ ω₀ Δν α : ℝ}
    (h₀ : conicRadius p₀ e₀ ω₀ α = 1) (h₁ : conicRadius p₀ e₀ ω₀ (α + Δν) = γ) (k : ℕ) :
    conicPoint (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (α + (k + 1) * Δν) =
      conicPoint (spiralParam γ p₀ (k + 1)) e₀ (spiralOmega ω₀ Δν (k + 1))
        (α + (k + 1) * Δν) := by
  have hstart := conicRadius_spiral_start (γ := γ) (ω₀ := ω₀) (Δν := Δν) h₀ (k + 1)
  push_cast at hstart
  rw [conicPoint_def, conicPoint_def, conicRadius_spiral_end h₁ k, hstart]

private lemma conicSpeed_spiral (μ : ℝ) {γ p₀ : ℝ} (hγ : 0 ≤ γ) (e₀ r : ℝ) (k : ℕ) :
    conicSpeed μ (spiralParam γ p₀ k) e₀ (γ ^ k * r) =
      (Real.sqrt γ)⁻¹ ^ k * conicSpeed μ p₀ e₀ r := by
  rw [conicSpeed_def, conicSpeed_def, spiralParam_def]
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · cases k with
    | zero => simp
    | succ k' => simp [Real.sqrt_zero, pow_succ]
  have hpow_ne : γ ^ k ≠ 0 := pow_ne_zero k hγ_pos.ne'
  have hsq : ((Real.sqrt γ)⁻¹ ^ k) ^ 2 = (γ ^ k)⁻¹ := by
    rw [← pow_mul, mul_comm k 2, pow_mul, inv_pow, Real.sq_sqrt hγ_pos.le, inv_pow]
  have hrad : μ * ((e₀ ^ 2 - 1) / (γ ^ k * p₀) + 2 / (γ ^ k * r)) =
      ((Real.sqrt γ)⁻¹ ^ k) ^ 2 * (μ * ((e₀ ^ 2 - 1) / p₀ + 2 / r)) := by
    rw [hsq]
    field_simp [hpow_ne]
  rw [hrad, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg γ)) _)]

private lemma conicTangentAngle_spiral {γ p₀ : ℝ} (hγ : 0 < γ) (e₀ ω₀ Δν : ℝ) (k : ℕ) (θ : ℝ) :
    conicTangentAngle (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (θ + (k : ℝ) * Δν) =
      conicTangentAngle p₀ e₀ ω₀ θ + (k : ℝ) * Δν := by
  have hpow_pos : 0 < γ ^ k := pow_pos hγ k
  have hang : θ + (k : ℝ) * Δν - (spiralOmega ω₀ Δν k) = θ - ω₀ := by
    rw [spiralOmega_def]; ring
  have hrad : conicRadius (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (θ + (k : ℝ) * Δν) =
      γ ^ k * conicRadius p₀ e₀ ω₀ θ := conicRadius_spiral γ p₀ e₀ ω₀ Δν k θ
  have hderiv : conicDerivRadius (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (θ + (k : ℝ) * Δν) =
      γ ^ k * conicDerivRadius p₀ e₀ ω₀ θ := by
    rw [conicDerivRadius_def, conicDerivRadius_def, hrad, spiralParam_def, hang]
    field_simp [hpow_pos.ne']
  have hspd : conicAngleSpeed (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (θ + (k : ℝ) * Δν) =
      γ ^ k * conicAngleSpeed p₀ e₀ ω₀ θ := by
    rw [conicAngleSpeed_def, conicAngleSpeed_def, hderiv, hrad]
    have hsq : (γ ^ k * conicDerivRadius p₀ e₀ ω₀ θ) ^ 2 + (γ ^ k * conicRadius p₀ e₀ ω₀ θ) ^ 2 =
        (γ ^ k) ^ 2 * (conicDerivRadius p₀ e₀ ω₀ θ ^ 2 + conicRadius p₀ e₀ ω₀ θ ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpow_pos.le]
  rw [conicTangentAngle_def, conicTangentAngle_def, hderiv, hspd,
    mul_div_mul_left _ _ hpow_pos.ne']
  ring

/-- **Outward-spiral patch `Δv` scaling** (`main.tex:1052`): at patch point `k + 1`
(`θ = α + (k + 1) Δν`), the impulsive velocity change magnitude scales by `(√γ)⁻¹ ^ k`
relative to the first patch point (`k = 0`). -/
theorem norm_patchDeltaV_spiral (μ : ℝ) {γ p₀ : ℝ} (hγ : 0 < γ)
    (e₀ ω₀ Δν α : ℝ) (k : ℕ) :
    ‖patchDeltaV μ (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k)
        (spiralParam γ p₀ (k + 1)) e₀ (spiralOmega ω₀ Δν (k + 1)) (α + (k + 1) * Δν)‖ =
      (Real.sqrt γ)⁻¹ ^ k *
        ‖patchDeltaV μ p₀ e₀ ω₀ (γ * p₀) e₀ (ω₀ + Δν) (α + Δν)‖ := by
  have hscale_nonneg : 0 ≤ (Real.sqrt γ)⁻¹ ^ k :=
    pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg γ)) k
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hscale_nonneg (norm_nonneg _)), mul_pow,
    norm_sq_patchDeltaV, norm_sq_patchDeltaV]
  have hang_in : α + ((k : ℝ) + 1) * Δν = (α + Δν) + (k : ℝ) * Δν := by ring
  have hang_out : α + ((k : ℝ) + 1) * Δν = α + ((k + 1 : ℕ) : ℝ) * Δν := by
    push_cast; ring
  have hr_in : conicRadius (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (α + (k + 1) * Δν) =
      γ ^ k * conicRadius p₀ e₀ ω₀ (α + Δν) := by
    rw [hang_in, conicRadius_spiral]
  have hr_out : conicRadius (spiralParam γ p₀ (k + 1)) e₀ (spiralOmega ω₀ Δν (k + 1))
      (α + (k + 1) * Δν) = γ ^ (k + 1) * conicRadius p₀ e₀ ω₀ α := by
    rw [hang_out, conicRadius_spiral]
  have hr_out0 : conicRadius (γ * p₀) e₀ (ω₀ + Δν) (α + Δν) =
      γ * conicRadius p₀ e₀ ω₀ α := by
    simpa [spiralParam_def, spiralOmega_def] using conicRadius_spiral γ p₀ e₀ ω₀ Δν 1 α
  have hs_in : conicSpeed μ (spiralParam γ p₀ k) e₀
      (conicRadius (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (α + (k + 1) * Δν)) =
      (Real.sqrt γ)⁻¹ ^ k * conicSpeed μ p₀ e₀ (conicRadius p₀ e₀ ω₀ (α + Δν)) := by
    rw [hr_in, conicSpeed_spiral μ hγ.le]
  have hs_out : conicSpeed μ (spiralParam γ p₀ (k + 1)) e₀
      (conicRadius (spiralParam γ p₀ (k + 1)) e₀ (spiralOmega ω₀ Δν (k + 1))
        (α + (k + 1) * Δν)) =
      (Real.sqrt γ)⁻¹ ^ k *
        conicSpeed μ (γ * p₀) e₀ (conicRadius (γ * p₀) e₀ (ω₀ + Δν) (α + Δν)) := by
    have hs1 : conicSpeed μ (γ * p₀) e₀ (γ * conicRadius p₀ e₀ ω₀ α) =
        (Real.sqrt γ)⁻¹ * conicSpeed μ p₀ e₀ (conicRadius p₀ e₀ ω₀ α) := by
      simpa [spiralParam_def] using
        conicSpeed_spiral μ hγ.le e₀ (conicRadius p₀ e₀ ω₀ α) 1
    rw [hr_out, hr_out0, conicSpeed_spiral μ hγ.le, hs1, pow_succ]
    ring
  have hφ_in : conicTangentAngle (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k)
      (α + (k + 1) * Δν) = conicTangentAngle p₀ e₀ ω₀ (α + Δν) + (k : ℝ) * Δν := by
    rw [hang_in, conicTangentAngle_spiral hγ]
  have hφ_out : conicTangentAngle (spiralParam γ p₀ (k + 1)) e₀ (spiralOmega ω₀ Δν (k + 1))
      (α + (k + 1) * Δν) = conicTangentAngle (γ * p₀) e₀ (ω₀ + Δν) (α + Δν) + (k : ℝ) * Δν := by
    have h1 : conicTangentAngle (spiralParam γ p₀ (k + 1)) e₀ (spiralOmega ω₀ Δν (k + 1))
        (α + (k + 1) * Δν) = conicTangentAngle p₀ e₀ ω₀ α + ((k + 1 : ℕ) : ℝ) * Δν := by
      rw [hang_out, conicTangentAngle_spiral hγ]
    have h0 : conicTangentAngle (γ * p₀) e₀ (ω₀ + Δν) (α + Δν) =
        conicTangentAngle p₀ e₀ ω₀ α + Δν := by
      simpa [spiralParam_def, spiralOmega_def] using
        conicTangentAngle_spiral hγ e₀ ω₀ Δν 1 α
    rw [h1, h0]; push_cast; ring
  have hdiff : conicTangentAngle (spiralParam γ p₀ (k + 1)) e₀ (spiralOmega ω₀ Δν (k + 1))
      (α + (k + 1) * Δν) -
      conicTangentAngle (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (α + (k + 1) * Δν) =
      conicTangentAngle (γ * p₀) e₀ (ω₀ + Δν) (α + Δν) -
        conicTangentAngle p₀ e₀ ω₀ (α + Δν) := by
    rw [hφ_out, hφ_in]; ring
  rw [hs_in, hs_out, hdiff]
  ring

/-- Concrete spiral parameter witness (`γ = 1.524`, `p₀ = 1.202`, `e₀ = 0.2385`) lies inside
`ellipticParamInterior γ`. -/
theorem fig7_spiral_mem_ellipticParamInterior :
    ((1.202 : ℝ), (0.2385 : ℝ)) ∈ ellipticParamInterior (1.524 : ℝ) := by
  rw [mem_ellipticParamInterior_iff]
  norm_num

/-- Non-vacuous exact outward-spiral witness (`γ = 2`, `Δν = 2π/3`, `p₀ = 3/2`, `e₀ = 1/2`,
`ω₀ = 0`, `α = 0`) satisfying `ellipticParamInterior`, unit start radius, target end radius `γ`,
and Cartesian continuity across all patch points. -/
theorem exact_spiral_witness :
    let γ : ℝ := 2
    let p₀ : ℝ := 3 / 2
    let e₀ : ℝ := 1 / 2
    let ω₀ : ℝ := 0
    let Δν : ℝ := 2 * Real.pi / 3
    let α : ℝ := 0
    1 < γ ∧ (p₀, e₀) ∈ ellipticParamInterior γ ∧
      conicRadius p₀ e₀ ω₀ α = 1 ∧ conicRadius p₀ e₀ ω₀ (α + Δν) = γ ∧
      ∀ k : ℕ,
        conicRadius (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (α + (k : ℝ) * Δν) = γ ^ k ∧
        conicRadius (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (α + (k + 1) * Δν) =
          γ ^ (k + 1) ∧
        conicPoint (spiralParam γ p₀ k) e₀ (spiralOmega ω₀ Δν k) (α + (k + 1) * Δν) =
          conicPoint (spiralParam γ p₀ (k + 1)) e₀ (spiralOmega ω₀ Δν (k + 1))
            (α + (k + 1) * Δν) := by
  intro γ p₀ e₀ ω₀ Δν α
  have hmem : (p₀, e₀) ∈ ellipticParamInterior γ := by
    rw [mem_ellipticParamInterior_iff]; norm_num
  have h0 : conicRadius p₀ e₀ ω₀ α = 1 := by
    rw [conicRadius_def]; dsimp only [p₀, e₀, ω₀, α]; norm_num
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have hsplit : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hsplit, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h1 : conicRadius p₀ e₀ ω₀ (α + Δν) = γ := by
    rw [conicRadius_def]
    dsimp only [p₀, e₀, ω₀, α, Δν, γ]
    rw [zero_add, sub_zero, hcos]
    norm_num
  refine ⟨by norm_num, hmem, h0, h1, fun k ↦
    ⟨conicRadius_spiral_start h0 k, conicRadius_spiral_end h1 k,
      conicPoint_spiral_patch h0 h1 k⟩⟩

end OutwardSpiral

end Papers.arxiv_2105_11577

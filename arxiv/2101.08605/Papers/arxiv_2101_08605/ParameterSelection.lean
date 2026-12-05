module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Trillet, Pierre Duysinx, Eduardo
   Fernández, "Analytical relationships for imposing minimum length scale in the robust Topology
   Optimization formulation", arXiv:2101.08605, https://arxiv.org/abs/2101.08605. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08605.ContinuousLengthScale

/-!
# Parameter Selection and Erosion/Dilation Offset Distances

Formalizes Section 4 (`sec:4`, `Article.tex:455–591`) and the maximum-size scaling relation
(`ErosionAndDilation.tex:19–24`) of Denis Trillet, Pierre Duysinx, and Eduardo Fernández,
*Note on the minimum length scale and its defining parameters* (`arXiv:2101.08605`).

## Main declarations

- `solidMinRadius` / `voidMinRadius`: dimensional minimum feature radii `r_min.Solid` and
  `r_min.Void` obtained from Table 1.
- `filterRadius_le_two_mul_solidMinRadius_iff` / `filterRadius_le_two_mul_voidMinRadius_iff`:
  exact equivalence `r_fil ≤ 2 * r_min.Solid^int ↔ 3 / 4 ≤ η_ero` and
  `r_fil ≤ 2 * r_min.Void^int ↔ η_dil ≤ 1 / 4` at `η_int = 1 / 2` (Section 4).
- `solidMinRadius_div_voidMinRadius_half`: closed-form solid-to-void length-scale ratio
  `(1 - √(1 - η_ero)) / (1 - √η_dil)` for `η_ero ≥ 3 / 4` and `η_dil ≤ 1 / 4`.
- `dilationOffset` / `erosionOffset`: offset distances `t_dil` and `t_ero` between the
  intermediate and dilated/eroded designs (Eq. 14), with positivity, symmetry
  (`t_ero = t_dil` when `η_int = 1 / 2` and `η_dil = 1 - η_ero`), and exact benchmark
  evaluation for Eq. (16a).
- `dilatedMaxSolidRadius`: maximum solid feature radius `r_max.Solid^dil = r_max.Solid^int + t_dil`
  imposed on the dilated design (`ErosionAndDilation.tex` Eq. 22).
- `determinedSystemTypo_counterexample`: refutation of the printed RHS in lines 3–4 of
  Eq. (15) (`Article.tex:568–569`).

## Source correspondence

- `sec:4` (`Article.tex:455–490`): `solidMinRadius`, `voidMinRadius`,
  `filterRadius_le_two_mul_solidMinRadius_iff`, `filterRadius_le_two_mul_voidMinRadius_iff`,
  `solidMinRadius_div_voidMinRadius_half`, `solidMinRadius_eq_voidMinRadius_of_symm`.
- `Eq:Dilation_and_Erosion` (`Article.tex:552`): `dilationOffset`, `erosionOffset`,
  `dilationOffset_pos`, `erosionOffset_pos`, `erosionOffset_eq_dilationOffset_of_symm`.
- `Eq:Threshold_rMinSolid_rMinVoid_offset` (`Article.tex:575`):
  `dilationOffset_symm_three_quarters_val`.
- `Eq:rMaxDil` (`ErosionAndDilation.tex:21`): `dilatedMaxSolidRadius`,
  `dilatedMaxSolidRadius_gt`.

## Formalization notes

- In `Article.tex:568–569` (`Eq:Determined_System`), lines 3 and 4 print `r_min.Solid^int` on
  the right-hand side instead of `t_ero` and `t_dil`; see `determinedSystemTypo_counterexample`.
-/

public section

namespace Papers.arxiv_2101_08605

noncomputable section

/-! ### Dimensional minimum solid and void feature radii -/

/-- Dimensional minimum solid feature radius
`r_min.Solid = (r_fil / 2) * solidLengthRatio η_ero η_i` predicted by Table 1
(`tab:SolidZoneCondition_v2`) for filter radius `r_fil`, erosion threshold `η_ero`, and target
projection threshold `η_i`. -/
@[expose]
def solidMinRadius (r_fil η_ero η_i : ℝ) : ℝ :=
  (r_fil / 2) * solidLengthRatio η_ero η_i

lemma solidMinRadius_def (r_fil η_ero η_i : ℝ) :
    solidMinRadius r_fil η_ero η_i = (r_fil / 2) * solidLengthRatio η_ero η_i :=
  rfl

/-- Dimensional minimum void feature radius `r_min.Void = (r_fil / 2) * voidLengthRatio η_dil η_i`
predicted by Table 1 (`tab:SolidZoneCondition_v2`) for filter radius `r_fil`, dilation threshold
`η_dil`, and target projection threshold `η_i`. -/
@[expose]
def voidMinRadius (r_fil η_dil η_i : ℝ) : ℝ :=
  (r_fil / 2) * voidLengthRatio η_dil η_i

lemma voidMinRadius_def (r_fil η_dil η_i : ℝ) :
    voidMinRadius r_fil η_dil η_i = (r_fil / 2) * voidLengthRatio η_dil η_i :=
  rfl

theorem voidMinRadius_eq_solidMinRadius_dual (r_fil η_dil η_i : ℝ) :
    voidMinRadius r_fil η_dil η_i = solidMinRadius r_fil (1 - η_dil) (1 - η_i) := by
  rw [voidMinRadius_def, solidMinRadius_def, voidLengthRatio_eq_solidLengthRatio_dual]

theorem solidMinRadius_pos {r_fil η_ero η_i : ℝ}
    (hr : 0 < r_fil) (h0 : 0 < η_i) (hi : η_i < η_ero) (h1 : η_ero < 1) :
    0 < solidMinRadius r_fil η_ero η_i := by
  rw [solidMinRadius_def]
  exact mul_pos (half_pos hr) (solidLengthRatio_pos h0 hi h1)

theorem voidMinRadius_pos {r_fil η_dil η_i : ℝ}
    (hr : 0 < r_fil) (h0 : 0 < η_dil) (hi : η_dil < η_i) (h1 : η_i < 1) :
    0 < voidMinRadius r_fil η_dil η_i := by
  rw [voidMinRadius_def]
  exact mul_pos (half_pos hr) (voidLengthRatio_pos h0 hi h1)

/-! ### Specialization at `η_int = 1 / 2` and filter radius bounds (Section 4) -/

/-- At `η_int = 1 / 2` and `3 / 4 ≤ η_ero < 1` (Zone 1), the intermediate solid radius simplifies
to `r_fil * (1 - √(1 - η_ero))`. -/
theorem solidMinRadius_half_of_ge_three_quarters (r_fil : ℝ) {η_ero : ℝ}
    (h34 : 3 / 4 ≤ η_ero) :
    solidMinRadius r_fil η_ero (1 / 2) = r_fil * (1 - Real.sqrt (1 - η_ero)) := by
  rw [solidMinRadius_def, solidLengthRatio_zone1 (by linarith) le_rfl]
  have h2 : (2 : ℝ) - 2 * (1 / 2) = 1 := by norm_num
  rw [h2, Real.sqrt_one]
  ring

/-- Explicit filter radius formula `r_fil = r_min.Solid^int / (1 - √(1 - η_ero))` at `η_int = 1 / 2`
and `3 / 4 ≤ η_ero < 1`. -/
theorem filterRadius_eq_of_ge_three_quarters (r_fil : ℝ) {η_ero : ℝ}
    (h34 : 3 / 4 ≤ η_ero) (h1 : η_ero < 1) :
    r_fil = solidMinRadius r_fil η_ero (1 / 2) / (1 - Real.sqrt (1 - η_ero)) := by
  rw [solidMinRadius_half_of_ge_three_quarters r_fil h34]
  have hs_lt : Real.sqrt (1 - η_ero) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have hden : 1 - Real.sqrt (1 - η_ero) ≠ 0 := by linarith
  exact (mul_div_cancel_right₀ r_fil hden).symm

/-- At `η_int = 1 / 2` and `1 / 2 < η_ero < 3 / 4` (Zone 2), the intermediate solid radius is
given by Row 2 of Table 1 (`r_fil * √(η_ero - 1 / 2)`). -/
theorem solidMinRadius_half_of_lt_three_quarters (r_fil : ℝ) {η_ero : ℝ}
    (h12 : 1 / 2 < η_ero) (h34 : η_ero < 3 / 4) :
    solidMinRadius r_fil η_ero (1 / 2) = r_fil * Real.sqrt (η_ero - 1 / 2) := by
  set s := Real.sqrt (1 - η_ero)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsq : s ^ 2 = 1 - η_ero := Real.sq_sqrt (by linarith)
  have hη_eq : η_ero = 1 - s ^ 2 := by nlinarith
  have hc1 : 2 * η_ero - 2 + 2 * Real.sqrt (1 - η_ero) ≤ 1 / 2 := by
    change 2 * η_ero - 2 + 2 * s ≤ 1 / 2
    rw [hη_eq]
    nlinarith
  have hc2 : 2 * η_ero - 1 ≤ (1 / 2 : ℝ) := by linarith
  rw [solidMinRadius_def, solidLengthRatio_zone2 (by linarith) (by linarith) hc1 hc2]
  ring

/-- Paper's recommendation bound (`Article.tex:461`): at `η_int = 1 / 2` (`1 / 2 < η_ero < 1`),
`r_fil ≤ 2 * r_min.Solid^int` holds if and only if `3 / 4 ≤ η_ero`. -/
theorem filterRadius_le_two_mul_solidMinRadius_iff {r_fil η_ero : ℝ}
    (hr : 0 < r_fil) (h12 : 1 / 2 < η_ero) :
    r_fil ≤ 2 * solidMinRadius r_fil η_ero (1 / 2) ↔ 3 / 4 ≤ η_ero := by
  by_cases h34 : 3 / 4 ≤ η_ero
  · refine ⟨fun _ ↦ h34, fun _ ↦ ?_⟩
    rw [solidMinRadius_half_of_ge_three_quarters r_fil h34]
    have hs_le : Real.sqrt (1 - η_ero) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · linarith
    nlinarith
  · push Not at h34
    refine ⟨fun hle ↦ False.elim ?_, fun h ↦ absurd h (not_le.mpr h34)⟩
    rw [solidMinRadius_half_of_lt_three_quarters r_fil h12 h34] at hle
    have hs_lt : Real.sqrt (η_ero - 1 / 2) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    nlinarith

/-- At `η_int = 1 / 2` and `0 < η_dil ≤ 1 / 4` (Void Zone 1), the intermediate void radius
simplifies to `r_fil * (1 - √η_dil)`. -/
theorem voidMinRadius_half_of_le_quarter (r_fil : ℝ) {η_dil : ℝ}
    (h14 : η_dil ≤ 1 / 4) :
    voidMinRadius r_fil η_dil (1 / 2) = r_fil * (1 - Real.sqrt η_dil) := by
  rw [voidMinRadius_def, voidLengthRatio_zone1 (by linarith) le_rfl]
  have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [h2, Real.sqrt_one]
  ring

/-- Symmetric paper bound (`Article.tex:461`): at `η_int = 1 / 2` (`0 < η_dil < 1 / 2`),
`r_fil ≤ 2 * r_min.Void^int` holds if and only if `η_dil ≤ 1 / 4`. -/
theorem filterRadius_le_two_mul_voidMinRadius_iff {r_fil η_dil : ℝ}
    (hr : 0 < r_fil) (h12 : η_dil < 1 / 2) :
    r_fil ≤ 2 * voidMinRadius r_fil η_dil (1 / 2) ↔ η_dil ≤ 1 / 4 := by
  rw [voidMinRadius_eq_solidMinRadius_dual, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    filterRadius_le_two_mul_solidMinRadius_iff hr (by linarith)]
  constructor <;> intro h <;> linarith

/-- Ratio of minimum solid radius to minimum void radius at `η_int = 1 / 2` when `3 / 4 ≤ η_ero < 1`
and `0 < η_dil ≤ 1 / 4` (`Article.tex:478`). -/
theorem solidMinRadius_div_voidMinRadius_half {r_fil η_ero η_dil : ℝ}
    (hr : 0 < r_fil) (h34 : 3 / 4 ≤ η_ero) (h14 : η_dil ≤ 1 / 4) :
    solidMinRadius r_fil η_ero (1 / 2) / voidMinRadius r_fil η_dil (1 / 2) =
      (1 - Real.sqrt (1 - η_ero)) / (1 - Real.sqrt η_dil) := by
  rw [solidMinRadius_half_of_ge_three_quarters r_fil h34,
    voidMinRadius_half_of_le_quarter r_fil h14,
    mul_div_mul_left _ _ hr.ne']

/-- Symmetric thresholds `[η_ero, 1 - η_ero]` produce equal solid and void minimum radii at
`η_int = 1 / 2` (covering the four benchmark pairs in Eq. 13). -/
theorem solidMinRadius_eq_voidMinRadius_of_symm (r_fil η_ero : ℝ) :
    solidMinRadius r_fil η_ero (1 / 2) = voidMinRadius r_fil (1 - η_ero) (1 / 2) := by
  rw [voidMinRadius_eq_solidMinRadius_dual]
  norm_num

/-! ### Dilation and erosion offset distances (Eqs. 14–16) -/

/-- Dilation offset distance `t_dil = r_min.Solid^dil - r_min.Solid^int` between the dilated
and intermediate designs (Eq. 14a of `arXiv:2101.08605`). -/
@[expose]
def dilationOffset (r_fil η_ero η_int η_dil : ℝ) : ℝ :=
  solidMinRadius r_fil η_ero η_dil - solidMinRadius r_fil η_ero η_int

lemma dilationOffset_def (r_fil η_ero η_int η_dil : ℝ) :
    dilationOffset r_fil η_ero η_int η_dil =
      solidMinRadius r_fil η_ero η_dil - solidMinRadius r_fil η_ero η_int :=
  rfl

/-- Erosion offset distance `t_ero = r_min.Void^ero - r_min.Void^int` between the eroded
and intermediate designs (Eq. 14b of `arXiv:2101.08605`). -/
@[expose]
def erosionOffset (r_fil η_ero η_int η_dil : ℝ) : ℝ :=
  voidMinRadius r_fil η_dil η_ero - voidMinRadius r_fil η_dil η_int

lemma erosionOffset_def (r_fil η_ero η_int η_dil : ℝ) :
    erosionOffset r_fil η_ero η_int η_dil =
      voidMinRadius r_fil η_dil η_ero - voidMinRadius r_fil η_dil η_int :=
  rfl

/-- Strict positivity of `t_dil` for `0 < r_fil` and `0 < η_dil < η_int < η_ero < 1`. -/
theorem dilationOffset_pos {r_fil η_ero η_int η_dil : ℝ}
    (hr : 0 < r_fil) (hd0 : 0 < η_dil) (hdi : η_dil < η_int)
    (hie : η_int < η_ero) (he1 : η_ero < 1) :
    0 < dilationOffset r_fil η_ero η_int η_dil := by
  rw [dilationOffset_def, solidMinRadius_def, solidMinRadius_def]
  have hlt := solidLengthRatio_anti (by linarith) he1 hd0 hdi hie.le
  nlinarith

/-- Strict positivity of `t_ero` for `0 < r_fil` and `0 < η_dil < η_int < η_ero < 1`. -/
theorem erosionOffset_pos {r_fil η_ero η_int η_dil : ℝ}
    (hr : 0 < r_fil) (hd0 : 0 < η_dil) (hdi : η_dil < η_int)
    (hie : η_int < η_ero) (he1 : η_ero < 1) :
    0 < erosionOffset r_fil η_ero η_int η_dil := by
  rw [erosionOffset_def, voidMinRadius_def, voidMinRadius_def]
  have hlt := voidLengthRatio_strictMono hd0 hdi.le hie he1
  nlinarith

/-- Equality `t_ero = t_dil` for symmetric thresholds `η_int = 1 / 2` and `η_dil = 1 - η_ero`
(Eq. 16 of `arXiv:2101.08605`). -/
theorem erosionOffset_eq_dilationOffset_of_symm (r_fil η_ero : ℝ) :
    erosionOffset r_fil η_ero (1 / 2) (1 - η_ero) =
      dilationOffset r_fil η_ero (1 / 2) (1 - η_ero) := by
  rw [erosionOffset_def, dilationOffset_def, voidMinRadius_eq_solidMinRadius_dual,
    voidMinRadius_eq_solidMinRadius_dual]
  norm_num

/-- Closed-form dilation offset `t_dil` for symmetric thresholds `[η_ero, 1 - η_ero]` in the
Zone 3 regime `3 / 4 ≤ η_ero` with `1 - η_ero ≤ 4 - 4 * √(1 - η_ero) - 2 * η_ero`. -/
theorem dilationOffset_symm_zone3 (r_fil : ℝ) {η_ero : ℝ}
    (h34 : 3 / 4 ≤ η_ero) (h1 : η_ero < 1)
    (hz3 : 1 - η_ero ≤ 4 - 4 * Real.sqrt (1 - η_ero) - 2 * η_ero) :
    dilationOffset r_fil η_ero (1 / 2) (1 - η_ero) =
      r_fil * (1 - Real.sqrt (2 * (1 - η_ero))) := by
  rw [dilationOffset_def, solidMinRadius_def,
    solidLengthRatio_zone3 (by linarith) h1 hz3 (by linarith),
    solidMinRadius_half_of_ge_three_quarters r_fil h34]
  ring

/-- Benchmark verification for Eq. (16a) (`Article.tex:578`): at `[η_ero, η_dil] = [0.75, 0.25]`,
`η_int = 0.5`, and `r_fil = 6` (yielding `r_min.Solid^int = r_min.Void^int = 3`), both
`t_dil` and `t_ero` equal `6 - 3 * √2` (`≈ 1.7574`, printed as `1.76`). -/
theorem dilationOffset_symm_three_quarters_val :
    solidMinRadius 6 (3 / 4) (1 / 2) = 3 ∧
      dilationOffset 6 (3 / 4) (1 / 2) (1 / 4) = 6 - 3 * Real.sqrt 2 ∧
      erosionOffset 6 (3 / 4) (1 / 2) (1 / 4) = 6 - 3 * Real.sqrt 2 := by
  have hs14 : Real.sqrt (1 - (3 / 4 : ℝ)) = 1 / 2 := by
    rw [show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsol : solidMinRadius 6 (3 / 4) (1 / 2) = 3 := by
    rw [solidMinRadius_half_of_ge_three_quarters 6 (by norm_num), hs14]
    norm_num
  have hz3 : (1 : ℝ) - 3 / 4 ≤ 4 - 4 * Real.sqrt (1 - 3 / 4) - 2 * (3 / 4) := by
    rw [hs14]
    norm_num
  have hdil : dilationOffset 6 (3 / 4) (1 / 2) (1 / 4) = 6 - 3 * Real.sqrt 2 := by
    have h := dilationOffset_symm_zone3 6 (by norm_num : (3 / 4 : ℝ) ≤ 3 / 4) (by norm_num) hz3
    norm_num at h
    rw [h]
    have hsq2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      rw [inv_eq_one_div,
        div_eq_div_iff (Real.sqrt_ne_zero'.mpr zero_lt_two) two_ne_zero]
      nlinarith [Real.sq_sqrt zero_le_two]
    rw [hsq2]
    ring
  have hero : erosionOffset 6 (3 / 4) (1 / 2) (1 / 4) = 6 - 3 * Real.sqrt 2 := by
    have hsym := erosionOffset_eq_dilationOffset_of_symm 6 (3 / 4)
    norm_num at hsym
    rw [hsym, hdil]
  exact ⟨hsol, hdil, hero⟩

/-! ### Maximum solid feature radius dilation scaling (`ErosionAndDilation.tex` Eq. 22) -/

/-- Scaled maximum solid feature radius `r_max.Solid^dil = r_max.Solid^int + t_dil` imposed on
the dilated design (`ErosionAndDilation.tex:21`, Eq. 22). -/
@[expose]
def dilatedMaxSolidRadius (r_max_int r_fil η_ero η_int η_dil : ℝ) : ℝ :=
  r_max_int + dilationOffset r_fil η_ero η_int η_dil

lemma dilatedMaxSolidRadius_def (r_max_int r_fil η_ero η_int η_dil : ℝ) :
    dilatedMaxSolidRadius r_max_int r_fil η_ero η_int η_dil =
      r_max_int + dilationOffset r_fil η_ero η_int η_dil :=
  rfl

theorem dilatedMaxSolidRadius_gt {r_max_int r_fil η_ero η_int η_dil : ℝ}
    (hr : 0 < r_fil) (hd0 : 0 < η_dil) (hdi : η_dil < η_int)
    (hie : η_int < η_ero) (he1 : η_ero < 1) :
    r_max_int < dilatedMaxSolidRadius r_max_int r_fil η_ero η_int η_dil := by
  rw [dilatedMaxSolidRadius_def]
  linarith [dilationOffset_pos hr hd0 hdi hie he1]

/-! ### Source erratum: RHS typo in Eq. (15) (`Article.tex:568–569`) -/

/-- Counterexample refuting lines 3–4 of Eq. (15) (`Article.tex:568–569`), where the paper
prints `t_dil = r_min.Solid^int` instead of `t_dil = t_dil(r_fil, η_ero, η_int, η_dil)`: at
`r_fil = 6` and `[η_ero, η_int, η_dil] = [3/4, 1/2, 1/4]`, `t_dil = 6 - 3 * √2 ≠ 3`. -/
theorem determinedSystemTypo_counterexample :
    dilationOffset 6 (3 / 4) (1 / 2) (1 / 4) ≠ solidMinRadius 6 (3 / 4) (1 / 2) := by
  obtain ⟨hsol, hdil, _⟩ := dilationOffset_symm_three_quarters_val
  rw [hsol, hdil]
  intro heq
  have hsq : Real.sqrt 2 = 1 := by linarith
  have h2 : (2 : ℝ) = 1 := by nlinarith [Real.sq_sqrt zero_le_two]
  norm_num at h2

end

end Papers.arxiv_2101_08605

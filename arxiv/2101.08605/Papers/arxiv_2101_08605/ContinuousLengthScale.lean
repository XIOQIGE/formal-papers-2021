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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Minimum Length Scale Relationships (Section 3 and Table 1)

Formalizes Section 3 (`sec:3`, Eqs. 4–12, Fig. 3, and Table 1) of Denis Trillet, Pierre Duysinx,
and Eduardo Fernández, *Note on the minimum length scale and its defining parameters*
(`arXiv:2101.08605`), deriving the closed-form relationships between the minimum solid and void
length scales (`2 * r_min.Solid / r_fil` and `2 * r_min.Void / r_fil`) and the filter and
projection thresholds (`η_ero`, `η_i`, `η_dil`) under the 1D continuous hat filter.

## Main declarations

- `hatKernel1D`, `hatAntideriv`, `integral_hatKernel1D_Icc`, `integral_hatKernel1D_full`:
  1D continuous hat filter kernel, closed-form piecewise quadratic antiderivative, and unit-mass
  normalization (Eqs. 4–5).
- `solidPulseConv`, `erodedPulseWidth`, `solidPulseConv_zero`,
  `solidPulseConv_zero_erodedPulseWidth`: convolution of a solid pulse of width `h` with the 1D
  hat kernel and the erosion robustness width `h = 2 * r * (1 - √(1 - η_ero))` (Eqs. 6–7).
- `solidPulseConv_regimeA`..`solidPulseConv_regimeD`, `regimeA_solve`..`regimeD_solve`,
  `regimeA_thresholds`..`regimeD_thresholds`: exact integral evaluations, threshold inversions,
  and applicability zones across all four geometric regimes of Fig. 3 (Eqs. 8–12).
- `solidLengthRatio`, `solidLengthRatio_zone1`..`solidLengthRatio_zone4`, `solidLengthRatio_pos`,
  `solidLengthRatio_eq_zero_at_ero`, `solidLengthRatio_anti`,
  `solidPulseConv_eq_iff_div_eq_solidLengthRatio`: piecewise analytical solid length scale ratio
  (Table 1, Rows 1–4) and its equivalence with `solidPulseConv r h (L / 2) = η_i`.
- `voidLengthRatio`, `voidLengthRatio_eq_solidLengthRatio_dual`,
  `voidLengthRatio_zone1`..`voidLengthRatio_zone4`, `voidLengthRatio_pos`,
  `voidLengthRatio_strictMono`, `voidCavityConv`: piecewise analytical void length scale ratio
  (Table 1, Rows 5–8) and exact duality with the solid phase.

## Source correspondence

- Eqs. (4)–(5) (`Article.tex:206–213`): `hatKernel1D`, `hatKernel1DUnnorm`,
  `integral_hatKernel1D_full`, `integral_hatKernel1D_eq_div`.
- Eqs. (6)–(7) (`Eq:tildXp`, `Eq:hSize`, `Article.tex:253–264`): `solidPulseConv_zero`,
  `erodedPulseWidth`, `solidPulseConv_zero_erodedPulseWidth`, `solidPulseConv_zero_eq_iff`.
- Fig. 3 (`fig:IntegralSize_v2`, `Article.tex:285–317`) and Eqs. (8)–(12)
  (`Eq:Integral_for_L`–`Eq:Integral_for_L_part_5`, `Article.tex:271–280, 427–446`):
  `solidPulseConv_regimeA`..`solidPulseConv_regimeD`, `regimeA_solve`..`regimeD_solve`,
  `regimeA_thresholds`..`regimeD_thresholds`.
- Table 1 (`tab:SolidZoneCondition_v2`, `Article.tex:323–420`): `solidLengthRatio`,
  `solidLengthRatio_zone1`..`solidLengthRatio_zone4`, `voidLengthRatio`,
  `voidLengthRatio_zone1`..`voidLengthRatio_zone4`, `voidLengthRatio_eq_solidLengthRatio_dual`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2101_08605

noncomputable section

/-! ### 1D Continuous Hat Kernel and Antiderivative (Eqs. 4–5) -/

/-- Normalized 1D continuous hat filter kernel of radius `r` at offset `z` (Eq. 5). -/
@[expose]
def hatKernel1D (r z : ℝ) : ℝ :=
  if |z| ≤ r then (1 - |z| / r) / r else 0

lemma hatKernel1D_def (r z : ℝ) :
    hatKernel1D r z = if |z| ≤ r then (1 - |z| / r) / r else 0 :=
  rfl

@[simp]
lemma hatKernel1D_of_abs_le {r z : ℝ} (hz : |z| ≤ r) :
    hatKernel1D r z = (1 - |z| / r) / r :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

@[simp]
lemma hatKernel1D_of_lt_abs {r z : ℝ} (hz : r < |z|) :
    hatKernel1D r z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)

lemma hatKernel1D_nonneg {r : ℝ} (hr : 0 < r) (z : ℝ) :
    0 ≤ hatKernel1D r z := by
  rw [hatKernel1D_def]
  split_ifs with hz
  · refine div_nonneg ?_ hr.le
    have h1 : |z| / r ≤ 1 := (div_le_one hr).mpr hz
    linarith
  · exact le_rfl

lemma hatKernel1D_neg (r z : ℝ) :
    hatKernel1D r (-z) = hatKernel1D r z := by
  simp [hatKernel1D_def]

lemma hatKernel1D_eq_max {r : ℝ} (hr : 0 < r) (z : ℝ) :
    hatKernel1D r z = max 0 ((1 - |z| / r) / r) := by
  rw [hatKernel1D_def]
  split_ifs with hz
  · symm
    refine max_eq_right (div_nonneg ?_ hr.le)
    have h1 : |z| / r ≤ 1 := (div_le_one hr).mpr hz
    linarith
  · symm
    refine max_eq_left (div_nonpos_of_nonpos_of_nonneg ?_ hr.le)
    have h1 : 1 < |z| / r := (one_lt_div hr).mpr (not_le.mp hz)
    linarith

lemma continuous_hatKernel1D {r : ℝ} (hr : 0 < r) :
    Continuous (hatKernel1D r) := by
  have heq : hatKernel1D r = fun z ↦ max 0 ((1 - |z| / r) / r) :=
    funext (hatKernel1D_eq_max hr)
  rw [heq]
  exact continuous_const.max ((continuous_const.sub (continuous_abs.div_const r)).div_const r)

/-- Unnormalized 1D continuous hat weight `max 0 (1 - |z| / r)` appearing in Eq. (4). -/
@[expose]
def hatKernel1DUnnorm (r z : ℝ) : ℝ :=
  if |z| ≤ r then 1 - |z| / r else 0

lemma hatKernel1DUnnorm_def (r z : ℝ) :
    hatKernel1DUnnorm r z = if |z| ≤ r then 1 - |z| / r else 0 :=
  rfl

lemma hatKernel1DUnnorm_div (r z : ℝ) :
    hatKernel1DUnnorm r z / r = hatKernel1D r z := by
  rw [hatKernel1DUnnorm_def, hatKernel1D_def]
  split_ifs <;> simp

/-- Closed-form piecewise quadratic antiderivative of `hatKernel1D r` on `[-r, r]`. -/
@[expose]
def hatAntideriv (r z : ℝ) : ℝ :=
  if 0 ≤ z then z / r - z ^ 2 / (2 * r ^ 2) else z / r + z ^ 2 / (2 * r ^ 2)

lemma hatAntideriv_def (r z : ℝ) :
    hatAntideriv r z =
      if 0 ≤ z then z / r - z ^ 2 / (2 * r ^ 2) else z / r + z ^ 2 / (2 * r ^ 2) :=
  rfl

@[simp]
lemma hatAntideriv_of_nonneg {r z : ℝ} (hz : 0 ≤ z) :
    hatAntideriv r z = z / r - z ^ 2 / (2 * r ^ 2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

@[simp]
lemma hatAntideriv_of_neg {r z : ℝ} (hz : z < 0) :
    hatAntideriv r z = z / r + z ^ 2 / (2 * r ^ 2) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)

lemma hatAntideriv_zero (r : ℝ) :
    hatAntideriv r 0 = 0 := by
  simp

lemma hatAntideriv_eq_sub_mul_abs (r z : ℝ) :
    hatAntideriv r z = z / r - z * |z| / (2 * r ^ 2) := by
  rw [hatAntideriv_def]
  split_ifs with hz
  · rw [abs_of_nonneg hz]
    ring
  · rw [abs_of_neg (not_le.mp hz)]
    ring

lemma continuous_hatAntideriv (r : ℝ) :
    Continuous (hatAntideriv r) := by
  have heq : hatAntideriv r = fun z ↦ z / r - z * |z| / (2 * r ^ 2) :=
    funext (hatAntideriv_eq_sub_mul_abs r)
  rw [heq]
  exact (continuous_id.div_const r).sub ((continuous_id.mul continuous_abs).div_const (2 * r ^ 2))

private lemma hasDerivAt_hatAntideriv {r z : ℝ} (hr : 0 < r) (hz : |z| ≤ r) :
    HasDerivAt (hatAntideriv r) (hatKernel1D r z) z := by
  rw [hatKernel1D_of_abs_le hz]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
  rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
  · have hslope : (1 - |z| / r) / r = 1 * r⁻¹ + 2 * z ^ 1 * (2 * r ^ 2)⁻¹ := by
      rw [abs_of_neg hzneg]
      field_simp
      ring
    rw [hslope]
    have hd : HasDerivAt (fun t : ℝ ↦ t * r⁻¹ + t ^ 2 * (2 * r ^ 2)⁻¹)
        (1 * r⁻¹ + (↑(2 : ℕ) * z ^ (2 - 1) * 1) * (2 * r ^ 2)⁻¹) z :=
      (hid.mul_const r⁻¹).add ((hid.pow 2).mul_const (2 * r ^ 2)⁻¹)
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num
    · filter_upwards [Iio_mem_nhds hzneg] with t ht
      rw [hatAntideriv_of_neg ht]
      ring
  · simp only [abs_zero, zero_div, sub_zero]
    rw [hasDerivAt_iff_tendsto]
    have heq :
        (fun t : ℝ ↦ ‖t - 0‖⁻¹ * ‖hatAntideriv r t - hatAntideriv r 0 - (t - 0) • (1 / r)‖) =
        fun t : ℝ ↦ |t| / (2 * r ^ 2) := by
      ext t
      rw [hatAntideriv_eq_sub_mul_abs, hatAntideriv_zero, sub_zero, sub_zero, smul_eq_mul,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hsub : t / r - t * |t| / (2 * r ^ 2) - t * (1 / r) = -(t * |t| / (2 * r ^ 2)) := by
        ring
      rw [hsub, abs_neg, abs_div, abs_mul, abs_abs, abs_of_pos (by positivity : 0 < 2 * r ^ 2)]
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
        field_simp
    rw [heq]
    have ht0 : Tendsto (fun t : ℝ ↦ |t| / (2 * r ^ 2)) (𝓝 0) (𝓝 (|0| / (2 * r ^ 2))) :=
      (continuous_abs.div_const (2 * r ^ 2)).tendsto 0
    simp only [abs_zero, zero_div] at ht0
    exact ht0
  · have hslope : (1 - |z| / r) / r = 1 * r⁻¹ - 2 * z ^ 1 * (2 * r ^ 2)⁻¹ := by
      rw [abs_of_pos hzpos]
      field_simp
    rw [hslope]
    have hd : HasDerivAt (fun t : ℝ ↦ t * r⁻¹ - t ^ 2 * (2 * r ^ 2)⁻¹)
        (1 * r⁻¹ - (↑(2 : ℕ) * z ^ (2 - 1) * 1) * (2 * r ^ 2)⁻¹) z :=
      (hid.mul_const r⁻¹).sub ((hid.pow 2).mul_const (2 * r ^ 2)⁻¹)
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num
    · filter_upwards [Ioi_mem_nhds hzpos] with t ht
      rw [hatAntideriv_of_nonneg ht.le]
      ring

/-- Exact integral of the 1D hat kernel over any subinterval `[a, b] ⊆ [-r, r]`. -/
theorem integral_hatKernel1D_Icc {r a b : ℝ} (hr : 0 < r)
    (ha : -r ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    ∫ z in a..b, hatKernel1D r z = hatAntideriv r b - hatAntideriv r a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuous_hatAntideriv r).continuousOn (fun z hz ↦ ?_)
    ((continuous_hatKernel1D hr).intervalIntegrable a b)
  refine hasDerivAt_hatAntideriv hr (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [hz.1]
  · linarith [hz.2]

/-- Unit-mass normalization of the 1D hat kernel on `[-r, r]` (Eq. 5). -/
theorem integral_hatKernel1D_full {r : ℝ} (hr : 0 < r) :
    ∫ z in (-r)..r, hatKernel1D r z = 1 := by
  rw [integral_hatKernel1D_Icc hr le_rfl (by linarith) le_rfl,
    hatAntideriv_of_nonneg hr.le, hatAntideriv_of_neg (by linarith)]
  field_simp
  ring

/-- Normalization factor `∫_{-r}^r (1 - |z|/r) dz = r` in the denominator of Eq. (4). -/
theorem integral_hatKernel1DUnnorm_full {r : ℝ} (hr : 0 < r) :
    ∫ z in (-r)..r, hatKernel1DUnnorm r z = r := by
  have heq : (fun z ↦ hatKernel1DUnnorm r z) = fun z ↦ r * hatKernel1D r z := by
    ext z
    rw [← hatKernel1DUnnorm_div]
    field_simp
  rw [heq, intervalIntegral.integral_const_mul, integral_hatKernel1D_full hr, mul_one]

/-- Equivalence of the unnormalized ratio form (Eq. 4) and normalized form (Eq. 5). -/
theorem integral_hatKernel1D_eq_div {r a b : ℝ} (hr : 0 < r) :
    (∫ z in a..b, hatKernel1DUnnorm r z) / (∫ z in (-r)..r, hatKernel1DUnnorm r z) =
      ∫ z in a..b, hatKernel1D r z := by
  rw [integral_hatKernel1DUnnorm_full hr, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun z _ ↦ hatKernel1DUnnorm_div r z

/-! ### Solid Pulse Convolution and Erosion Robustness Width (Eqs. 6–7) -/

/-- Filtered density `ρ̃(x)` of a 1D solid pulse `1_{[-h/2, h/2]}` of width `h` convolved with
the normalized hat kernel of radius `r` (Eq. 5). -/
@[expose]
def solidPulseConv (r h x : ℝ) : ℝ :=
  if max (-r) (x - h / 2) ≤ min r (x + h / 2) then
    ∫ z in (max (-r) (x - h / 2))..(min r (x + h / 2)), hatKernel1D r z
  else 0

lemma solidPulseConv_def (r h x : ℝ) :
    solidPulseConv r h x =
      if max (-r) (x - h / 2) ≤ min r (x + h / 2) then
        ∫ z in (max (-r) (x - h / 2))..(min r (x + h / 2)), hatKernel1D r z
      else 0 :=
  rfl

@[simp]
lemma solidPulseConv_of_le {r h x : ℝ} (hdom : max (-r) (x - h / 2) ≤ min r (x + h / 2)) :
    solidPulseConv r h x =
      ∫ z in (max (-r) (x - h / 2))..(min r (x + h / 2)), hatKernel1D r z :=
  ite_eq_left_iff.mpr fun h ↦ absurd hdom h

lemma solidPulseConv_nonneg {r : ℝ} (hr : 0 < r) (h x : ℝ) :
    0 ≤ solidPulseConv r h x := by
  rw [solidPulseConv_def]
  split_ifs with hdom
  · exact intervalIntegral.integral_nonneg hdom fun z _ ↦ hatKernel1D_nonneg hr z
  · exact le_rfl

lemma solidPulseConv_le_one {r : ℝ} (hr : 0 < r) (h x : ℝ) :
    solidPulseConv r h x ≤ 1 := by
  rw [solidPulseConv_def]
  split_ifs with hdom
  · calc
      ∫ z in (max (-r) (x - h / 2))..(min r (x + h / 2)), hatKernel1D r z
        ≤ ∫ z in (-r)..r, hatKernel1D r z := by
          refine intervalIntegral.integral_mono_interval (le_max_left _ _) hdom (min_le_left _ _)
            (Filter.Eventually.of_forall fun z ↦ hatKernel1D_nonneg hr z)
            ((continuous_hatKernel1D hr).intervalIntegrable (-r) r)
      _ = 1 := integral_hatKernel1D_full hr
  · exact zero_le_one

lemma solidPulseConv_eq_antideriv {r h x : ℝ} (hr : 0 < r)
    (hdom : max (-r) (x - h / 2) ≤ min r (x + h / 2)) :
    solidPulseConv r h x =
      hatAntideriv r (min r (x + h / 2)) - hatAntideriv r (max (-r) (x - h / 2)) := by
  rw [solidPulseConv_of_le hdom]
  exact integral_hatKernel1D_Icc hr (le_max_left _ _) hdom (min_le_left _ _)

/-- Filtered value at the pulse center `x = 0` for `0 ≤ h ≤ 2 * r` (Eq. 6). -/
theorem solidPulseConv_zero {r h : ℝ} (hr : 0 < r) (hh0 : 0 ≤ h) (hhr : h ≤ 2 * r) :
    solidPulseConv r h 0 = h / r - h ^ 2 / (4 * r ^ 2) := by
  have hlo : max (-r) (0 - h / 2) = -(h / 2) := by
    rw [zero_sub]
    exact max_eq_right (by linarith)
  have hhi : min r (0 + h / 2) = h / 2 := by
    rw [zero_add]
    exact min_eq_right (by linarith)
  have hdom : max (-r) (0 - h / 2) ≤ min r (0 + h / 2) := by
    rw [hlo, hhi]
    linarith
  rw [solidPulseConv_eq_antideriv hr hdom, hlo, hhi, hatAntideriv_of_nonneg (by linarith)]
  rcases eq_or_lt_of_le hh0 with rfl | hhpos
  · simp
  · rw [hatAntideriv_of_neg (by linarith)]
    field_simp
    ring

/-- Solid pulse width `h = 2 * r * (1 - √(1 - η_ero))` producing an infinitesimal eroded feature at
threshold `η_ero` (Eq. 7, `Eq:hSize`). -/
@[expose]
def erodedPulseWidth (r η_ero : ℝ) : ℝ :=
  2 * r * (1 - Real.sqrt (1 - η_ero))

lemma erodedPulseWidth_def (r η_ero : ℝ) :
    erodedPulseWidth r η_ero = 2 * r * (1 - Real.sqrt (1 - η_ero)) :=
  rfl

lemma erodedPulseWidth_pos {r η_ero : ℝ} (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1) :
    0 < erodedPulseWidth r η_ero := by
  rw [erodedPulseWidth_def]
  have hsq : Real.sqrt (1 - η_ero) < 1 := by
    calc
      Real.sqrt (1 - η_ero) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have h2r : 0 < 2 * r := by linarith
  nlinarith

lemma erodedPulseWidth_lt_two_mul {r η_ero : ℝ} (hr : 0 < r) (h1 : η_ero < 1) :
    erodedPulseWidth r η_ero < 2 * r := by
  rw [erodedPulseWidth_def]
  have hsq : 0 < Real.sqrt (1 - η_ero) := Real.sqrt_pos.mpr (by linarith)
  have h2r : 0 < 2 * r := by linarith
  nlinarith

private lemma erodedPulseWidth_div {r η_ero : ℝ} (hr : r ≠ 0) :
    erodedPulseWidth r η_ero / r = 2 * (1 - Real.sqrt (1 - η_ero)) := by
  rw [erodedPulseWidth_def]
  field_simp

private lemma sqrt_one_sub_bounds {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    0 < Real.sqrt (1 - η) ∧ Real.sqrt (1 - η) < 1 ∧ Real.sqrt (1 - η) ^ 2 = 1 - η := by
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_, Real.sq_sqrt (by linarith)⟩
  calc
    Real.sqrt (1 - η) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    _ = 1 := Real.sqrt_one

/-- Center filtered density of the erosion-critical pulse equals `η_ero` (Eqs. 6–7). -/
theorem solidPulseConv_zero_erodedPulseWidth {r η_ero : ℝ}
    (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1) :
    solidPulseConv r (erodedPulseWidth r η_ero) 0 = η_ero := by
  have hh0 : 0 ≤ erodedPulseWidth r η_ero := (erodedPulseWidth_pos hr h0 h1).le
  have hhr : erodedPulseWidth r η_ero ≤ 2 * r := (erodedPulseWidth_lt_two_mul hr h1).le
  rw [solidPulseConv_zero hr hh0 hhr, erodedPulseWidth_def]
  have hsq : Real.sqrt (1 - η_ero) ^ 2 = 1 - η_ero := Real.sq_sqrt (by linarith)
  have hr_ne : r ≠ 0 := hr.ne'
  calc
    2 * r * (1 - Real.sqrt (1 - η_ero)) / r -
        (2 * r * (1 - Real.sqrt (1 - η_ero))) ^ 2 / (4 * r ^ 2)
      = 2 * (1 - Real.sqrt (1 - η_ero)) - (1 - Real.sqrt (1 - η_ero)) ^ 2 := by
        field_simp
        ring
    _ = 1 - Real.sqrt (1 - η_ero) ^ 2 := by ring
    _ = η_ero := by linarith

/-- Uniqueness of the erosion pulse width `h ∈ [0, 2 * r]` solving `ρ̃(0) = η_ero` (Eq. 7). -/
theorem solidPulseConv_zero_eq_iff {r h η_ero : ℝ}
    (hr : 0 < r) (hh0 : 0 ≤ h) (hhr : h ≤ 2 * r) (h0 : 0 < η_ero) (h1 : η_ero < 1) :
    solidPulseConv r h 0 = η_ero ↔ h = erodedPulseWidth r η_ero := by
  constructor
  · intro heq
    rw [solidPulseConv_zero hr hh0 hhr] at heq
    have hr_ne : r ≠ 0 := hr.ne'
    have hsq_eq : (1 - h / (2 * r)) ^ 2 = 1 - η_ero := by
      have h1' : h / r - h ^ 2 / (4 * r ^ 2) = 1 - (1 - h / (2 * r)) ^ 2 := by
        field_simp
        ring
      linarith
    have hnonneg : 0 ≤ 1 - h / (2 * r) := by
      have hdiv : h / (2 * r) ≤ 1 := (div_le_one (by linarith)).mpr hhr
      linarith
    have hsqrt : 1 - h / (2 * r) = Real.sqrt (1 - η_ero) := by
      rw [← hsq_eq, Real.sqrt_sq hnonneg]
    rw [erodedPulseWidth_def]
    have hsub : h / (2 * r) = 1 - Real.sqrt (1 - η_ero) := by linarith
    calc
      h = 2 * r * (h / (2 * r)) := by field_simp
      _ = 2 * r * (1 - Real.sqrt (1 - η_ero)) := by rw [hsub]
  · rintro rfl
    exact solidPulseConv_zero_erodedPulseWidth hr h0 h1

/-! ### Four Geometric Integration Regimes of Fig. 3 (Eqs. 8–12) -/

/-- Fig. 3(a): filtered density at `x_i = L / 2` when `L ≥ h` and `r ≥ (L + h) / 2` (Eq. 10). -/
theorem solidPulseConv_regimeA {r h L : ℝ}
    (hr : 0 < r) (hh0 : 0 ≤ h) (hLh : h ≤ L) (hLhr : L + h ≤ 2 * r) :
    solidPulseConv r h (L / 2) = (h / r) * (1 - L / (2 * r)) := by
  have hsub : L / 2 - h / 2 = (L - h) / 2 := by ring
  have hadd : L / 2 + h / 2 = (L + h) / 2 := by ring
  have hlo : max (-r) (L / 2 - h / 2) = (L - h) / 2 := by
    rw [hsub]
    exact max_eq_right (by linarith)
  have hhi : min r (L / 2 + h / 2) = (L + h) / 2 := by
    rw [hadd]
    exact min_eq_right (by linarith)
  have hdom : max (-r) (L / 2 - h / 2) ≤ min r (L / 2 + h / 2) := by
    rw [hlo, hhi]
    linarith
  rw [solidPulseConv_eq_antideriv hr hdom, hlo, hhi,
    hatAntideriv_of_nonneg (by linarith), hatAntideriv_of_nonneg (by linarith)]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- Inversion of Eq. (10) in Regime (a), yielding Table 1 Row 4 (Eq. 11). -/
theorem regimeA_solve {r η_ero L η_i : ℝ}
    (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1)
    (hLh : erodedPulseWidth r η_ero ≤ L) (hLhr : L + erodedPulseWidth r η_ero ≤ 2 * r) :
    solidPulseConv r (erodedPulseWidth r η_ero) (L / 2) = η_i ↔
      L / r = 2 - η_i / (1 - Real.sqrt (1 - η_ero)) := by
  have hh0 : 0 ≤ erodedPulseWidth r η_ero := (erodedPulseWidth_pos hr h0 h1).le
  rw [solidPulseConv_regimeA hr hh0 hLh hLhr, erodedPulseWidth_div hr.ne']
  have hsq_lt : Real.sqrt (1 - η_ero) < 1 := (sqrt_one_sub_bounds h0 h1).2.1
  have hden : 1 - Real.sqrt (1 - η_ero) ≠ 0 := by linarith
  have hr_ne : r ≠ 0 := hr.ne'
  constructor
  · intro heq
    have hmul : 2 * (1 - Real.sqrt (1 - η_ero)) * (1 - L / (2 * r)) = η_i := heq
    have hdiv : 1 - L / (2 * r) = η_i / (2 * (1 - Real.sqrt (1 - η_ero))) := by
      rw [eq_div_iff (by positivity)]
      linarith
    have hLr : L / r = 2 * (L / (2 * r)) := by field_simp
    rw [hLr]
    calc
      2 * (L / (2 * r)) = 2 * (1 - η_i / (2 * (1 - Real.sqrt (1 - η_ero)))) := by linarith
      _ = 2 - η_i / (1 - Real.sqrt (1 - η_ero)) := by field_simp
  · intro hLr
    have hL2r : L / (2 * r) = (L / r) / 2 := by field_simp
    rw [hL2r, hLr]
    field_simp
    ring

/-- Threshold applicability conditions in Regime (a) (Eq. 12). -/
theorem regimeA_thresholds {r η_ero L η_i : ℝ}
    (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1)
    (heq : L / r = 2 - η_i / (1 - Real.sqrt (1 - η_ero))) :
    (erodedPulseWidth r η_ero ≤ L ↔ η_i ≤ 2 * η_ero - 2 + 2 * Real.sqrt (1 - η_ero)) ∧
      (L + erodedPulseWidth r η_ero ≤ 2 * r ↔
        4 - 4 * Real.sqrt (1 - η_ero) - 2 * η_ero ≤ η_i) := by
  set s := Real.sqrt (1 - η_ero)
  obtain ⟨hs0, hs1, hsq⟩ := sqrt_one_sub_bounds h0 h1
  have hden : 0 < 1 - s := by linarith
  have hhr : erodedPulseWidth r η_ero / r = 2 * (1 - s) := erodedPulseWidth_div hr.ne'
  constructor
  · rw [← div_le_div_iff_of_pos_right hr, hhr, heq]
    constructor
    · intro hle
      have h1' : η_i / (1 - s) ≤ 2 * s := by linarith
      have h2' : η_i ≤ 2 * s * (1 - s) := (div_le_iff₀ hden).mp h1'
      nlinarith
    · intro hle
      have h2' : η_i ≤ 2 * s * (1 - s) := by nlinarith
      have h1' : η_i / (1 - s) ≤ 2 * s := (div_le_iff₀ hden).mpr h2'
      linarith
  · have hsum : (L + erodedPulseWidth r η_ero) / r = L / r + erodedPulseWidth r η_ero / r :=
      add_div _ _ _
    have h2r : (2 * r) / r = 2 := by field_simp [hr.ne']
    rw [← div_le_div_iff_of_pos_right hr, hsum, h2r, hhr, heq]
    constructor
    · intro hle
      have h1' : 2 * (1 - s) ≤ η_i / (1 - s) := by linarith
      have h2' : 2 * (1 - s) * (1 - s) ≤ η_i := (le_div_iff₀ hden).mp h1'
      nlinarith
    · intro hle
      have h2' : 2 * (1 - s) * (1 - s) ≤ η_i := by nlinarith
      have h1' : 2 * (1 - s) ≤ η_i / (1 - s) := (le_div_iff₀ hden).mpr h2'
      linarith

/-- Fig. 3(b): filtered density at `x_i = L / 2` when `L ≤ h` and `r ≥ (L + h) / 2`. -/
theorem solidPulseConv_regimeB {r η_ero L : ℝ}
    (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1)
    (hL0 : 0 < L) (hLh : L ≤ erodedPulseWidth r η_ero)
    (hLhr : L + erodedPulseWidth r η_ero ≤ 2 * r) :
    solidPulseConv r (erodedPulseWidth r η_ero) (L / 2) = η_ero - L ^ 2 / (4 * r ^ 2) := by
  set h := erodedPulseWidth r η_ero
  have hh2r : h < 2 * r := erodedPulseWidth_lt_two_mul hr h1
  have hsub : L / 2 - h / 2 = (L - h) / 2 := by ring
  have hadd : L / 2 + h / 2 = (L + h) / 2 := by ring
  have hlo : max (-r) (L / 2 - h / 2) = (L - h) / 2 := by
    rw [hsub]
    exact max_eq_right (by linarith)
  have hhi : min r (L / 2 + h / 2) = (L + h) / 2 := by
    rw [hadd]
    exact min_eq_right (by linarith)
  have hdom : max (-r) (L / 2 - h / 2) ≤ min r (L / 2 + h / 2) := by
    rw [hlo, hhi]
    linarith
  have hcenter := solidPulseConv_zero_erodedPulseWidth hr h0 h1
  rw [solidPulseConv_zero hr (erodedPulseWidth_pos hr h0 h1).le hh2r.le] at hcenter
  have hant_lo : hatAntideriv r ((L - h) / 2) =
      ((L - h) / 2) / r + ((L - h) / 2) ^ 2 / (2 * r ^ 2) := by
    rcases eq_or_lt_of_le (by linarith : (L - h) / 2 ≤ 0) with heq | hlt
    · rw [heq]
      simp
    · exact hatAntideriv_of_neg hlt
  rw [solidPulseConv_eq_antideriv hr hdom, hlo, hhi, hatAntideriv_of_nonneg (by linarith), hant_lo]
  have hr_ne : r ≠ 0 := hr.ne'
  have hid :
      ((L + h) / 2 / r - ((L + h) / 2) ^ 2 / (2 * r ^ 2)) -
        ((L - h) / 2 / r + ((L - h) / 2) ^ 2 / (2 * r ^ 2)) =
      (h / r - h ^ 2 / (4 * r ^ 2)) - L ^ 2 / (4 * r ^ 2) := by
    field_simp
    ring
  rw [hid, hcenter]

/-- Inversion in Regime (b), yielding Table 1 Row 2. -/
theorem regimeB_solve {r η_ero L η_i : ℝ}
    (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1)
    (hL0 : 0 < L) (hLh : L ≤ erodedPulseWidth r η_ero)
    (hLhr : L + erodedPulseWidth r η_ero ≤ 2 * r) (hη : η_i ≤ η_ero) :
    solidPulseConv r (erodedPulseWidth r η_ero) (L / 2) = η_i ↔
      L / r = 2 * Real.sqrt (η_ero - η_i) := by
  rw [solidPulseConv_regimeB hr h0 h1 hL0 hLh hLhr]
  have hr_ne : r ≠ 0 := hr.ne'
  constructor
  · intro heq
    have hsq : (L / (2 * r)) ^ 2 = η_ero - η_i := by
      have h1' : L ^ 2 / (4 * r ^ 2) = (L / (2 * r)) ^ 2 := by
        field_simp
        ring
      linarith
    have hsqrt : L / (2 * r) = Real.sqrt (η_ero - η_i) := by
      rw [← hsq, Real.sqrt_sq (div_nonneg hL0.le (by linarith))]
    calc
      L / r = 2 * (L / (2 * r)) := by field_simp
      _ = 2 * Real.sqrt (η_ero - η_i) := by rw [hsqrt]
  · intro hLr
    have hL2r : L / (2 * r) = Real.sqrt (η_ero - η_i) := by
      calc
        L / (2 * r) = (L / r) / 2 := by field_simp
        _ = Real.sqrt (η_ero - η_i) := by rw [hLr]; ring
    have hsq : (L / (2 * r)) ^ 2 = η_ero - η_i := by
      rw [hL2r, Real.sq_sqrt (by linarith)]
    have h1' : L ^ 2 / (4 * r ^ 2) = (L / (2 * r)) ^ 2 := by
      field_simp
      ring
    linarith

/-- Threshold applicability conditions in Regime (b) (Table 1 Row 2). -/
theorem regimeB_thresholds {r η_ero L η_i : ℝ}
    (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1) (hη : η_i ≤ η_ero)
    (heq : L / r = 2 * Real.sqrt (η_ero - η_i)) :
    (L < erodedPulseWidth r η_ero ↔ 2 * η_ero - 2 + 2 * Real.sqrt (1 - η_ero) < η_i) ∧
      (L + erodedPulseWidth r η_ero ≤ 2 * r ↔ 2 * η_ero - 1 ≤ η_i) := by
  set s := Real.sqrt (1 - η_ero)
  set t := Real.sqrt (η_ero - η_i)
  obtain ⟨hs0, hs1, hsq_s⟩ := sqrt_one_sub_bounds h0 h1
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hsq_t : t ^ 2 = η_ero - η_i := Real.sq_sqrt (by linarith)
  have hhr : erodedPulseWidth r η_ero / r = 2 * (1 - s) := erodedPulseWidth_div hr.ne'
  constructor
  · rw [← div_lt_div_iff_of_pos_right hr, heq, hhr]
    constructor
    · intro hlt
      have hts : t < 1 - s := by linarith
      have hsq_lt : t ^ 2 < (1 - s) ^ 2 := sq_lt_sq' (by linarith) hts
      nlinarith
    · intro hlt
      have hsq_lt : t ^ 2 < (1 - s) ^ 2 := by nlinarith
      have hts : t < 1 - s := by nlinarith
      linarith
  · have hsum : (L + erodedPulseWidth r η_ero) / r = L / r + erodedPulseWidth r η_ero / r :=
      add_div _ _ _
    have h2r : (2 * r) / r = 2 := by field_simp [hr.ne']
    rw [← div_le_div_iff_of_pos_right hr, hsum, h2r, heq, hhr]
    constructor
    · intro hle
      have hts : t ≤ s := by linarith
      have hsq_le : t ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hts
      nlinarith
    · intro hle
      have hsq_le : t ^ 2 ≤ s ^ 2 := by nlinarith
      have hts : t ≤ s := by nlinarith
      linarith

private lemma regimeB_le_of_thresholds {r η_ero L η_i : ℝ}
    (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1) (hη : η_i ≤ η_ero)
    (heq : L / r = 2 * Real.sqrt (η_ero - η_i))
    (hc1 : 2 * η_ero - 2 + 2 * Real.sqrt (1 - η_ero) ≤ η_i)
    (hc2 : 2 * η_ero - 1 ≤ η_i) :
    L ≤ erodedPulseWidth r η_ero ∧ L + erodedPulseWidth r η_ero ≤ 2 * r := by
  refine ⟨?_, (regimeB_thresholds hr h0 h1 hη heq).2.mpr hc2⟩
  rcases eq_or_lt_of_le hc1 with rfl | hlt
  · set s := Real.sqrt (1 - η_ero)
    obtain ⟨hs0, hs1, hsq⟩ := sqrt_one_sub_bounds h0 h1
    have hsub : η_ero - (2 * η_ero - 2 + 2 * s) = (1 - s) ^ 2 := by nlinarith
    rw [← div_le_div_iff_of_pos_right hr, heq, hsub, Real.sqrt_sq (by linarith),
      erodedPulseWidth_div hr.ne']
  · exact ((regimeB_thresholds hr h0 h1 hη heq).1.mpr hlt).le

/-- Fig. 3(c): filtered density at `x_i = L / 2` when `L ≥ h` and
`(L - h) / 2 ≤ r < (L + h) / 2`. -/
theorem solidPulseConv_regimeC {r h L : ℝ}
    (hr : 0 < r) (hLh : h ≤ L)
    (hLhr_lo : 2 * r < L + h) (hLhr_hi : L ≤ 2 * r + h) :
    solidPulseConv r h (L / 2) = (1 / 2) * (1 - (L - h) / (2 * r)) ^ 2 := by
  have hsub : L / 2 - h / 2 = (L - h) / 2 := by ring
  have hadd : L / 2 + h / 2 = (L + h) / 2 := by ring
  have hlo : max (-r) (L / 2 - h / 2) = (L - h) / 2 := by
    rw [hsub]
    exact max_eq_right (by linarith)
  have hhi : min r (L / 2 + h / 2) = r := by
    rw [hadd]
    exact min_eq_left (by linarith)
  have hdom : max (-r) (L / 2 - h / 2) ≤ min r (L / 2 + h / 2) := by
    rw [hlo, hhi]
    linarith
  rw [solidPulseConv_eq_antideriv hr hdom, hlo, hhi,
    hatAntideriv_of_nonneg hr.le, hatAntideriv_of_nonneg (by linarith)]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- Inversion in Regime (c), yielding Table 1 Row 3. -/
theorem regimeC_solve {r η_ero L η_i : ℝ}
    (hr : 0 < r) (hLh : erodedPulseWidth r η_ero ≤ L)
    (hLhr_lo : 2 * r < L + erodedPulseWidth r η_ero)
    (hLhr_hi : L ≤ 2 * r + erodedPulseWidth r η_ero) (hη0 : 0 ≤ η_i) :
    solidPulseConv r (erodedPulseWidth r η_ero) (L / 2) = η_i ↔
      L / r = 4 - 2 * Real.sqrt (1 - η_ero) - 2 * Real.sqrt (2 * η_i) := by
  rw [solidPulseConv_regimeC hr hLh hLhr_lo hLhr_hi]
  have hr_ne : r ≠ 0 := hr.ne'
  have hnonneg : 0 ≤ 1 - (L - erodedPulseWidth r η_ero) / (2 * r) := by
    have hdiv : (L - erodedPulseWidth r η_ero) / (2 * r) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hhr : erodedPulseWidth r η_ero / r = 2 * (1 - Real.sqrt (1 - η_ero)) :=
    erodedPulseWidth_div hr.ne'
  constructor
  · intro heq
    have hsq : (1 - (L - erodedPulseWidth r η_ero) / (2 * r)) ^ 2 = 2 * η_i := by linarith
    have hsqrt : 1 - (L - erodedPulseWidth r η_ero) / (2 * r) = Real.sqrt (2 * η_i) := by
      rw [← hsq, Real.sqrt_sq hnonneg]
    have hdiff : (L - erodedPulseWidth r η_ero) / r = 2 - 2 * Real.sqrt (2 * η_i) := by
      have h1' : (L - erodedPulseWidth r η_ero) / r =
          2 * ((L - erodedPulseWidth r η_ero) / (2 * r)) := by field_simp
      linarith
    have hsplit : (L - erodedPulseWidth r η_ero) / r = L / r - erodedPulseWidth r η_ero / r :=
      sub_div _ _ _
    linarith
  · intro hLr
    have hsplit : (L - erodedPulseWidth r η_ero) / r = L / r - erodedPulseWidth r η_ero / r :=
      sub_div _ _ _
    have hdiff : (L - erodedPulseWidth r η_ero) / r = 2 - 2 * Real.sqrt (2 * η_i) := by linarith
    have h1' : 1 - (L - erodedPulseWidth r η_ero) / (2 * r) = Real.sqrt (2 * η_i) := by
      have h2' : (L - erodedPulseWidth r η_ero) / (2 * r) =
          ((L - erodedPulseWidth r η_ero) / r) / 2 := by field_simp
      linarith
    rw [h1', Real.sq_sqrt (by linarith)]
    ring

/-- Threshold applicability conditions in Regime (c) (Table 1 Row 3). -/
theorem regimeC_thresholds {r η_ero L η_i : ℝ}
    (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1) (hη0 : 0 ≤ η_i)
    (heq : L / r = 4 - 2 * Real.sqrt (1 - η_ero) - 2 * Real.sqrt (2 * η_i)) :
    (erodedPulseWidth r η_ero ≤ L ↔ η_i ≤ 1 / 2) ∧
      (2 * r < L + erodedPulseWidth r η_ero ↔
        η_i < 4 - 4 * Real.sqrt (1 - η_ero) - 2 * η_ero) := by
  set s := Real.sqrt (1 - η_ero)
  set u := Real.sqrt (2 * η_i)
  obtain ⟨hs0, hs1, hsq_s⟩ := sqrt_one_sub_bounds h0 h1
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hsq_u : u ^ 2 = 2 * η_i := Real.sq_sqrt (by linarith)
  have hhr : erodedPulseWidth r η_ero / r = 2 * (1 - s) := erodedPulseWidth_div hr.ne'
  constructor
  · rw [← div_le_div_iff_of_pos_right hr, hhr, heq]
    constructor
    · intro hle
      have hu1 : u ≤ 1 := by linarith
      have hsq_le : u ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith) hu1
      linarith
    · intro hle
      have hsq_le : u ^ 2 ≤ 1 ^ 2 := by linarith
      have hu1 : u ≤ 1 := by nlinarith
      linarith
  · have hsum : (L + erodedPulseWidth r η_ero) / r = L / r + erodedPulseWidth r η_ero / r :=
      add_div _ _ _
    have h2r : (2 * r) / r = 2 := by field_simp [hr.ne']
    rw [← div_lt_div_iff_of_pos_right hr, h2r, hsum, heq, hhr]
    constructor
    · intro hlt
      have hus : u < 2 * (1 - s) := by linarith
      have hsq_lt : u ^ 2 < (2 * (1 - s)) ^ 2 := sq_lt_sq' (by linarith) hus
      nlinarith
    · intro hlt
      have hsq_lt : u ^ 2 < (2 * (1 - s)) ^ 2 := by nlinarith
      have hus : u < 2 * (1 - s) := by nlinarith
      linarith

/-- Fig. 3(d): filtered density at `x_i = L / 2` when `L ≤ h` and `r ≤ (L + h) / 2`. -/
theorem solidPulseConv_regimeD {r η_ero L : ℝ}
    (hr : 0 < r) (h1 : η_ero < 1)
    (hL0 : 0 < L) (hLh : L ≤ erodedPulseWidth r η_ero)
    (hLhr : 2 * r ≤ L + erodedPulseWidth r η_ero) :
    solidPulseConv r (erodedPulseWidth r η_ero) (L / 2) =
      1 - (1 / 2) * (1 - (erodedPulseWidth r η_ero - L) / (2 * r)) ^ 2 := by
  set h := erodedPulseWidth r η_ero
  have hh2r : h < 2 * r := erodedPulseWidth_lt_two_mul hr h1
  have hsub : L / 2 - h / 2 = (L - h) / 2 := by ring
  have hadd : L / 2 + h / 2 = (L + h) / 2 := by ring
  have hlo : max (-r) (L / 2 - h / 2) = (L - h) / 2 := by
    rw [hsub]
    exact max_eq_right (by linarith)
  have hhi : min r (L / 2 + h / 2) = r := by
    rw [hadd]
    exact min_eq_left (by linarith)
  have hdom : max (-r) (L / 2 - h / 2) ≤ min r (L / 2 + h / 2) := by
    rw [hlo, hhi]
    linarith
  have hant_lo : hatAntideriv r ((L - h) / 2) =
      ((L - h) / 2) / r + ((L - h) / 2) ^ 2 / (2 * r ^ 2) := by
    rcases eq_or_lt_of_le (by linarith : (L - h) / 2 ≤ 0) with heq | hlt
    · rw [heq]
      simp
    · exact hatAntideriv_of_neg hlt
  rw [solidPulseConv_eq_antideriv hr hdom, hlo, hhi, hatAntideriv_of_nonneg hr.le, hant_lo]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- Inversion in Regime (d), yielding Table 1 Row 1. -/
theorem regimeD_solve {r η_ero L η_i : ℝ}
    (hr : 0 < r) (h1 : η_ero < 1)
    (hL0 : 0 < L) (hLh : L ≤ erodedPulseWidth r η_ero)
    (hLhr : 2 * r ≤ L + erodedPulseWidth r η_ero) (hη1 : η_i ≤ 1) :
    solidPulseConv r (erodedPulseWidth r η_ero) (L / 2) = η_i ↔
      L / r = 2 * Real.sqrt (2 - 2 * η_i) - 2 * Real.sqrt (1 - η_ero) := by
  rw [solidPulseConv_regimeD hr h1 hL0 hLh hLhr]
  have hh2r : erodedPulseWidth r η_ero < 2 * r := erodedPulseWidth_lt_two_mul hr h1
  have hr_ne : r ≠ 0 := hr.ne'
  have hnonneg : 0 ≤ 1 - (erodedPulseWidth r η_ero - L) / (2 * r) := by
    have hdiv : (erodedPulseWidth r η_ero - L) / (2 * r) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hhr : erodedPulseWidth r η_ero / r = 2 * (1 - Real.sqrt (1 - η_ero)) :=
    erodedPulseWidth_div hr.ne'
  constructor
  · intro heq
    have hsq : (1 - (erodedPulseWidth r η_ero - L) / (2 * r)) ^ 2 = 2 - 2 * η_i := by linarith
    have hsqrt : 1 - (erodedPulseWidth r η_ero - L) / (2 * r) = Real.sqrt (2 - 2 * η_i) := by
      rw [← hsq, Real.sqrt_sq hnonneg]
    have hdiff : (erodedPulseWidth r η_ero - L) / r = 2 - 2 * Real.sqrt (2 - 2 * η_i) := by
      have h1' : (erodedPulseWidth r η_ero - L) / r =
          2 * ((erodedPulseWidth r η_ero - L) / (2 * r)) := by field_simp
      linarith
    have hsplit : (erodedPulseWidth r η_ero - L) / r = erodedPulseWidth r η_ero / r - L / r :=
      sub_div _ _ _
    linarith
  · intro hLr
    have hsplit : (erodedPulseWidth r η_ero - L) / r = erodedPulseWidth r η_ero / r - L / r :=
      sub_div _ _ _
    have hdiff : (erodedPulseWidth r η_ero - L) / r = 2 - 2 * Real.sqrt (2 - 2 * η_i) := by linarith
    have h1' : 1 - (erodedPulseWidth r η_ero - L) / (2 * r) = Real.sqrt (2 - 2 * η_i) := by
      have h2' : (erodedPulseWidth r η_ero - L) / (2 * r) =
          ((erodedPulseWidth r η_ero - L) / r) / 2 := by field_simp
      linarith
    rw [h1', Real.sq_sqrt (by linarith)]
    ring

/-- Threshold applicability conditions in Regime (d) (Table 1 Row 1). -/
theorem regimeD_thresholds {r η_ero L η_i : ℝ}
    (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1) (hη1 : η_i ≤ 1)
    (heq : L / r = 2 * Real.sqrt (2 - 2 * η_i) - 2 * Real.sqrt (1 - η_ero)) :
    (L < erodedPulseWidth r η_ero ↔ 1 / 2 < η_i) ∧
      (2 * r < L + erodedPulseWidth r η_ero ↔ η_i < 2 * η_ero - 1) := by
  set s := Real.sqrt (1 - η_ero)
  set v := Real.sqrt (2 - 2 * η_i)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hsq_s : s ^ 2 = 1 - η_ero := Real.sq_sqrt (by linarith)
  have hsq_v : v ^ 2 = 2 - 2 * η_i := Real.sq_sqrt (by linarith)
  have hhr : erodedPulseWidth r η_ero / r = 2 * (1 - s) := erodedPulseWidth_div hr.ne'
  constructor
  · rw [← div_lt_div_iff_of_pos_right hr, heq, hhr]
    constructor
    · intro hlt
      have hv1 : v < 1 := by linarith
      have hsq_lt : v ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith) hv1
      linarith
    · intro hlt
      have hsq_lt : v ^ 2 < 1 ^ 2 := by linarith
      have hv1 : v < 1 := by nlinarith
      linarith
  · have hsum : (L + erodedPulseWidth r η_ero) / r = L / r + erodedPulseWidth r η_ero / r :=
      add_div _ _ _
    have h2r : (2 * r) / r = 2 := by field_simp [hr.ne']
    rw [← div_lt_div_iff_of_pos_right hr, h2r, hsum, heq, hhr]
    constructor
    · intro hlt
      have hvs : 2 * s < v := by linarith
      have hsq_lt : (2 * s) ^ 2 < v ^ 2 := sq_lt_sq' (by linarith) hvs
      nlinarith
    · intro hlt
      have hsq_lt : (2 * s) ^ 2 < v ^ 2 := by nlinarith
      have hvs : 2 * s < v := by nlinarith
      linarith

private lemma regimeD_le_of_thresholds {r η_ero L η_i : ℝ}
    (hr : 0 < r) (h0 : 0 < η_ero) (h1 : η_ero < 1) (hη1 : η_i ≤ 1)
    (heq : L / r = 2 * Real.sqrt (2 - 2 * η_i) - 2 * Real.sqrt (1 - η_ero))
    (hc1 : 1 / 2 ≤ η_i) (hc2 : η_i ≤ 2 * η_ero - 1) :
    L ≤ erodedPulseWidth r η_ero ∧ 2 * r ≤ L + erodedPulseWidth r η_ero := by
  set s := Real.sqrt (1 - η_ero)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsq : s ^ 2 = 1 - η_ero := Real.sq_sqrt (by linarith)
  have hhr : erodedPulseWidth r η_ero / r = 2 * (1 - s) := erodedPulseWidth_div hr.ne'
  constructor
  · rcases eq_or_lt_of_le hc1 with rfl | hlt
    · have h2 : 2 - 2 * (1 / 2 : ℝ) = 1 ^ 2 := by norm_num
      rw [← div_le_div_iff_of_pos_right hr, heq, h2, Real.sqrt_sq zero_le_one, hhr]
      linarith
    · exact ((regimeD_thresholds hr h0 h1 hη1 heq).1.mpr hlt).le
  · rcases eq_or_lt_of_le hc2 with rfl | hlt
    · have h2 : 2 - 2 * (2 * η_ero - 1) = (2 * s) ^ 2 := by nlinarith
      have hsum : (L + erodedPulseWidth r η_ero) / r = L / r + erodedPulseWidth r η_ero / r :=
        add_div _ _ _
      have h2r : (2 * r) / r = 2 := by field_simp [hr.ne']
      rw [← div_le_div_iff_of_pos_right hr, h2r, hsum, heq, h2, Real.sqrt_sq (by linarith), hhr]
      linarith
    · exact ((regimeD_thresholds hr h0 h1 hη1 heq).2.mpr hlt).le

/-! ### Piecewise Analytical Minimum Length Scale Formulas (Table 1) -/

/-- Piecewise analytical solid minimum length scale ratio `2 * r_min.Solid / r_fil` as a
function of `(η_ero, η_i)` (Table 1, Rows 1–4). -/
@[expose]
def solidLengthRatio (η_ero η_i : ℝ) : ℝ :=
  if η_i ≤ 2 * η_ero - 1 ∧ 1 / 2 ≤ η_i then
    2 * Real.sqrt (2 - 2 * η_i) - 2 * Real.sqrt (1 - η_ero)
  else if 2 * η_ero - 2 + 2 * Real.sqrt (1 - η_ero) ≤ η_i ∧ 2 * η_ero - 1 < η_i then
    2 * Real.sqrt (η_ero - η_i)
  else if η_i < 4 - 4 * Real.sqrt (1 - η_ero) - 2 * η_ero ∧ η_i < 1 / 2 then
    4 - 2 * Real.sqrt (1 - η_ero) - 2 * Real.sqrt (2 * η_i)
  else
    2 - η_i / (1 - Real.sqrt (1 - η_ero))

lemma solidLengthRatio_def (η_ero η_i : ℝ) :
    solidLengthRatio η_ero η_i =
      if η_i ≤ 2 * η_ero - 1 ∧ 1 / 2 ≤ η_i then
        2 * Real.sqrt (2 - 2 * η_i) - 2 * Real.sqrt (1 - η_ero)
      else if 2 * η_ero - 2 + 2 * Real.sqrt (1 - η_ero) ≤ η_i ∧ 2 * η_ero - 1 < η_i then
        2 * Real.sqrt (η_ero - η_i)
      else if η_i < 4 - 4 * Real.sqrt (1 - η_ero) - 2 * η_ero ∧ η_i < 1 / 2 then
        4 - 2 * Real.sqrt (1 - η_ero) - 2 * Real.sqrt (2 * η_i)
      else
        2 - η_i / (1 - Real.sqrt (1 - η_ero)) :=
  rfl

/-- Table 1, Row 1 (Solid Zone 1). -/
theorem solidLengthRatio_zone1 {η_ero η_i : ℝ}
    (hc1 : η_i ≤ 2 * η_ero - 1) (hc2 : 1 / 2 ≤ η_i) :
    solidLengthRatio η_ero η_i = 2 * Real.sqrt (2 - 2 * η_i) - 2 * Real.sqrt (1 - η_ero) := by
  rw [solidLengthRatio_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc1, hc2⟩ h

/-- Table 1, Row 2 (Solid Zone 2, including shared boundary `η_i = 2 * η_ero - 1`). -/
theorem solidLengthRatio_zone2 {η_ero η_i : ℝ}
    (h0 : 0 < η_ero) (h1 : η_ero < 1)
    (hc1 : 2 * η_ero - 2 + 2 * Real.sqrt (1 - η_ero) ≤ η_i) (hc2 : 2 * η_ero - 1 ≤ η_i) :
    solidLengthRatio η_ero η_i = 2 * Real.sqrt (η_ero - η_i) := by
  rcases eq_or_lt_of_le hc2 with rfl | hlt
  · set s := Real.sqrt (1 - η_ero)
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hsq : s ^ 2 = 1 - η_ero := Real.sq_sqrt (by linarith)
    have h2 : 2 - 2 * (2 * η_ero - 1) = (2 * s) ^ 2 := by nlinarith
    have h3 : η_ero - (2 * η_ero - 1) = s ^ 2 := by linarith
    by_cases hhalf : 1 / 2 ≤ 2 * η_ero - 1
    · rw [solidLengthRatio_zone1 le_rfl hhalf, h2, h3, Real.sqrt_sq (by linarith),
        Real.sqrt_sq hs0.le]
      ring
    · have hnot1 : ¬ (2 * η_ero - 1 ≤ 2 * η_ero - 1 ∧ 1 / 2 ≤ 2 * η_ero - 1) :=
        fun h ↦ hhalf h.2
      have hnot2 :
          ¬ (2 * η_ero - 2 + 2 * Real.sqrt (1 - η_ero) ≤ 2 * η_ero - 1 ∧
            2 * η_ero - 1 < 2 * η_ero - 1) :=
        fun h ↦ lt_irrefl _ h.2
      have hnot3 :
          ¬ (2 * η_ero - 1 < 4 - 4 * Real.sqrt (1 - η_ero) - 2 * η_ero ∧
            2 * η_ero - 1 < 1 / 2) := by
        intro ⟨hlt3, _⟩
        change 2 * η_ero - 1 < 4 - 4 * s - 2 * η_ero at hlt3
        have hη_eq : η_ero = 1 - s ^ 2 := by linarith
        nlinarith
      rw [solidLengthRatio_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot3), h3, Real.sqrt_sq hs0.le]
      have hden : 1 - s ≠ 0 := by nlinarith
      change 2 - (2 * η_ero - 1) / (1 - s) = 2 * s
      calc
        2 - (2 * η_ero - 1) / (1 - s) = (2 * (1 - s) - (2 * η_ero - 1)) / (1 - s) := by
          field_simp
        _ = 2 * s * (1 - s) / (1 - s) := by
          congr 1
          nlinarith
        _ = 2 * s := by field_simp
  · rw [solidLengthRatio_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hlt)),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hc1, hlt⟩ h)]

/-- Table 1, Row 3 (Solid Zone 3, including shared boundaries). -/
theorem solidLengthRatio_zone3 {η_ero η_i : ℝ}
    (h0 : 0 < η_ero) (h1 : η_ero < 1)
    (hc1 : η_i ≤ 4 - 4 * Real.sqrt (1 - η_ero) - 2 * η_ero) (hc2 : η_i ≤ 1 / 2) :
    solidLengthRatio η_ero η_i = 4 - 2 * Real.sqrt (1 - η_ero) - 2 * Real.sqrt (2 * η_i) := by
  set s := Real.sqrt (1 - η_ero)
  obtain ⟨hs0, hs1, hsq⟩ := sqrt_one_sub_bounds h0 h1
  have hη_eq : η_ero = 1 - s ^ 2 := by linarith
  by_cases h1_case : η_i ≤ 2 * η_ero - 1 ∧ 1 / 2 ≤ η_i
  · have heq : η_i = 1 / 2 := le_antisymm hc2 h1_case.2
    rw [solidLengthRatio_zone1 h1_case.1 h1_case.2, heq]
    norm_num
    ring
  · have hnot2 :
        ¬ (2 * η_ero - 2 + 2 * Real.sqrt (1 - η_ero) ≤ η_i ∧ 2 * η_ero - 1 < η_i) := by
      intro ⟨h1', h2'⟩
      change 2 * η_ero - 2 + 2 * s ≤ η_i at h1'
      rw [hη_eq] at hc1 h1' h2'
      nlinarith
    rw [solidLengthRatio_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h1_case),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
    split_ifs with h3
    · rfl
    · have hcases : η_i = 4 - 4 * s - 2 * η_ero ∨ η_i = 1 / 2 := by
        by_cases hlt1 : η_i < 4 - 4 * s - 2 * η_ero
        · right
          exact le_antisymm hc2 (not_lt.mp fun hlt2 ↦ h3 ⟨hlt1, hlt2⟩)
        · left
          exact le_antisymm hc1 (not_lt.mp hlt1)
      rcases hcases with rfl | rfl
      · have h2 : 2 * (4 - 4 * s - 2 * η_ero) = (2 * (1 - s)) ^ 2 := by
          rw [hη_eq]
          nlinarith
        rw [h2, Real.sqrt_sq (by linarith)]
        have hden : 1 - s ≠ 0 := by linarith
        change 2 - (4 - 4 * s - 2 * η_ero) / (1 - s) = 4 - 2 * s - 2 * (2 * (1 - s))
        calc
          2 - (4 - 4 * s - 2 * η_ero) / (1 - s)
            = 2 - (2 * (1 - s) ^ 2) / (1 - s) := by
              congr 2
              rw [hη_eq]
              nlinarith
          _ = 4 - 2 * s - 2 * (2 * (1 - s)) := by
              field_simp
              ring
      · have hs_le : 1 / 2 < s := by
          by_contra hle
          push Not at hle
          apply h1_case
          refine ⟨?_, le_rfl⟩
          rw [hη_eq]
          nlinarith
        rw [hη_eq] at hc1
        nlinarith

/-- Table 1, Row 4 (Solid Zone 4, including shared boundaries). -/
theorem solidLengthRatio_zone4 {η_ero η_i : ℝ}
    (h0 : 0 < η_ero) (h1 : η_ero < 1)
    (hc1 : 4 - 4 * Real.sqrt (1 - η_ero) - 2 * η_ero ≤ η_i)
    (hc2 : η_i ≤ 2 * η_ero - 2 + 2 * Real.sqrt (1 - η_ero)) :
    solidLengthRatio η_ero η_i = 2 - η_i / (1 - Real.sqrt (1 - η_ero)) := by
  set s := Real.sqrt (1 - η_ero)
  obtain ⟨hs0, hs1, hsq⟩ := sqrt_one_sub_bounds h0 h1
  have hη_eq : η_ero = 1 - s ^ 2 := by linarith
  have hden : 1 - s ≠ 0 := by linarith
  by_cases h1_case : η_i ≤ 2 * η_ero - 1 ∧ 1 / 2 ≤ η_i
  · have h1' := h1_case.1
    have h2' := h1_case.2
    rw [hη_eq] at hc1 h1'
    have hs_eq : s = 1 / 2 := by nlinarith
    have hηi_eq : η_i = 1 / 2 := by nlinarith
    rw [solidLengthRatio_zone1 h1_case.1 h1_case.2, hηi_eq]
    change 2 * Real.sqrt (2 - 2 * (1 / 2)) - 2 * s = 2 - 1 / 2 / (1 - s)
    rw [hs_eq]
    norm_num
  · rw [solidLengthRatio_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h1_case)]
    split_ifs with h2 h3
    · have heq : η_i = 2 * η_ero - 2 + 2 * s := le_antisymm hc2 h2.1
      rw [heq]
      have hsub : η_ero - (2 * η_ero - 2 + 2 * s) = (1 - s) ^ 2 := by
        rw [hη_eq]
        nlinarith
      rw [hsub, Real.sqrt_sq (by linarith)]
      change 2 * (1 - s) = 2 - (2 * η_ero - 2 + 2 * s) / (1 - s)
      calc
        2 * (1 - s) = 2 - (2 * s * (1 - s)) / (1 - s) := by field_simp
        _ = 2 - (2 * η_ero - 2 + 2 * s) / (1 - s) := by
          congr 2
          rw [hη_eq]
          nlinarith
    · exact absurd h3.1 (not_lt.mpr hc1)
    · rfl

/-- Positivity of `solidLengthRatio η_ero η_i` for `0 < η_i < η_ero < 1`. -/
theorem solidLengthRatio_pos {η_ero η_i : ℝ}
    (h0 : 0 < η_i) (hi : η_i < η_ero) (h1 : η_ero < 1) :
    0 < solidLengthRatio η_ero η_i := by
  set s := Real.sqrt (1 - η_ero)
  obtain ⟨hs0, hs1, hsq⟩ := sqrt_one_sub_bounds (lt_trans h0 hi) h1
  rw [solidLengthRatio_def]
  split_ifs with h1' h2' h3'
  · have hlt : 1 - η_ero < 2 - 2 * η_i := by linarith
    have hsqrt : s < Real.sqrt (2 - 2 * η_i) := Real.sqrt_lt_sqrt (by linarith) hlt
    linarith
  · have hsqrt : 0 < Real.sqrt (η_ero - η_i) := Real.sqrt_pos.mpr (by linarith)
    linarith
  · have hlt : 2 * η_i < (2 - s) ^ 2 := by nlinarith
    have hsqrt : Real.sqrt (2 * η_i) < 2 - s := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 - s)]
      exact Real.sqrt_lt_sqrt (by linarith) hlt
    linarith
  · have hlt : η_i < 2 * (1 - s) := by nlinarith
    have hdiv : η_i / (1 - s) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith

/-- Upper bound `solidLengthRatio η_ero η_i < 4 - 2 * √(1 - η_ero)` (`L < 2 * r + h`) for
`0 < η_i < η_ero < 1`. -/
theorem solidLengthRatio_lt_four_sub {η_ero η_i : ℝ}
    (h0 : 0 < η_i) (hi : η_i < η_ero) (h1 : η_ero < 1) :
    solidLengthRatio η_ero η_i < 4 - 2 * Real.sqrt (1 - η_ero) := by
  set s := Real.sqrt (1 - η_ero)
  obtain ⟨hs0, hs1, hsq⟩ := sqrt_one_sub_bounds (lt_trans h0 hi) h1
  rw [solidLengthRatio_def]
  split_ifs with h1' h2' h3'
  · have hsqrt : Real.sqrt (2 - 2 * η_i) < 2 := by
      calc
        Real.sqrt (2 - 2 * η_i) < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    linarith
  · have hsqrt : Real.sqrt (η_ero - η_i) < 2 - s := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 - s)]
      exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
    linarith
  · have hsqrt : 0 < Real.sqrt (2 * η_i) := Real.sqrt_pos.mpr (by linarith)
    linarith
  · have hpos : 0 < η_i / (1 - s) := div_pos h0 (by linarith)
    linarith

/-- At `η_i = η_ero`, the solid minimum length scale vanishes (`L(η_ero) = 0`). -/
theorem solidLengthRatio_eq_zero_at_ero {η_ero : ℝ} (h0 : 0 < η_ero) (h1 : η_ero < 1) :
    solidLengthRatio η_ero η_ero = 0 := by
  set s := Real.sqrt (1 - η_ero)
  obtain ⟨hs0, hs1, hsq⟩ := sqrt_one_sub_bounds h0 h1
  rw [solidLengthRatio_zone2 h0 h1 (by nlinarith) (by nlinarith), sub_self, Real.sqrt_zero,
    mul_zero]

/-- Strict antitonicity of `solidLengthRatio η_ero` in `η_i` on `(0, η_ero]`. -/
theorem solidLengthRatio_anti {η_ero η₁ η₂ : ℝ}
    (h0 : 0 < η_ero) (h1 : η_ero < 1) (hη₁ : 0 < η₁) (h12 : η₁ < η₂) (hη₂ : η₂ ≤ η_ero) :
    solidLengthRatio η_ero η₂ < solidLengthRatio η_ero η₁ := by
  set s := Real.sqrt (1 - η_ero)
  obtain ⟨hs0, hs1, hsq⟩ := sqrt_one_sub_bounds h0 h1
  have hη_eq : η_ero = 1 - s ^ 2 := by linarith
  set a := 4 - 4 * s - 2 * η_ero
  set b := 2 * η_ero - 2 + 2 * s
  set c := 2 * η_ero - 1
  have hb_lt_ero : b < η_ero := by
    dsimp only [b]
    rw [hη_eq]
    nlinarith
  have hc_lt_ero : c < η_ero := by
    dsimp only [c]
    rw [hη_eq]
    nlinarith
  have hanti_z3 : ∀ x y, 0 < x → x < y → y ≤ min a (1 / 2) →
      solidLengthRatio η_ero y < solidLengthRatio η_ero x := by
    intro x y hx hxy hy
    rw [solidLengthRatio_zone3 h0 h1
          (le_trans hy (min_le_left _ _)) (le_trans hy (min_le_right _ _)),
        solidLengthRatio_zone3 h0 h1
          (le_trans (le_trans hxy.le hy) (min_le_left _ _))
          (le_trans (le_trans hxy.le hy) (min_le_right _ _))]
    have hlt := Real.sqrt_lt_sqrt (by linarith) (by linarith : 2 * x < 2 * y)
    linarith
  have hanti_z4 : ∀ x y, a ≤ x → x < y → y ≤ b →
      solidLengthRatio η_ero y < solidLengthRatio η_ero x := by
    intro x y hx hxy hy
    rw [solidLengthRatio_zone4 h0 h1 hx (le_trans hxy.le hy),
      solidLengthRatio_zone4 h0 h1 (le_trans hx hxy.le) hy]
    have hdiv := div_lt_div_of_pos_right hxy (by linarith : 0 < 1 - s)
    linarith
  have hanti_z2 : ∀ x y, max b c ≤ x → x < y → y ≤ η_ero →
      solidLengthRatio η_ero y < solidLengthRatio η_ero x := by
    intro x y hx hxy hy
    rw [solidLengthRatio_zone2 h0 h1
          (le_trans (le_max_left _ _) hx) (le_trans (le_max_right _ _) hx),
        solidLengthRatio_zone2 h0 h1
          (le_trans (le_max_left _ _) (le_trans hx hxy.le))
          (le_trans (le_max_right _ _) (le_trans hx hxy.le))]
    have hlt := Real.sqrt_lt_sqrt (by linarith) (by linarith : η_ero - y < η_ero - x)
    linarith
  have hanti_z1 : ∀ x y, 1 / 2 ≤ x → x < y → y ≤ c →
      solidLengthRatio η_ero y < solidLengthRatio η_ero x := by
    intro x y hx hxy hy
    rw [solidLengthRatio_zone1 (le_trans hxy.le hy) hx,
      solidLengthRatio_zone1 hy (le_trans hx hxy.le)]
    have hlt := Real.sqrt_lt_sqrt (by linarith) (by linarith : 2 - 2 * y < 2 - 2 * x)
    linarith
  by_cases hs_half : 1 / 2 ≤ s
  · have ha_le_b : a ≤ b := by
      dsimp only [a, b]
      rw [hη_eq]
      nlinarith
    have ha_le_half : a ≤ 1 / 2 := by
      dsimp only [a]
      rw [hη_eq]
      nlinarith
    have hc_le_b : c ≤ b := by
      dsimp only [b, c]
      rw [hη_eq]
      nlinarith
    have hmin : min a (1 / 2) = a := min_eq_left ha_le_half
    have hmax : max b c = b := max_eq_left hc_le_b
    rcases le_or_gt η₂ a with h2a | ha2
    · exact hanti_z3 η₁ η₂ hη₁ h12 (by rw [hmin]; exact h2a)
    · rcases le_or_gt η₂ b with h2b | hb2
      · rcases le_or_gt a η₁ with ha1 | h1a
        · exact hanti_z4 η₁ η₂ ha1 h12 h2b
        · exact lt_trans (hanti_z4 a η₂ le_rfl ha2 h2b)
            (hanti_z3 η₁ a hη₁ h1a (by rw [hmin]))
      · rcases le_or_gt b η₁ with hb1 | h1b
        · exact hanti_z2 η₁ η₂ (by rw [hmax]; exact hb1) h12 hη₂
        · have h_b : solidLengthRatio η_ero η₂ < solidLengthRatio η_ero b :=
            hanti_z2 b η₂ (by rw [hmax]) hb2 hη₂
          rcases le_or_gt a η₁ with ha1 | h1a
          · exact lt_trans h_b (hanti_z4 η₁ b ha1 h1b le_rfl)
          · rcases eq_or_lt_of_le ha_le_b with hab | hab_lt
            · exact lt_trans h_b (hanti_z3 η₁ b hη₁ h1b (by rw [hmin, hab]))
            · exact lt_trans h_b (lt_trans (hanti_z4 a b le_rfl hab_lt le_rfl)
                (hanti_z3 η₁ a hη₁ h1a (by rw [hmin])))
  · push Not at hs_half
    have hhalf_le_a : 1 / 2 ≤ a := by
      dsimp only [a]
      rw [hη_eq]
      nlinarith
    have hb_le_c : b ≤ c := by
      dsimp only [b, c]
      rw [hη_eq]
      nlinarith
    have hmin : min a (1 / 2) = 1 / 2 := min_eq_right hhalf_le_a
    have hmax : max b c = c := max_eq_right hb_le_c
    rcases le_or_gt η₂ (1 / 2) with h2h | hh2
    · exact hanti_z3 η₁ η₂ hη₁ h12 (by rw [hmin]; exact h2h)
    · rcases le_or_gt η₂ c with h2c | hc2
      · rcases le_or_gt (1 / 2) η₁ with hh1 | h1h
        · exact hanti_z1 η₁ η₂ hh1 h12 h2c
        · exact lt_trans (hanti_z1 (1 / 2) η₂ le_rfl hh2 h2c)
            (hanti_z3 η₁ (1 / 2) hη₁ h1h (by rw [hmin]))
      · rcases le_or_gt c η₁ with hc1 | h1c
        · exact hanti_z2 η₁ η₂ (by rw [hmax]; exact hc1) h12 hη₂
        · have h_c : solidLengthRatio η_ero η₂ < solidLengthRatio η_ero c :=
            hanti_z2 c η₂ (by rw [hmax]) hc2 hη₂
          rcases le_or_gt (1 / 2) η₁ with hh1 | h1h
          · exact lt_trans h_c (hanti_z1 η₁ c hh1 h1c le_rfl)
          · have hhc_lt : 1 / 2 < c := by
              dsimp only [c]
              rw [hη_eq]
              nlinarith
            exact lt_trans h_c (lt_trans (hanti_z1 (1 / 2) c le_rfl hhc_lt le_rfl)
              (hanti_z3 η₁ (1 / 2) hη₁ h1h (by rw [hmin])))

/-- Master equivalence between the 1D convolution threshold condition `ρ̃(L / 2) = η_i` and the
piecewise analytical formula `L / r = solidLengthRatio η_ero η_i` across all 4 regimes of
Table 1 (`0 < η_i < η_ero < 1`). -/
theorem solidPulseConv_eq_iff_div_eq_solidLengthRatio {r η_ero L η_i : ℝ}
    (hr : 0 < r) (hη0 : 0 < η_i) (hη : η_i < η_ero) (h1 : η_ero < 1)
    (hL0 : 0 < L) (hLmax : L ≤ 2 * r + erodedPulseWidth r η_ero) :
    solidPulseConv r (erodedPulseWidth r η_ero) (L / 2) = η_i ↔
      L / r = solidLengthRatio η_ero η_i := by
  have hero0 : 0 < η_ero := lt_trans hη0 hη
  set h := erodedPulseWidth r η_ero
  constructor
  · intro hconv
    rcases le_or_gt h L with hLh | hLh
    · rcases le_or_gt (L + h) (2 * r) with hLhr | hLhr
      · have hLr := (regimeA_solve hr hero0 h1 hLh hLhr).mp hconv
        have hth := (regimeA_thresholds hr hero0 h1 hLr).1.mp hLh
        have hth2 := (regimeA_thresholds hr hero0 h1 hLr).2.mp hLhr
        rw [hLr, solidLengthRatio_zone4 hero0 h1 hth2 hth]
      · have hLr := (regimeC_solve hr hLh hLhr hLmax hη0.le).mp hconv
        have hth := (regimeC_thresholds hr hero0 h1 hη0.le hLr).1.mp hLh
        have hth2 := (regimeC_thresholds hr hero0 h1 hη0.le hLr).2.mp hLhr
        rw [hLr, solidLengthRatio_zone3 hero0 h1 hth2.le hth]
    · rcases le_or_gt (L + h) (2 * r) with hLhr | hLhr
      · have hLr := (regimeB_solve hr hero0 h1 hL0 hLh.le hLhr hη.le).mp hconv
        have hth := (regimeB_thresholds hr hero0 h1 hη.le hLr).1.mp hLh
        have hth2 := (regimeB_thresholds hr hero0 h1 hη.le hLr).2.mp hLhr
        rw [hLr, solidLengthRatio_zone2 hero0 h1 hth.le hth2]
      · have hLr := (regimeD_solve hr h1 hL0 hLh.le hLhr.le (by linarith)).mp hconv
        have hth := (regimeD_thresholds hr hero0 h1 (by linarith) hLr).1.mp hLh
        have hth2 := (regimeD_thresholds hr hero0 h1 (by linarith) hLr).2.mp hLhr
        rw [hLr, solidLengthRatio_zone1 hth2.le hth.le]
  · intro hLr
    rw [solidLengthRatio_def] at hLr
    split_ifs at hLr with hz1 hz2 hz3
    · have ⟨hLh, hLhr⟩ := regimeD_le_of_thresholds hr hero0 h1 (by linarith) hLr hz1.2 hz1.1
      exact (regimeD_solve hr h1 hL0 hLh hLhr (by linarith)).mpr hLr
    · have ⟨hLh, hLhr⟩ := regimeB_le_of_thresholds hr hero0 h1 hη.le hLr hz2.1 hz2.2.le
      exact (regimeB_solve hr hero0 h1 hL0 hLh hLhr hη.le).mpr hLr
    · have hLh := (regimeC_thresholds hr hero0 h1 hη0.le hLr).1.mpr hz3.2.le
      have hLhr := (regimeC_thresholds hr hero0 h1 hη0.le hLr).2.mpr hz3.1
      exact (regimeC_solve hr hLh hLhr hLmax hη0.le).mpr hLr
    · set s := Real.sqrt (1 - η_ero)
      obtain ⟨hs0, hs1, hsq⟩ := sqrt_one_sub_bounds hero0 h1
      have hη_eq : η_ero = 1 - s ^ 2 := by linarith
      have hc1 : 4 - 4 * s - 2 * η_ero ≤ η_i := by
        by_contra hlt
        push Not at hlt
        have hhalf : 1 / 2 ≤ η_i := not_lt.mp fun hlt2 ↦ hz3 ⟨hlt, hlt2⟩
        rcases le_or_gt η_i (2 * η_ero - 1) with hle1 | hgt1
        · exact hz1 ⟨hle1, hhalf⟩
        · refine hz2 ⟨?_, hgt1⟩
          rw [hη_eq]
          nlinarith [sq_nonneg (2 * s - 1)]
      have hc2 : η_i ≤ 2 * η_ero - 2 + 2 * s := by
        by_contra hlt
        push Not at hlt
        have hlt' := hlt
        rw [hη_eq] at hlt'
        have hz2' : 2 * η_ero - 1 < η_i := by
          rw [hη_eq]
          nlinarith
        exact hz2 ⟨hlt.le, hz2'⟩
      have hLh := (regimeA_thresholds hr hero0 h1 hLr).1.mpr hc2
      have hLhr := (regimeA_thresholds hr hero0 h1 hLr).2.mpr hc1
      exact (regimeA_solve hr hero0 h1 hLh hLhr).mpr hLr

/-! ### Void Minimum Length Scale Formulas and Solid-Void Duality (Table 1, Rows 5–8) -/

/-- Piecewise analytical void minimum length scale ratio `2 * r_min.Void / r_fil` as a
function of `(η_dil, η_i)` (Table 1, Rows 5–8). -/
@[expose]
def voidLengthRatio (η_dil η_i : ℝ) : ℝ :=
  if 2 * η_dil ≤ η_i ∧ η_i ≤ 1 / 2 then
    2 * Real.sqrt (2 * η_i) - 2 * Real.sqrt η_dil
  else if η_i ≤ 2 * η_dil + 1 - 2 * Real.sqrt η_dil ∧ η_i < 2 * η_dil then
    2 * Real.sqrt (η_i - η_dil)
  else if 4 * Real.sqrt η_dil - 2 * η_dil - 1 < η_i ∧ 1 / 2 < η_i then
    4 - 2 * Real.sqrt η_dil - 2 * Real.sqrt (2 - 2 * η_i)
  else
    2 - (1 - η_i) / (1 - Real.sqrt η_dil)

lemma voidLengthRatio_def (η_dil η_i : ℝ) :
    voidLengthRatio η_dil η_i =
      if 2 * η_dil ≤ η_i ∧ η_i ≤ 1 / 2 then
        2 * Real.sqrt (2 * η_i) - 2 * Real.sqrt η_dil
      else if η_i ≤ 2 * η_dil + 1 - 2 * Real.sqrt η_dil ∧ η_i < 2 * η_dil then
        2 * Real.sqrt (η_i - η_dil)
      else if 4 * Real.sqrt η_dil - 2 * η_dil - 1 < η_i ∧ 1 / 2 < η_i then
        4 - 2 * Real.sqrt η_dil - 2 * Real.sqrt (2 - 2 * η_i)
      else
        2 - (1 - η_i) / (1 - Real.sqrt η_dil) :=
  rfl

/-- Exact solid-void duality `voidLengthRatio η_dil η_i = solidLengthRatio (1 - η_dil) (1 - η_i)`
reflecting `ρ_void = 1 - ρ_solid` (`Article.tex:451`). -/
theorem voidLengthRatio_eq_solidLengthRatio_dual (η_dil η_i : ℝ) :
    voidLengthRatio η_dil η_i = solidLengthRatio (1 - η_dil) (1 - η_i) := by
  rw [voidLengthRatio_def, solidLengthRatio_def]
  have h1 : (2 * η_dil ≤ η_i ∧ η_i ≤ 1 / 2) ↔
      (1 - η_i ≤ 2 * (1 - η_dil) - 1 ∧ 1 / 2 ≤ 1 - η_i) := by
    constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  have h2 : (η_i ≤ 2 * η_dil + 1 - 2 * Real.sqrt η_dil ∧ η_i < 2 * η_dil) ↔
      (2 * (1 - η_dil) - 2 + 2 * Real.sqrt (1 - (1 - η_dil)) ≤ 1 - η_i ∧
        2 * (1 - η_dil) - 1 < 1 - η_i) := by
    simp only [sub_sub_cancel]
    constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  have h3 : (4 * Real.sqrt η_dil - 2 * η_dil - 1 < η_i ∧ 1 / 2 < η_i) ↔
      (1 - η_i < 4 - 4 * Real.sqrt (1 - (1 - η_dil)) - 2 * (1 - η_dil) ∧ 1 - η_i < 1 / 2) := by
    simp only [sub_sub_cancel]
    constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [h1, h2, h3, sub_sub_cancel]
  split_ifs <;> ring_nf

/-- Table 1, Row 5 (Void Zone 1). -/
theorem voidLengthRatio_zone1 {η_dil η_i : ℝ}
    (hc1 : 2 * η_dil ≤ η_i) (hc2 : η_i ≤ 1 / 2) :
    voidLengthRatio η_dil η_i = 2 * Real.sqrt (2 * η_i) - 2 * Real.sqrt η_dil := by
  rw [voidLengthRatio_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc1, hc2⟩ h

/-- Table 1, Row 6 (Void Zone 2, including shared boundary `η_i = 2 * η_dil`). -/
theorem voidLengthRatio_zone2 {η_dil η_i : ℝ}
    (h0 : 0 < η_dil) (h1 : η_dil < 1)
    (hc1 : η_i ≤ 2 * η_dil + 1 - 2 * Real.sqrt η_dil) (hc2 : η_i ≤ 2 * η_dil) :
    voidLengthRatio η_dil η_i = 2 * Real.sqrt (η_i - η_dil) := by
  rw [voidLengthRatio_eq_solidLengthRatio_dual,
    solidLengthRatio_zone2 (by linarith) (by linarith) (by simp only [sub_sub_cancel]; linarith)
      (by linarith)]
  congr 2
  ring

/-- Table 1, Row 7 (Void Zone 3, including shared boundaries). -/
theorem voidLengthRatio_zone3 {η_dil η_i : ℝ}
    (h0 : 0 < η_dil) (h1 : η_dil < 1)
    (hc1 : 4 * Real.sqrt η_dil - 2 * η_dil - 1 ≤ η_i) (hc2 : 1 / 2 ≤ η_i) :
    voidLengthRatio η_dil η_i = 4 - 2 * Real.sqrt η_dil - 2 * Real.sqrt (2 - 2 * η_i) := by
  rw [voidLengthRatio_eq_solidLengthRatio_dual,
    solidLengthRatio_zone3 (by linarith) (by linarith) (by simp only [sub_sub_cancel]; linarith)
      (by linarith)]
  simp only [sub_sub_cancel]
  congr 3
  ring

/-- Table 1, Row 8 (Void Zone 4, including shared boundaries). -/
theorem voidLengthRatio_zone4 {η_dil η_i : ℝ}
    (h0 : 0 < η_dil) (h1 : η_dil < 1)
    (hc1 : η_i ≤ 4 * Real.sqrt η_dil - 2 * η_dil - 1)
    (hc2 : 2 * η_dil + 1 - 2 * Real.sqrt η_dil ≤ η_i) :
    voidLengthRatio η_dil η_i = 2 - (1 - η_i) / (1 - Real.sqrt η_dil) := by
  rw [voidLengthRatio_eq_solidLengthRatio_dual,
    solidLengthRatio_zone4 (by linarith) (by linarith) (by simp only [sub_sub_cancel]; linarith)
      (by simp only [sub_sub_cancel]; linarith)]
  simp only [sub_sub_cancel]

/-- Positivity of `voidLengthRatio η_dil η_i` for `0 < η_dil < η_i < 1`. -/
theorem voidLengthRatio_pos {η_dil η_i : ℝ}
    (h0 : 0 < η_dil) (hi : η_dil < η_i) (h1 : η_i < 1) :
    0 < voidLengthRatio η_dil η_i := by
  rw [voidLengthRatio_eq_solidLengthRatio_dual]
  exact solidLengthRatio_pos (by linarith) (by linarith) (by linarith)

/-- At `η_i = η_dil`, the void minimum length scale vanishes (`L(η_dil) = 0`). -/
theorem voidLengthRatio_eq_zero_at_dil {η_dil : ℝ} (h0 : 0 < η_dil) (h1 : η_dil < 1) :
    voidLengthRatio η_dil η_dil = 0 := by
  rw [voidLengthRatio_eq_solidLengthRatio_dual]
  exact solidLengthRatio_eq_zero_at_ero (by linarith) (by linarith)

/-- Strict monotonicity of `voidLengthRatio η_dil` in `η_i` on `[η_dil, 1)`. -/
theorem voidLengthRatio_strictMono {η_dil η₁ η₂ : ℝ}
    (h0 : 0 < η_dil) (hη₁ : η_dil ≤ η₁) (h12 : η₁ < η₂) (hη₂ : η₂ < 1) :
    voidLengthRatio η_dil η₁ < voidLengthRatio η_dil η₂ := by
  rw [voidLengthRatio_eq_solidLengthRatio_dual, voidLengthRatio_eq_solidLengthRatio_dual]
  exact solidLengthRatio_anti (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- Filtered density `1 - solidPulseConv r h x` of a 1D void cavity `1 - 1_{[-h/2, h/2]}` of
width `h` under the hat filter of radius `r` (`Article.tex:451`). -/
@[expose]
def voidCavityConv (r h x : ℝ) : ℝ :=
  1 - solidPulseConv r h x

lemma voidCavityConv_def (r h x : ℝ) :
    voidCavityConv r h x = 1 - solidPulseConv r h x :=
  rfl

/-- Equivalence between the 1D void cavity threshold condition `ρ̃_void(L / 2) = η_i` and the
void minimum length scale ratio `L / r = voidLengthRatio η_dil η_i` (`Article.tex:451`). -/
theorem voidCavityConv_eq_iff_div_eq_voidLengthRatio {r η_dil L η_i : ℝ}
    (hr : 0 < r) (h0 : 0 < η_dil) (hη : η_dil < η_i) (h1 : η_i < 1)
    (hL0 : 0 < L) (hLmax : L ≤ 2 * r + erodedPulseWidth r (1 - η_dil)) :
    voidCavityConv r (erodedPulseWidth r (1 - η_dil)) (L / 2) = η_i ↔
      L / r = voidLengthRatio η_dil η_i := by
  rw [voidCavityConv_def, voidLengthRatio_eq_solidLengthRatio_dual]
  have hiff : 1 - solidPulseConv r (erodedPulseWidth r (1 - η_dil)) (L / 2) = η_i ↔
      solidPulseConv r (erodedPulseWidth r (1 - η_dil)) (L / 2) = 1 - η_i := by
    constructor <;> intro h <;> linarith
  rw [hiff]
  exact solidPulseConv_eq_iff_div_eq_solidLengthRatio hr (sub_pos.mpr h1) (by linarith)
    (by linarith) hL0 hLmax

end

end Papers.arxiv_2101_08605

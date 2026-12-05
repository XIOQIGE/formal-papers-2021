module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro J. Freitas, "The Golden Angle is not
   Constructible", arXiv:2101.10818 (v1), https://arxiv.org/abs/2101.10818. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.Real.GoldenRatio
public import PaperLib.Geometry.Euclidean.RulerCompass.Basic

/-!
# Golden Section, Golden Angle, Chord Functions, and Almada Negreiros Construction

This module formalizes the foundational definitions and geometric identities of Pedro J. Freitas,
*The Golden Angle is not Constructible* (`arXiv:2101.10818v1`):

* **Golden section of segments and circles** (`golden.tex`, eqs. `(1)`–`(2)`, Fig. 1):
  `IsGoldenSection`, `goldenArcAlpha`, `goldenAngle`, `goldenAnglePoint`, and their algebraic and
  trigonometric properties.
* **Chord and inverse chord functions** (`golden.tex`, Fig. 3): `chr` and `arcchr`, together with
  their inverse relations and relation to Euclidean chord distance on the unit circle.
* **Almada Negreiros approximate construction** (`golden.tex`, Fig. 2): `almadaSideA`,
  `almadaChordB`, `almadaArcAC`, `almadaArcBC`, and the explicit planar pentagram and circle
  configuration (`almadaPointA`, `almadaPointB`, `almadaPointC`), verifying the three geometric
  facts used in the paper to derive
  $\mathrm{arc}(BC) = \pi - 2\arcsin(\varphi^{-1}\sin(\pi/5))$.

## Main declarations

* `Papers.arxiv_2101_10818.IsGoldenSection`, `isGoldenSection_def`, `isGoldenSection_iff`,
  `IsGoldenSection.div_eq_goldenRatio`, `IsGoldenSection.left_eq`, `IsGoldenSection.right_eq`,
  `isGoldenSection_of_mul`.
* `Papers.arxiv_2101_10818.goldenArcAlpha`, `Papers.arxiv_2101_10818.goldenAngle`,
  `goldenArcAlpha_add_goldenAngle`, `isGoldenSection_goldenArcAlpha_goldenAngle`,
  `cos_goldenAngle_eq`, `sin_goldenAngle_eq`, `goldenAnglePoint`.
* `Papers.arxiv_2101_10818.chr`, `Papers.arxiv_2101_10818.arcchr`, `arcchr_chr`, `chr_arcchr`,
  `dist_unitCirclePoint_eq_chr`.
* `Papers.arxiv_2101_10818.almadaSideA`, `Papers.arxiv_2101_10818.almadaChordB`,
  `Papers.arxiv_2101_10818.almadaArcAC`, `Papers.arxiv_2101_10818.almadaArcBC`,
  `almadaArcBC_eq`, `almadaPointA`, `almadaPointB`, `almadaPointC`, `radToDeg`.

## Source correspondence

* `golden.tex` (eq. ``, L28–35):
  `IsGoldenSection`, `IsGoldenSection.div_eq_goldenRatio`, `IsGoldenSection.left_eq`,
  `IsGoldenSection.right_eq`, `isGoldenSection_of_mul`.
* `golden.tex` (eq. ``, Fig. 1 `angulo_ouro.tex`,
  L36–45): `goldenArcAlpha`, `goldenAngle`, `goldenAnglePoint`, `radToDeg`,
  `goldenArcAlpha_add_goldenAngle`, `isGoldenSection_goldenArcAlpha_goldenAngle`.
* `golden.tex` (Fig. 3 `corda1.tex`, L90–99):
  `chr`, `arcchr`, `arcchr_chr`, `chr_arcchr`, `dist_unitCirclePoint_eq_chr`.
* `golden.tex` (Fig. 2 `ps-C25-42.tex`, L77–89, L100–103):
  `almadaSideA`, `almadaChordB`, `almadaArcAC`, `almadaArcBC`, `almadaArcBC_eq`,
  `almadaPointA`, `almadaPointB`, `almadaPointC`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_10818

open Real EuclideanGeometry Metric Set

/-! ### Golden section of a line segment and circle -/

section GoldenSection

/-- Two positive real lengths `a > b > 0` divide a segment of total length `a + b` according to
the golden ratio when `(a + b) / a = a / b` (`golden.tex`, eq. `\eqref{goldensection}`). -/
def IsGoldenSection (a b : ℝ) : Prop :=
  0 < b ∧ b < a ∧ (a + b) / a = a / b

/-- Definitional unfolding of `IsGoldenSection`. -/
lemma isGoldenSection_def (a b : ℝ) :
    IsGoldenSection a b ↔ 0 < b ∧ b < a ∧ (a + b) / a = a / b :=
  Iff.rfl

/-- Characterization of `IsGoldenSection`. -/
@[simp]
lemma isGoldenSection_iff {a b : ℝ} :
    IsGoldenSection a b ↔ 0 < b ∧ b < a ∧ (a + b) / a = a / b :=
  Iff.rfl

/-- Useful algebraic identity `1 - 1 / φ = 1 / φ ^ 2` for `Real.goldenRatio`. -/
lemma one_sub_inv_goldenRatio : 1 - 1 / Real.goldenRatio = 1 / Real.goldenRatio ^ 2 := by
  set φ := Real.goldenRatio
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hsq_ne : φ ^ 2 ≠ 0 := pow_ne_zero 2 hne
  rw [sub_eq_iff_eq_add, one_div, one_div]
  apply mul_right_cancel₀ hsq_ne
  calc (1 : ℝ) * φ ^ 2 = φ + 1 := by rw [one_mul, hsq]
    _ = (φ⁻¹ + (φ ^ 2)⁻¹) * φ ^ 2 := by
          rw [add_mul, inv_mul_cancel₀ hsq_ne, sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = ((φ ^ 2)⁻¹ + φ⁻¹) * φ ^ 2 := by rw [add_comm]

/-- If `(a, b)` is a golden section, then the common ratio `a / b` equals `Real.goldenRatio`. -/
theorem IsGoldenSection.div_eq_goldenRatio {a b : ℝ} (h : IsGoldenSection a b) :
    a / b = Real.goldenRatio := by
  obtain ⟨hb, hba, hratio⟩ := h
  have ha : 0 < a := hb.trans hba
  set r := a / b
  have hr_pos : 0 < r := div_pos ha hb
  have hquad : r ^ 2 - r - 1 = 0 := by
    have h1 : 1 + b / a = r := by
      have : (a + b) / a = 1 + b / a := by
        rw [add_div, div_self ha.ne']
      linarith
    have h2 : b / a = r⁻¹ := (inv_div a b).symm
    rw [h2] at h1
    have h3 : r * (1 + r⁻¹) = r * r := congrArg (r * ·) h1
    rw [mul_add, mul_one, mul_inv_cancel₀ hr_pos.ne'] at h3
    linarith [sq r]
  have hphi_quad : Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0 := by
    linarith [Real.goldenRatio_sq]
  have hdiff : (r - Real.goldenRatio) * (r + Real.goldenRatio - 1) = 0 := by
    calc (r - Real.goldenRatio) * (r + Real.goldenRatio - 1)
      _ = (r ^ 2 - r - 1) - (Real.goldenRatio ^ 2 - Real.goldenRatio - 1) := by ring
      _ = 0 := by rw [hquad, hphi_quad, sub_self]
  rcases mul_eq_zero.mp hdiff with hzero | hsum
  · exact sub_eq_zero.mp hzero
  · exfalso
    linarith [Real.one_lt_goldenRatio]

/-- In a golden section `(a, b)`, `a = (1 / φ) * (a + b)` (`golden.tex`, L34). -/
theorem IsGoldenSection.left_eq {a b : ℝ} (h : IsGoldenSection a b) :
    a = (1 / Real.goldenRatio) * (a + b) := by
  have hb : 0 < b := h.1
  have hr : a / b = Real.goldenRatio := h.div_eq_goldenRatio
  have hab : a = Real.goldenRatio * b := (div_eq_iff hb.ne').mp hr
  set φ := Real.goldenRatio
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  rw [hab, one_div]
  apply mul_left_cancel₀ hne
  calc φ * (φ * b) = φ ^ 2 * b := by ring
    _ = (φ + 1) * b := by rw [hsq]
    _ = φ * φ⁻¹ * (φ * b + b) := by rw [mul_inv_cancel₀ hne]; ring
    _ = φ * (φ⁻¹ * (φ * b + b)) := by ring

/-- In a golden section `(a, b)`, `b = (1 - 1 / φ) * (a + b)` (`golden.tex`, L34). -/
theorem IsGoldenSection.right_eq {a b : ℝ} (h : IsGoldenSection a b) :
    b = (1 - 1 / Real.goldenRatio) * (a + b) := by
  have ha := h.left_eq
  linarith

/-- Conversely, for any positive total length `L > 0`, `a = (1 / φ) * L` and
`b = (1 - 1 / φ) * L` form a golden section with `a + b = L`. -/
theorem isGoldenSection_of_mul {L : ℝ} (hL : 0 < L) :
    IsGoldenSection ((1 / Real.goldenRatio) * L) ((1 - 1 / Real.goldenRatio) * L) := by
  set φ := Real.goldenRatio
  have hphi_pos : 0 < φ := Real.goldenRatio_pos
  have hphi_gt : 1 < φ := Real.one_lt_goldenRatio
  have hphi_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hsum : (1 / φ) * L + (1 - 1 / φ) * L = L := by ring
  have hb_pos : 0 < (1 - 1 / φ) * L := by
    refine mul_pos ?_ hL
    rw [sub_pos, div_lt_one hphi_pos]
    exact hphi_gt
  have hba : (1 - 1 / φ) * L < (1 / φ) * L := by
    refine mul_lt_mul_of_pos_right ?_ hL
    rw [one_sub_inv_goldenRatio]
    have h2 : φ < φ ^ 2 := by nlinarith
    exact one_div_lt_one_div_of_lt hphi_pos h2
  refine ⟨hb_pos, hba, ?_⟩
  rw [hsum]
  have hne : φ ≠ 0 := hphi_pos.ne'
  have hsub_ne : φ - 1 ≠ 0 := sub_ne_zero.mpr hphi_gt.ne'
  have h_inv_sub : 1 - 1 / φ = (φ - 1) / φ := by
    rw [sub_div, div_self hne]
  rw [h_inv_sub]
  have h1 : L / ((1 / φ) * L) = φ := by
    rw [one_div, inv_mul_eq_div, div_div_eq_mul_div, mul_comm L φ, mul_div_cancel_right₀ _ hL.ne']
  have h2 : ((1 / φ) * L) / (((φ - 1) / φ) * L) = 1 / (φ - 1) := by
    rw [mul_div_mul_right _ _ hL.ne', div_div_div_cancel_right₀ hne]
  rw [h1, h2, eq_div_iff hsub_ne]
  linarith [sq φ]

/-! ### Golden circle arcs and the golden angle -/

/-- The larger circular arc `α = (1 / φ) * 2π` in the golden division of a circle
(`golden.tex`, eq. `\eqref{angles}`). -/
@[expose] noncomputable def goldenArcAlpha : ℝ :=
  (1 / Real.goldenRatio) * (2 * Real.pi)

/-- Definitional unfolding of `goldenArcAlpha`. -/
lemma goldenArcAlpha_def : goldenArcAlpha = (1 / Real.goldenRatio) * (2 * Real.pi) :=
  rfl

/-- The golden angle `β = (1 - 1 / φ) * 2π`, the smaller circular arc in the golden division of
a circle (`golden.tex`, eq. `\eqref{angles}`, Fig. 1). -/
@[expose] noncomputable def goldenAngle : ℝ :=
  (1 - 1 / Real.goldenRatio) * (2 * Real.pi)

/-- Definitional unfolding of `goldenAngle`. -/
lemma goldenAngle_def : goldenAngle = (1 - 1 / Real.goldenRatio) * (2 * Real.pi) :=
  rfl

/-- Convert an angle from radians to degrees. -/
@[expose] noncomputable def radToDeg (θ : ℝ) : ℝ :=
  θ * (180 / Real.pi)

/-- Definitional unfolding of `radToDeg`. -/
lemma radToDeg_def (θ : ℝ) : radToDeg θ = θ * (180 / Real.pi) :=
  rfl

/-- The two golden circular arcs sum to the full circle `2π`. -/
@[simp]
theorem goldenArcAlpha_add_goldenAngle : goldenArcAlpha + goldenAngle = 2 * Real.pi := by
  rw [goldenArcAlpha_def, goldenAngle_def]
  ring

/-- `goldenAngle = 2π - goldenArcAlpha`. -/
theorem goldenAngle_eq_two_pi_sub : goldenAngle = 2 * Real.pi - goldenArcAlpha := by
  linarith [goldenArcAlpha_add_goldenAngle]

/-- `(goldenArcAlpha, goldenAngle)` divides the full circle `2π` in the golden ratio. -/
theorem isGoldenSection_goldenArcAlpha_goldenAngle :
    IsGoldenSection goldenArcAlpha goldenAngle := by
  simpa [goldenArcAlpha_def, goldenAngle_def] using
    isGoldenSection_of_mul (by positivity : 0 < 2 * Real.pi)

/-- Positivity of `goldenArcAlpha`. -/
theorem goldenArcAlpha_pos : 0 < goldenArcAlpha :=
  isGoldenSection_goldenArcAlpha_goldenAngle.1.trans isGoldenSection_goldenArcAlpha_goldenAngle.2.1

/-- `goldenArcAlpha < 2π`. -/
theorem goldenArcAlpha_lt_two_pi : goldenArcAlpha < 2 * Real.pi := by
  have h := isGoldenSection_goldenArcAlpha_goldenAngle.1
  linarith [goldenArcAlpha_add_goldenAngle]

/-- Positivity of `goldenAngle`. -/
theorem goldenAngle_pos : 0 < goldenAngle :=
  isGoldenSection_goldenArcAlpha_goldenAngle.1

/-- `goldenAngle < π`. -/
theorem goldenAngle_lt_pi : goldenAngle < Real.pi := by
  have h := isGoldenSection_goldenArcAlpha_goldenAngle.2.1
  linarith [goldenArcAlpha_add_goldenAngle]

/-- `cos β = cos α` since `β = 2π - α` (`golden.tex`, L71). -/
theorem cos_goldenAngle_eq : Real.cos goldenAngle = Real.cos goldenArcAlpha := by
  rw [goldenAngle_eq_two_pi_sub, Real.cos_two_pi_sub]

/-- `sin β = -sin α` since `β = 2π - α` (`golden.tex`, L71). -/
theorem sin_goldenAngle_eq : Real.sin goldenAngle = -Real.sin goldenArcAlpha := by
  rw [goldenAngle_eq_two_pi_sub, Real.sin_two_pi_sub]

/-- A point on the unit circle in `EuclideanSpace ℝ (Fin 2)` at central angle `θ`. -/
@[expose] noncomputable def unitCirclePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `unitCirclePoint`. -/
lemma unitCirclePoint_def (θ : ℝ) :
    unitCirclePoint θ = !₂[Real.cos θ, Real.sin θ] :=
  rfl

/-- First coordinate of `unitCirclePoint θ`. -/
@[simp]
lemma unitCirclePoint_zero (θ : ℝ) : unitCirclePoint θ 0 = Real.cos θ :=
  rfl

/-- Second coordinate of `unitCirclePoint θ`. -/
@[simp]
lemma unitCirclePoint_one (θ : ℝ) : unitCirclePoint θ 1 = Real.sin θ :=
  rfl

/-- Every `unitCirclePoint θ` has Euclidean norm `1`. -/
@[simp]
lemma norm_unitCirclePoint (θ : ℝ) : ‖unitCirclePoint θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [unitCirclePoint_zero, unitCirclePoint_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Every `unitCirclePoint θ` lies on the unit circle `Metric.sphere 0 1`. -/
lemma unitCirclePoint_mem_sphere (θ : ℝ) :
    unitCirclePoint θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_unitCirclePoint]

/-- The point on the unit circle subtending the golden angle `β` from `(1, 0)`. -/
@[expose] noncomputable def goldenAnglePoint : EuclideanSpace ℝ (Fin 2) :=
  unitCirclePoint goldenAngle

/-- Definitional unfolding of `goldenAnglePoint`. -/
lemma goldenAnglePoint_def : goldenAnglePoint = unitCirclePoint goldenAngle :=
  rfl

end GoldenSection

/-! ### The chord function `chr` and its inverse `arcchr` -/

section Chord

/-- The chord function `chr(x) = 2 sin(x / 2)`, giving the chord length of central angle `x` on
the unit circle (`golden.tex`, Fig. 3, L98). -/
@[expose] noncomputable def chr (x : ℝ) : ℝ :=
  2 * Real.sin (x / 2)

/-- Definitional unfolding of `chr`. -/
lemma chr_def (x : ℝ) : chr x = 2 * Real.sin (x / 2) :=
  rfl

/-- The inverse chord function `arcchr(x) = 2 arcsin(x / 2)` (`golden.tex`, L98). -/
@[expose] noncomputable def arcchr (x : ℝ) : ℝ :=
  2 * Real.arcsin (x / 2)

/-- Definitional unfolding of `arcchr`. -/
lemma arcchr_def (x : ℝ) : arcchr x = 2 * Real.arcsin (x / 2) :=
  rfl

/-- `chr 0 = 0`. -/
@[simp]
lemma chr_zero : chr 0 = 0 := by
  simp [chr_def]

/-- `chr π = 2`. -/
@[simp]
lemma chr_pi : chr Real.pi = 2 := by
  simp [chr_def, Real.sin_pi_div_two]

/-- `chr x ≥ 0` for `0 ≤ x ≤ 2π`. -/
lemma chr_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx2pi : x ≤ 2 * Real.pi) : 0 ≤ chr x := by
  rw [chr_def]
  exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- Left inverse relation `arcchr (chr x) = x` for `-π ≤ x ≤ π`. -/
theorem arcchr_chr {x : ℝ} (hx1 : -Real.pi ≤ x) (hx2 : x ≤ Real.pi) :
    arcchr (chr x) = x := by
  rw [arcchr_def, chr_def, mul_div_cancel_left₀ _ two_ne_zero,
    Real.arcsin_sin (by linarith) (by linarith)]
  ring

/-- Right inverse relation `chr (arcchr y) = y` for `-2 ≤ y ≤ 2`. -/
theorem chr_arcchr {y : ℝ} (hy1 : -2 ≤ y) (hy2 : y ≤ 2) :
    chr (arcchr y) = y := by
  rw [chr_def, arcchr_def, mul_div_cancel_left₀ _ two_ne_zero,
    Real.sin_arcsin (by linarith) (by linarith)]
  ring

/-- Geometric interpretation (`golden.tex`, Fig. 3): the Euclidean distance between two points
on the unit circle separated by central angle `x ∈ [0, 2π]` equals `chr x = 2 sin(x / 2)`. -/
theorem dist_unitCirclePoint_eq_chr {θ x : ℝ} (hx0 : 0 ≤ x) (hx2pi : x ≤ 2 * Real.pi) :
    dist (unitCirclePoint θ) (unitCirclePoint (θ + x)) = chr x := by
  have hsq : dist (unitCirclePoint θ) (unitCirclePoint (θ + x)) ^ 2 = chr x ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sq_sqrt (by positivity)]
    simp only [PiLp.sub_apply, unitCirclePoint_zero, unitCirclePoint_one, Real.norm_eq_abs, sq_abs]
    have hcos : Real.cos (θ + x) = Real.cos θ * Real.cos x - Real.sin θ * Real.sin x :=
      Real.cos_add θ x
    have hsin : Real.sin (θ + x) = Real.sin θ * Real.cos x + Real.cos θ * Real.sin x :=
      Real.sin_add θ x
    have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hhalf : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul (x / 2)
      have hsin_sq : Real.cos (x / 2) ^ 2 = 1 - Real.sin (x / 2) ^ 2 :=
        eq_sub_of_add_eq (Real.cos_sq_add_sin_sq (x / 2))
      rw [show 2 * (x / 2) = x by ring] at this
      linarith
    rw [chr_def]
    calc (Real.cos θ - Real.cos (θ + x)) ^ 2 + (Real.sin θ - Real.sin (θ + x)) ^ 2
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (Real.cos (θ + x) ^ 2 + Real.sin (θ + x) ^ 2) -
            2 * (Real.cos θ * Real.cos (θ + x) + Real.sin θ * Real.sin (θ + x)) := by ring
      _ = 1 + 1 - 2 * (Real.cos θ * Real.cos (θ + x) + Real.sin θ * Real.sin (θ + x)) := by
            rw [h1, Real.cos_sq_add_sin_sq]
      _ = 2 - 2 * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.cos x) := by
            rw [hcos, hsin]; ring
      _ = 2 - 2 * Real.cos x := by rw [h1, one_mul]
      _ = (2 * Real.sin (x / 2)) ^ 2 := by linarith
  exact (sq_eq_sq₀ dist_nonneg (chr_nonneg hx0 hx2pi)).mp hsq

end Chord

/-! ### Almada Negreiros's pentagram approximate construction -/

section AlmadaNegreiros

/-- Exact value `cos (π / 5) = φ / 2 = (1 + √5) / 4`. -/
theorem cos_pi_div_five : Real.cos (Real.pi / 5) = Real.goldenRatio / 2 := by
  set θ := Real.pi / 5
  have h5θ : 5 * θ = Real.pi := by simp [θ]; ring
  have hcos_eq : Real.cos (2 * θ) = -Real.cos (3 * θ) := by
    have : 2 * θ = Real.pi - 3 * θ := by linarith
    rw [this, Real.cos_pi_sub]
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hpoly : (Real.cos θ + 1) * (4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1) = 0 := by
    calc (Real.cos θ + 1) * (4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1)
      _ = (2 * Real.cos θ ^ 2 - 1) + (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) := by ring
      _ = Real.cos (2 * θ) + Real.cos (3 * θ) := by rw [← hcos2, ← hcos3]
      _ = 0 := by rw [hcos_eq, neg_add_cancel]
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hquad : 4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1 = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (by linarith)
  have hphi_quad : 4 * (Real.goldenRatio / 2) ^ 2 - 2 * (Real.goldenRatio / 2) - 1 = 0 := by
    linarith [Real.goldenRatio_sq]
  have hdiff : (Real.cos θ - Real.goldenRatio / 2) *
      (4 * (Real.cos θ + Real.goldenRatio / 2) - 2) = 0 := by
    calc (Real.cos θ - Real.goldenRatio / 2) * (4 * (Real.cos θ + Real.goldenRatio / 2) - 2)
      _ = (4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1) -
            (4 * (Real.goldenRatio / 2) ^ 2 - 2 * (Real.goldenRatio / 2) - 1) := by ring
      _ = 0 := by rw [hquad, hphi_quad, sub_self]
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    linarith [Real.one_lt_goldenRatio]

/-- Exact value `sin (π / 5) = √(10 - 2 √5) / 4`. -/
theorem sin_pi_div_five : Real.sin (Real.pi / 5) = Real.sqrt (10 - 2 * Real.sqrt 5) / 4 := by
  have hpos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : Real.sin (Real.pi / 5) ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
    have h1 : Real.cos (Real.pi / 5) ^ 2 + Real.sin (Real.pi / 5) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    rw [cos_pi_div_five] at h1
    have hphi : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [hphi] at h1
    linarith [show ((1 + Real.sqrt 5) / 2 / 2) ^ 2 = (6 + 2 * Real.sqrt 5) / 16 by
      calc ((1 + Real.sqrt 5) / 2 / 2) ^ 2
        _ = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 16 := by ring
        _ = (6 + 2 * Real.sqrt 5) / 16 := by rw [h5]; ring]
  have hnonneg : 0 ≤ 10 - 2 * Real.sqrt 5 := by
    have : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hsq2 : (Real.sqrt (10 - 2 * Real.sqrt 5) / 4) ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
    rw [div_pow, Real.sq_sqrt hnonneg]
    norm_num
  exact (sq_eq_sq₀ hpos.le (by positivity)).mp (hsq.trans hsq2.symm)

/-- Length `a = 2 sin(π / 5)`, the side of a regular pentagon inscribed in the unit circle
(`golden.tex`, L86, L101). -/
@[expose] noncomputable def almadaSideA : ℝ :=
  2 * Real.sin (Real.pi / 5)

/-- Definitional unfolding of `almadaSideA`. -/
lemma almadaSideA_def : almadaSideA = 2 * Real.sin (Real.pi / 5) :=
  rfl

/-- Length `b = (2 / φ) sin(π / 5)`, the golden-ratio subdivision of `a` used as chord of arc `AC`
in Almada Negreiros's construction (`golden.tex`, L85, L101). -/
@[expose] noncomputable def almadaChordB : ℝ :=
  (2 / Real.goldenRatio) * Real.sin (Real.pi / 5)

/-- Definitional unfolding of `almadaChordB`. -/
lemma almadaChordB_def : almadaChordB = (2 / Real.goldenRatio) * Real.sin (Real.pi / 5) :=
  rfl

/-- Central angle of arc `AC`: `arc(AC) = arcchr(b) = 2 arcsin(φ⁻¹ sin(π / 5))`
(`golden.tex`, L102). -/
@[expose] noncomputable def almadaArcAC : ℝ :=
  arcchr almadaChordB

/-- Definitional unfolding of `almadaArcAC`. -/
lemma almadaArcAC_def : almadaArcAC = arcchr almadaChordB :=
  rfl

/-- Central angle of arc `BC`: `arc(BC) = π - arc(AC) = π - 2 arcsin(φ⁻¹ sin(π / 5))`
(`golden.tex`, Fig. 2 `ps-C25-42.tex`, L103). -/
@[expose] noncomputable def almadaArcBC : ℝ :=
  Real.pi - almadaArcAC

/-- Definitional unfolding of `almadaArcBC`. -/
lemma almadaArcBC_def : almadaArcBC = Real.pi - almadaArcAC :=
  rfl

/-- Explicit closed form `almadaArcBC = π - 2 arcsin((1 / φ) sin(π / 5))`. -/
theorem almadaArcBC_eq :
    almadaArcBC = Real.pi - 2 * Real.arcsin ((1 / Real.goldenRatio) * Real.sin (Real.pi / 5)) := by
  rw [almadaArcBC_def, almadaArcAC_def, arcchr_def, almadaChordB_def]
  ring_nf

/-- Fact 1 of Almada Negreiros's construction (`golden.tex`, L85): `a / b = φ`. -/
theorem almadaSideA_div_almadaChordB : almadaSideA / almadaChordB = Real.goldenRatio := by
  rw [almadaSideA_def, almadaChordB_def]
  have hsin_ne : Real.sin (Real.pi / 5) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hphi_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  field_simp [hsin_ne, hphi_ne]

/-- Fact 2 of Almada Negreiros's construction (`golden.tex`, L86): `a = chr(2π / 5)` is the
chord of a regular pentagon side on the unit circle. -/
theorem almadaSideA_eq_chr : almadaSideA = chr (2 * Real.pi / 5) := by
  rw [almadaSideA_def, chr_def]
  congr 2
  ring

/-- `0 < almadaChordB` and `almadaChordB < 2`. -/
theorem almadaChordB_bounds : 0 < almadaChordB ∧ almadaChordB < 2 := by
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (Real.pi / 5) ≤ 1 := Real.sin_le_one _
  have hphi_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  rw [almadaChordB_def]
  refine ⟨by positivity, ?_⟩
  have h1 : 2 / Real.goldenRatio < 2 := (div_lt_iff₀ hphi_pos).mpr (by linarith)
  nlinarith

/-- `0 < almadaArcAC` and `almadaArcAC < π`. -/
theorem almadaArcAC_bounds : 0 < almadaArcAC ∧ almadaArcAC < Real.pi := by
  obtain ⟨hb0, hb2⟩ := almadaChordB_bounds
  rw [almadaArcAC_def, arcchr_def]
  have hpos : 0 < Real.arcsin (almadaChordB / 2) := Real.arcsin_pos.mpr (by linarith)
  have hlt : Real.arcsin (almadaChordB / 2) < Real.pi / 2 :=
    (Real.arcsin_lt_pi_div_two).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Geometric realization of Figure 2 (`ps-C25-42.tex`) on the unit circle:
`A = (-1, 0)`, `B = (1, 0)`, and `C = unitCirclePoint (π - almadaArcAC)`. -/
@[expose] noncomputable def almadaPointA : EuclideanSpace ℝ (Fin 2) :=
  unitCirclePoint Real.pi

/-- Point `B = (1, 0)` antipodal to `A` on the unit circle (`ps-C25-42.tex`). -/
@[expose] noncomputable def almadaPointB : EuclideanSpace ℝ (Fin 2) :=
  unitCirclePoint 0

/-- Point `C` on the upper semicircle at central angle `almadaArcBC = π - almadaArcAC` from `B`
(`ps-C25-42.tex`). -/
@[expose] noncomputable def almadaPointC : EuclideanSpace ℝ (Fin 2) :=
  unitCirclePoint almadaArcBC

/-- Definitional unfolding of `almadaPointC`. -/
lemma almadaPointC_def : almadaPointC = unitCirclePoint almadaArcBC :=
  rfl

/-- Fact 3 of Almada Negreiros's construction (`golden.tex`, L87): on the unit circle, the chord
distance `dist almadaPointA almadaPointC` equals `b = almadaChordB`, so `C` lies on the compass
circle centered at `A` of radius `b`. -/
theorem dist_almadaPointA_almadaPointC :
    dist almadaPointA almadaPointC = almadaChordB := by
  have hA : almadaPointA = unitCirclePoint (almadaArcBC + almadaArcAC) := by
    rw [almadaPointA, almadaArcBC_def, sub_add_cancel]
  have hle : almadaArcAC ≤ 2 * Real.pi := by
    linarith [almadaArcAC_bounds.2, Real.pi_pos]
  rw [hA, almadaPointC, dist_comm,
    dist_unitCirclePoint_eq_chr almadaArcAC_bounds.1.le hle,
    almadaArcAC_def, chr_arcchr (by linarith [almadaChordB_bounds.1]) almadaChordB_bounds.2.le]

end AlmadaNegreiros

end Papers.arxiv_2101_10818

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

public import Papers.arxiv_2101_10818.Transcendence

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Non-Constructibility of the Golden Angle and Almada Negreiros Approximation Bounds

This module completes the formalization of Pedro J. Freitas,
*The Golden Angle is not Constructible* (`arXiv:2101.10818v1`):

* **Algebraicity of ruler-and-compass constructible points** (`golden.tex`, L46, L68–75):
  `HasAlgebraicCoords`, `hasAlgebraicCoords_of_isConstructibleState`, and
  `hasAlgebraicCoords_of_constructibleWithinSteps`, proving on the canonical
  `PaperLib.Geometry.Euclidean.RulerCompass.Basic` carrier that every point constructible from
  initial points with algebraic coordinates (in particular `standardUnitPoints = {0, (1, 0)}`) has
  algebraic coordinates over `ℚ`.
* **Non-constructibility of the golden angle** (`golden.tex`, Proposition, L68–75):
  `not_constructibleWithinSteps_goldenAnglePoint` and `not_constructible_goldenAngle_coord_or_dist`.
* **Numerical bounds and Almada Negreiros error analysis** (`golden.tex`, L33, L40, L100–103):
  `goldenRatio_bounds`, `goldenAngle_deg_bounds` (`137.51°`), `almadaArcBC_deg_bounds`
  (`137.40°`), `almadaArcBC_relError_bounds` (`0.08%`), and `hasAlgebraicCoords_almadaPointC`.

## Main declarations

* `Papers.arxiv_2101_10818.HasAlgebraicCoords`, `hasAlgebraicCoords_def`,
  `hasAlgebraicCoords_iff`, `standardUnitPoints`.
* `Papers.arxiv_2101_10818.hasAlgebraicCoords_of_isConstructibleState`,
  `Papers.arxiv_2101_10818.hasAlgebraicCoords_of_constructibleWithinSteps`: every
  ruler-and-compass constructible point from algebraic initial points has algebraic coordinates.
* `Papers.arxiv_2101_10818.not_constructibleWithinSteps_goldenAnglePoint`,
  `Papers.arxiv_2101_10818.not_constructible_goldenAngle_coord_or_dist`: the golden angle is
  not constructible with straightedge and compass.
* `Papers.arxiv_2101_10818.goldenRatio_bounds`,
  `Papers.arxiv_2101_10818.goldenAngle_deg_bounds`,
  `Papers.arxiv_2101_10818.almadaArcBC_deg_bounds`,
  `Papers.arxiv_2101_10818.almadaArcBC_relError_bounds`,
  `Papers.arxiv_2101_10818.hasAlgebraicCoords_almadaPointC`: degree approximations and relative
  error analysis of Almada Negreiros's construction.

## Source correspondence

* `golden.tex` (L46, Proposition, L68–75):
  `HasAlgebraicCoords`, `hasAlgebraicCoords_of_isConstructibleState`,
  `not_constructibleWithinSteps_goldenAnglePoint`,
  `not_constructible_goldenAngle_coord_or_dist`.
* `golden.tex` (L33, L40, L100–103):
  `goldenRatio_bounds`, `goldenAngle_deg_bounds`, `almadaArcBC_deg_bounds`,
  `almadaArcBC_relError_bounds`, `hasAlgebraicCoords_almadaPointC`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_10818

open Real EuclideanGeometry Metric Set

/-! ### Algebraic coordinates under ruler-and-compass constructions -/

section RulerCompassAlgebraic

/-- A planar point `p ∈ EuclideanSpace ℝ (Fin 2)` has algebraic coordinates when both `p 0` and
`p 1` are algebraic over `ℚ`. -/
def HasAlgebraicCoords (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsAlgebraic ℚ (p 0) ∧ IsAlgebraic ℚ (p 1)

/-- Definitional unfolding of `HasAlgebraicCoords`. -/
lemma hasAlgebraicCoords_def (p : EuclideanSpace ℝ (Fin 2)) :
    HasAlgebraicCoords p ↔ IsAlgebraic ℚ (p 0) ∧ IsAlgebraic ℚ (p 1) :=
  Iff.rfl

/-- Characterization of `HasAlgebraicCoords`. -/
@[simp]
lemma hasAlgebraicCoords_iff {p : EuclideanSpace ℝ (Fin 2)} :
    HasAlgebraicCoords p ↔ IsAlgebraic ℚ (p 0) ∧ IsAlgebraic ℚ (p 1) :=
  Iff.rfl

/-- The canonical starting point set `{0, (1, 0)}` for ruler-and-compass constructions. -/
@[expose] noncomputable def standardUnitPoints : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, !₂[1, 0]}

/-- Definitional unfolding of `standardUnitPoints`. -/
lemma standardUnitPoints_def :
    standardUnitPoints = ({0, !₂[1, 0]} : Set (EuclideanSpace ℝ (Fin 2))) :=
  rfl

/-- Every point in `standardUnitPoints` has algebraic coordinates. -/
theorem hasAlgebraicCoords_standardUnitPoints {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ standardUnitPoints) : HasAlgebraicCoords p := by
  rcases hp with rfl | rfl
  · exact ⟨by simpa using isAlgebraic_zero, by simpa using isAlgebraic_zero⟩
  · exact ⟨by simpa using isAlgebraic_one, by simpa using isAlgebraic_zero⟩

/-- Any root `t ∈ ℝ` of a nonzero linear equation `a * t + b = 0` with algebraic coefficients
is algebraic over `ℚ`. -/
theorem isAlgebraic_of_linear_eq {a b t : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (ha0 : a ≠ 0) (heq : a * t + b = 0) : IsAlgebraic ℚ t := by
  have ht : t = -b * a⁻¹ := by
    have : a * t = -b := eq_neg_of_add_eq_zero_left heq
    calc t = (a * t) * a⁻¹ := by field_simp [ha0]
      _ = -b * a⁻¹ := by rw [this]
  rw [ht]
  exact isAlgebraic_rat_mul (isAlgebraic_rat_neg hb) (isAlgebraic_rat_inv ha)

/-- Any root `t ∈ ℝ` of a nonzero quadratic equation `a * t ^ 2 + b * t + c = 0` with algebraic
coefficients is algebraic over `ℚ`. -/
theorem isAlgebraic_of_quadratic_eq {a b c t : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (hc : IsAlgebraic ℚ c) (ha0 : a ≠ 0) (heq : a * t ^ 2 + b * t + c = 0) :
    IsAlgebraic ℚ t := by
  have hdisc_eq : (2 * a * t + b) ^ 2 = b ^ 2 - 4 * a * c := by
    calc (2 * a * t + b) ^ 2
      _ = 4 * a * (a * t ^ 2 + b * t + c) + (b ^ 2 - 4 * a * c) := by ring
      _ = b ^ 2 - 4 * a * c := by rw [heq]; ring
  have hdisc_alg : IsAlgebraic ℚ (b ^ 2 - 4 * a * c) :=
    isAlgebraic_rat_sub (isAlgebraic_rat_pow hb 2)
      (isAlgebraic_rat_mul (isAlgebraic_rat_mul (isAlgebraic_natCast 4) ha) hc)
  have hlin_alg : IsAlgebraic ℚ (2 * a * t + b) :=
    isAlgebraic_of_sq (hdisc_eq ▸ hdisc_alg)
  have h2a_alg : IsAlgebraic ℚ (2 * a) := isAlgebraic_rat_mul (isAlgebraic_natCast 2) ha
  have h2a0 : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha0
  exact isAlgebraic_of_linear_eq h2a_alg (isAlgebraic_rat_sub hb hlin_alg) h2a0 (by ring)

private lemma hasAlgebraicCoords_of_param_line_inter_circle
    {p₀ d₀ c r x : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : HasAlgebraicCoords p₀) (hd₀ : HasAlgebraicCoords d₀)
    (hc : HasAlgebraicCoords c) (hr : HasAlgebraicCoords r)
    (hd₀_ne : d₀ 0 ^ 2 + d₀ 1 ^ 2 ≠ 0)
    (hparam : ∃ t : ℝ, x 0 = p₀ 0 + t * d₀ 0 ∧ x 1 = p₀ 1 + t * d₀ 1)
    (hcirc : x ∈ compassCircle c r) : HasAlgebraicCoords x := by
  obtain ⟨t, hx0, hx1⟩ := hparam
  rw [mem_compassCircle_iff_dist_sq, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hcirc
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hcirc
  set A := d₀ 0 ^ 2 + d₀ 1 ^ 2
  set B := 2 * ((p₀ 0 - c 0) * d₀ 0 + (p₀ 1 - c 1) * d₀ 1)
  set C := (p₀ 0 - c 0) ^ 2 + (p₀ 1 - c 1) ^ 2 - ((r 0 - c 0) ^ 2 + (r 1 - c 1) ^ 2)
  have hquad : A * t ^ 2 + B * t + C = 0 := by
    dsimp [A, B, C]
    rw [hx0, hx1] at hcirc
    linarith [show (p₀ 0 + t * d₀ 0 - c 0) ^ 2 + (p₀ 1 + t * d₀ 1 - c 1) ^ 2 =
      (d₀ 0 ^ 2 + d₀ 1 ^ 2) * t ^ 2 +
        2 * ((p₀ 0 - c 0) * d₀ 0 + (p₀ 1 - c 1) * d₀ 1) * t +
        ((p₀ 0 - c 0) ^ 2 + (p₀ 1 - c 1) ^ 2) by ring]
  have hA_alg : IsAlgebraic ℚ A :=
    isAlgebraic_rat_add (isAlgebraic_rat_pow hd₀.1 2) (isAlgebraic_rat_pow hd₀.2 2)
  have hB_alg : IsAlgebraic ℚ B :=
    isAlgebraic_rat_mul (isAlgebraic_natCast 2)
      (isAlgebraic_rat_add (isAlgebraic_rat_mul (isAlgebraic_rat_sub hp₀.1 hc.1) hd₀.1)
        (isAlgebraic_rat_mul (isAlgebraic_rat_sub hp₀.2 hc.2) hd₀.2))
  have hC_alg : IsAlgebraic ℚ C :=
    isAlgebraic_rat_sub
      (isAlgebraic_rat_add (isAlgebraic_rat_pow (isAlgebraic_rat_sub hp₀.1 hc.1) 2)
        (isAlgebraic_rat_pow (isAlgebraic_rat_sub hp₀.2 hc.2) 2))
      (isAlgebraic_rat_add (isAlgebraic_rat_pow (isAlgebraic_rat_sub hr.1 hc.1) 2)
        (isAlgebraic_rat_pow (isAlgebraic_rat_sub hr.2 hc.2) 2))
  have ht_alg : IsAlgebraic ℚ t := isAlgebraic_of_quadratic_eq hA_alg hB_alg hC_alg hd₀_ne hquad
  exact ⟨hx0 ▸ isAlgebraic_rat_add hp₀.1 (isAlgebraic_rat_mul ht_alg hd₀.1),
    hx1 ▸ isAlgebraic_rat_add hp₀.2 (isAlgebraic_rat_mul ht_alg hd₀.2)⟩

private lemma hasAlgebraicCoords_inter_rulerLine_rulerLine
    {p₁ q₁ p₂ q₂ x : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : HasAlgebraicCoords p₁) (hq₁ : HasAlgebraicCoords q₁)
    (hp₂ : HasAlgebraicCoords p₂) (hq₂ : HasAlgebraicCoords q₂)
    (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂) (hne : rulerLine p₁ q₁ ≠ rulerLine p₂ q₂)
    (hx₁ : x ∈ rulerLine p₁ q₁) (hx₂ : x ∈ rulerLine p₂ q₂) :
    HasAlgebraicCoords x := by
  have heq₁ := (mem_rulerLine_iff_det hpq₁).mp hx₁
  have heq₂ := (mem_rulerLine_iff_det hpq₂).mp hx₂
  set A₁ := q₁ 1 - p₁ 1
  set B₁ := p₁ 0 - q₁ 0
  set C₁ := p₁ 1 * q₁ 0 - p₁ 0 * q₁ 1
  set A₂ := q₂ 1 - p₂ 1
  set B₂ := p₂ 0 - q₂ 0
  set C₂ := p₂ 1 * q₂ 0 - p₂ 0 * q₂ 1
  have hL₁ : A₁ * x 0 + B₁ * x 1 + C₁ = 0 := by dsimp [A₁, B₁, C₁]; linarith
  have hL₂ : A₂ * x 0 + B₂ * x 1 + C₂ = 0 := by dsimp [A₂, B₂, C₂]; linarith
  set Δ := A₁ * B₂ - A₂ * B₁
  have hΔ : Δ ≠ 0 := by
    intro hΔ0
    apply hne
    ext y
    rw [mem_rulerLine_iff_det hpq₁, mem_rulerLine_iff_det hpq₂]
    have hAB₁ : A₁ ≠ 0 ∨ B₁ ≠ 0 := by
      by_contra! h0
      apply hpq₁
      ext i
      fin_cases i
      · exact sub_eq_zero.mp (by simpa using h0.2)
      · exact (sub_eq_zero.mp (by simpa using h0.1)).symm
    have hAB₂ : A₂ ≠ 0 ∨ B₂ ≠ 0 := by
      by_contra! h0
      apply hpq₂
      ext i
      fin_cases i
      · exact sub_eq_zero.mp (by simpa using h0.2)
      · exact (sub_eq_zero.mp (by simpa using h0.1)).symm
    have hAC : A₁ * C₂ - A₂ * C₁ = 0 := by
      dsimp [Δ] at hΔ0
      linear_combination A₁ * hL₂ - A₂ * hL₁ - x 1 * hΔ0
    have hBC : B₁ * C₂ - B₂ * C₁ = 0 := by
      dsimp [Δ] at hΔ0
      linear_combination B₁ * hL₂ - B₂ * hL₁ + x 0 * hΔ0
    dsimp [Δ] at hΔ0
    constructor
    · intro hy₁
      have hy₁' : A₁ * y 0 + B₁ * y 1 + C₁ = 0 := by dsimp [A₁, B₁, C₁]; linarith
      rcases hAB₁ with hA₁ | hB₁
      · have h0 : A₁ * (A₂ * y 0 + B₂ * y 1 + C₂) = 0 := by
          linear_combination A₂ * hy₁' + y 1 * hΔ0 + hAC
        have hy₂' := (mul_eq_zero.mp h0).resolve_left hA₁
        dsimp [A₂, B₂, C₂] at hy₂'; linarith
      · have h0 : B₁ * (A₂ * y 0 + B₂ * y 1 + C₂) = 0 := by
          linear_combination B₂ * hy₁' - y 0 * hΔ0 + hBC
        have hy₂' := (mul_eq_zero.mp h0).resolve_left hB₁
        dsimp [A₂, B₂, C₂] at hy₂'; linarith
    · intro hy₂
      have hy₂' : A₂ * y 0 + B₂ * y 1 + C₂ = 0 := by dsimp [A₂, B₂, C₂]; linarith
      rcases hAB₂ with hA₂ | hB₂
      · have h0 : A₂ * (A₁ * y 0 + B₁ * y 1 + C₁) = 0 := by
          linear_combination A₁ * hy₂' - y 1 * hΔ0 - hAC
        have hy₁' := (mul_eq_zero.mp h0).resolve_left hA₂
        dsimp [A₁, B₁, C₁] at hy₁'; linarith
      · have h0 : B₂ * (A₁ * y 0 + B₁ * y 1 + C₁) = 0 := by
          linear_combination B₁ * hy₂' + y 0 * hΔ0 - hBC
        have hy₁' := (mul_eq_zero.mp h0).resolve_left hB₂
        dsimp [A₁, B₁, C₁] at hy₁'; linarith
  have hA₁_alg : IsAlgebraic ℚ A₁ := isAlgebraic_rat_sub hq₁.2 hp₁.2
  have hB₁_alg : IsAlgebraic ℚ B₁ := isAlgebraic_rat_sub hp₁.1 hq₁.1
  have hC₁_alg : IsAlgebraic ℚ C₁ :=
    isAlgebraic_rat_sub (isAlgebraic_rat_mul hp₁.2 hq₁.1) (isAlgebraic_rat_mul hp₁.1 hq₁.2)
  have hA₂_alg : IsAlgebraic ℚ A₂ := isAlgebraic_rat_sub hq₂.2 hp₂.2
  have hB₂_alg : IsAlgebraic ℚ B₂ := isAlgebraic_rat_sub hp₂.1 hq₂.1
  have hC₂_alg : IsAlgebraic ℚ C₂ :=
    isAlgebraic_rat_sub (isAlgebraic_rat_mul hp₂.2 hq₂.1) (isAlgebraic_rat_mul hp₂.1 hq₂.2)
  have hΔ_alg : IsAlgebraic ℚ Δ :=
    isAlgebraic_rat_sub (isAlgebraic_rat_mul hA₁_alg hB₂_alg) (isAlgebraic_rat_mul hA₂_alg hB₁_alg)
  have hcramer0 : Δ * x 0 + (B₂ * C₁ - B₁ * C₂) = 0 := by
    calc Δ * x 0 + (B₂ * C₁ - B₁ * C₂)
      _ = B₂ * (A₁ * x 0 + B₁ * x 1 + C₁) - B₁ * (A₂ * x 0 + B₂ * x 1 + C₂) := by
            dsimp [Δ]; ring
      _ = 0 := by rw [hL₁, hL₂]; ring
  have hcramer1 : Δ * x 1 + (A₁ * C₂ - A₂ * C₁) = 0 := by
    calc Δ * x 1 + (A₁ * C₂ - A₂ * C₁)
      _ = A₁ * (A₂ * x 0 + B₂ * x 1 + C₂) - A₂ * (A₁ * x 0 + B₁ * x 1 + C₁) := by
            dsimp [Δ]; ring
      _ = 0 := by rw [hL₁, hL₂]; ring
  exact ⟨isAlgebraic_of_linear_eq hΔ_alg
      (isAlgebraic_rat_sub (isAlgebraic_rat_mul hB₂_alg hC₁_alg)
        (isAlgebraic_rat_mul hB₁_alg hC₂_alg))
      hΔ hcramer0,
    isAlgebraic_of_linear_eq hΔ_alg
      (isAlgebraic_rat_sub (isAlgebraic_rat_mul hA₁_alg hC₂_alg)
        (isAlgebraic_rat_mul hA₂_alg hC₁_alg))
      hΔ hcramer1⟩

private lemma hasAlgebraicCoords_inter_rulerLine_compassCircle
    {p q c r x : EuclideanSpace ℝ (Fin 2)}
    (hp : HasAlgebraicCoords p) (hq : HasAlgebraicCoords q)
    (hc : HasAlgebraicCoords c) (hr : HasAlgebraicCoords r)
    (hpq : p ≠ q) (hxL : x ∈ rulerLine p q) (hxC : x ∈ compassCircle c r) :
    HasAlgebraicCoords x := by
  have hd_ne : (q - p) 0 ^ 2 + (q - p) 1 ^ 2 ≠ 0 := by
    intro h0
    apply hpq
    ext i
    fin_cases i
    · have : (q - p) 0 = 0 := by nlinarith [sq_nonneg ((q - p) 0), sq_nonneg ((q - p) 1)]
      exact (sub_eq_zero.mp this).symm
    · have : (q - p) 1 = 0 := by nlinarith [sq_nonneg ((q - p) 0), sq_nonneg ((q - p) 1)]
      exact (sub_eq_zero.mp this).symm
  refine hasAlgebraicCoords_of_param_line_inter_circle hp
    ⟨isAlgebraic_rat_sub hq.1 hp.1, isAlgebraic_rat_sub hq.2 hp.2⟩ hc hr hd_ne ?_ hxC
  obtain ⟨t, rfl⟩ := (mem_rulerLine_iff hpq).mp hxL
  exact ⟨t, by simp [AffineMap.lineMap_apply, add_comm],
    by simp [AffineMap.lineMap_apply, add_comm]⟩

private lemma radial_param_coords {vx vy D x0 x1 : ℝ}
    (hv : vx ^ 2 + vy ^ 2 ≠ 0) (hrad : 2 * vx * x0 + 2 * vy * x1 + D = 0) :
    let p0 := -D * vx / (2 * (vx ^ 2 + vy ^ 2))
    let p1 := -D * vy / (2 * (vx ^ 2 + vy ^ 2))
    let t := ((x0 - p0) * (-vy) + (x1 - p1) * vx) / (vx ^ 2 + vy ^ 2)
    x0 = p0 + t * (-vy) ∧ x1 = p1 + t * vx := by
  dsimp only
  refine ⟨?_, ?_⟩
  · field_simp [hv]
    linear_combination (vx * (vx ^ 2 + vy ^ 2)) * hrad
  · field_simp [hv]
    linear_combination (vy * (vx ^ 2 + vy ^ 2)) * hrad

private lemma hasAlgebraicCoords_inter_compassCircle_compassCircle
    {c₁ r₁ c₂ r₂ x : EuclideanSpace ℝ (Fin 2)}
    (hc₁ : HasAlgebraicCoords c₁) (hr₁ : HasAlgebraicCoords r₁)
    (hc₂ : HasAlgebraicCoords c₂) (hr₂ : HasAlgebraicCoords r₂)
    (hne : compassCircle c₁ r₁ ≠ compassCircle c₂ r₂)
    (hx₁ : x ∈ compassCircle c₁ r₁) (hx₂ : x ∈ compassCircle c₂ r₂) :
    HasAlgebraicCoords x := by
  have hc12 : c₁ ≠ c₂ := by
    rintro rfl
    apply hne
    have hd1 : dist x c₁ = dist c₁ r₁ := mem_compassCircle_iff.mp hx₁
    have hd2 : dist x c₁ = dist c₁ r₂ := mem_compassCircle_iff.mp hx₂
    rw [compassCircle_def, compassCircle_def, ← hd1, hd2]
  have heq₁ := mem_compassCircle_iff_dist_sq.mp hx₁
  have heq₂ := mem_compassCircle_iff_dist_sq.mp hx₂
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Fin.sum_univ_two, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)] at heq₁ heq₂
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at heq₁ heq₂
  set R1 := (r₁ 0 - c₁ 0) ^ 2 + (r₁ 1 - c₁ 1) ^ 2
  set R2 := (r₂ 0 - c₂ 0) ^ 2 + (r₂ 1 - c₂ 1) ^ 2
  set vx := c₂ 0 - c₁ 0
  set vy := c₂ 1 - c₁ 1
  set D := c₁ 0 ^ 2 + c₁ 1 ^ 2 - c₂ 0 ^ 2 - c₂ 1 ^ 2 - R1 + R2
  have hv_ne : vx ^ 2 + vy ^ 2 ≠ 0 := by
    intro h0
    apply hc12
    ext i
    fin_cases i
    · have : vx = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vy]
      exact (sub_eq_zero.mp this).symm
    · have : vy = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vy]
      exact (sub_eq_zero.mp this).symm
  have hrad : 2 * vx * x 0 + 2 * vy * x 1 + D = 0 := by
    dsimp [vx, vy, D]
    linarith
  set denom := 2 * (vx ^ 2 + vy ^ 2)
  have hdenom : denom ≠ 0 := mul_ne_zero two_ne_zero hv_ne
  set p₀ : EuclideanSpace ℝ (Fin 2) := !₂[-D * vx / denom, -D * vy / denom]
  set d₀ : EuclideanSpace ℝ (Fin 2) := !₂[-vy, vx]
  have hp₀_alg : HasAlgebraicCoords p₀ := by
    have hvx_alg : IsAlgebraic ℚ vx := isAlgebraic_rat_sub hc₂.1 hc₁.1
    have hvy_alg : IsAlgebraic ℚ vy := isAlgebraic_rat_sub hc₂.2 hc₁.2
    have hR1_alg : IsAlgebraic ℚ R1 :=
      isAlgebraic_rat_add (isAlgebraic_rat_pow (isAlgebraic_rat_sub hr₁.1 hc₁.1) 2)
        (isAlgebraic_rat_pow (isAlgebraic_rat_sub hr₁.2 hc₁.2) 2)
    have hR2_alg : IsAlgebraic ℚ R2 :=
      isAlgebraic_rat_add (isAlgebraic_rat_pow (isAlgebraic_rat_sub hr₂.1 hc₂.1) 2)
        (isAlgebraic_rat_pow (isAlgebraic_rat_sub hr₂.2 hc₂.2) 2)
    have hD_alg : IsAlgebraic ℚ D :=
      isAlgebraic_rat_add
        (isAlgebraic_rat_sub
          (isAlgebraic_rat_sub
            (isAlgebraic_rat_sub
              (isAlgebraic_rat_add (isAlgebraic_rat_pow hc₁.1 2) (isAlgebraic_rat_pow hc₁.2 2))
              (isAlgebraic_rat_pow hc₂.1 2))
            (isAlgebraic_rat_pow hc₂.2 2))
          hR1_alg)
        hR2_alg
    have hdenom_alg : IsAlgebraic ℚ denom :=
      isAlgebraic_rat_mul (isAlgebraic_natCast 2)
        (isAlgebraic_rat_add (isAlgebraic_rat_pow hvx_alg 2) (isAlgebraic_rat_pow hvy_alg 2))
    exact ⟨isAlgebraic_rat_mul (isAlgebraic_rat_mul (isAlgebraic_rat_neg hD_alg) hvx_alg)
        (isAlgebraic_rat_inv hdenom_alg),
      isAlgebraic_rat_mul (isAlgebraic_rat_mul (isAlgebraic_rat_neg hD_alg) hvy_alg)
        (isAlgebraic_rat_inv hdenom_alg)⟩
  have hd₀_alg : HasAlgebraicCoords d₀ :=
    ⟨isAlgebraic_rat_neg (isAlgebraic_rat_sub hc₂.2 hc₁.2), isAlgebraic_rat_sub hc₂.1 hc₁.1⟩
  have hd₀_ne : d₀ 0 ^ 2 + d₀ 1 ^ 2 ≠ 0 := by
    have h : d₀ 0 ^ 2 + d₀ 1 ^ 2 = vx ^ 2 + vy ^ 2 := by dsimp [d₀]; ring
    rwa [h]
  refine hasAlgebraicCoords_of_param_line_inter_circle hp₀_alg hd₀_alg hc₁ hr₁ hd₀_ne ?_ hx₁
  obtain ⟨hx0, hx1⟩ := radial_param_coords hv_ne hrad
  exact ⟨((x 0 - p₀ 0) * (-vy) + (x 1 - p₀ 1) * vx) / (vx ^ 2 + vy ^ 2), hx0, hx1⟩

/-- **Algebraic coordinate invariance of ruler-and-compass constructions**: if every point in
`P₀` has algebraic coordinates over `ℚ`, then after any `k` ruler-and-compass steps (`G = ∅`),
every constructible point `p ∈ P` has algebraic coordinates over `ℚ` (`golden.tex`, L46). -/
theorem hasAlgebraicCoords_of_isConstructibleState
    {P₀ P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {k : ℕ} (hP₀ : ∀ p ∈ P₀, HasAlgebraicCoords p)
    (hstate : IsConstructibleState ∅ P₀ k P 𝒞) :
    ∀ p ∈ P, HasAlgebraicCoords p := by
  have hcurve_alg : ∀ {Q : Set (EuclideanSpace ℝ (Fin 2))} {C : Set (EuclideanSpace ℝ (Fin 2))},
      (∀ p ∈ Q, HasAlgebraicCoords p) → IsConstructionCurve Q C →
      (∃ p q, HasAlgebraicCoords p ∧ HasAlgebraicCoords q ∧ p ≠ q ∧ C = rulerLine p q) ∨
        (∃ c r, HasAlgebraicCoords c ∧ HasAlgebraicCoords r ∧ c ≠ r ∧ C = compassCircle c r) := by
    intro Q C hQ hC
    rw [isConstructionCurve_iff] at hC
    rcases hC with ⟨p, hp, q, hq, hpq, rfl⟩ | ⟨c, hc, r, hr, hcr, rfl⟩
    · exact Or.inl ⟨p, q, hQ p hp, hQ q hq, hpq, rfl⟩
    · exact Or.inr ⟨c, r, hQ c hc, hQ r hr, hcr, rfl⟩
  suffices hboth : (∀ p ∈ P, HasAlgebraicCoords p) ∧
      ∀ C ∈ 𝒞,
        (∃ p q, HasAlgebraicCoords p ∧ HasAlgebraicCoords q ∧ p ≠ q ∧ C = rulerLine p q) ∨
          (∃ c r, HasAlgebraicCoords c ∧ HasAlgebraicCoords r ∧ c ≠ r ∧ C = compassCircle c r) from
    hboth.1
  induction hstate with
  | base => exact ⟨hP₀, by simp⟩
  | @step m Pm 𝒞m C hprev hC ih =>
    have hC_alg := hcurve_alg ih.1 hC
    refine ⟨?_, ?_⟩
    · rintro x (hxP | ⟨L, hL, hne, hxC, hxL⟩)
      · exact ih.1 x hxP
      · simp only [empty_union] at hL
        have hL_alg := ih.2 L hL
        rcases hC_alg with ⟨p₁, q₁, hp₁, hq₁, hpq₁, rfl⟩ | ⟨c₁, r₁, hc₁, hr₁, hcr₁, rfl⟩
        · rcases hL_alg with ⟨p₂, q₂, hp₂, hq₂, hpq₂, rfl⟩ | ⟨c₂, r₂, hc₂, hr₂, hcr₂, rfl⟩
          · exact hasAlgebraicCoords_inter_rulerLine_rulerLine hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂
              hne.symm hxC hxL
          · exact hasAlgebraicCoords_inter_rulerLine_compassCircle hp₁ hq₁ hc₂ hr₂ hpq₁ hxC hxL
        · rcases hL_alg with ⟨p₂, q₂, hp₂, hq₂, hpq₂, rfl⟩ | ⟨c₂, r₂, hc₂, hr₂, hcr₂, rfl⟩
          · exact hasAlgebraicCoords_inter_rulerLine_compassCircle hp₂ hq₂ hc₁ hr₁ hpq₂ hxL hxC
          · exact hasAlgebraicCoords_inter_compassCircle_compassCircle hc₁ hr₁ hc₂ hr₂
              hne.symm hxC hxL
    · intro D hD
      rcases mem_insert_iff.mp hD with rfl | hDm
      · exact hC_alg
      · exact ih.2 D hDm

/-- Every point constructible within `k` steps from algebraic initial points `P₀` has algebraic
coordinates over `ℚ`. -/
theorem hasAlgebraicCoords_of_constructibleWithinSteps
    {P₀ S : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hP₀ : ∀ p ∈ P₀, HasAlgebraicCoords p)
    (hS : ConstructibleWithinSteps ∅ P₀ k S) :
    ∀ p ∈ S, HasAlgebraicCoords p := by
  rw [constructibleWithinSteps_iff] at hS
  obtain ⟨m, _, P, 𝒞, hstate, hsub⟩ := hS
  exact fun p hp ↦ hasAlgebraicCoords_of_isConstructibleState hP₀ hstate p (hsub hp)

/-- **Proposition (`golden.tex`, L68–75) — Non-constructibility of the golden angle**:
starting from any set `P₀` of points with algebraic coordinates (such as `standardUnitPoints`),
the golden-angle point `goldenAnglePoint = (cos β, sin β)` on the unit circle is not
constructible with straightedge and compass in any finite number of steps `k`. -/
theorem not_constructibleWithinSteps_goldenAnglePoint
    {P₀ : Set (EuclideanSpace ℝ (Fin 2))} (hP₀ : ∀ p ∈ P₀, HasAlgebraicCoords p) (k : ℕ) :
    ¬ ConstructibleWithinSteps ∅ P₀ k {goldenAnglePoint} := by
  intro hcons
  have halg := hasAlgebraicCoords_of_constructibleWithinSteps hP₀ hcons goldenAnglePoint rfl
  exact transcendental_cos_goldenAngle halg.1

/-- Moreover, neither `cos β` nor `sin β` can occur as a coordinate of any constructible point
or as the Euclidean distance between any two constructible points. -/
theorem not_constructible_goldenAngle_coord_or_dist
    {P₀ P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {k : ℕ} (hP₀ : ∀ p ∈ P₀, HasAlgebraicCoords p)
    (hstate : IsConstructibleState ∅ P₀ k P 𝒞) :
    (∀ p ∈ P, ∀ i : Fin 2, p i ≠ Real.cos goldenAngle ∧ p i ≠ Real.sin goldenAngle) ∧
      (∀ p ∈ P, ∀ q ∈ P, dist p q ≠ Real.cos goldenAngle ∧ dist p q ≠ Real.sin goldenAngle) := by
  have halg := hasAlgebraicCoords_of_isConstructibleState hP₀ hstate
  refine ⟨fun p hp i ↦ ?_, fun p hp q hq ↦ ?_⟩
  · have hpi : IsAlgebraic ℚ (p i) := by
      fin_cases i
      · exact (halg p hp).1
      · exact (halg p hp).2
    exact ⟨fun h ↦ transcendental_cos_goldenAngle (h ▸ hpi),
      fun h ↦ transcendental_sin_goldenAngle (h ▸ hpi)⟩
  · have hdist_alg : IsAlgebraic ℚ (dist p q) := by
      refine isAlgebraic_of_sq ?_
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact isAlgebraic_rat_add
        (isAlgebraic_rat_pow (isAlgebraic_rat_sub (halg p hp).1 (halg q hq).1) 2)
        (isAlgebraic_rat_pow (isAlgebraic_rat_sub (halg p hp).2 (halg q hq).2) 2)
    exact ⟨fun h ↦ transcendental_cos_goldenAngle (h ▸ hdist_alg),
      fun h ↦ transcendental_sin_goldenAngle (h ▸ hdist_alg)⟩

end RulerCompassAlgebraic

/-! ### Numerical degree bounds and Almada Negreiros error analysis -/

section NumericalBounds

/-- Bounds `2.23606 < √5 < 2.23607`. -/
lemma sqrt_five_bounds : (2.23606 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.23607 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Bounds `1.61803 < φ < 1.618035` (`golden.tex`, L33: `φ ≈ 1.618034`). -/
theorem goldenRatio_bounds :
    (1.61803 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < 1.618035 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [Real.goldenRatio]
  exact ⟨by linarith, by linarith⟩

/-- Degree measure of the golden angle `β`: `137.507° < deg(β) < 137.510°`, rounding to
`137.51°` (`golden.tex`, L40). -/
theorem goldenAngle_deg_bounds :
    (137.507 : ℝ) < radToDeg goldenAngle ∧ radToDeg goldenAngle < 137.510 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdeg : radToDeg goldenAngle = 180 * (3 - Real.sqrt 5) := by
    rw [radToDeg_def, goldenAngle_def]
    have hphi_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    have hphi_inv : 1 / Real.goldenRatio = (Real.sqrt 5 - 1) / 2 := by
      have hphi : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      rw [hphi]
      field_simp [hphi_ne]
      linarith [show (1 + Real.sqrt 5) * (Real.sqrt 5 - 1) = Real.sqrt 5 ^ 2 - 1 by ring]
    calc (1 - 1 / Real.goldenRatio) * (2 * Real.pi) * (180 / Real.pi)
      _ = 360 * (1 - 1 / Real.goldenRatio) := by field_simp [hpi]; ring
      _ = 180 * (3 - Real.sqrt 5) := by rw [hphi_inv]; ring
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [hdeg]
  exact ⟨by linarith, by linarith⟩

/-- Algebraic identity `(b / 2) ^ 2 = (5 - 2 √5) / 4`. -/
lemma almadaChordB_half_sq :
    (almadaChordB / 2) ^ 2 = (5 - 2 * Real.sqrt 5) / 4 := by
  rw [almadaChordB_def, sin_pi_div_five]
  have hphi_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hphi_inv : 1 / Real.goldenRatio = (Real.sqrt 5 - 1) / 2 := by
    have hphi : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [hphi]
    field_simp [hphi_ne]
    linarith [show (1 + Real.sqrt 5) * (Real.sqrt 5 - 1) = Real.sqrt 5 ^ 2 - 1 by ring]
  have hnonneg : 0 ≤ 10 - 2 * Real.sqrt 5 := by
    obtain ⟨_, hhi⟩ := sqrt_five_bounds
    linarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  calc (2 / Real.goldenRatio * (Real.sqrt (10 - 2 * Real.sqrt 5) / 4) / 2) ^ 2
    _ = ((1 / Real.goldenRatio) * (Real.sqrt (10 - 2 * Real.sqrt 5) / 4)) ^ 2 := by ring
    _ = ((Real.sqrt 5 - 1) / 2) ^ 2 * (Real.sqrt (10 - 2 * Real.sqrt 5) ^ 2 / 16) := by
          rw [hphi_inv]; ring
    _ = ((Real.sqrt 5 - 1) / 2) ^ 2 * ((10 - 2 * Real.sqrt 5) / 16) := by
          rw [Real.sq_sqrt hnonneg]
    _ = (5 - 2 * Real.sqrt 5) / 4 := by
          linear_combination ((7 - Real.sqrt 5) / 32) * h5

/-- Bounds `0.363269 < b / 2 < 0.363277`. -/
lemma almadaChordB_half_bounds :
    (0.363269 : ℝ) < almadaChordB / 2 ∧ almadaChordB / 2 < 0.363277 := by
  obtain ⟨hlo5, hhi5⟩ := sqrt_five_bounds
  have hpos : 0 < almadaChordB / 2 := by linarith [almadaChordB_bounds.1]
  have hsq_lo : (0.363269 : ℝ) ^ 2 < (almadaChordB / 2) ^ 2 := by
    rw [almadaChordB_half_sq]; linarith
  have hsq_hi : (almadaChordB / 2) ^ 2 < (0.363277 : ℝ) ^ 2 := by
    rw [almadaChordB_half_sq]; linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Bounds `0.37175 < arcsin(b / 2) < 0.37185`. -/
lemma arcsin_almadaChordB_half_bounds :
    (0.37175 : ℝ) < Real.arcsin (almadaChordB / 2) ∧
      Real.arcsin (almadaChordB / 2) < 0.37185 := by
  obtain ⟨hblo, hbhi⟩ := almadaChordB_half_bounds
  have hb_ge : (-1 : ℝ) ≤ almadaChordB / 2 := by linarith
  have hb_le : almadaChordB / 2 ≤ 1 := by linarith
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  refine ⟨?_, ?_⟩
  · have hsin_ub : Real.sin 0.37175 < almadaChordB / 2 := by
      have hb := Real.sin_bound (x := 0.37175) (by norm_num)
      rw [abs_le] at hb
      norm_num at hb
      linarith [hb.2]
    have hlt := Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hsin_ub hb_le
    rwa [Real.arcsin_sin (by linarith) (by linarith)] at hlt
  · have hsin_lb : almadaChordB / 2 < Real.sin 0.37185 := by
      have hgt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.37185)
      norm_num at hgt
      linarith
    have hlt := Real.arcsin_lt_arcsin hb_ge hsin_lb (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith) (by linarith)] at hlt

/-- Degree measure of Almada Negreiros's approximate arc `BC`:
`137.388° < deg(arc(BC)) < 137.402°`, rounding to `137.40°` (`golden.tex`, L103). -/
theorem almadaArcBC_deg_bounds :
    (137.388 : ℝ) < radToDeg almadaArcBC ∧ radToDeg almadaArcBC < 137.402 := by
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  obtain ⟨hasin_lo, hasin_hi⟩ := arcsin_almadaChordB_half_bounds
  have hdeg : radToDeg almadaArcBC = 180 - 360 * Real.arcsin (almadaChordB / 2) / Real.pi := by
    rw [radToDeg_def, almadaArcBC_def, almadaArcAC_def, arcchr_def]
    field_simp [hpi_pos.ne']
    ring
  rw [hdeg]
  have hq1 : 360 * Real.arcsin (almadaChordB / 2) / Real.pi < 42.612 := by
    rw [div_lt_iff₀ hpi_pos]
    have hnum : (360 : ℝ) * 0.37185 < 42.612 * 3.141592 := by norm_num
    nlinarith
  have hq2 : (42.598 : ℝ) < 360 * Real.arcsin (almadaChordB / 2) / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]
    have hnum : (42.598 : ℝ) * 3.141593 < 360 * 0.37175 := by norm_num
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Relative error of Almada Negreiros's approximation `arc(BC)` with respect to the golden
angle `β`: `0.00075 < |arc(BC) - β| / β < 0.00090`, i.e., `0.08%` (`golden.tex`, L103). -/
theorem almadaArcBC_relError_bounds :
    (0.00075 : ℝ) < |almadaArcBC - goldenAngle| / goldenAngle ∧
      |almadaArcBC - goldenAngle| / goldenAngle < 0.00090 := by
  have hbeta_pos : 0 < goldenAngle := goldenAngle_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h180 : (180 / Real.pi) > 0 := by positivity
  have hratio : |almadaArcBC - goldenAngle| / goldenAngle =
      |radToDeg almadaArcBC - radToDeg goldenAngle| / radToDeg goldenAngle := by
    rw [radToDeg_def, radToDeg_def, ← sub_mul, abs_mul, abs_of_pos h180,
      mul_div_mul_right _ _ h180.ne']
  rw [hratio]
  obtain ⟨hb_lo, hb_hi⟩ := goldenAngle_deg_bounds
  obtain ⟨hc_lo, hc_hi⟩ := almadaArcBC_deg_bounds
  have habs : |radToDeg almadaArcBC - radToDeg goldenAngle| =
      radToDeg goldenAngle - radToDeg almadaArcBC := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [habs]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- Point `C = unitCirclePoint almadaArcBC` in Almada Negreiros's pentagram construction has
algebraic coordinates over `ℚ`, in contrast to `goldenAnglePoint`. -/
theorem hasAlgebraicCoords_almadaPointC : HasAlgebraicCoords almadaPointC := by
  set θ := Real.arcsin (almadaChordB / 2)
  have hsin_θ : Real.sin θ = almadaChordB / 2 :=
    Real.sin_arcsin (by linarith [almadaChordB_bounds.1]) (by linarith [almadaChordB_bounds.2])
  have hsin_θ_alg : IsAlgebraic ℚ (Real.sin θ) := by
    rw [hsin_θ]
    refine isAlgebraic_of_sq ?_
    rw [almadaChordB_half_sq]
    have h5 : IsAlgebraic ℚ (Real.sqrt 5) :=
      isAlgebraic_of_sq (by rw [Real.sq_sqrt (by norm_num)]; exact isAlgebraic_natCast 5)
    exact isAlgebraic_rat_mul
      (isAlgebraic_rat_sub (isAlgebraic_natCast 5) (isAlgebraic_rat_mul (isAlgebraic_natCast 2) h5))
      (isAlgebraic_rat_inv (isAlgebraic_natCast 4))
  have hcos_θ_alg : IsAlgebraic ℚ (Real.cos θ) := isAlgebraic_cos_of_isAlgebraic_sin hsin_θ_alg
  have harc : almadaArcBC = Real.pi - 2 * θ := by
    rw [almadaArcBC_def, almadaArcAC_def, arcchr_def]
  rw [almadaPointC_def, harc, unitCirclePoint_def]
  refine ⟨?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Real.cos_pi_sub, Real.cos_two_mul]
    exact isAlgebraic_rat_neg
      (isAlgebraic_rat_sub
        (isAlgebraic_rat_mul (isAlgebraic_natCast 2) (isAlgebraic_rat_pow hcos_θ_alg 2))
        isAlgebraic_one)
  · simp only [Matrix.cons_val_one, Real.sin_pi_sub, Real.sin_two_mul]
    exact isAlgebraic_rat_mul (isAlgebraic_rat_mul (isAlgebraic_natCast 2) hsin_θ_alg) hcos_θ_alg

end NumericalBounds

end Papers.arxiv_2101_10818

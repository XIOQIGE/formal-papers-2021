module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassel Al Homssi, Akram Al-Hourani,
   Sathyanarayanan Chandrasekharan, Karina Mabell Gomez, Sithamparanathan Kandeepan, "On the
   Bound of Energy Consumption in Cellular IoT Networks", arXiv:2106.06008 (v1),
   https://arxiv.org/abs/2106.06008, DOI: https://doi.org/10.1109/TGCN.2019.2960061. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Planar Triangular Lattice Voronoi Cell and Polar Area Evaluation

This module formalizes the planar triangular lattice of intensity `lam` on
`EuclideanSpace ℝ (Fin 2)`, proves that the closed Voronoi cell around the origin equals the
regular hexagon `hexVoronoiRegion lam`, establishes the polar-coordinate area reduction for
intersections with closed disks `Metric.closedBall 0 r`, and evaluates the Voronoi cell area as
`1 / lam` (yielding the inverse-area intensity identity).

## Main declarations

- `Papers.arxiv_2106_06008.triLatticeSpacing`, `Papers.arxiv_2106_06008.triInradius`,
  `Papers.arxiv_2106_06008.triCircumradius`, `Papers.arxiv_2106_06008.triBasis1`,
  `Papers.arxiv_2106_06008.triBasis2`, `Papers.arxiv_2106_06008.triLatticeSet`,
  `Papers.arxiv_2106_06008.unitHexDir`, `Papers.arxiv_2106_06008.hexVoronoiRegion`:
  planar triangular lattice of intensity `lam` and its regular hexagonal Voronoi region.
- `Papers.arxiv_2106_06008.voronoiCell_triLatticeSet_eq_hexVoronoiRegion`: identification of
  `Metric.voronoiCell (triLatticeSet lam) 0` with `hexVoronoiRegion lam` for `0 < lam`.
- `Papers.arxiv_2106_06008.hexVoronoiRegion_subset_closedBall`: circumradius containment of
  `hexVoronoiRegion lam`.
- `Papers.arxiv_2106_06008.volumeReal_hexVoronoiRegion_inter_closedBall`: polar-coordinate
  integral formula for `volume.real (hexVoronoiRegion lam ∩ Metric.closedBall 0 r)`.
- `Papers.arxiv_2106_06008.volumeReal_voronoiCell_triLatticeSet_eq`,
  `Papers.arxiv_2106_06008.lam_eq_one_div_volumeReal_voronoiCell`: exact Voronoi cell area
  `1 / lam` and inverse-area intensity identity.

## Source correspondence

- `Energy_Bounds.tex` (`arXiv:2106.06008v1`):
  - Section 5.1.3 ("Gateways as a triangular lattice"): `triLatticeSpacing`, `triInradius`,
    `triCircumradius`, `triLatticeSet`, `hexVoronoiRegion`,
    `voronoiCell_triLatticeSet_eq_hexVoronoiRegion`,
    `volumeReal_hexVoronoiRegion_inter_closedBall`.
  - ``: `volumeReal_voronoiCell_triLatticeSet_eq`,
    `lam_eq_one_div_volumeReal_voronoiCell`.

## Formalization Notes

None for the triangular-lattice Voronoi cell geometry and intensity identity.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2106_06008

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Triangular Lattice Parameters, Basis, and Regular Hexagonal Voronoi Cell -/

/-- Side length `s = √(2 / (√3 * lam))` of a planar triangular lattice of intensity `lam`. -/
def triLatticeSpacing (lam : ℝ) : ℝ :=
  Real.sqrt (2 / (Real.sqrt 3 * lam))

/-- Definitional equality for `triLatticeSpacing`. -/
lemma triLatticeSpacing_def (lam : ℝ) :
    triLatticeSpacing lam = Real.sqrt (2 / (Real.sqrt 3 * lam)) := by rfl

/-- Inradius `r₁ = √(1 / (2 * √3 * lam))` of the regular hexagonal Voronoi cell of intensity
`lam`. -/
def triInradius (lam : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * Real.sqrt 3 * lam))

/-- Definitional equality for `triInradius`. -/
lemma triInradius_def (lam : ℝ) :
    triInradius lam = Real.sqrt (1 / (2 * Real.sqrt 3 * lam)) := by rfl

/-- Circumradius `r₂ = √(2 / (3 * √3 * lam))` of the regular hexagonal Voronoi cell of intensity
`lam`. -/
def triCircumradius (lam : ℝ) : ℝ :=
  Real.sqrt (2 / (3 * Real.sqrt 3 * lam))

/-- Definitional equality for `triCircumradius`. -/
lemma triCircumradius_def (lam : ℝ) :
    triCircumradius lam = Real.sqrt (2 / (3 * Real.sqrt 3 * lam)) := by rfl

/-- First basis vector `(s, 0)` of a planar triangular lattice with spacing `s`. -/
def triBasis1 (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s, 0]

/-- Definitional equality for `triBasis1`. -/
lemma triBasis1_def (s : ℝ) : triBasis1 s = WithLp.toLp 2 ![s, 0] := by rfl

/-- Second basis vector `(s / 2, √3 * s / 2)` of a planar triangular lattice with spacing `s`. -/
def triBasis2 (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s / 2, Real.sqrt 3 * s / 2]

/-- Definitional equality for `triBasis2`. -/
lemma triBasis2_def (s : ℝ) :
    triBasis2 s = WithLp.toLp 2 ![s / 2, Real.sqrt 3 * s / 2] := by rfl

/-- Planar triangular lattice of intensity `lam` generated by `triBasis1` and `triBasis2` with
spacing `triLatticeSpacing lam`. -/
def triLatticeSet (lam : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ m n : ℤ,
    x = m • triBasis1 (triLatticeSpacing lam) + n • triBasis2 (triLatticeSpacing lam)}

/-- Definitional equality for `triLatticeSet`. -/
lemma triLatticeSet_def (lam : ℝ) :
    triLatticeSet lam = {x | ∃ m n : ℤ,
      x = m • triBasis1 (triLatticeSpacing lam) + n • triBasis2 (triLatticeSpacing lam)} := by rfl

/-- The six unit normal directions `(cos (k * π / 3), sin (k * π / 3))` of the regular hexagonal
Voronoi cell. -/
def unitHexDir (k : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3), Real.sin ((k : ℝ) * Real.pi / 3)]

/-- Definitional equality for `unitHexDir`. -/
lemma unitHexDir_def (k : Fin 6) :
    unitHexDir k =
      WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3), Real.sin ((k : ℝ) * Real.pi / 3)] := by
  rfl

/-- Regular hexagonal Voronoi region around the origin defined by the six half-space bounds
`⟪y, unitHexDir k⟫ ≤ triInradius lam`. -/
def hexVoronoiRegion (lam : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∀ k : Fin 6, ⟪y, unitHexDir k⟫ ≤ triInradius lam}

/-- Definitional equality for `hexVoronoiRegion`. -/
lemma hexVoronoiRegion_def (lam : ℝ) :
    hexVoronoiRegion lam = {y | ∀ k : Fin 6, ⟪y, unitHexDir k⟫ ≤ triInradius lam} := by rfl

/-- Positivity of the triangular lattice spacing when `0 < lam`. -/
theorem triLatticeSpacing_pos {lam : ℝ} (hlam : 0 < lam) : 0 < triLatticeSpacing lam := by
  rw [triLatticeSpacing_def]
  positivity

/-- Positivity of the hexagonal Voronoi inradius when `0 < lam`. -/
theorem triInradius_pos {lam : ℝ} (hlam : 0 < lam) : 0 < triInradius lam := by
  rw [triInradius_def]
  positivity

/-- Positivity of the hexagonal Voronoi circumradius when `0 < lam`. -/
theorem triCircumradius_pos {lam : ℝ} (hlam : 0 < lam) : 0 < triCircumradius lam := by
  rw [triCircumradius_def]
  positivity

/-- Squared inradius `(triInradius lam) ^ 2 = 1 / (2 * √3 * lam)` when `0 < lam`. -/
lemma sq_triInradius {lam : ℝ} (hlam : 0 < lam) :
    triInradius lam ^ 2 = 1 / (2 * Real.sqrt 3 * lam) := by
  rw [triInradius_def, Real.sq_sqrt (by positivity)]

/-- Squared circumradius `(triCircumradius lam) ^ 2 = 2 / (3 * √3 * lam)` when `0 < lam`. -/
lemma sq_triCircumradius {lam : ℝ} (hlam : 0 < lam) :
    triCircumradius lam ^ 2 = 2 / (3 * Real.sqrt 3 * lam) := by
  rw [triCircumradius_def, Real.sq_sqrt (by positivity)]

/-- For all `lam : ℝ`, `triInradius lam = triLatticeSpacing lam / 2`. -/
theorem triInradius_eq_triLatticeSpacing_div_two (lam : ℝ) :
    triInradius lam = triLatticeSpacing lam / 2 := by
  rw [triInradius_def, triLatticeSpacing_def]
  by_cases hlam : 0 ≤ lam
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  · have hle : lam ≤ 0 := le_of_not_ge hlam
    have h1 : 1 / (2 * Real.sqrt 3 * lam) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos zero_le_one
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
    have h2 : 2 / (Real.sqrt 3 * lam) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos zero_le_two
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
    rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos h2, zero_div]

/-- For all `lam : ℝ`, `triCircumradius lam = (2 / √3) * triInradius lam`. -/
theorem triCircumradius_eq_two_div_sqrt_three_mul_triInradius (lam : ℝ) :
    triCircumradius lam = 2 / Real.sqrt 3 * triInradius lam := by
  rw [triCircumradius_def, triInradius_def]
  have hsq : 2 / Real.sqrt 3 = Real.sqrt (4 / 3) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)]
    congr 1; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq, ← Real.sqrt_mul (by positivity)]
  congr 1; ring

/-- Strict ordering `triInradius lam < triCircumradius lam` when `0 < lam`. -/
theorem triInradius_lt_triCircumradius {lam : ℝ} (hlam : 0 < lam) :
    triInradius lam < triCircumradius lam := by
  rw [triCircumradius_eq_two_div_sqrt_three_mul_triInradius]
  have hlt : 1 < 2 / Real.sqrt 3 := by
    rw [lt_div_iff₀ (by positivity), one_mul]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  exact lt_mul_of_one_lt_left (triInradius_pos hlam) hlt

private lemma e2_inner_eq (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma e2_norm_sq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e2_inner_eq]; ring

private lemma unitHexDir_coord (k : Fin 6) :
    (k = 0 → unitHexDir k = WithLp.toLp 2 ![1, 0]) ∧
    (k = 1 → unitHexDir k = WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]) ∧
    (k = 2 → unitHexDir k = WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2]) ∧
    (k = 3 → unitHexDir k = WithLp.toLp 2 ![-1, 0]) ∧
    (k = 4 → unitHexDir k = WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)]) ∧
    (k = 5 → unitHexDir k = WithLp.toLp 2 ![1 / 2, -(Real.sqrt 3 / 2)]) := by
  fin_cases k
  · simp [unitHexDir_def]
  · simp [unitHexDir_def, Real.cos_pi_div_three, Real.sin_pi_div_three]
  · refine ⟨by decide, by decide, fun _ ↦ ?_, by decide, by decide, by decide⟩
    rw [unitHexDir_def]
    change WithLp.toLp 2 ![Real.cos ((2 : ℝ) * Real.pi / 3), Real.sin ((2 : ℝ) * Real.pi / 3)] = _
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  · refine ⟨by decide, by decide, by decide, fun _ ↦ ?_, by decide, by decide⟩
    rw [unitHexDir_def]
    change WithLp.toLp 2 ![Real.cos ((3 : ℝ) * Real.pi / 3), Real.sin ((3 : ℝ) * Real.pi / 3)] = _
    rw [show (3 : ℝ) * Real.pi / 3 = Real.pi by ring, Real.cos_pi, Real.sin_pi]
  · refine ⟨by decide, by decide, by decide, by decide, fun _ ↦ ?_, by decide⟩
    rw [unitHexDir_def]
    change WithLp.toLp 2 ![Real.cos ((4 : ℝ) * Real.pi / 3), Real.sin ((4 : ℝ) * Real.pi / 3)] = _
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.sin_add]
    simp [Real.cos_pi_div_three, Real.sin_pi_div_three]
  · refine ⟨by decide, by decide, by decide, by decide, by decide, fun _ ↦ ?_⟩
    rw [unitHexDir_def]
    change WithLp.toLp 2 ![Real.cos ((5 : ℝ) * Real.pi / 3), Real.sin ((5 : ℝ) * Real.pi / 3)] = _
    rw [show (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]

private lemma norm_unitHexDir (k : Fin 6) : ‖unitHexDir k‖ = 1 := by
  have hsq : ‖unitHexDir k‖ ^ 2 = 1 := by
    rw [e2_norm_sq, unitHexDir_def]
    exact Real.cos_sq_add_sin_sq _
  nlinarith [norm_nonneg (unitHexDir k)]

private lemma inner_unitHexDir_succ (k : Fin 6) : ⟪unitHexDir k, unitHexDir (k + 1)⟫ = 1 / 2 := by
  rw [e2_inner_eq, unitHexDir_def, unitHexDir_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Real.cos_sub]
  rcases eq_or_ne k 5 with rfl | hk5
  · norm_num [show ((5 : Fin 6) + 1 : Fin 6) = 0 from rfl]
    rw [show (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  · have hlt : k < Fin.last 5 := lt_of_le_of_ne (Fin.le_last k) hk5
    have hval : ((k + 1 : Fin 6) : ℕ) = (k : ℕ) + 1 := Fin.val_add_one_of_lt hlt
    rw [hval, Nat.cast_add, Nat.cast_one,
      show (k : ℝ) * Real.pi / 3 - ((k : ℝ) + 1) * Real.pi / 3 = -(Real.pi / 3) by ring,
      Real.cos_neg, Real.cos_pi_div_three]

private lemma smul_unitHexDir_eq_basis (s : ℝ) (k : Fin 6) :
    (k = 0 → s • unitHexDir k = triBasis1 s) ∧
    (k = 1 → s • unitHexDir k = triBasis2 s) ∧
    (k = 2 → s • unitHexDir k = -triBasis1 s + triBasis2 s) ∧
    (k = 3 → s • unitHexDir k = -triBasis1 s) ∧
    (k = 4 → s • unitHexDir k = -triBasis2 s) ∧
    (k = 5 → s • unitHexDir k = triBasis1 s - triBasis2 s) := by
  have hc := unitHexDir_coord
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩ <;>
    subst hk
  · rw [(hc 0).1 rfl, triBasis1_def]; ext i; fin_cases i <;> simp
  · rw [(hc 1).2.1 rfl, triBasis2_def]; ext i; fin_cases i <;> simp <;> ring
  · rw [(hc 2).2.2.1 rfl, triBasis1_def, triBasis2_def]; ext i; fin_cases i <;> simp <;> ring
  · rw [(hc 3).2.2.2.1 rfl, triBasis1_def]; ext i; fin_cases i <;> simp
  · rw [(hc 4).2.2.2.2.1 rfl, triBasis2_def]; ext i; fin_cases i <;> simp <;> ring
  · rw [(hc 5).2.2.2.2.2 rfl, triBasis1_def, triBasis2_def]; ext i; fin_cases i <;> simp <;> ring

private lemma smul_unitHexDir_mem_triLatticeSet (lam : ℝ) (k : Fin 6) :
    triLatticeSpacing lam • unitHexDir k ∈ triLatticeSet lam := by
  have hb := smul_unitHexDir_eq_basis (triLatticeSpacing lam)
  rw [triLatticeSet_def]
  fin_cases k
  · exact ⟨1, 0, by simp [(hb 0).1 rfl]⟩
  · exact ⟨0, 1, by simp [(hb 1).2.1 rfl]⟩
  · exact ⟨-1, 1, by simp [(hb 2).2.2.1 rfl]⟩
  · exact ⟨-1, 0, by simp [(hb 3).2.2.2.1 rfl]⟩
  · exact ⟨0, -1, by simp [(hb 4).2.2.2.2.1 rfl]⟩
  · exact ⟨1, -1, by simp [(hb 5).2.2.2.2.2 rfl, sub_eq_add_neg]⟩

private lemma exists_cone_decomp (s : ℝ) (m n : ℤ) :
    ∃ k : Fin 6, ∃ a b : ℕ,
      m • triBasis1 s + n • triBasis2 s =
        (a : ℝ) • (s • unitHexDir k) + (b : ℝ) • (s • unitHexDir (k + 1)) := by
  have hb := smul_unitHexDir_eq_basis s
  have h0 : s • unitHexDir 0 = triBasis1 s := (hb 0).1 rfl
  have h1 : s • unitHexDir 1 = triBasis2 s := (hb 1).2.1 rfl
  have h2 : s • unitHexDir 2 = -triBasis1 s + triBasis2 s := (hb 2).2.2.1 rfl
  have h3 : s • unitHexDir 3 = -triBasis1 s := (hb 3).2.2.2.1 rfl
  have h4 : s • unitHexDir 4 = -triBasis2 s := (hb 4).2.2.2.2.1 rfl
  have h5 : s • unitHexDir 5 = triBasis1 s - triBasis2 s := (hb 5).2.2.2.2.2 rfl
  suffices ∃ k : Fin 6, ∃ a b : ℕ,
      (m : ℝ) • triBasis1 s + (n : ℝ) • triBasis2 s =
        (a : ℝ) • (s • unitHexDir k) + (b : ℝ) • (s • unitHexDir (k + 1)) by
    simpa only [Int.cast_smul_eq_zsmul] using this
  by_cases hn : 0 ≤ n
  · by_cases hm : 0 ≤ m
    · exact ⟨0, m.toNat, n.toNat, by
        rw [show (0 : Fin 6) + 1 = 1 by rfl, h0, h1, ← Int.cast_natCast m.toNat,
          ← Int.cast_natCast n.toNat, Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hn]⟩
    · by_cases hmn : 0 ≤ m + n
      · refine ⟨1, (m + n).toNat, (-m).toNat, ?_⟩
        rw [show (1 : Fin 6) + 1 = 2 by rfl, h1, h2, ← Int.cast_natCast (m + n).toNat,
          ← Int.cast_natCast (-m).toNat, Int.toNat_of_nonneg hmn, Int.toNat_of_nonneg (by omega)]
        push_cast; module
      · refine ⟨2, n.toNat, (-(m + n)).toNat, ?_⟩
        rw [show (2 : Fin 6) + 1 = 3 by rfl, h2, h3, ← Int.cast_natCast n.toNat,
          ← Int.cast_natCast (-(m + n)).toNat, Int.toNat_of_nonneg hn,
          Int.toNat_of_nonneg (by omega)]
        push_cast; module
  · by_cases hm : m ≤ 0
    · refine ⟨3, (-m).toNat, (-n).toNat, ?_⟩
      rw [show (3 : Fin 6) + 1 = 4 by rfl, h3, h4, ← Int.cast_natCast (-m).toNat,
        ← Int.cast_natCast (-n).toNat, Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega)]
      push_cast; module
    · by_cases hmn : m + n ≤ 0
      · refine ⟨4, (-(m + n)).toNat, m.toNat, ?_⟩
        rw [show (4 : Fin 6) + 1 = 5 by rfl, h4, h5, ← Int.cast_natCast (-(m + n)).toNat,
          ← Int.cast_natCast m.toNat, Int.toNat_of_nonneg (by omega),
          Int.toNat_of_nonneg (by omega)]
        push_cast; module
      · refine ⟨5, (-n).toNat, (m + n).toNat, ?_⟩
        rw [show (5 : Fin 6) + 1 = 0 by rfl, h5, h0, ← Int.cast_natCast (-n).toNat,
          ← Int.cast_natCast (m + n).toNat, Int.toNat_of_nonneg (by omega),
          Int.toNat_of_nonneg (by omega)]
        push_cast; module

/-- The closed Voronoi cell around the origin of the planar triangular lattice `triLatticeSet lam`
coincides with the regular hexagon `hexVoronoiRegion lam` whenever `0 < lam`. -/
theorem voronoiCell_triLatticeSet_eq_hexVoronoiRegion {lam : ℝ} (hlam : 0 < lam) :
    Metric.voronoiCell (triLatticeSet lam) 0 = hexVoronoiRegion lam := by
  set s := triLatticeSpacing lam
  have hs : 0 < s := triLatticeSpacing_pos hlam
  have hr₁ : triInradius lam = s / 2 := triInradius_eq_triLatticeSpacing_div_two lam
  ext y
  rw [Metric.voronoiCell_eq_biInter_bisectorHalfSpace, Set.mem_iInter₂]
  simp only [Metric.mem_bisectorHalfSpace_iff, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, hexVoronoiRegion_def, Set.mem_ofPred_eq]
  constructor
  · intro hy k
    have hzk := hy (s • unitHexDir k) (smul_unitHexDir_mem_triLatticeSet lam k)
    have hnorm : ‖s • unitHexDir k‖ ^ 2 = s ^ 2 := by
      rw [norm_smul, norm_unitHexDir, mul_one, Real.norm_of_nonneg hs.le]
    rw [real_inner_smul_right, hnorm] at hzk
    rw [hr₁]
    nlinarith
  · intro hy z hz
    rw [triLatticeSet_def] at hz
    rcases hz with ⟨m, n, rfl⟩
    obtain ⟨k, a, b, hz⟩ := exists_cone_decomp s m n
    rw [hz]
    have hk := hy k
    have hkp := hy (k + 1)
    rw [hr₁] at hk hkp
    have hinn : ⟪y, (a : ℝ) • (s • unitHexDir k) + (b : ℝ) • (s • unitHexDir (k + 1))⟫ ≤
        s ^ 2 / 2 * ((a : ℝ) + (b : ℝ)) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right]
      have ha0 : 0 ≤ (a : ℝ) * s := by positivity
      have hb0 : 0 ≤ (b : ℝ) * s := by positivity
      nlinarith
    have hnorm : ‖(a : ℝ) • (s • unitHexDir k) + (b : ℝ) • (s • unitHexDir (k + 1))‖ ^ 2 =
        s ^ 2 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, real_inner_smul_right]
      have hcomm : ⟪unitHexDir (k + 1), unitHexDir k⟫ = 1 / 2 := by
        rw [real_inner_comm, inner_unitHexDir_succ]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_unitHexDir,
        norm_unitHexDir, hcomm, inner_unitHexDir_succ]
      ring
    have hab : (a : ℝ) + (b : ℝ) ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
      have ha : (a : ℝ) ≤ (a : ℝ) ^ 2 := by rcases a with _ | a <;> push_cast <;> nlinarith
      have hb : (b : ℝ) ≤ (b : ℝ) ^ 2 := by rcases b with _ | b <;> push_cast <;> nlinarith
      nlinarith [show (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) by positivity]
    rw [hnorm]
    nlinarith [sq_nonneg s]

/-- Every point of `hexVoronoiRegion lam` lies in the closed ball of radius `triCircumradius lam`
around the origin whenever `0 < lam`. -/
theorem hexVoronoiRegion_subset_closedBall {lam : ℝ} (hlam : 0 < lam) :
    hexVoronoiRegion lam ⊆ Metric.closedBall 0 (triCircumradius lam) := by
  intro y hy
  rw [hexVoronoiRegion_def, Set.mem_ofPred_eq] at hy
  have hc := unitHexDir_coord
  have h0 := hy 0; rw [(hc 0).1 rfl, e2_inner_eq] at h0
  have h1 := hy 1; rw [(hc 1).2.1 rfl, e2_inner_eq] at h1
  have h2 := hy 2; rw [(hc 2).2.2.1 rfl, e2_inner_eq] at h2
  have h3 := hy 3; rw [(hc 3).2.2.2.1 rfl, e2_inner_eq] at h3
  have h4 := hy 4; rw [(hc 4).2.2.2.2.1 rfl, e2_inner_eq] at h4
  have h5 := hy 5; rw [(hc 5).2.2.2.2.2 rfl, e2_inner_eq] at h5
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3 h4 h5
  set r₁ := triInradius lam
  have hr₁ : 0 < r₁ := triInradius_pos hlam
  have habs0 : |y 0| ≤ r₁ := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs1 : Real.sqrt 3 * |y 1| ≤ 2 * r₁ - |y 0| := by
    rcases le_or_gt 0 (y 0) with hy0 | hy0 <;> rcases le_or_gt 0 (y 1) with hy1 | hy1
    · rw [abs_of_nonneg hy0, abs_of_nonneg hy1]; linarith
    · rw [abs_of_nonneg hy0, abs_of_neg hy1]; linarith
    · rw [abs_of_neg hy0, abs_of_nonneg hy1]; linarith
    · rw [abs_of_neg hy0, abs_of_neg hy1]; linarith
  have hsq3 : 3 * (y 0 ^ 2 + y 1 ^ 2) ≤ 4 * r₁ ^ 2 := by
    have h1' : (Real.sqrt 3 * |y 1|) ^ 2 ≤ (2 * r₁ - |y 0|) ^ 2 :=
      sq_le_sq' (by nlinarith [Real.sqrt_nonneg 3, abs_nonneg (y 1), habs0]) habs1
    have h2' : (Real.sqrt 3 * |y 1|) ^ 2 = 3 * y 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    have h0' : |y 0| ^ 2 = y 0 ^ 2 := sq_abs (y 0)
    have hprod : 0 ≤ |y 0| * (r₁ - |y 0|) := mul_nonneg (abs_nonneg (y 0)) (sub_nonneg.mpr habs0)
    nlinarith
  have hnorm_sq : ‖y‖ ^ 2 ≤ triCircumradius lam ^ 2 := by
    rw [e2_norm_sq, triCircumradius_eq_two_div_sqrt_three_mul_triInradius, mul_pow, div_pow,
      Real.sq_sqrt (by norm_num)]
    linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg y, triCircumradius_pos hlam]

/-! ### Polar-Coordinate Integration of `hexVoronoiRegion lam ∩ closedBall 0 r` -/

private def e2ToProd : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ))

private lemma measurePreserving_e2ToProd : MeasurePreserving e2ToProd volume volume :=
  (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private def hexPolarSet (lam r : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ≤ r ∧ ∀ k : Fin 6, q.1 * Real.cos (q.2 - (k : ℝ) * Real.pi / 3) ≤ triInradius lam}

private lemma measurableSet_hexPolarSet (lam r : ℝ) : MeasurableSet (hexPolarSet lam r) := by
  have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ≤ r} :=
    (isClosed_le continuous_fst continuous_const).measurableSet
  have h2 : MeasurableSet {q : ℝ × ℝ |
      ∀ k : Fin 6, q.1 * Real.cos (q.2 - (k : ℝ) * Real.pi / 3) ≤ triInradius lam} := by
    rw [show {q : ℝ × ℝ | ∀ k : Fin 6,
          q.1 * Real.cos (q.2 - (k : ℝ) * Real.pi / 3) ≤ triInradius lam} =
        ⋂ k : Fin 6, {q : ℝ × ℝ |
          q.1 * Real.cos (q.2 - (k : ℝ) * Real.pi / 3) ≤ triInradius lam} by ext; simp]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact (isClosed_le (continuous_fst.mul (Real.continuous_cos.comp
      (continuous_snd.sub continuous_const))) continuous_const).measurableSet
  exact h1.inter h2

private lemma e2ToProd_symm_polarCoord (q : ℝ × ℝ) :
    e2ToProd.symm (polarCoord.symm q) =
      WithLp.toLp 2 ![q.1 * Real.cos q.2, q.1 * Real.sin q.2] := by
  ext i
  fin_cases i <;> simp [e2ToProd, MeasurableEquiv.piFinTwo, polarCoord_symm_apply]

private lemma mem_preimage_polarCoord_symm_iff {lam r : ℝ} {q : ℝ × ℝ} (hq : 0 < q.1) :
    polarCoord.symm q ∈ e2ToProd.symm ⁻¹' (hexVoronoiRegion lam ∩ Metric.closedBall 0 r) ↔
      q ∈ hexPolarSet lam r := by
  have hnorm : ‖e2ToProd.symm (polarCoord.symm q)‖ = q.1 := by
    have hsq : ‖e2ToProd.symm (polarCoord.symm q)‖ ^ 2 = q.1 ^ 2 := by
      rw [e2_norm_sq, e2ToProd_symm_polarCoord]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
        _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    nlinarith [norm_nonneg (e2ToProd.symm (polarCoord.symm q)), hq]
  have hinner (k : Fin 6) :
      ⟪e2ToProd.symm (polarCoord.symm q), unitHexDir k⟫ =
        q.1 * Real.cos (q.2 - (k : ℝ) * Real.pi / 3) := by
    rw [e2_inner_eq, e2ToProd_symm_polarCoord, unitHexDir_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_sub]
    ring
  simp only [Set.mem_preimage, Set.mem_inter_iff, hexVoronoiRegion_def, Metric.mem_closedBall,
    dist_zero_right, Set.mem_ofPred_eq, hnorm, hinner, hexPolarSet, and_comm]

private def hexSectorLIntegral (lam r θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ρ in Set.Ioi (0 : ℝ), (hexPolarSet lam r).indicator (fun q ↦ ENNReal.ofReal q.1) (ρ, θ)

private lemma cos_neg_sub_hex (θ : ℝ) (k : Fin 6) :
    Real.cos (-θ - (k : ℝ) * Real.pi / 3) = Real.cos (θ - ((-k : Fin 6) : ℝ) * Real.pi / 3) := by
  rw [← Real.cos_neg]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
    have hval : ((-k : Fin 6) : ℕ) = 6 - (k : ℕ) := by
      rw [show (-k : Fin 6) = 0 - k from (zero_sub k).symm, Fin.val_sub, Fin.val_zero, add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval, Nat.cast_sub k.isLt.le, Nat.cast_ofNat,
      show -(-θ - (k : ℝ) * Real.pi / 3) =
        (θ - ((6 : ℝ) - (k : ℝ)) * Real.pi / 3) + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma hexPolarSet_neg (lam r ρ θ : ℝ) :
    (ρ, -θ) ∈ hexPolarSet lam r ↔ (ρ, θ) ∈ hexPolarSet lam r := by
  simp only [hexPolarSet, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (-k); rwa [cos_neg_sub_hex, neg_neg] at hk
  · have hk := h (-k); rwa [← cos_neg_sub_hex] at hk

private lemma cos_add_pi_div_three_sub_hex (θ : ℝ) (k : Fin 6) :
    Real.cos (θ + Real.pi / 3 - (k : ℝ) * Real.pi / 3) =
      Real.cos (θ - ((k - 1 : Fin 6) : ℝ) * Real.pi / 3) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show ((0 - 1 : Fin 6) : ℕ) = 5 by decide, Fin.val_zero,
      show θ + Real.pi / 3 - ((0 : ℕ) : ℝ) * Real.pi / 3 =
        (θ - ((5 : ℕ) : ℝ) * Real.pi / 3) + 2 * Real.pi by norm_num; ring, Real.cos_add_two_pi]
  · have hk1 : (1 : Fin 6) ≤ k := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hk0)
    rw [Fin.coe_sub_iff_le.mpr hk1, Nat.cast_sub (hk1 : 1 ≤ (k : ℕ)), Fin.val_one, Nat.cast_one]
    congr 1; ring

private lemma hexPolarSet_add_pi_div_three (lam r ρ θ : ℝ) :
    (ρ, θ + Real.pi / 3) ∈ hexPolarSet lam r ↔ (ρ, θ) ∈ hexPolarSet lam r := by
  simp only [hexPolarSet, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (k + 1)
    rw [cos_add_pi_div_three_sub_hex, add_sub_cancel_right] at hk
    exact hk
  · have hk := h (k - 1)
    rwa [← cos_add_pi_div_three_sub_hex] at hk

private lemma hexSectorLIntegral_neg (lam r θ : ℝ) :
    hexSectorLIntegral lam r (-θ) = hexSectorLIntegral lam r θ := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
  by_cases h : (ρ, θ) ∈ hexPolarSet lam r
  · have h' : (ρ, -θ) ∈ hexPolarSet lam r := (hexPolarSet_neg lam r ρ θ).mpr h
    simp [Set.indicator_of_mem, h, h']
  · have h' : (ρ, -θ) ∉ hexPolarSet lam r := mt (hexPolarSet_neg lam r ρ θ).mp h
    simp [Set.indicator_of_notMem, h, h']

private lemma hexSectorLIntegral_add_int_pi_div_three (lam r θ : ℝ) (m : ℤ) :
    hexSectorLIntegral lam r (θ + (m : ℝ) * (Real.pi / 3)) = hexSectorLIntegral lam r θ := by
  have h1 : ∀ x : ℝ,
      hexSectorLIntegral lam r (x + Real.pi / 3) = hexSectorLIntegral lam r x := by
    intro x
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
    by_cases h : (ρ, x) ∈ hexPolarSet lam r
    · have h' : (ρ, x + Real.pi / 3) ∈ hexPolarSet lam r :=
        (hexPolarSet_add_pi_div_three lam r ρ x).mpr h
      simp [Set.indicator_of_mem, h, h']
    · have h' : (ρ, x + Real.pi / 3) ∉ hexPolarSet lam r :=
        mt (hexPolarSet_add_pi_div_three lam r ρ x).mp h
      simp [Set.indicator_of_notMem, h, h']
  have hm1 : ∀ x : ℝ,
      hexSectorLIntegral lam r (x - Real.pi / 3) = hexSectorLIntegral lam r x := by
    intro x
    simpa [sub_add_cancel] using (h1 (x - Real.pi / 3)).symm
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, h1, ih]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, hm1, ih]

private def sectorIoo (j : Fin 12) : Set ℝ :=
  Set.Ioo (-Real.pi + (j : ℝ) * (Real.pi / 6)) (-Real.pi + ((j : ℝ) + 1) * (Real.pi / 6))

private lemma pairwise_disjoint_sectorIoo : Pairwise (Disjoint on sectorIoo) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_iff.mpr fun x ⟨hxi, hxj⟩ ↦ ?_
  have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have h1 : x < -Real.pi + ((i : ℝ) + 1) * (Real.pi / 6) := hxi.2
  have h2 : -Real.pi + (j : ℝ) * (Real.pi / 6) < x := hxj.1
  nlinarith [Real.pi_pos]

private lemma iUnion_sectorIoo_ae_eq :
    (⋃ j : Fin 12, sectorIoo j) =ᵐ[volume] Set.Ioo (-Real.pi) Real.pi := by
  have hsub : (⋃ j : Fin 12, sectorIoo j) ⊆ Set.Ioo (-Real.pi) Real.pi := by
    refine Set.iUnion_subset fun j θ hθ ↦ ?_
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hj12 : (j : ℝ) + 1 ≤ 12 := by exact_mod_cast j.isLt
    exact ⟨by nlinarith [hθ.1, Real.pi_pos], by nlinarith [hθ.2, Real.pi_pos]⟩
  let pts : Set ℝ := ⋃ j : Fin 12, {-Real.pi + (j : ℝ) * (Real.pi / 6)}
  have hpts_zero : volume pts = 0 :=
    (Set.finite_iUnion fun _ ↦ Set.finite_singleton _).measure_zero volume
  have hdiff : Set.Ioo (-Real.pi) Real.pi \ (⋃ j : Fin 12, sectorIoo j) ⊆ pts := by
    intro θ ⟨hθ, hnot⟩
    by_contra hnot_pt
    let t : ℝ := (θ + Real.pi) / (Real.pi / 6)
    have ht0 : 0 < t := div_pos (by linarith [hθ.1]) (by positivity)
    have ht12 : t < 12 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [hθ.2]
    let n : ℕ := Nat.floor t
    have hn12 : n < 12 := Nat.floor_lt ht0.le |>.mpr ht12
    have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht0.le
    have hlt_n1 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    let j : Fin 12 := ⟨n, hn12⟩
    have hj_ne : θ ≠ -Real.pi + (j : ℝ) * (Real.pi / 6) := fun heq ↦
      hnot_pt (Set.mem_iUnion.mpr ⟨j, heq⟩)
    have hlo : -Real.pi + (j : ℝ) * (Real.pi / 6) ≤ θ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.pi / 6)).mp hn_le
      linarith
    have hhi : θ < -Real.pi + ((j : ℝ) + 1) * (Real.pi / 6) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < Real.pi / 6)).mp hlt_n1
      linarith
    exact hnot (Set.mem_iUnion.mpr ⟨j, hlo.lt_of_ne' hj_ne, hhi⟩)
  exact MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty,
      measure_mono_null hdiff hpts_zero⟩

private lemma setLIntegral_sectorIoo_eq (lam r : ℝ) (j : Fin 12) :
    ∫⁻ θ in sectorIoo j, hexSectorLIntegral lam r θ =
      ∫⁻ φ in Set.Ioo 0 (Real.pi / 6), hexSectorLIntegral lam r φ := by
  by_cases heven : j.val % 2 = 0
  · let q : ℤ := (j.val : ℤ) / 2
    let m : ℤ := q - 3
    let c : ℝ := (m : ℝ) * (Real.pi / 3)
    have hc : c = -Real.pi + (j : ℝ) * (Real.pi / 6) := by
      have hq_int : (j.val : ℤ) = 2 * q := by omega
      have hqr : (j : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq_int
      dsimp only [c, m]
      rw [Int.cast_sub, Int.cast_ofNat, hqr]
      ring
    have hc_hi : c + Real.pi / 6 = -Real.pi + ((j : ℝ) + 1) * (Real.pi / 6) := by
      rw [hc]; ring
    have himg : (fun φ : ℝ ↦ φ + c) '' Set.Ioo 0 (Real.pi / 6) = sectorIoo j := by
      ext θ
      simp only [Set.mem_image, Set.mem_Ioo, sectorIoo, ← hc, ← hc_hi]
      exact ⟨fun ⟨φ, hφ, hθ⟩ ↦ ⟨by linarith, by linarith⟩,
        fun hθ ↦ ⟨θ - c, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) c
    have heq := hmp.setLIntegral_comp_emb (measurableEmbedding_addRight c)
      (hexSectorLIntegral lam r) (Set.Ioo 0 (Real.pi / 6))
    rw [himg] at heq
    rw [← heq]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    exact hexSectorLIntegral_add_int_pi_div_three lam r φ m
  · let q : ℤ := ((j.val : ℤ) + 1) / 2
    let m : ℤ := q - 3
    let c : ℝ := (m : ℝ) * (Real.pi / 3)
    have hc : c = -Real.pi + ((j : ℝ) + 1) * (Real.pi / 6) := by
      have hq_int : (j.val : ℤ) + 1 = 2 * q := by omega
      have hqr : (j : ℝ) + 1 = 2 * (q : ℝ) := by exact_mod_cast hq_int
      dsimp only [c, m]
      rw [Int.cast_sub, Int.cast_ofNat, hqr]
      ring
    have hc_lo : c - Real.pi / 6 = -Real.pi + (j : ℝ) * (Real.pi / 6) := by
      rw [hc]; ring
    let T : ℝ → ℝ := fun φ ↦ -φ + c
    have hT_eq : T = (fun x ↦ x + c) ∘ Neg.neg := rfl
    have hmp : MeasurePreserving T (volume : Measure ℝ) (volume : Measure ℝ) :=
      hT_eq ▸ (MeasureTheory.measurePreserving_add_right volume c).comp
        (MeasureTheory.Measure.measurePreserving_neg volume)
    have hemb : MeasurableEmbedding T :=
      hT_eq ▸ (measurableEmbedding_addRight c).comp measurableEmbedding_neg
    have himg : T '' Set.Ioo 0 (Real.pi / 6) = sectorIoo j := by
      ext θ
      simp only [Set.mem_image, Set.mem_Ioo, sectorIoo, T, ← hc, ← hc_lo]
      exact ⟨fun ⟨φ, hφ, hθ⟩ ↦ ⟨by linarith, by linarith⟩,
        fun hθ ↦ ⟨c - θ, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have heq := hmp.setLIntegral_comp_emb hemb (hexSectorLIntegral lam r)
      (Set.Ioo 0 (Real.pi / 6))
    rw [himg] at heq
    rw [← heq]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    dsimp only [T]
    rw [hexSectorLIntegral_add_int_pi_div_three, hexSectorLIntegral_neg]

private lemma cos_sub_le_cos_of_mem_Icc {φ : ℝ}
    (hφ : φ ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6)) (k : Fin 6) :
    Real.cos (φ - (k : ℝ) * Real.pi / 3) ≤ Real.cos φ := by
  have hcos_φ : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
  fin_cases k <;> simp only [Nat.cast_ofNat]
  · simp
  · have hdiff : Real.cos φ - Real.cos (φ - 1 * Real.pi / 3) = Real.sin (Real.pi / 6 - φ) := by
      rw [Real.cos_sub, Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six, one_mul,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    have hsin : 0 ≤ Real.sin (Real.pi / 6 - φ) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith [hφ.2], by linarith [hφ.1, Real.pi_pos]⟩
    linarith
  · rw [show φ - 2 * Real.pi / 3 = (φ + Real.pi / 3) - Real.pi by ring, Real.cos_sub_pi]
    have hnn : 0 ≤ Real.cos (φ + Real.pi / 3) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
    linarith
  · rw [show φ - 3 * Real.pi / 3 = φ - Real.pi by ring, Real.cos_sub_pi]
    linarith
  · rw [show φ - 4 * Real.pi / 3 = (φ - Real.pi / 3) - Real.pi by ring, Real.cos_sub_pi]
    have hnn : 0 ≤ Real.cos (φ - Real.pi / 3) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
    linarith
  · have hdiff : Real.cos φ - Real.cos (φ - 5 * Real.pi / 3) = Real.sin (φ + Real.pi / 6) := by
      rw [show φ - 5 * Real.pi / 3 = (φ + Real.pi / 3) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_add, Real.sin_add, Real.cos_pi_div_three,
        Real.sin_pi_div_three, Real.sin_pi_div_six, Real.cos_pi_div_six]
      ring
    have hsin : 0 ≤ Real.sin (φ + Real.pi / 6) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩
    linarith

private lemma cos_pos_of_mem_Icc_pi_div_six {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) (Real.pi / 6)) : 0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩

/-- Lower bound `√3 / 2 ≤ Real.cos φ` on `[0, π / 6]`. -/
lemma sqrt_three_div_two_le_cos_of_mem_Icc {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) (Real.pi / 6)) : Real.sqrt 3 / 2 ≤ Real.cos φ := by
  rw [← Real.cos_pi_div_six]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hφ.2

private lemma hexSectorLIntegral_eq_of_mem_Ioo {lam r φ : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r)
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 6)) :
    hexSectorLIntegral lam r φ =
      ENNReal.ofReal ((min r (triInradius lam / Real.cos φ)) ^ 2 / 2) := by
  have hcos : 0 < Real.cos φ := cos_pos_of_mem_Icc_pi_div_six ⟨hφ.1.le, hφ.2.le⟩
  set M : ℝ := min r (triInradius lam / Real.cos φ)
  have hM : 0 ≤ M := le_min hr (div_nonneg (triInradius_pos hlam).le hcos.le)
  have hslice : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      (hexPolarSet lam r).indicator (fun q ↦ ENNReal.ofReal q.1) (ρ, φ) =
        (Set.Ioc 0 M).indicator ENNReal.ofReal ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ
    have hmem : (ρ, φ) ∈ hexPolarSet lam r ↔ ρ ∈ Set.Ioc 0 M := by
      simp only [hexPolarSet, Set.mem_ofPred_eq, Set.mem_Ioc, hρ0, true_and]
      rw [show M = min r (triInradius lam / Real.cos φ) from rfl, le_min_iff]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ (le_div_iff₀ hcos).mpr (by simpa using h 0), ?_⟩
      intro hle k
      have hcos_le := cos_sub_le_cos_of_mem_Icc
        ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.le⟩ k
      calc ρ * Real.cos (φ - (k : ℝ) * Real.pi / 3)
          ≤ ρ * Real.cos φ := mul_le_mul_of_nonneg_left hcos_le hρ0.le
        _ ≤ triInradius lam := (le_div_iff₀ hcos).mp hle
    by_cases h : (ρ, φ) ∈ hexPolarSet lam r
    · have h' := hmem.mp h
      simp [Set.indicator_of_mem, h, h']
    · have h' := mt hmem.mpr h
      simp [Set.indicator_of_notMem, h, h']
  have heq : hexSectorLIntegral lam r φ = ∫⁻ ρ in Set.Ioc 0 M, ENNReal.ofReal ρ := by
    rw [hexSectorLIntegral, setLIntegral_congr_fun measurableSet_Ioi hslice,
      ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ρ ↦ ?_
    by_cases h0 : 0 < ρ <;> simp [Set.mem_Ioi, Set.mem_Ioc, h0]
  rw [heq]
  have hint : IntegrableOn id (Set.Ioc 0 M) := continuous_id.integrableOn_Ioc
  change ∫⁻ ρ in Set.Ioc 0 M, ENNReal.ofReal (id ρ) = ENNReal.ofReal (M ^ 2 / 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ h.1.le)]
  congr 1
  rw [← intervalIntegral.integral_of_le hM]
  change ∫ x in (0 : ℝ)..M, x = M ^ 2 / 2
  have hderiv : ∀ x ∈ Set.uIcc 0 M, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦
    ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 M)]
  ring

/-- Polar-coordinate integral reduction for `volume.real (hexVoronoiRegion lam ∩ closedBall 0 r)`
when `0 < lam` and `0 ≤ r`. -/
theorem volumeReal_hexVoronoiRegion_inter_closedBall {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    volume.real (hexVoronoiRegion lam ∩ Metric.closedBall 0 r) =
      6 * ∫ φ in (0 : ℝ)..(Real.pi / 6), (min r (triInradius lam / Real.cos φ)) ^ 2 := by
  set S : Set E2 := hexVoronoiRegion lam ∩ Metric.closedBall 0 r
  have hS_closed : IsClosed S := by
    have hhex : hexVoronoiRegion lam =
        ⋂ k : Fin 6, {y : E2 | ⟪y, unitHexDir k⟫ ≤ triInradius lam} := by
      ext y; simp [hexVoronoiRegion_def]
    refine IsClosed.inter ?_ Metric.isClosed_closedBall
    rw [hhex]
    exact isClosed_iInter fun k ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hpre_meas : MeasurableSet (e2ToProd.symm ⁻¹' S) := e2ToProd.symm.measurable hS_meas
  have hvol : volume S = ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, hexSectorLIntegral lam r θ := by
    rw [← measurePreserving_e2ToProd.symm.measure_preimage hS_meas.nullMeasurableSet,
      ← lintegral_indicator_one hpre_meas, ← _root_.lintegral_comp_polarCoord_symm]
    have hcongr : ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 •
          (e2ToProd.symm ⁻¹' S).indicator 1 (polarCoord.symm q) =
        ∫⁻ q in polarCoord.target,
          (hexPolarSet lam r).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) q := by
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ ?_
      have hq1 : 0 < q.1 := hq.1
      rw [smul_eq_mul]
      by_cases hmem : q ∈ hexPolarSet lam r
      · have hmem' := (mem_preimage_polarCoord_symm_iff hq1).mpr hmem
        rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      · have hmem' := mt (mem_preimage_polarCoord_symm_iff hq1).mp hmem
        rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, mul_zero]
    rw [hcongr, polarCoord_target, Measure.volume_eq_prod]
    rw [MeasureTheory.setLIntegral_prod_symm]
    · rfl
    · exact ((measurable_fst.ennreal_ofReal).indicator
        (measurableSet_hexPolarSet lam r)).aemeasurable
  have hvol_sum :
      volume S = ∑ j : Fin 12, ∫⁻ θ in sectorIoo j, hexSectorLIntegral lam r θ := by
    rw [hvol, ← setLIntegral_congr iUnion_sectorIoo_ae_eq,
      lintegral_iUnion (fun _ ↦ by dsimp [sectorIoo]; exact measurableSet_Ioo)
        pairwise_disjoint_sectorIoo,
      tsum_fintype]
  have hvol12 : volume S =
      12 * ∫⁻ φ in Set.Ioo 0 (Real.pi / 6),
        ENNReal.ofReal ((min r (triInradius lam / Real.cos φ)) ^ 2 / 2) := by
    rw [hvol_sum]
    simp_rw [setLIntegral_sectorIoo_eq]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦
      hexSectorLIntegral_eq_of_mem_Ioo hlam hr hφ
  let f : ℝ → ℝ := fun φ ↦ (min r (triInradius lam / Real.cos φ)) ^ 2 / 2
  have hf_cont : ContinuousOn f (Set.Icc 0 (Real.pi / 6)) := by
    have hdiv : ContinuousOn (fun φ : ℝ ↦ triInradius lam / Real.cos φ)
        (Set.Icc 0 (Real.pi / 6)) :=
      continuousOn_const.div Real.continuous_cos.continuousOn
        fun φ hφ ↦ (cos_pos_of_mem_Icc_pi_div_six hφ).ne'
    change ContinuousOn (fun φ : ℝ ↦ (r ⊓ (triInradius lam / Real.cos φ)) ^ 2 / 2)
      (Set.Icc 0 (Real.pi / 6))
    exact ((continuousOn_const.inf hdiv).pow 2).div_const 2
  have hf_int : IntegrableOn f (Set.Ioo 0 (Real.pi / 6)) :=
    (hf_cont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hf_eq : ∫⁻ φ in Set.Ioo 0 (Real.pi / 6), ENNReal.ofReal (f φ) =
      ENNReal.ofReal (∫ φ in Set.Ioo 0 (Real.pi / 6), f φ) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun φ ↦ by dsimp [f]; positivity)).symm
  rw [Measure.real, hvol12, hf_eq, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by dsimp [f]; positivity)]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  simp_rw [f, div_eq_mul_inv, intervalIntegral.integral_mul_const]
  ring

/-- Antiderivative evaluation `∫ φ in a..b, (1 / cos φ) ^ 2 = tan b - tan a` for
`-π / 2 < a ≤ b < π / 2`. -/
lemma integral_sec_sq_eq_tan {a b : ℝ} (hab : a ≤ b) (ha : -(Real.pi / 2) < a)
    (hb : b < Real.pi / 2) :
    ∫ φ in a..b, (1 / Real.cos φ) ^ 2 = Real.tan b - Real.tan a := by
  have hderiv : ∀ φ ∈ Set.uIcc a b, HasDerivAt Real.tan ((1 / Real.cos φ) ^ 2) φ := by
    intro φ hφ
    rw [Set.uIcc_of_le hab] at hφ
    have hcos : Real.cos φ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le ha hφ.1, lt_of_le_of_lt hφ.2 hb⟩).ne'
    simpa [div_pow] using Real.hasDerivAt_tan hcos
  have hcont : ContinuousOn (fun φ : ℝ ↦ (1 / Real.cos φ) ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine (continuousOn_const.div Real.continuous_cos.continuousOn fun φ hφ ↦ ?_).pow 2
    exact (Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le ha hφ.1, lt_of_le_of_lt hφ.2 hb⟩).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Exact real area of the triangular-lattice Voronoi cell
`Metric.voronoiCell (triLatticeSet lam) 0` for `0 < lam`, equal to `1 / lam`. -/
theorem volumeReal_voronoiCell_triLatticeSet_eq {lam : ℝ} (hlam : 0 < lam) :
    volume.real (Metric.voronoiCell (triLatticeSet lam) 0) = 1 / lam := by
  rw [voronoiCell_triLatticeSet_eq_hexVoronoiRegion hlam]
  set r₁ := triInradius lam
  set r₂ := triCircumradius lam
  have hr₂ : 0 ≤ r₂ := (triCircumradius_pos hlam).le
  have hinter : hexVoronoiRegion lam ∩ Metric.closedBall 0 r₂ = hexVoronoiRegion lam :=
    Set.inter_eq_left.mpr (hexVoronoiRegion_subset_closedBall hlam)
  rw [← hinter, volumeReal_hexVoronoiRegion_inter_closedBall hlam hr₂]
  have hpi6 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  have hcongr : ∀ φ ∈ Set.uIcc 0 (Real.pi / 6),
      (min r₂ (r₁ / Real.cos φ)) ^ 2 = r₁ ^ 2 * (1 / Real.cos φ) ^ 2 := by
    intro φ hφ
    rw [Set.uIcc_of_le hpi6] at hφ
    have hcos := cos_pos_of_mem_Icc_pi_div_six hφ
    have hcos_lb := sqrt_three_div_two_le_cos_of_mem_Icc hφ
    have hle : r₁ / Real.cos φ ≤ r₂ := by
      dsimp only [r₁, r₂]
      rw [div_le_iff₀ hcos, triCircumradius_eq_two_div_sqrt_three_mul_triInradius]
      calc triInradius lam
          = (2 / Real.sqrt 3 * triInradius lam) * (Real.sqrt 3 / 2) := by
            field_simp [(by positivity : Real.sqrt 3 ≠ 0)]
        _ ≤ (2 / Real.sqrt 3 * triInradius lam) * Real.cos φ :=
            mul_le_mul_of_nonneg_left hcos_lb (mul_nonneg (by positivity) (triInradius_pos hlam).le)
    rw [min_eq_right hle, div_eq_mul_one_div, mul_pow]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_sec_sq_eq_tan hpi6 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Real.tan_zero, sub_zero, Real.tan_pi_div_six, sq_triInradius hlam]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]
  ring_nf
  rw [h3]
  norm_num

/-- Inverse-area intensity identity: `lam = 1 / volume.real (Metric.voronoiCell ...)`
for `0 < lam`. -/
theorem lam_eq_one_div_volumeReal_voronoiCell {lam : ℝ} (hlam : 0 < lam) :
    lam = 1 / volume.real (Metric.voronoiCell (triLatticeSet lam) 0) := by
  rw [volumeReal_voronoiCell_triLatticeSet_eq hlam, one_div_one_div]

end Papers.arxiv_2106_06008

end

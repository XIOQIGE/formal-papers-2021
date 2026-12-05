module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Strip Geometry, Rescaled Coordinates, and Rapidity Precision Matrix

This module formalizes the strip geometry, leading-order partition functions, rescaled scaling
coordinates, configuration operations (`updateX` and `removePoint`), augmented vertical
coordinates, and the symmetric tridiagonal rapidity precision matrix and its explicit inverse,
determinant, and positive definiteness from Alessio Squarcini, *"Multipoint correlation functions
at phase separation. Exact results from field theory"*, `arXiv:2104.05073v1`.

## Main declarations

* **Strip geometry, partition function, and rescaled coordinates**:
  `partitionFunLeading`, `partitionFunUniform`, `bulkCorrLength`, `mul_bulkCorrLength`,
  `tendsto_surfaceTension_eq_mass`, `corrScale`, `rescaledX`, `rescaledY`, `kappaFactor`, `chiVar`,
  `StripConfig`, `StripConfig.abs_y_lt`, `StripConfig.updateX`, `StripConfig.removePoint`,
  `symmetricTripletConfig`, `uniformStripConfig`, `tauAug`, `tauAug_strictAnti`,
  `abs_lt_one_of_tau_ordered`, `deltaTau`, `deltaTau_pos`, `sum_deltaTau`.
* **Rapidity precision matrix and its inverse**:
  `precisionMatrixB`, `precisionMatrixB_isSymm`, `invPrecisionMatrixB`,
  `invPrecisionMatrixB_isSymm`, `precisionMatrixB_mul_inv`, `inv_mul_precisionMatrixB`,
  `precisionMatrixB_inv_eq`, `precisionMatrixB_det`, `precisionMatrixB_posDef`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  * Sec. 2 (`(05)`, `(2007)`, `(2008)`): `partitionFunLeading`, `partitionFunUniform`,
    `bulkCorrLength`, `mul_bulkCorrLength`, `tendsto_surfaceTension_eq_mass`.
  * Sec. 2.1 (`(06012021_1029)`–`(06012021_1031)`): `corrScale`, `rescaledX`, `rescaledY`,
    `kappaFactor`, `chiVar`, `StripConfig`, `StripConfig.updateX`, `StripConfig.removePoint`,
    `uniformStripConfig`, `tauAug`, `deltaTau`.
  * Sec. 3.4 (`(29012021_1758)`): `symmetricTripletConfig`.
  * Appendix A (`(30012021_0936)`): `precisionMatrixB`, `invPrecisionMatrixB`,
    `precisionMatrixB_mul_inv`, `inv_mul_precisionMatrixB`, `precisionMatrixB_inv_eq`,
    `precisionMatrixB_det`, `precisionMatrixB_posDef`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Matrix Topology

namespace Papers.arxiv_2104_05073

/-! ### 1. Strip Geometry, Partition Function, and Rescaled Coordinates -/

section StripGeometry

/-- Leading saddle-point approximation to the strip partition function with boundary-condition
switching on a strip of width `R`, kink mass `m`, and zero-rapidity boundary amplitude `f₀`. -/
def partitionFunLeading (R m f₀ : ℝ) : ℝ :=
  ‖f₀‖ ^ 2 / √(2 * Real.pi * m * R) * Real.exp (-m * R)

/-- Definitional unfolding of `partitionFunLeading`. -/
theorem partitionFunLeading_def (R m f₀ : ℝ) :
    partitionFunLeading R m f₀ = ‖f₀‖ ^ 2 / √(2 * Real.pi * m * R) * Real.exp (-m * R) :=
  rfl

/-- Leading-order strip partition function with uniform boundary conditions. -/
def partitionFunUniform : ℝ := 1

/-- Definitional unfolding of `partitionFunUniform`. -/
theorem partitionFunUniform_def : partitionFunUniform = 1 :=
  rfl

/-- Bulk correlation length `1 / (2 * m)` associated with kink mass `m`. -/
def bulkCorrLength (m : ℝ) : ℝ := 1 / (2 * m)

/-- Definitional unfolding of `bulkCorrLength`. -/
theorem bulkCorrLength_def (m : ℝ) : bulkCorrLength m = 1 / (2 * m) :=
  rfl

/-- Widom-type scaling relation `m * bulkCorrLength m = 1 / 2` for `m ≠ 0`. -/
theorem mul_bulkCorrLength {m : ℝ} (hm : m ≠ 0) : m * bulkCorrLength m = 1 / 2 := by
  rw [bulkCorrLength_def]
  field_simp [hm]

/-- Extraction of the interfacial surface tension from the large-width limit of the strip
partition-function ratio, together with `m * bulkCorrLength m = 1 / 2`. -/
theorem tendsto_surfaceTension_eq_mass {m f₀ : ℝ} (hm : 0 < m) (hf₀ : f₀ ≠ 0) :
    Tendsto
        (fun R : ℝ => -(1 / R) * Real.log (partitionFunLeading R m f₀ / partitionFunUniform))
        atTop (𝓝 m) ∧
      m * bulkCorrLength m = 1 / 2 := by
  refine ⟨?_, mul_bulkCorrLength hm.ne'⟩
  have hf_pos : 0 < ‖f₀‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hf₀)
  have h1 : Tendsto (fun R : ℝ => Real.log (‖f₀‖ ^ 2) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ => (Real.log (2 * Real.pi * m) / 2) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun R : ℝ => (1 / 2 : ℝ) * (Real.log R / R)) atTop (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (1 / 2 : ℝ)
  have hlim : Tendsto
      (fun R : ℝ => m - Real.log (‖f₀‖ ^ 2) / R +
        (Real.log (2 * Real.pi * m) / 2) / R + (1 / 2 : ℝ) * (Real.log R / R))
      atTop (𝓝 m) := by
    simpa using ((tendsto_const_nhds.sub h1).add h2).add h3
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [partitionFunLeading_def, partitionFunUniform_def, div_one]
  have hsqrt : 0 < √(2 * Real.pi * m * R) := by positivity
  have hexp : 0 < Real.exp (-m * R) := Real.exp_pos _
  rw [Real.log_mul (div_pos hf_pos hsqrt).ne' hexp.ne', Real.log_div hf_pos.ne' hsqrt.ne',
    Real.log_sqrt (by positivity), Real.log_mul (by positivity) hR.ne', Real.log_exp]
  field_simp [hR.ne']
  ring

/-- Characteristic transverse fluctuation scale `√(R / (2 * m))`. -/
def corrScale (R m : ℝ) : ℝ := √(R / (2 * m))

/-- Definitional unfolding of `corrScale`. -/
theorem corrScale_def (R m : ℝ) : corrScale R m = √(R / (2 * m)) :=
  rfl

/-- Rescaled horizontal coordinate `x / corrScale R m`. -/
def rescaledX (R m x : ℝ) : ℝ := x / corrScale R m

/-- Definitional unfolding of `rescaledX`. -/
theorem rescaledX_def (R m x : ℝ) : rescaledX R m x = x / corrScale R m :=
  rfl

/-- Rescaled vertical coordinate `2 * y / R` in `(-1, 1)`. -/
def rescaledY (R y : ℝ) : ℝ := 2 * y / R

/-- Definitional unfolding of `rescaledY`. -/
theorem rescaledY_def (R y : ℝ) : rescaledY R y = 2 * y / R :=
  rfl

/-- Local vertical envelope factor `√(1 - τ ^ 2)`. -/
def kappaFactor (τ : ℝ) : ℝ := √(1 - τ ^ 2)

/-- Definitional unfolding of `kappaFactor`. -/
theorem kappaFactor_def (τ : ℝ) : kappaFactor τ = √(1 - τ ^ 2) :=
  rfl

/-- Normalized horizontal scaling variable `rescaledX R m x / kappaFactor (rescaledY R y)`. -/
def chiVar (R m x y : ℝ) : ℝ := rescaledX R m x / kappaFactor (rescaledY R y)

/-- Definitional unfolding of `chiVar`. -/
theorem chiVar_def (R m x y : ℝ) :
    chiVar R m x y = rescaledX R m x / kappaFactor (rescaledY R y) :=
  rfl

/-- Positivity of `corrScale R m` for `0 < R` and `0 < m`. -/
@[simp]
theorem corrScale_pos {R m : ℝ} (hR : 0 < R) (hm : 0 < m) : 0 < corrScale R m := by
  rw [corrScale_def]
  positivity

/-- Square of `corrScale R m` for `0 ≤ R` and `0 ≤ m`. -/
theorem corrScale_sq {R m : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ m) :
    corrScale R m ^ 2 = R / (2 * m) := by
  rw [corrScale_def, Real.sq_sqrt (by positivity)]

/-- For `|y| < R / 2` with `0 < R`, the rescaled vertical coordinate satisfies
`|rescaledY R y| < 1`. -/
theorem abs_rescaledY_lt_one {R y : ℝ} (hR : 0 < R) (hy : |y| < R / 2) :
    |rescaledY R y| < 1 := by
  rw [rescaledY_def, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hR, div_lt_one hR]
  linarith

/-- Positivity of `kappaFactor τ` whenever `|τ| < 1`. -/
@[simp]
theorem kappaFactor_pos {τ : ℝ} (hτ : |τ| < 1) : 0 < kappaFactor τ := by
  rw [kappaFactor_def, Real.sqrt_pos, sub_pos, sq_lt_one_iff_abs_lt_one]
  exact hτ

/-- Square of `kappaFactor τ` whenever `|τ| ≤ 1`. -/
theorem kappaFactor_sq {τ : ℝ} (hτ : |τ| ≤ 1) : kappaFactor τ ^ 2 = 1 - τ ^ 2 := by
  rw [kappaFactor_def, Real.sq_sqrt (by nlinarith [abs_le.mp hτ])]

/-- Positivity of `kappaFactor (rescaledY R y)` for `0 < R` and `|y| < R / 2`. -/
@[simp]
theorem kappaFactor_rescaledY_pos {R y : ℝ} (hR : 0 < R) (hy : |y| < R / 2) :
    0 < kappaFactor (rescaledY R y) :=
  kappaFactor_pos (abs_rescaledY_lt_one hR hy)

/-- An `n`-point configuration on the infinite strip `ℝ × (-R / 2, R / 2)` of width `R > 0`,
kink mass `m > 0`, horizontal coordinates `x`, and strictly decreasing vertical coordinates
`R / 2 > y 0 > ... > y (n - 1) > -R / 2`. -/
@[ext]
structure StripConfig (n : ℕ) where
  /-- Width `R > 0` of the strip `ℝ × (-R / 2, R / 2)`. -/
  R : ℝ
  /-- Kink mass `m > 0`. -/
  m : ℝ
  /-- Horizontal coordinates of the `n` spin insertions. -/
  x : Fin n → ℝ
  /-- Strictly decreasing vertical coordinates in `(-R / 2, R / 2)`. -/
  y : Fin n → ℝ
  /-- Positivity of the strip width `R`. -/
  hR : 0 < R
  /-- Positivity of the kink mass `m`. -/
  hm : 0 < m
  /-- Upper boundary condition `y 0 < R / 2` when `0 < n`. -/
  hy_top : ∀ hn : 0 < n, y ⟨0, hn⟩ < R / 2
  /-- Strict vertical ordering `y 0 > y 1 > ... > y (n - 1)`. -/
  hy_strictAnti : StrictAnti y
  /-- Lower boundary condition `-R / 2 < y (n - 1)` when `0 < n`. -/
  hy_bot : ∀ hn : 0 < n, -R / 2 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Every vertical coordinate of a `StripConfig n` lies strictly inside `(-R / 2, R / 2)`. -/
theorem StripConfig.abs_y_lt {n : ℕ} (c : StripConfig n) (j : Fin n) : |c.y j| < c.R / 2 := by
  have hn : 0 < n := j.pos
  have : NeZero n := ⟨hn.ne'⟩
  rw [abs_lt, ← neg_div]
  refine ⟨?_, ?_⟩
  · exact lt_of_lt_of_le (c.hy_bot hn)
      (c.hy_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt)))
  · exact lt_of_le_of_lt (c.hy_strictAnti.antitone (Fin.zero_le j)) (c.hy_top hn)

/-- Configuration obtained by replacing the `j`-th horizontal coordinate `c.x j` with `t`. -/
def StripConfig.updateX {n : ℕ} (c : StripConfig n) (j : Fin n) (t : ℝ) : StripConfig n where
  R := c.R
  m := c.m
  x := Function.update c.x j t
  y := c.y
  hR := c.hR
  hm := c.hm
  hy_top := c.hy_top
  hy_strictAnti := c.hy_strictAnti
  hy_bot := c.hy_bot

/-- Definitional unfolding of `StripConfig.updateX`. -/
theorem StripConfig.updateX_def {n : ℕ} (c : StripConfig n) (j : Fin n) (t : ℝ) :
    c.updateX j t =
      { R := c.R
        m := c.m
        x := Function.update c.x j t
        y := c.y
        hR := c.hR
        hm := c.hm
        hy_top := c.hy_top
        hy_strictAnti := c.hy_strictAnti
        hy_bot := c.hy_bot } :=
  rfl

@[simp]
theorem StripConfig.updateX_R {n : ℕ} (c : StripConfig n) (j : Fin n) (t : ℝ) :
    (c.updateX j t).R = c.R :=
  rfl

@[simp]
theorem StripConfig.updateX_m {n : ℕ} (c : StripConfig n) (j : Fin n) (t : ℝ) :
    (c.updateX j t).m = c.m :=
  rfl

@[simp]
theorem StripConfig.updateX_x {n : ℕ} (c : StripConfig n) (j : Fin n) (t : ℝ) :
    (c.updateX j t).x = Function.update c.x j t :=
  rfl

@[simp]
theorem StripConfig.updateX_y {n : ℕ} (c : StripConfig n) (j : Fin n) (t : ℝ) :
    (c.updateX j t).y = c.y :=
  rfl

@[simp]
theorem StripConfig.updateX_self {n : ℕ} (c : StripConfig n) (j : Fin n) :
    c.updateX j (c.x j) = c := by
  ext <;> simp

@[simp]
theorem StripConfig.updateX_idem {n : ℕ} (c : StripConfig n) (j : Fin n) (t₁ t₂ : ℝ) :
    (c.updateX j t₁).updateX j t₂ = c.updateX j t₂ := by
  ext <;> simp

/-- Configuration obtained by deleting the `j`-th insertion point from an `(n + 1)`-point
strip configuration `c`. -/
def StripConfig.removePoint {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    StripConfig n where
  R := c.R
  m := c.m
  x := c.x ∘ j.succAbove
  y := c.y ∘ j.succAbove
  hR := c.hR
  hm := c.hm
  hy_top hn := by
    have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    exact lt_of_le_of_lt (c.hy_strictAnti.antitone (Fin.zero_le _)) (c.hy_top (Nat.succ_pos n))
  hy_strictAnti := c.hy_strictAnti.comp_strictMono (Fin.strictMono_succAbove j)
  hy_bot hn := by
    exact lt_of_lt_of_le (c.hy_bot (Nat.succ_pos n))
      (c.hy_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt (j.succAbove _).isLt)))

/-- Definitional unfolding of `StripConfig.removePoint`. -/
theorem StripConfig.removePoint_def {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    c.removePoint j =
      { R := c.R
        m := c.m
        x := c.x ∘ j.succAbove
        y := c.y ∘ j.succAbove
        hR := c.hR
        hm := c.hm
        hy_top := (c.removePoint j).hy_top
        hy_strictAnti := (c.removePoint j).hy_strictAnti
        hy_bot := (c.removePoint j).hy_bot } :=
  rfl

@[simp]
theorem StripConfig.removePoint_R {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    (c.removePoint j).R = c.R :=
  rfl

@[simp]
theorem StripConfig.removePoint_m {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    (c.removePoint j).m = c.m :=
  rfl

@[simp]
theorem StripConfig.removePoint_x {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    (c.removePoint j).x = c.x ∘ j.succAbove :=
  rfl

@[simp]
theorem StripConfig.removePoint_y {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    (c.removePoint j).y = c.y ∘ j.succAbove :=
  rfl

/-- Symmetric three-point strip configuration `(0, y), (x, 0), (0, -y)` for `0 < y < R / 2`. -/
def symmetricTripletConfig (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) : StripConfig 3 where
  R := R
  m := m
  x := ![0, x, 0]
  y := ![y, 0, -y]
  hR := hR
  hm := hm
  hy_top _ := hyR
  hy_strictAnti := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  hy_bot _ := by simp; linarith

/-- Definitional unfolding of `symmetricTripletConfig`. -/
theorem symmetricTripletConfig_def (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    symmetricTripletConfig R m x y hR hm hy0 hyR =
      { R := R
        m := m
        x := ![0, x, 0]
        y := ![y, 0, -y]
        hR := hR
        hm := hm
        hy_top := (symmetricTripletConfig R m x y hR hm hy0 hyR).hy_top
        hy_strictAnti := (symmetricTripletConfig R m x y hR hm hy0 hyR).hy_strictAnti
        hy_bot := (symmetricTripletConfig R m x y hR hm hy0 hyR).hy_bot } :=
  rfl

/-- Uniformly spaced `n`-point strip configuration with vertical coordinates
`y j = (R / 2) * (1 - 2 * (j + 1) / (n + 1))`. -/
def uniformStripConfig (n : ℕ) (R m : ℝ) (hR : 0 < R) (hm : 0 < m)
    (x : Fin n → ℝ) : StripConfig n where
  R := R
  m := m
  x := x
  y := fun j => (R / 2) * (1 - 2 * ((j : ℝ) + 1) / ((n : ℝ) + 1))
  hR := hR
  hm := hm
  hy_top hn := by
    simp only [Nat.cast_zero, zero_add, mul_one]
    have hpos : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
    nlinarith
  hy_strictAnti := by
    intro i j hij
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv : 2 * ((i : ℝ) + 1) / ((n : ℝ) + 1) < 2 * ((j : ℝ) + 1) / ((n : ℝ) + 1) := by
      gcongr
    nlinarith
  hy_bot hn := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Nat.cast_pred hn]
    have hlt : 2 * ((n : ℝ) - 1 + 1) / ((n : ℝ) + 1) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    nlinarith

/-- Definitional unfolding of `uniformStripConfig`. -/
theorem uniformStripConfig_def (n : ℕ) (R m : ℝ) (hR : 0 < R) (hm : 0 < m)
    (x : Fin n → ℝ) :
    uniformStripConfig n R m hR hm x =
      { R := R
        m := m
        x := x
        y := fun j => (R / 2) * (1 - 2 * ((j : ℝ) + 1) / ((n : ℝ) + 1))
        hR := hR
        hm := hm
        hy_top := (uniformStripConfig n R m hR hm x).hy_top
        hy_strictAnti := (uniformStripConfig n R m hR hm x).hy_strictAnti
        hy_bot := (uniformStripConfig n R m hR hm x).hy_bot } :=
  rfl

/-- Augmented vertical coordinate sequence `(1, τ 0, ..., τ (n - 1), -1)` on `Fin (n + 2)`. -/
def tauAug {n : ℕ} (τ : Fin n → ℝ) (k : Fin (n + 2)) : ℝ :=
  if hk0 : k.val = 0 then 1
  else if hkn : k.val = n + 1 then -1
  else τ ⟨k.val - 1, by omega⟩

/-- Definitional unfolding of `tauAug`. -/
theorem tauAug_def {n : ℕ} (τ : Fin n → ℝ) (k : Fin (n + 2)) :
    tauAug τ k =
      if hk0 : k.val = 0 then 1
      else if hkn : k.val = n + 1 then -1
      else τ ⟨k.val - 1, by omega⟩ :=
  rfl

/-- Initial boundary value `tauAug τ 0 = 1`. -/
@[simp, grind =]
theorem tauAug_zero {n : ℕ} (τ : Fin n → ℝ) : tauAug τ 0 = 1 := by
  simp [tauAug_def]

/-- Interior value `tauAug τ j.castSucc.succ = τ j`. -/
@[simp, grind =]
theorem tauAug_castSucc_succ {n : ℕ} (τ : Fin n → ℝ) (j : Fin n) :
    tauAug τ j.castSucc.succ = τ j := by
  simp [tauAug_def, j.isLt.ne]

/-- Interior value `tauAug τ j.succ.castSucc = τ j`. -/
theorem tauAug_succ_castSucc {n : ℕ} (τ : Fin n → ℝ) (j : Fin n) :
    tauAug τ j.succ.castSucc = τ j :=
  tauAug_castSucc_succ τ j

/-- Interior value `tauAug τ ⟨j + 1, hj⟩ = τ j`. -/
theorem tauAug_mk_add_one {n : ℕ} (τ : Fin n → ℝ) (j : Fin n)
    (hj : j.val + 1 < n + 2 := by omega) :
    tauAug τ ⟨j.val + 1, hj⟩ = τ j :=
  tauAug_succ_castSucc τ j

/-- Terminal boundary value `tauAug τ (Fin.last (n + 1)) = -1`. -/
@[simp, grind =]
theorem tauAug_last {n : ℕ} (τ : Fin n → ℝ) : tauAug τ (Fin.last (n + 1)) = -1 := by
  simp [tauAug_def]

/-- Terminal boundary value `tauAug τ ⟨n + 1, hn⟩ = -1`. -/
theorem tauAug_mk_last {n : ℕ} (τ : Fin n → ℝ) (hn : n + 1 < n + 2 := by omega) :
    tauAug τ ⟨n + 1, hn⟩ = -1 :=
  tauAug_last τ

/-- Rescaled vertical spacing `tauAug τ j.castSucc - tauAug τ j.succ`. -/
def deltaTau {n : ℕ} (τ : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  tauAug τ j.castSucc - tauAug τ j.succ

/-- Definitional unfolding of `deltaTau`. -/
theorem deltaTau_def {n : ℕ} (τ : Fin n → ℝ) (j : Fin (n + 1)) :
    deltaTau τ j = tauAug τ j.castSucc - tauAug τ j.succ :=
  rfl

/-- Strict monotonicity of the augmented sequence `tauAug τ` whenever
`1 > τ 0 > ... > τ (n - 1) > -1`. -/
theorem tauAug_strictAnti {n : ℕ} {τ : Fin n → ℝ}
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    StrictAnti (tauAug τ) := by
  intro a b hab
  rcases eq_or_ne a.val 0 with ha0 | ha0
  · have ha : a = 0 := Fin.ext ha0
    subst ha
    rw [tauAug_zero]
    rcases eq_or_ne b.val (n + 1) with hbn | hbn
    · have hb : b = Fin.last (n + 1) := Fin.ext hbn
      subst hb
      rw [tauAug_last]
      norm_num
    · have hn : 0 < n := by omega
      have : NeZero n := ⟨hn.ne'⟩
      let j : Fin n := ⟨b.val - 1, by omega⟩
      have hb : b = j.succ.castSucc := Fin.ext (by simp [j]; omega)
      rw [hb, tauAug_succ_castSucc]
      exact lt_of_le_of_lt (hτ_anti.antitone (Fin.zero_le j)) (hτ_top hn)
  · have hn : 0 < n := by omega
    let i : Fin n := ⟨a.val - 1, by omega⟩
    have ha : a = i.succ.castSucc := Fin.ext (by simp [i]; omega)
    rw [ha, tauAug_succ_castSucc]
    rcases eq_or_ne b.val (n + 1) with hbn | hbn
    · have hb : b = Fin.last (n + 1) := Fin.ext hbn
      subst hb
      rw [tauAug_last]
      exact lt_of_lt_of_le (hτ_bot hn) (hτ_anti.antitone (Fin.mk_le_mk.mpr (by simp; omega)))
    · let j : Fin n := ⟨b.val - 1, by omega⟩
      have hb : b = j.succ.castSucc := Fin.ext (by simp [j]; omega)
      rw [hb, tauAug_succ_castSucc]
      exact hτ_anti (Fin.mk_lt_mk.mpr (by omega))

/-- Every interior coordinate `τ j` satisfies `|τ j| < 1` when `1 > τ 0 > ... > τ (n - 1) > -1`. -/
theorem abs_lt_one_of_tau_ordered {n : ℕ} {τ : Fin n → ℝ}
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (j : Fin n) :
    |τ j| < 1 := by
  have hst := tauAug_strictAnti hτ_top hτ_anti hτ_bot
  rw [abs_lt, ← tauAug_succ_castSucc τ j]
  refine ⟨?_, ?_⟩
  · rw [← tauAug_last τ]
    exact hst (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ j.isLt))
  · rw [← tauAug_zero τ]
    exact hst (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j.val))

/-- Positivity of every rescaled vertical spacing `deltaTau τ j` for ordered `τ`. -/
theorem deltaTau_pos {n : ℕ} {τ : Fin n → ℝ}
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (j : Fin (n + 1)) : 0 < deltaTau τ j := by
  rw [deltaTau_def, sub_pos]
  exact tauAug_strictAnti hτ_top hτ_anti hτ_bot j.castSucc_lt_succ

/-- Total vertical span identity `∑ j : Fin (n + 1), deltaTau τ j = 2`. -/
theorem sum_deltaTau {n : ℕ} (τ : Fin n → ℝ) :
    ∑ j : Fin (n + 1), deltaTau τ j = 2 := by
  simp_rw [deltaTau_def, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun j : Fin (n + 1) => tauAug τ j.castSucc),
    Fin.sum_univ_castSucc (f := fun j : Fin (n + 1) => tauAug τ j.succ)]
  simp only [Fin.castSucc_succ]
  have h0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [h0, hlast, tauAug_zero, tauAug_last]
  ring

end StripGeometry

/-! ### 2. Precision Matrix and Bridge Correlation Matrix -/

section PrecisionAndCorrelation

/-- Symmetric tridiagonal precision matrix of the rapidity Gaussian kernel. -/
def precisionMatrixB {n : ℕ} (τ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then (2 * deltaTau τ i.castSucc)⁻¹ + (2 * deltaTau τ i.succ)⁻¹
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
      -(2 * deltaTau τ (max i j).castSucc)⁻¹
    else 0

/-- Definitional unfolding of `precisionMatrixB`. -/
theorem precisionMatrixB_def {n : ℕ} (τ : Fin n → ℝ) :
    precisionMatrixB τ = Matrix.of fun i j =>
      if i = j then (2 * deltaTau τ i.castSucc)⁻¹ + (2 * deltaTau τ i.succ)⁻¹
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        -(2 * deltaTau τ (max i j).castSucc)⁻¹
      else 0 :=
  rfl

/-- Symmetry of the precision matrix `precisionMatrixB τ`. -/
theorem precisionMatrixB_isSymm {n : ℕ} (τ : Fin n → ℝ) :
    (precisionMatrixB τ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, precisionMatrixB_def, Matrix.of_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij, or_comm, max_comm]

/-- Explicit inverse precision matrix with `(i, j)` entry
`(1 - max (τ i) (τ j)) * (1 + min (τ i) (τ j))`. -/
def invPrecisionMatrixB {n : ℕ} (τ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (1 - max (τ i) (τ j)) * (1 + min (τ i) (τ j))

/-- Definitional unfolding of `invPrecisionMatrixB`. -/
theorem invPrecisionMatrixB_def {n : ℕ} (τ : Fin n → ℝ) :
    invPrecisionMatrixB τ =
      Matrix.of fun i j => (1 - max (τ i) (τ j)) * (1 + min (τ i) (τ j)) :=
  rfl

/-- Symmetry of `invPrecisionMatrixB τ`. -/
theorem invPrecisionMatrixB_isSymm {n : ℕ} (τ : Fin n → ℝ) :
    (invPrecisionMatrixB τ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, invPrecisionMatrixB_def, Matrix.of_apply, max_comm, min_comm]

/-- Summation-by-parts identity for multiplying `precisionMatrixB τ` by a vector extended with
zero boundary values on `Fin (n + 2)`. -/
private lemma sum_precisionMatrixB_mul {n : ℕ} (τ : Fin n → ℝ) (f : Fin (n + 2) → ℝ)
    (hf0 : f 0 = 0) (hflast : f (Fin.last (n + 1)) = 0) (i : Fin n) :
    ∑ j : Fin n, precisionMatrixB τ i j * f j.succ.castSucc =
      (f i.succ.castSucc - f i.castSucc.castSucc) / (2 * deltaTau τ i.castSucc) -
        (f i.succ.succ - f i.succ.castSucc) / (2 * deltaTau τ i.succ) := by
  have hsplit : ∀ j : Fin n,
      precisionMatrixB τ i j * f j.succ.castSucc =
        (if j = i then
          ((2 * deltaTau τ i.castSucc)⁻¹ + (2 * deltaTau τ i.succ)⁻¹) * f i.succ.castSucc
        else 0) +
        (if j.val + 1 = i.val then
          -(2 * deltaTau τ i.castSucc)⁻¹ * f i.castSucc.castSucc
        else 0) +
        (if i.val + 1 = j.val then
          -(2 * deltaTau τ i.succ)⁻¹ * f i.succ.succ
        else 0) := by
    intro j
    rw [precisionMatrixB_def, Matrix.of_apply]
    by_cases hji : j = i
    · subst hji
      simp
    · have hij : i ≠ j := Ne.symm hji
      by_cases hprev : j.val + 1 = i.val
      · have hnext : ¬(i.val + 1 = j.val) := by omega
        have hmax : max i j = i := max_eq_left (Fin.mk_le_mk.mpr (by omega))
        have hfj : j.succ.castSucc = i.castSucc.castSucc := Fin.ext (by simp; omega)
        simp [hij, hji, hprev, hnext, hmax, hfj]
      · by_cases hnext : i.val + 1 = j.val
        · have hmax : max i j = j := max_eq_right (Fin.mk_le_mk.mpr (by omega))
          have hmax_cast : (max i j).castSucc = i.succ := Fin.ext (by simp [hmax]; omega)
          have hfj : j.succ.castSucc = i.succ.succ := Fin.ext (by simp; omega)
          simp [hij, hji, hprev, hnext, hmax_cast, hfj]
        · simp [hij, hji, hprev, hnext]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s1 : (∑ j : Fin n, if j = i then
      ((2 * deltaTau τ i.castSucc)⁻¹ + (2 * deltaTau τ i.succ)⁻¹) * f i.succ.castSucc else 0) =
      ((2 * deltaTau τ i.castSucc)⁻¹ + (2 * deltaTau τ i.succ)⁻¹) * f i.succ.castSucc := by
    simp
  have s2 : (∑ j : Fin n, if j.val + 1 = i.val then
      -(2 * deltaTau τ i.castSucc)⁻¹ * f i.castSucc.castSucc else 0) =
      -(2 * deltaTau τ i.castSucc)⁻¹ * f i.castSucc.castSucc := by
    by_cases hi0 : i.val = 0
    · have hcast : i.castSucc.castSucc = 0 := Fin.ext (by simp [hi0])
      have hnone : ∀ j : Fin n, ¬(j.val + 1 = i.val) := fun j => by omega
      simp [hnone, hcast, hf0]
    · let j₀ : Fin n := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj₀ : j₀.val + 1 = i.val := by simp [j₀]; omega
        simp [hj₀]
      · intro j _ hj
        have hne : j.val + 1 ≠ i.val := fun h => hj (Fin.ext (by simp [j₀]; omega))
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
  have s3 : (∑ j : Fin n, if i.val + 1 = j.val then
      -(2 * deltaTau τ i.succ)⁻¹ * f i.succ.succ else 0) =
      -(2 * deltaTau τ i.succ)⁻¹ * f i.succ.succ := by
    by_cases hin : i.val + 1 = n
    · have hlast : i.succ.succ = Fin.last (n + 1) := Fin.ext (by simp [hin])
      have hnone : ∀ j : Fin n, ¬(i.val + 1 = j.val) := fun j => by omega
      simp [hnone, hlast, hflast]
    · let j₁ : Fin n := ⟨i.val + 1, by omega⟩
      rw [Finset.sum_eq_single j₁]
      · have hj₁ : i.val + 1 = j₁.val := by simp [j₁]
        simp [hj₁]
      · intro j _ hj
        have hne : i.val + 1 ≠ j.val := fun h => hj (Fin.ext (by simp [j₁]; omega))
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ j₁) hmem
  rw [s1, s2, s3]
  ring

private def greenBridgeAux {n : ℕ} (τ : Fin n → ℝ) (k : Fin n) (m : Fin (n + 2)) : ℝ :=
  (1 - max (tauAug τ m) (τ k)) * (1 + min (tauAug τ m) (τ k))

private lemma greenBridgeAux_zero {n : ℕ} {τ : Fin n → ℝ}
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (k : Fin n) :
    greenBridgeAux τ k 0 = 0 := by
  have hk := abs_lt.mp (abs_lt_one_of_tau_ordered hτ_top hτ_anti hτ_bot k)
  rw [greenBridgeAux, tauAug_zero, max_eq_left hk.2.le, sub_self, zero_mul]

private lemma greenBridgeAux_last {n : ℕ} {τ : Fin n → ℝ}
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (k : Fin n) :
    greenBridgeAux τ k (Fin.last (n + 1)) = 0 := by
  have hk := abs_lt.mp (abs_lt_one_of_tau_ordered hτ_top hτ_anti hτ_bot k)
  rw [greenBridgeAux, tauAug_last, min_eq_left hk.1.le, add_neg_cancel, mul_zero]

private lemma greenBridgeAux_diff_div {n : ℕ} {τ : Fin n → ℝ}
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (k : Fin n) (m : Fin (n + 1)) :
    (greenBridgeAux τ k m.castSucc - greenBridgeAux τ k m.succ) / (2 * deltaTau τ m) =
      if m.val ≤ k.val then -(1 + τ k) / 2 else (1 - τ k) / 2 := by
  have hst := tauAug_strictAnti hτ_top hτ_anti hτ_bot
  have hd : deltaTau τ m ≠ 0 := (deltaTau_pos hτ_top hτ_anti hτ_bot m).ne'
  rw [greenBridgeAux, greenBridgeAux, ← tauAug_succ_castSucc τ k]
  split_ifs with hmk
  · have h1 : m.castSucc ≤ k.succ.castSucc := Fin.mk_le_mk.mpr (by simp; omega)
    have h2 : m.succ ≤ k.succ.castSucc := Fin.mk_le_mk.mpr (by simp; omega)
    rw [max_eq_left (hst.antitone h1), min_eq_right (hst.antitone h1),
      max_eq_left (hst.antitone h2), min_eq_right (hst.antitone h2), tauAug_succ_castSucc]
    have hnum : (1 - tauAug τ m.castSucc) * (1 + τ k) - (1 - tauAug τ m.succ) * (1 + τ k) =
        -deltaTau τ m * (1 + τ k) := by
      rw [deltaTau_def]
      ring
    rw [hnum]
    field_simp [hd]
  · have h1 : k.succ.castSucc ≤ m.castSucc := Fin.mk_le_mk.mpr (by simp; omega)
    have h2 : k.succ.castSucc ≤ m.succ := Fin.mk_le_mk.mpr (by simp; omega)
    rw [max_eq_right (hst.antitone h1), min_eq_left (hst.antitone h1),
      max_eq_right (hst.antitone h2), min_eq_left (hst.antitone h2), tauAug_succ_castSucc]
    have hnum : (1 - τ k) * (1 + tauAug τ m.castSucc) - (1 - τ k) * (1 + tauAug τ m.succ) =
        deltaTau τ m * (1 - τ k) := by
      rw [deltaTau_def]
      ring
    rw [hnum]
    field_simp [hd]

/-- Right-inverse identity `precisionMatrixB τ * invPrecisionMatrixB τ = 1`. -/
theorem precisionMatrixB_mul_inv {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    precisionMatrixB τ * invPrecisionMatrixB τ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcol : ∀ j : Fin n, invPrecisionMatrixB τ j k = greenBridgeAux τ k j.succ.castSucc :=
    fun j => by rw [invPrecisionMatrixB_def, greenBridgeAux, tauAug_succ_castSucc]; rfl
  have hsum : (∑ j : Fin n, precisionMatrixB τ i j * invPrecisionMatrixB τ j k) =
      ∑ j : Fin n, precisionMatrixB τ i j * greenBridgeAux τ k j.succ.castSucc :=
    Finset.sum_congr rfl fun j _ => by rw [hcol j]
  rw [hsum, sum_precisionMatrixB_mul τ (greenBridgeAux τ k)
    (greenBridgeAux_zero hτ_top hτ_anti hτ_bot k)
    (greenBridgeAux_last hτ_top hτ_anti hτ_bot k) i]
  have hneg : ∀ m : Fin (n + 1),
      (greenBridgeAux τ k m.succ - greenBridgeAux τ k m.castSucc) / (2 * deltaTau τ m) =
        -((greenBridgeAux τ k m.castSucc - greenBridgeAux τ k m.succ) / (2 * deltaTau τ m)) :=
    fun m => by ring
  have hcast_eq : i.succ.castSucc = i.castSucc.succ := rfl
  rw [hneg i.succ, hcast_eq, hneg i.castSucc,
    greenBridgeAux_diff_div hτ_top hτ_anti hτ_bot k i.castSucc, ← hcast_eq,
    greenBridgeAux_diff_div hτ_top hτ_anti hτ_bot k i.succ]
  simp only [Fin.val_castSucc, Fin.val_succ]
  rcases lt_trichotomy i.val k.val with hik | hik | hki
  · have h1 : i.val ≤ k.val := hik.le
    have h2 : i.val + 1 ≤ k.val := hik
    have hne : i ≠ k := fun h => hik.ne (congrArg Fin.val h)
    simp [h1, h2, hne]
  · have heq : i = k := Fin.ext hik
    subst heq
    simp
    ring
  · have h1 : ¬(i.val ≤ k.val) := by omega
    have h2 : ¬(i.val + 1 ≤ k.val) := by omega
    have hne : i ≠ k := fun h => hki.ne' (congrArg Fin.val h)
    simp [h1, h2, hne]

/-- Left-inverse identity `invPrecisionMatrixB τ * precisionMatrixB τ = 1`. -/
theorem inv_mul_precisionMatrixB {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    invPrecisionMatrixB τ * precisionMatrixB τ = 1 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_one,
    (precisionMatrixB_isSymm τ).eq, (invPrecisionMatrixB_isSymm τ).eq]
  exact precisionMatrixB_mul_inv τ hτ_top hτ_anti hτ_bot

/-- Matrix inverse identification `(precisionMatrixB τ)⁻¹ = invPrecisionMatrixB τ`. -/
theorem precisionMatrixB_inv_eq {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    (precisionMatrixB τ)⁻¹ = invPrecisionMatrixB τ :=
  Matrix.inv_eq_right_inv (precisionMatrixB_mul_inv τ hτ_top hτ_anti hτ_bot)

private lemma deltaTau_tail_zero {m : ℕ} (τ : Fin (m + 1) → ℝ) :
    deltaTau (fun k : Fin m => τ k.succ) 0 =
      deltaTau τ (0 : Fin (m + 1)).castSucc + deltaTau τ (0 : Fin (m + 1)).succ := by
  rw [deltaTau_def, deltaTau_def, deltaTau_def]
  have h0a : (0 : Fin (m + 1)).castSucc = 0 := rfl
  have h0b : (0 : Fin (m + 2)).castSucc = 0 := rfl
  have h1 : (0 : Fin (m + 1)).succ.castSucc = (0 : Fin (m + 1)).castSucc.succ := rfl
  have hmid : (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).castSucc.succ := by ext; simp
  rw [h0a, tauAug_zero, h0b, tauAug_zero, h1, ← hmid]
  rcases eq_or_ne m 0 with rfl | hm
  · have h3 : (0 : Fin 1).succ.succ = Fin.last 2 := rfl
    have h2 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h3, tauAug_last, h2, tauAug_last]
    ring
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hb : (0 : Fin (m + 1)).succ.succ =
        (⟨1, Nat.succ_lt_succ hm_pos⟩ : Fin (m + 1)).succ.castSucc := by
      ext; simp
    have ha : (0 : Fin (m + 1)).succ = (⟨0, hm_pos⟩ : Fin m).succ.castSucc := by ext; simp
    rw [hb, tauAug_succ_castSucc, ha, tauAug_succ_castSucc]
    have hidx : (⟨0, hm_pos⟩ : Fin m).succ = ⟨1, Nat.succ_lt_succ hm_pos⟩ := by ext; simp
    rw [hidx]
    ring

private lemma deltaTau_tail_succ {m : ℕ} (τ : Fin (m + 1) → ℝ) (k : Fin m) :
    deltaTau (fun j : Fin m => τ j.succ) k.succ = deltaTau τ k.succ.succ := by
  rw [deltaTau_def, deltaTau_def]
  have ha : tauAug (fun j : Fin m => τ j.succ) k.succ.castSucc =
      tauAug τ k.succ.succ.castSucc := by
    rw [tauAug_succ_castSucc, tauAug_succ_castSucc]
  have hb : tauAug (fun j : Fin m => τ j.succ) k.succ.succ =
      tauAug τ k.succ.succ.succ := by
    by_cases hk : k.val + 1 = m
    · have hL2 : k.succ.succ.succ = Fin.last (m + 2) := Fin.ext (by simp [hk])
      have hL1 : k.succ.succ = Fin.last (m + 1) := Fin.ext (by simp [hk])
      rw [hL2, tauAug_last, hL1, tauAug_last]
    · have hk' : k.val + 1 < m := lt_of_le_of_ne k.isLt hk
      have hB : k.succ.succ.succ =
          (⟨k.val + 2, Nat.succ_lt_succ hk'⟩ : Fin (m + 1)).succ.castSucc :=
        Fin.ext (by simp)
      have hA : k.succ.succ = (⟨k.val + 1, hk'⟩ : Fin m).succ.castSucc := Fin.ext (by simp)
      rw [hB, tauAug_succ_castSucc, hA, tauAug_succ_castSucc]
      rfl
  rw [ha, hb]

/-- Exact determinant of `precisionMatrixB τ`:
`(precisionMatrixB τ).det = 2 ^ (-(n : ℤ) + 1) * ∏ j : Fin (n + 1), (deltaTau τ j)⁻¹`. -/
theorem precisionMatrixB_det {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    (precisionMatrixB τ).det =
      (2 : ℝ) ^ (-(n : ℤ) + 1) * ∏ j : Fin (n + 1), (deltaTau τ j)⁻¹ := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty]
    have hd0 : deltaTau τ 0 = 2 := by
      have h0 : (0 : Fin 1).castSucc = 0 := rfl
      have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [deltaTau_def, h0, tauAug_zero, h1, tauAug_last]
      norm_num
    simp [hd0]
  | succ m ih =>
    let τ' : Fin m → ℝ := fun k => τ k.succ
    have hτ'_top : ∀ hm : 0 < m, τ' ⟨0, hm⟩ < 1 := fun hm =>
      (hτ_anti (by simp [Fin.lt_def] : (0 : Fin (m + 1)) < ⟨1, Nat.succ_lt_succ hm⟩)).trans
        (hτ_top (Nat.succ_pos m))
    have hτ'_anti : StrictAnti τ' := fun i j hij =>
      hτ_anti (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hij))
    have hτ'_bot : ∀ hm : 0 < m, -1 < τ' ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := fun hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact hτ_bot (Nat.succ_pos (k + 1))
    set j₀ : Fin (m + 2) := (0 : Fin (m + 1)).castSucc
    set j₁ : Fin (m + 2) := (0 : Fin (m + 1)).succ
    have hd0_pos : 0 < deltaTau τ j₀ := deltaTau_pos hτ_top hτ_anti hτ_bot j₀
    have hd1_pos : 0 < deltaTau τ j₁ := deltaTau_pos hτ_top hτ_anti hτ_bot j₁
    have hd0_ne : deltaTau τ j₀ ≠ 0 := hd0_pos.ne'
    have hd1_ne : deltaTau τ j₁ ≠ 0 := hd1_pos.ne'
    let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
      (finSumFinEquiv (m := 1) (n := m)).trans (finCongr (Nat.add_comm 1 m))
    have he_inl : e (Sum.inl 0) = 0 := Fin.ext (by simp [e])
    have he_inr : ∀ k : Fin m, e (Sum.inr k) = k.succ := fun k => Fin.ext (by simp [e])
    let A : Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ _ => (2 * deltaTau τ j₀)⁻¹ + (2 * deltaTau τ j₁)⁻¹
    let B : Matrix (Fin 1) (Fin m) ℝ :=
      fun _ j => if j.val = 0 then -(2 * deltaTau τ j₁)⁻¹ else 0
    let C : Matrix (Fin m) (Fin 1) ℝ :=
      fun i _ => if i.val = 0 then -(2 * deltaTau τ j₁)⁻¹ else 0
    let D : Matrix (Fin m) (Fin m) ℝ :=
      (precisionMatrixB τ).submatrix Fin.succ Fin.succ
    have hblock : (precisionMatrixB τ).submatrix e e = Matrix.fromBlocks A B C D := by
      ext x y
      rcases x with i | i <;> rcases y with j | j
      · fin_cases i; fin_cases j
        simp [he_inl, precisionMatrixB_def, A, j₀, j₁, Matrix.fromBlocks]
      · fin_cases i
        change precisionMatrixB τ (e (Sum.inl 0)) (e (Sum.inr j)) = B 0 j
        rw [he_inl, he_inr, precisionMatrixB_def, Matrix.of_apply]
        have h0s : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        by_cases hj0 : j.val = 0
        · have hmax : max (0 : Fin (m + 1)) j.succ = j.succ :=
            max_eq_right (Fin.zero_le j.succ)
          have hjc : j.succ.castSucc = j₁ := Fin.ext (by simp [hj0, j₁])
          rw [hmax]
          simp [B, h0s, hj0, hjc]
        · have hne : ¬((0 : Fin (m + 1)).val + 1 = j.succ.val ∨
              j.succ.val + 1 = (0 : Fin (m + 1)).val) := by
            simp; omega
          simp [B, h0s, hj0]
      · fin_cases j
        change precisionMatrixB τ (e (Sum.inr i)) (e (Sum.inl 0)) = C i 0
        rw [he_inl, he_inr, precisionMatrixB_def, Matrix.of_apply]
        have hs0 : i.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero i
        by_cases hi0 : i.val = 0
        · have hmax : max i.succ (0 : Fin (m + 1)) = i.succ :=
            max_eq_left (Fin.zero_le i.succ)
          have hic : i.succ.castSucc = j₁ := Fin.ext (by simp [hi0, j₁])
          rw [hmax]
          simp [C, hs0, hi0, hic]
        · have hne : ¬(i.succ.val + 1 = (0 : Fin (m + 1)).val ∨
              (0 : Fin (m + 1)).val + 1 = i.succ.val) := by
            simp; omega
          simp [C, hs0, hi0]
      · simp [he_inr, D]
    have hA_val : A 0 0 =
        (deltaTau τ j₀ + deltaTau τ j₁) / (2 * deltaTau τ j₀ * deltaTau τ j₁) := by
      simp only [A]
      field_simp [hd0_ne, hd1_ne]
      ring
    have hA_pos : 0 < A 0 0 := by rw [hA_val]; positivity
    have hA_unit : IsUnit A.det := by
      rw [Matrix.det_fin_one]
      exact hA_pos.ne'.isUnit
    have hinvA : A⁻¹ 0 0 = (A 0 0)⁻¹ := by
      have hmul : A * Matrix.of (fun _ _ : Fin 1 => (A 0 0)⁻¹) = 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, hA_pos.ne']
      rw [Matrix.inv_eq_right_inv hmul, Matrix.of_apply]
    have hschur : D - C * A⁻¹ * B = precisionMatrixB τ' := by
      ext i j
      have hCAB : (C * A⁻¹ * B) i j =
          if i.val = 0 ∧ j.val = 0 then
            (4 * deltaTau τ j₁ ^ 2)⁻¹ * (A 0 0)⁻¹
          else 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
        simp only [C, B, hinvA]
        split_ifs <;> simp_all
        ring
      rw [Matrix.sub_apply, hCAB]
      simp only [D, Matrix.submatrix_apply, precisionMatrixB_def, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        dsimp only [τ']
        simp only [↓reduceIte, deltaTau_tail_succ]
        by_cases hi0 : i.val = 0
        · have his : i.succ.castSucc = j₁ := Fin.ext (by simp [hi0, j₁])
          have hic : i.castSucc = 0 := Fin.ext (by simp [hi0])
          simp only [hi0, and_self, ↓reduceIte, his]
          rw [hic, deltaTau_tail_zero]
          have hsum_ne : deltaTau τ j₀ + deltaTau τ j₁ ≠ 0 := (add_pos hd0_pos hd1_pos).ne'
          rw [hA_val]
          change (2 * deltaTau τ j₁)⁻¹ + (2 * deltaTau τ i.succ.succ)⁻¹ -
              (4 * deltaTau τ j₁ ^ 2)⁻¹ *
                ((deltaTau τ j₀ + deltaTau τ j₁) / (2 * deltaTau τ j₀ * deltaTau τ j₁))⁻¹ =
            (2 * (deltaTau τ j₀ + deltaTau τ j₁))⁻¹ + (2 * deltaTau τ i.succ.succ)⁻¹
          field_simp [hd0_ne, hd1_ne, hsum_ne]
          ring
        · have his : i.succ.castSucc = i.castSucc.succ := Fin.ext (by simp)
          have htail : deltaTau (fun k : Fin m => τ k.succ) i.castSucc =
              deltaTau τ i.succ.castSucc := by
            obtain ⟨k, hk⟩ : ∃ k : Fin m, i.castSucc = k.succ :=
              ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
            rw [hk, deltaTau_tail_succ, ← hk, his]
          simp [hi0, htail]
      · have hsij : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
        have hand : ¬(i.val = 0 ∧ j.val = 0) := fun ⟨h1, h2⟩ => hij (Fin.ext (by omega))
        simp only [hand, ↓reduceIte, sub_zero, hsij, hij, Fin.val_succ, add_left_inj]
        split_ifs with hadj
        · have hmax : (max i.succ j.succ).castSucc = (max i j).succ.castSucc := by
            rcases le_total i j with hle | hle
            · have hs : i.succ ≤ j.succ := Fin.mk_le_mk.mpr (Nat.succ_le_succ hle)
              rw [max_eq_right hle, max_eq_right hs]
            · have hs : j.succ ≤ i.succ := Fin.mk_le_mk.mpr (Nat.succ_le_succ hle)
              rw [max_eq_left hle, max_eq_left hs]
          have htail : deltaTau τ' (max i j).castSucc = deltaTau τ (max i j).succ.castSucc := by
            have hm0 : (max i j).val ≠ 0 := by
              intro h
              have hi0 : i.val ≤ 0 := h ▸ le_max_left i j
              have hj0 : j.val ≤ 0 := h ▸ le_max_right i j
              exact hij (Fin.ext (by omega))
            obtain ⟨k, hk⟩ : ∃ k : Fin m, (max i j).castSucc = k.succ :=
              ⟨⟨(max i j).val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
            rw [hk, deltaTau_tail_succ]
            congr 1
            exact Fin.ext (by simp [← hk])
          rw [hmax, htail]
        · rfl
    have hdet_e : (precisionMatrixB τ).det = ((precisionMatrixB τ).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e (precisionMatrixB τ)).symm
    have : Invertible A.det := hA_unit.invertible
    have : Invertible A := A.invertibleOfDetInvertible
    rw [hdet_e, hblock, Matrix.det_fromBlocks₁₁ A B C D, Matrix.invOf_eq_nonsing_inv,
      Matrix.det_fin_one, hschur, ih τ' hτ'_top hτ'_anti hτ'_bot]
    rw [Fin.prod_univ_succ (f := fun j : Fin (m + 1) => (deltaTau τ' j)⁻¹),
      Fin.prod_univ_succ (f := fun j : Fin (m + 2) => (deltaTau τ j)⁻¹),
      Fin.prod_univ_succ (f := fun j : Fin (m + 1) => (deltaTau τ j.succ)⁻¹)]
    have hprod : (∏ j : Fin m, (deltaTau τ' j.succ)⁻¹) =
        ∏ j : Fin m, (deltaTau τ j.succ.succ)⁻¹ :=
      Finset.prod_congr rfl fun j _ => by rw [deltaTau_tail_succ]
    rw [hprod, deltaTau_tail_zero, hA_val]
    have hpow : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ) + 1) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(m : ℤ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one, show -((m : ℤ) + 1) + 1 = (-1 : ℤ) + (-(m : ℤ) + 1) by ring,
        zpow_add₀ two_ne_zero, zpow_neg_one]
    rw [hpow]
    have hsum_ne : deltaTau τ j₀ + deltaTau τ j₁ ≠ 0 := (add_pos hd0_pos hd1_pos).ne'
    change ((deltaTau τ j₀ + deltaTau τ j₁) / (2 * deltaTau τ j₀ * deltaTau τ j₁)) *
        ((2 : ℝ) ^ (-(m : ℤ) + 1) *
          ((deltaTau τ j₀ + deltaTau τ j₁)⁻¹ * ∏ j : Fin m, (deltaTau τ j.succ.succ)⁻¹)) =
      (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(m : ℤ) + 1) *
        ((deltaTau τ j₀)⁻¹ * ((deltaTau τ j₁)⁻¹ * ∏ j : Fin m, (deltaTau τ j.succ.succ)⁻¹))
    field_simp [hd0_ne, hd1_ne, hsum_ne]

/-- Positive definiteness of `precisionMatrixB τ` for ordered `τ`. -/
theorem precisionMatrixB_posDef {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    (precisionMatrixB τ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (precisionMatrixB_isSymm τ) fun x hx => ?_
  let xAug : Fin (n + 2) → ℝ := fun k =>
    if hk0 : k.val = 0 then 0 else if hkn : k.val = n + 1 then 0 else x ⟨k.val - 1, by omega⟩
  have hx0 : xAug 0 = 0 := by simp [xAug]
  have hxlast : xAug (Fin.last (n + 1)) = 0 := by simp [xAug]
  have hx_int : ∀ j : Fin n, xAug j.succ.castSucc = x j := fun j => by
    simp [xAug, j.isLt.ne]
  have hquad : x ⬝ᵥ (precisionMatrixB τ).mulVec x =
      ∑ m : Fin (n + 1), (xAug m.castSucc - xAug m.succ) ^ 2 / (2 * deltaTau τ m) := by
    have hdot : x ⬝ᵥ (precisionMatrixB τ).mulVec x =
        ∑ i : Fin n, xAug i.succ.castSucc *
          ∑ j : Fin n, precisionMatrixB τ i j * xAug j.succ.castSucc := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx_int i, Matrix.mulVec]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hx_int j]
    rw [hdot]
    simp_rw [sum_precisionMatrixB_mul τ xAug hx0 hxlast, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n, xAug i.succ.castSucc *
        ((xAug i.succ.castSucc - xAug i.castSucc.castSucc) / (2 * deltaTau τ i.castSucc))) =
        ∑ m : Fin (n + 1), xAug m.succ *
          ((xAug m.succ - xAug m.castSucc) / (2 * deltaTau τ m)) := by
      rw [Fin.sum_univ_castSucc (f := fun m : Fin (n + 1) =>
        xAug m.succ * ((xAug m.succ - xAug m.castSucc) / (2 * deltaTau τ m)))]
      have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := rfl
      simp only [Fin.castSucc_succ, hlast_succ, hxlast, zero_mul, add_zero]
    have h2 : (∑ i : Fin n, xAug i.succ.castSucc *
        ((xAug i.succ.succ - xAug i.succ.castSucc) / (2 * deltaTau τ i.succ))) =
        ∑ m : Fin (n + 1), xAug m.castSucc *
          ((xAug m.succ - xAug m.castSucc) / (2 * deltaTau τ m)) := by
      rw [Fin.sum_univ_succ (f := fun m : Fin (n + 1) =>
        xAug m.castSucc * ((xAug m.succ - xAug m.castSucc) / (2 * deltaTau τ m)))]
      have h0_cast : (0 : Fin (n + 1)).castSucc = 0 := rfl
      simp only [h0_cast, hx0, zero_mul, zero_add]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp only [star_trivial]
  rw [hquad]
  have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin (n + 1))),
      0 ≤ (xAug m.castSucc - xAug m.succ) ^ 2 / (2 * deltaTau τ m) := fun m _ =>
    div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le (deltaTau_pos hτ_top hτ_anti hτ_bot m).le)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun hzero => hx ?_
  have hstep : ∀ m : Fin (n + 1), xAug m.castSucc = xAug m.succ := by
    intro m
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm m (Finset.mem_univ m)
    have hd : 2 * deltaTau τ m ≠ 0 := (mul_pos two_pos (deltaTau_pos hτ_top hτ_anti hτ_bot m)).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [hd] using hterm))
  have hzeroAug : ∀ (k : ℕ) (hk : k < n + 2), xAug ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hx0
    | succ k ih =>
      intro hk
      let m : Fin (n + 1) := ⟨k, by omega⟩
      change xAug m.succ = 0
      rw [← hstep m]
      exact ih (by omega)
  ext j
  rw [← hx_int j]
  exact hzeroAug (j.val + 1) (by omega)

end PrecisionAndCorrelation

end Papers.arxiv_2104_05073

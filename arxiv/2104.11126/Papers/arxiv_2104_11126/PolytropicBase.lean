module

/- Source paper attribution (adapted work):
   Title: On self-gravitating polytropic elastic balls
   Author: Simone Calogero
   Source: https://arxiv.org/abs/2104.11126 (arXiv:2104.11126; DOI 10.1007/s00023-022-01205-w)
   Copyright: Copyright (c) 2021 Simone Calogero (retained under license)
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Adapted work: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author is implied. -/

public import Papers.arxiv_2104_11126.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Polytropic Hyperelastic Constitutive Model and Baker–Ericksen Analysis

Core constitutive definitions, calculus, smoothness, hyperelasticity, elasticity, and
Baker–Ericksen / stored-energy positivity characterizations for Sections 3 and 4 of Simone
Calogero, *On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`).

## Main declarations

* **Shear, admissibility, and boundary shear (`§3`)**:
  - `polyShear`, `polyFRadShear`: shear function `S(y)` and radial shear function
    `f_rad(y) = y² S'(y)`.
  - `polyAdmissible`: admissible parameter regime
    `-1 < ν ≤ 1 / 2`, `γ > 0`, `β ≠ 0`, `β ≤ 3 ((1 - ν) / (1 + ν)) γ`.
  - `polyBoundaryShear`: constant boundary shear `y_b ∈ [0, 1)`, with
    `polyBoundaryShear_mem_Ico`, `polyBoundaryShear_rpow_eq`, `polyBoundaryShear_eq_zero_iff`.
* **Polytropic constitutive functions and stored energy (`§3–4`)**:
  - `polyQ`, `polyB`: auxiliary functions `Q(y)` (extended continuously to `(1 - 2ν) / (1 + ν)` at
    `y = 1`) and `B(y)`.
  - `polyPRad`, `polyPTan`, `polyStoredEnergy`: radial/tangential pressures and stored energy
    `\widehat{w}`, with `polyStoredEnergy_eq_table_1`..`4` matching Table `\ref{wpoly}`.
  - `polyTheta`, `polyFRad`, `polyFTan`: static ODE constant `θ` and shifted pressure functions
    `F_rad`, `F_tan`.
* **Regularity, hyperelasticity, and elasticity (`§3`)**:
  - `contDiffOn_polyQ`, `contDiffOn_polyPRad`, `contDiffOn_polyPTan`,
    `contDiffOn_polyStoredEnergy`: smoothness via unit-interval integral representations.
  - `isHyperelasticWith_poly`, `isElasticConstitutive_poly`, `partialDelta_polyPRad`,
    `polyPTan_sub_polyPRad`.
* **Baker–Ericksen inequality and stored-energy non-negativity (`§3`, Proposition `\ref{BEpro}`)**:
  - `polyB_one`, `polyB_pos`, `hasDerivAt_polyQ`, `tendsto_polyQ_one`,
    `polyQ_nonneg_of_le_one`, `polyQ_nonneg_iff`, `polyStoredEnergy_nonneg_of_le`,
    `polyStoredEnergy_nonneg_iff` (verifying all branches, including `γ = 1`, `β = 1`, and
    `ν = 1 / 2`).

## Source correspondence

* `Polytropic_prestressed12.tex` §3: `\label{functionG}`, Table `\label{wpoly}`, Definition
  `\label{polytropicdef}`, and
  Proposition `\label{BEpro}`.
* `Polytropic_prestressed12.tex` §4: `\label{pressures}`, `\label{deftheta}`.

## Formalization Notes

* In `\label{Q}` (`Polytropic_prestressed12.tex`, line 1700), `Q(y)` has a removable `0 / 0`
  singularity at `y = 1`; `polyQ` sets `Q(1) = (1 - 2 * ν) / (1 + ν)` (used in line 1772).
* In `\label{pressures}` (`Polytropic_prestressed12.tex`, line 1832), `F_\mathrm{rad}` is printed
  twice instead of `F_\mathrm{tan}`; `polyFTan` formalizes the tangential pressure.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff unitInterval

namespace Papers.arxiv_2104_11126

/-! ### 1. Shear Function, Admissibility, and Boundary Shear -/

section ShearAndBoundary

/-- Polytropic shear function `S(y)` from `\label{functionG}` (`Polytropic_prestressed12.tex`,
lines 1614–1617), branched at `β = 1`. -/
def polyShear (ν β y : ℝ) : ℝ :=
  if β = 1 then ((1 - ν) / (1 + ν)) * (Real.log y + y⁻¹ - 1)
  else ((1 - ν) / (1 + ν)) * (y ^ (β - 1) / (β * (β - 1)) + y⁻¹ / β - 1 / (β - 1))

/-- Defining equation for `polyShear`. -/
theorem polyShear_def (ν β y : ℝ) :
    polyShear ν β y =
      if β = 1 then ((1 - ν) / (1 + ν)) * (Real.log y + y⁻¹ - 1)
      else ((1 - ν) / (1 + ν)) * (y ^ (β - 1) / (β * (β - 1)) + y⁻¹ / β - 1 / (β - 1)) := rfl

/-- Normalization `S(1) = 0` for `β ≠ 0`. -/
@[simp]
theorem polyShear_one (ν : ℝ) {β : ℝ} (hβ : β ≠ 0) : polyShear ν β 1 = 0 := by
  by_cases h1 : β = 1
  · simp [polyShear_def, h1]
  · have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [polyShear_def, ite_eq_right h1, Real.one_rpow, inv_one]
    have hz : 1 / (β * (β - 1)) + 1 / β - 1 / (β - 1) = 0 := by field_simp; ring
    rw [hz, mul_zero]

/-- Polytropic radial shear function `f_rad(y)` from `\label{fradpoly}` (line 1632). -/
def polyFRadShear (ν β y : ℝ) : ℝ := ((1 - ν) / (1 + ν)) * ((y ^ β - 1) / β)

/-- Defining equation for `polyFRadShear`. -/
theorem polyFRadShear_def (ν β y : ℝ) :
    polyFRadShear ν β y = ((1 - ν) / (1 + ν)) * ((y ^ β - 1) / β) := rfl

/-- Normalization `f_rad(1) = 0`. -/
@[simp, grind =]
theorem polyFRadShear_one (ν β : ℝ) : polyFRadShear ν β 1 = 0 := by simp [polyFRadShear_def]

/-- Admissible parameter regime for the polytropic elastic constitutive model
(Definition `\ref{polytropicdef}`). -/
def polyAdmissible (ν γ β : ℝ) : Prop :=
  -1 < ν ∧ ν ≤ 1 / 2 ∧ 0 < γ ∧ β ≠ 0 ∧ β ≤ 3 * ((1 - ν) / (1 + ν)) * γ

/-- Defining equation for `polyAdmissible`. -/
theorem polyAdmissible_def (ν γ β : ℝ) :
    polyAdmissible ν γ β ↔
      -1 < ν ∧ ν ≤ 1 / 2 ∧ 0 < γ ∧ β ≠ 0 ∧ β ≤ 3 * ((1 - ν) / (1 + ν)) * γ := Iff.rfl

/-- Constant boundary shear `y_b` from `\label{ystarpoly}` (`Polytropic_prestressed12.tex`,
line 1636). -/
def polyBoundaryShear (ν γ β : ℝ) : ℝ :=
  (1 - (β / (3 * γ)) * ((1 + ν) / (1 - ν))) ^ (1 / β)

/-- Defining equation for `polyBoundaryShear`. -/
theorem polyBoundaryShear_def (ν γ β : ℝ) :
    polyBoundaryShear ν γ β = (1 - (β / (3 * γ)) * ((1 + ν) / (1 - ν))) ^ (1 / β) := rfl

private lemma boundaryShear_base_nonneg {ν γ β : ℝ} (h : polyAdmissible ν γ β) :
    0 ≤ 1 - (β / (3 * γ)) * ((1 + ν) / (1 - ν)) := by
  have h1ν : 0 < 1 + ν := by linarith [h.1]
  have h1mν : 0 < 1 - ν := by linarith [h.2.1]
  have hγ : 0 < γ := h.2.2.1
  have hle : (β / (3 * γ)) * ((1 + ν) / (1 - ν)) ≤ 1 := by
    rw [← mul_div_mul_comm, div_le_one (by positivity)]
    have hmul : β * (1 + ν) ≤ (3 * ((1 - ν) / (1 + ν)) * γ) * (1 + ν) :=
      mul_le_mul_of_nonneg_right h.2.2.2.2 h1ν.le
    have hrhs : (3 * ((1 - ν) / (1 + ν)) * γ) * (1 + ν) = 3 * γ * (1 - ν) := by field_simp
    linarith
  linarith

/-- Under `polyAdmissible ν γ β`, `y_b ^ β = 1 - (β / (3 * γ)) * ((1 + ν) / (1 - ν))`. -/
theorem polyBoundaryShear_rpow_eq {ν γ β : ℝ} (h : polyAdmissible ν γ β) :
    polyBoundaryShear ν γ β ^ β = 1 - (β / (3 * γ)) * ((1 + ν) / (1 - ν)) := by
  have hc := boundaryShear_base_nonneg h
  have hβ := h.2.2.2.1
  rw [polyBoundaryShear_def]
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · rw [← hc0, Real.zero_rpow (one_div_ne_zero hβ), Real.zero_rpow hβ]
  · rw [← Real.rpow_mul hcpos.le, one_div_mul_cancel hβ, Real.rpow_one]

/-- Under `polyAdmissible ν γ β`, the boundary shear satisfies `0 ≤ y_b < 1`. -/
theorem polyBoundaryShear_mem_Ico {ν γ β : ℝ} (h : polyAdmissible ν γ β) :
    polyBoundaryShear ν γ β ∈ Set.Ico 0 1 := by
  have hc := boundaryShear_base_nonneg h
  have h1ν : 0 < 1 + ν := by linarith [h.1]
  have h1mν : 0 < 1 - ν := by linarith [h.2.1]
  have hγ : 0 < γ := h.2.2.1
  rw [polyBoundaryShear_def]
  refine ⟨Real.rpow_nonneg hc _, ?_⟩
  rcases lt_or_gt_of_ne h.2.2.2.1 with hβneg | hβpos
  · have hneg : (β / (3 * γ)) * ((1 + ν) / (1 - ν)) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hβneg (by positivity)) (div_pos h1ν h1mν)
    have hgt : 1 < 1 - (β / (3 * γ)) * ((1 + ν) / (1 - ν)) := by linarith
    rw [show (1 / β : ℝ) = -(-(1 / β)) by ring, Real.rpow_neg hc]
    exact inv_lt_one_of_one_lt₀
      (Real.one_lt_rpow hgt (neg_pos.mpr (div_neg_of_pos_of_neg one_pos hβneg)))
  · have hpos : 0 < (β / (3 * γ)) * ((1 + ν) / (1 - ν)) :=
      mul_pos (div_pos hβpos (by positivity)) (div_pos h1ν h1mν)
    exact Real.rpow_lt_one hc (by linarith) (div_pos one_pos hβpos)

/-- Under `polyAdmissible ν γ β`, `y_b = 0` iff `β = 3 * ((1 - ν) / (1 + ν)) * γ`. -/
theorem polyBoundaryShear_eq_zero_iff {ν γ β : ℝ} (h : polyAdmissible ν γ β) :
    polyBoundaryShear ν γ β = 0 ↔ β = 3 * ((1 - ν) / (1 + ν)) * γ := by
  have h1ν : (1 + ν) ≠ 0 := by linarith [h.1]
  have h1mν : (1 - ν) ≠ 0 := by linarith [h.2.1]
  have hγ := h.2.2.1.ne'; have hβ := h.2.2.2.1
  constructor
  · intro hz
    have hp := polyBoundaryShear_rpow_eq h
    rw [hz, Real.zero_rpow hβ] at hp
    have heq : (β / (3 * γ)) * ((1 + ν) / (1 - ν)) = 1 := by linarith
    field_simp at heq ⊢; linarith
  · intro hβeq
    have hbase : 1 - (β / (3 * γ)) * ((1 + ν) / (1 - ν)) = 0 := by
      rw [hβeq]; field_simp; ring
    rw [polyBoundaryShear_def, hbase, Real.zero_rpow (one_div_ne_zero hβ)]

/-- CBS identity `\label{ybeq}`: `polyFRadShear ν β (polyBoundaryShear ν γ β) = -(3 * γ)⁻¹`. -/
theorem polyFRadShear_boundaryShear {ν γ β : ℝ} (h : polyAdmissible ν γ β) :
    polyFRadShear ν β (polyBoundaryShear ν γ β) = -(3 * γ)⁻¹ := by
  have h1ν : (1 + ν) ≠ 0 := by linarith [h.1]
  have h1mν : (1 - ν) ≠ 0 := by linarith [h.2.1]
  have hγ := h.2.2.1.ne'; have hβ := h.2.2.2.1
  rw [polyFRadShear_def, polyBoundaryShear_rpow_eq h]; field_simp; ring

private lemma pos_rpow_add_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]

private lemma pos_mul_rpow_eq {x b c : ℝ} (hx : 0 < x) (h : 1 + b = c) : x * x ^ b = x ^ c := by
  calc x * x ^ b = x ^ (1 : ℝ) * x ^ b := by rw [Real.rpow_one]
    _ = x ^ c := pos_rpow_add_eq hx h

private lemma hasDerivAt_polyShear {ν β y : ℝ} (hβ : β ≠ 0) (hy : 0 < y) :
    HasDerivAt (polyShear ν β) (polyFRadShear ν β y / y ^ 2) y := by
  have hyne : y ≠ 0 := hy.ne'
  by_cases h1 : β = 1
  · subst h1
    have hfun : polyShear ν 1 = fun s ↦ ((1 - ν) / (1 + ν)) * (Real.log s + s⁻¹ - 1) := by
      ext s; simp [polyShear_def]
    rw [hfun]
    refine (((((Real.hasDerivAt_log hyne).fun_add (hasDerivAt_inv hyne)).sub_const 1)).const_mul
      ((1 - ν) / (1 + ν))).congr_deriv ?_
    rw [polyFRadShear_def, Real.rpow_one, div_one]; field_simp; ring
  · have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hfun : polyShear ν β = fun s ↦ ((1 - ν) / (1 + ν)) *
        (s ^ (β - 1) / (β * (β - 1)) + s⁻¹ / β - 1 / (β - 1)) := by
      ext s; simp [polyShear_def, h1]
    rw [hfun]
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl hyne) (p := β - 1)).div_const (β * (β - 1))
    have hinv := (hasDerivAt_inv hyne).div_const β
    refine (((hpow.fun_add hinv).sub_const _).const_mul ((1 - ν) / (1 + ν))).congr_deriv ?_
    have hsplit : y ^ 2 * y ^ (β - 1 - 1) = y ^ β := by
      calc y ^ 2 * y ^ (β - 1 - 1) = y ^ (2 : ℝ) * y ^ (β - 1 - 1) := by norm_cast
        _ = y ^ β := pos_rpow_add_eq hy (by ring)
    rw [polyFRadShear_def, ← hsplit]; field_simp; ring

private lemma contDiffOn_polyShear {ν β : ℝ} {n : ℕ∞ω} :
    ContDiffOn ℝ n (polyShear ν β) (Set.Ioi 0) := by
  by_cases h1 : β = 1
  · have hfun : polyShear ν β = fun s ↦ ((1 - ν) / (1 + ν)) * (Real.log s + s⁻¹ - 1) := by
      ext s; simp [polyShear_def, h1]
    rw [hfun]
    exact contDiffOn_const.mul (((contDiffOn_id.log fun _ hy ↦ ne_of_gt hy).add
      (contDiffOn_id.inv fun _ hy ↦ ne_of_gt hy)).sub contDiffOn_const)
  · have hfun : polyShear ν β = fun s ↦ ((1 - ν) / (1 + ν)) *
        (s ^ (β - 1) / (β * (β - 1)) + s⁻¹ / β - 1 / (β - 1)) := by
      ext s; simp [polyShear_def, h1]
    rw [hfun]
    exact contDiffOn_const.mul ((((contDiffOn_id.rpow_const_of_ne
      fun _ hy ↦ ne_of_gt hy).div_const _).add
      ((contDiffOn_id.inv fun _ hy ↦ ne_of_gt hy).div_const _)).sub contDiffOn_const)

end ShearAndBoundary

/-! ### 2. Auxiliary Functions `Q` and `B`, Stored Energy, and Pressures -/

section ConstitutiveFunctions

/-- Auxiliary shear function `Q(y)` from `\label{Q}` (`Polytropic_prestressed12.tex`, lines
1700–1703), taking `(1 - 2 * ν) / (1 + ν)` at `y = 1`. -/
def polyQ (ν γ β y : ℝ) : ℝ :=
  if y = 1 then (1 - 2 * ν) / (1 + ν)
  else if β = 1 then
    3 * (γ - 1) * (1 - ν) / (2 * (1 + ν)) * (y * Real.log y / (1 - y)) +
      3 * γ * (1 - ν) / (2 * (1 + ν)) - 1 / 2
  else
    3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)) * ((1 - y ^ β) / (1 - y)) +
      3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2

/-- Defining equation for `polyQ`. -/
theorem polyQ_def (ν γ β y : ℝ) :
    polyQ ν γ β y =
      if y = 1 then (1 - 2 * ν) / (1 + ν)
      else if β = 1 then
        3 * (γ - 1) * (1 - ν) / (2 * (1 + ν)) * (y * Real.log y / (1 - y)) +
          3 * γ * (1 - ν) / (2 * (1 + ν)) - 1 / 2
      else
        3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)) * ((1 - y ^ β) / (1 - y)) +
          3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2 := rfl

/-- Value of `polyQ` at `y = 1`. -/
@[simp, grind =]
theorem polyQ_one (ν γ β : ℝ) : polyQ ν γ β 1 = (1 - 2 * ν) / (1 + ν) := by simp [polyQ_def]

/-- When `β = γ` (`γ ≠ 0`, `1 + ν ≠ 0`), `polyQ` is identically `(1 - 2 * ν) / (1 + ν)`. -/
theorem polyQ_diag {ν γ : ℝ} (hν : 1 + ν ≠ 0) (hγ : γ ≠ 0) (y : ℝ) :
    polyQ ν γ γ y = (1 - 2 * ν) / (1 + ν) := by
  rw [polyQ_def]
  by_cases hy : y = 1
  · simp [hy]
  · rw [ite_eq_right hy]
    by_cases h1 : γ = 1
    · rw [ite_eq_left h1, h1]; field_simp; ring
    · rw [ite_eq_right h1]; have hm : γ - 1 ≠ 0 := sub_ne_zero.mpr h1; field_simp; ring

/-- Auxiliary function `B(y)` from `\label{abpol}` (`Polytropic_prestressed12.tex`, line 1711). -/
def polyB (β y : ℝ) : ℝ :=
  if β = 1 then y * (y - Real.log y - 1)
  else (y + (β - 1) * y ^ (1 + β) - β * y ^ β) / (β * (β - 1))

/-- Defining equation for `polyB`. -/
theorem polyB_def (β y : ℝ) :
    polyB β y = if β = 1 then y * (y - Real.log y - 1)
      else (y + (β - 1) * y ^ (1 + β) - β * y ^ β) / (β * (β - 1)) := rfl

/-- Vanishing `B(1) = 0` (`\label{B}` / Proposition `\ref{BEpro}`). -/
@[simp, grind =]
theorem polyB_one (β : ℝ) : polyB β 1 = 0 := by by_cases h1 : β = 1 <;> simp [polyB_def, h1]

/-- Polytropic radial pressure `\widehat{p}_\mathrm{rad}` from `\label{pradptan}` (line 1696). -/
def polyPRad (κ ν γ β δ η : ℝ) : ℝ :=
  κ * (3 * (1 - ν) / (β * (1 + ν)) * ((δ / η) ^ β - polyBoundaryShear ν γ β ^ β) * η ^ γ -
    1 / γ)

/-- Defining equation for `polyPRad`. -/
theorem polyPRad_def (κ ν γ β δ η : ℝ) :
    polyPRad κ ν γ β δ η = κ * (3 * (1 - ν) / (β * (1 + ν)) *
      ((δ / η) ^ β - polyBoundaryShear ν γ β ^ β) * η ^ γ - 1 / γ) := rfl

/-- Polytropic tangential pressure `\widehat{p}_\mathrm{tan}` from `\label{pradptan}`
(line 1697). -/
def polyPTan (κ ν γ β δ η : ℝ) : ℝ :=
  polyPRad κ ν γ β δ η + κ * (3 * (1 - δ / η) * polyQ ν γ β (δ / η) * η ^ γ)

/-- Defining equation for `polyPTan`. -/
theorem polyPTan_def (κ ν γ β δ η : ℝ) :
    polyPTan κ ν γ β δ η =
      polyPRad κ ν γ β δ η + κ * (3 * (1 - δ / η) * polyQ ν γ β (δ / η) * η ^ γ) := rfl

/-- Expression for `polyPRad` in terms of `polyFRadShear` (`\eqref{scaleinvconsteq2}`). -/
theorem polyPRad_eq_shear {κ ν γ β : ℝ} (h : polyAdmissible ν γ β) (δ η : ℝ) :
    polyPRad κ ν γ β δ η =
      κ * (3 * polyFRadShear ν β (δ / η) * η ^ γ + (η ^ γ - 1) / γ) := by
  have h1ν : (1 + ν) ≠ 0 := by linarith [h.1]
  have h1mν : (1 - ν) ≠ 0 := by linarith [h.2.1]
  have hγ := h.2.2.1.ne'; have hβ := h.2.2.2.1
  rw [polyPRad_def, polyFRadShear_def, polyBoundaryShear_rpow_eq h]; field_simp; ring

/-- Stress difference `\widehat{p}_\mathrm{tan} - \widehat{p}_\mathrm{rad}`. -/
theorem polyPTan_sub_polyPRad (κ ν γ β δ η : ℝ) :
    polyPTan κ ν γ β δ η - polyPRad κ ν γ β δ η =
      3 * κ * (1 - δ / η) * polyQ ν γ β (δ / η) * η ^ γ := by rw [polyPTan_def]; ring

/-- Baker–Ericksen quotient `(\widehat{p}_\mathrm{tan} - \widehat{p}_\mathrm{rad}) / (η - δ)` for
`η > 0` and `η ≠ δ`. -/
theorem polyPTan_sub_polyPRad_div {κ ν γ β δ η : ℝ} (hη : 0 < η) (hne : η ≠ δ) :
    (polyPTan κ ν γ β δ η - polyPRad κ ν γ β δ η) / (η - δ) =
      3 * κ * polyQ ν γ β (δ / η) * η ^ (γ - 1) := by
  rw [polyPTan_sub_polyPRad, ← pos_mul_rpow_eq hη (show 1 + (γ - 1) = γ by ring)]
  have hsub : η - δ ≠ 0 := sub_ne_zero.mpr hne; have hηne : η ≠ 0 := hη.ne'
  field_simp

/-- Polytropic stored energy `\widehat{w}` from `\eqref{scaleinvariantw}` (lines 1531–1535). -/
def polyStoredEnergy (κ ν γ β δ η : ℝ) : ℝ :=
  if γ = 1 then
    κ * (3 * polyShear ν β (δ / η) - (δ / η)⁻¹ - Real.log (δ / η) + Real.log δ + δ⁻¹)
  else
    κ * (η ^ (γ - 1) * (3 * polyShear ν β (δ / η) - γ⁻¹ * (δ / η)⁻¹ + (γ - 1)⁻¹) +
      δ⁻¹ / γ - (γ - 1)⁻¹)

/-- Defining equation for `polyStoredEnergy`. -/
theorem polyStoredEnergy_def (κ ν γ β δ η : ℝ) :
    polyStoredEnergy κ ν γ β δ η =
      if γ = 1 then
        κ * (3 * polyShear ν β (δ / η) - (δ / η)⁻¹ - Real.log (δ / η) + Real.log δ + δ⁻¹)
      else
        κ * (η ^ (γ - 1) * (3 * polyShear ν β (δ / η) - γ⁻¹ * (δ / η)⁻¹ + (γ - 1)⁻¹) +
          δ⁻¹ / γ - (γ - 1)⁻¹) := rfl

/-- Row 1 of Table `\ref{wpoly}` (`γ ≠ 1`, `β ≠ 1`). -/
theorem polyStoredEnergy_eq_table_1 {κ ν γ β δ η : ℝ} (hγ : γ ≠ 1) (hβ : β ≠ 1) :
    polyStoredEnergy κ ν γ β δ η =
      κ * (η ^ (γ - 1) * (3 * (1 - ν) / (β * (β - 1) * (1 + ν)) * (δ / η) ^ (β - 1) +
          (3 * (1 - ν) / (β * (1 + ν)) - 1 / γ) * (δ / η)⁻¹ +
          1 / (γ - 1) - 3 * (1 - ν) / ((β - 1) * (1 + ν))) + δ⁻¹ / γ - 1 / (γ - 1)) := by
  rw [polyStoredEnergy_def, ite_eq_right hγ, polyShear_def, ite_eq_right hβ]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Row 2 of Table `\ref{wpoly}` (`γ = 1`, `β ≠ 1`). -/
theorem polyStoredEnergy_eq_table_2 {κ ν β δ η : ℝ} (hβ : β ≠ 1) :
    polyStoredEnergy κ ν 1 β δ η =
      κ * (3 * (1 - ν) / (β * (β - 1) * (1 + ν)) * (δ / η) ^ (β - 1) +
        (3 * (1 - ν) / (β * (1 + ν)) - 1) * (δ / η)⁻¹ -
        3 * (1 - ν) / ((1 + ν) * (β - 1)) - Real.log (δ / η) + δ⁻¹ + Real.log δ) := by
  rw [polyStoredEnergy_def, ite_eq_left rfl, polyShear_def, ite_eq_right hβ]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Row 3 of Table `\ref{wpoly}` (`γ ≠ 1`, `β = 1`). -/
theorem polyStoredEnergy_eq_table_3 {κ ν γ δ η : ℝ} (hγ : γ ≠ 1) :
    polyStoredEnergy κ ν γ 1 δ η =
      κ * (η ^ (γ - 1) * ((3 * (1 - ν) / (1 + ν) - 1 / γ) * (δ / η)⁻¹ +
          3 * (1 - ν) / (1 + ν) * (Real.log (δ / η) - 1) + 1 / (γ - 1)) +
        δ⁻¹ / γ - 1 / (γ - 1)) := by
  rw [polyStoredEnergy_def, ite_eq_right hγ, polyShear_def, ite_eq_left rfl]
  simp only [div_eq_mul_inv]; ring

/-- Row 4 of Table `\ref{wpoly}` (`γ = 1`, `β = 1`, `1 + ν ≠ 0`). -/
theorem polyStoredEnergy_eq_table_4 {κ ν δ η : ℝ} (hν : 1 + ν ≠ 0) :
    polyStoredEnergy κ ν 1 1 δ η =
      κ * (2 * (1 - 2 * ν) / (1 + ν) * ((δ / η)⁻¹ + Real.log (δ / η)) -
        3 * (1 - ν) / (1 + ν) + δ⁻¹ + Real.log δ) := by
  rw [polyStoredEnergy_def, ite_eq_left rfl, polyShear_def, ite_eq_left rfl]; field_simp; ring

/-- Diagonal identity `polyStoredEnergy κ ν γ β δ δ = polytropicFluidStoredEnergy κ γ δ δ`. -/
theorem polyStoredEnergy_diag {κ ν γ β δ : ℝ} (hγ : γ ≠ 0) (hβ : β ≠ 0) (hδ : 0 < δ) :
    polyStoredEnergy κ ν γ β δ δ = polytropicFluidStoredEnergy κ γ δ δ := by
  rw [polyStoredEnergy_def, polytropicFluidStoredEnergy_def, div_self hδ.ne', polyShear_one ν hβ]
  by_cases h1 : γ = 1
  · subst h1; rw [ite_eq_left (rfl : (1 : ℝ) = 1), ite_eq_left (rfl : (1 : ℝ) = 1)]
    simp only [mul_zero, inv_one, Real.log_one]; ring
  · have hm : γ - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [ite_eq_right h1, ite_eq_right h1]; field_simp; ring

/-- Dimensionless gravitational-elastic parameter `θ` from `\label{deftheta}` (line 1856). -/
def polyTheta (G K κ ν : ℝ) : ℝ := 4 * Real.pi * G * K ^ 2 / (9 * κ) * ((1 + ν) / (1 - ν))

/-- Defining equation for `polyTheta`. -/
theorem polyTheta_def (G K κ ν : ℝ) :
    polyTheta G K κ ν = 4 * Real.pi * G * K ^ 2 / (9 * κ) * ((1 + ν) / (1 - ν)) := rfl

/-- Shifted radial pressure `F_rad = κ / γ + \widehat{p}_\mathrm{rad}`. -/
def polyFRad (κ ν γ β δ η : ℝ) : ℝ := κ / γ + polyPRad κ ν γ β δ η

/-- Defining equation for `polyFRad`. -/
theorem polyFRad_def (κ ν γ β δ η : ℝ) :
    polyFRad κ ν γ β δ η = κ / γ + polyPRad κ ν γ β δ η := rfl

/-- Factored expression for `polyFRad` matching `\label{pressures}`. -/
theorem polyFRad_eq (κ ν γ β δ η : ℝ) :
    polyFRad κ ν γ β δ η = 3 * κ * ((1 - ν) / (1 + ν)) *
      (((δ / η) ^ β - polyBoundaryShear ν γ β ^ β) / β) * η ^ γ := by
  rw [polyFRad_def, polyPRad_def]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Shifted tangential pressure `F_tan = κ / γ + \widehat{p}_\mathrm{tan}`. -/
def polyFTan (κ ν γ β δ η : ℝ) : ℝ := κ / γ + polyPTan κ ν γ β δ η

/-- Defining equation for `polyFTan`. -/
theorem polyFTan_def (κ ν γ β δ η : ℝ) :
    polyFTan κ ν γ β δ η = κ / γ + polyPTan κ ν γ β δ η := rfl

/-- Factored expression for `polyFTan` matching `\label{pressures}`. -/
theorem polyFTan_eq {κ ν : ℝ} (hν1 : 1 + ν ≠ 0) (hν2 : 1 - ν ≠ 0) (γ β δ η : ℝ) :
    polyFTan κ ν γ β δ η = 3 * κ * ((1 - ν) / (1 + ν)) *
      (((δ / η) ^ β - polyBoundaryShear ν γ β ^ β) / β +
        ((1 + ν) / (1 - ν)) * (1 - δ / η) * polyQ ν γ β (δ / η)) * η ^ γ := by
  rw [polyFTan_def, polyPTan_def, polyPRad_def]; field_simp; ring

end ConstitutiveFunctions

/-! ### 3. Integral Representation and Smoothness -/

section Smoothness

private lemma one_add_t_mul_sub_one_pos {y t : ℝ} (hy : 0 < y) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + t * (y - 1) := by
  rw [show 1 + t * (y - 1) = (1 - t) + t * y by ring]
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · linarith
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos htpos hy)

private lemma rpow_sub_one_div_sub_one_eq_integral {β y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) :
    (y ^ β - 1) / (y - 1) = ∫ t in (0 : ℝ)..1, β * (1 + t * (y - 1)) ^ (β - 1) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 + s * (y - 1)) ^ β)
        (β * (1 + t * (y - 1)) ^ (β - 1) * (y - 1)) t := fun t ht ↦
    ((((hasDerivAt_id' t).mul_const (y - 1)).const_add 1).rpow_const
      (Or.inl (one_add_t_mul_sub_one_pos hy
        (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).ne')).congr_deriv (by ring)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ β * (1 + t * (y - 1)) ^ (β - 1) * (y - 1)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    refine (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.add
      (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ Or.inl (one_add_t_mul_sub_one_pos hy ht).ne')).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [one_mul, add_sub_cancel, zero_mul, add_zero, Real.one_rpow] at hftc
  rw [intervalIntegral.integral_mul_const] at hftc
  exact (div_eq_iff (sub_ne_zero.mpr hy1)).mpr hftc.symm

private lemma log_div_sub_one_eq_integral {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) :
    Real.log y / (y - 1) = ∫ t in (0 : ℝ)..1, (1 + t * (y - 1))⁻¹ := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.log (1 + s * (y - 1)))
        ((1 + t * (y - 1))⁻¹ * (y - 1)) t := fun t ht ↦
    ((((hasDerivAt_id' t).mul_const (y - 1)).const_add 1).log
      (one_add_t_mul_sub_one_pos hy
        (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).ne').congr_deriv (by ring)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (1 + t * (y - 1))⁻¹ * (y - 1)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    refine (ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ (one_add_t_mul_sub_one_pos hy ht).ne').mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [one_mul, add_sub_cancel, zero_mul, add_zero, Real.log_one, sub_zero] at hftc
  rw [intervalIntegral.integral_mul_const] at hftc
  exact (div_eq_iff (sub_ne_zero.mpr hy1)).mpr hftc.symm

private lemma polyQ_eq_integral {ν γ β y : ℝ} (hν : 1 + ν ≠ 0) (hβ : β ≠ 0) (hy : 0 < y) :
    polyQ ν γ β y =
      if β = 1 then
        -(3 * (γ - 1) * (1 - ν) / (2 * (1 + ν))) *
            (y * ∫ t in (0 : ℝ)..1, (1 + t * (y - 1))⁻¹) +
          3 * γ * (1 - ν) / (2 * (1 + ν)) - 1 / 2
      else
        3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)) *
            (∫ t in (0 : ℝ)..1, β * (1 + t * (y - 1)) ^ (β - 1)) +
          3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2 := by
  by_cases hy1 : y = 1
  · subst hy1; rw [polyQ_one]
    by_cases h1 : β = 1
    · rw [ite_eq_left h1]
      simp only [sub_self, mul_zero, add_zero, inv_one, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, one_mul]
      field_simp; ring
    · rw [ite_eq_right h1]
      simp only [sub_self, mul_zero, add_zero, Real.one_rpow, mul_one,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
      field_simp; ring
  · rw [polyQ_def, ite_eq_right hy1]
    have hsub : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
    by_cases h1 : β = 1
    · rw [ite_eq_left h1, ite_eq_left h1,
        show y * Real.log y / (1 - y) = -(y * (Real.log y / (y - 1))) by field_simp; ring,
        log_div_sub_one_eq_integral hy hy1]
      ring
    · rw [ite_eq_right h1, ite_eq_right h1,
        show (1 - y ^ β) / (1 - y) = (y ^ β - 1) / (y - 1) by field_simp; ring,
        rpow_sub_one_div_sub_one_eq_integral hy hy1]

private lemma contDiffOn_unitInterval_integral {G : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} {n : ℕ∞}
    (hW : IsOpen W) (hG : ContDiffOn ℝ n G W)
    (hmem : ∀ y ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, (y, t) ∈ W) :
    ContDiffOn ℝ n (fun y ↦ ∫ t in (0 : ℝ)..1, G (y, t)) (Set.Ioi 0) :=
  (TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_const (1 : ℝ))
    continuous_subtype_val hW hG fun y hy (t : I) ↦ hmem y hy t.1 t.2).congr fun y _ ↦ by
      simp [TauCeti.intervalIntegral_eq_integral_unitInterval]
      rfl

/-- `polyQ ν γ β` is `C²` on `(0, ∞)` whenever `1 + ν ≠ 0` and `β ≠ 0`. -/
theorem contDiffOn_polyQ {ν γ β : ℝ} (hν : 1 + ν ≠ 0) (hβ : β ≠ 0) :
    ContDiffOn ℝ 2 (polyQ ν γ β) (Set.Ioi 0) := by
  let W : Set (ℝ × ℝ) := { p | 0 < 1 + p.2 * (p.1 - 1) }
  have hlin : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ 1 + p.2 * (p.1 - 1)) := by fun_prop
  have hW : IsOpen W := isOpen_lt continuous_const hlin.continuous
  have hmem : ∀ y ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, (y, t) ∈ W :=
    fun _ hy _ ht ↦ one_add_t_mul_sub_one_pos hy ht
  by_cases h1 : β = 1
  · have hint := contDiffOn_unitInterval_integral hW
      (hlin.contDiffOn.inv fun _ hp ↦ ne_of_gt hp) hmem
    have hfun : ContDiffOn ℝ 2 (fun y : ℝ ↦
        -(3 * (γ - 1) * (1 - ν) / (2 * (1 + ν))) *
          (y * ∫ t in (0 : ℝ)..1, (1 + t * (y - 1))⁻¹) +
          3 * γ * (1 - ν) / (2 * (1 + ν)) - 1 / 2) (Set.Ioi 0) :=
      ((contDiffOn_const.mul (contDiffOn_id.mul hint)).add contDiffOn_const).sub contDiffOn_const
    exact hfun.congr fun y hy ↦ by rw [polyQ_eq_integral hν hβ hy, ite_eq_left h1]
  · have hG : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ β * (1 + p.2 * (p.1 - 1)) ^ (β - 1)) W :=
      contDiffOn_const.mul (hlin.contDiffOn.rpow_const_of_ne fun _ hp ↦ ne_of_gt hp)
    have hint := contDiffOn_unitInterval_integral hW hG hmem
    have hfun : ContDiffOn ℝ 2 (fun y : ℝ ↦
        3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)) *
          (∫ t in (0 : ℝ)..1, β * (1 + t * (y - 1)) ^ (β - 1)) +
          3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2) (Set.Ioi 0) :=
      ((contDiffOn_const.mul hint).add contDiffOn_const).sub contDiffOn_const
    exact hfun.congr fun y hy ↦ by rw [polyQ_eq_integral hν hβ hy, ite_eq_right h1]

private lemma contDiffOn_div_pos {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ p.1 / p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  contDiffOn_fst.div contDiffOn_snd fun _ hp ↦ hp.2.ne'

/-- `polyPRad κ ν γ β` is `C²` on `(0, ∞)²`. -/
theorem contDiffOn_polyPRad (κ ν γ β : ℝ) :
    ContDiffOn ℝ 2 (Function.uncurry (polyPRad κ ν γ β)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hrpow : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ β) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    contDiffOn_div_pos.rpow_const_of_ne fun _ hp ↦ (div_pos hp.1 hp.2).ne'
  have heta : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.2 ^ γ) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    contDiffOn_snd.rpow_const_of_ne fun _ hp ↦ hp.2.ne'
  exact (contDiffOn_const.mul
    (((contDiffOn_const.mul (hrpow.sub contDiffOn_const)).mul heta).sub contDiffOn_const)).congr
    fun _ _ ↦ rfl

/-- `polyPTan κ ν γ β` is `C²` on `(0, ∞)²` whenever `1 + ν ≠ 0` and `β ≠ 0`. -/
theorem contDiffOn_polyPTan {κ ν γ β : ℝ} (hν : 1 + ν ≠ 0) (hβ : β ≠ 0) :
    ContDiffOn ℝ 2 (Function.uncurry (polyPTan κ ν γ β)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hQ : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ polyQ ν γ β (p.1 / p.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (contDiffOn_polyQ hν hβ).comp contDiffOn_div_pos fun _ hp ↦ div_pos hp.1 hp.2
  have heta : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.2 ^ γ) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    contDiffOn_snd.rpow_const_of_ne fun _ hp ↦ hp.2.ne'
  exact ((contDiffOn_polyPRad κ ν γ β).add (contDiffOn_const.mul
    (((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_div_pos)).mul hQ).mul heta))).congr
    fun _ _ ↦ rfl

/-- `polyStoredEnergy κ ν γ β` is `C³` on `(0, ∞)²`. -/
theorem contDiffOn_polyStoredEnergy (κ ν γ β : ℝ) :
    ContDiffOn ℝ 3 (Function.uncurry (polyStoredEnergy κ ν γ β)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hS := contDiffOn_polyShear (ν := ν) (β := β) (n := 3) |>.comp contDiffOn_div_pos
    fun _ hp ↦ div_pos hp.1 hp.2
  have hdiv_inv : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (p.1 / p.2)⁻¹) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    contDiffOn_div_pos.inv fun _ hp ↦ (div_pos hp.1 hp.2).ne'
  have hfst_inv : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.1⁻¹) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    contDiffOn_fst.inv fun _ hp ↦ hp.1.ne'
  by_cases hγ : γ = 1
  · have hfun : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦
        κ * (3 * polyShear ν β (p.1 / p.2) - (p.1 / p.2)⁻¹ - Real.log (p.1 / p.2) +
          Real.log p.1 + p.1⁻¹)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
      contDiffOn_const.mul (((((contDiffOn_const.mul hS).sub hdiv_inv).sub
        (contDiffOn_div_pos.log fun _ hp ↦ (div_pos hp.1 hp.2).ne')).add
        (contDiffOn_fst.log fun _ hp ↦ hp.1.ne')).add hfst_inv)
    exact hfun.congr fun _ _ ↦ by simp [Function.uncurry, polyStoredEnergy_def, hγ]
  · have heta : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.2 ^ (γ - 1)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
      contDiffOn_snd.rpow_const_of_ne fun _ hp ↦ hp.2.ne'
    have hfun : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦
        κ * (p.2 ^ (γ - 1) * (3 * polyShear ν β (p.1 / p.2) - γ⁻¹ * (p.1 / p.2)⁻¹ + (γ - 1)⁻¹) +
          p.1⁻¹ / γ - (γ - 1)⁻¹)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
      contDiffOn_const.mul (((heta.mul (((contDiffOn_const.mul hS).sub
        (contDiffOn_const.mul hdiv_inv)).add contDiffOn_const)).add
        (hfst_inv.div_const γ)).sub contDiffOn_const)
    exact hfun.congr fun _ _ ↦ by simp [Function.uncurry, polyStoredEnergy_def, hγ]

end Smoothness

/-! ### 4. Hyperelasticity, Elasticity, and Wave-Speed Derivatives -/

section HyperelasticAndElastic

private lemma polyQ_mul_one_sub {ν γ β y : ℝ} (hν : 1 + ν ≠ 0) (hβ : β ≠ 0) (hy : 0 < y) :
    (1 - y) * polyQ ν γ β y = (3 / 2) * (γ - 1) * y * polyShear ν β y -
      (3 / 2) * polyFRadShear ν β y + (1 / 2) * (y - 1) := by
  by_cases hy1 : y = 1
  · subst hy1; simp [polyShear_one ν hβ, polyFRadShear_one]
  · rw [polyQ_def, ite_eq_right hy1]
    have hsub : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
    by_cases h1 : β = 1
    · rw [ite_eq_left h1, polyShear_def, ite_eq_left h1, polyFRadShear_def, h1, Real.rpow_one]
      field_simp; ring
    · rw [ite_eq_right h1, polyShear_def, ite_eq_right h1, polyFRadShear_def]
      have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
      have hy_rpow : y * y ^ (β - 1) = y ^ β := pos_mul_rpow_eq hy (by ring)
      have hyne : y ≠ 0 := hy.ne'
      have h1' : y * ((1 - ν) / (1 + ν) * (y ^ (β - 1) / (β * (β - 1)) + y⁻¹ / β - 1 / (β - 1))) =
          (1 - ν) / (1 + ν) * (y ^ β / (β * (β - 1)) + 1 / β - y / (β - 1)) := by
        rw [mul_left_comm, mul_sub, mul_add, mul_div_assoc', hy_rpow,
          mul_div_assoc', mul_inv_cancel₀ hyne, mul_one_div]
      rw [mul_assoc ((3 / 2) * (γ - 1)), h1']
      field_simp; ring

private lemma hasDerivAt_polyStoredEnergy_delta {κ ν γ β δ η : ℝ}
    (h : polyAdmissible ν γ β) (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (fun s ↦ polyStoredEnergy κ ν γ β s η)
      (polyPRad κ ν γ β δ η / δ ^ 2) δ := by
  have hδne := hδ.ne'
  have hηne := hη.ne'
  have hy : 0 < δ / η := div_pos hδ hη
  have hlin : HasDerivAt (fun s : ℝ ↦ s / η) η⁻¹ δ := by
    simpa using (hasDerivAt_id' δ).div_const η
  have hS : HasDerivAt (fun s ↦ polyShear ν β (s / η))
      (polyFRadShear ν β (δ / η) / (δ / η) ^ 2 * η⁻¹) δ :=
    by simpa only [Function.comp_def] using (hasDerivAt_polyShear h.2.2.2.1 hy).comp δ hlin
  have hdiv_inv : HasDerivAt (fun s ↦ (s / η)⁻¹) (-(η / δ ^ 2)) δ :=
    (((hasDerivAt_inv hδne).const_mul η).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by field_simp)
  rw [polyPRad_eq_shear h]
  by_cases hγ : γ = 1
  · subst hγ
    have hlog_div : HasDerivAt (fun s ↦ Real.log (s / η)) ((δ / η)⁻¹ * η⁻¹) δ :=
      (hlin.log hy.ne').congr_deriv (by ring)
    have hraw := (((((hS.const_mul 3).fun_sub hdiv_inv).fun_sub hlog_div).fun_add
      (Real.hasDerivAt_log hδne)).fun_add (hasDerivAt_inv hδne)).const_mul κ
    refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [polyStoredEnergy_def])).congr_deriv ?_
    rw [Real.rpow_one, div_one]; field_simp; ring
  · have hinner := (((hS.const_mul 3).fun_sub (hdiv_inv.const_mul γ⁻¹)).add_const
      (γ - 1)⁻¹).const_mul (η ^ (γ - 1))
    have hraw := ((hinner.fun_add ((hasDerivAt_inv hδne).div_const γ)).sub_const
      (γ - 1)⁻¹).const_mul κ
    refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [polyStoredEnergy_def, hγ])).congr_deriv ?_
    rw [← pos_mul_rpow_eq hη (show 1 + (γ - 1) = γ by ring)]; field_simp; ring

private lemma hasDerivAt_polyStoredEnergy_eta {κ ν γ β δ η : ℝ}
    (hν : 1 + ν ≠ 0) (hγ0 : γ ≠ 0) (hβ : β ≠ 0) (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (polyStoredEnergy κ ν γ β δ)
      (2 * κ * (1 - δ / η) * polyQ ν γ β (δ / η) * η ^ (γ - 1) / δ) η := by
  have hδne := hδ.ne'
  have hηne := hη.ne'
  have hy : 0 < δ / η := div_pos hδ hη
  have hdiv : HasDerivAt (fun t ↦ δ / t) (-(δ / η ^ 2)) η := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hηne).const_mul δ
  have hS : HasDerivAt (fun t ↦ polyShear ν β (δ / t))
      (polyFRadShear ν β (δ / η) / (δ / η) ^ 2 * -(δ / η ^ 2)) η :=
    by simpa only [Function.comp_def] using (hasDerivAt_polyShear hβ hy).comp η hdiv
  have hdiv_inv : HasDerivAt (fun t ↦ (δ / t)⁻¹) δ⁻¹ η :=
    (by simpa using (hasDerivAt_id' η).div_const δ :
      HasDerivAt (fun t ↦ t / δ) δ⁻¹ η).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ inv_div δ t)
  have hQeq := polyQ_mul_one_sub (γ := γ) hν hβ hy
  by_cases hγ : γ = 1
  · subst hγ
    have hlog : HasDerivAt (fun t ↦ Real.log (δ / t)) ((δ / η)⁻¹ * -(δ / η ^ 2)) η :=
      (hdiv.log hy.ne').congr_deriv (by ring)
    have hraw := (((((hS.const_mul 3).fun_sub hdiv_inv).fun_sub hlog).add_const
      (Real.log δ)).add_const δ⁻¹).const_mul κ
    refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp [polyStoredEnergy_def])).congr_deriv ?_
    simp only [sub_self, mul_zero] at hQeq
    simp only [sub_self, Real.rpow_zero, mul_one]
    rw [mul_assoc (2 * κ), hQeq]; field_simp; ring
  · have hu := ((hS.const_mul 3).fun_sub (hdiv_inv.const_mul γ⁻¹)).add_const (γ - 1)⁻¹
    have hpow := Real.hasDerivAt_rpow_const (Or.inl hηne) (p := γ - 1)
    have hraw := (((hpow.fun_mul hu).add_const (δ⁻¹ / γ)).sub_const (γ - 1)⁻¹).const_mul κ
    refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp [polyStoredEnergy_def, hγ])).congr_deriv ?_
    have hpow_mul : η * η ^ (γ - 1 - 1) = η ^ (γ - 1) := pos_mul_rpow_eq hη (by ring)
    rw [← hpow_mul, mul_assoc (2 * κ), hQeq]; field_simp; ring

/-- `polyStoredEnergy κ ν γ β` witnesses hyperelasticity of `(polyPRad κ ν γ β, polyPTan κ ν γ β)`
under `polyAdmissible ν γ β`. -/
theorem isHyperelasticWith_poly {κ ν γ β : ℝ} (h : polyAdmissible ν γ β) :
    IsHyperelasticWith (polyPRad κ ν γ β) (polyPTan κ ν γ β)
      (polyStoredEnergy κ ν γ β) := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have hβ := h.2.2.2.1
  refine ⟨contDiffOn_polyStoredEnergy κ ν γ β, ?_, fun δ hδ η hη ↦ ?_⟩
  · rw [polyStoredEnergy_def]
    by_cases hγ : γ = 1
    · simp [hγ, polyShear_one ν hβ]
    · simp only [hγ, div_one, Real.one_rpow, polyShear_one ν hβ, mul_zero,
        inv_one, mul_one, zero_sub, one_mul, ↓reduceIte]
      ring
  · have hd := partialDelta_eq_of_hasDerivAt (hasDerivAt_polyStoredEnergy_delta (κ := κ) h hδ hη)
    have he := partialEta_eq_of_hasDerivAt
      (hasDerivAt_polyStoredEnergy_eta (κ := κ) h1ν h.2.2.1.ne' hβ hδ hη)
    have hδne := hδ.ne'
    have hηne := hη.ne'
    have hpow := (pos_mul_rpow_eq hη (show 1 + (γ - 1) = γ by ring)).symm
    refine ⟨by rw [hd]; field_simp, ?_⟩
    rw [he, polyPTan_def, hpow]; field_simp

private lemma hasDerivAt_polyPRad_delta {κ ν γ β δ η : ℝ} (hβ : β ≠ 0) (hδ : 0 < δ)
    (hη : 0 < η) :
    HasDerivAt (fun s ↦ polyPRad κ ν γ β s η)
      (3 * κ * ((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1) * η ^ (γ - 1)) δ := by
  have hy : 0 < δ / η := div_pos hδ hη
  have hpow : HasDerivAt (fun s ↦ (s / η) ^ β) (β * (δ / η) ^ (β - 1) * η⁻¹) δ :=
    (((hasDerivAt_id δ).div_const η).rpow_const (Or.inl hy.ne')).congr_deriv (by simp; ring)
  have hder := ((((hpow.sub_const (polyBoundaryShear ν γ β ^ β)).const_mul
    (3 * (1 - ν) / (β * (1 + ν)))).mul_const (η ^ γ)).sub_const (1 / γ)).const_mul κ
  refine (hder.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [polyPRad_def])).congr_deriv ?_
  have hηne := hη.ne'
  rw [← pos_mul_rpow_eq hη (show 1 + (γ - 1) = γ by ring)]
  field_simp

/-- Wave-speed derivative `\widehat{a}(δ, η) = ∂_δ \widehat{p}_\mathrm{rad}(δ, η)` from
`\label{abpol}` (`Polytropic_prestressed12.tex`, line 1709). -/
theorem partialDelta_polyPRad {κ ν γ β δ η : ℝ} (hβ : β ≠ 0) (hδ : 0 < δ) (hη : 0 < η) :
    partialDelta (polyPRad κ ν γ β) δ η =
      3 * κ * ((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1) * η ^ (γ - 1) :=
  partialDelta_eq_of_hasDerivAt (hasDerivAt_polyPRad_delta hβ hδ hη)

/-- Strict hyperbolicity `0 < ∂_δ \widehat{p}_\mathrm{rad}(δ, η)` for `κ > 0`,
`polyAdmissible ν γ β`, `δ > 0`, `η > 0`. -/
theorem partialDelta_polyPRad_pos {κ ν γ β δ η : ℝ} (hκ : 0 < κ) (h : polyAdmissible ν γ β)
    (hδ : 0 < δ) (hη : 0 < η) :
    0 < partialDelta (polyPRad κ ν γ β) δ η := by
  rw [partialDelta_polyPRad h.2.2.2.1 hδ hη]
  have h1ν : 0 < 1 + ν := by linarith [h.1]
  have h1mν : 0 < 1 - ν := by linarith [h.2.1]
  exact mul_pos (mul_pos (mul_pos (by positivity) (div_pos h1mν h1ν))
    (Real.rpow_pos_of_pos (div_pos hδ hη) _)) (Real.rpow_pos_of_pos hη _)

private lemma hasDerivAt_polyPRad_eta_diag {κ ν γ β δ : ℝ} (h : polyAdmissible ν γ β)
    (hδ : 0 < δ) :
    HasDerivAt (polyPRad κ ν γ β δ) (-(2 * κ * (1 - 2 * ν) / (1 + ν)) * δ ^ (γ - 1)) δ := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have h1mν : 1 - ν ≠ 0 := by linarith [h.2.1]
  have hγ := h.2.2.1.ne'
  have hβ := h.2.2.2.1
  have hδne := hδ.ne'
  have hy : HasDerivAt (fun t ↦ δ / t) (-(δ / δ ^ 2)) δ := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hδne).const_mul δ
  have hpow1 := hy.rpow_const (Or.inl (div_pos hδ hδ).ne') (p := β)
  have hpow2 := Real.hasDerivAt_rpow_const (Or.inl hδne) (p := γ)
  have hder := ((((hpow1.sub_const (polyBoundaryShear ν γ β ^ β)).fun_mul hpow2).const_mul
    (3 * (1 - ν) / (β * (1 + ν)))).sub_const (1 / γ)).const_mul κ
  refine (hder.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp [polyPRad_def, mul_assoc])).congr_deriv ?_
  rw [div_self hδne, Real.one_rpow, polyBoundaryShear_rpow_eq h, Real.one_rpow,
    ← pos_mul_rpow_eq hδ (show 1 + (γ - 1) = γ by ring)]
  field_simp; ring

private lemma hasDerivAt_polyPTan_eta_diag {κ ν γ β δ : ℝ} (h : polyAdmissible ν γ β)
    (hδ : 0 < δ) :
    HasDerivAt (polyPTan κ ν γ β δ) (κ * ((1 - 2 * ν) / (1 + ν)) * δ ^ (γ - 1)) δ := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have hβ := h.2.2.2.1
  have hδne := hδ.ne'
  have hQdiff : DifferentiableAt ℝ (polyQ ν γ β) (δ / δ) := by
    rw [div_self hδne]
    exact ((contDiffOn_polyQ h1ν hβ).differentiableOn (by norm_num) 1 zero_lt_one).differentiableAt
      (isOpen_Ioi.mem_nhds zero_lt_one)
  have hy : HasDerivAt (fun t ↦ δ / t) (-(δ / δ ^ 2)) δ := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hδne).const_mul δ
  have hQcomp : DifferentiableAt ℝ (fun t ↦ polyQ ν γ β (δ / t)) δ :=
    hQdiff.comp δ hy.differentiableAt
  have hright := hQcomp.fun_mul (Real.hasDerivAt_rpow_const (Or.inl hδne) (p := γ)).differentiableAt
  have hraw := ((hy.const_sub 1).fun_mul hright.hasDerivAt).const_mul 3 |>.const_mul κ
  have hterm : HasDerivAt (fun t ↦ κ * (3 * (1 - δ / t) * polyQ ν γ β (δ / t) * t ^ γ))
      (κ * (3 * (δ / δ ^ 2 * (polyQ ν γ β (δ / δ) * δ ^ γ) +
        (1 - δ / δ) * deriv (fun t ↦ polyQ ν γ β (δ / t) * t ^ γ) δ))) δ :=
    (hraw.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only; ring)).congr_deriv (by simp)
  refine ((hasDerivAt_polyPRad_eta_diag (κ := κ) h hδ).fun_add hterm).congr_deriv ?_
  rw [div_self hδne, sub_self, zero_mul, add_zero, polyQ_one,
    ← pos_mul_rpow_eq hδ (show 1 + (γ - 1) = γ by ring)]
  field_simp; ring

private lemma partialDelta_polyPTan_one {κ ν γ β : ℝ} (h : polyAdmissible ν γ β) :
    partialDelta (polyPTan κ ν γ β) 1 1 = 3 * κ * ν / (1 + ν) := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have hβ := h.2.2.2.1
  have hQdiff : DifferentiableAt ℝ (polyQ ν γ β) 1 :=
    ((contDiffOn_polyQ h1ν hβ).differentiableOn (by norm_num) 1 zero_lt_one).differentiableAt
      (isOpen_Ioi.mem_nhds zero_lt_one)
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s / 1) (-1) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).const_sub 1
  have hright : DifferentiableAt ℝ (fun s : ℝ ↦ polyQ ν γ β (s / 1) * (1 : ℝ) ^ γ) 1 := by
    simpa using hQdiff
  have hterm : HasDerivAt (fun s ↦ κ * (3 * (1 - s / 1) * polyQ ν γ β (s / 1) * (1 : ℝ) ^ γ))
      (κ * (3 * ((-1) * (polyQ ν γ β (1 / 1) * (1 : ℝ) ^ γ) +
        (1 - 1 / 1) * deriv (fun s ↦ polyQ ν γ β (s / 1) * (1 : ℝ) ^ γ) 1))) 1 :=
    (((hsub.fun_mul hright.hasDerivAt).const_mul 3).const_mul κ).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring)
  have hsum := (hasDerivAt_polyPRad_delta (κ := κ) (γ := γ) (ν := ν) hβ zero_lt_one
    zero_lt_one).fun_add hterm
  rw [partialDelta_eq_of_hasDerivAt hsum]
  simp only [div_one, Real.one_rpow, sub_self, zero_mul, add_zero, polyQ_one, mul_one,
    neg_mul, one_mul]
  field_simp; ring

/-- `(polyPRad κ ν γ β, polyPTan κ ν γ β)` satisfies `IsElasticConstitutive κ ν` for all
`κ > 0` and `polyAdmissible ν γ β` (Definition `\ref{polytropicdef}`). -/
theorem isElasticConstitutive_poly {κ ν γ β : ℝ} (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    IsElasticConstitutive κ ν (polyPRad κ ν γ β) (polyPTan κ ν γ β) := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have h1mν : 1 - ν ≠ 0 := by linarith [h.2.1]
  have hκne := hκ.ne'
  have hγ := h.2.2.1.ne'
  have hβ := h.2.2.2.1
  have hdiag : ∀ δ : ℝ, polyPRad κ ν γ β δ δ = polyPTan κ ν γ β δ δ := fun δ ↦ by
    by_cases hδ : δ = 0
    · subst hδ; simp [polyPTan_def, Real.zero_rpow hγ]
    · simp [polyPTan_def, div_self hδ]
  refine ⟨hκ, h.1, h.2.1, contDiffOn_polyPRad κ ν γ β, contDiffOn_polyPTan h1ν hβ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    refine ⟨hdiag δ, ?_⟩
    rw [partialEta_eq_of_hasDerivAt
      ((hasDerivAt_polyPRad_eta_diag (κ := κ) h hδ).fun_add
        ((hasDerivAt_polyPTan_eta_diag (κ := κ) h hδ).const_mul 2))]
    ring
  · rw [polyPRad_def, div_one, Real.one_rpow, polyBoundaryShear_rpow_eq h, Real.one_rpow]
    field_simp; ring
  · rw [← hdiag 1, polyPRad_def, div_one, Real.one_rpow, polyBoundaryShear_rpow_eq h,
      Real.one_rpow]
    field_simp; ring
  · rw [partialDelta_polyPRad hβ zero_lt_one zero_lt_one, div_one, Real.one_rpow,
      Real.one_rpow, mul_one]
    field_simp
  · rw [partialEta_eq_of_hasDerivAt (hasDerivAt_polyPRad_eta_diag (κ := κ) h zero_lt_one),
      Real.one_rpow, mul_one]
    field_simp
  · rw [partialDelta_polyPTan_one h]; field_simp
  · rw [partialEta_eq_of_hasDerivAt (hasDerivAt_polyPTan_eta_diag (κ := κ) h zero_lt_one),
      Real.one_rpow, mul_one]
    field_simp

end HyperelasticAndElastic

/-! ### 5. Positivity of `B`, Monotonicity of `Q`, and Proposition `\ref{BEpro}` -/

section BakerEricksenAndEnergy

private lemma hasDerivAt_polyB_div {β y : ℝ} (hβ : β ≠ 0) (hy : 0 < y) :
    HasDerivAt (fun s ↦ polyB β s / s) (y ^ (β - 2) * (y - 1)) y := by
  have hyne := hy.ne'
  by_cases h1 : β = 1
  · subst h1
    have hev : (fun s ↦ polyB 1 s / s) =ᶠ[𝓝 y] fun s ↦ s - Real.log s - 1 := by
      filter_upwards [Ioi_mem_nhds hy] with s hs
      rw [polyB_def, ite_eq_left rfl, mul_div_cancel_left₀ _ hs.ne']
    have hder := ((hasDerivAt_id' y).fun_sub (Real.hasDerivAt_log hyne)).sub_const 1
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [show y ^ (1 - 2 : ℝ) = y⁻¹ by norm_num [Real.rpow_neg_one]]; field_simp
  · have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hev : (fun s ↦ polyB β s / s) =ᶠ[𝓝 y]
        fun s ↦ (1 + (β - 1) * s ^ β - β * s ^ (β - 1)) / (β * (β - 1)) := by
      filter_upwards [Ioi_mem_nhds hy] with s hs
      have hsne := hs.ne'
      rw [polyB_def, ite_eq_right h1, ← pos_mul_rpow_eq hs rfl]
      nth_rw 2 [← pos_mul_rpow_eq hs (by ring : 1 + (β - 1) = β)]
      field_simp
    have hpow1 := (Real.hasDerivAt_rpow_const (Or.inl hyne) (p := β)).const_mul (β - 1)
    have hpow2 := (Real.hasDerivAt_rpow_const (Or.inl hyne) (p := β - 1)).const_mul β
    have hder := ((hpow1.const_add 1).fun_sub hpow2).div_const (β * (β - 1))
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [show β - 1 - 1 = β - 2 by ring, ← pos_mul_rpow_eq hy (by ring : 1 + (β - 2) = β - 1)]
    field_simp

/-- Positivity `B(y) > 0` for all `β ≠ 0` and `0 < y ≠ 1` (`\label{B}` / Proposition
`\ref{BEpro}`). -/
theorem polyB_pos {β y : ℝ} (hβ : β ≠ 0) (hy : 0 < y) (hy1 : y ≠ 1) : 0 < polyB β y := by
  let φ : ℝ → ℝ := fun s ↦ polyB β s / s
  have hcont : ContinuousOn φ (Set.Ioi 0) :=
    fun s hs ↦ (hasDerivAt_polyB_div hβ hs).continuousAt.continuousWithinAt
  have hφ1 : φ 1 = 0 := by simp [φ, polyB_one]
  have hpos_div : 0 < φ y := by
    rcases lt_or_gt_of_ne hy1 with hlt | hgt
    · have hanti : StrictAntiOn φ (Set.Ioc 0 1) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun s ↦ s ^ (β - 2) * (s - 1))
          (convex_Ioc 0 1) (hcont.mono Set.Ioc_subset_Ioi_self) ?_ ?_
        · intro s hs; rw [interior_Ioc] at hs; exact (hasDerivAt_polyB_div hβ hs.1).hasDerivWithinAt
        · intro s hs; rw [interior_Ioc] at hs
          exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hs.1 _) (sub_neg.mpr hs.2)
      rw [← hφ1]; exact hanti ⟨hy, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
    · have hmono : StrictMonoOn φ (Set.Ici 1) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s ↦ s ^ (β - 2) * (s - 1))
          (convex_Ici 1) (hcont.mono (Set.Ici_subset_Ioi.mpr zero_lt_one)) ?_ ?_
        · intro s hs; rw [interior_Ici] at hs
          exact (hasDerivAt_polyB_div hβ (lt_trans zero_lt_one hs)).hasDerivWithinAt
        · intro s hs; rw [interior_Ici] at hs
          exact mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hs) _) (sub_pos.mpr hs)
      rw [← hφ1]; exact hmono le_rfl hgt.le hgt
  simpa [φ, mul_div_cancel₀ _ hy.ne'] using mul_pos hy hpos_div

/-- Derivative formula for `Q(y)` (Proposition `\ref{BEpro}`, line 1765):
`Q'(y) = 3(β - γ)(1 - ν) / (2(1 - y)²(1 + ν)) * (B(y) / y)` for `0 < y, y ≠ 1`. -/
theorem hasDerivAt_polyQ {ν γ β y : ℝ} (hν : 1 + ν ≠ 0) (hβ : β ≠ 0)
    (hy : 0 < y) (hy1 : y ≠ 1) :
    HasDerivAt (polyQ ν γ β)
      (3 * (β - γ) * (1 - ν) / (2 * (1 - y) ^ 2 * (1 + ν)) * (polyB β y / y)) y := by
  have hyne := hy.ne'
  have hsub : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hmem : y ∈ Set.Ioi (0 : ℝ) \ {1} := ⟨hy, hy1⟩
  have hden := (hasDerivAt_id' y).const_sub (1 : ℝ)
  by_cases h1 : β = 1
  · subst h1
    have hev : polyQ ν γ 1 =ᶠ[𝓝 y] fun s ↦
        3 * (γ - 1) * (1 - ν) / (2 * (1 + ν)) * (s * Real.log s / (1 - s)) +
          3 * γ * (1 - ν) / (2 * (1 + ν)) - 1 / 2 := by
      filter_upwards [(isOpen_Ioi.sdiff isClosed_singleton).mem_nhds hmem] with s hs
      rw [polyQ_def, ite_eq_right (show s ≠ 1 from hs.2), ite_eq_left rfl]
    have hnum := (hasDerivAt_id' y).fun_mul (Real.hasDerivAt_log hyne)
    have hder := (((hnum.fun_div hden hsub).const_mul
      (3 * (γ - 1) * (1 - ν) / (2 * (1 + ν)))).add_const
      (3 * γ * (1 - ν) / (2 * (1 + ν)))).sub_const (1 / 2)
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [polyB_def, ite_eq_left rfl]; field_simp; ring
  · have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hev : polyQ ν γ β =ᶠ[𝓝 y] fun s ↦
        3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)) * ((1 - s ^ β) / (1 - s)) +
          3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2 := by
      filter_upwards [(isOpen_Ioi.sdiff isClosed_singleton).mem_nhds hmem] with s hs
      rw [polyQ_def, ite_eq_right (show s ≠ 1 from hs.2), ite_eq_right h1]
    have hnum := (Real.hasDerivAt_rpow_const (Or.inl hyne) (p := β)).const_sub 1
    have hder := (((hnum.fun_div hden hsub).const_mul
      (3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)))).add_const
      (3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)))).sub_const (1 / 2)
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    have hpow1 : y ^ (β - 1) = y ^ β * y⁻¹ := by
      have hmul : y ^ (β - 1) * y = y ^ β := by rw [mul_comm]; exact pos_mul_rpow_eq hy (by ring)
      rw [← hmul, mul_inv_cancel_right₀ hyne]
    have hpow2 : y ^ (1 + β) = y * y ^ β := (pos_mul_rpow_eq hy rfl).symm
    rw [polyB_def, ite_eq_right h1, hpow2, hpow1]; field_simp; ring

/-- Continuity limit `lim_{y → 1} Q(y) = (1 - 2 * ν) / (1 + ν)`. -/
theorem tendsto_polyQ_one {ν γ β : ℝ} (hν : 1 + ν ≠ 0) (hβ : β ≠ 0) :
    Tendsto (polyQ ν γ β) (𝓝 1) (𝓝 ((1 - 2 * ν) / (1 + ν))) := by
  have hc : ContinuousAt (polyQ ν γ β) 1 :=
    (contDiffOn_polyQ hν hβ).continuousOn.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
  simpa [polyQ_one] using hc.tendsto

private lemma polyQ_strictMonoOn_of_gt {ν γ β : ℝ} (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hβ0 : β ≠ 0) (hβγ : γ < β) :
    StrictMonoOn (polyQ ν γ β) (Set.Ioc 0 1) ∧ StrictMonoOn (polyQ ν γ β) (Set.Ici 1) := by
  have h1ν : 0 < 1 + ν := by linarith
  have h1mν : 0 < 1 - ν := by linarith
  have hcont := (contDiffOn_polyQ (γ := γ) h1ν.ne' hβ0).continuousOn
  let qp : ℝ → ℝ := fun s ↦ 3 * (β - γ) * (1 - ν) / (2 * (1 - s) ^ 2 * (1 + ν)) * (polyB β s / s)
  have hpos : ∀ s > 0, s ≠ 1 → 0 < qp s := fun s hs hs1 ↦
    mul_pos (div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hβγ)) h1mν) (mul_pos
      (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hs1)))) h1ν))
      (div_pos (polyB_pos hβ0 hs hs1) hs)
  refine ⟨strictMonoOn_of_hasDerivWithinAt_pos (f' := qp) (convex_Ioc 0 1)
      (hcont.mono Set.Ioc_subset_Ioi_self) (fun s hs ↦ ?_) (fun s hs ↦ ?_),
    strictMonoOn_of_hasDerivWithinAt_pos (f' := qp) (convex_Ici 1)
      (hcont.mono (Set.Ici_subset_Ioi.mpr zero_lt_one)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)⟩ <;>
    [ (rw [interior_Ioc] at hs; exact (hasDerivAt_polyQ h1ν.ne' hβ0 hs.1 hs.2.ne).hasDerivWithinAt);
      (rw [interior_Ioc] at hs; exact hpos s hs.1 hs.2.ne);
      (rw [interior_Ici] at hs
       exact (hasDerivAt_polyQ h1ν.ne' hβ0 (lt_trans zero_lt_one hs) hs.ne').hasDerivWithinAt);
      (rw [interior_Ici] at hs; exact hpos s (lt_trans zero_lt_one hs) hs.ne') ]

private lemma polyQ_strictAntiOn_of_lt {ν γ β : ℝ} (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hβ0 : β ≠ 0) (hβγ : β < γ) :
    StrictAntiOn (polyQ ν γ β) (Set.Ioc 0 1) ∧ StrictAntiOn (polyQ ν γ β) (Set.Ici 1) := by
  have h1ν : 0 < 1 + ν := by linarith
  have h1mν : 0 < 1 - ν := by linarith
  have hcont := (contDiffOn_polyQ (γ := γ) h1ν.ne' hβ0).continuousOn
  let qp : ℝ → ℝ := fun s ↦ 3 * (β - γ) * (1 - ν) / (2 * (1 - s) ^ 2 * (1 + ν)) * (polyB β s / s)
  have hneg : ∀ s > 0, s ≠ 1 → qp s < 0 := fun s hs hs1 ↦
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hβγ)) h1mν) (mul_pos
      (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hs1)))) h1ν))
      (div_pos (polyB_pos hβ0 hs hs1) hs)
  refine ⟨strictAntiOn_of_hasDerivWithinAt_neg (f' := qp) (convex_Ioc 0 1)
      (hcont.mono Set.Ioc_subset_Ioi_self) (fun s hs ↦ ?_) (fun s hs ↦ ?_),
    strictAntiOn_of_hasDerivWithinAt_neg (f' := qp) (convex_Ici 1)
      (hcont.mono (Set.Ici_subset_Ioi.mpr zero_lt_one)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)⟩ <;>
    [ (rw [interior_Ioc] at hs; exact (hasDerivAt_polyQ h1ν.ne' hβ0 hs.1 hs.2.ne).hasDerivWithinAt);
      (rw [interior_Ioc] at hs; exact hneg s hs.1 hs.2.ne);
      (rw [interior_Ici] at hs
       exact (hasDerivAt_polyQ h1ν.ne' hβ0 (lt_trans zero_lt_one hs) hs.ne').hasDerivWithinAt);
      (rw [interior_Ici] at hs; exact hneg s (lt_trans zero_lt_one hs) hs.ne') ]

private lemma tendsto_rpow_nhdsGT_zero_of_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_polyQ_nhdsGT_zero {ν γ β : ℝ} (hν : 1 + ν ≠ 0) (hβ : 0 < β) :
    Tendsto (polyQ ν γ β) (𝓝[>] 0) (𝓝 (3 * γ * (1 - ν) / (2 * β * (1 + ν)) - 1 / 2)) := by
  have hden : Tendsto (fun y : ℝ ↦ (1 : ℝ) - y) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
  by_cases h1 : β = 1
  · subst h1
    have hev : polyQ ν γ 1 =ᶠ[𝓝[>] 0] fun y ↦
        3 * (γ - 1) * (1 - ν) / (2 * (1 + ν)) * (Real.log y * y ^ (1 : ℝ) / (1 - y)) +
          3 * γ * (1 - ν) / (2 * (1 + ν)) - 1 / 2 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
      rw [polyQ_def, ite_eq_right hy.2.ne, ite_eq_left rfl, Real.rpow_one]; ring
    have hq := ((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).div hden one_ne_zero).const_mul
      (3 * (γ - 1) * (1 - ν) / (2 * (1 + ν)))
    simpa using ((hq.add_const _).sub_const _).congr' hev.symm
  · have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hβne := hβ.ne'
    have hev : polyQ ν γ β =ᶠ[𝓝[>] 0] fun y ↦
        3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)) * ((1 - y ^ β) / (1 - y)) +
          3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
      rw [polyQ_def, ite_eq_right hy.2.ne, ite_eq_right h1]
    have hq := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_rpow_nhdsGT_zero_of_pos hβ)).div hden one_ne_zero
    have hlim : 3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)) * ((1 - 0) / 1) +
        3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2 =
        3 * γ * (1 - ν) / (2 * β * (1 + ν)) - 1 / 2 := by field_simp; ring
    exact hlim ▸ (((hq.const_mul _).add_const _).sub_const _).congr' hev.symm

private lemma tendsto_polyQ_atTop_of_lt_one {ν γ β : ℝ} (hν : 1 + ν ≠ 0) (hβ0 : β ≠ 0)
    (hβ1 : β < 1) :
    Tendsto (polyQ ν γ β) atTop (𝓝 (3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2)) := by
  have hev : polyQ ν γ β =ᶠ[atTop] fun y ↦
      3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)) *
        ((y ^ (β - 1) - y⁻¹) / (1 - y⁻¹)) +
        3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2 := by
    filter_upwards [eventually_gt_atTop 1] with y hy
    rw [polyQ_def, ite_eq_right hy.ne', ite_eq_right hβ1.ne]
    have hsub : 1 - y ≠ 0 := sub_ne_zero.mpr hy.ne
    have hpow := pos_mul_rpow_eq (lt_trans zero_lt_one hy) (show 1 + (β - 1) = β by ring)
    field_simp; rw [hpow]; ring
  have h1 : Tendsto (fun y : ℝ ↦ y ^ (β - 1)) atTop (𝓝 0) := by
    simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)
  have h2 : Tendsto (fun y : ℝ ↦ (1 : ℝ) - y⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have hq := ((h1.sub tendsto_inv_atTop_zero).div h2 one_ne_zero).const_mul
    (3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)))
  simpa using ((hq.add_const _).sub_const _).congr' hev.symm

private lemma tendsto_polyQ_atBot_of_one_le_lt {ν γ β : ℝ} (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hβ1 : 1 ≤ β) (hβγ : β < γ) :
    Tendsto (polyQ ν γ β) atTop atBot := by
  have h1ν : 0 < 1 + ν := by linarith
  have h1mν : 0 < 1 - ν := by linarith
  have hden : Tendsto (fun y : ℝ ↦ ((1 : ℝ) - y⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).inv₀
      (by norm_num : (1 - (0 : ℝ)) ≠ 0))
  by_cases h1 : β = 1
  · subst h1
    have hev : polyQ ν γ 1 =ᶠ[atTop] fun y ↦
        -(3 * (γ - 1) * (1 - ν) / (2 * (1 + ν))) * (Real.log y * (1 - y⁻¹)⁻¹) +
          (3 * γ * (1 - ν) / (2 * (1 + ν)) - 1 / 2) := by
      filter_upwards [eventually_gt_atTop 1] with y hy
      rw [polyQ_def, ite_eq_right hy.ne', ite_eq_left rfl]
      have hy0 := (lt_trans zero_lt_one hy).ne'
      have hsub : 1 - y ≠ 0 := sub_ne_zero.mpr hy.ne
      field_simp; ring
    have hc : -(3 * (γ - 1) * (1 - ν) / (2 * (1 + ν))) < 0 :=
      neg_neg_of_pos (div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hβγ)) h1mν)
        (by positivity))
    have hq := ((tendsto_const_mul_atBot_of_neg hc).mpr
      (Real.tendsto_log_atTop.atTop_mul_pos zero_lt_one hden)).atBot_add
      (tendsto_const_nhds (x := 3 * γ * (1 - ν) / (2 * (1 + ν)) - 1 / 2))
    exact hq.congr' hev.symm
  · have hβgt : 1 < β := lt_of_le_of_ne hβ1 (Ne.symm h1)
    have hev : polyQ ν γ β =ᶠ[atTop] fun y ↦
        3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)) *
          ((y ^ (β - 1) - y⁻¹) * (1 - y⁻¹)⁻¹) +
          (3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2) := by
      filter_upwards [eventually_gt_atTop 1] with y hy
      rw [polyQ_def, ite_eq_right hy.ne', ite_eq_right h1]
      have hpow := pos_mul_rpow_eq (lt_trans zero_lt_one hy) (show 1 + (β - 1) = β by ring)
      have hsub : 1 - y ≠ 0 := sub_ne_zero.mpr hy.ne
      field_simp; rw [hpow]; ring
    have hnum : Tendsto (fun y : ℝ ↦ y ^ (β - 1) + -y⁻¹) atTop atTop :=
      tendsto_atTop_add_right_of_le' atTop (-1)
        (tendsto_rpow_atTop (sub_pos.mpr hβgt))
        (tendsto_inv_atTop_zero.neg.eventually (Ici_mem_nhds (by norm_num : (-1 : ℝ) < -0)))
    have hnum' : Tendsto (fun y : ℝ ↦ y ^ (β - 1) - y⁻¹) atTop atTop := by
      simpa [sub_eq_add_neg] using hnum
    have hc : 3 * (β - γ) * (1 - ν) / (2 * β * (β - 1) * (1 + ν)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
        (sub_neg.mpr hβγ)) h1mν) (mul_pos (mul_pos (mul_pos (by positivity)
        (lt_trans zero_lt_one hβgt)) (sub_pos.mpr hβgt)) h1ν)
    have hq := ((tendsto_const_mul_atBot_of_neg hc).mpr
      (hnum'.atTop_mul_pos zero_lt_one hden)).atBot_add
      (tendsto_const_nhds (x := 3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2))
    exact hq.congr' hev.symm

/-- Weak Baker–Ericksen inequality: `0 ≤ polyQ ν γ β y` for `0 < y ≤ 1` under
`polyAdmissible ν γ β` (Proposition `\ref{BEpro}`). -/
theorem polyQ_nonneg_of_le_one {ν γ β y : ℝ} (h : polyAdmissible ν γ β) (hy : 0 < y)
    (hy1 : y ≤ 1) : 0 ≤ polyQ ν γ β y := by
  have h1ν : 0 < 1 + ν := by linarith [h.1]
  have h1mν : 0 < 1 - ν := by linarith [h.2.1]
  have hq1 : 0 ≤ polyQ ν γ β 1 := by rw [polyQ_one]; exact div_nonneg (by linarith [h.2.1]) h1ν.le
  rcases eq_or_lt_of_le hy1 with rfl | hylt
  · exact hq1
  · rcases lt_trichotomy β γ with hβγ | rfl | hβγ
    · exact hq1.trans ((polyQ_strictAntiOn_of_lt h.1 h.2.1 h.2.2.2.1 hβγ).1
        ⟨hy, hy1⟩ ⟨zero_lt_one, le_rfl⟩ hylt).le
    · rw [polyQ_diag h1ν.ne' h.2.2.1.ne']; exact div_nonneg (by linarith [h.2.1]) h1ν.le
    · have hβpos : 0 < β := lt_trans h.2.2.1 hβγ
      have hmono := (polyQ_strictMonoOn_of_gt h.1 h.2.1 h.2.2.2.1 hβγ).1
      have hlim_nonneg : 0 ≤ 3 * γ * (1 - ν) / (2 * β * (1 + ν)) - 1 / 2 := by
        rw [sub_nonneg, le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right h.2.2.2.2 h1ν.le
        have hrhs : (3 * ((1 - ν) / (1 + ν)) * γ) * (1 + ν) = 3 * γ * (1 - ν) := by field_simp
        linarith
      have hbound : 3 * γ * (1 - ν) / (2 * β * (1 + ν)) - 1 / 2 ≤ polyQ ν γ β y := by
        refine le_of_tendsto (tendsto_polyQ_nhdsGT_zero h1ν.ne' hβpos) ?_
        filter_upwards [Ioo_mem_nhdsGT hy] with x hx
        exact (hmono ⟨hx.1, hx.2.le.trans hy1⟩ ⟨hy, hy1⟩ hx.2).le
      exact hlim_nonneg.trans hbound

private lemma polyQ_atTop_limit_eq {ν γ β : ℝ} (h1ν : 1 + ν ≠ 0) (hβ1 : β ≠ 1) :
    3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2 =
      ((3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν) - β) * (1 + ν)) /
        (2 * (β - 1) * (1 + ν)) := by
  have hm : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  field_simp; ring

/-- Strong Baker–Ericksen characterization (`\label{condgamma}`, Proposition `\ref{BEpro}`):
under `polyAdmissible ν γ β`, `0 ≤ polyQ ν γ β y` for all `y > 0` iff
`min γ (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) ≤ β`. -/
theorem polyQ_nonneg_iff {ν γ β : ℝ} (h : polyAdmissible ν γ β) :
    (∀ y > 0, 0 ≤ polyQ ν γ β y) ↔
      min γ (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) ≤ β := by
  have h1ν : 0 < 1 + ν := by linarith [h.1]
  have h1mν : 0 < 1 - ν := by linarith [h.2.1]
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    rw [lt_min_iff] at hlt
    rcases lt_or_ge β 1 with hβ1 | hβ1
    · have hlim : 3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2 < 0 := by
        rw [polyQ_atTop_limit_eq h1ν.ne' hβ1.ne]
        exact div_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hlt.2) h1ν)
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hβ1)) h1ν)
      obtain ⟨y, hyneg, hypos⟩ := (((tendsto_polyQ_atTop_of_lt_one h1ν.ne' h.2.2.2.1
        hβ1).eventually (Iio_mem_nhds hlim)).and (eventually_gt_atTop 0)).exists
      linarith [hall y hypos]
    · obtain ⟨y, hybot, hypos⟩ := (((tendsto_polyQ_atBot_of_one_le_lt h.1 h.2.1 hβ1
        hlt.1).eventually (Iio_mem_atBot 0)).and (eventually_gt_atTop 0)).exists
      linarith [hall y hypos]
  · intro hmin y hy
    rcases le_or_gt y 1 with hy1 | hy1
    · exact polyQ_nonneg_of_le_one h hy hy1
    · have hq1 : 0 ≤ polyQ ν γ β 1 := by
        rw [polyQ_one]; exact div_nonneg (by linarith [h.2.1]) h1ν.le
      rcases lt_trichotomy β γ with hβγ | rfl | hβγ
      · have hle_rhs : 3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν) ≤ β :=
          (min_le_iff.mp hmin).resolve_left (not_le.mpr hβγ)
        have hdiff : 2 * (1 - 2 * ν) / (1 + ν) * (γ - 1) < 0 := by
          have heq : 2 * (1 - 2 * ν) / (1 + ν) * (γ - 1) =
              (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) - γ := by
            field_simp; ring
          linarith
        have hγ1 : γ < 1 := by
          rcases eq_or_lt_of_le h.2.1 with hνh | hνlt
          · simp [hνh] at hdiff
          · have hpos : 0 < 2 * (1 - 2 * ν) / (1 + ν) := div_pos (by linarith) h1ν
            nlinarith
        have hβ1 : β < 1 := lt_trans hβγ hγ1
        have hlim : 0 ≤ 3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2 := by
          rw [polyQ_atTop_limit_eq h1ν.ne' hβ1.ne]
          exact div_nonneg_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_rhs) h1ν.le)
            (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hβ1)) h1ν).le
        have hanti := (polyQ_strictAntiOn_of_lt h.1 h.2.1 h.2.2.2.1 hβγ).2.antitoneOn
        have hbound : 3 * (γ - 1) * (1 - ν) / (2 * (β - 1) * (1 + ν)) - 1 / 2 ≤ polyQ ν γ β y :=
          le_of_tendsto_of_tendsto (tendsto_polyQ_atTop_of_lt_one h1ν.ne' h.2.2.2.1 hβ1)
            tendsto_const_nhds
            ((eventually_ge_atTop y).mono fun x hx ↦ hanti hy1.le (hy1.le.trans hx) hx)
        exact hlim.trans hbound
      · rw [polyQ_diag h1ν.ne' h.2.2.1.ne']; exact div_nonneg (by linarith [h.2.1]) h1ν.le
      · exact hq1.trans ((polyQ_strictMonoOn_of_gt h.1 h.2.1 h.2.2.2.1 hβγ).2 le_rfl hy1.le hy1).le

private lemma polytropicFluidStoredEnergy_diag_nonneg {κ γ δ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hδ : 0 < δ) : 0 ≤ polytropicFluidStoredEnergy κ γ δ δ := by
  rw [polytropicFluidStoredEnergy_def]
  by_cases h1 : γ = 1
  · subst h1
    rw [ite_eq_left (rfl : (1 : ℝ) = 1)]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ)
    rw [Real.log_inv] at hlog
    exact mul_nonneg hκ.le (by linarith)
  · rw [ite_eq_right h1]
    refine mul_nonneg (div_pos hκ hγ).le ?_
    let f : ℝ → ℝ := fun s ↦ (s ^ (γ - 1) - 1) / (γ - 1) + s⁻¹ - 1
    have hf1 : f 1 = 0 := by simp [f]
    have hf_cont : ContinuousOn f (Set.Ioi 0) :=
      ((ContinuousOn.div_const ((continuousOn_id.rpow_const fun _ hs ↦
        Or.inl (ne_of_gt hs)).sub continuousOn_const) _).add
        (continuousOn_id.inv₀ fun _ hs ↦ ne_of_gt hs)).sub continuousOn_const
    have hf_der : ∀ s > 0, HasDerivAt f (s ^ (-2 : ℝ) * (s ^ γ - 1)) s := fun s hs ↦ by
      have hm : γ - 1 ≠ 0 := sub_ne_zero.mpr h1
      have hpow := ((Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := γ - 1)).sub_const 1).div_const
        (γ - 1)
      refine ((hpow.fun_add (hasDerivAt_inv hs.ne')).sub_const 1).congr_deriv ?_
      have hpow2 : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by rw [Real.rpow_neg hs.le]; norm_cast
      have hpowg : s ^ (-2 : ℝ) * s ^ γ = s ^ (γ - 1 - 1) := pos_rpow_add_eq hs (by ring)
      rw [mul_sub, mul_one, hpowg, hpow2, mul_div_cancel_left₀ _ hm]; ring
    rcases le_or_gt δ 1 with hδ1 | hδ1
    · have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ s ^ (-2 : ℝ) * (s ^ γ - 1))
        (convex_Ioc 0 1) (hf_cont.mono Set.Ioc_subset_Ioi_self)
        (fun s hs ↦ (hf_der s (by rw [interior_Ioc] at hs; exact hs.1)).hasDerivWithinAt)
        fun s hs ↦ by
          rw [interior_Ioc] at hs
          exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs.1.le _)
            (sub_nonpos.mpr (Real.rpow_le_one hs.1.le hs.2.le hγ.le))
      rw [← hf1]; exact hanti ⟨hδ, hδ1⟩ ⟨zero_lt_one, le_rfl⟩ hδ1
    · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ s ^ (-2 : ℝ) * (s ^ γ - 1))
        (convex_Ici 1) (hf_cont.mono (Set.Ici_subset_Ioi.mpr zero_lt_one))
        (fun s hs ↦ (hf_der s (lt_trans zero_lt_one
          (by rw [interior_Ici] at hs; exact hs))).hasDerivWithinAt)
        fun s hs ↦ by
          rw [interior_Ici] at hs
          exact mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hs).le _)
            (sub_nonneg.mpr (Real.one_le_rpow hs.le hγ.le))
      rw [← hf1]; exact hmono le_rfl hδ1.le hδ1.le

/-- Weak non-negative stored energy condition: `0 ≤ polyStoredEnergy κ ν γ β δ η` for
`0 < δ ≤ η` when `0 < κ` and `polyAdmissible ν γ β` (Proposition `\ref{BEpro}`). -/
theorem polyStoredEnergy_nonneg_of_le {κ ν γ β δ η : ℝ} (hκ : 0 < κ) (h : polyAdmissible ν γ β)
    (hδ : 0 < δ) (hδη : δ ≤ η) : 0 ≤ polyStoredEnergy κ ν γ β δ η := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have hβ := h.2.2.2.1
  have hcont : ContinuousOn (polyStoredEnergy κ ν γ β δ) (Set.Ici δ) :=
    (contDiffOn_polyStoredEnergy κ ν γ β).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hδ, lt_of_lt_of_le hδ ht⟩
  have hmono : MonotoneOn (polyStoredEnergy κ ν γ β δ) (Set.Ici δ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ 2 * κ * (1 - δ / t) * polyQ ν γ β (δ / t) * t ^ (γ - 1) / δ)
      (convex_Ici δ) hcont ?_ ?_
    · intro t ht; rw [interior_Ici] at ht
      exact (hasDerivAt_polyStoredEnergy_eta h1ν h.2.2.1.ne' hβ hδ
        (lt_trans hδ ht)).hasDerivWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have htpos : 0 < t := lt_trans hδ ht
      have hy1 : δ / t ≤ 1 := (div_le_one htpos).mpr ht.le
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hy1))
        (polyQ_nonneg_of_le_one h (div_pos hδ htpos) hy1)) (Real.rpow_nonneg htpos.le _)) hδ.le
  have hdiag : 0 ≤ polyStoredEnergy κ ν γ β δ δ := by
    rw [polyStoredEnergy_diag h.2.2.1.ne' hβ hδ]
    exact polytropicFluidStoredEnergy_diag_nonneg hκ h.2.2.1 hδ
  exact hdiag.trans (hmono le_rfl hδη hδη)

private lemma exists_polyStoredEnergy_neg_of_ge_one {κ ν γ β : ℝ} (hκ : 0 < κ)
    (hβ1 : 1 ≤ β) (hβγ : β < γ) :
    ∃ δ > 0, ∃ η > 0, polyStoredEnergy κ ν γ β δ η < 0 := by
  have hγ1 : 1 < γ := lt_of_le_of_lt hβ1 hβγ
  have hlim_neg : κ * (1 / γ - 1 / (γ - 1)) < 0 := mul_neg_of_pos_of_neg hκ
    (sub_neg.mpr (one_div_lt_one_div_of_lt (sub_pos.mpr hγ1) (by linarith)))
  have htend : Tendsto (fun η ↦ polyStoredEnergy κ ν γ β 1 η) (𝓝[>] 0)
      (𝓝 (κ * (1 / γ - 1 / (γ - 1)))) := by
    by_cases h1 : β = 1
    · subst h1
      let a₁ := 3 * (1 - ν) / (1 + ν) - 1 / γ
      let a₂ := 3 * (1 - ν) / (1 + ν)
      let a₃ := 1 / (γ - 1)
      have hev : (fun η ↦ polyStoredEnergy κ ν γ 1 1 η) =ᶠ[𝓝[>] 0] fun η ↦
          κ * (η ^ (γ - 1) * (a₁ * η - a₂ + a₃) - a₂ * (Real.log η * η ^ (γ - 1)) +
            1 / γ - a₃) := by
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        rw [polyStoredEnergy_eq_table_3 hγ1.ne', Real.log_div one_ne_zero hη.ne',
          Real.log_one, zero_sub, inv_div, div_one, inv_one]
        dsimp only [a₁, a₂, a₃]; ring
      have hr1 := tendsto_rpow_nhdsGT_zero_of_pos (sub_pos.mpr hγ1)
      have hr2 := tendsto_log_mul_rpow_nhdsGT_zero (sub_pos.mpr hγ1)
      have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hmid := ((hr1.mul (((hid.const_mul a₁).sub_const a₂).add_const a₃)).sub
        (hr2.const_mul a₂)).add_const (1 / γ)
      simpa [a₃] using ((hmid.sub_const a₃).const_mul κ).congr' hev.symm
    · have hβgt : 1 < β := lt_of_le_of_ne hβ1 (Ne.symm h1)
      let b₁ := 3 * (1 - ν) / (β * (β - 1) * (1 + ν))
      let b₂ := 3 * (1 - ν) / (β * (1 + ν)) - 1 / γ
      let b₃ := 1 / (γ - 1) - 3 * (1 - ν) / ((β - 1) * (1 + ν))
      have hev : (fun η ↦ polyStoredEnergy κ ν γ β 1 η) =ᶠ[𝓝[>] 0] fun η ↦
          κ * (b₁ * η ^ (γ - β) + b₂ * η ^ γ + b₃ * η ^ (γ - 1) + 1 / γ - 1 / (γ - 1)) := by
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        have hpow1 : (1 / η) ^ (β - 1) = η ^ (1 - β) := by
          rw [one_div, Real.inv_rpow hη.le, ← Real.rpow_neg hη.le, neg_sub]
        have hpow2 : η ^ (γ - 1) * η ^ (1 - β) = η ^ (γ - β) := pos_rpow_add_eq hη (by ring)
        have hpow3 : η ^ (γ - 1) * η = η ^ γ := by
          rw [mul_comm]; exact pos_mul_rpow_eq hη (by ring)
        rw [polyStoredEnergy_eq_table_1 hγ1.ne' h1, hpow1, inv_div, div_one, inv_one]
        dsimp only [b₁, b₂, b₃]
        rw [← hpow2, ← hpow3]; ring
      have h1t := (tendsto_rpow_nhdsGT_zero_of_pos (sub_pos.mpr hβγ)).const_mul b₁
      have h2t := (tendsto_rpow_nhdsGT_zero_of_pos (lt_trans zero_lt_one hγ1)).const_mul b₂
      have h3t := (tendsto_rpow_nhdsGT_zero_of_pos (sub_pos.mpr hγ1)).const_mul b₃
      simpa using (((((h1t.add h2t).add h3t).add_const (1 / γ)).sub_const
        (1 / (γ - 1))).const_mul κ).congr' hev.symm
  obtain ⟨η, hηneg, hηpos⟩ :=
    ((htend.eventually (Iio_mem_nhds hlim_neg)).and self_mem_nhdsWithin).exists
  exact ⟨1, zero_lt_one, η, hηpos, hηneg⟩

private lemma tendsto_polyStoredEnergy_atTop_of_ne_one {κ ν γ β η : ℝ} (hγ : γ ≠ 1)
    (hβ : β < 1) (hη : 0 < η) :
    Tendsto (fun δ ↦ polyStoredEnergy κ ν γ β δ η) atTop
      (𝓝 (κ * (η ^ (γ - 1) * (1 / (γ - 1) - 3 * (1 - ν) / ((β - 1) * (1 + ν))) -
        1 / (γ - 1)))) := by
  let c₁ := 3 * (1 - ν) / (β * (β - 1) * (1 + ν))
  let c₂ := 3 * (1 - ν) / (β * (1 + ν)) - 1 / γ
  let c₃ := 3 * (1 - ν) / ((β - 1) * (1 + ν))
  have hev : (fun δ ↦ polyStoredEnergy κ ν γ β δ η) =ᶠ[atTop] fun δ ↦
      κ * (η ^ (γ - 1) * (c₁ * (η ^ (1 - β) * δ ^ (β - 1)) + c₂ * (η * δ⁻¹) +
        1 / (γ - 1) - c₃) + δ⁻¹ / γ - 1 / (γ - 1)) := by
    filter_upwards [eventually_gt_atTop 0] with δ (hδ : 0 < δ)
    rw [polyStoredEnergy_eq_table_1 hγ hβ.ne, Real.div_rpow hδ.le hη.le, inv_div,
      div_eq_mul_inv (δ ^ (β - 1)), ← Real.rpow_neg hη.le, neg_sub, mul_comm (δ ^ (β - 1)),
      div_eq_mul_inv η δ, mul_comm η δ⁻¹]
  have h1 : Tendsto (fun δ : ℝ ↦ δ ^ (β - 1)) atTop (𝓝 0) := by
    simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hβ)
  have hmid := ((((h1.const_mul (η ^ (1 - β))).const_mul c₁).add
    ((tendsto_inv_atTop_zero.const_mul η).const_mul c₂)).add_const (1 / (γ - 1))).sub_const c₃
  have hout := ((hmid.const_mul (η ^ (γ - 1))).add (tendsto_inv_atTop_zero.div_const γ)).sub_const
    (1 / (γ - 1))
  simpa using (hout.const_mul κ).congr' hev.symm

private lemma exists_polyStoredEnergy_neg_of_lt_one {κ ν γ β : ℝ} (hκ : 0 < κ)
    (h : polyAdmissible ν γ β) (hβ1 : β < 1)
    (hβc : β < 3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) :
    ∃ δ > 0, ∃ η > 0, polyStoredEnergy κ ν γ β δ η < 0 := by
  have h1ν : 0 < 1 + ν := by linarith [h.1]
  have h1mν : 0 < 1 - ν := by linarith [h.2.1]
  by_cases hγ1 : γ = 1
  · subst hγ1
    let η : ℝ := Real.exp (3 * (1 - ν) / ((1 + ν) * (β - 1)) - 1)
    have hη : 0 < η := Real.exp_pos _
    let c₁ := 3 * (1 - ν) / (β * (β - 1) * (1 + ν))
    let c₂ := 3 * (1 - ν) / (β * (1 + ν)) - 1
    let c₃ := 3 * (1 - ν) / ((1 + ν) * (β - 1))
    have hev : (fun δ ↦ polyStoredEnergy κ ν 1 β δ η) =ᶠ[atTop] fun δ ↦
        κ * (c₁ * (η ^ (1 - β) * δ ^ (β - 1)) + c₂ * (η * δ⁻¹) - c₃ + Real.log η + δ⁻¹) := by
      filter_upwards [eventually_gt_atTop 0] with δ (hδ : 0 < δ)
      rw [polyStoredEnergy_eq_table_2 hβ1.ne, Real.div_rpow hδ.le hη.le, inv_div,
        Real.log_div hδ.ne' hη.ne', div_eq_mul_inv (δ ^ (β - 1)), ← Real.rpow_neg hη.le, neg_sub,
        mul_comm (δ ^ (β - 1)), div_eq_mul_inv η δ, mul_comm η δ⁻¹]
      dsimp only [c₁, c₂, c₃]; ring
    have h1 : Tendsto (fun δ : ℝ ↦ δ ^ (β - 1)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)
    have hpart := ((((h1.const_mul (η ^ (1 - β))).const_mul c₁).add
      ((tendsto_inv_atTop_zero.const_mul η).const_mul c₂)).sub_const c₃).add_const (Real.log η)
    have htend : Tendsto (fun δ ↦ polyStoredEnergy κ ν 1 β δ η) atTop (𝓝 (-κ)) := by
      have hpart' : Tendsto (fun δ ↦
          c₁ * (η ^ (1 - β) * δ ^ (β - 1)) + c₂ * (η * δ⁻¹) - c₃ + Real.log η + δ⁻¹)
          atTop (𝓝 (-c₃ + Real.log η)) := by
        simpa using hpart.add tendsto_inv_atTop_zero
      have hlim : κ * (-c₃ + Real.log η) = -κ := by
        dsimp only [c₃]; rw [Real.log_exp]; ring
      exact hlim ▸ (hpart'.const_mul κ).congr' hev.symm
    obtain ⟨δ, hδneg, hδpos⟩ := ((htend.eventually (Iio_mem_nhds (neg_neg_of_pos hκ))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨δ, hδpos, η, hη, hδneg⟩
  · let A : ℝ := 1 / (γ - 1) - 3 * (1 - ν) / ((β - 1) * (1 + ν))
    let F : ℝ → ℝ := fun η ↦ κ * (η ^ (γ - 1) * A - 1 / (γ - 1))
    have hη_ex : ∃ η > 0, F η < 0 := by
      rcases lt_or_gt_of_ne hγ1 with hγlt | hγgt
      · have hnum : (β - 1) * (1 + ν) - 3 * (γ - 1) * (1 - ν) < 0 := by
          have hmul := mul_lt_mul_of_pos_right hβc h1ν
          have hrhs : (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) * (1 + ν) =
              3 * γ * (1 - ν) - 2 * (1 - 2 * ν) := by field_simp
          linarith
        have hA : A < 0 := by
          have hγ1_ne : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
          have hβ1_ne : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1.ne
          have hden : 0 < (γ - 1) * (β - 1) * (1 + ν) :=
            mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hγlt) (sub_neg.mpr hβ1)) h1ν
          have heq : A = ((β - 1) * (1 + ν) - 3 * (γ - 1) * (1 - ν)) /
              ((γ - 1) * (β - 1) * (1 + ν)) := by simp only [A]; field_simp
          rw [heq]; exact div_neg_of_neg_of_pos hnum hden
        have hpow := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hγlt)
        have hF : Tendsto F (𝓝[>] 0) atBot := (tendsto_const_mul_atBot_of_pos hκ).mpr <| by
          simpa [F, sub_eq_add_neg] using
            ((tendsto_mul_const_atBot_of_neg hA).mpr hpow).atBot_add tendsto_const_nhds
        obtain ⟨η, hηneg, hηpos⟩ :=
          ((hF.eventually (Iio_mem_atBot 0)).and self_mem_nhdsWithin).exists
        exact ⟨η, hηpos, hηneg⟩
      · have hlim : κ * (0 * A - 1 / (γ - 1)) < 0 := by
          rw [zero_mul, zero_sub]
          exact mul_neg_of_pos_of_neg hκ (neg_neg_of_pos (one_div_pos.mpr (sub_pos.mpr hγgt)))
        have hF : Tendsto F (𝓝[>] 0) (𝓝 (κ * (0 * A - 1 / (γ - 1)))) :=
          (((tendsto_rpow_nhdsGT_zero_of_pos
            (sub_pos.mpr hγgt)).mul_const A).sub_const _).const_mul κ
        obtain ⟨η, hηneg, hηpos⟩ :=
          ((hF.eventually (Iio_mem_nhds hlim)).and self_mem_nhdsWithin).exists
        exact ⟨η, hηpos, hηneg⟩
    obtain ⟨η, hηpos, hFneg⟩ := hη_ex
    obtain ⟨δ, hδneg, hδpos⟩ := (((tendsto_polyStoredEnergy_atTop_of_ne_one (κ := κ) hγ1 hβ1
      hηpos).eventually (Iio_mem_nhds hFneg)).and (eventually_gt_atTop 0)).exists
    exact ⟨δ, hδpos, η, hηpos, hδneg⟩

/-- Strong non-negative stored energy characterization (`\label{condgamma}`, Proposition
`\ref{BEpro}`): under `0 < κ` and `polyAdmissible ν γ β`, `0 ≤ polyStoredEnergy κ ν γ β δ η`
for all `(δ, η) ∈ (0, ∞)²` iff
`min γ (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) ≤ β`. -/
theorem polyStoredEnergy_nonneg_iff {κ ν γ β : ℝ} (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    (∀ δ > 0, ∀ η > 0, 0 ≤ polyStoredEnergy κ ν γ β δ η) ↔
      min γ (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) ≤ β := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have hβ := h.2.2.2.1
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    rw [lt_min_iff] at hlt
    rcases lt_or_ge β 1 with hβ1 | hβ1
    · obtain ⟨δ, hδ, η, hη, hneg⟩ := exists_polyStoredEnergy_neg_of_lt_one hκ h hβ1 hlt.2
      linarith [hall δ hδ η hη]
    · obtain ⟨δ, hδ, η, hη, hneg⟩ := exists_polyStoredEnergy_neg_of_ge_one hκ hβ1 hlt.1
      linarith [hall δ hδ η hη]
  · intro hmin δ hδ η hη
    rcases le_or_gt δ η with hδη | hηδ
    · exact polyStoredEnergy_nonneg_of_le hκ h hδ hδη
    · have hqall := (polyQ_nonneg_iff h).mpr hmin
      have hcont : ContinuousOn (polyStoredEnergy κ ν γ β δ) (Set.Ioc 0 δ) :=
        (contDiffOn_polyStoredEnergy κ ν γ β).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hδ, ht.1⟩
      have hanti : AntitoneOn (polyStoredEnergy κ ν γ β δ) (Set.Ioc 0 δ) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos
          (f' := fun t ↦ 2 * κ * (1 - δ / t) * polyQ ν γ β (δ / t) * t ^ (γ - 1) / δ)
          (convex_Ioc 0 δ) hcont ?_ ?_
        · intro t ht; rw [interior_Ioc] at ht
          exact (hasDerivAt_polyStoredEnergy_eta h1ν h.2.2.1.ne' hβ hδ ht.1).hasDerivWithinAt
        · intro t ht; rw [interior_Ioc] at ht
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (sub_neg.mpr ((one_lt_div ht.1).mpr ht.2)).le)
              (hqall (δ / t) (div_pos hδ ht.1))) (Real.rpow_nonneg ht.1.le _)) hδ.le
      have hdiag : 0 ≤ polyStoredEnergy κ ν γ β δ δ := by
        rw [polyStoredEnergy_diag h.2.2.1.ne' hβ hδ]
        exact polytropicFluidStoredEnergy_diag_nonneg hκ h.2.2.1 hδ
      exact hdiag.trans (hanti ⟨hη, hηδ.le⟩ ⟨hδ, le_rfl⟩ hηδ.le)

end BakerEricksenAndEnergy

end Papers.arxiv_2104_11126

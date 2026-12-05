/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaldi Said, "Pitt inequality for the
   linear structurally damped $\sigma$-evolution equations", arXiv:2106.12342,
   https://arxiv.org/abs/2106.12342. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: "Pitt inequality for the linear structurally damped σ-evolution equations"
- Author: Khaldi Said (Khaldi Saïd)
- Source: arXiv:2106.12342 (v1, 2021-06-23), https://arxiv.org/abs/2106.12342
- Copyright © 2021 Khaldi Said
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided as-is without warranties under Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 formalization is an AI-generated adapted work derived from
  the source preprint above; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

public import Papers.arxiv_2106_12342.Preliminaries

/-!
# Characteristic Roots and Fourier Solution Kernels

This module formalizes the characteristic equation `λ² + |ξ|^{2δ} λ + |ξ|^{2σ} = 0`, its roots
`λ₁, λ₂`, the formal Fourier representation of solutions `∂_t^i |ξ|^a û(t, ξ)` (Equation (3.1)),
the second-order ODE verification in frequency space, and the low-frequency, intermediate-annulus,
and high-frequency pointwise kernel bounds (Equation (3.2) and Section 3) of Khaldi Saïd,
*Pitt inequality for the linear structurally damped $\sigma$-evolution equations*
(`arXiv:2106.12342v1`).

## Main declarations

* `Papers.arxiv_2106_12342.charRootOne` and `Papers.arxiv_2106_12342.charRootTwo`:
  characteristic roots `λ_{1,2}(|ξ|) = (-|ξ|^{2δ} ± √(|ξ|^{4δ} - 4|ξ|^{2σ})) / 2`.
* `Papers.arxiv_2106_12342.solKernelZero`, `Papers.arxiv_2106_12342.solKernelOne`,
  `Papers.arxiv_2106_12342.solKernelZeroDeriv`, `Papers.arxiv_2106_12342.solKernelOneDeriv`:
  Fourier multipliers for `u(t, ·)` and `∂_t u(t, ·)` (Equation (3.1)).
* `Papers.arxiv_2106_12342.fourierSol` and `Papers.arxiv_2106_12342.fourierSolDeriv`:
  frequency-space solution and its time derivative, proved to satisfy
  `∂_t² û + |ξ|^{2δ} ∂_t û + |ξ|^{2σ} û = 0`.
* `Papers.arxiv_2106_12342.lowFreqCutoff`: threshold `r₀ = (1 / 8)^{1 / (2(σ - 2δ))} ∈ (0, 1)`.
* `Papers.arxiv_2106_12342.norm_solKernelZero_lowFreq`,
  `Papers.arxiv_2106_12342.norm_solKernelZeroDeriv_lowFreq`,
  `Papers.arxiv_2106_12342.norm_solKernelOne_lowFreq`,
  `Papers.arxiv_2106_12342.norm_solKernelOneDeriv_lowFreq`: low-frequency kernel bounds
  (Equation (3.2a)).
* `Papers.arxiv_2106_12342.norm_solKernelZero_highFreq`,
  `Papers.arxiv_2106_12342.norm_solKernelZeroDeriv_highFreq`,
  `Papers.arxiv_2106_12342.norm_solKernelOne_highFreq`,
  `Papers.arxiv_2106_12342.norm_solKernelOneDeriv_highFreq`: high-frequency exponential decay
  and Sobolev bounds (Equation (3.2b)).

## Source correspondence

* Section 3, Equation `(3.1)`: `solKernelZero`, `solKernelOne`, `solKernelZeroDeriv`,
  `solKernelOneDeriv`, `fourierSol`, `fourierSolDeriv`.
* Section 3, Equation `(3.2)`: `charRootOne`, `charRootTwo`, `charRoot_sub_lowFreq`,
  `charRootOne_lowFreq`, `charRootTwo_lowFreq`, `charRoot_highFreq`.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2106_12342

section CharacteristicRootsAndODE

/-- Discriminant `Δ(r) = r^{4δ} - 4 r^{2σ}` in `ℂ` for radial frequency `r ≥ 0`. -/
def charDisc (σ δ r : ℝ) : ℂ :=
  ((r ^ (4 * δ) - 4 * r ^ (2 * σ) : ℝ) : ℂ)

lemma charDisc_def (σ δ r : ℝ) :
    charDisc σ δ r = ((r ^ (4 * δ) - 4 * r ^ (2 * σ) : ℝ) : ℂ) :=
  rfl

/-- First characteristic root `λ₁(r) = (-r^{2δ} + √(r^{4δ} - 4 r^{2σ})) / 2` (Section 3). -/
def charRootOne (σ δ r : ℝ) : ℂ :=
  (-((r ^ (2 * δ) : ℝ) : ℂ) + Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ)) / 2

lemma charRootOne_def (σ δ r : ℝ) :
    charRootOne σ δ r =
      (-((r ^ (2 * δ) : ℝ) : ℂ) + Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ)) / 2 :=
  rfl

/-- Second characteristic root `λ₂(r) = (-r^{2δ} - √(r^{4δ} - 4 r^{2σ})) / 2` (Section 3). -/
def charRootTwo (σ δ r : ℝ) : ℂ :=
  (-((r ^ (2 * δ) : ℝ) : ℂ) - Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ)) / 2

lemma charRootTwo_def (σ δ r : ℝ) :
    charRootTwo σ δ r =
      (-((r ^ (2 * δ) : ℝ) : ℂ) - Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ)) / 2 :=
  rfl

lemma charRoot_add (σ δ r : ℝ) :
    charRootOne σ δ r + charRootTwo σ δ r = -((r ^ (2 * δ) : ℝ) : ℂ) := by
  dsimp only [charRootOne, charRootTwo]
  ring

lemma charRoot_sub (σ δ r : ℝ) :
    charRootOne σ δ r - charRootTwo σ δ r = Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ) := by
  dsimp only [charRootOne, charRootTwo]
  ring

lemma charRoot_mul {σ δ r : ℝ} (hr : 0 < r) :
    charRootOne σ δ r * charRootTwo σ δ r = ((r ^ (2 * σ) : ℝ) : ℂ) := by
  have hsq : Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ) ^ 2 = charDisc σ δ r := by
    by_cases hz : charDisc σ δ r = 0
    · simp [hz]
    · change ((charDisc σ δ r) ^ (1 / 2 : ℂ)) ^ 2 = charDisc σ δ r
      rw [sq, ← Complex.cpow_add _ _ hz]
      norm_num
  have hrpow : ((r ^ (2 * δ) : ℝ) : ℂ) ^ 2 = ((r ^ (4 * δ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_two, ← Real.rpow_mul hr.le]
    congr 2; ring
  dsimp only [charRootOne, charRootTwo]
  calc (-((r ^ (2 * δ) : ℝ) : ℂ) + Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ)) / 2 *
        ((-((r ^ (2 * δ) : ℝ) : ℂ) - Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ)) / 2)
      = (((r ^ (2 * δ) : ℝ) : ℂ) ^ 2 -
          Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ) ^ 2) / 4 := by ring
    _ = (((r ^ (4 * δ) : ℝ) : ℂ) - charDisc σ δ r) / 4 := by rw [hrpow, hsq]
    _ = ((r ^ (2 * σ) : ℝ) : ℂ) := by
        dsimp only [charDisc]
        push_cast
        ring

lemma charRootOne_quad {σ δ r : ℝ} (hr : 0 < r) :
    charRootOne σ δ r ^ 2 + ((r ^ (2 * δ) : ℝ) : ℂ) * charRootOne σ δ r +
      ((r ^ (2 * σ) : ℝ) : ℂ) = 0 := by
  have hadd := charRoot_add σ δ r
  have hmul := charRoot_mul (σ := σ) (δ := δ) hr
  linear_combination charRootOne σ δ r * hadd - hmul

lemma charRootTwo_quad {σ δ r : ℝ} (hr : 0 < r) :
    charRootTwo σ δ r ^ 2 + ((r ^ (2 * δ) : ℝ) : ℂ) * charRootTwo σ δ r +
      ((r ^ (2 * σ) : ℝ) : ℂ) = 0 := by
  have hadd := charRoot_add σ δ r
  have hmul := charRoot_mul (σ := σ) (δ := δ) hr
  linear_combination charRootTwo σ δ r * hadd - hmul

/-- Solution kernel `K₀(t, ξ)` multiplying `û₀(ξ)` in Equation (3.1) (`i = 0`). -/
def solKernelZero {n : ℕ} (σ δ t : ℝ) (ξ : Space n) : ℂ :=
  by
    classical
    let r := ‖ξ‖
    let l₁ := charRootOne σ δ r
    let l₂ := charRootTwo σ δ r
    exact if r = 0 then 1
      else if l₁ = l₂ then (1 - l₁ * (t : ℂ)) * Complex.exp (l₁ * (t : ℂ))
      else (l₁ * Complex.exp (l₂ * (t : ℂ)) - l₂ * Complex.exp (l₁ * (t : ℂ))) / (l₁ - l₂)

lemma solKernelZero_def {n : ℕ} (σ δ t : ℝ) (ξ : Space n) :
    solKernelZero σ δ t ξ = by
      classical
      let r := ‖ξ‖
      let l₁ := charRootOne σ δ r
      let l₂ := charRootTwo σ δ r
      exact if r = 0 then 1
        else if l₁ = l₂ then (1 - l₁ * (t : ℂ)) * Complex.exp (l₁ * (t : ℂ))
        else (l₁ * Complex.exp (l₂ * (t : ℂ)) - l₂ * Complex.exp (l₁ * (t : ℂ))) / (l₁ - l₂) :=
  rfl

/-- Solution kernel `K₁(t, ξ)` multiplying `û₁(ξ)` in Equation (3.1) (`i = 0`). -/
def solKernelOne {n : ℕ} (σ δ t : ℝ) (ξ : Space n) : ℂ :=
  by
    classical
    let r := ‖ξ‖
    let l₁ := charRootOne σ δ r
    let l₂ := charRootTwo σ δ r
    exact if r = 0 then (t : ℂ)
      else if l₁ = l₂ then (t : ℂ) * Complex.exp (l₁ * (t : ℂ))
      else (Complex.exp (l₁ * (t : ℂ)) - Complex.exp (l₂ * (t : ℂ))) / (l₁ - l₂)

lemma solKernelOne_def {n : ℕ} (σ δ t : ℝ) (ξ : Space n) :
    solKernelOne σ δ t ξ = by
      classical
      let r := ‖ξ‖
      let l₁ := charRootOne σ δ r
      let l₂ := charRootTwo σ δ r
      exact if r = 0 then (t : ℂ)
        else if l₁ = l₂ then (t : ℂ) * Complex.exp (l₁ * (t : ℂ))
        else (Complex.exp (l₁ * (t : ℂ)) - Complex.exp (l₂ * (t : ℂ))) / (l₁ - l₂) :=
  rfl

/-- Time derivative `∂_t K₀(t, ξ)` multiplying `û₀(ξ)` in Equation (3.1) (`i = 1`). -/
def solKernelZeroDeriv {n : ℕ} (σ δ t : ℝ) (ξ : Space n) : ℂ :=
  by
    classical
    let r := ‖ξ‖
    let l₁ := charRootOne σ δ r
    let l₂ := charRootTwo σ δ r
    exact if r = 0 then 0
      else if l₁ = l₂ then -(l₁ ^ 2) * (t : ℂ) * Complex.exp (l₁ * (t : ℂ))
      else (l₁ * l₂ * Complex.exp (l₂ * (t : ℂ)) - l₂ * l₁ * Complex.exp (l₁ * (t : ℂ))) /
        (l₁ - l₂)

lemma solKernelZeroDeriv_def {n : ℕ} (σ δ t : ℝ) (ξ : Space n) :
    solKernelZeroDeriv σ δ t ξ = by
      classical
      let r := ‖ξ‖
      let l₁ := charRootOne σ δ r
      let l₂ := charRootTwo σ δ r
      exact if r = 0 then 0
        else if l₁ = l₂ then -(l₁ ^ 2) * (t : ℂ) * Complex.exp (l₁ * (t : ℂ))
        else (l₁ * l₂ * Complex.exp (l₂ * (t : ℂ)) - l₂ * l₁ * Complex.exp (l₁ * (t : ℂ))) /
          (l₁ - l₂) :=
  rfl

/-- Time derivative `∂_t K₁(t, ξ)` multiplying `û₁(ξ)` in Equation (3.1) (`i = 1`). -/
def solKernelOneDeriv {n : ℕ} (σ δ t : ℝ) (ξ : Space n) : ℂ :=
  by
    classical
    let r := ‖ξ‖
    let l₁ := charRootOne σ δ r
    let l₂ := charRootTwo σ δ r
    exact if r = 0 then 1
      else if l₁ = l₂ then (1 + l₁ * (t : ℂ)) * Complex.exp (l₁ * (t : ℂ))
      else (l₁ * Complex.exp (l₁ * (t : ℂ)) - l₂ * Complex.exp (l₂ * (t : ℂ))) / (l₁ - l₂)

lemma solKernelOneDeriv_def {n : ℕ} (σ δ t : ℝ) (ξ : Space n) :
    solKernelOneDeriv σ δ t ξ = by
      classical
      let r := ‖ξ‖
      let l₁ := charRootOne σ δ r
      let l₂ := charRootTwo σ δ r
      exact if r = 0 then 1
        else if l₁ = l₂ then (1 + l₁ * (t : ℂ)) * Complex.exp (l₁ * (t : ℂ))
        else (l₁ * Complex.exp (l₁ * (t : ℂ)) - l₂ * Complex.exp (l₂ * (t : ℂ))) / (l₁ - l₂) :=
  rfl

/-- Frequency-space solution `û(t, ξ) = K₀(t, ξ) û₀(ξ) + K₁(t, ξ) û₁(ξ)` (Equation (3.1)). -/
def fourierSol {n : ℕ} (σ δ t : ℝ) (û₀ û₁ : Space n → ℂ) (ξ : Space n) : ℂ :=
  solKernelZero σ δ t ξ * û₀ ξ + solKernelOne σ δ t ξ * û₁ ξ

lemma fourierSol_def {n : ℕ} (σ δ t : ℝ) (û₀ û₁ : Space n → ℂ) (ξ : Space n) :
    fourierSol σ δ t û₀ û₁ ξ = solKernelZero σ δ t ξ * û₀ ξ + solKernelOne σ δ t ξ * û₁ ξ :=
  rfl

/-- Frequency-space time derivative `∂_t û(t, ξ) = ∂_t K₀(t, ξ) û₀(ξ) + ∂_t K₁(t, ξ) û₁(ξ)`
(Equation (3.1) for `i = 1`). -/
def fourierSolDeriv {n : ℕ} (σ δ t : ℝ) (û₀ û₁ : Space n → ℂ) (ξ : Space n) : ℂ :=
  solKernelZeroDeriv σ δ t ξ * û₀ ξ + solKernelOneDeriv σ δ t ξ * û₁ ξ

lemma fourierSolDeriv_def {n : ℕ} (σ δ t : ℝ) (û₀ û₁ : Space n → ℂ) (ξ : Space n) :
    fourierSolDeriv σ δ t û₀ û₁ ξ =
      solKernelZeroDeriv σ δ t ξ * û₀ ξ + solKernelOneDeriv σ δ t ξ * û₁ ξ :=
  rfl

@[simp]
lemma solKernelZero_zero {n : ℕ} (σ δ : ℝ) (ξ : Space n) :
    solKernelZero σ δ 0 ξ = 1 := by
  classical
  dsimp only [solKernelZero]
  split_ifs with hr hl
  · rfl
  · simp
  · simp [sub_ne_zero.mpr hl]

@[simp]
lemma solKernelOne_zero {n : ℕ} (σ δ : ℝ) (ξ : Space n) :
    solKernelOne σ δ 0 ξ = 0 := by
  classical
  dsimp only [solKernelOne]
  split_ifs <;> simp

@[simp]
lemma solKernelZeroDeriv_zero {n : ℕ} (σ δ : ℝ) (ξ : Space n) :
    solKernelZeroDeriv σ δ 0 ξ = 0 := by
  classical
  dsimp only [solKernelZeroDeriv]
  split_ifs with hr hl
  · rfl
  · simp
  · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring

@[simp]
lemma solKernelOneDeriv_zero {n : ℕ} (σ δ : ℝ) (ξ : Space n) :
    solKernelOneDeriv σ δ 0 ξ = 1 := by
  classical
  dsimp only [solKernelOneDeriv]
  split_ifs with hr hl
  · rfl
  · simp
  · simp [sub_ne_zero.mpr hl]

theorem fourierSol_zero {n : ℕ} (σ δ : ℝ) (û₀ û₁ : Space n → ℂ) (ξ : Space n) :
    fourierSol σ δ 0 û₀ û₁ ξ = û₀ ξ := by
  simp [fourierSol]

theorem fourierSolDeriv_zero {n : ℕ} (σ δ : ℝ) (û₀ û₁ : Space n → ℂ) (ξ : Space n) :
    fourierSolDeriv σ δ 0 û₀ û₁ ξ = û₁ ξ := by
  simp [fourierSolDeriv]

private lemma hasDerivAt_ofReal_complex (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

private lemma hasDerivAt_cexp_mul_ofReal (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ))) (Complex.exp (z * (t : ℂ)) * z) t := by
  simpa using ((hasDerivAt_ofReal_complex t).const_mul z).cexp

lemma hasDerivAt_solKernelZero {n : ℕ} (σ δ t : ℝ) (ξ : Space n) :
    HasDerivAt (fun s ↦ solKernelZero σ δ s ξ) (solKernelZeroDeriv σ δ t ξ) t := by
  classical
  dsimp only [solKernelZero, solKernelZeroDeriv]
  split_ifs with hr hl
  · simpa using hasDerivAt_const t (1 : ℂ)
  · have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - charRootOne σ δ ‖ξ‖ * (s : ℂ))
        (-charRootOne σ δ ‖ξ‖) t := by
      simpa using ((hasDerivAt_ofReal_complex t).const_mul (charRootOne σ δ ‖ξ‖)).const_sub 1
    convert hlin.mul (hasDerivAt_cexp_mul_ofReal (charRootOne σ δ ‖ξ‖) t) using 1
    ring
  · have he2 := hasDerivAt_cexp_mul_ofReal (charRootTwo σ δ ‖ξ‖) t
    have he1 := hasDerivAt_cexp_mul_ofReal (charRootOne σ δ ‖ξ‖) t
    convert ((he2.const_mul (charRootOne σ δ ‖ξ‖)).sub
      (he1.const_mul (charRootTwo σ δ ‖ξ‖))).div_const
      (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖) using 1
    ring

lemma hasDerivAt_solKernelOne {n : ℕ} (σ δ t : ℝ) (ξ : Space n) :
    HasDerivAt (fun s ↦ solKernelOne σ δ s ξ) (solKernelOneDeriv σ δ t ξ) t := by
  classical
  dsimp only [solKernelOne, solKernelOneDeriv]
  split_ifs with hr hl
  · exact hasDerivAt_ofReal_complex t
  · convert (hasDerivAt_ofReal_complex t).mul
      (hasDerivAt_cexp_mul_ofReal (charRootOne σ δ ‖ξ‖) t) using 1
    ring
  · have he1 := hasDerivAt_cexp_mul_ofReal (charRootOne σ δ ‖ξ‖) t
    have he2 := hasDerivAt_cexp_mul_ofReal (charRootTwo σ δ ‖ξ‖) t
    convert (he1.sub he2).div_const (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖) using 1
    ring

/-- First time-derivative identity `∂_t û(t, ξ) = fourierSolDeriv σ δ t û₀ û₁ ξ`. -/
theorem hasDerivAt_fourierSol {n : ℕ} (σ δ t : ℝ) (û₀ û₁ : Space n → ℂ) (ξ : Space n) :
    HasDerivAt (fun s ↦ fourierSol σ δ s û₀ û₁ ξ) (fourierSolDeriv σ δ t û₀ û₁ ξ) t := by
  dsimp only [fourierSol, fourierSolDeriv]
  exact ((hasDerivAt_solKernelZero σ δ t ξ).mul_const _).add
    ((hasDerivAt_solKernelOne σ δ t ξ).mul_const _)

/-- Second-order frequency ODE `∂_t² û + |ξ|^{2δ} ∂_t û + |ξ|^{2σ} û = 0` for `σ, δ > 0`. -/
theorem hasDerivAt_fourierSolDeriv {n : ℕ} {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (t : ℝ) (û₀ û₁ : Space n → ℂ) (ξ : Space n) :
    HasDerivAt (fun s ↦ fourierSolDeriv σ δ s û₀ û₁ ξ)
      (-((‖ξ‖ ^ (2 * δ) : ℝ) : ℂ) * fourierSolDeriv σ δ t û₀ û₁ ξ -
        ((‖ξ‖ ^ (2 * σ) : ℝ) : ℂ) * fourierSol σ δ t û₀ û₁ ξ) t := by
  classical
  dsimp only [fourierSol, fourierSolDeriv, solKernelZero, solKernelOne,
    solKernelZeroDeriv, solKernelOneDeriv]
  split_ifs with hr hl
  · simp only [hr, Real.zero_rpow (by positivity : 2 * δ ≠ 0),
      Real.zero_rpow (by positivity : 2 * σ ≠ 0), Complex.ofReal_zero, neg_zero, zero_mul,
      one_mul, sub_zero, zero_add]
    exact hasDerivAt_const t (û₁ ξ)
  · have hr_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hr)
    have hq1 := charRootOne_quad (σ := σ) (δ := δ) hr_pos
    have hexp := hasDerivAt_cexp_mul_ofReal (charRootOne σ δ ‖ξ‖) t
    have hlin1 : HasDerivAt (fun s : ℝ ↦ -(charRootOne σ δ ‖ξ‖ ^ 2) * (s : ℂ))
        (-(charRootOne σ δ ‖ξ‖ ^ 2)) t := by
      simpa using (hasDerivAt_ofReal_complex t).const_mul (-(charRootOne σ δ ‖ξ‖ ^ 2))
    have hlin2 : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + charRootOne σ δ ‖ξ‖ * (s : ℂ))
        (charRootOne σ δ ‖ξ‖) t := by
      simpa using ((hasDerivAt_ofReal_complex t).const_mul (charRootOne σ δ ‖ξ‖)).const_add 1
    have hsum_eq : (2 : ℂ) * charRootOne σ δ ‖ξ‖ + ((‖ξ‖ ^ (2 * δ) : ℝ) : ℂ) = 0 := by
      have h1 : charRootOne σ δ ‖ξ‖ + charRootTwo σ δ ‖ξ‖ = -((‖ξ‖ ^ (2 * δ) : ℝ) : ℂ) := by
        dsimp only [charRootOne, charRootTwo]; ring
      rw [← hl] at h1
      linear_combination h1
    convert ((hlin1.mul hexp).mul_const (û₀ ξ)).add ((hlin2.mul hexp).mul_const (û₁ ξ)) using 1
    linear_combination
      (charRootOne σ δ ‖ξ‖ * (t : ℂ) * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) * û₀ ξ -
        (t : ℂ) * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) * û₁ ξ -
        Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) * û₀ ξ) * hq1 +
      (Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) *
        (charRootOne σ δ ‖ξ‖ * û₀ ξ - û₁ ξ)) * hsum_eq
  · have hr_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hr)
    have hq1 := charRootOne_quad (σ := σ) (δ := δ) hr_pos
    have hq2 := charRootTwo_quad (σ := σ) (δ := δ) hr_pos
    have he1 := hasDerivAt_cexp_mul_ofReal (charRootOne σ δ ‖ξ‖) t
    have he2 := hasDerivAt_cexp_mul_ofReal (charRootTwo σ δ ‖ξ‖) t
    have hd0 : HasDerivAt
        (fun s : ℝ ↦ (charRootOne σ δ ‖ξ‖ * charRootTwo σ δ ‖ξ‖ *
            Complex.exp (charRootTwo σ δ ‖ξ‖ * (s : ℂ)) -
          charRootTwo σ δ ‖ξ‖ * charRootOne σ δ ‖ξ‖ *
            Complex.exp (charRootOne σ δ ‖ξ‖ * (s : ℂ))) /
          (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖))
        ((charRootOne σ δ ‖ξ‖ * charRootTwo σ δ ‖ξ‖ *
            (Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) * charRootTwo σ δ ‖ξ‖) -
          charRootTwo σ δ ‖ξ‖ * charRootOne σ δ ‖ξ‖ *
            (Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) * charRootOne σ δ ‖ξ‖)) /
          (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖)) t :=
      ((he2.const_mul _).sub (he1.const_mul _)).div_const _
    have hd1 : HasDerivAt
        (fun s : ℝ ↦ (charRootOne σ δ ‖ξ‖ * Complex.exp (charRootOne σ δ ‖ξ‖ * (s : ℂ)) -
          charRootTwo σ δ ‖ξ‖ * Complex.exp (charRootTwo σ δ ‖ξ‖ * (s : ℂ))) /
          (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖))
        ((charRootOne σ δ ‖ξ‖ *
            (Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) * charRootOne σ δ ‖ξ‖) -
          charRootTwo σ δ ‖ξ‖ *
            (Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) * charRootTwo σ δ ‖ξ‖)) /
          (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖)) t :=
      ((he1.const_mul _).sub (he2.const_mul _)).div_const _
    convert (hd0.mul_const (û₀ ξ)).add (hd1.mul_const (û₁ ξ)) using 1
    have hdiff_ne : charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖ ≠ 0 := sub_ne_zero.mpr hl
    field_simp [hdiff_ne]
    linear_combination
      (charRootTwo σ δ ‖ξ‖ * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) * û₀ ξ -
        Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) * û₁ ξ) * hq1 +
      (-charRootOne σ δ ‖ξ‖ * Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) * û₀ ξ +
        Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) * û₁ ξ) * hq2

end CharacteristicRootsAndODE

section FrequencyAsymptotics

/-- Low-frequency cutoff `r₀ = (1 / 8)^{1 / (2(σ - 2δ))} ∈ (0, 1)` ensuring `4 r^{2σ} ≤ r^{4δ} / 2`
for `0 < r ≤ r₀` when `0 < 2δ < σ`. -/
def lowFreqCutoff (σ δ : ℝ) : ℝ :=
  (1 / 8 : ℝ) ^ (1 / (2 * (σ - 2 * δ)))

lemma lowFreqCutoff_pos (σ δ : ℝ) : 0 < lowFreqCutoff σ δ :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma lowFreqCutoff_lt_one {σ δ : ℝ} (h2δ : 2 * δ < σ) : lowFreqCutoff σ δ < 1 := by
  dsimp only [lowFreqCutoff]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

lemma disc_pos_of_le_lowFreqCutoff {σ δ r : ℝ} (h2δ : 2 * δ < σ)
    (hr_pos : 0 < r) (hr_le : r ≤ lowFreqCutoff σ δ) :
    r ^ (4 * δ) / 2 ≤ r ^ (4 * δ) - 4 * r ^ (2 * σ) := by
  have h1 : r ^ (2 * (σ - 2 * δ)) ≤ 1 / 8 := by
    calc r ^ (2 * (σ - 2 * δ))
        ≤ lowFreqCutoff σ δ ^ (2 * (σ - 2 * δ)) :=
          Real.rpow_le_rpow hr_pos.le hr_le (by positivity)
      _ = 1 / 8 := by
          dsimp only [lowFreqCutoff]
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity), Real.rpow_one]
  have h2 : r ^ (2 * σ) = r ^ (4 * δ) * r ^ (2 * (σ - 2 * δ)) := by
    rw [← Real.rpow_add hr_pos]
    congr 1; ring
  rw [h2]
  nlinarith [Real.rpow_pos_of_pos hr_pos (4 * δ)]

/-- **Low-frequency characteristic root bounds** (Equation (3.2a)): for `0 < 2δ < σ` and
`0 < r ≤ r₀`, the roots `λ₁(r), λ₂(r)` are strictly real and satisfy
`λ₁(r) - λ₂(r) ∈ [r^{2δ} / √2, r^{2δ}]`, `λ₁(r) ∈ [-2 r^{2(σ - δ)}, -r^{2(σ - δ)}]`,
and `λ₂(r) ∈ [-r^{2δ}, -r^{2δ} / 2]`. -/
lemma charRoot_lowFreq_bounds {σ δ r : ℝ} (h2δ : 2 * δ < σ)
    (hr_pos : 0 < r) (hr_le : r ≤ lowFreqCutoff σ δ) :
    ∃ D : ℝ,
      r ^ (2 * δ) / Real.sqrt 2 ≤ D ∧ D ≤ r ^ (2 * δ) ∧
      charRootOne σ δ r = (((-r ^ (2 * δ) + D) / 2 : ℝ) : ℂ) ∧
      charRootTwo σ δ r = (((-r ^ (2 * δ) - D) / 2 : ℝ) : ℂ) ∧
      -2 * r ^ (2 * (σ - δ)) ≤ (-r ^ (2 * δ) + D) / 2 ∧
      (-r ^ (2 * δ) + D) / 2 ≤ -r ^ (2 * (σ - δ)) ∧
      -r ^ (2 * δ) ≤ (-r ^ (2 * δ) - D) / 2 ∧
      (-r ^ (2 * δ) - D) / 2 ≤ -r ^ (2 * δ) / 2 := by
  have hdisc_low := disc_pos_of_le_lowFreqCutoff h2δ hr_pos hr_le
  have hdisc_nonneg : 0 ≤ r ^ (4 * δ) - 4 * r ^ (2 * σ) := by
    linarith [Real.rpow_pos_of_pos hr_pos (4 * δ)]
  set D : ℝ := Real.sqrt (r ^ (4 * δ) - 4 * r ^ (2 * σ))
  have hcpow : Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ) = (D : ℂ) := by
    dsimp only [charDisc, D]
    change (((r ^ (4 * δ) - 4 * r ^ (2 * σ) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (r ^ (4 * δ) - 4 * r ^ (2 * σ)) : ℂ)
    rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow hdisc_nonneg, ← Real.sqrt_eq_rpow]
  have hD_low : r ^ (2 * δ) / Real.sqrt 2 ≤ D := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    have hsq1 : (r ^ (2 * δ)) ^ 2 = r ^ (4 * δ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    have hsq2 : (D * Real.sqrt 2) ^ 2 = (r ^ (4 * δ) - 4 * r ^ (2 * σ)) * 2 := by
      rw [mul_pow, Real.sq_sqrt hdisc_nonneg, Real.sq_sqrt zero_le_two]
    nlinarith [Real.rpow_nonneg hr_pos.le (2 * δ),
      mul_nonneg (Real.sqrt_nonneg (r ^ (4 * δ) - 4 * r ^ (2 * σ))) (Real.sqrt_nonneg 2)]
  have hD_high : D ≤ r ^ (2 * δ) := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hr_pos.le (2 * δ))]
    refine Real.sqrt_le_sqrt ?_
    have hsq1 : (r ^ (2 * δ)) ^ 2 = r ^ (4 * δ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    linarith [Real.rpow_pos_of_pos hr_pos (2 * σ)]
  have hl1_eq : charRootOne σ δ r = (((-r ^ (2 * δ) + D) / 2 : ℝ) : ℂ) := by
    dsimp only [charRootOne]; rw [hcpow]; push_cast; ring
  have hl2_eq : charRootTwo σ δ r = (((-r ^ (2 * δ) - D) / 2 : ℝ) : ℂ) := by
    dsimp only [charRootTwo]; rw [hcpow]; push_cast; ring
  have hprod : ((-r ^ (2 * δ) + D) / 2) * ((-r ^ (2 * δ) - D) / 2) = r ^ (2 * σ) := by
    have hDsq : D ^ 2 = r ^ (4 * δ) - 4 * r ^ (2 * σ) := Real.sq_sqrt hdisc_nonneg
    have hsq1 : (r ^ (2 * δ)) ^ 2 = r ^ (4 * δ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    linarith [show ((-r ^ (2 * δ) + D) / 2) * ((-r ^ (2 * δ) - D) / 2) =
      ((r ^ (2 * δ)) ^ 2 - D ^ 2) / 4 by ring]
  have hden_pos : 0 < r ^ (2 * δ) + D := by
    linarith [Real.rpow_pos_of_pos hr_pos (2 * δ), Real.sqrt_nonneg (r ^ (4 * δ) - 4 * r ^ (2 * σ))]
  have hl1_neg_expr : (-r ^ (2 * δ) + D) / 2 = -(2 * r ^ (2 * σ) / (r ^ (2 * δ) + D)) := by
    have h1 : (-r ^ (2 * δ) + D) / 2 * (-(r ^ (2 * δ) + D) / 2) = r ^ (2 * σ) := by linarith
    field_simp [hden_pos.ne']
    linarith
  have hr_split : r ^ (2 * σ) = r ^ (2 * δ) * r ^ (2 * (σ - δ)) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hl1_upp : (-r ^ (2 * δ) + D) / 2 ≤ -r ^ (2 * (σ - δ)) := by
    rw [hl1_neg_expr, neg_le_neg_iff, le_div_iff₀ hden_pos, hr_split]
    nlinarith [Real.rpow_pos_of_pos hr_pos (2 * (σ - δ))]
  have hl1_low : -2 * r ^ (2 * (σ - δ)) ≤ (-r ^ (2 * δ) + D) / 2 := by
    rw [hl1_neg_expr]
    have hle : 2 * r ^ (2 * σ) / (r ^ (2 * δ) + D) ≤ 2 * r ^ (2 * (σ - δ)) := by
      rw [div_le_iff₀ hden_pos, hr_split]
      have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
      nlinarith [Real.rpow_pos_of_pos hr_pos (2 * (σ - δ))]
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_low
  refine ⟨D, hD_low, hD_high, hl1_eq, hl2_eq, hl1_low, hl1_upp, by linarith, by linarith⟩

private lemma charRoot_lowFreq_diff {σ δ r : ℝ} (h2δ : 2 * δ < σ)
    (hr_pos : 0 < r) (hr_le : r ≤ lowFreqCutoff σ δ) :
    ∃ D : ℝ,
      0 < D ∧
      r ^ (2 * δ) / Real.sqrt 2 ≤ D ∧ D ≤ r ^ (2 * δ) ∧
      charRootOne σ δ r ≠ charRootTwo σ δ r ∧
      charRootOne σ δ r - charRootTwo σ δ r = (D : ℂ) ∧
      charRootOne σ δ r = (((-r ^ (2 * δ) + D) / 2 : ℝ) : ℂ) ∧
      charRootTwo σ δ r = (((-r ^ (2 * δ) - D) / 2 : ℝ) : ℂ) ∧
      -2 * r ^ (2 * (σ - δ)) ≤ (-r ^ (2 * δ) + D) / 2 ∧
      (-r ^ (2 * δ) + D) / 2 ≤ -r ^ (2 * (σ - δ)) ∧
      -r ^ (2 * δ) ≤ (-r ^ (2 * δ) - D) / 2 ∧
      (-r ^ (2 * δ) - D) / 2 ≤ -r ^ (2 * δ) / 2 := by
  obtain ⟨D, hD_low, hD_high, hl1_eq, hl2_eq, hl1_low, hl1_upp, hl2_low, hl2_upp⟩ :=
    charRoot_lowFreq_bounds h2δ hr_pos hr_le
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_low
  have hl_ne : charRootOne σ δ r ≠ charRootTwo σ δ r := by
    intro h
    have hsub := congrArg Complex.re (sub_eq_zero.mpr h)
    rw [hl1_eq, hl2_eq] at hsub
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hsub
    linarith
  have hdiff_eq : charRootOne σ δ r - charRootTwo σ δ r = (D : ℂ) := by
    rw [hl1_eq, hl2_eq]; push_cast; ring
  exact ⟨D, hD_pos, hD_low, hD_high, hl_ne, hdiff_eq, hl1_eq, hl2_eq,
    hl1_low, hl1_upp, hl2_low, hl2_upp⟩

private lemma solKernel_lowFreq_decomp {n : ℕ} {σ δ t : ℝ} (h2δ : 2 * δ < σ)
    (ht : 0 ≤ t) {ξ : Space n} (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ≤ lowFreqCutoff σ δ) :
    ∃ D : ℝ,
      0 < D ∧
      ‖ξ‖ ^ (2 * δ) / Real.sqrt 2 ≤ D ∧
      -2 * ‖ξ‖ ^ (2 * (σ - δ)) ≤ (-‖ξ‖ ^ (2 * δ) + D) / 2 ∧
      (-‖ξ‖ ^ (2 * δ) + D) / 2 ≤ -‖ξ‖ ^ (2 * (σ - δ)) ∧
      -‖ξ‖ ^ (2 * δ) ≤ (-‖ξ‖ ^ (2 * δ) - D) / 2 ∧
      (-‖ξ‖ ^ (2 * δ) - D) / 2 ≤ -‖ξ‖ ^ (2 * δ) / 2 ∧
      ‖Complex.exp ((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) * (t : ℂ))‖ ≤
        Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) ∧
      ‖Complex.exp ((((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) * (t : ℂ))‖ ≤
        Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) ∧
      solKernelZero σ δ t ξ =
        (((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) *
            Complex.exp ((((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) * (t : ℂ)) -
          (((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) *
            Complex.exp ((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) * (t : ℂ))) / (D : ℂ)) ∧
      solKernelOne σ δ t ξ =
        ((Complex.exp ((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) * (t : ℂ)) -
          Complex.exp ((((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) * (t : ℂ))) / (D : ℂ)) ∧
      solKernelOneDeriv σ δ t ξ =
        (((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) *
            Complex.exp ((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) * (t : ℂ)) -
          (((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) *
            Complex.exp ((((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) * (t : ℂ))) / (D : ℂ)) := by
  have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  obtain ⟨D, hD_pos, hD_low, _, hl_ne, hdiff_eq, hl1_eq, hl2_eq,
      hl1_low, hl1_upp, hl2_low, hl2_upp⟩ :=
    charRoot_lowFreq_diff h2δ hr_pos hξ
  have hexp_re : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * (t : ℂ))‖ = Real.exp (x * t) := fun x ↦ by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal]
  classical
  refine ⟨D, hD_pos, hD_low, hl1_low, hl1_upp, hl2_low, hl2_upp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hexp_re]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rw [hexp_re]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · dsimp only [solKernelZero]
    simp only [norm_ne_zero_iff.mpr hξ0, hl_ne, ↓reduceIte]
    rw [hdiff_eq, hl1_eq, hl2_eq]
  · dsimp only [solKernelOne]
    simp only [norm_ne_zero_iff.mpr hξ0, hl_ne, ↓reduceIte]
    rw [hdiff_eq, hl1_eq, hl2_eq]
  · dsimp only [solKernelOneDeriv]
    simp only [norm_ne_zero_iff.mpr hξ0, hl_ne, ↓reduceIte]
    rw [hdiff_eq, hl1_eq, hl2_eq]

/-- **Low-frequency bound for `|ξ|^a K₀(t, ξ)`** (Equation (3.2a) / Section 3, `u₀` terms with
`i = 0`). -/
lemma norm_solKernelZero_lowFreq {n : ℕ} {σ δ a t : ℝ} (h2δ : 2 * δ < σ)
    (ht : 0 ≤ t) {ξ : Space n} (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ≤ lowFreqCutoff σ δ) :
    ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ‖ ≤
      2 * Real.sqrt 2 *
          (‖ξ‖ ^ (a + 2 * (σ - 2 * δ)) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) +
        Real.sqrt 2 * (‖ξ‖ ^ a * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t)) := by
  have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  obtain ⟨D, hD_pos, hD_low, hl1_low, hl1_upp, hl2_low, hl2_upp, hexp1, hexp2, hker, _, _⟩ :=
    solKernel_lowFreq_decomp h2δ ht hξ0 hξ
  rw [hker]
  have h1_bound : ‖(((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) *
      Complex.exp ((((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) * (t : ℂ))‖ ≤
      2 * ‖ξ‖ ^ (2 * (σ - δ)) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    exact mul_le_mul (by linarith) hexp2 (norm_nonneg _) (by positivity)
  have h2_bound : ‖(((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) *
      Complex.exp ((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) * (t : ℂ))‖ ≤
      ‖ξ‖ ^ (2 * δ) * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    exact mul_le_mul (by linarith) hexp1 (norm_nonneg _) (by positivity)
  have hnum : ‖(((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) *
      Complex.exp ((((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) * (t : ℂ)) -
      (((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) *
        Complex.exp ((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) * (t : ℂ))) / (D : ℂ))‖ ≤
      (2 * ‖ξ‖ ^ (2 * (σ - δ)) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) +
        ‖ξ‖ ^ (2 * δ) * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t)) /
        (‖ξ‖ ^ (2 * δ) / Real.sqrt 2) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD_pos]
    exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add h1_bound h2_bound))
      (by positivity) hD_low
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
  calc ‖ξ‖ ^ a * _
      ≤ ‖ξ‖ ^ a * ((2 * ‖ξ‖ ^ (2 * (σ - δ)) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) +
          ‖ξ‖ ^ (2 * δ) * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t)) /
          (‖ξ‖ ^ (2 * δ) / Real.sqrt 2)) :=
        mul_le_mul_of_nonneg_left hnum (Real.rpow_nonneg hr_pos.le _)
    _ = 2 * Real.sqrt 2 *
          ((‖ξ‖ ^ a * ‖ξ‖ ^ (2 * (σ - δ)) / ‖ξ‖ ^ (2 * δ)) *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) +
        Real.sqrt 2 *
          ((‖ξ‖ ^ a * ‖ξ‖ ^ (2 * δ) / ‖ξ‖ ^ (2 * δ)) *
            Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t)) := by
        field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, (Real.rpow_pos_of_pos hr_pos (2 * δ)).ne']
    _ = _ := by
        have hp1 : ‖ξ‖ ^ a * ‖ξ‖ ^ (2 * (σ - δ)) / ‖ξ‖ ^ (2 * δ) =
            ‖ξ‖ ^ (a + 2 * (σ - 2 * δ)) := by
          rw [← Real.rpow_add hr_pos, ← Real.rpow_sub hr_pos]
          congr 1; ring
        have hp2 : ‖ξ‖ ^ a * ‖ξ‖ ^ (2 * δ) / ‖ξ‖ ^ (2 * δ) = ‖ξ‖ ^ a :=
          mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr_pos (2 * δ)).ne'
        rw [hp1, hp2]

/-- **Low-frequency bound for `|ξ|^a ∂_t K₀(t, ξ)`** (Equation (3.2a) / Section 3, `u₀` terms with
`i = 1`). -/
lemma norm_solKernelZeroDeriv_lowFreq {n : ℕ} {σ δ a t : ℝ} (h2δ : 2 * δ < σ)
    (ht : 0 ≤ t) {ξ : Space n} (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ≤ lowFreqCutoff σ δ) :
    ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ‖ ≤
      Real.sqrt 2 *
          (‖ξ‖ ^ (a + 2 * (σ - δ)) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) +
        Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * (σ - δ)) * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t)) := by
  have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  obtain ⟨D, hD_pos, hD_low, _, hl_ne, hdiff_eq, hl1_eq, hl2_eq, _, hl1_upp, _, hl2_upp⟩ :=
    charRoot_lowFreq_diff h2δ hr_pos hξ
  have hprod_eq : charRootOne σ δ ‖ξ‖ * charRootTwo σ δ ‖ξ‖ = ((‖ξ‖ ^ (2 * σ) : ℝ) : ℂ) :=
    charRoot_mul hr_pos
  classical
  dsimp only [solKernelZeroDeriv]
  simp only [norm_ne_zero_iff.mpr hξ0, hl_ne, ↓reduceIte, hdiff_eq]
  have hnum_eq : charRootOne σ δ ‖ξ‖ * charRootTwo σ δ ‖ξ‖ *
        Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
      charRootTwo σ δ ‖ξ‖ * charRootOne σ δ ‖ξ‖ *
        Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) =
      ((‖ξ‖ ^ (2 * σ) : ℝ) : ℂ) *
        (Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
          Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))) := by
    calc _ = (charRootOne σ δ ‖ξ‖ * charRootTwo σ δ ‖ξ‖) *
            (Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
              Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))) := by ring
      _ = _ := by rw [hprod_eq]
  rw [hnum_eq, hl1_eq, hl2_eq]
  set l₁r : ℝ := (-‖ξ‖ ^ (2 * δ) + D) / 2
  set l₂r : ℝ := (-‖ξ‖ ^ (2 * δ) - D) / 2
  have hexp_re : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * (t : ℂ))‖ = Real.exp (x * t) := fun x ↦ by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal]
  have hsub_bound : ‖Complex.exp ((l₂r : ℂ) * (t : ℂ)) - Complex.exp ((l₁r : ℂ) * (t : ℂ))‖ ≤
      Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) + Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) := by
    refine (norm_sub_le _ _).trans ?_
    rw [hexp_re, hexp_re]
    exact add_le_add (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_le_exp.mpr (by nlinarith))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
    norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hr_pos _), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hD_pos]
  calc ‖ξ‖ ^ a * (‖ξ‖ ^ (2 * σ) *
          ‖Complex.exp ((l₂r : ℂ) * (t : ℂ)) - Complex.exp ((l₁r : ℂ) * (t : ℂ))‖ / D)
      ≤ ‖ξ‖ ^ a * (‖ξ‖ ^ (2 * σ) *
          (Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) + Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t)) /
          (‖ξ‖ ^ (2 * δ) / Real.sqrt 2)) := by
        gcongr
    _ = Real.sqrt 2 * ((‖ξ‖ ^ a * ‖ξ‖ ^ (2 * σ) / ‖ξ‖ ^ (2 * δ)) *
          Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) +
        Real.sqrt 2 * ((‖ξ‖ ^ a * ‖ξ‖ ^ (2 * σ) / ‖ξ‖ ^ (2 * δ)) *
          Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t)) := by
        field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, (Real.rpow_pos_of_pos hr_pos (2 * δ)).ne']
    _ = _ := by
        have hp : ‖ξ‖ ^ a * ‖ξ‖ ^ (2 * σ) / ‖ξ‖ ^ (2 * δ) = ‖ξ‖ ^ (a + 2 * (σ - δ)) := by
          rw [← Real.rpow_add hr_pos, ← Real.rpow_sub hr_pos]
          congr 1; ring
        rw [hp]

/-- **Low-frequency bound for `|ξ|^a K₁(t, ξ)`** (Equation (3.2a) / Section 3, `u₁` terms with
`i = 0`). -/
lemma norm_solKernelOne_lowFreq {n : ℕ} {σ δ a t : ℝ} (h2δ : 2 * δ < σ)
    (ht : 0 ≤ t) {ξ : Space n} (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ≤ lowFreqCutoff σ δ) :
    ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ‖ ≤
      Real.sqrt 2 * (‖ξ‖ ^ a * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) * ‖ξ‖ ^ (-2 * δ)) +
        Real.sqrt 2 * (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) * ‖ξ‖ ^ (-2 * δ)) := by
  have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  obtain ⟨D, hD_pos, hD_low, _, _, _, _, hexp1, hexp2, _, hker, _⟩ :=
    solKernel_lowFreq_decomp h2δ ht hξ0 hξ
  rw [hker]
  have hsub_bound : ‖Complex.exp ((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) * (t : ℂ)) -
      Complex.exp ((((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) * (t : ℂ))‖ ≤
      Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) + Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) :=
    (norm_sub_le _ _).trans (add_le_add hexp1 hexp2)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD_pos]
  calc ‖ξ‖ ^ a * _
      ≤ ‖ξ‖ ^ a *
          ((Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) + Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) /
            (‖ξ‖ ^ (2 * δ) / Real.sqrt 2)) := by
        gcongr
    _ = Real.sqrt 2 * (‖ξ‖ ^ a * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) * (‖ξ‖ ^ (2 * δ))⁻¹) +
        Real.sqrt 2 *
          (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) * (‖ξ‖ ^ (2 * δ))⁻¹) := by
        field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, (Real.rpow_pos_of_pos hr_pos (2 * δ)).ne']
    _ = _ := by
        rw [← Real.rpow_neg hr_pos.le, show -(2 * δ) = -2 * δ by ring]

/-- **Low-frequency bound for `|ξ|^a ∂_t K₁(t, ξ)`** (Equation (3.2a) / Section 3, `u₁` terms with
`i = 1`). -/
lemma norm_solKernelOneDeriv_lowFreq {n : ℕ} {σ δ a t : ℝ} (h2δ : 2 * δ < σ)
    (ht : 0 ≤ t) {ξ : Space n} (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ≤ lowFreqCutoff σ δ) :
    ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ‖ ≤
      2 * Real.sqrt 2 *
          (‖ξ‖ ^ (a + 2 * (σ - δ)) * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) * ‖ξ‖ ^ (-2 * δ)) +
        Real.sqrt 2 *
          (‖ξ‖ ^ (a + 2 * δ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) * ‖ξ‖ ^ (-2 * δ)) := by
  have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  obtain ⟨D, hD_pos, hD_low, hl1_low, hl1_upp, hl2_low, hl2_upp, hexp1, hexp2, _, _, hker⟩ :=
    solKernel_lowFreq_decomp h2δ ht hξ0 hξ
  rw [hker]
  have h1_bound : ‖(((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) *
      Complex.exp ((((-‖ξ‖ ^ (2 * δ) + D) / 2 : ℝ) : ℂ) * (t : ℂ))‖ ≤
      2 * ‖ξ‖ ^ (2 * (σ - δ)) * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    exact mul_le_mul (by linarith) hexp1 (norm_nonneg _) (by positivity)
  have h2_bound : ‖(((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) *
      Complex.exp ((((-‖ξ‖ ^ (2 * δ) - D) / 2 : ℝ) : ℂ) * (t : ℂ))‖ ≤
      ‖ξ‖ ^ (2 * δ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    exact mul_le_mul (by linarith) hexp2 (norm_nonneg _) (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD_pos]
  calc ‖ξ‖ ^ a * _
      ≤ ‖ξ‖ ^ a * ((2 * ‖ξ‖ ^ (2 * (σ - δ)) * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) +
          ‖ξ‖ ^ (2 * δ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) /
          (‖ξ‖ ^ (2 * δ) / Real.sqrt 2)) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h1_bound h2_bound)
    _ = 2 * Real.sqrt 2 *
          ((‖ξ‖ ^ a * ‖ξ‖ ^ (2 * (σ - δ))) *
            Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) * (‖ξ‖ ^ (2 * δ))⁻¹) +
        Real.sqrt 2 *
          ((‖ξ‖ ^ a * ‖ξ‖ ^ (2 * δ)) *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) * (‖ξ‖ ^ (2 * δ))⁻¹) := by
        field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, (Real.rpow_pos_of_pos hr_pos (2 * δ)).ne']
    _ = _ := by
        rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos, ← Real.rpow_neg hr_pos.le,
          show -(2 * δ) = -2 * δ by ring]

/-- **High-frequency characteristic root bounds** (Equation (3.2b)): for `0 < 2δ < σ` and `r ≥ 1`,
`Re λ_{1,2}(r) = -r^{2δ} / 2 ≤ -1 / 2`, `|λ_{1,2}(r)| = r^σ`, and
`|λ₁(r) - λ₂(r)| ≥ √3 r^σ`. -/
lemma charRoot_highFreq_bounds {σ δ r : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hr : 1 ≤ r) :
    ∃ ω : ℝ,
      Real.sqrt 3 * r ^ σ ≤ ω ∧
      charRootOne σ δ r = ((-r ^ (2 * δ) / 2 : ℝ) : ℂ) + ((ω / 2 : ℝ) : ℂ) * Complex.I ∧
      charRootTwo σ δ r = ((-r ^ (2 * δ) / 2 : ℝ) : ℂ) - ((ω / 2 : ℝ) : ℂ) * Complex.I ∧
      ‖charRootOne σ δ r‖ = r ^ σ ∧
      ‖charRootTwo σ δ r‖ = r ^ σ ∧
      (charRootOne σ δ r).re ≤ -(1 / 2 : ℝ) ∧
      (charRootTwo σ δ r).re ≤ -(1 / 2 : ℝ) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hrpow_le : r ^ (4 * δ) ≤ r ^ (2 * σ) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hneg_disc : 0 ≤ 4 * r ^ (2 * σ) - r ^ (4 * δ) := by
    linarith [Real.rpow_pos_of_pos hr_pos (2 * σ)]
  set ω : ℝ := Real.sqrt (4 * r ^ (2 * σ) - r ^ (4 * δ))
  have hcpow : Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ) = (ω : ℂ) * Complex.I := by
    have hdisc_eq : charDisc σ δ r = -(((4 * r ^ (2 * σ) - r ^ (4 * δ)) : ℝ) : ℂ) := by
      dsimp only [charDisc]; push_cast; ring
    rw [hdisc_eq]
    change (-(((4 * r ^ (2 * σ) - r ^ (4 * δ)) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (ω : ℂ) * Complex.I
    rw [Complex.cpow_def_of_ne_zero (by
      rw [neg_ne_zero, Complex.ofReal_ne_zero]
      linarith [Real.rpow_pos_of_pos hr_pos (2 * σ)])]
    have hpos_val : 0 < 4 * r ^ (2 * σ) - r ^ (4 * δ) := by
      linarith [Real.rpow_pos_of_pos hr_pos (2 * σ)]
    have hlog : Complex.log (-(((4 * r ^ (2 * σ) - r ^ (4 * δ)) : ℝ) : ℂ)) =
        (Real.log (4 * r ^ (2 * σ) - r ^ (4 * δ)) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [← Complex.ofReal_neg]
      apply Complex.ext
      · rw [Complex.log_re, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hpos_val,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
        ring
      · rw [Complex.log_im, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hpos_val),
          Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
        ring
    rw [hlog, add_mul, Complex.exp_add]
    have hexp1 : Complex.exp ((Real.log (4 * r ^ (2 * σ) - r ^ (4 * δ)) : ℂ) * (1 / 2 : ℂ)) =
        (ω : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hpos_val,
        ← Real.sqrt_eq_rpow]
    have hexp2 : Complex.exp ((Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
      have : (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by ring
      rw [this, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      simp
    rw [hexp1, hexp2]
  have hl1_eq :
      charRootOne σ δ r = ((-r ^ (2 * δ) / 2 : ℝ) : ℂ) + ((ω / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [charRootOne]; rw [hcpow]; push_cast; ring
  have hl2_eq :
      charRootTwo σ δ r = ((-r ^ (2 * δ) / 2 : ℝ) : ℂ) - ((ω / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [charRootTwo]; rw [hcpow]; push_cast; ring
  have hω_low : Real.sqrt 3 * r ^ σ ≤ ω := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hr_pos.le σ), ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have hsq : (r ^ σ) ^ 2 = r ^ (2 * σ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    linarith
  have hnorm_sq : (-r ^ (2 * δ) / 2) ^ 2 + (ω / 2) ^ 2 = (r ^ σ) ^ 2 := by
    have hωsq : ω ^ 2 = 4 * r ^ (2 * σ) - r ^ (4 * δ) := Real.sq_sqrt hneg_disc
    have hsq4 : (r ^ (2 * δ)) ^ 2 = r ^ (4 * δ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    have hsq2 : (r ^ σ) ^ 2 = r ^ (2 * σ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    linarith [show (-r ^ (2 * δ) / 2) ^ 2 + (ω / 2) ^ 2 =
      ((r ^ (2 * δ)) ^ 2 + ω ^ 2) / 4 by ring]
  have hnorm1 : ‖charRootOne σ δ r‖ = r ^ σ := by
    rw [hl1_eq, ← Real.sqrt_sq (Real.rpow_nonneg hr_pos.le σ), Complex.norm_def,
      Complex.normSq_add_mul_I, hnorm_sq]
  have hnorm2 : ‖charRootTwo σ δ r‖ = r ^ σ := by
    rw [hl2_eq, sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg,
      ← Real.sqrt_sq (Real.rpow_nonneg hr_pos.le σ), Complex.norm_def,
      Complex.normSq_add_mul_I]
    simp only [neg_sq]
    rw [hnorm_sq]
  have hr2δ : 1 ≤ r ^ (2 * δ) := Real.one_le_rpow hr (by positivity)
  have hre1 : (charRootOne σ δ r).re ≤ -(1 / 2 : ℝ) := by
    rw [hl1_eq]; simp; linarith
  have hre2 : (charRootTwo σ δ r).re ≤ -(1 / 2 : ℝ) := by
    rw [hl2_eq]; simp; linarith
  refine ⟨ω, hω_low, hl1_eq, hl2_eq, hnorm1, hnorm2, hre1, hre2⟩

/-- **High-frequency Sobolev exponential decay for `u₀` kernels** (Equation (3.2b) & line 314):
for `0 < 2δ < σ`, `a ≥ 0`, `i ∈ {0, 1}`, `t ≥ 0`, and `‖ξ‖ ≥ 1`, both `|ξ|^a K₀(t, ξ)` (`i = 0`)
and `|ξ|^a ∂_t K₀(t, ξ)` (`i = 1`) are bounded by `(2 / √3) (1 + ‖ξ‖²)^{(a + iσ)/2} e^{-t/2}`. -/
lemma norm_solKernelZero_highFreq {n : ℕ} {σ δ a t : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < σ)
    (ha : 0 ≤ a) (ht : 0 ≤ t) {ξ : Space n} (hξ : 1 ≤ ‖ξ‖) :
    ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ‖ ≤
      (2 / Real.sqrt 3) * sobolevWeight a ξ * Real.exp (-(1 / 2 : ℝ) * t) ∧
    ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ‖ ≤
      (2 / Real.sqrt 3) * sobolevWeight (a + σ) ξ * Real.exp (-(1 / 2 : ℝ) * t) := by
  have hr_pos : 0 < ‖ξ‖ := zero_lt_one.trans_le hξ
  obtain ⟨ω, hω_low, hl1_eq, hl2_eq, hn1, hn2, hre1, hre2⟩ :=
    charRoot_highFreq_bounds hδ h2δ hξ
  have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) hω_low
  have hl_ne : charRootOne σ δ ‖ξ‖ ≠ charRootTwo σ δ ‖ξ‖ := by
    intro h
    have him := congrArg Complex.im (sub_eq_zero.mpr h)
    rw [hl1_eq, hl2_eq] at him
    simp at him
    linarith
  have hdiff_norm : ‖charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖‖ = ω := by
    have hdiff : charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖ = (ω : ℂ) * Complex.I := by
      rw [hl1_eq, hl2_eq]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hω_pos]
  have he1 : ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have he2 : ‖Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hσ_pos : 0 < σ := by linarith
  classical
  refine ⟨?_, ?_⟩
  · dsimp only [solKernelZero]
    simp only [norm_ne_zero_iff.mpr (norm_pos_iff.mp hr_pos), hl_ne, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
      norm_div, hdiff_norm]
    have hnum : ‖charRootOne σ δ ‖ξ‖ * Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
        charRootTwo σ δ ‖ξ‖ * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ ≤
        2 * ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t) := by
      calc _ ≤ ‖charRootOne σ δ ‖ξ‖‖ * ‖Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ +
            ‖charRootTwo σ δ ‖ξ‖‖ * ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ := by
              simpa [norm_mul] using norm_sub_le
                (charRootOne σ δ ‖ξ‖ * Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)))
                (charRootTwo σ δ ‖ξ‖ * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)))
        _ ≤ ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t) + ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t) := by
              rw [hn1, hn2]; gcongr
        _ = 2 * ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t) := by ring
    calc ‖ξ‖ ^ a * (‖charRootOne σ δ ‖ξ‖ * Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
          charRootTwo σ δ ‖ξ‖ * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ / ω)
        ≤ ‖ξ‖ ^ a * ((2 * ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t)) / (Real.sqrt 3 * ‖ξ‖ ^ σ)) := by
          gcongr
      _ = (2 / Real.sqrt 3) * ‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * t) := by
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3),
            (Real.rpow_pos_of_pos hr_pos σ).ne']
      _ ≤ (2 / Real.sqrt 3) * sobolevWeight a ξ * Real.exp (-(1 / 2 : ℝ) * t) := by
          gcongr
          exact norm_rpow_le_sobolevWeight ha le_rfl ξ
  · dsimp only [solKernelZeroDeriv]
    simp only [norm_ne_zero_iff.mpr (norm_pos_iff.mp hr_pos), hl_ne, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
      norm_div, hdiff_norm]
    have hnum : ‖charRootOne σ δ ‖ξ‖ * charRootTwo σ δ ‖ξ‖ *
          Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
        charRootTwo σ δ ‖ξ‖ * charRootOne σ δ ‖ξ‖ *
          Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ ≤
        2 * (‖ξ‖ ^ σ * ‖ξ‖ ^ σ) * Real.exp (-(1 / 2 : ℝ) * t) := by
      calc _ ≤ ‖charRootOne σ δ ‖ξ‖‖ * ‖charRootTwo σ δ ‖ξ‖‖ *
              ‖Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ +
            ‖charRootTwo σ δ ‖ξ‖‖ * ‖charRootOne σ δ ‖ξ‖‖ *
              ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ := by
              simpa [norm_mul] using norm_sub_le
                (charRootOne σ δ ‖ξ‖ * charRootTwo σ δ ‖ξ‖ *
                  Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)))
                (charRootTwo σ δ ‖ξ‖ * charRootOne σ δ ‖ξ‖ *
                  Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)))
        _ ≤ ‖ξ‖ ^ σ * ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t) +
            ‖ξ‖ ^ σ * ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t) := by
              rw [hn1, hn2]; gcongr
        _ = 2 * (‖ξ‖ ^ σ * ‖ξ‖ ^ σ) * Real.exp (-(1 / 2 : ℝ) * t) := by ring
    calc ‖ξ‖ ^ a * (‖charRootOne σ δ ‖ξ‖ * charRootTwo σ δ ‖ξ‖ *
          Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
        charRootTwo σ δ ‖ξ‖ * charRootOne σ δ ‖ξ‖ *
          Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ / ω)
        ≤ ‖ξ‖ ^ a * ((2 * (‖ξ‖ ^ σ * ‖ξ‖ ^ σ) * Real.exp (-(1 / 2 : ℝ) * t)) /
          (Real.sqrt 3 * ‖ξ‖ ^ σ)) := by
          gcongr
      _ = (2 / Real.sqrt 3) * (‖ξ‖ ^ a * ‖ξ‖ ^ σ) * Real.exp (-(1 / 2 : ℝ) * t) := by
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3),
            (Real.rpow_pos_of_pos hr_pos σ).ne']
      _ ≤ (2 / Real.sqrt 3) * sobolevWeight (a + σ) ξ * Real.exp (-(1 / 2 : ℝ) * t) := by
          rw [← Real.rpow_add hr_pos]
          gcongr
          exact norm_rpow_le_sobolevWeight (by positivity) le_rfl ξ

/-- **High-frequency Sobolev exponential decay for `u₁` kernels** (Equation (3.2b) & line 314):
for `0 < 2δ < σ`, `a ≥ 0`, `t ≥ 0`, and `‖ξ‖ ≥ 1`, `|ξ|^a K₁(t, ξ)` is bounded by
`(2 / √3) (1 + ‖ξ‖²)^{\max\{a - σ, 0\}/2} e^{-t/2}` and `|ξ|^a ∂_t K₁(t, ξ)` is bounded by
`(2 / √3) (1 + ‖ξ‖²)^{a/2} e^{-t/2}`. -/
lemma norm_solKernelOne_highFreq {n : ℕ} {σ δ a t : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < σ)
    (ha : 0 ≤ a) (ht : 0 ≤ t) {ξ : Space n} (hξ : 1 ≤ ‖ξ‖) :
    ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ‖ ≤
      (2 / Real.sqrt 3) * sobolevWeight (max (a - σ) 0) ξ * Real.exp (-(1 / 2 : ℝ) * t) ∧
    ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ‖ ≤
      (2 / Real.sqrt 3) * sobolevWeight a ξ * Real.exp (-(1 / 2 : ℝ) * t) := by
  have hr_pos : 0 < ‖ξ‖ := zero_lt_one.trans_le hξ
  obtain ⟨ω, hω_low, hl1_eq, hl2_eq, hn1, hn2, hre1, hre2⟩ :=
    charRoot_highFreq_bounds hδ h2δ hξ
  have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) hω_low
  have hl_ne : charRootOne σ δ ‖ξ‖ ≠ charRootTwo σ δ ‖ξ‖ := by
    intro h
    have him := congrArg Complex.im (sub_eq_zero.mpr h)
    rw [hl1_eq, hl2_eq] at him
    simp at him
    linarith
  have hdiff_norm : ‖charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖‖ = ω := by
    have hdiff : charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖ = (ω : ℂ) * Complex.I := by
      rw [hl1_eq, hl2_eq]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hω_pos]
  have he1 : ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have he2 : ‖Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  classical
  refine ⟨?_, ?_⟩
  · dsimp only [solKernelOne]
    simp only [norm_ne_zero_iff.mpr (norm_pos_iff.mp hr_pos), hl_ne, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
      norm_div, hdiff_norm]
    have hnum : ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
        Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ ≤
        2 * Real.exp (-(1 / 2 : ℝ) * t) := by
      calc _ ≤ ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ +
            ‖Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ := norm_sub_le _ _
        _ ≤ Real.exp (-(1 / 2 : ℝ) * t) + Real.exp (-(1 / 2 : ℝ) * t) := add_le_add he1 he2
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * t) := by ring
    calc ‖ξ‖ ^ a * (‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
          Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ / ω)
        ≤ ‖ξ‖ ^ a * ((2 * Real.exp (-(1 / 2 : ℝ) * t)) / (Real.sqrt 3 * ‖ξ‖ ^ σ)) := by
          gcongr
      _ = (2 / Real.sqrt 3) * (‖ξ‖ ^ (a - σ)) * Real.exp (-(1 / 2 : ℝ) * t) := by
          rw [Real.rpow_sub hr_pos]
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3),
            (Real.rpow_pos_of_pos hr_pos σ).ne']
      _ ≤ (2 / Real.sqrt 3) * sobolevWeight (max (a - σ) 0) ξ * Real.exp (-(1 / 2 : ℝ) * t) := by
          gcongr
          calc ‖ξ‖ ^ (a - σ) ≤ ‖ξ‖ ^ (max (a - σ) 0) :=
                Real.rpow_le_rpow_of_exponent_le hξ (le_max_left _ _)
            _ ≤ sobolevWeight (max (a - σ) 0) ξ :=
                norm_rpow_le_sobolevWeight (le_max_right _ _) le_rfl ξ
  · dsimp only [solKernelOneDeriv]
    simp only [norm_ne_zero_iff.mpr (norm_pos_iff.mp hr_pos), hl_ne, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
      norm_div, hdiff_norm]
    have hnum : ‖charRootOne σ δ ‖ξ‖ * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
        charRootTwo σ δ ‖ξ‖ * Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ ≤
        2 * ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t) := by
      calc _ ≤ ‖charRootOne σ δ ‖ξ‖‖ * ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ +
            ‖charRootTwo σ δ ‖ξ‖‖ * ‖Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ := by
              simpa [norm_mul] using norm_sub_le
                (charRootOne σ δ ‖ξ‖ * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)))
                (charRootTwo σ δ ‖ξ‖ * Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)))
        _ ≤ ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t) + ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t) := by
              rw [hn1, hn2]; gcongr
        _ = 2 * ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t) := by ring
    calc ‖ξ‖ ^ a * (‖charRootOne σ δ ‖ξ‖ * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
          charRootTwo σ δ ‖ξ‖ * Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ / ω)
        ≤ ‖ξ‖ ^ a * ((2 * ‖ξ‖ ^ σ * Real.exp (-(1 / 2 : ℝ) * t)) / (Real.sqrt 3 * ‖ξ‖ ^ σ)) := by
          gcongr
      _ = (2 / Real.sqrt 3) * ‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * t) := by
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3),
            (Real.rpow_pos_of_pos hr_pos σ).ne']
      _ ≤ (2 / Real.sqrt 3) * sobolevWeight a ξ * Real.exp (-(1 / 2 : ℝ) * t) := by
          gcongr
          exact norm_rpow_le_sobolevWeight ha le_rfl ξ

end FrequencyAsymptotics

end Papers.arxiv_2106_12342

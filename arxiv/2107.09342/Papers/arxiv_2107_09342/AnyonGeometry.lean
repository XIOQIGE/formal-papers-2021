module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09342.AnyonWavefunction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Anyon Berry Geometry, Potentials, and Momentum Derivatives

This module formalizes the momentum-space Berry connection, Berry curvature, Fubini-Study quantum
metric tensor, exact vs. printed dispersion potentials, and componentwise momentum derivatives of
the relativistic Jackiw-Nair anyon wavefunction (`arXiv:2107.09342v2`,
`EPL_clean.tex:229-260, 296-318`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open Complex Real

/-! ## Berry Connection, Curvature, Quantum Metric, and Potentials -/

/-- Momentum-space Berry connection `x`-component `-(E λ + m) p_y / (E m (E + m))`. -/
def berryConnX (lam m px py : ℝ) : ℝ :=
  -(energy2D m px py * lam + m) * py / (energy2D m px py * m * (energy2D m px py + m))

theorem berryConnX_def : berryConnX = fun lam m px py ↦ -(energy2D m px py * lam + m) * py /
    (energy2D m px py * m * (energy2D m px py + m)) := by funext _ _ _ _; rw [berryConnX]

@[simp] theorem berryConnX_apply (lam m px py : ℝ) : berryConnX lam m px py =
    -(energy2D m px py * lam + m) * py / (energy2D m px py * m * (energy2D m px py + m)) := by
  rw [berryConnX]

/-- Momentum-space Berry connection `y`-component `(E λ + m) p_x / (E m (E + m))`. -/
def berryConnY (lam m px py : ℝ) : ℝ :=
  (energy2D m px py * lam + m) * px / (energy2D m px py * m * (energy2D m px py + m))

theorem berryConnY_def : berryConnY = fun lam m px py ↦ (energy2D m px py * lam + m) * px /
    (energy2D m px py * m * (energy2D m px py + m)) := by funext _ _ _ _; rw [berryConnY]

@[simp] theorem berryConnY_apply (lam m px py : ℝ) : berryConnY lam m px py =
    (energy2D m px py * lam + m) * px / (energy2D m px py * m * (energy2D m px py + m)) := by
  rw [berryConnY]

/-- Momentum-space Berry curvature `F_{xy} = ∂_x A_y - ∂_y A_x = (λ E² + m²) / (m E³)`. -/
def berryCurvatureXY (lam m px py : ℝ) : ℝ :=
  (lam * energy2D m px py ^ 2 + m ^ 2) / (m * energy2D m px py ^ 3)

theorem berryCurvatureXY_def : berryCurvatureXY = fun lam m px py ↦
    (lam * energy2D m px py ^ 2 + m ^ 2) / (m * energy2D m px py ^ 3) := by
  funext _ _ _ _; rw [berryCurvatureXY]

@[simp] theorem berryCurvatureXY_apply (lam m px py : ℝ) : berryCurvatureXY lam m px py =
    (lam * energy2D m px py ^ 2 + m ^ 2) / (m * energy2D m px py ^ 3) := by
  rw [berryCurvatureXY]

/-- Fubini-Study quantum metric `g_{xx} = (λ E² + m²)(m² + p_y²) / (2 m² E⁴)`. -/
def quantumMetricXX (lam m px py : ℝ) : ℝ :=
  (lam * energy2D m px py ^ 2 + m ^ 2) * (m ^ 2 + py ^ 2) / (2 * m ^ 2 * energy2D m px py ^ 4)

theorem quantumMetricXX_def : quantumMetricXX = fun lam m px py ↦
    (lam * energy2D m px py ^ 2 + m ^ 2) * (m ^ 2 + py ^ 2) /
      (2 * m ^ 2 * energy2D m px py ^ 4) := by
  funext _ _ _ _; rw [quantumMetricXX]

@[simp] theorem quantumMetricXX_apply (lam m px py : ℝ) : quantumMetricXX lam m px py =
    (lam * energy2D m px py ^ 2 + m ^ 2) * (m ^ 2 + py ^ 2) /
      (2 * m ^ 2 * energy2D m px py ^ 4) := by
  rw [quantumMetricXX]

/-- Fubini-Study quantum metric `g_{yy} = (λ E² + m²)(m² + p_x²) / (2 m² E⁴)`. -/
def quantumMetricYY (lam m px py : ℝ) : ℝ :=
  (lam * energy2D m px py ^ 2 + m ^ 2) * (m ^ 2 + px ^ 2) / (2 * m ^ 2 * energy2D m px py ^ 4)

theorem quantumMetricYY_def : quantumMetricYY = fun lam m px py ↦
    (lam * energy2D m px py ^ 2 + m ^ 2) * (m ^ 2 + px ^ 2) /
      (2 * m ^ 2 * energy2D m px py ^ 4) := by
  funext _ _ _ _; rw [quantumMetricYY]

@[simp] theorem quantumMetricYY_apply (lam m px py : ℝ) : quantumMetricYY lam m px py =
    (lam * energy2D m px py ^ 2 + m ^ 2) * (m ^ 2 + px ^ 2) /
      (2 * m ^ 2 * energy2D m px py ^ 4) := by
  rw [quantumMetricYY]

/-- Off-diagonal quantum metric `g_{xy} = -(λ E² + m²) p_x p_y / (2 m² E⁴)`. -/
def quantumMetricXY (lam m px py : ℝ) : ℝ :=
  -(lam * energy2D m px py ^ 2 + m ^ 2) * px * py / (2 * m ^ 2 * energy2D m px py ^ 4)

theorem quantumMetricXY_def : quantumMetricXY = fun lam m px py ↦
    -(lam * energy2D m px py ^ 2 + m ^ 2) * px * py / (2 * m ^ 2 * energy2D m px py ^ 4) := by
  funext _ _ _ _; rw [quantumMetricXY]

@[simp] theorem quantumMetricXY_apply (lam m px py : ℝ) : quantumMetricXY lam m px py =
    -(lam * energy2D m px py ^ 2 + m ^ 2) * px * py / (2 * m ^ 2 * energy2D m px py ^ 4) := by
  rw [quantumMetricXY]

/-- Radial quantum metric component `g_{rr} = (λ E² + m²) / (2 E⁴)`. -/
def quantumMetricRR (lam m p : ℝ) : ℝ :=
  (lam * energy2D m p 0 ^ 2 + m ^ 2) / (2 * energy2D m p 0 ^ 4)

theorem quantumMetricRR_def : quantumMetricRR = fun lam m p ↦
    (lam * energy2D m p 0 ^ 2 + m ^ 2) / (2 * energy2D m p 0 ^ 4) := by
  funext _ _ _; rw [quantumMetricRR]

@[simp] theorem quantumMetricRR_apply (lam m p : ℝ) : quantumMetricRR lam m p =
    (lam * energy2D m p 0 ^ 2 + m ^ 2) / (2 * energy2D m p 0 ^ 4) := by
  rw [quantumMetricRR]

/-- Angular quantum metric component `g_{θθ} = p² (λ E² + m²) / (2 m² E²)`. -/
def quantumMetricThetaTheta (lam m p : ℝ) : ℝ :=
  p ^ 2 * (lam * energy2D m p 0 ^ 2 + m ^ 2) / (2 * m ^ 2 * energy2D m p 0 ^ 2)

theorem quantumMetricThetaTheta_def : quantumMetricThetaTheta = fun lam m p ↦
    p ^ 2 * (lam * energy2D m p 0 ^ 2 + m ^ 2) / (2 * m ^ 2 * energy2D m p 0 ^ 2) := by
  funext _ _ _; rw [quantumMetricThetaTheta]

@[simp] theorem quantumMetricThetaTheta_apply (lam m p : ℝ) : quantumMetricThetaTheta lam m p =
    p ^ 2 * (lam * energy2D m p 0 ^ 2 + m ^ 2) / (2 * m ^ 2 * energy2D m p 0 ^ 2) := by
  rw [quantumMetricThetaTheta]

/-- Exact radial quantum-geometry potential `g_xx + g_yy + A_x² + A_y²`. -/
def truePotentialRP (lam m p : ℝ) : ℝ :=
  let E := energy2D m p 0
  (lam * E ^ 2 + m ^ 2) * (E ^ 2 + m ^ 2) / (2 * m ^ 2 * E ^ 4) +
    (E * lam + m) ^ 2 * (E - m) / (E ^ 2 * m ^ 2 * (E + m))

theorem truePotentialRP_def : truePotentialRP = fun lam m p ↦
    let E := energy2D m p 0
    (lam * E ^ 2 + m ^ 2) * (E ^ 2 + m ^ 2) / (2 * m ^ 2 * E ^ 4) +
      (E * lam + m) ^ 2 * (E - m) / (E ^ 2 * m ^ 2 * (E + m)) := by
  funext _ _ _; rw [truePotentialRP]

@[simp] theorem truePotentialRP_apply (lam m p : ℝ) : truePotentialRP lam m p =
    let E := energy2D m p 0
    (lam * E ^ 2 + m ^ 2) * (E ^ 2 + m ^ 2) / (2 * m ^ 2 * E ^ 4) +
      (E * lam + m) ^ 2 * (E - m) / (E ^ 2 * m ^ 2 * (E + m)) := by
  rw [truePotentialRP]

/-- True radial potential multiplying `‖v_rad p‖²` inside `π ∫_0^∞ p (...) dp` for
`Δx²` and `Δy²`. Equal to `truePotentialRP lam m p = (1 / 2) * paperPotentialRP lam m p`. -/
def truePotentialXY (lam m p : ℝ) : ℝ := truePotentialRP lam m p

theorem truePotentialXY_def : truePotentialXY = truePotentialRP := by
  funext _ _ _; rw [truePotentialXY]

@[simp] theorem truePotentialXY_apply (lam m p : ℝ) :
    truePotentialXY lam m p = truePotentialRP lam m p := by
  rw [truePotentialXY]

/-- Printed radial potential in the paper's radial dispersion formula
(`EPL_clean.tex:298-299, 305-306`). -/
def paperPotentialRP (lam m p : ℝ) : ℝ :=
  let E := energy2D m p 0
  (-p ^ 2) / E ^ 4 + lam * (1 / E ^ 2 + (2 * lam + 1) / m ^ 2) -
    4 * (lam - 1) * (E - m) * (E * lam + m) / (E * m * p ^ 2)

theorem paperPotentialRP_def : paperPotentialRP = fun lam m p ↦
    let E := energy2D m p 0
    (-p ^ 2) / E ^ 4 + lam * (1 / E ^ 2 + (2 * lam + 1) / m ^ 2) -
      4 * (lam - 1) * (E - m) * (E * lam + m) / (E * m * p ^ 2) := by
  funext _ _ _; rw [paperPotentialRP]

@[simp] theorem paperPotentialRP_apply (lam m p : ℝ) : paperPotentialRP lam m p =
    let E := energy2D m p 0
    (-p ^ 2) / E ^ 4 + lam * (1 / E ^ 2 + (2 * lam + 1) / m ^ 2) -
      4 * (lam - 1) * (E - m) * (E * lam + m) / (E * m * p ^ 2) := by
  rw [paperPotentialRP]

/-- Printed Cartesian `x`-dispersion potential in the paper's noncommutative formula
(`EPL_clean.tex:231-232`). -/
def paperPotentialXY (lam m px py : ℝ) : ℝ :=
  let E := energy2D m px py
  let pSq := px ^ 2 + py ^ 2
  1 / (2 * pSq ^ 2) * (pSq * px ^ 2 * (m ^ 2 + lam * E ^ 2) / E ^ 4 +
    (pSq - px ^ 2) * (3 + 4 * lam * (lam - 2) + 4 * (lam - 1) * (m / E - lam * E / m) +
      lam * (1 + 2 * lam) * pSq / m ^ 2))

theorem paperPotentialXY_def : paperPotentialXY = fun lam m px py ↦
    let E := energy2D m px py
    let pSq := px ^ 2 + py ^ 2
    1 / (2 * pSq ^ 2) * (pSq * px ^ 2 * (m ^ 2 + lam * E ^ 2) / E ^ 4 +
      (pSq - px ^ 2) * (3 + 4 * lam * (lam - 2) + 4 * (lam - 1) * (m / E - lam * E / m) +
        lam * (1 + 2 * lam) * pSq / m ^ 2)) := by
  funext _ _ _ _; rw [paperPotentialXY]

@[simp] theorem paperPotentialXY_apply (lam m px py : ℝ) : paperPotentialXY lam m px py =
    let E := energy2D m px py
    let pSq := px ^ 2 + py ^ 2
    1 / (2 * pSq ^ 2) * (pSq * px ^ 2 * (m ^ 2 + lam * E ^ 2) / E ^ 4 +
      (pSq - px ^ 2) * (3 + 4 * lam * (lam - 2) + 4 * (lam - 1) * (m / E - lam * E / m) +
        lam * (1 + 2 * lam) * pSq / m ^ 2)) := by
  rw [paperPotentialXY]

/-- Printed radial `x`/`y`-dispersion potential in the paper's radial formula
(`EPL_clean.tex:241-242`). -/
def paperPotentialXYRadial (lam m p : ℝ) : ℝ :=
  let E := energy2D m p 0
  1 / 2 * ((m ^ 2 + lam * E ^ 2) / E ^ 4 + 1 / p ^ 2 * (3 + 4 * lam * (lam - 2) +
    4 * (lam - 1) * (m / E - lam * E / m) + lam * (1 + 2 * lam) * p ^ 2 / m ^ 2))

theorem paperPotentialXYRadial_def : paperPotentialXYRadial = fun lam m p ↦
    let E := energy2D m p 0
    1 / 2 * ((m ^ 2 + lam * E ^ 2) / E ^ 4 + 1 / p ^ 2 * (3 + 4 * lam * (lam - 2) +
      4 * (lam - 1) * (m / E - lam * E / m) + lam * (1 + 2 * lam) * p ^ 2 / m ^ 2)) := by
  funext _ _ _; rw [paperPotentialXYRadial]

@[simp] theorem paperPotentialXYRadial_apply (lam m p : ℝ) : paperPotentialXYRadial lam m p =
    let E := energy2D m p 0
    1 / 2 * ((m ^ 2 + lam * E ^ 2) / E ^ 4 + 1 / p ^ 2 * (3 + 4 * lam * (lam - 2) +
      4 * (lam - 1) * (m / E - lam * E / m) + lam * (1 + 2 * lam) * p ^ 2 / m ^ 2)) := by
  rw [paperPotentialXYRadial]

/-! ## Componentwise Derivatives of `energy2D`, `spinOneVector`, and `anyonWavefunction` -/

/-- For `m > 0` and `(px, py) ≠ (0, 0)`, the kinetic energy gap `E - m` is strictly positive. -/
theorem energy2D_sub_m_pos {m : ℝ} (hm : 0 < m) {px py : ℝ} (hp : ¬(px = 0 ∧ py = 0)) :
    0 < energy2D m px py - m := by
  have hpp : 0 < px ^ 2 + py ^ 2 := by rcases not_and_or.mp hp with h | h <;> positivity
  nlinarith [px_sq_add_py_sq_eq_energy2D_sub_mul_add m px py, energy2D_add_pos hm px py]

private lemma hasDerivAt_energy2D_along {m : ℝ} (hm : 0 < m) {fx fy : ℝ → ℝ} {dpx dpy t : ℝ}
    (hx : HasDerivAt fx dpx t) (hy : HasDerivAt fy dpy t) :
    HasDerivAt (fun s ↦ energy2D m (fx s) (fy s))
      ((fx t * dpx + fy t * dpy) / energy2D m (fx t) (fy t)) t := by
  have hx2 : HasDerivAt (fun s ↦ fx s ^ 2) (2 * fx t * dpx) t := by
    convert hx.pow 2 using 1; ring
  have hy2 : HasDerivAt (fun s ↦ fy s ^ 2) (2 * fy t * dpy) t := by
    convert hy.pow 2 using 1; ring
  have hE0 : √(m ^ 2 + fx t ^ 2 + fy t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [energy2D_def]
  convert ((hx2.const_add (m ^ 2)).add hy2).sqrt
    (by dsimp only [Pi.add_apply]; positivity) using 1
  dsimp only [Pi.add_apply]; field_simp

/-- Partial `p_x`-derivative of `energy2D m px py`: `∂_x E = p_x / E`. -/
theorem hasDerivAt_energy2D_x {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    HasDerivAt (fun x ↦ energy2D m x py) (px / energy2D m px py) px := by
  simpa using hasDerivAt_energy2D_along hm (hasDerivAt_id px) (hasDerivAt_const px py)

/-- Partial `p_y`-derivative of `energy2D m px py`: `∂_y E = p_y / E`. -/
theorem hasDerivAt_energy2D_y {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    HasDerivAt (fun y ↦ energy2D m px y) (py / energy2D m px py) py := by
  simpa using hasDerivAt_energy2D_along hm (hasDerivAt_const py px) (hasDerivAt_id py)

/-- Directional derivative of `spinOneVector m px py a` along `(dpx, dpy)`. -/
def spinOneVectorDerivDir (m px py dpx dpy : ℝ) (a : Fin 3) : ℂ :=
  let E : ℂ := (energy2D m px py : ℂ)
  let z : ℂ := (px : ℂ) + I * (py : ℂ)
  let dz : ℂ := (dpx : ℂ) + I * (dpy : ℂ)
  let rdot : ℂ := ((px * dpx + py * dpy : ℝ) : ℂ)
  let dF0 : ℂ := (dz * E ^ 2 - z * rdot) / ((√2 : ℂ) * E ^ 3)
  let dFp : ℂ := z * (2 * dz * E ^ 2 * (E + m) - z * rdot * (2 * E + m)) /
    ((√2 : ℂ) * E ^ 3 * (E + m) ^ 2)
  let dFm : ℂ := -((m : ℂ) * rdot) / ((√2 : ℂ) * E ^ 3)
  match a with
  | 0 => dF0
  | 1 => (1 / 2 : ℂ) * (dFp + dFm)
  | 2 => (-I / 2 : ℂ) * (dFp - dFm)

theorem spinOneVectorDerivDir_def :
    spinOneVectorDerivDir = fun (m px py dpx dpy : ℝ) (a : Fin 3) ↦
    let E : ℂ := (energy2D m px py : ℂ)
    let z : ℂ := (px : ℂ) + I * (py : ℂ)
    let dz : ℂ := (dpx : ℂ) + I * (dpy : ℂ)
    let rdot : ℂ := ((px * dpx + py * dpy : ℝ) : ℂ)
    let dF0 : ℂ := (dz * E ^ 2 - z * rdot) / ((√2 : ℂ) * E ^ 3)
    let dFp : ℂ := z * (2 * dz * E ^ 2 * (E + m) - z * rdot * (2 * E + m)) /
      ((√2 : ℂ) * E ^ 3 * (E + m) ^ 2)
    let dFm : ℂ := -((m : ℂ) * rdot) / ((√2 : ℂ) * E ^ 3)
    match a with
    | 0 => dF0
    | 1 => (1 / 2 : ℂ) * (dFp + dFm)
    | 2 => (-I / 2 : ℂ) * (dFp - dFm) := by
  funext m px py dpx dpy a; rfl

@[simp] theorem spinOneVectorDerivDir_zero (m px py dpx dpy : ℝ) :
    spinOneVectorDerivDir m px py dpx dpy 0 =
      (((dpx : ℂ) + I * (dpy : ℂ)) * (energy2D m px py : ℂ) ^ 2 -
        ((px : ℂ) + I * (py : ℂ)) * ((px * dpx + py * dpy : ℝ) : ℂ)) /
        ((√2 : ℂ) * (energy2D m px py : ℂ) ^ 3) := by
  rw [spinOneVectorDerivDir]

@[simp] theorem spinOneVectorDerivDir_one (m px py dpx dpy : ℝ) :
    spinOneVectorDerivDir m px py dpx dpy 1 =
      let E : ℂ := (energy2D m px py : ℂ)
      let z : ℂ := (px : ℂ) + I * (py : ℂ)
      let dz : ℂ := (dpx : ℂ) + I * (dpy : ℂ)
      let rdot : ℂ := ((px * dpx + py * dpy : ℝ) : ℂ)
      (1 / 2 : ℂ) * (z * (2 * dz * E ^ 2 * (E + m) - z * rdot * (2 * E + m)) /
        ((√2 : ℂ) * E ^ 3 * (E + m) ^ 2) + -((m : ℂ) * rdot) / ((√2 : ℂ) * E ^ 3)) := by
  rw [spinOneVectorDerivDir]

@[simp] theorem spinOneVectorDerivDir_two (m px py dpx dpy : ℝ) :
    spinOneVectorDerivDir m px py dpx dpy 2 =
      let E : ℂ := (energy2D m px py : ℂ)
      let z : ℂ := (px : ℂ) + I * (py : ℂ)
      let dz : ℂ := (dpx : ℂ) + I * (dpy : ℂ)
      let rdot : ℂ := ((px * dpx + py * dpy : ℝ) : ℂ)
      (-I / 2 : ℂ) * (z * (2 * dz * E ^ 2 * (E + m) - z * rdot * (2 * E + m)) /
        ((√2 : ℂ) * E ^ 3 * (E + m) ^ 2) - -((m : ℂ) * rdot) / ((√2 : ℂ) * E ^ 3)) := by
  rw [spinOneVectorDerivDir]

/-- Exact `p_x`-derivative of the spin-1 polarization vector `F^a(p)`. -/
def spinOneVectorDerivX (m px py : ℝ) (a : Fin 3) : ℂ :=
  spinOneVectorDerivDir m px py 1 0 a

theorem spinOneVectorDerivX_def : spinOneVectorDerivX = fun m px py a ↦
    let E : ℂ := (energy2D m px py : ℂ); let z : ℂ := (px : ℂ) + I * (py : ℂ)
    let dF0 : ℂ := (E ^ 2 - z * (px : ℂ)) / ((√2 : ℂ) * E ^ 3)
    let dFp : ℂ := z * (2 * E ^ 2 * (E + m) - z * (px : ℂ) * (2 * E + m)) /
      ((√2 : ℂ) * E ^ 3 * (E + m) ^ 2)
    let dFm : ℂ := -((m : ℂ) * (px : ℂ)) / ((√2 : ℂ) * E ^ 3)
    match a with
    | 0 => dF0
    | 1 => (1 / 2 : ℂ) * (dFp + dFm)
    | 2 => (-I / 2 : ℂ) * (dFp - dFm) := by
  funext m px py a; rw [spinOneVectorDerivX]; fin_cases a <;> simp [spinOneVectorDerivDir]

@[simp] theorem spinOneVectorDerivX_apply (m px py : ℝ) (a : Fin 3) :
    spinOneVectorDerivX m px py a = spinOneVectorDerivDir m px py 1 0 a := by
  rw [spinOneVectorDerivX]

/-- Exact `p_y`-derivative of the spin-1 polarization vector `F^a(p)`. -/
def spinOneVectorDerivY (m px py : ℝ) (a : Fin 3) : ℂ :=
  spinOneVectorDerivDir m px py 0 1 a

theorem spinOneVectorDerivY_def : spinOneVectorDerivY = fun m px py a ↦
    let E : ℂ := (energy2D m px py : ℂ); let z : ℂ := (px : ℂ) + I * (py : ℂ)
    let dF0 : ℂ := (I * E ^ 2 - z * (py : ℂ)) / ((√2 : ℂ) * E ^ 3)
    let dFp : ℂ := z * (2 * I * E ^ 2 * (E + m) - z * (py : ℂ) * (2 * E + m)) /
      ((√2 : ℂ) * E ^ 3 * (E + m) ^ 2)
    let dFm : ℂ := -((m : ℂ) * (py : ℂ)) / ((√2 : ℂ) * E ^ 3)
    match a with
    | 0 => dF0
    | 1 => (1 / 2 : ℂ) * (dFp + dFm)
    | 2 => (-I / 2 : ℂ) * (dFp - dFm) := by
  funext m px py a; rw [spinOneVectorDerivY]; fin_cases a <;> simp [spinOneVectorDerivDir]

@[simp] theorem spinOneVectorDerivY_apply (m px py : ℝ) (a : Fin 3) :
    spinOneVectorDerivY m px py a = spinOneVectorDerivDir m px py 0 1 a := by
  rw [spinOneVectorDerivY]

/-- Helicity decomposition of `spinOneVector` components `1` and `2`. -/
theorem spinOneVector_one_two_eq {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    spinOneVector m px py 1 = (1 / 2 : ℂ) * ((((px : ℂ) + I * (py : ℂ)) ^ 2 /
      ((√2 : ℂ) * (energy2D m px py : ℂ) * ((energy2D m px py : ℂ) + m))) +
      (((energy2D m px py : ℂ) + m) / ((√2 : ℂ) * (energy2D m px py : ℂ)))) ∧
    spinOneVector m px py 2 = (-I / 2 : ℂ) * ((((px : ℂ) + I * (py : ℂ)) ^ 2 /
      ((√2 : ℂ) * (energy2D m px py : ℂ) * ((energy2D m px py : ℂ) + m))) -
      (((energy2D m px py : ℂ) + m) / ((√2 : ℂ) * (energy2D m px py : ℂ)))) := by
  have hE0 : (energy2D m px py : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (energy2D_pos hm px py).ne'
  have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by exact_mod_cast (energy2D_add_pos hm px py).ne'
  have hsq : px ^ 2 + py ^ 2 = energy2D m px py ^ 2 - m ^ 2 := by linarith [energy2D_sq m px py]
  constructor <;> [rw [spinOneVector_apply_one hm]; rw [spinOneVector_apply_two hm]] <;>
    (field_simp; apply Complex.ext <;> simp [pow_two] <;> nlinarith)

private lemma sqrt2_complex_ne_zero : (√2 : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)

private lemma hasDerivAt_spinOneVector_along {m : ℝ} (hm : 0 < m) {fx fy : ℝ → ℝ}
    {dpx dpy t : ℝ} (hx : HasDerivAt fx dpx t) (hy : HasDerivAt fy dpy t) (a : Fin 3) :
    HasDerivAt (fun s ↦ spinOneVector m (fx s) (fy s) a)
      (spinOneVectorDerivDir m (fx t) (fy t) dpx dpy a) t := by
  set px := fx t; set py := fy t; set E := energy2D m px py
  have hE0 : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (energy2D_pos hm px py).ne'
  have hEadd : (E : ℂ) + m ≠ 0 := by exact_mod_cast (energy2D_add_pos hm px py).ne'
  have hs2 := sqrt2_complex_ne_zero
  have hE : HasDerivAt (fun s ↦ (energy2D m (fx s) (fy s) : ℂ))
      (((fx t * dpx + fy t * dpy) / energy2D m (fx t) (fy t) : ℝ) : ℂ) t :=
    (hasDerivAt_energy2D_along hm hx hy).ofReal_comp
  have hz : HasDerivAt (fun s ↦ (fx s : ℂ) + I * (fy s : ℂ)) ((dpx : ℂ) + I * (dpy : ℂ)) t :=
    hx.ofReal_comp.add (hy.ofReal_comp.const_mul I)
  have hp : HasDerivAt (fun s ↦ ((fx s : ℂ) + I * (fy s : ℂ)) ^ 2 /
      ((√2 : ℂ) * (energy2D m (fx s) (fy s) : ℂ) * ((energy2D m (fx s) (fy s) : ℂ) + m)))
      (((px : ℂ) + I * (py : ℂ)) * (2 * ((dpx : ℂ) + I * (dpy : ℂ)) * (E : ℂ) ^ 2 *
        ((E : ℂ) + m) - ((px : ℂ) + I * (py : ℂ)) * ((px * dpx + py * dpy : ℝ) : ℂ) *
        (2 * (E : ℂ) + m)) / ((√2 : ℂ) * (E : ℂ) ^ 3 * ((E : ℂ) + m) ^ 2)) t := by
    convert (hz.fun_pow 2).div ((hE.const_mul (√2 : ℂ)).mul (hE.add_const (m : ℂ)))
      (mul_ne_zero (mul_ne_zero hs2 hE0) hEadd) using 1
    dsimp only [E, px, py, Pi.mul_apply]; push_cast; field_simp; ring
  have hm_d : HasDerivAt (fun s ↦ ((energy2D m (fx s) (fy s) : ℂ) + m) /
      ((√2 : ℂ) * (energy2D m (fx s) (fy s) : ℂ)))
      (-((m : ℂ) * ((px * dpx + py * dpy : ℝ) : ℂ)) / ((√2 : ℂ) * (E : ℂ) ^ 3)) t := by
    convert (hE.add_const (m : ℂ)).div (hE.const_mul (√2 : ℂ)) (mul_ne_zero hs2 hE0) using 1
    dsimp only [E, px, py]; push_cast; field_simp; ring
  fin_cases a <;> dsimp [spinOneVectorDerivDir]
  · convert hz.div (hE.const_mul (√2 : ℂ)) (mul_ne_zero hs2 hE0) using 1 <;>
      [exact funext fun s ↦ spinOneVector_apply_zero hm (fx s) (fy s);
        (dsimp only [E, px, py]; push_cast; field_simp)]
  · convert (hp.add hm_d).const_mul (1 / 2 : ℂ) using 1
    exact funext fun s ↦ (spinOneVector_one_two_eq hm (fx s) (fy s)).1
  · convert (hp.sub hm_d).const_mul (-I / 2 : ℂ) using 1
    exact funext fun s ↦ (spinOneVector_one_two_eq hm (fx s) (fy s)).2

/-- Partial `p_x`-derivative of `spinOneVector m px py a` for `0 < m`. -/
theorem hasDerivAt_spinOneVector_x {m : ℝ} (hm : 0 < m) (px py : ℝ) (a : Fin 3) :
    HasDerivAt (fun x : ℝ ↦ spinOneVector m x py a) (spinOneVectorDerivX m px py a) px := by
  rw [spinOneVectorDerivX_apply]
  simpa using hasDerivAt_spinOneVector_along hm (hasDerivAt_id px) (hasDerivAt_const px py) a

/-- Partial `p_y`-derivative of `spinOneVector m px py a` for `0 < m`. -/
theorem hasDerivAt_spinOneVector_y {m : ℝ} (hm : 0 < m) (px py : ℝ) (a : Fin 3) :
    HasDerivAt (fun y : ℝ ↦ spinOneVector m px y a) (spinOneVectorDerivY m px py a) py := by
  rw [spinOneVectorDerivY_apply]
  simpa using hasDerivAt_spinOneVector_along hm (hasDerivAt_const py px) (hasDerivAt_id py) a

/-- Directional derivative of `anyonScalarCoeff lam m px py n` along `(dpx, dpy)`. -/
def anyonScalarCoeffDerivDir (lam m px py dpx dpy : ℝ) (n : ℕ) : ℂ :=
  let E := energy2D m px py
  if 0 < lam then
    if px = 0 ∧ py = 0 then
      if n = 1 then ((dpx : ℂ) + I * (dpy : ℂ)) * ((√(2 * lam) / (2 * m) : ℝ) : ℂ) else 0
    else
      let dZ : ℂ := ((m * (px * dpx + py * dpy) / (E * (E - m) * (E + m)) : ℝ) : ℂ) +
        I * (((px * dpy - py * dpx) / ((E - m) * (E + m)) : ℝ) : ℂ)
      ((n : ℂ) * dZ - ((lam * (px * dpx + py * dpy) / (E * (E + m)) : ℝ) : ℂ)) *
        anyonScalarCoeff lam m px py n
  else 0

theorem anyonScalarCoeffDerivDir_def :
    anyonScalarCoeffDerivDir = fun (lam m px py dpx dpy : ℝ) (n : ℕ) ↦
    let E := energy2D m px py
    if 0 < lam then
      if px = 0 ∧ py = 0 then
        if n = 1 then ((dpx : ℂ) + I * (dpy : ℂ)) * ((√(2 * lam) / (2 * m) : ℝ) : ℂ) else 0
      else
        let dZ : ℂ := ((m * (px * dpx + py * dpy) / (E * (E - m) * (E + m)) : ℝ) : ℂ) +
          I * (((px * dpy - py * dpx) / ((E - m) * (E + m)) : ℝ) : ℂ)
        ((n : ℂ) * dZ - ((lam * (px * dpx + py * dpy) / (E * (E + m)) : ℝ) : ℂ)) *
          anyonScalarCoeff lam m px py n
    else 0 := by
  funext _ _ _ _ _ _ _; rw [anyonScalarCoeffDerivDir]

@[simp] theorem anyonScalarCoeffDerivDir_apply (lam m px py dpx dpy : ℝ) (n : ℕ) :
    anyonScalarCoeffDerivDir lam m px py dpx dpy n =
      let E := energy2D m px py
      if 0 < lam then
        if px = 0 ∧ py = 0 then
          if n = 1 then ((dpx : ℂ) + I * (dpy : ℂ)) * ((√(2 * lam) / (2 * m) : ℝ) : ℂ) else 0
        else
          let dZ : ℂ := ((m * (px * dpx + py * dpy) / (E * (E - m) * (E + m)) : ℝ) : ℂ) +
            I * (((px * dpy - py * dpx) / ((E - m) * (E + m)) : ℝ) : ℂ)
          ((n : ℂ) * dZ - ((lam * (px * dpx + py * dpy) / (E * (E + m)) : ℝ) : ℂ)) *
            anyonScalarCoeff lam m px py n
      else 0 := by
  rw [anyonScalarCoeffDerivDir]

/-- Exact `p_x`-derivative of the scalar mode coefficient `anyonScalarCoeff lam m px py n`. -/
def anyonScalarCoeffDerivX (lam m px py : ℝ) (n : ℕ) : ℂ :=
  anyonScalarCoeffDerivDir lam m px py 1 0 n

theorem anyonScalarCoeffDerivX_def : anyonScalarCoeffDerivX = fun lam m px py (n : ℕ) ↦
    let E := energy2D m px py
    if 0 < lam then
      if px = 0 ∧ py = 0 then
        if n = 1 then ((√(2 * lam) / (2 * m) : ℝ) : ℂ) else 0
      else
        let dZ : ℂ := ((m * px / (E * (E - m) * (E + m)) : ℝ) : ℂ) -
          I * ((py / ((E - m) * (E + m)) : ℝ) : ℂ)
        ((n : ℂ) * dZ - ((lam * px / (E * (E + m)) : ℝ) : ℂ)) * anyonScalarCoeff lam m px py n
    else 0 := by
  funext _ _ _ _ _; rw [anyonScalarCoeffDerivX, anyonScalarCoeffDerivDir]
  simp [mul_one, mul_zero, add_zero, neg_div, mul_neg, sub_eq_add_neg]

@[simp] theorem anyonScalarCoeffDerivX_apply (lam m px py : ℝ) (n : ℕ) :
    anyonScalarCoeffDerivX lam m px py n = anyonScalarCoeffDerivDir lam m px py 1 0 n := by
  rw [anyonScalarCoeffDerivX]

theorem anyonScalarCoeffDerivX_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (m px py : ℝ) (n : ℕ) :
    anyonScalarCoeffDerivX lam m px py n = 0 := by
  rw [anyonScalarCoeffDerivX_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam)

theorem anyonScalarCoeffDerivX_zero {lam : ℝ} (hlam : 0 < lam) (m : ℝ) (n : ℕ) :
    anyonScalarCoeffDerivX lam m 0 0 n = if n = 1 then ((√(2 * lam) / (2 * m) : ℝ) : ℂ) else 0 := by
  rw [anyonScalarCoeffDerivX_def]; simp [hlam]

theorem anyonScalarCoeffDerivX_ne_zero {lam : ℝ} (hlam : 0 < lam) (m : ℝ) {px py : ℝ}
    (hp : ¬(px = 0 ∧ py = 0)) (n : ℕ) : anyonScalarCoeffDerivX lam m px py n =
    let E := energy2D m px py
    let dZ : ℂ := ((m * px / (E * (E - m) * (E + m)) : ℝ) : ℂ) -
      I * ((py / ((E - m) * (E + m)) : ℝ) : ℂ)
    ((n : ℂ) * dZ - ((lam * px / (E * (E + m)) : ℝ) : ℂ)) * anyonScalarCoeff lam m px py n := by
  rw [anyonScalarCoeffDerivX_def]; simp [hlam, hp]

/-- Exact `p_y`-derivative of the scalar mode coefficient `anyonScalarCoeff lam m px py n`. -/
def anyonScalarCoeffDerivY (lam m px py : ℝ) (n : ℕ) : ℂ :=
  anyonScalarCoeffDerivDir lam m px py 0 1 n

theorem anyonScalarCoeffDerivY_def : anyonScalarCoeffDerivY = fun lam m px py (n : ℕ) ↦
    let E := energy2D m px py
    if 0 < lam then
      if px = 0 ∧ py = 0 then
        if n = 1 then I * ((√(2 * lam) / (2 * m) : ℝ) : ℂ) else 0
      else
        let dZ : ℂ := ((m * py / (E * (E - m) * (E + m)) : ℝ) : ℂ) +
          I * ((px / ((E - m) * (E + m)) : ℝ) : ℂ)
        ((n : ℂ) * dZ - ((lam * py / (E * (E + m)) : ℝ) : ℂ)) * anyonScalarCoeff lam m px py n
    else 0 := by
  funext _ _ _ _ _; rw [anyonScalarCoeffDerivY, anyonScalarCoeffDerivDir]
  simp [mul_one, mul_zero, zero_add]

@[simp] theorem anyonScalarCoeffDerivY_apply (lam m px py : ℝ) (n : ℕ) :
    anyonScalarCoeffDerivY lam m px py n = anyonScalarCoeffDerivDir lam m px py 0 1 n := by
  rw [anyonScalarCoeffDerivY]

theorem anyonScalarCoeffDerivY_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (m px py : ℝ) (n : ℕ) :
    anyonScalarCoeffDerivY lam m px py n = 0 := by
  rw [anyonScalarCoeffDerivY_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam)

theorem anyonScalarCoeffDerivY_zero {lam : ℝ} (hlam : 0 < lam) (m : ℝ) (n : ℕ) :
    anyonScalarCoeffDerivY lam m 0 0 n =
      if n = 1 then I * ((√(2 * lam) / (2 * m) : ℝ) : ℂ) else 0 := by
  rw [anyonScalarCoeffDerivY_def]; simp [hlam]

theorem anyonScalarCoeffDerivY_ne_zero {lam : ℝ} (hlam : 0 < lam) (m : ℝ) {px py : ℝ}
    (hp : ¬(px = 0 ∧ py = 0)) (n : ℕ) : anyonScalarCoeffDerivY lam m px py n =
    let E := energy2D m px py
    let dZ : ℂ := ((m * py / (E * (E - m) * (E + m)) : ℝ) : ℂ) +
      I * ((px / ((E - m) * (E + m)) : ℝ) : ℂ)
    ((n : ℂ) * dZ - ((lam * py / (E * (E + m)) : ℝ) : ℂ)) * anyonScalarCoeff lam m px py n := by
  rw [anyonScalarCoeffDerivY_def]; simp [hlam, hp]

private lemma dZ_mul_Z_along {m : ℝ} (hm : 0 < m) {px py : ℝ} (hp : ¬(px = 0 ∧ py = 0))
    (dpx dpy : ℝ) : let E := energy2D m px py
    (((m * (px * dpx + py * dpy) / (E * (E - m) * (E + m)) : ℝ) : ℂ) +
      I * (((px * dpy - py * dpx) / ((E - m) * (E + m)) : ℝ) : ℂ)) *
      (((px : ℂ) + I * (py : ℂ)) / ((E : ℂ) + m)) =
    (((dpx : ℂ) + I * (dpy : ℂ)) * ((E : ℂ) + m) - ((px : ℂ) + I * (py : ℂ)) *
      (((px * dpx + py * dpy) / E : ℝ) : ℂ)) / ((E : ℂ) + m) ^ 2 := by
  have hE0 : (energy2D m px py : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (energy2D_pos hm px py).ne'
  have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by exact_mod_cast (energy2D_add_pos hm px py).ne'
  have hEmC : (energy2D m px py : ℂ) - m ≠ 0 := by exact_mod_cast (energy2D_sub_m_pos hm hp).ne'
  have hE3 : energy2D m px py ^ 3 = energy2D m px py * (m ^ 2 + px ^ 2 + py ^ 2) := by
    rw [← energy2D_sq m px py]; ring
  push_cast; field_simp; apply Complex.ext <;> simp <;> ring_nf <;> simp only [hE3] <;> ring

private lemma hasDerivAt_anyonScalarCoeff_along {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {fx fy : ℝ → ℝ} {dpx dpy t : ℝ} (hx : HasDerivAt fx dpx t) (hy : HasDerivAt fy dpy t)
    (n : ℕ) : HasDerivAt (fun s ↦ anyonScalarCoeff lam m (fx s) (fy s) n)
      (anyonScalarCoeffDerivDir lam m (fx t) (fy t) dpx dpy n) t := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hfn : (fun s ↦ anyonScalarCoeff 0 m (fx s) (fy s) n) =
        fun _ ↦ if n = 0 then 1 else 0 :=
      funext fun s ↦ anyonScalarCoeff_of_nonpos le_rfl m (fx s) (fy s) n
    rw [anyonScalarCoeffDerivDir_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), hfn]
    exact hasDerivAt_const t _
  · set px := fx t; set py := fy t; set E := energy2D m px py
    have hEpos := energy2D_pos hm px py; have hEadd_pos := energy2D_add_pos hm px py
    have hbase_pos : 0 < 2 * m / (E + m) := by positivity
    have hEd := hasDerivAt_energy2D_along hm hx hy
    have hR_real : HasDerivAt (fun s ↦ (2 * m / (energy2D m (fx s) (fy s) + m)) ^ lam)
        (-(lam * ((px * dpx + py * dpy) / E) / (E + m)) * (2 * m / (E + m)) ^ lam) t := by
      have hg : HasDerivAt (fun s ↦ 2 * m / (energy2D m (fx s) (fy s) + m))
          (-(2 * m * ((px * dpx + py * dpy) / E)) / (E + m) ^ 2) t := by
        convert (hasDerivAt_const t (2 * m)).div (hEd.add_const m) hEadd_pos.ne' using 1; ring
      convert hg.rpow_const (p := lam) (Or.inl hbase_pos.ne') using 1
      dsimp only [E, px, py] at hEpos hEadd_pos hbase_pos ⊢
      rw [Real.rpow_sub hbase_pos, Real.rpow_one]
      field_simp [hEpos.ne', hEadd_pos.ne', hm.ne']
    have hnum : HasDerivAt (fun s ↦ (fx s : ℂ) + I * (fy s : ℂ))
        ((dpx : ℂ) + I * (dpy : ℂ)) t := hx.ofReal_comp.add (hy.ofReal_comp.const_mul I)
    have hden : HasDerivAt (fun s ↦ (energy2D m (fx s) (fy s) : ℂ) + m)
        (((px * dpx + py * dpy) / E : ℝ) : ℂ) t := hEd.ofReal_comp.add_const (m : ℂ)
    have hZ1 : HasDerivAt (fun s ↦ ((fx s : ℂ) + I * (fy s : ℂ)) /
        ((energy2D m (fx s) (fy s) : ℂ) + m))
        ((((dpx : ℂ) + I * (dpy : ℂ)) * ((E : ℂ) + m) - ((px : ℂ) + I * (py : ℂ)) *
          (((px * dpx + py * dpy) / E : ℝ) : ℂ)) / ((E : ℂ) + m) ^ 2) t := by
      convert hnum.div hden (by exact_mod_cast hEadd_pos.ne') using 1
    set Gc : ℂ := ((√(Real.Gamma (2 * lam + n) /
      ((Nat.factorial n : ℝ) * Real.Gamma (2 * lam))) : ℝ) : ℂ)
    have hpos_deriv :=
      ((hR_real.ofReal_comp.mul_const Gc).mul (hZ1.fun_pow n)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ anyonScalarCoeff_of_pos hlam_pos m (fx s) (fy s) n)
    rw [anyonScalarCoeffDerivDir_apply]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlam_pos h]
    convert hpos_deriv using 1
    by_cases hp : px = 0 ∧ py = 0
    · have hfx : fx t = 0 := hp.1; have hfy : fy t = 0 := hp.2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]; dsimp only [E, px, py, Gc]; rw [hfx, hfy]
      rcases n with _ | _ | k
      · simp
      · have hE0 : energy2D m 0 0 = m := by rw [energy2D_apply]; simp [Real.sqrt_sq hm.le]
        have hΓ : Real.Gamma (2 * lam + 1) / Real.Gamma (2 * lam) = 2 * lam := by
          rw [Real.Gamma_add_one (by positivity)]
          field_simp [(Real.Gamma_pos_of_pos (by positivity)).ne']
        simp [hE0, hΓ, show 2 * m / (m + m) = 1 by field_simp [hm.ne']; ring]
        field_simp [hm.ne']; ring
      · simp [pow_succ]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), anyonScalarCoeff_of_pos hlam_pos]
      have hE0 : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEpos.ne'
      have hEadd : (E : ℂ) + m ≠ 0 := by exact_mod_cast hEadd_pos.ne'
      rcases n with _ | k
      · simp only [Nat.cast_zero, zero_mul, zero_sub, Nat.zero_sub, pow_zero, mul_one,
          Nat.factorial_zero, Nat.cast_one]
        dsimp only [E, px, py, Gc]; push_cast; field_simp; ring
      · have hdZ := dZ_mul_Z_along hm hp dpx dpy; simp only [Nat.add_sub_cancel]
        rw [pow_succ _ k]; dsimp only [E, px, py, Gc] at hdZ ⊢; rw [← hdZ]; push_cast
        field_simp; ring

/-- Partial `p_x`-derivative of `anyonScalarCoeff lam m px py n` for `0 ≤ λ`, `0 < m`. -/
theorem hasDerivAt_anyonScalarCoeff_x {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) (n : ℕ) : HasDerivAt (fun x : ℝ ↦ anyonScalarCoeff lam m x py n)
      (anyonScalarCoeffDerivX lam m px py n) px := by
  rw [anyonScalarCoeffDerivX_apply]
  simpa using hasDerivAt_anyonScalarCoeff_along hlam hm (hasDerivAt_id' px)
    (hasDerivAt_const px py) n

/-- Partial `p_y`-derivative of `anyonScalarCoeff lam m px py n` for `0 ≤ λ`, `0 < m`. -/
theorem hasDerivAt_anyonScalarCoeff_y {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) (n : ℕ) : HasDerivAt (fun y : ℝ ↦ anyonScalarCoeff lam m px y n)
      (anyonScalarCoeffDerivY lam m px py n) py := by
  rw [anyonScalarCoeffDerivY_apply]
  simpa using hasDerivAt_anyonScalarCoeff_along hlam hm (hasDerivAt_const py px)
    (hasDerivAt_id' py) n

/-- Exact `p_x`-derivative of `anyonWavefunction lam m px py n a`. -/
def anyonWavefunctionDerivX (lam m px py : ℝ) (n : ℕ) (a : Fin 3) : ℂ :=
  anyonScalarCoeffDerivX lam m px py n * spinOneVector m px py a +
    anyonScalarCoeff lam m px py n * spinOneVectorDerivX m px py a

theorem anyonWavefunctionDerivX_def : anyonWavefunctionDerivX = fun lam m px py n a ↦
    anyonScalarCoeffDerivX lam m px py n * spinOneVector m px py a +
      anyonScalarCoeff lam m px py n * spinOneVectorDerivX m px py a := by
  funext _ _ _ _ _ _; rw [anyonWavefunctionDerivX]

@[simp] theorem anyonWavefunctionDerivX_apply (lam m px py : ℝ) (n : ℕ) (a : Fin 3) :
    anyonWavefunctionDerivX lam m px py n a = anyonScalarCoeffDerivX lam m px py n *
      spinOneVector m px py a + anyonScalarCoeff lam m px py n * spinOneVectorDerivX m px py a := by
  rw [anyonWavefunctionDerivX]

/-- Exact `p_y`-derivative of `anyonWavefunction lam m px py n a`. -/
def anyonWavefunctionDerivY (lam m px py : ℝ) (n : ℕ) (a : Fin 3) : ℂ :=
  anyonScalarCoeffDerivY lam m px py n * spinOneVector m px py a +
    anyonScalarCoeff lam m px py n * spinOneVectorDerivY m px py a

theorem anyonWavefunctionDerivY_def : anyonWavefunctionDerivY = fun lam m px py n a ↦
    anyonScalarCoeffDerivY lam m px py n * spinOneVector m px py a +
      anyonScalarCoeff lam m px py n * spinOneVectorDerivY m px py a := by
  funext _ _ _ _ _ _; rw [anyonWavefunctionDerivY]

@[simp] theorem anyonWavefunctionDerivY_apply (lam m px py : ℝ) (n : ℕ) (a : Fin 3) :
    anyonWavefunctionDerivY lam m px py n a = anyonScalarCoeffDerivY lam m px py n *
      spinOneVector m px py a + anyonScalarCoeff lam m px py n * spinOneVectorDerivY m px py a := by
  rw [anyonWavefunctionDerivY]

/-- Partial `p_x`-derivative of `anyonWavefunction lam m px py n a` for `0 ≤ λ`, `0 < m`. -/
theorem hasDerivAt_anyonWavefunction_x {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) (n : ℕ) (a : Fin 3) : HasDerivAt (fun x : ℝ ↦ anyonWavefunction lam m x py n a)
      (anyonWavefunctionDerivX lam m px py n a) px := by
  convert (hasDerivAt_anyonScalarCoeff_x hlam hm px py n).mul
    (hasDerivAt_spinOneVector_x hm px py a) using 1 <;>
    [funext x; rw [anyonWavefunctionDerivX_apply]]
  exact anyonWavefunction_apply lam m _ py n a

/-- Partial `p_y`-derivative of `anyonWavefunction lam m px py n a` for `0 ≤ λ`, `0 < m`. -/
theorem hasDerivAt_anyonWavefunction_y {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) (n : ℕ) (a : Fin 3) : HasDerivAt (fun y : ℝ ↦ anyonWavefunction lam m px y n a)
      (anyonWavefunctionDerivY lam m px py n a) py := by
  convert (hasDerivAt_anyonScalarCoeff_y hlam hm px py n).mul
    (hasDerivAt_spinOneVector_y hm px py a) using 1 <;>
    [funext y; rw [anyonWavefunctionDerivY_apply]]
  exact anyonWavefunction_apply lam m px _ n a

end Papers.arxiv_2107_09342

end

end

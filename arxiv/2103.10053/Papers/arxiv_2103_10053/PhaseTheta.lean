module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stationary Phase $\lambda_0$ and Cubic Phase Function $\theta(\lambda)$

This module defines the Section 4 stationary-phase point $\lambda_0 = \sqrt{-y / (12 t)}$ and
the reduced cubic phase $\theta(\lambda) = 4\lambda^3 - 12\lambda\lambda_0^2$ from Lin Deng and
Zhenyun Qin, *"Soliton resolution for the Harry Dym equation with weighted Sobolev initial data"*
(`arXiv:2103.10053v1`), proving the coordinate equivalence (4.4)–(4.5) (`HDE.tex:489–494`) and
the exact signature identity (4.6) (`HDE.tex:498`).

## Main declarations

- `Papers.«arxiv-2103.10053».stationaryPhasePoint`: positive stationary phase point
  $\lambda_0 = \sqrt{-y / (12 t)}$ (`HDE.tex:492`).
- `Papers.«arxiv-2103.10053».phaseTheta`: reduced cubic phase
  $\theta(\lambda) = 4\lambda^3 - 12\lambda\lambda_0^2$ (`HDE.tex:494`).
- `Papers.«arxiv-2103.10053».phaseTheta_eq_coord`: coordinate equivalence (4.4)–(4.5).
- `Papers.«arxiv-2103.10053».re_two_I_mul_phaseTheta`: signature identity (4.6).
-/

public section

namespace Papers.arxiv_2103_10053

open Complex

/-- Positive stationary phase point $\lambda_0 = \sqrt{-y / (12 t)}$ for $y / t < 0$
(`HDE.tex:492`). -/
@[expose] noncomputable def stationaryPhasePoint (y t : ℝ) : ℝ :=
  Real.sqrt (-y / (12 * t))

/-- Reduced cubic phase $\theta(\lambda) = 4\lambda^3 - 12\lambda\lambda_0^2$ from (4.5)
(`HDE.tex:494`). -/
@[expose] noncomputable def phaseTheta (lam0 : ℝ) (lam : ℂ) : ℂ :=
  4 * lam ^ 3 - 12 * lam * (lam0 : ℂ) ^ 2

/-- Equivalence between $\theta(y, t, \lambda) = \lambda (y / t) + 4\lambda^3$ in (4.4) and
$4\lambda^3 - 12\lambda\lambda_0^2$ in (4.5) when $y / t < 0$ and $t \ne 0$
(`HDE.tex:489–494`). -/
theorem phaseTheta_eq_coord {y t : ℝ} (ht : t ≠ 0) (hneg : y / t < 0) (lam : ℂ) :
    phaseTheta (stationaryPhasePoint y t) lam =
      lam * ((y / t : ℝ) : ℂ) + 4 * lam ^ 3 := by
  have hnonneg : 0 ≤ -y / (12 * t) := by
    have hdiv : -y / (12 * t) = -(y / t) / 12 := by ring
    rw [hdiv]
    linarith
  have hsq : (stationaryPhasePoint y t : ℂ) ^ 2 = ((-y / (12 * t) : ℝ) : ℂ) := by
    unfold stationaryPhasePoint
    exact_mod_cast Real.sq_sqrt hnonneg
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  unfold phaseTheta
  rw [hsq]
  push_cast
  field_simp [htC]
  ring

/-- Exact real-part signature identity (4.6) (`HDE.tex:498`):
$\mathrm{Re}(2 i \theta(\lambda)) = 8 \mathrm{Im}\lambda
\left((\mathrm{Im}\lambda)^2 + 3(\lambda_0^2 - (\mathrm{Re}\lambda)^2)\right)$. -/
theorem re_two_I_mul_phaseTheta (lam0 : ℝ) (lam : ℂ) :
    (2 * I * phaseTheta lam0 lam).re =
      8 * lam.im * (lam.im ^ 2 + 3 * (lam0 ^ 2 - lam.re ^ 2)) := by
  have h3 : lam ^ 3 = lam * (lam * lam) := by ring
  have hl0 : (lam0 : ℂ) ^ 2 = ((lam0 ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  unfold phaseTheta
  rw [h3, hl0]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

end Papers.arxiv_2103_10053

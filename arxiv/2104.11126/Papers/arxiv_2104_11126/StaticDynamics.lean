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

public import Papers.arxiv_2104_11126.PolytropicODEBoundary

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Static Polytropic Dynamical System and Global/Finite Existence (Proposition `\label{teoremone}`)

Autonomous dynamical system formulation (`\eqref{dynsys}`–`\eqref{tempocacchio}`), Dulac divergence
identity, finite maximal radius criterion (`\mathrm{(A)}`), and global existence with convergence
to the interior equilibrium `P = (y_P, \Upsilon(y_P))` (`\mathrm{(B)}`) via a closed-form separable
global Lyapunov function for Appendix Proposition `\label{teoremone}` of Simone Calogero,
*On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`).

## Main declarations

* `polyUpsilon`, `polyPhi`, `staticDynFieldY`, `staticDynFieldV`, `staticEqY`, `dulacWeight`:
  autonomous dynamical system `\eqref{dynsys}` (`\eqref{upsilon}`), equilibria `O` and `P`, and
  Dulac multiplier `\phi(y, v) = v^{-1} y^{\beta - 2}`.
* `static_to_dynSys`, `static_decoupled_gamma_two`, `dulac_divergence_eq`, `dulac_divergence_neg`:
  exact transformation from `\eqref{deltastat}` to `\eqref{dynsys}` / `\eqref{tempocacchio}` and
  negativity of the Dulac divergence for `\gamma \le 1`.
* `teoremone_partA`: Proposition `\label{teoremone}`(A): `R_max < \infty` for `\gamma > 2` and
  `1 < \beta \le \gamma`.
* `lyapunovU`, `lyapunovV`, `lyapunovL`, `teoremone_partB_general`, `teoremone_partB`,
  `proposition_teoremone`: Proposition `\label{teoremone}`(B) and full Proposition
  `\label{teoremone}` proved via the separable global Lyapunov function `L(y, W) = U(y) + V(W)`
  and 1D Barbalat convergence.

## Source correspondence

* `Polytropic_prestressed12.tex` Appendix Proposition `\label{teoremone}` (lines 2178–2248):
  `\eqref{dynsys}`, `\eqref{upsilon}`, `\eqref{tempocacchio}`, `\eqref{temporalaccio}`,
  Dulac divergence (line 2232), and interior equilibrium `P` (line 2235).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2104_11126

private lemma rpow_add_eq {x p q r : ℝ} (hx : 0 < x) (h : p + q = r) :
    x ^ p * x ^ q = x ^ r := by
  rw [← Real.rpow_add hx, h]

private lemma rpow_mul_self_eq {x p q : ℝ} (hx : 0 < x) (h : p + 1 = q) :
    x ^ p * x = x ^ q := by
  calc x ^ p * x = x ^ p * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ q := rpow_add_eq hx h

/-! ### 1. Autonomous Dynamical System `\eqref{dynsys}`, Equilibria, and Dulac Divergence -/

section DynamicalSystem

/-- Drift function `\Upsilon(y) = 3(1 - y) + 3(\beta - \gamma) B(y) y^{-\beta}` from
`\label{upsilon}` (`Polytropic_prestressed12.tex`, line 2198). -/
def polyUpsilon (γ β y : ℝ) : ℝ :=
  3 * (1 - y) + 3 * (β - γ) * polyB β y * y ^ (-β)

/-- Defining equation for `polyUpsilon`. -/
theorem polyUpsilon_def (γ β y : ℝ) :
    polyUpsilon γ β y = 3 * (1 - y) + 3 * (β - γ) * polyB β y * y ^ (-β) := rfl

/-- Normalization `\Upsilon(1) = 0`. -/
@[simp, grind =]
theorem polyUpsilon_one (γ β : ℝ) : polyUpsilon γ β 1 = 0 := by
  simp [polyUpsilon_def, polyB_one]

/-- Closed-form expression for `polyUpsilon` when `β ≠ 0`, `β ≠ 1`, and `y > 0`. -/
theorem polyUpsilon_eq_closed {γ β y : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hy : 0 < y) :
    polyUpsilon γ β y =
      3 / (β * (1 - β)) * (β * (1 - γ) - γ * (1 - β) * y - (β - γ) * y ^ (1 - β)) := by
  have h1mβ : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have hβm1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  have hp1 : y * y ^ (-β) = y ^ (1 - β) := by
    rw [mul_comm]; exact rpow_mul_self_eq hy (by ring)
  have hp2 : y ^ (1 + β) * y ^ (-β) = y := by
    rw [rpow_add_eq hy (by ring : 1 + β + -β = 1), Real.rpow_one]
  have hp3 : y ^ β * y ^ (-β) = 1 := by
    rw [rpow_add_eq hy (add_neg_cancel β), Real.rpow_zero]
  rw [polyUpsilon_def, polyB_def, ite_eq_right hβ1]
  have hBy : (y + (β - 1) * y ^ (1 + β) - β * y ^ β) / (β * (β - 1)) * y ^ (-β) =
      (y ^ (1 - β) + (β - 1) * y - β) / (β * (β - 1)) := by
    rw [div_mul_eq_mul_div, sub_mul, add_mul, hp1, mul_assoc, hp2, mul_assoc, hp3, mul_one]
  rw [mul_assoc (3 * (β - γ)), hBy]
  field_simp [hβ0, h1mβ, hβm1]; ring

/-- Right-hand limit `\lim_{y \to 0^+} \Upsilon(y) = 3(1 - \gamma) / (1 - \beta)` for
`β ≠ 0`, `β < 1` (`Polytropic_prestressed12.tex`, line 2227). -/
theorem tendsto_polyUpsilon_zero {γ β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β < 1) :
    Tendsto (polyUpsilon γ β) (𝓝[>] 0) (𝓝 (3 * (1 - γ) / (1 - β))) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hrpow : Tendsto (fun y : ℝ ↦ y ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow h1mβ.ne'] using
      ((Real.continuous_rpow_const h1mβ.le).tendsto 0).mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hinner : Tendsto (fun y : ℝ ↦
      3 / (β * (1 - β)) * (β * (1 - γ) - γ * (1 - β) * y - (β - γ) * y ^ (1 - β)))
      (𝓝[>] 0) (𝓝 (3 / (β * (1 - β)) * (β * (1 - γ) - γ * (1 - β) * 0 - (β - γ) * 0))) :=
    ((tendsto_const_nhds.sub (hid.const_mul _)).sub (hrpow.const_mul _)).const_mul _
  have hval : 3 / (β * (1 - β)) * (β * (1 - γ) - γ * (1 - β) * 0 - (β - γ) * 0) =
      3 * (1 - γ) / (1 - β) := by
    field_simp [hβ0, h1mβ.ne']; ring
  rw [hval] at hinner
  exact hinner.congr' (eventually_of_mem self_mem_nhdsWithin fun y (hy : 0 < y) ↦
    (polyUpsilon_eq_closed hβ0 hβ1.ne hy).symm)

/-- Rescaled drift function `\Phi(y) = y^{\beta - 1} \Upsilon(y)`. -/
def polyPhi (γ β y : ℝ) : ℝ := y ^ (β - 1) * polyUpsilon γ β y

/-- Defining equation for `polyPhi`. -/
theorem polyPhi_def (γ β y : ℝ) :
    polyPhi γ β y = y ^ (β - 1) * polyUpsilon γ β y := rfl

/-- Normalization `\Phi(1) = 0`. -/
@[simp, grind =]
theorem polyPhi_one (γ β : ℝ) : polyPhi γ β 1 = 0 := by
  simp [polyPhi_def]

/-- Closed-form expression for `polyPhi` when `β ≠ 0`, `β ≠ 1`, and `y > 0`. -/
theorem polyPhi_eq_closed {γ β y : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hy : 0 < y) :
    polyPhi γ β y =
      3 / (β * (1 - β)) * (β * (1 - γ) * y ^ (β - 1) - γ * (1 - β) * y ^ β - (β - γ)) := by
  rw [polyPhi_def, polyUpsilon_eq_closed hβ0 hβ1 hy]
  have hp1 : y ^ (β - 1) * y = y ^ β := rpow_mul_self_eq hy (by ring)
  have hp2 : y ^ (β - 1) * y ^ (1 - β) = 1 := by
    rw [rpow_add_eq hy (by ring : β - 1 + (1 - β) = 0), Real.rpow_zero]
  calc y ^ (β - 1) *
        (3 / (β * (1 - β)) * (β * (1 - γ) - γ * (1 - β) * y - (β - γ) * y ^ (1 - β)))
      = 3 / (β * (1 - β)) *
          (β * (1 - γ) * y ^ (β - 1) - γ * (1 - β) * (y ^ (β - 1) * y) -
            (β - γ) * (y ^ (β - 1) * y ^ (1 - β))) := by ring
    _ = 3 / (β * (1 - β)) * (β * (1 - γ) * y ^ (β - 1) - γ * (1 - β) * y ^ β - (β - γ)) := by
        rw [hp1, hp2, mul_one]

/-- Derivative of `polyPhi` on `(0, \infty)` when `β ≠ 0` and `β ≠ 1`. -/
theorem hasDerivAt_polyPhi {γ β y : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hy : 0 < y) :
    HasDerivAt (polyPhi γ β) (-3 * y ^ (β - 2) * (1 - γ * (1 - y))) y := by
  have h1mβ : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have hev : polyPhi γ β =ᶠ[𝓝 y] fun s ↦
      3 / (β * (1 - β)) * (β * (1 - γ) * s ^ (β - 1) - γ * (1 - β) * s ^ β - (β - γ)) :=
    eventually_of_mem (Ioi_mem_nhds hy) fun s hs ↦ polyPhi_eq_closed hβ0 hβ1 hs
  have hd1 := (Real.hasDerivAt_rpow_const (Or.inl hy.ne') (p := β - 1)).const_mul (β * (1 - γ))
  have hd2 := (Real.hasDerivAt_rpow_const (Or.inl hy.ne') (p := β)).const_mul (γ * (1 - β))
  refine ((((hd1.fun_sub hd2).sub_const (β - γ)).const_mul
    (3 / (β * (1 - β)))).congr_of_eventuallyEq hev).congr_deriv ?_
  have hp : y ^ (β - 1) = y ^ (β - 2) * y := (rpow_mul_self_eq hy (by ring)).symm
  rw [show β - 1 - 1 = β - 2 by ring, hp]
  field_simp [hβ0, h1mβ]; ring

/-- `polyPhi γ β` is strictly decreasing on `(0, 1]` whenever `γ ≤ 1`, `β ≠ 0`, `β ≠ 1`. -/
theorem strictAntiOn_polyPhi {γ β : ℝ} (hγ : γ ≤ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    StrictAntiOn (polyPhi γ β) (Set.Ioc 0 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 1)
    (fun y hy ↦ (hasDerivAt_polyPhi hβ0 hβ1 hy.1).continuousAt.continuousWithinAt)
    (fun y hy ↦ by
      rw [interior_Ioc] at hy
      exact (hasDerivAt_polyPhi hβ0 hβ1 hy.1).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [interior_Ioc] at hy
      have hpos1 : 0 < y ^ (β - 2) := Real.rpow_pos_of_pos hy.1 _
      have hpos2 : 0 < 1 - γ * (1 - y) := by nlinarith [hy.1, hy.2]
      nlinarith)

/-- Strict positivity `\Phi(y) > 0` on `(0, 1)` when `γ ≤ 1`, `β ≠ 0`, `β ≠ 1`. -/
theorem polyPhi_pos {γ β y : ℝ} (hγ : γ ≤ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) : 0 < polyPhi γ β y := by
  simpa [polyPhi_one] using
    strictAntiOn_polyPhi hγ hβ0 hβ1 ⟨hy.1, hy.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hy.2

/-- Strict positivity `\Upsilon(y) > 0` on `(0, 1)` when `γ ≤ 1`, `β ≠ 0`, `β ≠ 1`
(`Polytropic_prestressed12.tex`, line 2229). -/
theorem polyUpsilon_pos {γ β y : ℝ} (hγ : γ ≤ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) : 0 < polyUpsilon γ β y := by
  have hphi := polyPhi_pos hγ hβ0 hβ1 hy
  rw [polyPhi_def] at hphi
  exact pos_of_mul_pos_right hphi (Real.rpow_pos_of_pos hy.1 _).le

/-- First component `dy / d\xi` of the autonomous dynamical system `\eqref{dynsys}`
(`Polytropic_prestressed12.tex`, line 2193). -/
def staticDynFieldY (γ β y v : ℝ) : ℝ := (polyUpsilon γ β y - v) * y

/-- Defining equation for `staticDynFieldY`. -/
theorem staticDynFieldY_def (γ β y v : ℝ) :
    staticDynFieldY γ β y v = (polyUpsilon γ β y - v) * y := rfl

/-- Second component `dv / d\xi` of the autonomous dynamical system `\eqref{dynsys}`
(`Polytropic_prestressed12.tex`, line 2194). -/
def staticDynFieldV (γ β y v : ℝ) : ℝ :=
  ((1 - β) * (polyUpsilon γ β y - v) + 2 - 3 * (2 - γ) * (1 - y)) * v

/-- Defining equation for `staticDynFieldV`. -/
theorem staticDynFieldV_def (γ β y v : ℝ) :
    staticDynFieldV γ β y v =
      ((1 - β) * (polyUpsilon γ β y - v) + 2 - 3 * (2 - γ) * (1 - y)) * v := rfl

/-- Interior equilibrium coordinate `y_P = (4 - 3\gamma) / (3(2 - \gamma))`
(`Polytropic_prestressed12.tex`, line 2235). -/
def staticEqY (γ : ℝ) : ℝ := (4 - 3 * γ) / (3 * (2 - γ))

/-- Defining equation for `staticEqY`. -/
theorem staticEqY_def (γ : ℝ) : staticEqY γ = (4 - 3 * γ) / (3 * (2 - γ)) := rfl

/-- For `γ ≤ 1`, the interior equilibrium coordinate satisfies `y_P ∈ (0, 1)`. -/
theorem staticEqY_mem_Ioo {γ : ℝ} (hγ : γ ≤ 1) : staticEqY γ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [staticEqY_def]
  have hden : 0 < 3 * (2 - γ) := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Algebraic identity `2 - 3(2 - \gamma)(1 - y) = 3(2 - \gamma)(y - y_P)` for `γ ≠ 2`. -/
private lemma two_sub_three_mul_eq {γ y : ℝ} (hγ : γ ≠ 2) :
    2 - 3 * (2 - γ) * (1 - y) = 3 * (2 - γ) * (y - staticEqY γ) := by
  have h2mγ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [staticEqY_def]; field_simp [h2mγ]; ring

/-- Radial derivative of `y(r) = \delta(r) / \eta(r)` along any static polytropic radial
solution. -/
private lemma hasDerivAt_ratio_static {γ β θ : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hsol : IsPolyRadialSol γ β θ 0 R δ) {r : ℝ} (hr : r ∈ staticIntervalOpen R) :
    HasDerivAt (fun s ↦ δ s / avgDensityStatic δ s)
      ((polyUpsilon γ β (δ r / avgDensityStatic δ r) / r -
          θ * r * avgDensityStatic δ r ^ (2 - γ) *
            (δ r / avgDensityStatic δ r) ^ (1 - β)) *
        (δ r / avgDensityStatic δ r)) r := by
  let η : ℝ → ℝ := avgDensityStatic δ
  have hrm := staticIntervalOpen_subset_staticInterval R hr
  have hδr : 0 < δ r := hsol.2.2.2.1 r hrm
  have hηr : 0 < η r := hsol.avgDensityStatic_pos hrm
  have hyr : 0 < δ r / η r := div_pos hδr hηr
  have hdδ := hsol.2.2.2.2 r hr
  have hdη := hsol.hasDerivAt_avgDensityStatic hr
  refine (hdδ.div hdη hηr.ne').congr_deriv ?_
  rw [polyRadialRHS_static hηr, polyUpsilon_def]
  have hpow : (δ r / η r) ^ (1 - β) = (δ r / η r) ^ (-β) * (δ r / η r) :=
    (rpow_mul_self_eq hyr (p := -β) (q := 1 - β) (by ring)).symm
  set y : ℝ := δ r / η r
  have hδ_eq : δ r = y * η r := (div_mul_cancel₀ (δ r) hηr.ne').symm
  rw [hδ_eq]
  have hrew : (y ^ (1 - β) * (3 * (β - γ) / r * polyB β y * η r -
        θ * r * η r ^ (2 - γ) * (y * η r)) * η r -
      y * η r * (-(3 / r) * (η r - y * η r))) / η r ^ 2 =
      ((3 * (1 - y) + 3 * (β - γ) * polyB β y * y ^ (-β)) / r -
        θ * r * η r ^ (2 - γ) * y ^ (1 - β)) * y := by
    have hmul : y ^ (1 - β) * (3 * (β - γ) / r * polyB β y * η r) =
        3 * (β - γ) * polyB β y * y ^ (-β) / r * y * η r := by
      rw [hpow]; ring
    rw [mul_sub, hmul]; field_simp [hr.1.ne', hηr.ne']; ring
  exact hrew

/-- Derivative of the rescaled variable `W(\xi) = \theta e^{2\xi} \eta(e^\xi)^{2 - \gamma}`
along any static polytropic radial solution. -/
private lemma hasDerivAt_staticW {γ β θ : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hsol : IsPolyRadialSol γ β θ 0 R δ) {ξ : ℝ} (hξ : (Real.exp ξ : WithTop ℝ) < R) :
    HasDerivAt (fun s ↦ θ * (Real.exp s) ^ 2 * avgDensityStatic δ (Real.exp s) ^ (2 - γ))
      ((2 - 3 * (2 - γ) * (1 - δ (Real.exp ξ) / avgDensityStatic δ (Real.exp ξ))) *
        (θ * (Real.exp ξ) ^ 2 * avgDensityStatic δ (Real.exp ξ) ^ (2 - γ))) ξ := by
  let η : ℝ → ℝ := avgDensityStatic δ
  have hrp : 0 < Real.exp ξ := Real.exp_pos ξ
  have hrO : Real.exp ξ ∈ staticIntervalOpen R := ⟨hrp, hξ⟩
  have hηr : 0 < η (Real.exp ξ) := hsol.avgDensityStatic_pos
    (staticIntervalOpen_subset_staticInterval R hrO)
  have hd_exp : HasDerivAt Real.exp (Real.exp ξ) ξ := Real.hasDerivAt_exp ξ
  have hd_sq : HasDerivAt (fun s ↦ θ * (Real.exp s) ^ 2) (2 * (θ * (Real.exp ξ) ^ 2)) ξ := by
    refine ((hd_exp.pow 2).const_mul θ).congr_deriv ?_; ring
  have hd_η : HasDerivAt (fun s ↦ η (Real.exp s))
      (-(3 * (η (Real.exp ξ) - δ (Real.exp ξ)))) ξ := by
    refine ((hsol.hasDerivAt_avgDensityStatic hrO).comp ξ hd_exp).congr_deriv ?_
    dsimp only [η]; field_simp [hrp.ne']
  have hd_pow : HasDerivAt (fun s ↦ η (Real.exp s) ^ (2 - γ))
      ((2 - γ) * η (Real.exp ξ) ^ (2 - γ - 1) * (-(3 * (η (Real.exp ξ) - δ (Real.exp ξ))))) ξ := by
    refine (hd_η.rpow_const (p := 2 - γ) (Or.inl hηr.ne')).congr_deriv ?_; ring
  refine (hd_sq.fun_mul hd_pow).congr_deriv ?_
  have hηp : η (Real.exp ξ) ^ (2 - γ - 1) * η (Real.exp ξ) = η (Real.exp ξ) ^ (2 - γ) :=
    rpow_mul_self_eq hηr (by ring)
  have hsub : η (Real.exp ξ) - δ (Real.exp ξ) =
      η (Real.exp ξ) * (1 - δ (Real.exp ξ) / η (Real.exp ξ)) := by
    field_simp [hηr.ne']
  rw [hsub]
  calc 2 * (θ * Real.exp ξ ^ 2) * η (Real.exp ξ) ^ (2 - γ) +
        θ * Real.exp ξ ^ 2 *
          ((2 - γ) * η (Real.exp ξ) ^ (2 - γ - 1) *
            -(3 * (η (Real.exp ξ) * (1 - δ (Real.exp ξ) / η (Real.exp ξ)))))
      = 2 * (θ * Real.exp ξ ^ 2 * η (Real.exp ξ) ^ (2 - γ)) -
          3 * (2 - γ) * (1 - δ (Real.exp ξ) / η (Real.exp ξ)) *
            (θ * Real.exp ξ ^ 2 * (η (Real.exp ξ) ^ (2 - γ - 1) * η (Real.exp ξ))) := by ring
    _ = (2 - 3 * (2 - γ) * (1 - δ (Real.exp ξ) / η (Real.exp ξ))) *
          (θ * Real.exp ξ ^ 2 * η (Real.exp ξ) ^ (2 - γ)) := by rw [hηp]; ring

/-- Transformation of the static polytropic ODE `\eqref{deltastat}` into the autonomous dynamical
system `\eqref{dynsys}` in logarithmic radius `\xi = \log r`
(`Polytropic_prestressed12.tex`, lines 2188–2199). -/
theorem static_to_dynSys {γ β θ : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hsol : IsPolyRadialSol γ β θ 0 R δ) {ξ : ℝ} (hξ : (Real.exp ξ : WithTop ℝ) < R) :
    let y : ℝ → ℝ := fun s ↦ δ (Real.exp s) / avgDensityStatic δ (Real.exp s)
    let v : ℝ → ℝ := fun s ↦
      θ * (Real.exp s) ^ 2 * avgDensityStatic δ (Real.exp s) ^ (2 - γ) * y s ^ (1 - β)
    HasDerivAt y (staticDynFieldY γ β (y ξ) (v ξ)) ξ ∧
      HasDerivAt v (staticDynFieldV γ β (y ξ) (v ξ)) ξ := by
  intro y v
  have hrp : 0 < Real.exp ξ := Real.exp_pos ξ
  have hrO : Real.exp ξ ∈ staticIntervalOpen R := ⟨hrp, hξ⟩
  have hrm := staticIntervalOpen_subset_staticInterval R hrO
  have hy_pos : 0 < y ξ := div_pos (hsol.2.2.2.1 _ hrm) (hsol.avgDensityStatic_pos hrm)
  have hdy : HasDerivAt y (staticDynFieldY γ β (y ξ) (v ξ)) ξ := by
    refine ((hasDerivAt_ratio_static hsol hrO).comp ξ (Real.hasDerivAt_exp ξ)).congr_deriv ?_
    rw [staticDynFieldY_def]; dsimp only [y, v]; field_simp [hrp.ne']
  have hdW := hasDerivAt_staticW hsol hξ
  have hdv : HasDerivAt v (staticDynFieldV γ β (y ξ) (v ξ)) ξ := by
    have hpow := hdy.rpow_const (p := 1 - β) (Or.inl hy_pos.ne')
    refine (hdW.fun_mul hpow).congr_deriv ?_
    rw [staticDynFieldV_def, staticDynFieldY_def]
    have hyp : y ξ ^ (1 - β - 1) * y ξ = y ξ ^ (1 - β) := rpow_mul_self_eq hy_pos (by ring)
    set Wξ : ℝ := θ * Real.exp ξ ^ 2 * avgDensityStatic δ (Real.exp ξ) ^ (2 - γ)
    set yξ : ℝ := y ξ
    have hvξ : v ξ = Wξ * yξ ^ (1 - β) := rfl
    change (2 - 3 * (2 - γ) * (1 - yξ)) * Wξ * yξ ^ (1 - β) +
        Wξ * ((polyUpsilon γ β yξ - v ξ) * yξ * (1 - β) * yξ ^ (1 - β - 1)) =
      ((1 - β) * (polyUpsilon γ β yξ - v ξ) + 2 - 3 * (2 - γ) * (1 - yξ)) * v ξ
    rw [hvξ]
    calc (2 - 3 * (2 - γ) * (1 - yξ)) * Wξ * yξ ^ (1 - β) +
          Wξ * ((polyUpsilon γ β yξ - Wξ * yξ ^ (1 - β)) * yξ * (1 - β) * yξ ^ (1 - β - 1))
        = (2 - 3 * (2 - γ) * (1 - yξ)) * (Wξ * yξ ^ (1 - β)) +
          (1 - β) * (polyUpsilon γ β yξ - Wξ * yξ ^ (1 - β)) *
            (Wξ * (yξ ^ (1 - β - 1) * yξ)) := by ring
      _ = ((1 - β) * (polyUpsilon γ β yξ - Wξ * yξ ^ (1 - β)) +
            2 - 3 * (2 - γ) * (1 - yξ)) * (Wξ * yξ ^ (1 - β)) := by rw [hyp]; ring
  exact ⟨hdy, hdv⟩

/-- Decoupled `y`-equation `\eqref{tempocacchio}` when `\gamma = 2`
(`Polytropic_prestressed12.tex`, line 2205). -/
theorem static_decoupled_gamma_two {β θ : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hsol : IsPolyRadialSol 2 β θ 0 R δ) {r : ℝ} (hr : r ∈ staticIntervalOpen R) :
    let y : ℝ → ℝ := fun s ↦ δ s / avgDensityStatic δ s
    HasDerivAt y ((polyUpsilon 2 β (y r) / r - θ * r * (y r) ^ (1 - β)) * y r) r := by
  simpa [sub_self, Real.rpow_zero, mul_one] using hasDerivAt_ratio_static hsol hr

/-- `O = (1, 0)` is an equilibrium of `\eqref{dynsys}`. -/
theorem staticDynField_O (γ β : ℝ) :
    staticDynFieldY γ β 1 0 = 0 ∧ staticDynFieldV γ β 1 0 = 0 := by
  simp [staticDynFieldY_def, staticDynFieldV_def]

/-- `P = (y_P, \Upsilon(y_P))` is an equilibrium of `\eqref{dynsys}` for `\gamma < 2`
(`Polytropic_prestressed12.tex`, line 2235). -/
theorem staticDynField_P {γ : ℝ} (β : ℝ) (hγ : γ < 2) :
    staticDynFieldY γ β (staticEqY γ) (polyUpsilon γ β (staticEqY γ)) = 0 ∧
      staticDynFieldV γ β (staticEqY γ) (polyUpsilon γ β (staticEqY γ)) = 0 := by
  simp [staticDynFieldY_def, staticDynFieldV_def, two_sub_three_mul_eq hγ.ne]

/-- Uniqueness of the interior equilibrium `P = (y_P, \Upsilon(y_P))` in `(0, 1) \times (0, \infty)`
for `\gamma \le 1`, `\beta \ne 0`, `\beta \ne 1` (`Polytropic_prestressed12.tex`, line 2237). -/
theorem staticDynField_eq_zero_iff_P {γ β y v : ℝ} (hγ : γ ≤ 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hv : 0 < v) :
    (staticDynFieldY γ β y v = 0 ∧ staticDynFieldV γ β y v = 0) ↔
      (y = staticEqY γ ∧ v = polyUpsilon γ β (staticEqY γ)) := by
  have hγ2 : γ < 2 := by linarith
  constructor
  · rintro ⟨hY, hV⟩
    rw [staticDynFieldY_def, mul_eq_zero] at hY
    have hv_eq : v = polyUpsilon γ β y := by
      rcases hY with hsub | hy0
      · linarith
      · exact (hy.1.ne' hy0).elim
    rw [staticDynFieldV_def, hv_eq, sub_self, mul_zero, zero_add,
      two_sub_three_mul_eq hγ2.ne, mul_eq_zero] at hV
    have hy_eq : y = staticEqY γ := by
      rcases hV with hmul | hv0
      · have hpos : (3 * (2 - γ) : ℝ) ≠ 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpos)
      · rw [← hv_eq] at hv0; exact (hv.ne' hv0).elim
    exact ⟨hy_eq, hy_eq ▸ hv_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact staticDynField_P β hγ2

/-- Dulac multiplier `\phi(y, v) = v^{-1} y^{\beta - 2}`
(`Polytropic_prestressed12.tex`, line 2232). -/
def dulacWeight (β y v : ℝ) : ℝ := v⁻¹ * y ^ (β - 2)

/-- Defining equation for `dulacWeight`. -/
theorem dulacWeight_def (β y v : ℝ) :
    dulacWeight β y v = v⁻¹ * y ^ (β - 2) := rfl

/-- Exact Dulac divergence identity `\nabla \cdot (\phi F) = -3 \phi (1 - \gamma(1 - y))`
(`Polytropic_prestressed12.tex`, line 2232). -/
theorem dulac_divergence_eq {γ β y v : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hy : 0 < y) (hv : 0 < v) :
    deriv (fun s ↦ dulacWeight β s v * staticDynFieldY γ β s v) y +
      deriv (fun w ↦ dulacWeight β y w * staticDynFieldV γ β y w) v =
      -3 * dulacWeight β y v * (1 - γ * (1 - y)) := by
  have hdY : HasDerivAt (fun s ↦ dulacWeight β s v * staticDynFieldY γ β s v)
      (v⁻¹ * (-3 * y ^ (β - 2) * (1 - γ * (1 - y))) - (β - 1) * y ^ (β - 2)) y := by
    have hev : (fun s ↦ dulacWeight β s v * staticDynFieldY γ β s v) =ᶠ[𝓝 y]
        fun s ↦ v⁻¹ * polyPhi γ β s - s ^ (β - 1) := by
      filter_upwards [Ioi_mem_nhds hy] with s hs
      rw [dulacWeight_def, staticDynFieldY_def, polyPhi_def]
      have hsp : s ^ (β - 2) * s = s ^ (β - 1) := rpow_mul_self_eq hs (by ring)
      calc v⁻¹ * s ^ (β - 2) * ((polyUpsilon γ β s - v) * s)
          = v⁻¹ * (s ^ (β - 2) * s * polyUpsilon γ β s) -
              (v⁻¹ * v) * (s ^ (β - 2) * s) := by ring
        _ = v⁻¹ * (s ^ (β - 1) * polyUpsilon γ β s) - s ^ (β - 1) := by
            rw [hsp, inv_mul_cancel₀ hv.ne', one_mul]
    have h1 := (hasDerivAt_polyPhi (γ := γ) hβ0 hβ1 hy).const_mul v⁻¹
    have h2 := Real.hasDerivAt_rpow_const (Or.inl hy.ne') (p := β - 1)
    refine ((h1.fun_sub h2).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [show β - 1 - 1 = β - 2 by ring]
  have hdV : HasDerivAt (fun w ↦ dulacWeight β y w * staticDynFieldV γ β y w)
      ((β - 1) * y ^ (β - 2)) v := by
    have hev : (fun w ↦ dulacWeight β y w * staticDynFieldV γ β y w) =ᶠ[𝓝 v]
        fun w ↦ y ^ (β - 2) *
          ((1 - β) * (polyUpsilon γ β y - w) + 2 - 3 * (2 - γ) * (1 - y)) := by
      filter_upwards [Ioi_mem_nhds hv] with w hw
      rw [dulacWeight_def, staticDynFieldV_def]
      have hmul : w⁻¹ * y ^ (β - 2) *
          (((1 - β) * (polyUpsilon γ β y - w) + 2 - 3 * (2 - γ) * (1 - y)) * w) =
          (w⁻¹ * w) * (y ^ (β - 2) *
            ((1 - β) * (polyUpsilon γ β y - w) + 2 - 3 * (2 - γ) * (1 - y))) := by ring
      rw [hmul, inv_mul_cancel₀ hw.ne', one_mul]
    have hlin : HasDerivAt (fun w : ℝ ↦
        (1 - β) * (polyUpsilon γ β y - w) + 2 - 3 * (2 - γ) * (1 - y)) (-(1 - β)) v := by
      refine (((((hasDerivAt_id' v).const_sub _).const_mul (1 - β)).add_const 2).sub_const
        _).congr_deriv ?_; ring
    refine ((hlin.const_mul (y ^ (β - 2))).congr_of_eventuallyEq hev).congr_deriv ?_; ring
  rw [hdY.deriv, hdV.deriv, dulacWeight_def]; ring

/-- Negativity of the Dulac divergence on `(0, 1) \times (0, \infty)` when `\gamma \le 1`
(`Polytropic_prestressed12.tex`, line 2232). -/
theorem dulac_divergence_neg {γ β y v : ℝ} (hγ : γ ≤ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hv : 0 < v) :
    deriv (fun s ↦ dulacWeight β s v * staticDynFieldY γ β s v) y +
      deriv (fun w ↦ dulacWeight β y w * staticDynFieldV γ β y w) v < 0 := by
  rw [dulac_divergence_eq hβ0 hβ1 hy.1 hv, dulacWeight_def]
  have h1 : 0 < v⁻¹ * y ^ (β - 2) := mul_pos (inv_pos.mpr hv) (Real.rpow_pos_of_pos hy.1 _)
  have h2 : 0 < 1 - γ * (1 - y) := by nlinarith [hy.1, hy.2]
  nlinarith

end DynamicalSystem

/-! ### 2. Finite Maximal Radius (Proposition `\label{teoremone}`(A)) -/

section TeoremonePartA

/-- No positive continuous function `δ` on `[0, ∞)` can satisfy `δ'(r) ≤ -c r δ(r)^{1 - p}` on
`(0, ∞)` for constants `p > 0` and `c > 0`. -/
private lemma not_global_of_deriv_le_neg_mul_rpow {δ : ℝ → ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hcont : ContinuousOn δ (Set.Ici 0)) (hpos : ∀ r ∈ Set.Ici (0 : ℝ), 0 < δ r)
    (hdiff : ∀ r > (0 : ℝ), HasDerivAt δ (deriv δ r) r)
    (hle : ∀ r > (0 : ℝ), deriv δ r ≤ -(c * r * δ r ^ (1 - p))) : False := by
  let g : ℝ → ℝ := fun r ↦ δ r ^ p + (p * c / 2) * r ^ 2
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (hcont.rpow_const fun r hr ↦ Or.inl (hpos r hr).ne').add
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hg_deriv : ∀ r ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt g (p * δ r ^ (p - 1) * deriv δ r + p * c * r) r := by
    intro r hr
    rw [interior_Ici] at hr
    have h1 : HasDerivAt (fun s ↦ δ s ^ p) (p * δ r ^ (p - 1) * deriv δ r) r := by
      refine ((hdiff r hr).rpow_const (p := p) (Or.inl (hpos r hr.le).ne')).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s ↦ (p * c / 2) * s ^ 2) (p * c * r) r := by
      refine (((hasDerivAt_id' r).pow 2).const_mul (p * c / 2)).congr_deriv ?_; ring
    exact h1.add h2
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont
      (fun r hr ↦ (hg_deriv r hr).hasDerivWithinAt) (fun r hr ↦ ?_)
    rw [interior_Ici] at hr
    have hδr : 0 < δ r := hpos r hr.le
    have hmul := mul_le_mul_of_nonneg_left (hle r hr)
      (mul_pos hp (Real.rpow_pos_of_pos hδr (p - 1))).le
    have hpow : δ r ^ (p - 1) * δ r ^ (1 - p) = 1 := by
      rw [rpow_add_eq hδr (by ring : p - 1 + (1 - p) = 0), Real.rpow_zero]
    have hneg : p * δ r ^ (p - 1) * -(c * r * δ r ^ (1 - p)) = -(p * c * r) := by
      calc p * δ r ^ (p - 1) * -(c * r * δ r ^ (1 - p))
          = -(p * c * r * (δ r ^ (p - 1) * δ r ^ (1 - p))) := by ring
        _ = -(p * c * r) := by rw [hpow, mul_one]
    linarith
  have hδ0p : 0 < δ 0 ^ p := Real.rpow_pos_of_pos (hpos 0 le_rfl) p
  let r₀ : ℝ := 2 * δ 0 ^ p / (p * c) + 1
  have hr₀_ge1 : 1 ≤ r₀ := by
    have hpos_div : 0 < 2 * δ 0 ^ p / (p * c) := div_pos (by linarith) (mul_pos hp hc)
    dsimp only [r₀]; linarith
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀_ge1
  have hle0 : g r₀ ≤ g 0 := hg_anti le_rfl hr₀_pos.le hr₀_pos.le
  have hsq : r₀ ≤ r₀ ^ 2 := by nlinarith
  have hquad : δ 0 ^ p < (p * c / 2) * r₀ ^ 2 := by
    have h1 : 2 * δ 0 ^ p / (p * c) < r₀ := by dsimp only [r₀]; linarith
    have h2 : 2 * δ 0 ^ p < r₀ * (p * c) := (div_lt_iff₀ (mul_pos hp hc)).mp h1
    nlinarith [mul_pos hp hc]
  have hδr₀p : 0 < δ r₀ ^ p := Real.rpow_pos_of_pos (hpos r₀ hr₀_pos.le) p
  dsimp only [g] at hle0
  linarith [show (p * c / 2) * (0 : ℝ) ^ 2 = 0 by ring]

/-- **Proposition `\label{teoremone}`(A)** (`Polytropic_prestressed12.tex`, lines 2181, 2209–2219):
for `\gamma > 2` and `1 < \beta \le \gamma` (with `\theta > 0` and `\delta_c > 0`), the maximal
radius of existence of the unique strongly regular static polytropic solution is finite
(`R_max < \infty`). -/
theorem teoremone_partA {γ β θ δc : ℝ} {R_max : WithTop ℝ} {δ : ℝ → ℝ}
    (hγ : 2 < γ) (hβ1 : 1 < β) (hβγ : β ≤ γ) (hθ : 0 < θ) (hδc : 0 < δc)
    (hmax : IsMaximalPolyRadialSol γ β θ 0 δc R_max δ) :
    R_max < ⊤ := by
  by_contra hnot
  have htop : R_max = ⊤ := eq_top_iff.mpr (not_lt.mp hnot)
  subst htop
  have hsol : IsPolyRadialSol γ β θ 0 ⊤ δ := hmax.1.1
  have hβ0 : β ≠ 0 := by linarith
  have hmono := hsol.lt_avgDensityStatic_and_deriv_neg hβ0 hθ le_rfl
  let η : ℝ → ℝ := avgDensityStatic δ
  have hη_anti : AntitoneOn η (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (by simpa [staticInterval_top] using hsol.continuousOn_avgDensityStatic) ?_ ?_
    · rw [interior_Ici]
      exact fun r hr ↦ (hsol.hasDerivAt_avgDensityStatic
        (by simpa [staticIntervalOpen_top] using hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      exact fun r hr ↦ (hmono r (by simpa [staticIntervalOpen_top] using hr)).2.le
  have hη_le : ∀ r ∈ Set.Ici (0 : ℝ), η r ≤ δc := fun r hr ↦ by
    have := hη_anti le_rfl hr hr
    simpa [η, hmax.2.1] using this
  have hδ_cont : ContinuousOn δ (Set.Ici 0) := by simpa [staticInterval_top] using hsol.2.1
  have hδ_pos : ∀ r ∈ Set.Ici (0 : ℝ), 0 < δ r := fun r hr ↦
    hsol.2.2.2.1 r (by simpa [staticInterval_top] using hr)
  have hδ_diff : ∀ r > (0 : ℝ), HasDerivAt δ (deriv δ r) r := fun r hr ↦ by
    have hd := hsol.2.2.2.2 r (by simpa [staticIntervalOpen_top] using hr)
    rwa [hd.deriv]
  have htemp : ∀ r > (0 : ℝ),
      deriv δ r ≤ -(θ * r * η r ^ (1 + β - γ) * δ r ^ (2 - β)) := by
    intro r hr
    have hrO : r ∈ staticIntervalOpen ⊤ := by simpa [staticIntervalOpen_top] using hr
    have hδr : 0 < δ r := hδ_pos r hr.le
    have hηr : 0 < η r := hsol.avgDensityStatic_pos (staticIntervalOpen_subset_staticInterval ⊤ hrO)
    have hδ_lt : δ r < η r := (hmono r hrO).1
    have hy_pos : 0 < δ r / η r := div_pos hδr hηr
    have hy_ne1 : δ r / η r ≠ 1 := ((div_lt_one hηr).mpr hδ_lt).ne
    have hB_pos : 0 < polyB β (δ r / η r) := polyB_pos hβ0 hy_pos hy_ne1
    have hd := (hsol.2.2.2.2 r hrO).deriv
    rw [hd, polyRadialRHS_static hηr]
    have hterm1 : 3 * (β - γ) / r * polyB β (δ r / η r) * η r ≤ 0 := by
      have h1 : 3 * (β - γ) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 hB_pos.le) hηr.le
    have hbound : (δ r / η r) ^ (1 - β) *
        (3 * (β - γ) / r * polyB β (δ r / η r) * η r - θ * r * η r ^ (2 - γ) * δ r) ≤
        -((δ r / η r) ^ (1 - β) * (θ * r * η r ^ (2 - γ) * δ r)) := by
      have hpow_nn : 0 ≤ (δ r / η r) ^ (1 - β) := (Real.rpow_pos_of_pos hy_pos _).le
      nlinarith
    have heq : (δ r / η r) ^ (1 - β) * (θ * r * η r ^ (2 - γ) * δ r) =
        θ * r * η r ^ (1 + β - γ) * δ r ^ (2 - β) := by
      rw [Real.div_rpow hδr.le hηr.le, div_eq_mul_inv, ← Real.rpow_neg hηr.le]
      have hηp : η r ^ (-(1 - β)) * η r ^ (2 - γ) = η r ^ (1 + β - γ) :=
        rpow_add_eq hηr (by ring)
      have hδp : δ r ^ (1 - β) * δ r = δ r ^ (2 - β) := rpow_mul_self_eq hδr (by ring)
      calc δ r ^ (1 - β) * η r ^ (-(1 - β)) * (θ * r * η r ^ (2 - γ) * δ r)
          = θ * r * (η r ^ (-(1 - β)) * η r ^ (2 - γ)) * (δ r ^ (1 - β) * δ r) := by ring
        _ = θ * r * η r ^ (1 + β - γ) * δ r ^ (2 - β) := by rw [hηp, hδp]
    linarith
  rcases le_or_gt β (γ - 1) with hle1 | hgt1
  · let c : ℝ := θ * δc ^ (1 + β - γ)
    have hc : 0 < c := mul_pos hθ (Real.rpow_pos_of_pos hδc _)
    refine not_global_of_deriv_le_neg_mul_rpow (p := β - 1) (c := c) (by linarith) hc
      hδ_cont hδ_pos hδ_diff fun r hr ↦ ?_
    have hrO : r ∈ staticIntervalOpen ⊤ := by simpa [staticIntervalOpen_top] using hr
    have hηr : 0 < η r := hsol.avgDensityStatic_pos (staticIntervalOpen_subset_staticInterval ⊤ hrO)
    have hηp : δc ^ (1 + β - γ) ≤ η r ^ (1 + β - γ) :=
      Real.rpow_le_rpow_of_nonpos hηr (hη_le r hr.le) (by linarith)
    have hδr : 0 < δ r := hδ_pos r hr.le
    have h1 : c * r * δ r ^ (1 - (β - 1)) ≤ θ * r * η r ^ (1 + β - γ) * δ r ^ (2 - β) := by
      rw [show 1 - (β - 1) = 2 - β by ring]
      have hδp : 0 < δ r ^ (2 - β) := Real.rpow_pos_of_pos hδr _
      dsimp only [c]
      nlinarith [mul_pos hθ hr, mul_pos (mul_pos hθ hr) hδp]
    linarith [htemp r hr]
  · refine not_global_of_deriv_le_neg_mul_rpow (p := γ - 2) (c := θ) (by linarith) hθ
      hδ_cont hδ_pos hδ_diff fun r hr ↦ ?_
    have hrO : r ∈ staticIntervalOpen ⊤ := by simpa [staticIntervalOpen_top] using hr
    have hδr : 0 < δ r := hδ_pos r hr.le
    have hδ_lt : δ r < η r := (hmono r hrO).1
    have hηp : δ r ^ (1 + β - γ) ≤ η r ^ (1 + β - γ) :=
      Real.rpow_le_rpow hδr.le hδ_lt.le (by linarith)
    have hcomb : δ r ^ (1 + β - γ) * δ r ^ (2 - β) = δ r ^ (3 - γ) :=
      rpow_add_eq hδr (by ring)
    have h1 : θ * r * δ r ^ (1 - (γ - 2)) ≤ θ * r * η r ^ (1 + β - γ) * δ r ^ (2 - β) := by
      rw [show 1 - (γ - 2) = 3 - γ by ring, ← hcomb]
      have hδp : 0 < δ r ^ (2 - β) := Real.rpow_pos_of_pos hδr _
      nlinarith [mul_pos hθ hr, mul_pos (mul_pos hθ hr) hδp]
    linarith [htemp r hr]

end TeoremonePartA

/-! ### 3. Global Lyapunov Function, Barbalat Convergence, and Proposition `\label{teoremone}`(B) -/

section TeoremonePartB

/-- First separable Lyapunov potential `U(y)` with `U'(y) = 3(2 - \gamma)(y - y_P) y^{\beta - 2}`
and global minimum `U(y_P) = 0` on `(0, \infty)`. -/
def lyapunovU (γ β y : ℝ) : ℝ :=
  3 * (2 - γ) * ((y ^ β - staticEqY γ ^ β) / β +
    staticEqY γ / (1 - β) * (y ^ (β - 1) - staticEqY γ ^ (β - 1)))

/-- Defining equation for `lyapunovU`. -/
theorem lyapunovU_def (γ β y : ℝ) :
    lyapunovU γ β y = 3 * (2 - γ) * ((y ^ β - staticEqY γ ^ β) / β +
      staticEqY γ / (1 - β) * (y ^ (β - 1) - staticEqY γ ^ (β - 1))) := rfl

/-- Vanishing of `lyapunovU` at the equilibrium coordinate `y_P`. -/
@[simp, grind =]
theorem lyapunovU_eqY (γ β : ℝ) : lyapunovU γ β (staticEqY γ) = 0 := by
  simp [lyapunovU_def]

/-- Derivative of `lyapunovU` on `(0, \infty)` when `\beta \ne 0` and `\beta \ne 1`. -/
theorem hasDerivAt_lyapunovU {γ β y : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hy : 0 < y) :
    HasDerivAt (lyapunovU γ β) (3 * (2 - γ) * (y - staticEqY γ) * y ^ (β - 2)) y := by
  have h1mβ : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have hd1 := ((Real.hasDerivAt_rpow_const (Or.inl hy.ne') (p := β)).sub_const
    (staticEqY γ ^ β)).div_const β
  have hd2 := ((Real.hasDerivAt_rpow_const (Or.inl hy.ne') (p := β - 1)).sub_const
    (staticEqY γ ^ (β - 1))).const_mul (staticEqY γ / (1 - β))
  refine ((hd1.add hd2).const_mul (3 * (2 - γ))).congr_deriv ?_
  have hp : y ^ (β - 1) = y ^ (β - 2) * y := (rpow_mul_self_eq hy (by ring)).symm
  rw [show β - 1 - 1 = β - 2 by ring, hp]
  field_simp [hβ0, h1mβ]; ring

/-- Global non-negativity `U(y) \ge 0` for all `y > 0` when `\gamma \le 1`, `\beta \ne 0`,
`\beta \ne 1`. -/
theorem lyapunovU_nonneg {γ β y : ℝ} (hγ : γ ≤ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hy : 0 < y) :
    0 ≤ lyapunovU γ β y := by
  have hyP := staticEqY_mem_Ioo hγ
  have hA : 0 < 3 * (2 - γ) := by linarith
  rcases le_or_gt y (staticEqY γ) with hle | hgt
  · have hanti : AntitoneOn (lyapunovU γ β) (Set.Ioc 0 (staticEqY γ)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 (staticEqY γ))
        (fun s hs ↦ (hasDerivAt_lyapunovU hβ0 hβ1 hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Ioc] at hs
          exact (hasDerivAt_lyapunovU hβ0 hβ1 hs.1).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Ioc] at hs
          have hpow : 0 < s ^ (β - 2) := Real.rpow_pos_of_pos hs.1 _
          have hneg : 3 * (2 - γ) * (s - staticEqY γ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr hs.2.le)
          exact mul_nonpos_of_nonpos_of_nonneg hneg hpow.le)
    simpa [lyapunovU_eqY] using hanti ⟨hy, hle⟩ ⟨hyP.1, le_rfl⟩ hle
  · have hmono : MonotoneOn (lyapunovU γ β) (Set.Ici (staticEqY γ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (staticEqY γ))
        (fun s hs ↦
          (hasDerivAt_lyapunovU hβ0 hβ1 (hyP.1.trans_le hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          exact (hasDerivAt_lyapunovU hβ0 hβ1 (hyP.1.trans hs)).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          have hpow : 0 < s ^ (β - 2) := Real.rpow_pos_of_pos (hyP.1.trans hs) _
          have hpos : 0 ≤ 3 * (2 - γ) * (s - staticEqY γ) :=
            mul_nonneg hA.le (sub_nonneg.mpr hs.le)
          exact mul_nonneg hpos hpow.le)
    simpa [lyapunovU_eqY] using hmono le_rfl hgt.le hgt.le

/-- Coercivity of `lyapunovU` as `y \to 0^+` whenever `\gamma \le 1`, `\beta \ne 0`, and
`\beta < 1`: for every `M \in \R`, there exists `y_{\min} \in (0, y_P)` such that `U(y) > M`
for all `y \in (0, y_{\min})`. -/
theorem lyapunovU_coercive_zero {γ β : ℝ} (hγ : γ ≤ 1) (hβ0 : β ≠ 0) (hβ1 : β < 1) (M : ℝ) :
    ∃ y_min ∈ Set.Ioo (0 : ℝ) (staticEqY γ), ∀ y ∈ Set.Ioo (0 : ℝ) y_min, M < lyapunovU γ β y := by
  have hyP := staticEqY_mem_Ioo hγ
  have hA : 0 < 3 * (2 - γ) := by linarith
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have habsβ : 0 < |β| := abs_pos.mpr hβ0
  let yP : ℝ := staticEqY γ
  let c₀ : ℝ := yP ^ β / β + yP ^ β / (1 - β)
  let K : ℝ := 3 * (2 - γ) * (yP / (2 * (1 - β)))
  have hK : 0 < K := mul_pos hA (div_pos hyP.1 (by linarith))
  let B : ℝ := max 1 ((|M| + 3 * (2 - γ) * |c₀| + 1) / K)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let δ₁ : ℝ := min (yP / 2) (|β| * yP / (2 * (1 - β)))
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hyP.1) (div_pos (mul_pos habsβ hyP.1) (by linarith))
  let y_min : ℝ := min δ₁ ((B ^ (1 / (1 - β)))⁻¹)
  have hBinv_pos : 0 < (B ^ (1 / (1 - β)))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hB_pos _)
  have hy_min_pos : 0 < y_min := lt_min hδ₁_pos hBinv_pos
  have hy_min_lt : y_min < yP :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hyP.1)
  refine ⟨y_min, ⟨hy_min_pos, hy_min_lt⟩, fun y hy ↦ ?_⟩
  have hfac : lyapunovU γ β y =
      3 * (2 - γ) * (y ^ (β - 1) * (yP / (1 - β) + y / β) - c₀) := by
    rw [lyapunovU_def]
    have hp1 : y ^ β = y ^ (β - 1) * y := (rpow_mul_self_eq hy.1 (by ring)).symm
    have hp2 : staticEqY γ * staticEqY γ ^ (β - 1) = staticEqY γ ^ β := by
      rw [mul_comm]; exact rpow_mul_self_eq hyP.1 (by ring)
    have hp3 : staticEqY γ / (1 - β) * staticEqY γ ^ (β - 1) = staticEqY γ ^ β / (1 - β) := by
      rw [div_mul_eq_mul_div, hp2]
    dsimp only [yP, c₀]
    rw [hp1, mul_sub (staticEqY γ / (1 - β)), hp3]
    ring
  have hy_δ₁ : y < |β| * yP / (2 * (1 - β)) :=
    lt_of_lt_of_le hy.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hdiv_le : y / |β| ≤ yP / (2 * (1 - β)) := by
    rw [div_le_iff₀ habsβ]
    have hmul : y * (2 * (1 - β)) < |β| * yP := (lt_div_iff₀ (by linarith)).mp hy_δ₁
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have hlin_ge : yP / (2 * (1 - β)) ≤ yP / (1 - β) + y / β := by
    have habs_div : |y / β| = y / |β| := by rw [abs_div, abs_of_pos hy.1]
    have hneg : -(y / |β|) ≤ y / β := by rw [← habs_div]; exact neg_abs_le (y / β)
    have hhalf : yP / (1 - β) = yP / (2 * (1 - β)) + yP / (2 * (1 - β)) := by
      field_simp [h1mβ.ne']; ring
    linarith
  have hy_pow_gt : B < y ^ (β - 1) := by
    have hy_lt_inv : y < (B ^ (1 / (1 - β)))⁻¹ := lt_of_lt_of_le hy.2 (min_le_right _ _)
    have h1 : y ^ (1 - β) < ((B ^ (1 / (1 - β)))⁻¹) ^ (1 - β) :=
      Real.rpow_lt_rpow hy.1.le hy_lt_inv h1mβ
    have h2 : ((B ^ (1 / (1 - β)))⁻¹) ^ (1 - β) = B⁻¹ := by
      rw [Real.inv_rpow (Real.rpow_pos_of_pos hB_pos _).le, ← Real.rpow_mul hB_pos.le,
        one_div_mul_cancel h1mβ.ne', Real.rpow_one]
    rw [h2] at h1
    have h3 : B < (y ^ (1 - β))⁻¹ := by
      have hinv := inv_strictAnti₀ (Real.rpow_pos_of_pos hy.1 (1 - β)) h1
      simpa using hinv
    rwa [← Real.rpow_neg hy.1.le, neg_sub] at h3
  have hU_ge : K * y ^ (β - 1) - 3 * (2 - γ) * c₀ ≤ lyapunovU γ β y := by
    rw [hfac]
    have hpow_pos : 0 < y ^ (β - 1) := Real.rpow_pos_of_pos hy.1 _
    dsimp only [K]
    nlinarith [mul_pos hA hpow_pos]
  have hKB : |M| + 3 * (2 - γ) * |c₀| + 1 ≤ K * B := by
    have hleB : (|M| + 3 * (2 - γ) * |c₀| + 1) / K ≤ B := le_max_right _ _
    exact (div_le_iff₀ hK).mp hleB |> fun h ↦ by linarith
  have hKgt : K * B < K * y ^ (β - 1) := mul_lt_mul_of_pos_left hy_pow_gt hK
  have hc₀_le : 3 * (2 - γ) * c₀ ≤ 3 * (2 - γ) * |c₀| :=
    mul_le_mul_of_nonneg_left (le_abs_self c₀) hA.le
  linarith [le_abs_self M]

/-- Second separable Lyapunov potential `V(W) = W - W_P - W_P \log(W / W_P)`. -/
def lyapunovV (W_P W : ℝ) : ℝ := W - W_P - W_P * Real.log (W / W_P)

/-- Defining equation for `lyapunovV`. -/
theorem lyapunovV_def (W_P W : ℝ) :
    lyapunovV W_P W = W - W_P - W_P * Real.log (W / W_P) := rfl

/-- Global non-negativity `V(W) \ge 0` for `W_P > 0` and `W > 0`. -/
theorem lyapunovV_nonneg {W_P W : ℝ} (hWP : 0 < W_P) (hW : 0 < W) :
    0 ≤ lyapunovV W_P W := by
  rw [lyapunovV_def]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hW hWP)
  have hmul := mul_le_mul_of_nonneg_left hlog hWP.le
  rw [mul_sub, mul_div_cancel₀ _ hWP.ne', mul_one] at hmul
  linarith

/-- Explicit upper bound `W \le 2 (M + W_P \log 2)` from `V(W) \le M`. -/
theorem lyapunovV_upper_bound {W_P W M : ℝ} (hWP : 0 < W_P) (hW : 0 < W)
    (hV : lyapunovV W_P W ≤ M) : W ≤ 2 * (M + W_P * Real.log 2) := by
  rw [lyapunovV_def] at hV
  have h2WP : 0 < 2 * W_P := by linarith
  have hdiv : W / W_P = 2 * (W / (2 * W_P)) := by field_simp [hWP.ne']
  have hlog : Real.log (W / W_P) ≤ Real.log 2 + W / (2 * W_P) - 1 := by
    rw [hdiv, Real.log_mul two_ne_zero (div_pos hW h2WP).ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hW h2WP)]
  have hmul := mul_le_mul_of_nonneg_left hlog hWP.le
  have hcancel : W_P * (Real.log 2 + W / (2 * W_P) - 1) = W_P * Real.log 2 + W / 2 - W_P := by
    field_simp [hWP.ne']
  rw [hcancel] at hmul
  linarith

/-- Derivative of `lyapunovV W_P` at `W > 0`. -/
theorem hasDerivAt_lyapunovV {W_P W : ℝ} (hWP : 0 < W_P) (hW : 0 < W) :
    HasDerivAt (lyapunovV W_P) (1 - W_P / W) W := by
  have hd1 : HasDerivAt (fun s ↦ s - W_P) 1 W := (hasDerivAt_id' W).sub_const W_P
  have hdiv : HasDerivAt (fun s ↦ s / W_P) (1 / W_P) W := (hasDerivAt_id' W).div_const W_P
  have hlog : HasDerivAt (fun s ↦ Real.log (s / W_P)) ((1 / W_P) / (W / W_P)) W :=
    hdiv.log (div_pos hW hWP).ne'
  refine (hd1.sub (hlog.const_mul W_P)).congr_deriv ?_
  field_simp [hWP.ne', hW.ne']

/-- Separable global Lyapunov function `L(y, W) = U(y) + V(\Phi(y_P), W)`. -/
def lyapunovL (γ β y W : ℝ) : ℝ :=
  lyapunovU γ β y + lyapunovV (polyPhi γ β (staticEqY γ)) W

/-- Defining equation for `lyapunovL`. -/
theorem lyapunovL_def (γ β y W : ℝ) :
    lyapunovL γ β y W = lyapunovU γ β y + lyapunovV (polyPhi γ β (staticEqY γ)) W := rfl

/-- Exact dissipation identity along any static polytropic radial solution:
`d/d\xi L(y(\xi), W(\xi)) = 3(2 - \gamma)(y(\xi) - y_P)(\Phi(y(\xi)) - \Phi(y_P))`. -/
private lemma hasDerivAt_lyapunovL_along_static {γ β θ : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hγ : γ ≤ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hθ : 0 < θ)
    (hsol : IsPolyRadialSol γ β θ 0 R δ) {ξ : ℝ} (hξ : (Real.exp ξ : WithTop ℝ) < R) :
    let y : ℝ → ℝ := fun s ↦ δ (Real.exp s) / avgDensityStatic δ (Real.exp s)
    let W : ℝ → ℝ := fun s ↦ θ * (Real.exp s) ^ 2 * avgDensityStatic δ (Real.exp s) ^ (2 - γ)
    HasDerivAt (fun s ↦ lyapunovL γ β (y s) (W s))
      (3 * (2 - γ) * (y ξ - staticEqY γ) *
        (polyPhi γ β (y ξ) - polyPhi γ β (staticEqY γ))) ξ := by
  intro y W
  have hrp : 0 < Real.exp ξ := Real.exp_pos ξ
  have hrO : Real.exp ξ ∈ staticIntervalOpen R := ⟨hrp, hξ⟩
  have hrm := staticIntervalOpen_subset_staticInterval R hrO
  have hηr : 0 < avgDensityStatic δ (Real.exp ξ) := hsol.avgDensityStatic_pos hrm
  have hy_pos : 0 < y ξ := div_pos (hsol.2.2.2.1 _ hrm) hηr
  have hW_pos : 0 < W ξ := mul_pos (mul_pos hθ (sq_pos_of_pos hrp)) (Real.rpow_pos_of_pos hηr _)
  have hWP : 0 < polyPhi γ β (staticEqY γ) := polyPhi_pos hγ hβ0 hβ1 (staticEqY_mem_Ioo hγ)
  have hγ2 : γ ≠ 2 := by linarith
  have hdy : HasDerivAt y (y ξ ^ (2 - β) * (polyPhi γ β (y ξ) - W ξ)) ξ := by
    refine ((static_to_dynSys hsol hξ).1).congr_deriv ?_
    rw [staticDynFieldY_def, polyPhi_def]
    have hp1 : y ξ ^ (2 - β) * y ξ ^ (β - 1) = y ξ := by
      rw [rpow_add_eq hy_pos (by ring : 2 - β + (β - 1) = 1), Real.rpow_one]
    have hp2 : y ξ ^ (1 - β) * y ξ = y ξ ^ (2 - β) := rpow_mul_self_eq hy_pos (by ring)
    dsimp only [y, W]
    calc (polyUpsilon γ β (y ξ) - W ξ * y ξ ^ (1 - β)) * y ξ
        = polyUpsilon γ β (y ξ) * y ξ - W ξ * (y ξ ^ (1 - β) * y ξ) := by ring
      _ = polyUpsilon γ β (y ξ) * (y ξ ^ (2 - β) * y ξ ^ (β - 1)) - W ξ * y ξ ^ (2 - β) := by
          rw [hp1, hp2]
      _ = y ξ ^ (2 - β) * (y ξ ^ (β - 1) * polyUpsilon γ β (y ξ) - W ξ) := by ring
  have hdW : HasDerivAt W (3 * (2 - γ) * (y ξ - staticEqY γ) * W ξ) ξ := by
    refine (hasDerivAt_staticW hsol hξ).congr_deriv ?_
    rw [two_sub_three_mul_eq hγ2]
  have hdU := (hasDerivAt_lyapunovU (γ := γ) hβ0 hβ1 hy_pos).comp ξ hdy
  have hdV := (hasDerivAt_lyapunovV hWP hW_pos).comp ξ hdW
  refine (hdU.add hdV).congr_deriv ?_
  have hy_cancel : y ξ ^ (β - 2) * y ξ ^ (2 - β) = 1 := by
    rw [rpow_add_eq hy_pos (by ring : β - 2 + (2 - β) = 0), Real.rpow_zero]
  have hU_term : 3 * (2 - γ) * (y ξ - staticEqY γ) * y ξ ^ (β - 2) *
      (y ξ ^ (2 - β) * (polyPhi γ β (y ξ) - W ξ)) =
      3 * (2 - γ) * (y ξ - staticEqY γ) * (polyPhi γ β (y ξ) - W ξ) := by
    calc 3 * (2 - γ) * (y ξ - staticEqY γ) * y ξ ^ (β - 2) *
          (y ξ ^ (2 - β) * (polyPhi γ β (y ξ) - W ξ))
        = 3 * (2 - γ) * (y ξ - staticEqY γ) * (y ξ ^ (β - 2) * y ξ ^ (2 - β)) *
          (polyPhi γ β (y ξ) - W ξ) := by ring
      _ = 3 * (2 - γ) * (y ξ - staticEqY γ) * (polyPhi γ β (y ξ) - W ξ) := by
          rw [hy_cancel, mul_one]
  have hV_term : (1 - polyPhi γ β (staticEqY γ) / W ξ) *
      (3 * (2 - γ) * (y ξ - staticEqY γ) * W ξ) =
      3 * (2 - γ) * (y ξ - staticEqY γ) * (W ξ - polyPhi γ β (staticEqY γ)) := by
    field_simp [hW_pos.ne']
  rw [hU_term, hV_term]; ring

/-- Non-positivity of the Lyapunov dissipation on `(0, 1]` when `\gamma \le 1`, `\beta \ne 0`,
`\beta \ne 1`. -/
private lemma lyapunovL_deriv_nonpos {γ β y : ℝ} (hγ : γ ≤ 1) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    3 * (2 - γ) * (y - staticEqY γ) * (polyPhi γ β y - polyPhi γ β (staticEqY γ)) ≤ 0 := by
  have hyP := staticEqY_mem_Ioo hγ
  have hA : 0 < 3 * (2 - γ) := by linarith
  have hanti := strictAntiOn_polyPhi hγ hβ0 hβ1
  rcases le_or_gt y (staticEqY γ) with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hphi : polyPhi γ β (staticEqY γ) < polyPhi γ β y := hanti hy ⟨hyP.1, hyP.2.le⟩ hlt
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr hlt.le)) (sub_nonneg.mpr hphi.le)
  · have hphi : polyPhi γ β y < polyPhi γ β (staticEqY γ) := hanti ⟨hyP.1, hyP.2.le⟩ hy hgt
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hA.le (sub_nonneg.mpr hgt.le)) (sub_nonpos.mpr hphi.le)

/-- Quadratic dissipation lower bound on `[y_min, 1]` when `\gamma \le 1`, `\beta \ne 0`,
`\beta < 1`. -/
private lemma lyapunovL_deriv_le_neg_sq {γ β y_min y : ℝ} (hγ : γ ≤ 1) (hβ0 : β ≠ 0) (hβ1 : β < 1)
    (hy_min_pos : 0 < y_min) (hy_min_le : y_min ≤ staticEqY γ)
    (hy : y ∈ Set.Icc y_min 1) :
    3 * (2 - γ) * (y - staticEqY γ) * (polyPhi γ β y - polyPhi γ β (staticEqY γ)) ≤
      -(9 * (2 - γ) * y_min * (y - staticEqY γ) ^ 2) := by
  have hyP := staticEqY_mem_Ioo hγ
  have hA : 0 < 3 * (2 - γ) := by linarith
  let h : ℝ → ℝ := fun t ↦ polyPhi γ β t + 3 * y_min * t
  have hh_anti : AntitoneOn h (Set.Icc y_min 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y_min 1)
      (fun t ht ↦ ((hasDerivAt_polyPhi hβ0 hβ1.ne (hy_min_pos.trans_le ht.1)).add
        ((hasDerivAt_id' t).const_mul (3 * y_min))).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact ((hasDerivAt_polyPhi hβ0 hβ1.ne (hy_min_pos.trans ht.1)).add
          ((hasDerivAt_id' t).const_mul (3 * y_min))).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := hy_min_pos.trans ht.1
        have hpow_ge : 1 ≤ t ^ (β - 2) := by
          simpa [Real.one_rpow] using
            Real.rpow_le_rpow_of_nonpos ht_pos ht.2.le (by linarith : β - 2 ≤ 0)
        have hlin_ge : y_min ≤ 1 - γ * (1 - t) := by nlinarith [ht.1, ht.2]
        nlinarith)
  have hyP_mem : staticEqY γ ∈ Set.Icc y_min 1 := ⟨hy_min_le, hyP.2.le⟩
  rcases le_or_gt y (staticEqY γ) with hle | hgt
  · have h1 : h (staticEqY γ) ≤ h y := hh_anti hy hyP_mem hle
    dsimp only [h] at h1
    have hphi_ge : 3 * y_min * (staticEqY γ - y) ≤ polyPhi γ β y - polyPhi γ β (staticEqY γ) := by
      linarith
    have hfac : 3 * (2 - γ) * (y - staticEqY γ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr hle)
    have hmul := mul_le_mul_of_nonpos_left hphi_ge hfac
    linarith [show 3 * (2 - γ) * (y - staticEqY γ) * (3 * y_min * (staticEqY γ - y)) =
        -(9 * (2 - γ) * y_min * (y - staticEqY γ) ^ 2) by ring]
  · have h1 : h y ≤ h (staticEqY γ) := hh_anti hyP_mem hy hgt.le
    dsimp only [h] at h1
    have hphi_le : polyPhi γ β y - polyPhi γ β (staticEqY γ) ≤ -3 * y_min * (y - staticEqY γ) := by
      linarith
    have hfac : 0 ≤ 3 * (2 - γ) * (y - staticEqY γ) :=
      mul_nonneg hA.le (sub_nonneg.mpr hgt.le)
    have hmul := mul_le_mul_of_nonneg_left hphi_le hfac
    linarith [show 3 * (2 - γ) * (y - staticEqY γ) * (-3 * y_min * (y - staticEqY γ)) =
        -(9 * (2 - γ) * y_min * (y - staticEqY γ) ^ 2) by ring]

/-- One-dimensional Barbalat lemma for uniformly Lipschitz functions with square-integrable
deviation from `L` on `[0, \infty)`. -/
private lemma barbalat_sq_tendsto {f : ℝ → ℝ} {L C M : ℝ} (hC : 0 < C)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_lip : ∀ s t, 0 ≤ s → 0 ≤ t → |f t - f s| ≤ C * |t - s|)
    (hf_int : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, (f s - L) ^ 2 ≤ M) :
    Tendsto f atTop (𝓝 L) := by
  let g : ℝ → ℝ := fun s ↦ (f s - L) ^ 2
  have hg_cont : ContinuousOn g (Set.Ici 0) := (hf_cont.sub continuousOn_const).pow 2
  have hg_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b := fun a b ha hab ↦
    (hg_cont.mono fun s (hs : s ∈ Set.Icc a b) ↦ ha.trans hs.1).intervalIntegrable_of_Icc hab
  let I : ℝ → ℝ := fun T ↦ if T < 0 then 0 else ∫ s in (0 : ℝ)..T, g s
  have hI_nonneg : ∀ T ≥ (0 : ℝ), 0 ≤ ∫ s in (0 : ℝ)..T, g s := fun T hT ↦
    intervalIntegral.integral_nonneg hT fun s _ ↦ sq_nonneg _
  have hI_mono : Monotone I := by
    intro a b hab
    dsimp only [I]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact hI_nonneg b (not_lt.mp hb)
    · linarith
    · have ha0 : 0 ≤ a := not_lt.mp ha
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 a le_rfl ha0)
        (hg_int a b ha0 hab)]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hab fun s _ ↦ sq_nonneg (f s - L)]
  have hI_bdd : BddAbove (Set.range I) := by
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨T, rfl⟩
    dsimp only [I]
    split_ifs with hT
    · exact le_max_right _ _
    · exact (hf_int T (not_lt.mp hT)).trans (le_max_left _ _)
  have hI_lim : Tendsto I atTop (𝓝 (⨆ T, I T)) := tendsto_atTop_ciSup hI_mono hI_bdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let η : ℝ := (ε / 2) ^ 2 * δ / 2
  have hη : 0 < η := by positivity
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hI_lim η hη
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have htT₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  rw [Real.dist_eq]
  by_contra hge
  push Not at hge
  have hdiff_eq : I (t + δ) - I t = ∫ s in t..(t + δ), g s := by
    have ht_nlt : ¬ t < 0 := not_lt.mpr ht0
    have htd_nlt : ¬ t + δ < 0 := not_lt.mpr (by linarith)
    dsimp only [I]
    rw [ite_eq_right htd_nlt, ite_eq_right ht_nlt]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 t le_rfl ht0)
      (hg_int t (t + δ) ht0 (by linarith))
    linarith
  have hlb : (ε / 2) ^ 2 * δ ≤ ∫ s in t..(t + δ), g s := by
    have hconst : (ε / 2) ^ 2 * δ = ∫ _s in t..(t + δ), (ε / 2) ^ 2 := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hg_int t (t + δ) ht0 (by linarith))
      fun s hs ↦ ?_
    have hs0 : 0 ≤ s := ht0.trans hs.1
    have hstep : |f s - f t| ≤ ε / 2 := by
      have h1 := hf_lip t s ht0 hs0
      have h2 : |s - t| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
      calc |f s - f t| ≤ C * |s - t| := h1
        _ ≤ C * δ := mul_le_mul_of_nonneg_left h2 hC.le
        _ = ε / 2 := by dsimp only [δ]; field_simp [hC.ne']
    have htri : ε / 2 ≤ |f s - L| := by
      have h1 := abs_add_le (f t - f s) (f s - L)
      rw [show f t - f s + (f s - L) = f t - L by ring] at h1
      have h2 : |f t - f s| = |f s - f t| := abs_sub_comm (f t) (f s)
      linarith
    dsimp only [g]
    nlinarith [sq_abs (f s - L)]
  have hub : I (t + δ) - I t < 2 * η := by
    have h1 := hT₀ (t + δ) (by linarith)
    have h2 := hT₀ t htT₀
    rw [Real.dist_eq] at h1 h2
    linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
  dsimp only [η] at hub
  linarith

/-- General global-existence and interior-convergence theorem for static polytropic radial
solutions under `\gamma \le 1`, `\beta \ne 0`, `\beta < 1`, `\theta > 0`, `\delta_c > 0`, proved
via the separable global Lyapunov function `L(y, W) = U(y) + V(\Phi(y_P), W)` and 1D Barbalat
convergence. -/
theorem teoremone_partB_general {γ β θ δc : ℝ} {R_max : WithTop ℝ} {δ : ℝ → ℝ}
    (hγ : γ ≤ 1) (hβ0 : β ≠ 0) (hβ1 : β < 1) (hθ : 0 < θ)
    (hmax : IsMaximalPolyRadialSol γ β θ 0 δc R_max δ) :
    R_max = ⊤ ∧ Tendsto (fun r ↦ δ r / avgDensityStatic δ r) atTop (𝓝 (staticEqY γ)) := by
  have hsol : IsPolyRadialSol γ β θ 0 R_max δ := hmax.1.1
  have hmono := hsol.lt_avgDensityStatic_and_deriv_neg hβ0 hθ le_rfl
  let y : ℝ → ℝ := fun s ↦ δ (Real.exp s) / avgDensityStatic δ (Real.exp s)
  let W : ℝ → ℝ := fun s ↦ θ * (Real.exp s) ^ 2 * avgDensityStatic δ (Real.exp s) ^ (2 - γ)
  let Lfun : ℝ → ℝ := fun s ↦ lyapunovL γ β (y s) (W s)
  have hWP : 0 < polyPhi γ β (staticEqY γ) := polyPhi_pos hγ hβ0 hβ1.ne (staticEqY_mem_Ioo hγ)
  have hy_in : ∀ s : ℝ, (Real.exp s : WithTop ℝ) < R_max → y s ∈ Set.Ioo (0 : ℝ) 1 := by
    intro s hs
    have hrO : Real.exp s ∈ staticIntervalOpen R_max := ⟨Real.exp_pos s, hs⟩
    have hrm := staticIntervalOpen_subset_staticInterval R_max hrO
    have hδp : 0 < δ (Real.exp s) := hsol.2.2.2.1 _ hrm
    have hηp : 0 < avgDensityStatic δ (Real.exp s) := hsol.avgDensityStatic_pos hrm
    exact ⟨div_pos hδp hηp, (div_lt_one hηp).mpr (hmono _ hrO).1⟩
  have hW_pos : ∀ s : ℝ, (Real.exp s : WithTop ℝ) < R_max → 0 < W s := by
    intro s hs
    have hrO : Real.exp s ∈ staticIntervalOpen R_max := ⟨Real.exp_pos s, hs⟩
    have hηp : 0 < avgDensityStatic δ (Real.exp s) :=
      hsol.avgDensityStatic_pos (staticIntervalOpen_subset_staticInterval R_max hrO)
    exact mul_pos (mul_pos hθ (sq_pos_of_pos (Real.exp_pos s))) (Real.rpow_pos_of_pos hηp _)
  have hL_anti : ∀ ξ₀ ξ₁ : ℝ, ξ₀ ≤ ξ₁ → (Real.exp ξ₁ : WithTop ℝ) < R_max →
      Lfun ξ₁ ≤ Lfun ξ₀ := by
    intro ξ₀ ξ₁ hle hξ₁
    have hsub : ∀ s ∈ Set.Icc ξ₀ ξ₁, (Real.exp s : WithTop ℝ) < R_max := fun s hs ↦
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Real.exp_le_exp.mpr hs.2)) hξ₁
    have hanti : AntitoneOn Lfun (Set.Icc ξ₀ ξ₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ξ₀ ξ₁)
        (fun s hs ↦ (hasDerivAt_lyapunovL_along_static hγ hβ0 hβ1.ne hθ hsol
          (hsub s hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hasDerivAt_lyapunovL_along_static hγ hβ0 hβ1.ne hθ hsol
          (hsub s (interior_subset hs))).hasDerivWithinAt)
        (fun s hs ↦ by
          have hy := hy_in s (hsub s (interior_subset hs))
          exact lyapunovL_deriv_nonpos hγ hβ0 hβ1.ne ⟨hy.1, hy.2.le⟩)
    exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  -- Step 1: Global existence `R_max = ⊤`.
  have htop : R_max = ⊤ := by
    cases R_max with
    | top => rfl
    | coe R₀ =>
      exfalso
      have hR₀ : 0 < R₀ := WithTop.coe_pos.mp hsol.1
      let r₀ : ℝ := R₀ / 2
      have hr₀_pos : 0 < r₀ := half_pos hR₀
      have hr₀_lt : r₀ < R₀ := half_lt_self hR₀
      let ξ₀ : ℝ := Real.log r₀
      obtain ⟨y_min, hy_min_mem, hy_min_gt⟩ := lyapunovU_coercive_zero hγ hβ0 hβ1 (Lfun ξ₀)
      have hge : ∀ r ∈ Set.Ico r₀ R₀, y_min ≤ δ r / avgDensityStatic δ r := by
        intro r hr
        have hr_pos : 0 < r := hr₀_pos.trans_le hr.1
        have hξ_ge : ξ₀ ≤ Real.log r := Real.log_le_log hr₀_pos hr.1
        have hξ_lt : (Real.exp (Real.log r) : WithTop ℝ) < (R₀ : WithTop ℝ) := by
          rw [Real.exp_log hr_pos]; exact WithTop.coe_lt_coe.mpr hr.2
        have hL_le : Lfun (Real.log r) ≤ Lfun ξ₀ := hL_anti ξ₀ (Real.log r) hξ_ge hξ_lt
        have hV_nn : 0 ≤ lyapunovV (polyPhi γ β (staticEqY γ)) (W (Real.log r)) :=
          lyapunovV_nonneg hWP (hW_pos (Real.log r) hξ_lt)
        have hU_le : lyapunovU γ β (y (Real.log r)) ≤ Lfun ξ₀ := by
          dsimp only [Lfun] at hL_le; rw [lyapunovL_def] at hL_le; linarith
        have hy_eq : y (Real.log r) = δ r / avgDensityStatic δ r := by
          dsimp only [y]; rw [Real.exp_log hr_pos]
        by_contra hlt
        push Not at hlt
        have hy_pos : 0 < y (Real.log r) := (hy_in (Real.log r) hξ_lt).1
        have hgt := hy_min_gt (y (Real.log r)) ⟨hy_pos, hy_eq ▸ hlt⟩
        linarith
      have hlim0 := (hmax.tendsto_zero_of_lt_top hβ0 hθ le_rfl).2.2
      have hge0 : y_min ≤ 0 := ge_of_tendsto hlim0
        (Filter.mem_of_superset (Ioo_mem_nhdsLT hr₀_lt) fun r hr ↦ hge r ⟨hr.1.le, hr.2⟩)
      linarith [hy_min_mem.1]
  refine ⟨htop, ?_⟩
  subst htop
  -- Step 2: Uniform compact confinement of `y` and `W` on `[0, ∞)`.
  have hlt_top : ∀ s : ℝ, (Real.exp s : WithTop ℝ) < ⊤ := fun _ ↦ WithTop.coe_lt_top _
  obtain ⟨y_min, hy_min_mem, hy_min_gt⟩ := lyapunovU_coercive_zero hγ hβ0 hβ1 (Lfun 0)
  have hy_bounds : ∀ s ≥ (0 : ℝ), y s ∈ Set.Icc y_min 1 := by
    intro s hs
    have hyO := hy_in s (hlt_top s)
    refine ⟨?_, hyO.2.le⟩
    have hL_le : Lfun s ≤ Lfun 0 := hL_anti 0 s hs (hlt_top s)
    have hV_nn : 0 ≤ lyapunovV (polyPhi γ β (staticEqY γ)) (W s) :=
      lyapunovV_nonneg hWP (hW_pos s (hlt_top s))
    have hU_le : lyapunovU γ β (y s) ≤ Lfun 0 := by
      dsimp only [Lfun] at hL_le; rw [lyapunovL_def] at hL_le; linarith
    by_contra hlt
    push Not at hlt
    linarith [hy_min_gt (y s) ⟨hyO.1, hlt⟩]
  let W_max : ℝ := 2 * (Lfun 0 + polyPhi γ β (staticEqY γ) * Real.log 2)
  have hW_le : ∀ s ≥ (0 : ℝ), W s ≤ W_max := by
    intro s hs
    have hL_le : Lfun s ≤ Lfun 0 := hL_anti 0 s hs (hlt_top s)
    have hU_nn : 0 ≤ lyapunovU γ β (y s) :=
      lyapunovU_nonneg hγ hβ0 hβ1.ne (hy_in s (hlt_top s)).1
    have hV_le : lyapunovV (polyPhi γ β (staticEqY γ)) (W s) ≤ Lfun 0 := by
      dsimp only [Lfun] at hL_le; rw [lyapunovL_def] at hL_le; linarith
    exact lyapunovV_upper_bound hWP (hW_pos s (hlt_top s)) hV_le
  -- Step 3: Uniform Lipschitz bound for `y` and `L²`-integrability of `y - y_P` on `[0, ∞)`.
  have hΦ_ym : 0 < polyPhi γ β y_min :=
    polyPhi_pos hγ hβ0 hβ1.ne ⟨hy_min_mem.1, hy_min_mem.2.trans (staticEqY_mem_Ioo hγ).2⟩
  let C : ℝ := polyPhi γ β y_min + |W_max| + 1
  have hC : 0 < C := by positivity
  have hy_deriv_bd : ∀ s ≥ (0 : ℝ), ∃ d, HasDerivAt y d s ∧ |d| ≤ C := by
    intro s hs
    have hyO := hy_in s (hlt_top s)
    have hyB := hy_bounds s hs
    have hWp := hW_pos s (hlt_top s)
    have hWl := hW_le s hs
    have hdy : HasDerivAt y (y s ^ (2 - β) * (polyPhi γ β (y s) - W s)) s := by
      refine ((static_to_dynSys hsol (hlt_top s)).1).congr_deriv ?_
      rw [staticDynFieldY_def, polyPhi_def]
      have hp1 : y s ^ (2 - β) * y s ^ (β - 1) = y s := by
        rw [rpow_add_eq hyO.1 (by ring : 2 - β + (β - 1) = 1), Real.rpow_one]
      have hp2 : y s ^ (1 - β) * y s = y s ^ (2 - β) := rpow_mul_self_eq hyO.1 (by ring)
      dsimp only [y, W]
      calc (polyUpsilon γ β (y s) - W s * y s ^ (1 - β)) * y s
          = polyUpsilon γ β (y s) * y s - W s * (y s ^ (1 - β) * y s) := by ring
        _ = polyUpsilon γ β (y s) * (y s ^ (2 - β) * y s ^ (β - 1)) - W s * y s ^ (2 - β) := by
            rw [hp1, hp2]
        _ = y s ^ (2 - β) * (y s ^ (β - 1) * polyUpsilon γ β (y s) - W s) := by ring
    refine ⟨_, hdy, ?_⟩
    have hpow_le : y s ^ (2 - β) ≤ 1 := by
      simpa [Real.one_rpow] using Real.rpow_le_rpow hyO.1.le hyO.2.le (by linarith : 0 ≤ 2 - β)
    have hpow_pos : 0 < y s ^ (2 - β) := Real.rpow_pos_of_pos hyO.1 _
    have hΦ_nn : 0 ≤ polyPhi γ β (y s) := (polyPhi_pos hγ hβ0 hβ1.ne hyO).le
    have hΦ_le : polyPhi γ β (y s) ≤ polyPhi γ β y_min := by
      rcases eq_or_lt_of_le hyB.1 with heq | hlt
      · rw [heq]
      · exact (strictAntiOn_polyPhi hγ hβ0 hβ1.ne ⟨hy_min_mem.1, hy_min_mem.2.le.trans
          (staticEqY_mem_Ioo hγ).2.le⟩ ⟨hyO.1, hyO.2.le⟩ hlt).le
    have habs_sub : |polyPhi γ β (y s) - W s| ≤ C := by
      rw [abs_le]
      exact ⟨by linarith [le_abs_self W_max], by linarith [abs_nonneg W_max]⟩
    calc |y s ^ (2 - β) * (polyPhi γ β (y s) - W s)|
        = y s ^ (2 - β) * |polyPhi γ β (y s) - W s| := by
          rw [abs_mul, abs_of_pos hpow_pos]
      _ ≤ 1 * C := mul_le_mul hpow_le habs_sub (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hy_cont : ContinuousOn y (Set.Ici 0) := fun s hs ↦
    let ⟨_, hd, _⟩ := hy_deriv_bd s hs
    hd.continuousAt.continuousWithinAt
  have hy_lip : ∀ s t, 0 ≤ s → 0 ≤ t → |y t - y s| ≤ C * |t - s| := by
    intro s t hs ht
    wlog hst : s ≤ t generalizing s t
    · rw [abs_sub_comm (y t), abs_sub_comm t]
      exact this t s ht hs (le_of_not_ge hst)
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y (deriv y) hlt
        (hy_cont.mono fun x (hx : x ∈ Set.Icc s t) ↦ hs.trans hx.1)
        (fun x hx ↦ by
          obtain ⟨d, hd, _⟩ := hy_deriv_bd x (hs.trans hx.1.le)
          rwa [hd.deriv])
      obtain ⟨d, hd, hle⟩ := hy_deriv_bd c (hs.trans hc.1.le)
      rw [hd.deriv] at hslope
      have hts : 0 < t - s := sub_pos.mpr hlt
      have heq : y t - y s = d * (t - s) := ((eq_div_iff hts.ne').mp hslope).symm
      rw [heq, abs_mul, abs_of_pos hts]
      exact mul_le_mul_of_nonneg_right hle hts.le
  let cD : ℝ := 9 * (2 - γ) * y_min
  have hcD : 0 < cD := mul_pos (by linarith) hy_min_mem.1
  have hy_int : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, (y s - staticEqY γ) ^ 2 ≤ Lfun 0 / cD := by
    intro T hT
    let D : ℝ → ℝ := fun s ↦
      -(3 * (2 - γ) * (y s - staticEqY γ) * (polyPhi γ β (y s) - polyPhi γ β (staticEqY γ)))
    have hL_deriv : ∀ s ∈ Set.uIcc 0 T, HasDerivAt Lfun (-D s) s := fun s _ ↦ by
      have hd := hasDerivAt_lyapunovL_along_static hγ hβ0 hβ1.ne hθ hsol (hlt_top s)
      simpa [Lfun, D, neg_neg] using hd
    have hyT : ContinuousOn y (Set.Icc 0 T) :=
      hy_cont.mono fun _ (hs : _ ∈ Set.Icc 0 T) ↦ hs.1
    have hD_cont : ContinuousOn D (Set.Icc 0 T) := by
      have hPhi_cont : ContinuousOn (fun s ↦ polyPhi γ β (y s)) (Set.Icc 0 T) := fun s hs ↦
        (hasDerivAt_polyPhi hβ0 hβ1.ne (hy_in s (hlt_top s)).1).continuousAt.comp_continuousWithinAt
          (hyT s hs)
      exact (((continuousOn_const.mul (hyT.sub continuousOn_const)).mul
        (hPhi_cont.sub continuousOn_const)).neg)
    have hD_int : IntervalIntegrable (fun s ↦ -D s) volume 0 T :=
      (hD_cont.neg).intervalIntegrable_of_Icc hT
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv hD_int
    have hL_nn : 0 ≤ Lfun T := add_nonneg
      (lyapunovU_nonneg hγ hβ0 hβ1.ne (hy_in T (hlt_top T)).1)
      (lyapunovV_nonneg hWP (hW_pos T (hlt_top T)))
    have hD_le : ∫ s in (0 : ℝ)..T, D s ≤ Lfun 0 := by
      rw [intervalIntegral.integral_neg] at hftc
      linarith
    have hsq_le : ∫ s in (0 : ℝ)..T, cD * (y s - staticEqY γ) ^ 2 ≤ ∫ s in (0 : ℝ)..T, D s := by
      refine intervalIntegral.integral_mono_on hT
        ((continuousOn_const.mul ((hyT.sub continuousOn_const).pow 2)).intervalIntegrable_of_Icc hT)
        (hD_cont.intervalIntegrable_of_Icc hT) fun s hs ↦ ?_
      have hbound := lyapunovL_deriv_le_neg_sq hγ hβ0 hβ1 hy_min_mem.1 hy_min_mem.2.le
        (hy_bounds s hs.1)
      dsimp only [D, cD]; linarith
    rw [intervalIntegral.integral_const_mul] at hsq_le
    exact (le_div_iff₀ hcD).mpr (by nlinarith)
  have hy_lim : Tendsto y atTop (𝓝 (staticEqY γ)) :=
    barbalat_sq_tendsto hC hy_cont hy_lip hy_int
  have hcomp : Tendsto (fun r ↦ y (Real.log r)) atTop (𝓝 (staticEqY γ)) :=
    hy_lim.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  dsimp only [y]; rw [Real.exp_log hr]

/-- **Proposition `\label{teoremone}`(B)** (`Polytropic_prestressed12.tex`, lines 2182, 2223–2247):
if `0 < \gamma \le \beta < 1` or `\beta < \gamma \le 1` (with `\beta \ne 0` and `\theta > 0`),
then `R_max = \infty` and `\lim_{r \to \infty} y(r) = (4 - 3\gamma)/(3(2 - \gamma))`. -/
theorem teoremone_partB {γ β θ δc : ℝ} {R_max : WithTop ℝ} {δ : ℝ → ℝ}
    (hβ0 : β ≠ 0) (hθ : 0 < θ)
    (hcase : (0 < γ ∧ γ ≤ β ∧ β < 1) ∨ (β < γ ∧ γ ≤ 1))
    (hmax : IsMaximalPolyRadialSol γ β θ 0 δc R_max δ) :
    R_max = ⊤ ∧ Tendsto (fun r ↦ δ r / avgDensityStatic δ r) atTop (𝓝 (staticEqY γ)) := by
  have hγ : γ ≤ 1 := by rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hβ1 : β < 1 := by rcases hcase with ⟨_, _, h2⟩ | ⟨h1, h2⟩ <;> linarith
  exact teoremone_partB_general hγ hβ0 hβ1 hθ hmax

/-- **Appendix Proposition `\label{teoremone}`** (`Polytropic_prestressed12.tex`, lines 2178–2248):
for all `\gamma \in \R`, `\beta \ne 0`, `\theta > 0`, and `\delta_c > 0`, the static polytropic
system `\eqref{deltastat}` admits a unique maximal strongly regular solution `(R_max, \delta)` with
`\delta(0) = \eta(0) = \delta_c`, satisfying parts (A) and (B). -/
theorem proposition_teoremone {γ β θ δc : ℝ} (hβ0 : β ≠ 0) (hθ : 0 < θ) (hδc : 0 < δc) :
    ∃ R_max : WithTop ℝ, 0 < R_max ∧ ∃ δ : ℝ → ℝ,
      IsMaximalPolyRadialSol γ β θ 0 δc R_max δ ∧
      (∀ (R' : WithTop ℝ) (δ' : ℝ → ℝ), IsMaximalPolyRadialSol γ β θ 0 δc R' δ' →
        R' = R_max ∧ Set.EqOn δ' δ (staticInterval R_max)) ∧
      (2 < γ → 1 < β → β ≤ γ → R_max < ⊤) ∧
      (((0 < γ ∧ γ ≤ β ∧ β < 1) ∨ (β < γ ∧ γ ≤ 1)) →
        R_max = ⊤ ∧ Tendsto (fun r ↦ δ r / avgDensityStatic δ r) atTop (𝓝 (staticEqY γ))) := by
  obtain ⟨R_max, hRpos, δ, hmax, huniq⟩ :=
    existsUnique_maximalPolyRadialSol (γ := γ) (θ := θ) (α := 0) hβ0 hδc
  exact ⟨R_max, hRpos, δ, hmax, huniq,
    fun hγ hβ1 hβγ ↦ teoremone_partA hγ hβ1 hβγ hθ hδc hmax,
    fun hcase ↦ teoremone_partB hβ0 hθ hcase hmax⟩

end TeoremonePartB

end Papers.arxiv_2104_11126

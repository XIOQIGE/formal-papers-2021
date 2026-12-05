module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.BesselKernel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11617.BatterySPMModel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5.3.1: Positive-Electrode Observer Model, Coordinate Change, and Error Reduction

Formalizes Section 5.3.1 of Koga and Krstic (`arXiv:2111.11617v1`) under standard Lean axioms:
repaired exact and literal printed observer gains (`batteryGainP`, `batteryGainQ`,
`batteryGainPLit`, `batteryGainQLit`), positive-electrode plant (`IsBatteryPosPlant`) and PDE-ODE
observer (`IsBatteryPosObserver`), plant-minus-observer error reduction
(`isBatterySphericalError_sub`), and spherical-to-Cartesian equivalence
(`isBatteryCartesianError_of_spherical`).

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`):
  `\eqref{Ch8:eqn:cs:pos:PDE}`–`\eqref{Ch8:eqn:cs:pos:BC2}`,
  `\eqref{Ch8:eqn:cs:obs:PDE}`–`\eqref{Ch8:ODE-observer}`,
  `\eqref{Ch8:Pgain}`–`\eqref{Ch8:Qgain}`,
  `\eqref{Ch8:eqn:cs:err:PDE}`–`\eqref{Ch8:s-property2}`.

## Formalization Notes

* Literal printed `\eqref{Ch8:Pgain}` (`I₂(z)/z` vs `I₂(z)/z²`) and `\eqref{Ch8:Qgain}`
  (`(D/Rₚ)(λ̄ s / 2 + 1)` vs `D(λ̄ s / 2 + 1/Rₚ)`) fail `\eqref{Ch8:Pcond}`–`\eqref{Ch8:Qcond}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11617

open Filter MeasureTheory PDE.Backstepping Set Topology

/-! ### 1. Positive-Electrode Observer Gains: Repaired Exact vs. Literal Printed -/

/-- Repaired exact distributed observer gain `P(r̂ₚ, r)` for the positive electrode, uniquely
solving the transformed backstepping condition for the Goursat kernel derivative. -/
def batteryGainP (D Rp lam rphat r : ℝ) : ℝ :=
  D * (lam / D) ^ 2 * (Rp / r) * (r - rphat) * (Rp - rphat) *
    normalizedBesselI 2 ((lam / D) * ((Rp - rphat) ^ 2 - (r - rphat) ^ 2))

/-- Definitional unfolding of `batteryGainP`. -/
theorem batteryGainP_def (D Rp lam rphat r : ℝ) :
    batteryGainP D Rp lam rphat r =
      D * (lam / D) ^ 2 * (Rp / r) * (r - rphat) * (Rp - rphat) *
        normalizedBesselI 2 ((lam / D) * ((Rp - rphat) ^ 2 - (r - rphat) ^ 2)) := by rfl

/-- Repaired exact boundary observer gain `Q(r̂ₚ)` for the positive electrode, uniquely solving
the transformed backstepping diagonal boundary condition. -/
def batteryGainQ (D Rp lam rphat : ℝ) : ℝ :=
  D * ((lam / D) / 2 * (Rp - rphat) + 1 / Rp)

/-- Definitional unfolding of `batteryGainQ`. -/
theorem batteryGainQ_def (D Rp lam rphat : ℝ) :
    batteryGainQ D Rp lam rphat = D * ((lam / D) / 2 * (Rp - rphat) + 1 / Rp) := by rfl

/-- Literal printed distributed observer gain formula with `I₂(z) / z`. -/
def batteryGainPLit (D Rp lam rphat r : ℝ) : ℝ :=
  let s := Rp - rphat; let l := r - rphat
  let z := Real.sqrt ((lam / D) * (s ^ 2 - l ^ 2))
  D * (lam / D) ^ 2 * (Rp / r) * l * s * (Real.besselI 2 z / z)

/-- Definitional unfolding of `batteryGainPLit`. -/
theorem batteryGainPLit_def (D Rp lam rphat r : ℝ) :
    batteryGainPLit D Rp lam rphat r =
      D * (lam / D) ^ 2 * (Rp / r) * (r - rphat) * (Rp - rphat) *
        (Real.besselI 2 (Real.sqrt ((lam / D) * ((Rp - rphat) ^ 2 - (r - rphat) ^ 2))) /
          Real.sqrt ((lam / D) * ((Rp - rphat) ^ 2 - (r - rphat) ^ 2))) := by rfl

/-- Literal printed boundary observer gain formula `(D / Rₚ) * ((λ / D) / 2 * (Rₚ - r̂ₚ) + 1)`. -/
def batteryGainQLit (D Rp lam rphat : ℝ) : ℝ :=
  (D / Rp) * ((lam / D) / 2 * (Rp - rphat) + 1)

/-- Definitional unfolding of `batteryGainQLit`. -/
theorem batteryGainQLit_def (D Rp lam rphat : ℝ) :
    batteryGainQLit D Rp lam rphat = (D / Rp) * ((lam / D) / 2 * (Rp - rphat) + 1) := by rfl

/-- Modified Bessel `I₂(z) / z²` representation of `batteryGainP` on the strict shell region. -/
theorem batteryGainP_eq_besselI_div_sq {D Rp lam rphat r : ℝ}
    (hD : 0 < D) (hlam : 0 < lam) (hdiff : 0 < (Rp - rphat) ^ 2 - (r - rphat) ^ 2) :
    let z := Real.sqrt ((lam / D) * ((Rp - rphat) ^ 2 - (r - rphat) ^ 2))
    batteryGainP D Rp lam rphat r =
      D * (lam / D) ^ 2 * (Rp / r) * (r - rphat) * (Rp - rphat) *
        (Real.besselI 2 z / z ^ 2) := by
  intro z
  have hζ : 0 < (lam / D) * ((Rp - rphat) ^ 2 - (r - rphat) ^ 2) :=
    mul_pos (div_pos hlam hD) hdiff
  have hz_sq : z ^ 2 = (lam / D) * ((Rp - rphat) ^ 2 - (r - rphat) ^ 2) := Real.sq_sqrt hζ.le
  rw [batteryGainP_def, ← hz_sq]
  have hb := normalizedBesselI_sq_eq_besselI_div 2 (Real.sqrt_pos.mpr hζ)
  rw [Nat.cast_ofNat] at hb
  rw [hb]

/-! ### 2. Spherical-to-Cartesian Change of Coordinate -/

/-- Cartesian transformed estimation error state `ũ(x, t) = (Rₚ - x) c̃(Rₚ - x, t)`. -/
def batteryCoordU (Rp : ℝ) (ctilde : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (Rp - x) * ctilde (Rp - x) t

/-- Definitional unfolding of `batteryCoordU`. -/
theorem batteryCoordU_def (Rp : ℝ) (ctilde : ℝ → ℝ → ℝ) (x t : ℝ) :
    batteryCoordU Rp ctilde x t = (Rp - x) * ctilde (Rp - x) t := by rfl

/-- Transformed moving shell thickness `s(t) = Rₚ - rₚ(t)`. -/
def batteryShellWidth (Rp : ℝ) (rp : ℝ → ℝ) (t : ℝ) : ℝ := Rp - rp t

/-- Definitional unfolding of `batteryShellWidth`. -/
theorem batteryShellWidth_def (Rp : ℝ) (rp : ℝ → ℝ) (t : ℝ) :
    batteryShellWidth Rp rp t = Rp - rp t := by rfl

/-- Transformed distributed observer gain `P̄(s, x) = ((Rₚ - x) / Rₚ) P(Rₚ - s, Rₚ - x)`. -/
def batteryTransformedGainP (D Rp lam st x : ℝ) : ℝ :=
  ((Rp - x) / Rp) * batteryGainP D Rp lam (Rp - st) (Rp - x)

/-- Definitional unfolding of `batteryTransformedGainP`. -/
theorem batteryTransformedGainP_def (D Rp lam st x : ℝ) :
    batteryTransformedGainP D Rp lam st x =
      ((Rp - x) / Rp) * batteryGainP D Rp lam (Rp - st) (Rp - x) := by rfl

/-- Transformed boundary observer gain `Q̄(s) = 1 / Rₚ - Q(Rₚ - s) / D`. -/
def batteryTransformedGainQ (D Rp lam st : ℝ) : ℝ :=
  1 / Rp - batteryGainQ D Rp lam (Rp - st) / D

/-- Definitional unfolding of `batteryTransformedGainQ`. -/
theorem batteryTransformedGainQ_def (D Rp lam st : ℝ) :
    batteryTransformedGainQ D Rp lam st = 1 / Rp - batteryGainQ D Rp lam (Rp - st) / D := by rfl

/-- Closed spherical space-time shell domain `{(r, t) | 0 ≤ t, rₚ(t) ≤ r ≤ Rₚ}`. -/
def batterySphericalDomain (Rp : ℝ) (rp : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp}

/-- Definitional unfolding of `batterySphericalDomain`. -/
theorem batterySphericalDomain_def (Rp : ℝ) (rp : ℝ → ℝ) :
    batterySphericalDomain Rp rp = {p : ℝ × ℝ | 0 ≤ p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp} := by rfl

/-- Membership characterization for `batterySphericalDomain`. -/
@[simp]
theorem mem_batterySphericalDomain {Rp : ℝ} {rp : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ batterySphericalDomain Rp rp ↔ 0 ≤ p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp := by rfl

/-- Closed Cartesian space-time domain `{(x, t) | 0 ≤ t, 0 ≤ x ≤ s(t)}`. -/
def batteryCartesianDomain (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}

/-- Definitional unfolding of `batteryCartesianDomain`. -/
theorem batteryCartesianDomain_def (s : ℝ → ℝ) :
    batteryCartesianDomain s = {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2} := by rfl

/-- Membership characterization for `batteryCartesianDomain`. -/
@[simp]
theorem mem_batteryCartesianDomain {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ batteryCartesianDomain s ↔ 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2 := by rfl

/-- Equivalence between shrinking-core interface properties for `rₚ(t)` and expanding-shell
properties for `s(t) = Rₚ - rₚ(t)`. -/
theorem battery_shrinking_core_equiv (Rp : ℝ) (rp : ℝ → ℝ) (t : ℝ) :
    (deriv rp t < 0 ↔ 0 < deriv (batteryShellWidth Rp rp) t) ∧
      ((0 ≤ rp t ∧ rp t < Rp) ↔
        (0 < batteryShellWidth Rp rp t ∧ batteryShellWidth Rp rp t ≤ Rp)) := by
  have hderiv : deriv (batteryShellWidth Rp rp) t = -deriv rp t := by
    change deriv (fun τ ↦ Rp - rp τ) t = -deriv rp t
    exact deriv_const_sub Rp
  refine ⟨by rw [hderiv]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ?_⟩
  simp only [batteryShellWidth_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Equality between the weighted spherical `L²` norm of `c̃` and the unweighted Cartesian `L²`
norm of `ũ(x, t) = (Rₚ - x) c̃(Rₚ - x, t)`. -/
theorem battery_weighted_l2_eq_cartesian (Rp : ℝ) (rp : ℝ → ℝ)
    (ctilde : ℝ → ℝ → ℝ) (t : ℝ) :
    ∫ r in rp t..Rp, r ^ 2 * ctilde r t ^ 2 =
      ∫ x in (0 : ℝ)..(Rp - rp t), batteryCoordU Rp ctilde x t ^ 2 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r ↦ r ^ 2 * ctilde r t ^ 2) Rp (a := 0) (b := Rp - rp t)
  simp only [sub_zero, sub_sub_cancel] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [batteryCoordU_def, mul_pow]

/-- Exact backstepping gain identity `P̄(s, x) = D p_{ȳ}(s - x, s)`. -/
theorem batteryTransformedGainP_eq_p_deriv {D Rp lam st x : ℝ}
    (hRp : 0 < Rp) (hx : x ≤ st) (hst : st ≤ Rp) :
    batteryTransformedGainP D Rp lam st x = D * goursatKernelDv (lam / D) (st - x) st := by
  rw [batteryTransformedGainP_def, batteryGainP_def, goursatKernelDv_def]
  have hsub1 : Rp - x - (Rp - st) = st - x := by ring
  have hsub2 : Rp - (Rp - st) = st := by ring
  rw [hsub1, hsub2]
  by_cases hxr : Rp - x = 0
  · have hxs : st - x = 0 := by linarith
    simp [hxr, hxs]
  · field_simp [hRp.ne', hxr]

/-- Exact backstepping boundary gain identity `Q̄(s) = -p(s, s)`. -/
theorem batteryTransformedGainQ_eq_neg_p_diag {D Rp lam st : ℝ} (hD : D ≠ 0) :
    batteryTransformedGainQ D Rp lam st = -goursatKernel (lam / D) st st := by
  rw [batteryTransformedGainQ_def, batteryGainQ_def, goursatKernel_diag]
  have hsub : Rp - (Rp - st) = st := by ring
  rw [hsub]; field_simp [hD]; ring

/-! ### 3. Positive-Electrode Plant, Observer, and Spherical/Cartesian Error Systems -/

/-- Classical positive-electrode lithium-ion concentration plant on `(rₚ(t), R_{p,+}]` solving
`\eqref{Ch8:eqn:cs:pos:PDE}`–`\eqref{Ch8:eqn:cs:pos:BC2}` with `C²` spatial `derivWithin`
regularity on `[rₚ(t), R_{p,+}]`. -/
structure IsBatteryPosPlant
    (epsPos RpPos LPos DPos F cβ : ℝ) (I rp : ℝ → ℝ) (cPos : ℝ → ℝ → ℝ) : Prop where
  /-- Moving interface confinement `0 ≤ rₚ(t) < R_{p,+}` on `[0, ∞)`. -/
  rp_bounds : ∀ t ≥ 0, 0 ≤ rp t ∧ rp t < RpPos
  /-- Continuity of the moving interface on `[0, ∞)`. -/
  rp_cont : ContinuousOn rp (Set.Ici 0)
  /-- Differentiability of the moving interface on `(0, ∞)`. -/
  rp_diff : ∀ t > 0, DifferentiableAt ℝ rp t
  /-- Continuity of the interface velocity on `(0, ∞)`. -/
  rp_deriv_cont : ContinuousOn (deriv rp) (Set.Ioi 0)
  /-- Continuity of the plant shell concentration on the closed moving domain. -/
  cPos_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cPos p.1 p.2) (batterySphericalDomain RpPos rp)
  /-- First spatial differentiability on `[rₚ(t), R_{p,+}]` for every `t > 0`. -/
  cPos_diff_r : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) RpPos,
    DifferentiableWithinAt ℝ (fun ρ ↦ cPos ρ t) (Set.Icc (rp t) RpPos) r
  /-- Second spatial differentiability on `[rₚ(t), R_{p,+}]` for every `t > 0`. -/
  cPos_diff_rr : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) RpPos, DifferentiableWithinAt ℝ
    (fun ρ ↦ derivWithin (fun ξ ↦ cPos ξ t) (Set.Icc (rp t) RpPos) ρ) (Set.Icc (rp t) RpPos) r
  /-- Joint continuity of the first spatial derivative for `t > 0`. -/
  cPos_deriv_r_cont : ContinuousOn (fun p : ℝ × ℝ ↦
    derivWithin (fun ξ ↦ cPos ξ p.2) (Set.Icc (rp p.2) RpPos) p.1)
    {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  /-- Joint continuity of the second spatial derivative for `t > 0`. -/
  cPos_deriv_rr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin
    (fun ρ ↦ derivWithin (fun ξ ↦ cPos ξ p.2) (Set.Icc (rp p.2) RpPos) ρ)
    (Set.Icc (rp p.2) RpPos) p.1) {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  /-- Spherical Fick diffusion PDE on `(rₚ(t), R_{p,+}]` for `t > 0`. -/
  cPos_pde : ∀ t > 0, ∀ r ∈ Set.Ioc (rp t) RpPos, HasDerivAt (fun τ ↦ cPos r τ)
    ((DPos / r ^ 2) * derivWithin (fun ρ ↦ ρ ^ 2 *
      derivWithin (fun ξ ↦ cPos ξ t) (Set.Icc (rp t) RpPos) ρ) (Set.Icc (rp t) RpPos) r) t
  /-- Phase-equilibrium Dirichlet boundary condition at the moving interface `r = rₚ(t)`. -/
  cPos_bc_int : ∀ t ≥ 0, cPos (rp t) t = cβ
  /-- Outer surface molar-flux Neumann boundary condition at `r = R_{p,+}`. -/
  cPos_bc_surf : ∀ t > 0, DPos * derivWithin (fun ρ ↦ cPos ρ t) (Set.Icc (rp t) RpPos) RpPos =
    -molarFluxPos epsPos RpPos LPos F (I t)

/-- Positive-electrode moving-boundary PDE-ODE observer `\eqref{Ch8:eqn:cs:obs:PDE}`–
`\eqref{Ch8:ODE-observer}` driven by measured surface concentration `css(t)`, with observer gains
`Ppos` and `Qpos`, estimated interface `rphat(t)`, and estimated shell concentration `chatPos`. -/
structure IsBatteryPosObserver
    (epsPos RpPos LPos DPos F cα cβ κ : ℝ) (I css rphat : ℝ → ℝ)
    (Ppos : ℝ → ℝ → ℝ) (Qpos : ℝ → ℝ) (chatPos : ℝ → ℝ → ℝ) : Prop where
  /-- Estimated interface confinement `0 ≤ r̂ₚ(t) < R_{p,+}` on `[0, ∞)`. -/
  rphat_bounds : ∀ t ≥ 0, 0 ≤ rphat t ∧ rphat t < RpPos
  /-- Continuity of the estimated interface on `[0, ∞)`. -/
  rphat_cont : ContinuousOn rphat (Set.Ici 0)
  /-- Differentiability of the estimated interface on `(0, ∞)`. -/
  rphat_diff : ∀ t > 0, DifferentiableAt ℝ rphat t
  /-- Continuity of the estimated interface velocity on `(0, ∞)`. -/
  rphat_deriv_cont : ContinuousOn (deriv rphat) (Set.Ioi 0)
  /-- Continuity of the estimated concentration on the closed moving domain. -/
  chatPos_cont : ContinuousOn (fun p : ℝ × ℝ ↦ chatPos p.1 p.2)
    (batterySphericalDomain RpPos rphat)
  /-- First spatial differentiability on `[r̂ₚ(t), R_{p,+}]` for every `t > 0`. -/
  chatPos_diff_r : ∀ t > 0, ∀ r ∈ Set.Icc (rphat t) RpPos,
    DifferentiableWithinAt ℝ (fun ρ ↦ chatPos ρ t) (Set.Icc (rphat t) RpPos) r
  /-- Second spatial differentiability on `[r̂ₚ(t), R_{p,+}]` for every `t > 0`. -/
  chatPos_diff_rr : ∀ t > 0, ∀ r ∈ Set.Icc (rphat t) RpPos, DifferentiableWithinAt ℝ
    (fun ρ ↦ derivWithin (fun ξ ↦ chatPos ξ t) (Set.Icc (rphat t) RpPos) ρ)
    (Set.Icc (rphat t) RpPos) r
  /-- Joint continuity of the first spatial derivative for `t > 0`. -/
  chatPos_deriv_r_cont : ContinuousOn (fun p : ℝ × ℝ ↦
    derivWithin (fun ξ ↦ chatPos ξ p.2) (Set.Icc (rphat p.2) RpPos) p.1)
    {p : ℝ × ℝ | 0 < p.2 ∧ rphat p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  /-- Joint continuity of the second spatial derivative for `t > 0`. -/
  chatPos_deriv_rr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin
    (fun ρ ↦ derivWithin (fun ξ ↦ chatPos ξ p.2) (Set.Icc (rphat p.2) RpPos) ρ)
    (Set.Icc (rphat p.2) RpPos) p.1) {p : ℝ × ℝ | 0 < p.2 ∧ rphat p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  /-- Observer spherical diffusion PDE with output error injection on `(r̂ₚ(t), R_{p,+}]`. -/
  chatPos_pde : ∀ t > 0, ∀ r ∈ Set.Ioc (rphat t) RpPos, HasDerivAt (fun τ ↦ chatPos r τ)
    ((DPos / r ^ 2) * derivWithin (fun ρ ↦ ρ ^ 2 *
        derivWithin (fun ξ ↦ chatPos ξ t) (Set.Icc (rphat t) RpPos) ρ)
        (Set.Icc (rphat t) RpPos) r +
      Ppos (rphat t) r * (css t - chatPos RpPos t)) t
  /-- Phase-equilibrium Dirichlet boundary condition at `r = r̂ₚ(t)`. -/
  chatPos_bc_int : ∀ t ≥ 0, chatPos (rphat t) t = cβ
  /-- Surface flux injection boundary condition at `r = R_{p,+}`. -/
  chatPos_bc_surf : ∀ t > 0,
    DPos * derivWithin (fun ρ ↦ chatPos ρ t) (Set.Icc (rphat t) RpPos) RpPos =
      -molarFluxPos epsPos RpPos LPos F (I t) + Qpos (rphat t) * (css t - chatPos RpPos t)
  /-- Moving-interface estimator ODE `\eqref{Ch8:ODE-observer}`. -/
  rphat_ode : ∀ t > 0, (cβ - cα) * deriv rphat t =
    -κ * (css t - chatPos RpPos t) -
      DPos * derivWithin (fun ρ ↦ chatPos ρ t) (Set.Icc (rphat t) RpPos) (rphat t)

/-- Classical estimation-error solution in spherical coordinates for the positive electrode with
repaired exact observer gains `batteryGainP` and `batteryGainQ`. -/
structure IsBatterySphericalError
    (D Rp lam : ℝ) (rp : ℝ → ℝ) (ctilde : ℝ → ℝ → ℝ) : Prop where
  /-- Interface confinement `0 ≤ rₚ(t) < Rₚ` on `[0, ∞)`. -/
  interface_bounds : ∀ t ≥ 0, 0 ≤ rp t ∧ rp t < Rp
  /-- Continuity of the moving interface on `[0, ∞)`. -/
  interface_cont : ContinuousOn rp (Set.Ici 0)
  /-- Differentiability of the moving interface on `(0, ∞)`. -/
  interface_diff : ∀ t > 0, DifferentiableAt ℝ rp t
  /-- Continuity of the interface velocity on `(0, ∞)`. -/
  interface_deriv_cont : ContinuousOn (deriv rp) (Set.Ioi 0)
  /-- Continuity of the error state on the closed moving domain. -/
  state_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ctilde p.1 p.2) (batterySphericalDomain Rp rp)
  /-- First spatial differentiability on `[rₚ(t), Rₚ]` for every `t > 0`. -/
  state_diff_r : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) Rp,
    DifferentiableWithinAt ℝ (fun ρ ↦ ctilde ρ t) (Set.Icc (rp t) Rp) r
  /-- Second spatial differentiability on `[rₚ(t), Rₚ]` for every `t > 0`. -/
  state_diff_rr : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) Rp, DifferentiableWithinAt ℝ
    (fun ρ ↦ derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) ρ) (Set.Icc (rp t) Rp) r
  /-- Joint continuity of the first spatial derivative for `t > 0`. -/
  deriv_r_cont : ContinuousOn (fun p : ℝ × ℝ ↦
    derivWithin (fun ξ ↦ ctilde ξ p.2) (Set.Icc (rp p.2) Rp) p.1)
    {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp}
  /-- Joint continuity of the second spatial derivative for `t > 0`. -/
  deriv_rr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin
    (fun ρ ↦ derivWithin (fun ξ ↦ ctilde ξ p.2) (Set.Icc (rp p.2) Rp) ρ)
    (Set.Icc (rp p.2) Rp) p.1) {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp}
  /-- Spherical diffusion estimation-error PDE on `(rₚ(t), Rₚ]` for `t > 0`. -/
  pde : ∀ t > 0, ∀ r ∈ Set.Ioc (rp t) Rp, HasDerivAt (fun τ ↦ ctilde r τ)
    ((D / r ^ 2) * derivWithin (fun ρ ↦ ρ ^ 2 *
        derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) ρ) (Set.Icc (rp t) Rp) r -
      batteryGainP D Rp lam (rp t) r * ctilde Rp t) t
  /-- Zero Dirichlet boundary condition at the moving core-shell interface. -/
  bc_interface : ∀ t ≥ 0, ctilde (rp t) t = 0
  /-- Robin output-injection boundary condition at the outer particle surface. -/
  bc_surface : ∀ t > 0, D * derivWithin (fun ρ ↦ ctilde ρ t) (Set.Icc (rp t) Rp) Rp =
    -batteryGainQ D Rp lam (rp t) * ctilde Rp t

/-- Classical estimation-error solution in Cartesian coordinates `x = Rₚ - r`, `s(t) = Rₚ - rₚ(t)`
with transformed observer gains `batteryTransformedGainP` and `batteryTransformedGainQ`. -/
structure IsBatteryCartesianError
    (D Rp lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- Shell-thickness confinement `0 < s(t) ≤ Rₚ` on `[0, ∞)`. -/
  interface_bounds : ∀ t ≥ 0, 0 < s t ∧ s t ≤ Rp
  /-- Continuity of the transformed interface on `[0, ∞)`. -/
  interface_cont : ContinuousOn s (Set.Ici 0)
  /-- Differentiability of the transformed interface on `(0, ∞)`. -/
  interface_diff : ∀ t > 0, DifferentiableAt ℝ s t
  /-- Continuity of the transformed interface velocity on `(0, ∞)`. -/
  interface_deriv_cont : ContinuousOn (deriv s) (Set.Ioi 0)
  /-- Continuity of the transformed state on the closed moving domain. -/
  state_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (batteryCartesianDomain s)
  /-- First spatial differentiability on `[0, s(t)]` for every `t > 0`. -/
  state_diff_x : ∀ t > 0, ∀ x ∈ Set.Icc 0 (s t),
    DifferentiableWithinAt ℝ (fun y ↦ u y t) (Set.Icc 0 (s t)) x
  /-- Second spatial differentiability on `[0, s(t)]` for every `t > 0`. -/
  state_diff_xx : ∀ t > 0, ∀ x ∈ Set.Icc 0 (s t), DifferentiableWithinAt ℝ
    (fun y ↦ derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) y) (Set.Icc 0 (s t)) x
  /-- Joint continuity of the first spatial derivative for `t > 0`. -/
  deriv_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦
    derivWithin (fun z ↦ u z p.2) (Set.Icc 0 (s p.2)) p.1)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}
  /-- Joint continuity of the second spatial derivative for `t > 0`. -/
  deriv_xx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin
    (fun y ↦ derivWithin (fun z ↦ u z p.2) (Set.Icc 0 (s p.2)) y)
    (Set.Icc 0 (s p.2)) p.1) {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}
  /-- Cartesian estimation-error PDE on `[0, s(t))` for `t > 0`. -/
  pde : ∀ t > 0, ∀ x ∈ Set.Ico 0 (s t), HasDerivAt (fun τ ↦ u x τ)
    (D * derivWithin (fun y ↦ derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) y)
        (Set.Icc 0 (s t)) x -
      batteryTransformedGainP D Rp lam (s t) x * u 0 t) t
  /-- Zero Dirichlet boundary condition at the moving boundary `x = s(t)`. -/
  bc_moving : ∀ t ≥ 0, u (s t) t = 0
  /-- Robin boundary condition at the fixed origin `x = 0`. -/
  bc_origin : ∀ t > 0, derivWithin (fun y ↦ u y t) (Set.Icc 0 (s t)) 0 =
    -batteryTransformedGainQ D Rp lam (s t) * u 0 t

private lemma hasDerivAt_const_sub_id (c x : ℝ) : HasDerivAt (fun y : ℝ ↦ c - y) (-1) x :=
  (hasDerivAt_id' x).const_sub c

private lemma hasDerivAt_sq_id (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  simpa only [sq] using ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).congr_deriv (by ring)

/-- Compatibility bridge from `IsSPMBatterySolution` to `IsBatteryPosPlant` when the moving
boundary shrinks from `rₚ(0) < R_{p,+}` with continuous velocity and `c_{s,+}` has `C²` spatial
`derivWithin` regularity matching `cPos_r`. -/
theorem isBatteryPosPlant_of_isSPMBatterySolution
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ : ℝ}
    {I rp : ℝ → ℝ} {cNeg cNeg_r cNeg_t cPos cPos_r cPos_t : ℝ → ℝ → ℝ}
    (hsol : IsSPMBatterySolution epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
      I rp cNeg cNeg_r cNeg_t cPos cPos_r cPos_t)
    (hrp0 : rp 0 < RpPos) (hderiv_nonpos : ∀ τ > 0, deriv rp τ ≤ 0)
    (hrp_deriv_cont : ContinuousOn (deriv rp) (Set.Ioi 0))
    (hcPos_rr : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) RpPos,
      DifferentiableWithinAt ℝ (fun ρ ↦ cPos_r ρ t) (Set.Icc (rp t) RpPos) r)
    (hcPos_r_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cPos_r p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ RpPos})
    (hcPos_rr_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun ρ ↦ cPos_r ρ p.2) (Set.Icc (rp p.2) RpPos) p.1)
      {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ RpPos}) :
    IsBatteryPosPlant epsPos RpPos LPos DPos F cβ I rp cPos := by
  have hrp_bds := shrinking_core_bounds_of_deriv_nonpos hsol hrp0 hderiv_nonpos
  have hdr_eq : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) RpPos,
      derivWithin (fun ξ ↦ cPos ξ t) (Set.Icc (rp t) RpPos) r = cPos_r r t := fun t ht r hr ↦
    (hsol.cPos_hasDeriv_r t ht r hr).derivWithin (uniqueDiffOn_Icc (hrp_bds t ht.le).2 r hr)
  refine
    { rp_bounds := hrp_bds, rp_cont := hsol.rp_cont, rp_diff := hsol.rp_diff
      rp_deriv_cont := hrp_deriv_cont, cPos_cont := hsol.cPos_cont
      cPos_diff_r := fun t ht r hr ↦ (hsol.cPos_hasDeriv_r t ht r hr).differentiableWithinAt
      cPos_diff_rr := fun t ht r hr ↦
        (hcPos_rr t ht r hr).congr (fun ρ hρ ↦ hdr_eq t ht ρ hρ) (hdr_eq t ht r hr)
      cPos_deriv_r_cont := hcPos_r_cont.congr fun p hp ↦ hdr_eq p.2 hp.1 p.1 hp.2
      cPos_deriv_rr_cont := hcPos_rr_cont.congr fun p hp ↦
        derivWithin_congr (fun ρ hρ ↦ hdr_eq p.2 hp.1 ρ hρ) (hdr_eq p.2 hp.1 p.1 hp.2)
      cPos_pde := ?_, cPos_bc_int := hsol.cPos_bc_int
      cPos_bc_surf := fun t ht ↦ by
        rw [hdr_eq t ht RpPos ⟨(hrp_bds t ht.le).2.le, le_rfl⟩]; exact hsol.cPos_bc_surf t ht }
  intro t ht r hr
  set I_r := Set.Icc (rp t) RpPos; have hrp_lt : rp t < RpPos := (hrp_bds t ht.le).2
  have hflux_prod : ∀ ρ ∈ I_r,
      derivWithin (fun ξ ↦ ξ ^ 2 * derivWithin (fun η ↦ cPos η t) I_r ξ) I_r ρ =
        2 * ρ * cPos_r ρ t + ρ ^ 2 * derivWithin (fun ξ ↦ cPos_r ξ t) I_r ρ := fun ρ hρ ↦ by
    have h1 := ((hasDerivAt_sq_id ρ).hasDerivWithinAt.fun_mul
      (hcPos_rr t ht ρ hρ).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hrp_lt ρ hρ)
    rw [← h1]
    exact derivWithin_congr (fun ξ hξ ↦ by rw [hdr_eq t ht ξ hξ]) (by rw [hdr_eq t ht ρ hρ])
  have hpde_oo : ∀ ρ ∈ Set.Ioo (rp t) RpPos,
      cPos_t ρ t = (DPos / ρ ^ 2) *
        (2 * ρ * cPos_r ρ t + ρ ^ 2 * derivWithin (fun ξ ↦ cPos_r ξ t) I_r ρ) := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (hrp_bds t ht.le).1 hρ.1
    have hρ_Icc : ρ ∈ I_r := ⟨hρ.1.le, hρ.2.le⟩
    have hdw := (hsol.cPos_pde t ht ρ hρ).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hrp_lt ρ hρ_Icc)
    have hmul : derivWithin (fun ξ ↦ DPos * (ξ ^ 2 * cPos_r ξ t)) I_r ρ =
        DPos * derivWithin (fun ξ ↦ ξ ^ 2 * cPos_r ξ t) I_r ρ :=
      derivWithin_const_mul DPos ((hasDerivAt_sq_id ρ).differentiableAt.differentiableWithinAt.mul
        (hcPos_rr t ht ρ hρ_Icc))
    have hflux_eq : derivWithin (fun ξ ↦ ξ ^ 2 * cPos_r ξ t) I_r ρ =
        2 * ρ * cPos_r ρ t + ρ ^ 2 * derivWithin (fun ξ ↦ cPos_r ξ t) I_r ρ := by
      rw [← hflux_prod ρ hρ_Icc]
      exact derivWithin_congr (fun ξ hξ ↦ by rw [hdr_eq t ht ξ hξ]) (by rw [hdr_eq t ht ρ hρ_Icc])
    have hD_mul : DPos * (2 * ρ * cPos_r ρ t + ρ ^ 2 * derivWithin (fun ξ ↦ cPos_r ξ t) I_r ρ) =
        cPos_t ρ t * ρ ^ 2 := by rw [← hflux_eq, ← hmul]; convert hdw using 2; ext ξ; ring
    rw [div_mul_eq_mul_div, hD_mul, mul_div_cancel_right₀ _ (pow_ne_zero 2 hρ_pos.ne')]
  refine (hsol.cPos_hasDeriv_t r t ht hr.1 hr.2).congr_deriv ?_
  rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
  · have hr_Icc : r ∈ I_r := ⟨hr.1.le, le_rfl⟩
    have h_rhs_cont : ContinuousWithinAt (fun ρ ↦ (DPos / ρ ^ 2) *
        (2 * ρ * cPos_r ρ t + ρ ^ 2 * derivWithin (fun ξ ↦ cPos_r ξ t) I_r ρ)) I_r r := by
      have hcr_t := hcPos_r_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ρ (hρ : ρ ∈ I_r) ↦ ⟨ht, hρ.1, hρ.2⟩
      have hcrr_t := hcPos_rr_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ρ (hρ : ρ ∈ I_r) ↦ ⟨ht, hρ.1, hρ.2⟩
      exact (continuousWithinAt_const.div (continuousWithinAt_id.pow 2)
        (pow_ne_zero 2 hsol.RpPos_pos.ne')).mul
        (((continuousWithinAt_const.mul continuousWithinAt_id).mul (hcr_t _ hr_Icc)).add
          ((continuousWithinAt_id.pow 2).mul (hcrr_t _ hr_Icc)))
    have hct_t : ContinuousWithinAt (fun ρ ↦ cPos_t ρ t) I_r r :=
      (hsol.cPos_t_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ρ (hρ : ρ ∈ I_r) ↦ ⟨ht, hρ.1, hρ.2⟩) r hr_Icc
    have hne : (𝓝[Set.Ioo (rp t) r] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hrp_lt.ne]; exact hr_Icc)
    rw [hflux_prod r hr_Icc]
    exact tendsto_nhds_unique
      ((hct_t.mono_left (nhdsWithin_mono r Set.Ioo_subset_Icc_self)).congr'
        (eventually_nhdsWithin_of_forall fun ρ hρ ↦ hpde_oo ρ hρ))
      (h_rhs_cont.mono_left (nhdsWithin_mono r Set.Ioo_subset_Icc_self))
  · rw [hflux_prod r ⟨hr.1.le, hr.2⟩]; exact hpde_oo r ⟨hr.1, hr_lt⟩

/-- Plant-minus-observer reduction (`root.tex:1395-1412`): subtracting the positive-electrode
observer `IsBatteryPosObserver` (with known interface `r̂ₚ(t) ≡ rₚ(t)` for `t ≥ 0`, surface
measurement `c_{ss,+}(t) = c_{s,+}(R_{p,+}, t)` for `t > 0`, and repaired exact gains
`batteryGainP`, `batteryGainQ`) from `IsBatteryPosPlant` yields a spherical estimation-error
solution `IsBatterySphericalError` for `c̃(r, t) = c_{s,+}(r, t) - ĉ_{s,+}(r, t)`. -/
theorem isBatterySphericalError_sub
    {epsPos RpPos LPos DPos F cα cβ lam κ : ℝ}
    {I css rp rphat : ℝ → ℝ} {cPos chatPos : ℝ → ℝ → ℝ}
    (hplant : IsBatteryPosPlant epsPos RpPos LPos DPos F cβ I rp cPos)
    (hobs : IsBatteryPosObserver epsPos RpPos LPos DPos F cα cβ κ I css rphat
      (batteryGainP DPos RpPos lam) (batteryGainQ DPos RpPos lam) chatPos)
    (hrphat : ∀ t ≥ 0, rphat t = rp t) (hcss : ∀ t > 0, css t = cPos RpPos t) :
    IsBatterySphericalError DPos RpPos lam rp (fun r t ↦ cPos r t - chatPos r t) := by
  have hIcc_eq : ∀ t ≥ 0, Set.Icc (rphat t) RpPos = Set.Icc (rp t) RpPos := fun t ht ↦ by
    rw [hrphat t ht]
  have hdom_eq : batterySphericalDomain RpPos rphat = batterySphericalDomain RpPos rp :=
    Set.ext fun p ↦ ⟨fun ⟨ht, h1, h2⟩ ↦ ⟨ht, hrphat p.2 ht ▸ h1, h2⟩,
      fun ⟨ht, h1, h2⟩ ↦ ⟨ht, (hrphat p.2 ht).symm ▸ h1, h2⟩⟩
  have hpos_eq : {p : ℝ × ℝ | 0 < p.2 ∧ rphat p.2 ≤ p.1 ∧ p.1 ≤ RpPos} =
      {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ RpPos} :=
    Set.ext fun p ↦ ⟨fun ⟨ht, h1, h2⟩ ↦ ⟨ht, hrphat p.2 ht.le ▸ h1, h2⟩,
      fun ⟨ht, h1, h2⟩ ↦ ⟨ht, (hrphat p.2 ht.le).symm ▸ h1, h2⟩⟩
  have hobs_dr : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) RpPos,
      DifferentiableWithinAt ℝ (fun ρ ↦ chatPos ρ t) (Set.Icc (rp t) RpPos) r :=
    fun t ht r hr ↦ by rw [← hIcc_eq t ht.le] at hr ⊢; exact hobs.chatPos_diff_r t ht r hr
  have hobs_drr : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) RpPos,
      DifferentiableWithinAt ℝ (fun ρ ↦ derivWithin (fun ξ ↦ chatPos ξ t)
        (Set.Icc (rp t) RpPos) ρ) (Set.Icc (rp t) RpPos) r := fun t ht r hr ↦ by
    rw [← hIcc_eq t ht.le] at hr ⊢; exact hobs.chatPos_diff_rr t ht r hr
  have hsub_r : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) RpPos,
      derivWithin (fun ξ ↦ cPos ξ t - chatPos ξ t) (Set.Icc (rp t) RpPos) r =
        derivWithin (fun ξ ↦ cPos ξ t) (Set.Icc (rp t) RpPos) r -
          derivWithin (fun ξ ↦ chatPos ξ t) (Set.Icc (rp t) RpPos) r := fun t ht r hr ↦
    ((hplant.cPos_diff_r t ht r hr).hasDerivWithinAt.sub
      (hobs_dr t ht r hr).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc (hplant.rp_bounds t ht.le).2 r hr)
  have hsub_rr : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) RpPos,
      derivWithin (fun ρ ↦ derivWithin (fun ξ ↦ cPos ξ t - chatPos ξ t)
        (Set.Icc (rp t) RpPos) ρ) (Set.Icc (rp t) RpPos) r =
        derivWithin (fun ρ ↦ derivWithin (fun ξ ↦ cPos ξ t) (Set.Icc (rp t) RpPos) ρ)
            (Set.Icc (rp t) RpPos) r -
          derivWithin (fun ρ ↦ derivWithin (fun ξ ↦ chatPos ξ t) (Set.Icc (rp t) RpPos) ρ)
            (Set.Icc (rp t) RpPos) r := fun t ht r hr ↦ by
    rw [derivWithin_congr (fun ρ hρ ↦ hsub_r t ht ρ hρ) (hsub_r t ht r hr)]
    exact ((hplant.cPos_diff_rr t ht r hr).hasDerivWithinAt.sub
      (hobs_drr t ht r hr).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc (hplant.rp_bounds t ht.le).2 r hr)
  refine
    { interface_bounds := hplant.rp_bounds, interface_cont := hplant.rp_cont
      interface_diff := hplant.rp_diff, interface_deriv_cont := hplant.rp_deriv_cont
      state_cont := hplant.cPos_cont.sub (hdom_eq ▸ hobs.chatPos_cont)
      state_diff_r := fun t ht r hr ↦ (hplant.cPos_diff_r t ht r hr).sub (hobs_dr t ht r hr)
      state_diff_rr := fun t ht r hr ↦ ((hplant.cPos_diff_rr t ht r hr).sub
        (hobs_drr t ht r hr)).congr (fun ρ hρ ↦ hsub_r t ht ρ hρ) (hsub_r t ht r hr)
      deriv_r_cont := by
        have hdr : ContinuousOn
            (fun p : ℝ × ℝ ↦ derivWithin (fun ξ ↦ chatPos ξ p.2) (Set.Icc (rp p.2) RpPos) p.1)
            {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ RpPos} :=
          (hpos_eq ▸ hobs.chatPos_deriv_r_cont).congr fun p hp ↦ by
            dsimp only; rw [hIcc_eq p.2 hp.1.le]
        exact (hplant.cPos_deriv_r_cont.sub hdr).congr fun p hp ↦ hsub_r p.2 hp.1 p.1 hp.2
      deriv_rr_cont := by
        have hdrr : ContinuousOn
            (fun p : ℝ × ℝ ↦ derivWithin
              (fun ρ ↦ derivWithin (fun ξ ↦ chatPos ξ p.2) (Set.Icc (rp p.2) RpPos) ρ)
              (Set.Icc (rp p.2) RpPos) p.1)
            {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ RpPos} :=
          (hpos_eq ▸ hobs.chatPos_deriv_rr_cont).congr fun p hp ↦ by
            dsimp only; rw [hIcc_eq p.2 hp.1.le]
        exact (hplant.cPos_deriv_rr_cont.sub hdrr).congr fun p hp ↦ hsub_rr p.2 hp.1 p.1 hp.2
      pde := ?_
      bc_interface := fun t ht ↦ by
        rw [hplant.cPos_bc_int t ht, ← hrphat t ht, hobs.chatPos_bc_int t ht, sub_self]
      bc_surface := fun t ht ↦ by
        rw [hsub_r t ht RpPos ⟨(hplant.rp_bounds t ht.le).2.le, le_rfl⟩]
        have hbc := hobs.chatPos_bc_surf t ht
        rw [hIcc_eq t ht.le, hrphat t ht.le, hcss t ht] at hbc
        linear_combination hplant.cPos_bc_surf t ht - hbc }
  intro t ht r hr
  have hr_Icc : r ∈ Set.Icc (rp t) RpPos := ⟨hr.1.le, hr.2⟩
  have hpde_obs := hobs.chatPos_pde t ht r ⟨(hrphat t ht.le).symm ▸ hr.1, hr.2⟩
  rw [hIcc_eq t ht.le, hrphat t ht.le, hcss t ht] at hpde_obs
  have hud := uniqueDiffOn_Icc (hplant.rp_bounds t ht.le).2 r hr_Icc
  have h1 := ((hasDerivAt_sq_id r).hasDerivWithinAt.fun_mul
    (hplant.cPos_diff_rr t ht r hr_Icc).hasDerivWithinAt).derivWithin hud
  have h2 := ((hasDerivAt_sq_id r).hasDerivWithinAt.fun_mul
    (hobs_drr t ht r hr_Icc).hasDerivWithinAt).derivWithin hud
  have h12 := (((hasDerivAt_sq_id r).hasDerivWithinAt.fun_mul
    (hplant.cPos_diff_rr t ht r hr_Icc).hasDerivWithinAt).fun_sub
    ((hasDerivAt_sq_id r).hasDerivWithinAt.fun_mul
      (hobs_drr t ht r hr_Icc).hasDerivWithinAt)).derivWithin hud
  have hflux_sub :
      derivWithin (fun ρ ↦ ρ ^ 2 * derivWithin (fun ξ ↦ cPos ξ t - chatPos ξ t)
        (Set.Icc (rp t) RpPos) ρ) (Set.Icc (rp t) RpPos) r =
      derivWithin (fun ρ ↦ ρ ^ 2 * derivWithin (fun ξ ↦ cPos ξ t) (Set.Icc (rp t) RpPos) ρ)
        (Set.Icc (rp t) RpPos) r -
      derivWithin (fun ρ ↦ ρ ^ 2 * derivWithin (fun ξ ↦ chatPos ξ t) (Set.Icc (rp t) RpPos) ρ)
        (Set.Icc (rp t) RpPos) r := by
    rw [derivWithin_congr (fun ρ hρ ↦ by rw [hsub_r t ht ρ hρ, mul_sub])
      (by rw [hsub_r t ht r hr_Icc, mul_sub]), h1, h2, h12]
  refine ((hplant.cPos_pde t ht r hr).sub hpde_obs).congr_deriv ?_; rw [hflux_sub]; ring

private lemma hasDerivWithinAt_coordU_x {D Rp lam : ℝ} {rp : ℝ → ℝ} {ctilde : ℝ → ℝ → ℝ}
    (hsol : IsBatterySphericalError D Rp lam rp ctilde)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Icc 0 (batteryShellWidth Rp rp t)) :
    HasDerivWithinAt (fun y ↦ batteryCoordU Rp ctilde y t)
      (-ctilde (Rp - x) t -
        (Rp - x) * derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) (Rp - x))
      (Set.Icc 0 (batteryShellWidth Rp rp t)) x := by
  set I_x := Set.Icc 0 (batteryShellWidth Rp rp t); set I_r := Set.Icc (rp t) Rp
  have hmaps : MapsTo (fun y ↦ Rp - y) I_x I_r := fun y hy ↦ by
    simp only [I_x, I_r, batteryShellWidth_def, Set.mem_Icc] at hy ⊢
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hlin : HasDerivWithinAt (fun y ↦ Rp - y) (-1) I_x x :=
    (hasDerivAt_const_sub_id Rp x).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun y ↦ ctilde (Rp - y) t)
      (-derivWithin (fun ξ ↦ ctilde ξ t) I_r (Rp - x)) I_x x :=
    ((hsol.state_diff_r t ht (Rp - x) (hmaps hx)).hasDerivWithinAt.comp
      x hlin hmaps).congr_deriv (by ring)
  exact (show HasDerivWithinAt (fun y ↦ batteryCoordU Rp ctilde y t)
    (-1 * ctilde (Rp - x) t + (Rp - x) * -derivWithin (fun ξ ↦ ctilde ξ t) I_r (Rp - x))
    I_x x from hlin.mul hcomp).congr_deriv (by ring)

private lemma derivWithin_coordU_x {D Rp lam : ℝ} {rp : ℝ → ℝ} {ctilde : ℝ → ℝ → ℝ}
    (hsol : IsBatterySphericalError D Rp lam rp ctilde)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Icc 0 (batteryShellWidth Rp rp t)) :
    derivWithin (fun y ↦ batteryCoordU Rp ctilde y t)
        (Set.Icc 0 (batteryShellWidth Rp rp t)) x =
      -ctilde (Rp - x) t -
        (Rp - x) * derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) (Rp - x) := by
  have hs_pos : 0 < batteryShellWidth Rp rp t := by
    rw [batteryShellWidth_def]; linarith [(hsol.interface_bounds t ht.le).2]
  exact (hasDerivWithinAt_coordU_x hsol ht hx).derivWithin (uniqueDiffOn_Icc hs_pos x hx)

private lemma hasDerivWithinAt_coordU_xx {D Rp lam : ℝ} {rp : ℝ → ℝ} {ctilde : ℝ → ℝ → ℝ}
    (hsol : IsBatterySphericalError D Rp lam rp ctilde)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Icc 0 (batteryShellWidth Rp rp t)) :
    HasDerivWithinAt
      (fun y ↦ derivWithin (fun z ↦ batteryCoordU Rp ctilde z t)
        (Set.Icc 0 (batteryShellWidth Rp rp t)) y)
      (2 * derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) (Rp - x) +
        (Rp - x) * derivWithin
          (fun ρ ↦ derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) ρ)
          (Set.Icc (rp t) Rp) (Rp - x))
      (Set.Icc 0 (batteryShellWidth Rp rp t)) x := by
  set I_x := Set.Icc 0 (batteryShellWidth Rp rp t); set I_r := Set.Icc (rp t) Rp
  set cr : ℝ → ℝ := fun ρ ↦ derivWithin (fun ξ ↦ ctilde ξ t) I_r ρ
  have hmaps : MapsTo (fun y ↦ Rp - y) I_x I_r := fun y hy ↦ by
    simp only [I_x, I_r, batteryShellWidth_def, Set.mem_Icc] at hy ⊢
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hlin : HasDerivWithinAt (fun y ↦ Rp - y) (-1) I_x x :=
    (hasDerivAt_const_sub_id Rp x).hasDerivWithinAt
  have hc : HasDerivWithinAt (fun y ↦ ctilde (Rp - y) t) (-cr (Rp - x)) I_x x :=
    ((hsol.state_diff_r t ht (Rp - x) (hmaps hx)).hasDerivWithinAt.comp
      x hlin hmaps).congr_deriv (by ring)
  have hcr : HasDerivWithinAt (fun y ↦ cr (Rp - y)) (-derivWithin cr I_r (Rp - x)) I_x x :=
    ((hsol.state_diff_rr t ht (Rp - x) (hmaps hx)).hasDerivWithinAt.comp
      x hlin hmaps).congr_deriv (by ring)
  have hcomb : HasDerivWithinAt (fun y ↦ -ctilde (Rp - y) t - (Rp - y) * cr (Rp - y))
      (2 * cr (Rp - x) + (Rp - x) * derivWithin cr I_r (Rp - x)) I_x x :=
    (show HasDerivWithinAt (fun y ↦ -ctilde (Rp - y) t - (Rp - y) * cr (Rp - y))
      (- -cr (Rp - x) - (-1 * cr (Rp - x) + (Rp - x) * -derivWithin cr I_r (Rp - x)))
      I_x x from hc.neg.sub (hlin.mul hcr)).congr_deriv (by ring)
  exact hcomb.congr (fun y hy ↦ derivWithin_coordU_x hsol ht hy) (derivWithin_coordU_x hsol ht hx)

private lemma derivWithin_coordU_xx {D Rp lam : ℝ} {rp : ℝ → ℝ} {ctilde : ℝ → ℝ → ℝ}
    (hsol : IsBatterySphericalError D Rp lam rp ctilde)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Icc 0 (batteryShellWidth Rp rp t)) :
    derivWithin
        (fun y ↦ derivWithin (fun z ↦ batteryCoordU Rp ctilde z t)
          (Set.Icc 0 (batteryShellWidth Rp rp t)) y)
        (Set.Icc 0 (batteryShellWidth Rp rp t)) x =
      2 * derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) (Rp - x) +
        (Rp - x) * derivWithin
          (fun ρ ↦ derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) ρ)
          (Set.Icc (rp t) Rp) (Rp - x) := by
  have hs_pos : 0 < batteryShellWidth Rp rp t := by
    rw [batteryShellWidth_def]; linarith [(hsol.interface_bounds t ht.le).2]
  exact (hasDerivWithinAt_coordU_xx hsol ht hx).derivWithin (uniqueDiffOn_Icc hs_pos x hx)

/-- The spherical-to-Cartesian coordinate change maps any classical spherical estimation-error
solution to a classical Cartesian estimation-error solution. -/
theorem isBatteryCartesianError_of_spherical {D Rp lam : ℝ} {rp : ℝ → ℝ} {ctilde : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hRp : 0 < Rp) (hsol : IsBatterySphericalError D Rp lam rp ctilde) :
    IsBatteryCartesianError D Rp lam (batteryShellWidth Rp rp) (batteryCoordU Rp ctilde) := by
  set s := batteryShellWidth Rp rp; set u := batteryCoordU Rp ctilde
  set Ω_sph_pos : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp}
  set Ω_cart_pos : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}
  have hmap_dom : MapsTo (fun p : ℝ × ℝ ↦ (Rp - p.1, p.2))
      (batteryCartesianDomain s) (batterySphericalDomain Rp rp) := by
    rintro ⟨x, t⟩ ⟨ht, _, hxs⟩; simp only [s, batteryShellWidth_def] at hxs
    exact ⟨ht, by linarith, by linarith⟩
  have hmap_pos : MapsTo (fun p : ℝ × ℝ ↦ (Rp - p.1, p.2)) Ω_cart_pos Ω_sph_pos := by
    rintro ⟨x, t⟩ ⟨ht, _, hxs⟩; simp only [s, batteryShellWidth_def] at hxs
    exact ⟨ht, by linarith, by linarith⟩
  have hflip_cont : Continuous (fun p : ℝ × ℝ ↦ (Rp - p.1, p.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hcr_pos : ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun ξ ↦ ctilde ξ p.2) (Set.Icc (rp p.2) Rp) (Rp - p.1))
      Ω_cart_pos := hsol.deriv_r_cont.comp hflip_cont.continuousOn hmap_pos
  refine
    { interface_bounds := fun t ht ↦
        (battery_shrinking_core_equiv Rp rp t).2.mp (hsol.interface_bounds t ht)
      interface_cont := continuousOn_const.sub hsol.interface_cont
      interface_diff := fun t ht ↦ (differentiableAt_const Rp).sub (hsol.interface_diff t ht)
      interface_deriv_cont := hsol.interface_deriv_cont.neg.congr fun t _ ↦ by
        change deriv (fun τ ↦ Rp - rp τ) t = -deriv rp t; exact deriv_const_sub Rp
      state_cont := (continuous_const.sub continuous_fst).continuousOn.mul
        (hsol.state_cont.comp hflip_cont.continuousOn hmap_dom)
      state_diff_x := fun t ht x hx ↦
        (hasDerivWithinAt_coordU_x hsol ht hx).differentiableWithinAt
      state_diff_xx := fun t ht x hx ↦
        (hasDerivWithinAt_coordU_xx hsol ht hx).differentiableWithinAt
      deriv_x_cont := by
        have hc_pos : ContinuousOn (fun p : ℝ × ℝ ↦ ctilde (Rp - p.1) p.2) Ω_cart_pos :=
          (hsol.state_cont.mono fun p (hp : p ∈ Ω_sph_pos) ↦ ⟨hp.1.le, hp.2.1, hp.2.2⟩).comp
            hflip_cont.continuousOn hmap_pos
        exact (hc_pos.neg.sub ((continuous_const.sub continuous_fst).continuousOn.mul
          hcr_pos)).congr fun p hp ↦ derivWithin_coordU_x hsol hp.1 ⟨hp.2.1, hp.2.2⟩
      deriv_xx_cont := ((continuousOn_const.mul hcr_pos).add
        ((continuous_const.sub continuous_fst).continuousOn.mul
          (hsol.deriv_rr_cont.comp hflip_cont.continuousOn hmap_pos))).congr
        fun p hp ↦ derivWithin_coordU_xx hsol hp.1 ⟨hp.2.1, hp.2.2⟩
      pde := ?_
      bc_moving := fun t ht ↦ by
        simp only [u, s, batteryCoordU_def, batteryShellWidth_def, sub_sub_cancel]
        rw [hsol.bc_interface t ht, mul_zero]
      bc_origin := ?_ }
  · intro t ht x hx
    have hrx_Ioc : Rp - x ∈ Set.Ioc (rp t) Rp := by
      simp only [s, batteryShellWidth_def, Set.mem_Ico] at hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hrx_Icc : Rp - x ∈ Set.Icc (rp t) Rp := ⟨hrx_Ioc.1.le, hrx_Ioc.2⟩
    have hr_pos : 0 < Rp - x := lt_of_le_of_lt (hsol.interface_bounds t ht.le).1 hrx_Ioc.1
    have hflux_deriv :
        derivWithin (fun ρ ↦ ρ ^ 2 * derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) ρ)
            (Set.Icc (rp t) Rp) (Rp - x) =
          2 * (Rp - x) * derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) (Rp - x) +
            (Rp - x) ^ 2 * derivWithin (fun ρ ↦ derivWithin (fun ξ ↦ ctilde ξ t)
              (Set.Icc (rp t) Rp) ρ) (Set.Icc (rp t) Rp) (Rp - x) :=
      ((hasDerivAt_sq_id (Rp - x)).hasDerivWithinAt.mul
        (hsol.state_diff_rr t ht (Rp - x) hrx_Icc).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc (hsol.interface_bounds t ht.le).2 (Rp - x) hrx_Icc)
    have hpde_r := (hsol.pde t ht (Rp - x) hrx_Ioc).const_mul (Rp - x)
    rw [hflux_deriv] at hpde_r; refine hpde_r.congr_deriv ?_
    rw [derivWithin_coordU_xx hsol ht ⟨hx.1, hx.2.le⟩, batteryTransformedGainP_def]
    simp only [u, s, batteryCoordU_def, batteryShellWidth_def, sub_zero, sub_sub_cancel]
    have hRp_ne : Rp ≠ 0 := hRp.ne'; have hr_ne : Rp - x ≠ 0 := hr_pos.ne'
    field_simp [hRp_ne, hr_ne]
  · intro t ht
    have hs_pos : 0 < s t := by
      simp only [s, batteryShellWidth_def]; linarith [(hsol.interface_bounds t ht.le).2]
    rw [derivWithin_coordU_x hsol ht ⟨le_rfl, hs_pos.le⟩, sub_zero, batteryTransformedGainQ_def]
    simp only [u, s, batteryCoordU_def, batteryShellWidth_def, sub_zero, sub_sub_cancel]
    have hbc := hsol.bc_surface t ht
    have hcr : derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (rp t) Rp) Rp =
        -(batteryGainQ D Rp lam (rp t) / D) * ctilde Rp t := by field_simp [hD.ne']; linarith
    rw [hcr]; field_simp [hD.ne', hRp.ne']; ring

end Papers.arxiv_2111_11617

end

end

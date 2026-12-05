module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirásek, Emma La Malfa Ribolla,
   Martin Horák, "Efficient formulation of a geometrically nonlinear beam element",
   arXiv:2104.09262v1, https://arxiv.org/abs/2104.09262. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2104_09262.ElementStiffness
public import Papers.arxiv_2104_09262.FundamentalEquations
public import Papers.arxiv_2104_09262.ShootingMethod

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pure Bending Benchmark and Williams Toggle Symmetry Reduction

Formalization in Lean under standard Lean axioms of Section 4.1 (pure bending of a cantilever:
exact circular-arc analytical solution, fundamental beam ODE verification, explicit midpoint
shooting recurrence on `shootingScheme`, discrete circle locus and closure, and $O(1 / N^2)$
curvature convergence) and Section 4.2 (Williams toggle co-rotational symmetry reduction on
`localPhaseBDisp` / `globalLeftForces` / `globalRightForces` and experimental benchmark geometries)
from Jirásek, La Malfa Ribolla, and Horák (`arXiv:2104.09262v1`).

## Main declarations

* `pureBendingRot`, `pureBendingDispU`, `pureBendingDispW`, `pureBending_hasDerivAt_rot`,
  `pureBending_hasDerivAt_dispU`, `pureBending_hasDerivAt_dispW`,
  `pureBending_isInextensibleBeamODE`, `pureBending_isFundamentalBeamODE`,
  `pureBending_circle_eq`, `pureBending_closedCircle_at_twoPi`.
* `pureBendingShooting_closedForm`, `pureBendingShooting_discreteCircle_eq`,
  `pureBendingShooting_endpoint`, `pureBendingShooting_closedCircle`,
  `pureBendingCurvatureRatio`, `pureBending_discrete_curvature_ratio_eq`,
  `pureBending_discrete_error_bound`, `pureBending_discrete_error_isBigO`.
* `WilliamsToggleGeometry`, `williamsToggleLocalDisp`, `williamsToggleVerticalLoad`,
  `williamsToggleHorizontalReaction`, `williamsToggle_corotational_bridge`,
  `williamsToggle_localDisp_norm_sq`, `williamsToggle_inverse_force`,
  `williamsToggle_virtual_work`, `williamsToggle_deformedChordSq`,
  `williamsToggleGeometryOne`, `williamsToggleGeometryTwo`, `williamsToggle_slenderness_bounds`.

## Source correspondence

* Section 4.1 (`\label{sec:3.1}`, Table 1 `\label{tab1}`, and `\label{e212}`--`\label{e217}`,
  `\label{e234}`--`\label{e240}`): pure bending analytical circular arc, fundamental ODE
  satisfaction, and explicit midpoint shooting discretization on `shootingScheme`.
* Section 4.2 (`\label{sec:3.2}`, lines 820--904, and `\label{mj215}`--`\label{mj219}`): Williams
  toggle co-rotational symmetry reduction and benchmark geometries ($\psi = 0.0247$ and
  $\psi = 0.02985$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09262

open Real MeasureTheory Filter Topology Asymptotics

/-! ### Pure Bending of a Cantilever -/

/-- Sectional rotation $\varphi(x) = (M / EI) x$ for pure bending of a cantilever clamped at
$x = 0$ and subjected to end moment $M$. -/
noncomputable def pureBendingRot (EI M x : ℝ) : ℝ :=
  (M / EI) * x

/-- Axial centerline displacement $u_s(x) = (EI / M) \sin((M / EI) x) - x$ for pure bending. -/
noncomputable def pureBendingDispU (EI M x : ℝ) : ℝ :=
  (EI / M) * Real.sin ((M / EI) * x) - x

/-- Transverse centerline displacement $w_s(x) = (EI / M) (\cos((M / EI) x) - 1)$ for pure
bending. -/
noncomputable def pureBendingDispW (EI M x : ℝ) : ℝ :=
  (EI / M) * (Real.cos ((M / EI) * x) - 1)

lemma pureBendingRot_def (EI M x : ℝ) :
    pureBendingRot EI M x = (M / EI) * x := rfl

lemma pureBendingDispU_def (EI M x : ℝ) :
    pureBendingDispU EI M x = (EI / M) * Real.sin ((M / EI) * x) - x := rfl

lemma pureBendingDispW_def (EI M x : ℝ) :
    pureBendingDispW EI M x = (EI / M) * (Real.cos ((M / EI) * x) - 1) := rfl

@[simp]
lemma pureBendingRot_zero (EI M : ℝ) : pureBendingRot EI M 0 = 0 := by
  simp [pureBendingRot]

@[simp]
lemma pureBendingDispU_zero (EI M : ℝ) : pureBendingDispU EI M 0 = 0 := by
  simp [pureBendingDispU]

@[simp]
lemma pureBendingDispW_zero (EI M : ℝ) : pureBendingDispW EI M 0 = 0 := by
  simp [pureBendingDispW]

/-- The pure-bending rotation satisfies $\varphi'(x) = M / EI$ everywhere. -/
theorem pureBending_hasDerivAt_rot (EI M x : ℝ) :
    HasDerivAt (pureBendingRot EI M) (M / EI) x := by
  convert (hasDerivAt_const x (M / EI)).mul (hasDerivAt_id x) using 1
  · ext y; simp [pureBendingRot]
  · ring

/-- The pure-bending axial displacement satisfies $u_s'(x) = \cos\varphi(x) - 1$ whenever
$EI \ne 0$ and $M \ne 0$. -/
theorem pureBending_hasDerivAt_dispU {EI M : ℝ} (hEI : EI ≠ 0) (hM : M ≠ 0) (x : ℝ) :
    HasDerivAt (pureBendingDispU EI M) (Real.cos (pureBendingRot EI M x) - 1) x := by
  have h1 : HasDerivAt (fun t : ℝ => (M / EI) * t) (M / EI) x := by
    simpa [smul_eq_mul] using (hasDerivAt_id x).const_mul (M / EI)
  have h2 : HasDerivAt (fun t : ℝ => (EI / M) * Real.sin ((M / EI) * t))
      ((EI / M) * (Real.cos ((M / EI) * x) * (M / EI))) x := by
    simpa [smul_eq_mul] using (h1.sin).const_mul (EI / M)
  have h3 := h2.sub (hasDerivAt_id x)
  have hcoeff : (EI / M) * (Real.cos ((M / EI) * x) * (M / EI)) - 1 =
      Real.cos (pureBendingRot EI M x) - 1 := by
    rw [pureBendingRot_def]
    field_simp
  exact hcoeff ▸ h3

/-- The pure-bending transverse displacement satisfies $w_s'(x) = -\sin\varphi(x)$ whenever
$EI \ne 0$ and $M \ne 0$. -/
theorem pureBending_hasDerivAt_dispW {EI M : ℝ} (hEI : EI ≠ 0) (hM : M ≠ 0) (x : ℝ) :
    HasDerivAt (pureBendingDispW EI M) (-Real.sin (pureBendingRot EI M x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (M / EI) * t) (M / EI) x := by
    simpa [smul_eq_mul] using (hasDerivAt_id x).const_mul (M / EI)
  have h2 : HasDerivAt (fun t : ℝ => (EI / M) * (Real.cos ((M / EI) * t) - 1))
      ((EI / M) * (-Real.sin ((M / EI) * x) * (M / EI))) x := by
    simpa [smul_eq_mul] using ((h1.cos).sub_const 1).const_mul (EI / M)
  have hcoeff : (EI / M) * (-Real.sin ((M / EI) * x) * (M / EI)) =
      -Real.sin (pureBendingRot EI M x) := by
    rw [pureBendingRot_def]
    field_simp
  exact hcoeff ▸ h2

/-- The deformed centerline under pure bending lies on a circle of radius $R = EI / M$ centered at
$(0, -EI / M)$. -/
theorem pureBending_circle_eq (EI M x : ℝ) :
    (x + pureBendingDispU EI M x) ^ 2 + (pureBendingDispW EI M x + EI / M) ^ 2 =
      (EI / M) ^ 2 := by
  simp only [pureBendingDispU, pureBendingDispW]
  have hx : x + ((EI / M) * Real.sin ((M / EI) * x) - x) =
      (EI / M) * Real.sin ((M / EI) * x) := by ring
  have hw : (EI / M) * (Real.cos ((M / EI) * x) - 1) + EI / M =
      (EI / M) * Real.cos ((M / EI) * x) := by ring
  rw [hx, hw]
  calc
    ((EI / M) * Real.sin ((M / EI) * x)) ^ 2 + ((EI / M) * Real.cos ((M / EI) * x)) ^ 2
        = (EI / M) ^ 2 * (Real.sin ((M / EI) * x) ^ 2 + Real.cos ((M / EI) * x) ^ 2) := by ring
    _ = (EI / M) ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
    _ = (EI / M) ^ 2 := mul_one _

/-- At $M = 2\pi EI / L$, the cantilever closes into a full circle with $\varphi(L) = 2\pi$,
$u_s(L) = -L$, and $w_s(L) = 0$. -/
theorem pureBending_closedCircle_at_twoPi {L EI : ℝ} (hL : L ≠ 0) (hEI : EI ≠ 0) :
    let M := 2 * Real.pi * EI / L
    pureBendingRot EI M L = 2 * Real.pi ∧
      pureBendingDispU EI M L = -L ∧
      pureBendingDispW EI M L = 0 := by
  intro M
  have harg : (M / EI) * L = 2 * Real.pi := by
    dsimp [M]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [pureBendingRot_def, harg]
  · rw [pureBendingDispU_def, harg, Real.sin_two_pi, mul_zero, zero_sub]
  · rw [pureBendingDispW_def, harg, Real.cos_two_pi, sub_self, mul_zero]

/-- For `EI ≠ 0` and `M ≠ 0`, the circular-arc pure-bending fields `(pureBendingDispU EI M,
pureBendingDispW EI M, pureBendingRot EI M)` solve the axially inextensible first-order beam ODE
system `IsInextensibleBeamODE` with `X_ab = 0`, `Z_ab = 0`, and `M_ab = -M`. -/
theorem pureBending_isInextensibleBeamODE {EI M : ℝ} (hEI : EI ≠ 0) (hM : M ≠ 0) (L : ℝ) :
    IsInextensibleBeamODE EI 0 0 (-M) 0 0 L
      (pureBendingDispU EI M) (pureBendingDispW EI M) (pureBendingRot EI M) := by
  rw [isInextensibleBeamODE_iff]
  refine ⟨hEI, fun x _ ↦ ?_⟩
  have hφd := pureBending_hasDerivAt_rot EI M x
  have hud := pureBending_hasDerivAt_dispU hEI hM x
  have hwd := pureBending_hasDerivAt_dispW hEI hM x
  rw [hφd.deriv, hud.deriv, hwd.deriv]
  exact ⟨hφd.differentiableAt, hud.differentiableAt, hwd.differentiableAt, by ring, rfl, rfl⟩

/-- For `EI ≠ 0`, `EA ≠ 0`, and `M ≠ 0`, the pure-bending fields solve the extensible first-order
fundamental beam ODE system `IsFundamentalBeamODE` with `X_ab = 0`, `Z_ab = 0`, and `M_ab = -M`. -/
theorem pureBending_isFundamentalBeamODE {EI EA M : ℝ} (hEI : EI ≠ 0) (hEA : EA ≠ 0) (hM : M ≠ 0)
    (L : ℝ) :
    IsFundamentalBeamODE EI EA 0 0 (-M) 0 0 L
      (pureBendingDispU EI M) (pureBendingDispW EI M) (pureBendingRot EI M) := by
  rw [isFundamentalBeamODE_iff]
  refine ⟨hEI, hEA, fun x hx ↦ ?_⟩
  obtain ⟨hdφ, hdu, hdw, h1, h2, h3⟩ :=
    ((isInextensibleBeamODE_iff _ _ _ _ _ _ _ _ _ _).1
      (pureBending_isInextensibleBeamODE hEI hM L)).2 x hx
  exact ⟨hdφ, hdu, hdw, h1, by rw [h2]; ring, by rw [h3]; ring⟩

private lemma shootingStep_pureBending (EI EA Δx M : ℝ) (s : ShootingNode) :
    let φMid := s.φ + (M / EI) * (Δx / 2)
    (shootingStep EI EA Δx ⟨0, 0, -M⟩ s).u = s.u + (Real.cos φMid - 1) * Δx ∧
      (shootingStep EI EA Δx ⟨0, 0, -M⟩ s).w = s.w - Real.sin φMid * Δx ∧
      (shootingStep EI EA Δx ⟨0, 0, -M⟩ s).φ = φMid + (M / EI) * (Δx / 2) := by
  intro φMid
  have hmid : s.φ + ((-(-M) + 0 * s.w - 0 * (s.x + s.u)) / EI) * (Δx / 2) = φMid := by
    dsimp [φMid]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [shootingStep_u]; dsimp only; rw [hmid]; ring
  · rw [shootingStep_w]; dsimp only; rw [hmid]; ring
  · rw [shootingStep_φ]; dsimp only; rw [hmid]; ring

private lemma trig_telescope_cos (θ : ℝ) (k : ℕ) :
    2 * Real.sin (θ / 2) * Real.cos (((k : ℝ) + 1 / 2) * θ) =
      Real.sin (((k : ℝ) + 1) * θ) - Real.sin ((k : ℝ) * θ) := by
  have h1 : Real.sin (((k : ℝ) + 1) * θ) =
      Real.sin (((k : ℝ) + 1 / 2) * θ + θ / 2) := by ring_nf
  have h2 : Real.sin ((k : ℝ) * θ) =
      Real.sin (((k : ℝ) + 1 / 2) * θ - θ / 2) := by ring_nf
  rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

private lemma trig_telescope_sin (θ : ℝ) (k : ℕ) :
    2 * Real.sin (θ / 2) * Real.sin (((k : ℝ) + 1 / 2) * θ) =
      Real.cos ((k : ℝ) * θ) - Real.cos (((k : ℝ) + 1) * θ) := by
  have h1 : Real.cos ((k : ℝ) * θ) =
      Real.cos (((k : ℝ) + 1 / 2) * θ - θ / 2) := by ring_nf
  have h2 : Real.cos (((k : ℝ) + 1) * θ) =
      Real.cos (((k : ℝ) + 1 / 2) * θ + θ / 2) := by ring_nf
  rw [h1, h2, Real.cos_sub, Real.cos_add]; ring

/-- Closed-form discrete trajectory at step $k \in \mathbb{N}$ for `shootingScheme` under pure
bending (`f = ⟨0, 0, -M⟩`), valid unconditionally for all `EA : ℝ` and any $N \ge 1$. -/
theorem pureBendingShooting_closedForm (EI EA L M : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    let dx := L / (N : ℝ)
    let θ := M * dx / EI
    let s := shootingScheme EI EA L N ⟨0, 0, -M⟩ k
    s.φ = (k : ℝ) * θ ∧
      2 * Real.sin (θ / 2) * (s.x + s.u) = dx * Real.sin ((k : ℝ) * θ) ∧
      2 * Real.sin (θ / 2) * s.w = dx * (Real.cos ((k : ℝ) * θ) - 1) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  set θ := M * (L / (N : ℝ)) / EI
  induction k with
  | zero =>
    rw [shootingScheme_zero]; simp
  | succ k ih =>
    rcases ih with ⟨ihφ, ihu, ihw⟩
    obtain ⟨hsu, hsw, hsφ⟩ :=
      shootingStep_pureBending EI EA (L / (N : ℝ)) M (shootingScheme EI EA L N ⟨0, 0, -M⟩ k)
    have hphiMid : (shootingScheme EI EA L N ⟨0, 0, -M⟩ k).φ + (M / EI) * (L / (N : ℝ) / 2) =
        ((k : ℝ) + 1 / 2) * θ := by
      rw [ihφ]; dsimp [θ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [shootingScheme_succ, hsφ, hphiMid, Nat.cast_succ]; ring
    · rw [shootingScheme_succ, shootingStep_x, hsu, hphiMid]
      have hcalc : 2 * Real.sin (θ / 2) *
          ((shootingScheme EI EA L N ⟨0, 0, -M⟩ k).x + L / (N : ℝ) +
            ((shootingScheme EI EA L N ⟨0, 0, -M⟩ k).u +
              (Real.cos (((k : ℝ) + 1 / 2) * θ) - 1) * (L / (N : ℝ)))) =
          2 * Real.sin (θ / 2) * ((shootingScheme EI EA L N ⟨0, 0, -M⟩ k).x +
            (shootingScheme EI EA L N ⟨0, 0, -M⟩ k).u) +
            (L / (N : ℝ)) * (2 * Real.sin (θ / 2) * Real.cos (((k : ℝ) + 1 / 2) * θ)) := by ring
      rw [hcalc, ihu, trig_telescope_cos, Nat.cast_succ]
      field_simp; ring
    · rw [shootingScheme_succ, hsw, hphiMid]
      have hcalc : 2 * Real.sin (θ / 2) *
          ((shootingScheme EI EA L N ⟨0, 0, -M⟩ k).w -
            Real.sin (((k : ℝ) + 1 / 2) * θ) * (L / (N : ℝ))) =
          2 * Real.sin (θ / 2) * (shootingScheme EI EA L N ⟨0, 0, -M⟩ k).w -
            (L / (N : ℝ)) * (2 * Real.sin (θ / 2) * Real.sin (((k : ℝ) + 1 / 2) * θ)) := by ring
      rw [hcalc, ihw, trig_telescope_sin, Nat.cast_succ]
      field_simp; ring

/-- Every discrete node `s := shootingScheme EI EA L N ⟨0, 0, -M⟩ k` lies on the exact circle
`(s.x + s.u) ^ 2 + (s.w + RN) ^ 2 = RN ^ 2` of discrete radius
`RN = (L / N) / (2 * sin ((M * (L / N) / EI) / 2))`. -/
theorem pureBendingShooting_discreteCircle_eq (EI EA L M : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hsin : Real.sin ((M * (L / (N : ℝ)) / EI) / 2) ≠ 0) (k : ℕ) :
    let RN := (L / (N : ℝ)) / (2 * Real.sin ((M * (L / (N : ℝ)) / EI) / 2))
    let s := shootingScheme EI EA L N ⟨0, 0, -M⟩ k
    (s.x + s.u) ^ 2 + (s.w + RN) ^ 2 = RN ^ 2 := by
  intro RN s
  obtain ⟨_, hu, hw⟩ := pureBendingShooting_closedForm EI EA L M hN k
  set dx := L / (N : ℝ)
  set θ := M * dx / EI
  have h2sin : 2 * Real.sin (θ / 2) ≠ 0 := mul_ne_zero two_ne_zero hsin
  have hRN : RN * (2 * Real.sin (θ / 2)) = dx := div_mul_cancel₀ dx h2sin
  have hxu : s.x + s.u = RN * Real.sin ((k : ℝ) * θ) :=
    mul_right_cancel₀ h2sin (by linear_combination hu - Real.sin ((k : ℝ) * θ) * hRN)
  have hwr : s.w + RN = RN * Real.cos ((k : ℝ) * θ) :=
    mul_right_cancel₀ h2sin (by linear_combination hw + (1 - Real.cos ((k : ℝ) * θ)) * hRN)
  rw [hxu, hwr]
  linear_combination RN ^ 2 * Real.sin_sq_add_cos_sq ((k : ℝ) * θ)

/-- Closed-form discrete endpoint formulas at $k = N$ for `shootingScheme` under pure bending. -/
theorem pureBendingShooting_endpoint (EI EA L M : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let θ := M * L / (N * EI)
    let sN := shootingScheme EI EA L N ⟨0, 0, -M⟩ N
    sN.φ = M * L / EI ∧
      2 * Real.sin (θ / 2) * (L + sN.u) = (L / N) * Real.sin (M * L / EI) ∧
      2 * Real.sin (θ / 2) * sN.w = (L / N) * (Real.cos (M * L / EI) - 1) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcf := pureBendingShooting_closedForm EI EA L M hN N
  dsimp only at hcf ⊢
  rw [shootingScheme_x] at hcf
  have hθ : M * (L / (N : ℝ)) / EI = M * L / ((N : ℝ) * EI) := by ring
  have hNθ : (N : ℝ) * (M * L / ((N : ℝ) * EI)) = M * L / EI := by field_simp
  have hNdx : (N : ℝ) * (L / (N : ℝ)) = L := by field_simp
  rw [hθ] at hcf
  rw [hNθ, hNdx] at hcf
  exact hcf

/-- Exact discrete circle closure at $M = 2\pi EI / L$ on `shootingScheme`: for every $N \ge 1$
the tip displacement $w_N = 0$, the tip rotation $\varphi_N = 2\pi$, and
$\sin(\pi / N)(L + u_N) = 0$; for every $N \ge 2$, $\sin(\pi / N) > 0$ so $u_N = -L$,
$w_N = 0$, and $\varphi_N = 2\pi$. -/
theorem pureBendingShooting_closedCircle {L EI : ℝ} (EA : ℝ) (hL : L ≠ 0) (hEI : EI ≠ 0) :
    let M := 2 * Real.pi * EI / L
    (∀ N : ℕ, 1 ≤ N →
      let sN := shootingScheme EI EA L N ⟨0, 0, -M⟩ N
      sN.φ = 2 * Real.pi ∧ Real.sin (Real.pi / N) * (L + sN.u) = 0 ∧ sN.w = 0) ∧
    (∀ N : ℕ, 2 ≤ N →
      let sN := shootingScheme EI EA L N ⟨0, 0, -M⟩ N
      sN.u = -L ∧ sN.w = 0 ∧ sN.φ = 2 * Real.pi) := by
  intro M
  have h1 : ∀ N : ℕ, 1 ≤ N →
      let sN := shootingScheme EI EA L N ⟨0, 0, -M⟩ N
      sN.φ = 2 * Real.pi ∧ Real.sin (Real.pi / N) * (L + sN.u) = 0 ∧ sN.w = 0 := by
    intro N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hep := pureBendingShooting_endpoint EI EA L M hN
    dsimp only at hep ⊢
    have hML : M * L / EI = 2 * Real.pi := by dsimp [M]; field_simp
    have hhalf : M * L / ((N : ℝ) * EI) / 2 = Real.pi / (N : ℝ) := by dsimp [M]; field_simp
    rw [hML, hhalf] at hep
    simp only [Real.sin_two_pi, Real.cos_two_pi, sub_self, mul_zero] at hep
    rcases hep with ⟨hφ, hu, hw⟩
    refine ⟨hφ, ?_, ?_⟩
    · have hu' : 2 * (Real.sin (Real.pi / (N : ℝ)) *
          (L + (shootingScheme EI EA L N ⟨0, 0, -M⟩ N).u)) = 0 := by linarith
      exact (mul_eq_zero.mp hu').resolve_left two_ne_zero
    · by_cases hsin : Real.sin (Real.pi / (N : ℝ)) = 0
      · have hN_pos : 0 < N := by omega
        rcases eq_or_ne N 1 with rfl | hN_gt
        · obtain ⟨_, hsw, _⟩ := shootingStep_pureBending EI EA (L / (1 : ℕ)) M
            (shootingScheme EI EA L 1 ⟨0, 0, -M⟩ 0)
          rw [shootingScheme_succ, hsw, shootingScheme_zero]
          dsimp only
          simp only [Nat.cast_one, div_one, zero_add]
          have harg1 : (M / EI) * (L / 2) = Real.pi := by dsimp [M]; field_simp
          rw [harg1, Real.sin_pi, zero_mul, sub_zero]
        · have hpi_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr hN_pos)
          have hpi_lt : Real.pi / (N : ℝ) < Real.pi :=
            div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N))
          exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi hpi_pos hpi_lt).ne'
      · exact mul_eq_zero.mp hw |>.resolve_left (mul_ne_zero two_ne_zero hsin)
  refine ⟨h1, ?_⟩
  intro N hN
  rcases h1 N (by omega) with ⟨hφ, hu, hw⟩
  have hpi_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hpi_lt : Real.pi / (N : ℝ) < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N))
  have hsin_ne : Real.sin (Real.pi / (N : ℝ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hpi_pos hpi_lt).ne'
  have hLu : L + (shootingScheme EI EA L N ⟨0, 0, -M⟩ N).u = 0 :=
    (mul_eq_zero.mp hu).resolve_left hsin_ne
  exact ⟨by linarith, hw, hφ⟩

/-- Dimensionless discrete curvature-to-moment ratio $(\pi / N) / \sin(\pi / N)$ at closed-circle
loading for $N$ numerical segments. -/
noncomputable def pureBendingCurvatureRatio (N : ℕ) : ℝ :=
  (Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ))

lemma pureBendingCurvatureRatio_def (N : ℕ) :
    pureBendingCurvatureRatio N = (Real.pi / (N : ℝ)) / Real.sin (Real.pi / (N : ℝ)) := rfl

/-- For the discrete circular arc of segment chord $\Delta x = L / N$ and turning angle
$\theta = 2\pi / N$ with $N \ge 2$, the dimensionless moment-to-curvature ratio $M R_N / EI$
equals $(\pi / N) / \sin(\pi / N)$. -/
theorem pureBending_discrete_curvature_ratio_eq {L EI : ℝ} (hL : L ≠ 0) (hEI : EI ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) :
    let M := 2 * Real.pi * EI / L
    let RN := (L / (N : ℝ)) / (2 * Real.sin (Real.pi / (N : ℝ)))
    M * RN / EI = pureBendingCurvatureRatio N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hpi_lt : Real.pi / (N : ℝ) < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N))
  have hsin_ne : Real.sin (Real.pi / (N : ℝ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hpi_pos hpi_lt).ne'
  dsimp only
  rw [pureBendingCurvatureRatio_def]
  field_simp

private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hcos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)) (y - Real.sin y) y := by
      intro y _
      convert (Real.hasDerivAt_cos y).sub ((hasDerivAt_const y 1).sub
        ((hasDerivAt_pow 2 y).div_const 2)) using 1
      ring
    have hint : IntervalIntegrable (fun y : ℝ => y - Real.sin y) volume 0 t :=
      (continuous_id.sub Real.continuous_sin).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    have hnn : 0 ≤ ∫ y in (0 : ℝ)..t, (y - Real.sin y) :=
      intervalIntegral.integral_nonneg ht.1 fun y hy => sub_nonneg.mpr (Real.sin_le hy.1)
    simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, sub_self] at hftc
    linarith
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6))
        (Real.cos y - (1 - y ^ 2 / 2)) y := by
    intro y _
    have hsub : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - 3 * y ^ 2 / 6) y :=
      (hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)
    convert (Real.hasDerivAt_sin y).sub hsub using 1
    ring
  have hint : IntervalIntegrable (fun y : ℝ => Real.cos y - (1 - y ^ 2 / 2)) volume 0 x :=
    (Real.continuous_cos.sub (continuous_const.sub
      ((continuous_pow 2).div_const 2))).intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hnn : 0 ≤ ∫ y in (0 : ℝ)..x, (Real.cos y - (1 - y ^ 2 / 2)) := by
    refine intervalIntegral.integral_nonneg hx0 fun y hy => ?_
    exact sub_nonneg.mpr (hcos y ⟨hy.1, hy.2.trans hx1⟩)
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at hftc
  linarith

/-- Non-asymptotic quadratic error bound for the discrete pure-bending curvature ratio: for all
$N \ge 4$, $0 \le (\pi / N) / \sin(\pi / N) - 1 \le (\pi^3 / 12) / N^2$. -/
theorem pureBending_discrete_error_bound {N : ℕ} (hN : 4 ≤ N) :
    0 ≤ pureBendingCurvatureRatio N - 1 ∧
      pureBendingCurvatureRatio N - 1 ≤ (Real.pi ^ 3 / 12) / (N : ℝ) ^ 2 := by
  set x := Real.pi / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x := div_pos Real.pi_pos hN_pos
  have hpi_lt_four : Real.pi < 4 := Real.pi_lt_four
  have hx_le_one : x ≤ 1 := by
    rw [div_le_one hN_pos]
    exact hpi_lt_four.le.trans (by exact_mod_cast hN)
  have hx_le_half_pi : x ≤ Real.pi / 2 := by
    dsimp [x]
    exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast (by omega : 2 ≤ N))
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (hx_le_half_pi.trans_lt (by linarith [Real.pi_pos]))
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
  rw [pureBendingCurvatureRatio_def]
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, one_le_div hsin_pos]
    exact hsin_le
  · have hlin : (2 / Real.pi) * x ≤ Real.sin x := Real.mul_le_sin hx_pos.le hx_le_half_pi
    have hcub : x - Real.sin x ≤ x ^ 3 / 6 := by
      linarith [sin_ge_sub_cube_div_six hx_pos.le hx_le_one]
    have hdiv : x / Real.sin x - 1 = (x - Real.sin x) / Real.sin x := by
      field_simp
    rw [hdiv]
    calc
      (x - Real.sin x) / Real.sin x
          ≤ (x ^ 3 / 6) / ((2 / Real.pi) * x) :=
        div_le_div₀ (by positivity) hcub (by positivity) hlin
      _ = (Real.pi / 12) * x ^ 2 := by
        field_simp
        ring
      _ = (Real.pi ^ 3 / 12) / (N : ℝ) ^ 2 := by
        dsimp [x]
        ring

/-- Quadratic $O(1 / N^2)$ convergence of the discrete pure-bending curvature ratio to $1$ as
$N \to \infty$. -/
theorem pureBending_discrete_error_isBigO :
    (fun N : ℕ => pureBendingCurvatureRatio N - 1) =O[atTop]
      (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ 2) := by
  refine IsBigO.of_bound (Real.pi ^ 3 / 12) ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  rcases pureBending_discrete_error_bound hN with ⟨h0, h1⟩
  have hnn : 0 ≤ (1 : ℝ) / (N : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg hnn]
  simpa [div_eq_mul_inv, mul_comm] using h1

/-! ### Williams Toggle Symmetry Reduction -/

/-- Geometric and material parameters of a symmetric two-member Williams toggle with member
length $L$, axial stiffness $EA$, flexural stiffness $EI$, and initial inclination angle $\psi$. -/
structure WilliamsToggleGeometry where
  /-- Undeformed length $L$ of each inclined toggle member. -/
  L : ℝ
  /-- Axial sectional stiffness $EA$. -/
  EA : ℝ
  /-- Flexural sectional stiffness $EI$. -/
  EI : ℝ
  /-- Initial inclination angle $\psi$ between each member axis and the horizontal. -/
  ψ : ℝ
  /-- Positivity of member length $L > 0$. -/
  hL : 0 < L
  /-- Positivity of axial stiffness $EA > 0$. -/
  hEA : 0 < EA
  /-- Positivity of flexural stiffness $EI > 0$. -/
  hEI : 0 < EI
  /-- Positivity of inclination angle $\psi > 0$. -/
  hψ_pos : 0 < ψ
  /-- Acute-angle restriction $\psi < \pi / 2$. -/
  hψ_lt : ψ < Real.pi / 2

/-- Local co-rotational right-end displacements $(u_2, w_2) = (-w_2^G \sin\psi, w_2^G \cos\psi)$
induced by global vertical apex displacement $w_2^G$ in the Williams toggle symmetry model. -/
noncomputable def williamsToggleLocalDisp (ψ w2G : ℝ) : ℝ × ℝ :=
  (-w2G * Real.sin ψ, w2G * Real.cos ψ)

/-- Applied vertical load $P = -X_{21} \sin\psi + Z_{21} \cos\psi$ in the Williams toggle
symmetry model. -/
noncomputable def williamsToggleVerticalLoad (ψ X21 Z21 : ℝ) : ℝ :=
  -X21 * Real.sin ψ + Z21 * Real.cos ψ

/-- Global horizontal symmetry reaction $H = X_{21} \cos\psi + Z_{21} \sin\psi$ at the apex of
the Williams toggle symmetry model. -/
noncomputable def williamsToggleHorizontalReaction (ψ X21 Z21 : ℝ) : ℝ :=
  X21 * Real.cos ψ + Z21 * Real.sin ψ

lemma williamsToggleLocalDisp_def (ψ w2G : ℝ) :
    williamsToggleLocalDisp ψ w2G = (-w2G * Real.sin ψ, w2G * Real.cos ψ) := rfl

lemma williamsToggleVerticalLoad_def (ψ X21 Z21 : ℝ) :
    williamsToggleVerticalLoad ψ X21 Z21 = -X21 * Real.sin ψ + Z21 * Real.cos ψ := rfl

lemma williamsToggleHorizontalReaction_def (ψ X21 Z21 : ℝ) :
    williamsToggleHorizontalReaction ψ X21 Z21 = X21 * Real.cos ψ + Z21 * Real.sin ψ := rfl

@[simp]
lemma williamsToggleLocalDisp_zero (ψ : ℝ) :
    williamsToggleLocalDisp ψ 0 = (0, 0) := by
  simp [williamsToggleLocalDisp]

@[simp]
lemma williamsToggleVerticalLoad_zero (ψ : ℝ) :
    williamsToggleVerticalLoad ψ 0 0 = 0 := by
  simp [williamsToggleVerticalLoad]

/-- Co-rotational kinematic and force transformation bridge: for a toggle member of length `L`
with undeformed inclination `α₀ = -ψ`, clamped left end `u_aG = 0`, vertically sliding right end
`u_bG = (0, w2G, 0)^T`, and local left-end force vector `f_ab = (-X21, -Z21, M12)^T`, the general
`localPhaseBDisp` and `globalRightForces ∘ globalLeftForces` maps reduce identically to
`williamsToggleLocalDisp`, `williamsToggleHorizontalReaction`, and `williamsToggleVerticalLoad`. -/
theorem williamsToggle_corotational_bridge (L ψ w2G X21 Z21 M12 : ℝ) :
    let u_aG : Fin 3 → ℝ := fun _ ↦ 0
    let u_bG : Fin 3 → ℝ := fun r ↦ match r with | 0 => 0 | 1 => w2G | 2 => 0
    let f_ab : Fin 3 → ℝ := fun r ↦ match r with | 0 => -X21 | 1 => -Z21 | 2 => M12
    (localPhaseBDisp L (-ψ) u_aG u_bG 0, localPhaseBDisp L (-ψ) u_aG u_bG 1) =
        williamsToggleLocalDisp ψ w2G ∧
      localPhaseBDisp L (-ψ) u_aG u_bG 2 = 0 ∧
      globalRightForces (globalLeftForces (-ψ) 0 f_ab) 0 =
        williamsToggleHorizontalReaction ψ X21 Z21 ∧
      globalRightForces (globalLeftForces (-ψ) 0 f_ab) 1 =
        williamsToggleVerticalLoad ψ X21 Z21 := by
  intro u_aG u_bG f_ab
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [localPhaseBDisp_zero, localPhaseBDisp_one, williamsToggleLocalDisp_def]
    dsimp only [u_aG, u_bG]
    simp only [sub_zero, zero_mul, zero_add, Real.cos_zero, sub_self, mul_zero, add_zero,
      Real.sin_zero, neg_zero, Real.sin_neg, Real.cos_neg]
    exact Prod.ext (by ring) (by ring)
  · rw [localPhaseBDisp_two]
    dsimp only [u_aG, u_bG]
    ring
  · rw [globalRightForces_zero, globalLeftForces_zero, williamsToggleHorizontalReaction_def]
    dsimp only [f_ab]
    simp only [sub_zero, Real.cos_neg, Real.sin_neg]
    ring
  · rw [globalRightForces_one, globalLeftForces_one, williamsToggleVerticalLoad_def]
    dsimp only [f_ab]
    simp only [sub_zero, Real.cos_neg, Real.sin_neg]
    ring

/-- The local displacement transformation preserves Euclidean norm squared:
$u_2^2 + w_2^2 = (w_2^G)^2$. -/
theorem williamsToggle_localDisp_norm_sq (ψ w2G : ℝ) :
    (williamsToggleLocalDisp ψ w2G).1 ^ 2 + (williamsToggleLocalDisp ψ w2G).2 ^ 2 = w2G ^ 2 := by
  simp only [williamsToggleLocalDisp]
  calc
    (-w2G * Real.sin ψ) ^ 2 + (w2G * Real.cos ψ) ^ 2
        = w2G ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
    _ = w2G ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
    _ = w2G ^ 2 := mul_one _

/-- Orthogonal inversion between local end forces $(X_{21}, Z_{21})$ and global apex force
components $(H, P)$ in the Williams toggle. -/
theorem williamsToggle_inverse_force (ψ X21 Z21 : ℝ) :
    let H := williamsToggleHorizontalReaction ψ X21 Z21
    let P := williamsToggleVerticalLoad ψ X21 Z21
    X21 = H * Real.cos ψ - P * Real.sin ψ ∧
      Z21 = H * Real.sin ψ + P * Real.cos ψ ∧
      X21 ^ 2 + Z21 ^ 2 = H ^ 2 + P ^ 2 := by
  dsimp only [williamsToggleHorizontalReaction, williamsToggleVerticalLoad]
  have hsc := Real.sin_sq_add_cos_sq ψ
  refine ⟨?_, ?_, ?_⟩
  · symm
    calc
      (X21 * Real.cos ψ + Z21 * Real.sin ψ) * Real.cos ψ -
          (-X21 * Real.sin ψ + Z21 * Real.cos ψ) * Real.sin ψ
          = X21 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
      _ = X21 := by rw [hsc, mul_one]
  · symm
    calc
      (X21 * Real.cos ψ + Z21 * Real.sin ψ) * Real.sin ψ +
          (-X21 * Real.sin ψ + Z21 * Real.cos ψ) * Real.cos ψ
          = Z21 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
      _ = Z21 := by rw [hsc, mul_one]
  · symm
    calc
      (X21 * Real.cos ψ + Z21 * Real.sin ψ) ^ 2 +
          (-X21 * Real.sin ψ + Z21 * Real.cos ψ) ^ 2
          = (X21 ^ 2 + Z21 ^ 2) * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
      _ = X21 ^ 2 + Z21 ^ 2 := by rw [hsc, mul_one]

/-- Virtual work equivalence between local end forces and global vertical apex load:
$X_{21} u_2 + Z_{21} w_2 = P w_2^G$. -/
theorem williamsToggle_virtual_work (ψ w2G X21 Z21 : ℝ) :
    X21 * (williamsToggleLocalDisp ψ w2G).1 + Z21 * (williamsToggleLocalDisp ψ w2G).2 =
      williamsToggleVerticalLoad ψ X21 Z21 * w2G := by
  simp only [williamsToggleLocalDisp, williamsToggleVerticalLoad]
  ring

/-- Squared deformed chord length of a Williams toggle member as a function of global vertical
displacement $w_2^G$, showing exact stress-free chord recovery at $w_2^G = 2 L \sin\psi$. -/
theorem williamsToggle_deformedChordSq (L ψ w2G : ℝ) :
    (L + (williamsToggleLocalDisp ψ w2G).1) ^ 2 + (williamsToggleLocalDisp ψ w2G).2 ^ 2 =
      L ^ 2 - 2 * L * w2G * Real.sin ψ + w2G ^ 2 := by
  simp only [williamsToggleLocalDisp]
  calc
    (L + -w2G * Real.sin ψ) ^ 2 + (w2G * Real.cos ψ) ^ 2
        = L ^ 2 - 2 * L * w2G * Real.sin ψ + w2G ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by
      ring
    _ = L ^ 2 - 2 * L * w2G * Real.sin ψ + w2G ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- First Williams toggle experimental geometry ($\psi = 0.0247$, monotonic load--displacement
response) with $L = 12.94$, $EA = 1.885 \times 10^6$, and $EI = 9.27 \times 10^3$. -/
noncomputable def williamsToggleGeometryOne : WilliamsToggleGeometry where
  L := 1294 / 100
  EA := 1885000
  EI := 9270
  ψ := 247 / 10000
  hL := by norm_num
  hEA := by norm_num
  hEI := by norm_num
  hψ_pos := by norm_num
  hψ_lt := by linarith [Real.pi_gt_three]

/-- Second Williams toggle experimental geometry ($\psi = 0.02985$, snap-through instability)
with $L = 12.94$, $EA = 1.885 \times 10^6$, and $EI = 9.27 \times 10^3$. -/
noncomputable def williamsToggleGeometryTwo : WilliamsToggleGeometry where
  L := 1294 / 100
  EA := 1885000
  EI := 9270
  ψ := 2985 / 100000
  hL := by norm_num
  hEA := by norm_num
  hEI := by norm_num
  hψ_pos := by norm_num
  hψ_lt := by linarith [Real.pi_gt_three]

/-- The dimensionless slenderness parameter $EA L^2 / EI$ of both Williams toggle benchmarks lies
strictly between $34048$ and $34049$ (approximately $34048.67$). -/
theorem williamsToggle_slenderness_bounds :
    (34048 < williamsToggleGeometryOne.EA * williamsToggleGeometryOne.L ^ 2 /
        williamsToggleGeometryOne.EI ∧
      williamsToggleGeometryOne.EA * williamsToggleGeometryOne.L ^ 2 /
        williamsToggleGeometryOne.EI < 34049) ∧
    (34048 < williamsToggleGeometryTwo.EA * williamsToggleGeometryTwo.L ^ 2 /
        williamsToggleGeometryTwo.EI ∧
      williamsToggleGeometryTwo.EA * williamsToggleGeometryTwo.L ^ 2 /
        williamsToggleGeometryTwo.EI < 34049) := by
  dsimp [williamsToggleGeometryOne, williamsToggleGeometryTwo]
  norm_num

end Papers.arxiv_2104_09262

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396v1, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2108_09396.CellEnergies

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Surface Curvature Bridges and Canham–Helfrich Bending Force (`arXiv:2108.09396v1`)

Formalization under standard Lean axioms of the shape tensor, Weingarten mean/Gaussian curvature
bridges, and Canham–Helfrich normal bending force density from Appendix B (`forces.tex`) and
`cell-energies.tex` of Andrew Kassen, Aaron Barrett, Varun Shankar, and Aaron L. Fogelson,
*Immersed boundary simulations of cell-cell interactions in whole blood* (`arXiv:2108.09396v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_09396`:

- `shapeTensor`, `shapeTensor_trace_eq_two_mul_meanCurvature`, `shapeTensor_det_eq_gaussCurvature`,
  `unitNormal_eq_inv_sqrt_det_smul_cross`.
- `canhamHelfrichForce`, `canhamHelfrichForcePrinted`, `canhamHelfrichForcePrinted_eq_two_smul`.
- `sphereBendingEnergy`, `hasDerivAt_sphereBendingEnergy`,
  `canhamHelfrichForce_sphere_eq_neg_deriv_div_area`, `canhamHelfrichForcePrinted_sphere_ne`.
- `cylBendingEnergy`, `hasDerivAt_cylBendingEnergy`, `canhamHelfrichForce_cyl_eq`,
  `canhamHelfrichForcePrinted_cyl_ne`, `outwardCylinder`, `canhamHelfrichForce_outwardCylinder`.

## Source correspondence

- `forces.tex` (Appendix B: unit normal and Canham–Helfrich bending force equations) and
  `cell-energies.tex` (Canham–Helfrich bending energy).

For the Canham–Helfrich bending energy density `W_CH(H) = 2 * κ * (H - H') ^ 2`, taking the first
normal variation yields the bending force prefactor `-2 * κ` (`canhamHelfrichForce`), whereas the
expression printed in `forces.tex` carries prefactor `-4 * κ` (`canhamHelfrichForcePrinted`). Both
versions are formalized, with radial energy differentiation witnesses on spheres (`H' ≠ 0`,
`canhamHelfrichForcePrinted_sphere_ne`) and circular cylinders (including `H' = 0`,
`canhamHelfrichForcePrinted_cyl_ne`); see `README.md` (`## Formalization Notes`, Note 3).
-/

@[expose] public section

open Function Matrix WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2108_09396

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 4. Surface curvature bridge and Canham–Helfrich bending force -/

section BendingForce

/-- Shape tensor `K_α^β = b_{αμ} g^{μβ}` of a parametrized surface `X : ℝ² → ℝ³` at `ξ`, formed
from `ParametricSurface.secondFundFormMat` and the inverse of `ParametricSurface.firstFundForm`. -/
def shapeTensor (X : ℝ² → ℝ³) (ξ : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  ParametricSurface.secondFundFormMat X ξ * (ParametricSurface.firstFundForm X ξ)⁻¹

/-- Defining formula for `shapeTensor`. -/
theorem shapeTensor_def (X : ℝ² → ℝ³) (ξ : ℝ²) :
    shapeTensor X ξ =
      ParametricSurface.secondFundFormMat X ξ * (ParametricSurface.firstFundForm X ξ)⁻¹ := rfl

/-- The trace of `shapeTensor X ξ` equals twice `ParametricSurface.meanCurvature X ξ`. -/
theorem shapeTensor_trace_eq_two_mul_meanCurvature (X : ℝ² → ℝ³) (ξ : ℝ²) :
    (shapeTensor X ξ).trace = 2 * ParametricSurface.meanCurvature X ξ := by
  rw [shapeTensor_def, Matrix.trace_mul_comm, ParametricSurface.meanCurvature_def,
    ParametricSurface.weingartenMatrix_def, Matrix.neg_mul, Matrix.trace_neg]
  ring

/-- The determinant of `shapeTensor X ξ` equals `ParametricSurface.gaussCurvature X ξ`. -/
theorem shapeTensor_det_eq_gaussCurvature (X : ℝ² → ℝ³) (ξ : ℝ²) :
    (shapeTensor X ξ).det = ParametricSurface.gaussCurvature X ξ := by
  rw [shapeTensor_def, ParametricSurface.gaussCurvature_def,
    ParametricSurface.weingartenMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_neg,
    Fintype.card_fin, neg_one_pow_two, one_mul, mul_comm]

/-- Normalization of `ParametricSurface.normalCross` by `(√(det g))⁻¹` reproduces
`ParametricSurface.unitNormal`. -/
theorem unitNormal_eq_inv_sqrt_det_smul_cross (X : ℝ² → ℝ³) (ξ : ℝ²) :
    (Real.sqrt (ParametricSurface.firstFundForm X ξ).det)⁻¹ •
      ParametricSurface.normalCross X ξ = ParametricSurface.unitNormal X ξ := by
  rw [ParametricSurface.unitNormal_def, ParametricSurface.norm_normalCross_eq_sqrt_det]

/-- Exact Canham–Helfrich normal bending force density
`-(2 * κ * (lapH + 2 * (H - H') * (H ^ 2 - K + H * H'))) • n` corresponding to bending energy
density `canhamHelfrichEnergy κ H H' = 2 * κ * (H - H') ^ 2`. -/
def canhamHelfrichForce (κ H H' lapH K : ℝ) (n : ℝ³) : ℝ³ :=
  -(2 * κ * (lapH + 2 * (H - H') * (H ^ 2 - K + H * H'))) • n

/-- Defining formula for `canhamHelfrichForce`. -/
theorem canhamHelfrichForce_def (κ H H' lapH K : ℝ) (n : ℝ³) :
    canhamHelfrichForce κ H H' lapH K n =
      -(2 * κ * (lapH + 2 * (H - H') * (H ^ 2 - K + H * H'))) • n := rfl

/-- Printed Canham–Helfrich bending force expression from `forces.tex`, which uses prefactor
`-4 * κ` instead of `-2 * κ`. -/
def canhamHelfrichForcePrinted (κ H H' lapH K : ℝ) (n : ℝ³) : ℝ³ :=
  -(4 * κ * (lapH + 2 * (H - H') * (H ^ 2 - K + H * H'))) • n

/-- Defining formula for `canhamHelfrichForcePrinted`. -/
theorem canhamHelfrichForcePrinted_def (κ H H' lapH K : ℝ) (n : ℝ³) :
    canhamHelfrichForcePrinted κ H H' lapH K n =
      -(4 * κ * (lapH + 2 * (H - H') * (H ^ 2 - K + H * H'))) • n := rfl

/-- The printed Canham–Helfrich bending force equals twice the exact bending force. -/
theorem canhamHelfrichForcePrinted_eq_two_smul (κ H H' lapH K : ℝ) (n : ℝ³) :
    canhamHelfrichForcePrinted κ H H' lapH K n =
      (2 : ℝ) • canhamHelfrichForce κ H H' lapH K n := by
  rw [canhamHelfrichForcePrinted_def, canhamHelfrichForce_def, smul_smul]
  congr 1
  ring

/-- Total Canham–Helfrich bending energy on a sphere of radius `R` with outward unit normal
(`H = -1 / R`) and spontaneous curvature `H'`. -/
def sphereBendingEnergy (κ H' R : ℝ) : ℝ :=
  4 * Real.pi * R ^ 2 * canhamHelfrichEnergy κ (-1 / R) H'

/-- Radial derivative of `sphereBendingEnergy κ H'` at `R ≠ 0`. -/
theorem hasDerivAt_sphereBendingEnergy (κ H' : ℝ) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (sphereBendingEnergy κ H') (16 * Real.pi * κ * H' * (1 + R * H')) R := by
  have hev : sphereBendingEnergy κ H' =ᶠ[𝓝 R]
      fun r ↦ 8 * Real.pi * κ * (1 + r * H') ^ 2 := by
    filter_upwards [eventually_ne_nhds hR] with r hr
    rw [sphereBendingEnergy, canhamHelfrichEnergy_def]
    field_simp [hr]
    ring
  have hd_lin : HasDerivAt (fun r : ℝ ↦ 1 + r * H') H' R := by
    simpa using ((hasDerivAt_id R).mul_const H').const_add 1
  have hd : HasDerivAt (fun r : ℝ ↦ 8 * Real.pi * κ * (1 + r * H') ^ 2)
      (8 * Real.pi * κ * (2 * (1 + R * H') ^ 1 * H')) R :=
    (hd_lin.pow 2).const_mul (8 * Real.pi * κ)
  refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
  ring

/-- On a sphere of radius `R ≠ 0`, the normal component of `canhamHelfrichForce` equals
`-(d/dR sphereBendingEnergy) / (4 * π * R²)`. -/
theorem canhamHelfrichForce_sphere_eq_neg_deriv_div_area (κ H' : ℝ) {R : ℝ} (hR : R ≠ 0)
    {n : ℝ³} (hn : ‖n‖ = 1) :
    inner ℝ (canhamHelfrichForce κ (-1 / R) H' 0 (1 / R ^ 2) n) n =
      -(16 * Real.pi * κ * H' * (1 + R * H')) / (4 * Real.pi * R ^ 2) := by
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [canhamHelfrichForce_def, real_inner_smul_left, hnn, mul_one]
  field_simp [hR, Real.pi_ne_zero]
  ring

/-- **Sphere counterexample (Note 3).** On a sphere of radius `0 < R` with `κ ≠ 0`, `H' ≠ 0`,
and `1 + R * H' ≠ 0`, the normal component of the printed Canham–Helfrich force disagrees with
`-(d/dR sphereBendingEnergy) / (4 * π * R²)`. -/
theorem canhamHelfrichForcePrinted_sphere_ne {κ H' R : ℝ} (hκ : κ ≠ 0) (hR : 0 < R)
    (hH' : H' ≠ 0) (hRH' : 1 + R * H' ≠ 0) {n : ℝ³} (hn : ‖n‖ = 1) :
    inner ℝ (canhamHelfrichForcePrinted κ (-1 / R) H' 0 (1 / R ^ 2) n) n ≠
      -(16 * Real.pi * κ * H' * (1 + R * H')) / (4 * Real.pi * R ^ 2) := by
  rw [canhamHelfrichForcePrinted_eq_two_smul, real_inner_smul_left,
    canhamHelfrichForce_sphere_eq_neg_deriv_div_area κ H' hR.ne' hn]
  intro heq
  have hnum : -(16 * Real.pi * κ * H' * (1 + R * H')) / (4 * Real.pi * R ^ 2) = 0 := by
    linarith
  have hden : 4 * Real.pi * R ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff] at hnum
  rcases hnum with hzero | hzero
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hprod : 16 * Real.pi * κ * H' * (1 + R * H') = 0 := by linarith
    simp [hpi, hκ, hH', hRH'] at hprod
  · exact hden hzero

/-- Total Canham–Helfrich bending energy on a circular cylinder of radius `R` and length `L` with
outward unit normal (`H = -1 / (2 * R)`) and zero spontaneous curvature (`H' = 0`). -/
def cylBendingEnergy (κ L R : ℝ) : ℝ :=
  2 * Real.pi * R * L * canhamHelfrichEnergy κ (-1 / (2 * R)) 0

/-- Radial derivative of `cylBendingEnergy κ L` at `R ≠ 0`. -/
theorem hasDerivAt_cylBendingEnergy (κ L : ℝ) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (cylBendingEnergy κ L) (-Real.pi * κ * L / R ^ 2) R := by
  have hev : cylBendingEnergy κ L =ᶠ[𝓝 R] fun r ↦ Real.pi * κ * L * r⁻¹ := by
    filter_upwards [eventually_ne_nhds hR] with r hr
    rw [cylBendingEnergy, canhamHelfrichEnergy_def]
    field_simp [hr]
    ring
  have hd : HasDerivAt (fun r : ℝ ↦ Real.pi * κ * L * r⁻¹)
      (Real.pi * κ * L * (-(R ^ 2)⁻¹)) R :=
    (hasDerivAt_inv hR).const_mul (Real.pi * κ * L)
  refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
  ring

/-- On a circular cylinder of radius `0 < R` and length `0 < L` with `H' = 0`, the normal
component of `canhamHelfrichForce` equals `-(d/dR cylBendingEnergy) / (2 * π * R * L)` and
reduces to `κ / (2 * R ^ 3)`. -/
theorem canhamHelfrichForce_cyl_eq (κ : ℝ) {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {n : ℝ³} (hn : ‖n‖ = 1) :
    inner ℝ (canhamHelfrichForce κ (-1 / (2 * R)) 0 0 0 n) n =
        -(-Real.pi * κ * L / R ^ 2) / (2 * Real.pi * R * L) ∧
      inner ℝ (canhamHelfrichForce κ (-1 / (2 * R)) 0 0 0 n) n = κ / (2 * R ^ 3) := by
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hval : inner ℝ (canhamHelfrichForce κ (-1 / (2 * R)) 0 0 0 n) n = κ / (2 * R ^ 3) := by
    rw [canhamHelfrichForce_def, real_inner_smul_left, hnn, mul_one]
    field_simp [hR.ne']
    ring
  refine ⟨?_, hval⟩
  rw [hval]
  field_simp [hR.ne', hL.ne', Real.pi_ne_zero]

/-- **Cylinder counterexample (Note 3, RBC spontaneous curvature `H' = 0`).** On a circular
cylinder of radius `0 < R` with `κ ≠ 0` and `H' = 0`, the printed Canham–Helfrich force yields
normal component `κ / R ^ 3 ≠ κ / (2 * R ^ 3)`. -/
theorem canhamHelfrichForcePrinted_cyl_ne {κ R : ℝ} (hκ : κ ≠ 0) (hR : 0 < R)
    {n : ℝ³} (hn : ‖n‖ = 1) :
    inner ℝ (canhamHelfrichForcePrinted κ (-1 / (2 * R)) 0 0 0 n) n = κ / R ^ 3 ∧
      inner ℝ (canhamHelfrichForcePrinted κ (-1 / (2 * R)) 0 0 0 n) n ≠ κ / (2 * R ^ 3) := by
  have hval : inner ℝ (canhamHelfrichForcePrinted κ (-1 / (2 * R)) 0 0 0 n) n = κ / R ^ 3 := by
    rw [canhamHelfrichForcePrinted_eq_two_smul, real_inner_smul_left,
      (canhamHelfrichForce_cyl_eq κ one_pos hR hn).2]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have hpow : R ^ 3 ≠ 0 := pow_ne_zero 3 hR.ne'
  have hzero : κ / R ^ 3 = 0 := by
    have hmul := congrArg (· * (2 * R ^ 3)) heq
    field_simp [hpow] at hmul
    have hκ0 : κ = 0 := by linarith
    simp [hκ0]
  exact hκ ((div_eq_zero_iff.mp hzero).resolve_right hpow)

/-- Outward-oriented circular cylinder parametrization `q ↦ (R cos (-q₁), R sin (-q₁), q₀)` of
radius `R`. -/
def outwardCylinder (R : ℝ) (q : ℝ²) : ℝ³ :=
  toLp 2 ![R * Real.cos (-q 1), R * Real.sin (-q 1), q 0]

private lemma contDiff_verticalCylinder (R : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : (fun q : ℝ² ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]) =
      fun q ↦ (R * Real.cos (P1 q)) • e0 + (R * Real.sin (P1 q)) • e1 + P0 q • e2 := by
    funext q; ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2]
  rw [hfun]
  have hP0 : ContDiff ℝ 2 P0 := P0.contDiff (n := 2)
  have hP1 : ContDiff ℝ 2 P1 := P1.contDiff (n := 2)
  exact ((((contDiff_const.mul (Real.contDiff_cos.comp hP1)).smul contDiff_const).add
    ((contDiff_const.mul (Real.contDiff_sin.comp hP1)).smul contDiff_const)).add
    (hP0.smul contDiff_const))

/-- **ParametricSurface curvature bridge on the outward cylinder.** For `0 < R`, the outward
cylinder has `meanCurvature = -1 / (2 * R)`, `gaussCurvature = 0`, and unit normal
`(cos (-p₁), sin (-p₁), 0)`, so `canhamHelfrichForce` has normal component `κ / (2 * R ^ 3)`. -/
theorem canhamHelfrichForce_outwardCylinder (κ : ℝ) {R : ℝ} (hR : 0 < R) (p : ℝ²) :
    let σ := outwardCylinder R
    ParametricSurface.meanCurvature σ p = -1 / (2 * R) ∧
      ParametricSurface.gaussCurvature σ p = 0 ∧
      inner ℝ (canhamHelfrichForce κ (ParametricSurface.meanCurvature σ p) 0 0
        (ParametricSurface.gaussCurvature σ p) (ParametricSurface.unitNormal σ p))
        (ParametricSurface.unitNormal σ p) = κ / (2 * R ^ 3) := by
  let σ₀ : ℝ² → ℝ³ := fun q ↦ toLp 2 ![R * Real.cos (q 1), R * Real.sin (q 1), q 0]
  have hσ_eq : outwardCylinder R = fun q : ℝ² ↦ σ₀ (toLp 2 ![q 0, -q 1]) := rfl
  have hH : ParametricSurface.meanCurvature (outwardCylinder R) p = -1 / (2 * R) := by
    rw [hσ_eq, ParametricSurface.meanCurvature_comp_negSnd
        ((contDiff_verticalCylinder R).contDiffAt),
      ParametricSurface.meanCurvature_verticalCylinder hR]
    ring
  have hK : ParametricSurface.gaussCurvature (outwardCylinder R) p = 0 := by
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    let e0 : ℝ³ := EuclideanSpace.single 0 1
    let e1 : ℝ³ := EuclideanSpace.single 1 1
    let e2 : ℝ³ := EuclideanSpace.single 2 1
    have ht01 : ∀ q : ℝ²,
        ParametricSurface.paramTangent (outwardCylinder R) q 0 = e2 ∧
        ParametricSurface.paramTangent (outwardCylinder R) q 1 =
          (R * Real.sin (-P1 q)) • e0 + (-R * Real.cos (-P1 q)) • e1 := by
      intro q
      have hfun : outwardCylinder R = fun r ↦
          (R * Real.cos (-P1 r)) • e0 + (R * Real.sin (-P1 r)) • e1 + P0 r • e2 := by
        funext r; ext k; fin_cases k <;> simp [outwardCylinder, P0, P1, e0, e1, e2]
      have hd0 : HasFDerivAt (fun r : ℝ² ↦ R * Real.cos (-P1 r))
          ((R * Real.sin (-q 1)) • P1) q := by
        have h1 : HasDerivAt (fun x ↦ R * Real.cos (-x)) (R * Real.sin (-q 1)) (q 1) := by
          refine (((Real.hasDerivAt_cos (-q 1)).comp (q 1)
            (hasDerivAt_neg (q 1))).const_mul R).congr_deriv ?_
          ring
        exact HasDerivAt.comp_hasFDerivAt (f := fun r : ℝ² ↦ P1 r) q h1
          (P1.hasFDerivAt (x := q))
      have hd1 : HasFDerivAt (fun r : ℝ² ↦ R * Real.sin (-P1 r))
          ((-R * Real.cos (-q 1)) • P1) q := by
        have h1 : HasDerivAt (fun x ↦ R * Real.sin (-x)) (-R * Real.cos (-q 1)) (q 1) := by
          refine (((Real.hasDerivAt_sin (-q 1)).comp (q 1)
            (hasDerivAt_neg (q 1))).const_mul R).congr_deriv ?_
          ring
        exact HasDerivAt.comp_hasFDerivAt (f := fun r : ℝ² ↦ P1 r) q h1
          (P1.hasFDerivAt (x := q))
      have htot := ((hd0.smul_const e0).fun_add (hd1.smul_const e1)).fun_add
        ((P0.hasFDerivAt (x := q)).smul_const e2)
      rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def, hfun, htot.fderiv]
      refine ⟨?_, ?_⟩
      · ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2]
      · ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2]
    have ht0 : ∀ q : ℝ², ParametricSurface.paramTangent (outwardCylinder R) q 0 = e2 :=
      fun q ↦ (ht01 q).1
    have ht1 : ∀ q : ℝ², ParametricSurface.paramTangent (outwardCylinder R) q 1 =
        (R * Real.sin (-P1 q)) • e0 + (-R * Real.cos (-P1 q)) • e1 :=
      fun q ↦ (ht01 q).2
    have hsd00 : ParametricSurface.paramSecondDeriv (outwardCylinder R) p 0 0 = 0 := by
      rw [ParametricSurface.paramSecondDeriv_def]
      simp_rw [ht0]
      rw [fderiv_const_apply]
      rfl
    have hsd10 : ParametricSurface.paramSecondDeriv (outwardCylinder R) p 1 0 = 0 := by
      rw [ParametricSurface.paramSecondDeriv_def]
      simp_rw [ht0]
      rw [fderiv_const_apply]
      rfl
    have hsd01 : ParametricSurface.paramSecondDeriv (outwardCylinder R) p 0 1 = 0 := by
      have hd0' : HasFDerivAt (fun r : ℝ² ↦ R * Real.sin (-P1 r))
          ((-R * Real.cos (-p 1)) • P1) p := by
        have h1 : HasDerivAt (fun x ↦ R * Real.sin (-x)) (-R * Real.cos (-p 1)) (p 1) := by
          refine (((Real.hasDerivAt_sin (-p 1)).comp (p 1)
            (hasDerivAt_neg (p 1))).const_mul R).congr_deriv ?_
          ring
        exact HasDerivAt.comp_hasFDerivAt (f := fun r : ℝ² ↦ P1 r) p h1
          (P1.hasFDerivAt (x := p))
      have hd1' : HasFDerivAt (fun r : ℝ² ↦ -R * Real.cos (-P1 r))
          ((-R * Real.sin (-p 1)) • P1) p := by
        have h1 : HasDerivAt (fun x ↦ -R * Real.cos (-x)) (-R * Real.sin (-p 1)) (p 1) := by
          refine (((Real.hasDerivAt_cos (-p 1)).comp (p 1)
            (hasDerivAt_neg (p 1))).const_mul (-R)).congr_deriv ?_
          ring
        exact HasDerivAt.comp_hasFDerivAt (f := fun r : ℝ² ↦ P1 r) p h1
          (P1.hasFDerivAt (x := p))
      rw [ParametricSurface.paramSecondDeriv_def]
      simp_rw [ht1]
      rw [((hd0'.smul_const e0).fun_add (hd1'.smul_const e1)).fderiv]
      simp [P1, e0, e1]
    have hb00 : ParametricSurface.secondFundFormMat (outwardCylinder R) p 0 0 = 0 := by
      simp [ParametricSurface.secondFundFormMat_apply, hsd00]
    have hb01 : ParametricSurface.secondFundFormMat (outwardCylinder R) p 0 1 = 0 := by
      simp [ParametricSurface.secondFundFormMat_apply, hsd01]
    have hb10 : ParametricSurface.secondFundFormMat (outwardCylinder R) p 1 0 = 0 := by
      simp [ParametricSurface.secondFundFormMat_apply, hsd10]
    rw [ParametricSurface.gaussCurvature_def, ParametricSurface.weingartenMatrix_def,
      Matrix.det_mul]
    have hII_det : (ParametricSurface.secondFundFormMat (outwardCylinder R) p).det = 0 := by
      rw [Matrix.det_fin_two, hb00, hb01, hb10]
      ring
    rw [hII_det, mul_zero]
  have hun : ‖ParametricSurface.unitNormal (outwardCylinder R) p‖ = 1 := by
    rw [hσ_eq, ParametricSurface.unitNormal_comp_negSnd, norm_neg,
      ParametricSurface.unitNormal_verticalCylinder hR]
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, neg_sq, one_pow]
    nlinarith [Real.cos_sq_add_sin_sq (-p 1)]
  refine ⟨hH, hK, ?_⟩
  rw [hH, hK]
  exact (canhamHelfrichForce_cyl_eq κ one_pos hR hun).2

end BendingForce

end Papers.arxiv_2108_09396

end

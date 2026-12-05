module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa, "Improved Wall-Normal
   Derivative Formulae for Anisotropic Adaptive Simplex-Element Grids", arXiv:2101.11475 (v1),
   https://arxiv.org/abs/2101.11475. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2101_11475.FiniteDifference
public import Papers.arxiv_2101_11475.SimplexFVM
public import Papers.arxiv_2101_11475.WallNormalGradients

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Two-Dimensional Laminar Flat-Plate Boundary Layer, Skin Friction, and Anisotropic Grid Comparison

This module formalizes the two-dimensional laminar flat-plate boundary-layer step-length schedules,
viscous wall skin-friction coefficient formulae, and end-to-end comparisons of all least-squares
and finite-difference wall-normal derivative methods on concrete skewed anisotropic boundary
triangles in `EuclideanSpace ℝ (Fin 2)`, under standard Lean axioms.

Specifically, we establish:

1. **Blasius similarity coordinate and parabolic FD-III step-length schedule**:
   - Freestream Reynolds number per unit length `reynoldsPerUnitLength`, local Reynolds number
     `localReynolds`, Blasius similarity coordinate `blasiusEta y x Re_x = (y / x) * √Re_x`, and
     the boundary-layer finite-difference step-length `fdThreeBlasiusHeight η x_j Re_inf =
     η * √(x_j / Re_inf)`.
   - Strict positivity and nonvanishing at boundary face centroids `x_j > 0`, exact parabolic
     scaling `(fdThreeBlasiusHeight η x_j Re_inf)² = (η² / Re_inf) * x_j` in physical space, exact
     invariance `blasiusEta (fdThreeBlasiusHeight η x_j Re_inf) x_j (Re_inf * x_j) = η` in the
     similarity coordinate (with iff inversion), and linear exactness of FD-III($\eta$) on
     continuous affine velocity fields.
2. **Global constant step-length at `x_j = 1.0` — statement discrepancy and repaired formula**:
   - Comparison between the printed global constant `fdThreePrintedConstHeight η Re_inf =
     η * √Re_inf` and the repaired constant `fdThreeConstHeightAtOne η Re_inf = η / √Re_inf`
     obtained by evaluating `fdThreeBlasiusHeight` at `x_j = 1`.
   - Sharp identity `fdThreeBlasiusHeight η 1 Re_inf = fdThreeConstHeightAtOne η Re_inf`, exact
     ratio `Re_inf`, iff coincidence criterion `Re_inf = 1` (for `η ≠ 0`, `0 < Re_inf`), and
     concrete benchmark counterexample (`1 / 2000 ≠ 500`) at `η = 1 / 2`, `Re_inf = 10 ^ 6`,
     `x_j = 1 ∈ [0, 2]`.
3. **Two-dimensional flat-plate viscous stress and skin-friction coefficient `C_{fx}`**:
   - Orthonormal flat-plate frame `flatPlateUnitTangent = !₂[1, 0]` and
     `flatPlateUnitNormal = !₂[0, 1]` on `EuclideanSpace ℝ (Fin 2)`.
   - Viscous stress rows `flatPlateStressRowPrinted` and `flatPlateStressRowStokes`, stress-based
     skin friction `skinFrictionFromStress`, least-squares skin friction `skinFrictionLsq`, and
     finite-difference skin friction `skinFrictionFd`, proving exact agreement of both stress-row
     conventions along `flatPlateUnitNormal` and proving the impermeable/no-slip wall identity
     `fderiv ℝ v !₂[x_0, 0] flatPlateUnitTangent = 0` (`∂v/∂x = 0`), under which `skinFrictionLsq`
     reduces identically to `skinFrictionFd`.
4. **Intended-domain non-vacuity and anisotropic simplex-grid comparison**:
   - Exact Fréchet derivative and Riesz gradient of `quadraticWallProfile`, together with general
     strict contraction of cell-to-cell skin-friction jumps under common-step FD-III relative to
     FD-II.
   - Two adjacent skewed high-aspect-ratio boundary triangles `flatPlateTriLeft` and
     `flatPlateTriRight` (`Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`) resting on `y = 0` in
     `x ∈ [0, 2]`: FD-I fails linear exactness on `u(x, y) = 2x + 5y` (`1265 / 3 ≠ 5`), whereas
     nodal LSQ, F-ANG, C-ANG, FD-II, and FD-III (both parabolic Blasius and repaired constant) all
     recover the exact derivative `5`; on the no-slip quadratic boundary-layer profile
     `u(x, y) = 4y - 50y²` at `M_inf = 0.15`, `Re_inf = 10 ^ 6`, `η = 0.5`, FD-I and FD-II exhibit a
     strict skin-friction jump across the two irregular triangles while common-step FD-III produces
     zero jump; and `simplexFaceAreaWeightedCentroid flatPlateTriLeft 2` lies in the triangle's
     convex hull with strictly positive wall-normal step-length.

## Main declarations

* `Papers.arxiv_2101_11475.reynoldsPerUnitLength`, `Papers.arxiv_2101_11475.localReynolds`,
  `Papers.arxiv_2101_11475.blasiusEta`, `Papers.arxiv_2101_11475.fdThreeBlasiusHeight`,
  `Papers.arxiv_2101_11475.fdThreeBlasiusHeight_sq`,
  `Papers.arxiv_2101_11475.blasiusEta_fdThreeBlasiusHeight`,
  `Papers.arxiv_2101_11475.blasiusEta_eq_iff_eq_fdThreeBlasiusHeight`
* `Papers.arxiv_2101_11475.fdThreePrintedConstHeight`,
  `Papers.arxiv_2101_11475.fdThreeConstHeightAtOne`,
  `Papers.arxiv_2101_11475.fdThreeBlasiusHeight_one`,
  `Papers.arxiv_2101_11475.fdThreeBlasiusHeight_one_eq_printed_iff`,
  `Papers.arxiv_2101_11475.fdThreeBlasiusHeight_benchmark_ne_printed`
* `Papers.arxiv_2101_11475.flatPlateUnitNormal`, `Papers.arxiv_2101_11475.flatPlateUnitTangent`,
  `Papers.arxiv_2101_11475.flatPlateStressRowPrinted`,
  `Papers.arxiv_2101_11475.flatPlateStressRowStokes`,
  `Papers.arxiv_2101_11475.skinFrictionFromStress`, `Papers.arxiv_2101_11475.skinFrictionLsq`,
  `Papers.arxiv_2101_11475.skinFrictionFd`,
  `Papers.arxiv_2101_11475.fderiv_flatPlateUnitTangent_eq_zero_of_vanish_on_wall`,
  `Papers.arxiv_2101_11475.skinFrictionLsq_eq_skinFrictionFd_of_vanish_on_wall`
* `Papers.arxiv_2101_11475.flatPlateTriLeft`, `Papers.arxiv_2101_11475.flatPlateTriRight`,
  `Papers.arxiv_2101_11475.flatPlateAffineVel`, `Papers.arxiv_2101_11475.flatPlateQuadVel`,
  `Papers.arxiv_2101_11475.flatPlateTriLeft_fdOne_ne_exact`,
  `Papers.arxiv_2101_11475.flatPlateTriLeft_all_exact_methods`,
  `Papers.arxiv_2101_11475.flatPlate_fdTwo_skinFriction_jump_ne_zero`,
  `Papers.arxiv_2101_11475.flatPlate_fdThree_skinFriction_jump_eq_zero`

## Source correspondence

* Hiroaki Nishikawa, *Improved Wall-Normal Derivative Formulae for Anisotropic Adaptive
  Simplex-Element Grids*, `arXiv:2101.11475v1`:
  - Section 4.1 (``), Eqs. (4.1)–(4.2) and lines 434–448: Blasius
    normalized wall-normal coordinate `blasiusEta`, local Reynolds number `localReynolds`,
    freestream Reynolds number per unit length `reynoldsPerUnitLength`, parabolic FD-III
    step-length schedule `fdThreeBlasiusHeight`, parabolic scaling `fdThreeBlasiusHeight_sq`, and
    similarity invariance `blasiusEta_fdThreeBlasiusHeight`.
  - Section 4.1 (``), Eq. (4.3) and lines 449–453: global constant
    step-length corresponding to `x_j = 1.0` (`fdThreePrintedConstHeight`,
    `fdThreeConstHeightAtOne`, `fdThreeBlasiusHeight_one`).
  - Section 4.1 (``), Eq. (4.4), lines 458–494, and Figure 4
    (``, lines 548–550): flat-plate skin-friction coefficient
    `C_{fx}` (`skinFrictionFromStress`, `skinFrictionLsq`, `skinFrictionFd`), omission of `∂v/∂x`
    on the impermeable no-slip plate (`skinFrictionLsq_eq_skinFrictionFd_of_vanish_on_wall`), and
    comparison of FD-I, FD-II, FD-III, nodal LSQ, F-ANG, and C-ANG on adaptive flat-plate
    triangular grids in `x ∈ [0, 2]`.

## Formalization Notes

* **Section 4.1, Eq. (4.3) (line 451 of `nishikawa_wall_normal_derivative_formulas.tex`,
  `arXiv:2101.11475v1`)**: After introducing $\overline{h} = \eta \sqrt{x_j / Re_\infty}$ in
  Eq. (4.2), lines 450–453 state that fixing the estimated distance with $\eta = 0.5$ at
  $x_j = 1.0$ everywhere yields $\overline{h} = \eta \sqrt{Re_\infty}$. Substituting $x_j = 1$
  into $\eta \sqrt{x_j / Re_\infty}$ instead gives $\overline{h} = \eta / \sqrt{Re_\infty}$
  (`fdThreeBlasiusHeight_one`). For $\eta \neq 0$ and $Re_\infty > 0$, this statement discrepancy
  vanishes if and only if $Re_\infty = 1$ (`fdThreeBlasiusHeight_one_eq_printed_iff`); at the
  benchmark parameters $\eta = 0.5$, $Re_\infty = 10^6$, $x_j = 1 \in [0, 2]$, the two expressions
  evaluate to $1 / 2000$ and $500$ respectively (`fdThreeBlasiusHeight_benchmark_ne_printed`).
* **Section 4.1, Eq. (4.4) (lines 466–469, `arXiv:2101.11475v1`)**: The intermediate viscous stress
  row writes $\tau_{xx} = \mu (\frac{2}{3} u_x - \frac{1}{3} v_y)$ rather than the Stokes
  compressible normal stress $\tau_{xx} = \mu (\frac{4}{3} u_x - \frac{2}{3} v_y)$. Because the
  horizontal flat-plate normal is $\hat{\mathbf{n}} = (0, 1)$, the $\tau_{xx}$ component is
  multiplied by $0$, so both conventions evaluate to the same wall skin-friction formula
  $\mu (u_y + v_x) (2 / M_\infty^2)$ (`skinFrictionFromStress_printed_flatPlate`,
  `skinFrictionFromStress_stokes_flatPlate`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_11475

open scoped RealInnerProductSpace

/-! ### 1. Blasius Similarity Coordinate and Parabolic FD-III Step-Length Schedule -/

section BlasiusSimilarity

/-- Freestream Reynolds number per unit length `ρ_inf * U_inf / μ_inf` defined from freestream
density `ρ_inf`, flow speed `U_inf`, and dynamic viscosity `μ_inf`. -/
def reynoldsPerUnitLength (ρ_inf U_inf μ_inf : ℝ) : ℝ :=
  ρ_inf * U_inf / μ_inf

theorem reynoldsPerUnitLength_def (ρ_inf U_inf μ_inf : ℝ) :
    reynoldsPerUnitLength ρ_inf U_inf μ_inf = ρ_inf * U_inf / μ_inf :=
  rfl

/-- Strict positivity of `reynoldsPerUnitLength` for positive freestream density, speed, and
viscosity. -/
theorem reynoldsPerUnitLength_pos {ρ_inf U_inf μ_inf : ℝ}
    (hρ : 0 < ρ_inf) (hU : 0 < U_inf) (hμ : 0 < μ_inf) :
    0 < reynoldsPerUnitLength ρ_inf U_inf μ_inf := by
  rw [reynoldsPerUnitLength_def]
  positivity

theorem reynoldsPerUnitLength_nonneg {ρ_inf U_inf μ_inf : ℝ}
    (hρ : 0 ≤ ρ_inf) (hU : 0 ≤ U_inf) (hμ : 0 ≤ μ_inf) :
    0 ≤ reynoldsPerUnitLength ρ_inf U_inf μ_inf := by
  rw [reynoldsPerUnitLength_def]
  positivity

theorem reynoldsPerUnitLength_ne_zero {ρ_inf U_inf μ_inf : ℝ}
    (hρ : 0 < ρ_inf) (hU : 0 < U_inf) (hμ : 0 < μ_inf) :
    reynoldsPerUnitLength ρ_inf U_inf μ_inf ≠ 0 :=
  (reynoldsPerUnitLength_pos hρ hU hμ).ne'

/-- Local streamwise Reynolds number `ρ_inf * U_inf * x / μ_inf` at distance `x` from the flat-plate
leading edge. -/
def localReynolds (ρ_inf U_inf x μ_inf : ℝ) : ℝ :=
  ρ_inf * U_inf * x / μ_inf

theorem localReynolds_def (ρ_inf U_inf x μ_inf : ℝ) :
    localReynolds ρ_inf U_inf x μ_inf = ρ_inf * U_inf * x / μ_inf :=
  rfl

@[simp, grind =]
theorem localReynolds_zero_x (ρ_inf U_inf μ_inf : ℝ) :
    localReynolds ρ_inf U_inf 0 μ_inf = 0 := by
  rw [localReynolds_def, mul_zero, zero_div]

/-- Factorization of the local Reynolds number into `reynoldsPerUnitLength` times the streamwise
distance `x`. -/
theorem localReynolds_eq_reynoldsPerUnitLength_mul (ρ_inf U_inf x μ_inf : ℝ) :
    localReynolds ρ_inf U_inf x μ_inf = reynoldsPerUnitLength ρ_inf U_inf μ_inf * x := by
  rw [localReynolds_def, reynoldsPerUnitLength_def]
  ring

/-- Strict positivity of `localReynolds` downstream of the leading edge (`0 < x`) under positive
freestream parameters. -/
theorem localReynolds_pos {ρ_inf U_inf x μ_inf : ℝ}
    (hρ : 0 < ρ_inf) (hU : 0 < U_inf) (hx : 0 < x) (hμ : 0 < μ_inf) :
    0 < localReynolds ρ_inf U_inf x μ_inf := by
  rw [localReynolds_eq_reynoldsPerUnitLength_mul]
  exact mul_pos (reynoldsPerUnitLength_pos hρ hU hμ) hx

theorem localReynolds_ne_zero {ρ_inf U_inf x μ_inf : ℝ}
    (hρ : 0 < ρ_inf) (hU : 0 < U_inf) (hx : 0 < x) (hμ : 0 < μ_inf) :
    localReynolds ρ_inf U_inf x μ_inf ≠ 0 :=
  (localReynolds_pos hρ hU hx hμ).ne'

/-- Normalized wall-normal Blasius boundary-layer similarity coordinate `(y / x) * √Re_x`. -/
noncomputable def blasiusEta (y x Re_x : ℝ) : ℝ :=
  (y / x) * Real.sqrt Re_x

theorem blasiusEta_def (y x Re_x : ℝ) :
    blasiusEta y x Re_x = (y / x) * Real.sqrt Re_x :=
  rfl

@[simp, grind =]
theorem blasiusEta_zero_y (x Re_x : ℝ) :
    blasiusEta 0 x Re_x = 0 := by
  rw [blasiusEta_def, zero_div, zero_mul]

theorem blasiusEta_add_y (y₁ y₂ x Re_x : ℝ) :
    blasiusEta (y₁ + y₂) x Re_x = blasiusEta y₁ x Re_x + blasiusEta y₂ x Re_x := by
  rw [blasiusEta_def, blasiusEta_def, blasiusEta_def]
  ring

theorem blasiusEta_smul_y (c y x Re_x : ℝ) :
    blasiusEta (c * y) x Re_x = c * blasiusEta y x Re_x := by
  rw [blasiusEta_def, blasiusEta_def]
  ring

theorem blasiusEta_pos {y x Re_x : ℝ} (hy : 0 < y) (hx : 0 < x) (hRe : 0 < Re_x) :
    0 < blasiusEta y x Re_x := by
  rw [blasiusEta_def]
  exact mul_pos (div_pos hy hx) (Real.sqrt_pos.mpr hRe)

/-- Streamwise simplification of `blasiusEta`: when `Re_x = Re_inf * x` with `0 < x` and
`0 ≤ Re_inf`, `(y / x) * √(Re_inf * x)` simplifies to `y * √(Re_inf / x)`. -/
theorem blasiusEta_eq_mul_sqrt_div (y : ℝ) {x Re_inf : ℝ} (hx : 0 < x) (hRe : 0 ≤ Re_inf) :
    blasiusEta y x (Re_inf * x) = y * Real.sqrt (Re_inf / x) := by
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hx_eq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  rw [blasiusEta_def, Real.sqrt_mul hRe x, Real.sqrt_div hRe x]
  calc
    (y / x) * (Real.sqrt Re_inf * Real.sqrt x)
        = (y / (Real.sqrt x * Real.sqrt x)) * (Real.sqrt Re_inf * Real.sqrt x) := by rw [hx_eq]
    _ = y * (Real.sqrt Re_inf / Real.sqrt x) := by field_simp [hsqx.ne']

/-- Streamwise simplification of `blasiusEta` evaluated at `localReynolds ρ_inf U_inf x μ_inf`. -/
theorem blasiusEta_localReynolds (y : ℝ) {ρ_inf U_inf x μ_inf : ℝ}
    (hρ : 0 ≤ ρ_inf) (hU : 0 ≤ U_inf) (hx : 0 < x) (hμ : 0 ≤ μ_inf) :
    blasiusEta y x (localReynolds ρ_inf U_inf x μ_inf) =
      y * Real.sqrt (reynoldsPerUnitLength ρ_inf U_inf μ_inf / x) := by
  rw [localReynolds_eq_reynoldsPerUnitLength_mul,
    blasiusEta_eq_mul_sqrt_div y hx (reynoldsPerUnitLength_nonneg hρ hU hμ)]

/-- Parabolic physical step-length schedule `h_bar = η * √(x_j / Re_inf)` translating a fixed
Blasius similarity height `η` into the wall-normal physical coordinate at boundary face centroid
streamwise coordinate `x_j`. -/
noncomputable def fdThreeBlasiusHeight (η x_j Re_inf : ℝ) : ℝ :=
  η * Real.sqrt (x_j / Re_inf)

theorem fdThreeBlasiusHeight_def (η x_j Re_inf : ℝ) :
    fdThreeBlasiusHeight η x_j Re_inf = η * Real.sqrt (x_j / Re_inf) :=
  rfl

@[simp, grind =]
theorem fdThreeBlasiusHeight_zero_eta (x_j Re_inf : ℝ) :
    fdThreeBlasiusHeight 0 x_j Re_inf = 0 := by
  rw [fdThreeBlasiusHeight_def, zero_mul]

@[simp, grind =]
theorem fdThreeBlasiusHeight_zero_x (η Re_inf : ℝ) :
    fdThreeBlasiusHeight η 0 Re_inf = 0 := by
  rw [fdThreeBlasiusHeight_def, zero_div, Real.sqrt_zero, mul_zero]

/-- Strict positivity of `fdThreeBlasiusHeight` at any boundary face centroid downstream of the
leading edge (`0 < x_j`) for `0 < η` and `0 < Re_inf`. -/
theorem fdThreeBlasiusHeight_pos {η x_j Re_inf : ℝ}
    (hη : 0 < η) (hx : 0 < x_j) (hRe : 0 < Re_inf) :
    0 < fdThreeBlasiusHeight η x_j Re_inf := by
  rw [fdThreeBlasiusHeight_def]
  exact mul_pos hη (Real.sqrt_pos.mpr (div_pos hx hRe))

/-- Nonvanishing of `fdThreeBlasiusHeight` for `0 < η`, `0 < x_j`, and `0 < Re_inf`, ensuring that
Finite-Difference III never divides by zero at boundary face centroids downstream of the leading
edge. -/
theorem fdThreeBlasiusHeight_ne_zero {η x_j Re_inf : ℝ}
    (hη : 0 < η) (hx : 0 < x_j) (hRe : 0 < Re_inf) :
    fdThreeBlasiusHeight η x_j Re_inf ≠ 0 :=
  (fdThreeBlasiusHeight_pos hη hx hRe).ne'

theorem fdThreeBlasiusHeight_nonneg {η x_j Re_inf : ℝ} (hη : 0 ≤ η) :
    0 ≤ fdThreeBlasiusHeight η x_j Re_inf := by
  rw [fdThreeBlasiusHeight_def]
  exact mul_nonneg hη (Real.sqrt_nonneg _)

/-- Parabolic physical-coordinate scaling of `fdThreeBlasiusHeight`: for `0 ≤ x_j` and
`0 ≤ Re_inf`, the squared step-length `(fdThreeBlasiusHeight η x_j Re_inf)²` varies linearly with
the streamwise coordinate `x_j` with slope `η² / Re_inf`. -/
theorem fdThreeBlasiusHeight_sq (η : ℝ) {x_j Re_inf : ℝ} (hx : 0 ≤ x_j) (hRe : 0 ≤ Re_inf) :
    (fdThreeBlasiusHeight η x_j Re_inf) ^ 2 = (η ^ 2 / Re_inf) * x_j := by
  rw [fdThreeBlasiusHeight_def, mul_pow, Real.sq_sqrt (div_nonneg hx hRe)]
  ring

/-- Strict streamwise growth of `fdThreeBlasiusHeight` along the flat plate (`0 ≤ x₁ < x₂`) for
`0 < η` and `0 < Re_inf`. -/
theorem fdThreeBlasiusHeight_strictMono_x {η Re_inf x₁ x₂ : ℝ}
    (hη : 0 < η) (hRe : 0 < Re_inf) (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂) :
    fdThreeBlasiusHeight η x₁ Re_inf < fdThreeBlasiusHeight η x₂ Re_inf := by
  rw [fdThreeBlasiusHeight_def, fdThreeBlasiusHeight_def]
  refine mul_lt_mul_of_pos_left ?_ hη
  exact Real.sqrt_lt_sqrt (div_nonneg hx₁ hRe.le) ((div_lt_div_iff_of_pos_right hRe).mpr hx)

/-- Exact similarity-coordinate invariance of `fdThreeBlasiusHeight`: although
`fdThreeBlasiusHeight η x_j Re_inf` varies parabolically in physical coordinates along `x_j > 0`,
its Blasius similarity coordinate `blasiusEta` equals the constant `η` everywhere along the plate.
-/
theorem blasiusEta_fdThreeBlasiusHeight (η : ℝ) {x_j Re_inf : ℝ}
    (hx : 0 < x_j) (hRe : 0 < Re_inf) :
    blasiusEta (fdThreeBlasiusHeight η x_j Re_inf) x_j (Re_inf * x_j) = η := by
  have hsqx : Real.sqrt x_j ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsqR : Real.sqrt Re_inf ≠ 0 := (Real.sqrt_pos.mpr hRe).ne'
  rw [blasiusEta_eq_mul_sqrt_div _ hx hRe.le, fdThreeBlasiusHeight_def,
    Real.sqrt_div hx.le, Real.sqrt_div hRe.le]
  field_simp [hsqx, hsqR]

/-- Similarity-coordinate invariance of `fdThreeBlasiusHeight` expressed directly in terms of
`reynoldsPerUnitLength` and `localReynolds` for positive freestream parameters. -/
theorem blasiusEta_fdThreeBlasiusHeight_localReynolds (η : ℝ) {ρ_inf U_inf x_j μ_inf : ℝ}
    (hρ : 0 < ρ_inf) (hU : 0 < U_inf) (hx : 0 < x_j) (hμ : 0 < μ_inf) :
    blasiusEta (fdThreeBlasiusHeight η x_j (reynoldsPerUnitLength ρ_inf U_inf μ_inf))
        x_j (localReynolds ρ_inf U_inf x_j μ_inf) = η := by
  rw [localReynolds_eq_reynoldsPerUnitLength_mul,
    blasiusEta_fdThreeBlasiusHeight η hx (reynoldsPerUnitLength_pos hρ hU hμ)]

/-- Inversion equivalence between `blasiusEta` and `fdThreeBlasiusHeight` for `0 < x_j` and
`0 < Re_inf`: a physical height `y` sits at normalized Blasius coordinate `η` if and only if
`y = fdThreeBlasiusHeight η x_j Re_inf`. -/
theorem blasiusEta_eq_iff_eq_fdThreeBlasiusHeight {y η x_j Re_inf : ℝ}
    (hx : 0 < x_j) (hRe : 0 < Re_inf) :
    blasiusEta y x_j (Re_inf * x_j) = η ↔ y = fdThreeBlasiusHeight η x_j Re_inf := by
  constructor
  · intro h
    have hsqx : Real.sqrt x_j ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hsqR : Real.sqrt Re_inf ≠ 0 := (Real.sqrt_pos.mpr hRe).ne'
    rw [blasiusEta_eq_mul_sqrt_div y hx hRe.le, Real.sqrt_div hRe.le] at h
    rw [fdThreeBlasiusHeight_def, Real.sqrt_div hx.le]
    have hy : y * Real.sqrt Re_inf = η * Real.sqrt x_j := by
      field_simp [hsqx] at h
      linarith
    exact (eq_div_iff hsqR).mpr (by linarith) |>.trans (mul_div_assoc η _ _)
  · rintro rfl
    exact blasiusEta_fdThreeBlasiusHeight η hx hRe

/-- Linear exactness of Finite-Difference III with the parabolic Blasius step-length schedule
`fdThreeBlasiusHeight η x_coord Re_inf` (`0 < η`, `0 < x_coord`, `0 < Re_inf`) on any continuous
affine scalar field `u : E →ᴬ[ℝ] ℝ`. -/
theorem fdThreeWallNormalDeriv_blasiusHeight_continuousAffineMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E →ᴬ[ℝ] ℝ) (x_c x_j : E) {n_hat_j : E} (hn : ‖n_hat_j‖ = 1)
    {η x_coord Re_inf : ℝ} (hη : 0 < η) (hx : 0 < x_coord) (hRe : 0 < Re_inf) :
    fdThreeWallNormalDeriv (u x_c) (u x_j) (gradient u x_c) x_c x_j n_hat_j
        (fdThreeBlasiusHeight η x_coord Re_inf) =
      fderiv ℝ u x_j n_hat_j :=
  fdThreeWallNormalDeriv_continuousAffineMap u x_c x_j hn (fdThreeBlasiusHeight_ne_zero hη hx hRe)

/-- Simplex linear exactness of Finite-Difference III with the parabolic Blasius step-length
schedule `fdThreeBlasiusHeight η x_j Re_inf` (`0 < η`, `0 < x_j`, `0 < Re_inf`) across any boundary
facet `i` of a `d`-simplex `s` (`d ≥ 1`). -/
theorem simplexFdThreeWallNormalDeriv_blasiusHeight_continuousAffineMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u : E →ᴬ[ℝ] ℝ)
    {η x_j Re_inf : ℝ} (hη : 0 < η) (hx : 0 < x_j) (hRe : 0 < Re_inf) :
    simplexFdThreeWallNormalDeriv s i (u s.centroid) (u (s.faceOppositeCentroid i))
        (gradient u s.centroid) (fdThreeBlasiusHeight η x_j Re_inf) =
      fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i) :=
  simplexFdThreeWallNormalDeriv_continuousAffineMap s i u (fdThreeBlasiusHeight_ne_zero hη hx hRe)

end BlasiusSimilarity

/-! ### 2. Global Constant Step-Length at `x_j = 1.0`: Statement Discrepancy & Repaired Formula -/

section GlobalConstantStepLength

/-- Global constant step-length formula `η * √Re_inf` as printed in the source text when describing
the specialization of `fdThreeBlasiusHeight` to `x_j = 1.0`. -/
noncomputable def fdThreePrintedConstHeight (η Re_inf : ℝ) : ℝ :=
  η * Real.sqrt Re_inf

theorem fdThreePrintedConstHeight_def (η Re_inf : ℝ) :
    fdThreePrintedConstHeight η Re_inf = η * Real.sqrt Re_inf :=
  rfl

theorem fdThreePrintedConstHeight_pos {η Re_inf : ℝ} (hη : 0 < η) (hRe : 0 < Re_inf) :
    0 < fdThreePrintedConstHeight η Re_inf := by
  rw [fdThreePrintedConstHeight_def]
  exact mul_pos hη (Real.sqrt_pos.mpr hRe)

/-- Repaired global constant step-length `η / √Re_inf` obtained by evaluating `fdThreeBlasiusHeight`
at the reference station `x_j = 1`. -/
noncomputable def fdThreeConstHeightAtOne (η Re_inf : ℝ) : ℝ :=
  η / Real.sqrt Re_inf

theorem fdThreeConstHeightAtOne_def (η Re_inf : ℝ) :
    fdThreeConstHeightAtOne η Re_inf = η / Real.sqrt Re_inf :=
  rfl

/-- Strict positivity of the repaired constant step-length `fdThreeConstHeightAtOne η Re_inf` for
`0 < η` and `0 < Re_inf`. -/
theorem fdThreeConstHeightAtOne_pos {η Re_inf : ℝ} (hη : 0 < η) (hRe : 0 < Re_inf) :
    0 < fdThreeConstHeightAtOne η Re_inf := by
  rw [fdThreeConstHeightAtOne_def]
  exact div_pos hη (Real.sqrt_pos.mpr hRe)

theorem fdThreeConstHeightAtOne_ne_zero {η Re_inf : ℝ} (hη : 0 < η) (hRe : 0 < Re_inf) :
    fdThreeConstHeightAtOne η Re_inf ≠ 0 :=
  (fdThreeConstHeightAtOne_pos hη hRe).ne'

/-- Sharp repaired identity at `x_j = 1`: evaluating `fdThreeBlasiusHeight η 1 Re_inf` yields
`fdThreeConstHeightAtOne η Re_inf = η / √Re_inf`. -/
theorem fdThreeBlasiusHeight_one (η Re_inf : ℝ) :
    fdThreeBlasiusHeight η 1 Re_inf = fdThreeConstHeightAtOne η Re_inf := by
  rw [fdThreeBlasiusHeight_def, fdThreeConstHeightAtOne_def, one_div, Real.sqrt_inv,
    div_eq_mul_inv]

/-- At the reference station `x = 1` (`0 < Re_inf`), `fdThreeConstHeightAtOne η Re_inf` recovers the
target Blasius coordinate `η`. -/
theorem blasiusEta_fdThreeConstHeightAtOne (η : ℝ) {Re_inf : ℝ} (hRe : 0 < Re_inf) :
    blasiusEta (fdThreeConstHeightAtOne η Re_inf) 1 Re_inf = η := by
  simpa [mul_one, fdThreeBlasiusHeight_one] using
    blasiusEta_fdThreeBlasiusHeight η zero_lt_one hRe

/-- For `η ≠ 0` and `0 < Re_inf`, the printed constant `fdThreePrintedConstHeight` exceeds the
repaired `x_j = 1` step-length `fdThreeConstHeightAtOne` by the exact factor `Re_inf`. -/
theorem fdThreePrintedConstHeight_div_fdThreeConstHeightAtOne {η Re_inf : ℝ}
    (hη : η ≠ 0) (hRe : 0 < Re_inf) :
    fdThreePrintedConstHeight η Re_inf / fdThreeConstHeightAtOne η Re_inf = Re_inf := by
  have hsq : Real.sqrt Re_inf ≠ 0 := (Real.sqrt_pos.mpr hRe).ne'
  rw [fdThreePrintedConstHeight_def, fdThreeConstHeightAtOne_def]
  calc
    (η * Real.sqrt Re_inf) / (η / Real.sqrt Re_inf)
        = Real.sqrt Re_inf * Real.sqrt Re_inf := by field_simp [hη, hsq]
    _ = Re_inf := Real.mul_self_sqrt hRe.le

/-- Exact coincidence criterion between `fdThreeBlasiusHeight η 1 Re_inf` and
`fdThreePrintedConstHeight η Re_inf`: for `η ≠ 0` and `0 < Re_inf`, the `x_j = 1` Blasius step
equals the printed expression `η * √Re_inf` if and only if `Re_inf = 1`. -/
theorem fdThreeBlasiusHeight_one_eq_printed_iff {η Re_inf : ℝ}
    (hη : η ≠ 0) (hRe : 0 < Re_inf) :
    fdThreeBlasiusHeight η 1 Re_inf = fdThreePrintedConstHeight η Re_inf ↔ Re_inf = 1 := by
  rw [fdThreeBlasiusHeight_one, fdThreeConstHeightAtOne_def, fdThreePrintedConstHeight_def]
  have hsq : Real.sqrt Re_inf ≠ 0 := (Real.sqrt_pos.mpr hRe).ne'
  constructor
  · intro h
    have hmul : η = η * (Real.sqrt Re_inf * Real.sqrt Re_inf) := by
      have h1 := (div_eq_iff hsq).mp h
      linarith
    rw [Real.mul_self_sqrt hRe.le] at hmul
    exact mul_left_cancel₀ hη (by linarith)
  · rintro rfl
    simp

/-- For `0 < η` and high-Reynolds-number regimes `1 < Re_inf`, the true `x_j = 1` step-length is
strictly smaller than the printed formula `fdThreePrintedConstHeight`. -/
theorem fdThreeConstHeightAtOne_lt_printed_of_one_lt {η Re_inf : ℝ}
    (hη : 0 < η) (hRe : 1 < Re_inf) :
    fdThreeConstHeightAtOne η Re_inf < fdThreePrintedConstHeight η Re_inf := by
  have hsq_gt : 1 < Real.sqrt Re_inf := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hRe
  have hsq_pos : 0 < Real.sqrt Re_inf := zero_lt_one.trans hsq_gt
  rw [fdThreeConstHeightAtOne_def, fdThreePrintedConstHeight_def, div_lt_iff₀ hsq_pos]
  have hsq_mul : 1 < Real.sqrt Re_inf * Real.sqrt Re_inf := by nlinarith
  nlinarith

private lemma sqrt_ten_pow_six : Real.sqrt (10 ^ 6 : ℝ) = 1000 := by
  have hsq : (10 ^ 6 : ℝ) = (1000 : ℝ) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]

/-- Benchmark evaluation of `fdThreeBlasiusHeight` at `η = 1 / 2`, `x_j = 1 ∈ [0, 2]`, and
`Re_inf = 10 ^ 6`, yielding `(2000)⁻¹ = 5 × 10⁻⁴`. -/
theorem fdThreeBlasiusHeight_benchmark :
    fdThreeBlasiusHeight (1 / 2) 1 (10 ^ 6 : ℝ) = (2000 : ℝ)⁻¹ := by
  rw [fdThreeBlasiusHeight_one, fdThreeConstHeightAtOne_def, sqrt_ten_pow_six]
  norm_num

/-- Benchmark evaluation of `fdThreeConstHeightAtOne` at `η = 1 / 2` and `Re_inf = 10 ^ 6`. -/
theorem fdThreeConstHeightAtOne_benchmark :
    fdThreeConstHeightAtOne (1 / 2) (10 ^ 6 : ℝ) = (2000 : ℝ)⁻¹ := by
  rw [← fdThreeBlasiusHeight_one, fdThreeBlasiusHeight_benchmark]

/-- Benchmark evaluation of the printed formula `fdThreePrintedConstHeight` at `η = 1 / 2` and
`Re_inf = 10 ^ 6`, yielding `500`. -/
theorem fdThreePrintedConstHeight_benchmark :
    fdThreePrintedConstHeight (1 / 2) (10 ^ 6 : ℝ) = 500 := by
  rw [fdThreePrintedConstHeight_def, sqrt_ten_pow_six]
  norm_num

/-- Concrete benchmark counterexample under all standing flat-plate assumptions (`η = 1 / 2 > 0`,
`Re_inf = 10 ^ 6 > 0`, `x_j = 1 ∈ [0, 2]`): `fdThreeBlasiusHeight (1 / 2) 1 (10 ^ 6)` (`= 1 / 2000`)
differs from `fdThreePrintedConstHeight (1 / 2) (10 ^ 6)` (`= 500`). -/
theorem fdThreeBlasiusHeight_benchmark_ne_printed :
    fdThreeBlasiusHeight (1 / 2) 1 (10 ^ 6 : ℝ) ≠
      fdThreePrintedConstHeight (1 / 2) (10 ^ 6 : ℝ) := by
  rw [fdThreeBlasiusHeight_benchmark, fdThreePrintedConstHeight_benchmark]
  norm_num

/-- Linear exactness of Finite-Difference III with the repaired global constant step-length
`fdThreeConstHeightAtOne η Re_inf` (`0 < η`, `0 < Re_inf`) on any `d`-simplex `s` (`d ≥ 1`). -/
theorem simplexFdThreeWallNormalDeriv_constHeightAtOne_continuousAffineMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u : E →ᴬ[ℝ] ℝ)
    {η Re_inf : ℝ} (hη : 0 < η) (hRe : 0 < Re_inf) :
    simplexFdThreeWallNormalDeriv s i (u s.centroid) (u (s.faceOppositeCentroid i))
        (gradient u s.centroid) (fdThreeConstHeightAtOne η Re_inf) =
      fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i) :=
  simplexFdThreeWallNormalDeriv_continuousAffineMap s i u (fdThreeConstHeightAtOne_ne_zero hη hRe)

end GlobalConstantStepLength

/-! ### 3. Two-Dimensional Flat-Plate Skin-Friction Coefficient `C_{fx}` -/

section FlatPlateSkinFriction

private lemma inner_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_fin2 (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma dist_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (p - q)), norm_sq_fin2]
  rfl

/-- Unit inward wall-normal vector `!₂[0, 1]` to the horizontal flat plate `{y = 0}` pointing into
the upper half-plane `{y > 0}`. -/
def flatPlateUnitNormal : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, 1]

theorem flatPlateUnitNormal_def : flatPlateUnitNormal = !₂[0, 1] :=
  rfl

@[simp, grind =]
theorem flatPlateUnitNormal_zero : flatPlateUnitNormal 0 = 0 :=
  rfl

@[simp, grind =]
theorem flatPlateUnitNormal_one : flatPlateUnitNormal 1 = 1 :=
  rfl

/-- Unit streamwise wall-tangent vector `!₂[1, 0]` along the horizontal flat plate `{y = 0}`. -/
def flatPlateUnitTangent : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, 0]

theorem flatPlateUnitTangent_def : flatPlateUnitTangent = !₂[1, 0] :=
  rfl

@[simp, grind =]
theorem flatPlateUnitTangent_zero : flatPlateUnitTangent 0 = 1 :=
  rfl

@[simp, grind =]
theorem flatPlateUnitTangent_one : flatPlateUnitTangent 1 = 0 :=
  rfl

/-- `flatPlateUnitNormal` has Euclidean norm `1`. -/
@[simp]
theorem norm_flatPlateUnitNormal : ‖flatPlateUnitNormal‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin2]
  norm_num

/-- `flatPlateUnitTangent` has Euclidean norm `1`. -/
@[simp]
theorem norm_flatPlateUnitTangent : ‖flatPlateUnitTangent‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin2]
  norm_num

/-- Streamwise tangent and inward normal vectors of the flat plate are orthogonal. -/
@[simp]
theorem inner_flatPlateUnitTangent_flatPlateUnitNormal :
    ⟪flatPlateUnitTangent, flatPlateUnitNormal⟫ = 0 := by
  rw [inner_fin2]
  norm_num

@[simp]
theorem inner_flatPlateUnitNormal_flatPlateUnitTangent :
    ⟪flatPlateUnitNormal, flatPlateUnitTangent⟫ = 0 := by
  rw [real_inner_comm, inner_flatPlateUnitTangent_flatPlateUnitNormal]

/-- Projecting any 2D vector `p` onto `flatPlateUnitNormal` extracts its wall-normal coordinate
`p 1`. -/
theorem inner_flatPlateUnitNormal (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, flatPlateUnitNormal⟫ = p 1 := by
  rw [inner_fin2]
  simp

/-- Projecting any 2D vector `p` onto `flatPlateUnitTangent` extracts its streamwise coordinate
`p 0`. -/
theorem inner_flatPlateUnitTangent (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, flatPlateUnitTangent⟫ = p 0 := by
  rw [inner_fin2]
  simp

/-- Streamwise viscous stress row `(τ_{xx}, τ_{xy})` with the normal-stress coefficients
`(2 / 3, -1 / 3)` printed in the source display equation. -/
def flatPlateStressRowPrinted (μ u_x v_y u_y v_x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[μ * ((2 / 3) * u_x - (1 / 3) * v_y), μ * (u_y + v_x)]

theorem flatPlateStressRowPrinted_def (μ u_x v_y u_y v_x : ℝ) :
    flatPlateStressRowPrinted μ u_x v_y u_y v_x =
      !₂[μ * ((2 / 3) * u_x - (1 / 3) * v_y), μ * (u_y + v_x)] :=
  rfl

/-- Streamwise viscous stress row `(τ_{xx}, τ_{xy})` under the standard compressible Stokes
hypothesis `τ_{xx} = 2 μ u_x - (2 / 3) μ (u_x + v_y) = μ ((4 / 3) u_x - (2 / 3) v_y)`. -/
def flatPlateStressRowStokes (μ u_x v_y u_y v_x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[μ * ((4 / 3) * u_x - (2 / 3) * v_y), μ * (u_y + v_x)]

theorem flatPlateStressRowStokes_def (μ u_x v_y u_y v_x : ℝ) :
    flatPlateStressRowStokes μ u_x v_y u_y v_x =
      !₂[μ * ((4 / 3) * u_x - (2 / 3) * v_y), μ * (u_y + v_x)] :=
  rfl

/-- Both stress-row conventions share the identical off-diagonal shear stress
`τ_{xy} = μ(u_y + v_x)` while coinciding as full 2-vectors if and only if `μ = 0` or
`2 * u_x = v_y`. -/
theorem flatPlateStressRowPrinted_eq_stokes_iff (μ u_x v_y u_y v_x : ℝ) :
    flatPlateStressRowPrinted μ u_x v_y u_y v_x =
      flatPlateStressRowStokes μ u_x v_y u_y v_x ↔ μ = 0 ∨ 2 * u_x = v_y := by
  constructor
  · intro h
    have h0 : (flatPlateStressRowPrinted μ u_x v_y u_y v_x) 0 =
        (flatPlateStressRowStokes μ u_x v_y u_y v_x) 0 := congrArg (fun w ↦ w 0) h
    simp only [flatPlateStressRowPrinted_def, flatPlateStressRowStokes_def, PiLp.toLp_apply,
      Matrix.cons_val_zero] at h0
    have hsub : μ * (2 * u_x - v_y) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with hμ | hvel
    · exact Or.inl hμ
    · exact Or.inr (by linarith)
  · intro h
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, flatPlateStressRowPrinted_def, flatPlateStressRowStokes_def,
        PiLp.toLp_apply, Matrix.cons_val_zero]
      rcases h with rfl | hvel
      · ring
      · rw [← hvel]
        ring
    · rfl

/-- Streamwise skin-friction coefficient `⟪τ, n_hat⟫ * (2 / M_inf²)` computed from a streamwise
viscous stress row `τ = (τ_{xx}, τ_{xy})`, inward wall normal `n_hat`, and freestream Mach number
`M_inf` under speed-of-sound velocity nondimensionalization. -/
def skinFrictionFromStress (τ n_hat : EuclideanSpace ℝ (Fin 2)) (M_inf : ℝ) : ℝ :=
  ⟪τ, n_hat⟫ * (2 / M_inf ^ 2)

theorem skinFrictionFromStress_def (τ n_hat : EuclideanSpace ℝ (Fin 2)) (M_inf : ℝ) :
    skinFrictionFromStress τ n_hat M_inf = ⟪τ, n_hat⟫ * (2 / M_inf ^ 2) :=
  rfl

/-- Least-squares gradient skin-friction formula `μ * (u_y + v_x) * (2 / M_inf²)` retaining both
velocity-gradient components `u_y = ∂u/∂y` and `v_x = ∂v/∂x` on the horizontal flat plate. -/
def skinFrictionLsq (μ M_inf u_y v_x : ℝ) : ℝ :=
  μ * (u_y + v_x) * (2 / M_inf ^ 2)

theorem skinFrictionLsq_def (μ M_inf u_y v_x : ℝ) :
    skinFrictionLsq μ M_inf u_y v_x = μ * (u_y + v_x) * (2 / M_inf ^ 2) :=
  rfl

/-- Finite-difference skin-friction formula `μ * dudn * (2 / M_inf²)` computed from a one-sided
wall-normal velocity derivative `dudn = ∂u/∂n` while omitting `∂v/∂x`. -/
def skinFrictionFd (μ M_inf dudn : ℝ) : ℝ :=
  μ * dudn * (2 / M_inf ^ 2)

theorem skinFrictionFd_def (μ M_inf dudn : ℝ) :
    skinFrictionFd μ M_inf dudn = μ * dudn * (2 / M_inf ^ 2) :=
  rfl

@[simp, grind =]
theorem skinFrictionLsq_zero_vx (μ M_inf u_y : ℝ) :
    skinFrictionLsq μ M_inf u_y 0 = skinFrictionFd μ M_inf u_y := by
  rw [skinFrictionLsq_def, skinFrictionFd_def, add_zero]

theorem skinFrictionFd_sub (μ M_inf d₁ d₂ : ℝ) :
    skinFrictionFd μ M_inf d₁ - skinFrictionFd μ M_inf d₂ =
      μ * (d₁ - d₂) * (2 / M_inf ^ 2) := by
  rw [skinFrictionFd_def, skinFrictionFd_def]
  ring

theorem skinFrictionFd_inj {μ M_inf : ℝ} (hμ : μ ≠ 0) (hM : M_inf ≠ 0) {d₁ d₂ : ℝ} :
    skinFrictionFd μ M_inf d₁ = skinFrictionFd μ M_inf d₂ ↔ d₁ = d₂ := by
  have hfac : (2 : ℝ) / M_inf ^ 2 ≠ 0 := div_ne_zero two_ne_zero (pow_ne_zero 2 hM)
  rw [← sub_eq_zero, skinFrictionFd_sub, mul_eq_zero, mul_eq_zero]
  simp [hμ, hfac, sub_eq_zero]

/-- Along `flatPlateUnitNormal = !₂[0, 1]`, projecting `flatPlateStressRowPrinted` annihilates the
normal-stress entry `τ_{xx}` and yields `skinFrictionLsq μ M_inf u_y v_x` identically. -/
theorem skinFrictionFromStress_printed_flatPlate (μ u_x v_y u_y v_x M_inf : ℝ) :
    skinFrictionFromStress (flatPlateStressRowPrinted μ u_x v_y u_y v_x)
        flatPlateUnitNormal M_inf =
      skinFrictionLsq μ M_inf u_y v_x := by
  rw [skinFrictionFromStress_def, inner_flatPlateUnitNormal, flatPlateStressRowPrinted_def,
    skinFrictionLsq_def]
  rfl

/-- Along `flatPlateUnitNormal = !₂[0, 1]`, projecting the compressible Stokes stress row
`flatPlateStressRowStokes` also yields `skinFrictionLsq μ M_inf u_y v_x` identically. -/
theorem skinFrictionFromStress_stokes_flatPlate (μ u_x v_y u_y v_x M_inf : ℝ) :
    skinFrictionFromStress (flatPlateStressRowStokes μ u_x v_y u_y v_x)
        flatPlateUnitNormal M_inf =
      skinFrictionLsq μ M_inf u_y v_x := by
  rw [skinFrictionFromStress_def, inner_flatPlateUnitNormal, flatPlateStressRowStokes_def,
    skinFrictionLsq_def]
  rfl

/-- Exact invariance of horizontal flat-plate skin friction with respect to the normal-stress
coefficient convention (`(2 / 3, -1 / 3)` vs `(4 / 3, -2 / 3)`). -/
theorem skinFrictionFromStress_printed_eq_stokes_flatPlate (μ u_x v_y u_y v_x M_inf : ℝ) :
    skinFrictionFromStress (flatPlateStressRowPrinted μ u_x v_y u_y v_x)
        flatPlateUnitNormal M_inf =
      skinFrictionFromStress (flatPlateStressRowStokes μ u_x v_y u_y v_x)
        flatPlateUnitNormal M_inf := by
  rw [skinFrictionFromStress_printed_flatPlate, skinFrictionFromStress_stokes_flatPlate]

private lemma wall_point_eq_smul_tangent (x : ℝ) :
    (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) = x • flatPlateUnitTangent := by
  ext i
  fin_cases i <;> simp [flatPlateUnitTangent_def]

/-- Vanishing tangential derivative along a constant-Dirichlet flat-plate segment: if
`v : EuclideanSpace ℝ (Fin 2) → ℝ` is differentiable at `!₂[x_0, 0]` for `x_0 ∈ (a, b)` and takes a
constant value `v_b` along `(a, b) × {0}`, then `fderiv ℝ v !₂[x_0, 0] flatPlateUnitTangent = 0`. -/
theorem fderiv_flatPlateUnitTangent_eq_zero_of_const_on_wall
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} {a b x_0 v_b : ℝ}
    (hv : DifferentiableAt ℝ v !₂[x_0, 0]) (ha : a < x_0) (hb : x_0 < b)
    (hwall : ∀ x ∈ Set.Ioo a b, v !₂[x, 0] = v_b) :
    fderiv ℝ v !₂[x_0, 0] flatPlateUnitTangent = 0 := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x, 0]
  have hγ_eq : γ = fun x ↦ x • flatPlateUnitTangent := funext wall_point_eq_smul_tangent
  have hγ_deriv : HasDerivAt γ flatPlateUnitTangent x_0 := by
    rw [hγ_eq]
    simpa [one_smul] using (hasDerivAt_id x_0).smul_const flatPlateUnitTangent
  have hcomp : HasDerivAt (v ∘ γ) (fderiv ℝ v !₂[x_0, 0] flatPlateUnitTangent) x_0 :=
    hv.hasFDerivAt.comp_hasDerivAt x_0 hγ_deriv
  have hev : (v ∘ γ) =ᶠ[nhds x_0] fun _ : ℝ ↦ v_b :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨ha, hb⟩) hwall
  have hzero : HasDerivAt (v ∘ γ) 0 x_0 := (hasDerivAt_const x_0 v_b).congr_of_eventuallyEq hev
  exact hcomp.unique hzero

/-- Impermeable / no-slip flat-plate theorem: if the wall-normal velocity component
`v : EuclideanSpace ℝ (Fin 2) → ℝ` is differentiable at `!₂[x_0, 0]` (`a < x_0 < b`) and vanishes
along the open flat-plate segment `(a, b) × {0}`, then its streamwise derivative `∂v/∂x` vanishes at
`!₂[x_0, 0]` (`fderiv ℝ v !₂[x_0, 0] flatPlateUnitTangent = 0`). -/
theorem fderiv_flatPlateUnitTangent_eq_zero_of_vanish_on_wall
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} {a b x_0 : ℝ}
    (hv : DifferentiableAt ℝ v !₂[x_0, 0]) (ha : a < x_0) (hb : x_0 < b)
    (hwall : ∀ x ∈ Set.Ioo a b, v !₂[x, 0] = 0) :
    fderiv ℝ v !₂[x_0, 0] flatPlateUnitTangent = 0 :=
  fderiv_flatPlateUnitTangent_eq_zero_of_const_on_wall hv ha hb hwall

/-- Exact consistency of `skinFrictionLsq` and `skinFrictionFd` on an impermeable / no-slip flat
plate: whenever `v` is differentiable at `!₂[x_0, 0]` (`a < x_0 < b`) and vanishes on
`(a, b) × {0}`, omitting `∂v/∂x` in `skinFrictionFd` introduces zero analytical discrepancy
relative to `skinFrictionLsq`. -/
theorem skinFrictionLsq_eq_skinFrictionFd_of_vanish_on_wall
    (μ M_inf : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} {a b x_0 : ℝ}
    (hv : DifferentiableAt ℝ v !₂[x_0, 0]) (ha : a < x_0) (hb : x_0 < b)
    (hwall : ∀ x ∈ Set.Ioo a b, v !₂[x, 0] = 0) :
    skinFrictionLsq μ M_inf (fderiv ℝ u !₂[x_0, 0] flatPlateUnitNormal)
        (fderiv ℝ v !₂[x_0, 0] flatPlateUnitTangent) =
      skinFrictionFd μ M_inf (fderiv ℝ u !₂[x_0, 0] flatPlateUnitNormal) := by
  rw [fderiv_flatPlateUnitTangent_eq_zero_of_vanish_on_wall hv ha hb hwall, skinFrictionLsq_zero_vx]

end FlatPlateSkinFriction

/-! ### 4. Intended-Domain Non-Vacuity & End-to-End Anisotropic Simplex-Grid Comparison -/

section AnisotropicGridComparison

/-- Exact Fréchet derivative of `quadraticWallProfile` at any point `x : E` in a real inner product
space. -/
theorem hasFDerivAt_quadraticWallProfile {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u_b α β : ℝ) (x_0 n_hat x : E) :
    HasFDerivAt (quadraticWallProfile u_b α β x_0 n_hat)
      ((α + β * ⟪x - x_0, n_hat⟫) • innerSL ℝ n_hat) x := by
  have hfun : quadraticWallProfile u_b α β x_0 n_hat =
      fun y : E ↦ u_b + α * ⟪n_hat, y - x_0⟫ + (1 / 2 : ℝ) * β * ⟪n_hat, y - x_0⟫ ^ 2 := by
    ext y
    rw [quadraticWallProfile_def, real_inner_comm (y - x_0) n_hat]
  rw [hfun]
  have hlin : HasFDerivAt (fun y : E ↦ ⟪n_hat, y - x_0⟫) (innerSL ℝ n_hat) x :=
    ((innerSL ℝ n_hat).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x_0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h1 : HasFDerivAt (fun y : E ↦ u_b + α * ⟪n_hat, y - x_0⟫)
      (α • innerSL ℝ n_hat) x :=
    (hlin.const_mul α).const_add u_b
  have hpow := hlin.pow 2
  have h2 : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * β * ⟪n_hat, y - x_0⟫ ^ 2)
      ((β * ⟪x - x_0, n_hat⟫) • innerSL ℝ n_hat) x := by
    convert hpow.const_mul ((1 / 2 : ℝ) * β) using 1
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one,
      real_inner_comm n_hat (x - x_0)]
    ring
  convert h1.add h2 using 1
  rw [add_smul]

/-- Exact Riesz gradient of `quadraticWallProfile` on any Hilbert space `E`: `quadraticWallProfile`
has gradient `quadraticWallProfileGrad α β x_0 n_hat x` everywhere. -/
theorem hasGradientAt_quadraticWallProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u_b α β : ℝ) (x_0 n_hat x : E) :
    HasGradientAt (quadraticWallProfile u_b α β x_0 n_hat)
      (quadraticWallProfileGrad α β x_0 n_hat x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, quadraticWallProfileGrad_def, map_smul]
  exact hasFDerivAt_quadraticWallProfile u_b α β x_0 n_hat x

theorem gradient_quadraticWallProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u_b α β : ℝ) (x_0 n_hat x : E) :
    gradient (quadraticWallProfile u_b α β x_0 n_hat) x =
      quadraticWallProfileGrad α β x_0 n_hat x :=
  (hasGradientAt_quadraticWallProfile u_b α β x_0 n_hat x).gradient

/-- At any boundary point `x_j` on the wall hyperplane `⟪x_j - x_0, n_hat⟫ = 0` with unit normal
`‖n_hat‖ = 1`, the exact inward wall-normal derivative of `quadraticWallProfile u_b α β x_0 n_hat`
equals `α`. -/
theorem fderiv_quadraticWallProfile_at_wall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u_b α β : ℝ) {x_0 x_j n_hat : E}
    (hn : ‖n_hat‖ = 1) (hxj : ⟪x_j - x_0, n_hat⟫ = 0) :
    fderiv ℝ (quadraticWallProfile u_b α β x_0 n_hat) x_j n_hat = α := by
  rw [(hasFDerivAt_quadraticWallProfile u_b α β x_0 n_hat x_j).fderiv, hxj, mul_zero, add_zero,
    smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hn, one_pow,
    smul_eq_mul, mul_one]

/-- Exact cell-to-cell jump factorization of `fdThreeQuadraticFormula`: across two boundary cells
with normal step-lengths `h₁` and `h₂`, the jump of common-step FD-III equals the linear FD-II jump
`(1 / 2) * β * (h₁ - h₂)` times the mean-offset ratio `-((h₁ - h_bar) + (h₂ - h_bar)) / h_bar`. -/
theorem fdThreeQuadraticFormula_sub (α β h_bar h₁ h₂ : ℝ) :
    fdThreeQuadraticFormula α β h_bar h₁ - fdThreeQuadraticFormula α β h_bar h₂ =
      -(β / (2 * h_bar)) * (h₁ - h₂) * ((h₁ - h_bar) + (h₂ - h_bar)) := by
  rw [fdThreeQuadraticFormula_def, fdThreeQuadraticFormula_def]
  ring

/-- General strict noise-suppression theorem for common-step FD-III vs FD-II across arbitrary
asymmetric cell-height pairs `h₁ ≠ h₂`: whenever `β ≠ 0`, `0 < h_bar`, and
`|(h₁ - h_bar) + (h₂ - h_bar)| < h_bar` (in particular whenever both `h₁, h₂` lie within `±50%` of
`h_bar`), the FD-III derivative jump is strictly smaller in magnitude than the FD-II jump
`|(1 / 2) * β * (h₁ - h₂)|`. -/
theorem abs_fdThreeQuadraticFormula_jump_lt_fdTwo_jump (α : ℝ) {β h_bar h₁ h₂ : ℝ}
    (hβ : β ≠ 0) (hh : 0 < h_bar) (hne : h₁ ≠ h₂)
    (hoff : |(h₁ - h_bar) + (h₂ - h_bar)| < h_bar) :
    |fdThreeQuadraticFormula α β h_bar h₁ - fdThreeQuadraticFormula α β h_bar h₂| <
      |(1 / 2 : ℝ) * β * (h₁ - h₂)| := by
  have hfd2_pos : 0 < |(1 / 2 : ℝ) * β * (h₁ - h₂)| :=
    abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (sub_ne_zero.mpr hne))
  have hsub_eq : fdThreeQuadraticFormula α β h_bar h₁ - fdThreeQuadraticFormula α β h_bar h₂ =
      -(((1 / 2 : ℝ) * β * (h₁ - h₂)) * (((h₁ - h_bar) + (h₂ - h_bar)) / h_bar)) := by
    rw [fdThreeQuadraticFormula_sub]
    field_simp [hh.ne']
  rw [hsub_eq, abs_neg, abs_mul, abs_div, abs_of_pos hh]
  exact mul_lt_of_lt_one_right hfd2_pos ((div_lt_one hh).mpr hoff)

/-! #### General Horizontal Flat-Plate Boundary Triangle Geometry -/

private lemma affineIndependent_flatPlate_pts {x₀ h x₁ x₂ : ℝ} (hh : 0 < h) (hx : x₁ ≠ x₂) :
    AffineIndependent ℝ (![!₂[x₀, h], !₂[x₁, 0], !₂[x₂, 0]] :
      Fin 3 → EuclideanSpace ℝ (Fin 2)) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (2 : Fin 3), Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : ∑ j : {x : Fin 3 // x ≠ 2},
      c j • ((![!₂[x₀, h], !₂[x₁, 0], !₂[x₂, 0]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) j -
        !₂[x₂, 0]) =
      c ⟨0, by decide⟩ • (!₂[x₀, h] - !₂[x₂, 0]) +
        c ⟨1, by decide⟩ • (!₂[x₁, 0] - !₂[x₂, 0]) := by
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 2}) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    rfl
  change (∑ j : {x : Fin 3 // x ≠ 2},
      c j • ((![!₂[x₀, h], !₂[x₁, 0], !₂[x₂, 0]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) j -
        !₂[x₂, 0])) = 0 at hc
  rw [hsum] at hc
  have hc1 : c ⟨0, by decide⟩ * h = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simpa using this
  have hc0_zero : c ⟨0, by decide⟩ = 0 := (mul_eq_zero.mp hc1).resolve_right hh.ne'
  have hc0 : c ⟨1, by decide⟩ * (x₁ - x₂) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    simp only [hc0_zero, zero_smul, zero_add] at this
    simpa using this
  have hc1_zero : c ⟨1, by decide⟩ = 0 :=
    (mul_eq_zero.mp hc0).resolve_right (sub_ne_zero.mpr hx)
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact hc0_zero
  · exact hc1_zero
  · exact absurd rfl hi

/-- Canonical non-degenerate 2D boundary triangle `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`
with interior vertex `0 = !₂[x₀, h]` (`h > 0`) above two distinct flat-plate boundary nodes
`1 = !₂[x₁, 0]` and `2 = !₂[x₂, 0]` (`x₁ ≠ x₂`). -/
def mkFlatPlateTriangle (x₀ h x₁ x₂ : ℝ) (hh : 0 < h) (hx : x₁ ≠ x₂) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[x₀, h], !₂[x₁, 0], !₂[x₂, 0]], by exact affineIndependent_flatPlate_pts hh hx⟩

theorem mkFlatPlateTriangle_points_zero (x₀ h x₁ x₂ : ℝ) (hh : 0 < h) (hx : x₁ ≠ x₂) :
    (mkFlatPlateTriangle x₀ h x₁ x₂ hh hx).points 0 = !₂[x₀, h] :=
  rfl

theorem mkFlatPlateTriangle_points_one (x₀ h x₁ x₂ : ℝ) (hh : 0 < h) (hx : x₁ ≠ x₂) :
    (mkFlatPlateTriangle x₀ h x₁ x₂ hh hx).points 1 = !₂[x₁, 0] :=
  rfl

theorem mkFlatPlateTriangle_points_two (x₀ h x₁ x₂ : ℝ) (hh : 0 < h) (hx : x₁ ≠ x₂) :
    (mkFlatPlateTriangle x₀ h x₁ x₂ hh hx).points 2 = !₂[x₂, 0] :=
  rfl

/-- Geometric centroid `!₂[(x₀ + x₁ + x₂) / 3, h / 3]` of `mkFlatPlateTriangle`. -/
theorem mkFlatPlateTriangle_centroid (x₀ h x₁ x₂ : ℝ) (hh : 0 < h) (hx : x₁ ≠ x₂) :
    (mkFlatPlateTriangle x₀ h x₁ x₂ hh hx).centroid = !₂[(x₀ + x₁ + x₂) / 3, h / 3] := by
  set s := mkFlatPlateTriangle x₀ h x₁ x₂ hh hx
  have hc : s.centroid = ((2 : ℝ) + 1)⁻¹ • ∑ r : Fin 3, s.points r := by
    simpa [vsub_eq_sub] using s.centroid_vsub_eq (0 : EuclideanSpace ℝ (Fin 2))
  rw [hc, Fin.sum_univ_three]
  ext i
  fin_cases i <;>
    · simp [s, mkFlatPlateTriangle_points_zero, mkFlatPlateTriangle_points_one,
        mkFlatPlateTriangle_points_two]
      ring

/-- Boundary-edge midpoint `!₂[(x₁ + x₂) / 2, 0]` opposite interior vertex `0` of
`mkFlatPlateTriangle`. -/
theorem mkFlatPlateTriangle_faceOppositeCentroid_zero (x₀ h x₁ x₂ : ℝ) (hh : 0 < h)
    (hx : x₁ ≠ x₂) :
    (mkFlatPlateTriangle x₀ h x₁ x₂ hh hx).faceOppositeCentroid 0 =
      !₂[(x₁ + x₂) / 2, 0] := by
  set s := mkFlatPlateTriangle x₀ h x₁ x₂ hh hx
  have hfc := s.faceOppositeCentroid_vsub_point_eq_smul_sum_vsub 0
  have heq : s.faceOppositeCentroid 0 =
      s.points 0 + (2 : ℝ)⁻¹ • ∑ r : Fin 3, (s.points r - s.points 0) := by
    simp only [vsub_eq_sub, Nat.cast_ofNat] at hfc
    exact eq_add_of_sub_eq' hfc
  rw [heq, Fin.sum_univ_three]
  ext i
  fin_cases i <;>
    · simp [s, mkFlatPlateTriangle_points_zero, mkFlatPlateTriangle_points_one,
        mkFlatPlateTriangle_points_two]
      ring

/-- Orthogonal altitude foot `!₂[x₀, 0]` of interior vertex `0` on the boundary line `{y = 0}` for
`mkFlatPlateTriangle`. -/
theorem mkFlatPlateTriangle_altitudeFoot_zero (x₀ h x₁ x₂ : ℝ) (hh : 0 < h) (hx : x₁ ≠ x₂) :
    (mkFlatPlateTriangle x₀ h x₁ x₂ hh hx).altitudeFoot 0 = !₂[x₀, 0] := by
  set s := mkFlatPlateTriangle x₀ h x₁ x₂ hh hx
  change (s.faceOpposite 0).orthogonalProjectionSpan (s.points 0) = !₂[x₀, 0]
  rw [Affine.Simplex.orthogonalProjectionSpan,
    EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
  refine ⟨?_, ?_⟩
  · have hp1 : s.points 1 ∈ affineSpan ℝ (Set.range (s.faceOpposite 0).points) :=
      (s.points_mem_affineSpan_faceOpposite (i := 0) (j := 1)).mpr (by decide)
    have hp2 : s.points 2 ∈ affineSpan ℝ (Set.range (s.faceOpposite 0).points) :=
      (s.points_mem_affineSpan_faceOpposite (i := 0) (j := 2)).mpr (by decide)
    have hline : AffineMap.lineMap (s.points 1) (s.points 2) ((x₀ - x₁) / (x₂ - x₁)) =
        !₂[x₀, 0] := by
      have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, s, mkFlatPlateTriangle_points_one, mkFlatPlateTriangle_points_two,
          PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
        field_simp [hsub]
        ring
      · simp [s, mkFlatPlateTriangle_points_one, mkFlatPlateTriangle_points_two]
    rw [← hline]
    exact AffineMap.lineMap_mem _ hp1 hp2
  · rw [direction_affineSpan, Affine.Simplex.range_faceOpposite_points, Submodule.mem_orthogonal]
    intro w hw
    rw [vectorSpan_def] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨p, ⟨j, hj, rfl⟩, q, ⟨k, hk, rfl⟩, rfl⟩
      have hj0 : j ≠ 0 := by simpa using hj
      have hk0 : k ≠ 0 := by simpa using hk
      have hp1 : (s.points j) 1 = 0 := by
        fin_cases j
        · exact absurd rfl hj0
        · rfl
        · rfl
      have hq1 : (s.points k) 1 = 0 := by
        fin_cases k
        · exact absurd rfl hk0
        · rfl
        · rfl
      dsimp only
      rw [vsub_eq_sub, vsub_eq_sub, inner_fin2]
      simp [s, mkFlatPlateTriangle_points_zero, hp1, hq1]
    · exact inner_zero_left _
    · intro u v _ _ hu hv
      rw [inner_add_left, hu, hv, add_zero]
    · intro c u _ hu
      rw [inner_smul_left, RCLike.conj_to_real, hu, mul_zero]

/-- Altitude height `h` of `mkFlatPlateTriangle` opposite boundary facet `0`. -/
theorem mkFlatPlateTriangle_height_zero (x₀ h x₁ x₂ : ℝ) (hh : 0 < h) (hx : x₁ ≠ x₂) :
    (mkFlatPlateTriangle x₀ h x₁ x₂ hh hx).height 0 = h := by
  rw [Affine.Simplex.height, mkFlatPlateTriangle_altitudeFoot_zero,
    mkFlatPlateTriangle_points_zero, dist_fin2]
  simp [Real.sqrt_sq hh.le]

/-- Exact identification of `unitInwardNormal` on `mkFlatPlateTriangle` with
`flatPlateUnitNormal = !₂[0, 1]`. -/
theorem mkFlatPlateTriangle_unitInwardNormal_zero (x₀ h x₁ x₂ : ℝ) (hh : 0 < h) (hx : x₁ ≠ x₂) :
    unitInwardNormal (mkFlatPlateTriangle x₀ h x₁ x₂ hh hx) 0 = flatPlateUnitNormal := by
  rw [unitInwardNormal_def, mkFlatPlateTriangle_height_zero,
    mkFlatPlateTriangle_altitudeFoot_zero, mkFlatPlateTriangle_points_zero, vsub_eq_sub]
  ext i
  fin_cases i
  · simp [flatPlateUnitNormal_def]
  · simp [flatPlateUnitNormal_def, inv_mul_cancel₀ hh.ne']

/-- Exact normal step-length `h / 3` from the boundary-edge midpoint to the triangle centroid on
`mkFlatPlateTriangle`. -/
theorem mkFlatPlateTriangle_normalStepLength (x₀ h x₁ x₂ : ℝ) (hh : 0 < h) (hx : x₁ ≠ x₂) :
    normalStepLength (mkFlatPlateTriangle x₀ h x₁ x₂ hh hx).centroid
        ((mkFlatPlateTriangle x₀ h x₁ x₂ hh hx).faceOppositeCentroid 0) flatPlateUnitNormal =
      h / 3 := by
  rw [← mkFlatPlateTriangle_unitInwardNormal_zero x₀ h x₁ x₂ hh hx,
    normalStepLength_simplex_centroid, mkFlatPlateTriangle_height_zero]
  norm_num

/-! #### Concrete Adjacent Skewed Anisotropic Flat-Plate Triangles (`x ∈ [0, 2]`, `y = 0`) -/

/-- Left skewed anisotropic boundary triangle on the flat plate `{y = 0}` over `[1 / 2, 1] ⊆ [0, 2]`
with interior vertex `!₂[1, 3 / 2500]` (aspect ratio `> 400 : 1` and centroid normal height
`1 / 2500 = 4 / 10000`). -/
def flatPlateTriLeft : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkFlatPlateTriangle 1 (3 / 2500) (1 / 2) 1 (by norm_num) (by norm_num)

theorem flatPlateTriLeft_def :
    flatPlateTriLeft = mkFlatPlateTriangle 1 (3 / 2500) (1 / 2) 1 (by norm_num) (by norm_num) :=
  rfl

/-- Right skewed anisotropic boundary triangle on the flat plate `{y = 0}` over
`[1, 3 / 2] ⊆ [0, 2]` sharing boundary vertex `!₂[1, 0]` with `flatPlateTriLeft` and having interior
vertex `!₂[1, 9 / 5000]` (centroid normal height `3 / 5000 = 6 / 10000`, straddling
`fdThreeConstHeightAtOne (1 / 2) (10 ^ 6) = 5 / 10000`). -/
def flatPlateTriRight : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkFlatPlateTriangle 1 (9 / 5000) 1 (3 / 2) (by norm_num) (by norm_num)

theorem flatPlateTriRight_def :
    flatPlateTriRight = mkFlatPlateTriangle 1 (9 / 5000) 1 (3 / 2) (by norm_num) (by norm_num) :=
  rfl

/-- Shared boundary node `!₂[1, 0]` between the adjacent boundary edges of `flatPlateTriLeft` and
`flatPlateTriRight` on `{y = 0}` in `x ∈ [0, 2]`. -/
theorem flatPlateTriLeft_shared_vertex :
    flatPlateTriLeft.points 2 = flatPlateTriRight.points 1 ∧
      flatPlateTriLeft.points 2 = !₂[1, 0] :=
  ⟨rfl, rfl⟩

/-- Unit inward normal of `flatPlateTriLeft` opposite vertex `0` equals `flatPlateUnitNormal`. -/
theorem unitInwardNormal_flatPlateTriLeft :
    unitInwardNormal flatPlateTriLeft 0 = flatPlateUnitNormal :=
  mkFlatPlateTriangle_unitInwardNormal_zero _ _ _ _ _ _

/-- Unit inward normal of `flatPlateTriRight` opposite vertex `0` equals `flatPlateUnitNormal`. -/
theorem unitInwardNormal_flatPlateTriRight :
    unitInwardNormal flatPlateTriRight 0 = flatPlateUnitNormal :=
  mkFlatPlateTriangle_unitInwardNormal_zero _ _ _ _ _ _

/-- Boundary face centroid `!₂[3 / 4, 0]` of `flatPlateTriLeft` (`x_j = 3 / 4 ∈ (0, 2]`). -/
theorem flatPlateTriLeft_faceOppositeCentroid :
    flatPlateTriLeft.faceOppositeCentroid 0 = !₂[3 / 4, 0] := by
  rw [flatPlateTriLeft_def, mkFlatPlateTriangle_faceOppositeCentroid_zero]
  ext i
  fin_cases i <;> norm_num

/-- Boundary face centroid `!₂[5 / 4, 0]` of `flatPlateTriRight` (`x_j = 5 / 4 ∈ (0, 2]`). -/
theorem flatPlateTriRight_faceOppositeCentroid :
    flatPlateTriRight.faceOppositeCentroid 0 = !₂[5 / 4, 0] := by
  rw [flatPlateTriRight_def, mkFlatPlateTriangle_faceOppositeCentroid_zero]
  ext i
  fin_cases i <;> norm_num

/-- Strict tangential skewness of `flatPlateTriLeft`: its altitude foot `!₂[1, 0]` does not
coincide with its boundary face centroid `!₂[3 / 4, 0]`. -/
theorem flatPlateTriLeft_altitudeFoot_ne_faceOppositeCentroid :
    flatPlateTriLeft.altitudeFoot 0 ≠ flatPlateTriLeft.faceOppositeCentroid 0 := by
  rw [flatPlateTriLeft_def, mkFlatPlateTriangle_altitudeFoot_zero,
    mkFlatPlateTriangle_faceOppositeCentroid_zero]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  norm_num at h0

/-- Normal step-length `1 / 2500` (`= 4 / 10000`) of `flatPlateTriLeft` and `3 / 5000`
(`= 6 / 10000`) of `flatPlateTriRight`. -/
theorem flatPlateTriLeft_normalStepLength :
    normalStepLength flatPlateTriLeft.centroid (flatPlateTriLeft.faceOppositeCentroid 0)
        flatPlateUnitNormal = 1 / 2500 := by
  rw [flatPlateTriLeft_def, mkFlatPlateTriangle_normalStepLength]
  norm_num

theorem flatPlateTriRight_normalStepLength :
    normalStepLength flatPlateTriRight.centroid (flatPlateTriRight.faceOppositeCentroid 0)
        flatPlateUnitNormal = 3 / 5000 := by
  rw [flatPlateTriRight_def, mkFlatPlateTriangle_normalStepLength]
  norm_num

/-! #### Comparison of All Seven Wall-Normal Derivative Methods on `u(x, y) = 2x + 5y` -/

/-- Concrete continuous affine velocity field `u(x, y) = 2 * x + 5 * y` on
`EuclideanSpace ℝ (Fin 2)` with nonzero streamwise and wall-normal derivatives `(2, 5)`. -/
def flatPlateAffineVel : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (!₂[(2 : ℝ), 5] : EuclideanSpace ℝ (Fin 2))).toContinuousAffineMap

theorem flatPlateAffineVel_apply (p : EuclideanSpace ℝ (Fin 2)) :
    flatPlateAffineVel p = 2 * p 0 + 5 * p 1 := by
  change ⟪(!₂[(2 : ℝ), 5] : EuclideanSpace ℝ (Fin 2)), p⟫ = 2 * p 0 + 5 * p 1
  rw [inner_fin2]
  simp

theorem fderiv_flatPlateAffineVel_normal (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ flatPlateAffineVel p flatPlateUnitNormal = 5 := by
  rw [flatPlateAffineVel.fderiv]
  change ⟪(!₂[(2 : ℝ), 5] : EuclideanSpace ℝ (Fin 2)), flatPlateUnitNormal⟫ = 5
  rw [inner_flatPlateUnitNormal]
  rfl

theorem gradient_flatPlateAffineVel (p : EuclideanSpace ℝ (Fin 2)) :
    gradient flatPlateAffineVel p = !₂[2, 5] := by
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left, flatPlateAffineVel.fderiv]
  rfl

/-- Exact evaluation of `simplexFdOneWallNormalDeriv` on `flatPlateTriLeft` for
`u(x, y) = 2 * x + 5 * y`: tangential skewness plus `> 400 : 1` anisotropy amplifies the streamwise
gradient `∂u/∂x = 2` into `1265 / 3` instead of the true wall-normal derivative `5`. -/
theorem flatPlateTriLeft_fdOne_eq :
    simplexFdOneWallNormalDeriv flatPlateTriLeft 0
        (flatPlateAffineVel flatPlateTriLeft.centroid)
        (flatPlateAffineVel (flatPlateTriLeft.faceOppositeCentroid 0)) =
      1265 / 3 := by
  have hc : flatPlateTriLeft.centroid = !₂[5 / 6, 1 / 2500] := by
    rw [flatPlateTriLeft_def, mkFlatPlateTriangle_centroid]
    ext i
    fin_cases i <;> norm_num
  rw [simplexFdOneWallNormalDeriv_def, unitInwardNormal_flatPlateTriLeft,
    fdOneWallNormalDeriv_def, flatPlateTriLeft_normalStepLength, hc,
    flatPlateTriLeft_faceOppositeCentroid, flatPlateAffineVel_apply, flatPlateAffineVel_apply]
  norm_num

/-- Failure of linear exactness for Finite-Difference I on the skewed flat-plate boundary triangle
`flatPlateTriLeft`: `simplexFdOneWallNormalDeriv ≠ 5`. -/
theorem flatPlateTriLeft_fdOne_ne_exact :
    simplexFdOneWallNormalDeriv flatPlateTriLeft 0
        (flatPlateAffineVel flatPlateTriLeft.centroid)
        (flatPlateAffineVel (flatPlateTriLeft.faceOppositeCentroid 0)) ≠ 5 := by
  rw [flatPlateTriLeft_fdOne_eq]
  norm_num

/-- End-to-end linear exactness comparison on `flatPlateTriLeft` for `u(x, y) = 2 * x + 5 * y`:
while FD-I fails (`≠ 5`), nodal LSQ gradient projection, F-ANG, C-ANG, FD-II, parabolic Blasius
FD-III (`η = 1 / 2`, `x_j = 3 / 4`, `Re_inf = 10 ^ 6`), and repaired global-constant FD-III
(`η = 1 / 2`, `Re_inf = 10 ^ 6`) all reproduce the exact wall-normal derivative `5`. -/
theorem flatPlateTriLeft_all_exact_methods :
    let u := flatPlateAffineVel
    let s := flatPlateTriLeft
    fderiv ℝ u (s.faceOppositeCentroid 0) flatPlateUnitNormal = 5 ∧
      (∀ k : Fin 3, nodalWallNormalDeriv (gradient u (s.points k)) (unitInwardNormal s 0) = 5) ∧
      simplexFangWallNormalDeriv s 0 (fun k ↦ gradient u (s.points k)) = 5 ∧
      simplexCangWallNormalDeriv s 0 (fun k ↦ gradient u (s.points k)) = 5 ∧
      simplexFdTwoWallNormalDeriv s 0 (u s.centroid) (u (s.faceOppositeCentroid 0))
        (gradient u s.centroid) = 5 ∧
      simplexFdThreeWallNormalDeriv s 0 (u s.centroid) (u (s.faceOppositeCentroid 0))
        (gradient u s.centroid) (fdThreeBlasiusHeight (1 / 2) (3 / 4) (10 ^ 6)) = 5 ∧
      simplexFdThreeWallNormalDeriv s 0 (u s.centroid) (u (s.faceOppositeCentroid 0))
        (gradient u s.centroid) (fdThreeConstHeightAtOne (1 / 2) (10 ^ 6)) = 5 := by
  refine ⟨fderiv_flatPlateAffineVel_normal _, fun k ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nodalWallNormalDeriv_gradient_affine_eq _ _ (flatPlateTriLeft.faceOppositeCentroid 0),
      unitInwardNormal_flatPlateTriLeft, fderiv_flatPlateAffineVel_normal]
  · rw [simplexFangWallNormalDeriv_exact, unitInwardNormal_flatPlateTriLeft,
      fderiv_flatPlateAffineVel_normal]
  · rw [simplexCangWallNormalDeriv_exact, unitInwardNormal_flatPlateTriLeft,
      fderiv_flatPlateAffineVel_normal]
  · rw [simplexFdTwoWallNormalDeriv_continuousAffineMap, unitInwardNormal_flatPlateTriLeft,
      fderiv_flatPlateAffineVel_normal]
  · rw [simplexFdThreeWallNormalDeriv_blasiusHeight_continuousAffineMap _ _ _
        (by norm_num) (by norm_num) (by norm_num),
      unitInwardNormal_flatPlateTriLeft, fderiv_flatPlateAffineVel_normal]
  · rw [simplexFdThreeWallNormalDeriv_constHeightAtOne_continuousAffineMap _ _ _
        (by norm_num) (by norm_num),
      unitInwardNormal_flatPlateTriLeft, fderiv_flatPlateAffineVel_normal]

/-- Face-area-weighted centroid (`p = 2`) non-vacuity and exactness on `flatPlateTriLeft`:
`simplexFaceAreaWeightedCentroid flatPlateTriLeft 2` lies in the convex hull of `flatPlateTriLeft`,
has strictly positive wall-normal step-length bounded by `flatPlateTriLeft.height 0 / 2`, and yields
the exact wall-normal derivative `5` via `simplexFawcWallNormalDeriv` when evaluated against the
projected wall value. -/
theorem flatPlateTriLeft_fawc_properties :
    0 < normalStepLength (simplexFaceAreaWeightedCentroid flatPlateTriLeft 2)
        (flatPlateTriLeft.faceOppositeCentroid 0) flatPlateUnitNormal ∧
      normalStepLength (simplexFaceAreaWeightedCentroid flatPlateTriLeft 2)
        (flatPlateTriLeft.faceOppositeCentroid 0) flatPlateUnitNormal <
        flatPlateTriLeft.height 0 / 2 ∧
      simplexFaceAreaWeightedCentroid flatPlateTriLeft 2 ∈
        convexHull ℝ (Set.range flatPlateTriLeft.points) ∧
      simplexFawcWallNormalDeriv flatPlateTriLeft 0
        (flatPlateAffineVel flatPlateTriLeft.centroid)
        (flatPlateAffineVel (wallProjectedPoint
          (simplexFaceAreaWeightedCentroid flatPlateTriLeft 2)
          (flatPlateTriLeft.faceOppositeCentroid 0) (unitInwardNormal flatPlateTriLeft 0)))
        (gradient flatPlateAffineVel flatPlateTriLeft.centroid) 2 = 5 := by
  refine ⟨?_, ?_, simplexFaceAreaWeightedCentroid_mem_convexHull flatPlateTriLeft 2, ?_⟩
  · rw [← unitInwardNormal_flatPlateTriLeft]
    exact normalStepLength_simplexFaceAreaWeightedCentroid_pos flatPlateTriLeft 0 2
  · rw [← unitInwardNormal_flatPlateTriLeft]
    exact normalStepLength_simplexFaceAreaWeightedCentroid_lt flatPlateTriLeft 0 2
  · rw [simplexFawcWallNormalDeriv_continuousAffineMap flatPlateTriLeft 0 flatPlateAffineVel 2 rfl,
      unitInwardNormal_flatPlateTriLeft, fderiv_flatPlateAffineVel_normal]

/-! #### Skin-Friction Noise of FD-I / FD-II vs Zero Jump of FD-III on Curved Boundary Layers -/

/-- No-slip quadratic boundary-layer velocity profile `u(x, y) = 4 y - 50 y²` on
`EuclideanSpace ℝ (Fin 2)` with `u(x, 0) = 0`, exact wall-normal derivative `4` along `{y = 0}`,
and concave boundary-layer curvature `β = -100`. -/
def flatPlateQuadVel (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quadraticWallProfile 0 4 (-100) 0 flatPlateUnitNormal x

theorem flatPlateQuadVel_def (x : EuclideanSpace ℝ (Fin 2)) :
    flatPlateQuadVel x = quadraticWallProfile 0 4 (-100) 0 flatPlateUnitNormal x :=
  rfl

theorem flatPlateQuadVel_apply (x : EuclideanSpace ℝ (Fin 2)) :
    flatPlateQuadVel x = 4 * x 1 - 50 * x 1 ^ 2 := by
  rw [flatPlateQuadVel_def, quadraticWallProfile_def, sub_zero, inner_flatPlateUnitNormal]
  ring

/-- Exact no-slip condition `flatPlateQuadVel !₂[x, 0] = 0` and exact wall-normal derivative `4`
everywhere along the flat plate `{y = 0}`. -/
theorem flatPlateQuadVel_wall_and_fderiv (x : ℝ) :
    flatPlateQuadVel !₂[x, 0] = 0 ∧
      fderiv ℝ flatPlateQuadVel !₂[x, 0] flatPlateUnitNormal = 4 := by
  refine ⟨?_, ?_⟩
  · rw [flatPlateQuadVel_apply]
    simp
  · change fderiv ℝ (quadraticWallProfile 0 4 (-100) 0 flatPlateUnitNormal) !₂[x, 0]
        flatPlateUnitNormal = 4
    refine fderiv_quadraticWallProfile_at_wall 0 4 (-100) norm_flatPlateUnitNormal ?_
    rw [sub_zero, inner_flatPlateUnitNormal]
    rfl

private lemma inner_faceOppositeCentroid_left_wall :
    ⟪flatPlateTriLeft.faceOppositeCentroid 0 - (0 : EuclideanSpace ℝ (Fin 2)),
      flatPlateUnitNormal⟫ = 0 := by
  rw [sub_zero, flatPlateTriLeft_faceOppositeCentroid, inner_flatPlateUnitNormal]
  rfl

private lemma inner_faceOppositeCentroid_right_wall :
    ⟪flatPlateTriRight.faceOppositeCentroid 0 - (0 : EuclideanSpace ℝ (Fin 2)),
      flatPlateUnitNormal⟫ = 0 := by
  rw [sub_zero, flatPlateTriRight_faceOppositeCentroid, inner_flatPlateUnitNormal]
  rfl

/-- Exact evaluation of FD-II (and FD-I) on `flatPlateQuadVel` across `flatPlateTriLeft`
(`199 / 50`) and `flatPlateTriRight` (`397 / 100`). -/
theorem flatPlate_fdTwo_quadVel_values :
    simplexFdTwoWallNormalDeriv flatPlateTriLeft 0
        (flatPlateQuadVel flatPlateTriLeft.centroid) 0
        (gradient flatPlateQuadVel flatPlateTriLeft.centroid) = 199 / 50 ∧
      simplexFdTwoWallNormalDeriv flatPlateTriRight 0
        (flatPlateQuadVel flatPlateTriRight.centroid) 0
        (gradient flatPlateQuadVel flatPlateTriRight.centroid) = 397 / 100 ∧
      simplexFdOneWallNormalDeriv flatPlateTriLeft 0
        (flatPlateQuadVel flatPlateTriLeft.centroid) 0 = 199 / 50 ∧
      simplexFdOneWallNormalDeriv flatPlateTriRight 0
        (flatPlateQuadVel flatPlateTriRight.centroid) 0 = 397 / 100 := by
  have hgrad : gradient flatPlateQuadVel =
      quadraticWallProfileGrad 4 (-100) (0 : EuclideanSpace ℝ (Fin 2)) flatPlateUnitNormal :=
    funext (gradient_quadraticWallProfile 0 4 (-100) 0 flatPlateUnitNormal)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [simplexFdTwoWallNormalDeriv_def, unitInwardNormal_flatPlateTriLeft, hgrad,
      flatPlateQuadVel_def,
      fdTwoWallNormalDeriv_quadraticWallProfile 0 4 (-100) norm_flatPlateUnitNormal
        inner_faceOppositeCentroid_left_wall
        (by rw [flatPlateTriLeft_normalStepLength]; norm_num),
      flatPlateTriLeft_normalStepLength]
    norm_num
  · rw [simplexFdTwoWallNormalDeriv_def, unitInwardNormal_flatPlateTriRight, hgrad,
      flatPlateQuadVel_def,
      fdTwoWallNormalDeriv_quadraticWallProfile 0 4 (-100) norm_flatPlateUnitNormal
        inner_faceOppositeCentroid_right_wall
        (by rw [flatPlateTriRight_normalStepLength]; norm_num),
      flatPlateTriRight_normalStepLength]
    norm_num
  · rw [simplexFdOneWallNormalDeriv_def, unitInwardNormal_flatPlateTriLeft, flatPlateQuadVel_def,
      fdOneWallNormalDeriv_quadraticWallProfile 0 4 (-100)
        inner_faceOppositeCentroid_left_wall
        (by rw [flatPlateTriLeft_normalStepLength]; norm_num),
      flatPlateTriLeft_normalStepLength]
    norm_num
  · rw [simplexFdOneWallNormalDeriv_def, unitInwardNormal_flatPlateTriRight, flatPlateQuadVel_def,
      fdOneWallNormalDeriv_quadraticWallProfile 0 4 (-100)
        inner_faceOppositeCentroid_right_wall
        (by rw [flatPlateTriRight_normalStepLength]; norm_num),
      flatPlateTriRight_normalStepLength]
    norm_num

/-- Cell-height-induced skin-friction noise of FD-II (and FD-I) on `flatPlateQuadVel` at benchmark
parameters `M_inf = 3 / 20`, `μ = 1 / 10 ^ 6`: unequal cell heights on `flatPlateTriLeft` vs
`flatPlateTriRight` produce strictly distinct `skinFrictionFd` predictions (`≠`). -/
theorem flatPlate_fdTwo_skinFriction_jump_ne_zero :
    let μ : ℝ := 1 / (10 ^ 6 : ℝ)
    let M_inf : ℝ := 3 / 20
    skinFrictionFd μ M_inf
        (simplexFdTwoWallNormalDeriv flatPlateTriLeft 0
          (flatPlateQuadVel flatPlateTriLeft.centroid) 0
          (gradient flatPlateQuadVel flatPlateTriLeft.centroid)) ≠
      skinFrictionFd μ M_inf
        (simplexFdTwoWallNormalDeriv flatPlateTriRight 0
          (flatPlateQuadVel flatPlateTriRight.centroid) 0
          (gradient flatPlateQuadVel flatPlateTriRight.centroid)) ∧
    skinFrictionFd μ M_inf
        (simplexFdOneWallNormalDeriv flatPlateTriLeft 0
          (flatPlateQuadVel flatPlateTriLeft.centroid) 0) ≠
      skinFrictionFd μ M_inf
        (simplexFdOneWallNormalDeriv flatPlateTriRight 0
          (flatPlateQuadVel flatPlateTriRight.centroid) 0) := by
  intro μ M_inf
  obtain ⟨h2L, h2R, h1L, h1R⟩ := flatPlate_fdTwo_quadVel_values
  refine ⟨?_, ?_⟩
  · rw [h2L, h2R, skinFrictionFd_def, skinFrictionFd_def]
    norm_num [μ, M_inf]
  · rw [h1L, h1R, skinFrictionFd_def, skinFrictionFd_def]
    norm_num [μ, M_inf]

/-- Common-step FD-III smoothing on `flatPlateQuadVel` at benchmark parameters `M_inf = 3 / 20`,
`Re_inf = 10 ^ 6`, `η = 1 / 2`, `μ = 1 / 10 ^ 6`: with common step-length
`h_bar = fdThreeConstHeightAtOne (1 / 2) (10 ^ 6) = 1 / 2000`, `simplexFdThreeWallNormalDeriv`
evaluates to `497 / 125` on both irregular triangles and produces zero skin-friction jump (`=`). -/
theorem flatPlate_fdThree_skinFriction_jump_eq_zero :
    let μ : ℝ := 1 / (10 ^ 6 : ℝ)
    let M_inf : ℝ := 3 / 20
    let h_bar : ℝ := fdThreeConstHeightAtOne (1 / 2) (10 ^ 6)
    simplexFdThreeWallNormalDeriv flatPlateTriLeft 0
        (flatPlateQuadVel flatPlateTriLeft.centroid) 0
        (gradient flatPlateQuadVel flatPlateTriLeft.centroid) h_bar = 497 / 125 ∧
      simplexFdThreeWallNormalDeriv flatPlateTriRight 0
        (flatPlateQuadVel flatPlateTriRight.centroid) 0
        (gradient flatPlateQuadVel flatPlateTriRight.centroid) h_bar = 497 / 125 ∧
      skinFrictionFd μ M_inf
        (simplexFdThreeWallNormalDeriv flatPlateTriLeft 0
          (flatPlateQuadVel flatPlateTriLeft.centroid) 0
          (gradient flatPlateQuadVel flatPlateTriLeft.centroid) h_bar) =
      skinFrictionFd μ M_inf
        (simplexFdThreeWallNormalDeriv flatPlateTriRight 0
          (flatPlateQuadVel flatPlateTriRight.centroid) 0
          (gradient flatPlateQuadVel flatPlateTriRight.centroid) h_bar) := by
  have hgrad : gradient flatPlateQuadVel =
      quadraticWallProfileGrad 4 (-100) (0 : EuclideanSpace ℝ (Fin 2)) flatPlateUnitNormal :=
    funext (gradient_quadraticWallProfile 0 4 (-100) 0 flatPlateUnitNormal)
  have hL : simplexFdThreeWallNormalDeriv flatPlateTriLeft 0
      (flatPlateQuadVel flatPlateTriLeft.centroid) 0
      (gradient flatPlateQuadVel flatPlateTriLeft.centroid)
      (fdThreeConstHeightAtOne (1 / 2) (10 ^ 6)) = 497 / 125 := by
    rw [simplexFdThreeWallNormalDeriv_def, unitInwardNormal_flatPlateTriLeft, hgrad,
      flatPlateQuadVel_def, fdThreeConstHeightAtOne_benchmark,
      fdThreeWallNormalDeriv_quadraticWallProfile 0 4 (-100) norm_flatPlateUnitNormal
        inner_faceOppositeCentroid_left_wall (by norm_num),
      flatPlateTriLeft_normalStepLength, fdThreeQuadraticFormula_def]
    norm_num
  have hR : simplexFdThreeWallNormalDeriv flatPlateTriRight 0
      (flatPlateQuadVel flatPlateTriRight.centroid) 0
      (gradient flatPlateQuadVel flatPlateTriRight.centroid)
      (fdThreeConstHeightAtOne (1 / 2) (10 ^ 6)) = 497 / 125 := by
    rw [simplexFdThreeWallNormalDeriv_def, unitInwardNormal_flatPlateTriRight, hgrad,
      flatPlateQuadVel_def, fdThreeConstHeightAtOne_benchmark,
      fdThreeWallNormalDeriv_quadraticWallProfile 0 4 (-100) norm_flatPlateUnitNormal
        inner_faceOppositeCentroid_right_wall (by norm_num),
      flatPlateTriRight_normalStepLength, fdThreeQuadraticFormula_def]
    norm_num
  refine ⟨hL, hR, ?_⟩
  rw [hL, hR]

end AnisotropicGridComparison

end Papers.arxiv_2101_11475

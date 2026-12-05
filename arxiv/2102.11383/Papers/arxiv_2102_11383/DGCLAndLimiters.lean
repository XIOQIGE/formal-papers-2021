module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A Generalized
   Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems", arXiv:2102.11383,
   https://arxiv.org/abs/2102.11383, DOI: https://doi.org/10.1016/j.jcp.2022.111160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11383.SchemeAndConservation
public import Papers.arxiv_2102_11383.AnalyticalBenchmarks

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Discrete Geometric Conservation Law, Maximum Principle Preservation, and Limiters

Discrete geometric conservation law (`DGCL`), maximum principle preserving (`MPP`) and positivity
preserving (`PP`) properties, Zhang–Shu polynomial rescaling limiter, and Xiong–Qiu–Xu
moving-mesh parametrized flux limiter for the one-dimensional generalized Eulerian-Lagrangian
discontinuous Galerkin (`GEL DG`) scheme from Section 4 of `arXiv:2102.11383v1` (*A Generalized
Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems*, Xue Hong and Jing-Mei
Qiu) under standard Lean axioms.

## Main declarations

* **DGCL, MPP, and `mpp_implies_dgcl`**: `constModalState`, `IsCellBounded`, `SatisfiesMPP`,
  `SatisfiesDGCL`, `mpp_implies_dgcl`.
* **Table 2, Proposition 4.1, and Erratum 1**: `dgclForwardEulerRHS`, `dgclForwardEulerRHS_one`,
  `dgclForwardEulerRHS_centered1`, `dgclForwardEulerRHS_centered2`,
  `erratum1_table2_linear_rhs_disproof`, `prop_dgcl_p0`, `prop_dgcl_p1`, `prop_dgcl_p2`,
  `prop_dgcl_p2_counterexample`.
* **Proposition 4.2, Remark 4.3, and Erratum 2**: `firstOrderGELDGStep`,
  `firstOrderGELDGStep_eq_comb`, `erratum2_prop42_printed_cfl_counterexample`,
  `prop_mpp_firstOrder_sharp`, `varCoeffFirstOrderGELDGStep`,
  `varCoeffFirstOrderGELDGStep_nonneg`, `remark43_varCoeff_mpp_loss_and_pp`.
* **Zhang–Shu rescaling limiter**: `cellPolyMax`, `cellPolyMin`, `zhangShuTheta`,
  `zhangShuRescaleModal`, `zhangShuRescalePoly`, `zhangShuRescalePoly_zero_mode`,
  `zhangShuRescalePoly_eval_mem_Icc`, `zhangShuRescalePoly_eq_self`.
* **Xiong–Qiu–Xu moving-mesh flux limiter, Erratum 3, and `GELDGMPPlimiter`**:
  `xiongQiuXuGammaMax`, `xiongQiuXuGammaMin`, `xiongQiuXuTheta`, `xiongQiuXuFluxLimiter`,
  `xiongQiuXuTheta_satisfies_bounds`, `erratum3_untilded_gamma_counterexample`,
  `geldgMPPLimiterStep`, `geldgMPPLimiterStep_mpp_mass_dgcl`,
  `geldgMPPLimiterStep_p2_sspRK3_witness`.

## Source correspondence

* `algorithm_Q1.tex:1155, 1253–1255`: `constModalState`, `IsCellBounded`, `SatisfiesMPP`,
  `SatisfiesDGCL`, `mpp_implies_dgcl`.
* `algorithm_Q1.tex:1156–1250` (`\label{The GCL related parameters settings}`,
  `\label{Check GCL numerically}`, `\label{prop: DGCL}`): `dgclForwardEulerRHS`,
  `dgclForwardEulerRHS_one`, `dgclForwardEulerRHS_centered1`, `dgclForwardEulerRHS_centered2`,
  `prop_dgcl_p0`, `prop_dgcl_p1`, `prop_dgcl_p2`, `prop_dgcl_p2_counterexample`.
* `algorithm_Q1.tex:1283–1315` (`\label{prop: mpp}`): `firstOrderGELDGStep`,
  `firstOrderGELDGStep_eq_comb`, `prop_mpp_firstOrder_sharp`.
* `algorithm_Q1.tex:1360–1396` (`\label{semi-discrete SSPRK3 MPP}`, `\label{xulimiterM}`,
  `\label{xulimiterm}`): `zhangShuTheta`, `zhangShuRescalePoly`, `xiongQiuXuTheta`,
  `xiongQiuXuFluxLimiter`, `geldgMPPLimiterStep`, `geldgMPPLimiterStep_mpp_mass_dgcl`,
  `varCoeffFirstOrderGELDGStep_nonneg`, `remark43_varCoeff_mpp_loss_and_pp`.

## Formalization notes

* **Erratum 1 (`algorithm_Q1.tex:1168`, Table 2 row 2)**: Printed Table 2 lists the linear
  test-function Forward Euler RHS as
  $\frac{\Delta t}{\Delta x}(\nu_{j-1/2} - \nu_{j+1/2}) + \frac{\Delta t^2}{\Delta x}
  (\nu_{j-1/2} - \nu_{j+1/2})(\frac{\nu_{j-1/2} + \nu_{j+1/2}}{2} - \alpha_j)$, which includes an
  extraneous first-order term $\frac{\Delta t}{\Delta x}(\nu_{j-1/2} - \nu_{j+1/2})$ (see
  `erratum1_table2_linear_rhs_disproof`).
* **Erratum 2 (`algorithm_Q1.tex:1284, 1305–1310`, Proposition 4.2)**: Printed Proposition 4.2
  writes the diagonal coefficient as $1 - \lambda \alpha_1$ and states MPP under
  $\Delta t \le \Delta x / \alpha_1$, omitting the mesh-expansion contribution
  $-\lambda(\nu_{j+1/2} - \nu_{j-1/2}) / 2$ (see `erratum2_prop42_printed_cfl_counterexample` and
  `prop_mpp_firstOrder_sharp`).
* **Erratum 3 (`algorithm_Q1.tex:1386`, eq. `(4.9)`)**: Printed eq. `(4.9)` writes $\Gamma_j^M,
  \Gamma_j^m$ with the Eulerian background cell average $\bar{u}_j^n$ instead of the upstream cell
  average $\bar{\tilde{u}}_j^n$, which can make $\Gamma_j^M < 0$ on moving meshes (see
  `erratum3_untilded_gamma_counterexample`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Polynomial Matrix

namespace Papers.arxiv_2102_11383

private lemma poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

/-! ### 1. Constant modal states, MPP, and `mpp_implies_dgcl` -/

section DGCLAndMPPDefs

/-- Broken modal coefficient array representing the constant function $u \equiv c$ on $N$ cells
in $P^k$ (mode `0` equals `c`, all higher modes vanish). -/
def constModalState (N k : ℕ) (c : ℝ) : Fin N → Fin (k + 1) → ℝ :=
  fun _ m ↦ if m.val = 0 then c else 0

theorem constModalState_def (N k : ℕ) (c : ℝ) :
    constModalState N k c = fun _ m ↦ if m.val = 0 then c else 0 := rfl

@[simp, grind =] theorem constModalState_apply (N k : ℕ) (c : ℝ) (j : Fin N) (m : Fin (k + 1)) :
    constModalState N k c j m = if m.val = 0 then c else 0 := rfl

/-- Pointwise evaluation of `constModalState N k c` on any cell equals `c` identically. -/
@[simp, grind =] theorem modalEval_constModalState (a b : ℝ) {N k : ℕ} (c : ℝ) (j : Fin N)
    (x : ℝ) : modalEval a b (constModalState N k c j) x = c := by
  simp [modalEval_def, constModalState_def]

/-- Periodic broken-polynomial extension of `constModalState N k c` equals `c` everywhere. -/
@[simp, grind =] theorem periodicBrokenEval_constModalState {N : ℕ} (M : MeshPartition1D N)
    (hN : 0 < N) (k : ℕ) (c : ℝ) (x : ℝ) :
    periodicBrokenEval M hN (constModalState N k c) x = c := by
  simp [periodicBrokenEval_def]

/-- Cellwise $L^2$ projection of the constant function `fun _ ↦ c` recovers `constModalState`. -/
theorem modalProject_const {a b : ℝ} (hab : a < b) (N k : ℕ) (c : ℝ) (j : Fin N) :
    modalProject a b k (fun _ ↦ c) = constModalState N k c j := by
  have hfun : (fun _ : ℝ ↦ c) = modalEval a b (constModalState N k c j) := by
    ext x; simp
  rw [hfun, modalProject_modalEval hab]

/-- Pointwise cellwise bound $u_h(x) \in [u_m, u_M]$ on every cell $I_j$ of `M`. -/
def IsCellBounded {N : ℕ} (M : MeshPartition1D N) (k : ℕ) (U : Fin N → Fin (k + 1) → ℝ)
    (uMin uMax : ℝ) : Prop :=
  ∀ (j : Fin N) (x : ℝ), x ∈ M.cellInterval j →
    modalEval (M.cellLeft j) (M.cellRight j) (U j) x ∈ Icc uMin uMax

@[simp, grind =] theorem isCellBounded_iff {N : ℕ} (M : MeshPartition1D N) (k : ℕ)
    (U : Fin N → Fin (k + 1) → ℝ) (uMin uMax : ℝ) :
    IsCellBounded M k U uMin uMax ↔ ∀ (j : Fin N) (x : ℝ), x ∈ M.cellInterval j →
      modalEval (M.cellLeft j) (M.cellRight j) (U j) x ∈ Icc uMin uMax := Iff.rfl

/-- `constModalState N k c` satisfies `IsCellBounded` whenever $c \in [u_m, u_M]$. -/
theorem isCellBounded_constModalState {N : ℕ} (M : MeshPartition1D N) (k : ℕ) {c uMin uMax : ℝ}
    (hc : c ∈ Icc uMin uMax) : IsCellBounded M k (constModalState N k c) uMin uMax := by
  intro j x _; simpa using hc

/-- If `U` satisfies `IsCellBounded M k U uMin uMax`, then its periodic broken-polynomial
extension lies in `[uMin, uMax]` everywhere on `ℝ`. -/
theorem periodicBrokenEval_mem_Icc_of_cellBounded {N : ℕ} (M : MeshPartition1D N) (hN : 0 < N)
    {k : ℕ} {U : Fin N → Fin (k + 1) → ℝ} {uMin uMax : ℝ}
    (hb : IsCellBounded M k U uMin uMax) (x : ℝ) :
    periodicBrokenEval M hN U x ∈ Icc uMin uMax := by
  rw [periodicBrokenEval_def]
  have hmem := M.periodicCell_mem_Ico hN x
  exact hb (M.periodicCell hN x) (M.periodicWrap x) ⟨hmem.1, hmem.2.le⟩

/-- Maximum principle preserving (`MPP`) property: for all bounds $u_m \le u_M$, `step` maps
states bounded in $[u_m, u_M]$ to states bounded in $[u_m, u_M]$. -/
def SatisfiesMPP {N : ℕ} (M : MeshPartition1D N) (k : ℕ)
    (step : (Fin N → Fin (k + 1) → ℝ) → (Fin N → Fin (k + 1) → ℝ)) : Prop :=
  ∀ (U : Fin N → Fin (k + 1) → ℝ) (uMin uMax : ℝ),
    IsCellBounded M k U uMin uMax → IsCellBounded M k (step U) uMin uMax

/-- Discrete geometric conservation law (`DGCL`): `step` preserves every constant modal state
`constModalState N k c` identically. -/
def SatisfiesDGCL (N k : ℕ)
    (step : (Fin N → Fin (k + 1) → ℝ) → (Fin N → Fin (k + 1) → ℝ)) : Prop :=
  ∀ c : ℝ, step (constModalState N k c) = constModalState N k c

private lemma cellBounded_const_eq_const {N : ℕ} (M : MeshPartition1D N) (k : ℕ) (c : ℝ)
    {U : Fin N → Fin (k + 1) → ℝ} (hb : IsCellBounded M k U c c) :
    U = constModalState N k c := by
  ext j m
  have heq_on : EqOn (modalEval (M.cellLeft j) (M.cellRight j) (U j))
      (fun _ ↦ c) (M.cellInterval j) := fun x hx ↦ by
    have hmem := hb j x hx
    exact le_antisymm hmem.2 hmem.1
  have hproj := modalProject_modalEval (M.cellLeft_lt_cellRight j) (U j)
  have hcongr : modalProject (M.cellLeft j) (M.cellRight j) k
      (modalEval (M.cellLeft j) (M.cellRight j) (U j)) m =
      modalProject (M.cellLeft j) (M.cellRight j) k (fun _ ↦ c) m := by
    rw [modalProject_apply, modalProject_apply]
    congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le (M.cellLeft_lt_cellRight j).le] at hx
    rw [heq_on ⟨hx.1.le, hx.2⟩]
  rw [← hproj, hcongr, modalProject_const (M.cellLeft_lt_cellRight j) N k c j]

/-- **MPP implies DGCL (`algorithm_Q1.tex:1253`)**: any discrete scheme preserving pointwise
bounds $[u_m, u_M]$ for all $u_m \le u_M$ automatically reproduces every constant state
identically. -/
theorem mpp_implies_dgcl {N : ℕ} (M : MeshPartition1D N) (k : ℕ)
    {step : (Fin N → Fin (k + 1) → ℝ) → (Fin N → Fin (k + 1) → ℝ)}
    (hmpp : SatisfiesMPP M k step) : SatisfiesDGCL N k step := fun c ↦
  cellBounded_const_eq_const M k c
    (hmpp (constModalState N k c) c c (isCellBounded_constModalState M k ⟨le_rfl, le_rfl⟩))

end DGCLAndMPPDefs

/-! ### 2. Table 2, Proposition 4.1, and Erratum 1 -/

section TableTwoAndProp41

/-- Forward Euler GEL DG right-hand side (`eq. (4.1)–(4.2)`) for $u_t + a u_x = 0$ with
$u_j^n \equiv 1$ on cell $[x_L, x_R]$, interface speeds $\nu_L, \nu_R$, adjoint speed $\alpha_j$,
time step $\Delta t$, and terminal test function $\Psi$. -/
noncomputable def dgclForwardEulerRHS (xL xR νL νR αj dt : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  (∫ x in (xL - dt * νL)..(xR - dt * νR), Ψ (x + αj * dt)) +
    dt * (-(αj - νR) * Ψ (xR - dt * νR + αj * dt) + (αj - νL) * Ψ (xL - dt * νL + αj * dt))

theorem dgclForwardEulerRHS_def (xL xR νL νR αj dt : ℝ) (Ψ : ℝ → ℝ) :
    dgclForwardEulerRHS xL xR νL νR αj dt Ψ =
      (∫ x in (xL - dt * νL)..(xR - dt * νR), Ψ (x + αj * dt)) +
        dt * (-(αj - νR) * Ψ (xR - dt * νR + αj * dt) +
          (αj - νL) * Ψ (xL - dt * νL + αj * dt)) := rfl

/-- Linear scaling of `dgclForwardEulerRHS` in the test function $\Psi$. -/
theorem dgclForwardEulerRHS_const_mul (xL xR νL νR αj dt c : ℝ) (Ψ : ℝ → ℝ) :
    dgclForwardEulerRHS xL xR νL νR αj dt (fun x ↦ c * Ψ x) =
      c * dgclForwardEulerRHS xL xR νL νR αj dt Ψ := by
  simp only [dgclForwardEulerRHS_def, intervalIntegral.integral_const_mul]
  ring

/-- **Table 2, Row 1**: for $\Psi_0(x) = 1$, `dgclForwardEulerRHS` equals $\Delta x = x_R - x_L$
unconditionally. -/
theorem dgclForwardEulerRHS_one (xL xR νL νR αj dt : ℝ) :
    dgclForwardEulerRHS xL xR νL νR αj dt (fun _ ↦ 1) = xR - xL := by
  simp only [dgclForwardEulerRHS_def, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- **Table 2, Row 2 (exact)**: for the centered normalized linear test function
$\Psi_1(x) = (x - \frac{x_L + x_R}{2}) / (x_R - x_L)$ (`centeredLegendrePoly1`),
`dgclForwardEulerRHS` equals
$\frac{\Delta t^2}{\Delta x}(\nu_{j-1/2} - \nu_{j+1/2})
(\frac{\nu_{j-1/2} + \nu_{j+1/2}}{2} - \alpha_j)$. -/
theorem dgclForwardEulerRHS_centered1 (xL xR νL νR αj dt : ℝ) :
    dgclForwardEulerRHS xL xR νL νR αj dt
      (fun x ↦ (centeredLegendrePoly1 xL xR).eval x) =
      (dt ^ 2 / (xR - xL)) * (νL - νR) * ((νL + νR) / 2 - αj) := by
  simp only [dgclForwardEulerRHS_def, eval_centeredLegendrePoly1]
  have hint : (∫ x in (xL - dt * νL)..(xR - dt * νR),
      (xR - xL)⁻¹ * (x + αj * dt - (xL + xR) / 2)) =
      (xR - xL)⁻¹ * (((xR - dt * νR) ^ 2 - (xL - dt * νL) ^ 2) / 2 +
        (αj * dt - (xL + xR) / 2) * ((xR - dt * νR) - (xL - dt * νL))) := by
    have hfun : ∀ x : ℝ, (xR - xL)⁻¹ * (x + αj * dt - (xL + xR) / 2) =
        (xR - xL)⁻¹ * (x + (αj * dt - (xL + xR) / 2)) := fun _ ↦ by ring
    have hderiv : ∀ x ∈ uIcc (xL - dt * νL) (xR - dt * νR),
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + (αj * dt - (xL + xR) / 2) * t)
          (x + (αj * dt - (xL + xR) / 2)) x := fun x _ ↦
      (((hasDerivAt_pow 2 x).div_const 2).add
        ((hasDerivAt_id x).const_mul (αj * dt - (xL + xR) / 2))).congr_deriv (by norm_num)
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.add continuous_const).intervalIntegrable _ _)]
    ring
  rw [hint, div_eq_mul_inv]
  ring

/-- **Erratum 1 (`algorithm_Q1.tex:1168`, Table 2 row 2)**: the printed Table 2 entry
$\frac{\Delta t}{\Delta x}(\nu_{j-1/2} - \nu_{j+1/2}) + \frac{\Delta t^2}{\Delta x}
(\nu_{j-1/2} - \nu_{j+1/2})(\frac{\nu_{j-1/2} + \nu_{j+1/2}}{2} - \alpha_j)$ differs from the
actual Forward Euler GEL DG right-hand side on `centeredLegendrePoly1` whenever $\Delta t \ne 0$
and $\nu_{j-1/2} \ne \nu_{j+1/2}$ (having an extraneous first-order term
$\frac{\Delta t}{\Delta x}(\nu_{j-1/2} - \nu_{j+1/2})$). -/
theorem erratum1_table2_linear_rhs_disproof :
    let dx : ℝ := 1
    let dt : ℝ := 1 / 10
    let νL : ℝ := 1
    let νR : ℝ := 0
    let αj : ℝ := 1 / 2
    let printedTable2Row2 : ℝ :=
      (dt / dx) * (νL - νR) + (dt ^ 2 / dx) * (νL - νR) * ((νL + νR) / 2 - αj)
    dgclForwardEulerRHS 0 dx νL νR αj dt (fun x ↦ (centeredLegendrePoly1 0 dx).eval x) = 0 ∧
      printedTable2Row2 = 1 / 10 ∧
      dgclForwardEulerRHS 0 dx νL νR αj dt (fun x ↦ (centeredLegendrePoly1 0 dx).eval x) ≠
        printedTable2Row2 := by
  intro dx dt νL νR αj printedTable2Row2
  rw [dgclForwardEulerRHS_centered1]
  dsimp only [dx, dt, νL, νR, αj, printedTable2Row2]
  norm_num

/-- **Table 2, Row 3**: for the centered normalized quadratic test function
$\Psi_2(x) = ((x - \frac{x_L + x_R}{2}) / (x_R - x_L))^2 - \frac{1}{12}$
(`centeredLegendrePoly2`), `dgclForwardEulerRHS` equals
$-\frac{\Delta t^2}{2\Delta x}[(\nu_{j+1/2} - \alpha_j)^2 + (\nu_{j-1/2} - \alpha_j)^2] +
\frac{2\Delta t^3}{3\Delta x^2}[(\nu_{j+1/2} - \alpha_j)^3 - (\nu_{j-1/2} - \alpha_j)^3]$ when
$\Delta x = x_R - x_L \ne 0$. -/
theorem dgclForwardEulerRHS_centered2 {xL xR : ℝ} (hdx : xR - xL ≠ 0) (νL νR αj dt : ℝ) :
    dgclForwardEulerRHS xL xR νL νR αj dt
      (fun x ↦ (centeredLegendrePoly2 xL xR).eval x) =
      -(dt ^ 2 / (2 * (xR - xL))) * ((νR - αj) ^ 2 + (νL - αj) ^ 2) +
        (2 * dt ^ 3 / (3 * (xR - xL) ^ 2)) * ((νR - αj) ^ 3 - (νL - αj) ^ 3) := by
  set dx : ℝ := xR - xL
  set xm : ℝ := (xL + xR) / 2
  set uL : ℝ := xL - dt * νL + αj * dt - xm
  set uR : ℝ := xR - dt * νR + αj * dt - xm
  have hshift : (∫ x in (xL - dt * νL)..(xR - dt * νR),
      (centeredLegendrePoly2 xL xR).eval (x + αj * dt)) =
      ∫ u in uL..uR, (dx⁻¹) ^ 2 * u ^ 2 - 1 / 12 := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ (dx⁻¹) ^ 2 * u ^ 2 - 1 / 12) (αj * dt - xm)
      (a := xL - dt * νL) (b := xR - dt * νR)
    have harg1 : xL - dt * νL + (αj * dt - xm) = uL := by dsimp [uL]; ring
    have harg2 : xR - dt * νR + (αj * dt - xm) = uR := by dsimp [uR]; ring
    rw [harg1, harg2] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [eval_centeredLegendrePoly2, dx, xm]; ring
  have hint_u : (∫ u in uL..uR, (dx⁻¹) ^ 2 * u ^ 2 - 1 / 12) =
      (dx⁻¹) ^ 2 * ((uR ^ 3 - uL ^ 3) / 3) - (1 / 12) * (uR - uL) := by
    have hderiv : ∀ u ∈ uIcc uL uR,
        HasDerivAt (fun t : ℝ ↦ (dx⁻¹) ^ 2 * (t ^ 3 / 3) - (1 / 12) * t)
          ((dx⁻¹) ^ 2 * u ^ 2 - 1 / 12) u := fun u _ ↦
      ((((hasDerivAt_pow 3 u).div_const 3).const_mul ((dx⁻¹) ^ 2)).sub
        ((hasDerivAt_id u).const_mul (1 / 12))).congr_deriv (by norm_num)
    have hint : IntervalIntegrable (fun u : ℝ ↦ (dx⁻¹) ^ 2 * u ^ 2 - 1 / 12) volume uL uR :=
      (by fun_prop : Continuous fun u : ℝ ↦ (dx⁻¹) ^ 2 * u ^ 2 - 1 / 12).intervalIntegrable
        uL uR
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  rw [dgclForwardEulerRHS_def, hshift, hint_u]
  simp only [eval_centeredLegendrePoly2]
  change (dx⁻¹) ^ 2 * ((uR ^ 3 - uL ^ 3) / 3) - 1 / 12 * (uR - uL) +
      dt * (-(αj - νR) * ((dx⁻¹ * uR) ^ 2 - 1 / 12) +
        (αj - νL) * ((dx⁻¹ * uL) ^ 2 - 1 / 12)) =
    -(dt ^ 2 / (2 * dx)) * ((νR - αj) ^ 2 + (νL - αj) ^ 2) +
      2 * dt ^ 3 / (3 * dx ^ 2) * ((νR - αj) ^ 3 - (νL - αj) ^ 3)
  have huL : uL = -dx / 2 - dt * (νL - αj) := by dsimp [uL, dx, xm]; ring
  have huR : uR = dx / 2 - dt * (νR - αj) := by dsimp [uR, dx, xm]; ring
  rw [huL, huR]
  field_simp [hdx]
  ring

private lemma geldgPeriodicRKStep_forwardEuler_const_iff {N : ℕ} (D : DynamicMesh1D N)
    (hN : 0 < N) (a0 : ℝ) {numFlux : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hflux : ∀ ν u : ℝ, numFlux a0 ν u u = (a0 - ν) * u) (α : Fin N → ℝ) (k : ℕ) (c : ℝ)
    (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j) :
    geldgPeriodicRKStep D hN (fun _ _ ↦ a0) numFlux α forwardEulerShuOsher k
        (constModalState N k c) = constModalState N k c ↔
      ∀ (j : Fin N) (i : Fin (k + 1)),
        c * dgclForwardEulerRHS (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (D.interfaceVel j.castSucc) (D.interfaceVel j.succ) (α j) D.dt
          (fun x ↦ (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval x) =
          if i.val = 0 then D.mesh.cellWidth j * c else 0 := by
  have hst0 : D.stageTime forwardEulerShuOsher 0 = D.tStart :=
    D.stageTime_zero_of_rowNormalized isStageTimeConsistent_forwardEulerShuOsher.1
  have hst1 : D.stageTime forwardEulerShuOsher 1 = D.tEnd :=
    D.stageTime_last_of_rowNormalized isStageTimeConsistent_forwardEulerShuOsher.1
  have hα0 : forwardEulerShuOsher.alpha 0 0 = 1 := by
    simpa using isStageTimeConsistent_forwardEulerShuOsher.1.1 0
  have hβ0 : forwardEulerShuOsher.beta 0 0 = 1 := by
    have ht := isStageTimeConsistent_forwardEulerShuOsher.2 0
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Fin.val_zero] at ht
    have hs0 : forwardEulerShuOsher.stageNode ⟨0, by decide⟩ = 0 :=
      isStageTimeConsistent_forwardEulerShuOsher.1.2.1
    have hs1 : forwardEulerShuOsher.stageNode (0 : Fin 1).succ = 1 :=
      isStageTimeConsistent_forwardEulerShuOsher.1.2.2
    rw [hs0, mul_zero, zero_add, hs1] at ht
    exact ht
  have hU0 : geldgRKStages D hN (fun _ _ ↦ a0) numFlux α forwardEulerShuOsher k
      (periodicBrokenEval D.mesh hN (constModalState N k c)) 0 = constModalState N k c := by
    rw [geldgRKStages_zero]
    ext j m
    have hper : periodicBrokenEval D.mesh hN (constModalState N k c) = fun _ ↦ c :=
      funext fun x ↦ periodicBrokenEval_constModalState D.mesh hN k c x
    have hlt : D.upstreamLeft j < D.upstreamRight j := by
      have hw := D.upstreamCellWidth_eq j ▸ hup j
      rw [D.mesh.cellWidth_def] at hw
      rw [D.upstreamLeft_eq, D.upstreamRight_eq]
      linarith
    rw [hper, geldgStageZero_eq_modalProject α k (hup j)
      (continuous_const.intervalIntegrable _ _), modalProject_const hlt N k c j]
  have hrhs_entry : ∀ (j : Fin N) (i : Fin (k + 1)),
      ((geldgMassMatrix D j (α j) k D.tStart).mulVec (constModalState N k c j)) i +
        D.dt * geldgSpatialRHS D hN (fun _ _ ↦ a0) numFlux α (constModalState N k c)
          D.tStart j i =
        c * dgclForwardEulerRHS (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (D.interfaceVel j.castSucc) (D.interfaceVel j.succ) (α j) D.dt
          (fun x ↦ (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval x) := by
    intro j i
    have hw0 : 0 < D.dynCellWidth j D.tStart := hup j
    have hm_int : ((geldgMassMatrix D j (α j) k D.tStart).mulVec (constModalState N k c j)) i =
        c * ∫ x in D.upstreamLeft j..D.upstreamRight j,
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval
            (x + α j * D.dt) := by
      rw [← geldgMomentVec_eq_mulVec D (α j) _ hw0, geldgMomentVec_apply,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have heval : geldgCellEval D j (constModalState N k c j) x D.tStart = c := by
        simp [geldgCellEval_def]
      rw [heval, geldgTestBasis_tStart]
    have hflux_r : ∀ r : Fin (N + 1),
        interfaceNumFlux D hN (fun _ _ ↦ a0) numFlux (constModalState N k c) D.tStart r =
          (a0 - D.interfaceVel r) * c := fun r ↦ by
      rw [interfaceNumFlux_def]
      have hm1 : interfaceTraceMinus D.mesh hN (constModalState N k c) r = c := by
        simp [interfaceTraceMinus_def]
      have hm2 : interfaceTracePlus D.mesh hN (constModalState N k c) r = c := by
        simp [interfaceTracePlus_def]
      rw [hm1, hm2, hflux]
    have hstiff : ((geldgStiffnessMatrix D (fun _ _ ↦ a0) j (α j) k D.tStart).mulVec
        (constModalState N k c j)) i =
        c * ((a0 - α j) *
          ((cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval
              (D.upstreamRight j + α j * D.dt) -
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval
              (D.upstreamLeft j + α j * D.dt))) := by
      rw [Matrix.mulVec, dotProduct]
      have hsum0 : (∑ m : Fin (k + 1),
          geldgStiffnessMatrix D (fun _ _ ↦ a0) j (α j) k D.tStart i m *
            constModalState N k c j m) =
          geldgStiffnessMatrix D (fun _ _ ↦ a0) j (α j) k D.tStart i 0 * c := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro m _ hm0; simp [constModalState_apply, hm0]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      rw [hsum0, geldgStiffnessMatrix_apply]
      have hderiv_int : (∫ x in D.upstreamLeft j..D.upstreamRight j,
          (a0 - α j) * geldgTrialBasis D j (0 : Fin (k + 1)).val x D.tStart *
            deriv (fun y ↦ geldgTestBasis D j (α j) i.val y D.tStart) x) =
          (a0 - α j) * (geldgTestBasis D j (α j) i.val (D.upstreamRight j) D.tStart -
            geldgTestBasis D j (α j) i.val (D.upstreamLeft j) D.tStart) := by
        have hfun : ∀ x : ℝ, (a0 - α j) * geldgTrialBasis D j (0 : Fin (k + 1)).val x D.tStart *
            deriv (fun y ↦ geldgTestBasis D j (α j) i.val y D.tStart) x =
            (a0 - α j) *
              (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).derivative.eval
                (x - α j * (D.tStart - D.tEnd)) := fun x ↦ by
          rw [Fin.val_zero, geldgTrialBasis_zero, mul_one,
            (hasDerivAt_geldgTestBasis_x D j (α j) i.val x D.tStart).deriv]
        simp_rw [hfun, intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ hasDerivAt_geldgTestBasis_x D j (α j) i.val x D.tStart) ?_
        exact ((poly_eval_continuous _).comp
          (continuous_id.sub continuous_const)).intervalIntegrable _ _
      rw [← D.upstreamLeft_def, ← D.upstreamRight_def, hderiv_int, geldgTestBasis_tStart,
        geldgTestBasis_tStart]
      ring
    rw [hm_int, geldgSpatialRHS_apply, hflux_r j.succ, hflux_r j.castSucc, hstiff,
      ← D.upstreamRight_def, ← D.upstreamLeft_def, geldgTestBasis_tStart, geldgTestBasis_tStart,
      dgclForwardEulerRHS_def, D.upstreamLeft_eq, D.upstreamRight_eq]
    ring
  rw [geldgPeriodicRKStep_def, geldgRKStep_def, funext_iff]
  have hstage1 : ∀ j : Fin N,
      geldgRKStages D hN (fun _ _ ↦ a0) numFlux α forwardEulerShuOsher k
        (periodicBrokenEval D.mesh hN (constModalState N k c)) (Fin.last 1) j =
      (D.mesh.cellWidth j • (1 : Matrix (Fin (k + 1)) _ ℝ))⁻¹.mulVec
        ((geldgMassMatrix D j (α j) k D.tStart).mulVec (constModalState N k c j) +
          D.dt • geldgSpatialRHS D hN (fun _ _ ↦ a0) numFlux α
            (constModalState N k c) D.tStart j) := fun j ↦ by
    have h0_eq : (⟨(0 : Fin 1).val, Nat.lt_succ_of_lt (0 : Fin 1).isLt⟩ : Fin 2) = 0 := rfl
    have h1_eq : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    change geldgRKStages D hN (fun _ _ ↦ a0) numFlux α forwardEulerShuOsher k
        (periodicBrokenEval D.mesh hN (constModalState N k c)) (0 : Fin 1).succ j = _
    rw [geldgRKStages_succ]
    simp only [h1_eq, hst1, geldgMassMatrix_tEnd]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp only [h0_eq, hU0, hst0, hα0, hβ0, one_smul, one_mul]
    · intro l _ hl0; fin_cases l; exact absurd rfl hl0
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hdet : ∀ j : Fin N,
      IsUnit (D.mesh.cellWidth j • (1 : Matrix (Fin (k + 1)) _ ℝ)).det := fun j ↦ by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact IsUnit.mk0 _ (pow_ne_zero _ (D.mesh.cellWidth_pos j).ne')
  simp_rw [hstage1]
  constructor
  · intro h j i
    have hj := congrArg
      (fun v ↦ ((D.mesh.cellWidth j • (1 : Matrix (Fin (k + 1)) _ ℝ)).mulVec v) i) (h j)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet j), Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hrhs_entry j i] at hj
    rw [hj, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      constModalState_apply]
    split_ifs <;> ring
  · intro h j
    have hvec : (geldgMassMatrix D j (α j) k D.tStart).mulVec (constModalState N k c j) +
        D.dt • geldgSpatialRHS D hN (fun _ _ ↦ a0) numFlux α
          (constModalState N k c) D.tStart j =
        (D.mesh.cellWidth j • (1 : Matrix (Fin (k + 1)) _ ℝ)).mulVec
          (constModalState N k c j) := by
      ext m
      have hm := h j m
      rw [← hrhs_entry j m] at hm
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, constModalState_apply]
      split_ifs <;> ring
    rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet j), Matrix.one_mulVec]

/-- **Proposition 4.1 (`P^0` case, `\label{prop: DGCL}`)**: Forward Euler GEL DG in $P^0$
satisfies the DGCL unconditionally for all mesh and adjoint velocities. -/
theorem prop_dgcl_p0 {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (a0 : ℝ)
    {numFlux : ℝ → ℝ → ℝ → ℝ → ℝ} (hflux : ∀ ν u : ℝ, numFlux a0 ν u u = (a0 - ν) * u)
    (α : Fin N → ℝ) (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j) :
    SatisfiesDGCL N 0
      (geldgPeriodicRKStep D hN (fun _ _ ↦ a0) numFlux α forwardEulerShuOsher 0) := by
  intro c
  rw [geldgPeriodicRKStep_forwardEuler_const_iff D hN a0 hflux α 0 c hup]
  intro j i
  fin_cases i
  simp only [cellLegendrePoly_zero, Polynomial.eval_one, ↓reduceIte,
    dgclForwardEulerRHS_one, D.mesh.cellWidth_def]
  ring

/-- **Proposition 4.1 (`P^1` case, `\label{prop: DGCL}`)**: Forward Euler GEL DG in $P^1$
satisfies the DGCL whenever $\nu_{j+1/2} = \nu_{j-1/2}$ on every cell $j$. -/
theorem prop_dgcl_p1 {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (a0 : ℝ)
    {numFlux : ℝ → ℝ → ℝ → ℝ → ℝ} (hflux : ∀ ν u : ℝ, numFlux a0 ν u u = (a0 - ν) * u)
    (α : Fin N → ℝ) (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (hν : ∀ j : Fin N, D.interfaceVel j.succ = D.interfaceVel j.castSucc) :
    SatisfiesDGCL N 1
      (geldgPeriodicRKStep D hN (fun _ _ ↦ a0) numFlux α forwardEulerShuOsher 1) := by
  intro c
  rw [geldgPeriodicRKStep_forwardEuler_const_iff D hN a0 hflux α 1 c hup]
  intro j i
  fin_cases i
  · simp only [cellLegendrePoly_zero, Polynomial.eval_one, ↓reduceIte,
      dgclForwardEulerRHS_one, D.mesh.cellWidth_def]; ring
  · have hpoly : (fun x ↦ (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) 1).eval x) =
        fun x ↦ (-2 * Real.sqrt 3) *
          (centeredLegendrePoly1 (D.mesh.cellLeft j) (D.mesh.cellRight j)).eval x := by
      ext x
      rw [cellLegendrePoly_one_eq_smul_centeredLegendrePoly1 (D.mesh.cellLeft_lt_cellRight j),
        Polynomial.eval_mul, Polynomial.eval_C]
    simp only [one_ne_zero, ↓reduceIte]
    rw [hpoly, dgclForwardEulerRHS_const_mul, dgclForwardEulerRHS_centered1, hν j]
    ring

/-- **Proposition 4.1 (`P^2` case, `\label{prop: DGCL}`)**: Forward Euler GEL DG in $P^2$
satisfies the DGCL whenever $\nu_{j+1/2} = \nu_{j-1/2} = \alpha_j$ on every cell $j$. -/
theorem prop_dgcl_p2 {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (a0 : ℝ)
    {numFlux : ℝ → ℝ → ℝ → ℝ → ℝ} (hflux : ∀ ν u : ℝ, numFlux a0 ν u u = (a0 - ν) * u)
    (α : Fin N → ℝ) (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (hνα : ∀ j : Fin N, D.interfaceVel j.succ = α j ∧ D.interfaceVel j.castSucc = α j) :
    SatisfiesDGCL N 2
      (geldgPeriodicRKStep D hN (fun _ _ ↦ a0) numFlux α forwardEulerShuOsher 2) := by
  intro c
  rw [geldgPeriodicRKStep_forwardEuler_const_iff D hN a0 hflux α 2 c hup]
  intro j i
  fin_cases i
  · simp only [cellLegendrePoly_zero, Polynomial.eval_one, ↓reduceIte,
      dgclForwardEulerRHS_one, D.mesh.cellWidth_def]; ring
  · have hpoly : (fun x ↦ (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) 1).eval x) =
        fun x ↦ (-2 * Real.sqrt 3) *
          (centeredLegendrePoly1 (D.mesh.cellLeft j) (D.mesh.cellRight j)).eval x := by
      ext x
      rw [cellLegendrePoly_one_eq_smul_centeredLegendrePoly1 (D.mesh.cellLeft_lt_cellRight j),
        Polynomial.eval_mul, Polynomial.eval_C]
    simp only [one_ne_zero, ↓reduceIte]
    rw [hpoly, dgclForwardEulerRHS_const_mul, dgclForwardEulerRHS_centered1,
      (hνα j).1, (hνα j).2]
    ring
  · have hpoly : (fun x ↦ (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) 2).eval x) =
        fun x ↦ (6 * Real.sqrt 5) *
          (centeredLegendrePoly2 (D.mesh.cellLeft j) (D.mesh.cellRight j)).eval x := by
      ext x
      rw [cellLegendrePoly_two_eq_smul_centeredLegendrePoly2 (D.mesh.cellLeft_lt_cellRight j),
        Polynomial.eval_mul, Polynomial.eval_C]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [hpoly, dgclForwardEulerRHS_const_mul,
      dgclForwardEulerRHS_centered2 (D.mesh.cellWidth_pos j).ne', (hνα j).1, (hνα j).2]
    ring

/-- **Failure of DGCL for $P^2$ when $\alpha_j \ne \nu_{j\pm 1/2}$ (Table 3, row 1 col 2)**:
for $a = 1$, $\nu \equiv 1$, $\alpha \equiv 3/2$, $\Delta x = 1$, $\Delta t = 1/10$, Forward Euler
$P^2$ GEL DG does not preserve `constModalState 1 2 1`. -/
theorem prop_dgcl_p2_counterexample :
    let D : DynamicMesh1D 1 := {
      mesh := MeshPartition1D.uniform 0 1 1 zero_lt_one Nat.one_pos
      tStart := 0
      tEnd := 1 / 10
      ht := by norm_num
      interfaceVel := fun _ ↦ 1
    }
    let numFlux : ℝ → ℝ → ℝ → ℝ → ℝ := fun aVal νVal uM uP ↦ relLaxFriedrichsFlux aVal νVal 1 uM uP
    let α : Fin 1 → ℝ := fun _ ↦ 3 / 2
    ¬ SatisfiesDGCL 1 2
      (geldgPeriodicRKStep D Nat.one_pos (fun _ _ ↦ 1) numFlux α forwardEulerShuOsher 2) := by
  intro D numFlux α hdgcl
  have hup : ∀ j : Fin 1, 0 < D.upstreamCellWidth j := fun j ↦ by
    fin_cases j
    rw [D.upstreamCellWidth_eq, D.dt_def]
    simp [D, MeshPartition1D.uniform_cellWidth]
  have hiff := (geldgPeriodicRKStep_forwardEuler_const_iff D Nat.one_pos 1
    (fun ν u ↦ relLaxFriedrichsFlux_consistent 1 ν 1 u) α 2 1 hup).mp (hdgcl 1) 0 2
  change (1 * dgclForwardEulerRHS (D.mesh.cellLeft 0) (D.mesh.cellRight 0)
      (D.interfaceVel (0 : Fin 1).castSucc) (D.interfaceVel (0 : Fin 1).succ) (α 0) D.dt
      (fun x ↦ (cellLegendrePoly (D.mesh.cellLeft 0) (D.mesh.cellRight 0) 2).eval x)) = 0
    at hiff
  have hpoly : (fun x ↦ (cellLegendrePoly (D.mesh.cellLeft 0) (D.mesh.cellRight 0) 2).eval x) =
      fun x ↦ (6 * Real.sqrt 5) *
        (centeredLegendrePoly2 (D.mesh.cellLeft 0) (D.mesh.cellRight 0)).eval x := by
    ext x
    rw [cellLegendrePoly_two_eq_smul_centeredLegendrePoly2 (D.mesh.cellLeft_lt_cellRight 0),
      Polynomial.eval_mul, Polynomial.eval_C]
  rw [hpoly, dgclForwardEulerRHS_const_mul,
    dgclForwardEulerRHS_centered2 (D.mesh.cellWidth_pos 0).ne'] at hiff
  have hsqrt : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hdx : D.mesh.cellRight 0 - D.mesh.cellLeft 0 = 1 := by
    rw [← D.mesh.cellWidth_def]; simp [D, MeshPartition1D.uniform_cellWidth]
  have hdt : D.dt = 1 / 10 := by rw [D.dt_def]; change (1 / 10 : ℝ) - 0 = 1 / 10; ring
  have hα0 : α 0 = 3 / 2 := rfl
  rw [hdx, hdt, hα0] at hiff
  have hzero : 6 * Real.sqrt 5 = 0 := by linarith
  exact hsqrt (by linarith)

end TableTwoAndProp41

/-! ### 3. Proposition 4.2, Remark 4.3, and Erratum 2 -/

section Prop42AndRemark43

/-- Upstream cell average $\bar{\tilde{u}}_j^n = \frac{1}{\Delta x_j^*}
\int_{I_j^*} u_{\mathrm{prev}}(x)\,\mathrm{d}x$. -/
noncomputable def upstreamCellAverage {N : ℕ} (D : DynamicMesh1D N) (uPrev : ℝ → ℝ)
    (j : Fin N) : ℝ :=
  (D.upstreamCellWidth j)⁻¹ * ∫ x in D.upstreamLeft j..D.upstreamRight j, uPrev x

theorem upstreamCellAverage_def {N : ℕ} (D : DynamicMesh1D N) (uPrev : ℝ → ℝ) (j : Fin N) :
    upstreamCellAverage D uPrev j =
      (D.upstreamCellWidth j)⁻¹ * ∫ x in D.upstreamLeft j..D.upstreamRight j, uPrev x := rfl

/-- If $u_{\mathrm{prev}}(x) \in [u_m, u_M]$ on $I_j^*$ and $\Delta x_j^* > 0$, then the upstream
cell average lies in $[u_m, u_M]$. -/
theorem upstreamCellAverage_mem_Icc {N : ℕ} (D : DynamicMesh1D N) {uPrev : ℝ → ℝ}
    {j : Fin N} (hup : 0 < D.upstreamCellWidth j) {uMin uMax : ℝ}
    (hu_int : IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j))
    (hb : ∀ x ∈ Icc (D.upstreamLeft j) (D.upstreamRight j), uPrev x ∈ Icc uMin uMax) :
    upstreamCellAverage D uPrev j ∈ Icc uMin uMax := by
  have hw_eq : D.upstreamRight j - D.upstreamLeft j = D.upstreamCellWidth j := by
    rw [D.upstreamRight_def, D.upstreamLeft_def, ← D.dynCellWidth_def, D.upstreamCellWidth_def]
  have hle : D.upstreamLeft j ≤ D.upstreamRight j := by linarith
  have hlow := intervalIntegral.integral_mono_on hle
    (continuous_const.intervalIntegrable _ _) hu_int fun x hx ↦ (hb x hx).1
  have hhigh := intervalIntegral.integral_mono_on hle hu_int
    (continuous_const.intervalIntegrable _ _) fun x hx ↦ (hb x hx).2
  simp only [intervalIntegral.integral_const, smul_eq_mul, hw_eq] at hlow hhigh
  rw [upstreamCellAverage_def]
  exact ⟨(le_inv_mul_iff₀ hup).mpr (by linarith), (inv_mul_le_iff₀ hup).mpr (by linarith)⟩

/-- First-order GEL DG cell-average update (`algorithm_Q1.tex:1291–1305`) on uniform cell width
$\Delta x$:
$\bar{u}_j^{n+1} = \frac{\Delta x_j^*}{\Delta x}\bar{\tilde{u}}_j^n -
\lambda(\hat{h}_{j+1/2} - \hat{h}_{j-1/2})$ with $\lambda = \Delta t / \Delta x$ and
$\hat{h}_{j\pm 1/2} = \mathrm{relLaxFriedrichsFlux}\;a\;\nu_{j\pm 1/2}\;\alpha_1$. -/
noncomputable def firstOrderGELDGStep (a dx dt νL νR α1 uBarL uBarC uBarR : ℝ) : ℝ :=
  let dxStar := dx + (νL - νR) * dt
  let lam := dt / dx
  let hR := relLaxFriedrichsFlux a νR α1 uBarC uBarR
  let hL := relLaxFriedrichsFlux a νL α1 uBarL uBarC
  (dxStar / dx) * uBarC - lam * (hR - hL)

theorem firstOrderGELDGStep_def (a dx dt νL νR α1 uBarL uBarC uBarR : ℝ) :
    firstOrderGELDGStep a dx dt νL νR α1 uBarL uBarC uBarR =
      let dxStar := dx + (νL - νR) * dt
      let lam := dt / dx
      let hR := relLaxFriedrichsFlux a νR α1 uBarC uBarR
      let hL := relLaxFriedrichsFlux a νL α1 uBarL uBarC
      (dxStar / dx) * uBarC - lam * (hR - hL) := rfl

/-- **Exact three-point convex-combination decomposition of `firstOrderGELDGStep`**:
$\bar{u}_j^{n+1} = \left(1 - \lambda\left(\alpha_1 + \frac{\nu_{j+1/2} - \nu_{j-1/2}}{2}\right)
\right)\bar{\tilde{u}}_j^n + \lambda\frac{\alpha_1 - (a - \nu_{j+1/2})}{2}\bar{\tilde{u}}_{j+1}^n
+ \lambda\frac{(a - \nu_{j-1/2}) + \alpha_1}{2}\bar{\tilde{u}}_{j-1}^n$. -/
theorem firstOrderGELDGStep_eq_comb {dx : ℝ} (hdx : dx ≠ 0)
    (a dt νL νR α1 uBarL uBarC uBarR : ℝ) :
    firstOrderGELDGStep a dx dt νL νR α1 uBarL uBarC uBarR =
      (1 - (dt / dx) * (α1 + (νR - νL) / 2)) * uBarC +
        (dt / dx) * ((α1 - (a - νR)) / 2) * uBarR +
        (dt / dx) * (((a - νL) + α1) / 2) * uBarL := by
  simp only [firstOrderGELDGStep_def, relLaxFriedrichsFlux_apply, relTransportFlux_apply]
  field_simp [hdx]
  ring

/-- **Erratum 2 (`algorithm_Q1.tex:1284, 1305–1310`, Proposition 4.2)**: under the paper's printed
CFL condition $\Delta t \le \Delta x / \alpha_1$ with $\alpha_1 = \max_j |a - \nu_{j+1/2}|$, when
a cell expands ($\nu_{j+1/2} > \nu_{j-1/2}$), the true diagonal weight
$1 - \lambda(\alpha_1 + (\nu_{j+1/2} - \nu_{j-1/2})/2)$ can become negative and violate the
maximum principle $\bar{u}_j^{n+1} \in [u_m, u_M]$. -/
theorem erratum2_prop42_printed_cfl_counterexample :
    let a : ℝ := 1
    let dx : ℝ := 1
    let νL : ℝ := 0
    let νR : ℝ := 1 / 2
    let α1 : ℝ := max |a - νL| |a - νR|
    let dt : ℝ := 1
    0 < dx + (νL - νR) * dt ∧ α1 = 1 ∧ dt ≤ dx / α1 ∧
      firstOrderGELDGStep a dx dt νL νR α1 0 1 0 = -1 / 4 ∧
      firstOrderGELDGStep a dx dt νL νR α1 0 1 0 ∉ Icc (0 : ℝ) 1 := by
  intro a dx νL νR α1 dt
  have hα : α1 = 1 := by
    dsimp [α1, a, νL, νR]
    norm_num [abs_of_nonneg]
  rw [firstOrderGELDGStep_eq_comb (by norm_num : dx ≠ 0)]
  dsimp only [a, dx, νL, νR, dt]
  rw [hα]
  refine ⟨by norm_num, rfl, by norm_num, by norm_num, ?_⟩
  simp only [mem_Icc]; norm_num

/-- **Sharp Repaired Proposition 4.2 (`\label{prop: mpp}`)**: if $\Delta x > 0$, $\Delta t \ge 0$,
$\alpha_1 \ge \max(|a - \nu_{j-1/2}|, |a - \nu_{j+1/2}|)$, and the sharp moving-mesh CFL condition
$\Delta t \cdot (\alpha_1 + (\nu_{j+1/2} - \nu_{j-1/2}) / 2) \le \Delta x$ holds, then
$\bar{u}_j^{n+1} \in [u_m, u_M]$ whenever $\bar{\tilde{u}}_{j-1}^n, \bar{\tilde{u}}_j^n,
\bar{\tilde{u}}_{j+1}^n \in [u_m, u_M]$. -/
theorem prop_mpp_firstOrder_sharp {a dx dt νL νR α1 uBarL uBarC uBarR uMin uMax : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hαL : |a - νL| ≤ α1) (hαR : |a - νR| ≤ α1)
    (hcfl : dt * (α1 + (νR - νL) / 2) ≤ dx)
    (hL : uBarL ∈ Icc uMin uMax) (hC : uBarC ∈ Icc uMin uMax) (hR : uBarR ∈ Icc uMin uMax) :
    firstOrderGELDGStep a dx dt νL νR α1 uBarL uBarC uBarR ∈ Icc uMin uMax := by
  rw [firstOrderGELDGStep_eq_comb hdx.ne']
  set w0 : ℝ := 1 - (dt / dx) * (α1 + (νR - νL) / 2)
  set wR : ℝ := (dt / dx) * ((α1 - (a - νR)) / 2)
  set wL : ℝ := (dt / dx) * (((a - νL) + α1) / 2)
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hw0 : 0 ≤ w0 := by
    dsimp [w0]
    have hdiv : (dt / dx) * (α1 + (νR - νL) / 2) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hdx]; exact hcfl
    linarith
  have hwR : 0 ≤ wR := mul_nonneg hlam (by linarith [(abs_le.mp hαR).2])
  have hwL : 0 ≤ wL := mul_nonneg hlam (by linarith [(abs_le.mp hαL).1])
  have hsum : w0 + wR + wL = 1 := by dsimp [w0, wR, wL]; ring
  have hlow_id : w0 * uBarC + wR * uBarR + wL * uBarL - uMin =
      w0 * (uBarC - uMin) + wR * (uBarR - uMin) + wL * (uBarL - uMin) := by
    linear_combination uMin * hsum
  have hhigh_id : uMax - (w0 * uBarC + wR * uBarR + wL * uBarL) =
      w0 * (uMax - uBarC) + wR * (uMax - uBarR) + wL * (uMax - uBarL) := by
    linear_combination uMax * hsum
  exact ⟨by nlinarith [hC.1, hR.1, hL.1], by nlinarith [hC.2, hR.2, hL.2]⟩

/-- First-order GEL DG cell-average update for the variable-coefficient conservative equation
$u_t + (a(x) u)_x = 0$ with interface advection speeds $a_{j-1/2}, a_{j+1/2}$. -/
noncomputable def varCoeffFirstOrderGELDGStep
    (aL aR dx dt νL νR α1 uBarL uBarC uBarR : ℝ) : ℝ :=
  let dxStar := dx + (νL - νR) * dt
  let lam := dt / dx
  let hR := relLaxFriedrichsFlux aR νR α1 uBarC uBarR
  let hL := relLaxFriedrichsFlux aL νL α1 uBarL uBarC
  (dxStar / dx) * uBarC - lam * (hR - hL)

theorem varCoeffFirstOrderGELDGStep_eq_comb {dx : ℝ} (hdx : dx ≠ 0)
    (aL aR dt νL νR α1 uBarL uBarC uBarR : ℝ) :
    varCoeffFirstOrderGELDGStep aL aR dx dt νL νR α1 uBarL uBarC uBarR =
      (1 - (dt / dx) * (α1 + (aR - aL + νR - νL) / 2)) * uBarC +
        (dt / dx) * ((α1 - (aR - νR)) / 2) * uBarR +
        (dt / dx) * (((aL - νL) + α1) / 2) * uBarL := by
  simp only [varCoeffFirstOrderGELDGStep, relLaxFriedrichsFlux_apply, relTransportFlux_apply]
  field_simp [hdx]
  ring

/-- **Remark 4.3 (`algorithm_Q1.tex:1393–1396`, Positivity Preservation)**: for variable-coefficient
conservative transport $u_t + (a(x) u)_x = 0$, first-order GEL DG preserves nonnegativity
$\bar{u}_j^{n+1} \ge 0$ whenever $\bar{\tilde{u}}_{j-1}^n, \bar{\tilde{u}}_j^n,
\bar{\tilde{u}}_{j+1}^n \ge 0$ under the positivity CFL condition
$\Delta t \cdot (\alpha_1 + (a_{j+1/2} - a_{j-1/2} + \nu_{j+1/2} - \nu_{j-1/2})/2) \le \Delta x$. -/
theorem varCoeffFirstOrderGELDGStep_nonneg {aL aR dx dt νL νR α1 uBarL uBarC uBarR : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hαL : |aL - νL| ≤ α1) (hαR : |aR - νR| ≤ α1)
    (hcfl : dt * (α1 + (aR - aL + νR - νL) / 2) ≤ dx)
    (hL : 0 ≤ uBarL) (hC : 0 ≤ uBarC) (hR : 0 ≤ uBarR) :
    0 ≤ varCoeffFirstOrderGELDGStep aL aR dx dt νL νR α1 uBarL uBarC uBarR := by
  rw [varCoeffFirstOrderGELDGStep_eq_comb hdx.ne']
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hw0 : 0 ≤ 1 - (dt / dx) * (α1 + (aR - aL + νR - νL) / 2) := by
    have hdiv : (dt / dx) * (α1 + (aR - aL + νR - νL) / 2) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hdx]; exact hcfl
    linarith
  have hwR : 0 ≤ (dt / dx) * ((α1 - (aR - νR)) / 2) :=
    mul_nonneg hlam (by linarith [(abs_le.mp hαR).2])
  have hwL : 0 ≤ (dt / dx) * (((aL - νL) + α1) / 2) :=
    mul_nonneg hlam (by linarith [(abs_le.mp hαL).1])
  positivity

/-- **Remark 4.3 combined summary**: for variable-coefficient conservative transport
$u_t + (a(x) u)_x = 0$, the maximum principle $u \le 1$ is lost (both at the PDE level for
`varCoeffSinSol` at any $t \ne 0$ and for the discrete update when $a_{j+1/2} < a_{j-1/2}$),
while positivity $u \ge 0$ stays valid. -/
theorem remark43_varCoeff_mpp_loss_and_pp {t : ℝ} (ht : t ≠ 0) :
    (∃ x ∈ Icc 0 (2 * Real.pi), 1 < varCoeffSinSol x t) ∧
      1 < varCoeffFirstOrderGELDGStep 1 0 1 (1 / 2) 0 0 1 1 1 1 := by
  refine ⟨exists_varCoeffSinSol_gt_one_of_ne_zero ht, ?_⟩
  rw [varCoeffFirstOrderGELDGStep_eq_comb (by norm_num : (1 : ℝ) ≠ 0)]
  norm_num

end Prop42AndRemark43

/-! ### 4. Zhang–Shu polynomial rescaling limiter -/

section ZhangShuLimiter

/-- Cellwise supremum $M_j = \max_{x \in [a, b]} u_h(x)$ of a modal polynomial on $[a, b]$. -/
noncomputable def cellPolyMax (a b : ℝ) {k : ℕ} (Uj : Fin (k + 1) → ℝ) : ℝ :=
  sSup ((fun x ↦ modalEval a b Uj x) '' Icc a b)

/-- Cellwise infimum $m_j = \min_{x \in [a, b]} u_h(x)$ of a modal polynomial on $[a, b]$. -/
noncomputable def cellPolyMin (a b : ℝ) {k : ℕ} (Uj : Fin (k + 1) → ℝ) : ℝ :=
  sInf ((fun x ↦ modalEval a b Uj x) '' Icc a b)

private lemma isCompact_cellPolyImage (a b : ℝ) {k : ℕ} (Uj : Fin (k + 1) → ℝ) :
    IsCompact ((fun x ↦ modalEval a b Uj x) '' Icc a b) := by
  have hcont : Continuous (modalEval a b Uj) := by
    rw [show modalEval a b Uj = fun x ↦ (modalPoly a b Uj).eval x from
      funext fun x ↦ (eval_modalPoly a b Uj x).symm]
    exact poly_eval_continuous _
  exact isCompact_Icc.image hcont

private lemma nonempty_cellPolyImage {a b : ℝ} (hab : a ≤ b) {k : ℕ} (Uj : Fin (k + 1) → ℝ) :
    ((fun x ↦ modalEval a b Uj x) '' Icc a b).Nonempty :=
  (nonempty_Icc.mpr hab).image _

theorem modalEval_le_cellPolyMax {a b : ℝ} {k : ℕ} (Uj : Fin (k + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Icc a b) : modalEval a b Uj x ≤ cellPolyMax a b Uj :=
  le_csSup (isCompact_cellPolyImage a b Uj).bddAbove (mem_image_of_mem _ hx)

theorem cellPolyMin_le_modalEval {a b : ℝ} {k : ℕ} (Uj : Fin (k + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Icc a b) : cellPolyMin a b Uj ≤ modalEval a b Uj x :=
  csInf_le (isCompact_cellPolyImage a b Uj).bddBelow (mem_image_of_mem _ hx)

theorem cellPolyMax_le_of_forall {a b : ℝ} (hab : a ≤ b) {k : ℕ} (Uj : Fin (k + 1) → ℝ)
    {B : ℝ} (hB : ∀ x ∈ Icc a b, modalEval a b Uj x ≤ B) : cellPolyMax a b Uj ≤ B := by
  refine csSup_le (nonempty_cellPolyImage hab Uj) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hB x hx

theorem le_cellPolyMin_of_forall {a b : ℝ} (hab : a ≤ b) {k : ℕ} (Uj : Fin (k + 1) → ℝ)
    {B : ℝ} (hB : ∀ x ∈ Icc a b, B ≤ modalEval a b Uj x) : B ≤ cellPolyMin a b Uj := by
  refine le_csInf (nonempty_cellPolyImage hab Uj) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hB x hx

/-- On any non-degenerate cell $a < b$, the cell average $U_{j, 0}$ lies between `cellPolyMin`
and `cellPolyMax`. -/
theorem zero_mode_mem_Icc_cellPolyMin_max {a b : ℝ} (hab : a < b) {k : ℕ}
    (Uj : Fin (k + 1) → ℝ) : Uj 0 ∈ Icc (cellPolyMin a b Uj) (cellPolyMax a b Uj) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcont : Continuous (modalEval a b Uj) := by
    rw [show modalEval a b Uj = fun x ↦ (modalPoly a b Uj).eval x from
      funext fun x ↦ (eval_modalPoly a b Uj x).symm]
    exact poly_eval_continuous _
  have hint : IntervalIntegrable (modalEval a b Uj) volume a b := hcont.intervalIntegrable a b
  have hlow := intervalIntegral.integral_mono_on hab.le
    (continuous_const.intervalIntegrable _ _) hint
    fun x hx ↦ cellPolyMin_le_modalEval Uj hx
  have hhigh := intervalIntegral.integral_mono_on hab.le hint
    (continuous_const.intervalIntegrable _ _)
    fun x hx ↦ modalEval_le_cellPolyMax Uj hx
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_modalEval hab Uj] at hlow hhigh
  exact ⟨le_of_mul_le_mul_left hlow hba, le_of_mul_le_mul_left hhigh hba⟩

/-- Zhang–Shu polynomial rescaling factor $\theta_j \in [0, 1]$ (`\cite{Zhang2010MPPlimiter}`). -/
noncomputable def zhangShuTheta (a b uMin uMax : ℝ) {k : ℕ} (Uj : Fin (k + 1) → ℝ) : ℝ :=
  let uBar := Uj 0
  let Mj := cellPolyMax a b Uj
  let mj := cellPolyMin a b Uj
  let θMax := if Mj ≤ uMax then 1 else (uMax - uBar) / (Mj - uBar)
  let θMin := if uMin ≤ mj then 1 else (uBar - uMin) / (uBar - mj)
  min θMax θMin

/-- Rescale higher modes $m \ge 1$ of `Uj` by $\theta$ while fixing mode `0`. -/
def zhangShuRescaleModal {k : ℕ} (Uj : Fin (k + 1) → ℝ) (θ : ℝ) : Fin (k + 1) → ℝ :=
  fun m ↦ if m.val = 0 then Uj 0 else θ * Uj m

/-- Zhang–Shu linear-scaling MPP polynomial limiter (`algorithm_Q1.tex:1363, 1386`). -/
noncomputable def zhangShuRescalePoly (a b uMin uMax : ℝ) {k : ℕ}
    (Uj : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  zhangShuRescaleModal Uj (zhangShuTheta a b uMin uMax Uj)

theorem zhangShuRescaleModal_eval (a b : ℝ) {k : ℕ} (Uj : Fin (k + 1) → ℝ) (θ x : ℝ) :
    modalEval a b (zhangShuRescaleModal Uj θ) x =
      (1 - θ) * Uj 0 + θ * modalEval a b Uj x := by
  simp only [modalEval_def, zhangShuRescaleModal]
  have hterm : ∀ m : Fin (k + 1),
      (if m.val = 0 then Uj 0 else θ * Uj m) * (cellLegendrePoly a b m.val).eval x =
        (if m.val = 0 then (1 - θ) * Uj 0 else 0) +
          θ * (Uj m * (cellLegendrePoly a b m.val).eval x) := fun m ↦ by
    split_ifs with hm
    · obtain rfl : m = 0 := Fin.ext hm
      simp; ring
    · ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    have hne : m.val ≠ 0 := fun h ↦ hm0 (Fin.ext h)
    simp [hne]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Exact cell-average preservation `(zhangShuRescalePoly a b uMin uMax Uj) 0 = Uj 0`. -/
@[simp, grind =] theorem zhangShuRescalePoly_zero_mode (a b uMin uMax : ℝ) {k : ℕ}
    (Uj : Fin (k + 1) → ℝ) : zhangShuRescalePoly a b uMin uMax Uj 0 = Uj 0 := by
  simp [zhangShuRescalePoly, zhangShuRescaleModal]

/-- Whenever $a < b$ and $U_{j, 0} \in [u_m, u_M]$, the Zhang–Shu scaling factor lies in
$[0, 1]$. -/
theorem zhangShuTheta_mem_Icc {a b uMin uMax : ℝ} (hab : a < b) {k : ℕ}
    {Uj : Fin (k + 1) → ℝ} (havg : Uj 0 ∈ Icc uMin uMax) :
    zhangShuTheta a b uMin uMax Uj ∈ Icc (0 : ℝ) 1 := by
  have hbounds := zero_mode_mem_Icc_cellPolyMin_max hab Uj
  simp only [zhangShuTheta]
  set Mj := cellPolyMax a b Uj
  set mj := cellPolyMin a b Uj
  have hθMax : (if Mj ≤ uMax then 1 else (uMax - Uj 0) / (Mj - Uj 0)) ∈ Icc (0 : ℝ) 1 := by
    split_ifs with hM
    · exact ⟨zero_le_one, le_rfl⟩
    · have hden : 0 < Mj - Uj 0 := by linarith [havg.2]
      exact ⟨div_nonneg (by linarith [havg.2]) hden.le, (div_le_one hden).mpr (by linarith)⟩
  have hθMin : (if uMin ≤ mj then 1 else (Uj 0 - uMin) / (Uj 0 - mj)) ∈ Icc (0 : ℝ) 1 := by
    split_ifs with hm
    · exact ⟨zero_le_one, le_rfl⟩
    · have hden : 0 < Uj 0 - mj := by linarith [havg.1]
      exact ⟨div_nonneg (by linarith [havg.1]) hden.le, (div_le_one hden).mpr (by linarith)⟩
  exact ⟨le_min hθMax.1 hθMin.1, (min_le_left _ _).trans hθMax.2⟩

/-- **Pointwise MPP guarantee of Zhang–Shu polynomial rescaling**: when $a < b$ and
$U_{j, 0} \in [u_m, u_M]$, the rescaled DG polynomial satisfies $u_h^{\mathrm{lim}}(x) \in
[u_m, u_M]$ for all $x \in [a, b]$. -/
theorem zhangShuRescalePoly_eval_mem_Icc {a b uMin uMax : ℝ} (hab : a < b) {k : ℕ}
    {Uj : Fin (k + 1) → ℝ} (havg : Uj 0 ∈ Icc uMin uMax) {x : ℝ} (hx : x ∈ Icc a b) :
    modalEval a b (zhangShuRescalePoly a b uMin uMax Uj) x ∈ Icc uMin uMax := by
  have hθ := zhangShuTheta_mem_Icc hab havg
  have hbounds := zero_mode_mem_Icc_cellPolyMin_max hab Uj
  have hpx_min := cellPolyMin_le_modalEval Uj hx
  have hpx_max := modalEval_le_cellPolyMax Uj hx
  rw [zhangShuRescalePoly, zhangShuRescaleModal_eval]
  set θ := zhangShuTheta a b uMin uMax Uj
  set Mj := cellPolyMax a b Uj
  set mj := cellPolyMin a b Uj
  refine ⟨?_, ?_⟩
  · have h1 : (1 - θ) * Uj 0 + θ * mj ≤ (1 - θ) * Uj 0 + θ * modalEval a b Uj x := by
      nlinarith [hθ.1]
    have hθ_le : θ ≤ if uMin ≤ mj then 1 else (Uj 0 - uMin) / (Uj 0 - mj) := min_le_right _ _
    have h2 : uMin ≤ (1 - θ) * Uj 0 + θ * mj := by
      split_ifs at hθ_le with hm
      · nlinarith [hθ.1, hθ.2, havg.1]
      · have hden : 0 < Uj 0 - mj := by linarith [havg.1]
        have hmul : θ * (Uj 0 - mj) ≤ Uj 0 - uMin := (le_div_iff₀ hden).mp hθ_le
        linarith
    linarith
  · have h1 : (1 - θ) * Uj 0 + θ * modalEval a b Uj x ≤ (1 - θ) * Uj 0 + θ * Mj := by
      nlinarith [hθ.1]
    have hθ_le : θ ≤ if Mj ≤ uMax then 1 else (uMax - Uj 0) / (Mj - Uj 0) := min_le_left _ _
    have h2 : (1 - θ) * Uj 0 + θ * Mj ≤ uMax := by
      split_ifs at hθ_le with hM
      · nlinarith [hθ.1, hθ.2, havg.2]
      · have hden : 0 < Mj - Uj 0 := by linarith [havg.2]
        have hmul : θ * (Mj - Uj 0) ≤ uMax - Uj 0 := (le_div_iff₀ hden).mp hθ_le
        linarith
    linarith

/-- If `modalEval a b Uj x ∈ [uMin, uMax]` for all $x \in [a, b]$, then `zhangShuTheta = 1` and
`zhangShuRescalePoly` leaves `Uj` unchanged. -/
theorem zhangShuRescalePoly_eq_self {a b uMin uMax : ℝ} (hab : a ≤ b) {k : ℕ}
    {Uj : Fin (k + 1) → ℝ} (hb : ∀ x ∈ Icc a b, modalEval a b Uj x ∈ Icc uMin uMax) :
    zhangShuRescalePoly a b uMin uMax Uj = Uj := by
  have hM : cellPolyMax a b Uj ≤ uMax := cellPolyMax_le_of_forall hab Uj fun x hx ↦ (hb x hx).2
  have hm : uMin ≤ cellPolyMin a b Uj := le_cellPolyMin_of_forall hab Uj fun x hx ↦ (hb x hx).1
  have hθ : zhangShuTheta a b uMin uMax Uj = 1 := by simp [zhangShuTheta, hM, hm]
  ext m
  simp only [zhangShuRescalePoly, zhangShuRescaleModal, hθ, one_mul, ite_eq_right_iff]
  intro hm0
  obtain rfl : m = 0 := Fin.ext hm0
  rfl

end ZhangShuLimiter

/-! ### 5. Xiong–Qiu–Xu moving-mesh flux limiter, Erratum 3, and `GELDGMPPlimiter` -/

section XiongQiuXuFluxLimiter

/-- Repaired upper headroom $\tilde{\Gamma}_j^M = u_M - \frac{\Delta x_j^*}{\Delta x}
\bar{\tilde{u}}_j^n + \lambda(\hat{h}_{j+1/2} - \hat{h}_{j-1/2})$ using the upstream cell
average $\bar{\tilde{u}}_j^n$. -/
noncomputable def xiongQiuXuGammaMax (uMax dx dxStar dt hL hR uTilde : ℝ) : ℝ :=
  uMax - (dxStar / dx) * uTilde + (dt / dx) * (hR - hL)

/-- Repaired lower headroom $\tilde{\Gamma}_j^m = u_m - \frac{\Delta x_j^*}{\Delta x}
\bar{\tilde{u}}_j^n + \lambda(\hat{h}_{j+1/2} - \hat{h}_{j-1/2})$ using the upstream cell
average $\bar{\tilde{u}}_j^n$. -/
noncomputable def xiongQiuXuGammaMin (uMin dx dxStar dt hL hR uTilde : ℝ) : ℝ :=
  uMin - (dxStar / dx) * uTilde + (dt / dx) * (hR - hL)

/-- **Erratum 3 (`algorithm_Q1.tex:1386`, eq. `(4.9)`)**: using the background Eulerian cell
average $\bar{u}_j^n$ instead of the upstream cell average $\bar{\tilde{u}}_j^n$ in eq. `(4.9)`
can violate $\Gamma_j^M \ge 0$ on moving meshes (so eq. `(4.8a)` has no solution
$\theta \in [0, 1]$), whereas the repaired $\tilde{\Gamma}_j^M$ using $\bar{\tilde{u}}_j^n$ is
nonnegative. -/
theorem erratum3_untilded_gamma_counterexample :
    let dx : ℝ := 1; let dt : ℝ := 1 / 2; let νL : ℝ := 1; let νR : ℝ := 0
    let a : ℝ := 1; let α1 : ℝ := 1; let dxStar : ℝ := dx + (νL - νR) * dt
    let uBack0 : ℝ := 1; let uTilde0 : ℝ := 1 / 2; let uTilde1 : ℝ := 0
    let hL : ℝ := relLaxFriedrichsFlux a νL α1 uTilde1 uTilde0
    let hR : ℝ := relLaxFriedrichsFlux a νR α1 uTilde0 uTilde1
    let printedGammaMax : ℝ := 1 - (dxStar / dx) * uBack0 + (dt / dx) * (hR - hL)
    xiongQiuXuGammaMax 1 dx dxStar dt hL hR uTilde0 = 5 / 8 ∧
      0 ≤ xiongQiuXuGammaMax 1 dx dxStar dt hL hR uTilde0 ∧
      printedGammaMax = -1 / 8 ∧ printedGammaMax < 0 := by
  intro dx dt νL νR a α1 dxStar uBack0 uTilde0 uTilde1 hL hR printedGammaMax
  simp only [xiongQiuXuGammaMax, printedGammaMax, hL, hR, relLaxFriedrichsFlux_apply,
    relTransportFlux_apply, dxStar, dx, dt, νL, νR, a, α1, uBack0, uTilde0, uTilde1]
  norm_num

/-- Upper cell-wise interface flux reduction ratio $\Lambda_j^M \in [0, 1]$. -/
noncomputable def cellUpperFluxRatio (lam gammaM dFL dFR : ℝ) : ℝ :=
  let pPlus := lam * max dFL 0 + lam * max (-dFR) 0
  if pPlus ≤ gammaM then 1 else gammaM / pPlus

/-- Lower cell-wise interface flux reduction ratio $\Lambda_j^m \in [0, 1]$. -/
noncomputable def cellLowerFluxRatio (lam gammaMin dFL dFR : ℝ) : ℝ :=
  let pMinus := lam * max (-dFL) 0 + lam * max dFR 0
  if pMinus ≤ -gammaMin then 1 else (-gammaMin) / pMinus

private lemma cellUpperFluxRatio_mem_Icc {lam gammaM dFL dFR : ℝ}
    (hg : 0 ≤ gammaM) : cellUpperFluxRatio lam gammaM dFL dFR ∈ Icc (0 : ℝ) 1 := by
  simp only [cellUpperFluxRatio]
  split_ifs with hp
  · exact ⟨zero_le_one, le_rfl⟩
  · have hp_gt : gammaM < lam * max dFL 0 + lam * max (-dFR) 0 := not_le.mp hp
    have hpos : 0 < lam * max dFL 0 + lam * max (-dFR) 0 := hg.trans_lt hp_gt
    exact ⟨div_nonneg hg hpos.le, (div_le_one hpos).mpr hp_gt.le⟩

private lemma cellLowerFluxRatio_mem_Icc {lam gammaMin dFL dFR : ℝ}
    (hg : gammaMin ≤ 0) : cellLowerFluxRatio lam gammaMin dFL dFR ∈ Icc (0 : ℝ) 1 := by
  simp only [cellLowerFluxRatio]
  split_ifs with hp
  · exact ⟨zero_le_one, le_rfl⟩
  · have hp_gt : -gammaMin < lam * max (-dFL) 0 + lam * max dFR 0 := not_le.mp hp
    have hpos : 0 < lam * max (-dFL) 0 + lam * max dFR 0 :=
      (by linarith : 0 ≤ -gammaMin).trans_lt hp_gt
    exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr hp_gt.le⟩

/-- Constructive periodic Xiong–Qiu–Xu interface flux limiter weights $\theta_{r} \in [0, 1]$
(`algorithm_Q1.tex:1381–1386`, eqs. `(4.8a)–(4.8b)`). -/
noncomputable def xiongQiuXuTheta {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (gammaM gammaMin : Fin N → ℝ) (dF : Fin (N + 1) → ℝ) (r : Fin (N + 1)) : ℝ :=
  let jL := periodicLeftCell hN r
  let jR := periodicRightCell hN r
  let rLM := cellUpperFluxRatio lam (gammaM jL) (dF jL.castSucc) (dF jL.succ)
  let rLm := cellLowerFluxRatio lam (gammaMin jL) (dF jL.castSucc) (dF jL.succ)
  let rRM := cellUpperFluxRatio lam (gammaM jR) (dF jR.castSucc) (dF jR.succ)
  let rRm := cellLowerFluxRatio lam (gammaMin jR) (dF jR.castSucc) (dF jR.succ)
  if 0 < dF r then min rLm rRM else if dF r < 0 then min rLM rRm else 1

/-- Periodicity of `xiongQiuXuTheta`: $\theta_N = \theta_0$. -/
theorem xiongQiuXuTheta_periodic {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (gammaM gammaMin : Fin N → ℝ) (dF : Fin (N + 1) → ℝ)
    (hdF : dF (Fin.last N) = dF 0) :
    xiongQiuXuTheta hN lam gammaM gammaMin dF (Fin.last N) =
      xiongQiuXuTheta hN lam gammaM gammaMin dF 0 := by
  simp [xiongQiuXuTheta, hdF]

/-- Every Xiong–Qiu–Xu limiter coefficient $\theta_r$ lies in $[0, 1]$ whenever
$\tilde{\Gamma}_j^M \ge 0$ and $\tilde{\Gamma}_j^m \le 0$ for all cells $j$. -/
theorem xiongQiuXuTheta_mem_Icc {N : ℕ} (hN : 0 < N) (lam : ℝ)
    {gammaM gammaMin : Fin N → ℝ} (hM : ∀ j, 0 ≤ gammaM j) (hm : ∀ j, gammaMin j ≤ 0)
    (dF : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    xiongQiuXuTheta hN lam gammaM gammaMin dF r ∈ Icc (0 : ℝ) 1 := by
  simp only [xiongQiuXuTheta]
  split_ifs
  · exact ⟨le_min (cellLowerFluxRatio_mem_Icc (hm _)).1
      (cellUpperFluxRatio_mem_Icc (hM _)).1,
      (min_le_left _ _).trans (cellLowerFluxRatio_mem_Icc (hm _)).2⟩
  · exact ⟨le_min (cellUpperFluxRatio_mem_Icc (hM _)).1
      (cellLowerFluxRatio_mem_Icc (hm _)).1,
      (min_le_left _ _).trans (cellUpperFluxRatio_mem_Icc (hM _)).2⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- **Satisfaction of eqs. `(4.8a)–(4.8b)`**: for every cell $j$, `xiongQiuXuTheta` satisfies
$\tilde{\Gamma}_j^m \le \lambda \theta_{j-1/2} dF_{j-1/2} - \lambda \theta_{j+1/2} dF_{j+1/2} \le
\tilde{\Gamma}_j^M$. -/
theorem xiongQiuXuTheta_satisfies_bounds {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 ≤ lam)
    {gammaM gammaMin : Fin N → ℝ} (hM : ∀ j, 0 ≤ gammaM j) (hm : ∀ j, gammaMin j ≤ 0)
    (dF : Fin (N + 1) → ℝ) (j : Fin N) :
    let θ := xiongQiuXuTheta hN lam gammaM gammaMin dF
    lam * θ j.castSucc * dF j.castSucc - lam * θ j.succ * dF j.succ - gammaM j ≤ 0 ∧
      0 ≤ lam * θ j.castSucc * dF j.castSucc - lam * θ j.succ * dF j.succ - gammaMin j := by
  intro θ
  have hθL := xiongQiuXuTheta_mem_Icc hN lam hM hm dF j.castSucc
  have hθR := xiongQiuXuTheta_mem_Icc hN lam hM hm dF j.succ
  have hjR_eq : periodicRightCell hN j.castSucc = j := periodicRightCell_castSucc hN j
  have hjL_eq : periodicLeftCell hN j.succ = j := periodicLeftCell_succ hN j
  have h_le_M : lam * θ j.castSucc * dF j.castSucc - lam * θ j.succ * dF j.succ ≤ gammaM j := by
    set rM := cellUpperFluxRatio lam (gammaM j) (dF j.castSucc) (dF j.succ)
    have hL_term : lam * θ j.castSucc * dF j.castSucc ≤ rM * (lam * max (dF j.castSucc) 0) := by
      rcases lt_trichotomy 0 (dF j.castSucc) with hpos | h0 | hneg
      · have hle : θ j.castSucc ≤ rM := by
          simp only [θ, xiongQiuXuTheta, hpos, ↓reduceIte, hjR_eq]; exact min_le_right _ _
        rw [max_eq_left hpos.le]; nlinarith [mul_nonneg hlam hpos.le]
      · rw [← h0]; simp
      · rw [max_eq_right hneg.le, mul_zero, mul_zero]; nlinarith [mul_nonneg hlam hθL.1]
    have hR_term : -lam * θ j.succ * dF j.succ ≤ rM * (lam * max (-dF j.succ) 0) := by
      rcases lt_trichotomy (dF j.succ) 0 with hneg | h0 | hpos
      · have hnot : ¬ (0 < dF j.succ) := not_lt.mpr hneg.le
        have hle : θ j.succ ≤ rM := by
          simp only [θ, xiongQiuXuTheta, hnot, hneg, ↓reduceIte, hjL_eq]; exact min_le_left _ _
        rw [max_eq_left (neg_nonneg.mpr hneg.le)]
        nlinarith [mul_nonneg hlam (neg_nonneg.mpr hneg.le)]
      · rw [h0]; simp
      · rw [max_eq_right (neg_nonpos.mpr hpos.le), mul_zero, mul_zero]
        nlinarith [mul_nonneg hlam hθR.1]
    have hrM_bound : rM * (lam * max (dF j.castSucc) 0 + lam * max (-dF j.succ) 0) ≤ gammaM j := by
      simp only [rM, cellUpperFluxRatio]
      split_ifs with hp
      · linarith
      · have hp_gt : gammaM j < lam * max (dF j.castSucc) 0 + lam * max (-dF j.succ) 0 :=
          not_le.mp hp
        have hpos : 0 < lam * max (dF j.castSucc) 0 + lam * max (-dF j.succ) 0 :=
          (hM j).trans_lt hp_gt
        rw [div_mul_cancel₀ _ hpos.ne']
    linarith
  have h_ge_m : gammaMin j ≤ lam * θ j.castSucc * dF j.castSucc - lam * θ j.succ * dF j.succ := by
    set rm := cellLowerFluxRatio lam (gammaMin j) (dF j.castSucc) (dF j.succ)
    have hL_term : -rm * (lam * max (-dF j.castSucc) 0) ≤ lam * θ j.castSucc * dF j.castSucc := by
      rcases lt_trichotomy (dF j.castSucc) 0 with hneg | h0 | hpos
      · have hnot : ¬ (0 < dF j.castSucc) := not_lt.mpr hneg.le
        have hle : θ j.castSucc ≤ rm := by
          simp only [θ, xiongQiuXuTheta, hnot, hneg, ↓reduceIte, hjR_eq]; exact min_le_right _ _
        rw [max_eq_left (neg_nonneg.mpr hneg.le)]
        nlinarith [mul_nonneg hlam (neg_nonneg.mpr hneg.le)]
      · rw [h0]; simp
      · rw [max_eq_right (neg_nonpos.mpr hpos.le), mul_zero, mul_zero]
        nlinarith [mul_nonneg hlam hθL.1]
    have hR_term : -rm * (lam * max (dF j.succ) 0) ≤ -lam * θ j.succ * dF j.succ := by
      rcases lt_trichotomy 0 (dF j.succ) with hpos | h0 | hneg
      · have hle : θ j.succ ≤ rm := by
          simp only [θ, xiongQiuXuTheta, hpos, ↓reduceIte, hjL_eq]; exact min_le_left _ _
        rw [max_eq_left hpos.le]; nlinarith [mul_nonneg hlam hpos.le]
      · rw [← h0]; simp
      · rw [max_eq_right hneg.le, mul_zero, mul_zero]
        nlinarith [mul_nonneg hlam hθR.1]
    have hrm_bound :
        gammaMin j ≤ -rm * (lam * max (-dF j.castSucc) 0 + lam * max (dF j.succ) 0) := by
      simp only [rm, cellLowerFluxRatio]
      split_ifs with hp
      · linarith
      · have hp_gt : -gammaMin j < lam * max (-dF j.castSucc) 0 + lam * max (dF j.succ) 0 :=
          not_le.mp hp
        have hpos : 0 < lam * max (-dF j.castSucc) 0 + lam * max (dF j.succ) 0 :=
          (by linarith [hm j] : 0 ≤ -gammaMin j).trans_lt hp_gt
        have hdiv : (-gammaMin j) / (lam * max (-dF j.castSucc) 0 + lam * max (dF j.succ) 0) *
            (lam * max (-dF j.castSucc) 0 + lam * max (dF j.succ) 0) = -gammaMin j :=
          div_mul_cancel₀ _ hpos.ne'
        linarith
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Moving-mesh Xiong–Qiu–Xu parametrized flux limiter replacing the high-order interface flux
$\hat{H}_r^{\mathrm{rk}}$ by
$\tilde{H}_r^{\mathrm{rk}} = \hat{h}_r + \theta_r(\hat{H}_r^{\mathrm{rk}} - \hat{h}_r)$
and updating the cell average $\bar{u}_j^{n+1}$. -/
noncomputable def xiongQiuXuFluxLimiter {N : ℕ} (hN : 0 < N) (dx dt uMin uMax : ℝ)
    (dxStar uTilde hFlux Hrk : Fin (N + 1) → ℝ) : Fin N → ℝ :=
  let lam := dt / dx
  let gammaM : Fin N → ℝ := fun j ↦
    xiongQiuXuGammaMax uMax dx (dxStar j.castSucc) dt (hFlux j.castSucc) (hFlux j.succ)
      (uTilde j.castSucc)
  let gammaMin : Fin N → ℝ := fun j ↦
    xiongQiuXuGammaMin uMin dx (dxStar j.castSucc) dt (hFlux j.castSucc) (hFlux j.succ)
      (uTilde j.castSucc)
  let dF : Fin (N + 1) → ℝ := fun r ↦ Hrk r - hFlux r
  let θ := xiongQiuXuTheta hN lam gammaM gammaMin dF
  fun j ↦ (dxStar j.castSucc / dx) * uTilde j.castSucc -
    lam * ((hFlux j.succ + θ j.succ * dF j.succ) -
      (hFlux j.castSucc + θ j.castSucc * dF j.castSucc))

/-- Combined three-stage `GELDGMPPlimiter` step (`algorithm_Q1.tex:1363–1391`):
1. Pre-projection Zhang–Shu rescaling of $U^n$ onto $[u_m, u_M]$;
2. High-order Shu–Osher GEL RK evolution followed by the Xiong–Qiu–Xu moving-mesh flux limiter on
   cell averages;
3. Post-step Zhang–Shu rescaling of $U^{n+1}$ onto $[u_m, u_M]$. -/
noncomputable def geldgMPPLimiterStep {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (a α1 : ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (uMin uMax : ℝ) (Un : Fin N → Fin (k + 1) → ℝ) : Fin N → Fin (k + 1) → ℝ :=
  let M := D.mesh
  let dx := M.maxCellWidth
  let Upre : Fin N → Fin (k + 1) → ℝ := fun j ↦
    zhangShuRescalePoly (M.cellLeft j) (M.cellRight j) uMin uMax (Un j)
  let uPrev : ℝ → ℝ := periodicBrokenEval M hN Upre
  let uTilde : Fin N → ℝ := fun j ↦ upstreamCellAverage D uPrev j
  let hFlux : Fin (N + 1) → ℝ := fun r ↦
    let jL := periodicLeftCell hN r
    let jR := periodicRightCell hN r
    relLaxFriedrichsFlux a (D.interfaceVel r) α1 (uTilde jL) (uTilde jR)
  let stages := geldgRKStages D hN (fun _ _ ↦ a) numFlux α rk k uPrev
  let Urk := stages (Fin.last s)
  let Hrk : Fin (N + 1) → ℝ := fun r ↦
    ∑ l : Fin s, rk.effectiveWeight (Fin.last s) l *
      interfaceNumFlux D hN (fun _ _ ↦ a) numFlux (stages l.castSucc)
        (D.stageTime rk l.castSucc) r
  let dxStarPad : Fin (N + 1) → ℝ := fun r ↦
    if hr : r.val < N then D.upstreamCellWidth ⟨r.val, hr⟩ else 0
  let uTildePad : Fin (N + 1) → ℝ := fun r ↦
    if hr : r.val < N then uTilde ⟨r.val, hr⟩ else 0
  let uBarLim := xiongQiuXuFluxLimiter hN dx D.dt uMin uMax dxStarPad uTildePad hFlux Hrk
  let Uflux : Fin N → Fin (k + 1) → ℝ := fun j m ↦
    if m.val = 0 then uBarLim j else Urk j m
  fun j ↦ zhangShuRescalePoly (M.cellLeft j) (M.cellRight j) uMin uMax (Uflux j)

private lemma cell_zero_mode_mem_Icc_of_bounded {N : ℕ} (M : MeshPartition1D N) {k : ℕ}
    {U : Fin N → Fin (k + 1) → ℝ} {uMin uMax : ℝ} (hb : IsCellBounded M k U uMin uMax)
    (j : Fin N) : U j 0 ∈ Icc uMin uMax := by
  have hmin := le_cellPolyMin_of_forall (M.cellLeft_lt_cellRight j).le (U j)
    fun x hx ↦ (hb j x hx).1
  have hmax := cellPolyMax_le_of_forall (M.cellLeft_lt_cellRight j).le (U j)
    fun x hx ↦ (hb j x hx).2
  have h0 := zero_mode_mem_Icc_cellPolyMin_max (M.cellLeft_lt_cellRight j) (U j)
  exact ⟨hmin.trans h0.1, h0.2.trans hmax⟩

/-- **Main Theorem (`GELDGMPPlimiter` MPP, Periodic Mass Conservation, and DGCL)**:
On a uniform periodic mesh of cell width $\Delta x > 0$, for arbitrary polynomial degree $k$,
arbitrary mesh velocities $\nu_{j\pm 1/2}$ with $\nu_0 = \nu_N$, arbitrary adjoint speeds
$\alpha_j$, any stage-time-consistent Shu–Osher RK method with stage nodes in $[0, 1]$, and any
consistent numerical flux `numFlux`, under the sharp first-order moving-mesh CFL condition,
`geldgMPPLimiterStep` simultaneously satisfies:
1. **Pointwise & cell-average MPP**: `IsCellBounded D.mesh k Un uMin uMax →
   IsCellBounded D.mesh k (geldgMPPLimiterStep ...) uMin uMax` (for all $u_m \le u_M$);
2. **Exact periodic mass conservation**: $\sum_j \int_{I_j} u_h^{n+1}(x)\,\mathrm{d}x =
   \sum_j \int_{I_j} u_h^n(x)\,\mathrm{d}x$;
3. **Unconditional DGCL**: `SatisfiesDGCL N k (fun Un ↦ geldgMPPLimiterStep ... c c Un)` for
   all $c \in \mathbb{R}$. -/
theorem geldgMPPLimiterStep_mpp_mass_dgcl {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (a α1 : ℝ) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ)
    (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (hunif : ∀ j : Fin N, D.mesh.cellWidth j = D.mesh.maxCellWidth)
    (hvel : D.IsPeriodicVel) (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (hα : ∀ r : Fin (N + 1), |a - D.interfaceVel r| ≤ α1)
    (hcfl : ∀ j : Fin N,
      D.dt * (α1 + (D.interfaceVel j.succ - D.interfaceVel j.castSucc) / 2) ≤
        D.mesh.maxCellWidth) :
    (∀ (uMin uMax : ℝ) (Un : Fin N → Fin (k + 1) → ℝ),
      IsCellBounded D.mesh k Un uMin uMax →
      IsCellBounded D.mesh k (geldgMPPLimiterStep D hN a α1 numFlux α rk k uMin uMax Un)
        uMin uMax) ∧
    (∀ (uMin uMax : ℝ) (Un : Fin N → Fin (k + 1) → ℝ),
      IsCellBounded D.mesh k Un uMin uMax →
      (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
            (geldgMPPLimiterStep D hN a α1 numFlux α rk k uMin uMax Un j) x) =
        ∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x) ∧
    (∀ c : ℝ,
      geldgMPPLimiterStep D hN a α1 numFlux α rk k c c (constModalState N k c) =
        constModalState N k c) := by
  have hdx_pos : 0 < D.mesh.maxCellWidth := D.mesh.maxCellWidth_pos hN
  have hdt_nonneg : 0 ≤ D.dt := D.dt_pos.le
  have hstep_props : ∀ (uMin uMax : ℝ) (Un : Fin N → Fin (k + 1) → ℝ),
      IsCellBounded D.mesh k Un uMin uMax →
      IsCellBounded D.mesh k (geldgMPPLimiterStep D hN a α1 numFlux α rk k uMin uMax Un)
        uMin uMax ∧
      (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
            (geldgMPPLimiterStep D hN a α1 numFlux α rk k uMin uMax Un j) x) =
        ∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x := by
    intro uMin uMax Un hb
    let M := D.mesh
    let dx := M.maxCellWidth
    let Upre : Fin N → Fin (k + 1) → ℝ := fun j ↦
      zhangShuRescalePoly (M.cellLeft j) (M.cellRight j) uMin uMax (Un j)
    let uPrev : ℝ → ℝ := periodicBrokenEval M hN Upre
    let uTilde : Fin N → ℝ := fun j ↦ upstreamCellAverage D uPrev j
    have hUpre_bnd : IsCellBounded M k Upre uMin uMax := fun j x hx ↦
      zhangShuRescalePoly_eval_mem_Icc (M.cellLeft_lt_cellRight j)
        (cell_zero_mode_mem_Icc_of_bounded M hb j) hx
    have huTilde_bnd : ∀ j : Fin N, uTilde j ∈ Icc uMin uMax := fun j ↦
      upstreamCellAverage_mem_Icc D (hup j)
        (intervalIntegrable_periodicBrokenEval M hN Upre _ _)
        fun x _ ↦ periodicBrokenEval_mem_Icc_of_cellBounded M hN hUpre_bnd x
    let hFlux : Fin (N + 1) → ℝ := fun r ↦
      relLaxFriedrichsFlux a (D.interfaceVel r) α1
        (uTilde (periodicLeftCell hN r)) (uTilde (periodicRightCell hN r))
    let stages := geldgRKStages D hN (fun _ _ ↦ a) numFlux α rk k uPrev
    let Hrk : Fin (N + 1) → ℝ := fun r ↦
      ∑ l : Fin s, rk.effectiveWeight (Fin.last s) l *
        interfaceNumFlux D hN (fun _ _ ↦ a) numFlux (stages l.castSucc)
          (D.stageTime rk l.castSucc) r
    let dxStarPad : Fin (N + 1) → ℝ := fun r ↦
      if hr : r.val < N then D.upstreamCellWidth ⟨r.val, hr⟩ else 0
    let uTildePad : Fin (N + 1) → ℝ := fun r ↦
      if hr : r.val < N then uTilde ⟨r.val, hr⟩ else 0
    let gammaM : Fin N → ℝ := fun j ↦
      xiongQiuXuGammaMax uMax dx (dxStarPad j.castSucc) D.dt (hFlux j.castSucc) (hFlux j.succ)
        (uTildePad j.castSucc)
    let gammaMin : Fin N → ℝ := fun j ↦
      xiongQiuXuGammaMin uMin dx (dxStarPad j.castSucc) D.dt (hFlux j.castSucc) (hFlux j.succ)
        (uTildePad j.castSucc)
    have hgammaM_eq : ∀ j : Fin N, gammaM j = uMax -
        firstOrderGELDGStep a dx D.dt (D.interfaceVel j.castSucc) (D.interfaceVel j.succ)
          α1 (uTilde (periodicLeftCell hN j.castSucc)) (uTilde j)
          (uTilde (periodicRightCell hN j.succ)) := fun j ↦ by
      dsimp only [gammaM, xiongQiuXuGammaMax, firstOrderGELDGStep, dxStarPad, uTildePad, hFlux]
      simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, periodicRightCell_castSucc,
        periodicLeftCell_succ, D.upstreamCellWidth_eq, hunif j]
      dsimp only [dx]; ring
    have hgammaMin_eq : ∀ j : Fin N, gammaMin j = uMin -
        firstOrderGELDGStep a dx D.dt (D.interfaceVel j.castSucc) (D.interfaceVel j.succ)
          α1 (uTilde (periodicLeftCell hN j.castSucc)) (uTilde j)
          (uTilde (periodicRightCell hN j.succ)) := fun j ↦ by
      dsimp only [gammaMin, xiongQiuXuGammaMin, firstOrderGELDGStep, dxStarPad, uTildePad, hFlux]
      simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, periodicRightCell_castSucc,
        periodicLeftCell_succ, D.upstreamCellWidth_eq, hunif j]
      dsimp only [dx]; ring
    have hlow_bnd : ∀ j : Fin N,
        firstOrderGELDGStep a dx D.dt (D.interfaceVel j.castSucc) (D.interfaceVel j.succ)
          α1 (uTilde (periodicLeftCell hN j.castSucc)) (uTilde j)
          (uTilde (periodicRightCell hN j.succ)) ∈ Icc uMin uMax := fun j ↦
      prop_mpp_firstOrder_sharp hdx_pos hdt_nonneg (hα j.castSucc) (hα j.succ) (hcfl j)
        (huTilde_bnd _) (huTilde_bnd j) (huTilde_bnd _)
    have hM_nonneg : ∀ j : Fin N, 0 ≤ gammaM j := fun j ↦ by
      rw [hgammaM_eq j]; linarith [(hlow_bnd j).2]
    have hm_nonpos : ∀ j : Fin N, gammaMin j ≤ 0 := fun j ↦ by
      rw [hgammaMin_eq j]; linarith [(hlow_bnd j).1]
    have huBarLim_bnd : ∀ j : Fin N,
        xiongQiuXuFluxLimiter hN dx D.dt uMin uMax dxStarPad uTildePad hFlux Hrk j ∈
          Icc uMin uMax := fun j ↦ by
      have hlam : 0 ≤ D.dt / dx := div_nonneg hdt_nonneg hdx_pos.le
      have hbnds := xiongQiuXuTheta_satisfies_bounds hN hlam hM_nonneg hm_nonpos
        (fun r ↦ Hrk r - hFlux r) j
      dsimp only [xiongQiuXuFluxLimiter, gammaM, gammaMin,
        xiongQiuXuGammaMax, xiongQiuXuGammaMin] at hbnds ⊢
      exact ⟨by linarith [hbnds.2], by linarith [hbnds.1]⟩
    refine ⟨fun j x hx ↦
      zhangShuRescalePoly_eval_mem_Icc (M.cellLeft_lt_cellRight j) (huBarLim_bnd j) hx, ?_⟩
    let dF : Fin (N + 1) → ℝ := fun r ↦ Hrk r - hFlux r
    let θ := xiongQiuXuTheta hN (D.dt / dx) gammaM gammaMin dF
    have hhFlux_per : hFlux (Fin.last N) = hFlux 0 := by
      simp [hFlux, D.isPeriodicVel_iff.mp hvel]
    have hHrk_per : Hrk (Fin.last N) = Hrk 0 := Finset.sum_congr rfl fun l _ ↦ by
      rw [interfaceNumFlux_periodic hN numFlux _ hvel (fun _ ↦ rfl)]
    have hθ_per : θ (Fin.last N) = θ 0 :=
      xiongQiuXuTheta_periodic hN (D.dt / dx) gammaM gammaMin dF
        (by simp [dF, hHrk_per, hhFlux_per])
    have hmodFlux_per : hFlux (Fin.last N) + θ (Fin.last N) * dF (Fin.last N) =
        hFlux 0 + θ 0 * dF 0 := by simp [dF, hhFlux_per, hHrk_per, hθ_per]
    have hcell_lhs : ∀ j : Fin N,
        (∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
            modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
              (geldgMPPLimiterStep D hN a α1 numFlux α rk k uMin uMax Un j) x) =
          D.upstreamCellWidth j * uTilde j -
            D.dt * ((hFlux j.succ + θ j.succ * dF j.succ) -
              (hFlux j.castSucc + θ j.castSucc * dF j.castSucc)) := fun j ↦ by
      rw [integral_modalEval (D.mesh.cellLeft_lt_cellRight j), ← D.mesh.cellWidth_def, hunif j]
      dsimp only [geldgMPPLimiterStep, xiongQiuXuFluxLimiter]
      rw [zhangShuRescalePoly_zero_mode]
      simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
      calc dx * ((D.upstreamCellWidth j / dx) * uTilde j -
              (D.dt / dx) * ((hFlux j.succ + θ j.succ * dF j.succ) -
                (hFlux j.castSucc + θ j.castSucc * dF j.castSucc)))
          = (dx * (D.upstreamCellWidth j / dx)) * uTilde j -
              (dx * (D.dt / dx)) * ((hFlux j.succ + θ j.succ * dF j.succ) -
                (hFlux j.castSucc + θ j.castSucc * dF j.castSucc)) := by ring
        _ = D.upstreamCellWidth j * uTilde j -
              D.dt * ((hFlux j.succ + θ j.succ * dF j.succ) -
                (hFlux j.castSucc + θ j.castSucc * dF j.castSucc)) := by
            rw [mul_div_cancel₀ _ hdx_pos.ne', mul_div_cancel₀ _ hdx_pos.ne']
    simp_rw [hcell_lhs, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htele : (∑ j : Fin N,
        ((hFlux j.succ + θ j.succ * dF j.succ) -
          (hFlux j.castSucc + θ j.castSucc * dF j.castSucc))) = 0 := by
      rw [Finset.sum_sub_distrib]
      linarith [Fin.sum_univ_succ (fun r ↦ hFlux r + θ r * dF r),
        Fin.sum_univ_castSucc (fun r ↦ hFlux r + θ r * dF r), hmodFlux_per]
    rw [htele, mul_zero, sub_zero]
    have hup_sum : (∑ j : Fin N, D.upstreamCellWidth j * uTilde j) =
        ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, uPrev x :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [uTilde]; rw [upstreamCellAverage_def, mul_inv_cancel_left₀ (hup j).ne']
    rw [hup_sum, D.sum_upstream_intervalIntegral_periodic hvel
      (periodicBrokenEval_periodic M hN Upre) (intervalIntegrable_periodicBrokenEval M hN Upre)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_cell_periodicBrokenEval M hN Upre j]
    dsimp only [Upre]
    rw [zhangShuRescalePoly_zero_mode, integral_modalEval (D.mesh.cellLeft_lt_cellRight j) (Un j),
      ← D.mesh.cellWidth_def]
  exact ⟨fun uMin uMax Un hb ↦ (hstep_props uMin uMax Un hb).1,
    fun uMin uMax Un hb ↦ (hstep_props uMin uMax Un hb).2,
    fun c ↦ cellBounded_const_eq_const D.mesh k c
      (hstep_props c c (constModalState N k c)
        (isCellBounded_constModalState D.mesh k ⟨le_rfl, le_rfl⟩)).1⟩

/-- **Concrete non-vacuous $P^2$ `sspRK3ShuOsher` intended-domain witness** for
`geldgMPPLimiterStep` on `witnessPeriodicDynMesh4` with $a = 1$, $\alpha_1 = 1$,
cell-varying $\alpha_j = 1 + j / 10$, $[u_m, u_M] = [0, 2]$, and non-constant $P^2$ data. -/
theorem geldgMPPLimiterStep_p2_sspRK3_witness :
    let D := witnessPeriodicDynMesh4
    let numFlux : ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun aVal νVal uM uP ↦ relLaxFriedrichsFlux aVal νVal 1 uM uP
    let α : Fin 4 → ℝ := fun j ↦ 1 + (j.val : ℝ) / 10
    let Un : Fin 4 → Fin 3 → ℝ := fun j m ↦
      if m.val = 0 then (if j.val % 2 = 0 then 1 / 2 else 3 / 2)
      else if m.val = 1 then 1 / 4 else 0
    let Unext := geldgMPPLimiterStep D (by decide) 1 1 numFlux α sspRK3ShuOsher 2 0 2 Un
    IsCellBounded D.mesh 2 Unext 0 2 ∧
      (∑ j : Fin 4, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Unext j) x) = 2 * Real.pi ∧
      ∀ c : ℝ,
        geldgMPPLimiterStep D (by decide) 1 1 numFlux α sspRK3ShuOsher 2 c c
          (constModalState 4 2 c) = constModalState 4 2 c := by
  intro D numFlux α Un Unext
  have hdt : D.dt = 1 / 5 := by rw [D.dt_def]; change (1 / 5 : ℝ) - 0 = 1 / 5; ring
  have hcw : ∀ j : Fin 4, D.mesh.cellWidth j = Real.pi / 2 := fun j ↦ by
    change (MeshPartition1D.uniform 0 (2 * Real.pi) 4 Real.two_pi_pos (by decide)).cellWidth j = _
    rw [MeshPartition1D.uniform_cellWidth]; ring
  have hmaxw : D.mesh.maxCellWidth = Real.pi / 2 := by
    change (MeshPartition1D.uniform 0 (2 * Real.pi) 4 Real.two_pi_pos (by decide)).maxCellWidth = _
    rw [MeshPartition1D.uniform_maxCellWidth]; ring
  have hunif : ∀ j : Fin 4, D.mesh.cellWidth j = D.mesh.maxCellWidth := fun j ↦ by
    rw [hcw j, hmaxw]
  have hvel : D.IsPeriodicVel := by rw [D.isPeriodicVel_iff]; change (1 : ℝ) = 1; rfl
  have hup : ∀ j : Fin 4, 0 < D.upstreamCellWidth j := fun j ↦ by
    rw [D.upstreamCellWidth_eq, hcw j, hdt]
    fin_cases j
    · change 0 < Real.pi / 2 + (1 - 6 / 5) * (1 / 5); norm_num; linarith [Real.two_le_pi]
    · change 0 < Real.pi / 2 + (6 / 5 - 4 / 5) * (1 / 5); positivity
    · change 0 < Real.pi / 2 + (4 / 5 - 11 / 10) * (1 / 5); norm_num; linarith [Real.two_le_pi]
    · change 0 < Real.pi / 2 + (11 / 10 - 1) * (1 / 5); positivity
  have hα : ∀ r : Fin 5, |(1 : ℝ) - D.interfaceVel r| ≤ 1 := fun r ↦ by
    fin_cases r
    · change |(1 : ℝ) - 1| ≤ 1; norm_num
    · change |(1 : ℝ) - 6 / 5| ≤ 1; norm_num
    · change |(1 : ℝ) - 4 / 5| ≤ 1; norm_num
    · change |(1 : ℝ) - 11 / 10| ≤ 1; norm_num
    · change |(1 : ℝ) - 1| ≤ 1; norm_num
  have hcfl : ∀ j : Fin 4,
      D.dt * (1 + (D.interfaceVel j.succ - D.interfaceVel j.castSucc) / 2) ≤
        D.mesh.maxCellWidth := fun j ↦ by
    rw [hdt, hmaxw]
    fin_cases j
    · change (1 / 5 : ℝ) * (1 + (6 / 5 - 1) / 2) ≤ Real.pi / 2
      norm_num; linarith [Real.two_le_pi]
    · change (1 / 5 : ℝ) * (1 + (4 / 5 - 6 / 5) / 2) ≤ Real.pi / 2
      norm_num; linarith [Real.two_le_pi]
    · change (1 / 5 : ℝ) * (1 + (11 / 10 - 4 / 5) / 2) ≤ Real.pi / 2
      norm_num; linarith [Real.two_le_pi]
    · change (1 / 5 : ℝ) * (1 + (1 - 11 / 10) / 2) ≤ Real.pi / 2
      norm_num; linarith [Real.two_le_pi]
  obtain ⟨hmpp, hmass, hdgcl⟩ :=
    geldgMPPLimiterStep_mpp_mass_dgcl D (by decide) 1 1 numFlux α sspRK3ShuOsher 2
      hunif hvel hup hα hcfl
  have hb_init : IsCellBounded D.mesh 2 Un 0 2 := by
    intro j x hx
    have hlt := D.mesh.cellLeft_lt_cellRight j
    have h1_eval : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) 1).eval x =
        (-2 * Real.sqrt 3) * ((D.mesh.cellRight j - D.mesh.cellLeft j)⁻¹ *
          (x - (D.mesh.cellLeft j + D.mesh.cellRight j) / 2)) := by
      rw [cellLegendrePoly_one_eq_smul_centeredLegendrePoly1 hlt, Polynomial.eval_mul,
        Polynomial.eval_C, eval_centeredLegendrePoly1]
    have hlin_abs : |(D.mesh.cellRight j - D.mesh.cellLeft j)⁻¹ *
        (x - (D.mesh.cellLeft j + D.mesh.cellRight j) / 2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hlt))]
      have hmid : |x - (D.mesh.cellLeft j + D.mesh.cellRight j) / 2| ≤
          (D.mesh.cellRight j - D.mesh.cellLeft j) / 2 :=
        abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      calc (D.mesh.cellRight j - D.mesh.cellLeft j)⁻¹ *
              |x - (D.mesh.cellLeft j + D.mesh.cellRight j) / 2|
          ≤ (D.mesh.cellRight j - D.mesh.cellLeft j)⁻¹ *
              ((D.mesh.cellRight j - D.mesh.cellLeft j) / 2) :=
            mul_le_mul_of_nonneg_left hmid (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
        _ = 1 / 2 := by field_simp [(sub_pos.mpr hlt).ne']
    have hsqrt_le : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    set term := (1 / 4 : ℝ) *
      (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) 1).eval x
    have hterm_abs : |term| ≤ 1 / 2 := by
      have h2s : |-2 * Real.sqrt 3| = 2 * Real.sqrt 3 := by
        rw [abs_mul]; norm_num [abs_of_nonneg (Real.sqrt_nonneg 3)]
      dsimp only [term]
      rw [h1_eval, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), h2s]
      nlinarith [abs_nonneg ((D.mesh.cellRight j - D.mesh.cellLeft j)⁻¹ *
        (x - (D.mesh.cellLeft j + D.mesh.cellRight j) / 2))]
    have heval_eq : modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x =
        (if j.val % 2 = 0 then (1 / 2 : ℝ) else 3 / 2) + term := by
      rw [modalEval_def, Fin.sum_univ_three]; simp [Un, term]
    rw [heval_eq]
    have hbounds := abs_le.mp hterm_abs
    split_ifs <;> exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩
  refine ⟨hmpp 0 2 Un hb_init, ?_, hdgcl⟩
  rw [hmass 0 2 Un hb_init]
  have hcell : ∀ j : Fin 4,
      (∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x) =
        (Real.pi / 2) * (if j.val % 2 = 0 then (1 / 2 : ℝ) else 3 / 2) := fun j ↦ by
    rw [integral_modalEval (D.mesh.cellLeft_lt_cellRight j) (Un j), ← D.mesh.cellWidth_def, hcw j]
    simp [Un]
  simp_rw [hcell]
  rw [Fin.sum_univ_four]
  norm_num; ring

end XiongQiuXuFluxLimiter

end Papers.arxiv_2102_11383

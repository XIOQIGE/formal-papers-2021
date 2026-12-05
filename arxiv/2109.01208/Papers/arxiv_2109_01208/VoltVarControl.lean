module

/- Source paper attribution (adapted work):
Title: Online Distributed Optimization in Radial Power Distribution Systems:
  Closed-Form Expressions
Authors: Rabayet Sadnan, Tom Asaki, Anamika Dubey
Source: arXiv:2109.01208 (v1), https://arxiv.org/abs/2109.01208
Copyright: Copyright (c) 2021 Rabayet Sadnan, Tom Asaki, Anamika Dubey
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Optimization.BranchFlow.SingleBranch
public import Papers.arxiv_2109_01208.NetworkModel
public import Papers.arxiv_2109_01208.VoltWattControl

/-!
# Analytical Closed-Form Solution for Volt-Var Control (VVC) and ENDiCO-CLF VVC Controller

Formalization of the Volt-Var Control (VVC) local optimization analysis and feedback-based
ENDiCO-CLF reactive dispatch from Rabayet Sadnan, Tom Asaki, and Anamika Dubey,
*Online Distributed Optimization in Radial Power Distribution Systems: Closed-Form Expressions*
(`arXiv:2109.01208v1`, Sections III-A and III-C):

1. **Problem P2, parametric linear solution, and VVC elliptic locus** (`IsP2VVCFeasible`,
   `isP1VVCFeasible_iff_isP2VVCFeasible`, `vvcLinParam`, `vvc_linear_equalities_iff`,
   `vvcConicPoly`, `vvcConicLocus`, `vvcConicCenterL`/`vvcConicCenterU`, `vvcConicAngle`,
   `vvcConicAngle_crossTerm_eq_zero`, `vvcConicQuad_rotate_eq`).
2. **Unconstrained minimum-loss dispatch** (`vvcUnboundedMinCurrent`, `vvcUnboundedMinControl`,
   `hasDerivAt_vvcApparentSq`, `mem_vvcConicLocus_unboundedMin`, `fst_ge_vvcUnboundedMinCurrent`,
   `eq_unboundedMin_iff_of_mem_vvcConicLocus`).
3. **Lossless voltage-cap quadratic, closed-form VVC dispatch, exact AC voltage cap, and source
   discrepancies** (`vvcQuadA`/`vvcQuadB`/`vvcQuadC`, `vvcVoltageUpperBound`, `vvcVoltageFarRoot`,
   `vvcClosedFormDispatch`, `vvcClampedDispatch`, `vvcExactVoltageUpperBound`,
   `isP1VVCOptimal_exactDispatch`, `vvcClosedFormDispatch_below_lower_witness`,
   `vvcConicAngle_radicand_neg_witness`, `p1VVC_exact_optimal_witness`).
4. **Online feedback-based ENDiCO-CLF VVC controller (Algorithm 1)** (`endicoCLFVVCDispatch`,
   `endicoCLFVVCDispatch_congr_local`, `endicoCLF_vvc_stationary_exactness`).

## Main declarations

- `Papers.arxiv_2109_01208.IsP2VVCFeasible`, `isP1VVCFeasible_iff_isP2VVCFeasible`,
  `vvcLinParam`, `vvc_linear_equalities_iff`, `vvcConicPoly`, `vvcConicLocus`,
  `vvcConicPoly_eq_singleBranchConicPoly`, `vvcConicLocus_eq_singleBranchConicLocus`,
  `vvcConicPoly_eq_quad`, `vvcConicDiscriminant_neg`, `isCompact_vvcConicLocus`,
  `convex_vvcConicSublevel`, `nonempty_vvcConicLocus_iff`, `vvcConicCenterL`, `vvcConicCenterU`,
  `vvcConicCenter_eq_conicQuotient`, `vvcConicAngle`, `vvcConicAngle_crossTerm_eq_zero`,
  `vvcConicQuad_rotate_eq`.
- `vvcUnboundedMinCurrent`, `vvcUnboundedMinControl`, `hasDerivAt_vvcApparentSq`,
  `mem_vvcConicLocus_unboundedMin`, `fst_ge_vvcUnboundedMinCurrent`,
  `eq_unboundedMin_iff_of_mem_vvcConicLocus`.
- `vvcQuadA`, `vvcQuadB`, `vvcQuadC`, `vvcVoltageUpperBound`, `vvcVoltageFarRoot`,
  `vvcClosedFormDispatch`, `vvcClampedDispatch`, `vvc_lossless_voltage_le_iff_quad`,
  `vvc_quad_nonneg_iff_le_or_ge`, `vvcExactQuadA`, `vvcExactQuadB`, `vvcExactQuadC`,
  `vvcExactVoltageUpperBound`, `vvcExactVoltageFarRoot`, `vvc_exact_voltage_le_iff_quad`,
  `isP1VVCOptimal_exactDispatch`, `vvcExactVoltageUpperBound_le_vvcVoltageUpperBound`,
  `vvcConicAngle_radicand_neg_witness`, `vvcClosedFormDispatch_below_lower_witness`,
  `p1VVC_exact_optimal_witness`.
- `endicoCLFVVCDispatch`, `endicoCLFVVCDispatch_congr_local`,
  `endicoCLF_vvc_stationary_exactness`.

## Source correspondence

Anchored to `SGC2021.tex` (`arXiv:2109.01208v1`):
- Section III-A, Problem P2 (`\label{gen_opf}`, `\label{gen_nonlin1}`--`\label{gen_nonlin5}`) and
  Equation (8): `IsP2VVCFeasible`, `isP1VVCFeasible_iff_isP2VVCFeasible`,
  `vvcLinParam`, `vvc_linear_equalities_iff`.
- Section III-A, Equations (9a)--(11b): `vvcConicPoly`, `vvcConicLocus`, `vvcConicPoly_eq_quad`,
  `vvcConicDiscriminant_neg`, `isCompact_vvcConicLocus`, `convex_vvcConicSublevel`,
  `nonempty_vvcConicLocus_iff`, `vvcConicCenterL`, `vvcConicCenterU`,
  `vvcConicCenter_eq_conicQuotient`, `vvcConicAngle`, `vvcConicAngle_crossTerm_eq_zero`,
  `vvcConicQuad_rotate_eq`.
- Section III-A, Equations (12)--(14):
  `vvcUnboundedMinCurrent`, `vvcUnboundedMinControl`, `hasDerivAt_vvcApparentSq`,
  `mem_vvcConicLocus_unboundedMin`, `fst_ge_vvcUnboundedMinCurrent`,
  `eq_unboundedMin_iff_of_mem_vvcConicLocus`.
- Section III-A, Equations (15)--(16): `vvcQuadA`, `vvcQuadB`,
  `vvcQuadC`, `vvcVoltageUpperBound`, `vvcVoltageFarRoot`, `vvcClosedFormDispatch`,
  `vvcClampedDispatch`, `vvc_lossless_voltage_le_iff_quad`, `vvc_quad_nonneg_iff_le_or_ge`,
  `vvcExactVoltageUpperBound`, `isP1VVCOptimal_exactDispatch`.
- Section III-C, Algorithm 1: `endicoCLFVVCDispatch`,
  `endicoCLFVVCDispatch_congr_local`, `endicoCLF_vvc_stationary_exactness`.

## Formalization Notes

1. Eq. (10) writes $\sqrt{(z^2 - 1) + 4z_2^2}$ without squaring $(z^2 - 1)$,
   making the radicand negative for small distribution impedances
   (`vvcConicAngle_radicand_neg_witness`); the principal-axis diagonalization requires
   $\sqrt{(z^2 - 1)^2 + 4z_2^2}$ (`vvcConicAngle_crossTerm_eq_zero`).
2. Eq. (16) omits $l_5 = -\sqrt{S_{DRj}^2 - p_{Dj}^2}$ from Eq. (2), yielding infeasible
dispatches when $x_5^* < l_5$
   (`vvcClosedFormDispatch_below_lower_witness`).
3. Eq. (15) uses $x_4 \approx (P^2 + (Q - x_5)^2)/V$, underestimating voltage rise
   for $V < u_3$; $P^2 + (Q - x_5)^2 = v_j l_{ij}$ yields `vvcExactVoltageUpperBound`.
-/

@[expose] public section

namespace Papers.arxiv_2109_01208

/-! ### 1. Problem P2, Parametric Linear Solution, and VVC Elliptic Locus -/

section ProblemP2AndEllipse

/-- Reduced five-variable feasibility predicate for VVC Problem P2 on `x : Fin 5 → ℝ`, with
constants `P = vvcAggActive pChildSum pLoad pDER`, `Q = aggReactive qChildSum qLoad`,
`V = vParent`, `z1 = r`, `z2 = xImp`, and box bounds `l ≤ x ≤ u`. -/
def IsP2VVCFeasible (P Q V z1 z2 : ℝ) (l u x : Fin 5 → ℝ) : Prop :=
  x 0 = z1 * x 3 + P ∧ x 1 = z2 * x 3 + Q - x 4 ∧
    x 2 = V - 2 * (z1 * x 0 + z2 * x 1) + (z1 ^ 2 + z2 ^ 2) * x 3 ∧
    V * x 3 = (x 0) ^ 2 + (x 1) ^ 2 ∧ ∀ k : Fin 5, l k ≤ x k ∧ x k ≤ u k
theorem isP2VVCFeasible_def (P Q V z1 z2 : ℝ) (l u x : Fin 5 → ℝ) :
    IsP2VVCFeasible P Q V z1 z2 l u x =
      (x 0 = z1 * x 3 + P ∧ x 1 = z2 * x 3 + Q - x 4 ∧
        x 2 = V - 2 * (z1 * x 0 + z2 * x 1) + (z1 ^ 2 + z2 ^ 2) * x 3 ∧
        V * x 3 = (x 0) ^ 2 + (x 1) ^ 2 ∧ ∀ k : Fin 5, l k ≤ x k ∧ x k ≤ u k) := rfl
@[simp, grind =] theorem isP2VVCFeasible_iff (P Q V z1 z2 : ℝ) (l u x : Fin 5 → ℝ) :
    IsP2VVCFeasible P Q V z1 z2 l u x ↔
      x 0 = z1 * x 3 + P ∧ x 1 = z2 * x 3 + Q - x 4 ∧
        x 2 = V - 2 * (z1 * x 0 + z2 * x 1) + (z1 ^ 2 + z2 ^ 2) * x 3 ∧
        V * x 3 = (x 0) ^ 2 + (x 1) ^ 2 ∧ ∀ k : Fin 5, l k ≤ x k ∧ x k ≤ u k := .rfl

/-- Exact equivalence between Problem P1 VVC feasibility `IsP1VVCFeasible` and Problem P2
feasibility `IsP2VVCFeasible` when `0 < vParent`, `0 ≤ sDR`, `|pDER| ≤ sDR`, and the box bounds
`l, u` match `(vMin, vMax)`, `[0, iRated ^ 2]`, `[-vvcReactiveLimit sDR pDER,
vvcReactiveLimit sDR pDER]` on components `2, 3, 4` and enclose `√(vParent * iRated ^ 2)` on
components `0, 1`. -/
theorem isP1VVCFeasible_iff_isP2VVCFeasible
    {r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated B : ℝ}
    (hv : 0 < vParent) (hs : 0 ≤ sDR) (hp : |pDER| ≤ sDR) (hB : 0 ≤ B)
    (hBi : vParent * iRated ^ 2 ≤ B ^ 2) (x : Fin 5 → ℝ) :
    IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated x ↔
      IsP2VVCFeasible (vvcAggActive pChildSum pLoad pDER) (aggReactive qChildSum qLoad)
        vParent r xImp
        ![-B, -B, vMin, 0, -vvcReactiveLimit sDR pDER]
        ![B, B, vMax, iRated ^ 2, vvcReactiveLimit sDR pDER] x := by
  rw [isP1VVCFeasible_iff_p2, isP2VVCFeasible_iff, isVVCInverterFeasible_iff]
  constructor
  · rintro ⟨-, hx0, hx1, hx2, hac, hv_lo, hv_hi, hl_hi, -, -, hq_lo, hq_hi⟩
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 ≤ B ^ 2 := by
      calc (x 0) ^ 2 + (x 1) ^ 2 = vParent * x 3 := hac.symm
        _ ≤ vParent * iRated ^ 2 := mul_le_mul_of_nonneg_left hl_hi hv.le
        _ ≤ B ^ 2 := hBi
    have hx0_abs : |x 0| ≤ B :=
      (sq_le_sq₀ (abs_nonneg _) hB).mp (by nlinarith [sq_abs (x 0), sq_nonneg (x 1)])
    have hx1_abs : |x 1| ≤ B :=
      (sq_le_sq₀ (abs_nonneg _) hB).mp (by nlinarith [sq_abs (x 1), sq_nonneg (x 0)])
    have hx3_lo : 0 ≤ x 3 :=
      nonneg_of_mul_nonneg_right (hac.symm ▸ add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))) hv
    refine ⟨hx0, hx1, hx2, hac, fun k ↦ ?_⟩
    fin_cases k <;> simp [abs_le.mp hx0_abs, abs_le.mp hx1_abs, hv_lo, hv_hi, hx3_lo, hl_hi,
      hq_lo, hq_hi]
  · rintro ⟨hx0, hx1, hx2, hac, hbox⟩
    have h2 := hbox 2; have h3 := hbox 3; have h4 := hbox 4
    simp only [Matrix.cons_val] at h2 h3 h4
    exact ⟨hv, hx0, hx1, hx2, hac, h2.1, h2.2, h3.2, hs, hp, h4.1, h4.2⟩

/-- Parametric linear solution `x(x4, x5)` for the affine equalities of Problem P2 (Eq. (8)). -/
def vvcLinParam (P Q V z1 z2 x4 x5 : ℝ) : Fin 5 → ℝ :=
  ![P + z1 * x4, Q + z2 * x4 - x5,
    V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * x4 + 2 * z2 * x5, x4, x5]
theorem vvcLinParam_def (P Q V z1 z2 x4 x5 : ℝ) : vvcLinParam P Q V z1 z2 x4 x5 =
    ![P + z1 * x4, Q + z2 * x4 - x5,
      V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * x4 + 2 * z2 * x5, x4, x5] := rfl
@[simp, grind =] theorem vvcLinParam_zero (P Q V z1 z2 x4 x5 : ℝ) :
    vvcLinParam P Q V z1 z2 x4 x5 0 = P + z1 * x4 := rfl
@[simp, grind =] theorem vvcLinParam_one (P Q V z1 z2 x4 x5 : ℝ) :
    vvcLinParam P Q V z1 z2 x4 x5 1 = Q + z2 * x4 - x5 := rfl
@[simp, grind =] theorem vvcLinParam_two (P Q V z1 z2 x4 x5 : ℝ) :
    vvcLinParam P Q V z1 z2 x4 x5 2 =
      V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * x4 + 2 * z2 * x5 := rfl
@[simp, grind =] theorem vvcLinParam_three (P Q V z1 z2 x4 x5 : ℝ) :
    vvcLinParam P Q V z1 z2 x4 x5 3 = x4 := rfl
@[simp, grind =] theorem vvcLinParam_four (P Q V z1 z2 x4 x5 : ℝ) :
    vvcLinParam P Q V z1 z2 x4 x5 4 = x5 := rfl

/-- Exact equivalence between the three linear constraints of Problem P2 and the parametric
representation `x = vvcLinParam P Q V z1 z2 (x 3) (x 4)`. -/
theorem vvc_linear_equalities_iff (P Q V z1 z2 : ℝ) (x : Fin 5 → ℝ) :
    (x 0 = z1 * x 3 + P ∧ x 1 = z2 * x 3 + Q - x 4 ∧
        x 2 = V - 2 * (z1 * x 0 + z2 * x 1) + (z1 ^ 2 + z2 ^ 2) * x 3) ↔
      x = vvcLinParam P Q V z1 z2 (x 3) (x 4) := by
  constructor
  · rintro ⟨hx0, hx1, hx2⟩; funext k; fin_cases k
    · change x 0 = vvcLinParam P Q V z1 z2 (x 3) (x 4) 0; rw [vvcLinParam_zero]; linarith
    · change x 1 = vvcLinParam P Q V z1 z2 (x 3) (x 4) 1; rw [vvcLinParam_one]; linarith
    · change x 2 = vvcLinParam P Q V z1 z2 (x 3) (x 4) 2
      rw [vvcLinParam_two, hx2, hx0, hx1]; ring
    · rfl
    · rfl
  · intro hx; rw [hx, vvcLinParam_zero, vvcLinParam_one, vvcLinParam_two, vvcLinParam_three,
      vvcLinParam_four]; exact ⟨by ring, by ring, by ring⟩

/-- Planar AC-exact conic polynomial `(P + z1 * x4) ^ 2 + (Q + z2 * x4 - x5) ^ 2 - V * x4` for
VVC Problem P2 (Eqs. (9a)--(9b)). -/
def vvcConicPoly (P Q V z1 z2 x4 x5 : ℝ) : ℝ :=
  (P + z1 * x4) ^ 2 + (Q + z2 * x4 - x5) ^ 2 - V * x4
theorem vvcConicPoly_def (P Q V z1 z2 x4 x5 : ℝ) : vvcConicPoly P Q V z1 z2 x4 x5 =
    (P + z1 * x4) ^ 2 + (Q + z2 * x4 - x5) ^ 2 - V * x4 := rfl

/-- Identification of `vvcConicPoly` with `Optimization.singleBranchConicPoly`. -/
theorem vvcConicPoly_eq_singleBranchConicPoly (P Q V z1 z2 x4 x5 : ℝ) :
    vvcConicPoly P Q V z1 z2 x4 x5 =
      Optimization.singleBranchConicPoly P Q V z1 z2 x4 x5 := by
  rw [vvcConicPoly_def, Optimization.singleBranchConicPoly_def]; ring

/-- Expanded planar conic form `A * x4 ^ 2 + B * x4 * x5 + C * x5 ^ 2 + D * x4 + E * x5 + F` of
`vvcConicPoly` (Eq. (9b)). -/
theorem vvcConicPoly_eq_quad (P Q V z1 z2 x4 x5 : ℝ) :
    vvcConicPoly P Q V z1 z2 x4 x5 =
      (z1 ^ 2 + z2 ^ 2) * x4 ^ 2 + (-2 * z2) * x4 * x5 + x5 ^ 2 +
        (2 * P * z1 + 2 * Q * z2 - V) * x4 + (-2 * Q) * x5 + (P ^ 2 + Q ^ 2) := by
  rw [vvcConicPoly_eq_singleBranchConicPoly]
  exact Optimization.singleBranchConicPoly_eq_quad P Q V z1 z2 x4 x5

/-- Planar AC-exact solution locus for VVC Problem P2. -/
def vvcConicLocus (P Q V z1 z2 : ℝ) : Set (ℝ × ℝ) :=
  {x45 | vvcConicPoly P Q V z1 z2 x45.1 x45.2 = 0}
theorem vvcConicLocus_def (P Q V z1 z2 : ℝ) : vvcConicLocus P Q V z1 z2 =
    {x45 | vvcConicPoly P Q V z1 z2 x45.1 x45.2 = 0} := rfl
@[simp, grind =] theorem mem_vvcConicLocus_iff {P Q V z1 z2 : ℝ} {x45 : ℝ × ℝ} :
    x45 ∈ vvcConicLocus P Q V z1 z2 ↔ vvcConicPoly P Q V z1 z2 x45.1 x45.2 = 0 := .rfl

/-- Identification of `vvcConicLocus` with `Optimization.singleBranchConicLocus`. -/
theorem vvcConicLocus_eq_singleBranchConicLocus (P Q V z1 z2 : ℝ) :
    vvcConicLocus P Q V z1 z2 = Optimization.singleBranchConicLocus P Q V z1 z2 := by
  ext ⟨x4, x5⟩
  rw [mem_vvcConicLocus_iff, Optimization.mem_singleBranchConicLocus_iff,
    vvcConicPoly_eq_singleBranchConicPoly]

/-- Negative conic discriminant `-4 * z1 ^ 2 < 0` establishing elliptic type when `z1 ≠ 0`. -/
theorem vvcConicDiscriminant_neg {z1 : ℝ} (hz1 : z1 ≠ 0) (z2 : ℝ) :
    Optimization.singleBranchConicDiscriminant z1 z2 < 0 :=
  Optimization.singleBranchConicDiscriminant_neg hz1 z2

/-- Compactness of `vvcConicLocus P Q V z1 z2` in `ℝ × ℝ` when `z1 ≠ 0`. -/
theorem isCompact_vvcConicLocus {z1 : ℝ} (hz1 : z1 ≠ 0) (P Q V z2 : ℝ) :
    IsCompact (vvcConicLocus P Q V z1 z2) := by
  rw [vvcConicLocus_eq_singleBranchConicLocus]
  exact Optimization.isCompact_singleBranchConicLocus hz1 P Q V z2

/-- Convexity of the SOCP sublevel set `{x45 | vvcConicPoly P Q V z1 z2 x45.1 x45.2 ≤ 0}`. -/
theorem convex_vvcConicSublevel (P Q V z1 z2 : ℝ) :
    Convex ℝ {x45 : ℝ × ℝ | vvcConicPoly P Q V z1 z2 x45.1 x45.2 ≤ 0} := by
  simpa only [vvcConicPoly_eq_singleBranchConicPoly] using
    Optimization.convex_singleBranchConicSublevel P Q V z1 z2

/-- Exact solvability criterion for the VVC ellipse when `z1 ≠ 0` and `0 < V`: `vvcConicLocus` is
nonempty if and only if `4 * P * z1 ≤ V`. -/
theorem nonempty_vvcConicLocus_iff {z1 : ℝ} (hz1 : z1 ≠ 0) {V : ℝ} (hV : 0 < V) (P Q z2 : ℝ) :
    (vvcConicLocus P Q V z1 z2).Nonempty ↔ 4 * P * z1 ≤ V := by
  rw [vvcConicLocus_eq_singleBranchConicLocus]
  exact Optimization.nonempty_singleBranchConicLocus_iff hz1 hV Q z2

/-- Current coordinate `(V - 2 * P * z1) / (2 * z1 ^ 2)` of the center of `vvcConicLocus`
(Eq. (11a)). -/
noncomputable def vvcConicCenterL (P V z1 : ℝ) : ℝ :=
  Optimization.singleBranchConicCenterL P V z1
theorem vvcConicCenterL_def (P V z1 : ℝ) :
    vvcConicCenterL P V z1 = (V - 2 * P * z1) / (2 * z1 ^ 2) := rfl

/-- Reactive-power coordinate `(V * z2 + 2 * Q * z1 ^ 2 - 2 * P * z1 * z2) / (2 * z1 ^ 2)` of the
center of `vvcConicLocus` (Eq. (11b)). -/
noncomputable def vvcConicCenterU (P Q V z1 z2 : ℝ) : ℝ :=
  Optimization.singleBranchConicCenterU P Q V z1 z2
theorem vvcConicCenterU_def (P Q V z1 z2 : ℝ) : vvcConicCenterU P Q V z1 z2 =
    (V * z2 + 2 * Q * z1 ^ 2 - 2 * P * z1 * z2) / (2 * z1 ^ 2) := rfl

/-- Affine relation `x_5^0 = Q + z2 * x_4^0` between the VVC ellipse center coordinates. -/
theorem vvcConicCenterU_eq {z1 : ℝ} (hz1 : z1 ≠ 0) (P Q V z2 : ℝ) :
    vvcConicCenterU P Q V z1 z2 = Q + z2 * vvcConicCenterL P V z1 :=
  Optimization.singleBranchConicCenterU_eq hz1 P Q V z2

/-- Cramer quotient characterization of the VVC ellipse center `(x_4^0, x_5^0)` for `z1 ≠ 0`
(Eqs. (11a)--(11b)). -/
theorem vvcConicCenter_eq_conicQuotient {z1 : ℝ} (hz1 : z1 ≠ 0) (P Q V z2 : ℝ) :
    let A := z1 ^ 2 + z2 ^ 2; let B := -2 * z2; let C : ℝ := 1
    let D := 2 * P * z1 + 2 * Q * z2 - V; let E := -2 * Q
    vvcConicCenterL P V z1 = (2 * C * D - B * E) / (B ^ 2 - 4 * A * C) ∧
      vvcConicCenterU P Q V z1 z2 = (2 * A * E - B * D) / (B ^ 2 - 4 * A * C) :=
  Optimization.singleBranchConicCenter_eq_conicQuotient hz1 P Q V z2

/-- Principal-axis rotation angle `θ` of the VVC ellipse with squared discriminant
`((z1 ^ 2 + z2 ^ 2) - 1) ^ 2 + 4 * z2 ^ 2` (corrected Eq. (10)). -/
noncomputable def vvcConicAngle (z1 z2 : ℝ) : ℝ :=
  Optimization.singleBranchConicAngle z1 z2
theorem vvcConicAngle_def (z1 z2 : ℝ) :
    vvcConicAngle z1 z2 = Real.arctan (-(1 / (2 * z2)) *
      (1 - (z1 ^ 2 + z2 ^ 2) - Real.sqrt (((z1 ^ 2 + z2 ^ 2) - 1) ^ 2 + 4 * z2 ^ 2))) := rfl

/-- Vanishing of the principal-axis trigonometric cross-term at `vvcConicAngle z1 z2` for `z2 ≠ 0`.
-/
theorem vvcConicAngle_crossTerm_eq_zero {z2 : ℝ} (hz2 : z2 ≠ 0) (z1 : ℝ) :
    (1 - (z1 ^ 2 + z2 ^ 2)) * Real.sin (2 * vvcConicAngle z1 z2) +
      (-2 * z2) * Real.cos (2 * vvcConicAngle z1 z2) = 0 :=
  Optimization.singleBranchConicAngle_crossTerm_eq_zero hz2 z1

/-- Orthogonal principal-axis diagonalization of `(z1 ^ 2 + z2 ^ 2) * x4 ^ 2 - 2 * z2 * x4 * x5 +
x5 ^ 2` at `θ = vvcConicAngle z1 z2` when `z2 ≠ 0`. -/
theorem vvcConicQuad_rotate_eq {z2 : ℝ} (hz2 : z2 ≠ 0) (z1 ξ η : ℝ) :
    let θ := vvcConicAngle z1 z2
    let x4 := ξ * Real.cos θ - η * Real.sin θ
    let x5 := ξ * Real.sin θ + η * Real.cos θ
    (z1 ^ 2 + z2 ^ 2) * x4 ^ 2 + (-2 * z2) * x4 * x5 + x5 ^ 2 =
      ((z1 ^ 2 + z2 ^ 2) * Real.cos θ ^ 2 - 2 * z2 * Real.sin θ * Real.cos θ + Real.sin θ ^ 2) *
          ξ ^ 2 +
        ((z1 ^ 2 + z2 ^ 2) * Real.sin θ ^ 2 + 2 * z2 * Real.sin θ * Real.cos θ + Real.cos θ ^ 2) *
          η ^ 2 :=
  Optimization.singleBranchConicQuad_rotate_eq hz2 z1 ξ η

end ProblemP2AndEllipse

/-! ### 2. Unconstrained Minimum-Loss Dispatch -/

section UnboundedMinLoss

/-- Unconstrained minimum squared current `x_4^{unb*}` on `vvcConicLocus` (Eq. (14)). -/
noncomputable def vvcUnboundedMinCurrent (P V z1 : ℝ) : ℝ :=
  Optimization.singleBranchMinCurrent P V z1
theorem vvcUnboundedMinCurrent_def (P V z1 : ℝ) : vvcUnboundedMinCurrent P V z1 =
    (V - 2 * P * z1 - Real.sqrt (V ^ 2 - 4 * V * P * z1)) / (2 * z1 ^ 2) := rfl

/-- Unconstrained minimum-loss reactive dispatch `x_5^{unb*} = Q + z2 * x_4^{unb*}` (Eq. (13)). -/
noncomputable def vvcUnboundedMinControl (P Q V z1 z2 : ℝ) : ℝ :=
  Optimization.singleBranchMinControl P Q V z1 z2
theorem vvcUnboundedMinControl_def (P Q V z1 z2 : ℝ) :
    vvcUnboundedMinControl P Q V z1 z2 = Q + z2 * vvcUnboundedMinCurrent P V z1 := rfl

/-- First-order derivative `-2 * (Q + z2 * x4 - x5)` of `(P + z1 * x4) ^ 2 + (Q + z2 * x4 - x5) ^ 2`
with respect to `x5` (Eq. (12)). -/
theorem hasDerivAt_vvcApparentSq (P Q z1 z2 x4 x5 : ℝ) :
    HasDerivAt (fun u ↦ (P + z1 * x4) ^ 2 + (Q + z2 * x4 - u) ^ 2)
      (-2 * (Q + z2 * x4 - x5)) x5 :=
  Optimization.hasDerivAt_singleBranchConicPoly_u P Q z1 z2 x4 x5

/-- Stationarity equivalence `-2 * (Q + z2 * x4 - x5) = 0 ↔ x5 = Q + z2 * x4` (Eqs. (12)--(13)). -/
theorem vvcApparentSq_deriv_eq_zero_iff (Q z2 x4 x5 : ℝ) :
    -2 * (Q + z2 * x4 - x5) = 0 ↔ x5 = Q + z2 * x4 := by
  constructor <;> intro h <;> linarith

/-- Nonnegativity of `vvcUnboundedMinCurrent P V z1` when `z1 ≠ 0`, `0 < V`, and `4 * P * z1 ≤ V`.
-/
theorem vvcUnboundedMinCurrent_nonneg {P V z1 : ℝ} (hz1 : z1 ≠ 0) (hV : 0 < V)
    (hfeas : 4 * P * z1 ≤ V) : 0 ≤ vvcUnboundedMinCurrent P V z1 :=
  Optimization.singleBranchMinCurrent_nonneg hz1 hV hfeas

/-- Membership of `(vvcUnboundedMinCurrent P V z1, vvcUnboundedMinControl P Q V z1 z2)` in
`vvcConicLocus P Q V z1 z2` whenever `z1 ≠ 0`, `0 < V`, and `4 * P * z1 ≤ V`. -/
theorem mem_vvcConicLocus_unboundedMin {P V z1 : ℝ} (hz1 : z1 ≠ 0) (hV : 0 < V)
    (hfeas : 4 * P * z1 ≤ V) (Q z2 : ℝ) :
    (vvcUnboundedMinCurrent P V z1, vvcUnboundedMinControl P Q V z1 z2) ∈
      vvcConicLocus P Q V z1 z2 := by
  rw [vvcConicLocus_eq_singleBranchConicLocus]
  exact Optimization.mem_singleBranchConicLocus_min hz1 hV hfeas Q z2

/-- Global lower bound `vvcUnboundedMinCurrent P V z1 ≤ x45.1` across `vvcConicLocus P Q V z1 z2`
when `z1 ≠ 0`. -/
theorem fst_ge_vvcUnboundedMinCurrent {P Q V z1 z2 : ℝ} (hz1 : z1 ≠ 0) {x45 : ℝ × ℝ}
    (hx : x45 ∈ vvcConicLocus P Q V z1 z2) : vvcUnboundedMinCurrent P V z1 ≤ x45.1 := by
  rw [vvcConicLocus_eq_singleBranchConicLocus] at hx
  exact Optimization.singleBranchMinCurrent_le hz1 hx

/-- Uniqueness of the unconstrained minimum-loss point on `vvcConicLocus P Q V z1 z2` for `z1 ≠ 0`.
-/
theorem eq_unboundedMin_iff_of_mem_vvcConicLocus {P Q V z1 z2 : ℝ} (hz1 : z1 ≠ 0) {x45 : ℝ × ℝ}
    (hx : x45 ∈ vvcConicLocus P Q V z1 z2) :
    x45.1 = vvcUnboundedMinCurrent P V z1 ↔
      x45 = (vvcUnboundedMinCurrent P V z1, vvcUnboundedMinControl P Q V z1 z2) := by
  rw [vvcConicLocus_eq_singleBranchConicLocus] at hx
  exact Optimization.eq_min_iff_of_mem_singleBranchConicLocus hz1 hx

end UnboundedMinLoss

/-! ### 3. Lossless Voltage-Cap Quadratic, Closed-Form VVC Dispatch, and Exact AC Cap -/

section VoltageCapAndClosedForm

/-- Leading quadratic coefficient `(z1 ^ 2 + z2 ^ 2) / (2 * z2 * V)` in Eq. (15). -/
noncomputable def vvcQuadA (z1 z2 V : ℝ) : ℝ := (z1 ^ 2 + z2 ^ 2) / (2 * z2 * V)
theorem vvcQuadA_def (z1 z2 V : ℝ) :
    vvcQuadA z1 z2 V = (z1 ^ 2 + z2 ^ 2) / (2 * z2 * V) := rfl

/-- Linear quadratic coefficient `-(((z1 ^ 2 + z2 ^ 2) * Q) / (z2 * V) + 1)` in Eq. (15). -/
noncomputable def vvcQuadB (z1 z2 Q V : ℝ) : ℝ := -(((z1 ^ 2 + z2 ^ 2) * Q) / (z2 * V) + 1)
theorem vvcQuadB_def (z1 z2 Q V : ℝ) :
    vvcQuadB z1 z2 Q V = -(((z1 ^ 2 + z2 ^ 2) * Q) / (z2 * V) + 1) := rfl

/-- Constant quadratic coefficient in the lossless VVC voltage upper-bound inequality (Eq. (15)). -/
noncomputable def vvcQuadC (z1 z2 P Q V u3 : ℝ) : ℝ :=
  Q + (z1 / z2) * P + (1 / (2 * z2)) * (u3 - V) +
    ((z1 ^ 2 + z2 ^ 2) / (2 * z2 * V)) * (P ^ 2 + Q ^ 2)
theorem vvcQuadC_def (z1 z2 P Q V u3 : ℝ) :
    vvcQuadC z1 z2 P Q V u3 = Q + (z1 / z2) * P + (1 / (2 * z2)) * (u3 - V) +
      ((z1 ^ 2 + z2 ^ 2) / (2 * z2 * V)) * (P ^ 2 + Q ^ 2) := rfl

/-- Near voltage-cap root `x_5^{vub} = (-b1 - √(b1 ^ 2 - 4 * a1 * c1)) / (2 * a1)` of Eq. (15). -/
noncomputable def vvcVoltageUpperBound (z1 z2 P Q V u3 : ℝ) : ℝ :=
  (-vvcQuadB z1 z2 Q V - Real.sqrt ((vvcQuadB z1 z2 Q V) ^ 2 -
    4 * vvcQuadA z1 z2 V * vvcQuadC z1 z2 P Q V u3)) / (2 * vvcQuadA z1 z2 V)
theorem vvcVoltageUpperBound_def (z1 z2 P Q V u3 : ℝ) :
    vvcVoltageUpperBound z1 z2 P Q V u3 = (-vvcQuadB z1 z2 Q V -
      Real.sqrt ((vvcQuadB z1 z2 Q V) ^ 2 - 4 * vvcQuadA z1 z2 V * vvcQuadC z1 z2 P Q V u3)) /
      (2 * vvcQuadA z1 z2 V) := rfl

/-- Far voltage-cap root `(-b1 + √(b1 ^ 2 - 4 * a1 * c1)) / (2 * a1)` of Eq. (15). -/
noncomputable def vvcVoltageFarRoot (z1 z2 P Q V u3 : ℝ) : ℝ :=
  (-vvcQuadB z1 z2 Q V + Real.sqrt ((vvcQuadB z1 z2 Q V) ^ 2 -
    4 * vvcQuadA z1 z2 V * vvcQuadC z1 z2 P Q V u3)) / (2 * vvcQuadA z1 z2 V)
theorem vvcVoltageFarRoot_def (z1 z2 P Q V u3 : ℝ) :
    vvcVoltageFarRoot z1 z2 P Q V u3 = (-vvcQuadB z1 z2 Q V +
      Real.sqrt ((vvcQuadB z1 z2 Q V) ^ 2 - 4 * vvcQuadA z1 z2 V * vvcQuadC z1 z2 P Q V u3)) /
      (2 * vvcQuadA z1 z2 V) := rfl

/-- Closed-form VVC reactive-power dispatch `min {x_5^{unb*}, x_5^{vub}, u_5}` (Eq. (16)). -/
noncomputable def vvcClosedFormDispatch (z1 z2 P Q V u3 u5 : ℝ) : ℝ :=
  min (vvcUnboundedMinControl P Q V z1 z2) (min (vvcVoltageUpperBound z1 z2 P Q V u3) u5)
theorem vvcClosedFormDispatch_def (z1 z2 P Q V u3 u5 : ℝ) :
    vvcClosedFormDispatch z1 z2 P Q V u3 u5 =
      min (vvcUnboundedMinControl P Q V z1 z2) (min (vvcVoltageUpperBound z1 z2 P Q V u3) u5) := rfl

/-- Lower- and upper-clamped VVC reactive dispatch `max l5 (vvcClosedFormDispatch ...)` enforcing
the symmetric DER reactive bound `l5 = -u5` from Eq. (2). -/
noncomputable def vvcClampedDispatch (z1 z2 P Q V u3 l5 u5 : ℝ) : ℝ :=
  max l5 (vvcClosedFormDispatch z1 z2 P Q V u3 u5)
theorem vvcClampedDispatch_def (z1 z2 P Q V u3 l5 u5 : ℝ) :
    vvcClampedDispatch z1 z2 P Q V u3 l5 u5 =
      max l5 (vvcClosedFormDispatch z1 z2 P Q V u3 u5) := rfl

/-- `vvcClosedFormDispatch` never exceeds `vvcUnboundedMinControl`. -/
theorem vvcClosedFormDispatch_le_unbounded (z1 z2 P Q V u3 u5 : ℝ) :
    vvcClosedFormDispatch z1 z2 P Q V u3 u5 ≤ vvcUnboundedMinControl P Q V z1 z2 := min_le_left _ _

/-- `vvcClosedFormDispatch` never exceeds `vvcVoltageUpperBound`. -/
theorem vvcClosedFormDispatch_le_vub (z1 z2 P Q V u3 u5 : ℝ) :
    vvcClosedFormDispatch z1 z2 P Q V u3 u5 ≤ vvcVoltageUpperBound z1 z2 P Q V u3 :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- `vvcClosedFormDispatch` never exceeds `u5`. -/
theorem vvcClosedFormDispatch_le_cap (z1 z2 P Q V u3 u5 : ℝ) :
    vvcClosedFormDispatch z1 z2 P Q V u3 u5 ≤ u5 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- `vvcClampedDispatch` always satisfies `l5 ≤ vvcClampedDispatch ...`. -/
theorem le_vvcClampedDispatch (z1 z2 P Q V u3 l5 u5 : ℝ) :
    l5 ≤ vvcClampedDispatch z1 z2 P Q V u3 l5 u5 := le_max_left _ _

/-- `vvcClampedDispatch` never exceeds `u5` whenever `l5 ≤ u5`. -/
theorem vvcClampedDispatch_le_cap {l5 u5 : ℝ} (hlu : l5 ≤ u5) (z1 z2 P Q V u3 : ℝ) :
    vvcClampedDispatch z1 z2 P Q V u3 l5 u5 ≤ u5 :=
  max_le hlu (vvcClosedFormDispatch_le_cap z1 z2 P Q V u3 u5)

/-- Active-reactive duality identity connecting `vvcVoltageUpperBound z1 z2 P Q V u3` to
`vwcVoltageUpperBound z2 z1 Q P V u3`. -/
theorem vvcVoltageUpperBound_eq_vwc (z1 z2 P Q V u3 : ℝ) :
    vvcVoltageUpperBound z1 z2 P Q V u3 = vwcVoltageUpperBound z2 z1 Q P V u3 := by
  rw [vvcVoltageUpperBound_def, vwcVoltageUpperBound_def, vvcQuadA_def, vvcQuadB_def,
    vvcQuadC_def, vwcQuadA_def, vwcQuadB_def, vwcQuadC_def]
  ring_nf

/-- Active-reactive duality identity connecting `vvcVoltageFarRoot z1 z2 P Q V u3` to
`vwcVoltageFarRoot z2 z1 Q P V u3`. -/
theorem vvcVoltageFarRoot_eq_vwc (z1 z2 P Q V u3 : ℝ) :
    vvcVoltageFarRoot z1 z2 P Q V u3 = vwcVoltageFarRoot z2 z1 Q P V u3 := by
  rw [vvcVoltageFarRoot_def, vwcVoltageFarRoot_def, vvcQuadA_def, vvcQuadB_def,
    vvcQuadC_def, vwcQuadA_def, vwcQuadB_def, vwcQuadC_def]
  ring_nf

/-- Exact equivalence between the lossless VVC voltage-cap inequality and nonnegativity of the
quadratic polynomial with coefficients `vvcQuadA`, `vvcQuadB`, `vvcQuadC` for `0 < z2` and `0 < V`.
-/
theorem vvc_lossless_voltage_le_iff_quad {z2 V : ℝ} (hz2 : 0 < z2) (hV : 0 < V)
    (z1 P Q u3 x5 : ℝ) :
    V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * ((P ^ 2 + (Q - x5) ^ 2) / V) +
        2 * z2 * x5 ≤ u3 ↔
      0 ≤ vvcQuadA z1 z2 V * x5 ^ 2 + vvcQuadB z1 z2 Q V * x5 + vvcQuadC z1 z2 P Q V u3 := by
  have h := vwc_lossless_voltage_le_iff_quad hz2 hV z1 Q P u3 x5
  rw [vvcQuadA_def, vvcQuadB_def, vvcQuadC_def]
  rw [vwcQuadA_def, vwcQuadB_def, vwcQuadC_def] at h
  convert h using 2 <;> ring

/-- Root-interval characterization of the lossless VVC voltage-cap quadratic whenever `0 < z2`,
`0 < V`, and its discriminant is nonnegative. -/
theorem vvc_quad_nonneg_iff_le_or_ge {z2 V : ℝ} (hz2 : 0 < z2) (hV : 0 < V) (z1 P Q u3 x5 : ℝ)
    (hΔ : 0 ≤ (vvcQuadB z1 z2 Q V) ^ 2 - 4 * vvcQuadA z1 z2 V * vvcQuadC z1 z2 P Q V u3) :
    0 ≤ vvcQuadA z1 z2 V * x5 ^ 2 + vvcQuadB z1 z2 Q V * x5 + vvcQuadC z1 z2 P Q V u3 ↔
      x5 ≤ vvcVoltageUpperBound z1 z2 P Q V u3 ∨ vvcVoltageFarRoot z1 z2 P Q V u3 ≤ x5 := by
  have h := vwc_quad_nonneg_iff_le_or_ge hz2 hV z1 Q P u3 x5 (by
    rw [vwcQuadA_def, vwcQuadB_def, vwcQuadC_def]
    rw [vvcQuadA_def, vvcQuadB_def, vvcQuadC_def] at hΔ
    convert hΔ using 2 <;> ring)
  rw [vvcVoltageUpperBound_eq_vwc, vvcVoltageFarRoot_eq_vwc, vvcQuadA_def, vvcQuadB_def,
    vvcQuadC_def]
  rw [vwcQuadA_def, vwcQuadB_def, vwcQuadC_def] at h
  convert h using 2; ring

/-- Leading quadratic coefficient `(z1 ^ 2 + z2 ^ 2) / (2 * z2 * u3)` for the exact AC VVC cap. -/
noncomputable def vvcExactQuadA (z1 z2 u3 : ℝ) : ℝ := vvcQuadA z1 z2 u3
theorem vvcExactQuadA_def (z1 z2 u3 : ℝ) :
    vvcExactQuadA z1 z2 u3 = (z1 ^ 2 + z2 ^ 2) / (2 * z2 * u3) := rfl

/-- Linear quadratic coefficient `-(((z1 ^ 2 + z2 ^ 2) * Q) / (z2 * u3) + 1)` for the exact AC VVC
cap. -/
noncomputable def vvcExactQuadB (z1 z2 Q u3 : ℝ) : ℝ := vvcQuadB z1 z2 Q u3
theorem vvcExactQuadB_def (z1 z2 Q u3 : ℝ) :
    vvcExactQuadB z1 z2 Q u3 = -(((z1 ^ 2 + z2 ^ 2) * Q) / (z2 * u3) + 1) := rfl

/-- Constant quadratic coefficient for the exact AC VVC voltage-cap equation. -/
noncomputable def vvcExactQuadC (z1 z2 P Q V u3 : ℝ) : ℝ :=
  Q + (z1 / z2) * P + (1 / (2 * z2)) * (u3 - V) +
    ((z1 ^ 2 + z2 ^ 2) / (2 * z2 * u3)) * (P ^ 2 + Q ^ 2)
theorem vvcExactQuadC_def (z1 z2 P Q V u3 : ℝ) :
    vvcExactQuadC z1 z2 P Q V u3 = Q + (z1 / z2) * P + (1 / (2 * z2)) * (u3 - V) +
      ((z1 ^ 2 + z2 ^ 2) / (2 * z2 * u3)) * (P ^ 2 + Q ^ 2) := rfl

/-- Exact AC voltage-cap near root using receiving-end voltage `u3` in the current denominator. -/
noncomputable def vvcExactVoltageUpperBound (z1 z2 P Q V u3 : ℝ) : ℝ :=
  (-vvcExactQuadB z1 z2 Q u3 - Real.sqrt ((vvcExactQuadB z1 z2 Q u3) ^ 2 -
    4 * vvcExactQuadA z1 z2 u3 * vvcExactQuadC z1 z2 P Q V u3)) / (2 * vvcExactQuadA z1 z2 u3)
theorem vvcExactVoltageUpperBound_def (z1 z2 P Q V u3 : ℝ) :
    vvcExactVoltageUpperBound z1 z2 P Q V u3 = (-vvcExactQuadB z1 z2 Q u3 -
      Real.sqrt ((vvcExactQuadB z1 z2 Q u3) ^ 2 -
        4 * vvcExactQuadA z1 z2 u3 * vvcExactQuadC z1 z2 P Q V u3)) /
      (2 * vvcExactQuadA z1 z2 u3) := rfl

/-- Exact AC voltage-cap far root using receiving-end voltage `u3` in the current denominator. -/
noncomputable def vvcExactVoltageFarRoot (z1 z2 P Q V u3 : ℝ) : ℝ :=
  (-vvcExactQuadB z1 z2 Q u3 + Real.sqrt ((vvcExactQuadB z1 z2 Q u3) ^ 2 -
    4 * vvcExactQuadA z1 z2 u3 * vvcExactQuadC z1 z2 P Q V u3)) / (2 * vvcExactQuadA z1 z2 u3)
theorem vvcExactVoltageFarRoot_def (z1 z2 P Q V u3 : ℝ) :
    vvcExactVoltageFarRoot z1 z2 P Q V u3 = (-vvcExactQuadB z1 z2 Q u3 +
      Real.sqrt ((vvcExactQuadB z1 z2 Q u3) ^ 2 -
        4 * vvcExactQuadA z1 z2 u3 * vvcExactQuadC z1 z2 P Q V u3)) /
      (2 * vvcExactQuadA z1 z2 u3) := rfl

/-- Active-reactive duality identity connecting `vvcExactVoltageUpperBound z1 z2 P Q V u3` to
`vwcExactVoltageUpperBound z2 z1 Q P V u3`. -/
theorem vvcExactVoltageUpperBound_eq_vwc (z1 z2 P Q V u3 : ℝ) :
    vvcExactVoltageUpperBound z1 z2 P Q V u3 = vwcExactVoltageUpperBound z2 z1 Q P V u3 := by
  rw [vvcExactVoltageUpperBound_def, vwcExactVoltageUpperBound_def, vvcExactQuadA_def,
    vvcExactQuadB_def, vvcExactQuadC_def, vwcExactQuadA_def, vwcExactQuadB_def,
    vwcExactQuadC_def]
  ring_nf

/-- Active-reactive duality identity connecting `vvcExactVoltageFarRoot z1 z2 P Q V u3` to
`vwcExactVoltageFarRoot z2 z1 Q P V u3`. -/
theorem vvcExactVoltageFarRoot_eq_vwc (z1 z2 P Q V u3 : ℝ) :
    vvcExactVoltageFarRoot z1 z2 P Q V u3 = vwcExactVoltageFarRoot z2 z1 Q P V u3 := by
  rw [vvcExactVoltageFarRoot_def, vwcExactVoltageFarRoot_def, vvcExactQuadA_def,
    vvcExactQuadB_def, vvcExactQuadC_def, vwcExactQuadA_def, vwcExactQuadB_def,
    vwcExactQuadC_def]
  ring_nf

/-- Exact equivalence on the AC-exact VVC locus between `x2 ≤ u3` and nonnegativity of the exact
quadratic `vvcExactQuadA * x5 ^ 2 + vvcExactQuadB * x5 + vvcExactQuadC` whenever `0 < z2`,
`0 < u3`, and `(z1 ^ 2 + z2 ^ 2) * x4 < u3`. -/
theorem vvc_exact_voltage_le_iff_quad {z2 u3 : ℝ} (hz2 : 0 < z2) (hu3 : 0 < u3)
    {P Q V z1 x4 x5 x2 : ℝ}
    (hac : (P + z1 * x4) ^ 2 + (Q + z2 * x4 - x5) ^ 2 = V * x4)
    (hx2 : x2 = V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * x4 + 2 * z2 * x5)
    (hzx : (z1 ^ 2 + z2 ^ 2) * x4 < u3) :
    x2 ≤ u3 ↔
      0 ≤ vvcExactQuadA z1 z2 u3 * x5 ^ 2 + vvcExactQuadB z1 z2 Q u3 * x5 +
        vvcExactQuadC z1 z2 P Q V u3 := by
  have hac_swap : (Q + z2 * x4 - x5) ^ 2 + (P + z1 * x4) ^ 2 = V * x4 := by linarith
  have hx2_swap : x2 = V - 2 * (z2 * Q + z1 * P) - (z2 ^ 2 + z1 ^ 2) * x4 + 2 * z2 * x5 := by
    linarith
  have hzx_swap : (z2 ^ 2 + z1 ^ 2) * x4 < u3 := by linarith
  have h := vwc_exact_voltage_le_iff_quad hz2 hu3 hac_swap hx2_swap hzx_swap
  rw [vvcExactQuadA_def, vvcExactQuadB_def, vvcExactQuadC_def]
  rw [vwcExactQuadA_def, vwcExactQuadB_def, vwcExactQuadC_def] at h
  convert h using 2; ring

/-- Whenever `0 < V ≤ u3`, `0 < z2`, both quadratic discriminants are nonnegative, and
`vvcExactVoltageUpperBound` lies below `vvcVoltageFarRoot`, the lossless approximation
`vvcVoltageUpperBound` is at least `vvcExactVoltageUpperBound`. -/
theorem vvcExactVoltageUpperBound_le_vvcVoltageUpperBound {z2 V u3 : ℝ} (hz2 : 0 < z2)
    (hV : 0 < V) (hVu3 : V ≤ u3) (z1 P Q : ℝ)
    (hΔ_ex : 0 ≤ (vvcExactQuadB z1 z2 Q u3) ^ 2 -
      4 * vvcExactQuadA z1 z2 u3 * vvcExactQuadC z1 z2 P Q V u3)
    (hΔ_ap : 0 ≤ (vvcQuadB z1 z2 Q V) ^ 2 -
      4 * vvcQuadA z1 z2 V * vvcQuadC z1 z2 P Q V u3)
    (hfar : vvcExactVoltageUpperBound z1 z2 P Q V u3 < vvcVoltageFarRoot z1 z2 P Q V u3) :
    vvcExactVoltageUpperBound z1 z2 P Q V u3 ≤ vvcVoltageUpperBound z1 z2 P Q V u3 := by
  rw [vvcExactVoltageUpperBound_eq_vwc, vvcVoltageUpperBound_eq_vwc]
  refine vwcExactVoltageUpperBound_le_vwcVoltageUpperBound hz2 hV hVu3 z1 Q P ?_ ?_ ?_
  · rw [vwcExactQuadA_def, vwcExactQuadB_def, vwcExactQuadC_def]
    rw [vvcExactQuadA_def, vvcExactQuadB_def, vvcExactQuadC_def] at hΔ_ex
    convert hΔ_ex using 2 <;> ring
  · rw [vwcQuadA_def, vwcQuadB_def, vwcQuadC_def]
    rw [vvcQuadA_def, vvcQuadB_def, vvcQuadC_def] at hΔ_ap
    convert hΔ_ap using 2 <;> ring
  · rwa [← vvcExactVoltageUpperBound_eq_vwc, ← vvcVoltageFarRoot_eq_vwc]

/-- Monotonicity of squared current `x4` along the lower-left arc of the VVC ellipse: when
`0 < r`, `0 < xImp`, `0 < vParent`, `4 * (r ^ 2 + xImp ^ 2) * x4₁ < vParent`, and
`x5₂ ≤ x5₁ ≤ Q + xImp * x4₂`, we have `x4₁ ≤ x4₂`. -/
private lemma vvc_current_mono_of_le_unbounded {r xImp vParent P Q x4₁ x5₁ x4₂ x5₂ : ℝ}
    (hr : 0 < r) (hxImp : 0 < xImp) (hvp : 0 < vParent)
    (h1 : (P + r * x4₁) ^ 2 + (Q + xImp * x4₁ - x5₁) ^ 2 = vParent * x4₁)
    (h2 : (P + r * x4₂) ^ 2 + (Q + xImp * x4₂ - x5₂) ^ 2 = vParent * x4₂)
    (hzx : 4 * (r ^ 2 + xImp ^ 2) * x4₁ < vParent)
    (hx5_le : x5₂ ≤ x5₁) (hx5_unb : x5₁ ≤ Q + xImp * x4₂) :
    x4₁ ≤ x4₂ := by
  by_contra hlt; push Not at hlt
  have h2_le : (P + r * x4₂) ^ 2 + (Q + xImp * x4₂ - x5₁) ^ 2 - vParent * x4₂ ≤ 0 := by
    have ha : 0 ≤ Q + xImp * x4₂ - x5₁ := sub_nonneg.mpr hx5_unb
    have hb : Q + xImp * x4₂ - x5₁ ≤ Q + xImp * x4₂ - x5₂ := by linarith
    have hsq : (Q + xImp * x4₂ - x5₁) ^ 2 ≤ (Q + xImp * x4₂ - x5₂) ^ 2 :=
      pow_le_pow_left₀ ha hb 2
    linarith [h2]
  have hdiff : ((P + r * x4₁) ^ 2 + (Q + xImp * x4₁ - x5₁) ^ 2 - vParent * x4₁) -
      ((P + r * x4₂) ^ 2 + (Q + xImp * x4₂ - x5₁) ^ 2 - vParent * x4₂) =
      (x4₁ - x4₂) * ((r ^ 2 + xImp ^ 2) * (x4₁ + x4₂) +
        2 * (r * P + xImp * (Q - x5₁)) - vParent) := by ring
  have h1_val : (P + r * x4₁) ^ 2 + (Q + xImp * x4₁ - x5₁) ^ 2 - vParent * x4₁ = 0 := by linarith
  have hslope_neg : (r ^ 2 + xImp ^ 2) * (x4₁ + x4₂) +
      2 * (r * P + xImp * (Q - x5₁)) - vParent < 0 := by
    have hlin : (r ^ 2 + xImp ^ 2) * (x4₁ + x4₂) + 2 * (r * P + xImp * (Q - x5₁)) - vParent =
        2 * (r * (P + r * x4₁) + xImp * (Q + xImp * x4₁ - x5₁)) -
          (r ^ 2 + xImp ^ 2) * (x4₁ - x4₂) - vParent := by ring
    have h1_eq : vParent * x4₁ = (P + r * x4₁) ^ 2 + (Q + xImp * x4₁ - x5₁) ^ 2 := h1.symm
    have hcs : (r * (P + r * x4₁) + xImp * (Q + xImp * x4₁ - x5₁)) ^ 2 ≤
        (r ^ 2 + xImp ^ 2) * ((P + r * x4₁) ^ 2 + (Q + xImp * x4₁ - x5₁) ^ 2) := by
      nlinarith [sq_nonneg (r * (Q + xImp * x4₁ - x5₁) - xImp * (P + r * x4₁))]
    have hcs_v : (2 * (r * (P + r * x4₁) + xImp * (Q + xImp * x4₁ - x5₁))) ^ 2 ≤
        (4 * (r ^ 2 + xImp ^ 2) * x4₁) * vParent := by
      calc (2 * (r * (P + r * x4₁) + xImp * (Q + xImp * x4₁ - x5₁))) ^ 2
            = 4 * (r * (P + r * x4₁) + xImp * (Q + xImp * x4₁ - x5₁)) ^ 2 := by ring
        _ ≤ 4 * ((r ^ 2 + xImp ^ 2) * ((P + r * x4₁) ^ 2 + (Q + xImp * x4₁ - x5₁) ^ 2)) := by
            linarith
        _ = (4 * (r ^ 2 + xImp ^ 2) * x4₁) * vParent := by rw [← h1_eq]; ring
    have hcs_lt : (2 * (r * (P + r * x4₁) + xImp * (Q + xImp * x4₁ - x5₁))) ^ 2 < vParent ^ 2 := by
      nlinarith [hvp, hzx]
    have hlin_abs : |2 * (r * (P + r * x4₁) + xImp * (Q + xImp * x4₁ - x5₁))| < vParent :=
      (sq_lt_sq₀ (abs_nonneg _) hvp.le).mp (by rwa [sq_abs])
    have hlin_lt : 2 * (r * (P + r * x4₁) + xImp * (Q + xImp * x4₁ - x5₁)) < vParent :=
      (abs_lt.mp hlin_abs).2
    have hdx_pos : 0 < (r ^ 2 + xImp ^ 2) * (x4₁ - x4₂) :=
      mul_pos (add_pos (sq_pos_of_ne_zero hr.ne') (sq_pos_of_ne_zero hxImp.ne')) (sub_pos.mpr hlt)
    linarith [hlin, hlin_lt, hdx_pos]
  have hprod_neg : (x4₁ - x4₂) * ((r ^ 2 + xImp ^ 2) * (x4₁ + x4₂) +
      2 * (r * P + xImp * (Q - x5₁)) - vParent) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hslope_neg
  rw [← hdiff] at hprod_neg
  linarith [h1_val, h2_le, hprod_neg]

/-- When `0 < r`, `0 < vParent`, and `4 * (r ^ 2 + xImp ^ 2) * x4 < vParent`, the only point on
`vvcConicLocus P Q vParent r xImp` with reactive dispatch `vvcUnboundedMinControl P Q vParent r
xImp` has squared current `x4 = vvcUnboundedMinCurrent P vParent r`. -/
private lemma vvc_fst_eq_unboundedMinCurrent_of_snd_eq {r xImp vParent P Q x4 : ℝ}
    (hr : 0 < r) (hvp : 0 < vParent)
    (hconic : (P + r * x4) ^ 2 + (Q + xImp * x4 - vvcUnboundedMinControl P Q vParent r xImp) ^ 2 =
      vParent * x4)
    (hzx : 4 * (r ^ 2 + xImp ^ 2) * x4 < vParent) :
    x4 = vvcUnboundedMinCurrent P vParent r := by
  have hfeas4 : 4 * P * r ≤ vParent :=
    (nonempty_vvcConicLocus_iff hr.ne' hvp P Q xImp).mp
      ⟨(x4, vvcUnboundedMinControl P Q vParent r xImp), sub_eq_zero.mpr hconic⟩
  have hΔ : 0 ≤ vParent ^ 2 - 4 * vParent * P * r := by nlinarith
  set S := Real.sqrt (vParent ^ 2 - 4 * vParent * P * r) with hS_def
  have hS_sq : S ^ 2 = vParent ^ 2 - 4 * vParent * P * r := Real.sq_sqrt hΔ
  set l0 := vvcUnboundedMinCurrent P vParent r
  have hpoly : (x4 - l0) * ((r ^ 2 + xImp ^ 2) * (x4 - l0) - S) = 0 := by
    have hid : ((P + r * x4) ^ 2 + (Q + xImp * x4 - vvcUnboundedMinControl P Q vParent r xImp) ^ 2 -
          vParent * x4) -
        ((x4 - l0) * ((r ^ 2 + xImp ^ 2) * (x4 - l0) - S)) =
        (S ^ 2 - (vParent ^ 2 - 4 * vParent * P * r)) / (4 * r ^ 2) := by
      dsimp [l0]
      rw [vvcUnboundedMinControl_def, vvcUnboundedMinCurrent_def, ← hS_def]
      field_simp [hr.ne']; ring
    rw [sub_eq_zero.mpr hconic, hS_sq, sub_self, zero_div, zero_sub, neg_eq_zero] at hid
    exact hid
  have hl0_lin : 4 * r ^ 2 * l0 = 2 * (vParent - 2 * P * r - S) := by
    dsimp [l0]; rw [vvcUnboundedMinCurrent_def, ← hS_def]; field_simp [hr.ne']; ring
  have hl0_nn : 0 ≤ l0 := by
    have hvp2 : 0 ≤ vParent - 2 * P * r := by linarith
    have hS_le : S ≤ vParent - 2 * P * r := by
      nlinarith [Real.sqrt_nonneg (vParent ^ 2 - 4 * vParent * P * r), sq_nonneg (P * r)]
    have h4l0 : 0 ≤ 4 * r ^ 2 * l0 := by linarith
    exact nonneg_of_mul_nonneg_right h4l0 (by positivity)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  by_contra hxne
  have hroot : (r ^ 2 + xImp ^ 2) * (x4 - l0) = S :=
    sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left (sub_ne_zero.mpr hxne))
  have h4x4 : 4 * (r ^ 2 + xImp ^ 2) * x4 =
      4 * (r ^ 2 + xImp ^ 2) * l0 + 4 * ((r ^ 2 + xImp ^ 2) * (x4 - l0)) := by ring
  have h4l0_le : 4 * r ^ 2 * l0 ≤ 4 * (r ^ 2 + xImp ^ 2) * l0 := by
    nlinarith [sq_nonneg xImp]
  have hge : vParent ≤ 4 * r ^ 2 * l0 + 4 * S := by linarith [hl0_lin, hfeas4, hS_nn]
  linarith [hzx, h4x4, hroot, h4l0_le, hge]

/-- Exact global active-loss optimality (`IsP1VVCOptimal (fun x ↦ r * x 3)`) of any P1-feasible
point whose reactive dispatch equals `min (vvcUnboundedMinControl ...) (min
(vvcExactVoltageUpperBound ...) (vvcReactiveLimit sDR pDER))` whenever `0 < r`, `0 < xImp`,
`0 < vMax`, `(r ^ 2 + xImp ^ 2) * iRated ^ 2 < vMax`, `4 * (r ^ 2 + xImp ^ 2) * iRated ^ 2 <
vParent`, the exact discriminant is nonnegative, and `vvcReactiveLimit sDR pDER <
vvcExactVoltageFarRoot`. -/
theorem isP1VVCOptimal_exactDispatch
    {r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated : ℝ}
    (hr : 0 < r) (hxImp : 0 < xImp) (hvMax : 0 < vMax)
    (hzxMax : (r ^ 2 + xImp ^ 2) * iRated ^ 2 < vMax)
    (hzxParent : 4 * (r ^ 2 + xImp ^ 2) * iRated ^ 2 < vParent)
    (hΔ : 0 ≤ (vvcExactQuadB r xImp (aggReactive qChildSum qLoad) vMax) ^ 2 -
      4 * vvcExactQuadA r xImp vMax *
        vvcExactQuadC r xImp (vvcAggActive pChildSum pLoad pDER)
          (aggReactive qChildSum qLoad) vParent vMax)
    (hfar : vvcReactiveLimit sDR pDER <
      vvcExactVoltageFarRoot r xImp (vvcAggActive pChildSum pLoad pDER)
        (aggReactive qChildSum qLoad) vParent vMax)
    {xStar : Fin 5 → ℝ}
    (hfeas : IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
      iRated xStar)
    (hdisp : xStar 4 = min
      (vvcUnboundedMinControl (vvcAggActive pChildSum pLoad pDER)
        (aggReactive qChildSum qLoad) vParent r xImp)
      (min (vvcExactVoltageUpperBound r xImp (vvcAggActive pChildSum pLoad pDER)
        (aggReactive qChildSum qLoad) vParent vMax) (vvcReactiveLimit sDR pDER))) :
    IsP1VVCOptimal (fun x ↦ r * x 3) r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR
      vMin vMax iRated xStar := by
  rw [isP1VVCOptimal_iff_forall_le]
  refine ⟨hfeas, fun x hx ↦ mul_le_mul_of_nonneg_left ?_ hr.le⟩
  set P := vvcAggActive pChildSum pLoad pDER; set Q := aggReactive qChildSum qLoad
  rcases (isP1VVCFeasible_iff_p2 r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
    iRated xStar).mp hfeas with ⟨hvp, hxStar0, hxStar1, -, hacStar, -, -, hlStar_hi, -⟩
  rcases (isP1VVCFeasible_iff_p2 r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
    iRated x).mp hx with ⟨-, hx0, hx1, hx2, hac, -, hv_hi, hl_hi, hinv⟩
  rw [isVVCInverterFeasible_iff] at hinv
  have hconicStar : (P + r * xStar 3) ^ 2 + (Q + xImp * xStar 3 - xStar 4) ^ 2 =
      vParent * xStar 3 := by
    rw [show P + r * xStar 3 = xStar 0 by linarith [hxStar0],
      show Q + xImp * xStar 3 - xStar 4 = xStar 1 by linarith [hxStar1]]
    exact hacStar.symm
  have hconic : (P + r * x 3) ^ 2 + (Q + xImp * x 3 - x 4) ^ 2 = vParent * x 3 := by
    rw [show P + r * x 3 = x 0 by linarith [hx0],
      show Q + xImp * x 3 - x 4 = x 1 by linarith [hx1]]
    exact hac.symm
  have hle_unb_x : vvcUnboundedMinCurrent P vParent r ≤ x 3 :=
    fst_ge_vvcUnboundedMinCurrent (x45 := (x 3, x 4)) hr.ne' (sub_eq_zero.mpr hconic)
  have hzx_xStar : 4 * (r ^ 2 + xImp ^ 2) * xStar 3 < vParent := by
    have h4 : 0 ≤ 4 * (r ^ 2 + xImp ^ 2) := mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg r) (sq_nonneg xImp))
    calc 4 * (r ^ 2 + xImp ^ 2) * xStar 3 ≤ 4 * (r ^ 2 + xImp ^ 2) * iRated ^ 2 :=
          mul_le_mul_of_nonneg_left hlStar_hi h4
      _ < vParent := hzxParent
  rcases le_or_gt (vvcUnboundedMinControl P Q vParent r xImp)
      (min (vvcExactVoltageUpperBound r xImp P Q vParent vMax)
        (vvcReactiveLimit sDR pDER)) with hunb_active | hcap_active
  · have hxStar_eq : xStar 4 = vvcUnboundedMinControl P Q vParent r xImp := by
      rw [hdisp, min_eq_left hunb_active]
    have hxStar3_eq : xStar 3 = vvcUnboundedMinCurrent P vParent r :=
      vvc_fst_eq_unboundedMinCurrent_of_snd_eq hr hvp (hxStar_eq ▸ hconicStar) hzx_xStar
    rw [hxStar3_eq]; exact hle_unb_x
  · have hxStar_cap : xStar 4 = min (vvcExactVoltageUpperBound r xImp P Q vParent vMax)
        (vvcReactiveLimit sDR pDER) := by
      rw [hdisp, min_eq_right hcap_active.le]
    have hx4_le_xStar4 : x 4 ≤ xStar 4 := by
      rw [hxStar_cap, le_min_iff]
      refine ⟨?_, hinv.2.2.2⟩
      have hx2_loc : x 2 = vParent - 2 * (r * P + xImp * Q) - (r ^ 2 + xImp ^ 2) * x 3 +
          2 * xImp * x 4 := by rw [hx2, hx0, hx1]; ring
      have hzx_loc : (r ^ 2 + xImp ^ 2) * x 3 < vMax :=
        (mul_le_mul_of_nonneg_left hl_hi (add_nonneg (sq_nonneg r) (sq_nonneg xImp))).trans_lt
          hzxMax
      have hquad := (vvc_exact_voltage_le_iff_quad hxImp hvMax hconic hx2_loc hzx_loc).mp hv_hi
      have hquad_vwc : 0 ≤ vwcExactQuadA xImp r vMax * x 4 ^ 2 +
          vwcExactQuadB xImp r Q vMax * x 4 + vwcExactQuadC xImp r Q P vParent vMax := by
        rw [vwcExactQuadA_def, vwcExactQuadB_def, vwcExactQuadC_def]
        rw [vvcExactQuadA_def, vvcExactQuadB_def, vvcExactQuadC_def] at hquad
        convert hquad using 2 <;> ring
      have hΔ_vwc : 0 ≤ (vwcExactQuadB xImp r Q vMax) ^ 2 -
          4 * vwcExactQuadA xImp r vMax * vwcExactQuadC xImp r Q P vParent vMax := by
        rw [vwcExactQuadA_def, vwcExactQuadB_def, vwcExactQuadC_def]
        rw [vvcExactQuadA_def, vvcExactQuadB_def, vvcExactQuadC_def] at hΔ
        convert hΔ using 2 <;> ring
      rcases (vwcExact_quad_nonneg_iff_le_or_ge hxImp hvMax r Q P vParent (x 4) hΔ_vwc).mp
          hquad_vwc with hle | hge
      · rwa [vvcExactVoltageUpperBound_eq_vwc]
      · rw [← vvcExactVoltageFarRoot_eq_vwc] at hge
        exact absurd (hge.trans hinv.2.2.2) (not_le_of_gt hfar)
    have hxStar4_le_unb_x : xStar 4 ≤ Q + xImp * x 3 := by
      have hmul : xImp * vvcUnboundedMinCurrent P vParent r ≤ xImp * x 3 :=
        mul_le_mul_of_nonneg_left hle_unb_x hxImp.le
      have h1 : xStar 4 ≤ vvcUnboundedMinControl P Q vParent r xImp := hdisp ▸ min_le_left _ _
      rw [vvcUnboundedMinControl_def] at h1
      linarith
    exact vvc_current_mono_of_le_unbounded hr hxImp hvp hconicStar hconic hzx_xStar hx4_le_xStar4
      hxStar4_le_unb_x

/-- Counterexample showing that the un-squared radicand `(z ^ 2 - 1) + 4 * z2 ^ 2` in Eq. (10)
(`SGC2021.tex` line 300) is strictly negative at `r = 1 / 10, xImp = 1 / 10`, whereas the true
principal-axis radicand `((z ^ 2 - 1) ^ 2 + 4 * z2 ^ 2)` is strictly positive. -/
theorem vvcConicAngle_radicand_neg_witness :
    let r : ℝ := 1 / 10; let xImp : ℝ := 1 / 10
    let zSq := r ^ 2 + xImp ^ 2
    0 < r ∧ 0 < xImp ∧ (zSq - 1) + 4 * xImp ^ 2 < 0 ∧ 0 < (zSq - 1) ^ 2 + 4 * xImp ^ 2 := by
  intro r xImp zSq
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> dsimp [zSq, r, xImp] <;> norm_num

/-- Counterexample showing `vvcClosedFormDispatch` (Eq. (16)) can produce a reactive dispatch
`q_{Dj} < -√(S_{DRj}^2 - p_{Dj}^2)` on genuine standing-assumption parameters (`0 < r, 0 < xImp`,
`vParent = 1 ∈ (stdVoltageMin, stdVoltageMax)`, nonempty `IsP1VVCFeasible`, and positive
quadratic discriminant), violating the lower reactive limit in Eq. (2). -/
theorem vvcClosedFormDispatch_below_lower_witness :
    let r : ℝ := 1 / 20; let xImp : ℝ := 1 / 20; let vParent : ℝ := 1
    let pChildSum : ℝ := 459 / 25000; let qChildSum : ℝ := -5791 / 25000
    let pLoad : ℝ := 1 / 20; let qLoad : ℝ := 1 / 20
    let pDER : ℝ := 1 / 20; let sDR : ℝ := 1 / 10; let iRated : ℝ := 1
    let P := vvcAggActive pChildSum pLoad pDER; let Q := aggReactive qChildSum qLoad
    let xFeas : Fin 5 → ℝ := ![1 / 50, -9 / 50, 254041 / 250000, 41 / 1250, 0]
    let qDisp := vvcClosedFormDispatch r xImp P Q vParent stdVoltageMax (vvcReactiveLimit sDR pDER)
    0 < r ∧ 0 < xImp ∧ 0 < pLoad ∧ 0 < qLoad ∧
      stdVoltageMin < vParent ∧ vParent < stdVoltageMax ∧
      IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR
        stdVoltageMin stdVoltageMax iRated xFeas ∧
      0 < (vvcQuadB r xImp Q vParent) ^ 2 -
        4 * vvcQuadA r xImp vParent * vvcQuadC r xImp P Q vParent stdVoltageMax ∧
      qDisp < -vvcReactiveLimit sDR pDER ∧ ¬ IsVVCInverterFeasible sDR pDER qDisp := by
  intro r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR iRated P Q xFeas qDisp
  have hP : P = 459 / 25000 := by dsimp [P, pChildSum, pLoad, pDER]; norm_num
  have hQ : Q = -4541 / 25000 := by dsimp [Q, qChildSum, qLoad]; norm_num
  have hvp_lo : stdVoltageMin < vParent := by rw [stdVoltageMin_eq]; dsimp [vParent]; norm_num
  have hvp_hi : vParent < stdVoltageMax := by rw [stdVoltageMax_eq]; dsimp [vParent]; norm_num
  have hinv_feas : IsVVCInverterFeasible sDR pDER (xFeas 4) := by
    rw [isVVCInverterFeasible_iff_sq]; simp [sDR, pDER, xFeas]; norm_num
  have hfeas : IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR
      stdVoltageMin stdVoltageMax iRated xFeas := by
    rw [isP1VVCFeasible_iff, stdVoltageMin_eq, stdVoltageMax_eq]
    refine ⟨by norm_num [vParent], ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv_feas⟩ <;>
      simp [r, xImp, vParent, pChildSum, qChildSum, pLoad, qLoad, pDER, iRated, xFeas] <;> norm_num
  have ha : vvcQuadA r xImp vParent = 1 / 20 := by
    rw [vvcQuadA_def]; dsimp [r, xImp, vParent]; norm_num
  have hb : vvcQuadB r xImp Q vParent = -245459 / 250000 := by
    rw [vvcQuadB_def, hQ]; dsimp [r, xImp, vParent]; norm_num
  have hc : vvcQuadC r xImp P Q vParent stdVoltageMax < 87 / 100 := by
    rw [vvcQuadC_def, hP, hQ, stdVoltageMax_eq]; dsimp [r, xImp, vParent]; norm_num
  have hΔ_pos : 0 < (vvcQuadB r xImp Q vParent) ^ 2 -
      4 * vvcQuadA r xImp vParent * vvcQuadC r xImp P Q vParent stdVoltageMax := by
    rw [ha, hb]; nlinarith
  have hconic_feas : (xFeas 3, xFeas 4) ∈ vvcConicLocus P Q vParent r xImp := by
    rw [mem_vvcConicLocus_iff, vvcConicPoly_def, hP, hQ]
    simp [r, xImp, vParent, xFeas]; norm_num
  have hunb_x4_le : vvcUnboundedMinCurrent P vParent r ≤ 41 / 1250 := by
    simpa [xFeas] using fst_ge_vvcUnboundedMinCurrent (x45 := (xFeas 3, xFeas 4))
      (by norm_num [r]) hconic_feas
  have hunb_le : vvcUnboundedMinControl P Q vParent r xImp ≤ -9 / 50 := by
    rw [vvcUnboundedMinControl_def, hQ]
    have hxImp : xImp = 1 / 20 := rfl
    linarith
  have hvvcLim_lt : vvcReactiveLimit sDR pDER < 1 / 10 := by
    rw [vvcReactiveLimit_def, Real.sqrt_lt' (by norm_num)]; dsimp [sDR, pDER]; norm_num
  have hqDisp_lt : qDisp < -vvcReactiveLimit sDR pDER := by
    calc qDisp ≤ vvcUnboundedMinControl P Q vParent r xImp :=
          vvcClosedFormDispatch_le_unbounded _ _ _ _ _ _ _
      _ ≤ -9 / 50 := hunb_le
      _ < -(1 / 10) := by norm_num
      _ < -vvcReactiveLimit sDR pDER := neg_lt_neg hvvcLim_lt
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hvp_lo, hvp_hi, hfeas, hΔ_pos,
    hqDisp_lt, fun hinv ↦ by rw [isVVCInverterFeasible_iff] at hinv; linarith⟩

/-- Concrete rational optimality witness on `[stdVoltageMin, stdVoltageMax]` where the upper
voltage bound `stdVoltageMax` is active (`vvcExactVoltageUpperBound = 1 / 4 <
vvcUnboundedMinControl`), achieving `IsP1VVCOptimal (fun x ↦ r * x 3)` at
`xStar = ![-1 / 2, 1 / 40, 441 / 400, 1 / 4, 1 / 4]` and strict overestimation
`vvcExactVoltageUpperBound < vvcVoltageUpperBound`. -/
theorem p1VVC_exact_optimal_witness :
    let r : ℝ := 1 / 10; let xImp : ℝ := 1 / 10; let vParent : ℝ := 401 / 400
    let pChildSum : ℝ := -19 / 40; let qChildSum : ℝ := 1 / 5
    let pLoad : ℝ := 1 / 20; let qLoad : ℝ := 1 / 20
    let pDER : ℝ := 1 / 10; let sDR : ℝ := 1; let iRated : ℝ := 1
    let P := vvcAggActive pChildSum pLoad pDER; let Q := aggReactive qChildSum qLoad
    let xStar : Fin 5 → ℝ := ![-1 / 2, 1 / 40, 441 / 400, 1 / 4, 1 / 4]
    0 < r ∧ 0 < xImp ∧ 0 < pLoad ∧ 0 < qLoad ∧
      stdVoltageMin < vParent ∧ vParent < stdVoltageMax ∧
      vvcExactVoltageUpperBound r xImp P Q vParent stdVoltageMax = 1 / 4 ∧
      vvcExactVoltageUpperBound r xImp P Q vParent stdVoltageMax <
        vvcUnboundedMinControl P Q vParent r xImp ∧
      vvcExactVoltageUpperBound r xImp P Q vParent stdVoltageMax <
        vvcVoltageUpperBound r xImp P Q vParent stdVoltageMax ∧
      IsP1VVCOptimal (fun x ↦ r * x 3) r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR
        stdVoltageMin stdVoltageMax iRated xStar := by
  intro r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR iRated P Q xStar
  have hP : P = -21 / 40 := by dsimp [P, pChildSum, pLoad, pDER]; norm_num
  have hQ : Q = 1 / 4 := by dsimp [Q, qChildSum, qLoad]; norm_num
  have hvp_lo : stdVoltageMin < vParent := by rw [stdVoltageMin_eq]; dsimp [vParent]; norm_num
  have hvp_hi : vParent < stdVoltageMax := by rw [stdVoltageMax_eq]; dsimp [vParent]; norm_num
  have ha_ex : vvcExactQuadA r xImp stdVoltageMax = 40 / 441 := by
    rw [vvcExactQuadA_def, stdVoltageMax_eq]; dsimp [r, xImp]; norm_num
  have hb_ex : vvcExactQuadB r xImp Q stdVoltageMax = -461 / 441 := by
    rw [vvcExactQuadB_def, hQ, stdVoltageMax_eq]; dsimp [r, xImp]; norm_num
  have hc_ex : vvcExactQuadC r xImp P Q vParent stdVoltageMax = 451 / 1764 := by
    rw [vvcExactQuadC_def, hP, hQ, stdVoltageMax_eq]; dsimp [r, xImp, vParent]; norm_num
  have hΔ_ex_eq : (vvcExactQuadB r xImp Q stdVoltageMax) ^ 2 -
      4 * vvcExactQuadA r xImp stdVoltageMax *
        vvcExactQuadC r xImp P Q vParent stdVoltageMax = 1 ^ 2 := by
    rw [ha_ex, hb_ex, hc_ex]; norm_num
  have hvub_ex : vvcExactVoltageUpperBound r xImp P Q vParent stdVoltageMax = 1 / 4 := by
    rw [vvcExactVoltageUpperBound_def, hΔ_ex_eq, Real.sqrt_sq (by norm_num), ha_ex, hb_ex]; norm_num
  have hfar_ex : vvcReactiveLimit sDR pDER <
      vvcExactVoltageFarRoot r xImp P Q vParent stdVoltageMax := by
    have hlim_lt : vvcReactiveLimit sDR pDER < 1 := by
      rw [vvcReactiveLimit_def, Real.sqrt_lt' (by norm_num)]; dsimp [sDR, pDER]; norm_num
    have hfar_gt : (1 : ℝ) < vvcExactVoltageFarRoot r xImp P Q vParent stdVoltageMax := by
      rw [vvcExactVoltageFarRoot_def, hΔ_ex_eq, Real.sqrt_sq (by norm_num), ha_ex, hb_ex]
      norm_num
    exact hlim_lt.trans hfar_gt
  have hunb_pos : 0 < vvcUnboundedMinCurrent P vParent r := by
    rw [vvcUnboundedMinCurrent_def, hP]
    have hsqrt_lt : Real.sqrt ((401 / 400 : ℝ) ^ 2 - 4 * (401 / 400) * (-21 / 40) * (1 / 10)) <
        401 / 400 - 2 * (-21 / 40) * (1 / 10) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp [r, vParent]
    exact div_pos (sub_pos.mpr hsqrt_lt) (by norm_num)
  have hunb_gt : (1 / 4 : ℝ) < vvcUnboundedMinControl P Q vParent r xImp := by
    rw [vvcUnboundedMinControl_def, hQ]; have hxImp : xImp = 1 / 10 := rfl; nlinarith
  have hlim_gt : (1 / 4 : ℝ) < vvcReactiveLimit sDR pDER := by
    rw [vvcReactiveLimit_def, Real.lt_sqrt (by norm_num)]; dsimp [sDR, pDER]; norm_num
  have hinv_feas : IsVVCInverterFeasible sDR pDER (xStar 4) := by
    rw [isVVCInverterFeasible_iff_sq]; simp [sDR, pDER, xStar]; norm_num
  have hfeas : IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR
      stdVoltageMin stdVoltageMax iRated xStar := by
    rw [isP1VVCFeasible_iff, stdVoltageMin_eq, stdVoltageMax_eq]
    refine ⟨by norm_num [vParent], ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv_feas⟩ <;>
      simp [r, xImp, vParent, pChildSum, qChildSum, pLoad, qLoad, pDER, iRated, xStar] <;> norm_num
  have hopt : IsP1VVCOptimal (fun x ↦ r * x 3) r xImp vParent pChildSum qChildSum pLoad qLoad pDER
      sDR stdVoltageMin stdVoltageMax iRated xStar := by
    refine isP1VVCOptimal_exactDispatch (by norm_num) (by norm_num)
      (by rw [stdVoltageMax_eq]; norm_num) (by rw [stdVoltageMax_eq]; norm_num [r, xImp, iRated])
      (by norm_num [r, xImp, iRated, vParent]) (hΔ_ex_eq ▸ by positivity) hfar_ex hfeas ?_
    change (1 / 4 : ℝ) = min (vvcUnboundedMinControl P Q vParent r xImp)
      (min (vvcExactVoltageUpperBound r xImp P Q vParent stdVoltageMax)
        (vvcReactiveLimit sDR pDER))
    rw [hvub_ex, min_eq_left hlim_gt.le, min_eq_right hunb_gt.le]
  have hvub_lt : (1 / 4 : ℝ) < vvcVoltageUpperBound r xImp P Q vParent stdVoltageMax := by
    have ha_ap : vvcQuadA r xImp vParent = 40 / 401 := by
      rw [vvcQuadA_def]; dsimp [r, xImp, vParent]; norm_num
    have hb_ap : vvcQuadB r xImp Q vParent = -421 / 401 := by
      rw [vvcQuadB_def, hQ]; dsimp [r, xImp, vParent]; norm_num
    have hc_ap : vvcQuadC r xImp P Q vParent stdVoltageMax = 415 / 1604 := by
      rw [vvcQuadC_def, hP, hQ, stdVoltageMax_eq]; dsimp [r, xImp, vParent]; norm_num
    rw [vvcVoltageUpperBound_def, ha_ap, hb_ap, hc_ap]
    have hnum_lt : Real.sqrt ((-421 / 401) ^ 2 - 4 * (40 / 401) * (415 / 1604)) <
        421 / 401 - 2 * (40 / 401) * (1 / 4) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_div_iff₀ (by norm_num)]; linarith
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hvp_lo, hvp_hi, hvub_ex,
    hvub_ex ▸ hunb_gt, hvub_ex ▸ hvub_lt, hopt⟩

end VoltageCapAndClosedForm

/-! ### 4. Online Feedback-Based ENDiCO-CLF VVC Controller (Algorithm 1) -/

section VVCController
variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- One-step VVC dispatch of the synchronous ENDiCO-CLF controller (Algorithm 1) at bus `j`. -/
noncomputable def endicoCLFVVCDispatch (fromNode : E → V) (eParent : V → E)
    (derBuses : Set V) [DecidablePred (· ∈ derBuses)] (r xImp : E → ℝ)
    (vPrev pLoad qLoad pDER vMax sDR : V → ℝ) (PPrev QPrev : E → ℝ) (j : V) : ℝ :=
  if j ∈ derBuses then vvcClosedFormDispatch (r (eParent j)) (xImp (eParent j))
    (vvcAggActive (childActiveSum fromNode PPrev j) (pLoad j) (pDER j))
    (aggReactive (childReactiveSum fromNode QPrev j) (qLoad j))
    (vPrev (fromNode (eParent j))) (vMax j) (vvcReactiveLimit (sDR j) (pDER j)) else 0
theorem endicoCLFVVCDispatch_def (fromNode : E → V) (eParent : V → E)
    (derBuses : Set V) [DecidablePred (· ∈ derBuses)] (r xImp : E → ℝ)
    (vPrev pLoad qLoad pDER vMax sDR : V → ℝ) (PPrev QPrev : E → ℝ) :
    endicoCLFVVCDispatch fromNode eParent derBuses r xImp vPrev pLoad qLoad pDER vMax sDR
        PPrev QPrev =
      fun j ↦ if j ∈ derBuses then vvcClosedFormDispatch (r (eParent j)) (xImp (eParent j))
        (vvcAggActive (childActiveSum fromNode PPrev j) (pLoad j) (pDER j))
        (aggReactive (childReactiveSum fromNode QPrev j) (qLoad j))
        (vPrev (fromNode (eParent j))) (vMax j) (vvcReactiveLimit (sDR j) (pDER j)) else 0 := rfl
@[simp, grind =] theorem endicoCLFVVCDispatch_apply (fromNode : E → V) (eParent : V → E)
    (derBuses : Set V) [DecidablePred (· ∈ derBuses)] (r xImp : E → ℝ)
    (vPrev pLoad qLoad pDER vMax sDR : V → ℝ) (PPrev QPrev : E → ℝ) (j : V) :
    endicoCLFVVCDispatch fromNode eParent derBuses r xImp vPrev pLoad qLoad pDER vMax sDR
        PPrev QPrev j =
      if j ∈ derBuses then vvcClosedFormDispatch (r (eParent j)) (xImp (eParent j))
        (vvcAggActive (childActiveSum fromNode PPrev j) (pLoad j) (pDER j))
        (aggReactive (childReactiveSum fromNode QPrev j) (qLoad j))
        (vPrev (fromNode (eParent j))) (vMax j) (vvcReactiveLimit (sDR j) (pDER j)) else 0 := rfl

/-- **Neighbor-only locality of ENDiCO-CLF VVC dispatch**: the reactive setpoint at bus `j`
depends solely on local bus parameters, parent branch impedance, `vPrev (fromNode (eParent j))`,
and child branch flows `{e : E | fromNode e = j}`. -/
theorem endicoCLFVVCDispatch_congr_local (fromNode : E → V) (eParent : V → E)
    (derBuses : Set V) [DecidablePred (· ∈ derBuses)]
    {r₁ r₂ xImp₁ xImp₂ : E → ℝ} {vPrev₁ vPrev₂ pLoad₁ pLoad₂ qLoad₁ qLoad₂ pDER₁ pDER₂
      vMax₁ vMax₂ sDR₁ sDR₂ : V → ℝ} {PPrev₁ PPrev₂ QPrev₁ QPrev₂ : E → ℝ} {j : V}
    (hr : r₁ (eParent j) = r₂ (eParent j)) (hx : xImp₁ (eParent j) = xImp₂ (eParent j))
    (hv : vPrev₁ (fromNode (eParent j)) = vPrev₂ (fromNode (eParent j)))
    (hpL : pLoad₁ j = pLoad₂ j) (hqL : qLoad₁ j = qLoad₂ j) (hpD : pDER₁ j = pDER₂ j)
    (hvM : vMax₁ j = vMax₂ j) (hs : sDR₁ j = sDR₂ j)
    (hchild : ∀ e : E, fromNode e = j → PPrev₁ e = PPrev₂ e ∧ QPrev₁ e = QPrev₂ e) :
    endicoCLFVVCDispatch fromNode eParent derBuses r₁ xImp₁ vPrev₁ pLoad₁ qLoad₁ pDER₁ vMax₁ sDR₁
        PPrev₁ QPrev₁ j =
      endicoCLFVVCDispatch fromNode eParent derBuses r₂ xImp₂ vPrev₂ pLoad₂ qLoad₂ pDER₂ vMax₂ sDR₂
        PPrev₂ QPrev₂ j := by
  have hPsum : childActiveSum fromNode PPrev₁ j = childActiveSum fromNode PPrev₂ j := by
    rw [childActiveSum_apply, childActiveSum_apply]
    exact Finset.sum_congr rfl fun e he ↦ (hchild e (Finset.mem_filter.mp he).2).1
  have hQsum : childReactiveSum fromNode QPrev₁ j = childReactiveSum fromNode QPrev₂ j := by
    rw [childReactiveSum_apply, childReactiveSum_apply]
    exact Finset.sum_congr rfl fun e he ↦ (hchild e (Finset.mem_filter.mp he).2).2
  rw [endicoCLFVVCDispatch_apply, endicoCLFVVCDispatch_apply, hr, hx, hv, hpL, hqL, hpD, hvM, hs,
    hPsum, hQsum]

/-- **Stationary equilibrium exactness of ENDiCO-CLF VVC on a radial network**: at any fixed point
of the FPI boundary update (`1 + α ≠ 0`) solving `IsRadialDistFlow`, `(vPrev, PPrev, QPrev) =
(v, P, Q)`, the global state satisfies `Optimization.nodalNetBranchFlow` conservation,
`Optimization.IsDistFlowOhm`, and `Optimization.IsBranchACExact`, every non-root bus's reduced local
constants recover the exact global branch flows, and every bounded DER bus inhabits
`IsP1VVCFeasible`. -/
theorem endicoCLF_vvc_stationary_exactness {toNode : E → V} {fromNode : E → V} {i₀ : V}
    {eParent : V → E}
    (hParent : ∀ j : V, j ≠ i₀ → IsUniqueParentEdge fromNode toNode (eParent j) j)
    (hNoRootIn : ∀ e : E, toNode e ≠ i₀)
    {α v₀ : ℝ} (hα : 1 + α ≠ 0) {r xImp : E → ℝ}
    {pLoad qLoad pDER qDER v vPrev : V → ℝ} {P PPrev Q QPrev l : E → ℝ}
    (hfix : endicoCLFBoundaryUpdate α v vPrev P PPrev Q QPrev = (vPrev, PPrev, QPrev))
    (hv₀ : v i₀ = v₀) (hv_nn : ∀ i : V, 0 ≤ v i) (hl_nn : ∀ e : E, 0 ≤ l e)
    (hrad : IsRadialDistFlow fromNode i₀ eParent r xImp pLoad qLoad pDER qDER P Q v l) :
    (vPrev = v ∧ PPrev = P ∧ QPrev = Q) ∧
      (v i₀ = v₀ ∧
        (∀ j : V, j ≠ i₀ →
          Optimization.nodalNetBranchFlow fromNode toNode r P l j = -(pDER j - pLoad j)) ∧
        (∀ j : V, j ≠ i₀ →
          Optimization.nodalNetBranchFlow fromNode toNode xImp Q l j = -(qDER j - qLoad j)) ∧
        Optimization.IsDistFlowOhm fromNode toNode r xImp P Q v l ∧
        Optimization.IsBranchACExact fromNode P Q v l) ∧
      (∀ j : V, j ≠ i₀ →
        vPrev (fromNode (eParent j)) = v (fromNode (eParent j)) ∧
          vvcAggActive (childActiveSum fromNode PPrev j) (pLoad j) (pDER j) =
            P (eParent j) - r (eParent j) * l (eParent j) ∧
          aggReactive (childReactiveSum fromNode QPrev j) (qLoad j) =
            Q (eParent j) - xImp (eParent j) * l (eParent j) + qDER j) ∧
      (∀ (j : V) (vMin vMax sDR iRated : ℝ), j ≠ i₀ →
        0 < v (fromNode (eParent j)) →
        vMin ≤ v j → v j ≤ vMax → l (eParent j) ≤ iRated ^ 2 →
        IsVVCInverterFeasible sDR (pDER j) (qDER j) →
        IsP1VVCFeasible (r (eParent j)) (xImp (eParent j)) (vPrev (fromNode (eParent j)))
          (childActiveSum fromNode PPrev j) (childReactiveSum fromNode QPrev j)
          (pLoad j) (qLoad j) (pDER j) sDR vMin vMax iRated
          ![P (eParent j), Q (eParent j), v j, l (eParent j), qDER j]) := by
  rw [endicoCLFBoundaryUpdate_def, Prod.mk.injEq, Prod.mk.injEq] at hfix
  have hv_eq : vPrev = v := funext fun i ↦
    ((fpiUpdate_eq_self_iff hα _ _).mp (congrFun hfix.1 i)).symm
  have hP_eq : PPrev = P := funext fun e ↦
    ((fpiUpdate_eq_self_iff hα _ _).mp (congrFun hfix.2.1 e)).symm
  have hQ_eq : QPrev = Q := funext fun e ↦
    ((fpiUpdate_eq_self_iff hα _ _).mp (congrFun hfix.2.2 e)).symm
  have hglob := (isRadialDistFlow_iff_branchFlow hParent hNoRootIn r xImp pLoad qLoad pDER qDER
    P Q v l v₀).mp ⟨hv₀, hv_nn, hl_nn, hrad⟩
  rw [isRadialDistFlow_iff] at hrad
  refine ⟨⟨hv_eq, hP_eq, hQ_eq⟩, hglob, fun j hj ↦ ?_, fun j vMin vMax sDR iRated hj hvp hv_lo
      hv_hi hl_hi hinv ↦ ?_⟩
  · obtain ⟨hbalP, hbalQ, -, -⟩ := hrad j hj
    rw [hv_eq, hP_eq, hQ_eq, vvcAggActive_apply, aggReactive_apply, childActiveSum_apply,
      childReactiveSum_apply]; exact ⟨rfl, by linarith, by linarith⟩
  · obtain ⟨hbalP, hbalQ, hohm, hac⟩ := hrad j hj
    rw [isP1VVCFeasible_iff, hv_eq, hP_eq, hQ_eq, childActiveSum_apply, childReactiveSum_apply]
    refine ⟨hvp, ?_, ?_, ?_, ?_, hv_lo, hv_hi, hl_hi, hinv⟩
    · simp only [Matrix.cons_val]; exact hbalP
    · simp only [Matrix.cons_val]; exact hbalQ
    · simp only [Matrix.cons_val]; exact hohm
    · simp only [Matrix.cons_val]; exact (eq_div_iff hvp.ne').mpr (by linarith [hac])

end VVCController

end Papers.arxiv_2109_01208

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

/-!
# Analytical Closed-Form Solution for Volt-Watt Control (VWC) and ENDiCO-CLF Controller

Formalization of the Volt-Watt Control (VWC) local optimization analysis and feedback-based
ENDiCO-CLF distributed controller from Rabayet Sadnan, Tom Asaki, and Anamika Dubey,
*Online Distributed Optimization in Radial Power Distribution Systems: Closed-Form Expressions*
(`arXiv:2109.01208v1`, Sections III-B and III-C):

1. **Problem P3, parametric linear solution, and VWC elliptic locus** (`IsP3VWCFeasible`,
   `vwcLinParam`, `vwcConicLocus`, `vwcConicCenterL`/`vwcConicCenterU`, `vwcMaxGenDispatch`).
2. **Lossless voltage-cap quadratic, active-reactive duality, and VWC dispatch** (`vwcQuadA`/
   `vwcQuadB`/`vwcQuadC`, `vwcVoltageUpperBound`, `vwcVoltageFarRoot`, `vwcClosedFormDispatch`,
   `vwcClampedDispatch`).
3. **Exact AC voltage-cap analysis and source discrepancies** (`receiving_ac_exact_eq`,
   `vwcExactVoltageUpperBound`, `isP1VWCOptimal_exactDispatch`, `vwcClosedFormDispatch_neg_witness`,
   `p1VWC_exact_optimal_witness`).
4. **Online feedback-based ENDiCO-CLF controller (Algorithm 1)** (`childActiveSum`,
   `childReactiveSum`, `endicoCLFVWCDispatch`, `endicoCLFBoundaryUpdate`,
   `endicoCLFVWCDispatch_congr_local`, `endicoCLF_stationary_exactness`).

## Main declarations

- `Papers.arxiv_2109_01208.IsP3VWCFeasible`, `isP1VWCFeasible_iff_isP3VWCFeasible`,
  `vwcLinParam`, `vwc_linear_equalities_iff`, `vwcConicLocus`,
  `vwcConicLocus_eq_singleBranchConicLocus`, `vwcConicDiscriminant_neg`,
  `isCompact_vwcConicLocus`, `vwcConicCenterL`, `vwcConicCenterU`,
  `vwcConicCenter_eq_conicQuotient`, `nonempty_vwcConicLocus_iff`, `vwcMaxGenCurrent`,
  `vwcMaxGenDispatch`, `snd_le_vwcMaxGenDispatch`, `eq_maxGen_iff_of_mem_vwcConicLocus`.
- `vwcQuadA`, `vwcQuadB`, `vwcQuadC`, `vwcVoltageUpperBound`, `vwcVoltageFarRoot`,
  `vwcClosedFormDispatch`, `vwcClampedDispatch`, `vwcVoltageUpperBound_symm_vvc`,
  `vwc_lossless_voltage_le_iff_quad`, `vwc_quad_nonneg_iff_le_or_ge`.
- `receiving_ac_exact_eq`, `vwcExactQuadA`, `vwcExactQuadB`, `vwcExactQuadC`,
  `vwcExactVoltageUpperBound`, `vwcExactVoltageFarRoot`, `vwc_exact_voltage_le_iff_quad`,
  `isP1VWCOptimal_exactDispatch`, `vwcExactVoltageUpperBound_le_vwcVoltageUpperBound`,
  `vwcClosedFormDispatch_neg_witness`, `p1VWC_exact_optimal_witness`.
- `childActiveSum`, `childReactiveSum`, `endicoCLFVWCDispatch`, `endicoCLFBoundaryUpdate`,
  `fpiUpdate_eq_self_iff`, `endicoCLFVWCDispatch_congr_local`, `endicoCLF_stationary_exactness`.

## Source correspondence

Anchored to `SGC2021.tex` (`arXiv:2109.01208v1`):
- Section III-B, Problem P3:
  `IsP3VWCFeasible`, `isP1VWCFeasible_iff_isP3VWCFeasible`, `vwcLinParam`,
  `vwc_linear_equalities_iff`, `vwcConicLocus`, `vwcConicLocus_eq_singleBranchConicLocus`,
  `isCompact_vwcConicLocus`, `vwcConicCenterL`, `vwcConicCenterU`, `nonempty_vwcConicLocus_iff`,
  `vwcMaxGenCurrent`, `vwcMaxGenDispatch`.
- Section III-B, Equations (18)--(19): `vwcQuadA`, `vwcQuadB`,
  `vwcQuadC`, `vwcVoltageUpperBound`, `vwcVoltageFarRoot`, `vwcClosedFormDispatch`,
  `vwcClampedDispatch`, `vwcVoltageUpperBound_symm_vvc`, `vwc_lossless_voltage_le_iff_quad`,
  `vwc_quad_nonneg_iff_le_or_ge`, `vwcExactVoltageUpperBound`, `isP1VWCOptimal_exactDispatch`.
- Section III-C, Algorithm 1: `childActiveSum`,
  `childReactiveSum`, `endicoCLFVWCDispatch`, `endicoCLFBoundaryUpdate`,
  `endicoCLFVWCDispatch_congr_local`, `endicoCLF_stationary_exactness`.

## Formalization Notes

1. Eq. (19) omits $0 \le p_{Dj}$ from Eq. (3), yielding
   negative dispatches when $x_5^{vub} < 0$ (`vwcClosedFormDispatch_neg_witness`).
2. Eq. (18) uses $x_4 \approx ((P - x_5)^2 + Q^2)/V$, underestimating voltage
   rise for $V < u_3$; $(P - x_5)^2 + Q^2 = v_j l_{ij}$ yields `vwcExactVoltageUpperBound`.
-/

@[expose] public section

namespace Papers.arxiv_2109_01208

/-! ### 1. Problem P3, Parametric Linear Solution, and VWC Elliptic Locus -/

section ProblemP3AndEllipse

/-- Reduced five-variable feasibility predicate for VWC Problem P3 on `x : Fin 5 → ℝ`, with
constants `P = vwcAggActive pChildSum pLoad`, `Q = aggReactive qChildSum qLoad`, `V = vParent`,
`z1 = r`, `z2 = xImp`, and box bounds `l ≤ x ≤ u`. -/
def IsP3VWCFeasible (P Q V z1 z2 : ℝ) (l u x : Fin 5 → ℝ) : Prop :=
  x 0 = z1 * x 3 + P - x 4 ∧ x 1 = z2 * x 3 + Q ∧
    x 2 = V - 2 * (z1 * x 0 + z2 * x 1) + (z1 ^ 2 + z2 ^ 2) * x 3 ∧
    V * x 3 = (x 0) ^ 2 + (x 1) ^ 2 ∧ ∀ k : Fin 5, l k ≤ x k ∧ x k ≤ u k
theorem isP3VWCFeasible_def (P Q V z1 z2 : ℝ) (l u x : Fin 5 → ℝ) :
    IsP3VWCFeasible P Q V z1 z2 l u x =
      (x 0 = z1 * x 3 + P - x 4 ∧ x 1 = z2 * x 3 + Q ∧
        x 2 = V - 2 * (z1 * x 0 + z2 * x 1) + (z1 ^ 2 + z2 ^ 2) * x 3 ∧
        V * x 3 = (x 0) ^ 2 + (x 1) ^ 2 ∧ ∀ k : Fin 5, l k ≤ x k ∧ x k ≤ u k) := rfl
@[simp, grind =] theorem isP3VWCFeasible_iff (P Q V z1 z2 : ℝ) (l u x : Fin 5 → ℝ) :
    IsP3VWCFeasible P Q V z1 z2 l u x ↔
      x 0 = z1 * x 3 + P - x 4 ∧ x 1 = z2 * x 3 + Q ∧
        x 2 = V - 2 * (z1 * x 0 + z2 * x 1) + (z1 ^ 2 + z2 ^ 2) * x 3 ∧
        V * x 3 = (x 0) ^ 2 + (x 1) ^ 2 ∧ ∀ k : Fin 5, l k ≤ x k ∧ x k ≤ u k := .rfl

/-- Exact equivalence between Problem P1 VWC feasibility `IsP1VWCFeasible` and Problem P3
feasibility `IsP3VWCFeasible` when `0 < vParent` and the box bounds `l, u` match `(vMin, vMax)`,
`[0, iRated ^ 2]`, `[0, sDR]` on components `2, 3, 4` and enclose `√(vParent * iRated ^ 2)` on
components `0, 1`. -/
theorem isP1VWCFeasible_iff_isP3VWCFeasible
    {r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated B : ℝ}
    (hv : 0 < vParent) (hB : 0 ≤ B) (hBi : vParent * iRated ^ 2 ≤ B ^ 2) (x : Fin 5 → ℝ) :
    IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated x ↔
      IsP3VWCFeasible (vwcAggActive pChildSum pLoad) (aggReactive qChildSum qLoad)
        vParent r xImp ![-B, -B, vMin, 0, 0] ![B, B, vMax, iRated ^ 2, sDR] x := by
  rw [isP1VWCFeasible_iff_p3, isP3VWCFeasible_iff, isVWCInverterFeasible_iff]
  constructor
  · rintro ⟨-, hx0, hx1, hx2, hac, hv_lo, hv_hi, hl_hi, -, hx4_lo, hx4_hi⟩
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
      hx4_lo, hx4_hi]
  · rintro ⟨hx0, hx1, hx2, hac, hbox⟩
    have h2 := hbox 2; have h3 := hbox 3; have h4 := hbox 4
    simp only [Matrix.cons_val] at h2 h3 h4
    exact ⟨hv, hx0, hx1, hx2, hac, h2.1, h2.2, h3.2, rfl, h4.1, h4.2⟩

/-- Parametric linear solution `x(x4, x5)` for the affine equalities of Problem P3. -/
def vwcLinParam (P Q V z1 z2 x4 x5 : ℝ) : Fin 5 → ℝ :=
  ![P + z1 * x4 - x5, Q + z2 * x4,
    V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * x4 + 2 * z1 * x5, x4, x5]
theorem vwcLinParam_def (P Q V z1 z2 x4 x5 : ℝ) : vwcLinParam P Q V z1 z2 x4 x5 =
    ![P + z1 * x4 - x5, Q + z2 * x4,
      V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * x4 + 2 * z1 * x5, x4, x5] := rfl
@[simp, grind =] theorem vwcLinParam_zero (P Q V z1 z2 x4 x5 : ℝ) :
    vwcLinParam P Q V z1 z2 x4 x5 0 = P + z1 * x4 - x5 := rfl
@[simp, grind =] theorem vwcLinParam_one (P Q V z1 z2 x4 x5 : ℝ) :
    vwcLinParam P Q V z1 z2 x4 x5 1 = Q + z2 * x4 := rfl
@[simp, grind =] theorem vwcLinParam_two (P Q V z1 z2 x4 x5 : ℝ) :
    vwcLinParam P Q V z1 z2 x4 x5 2 =
      V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * x4 + 2 * z1 * x5 := rfl
@[simp, grind =] theorem vwcLinParam_three (P Q V z1 z2 x4 x5 : ℝ) :
    vwcLinParam P Q V z1 z2 x4 x5 3 = x4 := rfl
@[simp, grind =] theorem vwcLinParam_four (P Q V z1 z2 x4 x5 : ℝ) :
    vwcLinParam P Q V z1 z2 x4 x5 4 = x5 := rfl

/-- Exact equivalence between the three linear constraints of Problem P3 and the parametric
representation `x = vwcLinParam P Q V z1 z2 (x 3) (x 4)`. -/
theorem vwc_linear_equalities_iff (P Q V z1 z2 : ℝ) (x : Fin 5 → ℝ) :
    (x 0 = z1 * x 3 + P - x 4 ∧ x 1 = z2 * x 3 + Q ∧
        x 2 = V - 2 * (z1 * x 0 + z2 * x 1) + (z1 ^ 2 + z2 ^ 2) * x 3) ↔
      x = vwcLinParam P Q V z1 z2 (x 3) (x 4) := by
  constructor
  · rintro ⟨hx0, hx1, hx2⟩; funext k; fin_cases k
    · change x 0 = vwcLinParam P Q V z1 z2 (x 3) (x 4) 0; rw [vwcLinParam_zero]; linarith
    · change x 1 = vwcLinParam P Q V z1 z2 (x 3) (x 4) 1; rw [vwcLinParam_one]; linarith
    · change x 2 = vwcLinParam P Q V z1 z2 (x 3) (x 4) 2
      rw [vwcLinParam_two, hx2, hx0, hx1]; ring
    · rfl
    · rfl
  · intro hx; rw [hx, vwcLinParam_zero, vwcLinParam_one, vwcLinParam_two, vwcLinParam_three,
      vwcLinParam_four]; exact ⟨by ring, by ring, by ring⟩

/-- Planar AC-exact solution locus for VWC Problem P3. -/
def vwcConicLocus (P Q V z1 z2 : ℝ) : Set (ℝ × ℝ) :=
  {x45 | (P + z1 * x45.1 - x45.2) ^ 2 + (Q + z2 * x45.1) ^ 2 - V * x45.1 = 0}
theorem vwcConicLocus_def (P Q V z1 z2 : ℝ) : vwcConicLocus P Q V z1 z2 =
    {x45 | (P + z1 * x45.1 - x45.2) ^ 2 + (Q + z2 * x45.1) ^ 2 - V * x45.1 = 0} := rfl
@[simp, grind =] theorem mem_vwcConicLocus_iff {P Q V z1 z2 : ℝ} {x45 : ℝ × ℝ} :
    x45 ∈ vwcConicLocus P Q V z1 z2 ↔
      (P + z1 * x45.1 - x45.2) ^ 2 + (Q + z2 * x45.1) ^ 2 - V * x45.1 = 0 := .rfl

/-- Active-reactive conic duality: `vwcConicLocus P Q V z1 z2` equals
`Optimization.singleBranchConicLocus Q P V z2 z1`. -/
theorem vwcConicLocus_eq_singleBranchConicLocus (P Q V z1 z2 : ℝ) :
    vwcConicLocus P Q V z1 z2 = Optimization.singleBranchConicLocus Q P V z2 z1 := by
  ext ⟨x4, x5⟩
  rw [mem_vwcConicLocus_iff, Optimization.mem_singleBranchConicLocus_iff,
    Optimization.singleBranchConicPoly_def]
  rw [show (P + z1 * x4 - x5) ^ 2 + (Q + z2 * x4) ^ 2 - V * x4 =
    (Q + z2 * x4) ^ 2 + (P - x5 + z1 * x4) ^ 2 - V * x4 by ring]

/-- Negative conic discriminant `-4 * z2 ^ 2 < 0` establishing elliptic type when `z2 ≠ 0`. -/
theorem vwcConicDiscriminant_neg {z2 : ℝ} (hz2 : z2 ≠ 0) (z1 : ℝ) :
    Optimization.singleBranchConicDiscriminant z2 z1 < 0 :=
  Optimization.singleBranchConicDiscriminant_neg hz2 z1

/-- Compactness of `vwcConicLocus P Q V z1 z2` in `ℝ × ℝ` when `z2 ≠ 0`. -/
theorem isCompact_vwcConicLocus {z2 : ℝ} (hz2 : z2 ≠ 0) (P Q V z1 : ℝ) :
    IsCompact (vwcConicLocus P Q V z1 z2) := by
  rw [vwcConicLocus_eq_singleBranchConicLocus]
  exact Optimization.isCompact_singleBranchConicLocus hz2 Q P V z1

/-- Current coordinate `(V - 2 * Q * z2) / (2 * z2 ^ 2)` of the center of `vwcConicLocus`. -/
noncomputable def vwcConicCenterL (Q V z2 : ℝ) : ℝ := (V - 2 * Q * z2) / (2 * z2 ^ 2)
theorem vwcConicCenterL_def (Q V z2 : ℝ) :
    vwcConicCenterL Q V z2 = (V - 2 * Q * z2) / (2 * z2 ^ 2) := rfl

/-- Active-power coordinate `(V * z1 + 2 * P * z2 ^ 2 - 2 * Q * z2 * z1) / (2 * z2 ^ 2)` of the
center of `vwcConicLocus`. -/
noncomputable def vwcConicCenterU (P Q V z1 z2 : ℝ) : ℝ :=
  (V * z1 + 2 * P * z2 ^ 2 - 2 * Q * z2 * z1) / (2 * z2 ^ 2)
theorem vwcConicCenterU_def (P Q V z1 z2 : ℝ) : vwcConicCenterU P Q V z1 z2 =
    (V * z1 + 2 * P * z2 ^ 2 - 2 * Q * z2 * z1) / (2 * z2 ^ 2) := rfl

/-- Identification of `vwcConicCenterL` with `Optimization.singleBranchConicCenterL Q V z2`. -/
theorem vwcConicCenterL_eq_singleBranch (Q V z2 : ℝ) :
    vwcConicCenterL Q V z2 = Optimization.singleBranchConicCenterL Q V z2 := rfl

/-- Identification of `vwcConicCenterU` with `Optimization.singleBranchConicCenterU Q P V z2 z1`.
-/
theorem vwcConicCenterU_eq_singleBranch (P Q V z1 z2 : ℝ) :
    vwcConicCenterU P Q V z1 z2 = Optimization.singleBranchConicCenterU Q P V z2 z1 := rfl

/-- Affine relation `x_5^0 = P + z1 * x_4^0` between the VWC ellipse center coordinates. -/
theorem vwcConicCenterU_eq {z2 : ℝ} (hz2 : z2 ≠ 0) (P Q V z1 : ℝ) :
    vwcConicCenterU P Q V z1 z2 = P + z1 * vwcConicCenterL Q V z2 := by
  rw [vwcConicCenterU_eq_singleBranch, vwcConicCenterL_eq_singleBranch]
  exact Optimization.singleBranchConicCenterU_eq hz2 Q P V z1

/-- Cramer quotient characterization of the VWC ellipse center `(x_4^0, x_5^0)` for `z2 ≠ 0`. -/
theorem vwcConicCenter_eq_conicQuotient {z2 : ℝ} (hz2 : z2 ≠ 0) (P Q V z1 : ℝ) :
    let A := z2 ^ 2 + z1 ^ 2; let B := -2 * z1; let C : ℝ := 1
    let D := 2 * Q * z2 + 2 * P * z1 - V; let E := -2 * P
    vwcConicCenterL Q V z2 = (2 * C * D - B * E) / (B ^ 2 - 4 * A * C) ∧
      vwcConicCenterU P Q V z1 z2 = (2 * A * E - B * D) / (B ^ 2 - 4 * A * C) := by
  rw [vwcConicCenterL_eq_singleBranch, vwcConicCenterU_eq_singleBranch]
  exact Optimization.singleBranchConicCenter_eq_conicQuotient hz2 Q P V z1

/-- Exact solvability criterion for the VWC ellipse when `z2 ≠ 0` and `0 < V`: `vwcConicLocus` is
nonempty if and only if `4 * Q * z2 ≤ V`. -/
theorem nonempty_vwcConicLocus_iff {z2 : ℝ} (hz2 : z2 ≠ 0) {V : ℝ} (hV : 0 < V) (P Q z1 : ℝ) :
    (vwcConicLocus P Q V z1 z2).Nonempty ↔ 4 * Q * z2 ≤ V := by
  rw [vwcConicLocus_eq_singleBranchConicLocus]
  exact Optimization.nonempty_singleBranchConicLocus_iff hz2 hV P z1

/-- Squared current `x4` achieving the unconstrained maximum active generation `x5` on the VWC
ellipse `vwcConicLocus`. -/
noncomputable def vwcMaxGenCurrent (Q V z1 z2 : ℝ) : ℝ :=
  vwcConicCenterL Q V z2 +
    z1 * Real.sqrt ((z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2)) /
      (2 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2))
theorem vwcMaxGenCurrent_def (Q V z1 z2 : ℝ) :
    vwcMaxGenCurrent Q V z1 z2 = vwcConicCenterL Q V z2 +
      z1 * Real.sqrt ((z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2)) /
        (2 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2)) := rfl

/-- Unconstrained maximum active generation `x5` on the VWC ellipse `vwcConicLocus`. -/
noncomputable def vwcMaxGenDispatch (P Q V z1 z2 : ℝ) : ℝ :=
  vwcConicCenterU P Q V z1 z2 +
    Real.sqrt ((z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2)) / (2 * z2 ^ 2)
theorem vwcMaxGenDispatch_def (P Q V z1 z2 : ℝ) :
    vwcMaxGenDispatch P Q V z1 z2 = vwcConicCenterU P Q V z1 z2 +
      Real.sqrt ((z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2)) / (2 * z2 ^ 2) := rfl

/-- Attainment of `(vwcMaxGenCurrent Q V z1 z2, vwcMaxGenDispatch P Q V z1 z2)` on
`vwcConicLocus P Q V z1 z2` under `z2 ≠ 0`, `0 < V`, and `4 * Q * z2 ≤ V`. -/
theorem mem_vwcConicLocus_maxGen {z2 : ℝ} (hz2 : z2 ≠ 0) {V : ℝ} (hV : 0 < V)
    {Q : ℝ} (hfeas : 4 * Q * z2 ≤ V) (P z1 : ℝ) :
    (vwcMaxGenCurrent Q V z1 z2, vwcMaxGenDispatch P Q V z1 z2) ∈
      vwcConicLocus P Q V z1 z2 := by
  have hz_pos : 0 < z1 ^ 2 + z2 ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg z1) (sq_pos_of_ne_zero hz2)
  have hrad_nn : 0 ≤ (z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2) :=
    mul_nonneg (mul_nonneg hz_pos.le hV.le) (sub_nonneg.mpr hfeas)
  set W := Real.sqrt ((z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2))
  have hW_sq : W ^ 2 = (z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2) := Real.sq_sqrt hrad_nn
  rw [vwcConicLocus_eq_singleBranchConicLocus, Optimization.mem_singleBranchConicLocus_iff,
    Optimization.singleBranchConicPoly_eq_centered hz2, vwcMaxGenCurrent_def, vwcMaxGenDispatch_def,
    vwcConicCenterL_eq_singleBranch, vwcConicCenterU_eq_singleBranch]
  have hdl : vwcConicCenterL Q V z2 + z1 * W / (2 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2)) -
      Optimization.singleBranchConicCenterL Q V z2 =
      z1 * W / (2 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2)) := by
    rw [vwcConicCenterL_eq_singleBranch]; ring
  have hdu : Optimization.singleBranchConicCenterU Q P V z2 z1 + W / (2 * z2 ^ 2) -
      Optimization.singleBranchConicCenterU Q P V z2 z1 = W / (2 * z2 ^ 2) := by ring
  dsimp only
  change z2 ^ 2 * (vwcConicCenterL Q V z2 + z1 * W / (2 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2)) -
        Optimization.singleBranchConicCenterL Q V z2) ^ 2 +
      (z1 * (vwcConicCenterL Q V z2 + z1 * W / (2 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2)) -
        Optimization.singleBranchConicCenterL Q V z2) -
        (Optimization.singleBranchConicCenterU Q P V z2 z1 + W / (2 * z2 ^ 2) -
          Optimization.singleBranchConicCenterU Q P V z2 z1)) ^ 2 -
      V * (V - 4 * Q * z2) / (4 * z2 ^ 2) = 0
  rw [hdl, hdu]; have hz_ne : z1 ^ 2 + z2 ^ 2 ≠ 0 := hz_pos.ne'
  calc
    z2 ^ 2 * (z1 * W / (2 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2))) ^ 2 +
        (z1 * (z1 * W / (2 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2))) - W / (2 * z2 ^ 2)) ^ 2 -
        V * (V - 4 * Q * z2) / (4 * z2 ^ 2)
      = W ^ 2 / (4 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2)) - V * (V - 4 * Q * z2) / (4 * z2 ^ 2) := by
          field_simp [hz2, hz_ne]; ring
    _ = 0 := by rw [hW_sq]; field_simp [hz2, hz_ne]; ring

private lemma vwcConicLocus_rad_nonneg {P Q V z1 z2 : ℝ} (hz2 : z2 ≠ 0) {x45 : ℝ × ℝ}
    (hx : x45 ∈ vwcConicLocus P Q V z1 z2) :
    let Rsq := V * (V - 4 * Q * z2) / (4 * z2 ^ 2)
    z2 ^ 2 * (x45.1 - Optimization.singleBranchConicCenterL Q V z2) ^ 2 +
        (z1 * (x45.1 - Optimization.singleBranchConicCenterL Q V z2) -
          (x45.2 - Optimization.singleBranchConicCenterU Q P V z2 z1)) ^ 2 = Rsq ∧
      0 ≤ (z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2) := by
  intro Rsq
  rw [vwcConicLocus_eq_singleBranchConicLocus, Optimization.mem_singleBranchConicLocus_iff,
    Optimization.singleBranchConicPoly_eq_centered hz2] at hx
  have hcircle :
      z2 ^ 2 * (x45.1 - Optimization.singleBranchConicCenterL Q V z2) ^ 2 +
          (z1 * (x45.1 - Optimization.singleBranchConicCenterL Q V z2) -
            (x45.2 - Optimization.singleBranchConicCenterU Q P V z2 z1)) ^ 2 = Rsq := by
    dsimp [Rsq]; linarith
  have hRsq_nn : 0 ≤ Rsq := by rw [← hcircle]; positivity
  have hmul : 0 ≤ (z1 ^ 2 + z2 ^ 2) * Rsq * (4 * z2 ^ 2) := by positivity
  have heq : (z1 ^ 2 + z2 ^ 2) * Rsq * (4 * z2 ^ 2) =
      (z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2) := by dsimp [Rsq]; field_simp [hz2]
  exact ⟨hcircle, by rwa [← heq]⟩

/-- Global upper bound `x45.2 ≤ vwcMaxGenDispatch P Q V z1 z2` (equivalently global optimality of
`min (-x5)`) across `vwcConicLocus P Q V z1 z2` when `z2 ≠ 0`. -/
theorem snd_le_vwcMaxGenDispatch {P Q V z1 z2 : ℝ} (hz2 : z2 ≠ 0) {x45 : ℝ × ℝ}
    (hx : x45 ∈ vwcConicLocus P Q V z1 z2) : x45.2 ≤ vwcMaxGenDispatch P Q V z1 z2 := by
  obtain ⟨hcircle, hrad_nn⟩ := vwcConicLocus_rad_nonneg hz2 hx
  set lc := Optimization.singleBranchConicCenterL Q V z2
  set uc := Optimization.singleBranchConicCenterU Q P V z2 z1
  set Rsq := V * (V - 4 * Q * z2) / (4 * z2 ^ 2); set δ := x45.1 - lc
  set w := z1 * δ - (x45.2 - uc)
  have hlagrange : (z2 ^ 2 + z1 ^ 2) * (z2 ^ 2 * δ ^ 2 + w ^ 2) - z2 ^ 2 * (z1 * δ - w) ^ 2 =
      (z2 ^ 2 * δ + z1 * w) ^ 2 := by ring
  have hbound_sq : z2 ^ 2 * (x45.2 - uc) ^ 2 ≤ (z1 ^ 2 + z2 ^ 2) * Rsq := by
    rw [show x45.2 - uc = z1 * δ - w by dsimp [w]; ring]
    nlinarith [sq_nonneg (z2 ^ 2 * δ + z1 * w), hcircle, hlagrange]
  set W := Real.sqrt ((z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2))
  have hsq_le : (x45.2 - uc) ^ 2 ≤ (W / (2 * z2 ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hrad_nn]
    calc (x45.2 - uc) ^ 2 = (z2 ^ 2 * (x45.2 - uc) ^ 2) / z2 ^ 2 := by field_simp [hz2]
      _ ≤ ((z1 ^ 2 + z2 ^ 2) * Rsq) / z2 ^ 2 := div_le_div_of_nonneg_right hbound_sq (sq_nonneg z2)
      _ = ((z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2)) / (2 * z2 ^ 2) ^ 2 := by
          dsimp [Rsq]; field_simp [hz2]; ring
  have habs : |x45.2 - uc| ≤ W / (2 * z2 ^ 2) :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  have hle : x45.2 ≤ uc + W / (2 * z2 ^ 2) := by linarith [(abs_le.mp habs).2]
  rwa [vwcMaxGenDispatch_def, vwcConicCenterU_eq_singleBranch]

/-- Uniqueness of the unconstrained maximum-generation point on `vwcConicLocus P Q V z1 z2` for
`z2 ≠ 0`. -/
theorem eq_maxGen_iff_of_mem_vwcConicLocus {P Q V z1 z2 : ℝ} (hz2 : z2 ≠ 0) {x45 : ℝ × ℝ}
    (hx : x45 ∈ vwcConicLocus P Q V z1 z2) :
    x45.2 = vwcMaxGenDispatch P Q V z1 z2 ↔
      x45 = (vwcMaxGenCurrent Q V z1 z2, vwcMaxGenDispatch P Q V z1 z2) := by
  refine ⟨fun h2 ↦ Prod.ext ?_ h2, fun hpair ↦ congrArg Prod.snd hpair⟩
  obtain ⟨hcircle, hrad_nn⟩ := vwcConicLocus_rad_nonneg hz2 hx
  set lc := Optimization.singleBranchConicCenterL Q V z2
  set uc := Optimization.singleBranchConicCenterU Q P V z2 z1
  set Rsq := V * (V - 4 * Q * z2) / (4 * z2 ^ 2)
  set W := Real.sqrt ((z1 ^ 2 + z2 ^ 2) * V * (V - 4 * Q * z2))
  have hdu : x45.2 - uc = W / (2 * z2 ^ 2) := by
    rw [h2, vwcMaxGenDispatch_def, vwcConicCenterU_eq_singleBranch]; ring
  set δ := x45.1 - lc; set w := z1 * δ - (x45.2 - uc)
  have hzero_sq : (z2 ^ 2 * δ + z1 * w) ^ 2 = 0 := by
    have hlag : (z2 ^ 2 + z1 ^ 2) * (z2 ^ 2 * δ ^ 2 + w ^ 2) - z2 ^ 2 * (z1 * δ - w) ^ 2 =
        (z2 ^ 2 * δ + z1 * w) ^ 2 := by ring
    have hrhs : z2 ^ 2 * (z1 * δ - w) ^ 2 = (z2 ^ 2 + z1 ^ 2) * Rsq := by
      rw [show z1 * δ - w = x45.2 - uc by dsimp [w]; ring, hdu]
      dsimp [Rsq]; rw [div_pow, Real.sq_sqrt hrad_nn]; field_simp [hz2]; ring
    rw [hcircle, hrhs] at hlag; linarith
  have hδ_eq : (z1 ^ 2 + z2 ^ 2) * δ = z1 * (x45.2 - uc) := by
    have hzero := sq_eq_zero_iff.mp hzero_sq; dsimp [w] at hzero; linarith
  have hz_ne : z1 ^ 2 + z2 ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg z1) (sq_pos_of_ne_zero hz2)).ne'
  have hδ_sol : δ = z1 * W / (2 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2)) := by
    rw [hdu] at hδ_eq
    calc δ = ((z1 ^ 2 + z2 ^ 2) * δ) / (z1 ^ 2 + z2 ^ 2) := by field_simp [hz_ne]
      _ = (z1 * (W / (2 * z2 ^ 2))) / (z1 ^ 2 + z2 ^ 2) := by rw [hδ_eq]
      _ = z1 * W / (2 * z2 ^ 2 * (z1 ^ 2 + z2 ^ 2)) := by field_simp [hz_ne, hz2]
  rw [vwcMaxGenCurrent_def, vwcConicCenterL_eq_singleBranch]
  linarith [show x45.1 - lc = δ from rfl]

end ProblemP3AndEllipse

/-! ### 2. Lossless Voltage-Cap Quadratic, Duality, and Closed-Form VWC Dispatch -/

section LosslessVoltageQuadratic

/-- Leading quadratic coefficient `(z1 ^ 2 + z2 ^ 2) / (2 * z1 * V)` in Eq. (18). -/
noncomputable def vwcQuadA (z1 z2 V : ℝ) : ℝ := (z1 ^ 2 + z2 ^ 2) / (2 * z1 * V)
theorem vwcQuadA_def (z1 z2 V : ℝ) :
    vwcQuadA z1 z2 V = (z1 ^ 2 + z2 ^ 2) / (2 * z1 * V) := rfl

/-- Linear quadratic coefficient `-(((z1 ^ 2 + z2 ^ 2) * P) / (z1 * V) + 1)` in Eq. (18). -/
noncomputable def vwcQuadB (z1 z2 P V : ℝ) : ℝ := -(((z1 ^ 2 + z2 ^ 2) * P) / (z1 * V) + 1)
theorem vwcQuadB_def (z1 z2 P V : ℝ) :
    vwcQuadB z1 z2 P V = -(((z1 ^ 2 + z2 ^ 2) * P) / (z1 * V) + 1) := rfl

/-- Constant quadratic coefficient in the lossless VWC voltage upper-bound inequality. -/
noncomputable def vwcQuadC (z1 z2 P Q V u3 : ℝ) : ℝ :=
  P + (z2 / z1) * Q + (1 / (2 * z1)) * (u3 - V) +
    ((z1 ^ 2 + z2 ^ 2) / (2 * z1 * V)) * (P ^ 2 + Q ^ 2)
theorem vwcQuadC_def (z1 z2 P Q V u3 : ℝ) :
    vwcQuadC z1 z2 P Q V u3 = P + (z2 / z1) * Q + (1 / (2 * z1)) * (u3 - V) +
      ((z1 ^ 2 + z2 ^ 2) / (2 * z1 * V)) * (P ^ 2 + Q ^ 2) := rfl

/-- Near voltage-cap root `(-b - √(b ^ 2 - 4 * a * c)) / (2 * a)` of Eq. (18). -/
noncomputable def vwcVoltageUpperBound (z1 z2 P Q V u3 : ℝ) : ℝ :=
  (-vwcQuadB z1 z2 P V - Real.sqrt ((vwcQuadB z1 z2 P V) ^ 2 -
    4 * vwcQuadA z1 z2 V * vwcQuadC z1 z2 P Q V u3)) / (2 * vwcQuadA z1 z2 V)
theorem vwcVoltageUpperBound_def (z1 z2 P Q V u3 : ℝ) :
    vwcVoltageUpperBound z1 z2 P Q V u3 = (-vwcQuadB z1 z2 P V -
      Real.sqrt ((vwcQuadB z1 z2 P V) ^ 2 - 4 * vwcQuadA z1 z2 V * vwcQuadC z1 z2 P Q V u3)) /
      (2 * vwcQuadA z1 z2 V) := rfl

/-- Far voltage-cap root `(-b + √(b ^ 2 - 4 * a * c)) / (2 * a)` of Eq. (18). -/
noncomputable def vwcVoltageFarRoot (z1 z2 P Q V u3 : ℝ) : ℝ :=
  (-vwcQuadB z1 z2 P V + Real.sqrt ((vwcQuadB z1 z2 P V) ^ 2 -
    4 * vwcQuadA z1 z2 V * vwcQuadC z1 z2 P Q V u3)) / (2 * vwcQuadA z1 z2 V)
theorem vwcVoltageFarRoot_def (z1 z2 P Q V u3 : ℝ) :
    vwcVoltageFarRoot z1 z2 P Q V u3 = (-vwcQuadB z1 z2 P V +
      Real.sqrt ((vwcQuadB z1 z2 P V) ^ 2 - 4 * vwcQuadA z1 z2 V * vwcQuadC z1 z2 P Q V u3)) /
      (2 * vwcQuadA z1 z2 V) := rfl

/-- Closed-form VWC active-power dispatch `min (vwcVoltageUpperBound z1 z2 P Q V u3) u5`. -/
noncomputable def vwcClosedFormDispatch (z1 z2 P Q V u3 u5 : ℝ) : ℝ :=
  min (vwcVoltageUpperBound z1 z2 P Q V u3) u5
theorem vwcClosedFormDispatch_def (z1 z2 P Q V u3 u5 : ℝ) :
    vwcClosedFormDispatch z1 z2 P Q V u3 u5 = min (vwcVoltageUpperBound z1 z2 P Q V u3) u5 := rfl

/-- Nonnegativity-guarded VWC dispatch `max 0 (vwcClosedFormDispatch z1 z2 P Q V u3 u5)`. -/
noncomputable def vwcClampedDispatch (z1 z2 P Q V u3 u5 : ℝ) : ℝ :=
  max 0 (vwcClosedFormDispatch z1 z2 P Q V u3 u5)
theorem vwcClampedDispatch_def (z1 z2 P Q V u3 u5 : ℝ) :
    vwcClampedDispatch z1 z2 P Q V u3 u5 = max 0 (vwcClosedFormDispatch z1 z2 P Q V u3 u5) := rfl

/-- `vwcClosedFormDispatch` never exceeds `vwcVoltageUpperBound`. -/
theorem vwcClosedFormDispatch_le_vub (z1 z2 P Q V u3 u5 : ℝ) :
    vwcClosedFormDispatch z1 z2 P Q V u3 u5 ≤ vwcVoltageUpperBound z1 z2 P Q V u3 := min_le_left _ _

/-- `vwcClosedFormDispatch` never exceeds `u5`. -/
theorem vwcClosedFormDispatch_le_cap (z1 z2 P Q V u3 u5 : ℝ) :
    vwcClosedFormDispatch z1 z2 P Q V u3 u5 ≤ u5 := min_le_right _ _

/-- `vwcClampedDispatch` is always nonnegative. -/
theorem vwcClampedDispatch_nonneg (z1 z2 P Q V u3 u5 : ℝ) :
    0 ≤ vwcClampedDispatch z1 z2 P Q V u3 u5 := le_max_left _ _

/-- `vwcClampedDispatch` never exceeds `u5` when `0 ≤ u5`. -/
theorem vwcClampedDispatch_le_cap {u5 : ℝ} (hu5 : 0 ≤ u5) (z1 z2 P Q V u3 : ℝ) :
    vwcClampedDispatch z1 z2 P Q V u3 u5 ≤ u5 :=
  max_le hu5 (vwcClosedFormDispatch_le_cap z1 z2 P Q V u3 u5)

/-- Active-reactive duality identity for the leading quadratic coefficient `a_1` vs `vwcQuadA`. -/
theorem vwcQuadA_symm_vvc (z1 z2 V : ℝ) :
    (z1 ^ 2 + z2 ^ 2) / (2 * z2 * V) = vwcQuadA z2 z1 V := by rw [vwcQuadA_def]; ring

/-- Active-reactive duality identity for the linear quadratic coefficient `b_1` vs `vwcQuadB`. -/
theorem vwcQuadB_symm_vvc (z1 z2 Q V : ℝ) :
    -(((z1 ^ 2 + z2 ^ 2) * Q) / (z2 * V) + 1) = vwcQuadB z2 z1 Q V := by
  rw [vwcQuadB_def]; ring

/-- Active-reactive duality identity for the constant quadratic coefficient `c_1` vs `vwcQuadC`. -/
theorem vwcQuadC_symm_vvc (z1 z2 P Q V u3 : ℝ) :
    Q + (z1 / z2) * P + (1 / (2 * z2)) * (u3 - V) +
        ((z1 ^ 2 + z2 ^ 2) / (2 * z2 * V)) * (P ^ 2 + Q ^ 2) =
      vwcQuadC z2 z1 Q P V u3 := by rw [vwcQuadC_def]; ring

/-- Active-reactive duality identity for the VVC voltage upper-bound root `x_5^{vub}` in terms of
`vwcVoltageUpperBound z2 z1 Q P V u3`. -/
theorem vwcVoltageUpperBound_symm_vvc (z1 z2 P Q V u3 : ℝ) :
    let a1 := (z1 ^ 2 + z2 ^ 2) / (2 * z2 * V)
    let b1 := -(((z1 ^ 2 + z2 ^ 2) * Q) / (z2 * V) + 1)
    let c1 := Q + (z1 / z2) * P + (1 / (2 * z2)) * (u3 - V) +
      ((z1 ^ 2 + z2 ^ 2) / (2 * z2 * V)) * (P ^ 2 + Q ^ 2)
    (-b1 - Real.sqrt (b1 ^ 2 - 4 * a1 * c1)) / (2 * a1) =
      vwcVoltageUpperBound z2 z1 Q P V u3 := by
  intro a1 b1 c1
  rw [vwcVoltageUpperBound_def, ← vwcQuadA_symm_vvc, ← vwcQuadB_symm_vvc, ← vwcQuadC_symm_vvc]

/-- Strict positivity of `vwcQuadA z1 z2 V` whenever `0 < z1` and `0 < V`. -/
theorem vwcQuadA_pos {z1 V : ℝ} (hz1 : 0 < z1) (hV : 0 < V) (z2 : ℝ) :
    0 < vwcQuadA z1 z2 V := by
  rw [vwcQuadA_def]
  exact div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz1.ne') (sq_nonneg z2))
    (mul_pos (mul_pos zero_lt_two hz1) hV)

private lemma quad_factor {a b c x : ℝ} (ha : a ≠ 0) (hΔ : 0 ≤ b ^ 2 - 4 * a * c) :
    a * x ^ 2 + b * x + c =
      a * ((x - (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) *
        (x - (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))) := by
  set S := Real.sqrt (b ^ 2 - 4 * a * c)
  calc
    a * x ^ 2 + b * x + c
      = a * ((x - (-b - S) / (2 * a)) * (x - (-b + S) / (2 * a))) +
          (S ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by field_simp [ha]; ring
    _ = a * ((x - (-b - S) / (2 * a)) * (x - (-b + S) / (2 * a))) := by
        rw [Real.sq_sqrt hΔ, sub_self, zero_div, add_zero]

private lemma quad_nonneg_iff_le_or_ge {a b c x : ℝ} (ha : 0 < a) (hΔ : 0 ≤ b ^ 2 - 4 * a * c) :
    0 ≤ a * x ^ 2 + b * x + c ↔
      x ≤ (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
        (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ≤ x := by
  set r1 := (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
  set r2 := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
  have hr12 : r1 ≤ r2 :=
    div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (b ^ 2 - 4 * a * c)]) (by positivity)
  rw [quad_factor ha.ne' hΔ, mul_nonneg_iff_of_pos_left ha]
  refine ⟨fun hprod ↦ ?_, ?_⟩
  · rcases le_or_gt x r1 with hle | hgt
    · exact Or.inl hle
    · right; by_contra hlt; push Not at hlt
      linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (sub_neg.mpr hlt)]
  · rintro (hle | hge)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hle.trans hr12))
    · exact mul_nonneg (sub_nonneg.mpr (hr12.trans hge)) (sub_nonneg.mpr hge)

/-- Exact equivalence between the lossless VWC voltage cap inequality and nonnegativity of the
quadratic polynomial with coefficients `vwcQuadA`, `vwcQuadB`, `vwcQuadC` for `0 < z1` and `0 < V`.
-/
theorem vwc_lossless_voltage_le_iff_quad {z1 V : ℝ} (hz1 : 0 < z1) (hV : 0 < V)
    (z2 P Q u3 x5 : ℝ) :
    V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * ((Q ^ 2 + (P - x5) ^ 2) / V) +
        2 * z1 * x5 ≤ u3 ↔
      0 ≤ vwcQuadA z1 z2 V * x5 ^ 2 + vwcQuadB z1 z2 P V * x5 + vwcQuadC z1 z2 P Q V u3 := by
  rw [vwcQuadA_def, vwcQuadB_def, vwcQuadC_def]
  have hid :
      ((z1 ^ 2 + z2 ^ 2) / (2 * z1 * V)) * x5 ^ 2 +
          (-(((z1 ^ 2 + z2 ^ 2) * P) / (z1 * V) + 1)) * x5 +
          (P + (z2 / z1) * Q + (1 / (2 * z1)) * (u3 - V) +
            ((z1 ^ 2 + z2 ^ 2) / (2 * z1 * V)) * (P ^ 2 + Q ^ 2)) =
        (u3 - (V - 2 * (z1 * P + z2 * Q) -
          (z1 ^ 2 + z2 ^ 2) * ((Q ^ 2 + (P - x5) ^ 2) / V) + 2 * z1 * x5)) / (2 * z1) := by
    field_simp [hz1.ne', hV.ne']; ring
  rw [hid, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]

/-- Root-interval characterization of the lossless VWC voltage-cap quadratic whenever `0 < z1`,
`0 < V`, and the quadratic discriminant is nonnegative. -/
theorem vwc_quad_nonneg_iff_le_or_ge {z1 V : ℝ} (hz1 : 0 < z1) (hV : 0 < V) (z2 P Q u3 x5 : ℝ)
    (hΔ : 0 ≤ (vwcQuadB z1 z2 P V) ^ 2 - 4 * vwcQuadA z1 z2 V * vwcQuadC z1 z2 P Q V u3) :
    0 ≤ vwcQuadA z1 z2 V * x5 ^ 2 + vwcQuadB z1 z2 P V * x5 + vwcQuadC z1 z2 P Q V u3 ↔
      x5 ≤ vwcVoltageUpperBound z1 z2 P Q V u3 ∨ vwcVoltageFarRoot z1 z2 P Q V u3 ≤ x5 :=
  quad_nonneg_iff_le_or_ge (vwcQuadA_pos hz1 hV z2) hΔ

end LosslessVoltageQuadratic

/-! ### 3. Exact Receiving-End AC Voltage Cap, Discrepancies, and Witnesses -/

section ExactACVoltageCap

/-- Exact receiving-end AC branch identity: if `(pOut + r * l) ^ 2 + (qOut + x * l) ^ 2 = vIn * l`
and `vOut = vIn - 2 * (r * pOut + x * qOut) - (r ^ 2 + x ^ 2) * l`, then
`pOut ^ 2 + qOut ^ 2 = vOut * l`. -/
theorem receiving_ac_exact_eq {vIn vOut pOut qOut r x l : ℝ}
    (hac : (pOut + r * l) ^ 2 + (qOut + x * l) ^ 2 = vIn * l)
    (hvOut : vOut = vIn - 2 * (r * pOut + x * qOut) - (r ^ 2 + x ^ 2) * l) :
    pOut ^ 2 + qOut ^ 2 = vOut * l := by
  calc pOut ^ 2 + qOut ^ 2 = (pOut + r * l) ^ 2 + (qOut + x * l) ^ 2 -
        2 * (r * pOut + x * qOut) * l - (r ^ 2 + x ^ 2) * l ^ 2 := by ring
    _ = (vIn - 2 * (r * pOut + x * qOut) - (r ^ 2 + x ^ 2) * l) * l := by rw [hac]; ring
    _ = vOut * l := by rw [← hvOut]

/-- Leading quadratic coefficient `(z1 ^ 2 + z2 ^ 2) / (2 * z1 * u3)` for the exact AC cap. -/
noncomputable def vwcExactQuadA (z1 z2 u3 : ℝ) : ℝ := vwcQuadA z1 z2 u3
theorem vwcExactQuadA_def (z1 z2 u3 : ℝ) :
    vwcExactQuadA z1 z2 u3 = (z1 ^ 2 + z2 ^ 2) / (2 * z1 * u3) := rfl

/-- Linear quadratic coefficient `-(((z1 ^ 2 + z2 ^ 2) * P) / (z1 * u3) + 1)` for the exact AC
cap. -/
noncomputable def vwcExactQuadB (z1 z2 P u3 : ℝ) : ℝ := vwcQuadB z1 z2 P u3
theorem vwcExactQuadB_def (z1 z2 P u3 : ℝ) :
    vwcExactQuadB z1 z2 P u3 = -(((z1 ^ 2 + z2 ^ 2) * P) / (z1 * u3) + 1) := rfl

/-- Constant quadratic coefficient for the exact AC VWC voltage-cap equation. -/
noncomputable def vwcExactQuadC (z1 z2 P Q V u3 : ℝ) : ℝ :=
  P + (z2 / z1) * Q + (1 / (2 * z1)) * (u3 - V) +
    ((z1 ^ 2 + z2 ^ 2) / (2 * z1 * u3)) * (P ^ 2 + Q ^ 2)
theorem vwcExactQuadC_def (z1 z2 P Q V u3 : ℝ) :
    vwcExactQuadC z1 z2 P Q V u3 = P + (z2 / z1) * Q + (1 / (2 * z1)) * (u3 - V) +
      ((z1 ^ 2 + z2 ^ 2) / (2 * z1 * u3)) * (P ^ 2 + Q ^ 2) := rfl

/-- Exact AC voltage-cap near root using receiving-end voltage `u3` in the current denominator. -/
noncomputable def vwcExactVoltageUpperBound (z1 z2 P Q V u3 : ℝ) : ℝ :=
  (-vwcExactQuadB z1 z2 P u3 - Real.sqrt ((vwcExactQuadB z1 z2 P u3) ^ 2 -
    4 * vwcExactQuadA z1 z2 u3 * vwcExactQuadC z1 z2 P Q V u3)) / (2 * vwcExactQuadA z1 z2 u3)
theorem vwcExactVoltageUpperBound_def (z1 z2 P Q V u3 : ℝ) :
    vwcExactVoltageUpperBound z1 z2 P Q V u3 = (-vwcExactQuadB z1 z2 P u3 -
      Real.sqrt ((vwcExactQuadB z1 z2 P u3) ^ 2 -
        4 * vwcExactQuadA z1 z2 u3 * vwcExactQuadC z1 z2 P Q V u3)) /
      (2 * vwcExactQuadA z1 z2 u3) := rfl

/-- Exact AC voltage-cap far root using receiving-end voltage `u3` in the current denominator. -/
noncomputable def vwcExactVoltageFarRoot (z1 z2 P Q V u3 : ℝ) : ℝ :=
  (-vwcExactQuadB z1 z2 P u3 + Real.sqrt ((vwcExactQuadB z1 z2 P u3) ^ 2 -
    4 * vwcExactQuadA z1 z2 u3 * vwcExactQuadC z1 z2 P Q V u3)) / (2 * vwcExactQuadA z1 z2 u3)
theorem vwcExactVoltageFarRoot_def (z1 z2 P Q V u3 : ℝ) :
    vwcExactVoltageFarRoot z1 z2 P Q V u3 = (-vwcExactQuadB z1 z2 P u3 +
      Real.sqrt ((vwcExactQuadB z1 z2 P u3) ^ 2 -
        4 * vwcExactQuadA z1 z2 u3 * vwcExactQuadC z1 z2 P Q V u3)) /
      (2 * vwcExactQuadA z1 z2 u3) := rfl

private lemma vwcExactQuad_eval_eq {z1 u3 : ℝ} (hz1 : z1 ≠ 0) (hu3 : u3 ≠ 0)
    (z2 P Q V x5 : ℝ) :
    vwcExactQuadA z1 z2 u3 * x5 ^ 2 + vwcExactQuadB z1 z2 P u3 * x5 +
        vwcExactQuadC z1 z2 P Q V u3 =
      (u3 - (V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * ((Q ^ 2 + (P - x5) ^ 2) / u3) +
        2 * z1 * x5)) / (2 * z1) := by
  rw [vwcExactQuadA_def, vwcExactQuadB_def, vwcExactQuadC_def]; field_simp [hz1, hu3]; ring

/-- Exact equivalence on the AC-exact VWC locus between the receiving-end voltage cap `x2 ≤ u3`
and nonnegativity of the exact quadratic `vwcExactQuadA * x5 ^ 2 + vwcExactQuadB * x5 +
vwcExactQuadC` whenever `0 < z1`, `0 < u3`, and `(z1 ^ 2 + z2 ^ 2) * x4 < u3`. -/
theorem vwc_exact_voltage_le_iff_quad {z1 u3 : ℝ} (hz1 : 0 < z1) (hu3 : 0 < u3)
    {P Q V z2 x4 x5 x2 : ℝ}
    (hac : (P + z1 * x4 - x5) ^ 2 + (Q + z2 * x4) ^ 2 = V * x4)
    (hx2 : x2 = V - 2 * (z1 * P + z2 * Q) - (z1 ^ 2 + z2 ^ 2) * x4 + 2 * z1 * x5)
    (hzx : (z1 ^ 2 + z2 ^ 2) * x4 < u3) :
    x2 ≤ u3 ↔
      0 ≤ vwcExactQuadA z1 z2 u3 * x5 ^ 2 + vwcExactQuadB z1 z2 P u3 * x5 +
        vwcExactQuadC z1 z2 P Q V u3 := by
  have hac_out : (P - x5) ^ 2 + Q ^ 2 = x2 * x4 := by
    refine receiving_ac_exact_eq (vIn := V) (r := z1) (x := z2) ?_ (by rw [hx2]; ring)
    convert hac using 2; ring
  set x2_u3 := V - 2 * (z1 * P + z2 * Q) -
    (z1 ^ 2 + z2 ^ 2) * ((Q ^ 2 + (P - x5) ^ 2) / u3) + 2 * z1 * x5
  have hdiff : u3 - x2_u3 = (u3 - x2) * (1 - (z1 ^ 2 + z2 ^ 2) * x4 / u3) := by
    dsimp [x2_u3]
    have hq_sub : Q ^ 2 + (P - x5) ^ 2 = x2 * x4 := by linarith
    rw [hq_sub, hx2]; field_simp [hu3.ne']; ring
  have hfac_pos : 0 < 1 - (z1 ^ 2 + z2 ^ 2) * x4 / u3 := by
    rw [sub_pos, div_lt_one hu3]; exact hzx
  rw [vwcExactQuad_eval_eq hz1.ne' hu3.ne', le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
  change x2 ≤ u3 ↔ x2_u3 ≤ u3
  rw [← sub_nonneg (a := u3) (b := x2), ← sub_nonneg (a := u3) (b := x2_u3), hdiff,
    mul_nonneg_iff_of_pos_right hfac_pos]

/-- Root-interval characterization of the exact AC VWC voltage-cap quadratic when `0 < z1`,
`0 < u3`, and its discriminant is nonnegative. -/
theorem vwcExact_quad_nonneg_iff_le_or_ge {z1 u3 : ℝ} (hz1 : 0 < z1) (hu3 : 0 < u3)
    (z2 P Q V x5 : ℝ)
    (hΔ : 0 ≤ (vwcExactQuadB z1 z2 P u3) ^ 2 -
      4 * vwcExactQuadA z1 z2 u3 * vwcExactQuadC z1 z2 P Q V u3) :
    0 ≤ vwcExactQuadA z1 z2 u3 * x5 ^ 2 + vwcExactQuadB z1 z2 P u3 * x5 +
        vwcExactQuadC z1 z2 P Q V u3 ↔
      x5 ≤ vwcExactVoltageUpperBound z1 z2 P Q V u3 ∨
        vwcExactVoltageFarRoot z1 z2 P Q V u3 ≤ x5 :=
  quad_nonneg_iff_le_or_ge (by rw [vwcExactQuadA_def]; exact vwcQuadA_pos hz1 hu3 z2) hΔ

/-- Exact global optimality (`IsP1VWCOptimal (fun x ↦ -x 4)`) of any P1-feasible point whose
active generation equals `min (vwcExactVoltageUpperBound ...) sDR`, whenever `0 < r`, `0 < vMax`,
`(r ^ 2 + xImp ^ 2) * iRated ^ 2 < vMax`, the exact discriminant is nonnegative, and `sDR` lies
strictly below `vwcExactVoltageFarRoot`. -/
theorem isP1VWCOptimal_exactDispatch
    {r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated : ℝ}
    (hr : 0 < r) (hvMax : 0 < vMax) (hzx : (r ^ 2 + xImp ^ 2) * iRated ^ 2 < vMax)
    (hΔ : 0 ≤ (vwcExactQuadB r xImp (vwcAggActive pChildSum pLoad) vMax) ^ 2 -
      4 * vwcExactQuadA r xImp vMax *
        vwcExactQuadC r xImp (vwcAggActive pChildSum pLoad) (aggReactive qChildSum qLoad)
          vParent vMax)
    (hfar : sDR < vwcExactVoltageFarRoot r xImp (vwcAggActive pChildSum pLoad)
      (aggReactive qChildSum qLoad) vParent vMax)
    {xStar : Fin 5 → ℝ}
    (hfeas : IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax
      iRated xStar)
    (hdisp : xStar 4 = min (vwcExactVoltageUpperBound r xImp (vwcAggActive pChildSum pLoad)
      (aggReactive qChildSum qLoad) vParent vMax) sDR) :
    IsP1VWCOptimal (fun x ↦ -x 4) r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax
      iRated xStar := by
  rw [isP1VWCOptimal_iff_forall_le]
  refine ⟨hfeas, fun x hx ↦ ?_⟩
  rw [neg_le_neg_iff, hdisp, le_min_iff]
  rcases (isP1VWCFeasible_iff_p3 r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax
    iRated x).mp hx with ⟨-, hx0, hx1, hx2, hac, -, hv_hi, hl_hi, hinv⟩
  rw [isVWCInverterFeasible_iff] at hinv
  refine ⟨?_, hinv.2.2⟩
  set P := vwcAggActive pChildSum pLoad; set Q := aggReactive qChildSum qLoad
  have hac_loc : (P + r * x 3 - x 4) ^ 2 + (Q + xImp * x 3) ^ 2 = vParent * x 3 := by
    rw [show P + r * x 3 - x 4 = x 0 by linarith [hx0], show Q + xImp * x 3 = x 1 by
      linarith [hx1]]
    exact hac.symm
  have hx2_loc : x 2 = vParent - 2 * (r * P + xImp * Q) - (r ^ 2 + xImp ^ 2) * x 3 +
      2 * r * x 4 := by rw [hx2, hx0, hx1]; ring
  have hzx_loc : (r ^ 2 + xImp ^ 2) * x 3 < vMax :=
    (mul_le_mul_of_nonneg_left hl_hi (add_nonneg (sq_nonneg r) (sq_nonneg xImp))).trans_lt hzx
  have hquad := (vwc_exact_voltage_le_iff_quad hr hvMax hac_loc hx2_loc hzx_loc).mp hv_hi
  rcases (vwcExact_quad_nonneg_iff_le_or_ge hr hvMax xImp P Q vParent (x 4) hΔ).mp hquad with
    hle | hge
  · exact hle
  · exact absurd (hge.trans hinv.2.2) (not_le_of_gt hfar)

/-- Whenever `0 < V ≤ u3`, `0 < z1`, both quadratic discriminants are nonnegative, and
`vwcExactVoltageUpperBound` lies below `vwcVoltageFarRoot`, the lossless approximation
`vwcVoltageUpperBound` is at least `vwcExactVoltageUpperBound`. -/
theorem vwcExactVoltageUpperBound_le_vwcVoltageUpperBound {z1 V u3 : ℝ} (hz1 : 0 < z1)
    (hV : 0 < V) (hVu3 : V ≤ u3) (z2 P Q : ℝ)
    (hΔ_ex : 0 ≤ (vwcExactQuadB z1 z2 P u3) ^ 2 -
      4 * vwcExactQuadA z1 z2 u3 * vwcExactQuadC z1 z2 P Q V u3)
    (hΔ_ap : 0 ≤ (vwcQuadB z1 z2 P V) ^ 2 -
      4 * vwcQuadA z1 z2 V * vwcQuadC z1 z2 P Q V u3)
    (hfar : vwcExactVoltageUpperBound z1 z2 P Q V u3 < vwcVoltageFarRoot z1 z2 P Q V u3) :
    vwcExactVoltageUpperBound z1 z2 P Q V u3 ≤ vwcVoltageUpperBound z1 z2 P Q V u3 := by
  have hu3 : 0 < u3 := hV.trans_le hVu3
  set x_ex := vwcExactVoltageUpperBound z1 z2 P Q V u3
  have ha_ex : 0 < vwcExactQuadA z1 z2 u3 := by
    rw [vwcExactQuadA_def]; exact vwcQuadA_pos hz1 hu3 z2
  have hex_zero : vwcExactQuadA z1 z2 u3 * x_ex ^ 2 + vwcExactQuadB z1 z2 P u3 * x_ex +
      vwcExactQuadC z1 z2 P Q V u3 = 0 := by
    dsimp [x_ex]; rw [vwcExactVoltageUpperBound_def, quad_factor ha_ex.ne' hΔ_ex]; ring
  have hdiff : (vwcQuadA z1 z2 V * x_ex ^ 2 + vwcQuadB z1 z2 P V * x_ex +
        vwcQuadC z1 z2 P Q V u3) -
      (vwcExactQuadA z1 z2 u3 * x_ex ^ 2 + vwcExactQuadB z1 z2 P u3 * x_ex +
        vwcExactQuadC z1 z2 P Q V u3) =
      ((z1 ^ 2 + z2 ^ 2) / (2 * z1)) * ((P - x_ex) ^ 2 + Q ^ 2) * (1 / V - 1 / u3) := by
    rw [vwcQuadA_def, vwcQuadB_def, vwcQuadC_def, vwcExactQuadA_def, vwcExactQuadB_def,
      vwcExactQuadC_def]
    field_simp [hz1.ne', hV.ne', hu3.ne']; ring
  have hap_ge : 0 ≤ vwcQuadA z1 z2 V * x_ex ^ 2 + vwcQuadB z1 z2 P V * x_ex +
      vwcQuadC z1 z2 P Q V u3 := by
    have hpos_diff : 0 ≤ ((z1 ^ 2 + z2 ^ 2) / (2 * z1)) * ((P - x_ex) ^ 2 + Q ^ 2) *
        (1 / V - 1 / u3) :=
      mul_nonneg (mul_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity))
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (sub_nonneg.mpr (one_div_le_one_div_of_le hV hVu3))
    linarith
  rcases (vwc_quad_nonneg_iff_le_or_ge hz1 hV z2 P Q u3 x_ex hΔ_ap).mp hap_ge with hle | hge
  · exact hle
  · exact absurd hge (not_le_of_gt hfar)

/-- Counterexample showing `vwcClosedFormDispatch` (Equation (19)) can produce a negative active
dispatch `p_{Dj} < 0` on genuine standing-assumption parameters (`0 < r, 0 < xImp`,
`vParent = 1 ∈ (stdVoltageMin, stdVoltageMax)`, nonempty `IsP1VWCFeasible`, and positive
quadratic discriminant), violating `0 ≤ p_{Dj}` from Equation (3). -/
theorem vwcClosedFormDispatch_neg_witness :
    let r : ℝ := 1 / 20; let xImp : ℝ := 1 / 2; let vParent : ℝ := 1
    let pChildSum : ℝ := -201 / 320; let qChildSum : ℝ := -29 / 160
    let pLoad : ℝ := 1 / 50; let qLoad : ℝ := 1 / 20
    let sDR : ℝ := 1 / 100; let iRated : ℝ := 1
    let P := vwcAggActive pChildSum pLoad; let Q := aggReactive qChildSum qLoad
    let xFeas : Fin 5 → ℝ := ![-3 / 5, 1 / 20, 35249 / 32000, 29 / 80, 1 / 100]
    let pDisp := vwcClosedFormDispatch r xImp P Q vParent stdVoltageMax sDR
    0 < r ∧ 0 < xImp ∧ 0 < pLoad ∧ 0 < qLoad ∧
      stdVoltageMin < vParent ∧ vParent < stdVoltageMax ∧
      IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR
        stdVoltageMin stdVoltageMax iRated xFeas ∧
      0 < (vwcQuadB r xImp P vParent) ^ 2 -
        4 * vwcQuadA r xImp vParent * vwcQuadC r xImp P Q vParent stdVoltageMax ∧
      pDisp < 0 ∧ ¬ IsVWCInverterFeasible sDR pDisp 0 := by
  intro r xImp vParent pChildSum qChildSum pLoad qLoad sDR iRated P Q xFeas pDisp
  have hP : P = -973 / 1600 := by dsimp [P]; norm_num [pChildSum, pLoad]
  have hQ : Q = -21 / 160 := by dsimp [Q]; norm_num [qChildSum, qLoad]
  have hvp_lo : stdVoltageMin < vParent := by rw [stdVoltageMin_eq]; norm_num [vParent]
  have hvp_hi : vParent < stdVoltageMax := by rw [stdVoltageMax_eq]; norm_num [vParent]
  have hfeas : IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR
      stdVoltageMin stdVoltageMax iRated xFeas := by
    rw [isP1VWCFeasible_iff, isVWCInverterFeasible_iff, stdVoltageMin_eq, stdVoltageMax_eq]
    refine ⟨by norm_num [vParent], ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩ <;>
      simp [r, xImp, vParent, pChildSum, qChildSum, pLoad, qLoad, sDR, iRated, xFeas] <;> norm_num
  have ha : vwcQuadA r xImp vParent = 101 / 40 := by
    rw [vwcQuadA_def]; norm_num [r, xImp, vParent]
  have hb : vwcQuadB r xImp P vParent = 66273 / 32000 := by
    rw [vwcQuadB_def, hP]; norm_num [r, xImp, vParent]
  have hc : vwcQuadC r xImp P Q vParent stdVoltageMax < 9 / 100 := by
    rw [vwcQuadC_def, hP, hQ, stdVoltageMax_eq]; norm_num [r, xImp, vParent]
  have hΔ_pos : 0 < (vwcQuadB r xImp P vParent) ^ 2 -
      4 * vwcQuadA r xImp vParent * vwcQuadC r xImp P Q vParent stdVoltageMax := by
    rw [ha, hb]; nlinarith
  have hvub_neg : vwcVoltageUpperBound r xImp P Q vParent stdVoltageMax < 0 := by
    rw [vwcVoltageUpperBound_def]
    have hsqrt_nn := Real.sqrt_nonneg ((vwcQuadB r xImp P vParent) ^ 2 -
        4 * vwcQuadA r xImp vParent * vwcQuadC r xImp P Q vParent stdVoltageMax)
    have hb_pos : 0 < vwcQuadB r xImp P vParent := by rw [hb]; norm_num
    exact div_neg_of_neg_of_pos (by linarith) (by rw [ha]; norm_num)
  have hpDisp_neg : pDisp < 0 := by
    dsimp [pDisp]; rw [vwcClosedFormDispatch_def]; exact (min_le_left _ _).trans_lt hvub_neg
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hvp_lo, hvp_hi, hfeas, hΔ_pos,
    hpDisp_neg, fun hinv ↦ by rw [isVWCInverterFeasible_iff] at hinv; linarith⟩

/-- Concrete rational optimality witness on `[stdVoltageMin, stdVoltageMax]` achieving
`IsP1VWCOptimal (fun x ↦ -x 4)` at `xStar = ![-1 / 2, 1 / 40, 441 / 400, 1 / 4, 5 / 8]` and
strict overestimation `vwcExactVoltageUpperBound < vwcVoltageUpperBound`. -/
theorem p1VWC_exact_optimal_witness :
    let r : ℝ := 1 / 10; let xImp : ℝ := 1 / 10; let vParent : ℝ := 401 / 400
    let pChildSum : ℝ := 1 / 20; let qChildSum : ℝ := -1 / 20
    let pLoad : ℝ := 1 / 20; let qLoad : ℝ := 1 / 20
    let sDR : ℝ := 1; let iRated : ℝ := 1
    let P := vwcAggActive pChildSum pLoad; let Q := aggReactive qChildSum qLoad
    let xStar : Fin 5 → ℝ := ![-1 / 2, 1 / 40, 441 / 400, 1 / 4, 5 / 8]
    0 < r ∧ 0 < xImp ∧ 0 < pLoad ∧ 0 < qLoad ∧
      stdVoltageMin < vParent ∧ vParent < stdVoltageMax ∧
      vwcExactVoltageUpperBound r xImp P Q vParent stdVoltageMax = 5 / 8 ∧
      vwcExactVoltageUpperBound r xImp P Q vParent stdVoltageMax <
        vwcVoltageUpperBound r xImp P Q vParent stdVoltageMax ∧
      IsP1VWCOptimal (fun x ↦ -x 4) r xImp vParent pChildSum qChildSum pLoad qLoad sDR
        stdVoltageMin stdVoltageMax iRated xStar := by
  intro r xImp vParent pChildSum qChildSum pLoad qLoad sDR iRated P Q xStar
  have hP : P = 1 / 10 := by dsimp [P]; norm_num [pChildSum, pLoad]
  have hQ : Q = 0 := by dsimp [Q]; norm_num [qChildSum, qLoad]
  have hvp_lo : stdVoltageMin < vParent := by rw [stdVoltageMin_eq]; norm_num [vParent]
  have hvp_hi : vParent < stdVoltageMax := by rw [stdVoltageMax_eq]; norm_num [vParent]
  have ha_ex : vwcExactQuadA r xImp stdVoltageMax = 40 / 441 := by
    rw [vwcExactQuadA_def, stdVoltageMax_eq]; norm_num [r, xImp]
  have hb_ex : vwcExactQuadB r xImp P stdVoltageMax = -449 / 441 := by
    rw [vwcExactQuadB_def, hP, stdVoltageMax_eq]; norm_num [r, xImp]
  have hc_ex : vwcExactQuadC r xImp P Q vParent stdVoltageMax = 265 / 441 := by
    rw [vwcExactQuadC_def, hP, hQ, stdVoltageMax_eq]; norm_num [r, xImp, vParent]
  have hΔ_ex_eq : (vwcExactQuadB r xImp P stdVoltageMax) ^ 2 -
      4 * vwcExactQuadA r xImp stdVoltageMax *
        vwcExactQuadC r xImp P Q vParent stdVoltageMax = (399 / 441) ^ 2 := by
    rw [ha_ex, hb_ex, hc_ex]; norm_num
  have hvub_ex : vwcExactVoltageUpperBound r xImp P Q vParent stdVoltageMax = 5 / 8 := by
    rw [vwcExactVoltageUpperBound_def, hΔ_ex_eq, Real.sqrt_sq (by norm_num), ha_ex, hb_ex]; norm_num
  have hfar_ex : sDR < vwcExactVoltageFarRoot r xImp P Q vParent stdVoltageMax := by
    rw [vwcExactVoltageFarRoot_def, hΔ_ex_eq, Real.sqrt_sq (by norm_num), ha_ex, hb_ex]
    norm_num [sDR]
  have hfeas : IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR
      stdVoltageMin stdVoltageMax iRated xStar := by
    rw [isP1VWCFeasible_iff, isVWCInverterFeasible_iff, stdVoltageMin_eq, stdVoltageMax_eq]
    refine ⟨by norm_num [vParent], ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩ <;>
      simp [r, xImp, vParent, pChildSum, qChildSum, pLoad, qLoad, sDR, iRated, xStar] <;> norm_num
  have hopt : IsP1VWCOptimal (fun x ↦ -x 4) r xImp vParent pChildSum qChildSum pLoad qLoad sDR
      stdVoltageMin stdVoltageMax iRated xStar := by
    refine isP1VWCOptimal_exactDispatch (r := r) (vMax := stdVoltageMax) (by norm_num)
      (by rw [stdVoltageMax_eq]; norm_num) (by rw [stdVoltageMax_eq]; norm_num [r, xImp, iRated])
      (hΔ_ex_eq ▸ by positivity) hfar_ex hfeas ?_
    change (5 / 8 : ℝ) = min (vwcExactVoltageUpperBound r xImp P Q vParent stdVoltageMax) sDR
    rw [hvub_ex]; norm_num [sDR]
  have hvub_lt : 5 / 8 < vwcVoltageUpperBound r xImp P Q vParent stdVoltageMax := by
    have ha_ap : vwcQuadA r xImp vParent = 40 / 401 := by
      rw [vwcQuadA_def]; norm_num [r, xImp, vParent]
    have hb_ap : vwcQuadB r xImp P vParent = -409 / 401 := by
      rw [vwcQuadB_def, hP]; norm_num [r, xImp, vParent]
    have hc_ap : vwcQuadC r xImp P Q vParent stdVoltageMax = 1205 / 2005 := by
      rw [vwcQuadC_def, hP, hQ, stdVoltageMax_eq]; norm_num [r, xImp, vParent]
    rw [vwcVoltageUpperBound_def, ha_ap, hb_ap, hc_ap]
    have hnum_lt : Real.sqrt ((-409 / 401) ^ 2 - 4 * (40 / 401) * (1205 / 2005)) <
        409 / 401 - 2 * (40 / 401) * (5 / 8) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_div_iff₀ (by norm_num)]; linarith
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hvp_lo, hvp_hi, hvub_ex,
    hvub_ex ▸ hvub_lt, hopt⟩

end ExactACVoltageCap

/-! ### 4. Online Feedback-Based ENDiCO-CLF Controller (Algorithm 1) -/

section BoundaryFPI

/-- FPI boundary-variable update map for the ENDiCO-CLF measurement loop with damping `α`. -/
noncomputable def endicoCLFBoundaryUpdate {V E : Type*} (α : ℝ) (vMeas vPrev : V → ℝ)
    (PMeas PPrev QMeas QPrev : E → ℝ) : (V → ℝ) × (E → ℝ) × (E → ℝ) :=
  (fun i ↦ fpiUpdate α (vMeas i) (vPrev i), fun e ↦ fpiUpdate α (PMeas e) (PPrev e),
   fun e ↦ fpiUpdate α (QMeas e) (QPrev e))
theorem endicoCLFBoundaryUpdate_def {V E : Type*} (α : ℝ) (vMeas vPrev : V → ℝ)
    (PMeas PPrev QMeas QPrev : E → ℝ) :
    endicoCLFBoundaryUpdate α vMeas vPrev PMeas PPrev QMeas QPrev =
      (fun i ↦ fpiUpdate α (vMeas i) (vPrev i), fun e ↦ fpiUpdate α (PMeas e) (PPrev e),
       fun e ↦ fpiUpdate α (QMeas e) (QPrev e)) := rfl

/-- Fixed-point characterization of `fpiUpdate` for `1 + α ≠ 0`. -/
theorem fpiUpdate_eq_self_iff {α : ℝ} (hα : 1 + α ≠ 0) (xCurr xPrev : ℝ) :
    fpiUpdate α xCurr xPrev = xPrev ↔ xCurr = xPrev := by
  rw [fpiUpdate_def, div_eq_iff hα]; constructor <;> intro h <;> linarith

end BoundaryFPI

section Controller
variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Total previous-step active power flow exported along child branches of bus `j`. -/
def childActiveSum (fromNode : E → V) (PPrev : E → ℝ) (j : V) : ℝ :=
  ∑ e : E with fromNode e = j, PPrev e
theorem childActiveSum_def (fromNode : E → V) (PPrev : E → ℝ) :
    childActiveSum fromNode PPrev = fun j ↦ ∑ e : E with fromNode e = j, PPrev e := rfl
@[simp, grind =] theorem childActiveSum_apply (fromNode : E → V) (PPrev : E → ℝ) (j : V) :
    childActiveSum fromNode PPrev j = ∑ e : E with fromNode e = j, PPrev e := rfl

/-- Total previous-step reactive power flow exported along child branches of bus `j`. -/
def childReactiveSum (fromNode : E → V) (QPrev : E → ℝ) (j : V) : ℝ :=
  ∑ e : E with fromNode e = j, QPrev e
theorem childReactiveSum_def (fromNode : E → V) (QPrev : E → ℝ) :
    childReactiveSum fromNode QPrev = fun j ↦ ∑ e : E with fromNode e = j, QPrev e := rfl
@[simp, grind =] theorem childReactiveSum_apply (fromNode : E → V) (QPrev : E → ℝ) (j : V) :
    childReactiveSum fromNode QPrev j = ∑ e : E with fromNode e = j, QPrev e := rfl

/-- One-step VWC dispatch of the synchronous ENDiCO-CLF controller (Algorithm 1) at bus `j`. -/
noncomputable def endicoCLFVWCDispatch (fromNode : E → V) (eParent : V → E)
    (derBuses : Set V) [DecidablePred (· ∈ derBuses)] (r xImp : E → ℝ)
    (vPrev pLoad qLoad vMax sDR : V → ℝ) (PPrev QPrev : E → ℝ) (j : V) : ℝ :=
  if j ∈ derBuses then vwcClosedFormDispatch (r (eParent j)) (xImp (eParent j))
    (vwcAggActive (childActiveSum fromNode PPrev j) (pLoad j))
    (aggReactive (childReactiveSum fromNode QPrev j) (qLoad j))
    (vPrev (fromNode (eParent j))) (vMax j) (sDR j) else 0
theorem endicoCLFVWCDispatch_def (fromNode : E → V) (eParent : V → E)
    (derBuses : Set V) [DecidablePred (· ∈ derBuses)] (r xImp : E → ℝ)
    (vPrev pLoad qLoad vMax sDR : V → ℝ) (PPrev QPrev : E → ℝ) :
    endicoCLFVWCDispatch fromNode eParent derBuses r xImp vPrev pLoad qLoad vMax sDR PPrev QPrev =
      fun j ↦ if j ∈ derBuses then vwcClosedFormDispatch (r (eParent j)) (xImp (eParent j))
        (vwcAggActive (childActiveSum fromNode PPrev j) (pLoad j))
        (aggReactive (childReactiveSum fromNode QPrev j) (qLoad j))
        (vPrev (fromNode (eParent j))) (vMax j) (sDR j) else 0 := rfl
@[simp, grind =] theorem endicoCLFVWCDispatch_apply (fromNode : E → V) (eParent : V → E)
    (derBuses : Set V) [DecidablePred (· ∈ derBuses)] (r xImp : E → ℝ)
    (vPrev pLoad qLoad vMax sDR : V → ℝ) (PPrev QPrev : E → ℝ) (j : V) :
    endicoCLFVWCDispatch fromNode eParent derBuses r xImp vPrev pLoad qLoad vMax sDR PPrev
        QPrev j =
      if j ∈ derBuses then vwcClosedFormDispatch (r (eParent j)) (xImp (eParent j))
        (vwcAggActive (childActiveSum fromNode PPrev j) (pLoad j))
        (aggReactive (childReactiveSum fromNode QPrev j) (qLoad j))
        (vPrev (fromNode (eParent j))) (vMax j) (sDR j) else 0 := rfl

/-- **Neighbor-only locality of ENDiCO-CLF VWC dispatch**: the setpoint at bus `j` depends solely
on local bus parameters, parent branch impedance, `vPrev (fromNode (eParent j))`, and child branch
flows `{e : E | fromNode e = j}`, remaining invariant under perturbations elsewhere. -/
theorem endicoCLFVWCDispatch_congr_local (fromNode : E → V) (eParent : V → E)
    (derBuses : Set V) [DecidablePred (· ∈ derBuses)]
    {r₁ r₂ xImp₁ xImp₂ : E → ℝ} {vPrev₁ vPrev₂ pLoad₁ pLoad₂ qLoad₁ qLoad₂ vMax₁ vMax₂
      sDR₁ sDR₂ : V → ℝ} {PPrev₁ PPrev₂ QPrev₁ QPrev₂ : E → ℝ} {j : V}
    (hr : r₁ (eParent j) = r₂ (eParent j)) (hx : xImp₁ (eParent j) = xImp₂ (eParent j))
    (hv : vPrev₁ (fromNode (eParent j)) = vPrev₂ (fromNode (eParent j)))
    (hpL : pLoad₁ j = pLoad₂ j) (hqL : qLoad₁ j = qLoad₂ j)
    (hvM : vMax₁ j = vMax₂ j) (hs : sDR₁ j = sDR₂ j)
    (hchild : ∀ e : E, fromNode e = j → PPrev₁ e = PPrev₂ e ∧ QPrev₁ e = QPrev₂ e) :
    endicoCLFVWCDispatch fromNode eParent derBuses r₁ xImp₁ vPrev₁ pLoad₁ qLoad₁ vMax₁ sDR₁
        PPrev₁ QPrev₁ j =
      endicoCLFVWCDispatch fromNode eParent derBuses r₂ xImp₂ vPrev₂ pLoad₂ qLoad₂ vMax₂ sDR₂
        PPrev₂ QPrev₂ j := by
  have hPsum : childActiveSum fromNode PPrev₁ j = childActiveSum fromNode PPrev₂ j := by
    rw [childActiveSum_apply, childActiveSum_apply]
    exact Finset.sum_congr rfl fun e he ↦ (hchild e (Finset.mem_filter.mp he).2).1
  have hQsum : childReactiveSum fromNode QPrev₁ j = childReactiveSum fromNode QPrev₂ j := by
    rw [childReactiveSum_apply, childReactiveSum_apply]
    exact Finset.sum_congr rfl fun e he ↦ (hchild e (Finset.mem_filter.mp he).2).2
  rw [endicoCLFVWCDispatch_apply, endicoCLFVWCDispatch_apply, hr, hx, hv, hpL, hqL, hvM, hs,
    hPsum, hQsum]

/-- **Stationary equilibrium exactness of ENDiCO-CLF on a radial network**: at any fixed point of
the FPI boundary update (`1 + α ≠ 0`) solving `IsRadialDistFlow`, `(vPrev, PPrev, QPrev) =
(v, P, Q)`, the global state satisfies `Optimization.nodalNetBranchFlow` conservation,
`Optimization.IsDistFlowOhm`, and `Optimization.IsBranchACExact`, every non-root bus's reduced local
constants recover the exact global branch flows, and every bounded DER bus inhabits
`IsP1VWCFeasible`. -/
theorem endicoCLF_stationary_exactness {toNode : E → V} {fromNode : E → V} {i₀ : V}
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
          vwcAggActive (childActiveSum fromNode PPrev j) (pLoad j) =
            P (eParent j) - r (eParent j) * l (eParent j) + pDER j ∧
          aggReactive (childReactiveSum fromNode QPrev j) (qLoad j) =
            Q (eParent j) - xImp (eParent j) * l (eParent j) + qDER j) ∧
      (∀ (j : V) (vMin vMax sDR iRated : ℝ), j ≠ i₀ →
        0 < v (fromNode (eParent j)) → qDER j = 0 →
        vMin ≤ v j → v j ≤ vMax → l (eParent j) ≤ iRated ^ 2 →
        0 ≤ pDER j → pDER j ≤ sDR →
        IsP1VWCFeasible (r (eParent j)) (xImp (eParent j)) (vPrev (fromNode (eParent j)))
          (childActiveSum fromNode PPrev j) (childReactiveSum fromNode QPrev j)
          (pLoad j) (qLoad j) sDR vMin vMax iRated
          ![P (eParent j), Q (eParent j), v j, l (eParent j), pDER j]) := by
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
  refine ⟨⟨hv_eq, hP_eq, hQ_eq⟩, hglob, fun j hj ↦ ?_, fun j vMin vMax sDR iRated hj hvp hq0
      hv_lo hv_hi hl_hi hp0 hps ↦ ?_⟩
  · obtain ⟨hbalP, hbalQ, -, -⟩ := hrad j hj
    rw [hv_eq, hP_eq, hQ_eq, vwcAggActive_apply, aggReactive_apply, childActiveSum_apply,
      childReactiveSum_apply]; exact ⟨rfl, by linarith, by linarith⟩
  · obtain ⟨hbalP, hbalQ, hohm, hac⟩ := hrad j hj
    rw [isP1VWCFeasible_iff, isVWCInverterFeasible_iff, hv_eq, hP_eq, hQ_eq, childActiveSum_apply,
      childReactiveSum_apply]
    refine ⟨hvp, ?_, ?_, ?_, ?_, hv_lo, hv_hi, hl_hi, rfl, hp0, hps⟩
    · simp only [Matrix.cons_val]; exact hbalP
    · simp only [Matrix.cons_val]; rw [hq0, add_zero] at hbalQ; exact hbalQ
    · simp only [Matrix.cons_val]; exact hohm
    · simp only [Matrix.cons_val]; exact (eq_div_iff hvp.ne').mpr (by linarith [hac])

end Controller

end Papers.arxiv_2109_01208

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.MomentRealizability

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# HyQMOM 3-Delta Closure, Fluid Jacobians, and Realizability Convexity

Formalizes Section 3.3 (first half, `equation_intro.tex:119-255`) of Johnson, Rossmanith, and
Vaughan (`arXiv:2111.03709`):
1. **HyQMOM 3-delta moment inversion** (`equation_intro.tex:120-185`):
   effective density `hyqmomDensityTilde`, orthogonal quadratic `hyqmomQuadPoly`, abscissas
   `hyqmomNodes`, weights `hyqmomWeights`, closure `hyqmomClosureM5Prim` /
   `hyqmomClosureM5Cons`, positivity and strict ordering on `IsRealizablePrim`, exact matching of
   moments `0..4` and closed fifth moment (`hyqmom_matches_moments`), and the fourth-moment
   inversion identity `hyqmomDensityTilde_eq_inversion`.
2. **HyQMOM fluid system, Jacobians, and matrix similarity**
   (`equation_intro.tex:188-249, 330-351`):
   flux `hyqmomFlux`, primitive Jacobian `hyqmomPrimMatrix`, change-of-variables Jacobian
   `hyqmomPrimToConsJac` (`det = α 0`), conservative flux Jacobian `hyqmomFluxJac`, Fréchet
   differentiability `hasFDerivAt_primToCons` and `hasFDerivAt_hyqmomFlux`, and the similarity
   identity `hyqmomFluxJac_mul_primToConsJac`.
3. **Concavity of `p`, `k` and convexity of the realizability domain**
   (`equation_intro.tex:255`, also used in §5):
   `concaveOn_pressureOfCons`, Schur-complement convexity of `v ⬝ᵥ H⁻¹ *ᵥ v` on positive definite
   matrices, `concaveOn_kurtosisOfCons`, and `convex_isRealizableCons`.

## Main declarations

- `Papers.«arxiv-2111.03709».hyqmomDensityTilde`, `Papers.«arxiv-2111.03709».hyqmomQuadPoly`,
  `Papers.«arxiv-2111.03709».hyqmomNodes`, `Papers.«arxiv-2111.03709».hyqmomWeights`,
  `Papers.«arxiv-2111.03709».hyqmomClosureM5Prim`,
  `Papers.«arxiv-2111.03709».hyqmomClosureM5Cons`,
  `Papers.«arxiv-2111.03709».hyqmomWeights_pos`,
  `Papers.«arxiv-2111.03709».strictMono_hyqmomNodes`,
  `Papers.«arxiv-2111.03709».eval_hyqmomQuadPoly_nodes`,
  `Papers.«arxiv-2111.03709».hyqmom_matches_moments`,
  `Papers.«arxiv-2111.03709».hyqmomDensityTilde_eq_inversion`.
- `Papers.«arxiv-2111.03709».hyqmomFlux`, `Papers.«arxiv-2111.03709».hyqmomPrimMatrix`,
  `Papers.«arxiv-2111.03709».hyqmomPrimToConsJac`, `Papers.«arxiv-2111.03709».hyqmomFluxJac`,
  `Papers.«arxiv-2111.03709».hasFDerivAt_primToCons`,
  `Papers.«arxiv-2111.03709».det_hyqmomPrimToConsJac`,
  `Papers.«arxiv-2111.03709».isUnit_hyqmomPrimToConsJac`,
  `Papers.«arxiv-2111.03709».hasFDerivAt_hyqmomClosureM5Cons`,
  `Papers.«arxiv-2111.03709».hasFDerivAt_hyqmomFlux`,
  `Papers.«arxiv-2111.03709».hyqmomFluxJac_mul_primToConsJac`.
- `Papers.«arxiv-2111.03709».concaveOn_pressureOfCons`,
  `Papers.«arxiv-2111.03709».convexOn_dotProduct_inv_mulVec`,
  `Papers.«arxiv-2111.03709».concaveOn_kurtosisOfCons`,
  `Papers.«arxiv-2111.03709».convex_isRealizableCons`.

## Source correspondence

- `equation_intro.tex`: lines 120–255, 330–351
  (`eqn:HyQMOM_dist`–`eqn:qmom_full_eqns`, `eqn:HyQMOM_sys1`–`eqn:cons_flux_jac`, convexity).

## Formalization Notes

None. (0-based `Fin 5` indexing is used in place of 1-based indexing `1..5`.)
-/

@[expose] public section

open Polynomial Real Matrix
open scoped Topology

namespace Papers.arxiv_2111_03709

private noncomputable def coordProj (j : Fin 5) : StrongDual ℝ (Fin 5 → ℝ) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j

private lemma hasFDerivAt_coord {α : Fin 5 → ℝ} (j : Fin 5) :
    HasFDerivAt (fun β : Fin 5 → ℝ ↦ β j) (coordProj j) α :=
  hasFDerivAt_apply j α

private lemma hasFDerivAt_div_real {f g : (Fin 5 → ℝ) → ℝ} {f' g' : StrongDual ℝ (Fin 5 → ℝ)}
    {x : Fin 5 → ℝ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((1 / g x) • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x := by
    refine ((hasFDerivAt_inv hx).comp x hg).congr_fderiv ?_
    ext v; simp [mul_comm]
  convert hf.mul hinv using 1
  · ext y; simp [div_eq_mul_inv]
  · ext v; simp [sub_eq_add_neg]; ring

private lemma differentiableAt_div_real {f g : (Fin 5 → ℝ) → ℝ} {x : Fin 5 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x :=
  (hasFDerivAt_div_real hf.hasFDerivAt hg.hasFDerivAt hx).differentiableAt

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

private lemma fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

private lemma det_fin_five_row_zero_two {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h04 : M 0 4 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, Fin.isValue, h02, mul_zero, zero_mul, add_zero, h03, h04]
  ring

private lemma det_fin_four_row_zero_two {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, Fin.isValue, h02, mul_zero, zero_mul, add_zero, h03]
  ring

/-! ### 1. HyQMOM 3-Delta Moment Inversion -/

section HyqmomInversion

/-- Effective density $\widetilde{\rho} = p^3 / (p r - h^2)$ for the 3-delta HyQMOM moment
inversion (`equation_intro.tex:172`). -/
noncomputable def hyqmomDensityTilde (α : Fin 5 → ℝ) : ℝ :=
  α 2 ^ 3 / (α 2 * fourthCentralOfPrim α - α 3 ^ 2)

lemma hyqmomDensityTilde_def (α : Fin 5 → ℝ) :
    hyqmomDensityTilde α = α 2 ^ 3 / (α 2 * fourthCentralOfPrim α - α 3 ^ 2) := rfl

/-- Simplified rational formula $\widetilde{\rho} = \rho p^2 / (\rho k + p^2)$ when
`α 0 ≠ 0` and `α 2 ≠ 0`. -/
theorem hyqmomDensityTilde_eq {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    hyqmomDensityTilde α = α 0 * α 2 ^ 2 / (α 0 * α 4 + α 2 ^ 2) := by
  rw [hyqmomDensityTilde_def, fourthCentralOfPrim_apply]
  have hden : α 2 * (α 2 ^ 2 / α 0 + α 3 ^ 2 / α 2 + α 4) - α 3 ^ 2 =
      α 2 * (α 0 * α 4 + α 2 ^ 2) / α 0 := by field_simp [hρ, hp]; ring
  rw [hden]
  by_cases hsum : α 0 * α 4 + α 2 ^ 2 = 0
  · simp [hsum]
  · field_simp [hρ, hp, hsum]

/-- Ratio identity $p / \widetilde{\rho} = p / \rho + k / p$ when `α 0 ≠ 0` and `α 2 ≠ 0`. -/
theorem pressure_div_hyqmomDensityTilde {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    α 2 / hyqmomDensityTilde α = α 2 / α 0 + α 4 / α 2 := by
  rw [hyqmomDensityTilde_eq hρ hp]
  by_cases hsum : α 0 * α 4 + α 2 ^ 2 = 0
  · have hrhs : α 2 / α 0 + α 4 / α 2 = (α 2 ^ 2 + α 0 * α 4) / (α 0 * α 2) := by
      field_simp [hρ, hp]
    rw [hrhs, show α 2 ^ 2 + α 0 * α 4 = 0 by linarith, zero_div, hsum, div_zero, div_zero]
  · field_simp [hρ, hp, hsum]; ring

/-- Positivity of $\widetilde{\rho}$ under primitive realizability `IsRealizablePrim α`. -/
theorem hyqmomDensityTilde_pos {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    0 < hyqmomDensityTilde α := by
  rw [isRealizablePrim_iff] at hα
  rw [hyqmomDensityTilde_eq hα.1.ne' hα.2.1.ne']
  exact div_pos (mul_pos hα.1 (sq_pos_of_pos hα.2.1))
    (add_pos (mul_pos hα.1 hα.2.2) (sq_pos_of_pos hα.2.1))

/-- Effective density strictly precedes total density: $\widetilde{\rho} < \rho$ under
`IsRealizablePrim α`. -/
theorem hyqmomDensityTilde_lt_density {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    hyqmomDensityTilde α < α 0 := by
  rw [isRealizablePrim_iff] at hα
  rw [hyqmomDensityTilde_eq hα.1.ne' hα.2.1.ne',
    div_lt_iff₀ (add_pos (mul_pos hα.1 hα.2.2) (sq_pos_of_pos hα.2.1))]
  nlinarith [sq_pos_of_pos hα.1, hα.2.2]

/-- Orthogonal quadratic polynomial $\psi_2(v) = p^2 - p\widetilde{\rho}(v - u)^2 +
h\widetilde{\rho}(v - u)$ (`equation_intro.tex:156`). -/
noncomputable def hyqmomQuadPoly (α : Fin 5 → ℝ) : ℝ[X] :=
  C (α 2 ^ 2) - C (α 2 * hyqmomDensityTilde α) * (X - C (α 1)) ^ 2 +
    C (α 3 * hyqmomDensityTilde α) * (X - C (α 1))

lemma hyqmomQuadPoly_def (α : Fin 5 → ℝ) : hyqmomQuadPoly α =
    C (α 2 ^ 2) - C (α 2 * hyqmomDensityTilde α) * (X - C (α 1)) ^ 2 +
      C (α 3 * hyqmomDensityTilde α) * (X - C (α 1)) := rfl

@[simp, grind =] theorem eval_hyqmomQuadPoly (α : Fin 5 → ℝ) (v : ℝ) :
    (hyqmomQuadPoly α).eval v =
      α 2 ^ 2 - α 2 * hyqmomDensityTilde α * (v - α 1) ^ 2 +
        α 3 * hyqmomDensityTilde α * (v - α 1) := by
  simp [hyqmomQuadPoly_def]

/-- Three quadrature nodes `![μ₁, u, μ₃]` of the 3-delta HyQMOM closure
(`equation_intro.tex:163`). -/
noncomputable def hyqmomNodes (α : Fin 5 → ℝ) : Fin 3 → ℝ :=
  ![α 1 + α 3 / (2 * α 2) - Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2),
    α 1,
    α 1 + α 3 / (2 * α 2) + Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2)]

lemma hyqmomNodes_def (α : Fin 5 → ℝ) : hyqmomNodes α =
    ![α 1 + α 3 / (2 * α 2) - Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2),
      α 1,
      α 1 + α 3 / (2 * α 2) + Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2)] :=
  rfl

@[simp, grind =] theorem hyqmomNodes_apply (α : Fin 5 → ℝ) (i : Fin 3) : hyqmomNodes α i =
    ![α 1 + α 3 / (2 * α 2) - Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2),
      α 1,
      α 1 + α 3 / (2 * α 2) + Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2)] i :=
  rfl

/-- Three quadrature weights `![ω₁, ω₂, ω₃]` of the 3-delta HyQMOM closure
(`equation_intro.tex:146,165-166`). -/
noncomputable def hyqmomWeights (α : Fin 5 → ℝ) : Fin 3 → ℝ :=
  ![(hyqmomDensityTilde α / 2) * (1 + (α 3 / (2 * α 2)) /
        Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2)),
    α 0 - hyqmomDensityTilde α,
    (hyqmomDensityTilde α / 2) * (1 - (α 3 / (2 * α 2)) /
        Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2))]

lemma hyqmomWeights_def (α : Fin 5 → ℝ) : hyqmomWeights α =
    ![(hyqmomDensityTilde α / 2) * (1 + (α 3 / (2 * α 2)) /
          Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2)),
      α 0 - hyqmomDensityTilde α,
      (hyqmomDensityTilde α / 2) * (1 - (α 3 / (2 * α 2)) /
          Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2))] := rfl

@[simp, grind =] theorem hyqmomWeights_apply (α : Fin 5 → ℝ) (i : Fin 3) : hyqmomWeights α i =
    ![(hyqmomDensityTilde α / 2) * (1 + (α 3 / (2 * α 2)) /
          Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2)),
      α 0 - hyqmomDensityTilde α,
      (hyqmomDensityTilde α / 2) * (1 - (α 3 / (2 * α 2)) /
          Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2))] i := rfl

/-- Fifth-moment HyQMOM closure in primitive variables (`equation_intro.tex:180`). -/
noncomputable def hyqmomClosureM5Prim (α : Fin 5 → ℝ) : ℝ :=
  α 0 * α 1 ^ 5 + 10 * α 2 * α 1 ^ 3 + 10 * α 3 * α 1 ^ 2 +
    5 * fourthCentralOfPrim α * α 1 + 2 * α 3 * fourthCentralOfPrim α / α 2 -
    α 3 ^ 3 / α 2 ^ 2

lemma hyqmomClosureM5Prim_def (α : Fin 5 → ℝ) : hyqmomClosureM5Prim α =
    α 0 * α 1 ^ 5 + 10 * α 2 * α 1 ^ 3 + 10 * α 3 * α 1 ^ 2 +
      5 * fourthCentralOfPrim α * α 1 + 2 * α 3 * fourthCentralOfPrim α / α 2 -
      α 3 ^ 3 / α 2 ^ 2 := rfl

/-- Fifth-moment HyQMOM closure in conservative variables, defined via `consToPrim`. -/
noncomputable def hyqmomClosureM5Cons (q : Fin 5 → ℝ) : ℝ := hyqmomClosureM5Prim (consToPrim q)

lemma hyqmomClosureM5Cons_def (q : Fin 5 → ℝ) :
    hyqmomClosureM5Cons q = hyqmomClosureM5Prim (consToPrim q) := rfl

@[simp, grind =] theorem hyqmomClosureM5Cons_primToCons {α : Fin 5 → ℝ}
    (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    hyqmomClosureM5Cons (primToCons α) = hyqmomClosureM5Prim α := by
  rw [hyqmomClosureM5Cons_def, consToPrim_primToCons hρ hp]

private lemma hyqmom_radical_gt_abs_center {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    |α 3 / (2 * α 2)| <
      Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2) := by
  have hrt := hyqmomDensityTilde_pos hα
  rw [isRealizablePrim_iff] at hα
  have hsq : |α 3 / (2 * α 2)| ^ 2 < α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2 := by
    rw [sq_abs]; linarith [div_pos hα.2.1 hrt]
  exact (Real.lt_sqrt (abs_nonneg _)).mpr hsq

/-- All three HyQMOM quadrature weights are strictly positive under `IsRealizablePrim α`. -/
theorem hyqmomWeights_pos {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    ∀ i : Fin 3, 0 < hyqmomWeights α i := by
  have hrt := hyqmomDensityTilde_pos hα; have hlt := hyqmomDensityTilde_lt_density hα
  have hrad := hyqmom_radical_gt_abs_center hα
  set s := Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2)
  have hs_pos : 0 < s := (abs_nonneg _).trans_lt hrad
  have hratio : |α 3 / (2 * α 2)| / s < 1 := (div_lt_one hs_pos).mpr hrad
  have hpos : (α 3 / (2 * α 2)) / s < 1 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (le_abs_self _) hs_pos.le) hratio
  have hneg : -(1 : ℝ) < (α 3 / (2 * α 2)) / s := by
    have h1 : -(α 3 / (2 * α 2)) / s < 1 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (neg_le_abs _) hs_pos.le) hratio
    linarith [neg_div s (α 3 / (2 * α 2))]
  intro i; rcases fin3_cases i with rfl | rfl | rfl
  · exact mul_pos (half_pos hrt) (by change 0 < 1 + (α 3 / (2 * α 2)) / s; linarith)
  · simp only [hyqmomWeights_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · exact mul_pos (half_pos hrt) (by change 0 < 1 - (α 3 / (2 * α 2)) / s; linarith)

/-- The three HyQMOM nodes satisfy $\mu_1 < u < \mu_3$ under `IsRealizablePrim α`. -/
theorem strictMono_hyqmomNodes {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    StrictMono (hyqmomNodes α) := by
  have hrad := hyqmom_radical_gt_abs_center hα
  have h01 : hyqmomNodes α 0 < hyqmomNodes α 1 := by
    simp only [hyqmomNodes_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [le_abs_self (α 3 / (2 * α 2))]
  have h12 : hyqmomNodes α 1 < hyqmomNodes α 2 := by
    simp only [hyqmomNodes_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith [neg_le_abs (α 3 / (2 * α 2))]
  intro i j hij
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp at hij <;> linarith

/-- The outer HyQMOM nodes $\mu_1, \mu_3$ are roots of `hyqmomQuadPoly α`. -/
theorem eval_hyqmomQuadPoly_nodes {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    (hyqmomQuadPoly α).eval (hyqmomNodes α 0) = 0 ∧
      (hyqmomQuadPoly α).eval (hyqmomNodes α 2) = 0 := by
  have hrt := hyqmomDensityTilde_pos hα; rw [isRealizablePrim_iff] at hα
  have hsq : Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2) ^ 2 =
      α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2 :=
    Real.sq_sqrt (add_nonneg (div_nonneg hα.2.1.le hrt.le) (sq_nonneg _))
  have hroot : ∀ σ : ℝ, σ ^ 2 = 1 →
      let s := Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2)
      α 2 ^ 2 - α 2 * hyqmomDensityTilde α * ((α 1 + α 3 / (2 * α 2) + σ * s) - α 1) ^ 2 +
        α 3 * hyqmomDensityTilde α * ((α 1 + α 3 / (2 * α 2) + σ * s) - α 1) = 0 := by
    intro σ hσ s
    have hp : (α 1 + α 3 / (2 * α 2) + σ * s - α 1) ^ 2 =
        (α 3 / (2 * α 2)) ^ 2 + 2 * σ * (α 3 / (2 * α 2)) * s + σ ^ 2 * s ^ 2 := by ring
    rw [hp, hσ, one_mul, hsq]; field_simp [hα.2.1.ne', hrt.ne']; ring
  constructor
  · simp only [eval_hyqmomQuadPoly, hyqmomNodes_apply, Matrix.cons_val_zero]
    simpa [sub_eq_add_neg] using hroot (-1) (by norm_num)
  · simp only [eval_hyqmomQuadPoly, hyqmomNodes_apply, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; simpa using hroot 1 (by norm_num)

private lemma hyqmom_central_moments {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    let δ : Fin 3 → ℝ := fun i ↦ hyqmomNodes α i - α 1
    (∑ i : Fin 3, hyqmomWeights α i = α 0) ∧
      (∑ i : Fin 3, hyqmomWeights α i * δ i = 0) ∧
      (∑ i : Fin 3, hyqmomWeights α i * δ i ^ 2 = α 2) ∧
      (∑ i : Fin 3, hyqmomWeights α i * δ i ^ 3 = α 3) ∧
      (∑ i : Fin 3, hyqmomWeights α i * δ i ^ 4 = fourthCentralOfPrim α) ∧
      (∑ i : Fin 3, hyqmomWeights α i * δ i ^ 5 =
        2 * α 3 * fourthCentralOfPrim α / α 2 - α 3 ^ 3 / α 2 ^ 2) := by
  have hrt := hyqmomDensityTilde_pos hα
  have hs_pos : 0 < Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2) :=
    (abs_nonneg _).trans_lt (hyqmom_radical_gt_abs_center hα)
  rw [isRealizablePrim_iff] at hα
  have hsq : Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2) ^ 2 =
      α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2 :=
    Real.sq_sqrt (add_nonneg (div_nonneg hα.2.1.le hrt.le) (sq_nonneg _))
  have hprat := pressure_div_hyqmomDensityTilde hα.1.ne' hα.2.1.ne'
  set s := Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2)
  set c := α 3 / (2 * α 2); set rt := hyqmomDensityTilde α
  have h0 : ∑ i : Fin 3, hyqmomWeights α i = α 0 := by
    rw [Fin.sum_univ_three]; simp only [hyqmomWeights_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hred : ∀ k : ℕ, (∑ i : Fin 3, hyqmomWeights α i * (hyqmomNodes α i - α 1) ^ (k + 1)) =
      (rt / 2) * (1 + c / s) * (c - s) ^ (k + 1) + (rt / 2) * (1 - c / s) * (c + s) ^ (k + 1) :=
    fun k ↦ by
      rw [Fin.sum_univ_three]; simp only [hyqmomWeights_apply, hyqmomNodes_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [show α 1 - α 1 = 0 by ring, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero,
        show α 1 + c - s - α 1 = c - s by ring, show α 1 + c + s - α 1 = c + s by ring]
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun i ↦ hyqmomWeights α i * (hyqmomNodes α i - α 1)) =
        fun i ↦ hyqmomWeights α i * (hyqmomNodes α i - α 1) ^ 1 by simp, hred 0]
    field_simp [hs_pos.ne']; ring
  · rw [hred 1, show (rt / 2) * (1 + c / s) * (c - s) ^ 2 +
        (rt / 2) * (1 - c / s) * (c + s) ^ 2 = rt * (s ^ 2 - c ^ 2) by
      field_simp [hs_pos.ne']; ring, hsq]; field_simp [hrt.ne']; ring
  · rw [hred 2, show (rt / 2) * (1 + c / s) * (c - s) ^ 3 +
        (rt / 2) * (1 - c / s) * (c + s) ^ 3 = 2 * rt * c * (s ^ 2 - c ^ 2) by
      field_simp [hs_pos.ne']; ring, hsq]; simp only [c]; field_simp [hrt.ne', hα.2.1.ne']; ring
  · rw [hred 3, fourthCentralOfPrim_apply, show (rt / 2) * (1 + c / s) * (c - s) ^ 4 +
        (rt / 2) * (1 - c / s) * (c + s) ^ 4 = rt * (s ^ 2 - c ^ 2) * (3 * c ^ 2 + s ^ 2) by
      field_simp [hs_pos.ne']; ring, hsq,
      show rt * (α 2 / rt + c ^ 2 - c ^ 2) * (3 * c ^ 2 + (α 2 / rt + c ^ 2)) =
        4 * c ^ 2 * α 2 + α 2 * (α 2 / rt) by field_simp [hrt.ne']; ring, hprat]
    simp only [c]; field_simp [hα.1.ne', hα.2.1.ne']; ring
  · rw [hred 4, fourthCentralOfPrim_apply, show (rt / 2) * (1 + c / s) * (c - s) ^ 5 +
        (rt / 2) * (1 - c / s) * (c + s) ^ 5 = 4 * rt * c * (s ^ 2 - c ^ 2) * (c ^ 2 + s ^ 2) by
      field_simp [hs_pos.ne']; ring, hsq,
      show 4 * rt * c * (α 2 / rt + c ^ 2 - c ^ 2) * (c ^ 2 + (α 2 / rt + c ^ 2)) =
        4 * c * α 2 * (2 * c ^ 2 + α 2 / rt) by field_simp [hrt.ne']; ring, hprat]
    simp only [c]; field_simp [hα.1.ne', hα.2.1.ne']; ring

private lemma sum3_mul_add_pow (w d : Fin 3 → ℝ) (u : ℝ) :
    (∑ i, w i * (d i + u) = ∑ i, w i * d i + u * ∑ i, w i) ∧
    (∑ i, w i * (d i + u) ^ 2 = ∑ i, w i * d i ^ 2 + 2 * u * ∑ i, w i * d i +
      u ^ 2 * ∑ i, w i) ∧
    (∑ i, w i * (d i + u) ^ 3 = ∑ i, w i * d i ^ 3 + 3 * u * ∑ i, w i * d i ^ 2 +
      3 * u ^ 2 * ∑ i, w i * d i + u ^ 3 * ∑ i, w i) ∧
    (∑ i, w i * (d i + u) ^ 4 = ∑ i, w i * d i ^ 4 + 4 * u * ∑ i, w i * d i ^ 3 +
      6 * u ^ 2 * ∑ i, w i * d i ^ 2 + 4 * u ^ 3 * ∑ i, w i * d i + u ^ 4 * ∑ i, w i) ∧
    (∑ i, w i * (d i + u) ^ 5 = ∑ i, w i * d i ^ 5 + 5 * u * ∑ i, w i * d i ^ 4 +
      10 * u ^ 2 * ∑ i, w i * d i ^ 3 + 10 * u ^ 3 * ∑ i, w i * d i ^ 2 +
      5 * u ^ 4 * ∑ i, w i * d i + u ^ 5 * ∑ i, w i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.sum_univ_three] <;> ring

/-- Exact moment inversion: the 3-delta HyQMOM quadrature matches moments `0..4` (`primToCons α`)
and produces `hyqmomClosureM5Prim α` at moment `5` under `IsRealizablePrim α`. -/
theorem hyqmom_matches_moments {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    (∀ l : Fin 5, ∑ i : Fin 3, hyqmomWeights α i * hyqmomNodes α i ^ (l : ℕ) = primToCons α l) ∧
      ∑ i : Fin 3, hyqmomWeights α i * hyqmomNodes α i ^ 5 = hyqmomClosureM5Prim α := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hyqmom_central_moments hα; dsimp only at h1 h2 h3 h4 h5
  obtain ⟨s1, s2, s3, s4, s5⟩ := sum3_mul_add_pow (hyqmomWeights α) (fun i ↦ hyqmomNodes α i - α 1)
    (α 1)
  have hnu : ∀ k : ℕ, ∑ i : Fin 3, hyqmomWeights α i * hyqmomNodes α i ^ k =
      ∑ i : Fin 3, hyqmomWeights α i * ((hyqmomNodes α i - α 1) + α 1) ^ k :=
    fun k ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  constructor
  · intro l; rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl
    · simpa [primToCons_apply] using h0
    · simp only [Fin.val_one, pow_one, primToCons_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show ∑ i, hyqmomWeights α i * hyqmomNodes α i =
          ∑ i, hyqmomWeights α i * ((hyqmomNodes α i - α 1) + α 1) from
        Finset.sum_congr rfl fun i _ ↦ by ring, s1, h1, h0]; ring
    · simp only [Fin.val_two, primToCons_apply, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rw [hnu 2, s2, h2, h1, h0]; ring
    · rw [show ((3 : Fin 5) : ℕ) = 3 from rfl]; simp only [primToCons_apply,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [hnu 3, s3, h3, h2, h1, h0]; ring
    · rw [show ((4 : Fin 5) : ℕ) = 4 from rfl]; simp only [primToCons_apply,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      rw [hnu 4, s4, h4, h3, h2, h1, h0, fourthCentralOfPrim_apply]; ring
  · rw [hnu 5, s5, h5, h4, h3, h2, h1, h0, hyqmomClosureM5Prim_def]; ring

/-- Fourth-moment inversion identity for $\widetilde{\rho} = \rho - \omega_2$ when `α 1 ≠ 0`
(`equation_intro.tex:145-150`, `\label{eqn:hyqmom_inversion_2}`). -/
theorem hyqmomDensityTilde_eq_inversion {α : Fin 5 → ℝ} (hα : IsRealizablePrim α)
    (hu : α 1 ≠ 0) :
    hyqmomDensityTilde α =
      hyqmomWeights α 0 * (hyqmomNodes α 0 / α 1) ^ 4 +
        hyqmomWeights α 2 * (hyqmomNodes α 2 / α 1) ^ 4 -
        (6 * α 0 * α 2 ^ 2 * α 1 ^ 2 + 4 * α 0 * α 2 * α 3 * α 1 + α 2 ^ 3 +
          α 0 * α 3 ^ 2 + α 0 * α 2 * α 4) / (α 0 * α 2 * α 1 ^ 4) := by
  have hm4 := (hyqmom_matches_moments hα).1 4
  rw [Fin.sum_univ_three, primToCons_apply] at hm4
  simp only [hyqmomWeights_apply, hyqmomNodes_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hm4 ⊢
  rw [isRealizablePrim_iff] at hα
  set s := Real.sqrt (α 2 / hyqmomDensityTilde α + (α 3 / (2 * α 2)) ^ 2)
  change hyqmomDensityTilde α / 2 * (1 + α 3 / (2 * α 2) / s) * (α 1 + α 3 / (2 * α 2) - s) ^ 4 +
      (α 0 - hyqmomDensityTilde α) * α 1 ^ 4 +
      hyqmomDensityTilde α / 2 * (1 - α 3 / (2 * α 2) / s) * (α 1 + α 3 / (2 * α 2) + s) ^ 4 =
    α 0 * α 1 ^ 4 + 6 * α 2 * α 1 ^ 2 + 4 * α 3 * α 1 +
      (α 2 ^ 2 / α 0 + α 3 ^ 2 / α 2 + α 4) at hm4
  change hyqmomDensityTilde α = hyqmomDensityTilde α / 2 * (1 + α 3 / (2 * α 2) / s) *
      ((α 1 + α 3 / (2 * α 2) - s) / α 1) ^ 4 + hyqmomDensityTilde α / 2 *
      (1 - α 3 / (2 * α 2) / s) * ((α 1 + α 3 / (2 * α 2) + s) / α 1) ^ 4 -
      (6 * α 0 * α 2 ^ 2 * α 1 ^ 2 + 4 * α 0 * α 2 * α 3 * α 1 + α 2 ^ 3 +
        α 0 * α 3 ^ 2 + α 0 * α 2 * α 4) / (α 0 * α 2 * α 1 ^ 4)
  field_simp [hα.1.ne', hα.2.1.ne', hu] at hm4 ⊢; linarith

end HyqmomInversion

/-! ### 2. HyQMOM Fluid System, Jacobians, and Matrix Similarity -/

section HyqmomFluidSystem

/-- Conservative flux vector $\vec{f}(\vec{q}) = [\mathsf{M}_1, \mathsf{M}_2, \mathsf{M}_3,
\mathsf{M}_4, \mathsf{M}_5^\star]^T$ (`equation_intro.tex:205-209`). -/
noncomputable def hyqmomFlux (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![q 1, q 2, q 3, q 4, hyqmomClosureM5Cons q]

lemma hyqmomFlux_def (q : Fin 5 → ℝ) :
    hyqmomFlux q = ![q 1, q 2, q 3, q 4, hyqmomClosureM5Cons q] := rfl

@[simp, grind =] theorem hyqmomFlux_apply (q : Fin 5 → ℝ) (i : Fin 5) :
    hyqmomFlux q i = ![q 1, q 2, q 3, q 4, hyqmomClosureM5Cons q] i := rfl

/-- Primitive-variable flux matrix $\mat{B}(\vec{\alpha})$ (`equation_intro.tex:220-227`). -/
noncomputable def hyqmomPrimMatrix (α : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
  ![![α 1, α 0, 0, 0, 0], ![0, α 1, 1 / α 0, 0, 0], ![0, 3 * α 2, α 1, 1, 0],
    ![-(α 2 ^ 2 / α 0 ^ 2), 4 * α 3, -(α 3 ^ 2 / α 2 ^ 2) - α 2 / α 0,
      α 1 + 2 * α 3 / α 2, 1],
    ![0, 5 * α 4, -(2 * α 4 * α 3 / α 2 ^ 2), 2 * α 4 / α 2, α 1]]

lemma hyqmomPrimMatrix_def (α : Fin 5 → ℝ) : hyqmomPrimMatrix α = Matrix.of
    ![![α 1, α 0, 0, 0, 0], ![0, α 1, 1 / α 0, 0, 0], ![0, 3 * α 2, α 1, 1, 0],
      ![-(α 2 ^ 2 / α 0 ^ 2), 4 * α 3, -(α 3 ^ 2 / α 2 ^ 2) - α 2 / α 0,
        α 1 + 2 * α 3 / α 2, 1],
      ![0, 5 * α 4, -(2 * α 4 * α 3 / α 2 ^ 2), 2 * α 4 / α 2, α 1]] := rfl

@[simp, grind =] theorem hyqmomPrimMatrix_apply (α : Fin 5 → ℝ) (i j : Fin 5) :
    hyqmomPrimMatrix α i j =
      ![![α 1, α 0, 0, 0, 0], ![0, α 1, 1 / α 0, 0, 0], ![0, 3 * α 2, α 1, 1, 0],
        ![-(α 2 ^ 2 / α 0 ^ 2), 4 * α 3, -(α 3 ^ 2 / α 2 ^ 2) - α 2 / α 0,
          α 1 + 2 * α 3 / α 2, 1],
        ![0, 5 * α 4, -(2 * α 4 * α 3 / α 2 ^ 2), 2 * α 4 / α 2, α 1]] i j := rfl

/-- Jacobian matrix $\partial \vec{q} / \partial \vec{\alpha}$ of `primToCons`
(`equation_intro.tex:331-339`). -/
noncomputable def hyqmomPrimToConsJac (α : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
  ![![1, 0, 0, 0, 0], ![α 1, α 0, 0, 0, 0], ![α 1 ^ 2, 2 * α 0 * α 1, 1, 0, 0],
    ![α 1 ^ 3, 3 * (α 2 + α 0 * α 1 ^ 2), 3 * α 1, 1, 0],
    ![(α 0 ^ 2 * α 1 ^ 4 - α 2 ^ 2) / α 0 ^ 2, 4 * (α 3 + 3 * α 2 * α 1 + α 0 * α 1 ^ 3),
      (6 * α 0 * α 2 ^ 2 * α 1 ^ 2 + 2 * α 2 ^ 3 - α 0 * α 3 ^ 2) / (α 0 * α 2 ^ 2),
      (2 * α 3 + 4 * α 2 * α 1) / α 2, 1]]

lemma hyqmomPrimToConsJac_def (α : Fin 5 → ℝ) : hyqmomPrimToConsJac α = Matrix.of
    ![![1, 0, 0, 0, 0], ![α 1, α 0, 0, 0, 0], ![α 1 ^ 2, 2 * α 0 * α 1, 1, 0, 0],
      ![α 1 ^ 3, 3 * (α 2 + α 0 * α 1 ^ 2), 3 * α 1, 1, 0],
      ![(α 0 ^ 2 * α 1 ^ 4 - α 2 ^ 2) / α 0 ^ 2, 4 * (α 3 + 3 * α 2 * α 1 + α 0 * α 1 ^ 3),
        (6 * α 0 * α 2 ^ 2 * α 1 ^ 2 + 2 * α 2 ^ 3 - α 0 * α 3 ^ 2) / (α 0 * α 2 ^ 2),
        (2 * α 3 + 4 * α 2 * α 1) / α 2, 1]] := rfl

@[simp, grind =] theorem hyqmomPrimToConsJac_apply (α : Fin 5 → ℝ) (i j : Fin 5) :
    hyqmomPrimToConsJac α i j =
      ![![1, 0, 0, 0, 0], ![α 1, α 0, 0, 0, 0], ![α 1 ^ 2, 2 * α 0 * α 1, 1, 0, 0],
        ![α 1 ^ 3, 3 * (α 2 + α 0 * α 1 ^ 2), 3 * α 1, 1, 0],
        ![(α 0 ^ 2 * α 1 ^ 4 - α 2 ^ 2) / α 0 ^ 2, 4 * (α 3 + 3 * α 2 * α 1 + α 0 * α 1 ^ 3),
          (6 * α 0 * α 2 ^ 2 * α 1 ^ 2 + 2 * α 2 ^ 3 - α 0 * α 3 ^ 2) / (α 0 * α 2 ^ 2),
          (2 * α 3 + 4 * α 2 * α 1) / α 2, 1]] i j := rfl

/-- Conservative flux Jacobian $\mat{A}(\vec{q}) = \vec{f}(\vec{q})_{,\vec{q}}$
(`equation_intro.tex:235-242`). -/
noncomputable def hyqmomFluxJac (q : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
  ![![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1],
    fun j ↦ fderiv ℝ hyqmomClosureM5Cons q (Pi.single j 1)]

lemma hyqmomFluxJac_def (q : Fin 5 → ℝ) : hyqmomFluxJac q = Matrix.of
    ![![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1],
      fun j ↦ fderiv ℝ hyqmomClosureM5Cons q (Pi.single j 1)] := rfl

@[simp, grind =] theorem hyqmomFluxJac_apply (q : Fin 5 → ℝ) (i j : Fin 5) :
    hyqmomFluxJac q i j =
      ![![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1],
        fun k ↦ fderiv ℝ hyqmomClosureM5Cons q (Pi.single k 1)] i j := rfl

private lemma clm_proj_toContinuousLinearMap_toLin' (M : Matrix (Fin 5) (Fin 5) ℝ) (i : Fin 5) :
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) =
      ∑ j : Fin 5, M i j • coordProj j := by
  ext v; simp [Matrix.mulVec, dotProduct, coordProj]

private lemma toContinuousLinearMap_toLin'_eq_iff (M N : Matrix (Fin 5) (Fin 5) ℝ) :
    LinearMap.toContinuousLinearMap (Matrix.toLin' M) =
        LinearMap.toContinuousLinearMap (Matrix.toLin' N) ↔ M = N := by
  constructor
  · intro h; ext i j
    simpa [Matrix.mulVec_single] using congrFun (DFunLike.congr_fun h (Pi.single j (1 : ℝ))) i
  · intro h; rw [h]

private lemma toContinuousLinearMap_toLin'_comp (M N : Matrix (Fin 5) (Fin 5) ℝ) :
    (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' N)) =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (M * N)) := by
  ext v i; simp [Matrix.mulVec_mulVec]

private lemma hasFDerivAt_fourthCentralOfPrim {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    HasFDerivAt fourthCentralOfPrim
      ((-(α 2 ^ 2 / α 0 ^ 2)) • coordProj 0 +
        (2 * α 2 / α 0 - α 3 ^ 2 / α 2 ^ 2) • coordProj 2 +
        (2 * α 3 / α 2) • coordProj 3 + coordProj 4) α := by
  have d0 := hasFDerivAt_coord (α := α) 0; have d2 := hasFDerivAt_coord (α := α) 2
  have d3 := hasFDerivAt_coord (α := α) 3; have d4 := hasFDerivAt_coord (α := α) 4
  convert ((hasFDerivAt_div_real (d2.pow 2) d0 hρ).add
    (hasFDerivAt_div_real (d3.pow 2) d2 hp)).add d4 using 1
  · ext β; simp [fourthCentralOfPrim_apply]
  · ext v; simp only [add_apply, sub_apply, smul_apply, coordProj,
      ContinuousLinearMap.proj_apply, smul_eq_mul]; field_simp [hρ, hp]; ring

/-- Exact Fréchet derivative of `primToCons` at `α` when `α 0 ≠ 0` and `α 2 ≠ 0`. -/
theorem hasFDerivAt_primToCons {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    HasFDerivAt primToCons
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (hyqmomPrimToConsJac α))) α := by
  rw [hasFDerivAt_pi']; intro i
  rw [clm_proj_toContinuousLinearMap_toLin', Fin.sum_univ_five]
  have d0 := hasFDerivAt_coord (α := α) 0; have d1 := hasFDerivAt_coord (α := α) 1
  have d2 := hasFDerivAt_coord (α := α) 2; have d3 := hasFDerivAt_coord (α := α) 3
  have dr := hasFDerivAt_fourthCentralOfPrim hρ hp
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · convert d0 using 1
    · ext β; simp [primToCons_apply]
    · ext v; simp [hyqmomPrimToConsJac_apply, coordProj]
  · convert d0.mul d1 using 1
    · ext β; simp [primToCons_apply]
    · ext v; simp [hyqmomPrimToConsJac_apply, coordProj]; ring
  · convert (d0.mul (d1.pow 2)).add d2 using 1
    · ext β; simp [primToCons_apply]
    · ext v; simp [hyqmomPrimToConsJac_apply, coordProj, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_two]; ring
  · convert ((d0.mul (d1.pow 3)).add ((d2.const_mul 3).mul d1)).add d3 using 1
    · ext β; simp [primToCons_apply]
    · ext v; simp [hyqmomPrimToConsJac_apply, coordProj, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_three]; ring
  · convert (((d0.mul (d1.pow 4)).add ((d2.const_mul 6).mul (d1.pow 2))).add
        ((d3.const_mul 4).mul d1)).add dr using 1
    · ext β; simp [primToCons_apply, fourthCentralOfPrim_apply]
    · ext v; simp only [add_apply, smul_apply, coordProj, ContinuousLinearMap.proj_apply,
        hyqmomPrimToConsJac_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        smul_eq_mul]; field_simp [hρ, hp]; ring

/-- Determinant of `hyqmomPrimToConsJac α` equals `α 0` (lower triangular with diagonal
`1, α 0, 1, 1, 1`). -/
theorem det_hyqmomPrimToConsJac (α : Fin 5 → ℝ) :
    (hyqmomPrimToConsJac α).det = α 0 := by
  have h5 := det_fin_five_row_zero_two (hyqmomPrimToConsJac α)
    (by simp [hyqmomPrimToConsJac_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two])
    (by simp [hyqmomPrimToConsJac_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three])
    (by simp [hyqmomPrimToConsJac_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_four])
  have h01 : hyqmomPrimToConsJac α 0 1 = 0 := by simp [hyqmomPrimToConsJac_apply]
  have h4 := det_fin_four_row_zero_two
    ((hyqmomPrimToConsJac α).submatrix Fin.succ (Fin.succAbove 0))
    (by simp [hyqmomPrimToConsJac_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three])
    (by simp [hyqmomPrimToConsJac_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_four])
  have h12 : (hyqmomPrimToConsJac α).submatrix Fin.succ (Fin.succAbove 0) 0 1 = 0 := by
    simp [hyqmomPrimToConsJac_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two]
  rw [h5, h01, zero_mul, sub_zero, h4, h12, zero_mul, sub_zero, Matrix.det_fin_three]
  simp [hyqmomPrimToConsJac_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]

/-- Invertibility of `hyqmomPrimToConsJac α` whenever `α 0 ≠ 0`. -/
theorem isUnit_hyqmomPrimToConsJac {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) :
    IsUnit (hyqmomPrimToConsJac α) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_hyqmomPrimToConsJac]
  exact isUnit_iff_ne_zero.mpr hρ

/-- Differentiability of `consToPrim` whenever `q 0 ≠ 0` and `pressureOfCons q ≠ 0`. -/
theorem differentiableAt_consToPrim {q : Fin 5 → ℝ} (hρ : q 0 ≠ 0)
    (hp : pressureOfCons q ≠ 0) : DifferentiableAt ℝ consToPrim q := by
  rw [pressureOfCons_apply] at hp
  have hden : q 1 ^ 2 - q 0 * q 2 ≠ 0 := by intro h0; apply hp; field_simp [hρ]; linarith
  have hd : ∀ j : Fin 5, DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ y j) q :=
    fun j ↦ (hasFDerivAt_coord j).differentiableAt
  refine differentiableAt_pi.mpr fun i ↦ ?_
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simpa [consToPrim_apply] using hd 0
  · simpa [consToPrim_apply] using differentiableAt_div_real (hd 1) (hd 0) hρ
  · convert (hd 2).sub (differentiableAt_div_real ((hd 1).pow 2) (hd 0) hρ) using 1
    ext x; simp [consToPrim_apply]
  · have ht1 := differentiableAt_div_real (((hd 1).const_mul 3).mul (hd 2)) (hd 0) hρ
    have ht2 := differentiableAt_div_real (((hd 1).pow 3).const_mul 2) ((hd 0).pow 2)
      (pow_ne_zero 2 hρ)
    convert ((hd 3).sub ht1).add ht2 using 1; ext x; simp [consToPrim_apply]
  · have hnum : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦
        y 2 ^ 3 - 2 * y 1 * y 2 * y 3 + y 0 * y 3 ^ 2 + y 1 ^ 2 * y 4 - y 0 * y 2 * y 4) q :=
      ((((hd 2).pow 3).sub ((((hd 1).const_mul 2).mul (hd 2)).mul (hd 3))).add
        ((hd 0).mul ((hd 3).pow 2))).add (((hd 1).pow 2).mul (hd 4)) |>.sub
        (((hd 0).mul (hd 2)).mul (hd 4))
    simpa [consToPrim_apply] using
      differentiableAt_div_real hnum (((hd 1).pow 2).sub ((hd 0).mul (hd 2))) hden

private lemma hasFDerivAt_hyqmomClosureM5Prim {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    HasFDerivAt hyqmomClosureM5Prim
      (∑ j : Fin 5, ((hyqmomPrimToConsJac α * hyqmomPrimMatrix α) 4 j) • coordProj j) α := by
  have d0 := hasFDerivAt_coord (α := α) 0; have d1 := hasFDerivAt_coord (α := α) 1
  have d2 := hasFDerivAt_coord (α := α) 2; have d3 := hasFDerivAt_coord (α := α) 3
  have dr := hasFDerivAt_fourthCentralOfPrim hρ hp
  have ht1 := hasFDerivAt_div_real ((d3.const_mul 2).mul dr) d2 hp
  have ht2 := hasFDerivAt_div_real (d3.pow 3) (d2.pow 2) (pow_ne_zero 2 hp)
  have hm5 := (((((d0.mul (d1.pow 5)).add ((d2.const_mul 10).mul (d1.pow 3))).add
      ((d3.const_mul 10).mul (d1.pow 2))).add ((dr.const_mul 5).mul d1)).add ht1).sub ht2
  convert hm5 using 1
  · ext β; simp [hyqmomClosureM5Prim_def]
  · ext v; simp only [Fin.sum_univ_five, add_apply, sub_apply, smul_apply, coordProj,
      ContinuousLinearMap.proj_apply, Matrix.mul_apply, hyqmomPrimToConsJac_apply,
      hyqmomPrimMatrix_apply, fourthCentralOfPrim_apply, Pi.mul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]; field_simp [hρ, hp]; ring

/-- Differentiability and Fréchet derivative of `hyqmomClosureM5Cons` whenever `q 0 ≠ 0` and
`pressureOfCons q ≠ 0`. -/
theorem hasFDerivAt_hyqmomClosureM5Cons {q : Fin 5 → ℝ} (hρ : q 0 ≠ 0)
    (hp : pressureOfCons q ≠ 0) :
    HasFDerivAt hyqmomClosureM5Cons (fderiv ℝ hyqmomClosureM5Cons q) q := by
  have hcons := differentiableAt_consToPrim hρ hp
  have hp0 : consToPrim q 0 ≠ 0 := by simpa [consToPrim_apply] using hρ
  have hp2 : consToPrim q 2 ≠ 0 := by simpa [consToPrim_apply, pressureOfCons_apply] using hp
  exact ((hasFDerivAt_hyqmomClosureM5Prim hp0 hp2).differentiableAt.comp q hcons).hasFDerivAt

/-- Exact Fréchet derivative of `hyqmomFlux` given by `hyqmomFluxJac q` whenever `q 0 ≠ 0` and
`pressureOfCons q ≠ 0` (in particular on `{q | 0 < q 0 ∧ 0 < pressureOfCons q}`). -/
theorem hasFDerivAt_hyqmomFlux {q : Fin 5 → ℝ} (hρ : q 0 ≠ 0) (hp : pressureOfCons q ≠ 0) :
    HasFDerivAt hyqmomFlux
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (hyqmomFluxJac q))) q := by
  have hrow : ∀ (k : Fin 4) (v : Fin 5 → ℝ),
      (∑ j : Fin 5, hyqmomFluxJac q k.castSucc j * v j) = v k.succ := fun k v ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [hyqmomFluxJac_apply, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons]
  rw [hasFDerivAt_pi']; intro i; rw [clm_proj_toContinuousLinearMap_toLin']
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · convert hasFDerivAt_coord (α := q) 1 using 1
    · ext x; simp [hyqmomFlux_apply]
    · ext v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, coordProj,
        ContinuousLinearMap.proj_apply, smul_eq_mul]; simpa using hrow 0 v
  · convert hasFDerivAt_coord (α := q) 2 using 1
    · ext x; simp [hyqmomFlux_apply]
    · ext v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, coordProj,
        ContinuousLinearMap.proj_apply, smul_eq_mul]; simpa using hrow 1 v
  · convert hasFDerivAt_coord (α := q) 3 using 1
    · ext x; simp [hyqmomFlux_apply]
    · ext v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, coordProj,
        ContinuousLinearMap.proj_apply, smul_eq_mul]; simpa using hrow 2 v
  · convert hasFDerivAt_coord (α := q) 4 using 1
    · ext x; simp [hyqmomFlux_apply]
    · ext v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, coordProj,
        ContinuousLinearMap.proj_apply, smul_eq_mul]; simpa using hrow 3 v
  · convert hasFDerivAt_hyqmomClosureM5Cons hρ hp using 1
    · ext x; simp [hyqmomFlux_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_four]
    · ext v; have hv : v = ∑ j : Fin 5, v j • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp [hyqmomFluxJac_apply, coordProj, smul_eq_mul, mul_comm,
        Matrix.tail_cons, Matrix.cons_val_four]

private lemma primToConsJac_mul_primMatrix_castSucc {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0)
    (hp : α 2 ≠ 0) (i : Fin 4) (j : Fin 5) :
    (hyqmomPrimToConsJac α * hyqmomPrimMatrix α) i.castSucc j =
      hyqmomPrimToConsJac α i.succ j := by
  have hcast : ∀ a : Fin 4, (a = 0 ∧ a.castSucc = 0 ∧ a.succ = 1) ∨
      (a = 1 ∧ a.castSucc = 1 ∧ a.succ = 2) ∨ (a = 2 ∧ a.castSucc = 2 ∧ a.succ = 3) ∨
      (a = 3 ∧ a.castSucc = 3 ∧ a.succ = 4) := by decide
  rcases hcast i with ⟨-, hci, hsi⟩ | ⟨-, hci, hsi⟩ | ⟨-, hci, hsi⟩ | ⟨-, hci, hsi⟩ <;>
  · rw [hci, hsi]; rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_five, hyqmomPrimToConsJac_apply,
        hyqmomPrimMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      first | ring1 | (field_simp [hρ, hp]; ring)

/-- Similarity identity $\mat{A}(\vec{q}(\vec{\alpha})) (\partial \vec{q}/\partial \vec{\alpha})
= (\partial \vec{q}/\partial \vec{\alpha}) \mat{B}(\vec{\alpha})$ for `α 0 ≠ 0` and
`α 2 ≠ 0` (`equation_intro.tex:245-248`). -/
theorem hyqmomFluxJac_mul_primToConsJac {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    hyqmomFluxJac (primToCons α) * hyqmomPrimToConsJac α =
      hyqmomPrimToConsJac α * hyqmomPrimMatrix α := by
  have hq0 : primToCons α 0 ≠ 0 := by simpa [primToCons_apply] using hρ
  have hqp : pressureOfCons (primToCons α) ≠ 0 := by
    have h2 := congrFun (consToPrim_primToCons hρ hp) 2
    have h2' : pressureOfCons (primToCons α) = α 2 := by simpa [consToPrim_def] using h2
    rw [h2']; exact hp
  have hcomp : HasFDerivAt (fun β ↦ hyqmomFlux (primToCons β))
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (hyqmomFluxJac (primToCons α) * hyqmomPrimToConsJac α))) α := by
    rw [← toContinuousLinearMap_toLin'_comp]
    exact (hasFDerivAt_hyqmomFlux hq0 hqp).comp α (hasFDerivAt_primToCons hρ hp)
  have hev : (fun β : Fin 5 → ℝ ↦ hyqmomFlux (primToCons β)) =ᶠ[𝓝 α]
      fun β ↦ ![primToCons β 1, primToCons β 2, primToCons β 3, primToCons β 4,
        hyqmomClosureM5Prim β] := by
    have hopen : IsOpen {β : Fin 5 → ℝ | β 0 ≠ 0 ∧ β 2 ≠ 0} :=
      (isOpen_ne.preimage (continuous_apply 0)).inter (isOpen_ne.preimage (continuous_apply 2))
    filter_upwards [hopen.mem_nhds ⟨hρ, hp⟩] with β hβ
    simp only [hyqmomFlux_def, hyqmomClosureM5Cons_primToCons hβ.1 hβ.2]
  have hprim : HasFDerivAt (fun β : Fin 5 → ℝ ↦
      ![primToCons β 1, primToCons β 2, primToCons β 3, primToCons β 4,
        hyqmomClosureM5Prim β])
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (hyqmomPrimToConsJac α * hyqmomPrimMatrix α))) α := by
    rw [hasFDerivAt_pi']; have hp_fderiv := hasFDerivAt_pi'.mp (hasFDerivAt_primToCons hρ hp)
    intro i; rw [clm_proj_toContinuousLinearMap_toLin']
    have hi : i = 4 ∨ ∃ k : Fin 4, i = k.castSucc := by
      rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
      · exact Or.inr ⟨3, rfl⟩
      · exact Or.inl rfl
    rcases hi with rfl | ⟨k, rfl⟩
    · exact hasFDerivAt_hyqmomClosureM5Prim hρ hp
    · convert hp_fderiv k.succ using 1
      · ext x; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> rfl
      · rw [clm_proj_toContinuousLinearMap_toLin']
        exact Finset.sum_congr rfl fun j _ ↦ by rw [primToConsJac_mul_primMatrix_castSucc hρ hp k j]
  exact (toContinuousLinearMap_toLin'_eq_iff _ _).mp
    ((hcomp.congr_of_eventuallyEq hev.symm).unique hprim)

end HyqmomFluidSystem

/-! ### 3. Concavity of `p`, `k` and Convexity of the Realizability Domain -/

section Convexity

/-- Pressure $p(\vec{q}) = q_2 - q_1^2 / q_0$ is concave on $\{q : q_0 > 0\}$. -/
theorem concaveOn_pressureOfCons :
    ConcaveOn ℝ {q : Fin 5 → ℝ | 0 < q 0} pressureOfCons := by
  have hconv : Convex ℝ {q : Fin 5 → ℝ | 0 < q 0} := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hy
    · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  simp only [pressureOfCons_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← sub_nonneg]
  have hab_pos : 0 < a * x 0 + b * y 0 := hconv hx hy ha hb hab
  have hdiff : a * x 2 + b * y 2 - (a * x 1 + b * y 1) ^ 2 / (a * x 0 + b * y 0) -
      (a * (x 2 - x 1 ^ 2 / x 0) + b * (y 2 - y 1 ^ 2 / y 0)) =
      a * b * (x 1 * y 0 - y 1 * x 0) ^ 2 / (x 0 * y 0 * (a * x 0 + b * y 0)) := by
    field_simp [hx.ne', hy.ne', hab_pos.ne']; nlinarith [sq_nonneg (a + b - 1), hab]
  rw [hdiff]; positivity

/-- Schur-complement convexity: `(v, H) ↦ v ⬝ᵥ H⁻¹ *ᵥ v` is convex on `{(v, H) | H.PosDef}`. -/
theorem convexOn_dotProduct_inv_mulVec (n : Type*) [Fintype n] [DecidableEq n] :
    ConvexOn ℝ {p : (n → ℝ) × Matrix n n ℝ | p.2.PosDef}
      (fun p ↦ p.1 ⬝ᵥ p.2⁻¹ *ᵥ p.1) := by
  have hconv : Convex ℝ {p : (n → ℝ) × Matrix n n ℝ | p.2.PosDef} := by
    rintro ⟨v₁, H₁⟩ hH₁ ⟨v₂, H₂⟩ hH₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hH₂
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simpa [show a = 1 by linarith] using hH₁
      · change (a • H₁ + b • H₂).PosDef; rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x hx ↦ ?_⟩
        · change H₁.PosDef at hH₁; change H₂.PosDef at hH₂
          rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_smul, star_trivial, star_trivial, hH₁.1, hH₂.1]
        · simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul]
          exact add_pos (mul_pos ha_pos (by simpa using hH₁.dotProduct_mulVec_pos hx))
            (mul_pos hb_pos (by simpa using hH₂.dotProduct_mulVec_pos hx))
  refine ⟨hconv, ?_⟩
  rintro ⟨v₁, H₁⟩ hH₁ ⟨v₂, H₂⟩ hH₂ a b ha hb hab
  have hH : (a • H₁ + b • H₂).PosDef := hconv hH₁ hH₂ ha hb hab
  set v := a • v₁ + b • v₂; set H := a • H₁ + b • H₂; set u := H⁻¹ *ᵥ v
  have hHu : H *ᵥ u = v := by
    simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]
  have hbound : ∀ (vi : n → ℝ) (Hi : Matrix n n ℝ), Hi.PosDef →
      2 * (vi ⬝ᵥ u) - u ⬝ᵥ (Hi *ᵥ u) ≤ vi ⬝ᵥ (Hi⁻¹ *ᵥ vi) := fun vi Hi hHi ↦ by
    set zi := u - Hi⁻¹ *ᵥ vi; have hnn := hHi.posSemidef.dotProduct_mulVec_nonneg zi
    have hHi_inv : Hi *ᵥ (Hi⁻¹ *ᵥ vi) = vi := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hHi.det_pos.ne')]
    have hsymm : (Hi⁻¹ *ᵥ vi) ⬝ᵥ (Hi *ᵥ u) = vi ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        show Hiᵀ = Hi from hHi.isHermitian.eq, hHi_inv]
    simp only [zi, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hHi_inv, hsymm,
      star_trivial] at hnn
    rw [dotProduct_comm u vi, dotProduct_comm (Hi⁻¹ *ᵥ vi) vi] at hnn; linarith
  have hcomb : 2 * (v ⬝ᵥ u) - u ⬝ᵥ (H *ᵥ u) =
      a * (2 * (v₁ ⬝ᵥ u) - u ⬝ᵥ (H₁ *ᵥ u)) + b * (2 * (v₂ ⬝ᵥ u) - u ⬝ᵥ (H₂ *ᵥ u)) := by
    simp only [v, H, Matrix.add_mulVec, Matrix.smul_mulVec, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have hlhs : v ⬝ᵥ (H⁻¹ *ᵥ v) = 2 * (v ⬝ᵥ u) - u ⬝ᵥ (H *ᵥ u) := by
    rw [hHu, dotProduct_comm u v]; change v ⬝ᵥ u = 2 * (v ⬝ᵥ u) - v ⬝ᵥ u; ring
  calc (a • v₁ + b • v₂) ⬝ᵥ ((a • H₁ + b • H₂)⁻¹ *ᵥ (a • v₁ + b • v₂))
      = 2 * (v ⬝ᵥ u) - u ⬝ᵥ (H *ᵥ u) := hlhs
    _ = a * (2 * (v₁ ⬝ᵥ u) - u ⬝ᵥ (H₁ *ᵥ u)) +
          b * (2 * (v₂ ⬝ᵥ u) - u ⬝ᵥ (H₂ *ᵥ u)) := hcomb
    _ ≤ a • (v₁ ⬝ᵥ (H₁⁻¹ *ᵥ v₁)) + b • (v₂ ⬝ᵥ (H₂⁻¹ *ᵥ v₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hbound v₁ H₁ hH₁) ha)
          (mul_le_mul_of_nonneg_left (hbound v₂ H₂ hH₂) hb)

private noncomputable def hankelTwoLin :
    (Fin 5 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ where
  toFun q := (![q 2, q 3], Matrix.of ![![q 0, q 1], ![q 1, q 2]])
  map_add' q₁ q₂ := by ext i <;> fin_cases i <;> simp
  map_smul' c q := by ext i <;> fin_cases i <;> simp

private lemma hankelTwoLin_apply (q : Fin 5 → ℝ) :
    hankelTwoLin q = (![q 2, q 3], Matrix.of ![![q 0, q 1], ![q 1, q 2]]) := rfl

private lemma hankelTwo_posDef {q : Fin 5 → ℝ} (hρ : 0 < q 0) (hp : 0 < pressureOfCons q) :
    (hankelTwoLin q).2.PosDef := by
  rw [pressureOfCons_apply] at hp; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hankelTwoLin_apply]
  · rw [hankelTwoLin_apply]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show x 0 * (q 0 * x 0 + q 1 * x 1) + x 1 * (q 1 * x 0 + q 2 * x 1) =
        q 0 * (x 0 + (q 1 / q 0) * x 1) ^ 2 + (q 2 - q 1 ^ 2 / q 0) * x 1 ^ 2 by
      field_simp [hρ.ne']; ring]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact mul_pos hρ (sq_pos_iff.mpr hx0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hρ.le (sq_nonneg _))
        (mul_pos hp (sq_pos_iff.mpr hx1))

private lemma kurtosisOfCons_eq_sub_hankelTwo {q : Fin 5 → ℝ} (hρ : 0 < q 0)
    (hp : 0 < pressureOfCons q) :
    kurtosisOfCons q = q 4 - (hankelTwoLin q).1 ⬝ᵥ (hankelTwoLin q).2⁻¹ *ᵥ (hankelTwoLin q).1 := by
  have hpd := hankelTwo_posDef hρ hp; rw [pressureOfCons_apply] at hp
  set d := q 0 * q 2 - q 1 ^ 2
  have hdet : d ≠ 0 := by
    rw [show d = q 0 * (q 2 - q 1 ^ 2 / q 0) by dsimp [d]; field_simp [hρ.ne']]
    exact mul_ne_zero hρ.ne' hp.ne'
  let w : Fin 2 → ℝ := ![(q 2 ^ 2 - q 1 * q 3) / d, (-q 1 * q 2 + q 0 * q 3) / d]
  have hHw : (hankelTwoLin q).2 *ᵥ w = (hankelTwoLin q).1 := by
    rw [hankelTwoLin_apply]; ext i
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
    · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, w]; field_simp [hdet]; ring
  have hinv_v : (hankelTwoLin q).2⁻¹ *ᵥ (hankelTwoLin q).1 = w := by
    rw [← hHw, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'), Matrix.one_mulVec]
  rw [hinv_v, kurtosisOfCons_apply, hankelTwoLin_apply,
    show q 1 ^ 2 - q 0 * q 2 = -d by dsimp [d]; ring]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w]
  field_simp [hdet]; ring

/-- Modified kurtosis $k(\vec{q})$ is concave on $\{q : q_0 > 0 \wedge p(\vec{q}) > 0\}$. -/
theorem concaveOn_kurtosisOfCons :
    ConcaveOn ℝ {q : Fin 5 → ℝ | 0 < q 0 ∧ 0 < pressureOfCons q} kurtosisOfCons := by
  have hconv_dom := concaveOn_pressureOfCons.convex_gt 0
  have hschur : ConvexOn ℝ {q : Fin 5 → ℝ | 0 < q 0 ∧ 0 < pressureOfCons q}
      (fun q ↦ (hankelTwoLin q).1 ⬝ᵥ (hankelTwoLin q).2⁻¹ *ᵥ (hankelTwoLin q).1) :=
    ((convexOn_dotProduct_inv_mulVec (Fin 2)).comp_linearMap hankelTwoLin).subset
      (fun q hq ↦ hankelTwo_posDef hq.1 hq.2) hconv_dom
  have hlin : ConcaveOn ℝ {q : Fin 5 → ℝ | 0 < q 0 ∧ 0 < pressureOfCons q}
      (fun q : Fin 5 → ℝ ↦ q 4) :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4).concaveOn hconv_dom
  refine (hlin.sub hschur).congr fun q hq ↦ (kurtosisOfCons_eq_sub_hankelTwo hq.1 hq.2).symm

/-- The conservative realizability set $\{q : \mathrm{IsRealizableCons}\,q\}$ is convex
(`equation_intro.tex:255`). -/
theorem convex_isRealizableCons : Convex ℝ {q : Fin 5 → ℝ | IsRealizableCons q} := by
  have hset : {q : Fin 5 → ℝ | IsRealizableCons q} =
      {q ∈ {q : Fin 5 → ℝ | 0 < q 0 ∧ 0 < pressureOfCons q} | 0 < kurtosisOfCons q} := by
    ext q; simp only [Set.mem_ofPred_eq, isRealizableCons_iff, densityOfCons_apply, and_assoc]
  rw [hset]; exact concaveOn_kurtosisOfCons.convex_gt 0

end Convexity

end Papers.arxiv_2111_03709

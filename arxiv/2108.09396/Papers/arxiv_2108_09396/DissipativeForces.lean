module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import Papers.arxiv_2108_09396.CellEnergies
public import Papers.arxiv_2108_09396.ElasticForces

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Viscoelastic Metric Rate and Dissipative Force Density (`arXiv:2108.09396`)

Formalization under standard Lean axioms of the surface metric rate tensor, viscous stress tensor,
local dissipation coercivity, and viscoelastic dissipative force density from Appendix B
(`forces.tex`) and `cell-energies.tex` of Andrew Kassen, Aaron Barrett, Varun Shankar, and
Aaron L. Fogelson, *Immersed boundary simulations of cell-cell interactions in whole blood*
(`arXiv:2108.09396`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_09396`:

- `metricRate`, `isSymm_metricRate`, `hasDerivAt_firstFundForm_add_smul`, `metricRate_const_vel`,
  `metricRate_rigidRotation`.
- `viscousStress`, `isSymm_viscousStress`, `dissipativeForceDensity`,
  `dissipativeForceDensity_eq_tensionForceDensity`, `dissipativeForceDensity_const_vel`,
  `dissipativeForceDensity_rigidRotation`.
- `trace_inv_mul_symm_sq_nonneg`, `trace_inv_mul_symm_sq_eq_zero_iff`,
  `trace_inv_mul_diag_stretch`, `dissipativePower_eq_eighth_trace_diag_stretch`,
  `hasDerivAt_dissipativePower`, `viscousStress_printed_vs_exact_mismatch`,
  `dissipativeForceDensity_planar_stretch`, `dissipativeForceDensity_planar_stretch_ne`.

## Source correspondence

- `forces.tex` and
  `cell-energies.tex`.

## Formalization Notes

* **Viscoelastic dissipative prefactor** (`forces.tex`): for
  `W_dissip = (ν / 2) * (dlam₁² / lam₁² + dlam₂² / lam₂²) = (ν / 8) * tr((g⁻¹ * gdot)²)`,
  differentiating with respect to `gdot` yields viscous stress
  `viscousStress (ν / 2) g gdot` (prefactor `ν / 2`), whereas `\label{eq:dissip-force}` uses
  prefactor `ν` (`viscousStress_printed_vs_exact_mismatch`,
  `dissipativeForceDensity_planar_stretch_ne`).
-/

@[expose] public section

open Function Matrix WithLp
open scoped Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_09396

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 5. Viscoelastic metric rate, dissipative force density, and Erratum 4 -/

section DissipativeForce

/-- Time rate of change of the induced metric tensor `gdot_{αβ} = ⟨∂_α U, ∂_β X⟩ + ⟨∂_α X, ∂_β U⟩`
along surface velocity `U` (`forces.tex`). -/
def metricRate (X U : ℝ² → ℝ³) (ξ : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    inner ℝ (ParametricSurface.paramTangent U ξ α) (ParametricSurface.paramTangent X ξ β) +
      inner ℝ (ParametricSurface.paramTangent X ξ α) (ParametricSurface.paramTangent U ξ β)

/-- Defining formula for `metricRate`. -/
theorem metricRate_def (X U : ℝ² → ℝ³) (ξ : ℝ²) :
    metricRate X U ξ = Matrix.of fun α β ↦
      inner ℝ (ParametricSurface.paramTangent U ξ α) (ParametricSurface.paramTangent X ξ β) +
        inner ℝ (ParametricSurface.paramTangent X ξ α) (ParametricSurface.paramTangent U ξ β) :=
  rfl

@[simp]
theorem metricRate_apply (X U : ℝ² → ℝ³) (ξ : ℝ²) (α β : Fin 2) :
    metricRate X U ξ α β =
      inner ℝ (ParametricSurface.paramTangent U ξ α) (ParametricSurface.paramTangent X ξ β) +
        inner ℝ (ParametricSurface.paramTangent X ξ α) (ParametricSurface.paramTangent U ξ β) :=
  rfl

/-- `metricRate X U ξ` is a symmetric `2 × 2` matrix. -/
theorem isSymm_metricRate (X U : ℝ² → ℝ³) (ξ : ℝ²) : (metricRate X U ξ).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, metricRate_apply]
  rw [real_inner_comm (ParametricSurface.paramTangent X ξ β),
    real_inner_comm (ParametricSurface.paramTangent U ξ β), add_comm]

/-- **Time derivative of the first fundamental form.** Differentiating
`t ↦ ParametricSurface.firstFundForm (fun p ↦ X p + t • U p) ξ α β` at `t = 0` gives
`metricRate X U ξ α β`. -/
theorem hasDerivAt_firstFundForm_add_smul {X U : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : DifferentiableAt ℝ X ξ) (hU : DifferentiableAt ℝ U ξ) (α β : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ ParametricSurface.firstFundForm (fun p ↦ X p + t • U p) ξ α β)
      (metricRate X U ξ α β) 0 := by
  have htan : ∀ t : ℝ, ∀ i : Fin 2,
      ParametricSurface.paramTangent (fun p ↦ X p + t • U p) ξ i =
        ParametricSurface.paramTangent X ξ i + t • ParametricSurface.paramTangent U ξ i := by
    intro t i
    have hd : HasFDerivAt (fun p ↦ X p + t • U p) (fderiv ℝ X ξ + t • fderiv ℝ U ξ) ξ :=
      hX.hasFDerivAt.add (hU.hasFDerivAt.const_smul t)
    rw [ParametricSurface.paramTangent_def, hd.fderiv, add_apply, smul_apply,
      ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def]
  have hfun : (fun t : ℝ ↦ ParametricSurface.firstFundForm (fun p ↦ X p + t • U p) ξ α β) =
      fun t : ℝ ↦
        inner ℝ (ParametricSurface.paramTangent X ξ α) (ParametricSurface.paramTangent X ξ β) +
          t * metricRate X U ξ α β +
          t ^ 2 *
            inner ℝ (ParametricSurface.paramTangent U ξ α)
              (ParametricSurface.paramTangent U ξ β) := by
    funext t
    rw [ParametricSurface.firstFundForm_apply, htan t α, htan t β, inner_add_left,
      inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, metricRate_apply]
    ring
  rw [hfun]
  let c0 := inner ℝ (ParametricSurface.paramTangent X ξ α) (ParametricSurface.paramTangent X ξ β)
  let c2 := inner ℝ (ParametricSurface.paramTangent U ξ α) (ParametricSurface.paramTangent U ξ β)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ c0 + t * metricRate X U ξ α β)
      (metricRate X U ξ α β) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (metricRate X U ξ α β)).const_add c0
  have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c2
  exact (hd_lin.add hd_sq).congr_deriv (add_zero _)

/-- Rigid translations `U = fun _ ↦ c` induce zero metric rate. -/
@[simp]
theorem metricRate_const_vel (X : ℝ² → ℝ³) (c : ℝ³) (ξ : ℝ²) :
    metricRate X (fun _ ↦ c) ξ = 0 := by
  ext α β
  simp [metricRate_apply, ParametricSurface.paramTangent_def]

private def crossLeftCLM (axis : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ toLp 2 (crossProduct (ofLp axis) (ofLp v))
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp [cross_apply] <;> ring
      map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp [cross_apply] }

/-- Infinitesimal rigid rotations `U p = axis × X p` preserve lengths and angles, inducing zero
metric rate on any differentiable surface `X`. -/
theorem metricRate_rigidRotation {X : ℝ² → ℝ³} {ξ : ℝ²} (hX : DifferentiableAt ℝ X ξ)
    (axis : ℝ³) :
    metricRate X (fun p ↦ toLp 2 (crossProduct (ofLp axis) (ofLp (X p)))) ξ = 0 := by
  have htan : ∀ α : Fin 2,
      ParametricSurface.paramTangent
          (fun p ↦ toLp 2 (crossProduct (ofLp axis) (ofLp (X p)))) ξ α =
        crossLeftCLM axis (ParametricSurface.paramTangent X ξ α) := by
    intro α
    have hcomp : (fun p ↦ toLp 2 (crossProduct (ofLp axis) (ofLp (X p)))) =
        (crossLeftCLM axis) ∘ X := rfl
    rw [ParametricSurface.paramTangent_def, hcomp,
      ((crossLeftCLM axis).hasFDerivAt.comp ξ hX.hasFDerivAt).fderiv]
    rfl
  have happly : ∀ v : ℝ³,
      crossLeftCLM axis v = toLp 2 (crossProduct (ofLp axis) (ofLp v)) := fun _ ↦ rfl
  ext α β
  rw [metricRate_apply, htan α, htan β, happly, happly]
  simp only [Matrix.zero_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Viscous stress tensor `ν • (g⁻¹ * gdot * g⁻¹)` used in `forces.tex`. -/
def viscousStress (ν : ℝ) (g gdot : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ν • (g⁻¹ * gdot * g⁻¹)

/-- Defining formula for `viscousStress`. -/
theorem viscousStress_def (ν : ℝ) (g gdot : Matrix (Fin 2) (Fin 2) ℝ) :
    viscousStress ν g gdot = ν • (g⁻¹ * gdot * g⁻¹) := rfl

/-- Symmetry of `viscousStress` when `g` and `gdot` are symmetric. -/
theorem isSymm_viscousStress (ν : ℝ) {g gdot : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : g.IsSymm) (hgdot : gdot.IsSymm) :
    (viscousStress ν g gdot).IsSymm := by
  rw [viscousStress_def]
  refine Matrix.IsSymm.smul ?_ ν
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hg.inv.eq, hgdot.eq,
    Matrix.mul_assoc]

/-- Viscoelastic dissipative force density
`(√(det g))⁻¹ • ∑ α, ∂_α(√(det g) • ∑ β, (viscousStress ν g gdot) α β • ∂_β X)`
from `forces.tex`. -/
def dissipativeForceDensity (ν : ℝ) (X U : ℝ² → ℝ³) (ξ : ℝ²) : ℝ³ :=
  (Real.sqrt (ParametricSurface.firstFundForm X ξ).det)⁻¹ •
    ∑ α : Fin 2, fderiv ℝ (fun p ↦ Real.sqrt (ParametricSurface.firstFundForm X p).det •
      ∑ β : Fin 2,
        viscousStress ν (ParametricSurface.firstFundForm X p) (metricRate X U p) α β •
          ParametricSurface.paramTangent X p β) ξ (EuclideanSpace.single α 1)

/-- Defining formula for `dissipativeForceDensity`. -/
theorem dissipativeForceDensity_def (ν : ℝ) (X U : ℝ² → ℝ³) (ξ : ℝ²) :
    dissipativeForceDensity ν X U ξ =
      (Real.sqrt (ParametricSurface.firstFundForm X ξ).det)⁻¹ •
        ∑ α : Fin 2, fderiv ℝ (fun p ↦ Real.sqrt (ParametricSurface.firstFundForm X p).det •
          ∑ β : Fin 2,
            viscousStress ν (ParametricSurface.firstFundForm X p) (metricRate X U p) α β •
              ParametricSurface.paramTangent X p β) ξ (EuclideanSpace.single α 1) := rfl

/-- `dissipativeForceDensity` equals `tensionForceDensity` evaluated with `Xhat = X` and the
viscous stress field. -/
theorem dissipativeForceDensity_eq_tensionForceDensity (ν : ℝ) (X U : ℝ² → ℝ³) (ξ : ℝ²) :
    dissipativeForceDensity ν X U ξ =
      tensionForceDensity X X
        (fun p ↦ viscousStress ν (ParametricSurface.firstFundForm X p) (metricRate X U p)) ξ :=
  rfl

/-- Constant velocity fields produce zero dissipative force density. -/
@[simp]
theorem dissipativeForceDensity_const_vel (ν : ℝ) (X : ℝ² → ℝ³) (c : ℝ³) (ξ : ℝ²) :
    dissipativeForceDensity ν X (fun _ ↦ c) ξ = 0 := by
  simp [dissipativeForceDensity_def, viscousStress_def]

/-- Infinitesimal rigid rotations produce zero dissipative force density on any differentiable
surface `X`. -/
theorem dissipativeForceDensity_rigidRotation {X : ℝ² → ℝ³} (hX : Differentiable ℝ X)
    (ν : ℝ) (axis : ℝ³) (ξ : ℝ²) :
    dissipativeForceDensity ν X (fun p ↦ toLp 2 (crossProduct (ofLp axis) (ofLp (X p)))) ξ = 0 := by
  have hs : (fun p ↦ viscousStress ν (ParametricSurface.firstFundForm X p)
      (metricRate X (fun q ↦ toLp 2 (crossProduct (ofLp axis) (ofLp (X q)))) p)) = 0 := by
    funext p
    rw [metricRate_rigidRotation (hX p) axis, viscousStress_def, Matrix.mul_zero, Matrix.zero_mul,
      smul_zero]
    rfl
  rw [dissipativeForceDensity_eq_tensionForceDensity, hs, tensionForceDensity_zero_stress]

private lemma trace_inv_mul_symm_sq_eq_sum {g gdot : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : g.PosDef) (hgdot : gdot.IsSymm) :
    let hP := hg.inv.isHermitian
    let U : Matrix (Fin 2) (Fin 2) ℝ := hP.eigenvectorUnitary
    let B := star U * gdot * U
    (g⁻¹ * gdot * g⁻¹ * gdot).trace =
      ∑ i : Fin 2, ∑ j : Fin 2, hP.eigenvalues i * hP.eigenvalues j * (B i j) ^ 2 := by
  intro hP U B
  have hspec : g⁻¹ = U * Matrix.diagonal hP.eigenvalues * star U := by
    have hsp := hP.spectral_theorem
    change g⁻¹ =
        (hP.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.diagonal (RCLike.ofReal ∘ hP.eigenvalues) *
          star (hP.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) at hsp
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def, U] using hsp
  have hBsymm : B.IsSymm := by
    rw [Matrix.IsSymm]
    change (star U * gdot * U)ᵀ = star U * gdot * U
    have hstarU : star U = Uᵀ := rfl
    have hUT : Uᵀᵀ = U := Matrix.transpose_transpose U
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hgdot.eq, hstarU, hUT, Matrix.mul_assoc]
  have htr : (g⁻¹ * gdot * g⁻¹ * gdot).trace =
      (Matrix.diagonal hP.eigenvalues * B * Matrix.diagonal hP.eigenvalues * B).trace := by
    conv_lhs => rw [hspec]
    calc
      (U * Matrix.diagonal hP.eigenvalues * star U * gdot *
          (U * Matrix.diagonal hP.eigenvalues * star U) * gdot).trace
        = (U * (Matrix.diagonal hP.eigenvalues * (star U * gdot * U) *
            Matrix.diagonal hP.eigenvalues * star U * gdot)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal hP.eigenvalues * B * Matrix.diagonal hP.eigenvalues * star U * gdot) *
            U).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal hP.eigenvalues * B * Matrix.diagonal hP.eigenvalues * B).trace := by
            simp only [B, Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ x : Fin 2, (∑ x₁ : Fin 2, (∑ x₂ : Fin 2,
        (if i = x₂ then hP.eigenvalues i else 0) * B x₂ x₁) *
        (if x₁ = x then hP.eigenvalues x₁ else 0)) * B x i
      = ∑ x : Fin 2, (hP.eigenvalues i * B i x * hP.eigenvalues x) * B x i := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    _ = ∑ j : Fin 2, hP.eigenvalues i * hP.eigenvalues j * (B i j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hBsymm.apply j i]
          ring

/-- **Nonnegativity of local viscous dissipation.** For positive definite `g` and symmetric
`gdot`, `0 ≤ tr(g⁻¹ * gdot * g⁻¹ * gdot)`. -/
theorem trace_inv_mul_symm_sq_nonneg {g gdot : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : g.PosDef) (hgdot : gdot.IsSymm) :
    0 ≤ (g⁻¹ * gdot * g⁻¹ * gdot).trace := by
  rw [trace_inv_mul_symm_sq_eq_sum hg hgdot]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hi : 0 < hg.inv.isHermitian.eigenvalues i := hg.inv.eigenvalues_pos i
  have hj : 0 < hg.inv.isHermitian.eigenvalues j := hg.inv.eigenvalues_pos j
  positivity

/-- **Strict positivity characterization of viscous dissipation.** For positive definite `g` and
symmetric `gdot`, `tr(g⁻¹ * gdot * g⁻¹ * gdot) = 0 ↔ gdot = 0`. -/
theorem trace_inv_mul_symm_sq_eq_zero_iff {g gdot : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : g.PosDef) (hgdot : gdot.IsSymm) :
    (g⁻¹ * gdot * g⁻¹ * gdot).trace = 0 ↔ gdot = 0 := by
  refine ⟨fun htr ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [trace_inv_mul_symm_sq_eq_sum hg hgdot] at htr
  let hP := hg.inv.isHermitian
  let U : Matrix (Fin 2) (Fin 2) ℝ := hP.eigenvectorUnitary
  let B := star U * gdot * U
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      0 ≤ ∑ j : Fin 2, hP.eigenvalues i * hP.eigenvalues j * (B i j) ^ 2 := fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ by
      have hi := (hg.inv.eigenvalues_pos i).le
      have hj := (hg.inv.eigenvalues_pos j).le
      positivity
  have hB : B = 0 := by
    ext i j
    have hi_sum : ∑ j' : Fin 2, hP.eigenvalues i * hP.eigenvalues j' * (B i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htr i (Finset.mem_univ i)
    have hj_term : hP.eigenvalues i * hP.eigenvalues j * (B i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ by
        have hi := (hg.inv.eigenvalues_pos i).le
        have hj' := (hg.inv.eigenvalues_pos j').le
        positivity).mp hi_sum j (Finset.mem_univ j)
    have hi_pos : hP.eigenvalues i ≠ 0 := (hg.inv.eigenvalues_pos i).ne'
    have hj_pos : hP.eigenvalues j ≠ 0 := (hg.inv.eigenvalues_pos j).ne'
    have hsq : (B i j) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hj_term with h1 | h2
      · exfalso; exact (mul_ne_zero hi_pos hj_pos) h1
      · exact h2
    exact sq_eq_zero_iff.mp hsq
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
  calc
    gdot = (U * star U) * gdot * (U * star U) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = U * B * star U := by simp only [B, Matrix.mul_assoc]
    _ = 0 := by rw [hB, Matrix.mul_zero, Matrix.zero_mul]

/-- Principal-stretch trace formula for `tr((g⁻¹ * gdot)²)`. -/
theorem trace_inv_mul_diag_stretch {lam₁ lam₂ : ℝ} (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0)
    (dlam₁ dlam₂ : ℝ) :
    let g := Matrix.diagonal ![lam₁ ^ 2, lam₂ ^ 2]
    let gdot := Matrix.diagonal ![2 * lam₁ * dlam₁, 2 * lam₂ * dlam₂]
    (g⁻¹ * gdot * g⁻¹ * gdot).trace = 4 * (dlam₁ ^ 2 / lam₁ ^ 2 + dlam₂ ^ 2 / lam₂ ^ 2) := by
  intro g gdot
  have hginv : g⁻¹ = Matrix.diagonal ![(lam₁ ^ 2)⁻¹, (lam₂ ^ 2)⁻¹] :=
    Matrix.inv_eq_right_inv (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g, h₁, h₂])
  rw [hginv]
  simp only [gdot, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [h₁, h₂]
  ring

/-- Identification of the dissipative power density `W_dissip` with `(ν / 8) * tr((g⁻¹ * gdot)²)`
along principal stretches. -/
theorem dissipativePower_eq_eighth_trace_diag_stretch (ν : ℝ) {lam₁ lam₂ : ℝ}
    (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0) (dlam₁ dlam₂ : ℝ) :
    let g := Matrix.diagonal ![lam₁ ^ 2, lam₂ ^ 2]
    let gdot := Matrix.diagonal ![2 * lam₁ * dlam₁, 2 * lam₂ * dlam₂]
    (ν / 8) * (g⁻¹ * gdot * g⁻¹ * gdot).trace = dissipativePower ν lam₁ lam₂ dlam₁ dlam₂ := by
  intro g gdot
  rw [trace_inv_mul_diag_stretch h₁ h₂ dlam₁ dlam₂, dissipativePower_def]
  ring

/-- **Variational derivation of the viscous stress tensor (Erratum 4).** Differentiating
`(ν / 8) * tr(g⁻¹ * (gdot + t • δgdot) * g⁻¹ * (gdot + t • δgdot))` at `t = 0` yields
`(ν / 4) * tr(g⁻¹ * gdot * g⁻¹ * δgdot) = (1 / 2) * tr(viscousStress (ν / 2) g gdot * δgdot)`,
with prefactor `ν / 2` rather than `ν`. -/
theorem hasDerivAt_dissipativePower (ν : ℝ) (g gdot δgdot : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (ν / 8) * (g⁻¹ * (gdot + t • δgdot) * g⁻¹ * (gdot + t • δgdot)).trace)
      ((1 / 2 : ℝ) * (viscousStress (ν / 2) g gdot * δgdot).trace) 0 := by
  have htr_comm : (g⁻¹ * δgdot * g⁻¹ * gdot).trace = (g⁻¹ * gdot * g⁻¹ * δgdot).trace := by
    calc
      (g⁻¹ * δgdot * g⁻¹ * gdot).trace
        = ((g⁻¹ * δgdot) * (g⁻¹ * gdot)).trace := by simp only [Matrix.mul_assoc]
      _ = ((g⁻¹ * gdot) * (g⁻¹ * δgdot)).trace := Matrix.trace_mul_comm _ _
      _ = (g⁻¹ * gdot * g⁻¹ * δgdot).trace := by simp only [Matrix.mul_assoc]
  have hfun : (fun t : ℝ ↦
      (ν / 8) * (g⁻¹ * (gdot + t • δgdot) * g⁻¹ * (gdot + t • δgdot)).trace) =
      fun t : ℝ ↦
        (ν / 8) * (g⁻¹ * gdot * g⁻¹ * gdot).trace +
          t * ((ν / 4) * (g⁻¹ * gdot * g⁻¹ * δgdot).trace) +
          t ^ 2 * ((ν / 8) * (g⁻¹ * δgdot * g⁻¹ * δgdot).trace) := by
    funext t
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, htr_comm]
    ring
  have hderiv_val : (ν / 4) * (g⁻¹ * gdot * g⁻¹ * δgdot).trace =
      (1 / 2 : ℝ) * (viscousStress (ν / 2) g gdot * δgdot).trace := by
    rw [viscousStress_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hfun]
  let c0 := (ν / 8) * (g⁻¹ * gdot * g⁻¹ * gdot).trace
  let c1 := (ν / 4) * (g⁻¹ * gdot * g⁻¹ * δgdot).trace
  let c2 := (ν / 8) * (g⁻¹ * δgdot * g⁻¹ * δgdot).trace
  have hd_lin : HasDerivAt (fun t : ℝ ↦ c0 + t * c1) c1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c1).const_add c0
  have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c2
  exact (hd_lin.add hd_sq).congr_deriv (by rw [add_zero]; exact hderiv_val)

/-- **Erratum 4 local dissipation mismatch.** For `ν ≠ 0`, `g.PosDef`, `gdot.IsSymm`, and
`gdot ≠ 0`, the printed viscous stress `viscousStress ν g gdot` gives twice the dissipation rate
of the variational viscous stress `viscousStress (ν / 2) g gdot`. -/
theorem viscousStress_printed_vs_exact_mismatch {ν : ℝ} (hν : ν ≠ 0)
    {g gdot : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.PosDef) (hgdot : gdot.IsSymm)
    (hgdot0 : gdot ≠ 0) :
    (viscousStress ν g gdot * gdot).trace =
        2 * (viscousStress (ν / 2) g gdot * gdot).trace ∧
      (viscousStress ν g gdot * gdot).trace ≠
        (viscousStress (ν / 2) g gdot * gdot).trace := by
  have hdouble : (viscousStress ν g gdot * gdot).trace =
      2 * (viscousStress (ν / 2) g gdot * gdot).trace := by
    simp only [viscousStress_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  refine ⟨hdouble, fun heq ↦ ?_⟩
  have hzero : (viscousStress (ν / 2) g gdot * gdot).trace = 0 := by linarith
  rw [viscousStress_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_eq_zero] at hzero
  rcases hzero with hnu | htr
  · exact hν (by linarith)
  · exact hgdot0 ((trace_inv_mul_symm_sq_eq_zero_iff hg hgdot).mp htr)

private lemma paramTangent_planar {p : ℝ²} (i : Fin 2) :
    ParametricSurface.paramTangent (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p i =
      if i = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  have hfun : (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) = fun q ↦ P0 q • e0 + P1 q • e1 := by
    funext q; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  have hd := (P0.hasFDerivAt (x := p)).smul_const e0 |>.fun_add
    ((P1.hasFDerivAt (x := p)).smul_const e1)
  rw [ParametricSurface.paramTangent_def, hfun, hd.fderiv]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, P1, e0, e1]

/-- Explicit planar quadratic-stretch witness for `dissipativeForceDensity`: on the flat plane
`X(p) = (p₀, p₁, 0)` with velocity `U(p) = (p₀², 0, 0)`, `dissipativeForceDensity ν X U ξ`
evaluates to `(4 * ν) • e₀`. -/
theorem dissipativeForceDensity_planar_stretch (ν : ℝ) (ξ : ℝ²) :
    dissipativeForceDensity ν
        (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0])
        (fun p : ℝ² ↦ toLp 2 ![p 0 ^ 2, 0, 0]) ξ =
      (4 * ν) • EuclideanSpace.single (0 : Fin 3) 1 := by
  let X : ℝ² → ℝ³ := fun p ↦ toLp 2 ![p 0, p 1, 0]
  let U : ℝ² → ℝ³ := fun p ↦ toLp 2 ![p 0 ^ 2, 0, 0]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  have hI : ∀ p : ℝ², ParametricSurface.firstFundForm X p = 1 := fun p ↦ by
    ext i j
    rw [ParametricSurface.firstFundForm_apply, paramTangent_planar i, paramTangent_planar j]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_left]
  have hU_tan : ∀ p : ℝ², ∀ i : Fin 2,
      ParametricSurface.paramTangent U p i =
        if i = 0 then (2 * p 0) • e0 else 0 := fun p i ↦ by
    have hfun : U = fun q ↦ (P0 q * P0 q) • e0 := by
      funext q; ext k; fin_cases k <;> simp [U, P0, e0, sq]
    have hd : HasFDerivAt (fun q ↦ (P0 q * P0 q) • e0) (((2 * p 0) • P0).smulRight e0) p := by
      have hmul := (P0.hasFDerivAt (x := p)).mul (P0.hasFDerivAt (x := p))
      refine (hmul.smul_const e0).congr_fderiv ?_
      ext k; simp only [ContinuousLinearMap.smulRight_apply, smul_apply, add_apply,
        smul_eq_mul, P0, PiLp.proj_apply]; ring
    rw [ParametricSurface.paramTangent_def, hfun, hd.fderiv]
    fin_cases i <;> simp [P0, e0]
  have hrate : ∀ p : ℝ², ∀ α β : Fin 2,
      metricRate X U p α β = if α = 0 ∧ β = 0 then 4 * p 0 else 0 := fun p α β ↦ by
    rw [metricRate_apply, hU_tan, hU_tan, paramTangent_planar, paramTangent_planar]
    fin_cases α <;> fin_cases β <;>
      simp [e0, real_inner_smul_left, EuclideanSpace.inner_single_left]; ring
  rw [dissipativeForceDensity_def, hI ξ, Matrix.det_one, Real.sqrt_one, inv_one, one_smul,
    Fin.sum_univ_two]
  have h0 : (fun p : ℝ² ↦ Real.sqrt (ParametricSurface.firstFundForm X p).det •
      ∑ β : Fin 2, viscousStress ν (ParametricSurface.firstFundForm X p)
        (metricRate X U p) 0 β • ParametricSurface.paramTangent X p β) =
      fun p : ℝ² ↦ (4 * ν * P0 p) • e0 := by
    funext p
    rw [hI p, Matrix.det_one, Real.sqrt_one, one_smul, Fin.sum_univ_two, viscousStress_def,
      inv_one, Matrix.one_mul, Matrix.mul_one, paramTangent_planar 0]
    simp only [Matrix.smul_apply, hrate, smul_eq_mul, Fin.isValue, true_and, ↓reduceIte,
      one_ne_zero, mul_zero, zero_smul, add_zero]
    congr 1
    simp [P0]
    ring
  have h1 : (fun p : ℝ² ↦ Real.sqrt (ParametricSurface.firstFundForm X p).det •
      ∑ β : Fin 2, viscousStress ν (ParametricSurface.firstFundForm X p)
        (metricRate X U p) 1 β • ParametricSurface.paramTangent X p β) =
      fun _ : ℝ² ↦ (0 : ℝ³) := by
    funext p
    rw [hI p, Matrix.det_one, Real.sqrt_one, one_smul, Fin.sum_univ_two, viscousStress_def,
      inv_one, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.smul_apply, hrate, smul_eq_mul, Fin.isValue, one_ne_zero, false_and,
      ↓reduceIte, mul_zero, zero_smul, add_zero]
  have hd0 : fderiv ℝ (fun p : ℝ² ↦ (4 * ν * P0 p) • e0) ξ (EuclideanSpace.single 0 1) =
      (4 * ν) • e0 := by
    have hd := (P0.hasFDerivAt (x := ξ)).const_mul (4 * ν) |>.smul_const e0
    rw [hd.fderiv]
    simp [P0, e0]
  rw [h0, h1, fderiv_const_apply, zero_apply, add_zero, hd0]

/-- **Erratum 4 force-operator mismatch.** On the planar quadratic-stretch velocity field
`U(p) = (p₀², 0, 0)`, the printed dissipative force (`ν`) and exact variational dissipative force
(`ν / 2`) differ whenever `ν ≠ 0`. -/
theorem dissipativeForceDensity_planar_stretch_ne {ν : ℝ} (hν : ν ≠ 0) (ξ : ℝ²) :
    dissipativeForceDensity ν
        (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0])
        (fun p : ℝ² ↦ toLp 2 ![p 0 ^ 2, 0, 0]) ξ ≠
      dissipativeForceDensity (ν / 2)
        (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, 0])
        (fun p : ℝ² ↦ toLp 2 ![p 0 ^ 2, 0, 0]) ξ := by
  rw [dissipativeForceDensity_planar_stretch ν ξ,
    dissipativeForceDensity_planar_stretch (ν / 2) ξ]
  intro heq
  have h0 := congrArg (fun x : ℝ³ ↦ x 0) heq
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    mul_one] at h0
  have hnu : ν = ν / 2 := by
    calc
      ν = (4 * ν) / 4 := by ring
      _ = (4 * (ν / 2)) / 4 := by rw [h0]
      _ = ν / 2 := by ring
  exact hν (by linarith)

end DissipativeForce

end Papers.arxiv_2108_09396

end

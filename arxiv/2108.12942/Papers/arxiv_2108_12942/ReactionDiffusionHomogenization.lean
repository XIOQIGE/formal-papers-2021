module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wing Tat Leung, Guang Lin, Zecheng Zhang,
   "NH-PINN: Neural homogenization based physics-informed neural network for multiscale
   problems", arXiv:2108.12942, https://arxiv.org/abs/2108.12942. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wing Tat Leung, Guang Lin, and Zecheng Zhang,
"NH-PINN: Neural homogenization based physics-informed neural network for multiscale problems"
("Neural homogenization and the physics-informed neural network for the multiscale problems"),
arXiv:2108.12942 (v1), https://arxiv.org/abs/2108.12942.
Original paper copyright (c) 2021 Wing Tat Leung, Guang Lin, and Zecheng Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
formulations, derivations, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12942.EllipticHomogenization

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Relative Error Metrics, 2D Elliptic Benchmark, and Diffusion–Reaction Homogenization

Formalization under standard Lean axioms of Sections 5.1, 5.2, 5.4, and Appendix A of Wing Tat
Leung, Guang Lin, and Zecheng Zhang, *NH-PINN: Neural homogenization based physics-informed neural
network for multiscale problems* (`arXiv:2108.12942v1`):

1. **Section 5.1 relative error metrics**: `relL2Error`, the four
   NH-PINN error indicators `nhpinnErrorE1`, `nhpinnErrorE2`, `nhpinnErrorE3`, `nhpinnErrorE4`,
   and the exact error composition inequality `nhpinnErrorE1_le`.
2. **Section 5.2 2D elliptic benchmark**: smooth `ℤ²`-periodic
   permeability `sec52Perm2D y = (2 + sin(2π y₀) cos(2π y₁)) I₂`, forcing
   `sec52Force2D x = sin(x₀) + cos(x₁)`, uniform ellipticity (`λ = 1, Λ = 3`), and weak
   Dirichlet solvability `existsUnique_isWeakSolutionDirichlet_sec52`.
3. **Appendix A & Section 5.4
   diffusion–reaction homogenization**: two-scale expansion of
   `∂_t u_ε - D Δ u_ε + ε⁻¹ r(x / ε) u_ε = f`, fast-variable independence at `O(ε⁻²)`, periodic
   zero-mean cell problem `-D Δ_y N(y) = -r(y)` (`IsReactionCellCorrector`), Fredholm solvability
   `∫_Y r(y) dy = 0`, uniqueness of `N`, `O(ε⁻¹)` cancellation, `O(ε⁰)` unit-cell averaging
   yielding `∂_t u₀ - D Δ_x u₀ + r* u₀ = f` with
   `r* = ∫_Y r(y) N(y) dy = -D ∫_Y |∇_y N(y)|² dy`,
   and the exact Section 5.4 benchmark `r(y) = cos y`, `N(y) = -(1 / D) cos y`, `r* = -1 / (2 D)`.

## Main declarations

* `relL2Error`, `relL2Error_nonneg`, `relL2Error_eq_zero_iff`, `relL2Error_le_add_mul`,
  `nhpinnErrorE1`, `nhpinnErrorE2`, `nhpinnErrorE3`, `nhpinnErrorE4`, `nhpinnErrorE1_le`.
* `sec52Perm2D`, `sec52Force2D`, `contDiff_sec52Perm2D`, `contDiff_sec52Force2D`,
  `isUnitPeriodic_sec52Perm2D`, `isSymm_sec52Perm2D`, `uniformlyEllipticOn_sec52Perm2D`,
  `existsUnique_isWeakSolutionDirichlet_sec52`.
* `laplacian`, `diffReactionOp`, `rdTwoScaleOp0`, `rdTwoScaleOp1`, `rdTwoScaleOp2`,
  `diffReactionOp_twoScaleAnsatz`, `eq_const_of_laplacian_eq_zero`, `IsReactionCellCorrector`,
  `integral_unitCube_eq_zero_of_isReactionCellCorrector`, `IsReactionCellCorrector.unique`,
  `rdTwoScaleOp1_corrector_eq_zero`, `homogReactionCoeff`,
  `homogReactionCoeff_eq_neg_energy`, `integral_unitCube_rdTwoScaleOrderZero_eq_zero_iff`.
* `sec54ReactionCoeff`, `integral_sec54ReactionCoeff_eq_zero`, `sec54CellCorrector`,
  `hasDerivAt_sec54CellCorrector`, `cellODE_sec54CellCorrector`,
  `integral_sec54CellCorrector_eq_zero`, `sec54HomogReactionCoeff`,
  `sec54HomogReactionCoeff_eq`, `sec54HomogReactionCoeff_two`.

## Source correspondence

* Section 5.1 (`\label{numerical_notations}`, lines 477–490): `relL2Error`, `nhpinnErrorE1`,
  `nhpinnErrorE2`, `nhpinnErrorE3`, `nhpinnErrorE4`, `nhpinnErrorE1_le`.
* Section 5.2 (`\label{numerical_eqn_2d}`, lines 495–508): `sec52Perm2D`, `sec52Force2D`,
  `uniformlyEllipticOn_sec52Perm2D`, `existsUnique_isWeakSolutionDirichlet_sec52`.
* Section 5.4 (`\label{numerical_dr_sec}`, lines 722–743) & Appendix A (`\label{app_sec}`, lines
  891–931): `diffReactionOp`, `diffReactionOp_twoScaleAnsatz`,
  `IsReactionCellCorrector`, `integral_unitCube_eq_zero_of_isReactionCellCorrector`,
  `homogReactionCoeff`, `integral_unitCube_rdTwoScaleOrderZero_eq_zero_iff`,
  `sec54CellCorrector`, `sec54HomogReactionCoeff_eq`.

## Formalization Notes

None. (Minor notation slips in Appendix A, lines 905 and 921, are formalized in standard form.)
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2108_12942

open MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-! ### 1. Section 5.1 Relative Error Metrics and Decomposition Bound -/

section RelativeErrors

/-- Relative error `‖u - v‖ / ‖v‖` in any seminormed additive group. When `‖v‖ = 0`, real
division by `0` totalizes this value to `0`. -/
def relL2Error {E : Type*} [SeminormedAddCommGroup E] (u v : E) : ℝ := ‖u - v‖ / ‖v‖

theorem relL2Error_def {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    relL2Error u v = ‖u - v‖ / ‖v‖ := by rfl

/-- Relative error is always nonnegative. -/
theorem relL2Error_nonneg {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    0 ≤ relL2Error u v :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- In a normed space with `‖v‖ ≠ 0`, `relL2Error u v = 0` if and only if `u = v`. -/
theorem relL2Error_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {u v : E} (hv : ‖v‖ ≠ 0) :
    relL2Error u v = 0 ↔ u = v := by
  rw [relL2Error_def, div_eq_zero_iff, or_iff_left hv, norm_eq_zero, sub_eq_zero]

/-- Triangle-composition inequality for relative errors: when `‖u_ref‖ ≠ 0` and `‖w‖ ≠ 0`,
`relL2Error p u_ref ≤ relL2Error w u_ref + (1 + relL2Error w u_ref) * relL2Error p w`. -/
theorem relL2Error_le_add_mul {E : Type*} [SeminormedAddCommGroup E] {p w u_ref : E}
    (hu : ‖u_ref‖ ≠ 0) (hw : ‖w‖ ≠ 0) :
    relL2Error p u_ref ≤ relL2Error w u_ref + (1 + relL2Error w u_ref) * relL2Error p w := by
  have hu_pos : 0 < ‖u_ref‖ := lt_of_le_of_ne (norm_nonneg _) hu.symm
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) hw.symm
  have hw_le : ‖w‖ ≤ ‖u_ref‖ + ‖w - u_ref‖ := by
    calc ‖w‖ = ‖u_ref + (w - u_ref)‖ := by rw [add_sub_cancel]
      _ ≤ ‖u_ref‖ + ‖w - u_ref‖ := norm_add_le _ _
  have htri : ‖p - u_ref‖ ≤ ‖w - u_ref‖ + ‖p - w‖ := by
    calc ‖p - u_ref‖ = ‖(w - u_ref) + (p - w)‖ := congrArg norm (by abel)
      _ ≤ ‖w - u_ref‖ + ‖p - w‖ := norm_add_le _ _
  have hpw_eq : ‖p - w‖ = relL2Error p w * ‖w‖ := by
    rw [relL2Error_def, div_mul_cancel₀ _ hw]
  have hw_ratio : ‖w‖ / ‖u_ref‖ ≤ 1 + relL2Error w u_ref := by
    rw [relL2Error_def, div_le_iff₀ hu_pos]
    calc ‖w‖ ≤ ‖u_ref‖ + ‖w - u_ref‖ := hw_le
      _ = (1 + ‖w - u_ref‖ / ‖u_ref‖) * ‖u_ref‖ := by field_simp [hu]
  rw [relL2Error_def, relL2Error_def, div_le_iff₀ hu_pos]
  calc ‖p - u_ref‖ ≤ ‖w - u_ref‖ + ‖p - w‖ := htri
    _ = ‖w - u_ref‖ + relL2Error p w * ‖w‖ := by rw [hpw_eq]
    _ ≤ ‖w - u_ref‖ + relL2Error p w * ((1 + relL2Error w u_ref) * ‖u_ref‖) := by
        have h1 : ‖w‖ ≤ (1 + relL2Error w u_ref) * ‖u_ref‖ := (div_le_iff₀ hu_pos).mp hw_ratio
        exact add_le_add_right (mul_le_mul_of_nonneg_left h1 (relL2Error_nonneg p w)) _
    _ = (‖w - u_ref‖ / ‖u_ref‖ + (1 + relL2Error w u_ref) * relL2Error p w) * ‖u_ref‖ := by
        field_simp [hu]

/-- Section 5.1 total NH-PINN relative error `e₁ = ‖p - u_ε‖ / ‖u_ε‖`. -/
def nhpinnErrorE1 {E : Type*} [SeminormedAddCommGroup E] (p u_eps : E) : ℝ :=
  relL2Error p u_eps

/-- Section 5.1 cell-problem homogenization error `e₂ = ‖w - u_ε‖ / ‖u_ε‖`. -/
def nhpinnErrorE2 {E : Type*} [SeminormedAddCommGroup E] (w u_eps : E) : ℝ :=
  relL2Error w u_eps

/-- Section 5.1 homogenized-equation PINN solver error `e₃ = ‖p - w‖ / ‖w‖`. -/
def nhpinnErrorE3 {E : Type*} [SeminormedAddCommGroup E] (p w : E) : ℝ :=
  relL2Error p w

/-- Section 5.1 classical FEM homogenization baseline error `e₄ = ‖v - u_ε‖ / ‖u_ε‖`. -/
def nhpinnErrorE4 {E : Type*} [SeminormedAddCommGroup E] (v u_eps : E) : ℝ :=
  relL2Error v u_eps

/-- Section 5.1 error decomposition bound `e₁ ≤ e₂ + (1 + e₂) * e₃` relating total NH-PINN
error `e₁` to the cell-problem error `e₂` and homogenized-equation PINN error `e₃`. -/
theorem nhpinnErrorE1_le {E : Type*} [SeminormedAddCommGroup E] {p w u_eps : E}
    (hu : ‖u_eps‖ ≠ 0) (hw : ‖w‖ ≠ 0) :
    nhpinnErrorE1 p u_eps ≤
      nhpinnErrorE2 w u_eps + (1 + nhpinnErrorE2 w u_eps) * nhpinnErrorE3 p w :=
  relL2Error_le_add_mul hu hw

end RelativeErrors

/-! ### 2. Section 5.2 Two-Dimensional Elliptic Benchmark -/

section Benchmark2D

private abbrev coord2Proj0 : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
private abbrev coord2Proj1 : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1

/-- Section 5.2 isotropic 2D periodic permeability
`a(y) = (2 + sin(2π y₀) cos(2π y₁)) I₂` on `CoordinateSpace 2`. -/
def sec52Perm2D (y : CoordinateSpace 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 + Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1)) •
    (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem sec52Perm2D_def (y : CoordinateSpace 2) :
    sec52Perm2D y = (2 + Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1)) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Section 5.2 smooth forcing `f(x) = sin(x₀) + cos(x₁)` on `CoordinateSpace 2`. -/
def sec52Force2D (x : CoordinateSpace 2) : ℝ :=
  Real.sin (x 0) + Real.cos (x 1)

theorem sec52Force2D_def (x : CoordinateSpace 2) :
    sec52Force2D x = Real.sin (x 0) + Real.cos (x 1) := by rfl

private theorem sec52Scalar_bounds (y : CoordinateSpace 2) :
    1 ≤ 2 + Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1) ∧
      2 + Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1) ≤ 3 := by
  have h1 : |Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1)| ≤ 1 := by
    rw [abs_mul]
    calc |Real.sin (2 * Real.pi * y 0)| * |Real.cos (2 * Real.pi * y 1)|
        ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have habs := abs_le.mp h1
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- `sec52Perm2D` is `C^k` smooth at every order `k`. -/
theorem contDiff_sec52Perm2D {k : WithTop ℕ∞} : ContDiff ℝ k sec52Perm2D := by
  refine contDiff_pi.2 fun _ ↦ contDiff_pi.2 fun _ ↦ ?_
  have hs : ContDiff ℝ k (fun y : CoordinateSpace 2 ↦
      2 + Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1)) :=
    contDiff_const.add (((Real.contDiff_sin (n := k)).comp
      (contDiff_const.mul coord2Proj0.contDiff)).mul
      ((Real.contDiff_cos (n := k)).comp (contDiff_const.mul coord2Proj1.contDiff)))
  exact hs.mul contDiff_const

/-- `sec52Force2D` is `C^k` smooth at every order `k`. -/
theorem contDiff_sec52Force2D {k : WithTop ℕ∞} : ContDiff ℝ k sec52Force2D :=
  ((Real.contDiff_sin (n := k)).comp coord2Proj0.contDiff).add
    ((Real.contDiff_cos (n := k)).comp coord2Proj1.contDiff)

/-- `sec52Perm2D` is `ℤ²`-periodic (`IsUnitPeriodic`). -/
theorem isUnitPeriodic_sec52Perm2D : IsUnitPeriodic sec52Perm2D :=
  isUnitPeriodic_iff.2 fun y k ↦ by
    dsimp only [sec52Perm2D]; congr 2
    have h0 : 2 * Real.pi * (y + WithLp.toLp 2 fun i ↦ (k i : ℝ)) 0 =
        2 * Real.pi * y 0 + (k 0 : ℝ) * (2 * Real.pi) := by simp [mul_add, mul_comm]
    have h1 : 2 * Real.pi * (y + WithLp.toLp 2 fun i ↦ (k i : ℝ)) 1 =
        2 * Real.pi * y 1 + (k 1 : ℝ) * (2 * Real.pi) := by simp [mul_add, mul_comm]
    congr 1
    · rw [h0, Real.sin_add_int_mul_two_pi]
    · rw [h1, Real.cos_add_int_mul_two_pi]

/-- `sec52Perm2D` is symmetric everywhere on `CoordinateSpace 2`. -/
theorem isSymm_sec52Perm2D (y : CoordinateSpace 2) : (sec52Perm2D y).IsSymm :=
  Matrix.isSymm_one.smul _

/-- `sec52Perm2D` is uniformly elliptic on `CoordinateSpace 2` with constants `λ = 1, Λ = 3`. -/
theorem uniformlyEllipticOn_sec52Perm2D :
    UniformlyEllipticOn Set.univ sec52Perm2D 1 3 := by
  refine uniformlyEllipticOn_smul_one Set.univ _ zero_lt_one (by norm_num) fun y _ ↦ ?_
  exact sec52Scalar_bounds y

/-- Existence and uniqueness of the weak Dirichlet solution of Section 5.2's multiscale 2D
elliptic problem `-∇ · (sec52Perm2D(x / ε) ∇ u_ε) = f` on any bounded open domain `Ω` for any
scale `ε ≠ 0` (including `ε = 1 / 8`). -/
theorem existsUnique_isWeakSolutionDirichlet_sec52
    {Omega : Opens (CoordinateSpace 2)} {ε : ℝ} (hε : ε ≠ 0)
    {x₀ : CoordinateSpace 2} {R : ℝ} (hball : (Omega : Set (CoordinateSpace 2)) ⊆ Metric.ball x₀ R)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (CoordinateSpace 2)))) :
    ∃! u : W1p0 volume Omega 2,
      IsWeakSolutionDirichlet (rescaledTensor sec52Perm2D ε) 0 0 f u :=
  existsUnique_isWeakSolutionDirichlet_rescaledTensor_of_subset_ball
    uniformlyEllipticOn_sec52Perm2D
    (contDiff_sec52Perm2D (k := 0)).continuous.aestronglyMeasurable hε hball f

end Benchmark2D

/-! ### 3. Appendix A Two-Scale Homogenization of the Diffusion–Reaction Equation -/

section ReactionDiffusionHomogenization

variable {d : ℕ}

private theorem cd1_of_c2_rd {f : CoordinateSpace d → ℝ} (hf : ContDiff ℝ 2 f) (j : Fin d) :
    ContDiff ℝ 1 (coordinateDeriv [j] f) := hf.coordinateDeriv_of_le (m := 1) [j] (by norm_num)

private theorem cont_cd1_rd {f : CoordinateSpace d → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin d) :
    Continuous (coordinateDeriv [j] f) :=
  (hf.coordinateDeriv_of_le (m := 0) [j] (by simp)).continuous

private theorem coordinateDeriv_singleton_mul_rd {f g : CoordinateSpace d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d) (y : CoordinateSpace d) :
    coordinateDeriv [i] (fun z ↦ f z * g z) y =
      f y * coordinateDeriv [i] g y + coordinateDeriv [i] f y * g y := by
  simpa [List.sublists', List.revzip] using
    (ContinuousLinearMap.mul ℝ ℝ).coordinateDeriv_of_bilinear (α := [i]) hf hg y

private theorem coordinateDeriv_finsetSum_rd {ι : Type*} (s : Finset ι) (α : List (Fin d))
    {f : ι → CoordinateSpace d → ℝ} (hf : ∀ k ∈ s, ContDiff ℝ α.length (f k))
    (x : CoordinateSpace d) :
    coordinateDeriv α (fun z ↦ ∑ k ∈ s, f k z) x = ∑ k ∈ s, coordinateDeriv α (f k) x := by
  rw [(Finset.sum_fn s f).symm, coordinateDeriv_sum α hf, Finset.sum_apply]

private theorem coordinateDeriv_const_mul_rd (α : List (Fin d)) (c : ℝ)
    (f : CoordinateSpace d → ℝ) (x : CoordinateSpace d) :
    coordinateDeriv α (fun z ↦ c * f z) x = c * coordinateDeriv α f x := by
  change coordinateDeriv α (c • f) x = c • coordinateDeriv α f x
  rw [coordinateDeriv_const_smul]; rfl

private theorem coordinateDeriv_mul_const_rd (α : List (Fin d))
    (f : CoordinateSpace d → ℝ) (c : ℝ) (x : CoordinateSpace d) :
    coordinateDeriv α (fun z ↦ f z * c) x = coordinateDeriv α f x * c := by
  rw [show (fun z ↦ f z * c) = c • f from funext fun z ↦ mul_comm (f z) c,
    coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem unitCube_integrable_rd {E : Type*} [NormedAddCommGroup E]
    {f : CoordinateSpace d → E} (hf : Continuous f) : IntegrableOn f (unitCube d) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_unitCube d)

/-- Euclidean Laplacian `Δ u(x) = ∑ᵢ ∂_{xᵢ}² u(x)` on `CoordinateSpace d`. -/
def laplacian (u : CoordinateSpace d → ℝ) (x : CoordinateSpace d) : ℝ :=
  ∑ i : Fin d, coordinateDeriv [i, i] u x

theorem laplacian_def (u : CoordinateSpace d → ℝ) (x : CoordinateSpace d) :
    laplacian u x = ∑ i : Fin d, coordinateDeriv [i, i] u x := by rfl

/-- Multiscale periodic diffusion–reaction operator
`∂_t u(t, x) - D Δ_x u(t, x) + ε⁻¹ r(ε⁻¹ • x) u(t, x)`. -/
def diffReactionOp (D : ℝ) (r : CoordinateSpace d → ℝ) (ε : ℝ)
    (u : ℝ → CoordinateSpace d → ℝ) (t : ℝ) (x : CoordinateSpace d) : ℝ :=
  deriv (fun s ↦ u s x) t - D * laplacian (u t) x + ε⁻¹ * r (ε⁻¹ • x) * u t x

theorem diffReactionOp_def (D : ℝ) (r : CoordinateSpace d → ℝ) (ε : ℝ)
    (u : ℝ → CoordinateSpace d → ℝ) (t : ℝ) (x : CoordinateSpace d) :
    diffReactionOp D r ε u t x =
      deriv (fun s ↦ u s x) t - D * laplacian (u t) x + ε⁻¹ * r (ε⁻¹ • x) * u t x := by rfl

/-- Leading `O(ε⁻²)` two-scale diffusion–reaction operator `-D Δ_y u₀(t, x, y)`. -/
def rdTwoScaleOp0 (D : ℝ) (u₀ : ℝ → CoordinateSpace d → CoordinateSpace d → ℝ)
    (t : ℝ) (x y : CoordinateSpace d) : ℝ :=
  -D * laplacian (u₀ t x) y

/-- First-order `O(ε⁻¹)` two-scale diffusion–reaction operator
`-D Δ_y u₁ - 2 D ∑ᵢ ∂_{xᵢ} ∂_{yᵢ} u₀ + r(y) u₀`. -/
def rdTwoScaleOp1 (D : ℝ) (r : CoordinateSpace d → ℝ)
    (u₀ u₁ : ℝ → CoordinateSpace d → CoordinateSpace d → ℝ)
    (t : ℝ) (x y : CoordinateSpace d) : ℝ :=
  -D * laplacian (u₁ t x) y -
    2 * D * ∑ i : Fin d, coordinateDeriv [i] (fun z ↦ coordinateDeriv [i] (u₀ t z) y) x +
    r y * u₀ t x y

/-- Zeroth-order `O(ε⁰)` two-scale diffusion–reaction operator
`∂_t u₀ - D Δ_x u₀ - 2 D ∑ᵢ ∂_{xᵢ} ∂_{yᵢ} u₁ - D Δ_y u₂ + r(y) u₁`. -/
def rdTwoScaleOp2 (D : ℝ) (r : CoordinateSpace d → ℝ)
    (u₀ u₁ u₂ : ℝ → CoordinateSpace d → CoordinateSpace d → ℝ)
    (t : ℝ) (x y : CoordinateSpace d) : ℝ :=
  deriv (fun s ↦ u₀ s x y) t - D * laplacian (fun z ↦ u₀ t z y) x -
    2 * D * ∑ i : Fin d, coordinateDeriv [i] (fun z ↦ coordinateDeriv [i] (u₁ t z) y) x -
    D * laplacian (u₂ t x) y + r y * u₁ t x y

private theorem coordinateDeriv_diag_eval {G : CoordinateSpace d → CoordinateSpace d → ℝ}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (ε : ℝ) (j : Fin d) (x : CoordinateSpace d) :
    coordinateDeriv [j] (fun z ↦ G z (ε⁻¹ • z)) x =
      coordinateDeriv [j] (fun w ↦ G w (ε⁻¹ • x)) x +
        ε⁻¹ * coordinateDeriv [j] (G x) (ε⁻¹ • x) := by
  let L := (ContinuousLinearMap.id ℝ (CoordinateSpace d)).prod
    (ε⁻¹ • ContinuousLinearMap.id ℝ (CoordinateSpace d))
  have hdG := hG.differentiable one_ne_zero (x, ε⁻¹ • x)
  have hcomp : HasFDerivAt (fun z ↦ G z (ε⁻¹ • z))
      ((fderiv ℝ (Function.uncurry G) (x, ε⁻¹ • x)).comp L) x := by
    change HasFDerivAt (Function.uncurry G ∘ L) _ x; exact hdG.hasFDerivAt.comp x L.hasFDerivAt
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hsplit : L (EuclideanSpace.single j 1) =
      (EuclideanSpace.single j 1, 0) + ε⁻¹ • (0, EuclideanSpace.single j 1) := by ext <;> simp [L]
  rw [hsplit, map_add, map_smul, smul_eq_mul,
    ← coordinateDeriv_fst_eq_fderiv (f := Function.uncurry G) hdG j,
    ← coordinateDeriv_snd_eq_fderiv (f := Function.uncurry G) hdG j]; rfl

private theorem laplacian_diag_eval {G : CoordinateSpace d → CoordinateSpace d → ℝ}
    (hG : ContDiff ℝ 2 (Function.uncurry G)) (ε : ℝ) (x : CoordinateSpace d) :
    laplacian (fun z ↦ G z (ε⁻¹ • z)) x =
      laplacian (fun w ↦ G w (ε⁻¹ • x)) x +
        2 * ε⁻¹ * ∑ i : Fin d, coordinateDeriv [i] (fun w ↦ coordinateDeriv [i] (G w) (ε⁻¹ • x)) x +
        (ε ^ 2)⁻¹ * laplacian (G x) (ε⁻¹ • x) := by
  have hG1 : ContDiff ℝ 1 (Function.uncurry G) := hG.of_le one_le_two
  have hG_snd (i : Fin d) := hG.coordinateDeriv_snd_of_le (m := 1) [i] (by norm_num)
  have hG_fst (i : Fin d) : ContDiff ℝ 1 (fun p : CoordinateSpace d × CoordinateSpace d ↦
      coordinateDeriv [i] (fun w ↦ G w p.2) p.1) :=
    ((hG.comp (contDiff_snd.prodMk contDiff_fst)).coordinateDeriv_snd_of_le (m := 1) [i]
      (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst)
  rw [laplacian_def, laplacian_def, laplacian_def]
  have hterm (i : Fin d) :
      coordinateDeriv [i, i] (fun z ↦ G z (ε⁻¹ • z)) x =
        coordinateDeriv [i, i] (fun w ↦ G w (ε⁻¹ • x)) x +
          2 * ε⁻¹ * coordinateDeriv [i] (fun w ↦ coordinateDeriv [i] (G w) (ε⁻¹ • x)) x +
          (ε ^ 2)⁻¹ * coordinateDeriv [i, i] (G x) (ε⁻¹ • x) := by
    have hfun : coordinateDeriv [i] (fun z ↦ G z (ε⁻¹ • z)) =
        (fun z ↦ coordinateDeriv [i] (fun w ↦ G w (ε⁻¹ • z)) z) +
          ε⁻¹ • (fun z ↦ coordinateDeriv [i] (G z) (ε⁻¹ • z)) :=
      funext fun z ↦ coordinateDeriv_diag_eval hG1 ε i z
    have h1 : ContDiff ℝ 1 (fun z ↦ coordinateDeriv [i] (fun w ↦ G w (ε⁻¹ • z)) z) := by
      change ContDiff ℝ 1 ((fun p : CoordinateSpace d × CoordinateSpace d ↦
        coordinateDeriv [i] (fun w ↦ G w p.2) p.1) ∘ fun z ↦ (z, ε⁻¹ • z))
      exact (hG_fst i).comp (by fun_prop)
    have h2 : ContDiff ℝ 1 (ε⁻¹ • fun z ↦ coordinateDeriv [i] (G z) (ε⁻¹ • z)) := by
      refine ContDiff.const_smul ε⁻¹ ?_
      change ContDiff ℝ 1 ((fun p : CoordinateSpace d × CoordinateSpace d ↦
        coordinateDeriv [i] (G p.1) p.2) ∘ fun z ↦ (z, ε⁻¹ • z))
      exact (hG_snd i).comp (by fun_prop)
    have hcross : coordinateDeriv [i] (fun z ↦ coordinateDeriv [i] (fun w ↦ G w (ε⁻¹ • x)) z) x =
        coordinateDeriv [i, i] (fun w ↦ G w (ε⁻¹ • x)) x := by
      change (coordinateDeriv [i] (coordinateDeriv [i] (fun w ↦ G w (ε⁻¹ • x)))) x = _
      rw [← coordinateDeriv_append [i] [i]]; rfl
    have hyy : coordinateDeriv [i] (coordinateDeriv [i] (G x)) (ε⁻¹ • x) =
        coordinateDeriv [i, i] (G x) (ε⁻¹ • x) := by
      rw [← coordinateDeriv_append [i] [i]]; rfl
    have hstep : coordinateDeriv [i, i] (fun z ↦ G z (ε⁻¹ • z)) x =
        coordinateDeriv [i] (coordinateDeriv [i] (fun z ↦ G z (ε⁻¹ • z))) x := by
      rw [← coordinateDeriv_append [i] [i]]; rfl
    have hmix : coordinateDeriv [i] (fun y ↦ coordinateDeriv [i] (fun w ↦ G w y) x) (ε⁻¹ • x) =
        coordinateDeriv [i] (fun w ↦ coordinateDeriv [i] (G w) (ε⁻¹ • x)) x := by
      simpa only [coordinateDeriv_cons, coordinateDeriv_nil, Function.uncurry_apply_pair] using
        (fderiv_fderiv_slice_apply_comm (F := Function.uncurry G)
          (hG.contDiffAt.of_le (by simp)) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)).symm
    rw [hstep, hfun, coordinateDeriv_add [i] h1 h2, Pi.add_apply,
      coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
      coordinateDeriv_diag_eval (G := fun z y ↦ coordinateDeriv [i] (fun w ↦ G w y) z)
        (hG_fst i) ε i x,
      coordinateDeriv_diag_eval (hG_snd i) ε i x, hcross, hyy, hmix]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Two-Scale Expansion of the Diffusion–Reaction Operator (Appendix A).** -/
theorem diffReactionOp_twoScaleAnsatz {D ε : ℝ} (hε : ε ≠ 0) (r : CoordinateSpace d → ℝ)
    {u₀ u₁ u₂ : ℝ → CoordinateSpace d → CoordinateSpace d → ℝ}
    {t : ℝ} {x : CoordinateSpace d}
    (hu₀_t : Differentiable ℝ (fun s ↦ u₀ s x (ε⁻¹ • x)))
    (hu₁_t : Differentiable ℝ (fun s ↦ u₁ s x (ε⁻¹ • x)))
    (hu₂_t : Differentiable ℝ (fun s ↦ u₂ s x (ε⁻¹ • x)))
    (hu₀_x : ContDiff ℝ 2 (Function.uncurry (u₀ t)))
    (hu₁_x : ContDiff ℝ 2 (Function.uncurry (u₁ t)))
    (hu₂_x : ContDiff ℝ 2 (Function.uncurry (u₂ t))) :
    diffReactionOp D r ε
        (fun s z ↦ u₀ s z (ε⁻¹ • z) + ε * u₁ s z (ε⁻¹ • z) + ε ^ 2 * u₂ s z (ε⁻¹ • z)) t x =
      (ε ^ 2)⁻¹ * rdTwoScaleOp0 D u₀ t x (ε⁻¹ • x) +
        ε⁻¹ * rdTwoScaleOp1 D r u₀ u₁ t x (ε⁻¹ • x) +
        rdTwoScaleOp2 D r u₀ u₁ u₂ t x (ε⁻¹ • x) +
        ε * (deriv (fun s ↦ u₁ s x (ε⁻¹ • x)) t -
          D * (laplacian (fun w ↦ u₁ t w (ε⁻¹ • x)) x +
            2 * ∑ i : Fin d,
              coordinateDeriv [i] (fun w ↦ coordinateDeriv [i] (u₂ t w) (ε⁻¹ • x)) x) +
          r (ε⁻¹ • x) * u₂ t x (ε⁻¹ • x)) +
        ε ^ 2 * (deriv (fun s ↦ u₂ s x (ε⁻¹ • x)) t -
          D * laplacian (fun w ↦ u₂ t w (ε⁻¹ • x)) x) := by
  have hd_t : deriv (fun s ↦ u₀ s x (ε⁻¹ • x) + ε * u₁ s x (ε⁻¹ • x) +
      ε ^ 2 * u₂ s x (ε⁻¹ • x)) t =
      deriv (fun s ↦ u₀ s x (ε⁻¹ • x)) t + ε * deriv (fun s ↦ u₁ s x (ε⁻¹ • x)) t +
        ε ^ 2 * deriv (fun s ↦ u₂ s x (ε⁻¹ • x)) t := by
    have h1 : HasDerivAt (fun s ↦ u₀ s x (ε⁻¹ • x) + ε * u₁ s x (ε⁻¹ • x) +
        ε ^ 2 * u₂ s x (ε⁻¹ • x))
        (deriv (fun s ↦ u₀ s x (ε⁻¹ • x)) t + ε * deriv (fun s ↦ u₁ s x (ε⁻¹ • x)) t +
          ε ^ 2 * deriv (fun s ↦ u₂ s x (ε⁻¹ • x)) t) t :=
      (hu₀_t.differentiableAt.hasDerivAt.add
        (hu₁_t.differentiableAt.hasDerivAt.const_mul ε)).add
        (hu₂_t.differentiableAt.hasDerivAt.const_mul (ε ^ 2))
    exact h1.deriv
  have hdiag_c2 {G : CoordinateSpace d → CoordinateSpace d → ℝ}
      (hG : ContDiff ℝ 2 (Function.uncurry G)) : ContDiff ℝ 2 (fun z ↦ G z (ε⁻¹ • z)) := by
    change ContDiff ℝ 2 (Function.uncurry G ∘ fun z ↦ (z, ε⁻¹ • z)); exact hG.comp (by fun_prop)
  have hlap : laplacian (fun z ↦ u₀ t z (ε⁻¹ • z) + ε * u₁ t z (ε⁻¹ • z) +
      ε ^ 2 * u₂ t z (ε⁻¹ • z)) x =
      laplacian (fun z ↦ u₀ t z (ε⁻¹ • z)) x +
        ε * laplacian (fun z ↦ u₁ t z (ε⁻¹ • z)) x +
        ε ^ 2 * laplacian (fun z ↦ u₂ t z (ε⁻¹ • z)) x := by
    simp_rw [laplacian_def]
    have h1 := hdiag_c2 hu₀_x; have h2 := hdiag_c2 hu₁_x; have h3 := hdiag_c2 hu₂_x
    have hterm (i : Fin d) :
        coordinateDeriv [i, i] (fun z ↦ u₀ t z (ε⁻¹ • z) + ε * u₁ t z (ε⁻¹ • z) +
          ε ^ 2 * u₂ t z (ε⁻¹ • z)) x =
          coordinateDeriv [i, i] (fun z ↦ u₀ t z (ε⁻¹ • z)) x +
            ε * coordinateDeriv [i, i] (fun z ↦ u₁ t z (ε⁻¹ • z)) x +
            ε ^ 2 * coordinateDeriv [i, i] (fun z ↦ u₂ t z (ε⁻¹ • z)) x := by
      have hfn : (fun z ↦ u₀ t z (ε⁻¹ • z) + ε * u₁ t z (ε⁻¹ • z) + ε ^ 2 * u₂ t z (ε⁻¹ • z)) =
          ((fun z ↦ u₀ t z (ε⁻¹ • z)) + ε • (fun z ↦ u₁ t z (ε⁻¹ • z))) +
            (ε ^ 2) • (fun z ↦ u₂ t z (ε⁻¹ • z)) := by ext z; simp [smul_eq_mul]
      rw [hfn, coordinateDeriv_add [i, i]
          (f := (fun z ↦ u₀ t z (ε⁻¹ • z)) + ε • (fun z ↦ u₁ t z (ε⁻¹ • z)))
          (g := (ε ^ 2) • (fun z ↦ u₂ t z (ε⁻¹ • z)))
          (h1.add (h2.const_smul ε)) (h3.const_smul (ε ^ 2)),
        Pi.add_apply, coordinateDeriv_add [i, i] (f := fun z ↦ u₀ t z (ε⁻¹ • z))
          (g := ε • (fun z ↦ u₁ t z (ε⁻¹ • z))) h1 (h2.const_smul ε),
        Pi.add_apply, coordinateDeriv_const_smul, coordinateDeriv_const_smul, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [diffReactionOp_def, hd_t, hlap, laplacian_diag_eval hu₀_x ε x,
    laplacian_diag_eval hu₁_x ε x, laplacian_diag_eval hu₂_x ε x]
  dsimp only [rdTwoScaleOp0, rdTwoScaleOp1, rdTwoScaleOp2]
  field_simp [hε]; ring

/-- **Appendix A `O(ε⁻²)` Step**: if `D > 0` and `w` is `C²` and `ℤ^d`-periodic with
`-D Δ_y w = 0`, then `w` is independent of `y`. -/
theorem eq_const_of_laplacian_eq_zero {D : ℝ} (hD : 0 < D) {w : CoordinateSpace d → ℝ}
    (hw : ContDiff ℝ 2 w) (hw_per : IsUnitPeriodic w)
    (hlap : ∀ y, -D * laplacian w y = 0) :
    (∀ (i : Fin d) (y : CoordinateSpace d), coordinateDeriv [i] w y = 0) ∧
      ∀ y : CoordinateSpace d, w y = w 0 := by
  have hcell : ∀ y, -∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
        coordinateDeriv [j] w z) y = 0 := by
    intro y
    have hsum : (∑ i : Fin d, coordinateDeriv [i]
        (fun z ↦ ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
          coordinateDeriv [j] w z) y) = laplacian w y := by
      rw [laplacian_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfn : (fun z ↦ ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
          coordinateDeriv [j] w z) = coordinateDeriv [i] w := by
        funext z; simp [Matrix.one_apply]
      rw [hfn, ← coordinateDeriv_append [i] [i]]; rfl
    rw [hsum]; have h0 := hlap y; nlinarith
  exact eq_const_of_cellOp_eq_zero contDiff_const (isUnitPeriodic_const 1) zero_lt_one
    (fun _ ξ ↦ by simp [Matrix.one_apply, sq]) hw hw_per hcell

/-- Periodic zero-mean cell problem `-D Δ_y N(y) = -r(y)` (`\label{appendix_n}`, Eq. (17)) for
the diffusion–reaction equation. -/
def IsReactionCellCorrector (D : ℝ) (r N : CoordinateSpace d → ℝ) : Prop :=
  ContDiff ℝ 2 N ∧ IsUnitPeriodic N ∧ (∫ y in unitCube d, N y = 0) ∧
    ∀ y, -D * laplacian N y = -r y

@[simp, grind =] theorem isReactionCellCorrector_iff {D : ℝ} {r N : CoordinateSpace d → ℝ} :
    IsReactionCellCorrector D r N ↔
      ContDiff ℝ 2 N ∧ IsUnitPeriodic N ∧ (∫ y in unitCube d, N y = 0) ∧
        ∀ y, -D * laplacian N y = -r y := Iff.rfl

/-- **Solvability Necessity (Appendix A, line 898)**: if `IsReactionCellCorrector D r N` holds,
then `r` has zero mean over the unit cell `Y = [0, 1]^d`. -/
theorem integral_unitCube_eq_zero_of_isReactionCellCorrector {D : ℝ}
    {r N : CoordinateSpace d → ℝ} (hN : IsReactionCellCorrector D r N) :
    ∫ y in unitCube d, r y = 0 := by
  have hzero : ∫ y in unitCube d, laplacian N y = 0 := by
    simp_rw [laplacian_def]
    rw [integral_finsetSum _ fun i _ ↦ unitCube_integrable_rd
      ((hN.1.coordinateDeriv_of_le (m := 0) [i, i] (by norm_num)).continuous)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hstep : coordinateDeriv [i, i] N = coordinateDeriv [i] (coordinateDeriv [i] N) := by
      rw [← coordinateDeriv_append [i] [i]]; rfl
    rw [hstep]
    exact integral_unitCube_coordinateDeriv_eq_zero (cd1_of_c2_rd hN.1 i)
      (hN.2.1.coordinateDeriv [i]) i
  have hr_eq : (fun y ↦ r y) = fun y ↦ D * laplacian N y := funext fun y ↦ by
    linarith [hN.2.2.2 y]
  rw [hr_eq, integral_const_mul, hzero, mul_zero]

/-- **Uniqueness of the Diffusion–Reaction Cell Corrector (`D > 0`).** -/
theorem IsReactionCellCorrector.unique {D : ℝ} (hD : 0 < D) {r N₁ N₂ : CoordinateSpace d → ℝ}
    (h₁ : IsReactionCellCorrector D r N₁) (h₂ : IsReactionCellCorrector D r N₂) :
    N₁ = N₂ := by
  have hlap (y : CoordinateSpace d) : -D * laplacian (N₁ - N₂) y = 0 := by
    rw [laplacian_def]
    have hsub_eq : N₁ - N₂ = N₁ + fun y ↦ (-1 : ℝ) • N₂ y := by ext z; simp [sub_eq_add_neg]
    have hsum : (∑ i : Fin d, coordinateDeriv [i, i] (N₁ - N₂) y) =
        laplacian N₁ y - laplacian N₂ y := by
      rw [laplacian_def, laplacian_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2smul : ContDiff ℝ ([i, i] : List (Fin d)).length (fun y ↦ (-1 : ℝ) • N₂ y) :=
        h₂.1.const_smul (-1)
      rw [hsub_eq, coordinateDeriv_add [i, i] (f := N₁) (g := fun y ↦ (-1 : ℝ) • N₂ y) h₁.1 h2smul,
        Pi.add_apply,
        show coordinateDeriv [i, i] (fun y ↦ (-1 : ℝ) • N₂ y) y =
          coordinateDeriv [i, i] ((-1 : ℝ) • N₂) y from rfl,
        coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum]; linarith [h₁.2.2.2 y, h₂.2.2.2 y]
  have hconst := (eq_const_of_laplacian_eq_zero hD (h₁.1.sub h₂.1) (h₁.2.1.sub h₂.2.1) hlap).2
  have hint : ∫ y in unitCube d, (N₁ y - N₂ y) = 0 := by
    rw [integral_sub (unitCube_integrable_rd h₁.1.continuous)
      (unitCube_integrable_rd h₂.1.continuous), h₁.2.2.1, h₂.2.2.1, sub_zero]
  have hc0 : (N₁ - N₂) 0 = 0 := by
    rwa [show (fun y ↦ N₁ y - N₂ y) = fun _ ↦ (N₁ - N₂) 0 from funext hconst,
      integral_unitCube_const] at hint
  funext y; have hy := hconst y; simp only [Pi.sub_apply] at hy hc0; linarith

/-- **Appendix A `O(ε⁻¹)` Cancellation**: for `u₀(t, x)` independent of `y` and
`u₁(t, x, y) = N(y) u₀(t, x)` with `IsReactionCellCorrector D r N`, `rdTwoScaleOp1` vanishes
identically. -/
theorem rdTwoScaleOp1_corrector_eq_zero {D : ℝ} {r N : CoordinateSpace d → ℝ}
    (hN : IsReactionCellCorrector D r N) (u₀ : ℝ → CoordinateSpace d → ℝ)
    (t : ℝ) (x y : CoordinateSpace d) :
    rdTwoScaleOp1 D r (fun s z _ ↦ u₀ s z) (fun s z w ↦ N w * u₀ s z) t x y = 0 := by
  dsimp only [rdTwoScaleOp1]
  have hcross : (∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ coordinateDeriv [i] (fun _ ↦ u₀ t z) y) x) = 0 := by
    simp [coordinateDeriv_const _ (List.cons_ne_nil _ _), ← Pi.zero_def]
  have hlap : laplacian (fun w ↦ N w * u₀ t x) y = laplacian N y * u₀ t x := by
    rw [laplacian_def, laplacian_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact coordinateDeriv_mul_const_rd [i, i] N (u₀ t x) y
  rw [hcross, hlap, show -D * (laplacian N y * u₀ t x) = (-D * laplacian N y) * u₀ t x by ring,
    hN.2.2.2 y]
  ring

/-- Effective homogenized reaction coefficient `r* = ∫_Y r(y) N(y) dy` (Appendix A, Eq. (19)). -/
def homogReactionCoeff (r N : CoordinateSpace d → ℝ) : ℝ :=
  ∫ y in unitCube d, r y * N y

theorem homogReactionCoeff_def (r N : CoordinateSpace d → ℝ) :
    homogReactionCoeff r N = ∫ y in unitCube d, r y * N y := by rfl

/-- Energy representation of `homogReactionCoeff`: when `-D Δ_y N = -r(y)` on `Y = [0, 1]^d`,
`r* = -D ∫_Y ∑ᵢ (∂_{yᵢ} N(y))² dy`. -/
theorem homogReactionCoeff_eq_neg_energy {D : ℝ} {r N : CoordinateSpace d → ℝ}
    (hN : IsReactionCellCorrector D r N) :
    homogReactionCoeff r N =
      -D * ∫ y in unitCube d, ∑ i : Fin d, (coordinateDeriv [i] N y) ^ 2 := by
  have hibp := integral_unitCube_mul_cellOp (a := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
    contDiff_const (isUnitPeriodic_const 1) hN.1 hN.2.1 (hN.1.of_le one_le_two) hN.2.1
  have hlhs : (∫ y in unitCube d, N y * (-∑ i : Fin d, coordinateDeriv [i]
      (fun z ↦ ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
        coordinateDeriv [j] N z) y)) = ∫ y in unitCube d, N y * (-laplacian N y) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; congr 2
    rw [laplacian_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfn : (fun z ↦ ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
        coordinateDeriv [j] N z) = coordinateDeriv [i] N := by funext z; simp [Matrix.one_apply]
    rw [hfn, ← coordinateDeriv_append [i] [i]]; rfl
  have hrhs : (∫ y in unitCube d, ∑ i : Fin d, ∑ j : Fin d,
      (1 : Matrix (Fin d) (Fin d) ℝ) i j * coordinateDeriv [j] N y * coordinateDeriv [i] N y) =
      ∫ y in unitCube d, ∑ i : Fin d, (coordinateDeriv [i] N y) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [Matrix.one_apply, sq]
  rw [hlhs, hrhs] at hibp
  have hrN : (fun y ↦ r y * N y) = fun y ↦ -D * (N y * (-laplacian N y)) := funext fun y ↦ by
    calc r y * N y = -((-r y) * N y) := by ring
      _ = -((-D * laplacian N y) * N y) := by rw [← hN.2.2.2 y]
      _ = -D * (N y * (-laplacian N y)) := by ring
  rw [homogReactionCoeff_def, hrN, integral_const_mul, hibp]

/-- **Appendix A `O(ε⁰)` Homogenized Diffusion–Reaction Equation Theorem (Eq. (18))**:
averaging `rdTwoScaleOp2 D r u₀ u₁ u₂ - f = 0` over `y ∈ Y = [0, 1]^d` with
`u₁(t, x, y) = N(y) u₀(t, x)` eliminates the mixed cross-derivative term
`-2 D ∑ᵢ ∂_{xᵢ} u₀ ∂_{yᵢ} N(y)` and yields `∂_t u₀ - D Δ_x u₀ + r* u₀ = f`. -/
theorem integral_unitCube_rdTwoScaleOrderZero_eq_zero_iff {D : ℝ}
    {r N : CoordinateSpace d → ℝ} {u₀ f : ℝ → CoordinateSpace d → ℝ}
    {u₂ : ℝ → CoordinateSpace d → CoordinateSpace d → ℝ}
    {t : ℝ} {x : CoordinateSpace d}
    (hN : IsReactionCellCorrector D r N)
    (hu₂ : ContDiff ℝ 2 (u₂ t x)) (hu₂_per : IsUnitPeriodic (u₂ t x)) :
    ∫ y in unitCube d,
        (rdTwoScaleOp2 D r (fun s z _ ↦ u₀ s z) (fun s z w ↦ N w * u₀ s z) u₂ t x y - f t x) = 0 ↔
      deriv (fun s ↦ u₀ s x) t - D * laplacian (u₀ t) x +
        homogReactionCoeff r N * u₀ t x = f t x := by
  suffices hval : ∫ y in unitCube d,
      (rdTwoScaleOp2 D r (fun s z _ ↦ u₀ s z) (fun s z w ↦ N w * u₀ s z) u₂ t x y - f t x) =
      deriv (fun s ↦ u₀ s x) t - D * laplacian (u₀ t) x +
        homogReactionCoeff r N * u₀ t x - f t x by rw [hval, sub_eq_zero]
  have hcross_actual (y : CoordinateSpace d) :
      (∑ i : Fin d, coordinateDeriv [i]
        (fun z ↦ coordinateDeriv [i] (fun w ↦ N w * u₀ t z) y) x) =
        ∑ i : Fin d, coordinateDeriv [i] N y * coordinateDeriv [i] (u₀ t) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfn : (fun z ↦ coordinateDeriv [i] (fun w ↦ N w * u₀ t z) y) =
        fun z ↦ coordinateDeriv [i] N y * u₀ t z := funext fun z ↦
      coordinateDeriv_mul_const_rd [i] N (u₀ t z) y
    rw [hfn]
    exact coordinateDeriv_const_mul_rd [i] (coordinateDeriv [i] N y) (u₀ t) x
  have hr_cont : Continuous r := by
    have hr_eq : r = fun y ↦ D * laplacian N y := funext fun y ↦ by linarith [hN.2.2.2 y]
    rw [hr_eq]; simp_rw [laplacian_def]
    have hterm (i : Fin d) : Continuous (coordinateDeriv [i, i] N) :=
      (hN.1.coordinateDeriv_of_le (m := 0) [i, i] (by norm_num)).continuous
    fun_prop
  have hN_cont : Continuous N := hN.1.continuous
  have hdN_cont (i : Fin d) : Continuous (coordinateDeriv [i] N) := (cd1_of_c2_rd hN.1 i).continuous
  have hdu₂_cont (i : Fin d) : Continuous (coordinateDeriv [i, i] (u₂ t x)) :=
    (hu₂.coordinateDeriv_of_le (m := 0) [i, i] (by norm_num)).continuous
  have hdecomp (y : CoordinateSpace d) :
      rdTwoScaleOp2 D r (fun s z _ ↦ u₀ s z) (fun s z w ↦ N w * u₀ s z) u₂ t x y - f t x =
        ((deriv (fun s ↦ u₀ s x) t - D * laplacian (u₀ t) x - f t x) +
          (r y * N y) * u₀ t x +
          (-2 * D * ∑ i : Fin d, coordinateDeriv [i] N y * coordinateDeriv [i] (u₀ t) x)) +
          (-D * laplacian (u₂ t x) y) := by
    dsimp only [rdTwoScaleOp2]; rw [hcross_actual y]; ring
  have h_int_cross : ∫ y in unitCube d,
      (-2 * D * ∑ i : Fin d, coordinateDeriv [i] N y * coordinateDeriv [i] (u₀ t) x) = 0 := by
    rw [integral_const_mul,
      integral_finsetSum (f := fun i z ↦ coordinateDeriv [i] N z * coordinateDeriv [i] (u₀ t) x)
        Finset.univ fun i _ ↦ unitCube_integrable_rd ((hdN_cont i).mul continuous_const)]
    have hsum0 : (∑ i : Fin d, ∫ y in unitCube d,
        coordinateDeriv [i] N y * coordinateDeriv [i] (u₀ t) x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [integral_mul_const,
          integral_unitCube_coordinateDeriv_eq_zero (hN.1.of_le one_le_two) hN.2.1 i, zero_mul]
    rw [hsum0, mul_zero]
  have h_int_u₂ : ∫ y in unitCube d, (-D * laplacian (u₂ t x) y) = 0 := by
    rw [integral_const_mul]; simp_rw [laplacian_def]
    rw [integral_finsetSum Finset.univ fun i _ ↦ unitCube_integrable_rd (hdu₂_cont i)]
    have hsum0 : (∑ i : Fin d, ∫ y in unitCube d, coordinateDeriv [i, i] (u₂ t x) y) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hstep : coordinateDeriv [i, i] (u₂ t x) =
            coordinateDeriv [i] (coordinateDeriv [i] (u₂ t x)) := by
          rw [← coordinateDeriv_append [i] [i]]; rfl
        rw [hstep]
        exact integral_unitCube_coordinateDeriv_eq_zero (cd1_of_c2_rd hu₂ i)
          (hu₂_per.coordinateDeriv [i]) i
    rw [hsum0, mul_zero]
  have hi1 : IntegrableOn (fun _ : CoordinateSpace d ↦
      deriv (fun s ↦ u₀ s x) t - D * laplacian (u₀ t) x - f t x) (unitCube d) volume :=
    unitCube_integrable_rd continuous_const
  have hi2 : IntegrableOn (fun y ↦ (r y * N y) * u₀ t x) (unitCube d) volume :=
    unitCube_integrable_rd ((hr_cont.mul hN_cont).mul continuous_const)
  have hi3 : IntegrableOn (fun y ↦
      -2 * D * ∑ i : Fin d, coordinateDeriv [i] N y * coordinateDeriv [i] (u₀ t) x)
      (unitCube d) volume :=
    unitCube_integrable_rd (by fun_prop)
  have hi4 : IntegrableOn (fun y ↦ -D * laplacian (u₂ t x) y) (unitCube d) volume :=
    unitCube_integrable_rd (by simp_rw [laplacian_def]; fun_prop)
  simp_rw [hdecomp]
  rw [integral_add _ hi4, integral_add _ hi3, integral_add hi1 hi2, integral_unitCube_const,
    integral_mul_const, ← homogReactionCoeff_def, h_int_cross, h_int_u₂]
  · ring
  · exact hi1.add hi2
  · exact (hi1.add hi2).add hi3

end ReactionDiffusionHomogenization

/-! ### 4. Section 5.4 Exact Diffusion–Reaction Cell Solution and Effective Coefficient -/

section Benchmark54

/-- Section 5.4 periodic reaction coefficient `r(y) = cos y`. -/
def sec54ReactionCoeff (y : ℝ) : ℝ := Real.cos y

theorem sec54ReactionCoeff_def (y : ℝ) : sec54ReactionCoeff y = Real.cos y := by rfl

/-- Solvability condition on `[-π, π]` for Section 5.4: `∫ y in (-π)..π, cos y = 0`. -/
theorem integral_sec54ReactionCoeff_eq_zero :
    ∫ y in (-Real.pi)..Real.pi, sec54ReactionCoeff y = 0 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ Real.hasDerivAt_sin y) (Real.continuous_cos.intervalIntegrable (-Real.pi) Real.pi)
  simp_rw [sec54ReactionCoeff_def]
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, sub_self] at hftc
  exact hftc

/-- Exact zero-mean `2π`-periodic cell corrector `N(y) = -(1 / D) * cos y` solving
`-D N''(y) = -cos y` for Section 5.4. -/
def sec54CellCorrector (D y : ℝ) : ℝ := -(1 / D) * Real.cos y

theorem sec54CellCorrector_def (D y : ℝ) :
    sec54CellCorrector D y = -(1 / D) * Real.cos y := by rfl

/-- First derivative `N'(y) = (1 / D) * sin y` of `sec54CellCorrector D`. -/
theorem hasDerivAt_sec54CellCorrector (D y : ℝ) :
    HasDerivAt (sec54CellCorrector D) ((1 / D) * Real.sin y) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / D) * Real.cos t) (-(1 / D) * (-Real.sin y)) y :=
    (Real.hasDerivAt_cos y).const_mul (-(1 / D))
  exact h1.congr_deriv (by ring)

/-- Cell ODE `-D N''(y) = -cos y` for `sec54CellCorrector D` (`D ≠ 0`). -/
theorem cellODE_sec54CellCorrector {D : ℝ} (hD : D ≠ 0) (y : ℝ) :
    -D * deriv (deriv (sec54CellCorrector D)) y = -sec54ReactionCoeff y := by
  have hdu : deriv (sec54CellCorrector D) = fun t ↦ (1 / D) * Real.sin t :=
    funext fun t ↦ (hasDerivAt_sec54CellCorrector D t).deriv
  have hd2u : deriv (deriv (sec54CellCorrector D)) y = (1 / D) * Real.cos y := by
    rw [hdu]; exact ((Real.hasDerivAt_sin y).const_mul (1 / D)).deriv
  rw [hd2u, sec54ReactionCoeff_def]; field_simp [hD]

/-- Zero-mean condition on `[-π, π]` for `sec54CellCorrector D`. -/
theorem integral_sec54CellCorrector_eq_zero (D : ℝ) :
    ∫ y in (-Real.pi)..Real.pi, sec54CellCorrector D y = 0 := by
  have hcongr : EqOn (sec54CellCorrector D) (fun y ↦ -(1 / D) * sec54ReactionCoeff y)
      (uIcc (-Real.pi) Real.pi) := fun y _ ↦ rfl
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_sec54ReactionCoeff_eq_zero, mul_zero]

/-- Normalized effective reaction coefficient
`r* = (2π)⁻¹ ∫ y in (-π)..π, r(y) N(y) dy` for Section 5.4. -/
def sec54HomogReactionCoeff (D : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ y in (-Real.pi)..Real.pi,
    sec54ReactionCoeff y * sec54CellCorrector D y

theorem sec54HomogReactionCoeff_def (D : ℝ) :
    sec54HomogReactionCoeff D = (2 * Real.pi)⁻¹ *
      ∫ y in (-Real.pi)..Real.pi, sec54ReactionCoeff y * sec54CellCorrector D y := by rfl

/-- Exact closed-form effective reaction coefficient `r* = -1 / (2 D)` for Section 5.4. -/
theorem sec54HomogReactionCoeff_eq (D : ℝ) :
    sec54HomogReactionCoeff D = -(1 / (2 * D)) := by
  have hder : ∀ y : ℝ, HasDerivAt
      (fun t : ℝ ↦ -(1 / D) * (t / 2 + Real.sin (2 * t) / 4))
      (sec54ReactionCoeff y * sec54CellCorrector D y) y := fun y ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) y := by
      convert (hasDerivAt_id y).mul_const (1 / 2 : ℝ) using 1
      · ext t; simp [div_eq_mul_inv]
      · ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * y) / 2) y := by
      have h2y : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
        simpa only [mul_one, id_eq] using (hasDerivAt_id y).const_mul 2
      convert ((Real.hasDerivAt_sin (2 * y)).comp y h2y).mul_const (1 / 4 : ℝ) using 1
      · ext t; simp [div_eq_mul_inv]
      · ring
    convert (h1.add h2).const_mul (-(1 / D)) using 1
    rw [sec54ReactionCoeff_def, sec54CellCorrector_def, Real.cos_two_mul]; ring
  have hint : IntervalIntegrable (fun y ↦ sec54ReactionCoeff y * sec54CellCorrector D y)
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.mul (continuous_const.mul Real.continuous_cos)).intervalIntegrable
      (-Real.pi) Real.pi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hder y) hint
  rw [show 2 * (-Real.pi) = -(2 * Real.pi) from by ring, Real.sin_neg, Real.sin_two_pi] at hftc
  rw [sec54HomogReactionCoeff_def, hftc]
  field_simp [Real.pi_pos.ne']; ring

/-- Specialization to Section 5.4's diffusivity `D = 2`: `r* = -1 / 4`. -/
theorem sec54HomogReactionCoeff_two : sec54HomogReactionCoeff 2 = -1 / 4 := by
  rw [sec54HomogReactionCoeff_eq]; norm_num

end Benchmark54

end Papers.arxiv_2108_12942

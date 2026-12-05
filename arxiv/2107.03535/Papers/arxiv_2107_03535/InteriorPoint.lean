module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Matti Lassas, Salla-Maaria
   Latva-Äijö, Samuli Siltanen, Filippo Zanetti, "Material-separating regularizer for
   multi-energy X-ray tomography", arXiv:2107.03535, https://arxiv.org/abs/2107.03535, DOI:
   https://doi.org/10.1088/1361-6420/ac4427. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Interior-Point Method Formulation and Preconditioner for Dual-Energy Tomography

Formalization of Subsection 3.1 (interior-point method formulation) and the diagonal block
preconditioner / Schur complement solver of Subsection 3.2 from
`main.tex` (lines 616-699).

## Main declarations

- **Diagonal & vector helpers**: `onesVec`, `onesVec_def`,
  `Papers.arxiv_2107_03535.onesVec_apply`, `Papers.arxiv_2107_03535.dotProduct_onesVec`,
  `Papers.arxiv_2107_03535.diagonal_mulVec_onesVec`, `Papers.arxiv_2107_03535.invDiagMulDiag`,
  `Papers.arxiv_2107_03535.invDiagMulDiag_def`, `Papers.arxiv_2107_03535.invDiagMulDiag_apply`,
  `Papers.arxiv_2107_03535.isSymm_invDiagMulDiag`, `Papers.arxiv_2107_03535.posDef_invDiagMulDiag`,
  `inv_diagonal_mul_diagonal`, `inv_diagonal_mulVec`.
- **Barrier Lagrangian & KKT optimality**: `Papers.arxiv_2107_03535.barrierLagrangian`,
  `barrierLagrangian_def`, `barrierLagrangian_apply`,
  `Papers.arxiv_2107_03535.hasGradientAt_barrierLagrangian`,
  `Papers.arxiv_2107_03535.gradient_barrierLagrangian`,
  `Papers.arxiv_2107_03535.hasDerivAt_barrierLagrangian_update`,
  `Papers.arxiv_2107_03535.IsCentralPathPoint`, `Papers.arxiv_2107_03535.isCentralPathPoint_def`,
  `Papers.arxiv_2107_03535.isCentralPathPoint_iff`,
  `Papers.arxiv_2107_03535.isCentralPathPoint_iff_gradient_eq_zero`.
- **Newton system & normal equations**: `Papers.arxiv_2107_03535.newtonBlockMatrix`,
  `newtonBlockMatrix_def`, `newtonBlockMatrix_mulVec`,
  `Papers.arxiv_2107_03535.newtonSystem_iff_normalEquations`,
  `Papers.arxiv_2107_03535.newtonSystem_iff_coord`.
- **Neighborhood & stopping**: `Papers.arxiv_2107_03535.ipmComplementarity`,
  `ipmComplementarity_def`, `ipmComplementarity_pos`,
  `Papers.arxiv_2107_03535.ipmComplementarity_of_isCentralPathPoint`,
  `Papers.arxiv_2107_03535.ipmNeighborhood`, `Papers.arxiv_2107_03535.mem_ipmNeighborhood`,
  `Papers.arxiv_2107_03535.nonempty_ipmNeighborhood`,
  `ipmNeighborhood_empty_of_one_lt`, `ipmStopCriterion`,
  `Papers.arxiv_2107_03535.ipmStopCriterion_def`, `Papers.arxiv_2107_03535.ipmStopCriterion_iff`,
  `Papers.arxiv_2107_03535.ipmStopCriterion_of_isCentralPathPoint`.
- **Block preconditioner & Schur solver**: `Papers.arxiv_2107_03535.diagBlockMatrix`,
  `Papers.arxiv_2107_03535.diagBlockMatrix_def`,
  `Papers.arxiv_2107_03535.diagBlockMatrix_apply_zero_zero`,
  `Papers.arxiv_2107_03535.diagBlockMatrix_apply_zero_one`,
  `Papers.arxiv_2107_03535.diagBlockMatrix_apply_one_zero`,
  `Papers.arxiv_2107_03535.diagBlockMatrix_apply_one_one`,
  `isSymm_diagBlockMatrix`, `diagBlockMatrix_mulVec`,
  `preconditionerMatrix`, `preconditionerMatrix_def`,
  `Papers.arxiv_2107_03535.isSymm_preconditionerMatrix`,
  `Papers.arxiv_2107_03535.diagBlockMatrix_mulVec_iff_schur`,
  `Papers.arxiv_2107_03535.diagBlockMatrix_mulVec_iff_schur_diagonal`,
  `Papers.arxiv_2107_03535.diagBlockMatrix_mulVec_iff_schur_solve`,
  `Papers.arxiv_2107_03535.diagBlockMatrix_mulVec_iff_schur_solve_diagonal`.

## Source correspondence

Corresponds to `main.tex` (lines 616-699): Equation (20)
(`barrierLagrangian`, `hasGradientAt_barrierLagrangian`, `gradient_barrierLagrangian`),
lines 626-631 (`IsCentralPathPoint`, `isCentralPathPoint_iff_gradient_eq_zero`),
Equations (21)–(22) (`newtonBlockMatrix`,
`newtonSystem_iff_normalEquations`), Equations (23)–(24)
(`ipmComplementarity`, `ipmNeighborhood`, `ipmStopCriterion`), and Equation (25)
/ lines 684-698 (`diagBlockMatrix`, `preconditionerMatrix`, `diagBlockMatrix_mulVec_iff_schur*`).
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace Papers.arxiv_2107_03535

/-! ### 1. All-Ones Vector and Diagonal Scaling Helpers -/

section DiagonalHelpers

/-- All-ones vector on an index type `ι`. -/
def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := rfl

@[simp, grind =] theorem onesVec_apply (ι : Type*) (i : ι) : onesVec ι i = 1 := rfl

/-- Dot product against `onesVec ι` is the sum of coordinates. -/
theorem dotProduct_onesVec {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ onesVec ι = ∑ i, v i := by simp [dotProduct]

/-- Multiplying a diagonal matrix by `onesVec ι` recovers its diagonal vector. -/
theorem diagonal_mulVec_onesVec {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    Matrix.diagonal v *ᵥ onesVec ι = v := by
  ext i; rw [Matrix.mulVec_diagonal, onesVec_apply, mul_one]

/-- Diagonal scaling matrix `G⁻¹ S = diagonal (fun i ↦ s i / g i)`. -/
def invDiagMulDiag {ι : Type*} [DecidableEq ι] (g s : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ s i / g i

/-- Definitional unfolding of `invDiagMulDiag`. -/
theorem invDiagMulDiag_def {ι : Type*} [DecidableEq ι] (g s : ι → ℝ) :
    invDiagMulDiag g s = Matrix.diagonal fun i ↦ s i / g i := rfl

@[simp, grind =] theorem invDiagMulDiag_apply {ι : Type*} [DecidableEq ι] (g s : ι → ℝ)
    (i j : ι) : invDiagMulDiag g s i j = if i = j then s i / g i else 0 := rfl

/-- `invDiagMulDiag g s` is symmetric. -/
theorem isSymm_invDiagMulDiag {ι : Type*} [DecidableEq ι] (g s : ι → ℝ) :
    (invDiagMulDiag g s).IsSymm := by rw [invDiagMulDiag_def]; exact Matrix.isSymm_diagonal _

/-- `invDiagMulDiag g s` is positive definite when `g` and `s` are coordinatewise positive. -/
theorem posDef_invDiagMulDiag {ι : Type*} [DecidableEq ι] {g s : ι → ℝ}
    (hg : ∀ i, 0 < g i) (hs : ∀ i, 0 < s i) : (invDiagMulDiag g s).PosDef := by
  rw [invDiagMulDiag_def, Matrix.posDef_diagonal_iff]; exact fun i ↦ div_pos (hs i) (hg i)

private lemma inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℝ}
    (hg : ∀ i, g i ≠ 0) : (Matrix.diagonal g)⁻¹ = Matrix.diagonal (fun i ↦ (g i)⁻¹) := by
  apply Matrix.inv_eq_right_inv; rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i; exact mul_inv_cancel₀ (hg i)

private lemma diagonal_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    Matrix.diagonal d ^ 2 = Matrix.diagonal (fun i ↦ d i ^ 2) := by
  rw [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext i; rw [sq]

/-- Product identity `(Matrix.diagonal g)⁻¹ * Matrix.diagonal s = invDiagMulDiag g s` when all
entries of `g` are nonzero. -/
theorem inv_diagonal_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℝ}
    (hg : ∀ i, g i ≠ 0) (s : ι → ℝ) :
    (Matrix.diagonal g)⁻¹ * Matrix.diagonal s = invDiagMulDiag g s := by
  rw [inv_diagonal_of_ne_zero hg, Matrix.diagonal_mul_diagonal, invDiagMulDiag_def]
  congr 1; ext i; rw [inv_mul_eq_div]

/-- Action of `(Matrix.diagonal g)⁻¹` on a vector `v` when all entries of `g` are nonzero. -/
theorem inv_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℝ}
    (hg : ∀ i, g i ≠ 0) (v : ι → ℝ) : (Matrix.diagonal g)⁻¹ *ᵥ v = fun i ↦ v i / g i := by
  rw [inv_diagonal_of_ne_zero hg]; ext i; rw [Matrix.mulVec_diagonal, inv_mul_eq_div]

end DiagonalHelpers

/-! ### 2. Logarithmic Barrier Lagrangian, Gradient, and KKT Optimality -/

section BarrierLagrangian

open InnerProductSpace

/-- Logarithmic barrier Lagrangian
`L(g, μ) = (1 / 2) * gᵀ Q g - (Aᵀ m)ᵀ g - μ * ∑ i, log (g i)`. -/
def barrierLagrangian {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (Atm : ι → ℝ) (μ : ℝ)
    (g : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * (g.ofLp ⬝ᵥ (Q *ᵥ g.ofLp)) - Atm ⬝ᵥ g.ofLp - μ * ∑ i : ι, Real.log (g i)

/-- Definitional unfolding of `barrierLagrangian`. -/
theorem barrierLagrangian_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (Atm : ι → ℝ) (μ : ℝ) :
    barrierLagrangian Q Atm μ = fun g ↦
      (1 / 2 : ℝ) * (g.ofLp ⬝ᵥ (Q *ᵥ g.ofLp)) - Atm ⬝ᵥ g.ofLp - μ * ∑ i : ι, Real.log (g i) :=
  rfl

/-- Evaluation of `barrierLagrangian` at `WithLp.toLp 2 g`. -/
theorem barrierLagrangian_apply {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (Atm : ι → ℝ) (μ : ℝ)
    (g : ι → ℝ) :
    barrierLagrangian Q Atm μ (WithLp.toLp 2 g) =
      (1 / 2 : ℝ) * (g ⬝ᵥ (Q *ᵥ g)) - Atm ⬝ᵥ g - μ * ∑ i : ι, Real.log (g i) := rfl

private lemma hasFDerivAt_coord {ι : Type*} [Finite ι] (g : EuclideanSpace ℝ ι) (i : ι) :
    HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ x i) (EuclideanSpace.proj (𝕜 := ℝ) i) g :=
  PiLp.hasFDerivAt_apply 2 g i

private lemma hasFDerivAt_quadForm {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (g : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)))
      (toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 (Q *ᵥ g.ofLp))) g := by
  have hrow : ∀ i : ι, HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ (Q *ᵥ x.ofLp) i)
      (∑ j : ι, Q i j • EuclideanSpace.proj (𝕜 := ℝ) j) g := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_coord g j).const_mul (Q i j)
  have hdot : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp))
      (∑ i : ι, (g i • (∑ j : ι, Q i j • EuclideanSpace.proj (𝕜 := ℝ) j) +
        (Q *ᵥ g.ofLp) i • EuclideanSpace.proj (𝕜 := ℝ) i)) g := by
    simpa [dotProduct] using HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_coord g i).mul (hrow i)
  convert hdot.const_mul (1 / 2 : ℝ) using 1
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_add, Pi.add_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hsym : ∑ i : ι, g i * ∑ j : ι, Q i j * v j = ∑ i : ι, (Q *ᵥ g.ofLp) i * v i := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hQ.apply j i]; ring
  have hcomm : v.ofLp ⬝ᵥ (Q *ᵥ g.ofLp) = ∑ i : ι, (Q *ᵥ g.ofLp) i * v i := by
    simp [dotProduct, mul_comm]
  rw [Finset.sum_add_distrib, hsym, hcomm]; ring

/-- Gradient of the logarithmic barrier Lagrangian `barrierLagrangian Q Atm μ` for symmetric `Q`
at any strictly positive iterate `g`. -/
theorem hasGradientAt_barrierLagrangian {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (Atm : ι → ℝ) (μ : ℝ) {g : EuclideanSpace ℝ ι} (hg : ∀ i, 0 < g i) :
    HasGradientAt (barrierLagrangian Q Atm μ)
      (WithLp.toLp 2 (Q *ᵥ g.ofLp - Atm - μ • fun i ↦ (g i)⁻¹)) g := by
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ Atm ⬝ᵥ x.ofLp)
      (toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 Atm)) g := by
    have hfun : (fun x : EuclideanSpace ℝ ι ↦ Atm ⬝ᵥ x.ofLp) =
        toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 Atm) := by
      ext x; simp [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hfun]; exact ContinuousLinearMap.hasFDerivAt _
  have hbar : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ μ * ∑ i : ι, Real.log (x i))
      (μ • ∑ i : ι, (g i)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) g :=
    (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_coord g i).log (hg i).ne').const_mul μ
  have htot := ((hasFDerivAt_quadForm hQ g).sub hlin).sub hbar
  rw [hasGradientAt_iff_hasFDerivAt, barrierLagrangian_def]
  convert htot using 1
  ext v
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, EuclideanSpace.coe_proj, smul_eq_mul, toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hsum : ∑ i : ι, v i * ((Q *ᵥ g.ofLp) i - Atm i - μ * (g i)⁻¹) =
      (∑ i : ι, v i * (Q *ᵥ g.ofLp) i) - (∑ i : ι, v i * Atm i) -
        μ * ∑ i : ι, (g i)⁻¹ * v i := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]

/-- Explicit value of `gradient (barrierLagrangian Q Atm μ)` for symmetric `Q` and strictly positive
`g`. -/
theorem gradient_barrierLagrangian {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (Atm : ι → ℝ) (μ : ℝ) {g : EuclideanSpace ℝ ι} (hg : ∀ i, 0 < g i) :
    gradient (barrierLagrangian Q Atm μ) g =
      WithLp.toLp 2 (Q *ᵥ g.ofLp - Atm - μ • fun i ↦ (g i)⁻¹) :=
  (hasGradientAt_barrierLagrangian hQ Atm μ hg).gradient

/-- Coordinatewise derivative of `barrierLagrangian Q Atm μ` along coordinate `i` via
`Function.update`. -/
theorem hasDerivAt_barrierLagrangian_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (Atm : ι → ℝ) (μ : ℝ) {g : ι → ℝ} (hg : ∀ j, 0 < g j)
    (i : ι) :
    HasDerivAt
      (fun t ↦ barrierLagrangian Q Atm μ (WithLp.toLp 2 (Function.update g i t)))
      ((Q *ᵥ g) i - Atm i - μ * (g i)⁻¹) (g i) := by
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ WithLp.toLp 2 (Function.update g i t)
  have hγ_eq : γ = fun t ↦ WithLp.toLp 2 g + (t - g i) • EuclideanSpace.single i (1 : ℝ) := by
    ext t j; by_cases hji : j = i <;> simp [γ, hji]
  have hγ : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) (g i) := by
    rw [hγ_eq]
    simpa using (((hasDerivAt_id (g i)).sub_const (g i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add (WithLp.toLp 2 g)
  have hgrad := (hasGradientAt_barrierLagrangian hQ Atm μ (g := WithLp.toLp 2 g) hg).hasFDerivAt
  have hval : γ (g i) = WithLp.toLp 2 g := by ext j; simp [γ]
  simpa only [Function.comp_def, γ, toDual_apply_apply, EuclideanSpace.inner_single_right,
    WithLp.ofLp_toLp, starRingEnd_apply, star_trivial, one_mul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] using hgrad.comp_hasDerivAt_of_eq (g i) hγ hval.symm

/-- KKT central-path optimality conditions for the dual-energy tomography QP:
`0 < g`, `0 < s`, `Q *ᵥ g - s = Atm`, and `(G * S) *ᵥ e = μ • e`. -/
def IsCentralPathPoint {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (Atm : ι → ℝ) (μ : ℝ) (g s : ι → ℝ) : Prop :=
  (∀ i, 0 < g i) ∧ (∀ i, 0 < s i) ∧ Q *ᵥ g - s = Atm ∧
    (Matrix.diagonal g * Matrix.diagonal s) *ᵥ onesVec ι = μ • onesVec ι

/-- Definitional unfolding of `IsCentralPathPoint`. -/
theorem isCentralPathPoint_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (Atm : ι → ℝ) (μ : ℝ) (g s : ι → ℝ) :
    IsCentralPathPoint Q Atm μ g s =
      ((∀ i, 0 < g i) ∧ (∀ i, 0 < s i) ∧ Q *ᵥ g - s = Atm ∧
        (Matrix.diagonal g * Matrix.diagonal s) *ᵥ onesVec ι = μ • onesVec ι) := rfl

@[simp, grind =] theorem isCentralPathPoint_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {Atm : ι → ℝ} {μ : ℝ} {g s : ι → ℝ} :
    IsCentralPathPoint Q Atm μ g s ↔
      (∀ i, 0 < g i) ∧ (∀ i, 0 < s i) ∧ Q *ᵥ g - s = Atm ∧
        (Matrix.diagonal g * Matrix.diagonal s) *ᵥ onesVec ι = μ • onesVec ι := Iff.rfl

/-- Characterization of central-path KKT points (`0 < μ`, symmetric `Q`) as stationary points of
`barrierLagrangian Q Atm μ` with `s = fun i ↦ μ / g i`. -/
theorem isCentralPathPoint_iff_gradient_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (Atm : ι → ℝ) {μ : ℝ} (hμ : 0 < μ) (g s : ι → ℝ) :
    IsCentralPathPoint Q Atm μ g s ↔
      (∀ i, 0 < g i) ∧ (s = fun i ↦ μ / g i) ∧
        gradient (barrierLagrangian Q Atm μ) (WithLp.toLp 2 g) = 0 := by
  rw [isCentralPathPoint_iff]
  constructor
  · rintro ⟨hg, -, hdual, hcomp⟩
    have hs : s = fun i ↦ μ / g i := by
      ext i; have hi := congrFun hcomp i
      rw [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal] at hi
      simp only [onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul] at hi
      exact eq_div_of_mul_eq (hg i).ne' (mul_comm (s i) (g i) ▸ hi)
    refine ⟨hg, hs, ?_⟩
    rw [gradient_barrierLagrangian hQ Atm μ hg]
    ext i
    have hdi := congrFun hdual i; have hsi := congrFun hs i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.zero_apply] at hdi ⊢
    rw [hsi, div_eq_mul_inv] at hdi; linarith
  · rintro ⟨hg, hs, hgrad⟩
    rw [gradient_barrierLagrangian hQ Atm μ hg] at hgrad
    refine ⟨hg, fun i ↦ hs ▸ div_pos hμ (hg i), ?_, ?_⟩
    · ext i
      have hi := congrFun (congrArg WithLp.ofLp hgrad) i; have hsi := congrFun hs i
      simp only [WithLp.ofLp_zero, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      rw [hsi, div_eq_mul_inv]; linarith
    · ext i; have hsi := congrFun hs i
      rw [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
      simp only [onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul]
      rw [hsi, mul_div_cancel₀ _ (hg i).ne']

end BarrierLagrangian

/-! ### 3. Newton System and Normal Equations -/

section NewtonSystem

/-- Primal-dual Newton block matrix `[[Q, -I], [S, G]]`. -/
def newtonBlockMatrix {ι : Type*} [DecidableEq ι] (Q : Matrix ι ι ℝ) (g s : ι → ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks Q (-1) (Matrix.diagonal s) (Matrix.diagonal g)

/-- Definitional unfolding of `newtonBlockMatrix`. -/
theorem newtonBlockMatrix_def {ι : Type*} [DecidableEq ι] (Q : Matrix ι ι ℝ) (g s : ι → ℝ) :
    newtonBlockMatrix Q g s =
      Matrix.fromBlocks Q (-1) (Matrix.diagonal s) (Matrix.diagonal g) := rfl

/-- Action of `newtonBlockMatrix Q g s` on `Sum.elim dg ds`. -/
theorem newtonBlockMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (g s dg ds : ι → ℝ) :
    newtonBlockMatrix Q g s *ᵥ Sum.elim dg ds =
      Sum.elim (Q *ᵥ dg - ds) (Matrix.diagonal s *ᵥ dg + Matrix.diagonal g *ᵥ ds) := by
  rw [newtonBlockMatrix_def, Matrix.fromBlocks_mulVec,
    show Sum.elim dg ds ∘ Sum.inl = dg from rfl, show Sum.elim dg ds ∘ Sum.inr = ds from rfl,
    Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg]

private lemma sum_elim_eq_iff {α₁ α₂ β : Type*} {f₁ g₁ : α₁ → β} {f₂ g₂ : α₂ → β} :
    Sum.elim f₁ f₂ = Sum.elim g₁ g₂ ↔ f₁ = g₁ ∧ f₂ = g₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- Equivalence between the unreduced primal-dual Newton system and the normal equations
`(Q + G⁻¹ S) Δg = r₁ + G⁻¹ r₂` together with `Δs = G⁻¹ (r₂ - S Δg)`. -/
theorem newtonSystem_iff_normalEquations {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {g : ι → ℝ} (hg : ∀ i, g i ≠ 0) (s dg ds r₁ r₂ : ι → ℝ) :
    newtonBlockMatrix Q g s *ᵥ Sum.elim dg ds = Sum.elim r₁ r₂ ↔
      (Q + invDiagMulDiag g s) *ᵥ dg = r₁ + (Matrix.diagonal g)⁻¹ *ᵥ r₂ ∧
        ds = (Matrix.diagonal g)⁻¹ *ᵥ (r₂ - Matrix.diagonal s *ᵥ dg) := by
  rw [newtonBlockMatrix_mulVec, sum_elim_eq_iff]
  have hds_equiv : Matrix.diagonal s *ᵥ dg + Matrix.diagonal g *ᵥ ds = r₂ ↔
      ds = (Matrix.diagonal g)⁻¹ *ᵥ (r₂ - Matrix.diagonal s *ᵥ dg) := by
    rw [inv_diagonal_mulVec hg]
    simp only [funext_iff, Pi.add_apply, Matrix.mulVec_diagonal, Pi.sub_apply]
    refine forall_congr' fun i ↦ ?_
    have hgi : g i ≠ 0 := hg i
    exact ⟨fun h ↦ by field_simp; linarith, fun h ↦ by field_simp at h; linarith⟩
  have hnorm_calc : Q *ᵥ dg - (Matrix.diagonal g)⁻¹ *ᵥ (r₂ - Matrix.diagonal s *ᵥ dg) =
      (Q + invDiagMulDiag g s) *ᵥ dg - (Matrix.diagonal g)⁻¹ *ᵥ r₂ := by
    rw [Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.mulVec_mulVec, inv_diagonal_mul_diagonal hg s]
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  constructor
  · rintro ⟨h1, h2⟩
    have hds := hds_equiv.mp h2
    rw [hds, hnorm_calc, sub_eq_iff_eq_add] at h1; exact ⟨h1, hds⟩
  · rintro ⟨hn, hds⟩
    refine ⟨?_, hds_equiv.mpr hds⟩
    rw [hds, hnorm_calc, hn, add_sub_cancel_right]

/-- Coordinatewise equivalence between the unreduced Newton system `(Q *ᵥ dg - ds = r₁ ∧ ...)`
and the normal-equations formulation. -/
theorem newtonSystem_iff_coord {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} {g : ι → ℝ} (hg : ∀ i, g i ≠ 0) (s dg ds r₁ r₂ : ι → ℝ) :
    (Q *ᵥ dg - ds = r₁ ∧ ∀ i, s i * dg i + g i * ds i = r₂ i) ↔
      (∀ i, (Q *ᵥ dg) i + (s i / g i) * dg i = r₁ i + r₂ i / g i) ∧
        ∀ i, ds i = (r₂ i - s i * dg i) / g i := by
  classical
  have hbase : newtonBlockMatrix Q g s *ᵥ Sum.elim dg ds = Sum.elim r₁ r₂ ↔
      Q *ᵥ dg - ds = r₁ ∧ ∀ i, s i * dg i + g i * ds i = r₂ i := by
    rw [newtonBlockMatrix_mulVec, sum_elim_eq_iff]
    simp only [funext_iff, Pi.add_apply, Matrix.mulVec_diagonal]
  have hnorm : ((Q + invDiagMulDiag g s) *ᵥ dg = r₁ + (Matrix.diagonal g)⁻¹ *ᵥ r₂ ∧
      ds = (Matrix.diagonal g)⁻¹ *ᵥ (r₂ - Matrix.diagonal s *ᵥ dg)) ↔
      (∀ i, (Q *ᵥ dg) i + (s i / g i) * dg i = r₁ i + r₂ i / g i) ∧
        ∀ i, ds i = (r₂ i - s i * dg i) / g i := by
    rw [Matrix.add_mulVec, invDiagMulDiag_def, inv_diagonal_mulVec hg, inv_diagonal_mulVec hg]
    simp only [funext_iff, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal]
  exact hbase.symm.trans ((newtonSystem_iff_normalEquations hg s dg ds r₁ r₂).trans hnorm)

end NewtonSystem

/-! ### 4. Complementarity Measure, Symmetric Neighborhood, and Stopping Criterion -/

section NeighborhoodAndStop

/-- Average complementarity measure `(g ⬝ᵥ s) / card ι`. -/
def ipmComplementarity {ι : Type*} [Fintype ι] (g s : ι → ℝ) : ℝ := (g ⬝ᵥ s) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `ipmComplementarity`. -/
theorem ipmComplementarity_def {ι : Type*} [Fintype ι] (g s : ι → ℝ) :
    ipmComplementarity g s = (g ⬝ᵥ s) / (Fintype.card ι : ℝ) := rfl

/-- `ipmComplementarity g s` is strictly positive on nonempty index types when `g` and `s` are
coordinatewise positive. -/
theorem ipmComplementarity_pos {ι : Type*} [Fintype ι] [Nonempty ι] {g s : ι → ℝ}
    (hg : ∀ i, 0 < g i) (hs : ∀ i, 0 < s i) : 0 < ipmComplementarity g s := by
  rw [ipmComplementarity_def]
  exact div_pos (Finset.sum_pos (fun i _ ↦ mul_pos (hg i) (hs i)) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- On nonempty index types, any central-path point with parameter `μ` has complementarity
`ipmComplementarity g s = μ`. -/
theorem ipmComplementarity_of_isCentralPathPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Q : Matrix ι ι ℝ} {Atm : ι → ℝ} {μ : ℝ} {g s : ι → ℝ}
    (hcp : IsCentralPathPoint Q Atm μ g s) : ipmComplementarity g s = μ := by
  rw [ipmComplementarity_def]
  have hprod : ∀ i : ι, g i * s i = μ := fun i ↦ by
    have hi := congrFun hcp.2.2.2 i
    rw [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal] at hi
    simpa [onesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul] using hi
  have hsum : g ⬝ᵥ s = (Fintype.card ι : ℝ) * μ := by simp [dotProduct, hprod]
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Symmetric central-path neighborhood
`N(γ, μ) = {(g, s) | g > 0 ∧ s > 0 ∧ ∀ i, γ * μ ≤ g i * s i ≤ μ / γ}`. -/
def ipmNeighborhood {ι : Type*} (γ μ : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i) ∧ ∀ i, γ * μ ≤ p.1 i * p.2 i ∧ p.1 i * p.2 i ≤ μ / γ}

@[simp, grind =] theorem mem_ipmNeighborhood {ι : Type*} {γ μ : ℝ} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ ipmNeighborhood γ μ ↔
      (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i) ∧
        ∀ i, γ * μ ≤ p.1 i * p.2 i ∧ p.1 i * p.2 i ≤ μ / γ := Iff.rfl

/-- `ipmNeighborhood γ μ` is nonempty whenever `0 < γ ≤ 1` and `0 < μ`. -/
theorem nonempty_ipmNeighborhood {ι : Type*} {γ μ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hμ : 0 < μ) : (ipmNeighborhood (ι := ι) γ μ).Nonempty := by
  refine ⟨(fun _ ↦ 1, fun _ ↦ μ), ?_⟩
  rw [mem_ipmNeighborhood]
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ hμ, fun _ ↦ ⟨?_, ?_⟩⟩
  · simpa using mul_le_mul_of_nonneg_right hγ1 hμ.le
  · rw [one_mul, le_div_iff₀ hγ0]; exact mul_le_of_le_one_right hμ.le hγ1

/-- `ipmNeighborhood γ μ` is empty on nonempty index types when `1 < γ` and `0 < μ`. -/
theorem ipmNeighborhood_empty_of_one_lt {ι : Type*} [Nonempty ι] {γ μ : ℝ}
    (hγ : 1 < γ) (hμ : 0 < μ) : ipmNeighborhood (ι := ι) γ μ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp; rw [mem_ipmNeighborhood] at hp; obtain ⟨i⟩ := ‹Nonempty ι›
  have hbound : γ * μ ≤ μ / γ := (hp.2.2 i).1.trans (hp.2.2 i).2
  rw [le_div_iff₀ (zero_lt_one.trans hγ)] at hbound
  have hsq : γ * γ ≤ 1 := by nlinarith
  nlinarith

/-- IPM stopping criterion: `Atm ≠ 0`, normalized dual residual norm `< tol`, and `μ < tol`. -/
def ipmStopCriterion {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (Atm g s : ι → ℝ)
    (μ tol : ℝ) : Prop :=
  Atm ≠ 0 ∧ ‖WithLp.toLp 2 (Atm - Q *ᵥ g + s)‖ / ‖WithLp.toLp 2 Atm‖ < tol ∧ μ < tol

/-- Definitional unfolding of `ipmStopCriterion`. -/
theorem ipmStopCriterion_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (Atm g s : ι → ℝ)
    (μ tol : ℝ) :
    ipmStopCriterion Q Atm g s μ tol =
      (Atm ≠ 0 ∧ ‖WithLp.toLp 2 (Atm - Q *ᵥ g + s)‖ / ‖WithLp.toLp 2 Atm‖ < tol ∧ μ < tol) := rfl

@[simp, grind =] theorem ipmStopCriterion_iff {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    {Atm g s : ι → ℝ} {μ tol : ℝ} :
    ipmStopCriterion Q Atm g s μ tol ↔
      Atm ≠ 0 ∧ ‖WithLp.toLp 2 (Atm - Q *ᵥ g + s)‖ / ‖WithLp.toLp 2 Atm‖ < tol ∧ μ < tol := Iff.rfl

/-- Any central-path point with `Atm ≠ 0`, `0 < tol`, and `μ < tol` satisfies `ipmStopCriterion`. -/
theorem ipmStopCriterion_of_isCentralPathPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {Atm g s : ι → ℝ} {μ tol : ℝ}
    (hcp : IsCentralPathPoint Q Atm μ g s) (hAtm : Atm ≠ 0) (htol : 0 < tol)
    (hμ : μ < tol) : ipmStopCriterion Q Atm g s μ tol := by
  rw [ipmStopCriterion_iff]
  have hres : Atm - Q *ᵥ g + s = 0 := by
    ext i; have hi := congrFun hcp.2.2.1 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith
  refine ⟨hAtm, ?_, hμ⟩
  rw [hres, WithLp.toLp_zero, norm_zero, zero_div]; exact htol

end NeighborhoodAndStop

/-! ### 5. Block Diagonal Preconditioner and Schur Complement Solver -/

section Preconditioner

/-- `2 × 2` block matrix on `Fin 2 × ιN` whose blocks `(0,0)`, `(0,1)=(1,0)`, `(1,1)` are
diagonal matrices with entries `d11`, `d12`, `d22`. -/
def diagBlockMatrix {ιN : Type*} [DecidableEq ιN] (d11 d12 d22 : ιN → ℝ) :
    Matrix (Fin 2 × ιN) (Fin 2 × ιN) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then
    Fin.cases (Fin.cases (d11 p.2) (fun _ ↦ d12 p.2) q.1)
      (fun _ ↦ Fin.cases (d12 p.2) (fun _ ↦ d22 p.2) q.1) p.1 else 0

/-- Definitional unfolding of `diagBlockMatrix`. -/
theorem diagBlockMatrix_def {ιN : Type*} [DecidableEq ιN] (d11 d12 d22 : ιN → ℝ) :
    diagBlockMatrix d11 d12 d22 = Matrix.of fun p q ↦ if p.2 = q.2 then
      Fin.cases (Fin.cases (d11 p.2) (fun _ ↦ d12 p.2) q.1)
        (fun _ ↦ Fin.cases (d12 p.2) (fun _ ↦ d22 p.2) q.1) p.1 else 0 := rfl

@[simp, grind =] theorem diagBlockMatrix_apply_zero_zero {ιN : Type*} [DecidableEq ιN]
    (d11 d12 d22 : ιN → ℝ) (i j : ιN) :
    diagBlockMatrix d11 d12 d22 (0, i) (0, j) = if i = j then d11 i else 0 := rfl

@[simp, grind =] theorem diagBlockMatrix_apply_zero_one {ιN : Type*} [DecidableEq ιN]
    (d11 d12 d22 : ιN → ℝ) (i j : ιN) :
    diagBlockMatrix d11 d12 d22 (0, i) (1, j) = if i = j then d12 i else 0 := rfl

@[simp, grind =] theorem diagBlockMatrix_apply_one_zero {ιN : Type*} [DecidableEq ιN]
    (d11 d12 d22 : ιN → ℝ) (i j : ιN) :
    diagBlockMatrix d11 d12 d22 (1, i) (0, j) = if i = j then d12 i else 0 := rfl

@[simp, grind =] theorem diagBlockMatrix_apply_one_one {ιN : Type*} [DecidableEq ιN]
    (d11 d12 d22 : ιN → ℝ) (i j : ιN) :
    diagBlockMatrix d11 d12 d22 (1, i) (1, j) = if i = j then d22 i else 0 := rfl

/-- `diagBlockMatrix d11 d12 d22` is symmetric. -/
theorem isSymm_diagBlockMatrix {ιN : Type*} [DecidableEq ιN] (d11 d12 d22 : ιN → ℝ) :
    (diagBlockMatrix d11 d12 d22).IsSymm := by
  refine Matrix.IsSymm.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  by_cases hij : i = j
  · subst hij; fin_cases a <;> fin_cases b <;> simp
  · fin_cases a <;> fin_cases b <;> simp [hij, Ne.symm hij]

/-- Action of `diagBlockMatrix d11 d12 d22` on a vector `x : Fin 2 × ιN → ℝ`. -/
theorem diagBlockMatrix_mulVec {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (d11 d12 d22 : ιN → ℝ) (x : Fin 2 × ιN → ℝ) :
    diagBlockMatrix d11 d12 d22 *ᵥ x = fun p ↦
      Fin.cases (d11 p.2 * x (0, p.2) + d12 p.2 * x (1, p.2))
        (fun _ ↦ d12 p.2 * x (0, p.2) + d22 p.2 * x (1, p.2)) p.1 := by
  ext ⟨a, i⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a
  · simp [ite_mul]
  · simp only [Fin.mk_one, Fin.isValue, diagBlockMatrix_apply_one_zero,
      diagBlockMatrix_apply_one_one, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; rfl

/-- Block diagonal preconditioner `P` approximating `Q₁ + Q₂ + G⁻¹ S` using diagonal estimates
`ρL` and `ρH` of `(A^L)ᵀ A^L` and `(A^H)ᵀ A^H`. -/
def preconditionerMatrix {ιN : Type*} [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH : ℝ)
    (g s : Fin 2 × ιN → ℝ) : Matrix (Fin 2 × ιN) (Fin 2 × ιN) ℝ :=
  diagBlockMatrix (fun i ↦ c₁₁ ^ 2 * ρL + c₂₁ ^ 2 * ρH + α + s (0, i) / g (0, i))
    (fun _ ↦ c₁₁ * c₁₂ * ρL + c₂₁ * c₂₂ * ρH + β)
    (fun i ↦ c₁₂ ^ 2 * ρL + c₂₂ ^ 2 * ρH + α + s (1, i) / g (1, i))

/-- Definitional unfolding of `preconditionerMatrix`. -/
theorem preconditionerMatrix_def {ιN : Type*} [DecidableEq ιN] (c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH : ℝ)
    (g s : Fin 2 × ιN → ℝ) :
    preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s =
      diagBlockMatrix (fun i ↦ c₁₁ ^ 2 * ρL + c₂₁ ^ 2 * ρH + α + s (0, i) / g (0, i))
        (fun _ ↦ c₁₁ * c₁₂ * ρL + c₂₁ * c₂₂ * ρH + β)
        (fun i ↦ c₁₂ ^ 2 * ρL + c₂₂ ^ 2 * ρH + α + s (1, i) / g (1, i)) := rfl

/-- `preconditionerMatrix` is symmetric. -/
theorem isSymm_preconditionerMatrix {ιN : Type*} [DecidableEq ιN]
    (c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH : ℝ) (g s : Fin 2 × ιN → ℝ) :
    (preconditionerMatrix c₁₁ c₁₂ c₂₁ c₂₂ α β ρL ρH g s).IsSymm := by
  rw [preconditionerMatrix_def]; exact isSymm_diagBlockMatrix _ _ _

private lemma diagBlockMatrix_mulVec_cases_iff {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (d11 d12 d22 x₁ x₂ y₁ y₂ : ιN → ℝ) :
    diagBlockMatrix d11 d12 d22 *ᵥ (fun p ↦ Fin.cases (x₁ p.2) (fun _ ↦ x₂ p.2) p.1) =
        (fun p ↦ Fin.cases (y₁ p.2) (fun _ ↦ y₂ p.2) p.1) ↔
      ∀ i, d11 i * x₁ i + d12 i * x₂ i = y₁ i ∧ d12 i * x₁ i + d22 i * x₂ i = y₂ i := by
  rw [diagBlockMatrix_mulVec]
  exact ⟨fun h i ↦ ⟨congrFun h (0, i), congrFun h (1, i)⟩,
    fun h ↦ by ext ⟨a, i⟩; fin_cases a <;> [exact (h i).1; exact (h i).2]⟩

/-- Schur complement solver equivalence for `diagBlockMatrix d11 d12 d22`: under
`∀ i, d11 i ≠ 0`, solving the `2 × 2` block system is equivalent to the diagonal Schur complement
equation and back-substitution for `x₁`. -/
theorem diagBlockMatrix_mulVec_iff_schur {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    {d11 d12 d22 : ιN → ℝ} (hd11 : ∀ i, d11 i ≠ 0) (x₁ x₂ y₁ y₂ : ιN → ℝ) :
    diagBlockMatrix d11 d12 d22 *ᵥ (fun p ↦ Fin.cases (x₁ p.2) (fun _ ↦ x₂ p.2) p.1) =
        (fun p ↦ Fin.cases (y₁ p.2) (fun _ ↦ y₂ p.2) p.1) ↔
      ∀ i, (d22 i - d12 i ^ 2 / d11 i) * x₂ i = y₂ i - (d12 i / d11 i) * y₁ i ∧
        x₁ i = (y₁ i - d12 i * x₂ i) / d11 i := by
  rw [diagBlockMatrix_mulVec_cases_iff]
  refine forall_congr' fun i ↦ ?_
  have hd : d11 i ≠ 0 := hd11 i
  constructor
  · rintro ⟨h1, h2⟩
    have hx1 : x₁ i = (y₁ i - d12 i * x₂ i) / d11 i := by field_simp; linarith
    refine ⟨?_, hx1⟩; rw [hx1] at h2; field_simp at h2 ⊢; linarith
  · rintro ⟨hs, hx1⟩
    exact ⟨by field_simp at hx1; linarith, by rw [hx1]; field_simp at hs ⊢; linarith⟩

/-- Matrix `diagonal` form of the Schur complement solver equivalence for
`diagBlockMatrix d11 d12 d22`. -/
theorem diagBlockMatrix_mulVec_iff_schur_diagonal {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    {d11 d12 d22 : ιN → ℝ} (hd11 : ∀ i, d11 i ≠ 0) (x₁ x₂ y₁ y₂ : ιN → ℝ) :
    diagBlockMatrix d11 d12 d22 *ᵥ (fun p ↦ Fin.cases (x₁ p.2) (fun _ ↦ x₂ p.2) p.1) =
        (fun p ↦ Fin.cases (y₁ p.2) (fun _ ↦ y₂ p.2) p.1) ↔
      (Matrix.diagonal d22 - Matrix.diagonal d12 ^ 2 * (Matrix.diagonal d11)⁻¹) *ᵥ x₂ =
          y₂ - (Matrix.diagonal d12 * (Matrix.diagonal d11)⁻¹) *ᵥ y₁ ∧
        x₁ = (Matrix.diagonal d11)⁻¹ *ᵥ (y₁ - Matrix.diagonal d12 *ᵥ x₂) := by
  rw [diagBlockMatrix_mulVec_iff_schur hd11, forall_and, inv_diagonal_of_ne_zero hd11,
    diagonal_sq_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.sub_mulVec]
  simp only [funext_iff, Pi.sub_apply, Matrix.mulVec_diagonal]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
  · constructor <;> intro h <;> field_simp [hd11 i] at h ⊢ <;> linarith
  · simp [div_eq_inv_mul]

/-- Explicit solved Schur complement formula under both `∀ i, d11 i ≠ 0` and
`∀ i, d22 i - d12 i ^ 2 / d11 i ≠ 0`. -/
theorem diagBlockMatrix_mulVec_iff_schur_solve {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    {d11 d12 d22 : ιN → ℝ} (hd11 : ∀ i, d11 i ≠ 0)
    (hschur : ∀ i, d22 i - d12 i ^ 2 / d11 i ≠ 0) (x₁ x₂ y₁ y₂ : ιN → ℝ) :
    diagBlockMatrix d11 d12 d22 *ᵥ (fun p ↦ Fin.cases (x₁ p.2) (fun _ ↦ x₂ p.2) p.1) =
        (fun p ↦ Fin.cases (y₁ p.2) (fun _ ↦ y₂ p.2) p.1) ↔
      ∀ i, x₂ i = (y₂ i - (d12 i / d11 i) * y₁ i) / (d22 i - d12 i ^ 2 / d11 i) ∧
        x₁ i = (y₁ i - d12 i * x₂ i) / d11 i := by
  rw [diagBlockMatrix_mulVec_iff_schur hd11]
  refine forall_congr' fun i ↦ and_congr ?_ Iff.rfl
  exact mul_comm (d22 i - d12 i ^ 2 / d11 i) (x₂ i) ▸ (eq_div_iff (hschur i)).symm

/-- Matrix `diagonal` form of the explicit Schur complement solution under `∀ i, d11 i ≠ 0` and
`∀ i, d22 i - d12 i ^ 2 / d11 i ≠ 0`. -/
theorem diagBlockMatrix_mulVec_iff_schur_solve_diagonal {ιN : Type*} [Fintype ιN]
    [DecidableEq ιN] {d11 d12 d22 : ιN → ℝ} (hd11 : ∀ i, d11 i ≠ 0)
    (hschur : ∀ i, d22 i - d12 i ^ 2 / d11 i ≠ 0) (x₁ x₂ y₁ y₂ : ιN → ℝ) :
    diagBlockMatrix d11 d12 d22 *ᵥ (fun p ↦ Fin.cases (x₁ p.2) (fun _ ↦ x₂ p.2) p.1) =
        (fun p ↦ Fin.cases (y₁ p.2) (fun _ ↦ y₂ p.2) p.1) ↔
      x₂ = (Matrix.diagonal d22 - Matrix.diagonal d12 ^ 2 * (Matrix.diagonal d11)⁻¹)⁻¹ *ᵥ
          (y₂ - (Matrix.diagonal d12 * (Matrix.diagonal d11)⁻¹) *ᵥ y₁) ∧
        x₁ = (Matrix.diagonal d11)⁻¹ *ᵥ (y₁ - Matrix.diagonal d12 *ᵥ x₂) := by
  rw [diagBlockMatrix_mulVec_iff_schur_diagonal hd11]
  have hsub : Matrix.diagonal d22 - Matrix.diagonal d12 ^ 2 * (Matrix.diagonal d11)⁻¹ =
      Matrix.diagonal fun i ↦ d22 i - d12 i ^ 2 / d11 i := by
    rw [inv_diagonal_of_ne_zero hd11, diagonal_sq_eq, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, div_eq_mul_inv]
  rw [hsub, inv_diagonal_of_ne_zero hschur]
  refine and_congr ?_ Iff.rfl
  simp only [funext_iff, Matrix.mulVec_diagonal]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by rw [← h, inv_mul_cancel_left₀ (hschur i)],
    fun h ↦ by rw [h, mul_inv_cancel_left₀ (hschur i)]⟩

end Preconditioner

end Papers.arxiv_2107_03535

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samah Karim, Edgar Solomonik, "Efficient
   Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy",
   arXiv:2104.12916, https://arxiv.org/abs/2104.12916, DOI: https://doi.org/10.1137/21m1416552.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.SchurProjection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2104_12916.QPFormulation

/-!
# Perturbed KKT Newton Equations and Standard Reduced IPM Linear Systems

Formalization of the primal-dual interior-point Newton equations, standard reduced KKT linear
systems, exact block-elimination and diagonal-scaling equivalences, analytic nonsingularity, and
synthetic QP witnesses from Sections 2, 2.1, and 6.1 of:

> Samah Karim and Edgar Solomonik,
> *Efficient Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy*,
> `arXiv:2104.12916`, *SIAM Journal on Matrix Analysis and Applications* (2022), under standard
> Lean axioms.

1. **Perturbed KKT residuals, duality measure, diagonal scaling, and $4 \times 4$ Newton systems**:
   `dualityMeasure` (`dualityMeasure_pos` guarded by `[Nonempty m₂]`), the four Newton residuals
   `ipmResidualG`, `ipmResidualE`, `ipmResidualI`, `ipmResidualC`, the interior-point diagonal
   scaling matrix `ipmDiagMatrix` ($D = V^{-1} S$) with diagonal form, symmetry, positive
   definiteness, and inverse, and the nonsymmetric and symmetrized $4 \times 4$ Newton step
   predicates `IsNonsymKKTNewtonStep` and `IsSymKKTNewtonStep` with exact equivalence.
2. **Standard reduced KKT systems, block-elimination equivalences, and nonsingularity**: explicit
   block matrices `firstAugMatrix` ($K$), `augMatrix` ($K_C$), `normalEqMatrix` ($K_H$), and
   `scaledFirstAugMatrix` ($\hat{K}$); reduced residuals `ipmResidualA` ($r_a = r_i + V^{-1} r_c$)
   and `ipmResidualU` ($r_u = r_g - C^\top D^{-1} r_a$); positive definiteness of
   $H + C^\top D^{-1} C$ and $K_H$; exact linear-system and step-recovery equivalences linking all
   five KKT systems; and analytic nonsingularity (`isUnit_augMatrix`, `isUnit_firstAugMatrix`,
   `isUnit_scaledFirstAugMatrix`).
3. **Concrete `[Nontrivial]` witnesses**: an explicit `Fin 2` / `Fin 1` / `Fin 2` synthetic QP
   witness (`C = 1`, `d = 0`) with unique KKT global minimizer and strictly positive-definite
   `ipmDiagMatrix` and `normalEqMatrix`, plus Newton-step satisfiability and non-tautology
   witnesses.

## Main declarations

- Newton & scaling (`PerturbedKKT`): `dualityMeasure`, `dualityMeasure_pos`, `ipmResidualG`,
  `ipmResidualE`, `ipmResidualI`, `ipmResidualC`, `ipmDiagMatrix`, `ipmDiagMatrix_eq_diagonal`,
  `posDef_ipmDiagMatrix`, `ipmDiagMatrix_inv_eq_diagonal`, `IsNonsymKKTNewtonStep`,
  `IsSymKKTNewtonStep`, `isNonsymKKTNewtonStep_iff_isSymKKTNewtonStep`.
- Reduced systems (`ReducedSystems`): `firstAugMatrix`, `augMatrix`,
  `augMatrix_eq_saddlePointMatrix`, `normalEqMatrix`, `scaledFirstAugMatrix`, `ipmResidualA`,
  `ipmResidualU`, `posDef_hessianPlusInequality`, `posDef_normalEqMatrix`,
  `isSymKKTNewtonStep_iff_firstAugMatrix`, `firstAugMatrix_mulVec_iff_augMatrix`,
  `augMatrix_mulVec_iff_normalEqMatrix`, `firstAugMatrix_mulVec_iff_scaledFirstAugMatrix`,
  `isUnit_augMatrix`, `isUnit_firstAugMatrix`, `isUnit_scaledFirstAugMatrix`.
- Witnesses: `exists_synthetic_qp_witness_fin2`, `exists_isSymKKTNewtonStep_fin2`,
  `exists_not_isSymKKTNewtonStep_fin2`.

## Source correspondence

Corresponds to `arXiv:2104.12916`:
- `introduction.tex`: `` (`firstAugMatrix`), ``
  (`augMatrix`).
- `quadratic-program.tex`: ``, ``, ``,
  ``, ``, ``.
- `augmented-kkt-preconditioning.tex` (``): ``, ``,
  ``, ``, ``, ``,
  ``.
- `results.tex`: `` (`exists_synthetic_qp_witness_fin2`).

## Formalization Notes

In `performance-analysis.tex` (lines 91 and 159), the prose writes $r_a = r_i - D r_c$ instead of
the exact Section 2.1 formula $r_a = r_i + V^{-1} r_c$ (`augmented-kkt-preconditioning.tex`, line
36). Here `ipmResidualA` uses $r_a = r_i + V^{-1} r_c$, making
`isSymKKTNewtonStep_iff_firstAugMatrix` an exact equivalence; see `InequalityReducedSystem.lean`
and `README.md#formalization-notes` for the counterexample.
-/

public section

open Matrix

namespace Papers.arxiv_2104_12916

/-! ### 1. Perturbed KKT System, Duality Measure, Diagonal Scaling, and Newton Equations -/

section PerturbedKKT

variable {n m₁ m₂ : Type*}

/-- Duality measure `μ = (s ⬝ᵥ nu) / Fintype.card m₂`. -/
noncomputable def dualityMeasure [Fintype m₂] (s nu : m₂ → ℝ) : ℝ :=
  (s ⬝ᵥ nu) / (Fintype.card m₂ : ℝ)

/-- Definitional unfolding of `dualityMeasure`. -/
theorem dualityMeasure_def [Fintype m₂] (s nu : m₂ → ℝ) :
    dualityMeasure s nu = (s ⬝ᵥ nu) / (Fintype.card m₂ : ℝ) := by rfl

@[simp, grind =] lemma dualityMeasure_zero_left [Fintype m₂] (nu : m₂ → ℝ) :
    dualityMeasure (0 : m₂ → ℝ) nu = 0 := by simp [dualityMeasure_def]

@[simp, grind =] lemma dualityMeasure_zero_right [Fintype m₂] (s : m₂ → ℝ) :
    dualityMeasure s (0 : m₂ → ℝ) = 0 := by simp [dualityMeasure_def]

/-- On a nonempty inequality index type `m₂`, `dualityMeasure s nu` is strictly positive whenever
`s` and `nu` are coordinatewise strictly positive. -/
theorem dualityMeasure_pos [Fintype m₂] [Nonempty m₂] {s nu : m₂ → ℝ}
    (hs : ∀ i, 0 < s i) (hnu : ∀ i, 0 < nu i) : 0 < dualityMeasure s nu := by
  rw [dualityMeasure_def]
  exact div_pos (Finset.sum_pos (fun i _ ↦ mul_pos (hs i) (hnu i)) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- Dual stationarity residual `r_g = -(H *ᵥ x) - c + Aᵀ *ᵥ lam + Cᵀ *ᵥ nu`. -/
def ipmResidualG [Fintype n] [Fintype m₁] [Fintype m₂] (H : Matrix n n ℝ) (c : n → ℝ)
    (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (x : n → ℝ) (lam : m₁ → ℝ) (nu : m₂ → ℝ) : n → ℝ :=
  -(H *ᵥ x) - c + Aᵀ *ᵥ lam + Cᵀ *ᵥ nu

/-- Definitional unfolding of `ipmResidualG`. -/
theorem ipmResidualG_def [Fintype n] [Fintype m₁] [Fintype m₂] (H : Matrix n n ℝ) (c : n → ℝ)
    (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (x : n → ℝ) (lam : m₁ → ℝ) (nu : m₂ → ℝ) :
    ipmResidualG H c A C x lam nu = -(H *ᵥ x) - c + Aᵀ *ᵥ lam + Cᵀ *ᵥ nu := by rfl

@[simp, grind =] lemma ipmResidualG_apply [Fintype n] [Fintype m₁] [Fintype m₂]
    (H : Matrix n n ℝ) (c : n → ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (x : n → ℝ)
    (lam : m₁ → ℝ) (nu : m₂ → ℝ) (i : n) :
    ipmResidualG H c A C x lam nu i = -(H *ᵥ x) i - c i + (Aᵀ *ᵥ lam) i + (Cᵀ *ᵥ nu) i := by rfl

/-- Equality constraint residual `r_e = A *ᵥ x - b`. -/
def ipmResidualE [Fintype n] (A : Matrix m₁ n ℝ) (b : m₁ → ℝ) (x : n → ℝ) : m₁ → ℝ :=
  A *ᵥ x - b

/-- Definitional unfolding of `ipmResidualE`. -/
theorem ipmResidualE_def [Fintype n] (A : Matrix m₁ n ℝ) (b : m₁ → ℝ) (x : n → ℝ) :
    ipmResidualE A b x = A *ᵥ x - b := by rfl

@[simp, grind =] lemma ipmResidualE_apply [Fintype n] (A : Matrix m₁ n ℝ) (b : m₁ → ℝ)
    (x : n → ℝ) (i : m₁) : ipmResidualE A b x i = (A *ᵥ x) i - b i := by rfl

/-- Inequality slack residual `r_i = C *ᵥ x - d - s`. -/
def ipmResidualI [Fintype n] (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) (s : m₂ → ℝ) :
    m₂ → ℝ :=
  C *ᵥ x - d - s

/-- Definitional unfolding of `ipmResidualI`. -/
theorem ipmResidualI_def [Fintype n] (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) (s : m₂ → ℝ) :
    ipmResidualI C d x s = C *ᵥ x - d - s := by rfl

@[simp, grind =] lemma ipmResidualI_apply [Fintype n] (C : Matrix m₂ n ℝ) (d : m₂ → ℝ)
    (x : n → ℝ) (s : m₂ → ℝ) (i : m₂) :
    ipmResidualI C d x s i = (C *ᵥ x) i - d i - s i := by rfl

/-- Perturbed complementarity residual `r_c = (S * V) *ᵥ e - (σ * μ) • e`. -/
def ipmResidualC [Fintype m₂] [DecidableEq m₂] (s nu : m₂ → ℝ) (σ μ : ℝ) : m₂ → ℝ :=
  (Matrix.diagonal s * Matrix.diagonal nu) *ᵥ (fun _ ↦ 1) - (σ * μ) • (fun _ ↦ 1)

/-- Definitional unfolding of `ipmResidualC`. -/
theorem ipmResidualC_def [Fintype m₂] [DecidableEq m₂] (s nu : m₂ → ℝ) (σ μ : ℝ) :
    ipmResidualC s nu σ μ =
      (Matrix.diagonal s * Matrix.diagonal nu) *ᵥ (fun _ ↦ 1) - (σ * μ) • (fun _ ↦ 1) := by rfl

@[simp, grind =] lemma ipmResidualC_apply [Fintype m₂] [DecidableEq m₂] (s nu : m₂ → ℝ)
    (σ μ : ℝ) (i : m₂) : ipmResidualC s nu σ μ i = s i * nu i - σ * μ := by
  simp [ipmResidualC_def, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]

/-- Interior-point diagonal scaling matrix `D = V⁻¹ * S = (diagonal nu)⁻¹ * diagonal s`. -/
noncomputable def ipmDiagMatrix [Fintype m₂] [DecidableEq m₂] (s nu : m₂ → ℝ) :
    Matrix m₂ m₂ ℝ :=
  (Matrix.diagonal nu)⁻¹ * Matrix.diagonal s

/-- Definitional unfolding of `ipmDiagMatrix`. -/
theorem ipmDiagMatrix_def [Fintype m₂] [DecidableEq m₂] (s nu : m₂ → ℝ) :
    ipmDiagMatrix s nu = (Matrix.diagonal nu)⁻¹ * Matrix.diagonal s := by rfl

private lemma inv_diagonal_eq_diagonal_inv [Fintype m₂] [DecidableEq m₂] {v : m₂ → ℝ}
    (hv : ∀ i, v i ≠ 0) : (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i ↦ (v i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact mul_inv_cancel₀ (hv i)

/-- Explicit diagonal form `ipmDiagMatrix s nu = diagonal (fun i ↦ s i / nu i)` whenever every
entry of `nu` is nonzero. -/
theorem ipmDiagMatrix_eq_diagonal [Fintype m₂] [DecidableEq m₂] {s nu : m₂ → ℝ}
    (hnu : ∀ i, nu i ≠ 0) :
    ipmDiagMatrix s nu = Matrix.diagonal (fun i ↦ s i / nu i) := by
  rw [ipmDiagMatrix_def, inv_diagonal_eq_diagonal_inv hnu, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; rw [div_eq_inv_mul]

/-- `ipmDiagMatrix s nu` is symmetric whenever every entry of `nu` is nonzero. -/
theorem isSymm_ipmDiagMatrix [Fintype m₂] [DecidableEq m₂] {s nu : m₂ → ℝ}
    (hnu : ∀ i, nu i ≠ 0) : (ipmDiagMatrix s nu).IsSymm := by
  rw [ipmDiagMatrix_eq_diagonal hnu]; exact Matrix.isSymm_diagonal _

/-- `ipmDiagMatrix s nu` is positive definite whenever `s` and `nu` are coordinatewise strictly
positive. -/
theorem posDef_ipmDiagMatrix [Fintype m₂] [DecidableEq m₂] {s nu : m₂ → ℝ}
    (hs : ∀ i, 0 < s i) (hnu : ∀ i, 0 < nu i) : (ipmDiagMatrix s nu).PosDef := by
  rw [ipmDiagMatrix_eq_diagonal fun i ↦ (hnu i).ne', Matrix.posDef_diagonal_iff]
  exact fun i ↦ div_pos (hs i) (hnu i)

/-- Explicit inverse `(ipmDiagMatrix s nu)⁻¹ = diagonal (fun i ↦ nu i / s i)` whenever `s` and
`nu` have no zero entries. -/
theorem ipmDiagMatrix_inv_eq_diagonal [Fintype m₂] [DecidableEq m₂] {s nu : m₂ → ℝ}
    (hs : ∀ i, s i ≠ 0) (hnu : ∀ i, nu i ≠ 0) :
    (ipmDiagMatrix s nu)⁻¹ = Matrix.diagonal (fun i ↦ nu i / s i) := by
  rw [ipmDiagMatrix_eq_diagonal hnu]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  have hsi := hs i; have hnui := hnu i; field_simp

/-- Unreduced nonsymmetric $4 \times 4$ KKT Newton system for `(dx, dlam, dnu, ds)`, where
the first residual is `-rg = H x + c - Aᵀ λ - Cᵀ ν`. -/
def IsNonsymKKTNewtonStep [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    (s nu : m₂ → ℝ) (rg : n → ℝ) (re : m₁ → ℝ) (ri rc : m₂ → ℝ)
    (dx : n → ℝ) (dlam : m₁ → ℝ) (dnu ds : m₂ → ℝ) : Prop :=
  H *ᵥ dx - Aᵀ *ᵥ dlam - Cᵀ *ᵥ dnu = rg ∧ A *ᵥ dx = -re ∧ C *ᵥ dx - ds = -ri ∧
    Matrix.diagonal s *ᵥ dnu + Matrix.diagonal nu *ᵥ ds = -rc

/-- Definitional unfolding of `IsNonsymKKTNewtonStep`. -/
theorem isNonsymKKTNewtonStep_def [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    (s nu : m₂ → ℝ) (rg : n → ℝ) (re : m₁ → ℝ) (ri rc : m₂ → ℝ)
    (dx : n → ℝ) (dlam : m₁ → ℝ) (dnu ds : m₂ → ℝ) :
    IsNonsymKKTNewtonStep H A C s nu rg re ri rc dx dlam dnu ds =
      (H *ᵥ dx - Aᵀ *ᵥ dlam - Cᵀ *ᵥ dnu = rg ∧ A *ᵥ dx = -re ∧ C *ᵥ dx - ds = -ri ∧
        Matrix.diagonal s *ᵥ dnu + Matrix.diagonal nu *ᵥ ds = -rc) := by rfl

@[simp, grind =] lemma isNonsymKKTNewtonStep_iff [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ}
    {s nu : m₂ → ℝ} {rg : n → ℝ} {re : m₁ → ℝ} {ri rc : m₂ → ℝ}
    {dx : n → ℝ} {dlam : m₁ → ℝ} {dnu ds : m₂ → ℝ} :
    IsNonsymKKTNewtonStep H A C s nu rg re ri rc dx dlam dnu ds ↔
      H *ᵥ dx - Aᵀ *ᵥ dlam - Cᵀ *ᵥ dnu = rg ∧ A *ᵥ dx = -re ∧ C *ᵥ dx - ds = -ri ∧
        Matrix.diagonal s *ᵥ dnu + Matrix.diagonal nu *ᵥ ds = -rc := by rfl

/-- Symmetrized $4 \times 4$ KKT Newton system obtained by multiplying the first block equation
of `IsNonsymKKTNewtonStep` by `-1`. -/
def IsSymKKTNewtonStep [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    (s nu : m₂ → ℝ) (rg : n → ℝ) (re : m₁ → ℝ) (ri rc : m₂ → ℝ)
    (dx : n → ℝ) (dlam : m₁ → ℝ) (dnu ds : m₂ → ℝ) : Prop :=
  (-H) *ᵥ dx + Aᵀ *ᵥ dlam + Cᵀ *ᵥ dnu = -rg ∧ A *ᵥ dx = -re ∧ C *ᵥ dx - ds = -ri ∧
    Matrix.diagonal s *ᵥ dnu + Matrix.diagonal nu *ᵥ ds = -rc

/-- Definitional unfolding of `IsSymKKTNewtonStep`. -/
theorem isSymKKTNewtonStep_def [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    (s nu : m₂ → ℝ) (rg : n → ℝ) (re : m₁ → ℝ) (ri rc : m₂ → ℝ)
    (dx : n → ℝ) (dlam : m₁ → ℝ) (dnu ds : m₂ → ℝ) :
    IsSymKKTNewtonStep H A C s nu rg re ri rc dx dlam dnu ds =
      ((-H) *ᵥ dx + Aᵀ *ᵥ dlam + Cᵀ *ᵥ dnu = -rg ∧ A *ᵥ dx = -re ∧ C *ᵥ dx - ds = -ri ∧
        Matrix.diagonal s *ᵥ dnu + Matrix.diagonal nu *ᵥ ds = -rc) := by rfl

@[simp, grind =] lemma isSymKKTNewtonStep_iff [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ}
    {s nu : m₂ → ℝ} {rg : n → ℝ} {re : m₁ → ℝ} {ri rc : m₂ → ℝ}
    {dx : n → ℝ} {dlam : m₁ → ℝ} {dnu ds : m₂ → ℝ} :
    IsSymKKTNewtonStep H A C s nu rg re ri rc dx dlam dnu ds ↔
      (-H) *ᵥ dx + Aᵀ *ᵥ dlam + Cᵀ *ᵥ dnu = -rg ∧ A *ᵥ dx = -re ∧ C *ᵥ dx - ds = -ri ∧
        Matrix.diagonal s *ᵥ dnu + Matrix.diagonal nu *ᵥ ds = -rc := by rfl

/-- Exact equivalence between the nonsymmetric and symmetrized $4 \times 4$ KKT Newton systems. -/
theorem isNonsymKKTNewtonStep_iff_isSymKKTNewtonStep [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ}
    {s nu : m₂ → ℝ} {rg : n → ℝ} {re : m₁ → ℝ} {ri rc : m₂ → ℝ}
    {dx : n → ℝ} {dlam : m₁ → ℝ} {dnu ds : m₂ → ℝ} :
    IsNonsymKKTNewtonStep H A C s nu rg re ri rc dx dlam dnu ds ↔
      IsSymKKTNewtonStep H A C s nu rg re ri rc dx dlam dnu ds := by
  rw [isNonsymKKTNewtonStep_iff, isSymKKTNewtonStep_iff]
  refine and_congr_left fun _ ↦ ?_
  have hneg : (-H) *ᵥ dx + Aᵀ *ᵥ dlam + Cᵀ *ᵥ dnu = -(H *ᵥ dx - Aᵀ *ᵥ dlam - Cᵀ *ᵥ dnu) := by
    rw [Matrix.neg_mulVec]; abel
  rw [hneg, neg_inj]

end PerturbedKKT

/-! ### 2. Standard Reduced KKT Systems, Block Elimination, and Nonsingularity -/

section ReducedSystems

variable {n m₁ m₂ : Type*}

/-- First augmented $3 \times 3$ double saddle-point KKT matrix
`K = [[-H, Aᵀ, Cᵀ], [A, 0, 0], [C, 0, D]]`. -/
def firstAugMatrix (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) : Matrix ((n ⊕ m₁) ⊕ m₂) ((n ⊕ m₁) ⊕ m₂) ℝ :=
  Matrix.fromBlocks3 (-H) Aᵀ Cᵀ A 0 0 C 0 D

/-- Definitional unfolding of `firstAugMatrix`. -/
theorem firstAugMatrix_def (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) :
    firstAugMatrix H A C D = Matrix.fromBlocks3 (-H) Aᵀ Cᵀ A 0 0 C 0 D := by rfl

/-- `firstAugMatrix H A C D` is symmetric whenever `H` and `D` are symmetric. -/
theorem isSymm_firstAugMatrix {H : Matrix n n ℝ} {D : Matrix m₂ m₂ ℝ}
    (hH : H.IsSymm) (hD : D.IsSymm) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    (firstAugMatrix H A C D).IsSymm := by
  simp only [Matrix.IsSymm, firstAugMatrix_def, Matrix.fromBlocks3_transpose, Matrix.transpose_neg,
    hH.eq, hD.eq, Matrix.transpose_transpose, Matrix.transpose_zero]

/-- Block $2 \times 2$ augmented KKT matrix `K_C = [[-(H + Cᵀ D⁻¹ C), Aᵀ], [A, 0]]`. -/
noncomputable def augMatrix [Fintype m₂] [DecidableEq m₂] (H : Matrix n n ℝ)
    (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    Matrix (n ⊕ m₁) (n ⊕ m₁) ℝ :=
  Matrix.fromBlocks (-(H + Cᵀ * D⁻¹ * C)) Aᵀ A 0

/-- Definitional unfolding of `augMatrix`. -/
theorem augMatrix_def [Fintype m₂] [DecidableEq m₂] (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ)
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    augMatrix H A C D = Matrix.fromBlocks (-(H + Cᵀ * D⁻¹ * C)) Aᵀ A 0 := by rfl

/-- Bridge expressing `augMatrix H A C D` directly as `Matrix.saddlePointMatrix` of
`H + Cᵀ * D⁻¹ * C` and `A`. -/
theorem augMatrix_eq_saddlePointMatrix [Fintype m₂] [DecidableEq m₂] (H : Matrix n n ℝ)
    (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    augMatrix H A C D = Matrix.saddlePointMatrix (H + Cᵀ * D⁻¹ * C) A := by
  rw [augMatrix_def, Matrix.saddlePointMatrix_def]

/-- `augMatrix H A C D` is symmetric whenever `H` and `D` are symmetric. -/
theorem isSymm_augMatrix [Fintype m₂] [DecidableEq m₂] {H : Matrix n n ℝ} {D : Matrix m₂ m₂ ℝ}
    (hH : H.IsSymm) (hD : D.IsSymm) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    (augMatrix H A C D).IsSymm := by
  have hCD : (Cᵀ * D⁻¹ * C)ᵀ = Cᵀ * D⁻¹ * C := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hD.eq, Matrix.mul_assoc]
  rw [augMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
    Matrix.transpose_add, hH.eq, hCD, Matrix.transpose_transpose, Matrix.transpose_zero]

/-- Normal-equations matrix `K_H = A * (H + Cᵀ D⁻¹ C)⁻¹ * Aᵀ`. -/
noncomputable def normalEqMatrix [Fintype n] [Fintype m₂] [DecidableEq n] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    Matrix m₁ m₁ ℝ :=
  A * (H + Cᵀ * D⁻¹ * C)⁻¹ * Aᵀ

/-- Definitional unfolding of `normalEqMatrix`. -/
theorem normalEqMatrix_def [Fintype n] [Fintype m₂] [DecidableEq n] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    normalEqMatrix H A C D = A * (H + Cᵀ * D⁻¹ * C)⁻¹ * Aᵀ := by rfl

/-- `normalEqMatrix H A C D` is symmetric whenever `H` and `D` are symmetric. -/
theorem isSymm_normalEqMatrix [Fintype n] [Fintype m₂] [DecidableEq n] [DecidableEq m₂]
    {H : Matrix n n ℝ} {D : Matrix m₂ m₂ ℝ} (hH : H.IsSymm) (hD : D.IsSymm)
    (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    (normalEqMatrix H A C D).IsSymm := by
  have hM : (H + Cᵀ * D⁻¹ * C).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, hH.eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hD.eq, Matrix.mul_assoc]
  rw [normalEqMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hM.eq, ← Matrix.mul_assoc]

/-- Scaled $3 \times 3$ KKT matrix
`\hat{K} = [[-H, Aᵀ, Cᵀ V^{1/2}], [A, 0, 0], [V^{1/2} C, 0, S]]`. -/
noncomputable def scaledFirstAugMatrix [Fintype m₂] [DecidableEq m₂] (H : Matrix n n ℝ)
    (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (s nu : m₂ → ℝ) :
    Matrix ((n ⊕ m₁) ⊕ m₂) ((n ⊕ m₁) ⊕ m₂) ℝ :=
  Matrix.fromBlocks3 (-H) Aᵀ (Cᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (nu i)))
    A 0 0
    (Matrix.diagonal (fun i ↦ Real.sqrt (nu i)) * C) 0 (Matrix.diagonal s)

/-- Definitional unfolding of `scaledFirstAugMatrix`. -/
theorem scaledFirstAugMatrix_def [Fintype m₂] [DecidableEq m₂] (H : Matrix n n ℝ)
    (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (s nu : m₂ → ℝ) :
    scaledFirstAugMatrix H A C s nu =
      Matrix.fromBlocks3 (-H) Aᵀ (Cᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (nu i)))
        A 0 0
        (Matrix.diagonal (fun i ↦ Real.sqrt (nu i)) * C) 0 (Matrix.diagonal s) := by rfl

/-- `scaledFirstAugMatrix H A C s nu` is symmetric whenever `H` is symmetric. -/
theorem isSymm_scaledFirstAugMatrix [Fintype m₂] [DecidableEq m₂] {H : Matrix n n ℝ}
    (hH : H.IsSymm) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (s nu : m₂ → ℝ) :
    (scaledFirstAugMatrix H A C s nu).IsSymm := by
  simp only [Matrix.IsSymm, scaledFirstAugMatrix_def, Matrix.fromBlocks3_transpose,
    Matrix.transpose_neg, hH.eq, Matrix.transpose_transpose, Matrix.transpose_zero,
    Matrix.transpose_mul, Matrix.diagonal_transpose]

/-- First reduced inequality residual `r_a = r_i + V⁻¹ *ᵥ r_c`. -/
noncomputable def ipmResidualA [Fintype m₂] [DecidableEq m₂] (nu ri rc : m₂ → ℝ) : m₂ → ℝ :=
  ri + (Matrix.diagonal nu)⁻¹ *ᵥ rc

/-- Definitional unfolding of `ipmResidualA`. -/
theorem ipmResidualA_def [Fintype m₂] [DecidableEq m₂] (nu ri rc : m₂ → ℝ) :
    ipmResidualA nu ri rc = ri + (Matrix.diagonal nu)⁻¹ *ᵥ rc := by rfl

@[simp, grind =] lemma ipmResidualA_apply [Fintype m₂] [DecidableEq m₂] (nu ri rc : m₂ → ℝ)
    (i : m₂) : ipmResidualA nu ri rc i = ri i + ((Matrix.diagonal nu)⁻¹ *ᵥ rc) i := by rfl

/-- Second reduced primal residual `r_u = r_g - Cᵀ *ᵥ (D⁻¹ *ᵥ r_a)`. -/
noncomputable def ipmResidualU [Fintype m₂] [DecidableEq m₂] (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) (rg : n → ℝ) (ra : m₂ → ℝ) : n → ℝ :=
  rg - Cᵀ *ᵥ (D⁻¹ *ᵥ ra)

/-- Definitional unfolding of `ipmResidualU`. -/
theorem ipmResidualU_def [Fintype m₂] [DecidableEq m₂] (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) (rg : n → ℝ) (ra : m₂ → ℝ) :
    ipmResidualU C D rg ra = rg - Cᵀ *ᵥ (D⁻¹ *ᵥ ra) := by rfl

@[simp, grind =] lemma ipmResidualU_apply [Fintype m₂] [DecidableEq m₂] (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) (rg : n → ℝ) (ra : m₂ → ℝ) (i : n) :
    ipmResidualU C D rg ra i = rg i - (Cᵀ *ᵥ (D⁻¹ *ᵥ ra)) i := by rfl

/-- `H + Cᵀ * D⁻¹ * C` is positive definite whenever `H` and `D` are positive definite. -/
theorem posDef_hessianPlusInequality [Finite n] [Fintype m₂] [DecidableEq m₂] {H : Matrix n n ℝ}
    {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hD : D.PosDef) (C : Matrix m₂ n ℝ) :
    (H + Cᵀ * D⁻¹ * C).PosDef := by
  have hCD : (Cᵀ * D⁻¹ * C).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD.inv.posSemidef.conjTranspose_mul_mul_same C
  exact hH.add_posSemidef hCD

/-- The normal-equations matrix `normalEqMatrix H A C D` is positive definite whenever `H` and
`D` are positive definite and `A` has full row rank. -/
theorem posDef_normalEqMatrix [Fintype n] [Finite m₁] [Fintype m₂] [DecidableEq n]
    [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hD : D.PosDef) (hA : A.HasFullRowRank) (C : Matrix m₂ n ℝ) :
    (normalEqMatrix H A C D).PosDef := by
  rw [normalEqMatrix_def]
  exact hA.posDef_mul_inv_mul_transpose (posDef_hessianPlusInequality hH hD C)

private lemma isUnit_mulVec_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsUnit M) {u v : ι → ℝ} : M *ᵥ u = v ↔ u = M⁻¹ *ᵥ v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  constructor <;> intro h
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma sum_elim_eq_iff {α₁ α₂ β : Type*} {f₁ g₁ : α₁ → β} {f₂ g₂ : α₂ → β} :
    Sum.elim f₁ f₂ = Sum.elim g₁ g₂ ↔ f₁ = g₁ ∧ f₂ = g₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private lemma neg_sum_elim {α₁ α₂ β : Type*} [Neg β] (f₁ : α₁ → β) (f₂ : α₂ → β) :
    -Sum.elim f₁ f₂ = Sum.elim (-f₁) (-f₂) := by ext (i | j) <;> rfl

private lemma firstAugMatrix_mulVec_vec3_iff [Fintype n] [Fintype m₁] [Fintype m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ)
    (dx rg : n → ℝ) (dlam re : m₁ → ℝ) (dnu ra : m₂ → ℝ) :
    firstAugMatrix H A C D *ᵥ Matrix.vec3 dx dlam dnu = -(Matrix.vec3 rg re ra) ↔
      (-H) *ᵥ dx + Aᵀ *ᵥ dlam + Cᵀ *ᵥ dnu = -rg ∧
        A *ᵥ dx = -re ∧ C *ᵥ dx + D *ᵥ dnu = -ra := by
  rw [firstAugMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_neg, Matrix.vec3_ext_iff]
  simp only [Matrix.zero_mulVec, add_zero]

/-- Exact equivalence between the symmetrized $4 \times 4$ KKT Newton system and the $3 \times 3$
first augmented system together with the slack recovery formula
`ds = -((diagonal nu)⁻¹ *ᵥ rc) - ipmDiagMatrix s nu *ᵥ dnu`. -/
theorem isSymKKTNewtonStep_iff_firstAugMatrix [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ}
    {s nu : m₂ → ℝ} (hnu : ∀ i, nu i ≠ 0) {rg : n → ℝ} {re : m₁ → ℝ} {ri rc : m₂ → ℝ}
    {dx : n → ℝ} {dlam : m₁ → ℝ} {dnu ds : m₂ → ℝ} :
    IsSymKKTNewtonStep H A C s nu rg re ri rc dx dlam dnu ds ↔
      firstAugMatrix H A C (ipmDiagMatrix s nu) *ᵥ Matrix.vec3 dx dlam dnu =
          -(Matrix.vec3 rg re (ipmResidualA nu ri rc)) ∧
        ds = -((Matrix.diagonal nu)⁻¹ *ᵥ rc) - ipmDiagMatrix s nu *ᵥ dnu := by
  have hV_unit : IsUnit (Matrix.diagonal nu) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hnu i))
  have hrow4 :
      Matrix.diagonal s *ᵥ dnu + Matrix.diagonal nu *ᵥ ds = -rc ↔
        ds = -((Matrix.diagonal nu)⁻¹ *ᵥ rc) - ipmDiagMatrix s nu *ᵥ dnu := by
    have hstep : Matrix.diagonal s *ᵥ dnu + Matrix.diagonal nu *ᵥ ds = -rc ↔
        Matrix.diagonal nu *ᵥ ds = -rc - Matrix.diagonal s *ᵥ dnu := by
      constructor <;> intro h
      · ext i; have hi := congrFun h i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢; linarith
      · ext i; have hi := congrFun h i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢; linarith
    rw [hstep, isUnit_mulVec_eq_iff hV_unit, Matrix.mulVec_sub, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, ← ipmDiagMatrix_def]
  rw [isSymKKTNewtonStep_iff, firstAugMatrix_mulVec_vec3_iff, hrow4]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2, ?_⟩, h4⟩
    rw [h4] at h3; rw [ipmResidualA_def]
    ext i; have hi := congrFun h3 i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi ⊢; linarith
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, ?_, h4⟩
    rw [ipmResidualA_def] at h3; rw [h4]
    ext i; have hi := congrFun h3 i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi ⊢; linarith

/-- Exact equivalence between the $3 \times 3$ first augmented system and the $2 \times 2$
augmented system together with dual recovery `dnu = -(D⁻¹ *ᵥ (ra + C *ᵥ dx))`. -/
theorem firstAugMatrix_mulVec_iff_augMatrix [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ}
    {D : Matrix m₂ m₂ ℝ} (hD : IsUnit D) {rg : n → ℝ} {re : m₁ → ℝ} {ra : m₂ → ℝ}
    {dx : n → ℝ} {dlam : m₁ → ℝ} {dnu : m₂ → ℝ} :
    firstAugMatrix H A C D *ᵥ Matrix.vec3 dx dlam dnu = -(Matrix.vec3 rg re ra) ↔
      augMatrix H A C D *ᵥ Sum.elim dx dlam = -(Sum.elim (ipmResidualU C D rg ra) re) ∧
        dnu = -(D⁻¹ *ᵥ (ra + C *ᵥ dx)) := by
  have hKC : augMatrix H A C D *ᵥ Sum.elim dx dlam = -(Sum.elim (ipmResidualU C D rg ra) re) ↔
      (-(H + Cᵀ * D⁻¹ * C)) *ᵥ dx + Aᵀ *ᵥ dlam = -ipmResidualU C D rg ra ∧
        A *ᵥ dx = -re := by
    rw [augMatrix_def, Matrix.fromBlocks_mulVec, neg_sum_elim, sum_elim_eq_iff]
    have h1 : Sum.elim dx dlam ∘ Sum.inl = dx := by ext i; rfl
    have h2 : Sum.elim dx dlam ∘ Sum.inr = dlam := by ext j; rfl
    rw [h1, h2, Matrix.zero_mulVec, add_zero]
  have hrow3 : C *ᵥ dx + D *ᵥ dnu = -ra ↔ dnu = -(D⁻¹ *ᵥ (ra + C *ᵥ dx)) := by
    have hstep : C *ᵥ dx + D *ᵥ dnu = -ra ↔ D *ᵥ dnu = -(ra + C *ᵥ dx) := by
      constructor <;> intro h
      · ext i; have hi := congrFun h i
        simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
      · ext i; have hi := congrFun h i
        simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    rw [hstep, isUnit_mulVec_eq_iff hD, Matrix.mulVec_neg]
  have hprod : Cᵀ *ᵥ (D⁻¹ *ᵥ (C *ᵥ dx)) = (Cᵀ * D⁻¹ * C) *ᵥ dx := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [firstAugMatrix_mulVec_vec3_iff, hKC, hrow3]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, h2⟩, h3⟩
    rw [h3, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_add, hprod] at h1
    rw [ipmResidualU_def, Matrix.neg_mulVec, Matrix.add_mulVec]
    ext i; have hi := congrFun h1 i
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [ipmResidualU_def, Matrix.neg_mulVec, Matrix.add_mulVec] at h1
    rw [h3, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_add, hprod]
    ext i; have hi := congrFun h1 i
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith

/-- Exact equivalence between the $2 \times 2$ augmented system and the normal equations together
with primal step recovery `(H + Cᵀ D⁻¹ C) *ᵥ dx = Aᵀ *ᵥ dlam + ru`. -/
theorem augMatrix_mulVec_iff_normalEqMatrix [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq n] [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ}
    {D : Matrix m₂ m₂ ℝ} (hG : IsUnit (H + Cᵀ * D⁻¹ * C)) {ru : n → ℝ} {re : m₁ → ℝ}
    {dx : n → ℝ} {dlam : m₁ → ℝ} :
    augMatrix H A C D *ᵥ Sum.elim dx dlam = -(Sum.elim ru re) ↔
      normalEqMatrix H A C D *ᵥ dlam = -(A *ᵥ ((H + Cᵀ * D⁻¹ * C)⁻¹ *ᵥ ru) + re) ∧
        (H + Cᵀ * D⁻¹ * C) *ᵥ dx = Aᵀ *ᵥ dlam + ru := by
  set G : Matrix n n ℝ := H + Cᵀ * D⁻¹ * C
  have hKC : augMatrix H A C D *ᵥ Sum.elim dx dlam = -(Sum.elim ru re) ↔
      (-G) *ᵥ dx + Aᵀ *ᵥ dlam = -ru ∧ A *ᵥ dx = -re := by
    rw [augMatrix_def, Matrix.fromBlocks_mulVec, neg_sum_elim, sum_elim_eq_iff]
    have h1 : Sum.elim dx dlam ∘ Sum.inl = dx := by ext i; rfl
    have h2 : Sum.elim dx dlam ∘ Sum.inr = dlam := by ext j; rfl
    rw [h1, h2, Matrix.zero_mulVec, add_zero]
  have hrow1 : (-G) *ᵥ dx + Aᵀ *ᵥ dlam = -ru ↔ G *ᵥ dx = Aᵀ *ᵥ dlam + ru := by
    rw [Matrix.neg_mulVec]
    constructor <;> intro h
    · ext i; have hi := congrFun h i
      simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    · ext i; have hi := congrFun h i
      simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
  have hG_inv : G *ᵥ dx = Aᵀ *ᵥ dlam + ru ↔ dx = G⁻¹ *ᵥ (Aᵀ *ᵥ dlam + ru) :=
    isUnit_mulVec_eq_iff hG
  have hcalc : A *ᵥ (G⁻¹ *ᵥ (Aᵀ *ᵥ dlam + ru)) =
      normalEqMatrix H A C D *ᵥ dlam + A *ᵥ (G⁻¹ *ᵥ ru) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      normalEqMatrix_def]
  rw [hKC, hrow1]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rw [hG_inv.mp h1, hcalc] at h2
    ext i; have hi := congrFun h2 i
    simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
  · rintro ⟨hn, h1⟩
    refine ⟨h1, ?_⟩
    rw [hG_inv.mp h1, hcalc, hn]
    ext i; simp only [Pi.add_apply, Pi.neg_apply]; ring

/-- Exact equivalence between the $3 \times 3$ first augmented system and the diagonally scaled
$3 \times 3$ system `scaledFirstAugMatrix`, premultiplying the third block equation by `V^{1/2}`
and scaling `dnu` to `V^{-1/2} *ᵥ dnu`. -/
theorem firstAugMatrix_mulVec_iff_scaledFirstAugMatrix [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ}
    {s nu : m₂ → ℝ} (hnu : ∀ i, 0 < nu i) {rg : n → ℝ} {re : m₁ → ℝ} {ra : m₂ → ℝ}
    {dx : n → ℝ} {dlam : m₁ → ℝ} {dnu : m₂ → ℝ} :
    firstAugMatrix H A C (ipmDiagMatrix s nu) *ᵥ Matrix.vec3 dx dlam dnu =
        -(Matrix.vec3 rg re ra) ↔
      scaledFirstAugMatrix H A C s nu *ᵥ
          Matrix.vec3 dx dlam (Matrix.diagonal (fun i ↦ (Real.sqrt (nu i))⁻¹) *ᵥ dnu) =
        -(Matrix.vec3 rg re (Matrix.diagonal (fun i ↦ Real.sqrt (nu i)) *ᵥ ra)) := by
  let Vhalf : Matrix m₂ m₂ ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (nu i))
  let Vneghalf : Matrix m₂ m₂ ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (nu i))⁻¹)
  have hsqrt_ne : ∀ i, Real.sqrt (nu i) ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hnu i)).ne'
  have hVhalf_mul_Vneghalf : Vhalf * Vneghalf = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (hsqrt_ne i)
  have hVhalf_unit : IsUnit Vhalf :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hsqrt_ne i))
  have hD_scaled : Vhalf * ipmDiagMatrix s nu = Matrix.diagonal s * Vneghalf := by
    rw [ipmDiagMatrix_eq_diagonal fun i ↦ (hnu i).ne', Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    have hsq : Real.sqrt (nu i) ^ 2 = nu i := Real.sq_sqrt (hnu i).le
    have hne : Real.sqrt (nu i) ≠ 0 := hsqrt_ne i
    have hnune : nu i ≠ 0 := (hnu i).ne'
    field_simp; rw [hsq]; ring
  have hKhat : scaledFirstAugMatrix H A C s nu *ᵥ Matrix.vec3 dx dlam (Vneghalf *ᵥ dnu) =
      -(Matrix.vec3 rg re (Vhalf *ᵥ ra)) ↔
        (-H) *ᵥ dx + Aᵀ *ᵥ dlam + (Cᵀ * Vhalf) *ᵥ (Vneghalf *ᵥ dnu) = -rg ∧
          A *ᵥ dx = -re ∧
          (Vhalf * C) *ᵥ dx + Matrix.diagonal s *ᵥ (Vneghalf *ᵥ dnu) = -(Vhalf *ᵥ ra) := by
    rw [scaledFirstAugMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_neg,
      Matrix.vec3_ext_iff]
    simp only [Matrix.zero_mulVec, add_zero]; rfl
  have h1_eq : (Cᵀ * Vhalf) *ᵥ (Vneghalf *ᵥ dnu) = Cᵀ *ᵥ dnu := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hVhalf_mul_Vneghalf, Matrix.mul_one]
  have h3_lhs : (Vhalf * C) *ᵥ dx + Matrix.diagonal s *ᵥ (Vneghalf *ᵥ dnu) =
      Vhalf *ᵥ (C *ᵥ dx + ipmDiagMatrix s nu *ᵥ dnu) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hD_scaled]
  have h3_iff : C *ᵥ dx + ipmDiagMatrix s nu *ᵥ dnu = -ra ↔
      Vhalf *ᵥ (C *ᵥ dx + ipmDiagMatrix s nu *ᵥ dnu) = -(Vhalf *ᵥ ra) := by
    rw [← Matrix.mulVec_neg]
    exact (Matrix.mulVec_injective_of_isUnit hVhalf_unit).eq_iff.symm
  rw [firstAugMatrix_mulVec_vec3_iff, hKhat, h1_eq, h3_lhs, h3_iff]

/-- Analytic nonsingularity of `augMatrix H A C D` when `H` and `D` are positive definite and `A`
has full row rank. -/
theorem isUnit_augMatrix [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq n] [DecidableEq m₁]
    [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hD : D.PosDef) (hA : A.HasFullRowRank) (C : Matrix m₂ n ℝ) :
    IsUnit (augMatrix H A C D) := by
  rw [augMatrix_eq_saddlePointMatrix]
  exact Matrix.isUnit_saddlePointMatrix_of_posDef (posDef_hessianPlusInequality hH hD C) hA

/-- Analytic nonsingularity of the $3 \times 3$ first augmented KKT matrix `firstAugMatrix H A C D`
when `H` and `D` are positive definite and `A` has full row rank. -/
theorem isUnit_firstAugMatrix [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq n]
    [DecidableEq m₁] [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hD : D.PosDef) (hA : A.HasFullRowRank) (C : Matrix m₂ n ℝ) :
    IsUnit (firstAugMatrix H A C D) := by
  rw [← Matrix.linearIndependent_col_iff_isUnit, ← Matrix.mulVec_injective_iff]
  intro v₁ v₂ hv
  have hsub : firstAugMatrix H A C D *ᵥ (v₁ - v₂) = -(Matrix.vec3 0 0 0) := by
    rw [Matrix.mulVec_sub, hv, sub_self, Matrix.vec3_zero, neg_zero]
  set dx := fun i ↦ (v₁ - v₂) (Sum.inl (Sum.inl i))
  set dlam := fun j ↦ (v₁ - v₂) (Sum.inl (Sum.inr j))
  set dnu := fun k ↦ (v₁ - v₂) (Sum.inr k)
  have hdec : v₁ - v₂ = Matrix.vec3 dx dlam dnu := (Matrix.vec3_surjective (v₁ - v₂)).symm
  rw [hdec, firstAugMatrix_mulVec_iff_augMatrix hD.isUnit] at hsub
  obtain ⟨hKC, hdnu⟩ := hsub
  have hru0 : ipmResidualU C D 0 0 = 0 := by simp [ipmResidualU_def]
  rw [hru0, show -(Sum.elim (0 : n → ℝ) (0 : m₁ → ℝ)) = 0 by ext (i | j) <;> simp] at hKC
  have h0_pair : Sum.elim dx dlam = 0 :=
    Matrix.mulVec_injective_of_isUnit (isUnit_augMatrix hH hD hA C)
      (hKC.trans (Matrix.mulVec_zero _).symm)
  have hdx : dx = 0 := funext fun i ↦ congrFun h0_pair (Sum.inl i)
  have hdlam : dlam = 0 := funext fun j ↦ congrFun h0_pair (Sum.inr j)
  rw [hdx, zero_add, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero] at hdnu
  exact sub_eq_zero.mp (by rw [hdec, hdx, hdlam, hdnu, Matrix.vec3_zero])

/-- Analytic nonsingularity of the diagonally scaled $3 \times 3$ KKT matrix
`scaledFirstAugMatrix H A C s nu` at strictly positive interior-point iterates `s, nu > 0` when
`H` is positive definite and `A` has full row rank (``). -/
theorem isUnit_scaledFirstAugMatrix [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq n]
    [DecidableEq m₁] [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ)
    {s nu : m₂ → ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hs : ∀ i, 0 < s i) (hnu : ∀ i, 0 < nu i) :
    IsUnit (scaledFirstAugMatrix H A C s nu) := by
  rw [← Matrix.linearIndependent_col_iff_isUnit, ← Matrix.mulVec_injective_iff]
  intro v₁ v₂ hv
  have hsub : scaledFirstAugMatrix H A C s nu *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  set dx := fun i ↦ (v₁ - v₂) (Sum.inl (Sum.inl i))
  set dlam := fun j ↦ (v₁ - v₂) (Sum.inl (Sum.inr j))
  set w := fun k ↦ (v₁ - v₂) (Sum.inr k)
  have hdec : v₁ - v₂ = Matrix.vec3 dx dlam w := (Matrix.vec3_surjective (v₁ - v₂)).symm
  let Vhalf : Matrix m₂ m₂ ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (nu i))
  let Vneghalf : Matrix m₂ m₂ ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (nu i))⁻¹)
  have hw_eq : Vneghalf *ᵥ (Vhalf *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal]
    have hone : Matrix.diagonal (fun i ↦ (Real.sqrt (nu i))⁻¹ * Real.sqrt (nu i)) = 1 := by
      convert Matrix.diagonal_one with i
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hnu i)).ne'
    rw [hone, Matrix.one_mulVec]
  have hscaled : scaledFirstAugMatrix H A C s nu *ᵥ Matrix.vec3 dx dlam (Vneghalf *ᵥ (Vhalf *ᵥ w)) =
      -(Matrix.vec3 0 0 (Vhalf *ᵥ 0)) := by
    rw [hw_eq, ← hdec, hsub, Matrix.mulVec_zero, Matrix.vec3_zero, neg_zero]
  have hfirst := (firstAugMatrix_mulVec_iff_scaledFirstAugMatrix hnu).mpr hscaled
  rw [Matrix.vec3_zero, neg_zero] at hfirst
  have hzero := Matrix.mulVec_injective_of_isUnit
    (isUnit_firstAugMatrix hH (posDef_ipmDiagMatrix hs hnu) hA C)
    (hfirst.trans (Matrix.mulVec_zero _).symm)
  obtain ⟨hdx, hdlam, hVw⟩ := Matrix.vec3_eq_zero_iff.mp hzero
  have hw0 : w = 0 := by rw [← hw_eq, hVw, Matrix.mulVec_zero]
  exact sub_eq_zero.mp (by rw [hdec, hdx, hdlam, hw0, Matrix.vec3_zero])

end ReducedSystems

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private def synthHessianFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 0

private def synthEqMatrixFin12 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

private lemma synthHessianFin2_posDef : synthHessianFin2.PosDef := by
  have heq : synthHessianFin2 = Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [synthHessianFin2]
  rw [heq, Matrix.posDef_diagonal_iff]; intro _; norm_num

private lemma synthEqMatrixFin12_hasFullRowRank : synthEqMatrixFin12.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]; intro y
  refine ⟨fun i ↦ if i = 0 then y 0 else 0, ?_⟩
  ext i; fin_cases i; simp [synthEqMatrixFin12, mulVec, dotProduct]

/-- Concrete `[Nontrivial]` synthetic QP witness (`C = 1`, `d = 0`) on `Fin 2` / `Fin 1` / `Fin 2`:
`H = 2 I` is positive definite, `A = [1, 1]` has full row rank, `x* = (1, 0)` is the unique global
KKT minimizer, `x_alt = (1/2, 1/2)` is feasible and non-optimal, and both `ipmDiagMatrix` and
`normalEqMatrix` are positive definite (with `scaledFirstAugMatrix` invertible) at strictly
positive interior-point iterates. -/
theorem exists_synthetic_qp_witness_fin2 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (b : Fin 1 → ℝ) (xStar xAlt sInt nuInt nu : Fin 2 → ℝ) (lam : Fin 1 → ℝ),
      H.PosDef ∧ A.HasFullRowRank ∧
      IsQPGenKKT H c A b (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 xStar lam nu ∧
      (∀ y, IsQPGenOptimal H c A b (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 y ↔ y = xStar) ∧
      IsQPGenFeasible A b (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 xAlt ∧
      ¬ IsQPGenOptimal H c A b (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 xAlt ∧
      (ipmDiagMatrix sInt nuInt).PosDef ∧
      (normalEqMatrix H A (1 : Matrix (Fin 2) (Fin 2) ℝ) (ipmDiagMatrix sInt nuInt)).PosDef ∧
      IsUnit (scaledFirstAugMatrix H A (1 : Matrix (Fin 2) (Fin 2) ℝ) sInt nuInt) := by
  let H := synthHessianFin2; let A := synthEqMatrixFin12; let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 2; let b : Fin 1 → ℝ := fun _ ↦ 1
  let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0; let xAlt : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let lam : Fin 1 → ℝ := fun _ ↦ 0; let nu : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  let sInt : Fin 2 → ℝ := fun _ ↦ 1; let nuInt : Fin 2 → ℝ := fun _ ↦ 2
  have hH : H.PosDef := synthHessianFin2_posDef
  have hA : A.HasFullRowRank := synthEqMatrixFin12_hasFullRowRank
  have hkkt : IsQPGenKKT H c A b C 0 xStar lam nu := by
    rw [isQPGenKKT_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [H, synthHessianFin2, A, synthEqMatrixFin12, C, c, xStar, lam, nu, mulVec, dotProduct]
    · ext i; fin_cases i; simp [A, synthEqMatrixFin12, b, xStar, mulVec, dotProduct]
    · intro i; fin_cases i <;> simp [C, xStar]
    · simp [C, nu, xStar, dotProduct]
    · intro i; fin_cases i <;> simp [nu]
  have hopt : IsQPGenOptimal H c A b C 0 xStar := isQPGenOptimal_of_isQPGenKKT hH.posSemidef hkkt
  have huniq : ∀ y, IsQPGenOptimal H c A b C 0 y ↔ y = xStar := by
    obtain ⟨x₀, _, hx₀_uniq⟩ := existsUnique_isQPGenOptimal_of_posDef hH c A b C 0
      ⟨xStar, (isQPGenOptimal_iff.mp hopt).1⟩
    have hxEq : xStar = x₀ := hx₀_uniq xStar hopt
    intro y; exact ⟨fun hy ↦ (hx₀_uniq y hy).trans hxEq.symm, fun hy ↦ hy ▸ hopt⟩
  have halt_feas : IsQPGenFeasible A b C 0 xAlt := by
    rw [isQPGenFeasible_iff]; refine ⟨?_, fun i ↦ by fin_cases i <;> simp [C, xAlt]⟩
    ext i; fin_cases i; simp [A, synthEqMatrixFin12, b, xAlt, mulVec, dotProduct]
  have halt_not_opt : ¬ IsQPGenOptimal H c A b C 0 xAlt := fun h ↦ by
    have h0 := congrFun ((huniq xAlt).mp h) 0; simp [xAlt, xStar] at h0
  have hs_pos : ∀ i, 0 < sInt i := fun _ ↦ by simp [sInt]
  have hnu_pos : ∀ i, 0 < nuInt i := fun _ ↦ by simp [nuInt]
  have hD : (ipmDiagMatrix sInt nuInt).PosDef := posDef_ipmDiagMatrix hs_pos hnu_pos
  exact ⟨H, c, A, b, xStar, xAlt, sInt, nuInt, nu, lam, hH, hA, hkkt, huniq, halt_feas,
    halt_not_opt, hD, posDef_normalEqMatrix hH hD hA C,
    isUnit_scaledFirstAugMatrix C hH hA hs_pos hnu_pos⟩

/-- Non-vacuity witness on `Fin 2`: existence of an exact solution to `IsSymKKTNewtonStep` and
`IsNonsymKKTNewtonStep` with nonzero step and nonzero residuals. -/
theorem exists_isSymKKTNewtonStep_fin2 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (s nu rg : Fin 2 → ℝ) (re : Fin 1 → ℝ) (ri rc dx : Fin 2 → ℝ)
      (dlam : Fin 1 → ℝ) (dnu ds : Fin 2 → ℝ),
      IsSymKKTNewtonStep H A 1 s nu rg re ri rc dx dlam dnu ds ∧
        IsNonsymKKTNewtonStep H A 1 s nu rg re ri rc dx dlam dnu ds := by
  let H := synthHessianFin2; let A := synthEqMatrixFin12
  let s : Fin 2 → ℝ := fun _ ↦ 1; let nu : Fin 2 → ℝ := fun _ ↦ 1
  let dx : Fin 2 → ℝ := fun _ ↦ 1; let dlam : Fin 1 → ℝ := fun _ ↦ 1
  let dnu : Fin 2 → ℝ := fun _ ↦ 1; let ds : Fin 2 → ℝ := fun _ ↦ 1
  let rg : Fin 2 → ℝ := -((-H) *ᵥ dx + Aᵀ *ᵥ dlam + (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ dnu)
  let re : Fin 1 → ℝ := -(A *ᵥ dx)
  let ri : Fin 2 → ℝ := -((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ dx - ds)
  let rc : Fin 2 → ℝ := -(Matrix.diagonal s *ᵥ dnu + Matrix.diagonal nu *ᵥ ds)
  have hsym : IsSymKKTNewtonStep H A 1 s nu rg re ri rc dx dlam dnu ds := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rg, re, ri, rc]
  exact ⟨H, A, s, nu, rg, re, ri, rc, dx, dlam, dnu, ds, hsym,
    isNonsymKKTNewtonStep_iff_isSymKKTNewtonStep.mpr hsym⟩

/-- Non-tautology witness on `Fin 2`: existence of a step failing both `IsSymKKTNewtonStep` and
`IsNonsymKKTNewtonStep`. -/
theorem exists_not_isSymKKTNewtonStep_fin2 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (s nu rg : Fin 2 → ℝ) (re : Fin 1 → ℝ) (ri rc dx : Fin 2 → ℝ)
      (dlam : Fin 1 → ℝ) (dnu ds : Fin 2 → ℝ),
      ¬ IsSymKKTNewtonStep H A 1 s nu rg re ri rc dx dlam dnu ds ∧
        ¬ IsNonsymKKTNewtonStep H A 1 s nu rg re ri rc dx dlam dnu ds := by
  refine ⟨synthHessianFin2, synthEqMatrixFin12, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, 0, 0, 0, 0, 0, 0, 0, ?_, ?_⟩
  · intro h; have h0 := congrFun h.1 0; simp at h0
  · intro h; have h0 := congrFun h.1 0; simp at h0

end Witnesses

end Papers.arxiv_2104_12916

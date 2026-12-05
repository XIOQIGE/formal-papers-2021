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

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockDiagonalPreconditioner
public import PaperLib.NumericalAnalysis.SaddlePoint.ConstraintPreconditioner
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2104_12916.KKTSystems

/-!
# Inequality-Constraint Reduced KKT System, IPM Preconditioners, and Conditioning Metrics

Formalization of Sections 3, 4.0, 4.1, and 6.2 (plus source-discrepancy counterexamples) of:

> Samah Karim and Edgar Solomonik,
> *Efficient Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy*,
> `arXiv:2104.12916`, *SIAM Journal on Matrix Analysis and Applications* (2022), under standard
> Lean axioms.

1. **Augmented-system IPM preconditioners (Section 3)**: the SPD primal block
   `ipmAugPosBlock` ($G = H + C^\top D^{-1} C$), dual-sign equivalence between `augMatrix` and
   `fromBlocks G Aᵀ A 0`, IPM constraint preconditioner `ipmConstraintPrecond` ($P_{CP}$), IPM
   Rees--Greif preconditioner `ipmReesGreifPrecond` ($P_{RG}$) with positive definiteness and
   spectral enclosure, and a counterexample on genuine IPM data showing that the negative-sign
   definition $G^{(k)} = -(H + C^\top D^{-1} C)$ in `other-preconditioners.tex:22` violates
   positive semidefiniteness and makes $P_{RG}$ singular.
2. **Inequality-constraint reduced system (Section 4.0)**: the iteration-invariant KKT subsystem
   `kktSubsystem` ($F = \mathrm{saddlePointMatrix}\;H\;A$) with nonsingularity, Haynsworth inertia,
   and $2 \times 2$ block inverse; the reduced matrix `ineqReducedMatrix` ($K_F$) and RHS
   `ineqReducedRhs` ($r_\nu$); exact Schur-complement linear-system and primal-dual recovery
   equivalence (`firstAugMatrix_mulVec_iff_ineqReducedMatrix`); explicit Schur-projected Hessian
   expansion $K_F = D + C H^{-1}(H - \bar{H}_A)H^{-1} C^\top$; positive definiteness
   `posDef_ineqReducedMatrix`; and a counterexample on genuine IPM data for the informal prose
   residual formula $r_i - D r_c$ in `performance-analysis.tex:91,159`.
3. **Low- and high-degree-of-freedom preconditioners & conditioning metrics (Sections 4.1, 6.2)**:
   `degreesOfFreedom` ($|n| - |m_1|$), `lowDofPrecond` ($P_L = D$), `highDofPrecond`
   ($P_H = D + C H^{-1} C^\top$), diagonal-Hessian variant `highDofDiagPrecond`
   ($D + C\,\mathrm{diag}(H)^{-1} C^\top$), exact zero/full equality-constraint regime identities,
   and geometric-mean conditioning metrics `geomMeanOver` and `condImprovementRatio`.

## Main declarations

- Section 3: `ipmAugPosBlock`, `augMatrix_mulVec_iff_posBlock_saddlePoint`, `ipmConstraintPrecond`,
  `ipmConstraintPrecond_inv_eq_factor`, `ipmReesGreifPrecond`, `posDef_ipmReesGreifPrecond`,
  `eigenvalue_ipmReesGreifPrecond_mem`, `exists_other_preconditioners_sign_counterexample`.
- Section 4.0: `kktSubsystem`, `isUnit_kktSubsystem`, `posInertia_kktSubsystem`,
  `negInertia_kktSubsystem`, `kktSubsystem_inv_eq`, `ineqReducedMatrix`, `ineqReducedRhs`,
  `firstAugMatrix_mulVec_iff_ineqReducedMatrix`, `ineqReducedMatrix_eq_add_schurProj`,
  `posDef_ineqReducedMatrix`, `exists_ipmResidualA_formula_discrepancy_counterexample`.
- Sections 4.1 & 6.2: `degreesOfFreedom`, `lowDofPrecond`, `highDofPrecond`, `highDofDiagPrecond`,
  `posDef_lowDofPrecond`, `posDef_highDofPrecond`, `posDef_highDofDiagPrecond`,
  `highDofPrecond_one`, `ineqReducedMatrix_eq_lowDofPrecond_of_card_eq`,
  `ineqReducedMatrix_eq_highDofPrecond_of_isEmpty`, `geomMeanOver`, `logb_ten_geomMeanOver`,
  `condImprovementRatio`, `one_lt_condImprovementRatio_iff`.

## Source correspondence

Corresponds to `arXiv:2104.12916`:
- `other-preconditioners.tex` (``): ``,
  ``, ``, ``.
- `schur-complement-preconditioning.tex` (``): ``,
  ``, ``, ``, ``,
  ``.
- `preconditioners.tex` (``): ``, ``,
  diagonal-$H$ and $C = I$ specializations.
- `results-cond.tex` & `cutest_cond_table.tex`: ``,
  `geomMeanOver`, `condImprovementRatio`.

## Formalization Notes

1. `other-preconditioners.tex` (lines 19--22) states $G^{(k)} \succeq 0$ and then writes
   $G^{(k)} = -(H + C^\top (D^{(k)})^{-1} C)$; for $H, D^{(k)} \succ 0$ this is negative definite
   and can render $P_{RG}$ singular (`exists_other_preconditioners_sign_counterexample`), whereas
   negating the first block equation gives $G^{(k)} = H + C^\top (D^{(k)})^{-1} C \succ 0$ matching
   `introduction.tex:149` and `performance-analysis.tex:137`.
2. `performance-analysis.tex` (lines 91 and 159) writes $r_a = r_i - D r_c$ instead of the exact
   formula $r_a = r_i + V^{-1} r_c$ (`exists_ipmResidualA_formula_discrepancy_counterexample`).
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2104_12916

private lemma isUnit_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)

private lemma isUnit_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)

/-! ### 1. Section 3: Augmented-System IPM Preconditioners & Sign Repair -/

section AugmentedSystemPreconditioners
variable {n m₁ m₂ : Type*}

/-- Positive-definite $(1,1)$ primal Hessian block `G = H + Cᵀ * D⁻¹ * C` obtained by negating the
first block equation of `augMatrix` (`introduction.tex:149`, `performance-analysis.tex:137`). -/
noncomputable def ipmAugPosBlock [Fintype m₂] [DecidableEq m₂] (H : Matrix n n ℝ)
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) : Matrix n n ℝ :=
  H + Cᵀ * D⁻¹ * C

/-- Definitional unfolding of `ipmAugPosBlock`. -/
theorem ipmAugPosBlock_def [Fintype m₂] [DecidableEq m₂] (H : Matrix n n ℝ)
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    ipmAugPosBlock H C D = H + Cᵀ * D⁻¹ * C := by rfl

/-- `ipmAugPosBlock H C D` is positive definite whenever `H` and `D` are positive definite. -/
theorem posDef_ipmAugPosBlock [Finite n] [Fintype m₂] [DecidableEq m₂] {H : Matrix n n ℝ}
    {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hD : D.PosDef) (C : Matrix m₂ n ℝ) :
    (ipmAugPosBlock H C D).PosDef :=
  posDef_hessianPlusInequality hH hD C

/-- Exact linear-system sign-flip equivalence between `augMatrix` (`[[-G, Aᵀ], [A, 0]]`) and the
standard positive-$(1,1)$-block saddle-point system `[[G, Aᵀ], [A, 0]]` via `dlam ↦ -dlam`. -/
theorem augMatrix_mulVec_iff_posBlock_saddlePoint [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) (dx ru : n → ℝ) (dlam re : m₁ → ℝ) :
    augMatrix H A C D *ᵥ Sum.elim dx dlam = -(Sum.elim ru re) ↔
      Matrix.fromBlocks (ipmAugPosBlock H C D) Aᵀ A 0 *ᵥ Sum.elim dx (-dlam) =
        Sum.elim ru (-re) := by
  rw [augMatrix_def, ipmAugPosBlock_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Matrix.mulVec_neg, neg_zero,
    add_zero, Matrix.neg_mulVec]
  constructor <;> intro h <;> ext (i | j)
  · have hi := congrFun h (Sum.inl i)
    simp only [Pi.neg_apply, Sum.elim_inl, Pi.add_apply] at hi ⊢; linarith
  · have hj := congrFun h (Sum.inr j)
    simp only [Pi.neg_apply, Sum.elim_inr] at hj ⊢; exact hj
  · have hi := congrFun h (Sum.inl i)
    simp only [Pi.neg_apply, Sum.elim_inl, Pi.add_apply] at hi ⊢; linarith
  · have hj := congrFun h (Sum.inr j)
    simp only [Pi.neg_apply, Sum.elim_inr] at hj ⊢; exact hj

/-- IPM constraint preconditioner `P_CP = [[E, Aᵀ], [A, 0]]` (``). -/
def ipmConstraintPrecond (E : Matrix n n ℝ) (A : Matrix m₁ n ℝ) :
    Matrix (n ⊕ m₁) (n ⊕ m₁) ℝ :=
  Matrix.constraintPrecond E A

/-- Definitional unfolding of `ipmConstraintPrecond`. -/
theorem ipmConstraintPrecond_def (E : Matrix n n ℝ) (A : Matrix m₁ n ℝ) :
    ipmConstraintPrecond E A = Matrix.constraintPrecond E A := by rfl

/-- Explicit block-LDU inverse of `ipmConstraintPrecond E A` (``). -/
theorem ipmConstraintPrecond_inv_eq_factor [Fintype n] [Fintype m₁] [DecidableEq n]
    [DecidableEq m₁] {E : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (hE : IsUnit E) (hS : IsUnit (A * E⁻¹ * Aᵀ)) :
    (ipmConstraintPrecond E A)⁻¹ =
      Matrix.fromBlocks 1 (-(E⁻¹ * Aᵀ)) 0 1 *
        Matrix.fromBlocks E⁻¹ 0 0 (-(A * E⁻¹ * Aᵀ)⁻¹) *
        Matrix.fromBlocks 1 0 (-(A * E⁻¹)) 1 :=
  Matrix.constraintPrecond_inv_eq_factor hE hS

/-- Keller--Gould--Wathen multiplicity bound for `ipmConstraintPrecond` on the IPM saddle-point
matrix `fromBlocks (ipmAugPosBlock H C D) Aᵀ A 0`: eigenvalue `1` has algebraic multiplicity at
least `2 * Fintype.card m₁`. -/
theorem two_mul_card_le_rootMultiplicity_one_ipmConstraintPrecond [Fintype n] [Fintype m₁]
    [Fintype m₂] [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂]
    (H : Matrix n n ℝ) {E : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) (hP : IsUnit (ipmConstraintPrecond E A)) (hA : A.HasFullRowRank) :
    2 * Fintype.card m₁ ≤
      ((ipmConstraintPrecond E A)⁻¹ *
        Matrix.fromBlocks (ipmAugPosBlock H C D) Aᵀ A 0).charpoly.rootMultiplicity 1 :=
  Matrix.two_mul_card_le_rootMultiplicity_charpoly_one_constraintPrecond hP hA

/-- IPM Rees--Greif block-diagonal augmented Lagrangian preconditioner
`P_RG = [[(H + Cᵀ D⁻¹ C) + Aᵀ W⁻¹ A, 0], [0, W]]` (``). -/
noncomputable def ipmReesGreifPrecond [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ)
    (W : Matrix m₁ m₁ ℝ) : Matrix (n ⊕ m₁) (n ⊕ m₁) ℝ :=
  Matrix.blockDiagALPrecond (ipmAugPosBlock H C D) A W

/-- Definitional unfolding of `ipmReesGreifPrecond`. -/
theorem ipmReesGreifPrecond_def [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ)
    (W : Matrix m₁ m₁ ℝ) :
    ipmReesGreifPrecond H A C D W = Matrix.blockDiagALPrecond (ipmAugPosBlock H C D) A W := by rfl

/-- `ipmReesGreifPrecond H A C D W` is symmetric positive definite whenever `H`, `D`, and `W` are
positive definite. -/
theorem posDef_ipmReesGreifPrecond [Finite n] [Fintype m₁] [Fintype m₂] [DecidableEq m₁]
    [DecidableEq m₂] {H : Matrix n n ℝ} (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    {D : Matrix m₂ m₂ ℝ} {W : Matrix m₁ m₁ ℝ}
    (hH : H.PosDef) (hD : D.PosDef) (hW : W.PosDef) :
    (ipmReesGreifPrecond H A C D W).PosDef :=
  Matrix.posDef_blockDiagALPrecond_of_posDef A (posDef_ipmAugPosBlock hH hD C) hW

/-- Rees--Greif SPD spectral enclosure for the IPM augmented system: every real eigenvalue of
`(ipmReesGreifPrecond H A C D W)⁻¹ * fromBlocks (ipmAugPosBlock H C D) Aᵀ A 0` lies in
`{1} ∪ (-1, 0)`. -/
theorem eigenvalue_ipmReesGreifPrecond_mem [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq n]
    [DecidableEq m₁] [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ)
    {D : Matrix m₂ m₂ ℝ} {W : Matrix m₁ m₁ ℝ}
    (hH : H.PosDef) (hD : D.PosDef) (hW : W.PosDef) (hA : A.HasFullRowRank) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ ((ipmReesGreifPrecond H A C D W)⁻¹ *
      Matrix.fromBlocks (ipmAugPosBlock H C D) Aᵀ A 0)) :
    μ = 1 ∨ μ ∈ Set.Ioo (-1 : ℝ) 0 :=
  Matrix.eigenvalue_blockDiagALPrecond_mem_of_posDef (posDef_ipmAugPosBlock hH hD C) hW hA hμ

/-- Geometric multiplicity of eigenvalue `1` for `ipmReesGreifPrecond` is at least `Fintype.card n`.
-/
theorem card_le_finrank_eigenspace_one_ipmReesGreifPrecond [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ} {W : Matrix m₁ m₁ ℝ}
    (hH : H.PosDef) (hD : D.PosDef) (hW : W.PosDef) :
    Fintype.card n ≤ Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' ((ipmReesGreifPrecond H A C D W)⁻¹ *
        Matrix.fromBlocks (ipmAugPosBlock H C D) Aᵀ A 0)) 1) := by
  have hG := posDef_ipmAugPosBlock hH hD C
  refine Matrix.card_le_finrank_eigenspace_one_blockDiagALPrecond hG.posSemidef hW
    (eq_bot_iff.mpr fun x ⟨hGx, _⟩ ↦ ?_)
  have hGx' : ipmAugPosBlock H C D *ᵥ x = 0 := hGx
  exact hG.mulVec_injective (by simpa only [Matrix.mulVec_zero] using hGx')

/-- Exact augmented-Lagrangian linear system equivalence (`other-preconditioners.tex:90-100`). -/
theorem ipmReesGreif_augmented_mulVec_eq_iff [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) (W : Matrix m₁ m₁ ℝ) (x b : n → ℝ) (y c : m₁ → ℝ) :
    Matrix.fromBlocks (ipmAugPosBlock H C D) Aᵀ A 0 *ᵥ Sum.elim x y = Sum.elim b c ↔
      Matrix.fromBlocks (ipmAugPosBlock H C D + Aᵀ * W⁻¹ * A) Aᵀ A 0 *ᵥ Sum.elim x y =
        Sum.elim (b + Aᵀ *ᵥ (W⁻¹ *ᵥ c)) c :=
  Matrix.augmented_saddlePoint_mulVec_eq_iff (ipmAugPosBlock H C D) A W x b y c

/-- Counterexample for `other-preconditioners.tex:19-22`: on genuine `Fin 2` / `Fin 1` / `Fin 2`
IPM data (`H.PosDef`, `A.HasFullRowRank`, `s, nu > 0`, `W.PosDef`), the negative-sign block
`G_neg = -(H + Cᵀ * D⁻¹ * C)` is not positive semidefinite and renders
`Matrix.blockDiagALPrecond G_neg A W` singular, whereas `ipmReesGreifPrecond H A C D W` is SPD. -/
theorem exists_other_preconditioners_sign_counterexample :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (s nu : Fin 2 → ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ),
      H.PosDef ∧ A.HasFullRowRank ∧ (∀ i, 0 < s i) ∧ (∀ i, 0 < nu i) ∧ W.PosDef ∧
      ¬ (-(H + Cᵀ * (ipmDiagMatrix s nu)⁻¹ * C)).PosSemidef ∧
      ¬ IsUnit (Matrix.blockDiagALPrecond (-(H + Cᵀ * (ipmDiagMatrix s nu)⁻¹ * C)) A W) ∧
      (ipmReesGreifPrecond H A C (ipmDiagMatrix s nu) W).PosDef := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let s : Fin 2 → ℝ := fun _ ↦ 1
  let nu : Fin 2 → ℝ := fun _ ↦ 1
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![(1 / 2 : ℝ)]
  have hH : H.PosDef := Matrix.PosDef.one
  have hA : A.HasFullRowRank := Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun j ↦ if j = 0 then y 0 else 0, by ext i; fin_cases i; simp [A, mulVec, dotProduct]⟩
  have hs : ∀ i, 0 < s i := fun _ ↦ one_pos
  have hnu : ∀ i, 0 < nu i := fun _ ↦ one_pos
  have hW : W.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  have hD_inv : (ipmDiagMatrix s nu)⁻¹ = 1 := by
    rw [ipmDiagMatrix_inv_eq_diagonal (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)]
    convert Matrix.diagonal_one with i; simp
  have hWinv : W⁻¹ = Matrix.diagonal ![(2 : ℝ)] := Matrix.inv_eq_left_inv <| by
    ext i j; fin_cases i; fin_cases j; simp [W, Matrix.mul_apply]
  refine ⟨H, A, C, s, nu, W, hH, hA, hs, hnu, hW, ?_, ?_,
    posDef_ipmReesGreifPrecond A C hH (posDef_ipmDiagMatrix hs hnu) hW⟩
  · intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg (![1, 0] : Fin 2 → ℝ)
    rw [hD_inv] at hnn
    simp [H, C, mulVec, dotProduct] at hnn; linarith
  · intro hunit
    have hzero : Matrix.blockDiagALPrecond (-(H + Cᵀ * (ipmDiagMatrix s nu)⁻¹ * C)) A W *ᵥ
        Sum.elim (![1, 0] : Fin 2 → ℝ) (0 : Fin 1 → ℝ) = 0 := by
      rw [Matrix.blockDiagALPrecond_mulVec_sumElim, hD_inv, hWinv]
      ext (i | j)
      · fin_cases i
        · simp [H, C, A, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
        · simp [H, C, A, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]
      · fin_cases j; simp
    have hinj := Matrix.mulVec_injective_of_isUnit hunit
      (hzero.trans (Matrix.mulVec_zero _).symm)
    have h10 := congrFun hinj (Sum.inl 0)
    norm_num at h10

end AugmentedSystemPreconditioners

/-! ### 2. Section 4.0: KKT Subsystem `F` and Inequality-Constraint Reduced System `K_F` -/

section InequalityReducedSystem
variable {n m₁ m₂ : Type*}

/-- Iteration-invariant equality-constrained KKT subsystem
`F = [[-H, Aᵀ], [A, 0]] = Matrix.saddlePointMatrix H A` (``). -/
def kktSubsystem (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) :
    Matrix (n ⊕ m₁) (n ⊕ m₁) ℝ :=
  Matrix.saddlePointMatrix H A

/-- Definitional unfolding of `kktSubsystem`. -/
theorem kktSubsystem_def (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) :
    kktSubsystem H A = Matrix.saddlePointMatrix H A := by rfl

/-- `kktSubsystem H A` is symmetric whenever `H` is symmetric. -/
theorem isSymm_kktSubsystem {H : Matrix n n ℝ} (hH : H.IsSymm) (A : Matrix m₁ n ℝ) :
    (kktSubsystem H A).IsSymm :=
  Matrix.isSymm_saddlePointMatrix hH A

/-- Nonsingularity of `kktSubsystem H A` when `H` is positive definite and `A` has full row rank
(`schur-complement-preconditioning.tex:60-61`). -/
theorem isUnit_kktSubsystem [Fintype n] [Fintype m₁] [DecidableEq n] [DecidableEq m₁]
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank) :
    IsUnit (kktSubsystem H A) :=
  Matrix.isUnit_saddlePointMatrix_of_posDef hH hA

/-- Haynsworth positive inertia of `kktSubsystem H A`: equals `Fintype.card m₁`
(`schur-complement-preconditioning.tex:68`). -/
theorem posInertia_kktSubsystem [Fintype n] [Fintype m₁]
    {H : Matrix n n ℝ} (hH : H.PosDef) {A : Matrix m₁ n ℝ} (hA : A.HasFullRowRank) :
    (Matrix.isHermitian_saddlePointMatrix hH.isHermitian A).posInertia = Fintype.card m₁ := by
  classical exact Matrix.posInertia_saddlePointMatrix hH hA

/-- Haynsworth negative inertia of `kktSubsystem H A`: equals `Fintype.card n`
(`schur-complement-preconditioning.tex:68`). -/
theorem negInertia_kktSubsystem [Fintype n] [Fintype m₁]
    {H : Matrix n n ℝ} (hH : H.PosDef) {A : Matrix m₁ n ℝ} (hA : A.HasFullRowRank) :
    (Matrix.isHermitian_saddlePointMatrix hH.isHermitian A).negInertia = Fintype.card n := by
  classical exact Matrix.negInertia_saddlePointMatrix hH hA

/-- Sylvester signature of `kktSubsystem H A`: equals `|m₁| - |n|`. -/
theorem signature_kktSubsystem [Fintype n] [Fintype m₁]
    {H : Matrix n n ℝ} (hH : H.PosDef) {A : Matrix m₁ n ℝ} (hA : A.HasFullRowRank) :
    Matrix.signature (kktSubsystem H A) = (Fintype.card m₁ : ℤ) - (Fintype.card n : ℤ) := by
  classical exact Matrix.signature_saddlePointMatrix hH hA

/-- Explicit $2 \times 2$ block inverse of `kktSubsystem H A` (``). -/
theorem kktSubsystem_inv_eq [Fintype n] [Fintype m₁] [DecidableEq n] [DecidableEq m₁]
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (kktSubsystem H A)⁻¹ =
      Matrix.fromBlocks
        (-H⁻¹ + H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹)
        (H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹)
        ((A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹)
        (A * H⁻¹ * Aᵀ)⁻¹ :=
  Matrix.saddlePointMatrix_inv_eq hH.isUnit (hA.posDef_mul_inv_mul_transpose hH).isUnit

/-- Inequality-constraint reduced Schur-complement matrix
`K_F = D - [C, 0] * F⁻¹ * [Cᵀ; 0]` (``, ``). -/
noncomputable def ineqReducedMatrix [Fintype n] [Fintype m₁] [DecidableEq n] [DecidableEq m₁]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    Matrix m₂ m₂ ℝ :=
  D - Matrix.fromCols C 0 * (kktSubsystem H A)⁻¹ * Matrix.fromRows Cᵀ 0

/-- Definitional unfolding of `ineqReducedMatrix`. -/
theorem ineqReducedMatrix_def [Fintype n] [Fintype m₁] [DecidableEq n] [DecidableEq m₁]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    ineqReducedMatrix H A C D =
      D - Matrix.fromCols C 0 * (kktSubsystem H A)⁻¹ * Matrix.fromRows Cᵀ 0 := by rfl

/-- Right-hand side `r_ν = -r_a + [C, 0] * F⁻¹ *ᵥ (r_g ⊕ᵥ r_e)` of the inequality-constraint
reduced system (``). -/
noncomputable def ineqReducedRhs [Fintype n] [Fintype m₁] [DecidableEq n] [DecidableEq m₁]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    (rg : n → ℝ) (re : m₁ → ℝ) (ra : m₂ → ℝ) : m₂ → ℝ :=
  -ra + (Matrix.fromCols C 0 * (kktSubsystem H A)⁻¹) *ᵥ Sum.elim rg re

/-- Definitional unfolding of `ineqReducedRhs`. -/
theorem ineqReducedRhs_def [Fintype n] [Fintype m₁] [DecidableEq n] [DecidableEq m₁]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ)
    (rg : n → ℝ) (re : m₁ → ℝ) (ra : m₂ → ℝ) :
    ineqReducedRhs H A C rg re ra =
      -ra + (Matrix.fromCols C 0 * (kktSubsystem H A)⁻¹) *ᵥ Sum.elim rg re := by rfl

/-- Exact Schur-complement equivalence between the $3 \times 3$ first augmented KKT system
(``) and the $m_2 \times m_2$ inequality-constraint reduced system
(``) paired with primal-equality step recovery (``).
-/
theorem firstAugMatrix_mulVec_iff_ineqReducedMatrix [Fintype n] [Fintype m₁] [Fintype m₂]
    [DecidableEq n] [DecidableEq m₁] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) (hH : H.PosDef) (hA : A.HasFullRowRank)
    (dx rg : n → ℝ) (dlam re : m₁ → ℝ) (dnu ra : m₂ → ℝ) :
    firstAugMatrix H A C D *ᵥ Matrix.vec3 dx dlam dnu = -(Matrix.vec3 rg re ra) ↔
      ineqReducedMatrix H A C D *ᵥ dnu = ineqReducedRhs H A C rg re ra ∧
        kktSubsystem H A *ᵥ Sum.elim dx dlam = -(Sum.elim (rg + Cᵀ *ᵥ dnu) re) := by
  have hF_unit := isUnit_kktSubsystem hH hA
  have hsplit : firstAugMatrix H A C D *ᵥ Matrix.vec3 dx dlam dnu = -(Matrix.vec3 rg re ra) ↔
      kktSubsystem H A *ᵥ Sum.elim dx dlam = -(Sum.elim (rg + Cᵀ *ᵥ dnu) re) ∧
        Matrix.fromCols C 0 *ᵥ Sum.elim dx dlam + D *ᵥ dnu = -ra := by
    rw [firstAugMatrix_def, kktSubsystem_def, Matrix.saddlePointMatrix_def,
      Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_neg, Matrix.vec3_ext_iff,
      Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h3⟩
      ext (i | j)
      · have hi := congrFun h1 i
        simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
      · exact congrFun h2 j
    · rintro ⟨h12, h3⟩
      refine ⟨?_, ?_, h3⟩
      · ext i; have hi := congrFun h12 (Sum.inl i)
        simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
      · ext j; exact congrFun h12 (Sum.inr j)
  have hF_inv : kktSubsystem H A *ᵥ Sum.elim dx dlam = -(Sum.elim (rg + Cᵀ *ᵥ dnu) re) ↔
      Sum.elim dx dlam = -((kktSubsystem H A)⁻¹ *ᵥ Sum.elim (rg + Cᵀ *ᵥ dnu) re) := by
    constructor <;> intro h
    · rw [← Matrix.mulVec_neg, ← h, Matrix.mulVec_mulVec, isUnit_inv_mul hF_unit, Matrix.one_mulVec]
    · rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, isUnit_mul_inv hF_unit, Matrix.one_mulVec]
  have hrhs_split : Sum.elim (rg + Cᵀ *ᵥ dnu) re =
      Sum.elim rg re + Matrix.fromRows Cᵀ 0 *ᵥ dnu := by
    rw [Matrix.fromRows_mulVec, Matrix.zero_mulVec]
    ext (i | j) <;> simp
  rw [hsplit]
  constructor
  · rintro ⟨h12, h3⟩
    refine ⟨?_, h12⟩
    have hxy := hF_inv.mp h12
    rw [hxy, hrhs_split, Matrix.mulVec_add, neg_add, Matrix.mulVec_add, Matrix.mulVec_neg,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h3
    rw [ineqReducedMatrix_def, ineqReducedRhs_def, Matrix.sub_mulVec]
    ext i; have hi := congrFun h3 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
  · rintro ⟨hkf, h12⟩
    refine ⟨h12, ?_⟩
    have hxy := hF_inv.mp h12
    rw [ineqReducedMatrix_def, ineqReducedRhs_def, Matrix.sub_mulVec] at hkf
    rw [hxy, hrhs_split, Matrix.mulVec_add, neg_add, Matrix.mulVec_add, Matrix.mulVec_neg,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    ext i; have hi := congrFun hkf i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith

/-- Explicit inverse expansion `K_F = D + C * (H⁻¹ - H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹) * Cᵀ`
(``, line 163). -/
theorem ineqReducedMatrix_eq_add_inv_sub [Fintype n] [Fintype m₁] [DecidableEq n] [DecidableEq m₁]
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ)
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    ineqReducedMatrix H A C D =
      D + C * (H⁻¹ - H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹) * Cᵀ := by
  have htop : Matrix.fromCols C (0 : Matrix m₂ m₁ ℝ) * (kktSubsystem H A)⁻¹ *
      Matrix.fromRows Cᵀ (0 : Matrix m₁ m₂ ℝ) =
      C * (-H⁻¹ + H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹) * Cᵀ := by
    rw [kktSubsystem_inv_eq hH hA]
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hneg : -H⁻¹ + H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹ =
      -(H⁻¹ - H⁻¹ * Aᵀ * (A * H⁻¹ * Aᵀ)⁻¹ * A * H⁻¹) := by abel
  rw [ineqReducedMatrix_def, htop, hneg, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]

/-- Factored Schur-projected Hessian identity
`K_F = D + C * H⁻¹ * (H - schurProjHessian H A) * H⁻¹ * Cᵀ` (``, line 164). -/
theorem ineqReducedMatrix_eq_add_schurProj [Fintype n] [Fintype m₁] [DecidableEq n]
    [DecidableEq m₁] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) (hH : H.PosDef) (hA : A.HasFullRowRank) :
    ineqReducedMatrix H A C D =
      D + C * H⁻¹ * (H - Matrix.schurProjHessian H A) * H⁻¹ * Cᵀ := by
  rw [ineqReducedMatrix_eq_add_inv_sub C D hH hA, Matrix.inv_sub_inv_mul_schurProj_eq hH]
  simp only [Matrix.schurProjHessian_def, Matrix.mul_assoc]

/-- Symmetry of `ineqReducedMatrix H A C D` when `H` is positive definite, `A` has full row rank,
and `D` is symmetric. -/
theorem isSymm_ineqReducedMatrix [Fintype n] [Fintype m₁] [DecidableEq n] [DecidableEq m₁]
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.IsSymm) :
    (ineqReducedMatrix H A C D).IsSymm := by
  rw [ineqReducedMatrix_eq_add_schurProj C D hH hA]
  have hres := (Matrix.posSemidef_sub_schurProjHessian hH hA).isHermitian.isSymm
  have hHinv := hH.inv.isHermitian.isSymm
  rw [Matrix.IsSymm, Matrix.transpose_add, hD.eq]
  congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hres.eq, hHinv.eq, Matrix.mul_assoc]

/-- **Positive definiteness of `ineqReducedMatrix`** (`schur-complement-preconditioning.tex:167`):
when `H` and `D` are positive definite and `A` has full row rank, `ineqReducedMatrix H A C D` is
symmetric positive definite because it is the sum of `D > 0` and the congruent PSD term
`(C * H⁻¹) * (H - schurProjHessian H A) * (C * H⁻¹)ᵀ ≥ 0`. -/
theorem posDef_ineqReducedMatrix [Fintype n] [Fintype m₁] [Finite m₂] [DecidableEq n]
    [DecidableEq m₁] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ)
    {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) :
    (ineqReducedMatrix H A C D).PosDef := by
  rw [ineqReducedMatrix_eq_add_schurProj C D hH hA]
  have hpsd_mid := Matrix.posSemidef_sub_schurProjHessian hH hA
  have hHinv_symm : (H⁻¹)ᵀ = H⁻¹ := hH.inv.isHermitian.isSymm.eq
  have hrew : C * H⁻¹ * (H - Matrix.schurProjHessian H A) * H⁻¹ * Cᵀ =
      (H⁻¹ * Cᵀ)ᵀ * (H - Matrix.schurProjHessian H A) * (H⁻¹ * Cᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hHinv_symm]
    simp only [Matrix.mul_assoc]
  rw [hrew]
  have hpsd : ((H⁻¹ * Cᵀ)ᵀ * (H - Matrix.schurProjHessian H A) * (H⁻¹ * Cᵀ)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hpsd_mid.conjTranspose_mul_mul_same (H⁻¹ * Cᵀ)
  exact hD.add_posSemidef hpsd

/-- Counterexample for `performance-analysis.tex:91,159`: on genuine `Fin 2` / `Fin 1` / `Fin 2`
IPM data (`H.PosDef`, `A.HasFullRowRank`, `s, nu > 0`) and an exact $4 \times 4$ Newton step
`(dx, dlam, dnu, ds)`, the prose expression `ri - D *ᵥ rc` differs from `ipmResidualA nu ri rc` and
breaks equivalence with the $3 \times 3$ first augmented system. -/
theorem exists_ipmResidualA_formula_discrepancy_counterexample :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (s nu rg : Fin 2 → ℝ) (re : Fin 1 → ℝ)
      (ri rc dx : Fin 2 → ℝ) (dlam : Fin 1 → ℝ) (dnu ds : Fin 2 → ℝ),
      H.PosDef ∧ A.HasFullRowRank ∧ (∀ i, 0 < s i) ∧ (∀ i, 0 < nu i) ∧
      IsSymKKTNewtonStep H A C s nu rg re ri rc dx dlam dnu ds ∧
      ri - ipmDiagMatrix s nu *ᵥ rc ≠ ipmResidualA nu ri rc ∧
      firstAugMatrix H A C (ipmDiagMatrix s nu) *ᵥ Matrix.vec3 dx dlam dnu ≠
        -(Matrix.vec3 rg re (ri - ipmDiagMatrix s nu *ᵥ rc)) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let s : Fin 2 → ℝ := fun _ ↦ 1; let nu : Fin 2 → ℝ := fun _ ↦ 1
  let dx : Fin 2 → ℝ := 0; let dlam : Fin 1 → ℝ := 0
  let dnu : Fin 2 → ℝ := 0; let ds : Fin 2 → ℝ := fun _ ↦ -1
  let rg : Fin 2 → ℝ := 0; let re : Fin 1 → ℝ := 0
  let ri : Fin 2 → ℝ := fun _ ↦ -1; let rc : Fin 2 → ℝ := fun _ ↦ 1
  have hH : H.PosDef := Matrix.PosDef.one
  have hA : A.HasFullRowRank := Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun j ↦ if j = 0 then y 0 else 0, by ext i; fin_cases i; simp [A, mulVec, dotProduct]⟩
  have hs : ∀ i, 0 < s i := fun _ ↦ one_pos
  have hnu : ∀ i, 0 < nu i := fun _ ↦ one_pos
  have hsym : IsSymKKTNewtonStep H A C s nu rg re ri rc dx dlam dnu ds := by
    rw [isSymKKTNewtonStep_iff]
    refine ⟨by simp [dx, dlam, dnu, rg], by simp [dx, re], ?_, ?_⟩
    · ext i; fin_cases i <;> simp [C, dx, ds, ri]
    · ext i; fin_cases i <;> simp [s, nu, dnu, ds, rc]
  have hD_eq : ipmDiagMatrix s nu = 1 := by
    rw [ipmDiagMatrix_eq_diagonal (fun _ ↦ one_ne_zero)]
    convert Matrix.diagonal_one with i; simp [s]
  have hV_inv : (Matrix.diagonal nu)⁻¹ = 1 := by
    have hdiag : Matrix.diagonal nu = 1 := by convert Matrix.diagonal_one
    rw [hdiag, inv_one]
  have hne_ra : ri - ipmDiagMatrix s nu *ᵥ rc ≠ ipmResidualA nu ri rc := fun h ↦ by
    have h0 := congrFun h 0
    rw [hD_eq, ipmResidualA_def, hV_inv] at h0
    simp [ri, rc] at h0
    norm_num at h0
  refine ⟨H, A, C, s, nu, rg, re, ri, rc, dx, dlam, dnu, ds, hH, hA, hs, hnu, hsym, hne_ra,
    fun hwrong ↦ hne_ra ?_⟩
  have hexact := ((isSymKKTNewtonStep_iff_firstAugMatrix (fun _ ↦ one_ne_zero)).mp hsym).1
  have heq := neg_inj.mp (hexact.symm.trans hwrong)
  exact (Matrix.vec3_ext_iff.mp heq).2.2.symm

end InequalityReducedSystem

/-! ### 3. Section 4.1: Low- and High-Degree-of-Freedom Preconditioners -/

section ReducedSystemPreconditioners
variable {n m₁ m₂ : Type*}

/-- Number of primal degrees of freedom `n_d = Fintype.card n - Fintype.card m₁`
(`preconditioners.tex:31`). -/
def degreesOfFreedom (n m₁ : Type*) [Fintype n] [Fintype m₁] : ℕ :=
  Fintype.card n - Fintype.card m₁

/-- Definitional unfolding of `degreesOfFreedom`. -/
theorem degreesOfFreedom_def (n m₁ : Type*) [Fintype n] [Fintype m₁] :
    degreesOfFreedom n m₁ = Fintype.card n - Fintype.card m₁ := by rfl

/-- Full row rank of `A : Matrix m₁ n ℝ` forces `Fintype.card m₁ ≤ Fintype.card n`. -/
theorem card_le_of_hasFullRowRank [Fintype n] [Fintype m₁] {A : Matrix m₁ n ℝ}
    (hA : A.HasFullRowRank) : Fintype.card m₁ ≤ Fintype.card n :=
  hA.card_le

/-- Low-degree-of-freedom preconditioner `P_L = D` (``). -/
def lowDofPrecond (D : Matrix m₂ m₂ ℝ) : Matrix m₂ m₂ ℝ := D

/-- Definitional unfolding of `lowDofPrecond`. -/
theorem lowDofPrecond_def (D : Matrix m₂ m₂ ℝ) : lowDofPrecond D = D := by rfl

/-- `lowDofPrecond D` is positive definite whenever `D` is positive definite. -/
theorem posDef_lowDofPrecond {D : Matrix m₂ m₂ ℝ} (hD : D.PosDef) :
    (lowDofPrecond D).PosDef := hD

/-- High-degree-of-freedom preconditioner `P_H = D + C * H⁻¹ * Cᵀ` (``). -/
noncomputable def highDofPrecond [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) : Matrix m₂ m₂ ℝ :=
  D + C * H⁻¹ * Cᵀ

/-- Definitional unfolding of `highDofPrecond`. -/
theorem highDofPrecond_def [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    highDofPrecond H C D = D + C * H⁻¹ * Cᵀ := by rfl

/-- `highDofPrecond H C D` is symmetric positive definite whenever `H` and `D` are positive
definite (`preconditioners.tex:60-61`). -/
theorem posDef_highDofPrecond [Fintype n] [Finite m₂] [DecidableEq n] {H : Matrix n n ℝ}
    (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hD : D.PosDef) :
    (highDofPrecond H C D).PosDef := by
  rw [highDofPrecond_def, show C * H⁻¹ * Cᵀ = (Cᵀ)ᵀ * H⁻¹ * Cᵀ by rw [Matrix.transpose_transpose]]
  have hpsd : ((Cᵀ)ᵀ * H⁻¹ * Cᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.inv.posSemidef.conjTranspose_mul_mul_same Cᵀ
  exact hD.add_posSemidef hpsd

/-- Simple-bounds specialization (`C = 1`): `highDofPrecond H 1 D = D + H⁻¹`
(`preconditioners.tex:65`). -/
@[simp, grind =] theorem highDofPrecond_one [Fintype n] [DecidableEq n] (H D : Matrix n n ℝ) :
    highDofPrecond H (1 : Matrix n n ℝ) D = D + H⁻¹ := by
  simp [highDofPrecond_def]

/-- Practical diagonal-Hessian high-degree-of-freedom preconditioner
`D + C * (diagonal (diag H))⁻¹ * Cᵀ` (`preconditioners.tex:65`, `performance-analysis.tex:192`). -/
noncomputable def highDofDiagPrecond [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) : Matrix m₂ m₂ ℝ :=
  D + C * (Matrix.diagonal (Matrix.diag H))⁻¹ * Cᵀ

/-- Definitional unfolding of `highDofDiagPrecond`. -/
theorem highDofDiagPrecond_def [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    highDofDiagPrecond H C D = D + C * (Matrix.diagonal (Matrix.diag H))⁻¹ * Cᵀ := by rfl

/-- `highDofDiagPrecond H C D` coincides with `highDofPrecond H C D` whenever `H` is diagonal. -/
theorem highDofDiagPrecond_eq_of_diagonal [Fintype n] [DecidableEq n] (h : n → ℝ)
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    highDofDiagPrecond (Matrix.diagonal h) C D = highDofPrecond (Matrix.diagonal h) C D := by
  simp [highDofDiagPrecond_def, highDofPrecond_def]

/-- `highDofDiagPrecond H C D` is positive definite whenever `H` has strictly positive diagonal
entries and `D` is positive definite. -/
theorem posDef_highDofDiagPrecond_of_diag_pos [Fintype n] [Finite m₂] [DecidableEq n]
    {H : Matrix n n ℝ} (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ}
    (hdiag : ∀ i : n, 0 < H i i) (hD : D.PosDef) :
    (highDofDiagPrecond H C D).PosDef := by
  have hdiag_pd : (Matrix.diagonal (Matrix.diag H)).PosDef := Matrix.PosDef.diagonal hdiag
  exact posDef_highDofPrecond C hdiag_pd hD

/-- `highDofDiagPrecond H C D` is positive definite whenever `H` and `D` are positive definite. -/
theorem posDef_highDofDiagPrecond [Fintype n] [Finite m₂] [DecidableEq n]
    {H : Matrix n n ℝ} (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hD : D.PosDef) :
    (highDofDiagPrecond H C D).PosDef :=
  posDef_highDofDiagPrecond_of_diag_pos C (fun i ↦ by
    have hpos := hH.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ))
      (fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h0 i))
    simpa [mulVec_single, single_dotProduct] using hpos) hD

/-- Zero-degrees-of-freedom exactness (`Fintype.card m₁ = Fintype.card n`): when `n_d = 0`,
`schurProjHessian H A = H` and `ineqReducedMatrix H A C D = lowDofPrecond D`
(`preconditioners.tex:37-48`). -/
theorem ineqReducedMatrix_eq_lowDofPrecond_of_card_eq [Fintype n] [Fintype m₁] [DecidableEq n]
    [DecidableEq m₁] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hcard : Fintype.card m₁ = Fintype.card n) :
    ineqReducedMatrix H A C D = lowDofPrecond D := by
  rw [ineqReducedMatrix_eq_add_schurProj C D hH hA,
    Matrix.schurProjHessian_eq_self_of_card_eq hH hA hcard, sub_self, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.zero_mul, add_zero, lowDofPrecond_def]

/-- Full-degrees-of-freedom exactness (`[IsEmpty m₁]`): when there are zero equality constraints,
`schurProjHessian H A = 0` and `ineqReducedMatrix H A C D = highDofPrecond H C D`
(`preconditioners.tex:39-60`). -/
theorem ineqReducedMatrix_eq_highDofPrecond_of_isEmpty [Fintype n] [Fintype m₁] [IsEmpty m₁]
    [DecidableEq n] [DecidableEq m₁] {H : Matrix n n ℝ} (A : Matrix m₁ n ℝ)
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) (hH : H.PosDef) :
    ineqReducedMatrix H A C D = highDofPrecond H C D := by
  have hA : A.HasFullRowRank := Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨0, Subsingleton.elim _ _⟩
  rw [ineqReducedMatrix_eq_add_schurProj C D hH hA, Matrix.schurProjHessian_of_isEmpty, sub_zero,
    Matrix.mul_assoc C H⁻¹ H, isUnit_inv_mul hH.isUnit, Matrix.mul_one, highDofPrecond_def]

end ReducedSystemPreconditioners

/-! ### 4. Section 6.2: Geometric-Mean Conditioning and Improvement Ratio Metrics -/

section ConditioningMetrics

/-- Geometric mean `(∏ k : ι, κ k) ^ (Fintype.card ι)⁻¹` of condition numbers across IPM iterations
or benchmark problems (`results-cond.tex:46-54`, ``). -/
noncomputable def geomMeanOver {ι : Type*} [Fintype ι] (κ : ι → ℝ) : ℝ :=
  (∏ k : ι, κ k) ^ ((Fintype.card ι : ℝ)⁻¹)

/-- Definitional unfolding of `geomMeanOver`. -/
theorem geomMeanOver_def {ι : Type*} [Fintype ι] (κ : ι → ℝ) :
    geomMeanOver κ = (∏ k : ι, κ k) ^ ((Fintype.card ι : ℝ)⁻¹) := by rfl

/-- `geomMeanOver κ` is strictly positive whenever every `κ k > 0`. -/
theorem geomMeanOver_pos {ι : Type*} [Fintype ι] {κ : ι → ℝ}
    (hκ : ∀ k : ι, 0 < κ k) : 0 < geomMeanOver κ := by
  rw [geomMeanOver_def]
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hκ k) _

/-- Raising `geomMeanOver κ` to the power `Fintype.card ι` on a nonempty index type recovers the
product `∏ k : ι, κ k`. -/
theorem geomMeanOver_rpow_card {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → ℝ}
    (hκ : ∀ k : ι, 0 ≤ κ k) :
    (geomMeanOver κ) ^ (Fintype.card ι : ℝ) = ∏ k : ι, κ k := by
  rw [geomMeanOver_def, ← Real.rpow_mul (Finset.prod_nonneg fun k _ ↦ hκ k),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.rpow_one]

/-- Geometric mean of a nonnegative constant sequence on a nonempty index type equals that constant.
-/
theorem geomMeanOver_const {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) :
    geomMeanOver (fun _ : ι ↦ c) = c := by
  rw [geomMeanOver_def, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
    ← Real.rpow_mul hc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    Real.rpow_one]

/-- Base-10 logarithm of `geomMeanOver κ` equals the arithmetic mean of `Real.logb 10 (κ k)`
(`results-cond.tex:46-50`, ``). -/
theorem logb_ten_geomMeanOver {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → ℝ}
    (hκ : ∀ k : ι, 0 < κ k) :
    Real.logb 10 (geomMeanOver κ) = (∑ k : ι, Real.logb 10 (κ k)) / (Fintype.card ι : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_comm, Real.logb, mul_div_assoc',
    ← Real.log_rpow (geomMeanOver_pos hκ), geomMeanOver_rpow_card (fun k ↦ (hκ k).le),
    Real.log_prod (fun k _ ↦ (hκ k).ne')]
  simp only [Real.logb, Finset.sum_div]

/-- Condition-number improvement ratio `min(κ_U, κ_CP, κ_RG) / min(κ_PL, κ_PH)` comparing the best
single-factorization preconditioner against the best augmented-system baseline
(`results-cond.tex:53-54`, `cutest_cond_table.tex:6`). -/
noncomputable def condImprovementRatio (κU κCP κRG κPL κPH : ℝ) : ℝ :=
  min κU (min κCP κRG) / min κPL κPH

/-- Definitional unfolding of `condImprovementRatio`. -/
theorem condImprovementRatio_def (κU κCP κRG κPL κPH : ℝ) :
    condImprovementRatio κU κCP κRG κPL κPH = min κU (min κCP κRG) / min κPL κPH := by rfl

/-- `condImprovementRatio` is strictly positive when all five condition numbers are positive. -/
theorem condImprovementRatio_pos {κU κCP κRG κPL κPH : ℝ}
    (hU : 0 < κU) (hCP : 0 < κCP) (hRG : 0 < κRG) (hPL : 0 < κPL) (hPH : 0 < κPH) :
    0 < condImprovementRatio κU κCP κRG κPL κPH :=
  div_pos (lt_min hU (lt_min hCP hRG)) (lt_min hPL hPH)

/-- For positive `κPL` and `κPH`, `1 < condImprovementRatio` iff `min κPL κPH` strictly improves
upon every augmented-system baseline `(κU, κCP, κRG)`. -/
theorem one_lt_condImprovementRatio_iff {κU κCP κRG κPL κPH : ℝ}
    (hPL : 0 < κPL) (hPH : 0 < κPH) :
    1 < condImprovementRatio κU κCP κRG κPL κPH ↔
      min κPL κPH < κU ∧ min κPL κPH < κCP ∧ min κPL κPH < κRG := by
  rw [condImprovementRatio_def, one_lt_div (lt_min hPL hPH), lt_min_iff, lt_min_iff]

end ConditioningMetrics

end Papers.arxiv_2104_12916

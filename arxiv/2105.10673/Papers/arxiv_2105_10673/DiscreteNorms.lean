module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. Jain and M. Gerritsma, "Estimation and numerical validation of inf-sup constant for bilinear
form (p, div u)", arXiv:2105.10673 (v1), https://arxiv.org/abs/2105.10673. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2105_10673.Defs
public import TauCeti.Analysis.Matrix.SingularValues

/-!
# Discrete Divergence Gram Matrix, Reduced vs. Full `H(div)` Norms, and Discrete Inf–Sup Constant

This module formalizes Section 2 of V. Jain and M. Gerritsma,
*"Estimation and numerical validation of inf-sup constant for bilinear form `(p, div u)`"*,
`arXiv:2105.10673v1`, parameterized over finite index types `{m n : Type*}`, a discrete divergence
matrix `E21 : Matrix m n ℝ`, a symmetric positive-definite primal 2-form mass matrix
`M2 : Matrix m m ℝ`, and a symmetric positive-definite 1-form velocity mass matrix
`M1 : Matrix n n ℝ`:

1. **Discrete kernels, weighted complements, and norms**:
   - Symmetry, positive semidefiniteness, and kernel identity `ker (divGramMatrix E21 M2) = ker E21`
     when `M2.PosDef`.
   - Characterization `H^⊥ = weightedOrthKer E21ᵀ M2⁻¹ = range (M2 * E21)` (equal to `⊤` iff
     `E21.HasFullRowRank`), internal direct-sum decomposition `K ⊕ K^⊥ = (n → ℝ)` for
     `K^⊥ = weightedOrthKer E21 W` under any SPD weight `W`, and strict positivity of
     `reducedVelNorm` on `K^⊥ \ {0}`.
   - Counterexamples showing the quadratic-vs-linear exponent discrepancy in ``
     and Section 3 lines 286–287 outside `{0, 1}` (`reducedVelNorm_ne_quad_of_ne_zero_ne_one`,
     `dualPresNorm_ne_quad_of_ne_zero_ne_one`).
2. **Conforming subspace inheritance and exact discrete inf–sup constant `β = 1` vs. `< 1`**:
   - Inheritance of the continuous Cauchy–Schwarz bound `≤ 1` on conforming finite-dimensional
     mixed spaces `S : ConformingMixedDofSpace mu Ω m n`
     (`ConformingMixedDofSpace.reducedInfSupQuot_eq`,
     `ConformingMixedDofSpace.reducedInfSupQuot_le_one`,
     `ConformingMixedDofSpace.reducedInfSupConst_le_one`).
   - Algebraic Cauchy–Schwarz upper bound (`reducedInfSupQuot_le_one`), unique attainment witness
     `u* ∈ K^⊥` solving `M2 *ᵥ (E21 *ᵥ u*) = p` for every `p ∈ H^⊥`
     (`existsUnique_mem_weightedOrthKer_mulVec_eq`), and exact discrete inf–sup identity
     `reducedInfSupConst E21 M2 W = 1` whenever `E21 ≠ 0`, `M2.PosDef`, and `W.PosDef`.
   - Strict inequality `< 1` for the un-repaired `fullHDivVelNorm M1 E21 M2` when `M1.PosDef`:
     `dualPresNorm M2 p < fullHDivVelNorm M1 E21 M2 u*` for `p ≠ 0` and `M2 * E21 * u* = p`, and
     `fullHDivInfSupConst M1 E21 M2 = 1 / √(1 + ((algInfSup E21 M1 M2⁻¹) ^ 2)⁻¹) < 1`.

## Main declarations

- `Papers.arxiv_2105_10673.ker_compl_weightedOrthKer`,
  `Papers.arxiv_2105_10673.ker_divGramMatrix_eq_ker`,
  `Papers.arxiv_2105_10673.weightedOrthKer_transpose_inv_eq_range`,
  `Papers.arxiv_2105_10673.weightedOrthKer_transpose_inv_eq_top_iff`.
- `Papers.arxiv_2105_10673.reducedVelNorm_ne_quad_of_ne_zero_ne_one`,
  `Papers.arxiv_2105_10673.dualPresNorm_ne_quad_of_ne_zero_ne_one`,
  `Papers.arxiv_2105_10673.dualPresNorm_lt_fullHDivVelNorm_of_mulVec_eq`.
- `Papers.arxiv_2105_10673.ConformingMixedDofSpace.reducedInfSupQuot_eq`,
  `Papers.arxiv_2105_10673.ConformingMixedDofSpace.reducedInfSupQuot_le_one`,
  `Papers.arxiv_2105_10673.ConformingMixedDofSpace.reducedInfSupConst_le_one`.
- `Papers.arxiv_2105_10673.reducedInfSupQuot_le_one`,
  `Papers.arxiv_2105_10673.existsUnique_mem_weightedOrthKer_mulVec_eq`,
  `Papers.arxiv_2105_10673.reducedInfSupConst_eq_one`,
  `Papers.arxiv_2105_10673.fullHDivInfSupConst_eq_inv_sqrt`,
  `Papers.arxiv_2105_10673.fullHDivInfSupConst_lt_one`.

## Source correspondence

- `stability_constant3.tex`:
  - Section 2 (lines 237–260, ``, ``,
    ``, ``, ``, ``):
    `ConformingMixedDofSpace.reducedInfSupQuot_eq`,
    `ConformingMixedDofSpace.reducedInfSupQuot_le_one`,
    `ConformingMixedDofSpace.reducedInfSupConst_le_one`,
    `abs_dotProduct_mulVec_le_dualPresNorm_mul_reducedVelNorm`,
    `existsUnique_mem_weightedOrthKer_mulVec_eq`, `reducedInfSupConst_eq_one`,
    `dualPresNorm_lt_fullHDivVelNorm_of_mulVec_eq`, `fullHDivInfSupConst_lt_one`.

## Formalization notes

1. Equations ``, ``, ``, and line
   269 write `‖u‖_{H(\mathrm{div};\Omega)}` where the reduced norm `‖u‖_{K^\perp}` of
   `` is intended (`dualPresNorm_lt_fullHDivVelNorm_of_mulVec_eq`,
   `fullHDivInfSupConst_lt_one`, vs. `reducedInfSupConst_eq_one`).
2. Equation `` (RHS) and Section 3 lines 286–287 omit the exponent `2` on
   `‖div u‖_{L²}`, `‖u‖_{K^\perp}`, and `‖p‖_{L²}` (`reducedVelNorm_ne_quad_of_ne_zero_ne_one`,
   `dualPresNorm_ne_quad_of_ne_zero_ne_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10673

open Filter MeasureTheory Matrix Module Set SobolevDiv TopologicalSpace
open scoped InnerProductSpace MatrixOrder

/-! ### Private Real Matrix & Unfolding Helpers -/

section PrivateHelpers

private lemma posSemidef_quad_nonneg {k : Type*} [Fintype k] {A : Matrix k k ℝ}
    (hA : A.PosSemidef) (x : k → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
private lemma posDef_quad_pos {k : Type*} [Fintype k] {A : Matrix k k ℝ}
    (hA : A.PosDef) {x : k → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx
private lemma posDef_mul_inv {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
private lemma posDef_inv_mul {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
private lemma isUnit_mulVec_eq_zero_iff {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A) {x : k → ℝ} : A *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, mulVec_zero]⟩
  obtain ⟨u, rfl⟩ := hA
  calc x = ((↑u⁻¹ : Matrix k k ℝ) * (↑u : Matrix k k ℝ)) *ᵥ x := by rw [Units.inv_mul, one_mulVec]
    _ = (↑u⁻¹ : Matrix k k ℝ) *ᵥ ((↑u : Matrix k k ℝ) *ᵥ x) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hx, mulVec_zero]
private lemma dotProduct_transpose_mulVec_eq {k l : Type*} [Fintype k] [Fintype l]
    (B : Matrix k l ℝ) (p : k → ℝ) (u : l → ℝ) :
    u ⬝ᵥ (Bᵀ *ᵥ p) = p ⬝ᵥ (B *ᵥ u) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma posSemidef_cauchy_schwarz {k : Type*} [Fintype k] {A : Matrix k k ℝ}
    (hA : A.PosSemidef) (x y : k → ℝ) :
    (x ⬝ᵥ (A *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  have hsym : ∀ u v : k → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := fun _ _ ↦
    hA.isHermitian.isSymm.dotProduct_mulVec_comm
  have hexp : ∀ t : ℝ, (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) =
      x ⬝ᵥ (A *ᵥ x) + 2 * t * (y ⬝ᵥ (A *ᵥ x)) + t ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := fun t ↦ by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsym x y]; ring
  rw [hsym x y]
  rcases (posSemidef_quad_nonneg hA y).eq_or_lt with hc0 | hcpos
  · have hAy : A *ᵥ y = 0 := hA.dotProduct_mulVec_zero_iff.mp (by simpa using hc0.symm)
    have hb0 : y ⬝ᵥ (A *ᵥ x) = 0 := by rw [← hsym x y, hAy, dotProduct_zero]
    rw [hb0, zero_pow two_ne_zero]
    exact mul_nonneg (posSemidef_quad_nonneg hA x) (posSemidef_quad_nonneg hA y)
  · set a := x ⬝ᵥ (A *ᵥ x); set b := y ⬝ᵥ (A *ᵥ x); set c := y ⬝ᵥ (A *ᵥ y)
    have hq := posSemidef_quad_nonneg hA (x + (-(b / c)) • y)
    rw [hexp (-(b / c))] at hq
    have hmul : 0 ≤ c * (a + 2 * -(b / c) * b + (-(b / c)) ^ 2 * c) := mul_nonneg hcpos.le hq
    have hcne : c ≠ 0 := hcpos.ne'
    have heq : c * (a + 2 * -(b / c) * b + (-(b / c)) ^ 2 * c) = a * c - b ^ 2 := by
      field_simp [hcne]; ring
    linarith

private lemma self_ne_sq_of_ne_zero_ne_one {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    x ≠ x ^ 2 := by
  intro h
  rcases mul_eq_zero.mp (show x * (x - 1) = 0 by linarith) with h0 | h1
  · exact hx0 h0
  · exact hx1 (sub_eq_zero.mp h1)

end PrivateHelpers

/-! ### 1. Discrete Divergence Gram Matrix, Reduced & Full Norms, and Weighted Complements -/

section DivGram

variable {m n : Type*} [Fintype m]

theorem divGramMatrix_def (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) :
    divGramMatrix E21 M2 = E21ᵀ * M2 * E21 := rfl

/-- If `M2` is symmetric, then `divGramMatrix E21 M2` is symmetric. -/
theorem isSymm_divGramMatrix (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : M2.IsSymm) :
    (divGramMatrix E21 M2).IsSymm := by
  rw [divGramMatrix_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM2.eq,
    Matrix.mul_assoc]

/-- If `M2` is positive semidefinite, then `divGramMatrix E21 M2` is positive semidefinite. -/
theorem posSemidef_divGramMatrix [Finite n] (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosSemidef) : (divGramMatrix E21 M2).PosSemidef := by
  simpa only [divGramMatrix_def, conjTranspose_eq_transpose_of_trivial] using
    hM2.conjTranspose_mul_mul_same E21

/-- If `M1` is positive definite and `M2` is positive semidefinite, then
`M1 + divGramMatrix E21 M2` is positive definite. -/
theorem posDef_add_divGramMatrix [Finite n] {M1 : Matrix n n ℝ} (hM1 : M1.PosDef)
    (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : M2.PosSemidef) :
    (M1 + divGramMatrix E21 M2).PosDef :=
  hM1.add_posSemidef (posSemidef_divGramMatrix E21 hM2)

end DivGram

/-- For any positive-definite weight `W : Matrix n n ℝ`, `K = ker E21.mulVecLin` and its
`W`-orthogonal complement `K^⊥ = weightedOrthKer E21 W` form an internal direct sum
(`IsCompl K K^⊥`). -/
theorem ker_compl_weightedOrthKer {m n : Type*} [Fintype n] (E21 : Matrix m n ℝ)
    {W : Matrix n n ℝ} (hW : W.PosDef) :
    IsCompl (LinearMap.ker E21.mulVecLin) (weightedOrthKer E21 W) := by
  classical
  have hdisj : Disjoint (LinearMap.ker E21.mulVecLin) (weightedOrthKer E21 W) := by
    rw [disjoint_iff, inf_comm]
    exact weightedOrthKer_inf_ker_eq_bot hW.posSemidef fun _ hx _ ↦
      (isUnit_mulVec_eq_zero_iff hW.isUnit).mp hx
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker E21.mulVecLin) (weightedOrthKer E21 W)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup_inf
  let φ : (n → ℝ) →ₗ[ℝ] (LinearMap.ker E21.mulVecLin →ₗ[ℝ] ℝ) :=
    { toFun := fun v ↦
        { toFun := fun u ↦ u.1 ⬝ᵥ (W *ᵥ v)
          map_add' := fun u₁ u₂ ↦ by simp [add_dotProduct]
          map_smul' := fun r u ↦ by simp [smul_dotProduct] }
      map_add' := fun v₁ v₂ ↦ by ext u; simp [mulVec_add, dotProduct_add]
      map_smul' := fun r v ↦ by ext u; simp [mulVec_smul, dotProduct_smul] }
  have hker_φ : LinearMap.ker φ = weightedOrthKer E21 W := by
    ext v; simp only [LinearMap.mem_ker, mem_weightedOrthKer_iff, LinearMap.ext_iff,
      LinearMap.zero_apply, Subtype.forall]; rfl
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hle_dual : Module.finrank ℝ (LinearMap.range φ) ≤
      Module.finrank ℝ (LinearMap.ker E21.mulVecLin) :=
    calc Module.finrank ℝ (LinearMap.range φ)
        ≤ Module.finrank ℝ (LinearMap.ker E21.mulVecLin →ₗ[ℝ] ℝ) := Submodule.finrank_le _
      _ = Module.finrank ℝ (LinearMap.ker E21.mulVecLin) * Module.finrank ℝ ℝ :=
          Module.finrank_linearMap ℝ ℝ _ ℝ
      _ = Module.finrank ℝ (LinearMap.ker E21.mulVecLin) := by rw [Module.finrank_self, mul_one]
  have hle_top : Module.finrank ℝ ↥(LinearMap.ker E21.mulVecLin ⊔ weightedOrthKer E21 W) ≤
      Module.finrank ℝ (n → ℝ) := Submodule.finrank_le _
  rw [hker_φ] at hrn_φ; omega

section FintypeMN

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Quadratic-form identity
`u ⬝ᵥ (divGramMatrix E21 M2 *ᵥ u) = (E21 *ᵥ u) ⬝ᵥ (M2 *ᵥ (E21 *ᵥ u))`. -/
theorem dotProduct_divGramMatrix_mulVec (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) (u : n → ℝ) :
    u ⬝ᵥ (divGramMatrix E21 M2 *ᵥ u) = (E21 *ᵥ u) ⬝ᵥ (M2 *ᵥ (E21 *ᵥ u)) := by
  rw [divGramMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ← mulVec_mulVec]

/-- When `M2.PosDef`, `divGramMatrix E21 M2 *ᵥ u = 0` holds if and only if `E21 *ᵥ u = 0`. -/
theorem divGramMatrix_mulVec_eq_zero_iff {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) (u : n → ℝ) :
    divGramMatrix E21 M2 *ᵥ u = 0 ↔ E21 *ᵥ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [divGramMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero,
      mulVec_zero]⟩
  have hquad : (E21 *ᵥ u) ⬝ᵥ (M2 *ᵥ (E21 *ᵥ u)) = 0 := by
    rw [← dotProduct_divGramMatrix_mulVec, h, dotProduct_zero]
  by_contra hne; exact (posDef_quad_pos hM2 hne).ne' hquad

/-- When `M2.PosDef`, `ker (divGramMatrix E21 M2).mulVecLin = ker E21.mulVecLin`. -/
theorem ker_divGramMatrix_eq_ker {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    LinearMap.ker (divGramMatrix E21 M2).mulVecLin = LinearMap.ker E21.mulVecLin := by
  ext u; exact divGramMatrix_mulVec_eq_zero_iff hM2 u

theorem reducedVelNorm_def (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) (u : n → ℝ) :
    reducedVelNorm E21 M2 u = Real.sqrt (u ⬝ᵥ (divGramMatrix E21 M2 *ᵥ u)) := rfl

@[simp]
theorem reducedVelNorm_zero (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) :
    reducedVelNorm E21 M2 0 = 0 := by simp [reducedVelNorm_def]

/-- The reduced discrete velocity seminorm is nonnegative. -/
theorem reducedVelNorm_nonneg (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) (u : n → ℝ) :
    0 ≤ reducedVelNorm E21 M2 u := Real.sqrt_nonneg _

/-- Squaring `reducedVelNorm E21 M2 u` recovers the divergence Gram quadratic form. -/
theorem reducedVelNorm_sq (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : M2.PosSemidef)
    (u : n → ℝ) :
    reducedVelNorm E21 M2 u ^ 2 = u ⬝ᵥ (divGramMatrix E21 M2 *ᵥ u) :=
  Real.sq_sqrt (posSemidef_quad_nonneg (posSemidef_divGramMatrix E21 hM2) u)

/-- When `M2.PosDef`, `reducedVelNorm E21 M2 u = 0` holds iff `E21 *ᵥ u = 0`. -/
theorem reducedVelNorm_eq_zero_iff {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ} (hM2 : M2.PosDef)
    (u : n → ℝ) :
    reducedVelNorm E21 M2 u = 0 ↔ E21 *ᵥ u = 0 := by
  rw [reducedVelNorm_def, Real.sqrt_eq_zero (posSemidef_quad_nonneg
    (posSemidef_divGramMatrix E21 hM2.posSemidef) u), dotProduct_divGramMatrix_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_dotProduct]⟩
  by_contra hne; exact (posDef_quad_pos hM2 hne).ne' h

/-- **Discrepancy #2 Counterexample (Equation (5) & line 286)**: whenever
`reducedVelNorm E21 M2 u ∉ ({0, 1} : Set ℝ)` and `M2.PosSemidef`,
`reducedVelNorm E21 M2 u ≠ u ⬝ᵥ ((E21ᵀ * M2 * E21) *ᵥ u)`. -/
theorem reducedVelNorm_ne_quad_of_ne_zero_ne_one (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosSemidef) {u : n → ℝ} (hu0 : reducedVelNorm E21 M2 u ≠ 0)
    (hu1 : reducedVelNorm E21 M2 u ≠ 1) :
    reducedVelNorm E21 M2 u ≠ u ⬝ᵥ ((E21ᵀ * M2 * E21) *ᵥ u) := by
  rw [← divGramMatrix_def, ← reducedVelNorm_sq E21 hM2]
  exact self_ne_sq_of_ne_zero_ne_one hu0 hu1

theorem fullHDivVelNorm_def (M1 : Matrix n n ℝ) (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ)
    (u : n → ℝ) :
    fullHDivVelNorm M1 E21 M2 u = Real.sqrt (u ⬝ᵥ ((M1 + divGramMatrix E21 M2) *ᵥ u)) := rfl

@[simp]
theorem fullHDivVelNorm_zero (M1 : Matrix n n ℝ) (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) :
    fullHDivVelNorm M1 E21 M2 0 = 0 := by simp [fullHDivVelNorm_def]

/-- Decomposition
`fullHDivVelNorm M1 E21 M2 u ^ 2 = u ⬝ᵥ (M1 *ᵥ u) + reducedVelNorm E21 M2 u ^ 2`. -/
theorem fullHDivVelNorm_sq {M1 : Matrix n n ℝ} (hM1 : M1.PosSemidef) (E21 : Matrix m n ℝ)
    {M2 : Matrix m m ℝ} (hM2 : M2.PosSemidef) (u : n → ℝ) :
    fullHDivVelNorm M1 E21 M2 u ^ 2 =
      u ⬝ᵥ (M1 *ᵥ u) + reducedVelNorm E21 M2 u ^ 2 := by
  have hsum : (M1 + divGramMatrix E21 M2).PosSemidef :=
    hM1.add (posSemidef_divGramMatrix E21 hM2)
  rw [fullHDivVelNorm_def, Real.sq_sqrt (posSemidef_quad_nonneg hsum u), add_mulVec,
    dotProduct_add, reducedVelNorm_sq E21 hM2]

/-- Strict positivity of `fullHDivVelNorm M1 E21 M2 u` for `u ≠ 0` when `M1.PosDef`. -/
theorem fullHDivVelNorm_pos {M1 : Matrix n n ℝ} (hM1 : M1.PosDef) (E21 : Matrix m n ℝ)
    {M2 : Matrix m m ℝ} (hM2 : M2.PosSemidef) {u : n → ℝ} (hu : u ≠ 0) :
    0 < fullHDivVelNorm M1 E21 M2 u :=
  Real.sqrt_pos.mpr (posDef_quad_pos (posDef_add_divGramMatrix hM1 E21 hM2) hu)

/-- On `K^⊥ = weightedOrthKer E21 W` (for SPD `W`), `0 < reducedVelNorm E21 M2 u` for `u ≠ 0`. -/
theorem reducedVelNorm_pos_of_mem_weightedOrthKer {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    {W : Matrix n n ℝ} (hM2 : M2.PosDef) (hW : W.PosDef) {u : n → ℝ}
    (hu_mem : u ∈ weightedOrthKer E21 W) (hu_ne : u ≠ 0) :
    0 < reducedVelNorm E21 M2 u := by
  have hE_ne : E21 *ᵥ u ≠ 0 := fun h0 ↦ by
    have hbot : u ∈ LinearMap.ker E21.mulVecLin ⊓ weightedOrthKer E21 W := ⟨h0, hu_mem⟩
    rw [(ker_compl_weightedOrthKer E21 hW).inf_eq_bot] at hbot
    exact hu_ne ((Submodule.mem_bot ℝ).mp hbot)
  rw [reducedVelNorm_def, dotProduct_divGramMatrix_mulVec]
  exact Real.sqrt_pos.mpr (posDef_quad_pos hM2 hE_ne)

end FintypeMN

section DualPressure

variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- `M2⁻¹` is symmetric positive definite whenever `M2.PosDef`. -/
theorem posDef_inv_mass {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) : M2⁻¹.PosDef := hM2.inv

theorem dualPresNorm_def (M2 : Matrix m m ℝ) (p : m → ℝ) :
    dualPresNorm M2 p = Real.sqrt (p ⬝ᵥ (M2⁻¹ *ᵥ p)) := rfl

@[simp]
theorem dualPresNorm_zero (M2 : Matrix m m ℝ) : dualPresNorm M2 0 = 0 := by simp [dualPresNorm_def]

/-- The dual discrete pressure norm is nonnegative. -/
theorem dualPresNorm_nonneg (M2 : Matrix m m ℝ) (p : m → ℝ) : 0 ≤ dualPresNorm M2 p :=
  Real.sqrt_nonneg _

/-- Squaring `dualPresNorm M2 p` recovers `p ⬝ᵥ (M2⁻¹ *ᵥ p)` when `M2.PosDef`. -/
theorem dualPresNorm_sq {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) (p : m → ℝ) :
    dualPresNorm M2 p ^ 2 = p ⬝ᵥ (M2⁻¹ *ᵥ p) :=
  Real.sq_sqrt (posSemidef_quad_nonneg hM2.inv.posSemidef p)

/-- Strict positivity of `dualPresNorm M2 p` for `p ≠ 0` when `M2.PosDef`. -/
theorem dualPresNorm_pos {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) {p : m → ℝ} (hp : p ≠ 0) :
    0 < dualPresNorm M2 p :=
  Real.sqrt_pos.mpr (posDef_quad_pos hM2.inv hp)

/-- Vanishing criterion `dualPresNorm M2 p = 0 ↔ p = 0` when `M2.PosDef`. -/
theorem dualPresNorm_eq_zero_iff {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) (p : m → ℝ) :
    dualPresNorm M2 p = 0 ↔ p = 0 :=
  ⟨fun h0 ↦ by by_contra hp; exact (dualPresNorm_pos hM2 hp).ne' h0, fun hp ↦ by simp [hp]⟩

/-- **Discrepancy #2 Counterexample (line 287)**: whenever `dualPresNorm M2 p ∉ ({0, 1} : Set ℝ)`
and `M2.PosDef`, `dualPresNorm M2 p ≠ p ⬝ᵥ (M2⁻¹ *ᵥ p)`. -/
theorem dualPresNorm_ne_quad_of_ne_zero_ne_one {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) {p : m → ℝ}
    (hp0 : dualPresNorm M2 p ≠ 0) (hp1 : dualPresNorm M2 p ≠ 1) :
    dualPresNorm M2 p ≠ p ⬝ᵥ (M2⁻¹ *ᵥ p) := by
  rw [← dualPresNorm_sq hM2]
  exact self_ne_sq_of_ne_zero_ne_one hp0 hp1

/-- `H^⊥ = weightedOrthKer E21ᵀ M2⁻¹` equals the range of `(M2 * E21).mulVecLin`. -/
theorem weightedOrthKer_transpose_inv_eq_range [Fintype n] (E21 : Matrix m n ℝ)
    {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    weightedOrthKer E21ᵀ M2⁻¹ = LinearMap.range (M2 * E21).mulVecLin := by
  classical
  apply le_antisymm
  · intro p hp
    have hperp : WithLp.toLp 2 (M2⁻¹ *ᵥ p) ∈ (LinearMap.range E21.toEuclideanLin)ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro q hq
      have hq_ker : E21ᵀ *ᵥ q.ofLp = 0 := by
        ext j
        have hqj := (Submodule.mem_orthogonal _ _).mp hq
          (E21.toEuclideanLin (EuclideanSpace.single j 1)) ⟨EuclideanSpace.single j 1, rfl⟩
        rw [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, mulVec_single_one,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hqj
        calc (E21ᵀ *ᵥ q.ofLp) j
            = ∑ i, E21 i j * q.ofLp i := by simp [mulVec, dotProduct]
          _ = q.ofLp ⬝ᵥ E21.col j := by simp [dotProduct, col_apply, mul_comm]
          _ = 0 := by simpa [dotProduct_comm] using hqj
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact (mem_weightedOrthKer_iff E21ᵀ M2⁻¹).mp hp q.ofLp hq_ker
    rw [Submodule.orthogonal_orthogonal] at hperp
    obtain ⟨u, hu⟩ := hperp
    refine ⟨u.ofLp, ?_⟩
    have hu' : E21 *ᵥ u.ofLp = M2⁻¹ *ᵥ p := by
      simpa only [toLpLin_apply] using congrArg WithLp.ofLp hu
    change (M2 * E21) *ᵥ u.ofLp = p
    rw [← mulVec_mulVec, hu', mulVec_mulVec, posDef_mul_inv hM2, one_mulVec]
  · rintro p ⟨u, rfl⟩
    rw [mem_weightedOrthKer_iff]
    intro q hq
    change q ⬝ᵥ (M2⁻¹ *ᵥ ((M2 * E21) *ᵥ u)) = 0
    rw [mulVec_mulVec, ← Matrix.mul_assoc, posDef_inv_mul hM2, Matrix.one_mul,
      dotProduct_mulVec, ← mulVec_transpose, hq, zero_dotProduct]

/-- `H^⊥ = weightedOrthKer E21ᵀ M2⁻¹` equals `⊤` if and only if `E21` has full row rank. -/
theorem weightedOrthKer_transpose_inv_eq_top_iff [Fintype n] (E21 : Matrix m n ℝ)
    {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    weightedOrthKer E21ᵀ M2⁻¹ = ⊤ ↔ E21.HasFullRowRank := by
  rw [weightedOrthKer_transpose_inv_eq_range E21 hM2, LinearMap.range_eq_top, ← hasFullRowRank_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_left_of_isUnit hM2.isUnit⟩
  have h' : (M2⁻¹ * (M2 * E21)).HasFullRowRank := h.mul_left_of_isUnit hM2.inv.isUnit
  rwa [← Matrix.mul_assoc, posDef_inv_mul hM2, Matrix.one_mul] at h'

end DualPressure

/-! ### 2. Section 2 Discrete Inf–Sup Constant: Reduced Norm (`= 1`) vs. Full `H(div)` (`< 1`) -/

section DiscreteInfSupSection2

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- **Section 2 Cauchy–Schwarz upper bound (``)**: for every dual pressure vector
`p : m → ℝ` and velocity vector `u : n → ℝ`,
`|p ⬝ᵥ (E21 *ᵥ u)| ≤ dualPresNorm M2 p * reducedVelNorm E21 M2 u`. -/
theorem abs_dotProduct_mulVec_le_dualPresNorm_mul_reducedVelNorm (E21 : Matrix m n ℝ)
    {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) (p : m → ℝ) (u : n → ℝ) :
    |p ⬝ᵥ (E21 *ᵥ u)| ≤ dualPresNorm M2 p * reducedVelNorm E21 M2 u := by
  have hid : p ⬝ᵥ (E21 *ᵥ u) = (M2⁻¹ *ᵥ p) ⬝ᵥ (M2 *ᵥ (E21 *ᵥ u)) := by
    calc p ⬝ᵥ (E21 *ᵥ u)
        = p ⬝ᵥ ((M2⁻¹ * M2) *ᵥ (E21 *ᵥ u)) := by rw [posDef_inv_mul hM2, one_mulVec]
      _ = p ⬝ᵥ (M2⁻¹ *ᵥ (M2 *ᵥ (E21 *ᵥ u))) :=
        congrArg (dotProduct p) (mulVec_mulVec (E21 *ᵥ u) M2⁻¹ M2).symm
      _ = (M2 *ᵥ (E21 *ᵥ u)) ⬝ᵥ (M2⁻¹ *ᵥ p) :=
        hM2.inv.isHermitian.isSymm.dotProduct_mulVec_comm
      _ = (M2⁻¹ *ᵥ p) ⬝ᵥ (M2 *ᵥ (E21 *ᵥ u)) := dotProduct_comm _ _
  have hcs := posSemidef_cauchy_schwarz hM2.posSemidef (M2⁻¹ *ᵥ p) (E21 *ᵥ u)
  rw [← hid, mulVec_mulVec, posDef_mul_inv hM2, one_mulVec, dotProduct_comm (M2⁻¹ *ᵥ p) p,
    ← dotProduct_divGramMatrix_mulVec] at hcs
  rw [dualPresNorm_def, reducedVelNorm_def,
    ← Real.sqrt_mul (posSemidef_quad_nonneg hM2.inv.posSemidef p), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

theorem reducedInfSupQuot_def (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) (p : m → ℝ) (u : n → ℝ) :
    reducedInfSupQuot E21 M2 p u =
      (u ⬝ᵥ (E21ᵀ *ᵥ p)) / (reducedVelNorm E21 M2 u * dualPresNorm M2 p) := rfl

/-- Pointwise upper bound `reducedInfSupQuot E21 M2 p u ≤ 1` (``). -/
theorem reducedInfSupQuot_le_one (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : M2.PosDef)
    (p : m → ℝ) (u : n → ℝ) :
    reducedInfSupQuot E21 M2 p u ≤ 1 := by
  rw [reducedInfSupQuot_def, dotProduct_transpose_mulVec_eq]
  rcases (mul_nonneg (reducedVelNorm_nonneg E21 M2 u) (dualPresNorm_nonneg M2 p)).eq_or_lt with
    h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos, mul_comm]
    exact (le_abs_self _).trans
      (abs_dotProduct_mulVec_le_dualPresNorm_mul_reducedVelNorm E21 hM2 p u)

/-- **Section 2 Exact Attainment Witness (``, ``, line 269)**:
for any positive-definite velocity inner product `W` and any `p ∈ weightedOrthKer E21ᵀ M2⁻¹`,
there exists a unique `uStar ∈ weightedOrthKer E21 W` satisfying `M2 *ᵥ (E21 *ᵥ uStar) = p`. -/
theorem existsUnique_mem_weightedOrthKer_mulVec_eq (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    {W : Matrix n n ℝ} (hM2 : M2.PosDef) (hW : W.PosDef) {p : m → ℝ}
    (hp : p ∈ weightedOrthKer E21ᵀ M2⁻¹) :
    ∃! uStar : n → ℝ,
      uStar ∈ weightedOrthKer E21 W ∧ M2 *ᵥ (E21 *ᵥ uStar) = p ∧
      (uStar ≠ 0 ↔ p ≠ 0) ∧
      reducedVelNorm E21 M2 uStar = dualPresNorm M2 p ∧
      uStar ⬝ᵥ (E21ᵀ *ᵥ p) = dualPresNorm M2 p ^ 2 ∧
      uStar ⬝ᵥ (E21ᵀ *ᵥ p) = reducedVelNorm E21 M2 uStar * dualPresNorm M2 p ∧
      (p ≠ 0 → reducedInfSupQuot E21 M2 p uStar = 1) := by
  have hp_range : p ∈ LinearMap.range (M2 * E21).mulVecLin := by
    rwa [← weightedOrthKer_transpose_inv_eq_range E21 hM2]
  obtain ⟨u₀, hu₀⟩ := hp_range
  have hu₀_eq : M2 *ᵥ (E21 *ᵥ u₀) = p := by simpa only [mulVecLin_apply, mulVec_mulVec] using hu₀
  have hcompl := ker_compl_weightedOrthKer E21 hW
  obtain ⟨⟨uKer, huKer⟩, ⟨uStar, huStar_mem⟩, hsum, _⟩ :=
    Submodule.existsUnique_add_of_isCompl hcompl u₀
  have hE_eq : E21 *ᵥ uStar = E21 *ᵥ u₀ := by
    have h0 : E21 *ᵥ uKer = 0 := huKer
    calc E21 *ᵥ uStar = 0 + E21 *ᵥ uStar := (zero_add _).symm
      _ = E21 *ᵥ uKer + E21 *ᵥ uStar := by rw [h0]
      _ = E21 *ᵥ (uKer + uStar) := (mulVec_add _ _ _).symm
      _ = E21 *ᵥ u₀ := by rw [hsum]
  have hME_uStar : M2 *ᵥ (E21 *ᵥ uStar) = p := by rw [hE_eq, hu₀_eq]
  have hE_uStar : E21 *ᵥ uStar = M2⁻¹ *ᵥ p := by
    calc E21 *ᵥ uStar = (M2⁻¹ * M2) *ᵥ (E21 *ᵥ uStar) := by rw [posDef_inv_mul hM2, one_mulVec]
      _ = M2⁻¹ *ᵥ (M2 *ᵥ (E21 *ᵥ uStar)) := (mulVec_mulVec _ _ _).symm
      _ = M2⁻¹ *ᵥ p := by rw [hME_uStar]
  have hne_iff : uStar ≠ 0 ↔ p ≠ 0 := by
    refine ⟨fun hu hp0 ↦ hu ?_, fun hp_ne hu0 ↦ hp_ne ?_⟩
    · have hker : uStar ∈ LinearMap.ker E21.mulVecLin := by
        change E21 *ᵥ uStar = 0; rw [hE_uStar, hp0, mulVec_zero]
      have hbot : uStar ∈ LinearMap.ker E21.mulVecLin ⊓ weightedOrthKer E21 W := ⟨hker, huStar_mem⟩
      rw [hcompl.inf_eq_bot] at hbot; exact (Submodule.mem_bot ℝ).mp hbot
    · rw [← hME_uStar, hu0, mulVec_zero, mulVec_zero]
  have hnorm_eq : reducedVelNorm E21 M2 uStar = dualPresNorm M2 p := by
    rw [reducedVelNorm_def, dualPresNorm_def, dotProduct_divGramMatrix_mulVec, hME_uStar,
      hE_uStar, dotProduct_comm]
  have hnum_eq : uStar ⬝ᵥ (E21ᵀ *ᵥ p) = dualPresNorm M2 p ^ 2 := by
    rw [dotProduct_transpose_mulVec_eq, hE_uStar, dualPresNorm_sq hM2]
  have hprod_eq : uStar ⬝ᵥ (E21ᵀ *ᵥ p) = reducedVelNorm E21 M2 uStar * dualPresNorm M2 p := by
    rw [hnum_eq, hnorm_eq, sq]
  have hquot_eq : p ≠ 0 → reducedInfSupQuot E21 M2 p uStar = 1 := fun hp_ne ↦ by
    have hden_ne : reducedVelNorm E21 M2 uStar * dualPresNorm M2 p ≠ 0 := by
      rw [hnorm_eq]
      exact mul_ne_zero (dualPresNorm_pos hM2 hp_ne).ne' (dualPresNorm_pos hM2 hp_ne).ne'
    rw [reducedInfSupQuot_def, hprod_eq, div_self hden_ne]
  refine ⟨uStar, ⟨huStar_mem, hME_uStar, hne_iff, hnorm_eq, hnum_eq, hprod_eq, hquot_eq⟩,
    fun v ⟨hv_mem, hv_ME, _, _, _, _, _⟩ ↦ ?_⟩
  have hEv : E21 *ᵥ (v - uStar) = 0 := (isUnit_mulVec_eq_zero_iff hM2.isUnit).mp
    (by rw [mulVec_sub, mulVec_sub, hv_ME, hME_uStar, sub_self])
  have hbot : v - uStar ∈ LinearMap.ker E21.mulVecLin ⊓ weightedOrthKer E21 W :=
    ⟨hEv, (weightedOrthKer E21 W).sub_mem hv_mem huStar_mem⟩
  rw [hcompl.inf_eq_bot] at hbot
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hbot)

theorem reducedInfSupConst_def (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) (W : Matrix n n ℝ) :
    reducedInfSupConst E21 M2 W =
      sInf (Set.range fun p : {p : m → ℝ // p ∈ weightedOrthKer E21ᵀ M2⁻¹ ∧ p ≠ 0} ↦
        sSup (Set.range fun u : {u : n → ℝ // u ∈ weightedOrthKer E21 W ∧ u ≠ 0} ↦
          reducedInfSupQuot E21 M2 p.1 u.1)) := rfl

/-- **Section 2 Main Theorem (``, ``,
``)**: whenever `E21 ≠ 0`, `M2.PosDef`, and `W.PosDef`,
`reducedInfSupConst E21 M2 W = 1`. -/
theorem reducedInfSupConst_eq_one {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ} {W : Matrix n n ℝ}
    (hE : E21 ≠ 0) (hM2 : M2.PosDef) (hW : W.PosDef) :
    reducedInfSupConst E21 M2 W = 1 := by
  obtain ⟨p₀, hp₀_mem, hp₀_ne⟩ : ∃ p : m → ℝ, p ∈ weightedOrthKer E21ᵀ M2⁻¹ ∧ p ≠ 0 := by
    have ⟨i₀, j₀, hij⟩ : ∃ i j, E21 i j ≠ 0 := by by_contra! hall; exact hE (Matrix.ext hall)
    classical
    have hEu₀ : E21 *ᵥ Pi.single j₀ (1 : ℝ) ≠ 0 := fun h0 ↦ hij <| by
      simpa only [mulVec_single_one, col_apply, Pi.zero_apply] using congrFun h0 i₀
    exact ⟨(M2 * E21) *ᵥ Pi.single j₀ (1 : ℝ),
      (weightedOrthKer_transpose_inv_eq_range E21 hM2).symm ▸ ⟨Pi.single j₀ 1, rfl⟩,
      by rw [← mulVec_mulVec]; exact mt (isUnit_mulVec_eq_zero_iff hM2.isUnit).mp hEu₀⟩
  have hinner : ∀ p : {p : m → ℝ // p ∈ weightedOrthKer E21ᵀ M2⁻¹ ∧ p ≠ 0},
      sSup (Set.range fun u : {u : n → ℝ // u ∈ weightedOrthKer E21 W ∧ u ≠ 0} ↦
        reducedInfSupQuot E21 M2 p.1 u.1) = 1 := fun p ↦ by
    obtain ⟨uStar, ⟨hu_mem, _, hu_ne_iff, _, _, _, hquot⟩, _⟩ :=
      existsUnique_mem_weightedOrthKer_mulVec_eq E21 hM2 hW p.2.1
    have hu_ne : uStar ≠ 0 := hu_ne_iff.mpr p.2.2
    let g : {u : n → ℝ // u ∈ weightedOrthKer E21 W ∧ u ≠ 0} → ℝ :=
      fun u ↦ reducedInfSupQuot E21 M2 p.1 u.1
    change sSup (Set.range g) = 1
    apply le_antisymm
    · exact csSup_le ⟨_, ⟨⟨uStar, hu_mem, hu_ne⟩, rfl⟩⟩ fun _ ⟨u, hu⟩ ↦
        hu ▸ reducedInfSupQuot_le_one E21 hM2 p.1 u.1
    · rw [← hquot p.2.2]
      exact le_csSup ⟨1, fun _ ⟨u, hu⟩ ↦ hu ▸ reducedInfSupQuot_le_one E21 hM2 p.1 u.1⟩
        ⟨⟨uStar, hu_mem, hu_ne⟩, rfl⟩
  rw [reducedInfSupConst_def]
  have hrange : (Set.range fun p : {p : m → ℝ // p ∈ weightedOrthKer E21ᵀ M2⁻¹ ∧ p ≠ 0} ↦
      sSup (Set.range fun u : {u : n → ℝ // u ∈ weightedOrthKer E21 W ∧ u ≠ 0} ↦
        reducedInfSupQuot E21 M2 p.1 u.1)) = {1} := by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨p, hr⟩ ↦ hr ▸ hinner p,
      fun hr ↦ ⟨⟨p₀, hp₀_mem, hp₀_ne⟩, hr ▸ hinner ⟨p₀, hp₀_mem, hp₀_ne⟩⟩⟩
  rw [hrange, csInf_singleton]

/-- Specialization of `reducedInfSupConst_eq_one` when `m` is nonempty and `E21` has full row
rank. -/
theorem reducedInfSupConst_eq_one_of_hasFullRowRank [Nonempty m] {E21 : Matrix m n ℝ}
    {M2 : Matrix m m ℝ} {W : Matrix n n ℝ} (hE : E21.HasFullRowRank) (hM2 : M2.PosDef)
    (hW : W.PosDef) :
    reducedInfSupConst E21 M2 W = 1 := by
  have hE_ne : E21 ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    obtain ⟨u, hu⟩ := hE.surjective_mulVec (fun _ ↦ (1 : ℝ))
    have h0i : ((0 : Matrix m n ℝ) *ᵥ u) i₀ = 1 := by rw [← h0]; exact congrFun hu i₀
    simp at h0i
  exact reducedInfSupConst_eq_one hE_ne hM2 hW

/-- **Discrepancy #1 Counterexample (Line 269)**: when `M1.PosDef` and `M2.PosDef`, for every
nonzero `p : m → ℝ` and `uStar : n → ℝ` with `M2 *ᵥ (E21 *ᵥ uStar) = p`, `uStar ≠ 0`,
`0 < uStar ⬝ᵥ (M1 *ᵥ uStar)`, and `dualPresNorm M2 p < fullHDivVelNorm M1 E21 M2 uStar`. -/
theorem dualPresNorm_lt_fullHDivVelNorm_of_mulVec_eq {M1 : Matrix n n ℝ} {E21 : Matrix m n ℝ}
    {M2 : Matrix m m ℝ} (hM1 : M1.PosDef) (hM2 : M2.PosDef) {p : m → ℝ} (hp : p ≠ 0)
    {uStar : n → ℝ} (huStar : M2 *ᵥ (E21 *ᵥ uStar) = p) :
    uStar ≠ 0 ∧ 0 < uStar ⬝ᵥ (M1 *ᵥ uStar) ∧
      dualPresNorm M2 p < fullHDivVelNorm M1 E21 M2 uStar := by
  have hu_ne : uStar ≠ 0 := fun h0 ↦ hp (by rw [← huStar, h0, mulVec_zero, mulVec_zero])
  have hred_eq : reducedVelNorm E21 M2 uStar ^ 2 = dualPresNorm M2 p ^ 2 := by
    have hEu : E21 *ᵥ uStar = M2⁻¹ *ᵥ p := by
      calc E21 *ᵥ uStar = (M2⁻¹ * M2) *ᵥ (E21 *ᵥ uStar) := by rw [posDef_inv_mul hM2, one_mulVec]
        _ = M2⁻¹ *ᵥ (M2 *ᵥ (E21 *ᵥ uStar)) := (mulVec_mulVec _ _ _).symm
        _ = M2⁻¹ *ᵥ p := by rw [huStar]
    rw [reducedVelNorm_sq E21 hM2.posSemidef, dualPresNorm_sq hM2, dotProduct_divGramMatrix_mulVec,
      huStar, hEu, dotProduct_comm]
  have hlt_sq : dualPresNorm M2 p ^ 2 < fullHDivVelNorm M1 E21 M2 uStar ^ 2 := by
    rw [fullHDivVelNorm_sq hM1.posSemidef E21 hM2.posSemidef, hred_eq]
    linarith [posDef_quad_pos hM1 hu_ne]
  refine ⟨hu_ne, posDef_quad_pos hM1 hu_ne, ?_⟩
  by_contra! hle
  have hfull_nn : 0 ≤ fullHDivVelNorm M1 E21 M2 uStar := by
    rw [fullHDivVelNorm_def]; exact Real.sqrt_nonneg _
  linarith [pow_le_pow_left₀ hfull_nn hle 2]

theorem fullHDivInfSupQuot_def (M1 : Matrix n n ℝ) (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ)
    (p : m → ℝ) (u : n → ℝ) :
    fullHDivInfSupQuot M1 E21 M2 p u =
      (u ⬝ᵥ (E21ᵀ *ᵥ p)) / (fullHDivVelNorm M1 E21 M2 u * dualPresNorm M2 p) := rfl

theorem fullHDivInfSupConst_def (M1 : Matrix n n ℝ) (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) :
    fullHDivInfSupConst M1 E21 M2 = algInfSup E21 (M1 + divGramMatrix E21 M2) M2⁻¹ := rfl

/-- **Exact Formula for the Full `H(div)` Inf–Sup Constant**: when `m` is nonempty, `E21` has full
row rank, `M1.PosDef`, and `M2.PosDef`,
`fullHDivInfSupConst M1 E21 M2 = 1 / √(1 + ((algInfSup E21 M1 M2⁻¹) ^ 2)⁻¹)`. -/
theorem fullHDivInfSupConst_eq_inv_sqrt [Nonempty m]
    {M1 : Matrix n n ℝ} {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hE : E21.HasFullRowRank) (hM1 : M1.PosDef) (hM2 : M2.PosDef) :
    fullHDivInfSupConst M1 E21 M2 =
      1 / Real.sqrt (1 + ((algInfSup E21 M1 M2⁻¹) ^ 2)⁻¹) := by
  have hT : (M1 + divGramMatrix E21 M2).PosDef :=
    posDef_add_divGramMatrix hM1 E21 hM2.posSemidef
  have hγ_pos : 0 < algInfSup E21 M1 M2⁻¹ := algInfSup_pos hE hM1 hM2.inv
  have hβ_pos : 0 < fullHDivInfSupConst M1 E21 M2 := algInfSup_pos hE hT hM2.inv
  set γ2 := (algInfSup E21 M1 M2⁻¹) ^ 2
  have hγ2_pos : 0 < γ2 := sq_pos_of_pos hγ_pos
  have hinv_inv : (M2⁻¹)⁻¹ = M2 := Matrix.inv_eq_left_inv (posDef_mul_inv hM2)
  have hβ2_eq : (fullHDivInfSupConst M1 E21 M2) ^ 2 = (1 + γ2⁻¹)⁻¹ := by
    rw [fullHDivInfSupConst_def, ← sInf_genInfSupEigSet_eq_algInfSup_sq hE hT hM2.inv]
    apply le_antisymm
    · obtain ⟨_, v, hv_ne, heig⟩ :=
        (mem_genInfSupEigSet_iff E21 M1 M2⁻¹).mp (algInfSup_sq_mem_genInfSupEigSet hE hM1 hM2.inv)
      rw [hinv_inv, ← divGramMatrix_def] at heig
      have hv_eig : divGramMatrix E21 M2 *ᵥ v =
          (1 + γ2⁻¹)⁻¹ • ((M1 + divGramMatrix E21 M2) *ᵥ v) := by
        have hM1v : M1 *ᵥ v = γ2⁻¹ • (divGramMatrix E21 M2 *ᵥ v) := by
          rw [heig, smul_smul, inv_mul_cancel₀ hγ2_pos.ne', one_smul]
        rw [add_mulVec, hM1v]
        conv_lhs => rw [← one_smul ℝ (divGramMatrix E21 M2 *ᵥ v)]
        conv_rhs =>
          arg 2; arg 2; rw [← one_smul ℝ (divGramMatrix E21 M2 *ᵥ v)]
        rw [← add_smul, smul_smul, add_comm (γ2⁻¹) 1, inv_mul_cancel₀ (by positivity)]
      refine csInf_le ⟨0, fun _ hν ↦ ((mem_genInfSupEigSet_iff _ _ _).mp hν).1.le⟩
        ((mem_genInfSupEigSet_iff _ _ _).mpr ⟨by positivity, v, hv_ne, ?_⟩)
      rwa [hinv_inv, ← divGramMatrix_def]
    · refine le_csInf ⟨_, algInfSup_sq_mem_genInfSupEigSet hE hT hM2.inv⟩ fun ν hν ↦ ?_
      obtain ⟨hν_pos, v, hv_ne, heig⟩ := (mem_genInfSupEigSet_iff _ _ _).mp hν
      rw [hinv_inv, ← divGramMatrix_def] at heig
      have hν_lt_one : ν < 1 := by
        have hdot := congrArg (dotProduct v) heig
        rw [add_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_add] at hdot
        have hM1v_pos : 0 < v ⬝ᵥ (M1 *ᵥ v) := posDef_quad_pos hM1 hv_ne
        have hGv_nn : 0 ≤ v ⬝ᵥ (divGramMatrix E21 M2 *ᵥ v) :=
          posSemidef_quad_nonneg (posSemidef_divGramMatrix E21 hM2.posSemidef) v
        nlinarith
      have hμ_pos : 0 < ν / (1 - ν) := div_pos hν_pos (sub_pos.mpr hν_lt_one)
      have hμ_mem : ν / (1 - ν) ∈ genInfSupEigSet E21 M1 M2⁻¹ := by
        rw [mem_genInfSupEigSet_iff]
        refine ⟨hμ_pos, v, hv_ne, ?_⟩
        rw [hinv_inv, ← divGramMatrix_def]
        have hrel : (1 - ν) • (divGramMatrix E21 M2 *ᵥ v) = ν • (M1 *ᵥ v) := by
          have h1 : divGramMatrix E21 M2 *ᵥ v =
              ν • (M1 *ᵥ v) + ν • (divGramMatrix E21 M2 *ᵥ v) := by
            simpa only [add_mulVec, smul_add] using heig
          rw [sub_smul, one_smul]
          calc divGramMatrix E21 M2 *ᵥ v - ν • (divGramMatrix E21 M2 *ᵥ v)
              = (ν • (M1 *ᵥ v) + ν • (divGramMatrix E21 M2 *ᵥ v)) -
                  ν • (divGramMatrix E21 M2 *ᵥ v) := by rw [← h1]
            _ = ν • (M1 *ᵥ v) := add_sub_cancel_right _ _
        calc divGramMatrix E21 M2 *ᵥ v
            = ((1 - ν)⁻¹ * (1 - ν)) • (divGramMatrix E21 M2 *ᵥ v) := by
              rw [inv_mul_cancel₀ (sub_pos.mpr hν_lt_one).ne', one_smul]
          _ = (1 - ν)⁻¹ • ((1 - ν) • (divGramMatrix E21 M2 *ᵥ v)) := mul_smul _ _ _
          _ = (ν / (1 - ν)) • (M1 *ᵥ v) := by rw [hrel, smul_smul, div_eq_mul_inv, mul_comm]
      have hmul1 : γ2 * (1 - ν) ≤ ν :=
        (le_div_iff₀ (sub_pos.mpr hν_lt_one)).mp
          (algInfSup_sq_le_of_mem_genInfSupEigSet hE hM1 hM2.inv hμ_mem)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hmul2 : 1 - ν ≤ γ2⁻¹ * ν :=
        calc 1 - ν = γ2⁻¹ * (γ2 * (1 - ν)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hγ2_pos.ne', one_mul]
          _ ≤ γ2⁻¹ * ν := mul_le_mul_of_nonneg_left hmul1 (inv_nonneg.mpr hγ2_pos.le)
      linarith
  have hrhs_pos : 0 < 1 / Real.sqrt (1 + γ2⁻¹) := by positivity
  have hsq_rhs : (1 / Real.sqrt (1 + γ2⁻¹)) ^ 2 = (1 + γ2⁻¹)⁻¹ := by
    rw [one_div, inv_pow, Real.sq_sqrt (by positivity)]
  exact (sq_eq_sq₀ hβ_pos.le hrhs_pos.le).mp (hβ2_eq.trans hsq_rhs.symm)

/-- **Strict `< 1` Bound for the Full `H(div)` Inf–Sup Constant**: when `m` is nonempty, `E21` has
full row rank, `M1.PosDef`, and `M2.PosDef`, `0 < fullHDivInfSupConst M1 E21 M2` and
`fullHDivInfSupConst M1 E21 M2 < 1`. -/
theorem fullHDivInfSupConst_lt_one [Nonempty m]
    {M1 : Matrix n n ℝ} {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hE : E21.HasFullRowRank) (hM1 : M1.PosDef) (hM2 : M2.PosDef) :
    0 < fullHDivInfSupConst M1 E21 M2 ∧ fullHDivInfSupConst M1 E21 M2 < 1 := by
  have hpos : 0 < fullHDivInfSupConst M1 E21 M2 :=
    algInfSup_pos hE (posDef_add_divGramMatrix hM1 E21 hM2.posSemidef) hM2.inv
  refine ⟨hpos, ?_⟩
  rw [fullHDivInfSupConst_eq_inv_sqrt hE hM1 hM2]
  have hγ_pos : 0 < algInfSup E21 M1 M2⁻¹ := algInfSup_pos hE hM1 hM2.inv
  have hgt1 : 1 < 1 + ((algInfSup E21 M1 M2⁻¹) ^ 2)⁻¹ := by
    linarith [inv_pos.mpr (sq_pos_of_pos hγ_pos)]
  have hsqrt_gt1 : 1 < Real.sqrt (1 + ((algInfSup E21 M1 M2⁻¹) ^ 2)⁻¹) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + ((algInfSup E21 M1 M2⁻¹) ^ 2)⁻¹) :=
        (Real.sqrt_lt_sqrt_iff zero_le_one).mpr hgt1
  exact (div_lt_one (by linarith)).mpr hsqrt_gt1

end DiscreteInfSupSection2

/-! ### 3. Conforming Mixed Finite-Element Subspaces (Section 2, Lines 237–260) -/

section ConformingSubspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- **Section 2 Continuous-to-Discrete Quotient Identity (lines 240–257)**: on
`S : ConformingMixedDofSpace mu Ω m n`, the continuous divergence Rayleigh quotient equals
`reducedInfSupQuot S.E21 S.M2 (S.dofPres p) (S.dofVel u)`. -/
theorem ConformingMixedDofSpace.reducedInfSupQuot_eq (S : ConformingMixedDofSpace mu Ω m n)
    (p : S.presSpace) (u : S.velSpace) :
    divBilinForm mu Ω p.1 u.1 / (hDivReducedNorm u.1 * ‖p.1‖) =
      reducedInfSupQuot S.E21 S.M2 (S.dofPres p) (S.dofVel u) := by
  rw [S.pairing_eq p u, ← dotProduct_transpose_mulVec_eq, S.reducedNorm_eq u, S.presNorm_eq p,
    reducedInfSupQuot_def]

/-- **Section 2 Conforming Cauchy–Schwarz Bound (``, lines 255–258)**:
`reducedInfSupQuot S.E21 S.M2 (S.dofPres p) (S.dofVel u) ≤ 1` follows directly from
`real_inner_le_norm p.1 (SobolevDiv.HDiv.div u.1)`. -/
theorem ConformingMixedDofSpace.reducedInfSupQuot_le_one (S : ConformingMixedDofSpace mu Ω m n)
    (p : S.presSpace) (u : S.velSpace) :
    reducedInfSupQuot S.E21 S.M2 (S.dofPres p) (S.dofVel u) ≤ 1 := by
  rw [← S.reducedInfSupQuot_eq p u, divBilinForm_apply, hDivReducedNorm_def]
  rcases (mul_nonneg (norm_nonneg (SobolevDiv.HDiv.div u.1)) (norm_nonneg p.1)).eq_or_lt with
    h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos, mul_comm]
    exact real_inner_le_norm p.1 (SobolevDiv.HDiv.div u.1)

/-- **Section 2 Conforming Inf–Sup Upper Bound (line 260)**: pulling discrete vectors back via
`S.dofPres.symm` and `S.dofVel.symm` yields `reducedInfSupConst S.E21 S.M2 W ≤ 1`. -/
theorem ConformingMixedDofSpace.reducedInfSupConst_le_one (S : ConformingMixedDofSpace mu Ω m n)
    {W : Matrix n n ℝ} (hE : S.E21 ≠ 0) (hM2 : S.M2.PosDef) (hW : W.PosDef) :
    reducedInfSupConst S.E21 S.M2 W ≤ 1 := by
  classical
  have hquot : ∀ (p : m → ℝ) (u : n → ℝ), reducedInfSupQuot S.E21 S.M2 p u ≤ 1 := fun p u ↦ by
    simpa only [LinearEquiv.apply_symm_apply] using
      S.reducedInfSupQuot_le_one (S.dofPres.symm p) (S.dofVel.symm u)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ : ∃ u : n → ℝ, u ∈ weightedOrthKer S.E21 W ∧ u ≠ 0 := by
    by_contra! hall
    have htop : LinearMap.ker S.E21.mulVecLin = ⊤ := by
      have hcod := (ker_compl_weightedOrthKer S.E21 hW).codisjoint
      rw [(Submodule.eq_bot_iff _).mpr hall, codisjoint_iff, sup_bot_eq] at hcod; exact hcod
    apply hE; ext i j
    have hi : (S.E21 *ᵥ Pi.single j (1 : ℝ)) i = 0 :=
      congrFun (htop ▸ Submodule.mem_top : Pi.single j 1 ∈ LinearMap.ker S.E21.mulVecLin) i
    simpa only [mulVec_single_one, col_apply, Matrix.zero_apply] using hi
  obtain ⟨p₀, hp₀_mem, hp₀_ne⟩ : ∃ p : m → ℝ, p ∈ weightedOrthKer S.E21ᵀ S.M2⁻¹ ∧ p ≠ 0 := by
    obtain ⟨i₀, j₀, hij⟩ : ∃ i j, S.E21 i j ≠ 0 := by
      by_contra! hall; exact hE (Matrix.ext hall)
    have hEu₀ : S.E21 *ᵥ Pi.single j₀ (1 : ℝ) ≠ 0 := fun h0 ↦ hij <| by
      simpa only [mulVec_single_one, col_apply, Pi.zero_apply] using congrFun h0 i₀
    exact ⟨(S.M2 * S.E21) *ᵥ Pi.single j₀ (1 : ℝ),
      (weightedOrthKer_transpose_inv_eq_range S.E21 hM2).symm ▸ ⟨Pi.single j₀ 1, rfl⟩,
      by rw [← mulVec_mulVec]; exact mt (isUnit_mulVec_eq_zero_iff hM2.isUnit).mp hEu₀⟩
  let F : {p : m → ℝ // p ∈ weightedOrthKer S.E21ᵀ S.M2⁻¹ ∧ p ≠ 0} → ℝ := fun p ↦
    sSup (Set.range fun u : {u : n → ℝ // u ∈ weightedOrthKer S.E21 W ∧ u ≠ 0} ↦
      reducedInfSupQuot S.E21 S.M2 p.1 u.1)
  have hbdd : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hbdd_u : BddAbove (Set.range fun u : {u : n → ℝ // u ∈ weightedOrthKer S.E21 W ∧ u ≠ 0} ↦
        reducedInfSupQuot S.E21 S.M2 p.1 u.1) := ⟨1, fun _ ⟨u, hu⟩ ↦ hu ▸ hquot p.1 u.1⟩
    have h1 := le_csSup hbdd_u ⟨⟨u₀, hu₀_mem, hu₀_ne⟩, rfl⟩
    have h2 := le_csSup hbdd_u
      ⟨⟨-u₀, (weightedOrthKer S.E21 W).neg_mem hu₀_mem, neg_ne_zero.mpr hu₀_ne⟩, rfl⟩
    have hneg_q : reducedInfSupQuot S.E21 S.M2 p.1 (-u₀) =
        -reducedInfSupQuot S.E21 S.M2 p.1 u₀ := by
      simp only [reducedInfSupQuot_def, reducedVelNorm_def, neg_dotProduct,
        mulVec_neg, dotProduct_neg, neg_neg, neg_div]
    linarith
  have hle_one : F ⟨p₀, hp₀_mem, hp₀_ne⟩ ≤ 1 :=
    csSup_le ⟨_, ⟨⟨u₀, hu₀_mem, hu₀_ne⟩, rfl⟩⟩ fun _ ⟨u, hu⟩ ↦ hu ▸ hquot p₀ u.1
  rw [reducedInfSupConst_def]
  exact csInf_le_of_le hbdd ⟨⟨p₀, hp₀_mem, hp₀_ne⟩, rfl⟩ hle_one

end ConformingSubspaces

end Papers.arxiv_2105_10673

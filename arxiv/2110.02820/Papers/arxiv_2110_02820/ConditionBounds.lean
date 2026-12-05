module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Joel A. Tropp, Madeleine
   Udell, "Randomized Nyström Preconditioning", arXiv:2110.02820,
   https://arxiv.org/abs/2110.02820, DOI: https://doi.org/10.1137/21m1466244. Original paper
   copyright (c) 2021 Zachary Frangella, Joel A. Tropp, Madeleine Udell, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import Papers.arxiv_2110_02820.Defs
public import Papers.arxiv_2110_02820.Preconditioner

import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Deterministic Condition Bounds, Optimal Low-Rank Preconditioning, and PCG Convergence

Deterministic spectral conditioning analysis and Preconditioned Conjugate Gradient (PCG)
convergence guarantees for randomized Nyström preconditioning of regularized positive semidefinite
linear systems `(A + μ • 1) x = b`:

1. **Deterministic condition number sandwich (``, ``)**:
   upper bound `κ₂(P⁻¹/² A_μ P⁻¹/²) ≤ (σ + μ + ‖A - Ahat‖) / μ` for all `n` and `μ > 0`, full
   two-sided sandwich with `min (1 / μ) ((σ + λ_n + 2 μ) / ((σ + μ) (λ_n + μ)))` for `0 < n` and
   `μ > 0`, and the positive-definite `μ ≥ 0` extension.
2. **Optimal low-rank preconditioner (``, ``,
   ``)**: family `IsConstOffSubspacePrecond`, explicit minimizer
   `optimalLowRankPrecond`, exact condition number `(λ_{l+1} + μ) / (λ_n + μ)`, and global
   optimality over the family.
3. **PCG convergence guarantees and `M`-norm counterexample (``,
   ``)**: general Chebyshev convergence in `A_μ.energyNorm`, the `κ ≤ 56`
   corollary (`2 * 0.77^t` and `⌈3.8 log(2/ε)⌉` / `⌈3.9 log(2/ε)⌉`), general `τ₀`-based and
   `τ = 44` (`⌈3.48 log(2/ε)⌉`) iteration bounds, and a compiling 8-dimensional counterexample
   refuting the `M = P⁻¹/² A_μ P⁻¹/²`-norm version of `ConvergenceCorollary`.

## Main declarations

- **Deterministic condition number sandwich**:
  `Papers.arxiv_2110_02820.nystromPrecond_cond_le_div_mu`,
  `Papers.arxiv_2110_02820.nystromPrecond_cond_sandwich`,
  `Papers.arxiv_2110_02820.nystromPrecond_cond_sandwich_of_posDef`.
- **Optimal low-rank preconditioner**:
  `Papers.arxiv_2110_02820.IsConstOffSubspacePrecond`,
  `Papers.arxiv_2110_02820.optimalLowRankPrecond`,
  `Papers.arxiv_2110_02820.optimalLowRankPrecond_def`,
  `Papers.arxiv_2110_02820.optimalLowRankPrecond_mem`,
  `Papers.arxiv_2110_02820.optimalLowRankPrecond_cond_eq`,
  `Papers.arxiv_2110_02820.optimalLowRankPrecond_cond_le`.
- **PCG convergence and counterexample**:
  `Papers.arxiv_2110_02820.pcg_convergence_of_cond_le`,
  `Papers.arxiv_2110_02820.nystromPCG_convergence_of_cond_le_56`,
  `Papers.arxiv_2110_02820.nystromPCG_convergence_of_cond_le_56_intro`,
  `Papers.arxiv_2110_02820.pcg_convergence_iterations_of_tau0`,
  `Papers.arxiv_2110_02820.pcg_convergence_iterations_tau_44`,
  `Papers.arxiv_2110_02820.exists_convergenceCorollary_M_norm_counterexample`.

## Source correspondence

Adapted from `arXiv:2110.02820`:
- ``, `` (`NystromPCG.tex:206-220`, `Appendix.tex:52-148`):
  `nystromPrecond_cond_le_div_mu`, `nystromPrecond_cond_sandwich`,
  `nystromPrecond_cond_sandwich_of_posDef`.
- ``, ``, ``
  (`NystromPCG.tex:14-25`, `arxiv_supplement.tex:87-123`):
  `IsConstOffSubspacePrecond`, `optimalLowRankPrecond`, `optimalLowRankPrecond_mem`,
  `optimalLowRankPrecond_cond_eq`, `optimalLowRankPrecond_cond_le`.
- `` (`introduction.tex:107-118`, `NystromPCG.tex:182-195`,
  `Appendix.tex:186-200`) and `` item 3 + Corollary item 3
  (`NystromPCG.tex:349-369`):
  `pcg_convergence_of_cond_le`, `nystromPCG_convergence_of_cond_le_56`,
  `nystromPCG_convergence_of_cond_le_56_intro`, `pcg_convergence_iterations_of_tau0`,
  `pcg_convergence_iterations_tau_44`, `exists_convergenceCorollary_M_norm_counterexample`.

## Formalization Notes

In `arXiv:2110.02820` (`introduction.tex:112-115` and `NystromPCG.tex:189-191`), the convergence
corollary states the PCG relative error bound in the `M = P⁻¹/² A_μ P⁻¹/²` energy norm on the
unpreconditioned iterates `x_t`, whereas split-preconditioned CG satisfies the Chebyshev bound in
the `A_μ`-energy norm (`nystromPCG_convergence_of_cond_le_56`). The `M`-norm statement is refuted
on a genuine rank-7 Nyström preconditioner in dimension `n = 8` by
`exists_convergenceCorollary_M_norm_counterexample`.
-/

public section

namespace Papers.arxiv_2110_02820

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

/-! ### Private spectral, Loewner, and diagonal-algebra helpers -/

section Helpers

private lemma cfcSqrt_transpose_eq_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq

private lemma dotProduct_mulVec_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    dotProduct (M *ᵥ x) y = dotProduct x (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma conj_le_of_le {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hC : Cᵀ = C) (hAB : A ≤ B) : C * A * C ≤ C * B * C := by
  rw [Matrix.le_iff] at hAB ⊢
  rw [show C * B * C - C * A * C = C * (B - A) * Cᴴ by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hC, Matrix.mul_sub, Matrix.sub_mul]]
  exact hAB.mul_mul_conjTranspose_same C

private lemma smul_le_smul_of_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hAB : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff] at hAB ⊢; rw [← smul_sub]; exact hAB.smul hc

private lemma maxEigenvalue_le_of_le_smul_one {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {c : ℝ}
    (hle : M ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ)) : hM.maxEigenvalue ≤ c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine hM.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
  have h := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
  rwa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at h

private lemma le_minEigenvalue_of_smul_one_le {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {c : ℝ}
    (hle : c • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M) : c ≤ hM.minEigenvalue := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine hM.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
  have h := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
  rwa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at h

private lemma smul_one_le_of_minEigenvalue {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    hM.minEigenvalue • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq]) fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact hM.minEigenvalue_mul_dotProduct_le x

private lemma posSemidef_le_l2OpNorm_smul_one {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosSemidef) :
    E ≤ ‖E.toEuclideanLin.toContinuousLinearMap‖ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, hE.isHermitian.eq]) fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg, ← hE.maxEigenvalue_eq_l2_opNorm]
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact hE.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul x
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    simp [dotProduct]

private lemma minEigenvalue_regMatrix_eq {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (μ : ℝ) :
    (isHermitian_regMatrix hA.isHermitian μ).isSymm.minEigenvalue = eigValOrZero A n + μ := by
  have hreg_h : (regMatrix A μ).IsHermitian := isHermitian_regMatrix hA.isHermitian μ
  have hAdd : (A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := regMatrix_def A μ ▸ hreg_h
  rw [← eigValOrZero_card_eq_minEigenvalue hn hreg_h, eigValOrZero_eq_nthEig hreg_h hn,
    eigValOrZero_eq_nthEig hA.isHermitian hn, nthEig_congr (regMatrix_def A μ) hreg_h hAdd]
  exact nthEig_add_smul_one hA μ (by omega) hAdd

private lemma inv_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma maxEigenvalue_congr_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma minEigenvalue_congr_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) : hA.minEigenvalue = hB.minEigenvalue := by
  subst h; rfl

private lemma posDef_minEigenvalue_pos {n : ℕ} [Nonempty (Fin n)] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) : 0 < hM.isHermitian.isSymm.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hM.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hv1
  have hpos := hM.dotProduct_mulVec_pos hv0
  simpa [heig, dotProduct_smul, smul_eq_mul, hv1] using hpos

private lemma smul_one_eq_orthogonal_diagonal {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hVV : V * Vᵀ = 1) (c : ℝ) :
    c • (1 : Matrix (Fin n) (Fin n) ℝ) = V * Matrix.diagonal (fun _ : Fin n ↦ c) * Vᵀ := by
  rw [show Matrix.diagonal (fun _ : Fin n ↦ c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) by
    ext i j; by_cases h : i = j <;> simp [h],
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]

private lemma inv_orthogonal_mul_diagonal' {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1)
    {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (V * Matrix.diagonal d * Vᵀ)⁻¹ = V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  calc
    (V * Matrix.diagonal d * Vᵀ) * (V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ)
      = V * (Matrix.diagonal d * (Vᵀ * V) * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = V * (1 : Matrix (Fin n) (Fin n) ℝ) * Vᵀ := by
        rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 3; ext i; exact mul_inv_cancel₀ (hd i)
    _ = 1 := by rw [Matrix.mul_one, _root_.mul_eq_one_comm.mp hV]

private lemma cfcSqrt_orthogonal_mul_diagonal' {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (V * Matrix.diagonal d * Vᵀ) = V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ := by
  have hpsd : (V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Real.sqrt_nonneg _).mul_mul_conjTranspose_same
      V
  refine CFC.sqrt_unique ?_ hpsd.nonneg
  calc
    (V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ) *
        (V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ)
      = V * (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * (Vᵀ * V) *
          Matrix.diagonal (fun i ↦ Real.sqrt (d i))) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal d * Vᵀ := by
        rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 3; ext i; exact Real.mul_self_sqrt (hd i)

private lemma posDef_orthogonal_mul_diagonal' {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (V * Matrix.diagonal d * Vᵀ).PosDef := by
  have hdet : Vᵀ.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 := congrArg Matrix.det (_root_.mul_eq_one_comm.mp hV)
    rwa [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
  have hinj : Function.Injective Vᵀ.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  simpa only [Matrix.conjTranspose_conjTranspose] using
    (Matrix.posDef_diagonal_iff.mpr hd).conjTranspose_mul_mul_same (B := Vᴴ) (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hinj)

private lemma mulVec_orthogonal_mul_diagonal_single {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) (d : Fin n → ℝ) (k : Fin n) :
    (V * Matrix.diagonal d * Vᵀ) *ᵥ (V *ᵥ Pi.single k (1 : ℝ)) =
      d k • (V *ᵥ Pi.single k (1 : ℝ)) := by
  calc
    (V * Matrix.diagonal d * Vᵀ) *ᵥ (V *ᵥ Pi.single k (1 : ℝ))
      = V *ᵥ ((Matrix.diagonal d * (Vᵀ * V)) *ᵥ Pi.single k (1 : ℝ)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = d k • (V *ᵥ Pi.single k (1 : ℝ)) := by
        rw [hV, Matrix.mul_one, Matrix.diagonal_mulVec_single, mul_one,
          show Pi.single k (d k) = d k • Pi.single k (1 : ℝ) by
            ext j; by_cases h : j = k <;> simp [h],
          Matrix.mulVec_smul]

private lemma orthogonal_single_ne_zero {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) (k : Fin n) : V *ᵥ Pi.single k (1 : ℝ) ≠ 0 := fun h0 ↦ by
  have h1 : dotProduct (V *ᵥ Pi.single k (1 : ℝ)) (V *ᵥ Pi.single k (1 : ℝ)) = 1 := by
    rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    simp [dotProduct, Pi.single_apply]
  simp [h0] at h1

private lemma maxEigenvalue_orthogonal_mul_diagonal' {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1) {d : Fin n → ℝ} {c : ℝ}
    (hSym : (V * Matrix.diagonal d * Vᵀ).IsSymm) (hle : ∀ i, d i ≤ c) (hatt : ∃ i, d i = c) :
    hSym.maxEigenvalue = c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ ?_
  · refine maxEigenvalue_le_of_le_smul_one hn hSym ?_
    rw [Matrix.le_iff, smul_one_eq_orthogonal_diagonal (_root_.mul_eq_one_comm.mp hV) c,
      ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      sub_nonneg.mpr (hle i)).mul_mul_conjTranspose_same V
  · obtain ⟨i₀, hi₀⟩ := hatt
    exact (hSym.eigenvalue_mem_Icc_of_mulVec_eq_smul (orthogonal_single_ne_zero hV i₀)
      (hi₀ ▸ mulVec_orthogonal_mul_diagonal_single hV d i₀)).2

private lemma minEigenvalue_orthogonal_mul_diagonal' {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1) {d : Fin n → ℝ} {c : ℝ}
    (hSym : (V * Matrix.diagonal d * Vᵀ).IsSymm) (hge : ∀ i, c ≤ d i) (hatt : ∃ i, d i = c) :
    hSym.minEigenvalue = c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, hi₀⟩ := hatt
    exact (hSym.eigenvalue_mem_Icc_of_mulVec_eq_smul (orthogonal_single_ne_zero hV i₀)
      (hi₀ ▸ mulVec_orthogonal_mul_diagonal_single hV d i₀)).1
  · refine le_minEigenvalue_of_smul_one_le hn hSym ?_
    rw [Matrix.le_iff, smul_one_eq_orthogonal_diagonal (_root_.mul_eq_one_comm.mp hV) c,
      ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      sub_nonneg.mpr (hge i)).mul_mul_conjTranspose_same V

end Helpers

/-! ### Section 1: Deterministic Condition Number Sandwich (`NysPCGThm`) -/

section DeterministicConditionBounds

private lemma maxEigenvalue_symmPrecond_nystromPrecond_le {n l : ℕ} (hn : 0 < n)
    {A Ahat : Matrix (Fin n) (Fin n) ℝ} (hAhat : Ahat.PosSemidef) (hLe : Ahat ≤ A)
    (hRank : Ahat.rank ≤ l) {μ : ℝ} (hμ : 0 ≤ μ) (hσμ : 0 < eigValOrZero Ahat l + μ)
    (hAμ : (regMatrix A μ).PosDef) :
    let hM : (symmPrecond (nystromPrecond Ahat l μ) (regMatrix A μ)).PosDef :=
      posDef_symmPrecond (posDef_nystromPrecond hAhat hRank hμ hσμ) hAμ
    hM.isHermitian.isSymm.maxEigenvalue ≤
      eigValOrZero Ahat l + μ + ‖(A - Ahat).toEuclideanLin.toContinuousLinearMap‖ := by
  intro hM
  set P := nystromPrecond Ahat l μ
  set S := CFC.sqrt P⁻¹
  set E := A - Ahat
  have hP : P.PosDef := posDef_nystromPrecond hAhat hRank hμ hσμ
  have hbounds := inv_sqrt_mul_add_mul_inv_sqrt_bounds hAhat hRank hμ hσμ
  dsimp only at hbounds
  have hSES_le : S * E * S ≤
      ‖E.toEuclideanLin.toContinuousLinearMap‖ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hc := conj_le_of_le (cfcSqrt_transpose_eq_self P⁻¹)
      (posSemidef_le_l2OpNorm_smul_one (Matrix.le_iff.mp hLe))
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self P⁻¹ hP.inv.posSemidef.nonneg] at hc
    exact hc.trans (smul_le_smul_of_le (norm_nonneg _)
      (nystromPrecond_inv_le_one hAhat hRank hμ hσμ))
  have hM_le : symmPrecond P (regMatrix A μ) ≤
      (eigValOrZero Ahat l + μ + ‖E.toEuclideanLin.toContinuousLinearMap‖) •
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [symmPrecond_def, regMatrix_def,
      show A + μ • (1 : Matrix (Fin n) (Fin n) ℝ) = (Ahat + μ • 1) + E by dsimp [E]; abel,
      Matrix.mul_add, Matrix.add_mul, add_smul]
    exact add_le_add hbounds.2.2.1 hSES_le
  exact maxEigenvalue_le_of_le_smul_one hn hM.isHermitian.isSymm hM_le

private lemma inv_minEigenvalue_symmPrecond_nystromPrecond_le {n l : ℕ} (hn : 0 < n)
    {A Ahat : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hAhat : Ahat.PosSemidef)
    (hLe : Ahat ≤ A) (hRank : Ahat.rank ≤ l) {μ : ℝ} (hμ : 0 ≤ μ)
    (hσμ : 0 < eigValOrZero Ahat l + μ) (hAμ : (regMatrix A μ).PosDef) :
    let σ := eigValOrZero Ahat l
    let lamN := eigValOrZero A n
    let hM : (symmPrecond (nystromPrecond Ahat l μ) (regMatrix A μ)).PosDef :=
      posDef_symmPrecond (posDef_nystromPrecond hAhat hRank hμ hσμ) hAμ
    (hM.isHermitian.isSymm.minEigenvalue)⁻¹ ≤ (σ + lamN + 2 * μ) / ((σ + μ) * (lamN + μ)) := by
  intro σ lamN hM
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set P := nystromPrecond Ahat l μ
  set Aμ := regMatrix A μ
  set T : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt Aμ)⁻¹
  set B : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt P * T
  have hP : P.PosDef := posDef_nystromPrecond hAhat hRank hμ hσμ
  have hT_symm : Tᵀ = T := by rw [Matrix.transpose_nonsing_inv, cfcSqrt_transpose_eq_self]
  have hSP_symm : (CFC.sqrt P)ᵀ = CFC.sqrt P := cfcSqrt_transpose_eq_self P
  have hT_det : IsUnit (CFC.sqrt Aμ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hAμ.isStrictlyPositive.isUnit_cfcSqrt Aμ)
  have hSP_det : IsUnit (CFC.sqrt P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
  have hAμ_det : IsUnit Aμ.det := (Matrix.isUnit_iff_isUnit_det _).mp hAμ.isUnit
  have hTT : T * T = Aμ⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self Aμ hAμ.posSemidef.nonneg]
  have hTAμT : T * Aμ * T = 1 := by
    calc
      T * Aμ * T = T * (CFC.sqrt Aμ * CFC.sqrt Aμ) * T := by
        rw [CFC.sqrt_mul_sqrt_self Aμ hAμ.posSemidef.nonneg]
      _ = (T * CFC.sqrt Aμ) * (CFC.sqrt Aμ * T) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hT_det, Matrix.mul_nonsing_inv _ hT_det,
          Matrix.mul_one]
  have hBBt : B * Bᵀ = (symmPrecond P Aμ)⁻¹ := by
    have h1 : B * Bᵀ = CFC.sqrt P * Aμ⁻¹ * CFC.sqrt P := by
      dsimp [B]; rw [Matrix.transpose_mul, hT_symm, hSP_symm, Matrix.mul_assoc,
        ← Matrix.mul_assoc T T, hTT, Matrix.mul_assoc]
    rw [h1]; symm; refine Matrix.inv_eq_right_inv ?_
    rw [symmPrecond_eq_inv_sqrt_mul hP.posSemidef Aμ]
    calc
      ((CFC.sqrt P)⁻¹ * Aμ * (CFC.sqrt P)⁻¹) * (CFC.sqrt P * Aμ⁻¹ * CFC.sqrt P)
        = (CFC.sqrt P)⁻¹ * (Aμ * (((CFC.sqrt P)⁻¹ * CFC.sqrt P) * Aμ⁻¹)) * CFC.sqrt P := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hSP_det, Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hAμ_det, Matrix.mul_one, Matrix.nonsing_inv_mul _ hSP_det]
  have hBtB : Bᵀ * B = T * P * T := by
    dsimp [B]; rw [Matrix.transpose_mul, hT_symm, hSP_symm, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt P) (CFC.sqrt P),
      CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, Matrix.mul_assoc]
  have hBtB_symm : (T * P * T).IsSymm := by
    rw [← hBtB, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hBBt_symm : (B * Bᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← hM.maxEigenvalue_inv, maxEigenvalue_congr_eq _ hBBt_symm hBBt.symm,
    Matrix.maxEigenvalue_mul_transpose_self_eq B hBBt_symm (hBtB.symm ▸ hBtB_symm),
    maxEigenvalue_congr_eq _ hBtB_symm hBtB]
  set Q := Ahat.rangeProjector
  have hP_split : P = (σ + μ)⁻¹ • (Ahat + μ • Q) + (1 - Q) := by
    dsimp [P, σ, Q]; rw [nystromPrecond_def]
    have hcoeff : (eigValOrZero Ahat l + μ)⁻¹ * μ - 1 =
        -(eigValOrZero Ahat l / (eigValOrZero Ahat l + μ)) := by
      have hne : eigValOrZero Ahat l + μ ≠ 0 := hσμ.ne'; field_simp [hne]; ring
    rw [smul_add, smul_smul, ← add_sub_assoc]
    calc
      (eigValOrZero Ahat l + μ)⁻¹ • Ahat + 1 -
          (eigValOrZero Ahat l / (eigValOrZero Ahat l + μ)) • Ahat.rangeProjector
        = (eigValOrZero Ahat l + μ)⁻¹ • Ahat + 1 +
            ((eigValOrZero Ahat l + μ)⁻¹ * μ - 1) • Ahat.rangeProjector := by
          rw [hcoeff, neg_smul, sub_eq_add_neg]
      _ = _ := by rw [sub_smul, one_smul]; abel
  have hterm1 : (σ + μ)⁻¹ • (T * (Ahat + μ • Q) * T) ≤
      (σ + μ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hc := conj_le_of_le hT_symm (show Ahat + μ • Q ≤ Aμ from by
      dsimp [Aμ]; rw [regMatrix_def]
      exact add_le_add hLe (smul_le_smul_of_le hμ (Matrix.rangeProjector_le_one Ahat)))
    rw [hTAμT] at hc
    exact smul_le_smul_of_le (inv_nonneg.mpr hσμ.le) hc
  have hlamN_pos : 0 < lamN + μ := by
    have hmin := minEigenvalue_regMatrix_eq hn hA μ
    simpa only [minEigenvalue_congr_eq hAμ.isHermitian.isSymm _ rfl, hmin] using
      posDef_minEigenvalue_pos hAμ
  have hterm2 : T * (1 - Q) * T ≤ (lamN + μ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hQ : 1 - Q ≤ (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simpa only [Matrix.complRangeProjector_eq_one_sub] using
        Matrix.complRangeProjector_le_one Ahat
    have hc := conj_le_of_le hT_symm hQ
    rw [Matrix.mul_one, hTT] at hc
    have hlow : (lamN + μ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Aμ := by
      rw [← minEigenvalue_regMatrix_eq hn hA μ]
      exact smul_one_le_of_minEigenvalue hn (isHermitian_regMatrix hA.isHermitian μ).isSymm
    have hinv := (Matrix.PosDef.one.smul hlamN_pos).inv_le_inv hlow
    rw [inv_smul_one hlamN_pos.ne'] at hinv
    exact hc.trans hinv
  have hcomb : (σ + μ)⁻¹ + (lamN + μ)⁻¹ = (σ + lamN + 2 * μ) / ((σ + μ) * (lamN + μ)) := by
    have h1 : σ + μ ≠ 0 := hσμ.ne'
    have h2 : lamN + μ ≠ 0 := hlamN_pos.ne'
    field_simp; ring
  refine maxEigenvalue_le_of_le_smul_one hn hBtB_symm ?_
  rw [← hcomb, add_smul, hP_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact add_le_add hterm1 hterm2

private lemma lower_bound_symmPrecond_nystromPrecond {n l : ℕ} (hn : 0 < n)
    {A Ahat : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hAhat : Ahat.PosSemidef)
    (hLe : Ahat ≤ A) (hRank : Ahat.rank ≤ l) {μ : ℝ} (hμ : 0 ≤ μ)
    (hσμ : 0 < eigValOrZero Ahat l + μ) (hAμ : (regMatrix A μ).PosDef) :
    let σ := eigValOrZero Ahat l
    let lamN := eigValOrZero A n
    max ((σ + μ) / (lamN + μ)) 1 ≤
      (symmPrecond (nystromPrecond Ahat l μ) (regMatrix A μ)).l2CondNumber := by
  intro σ lamN
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set P := nystromPrecond Ahat l μ
  set Aμ := regMatrix A μ
  set S := CFC.sqrt P⁻¹
  have hP : P.PosDef := posDef_nystromPrecond hAhat hRank hμ hσμ
  have hM : (symmPrecond P Aμ).PosDef := posDef_symmPrecond hP hAμ
  have hbounds := inv_sqrt_mul_add_mul_inv_sqrt_bounds hAhat hRank hμ hσμ
  dsimp only at hbounds
  have hmax_ge : σ + μ ≤ hM.isHermitian.isSymm.maxEigenvalue := by
    rw [← hbounds.2.2.2 hn hbounds.1]
    refine Matrix.IsSymm.maxEigenvalue_le_of_le hbounds.1 hM.isHermitian.isSymm ?_
    rw [Matrix.le_iff, symmPrecond_def]
    dsimp [Aμ, P]
    rw [regMatrix_def,
      show A + μ • (1 : Matrix (Fin n) (Fin n) ℝ) = (Ahat + μ • 1) + (A - Ahat) by abel,
      Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left]
    rw [show S * (A - Ahat) * S = S * (A - Ahat) * Sᴴ by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_transpose_eq_self]]
    exact (Matrix.le_iff.mp hLe).mul_mul_conjTranspose_same S
  have hlamN_eq : hAμ.isHermitian.isSymm.minEigenvalue = lamN + μ :=
    (minEigenvalue_congr_eq hAμ.isHermitian.isSymm
      (isHermitian_regMatrix hA.isHermitian μ).isSymm rfl).trans
        (minEigenvalue_regMatrix_eq hn hA μ)
  have hmin_le : hM.isHermitian.isSymm.minEigenvalue ≤ lamN + μ := by
    obtain ⟨v, hv1, heig⟩ := hAμ.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    rw [hlamN_eq] at heig
    set SP := CFC.sqrt P
    set w : Fin n → ℝ := SP *ᵥ v
    have hSP_symm : SPᵀ = SP := cfcSqrt_transpose_eq_self P
    have hSP_det : IsUnit SP.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
    have hww : 1 ≤ dotProduct w w := by
      rw [dotProduct_mulVec_left, hSP_symm, Matrix.mulVec_mulVec,
        CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
      have h1P :=
        (Matrix.le_iff.mp (one_le_nystromPrecond hAhat hRank hμ hσμ)).dotProduct_mulVec_nonneg v
      rwa [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg,
        hv1] at h1P
    have hwMw : dotProduct w (symmPrecond P Aμ *ᵥ w) = lamN + μ := by
      rw [symmPrecond_eq_inv_sqrt_mul hP.posSemidef Aμ, dotProduct_mulVec_left, hSP_symm,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        show SP * (SP⁻¹ * Aμ * SP⁻¹) * SP = (SP * SP⁻¹) * Aμ * (SP⁻¹ * SP) by
          simp only [Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ hSP_det, Matrix.nonsing_inv_mul _ hSP_det, Matrix.one_mul,
        Matrix.mul_one, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hray := hM.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le w
    rw [hwMw] at hray
    nlinarith [posDef_minEigenvalue_pos hM]
  rw [← spectralCond_eq_l2CondNumber hM, Matrix.PosDef.spectralCond_def]
  have hmin_pos : 0 < hM.isHermitian.isSymm.minEigenvalue := posDef_minEigenvalue_pos hM
  refine max_le ?_ ((one_le_div hmin_pos).mpr hM.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue)
  exact (div_le_div_of_nonneg_left hσμ.le hmin_pos hmin_le).trans
    (div_le_div_of_nonneg_right hmax_ge hmin_pos.le)

open scoped Matrix.Norms.L2Operator in
/-- **Deterministic upper bound for Nyström preconditioning (``,
``)**: for any positive semidefinite `A` and rank-`≤ l` Nyström
surrogate `Ahat ≤ A` with `μ > 0`,
`κ₂(P⁻¹/² (A + μ I) P⁻¹/²) ≤ (eigValOrZero Ahat l + μ + ‖A - Ahat‖) / μ`. -/
theorem nystromPrecond_cond_le_div_mu {n l : ℕ}
    {A Ahat : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hAhat : Ahat.PosSemidef)
    (hLe : Ahat ≤ A) (hRank : Ahat.rank ≤ l) {μ : ℝ} (hμ : 0 < μ) :
    (symmPrecond (nystromPrecond Ahat l μ) (regMatrix A μ)).l2CondNumber ≤
      (eigValOrZero Ahat l + μ + ‖A - Ahat‖) / μ := by
  have hσ_nn : 0 ≤ eigValOrZero Ahat l := eigValOrZero_nonneg hAhat l
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hσμ : 0 < eigValOrZero Ahat l + μ := add_pos_of_nonneg_of_pos hσ_nn hμ
    have hP : (nystromPrecond Ahat l μ).PosDef := posDef_nystromPrecond hAhat hRank hμ.le hσμ
    have hAμ : (regMatrix A μ).PosDef := posDef_regMatrix hA hμ
    have hM : (symmPrecond (nystromPrecond Ahat l μ) (regMatrix A μ)).PosDef :=
      posDef_symmPrecond hP hAμ
    have hmax := maxEigenvalue_symmPrecond_nystromPrecond_le hn hAhat hLe hRank hμ.le hσμ hAμ
    dsimp only at hmax
    set S := CFC.sqrt (nystromPrecond Ahat l μ)⁻¹
    have hbounds := inv_sqrt_mul_add_mul_inv_sqrt_bounds hAhat hRank hμ.le hσμ
    dsimp only at hbounds
    have hmin_ge : μ ≤ hM.isHermitian.isSymm.minEigenvalue := by
      refine le_minEigenvalue_of_smul_one_le hn hM.isHermitian.isSymm ?_
      rw [symmPrecond_def, regMatrix_def,
        show A + μ • (1 : Matrix (Fin n) (Fin n) ℝ) = (Ahat + μ • 1) + (A - Ahat) by abel,
        Matrix.mul_add, Matrix.add_mul]
      refine hbounds.2.1.trans ?_
      rw [Matrix.le_iff, add_sub_cancel_left, show S * (A - Ahat) * S = S * (A - Ahat) * Sᴴ by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_transpose_eq_self]]
      exact (Matrix.le_iff.mp hLe).mul_mul_conjTranspose_same S
    rw [← spectralCond_eq_l2CondNumber hM, Matrix.PosDef.spectralCond_def]
    exact (div_le_div_of_nonneg_left hM.posSemidef.maxEigenvalue_nonneg hμ hmin_ge).trans
      (div_le_div_of_nonneg_right hmax hμ.le)
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [Subsingleton.elim (symmPrecond _ _) 0, Matrix.l2CondNumber_zero]
    exact div_nonneg (by linarith [norm_nonneg (A - Ahat)]) hμ.le

open scoped Matrix.Norms.L2Operator in
/-- **Deterministic condition number sandwich (``, ``)**:
for `0 < n`, `μ > 0`, `A.PosSemidef`, `Ahat.PosSemidef`, `Ahat ≤ A`, and `Ahat.rank ≤ l`,
`max ((σ + μ) / (λ_n + μ)) 1 ≤ κ` and
`κ ≤ (σ + μ + ‖A - Ahat‖) * min (1 / μ) ((σ + λ_n + 2 μ) / ((σ + μ) * (λ_n + μ)))`. -/
theorem nystromPrecond_cond_sandwich {n l : ℕ} (hn : 0 < n)
    {A Ahat : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hAhat : Ahat.PosSemidef)
    (hLe : Ahat ≤ A) (hRank : Ahat.rank ≤ l) {μ : ℝ} (hμ : 0 < μ) :
    let σ := eigValOrZero Ahat l
    let lamN := eigValOrZero A n
    let κ := (symmPrecond (nystromPrecond Ahat l μ) (regMatrix A μ)).l2CondNumber
    max ((σ + μ) / (lamN + μ)) 1 ≤ κ ∧
      κ ≤ (σ + μ + ‖A - Ahat‖) * min (1 / μ) ((σ + lamN + 2 * μ) / ((σ + μ) * (lamN + μ))) := by
  intro σ lamN κ
  have hσμ : 0 < σ + μ := add_pos_of_nonneg_of_pos (eigValOrZero_nonneg hAhat l) hμ
  have hAμ : (regMatrix A μ).PosDef := posDef_regMatrix hA hμ
  have hM : (symmPrecond (nystromPrecond Ahat l μ) (regMatrix A μ)).PosDef :=
    posDef_symmPrecond (posDef_nystromPrecond hAhat hRank hμ.le hσμ) hAμ
  refine ⟨lower_bound_symmPrecond_nystromPrecond hn hA hAhat hLe hRank hμ.le hσμ hAμ, ?_⟩
  have hfac_nn : 0 ≤ σ + μ + ‖A - Ahat‖ := by linarith [norm_nonneg (A - Ahat)]
  rw [mul_min_of_nonneg _ _ hfac_nn]
  refine le_min (by rw [mul_one_div]; exact nystromPrecond_cond_le_div_mu hA hAhat hLe hRank hμ) ?_
  have hmax := maxEigenvalue_symmPrecond_nystromPrecond_le hn hAhat hLe hRank hμ.le hσμ hAμ
  have hinv := inv_minEigenvalue_symmPrecond_nystromPrecond_le hn hA hAhat hLe hRank hμ.le hσμ hAμ
  dsimp only [κ] at hmax hinv ⊢
  rw [← spectralCond_eq_l2CondNumber hM, Matrix.PosDef.spectralCond_def, div_eq_mul_inv]
  exact mul_le_mul hmax hinv (inv_nonneg.mpr hM.posSemidef.minEigenvalue_nonneg) hfac_nn

open scoped Matrix.Norms.L2Operator in
/-- **Positive-definite `μ ≥ 0` deterministic condition number sandwich (``,
`Appendix.tex:101-133`)**: when `A` is positive definite, `0 ≤ μ`, and
`0 < eigValOrZero Ahat l + μ`, `max ((σ + μ) / (λ_n + μ)) 1 ≤ κ` and
`κ ≤ (σ + μ + ‖A - Ahat‖) * ((σ + λ_n + 2 μ) / ((σ + μ) * (λ_n + μ)))`. -/
theorem nystromPrecond_cond_sandwich_of_posDef {n l : ℕ} (hn : 0 < n)
    {A Ahat : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hAhat : Ahat.PosSemidef)
    (hLe : Ahat ≤ A) (hRank : Ahat.rank ≤ l) {μ : ℝ} (hμ : 0 ≤ μ)
    (hσμ : 0 < eigValOrZero Ahat l + μ) :
    let σ := eigValOrZero Ahat l
    let lamN := eigValOrZero A n
    let κ := (symmPrecond (nystromPrecond Ahat l μ) (regMatrix A μ)).l2CondNumber
    max ((σ + μ) / (lamN + μ)) 1 ≤ κ ∧
      κ ≤ (σ + μ + ‖A - Ahat‖) * ((σ + lamN + 2 * μ) / ((σ + μ) * (lamN + μ))) := by
  intro σ lamN κ
  have hAμ : (regMatrix A μ).PosDef := posDef_regMatrix_of_posDef hA hμ
  have hM : (symmPrecond (nystromPrecond Ahat l μ) (regMatrix A μ)).PosDef :=
    posDef_symmPrecond (posDef_nystromPrecond hAhat hRank hμ hσμ) hAμ
  refine ⟨lower_bound_symmPrecond_nystromPrecond hn hA.posSemidef hAhat hLe hRank hμ hσμ hAμ, ?_⟩
  have hmax := maxEigenvalue_symmPrecond_nystromPrecond_le hn hAhat hLe hRank hμ hσμ hAμ
  have hinv := inv_minEigenvalue_symmPrecond_nystromPrecond_le hn hA.posSemidef hAhat hLe hRank hμ
    hσμ hAμ
  dsimp only [κ] at hmax hinv ⊢
  rw [← spectralCond_eq_l2CondNumber hM, Matrix.PosDef.spectralCond_def, div_eq_mul_inv]
  exact mul_le_mul hmax hinv (inv_nonneg.mpr hM.posSemidef.minEigenvalue_nonneg)
    (by linarith [norm_nonneg (A - Ahat)])

end DeterministicConditionBounds

/-! ### Section 2: Optimal Low-Rank Preconditioner (``) -/

section OptimalLowRankPreconditioner

/-- The family `𝒫` of symmetric positive definite preconditioners that act as a positive scalar
multiple `β` of the identity on the orthogonal complement of `range(Vl)`. -/
def IsConstOffSubspacePrecond {n l : ℕ} (Vl : Matrix (Fin n) (Fin l) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (M : Matrix (Fin l) (Fin l) ℝ) (β : ℝ),
    M.PosDef ∧ 0 < β ∧ P = Vl * M * Vlᵀ + β • (1 - Vl * Vlᵀ)

/-- The **optimal low-rank preconditioner** `P⋆` (``) built from the top
`l` eigenvectors `Vl` and antitone eigenvalues `d` of `A`, acting as the identity off `range(Vl)`.
-/
noncomputable def optimalLowRankPrecond {n l : ℕ} (Vl : Matrix (Fin n) (Fin l) ℝ)
    (d : Fin n → ℝ) (hln : l < n) (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Vl * Matrix.diagonal (fun i : Fin l ↦ (d ⟨i.1, by omega⟩ + μ) / (d ⟨l, hln⟩ + μ)) * Vlᵀ +
    (1 - Vl * Vlᵀ)

/-- Definitional expansion of `optimalLowRankPrecond`. -/
theorem optimalLowRankPrecond_def {n l : ℕ} (Vl : Matrix (Fin n) (Fin l) ℝ)
    (d : Fin n → ℝ) (hln : l < n) (μ : ℝ) :
    optimalLowRankPrecond Vl d hln μ =
      Vl * Matrix.diagonal (fun i : Fin l ↦ (d ⟨i.1, by omega⟩ + μ) / (d ⟨l, hln⟩ + μ)) * Vlᵀ +
        (1 - Vl * Vlᵀ) := by
  rfl

/-- `optimalLowRankPrecond Vl d hln μ` belongs to `IsConstOffSubspacePrecond Vl` whenever `d` is
antitone and `0 < d ⟨l, hln⟩ + μ`. -/
theorem optimalLowRankPrecond_mem {n l : ℕ} (Vl : Matrix (Fin n) (Fin l) ℝ)
    {d : Fin n → ℝ} (hd : Antitone d) (hln : l < n) {μ : ℝ} (hdl : 0 < d ⟨l, hln⟩ + μ) :
    IsConstOffSubspacePrecond Vl (optimalLowRankPrecond Vl d hln μ) := by
  refine ⟨Matrix.diagonal (fun i : Fin l ↦ (d ⟨i.1, by omega⟩ + μ) / (d ⟨l, hln⟩ + μ)), 1, ?_,
    zero_lt_one, by rw [optimalLowRankPrecond_def, one_smul]⟩
  refine Matrix.posDef_diagonal_iff.mpr fun i ↦ div_pos ?_ hdl
  have hle : (⟨i.1, by omega⟩ : Fin n) ≤ ⟨l, hln⟩ := Fin.mk_le_mk.mpr (by omega)
  linarith [hd hle]

private lemma submatrix_transpose_mul_self {n l : ℕ} (hln : l ≤ n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1) :
    (V.submatrix id (Fin.castLE hln))ᵀ * V.submatrix id (Fin.castLE hln) = 1 := by
  ext i j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Fin.castLE_inj] using
    congrFun (congrFun hV (Fin.castLE hln i)) (Fin.castLE hln j)

private lemma submatrix_mul_diagonal_mul_transpose {n l : ℕ} (hln : l ≤ n)
    (V : Matrix (Fin n) (Fin n) ℝ) (c : Fin l → ℝ) :
    V.submatrix id (Fin.castLE hln) * Matrix.diagonal c * (V.submatrix id (Fin.castLE hln))ᵀ =
      V * Matrix.diagonal (fun k : Fin n ↦ if hk : (k : ℕ) < l then c ⟨k, hk⟩ else 0) * Vᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  symm
  have hcast : ∀ k : Fin n,
      (if hk : (k : ℕ) < l then V i k * c ⟨k, hk⟩ * V j k else 0) =
        V i k * (if hk : (k : ℕ) < l then c ⟨k, hk⟩ else 0) * V j k := fun k ↦ by
    split_ifs <;> ring
  simp_rw [← hcast]; symm
  refine Finset.sum_bij_ne_zero (fun k _ _ ↦ Fin.castLE hln k) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ hab ↦ Fin.castLE_injective hln hab)
    (fun k _ hk_ne ↦ by
      have hlt : (k : ℕ) < l := by by_contra hge; simp [hge] at hk_ne
      exact ⟨⟨k, hlt⟩, Finset.mem_univ _, by simpa [hlt] using hk_ne, Fin.ext rfl⟩)
    (fun k _ _ ↦ by simp only [Fin.val_castLE, Fin.isLt, ↓reduceDIte, Fin.eta])

private lemma block_orthog_mul {n l : ℕ} {Vl : Matrix (Fin n) (Fin l) ℝ} (hVl : Vlᵀ * Vl = 1)
    (A B : Matrix (Fin l) (Fin l) ℝ) (a b : ℝ) :
    (Vl * A * Vlᵀ + a • (1 - Vl * Vlᵀ)) * (Vl * B * Vlᵀ + b • (1 - Vl * Vlᵀ)) =
      Vl * (A * B) * Vlᵀ + (a * b) • (1 - Vl * Vlᵀ) := by
  have hQ : (1 - Vl * Vlᵀ) * (1 - Vl * Vlᵀ) = 1 - Vl * Vlᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      show Vl * Vlᵀ * (Vl * Vlᵀ) = Vl * (Vlᵀ * Vl) * Vlᵀ by simp only [Matrix.mul_assoc],
      hVl, Matrix.mul_one, sub_self, sub_zero]
  have h11 : (Vl * A * Vlᵀ) * (Vl * B * Vlᵀ) = Vl * (A * B) * Vlᵀ := by
    calc (Vl * A * Vlᵀ) * (Vl * B * Vlᵀ) = Vl * (A * (Vlᵀ * Vl) * B) * Vlᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Vl * (A * B) * Vlᵀ := by rw [hVl, Matrix.mul_one]
  have h12 : (Vl * A * Vlᵀ) * (b • (1 - Vl * Vlᵀ)) = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
      show Vl * A * Vlᵀ * (Vl * Vlᵀ) = Vl * A * (Vlᵀ * Vl) * Vlᵀ by simp only [Matrix.mul_assoc],
      hVl, Matrix.mul_one, sub_self, smul_zero]
  have h21 : (a • (1 - Vl * Vlᵀ)) * (Vl * B * Vlᵀ) = 0 := by
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      show Vl * Vlᵀ * (Vl * B * Vlᵀ) = Vl * (Vlᵀ * Vl) * B * Vlᵀ by simp only [Matrix.mul_assoc],
      hVl, Matrix.mul_one, sub_self, smul_zero]
  have h22 : (a • (1 - Vl * Vlᵀ)) * (b • (1 - Vl * Vlᵀ)) = (a * b) • (1 - Vl * Vlᵀ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h11, h12, h21, h22, add_zero, zero_add]

/-- **Exact condition number of the optimal low-rank preconditioner (``)**:
for `A = V * diag(d) * Vᵀ` with `Vᵀ * V = 1`, antitone `d`, `l < n`, and `0 < d ⟨n - 1, _⟩ + μ`,
`κ₂(P⋆⁻¹/² (A + μ I) P⋆⁻¹/²) = (d ⟨l, hln⟩ + μ) / (d ⟨n - 1, _⟩ + μ)`. -/
theorem optimalLowRankPrecond_cond_eq {n l : ℕ} (hln : l < n)
    {A V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hV : Vᵀ * V = 1) (hd : Antitone d) (hA : A = V * Matrix.diagonal d * Vᵀ)
    {μ : ℝ} (hdn : 0 < d ⟨n - 1, by omega⟩ + μ) :
    let Vl := V.submatrix id (Fin.castLE hln.le)
    (symmPrecond (optimalLowRankPrecond Vl d hln μ) (regMatrix A μ)).l2CondNumber =
      (d ⟨l, hln⟩ + μ) / (d ⟨n - 1, by omega⟩ + μ) := by
  intro Vl
  have hn : 0 < n := by omega
  have hVV : V * Vᵀ = 1 := _root_.mul_eq_one_comm.mp hV
  have hdl : 0 < d ⟨l, hln⟩ + μ := by
    have hle : (⟨l, hln⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    linarith [hd hle]
  have hd_pos : ∀ i : Fin n, 0 < d i + μ := fun i ↦ by
    have hle : i ≤ ⟨n - 1, by omega⟩ := Fin.le_def.mpr (show i.1 ≤ n - 1 by omega)
    linarith [hd hle]
  let p : Fin n → ℝ := fun k ↦ if (k : ℕ) < l then (d k + μ) / (d ⟨l, hln⟩ + μ) else 1
  have hp_pos : ∀ k : Fin n, 0 < p k := fun k ↦ by
    dsimp [p]; split_ifs
    · exact div_pos (hd_pos k) hdl
    · exact zero_lt_one
  have hP_eq : optimalLowRankPrecond Vl d hln μ = V * Matrix.diagonal p * Vᵀ := by
    rw [optimalLowRankPrecond_def]
    have h1 := submatrix_mul_diagonal_mul_transpose hln.le V
      (fun i : Fin l ↦ (d ⟨i.1, by omega⟩ + μ) / (d ⟨l, hln⟩ + μ))
    have h2 : Vl * Vlᵀ = V * Matrix.diagonal (fun k : Fin n ↦
        if (k : ℕ) < l then (1 : ℝ) else 0) * Vᵀ := by
      simpa only [Matrix.diagonal_one, Matrix.mul_one, dite_eq_ite] using
        submatrix_mul_diagonal_mul_transpose hln.le V (fun _ : Fin l ↦ (1 : ℝ))
    have hI : (1 : Matrix (Fin n) (Fin n) ℝ) = V * Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) *
        Vᵀ := by rw [Matrix.diagonal_one, Matrix.mul_one, hVV]
    rw [h1, h2, hI, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.add_mul, ← Matrix.mul_add,
      Matrix.diagonal_sub, Matrix.diagonal_add]
    congr 3; ext k; dsimp [p]; split_ifs <;> ring
  have hAμ_eq : regMatrix A μ = V * Matrix.diagonal (fun k ↦ d k + μ) * Vᵀ := by
    rw [regMatrix_def, hA, smul_one_eq_orthogonal_diagonal hVV μ, ← Matrix.add_mul,
      ← Matrix.mul_add, Matrix.diagonal_add]
  have hS : CFC.sqrt (optimalLowRankPrecond Vl d hln μ)⁻¹ =
      V * Matrix.diagonal (fun k ↦ Real.sqrt (p k)⁻¹) * Vᵀ := by
    rw [hP_eq, inv_orthogonal_mul_diagonal' hV fun k ↦ (hp_pos k).ne']
    exact cfcSqrt_orthogonal_mul_diagonal' hV fun k ↦ inv_nonneg.mpr (hp_pos k).le
  let q : Fin n → ℝ := fun k ↦ if (k : ℕ) < l then d ⟨l, hln⟩ + μ else d k + μ
  have hM_eq : symmPrecond (optimalLowRankPrecond Vl d hln μ) (regMatrix A μ) =
      V * Matrix.diagonal q * Vᵀ := by
    rw [symmPrecond_def, hS, hAμ_eq]
    calc
      (V * Matrix.diagonal (fun k ↦ Real.sqrt (p k)⁻¹) * Vᵀ) *
          (V * Matrix.diagonal (fun k ↦ d k + μ) * Vᵀ) *
          (V * Matrix.diagonal (fun k ↦ Real.sqrt (p k)⁻¹) * Vᵀ)
        = V * (Matrix.diagonal (fun k ↦ Real.sqrt (p k)⁻¹) * (Vᵀ * V) *
            Matrix.diagonal (fun k ↦ d k + μ) * (Vᵀ * V) *
            Matrix.diagonal (fun k ↦ Real.sqrt (p k)⁻¹)) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal q * Vᵀ := by
          simp only [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 3; ext k
          rw [mul_right_comm, Real.mul_self_sqrt (inv_nonneg.mpr (hp_pos k).le)]
          dsimp [p, q]; split_ifs
          · have hdk : d k + μ ≠ 0 := (hd_pos k).ne'; field_simp [hdk, hdl.ne']
          · simp
  have hM_pd : (symmPrecond (optimalLowRankPrecond Vl d hln μ) (regMatrix A μ)).PosDef := by
    rw [hM_eq]; exact posDef_orthogonal_mul_diagonal' hV fun k ↦ by
      dsimp [q]; split_ifs; exacts [hdl, hd_pos k]
  have hM_symm : (V * Matrix.diagonal q * Vᵀ).IsSymm := hM_eq ▸ hM_pd.isHermitian.isSymm
  have hmax : hM_pd.isHermitian.isSymm.maxEigenvalue = d ⟨l, hln⟩ + μ := by
    rw [maxEigenvalue_congr_eq hM_pd.isHermitian.isSymm hM_symm hM_eq]
    refine maxEigenvalue_orthogonal_mul_diagonal' hn hV hM_symm (fun k ↦ ?_) ⟨⟨l, hln⟩, by simp [q]⟩
    dsimp [q]; split_ifs with hk
    · exact le_rfl
    · have hle : (⟨l, hln⟩ : Fin n) ≤ k := Fin.le_def.mpr (show l ≤ k.1 by omega)
      linarith [hd hle]
  have hmin : hM_pd.isHermitian.isSymm.minEigenvalue = d ⟨n - 1, by omega⟩ + μ := by
    rw [minEigenvalue_congr_eq hM_pd.isHermitian.isSymm hM_symm hM_eq]
    refine minEigenvalue_orthogonal_mul_diagonal' hn hV hM_symm (fun k ↦ ?_)
      ⟨⟨n - 1, by omega⟩, by simp [q, show ¬ (n - 1 < l) by omega]⟩
    dsimp [q]; split_ifs
    · have hle : (⟨l, hln⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      linarith [hd hle]
    · have hle : k ≤ ⟨n - 1, by omega⟩ := Fin.le_def.mpr (show k.1 ≤ n - 1 by omega)
      linarith [hd hle]
  rw [← spectralCond_eq_l2CondNumber hM_pd, Matrix.PosDef.spectralCond_def, hmax, hmin]

/-- **Optimality of the low-rank preconditioner (``)**: for every
preconditioner `P` in `IsConstOffSubspacePrecond Vl`,
`(d ⟨l, hln⟩ + μ) / (d ⟨n - 1, _⟩ + μ) ≤ κ₂(P⁻¹/² (A + μ I) P⁻¹/²)`. -/
theorem optimalLowRankPrecond_cond_le {n l : ℕ} (hln : l < n)
    {A V P : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hV : Vᵀ * V = 1) (hd : Antitone d) (hA : A = V * Matrix.diagonal d * Vᵀ)
    {μ : ℝ} (hdn : 0 < d ⟨n - 1, by omega⟩ + μ)
    (hP : IsConstOffSubspacePrecond (V.submatrix id (Fin.castLE hln.le)) P) :
    (d ⟨l, hln⟩ + μ) / (d ⟨n - 1, by omega⟩ + μ) ≤
      (symmPrecond P (regMatrix A μ)).l2CondNumber := by
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set Vl : Matrix (Fin n) (Fin l) ℝ := V.submatrix id (Fin.castLE hln.le)
  rcases hP with ⟨M, β, hM, hβ, rfl⟩
  have hVl : Vlᵀ * Vl = 1 := submatrix_transpose_mul_self hln.le hV
  have hQ_symm : (1 - Vl * Vlᵀ)ᵀ = 1 - Vl * Vlᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hQ_idem : (1 - Vl * Vlᵀ) * (1 - Vl * Vlᵀ) = 1 - Vl * Vlᵀ := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul, one_mul, one_smul, zero_add] using
      block_orthog_mul hVl 0 0 1 1
  have hQ_psd : (1 - Vl * Vlᵀ).PosSemidef := by
    rw [show 1 - Vl * Vlᵀ = (1 - Vl * Vlᵀ)ᴴ * (1 - Vl * Vlᵀ) by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQ_symm, hQ_idem]]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hP_pd : (Vl * M * Vlᵀ + β • (1 - Vl * Vlᵀ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
        Matrix.transpose_smul, hQ_symm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose,
        show Mᵀ = M by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hM.isHermitian.eq, Matrix.mul_assoc]
    · rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show dotProduct x (Vl *ᵥ (M *ᵥ (Vlᵀ *ᵥ x))) = dotProduct (Vlᵀ *ᵥ x) (M *ᵥ (Vlᵀ *ᵥ x)) by
          rw [dotProduct_comm, dotProduct_mulVec_left, dotProduct_comm],
        show dotProduct x ((1 - Vl * Vlᵀ) *ᵥ x) =
            dotProduct ((1 - Vl * Vlᵀ) *ᵥ x) ((1 - Vl * Vlᵀ) *ᵥ x) by
          rw [dotProduct_mulVec_left, hQ_symm, Matrix.mulVec_mulVec, hQ_idem]]
      by_cases hVx : Vlᵀ *ᵥ x = 0
      · have hQx : (1 - Vl * Vlᵀ) *ᵥ x = x := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hVx, Matrix.mulVec_zero,
            sub_zero]
        rw [hVx, hQx, Matrix.mulVec_zero, dotProduct_zero, zero_add]
        have hxx : 0 < dotProduct x x := by
          obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
          exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
            ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
        exact mul_pos hβ hxx
      · have h1 : 0 < dotProduct (Vlᵀ *ᵥ x) (M *ᵥ (Vlᵀ *ᵥ x)) := by
          simpa only [star_trivial] using hM.dotProduct_mulVec_pos hVx
        have h2 : 0 ≤ dotProduct ((1 - Vl * Vlᵀ) *ᵥ x) ((1 - Vl * Vlᵀ) *ᵥ x) := by
          simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        nlinarith
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hPinv : (Vl * M * Vlᵀ + β • (1 - Vl * Vlᵀ))⁻¹ =
      Vl * M⁻¹ * Vlᵀ + β⁻¹ • (1 - Vl * Vlᵀ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [block_orthog_mul hVl M M⁻¹ β β⁻¹, Matrix.mul_nonsing_inv M hM_det, mul_inv_cancel₀ hβ.ne',
      Matrix.mul_one, one_smul, add_sub_cancel]
  set SPinv : Matrix (Fin n) (Fin n) ℝ :=
    Vl * CFC.sqrt M⁻¹ * Vlᵀ + (Real.sqrt β⁻¹) • (1 - Vl * Vlᵀ)
  have hS_eq : CFC.sqrt (Vl * M * Vlᵀ + β • (1 - Vl * Vlᵀ))⁻¹ = SPinv := by
    rw [hPinv]
    refine CFC.sqrt_unique ?_ ?_
    · rw [block_orthog_mul hVl, CFC.sqrt_mul_sqrt_self M⁻¹ hM.inv.posSemidef.nonneg,
        Real.mul_self_sqrt (inv_nonneg.mpr hβ.le)]
    · have h1 : (Vl * CFC.sqrt M⁻¹ * Vlᵀ).PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M⁻¹)).mul_mul_conjTranspose_same Vl
      exact (h1.add (hQ_psd.smul (Real.sqrt_nonneg _))).nonneg
  have hAμ_eq : regMatrix A μ = V * Matrix.diagonal (fun k ↦ d k + μ) * Vᵀ := by
    rw [regMatrix_def, hA, smul_one_eq_orthogonal_diagonal (_root_.mul_eq_one_comm.mp hV) μ,
      ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  have hAμ_pd : (regMatrix A μ).PosDef := by
    rw [hAμ_eq]
    exact posDef_orthogonal_mul_diagonal' hV fun k ↦ by
      have hle : k ≤ ⟨n - 1, by omega⟩ := Fin.le_def.mpr (show k.1 ≤ n - 1 by omega)
      linarith [hd hle]
  have hSym_pd : (symmPrecond (Vl * M * Vlᵀ + β • (1 - Vl * Vlᵀ)) (regMatrix A μ)).PosDef :=
    posDef_symmPrecond hP_pd hAμ_pd
  have heig_tail : ∀ k : Fin n, l ≤ (k : ℕ) →
      (symmPrecond (Vl * M * Vlᵀ + β • (1 - Vl * Vlᵀ)) (regMatrix A μ)) *ᵥ
        (V *ᵥ Pi.single k (1 : ℝ)) =
      ((d k + μ) / β) • (V *ᵥ Pi.single k (1 : ℝ)) := fun k hk ↦ by
    set v : Fin n → ℝ := V *ᵥ Pi.single k (1 : ℝ)
    have hVlv : Vlᵀ *ᵥ v = 0 := by
      ext i
      rw [Matrix.mulVec_mulVec]
      change ((Vlᵀ * V) *ᵥ Pi.single k (1 : ℝ)) i = 0
      simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
        MulOpposite.op_one, one_smul]
      have hne : Fin.castLE hln.le i ≠ k := fun heq ↦ by
        have hv := congrArg Fin.val heq; simp only [Fin.val_castLE] at hv; omega
      simpa only [Vl, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply, hne, ↓reduceIte] using congrFun (congrFun hV (Fin.castLE hln.le i)) k
    have hSv : SPinv *ᵥ v = Real.sqrt β⁻¹ • v := by
      dsimp [SPinv]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hVlv, Matrix.mulVec_zero, zero_add,
        Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hVlv,
        Matrix.mulVec_zero, sub_zero]
    rw [symmPrecond_def, hS_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSv,
      Matrix.mulVec_smul, hAμ_eq, mulVec_orthogonal_mul_diagonal_single hV (fun j ↦ d j + μ) k,
      smul_smul, Matrix.mulVec_smul, hSv, smul_smul]
    congr 1
    rw [mul_right_comm, Real.mul_self_sqrt (inv_nonneg.mpr hβ.le), mul_comm, ← div_eq_mul_inv]
  have hmax_ge : (d ⟨l, hln⟩ + μ) / β ≤ hSym_pd.isHermitian.isSymm.maxEigenvalue :=
    (hSym_pd.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (orthogonal_single_ne_zero hV ⟨l, hln⟩) (heig_tail ⟨l, hln⟩ le_rfl)).2
  have hmin_le : hSym_pd.isHermitian.isSymm.minEigenvalue ≤ (d ⟨n - 1, by omega⟩ + μ) / β :=
    (hSym_pd.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (orthogonal_single_ne_zero hV ⟨n - 1, by omega⟩)
      (heig_tail ⟨n - 1, by omega⟩ (show l ≤ n - 1 by omega))).1
  have hmin_pos : 0 < hSym_pd.isHermitian.isSymm.minEigenvalue := posDef_minEigenvalue_pos hSym_pd
  have hdl_pos : 0 < d ⟨l, hln⟩ + μ := by
    have hle : (⟨l, hln⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    linarith [hd hle]
  rw [← spectralCond_eq_l2CondNumber hSym_pd, Matrix.PosDef.spectralCond_def]
  calc
    (d ⟨l, hln⟩ + μ) / (d ⟨n - 1, by omega⟩ + μ)
      = ((d ⟨l, hln⟩ + μ) / β) / ((d ⟨n - 1, by omega⟩ + μ) / β) :=
        (div_div_div_cancel_right₀ hβ.ne' _ _).symm
    _ ≤ ((d ⟨l, hln⟩ + μ) / β) / hSym_pd.isHermitian.isSymm.minEigenvalue :=
        div_le_div_of_nonneg_left (div_nonneg hdl_pos.le hβ.le) hmin_pos hmin_le
    _ ≤ hSym_pd.isHermitian.isSymm.maxEigenvalue / hSym_pd.isHermitian.isSymm.minEigenvalue :=
        div_le_div_of_nonneg_right hmax_ge hmin_pos.le

end OptimalLowRankPreconditioner

/-! ### Section 3: PCG Convergence Corollaries and `M`-Norm Counterexample -/

section PCGConvergence

/-- **Chebyshev PCG convergence from a condition-number bound**: if `Aμ` and `P` are positive
definite and `κ₂(P⁻¹/² Aμ P⁻¹/²) ≤ C` (`1 ≤ C`), then starting from `x₀ = 0` the `t`-th PCG
iterate satisfies `‖x_t - x★‖_{Aμ} ≤ 2 * ((√C - 1) / (√C + 1)) ^ t * ‖x★‖_{Aμ}`. -/
theorem pcg_convergence_of_cond_le {n : ℕ}
    {Aμ P : Matrix (Fin n) (Fin n) ℝ} (hAμ : Aμ.PosDef) (hP : P.PosDef)
    {C : ℝ} (hC : 1 ≤ C) (hκ : (symmPrecond P Aμ).l2CondNumber ≤ C)
    (b : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let xStar := Aμ⁻¹.toEuclideanLin b
    let q := (Real.sqrt C - 1) / (Real.sqrt C + 1)
    Aμ.energyNorm (Aμ.pcgIterate P⁻¹ b 0 t - xStar) ≤ 2 * q ^ t * Aμ.energyNorm xStar := by
  intro xStar q
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hM : (symmPrecond P Aμ).PosDef := posDef_symmPrecond hP hAμ
    set μ₀ := hM.isHermitian.isSymm.minEigenvalue
    set L₀ := hM.isHermitian.isSymm.maxEigenvalue
    have hμ₀ : 0 < μ₀ := posDef_minEigenvalue_pos hM
    have hμ₀L₀ : μ₀ ≤ L₀ := hM.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
    have hPinv_inv : (P⁻¹)⁻¹ = P :=
      Matrix.inv_eq_right_inv
        (Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit))
    have hSP_symm : (CFC.sqrt P)ᵀ = CFC.sqrt P := cfcSqrt_transpose_eq_self P
    have hSP_det : IsUnit (CFC.sqrt P).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
    have hray : ∀ w : EuclideanSpace ℝ (Fin n),
        μ₀ * RCLike.re ⟪w, (P⁻¹)⁻¹.toEuclideanLin w⟫_ℝ ≤ RCLike.re ⟪w, Aμ.toEuclideanLin w⟫_ℝ ∧
        RCLike.re ⟪w, Aμ.toEuclideanLin w⟫_ℝ ≤ L₀ * RCLike.re ⟪w, (P⁻¹)⁻¹.toEuclideanLin w⟫_ℝ := by
      intro w
      rw [hPinv_inv]
      have hinner (Q : Matrix (Fin n) (Fin n) ℝ) :
          RCLike.re ⟪w, Q.toEuclideanLin w⟫_ℝ = dotProduct w.ofLp (Q *ᵥ w.ofLp) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, dotProduct_comm]
      rw [hinner P, hinner Aμ]
      set u : Fin n → ℝ := (CFC.sqrt P) *ᵥ w.ofLp
      have huu : dotProduct u u = dotProduct w.ofLp (P *ᵥ w.ofLp) := by
        rw [dotProduct_mulVec_left, hSP_symm, Matrix.mulVec_mulVec,
          CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
      have huMu : dotProduct u (symmPrecond P Aμ *ᵥ u) = dotProduct w.ofLp (Aμ *ᵥ w.ofLp) := by
        rw [symmPrecond_eq_inv_sqrt_mul hP.posSemidef Aμ, dotProduct_mulVec_left, hSP_symm,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          show CFC.sqrt P * ((CFC.sqrt P)⁻¹ * Aμ * (CFC.sqrt P)⁻¹) * CFC.sqrt P =
              (CFC.sqrt P * (CFC.sqrt P)⁻¹) * Aμ * ((CFC.sqrt P)⁻¹ * CFC.sqrt P) by
            simp only [Matrix.mul_assoc],
          Matrix.mul_nonsing_inv _ hSP_det, Matrix.nonsing_inv_mul _ hSP_det, Matrix.one_mul,
          Matrix.mul_one]
      rw [← huu, ← huMu]
      exact ⟨hM.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le u,
        hM.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul u⟩
    have hcheb := Matrix.energyNorm_pcgIterate_sub_le_chebyshev hAμ hP.inv hμ₀ hμ₀L₀ hray b 0 t
    dsimp only at hcheb
    rw [zero_sub, Matrix.energyNorm_neg] at hcheb
    have hκ₀_eq : L₀ / μ₀ = (symmPrecond P Aμ).l2CondNumber := by
      rw [← spectralCond_eq_l2CondNumber hM, Matrix.PosDef.spectralCond_def]
    have hsq0 : 1 ≤ Real.sqrt (L₀ / μ₀) := by
      rw [Real.le_sqrt zero_le_one (div_nonneg (hμ₀.le.trans hμ₀L₀) hμ₀.le), one_pow]
      exact (one_le_div hμ₀).mpr hμ₀L₀
    have hsqC : 1 ≤ Real.sqrt C := by
      rw [Real.le_sqrt zero_le_one (by linarith), one_pow]; exact hC
    have hsq_le : Real.sqrt (L₀ / μ₀) ≤ Real.sqrt C := Real.sqrt_le_sqrt (hκ₀_eq ▸ hκ)
    have hq_le : (Real.sqrt (L₀ / μ₀) - 1) / (Real.sqrt (L₀ / μ₀) + 1) ≤ q := by
      dsimp [q]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hpow := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hq_le t
    exact hcheb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow zero_le_two) (Aμ.energyNorm_nonneg xStar))
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [Subsingleton.elim (Aμ.pcgIterate P⁻¹ b 0 t - xStar) 0, Subsingleton.elim xStar 0,
      Matrix.energyNorm_zero_right, mul_zero]

private lemma energyNorm_inv_pos_of_ne_zero {n : ℕ} {Aμ : Matrix (Fin n) (Fin n) ℝ}
    (hAμ : Aμ.PosDef) {b : EuclideanSpace ℝ (Fin n)} (hb : b ≠ 0) :
    0 < Aμ.energyNorm (Aμ⁻¹.toEuclideanLin b) := by
  have hne : Aμ⁻¹.toEuclideanLin b ≠ 0 := fun h0 ↦ hb <| by
    have hdet : IsUnit Aμ.det := (Matrix.isUnit_iff_isUnit_det Aμ).mp hAμ.isUnit
    have h1 : Aμ.toEuclideanLin (Aμ⁻¹.toEuclideanLin b) = b := by
      simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_nonsing_inv Aμ hdet, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [h0, map_zero] at h1; exact h1.symm
  exact lt_of_le_of_ne (Aμ.energyNorm_nonneg _)
    (Ne.symm (mt (Matrix.energyNorm_eq_zero_iff hAμ).mp hne))

private lemma q56_lt_77_div_100 :
    (Real.sqrt 56 - 1) / (Real.sqrt 56 + 1) < (77 / 100 : ℝ) := by
  have hs_pos : 0 < Real.sqrt 56 := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt : Real.sqrt 56 < 177 / 23 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [div_lt_iff₀ (by linarith)]; linarith

private lemma q56_lt_exp_neg_five_div_nineteen :
    (Real.sqrt 56 - 1) / (Real.sqrt 56 + 1) < Real.exp (-(5 / 19 : ℝ)) := by
  have hs_gt : (187 / 25 : ℝ) < Real.sqrt 56 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hexp_le : Real.exp (5 / 19 : ℝ) ≤
      (∑ m ∈ Finset.range 4, (5 / 19 : ℝ) ^ m / m.factorial) +
        (5 / 19 : ℝ) ^ 4 * (4 + 1) / (Nat.factorial 4 * 4) := by
    simpa using Real.exp_bound' (x := (5 / 19 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
  have hexp_lt : Real.exp (5 / 19 : ℝ) < (Real.sqrt 56 + 1) / (Real.sqrt 56 - 1) := by
    have h1 : (∑ m ∈ Finset.range 4, (5 / 19 : ℝ) ^ m / m.factorial) +
        (5 / 19 : ℝ) ^ 4 * (4 + 1) / (Nat.factorial 4 * 4) < 1799 / 1375 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h2 : (1799 / 1375 : ℝ) < (Real.sqrt 56 + 1) / (Real.sqrt 56 - 1) := by
      have hsq : Real.sqrt 56 * Real.sqrt 56 = 56 := Real.mul_self_sqrt (by norm_num)
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    exact hexp_le.trans_lt (h1.trans h2)
  rw [Real.exp_neg, lt_inv_comm₀ (div_pos (by linarith) (by linarith)) (Real.exp_pos _), inv_div]
  exact hexp_lt

/-- **Nyström PCG convergence under `κ ≤ 56` (``, repaired in the
`Aμ`-energy norm)**: if `κ₂(P⁻¹/² Aμ P⁻¹/²) ≤ 56` and `b ≠ 0`, then for all `t : ℕ`,
`‖x_t - x★‖_{Aμ} / ‖x★‖_{Aμ} < 2 * (77 / 100) ^ t`, and for any `ε > 0` and
`t ≥ ⌈(38 / 10) * log(2 / ε)⌉₊`, `‖x_t - x★‖_{Aμ} / ‖x★‖_{Aμ} < ε`. -/
theorem nystromPCG_convergence_of_cond_le_56 {n : ℕ}
    {Aμ P : Matrix (Fin n) (Fin n) ℝ} (hAμ : Aμ.PosDef) (hP : P.PosDef)
    (hκ : (symmPrecond P Aμ).l2CondNumber ≤ 56) {b : EuclideanSpace ℝ (Fin n)} (hb : b ≠ 0) :
    let xStar := Aμ⁻¹.toEuclideanLin b
    (∀ t : ℕ,
      Aμ.energyNorm (Aμ.pcgIterate P⁻¹ b 0 t - xStar) / Aμ.energyNorm xStar <
        2 * (77 / 100 : ℝ) ^ t) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ {t : ℕ},
      ⌈(38 / 10 : ℝ) * Real.log (2 / ε)⌉₊ ≤ t →
      Aμ.energyNorm (Aμ.pcgIterate P⁻¹ b 0 t - xStar) / Aμ.energyNorm xStar < ε) := by
  intro xStar
  have hxStar_pos : 0 < Aμ.energyNorm xStar := energyNorm_inv_pos_of_ne_zero hAμ hb
  set q56 : ℝ := (Real.sqrt 56 - 1) / (Real.sqrt 56 + 1)
  have hs_gt : 1 < Real.sqrt 56 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hq56_nn : 0 ≤ q56 := div_nonneg (by linarith) (by linarith)
  have hbase : ∀ t : ℕ,
      Aμ.energyNorm (Aμ.pcgIterate P⁻¹ b 0 t - xStar) / Aμ.energyNorm xStar ≤ 2 * q56 ^ t :=
    fun t ↦ (div_le_iff₀ hxStar_pos).mpr (pcg_convergence_of_cond_le hAμ hP (by norm_num) hκ b t)
  have ht0 : Aμ.energyNorm (Aμ.pcgIterate P⁻¹ b 0 0 - xStar) / Aμ.energyNorm xStar = 1 := by
    rw [Matrix.pcgIterate_zero hP.inv, zero_sub, Matrix.energyNorm_neg, div_self hxStar_pos.ne']
  constructor
  · intro t
    rcases eq_or_ne t 0 with rfl | ht_ne
    · rw [ht0, pow_zero, mul_one]; norm_num
    · exact (hbase t).trans_lt (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ q56_lt_77_div_100 hq56_nn ht_ne) zero_lt_two)
  · intro ε hε t ht
    rcases eq_or_ne t 0 with rfl | ht_ne
    · rw [ht0]
      have hnonpos : (38 / 10 : ℝ) * Real.log (2 / ε) ≤ 0 :=
        Nat.ceil_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
      have hdiv : 2 / ε ≤ 1 := (Real.log_nonpos_iff (div_pos zero_lt_two hε).le).mp (by nlinarith)
      linarith [(div_le_one hε).mp hdiv]
    · have hle_t : (38 / 10 : ℝ) * Real.log (2 / ε) ≤ t :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
      have hexp_le : 2 * (Real.exp (-(5 / 19 : ℝ))) ^ t ≤ ε := by
        rw [← Real.exp_nat_mul]
        have harg : (t : ℝ) * -(5 / 19 : ℝ) ≤ Real.log (ε / 2) := by
          rw [Real.log_div hε.ne' two_ne_zero, ← neg_sub, ← Real.log_div two_ne_zero hε.ne']
          linarith
        linarith [(Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (div_pos hε zero_lt_two))]
      exact ((hbase t).trans_lt (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ q56_lt_exp_neg_five_div_nineteen hq56_nn ht_ne) zero_lt_two)).trans_le
        hexp_le

/-- Companion `⌈3.9 log(2 / ε)⌉` iteration bound (`introduction.tex:116`) following immediately
from `nystromPCG_convergence_of_cond_le_56`. -/
theorem nystromPCG_convergence_of_cond_le_56_intro {n : ℕ}
    {Aμ P : Matrix (Fin n) (Fin n) ℝ} (hAμ : Aμ.PosDef) (hP : P.PosDef)
    (hκ : (symmPrecond P Aμ).l2CondNumber ≤ 56) {b : EuclideanSpace ℝ (Fin n)} (hb : b ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : ⌈(39 / 10 : ℝ) * Real.log (2 / ε)⌉₊ ≤ t) :
    let xStar := Aμ⁻¹.toEuclideanLin b
    Aμ.energyNorm (Aμ.pcgIterate P⁻¹ b 0 t - xStar) / Aμ.energyNorm xStar < ε := by
  have hceil_le : ⌈(38 / 10 : ℝ) * Real.log (2 / ε)⌉₊ ≤ ⌈(39 / 10 : ℝ) * Real.log (2 / ε)⌉₊ := by
    by_cases hlog : 0 ≤ Real.log (2 / ε)
    · exact Nat.ceil_mono (by nlinarith)
    · push Not at hlog; rw [Nat.ceil_eq_zero.mpr (by nlinarith)]; exact Nat.zero_le _
  exact (nystromPCG_convergence_of_cond_le_56 hAμ hP hκ hb).2 hε (hceil_le.trans ht)

/-- **General PCG iteration complexity (`` item 3)**: if
`κ₂(P⁻¹/² Aμ P⁻¹/²) ≤ C` with `1 < C`, `τ₀ = (√C - 1) / (√C + 1)`, and
`t ≥ ⌈log(2 / ε) / log(1 / τ₀)⌉₊`, then `‖x_t - x★‖_{Aμ} ≤ ε * ‖x★‖_{Aμ}`. -/
theorem pcg_convergence_iterations_of_tau0 {n : ℕ}
    {Aμ P : Matrix (Fin n) (Fin n) ℝ} (hAμ : Aμ.PosDef) (hP : P.PosDef)
    {C : ℝ} (hC : 1 < C) (hκ : (symmPrecond P Aμ).l2CondNumber ≤ C)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : ⌈Real.log (2 / ε) /
      Real.log (1 / ((Real.sqrt C - 1) / (Real.sqrt C + 1)))⌉₊ ≤ t)
    (b : EuclideanSpace ℝ (Fin n)) :
    let xStar := Aμ⁻¹.toEuclideanLin b
    Aμ.energyNorm (Aμ.pcgIterate P⁻¹ b 0 t - xStar) ≤ ε * Aμ.energyNorm xStar := by
  intro xStar
  set τ₀ : ℝ := (Real.sqrt C - 1) / (Real.sqrt C + 1)
  have hs_gt : 1 < Real.sqrt C := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hτ₀_pos : 0 < τ₀ := div_pos (by linarith) (by linarith)
  have hlog_pos : 0 < Real.log (1 / τ₀) :=
    Real.log_pos ((one_lt_div hτ₀_pos).mpr ((div_lt_one (by linarith)).mpr (by linarith)))
  rcases eq_or_ne t 0 with rfl | ht_ne
  · rw [Matrix.pcgIterate_zero hP.inv, zero_sub, Matrix.energyNorm_neg]
    have hnonpos : Real.log (2 / ε) / Real.log (1 / τ₀) ≤ 0 :=
      Nat.ceil_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    have hlog : Real.log (2 / ε) ≤ 0 := by
      by_contra hlt; push Not at hlt; linarith [div_pos hlt hlog_pos]
    have h2ε : 2 ≤ ε :=
      (div_le_one hε).mp ((Real.log_nonpos_iff (div_pos zero_lt_two hε).le).mp hlog)
    nlinarith [Aμ.energyNorm_nonneg xStar]
  · have hmul : Real.log (2 / ε) ≤ (t : ℝ) * Real.log (1 / τ₀) :=
      (div_le_iff₀ hlog_pos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
    have harg : (t : ℝ) * Real.log τ₀ ≤ Real.log (ε / 2) := by
      rw [one_div, Real.log_inv] at hmul
      rw [Real.log_div hε.ne' two_ne_zero, ← neg_sub, ← Real.log_div two_ne_zero hε.ne']
      linarith
    have hpow : 2 * τ₀ ^ t ≤ ε := by
      have h1 : τ₀ ^ t ≤ ε / 2 := by
        calc
          τ₀ ^ t = (Real.exp (Real.log τ₀)) ^ t := by rw [Real.exp_log hτ₀_pos]
          _ = Real.exp ((t : ℝ) * Real.log τ₀) := (Real.exp_nat_mul (Real.log τ₀) t).symm
          _ ≤ ε / 2 := (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (div_pos hε zero_lt_two))
      linarith
    exact (pcg_convergence_of_cond_le hAμ hP hC.le hκ b t).trans
      (mul_le_mul_of_nonneg_right hpow (Aμ.energyNorm_nonneg xStar))

/-- **Adaptive Nyström PCG iteration complexity for `τ = 44` (`` Corollary
item 3)**: when `κ₂(P⁻¹/² Aμ P⁻¹/²) ≤ 49` (`1 + 12 * 44 / 11 = 49`), `ε > 0`, and
`t ≥ ⌈(348 / 100) * log(2 / ε)⌉₊`, the PCG iterate satisfies
`‖x_t - x★‖_{Aμ} ≤ ε * ‖x★‖_{Aμ}`. -/
theorem pcg_convergence_iterations_tau_44 {n : ℕ}
    {Aμ P : Matrix (Fin n) (Fin n) ℝ} (hAμ : Aμ.PosDef) (hP : P.PosDef)
    (hκ : (symmPrecond P Aμ).l2CondNumber ≤ 49) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : ⌈(348 / 100 : ℝ) * Real.log (2 / ε)⌉₊ ≤ t) (b : EuclideanSpace ℝ (Fin n)) :
    let xStar := Aμ⁻¹.toEuclideanLin b
    Aμ.energyNorm (Aμ.pcgIterate P⁻¹ b 0 t - xStar) ≤ ε * Aμ.energyNorm xStar := by
  have hτ₀ : (Real.sqrt (49 : ℝ) - 1) / (Real.sqrt (49 : ℝ) + 1) = 3 / 4 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hexp : Real.exp (25 / 87 : ℝ) < 4 / 3 := by
    have hle : Real.exp (25 / 87 : ℝ) ≤
        (∑ m ∈ Finset.range 4, (25 / 87 : ℝ) ^ m / m.factorial) +
          (25 / 87 : ℝ) ^ 4 * (4 + 1) / (Nat.factorial 4 * 4) := by
      simpa using Real.exp_bound' (x := (25 / 87 : ℝ)) (by norm_num) (by norm_num)
        (n := 4) (by norm_num)
    exact hle.trans_lt (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlog_gt : (25 / 87 : ℝ) < Real.log (4 / 3) := by
    rw [← Real.log_exp (25 / 87 : ℝ)]; exact Real.log_lt_log (Real.exp_pos _) hexp
  have hceil_le :
      ⌈Real.log (2 / ε) / Real.log (1 / ((Real.sqrt 49 - 1) / (Real.sqrt 49 + 1)))⌉₊ ≤
        ⌈(348 / 100 : ℝ) * Real.log (2 / ε)⌉₊ := by
    rw [hτ₀, show (1 : ℝ) / (3 / 4) = 4 / 3 by norm_num]
    by_cases hlog : 0 ≤ Real.log (2 / ε)
    · refine Nat.ceil_mono ?_
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by linarith)).mpr (by linarith)).le hlog
    · push Not at hlog
      rw [Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hlog.le (by linarith))]
      exact Nat.zero_le _
  exact pcg_convergence_iterations_of_tau0 hAμ hP (by norm_num) hκ hε (hceil_le.trans ht) b

private lemma pinv_diagonal_real {m : ℕ} (d : Fin m → ℝ) :
    (Matrix.diagonal d).pinv = Matrix.diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹) := by
  symm
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, by rw [Matrix.diagonal_mul_diagonal]; exact Matrix.isHermitian_diagonal _,
    by rw [Matrix.diagonal_mul_diagonal]; exact Matrix.isHermitian_diagonal _⟩ <;>
    (rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i;
      split_ifs with h <;> simp [h])

/-- **Compiling counterexample to the `M`-norm statement of ``**
(`introduction.tex:112-115`, `NystromPCG.tex:189-191`): on `Fin 8` with
`A = diag(99, 0, 0, 0, 0, 0, 0, 15)`, `μ = 1`, `l = 2 * ⌈1.5 d_eff(1)⌉ + 1 = 7`, rank-7 test
matrix `X = [e_0, …, e_6]`, Nyström preconditioner `P = diag(100, 1, …, 1)`, and preconditioned
matrix `M = P⁻¹/² A_1 P⁻¹/² = diag(1, …, 1, 16)` (`κ₂(M) = 16 ≤ 56`), taking
`b = (1000, 0, …, 0, 16)` gives `‖x₁ - x★‖_M / ‖x★‖_M > 2 * (77 / 100) ^ 1`. -/
theorem exists_convergenceCorollary_M_norm_counterexample :
    ∃ (n l : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin l) ℝ)
      (μ : ℝ) (b : EuclideanSpace ℝ (Fin n)),
      A.PosSemidef ∧ 0 < μ ∧ l = 2 * Nat.ceil ((3 / 2 : ℝ) * effDim A μ) + 1 ∧
      let Ahat := nystromApprox A X
      let P := nystromPrecond Ahat l μ
      let Aμ := regMatrix A μ
      let M := symmPrecond P Aμ
      let xStar := Aμ⁻¹.toEuclideanLin b
      let x1 := Aμ.pcgIterate P⁻¹ b 0 1
      M.l2CondNumber ≤ 56 ∧ b ≠ 0 ∧
        2 * (77 / 100 : ℝ) ^ 1 < M.energyNorm (x1 - xStar) / M.energyNorm xStar := by
  let dA : Fin 8 → ℝ := fun i ↦ if i = 0 then 99 else if i = 7 then 15 else 0
  let dAμ : Fin 8 → ℝ := fun i ↦ if i = 0 then 100 else if i = 7 then 16 else 1
  let dAhat : Fin 8 → ℝ := fun i ↦ if i = 0 then 99 else 0
  let dP : Fin 8 → ℝ := fun i ↦ if i = 0 then 100 else 1
  let dS : Fin 8 → ℝ := fun i ↦ if i = 0 then 1 / 10 else 1
  let dM : Fin 8 → ℝ := fun i ↦ if i = 7 then 16 else 1
  let dG : Fin 7 → ℝ := fun i ↦ if i = 0 then 99 else 0
  let A : Matrix (Fin 8) (Fin 8) ℝ := Matrix.diagonal dA
  let X : Matrix (Fin 8) (Fin 7) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let b : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![1000, 0, 0, 0, 0, 0, 0, 16]
  have hA_psd : A.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    dsimp [dA]; split_ifs <;> norm_num
  have hAμ_eq : regMatrix A 1 = Matrix.diagonal dAμ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [regMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        A, Matrix.diagonal_apply_eq, dA, dAμ]; split_ifs <;> norm_num
    · simp [regMatrix_def, A, hij]
  have hAμ_inv : (regMatrix A 1)⁻¹ = Matrix.diagonal (fun i ↦ (dAμ i)⁻¹) := by
    rw [hAμ_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    dsimp [dAμ]; split_ifs <;> norm_num
  have hl_eq : 7 = 2 * Nat.ceil ((3 / 2 : ℝ) * effDim A 1) + 1 := by
    have heff : effDim A 1 = 771 / 400 := by
      rw [effDim_def, hAμ_inv, show A * Matrix.diagonal (fun i ↦ (dAμ i)⁻¹) =
        Matrix.diagonal (fun i ↦ dA i * (dAμ i)⁻¹) from Matrix.diagonal_mul_diagonal _ _,
        Matrix.trace_diagonal, Fin.sum_univ_eight]
      norm_num [dA, dAμ]
    have hceil : ⌈(3 / 2 : ℝ) * effDim A 1⌉₊ = 3 := by
      rw [heff, Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [hceil]
  have hAX : A * X = Matrix.of fun (i : Fin 8) (j : Fin 7) ↦
      if i = 0 ∧ j = 0 then (99 : ℝ) else 0 := by
    ext i j; rw [Matrix.diagonal_mul]
    by_cases hi : i = 0
    · subst hi; by_cases hj : j = 0
      · subst hj; norm_num [X, dA]
      · have hne : (0 : ℕ) ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [X, dA, hj, hne]
    · by_cases h7 : i = 7
      · subst h7; have hne : (7 : ℕ) ≠ j.1 := by omega
        simp [X, dA, hne, hi]
      · simp [dA, hi, h7]
  have hXtAX : Xᵀ * A * X = Matrix.diagonal dG := by
    rw [Matrix.mul_assoc, hAX]; ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 8)]
    · by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi; subst hj; norm_num [X, dG]
      · subst hi; simp [hj, Ne.symm hj]
      · subst hj; have hne : (0 : ℕ) ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
        simp [X, hi, hne]
      · by_cases hij : i = j
        · subst hij; simp [dG, hi]
        · simp [hj, hij]
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hAhat_eq : nystromApprox A X = Matrix.diagonal dAhat := by
    rw [nystromApprox_def, hXtAX, pinv_diagonal_real, hAX]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (0 : Fin 7), Finset.sum_eq_single (0 : Fin 7)]
    · by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi; subst hj; norm_num [dG, dAhat]
      · subst hi; simp [hj, Ne.symm hj]
      · subst hj; simp [hi]
      · by_cases hij : i = j
        · subst hij; simp [dAhat, hi]
        · simp [hi, hij]
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hσ0 : eigValOrZero (nystromApprox A X) 7 = 0 := by
    rw [hAhat_eq]
    have hH : (Matrix.diagonal dAhat).IsHermitian := Matrix.isHermitian_diagonal dAhat
    have hanti : Antitone dAhat := fun i j hij ↦ by
      dsimp [dAhat]; split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 (Fin.le_zero_iff.mp (h1 ▸ hij))
      · norm_num
      · exact le_rfl
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8 := by
      rw [_root_.finrank_euclideanSpace, Fintype.card_fin]
    have hbasis : ∀ i : Fin 8, (Matrix.diagonal dAhat).toEuclideanLin
        (EuclideanSpace.basisFun (Fin 8) ℝ i) = dAhat i • EuclideanSpace.basisFun (Fin 8) ℝ i :=
      fun i ↦ by
        apply WithLp.ofLp_injective 2; ext k
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
          Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        by_cases h : k = i
        · subst h; rfl
        · simp [EuclideanSpace.single, h]
    have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues_eq_of_eigenbasis
      hdim (EuclideanSpace.basisFun (Fin 8) ℝ) hanti hbasis
    have hcast := LinearMap.IsSymmetric.eigenvalues_cast
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) _root_.finrank_euclideanSpace hdim
      (Fintype.card_fin 8) ⟨6, by rw [Fintype.card_fin]; omega⟩
    rw [eigValOrZero_of_isHermitian hH (by omega) (by omega)]
    have hval : hH.eigenvalues₀ ⟨6, by rw [Fintype.card_fin]; omega⟩ = dAhat ⟨6, by omega⟩ := by
      simpa only [Matrix.IsHermitian.eigenvalues₀, Fin.cast_mk] using
        hcast.trans (congrFun heq ⟨6, by omega⟩)
    rw [hval]; norm_num [dAhat]
  have hP_eq : nystromPrecond (nystromApprox A X) 7 1 = Matrix.diagonal dP := by
    rw [nystromPrecond_def, hσ0, hAhat_eq]; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, dAhat, dP, zero_add, zero_div, zero_smul,
        inv_one, one_smul]; split_ifs <;> norm_num
    · simp [hij]
  have hS_eq : CFC.sqrt (nystromPrecond (nystromApprox A X) 7 1)⁻¹ = Matrix.diagonal dS := by
    have hPinv : (nystromPrecond (nystromApprox A X) 7 1)⁻¹ =
        Matrix.diagonal (fun i ↦ (dP i)⁻¹) := by
      rw [hP_eq]; refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
      dsimp [dP]; split_ifs <;> norm_num
    rw [hPinv]
    refine CFC.sqrt_unique ?_ (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      dsimp [dS]; split_ifs <;> norm_num).nonneg
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; dsimp [dS, dP]; split_ifs <;> norm_num
  have hM_eq : symmPrecond (nystromPrecond (nystromApprox A X) 7 1) (regMatrix A 1) =
      Matrix.diagonal dM := by
    rw [symmPrecond_def, hS_eq, hAμ_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num [dS, dAμ, dM]
  have hM_pd : (Matrix.diagonal dM).PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    dsimp [dM]; split_ifs <;> norm_num
  have hκ_le : (symmPrecond (nystromPrecond (nystromApprox A X) 7 1)
      (regMatrix A 1)).l2CondNumber ≤ 56 := by
    rw [hM_eq, ← spectralCond_eq_l2CondNumber hM_pd, Matrix.PosDef.spectralCond_def]
    have hV1 : (1 : Matrix (Fin 8) (Fin 8) ℝ)ᵀ * 1 = 1 := by simp
    have hD1 : (1 : Matrix (Fin 8) (Fin 8) ℝ) * Matrix.diagonal dM * 1ᵀ = Matrix.diagonal dM := by
      simp
    have hSym1 : ((1 : Matrix (Fin 8) (Fin 8) ℝ) * Matrix.diagonal dM * 1ᵀ).IsSymm :=
      hD1.symm ▸ hM_pd.isHermitian.isSymm
    have hmax : hM_pd.isHermitian.isSymm.maxEigenvalue = 16 := by
      rw [maxEigenvalue_congr_eq hM_pd.isHermitian.isSymm hSym1 hD1.symm]
      exact maxEigenvalue_orthogonal_mul_diagonal' (by omega) hV1 hSym1
        (fun i ↦ by dsimp [dM]; split_ifs <;> norm_num) ⟨7, by norm_num [dM]⟩
    have hmin : hM_pd.isHermitian.isSymm.minEigenvalue = 1 := by
      rw [minEigenvalue_congr_eq hM_pd.isHermitian.isSymm hSym1 hD1.symm]
      exact minEigenvalue_orthogonal_mul_diagonal' (by omega) hV1 hSym1
        (fun i ↦ by dsimp [dM]; split_ifs <;> norm_num) ⟨0, by norm_num [dM]⟩
    rw [hmax, hmin]; norm_num
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v.ofLp 0) h0
    norm_num [b] at this
  let xStar_val : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![10, 0, 0, 0, 0, 0, 0, 1]
  have hxStar : (regMatrix A 1)⁻¹.toEuclideanLin b = xStar_val := by
    rw [hAμ_inv]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> norm_num [Matrix.toEuclideanLin, Matrix.mulVec_diagonal, b, dAμ, xStar_val]
  let bTilde : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![100, 0, 0, 0, 0, 0, 0, 16]
  have hbTilde : (Matrix.diagonal dS).toEuclideanLin b = bTilde := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> norm_num [Matrix.toEuclideanLin, Matrix.mulVec_diagonal, b, dS, bTilde]
  let y1 : EuclideanSpace ℝ (Fin 8) := (641 / 881 : ℝ) • bTilde
  have hcg1 : (Matrix.diagonal dM).cgIterate bTilde 0 1 = y1 := by
    have hy1_mem : y1 - 0 ∈
        Module.End.krylovSubspace (Matrix.diagonal dM).toEuclideanLin
          (bTilde - (Matrix.diagonal dM).toEuclideanLin 0) 1 := by
      rw [sub_zero, map_zero, sub_zero]
      exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr
        ⟨Polynomial.C (641 / 881 : ℝ),
          Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (by decide)), by simp [y1]⟩
    have hy1_orth : ∀ w ∈
        Module.End.krylovSubspace (Matrix.diagonal dM).toEuclideanLin
          (bTilde - (Matrix.diagonal dM).toEuclideanLin 0) 1,
        ⟪bTilde - (Matrix.diagonal dM).toEuclideanLin y1, w⟫_ℝ = 0 := by
      intro w hw; rw [map_zero, sub_zero] at hw
      rcases Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hw with ⟨p, hp, rfl⟩
      have hp_deg : p.natDegree = 0 := by
        have hlt := Polynomial.mem_degreeLT.mp hp
        by_cases hp0 : p = 0
        · simp [hp0]
        · rw [Polynomial.degree_eq_natDegree hp0] at hlt
          exact Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hlt)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, inner_smul_right]
      have hdot0 : ⟪bTilde - (Matrix.diagonal dM).toEuclideanLin y1, bTilde⟫_ℝ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have hM_mul : ∀ i : Fin 8,
            ((Matrix.diagonal dM).toEuclideanLin bTilde).ofLp i = dM i * bTilde.ofLp i :=
          fun i ↦ by simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
        simp only [dotProduct, Fin.sum_univ_eight, star_trivial, y1, map_smul, WithLp.ofLp_sub,
          WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM_mul]
        norm_num [bTilde, dM]
      rw [hdot0, mul_zero]
    exact (((Matrix.existsUnique_cgIterate_orthog hM_pd bTilde 0 1).2 y1 hy1_mem).2.mp
      hy1_orth).symm
  let x1_val : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 ![6410 / 881, 0, 0, 0, 0, 0, 0, 10256 / 881]
  have hx1 : (regMatrix A 1).pcgIterate (nystromPrecond (nystromApprox A X) 7 1)⁻¹ b 0 1 =
      x1_val := by
    rw [Matrix.pcgIterate_def, ← symmPrecond_eq_pcgPrecondMatrix, hM_eq, hS_eq, hbTilde, map_zero,
      hcg1]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> norm_num [Matrix.toEuclideanLin, Matrix.mulVec_diagonal, y1, bTilde, dS, x1_val]
  have hM_inner : ∀ v : EuclideanSpace ℝ (Fin 8),
      RCLike.re ⟪v, (Matrix.diagonal dM).toEuclideanLin v⟫_ℝ =
        ∑ i : Fin 8, dM i * (v.ofLp i) ^ 2 := fun v ↦ by
    rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_star : (Matrix.diagonal dM).energyNorm xStar_val = Real.sqrt 116 := by
    rw [Matrix.energyNorm_def, hM_inner, Fin.sum_univ_eight]; norm_num [dM, xStar_val]
  have hnorm_err : (Matrix.diagonal dM).energyNorm (x1_val - xStar_val) =
      Real.sqrt (1412010000 / 776161) := by
    rw [Matrix.energyNorm_def, hM_inner, Fin.sum_univ_eight]; norm_num [dM, x1_val, xStar_val]
  refine ⟨8, 7, A, X, 1, b, hA_psd, zero_lt_one, hl_eq, hκ_le, hb_ne, ?_⟩
  rw [hx1, hxStar, hM_eq, hnorm_err, hnorm_star, ← Real.sqrt_div (by norm_num),
    show 2 * (77 / 100 : ℝ) ^ 1 = Real.sqrt ((154 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]; norm_num]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end PCGConvergence

end Papers.arxiv_2110_02820

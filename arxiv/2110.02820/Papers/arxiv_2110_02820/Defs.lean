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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Deterministic Spectral, Nyström, and Effective-Dimension Foundations

Core deterministic definitions and matrix analysis lemmas for randomized Nyström preconditioning of
real symmetric positive semidefinite matrices `A : Matrix (Fin n) (Fin n) ℝ`: zero-padded sorted
eigenvalues, the Nyström approximation `A⟨X⟩`, the regularized matrix `A_μ = A + μ • 1`, effective
dimension `d_eff(μ)`, and `p`-stable rank `sr_p(A)`.

## Main declarations

- **Sorted eigenvalues padded by zero**: `Papers.arxiv_2110_02820.nthEig`,
  `Papers.arxiv_2110_02820.nthEig_def`, `Papers.arxiv_2110_02820.nthEig_of_lt`,
  `Papers.arxiv_2110_02820.nthEig_of_ge`, `Papers.arxiv_2110_02820.nthEig_zero`,
  `Papers.arxiv_2110_02820.nthEig_congr`, `Papers.arxiv_2110_02820.nthEig_antitone`,
  `Papers.arxiv_2110_02820.nthEig_antitone_of_lt`, `Papers.arxiv_2110_02820.nthEig_nonneg`,
  `Papers.arxiv_2110_02820.sum_nthEig_eq_trace`,
  `Papers.arxiv_2110_02820.nthEig_zero_eq_l2_opNorm`,
  `Papers.arxiv_2110_02820.nthEig_le_of_le`,
  `Papers.arxiv_2110_02820.nthEig_eq_zero_of_rank_le`,
  `Papers.arxiv_2110_02820.rank_le_iff_nthEig_eq_zero`,
  `Papers.arxiv_2110_02820.nthEig_smul`, `Papers.arxiv_2110_02820.nthEig_add_smul_one`,
  `Papers.arxiv_2110_02820.posSemidef_mul_regMatrix_inv`,
  `Papers.arxiv_2110_02820.nthEig_mul_regMatrix_inv`.
- **Nyström approximation**: `Papers.arxiv_2110_02820.nystromApprox`,
  `Papers.arxiv_2110_02820.nystromApprox_def`, `Papers.arxiv_2110_02820.nystromApprox_zero`,
  `Papers.arxiv_2110_02820.nystromApprox_zero_right`,
  `Papers.arxiv_2110_02820.measurable_nystromApprox_uncurry`,
  `Papers.arxiv_2110_02820.measurable_nystromApprox`,
  `Papers.arxiv_2110_02820.nystromApprox_eq_sqrt_rangeProjector_sqrt`,
  `Papers.arxiv_2110_02820.posSemidef_nystromApprox`,
  `Papers.arxiv_2110_02820.rank_nystromApprox_le_card`,
  `Papers.arxiv_2110_02820.rank_nystromApprox_le`,
  `Papers.arxiv_2110_02820.nystromApprox_le_of_range_le`,
  `Papers.arxiv_2110_02820.nystromApprox_eq_of_range_eq`,
  `Papers.arxiv_2110_02820.posSemidef_sub_nystromApprox`,
  `Papers.arxiv_2110_02820.nystromApprox_le`,
  `Papers.arxiv_2110_02820.nthEig_nystromApprox_le`,
  `Papers.arxiv_2110_02820.nystromApprox_eq_self_of_vecMul_injective`,
  `Papers.arxiv_2110_02820.nystromApprox_le_fromCols`,
  `Papers.arxiv_2110_02820.nystromApprox_mul_right_eq_of_vecMul_injective`,
  `Papers.arxiv_2110_02820.nystromApprox_mul_mul_transpose`.
- **Regularized matrix, effective dimension, and `p`-stable rank**:
  `Papers.arxiv_2110_02820.regMatrix`, `Papers.arxiv_2110_02820.regMatrix_def`,
  `Papers.arxiv_2110_02820.regMatrix_zero`, `Papers.arxiv_2110_02820.regMatrix_zero_left`,
  `Papers.arxiv_2110_02820.isHermitian_regMatrix`, `Papers.arxiv_2110_02820.posDef_regMatrix`,
  `Papers.arxiv_2110_02820.posDef_regMatrix_of_posDef`, `Papers.arxiv_2110_02820.effDim`,
  `Papers.arxiv_2110_02820.effDim_def`, `Papers.arxiv_2110_02820.effDim_zero`,
  `Papers.arxiv_2110_02820.effDim_eq_sum_nthEig`, `Papers.arxiv_2110_02820.effDim_nonneg`,
  `Papers.arxiv_2110_02820.effDim_eq_zero_iff`, `Papers.arxiv_2110_02820.effDim_antitone_mu`,
  `Papers.arxiv_2110_02820.antitoneOn_effDim`, `Papers.arxiv_2110_02820.tailStableRank`,
  `Papers.arxiv_2110_02820.tailStableRank_def`,
  `Papers.arxiv_2110_02820.tailStableRank_nonneg`,
  `Papers.arxiv_2110_02820.nthEig_le_of_effDim_le`,
  `Papers.arxiv_2110_02820.effDim_tail_tradeoff`,
  `Papers.arxiv_2110_02820.sum_tailEig_le_effDim_mul`,
  `Papers.arxiv_2110_02820.tailSum_div_le_effDim`.

## Source correspondence

- `introduction.tex`, `NystromApproximation.tex`,
  `NystromPCG.tex`, and `Appendix.tex` (`arXiv:2110.02820`):
  - ``: `nystromApprox`.
  - ``: `posSemidef_nystromApprox`, `rank_nystromApprox_le`,
    `nystromApprox_eq_of_range_eq`, `nystromApprox_le`, `posSemidef_sub_nystromApprox`,
    `nthEig_nystromApprox_le`.
  - ``, ``: `regMatrix`, `effDim`,
    `effDim_eq_sum_nthEig`, `tailStableRank`.
  - ``: `nthEig_le_of_effDim_le`, `tailSum_div_le_effDim`,
    `sum_tailEig_le_effDim_mul`, `effDim_tail_tradeoff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02820

open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Sorted eigenvalues padded by zero -/

section NthEig

/-- The `j`-th largest eigenvalue of a real Hermitian `n × n` matrix (0-indexed), padded by `0`
for `j ≥ n`. -/
noncomputable def nthEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (j : ℕ) :
    ℝ :=
  if hj : j < n then hA.eigenvalues₀ ⟨j, by simpa using hj⟩ else 0

/-- Definitional formula for `nthEig`. -/
theorem nthEig_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (j : ℕ) :
    nthEig hA j = if hj : j < n then hA.eigenvalues₀ ⟨j, by simpa using hj⟩ else 0 := by
  rfl

@[simp]
theorem nthEig_of_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {j : ℕ}
    (hj : j < n) :
    nthEig hA j = hA.eigenvalues₀ ⟨j, by simpa using hj⟩ := by
  simp [nthEig_def, hj]

@[simp]
theorem nthEig_of_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {j : ℕ}
    (hj : n ≤ j) :
    nthEig hA j = 0 := by
  simp [nthEig_def, hj]

/-- Congruence of `nthEig` under matrix equality. -/
theorem nthEig_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : ℕ) :
    nthEig hA j = nthEig hB j := by
  subst h; rfl

@[simp]
theorem nthEig_zero {n : ℕ} (j : ℕ) :
    nthEig (Matrix.isHermitian_zero : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian) j = 0 := by
  by_cases hj : j < n
  · rw [nthEig_of_lt _ hj]
    have hZ := (Matrix.isHermitian_zero : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian)
    simpa only [← hZ.eigenvalues_apply_equivOfCardEq, Pi.zero_apply] using
      congrFun (hZ.eigenvalues_eq_zero_iff.mpr rfl)
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) ⟨j, by simpa using hj⟩)
  · exact nthEig_of_ge _ (not_lt.mp hj)

/-- Every zero-padded sorted eigenvalue of a positive semidefinite matrix is nonnegative. -/
theorem nthEig_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (j : ℕ) :
    0 ≤ nthEig hA.isHermitian j := by
  by_cases hj : j < n
  · rw [nthEig_of_lt _ hj]; exact hA.eigenvalues₀_nonneg _
  · rw [nthEig_of_ge _ (not_lt.mp hj)]

/-- On indices strictly below `n`, `nthEig` is nonincreasing for any real Hermitian matrix. -/
theorem nthEig_antitone_of_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    nthEig hA j ≤ nthEig hA i := by
  rw [nthEig_of_lt _ (hij.trans_lt hj), nthEig_of_lt _ hj]
  exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)

/-- For a positive semidefinite matrix, `nthEig` is nonincreasing across all `ℕ`. -/
theorem nthEig_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    Antitone (nthEig hA.isHermitian) := by
  intro i j hij
  by_cases hj : j < n
  · exact nthEig_antitone_of_lt hA.isHermitian hij hj
  · rw [nthEig_of_ge _ (not_lt.mp hj)]; exact nthEig_nonneg hA i

/-- The sum of the first `n` sorted eigenvalues of a real Hermitian matrix equals its trace. -/
theorem sum_nthEig_eq_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∑ j ∈ Finset.range n, nthEig hA j = A.trace := by
  rw [← Fin.sum_univ_eq_sum_range, hA.trace_eq_sum_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  refine Fintype.sum_equiv (c.trans e) _ _ fun j ↦ ?_
  rw [nthEig_of_lt _ j.isLt]
  exact (hA.eigenvalues_apply_equivOfCardEq (c j)).symm

/-- For a real positive semidefinite matrix, the top sorted eigenvalue `nthEig hA.isHermitian 0`
equals the Euclidean operator norm `‖A.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem nthEig_zero_eq_l2_opNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    nthEig hA.isHermitian 0 = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  change nthEig hA.isHermitian 0 = ‖A‖
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [nthEig_of_lt _ hn, hA.l2_opNorm_eq_eigenvalues₀_zero]
  · have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst h0
    rw [nthEig_of_ge _ le_rfl]
    have hA0 : A = 0 := Subsingleton.elim A 0
    subst hA0
    rw [norm_zero]

/-- Loewner monotonicity of zero-padded sorted eigenvalues: `A ≤ B` implies
`nthEig hA j ≤ nthEig hB j` for all `j : ℕ`. -/
theorem nthEig_le_of_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : A ≤ B) (j : ℕ) :
    nthEig hA j ≤ nthEig hB j := by
  by_cases hj : j < n
  · rw [nthEig_of_lt _ hj, nthEig_of_lt _ hj]
    have hA' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    have hB' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
    have hquad : ∀ x : EuclideanSpace ℝ (Fin n),
        RCLike.re ⟪A.toEuclideanLin x, x⟫_ℝ ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫_ℝ :=
      fun x ↦ by
      have hpos := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg x.ofLp
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hpos
      have hinner (M : Matrix (Fin n) (Fin n) ℝ) :
          RCLike.re ⟪M.toEuclideanLin x, x⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      rw [hinner A, hinner B]; exact hpos
    exact hA'.eigenvalue_mono hB' _root_.finrank_euclideanSpace hquad ⟨j, by simpa using hj⟩
  · rw [nthEig_of_ge _ (not_lt.mp hj), nthEig_of_ge _ (not_lt.mp hj)]

/-- If a positive semidefinite matrix has rank at most `j`, its `j`-th sorted eigenvalue is `0`.
-/
theorem nthEig_eq_zero_of_rank_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {j : ℕ} (hj : A.rank ≤ j) :
    nthEig hA.isHermitian j = 0 := by
  by_cases hjn : j < n
  · rw [nthEig_of_lt _ hjn]; exact hA.eigenvalues₀_eq_zero_of_rank_le hj _ (by simp)
  · exact nthEig_of_ge _ (not_lt.mp hjn)

/-- A positive semidefinite matrix has rank at most `d` if and only if its `d`-th zero-padded
sorted eigenvalue vanishes. -/
theorem rank_le_iff_nthEig_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (d : ℕ) :
    A.rank ≤ d ↔ nthEig hA.isHermitian d = 0 := by
  refine ⟨nthEig_eq_zero_of_rank_le hA, fun hd ↦ ?_⟩
  rw [hA.rank_le_iff_eigenvalues₀_eq_zero d]
  intro i hi
  have hle : nthEig hA.isHermitian i ≤ nthEig hA.isHermitian d := nthEig_antitone hA hi
  rw [hd] at hle
  have h0 : nthEig hA.isHermitian i = 0 := le_antisymm hle (nthEig_nonneg hA i)
  have hin : (i : ℕ) < n := by simpa using i.isLt
  rwa [nthEig_of_lt _ hin] at h0

private lemma isHermitian_cfc_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ) :
    (cfc f A).IsHermitian :=
  IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

private lemma toEuclideanLin_eigenvectorBasis_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    A.toEuclideanLin
        (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k)) =
      hA.eigenvalues₀ k •
        hA.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k) := by
  apply WithLp.ofLp_injective 2
  have heig : hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k) =
      hA.eigenvalues₀ k :=
    hA.eigenvalues_apply_equivOfCardEq k
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul, heig] using
    hA.mulVec_eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k)

private lemma nthEig_cfc_of_monotoneOn_of_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (f : ℝ → ℝ) (hf_mono : MonotoneOn f (Set.Ici 0))
    {j : ℕ} (hj : j < n) :
    nthEig (isHermitian_cfc_real A f) j = f (nthEig hA.isHermitian j) := by
  rw [nthEig_of_lt _ hj, nthEig_of_lt _ hj]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let w := hA.isHermitian.eigenvectorBasis.reindex e.symm
  let μ : Fin (Fintype.card (Fin n)) → ℝ := fun k ↦ f (hA.isHermitian.eigenvalues₀ k)
  have hμ : Antitone μ := fun a b hab ↦
    hf_mono (hA.eigenvalues₀_nonneg b) (hA.eigenvalues₀_nonneg a)
      (hA.isHermitian.eigenvalues₀_antitone hab)
  have hw : ∀ k, (cfc f A).toEuclideanLin (w k) = μ k • w k := fun k ↦ by
    have hw_eq : w k = hA.isHermitian.eigenvectorBasis (e k) := by
      simp [w, OrthonormalBasis.reindex_apply]
    rw [hw_eq]
    exact hA.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul f
      (toEuclideanLin_eigenvectorBasis_apply hA.isHermitian k)
  have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_cfc_real A f)).eigenvalues_eq_of_eigenbasis
    _root_.finrank_euclideanSpace w hμ hw
  exact congrFun heq ⟨j, by simpa using hj⟩

private lemma nthEig_cfc_of_monotoneOn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (f : ℝ → ℝ) (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    (j : ℕ) :
    nthEig (isHermitian_cfc_real A f) j = f (nthEig hA.isHermitian j) := by
  by_cases hj : j < n
  · exact nthEig_cfc_of_monotoneOn_of_lt hA f hf_mono hj
  · rw [nthEig_of_ge _ (not_lt.mp hj), nthEig_of_ge _ (not_lt.mp hj), hf0]

/-- Scaling a positive semidefinite matrix by a nonnegative scalar scales all sorted eigenvalues. -/
theorem nthEig_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) (j : ℕ) :
    nthEig (hA.smul hc).isHermitian j = c * nthEig hA.isHermitian j := by
  have hcfc : c • A = cfc (fun x : ℝ ↦ c * x) A := by
    have h1 : cfc (fun x : ℝ ↦ c * x) A = cfc (fun _ : ℝ ↦ c) A * cfc (fun x : ℝ ↦ x) A :=
      cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _)
    rw [h1, cfc_const c A hA.isHermitian.isSelfAdjoint, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [nthEig_congr hcfc (hA.smul hc).isHermitian (isHermitian_cfc_real A _)]
  exact nthEig_cfc_of_monotoneOn hA (fun x ↦ c * x)
    (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc) (mul_zero c) j

/-- Adding `μ • 1` to a positive semidefinite matrix shifts each in-range eigenvalue by `μ`. -/
theorem nthEig_add_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (μ : ℝ)
    {j : ℕ} (hj : j < n)
    (hAdd : (A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one, hA.isHermitian.eq]) :
    nthEig hAdd j = nthEig hA.isHermitian j + μ := by
  have hcfc : A + μ • (1 : Matrix (Fin n) (Fin n) ℝ) = cfc (fun x : ℝ ↦ x + μ) A := by
    have h1 : cfc (fun x : ℝ ↦ x + μ) A = cfc (fun x : ℝ ↦ x) A + cfc (fun _ : ℝ ↦ μ) A :=
      cfc_add A (fun x : ℝ ↦ x) (fun _ : ℝ ↦ μ) (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _)
    rw [h1, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      cfc_const μ A hA.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [nthEig_congr hcfc hAdd (isHermitian_cfc_real A _)]
  exact nthEig_cfc_of_monotoneOn_of_lt hA (fun x ↦ x + μ) (fun _ _ _ _ hab ↦ by linarith) hj

end NthEig

/-! ### 2. Nyström approximation -/

section NystromApprox

/-- The **Nyström approximation** `A⟨X⟩ = (A * X) * (Xᵀ * A * X)† * (A * X)ᵀ` of a matrix
`A : Matrix (Fin n) (Fin n) ℝ` with respect to test matrix `X : Matrix (Fin n) ι ℝ`. -/
noncomputable def nystromApprox {n : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) ι ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ

/-- Definitional formula for `nystromApprox`. -/
theorem nystromApprox_def {n : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) ι ℝ) :
    nystromApprox A X = (A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ := by
  rfl

@[simp]
theorem nystromApprox_zero {n : ℕ} {ι : Type*} [Fintype ι] (X : Matrix (Fin n) ι ℝ) :
    nystromApprox (0 : Matrix (Fin n) (Fin n) ℝ) X = 0 := by
  rw [nystromApprox_def]; simp

@[simp]
theorem nystromApprox_zero_right {n : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    nystromApprox A (0 : Matrix (Fin n) ι ℝ) = 0 := by
  rw [nystromApprox_def]; simp

/-- Joint Borel measurability of the Nyström approximation map `(A, X) ↦ nystromApprox A X`. -/
@[fun_prop]
theorem measurable_nystromApprox_uncurry {n l : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin l) ℝ ↦
      nystromApprox p.1 p.2) := by
  have hfn :
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin l) ℝ ↦
        nystromApprox p.1 p.2) =
        fun p ↦ (p.1 * p.2) * (p.2ᵀ * p.1 * p.2).pinv * (p.1 * p.2)ᵀ :=
    funext fun p ↦ nystromApprox_def p.1 p.2
  rw [hfn]
  have htr :
      Measurable (Matrix.transpose : Matrix (Fin n) (Fin l) ℝ → Matrix (Fin l) (Fin n) ℝ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hAX : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin l) ℝ ↦
      p.1 * p.2) :=
    TauCeti.measurable_matrix_mul
  have hXt : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin l) ℝ ↦
      p.2ᵀ) :=
    htr.comp measurable_snd
  have hXtA : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin l) ℝ ↦
      p.2ᵀ * p.1) :=
    TauCeti.measurable_matrix_mul.comp (hXt.prodMk measurable_fst)
  have hXtAX : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin l) ℝ ↦
      p.2ᵀ * p.1 * p.2) :=
    TauCeti.measurable_matrix_mul.comp (hXtA.prodMk measurable_snd)
  have hpinv : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin l) ℝ ↦
      (p.2ᵀ * p.1 * p.2).pinv) :=
    Matrix.measurable_pinv.comp hXtAX
  have hleft : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin l) ℝ ↦
      (p.1 * p.2) * (p.2ᵀ * p.1 * p.2).pinv) :=
    TauCeti.measurable_matrix_mul.comp (hAX.prodMk hpinv)
  have hAXt : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin l) ℝ ↦
      (p.1 * p.2)ᵀ) :=
    htr.comp hAX
  exact TauCeti.measurable_matrix_mul.comp (hleft.prodMk hAXt)

/-- Borel measurability of `X ↦ nystromApprox A X` for a fixed matrix `A`. -/
@[fun_prop]
theorem measurable_nystromApprox {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (nystromApprox A : Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  have hpair : Measurable (fun X : Matrix (Fin n) (Fin l) ℝ ↦ (A, X)) :=
    measurable_const.prodMk measurable_id
  change Measurable ((fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin l) ℝ ↦
      nystromApprox p.1 p.2) ∘ fun X ↦ (A, X))
  exact measurable_nystromApprox_uncurry.comp hpair

private lemma pinv_eq_pinv_transpose_mul_self_mul_transpose {n : ℕ} {ι : Type*} [Fintype ι]
    (B : Matrix (Fin n) ι ℝ) :
    B.pinv = (Bᵀ * B).pinv * Bᵀ := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hBB : (Bᵀ * B).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self B
  have hBB_pinv : (Bᵀ * B).pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hBB.eq]
  have hnorm : Bᵀ * (B * ((Bᵀ * B).pinv * Bᵀ) * B) = Bᵀ * B := by
    calc Bᵀ * (B * ((Bᵀ * B).pinv * Bᵀ) * B)
        = (Bᵀ * B) * (Bᵀ * B).pinv * (Bᵀ * B) := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * B := Matrix.mul_pinv_mul_self (Bᵀ * B)
  have hinner : B * ((Bᵀ * B).pinv * Bᵀ) * B = B := by
    let R : Matrix ι ι ℝ := (Bᵀ * B).pinv * (Bᵀ * B)
    let D : Matrix (Fin n) ι ℝ := B - B * R
    have hD_eq : D = B - B * ((Bᵀ * B).pinv * Bᵀ) * B := by
      dsimp [D, R]; simp only [Matrix.mul_assoc]
    have hBD : Bᴴ * D = 0 := by
      rw [hD_eq, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, hnorm, sub_self]
    have hDD : Dᴴ * D = 0 := by
      calc Dᴴ * D
          = (Bᴴ - Rᴴ * Bᴴ) * D := by
              dsimp [D]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
        _ = Bᴴ * D - Rᴴ * (Bᴴ * D) := by rw [Matrix.sub_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hBD, Matrix.mul_zero, sub_self]
    have hD0 : D = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hDD
    rw [hD_eq] at hD0
    exact (sub_eq_zero.mp hD0).symm
  refine ⟨hinner, ?_, ?_, ?_⟩
  · calc ((Bᵀ * B).pinv * Bᵀ) * B * ((Bᵀ * B).pinv * Bᵀ)
        = ((Bᵀ * B).pinv * (Bᵀ * B) * (Bᵀ * B).pinv) * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = (Bᵀ * B).pinv * Bᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · simpa only [Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose B hBB_pinv
  · simpa only [Matrix.mul_assoc] using Matrix.isHermitian_pinv_mul (Bᵀ * B)

private lemma cfcSqrt_transpose_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

private lemma posSemidef_sqrt_mul_mul_sqrt {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    (CFC.sqrt A * M * CFC.sqrt A).PosSemidef := by
  have hS_conj : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_transpose_real]
  simpa only [hS_conj] using hM.mul_mul_conjTranspose_same (CFC.sqrt A)

/-- Orthogonal-projector representation of the Nyström approximation of a positive semidefinite
matrix: `nystromApprox A X = CFC.sqrt A * (CFC.sqrt A * X).rangeProjector * CFC.sqrt A`. -/
theorem nystromApprox_eq_sqrt_rangeProjector_sqrt {n : ℕ} {ι : Type*} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (X : Matrix (Fin n) ι ℝ) :
    nystromApprox A X = CFC.sqrt A * (CFC.sqrt A * X).rangeProjector * CFC.sqrt A := by
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  set B : Matrix (Fin n) ι ℝ := S * X
  have hS_symm : Sᵀ = S := cfcSqrt_transpose_real A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hAX : A * X = S * B := by rw [← hSS, Matrix.mul_assoc]
  have hAXt : (A * X)ᵀ = Bᵀ * S := by rw [hAX, Matrix.transpose_mul, hS_symm]
  have hXtAX : Xᵀ * A * X = Bᵀ * B := by
    calc Xᵀ * A * X = Xᵀ * (S * S) * X := by rw [hSS]
      _ = (Xᵀ * Sᵀ) * (S * X) := by rw [hS_symm]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * B := by rw [← Matrix.transpose_mul]
  rw [nystromApprox_def, hAXt, hAX, hXtAX, Matrix.rangeProjector_def,
    pinv_eq_pinv_transpose_mul_self_mul_transpose B]
  simp only [Matrix.mul_assoc]

/-- Any Nyström approximation of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_nystromApprox {n : ℕ} {ι : Type*} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (X : Matrix (Fin n) ι ℝ) :
    (nystromApprox A X).PosSemidef := by
  rw [nystromApprox_eq_sqrt_rangeProjector_sqrt hA X]
  exact posSemidef_sqrt_mul_mul_sqrt (Matrix.posSemidef_rangeProjector (CFC.sqrt A * X))

/-- The rank of `nystromApprox A X` is at most the number of columns `Fintype.card ι` of `X`. -/
theorem rank_nystromApprox_le_card {n : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) ι ℝ) :
    (nystromApprox A X).rank ≤ Fintype.card ι := by
  rw [nystromApprox_def, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left _ _).trans (A * X).rank_le_card_width

/-- The rank of `nystromApprox A X` for `X : Matrix (Fin n) (Fin l) ℝ` is at most `l`. -/
theorem rank_nystromApprox_le {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin l) ℝ) :
    (nystromApprox A X).rank ≤ l := by
  simpa only [Fintype.card_fin] using rank_nystromApprox_le_card A X

private lemma rangeProjector_mul_eq_self_of_range_le {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B₁ : Matrix (Fin n) ι ℝ} {B₂ : Matrix (Fin n) κ ℝ}
    (hB : LinearMap.range B₁.mulVecLin ≤ LinearMap.range B₂.mulVecLin) :
    B₂.rangeProjector * B₁ = B₁ := by
  classical
  ext i k
  obtain ⟨v, hv⟩ := hB ⟨Pi.single k 1, rfl⟩
  have hv' : B₂ *ᵥ v = B₁ *ᵥ Pi.single k 1 := hv
  have hfix : B₂.rangeProjector *ᵥ (B₁ *ᵥ Pi.single k 1) = B₁ *ᵥ Pi.single k 1 := by
    rw [← hv', Matrix.mulVec_mulVec, Matrix.rangeProjector_mul_eq_self]
  simpa only [Matrix.mulVec_single, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using congrFun hfix i

private lemma rangeProjector_le_of_range_le {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B₁ : Matrix (Fin n) ι ℝ} {B₂ : Matrix (Fin n) κ ℝ}
    (hB : LinearMap.range B₁.mulVecLin ≤ LinearMap.range B₂.mulVecLin) :
    B₁.rangeProjector ≤ B₂.rangeProjector := by
  have h21 : B₂.rangeProjector * B₁.rangeProjector = B₁.rangeProjector := by
    rw [Matrix.rangeProjector_def B₁, ← Matrix.mul_assoc,
      rangeProjector_mul_eq_self_of_range_le hB]
  have h12 : B₁.rangeProjector * B₂.rangeProjector = B₁.rangeProjector := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_rangeProjector] using
      congrArg Matrix.transpose h21
  set D : Matrix (Fin n) (Fin n) ℝ := B₂.rangeProjector - B₁.rangeProjector
  have hdiff : D = Dᵀ * D := by
    dsimp [D]
    rw [Matrix.transpose_sub, Matrix.transpose_rangeProjector, Matrix.transpose_rangeProjector,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.rangeProjector_mul_self,
      Matrix.rangeProjector_mul_self, h21, h12]
    abel
  rw [Matrix.le_iff]
  change D.PosSemidef
  rw [hdiff]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self D

/-- Range-subspace monotonicity of the Nyström approximation: if
`LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin`, then
`nystromApprox A X ≤ nystromApprox A Y` in the Loewner order. -/
theorem nystromApprox_le_of_range_le {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {X : Matrix (Fin n) ι ℝ} {Y : Matrix (Fin n) κ ℝ}
    (hXY : LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    nystromApprox A X ≤ nystromApprox A Y := by
  rw [nystromApprox_eq_sqrt_rangeProjector_sqrt hA X,
    nystromApprox_eq_sqrt_rangeProjector_sqrt hA Y, Matrix.le_iff]
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  have hrange : LinearMap.range (S * X).mulVecLin ≤ LinearMap.range (S * Y).mulVecLin := by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp]
    exact Submodule.map_mono hXY
  have hP := Matrix.le_iff.mp (rangeProjector_le_of_range_le hrange)
  have hdiff :
      S * (S * Y).rangeProjector * S - S * (S * X).rangeProjector * S =
        S * ((S * Y).rangeProjector - (S * X).rangeProjector) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact posSemidef_sqrt_mul_mul_sqrt hP

/-- Range invariance of the Nyström approximation: if
`LinearMap.range X.mulVecLin = LinearMap.range Y.mulVecLin`, then
`nystromApprox A X = nystromApprox A Y`. -/
theorem nystromApprox_eq_of_range_eq {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {X : Matrix (Fin n) ι ℝ} {Y : Matrix (Fin n) κ ℝ}
    (hXY : LinearMap.range X.mulVecLin = LinearMap.range Y.mulVecLin) :
    nystromApprox A X = nystromApprox A Y :=
  le_antisymm (nystromApprox_le_of_range_le hA hXY.le)
    (nystromApprox_le_of_range_le hA hXY.symm.le)

/-- For positive semidefinite `A`, the residual `A - nystromApprox A X` is positive semidefinite.
-/
theorem posSemidef_sub_nystromApprox {n : ℕ} {ι : Type*} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (X : Matrix (Fin n) ι ℝ) :
    (A - nystromApprox A X).PosSemidef := by
  rw [nystromApprox_eq_sqrt_rangeProjector_sqrt hA X]
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  have hdiff : A - S * (S * X).rangeProjector * S = S * (1 - (S * X).rangeProjector) * S := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hP := Matrix.posSemidef_complRangeProjector (S * X)
  rw [Matrix.complRangeProjector_eq_one_sub] at hP
  rw [hdiff]
  exact posSemidef_sqrt_mul_mul_sqrt hP

/-- In the Loewner order, `nystromApprox A X ≤ A` for every positive semidefinite `A`. -/
theorem nystromApprox_le {n : ℕ} {ι : Type*} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (X : Matrix (Fin n) ι ℝ) :
    nystromApprox A X ≤ A :=
  Matrix.le_iff.mpr (posSemidef_sub_nystromApprox hA X)

/-- Every zero-padded sorted eigenvalue of `nystromApprox A X` is dominated by the corresponding
eigenvalue of `A`. -/
theorem nthEig_nystromApprox_le {n : ℕ} {ι : Type*} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (X : Matrix (Fin n) ι ℝ) (j : ℕ) :
    nthEig (posSemidef_nystromApprox hA X).isHermitian j ≤ nthEig hA.isHermitian j :=
  nthEig_le_of_le (posSemidef_nystromApprox hA X).isHermitian hA.isHermitian
    (nystromApprox_le hA X) j

/-- If `X` has full row rank (`Function.Injective X.vecMul`), then `nystromApprox A X = A`. -/
theorem nystromApprox_eq_self_of_vecMul_injective {n : ℕ} {ι : Type*} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {X : Matrix (Fin n) ι ℝ}
    (hX : Function.Injective X.vecMul) :
    nystromApprox A X = A := by
  rw [nystromApprox_eq_sqrt_rangeProjector_sqrt hA X,
    Matrix.rangeProjector_mul_eq_of_vecMul_injective (CFC.sqrt A) hX,
    Matrix.rangeProjector_def, Matrix.mul_assoc (CFC.sqrt A),
    Matrix.mul_pinv_mul_self, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Column-augmentation monotonicity: `nystromApprox A X ≤ nystromApprox A (Matrix.fromCols X Y)`.
-/
theorem nystromApprox_le_fromCols {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (X : Matrix (Fin n) ι ℝ) (Y : Matrix (Fin n) κ ℝ) :
    nystromApprox A X ≤ nystromApprox A (Matrix.fromCols X Y) := by
  classical
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  set E : Matrix (ι ⊕ κ) ι ℝ := Matrix.fromRows (1 : Matrix ι ι ℝ) (0 : Matrix κ ι ℝ)
  have hSX : S * X = (S * Matrix.fromCols X Y) * E := by
    rw [Matrix.mul_assoc]
    simp [E, Matrix.fromCols_mul_fromRows]
  have hP := Matrix.le_iff.mp (Matrix.rangeProjector_mul_le (S * Matrix.fromCols X Y) E)
  rw [← hSX] at hP
  rw [nystromApprox_eq_sqrt_rangeProjector_sqrt hA X,
    nystromApprox_eq_sqrt_rangeProjector_sqrt hA (Matrix.fromCols X Y), Matrix.le_iff]
  have hdiff :
      S * (S * Matrix.fromCols X Y).rangeProjector * S - S * (S * X).rangeProjector * S =
        S * ((S * Matrix.fromCols X Y).rangeProjector - (S * X).rangeProjector) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact posSemidef_sqrt_mul_mul_sqrt hP

/-- Right-multiplying `X` by a full-row-rank matrix `R` leaves `nystromApprox A X` unchanged. -/
theorem nystromApprox_mul_right_eq_of_vecMul_injective {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (X : Matrix (Fin n) ι ℝ) {R : Matrix ι κ ℝ} (hR : Function.Injective R.vecMul) :
    nystromApprox A (X * R) = nystromApprox A X := by
  rw [nystromApprox_eq_sqrt_rangeProjector_sqrt hA (X * R),
    nystromApprox_eq_sqrt_rangeProjector_sqrt hA X, ← Matrix.mul_assoc,
    Matrix.rangeProjector_mul_eq_of_vecMul_injective (CFC.sqrt A * X) hR]

/-- Congruence covariance of `nystromApprox`:
`nystromApprox (V * D * Vᵀ) X = V * nystromApprox D (Vᵀ * X) * Vᵀ`. -/
theorem nystromApprox_mul_mul_transpose {n m : ℕ} {ι : Type*} [Fintype ι]
    (V : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin n) ι ℝ) :
    nystromApprox (V * D * Vᵀ) X = V * nystromApprox D (Vᵀ * X) * Vᵀ := by
  rw [nystromApprox_def, nystromApprox_def]
  have h1 : (V * D * Vᵀ) * X = V * (D * (Vᵀ * X)) := by simp only [Matrix.mul_assoc]
  have h2 : Xᵀ * (V * D * Vᵀ) * X = (Vᵀ * X)ᵀ * D * (Vᵀ * X) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have h3 : ((V * D * Vᵀ) * X)ᵀ = (D * (Vᵀ * X))ᵀ * Vᵀ := by rw [h1, Matrix.transpose_mul]
  rw [h3, h1, h2]
  simp only [Matrix.mul_assoc]

end NystromApprox

/-! ### 3. Regularized matrix, effective dimension, and `p`-stable rank -/

section EffectiveDimension

/-- The regularized matrix `A_μ = A + μ • 1`. -/
def regMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional formula for `regMatrix`. -/
theorem regMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    regMatrix A μ = A + μ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

@[simp]
theorem regMatrix_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    regMatrix A 0 = A := by
  rw [regMatrix_def, zero_smul, add_zero]

@[simp]
theorem regMatrix_zero_left {n : ℕ} (μ : ℝ) :
    regMatrix (0 : Matrix (Fin n) (Fin n) ℝ) μ = μ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [regMatrix_def, zero_add]

/-- Symmetry/Hermiticity of the regularized matrix `regMatrix A μ`. -/
theorem isHermitian_regMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (μ : ℝ) :
    (regMatrix A μ).IsHermitian := by
  rw [regMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, Matrix.conjTranspose_one, hA.eq]

/-- For positive semidefinite `A` and `0 < μ`, `regMatrix A μ` is positive definite. -/
theorem posDef_regMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) :
    (regMatrix A μ).PosDef := by
  rw [regMatrix_def, add_comm]
  exact (Matrix.PosDef.one.smul hμ).add_posSemidef hA

/-- For positive definite `A` and `0 ≤ μ`, `regMatrix A μ` is positive definite. -/
theorem posDef_regMatrix_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (regMatrix A μ).PosDef := by
  rw [regMatrix_def]
  exact hA.add_posSemidef (Matrix.PosSemidef.one.smul hμ)

/-- The **effective dimension** `d_eff(μ) = tr(A * (A + μ • 1)⁻¹)` of a regularized matrix. -/
noncomputable def effDim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : ℝ :=
  (A * (regMatrix A μ)⁻¹).trace

/-- Definitional formula for `effDim`. -/
theorem effDim_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    effDim A μ = (A * (regMatrix A μ)⁻¹).trace := by
  rfl

@[simp]
theorem effDim_zero {n : ℕ} (μ : ℝ) :
    effDim (0 : Matrix (Fin n) (Fin n) ℝ) μ = 0 := by
  rw [effDim_def, Matrix.zero_mul, Matrix.trace_zero]

private lemma mul_regMatrix_inv_eq_cfc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {μ : ℝ} (hμ : 0 < μ) :
    A * (regMatrix A μ)⁻¹ = cfc (fun x : ℝ ↦ x / (x + μ)) A := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have hden : ∀ x ∈ spectrum ℝ A, x + μ ≠ 0 := fun x hx ↦
    by linarith [spectrum_nonneg_of_nonneg hA.nonneg hx]
  have hreg : regMatrix A μ = cfc (fun x : ℝ ↦ x + μ) A := by
    have hadd : cfc (fun x : ℝ ↦ x + μ) A = cfc (fun x : ℝ ↦ x) A + cfc (fun _ : ℝ ↦ μ) A :=
      cfc_add A (fun x : ℝ ↦ x) (fun _ : ℝ ↦ μ) (hcont _) (hcont _)
    rw [hadd, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      cfc_const μ A hA.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, regMatrix_def]
  calc A * (regMatrix A μ)⁻¹
      = cfc (fun x : ℝ ↦ x) A * Ring.inverse (cfc (fun x : ℝ ↦ x + μ) A) := by
          rw [hreg, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint, Matrix.nonsing_inv_eq_ringInverse]
    _ = cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ (x + μ)⁻¹) A := by
          rw [cfc_inv (fun x : ℝ ↦ x + μ) A hden (hcont _) hA.isHermitian.isSelfAdjoint]
    _ = cfc (fun x : ℝ ↦ x * (x + μ)⁻¹) A := (cfc_mul _ _ A (hcont _) (hcont _)).symm
    _ = cfc (fun x : ℝ ↦ x / (x + μ)) A := cfc_congr fun x _ ↦ (div_eq_mul_inv x (x + μ)).symm

/-- For positive semidefinite `A` and `0 < μ`, `A * (regMatrix A μ)⁻¹` is positive semidefinite. -/
theorem posSemidef_mul_regMatrix_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) :
    (A * (regMatrix A μ)⁻¹).PosSemidef := by
  rw [mul_regMatrix_inv_eq_cfc hA hμ, ← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg fun x hx ↦
    div_nonneg (spectrum_nonneg_of_nonneg hA.nonneg hx)
      (add_nonneg (spectrum_nonneg_of_nonneg hA.nonneg hx) hμ.le)

/-- Sorted eigenvalues of `A * (regMatrix A μ)⁻¹` for positive semidefinite `A` and `0 < μ`. -/
theorem nthEig_mul_regMatrix_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    nthEig (posSemidef_mul_regMatrix_inv hA hμ).isHermitian j =
      nthEig hA.isHermitian j / (nthEig hA.isHermitian j + μ) := by
  rw [nthEig_congr (mul_regMatrix_inv_eq_cfc hA hμ)
    (posSemidef_mul_regMatrix_inv hA hμ).isHermitian (isHermitian_cfc_real A _)]
  refine nthEig_cfc_of_monotoneOn hA (fun x : ℝ ↦ x / (x + μ)) (fun a ha b hb hab ↦ ?_)
    (zero_div (0 + μ)) j
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos ha hμ) (add_pos_of_nonneg_of_pos hb hμ)]
  nlinarith

/-- Spectral sum formula for the effective dimension:
`effDim A μ = ∑ j ∈ Finset.range n, nthEig hA.isHermitian j / (nthEig hA.isHermitian j + μ)`. -/
theorem effDim_eq_sum_nthEig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) :
    effDim A μ =
      ∑ j ∈ Finset.range n, nthEig hA.isHermitian j / (nthEig hA.isHermitian j + μ) := by
  rw [effDim_def, ← sum_nthEig_eq_trace (posSemidef_mul_regMatrix_inv hA hμ).isHermitian]
  exact Finset.sum_congr rfl fun j _ ↦ nthEig_mul_regMatrix_inv hA hμ j

/-- The effective dimension of a positive semidefinite matrix with `0 < μ` is nonnegative. -/
theorem effDim_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ effDim A μ := by
  rw [effDim_eq_sum_nthEig hA hμ]
  exact Finset.sum_nonneg fun j _ ↦
    div_nonneg (nthEig_nonneg hA j) (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hμ).le

/-- For positive semidefinite `A` and `0 < μ`, `effDim A μ = 0` if and only if `A = 0`. -/
theorem effDim_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) :
    effDim A μ = 0 ↔ A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hA0 ↦ by rw [hA0, effDim_zero]⟩
  rw [effDim_eq_sum_nthEig hA hμ, Finset.sum_eq_zero_iff_of_nonneg] at h0
  · have h_eigs0 : ∀ i : Fin n, hA.isHermitian.eigenvalues i = 0 := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      intro i
      rw [← Equiv.apply_symm_apply e i, hA.isHermitian.eigenvalues_apply_equivOfCardEq]
      have hval_lt : (e.symm i : ℕ) < n := by simpa using (e.symm i).isLt
      have hterm := h0 (e.symm i : ℕ) (Finset.mem_range.mpr hval_lt)
      have hden : 0 < nthEig hA.isHermitian (e.symm i : ℕ) + μ :=
        add_pos_of_nonneg_of_pos (nthEig_nonneg hA _) hμ
      have heig0 : nthEig hA.isHermitian (e.symm i : ℕ) = 0 :=
        (div_eq_zero_iff.mp hterm).resolve_right hden.ne'
      rwa [nthEig_of_lt _ hval_lt] at heig0
    exact hA.isHermitian.eigenvalues_eq_zero_iff.mp (funext h_eigs0)
  · intro j _
    exact div_nonneg (nthEig_nonneg hA j) (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hμ).le

/-- Monotonicity (antitonicity) of `effDim A μ` with respect to `μ > 0`. -/
theorem effDim_antitone_mu {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) :
    effDim A μ₂ ≤ effDim A μ₁ := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans_le hμ
  rw [effDim_eq_sum_nthEig hA hμ₂, effDim_eq_sum_nthEig hA hμ₁]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj_nn : 0 ≤ nthEig hA.isHermitian j := nthEig_nonneg hA j
  exact div_le_div_of_nonneg_left hj_nn (add_pos_of_nonneg_of_pos hj_nn hμ₁) (by linarith)

/-- `effDim A` is `AntitoneOn` the positive half-line `(0, ∞)`. -/
theorem antitoneOn_effDim {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    AntitoneOn (effDim A) (Set.Ioi 0) :=
  fun _ hμ₁ _ _ hμ ↦ effDim_antitone_mu hA hμ₁ hμ

/-- The **`p`-stable rank** `sr_p(A) = λ_p(A)⁻¹ * ∑_{j = p}^{n} λ_j(A)` in 1-based indexing
(equivalently `(nthEig hA (p - 1))⁻¹ * ∑ j ∈ Finset.Ico (p - 1) n, nthEig hA j` in 0-based
indexing). -/
noncomputable def tailStableRank {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (p : ℕ) : ℝ :=
  (nthEig hA (p - 1))⁻¹ * ∑ j ∈ Finset.Ico (p - 1) n, nthEig hA j

/-- Definitional formula for `tailStableRank`. -/
theorem tailStableRank_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (p : ℕ) :
    tailStableRank hA p = (nthEig hA (p - 1))⁻¹ * ∑ j ∈ Finset.Ico (p - 1) n, nthEig hA j := by
  rfl

/-- For a positive semidefinite matrix, `tailStableRank hA.isHermitian p` is nonnegative. -/
theorem tailStableRank_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (p : ℕ) :
    0 ≤ tailStableRank hA.isHermitian p := by
  rw [tailStableRank_def]
  exact mul_nonneg (inv_nonneg.mpr (nthEig_nonneg hA (p - 1)))
    (Finset.sum_nonneg fun j _ ↦ nthEig_nonneg hA j)

/-- Effective-dimension eigenvalue threshold bound: for positive semidefinite `A`, `μ > 0`,
`γ > 0`, and `1 ≤ j` with `(1 + γ⁻¹) * effDim A μ ≤ j`, one has `λ_j(A) ≤ γ * μ`
(i.e. `nthEig hA.isHermitian (j - 1) ≤ γ * μ`). -/
theorem nthEig_le_of_effDim_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) {j : ℕ} (hj : 1 ≤ j)
    (hle : (1 + γ⁻¹) * effDim A μ ≤ j) :
    nthEig hA.isHermitian (j - 1) ≤ γ * μ := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < nthEig hA.isHermitian (j - 1) := (mul_pos hγ hμ).trans hlt
  have hj_lt : j - 1 < n := by
    by_contra hge
    rw [nthEig_of_ge _ (not_lt.mp hge)] at hpos
    exact lt_irrefl 0 hpos
  have hj_le_n : j ≤ n := by omega
  have hsum_le : ∑ i ∈ Finset.range j,
      nthEig hA.isHermitian i / (nthEig hA.isHermitian i + μ) ≤ effDim A μ := by
    rw [effDim_eq_sum_nthEig hA hμ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj_le_n) fun i _ _ ↦
      div_nonneg (nthEig_nonneg hA i) (add_pos_of_nonneg_of_pos (nthEig_nonneg hA i) hμ).le
  have h1γ_pos : 0 < 1 + γ⁻¹ := by positivity
  have hterm_gt : ∀ i ∈ Finset.range j,
      (1 + γ⁻¹)⁻¹ < nthEig hA.isHermitian i / (nthEig hA.isHermitian i + μ) := by
    intro i hi
    have hi_lt : i < j := Finset.mem_range.mp hi
    have heig_gt : γ * μ < nthEig hA.isHermitian i :=
      hlt.trans_le (nthEig_antitone hA (by omega))
    have hden2 : 0 < nthEig hA.isHermitian i + μ :=
      add_pos_of_nonneg_of_pos (nthEig_nonneg hA i) hμ
    rw [lt_div_iff₀ hden2, inv_mul_lt_iff₀ h1γ_pos]
    have hmul_inv : μ < γ⁻¹ * nthEig hA.isHermitian i := by
      have h1 := mul_lt_mul_of_pos_left heig_gt (inv_pos.mpr hγ)
      rwa [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at h1
    linarith
  have hj_pos : (Finset.range j).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hstrict : (j : ℝ) * (1 + γ⁻¹)⁻¹ <
      ∑ i ∈ Finset.range j, nthEig hA.isHermitian i / (nthEig hA.isHermitian i + μ) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty hj_pos hterm_gt
  have hj_lt_mul : (j : ℝ) < (1 + γ⁻¹) * effDim A μ := by
    calc (j : ℝ) = (1 + γ⁻¹) * ((j : ℝ) * (1 + γ⁻¹)⁻¹) := by field_simp [h1γ_pos.ne']
      _ < (1 + γ⁻¹) * effDim A μ := mul_lt_mul_of_pos_left (hstrict.trans_le hsum_le) h1γ_pos
  linarith

/-- Sharpened effective-dimension tail trade-off:
`((k : ℝ) - effDim A μ) * (nthEig hA.isHermitian k / μ) +`
`(∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j) / μ ≤ effDim A μ`. -/
theorem effDim_tail_tradeoff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    ((k : ℝ) - effDim A μ) * (nthEig hA.isHermitian k / μ) +
        (∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j) / μ ≤
      effDim A μ := by
  by_cases hk : k < n
  · set lam := nthEig hA.isHermitian
    have hsplit : effDim A μ =
        ∑ j ∈ Finset.range k, lam j / (lam j + μ) +
          ∑ j ∈ Finset.Ico k n, lam j / (lam j + μ) := by
      rw [effDim_eq_sum_nthEig hA hμ, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive (fun j ↦ lam j / (lam j + μ)) (Nat.zero_le k) hk.le).symm
    have hhead : (k : ℝ) * (lam k / (lam k + μ)) ≤
        ∑ j ∈ Finset.range k, lam j / (lam j + μ) := by
      rw [show (k : ℝ) * (lam k / (lam k + μ)) = ∑ _j ∈ Finset.range k, lam k / (lam k + μ) by
        simp [Finset.sum_const, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hlam_le : lam k ≤ lam j := nthEig_antitone hA (Finset.mem_range.mp hj).le
      rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (nthEig_nonneg hA k) hμ)
        (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hμ)]
      nlinarith
    have htail : (∑ j ∈ Finset.Ico k n, lam j) / (lam k + μ) ≤
        ∑ j ∈ Finset.Ico k n, lam j / (lam j + μ) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hlam_le : lam j ≤ lam k := nthEig_antitone hA (Finset.mem_Ico.mp hj).1
      exact div_le_div_of_nonneg_left (nthEig_nonneg hA j)
        (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hμ) (by linarith)
    have hcomb : (k : ℝ) * (lam k / (lam k + μ)) + (∑ j ∈ Finset.Ico k n, lam j) / (lam k + μ) ≤
        effDim A μ := by
      rw [hsplit]; exact add_le_add hhead htail
    have hden_pos : 0 < lam k + μ := add_pos_of_nonneg_of_pos (nthEig_nonneg hA k) hμ
    have hmul := mul_le_mul_of_nonneg_right hcomb (div_pos hden_pos hμ).le
    have hL : ((k : ℝ) * (lam k / (lam k + μ)) + (∑ j ∈ Finset.Ico k n, lam j) / (lam k + μ)) *
        ((lam k + μ) / μ) = (k : ℝ) * (lam k / μ) + (∑ j ∈ Finset.Ico k n, lam j) / μ := by
      field_simp [hden_pos.ne', hμ.ne']
    have hR : effDim A μ * ((lam k + μ) / μ) = effDim A μ * (lam k / μ) + effDim A μ := by
      field_simp [hμ.ne']
    rw [hL, hR] at hmul
    change ((k : ℝ) - effDim A μ) * (lam k / μ) + (∑ j ∈ Finset.Ico k n, lam j) / μ ≤ effDim A μ
    linarith
  · have hge : n ≤ k := not_lt.mp hk
    simp only [Finset.Ico_eq_empty_of_le hge, Finset.sum_empty, nthEig_of_ge _ hge, zero_div,
      mul_zero, add_zero]
    exact effDim_nonneg hA hμ

/-- Tail eigenvalue sum bound: if `effDim A μ ≤ k`, then
`∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j ≤ effDim A μ * μ`. -/
theorem sum_tailEig_le_effDim_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : effDim A μ ≤ k) :
    ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j ≤ effDim A μ * μ := by
  have htrade := effDim_tail_tradeoff hA hμ k
  have h1 : 0 ≤ ((k : ℝ) - effDim A μ) * (nthEig hA.isHermitian k / μ) :=
    mul_nonneg (sub_nonneg.mpr hk) (div_nonneg (nthEig_nonneg hA k) hμ.le)
  have hdiv : (∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j) / μ ≤ effDim A μ := by linarith
  exact (div_le_iff₀ hμ).mp hdiv

/-- Average tail eigenvalue bound: if `effDim A μ ≤ k`, then
`(k : ℝ)⁻¹ * ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j ≤ (effDim A μ / k) * μ`. -/
theorem tailSum_div_le_effDim {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : effDim A μ ≤ k) :
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j ≤ (effDim A μ / k) * μ := by
  have h := mul_le_mul_of_nonneg_left (sum_tailEig_le_effDim_mul hA hμ hk)
    (inv_nonneg.mpr (Nat.cast_nonneg k))
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm] using h

end EffectiveDimension

end Papers.arxiv_2110_02820

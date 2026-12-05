module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yuanshao Zhu, James J. Q. Yu,
   "Resource-constrained Federated Edge Learning with Heterogeneous Data: Formulation and
   Analysis", arXiv:2110.07567, https://arxiv.org/abs/2110.07567. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2110_07567.Defs
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# L-BFGS Spectral Bounds, Two-Loop Equivalence, and Lemmas 1–2 (arXiv:2110.07567)

Proves the matrix spectral toolkit, BFGS single-step invariants (symmetry, positive definiteness,
trace upper bound, exact Schur-complement determinant identity, Sherman–Morrison–Woodbury
inverse identity), two-loop recursion equivalence with `lbfgsInv`, **Lemma 1** (`main.tex:454-459`),
concrete counterexamples to literal **Lemma 2** (`main.tex:500-505`) under Assumptions 3–6 alone,
and the sharp repaired **Lemma 2** restoring the positive curvature lower bound invoked in
`main.tex:800`.

## Main results

- `spectralBounds_quadForm`, `spectralBounds_norm_sq_le_inner`, `spectralBounds_inv`
- `curvaturePairCondition_of_spectralBounds`, `curvatureRatio_lower_of_secant`
- `bfgsHessianStep_posDef`, `bfgsHessianStep_trace_le`, `bfgsHessianStep_det`
- `bfgsHessianStep_mul_bfgsInvStep`, `lbfgsTwoLoop_eq_lbfgsInv_mulVec`
- `lemma_1_lbfgs_spectral_bounds` (Lemma 1, `main.tex:454-459`)
- `lemma_2_counterexample_neg_curvature`, `lemma_2_counterexample_fim_unbounded`
- `lemma_2_repaired` (Repaired Lemma 2, `main.tex:500-505, 800`)
-/

public section

namespace Papers.arxiv_2110_07567

open scoped BigOperators RealInnerProductSpace Matrix MatrixOrder NNReal

/-! ### 1. EuclideanSpace & Matrix Spectral Toolkit -/

private lemma inner_eq_dotProduct_ofLp {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_eq_dotProduct_ofLp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_ofLp]

private lemma toEuclideanLin_ofLp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanLin M x).ofLp = M *ᵥ x.ofLp := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec]

private lemma inner_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, Matrix.toEuclideanLin M y⟫ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  rw [inner_eq_dotProduct_ofLp, toEuclideanLin_ofLp]

private lemma isHermitian_smul_one {d : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]

private lemma inner_sum_smul_orthonormalBasis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (a c : Fin d → ℝ) :
    ⟪∑ i, a i • b i, ∑ j, c j • b j⟫ = ∑ i, a i * c i := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 (Ne.symm hji)]
    ring
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma norm_sq_sum_smul_orthonormalBasis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : Fin d → ℝ) :
    ‖∑ i, c i • b i‖ ^ 2 = ∑ i, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum_smul_orthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma isHermitian_quadForm_eigenbasis {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hH : M.IsHermitian) (x : EuclideanSpace ℝ (Fin d)) :
    let c : Fin d → ℝ := fun i ↦ ⟪hH.eigenvectorBasis i, x⟫
    ‖x‖ ^ 2 = ∑ i, c i ^ 2 ∧
      ⟪x, Matrix.toEuclideanLin M x⟫ = ∑ i, hH.eigenvalues i * c i ^ 2 ∧
      ‖Matrix.toEuclideanLin M x‖ ^ 2 = ∑ i, (hH.eigenvalues i * c i) ^ 2 := by
  intro c
  have hx : x = ∑ i, c i • hH.eigenvectorBasis i := (hH.eigenvectorBasis.sum_repr' x).symm
  have hMx : Matrix.toEuclideanLin M x =
      ∑ i, (hH.eigenvalues i * c i) • hH.eigenvectorBasis i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hH.toEuclideanLin_eigenvectorBasis, smul_smul, mul_comm]
    simp
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hx]
    exact norm_sq_sum_smul_orthonormalBasis hH.eigenvectorBasis c
  · rw [hMx]
    conv_lhs => rw [hx]
    rw [inner_sum_smul_orthonormalBasis]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · rw [hMx]
    exact norm_sq_sum_smul_orthonormalBasis hH.eigenvectorBasis (fun i ↦ hH.eigenvalues i * c i)

/-- Eigenvalue characterization of `SpectralBounds θ₁ θ₂ M`: a symmetric matrix satisfies
`θ₁ I ≤ M ≤ θ₂ I` iff all of its eigenvalues lie in `[θ₁, θ₂]`. -/
public theorem spectralBounds_iff_eigenvalues {d : ℕ} {θ₁ θ₂ : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hH : M.IsHermitian) :
    SpectralBounds θ₁ θ₂ M ↔ ∀ i : Fin d, θ₁ ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ θ₂ := by
  rw [spectralBounds_iff, and_iff_right hH]
  constructor
  · rintro ⟨hlo, hhi⟩ i
    have hv := hH.eigenvectorBasis.orthonormal.1 i
    have hnorm : (hH.eigenvectorBasis i).ofLp ⬝ᵥ (hH.eigenvectorBasis i).ofLp = 1 := by
      rw [← norm_sq_eq_dotProduct_ofLp, hv, one_pow]
    have heig : M *ᵥ (hH.eigenvectorBasis i).ofLp =
        hH.eigenvalues i • (hH.eigenvectorBasis i).ofLp := by
      simpa using hH.mulVec_eigenvectorBasis i
    have hlo' : 0 ≤ (hH.eigenvectorBasis i).ofLp ⬝ᵥ
        ((M - θ₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ (hH.eigenvectorBasis i).ofLp) := by
      have hpsd := Matrix.le_iff.mp hlo
      simpa using hpsd.dotProduct_mulVec_nonneg (hH.eigenvectorBasis i).ofLp
    have hhi' : 0 ≤ (hH.eigenvectorBasis i).ofLp ⬝ᵥ
        ((θ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - M) *ᵥ (hH.eigenvectorBasis i).ofLp) := by
      have hpsd := Matrix.le_iff.mp hhi
      simpa using hpsd.dotProduct_mulVec_nonneg (hH.eigenvectorBasis i).ofLp
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hlo' hhi'
    exact ⟨by linarith, by linarith⟩
  · intro heigs
    have hlo_herm : (M - θ₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
      hH.sub (isHermitian_smul_one θ₁)
    have hhi_herm : (θ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - M).IsHermitian :=
      (isHermitian_smul_one θ₂).sub hH
    rw [Matrix.le_iff, Matrix.le_iff]
    constructor
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hlo_herm fun v ↦ ?_
      let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
      rcases isHermitian_quadForm_eigenbasis hH x with ⟨hvv, hvMv, _⟩
      have hvv' : v ⬝ᵥ v = ∑ i, ⟪hH.eigenvectorBasis i, x⟫ ^ 2 := by
        simpa [norm_sq_eq_dotProduct_ofLp, x] using hvv
      have hvMv' : v ⬝ᵥ (M *ᵥ v) = ∑ i, hH.eigenvalues i * ⟪hH.eigenvectorBasis i, x⟫ ^ 2 := by
        rw [inner_toEuclideanLin] at hvMv
        exact hvMv
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv', hvMv', Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hi := (heigs i).1
      nlinarith [sq_nonneg ⟪hH.eigenvectorBasis i, x⟫]
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hhi_herm fun v ↦ ?_
      let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
      rcases isHermitian_quadForm_eigenbasis hH x with ⟨hvv, hvMv, _⟩
      have hvv' : v ⬝ᵥ v = ∑ i, ⟪hH.eigenvectorBasis i, x⟫ ^ 2 := by
        simpa [norm_sq_eq_dotProduct_ofLp, x] using hvv
      have hvMv' : v ⬝ᵥ (M *ᵥ v) = ∑ i, hH.eigenvalues i * ⟪hH.eigenvectorBasis i, x⟫ ^ 2 := by
        rw [inner_toEuclideanLin] at hvMv
        exact hvMv
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv', hvMv', Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hi := (heigs i).2
      nlinarith [sq_nonneg ⟪hH.eigenvectorBasis i, x⟫]

/-- Quadratic form bounds implied by `SpectralBounds θ₁ θ₂ M`:
`θ₁ ‖x‖² ≤ ⟨x, M x⟩ ≤ θ₂ ‖x‖²`. -/
public theorem spectralBounds_quadForm {d : ℕ} {θ₁ θ₂ : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : SpectralBounds θ₁ θ₂ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    θ₁ * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanLin M x⟫ ∧
      ⟪x, Matrix.toEuclideanLin M x⟫ ≤ θ₂ * ‖x‖ ^ 2 := by
  rcases (spectralBounds_iff.mp hM) with ⟨_, hlo, hhi⟩
  have hlo' : 0 ≤ x.ofLp ⬝ᵥ ((M - θ₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x.ofLp) := by
    simpa using (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg x.ofLp
  have hhi' : 0 ≤ x.ofLp ⬝ᵥ ((θ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - M) *ᵥ x.ofLp) := by
    simpa using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg x.ofLp
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hlo' hhi'
  rw [inner_toEuclideanLin, norm_sq_eq_dotProduct_ofLp]
  exact ⟨by linarith, by linarith⟩

/-- For a positive semidefinite matrix satisfying `θ₁ I ≤ M ≤ θ₂ I` with `0 ≤ θ₁`,
we have `‖M x‖² ≤ θ₂ ⟨x, M x⟩` (key step for Theorem 1). -/
public theorem spectralBounds_norm_sq_le_inner {d : ℕ} {θ₁ θ₂ : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hθ₁ : 0 ≤ θ₁) (hM : SpectralBounds θ₁ θ₂ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ θ₂ * ⟪x, Matrix.toEuclideanLin M x⟫ := by
  have hH : M.IsHermitian := (spectralBounds_iff.mp hM).1
  have heigs := (spectralBounds_iff_eigenvalues hH).mp hM
  rcases isHermitian_quadForm_eigenbasis hH x with ⟨_, hquad, hnorm⟩
  rw [hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlo : 0 ≤ hH.eigenvalues i := le_trans hθ₁ (heigs i).1
  have hhi : hH.eigenvalues i ≤ θ₂ := (heigs i).2
  have hsq : hH.eigenvalues i ^ 2 ≤ θ₂ * hH.eigenvalues i := by nlinarith
  have hrew : (hH.eigenvalues i * ⟪hH.eigenvectorBasis i, x⟫) ^ 2 =
      hH.eigenvalues i ^ 2 * ⟪hH.eigenvectorBasis i, x⟫ ^ 2 := by ring
  rw [hrew]
  nlinarith [sq_nonneg ⟪hH.eigenvectorBasis i, x⟫]

/-- Operator-norm squared bound `‖M x‖² ≤ θ₂² ‖x‖²` for `0 ≤ θ₁` and `θ₁ I ≤ M ≤ θ₂ I`. -/
public theorem spectralBounds_norm_sq_le {d : ℕ} {θ₁ θ₂ : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hθ₁ : 0 ≤ θ₁) (hM : SpectralBounds θ₁ θ₂ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ θ₂ ^ 2 * ‖x‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · have h1 := spectralBounds_norm_sq_le_inner hθ₁ hM x
    have h2 := (spectralBounds_quadForm hM x).2
    have hH : M.IsHermitian := (spectralBounds_iff.mp hM).1
    have he := (spectralBounds_iff_eigenvalues hH).mp hM ⟨0, Nat.pos_of_ne_zero hd⟩
    have hθ₂ : 0 ≤ θ₂ := by linarith [he.1, he.2]
    nlinarith

/-- Positive definiteness from strictly positive spectral lower bound `0 < θ₁`. -/
public theorem spectralBounds_posDef {d : ℕ} {θ₁ θ₂ : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hθ₁ : 0 < θ₁) (hM : SpectralBounds θ₁ θ₂ M) :
    M.PosDef := by
  have hH : M.IsHermitian := (spectralBounds_iff.mp hM).1
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  exact lt_of_lt_of_le hθ₁ ((spectralBounds_iff_eigenvalues hH).mp hM i).1

/-- Inversion of spectral bounds: if `0 < θ₁` and `θ₁ I ≤ M ≤ θ₂ I`, then
`θ₂⁻¹ I ≤ M⁻¹ ≤ θ₁⁻¹ I`. -/
public theorem spectralBounds_inv {d : ℕ} {θ₁ θ₂ : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hθ₁ : 0 < θ₁) (hM : SpectralBounds θ₁ θ₂ M) :
    SpectralBounds θ₂⁻¹ θ₁⁻¹ M⁻¹ := by
  have hpd : M.PosDef := spectralBounds_posDef hθ₁ hM
  have hH : M.IsHermitian := hpd.isHermitian
  have hinv_pd : M⁻¹.PosDef := hpd.inv
  have hinv_H : M⁻¹.IsHermitian := hinv_pd.isHermitian
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_gt hpd.det_pos)
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have heigs := (spectralBounds_iff_eigenvalues hH).mp hM
  have hlo_herm : (M⁻¹ - θ₂⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
    hinv_H.sub (isHermitian_smul_one θ₂⁻¹)
  have hhi_herm : (θ₁⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - M⁻¹).IsHermitian :=
    (isHermitian_smul_one θ₁⁻¹).sub hinv_H
  have hexpand : ∀ v : Fin d → ℝ,
      ∃ c : Fin d → ℝ,
        v ⬝ᵥ v = ∑ i, c i ^ 2 ∧
          v ⬝ᵥ (M⁻¹ *ᵥ v) = ∑ i, (hH.eigenvalues i)⁻¹ * c i ^ 2 := by
    intro v
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    let c : Fin d → ℝ := fun i ↦ ⟪hH.eigenvectorBasis i, x⟫
    have hx : x = ∑ i, c i • hH.eigenvectorBasis i := (hH.eigenvectorBasis.sum_repr' x).symm
    have hinv_eig : ∀ i : Fin d,
        Matrix.toEuclideanLin M⁻¹ (hH.eigenvectorBasis i) =
          (hH.eigenvalues i)⁻¹ • hH.eigenvectorBasis i := fun i ↦ by
      have hpos : hH.eigenvalues i ≠ 0 := ne_of_gt (lt_of_lt_of_le hθ₁ (heigs i).1)
      apply WithLp.ofLp_injective
      rw [toEuclideanLin_ofLp]
      have h1 : M⁻¹ *ᵥ (M *ᵥ (hH.eigenvectorBasis i).ofLp) = (hH.eigenvectorBasis i).ofLp := by
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      have h2 : M *ᵥ (hH.eigenvectorBasis i).ofLp =
          hH.eigenvalues i • (hH.eigenvectorBasis i).ofLp := by
        simpa using hH.mulVec_eigenvectorBasis i
      rw [h2, Matrix.mulVec_smul] at h1
      have h3 := congr_arg ((hH.eigenvalues i)⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hpos, one_smul] at h3
      simpa using h3
    refine ⟨c, ?_, ?_⟩
    · have hnormx : ‖x‖ ^ 2 = ∑ i, c i ^ 2 := by
        conv_lhs => rw [hx]
        exact norm_sq_sum_smul_orthonormalBasis hH.eigenvectorBasis c
      simpa [norm_sq_eq_dotProduct_ofLp, x] using hnormx
    · have hMx : Matrix.toEuclideanLin M⁻¹ x =
          ∑ i, ((hH.eigenvalues i)⁻¹ * c i) • hH.eigenvectorBasis i := by
        conv_lhs => rw [hx]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hinv_eig i, smul_smul, mul_comm]
      have hquad : ⟪x, Matrix.toEuclideanLin M⁻¹ x⟫ = ∑ i, (hH.eigenvalues i)⁻¹ * c i ^ 2 := by
        rw [hMx]
        conv_lhs => rw [hx]
        rw [inner_sum_smul_orthonormalBasis]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [inner_toEuclideanLin] at hquad
      exact hquad
  rw [spectralBounds_iff, Matrix.le_iff, Matrix.le_iff]
  refine ⟨hinv_H, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hlo_herm fun v ↦ ?_
    rcases hexpand v with ⟨c, hvv, hvMv⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv, hvMv, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hpos : 0 < hH.eigenvalues i := lt_of_lt_of_le hθ₁ (heigs i).1
    have hinv_ge : θ₂⁻¹ ≤ (hH.eigenvalues i)⁻¹ := inv_anti₀ hpos (heigs i).2
    nlinarith [sq_nonneg (c i)]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hhi_herm fun v ↦ ?_
    rcases hexpand v with ⟨c, hvv, hvMv⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv, hvMv, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hinv_le : (hH.eigenvalues i)⁻¹ ≤ θ₁⁻¹ := inv_anti₀ hθ₁ (heigs i).1
    nlinarith [sq_nonneg (c i)]

/-- Trace and determinant bounds yield explicit two-sided spectral bounds on any positive
definite matrix: if `M.PosDef`, `M.trace ≤ upper`, and `detLower ≤ M.det` (with `upper > 0`,
`detLower > 0`, `d ≥ 1`), then `(detLower / upper^(d - 1)) I ≤ M ≤ upper I`. -/
public theorem spectralBounds_of_trace_det {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hpd : M.PosDef)
    {upper detLower : ℝ} (hupper : 0 < upper)
    (htr : M.trace ≤ upper) (hdet : detLower ≤ M.det) :
    SpectralBounds (detLower / upper ^ (d - 1)) upper M := by
  have hH : M.IsHermitian := hpd.isHermitian
  rw [spectralBounds_iff_eigenvalues hH]
  have heig_pos : ∀ i, 0 < hH.eigenvalues i := hpd.eigenvalues_pos
  have heig_le : ∀ i, hH.eigenvalues i ≤ upper := fun i ↦ by
    have hsum : M.trace = ∑ j, hH.eigenvalues j := by
      simpa using hH.trace_eq_sum_eigenvalues
    have hle_sum : hH.eigenvalues i ≤ ∑ j : Fin d, hH.eigenvalues j :=
      Finset.single_le_sum (fun j _ ↦ le_of_lt (heig_pos j)) (Finset.mem_univ i)
    linarith
  intro i
  refine ⟨?_, heig_le i⟩
  have hprod : M.det = ∏ j : Fin d, hH.eigenvalues j := by
    simpa using hH.det_eq_prod_eigenvalues
  have hsplit : ∏ j : Fin d, hH.eigenvalues j =
      hH.eigenvalues i * ∏ j ∈ Finset.univ.erase i, hH.eigenvalues j :=
    (Finset.mul_prod_erase Finset.univ hH.eigenvalues (Finset.mem_univ i)).symm
  have hrest_le : ∏ j ∈ Finset.univ.erase i, hH.eigenvalues j ≤ upper ^ (d - 1) := by
    have hcard : (Finset.univ.erase i).card = d - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    calc ∏ j ∈ Finset.univ.erase i, hH.eigenvalues j
        ≤ ∏ _j ∈ Finset.univ.erase i, upper := by
          gcongr with j _
          · exact fun j _ ↦ le_of_lt (heig_pos j)
          · exact heig_le j
      _ = upper ^ (d - 1) := by rw [Finset.prod_const, hcard]
  have hpow_pos : 0 < upper ^ (d - 1) := pow_pos hupper (d - 1)
  rw [div_le_iff₀ hpow_pos]
  have h1 : detLower ≤ hH.eigenvalues i * ∏ j ∈ Finset.univ.erase i, hH.eigenvalues j := by
    linarith [hdet, hprod, hsplit]
  have h2 : hH.eigenvalues i * ∏ j ∈ Finset.univ.erase i, hH.eigenvalues j ≤
      hH.eigenvalues i * upper ^ (d - 1) :=
    mul_le_mul_of_nonneg_left hrest_le (le_of_lt (heig_pos i))
  linarith

/-! ### 2. Curvature Ratio Bounds (`main.tex:771-815`) -/

/-- Under Assumption 1 (`λ I ≤ ℬ ≤ L I`, `0 < λ ≤ L`), any non-zero step `s` with `y = ℬ s`
satisfies `CurvaturePairCondition λ L s y` and `λ ≤ ‖y‖² / ⟨y, s⟩ ≤ L`
(`main.tex:771-785`). -/
public theorem curvaturePairCondition_of_spectralBounds {d : ℕ} {lam L : ℝ}
    (hlam : 0 < lam) {B : Matrix (Fin d) (Fin d) ℝ} (hB : SpectralBounds lam L B)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) :
    CurvaturePairCondition lam L s (Matrix.toEuclideanLin B s) ∧
      lam ≤ ‖Matrix.toEuclideanLin B s‖ ^ 2 / ⟪Matrix.toEuclideanLin B s, s⟫ ∧
      ‖Matrix.toEuclideanLin B s‖ ^ 2 / ⟪Matrix.toEuclideanLin B s, s⟫ ≤ L := by
  have hH : B.IsHermitian := (spectralBounds_iff.mp hB).1
  have heigs := (spectralBounds_iff_eigenvalues hH).mp hB
  have hquad := spectralBounds_quadForm hB s
  have hsymm : ⟪Matrix.toEuclideanLin B s, s⟫ = ⟪s, Matrix.toEuclideanLin B s⟫ :=
    real_inner_comm _ _
  have hys_pos : 0 < ⟪Matrix.toEuclideanLin B s, s⟫ := by
    rw [hsymm]
    have hsnorm : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
    nlinarith [hquad.1]
  have hupper : ‖Matrix.toEuclideanLin B s‖ ^ 2 ≤ L * ⟪Matrix.toEuclideanLin B s, s⟫ := by
    rw [hsymm]
    exact spectralBounds_norm_sq_le_inner (le_of_lt hlam) hB s
  have hlower : lam * ⟪Matrix.toEuclideanLin B s, s⟫ ≤ ‖Matrix.toEuclideanLin B s‖ ^ 2 := by
    rcases isHermitian_quadForm_eigenbasis hH s with ⟨_, hq, hnorm⟩
    rw [hsymm, hnorm, hq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : lam ≤ hH.eigenvalues i := (heigs i).1
    have hsq : lam * hH.eigenvalues i ≤ hH.eigenvalues i ^ 2 := by nlinarith
    have hrew : (hH.eigenvalues i * ⟪hH.eigenvectorBasis i, s⟫) ^ 2 =
        hH.eigenvalues i ^ 2 * ⟪hH.eigenvectorBasis i, s⟫ ^ 2 := by ring
    rw [hrew]
    nlinarith [sq_nonneg ⟪hH.eigenvectorBasis i, s⟫]
  refine ⟨curvaturePairCondition_iff.mpr ⟨hs, by rw [hsymm]; exact hquad.1, hupper⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hys_pos]
    exact hlower
  · rw [div_le_iff₀ hys_pos]
    exact hupper

/-- Secant curvature lower bound (`main.tex:799-815`): if `λ ‖s‖² ≤ ⟨y, s⟩` with `λ > 0`
and `s ≠ 0`, then `‖s‖ ≤ λ⁻¹ ‖y‖` and `λ ≤ ‖y‖² / ⟨y, s⟩`. -/
public theorem curvatureRatio_lower_of_secant {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {s y : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) (hsec : lam * ‖s‖ ^ 2 ≤ ⟪y, s⟫) :
    ‖s‖ ≤ lam⁻¹ * ‖y‖ ∧ lam ≤ ‖y‖ ^ 2 / ⟪y, s⟫ := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hys_pos : 0 < ⟪y, s⟫ := by nlinarith [sq_pos_of_pos hsn]
  have hcs : ⟪y, s⟫ ≤ ‖y‖ * ‖s‖ := real_inner_le_norm y s
  have hnorm_le : ‖s‖ ≤ lam⁻¹ * ‖y‖ := by
    have h1 : lam * ‖s‖ ≤ ‖y‖ := by nlinarith
    calc ‖s‖ = lam⁻¹ * (lam * ‖s‖) := by field_simp [ne_of_gt hlam]
      _ ≤ lam⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hlam))
  have hratio : lam ≤ ‖y‖ ^ 2 / ⟪y, s⟫ := by
    rw [le_div_iff₀ hys_pos]
    have h2 : ⟪y, s⟫ ≤ lam⁻¹ * ‖y‖ ^ 2 := by
      calc ⟪y, s⟫ ≤ ‖y‖ * ‖s‖ := hcs
        _ ≤ ‖y‖ * (lam⁻¹ * ‖y‖) := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg y)
        _ = lam⁻¹ * ‖y‖ ^ 2 := by ring
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hlam)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam), one_mul] at h3
    exact h3
  exact ⟨hnorm_le, hratio⟩

/-! ### 3. Single-Step BFGS Invariants (Symmetry, PD, Trace, Determinant, Inverse) -/

/-- `bfgsHessianStep` preserves matrix symmetry (`IsHermitian`). -/
public theorem bfgsHessianStep_isHermitian {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (s y : EuclideanSpace ℝ (Fin d)) :
    (bfgsHessianStep H s y).IsHermitian := by
  rw [bfgsHessianStep_eq, Matrix.IsHermitian]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_vecMulVec,
    show Hᵀ = H from by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hH]

/-- `bfgsHessianStep` preserves positive definiteness whenever `H.PosDef`, `s ≠ 0`, and
`0 < ⟨y, s⟩`. -/
public theorem bfgsHessianStep_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {s y : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) (hys : 0 < ⟪y, s⟫) :
    (bfgsHessianStep H s y).PosDef := by
  have hsymm := bfgsHessianStep_isHermitian hH.isHermitian s y
  have hs0 : s.ofLp ≠ 0 := fun h ↦ hs (WithLp.ofLp_injective 2 h)
  have ha_pos : 0 < s.ofLp ⬝ᵥ (H *ᵥ s.ofLp) := by
    simpa using hH.re_dotProduct_pos hs0
  have hb_pos : 0 < y.ofLp ⬝ᵥ s.ofLp := by
    simpa [inner_eq_dotProduct_ofLp] using hys
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun v hv ↦ ?_⟩
  rw [bfgsHessianStep_eq]
  have hH_symm : Hᵀ = H := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian
  have hquad :
      v ⬝ᵥ ((H - (s.ofLp ⬝ᵥ (H *ᵥ s.ofLp))⁻¹ • Matrix.vecMulVec (H *ᵥ s.ofLp) (H *ᵥ s.ofLp) +
        (y.ofLp ⬝ᵥ s.ofLp)⁻¹ • Matrix.vecMulVec y.ofLp y.ofLp) *ᵥ v) =
        (v ⬝ᵥ (H *ᵥ v) - (v ⬝ᵥ (H *ᵥ s.ofLp)) ^ 2 / (s.ofLp ⬝ᵥ (H *ᵥ s.ofLp))) +
          (v ⬝ᵥ y.ofLp) ^ 2 / (y.ofLp ⬝ᵥ s.ofLp) := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (H *ᵥ s.ofLp) v, dotProduct_comm y.ofLp v]
    ring
  simp only [star_trivial]
  rw [hquad]
  let a := s.ofLp ⬝ᵥ (H *ᵥ s.ofLp)
  let t : ℝ := -(v ⬝ᵥ (H *ᵥ s.ofLp)) / a
  have hwt : (v + t • s.ofLp) ⬝ᵥ (H *ᵥ (v + t • s.ofLp)) =
      v ⬝ᵥ (H *ᵥ v) - (v ⬝ᵥ (H *ᵥ s.ofLp)) ^ 2 / a := by
    have hcross : s.ofLp ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ s.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH_symm, dotProduct_comm]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    dsimp only [t, a]
    field_simp [ha_ne]
    ring
  have hsecond_nonneg : 0 ≤ (v ⬝ᵥ y.ofLp) ^ 2 / (y.ofLp ⬝ᵥ s.ofLp) :=
    div_nonneg (sq_nonneg _) (le_of_lt hb_pos)
  by_cases hcol : v + t • s.ofLp = 0
  · have hv_eq : v = (-t) • s.ofLp := by
      have := eq_neg_of_add_eq_zero_left hcol
      simpa [neg_smul] using this
    have ht_ne : -t ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hv_eq
      exact hv hv_eq
    have hfirst_zero : v ⬝ᵥ (H *ᵥ v) - (v ⬝ᵥ (H *ᵥ s.ofLp)) ^ 2 / a = 0 := by
      rw [← hwt, hcol, zero_dotProduct]
    have hvy : v ⬝ᵥ y.ofLp = (-t) * (y.ofLp ⬝ᵥ s.ofLp) := by
      rw [hv_eq, smul_dotProduct, smul_eq_mul, dotProduct_comm s.ofLp y.ofLp]
    have hsecond_pos : 0 < (v ⬝ᵥ y.ofLp) ^ 2 / (y.ofLp ⬝ᵥ s.ofLp) := by
      rw [hvy]
      exact div_pos (sq_pos_of_ne_zero (mul_ne_zero ht_ne (ne_of_gt hb_pos))) hb_pos
    linarith
  · have hfirst_pos : 0 < v ⬝ᵥ (H *ᵥ v) - (v ⬝ᵥ (H *ᵥ s.ofLp)) ^ 2 / a := by
      rw [← hwt]
      simpa using hH.re_dotProduct_pos hcol
    linarith

/-- Trace upper bound for `bfgsHessianStep`:
`tr(ℋ') = tr(ℋ) - ‖ℋ s‖² / (sᵀ ℋ s) + ‖y‖² / (yᵀ s) ≤ tr(ℋ) + ‖y‖² / (yᵀ s)`. -/
public theorem bfgsHessianStep_trace_le {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {s y : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) :
    (bfgsHessianStep H s y).trace ≤ H.trace + ‖y‖ ^ 2 / ⟪y, s⟫ := by
  have hs0 : s.ofLp ≠ 0 := fun h ↦ hs (WithLp.ofLp_injective 2 h)
  have ha_pos : 0 < s.ofLp ⬝ᵥ (H *ᵥ s.ofLp) := by
    simpa using hH.re_dotProduct_pos hs0
  have htr_outer : ∀ u : Fin d → ℝ, (Matrix.vecMulVec u u).trace = u ⬝ᵥ u := fun u ↦ by
    simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec, dotProduct]
  rw [bfgsHessianStep_eq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htr_outer, htr_outer]
  have hnonneg : 0 ≤ (s.ofLp ⬝ᵥ (H *ᵥ s.ofLp))⁻¹ * ((H *ᵥ s.ofLp) ⬝ᵥ (H *ᵥ s.ofLp)) := by
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt ha_pos)) ?_
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [norm_sq_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp, div_eq_inv_mul]
  linarith

/-- Exact Pearson–Powell–Byrd–Nocedal BFGS determinant identity:
`det(ℋ') = det(ℋ) * (yᵀ s) / (sᵀ ℋ s)`, proved via the `2 × 2` Schur complement of a
`(d + 2) × (d + 2)` block matrix. -/
public theorem bfgsHessianStep_det {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {s y : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) (hys : 0 < ⟪y, s⟫) :
    (bfgsHessianStep H s y).det = H.det * (⟪y, s⟫ / ⟪s, Matrix.toEuclideanLin H s⟫) := by
  have hs0 : s.ofLp ≠ 0 := fun h ↦ hs (WithLp.ofLp_injective 2 h)
  have ha_pos : 0 < s.ofLp ⬝ᵥ (H *ᵥ s.ofLp) := by
    simpa using hH.re_dotProduct_pos hs0
  have hb_pos : 0 < y.ofLp ⬝ᵥ s.ofLp := by
    simpa [inner_eq_dotProduct_ofLp] using hys
  have hH_symm : Hᵀ = H := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian
  let a : ℝ := s.ofLp ⬝ᵥ (H *ᵥ s.ofLp)
  let b : ℝ := y.ofLp ⬝ᵥ s.ofLp
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  let : Invertible H := Matrix.invertibleOfIsUnitDet H hH_unit
  let Hs : Fin d → ℝ := H *ᵥ s.ofLp
  let B : Matrix (Fin d) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then Hs i else y.ofLp i
  let C : Matrix (Fin 2) (Fin d) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then Hs j else -(y.ofLp j)
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then a else b)
  have hD_det : D.det = a * b := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  have hD_unit : IsUnit D.det :=
    isUnit_iff_ne_zero.mpr (by rw [hD_det]; exact mul_ne_zero ha_ne hb_ne)
  let : Invertible D := Matrix.invertibleOfIsUnitDet D hD_unit
  have hD_inv : ⅟D = Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then a⁻¹ else b⁻¹) := by
    apply invOf_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, ha_ne, hb_ne]
  have hschur22 : H - B * ⅟D * C = bfgsHessianStep H s y := by
    rw [bfgsHessianStep_eq, hD_inv]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, B, C, Hs, a, b, smul_eq_mul,
      Matrix.of_apply]
    simp
    ring
  have hHinv_Hs : ⅟H *ᵥ Hs = s.ofLp := by
    dsimp only [Hs]
    rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
  have hschur11_det : (D - C * ⅟H * B).det = b ^ 2 := by
    have h00 : (C * ⅟H * B) 0 0 = a := by
      have hrow : (C * ⅟H * B) 0 0 = Hs ⬝ᵥ (⅟H *ᵥ Hs) := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, B, C, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [hrow, hHinv_Hs, dotProduct_comm]
    have h01 : (C * ⅟H * B) 0 1 = b := by
      have hrow : (C * ⅟H * B) 0 1 = Hs ⬝ᵥ (⅟H *ᵥ y.ofLp) := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, B, C, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [hrow]
      calc Hs ⬝ᵥ (⅟H *ᵥ y.ofLp)
          = (s.ofLp ᵥ* H) ⬝ᵥ (⅟H *ᵥ y.ofLp) := by
              rw [show Hs = H *ᵥ s.ofLp from rfl, ← Matrix.vecMul_transpose, hH_symm]
        _ = s.ofLp ⬝ᵥ (H *ᵥ (⅟H *ᵥ y.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = s.ofLp ⬝ᵥ y.ofLp := by
            rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
        _ = b := dotProduct_comm s.ofLp y.ofLp
    have h10 : (C * ⅟H * B) 1 0 = -b := by
      have hrow : (C * ⅟H * B) 1 0 = (-y.ofLp) ⬝ᵥ (⅟H *ᵥ Hs) := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, B, C, Matrix.of_apply, Pi.neg_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [hrow, hHinv_Hs, neg_dotProduct]
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, D]
    rw [h00, h01, h10]
    simp
    ring
  have hdet1 : (Matrix.fromBlocks H B C D).det = H.det * (D - C * ⅟H * B).det := by
    rw [Matrix.fromBlocks_eq_of_invertible₁₁, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]
    simp only [Matrix.det_one]
    ring
  have hdet2 : (Matrix.fromBlocks H B C D).det = (H - B * ⅟D * C).det * D.det := by
    rw [Matrix.fromBlocks_eq_of_invertible₂₂, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
    simp only [Matrix.det_one]
    ring
  have heq : (bfgsHessianStep H s y).det * (a * b) = H.det * b ^ 2 := by
    rw [← hschur22, ← hD_det, ← hdet2, hdet1, hschur11_det]
  rw [inner_eq_dotProduct_ofLp, inner_toEuclideanLin]
  change (bfgsHessianStep H s y).det = H.det * (b / a)
  field_simp [ha_ne, hb_ne] at heq ⊢
  linarith

/-- Sherman–Morrison–Woodbury inverse identity: if `H` is symmetric and `H * B = 1`,
`sᵀ H s ≠ 0`, and `yᵀ s ≠ 0`, then `bfgsHessianStep H s y * bfgsInvStep B s y = 1`. -/
public theorem bfgsHessianStep_mul_bfgsInvStep {d : ℕ} {H B : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (hHB : H * B = 1) {s y : EuclideanSpace ℝ (Fin d)}
    (ha : s.ofLp ⬝ᵥ (H *ᵥ s.ofLp) ≠ 0) (hb : y.ofLp ⬝ᵥ s.ofLp ≠ 0) :
    bfgsHessianStep H s y * bfgsInvStep B s y = 1 := by
  have hH_symm : Hᵀ = H := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  let a : ℝ := s.ofLp ⬝ᵥ (H *ᵥ s.ofLp)
  let b : ℝ := y.ofLp ⬝ᵥ s.ofLp
  let ρ : ℝ := b⁻¹
  let Hs : Fin d → ℝ := H *ᵥ s.ofLp
  let V : Matrix (Fin d) (Fin d) ℝ := 1 - ρ • Matrix.vecMulVec s.ofLp y.ofLp
  let H' : Matrix (Fin d) (Fin d) ℝ :=
    H - a⁻¹ • Matrix.vecMulVec Hs Hs + ρ • Matrix.vecMulVec y.ofLp y.ofLp
  have hH'_eq : bfgsHessianStep H s y = H' := bfgsHessianStep_eq H s y
  have hB'_eq : bfgsInvStep B s y = V * B * Vᵀ + ρ • Matrix.vecMulVec s.ofLp s.ofLp :=
    bfgsInvStep_eq B s y
  rw [hH'_eq, hB'_eq]
  have h1 : H' * V = H - a⁻¹ • Matrix.vecMulVec Hs Hs := by
    have hA_mul : (H - a⁻¹ • Matrix.vecMulVec Hs Hs) *
        (ρ • Matrix.vecMulVec s.ofLp y.ofLp) = 0 := by
      rw [sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
      have hHs_dot : Hs ⬝ᵥ s.ofLp = a := dotProduct_comm Hs s.ofLp
      rw [hHs_dot, Matrix.vecMulVec_smul, smul_smul, smul_smul]
      have hcoef : a⁻¹ * ρ * a = ρ := by
        rw [mul_comm a⁻¹ ρ, mul_assoc, inv_mul_cancel₀ ha, mul_one]
      rw [hcoef]
      simp [Hs]
    have hY_mul : (ρ • Matrix.vecMulVec y.ofLp y.ofLp) * V = 0 := by
      dsimp only [V]
      rw [mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.vecMulVec_mul_vecMulVec]
      change ρ • Matrix.vecMulVec y.ofLp y.ofLp -
        ρ • (ρ • Matrix.vecMulVec y.ofLp (b • y.ofLp)) = 0
      rw [Matrix.vecMulVec_smul, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hb, mul_one,
        sub_self]
    calc H' * V
        = (H - a⁻¹ • Matrix.vecMulVec Hs Hs) * V +
            (ρ • Matrix.vecMulVec y.ofLp y.ofLp) * V := add_mul _ _ _
      _ = (H - a⁻¹ • Matrix.vecMulVec Hs Hs) * 1 -
            (H - a⁻¹ • Matrix.vecMulVec Hs Hs) * (ρ • Matrix.vecMulVec s.ofLp y.ofLp) + 0 := by
            rw [hY_mul]; dsimp only [V]; rw [mul_sub]
      _ = H - a⁻¹ • Matrix.vecMulVec Hs Hs := by rw [mul_one, hA_mul, sub_zero, add_zero]
  have h2 : (H - a⁻¹ • Matrix.vecMulVec Hs Hs) * B =
      1 - a⁻¹ • Matrix.vecMulVec Hs s.ofLp := by
    rw [sub_mul, hHB, Matrix.smul_mul, Matrix.vecMulVec_mul]
    have hHsB : Hs ᵥ* B = s.ofLp := by
      calc Hs ᵥ* B = (s.ofLp ᵥ* H) ᵥ* B := by
              rw [show Hs = H *ᵥ s.ofLp from rfl, ← Matrix.vecMul_transpose, hH_symm]
        _ = s.ofLp ᵥ* (H * B) := Matrix.vecMul_vecMul s.ofLp H B
        _ = s.ofLp := by rw [hHB, Matrix.vecMul_one]
    rw [hHsB]
  have h3 : (1 - a⁻¹ • Matrix.vecMulVec Hs s.ofLp) * Vᵀ =
      1 - ρ • Matrix.vecMulVec y.ofLp s.ofLp := by
    have hVT : Vᵀ = 1 - ρ • Matrix.vecMulVec y.ofLp s.ofLp := by
      simp [V, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
    rw [hVT, sub_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.vecMulVec_mul_vecMulVec]
    have hsy : s.ofLp ⬝ᵥ y.ofLp = b := dotProduct_comm s.ofLp y.ofLp
    rw [hsy, Matrix.vecMulVec_smul, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hb, mul_one]
    abel
  have h4 : H' * (ρ • Matrix.vecMulVec s.ofLp s.ofLp) =
      ρ • Matrix.vecMulVec y.ofLp s.ofLp := by
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec]
    have hH's : H' *ᵥ s.ofLp = y.ofLp := by
      dsimp only [H']
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
      simp only [op_smul_eq_smul]
      have hHs_dot : Hs ⬝ᵥ s.ofLp = a := dotProduct_comm Hs s.ofLp
      rw [hHs_dot, smul_smul, inv_mul_cancel₀ ha, one_smul]
      change Hs - Hs + ρ • (b • y.ofLp) = y.ofLp
      rw [sub_self, zero_add, smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [hH's]
  calc H' * (V * B * Vᵀ + ρ • Matrix.vecMulVec s.ofLp s.ofLp)
      = (H' * V) * B * Vᵀ + H' * (ρ • Matrix.vecMulVec s.ofLp s.ofLp) := by
          rw [mul_add, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (1 - ρ • Matrix.vecMulVec y.ofLp s.ofLp) + ρ • Matrix.vecMulVec y.ofLp s.ofLp := by
          rw [h1, h2, h3, h4]
    _ = 1 := sub_add_cancel _ _

/-! ### 4. Two-Loop L-BFGS Equivalence (Algorithm 1 line 6, `main.tex:330`) -/

private lemma bfgsInvStep_toEuclideanLin {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (s y q : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (bfgsInvStep B s y) q =
      let ρ := (⟪y, s⟫)⁻¹
      let α := ρ * ⟪s, q⟫
      let r' := Matrix.toEuclideanLin B (q - α • y)
      let β := ρ * ⟪y, r'⟫
      r' + (α - β) • s := by
  let ρ : ℝ := (⟪y, s⟫)⁻¹
  let α : ℝ := ρ * ⟪s, q⟫
  let r' : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin B (q - α • y)
  let β : ℝ := ρ * ⟪y, r'⟫
  have hρ_eq : (y.ofLp ⬝ᵥ s.ofLp)⁻¹ = ρ := by
    simp [ρ, inner_eq_dotProduct_ofLp]
  have hα_eq : ρ * (s.ofLp ⬝ᵥ q.ofLp) = α := by
    simp [α, inner_eq_dotProduct_ofLp]
  have hV_T : (1 - ρ • Matrix.vecMulVec s.ofLp y.ofLp)ᵀ =
      1 - ρ • Matrix.vecMulVec y.ofLp s.ofLp := by
    simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  apply WithLp.ofLp_injective
  rw [toEuclideanLin_ofLp, bfgsInvStep_eq, hρ_eq, hV_T]
  have h1 : (1 - ρ • Matrix.vecMulVec y.ofLp s.ofLp) *ᵥ q.ofLp = (q - α • y).ofLp := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul, smul_smul, hα_eq]
    rfl
  have h2 : B *ᵥ (q - α • y).ofLp = r'.ofLp := (toEuclideanLin_ofLp B (q - α • y)).symm
  have h3 : (1 - ρ • Matrix.vecMulVec s.ofLp y.ofLp) *ᵥ r'.ofLp = (r' - β • s).ofLp := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul, smul_smul]
    have hβ_eq : ρ * (y.ofLp ⬝ᵥ r'.ofLp) = β := by
      simp [β, inner_eq_dotProduct_ofLp]
    rw [hβ_eq]
    rfl
  have h4 : (ρ • Matrix.vecMulVec s.ofLp s.ofLp) *ᵥ q.ofLp = (α • s).ofLp := by
    rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul, smul_smul, hα_eq]
    rfl
  rw [Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    h1, h2, h3, h4]
  ext i
  change (r'.ofLp i - β * s.ofLp i) + α * s.ofLp i = r'.ofLp i + (α - β) * s.ofLp i
  ring

/-- The two-loop recursion `lbfgsTwoLoop B0 pairs q` computes the exact matrix-vector product
`Matrix.toEuclideanLin (lbfgsInv B0 pairs) q` (Algorithm 1 line 6, `main.tex:330`). -/
public theorem lbfgsTwoLoop_eq_lbfgsInv_mulVec {d : ℕ} (B0 : Matrix (Fin d) (Fin d) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) :
    lbfgsTwoLoop B0 pairs q = Matrix.toEuclideanLin (lbfgsInv B0 pairs) q := by
  rw [lbfgsTwoLoop_eq_rev]
  have hrev : ∀ (l : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (v : EuclideanSpace ℝ (Fin d)),
      lbfgsTwoLoopRev B0 l v = Matrix.toEuclideanLin (lbfgsInv B0 l.reverse) v := by
    intro l
    induction l with
    | nil =>
      intro v
      simp
    | cons p rest ih =>
      rcases p with ⟨s, y⟩
      intro v
      rw [List.reverse_cons, lbfgsInv_concat, lbfgsTwoLoopRev_cons, bfgsInvStep_toEuclideanLin]
      simp only [ih]
  simpa using hrev pairs.reverse q

/-! ### 5. Multi-Step L-BFGS Spectral Bounds & Lemma 1 (`main.tex:454-459`) -/

/-- Explicit lower spectral constant `θ₁ = ((d + m) * L)⁻¹` for `m`-step L-BFGS inverse
Hessian approximations (`d ≥ 1`, `0 < λ ≤ L`). -/
public noncomputable def lbfgsThetaLower (d m : ℕ) (L : ℝ) : ℝ :=
  (((d + m : ℕ) : ℝ) * L)⁻¹

/-- Explicit upper spectral constant `θ₂ = ((d + m) * L)^(d + m - 1) / λ^(d + m)` for
`m`-step L-BFGS inverse Hessian approximations (`d ≥ 1`, `0 < λ ≤ L`). -/
public noncomputable def lbfgsThetaUpper (d m : ℕ) (lam L : ℝ) : ℝ :=
  (((d + m : ℕ) : ℝ) * L) ^ (d + m - 1) / lam ^ (d + m)

private lemma lbfgs_primal_invariants {d : ℕ} (hd : 1 ≤ d) {lam L : ℝ}
    (hlam : 0 < lam) (hlamL : lam ≤ L) {H0 B0 : Matrix (Fin d) (Fin d) ℝ}
    (hH0 : SpectralBounds lam L H0) (hH0B0 : H0 * B0 = 1)
    (pairs : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hpairs : ∀ p ∈ pairs, CurvaturePairCondition lam L p.1 p.2) :
    (lbfgsHessian H0 pairs).PosDef ∧
      (lbfgsHessian H0 pairs) * (lbfgsInv B0 pairs) = 1 ∧
      (lbfgsHessian H0 pairs).trace ≤ ((d + pairs.length : ℕ) : ℝ) * L ∧
      lam ^ (d + pairs.length) / (((d + pairs.length : ℕ) : ℝ) * L) ^ pairs.length ≤
        (lbfgsHessian H0 pairs).det := by
  have hL_pos : 0 < L := lt_of_lt_of_le hlam hlamL
  induction pairs using List.reverseRecOn with
  | nil =>
    have hpd0 : H0.PosDef := spectralBounds_posDef hlam hH0
    have hH0_herm : H0.IsHermitian := hpd0.isHermitian
    have heigs := (spectralBounds_iff_eigenvalues hH0_herm).mp hH0
    have htr0 : H0.trace ≤ (d : ℝ) * L := by
      have hsum : H0.trace = ∑ i : Fin d, hH0_herm.eigenvalues i := by
        simpa using hH0_herm.trace_eq_sum_eigenvalues
      rw [hsum]
      calc ∑ i : Fin d, hH0_herm.eigenvalues i
          ≤ ∑ _i : Fin d, L := Finset.sum_le_sum fun i _ ↦ (heigs i).2
        _ = (d : ℝ) * L := by simp
    have hdet0 : lam ^ d ≤ H0.det := by
      have hprod : H0.det = ∏ i : Fin d, hH0_herm.eigenvalues i := by
        simpa using hH0_herm.det_eq_prod_eigenvalues
      rw [hprod]
      calc lam ^ d = ∏ _i : Fin d, lam := by simp
        _ ≤ ∏ i : Fin d, hH0_herm.eigenvalues i := by
          gcongr with i _
          exact (heigs i).1
    refine ⟨by simpa using hpd0, by simpa using hH0B0, ?_, ?_⟩
    · simpa using htr0
    · simpa using hdet0
  | append_singleton ps p ih =>
    rcases p with ⟨s, y⟩
    have hps_cond : ∀ q ∈ ps, CurvaturePairCondition lam L q.1 q.2 :=
      fun q hq ↦ hpairs q (List.mem_append_left _ hq)
    have hp_cond : CurvaturePairCondition lam L s y :=
      hpairs (s, y) (List.mem_append_right _ (by simp))
    rcases (curvaturePairCondition_iff.mp hp_cond) with ⟨hs, hys_lo, hy_hi⟩
    rcases ih hps_cond with ⟨hpd, hmul, htr, hdet⟩
    have hsn_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
    have hys_pos : 0 < ⟪y, s⟫ := by nlinarith
    have hpd' : (bfgsHessianStep (lbfgsHessian H0 ps) s y).PosDef :=
      bfgsHessianStep_posDef hpd hs hys_pos
    have hs0 : s.ofLp ≠ 0 := fun h ↦ hs (WithLp.ofLp_injective 2 h)
    have hsHs_pos : 0 < s.ofLp ⬝ᵥ (lbfgsHessian H0 ps *ᵥ s.ofLp) := by
      simpa using hpd.re_dotProduct_pos hs0
    have hmul' : bfgsHessianStep (lbfgsHessian H0 ps) s y *
        bfgsInvStep (lbfgsInv B0 ps) s y = 1 :=
      bfgsHessianStep_mul_bfgsInvStep hpd.isHermitian hmul
        (ne_of_gt hsHs_pos) (by simpa [inner_eq_dotProduct_ofLp] using ne_of_gt hys_pos)
    have htr' : (bfgsHessianStep (lbfgsHessian H0 ps) s y).trace ≤
        ((d + (ps.length + 1) : ℕ) : ℝ) * L := by
      have hstep := bfgsHessianStep_trace_le hpd (y := y) hs
      have hdiv : ‖y‖ ^ 2 / ⟪y, s⟫ ≤ L := (div_le_iff₀ hys_pos).mpr hy_hi
      have hcast : ((d + (ps.length + 1) : ℕ) : ℝ) * L =
          ((d + ps.length : ℕ) : ℝ) * L + L := by
        push_cast; ring
      linarith
    have hdet' : lam ^ (d + (ps.length + 1)) /
        (((d + (ps.length + 1) : ℕ) : ℝ) * L) ^ (ps.length + 1) ≤
        (bfgsHessianStep (lbfgsHessian H0 ps) s y).det := by
      rw [bfgsHessianStep_det hpd hs hys_pos]
      have hH_herm := hpd.isHermitian
      have htr_pos : 0 < ((d + ps.length : ℕ) : ℝ) * L := by
        have : (0 : ℝ) < ((d + ps.length : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        exact mul_pos this hL_pos
      have htr1_pos : 0 < ((d + (ps.length + 1) : ℕ) : ℝ) * L := by
        have : (0 : ℝ) < ((d + (ps.length + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        exact mul_pos this hL_pos
      have hM_le : ((d + ps.length : ℕ) : ℝ) * L ≤ ((d + (ps.length + 1) : ℕ) : ℝ) * L := by
        have : ((d + ps.length : ℕ) : ℝ) ≤ ((d + (ps.length + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        exact mul_le_mul_of_nonneg_right this (le_of_lt hL_pos)
      have heig_le : ∀ i, hH_herm.eigenvalues i ≤ ((d + ps.length : ℕ) : ℝ) * L := fun i ↦ by
        have hsum : (lbfgsHessian H0 ps).trace = ∑ j, hH_herm.eigenvalues j := by
          simpa using hH_herm.trace_eq_sum_eigenvalues
        have hle := Finset.single_le_sum
          (fun j _ ↦ le_of_lt (hpd.eigenvalues_pos j)) (Finset.mem_univ i)
        linarith
      have hspec_hi : SpectralBounds 0 (((d + ps.length : ℕ) : ℝ) * L) (lbfgsHessian H0 ps) :=
        (spectralBounds_iff_eigenvalues hH_herm).mpr
          fun i ↦ ⟨le_of_lt (hpd.eigenvalues_pos i), heig_le i⟩
      have hsHs_le : ⟪s, Matrix.toEuclideanLin (lbfgsHessian H0 ps) s⟫ ≤
          (((d + ps.length : ℕ) : ℝ) * L) * ‖s‖ ^ 2 :=
        (spectralBounds_quadForm hspec_hi s).2
      have hsHs_inner_pos : 0 < ⟪s, Matrix.toEuclideanLin (lbfgsHessian H0 ps) s⟫ := by
        simpa [inner_toEuclideanLin] using hsHs_pos
      have hratio_ge : lam / (((d + (ps.length + 1) : ℕ) : ℝ) * L) ≤
          ⟪y, s⟫ / ⟪s, Matrix.toEuclideanLin (lbfgsHessian H0 ps) s⟫ := by
        calc lam / (((d + (ps.length + 1) : ℕ) : ℝ) * L)
            ≤ lam / (((d + ps.length : ℕ) : ℝ) * L) :=
              div_le_div_of_nonneg_left (le_of_lt hlam) htr_pos hM_le
          _ = (lam * ‖s‖ ^ 2) / ((((d + ps.length : ℕ) : ℝ) * L) * ‖s‖ ^ 2) := by
              field_simp [ne_of_gt hsn_pos]
          _ ≤ ⟪y, s⟫ / ⟪s, Matrix.toEuclideanLin (lbfgsHessian H0 ps) s⟫ :=
              div_le_div₀ (le_of_lt hys_pos) hys_lo hsHs_inner_pos hsHs_le
      have hdet_ge : lam ^ (d + ps.length) /
          (((d + (ps.length + 1) : ℕ) : ℝ) * L) ^ ps.length ≤ (lbfgsHessian H0 ps).det := by
        refine le_trans ?_ hdet
        exact div_le_div_of_nonneg_left (pow_nonneg (le_of_lt hlam) _)
          (pow_pos htr_pos _) (pow_le_pow_left₀ (le_of_lt htr_pos) hM_le _)
      calc lam ^ (d + (ps.length + 1)) /
            (((d + (ps.length + 1) : ℕ) : ℝ) * L) ^ (ps.length + 1)
          = (lam ^ (d + ps.length) / (((d + (ps.length + 1) : ℕ) : ℝ) * L) ^ ps.length) *
              (lam / (((d + (ps.length + 1) : ℕ) : ℝ) * L)) := by
              rw [show d + (ps.length + 1) = (d + ps.length) + 1 by omega, pow_succ, pow_succ]
              ring
        _ ≤ (lbfgsHessian H0 ps).det *
              (⟪y, s⟫ / ⟪s, Matrix.toEuclideanLin (lbfgsHessian H0 ps) s⟫) :=
              mul_le_mul hdet_ge hratio_ge
                (div_nonneg (le_of_lt hlam) (le_of_lt htr1_pos))
                (le_of_lt hpd.det_pos)
    rw [lbfgsHessian_concat, lbfgsInv_concat, List.length_append, List.length_singleton]
    exact ⟨hpd', hmul', htr', hdet'⟩

/-- Core bounded-memory L-BFGS spectral theorem: for any `d ≥ 1`, memory bound `m`,
`0 < λ ≤ L`, initial `H0` with `λ I ≤ H0 ≤ L I` (`H0 * B0 = 1`), and any window `pairs` of
at most `m` curvature pairs satisfying `CurvaturePairCondition λ L`, the inverse L-BFGS matrix
`lbfgsInv B0 pairs` satisfies `θ₁ I ≤ lbfgsInv B0 pairs ≤ θ₂ I` with explicit constants
`0 < lbfgsThetaLower d m L ≤ lbfgsThetaUpper d m lam L`. -/
public theorem lbfgsInv_spectralBounds_explicit {d m : ℕ} (hd : 1 ≤ d) {lam L : ℝ}
    (hlam : 0 < lam) (hlamL : lam ≤ L) {H0 B0 : Matrix (Fin d) (Fin d) ℝ}
    (hH0 : SpectralBounds lam L H0) (hH0B0 : H0 * B0 = 1)
    (pairs : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hlen : pairs.length ≤ m)
    (hpairs : ∀ p ∈ pairs, CurvaturePairCondition lam L p.1 p.2) :
    0 < lbfgsThetaLower d m L ∧
      lbfgsThetaLower d m L ≤ lbfgsThetaUpper d m lam L ∧
      SpectralBounds (lbfgsThetaLower d m L) (lbfgsThetaUpper d m lam L) (lbfgsInv B0 pairs) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hlam hlamL
  have hdm_pos : (0 : ℝ) < ((d + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < ((d + m : ℕ) : ℝ) * L := mul_pos hdm_pos hL_pos
  have hθ₁_pos : 0 < lbfgsThetaLower d m L := inv_pos.mpr hM_pos
  have hlam_le_M : lam ≤ ((d + m : ℕ) : ℝ) * L := by
    have h1 : (1 : ℝ) ≤ ((d + m : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    nlinarith
  have hθ₁_le_θ₂ : lbfgsThetaLower d m L ≤ lbfgsThetaUpper d m lam L := by
    unfold lbfgsThetaLower lbfgsThetaUpper
    rw [inv_eq_one_div, div_le_div_iff₀ hM_pos (pow_pos hlam (d + m))]
    have hpow : lam ^ (d + m) ≤ (((d + m : ℕ) : ℝ) * L) ^ (d + m) :=
      pow_le_pow_left₀ (le_of_lt hlam) hlam_le_M (d + m)
    have hexp : (((d + m : ℕ) : ℝ) * L) ^ (d + m - 1) * (((d + m : ℕ) : ℝ) * L) =
        (((d + m : ℕ) : ℝ) * L) ^ (d + m) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    linarith
  rcases lbfgs_primal_invariants hd hlam hlamL hH0 hH0B0 pairs hpairs with
    ⟨hpd, hmul, htr, hdet⟩
  have hdp_pos : 0 < ((d + pairs.length : ℕ) : ℝ) * L :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hL_pos
  have hdp_le : ((d + pairs.length : ℕ) : ℝ) * L ≤ ((d + m : ℕ) : ℝ) * L :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_of_lt hL_pos)
  have htr_m : (lbfgsHessian H0 pairs).trace ≤ ((d + m : ℕ) : ℝ) * L := le_trans htr hdp_le
  have hdet_m : lam ^ (d + m) / (((d + m : ℕ) : ℝ) * L) ^ m ≤ (lbfgsHessian H0 pairs).det := by
    have hstep1 : lam ^ (d + m) / (((d + m : ℕ) : ℝ) * L) ^ m ≤
        lam ^ (d + pairs.length) / (((d + m : ℕ) : ℝ) * L) ^ pairs.length := by
      rw [div_le_div_iff₀ (pow_pos hM_pos m) (pow_pos hM_pos pairs.length)]
      have h1 : lam ^ (m - pairs.length) ≤ (((d + m : ℕ) : ℝ) * L) ^ (m - pairs.length) :=
        pow_le_pow_left₀ (le_of_lt hlam) hlam_le_M _
      have h2 : lam ^ (d + m) = lam ^ (d + pairs.length) * lam ^ (m - pairs.length) := by
        rw [← pow_add]; congr 1; omega
      have h3 : (((d + m : ℕ) : ℝ) * L) ^ m =
          (((d + m : ℕ) : ℝ) * L) ^ pairs.length *
            (((d + m : ℕ) : ℝ) * L) ^ (m - pairs.length) := by
        rw [← pow_add]; congr 1; omega
      rw [h2, h3]
      have hnonneg : 0 ≤ lam ^ (d + pairs.length) * (((d + m : ℕ) : ℝ) * L) ^ pairs.length :=
        by positivity
      calc lam ^ (d + pairs.length) * lam ^ (m - pairs.length) *
            (((d + m : ℕ) : ℝ) * L) ^ pairs.length
          = (lam ^ (d + pairs.length) * (((d + m : ℕ) : ℝ) * L) ^ pairs.length) *
              lam ^ (m - pairs.length) := by ring
        _ ≤ (lam ^ (d + pairs.length) * (((d + m : ℕ) : ℝ) * L) ^ pairs.length) *
              (((d + m : ℕ) : ℝ) * L) ^ (m - pairs.length) :=
            mul_le_mul_of_nonneg_left h1 hnonneg
        _ = lam ^ (d + pairs.length) *
              ((((d + m : ℕ) : ℝ) * L) ^ pairs.length *
                (((d + m : ℕ) : ℝ) * L) ^ (m - pairs.length)) := by ring
    have hstep2 : lam ^ (d + pairs.length) / (((d + m : ℕ) : ℝ) * L) ^ pairs.length ≤
        lam ^ (d + pairs.length) / (((d + pairs.length : ℕ) : ℝ) * L) ^ pairs.length :=
      div_le_div_of_nonneg_left (pow_nonneg (le_of_lt hlam) _)
        (pow_pos hdp_pos pairs.length) (pow_le_pow_left₀ (le_of_lt hdp_pos) hdp_le pairs.length)
    exact le_trans hstep1 (le_trans hstep2 hdet)
  have hdet_pos : 0 < lam ^ (d + m) / (((d + m : ℕ) : ℝ) * L) ^ m :=
    div_pos (pow_pos hlam _) (pow_pos hM_pos _)
  have hprimal_spec := spectralBounds_of_trace_det hpd hM_pos htr_m hdet_m
  have hlo_pos : 0 < (lam ^ (d + m) / (((d + m : ℕ) : ℝ) * L) ^ m) /
      (((d + m : ℕ) : ℝ) * L) ^ (d - 1) :=
    div_pos hdet_pos (pow_pos hM_pos _)
  have hinv_spec := spectralBounds_inv hlo_pos hprimal_spec
  have hinv_eq : (lbfgsHessian H0 pairs)⁻¹ = lbfgsInv B0 pairs := by
    have hunit : IsUnit (lbfgsHessian H0 pairs).det :=
      isUnit_iff_ne_zero.mpr (ne_of_gt hpd.det_pos)
    calc (lbfgsHessian H0 pairs)⁻¹
        = (lbfgsHessian H0 pairs)⁻¹ * 1 := (mul_one _).symm
      _ = (lbfgsHessian H0 pairs)⁻¹ * (lbfgsHessian H0 pairs * lbfgsInv B0 pairs) := by rw [hmul]
      _ = ((lbfgsHessian H0 pairs)⁻¹ * lbfgsHessian H0 pairs) * lbfgsInv B0 pairs :=
          (Matrix.mul_assoc _ _ _).symm
      _ = lbfgsInv B0 pairs := by rw [Matrix.nonsing_inv_mul _ hunit, one_mul]
  rw [hinv_eq] at hinv_spec
  have htheta_eq : ((lam ^ (d + m) / (((d + m : ℕ) : ℝ) * L) ^ m) /
      (((d + m : ℕ) : ℝ) * L) ^ (d - 1))⁻¹ = lbfgsThetaUpper d m lam L := by
    unfold lbfgsThetaUpper
    rw [div_div, ← pow_add, inv_div]
    congr 2
    omega
  rw [htheta_eq] at hinv_spec
  exact ⟨hθ₁_pos, hθ₁_le_θ₂, hinv_spec⟩

/-- **Lemma 1** (`main.tex:454-459`): Under Assumption 1 (`λ I ≤ ℬ_t ≤ L I`, `0 < λ ≤ L`),
for any history of non-zero steps `s_j` with `y_j = ℬ_j s_j`, memory size `m`, and initial
Hessian approximation `H0` satisfying `λ I ≤ H0 ≤ L I` (`H0 * B0 = 1`), there exist
constants `0 < θ₁ ≤ θ₂` such that every inverse L-BFGS matrix `𝐇_t` generated by Algorithm 1
(using the last `m` curvature pairs) satisfies `θ₁ I ≤ 𝐇_t ≤ θ₂ I` for all `t ∈ {0, ..., T}`
(in fact for all `t : ℕ`). -/
public theorem lemma_1_lbfgs_spectral_bounds {d m T : ℕ} (hd : 1 ≤ d) {lam L : ℝ}
    (hlam : 0 < lam) (hlamL : lam ≤ L) {H0 B0 : Matrix (Fin d) (Fin d) ℝ}
    (hH0 : SpectralBounds lam L H0) (hH0B0 : H0 * B0 = 1)
    (B : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ j, SpectralBounds lam L (B j))
    (s : ℕ → EuclideanSpace ℝ (Fin d))
    (hs : ∀ j, s j ≠ 0) :
    ∃ θ₁ θ₂ : ℝ, 0 < θ₁ ∧ θ₁ ≤ θ₂ ∧
      ∀ t ≤ T,
        let history := (List.range t).map fun j ↦ (s j, Matrix.toEuclideanLin (B j) (s j))
        SpectralBounds θ₁ θ₂ (lbfgsInv B0 (lbfgsMemoryWindow m history)) := by
  refine ⟨lbfgsThetaLower d m L, lbfgsThetaUpper d m lam L, ?_⟩
  have hpair : ∀ j, CurvaturePairCondition lam L (s j) (Matrix.toEuclideanLin (B j) (s j)) :=
    fun j ↦ (curvaturePairCondition_of_spectralBounds hlam (hB j) (hs j)).1
  have h0 := lbfgsInv_spectralBounds_explicit (m := m) hd hlam hlamL hH0 hH0B0 []
    (Nat.zero_le m) (by simp)
  refine ⟨h0.1, h0.2.1, fun t _ ↦ ?_⟩
  let history := (List.range t).map fun j ↦ (s j, Matrix.toEuclideanLin (B j) (s j))
  refine (lbfgsInv_spectralBounds_explicit (m := m) hd hlam hlamL hH0 hH0B0
    (lbfgsMemoryWindow m history) (lbfgsMemoryWindow_length_le m history) ?_).2.2
  intro p hp
  have hmem : p ∈ history := lbfgsMemoryWindow_mem hp
  rcases List.mem_map.mp hmem with ⟨j, _, rfl⟩
  exact hpair j

/-! ### 6. Lemma 2 Counterexamples & Sharp Repair (`main.tex:500-505, 788-816`) -/

private lemma cos_oneDim_hasGradientAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (w 0))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ -Real.sin (x 0))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hcomp := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hcoord
  have hclm :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ -Real.sin (x 0))) =
        (-Real.sin (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, inner_eq_dotProduct_ofLp, dotProduct]
  rw [hclm]
  exact hcomp

private lemma norm_oneDim_eq_abs (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma cos_oneDim_isSmooth :
    IsSmooth 1 (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (w 0)) := by
  rw [isSmooth_iff]
  have hgrad : ∀ w : EuclideanSpace ℝ (Fin 1),
      gradient (fun u : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (u 0)) w =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ -Real.sin (w 0)) :=
    fun w ↦ (cos_oneDim_hasGradientAt w).gradient
  refine ⟨fun w ↦ (cos_oneDim_hasGradientAt w).differentiableAt, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [hgrad x, hgrad y, dist_eq_norm, dist_eq_norm, norm_oneDim_eq_abs, norm_oneDim_eq_abs]
  simp only [PiLp.sub_apply, NNReal.coe_one, one_mul]
  have hsub : |-Real.sin (x 0) - -Real.sin (y 0)| = |Real.sin (x 0) - Real.sin (y 0)| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [hsub]
  exact Real.abs_sin_sub_sin_le (x 0) (y 0)

/-- **Counterexample 1 to literal Lemma 2** (`main.tex:500-505`): Under Assumptions 3–6 verbatim
(without a positive curvature lower bound `λ I ≤ ℬ_t` or `λ ‖s_t‖² ≤ ⟨y_t, s_t⟩`), take
`d = 1`, `f(ω) = cos(ω₀)`, `L = 1`, `f̂ = -1`, deterministic unbiased gradient (`γ = 0, η = 1`),
`ω₀ = π / 4`, `H₀ = 1`, `α = 1`, and true Hessian `ℬ₀ = (-cos(π / 4)) • 1 ≤ 1 • 1`. All of
Assumptions 3–6 hold and `s₀ ≠ 0`, yet `𝐇₁ = lbfgsInv 1 [(s₀, ℬ₀ s₀)]` is strictly negative
definite (`𝐇₁ 0 0 = -(cos(π / 4))⁻¹ < 0`), so no constants `0 < θ₁ ≤ θ₂` satisfy
`θ₁ I ≤ 𝐇₁ ≤ θ₂ I`. -/
public theorem lemma_2_counterexample_neg_curvature :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ Real.cos (w 0)
    let w0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ Real.pi / 4)
    let B0 : Matrix (Fin 1) (Fin 1) ℝ := (-Real.cos (Real.pi / 4)) • 1
    let s0 : EuclideanSpace ℝ (Fin 1) := -(gradient f w0)
    let y0 : EuclideanSpace ℝ (Fin 1) := Matrix.toEuclideanLin B0 s0
    let H1 : Matrix (Fin 1) (Fin 1) ℝ := lbfgsInv (1 : Matrix (Fin 1) (Fin 1) ℝ) [(s0, y0)]
    IsSmooth 1 f ∧
      (∀ w, (-1 : ℝ) ≤ f w) ∧
      (∀ w, pmfExpect (PMF.pure ()) (fun _ ↦ ‖gradient f w‖ ^ 2) ≤
        (0 : ℝ) ^ 2 + 1 * ‖gradient f w‖ ^ 2) ∧
      (∀ w, pmfExpectVec (PMF.pure ()) (fun _ ↦ gradient f w) = gradient f w) ∧
      B0.IsHermitian ∧
      B0 ≤ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      s0 ≠ 0 ∧
      ¬ ∃ θ₁ θ₂ : ℝ, 0 < θ₁ ∧ θ₁ ≤ θ₂ ∧ SpectralBounds θ₁ θ₂ H1 := by
  dsimp only
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have hs0_val : (-(gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (w 0))
      (WithLp.toLp 2 (fun _ ↦ Real.pi / 4)))).ofLp 0 = Real.sin (Real.pi / 4) := by
    rw [(cos_oneDim_hasGradientAt _).gradient]
    simp
  have hs0_ne : -(gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (w 0))
      (WithLp.toLp 2 (fun _ ↦ Real.pi / 4))) ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    rw [hs0_val] at h0
    simp at h0
  have hB0_herm : ((-Real.cos (Real.pi / 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian :=
    isHermitian_smul_one _
  have hB0_le : ((-Real.cos (Real.pi / 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≤
      (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_smul_one 1).sub hB0_herm) fun v ↦ ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct, Fin.sum_univ_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (v 0), hcos_pos]
  refine ⟨cos_oneDim_isSmooth, fun w ↦ Real.neg_one_le_cos (w 0), ?_, ?_, hB0_herm, hB0_le,
    hs0_ne, ?_⟩
  · intro w
    rw [pmfExpect_const]
    linarith
  · intro w
    exact pmfExpectVec_const _ _
  · rintro ⟨θ₁, θ₂, hθ₁, _, hspec⟩
    let s0 : EuclideanSpace ℝ (Fin 1) :=
      -(gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (w 0))
        (WithLp.toLp 2 (fun _ ↦ Real.pi / 4)))
    let B0 : Matrix (Fin 1) (Fin 1) ℝ := (-Real.cos (Real.pi / 4)) • 1
    let y0 : EuclideanSpace ℝ (Fin 1) := Matrix.toEuclideanLin B0 s0
    let H1 : Matrix (Fin 1) (Fin 1) ℝ := lbfgsInv (1 : Matrix (Fin 1) (Fin 1) ℝ) [(s0, y0)]
    have hy0_val : y0.ofLp 0 = -Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) := by
      change (Matrix.toEuclideanLin B0 s0).ofLp 0 = _
      rw [toEuclideanLin_ofLp]
      simp only [B0, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [hs0_val]
    have hH1_entry : H1 0 0 = -(Real.cos (Real.pi / 4))⁻¹ := by
      have h1 : H1 = bfgsInvStep 1 s0 y0 := by simp [H1]
      rw [h1, bfgsInvStep_eq]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, dotProduct,
        Fin.sum_univ_one, ↓reduceIte, smul_eq_mul]
      rw [hs0_val, hy0_val]
      have hsin_ne : Real.sin (Real.pi / 4) ≠ 0 := ne_of_gt hsin_pos
      have hcos_ne : Real.cos (Real.pi / 4) ≠ 0 := ne_of_gt hcos_pos
      field_simp [hsin_ne, hcos_ne]
      ring
    have hquad := (spectralBounds_quadForm hspec (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).1
    have hnorm1 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      rw [norm_sq_eq_dotProduct_ofLp]
      simp [dotProduct]
    have hq_val : ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
        Matrix.toEuclideanLin H1 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))⟫ =
        -(Real.cos (Real.pi / 4))⁻¹ := by
      rw [inner_toEuclideanLin]
      simp [dotProduct, Matrix.mulVec, hH1_entry]
    rw [hnorm1, hq_val, mul_one] at hquad
    have hinv_pos : 0 < (Real.cos (Real.pi / 4))⁻¹ := inv_pos.mpr hcos_pos
    linarith

/-- **Counterexample 2 to literal Lemma 2 (even for PSD empirical FIM)**: On the non-convex
`1`-smooth bounded-below function `f(ω) = 1 - cos(ω₀)` satisfying Assumptions 3–6, the
empirical FIM `ℬ(ω) = (∇ f(ω))(∇ f(ω))ᵀ = sin²(ω₀) • 1` satisfies `0 ≤ ℬ(ω) ≤ 1 • 1`
everywhere, yet for every candidate upper bound `θ₂ > 0` there is an initial point `ω₀` with
`s₀ = -∇ f(ω₀) ≠ 0` such that `𝐇₁ = lbfgsInv 1 [(s₀, ℬ(ω₀) s₀)]` violates `𝐇₁ ≤ θ₂ I`. -/
public theorem lemma_2_counterexample_fim_unbounded (θ₂ : ℝ) (hθ₂ : 0 < θ₂) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ 1 - Real.cos (w 0)
    IsSmooth 1 f ∧
      (∀ w, (0 : ℝ) ≤ f w) ∧
      ∃ w0 : EuclideanSpace ℝ (Fin 1),
        let B0 : Matrix (Fin 1) (Fin 1) ℝ :=
          Matrix.vecMulVec (gradient f w0).ofLp (gradient f w0).ofLp
        let s0 : EuclideanSpace ℝ (Fin 1) := -(gradient f w0)
        let y0 : EuclideanSpace ℝ (Fin 1) := Matrix.toEuclideanLin B0 s0
        let H1 : Matrix (Fin 1) (Fin 1) ℝ := lbfgsInv (1 : Matrix (Fin 1) (Fin 1) ℝ) [(s0, y0)]
        B0.PosSemidef ∧
          B0 ≤ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
          s0 ≠ 0 ∧
          ¬ H1 ≤ θ₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  dsimp only
  have hgrad : ∀ w : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (u 0))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin (w 0))) w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) (0 : _ →L[ℝ] ℝ) w :=
      hasFDerivAt_const (1 : ℝ) w
    have h2 := h1.sub ((hasGradientAt_iff_hasFDerivAt).mp (cos_oneDim_hasGradientAt w))
    have hclm :
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin (w 0))) =
          (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) -
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
              (WithLp.toLp 2 (fun _ : Fin 1 ↦ -Real.sin (w 0))) := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, inner_eq_dotProduct_ofLp, dotProduct]
    rw [hclm]
    exact h2
  have hsmooth : IsSmooth 1 (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) := by
    rw [isSmooth_iff]
    refine ⟨fun w ↦ (hgrad w).differentiableAt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [(hgrad x).gradient, (hgrad y).gradient, dist_eq_norm, dist_eq_norm,
      norm_oneDim_eq_abs, norm_oneDim_eq_abs]
    simp only [PiLp.sub_apply, NNReal.coe_one, one_mul]
    exact Real.abs_sin_sub_sin_le (x 0) (y 0)
  refine ⟨hsmooth, fun w ↦ by linarith [Real.cos_le_one (w 0)], ?_⟩
  let t : ℝ := min (1 / 2) (1 / (Real.sqrt θ₂ + 1))
  have ht_pos : 0 < t := by
    apply lt_min (by norm_num)
    positivity
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_lt_inv : t < (Real.sqrt θ₂)⁻¹ := by
    have hle : t ≤ 1 / (Real.sqrt θ₂ + 1) := min_le_right _ _
    have hsqrt_pos : 0 < Real.sqrt θ₂ := Real.sqrt_pos.mpr hθ₂
    have hlt : 1 / (Real.sqrt θ₂ + 1) < (Real.sqrt θ₂)⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ hsqrt_pos (by linarith)
    exact lt_of_le_of_lt hle hlt
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_gt_three])
  have hsin_lt : Real.sin t < (Real.sqrt θ₂)⁻¹ :=
    lt_of_le_of_lt (le_of_lt (Real.sin_lt ht_pos)) ht_lt_inv
  let w0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ t)
  refine ⟨w0, ?_, ?_, ?_, ?_⟩
  · simpa using Matrix.posSemidef_vecMulVec_self_star
      (gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0).ofLp
  · rw [Matrix.le_iff]
    have hpsd_herm : ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        Matrix.vecMulVec (gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0).ofLp
          (gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0).ofLp).IsHermitian :=
      (isHermitian_smul_one 1).sub
        (by simpa using (Matrix.posSemidef_vecMulVec_self_star
          (gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0).ofLp).isHermitian)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hpsd_herm fun v ↦ ?_
    rw [(hgrad w0).gradient]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct, Fin.sum_univ_one,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w0]
    have hsin_sq : Real.sin t ^ 2 ≤ 1 := by
      nlinarith [Real.sin_le_one t, Real.neg_one_le_sin t]
    nlinarith [sq_nonneg (v 0)]
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    rw [(hgrad w0).gradient] at h0
    have hsin_zero : -Real.sin t = 0 := by simpa [w0] using h0
    linarith
  · intro hle
    have hpsd := Matrix.le_iff.mp hle
    have hnonneg : 0 ≤ (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
        ((θ₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
          lbfgsInv (1 : Matrix (Fin 1) (Fin 1) ℝ)
            [(-(gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0),
              Matrix.toEuclideanLin
                (Matrix.vecMulVec
                  (gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0).ofLp
                  (gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0).ofLp)
                (-(gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0)))]) *ᵥ
          (fun _ : Fin 1 ↦ (1 : ℝ))) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    have hsin_ne : Real.sin t ≠ 0 := ne_of_gt hsin_pos
    have hcalc : lbfgsInv (1 : Matrix (Fin 1) (Fin 1) ℝ)
        [(-(gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0),
          Matrix.toEuclideanLin
            (Matrix.vecMulVec
              (gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0).ofLp
              (gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0).ofLp)
            (-(gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (w 0)) w0)))] 0 0 =
        (Real.sin t ^ 2)⁻¹ := by
      rw [lbfgsInv_cons, lbfgsInv_nil, bfgsInvStep_eq]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, dotProduct,
        Fin.sum_univ_one, ↓reduceIte, smul_eq_mul, toEuclideanLin_ofLp, Matrix.mulVec]
      rw [(hgrad w0).gradient]
      simp only [w0, WithLp.ofLp_neg, Pi.neg_apply]
      field_simp [hsin_ne]
      ring
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, one_mul] at hnonneg
    rw [hcalc] at hnonneg
    have hsin_sq_lt : Real.sin t ^ 2 < θ₂⁻¹ := by
      have hsq : Real.sin t ^ 2 < ((Real.sqrt θ₂)⁻¹) ^ 2 :=
        sq_lt_sq' (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr hθ₂)]) hsin_lt
      rwa [inv_pow, Real.sq_sqrt (le_of_lt hθ₂)] at hsq
    have hinv_gt : θ₂ < (Real.sin t ^ 2)⁻¹ := by
      rw [← one_div, lt_div_iff₀ (sq_pos_of_pos hsin_pos)]
      have hmul := mul_lt_mul_of_pos_left hsin_sq_lt hθ₂
      rwa [mul_inv_cancel₀ (ne_of_gt hθ₂)] at hmul
    linarith

/-- **Repaired Lemma 2** (`main.tex:500-505, 788-816`): Restoring the positive curvature lower
bound `λ ‖s_j‖² ≤ ⟨y_j, s_j⟩` (`λ > 0`, explicitly assumed at `main.tex:800` in the paper's
proof of Lemma 2 and ensured in non-convex L-BFGS by cautious updating, Powell damping, or
`λ I` regularization) alongside the upper bound `‖y_j‖² ≤ L ⟨y_j, s_j⟩` from Assumption 3,
there exist explicit constants `0 < θ₁ ≤ θ₂` independent of `T` such that the inverse L-BFGS
matrices `𝐇_t` generated by Algorithm 1 satisfy `θ₁ I ≤ 𝐇_t ≤ θ₂ I` for all `t : ℕ`. -/
public theorem lemma_2_repaired {d m : ℕ} (hd : 1 ≤ d) {lam L : ℝ}
    (hlam : 0 < lam) (hlamL : lam ≤ L) {H0 B0 : Matrix (Fin d) (Fin d) ℝ}
    (hH0 : SpectralBounds lam L H0) (hH0B0 : H0 * B0 = 1)
    (s y : ℕ → EuclideanSpace ℝ (Fin d))
    (hpairs : ∀ j, CurvaturePairCondition lam L (s j) (y j)) :
    ∃ θ₁ θ₂ : ℝ, 0 < θ₁ ∧ θ₁ ≤ θ₂ ∧
      ∀ t : ℕ,
        let history := (List.range t).map fun j ↦ (s j, y j)
        SpectralBounds θ₁ θ₂ (lbfgsInv B0 (lbfgsMemoryWindow m history)) := by
  refine ⟨lbfgsThetaLower d m L, lbfgsThetaUpper d m lam L, ?_⟩
  have h0 := lbfgsInv_spectralBounds_explicit (m := m) hd hlam hlamL hH0 hH0B0 []
    (Nat.zero_le m) (by simp)
  refine ⟨h0.1, h0.2.1, fun t ↦ ?_⟩
  let history := (List.range t).map fun j ↦ (s j, y j)
  refine (lbfgsInv_spectralBounds_explicit (m := m) hd hlam hlamL hH0 hH0B0
    (lbfgsMemoryWindow m history) (lbfgsMemoryWindow_length_le m history) ?_).2.2
  intro p hp
  have hmem : p ∈ history := lbfgsMemoryWindow_mem hp
  rcases List.mem_map.mp hmem with ⟨j, _, rfl⟩
  exact hpairs j

end Papers.arxiv_2110_07567

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bogoya, S. M. Grudsky, M. Mazza, S.
   Serra-Capizzano, "On the extreme eigenvalues and asymptotic conditioning of a class of
   Toeplitz matrix-sequences arising from fractional problems", arXiv:2112.02685,
   https://arxiv.org/abs/2112.02685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Toeplitz.Matrix
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2112_02685.Defs
public import Papers.arxiv_2112_02685.Preliminaries

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extreme Eigenvalue Asymptotics for Fractional Distributed-Order Toeplitz Matrices

This module formalizes the extreme eigenvalue analysis of Section 3 of Bogoya, Grudsky, Mazza,
and Serra-Capizzano (`arXiv:2112.02685`), under standard Lean axioms:
- Two-sided `~ h^2` asymptotics for the quadratic reference symbol `η(θ) = θ^2` via comparison
  with the discrete 1D Dirichlet Laplacian `2 - 2 cos θ` (`Matrix.poissonTridiag n`,
  `isHermitian_poissonTridiag`).
- Lemma `lm:Rnj`: Loewner comparison `h^α T_n(|θ|^{2-α}) ≤ T_n(η) + R_{n,α}` with real symmetric
  positive semidefinite remainder `R_{n,α} = T_n(ψ_{n,α})` and spectral-radius / operator-norm
  bound `ρ(R_{n,α}) = ‖R_{n,α}‖_2 ≤ α / (3 π n^2 (3 - α))`.
- Lemma `lm:Mnq`: averaged Loewner and minimum eigenvalue bounds for `M_{n,q}`, together with
  two-sided `~ h^2` bounds for both the right-hand side and `λ_min(M_{n,q})`.
- Theorem 3.3 and headline asymptotic `λ_min(T_n(\hat{F}_n)) ~ h`: specialization to `q = n`,
  `α_j = jh`, `M_n = h T_n(\hat{F}_n)`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace

namespace Papers.arxiv_2112_02685

/-! ### 1. Reference Quadratic Symbol `η(θ) = θ^2` Asymptotics -/

private lemma fourierCoeff1D_exp_I_mul (m k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * θ)) k =
      if k = m then 1 else 0 := by
  rw [MeasureTheory.fourierCoeff1D_def]
  have hcomb : (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * θ) *
      Complex.exp (-Complex.I * (k : ℂ) * θ)) =
      fun θ : ℝ ↦ Complex.exp (-Complex.I * (((k - m : ℤ) : ℂ)) * θ) := by
    ext θ; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hcomb, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hkm
  · subst hkm
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul, mul_one]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [show ((Real.pi + Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; ring,
      inv_mul_cancel₀ h2pi]
  · let c : ℂ := -Complex.I * (((k - m : ℤ) : ℂ))
    have hc : c ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hkm))
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * t)) (Complex.exp (c * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := ((Complex.hasDerivAt_exp _).comp x h1).const_mul c⁻¹
      rwa [show c⁻¹ * (Complex.exp (c * (x : ℂ)) * c) = Complex.exp (c * (x : ℂ)) by
        field_simp [hc]] at h2
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * t)) volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_eq : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-(k - m), by simp only [c]; push_cast; ring⟩
    rw [hexp_eq, sub_self, mul_zero]

private lemma fourierCoeff1D_two_sub_two_cos (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ : ℝ ↦ ((2 - 2 * Real.cos θ : ℝ) : ℂ)) k =
      if k = 0 then 2 else if k = 1 ∨ k = -1 then -1 else 0 := by
  have hfun : (fun θ : ℝ ↦ ((2 - 2 * Real.cos θ : ℝ) : ℂ)) =
      fun θ : ℝ ↦ (2 : ℂ) * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * θ) -
        (Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * θ) +
          Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * θ)) := by
    ext θ; push_cast; rw [Complex.cos]
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_neg]
    rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring,
      show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring]
    ring
  have hint (m : ℤ) : IntegrableOn (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * θ))
      (Set.Icc (-Real.pi) Real.pi) volume :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.integrableOn_Icc
  have hint_l : IntegrableOn (fun θ : ℝ ↦ (2 : ℂ) * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * θ))
      (Set.Icc (-Real.pi) Real.pi) volume := (hint 0).const_mul 2
  have hint_r : IntegrableOn (fun θ : ℝ ↦ Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * θ) +
      Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * θ))
      (Set.Icc (-Real.pi) Real.pi) volume := (hint 1).add (hint (-1))
  rw [hfun, fourierCoeff1D_sub hint_l hint_r, fourierCoeff1D_smul,
    fourierCoeff1D_add (hint 1) (hint (-1)), fourierCoeff1D_exp_I_mul 0 k,
    fourierCoeff1D_exp_I_mul 1 k, fourierCoeff1D_exp_I_mul (-1) k]
  by_cases h0 : k = 0
  · subst h0; norm_num
  · by_cases h1 : k = 1
    · subst h1; norm_num
    · by_cases hm1 : k = -1
      · subst hm1; norm_num
      · simp [h0, h1, hm1]

/-- The 1D Toeplitz matrix of `2 - 2 cos θ` is the complexified symmetric tridiagonal Dirichlet
Laplacian `Matrix.poissonTridiag n`. -/
theorem toeplitz1D_two_sub_two_cos_eq_poissonTridiag (n : ℕ) :
    Matrix.toeplitz1D n (fun θ ↦ ((2 - 2 * Real.cos θ : ℝ) : ℂ)) =
      (Matrix.poissonTridiag n).map Complex.ofReal := by
  ext s t
  simp only [Matrix.toeplitz1D_apply, Matrix.map_apply, Matrix.poissonTridiag_apply,
    fourierCoeff1D_two_sub_two_cos]
  by_cases hst : s.1 = t.1
  · simp [hst]
  · by_cases hadj : s.1 + 1 = t.1 ∨ t.1 + 1 = s.1
    · have h0 : (s.1 : ℤ) - (t.1 : ℤ) ≠ 0 := by omega
      have h1 : (s.1 : ℤ) - (t.1 : ℤ) = 1 ∨ (s.1 : ℤ) - (t.1 : ℤ) = -1 := by omega
      simp [hst, hadj, h0, h1]
    · have h0 : (s.1 : ℤ) - (t.1 : ℤ) ≠ 0 := by omega
      have h1 : (s.1 : ℤ) - (t.1 : ℤ) ≠ 1 := by omega
      have hm1 : (s.1 : ℤ) - (t.1 : ℤ) ≠ -1 := by omega
      simp [hst, hadj, h0, h1, hm1]

/-- Coercing a real symmetric matrix to `ℂ` preserves Hermiticity. -/
theorem isHermitian_map_ofReal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (A.map Complex.ofReal).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (hA.apply s t)

private lemma re_inner_map_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℂ (Fin n)) :
    RCLike.re ⟪v, (A.map Complex.ofReal).toEuclideanLin v⟫_ℂ =
      (fun s ↦ (v s).re) ⬝ᵥ (A *ᵥ fun s ↦ (v s).re) +
        (fun s ↦ (v s).im) ⬝ᵥ (A *ᵥ fun s ↦ (v s).im) := by
  have hinner : ⟪v, (A.map Complex.ofReal).toEuclideanLin v⟫_ℂ =
      ∑ s : Fin n, ∑ t : Fin n, star (v s) * ((A s t : ℂ) * v t) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hlin : ((A.map Complex.ofReal).toEuclideanLin v).ofLp =
        (A.map Complex.ofReal) *ᵥ v.ofLp := rfl
    rw [hlin]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hinner, RCLike.re_to_complex, Complex.re_sum]
  simp only [Complex.re_sum, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Coercing a real Hermitian matrix to `ℂ` preserves `minEigenvalue`. -/
theorem minEigenvalue_map_ofReal {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (isHermitian_map_ofReal hA).minEigenvalue = hA.minEigenvalue := by
  let hAc := isHermitian_map_ofReal hA
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    let v : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis i₀
    let vc : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun s ↦ (v s : ℂ))
    have hsq_v : ∑ s : Fin n, v s ^ 2 = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq v
      rw [hA.eigenvectorBasis.orthonormal.1 i₀, one_pow] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by simpa only [dotProduct, sq] using hsq_v
    have hnorm_vc : ‖vc‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [vc, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hsq_v
    have hquad_vc : RCLike.re ⟪vc, (A.map Complex.ofReal).toEuclideanLin vc⟫_ℂ =
        hA.minEigenvalue := by
      rw [re_inner_map_ofReal A vc, show (fun s ↦ (vc s).re) = v.ofLp by ext s; simp [vc],
        show (fun s ↦ (vc s).im) = 0 by ext s; simp [vc], Matrix.mulVec_zero, dotProduct_zero,
        add_zero, hA.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hv_dot, mul_one,
        hi₀]
    have hle := hAc.minEigenvalue_mul_norm_sq_le_re_inner vc
    rwa [hnorm_vc, mul_one, hquad_vc] at hle
  · obtain ⟨i₀, hi₀⟩ := hAc.isLeast_range_eigenvalues_minEigenvalue.1
    let vc : EuclideanSpace ℂ (Fin n) := hAc.eigenvectorBasis i₀
    have hnorm_vc : ‖vc‖ = 1 := hAc.eigenvectorBasis.orthonormal.1 i₀
    let u : Fin n → ℝ := fun s ↦ (vc s).re
    let w : Fin n → ℝ := fun s ↦ (vc s).im
    have huv : u ⬝ᵥ u + w ⬝ᵥ w = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq vc
      rw [hnorm_vc, one_pow] at hsq
      simp only [dotProduct, u, w, ← Finset.sum_add_distrib]
      rw [hsq]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Complex.sq_norm, Complex.normSq_apply]
    have hquad : RCLike.re ⟪vc, (A.map Complex.ofReal).toEuclideanLin vc⟫_ℂ =
        hAc.minEigenvalue := by
      have heig : (A.map Complex.ofReal).toEuclideanLin vc = (hAc.eigenvalues i₀ : ℂ) • vc := by
        ext s; exact congrFun (hAc.mulVec_eigenvectorBasis i₀) s
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm_vc, RCLike.ofReal_one,
        one_pow, mul_one, RCLike.re_to_complex, Complex.ofReal_re, hi₀]
    have hre : hAc.minEigenvalue = u ⬝ᵥ (A *ᵥ u) + w ⬝ᵥ (A *ᵥ w) := by
      simpa only [hquad, u, w] using re_inner_map_ofReal A vc
    calc hA.minEigenvalue
        = hA.minEigenvalue * (u ⬝ᵥ u + w ⬝ᵥ w) := by rw [huv, mul_one]
      _ = hA.minEigenvalue * (u ⬝ᵥ u) + hA.minEigenvalue * (w ⬝ᵥ w) := by ring
      _ ≤ u ⬝ᵥ (A *ᵥ u) + w ⬝ᵥ (A *ᵥ w) :=
          add_le_add (hA.minEigenvalue_mul_dotProduct_le u) (hA.minEigenvalue_mul_dotProduct_le w)
      _ = hAc.minEigenvalue := hre.symm

/-- Trigonometric identity `2 - 2 cos θ = 4 sin^2(θ / 2)`. -/
theorem two_sub_two_cos_eq_four_mul_sin_sq (θ : ℝ) :
    2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2 := by
  conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, Real.cos_sq']
  ring

/-- `Matrix.poissonTridiag n` is Hermitian. -/
theorem isHermitian_poissonTridiag (n : ℕ) : (Matrix.poissonTridiag n).IsHermitian :=
  Matrix.isSymm_poissonTridiag n

/-- Exact minimum eigenvalue of the `n × n` symmetric tridiagonal Dirichlet Laplacian
`Matrix.poissonTridiag n`. -/
theorem minEigenvalue_poissonTridiag (n : ℕ) [NeZero n] :
    (isHermitian_poissonTridiag n).minEigenvalue =
      2 - 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ∧
    (isHermitian_poissonTridiag n).minEigenvalue =
      4 * Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) ^ 2 := by
  let hP := isHermitian_poissonTridiag n
  let k₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hlam0_le : ∀ k : Fin n, Matrix.poissonTridiagEig n k₀ ≤ Matrix.poissonTridiagEig n k := by
    intro k
    rw [Matrix.poissonTridiagEig_eq_two_sub_two_cos, Matrix.poissonTridiagEig_eq_two_sub_two_cos]
    have hanti : Real.cos (((k.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)) ≤
        Real.cos (((k₀.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)) := by
      refine Real.strictAntiOn_cos.antitoneOn ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_
      · rw [div_le_iff₀ (by positivity)]
        have hk0 : (k₀.1 : ℝ) + 1 = 1 := by simp [k₀]
        nlinarith [Real.pi_pos]
      · rw [div_le_iff₀ (by positivity)]
        have hk_le : (k.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.isLt.le
        nlinarith [Real.pi_pos]
      · refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (k₀.1 : ℝ) ≤ (k.1 : ℝ) := by simp [k₀]
        nlinarith [Real.pi_pos]
    linarith
  have hsin_eq : hP.minEigenvalue = Matrix.poissonTridiagEig n k₀ := by
    apply le_antisymm
    · let u := Matrix.discreteSineMode n k₀
      have hu_pos : 0 < u ⬝ᵥ u := by rw [Matrix.dotProduct_discreteSineMode_self]; positivity
      have hbound := hP.minEigenvalue_mul_dotProduct_le u
      rw [Matrix.mulVec_poissonTridiag_discreteSineMode, ← Matrix.poissonTridiagEig_def,
        dotProduct_smul, smul_eq_mul] at hbound
      exact le_of_mul_le_mul_right hbound hu_pos
    · obtain ⟨i₀, hi₀⟩ := hP.isLeast_range_eigenvalues_minEigenvalue.1
      let v : EuclideanSpace ℝ (Fin n) := hP.eigenvectorBasis i₀
      have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq v
        rw [hP.eigenvectorBasis.orthonormal.1 i₀, one_pow] at hsq
        simp only [dotProduct, Real.norm_eq_abs, sq_abs] at hsq ⊢
        simpa only [sq] using hsq.symm
      have hv_quad : v.ofLp ⬝ᵥ (Matrix.poissonTridiag n *ᵥ v.ofLp) = hP.minEigenvalue := by
        rw [hP.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, hi₀]
      let S := Matrix.dstOneMatrix n
      have hS_symm : Sᵀ = S := Matrix.isSymm_dstOneMatrix n
      let y : Fin n → ℝ := S *ᵥ v.ofLp
      have hy_dot : y ⬝ᵥ y = 1 := by
        rw [show y ⬝ᵥ y = (v.ofLp ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ v.ofLp) by rw [Matrix.vecMul_transpose],
          Matrix.dotProduct_mulVec, hS_symm, Matrix.vecMul_vecMul,
          Matrix.dstOneMatrix_mul_self, Matrix.vecMul_one, hv_dot]
      have hquad_diag : v.ofLp ⬝ᵥ (Matrix.poissonTridiag n *ᵥ v.ofLp) =
          ∑ k : Fin n, Matrix.poissonTridiagEig n k * (y k * y k) := by
        rw [Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal n]
        change v.ofLp ⬝ᵥ ((S * Matrix.diagonal (Matrix.poissonTridiagEig n) * S) *ᵥ v.ofLp) = _
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← hS_symm, Matrix.vecMul_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal, y]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hS_symm]; ring
      rw [← hv_quad, hquad_diag]
      calc Matrix.poissonTridiagEig n k₀
          = ∑ k : Fin n, Matrix.poissonTridiagEig n k₀ * (y k * y k) := by
            rw [← Finset.mul_sum]
            change Matrix.poissonTridiagEig n k₀ = Matrix.poissonTridiagEig n k₀ * (y ⬝ᵥ y)
            rw [hy_dot, mul_one]
        _ ≤ ∑ k : Fin n, Matrix.poissonTridiagEig n k * (y k * y k) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (hlam0_le k) (mul_self_nonneg (y k))
  refine ⟨?_, ?_⟩
  · rw [hsin_eq, Matrix.poissonTridiagEig_eq_two_sub_two_cos]; simp [k₀]
  · rw [hsin_eq, Matrix.poissonTridiagEig_def]; simp [k₀]

/-- Two-sided `~ h^2` asymptotic bounds for the minimum eigenvalue of `T_n(η)` with `η(θ) = θ^2`. -/
theorem minEigenvalue_toeplitz1D_etaSymbol_bounds (n : ℕ) [NeZero n] :
    stepSize n ^ 2 ≤ (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue ∧
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue ≤
        (Real.pi ^ 4 / 4) * stepSize n ^ 2 := by
  let lap : ℝ → ℝ := fun θ ↦ 2 - 2 * Real.cos θ
  have hlap_int : IntegrableOn lap (Set.Icc (-Real.pi) Real.pi) volume :=
    (continuous_const.sub (continuous_const.mul Real.continuous_cos)).continuousOn.integrableOn_Icc
  have hlap_le_eta : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, lap θ ≤ etaSymbol θ := fun θ _ ↦ by
    dsimp only [lap]; rw [two_sub_two_cos_eq_four_mul_sin_sq, etaSymbol_apply]
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
    linarith
  have heta_le_lap : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      etaSymbol θ ≤ (Real.pi ^ 2 / 4) * lap θ := fun θ hθ ↦ by
    dsimp only [lap]; rw [etaSymbol_apply, ← Real.cos_abs θ, two_sub_two_cos_eq_four_mul_sin_sq]
    have hmul := Real.mul_le_sin (div_nonneg (abs_nonneg θ) (by norm_num))
      (div_le_div_of_nonneg_right (abs_le.mpr hθ) (by norm_num))
    have hsq : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hmul 2
      rwa [show (2 / Real.pi) * (|θ| / 2) = |θ| / Real.pi by ring, div_pow, sq_abs] at h
    have hmul_pi := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ Real.pi ^ 2)
    have hcancel : Real.pi ^ 2 * (θ ^ 2 / Real.pi ^ 2) = θ ^ 2 := by
      field_simp [pow_ne_zero 2 Real.pi_ne_zero]
    linarith
  have hlo_mat :
      Matrix.toeplitz1D n (fun θ ↦ (lap θ : ℂ)) ≤ Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) :=
    toeplitz1D_le_toeplitz1D_of_ae_le n hlap_int integrableOn_etaSymbol
      ((ae_restrict_mem measurableSet_Icc).mono hlap_le_eta)
  have hhi_mat :
      Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) ≤
        ((Real.pi ^ 2 / 4 : ℝ) : ℂ) • Matrix.toeplitz1D n (fun θ ↦ (lap θ : ℂ)) := by
    have h1 := toeplitz1D_le_toeplitz1D_of_ae_le n integrableOn_etaSymbol
      (hlap_int.const_mul (Real.pi ^ 2 / 4))
      ((ae_restrict_mem measurableSet_Icc).mono heta_le_lap)
    rwa [show Matrix.toeplitz1D n (fun θ ↦ (((Real.pi ^ 2 / 4) * lap θ : ℝ) : ℂ)) =
        ((Real.pi ^ 2 / 4 : ℝ) : ℂ) • Matrix.toeplitz1D n (fun θ ↦ (lap θ : ℂ)) by
      rw [← toeplitz1D_smul]; congr 1; ext θ; push_cast; rfl] at h1
  have hlap_eig : (isHermitian_toeplitz1D_ofReal n lap).minEigenvalue =
      4 * Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) ^ 2 := by
    rw [Matrix.IsHermitian.minEigenvalue_congr (toeplitz1D_two_sub_two_cos_eq_poissonTridiag n)
      (isHermitian_toeplitz1D_ofReal n lap) (isHermitian_map_ofReal (isHermitian_poissonTridiag n)),
      minEigenvalue_map_ofReal (isHermitian_poissonTridiag n), (minEigenvalue_poissonTridiag n).2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hx_nonneg : 0 ≤ Real.pi / (2 * ((n : ℝ) + 1)) := by positivity
  have hx_le : Real.pi / (2 * ((n : ℝ) + 1)) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hlo_lap : stepSize n ^ 2 ≤ (isHermitian_toeplitz1D_ofReal n lap).minEigenvalue := by
    rw [hlap_eig, stepSize_def]
    have hsin_lo := Real.mul_le_sin hx_nonneg hx_le
    rw [show (2 / Real.pi) * (Real.pi / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) by
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hden]] at hsin_lo
    have hsq := pow_le_pow_left₀ (by positivity) hsin_lo 2
    have hcmp : (1 / (n : ℝ)) ^ 2 ≤ 4 * (1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [div_pow, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hhi_lap : (isHermitian_toeplitz1D_ofReal n lap).minEigenvalue ≤
      Real.pi ^ 2 * stepSize n ^ 2 := by
    rw [hlap_eig, stepSize_def]
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx_nonneg (hx_le.trans (by linarith [Real.pi_pos]))
    have hsq := pow_le_pow_left₀ hsin_nonneg (Real.sin_le hx_nonneg) 2
    have h4 : 4 * (Real.pi / (2 * ((n : ℝ) + 1))) ^ 2 = Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 := by
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden]; ring
    have hcmp : Real.pi ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 * (1 / (n : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, mul_one_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    linarith
  refine ⟨le_trans hlo_lap (minEigenvalue_le_of_loewner _ _ hlo_mat), ?_⟩
  have hupper := minEigenvalue_le_of_loewner (isHermitian_toeplitz1D_ofReal n etaSymbol)
    (isHermitian_smul_real (isHermitian_toeplitz1D_ofReal n lap) (Real.pi ^ 2 / 4)) hhi_mat
  rw [minEigenvalue_smul_real (isHermitian_toeplitz1D_ofReal n lap) (by positivity)] at hupper
  have hmul := mul_le_mul_of_nonneg_left hhi_lap (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 4)
  nlinarith

/-! ### 2. Lemma 3.1 (`lm:Rnj`): Remainder Symbol and Operator-Norm Bound -/

/-- Pointwise inequality `|θ|^{2-α} h^α ≤ θ^2 + ψ_{n,α}(θ)` for `α ∈ [0, 1]`
(used in `lm:Rnj`). -/
theorem powerSymbol_mul_stepSize_rpow_le_etaSymbol_add_psiSymbol (n : ℕ) [NeZero n]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    powerSymbol α θ * stepSize n ^ α ≤ etaSymbol θ + psiSymbol n α θ := by
  rw [powerSymbol_apply, etaSymbol_apply, psiSymbol_apply]
  by_cases hθ : θ ∈ Set.Icc (-stepSize n) (stepSize n)
  · rw [Set.indicator_of_mem hθ, sq_abs]; linarith
  · rw [Set.indicator_of_notMem hθ, add_zero]
    have hgt : stepSize n < |θ| := by
      by_contra hle; push Not at hle; exact hθ (abs_le.mp hle)
    have hmul := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (stepSize_pos n).le hgt.le hα.1) (Real.rpow_nonneg (abs_nonneg θ) (2 - α))
    have hadd : |θ| ^ (2 - α) * |θ| ^ α = θ ^ 2 := by
      rw [← Real.rpow_add (lt_trans (stepSize_pos n) hgt),
        show (2 - α) + α = (2 : ℝ) by ring, Real.rpow_two, sq_abs]
    linarith

private lemma integral_psiSymbol (n : ℕ) [NeZero n] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, psiSymbol n α θ =
      2 * α / (3 * (n : ℝ) ^ 3 * (3 - α)) := by
  let h := stepSize n
  have hh_pos : 0 < h := stepSize_pos n
  have hh_lt : h < Real.pi := stepSize_lt_pi n
  have hsub : Set.Icc (-h) h ⊆ Set.Icc (-Real.pi) Real.pi := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let F : ℝ → ℝ := fun t ↦ |t| ^ (2 - α) * h ^ α - |t| ^ 2
  have hF_cont : Continuous F :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith [hα.2])).mul continuous_const).sub
      (continuous_abs.pow 2)
  rw [psiSymbol_def, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -h ≤ h),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (-h) 0) (hF_cont.intervalIntegrable 0 h)]
  have hneg_eq : ∫ θ in (-h)..0, F θ = ∫ θ in (0 : ℝ)..h, F θ := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := h) F
    simp only [neg_zero, show ∀ t, F (-t) = F t from fun t ↦ by simp [F]] at hcomp
    exact hcomp.symm
  rw [hneg_eq, ← two_mul, intervalIntegral.integral_congr (g := fun θ ↦ θ ^ (2 - α) * h ^ α - θ ^ 2)
    fun θ hθ ↦ by rw [Set.uIcc_of_le hh_pos.le] at hθ; simp only [F, abs_of_nonneg hθ.1]]
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ θ ^ (2 - α) * h ^ α) volume 0 h :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith [hα.2])).mul
      continuousOn_const).intervalIntegrable_of_Icc hh_pos.le
  rw [intervalIntegral.integral_sub hint1 ((continuous_pow 2).intervalIntegrable 0 h),
    intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith [hα.2])), integral_pow,
    Real.zero_rpow (by linarith [hα.2]), show (0 : ℝ) ^ (2 + 1) = 0 by norm_num,
    sub_zero, sub_zero]
  have hrpow_mul : h ^ ((2 - α) + 1) * h ^ α = h ^ (3 : ℕ) := by
    rw [← Real.rpow_add hh_pos, show (2 - α) + 1 + α = ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [div_mul_eq_mul_div, hrpow_mul, show (2 - α) + 1 = 3 - α by ring,
    show h = 1 / (n : ℝ) from stepSize_def n, div_pow, one_pow]
  have h3a : (3 : ℝ) - α ≠ 0 := by linarith [hα.2]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [h3a, hn_ne]
  ring

/-- Uniform Fourier-coefficient bound for `ψ_{n,α}` (`lm:Rnj`):
`|a_k(ψ_{n,α})| ≤ α / (3 π n^3 (3 - α))`. -/
theorem norm_fourierCoeff1D_psiSymbol_le (n : ℕ) [NeZero n] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    ‖MeasureTheory.fourierCoeff1D (fun θ ↦ (psiSymbol n α θ : ℂ)) k‖ ≤
      α / (3 * Real.pi * (n : ℝ) ^ 3 * (3 - α)) := by
  rw [MeasureTheory.fourierCoeff1D_def, norm_mul,
    show ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]]
  have hint_le :
      ‖∫ θ in Set.Icc (-Real.pi) Real.pi,
        (psiSymbol n α θ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * θ)‖ ≤
      ∫ θ in Set.Icc (-Real.pi) Real.pi, psiSymbol n α θ := by
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_))
    dsimp only
    have hexp : ‖Complex.exp (-Complex.I * (k : ℂ) * θ)‖ = 1 := by
      rw [show -Complex.I * (k : ℂ) * θ = ((-(k * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (psiSymbol_nonneg n hα θ)]
  have hbound := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
  rw [integral_psiSymbol n hα] at hbound
  refine hbound.trans_eq ?_
  have h3a : (3 : ℝ) - α ≠ 0 := by linarith [hα.2]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [Real.pi_ne_zero, h3a, hn_ne]

/-- The remainder matrix `R_{n,α}` is Hermitian. -/
theorem isHermitian_remainderMatrix (n : ℕ) (α : ℝ) : (remainderMatrix n α).IsHermitian := by
  rw [remainderMatrix_def]
  exact isHermitian_toeplitz1D_ofReal n (psiSymbol n α)

/-- Remainder comparison (`lm:Rnj`): for `n ≥ 1` and `α ∈ [0, 1]`,
`h^α T_n(|θ|^{2-α}) ≤ T_n(η) + R_{n,α}` with real symmetric positive semidefinite `R_{n,α}`
satisfying `ρ(R_{n,α}) = ‖R_{n,α}‖_2 ≤ α / (3 π n^2 (3 - α))`. -/
theorem lemma_Rnj (n : ℕ) [NeZero n] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (((stepSize n ^ α : ℝ) : ℂ) • Matrix.toeplitz1D n (fun θ ↦ (powerSymbol α θ : ℂ)) ≤
      Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) + remainderMatrix n α) ∧
    (remainderMatrix n α = (remainderMatrixReal n α).map Complex.ofReal ∧
      (remainderMatrixReal n α).IsSymm ∧
      (remainderMatrix n α).PosSemidef) ∧
    ((spectralRadius ℂ (remainderMatrix n α)).toReal = ‖remainderMatrix n α‖ ∧
      ‖remainderMatrix n α‖ ≤ α / (3 * Real.pi * (n : ℝ) ^ 2 * (3 - α))) := by
  have hα2 : α ≤ 2 := hα.2.trans (by norm_num)
  have hloew :
      ((stepSize n ^ α : ℝ) : ℂ) • Matrix.toeplitz1D n (fun θ ↦ (powerSymbol α θ : ℂ)) ≤
        Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) + remainderMatrix n α := by
    have hadd_int : IntegrableOn (fun θ ↦ etaSymbol θ + psiSymbol n α θ)
        (Set.Icc (-Real.pi) Real.pi) volume :=
      integrableOn_etaSymbol.add (integrableOn_psiSymbol n hα2)
    have h1 := toeplitz1D_le_toeplitz1D_of_ae_le n
      ((integrableOn_powerSymbol hα2).mul_const (stepSize n ^ α)) hadd_int
      (Filter.Eventually.of_forall (powerSymbol_mul_stepSize_rpow_le_etaSymbol_add_psiSymbol n hα))
    have hlhs : Matrix.toeplitz1D n (fun θ ↦ ((powerSymbol α θ * stepSize n ^ α : ℝ) : ℂ)) =
        ((stepSize n ^ α : ℝ) : ℂ) • Matrix.toeplitz1D n (fun θ ↦ (powerSymbol α θ : ℂ)) := by
      rw [← toeplitz1D_smul]; congr 1; ext θ; push_cast; ring
    have hrhs : Matrix.toeplitz1D n (fun θ ↦ ((etaSymbol θ + psiSymbol n α θ : ℝ) : ℂ)) =
        Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) + remainderMatrix n α := by
      rw [remainderMatrix_def,
        ← toeplitz1D_add n integrableOn_ofReal_etaSymbol (integrableOn_ofReal_psiSymbol n hα2)]
      congr 1; ext θ; push_cast; rfl
    rwa [hlhs, hrhs] at h1
  have heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      psiSymbol n α (-θ) = psiSymbol n α θ :=
    Filter.Eventually.of_forall fun θ ↦ psiSymbol_neg n α θ
  have hmap : remainderMatrix n α = (remainderMatrixReal n α).map Complex.ofReal := by
    rw [remainderMatrixReal_def, remainderMatrix_def]
    exact toeplitz1D_ofReal_eq_map_re_of_even n heven
  have hsymm : (remainderMatrixReal n α).IsSymm := by
    ext s t
    simp only [Matrix.transpose_apply, remainderMatrixReal_def, Matrix.map_apply,
      remainderMatrix_def]
    exact congrArg Complex.re (Matrix.IsSymm.apply (isSymm_toeplitz1D_ofReal_of_even n heven) s t)
  have hpsd : (remainderMatrix n α).PosSemidef := by
    rw [remainderMatrix_def]
    exact posSemidef_toeplitz1D_of_ae_nonneg n (integrableOn_psiSymbol n hα2)
      (Filter.Eventually.of_forall (psiSymbol_nonneg n hα))
  have hspec : (spectralRadius ℂ (remainderMatrix n α)).toReal = ‖remainderMatrix n α‖ := by
    have hsa : IsSelfAdjoint (remainderMatrix n α) := isHermitian_remainderMatrix n α
    rw [hsa.spectralRadius_eq_nnNorm]; simp
  have hnorm : ‖remainderMatrix n α‖ ≤ α / (3 * Real.pi * (n : ℝ) ^ 2 * (3 - α)) := by
    have h3a_pos : 0 < 3 - α := by linarith [hα.2]
    have hε : 0 ≤ α / (3 * Real.pi * (n : ℝ) ^ 3 * (3 - α)) := div_nonneg hα.1 (by positivity)
    have hentry : ∀ i j : Fin n,
        ‖remainderMatrix n α i j‖ ≤ α / (3 * Real.pi * (n : ℝ) ^ 3 * (3 - α)) := fun i j ↦ by
      rw [remainderMatrix_def, Matrix.toeplitz1D_apply]
      exact norm_fourierCoeff1D_psiSymbol_le n hα _
    refine (Matrix.l2_opNorm_le_card_mul_of_entry_le hε hentry).trans_eq ?_
    rw [Fintype.card_fin]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp [Real.pi_ne_zero, h3a_pos.ne', hn_ne]
  exact ⟨hloew, ⟨hmap, hsymm, hpsd⟩, ⟨hspec, hnorm⟩⟩

/-- Remainder comparison (`lm:Rnj`) specialized to `α ∈ (0, 1]`. -/
theorem lemma_Rnj_Ioc (n : ℕ) [NeZero n] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (((stepSize n ^ α : ℝ) : ℂ) • Matrix.toeplitz1D n (fun θ ↦ (powerSymbol α θ : ℂ)) ≤
      Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) + remainderMatrix n α) ∧
    (remainderMatrix n α = (remainderMatrixReal n α).map Complex.ofReal ∧
      (remainderMatrixReal n α).IsSymm ∧
      (remainderMatrix n α).PosSemidef) ∧
    ((spectralRadius ℂ (remainderMatrix n α)).toReal = ‖remainderMatrix n α‖ ∧
      ‖remainderMatrix n α‖ ≤ α / (3 * Real.pi * (n : ℝ) ^ 2 * (3 - α))) :=
  lemma_Rnj n (Set.Ioc_subset_Icc_self hα)

/-! ### 3. Lemma 3.2 (`lm:Mnq`): Averaged Matrix `M_{n,q}` Bounds -/

/-- The summed remainder matrix `R_n = ∑_{j=0}^{q-1} R_{n,α_j}` from Lemma `lm:Mnq`. -/
def sumRemainderMatrix (n q : ℕ) (α : Fin q → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j : Fin q, remainderMatrix n (α j)

/-- Definitional expansion of `sumRemainderMatrix`. -/
theorem sumRemainderMatrix_def (n q : ℕ) (α : Fin q → ℝ) :
    sumRemainderMatrix n q α = ∑ j : Fin q, remainderMatrix n (α j) := by rfl

/-- `sumRemainderMatrix n q α` is Hermitian. -/
theorem isHermitian_sumRemainderMatrix (n q : ℕ) (α : Fin q → ℝ) :
    (sumRemainderMatrix n q α).IsHermitian := by
  rw [sumRemainderMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (isHermitian_remainderMatrix n (α j)).eq

private lemma posSemidef_smul_real_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {d : ℝ} (hd : 0 ≤ d) : ((d : ℂ) • A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_smul_real hA.isHermitian d) fun x ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (Complex.zero_le_real.mpr hd) (hA.dotProduct_mulVec_nonneg x)

private lemma posSemidef_finsetSum {n : ℕ} {ι : Type*} (s : Finset ι)
    {A : ι → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  have hHerm : (∑ i ∈ s, A i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hA i hi).isHermitian.eq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_nonneg fun i hi ↦ (hA i hi).dotProduct_mulVec_nonneg x

/-- `sumRemainderMatrix n q α` is positive semidefinite when every `α_j ∈ [0, 1]`. -/
theorem posSemidef_sumRemainderMatrix (n q : ℕ) {α : Fin q → ℝ}
    (hα : ∀ j : Fin q, α j ∈ Set.Icc (0 : ℝ) 1) :
    (sumRemainderMatrix n q α).PosSemidef := by
  rw [sumRemainderMatrix_def]
  exact posSemidef_finsetSum Finset.univ fun j _ ↦ by
    rw [remainderMatrix_def]
    exact posSemidef_toeplitz1D_of_ae_nonneg n
      (integrableOn_psiSymbol n ((hα j).2.trans (by norm_num)))
      (Filter.Eventually.of_forall (psiSymbol_nonneg n (hα j)))

/-- The averaged matrix `M_{n,q}` is Hermitian. -/
theorem isHermitian_matMnq (n q : ℕ) (α : Fin q → ℝ) : (matMnq n q α).IsHermitian := by
  rw [matMnq_def]
  refine isHermitian_smul_real ?_ (1 / (q : ℝ))
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    (isHermitian_smul_real (isHermitian_toeplitz1D_ofReal n (powerSymbol (α j)))
      (stepSize n ^ α j)).eq

private lemma minEigenvalue_add_le {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hA.add hB).minEigenvalue ≤ hA.minEigenvalue + hB.maxEigenvalue := by
  obtain ⟨i₀, hi₀⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace ℂ (Fin n) := hA.eigenvectorBasis i₀
  have hnorm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
  have hlow := (hA.add hB).minEigenvalue_mul_norm_sq_le_re_inner v
  have hlin : (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
    ext s; exact congrFun (Matrix.add_mulVec A B v.ofLp) s
  have hinnerA : RCLike.re ⟪v, A.toEuclideanLin v⟫_ℂ = hA.minEigenvalue := by
    have heig : A.toEuclideanLin v = (hA.eigenvalues i₀ : ℂ) • v := by
      ext s; exact congrFun (hA.mulVec_eigenvectorBasis i₀) s
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_one, one_pow,
      mul_one, RCLike.re_to_complex, Complex.ofReal_re, hi₀]
  have hinnerB := hB.re_inner_le_maxEigenvalue_mul_norm_sq v
  rw [hnorm, one_pow, mul_one] at hinnerB
  rw [hlin, inner_add_right, map_add, hinnerA, hnorm, one_pow, mul_one] at hlow
  linarith

private lemma matMnq_eq_toeplitz1D (n q : ℕ) {α : Fin q → ℝ}
    (hα : ∀ j : Fin q, α j ∈ Set.Icc (0 : ℝ) 1) :
    matMnq n q α = Matrix.toeplitz1D n (fun θ ↦
      (((1 / (q : ℝ)) * ∑ j : Fin q, stepSize n ^ α j * powerSymbol (α j) θ : ℝ) : ℂ)) := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin q)),
      IntegrableOn (fun θ ↦ ((stepSize n ^ α j : ℝ) : ℂ) * (powerSymbol (α j) θ : ℂ))
        (Set.Icc (-Real.pi) Real.pi) volume := fun j _ ↦
    (integrableOn_ofReal_powerSymbol ((hα j).2.trans (by norm_num))).const_mul _
  have hfun : (fun θ ↦ (((1 / (q : ℝ)) *
        ∑ j : Fin q, stepSize n ^ α j * powerSymbol (α j) θ : ℝ) : ℂ)) =
      fun θ ↦ ((1 / (q : ℝ) : ℝ) : ℂ) *
        ∑ j : Fin q, ((stepSize n ^ α j : ℝ) : ℂ) * (powerSymbol (α j) θ : ℂ) := by
    ext θ; push_cast; rfl
  rw [hfun, toeplitz1D_smul, toeplitz1D_sum n Finset.univ _ hint, matMnq_def]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (toeplitz1D_smul n _ _).symm)

/-- Averaged matrix bounds (`lm:Mnq`): sharp and literal Loewner bounds, sharp and literal
minimum-eigenvalue bounds, and two-sided `~ h^2` bounds for both the right-hand side and
`λ_min(M_{n,q})`. -/
theorem lemma_Mnq (n q : ℕ) [NeZero n] [NeZero q] {α : Fin q → ℝ}
    (hα : ∀ j : Fin q, α j ∈ Set.Icc (0 : ℝ) 1) :
    (matMnq n q α ≤
      Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) +
        ((1 / (q : ℝ) : ℝ) : ℂ) • sumRemainderMatrix n q α) ∧
    (matMnq n q α ≤
      Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) + sumRemainderMatrix n q α) ∧
    ((isHermitian_matMnq n q α).minEigenvalue ≤
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (3 * (3 - α j))) ∧
    ((isHermitian_matMnq n q α).minEigenvalue ≤
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (α j + 1)) ∧
    (stepSize n ^ 2 ≤
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (α j + 1) ∧
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (α j + 1) ≤
        (Real.pi ^ 4 / 4 + 1 / (2 * Real.pi)) * stepSize n ^ 2) ∧
    ((1 - 1 / Real.pi) * stepSize n ^ 2 ≤ (isHermitian_matMnq n q α).minEigenvalue ∧
      (isHermitian_matMnq n q α).minEigenvalue ≤
        (Real.pi ^ 4 / 4 + 1 / (2 * Real.pi)) * stepSize n ^ 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hloew_sharp : matMnq n q α ≤
      Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) +
        ((1 / (q : ℝ) : ℝ) : ℂ) • sumRemainderMatrix n q α := by
    rw [Matrix.le_iff]
    have hsum_psd : (∑ j : Fin q,
        (Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) + remainderMatrix n (α j) -
          ((stepSize n ^ α j : ℝ) : ℂ) •
            Matrix.toeplitz1D n (fun θ ↦ (powerSymbol (α j) θ : ℂ)))).PosSemidef :=
      posSemidef_finsetSum Finset.univ fun j _ ↦ (lemma_Rnj n (hα j)).1
    have hdiff :
        Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) +
          ((1 / (q : ℝ) : ℝ) : ℂ) • sumRemainderMatrix n q α - matMnq n q α =
        ((1 / (q : ℝ) : ℝ) : ℂ) • ∑ j : Fin q,
          (Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) + remainderMatrix n (α j) -
            ((stepSize n ^ α j : ℝ) : ℂ) •
              Matrix.toeplitz1D n (fun θ ↦ (powerSymbol (α j) θ : ℂ))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← sumRemainderMatrix_def, smul_sub, smul_add, ← matMnq_def]
      congr 2
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        show ((1 / (q : ℝ) : ℝ) : ℂ) * (q : ℂ) = 1 by
          push_cast; exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne q)),
        one_smul]
    rw [hdiff]
    exact posSemidef_smul_real_nonneg hsum_psd (by positivity)
  have hloew_lit : matMnq n q α ≤
      Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) + sumRemainderMatrix n q α := by
    refine hloew_sharp.trans ?_
    rw [Matrix.le_iff,
      show Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) + sumRemainderMatrix n q α -
          (Matrix.toeplitz1D n (fun θ ↦ (etaSymbol θ : ℂ)) +
            ((1 / (q : ℝ) : ℝ) : ℂ) • sumRemainderMatrix n q α) =
        ((1 - 1 / (q : ℝ) : ℝ) : ℂ) • sumRemainderMatrix n q α by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel]
    exact posSemidef_smul_real_nonneg (posSemidef_sumRemainderMatrix n q hα)
      (sub_nonneg.mpr ((div_le_one hq_pos).mpr hq_ge_one))
  have heig_sharp : (isHermitian_matMnq n q α).minEigenvalue ≤
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (3 * (3 - α j)) := by
    let hη := isHermitian_toeplitz1D_ofReal n etaSymbol
    let hR := isHermitian_sumRemainderMatrix n q α
    let hqR := isHermitian_smul_real hR (1 / (q : ℝ))
    have h1 := minEigenvalue_le_of_loewner (isHermitian_matMnq n q α) (hη.add hqR) hloew_sharp
    have h2 := minEigenvalue_add_le hη hqR
    have hmax_le_norm : hR.maxEigenvalue ≤ ‖sumRemainderMatrix n q α‖ := by
      rw [hR.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
      exact le_trans (le_abs_self _) (le_max_right _ _)
    have hnorm_sum : ‖sumRemainderMatrix n q α‖ ≤
        ∑ j : Fin q, α j / (3 * Real.pi * (n : ℝ) ^ 2 * (3 - α j)) := by
      rw [sumRemainderMatrix_def]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (lemma_Rnj n (hα j)).2.2.2)
    have hpull : (1 / (q : ℝ)) * ∑ j : Fin q, α j / (3 * Real.pi * (n : ℝ) ^ 2 * (3 - α j)) =
        (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (3 * (3 - α j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [stepSize_def]
      have h3a : (3 : ℝ) - α j ≠ 0 := by linarith [(hα j).2]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      field_simp [Real.pi_ne_zero, h3a, hn_ne, hq_pos.ne']
    have hbound : hqR.maxEigenvalue ≤
        (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (3 * (3 - α j)) := by
      rw [maxEigenvalue_smul_real hR (by positivity), ← hpull]
      exact mul_le_mul_of_nonneg_left (hmax_le_norm.trans hnorm_sum) (by positivity)
    linarith
  have hsum_le : ∑ j : Fin q, α j / (3 * (3 - α j)) ≤ ∑ j : Fin q, α j / (α j + 1) :=
    Finset.sum_le_sum fun j _ ↦
      div_le_div_of_nonneg_left (hα j).1 (by linarith [(hα j).1]) (by linarith [(hα j).2])
  have heig_lit : (isHermitian_matMnq n q α).minEigenvalue ≤
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (α j + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity :
      (0 : ℝ) ≤ stepSize n ^ 2 / (Real.pi * (q : ℝ)))
    linarith
  have hη_bounds := minEigenvalue_toeplitz1D_etaSymbol_bounds n
  have hrhs_lo : stepSize n ^ 2 ≤
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (α j + 1) := by
    have hterm_nonneg : 0 ≤ (stepSize n ^ 2 / (Real.pi * (q : ℝ))) *
        ∑ j : Fin q, α j / (α j + 1) :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ div_nonneg (hα j).1 (by linarith [(hα j).1]))
    linarith [hη_bounds.1]
  have hrhs_hi :
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (α j + 1) ≤
      (Real.pi ^ 4 / 4 + 1 / (2 * Real.pi)) * stepSize n ^ 2 := by
    have hsum_half : ∑ j : Fin q, α j / (α j + 1) ≤ (q : ℝ) * (1 / 2) := by
      calc ∑ j : Fin q, α j / (α j + 1)
          ≤ ∑ _j : Fin q, (1 / 2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [div_le_div_iff₀ (by linarith [(hα j).1]) (by norm_num)]; linarith [(hα j).2]
        _ = (q : ℝ) * (1 / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hterm_hi : (stepSize n ^ 2 / (Real.pi * (q : ℝ))) * ∑ j : Fin q, α j / (α j + 1) ≤
        (1 / (2 * Real.pi)) * stepSize n ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hsum_half (by positivity)).trans_eq ?_
      field_simp [hq_pos.ne', Real.pi_ne_zero]
    linarith [hη_bounds.2]
  have hM_lo : (1 - 1 / Real.pi) * stepSize n ^ 2 ≤ (isHermitian_matMnq n q α).minEigenvalue := by
    let f : ℝ → ℝ := fun θ ↦ (1 / (q : ℝ)) * ∑ j : Fin q, stepSize n ^ α j * powerSymbol (α j) θ
    have hf_int : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume :=
      (integrable_finsetSum Finset.univ fun j _ ↦
        (integrableOn_powerSymbol ((hα j).2.trans (by norm_num))).const_mul _).const_mul _
    have hf_nonneg : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f θ := fun θ _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Real.rpow_nonneg (stepSize_pos n).le _) (powerSymbol_nonneg _ θ))
    have hf_outer : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, stepSize n ≤ |θ| → stepSize n ^ 2 ≤ f θ := by
      intro θ _ hθ
      have hterm : ∀ j : Fin q, stepSize n ^ 2 ≤ stepSize n ^ α j * powerSymbol (α j) θ := by
        intro j; rw [powerSymbol_apply]
        have hmul := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (stepSize_pos n).le hθ (show 0 ≤ 2 - α j by linarith [(hα j).2]))
          (Real.rpow_nonneg (stepSize_pos n).le (α j))
        have hadd : stepSize n ^ α j * stepSize n ^ (2 - α j) = stepSize n ^ 2 := by
          rw [← Real.rpow_add (stepSize_pos n), show α j + (2 - α j) = (2 : ℝ) by ring,
            Real.rpow_two]
        linarith
      calc stepSize n ^ 2
          = (1 / (q : ℝ)) * ∑ _j : Fin q, stepSize n ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hq_pos.ne']
        _ ≤ f θ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
    have hlow := minEigenvalue_toeplitz1D_lower_bound_of_outer_ge n hf_int (sq_nonneg _)
      hf_nonneg hf_outer
    rw [Matrix.IsHermitian.minEigenvalue_congr (matMnq_eq_toeplitz1D n q hα)
      (isHermitian_matMnq n q α) (isHermitian_toeplitz1D_ofReal n f)]
    exact hlow
  exact ⟨hloew_sharp, hloew_lit, heig_sharp, heig_lit, ⟨hrhs_lo, hrhs_hi⟩,
    ⟨hM_lo, heig_lit.trans hrhs_hi⟩⟩

/-! ### 4. Theorem 3.3 and Headline Asymptotic `λ_min(T_n(\hat{F}_n)) ~ h` -/

/-- The rescaled matrix `M_n = h T_n(\hat{F}_n)` coincides with `M_{n,n}` at exponents
`α_j = jh`. -/
theorem matMn_eq_matMnq (n : ℕ) [NeZero n] :
    matMn n = matMnq n n (fun j : Fin n ↦ (j : ℝ) * stepSize n) := by
  rw [matMn_def, matMnq_def]
  congr 1
  · rw [stepSize_def]
  · have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        IntegrableOn (fun θ ↦ ((stepSize n ^ ((j : ℝ) * stepSize n) : ℝ) : ℂ) *
          (gSymbol n j θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume := fun j _ ↦
      (integrableOn_ofReal_gSymbol n j).const_mul _
    have hfun : (fun θ ↦ (hatSymbolFn n θ : ℂ)) =
        fun θ ↦ ∑ j : Fin n, ((stepSize n ^ ((j : ℝ) * stepSize n) : ℝ) : ℂ) *
          (gSymbol n j θ : ℂ) := by
      ext θ; rw [hatSymbolFn_apply]; push_cast; rfl
    rw [hfun, toeplitz1D_sum n Finset.univ _ hint]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toeplitz1D_smul]
    congr 1
    exact congrArg (Matrix.toeplitz1D n) (by ext θ; rw [gSymbol_apply, powerSymbol_apply])

/-- The rescaled matrix `M_n = h T_n(\hat{F}_n)` is Hermitian. -/
theorem isHermitian_matMn (n : ℕ) : (matMn n).IsHermitian := by
  rw [matMn_def]
  exact isHermitian_smul_real (isHermitian_toeplitz1D_ofReal n (hatSymbolFn n)) (stepSize n)

/-- Minimum eigenvalue upper bound and two-sided `~ h^2` asymptotics for `M_n = h T_n(\hat{F}_n)`
and for its right-hand side. -/
theorem theorem_Mn (n : ℕ) [NeZero n] :
    ((isHermitian_matMn n).minEigenvalue ≤
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 3 / Real.pi) *
          ∑ j : Fin n, ((j : ℝ) * stepSize n) / ((j : ℝ) * stepSize n + 1)) ∧
    (stepSize n ^ 2 ≤
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 3 / Real.pi) *
          ∑ j : Fin n, ((j : ℝ) * stepSize n) / ((j : ℝ) * stepSize n + 1) ∧
      (isHermitian_toeplitz1D_ofReal n etaSymbol).minEigenvalue +
        (stepSize n ^ 3 / Real.pi) *
          ∑ j : Fin n, ((j : ℝ) * stepSize n) / ((j : ℝ) * stepSize n + 1) ≤
        (Real.pi ^ 4 / 4 + 1 / (2 * Real.pi)) * stepSize n ^ 2) ∧
    ((1 - 1 / Real.pi) * stepSize n ^ 2 ≤ (isHermitian_matMn n).minEigenvalue ∧
      (isHermitian_matMn n).minEigenvalue ≤
        (Real.pi ^ 4 / 4 + 1 / (2 * Real.pi)) * stepSize n ^ 2) := by
  let α : Fin n → ℝ := fun j ↦ (j : ℝ) * stepSize n
  have hMnq := lemma_Mnq n n (fin_mul_stepSize_mem_Icc n)
  have hcongr := Matrix.IsHermitian.minEigenvalue_congr (matMn_eq_matMnq n)
    (isHermitian_matMn n) (isHermitian_matMnq n n α)
  have hcoef : stepSize n ^ 2 / (Real.pi * (n : ℝ)) = stepSize n ^ 3 / Real.pi := by
    rw [stepSize_def]
    field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr (NeZero.ne n)]
  rw [hcongr]
  refine ⟨?_, ?_, hMnq.2.2.2.2.2⟩
  · simpa only [α, hcoef] using hMnq.2.2.2.1
  · simpa only [α, hcoef] using hMnq.2.2.2.2.1

/-- Headline asymptotic `λ_min(T_n(\hat{F}_n)) ~ h`: for all `n ≥ 1`,
`(1 - 1/π) h ≤ λ_min(T_n(\hat{F}_n)) ≤ (π^4 / 4 + 1 / (2π)) h`. -/
theorem minEigenvalue_toeplitz1D_hatSymbolFn_asymp (n : ℕ) [NeZero n] :
    (1 - 1 / Real.pi) * stepSize n ≤
      (isHermitian_toeplitz1D_ofReal n (hatSymbolFn n)).minEigenvalue ∧
    (isHermitian_toeplitz1D_ofReal n (hatSymbolFn n)).minEigenvalue ≤
      (Real.pi ^ 4 / 4 + 1 / (2 * Real.pi)) * stepSize n := by
  have hM := (theorem_Mn n).2.2
  have hcongr := Matrix.IsHermitian.minEigenvalue_congr (matMn_def n)
    (isHermitian_matMn n)
    (isHermitian_smul_real (isHermitian_toeplitz1D_ofReal n (hatSymbolFn n)) (stepSize n))
  rw [hcongr,
    minEigenvalue_smul_real (isHermitian_toeplitz1D_ofReal n (hatSymbolFn n)) (stepSize_pos n)]
    at hM
  have hh : 0 < stepSize n := stepSize_pos n
  exact ⟨le_of_mul_le_mul_left (by nlinarith [hM.1]) hh,
    le_of_mul_le_mul_left (by nlinarith [hM.2]) hh⟩

end Papers.arxiv_2112_02685

end
end

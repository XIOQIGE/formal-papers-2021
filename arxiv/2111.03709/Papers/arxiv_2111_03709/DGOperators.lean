module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.DGPolyBasis
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Space-Time DG Stiffness Matrix, Uniform BGK Invertibility, and Radau Factorization

Formalizes Sections 4.2, 5.2, and 7.3–7.5 (`numerics.tex`, `numerics_bgk.tex`) of Johnson,
Rossmanith, and Vaughan (`arXiv:2111.03709`): prediction stiffness matrix `predStiffnessMat` (`L`),
positivity/invertibility (`dotProduct_predStiffnessMat_mulVec`,
`eq_zero_of_predStiffnessMat_mulVec_eq_zero`, `isUnit_predStiffnessMat`), uniform BGK prediction
invertibility and `ε → 0⁺` limit (`isUnit_bgkPredMat`, `euclideanNorm_bgkPredMat_inv_mulVec_le`,
`euclideanNorm_bgkPredMat_inv_mulVec_sub_le`, `tendsto_bgkPredMat_inv_mulVec`), nodal/modal
matrices `C1mat`–`C4mat`, and flipped Gauss–Radau quadrature factorization (`radauExplicitMat`,
`radauRatio`, `radau_quadrature_factorization`).

## Main declarations

- `Papers.«arxiv-2111.03709».predStiffnessMat`,
  `Papers.«arxiv-2111.03709».dotProduct_predStiffnessMat_mulVec`,
  `Papers.«arxiv-2111.03709».eq_zero_of_predStiffnessMat_mulVec_eq_zero`,
  `Papers.«arxiv-2111.03709».isUnit_predStiffnessMat`,
  `Papers.«arxiv-2111.03709».isUnit_bgkPredMat`,
  `Papers.«arxiv-2111.03709».euclideanNorm_bgkPredMat_inv_mulVec_le`,
  `Papers.«arxiv-2111.03709».euclideanNorm_bgkPredMat_inv_mulVec_sub_le`,
  `Papers.«arxiv-2111.03709».tendsto_bgkPredMat_inv_mulVec`,
  `Papers.«arxiv-2111.03709».tensorGLNode`, `Papers.«arxiv-2111.03709».tensorGLWeight`,
  `Papers.«arxiv-2111.03709».C1mat`–`Papers.«arxiv-2111.03709».C4mat`,
  `Papers.«arxiv-2111.03709».C2mat_mul_C1mat`, `Papers.«arxiv-2111.03709».C4mat_mul_C3mat`,
  `Papers.«arxiv-2111.03709».radauExplicitMat`, `Papers.«arxiv-2111.03709».radauRatio`,
  `Papers.«arxiv-2111.03709».radauRatio_eq`,
  `Papers.«arxiv-2111.03709».integral_eval_eq_sum_glWeight_flgrWeight`,
  `Papers.«arxiv-2111.03709».radau_quadrature_factorization_poly`,
  `Papers.«arxiv-2111.03709».radau_quadrature_factorization`.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory TauCeti.Probability
open scoped Matrix Polynomial Nat

namespace Papers.arxiv_2111_03709

private lemma sum_mul_intervalIntegral_eq {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume (-1) 1) :
    (∑ i ∈ s, c i * ∫ x in (-1 : ℝ)..1, g i x) = ∫ x in (-1 : ℝ)..1, ∑ i ∈ s, c i * g i x := by
  simp_rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_finsetSum fun i hi ↦ (hg i hi).const_mul (c i)).symm

private lemma sum_mul_stIntegral_sep_eq {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f1 f2 : ι → ℝ → ℝ) (hf1 : ∀ i ∈ s, Continuous (f1 i)) (hf2 : ∀ i ∈ s, Continuous (f2 i)) :
    (∑ i ∈ s, c i * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, f1 i τ * f2 i ξ) =
      ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, ∑ i ∈ s, c i * (f1 i τ * f2 i ξ) := by
  rw [sum_mul_intervalIntegral_eq s c _ fun i hi ↦ by
    simp_rw [intervalIntegral.integral_const_mul]
    exact ((hf1 i hi).mul continuous_const).intervalIntegrable (-1) 1]
  exact intervalIntegral.integral_congr fun τ _ ↦ sum_mul_intervalIntegral_eq s c
    (fun i ξ ↦ f1 i τ * f2 i ξ)
    fun i hi ↦ (continuous_const.mul (hf2 i hi)).intervalIntegrable (-1) 1

private lemma stInner_basis_sum (M_O : ℕ) (a : Fin (M_O * (M_O + 1) / 2))
    (y : Fin (M_O * (M_O + 1) / 2) → ℝ) :
    (1 / 4 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        dgSpaceTimeBasisFun M_O a τ ξ * (∑ b, y b * dgSpaceTimeBasisFun M_O b τ ξ) = y a := by
  set ia := (spaceTimeIdxEquiv M_O).symm a
  have hsum := sum_mul_stIntegral_sep_eq Finset.univ y
    (fun b τ ↦ dgBasisFun ia.1.1 τ * dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.1 τ)
    (fun b ξ ↦ dgBasisFun ia.1.2 ξ * dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.2 ξ)
    (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop)
  simp_rw [fun b τ ξ ↦ show
      (dgBasisFun ia.1.1 τ * dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.1 τ) *
        (dgBasisFun ia.1.2 ξ * dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.2 ξ) =
      dgSpaceTimeBasisFun M_O a τ ξ * dgSpaceTimeBasisFun M_O b τ ξ by
      simp only [dgSpaceTimeBasisFun_def]; ring,
    fun τ ξ ↦ show ∑ b, y b * (dgSpaceTimeBasisFun M_O a τ ξ * dgSpaceTimeBasisFun M_O b τ ξ) =
      dgSpaceTimeBasisFun M_O a τ ξ * ∑ b, y b * dgSpaceTimeBasisFun M_O b τ ξ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum
  rw [← hsum, Finset.mul_sum]
  simp_rw [fun b ↦ show (1 / 4 : ℝ) * (y b * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a τ ξ * dgSpaceTimeBasisFun M_O b τ ξ) =
      y b * (if a = b then 1 else 0) by rw [mul_left_comm, integral_dgSpaceTimeBasisFun_mul]]
  simp

private lemma eval_aeval_mvPoly (p : ℝ[X]) (j : Fin 2) (y : Fin 2 → ℝ) :
    MvPolynomial.eval y (Polynomial.aeval (MvPolynomial.X j) p) = p.eval (y j) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => simp [Polynomial.eval_monomial]

private lemma totalDegree_aeval_X_le (p : ℝ[X]) (j : Fin 2) :
    (Polynomial.aeval (MvPolynomial.X (R := ℝ) j) p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans
    (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); simpa)

/-! ### 5. Prediction Stiffness Matrix `L` and Uniform BGK Invertibility -/

section PredictionStiffness

/-- Space-time DG prediction stiffness matrix `L ∈ ℝ^{M_P × M_P}` (`numerics.tex:188`). -/
def predStiffnessMat (M_O : ℕ) : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ :=
  Matrix.of fun a b ↦
    (1 / 4 : ℝ) * (∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ) +
    (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ)
theorem predStiffnessMat_def (M_O : ℕ) : predStiffnessMat M_O = Matrix.of fun a b ↦
    (1 / 4 : ℝ) * (∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ) +
    (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ) := rfl
@[simp, grind =] theorem predStiffnessMat_apply (M_O : ℕ) (a b : Fin (M_O * (M_O + 1) / 2)) :
    predStiffnessMat M_O a b =
      (1 / 4 : ℝ) * (∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ) +
      (1 / 4 : ℝ) * (∫ ξ in (-1 : ℝ)..1,
        dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ) := rfl

private lemma st_xi_sep_integral (i j : ℕ) (c : ℝ) :
    (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, c * (dgBasisFun i ξ * dgBasisFun j ξ) =
      if i = j then (1 / 2 : ℝ) * c else 0 := by
  rw [intervalIntegral.integral_const_mul,
    show (1 / 4 : ℝ) * (c * ∫ ξ in (-1 : ℝ)..1, dgBasisFun i ξ * dgBasisFun j ξ) =
      ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgBasisFun i ξ * dgBasisFun j ξ) * ((1 / 2 : ℝ) * c) by
      ring, integral_dgBasisFun_mul]
  split_ifs <;> ring

/-- Block-diagonal separation of `predStiffnessMat M_O` across spatial modes. -/
theorem predStiffnessMat_block_eq (M_O : ℕ) (a b : Fin (M_O * (M_O + 1) / 2)) :
    predStiffnessMat M_O a b =
      if ((spaceTimeIdxEquiv M_O).symm a).1.2 = ((spaceTimeIdxEquiv M_O).symm b).1.2 then
        (1 / 2 : ℝ) * (∫ τ in (-1 : ℝ)..1, dgBasisFun ((spaceTimeIdxEquiv M_O).symm a).1.1 τ *
          (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1).derivative.eval τ) +
        (1 / 2 : ℝ) * (dgBasisFun ((spaceTimeIdxEquiv M_O).symm a).1.1 (-1) *
          dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.1 (-1))
      else 0 := by
  set ia := (spaceTimeIdxEquiv M_O).symm a; set ib := (spaceTimeIdxEquiv M_O).symm b
  have hvol : ∀ τ, (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgSpaceTimeBasisFun M_O a τ ξ *
      deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ = if ia.1.2 = ib.1.2 then
      (1 / 2 : ℝ) * (dgBasisFun ia.1.1 τ * (dgBasisPoly ib.1.1).derivative.eval τ) else 0 :=
    fun τ ↦ by
      rw [intervalIntegral.integral_congr (g := fun ξ ↦
          (dgBasisFun ia.1.1 τ * (dgBasisPoly ib.1.1).derivative.eval τ) *
            (dgBasisFun ia.1.2 ξ * dgBasisFun ib.1.2 ξ)) fun ξ _ ↦ by
        rw [(hasDerivAt_dgSpaceTimeBasisFun_tau M_O b τ ξ).deriv, dgSpaceTimeBasisFun_def]
        dsimp only [ia, ib]; ring]
      exact st_xi_sep_integral ia.1.2 ib.1.2 _
  have hbdy : (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgSpaceTimeBasisFun M_O a (-1) ξ *
      dgSpaceTimeBasisFun M_O b (-1) ξ = if ia.1.2 = ib.1.2 then
      (1 / 2 : ℝ) * (dgBasisFun ia.1.1 (-1) * dgBasisFun ib.1.1 (-1)) else 0 := by
    rw [intervalIntegral.integral_congr (g := fun ξ ↦ (dgBasisFun ia.1.1 (-1) *
        dgBasisFun ib.1.1 (-1)) * (dgBasisFun ia.1.2 ξ * dgBasisFun ib.1.2 ξ)) fun ξ _ ↦ by
      rw [dgSpaceTimeBasisFun_def, dgSpaceTimeBasisFun_def]; dsimp only [ia, ib]; ring]
    exact st_xi_sep_integral ia.1.2 ib.1.2 _
  rw [predStiffnessMat_apply, ← intervalIntegral.integral_const_mul]; simp_rw [hvol, hbdy]
  dsimp only [ia, ib]; split_ifs with h
  · rw [intervalIntegral.integral_const_mul]
  · simp

private lemma predStiffnessMat_symm_entry (M_O : ℕ) (a b : Fin (M_O * (M_O + 1) / 2)) :
    predStiffnessMat M_O a b + predStiffnessMat M_O b a = (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      (dgSpaceTimeBasisFun M_O a 1 ξ * dgSpaceTimeBasisFun M_O b 1 ξ +
        dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ) := by
  set ia := (spaceTimeIdxEquiv M_O).symm a; set ib := (spaceTimeIdxEquiv M_O).symm b
  rw [predStiffnessMat_block_eq, predStiffnessMat_block_eq, show (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      (dgSpaceTimeBasisFun M_O a 1 ξ * dgSpaceTimeBasisFun M_O b 1 ξ +
        dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ) =
      if ia.1.2 = ib.1.2 then (1 / 2 : ℝ) * (dgBasisFun ia.1.1 1 * dgBasisFun ib.1.1 1 +
        dgBasisFun ia.1.1 (-1) * dgBasisFun ib.1.1 (-1)) else 0 by
      rw [intervalIntegral.integral_congr (g := fun ξ ↦ (dgBasisFun ia.1.1 1 *
          dgBasisFun ib.1.1 1 + dgBasisFun ia.1.1 (-1) * dgBasisFun ib.1.1 (-1)) *
          (dgBasisFun ia.1.2 ξ * dgBasisFun ib.1.2 ξ)) fun ξ _ ↦ by
        simp only [dgSpaceTimeBasisFun_def]; dsimp only [ia, ib]; ring]
      exact st_xi_sep_integral ia.1.2 ib.1.2 _]
  dsimp only [ia, ib]; split_ifs with h1 h2 h3
  · have hderiv : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (dgBasisPoly ia.1.1).eval t * (dgBasisPoly ib.1.1).eval t)
          (dgBasisFun ia.1.1 τ * (dgBasisPoly ib.1.1).derivative.eval τ +
            dgBasisFun ib.1.1 τ * (dgBasisPoly ia.1.1).derivative.eval τ) τ := fun τ _ ↦ by
      have h := ((dgBasisPoly ia.1.1).hasDerivAt τ).mul ((dgBasisPoly ib.1.1).hasDerivAt τ)
      rw [eval_dgBasisPoly, eval_dgBasisPoly] at h; exact h.congr_deriv (by ring)
    have hI : ∀ j k : ℕ, IntervalIntegrable (fun τ ↦ dgBasisFun j τ *
        (dgBasisPoly k).derivative.eval τ) volume (-1) 1 := fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable (-1) 1
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hI _ _).add (hI _ _))
    rw [intervalIntegral.integral_add (hI _ _) (hI _ _), eval_dgBasisPoly, eval_dgBasisPoly,
      eval_dgBasisPoly, eval_dgBasisPoly] at hibp; dsimp only [ia, ib] at hibp; linarith
  all_goals first | exact absurd h1.symm h2 | exact absurd h3.symm h1 | simp

/-- **Symmetric-part quadratic form identity** via integration by parts in `τ`. -/
theorem dotProduct_predStiffnessMat_mulVec (M_O : ℕ) (v : Fin (M_O * (M_O + 1) / 2) → ℝ) :
    v ⬝ᵥ (predStiffnessMat M_O *ᵥ v) = (1 / 8 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      ((∑ b : Fin (M_O * (M_O + 1) / 2), v b * dgSpaceTimeBasisFun M_O b 1 ξ) ^ 2 +
        (∑ b : Fin (M_O * (M_O + 1) / 2), v b * dgSpaceTimeBasisFun M_O b (-1) ξ) ^ 2) := by
  have hL1 : v ⬝ᵥ (predStiffnessMat M_O *ᵥ v) = ∑ a, ∑ b, (v a * v b) * predStiffnessMat M_O a b :=
    by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL2 : v ⬝ᵥ (predStiffnessMat M_O *ᵥ v) = ∑ a, ∑ b, (v a * v b) * predStiffnessMat M_O b a :=
    by rw [hL1, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2L : 2 * (v ⬝ᵥ (predStiffnessMat M_O *ᵥ v)) = (1 / 4 : ℝ) * ∑ a, ∑ b, (v a * v b) *
      ∫ ξ in (-1 : ℝ)..1, (dgSpaceTimeBasisFun M_O a 1 ξ * dgSpaceTimeBasisFun M_O b 1 ξ +
        dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ) := by
    rw [show 2 * (v ⬝ᵥ (predStiffnessMat M_O *ᵥ v)) = ∑ a, ∑ b, (v a * v b) *
        (predStiffnessMat M_O a b + predStiffnessMat M_O b a) by
        rw [two_mul]; nth_rw 1 [hL1]; rw [hL2]; simp_rw [← Finset.sum_add_distrib, mul_add]]
    simp_rw [predStiffnessMat_symm_entry, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [fun a ↦ sum_mul_intervalIntegral_eq Finset.univ (fun b ↦ v a * v b)
    (fun b ξ ↦ dgSpaceTimeBasisFun M_O a 1 ξ * dgSpaceTimeBasisFun M_O b 1 ξ +
      dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ)
    fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable (-1) 1] at h2L
  rw [← intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable (-1) 1] at h2L
  simp_rw [fun ξ : ℝ ↦ show (∑ a, ∑ b, (v a * v b) * (dgSpaceTimeBasisFun M_O a 1 ξ *
      dgSpaceTimeBasisFun M_O b 1 ξ + dgSpaceTimeBasisFun M_O a (-1) ξ *
        dgSpaceTimeBasisFun M_O b (-1) ξ)) = ((∑ b, v b * dgSpaceTimeBasisFun M_O b 1 ξ) ^ 2 +
        (∑ b, v b * dgSpaceTimeBasisFun M_O b (-1) ξ) ^ 2) by
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at h2L
  linarith

theorem dotProduct_predStiffnessMat_mulVec_nonneg (M_O : ℕ)
    (v : Fin (M_O * (M_O + 1) / 2) → ℝ) : 0 ≤ v ⬝ᵥ (predStiffnessMat M_O *ᵥ v) := by
  rw [dotProduct_predStiffnessMat_mulVec]
  exact mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity)

private lemma eq_zero_on_Icc_of_integral_sq_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∫ ξ in (-1 : ℝ)..1, f ξ ^ 2 = 0) : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, f ξ = 0 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h0
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    ((hf.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).mp h0
  have hcls := Set.EqOn.closure (fun x hx ↦ sq_eq_zero_iff.mp (Measure.eqOn_open_of_ae_eq
    (hae.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)))
    isOpen_Ioo (hf.pow 2).continuousOn continuousOn_const hx)) hf continuous_const
  rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hcls

private lemma predStiffnessMat_mulVec_apply_eq (M_O : ℕ) (v w : Fin (M_O * (M_O + 1) / 2) → ℝ)
    (hdw : ∀ τ ξ : ℝ, (∑ b, v b * deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ) =
      ∑ c, w c * dgSpaceTimeBasisFun M_O c τ ξ)
    (hbdy0 : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, (∑ b, v b * dgSpaceTimeBasisFun M_O b (-1) ξ) = 0)
    (a : Fin (M_O * (M_O + 1) / 2)) : (predStiffnessMat M_O *ᵥ v) a = w a := by
  set ia := (spaceTimeIdxEquiv M_O).symm a
  have hvol := sum_mul_stIntegral_sep_eq Finset.univ v
    (fun b τ ↦ dgBasisFun ia.1.1 τ *
      (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1).derivative.eval τ)
    (fun b ξ ↦ dgBasisFun ia.1.2 ξ * dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.2 ξ)
    (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop)
  simp_rw [fun b τ ξ ↦ show (dgBasisFun ia.1.1 τ *
        (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1).derivative.eval τ) *
        (dgBasisFun ia.1.2 ξ * dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.2 ξ) =
      dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ by
      rw [dgSpaceTimeBasisFun_def, (hasDerivAt_dgSpaceTimeBasisFun_tau M_O b τ ξ).deriv]; ring,
    fun τ ξ ↦ show ∑ b, v b * (dgSpaceTimeBasisFun M_O a τ ξ *
        deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ) =
      dgSpaceTimeBasisFun M_O a τ ξ * ∑ c, w c * dgSpaceTimeBasisFun M_O c τ ξ by
      rw [← hdw, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hvol
  have hbdy := sum_mul_intervalIntegral_eq Finset.univ v
    (fun b ξ ↦ dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ)
    fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  have hbdy0' : ∫ ξ in (-1 : ℝ)..1, ∑ b, v b * (dgSpaceTimeBasisFun M_O a (-1) ξ *
      dgSpaceTimeBasisFun M_O b (-1) ξ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun ξ hξ ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
      rw [show (∑ b, v b * (dgSpaceTimeBasisFun M_O a (-1) ξ * dgSpaceTimeBasisFun M_O b (-1) ξ)) =
          dgSpaceTimeBasisFun M_O a (-1) ξ * ∑ b, v b * dgSpaceTimeBasisFun M_O b (-1) ξ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hbdy0 ξ hξ, mul_zero],
      intervalIntegral.integral_zero]
  rw [Matrix.mulVec, dotProduct, show (∑ b, predStiffnessMat M_O a b * v b) =
      (1 / 4 : ℝ) * (∑ b, v b * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        dgSpaceTimeBasisFun M_O a τ ξ * deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ) +
      (1 / 4 : ℝ) * (∑ b, v b * ∫ ξ in (-1 : ℝ)..1, dgSpaceTimeBasisFun M_O a (-1) ξ *
        dgSpaceTimeBasisFun M_O b (-1) ξ) by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [predStiffnessMat_apply]; ring,
    hvol, hbdy, hbdy0', mul_zero, add_zero, stInner_basis_sum]

private lemma exists_coeffs_of_mem_span_stBasis (M_O : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range fun c (p : ℝ × ℝ) ↦ dgSpaceTimeBasisFun M_O c p.1 p.2)) :
    ∃ w : Fin (M_O * (M_O + 1) / 2) → ℝ, ∀ τ ξ : ℝ,
      f (τ, ξ) = ∑ c, w c * dgSpaceTimeBasisFun M_O c τ ξ := by
  classical
  induction hf using Submodule.span_induction with
  | mem g hg => rcases hg with ⟨c, rfl⟩
                refine ⟨Pi.single c 1, fun _ _ ↦ by
                  rw [Fintype.sum_eq_single c fun d hd ↦ by simp [Pi.single_eq_of_ne hd]]; simp⟩
  | zero => exact ⟨0, fun _ _ ↦ by simp⟩
  | add _ _ _ _ ih1 ih2 => rcases ih1 with ⟨w1, hw1⟩; rcases ih2 with ⟨w2, hw2⟩
                           exact ⟨w1 + w2, fun _ _ ↦ by simp [hw1, hw2, add_mul, sum_add_distrib]⟩
  | smul r _ _ ih => rcases ih with ⟨w, hw⟩
                     exact ⟨r • w, fun _ _ ↦ by simp [hw, Finset.mul_sum, mul_assoc]⟩

/-- **Strict kernel triviality**: `predStiffnessMat M_O *ᵥ v = 0 → v = 0` for all `M_O : ℕ`. -/
theorem eq_zero_of_predStiffnessMat_mulVec_eq_zero (M_O : ℕ)
    {v : Fin (M_O * (M_O + 1) / 2) → ℝ} (hv : predStiffnessMat M_O *ᵥ v = 0) : v = 0 := by
  let u : ℝ → ℝ → ℝ := fun τ ξ ↦ ∑ b, v b * dgSpaceTimeBasisFun M_O b τ ξ
  have hu1_cont : Continuous (u (-1)) := by dsimp only [u]; fun_prop
  have hu_pos_cont : Continuous (u 1) := by dsimp only [u]; fun_prop
  have hquad : ∫ ξ in (-1 : ℝ)..1, (u 1 ξ ^ 2 + u (-1) ξ ^ 2) = 0 := by
    have h0 : v ⬝ᵥ (predStiffnessMat M_O *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [dotProduct_predStiffnessMat_mulVec] at h0; linarith
  have hint_le : ∫ ξ in (-1 : ℝ)..1, u (-1) ξ ^ 2 ≤ 0 := hquad ▸ intervalIntegral.integral_mono
    (by norm_num : (-1 : ℝ) ≤ 1) ((hu1_cont.pow 2).intervalIntegrable (-1) 1)
    (((hu_pos_cont.pow 2).add (hu1_cont.pow 2)).intervalIntegrable (-1) 1)
    fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)
  have hu_neg_zero := eq_zero_on_Icc_of_integral_sq_eq_zero hu1_cont (le_antisymm hint_le
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
  let du : ℝ → ℝ → ℝ := fun τ ξ ↦ ∑ b, v b * deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ) τ
  have hdu_mem : (fun p : ℝ × ℝ ↦ du p.1 p.2) ∈
      Submodule.span ℝ (Set.range fun c (p : ℝ × ℝ) ↦ dgSpaceTimeBasisFun M_O c p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ du p.1 p.2) = ∑ b, v b •
      (fun p : ℝ × ℝ ↦ deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t p.2) p.1) by
      ext ⟨τ, ξ⟩; simp [du, Finset.sum_apply, smul_eq_mul]]
    exact Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ _ (deriv_tau_dgSpaceTimeBasisFun_mem_span M_O b)
  obtain ⟨w, hw⟩ := exists_coeffs_of_mem_span_stBasis M_O hdu_mem
  have hdu0 : ∀ τ ξ : ℝ, du τ ξ = 0 := fun τ ξ ↦ by
    rw [hw τ ξ]; exact Finset.sum_eq_zero fun c _ ↦ by
      have hrow := congrFun hv c
      rw [Pi.zero_apply, predStiffnessMat_mulVec_apply_eq M_O v w hw hu_neg_zero c] at hrow
      rw [hrow, zero_mul]
  have hu0 : ∀ τ : ℝ, ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, u τ ξ = 0 := fun τ ξ hξ ↦ by
    have hderiv0 : ∀ t ∈ Set.uIcc (-1 : ℝ) τ, HasDerivAt (fun s ↦ u s ξ) 0 t := fun t _ ↦ by
      have hd : HasDerivAt (fun s ↦ u s ξ) (du t ξ) t := by
        rw [show (fun s ↦ u s ξ) = ∑ b, fun s ↦ v b * dgSpaceTimeBasisFun M_O b s ξ from
          funext fun s ↦ by simp [u]]
        exact HasDerivAt.sum fun b _ ↦ ((hasDerivAt_dgSpaceTimeBasisFun_tau M_O b t ξ).congr_deriv
          (hasDerivAt_dgSpaceTimeBasisFun_tau M_O b t ξ).deriv.symm).const_mul (v b)
      simpa [hdu0 t ξ] using hd
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv0 (intervalIntegrable_const (c := 0))
    rw [intervalIntegral.integral_zero, hu_neg_zero ξ hξ, sub_zero] at hftc; exact hftc.symm
  ext a; have h1 := stInner_basis_sum M_O a v
  change (1 / 4 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
    dgSpaceTimeBasisFun M_O a τ ξ * u τ ξ = v a at h1
  rw [show (1 / 4 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
      dgSpaceTimeBasisFun M_O a τ ξ * u τ ξ = 0 by
    simp_rw [fun τ ↦ show ∫ ξ in (-1 : ℝ)..1, dgSpaceTimeBasisFun M_O a τ ξ * u τ ξ = 0 by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun ξ hξ ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ; rw [hu0 τ ξ hξ, mul_zero],
        intervalIntegral.integral_zero], intervalIntegral.integral_zero, mul_zero]] at h1
  exact h1.symm

private lemma isUnit_of_mulVec_injective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hinj : ∀ v : Fin n → ℝ, A *ᵥ v = 0 → v = 0) : IsUnit A := by
  have hinj_lin : Function.Injective (Matrix.mulVecLin A) :=
    (injective_iff_map_eq_zero _).mpr fun v hv ↦ hinj v (by simpa [Matrix.mulVecLin_apply] using hv)
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective (Matrix.mulVecLin A)
    ⟨hinj_lin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_lin⟩
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (e.symm (Pi.single j (1 : ℝ))) i
  have hAB : A * B = 1 := by
    ext i j
    have he : (Matrix.mulVecLin A (e.symm (Pi.single j (1 : ℝ)))) i =
        (Pi.single j (1 : ℝ) : Fin n → ℝ) i :=
      congrFun (e.apply_symm_apply (Pi.single j (1 : ℝ))) i
    rw [Matrix.mulVecLin_apply] at he
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [B, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using he
  exact ⟨⟨A, B, hAB, mul_eq_one_comm.mp hAB⟩, rfl⟩
theorem isUnit_predStiffnessMat (M_O : ℕ) : IsUnit (predStiffnessMat M_O) :=
  isUnit_of_mulVec_injective fun _ hv ↦ eq_zero_of_predStiffnessMat_mulVec_eq_zero M_O hv

/-- **Uniform BGK invertibility** (`numerics_bgk.tex:171`). -/
theorem isUnit_bgkPredMat (M_O : ℕ) {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 ≤ ε) :
    IsUnit ((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
      ε • predStiffnessMat M_O) := by
  refine isUnit_of_mulVec_injective fun v hv ↦ ?_
  have hdot : v ⬝ᵥ (((dt / 2) • (1 : Matrix _ _ ℝ) + ε • predStiffnessMat M_O) *ᵥ v) = 0 := by
    rw [hv, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  have hL := mul_nonneg hε (dotProduct_predStiffnessMat_mulVec_nonneg M_O v)
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hvv0 : v ⬝ᵥ v = 0 := by nlinarith
  ext i; have hle := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (mem_univ i)
  rw [show (∑ j, v j * v j) = 0 from hvv0] at hle
  simpa using mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg (v i)))

/-- **Uniform Euclidean norm bound**: `‖((dt / 2) • 1 + ε • L)⁻¹ *ᵥ w‖₂ ≤ (2 / dt) * ‖w‖₂`. -/
theorem euclideanNorm_bgkPredMat_inv_mulVec_le (M_O : ℕ) {dt ε : ℝ} (hdt : 0 < dt)
    (hε : 0 ≤ ε) (w : Fin (M_O * (M_O + 1) / 2) → ℝ) :
    ‖(EuclideanSpace.equiv (Fin (M_O * (M_O + 1) / 2)) ℝ).symm
        (((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
          ε • predStiffnessMat M_O)⁻¹ *ᵥ w)‖ ≤
      (2 / dt) * ‖(EuclideanSpace.equiv (Fin (M_O * (M_O + 1) / 2)) ℝ).symm w‖ := by
  let A := (dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
    ε • predStiffnessMat M_O
  let x := A⁻¹ *ᵥ w; let ex := (EuclideanSpace.equiv _ ℝ).symm x
  let ew := (EuclideanSpace.equiv _ ℝ).symm w; change ‖ex‖ ≤ (2 / dt) * ‖ew‖
  have hAx : A *ᵥ x = w := by
    rw [show x = A⁻¹ *ᵥ w from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
      (A.isUnit_iff_isUnit_det.mp (isUnit_bgkPredMat M_O hdt hε)), Matrix.one_mulVec]
  have hdot : x ⬝ᵥ w = (dt / 2) * (x ⬝ᵥ x) + ε * (x ⬝ᵥ (predStiffnessMat M_O *ᵥ x)) := by
    rw [← hAx]; simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hL := mul_nonneg hε (dotProduct_predStiffnessMat_mulVec_nonneg M_O x)
  have hxx : x ⬝ᵥ x = ‖ex‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [ex, sq]
  have hcs : x ⬝ᵥ w ≤ ‖ex‖ * ‖ew‖ := by
    rw [show x ⬝ᵥ w = @inner ℝ _ _ ew ex from by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [ex, ew, mul_comm]]
    exact (real_inner_le_norm ew ex).trans_eq (mul_comm _ _)
  have hineq : (dt / 2) * ‖ex‖ ^ 2 ≤ ‖ex‖ * ‖ew‖ := by rw [← hxx]; linarith
  rcases eq_or_lt_of_le (norm_nonneg ex) with hex0 | hex_pos
  · rw [← hex0]; positivity
  · have hdiv : (dt / 2) * ‖ex‖ ≤ ‖ew‖ := by nlinarith [hex_pos]
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 / dt)
    have hcancel : (2 / dt) * ((dt / 2) * ‖ex‖) = ‖ex‖ := by field_simp [hdt.ne']
    linarith

theorem sum_sq_bgkPredMat_inv_mulVec_le (M_O : ℕ) {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 ≤ ε)
    (w : Fin (M_O * (M_O + 1) / 2) → ℝ) :
    ∑ i, (((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
        ε • predStiffnessMat M_O)⁻¹ *ᵥ w) i ^ 2 ≤ (2 / dt) ^ 2 * ∑ i, w i ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (euclideanNorm_bgkPredMat_inv_mulVec_le M_O hdt hε w) 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  simpa using hsq

/-- **Quantitative `O(ε)` error bound** in the `ε → 0⁺` asymptotic-preserving limit. -/
theorem euclideanNorm_bgkPredMat_inv_mulVec_sub_le (M_O : ℕ) {dt ε : ℝ} (hdt : 0 < dt)
    (hε : 0 ≤ ε) (w : Fin (M_O * (M_O + 1) / 2) → ℝ) :
    ‖(EuclideanSpace.equiv (Fin (M_O * (M_O + 1) / 2)) ℝ).symm
        (((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
          ε • predStiffnessMat M_O)⁻¹ *ᵥ w - (2 / dt) • w)‖ ≤
      ε * (4 / dt ^ 2) * ‖(EuclideanSpace.equiv (Fin (M_O * (M_O + 1) / 2)) ℝ).symm
        (predStiffnessMat M_O *ᵥ w)‖ := by
  let A := (dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
    ε • predStiffnessMat M_O
  have hdet := A.isUnit_iff_isUnit_det.mp (isUnit_bgkPredMat M_O hdt hε)
  have hdiff : A⁻¹ *ᵥ w - (2 / dt) • w = A⁻¹ *ᵥ (-(2 * ε / dt) • (predStiffnessMat M_O *ᵥ w)) := by
    calc A⁻¹ *ᵥ w - (2 / dt) • w
        = A⁻¹ *ᵥ (A *ᵥ (A⁻¹ *ᵥ w - (2 / dt) • w)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (-(2 * ε / dt) • (predStiffnessMat M_O *ᵥ w)) := by
          congr 1; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet,
            Matrix.one_mulVec]
          dsimp only [A]; rw [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec, smul_add, smul_smul, smul_smul]
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hdt.ne']; ring
  rw [show ((dt / 2) • (1 : Matrix _ _ ℝ) + ε • predStiffnessMat M_O)⁻¹ *ᵥ w - (2 / dt) • w =
    A⁻¹ *ᵥ (-(2 * ε / dt) • (predStiffnessMat M_O *ᵥ w)) from hdiff]
  refine (euclideanNorm_bgkPredMat_inv_mulVec_le M_O hdt hε _).trans_eq ?_
  rw [show (EuclideanSpace.equiv (Fin (M_O * (M_O + 1) / 2)) ℝ).symm
      (-(2 * ε / dt) • (predStiffnessMat M_O *ᵥ w)) = (-(2 * ε / dt)) •
      (EuclideanSpace.equiv (Fin (M_O * (M_O + 1) / 2)) ℝ).symm
        (predStiffnessMat M_O *ᵥ w) from rfl,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]; ring

/-- **Asymptotic limit as `ε → 0⁺`** of the BGK prediction operator (`numerics_bgk.tex:468`). -/
theorem tendsto_bgkPredMat_inv_mulVec (M_O : ℕ) {dt : ℝ} (hdt : 0 < dt)
    (w : Fin (M_O * (M_O + 1) / 2) → ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2))
        (Fin (M_O * (M_O + 1) / 2)) ℝ) + ε • predStiffnessMat M_O)⁻¹ *ᵥ w)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 / dt) • w)) := by
  rw [tendsto_pi_nhds]; intro i
  let C : ℝ := (4 / dt ^ 2) * ‖(EuclideanSpace.equiv (Fin (M_O * (M_O + 1) / 2)) ℝ).symm
    (predStiffnessMat M_O *ᵥ w)‖
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ C * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h : Filter.Tendsto (fun ε : ℝ ↦ C * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (C * 0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).const_mul C
    simpa only [mul_zero] using h
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos.and (hlim.eventually (gt_mem_nhds hδ))] with ε ⟨hε_pos, hCε⟩
  have hnorm := euclideanNorm_bgkPredMat_inv_mulVec_sub_le M_O hdt hε_pos.le w
  have hcoord := PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℝ).symm
    (((dt / 2) • (1 : Matrix _ _ ℝ) + ε • predStiffnessMat M_O)⁻¹ *ᵥ w - (2 / dt) • w)) i
  rw [Real.norm_eq_abs] at hcoord
  rw [Real.dist_eq]; exact hcoord.trans_lt (hnorm.trans_lt (by dsimp only [C] at hCε; linarith))

end PredictionStiffness

/-! ### 6. BGK Nodal/Modal Matrices (`C1, C2, C3, C4`) and Radau Operators -/

section BGKMatricesAndRadau

/-- Tensor-product Gauss–Legendre node `(τ_a, ξ_a) ∈ (-1, 1)²`. -/
def tensorGLNode (M_O : ℕ) (a : Fin (M_O * M_O)) : ℝ × ℝ :=
  (glNode M_O (finProdFinEquiv.symm a).1, glNode M_O (finProdFinEquiv.symm a).2)
theorem tensorGLNode_def (M_O : ℕ) (a : Fin (M_O * M_O)) : tensorGLNode M_O a =
    (glNode M_O (finProdFinEquiv.symm a).1, glNode M_O (finProdFinEquiv.symm a).2) := rfl
@[simp, grind =] theorem tensorGLNode_finProdFinEquiv (M_O : ℕ) (i j : Fin M_O) :
    tensorGLNode M_O (finProdFinEquiv (i, j)) = (glNode M_O i, glNode M_O j) := by
  rw [tensorGLNode_def, Equiv.symm_apply_apply]
/-- Tensor-product Gauss–Legendre weight `ω_a = ω_i ω_j`. -/
def tensorGLWeight (M_O : ℕ) (a : Fin (M_O * M_O)) : ℝ :=
  glWeight M_O (finProdFinEquiv.symm a).1 * glWeight M_O (finProdFinEquiv.symm a).2
theorem tensorGLWeight_def (M_O : ℕ) (a : Fin (M_O * M_O)) : tensorGLWeight M_O a =
    glWeight M_O (finProdFinEquiv.symm a).1 * glWeight M_O (finProdFinEquiv.symm a).2 := rfl
@[simp, grind =] theorem tensorGLWeight_finProdFinEquiv (M_O : ℕ) (i j : Fin M_O) :
    tensorGLWeight M_O (finProdFinEquiv (i, j)) = glWeight M_O i * glWeight M_O j := by
  rw [tensorGLWeight_def, Equiv.symm_apply_apply]
theorem tensorGLWeight_pos (M_O : ℕ) (a : Fin (M_O * M_O)) : 0 < tensorGLWeight M_O a :=
  mul_pos (glWeight_pos M_O _) (glWeight_pos M_O _)
theorem sum_tensorGLWeight {M_O : ℕ} (hM : 0 < M_O) :
    ∑ a : Fin (M_O * M_O), tensorGLWeight M_O a = 4 := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [tensorGLWeight_finProdFinEquiv, ← Finset.mul_sum, sum_glWeight hM, ← Finset.sum_mul,
    sum_glWeight hM]; norm_num
/-- Space-time modal-to-nodal matrix `C^1 ∈ ℝ^{M_O² × M_P}` (`(7.10)` in `numerics_bgk.tex`). -/
def C1mat (M_O : ℕ) : Matrix (Fin (M_O * M_O)) (Fin (M_O * (M_O + 1) / 2)) ℝ :=
  Matrix.of fun a b ↦ dgSpaceTimeBasisFun M_O b (tensorGLNode M_O a).1 (tensorGLNode M_O a).2
theorem C1mat_def (M_O : ℕ) : C1mat M_O = Matrix.of fun a b ↦
    dgSpaceTimeBasisFun M_O b (tensorGLNode M_O a).1 (tensorGLNode M_O a).2 := rfl
@[simp, grind =] theorem C1mat_apply (M_O : ℕ) (a : Fin (M_O * M_O))
    (b : Fin (M_O * (M_O + 1) / 2)) :
    C1mat M_O a b = dgSpaceTimeBasisFun M_O b (tensorGLNode M_O a).1 (tensorGLNode M_O a).2 := rfl
/-- Space-time nodal-to-modal matrix `C^2 ∈ ℝ^{M_P × M_O²}` (`(7.11)` in `numerics_bgk.tex`). -/
def C2mat (M_O : ℕ) : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * M_O)) ℝ :=
  Matrix.of fun b a ↦ (tensorGLWeight M_O a / 4) *
    dgSpaceTimeBasisFun M_O b (tensorGLNode M_O a).1 (tensorGLNode M_O a).2
theorem C2mat_def (M_O : ℕ) : C2mat M_O = Matrix.of fun b a ↦ (tensorGLWeight M_O a / 4) *
    dgSpaceTimeBasisFun M_O b (tensorGLNode M_O a).1 (tensorGLNode M_O a).2 := rfl
@[simp, grind =] theorem C2mat_apply (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2))
    (a : Fin (M_O * M_O)) : C2mat M_O b a = (tensorGLWeight M_O a / 4) *
      dgSpaceTimeBasisFun M_O b (tensorGLNode M_O a).1 (tensorGLNode M_O a).2 := rfl
/-- **Exact space-time left inverse identity** (`(7.12)`): `C^2 * C^1 = I ∈ ℝ^{M_P × M_P}`. -/
theorem C2mat_mul_C1mat (M_O : ℕ) : C2mat M_O * C1mat M_O = 1 := by
  ext b c
  rw [Matrix.mul_apply, Matrix.one_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [C2mat_apply, C1mat_apply, tensorGLWeight_finProdFinEquiv, tensorGLNode_finProdFinEquiv]
  rw [show (∑ i : Fin M_O, ∑ j : Fin M_O, (glWeight M_O i * glWeight M_O j / 4) *
        dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j) *
        dgSpaceTimeBasisFun M_O c (glNode M_O i) (glNode M_O j)) = (1 / 4 : ℝ) *
      ∑ i : Fin M_O, ∑ j : Fin M_O, glWeight M_O i * glWeight M_O j *
        dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j) *
        dgSpaceTimeBasisFun M_O c (glNode M_O i) (glNode M_O j) by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring, sum_glWeight_mul_dgSpaceTimeBasisFun_mul]
/-- Spatial modal-to-nodal matrix `C^3 ∈ ℝ^{M_O × M_O}` (`(7.17)` in `numerics_bgk.tex`). -/
def C3mat (M_O : ℕ) : Matrix (Fin M_O) (Fin M_O) ℝ :=
  Matrix.of fun a b ↦ dgBasisFun b.val (glNode M_O a)
theorem C3mat_def (M_O : ℕ) :
    C3mat M_O = Matrix.of fun a b ↦ dgBasisFun b.val (glNode M_O a) := rfl
@[simp, grind =] theorem C3mat_apply (M_O : ℕ) (a b : Fin M_O) :
    C3mat M_O a b = dgBasisFun b.val (glNode M_O a) := rfl
/-- Spatial nodal-to-modal matrix `C^4 ∈ ℝ^{M_O × M_O}` (`(7.18)` in `numerics_bgk.tex`). -/
def C4mat (M_O : ℕ) : Matrix (Fin M_O) (Fin M_O) ℝ :=
  Matrix.of fun b a ↦ (glWeight M_O a / 2) * dgBasisFun b.val (glNode M_O a)
theorem C4mat_def (M_O : ℕ) :
    C4mat M_O = Matrix.of fun b a ↦ (glWeight M_O a / 2) * dgBasisFun b.val (glNode M_O a) := rfl
@[simp, grind =] theorem C4mat_apply (M_O : ℕ) (b a : Fin M_O) :
    C4mat M_O b a = (glWeight M_O a / 2) * dgBasisFun b.val (glNode M_O a) := rfl
/-- **Exact 1D inverse identity** (`(7.19)` in `numerics_bgk.tex:250`): `C^4 * C^3 = I`. -/
theorem C4mat_mul_C3mat (M_O : ℕ) : C4mat M_O * C3mat M_O = 1 := by
  ext b c; rw [Matrix.mul_apply, Matrix.one_apply, show (∑ a : Fin M_O, C4mat M_O b a *
      C3mat M_O a c) = (1 / 2 : ℝ) * ∑ a : Fin M_O, glWeight M_O a *
      dgBasisFun b.val (glNode M_O a) * dgBasisFun c.val (glNode M_O a) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [C4mat_apply, C3mat_apply]; ring, sum_glWeight_mul_dgBasisFun_mul b.isLt c.isLt]
  simp [Fin.val_inj]
theorem C3mat_mul_C4mat (M_O : ℕ) : C3mat M_O * C4mat M_O = 1 :=
  mul_eq_one_comm.mp (C4mat_mul_C3mat M_O)
theorem isUnit_C3mat (M_O : ℕ) : IsUnit (C3mat M_O) :=
  ⟨⟨C3mat M_O, C4mat M_O, C3mat_mul_C4mat M_O, C4mat_mul_C3mat M_O⟩, rfl⟩
theorem isUnit_C4mat (M_O : ℕ) : IsUnit (C4mat M_O) :=
  ⟨⟨C4mat M_O, C3mat M_O, C4mat_mul_C3mat M_O, C3mat_mul_C4mat M_O⟩, rfl⟩
/-- Explicit flipped Gauss–Radau interior operator `R ∈ ℝ^{M_O × M_P}` (`(7.23)`). -/
def radauExplicitMat : (M_O : ℕ) → Matrix (Fin M_O) (Fin (M_O * (M_O + 1) / 2)) ℝ
  | 0 => 0
  | m + 1 => Matrix.of fun i b ↦ (1 / 2 : ℝ) * ∑ k : Fin (m + 1), ∑ ℓ : Fin m,
      glWeight (m + 1) k * Quadrature.flgrWeight (m + 1) ℓ.castSucc *
        dgBasisFun i.val (glNode (m + 1) k) *
        dgSpaceTimeBasisFun (m + 1) b (Quadrature.flgrNode (m + 1) ℓ.castSucc) (glNode (m + 1) k)
theorem radauExplicitMat_def (M_O : ℕ) : radauExplicitMat M_O = match M_O with
    | 0 => 0
    | m + 1 => Matrix.of fun i b ↦ (1 / 2 : ℝ) * ∑ k : Fin (m + 1), ∑ ℓ : Fin m,
        glWeight (m + 1) k * Quadrature.flgrWeight (m + 1) ℓ.castSucc *
          dgBasisFun i.val (glNode (m + 1) k) * dgSpaceTimeBasisFun (m + 1) b
            (Quadrature.flgrNode (m + 1) ℓ.castSucc) (glNode (m + 1) k) := by cases M_O <;> rfl
@[simp] theorem radauExplicitMat_zero : radauExplicitMat 0 = 0 := rfl
@[simp, grind =] theorem radauExplicitMat_succ_apply (m : ℕ) (i : Fin (m + 1))
    (b : Fin ((m + 1) * (m + 1 + 1) / 2)) : radauExplicitMat (m + 1) i b = (1 / 2 : ℝ) *
      ∑ k : Fin (m + 1), ∑ ℓ : Fin m, glWeight (m + 1) k *
        Quadrature.flgrWeight (m + 1) ℓ.castSucc * dgBasisFun i.val (glNode (m + 1) k) *
        dgSpaceTimeBasisFun (m + 1) b (Quadrature.flgrNode (m + 1) ℓ.castSucc)
          (glNode (m + 1) k) := rfl
/-- Reciprocal right-endpoint flipped Gauss–Radau weight `r = 1 / ω^R_{M_O}` (`(7.23)`). -/
def radauRatio : ℕ → ℝ
  | 0 => 0 | m + 1 => 1 / Quadrature.flgrWeight (m + 1) (Fin.last m)
theorem radauRatio_def (M_O : ℕ) : radauRatio M_O =
    match M_O with | 0 => 0 | m + 1 => 1 / Quadrature.flgrWeight (m + 1) (Fin.last m) := by
  cases M_O <;> rfl
theorem radauRatio_eq_div_flgrWeight {M_O : ℕ} (hM : 0 < M_O) :
    radauRatio M_O = 1 / Quadrature.flgrWeight M_O ⟨M_O - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'; rfl
/-- Closed form `radauRatio M_O = (M_O : ℝ) ^ 2 / 2` for `0 < M_O`. -/
theorem radauRatio_eq {M_O : ℕ} (hM : 0 < M_O) : radauRatio M_O = (M_O : ℝ) ^ 2 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [show radauRatio (m + 1) = 1 / Quadrature.flgrWeight (m + 1) (Fin.last m) from rfl,
    Quadrature.flgrWeight_last m, one_div_div]; push_cast; ring
theorem radauRatio_pos {M_O : ℕ} (hM : 0 < M_O) : 0 < radauRatio M_O := by
  rw [radauRatio_eq hM]; positivity
/-- 1D flipped Gauss–Radau quadrature split at `τ = 1` for polynomials of degree `≤ 2 * m`. -/
theorem integral_poly_eq_sum_flgrWeight_split (m : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * m) :
    ∫ τ in (-1 : ℝ)..1, p.eval τ =
      (∑ ℓ : Fin m, Quadrature.flgrWeight (m + 1) ℓ.castSucc *
        p.eval (Quadrature.flgrNode (m + 1) ℓ.castSucc)) + (1 / radauRatio (m + 1)) * p.eval 1 := by
  rw [Quadrature.integral_poly_eq_sum_flgrWeight m hp, Fin.sum_univ_castSucc,
    Quadrature.flgrNode_last,
    show radauRatio (m + 1) = 1 / Quadrature.flgrWeight (m + 1) (Fin.last m) from rfl,
    one_div_one_div]

/-- **2D Legendre-in-space / Radau-in-time quadrature exactness** (`(7.20)`, `numerics_bgk.tex`). -/
theorem integral_eval_eq_sum_glWeight_flgrWeight (m : ℕ) {p : MvPolynomial (Fin 2) ℝ}
    (hpτ : p.degreeOf 0 ≤ 2 * m) (hpξ : p.degreeOf 1 < 2 * (m + 1)) :
    ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, MvPolynomial.eval ![τ, ξ] p =
      ∑ k : Fin (m + 1), ∑ ℓ : Fin (m + 1),
        glWeight (m + 1) k * Quadrature.flgrWeight (m + 1) ℓ *
          MvPolynomial.eval ![Quadrature.flgrNode (m + 1) ℓ, glNode (m + 1) k] p := by
  have hdecomp : p = ∑ d ∈ p.support,
      MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    conv_lhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]
  have hev : ∀ d (τ ξ : ℝ), MvPolynomial.eval ![τ, ξ]
      (MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) =
      (p.coeff d * τ ^ d 0) * ξ ^ d 1 := fun _ _ _ ↦ by simp
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp_rw [map_sum, hev, fun τ : ℝ ↦ show ∫ ξ in (-1 : ℝ)..1, ∑ d ∈ p.support,
      (p.coeff d * τ ^ d 0) * ξ ^ d 1 = ∑ d ∈ p.support, (p.coeff d * τ ^ d 0) *
      ∫ ξ in (-1 : ℝ)..1, ξ ^ d 1 by
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1]
    exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _]
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous fun τ : ℝ ↦ _).intervalIntegrable (-1) 1,
    show (∑ k : Fin (m + 1), ∑ ℓ : Fin (m + 1), glWeight (m + 1) k * Quadrature.flgrWeight (m + 1) ℓ
        * ∑ d ∈ p.support, (p.coeff d * Quadrature.flgrNode (m + 1) ℓ ^ d 0) *
          glNode (m + 1) k ^ d 1) =
      ∑ d ∈ p.support, ∑ k : Fin (m + 1), ∑ ℓ : Fin (m + 1),
        glWeight (m + 1) k * Quadrature.flgrWeight (m + 1) ℓ *
          ((p.coeff d * Quadrature.flgrNode (m + 1) ℓ ^ d 0) * glNode (m + 1) k ^ d 1) by
      simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d 0 ≤ 2 * m :=
    (MvPolynomial.degreeOf_le_iff (n := 0) (f := p) (d := 2 * m)).mp hpτ d hd
  have hd1 : d 1 < 2 * (m + 1) := (MvPolynomial.degreeOf_eq_sup 1 p ▸ Finset.le_sup hd).trans_lt hpξ
  have hpow : ∀ n : ℕ, ∫ t in (-1 : ℝ)..1, t ^ n =
      ∫ t in (-1 : ℝ)..1, ((Polynomial.X : ℝ[X]) ^ n).eval t := fun _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ by rw [Polynomial.eval_pow, Polynomial.eval_X]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hpow (d 0),
    hpow (d 1), Quadrature.integral_poly_eq_sum_flgrWeight m
      ((Polynomial.natDegree_X_pow_le (d 0)).trans hd0),
    glQuad_exact (m + 1) ((Polynomial.natDegree_X_pow_le (d 1)).trans_lt hd1)]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact Radau quadrature factorization** for bivariate polynomials of degree `≤ 2 * m`. -/
theorem radau_quadrature_factorization_poly (m : ℕ) {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.totalDegree ≤ 2 * m) :
    ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, MvPolynomial.eval ![τ, ξ] p =
      (∑ k : Fin (m + 1), ∑ ℓ : Fin m,
        glWeight (m + 1) k * Quadrature.flgrWeight (m + 1) ℓ.castSucc *
          MvPolynomial.eval ![Quadrature.flgrNode (m + 1) ℓ.castSucc, glNode (m + 1) k] p) +
      (1 / radauRatio (m + 1)) * ∑ k : Fin (m + 1),
        glWeight (m + 1) k * MvPolynomial.eval ![1, glNode (m + 1) k] p := by
  rw [integral_eval_eq_sum_glWeight_flgrWeight m
    ((MvPolynomial.degreeOf_le_totalDegree p 0).trans hp)
    ((MvPolynomial.degreeOf_le_totalDegree p 1).trans_lt (by omega))]
  simp_rw [fun k : Fin (m + 1) ↦ show (∑ ℓ : Fin (m + 1), glWeight (m + 1) k *
        Quadrature.flgrWeight (m + 1) ℓ * MvPolynomial.eval
          ![Quadrature.flgrNode (m + 1) ℓ, glNode (m + 1) k] p) =
      (∑ ℓ : Fin m, glWeight (m + 1) k * Quadrature.flgrWeight (m + 1) ℓ.castSucc *
        MvPolynomial.eval ![Quadrature.flgrNode (m + 1) ℓ.castSucc, glNode (m + 1) k] p) +
      (1 / radauRatio (m + 1)) * (glWeight (m + 1) k * MvPolynomial.eval ![1, glNode (m + 1) k] p)
      from by rw [Fin.sum_univ_castSucc, Quadrature.flgrNode_last,
        show radauRatio (m + 1) = 1 / Quadrature.flgrWeight (m + 1) (Fin.last m) from rfl,
        one_div_one_div]; ring, Finset.sum_add_distrib, Finset.mul_sum]

/-- **Exact Radau quadrature factorization `(7.22)`** (`numerics_bgk.tex:279-289`). -/
theorem radau_quadrature_factorization (m : ℕ)
    (v : Fin ((m + 1) * (m + 1 + 1) / 2) → ℝ) (i : Fin (m + 1)) :
    (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        dgBasisFun i.val ξ *
          (∑ b : Fin ((m + 1) * (m + 1 + 1) / 2), v b * dgSpaceTimeBasisFun (m + 1) b τ ξ) =
      (radauExplicitMat (m + 1) *ᵥ v) i +
        (1 / radauRatio (m + 1)) *
          (C4mat (m + 1) *ᵥ fun k ↦
            ∑ b : Fin ((m + 1) * (m + 1 + 1) / 2),
              v b * dgSpaceTimeBasisFun (m + 1) b 1 (glNode (m + 1) k)) i := by
  let p : MvPolynomial (Fin 2) ℝ := Polynomial.aeval (MvPolynomial.X (1 : Fin 2))
    (dgBasisPoly i.val) * ∑ b, MvPolynomial.C (v b) * dgSpaceTimeBasisMvPoly (m + 1) b
  have hp_eval : ∀ τ ξ : ℝ, MvPolynomial.eval ![τ, ξ] p = dgBasisFun i.val ξ *
      ∑ b, v b * dgSpaceTimeBasisFun (m + 1) b τ ξ := fun _ _ ↦ by
    simp only [p, map_mul, eval_aeval_mvPoly, eval_dgBasisPoly, map_sum, MvPolynomial.eval_C,
      eval_dgSpaceTimeBasisMvPoly]; rfl
  have hp_deg : p.totalDegree ≤ 2 * m := by
    have h1 := (totalDegree_aeval_X_le (dgBasisPoly i.val) 1).trans
      (by rw [natDegree_dgBasisPoly]; omega : (dgBasisPoly i.val).natDegree ≤ m)
    have h2 : (∑ b : Fin ((m + 1) * (m + 1 + 1) / 2),
        MvPolynomial.C (v b) * dgSpaceTimeBasisMvPoly (m + 1) b).totalDegree ≤ m := by
      refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun b _ ↦ ?_)
      have hmem := dgSpaceTimeBasisMvPoly_mem_restrictTotalDegree (m + 1) b
      rw [MvPolynomial.mem_restrictTotalDegree] at hmem
      exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C]; omega)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hfac := radau_quadrature_factorization_poly m hp_deg
  simp_rw [hp_eval] at hfac; rw [hfac, mul_add]; congr 1
  · simp_rw [Matrix.mulVec, dotProduct, radauExplicitMat_succ_apply, Finset.mul_sum]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [mul_left_comm (1 / 2 : ℝ) (1 / radauRatio (m + 1)), Finset.mul_sum]; congr 1
    simp_rw [Matrix.mulVec, dotProduct, C4mat_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact Radau quadrature factorization `(7.22)` stated for any `M_O > 0`. -/
theorem radau_quadrature_factorization_of_pos {M_O : ℕ} (hM : 0 < M_O)
    (v : Fin (M_O * (M_O + 1) / 2) → ℝ) (i : Fin M_O) :
    (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, dgBasisFun i.val ξ *
        (∑ b : Fin (M_O * (M_O + 1) / 2), v b * dgSpaceTimeBasisFun M_O b τ ξ) =
      (radauExplicitMat M_O *ᵥ v) i + (1 / radauRatio M_O) * (C4mat M_O *ᵥ fun k ↦
        ∑ b : Fin (M_O * (M_O + 1) / 2), v b * dgSpaceTimeBasisFun M_O b 1 (glNode M_O k)) i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  exact radau_quadrature_factorization m v i

end BGKMatricesAndRadau

end Papers.arxiv_2111_03709

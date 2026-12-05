module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Gabriel Peyré, Marco Cuturi,
   "Linear-Time Gromov Wasserstein Distances using Low Rank Couplings and Costs",
   arXiv:2106.01128, https://arxiv.org/abs/2106.01128. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2106_01128.GromovWasserstein
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Matrix Norms, KL Strong Convexity, and Fréchet Gradients

This module develops the analytical toolkit underlying Section 4 and Appendix A.2 of
Scetbon–Peyré–Cuturi (`arXiv:2106.01128`): mixed spectral/Frobenius matrix-norm bounds,
exact coordinate and strong-convexity estimates for the joint KL divergence on `𝒞(a, b, r, α)`,
and rigorous Fréchet gradient computations for `H_neg` and `F_ε`.

## Main results

* `spectralNorm_le_frobNorm`, `frobNorm_mul_le_spectralNorm_mul_frobNorm`,
  `frobNorm_mul_le_frobNorm_mul_spectralNorm`, `frobNorm_le_one_of_nonneg_sum_one`: mixed
  spectral–Frobenius inequalities.
* `klDiv_eq_sum`, `symKL_eq_inner_gradNegEntropy`, `klDiv_nonneg`, `half_norm_sq_le_klDiv`,
  `norm_sub_le_norm_gradNegEntropy_sub`, `l1Norm_sq_le_three_mul_symKL`, `norm_sq_le_symKL`:
  generalized KL identities and strong-convexity bounds in `ℓ₂` and `ℓ₁`.
* `hasGradientAt_negEntropy`, `hasGradientAt_gwObjF_zero`, `hasGradientAt_gwObjF`: rigorous
  Fréchet gradients of `H_neg` and `F_ε` (Appendix A.2, L1045–1047, with the exact `+4` sign
  on `∇_g F_ε`).
-/

public section

open scoped Matrix BigOperators RealInnerProductSpace
open Cslib.MachineLearning.OnlineLearning.OCO

namespace Papers.arxiv_2106_01128

universe u

/-! ### Matrix norm inequalities (spectral and Frobenius) -/

section MatrixNorms

variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]

open scoped Matrix.Norms.Frobenius in
private theorem frobNorm_eq_frobenius_norm (A : Matrix n m ℝ) :
    frobNorm A = ‖A‖ := by
  rw [frobNorm_eq_sqrt, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- `frobNorm` satisfies the triangle inequality. -/
theorem frobNorm_add_le (A B : Matrix n m ℝ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm_eq_frobenius_norm] using norm_add_le A B

/-- `frobNorm` is invariant under negation. -/
theorem frobNorm_neg (A : Matrix n m ℝ) : frobNorm (-A) = frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm_eq_frobenius_norm] using norm_neg A

/-- `frobNorm` is homogeneous under scalar multiplication. -/
theorem frobNorm_smul (c : ℝ) (A : Matrix n m ℝ) : frobNorm (c • A) = |c| * frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm_eq_frobenius_norm, Real.norm_eq_abs] using norm_smul c A

/-- `frobNorm` is invariant under transposition. -/
theorem frobNorm_transpose (A : Matrix n m ℝ) : frobNorm Aᵀ = frobNorm A := by
  rw [frobNorm_eq_sqrt, frobNorm_eq_sqrt]
  congr 1
  rw [Finset.sum_comm]
  rfl

/-- Frobenius norm of a diagonal matrix equals the `ℓ₂` norm of its diagonal entries. -/
theorem frobNorm_diagonal [DecidableEq n] (v : n → ℝ) :
    frobNorm (Matrix.diagonal v) = Real.sqrt (∑ i, v i ^ 2) := by
  rw [frobNorm_eq_sqrt]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- The spectral (`ℓ₂` operator) norm is bounded above by the Frobenius norm. -/
theorem spectralNorm_le_frobNorm [DecidableEq m] (A : Matrix n m ℝ) :
    spectralNorm A ≤ frobNorm A := by
  rw [spectralNorm_eq]
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun v ↦ ?_
  have hsq :
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := n) (n := m)).trans
        LinearMap.toContinuousLinearMap A) v‖ ^ 2 ≤ (frobNorm A * ‖v‖) ^ 2 := by
    rw [mul_pow, frobNorm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, LinearEquiv.trans_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    calc
      ∑ i, (A *ᵥ v.ofLp) i ^ 2
          = ∑ i, (∑ j, A i j * v.ofLp j) ^ 2 := rfl
      _ ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, v.ofLp j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v.ofLp j)
      _ = (∑ i, ∑ j, A i j ^ 2) * (∑ j, v.ofLp j ^ 2) := (Finset.sum_mul _ _ _).symm
  nlinarith [norm_nonneg (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := n) (n := m)).trans
    LinearMap.toContinuousLinearMap A) v), mul_nonneg (frobNorm_nonneg A) (norm_nonneg v)]

/-- Mixed spectral–Frobenius submultiplicativity `‖A B‖_F ≤ ‖A‖₂ ‖B‖_F`. -/
theorem frobNorm_mul_le_spectralNorm_mul_frobNorm [DecidableEq m]
    (A : Matrix n m ℝ) (B : Matrix m k ℝ) :
    frobNorm (A * B) ≤ spectralNorm A * frobNorm B := by
  have hsq : frobNorm (A * B) ^ 2 ≤ (spectralNorm A * frobNorm B) ^ 2 := by
    rw [frobNorm_sq_eq, mul_pow, frobNorm_sq_eq]
    rw [Finset.sum_comm]
    calc
      ∑ l, ∑ i, (A * B) i l ^ 2
          ≤ ∑ l, spectralNorm A ^ 2 * ∑ j, B j l ^ 2 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        set v : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm (fun j ↦ B j l)
        have hmv :
            ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ v.ofLp)‖ ≤ spectralNorm A * ‖v‖ := by
          rw [spectralNorm_eq]
          open scoped Matrix.Norms.L2Operator in
          exact Matrix.l2_opNorm_mulVec A v
        have hsqv :
            ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ v.ofLp)‖ ^ 2 ≤
              (spectralNorm A * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hmv 2
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hsqv
        have hlhs :
            ∑ i, ‖((EuclideanSpace.equiv n ℝ).symm (A *ᵥ v.ofLp)).ofLp i‖ ^ 2 =
              ∑ i, (A * B) i l ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          rfl
        have hrhs : ∑ j, ‖v.ofLp j‖ ^ 2 = ∑ j, B j l ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          rfl
        rwa [hlhs, hrhs] at hsqv
      _ = spectralNorm A ^ 2 * ∑ l, ∑ j, B j l ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = spectralNorm A ^ 2 * ∑ j, ∑ l, B j l ^ 2 := by rw [Finset.sum_comm]
  nlinarith [frobNorm_nonneg (A * B), mul_nonneg (spectralNorm_nonneg A) (frobNorm_nonneg B)]

/-- Spectral norm is invariant under transposition of real matrices. -/
theorem spectralNorm_transpose [DecidableEq n] [DecidableEq m] (A : Matrix n m ℝ) :
    spectralNorm Aᵀ = spectralNorm A := by
  rw [spectralNorm_eq, spectralNorm_eq]
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

/-- Mixed Frobenius–spectral submultiplicativity `‖A B‖_F ≤ ‖A‖_F ‖B‖₂`. -/
theorem frobNorm_mul_le_frobNorm_mul_spectralNorm [DecidableEq k]
    (A : Matrix n m ℝ) (B : Matrix m k ℝ) :
    frobNorm (A * B) ≤ frobNorm A * spectralNorm B := by
  classical
  calc
    frobNorm (A * B) = frobNorm (A * B)ᵀ := (frobNorm_transpose _).symm
    _ = frobNorm (Bᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
    _ ≤ spectralNorm Bᵀ * frobNorm Aᵀ := frobNorm_mul_le_spectralNorm_mul_frobNorm Bᵀ Aᵀ
    _ = frobNorm A * spectralNorm B := by rw [spectralNorm_transpose, frobNorm_transpose, mul_comm]

/-- Spectral norm of a diagonal matrix is bounded by any uniform bound on its entries. -/
theorem spectralNorm_diagonal_le [DecidableEq n] {v : n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i, |v i| ≤ M) :
    spectralNorm (Matrix.diagonal v) ≤ M := by
  rw [spectralNorm_eq]
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hM]
  intro i
  simpa only [Real.norm_eq_abs] using hv i

/-- Every nonnegative matrix whose entries sum to `1` has Frobenius norm at most `1`. -/
theorem frobNorm_le_one_of_nonneg_sum_one {M : Matrix n m ℝ}
    (h0 : ∀ i j, 0 ≤ M i j) (hsum : ∑ i, ∑ j, M i j = 1) :
    frobNorm M ≤ 1 := by
  have hle : ∀ i j, M i j ≤ 1 := fun i j ↦ by
    have h1 : M i j ≤ ∑ j', M i j' :=
      Finset.single_le_sum (fun j' _ ↦ h0 i j') (Finset.mem_univ j)
    have h2 : ∑ j', M i j' ≤ ∑ i', ∑ j', M i' j' :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ h0 i' j') (Finset.mem_univ i)
    linarith
  have hsq : frobNorm M ^ 2 ≤ 1 ^ 2 := by
    rw [frobNorm_sq_eq, one_pow]
    calc
      ∑ i, ∑ j, M i j ^ 2 ≤ ∑ i, ∑ j, M i j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by nlinarith [h0 i j, hle i j]
      _ = 1 := hsum
  nlinarith [frobNorm_nonneg M]

/-- The `ℓ₂` norm of the diagonal of a square matrix is at most its Frobenius norm. -/
theorem sqrt_sum_diag_sq_le_frobNorm (M : Matrix n n ℝ) :
    Real.sqrt (∑ i, M i i ^ 2) ≤ frobNorm M := by
  rw [frobNorm_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (M i j)) (Finset.mem_univ i)

end MatrixNorms

/-! ### Entropy, KL divergence, and strong convexity estimates -/

section EntropyEstimates

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]

/-- Explicit entrywise sum formula for the generalized KL divergence `klDiv ξ ζ`. -/
theorem klDiv_eq_sum (ξ ζ : LowRankFactor n m r) :
    klDiv ξ ζ =
      (∑ i, ∑ k, (ξ.Q i k * (Real.log (ξ.Q i k) - Real.log (ζ.Q i k) - 1) + ζ.Q i k)) +
      (∑ j, ∑ k, (ξ.R j k * (Real.log (ξ.R j k) - Real.log (ζ.R j k) - 1) + ζ.R j k)) +
      (∑ k, (ξ.g k * (Real.log (ξ.g k) - Real.log (ζ.g k) - 1) + ζ.g k)) := by
  rw [klDiv_eq_bregmanDiv, bregmanDiv, negEntropy_eq_sum, negEntropy_eq_sum, LowRankFactor.inner_eq]
  simp only [gradNegEntropy_Q, gradNegEntropy_R, gradNegEntropy_g,
    LowRankFactor.sub_Q, LowRankFactor.sub_R, LowRankFactor.sub_g, Matrix.sub_apply, Pi.sub_apply]
  have hQ :
      (∑ i, ∑ k, ξ.Q i k * (Real.log (ξ.Q i k) - 1)) -
        (∑ i, ∑ k, ζ.Q i k * (Real.log (ζ.Q i k) - 1)) -
        (∑ i, ∑ k, Real.log (ζ.Q i k) * (ξ.Q i k - ζ.Q i k)) =
      ∑ i, ∑ k, (ξ.Q i k * (Real.log (ξ.Q i k) - Real.log (ζ.Q i k) - 1) + ζ.Q i k) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hR :
      (∑ j, ∑ k, ξ.R j k * (Real.log (ξ.R j k) - 1)) -
        (∑ j, ∑ k, ζ.R j k * (Real.log (ζ.R j k) - 1)) -
        (∑ j, ∑ k, Real.log (ζ.R j k) * (ξ.R j k - ζ.R j k)) =
      ∑ j, ∑ k, (ξ.R j k * (Real.log (ξ.R j k) - Real.log (ζ.R j k) - 1) + ζ.R j k) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hg :
      (∑ k, ξ.g k * (Real.log (ξ.g k) - 1)) -
        (∑ k, ζ.g k * (Real.log (ζ.g k) - 1)) -
        (∑ k, Real.log (ζ.g k) * (ξ.g k - ζ.g k)) =
      ∑ k, (ξ.g k * (Real.log (ξ.g k) - Real.log (ζ.g k) - 1) + ζ.g k) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Symmetrized KL divergence equals the inner product `⟪∇ H_neg(ξ) - ∇ H_neg(ζ), ξ - ζ⟫`
(Section 4, L671). -/
theorem symKL_eq_inner_gradNegEntropy (ξ ζ : LowRankFactor n m r) :
    klDiv ξ ζ + klDiv ζ ξ = ⟪gradNegEntropy ξ - gradNegEntropy ζ, ξ - ζ⟫ := by
  have h3 := bregmanDiv_three_point negEntropy gradNegEntropy ξ ζ ξ
  rw [bregmanDiv_self, sub_zero, ← klDiv_eq_bregmanDiv, ← klDiv_eq_bregmanDiv] at h3
  exact h3

/-- Scalar KL nonnegativity from `TauCeti`'s `Real.mul_log_sub_mul_log_ge`. -/
theorem scalarKL_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * (Real.log x - Real.log y - 1) + y := by
  have h := Real.mul_log_sub_mul_log_ge hy hx
  linarith

/-- Nonnegativity of `klDiv ξ ζ` for nonnegative `ξ` and strictly positive `ζ`. -/
theorem klDiv_nonneg {ξ ζ : LowRankFactor n m r}
    (hξQ : ∀ i k, 0 ≤ ξ.Q i k) (hξR : ∀ j k, 0 ≤ ξ.R j k) (hξg : ∀ k, 0 ≤ ξ.g k)
    (hζQ : ∀ i k, 0 < ζ.Q i k) (hζR : ∀ j k, 0 < ζ.R j k) (hζg : ∀ k, 0 < ζ.g k) :
    0 ≤ klDiv ξ ζ := by
  rw [klDiv_eq_sum]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      scalarKL_nonneg (hξQ i k) (hζQ i k)
  · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      scalarKL_nonneg (hξR j k) (hζR j k)
  · exact Finset.sum_nonneg fun k _ ↦ scalarKL_nonneg (hξg k) (hζg k)

/-- Scalar quadratic lower bound on KL: `(x - y)² / 2 ≤ x (log x - log y - 1) + y` for
`x ∈ [0, 1]` and `y ∈ (0, 1]`. -/
theorem half_sq_sub_le_scalarKL {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (x - y) ^ 2 / 2 ≤ x * (Real.log x - Real.log y - 1) + y := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp only [zero_sub, neg_sq, zero_mul, zero_add]
    nlinarith
  set φ : ℝ → ℝ := fun t ↦ t * (Real.log t - Real.log y - 1) + y - (t - y) ^ 2 / 2
  have hφy : φ y = 0 := by simp [φ]
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt φ (Real.log t - Real.log y - (t - y)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t := by
      have hd := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.ne')
      convert hd using 1
      field_simp [ht.ne']
    have h2 : HasDerivAt (fun s : ℝ ↦ s * (Real.log y + 1)) (Real.log y + 1) t := by
      simpa using (hasDerivAt_id' t).mul_const (Real.log y + 1)
    have h3 : HasDerivAt (fun s : ℝ ↦ (s - y) ^ 2 / 2) (t - y) t := by
      have hd := (((hasDerivAt_id' t).sub_const y).pow 2).div_const 2
      convert hd using 1
      ring
    have hφeq : φ = fun s ↦ s * Real.log s - s * (Real.log y + 1) + y - (s - y) ^ 2 / 2 := by
      funext s; simp only [φ]; ring
    rw [hφeq]
    convert ((h1.sub h2).add_const y).sub h3 using 1
    ring
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn φ (Set.Icc a b) := by
    intro a b ha t ht
    exact (hderiv t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  rcases le_total x y with hxy | hyx
  · have hanti : AntitoneOn φ (Set.Icc x y) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ Real.log t - Real.log y - (t - y))
        (convex_Icc x y) (hcont x y hxpos) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t (hxpos.trans ht.1)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htpos : 0 < t := hxpos.trans ht.1
        have hlog : Real.log t - Real.log y ≤ t / y - 1 := by
          rw [← Real.log_div htpos.ne' hy0.ne']
          exact Real.log_le_sub_one_of_pos (div_pos htpos hy0)
        have hty : t / y - 1 ≤ t - y := by
          have : t / y - 1 = (t - y) / y := by field_simp [hy0.ne']
          rw [this, div_le_iff₀ hy0]
          nlinarith [ht.2, hy1]
        linarith
    have hge : φ y ≤ φ x := hanti ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    rw [hφy] at hge
    dsimp only [φ] at hge
    linarith
  · have hmono : MonotoneOn φ (Set.Icc y x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t ↦ Real.log t - Real.log y - (t - y))
        (convex_Icc y x) (hcont y x hy0) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t (hy0.trans ht.1)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htpos : 0 < t := hy0.trans ht.1
        have ht1 : t ≤ 1 := ht.2.le.trans hx1
        have hlog : Real.log y - Real.log t ≤ y / t - 1 := by
          rw [← Real.log_div hy0.ne' htpos.ne']
          exact Real.log_le_sub_one_of_pos (div_pos hy0 htpos)
        have hty : t - y ≤ 1 - y / t := by
          have : 1 - y / t = (t - y) / t := by field_simp [htpos.ne']
          rw [this, le_div_iff₀ htpos]
          nlinarith [ht.1, ht1]
        linarith
    have hge : φ y ≤ φ x := hmono ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
    rw [hφy] at hge
    dsimp only [φ] at hge
    linarith

/-- `1`-strong convexity of `H_neg` w.r.t. the Euclidean norm on `𝒞(a, b, r, α)`:
`‖ξ - ζ‖² / 2 ≤ KL(ξ, ζ)` whenever `ξ ∈ 𝒞(a, b, r)` and `ζ ∈ 𝒞₊(a, b, r, α)`. -/
theorem half_norm_sq_le_klDiv {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    {ξ ζ : LowRankFactor n m r} (hξ : ξ ∈ feasibleC a b) (hζ : ζ ∈ feasibleCAlphaPos a b α) :
    ‖ξ - ζ‖ ^ 2 / 2 ≤ klDiv ξ ζ := by
  have hξle := feasibleC_le_one ha hb hξ
  have hζpos := mem_feasibleCAlphaPos_iff.mp hζ
  have hζC := feasibleCAlpha_subset_feasibleC a b α hζpos.1
  have hζle := feasibleC_le_one ha hb hζC
  have hξm := mem_feasibleC_iff.mp hξ
  have hζm := mem_feasibleC_iff.mp hζC
  rw [LowRankFactor.norm_sq_eq, klDiv_eq_sum]
  simp only [LowRankFactor.sub_Q, LowRankFactor.sub_R, LowRankFactor.sub_g, Matrix.sub_apply,
    Pi.sub_apply]
  have hQ : (∑ i, ∑ k, (ξ.Q i k - ζ.Q i k) ^ 2) / 2 ≤
      ∑ i, ∑ k, (ξ.Q i k * (Real.log (ξ.Q i k) - Real.log (ζ.Q i k) - 1) + ζ.Q i k) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ ↦
      half_sq_sub_le_scalarKL (hξm.1 i k) (hξle.1 i k) (hζpos.2.1 i k) (hζle.1 i k)
  have hR : (∑ j, ∑ k, (ξ.R j k - ζ.R j k) ^ 2) / 2 ≤
      ∑ j, ∑ k, (ξ.R j k * (Real.log (ξ.R j k) - Real.log (ζ.R j k) - 1) + ζ.R j k) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ ↦
      half_sq_sub_le_scalarKL (hξm.2.1 j k) (hξle.2.1 j k) (hζpos.2.2 j k) (hζle.2.1 j k)
  have hg : (∑ k, (ξ.g k - ζ.g k) ^ 2) / 2 ≤
      ∑ k, (ξ.g k * (Real.log (ξ.g k) - Real.log (ζ.g k) - 1) + ζ.g k) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ ↦
      half_sq_sub_le_scalarKL (hξm.2.2.1 k).le (hξle.2.2 k) (hζm.2.2.1 k) (hζle.2.2 k)
  linarith

/-- For `x, y ∈ (0, 1]`, `|x - y| ≤ |log x - log y|` (from `TauCeti`'s
`Real.sq_sub_le_mul_sub_mul_log_sub_log`). -/
theorem abs_sub_le_abs_log_sub {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |x - y| ≤ |Real.log x - Real.log y| := by
  have h := Real.sq_sub_le_mul_sub_mul_log_sub_log hx0 hy0 hx1 hy1
  rw [one_mul] at h
  have habs : (x - y) * (Real.log x - Real.log y) ≤ |x - y| * |Real.log x - Real.log y| := by
    rw [← abs_mul]; exact le_abs_self _
  have hsq : |x - y| ^ 2 ≤ |x - y| * |Real.log x - Real.log y| := by
    rw [sq_abs]; exact h.trans habs
  by_cases hxy : |x - y| = 0
  · rw [hxy]; exact abs_nonneg _
  · have hpos : 0 < |x - y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hxy)
    nlinarith

/-- On `𝒞₊(a, b, r, α)`, `‖ξ₁ - ξ₂‖ ≤ ‖∇ H_neg(ξ₁) - ∇ H_neg(ξ₂)‖` (Appendix A.2, L1084). -/
theorem norm_sub_le_norm_gradNegEntropy_sub {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    {ξ₁ ξ₂ : LowRankFactor n m r}
    (h₁ : ξ₁ ∈ feasibleCAlphaPos a b α) (h₂ : ξ₂ ∈ feasibleCAlphaPos a b α) :
    ‖ξ₁ - ξ₂‖ ≤ ‖gradNegEntropy ξ₁ - gradNegEntropy ξ₂‖ := by
  have h₁p := mem_feasibleCAlphaPos_iff.mp h₁
  have h₂p := mem_feasibleCAlphaPos_iff.mp h₂
  have h₁C := feasibleCAlpha_subset_feasibleC a b α h₁p.1
  have h₂C := feasibleCAlpha_subset_feasibleC a b α h₂p.1
  have h₁le := feasibleC_le_one ha hb h₁C
  have h₂le := feasibleC_le_one ha hb h₂C
  have h₁g := (mem_feasibleC_iff.mp h₁C).2.2.1
  have h₂g := (mem_feasibleC_iff.mp h₂C).2.2.1
  have hsq : ‖ξ₁ - ξ₂‖ ^ 2 ≤ ‖gradNegEntropy ξ₁ - gradNegEntropy ξ₂‖ ^ 2 := by
    rw [LowRankFactor.norm_sq_eq, LowRankFactor.norm_sq_eq]
    simp only [LowRankFactor.sub_Q, LowRankFactor.sub_R, LowRankFactor.sub_g, Matrix.sub_apply,
      Pi.sub_apply, gradNegEntropy_Q, gradNegEntropy_R, gradNegEntropy_g]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have hab := abs_sub_le_abs_log_sub (h₁p.2.1 i k) (h₁le.1 i k) (h₂p.2.1 i k) (h₂le.1 i k)
      rw [← sq_abs (ξ₁.Q i k - ξ₂.Q i k), ← sq_abs (Real.log (ξ₁.Q i k) - Real.log (ξ₂.Q i k))]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    · refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have hab := abs_sub_le_abs_log_sub (h₁p.2.2 j k) (h₁le.2.1 j k) (h₂p.2.2 j k) (h₂le.2.1 j k)
      rw [← sq_abs (ξ₁.R j k - ξ₂.R j k), ← sq_abs (Real.log (ξ₁.R j k) - Real.log (ξ₂.R j k))]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    · refine Finset.sum_le_sum fun k _ ↦ ?_
      have hab := abs_sub_le_abs_log_sub (h₁g k) (h₁le.2.2 k) (h₂g k) (h₂le.2.2 k)
      rw [← sq_abs (ξ₁.g k - ξ₂.g k), ← sq_abs (Real.log (ξ₁.g k) - Real.log (ξ₂.g k))]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  nlinarith [norm_nonneg (ξ₁ - ξ₂), norm_nonneg (gradNegEntropy ξ₁ - gradNegEntropy ξ₂)]

/-- Elementary logarithmic bound `2 (p - q)² / (p + q) ≤ (p - q) (log p - log q)` for `p, q > 0`. -/
theorem two_mul_sq_div_add_le_sub_mul_log_sub {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    2 * (p - q) ^ 2 / (p + q) ≤ (p - q) * (Real.log p - Real.log q) := by
  wlog hqp : q ≤ p generalizing p q
  · have h := this hq hp (le_of_not_ge hqp)
    have h1 : 2 * (p - q) ^ 2 / (p + q) = 2 * (q - p) ^ 2 / (q + p) := by ring
    have h2 : (p - q) * (Real.log p - Real.log q) = (q - p) * (Real.log q - Real.log p) := by ring
    linarith
  set t : ℝ := (p - q) / (p + q)
  have hpq : 0 < p + q := add_pos hp hq
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hqp) hpq.le
  have ht1 : t < 1 := by
    rw [div_lt_one hpq]
    linarith
  have hlog_ge : 2 * t ≤ Real.log (1 + t) - Real.log (1 - t) := by
    set ψ : ℝ → ℝ := fun u ↦ Real.log (1 + u) - Real.log (1 - u) - 2 * u
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt ψ (1 / (1 + u) + 1 / (1 - u) - 2) u := by
      intro u hu
      have h1 : 0 < 1 + u := by linarith [hu.1]
      have h2 : 0 < 1 - u := by linarith [hu.2, ht1]
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + u)) u := by
        simpa [one_div] using ((hasDerivAt_id' u).const_add 1).log h1.ne'
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - u)) u := by
        have hd := ((hasDerivAt_id' u).const_sub 1).log h2.ne'
        convert hd using 1
      have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul 2
      convert (hd1.sub hd2).sub hd3 using 1
      ring
    have hmono : MonotoneOn ψ (Set.Icc 0 t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u ↦ 1 / (1 + u) + 1 / (1 - u) - 2)
        (convex_Icc 0 t)
        (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt) ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact (hderiv u ⟨hu.1.le, hu.2.le⟩).hasDerivWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have h1 : 0 < 1 + u := by linarith [hu.1]
        have h2 : 0 < 1 - u := by linarith [hu.2, ht1]
        have hiden : 1 / (1 + u) + 1 / (1 - u) - 2 = 2 * u ^ 2 / ((1 + u) * (1 - u)) := by
          field_simp [h1.ne', h2.ne']
          ring
        rw [hiden]
        positivity
    have hge := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rw [hψ0] at hge
    dsimp only [ψ] at hge
    linarith
  have hratio : Real.log (1 + t) - Real.log (1 - t) = Real.log p - Real.log q := by
    have h1 : 1 + t = 2 * p / (p + q) := by
      dsimp only [t]; field_simp [hpq.ne']; ring
    have h2 : 1 - t = 2 * q / (p + q) := by
      dsimp only [t]; field_simp [hpq.ne']; ring
    rw [h1, h2, Real.log_div (by positivity) hpq.ne', Real.log_div (by positivity) hpq.ne',
      Real.log_mul (by norm_num) hp.ne', Real.log_mul (by norm_num) hq.ne']
    ring
  rw [hratio] at hlog_ge
  have hmul := mul_le_mul_of_nonneg_left hlog_ge (sub_nonneg.mpr hqp)
  calc
    2 * (p - q) ^ 2 / (p + q) = (p - q) * (2 * t) := by
      dsimp only [t]; field_simp [hpq.ne']
    _ ≤ (p - q) * (Real.log p - Real.log q) := hmul

/-- Sharp `1/3`-strong convexity bound in joint `ℓ₁` norm on `𝒞₊(a, b, r, α)`:
`‖ξ - ζ‖₁² ≤ 3 (KL(ξ, ζ) + KL(ζ, ξ))` (repaired sharp version of Section 4, L672–673). -/
theorem l1Norm_sq_le_three_mul_symKL {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    {ξ ζ : LowRankFactor n m r}
    (hξ : ξ ∈ feasibleCAlphaPos a b α) (hζ : ζ ∈ feasibleCAlphaPos a b α) :
    (ξ - ζ).l1Norm ^ 2 ≤ 3 * (klDiv ξ ζ + klDiv ζ ξ) := by
  have hξp := mem_feasibleCAlphaPos_iff.mp hξ
  have hζp := mem_feasibleCAlphaPos_iff.mp hζ
  have hξC := feasibleCAlpha_subset_feasibleC a b α hξp.1
  have hζC := feasibleCAlpha_subset_feasibleC a b α hζp.1
  have hξg := (mem_feasibleC_iff.mp hξC).2.2.1
  have hζg := (mem_feasibleC_iff.mp hζC).2.2.1
  have hsum_add :
      (∑ i, ∑ k, (ξ.Q i k + ζ.Q i k)) + (∑ j, ∑ k, (ξ.R j k + ζ.R j k)) +
        (∑ k, (ξ.g k + ζ.g k)) = 6 := by
    simp only [Finset.sum_add_distrib]
    rw [feasibleC_sum_Q ha hξC, feasibleC_sum_Q ha hζC,
      feasibleC_sum_R hb hξC, feasibleC_sum_R hb hζC,
      (mem_posSimplex_iff.mp (feasibleC_g_mem_posSimplex ha hξC)).2,
      (mem_posSimplex_iff.mp (feasibleC_g_mem_posSimplex ha hζC)).2]
    norm_num
  let u : (n × r) ⊕ (m × r) ⊕ r → ℝ := fun idx ↦ match idx with
    | Sum.inl (i, k) => ξ.Q i k
    | Sum.inr (Sum.inl (j, k)) => ξ.R j k
    | Sum.inr (Sum.inr k) => ξ.g k
  let v : (n × r) ⊕ (m × r) ⊕ r → ℝ := fun idx ↦ match idx with
    | Sum.inl (i, k) => ζ.Q i k
    | Sum.inr (Sum.inl (j, k)) => ζ.R j k
    | Sum.inr (Sum.inr k) => ζ.g k
  have hu : ∀ idx, 0 < u idx := by
    rintro (⟨i, k⟩ | ⟨j, k⟩ | k)
    · exact hξp.2.1 i k
    · exact hξp.2.2 j k
    · exact hξg k
  have hv : ∀ idx, 0 < v idx := by
    rintro (⟨i, k⟩ | ⟨j, k⟩ | k)
    · exact hζp.2.1 i k
    · exact hζp.2.2 j k
    · exact hζg k
  have hl1 : (ξ - ζ).l1Norm = ∑ idx, |u idx - v idx| := by
    rw [LowRankFactor.l1Norm_eq]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, LowRankFactor.sub_Q,
      LowRankFactor.sub_R, LowRankFactor.sub_g, Matrix.sub_apply, Pi.sub_apply, u, v]
    ring
  have hsumuv : ∑ idx, (u idx + v idx) = 6 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, u, v]
    linarith [hsum_add]
  have hsym :
      klDiv ξ ζ + klDiv ζ ξ =
        ∑ idx, (u idx - v idx) * (Real.log (u idx) - Real.log (v idx)) := by
    rw [symKL_eq_inner_gradNegEntropy, LowRankFactor.inner_eq]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, LowRankFactor.sub_Q,
      LowRankFactor.sub_R, LowRankFactor.sub_g, Matrix.sub_apply, Pi.sub_apply,
      gradNegEntropy_Q, gradNegEntropy_R, gradNegEntropy_g, u, v]
    have h1 : ∀ x y : ℝ,
        (Real.log x - Real.log y) * (x - y) = (x - y) * (Real.log x - Real.log y) :=
      fun _ _ ↦ mul_comm _ _
    simp_rw [h1]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun idx ↦ |u idx - v idx| / Real.sqrt (u idx + v idx))
    (fun idx ↦ Real.sqrt (u idx + v idx))
  have hlhs :
      (∑ idx, |u idx - v idx| / Real.sqrt (u idx + v idx) * Real.sqrt (u idx + v idx)) =
        (ξ - ζ).l1Norm := by
    rw [hl1]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hpos : 0 < Real.sqrt (u idx + v idx) := Real.sqrt_pos.mpr (add_pos (hu idx) (hv idx))
    exact div_mul_cancel₀ _ hpos.ne'
  have hrhs1 :
      ∑ idx, (|u idx - v idx| / Real.sqrt (u idx + v idx)) ^ 2 =
        ∑ idx, (u idx - v idx) ^ 2 / (u idx + v idx) := by
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (add_pos (hu idx) (hv idx)).le]
  have hrhs2 : ∑ idx, Real.sqrt (u idx + v idx) ^ 2 = 6 := by
    rw [← hsumuv]
    refine Finset.sum_congr rfl fun idx _ ↦ Real.sq_sqrt (add_pos (hu idx) (hv idx)).le
  rw [hlhs, hrhs1, hrhs2] at hcs
  have h2 :
      2 * ∑ idx, (u idx - v idx) ^ 2 / (u idx + v idx) ≤ klDiv ξ ζ + klDiv ζ ξ := by
    rw [hsym, Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    have := two_mul_sq_div_add_le_sub_mul_log_sub (hu idx) (hv idx)
    simpa only [mul_div_assoc] using this
  linarith

/-- Euclidean lower bound on symmetrized KL: `‖ξ - ζ‖² ≤ KL(ξ, ζ) + KL(ζ, ξ)`. -/
theorem norm_sq_le_symKL {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    {ξ ζ : LowRankFactor n m r}
    (hξ : ξ ∈ feasibleCAlphaPos a b α) (hζ : ζ ∈ feasibleCAlphaPos a b α) :
    ‖ξ - ζ‖ ^ 2 ≤ klDiv ξ ζ + klDiv ζ ξ := by
  have h1 := half_norm_sq_le_klDiv ha hb
    (feasibleCAlpha_subset_feasibleC a b α (feasibleCAlphaPos_subset_feasibleCAlpha a b α hξ)) hζ
  have h2 := half_norm_sq_le_klDiv ha hb
    (feasibleCAlpha_subset_feasibleC a b α (feasibleCAlphaPos_subset_feasibleCAlpha a b α hζ)) hξ
  rw [norm_sub_rev] at h2
  linarith

end EntropyEstimates

/-! ### Exact Fréchet gradient computation of `H_neg` and `F_ε` -/

section GradientCalculus

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]

/-- Exact Fréchet gradient of `negEntropy` at any strictly positive `(Q, R, g)`. -/
theorem hasGradientAt_negEntropy {ξ : LowRankFactor n m r}
    (hQ : ∀ i k, 0 < ξ.Q i k) (hR : ∀ j k, 0 < ξ.R j k) (hg : ∀ k, 0 < ξ.g k) :
    HasGradientAt negEntropy (gradNegEntropy ξ) ξ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ (L : StrongDual ℝ (LowRankFactor n m r)), 0 < L ξ →
      HasFDerivAt (fun ζ ↦ L ζ * (Real.log (L ζ) - 1)) ((Real.log (L ξ)) • L) ξ := by
    intro L hL
    have hd : HasDerivAt (fun t : ℝ ↦ t * (Real.log t - 1)) (Real.log (L ξ)) (L ξ) := by
      have h1 := (hasDerivAt_id' (L ξ)).mul ((Real.hasDerivAt_log hL.ne').sub_const 1)
      convert h1 using 1
      field_simp [hL.ne']
      ring
    have hcomp := hd.comp_hasFDerivAt ξ L.hasFDerivAt
    exact hcomp
  have hQsum : HasFDerivAt
      (fun ζ : LowRankFactor n m r ↦ ∑ i, ∑ k, ζ.Q i k * (Real.log (ζ.Q i k) - 1))
      (∑ i, ∑ k, Real.log (ξ.Q i k) • LowRankFactor.coordQ i k) ξ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ?_
    have h := hterm (LowRankFactor.coordQ i k)
      (by simpa only [LowRankFactor.coordQ_apply] using hQ i k)
    simpa only [LowRankFactor.coordQ_apply] using h
  have hRsum : HasFDerivAt
      (fun ζ : LowRankFactor n m r ↦ ∑ j, ∑ k, ζ.R j k * (Real.log (ζ.R j k) - 1))
      (∑ j, ∑ k, Real.log (ξ.R j k) • LowRankFactor.coordR j k) ξ := by
    refine HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ?_
    have h := hterm (LowRankFactor.coordR j k)
      (by simpa only [LowRankFactor.coordR_apply] using hR j k)
    simpa only [LowRankFactor.coordR_apply] using h
  have hgsum : HasFDerivAt
      (fun ζ : LowRankFactor n m r ↦ ∑ k, ζ.g k * (Real.log (ζ.g k) - 1))
      (∑ k, Real.log (ξ.g k) • LowRankFactor.coordG k) ξ := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have h := hterm (LowRankFactor.coordG k) (by simpa only [LowRankFactor.coordG_apply] using hg k)
    simpa only [LowRankFactor.coordG_apply] using h
  have htot := (hQsum.fun_add hRsum).fun_add hgsum
  have hfun : (fun ζ : LowRankFactor n m r ↦
      (∑ i, ∑ k, ζ.Q i k * (Real.log (ζ.Q i k) - 1)) +
       (∑ j, ∑ k, ζ.R j k * (Real.log (ζ.R j k) - 1)) +
       (∑ k, ζ.g k * (Real.log (ζ.g k) - 1))) = negEntropy := by
    funext ζ; exact (negEntropy_eq_sum ζ).symm
  have htot' : HasFDerivAt negEntropy
      ((∑ i, ∑ k, Real.log (ξ.Q i k) • LowRankFactor.coordQ i k) +
       (∑ j, ∑ k, Real.log (ξ.R j k) • LowRankFactor.coordR j k) +
       (∑ k, Real.log (ξ.g k) • LowRankFactor.coordG k)) ξ := by
    rwa [← hfun]
  convert htot' using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, LowRankFactor.inner_eq, gradNegEntropy_Q,
    gradNegEntropy_R, gradNegEntropy_g, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, LowRankFactor.coordQ_apply, LowRankFactor.coordR_apply, LowRankFactor.coordG_apply]

/-- Fréchet derivative of a single coupling entry `ζ ↦ ζ.coupling i j` whenever `g ≠ 0`. -/
private theorem hasFDerivAt_coupling_apply [DecidableEq r] {ξ : LowRankFactor n m r}
    (hg : ∀ k, ξ.g k ≠ 0) (i : n) (j : m) :
    HasFDerivAt (fun ζ : LowRankFactor n m r ↦ ζ.coupling i j)
      (∑ k,
        (((ξ.g k)⁻¹ * ξ.R j k) • LowRankFactor.coordQ i k +
         (ξ.Q i k * (ξ.g k)⁻¹) • LowRankFactor.coordR j k +
         (-(ξ.Q i k * ξ.R j k / (ξ.g k) ^ 2)) • LowRankFactor.coordG k)) ξ := by
  have hfun : (fun ζ : LowRankFactor n m r ↦ ζ.coupling i j) =
      fun ζ ↦ ∑ k, ζ.Q i k * (ζ.g k)⁻¹ * ζ.R j k := by
    funext ζ; exact LowRankFactor.coupling_apply ζ i j
  rw [hfun]
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  have h1 : HasFDerivAt (fun ζ : LowRankFactor n m r ↦ ζ.Q i k)
      (LowRankFactor.coordQ i k) ξ := by
    have heq : (fun ζ : LowRankFactor n m r ↦ ζ.Q i k) = LowRankFactor.coordQ i k := by
      funext ζ; exact (LowRankFactor.coordQ_apply i k ζ).symm
    rw [heq]; exact (LowRankFactor.coordQ i k).hasFDerivAt
  have h2 : HasFDerivAt (fun ζ : LowRankFactor n m r ↦ (ζ.g k)⁻¹)
      ((-((ξ.g k) ^ 2)⁻¹) • LowRankFactor.coordG k) ξ := by
    have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((ξ.g k) ^ 2)⁻¹)
        ((LowRankFactor.coordG (n := n) (m := m) k) ξ) := by
      simpa only [LowRankFactor.coordG_apply] using hasDerivAt_inv (hg k)
    have hcomp := hd.comp_hasFDerivAt ξ (LowRankFactor.coordG (n := n) (m := m) k).hasFDerivAt
    have heq : ((fun t : ℝ ↦ t⁻¹) ∘ ⇑(LowRankFactor.coordG (n := n) (m := m) k)) =
        fun ζ ↦ (ζ.g k)⁻¹ := by
      funext ζ; simp only [Function.comp_apply, LowRankFactor.coordG_apply]
    rwa [heq] at hcomp
  have h3 : HasFDerivAt (fun ζ : LowRankFactor n m r ↦ ζ.R j k)
      (LowRankFactor.coordR j k) ξ := by
    have heq : (fun ζ : LowRankFactor n m r ↦ ζ.R j k) = LowRankFactor.coordR j k := by
      funext ζ; exact (LowRankFactor.coordR_apply j k ζ).symm
    rw [heq]; exact (LowRankFactor.coordR j k).hasFDerivAt
  have h123 := (h1.fun_mul h2).fun_mul h3
  convert h123 using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, LowRankFactor.coordQ_apply,
    LowRankFactor.coordR_apply, LowRankFactor.coordG_apply]
  field_simp [hg k]
  ring

/-- Exact Fréchet gradient of `F_0(Q, R, g) = -2 ⟨A P B, P⟩` for symmetric `A, B` at any `ξ`
with `g ≠ 0` (Appendix A.2, L1045–1047 with the exact `+4` sign on `∇_g F_0`). -/
theorem hasGradientAt_gwObjF_zero [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {ξ : LowRankFactor n m r} (hg : ∀ k, ξ.g k ≠ 0) :
    HasGradientAt (gwObjF A B 0) (gradGwObjF A B 0 ξ) ξ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : n → m → StrongDual ℝ (LowRankFactor n m r) := fun i j ↦
    ∑ k,
      (((ξ.g k)⁻¹ * ξ.R j k) • LowRankFactor.coordQ i k +
       (ξ.Q i k * (ξ.g k)⁻¹) • LowRankFactor.coordR j k +
       (-(ξ.Q i k * ξ.R j k / (ξ.g k) ^ 2)) • LowRankFactor.coordG k)
  have hL : ∀ i j, HasFDerivAt (fun ζ : LowRankFactor n m r ↦ ζ.coupling i j) (L i j) ξ :=
    fun i j ↦ hasFDerivAt_coupling_apply hg i j
  have hF0_eq : gwObjF (r := r) A B 0 =
      fun ζ ↦ ∑ i, ∑ j, ∑ i', ∑ j',
        (-2 * A i i' * B j' j) * (ζ.coupling i j * ζ.coupling i' j') := by
    funext ζ
    rw [gwObjF_eq, zero_mul, add_zero, matInner_eq_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    ring
  rw [hF0_eq]
  have htot : HasFDerivAt
      (fun ζ : LowRankFactor n m r ↦ ∑ i, ∑ j, ∑ i', ∑ j',
        (-2 * A i i' * B j' j) * (ζ.coupling i j * ζ.coupling i' j'))
      (∑ i, ∑ j, ∑ i', ∑ j',
        (-2 * A i i' * B j' j) •
          (ξ.coupling i j • L i' j' + ξ.coupling i' j' • L i j)) ξ :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      HasFDerivAt.fun_sum fun i' _ ↦ HasFDerivAt.fun_sum fun j' _ ↦
        ((hL i j).mul (hL i' j')).const_mul (-2 * A i i' * B j' j)
  convert htot using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    add_apply, smul_eq_mul]
  have hsymm_term :
      ∑ i, ∑ j, ∑ i', ∑ j',
          (-2 * A i i' * B j' j) * (ξ.coupling i j * L i' j' v + ξ.coupling i' j' * L i j v) =
        ∑ i, ∑ j, (-4 * (A * ξ.coupling * B) i j) * L i j v := by
    have hsplit :
        ∑ i, ∑ j, ∑ i', ∑ j',
            (-2 * A i i' * B j' j) * (ξ.coupling i j * L i' j' v + ξ.coupling i' j' * L i j v) =
          (∑ i, ∑ j, ∑ i', ∑ j', (-2 * A i i' * B j' j) * (ξ.coupling i j * L i' j' v)) +
          (∑ i, ∑ j, ∑ i', ∑ j', (-2 * A i i' * B j' j) * (ξ.coupling i' j' * L i j v)) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    have hpart2 :
        ∑ i, ∑ j, ∑ i', ∑ j', (-2 * A i i' * B j' j) * (ξ.coupling i' j' * L i j v) =
          ∑ i, ∑ j, (-2 * (A * ξ.coupling * B) i j) * L i j v := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
    have hpart1 :
        ∑ i, ∑ j, ∑ i', ∑ j', (-2 * A i i' * B j' j) * (ξ.coupling i j * L i' j' v) =
          ∑ i, ∑ j, (-2 * (A * ξ.coupling * B) i j) * L i j v := by
      calc
        ∑ i, ∑ j, ∑ i', ∑ j', (-2 * A i i' * B j' j) * (ξ.coupling i j * L i' j' v)
            = ∑ i', ∑ j', ∑ i, ∑ j, (-2 * A i' i * B j j') * (ξ.coupling i j * L i' j' v) := by
          have hAB : ∀ i j i' j', A i i' = A i' i ∧ B j' j = B j j' := fun i j i' j' ↦
            ⟨by simpa only [Matrix.transpose_apply] using congrFun (congrFun hA i') i,
             by simpa only [Matrix.transpose_apply] using congrFun (congrFun hB j) j'⟩
          trans ∑ i, ∑ i', ∑ j, ∑ j', (-2 * A i i' * B j' j) * (ξ.coupling i j * L i' j' v)
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          trans ∑ i, ∑ j', ∑ j, (-2 * A i i' * B j' j) * (ξ.coupling i j * L i' j' v)
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(hAB i j i' j').1, (hAB i j i' j').2]
        _ = ∑ i', ∑ j', (-2 * (A * ξ.coupling * B) i' j') * L i' j' v := by
          refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpart1, hpart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsymm_term, LowRankFactor.inner_eq]
  simp only [L, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
    LowRankFactor.coordQ_apply, LowRankFactor.coordR_apply, LowRankFactor.coordG_apply,
    gradGwObjF_Q, gradGwObjF_R, gradGwObjF_g, zero_smul, add_zero, zero_mul, Matrix.smul_apply]
  have hexp :
      ∑ i, ∑ j, (-4 * (A * ξ.coupling * B) i j) *
          ∑ k, ((ξ.g k)⁻¹ * ξ.R j k * v.Q i k + ξ.Q i k * (ξ.g k)⁻¹ * v.R j k +
            -(ξ.Q i k * ξ.R j k / (ξ.g k) ^ 2) * v.g k) =
        (∑ i, ∑ j, ∑ k, (-4 * (A * ξ.coupling * B) i j) * ((ξ.g k)⁻¹ * ξ.R j k * v.Q i k)) +
        (∑ i, ∑ j, ∑ k, (-4 * (A * ξ.coupling * B) i j) * (ξ.Q i k * (ξ.g k)⁻¹ * v.R j k)) +
        (∑ i, ∑ j, ∑ k, (-4 * (A * ξ.coupling * B) i j) *
          (-(ξ.Q i k * ξ.R j k / (ξ.g k) ^ 2) * v.g k)) := by
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [hexp]
  have hQeq :
      ∑ i, ∑ k, (-4 * (A * ξ.coupling * B * ξ.R * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)) i k) *
          v.Q i k =
        ∑ i, ∑ j, ∑ k, (-4 * (A * ξ.coupling * B) i j) * ((ξ.g k)⁻¹ * ξ.R j k * v.Q i k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hReq :
      ∑ j, ∑ k, (-4 * (B * ξ.couplingᵀ * A * ξ.Q * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)) j k) *
          v.R j k =
        ∑ i, ∑ j, ∑ k, (-4 * (A * ξ.coupling * B) i j) * (ξ.Q i k * (ξ.g k)⁻¹ * v.R j k) := by
    have htr : B * ξ.couplingᵀ * A = (A * ξ.coupling * B)ᵀ := by
      simp only [Matrix.transpose_mul, hA.eq, hB.eq, Matrix.mul_assoc]
    rw [htr]
    trans ∑ j, ∑ i, ∑ k, (-4 * (A * ξ.coupling * B) i j) * (ξ.Q i k * (ξ.g k)⁻¹ * v.R j k)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.mul_apply]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply]
      ring
    · rw [Finset.sum_comm]
  have hgeq :
      ∑ k, (4 * (ξ.Qᵀ * A * ξ.coupling * B * ξ.R) k k / (ξ.g k) ^ 2) * v.g k =
        ∑ i, ∑ j, ∑ k, (-4 * (A * ξ.coupling * B) i j) *
          (-(ξ.Q i k * ξ.R j k / (ξ.g k) ^ 2) * v.g k) := by
    have hdiag : ∀ k, (ξ.Qᵀ * A * ξ.coupling * B * ξ.R) k k =
        ∑ i, ∑ j, (A * ξ.coupling * B) i j * ξ.Q i k * ξ.R j k := by
      intro k
      have hassoc : ξ.Qᵀ * A * ξ.coupling * B * ξ.R = ξ.Qᵀ * (A * ξ.coupling * B) * ξ.R := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
    simp_rw [hdiag]
    trans ∑ k, ∑ i, ∑ j,
        (-4 * (A * ξ.coupling * B) i j) * (-(ξ.Q i k * ξ.R j k / (ξ.g k) ^ 2) * v.g k)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hQeq, hReq, hgeq]

/-- Exact Fréchet gradient of `F_ε(Q, R, g) = -2 ⟨A P B, P⟩ + ε H_neg(Q, R, g)` for symmetric
`A, B` at any strictly positive `(Q, R, g)` (Appendix A.2, L1045–1047 with the exact `+4` sign on
`∇_g F_ε`). -/
theorem hasGradientAt_gwObjF [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (ε : ℝ)
    {ξ : LowRankFactor n m r}
    (hQ : ∀ i k, 0 < ξ.Q i k) (hR : ∀ j k, 0 < ξ.R j k) (hg : ∀ k, 0 < ξ.g k) :
    HasGradientAt (gwObjF A B ε) (gradGwObjF A B ε ξ) ξ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_gwObjF_zero hA hB (fun k ↦ (hg k).ne'))
  have hH := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_negEntropy hQ hR hg)).const_mul ε
  have hcomb := h0.fun_add hH
  have hfun : (fun ζ : LowRankFactor n m r ↦ gwObjF A B 0 ζ + ε * negEntropy ζ) =
      gwObjF A B ε := by
    funext ζ
    rw [gwObjF_eq, gwObjF_eq, zero_mul, add_zero]
  have hdual :
      InnerProductSpace.toDual ℝ (LowRankFactor n m r) (gradGwObjF A B 0 ξ) +
          ε • InnerProductSpace.toDual ℝ (LowRankFactor n m r) (gradNegEntropy ξ) =
        InnerProductSpace.toDual ℝ (LowRankFactor n m r) (gradGwObjF A B ε ξ) := by
    rw [← map_smul, ← map_add, ← gradGwObjF_eq_add_smul_gradNegEntropy]
  rw [hfun, hdual] at hcomb
  exact hcomb

end GradientCalculus

end Papers.arxiv_2106_01128

end

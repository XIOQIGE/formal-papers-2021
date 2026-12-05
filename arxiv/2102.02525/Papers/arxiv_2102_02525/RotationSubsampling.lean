module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Basic

/-!
# Randomized Hadamard Rotation, Sub-Gaussian Tails, and Coordinate Subsampling

This module formalizes the randomized Walsh-Hadamard rotation, sub-Gaussian tail and truncated
second-moment bounds, and uniform subset coordinate subsampling from Liang and Wu
(`arXiv:2102.02525v1`, Section III-2 and Appendix A).

## Main declarations

- `hadamardTwo`, `sylvesterHadamard`, `isHadamard_sylvesterHadamard`: Sylvester construction of
  Walsh-Hadamard matrices of order $2^m$ and verification of `Matrix.IsHadamard`.
- `hadamardRotate`, `hadamardInvRotate`, `norm_hadamardRotate`,
  `hadamardInvRotate_hadamardRotate`, `hadamardRotate_hadamardInvRotate`: Orthogonal rotation
  $R = WD/\sqrt{d}$ and its inverse $R^{-1} = D W^\top / \sqrt{d}$.
- `zeroPadVec`, `unpadVec`, `nextPowTwo`: Power-of-two zero-padding embeddings and projections.
- `rademacherSignMeasure`, `hasSubgaussianMGF_hadamardRotate_coord`, `hadamardRotate_coord_tail`:
  Product Rademacher sign law and coordinatewise sub-Gaussian concentration of $Rz$.
- `integral_sq_indicator_ge_subgaussian`, `integral_sq_indicator_gt_subgaussian`: Truncated
  second-moment bound $\mathbb{E}[Z^2 \mathbf{1}_{\{|Z|>t\}}] \le 2(2\sigma^2 + t^2)
  e^{-t^2/(2\sigma^2)}$ for sub-Gaussian random variables.
- `subsetCardFinset`, `uniformSubsetMeasure`, `uniformSubsetMeasure_mem_prob`,
  `subsampleRotatedVec`, `integral_subsampleRotatedVec`,
  `integral_subsampleRotatedVec_mse_exact`: Uniform $s$-subset subsampling, unbiasedness, and
  exact MSE decomposition.

## Source correspondence

- `final.tex` lines 202–221 (`\eqref{ger}`, `\eqref{subga}`): `hadamardRotate`,
  `hasSubgaussianMGF_hadamardRotate_coord`, `hadamardRotate_coord_tail`,
  `uniformSubsetMeasure`, `subsampleRotatedVec`.
- `final.tex` lines 745–749 (Lemma 6 `\label{sG}`): `integral_sq_indicator_gt_subgaussian`.
- `final.tex` lines 626–673 (Lemma `\label{lossyq}`): `integral_subsampleRotatedVec`,
  `integral_subsampleRotatedVec_mse_exact`.
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators Kronecker ENNReal NNReal

/-! ### Sylvester Walsh-Hadamard Matrices and Orthogonal Rotation -/

/-- Canonical $2 \times 2$ Walsh-Hadamard matrix with entries $1$ except $-1$ at `(1, 1)`. -/
noncomputable def hadamardTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- Unfolding lemma for `hadamardTwo`. -/
theorem hadamardTwo_def :
    hadamardTwo = Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1) := by rfl

/-- Entrywise evaluation of `hadamardTwo`. -/
@[simp]
theorem hadamardTwo_apply (i j : Fin 2) :
    hadamardTwo i j = if i = 1 ∧ j = 1 then -1 else 1 := by rfl

/-- The $2 \times 2$ matrix `hadamardTwo` is a Hadamard matrix. -/
theorem isHadamard_hadamardTwo : hadamardTwo.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hadamardTwo_def, Unitary.mem_iff]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [hadamardTwo_def, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]

/-- Sylvester construction of Walsh-Hadamard matrices of order $2^m$. -/
noncomputable def sylvesterHadamard : (m : ℕ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ
  | 0 => 1
  | m + 1 =>
      let e : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
        finProdFinEquiv.trans (finCongr (by ring : 2 * 2 ^ m = 2 ^ (m + 1)))
      Matrix.reindex e e (hadamardTwo ⊗ₖ sylvesterHadamard m)

/-- Base case of `sylvesterHadamard` at $m = 0$. -/
@[simp]
theorem sylvesterHadamard_zero : sylvesterHadamard 0 = 1 := by rfl

/-- Inductive Kronecker recurrence for `sylvesterHadamard`. -/
theorem sylvesterHadamard_succ (m : ℕ) :
    sylvesterHadamard (m + 1) =
      let e : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
        finProdFinEquiv.trans (finCongr (by ring : 2 * 2 ^ m = 2 ^ (m + 1)))
      Matrix.reindex e e (hadamardTwo ⊗ₖ sylvesterHadamard m) := by rfl

/-- Every Sylvester matrix `sylvesterHadamard m` is a Hadamard matrix. -/
theorem isHadamard_sylvesterHadamard (m : ℕ) : (sylvesterHadamard m).IsHadamard := by
  induction m with
  | zero =>
    rw [sylvesterHadamard_zero]
    refine ⟨fun i j ↦ ?_, by simp, by simp⟩
    fin_cases i; fin_cases j; simp
  | succ m ih =>
    rw [sylvesterHadamard_succ]
    exact (isHadamard_hadamardTwo.kronecker ih).reindex _ _

private theorem hadamard_entry_sq_eq_one {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.IsHadamard) (j k : Fin d) : W j k ^ 2 = 1 := by
  simpa [star_trivial, sq] using (Unitary.mem_iff.mp (hW.apply_mem j k)).1

private theorem hadamard_row_dot {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.IsHadamard) (i j : Fin d) :
    ∑ k : Fin d, W i k * W j k = if i = j then (d : ℝ) else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply] using
    congr_fun (congr_fun hW.mul_conjTranspose i) j

private theorem hadamard_col_dot {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.IsHadamard) (k l : Fin d) :
    ∑ j : Fin d, W j k * W j l = if k = l then (d : ℝ) else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply] using
    congr_fun (congr_fun hW.conjTranspose_mul k) l

/-- Randomized Hadamard rotation $v \mapsto d^{-1/2} W \mathrm{diag}(s) v$. -/
noncomputable def hadamardRotate {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ (Real.sqrt d)⁻¹ * ∑ k : Fin d, W j k * (s k * v k)

/-- Unfolding lemma for `hadamardRotate`. -/
theorem hadamardRotate_def {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    hadamardRotate W s v =
      WithLp.toLp 2 (fun j ↦ (Real.sqrt d)⁻¹ * ∑ k : Fin d, W j k * (s k * v k)) := by rfl

/-- Coordinatewise evaluation of `hadamardRotate`. -/
@[simp]
theorem hadamardRotate_apply {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    hadamardRotate W s v j = (Real.sqrt d)⁻¹ * ∑ k : Fin d, W j k * (s k * v k) := by rfl

/-- Inverse randomized Hadamard rotation $v \mapsto d^{-1/2} \mathrm{diag}(s) W^\top v$. -/
noncomputable def hadamardInvRotate {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ (Real.sqrt d)⁻¹ * s k * ∑ j : Fin d, W j k * v j

/-- Unfolding lemma for `hadamardInvRotate`. -/
theorem hadamardInvRotate_def {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    hadamardInvRotate W s v =
      WithLp.toLp 2 (fun k ↦ (Real.sqrt d)⁻¹ * s k * ∑ j : Fin d, W j k * v j) := by rfl

/-- Coordinatewise evaluation of `hadamardInvRotate`. -/
@[simp]
theorem hadamardInvRotate_apply {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    hadamardInvRotate W s v k = (Real.sqrt d)⁻¹ * s k * ∑ j : Fin d, W j k * v j := by rfl

/-- `hadamardRotate` sends zero to zero. -/
@[simp]
theorem hadamardRotate_zero {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) :
    hadamardRotate W s 0 = 0 := by ext j; simp

/-- Additivity of `hadamardRotate`. -/
theorem hadamardRotate_add {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardRotate W s (u + v) = hadamardRotate W s u + hadamardRotate W s v := by
  ext j; simp only [hadamardRotate_apply, PiLp.add_apply, ← mul_add, ← Finset.sum_add_distrib]

/-- Subtractivity of `hadamardRotate`. -/
theorem hadamardRotate_sub {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardRotate W s (u - v) = hadamardRotate W s u - hadamardRotate W s v := by
  ext j; simp only [hadamardRotate_apply, PiLp.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]

/-- Scalar homogeneity of `hadamardRotate`. -/
theorem hadamardRotate_smul {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    hadamardRotate W s (a • v) = a • hadamardRotate W s v := by
  ext j; simp only [hadamardRotate_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Linearity of `hadamardRotate` over finite sums. -/
theorem hadamardRotate_sum {d : ℕ} {ι : Type*} (W : Matrix (Fin d) (Fin d) ℝ)
    (s : Fin d → ℝ) (t : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d)) :
    hadamardRotate W s (∑ i ∈ t, f i) = ∑ i ∈ t, hadamardRotate W s (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi, hadamardRotate_add, ih, Finset.sum_insert hi]

/-- Randomized Hadamard rotation preserves Euclidean norms for Hadamard `W` and signs `±1`. -/
theorem norm_hadamardRotate {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hW : W.IsHadamard) (hs : ∀ k, s k = 1 ∨ s k = -1) (v : EuclideanSpace ℝ (Fin d)) :
    ‖hadamardRotate W s v‖ = ‖v‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim (hadamardRotate W s v) v]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hs_sq : ∀ k, s k * s k = 1 := fun k ↦ by rcases hs k with hk | hk <;> simp [hk]
    have hexp : ∑ j : Fin d, (hadamardRotate W s v j) ^ 2 = (d : ℝ)⁻¹ * ∑ k : Fin d,
        ∑ l : Fin d, (s k * v k) * (s l * v l) * ∑ j : Fin d, W j k * W j l := by
      simp only [hadamardRotate_apply, mul_pow, inv_pow, Real.sq_sqrt hdpos.le, ← Finset.mul_sum]
      congr 1; simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp]; simp_rw [hadamard_col_dot hW, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc (d : ℝ)⁻¹ * (s k * v k * (s k * v k) * d)
        = (d : ℝ)⁻¹ * d * (s k * s k) * v k ^ 2 := by ring
      _ = v k ^ 2 := by rw [inv_mul_cancel₀ hdpos.ne', hs_sq k, one_mul, one_mul]

/-- Left inversion identity `hadamardInvRotate W s (hadamardRotate W s v) = v`. -/
theorem hadamardInvRotate_hadamardRotate {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {s : Fin d → ℝ} (hW : W.IsHadamard) (hs : ∀ k, s k = 1 ∨ s k = -1)
    (v : EuclideanSpace ℝ (Fin d)) :
    hadamardInvRotate W s (hadamardRotate W s v) = v := by
  ext k
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr k.pos
  have hs_sq : s k * s k = 1 := by rcases hs k with hk | hk <;> simp [hk]
  simp only [hadamardInvRotate_apply, hadamardRotate_apply]
  rw [show (Real.sqrt d)⁻¹ * s k *
      ∑ j : Fin d, W j k * ((Real.sqrt d)⁻¹ * ∑ i : Fin d, W j i * (s i * v i)) =
      ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) * s k *
        ∑ i : Fin d, (s i * v i) * ∑ j : Fin d, W j k * W j i by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
    ← mul_inv, Real.mul_self_sqrt hdpos.le]
  simp_rw [hadamard_col_dot hW k, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc (d : ℝ)⁻¹ * s k * (s k * v k * d) = (d : ℝ)⁻¹ * d * (s k * s k) * v k := by ring
    _ = v k := by rw [inv_mul_cancel₀ hdpos.ne', hs_sq, one_mul, one_mul]

/-- Right inversion identity `hadamardRotate W s (hadamardInvRotate W s v) = v`. -/
theorem hadamardRotate_hadamardInvRotate {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {s : Fin d → ℝ} (hW : W.IsHadamard) (hs : ∀ k, s k = 1 ∨ s k = -1)
    (v : EuclideanSpace ℝ (Fin d)) :
    hadamardRotate W s (hadamardInvRotate W s v) = v := by
  ext j
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr j.pos
  have hs_sq : ∀ k, s k * s k = 1 := fun k ↦ by rcases hs k with hk | hk <;> simp [hk]
  simp only [hadamardRotate_apply, hadamardInvRotate_apply]
  rw [show (Real.sqrt d)⁻¹ *
      ∑ k : Fin d, W j k * (s k * ((Real.sqrt d)⁻¹ * s k * ∑ i : Fin d, W i k * v i)) =
      ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) *
        ∑ i : Fin d, v i * ∑ k : Fin d, W j k * W i k by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    calc (Real.sqrt d)⁻¹ * (W j k * (s k * ((Real.sqrt d)⁻¹ * s k * (W i k * v i))))
        = (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ * (s k * s k) * (v i * (W j k * W i k)) := by ring
      _ = (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ * (v i * (W j k * W i k)) := by rw [hs_sq k, mul_one],
    ← mul_inv, Real.mul_self_sqrt hdpos.le]
  simp_rw [hadamard_row_dot hW j, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_comm (v j), ← mul_assoc, inv_mul_cancel₀ hdpos.ne', one_mul]

/-- The inverse randomized Hadamard rotation preserves Euclidean norms. -/
theorem norm_hadamardInvRotate {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hW : W.IsHadamard) (hs : ∀ k, s k = 1 ∨ s k = -1) (v : EuclideanSpace ℝ (Fin d)) :
    ‖hadamardInvRotate W s v‖ = ‖v‖ := by
  rw [← norm_hadamardRotate hW hs (hadamardInvRotate W s v),
    hadamardRotate_hadamardInvRotate hW hs]

/-- The randomized Hadamard rotation preserves the Euclidean inner product. -/
theorem inner_hadamardRotate {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hW : W.IsHadamard) (hs : ∀ k, s k = 1 ∨ s k = -1) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (hadamardRotate W s u) (hadamardRotate W s v) = inner ℝ u v := by
  have h1 : ‖hadamardRotate W s u + hadamardRotate W s v‖ ^ 2 = ‖u + v‖ ^ 2 := by
    rw [← hadamardRotate_add, norm_hadamardRotate hW hs]
  have h2 : ‖hadamardRotate W s u - hadamardRotate W s v‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [← hadamardRotate_sub, norm_hadamardRotate hW hs]
  linarith [norm_add_sq_real (hadamardRotate W s u) (hadamardRotate W s v),
    norm_sub_sq_real (hadamardRotate W s u) (hadamardRotate W s v),
    norm_add_sq_real u v, norm_sub_sq_real u v]

/-- Zero-padding embedding into `EuclideanSpace ℝ (Fin d')` for $d \le d'$. -/
noncomputable def zeroPadVec {d d' : ℕ} (_hd : d ≤ d') (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d') :=
  WithLp.toLp 2 fun j ↦ if hj : (j : ℕ) < d then v ⟨j, hj⟩ else 0

/-- Unfolding lemma for `zeroPadVec`. -/
theorem zeroPadVec_def {d d' : ℕ} (hd : d ≤ d') (v : EuclideanSpace ℝ (Fin d)) :
    zeroPadVec hd v =
      WithLp.toLp 2 (fun j : Fin d' ↦ if hj : (j : ℕ) < d then v ⟨j, hj⟩ else 0) := by rfl

/-- Coordinatewise evaluation of `zeroPadVec`. -/
@[simp]
theorem zeroPadVec_apply {d d' : ℕ} (hd : d ≤ d') (v : EuclideanSpace ℝ (Fin d)) (j : Fin d') :
    zeroPadVec hd v j = if hj : (j : ℕ) < d then v ⟨j, hj⟩ else 0 := by rfl

/-- Coordinate truncation from `EuclideanSpace ℝ (Fin d')` to `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unpadVec {d d' : ℕ} (v : EuclideanSpace ℝ (Fin d')) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if hj : (j : ℕ) < d' then v ⟨j, hj⟩ else 0

/-- Unfolding lemma for `unpadVec`. -/
theorem unpadVec_def {d d' : ℕ} (v : EuclideanSpace ℝ (Fin d')) :
    unpadVec v =
      WithLp.toLp 2 (fun j : Fin d ↦ if hj : (j : ℕ) < d' then v ⟨j, hj⟩ else 0) := by rfl

/-- Coordinatewise evaluation of `unpadVec`. -/
@[simp]
theorem unpadVec_apply {d d' : ℕ} (v : EuclideanSpace ℝ (Fin d')) (j : Fin d) :
    unpadVec v j = if hj : (j : ℕ) < d' then v ⟨j, hj⟩ else 0 := by rfl

/-- Left-inverse property `unpadVec (zeroPadVec hd v) = v`. -/
@[simp]
theorem unpadVec_zeroPadVec {d d' : ℕ} (hd : d ≤ d') (v : EuclideanSpace ℝ (Fin d)) :
    unpadVec (zeroPadVec hd v) = v := by ext j; simp [lt_of_lt_of_le j.isLt hd]

/-- Zero-padding preserves Euclidean norm. -/
theorem norm_zeroPadVec {d d' : ℕ} (hd : d ≤ d') (v : EuclideanSpace ℝ (Fin d)) :
    ‖zeroPadVec hd v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ j ∈ (Finset.univ : Finset (Fin d)).map
      ⟨Fin.castLE hd, Fin.castLE_injective hd⟩, (zeroPadVec hd v j) ^ 2 =
      ∑ i : Fin d, (v i) ^ 2 := by rw [Finset.sum_map]; simp
  rw [← hsum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  have hnot : ¬ (j : ℕ) < d := fun hlt ↦
    hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
  simp [hnot]

/-- Truncation `unpadVec` does not increase Euclidean norm. -/
theorem norm_unpadVec_le {d d' : ℕ} (v : EuclideanSpace ℝ (Fin d')) :
    ‖(unpadVec v : EuclideanSpace ℝ (Fin d))‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < d'
  let f : {j : Fin d // j ∈ S} → Fin d' := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Subtype.ext (Fin.ext (by simpa [f] using congrArg Fin.val hab))
  calc
    ∑ j : Fin d, (unpadVec v j) ^ 2 = ∑ j ∈ S, (unpadVec v j) ^ 2 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : (j : ℕ) < d' <;> simp [hj]
    _ = ∑ k ∈ S.attach.map ⟨f, hf_inj⟩, (v k) ^ 2 := by
      rw [Finset.sum_map, ← Finset.sum_attach S fun j ↦ (unpadVec v j) ^ 2]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [f, (Finset.mem_filter.mp j.2).2]
    _ ≤ ∑ k : Fin d', (v k) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Smallest power of two at least `d`: $2^{\lceil \log_2 d \rceil}$. -/
def nextPowTwo (d : ℕ) : ℕ := 2 ^ Nat.clog 2 d

/-- Unfolding lemma for `nextPowTwo`. -/
theorem nextPowTwo_def (d : ℕ) : nextPowTwo d = 2 ^ Nat.clog 2 d := by rfl

/-- Every natural number satisfies `d ≤ nextPowTwo d`. -/
theorem le_nextPowTwo (d : ℕ) : d ≤ nextPowTwo d := Nat.le_pow_clog (by norm_num) d

/-- `nextPowTwo d` is strictly positive for all `d`. -/
theorem nextPowTwo_pos (d : ℕ) : 0 < nextPowTwo d := by rw [nextPowTwo_def]; positivity

/-- For $d \ge 1$, `nextPowTwo d < 2 * d`. -/
theorem nextPowTwo_lt_two_mul {d : ℕ} (hd : 1 ≤ d) : nextPowTwo d < 2 * d := by
  rw [nextPowTwo_def]
  rcases eq_or_lt_of_le hd with rfl | hgt
  · norm_num
  · have hpos : 0 < Nat.clog 2 d := Nat.clog_pos (by norm_num) hgt
    have hpred : 2 ^ (Nat.clog 2 d - 1) < d := by
      by_contra hle
      have hclog : Nat.clog 2 d ≤ Nat.clog 2 d - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (not_lt.mp hle)
      omega
    rw [show Nat.clog 2 d = (Nat.clog 2 d - 1) + 1 by omega, pow_succ']; omega

/-! ### Rademacher Product Space, Sub-Gaussian Tails, and Truncated Second Moment -/

/-- Product probability measure of `d` independent Rademacher signs on `Fin d → ℝ`. -/
noncomputable def rademacherSignMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure

/-- Unfolding lemma for `rademacherSignMeasure`. -/
theorem rademacherSignMeasure_def (d : ℕ) :
    rademacherSignMeasure d = Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure := by rfl

/-- The product Rademacher sign measure is a probability measure. -/
scoped instance instIsProbabilityMeasureRademacherSignMeasure (d : ℕ) :
    IsProbabilityMeasure (rademacherSignMeasure d) := by
  rw [rademacherSignMeasure_def]; infer_instance

/-- Almost surely under `rademacherSignMeasure d`, every coordinate equals `1` or `-1`. -/
theorem ae_sign_rademacherSignMeasure (d : ℕ) :
    ∀ᵐ s ∂rademacherSignMeasure d, ∀ k : Fin d, s k = 1 ∨ s k = -1 := by
  rw [ae_all_iff]; intro k
  have hmp : (rademacherSignMeasure d).map (fun s : Fin d → ℝ ↦ s k) =
      TauCeti.Probability.rademacherMeasure := by
    rw [rademacherSignMeasure_def]
    exact (measurePreserving_eval
      (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) k).map_eq
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmp

/-- The scalar Rademacher law has sub-Gaussian MGF with variance factor `1`. -/
theorem hasSubgaussianMGF_rademacherMeasure :
    HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure where
  integrable_exp_mul t := TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure t
  mgf_le t := by
    rw [TauCeti.Probability.mgf_id_rademacherMeasure]; simpa using Real.cosh_le_exp_half_sq t

/-- Each coordinate `hadamardRotate W s z j` has sub-Gaussian MGF with variance factor
`‖z‖ ^ 2 / d`. -/
theorem hasSubgaussianMGF_hadamardRotate_coord {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.IsHadamard) (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    HasSubgaussianMGF (fun s ↦ hadamardRotate W s z j)
      ⟨‖z‖ ^ 2 / d, by positivity⟩ (rademacherSignMeasure d) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr j.pos
  let a : Fin d → ℝ := fun k ↦ (Real.sqrt d)⁻¹ * W j k * z k
  let c : Fin d → ℝ≥0 := fun k ↦ NNReal.mk (a k ^ 2) (sq_nonneg (a k)) * 1
  have hind : iIndepFun (fun k (s : Fin d → ℝ) ↦ a k * s k) (rademacherSignMeasure d) :=
    (by rw [rademacherSignMeasure_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable :
      iIndepFun (fun k (s : Fin d → ℝ) ↦ s k) (rademacherSignMeasure d)).comp
      (fun k x ↦ a k * x) fun _ ↦ by fun_prop
  have hcoord : ∀ k : Fin d,
      HasSubgaussianMGF (fun s : Fin d → ℝ ↦ a k * s k) (c k) (rademacherSignMeasure d) := by
    intro k
    have hmap : (rademacherSignMeasure d).map (fun s : Fin d → ℝ ↦ s k) =
        TauCeti.Probability.rademacherMeasure := by
      rw [rademacherSignMeasure_def]
      exact (measurePreserving_eval _ k).map_eq
    exact ((HasSubgaussianMGF.id_map_iff (measurable_pi_apply k).aemeasurable).mp
      (hmap ▸ hasSubgaussianMGF_rademacherMeasure)).const_mul (a k)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) fun k _ ↦ hcoord k
  have hparam : (∑ k : Fin d, c k) = NNReal.mk (‖z‖ ^ 2 / d) (by positivity) := by
    rw [← NNReal.coe_inj, NNReal.coe_sum]; simp only [c, mul_one, NNReal.coe_mk]
    have hterm : ∀ k : Fin d, a k ^ 2 = (d : ℝ)⁻¹ * z k ^ 2 := fun k ↦ by
      simp [a, mul_pow, inv_pow, Real.sq_sqrt hdpos.le, hadamard_entry_sq_eq_one hW j k]
    simp_rw [hterm, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]; ring
  refine (hparam ▸ hsum).congr (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [hadamardRotate_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [a]; ring

/-- Symmetric two-sided tail bound for any sub-Gaussian random variable. -/
theorem hasSubgaussianMGF_abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by
  rw [show {ω | ε ≤ |X ω|} = {ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω} by ext ω; simp [le_abs]]
  have hle := measureReal_union_le (μ := μ) {ω | ε ≤ X ω} {ω | ε ≤ -X ω}
  have h2 := hX.neg.measure_ge_le hε; simp only [Pi.neg_apply] at h2
  linarith [hX.measure_ge_le hε]

/-- Sub-Gaussian coordinate tail bound for `hadamardRotate W s z j` under
`‖z‖ ≤ Δ` and `0 < Δ`. -/
theorem hadamardRotate_coord_tail {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.IsHadamard) {z : EuclideanSpace ℝ (Fin d)} {Δ Δ' : ℝ}
    (hz : ‖z‖ ≤ Δ) (hΔ' : 0 ≤ Δ') (hΔ : 0 < Δ) (j : Fin d) :
    (rademacherSignMeasure d).real {s | Δ' ≤ |hadamardRotate W s z j|} ≤
      2 * Real.exp (-Δ' ^ 2 * (d : ℝ) / (2 * Δ ^ 2)) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr j.pos
  by_cases hz0 : ‖z‖ = 0
  · obtain rfl : z = 0 := norm_eq_zero.mp hz0
    rcases eq_or_lt_of_le hΔ' with rfl | hΔ'pos
    · simp
    · rw [show {s : Fin d → ℝ | Δ' ≤ |hadamardRotate W s 0 j|} = ∅ by
        ext s; simp [not_le_of_gt hΔ'pos], measureReal_empty]; positivity
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
    have htail := hasSubgaussianMGF_abs_tail (hasSubgaussianMGF_hadamardRotate_coord hW z j) hΔ'
    have hnorm_sq : ‖z‖ ^ 2 ≤ Δ ^ 2 := by nlinarith [norm_nonneg z]
    have hexp : -Δ' ^ 2 / (2 * (‖z‖ ^ 2 / (d : ℝ))) ≤ -Δ' ^ 2 * (d : ℝ) / (2 * Δ ^ 2) := by
      rw [show -Δ' ^ 2 * (d : ℝ) / (2 * Δ ^ 2) = -Δ' ^ 2 / (2 * (Δ ^ 2 / (d : ℝ))) by field_simp,
        neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg Δ') (by positivity) (by gcongr)
    exact htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))

/-- Degenerate `Δ = 0` tail identity: if `‖z‖ ≤ 0` and `0 < Δ'`, the exceedance set is empty. -/
theorem hadamardRotate_coord_tail_zero {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    {z : EuclideanSpace ℝ (Fin d)} {Δ' : ℝ} (hz : ‖z‖ ≤ 0) (hΔ' : 0 < Δ') (j : Fin d) :
    (rademacherSignMeasure d).real {s | Δ' ≤ |hadamardRotate W s z j|} = 0 := by
  have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm hz (norm_nonneg z))
  rw [show {s : Fin d → ℝ | Δ' ≤ |hadamardRotate W s z j|} = ∅ by
    ext s; simp [hz0, not_le_of_gt hΔ'], measureReal_empty]

private theorem integrable_sq_mul_indicator_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) {p : ℝ → Prop}
    (hp : MeasurableSet {x : ℝ | p x}) [DecidablePred (fun ω ↦ p |Z ω|)] :
    Integrable (fun ω ↦ Z ω ^ 2 * (if p |Z ω| then (1 : ℝ) else 0)) μ := by
  classical
  have hsq : Integrable (fun ω ↦ Z ω ^ 2) μ :=
    (hZ.integrable_mul hZ).congr (Filter.Eventually.of_forall fun ω ↦ by simp [sq])
  have hm : AEStronglyMeasurable (fun ω ↦ Z ω ^ 2 * (if p |Z ω| then (1 : ℝ) else 0)) μ := by
    refine (hZ.aestronglyMeasurable.pow 2).mul ?_
    have hm_ind : Measurable (fun x : ℝ ↦ if p x then (1 : ℝ) else 0) :=
      Measurable.ite hp measurable_const measurable_const
    convert ((hm_ind.comp continuous_abs.measurable).comp_aemeasurable
      hZ.aestronglyMeasurable.aemeasurable).aestronglyMeasurable; simp
  exact hsq.mono hm (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp [sq_nonneg])

/-- Truncated second-moment bound for sub-Gaussian random variables on `{|Z| ≥ t}`. -/
theorem integral_sq_indicator_ge_subgaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {σSq : ℝ≥0} (hZ : HasSubgaussianMGF Z σSq μ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Z ω ^ 2 * (if t ≤ |Z ω| then (1 : ℝ) else 0) ∂μ ≤
      2 * (2 * (σSq : ℝ) + t ^ 2) * Real.exp (-t ^ 2 / (2 * (σSq : ℝ))) := by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (σSq : ℝ) from σSq.coe_nonneg) with hσ0 | hσpos
  · obtain rfl : σSq = 0 := NNReal.coe_eq_zero.mp hσ0.symm
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by
      filter_upwards [hZ.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      change Z ω = 0 at hω; simp [hω]), integral_zero]; positivity
  · let Y : Ω → ℝ := fun ω ↦ Z ω ^ 2 * (if t ≤ |Z ω| then (1 : ℝ) else 0)
    have hY_int : Integrable Y μ :=
      integrable_sq_mul_indicator_abs (hZ.memLp 2) (measurableSet_Ici (a := t))
    rw [hY_int.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun ω ↦ by
      dsimp [Y]; split_ifs <;> positivity)]
    let bound : ℝ → ℝ := fun u ↦
      if u ≤ t ^ 2 then 2 * Real.exp (-t ^ 2 / (2 * (σSq : ℝ)))
      else 2 * Real.exp (-u / (2 * (σSq : ℝ)))
    have ha_neg : -(2 * (σSq : ℝ))⁻¹ < 0 := neg_lt_zero.mpr (by positivity)
    have hsplit : Ioi (0 : ℝ) = Ioc 0 (t ^ 2) ∪ Ioi (t ^ 2) :=
      (Ioc_union_Ioi_eq_Ioi (sq_nonneg t)).symm
    have hbound_int : IntegrableOn bound (Ioi 0) := by
      rw [hsplit]
      exact IntegrableOn.union
        ((integrableOn_const (C := 2 * Real.exp (-t ^ 2 / (2 * (σSq : ℝ))))
          measure_Ioc_lt_top.ne).congr_fun (fun u hu ↦ by simp [bound, hu.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi ha_neg (t ^ 2)).const_mul 2)
          (fun u hu ↦ by simp only [bound, not_le_of_gt hu, ↓reduceIte]; ring_nf)
          measurableSet_Ioi)
    have hpt_le : ∀ u ∈ Ioi (0 : ℝ), μ.real {ω | u < Y ω} ≤ bound u := by
      intro u hu; have hu_pos : 0 < u := hu; by_cases hut : u ≤ t ^ 2
      · simp only [bound, hut, ↓reduceIte]
        refine (measureReal_mono fun ω hω ↦ ?_).trans (hasSubgaussianMGF_abs_tail hZ ht)
        by_contra hnot; have hnot' : ¬ t ≤ |Z ω| := hnot
        dsimp only [Set.mem_ofPred_eq, Y] at hω; simp only [hnot', ↓reduceIte, mul_zero] at hω
        linarith
      · simp only [bound, hut, ↓reduceIte]
        have hsub : {ω | u < Y ω} ⊆ {ω | √u ≤ |Z ω|} := fun ω hω ↦ by
          dsimp only [Set.mem_ofPred_eq, Y] at hω ⊢
          have hsq : u < Z ω ^ 2 := by
            by_cases hc : t ≤ |Z ω|
            · simpa [hc] using hω
            · simp only [hc, ↓reduceIte, mul_zero] at hω; linarith
          rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_lt_sqrt hu_pos.le hsq).le
        simpa [Real.sq_sqrt hu_pos.le] using
          (measureReal_mono hsub).trans (hasSubgaussianMGF_abs_tail hZ (Real.sqrt_nonneg u))
    have hint_le : ∫ u in Ioi 0, μ.real {ω | u < Y ω} ≤ ∫ u in Ioi 0, bound u :=
      integral_mono_ae (hbound_int.mono'
        (Measurable.ennreal_toReal (Antitone.measurable fun _ _ hab ↦
          measure_mono fun _ h ↦ lt_of_le_of_lt hab h)).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            rw [Real.norm_of_nonneg measureReal_nonneg]; exact hpt_le u hu))
        hbound_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hpt_le u hu)
    have hIoc :
        ∫ u in Ioc 0 (t ^ 2), bound u = 2 * t ^ 2 * Real.exp (-t ^ 2 / (2 * (σSq : ℝ))) := by
      rw [setIntegral_congr_fun measurableSet_Ioc
        (g := fun _ ↦ 2 * Real.exp (-t ^ 2 / (2 * (σSq : ℝ))))
        (fun u hu ↦ by simp [bound, hu.2]),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (sq_nonneg t), sub_zero]; ring
    have hIoi :
        ∫ u in Ioi (t ^ 2), bound u = 4 * (σSq : ℝ) * Real.exp (-t ^ 2 / (2 * (σSq : ℝ))) := by
      rw [setIntegral_congr_fun measurableSet_Ioi
          (g := fun u ↦ 2 * Real.exp (-(2 * (σSq : ℝ))⁻¹ * u))
          (fun u hu ↦ by simp only [bound, not_le_of_gt hu, ↓reduceIte]; ring_nf),
        integral_const_mul, integral_exp_mul_Ioi ha_neg (t ^ 2),
        show -(2 * (σSq : ℝ))⁻¹ * t ^ 2 = -t ^ 2 / (2 * (σSq : ℝ)) by ring]
      field_simp; ring
    refine hint_le.trans_eq ?_
    rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hbound_int.mono_set Ioc_subset_Ioi_self)
      (hbound_int.mono_set (Ioi_subset_Ioi (sq_nonneg t))), hIoc, hIoi]; ring

/-- Truncated second-moment bound for sub-Gaussian random variables on `{|Z| > t}`. -/
theorem integral_sq_indicator_gt_subgaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {σSq : ℝ≥0} (hZ : HasSubgaussianMGF Z σSq μ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Z ω ^ 2 * (if t < |Z ω| then (1 : ℝ) else 0) ∂μ ≤
      2 * (2 * (σSq : ℝ) + t ^ 2) * Real.exp (-t ^ 2 / (2 * (σSq : ℝ))) := by
  refine (integral_mono
    (integrable_sq_mul_indicator_abs (hZ.memLp 2) (measurableSet_Ioi (a := t)))
    (integrable_sq_mul_indicator_abs (hZ.memLp 2) (measurableSet_Ici (a := t)))
    fun ω ↦ ?_).trans (integral_sq_indicator_ge_subgaussian hZ ht)
  by_cases hlt : t < |Z ω|
  · simp [hlt, hlt.le]
  · by_cases hle : t ≤ |Z ω| <;> simp [hlt, hle, sq_nonneg]

/-! ### Uniform $s$-Subset Subsampling and Exact MSE Decomposition -/

/-- The finset of all $s$-element subsets of `Fin d`. -/
def subsetCardFinset (d s : ℕ) : Finset (Finset (Fin d)) :=
  (Finset.univ : Finset (Fin d)).powersetCard s

/-- Unfolding lemma for `subsetCardFinset`. -/
theorem subsetCardFinset_def (d s : ℕ) :
    subsetCardFinset d s = (Finset.univ : Finset (Fin d)).powersetCard s := by rfl

/-- Membership characterization for `subsetCardFinset`. -/
@[simp]
theorem mem_subsetCardFinset (d s : ℕ) (S : Finset (Fin d)) :
    S ∈ subsetCardFinset d s ↔ S.card = s := by simp [subsetCardFinset_def]

/-- Cardinality of `subsetCardFinset d s` is $\binom{d}{s}$. -/
theorem card_subsetCardFinset (d s : ℕ) :
    (subsetCardFinset d s).card = Nat.choose d s := by simp [subsetCardFinset_def]

/-- `subsetCardFinset d s` is nonempty whenever $s \le d$. -/
theorem subsetCardFinset_nonempty {d s : ℕ} (hsd : s ≤ d) :
    (subsetCardFinset d s).Nonempty := by
  rw [subsetCardFinset_def, Finset.powersetCard_nonempty]; simpa using hsd

/-- The uniform probability measure on all $s$-element subsets of `Fin d`. -/
noncomputable def uniformSubsetMeasure (d s : ℕ) : Measure (Finset (Fin d)) :=
  Measure.uniformOfFinset (subsetCardFinset d s)

/-- Unfolding lemma for `uniformSubsetMeasure`. -/
theorem uniformSubsetMeasure_def (d s : ℕ) :
    uniformSubsetMeasure d s = Measure.uniformOfFinset (subsetCardFinset d s) := by rfl

/-- `uniformSubsetMeasure d s` is always a finite measure. -/
theorem isFiniteMeasure_uniformSubsetMeasure (d s : ℕ) :
    IsFiniteMeasure (uniformSubsetMeasure d s) := by
  classical
  rw [isFiniteMeasure_iff, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  by_cases hcard : (subsetCardFinset d s).card = 0
  · simp [hcard]
  · simp [ENNReal.div_self (by exact_mod_cast hcard) (ENNReal.natCast_ne_top _)]

/-- `uniformSubsetMeasure d s` is a probability measure whenever $s \le d$. -/
theorem isProbabilityMeasure_uniformSubsetMeasure {d s : ℕ} (hsd : s ≤ d) :
    IsProbabilityMeasure (uniformSubsetMeasure d s) := by
  classical
  rw [isProbabilityMeasure_iff, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self (by exact_mod_cast (subsetCardFinset_nonempty hsd).card_pos.ne')
    (ENNReal.natCast_ne_top _)]

/-- Bochner expectation under `uniformSubsetMeasure d s` as a normalized finite sum. -/
theorem integral_uniformSubsetMeasure {d s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Finset (Fin d) → E) :
    ∫ S, f S ∂uniformSubsetMeasure d s =
      ((subsetCardFinset d s).card : ℝ)⁻¹ • ∑ S ∈ subsetCardFinset d s, f S := by
  have : IsFiniteMeasure (uniformSubsetMeasure d s) := isFiniteMeasure_uniformSubsetMeasure d s
  rw [integral_fintype Integrable.of_finite, uniformSubsetMeasure_def]
  have hreal : ∀ S : Finset (Fin d), (Measure.uniformOfFinset (subsetCardFinset d s)).real {S} =
      if S ∈ subsetCardFinset d s then ((subsetCardFinset d s).card : ℝ)⁻¹ else 0 := fun S ↦ by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton]; split_ifs <;>
      simp [ENNReal.toReal_inv]
  simp_rw [hreal, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.smul_sum]

/-- Every coordinate `j : Fin d` belongs to a uniformly chosen $s$-subset with probability
`s / d`. -/
theorem uniformSubsetMeasure_mem_prob {d s : ℕ} (hsd : s ≤ d) (j : Fin d) :
    (uniformSubsetMeasure d s).real {S | j ∈ S} = (s : ℝ) / (d : ℝ) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr j.pos
  have hcard_pos : (0 : ℝ) < (subsetCardFinset d s).card :=
    Nat.cast_pos.mpr (subsetCardFinset_nonempty hsd).card_pos
  have heq_count : ∀ k : Fin d,
      #{S ∈ subsetCardFinset d s | k ∈ S} = #{S ∈ subsetCardFinset d s | j ∈ S} := fun k ↦
    Finset.card_bij (fun S _ ↦ S.map (Equiv.swap j k).toEmbedding)
      (fun S hS ↦ by simp_all [Finset.mem_filter, mem_subsetCardFinset])
      (fun _ _ _ _ h ↦ Finset.map_injective (Equiv.swap j k).toEmbedding h)
      (fun T hT ↦ ⟨T.map (Equiv.swap j k).toEmbedding,
        by simp_all [Finset.mem_filter, mem_subsetCardFinset], by ext x; simp⟩)
  have hdouble : d * #{S ∈ subsetCardFinset d s | j ∈ S} = s * (subsetCardFinset d s).card := by
    have h1 : d * #{S ∈ subsetCardFinset d s | j ∈ S} =
        ∑ S ∈ subsetCardFinset d s, ∑ k : Fin d, if k ∈ S then 1 else 0 := by
      have h0 : d * #{S ∈ subsetCardFinset d s | j ∈ S} =
          ∑ k : Fin d, #{S ∈ subsetCardFinset d s | k ∈ S} := by
        simp_rw [heq_count]; simp [Finset.sum_const]
      rw [h0]; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [h1, Finset.sum_congr rfl fun S hS ↦ ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← Finset.card_filter]; simpa using (mem_subsetCardFinset d s S).mp hS
  have hreal : (uniformSubsetMeasure d s).real {S | j ∈ S} =
      (#{S ∈ subsetCardFinset d s | j ∈ S} : ℝ) / ((subsetCardFinset d s).card : ℝ) := by
    rw [measureReal_def, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    simp only [Set.mem_ofPred_eq]
  have hdouble_real : (d : ℝ) * (#{S ∈ subsetCardFinset d s | j ∈ S} : ℝ) =
      (s : ℝ) * ((subsetCardFinset d s).card : ℝ) := by exact_mod_cast hdouble
  rw [hreal]; field_simp; linarith

private theorem inv_card_mul_sum_mem {d s : ℕ} (hsd : s ≤ d) (j : Fin d) :
    ((subsetCardFinset d s).card : ℝ)⁻¹ *
        ∑ S ∈ subsetCardFinset d s, (if j ∈ S then (1 : ℝ) else 0) =
      (s : ℝ) / (d : ℝ) := by
  have hm := uniformSubsetMeasure_mem_prob hsd j
  rw [measureReal_def, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hm
  simp only [Set.mem_ofPred_eq] at hm
  rw [← hm, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; ring

/-- Reconstructed vector produced by subsampling coordinates `S` of a quantized rotated vector
`zHat` with scaling factor `c` and filling unselected coordinates from `y`. -/
noncomputable def subsampleRotatedVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (rSign : Fin d → ℝ) (c : ℝ) (S : Finset (Fin d))
    (zHat y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  hadamardInvRotate W rSign <|
    WithLp.toLp 2 fun j ↦
      (hadamardRotate W rSign y) j +
        if j ∈ S then c * (zHat j - (hadamardRotate W rSign y) j) else 0

/-- Unfolding lemma for `subsampleRotatedVec`. -/
theorem subsampleRotatedVec_def {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (rSign : Fin d → ℝ) (c : ℝ) (S : Finset (Fin d))
    (zHat y : EuclideanSpace ℝ (Fin d)) :
    subsampleRotatedVec W rSign c S zHat y = hadamardInvRotate W rSign
      (WithLp.toLp 2 fun j ↦ (hadamardRotate W rSign y) j +
        if j ∈ S then c * (zHat j - (hadamardRotate W rSign y) j) else 0) := by rfl

/-- Applying forward rotation `hadamardRotate` to `subsampleRotatedVec` recovers its
subsampled coordinate formula. -/
theorem hadamardRotate_subsampleRotatedVec {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hW : W.IsHadamard) (hs : ∀ k, rSign k = 1 ∨ rSign k = -1)
    (c : ℝ) (S : Finset (Fin d)) (zHat y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    hadamardRotate W rSign (subsampleRotatedVec W rSign c S zHat y) j =
      (hadamardRotate W rSign y) j +
        if j ∈ S then c * (zHat j - (hadamardRotate W rSign y) j) else 0 := by
  rw [subsampleRotatedVec_def, hadamardRotate_hadamardInvRotate hW hs]

/-- Unbiasedness of `subsampleRotatedVec` with scaling `μ⁻¹` for `μ = s / d` ($1 \le s \le d$). -/
theorem integral_subsampleRotatedVec {d s : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hs_pos : 1 ≤ s) (hsd : s ≤ d) (hW : W.IsHadamard)
    (hs : ∀ k, rSign k = 1 ∨ rSign k = -1) (zHat y : EuclideanSpace ℝ (Fin d)) :
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    ∫ S, subsampleRotatedVec W rSign μ⁻¹ S zHat y ∂uniformSubsetMeasure d s =
      hadamardInvRotate W rSign zHat := by
  intro μ
  have hd_pos : 0 < d := lt_of_lt_of_le hs_pos hsd
  have hμ_pos : 0 < μ := by positivity
  have hcard_pos : (0 : ℝ) < (subsetCardFinset d s).card :=
    Nat.cast_pos.mpr (subsetCardFinset_nonempty hsd).card_pos
  have hrot : hadamardRotate W rSign
      (∫ S, subsampleRotatedVec W rSign μ⁻¹ S zHat y ∂uniformSubsetMeasure d s) = zHat := by
    rw [integral_uniformSubsetMeasure, hadamardRotate_smul, hadamardRotate_sum]
    ext j; simp only [PiLp.smul_apply, smul_eq_mul]; rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hpt : ∀ S : Finset (Fin d),
        (hadamardRotate W rSign (subsampleRotatedVec W rSign μ⁻¹ S zHat y)).ofLp j =
          (hadamardRotate W rSign y) j +
            μ⁻¹ * (zHat j - (hadamardRotate W rSign y) j) *
              (if j ∈ S then (1 : ℝ) else 0) := fun S ↦ by
      rw [hadamardRotate_subsampleRotatedVec hW hs]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add,
      ← Finset.mul_sum]
    rw [show ((subsetCardFinset d s).card : ℝ)⁻¹ *
        (μ⁻¹ * (zHat j - (hadamardRotate W rSign y) j) *
          ∑ S ∈ subsetCardFinset d s, if j ∈ S then (1 : ℝ) else 0) =
      μ⁻¹ * (zHat j - (hadamardRotate W rSign y) j) * (((subsetCardFinset d s).card : ℝ)⁻¹ *
        ∑ S ∈ subsetCardFinset d s, if j ∈ S then (1 : ℝ) else 0) by ring,
      inv_card_mul_sum_mem hsd j, show (s : ℝ) / (d : ℝ) = μ from rfl]
    field_simp [hcard_pos.ne', hμ_pos.ne']; ring
  simpa [hadamardInvRotate_hadamardRotate hW hs] using congrArg (hadamardInvRotate W rSign) hrot

/-- Exact MSE identity for `subsampleRotatedVec` under uniform $s$-subset subsampling. -/
theorem integral_subsampleRotatedVec_mse_exact {d s : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hs_pos : 1 ≤ s) (hsd : s ≤ d) (hW : W.IsHadamard)
    (hs : ∀ k, rSign k = 1 ∨ rSign k = -1) (zHat y x : EuclideanSpace ℝ (Fin d)) :
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    ∫ S, ‖subsampleRotatedVec W rSign μ⁻¹ S zHat y - x‖ ^ 2 ∂uniformSubsetMeasure d s =
      μ⁻¹ * ‖hadamardInvRotate W rSign zHat - x‖ ^ 2 +
        (1 - μ) / μ * ‖x - y‖ ^ 2 +
        2 * ((1 - μ) / μ) * inner ℝ (hadamardInvRotate W rSign zHat - x) (x - y) := by
  intro μ
  have hd_pos : 0 < d := lt_of_lt_of_le hs_pos hsd
  have hμ_pos : 0 < μ := by positivity
  have hcard_pos : (0 : ℝ) < (subsetCardFinset d s).card :=
    Nat.cast_pos.mpr (subsetCardFinset_nonempty hsd).card_pos
  let Rx := hadamardRotate W rSign x
  let Ry := hadamardRotate W rSign y
  have hnorm_pt : ∀ S : Finset (Fin d),
      ‖subsampleRotatedVec W rSign μ⁻¹ S zHat y - x‖ ^ 2 = ∑ j : Fin d,
        ((μ⁻¹ ^ 2 * (zHat j - Rx j) ^ 2 + (μ⁻¹ ^ 2 - 2 * μ⁻¹) * (Rx j - Ry j) ^ 2 +
          2 * (μ⁻¹ ^ 2 - μ⁻¹) * (zHat j - Rx j) * (Rx j - Ry j)) *
            (if j ∈ S then (1 : ℝ) else 0) + (Rx j - Ry j) ^ 2) := fun S ↦ by
    rw [← norm_hadamardRotate hW hs, hadamardRotate_sub, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.sub_apply, hadamardRotate_subsampleRotatedVec hW hs]
    change (Ry j + (if j ∈ S then μ⁻¹ * (zHat j - Ry j) else 0) - Rx j) ^ 2 = _
    by_cases hj : j ∈ S <;> simp only [hj, ↓reduceIte, mul_one, mul_zero] <;> ring
  rw [integral_uniformSubsetMeasure]; simp only [smul_eq_mul, hnorm_pt]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hcoord_sum : ∀ j : Fin d, ((subsetCardFinset d s).card : ℝ)⁻¹ *
      ∑ S ∈ subsetCardFinset d s,
        ((μ⁻¹ ^ 2 * (zHat j - Rx j) ^ 2 + (μ⁻¹ ^ 2 - 2 * μ⁻¹) * (Rx j - Ry j) ^ 2 +
          2 * (μ⁻¹ ^ 2 - μ⁻¹) * (zHat j - Rx j) * (Rx j - Ry j)) *
            (if j ∈ S then (1 : ℝ) else 0) + (Rx j - Ry j) ^ 2) =
      μ⁻¹ * (zHat j - Rx j) ^ 2 + (1 - μ) / μ * (Rx j - Ry j) ^ 2 +
        2 * ((1 - μ) / μ) * (zHat j - Rx j) * (Rx j - Ry j) := fun j ↦ by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_add,
      mul_left_comm ((subsetCardFinset d s).card : ℝ)⁻¹, inv_card_mul_sum_mem hsd j,
      show (s : ℝ) / (d : ℝ) = μ from rfl]
    field_simp [hcard_pos.ne', hμ_pos.ne']; ring
  simp_rw [hcoord_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnorm_z : ∑ j : Fin d, (zHat j - Rx j) ^ 2 = ‖hadamardInvRotate W rSign zHat - x‖ ^ 2 := by
    rw [← norm_hadamardRotate hW hs, hadamardRotate_sub, hadamardRotate_hadamardInvRotate hW hs,
      EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Rx]
  have hnorm_xy : ∑ j : Fin d, (Rx j - Ry j) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [← norm_hadamardRotate hW hs, hadamardRotate_sub, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Rx, Ry]
  have hinner : ∑ j : Fin d, 2 * ((1 - μ) / μ) * (zHat j - Rx j) * (Rx j - Ry j) =
      2 * ((1 - μ) / μ) * inner ℝ (hadamardInvRotate W rSign zHat - x) (x - y) := by
    rw [show ∑ j : Fin d, 2 * ((1 - μ) / μ) * (zHat j - Rx j) * (Rx j - Ry j) =
        2 * ((1 - μ) / μ) * ∑ j : Fin d, (zHat j - Rx j) * (Rx j - Ry j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]; congr 1
    rw [← inner_hadamardRotate hW hs, hadamardRotate_sub, hadamardRotate_sub,
      hadamardRotate_hadamardInvRotate hW hs, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply, Rx, Ry]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnorm_z, hnorm_xy, hinner]

end Papers.arxiv_2102_02525

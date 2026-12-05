module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian.Measures
public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian.MixedEval

import Mathlib.Analysis.Complex.Order
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Linear and Mixed-Quartic Affine Proper Complex Gaussian Moment Helpers

This module derives integrability and closed-form second- and fourth-order moment identities for
affine forms of standard isotropic proper complex Gaussian vectors (`arXiv:2103.08871v2`,
Section III).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

/-- Integrability of the product of two affine complex Gaussian forms. -/
lemma integrable_add_lin_mul_conj_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℂ) (u v : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ (a + ∑ n, u n * z n) * star (b + ∑ n, v n * z n))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  have hu : MemLp (fun z : ι → ℂ ↦ a + ∑ n, u n * z n) 2 μ :=
    (memLp_const a).add (memLp_finsetSum Finset.univ fun n _ ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        0 (1 : Matrix ι ι ℂ) n 2 (by simp)).const_mul (u n))
  have hv : MemLp (fun z : ι → ℂ ↦ star (b + ∑ n, v n * z n)) 2 μ :=
    ((memLp_const b).add (memLp_finsetSum Finset.univ fun n _ ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        0 (1 : Matrix ι ι ℂ) n 2 (by simp)).const_mul (v n))).star
  exact hu.integrable_mul hv

/-- Expectation of the product of two affine complex Gaussian forms. -/
lemma integral_add_lin_mul_conj_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℂ) (u v : ι → ℂ) :
    ∫ z : ι → ℂ, (a + ∑ n, u n * z n) * star (b + ∑ n, v n * z n)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      a * star b + ∑ n, u n * star (v n) := by
  let L : Matrix (Fin 2) ι ℂ := Matrix.of fun i n ↦ if i = 0 then u n else v n
  let c : Fin 2 → ℂ := ![a, b]
  have hL : (L * (1 : Matrix ι ι ℂ) * Lᴴ).PosSemidef :=
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have heq :
      (fun z : ι → ℂ ↦ (a + ∑ n, u n * z n) * star (b + ∑ n, v n * z n)) =
        fun z ↦ (L *ᵥ z + c) 0 * star ((L *ᵥ z + c) 1) := by
    ext z
    have h0 : a + ∑ n, u n * z n = (L *ᵥ z + c) 0 := by
      simp only [L, c, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        ↓reduceIte, Matrix.cons_val_zero]
      rw [add_comm]
    have h1' : b + ∑ n, v n * z n = (L *ᵥ z + c) 1 := by
      simp only [L, c, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [add_comm]
    rw [h0, h1']
  have hcov : (L * (1 : Matrix ι ι ℂ) * Lᴴ) 0 1 = ∑ n, u n * star (v n) := by
    rw [Matrix.mul_one, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [L, Matrix.conjTranspose_apply]
  rw [heq,
    integral_affine_eval_std L c (fun w : Fin 2 → ℂ ↦ w 0 * star (w 1))
      (integrable_mul_conj_eval_properComplexGaussian c _ 0 1).aestronglyMeasurable,
    integral_mul_conj_eval_properComplexGaussian c hL 0 1, hcov]
  simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Integrability of the squared norm of an affine complex Gaussian form. -/
lemma integrable_norm_sq_add_lin_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℂ) (u : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖a + ∑ n, u n * z n‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  have heq : (fun z : ι → ℂ ↦ ‖a + ∑ n, u n * z n‖ ^ 2) =
      fun z ↦ ((a + ∑ n, u n * z n) * star (a + ∑ n, u n * z n)).re := by
    ext z; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [heq]; exact (integrable_add_lin_mul_conj_std a a u u).re

/-- Expectation of the squared norm of an affine complex Gaussian form. -/
lemma integral_norm_sq_add_lin_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℂ) (u : ι → ℂ) :
    ∫ z : ι → ℂ, ‖a + ∑ n, u n * z n‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      ‖a‖ ^ 2 + ∑ n, ‖u n‖ ^ 2 := by
  have h := congrArg Complex.re (integral_add_lin_mul_conj_std a a u u)
  have hre :
      (∫ z : ι → ℂ, (a + ∑ n, u n * z n) * star (a + ∑ n, u n * z n)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).re =
      ∫ z : ι → ℂ, ‖a + ∑ n, u n * z n‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) := by
    rw [← RCLike.re_eq_complex_re, ← integral_re (integrable_add_lin_mul_conj_std a a u u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hre, Complex.add_re, Complex.re_sum] at h
  have ha : (a * star a).re = ‖a‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hu (n : ι) : (u n * star (u n)).re = ‖u n‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [ha] at h; simpa only [hu] using h

/-- Integrability of the product of squared norms of two affine Gaussian forms. -/
lemma integrable_norm_sq_mul_norm_sq_add_lin_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℂ) (u v : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖a + ∑ n, u n * z n‖ ^ 2 * ‖b + ∑ n, v n * z n‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  have hu4 : MemLp (fun z : ι → ℂ ↦ a + ∑ n, u n * z n) 4 μ :=
    (memLp_const a).add (memLp_finsetSum Finset.univ fun n _ ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        0 (1 : Matrix ι ι ℂ) n 4 (by simp)).const_mul (u n))
  have hv4 : MemLp (fun z : ι → ℂ ↦ b + ∑ n, v n * z n) 4 μ :=
    (memLp_const b).add (memLp_finsetSum Finset.univ fun n _ ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        0 (1 : Matrix ι ι ℂ) n 4 (by simp)).const_mul (v n))
  have htriple : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hu2 : MemLp (fun z : ι → ℂ ↦ ‖a + ∑ n, u n * z n‖ ^ 2) 2 μ := by
    simpa only [sq] using hu4.norm.fun_mul hu4.norm
  have hv2 : MemLp (fun z : ι → ℂ ↦ ‖b + ∑ n, v n * z n‖ ^ 2) 2 μ := by
    simpa only [sq] using hv4.norm.fun_mul hv4.norm
  exact hu2.integrable_mul hv2

/-- Fourth-order mixed moment of squared norms of two affine Gaussian forms. -/
lemma integral_norm_sq_mul_norm_sq_add_lin_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℂ) (u v : ι → ℂ) :
    ∫ z : ι → ℂ, ‖a + ∑ n, u n * z n‖ ^ 2 * ‖b + ∑ n, v n * z n‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 + ‖a‖ ^ 2 * (∑ n, ‖v n‖ ^ 2) + ‖b‖ ^ 2 * (∑ n, ‖u n‖ ^ 2) +
        2 * (a * star b * ∑ n, v n * star (u n)).re +
        (∑ n, ‖u n‖ ^ 2) * (∑ n, ‖v n‖ ^ 2) + ‖∑ n, v n * star (u n)‖ ^ 2 := by
  let L : Matrix (Fin 2) ι ℂ := Matrix.of fun i n ↦ if i = 0 then u n else v n
  let c : Fin 2 → ℂ := ![a, b]
  have hL : (L * (1 : Matrix ι ι ℂ) * Lᴴ).PosSemidef :=
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have heq :
      (fun z : ι → ℂ ↦ ‖a + ∑ n, u n * z n‖ ^ 2 * ‖b + ∑ n, v n * z n‖ ^ 2) =
        fun z ↦ ‖(L *ᵥ z + c) 0‖ ^ 2 * ‖(L *ᵥ z + c) 1‖ ^ 2 := by
    ext z
    have h0 : a + ∑ n, u n * z n = (L *ᵥ z + c) 0 := by
      simp only [L, c, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        ↓reduceIte, Matrix.cons_val_zero]
      rw [add_comm]
    have h1' : b + ∑ n, v n * z n = (L *ᵥ z + c) 1 := by
      simp only [L, c, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [add_comm]
    rw [h0, h1']
  have hC00 : ((L * (1 : Matrix ι ι ℂ) * Lᴴ) 0 0).re = ∑ n, ‖u n‖ ^ 2 := by
    rw [Matrix.mul_one, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [L, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hC11 : ((L * (1 : Matrix ι ι ℂ) * Lᴴ) 1 1).re = ∑ n, ‖v n‖ ^ 2 := by
    rw [Matrix.mul_one, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [L, Matrix.conjTranspose_apply, Matrix.of_apply, one_ne_zero, ↓reduceIte,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hC10 : (L * (1 : Matrix ι ι ℂ) * Lᴴ) 1 0 = ∑ n, v n * star (u n) := by
    rw [Matrix.mul_one, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [L, Matrix.conjTranspose_apply]
  rw [heq,
    integral_affine_eval_std L c (fun w : Fin 2 → ℂ ↦ ‖w 0‖ ^ 2 * ‖w 1‖ ^ 2)
      (integrable_norm_sq_mul_norm_sq_eval_properComplexGaussian
        c _ 0 1).aestronglyMeasurable,
    integral_norm_sq_mul_norm_sq_eval_properComplexGaussian c hL 0 1,
    hC00, hC11, hC10]
  simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]

end Papers.arxiv_2103_08871

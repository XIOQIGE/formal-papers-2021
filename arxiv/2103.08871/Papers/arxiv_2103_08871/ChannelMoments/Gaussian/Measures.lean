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

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

/-!
# Standard Isotropic Proper Complex Gaussian Measures

This module defines the standard proper complex Gaussian measures `stdVecMeasure`,
`stdMatMeasure`, and `stdUsersMeasure` and the Hölder conjugate triples used in the channel
moment proofs (`arXiv:2103.08871v2`, Section III).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Standard isotropic proper complex Gaussian measure on `Fin N → ℂ`. -/
@[expose]
def stdVecMeasure (N : ℕ) : Measure (Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Defining equation for `stdVecMeasure`. -/
theorem stdVecMeasure_def (N : ℕ) :
    stdVecMeasure N =
      TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

/-- Standard isotropic proper complex Gaussian measure on `Fin N × Fin M → ℂ`. -/
@[expose]
def stdMatMeasure (N M : ℕ) : Measure (Fin N × Fin M → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)

/-- Defining equation for `stdMatMeasure`. -/
theorem stdMatMeasure_def (N M : ℕ) :
    stdMatMeasure N M =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) :=
  rfl

/-- Product of `K` independent standard isotropic proper complex Gaussian vectors on `Fin N → ℂ`. -/
@[expose]
def stdUsersMeasure (N K : ℕ) : Measure (Fin K → Fin N → ℂ) :=
  Measure.pi fun _ : Fin K ↦ stdVecMeasure N

/-- Defining equation for `stdUsersMeasure`. -/
theorem stdUsersMeasure_def (N K : ℕ) :
    stdUsersMeasure N K = Measure.pi fun _ : Fin K ↦ stdVecMeasure N :=
  rfl

/-- Probability-measure instance for `stdVecMeasure`. -/
instance instIsProbStdVec (N : ℕ) : IsProbabilityMeasure (stdVecMeasure N) := by
  rw [stdVecMeasure_def]; infer_instance

/-- Probability-measure instance for `stdMatMeasure`. -/
instance instIsProbStdMat (N M : ℕ) : IsProbabilityMeasure (stdMatMeasure N M) := by
  rw [stdMatMeasure_def]; infer_instance

/-- Probability-measure instance for `stdUsersMeasure`. -/
instance instIsProbStdUsers (N K : ℕ) : IsProbabilityMeasure (stdUsersMeasure N K) := by
  rw [stdUsersMeasure_def]; infer_instance

/-- Hölder conjugate triple `(4, 4, 2)` in `ℝ≥0∞`. -/
lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2' : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl h2) (Or.inl h2'),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel h2 h2', one_mul]

/-- Hölder conjugate triple `(8, 8, 4)` in `ℝ≥0∞`. -/
lemma holderTriple_eight_eight_four : ENNReal.HolderTriple 8 8 4 where
  inv_add_inv_eq_inv := by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2' : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (Or.inl h2) (Or.inl h2'),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel h2 h2', one_mul]

end Papers.arxiv_2103_08871

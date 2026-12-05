module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, David P. Woodruff,
   "The Product of Gaussian Matrices is Close to Gaussian", arXiv:2108.09887 (v1, 2021),
   https://arxiv.org/abs/2108.09887. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09887.Defs
public import Papers.arxiv_2108_09887.TVDataProcessing

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Expectation of the Schatten-4 Functional for Gaussian Matrix Products

Formalizes Section 4.1 (`sec:mean`), Appendix A (`sec:omitted_mean`), and the repaired first
moment lemma (Section 4, Lemma 1) of Yi Li and David P. Woodruff, *The Product of Gaussian
Matrices is Close to Gaussian* (`arXiv:2108.09887v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Filter TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Nat NNReal Topology

namespace Papers.arxiv_2108_09887

/-! ### 1. Gaussian Entry Moments, `MemLp`, and 4-Point Wick Formula -/
section GaussianMoments
private lemma integral_pow_two_mul_add_one_gaussianReal (n : ℕ) (v : ℝ≥0) :
    ∫ x, x ^ (2 * n + 1) ∂(gaussianReal 0 v) = 0 := by
  simpa [centralMoment] using centralMoment_id_two_mul_add_one_gaussianReal 0 v n
private lemma integral_pow_two_mul_gaussianReal (n : ℕ) (v : ℝ≥0) :
    ∫ x, x ^ (2 * n) ∂(gaussianReal 0 v) = (v : ℝ) ^ n * (2 * n - 1 : ℕ)‼ := by
  simpa using integral_sub_pow_two_mul_gaussianReal 0 v n
private lemma integral_id_gaussianReal_zero_one : ∫ x, x ∂(gaussianReal 0 1) = 0 := by simp
/-- Second moment of `N(0, 1)`. -/
@[local simp] theorem integral_sq_gaussianReal_zero_one :
    ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa using integral_pow_two_mul_gaussianReal 1 1
/-- Third moment of `N(0, 1)`. -/
@[local simp] theorem integral_pow_three_gaussianReal_zero_one :
    ∫ x, x ^ 3 ∂(gaussianReal 0 1) = 0 := by
  simpa using integral_pow_two_mul_add_one_gaussianReal 1 1
/-- Fourth moment of `N(0, 1)`. -/
@[local simp] theorem integral_pow_four_gaussianReal_zero_one :
    ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := integral_pow_two_mul_gaussianReal 2 1; norm_num [Nat.doubleFactorial] at h; exact h
/-- Sixth moment of `N(0, 1)`. -/
@[local simp] theorem integral_pow_six_gaussianReal_zero_one :
    ∫ x, x ^ 6 ∂(gaussianReal 0 1) = 15 := by
  have h := integral_pow_two_mul_gaussianReal 3 1; norm_num [Nat.doubleFactorial] at h; exact h
/-- Eighth moment of `N(0, 1)`. -/
@[local simp] theorem integral_pow_eight_gaussianReal_zero_one :
    ∫ x, x ^ 8 ∂(gaussianReal 0 1) = 105 := by
  have h := integral_pow_two_mul_gaussianReal 4 1; norm_num [Nat.doubleFactorial] at h; exact h
/-- Every matrix entry of `stdGaussianMatrix p q` lies in `L^r` for all finite `r : ℝ≥0`. -/
theorem memLp_entry_stdGaussianMatrix (p q : ℕ) (i : Fin p) (j : Fin q) (r : ℝ≥0) :
    MemLp (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i j) r (stdGaussianMatrix p q) := by
  simpa [stdGaussianMatrix_def] using memLp_apply_matrixNormalMeasure 0 1 1 i j r
/-- Every matrix entry of `scaledStdGaussianMatrix p q s` lies in `L^r` for finite `r`. -/
theorem memLp_entry_scaledStdGaussianMatrix (p q : ℕ) (s : ℝ) (i : Fin p) (j : Fin q) (r : ℝ≥0) :
    MemLp (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i j) r (scaledStdGaussianMatrix p q s) := by
  rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def, memLp_map_measure_iff
    (by fun_prop : Continuous fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i j).aestronglyMeasurable
    (continuous_const_smul s).measurable.aemeasurable]
  simpa [Function.comp_def, smul_eq_mul] using (memLp_entry_stdGaussianMatrix p q i j r).const_mul s
/-- Any product of four matrix entries is integrable when entries lie in `L^4`. -/
theorem integrable_four_entries_of_memLp_four {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : ∀ i j, MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i j) 4 μ)
    (i₁ i₂ i₃ i₄ : Fin p) (j₁ j₂ j₃ j₄ : Fin q) :
    Integrable (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i₁ j₁ * A i₂ j₂ * A i₃ j₃ * A i₄ j₄) μ := by
  have _ : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal (by norm_num [Real.holderTriple_iff])
  have _ : ENNReal.HolderTriple 2 2 1 :=
    ENNReal.HolderTriple.of_toReal (by norm_num [Real.holderTriple_iff])
  have h12 : MemLp (fun A : Matrix _ _ ℝ ↦ A i₁ j₁ * A i₂ j₂) 2 μ := (hμ i₁ j₁).fun_mul (hμ i₂ j₂)
  have h34 : MemLp (fun A : Matrix _ _ ℝ ↦ A i₃ j₃ * A i₄ j₄) 2 μ := (hμ i₃ j₃).fun_mul (hμ i₄ j₄)
  have h1234 : MemLp (fun A : Matrix _ _ ℝ ↦ (A i₁ j₁ * A i₂ j₂) * (A i₃ j₃ * A i₄ j₄)) 1 μ :=
    h12.fun_mul h34
  exact (memLp_one_iff_integrable.mp h1234).congr (ae_of_all _ fun A ↦ by ring)
/-- `schattenFourPow` is integrable under any measure whose matrix entries lie in `L^4`. -/
theorem integrable_schattenFourPow_of_memLp_four {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : ∀ i j, MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i j) 4 μ) :
    Integrable (schattenFourPow (p := p) (q := q)) μ := by
  rw [show (schattenFourPow (p := p) (q := q)) = fun A ↦ ∑ j : Fin q, ∑ k : Fin q, ∑ i : Fin p,
      ∑ l : Fin p, A i j * A i k * A l j * A l k from funext fun A ↦ by
    rw [schattenFourPow_eq_sum_sq]; refine Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      integrable_four_entries_of_memLp_four hμ i i l l j k j k
private lemma integral_four_entries_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ a₂ a₃ a₄ : ι) :
    ∫ x : ι → ℝ, x a₁ * x a₂ * x a₃ * x a₄ ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      (if a₁ = a₂ ∧ a₃ = a₄ then 1 else 0) + (if a₁ = a₃ ∧ a₂ = a₄ then 1 else 0) +
      (if a₁ = a₄ ∧ a₂ = a₃ then 1 else 0) := by
  let c : ι → ℕ := fun k ↦ (if k = a₁ then 1 else 0) + (if k = a₂ then 1 else 0) +
    (if k = a₃ then 1 else 0) + (if k = a₄ then 1 else 0)
  have hprod : (fun x : ι → ℝ ↦ x a₁ * x a₂ * x a₃ * x a₄) = fun x ↦ ∏ k : ι, x k ^ c k :=
    funext fun x ↦ by
      have h1 (a : ι) : ∏ k : ι, x k ^ (if k = a then 1 else 0) = x a := by
        simp [Finset.prod_ite_eq']
      simp only [c, pow_add, Finset.prod_mul_distrib, h1]
  rw [hprod, integral_fintype_prod_eq_prod (fun k t ↦ t ^ c k)]
  have hpair {u v : ι} (huv : u ≠ v) (hu : c u = 2) (hv : c v = 2)
      (hrest : ∀ k, k ≠ u → k ≠ v → c k = 0) : ∏ k : ι, ∫ t : ℝ, t ^ c k ∂gaussianReal 0 1 = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.prod_eq_one (fun k hk ↦ by simp [hrest k
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)]),
      mul_one, hu, hv, integral_sq_gaussianReal_zero_one, mul_one]
  have hzero (u : ι) (hu : c u = 1) : ∏ k : ι, ∫ t : ℝ, t ^ c k ∂gaussianReal 0 1 = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])
  by_cases h12 : a₁ = a₂
  · subst a₂; by_cases h13 : a₁ = a₃
    · subst a₃; by_cases h14 : a₁ = a₄
      · subst a₄; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₁), Finset.prod_eq_one
          (fun k hk ↦ by simp [c, Finset.ne_of_mem_erase hk]), mul_one,
          show c a₁ = 4 by simp [c], integral_pow_four_gaussianReal_zero_one]; norm_num
      · rw [hzero a₄ (by simp [c, Ne.symm h14])]; simp [h14]
    · by_cases h34 : a₃ = a₄
      · subst a₄; rw [hpair h13 (by simp [c, h13]) (by simp [c, Ne.symm h13])
          (fun k hk1 hk3 ↦ by simp [c, hk1, hk3])]; simp [h13]
      · rw [hzero a₃ (by simp [c, Ne.symm h13, h34])]; simp [h13, h34]
  · by_cases h13 : a₁ = a₃
    · subst a₃; by_cases h24 : a₂ = a₄
      · subst a₄; rw [hpair h12 (by simp [c, h12]) (by simp [c, Ne.symm h12])
          (fun k hk1 hk2 ↦ by simp [c, hk1, hk2])]; simp [h12]
      · rw [hzero a₂ (by simp [c, Ne.symm h12, h24])]; simp [h12, Ne.symm h12, h24]
    · by_cases h14 : a₁ = a₄
      · subst a₄; by_cases h23 : a₂ = a₃
        · subst a₃; rw [hpair h12 (by simp [c, h12]) (by simp [c, Ne.symm h12])
            (fun k hk1 hk2 ↦ by simp [c, hk1, hk2])]; simp [h12]
        · rw [hzero a₂ (by simp [c, Ne.symm h12, h23])]; simp [h12, Ne.symm h12, h23]
      · rw [hzero a₁ (by simp [c, h12, h13, h14])]; simp [h12, h13, h14]
/-- **4-point Wick formula for `stdGaussianMatrix p q`**. -/
theorem integral_four_entries_stdGaussianMatrix (p q : ℕ) (i₁ i₂ i₃ i₄ : Fin p)
    (j₁ j₂ j₃ j₄ : Fin q) :
    ∫ G : Matrix (Fin p) (Fin q) ℝ, G i₁ j₁ * G i₂ j₂ * G i₃ j₃ * G i₄ j₄ ∂(stdGaussianMatrix p q) =
      (if i₁ = i₂ ∧ j₁ = j₂ ∧ i₃ = i₄ ∧ j₃ = j₄ then 1 else 0) +
      (if i₁ = i₃ ∧ j₁ = j₃ ∧ i₂ = i₄ ∧ j₂ = j₄ then 1 else 0) +
      (if i₁ = i₄ ∧ j₁ = j₄ ∧ i₂ = i₃ ∧ j₂ = j₃ then 1 else 0) := by
  let mp := measurePreserving_entry_stdGaussianMatrix p q
  rw [show (∫ G : Matrix (Fin p) (Fin q) ℝ, G i₁ j₁ * G i₂ j₂ * G i₃ j₃ * G i₄ j₄
      ∂(stdGaussianMatrix p q)) = ∫ x : Fin p × Fin q → ℝ,
      x (i₁, j₁) * x (i₂, j₂) * x (i₃, j₃) * x (i₄, j₄)
      ∂(Measure.pi fun _ : Fin p × Fin q ↦ gaussianReal 0 1) from by
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (by fun_prop)],
    integral_four_entries_pi_gaussianReal]; simp [Prod.ext_iff, and_assoc]
end GaussianMoments

/-! ### 2. Bilateral Orthogonal Invariance and `S_1`–`S_6` Decomposition -/
section BilateralInvariance
/-- Bilateral orthogonal invariance of a `p × q` matrix law under left `O(p)` and right `O(q)`. -/
def IsBilatOrthInvariant {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : Prop :=
  (∀ Q : Matrix.orthogonalGroup (Fin p) ℝ,
    μ.map (fun A : Matrix (Fin p) (Fin q) ℝ ↦ (Q : Matrix (Fin p) (Fin p) ℝ) * A) = μ) ∧
  (∀ R : Matrix.orthogonalGroup (Fin q) ℝ,
    μ.map (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A * (R : Matrix (Fin q) (Fin q) ℝ)) = μ)
/-- `stdGaussianMatrix p q` is bilaterally orthogonally invariant. -/
theorem isBilatOrthInvariant_stdGaussianMatrix (p q : ℕ) :
    IsBilatOrthInvariant (stdGaussianMatrix p q) :=
  ⟨fun Q ↦ (measurePreserving_mul_left_stdGaussianMatrix (n := q)
      ((Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2)).map_eq,
   fun R ↦ (measurePreserving_mul_right_stdGaussianMatrix (m := p)
      ((Matrix.mem_orthogonalGroup_iff' _ _).mp R.2)).map_eq⟩
private lemma measurable_mul_left {p q : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (fun A : Matrix (Fin p) (Fin q) ℝ ↦ Q * A) :=
  (continuous_const.matrix_mul continuous_id).measurable
private lemma measurable_mul_right {p q : ℕ} (R : Matrix (Fin q) (Fin q) ℝ) :
    Measurable (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A * R) :=
  (continuous_id.matrix_mul continuous_const).measurable
/-- Scaling a bilaterally orthogonally invariant measure preserves bilateral invariance. -/
theorem isBilatOrthInvariant_smul {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : IsBilatOrthInvariant μ) (c : ℝ) :
    IsBilatOrthInvariant (μ.map (fun A : Matrix (Fin p) (Fin q) ℝ ↦ c • A)) := by
  have hsc : Measurable (fun A : Matrix (Fin p) (Fin q) ℝ ↦ c • A) := by fun_prop
  refine ⟨fun Q ↦ ?_, fun R ↦ ?_⟩
  · rw [Measure.map_map (measurable_mul_left _) hsc, show (fun A : Matrix (Fin p) (Fin q) ℝ ↦
        (Q : Matrix (Fin p) (Fin p) ℝ) * A) ∘ (fun A ↦ c • A) = (fun A ↦ c • A) ∘
        (fun A ↦ (Q : Matrix (Fin p) (Fin p) ℝ) * A) from funext fun _ ↦ by simp [Matrix.mul_smul],
      ← Measure.map_map hsc (measurable_mul_left _), hμ.1 Q]
  · rw [Measure.map_map (measurable_mul_right _) hsc, show (fun A : Matrix (Fin p) (Fin q) ℝ ↦
        A * (R : Matrix (Fin q) (Fin q) ℝ)) ∘ (fun A ↦ c • A) = (fun A ↦ c • A) ∘
        (fun A ↦ A * (R : Matrix (Fin q) (Fin q) ℝ)) from funext fun _ ↦ by simp [Matrix.smul_mul],
      ← Measure.map_map hsc (measurable_mul_right _), hμ.2 R]
/-- `scaledStdGaussianMatrix p q s` is bilaterally orthogonally invariant. -/
theorem isBilatOrthInvariant_scaledStdGaussianMatrix (p q : ℕ) (s : ℝ) :
    IsBilatOrthInvariant (scaledStdGaussianMatrix p q s) := by
  rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def]
  exact isBilatOrthInvariant_smul (isBilatOrthInvariant_stdGaussianMatrix p q) s
/-- Multiplying independent left-`O(p)`-invariant `B` and right-`O(q)`-invariant `G` yields a
bilaterally orthogonally invariant law. -/
theorem isBilatOrthInvariant_mul {p d q : ℕ} {μB : Measure (Matrix (Fin p) (Fin d) ℝ)}
    {μG : Measure (Matrix (Fin d) (Fin q) ℝ)} [IsProbabilityMeasure μG]
    (hB : ∀ Q : Matrix.orthogonalGroup (Fin p) ℝ,
      μB.map (fun B ↦ (Q : Matrix (Fin p) (Fin p) ℝ) * B) = μB)
    (hG : ∀ R : Matrix.orthogonalGroup (Fin q) ℝ,
      μG.map (fun G ↦ G * (R : Matrix (Fin q) (Fin q) ℝ)) = μG) :
    IsBilatOrthInvariant ((μB.prod μG).map (fun x ↦ x.1 * x.2)) := by
  have hm : Measurable (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin d) (Fin q) ℝ ↦ x.1 * x.2) :=
    (continuous_fst.matrix_mul continuous_snd).measurable
  refine ⟨fun Q ↦ ?_, fun R ↦ ?_⟩
  · rw [Measure.map_map (measurable_mul_left _) hm, show (fun A : Matrix (Fin p) (Fin q) ℝ ↦
        (Q : Matrix (Fin p) (Fin p) ℝ) * A) ∘ (fun x : Matrix (Fin p) (Fin d) ℝ ×
        Matrix (Fin d) (Fin q) ℝ ↦ x.1 * x.2) = (fun x ↦ x.1 * x.2) ∘
        Prod.map (fun B ↦ (Q : Matrix (Fin p) (Fin p) ℝ) * B) id from
        funext fun ⟨_, _⟩ ↦ by simp [Matrix.mul_assoc],
      ← Measure.map_map hm ((measurable_mul_left _).prodMap measurable_id),
      ← Measure.map_prod_map μB μG (measurable_mul_left _) measurable_id, hB Q, Measure.map_id]
  · rw [Measure.map_map (measurable_mul_right _) hm, show (fun A : Matrix (Fin p) (Fin q) ℝ ↦
        A * (R : Matrix (Fin q) (Fin q) ℝ)) ∘ (fun x : Matrix (Fin p) (Fin d) ℝ ×
        Matrix (Fin d) (Fin q) ℝ ↦ x.1 * x.2) = (fun x ↦ x.1 * x.2) ∘
        Prod.map id (fun G ↦ G * (R : Matrix (Fin q) (Fin q) ℝ)) from
        funext fun ⟨_, _⟩ ↦ by simp [Matrix.mul_assoc],
      ← Measure.map_map hm (measurable_id.prodMap (measurable_mul_right _)),
      ← Measure.map_prod_map μB μG measurable_id (measurable_mul_right _), hG R, Measure.map_id]
private lemma permMatrix_mul_eq_submatrix {p q : ℕ} (σ : Equiv.Perm (Fin p))
    (τ : Equiv.Perm (Fin q)) (A : Matrix (Fin p) (Fin q) ℝ) :
    (σ.permMatrix ℝ * A) * (τ⁻¹).permMatrix ℝ = A.submatrix σ τ := by
  ext i j; rw [Matrix.mul_apply, Matrix.submatrix_apply]
  have hcol (k : Fin q) : ((σ.permMatrix ℝ * A) i k) * (((τ⁻¹).permMatrix ℝ) k j) =
      if τ⁻¹ k = j then A (σ i) k else 0 := by
    rw [Matrix.mul_apply]
    have hrow (m : Fin p) : (σ.permMatrix ℝ i m) * A m k = if σ i = m then A m k else 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp_rw [hrow, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp_rw [hcol, show ∀ k : Fin q, τ⁻¹ k = j ↔ k = τ j from fun _ ↦ Equiv.symm_apply_eq τ]; simp
/-- Permuting rows and columns leaves any bilaterally orthogonally invariant law unchanged. -/
theorem map_submatrix_of_isBilatOrthInvariant {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : IsBilatOrthInvariant μ) (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    μ.map (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A.submatrix σ τ) = μ := by
  let Q : Matrix.orthogonalGroup (Fin p) ℝ :=
    ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩
  let R : Matrix.orthogonalGroup (Fin q) ℝ :=
    ⟨(τ⁻¹).permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ τ⁻¹⟩
  rw [show (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A.submatrix σ τ) =
      (fun A ↦ A * (R : Matrix (Fin q) (Fin q) ℝ)) ∘ (fun A ↦ (Q : Matrix (Fin p) (Fin p) ℝ) * A)
      from funext fun A ↦ (permMatrix_mul_eq_submatrix σ τ A).symm,
    ← Measure.map_map (measurable_mul_right _) (measurable_mul_left _), hμ.1 Q, hμ.2 R]
private def permPair {n : ℕ} (a b c d : Fin n) : Equiv.Perm (Fin n) :=
  (Equiv.swap a c).trans (Equiv.swap (Equiv.swap a c b) d)
private lemma permPair_fst {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    permPair a b c d a = c := by
  have hne : c ≠ Equiv.swap a c b := fun h ↦ hab ((Equiv.swap a c).injective (by simpa using h))
  simp [permPair, Equiv.swap_apply_of_ne_of_ne hne hcd]
private lemma permPair_snd {n : ℕ} (a b c d : Fin n) : permPair a b c d b = d := by simp [permPair]
/-- Diagonal fourth-moment quantity `S_1(μ) = E[A_{00}^4]` (guarded). -/
def momentS1 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hp : 0 < p then if hq : 0 < q then ∫ A, A ⟨0, hp⟩ ⟨0, hq⟩ ^ 4 ∂μ else 0 else 0
/-- Off-diagonal row fourth-moment quantity `S_2(μ) = E[A_{10}^4]` (guarded). -/
def momentS2 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hp : 1 < p then if hq : 0 < q then ∫ A, A ⟨1, hp⟩ ⟨0, hq⟩ ^ 4 ∂μ else 0 else 0
/-- Same-column fourth-order moment `S_3(μ) = E[A_{00}^2 A_{10}^2]` (guarded). -/
def momentS3 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hp : 1 < p then if hq : 0 < q then
    ∫ A, A ⟨0, by omega⟩ ⟨0, hq⟩ ^ 2 * A ⟨1, hp⟩ ⟨0, hq⟩ ^ 2 ∂μ else 0 else 0
/-- Same-row fourth-order moment `S_4(μ) = E[A_{00}^2 A_{01}^2]` (guarded). -/
def momentS4 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hp : 0 < p then if hq : 1 < q then
    ∫ A, A ⟨0, hp⟩ ⟨0, by omega⟩ ^ 2 * A ⟨0, hp⟩ ⟨1, hq⟩ ^ 2 ∂μ else 0 else 0
/-- Disjoint-position squared moment `S_5(μ) = E[A_{00}^2 A_{11}^2]` (guarded). -/
def momentS5 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hp : 1 < p then if hq : 1 < q then
    ∫ A, A ⟨0, by omega⟩ ⟨0, by omega⟩ ^ 2 * A ⟨1, hp⟩ ⟨1, hq⟩ ^ 2 ∂μ else 0 else 0
/-- Rectangle fourth-order moment `S_6(μ) = E[A_{00} A_{01} A_{10} A_{11}]` (guarded). -/
def momentS6 {p q : ℕ} (μ : Measure (Matrix (Fin p) (Fin q) ℝ)) : ℝ :=
  if hp : 1 < p then if hq : 1 < q then ∫ A, A ⟨0, by omega⟩ ⟨0, by omega⟩ *
    A ⟨0, by omega⟩ ⟨1, hq⟩ * A ⟨1, hp⟩ ⟨0, by omega⟩ * A ⟨1, hp⟩ ⟨1, hq⟩ ∂μ else 0 else 0
private lemma integral_submatrix_eq_self {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : IsBilatOrthInvariant μ) (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))
    {f : Matrix (Fin p) (Fin q) ℝ → ℝ} (hf : Continuous f) :
    ∫ A, f (A.submatrix σ τ) ∂μ = ∫ A, f A ∂μ := by
  have hm : Measurable (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A.submatrix σ τ) :=
    (continuous_id.matrix_submatrix σ τ).measurable
  have hmap := integral_map (μ := μ) hm.aemeasurable hf.aestronglyMeasurable
  rw [map_submatrix_of_isBilatOrthInvariant hμ σ τ] at hmap
  exact hmap.symm
/-- Under bilateral orthogonal invariance, every entry has fourth moment `momentS1 μ`. -/
theorem integral_entry_pow_four_eq_momentS1 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : IsBilatOrthInvariant μ) (i : Fin p) (j : Fin q) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, A i j ^ 4 ∂μ = momentS1 μ := by
  have hp := i.pos; have hq := j.pos
  rw [momentS1, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simpa [Matrix.submatrix_apply] using integral_submatrix_eq_self hμ (Equiv.swap ⟨0, hp⟩ i)
    (Equiv.swap ⟨0, hq⟩ j) (by fun_prop : Continuous fun A : Matrix _ _ ℝ ↦ A ⟨0, hp⟩ ⟨0, hq⟩ ^ 4)
/-- Under bilateral orthogonal invariance, `S_2 = S_1` whenever `1 < p` and `0 < q`. -/
theorem momentS2_eq_momentS1 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : IsBilatOrthInvariant μ) (hp : 1 < p) (hq : 0 < q) : momentS2 μ = momentS1 μ := by
  rw [momentS2, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  exact integral_entry_pow_four_eq_momentS1 hμ ⟨1, hp⟩ ⟨0, hq⟩
/-- Distinct rows in the same column have fourth moment `momentS3 μ`. -/
theorem integral_same_col_sq_mul_sq_eq_momentS3 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : IsBilatOrthInvariant μ) {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) (j : Fin q) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, A i₁ j ^ 2 * A i₂ j ^ 2 ∂μ = momentS3 μ := by
  have hp : 1 < p := by_contra fun h ↦ hi (Fin.ext (by omega)); have hq := j.pos
  have h01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, hp⟩ := by simp [Fin.ext_iff]
  rw [momentS3, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simpa [Matrix.submatrix_apply, permPair_fst h01 hi, permPair_snd] using
    integral_submatrix_eq_self hμ (permPair ⟨0, by omega⟩ ⟨1, hp⟩ i₁ i₂) (Equiv.swap ⟨0, hq⟩ j)
      (by fun_prop : Continuous fun A : Matrix (Fin p) (Fin q) ℝ ↦
        A ⟨0, by omega⟩ ⟨0, hq⟩ ^ 2 * A ⟨1, hp⟩ ⟨0, hq⟩ ^ 2)
/-- Distinct columns in the same row have fourth moment `momentS4 μ`. -/
theorem integral_same_row_sq_mul_sq_eq_momentS4 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : IsBilatOrthInvariant μ) (i : Fin p) {j₁ j₂ : Fin q} (hj : j₁ ≠ j₂) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, A i j₁ ^ 2 * A i j₂ ^ 2 ∂μ = momentS4 μ := by
  have hp := i.pos; have hq : 1 < q := by_contra fun h ↦ hj (Fin.ext (by omega))
  have h01 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, hq⟩ := by simp [Fin.ext_iff]
  rw [momentS4, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simpa [Matrix.submatrix_apply, permPair_fst h01 hj, permPair_snd] using
    integral_submatrix_eq_self hμ (Equiv.swap ⟨0, hp⟩ i) (permPair ⟨0, by omega⟩ ⟨1, hq⟩ j₁ j₂)
      (by fun_prop : Continuous fun A : Matrix (Fin p) (Fin q) ℝ ↦
        A ⟨0, hp⟩ ⟨0, by omega⟩ ^ 2 * A ⟨0, hp⟩ ⟨1, hq⟩ ^ 2)
/-- Entries in distinct rows and columns have squared product expectation `momentS5 μ`. -/
theorem integral_diff_entry_sq_mul_sq_eq_momentS5 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : IsBilatOrthInvariant μ) {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) {j₁ j₂ : Fin q} (hj : j₁ ≠ j₂) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, A i₁ j₁ ^ 2 * A i₂ j₂ ^ 2 ∂μ = momentS5 μ := by
  have hp : 1 < p := by_contra fun h ↦ hi (Fin.ext (by omega))
  have hq : 1 < q := by_contra fun h ↦ hj (Fin.ext (by omega))
  have h01p : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, hp⟩ := by simp [Fin.ext_iff]
  have h01q : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, hq⟩ := by simp [Fin.ext_iff]
  rw [momentS5, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simpa [Matrix.submatrix_apply, permPair_fst h01p hi, permPair_fst h01q hj, permPair_snd] using
    integral_submatrix_eq_self hμ (permPair ⟨0, by omega⟩ ⟨1, hp⟩ i₁ i₂)
      (permPair ⟨0, by omega⟩ ⟨1, hq⟩ j₁ j₂)
      (by fun_prop : Continuous fun A : Matrix (Fin p) (Fin q) ℝ ↦
        A ⟨0, by omega⟩ ⟨0, by omega⟩ ^ 2 * A ⟨1, hp⟩ ⟨1, hq⟩ ^ 2)
/-- Under bilateral orthogonal invariance, any `2 × 2` rectangle has expectation `momentS6 μ`. -/
theorem integral_rect_entries_eq_momentS6 {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : IsBilatOrthInvariant μ) {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) {j₁ j₂ : Fin q} (hj : j₁ ≠ j₂) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, A i₁ j₁ * A i₁ j₂ * A i₂ j₁ * A i₂ j₂ ∂μ = momentS6 μ := by
  have hp : 1 < p := by_contra fun h ↦ hi (Fin.ext (by omega))
  have hq : 1 < q := by_contra fun h ↦ hj (Fin.ext (by omega))
  have h01p : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, hp⟩ := by simp [Fin.ext_iff]
  have h01q : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, hq⟩ := by simp [Fin.ext_iff]
  rw [momentS6, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simpa [Matrix.submatrix_apply, permPair_fst h01p hi, permPair_fst h01q hj, permPair_snd] using
    integral_submatrix_eq_self hμ (permPair ⟨0, by omega⟩ ⟨1, hp⟩ i₁ i₂)
      (permPair ⟨0, by omega⟩ ⟨1, hq⟩ j₁ j₂)
      (by fun_prop : Continuous fun A : Matrix (Fin p) (Fin q) ℝ ↦
        A ⟨0, by omega⟩ ⟨0, by omega⟩ * A ⟨0, by omega⟩ ⟨1, hq⟩ *
          A ⟨1, hp⟩ ⟨0, by omega⟩ * A ⟨1, hp⟩ ⟨1, hq⟩)
private lemma sum_pairs_eq_diag_add_off {n : ℕ} (f : Fin n → Fin n → ℝ) (c₁ c₂ : ℝ)
    (h1 : ∀ i, f i i = c₁) (h2 : ∀ i l, i ≠ l → f i l = c₂) :
    ∑ i : Fin n, ∑ l : Fin n, f i l = (n : ℝ) * c₁ + (n : ℝ) * ((n : ℝ) - 1) * c₂ := by
  have hrow (i : Fin n) : ∑ l : Fin n, f i l = c₁ + ((n : ℝ) - 1) * c₂ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), h1 i,
      Finset.sum_congr rfl (fun l hl ↦ h2 i l (Finset.ne_of_mem_erase hl).symm), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt i.pos), Nat.cast_one]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
private lemma gram_entry_sq_eq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (j k : Fin q) :
    (Aᵀ * A) j k ^ 2 = ∑ i : Fin p, ∑ l : Fin p, A i j * A i k * A l j * A l k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma integrable_gram_entry_sq {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hL4 : ∀ i j, MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i j) 4 μ) (j k : Fin q) :
    Integrable (fun A : Matrix (Fin p) (Fin q) ℝ ↦ (Aᵀ * A) j k ^ 2) μ := by
  rw [show (fun A : Matrix _ _ ℝ ↦ (Aᵀ * A) j k ^ 2) = _ from funext fun A ↦ gram_entry_sq_eq A j k]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
    integrable_four_entries_of_memLp_four hL4 i i l l j k j k
private lemma integral_gram_entry_sq_eq {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hL4 : ∀ i j, MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i j) 4 μ) (j k : Fin q) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, (Aᵀ * A) j k ^ 2 ∂μ =
      ∑ i : Fin p, ∑ l : Fin p, ∫ A, A i j * A i k * A l j * A l k ∂μ := by
  rw [show (fun A : Matrix _ _ ℝ ↦ (Aᵀ * A) j k ^ 2) = _ from funext fun A ↦ gram_entry_sq_eq A j k,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      integrable_four_entries_of_memLp_four hL4 i i l l j k j k]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun l _ ↦
    integrable_four_entries_of_memLp_four hL4 i i l l j k j k
/-- Exact Schatten-4 fourth-moment decomposition under bilateral orthogonal invariance. -/
theorem integral_schattenFourPow_eq_S {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    (hμ : IsBilatOrthInvariant μ)
    (hL4 : ∀ i j, MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i j) 4 μ) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, schattenFourPow A ∂μ =
      (p : ℝ) * q * momentS1 μ + (p : ℝ) * q * (p - 1) * momentS3 μ +
      (p : ℝ) * q * (q - 1) * momentS4 μ + (p : ℝ) * (p - 1) * q * (q - 1) * momentS6 μ := by
  simp_rw [schattenFourPow_eq_sum_sq]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ integrable_gram_entry_sq hL4 j k]
  simp_rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_gram_entry_sq hL4 _ k]
  rw [sum_pairs_eq_diag_add_off _ ((p : ℝ) * momentS1 μ + (p : ℝ) * ((p : ℝ) - 1) * momentS3 μ)
    ((p : ℝ) * momentS4 μ + (p : ℝ) * ((p : ℝ) - 1) * momentS6 μ)
    (fun j ↦ by
      rw [integral_gram_entry_sq_eq hL4 j j]; exact sum_pairs_eq_diag_add_off _ _ _
        (fun i ↦ by convert integral_entry_pow_four_eq_momentS1 hμ i j using 2; funext A; ring)
        fun _ _ hne ↦ by
          convert integral_same_col_sq_mul_sq_eq_momentS3 hμ hne j using 2; funext A; ring)
    fun j k hjk ↦ by
      rw [integral_gram_entry_sq_eq hL4 j k]; exact sum_pairs_eq_diag_add_off _ _ _
        (fun i ↦ by
          convert integral_same_row_sq_mul_sq_eq_momentS4 hμ i hjk using 2; funext A; ring)
        fun _ _ hne ↦ integral_rect_entries_eq_momentS6 hμ hne hjk]; ring
/-- Base Gaussian value `S_1 = 3` for `stdGaussianMatrix p q` (`0 < p, 0 < q`). -/
theorem momentS1_stdGaussianMatrix {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    momentS1 (stdGaussianMatrix p q) = 3 := by
  rw [momentS1, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simp_rw [show ∀ x : ℝ, x ^ 4 = x * x * x * x by intro x; ring]
  rw [integral_four_entries_stdGaussianMatrix]; norm_num
/-- Base Gaussian value `S_2 = 3` for `stdGaussianMatrix p q` (`1 < p, 0 < q`). -/
theorem momentS2_stdGaussianMatrix {p q : ℕ} (hp : 1 < p) (hq : 0 < q) :
    momentS2 (stdGaussianMatrix p q) = 3 := by
  rw [momentS2_eq_momentS1 (isBilatOrthInvariant_stdGaussianMatrix p q) hp hq,
    momentS1_stdGaussianMatrix (by omega) hq]
/-- Base Gaussian value `S_3 = 1` for `stdGaussianMatrix p q` (`1 < p, 0 < q`). -/
theorem momentS3_stdGaussianMatrix {p q : ℕ} (hp : 1 < p) (hq : 0 < q) :
    momentS3 (stdGaussianMatrix p q) = 1 := by
  rw [momentS3, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simp_rw [show ∀ x y : ℝ, x ^ 2 * y ^ 2 = x * x * y * y by intro x y; ring]
  rw [integral_four_entries_stdGaussianMatrix]; simp [Fin.ext_iff]
/-- Base Gaussian value `S_4 = 1` for `stdGaussianMatrix p q` (`0 < p, 1 < q`). -/
theorem momentS4_stdGaussianMatrix {p q : ℕ} (hp : 0 < p) (hq : 1 < q) :
    momentS4 (stdGaussianMatrix p q) = 1 := by
  rw [momentS4, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simp_rw [show ∀ x y : ℝ, x ^ 2 * y ^ 2 = x * x * y * y by intro x y; ring]
  rw [integral_four_entries_stdGaussianMatrix]; simp [Fin.ext_iff]
/-- Base Gaussian value `S_5 = 1` for `stdGaussianMatrix p q` (`1 < p, 1 < q`). -/
theorem momentS5_stdGaussianMatrix {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    momentS5 (stdGaussianMatrix p q) = 1 := by
  rw [momentS5, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simp_rw [show ∀ x y : ℝ, x ^ 2 * y ^ 2 = x * x * y * y by intro x y; ring]
  rw [integral_four_entries_stdGaussianMatrix]; simp [Fin.ext_iff]
/-- Base Gaussian value `S_6 = 0` for `stdGaussianMatrix p q` (`1 < p, 1 < q`). -/
theorem momentS6_stdGaussianMatrix {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    momentS6 (stdGaussianMatrix p q) = 0 := by
  rw [momentS6, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq),
    integral_four_entries_stdGaussianMatrix]; simp [Fin.ext_iff]
/-- Exact expected Schatten-4 functional of `stdGaussianMatrix p q`: `p q (p + q + 1)`. -/
theorem integral_schattenFourPow_stdGaussianMatrix (p q : ℕ) :
    ∫ G : Matrix (Fin p) (Fin q) ℝ, schattenFourPow G ∂(stdGaussianMatrix p q) =
      (p : ℝ) * q * (p + q + 1) := by
  rw [integral_schattenFourPow_eq_S (isBilatOrthInvariant_stdGaussianMatrix p q)
    fun i j ↦ memLp_entry_stdGaussianMatrix p q i j 4]
  rcases Nat.eq_zero_or_pos p with rfl | hp; · simp
  rcases Nat.eq_zero_or_pos q with rfl | hq; · simp
  rw [momentS1_stdGaussianMatrix hp hq]
  rcases Nat.eq_or_lt_of_le hp with rfl | hp1 <;> rcases Nat.eq_or_lt_of_le hq with rfl | hq1
  · norm_num
  · rw [momentS4_stdGaussianMatrix hp hq1]; ring
  · rw [momentS3_stdGaussianMatrix hp1 hq]; ring
  · rw [momentS3_stdGaussianMatrix hp1 hq, momentS4_stdGaussianMatrix hp hq1,
      momentS6_stdGaussianMatrix hp1 hq1]; ring
/-- Exact expected Schatten-4 functional of a scaled Gaussian matrix `s • G`. -/
theorem integral_schattenFourPow_scaledStdGaussianMatrix (p q : ℕ) (s : ℝ) :
    ∫ G : Matrix (Fin p) (Fin q) ℝ, schattenFourPow G ∂(scaledStdGaussianMatrix p q s) =
      s ^ 4 * (p : ℝ) * q * (p + q + 1) := by
  rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def,
    integral_map (continuous_const_smul s).measurable.aemeasurable
      continuous_schattenFourPow.aestronglyMeasurable]
  simp_rw [schattenFourPow_smul, integral_const_mul, integral_schattenFourPow_stdGaussianMatrix]
  ring
/-- Exact expected Schatten-4 functional of `singleNormalizedGaussianLaw p q d₁`. -/
theorem integral_schattenFourPow_singleNormalizedGaussianLaw (p q d₁ : ℕ) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, schattenFourPow A ∂(singleNormalizedGaussianLaw p q d₁) =
      (p : ℝ) * q * (p + q + 1) / (d₁ : ℝ) ^ 2 := by
  rw [singleNormalizedGaussianLaw_def, integral_schattenFourPow_scaledStdGaussianMatrix, inv_pow,
    show (Real.sqrt (d₁ : ℝ)) ^ 4 = ((Real.sqrt (d₁ : ℝ)) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (Nat.cast_nonneg d₁)]; ring
end BilateralInvariance

/-! ### 3. Proposition 1 (`prop:simple_prop`) and One-Step Recurrences -/
section OneStepRecurrences
private lemma four_mul_apply_expand {p d q : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin q) ℝ) (i₁ i₂ i₃ i₄ : Fin p) (j₁ j₂ j₃ j₄ : Fin q) :
    (B * G) i₁ j₁ * (B * G) i₂ j₂ * (B * G) i₃ j₃ * (B * G) i₄ j₄ =
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        (B i₁ k₁ * B i₂ k₂ * B i₃ k₃ * B i₄ k₄) * (G k₁ j₁ * G k₂ j₂ * G k₃ j₃ * G k₄ j₄) := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mul_assoc (_ * _), Finset.sum_mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Fourth-order entry product integrability for `B * G` with `B ∈ L^4` and Gaussian `G`. -/
theorem integrable_four_entries_mul_stdGaussianMatrix {p d q : ℕ}
    {μB : Measure (Matrix (Fin p) (Fin d) ℝ)}
    (hL4 : ∀ i k, MemLp (fun B : Matrix (Fin p) (Fin d) ℝ ↦ B i k) 4 μB)
    (i₁ i₂ i₃ i₄ : Fin p) (j₁ j₂ j₃ j₄ : Fin q) :
    Integrable (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i₁ j₁ * A i₂ j₂ * A i₃ j₃ * A i₄ j₄)
      ((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) := by
  rw [integrable_map_measure (by fun_prop : Continuous fun A : Matrix _ _ ℝ ↦
      A i₁ j₁ * A i₂ j₂ * A i₃ j₃ * A i₄ j₄).aestronglyMeasurable
    (continuous_fst.matrix_mul continuous_snd).measurable.aemeasurable]
  simp_rw [Function.comp_def, four_mul_apply_expand]
  exact integrable_finsetSum Finset.univ fun k₁ _ ↦ integrable_finsetSum Finset.univ fun k₂ _ ↦
    integrable_finsetSum Finset.univ fun k₃ _ ↦ integrable_finsetSum Finset.univ fun k₄ _ ↦
      (integrable_four_entries_of_memLp_four hL4 i₁ i₂ i₃ i₄ k₁ k₂ k₃ k₄).mul_prod
        (integrable_four_entries_of_memLp_four
          (fun a b ↦ memLp_entry_stdGaussianMatrix d q a b 4) k₁ k₂ k₃ k₄ j₁ j₂ j₃ j₄)
/-- Entry `L^4` integrability of `B * G` given entry `L^4` integrability of `B`. -/
theorem memLp_entry_mul_stdGaussianMatrix_four {p d q : ℕ}
    {μB : Measure (Matrix (Fin p) (Fin d) ℝ)}
    (hL4 : ∀ i k, MemLp (fun B : Matrix (Fin p) (Fin d) ℝ ↦ B i k) 4 μB) (i : Fin p) (j : Fin q) :
    MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i j) 4
      ((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) := by
  refine (integrable_norm_rpow_iff (by fun_prop : Continuous fun A : Matrix _ _ ℝ ↦
      A i j).aestronglyMeasurable (by norm_num) (by norm_num)).mp
    ((integrable_four_entries_mul_stdGaussianMatrix hL4 i i i i j j j j).congr (ae_of_all _ ?_))
  intro A; dsimp only; rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
private lemma integral_sum4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    (g : Fin d → Fin d → Fin d → Fin d → α → ℝ)
    (hint : ∀ k₁ k₂ k₃ k₄, Integrable (g k₁ k₂ k₃ k₄) μ) :
    ∫ x, ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, g k₁ k₂ k₃ k₄ x ∂μ =
      ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, ∫ x, g k₁ k₂ k₃ k₄ x ∂μ := by
  have h3 (k₁ k₂ k₃) := integral_finsetSum Finset.univ fun k₄ _ ↦ hint k₁ k₂ k₃ k₄
  have h2 (k₁ k₂) := integral_finsetSum Finset.univ fun k₃ _ ↦
    integrable_finsetSum Finset.univ fun k₄ _ ↦ hint k₁ k₂ k₃ k₄
  have h1 (k₁) := integral_finsetSum Finset.univ fun k₂ _ ↦ integrable_finsetSum Finset.univ
    fun k₃ _ ↦ integrable_finsetSum Finset.univ fun k₄ _ ↦ hint k₁ k₂ k₃ k₄
  rw [integral_finsetSum Finset.univ fun k₁ _ ↦ integrable_finsetSum Finset.univ fun k₂ _ ↦
    integrable_finsetSum Finset.univ fun k₃ _ ↦
      integrable_finsetSum Finset.univ fun k₄ _ ↦ hint k₁ k₂ k₃ k₄]; simp_rw [h1, h2, h3]
private lemma sum_ite_13_24 {d : ℕ} (f : Fin d → Fin d → Fin d → Fin d → ℝ)
    {p q : Prop} [Decidable p] [Decidable q] :
    ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, f k₁ k₂ k₃ k₄ * (if k₁ = k₃ ∧ p ∧ k₂ = k₄ ∧ q then 1 else 0) =
      if p ∧ q then ∑ k₁, ∑ k₂, f k₁ k₂ k₁ k₂ else 0 := by
  by_cases hpq : p ∧ q
  · simp only [hpq, ite_true, true_and, and_true, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hs (k₃ : Fin d) : ∑ k₄, (if k₁ = k₃ ∧ k₂ = k₄ then f k₁ k₂ k₃ k₄ else 0) =
        if k₁ = k₃ then f k₁ k₂ k₁ k₂ else 0 := by
      split_ifs with h; · subst h; simp [Finset.sum_ite_eq]
      · simp [h]
    simp_rw [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp [hpq, show ∀ k₁ k₂ k₃ k₄ : Fin d, ¬(k₁ = k₃ ∧ p ∧ k₂ = k₄ ∧ q) from fun _ _ _ _ h ↦
      hpq ⟨h.2.1, h.2.2.2⟩]
private lemma sum_ite_12_34 {d : ℕ} (f : Fin d → Fin d → Fin d → Fin d → ℝ)
    {p q : Prop} [Decidable p] [Decidable q] :
    ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, f k₁ k₂ k₃ k₄ * (if k₁ = k₂ ∧ p ∧ k₃ = k₄ ∧ q then 1 else 0) =
      if p ∧ q then ∑ k₁, ∑ k₃, f k₁ k₁ k₃ k₃ else 0 := by
  have hcomm (k₁ : Fin d) :
      (∑ k₂, ∑ k₃, ∑ k₄, f k₁ k₂ k₃ k₄ * (if k₁ = k₂ ∧ p ∧ k₃ = k₄ ∧ q then 1 else 0)) =
      ∑ k₃, ∑ k₂, ∑ k₄, f k₁ k₂ k₃ k₄ * (if k₁ = k₂ ∧ p ∧ k₃ = k₄ ∧ q then 1 else 0) :=
    Finset.sum_comm
  simp_rw [hcomm]; exact sum_ite_13_24 (fun k₁ k₃ k₂ k₄ ↦ f k₁ k₂ k₃ k₄)
private lemma sum_ite_14_23 {d : ℕ} (f : Fin d → Fin d → Fin d → Fin d → ℝ)
    {p q : Prop} [Decidable p] [Decidable q] :
    ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, f k₁ k₂ k₃ k₄ * (if k₁ = k₄ ∧ p ∧ k₂ = k₃ ∧ q then 1 else 0) =
      if p ∧ q then ∑ k₁, ∑ k₂, f k₁ k₂ k₂ k₁ else 0 := by
  have hcomm (k₁ k₂ : Fin d) :
      (∑ k₃, ∑ k₄, f k₁ k₂ k₃ k₄ * (if k₁ = k₄ ∧ p ∧ k₂ = k₃ ∧ q then 1 else 0)) =
      ∑ k₄, ∑ k₃, f k₁ k₂ k₃ k₄ * (if k₁ = k₄ ∧ p ∧ k₂ = k₃ ∧ q then 1 else 0) := Finset.sum_comm
  simp_rw [hcomm]; exact sum_ite_13_24 (fun k₁ k₂ k₄ k₃ ↦ f k₁ k₂ k₃ k₄)
/-- Master 4-point Wick expectation for `B * G` with `B` independent of `G ∼ stdGaussianMatrix`. -/
theorem integral_four_entries_mul_stdGaussianMatrix {p d q : ℕ}
    {μB : Measure (Matrix (Fin p) (Fin d) ℝ)} [IsProbabilityMeasure μB]
    (hL4 : ∀ i k, MemLp (fun B : Matrix (Fin p) (Fin d) ℝ ↦ B i k) 4 μB)
    (i₁ i₂ i₃ i₄ : Fin p) (j₁ j₂ j₃ j₄ : Fin q) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, A i₁ j₁ * A i₂ j₂ * A i₃ j₃ * A i₄ j₄
        ∂((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) =
      (if j₁ = j₂ ∧ j₃ = j₄ then
        ∑ k₁ : Fin d, ∑ k₃ : Fin d, ∫ B, B i₁ k₁ * B i₂ k₁ * B i₃ k₃ * B i₄ k₃ ∂μB else 0) +
      (if j₁ = j₃ ∧ j₂ = j₄ then
        ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∫ B, B i₁ k₁ * B i₂ k₂ * B i₃ k₁ * B i₄ k₂ ∂μB else 0) +
      (if j₁ = j₄ ∧ j₂ = j₃ then
        ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∫ B, B i₁ k₁ * B i₂ k₂ * B i₃ k₂ * B i₄ k₁ ∂μB else 0) := by
  have hexp : (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin d) (Fin q) ℝ ↦
      (x.1 * x.2) i₁ j₁ * (x.1 * x.2) i₂ j₂ * (x.1 * x.2) i₃ j₃ * (x.1 * x.2) i₄ j₄) = _ :=
    funext fun x ↦ four_mul_apply_expand x.1 x.2 i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄
  have hprod (k₁ k₂ k₃ k₄ : Fin d) := integral_prod_mul (μ := μB) (ν := stdGaussianMatrix d q)
    (fun B ↦ B i₁ k₁ * B i₂ k₂ * B i₃ k₃ * B i₄ k₄)
    (fun G ↦ G k₁ j₁ * G k₂ j₂ * G k₃ j₃ * G k₄ j₄)
  rw [integral_map (continuous_fst.matrix_mul continuous_snd).measurable.aemeasurable
    (by fun_prop : Continuous fun A : Matrix _ _ ℝ ↦
      A i₁ j₁ * A i₂ j₂ * A i₃ j₃ * A i₄ j₄).aestronglyMeasurable, hexp,
    integral_sum4 _ fun k₁ k₂ k₃ k₄ ↦
      (integrable_four_entries_of_memLp_four hL4 i₁ i₂ i₃ i₄ k₁ k₂ k₃ k₄).mul_prod
        (integrable_four_entries_of_memLp_four
          (fun a b ↦ memLp_entry_stdGaussianMatrix d q a b 4) k₁ k₂ k₃ k₄ j₁ j₂ j₃ j₄)]
  simp_rw [hprod, integral_four_entries_stdGaussianMatrix, mul_add, Finset.sum_add_distrib]
  rw [sum_ite_12_34, sum_ite_13_24, sum_ite_14_23]
private lemma entry_pow_four_mul_stdGaussianMatrix {p d q : ℕ}
    {μB : Measure (Matrix (Fin p) (Fin d) ℝ)} [IsProbabilityMeasure μB]
    (hL4 : ∀ i k, MemLp (fun B : Matrix (Fin p) (Fin d) ℝ ↦ B i k) 4 μB) (i : Fin p) (j : Fin q) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, A i j ^ 4
        ∂((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) =
      3 * ∑ k : Fin d, ∫ B, B i k ^ 4 ∂μB +
      3 * ∑ k₁ : Fin d, ∑ k₂ ∈ Finset.univ.erase k₁, ∫ B, B i k₁ ^ 2 * B i k₂ ^ 2 ∂μB := by
  simp_rw [show ∀ x : ℝ, x ^ 4 = x * x * x * x by intro x; ring]
  rw [integral_four_entries_mul_stdGaussianMatrix hL4 i i i i j j j j]
  simp only [and_self, ite_true]
  have hp1 (k₁ k₂ : Fin d) : (∫ B, B i k₁ * B i k₂ * B i k₁ * B i k₂ ∂μB) =
      ∫ B, B i k₁ * B i k₁ * B i k₂ * B i k₂ ∂μB := by congr 1; funext B; ring
  have hp2 (k₁ k₂ : Fin d) : (∫ B, B i k₁ * B i k₂ * B i k₂ * B i k₁ ∂μB) =
      ∫ B, B i k₁ * B i k₁ * B i k₂ * B i k₂ ∂μB := by congr 1; funext B; ring
  have hdiag (k₁ : Fin d) : ∑ k₂ : Fin d, ∫ B, B i k₁ * B i k₁ * B i k₂ * B i k₂ ∂μB =
      (∫ B, B i k₁ ^ 4 ∂μB) + ∑ k₂ ∈ Finset.univ.erase k₁, ∫ B, B i k₁ ^ 2 * B i k₂ ^ 2 ∂μB := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)]; congr 1
    · congr 1; funext B; ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; funext B; ring
  simp_rw [hp1, hp2, hdiag, Finset.sum_add_distrib]; ring_nf
/-- **Proposition 1 (`prop:simple_prop`, `lowerbound.tex:96–112`)**: when rows `1` and `0` of `B`
share the same entry fourth and pairwise squared moments, `E[(B G)_{10}^4] = E[(B G)_{00}^4]`. -/
theorem prop_simple_prop_mul_stdGaussianMatrix {p d q : ℕ} (hp : 1 < p) (hq : 0 < q)
    {μB : Measure (Matrix (Fin p) (Fin d) ℝ)} [IsProbabilityMeasure μB]
    (hL4 : ∀ i k, MemLp (fun B : Matrix (Fin p) (Fin d) ℝ ↦ B i k) 4 μB)
    (hrow4 : ∀ k : Fin d, ∫ B, B ⟨1, hp⟩ k ^ 4 ∂μB = ∫ B, B ⟨0, by omega⟩ k ^ 4 ∂μB)
    (hrow22 : ∀ k₁ k₂ : Fin d, k₁ ≠ k₂ → ∫ B, B ⟨1, hp⟩ k₁ ^ 2 * B ⟨1, hp⟩ k₂ ^ 2 ∂μB =
      ∫ B, B ⟨0, by omega⟩ k₁ ^ 2 * B ⟨0, by omega⟩ k₂ ^ 2 ∂μB) :
    ∫ A : Matrix (Fin p) (Fin q) ℝ, A ⟨1, hp⟩ ⟨0, hq⟩ ^ 4
        ∂((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) =
      ∫ A : Matrix (Fin p) (Fin q) ℝ, A ⟨0, by omega⟩ ⟨0, hq⟩ ^ 4
        ∂((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) := by
  rw [entry_pow_four_mul_stdGaussianMatrix hL4 ⟨1, hp⟩ ⟨0, hq⟩,
    entry_pow_four_mul_stdGaussianMatrix hL4 ⟨0, by omega⟩ ⟨0, hq⟩]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun k _ ↦ hrow4 k
  · congr 1; exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦
      hrow22 k₁ k₂ (Finset.ne_of_mem_erase hk₂).symm
private lemma sum_same_row_pairs {p d : ℕ} {μB : Measure (Matrix (Fin p) (Fin d) ℝ)}
    (hB : IsBilatOrthInvariant μB) (i : Fin p) :
    ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∫ B, B i k₁ * B i k₁ * B i k₂ * B i k₂ ∂μB =
      (d : ℝ) * momentS1 μB + (d : ℝ) * ((d : ℝ) - 1) * momentS4 μB :=
  sum_pairs_eq_diag_add_off _ (momentS1 μB) (momentS4 μB)
    (fun k ↦ by convert integral_entry_pow_four_eq_momentS1 hB i k using 2; funext B; ring)
    fun _ _ hne ↦ by
      convert integral_same_row_sq_mul_sq_eq_momentS4 hB i hne using 2; funext B; ring
private lemma sum_diff_row_sq_pairs {p d : ℕ} {μB : Measure (Matrix (Fin p) (Fin d) ℝ)}
    (hB : IsBilatOrthInvariant μB) {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) :
    ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∫ B, B i₁ k₁ * B i₁ k₁ * B i₂ k₂ * B i₂ k₂ ∂μB =
      (d : ℝ) * momentS3 μB + (d : ℝ) * ((d : ℝ) - 1) * momentS5 μB :=
  sum_pairs_eq_diag_add_off _ (momentS3 μB) (momentS5 μB)
    (fun k ↦ by convert integral_same_col_sq_mul_sq_eq_momentS3 hB hi k using 2; funext B; ring)
    fun _ _ hne ↦ by
      convert integral_diff_entry_sq_mul_sq_eq_momentS5 hB hi hne using 2; funext B; ring
private lemma sum_diff_row_rect_pairs {p d : ℕ} {μB : Measure (Matrix (Fin p) (Fin d) ℝ)}
    (hB : IsBilatOrthInvariant μB) {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) :
    ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∫ B, B i₁ k₁ * B i₁ k₂ * B i₂ k₁ * B i₂ k₂ ∂μB =
      (d : ℝ) * momentS3 μB + (d : ℝ) * ((d : ℝ) - 1) * momentS6 μB :=
  sum_pairs_eq_diag_add_off _ (momentS3 μB) (momentS6 μB)
    (fun k ↦ by convert integral_same_col_sq_mul_sq_eq_momentS3 hB hi k using 2; funext B; ring)
    fun _ _ hne ↦ integral_rect_entries_eq_momentS6 hB hi hne
/-- One-step recurrence for `S_1` (`lowerbound.tex:116`, `appendix.tex:4`). -/
theorem momentS1_mul_stdGaussianMatrix {p d q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {μB : Measure (Matrix (Fin p) (Fin d) ℝ)} [IsProbabilityMeasure μB]
    (hB : IsBilatOrthInvariant μB)
    (hL4 : ∀ i k, MemLp (fun B : Matrix (Fin p) (Fin d) ℝ ↦ B i k) 4 μB) :
    momentS1 ((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) =
      3 * (d : ℝ) * momentS1 μB + 3 * (d : ℝ) * ((d : ℝ) - 1) * momentS4 μB := by
  rw [momentS1, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simp_rw [show ∀ x : ℝ, x ^ 4 = x * x * x * x by intro x; ring]
  rw [integral_four_entries_mul_stdGaussianMatrix hL4
    ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hq⟩ ⟨0, hq⟩ ⟨0, hq⟩ ⟨0, hq⟩]; simp only [and_self, ite_true]
  have h12 (k₁ k₂ : Fin d) : (∫ B, B ⟨0, hp⟩ k₁ * B ⟨0, hp⟩ k₂ * B ⟨0, hp⟩ k₁ * B ⟨0, hp⟩ k₂ ∂μB) =
      ∫ B, B ⟨0, hp⟩ k₁ * B ⟨0, hp⟩ k₁ * B ⟨0, hp⟩ k₂ * B ⟨0, hp⟩ k₂ ∂μB := by
    congr 1; funext B; ring
  have h13 (k₁ k₂ : Fin d) : (∫ B, B ⟨0, hp⟩ k₁ * B ⟨0, hp⟩ k₂ * B ⟨0, hp⟩ k₂ * B ⟨0, hp⟩ k₁ ∂μB) =
      ∫ B, B ⟨0, hp⟩ k₁ * B ⟨0, hp⟩ k₁ * B ⟨0, hp⟩ k₂ * B ⟨0, hp⟩ k₂ ∂μB := by
    congr 1; funext B; ring
  simp_rw [h12, h13, sum_same_row_pairs hB ⟨0, hp⟩]; ring
/-- One-step recurrence for `S_3` (`lowerbound.tex:117`, `appendix.tex:6–9`). -/
theorem momentS3_mul_stdGaussianMatrix {p d q : ℕ} (hp : 1 < p) (hq : 0 < q)
    {μB : Measure (Matrix (Fin p) (Fin d) ℝ)} [IsProbabilityMeasure μB]
    (hB : IsBilatOrthInvariant μB)
    (hL4 : ∀ i k, MemLp (fun B : Matrix (Fin p) (Fin d) ℝ ↦ B i k) 4 μB) :
    momentS3 ((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) =
      3 * (d : ℝ) * momentS3 μB + (d : ℝ) * ((d : ℝ) - 1) * momentS5 μB +
      2 * (d : ℝ) * ((d : ℝ) - 1) * momentS6 μB := by
  rw [momentS3, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simp_rw [show ∀ x y : ℝ, x ^ 2 * y ^ 2 = x * x * y * y by intro x y; ring]
  rw [integral_four_entries_mul_stdGaussianMatrix hL4
    ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, hp⟩ ⟨1, hp⟩ ⟨0, hq⟩ ⟨0, hq⟩ ⟨0, hq⟩ ⟨0, hq⟩]
  simp only [and_self, ite_true]
  have h01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, hp⟩ := by simp [Fin.ext_iff]
  have h3 (k₁ k₂ : Fin d) :
      (∫ B, B ⟨0, by omega⟩ k₁ * B ⟨0, by omega⟩ k₂ * B ⟨1, hp⟩ k₂ * B ⟨1, hp⟩ k₁ ∂μB) =
      ∫ B, B ⟨0, by omega⟩ k₁ * B ⟨0, by omega⟩ k₂ * B ⟨1, hp⟩ k₁ * B ⟨1, hp⟩ k₂ ∂μB := by
    congr 1; funext B; ring
  simp_rw [h3]; rw [sum_diff_row_sq_pairs hB h01, sum_diff_row_rect_pairs hB h01]; ring
/-- One-step recurrence for `S_4` (`lowerbound.tex:118`, `appendix.tex:13–16`). -/
theorem momentS4_mul_stdGaussianMatrix {p d q : ℕ} (hp : 0 < p) (hq : 1 < q)
    {μB : Measure (Matrix (Fin p) (Fin d) ℝ)} [IsProbabilityMeasure μB]
    (hB : IsBilatOrthInvariant μB)
    (hL4 : ∀ i k, MemLp (fun B : Matrix (Fin p) (Fin d) ℝ ↦ B i k) 4 μB) :
    momentS4 ((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) =
      (d : ℝ) * momentS1 μB + (d : ℝ) * ((d : ℝ) - 1) * momentS4 μB := by
  rw [momentS4, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simp_rw [show ∀ x y : ℝ, x ^ 2 * y ^ 2 = x * x * y * y by intro x y; ring]
  rw [integral_four_entries_mul_stdGaussianMatrix hL4
    ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, hq⟩ ⟨1, hq⟩]
  have h01 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, hq⟩ := by simp [Fin.ext_iff]
  simp only [h01, and_self, ite_true, ite_false, add_zero]; exact sum_same_row_pairs hB ⟨0, hp⟩
/-- One-step recurrence for `S_5` (`lowerbound.tex:119`, `appendix.tex:20–23`). -/
theorem momentS5_mul_stdGaussianMatrix {p d q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {μB : Measure (Matrix (Fin p) (Fin d) ℝ)} [IsProbabilityMeasure μB]
    (hB : IsBilatOrthInvariant μB)
    (hL4 : ∀ i k, MemLp (fun B : Matrix (Fin p) (Fin d) ℝ ↦ B i k) 4 μB) :
    momentS5 ((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) =
      (d : ℝ) * momentS3 μB + (d : ℝ) * ((d : ℝ) - 1) * momentS5 μB := by
  rw [momentS5, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq)]
  simp_rw [show ∀ x y : ℝ, x ^ 2 * y ^ 2 = x * x * y * y by intro x y; ring]
  rw [integral_four_entries_mul_stdGaussianMatrix hL4
    ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, hp⟩ ⟨1, hp⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, hq⟩ ⟨1, hq⟩]
  have h01p : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, hp⟩ := by simp [Fin.ext_iff]
  have h01q : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, hq⟩ := by simp [Fin.ext_iff]
  simp only [h01q, and_self, ite_true, ite_false, add_zero]; exact sum_diff_row_sq_pairs hB h01p
/-- One-step recurrence for `S_6` (`lowerbound.tex:120`, `appendix.tex:27–30`). -/
theorem momentS6_mul_stdGaussianMatrix {p d q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {μB : Measure (Matrix (Fin p) (Fin d) ℝ)} [IsProbabilityMeasure μB]
    (hB : IsBilatOrthInvariant μB)
    (hL4 : ∀ i k, MemLp (fun B : Matrix (Fin p) (Fin d) ℝ ↦ B i k) 4 μB) :
    momentS6 ((μB.prod (stdGaussianMatrix d q)).map (fun x ↦ x.1 * x.2)) =
      (d : ℝ) * momentS3 μB + (d : ℝ) * ((d : ℝ) - 1) * momentS6 μB := by
  rw [momentS6, dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hq),
    integral_four_entries_mul_stdGaussianMatrix hL4
      ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, hp⟩ ⟨1, hp⟩ ⟨0, by omega⟩ ⟨1, hq⟩ ⟨0, by omega⟩ ⟨1, hq⟩]
  have h01p : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, hp⟩ := by simp [Fin.ext_iff]
  have h01q : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, hq⟩ := by simp [Fin.ext_iff]
  simp only [h01q, h01q.symm, and_self, ite_true, ite_false, zero_add, add_zero]
  exact sum_diff_row_rect_pairs hB h01p
end OneStepRecurrences

/-! ### 4. Closed-Form Moments for `chainPrefixProd` and `normalizedGaussianProductLaw` -/
section ChainClosedForm
/-- Base case `r = 1`: `gaussianProductS3 1 d = 1`. -/
@[simp] theorem gaussianProductS3_one (d : Fin 2 → ℕ) : gaussianProductS3 1 d = 1 := by
  simp [gaussianProductS3_def]
/-- Base case `r = 1`: `gaussianProductS6 1 d = 0`. -/
@[simp] theorem gaussianProductS6_one (d : Fin 2 → ℕ) : gaussianProductS6 1 d = 0 := by
  simp [gaussianProductS6_def]
/-- Recurrence for `gaussianProductS3` on adding one Gaussian factor. -/
theorem gaussianProductS3_add_two (m : ℕ) (d : Fin (m + 3) → ℕ) :
    gaussianProductS3 (m + 2) d = gaussianProductS3 (m + 1) (fun j ↦ d j.castSucc) *
      ((d (Fin.last (m + 1)).castSucc : ℝ) * ((d (Fin.last (m + 1)).castSucc : ℝ) + 2)) := by
  rw [gaussianProductS3_def, gaussianProductS3_def]
  exact Fin.prod_univ_castSucc fun i : Fin (m + 1) ↦
    (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) + 2)
/-- Recurrence for `gaussianProductS6` on adding one Gaussian factor. -/
theorem gaussianProductS6_add_two (m : ℕ) (d : Fin (m + 3) → ℕ) :
    gaussianProductS6 (m + 2) d = gaussianProductS6 (m + 1) (fun j ↦ d j.castSucc) *
      ((d (Fin.last (m + 1)).castSucc : ℝ) * ((d (Fin.last (m + 1)).castSucc : ℝ) - 1)) +
      gaussianProductS3 (m + 1) (fun j ↦ d j.castSucc) * (d (Fin.last (m + 1)).castSucc : ℝ) := by
  rw [gaussianProductS6_def, gaussianProductS6_def, gaussianProductS3_def]
  change (∑ j : Fin (m + 1), (∏ i : Fin (m + 1), if i < j then
      (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) + 2) else 1) *
    (d ⟨j.1 + 1, by omega⟩ : ℝ) * (∏ i : Fin (m + 1), if j < i then
      (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) - 1) else 1)) = _
  rw [Fin.sum_univ_castSucc, Finset.sum_mul]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.prod_univ_castSucc (f := fun i : Fin (m + 1) ↦ if i < j.castSucc then
          (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) + 2) else 1),
        Fin.prod_univ_castSucc (f := fun i : Fin (m + 1) ↦ if j.castSucc < i then
          (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) - 1) else 1)]
    simp only [not_lt.mpr (Fin.le_last j.castSucc), Fin.castSucc_lt_last j, ite_false, ite_true,
      mul_one, Fin.castSucc_lt_castSucc_iff]
    have hpL : (∏ i : Fin m, if i < j then (d ⟨i.castSucc.1 + 1, by omega⟩ : ℝ) *
          ((d ⟨i.castSucc.1 + 1, by omega⟩ : ℝ) + 2) else 1) =
        ∏ i : Fin m, if i < j then (d (⟨i.1 + 1, by omega⟩ : Fin (m + 2)).castSucc : ℝ) *
          ((d (⟨i.1 + 1, by omega⟩ : Fin (m + 2)).castSucc : ℝ) + 2) else 1 :=
      Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hpR : (∏ i : Fin m, if j < i then (d ⟨i.castSucc.1 + 1, by omega⟩ : ℝ) *
          ((d ⟨i.castSucc.1 + 1, by omega⟩ : ℝ) - 1) else 1) =
        ∏ i : Fin m, if j < i then (d (⟨i.1 + 1, by omega⟩ : Fin (m + 2)).castSucc : ℝ) *
          ((d (⟨i.1 + 1, by omega⟩ : Fin (m + 2)).castSucc : ℝ) - 1) else 1 :=
      Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [congrArg (fun idx ↦ (d idx : ℝ)) (Fin.ext rfl : (⟨j.castSucc.1 + 1, by omega⟩ : Fin _) =
        (⟨j.1 + 1, by omega⟩ : Fin (m + 2)).castSucc), congrArg (fun idx ↦ (d idx : ℝ))
      (Fin.ext (by simp) : (⟨↑(Fin.last m) + 1, by omega⟩ : Fin _) = (Fin.last (m + 1)).castSucc)]
    exact (show ∀ a₁ a₂ b c₁ c₂ d₀ : ℝ, a₁ = a₂ → c₁ = c₂ → a₁ * b * (c₁ * d₀) = (a₂ * b * c₂) * d₀
      by rintro _ _ _ _ _ _ rfl rfl; ring) _ _ _ _ _ _ hpL hpR
  · rw [Fin.prod_univ_castSucc (f := fun i : Fin (m + 1) ↦ if i < Fin.last m then
          (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) + 2) else 1),
        Fin.prod_univ_castSucc (f := fun i : Fin (m + 1) ↦ if Fin.last m < i then
          (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) - 1) else 1)]
    have hR : ∀ i : Fin (m + 1), ¬ Fin.last m < i := fun i ↦ not_lt.mpr (Fin.le_last i)
    simp only [Fin.castSucc_lt_last, hR, ite_false, ite_true, mul_one, Finset.prod_const_one]; rfl
/-- Splitting the last factor of `stdGaussianChainMeasure (r + 1) d` gives a product law. -/
theorem map_stdGaussianChainMeasure_splitLast (r : ℕ) (d : Fin (r + 2) → ℕ) :
    (stdGaussianChainMeasure (r + 1) d).map
        (fun G : gaussChainSpace (r + 1) d ↦ (fun i : Fin r ↦ G i.castSucc, G (Fin.last r))) =
      (stdGaussianChainMeasure r (fun j ↦ d j.castSucc)).prod
        (stdGaussianMatrix (d (Fin.last r).castSucc) (d (Fin.last (r + 1)))) := by
  let dPrev : Fin (r + 1) → ℕ := fun j ↦ d j.castSucc
  let f : gaussChainSpace (r + 1) d → gaussChainSpace r dPrev ×
      Matrix (Fin (d (Fin.last r).castSucc)) (Fin (d (Fin.last (r + 1)))) ℝ :=
    fun G ↦ (fun i ↦ G i.castSucc, G (Fin.last r))
  let g : gaussChainSpace r dPrev ×
      Matrix (Fin (d (Fin.last r).castSucc)) (Fin (d (Fin.last (r + 1)))) ℝ →
      gaussChainSpace (r + 1) d := fun p i ↦ Fin.lastCases p.2 p.1 i
  have hf : Measurable f := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
    (measurable_pi_apply (Fin.last r))
  have hg : Measurable g := measurable_pi_iff.mpr fun i ↦ Fin.lastCases
    (by simpa [g] using measurable_snd) (fun j ↦ by
      simp only [g, Fin.lastCases_castSucc]; exact (measurable_pi_apply j).comp measurable_fst) i
  have hpi : stdGaussianChainMeasure (r + 1) d = ((stdGaussianChainMeasure r dPrev).prod
      (stdGaussianMatrix (d (Fin.last r).castSucc) (d (Fin.last (r + 1))))).map g := by
    rw [stdGaussianChainMeasure_def]; refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hg (MeasurableSet.univ_pi hs), show g ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin r ↦ s i.castSucc) ×ˢ s (Fin.last r) from Set.ext fun ⟨_, _⟩ ↦
        ⟨fun h ↦ ⟨fun i ↦ by simpa [g] using h i.castSucc, by simpa [g] using h (Fin.last r)⟩,
          fun ⟨h1, h2⟩ i ↦ Fin.lastCases (by simpa [g] using h2)
            (fun k ↦ by simpa [g] using h1 k) i⟩,
      Measure.prod_prod, stdGaussianChainMeasure_def,
      Measure.pi_pi (fun i : Fin r ↦ stdGaussianMatrix (dPrev i.castSucc) (dPrev i.succ)) _]
    simpa [dPrev] using (Fin.prod_univ_castSucc fun i : Fin (r + 1) ↦
      (stdGaussianMatrix (d i.castSucc) (d i.succ)) (s i)).symm
  rw [hpi, Measure.map_map hf hg, show f ∘ g = id from funext fun ⟨_, _⟩ ↦ by simp [f, g],
    Measure.map_id]
/-- Law of a 1-factor `chainPrefixProd` equals `stdGaussianMatrix (d 0) (d 1)`. -/
theorem map_chainPrefixProd_one (d : Fin 2 → ℕ) :
    (stdGaussianChainMeasure 1 d).map (chainPrefixProd d) = stdGaussianMatrix (d 0) (d 1) := by
  have hs : Measurable (fun G : gaussChainSpace 1 d ↦
      (fun i : Fin 0 ↦ G i.castSucc, G (Fin.last 0))) :=
    (measurable_pi_iff.mpr fun i ↦ i.elim0).prodMk (measurable_pi_apply (Fin.last 0))
  rw [show chainPrefixProd d = Prod.snd ∘ (fun G : gaussChainSpace 1 d ↦
      (fun i : Fin 0 ↦ G i.castSucc, G (Fin.last 0))) from
      funext fun G ↦ by simp [chainPrefixProd_succ, chainPrefixProd_zero],
    ← Measure.map_map measurable_snd hs, map_stdGaussianChainMeasure_splitLast,
    Measure.map_snd_prod, measure_univ, one_smul]; rfl
/-- Recursive law of `(m + 2)`-factor `chainPrefixProd` as independent matrix multiplication. -/
theorem map_chainPrefixProd_succ (m : ℕ) (d : Fin (m + 3) → ℕ) :
    (stdGaussianChainMeasure (m + 2) d).map (chainPrefixProd d) =
      (((stdGaussianChainMeasure (m + 1) (fun j ↦ d j.castSucc)).map
          (chainPrefixProd (fun j ↦ d j.castSucc))).prod
        (stdGaussianMatrix (d (Fin.last (m + 1)).castSucc) (d (Fin.last (m + 2))))).map
        (fun x ↦ x.1 * x.2) := by
  have hsplit : Measurable (fun G : gaussChainSpace (m + 2) d ↦
      (fun i : Fin (m + 1) ↦ G i.castSucc, G (Fin.last (m + 1)))) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last (m + 1)))
  have hmul : Measurable (fun x :
      Matrix (Fin (d (Fin.castSucc 0))) (Fin (d (Fin.last (m + 1)).castSucc)) ℝ ×
      Matrix (Fin (d (Fin.last (m + 1)).castSucc)) (Fin (d (Fin.last (m + 2)))) ℝ ↦ x.1 * x.2) :=
    (continuous_fst.matrix_mul continuous_snd).measurable
  have hcomp : (stdGaussianChainMeasure (m + 2) d).map (chainPrefixProd d) =
      ((stdGaussianChainMeasure (m + 2) d).map (fun G : gaussChainSpace (m + 2) d ↦
        (fun i : Fin (m + 1) ↦ G i.castSucc, G (Fin.last (m + 1))))).map
        ((fun x : Matrix (Fin (d (Fin.castSucc 0))) (Fin (d (Fin.last (m + 1)).castSucc)) ℝ ×
          Matrix (Fin (d (Fin.last (m + 1)).castSucc)) (Fin (d (Fin.last (m + 2)))) ℝ ↦
          x.1 * x.2) ∘ Prod.map (chainPrefixProd (fun j ↦ d j.castSucc)) id) := by
    rw [Measure.map_map (hmul.comp ((measurable_chainPrefixProd _).prodMap measurable_id)) hsplit]
    rfl
  rw [hcomp, map_stdGaussianChainMeasure_splitLast,
    ← Measure.map_map hmul ((measurable_chainPrefixProd _).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_chainPrefixProd _) measurable_id, Measure.map_id]
private lemma memLp_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Every matrix entry of `chainPrefixProd d` lies in `L^r` for all finite `r : ℝ≥0`. -/
theorem memLp_entry_chainPrefixProd : ∀ {m : ℕ} (d : Fin (m + 1) → ℕ)
    (i : Fin (d 0)) (j : Fin (d (Fin.last m))) (r : ℝ≥0),
    MemLp (fun G : gaussChainSpace m d ↦ (chainPrefixProd d G) i j) r (stdGaussianChainMeasure m d)
  | 0, _, _, _, _ => by simp only [chainPrefixProd_zero]; exact memLp_const _
  | m + 1, d, i, j, r => by
    let dPrev : Fin (m + 1) → ℕ := fun k ↦ d k.castSucc
    have hmp : MeasurePreserving (fun G : gaussChainSpace (m + 1) d ↦
        (fun k : Fin m ↦ G k.castSucc, G (Fin.last m))) (stdGaussianChainMeasure (m + 1) d)
        ((stdGaussianChainMeasure m dPrev).prod
          (stdGaussianMatrix (d (Fin.last m).castSucc) (d (Fin.last (m + 1))))) :=
      ⟨(measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.castSucc).prodMk
        (measurable_pi_apply (Fin.last m)), map_stdGaussianChainMeasure_splitLast m d⟩
    let s : ℝ≥0 := max r 1
    have hspos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
    have _ : ENNReal.HolderTriple ((2 * s : ℝ≥0) : ℝ≥0∞) ((2 * s : ℝ≥0) : ℝ≥0∞) (s : ℝ≥0∞) := by
      rw [ENNReal.holderTriple_coe_iff hspos.ne', NNReal.holderTriple_iff]
      exact ⟨by field_simp; ring, by positivity, by positivity⟩
    have hsum : MemLp (fun G : gaussChainSpace (m + 1) d ↦
        ∑ k : Fin (d (Fin.last m).castSucc),
          chainPrefixProd dPrev (fun a ↦ G a.castSucc) i k * G (Fin.last m) k j) s
        (stdGaussianChainMeasure (m + 1) d) :=
      memLp_finset_sum' Finset.univ fun k _ ↦
        ((memLp_entry_chainPrefixProd dPrev i k (2 * s)).comp_measurePreserving
          (measurePreserving_fst.comp hmp)).fun_mul
          ((memLp_entry_stdGaussianMatrix _ _ k j (2 * s)).comp_measurePreserving
            (measurePreserving_snd.comp hmp))
    refine (hsum.mono_exponent (by exact_mod_cast le_max_left r 1)).ae_eq (ae_of_all _ fun G ↦ ?_)
    dsimp only [dPrev]; rw [chainPrefixProd_succ]; rfl
/-- Every entry of `(stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)` lies in `L^4`. -/
theorem memLp_entry_map_chainPrefixProd_four (m : ℕ) (d : Fin (m + 2) → ℕ)
    (i : Fin (d 0)) (j : Fin (d (Fin.last (m + 1)))) :
    MemLp (fun A : Matrix (Fin (d 0)) (Fin (d (Fin.last (m + 1)))) ℝ ↦ A i j) 4
      ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) :=
  (memLp_map_measure_iff
    (by fun_prop : Continuous fun A : Matrix _ _ ℝ ↦ A i j).aestronglyMeasurable
    (measurable_chainPrefixProd d).aemeasurable).mpr (memLp_entry_chainPrefixProd d i j 4)
/-- `chainPrefixProd` on `m + 1` Gaussian matrices is bilaterally orthogonally invariant. -/
theorem isBilatOrthInvariant_chainPrefixProd : ∀ (m : ℕ) (d : Fin (m + 2) → ℕ),
    IsBilatOrthInvariant ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d))
  | 0, _ => by rw [map_chainPrefixProd_one]; exact isBilatOrthInvariant_stdGaussianMatrix _ _
  | m + 1, d => by
    rw [map_chainPrefixProd_succ]
    exact isBilatOrthInvariant_mul
      (isBilatOrthInvariant_chainPrefixProd m (fun j ↦ d j.castSucc)).1
      (isBilatOrthInvariant_stdGaussianMatrix _ _).2
private lemma moments_chainPrefixProd_ind : ∀ (m : ℕ) (d : Fin (m + 2) → ℕ),
    (0 < d 0 → 0 < d (Fin.last (m + 1)) →
      momentS1 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) =
        3 * gaussianProductS3 (m + 1) d) ∧
    (1 < d 0 → 0 < d (Fin.last (m + 1)) →
      momentS3 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) =
        gaussianProductS3 (m + 1) d) ∧
    (0 < d 0 → 1 < d (Fin.last (m + 1)) →
      momentS4 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) =
        gaussianProductS3 (m + 1) d) ∧
    (1 < d 0 → 1 < d (Fin.last (m + 1)) →
      momentS3 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) =
        2 * momentS6 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) +
        momentS5 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d))) ∧
    (1 < d 0 → 1 < d (Fin.last (m + 1)) →
      momentS6 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) =
        gaussianProductS6 (m + 1) d)
  | 0, d => by
    rw [map_chainPrefixProd_one, gaussianProductS3_one, gaussianProductS6_one]
    refine ⟨fun hp hq ↦ by rw [@momentS1_stdGaussianMatrix (d 0) (d 1) hp hq]; ring,
      momentS3_stdGaussianMatrix, momentS4_stdGaussianMatrix, fun hp hq ↦ by
        rw [@momentS3_stdGaussianMatrix (d 0) (d 1) hp (Nat.zero_lt_of_lt hq),
          @momentS6_stdGaussianMatrix (d 0) (d 1) hp hq,
          @momentS5_stdGaussianMatrix (d 0) (d 1) hp hq]; ring, momentS6_stdGaussianMatrix⟩
  | m + 1, d => by
    let dPrev : Fin (m + 2) → ℕ := fun j ↦ d j.castSucc
    let μ := (stdGaussianChainMeasure (m + 1) dPrev).map (chainPrefixProd dPrev)
    have hprob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_chainPrefixProd _).aemeasurable).mpr
        inferInstance
    have hB := isBilatOrthInvariant_chainPrefixProd m dPrev
    have hL4 := memLp_entry_map_chainPrefixProd_four m dPrev
    obtain ⟨ih1, ih3, ih4, ih356, ih6⟩ := moments_chainPrefixProd_ind m dPrev
    let d' : ℕ := d (Fin.last (m + 1)).castSucc
    let μNext := (μ.prod (stdGaussianMatrix d' (d (Fin.last (m + 2))))).map (fun x ↦ x.1 * x.2)
    have hmap : (stdGaussianChainMeasure (m + 2) d).map (chainPrefixProd d) = μNext :=
      map_chainPrefixProd_succ m d
    simp only [hmap, gaussianProductS3_add_two, gaussianProductS6_add_two]
    have h14 (hp : 0 < d 0) : (d' : ℝ) * momentS1 μ + (d' : ℝ) * ((d' : ℝ) - 1) * momentS4 μ =
        gaussianProductS3 (m + 1) dPrev * ((d' : ℝ) * ((d' : ℝ) + 2)) := by
      rcases lt_trichotomy d' 1 with h0 | h1 | h2
      · rw [show (d' : ℝ) = 0 by exact_mod_cast Nat.lt_one_iff.mp h0]; ring
      · rw [show (d' : ℝ) = 1 by exact_mod_cast h1,
          ih1 hp (by change 0 < d'; rw [h1]; decide)]; ring
      · rw [ih1 hp (Nat.zero_lt_of_lt h2), ih4 hp h2]; ring
    have h356' (hp : 1 < d 0) : 3 * (d' : ℝ) * momentS3 μ + (d' : ℝ) * ((d' : ℝ) - 1) * momentS5 μ +
        2 * (d' : ℝ) * ((d' : ℝ) - 1) * momentS6 μ =
        gaussianProductS3 (m + 1) dPrev * ((d' : ℝ) * ((d' : ℝ) + 2)) := by
      rcases lt_trichotomy d' 1 with h0 | h1 | h2
      · rw [show (d' : ℝ) = 0 by exact_mod_cast Nat.lt_one_iff.mp h0]; ring
      · rw [show (d' : ℝ) = 1 by exact_mod_cast h1,
          ih3 hp (by change 0 < d'; rw [h1]; decide)]; ring
      · linear_combination (-(d' : ℝ) * ((d' : ℝ) - 1)) * ih356 hp h2 +
          ((d' : ℝ) * ((d' : ℝ) + 2)) * ih3 hp (Nat.zero_lt_of_lt h2)
    have h36 (hp : 1 < d 0) : (d' : ℝ) * momentS3 μ + (d' : ℝ) * ((d' : ℝ) - 1) * momentS6 μ =
        gaussianProductS6 (m + 1) dPrev * ((d' : ℝ) * ((d' : ℝ) - 1)) +
        gaussianProductS3 (m + 1) dPrev * (d' : ℝ) := by
      rcases lt_trichotomy d' 1 with h0 | h1 | h2
      · rw [show (d' : ℝ) = 0 by exact_mod_cast Nat.lt_one_iff.mp h0]; ring
      · rw [show (d' : ℝ) = 1 by exact_mod_cast h1,
          ih3 hp (by change 0 < d'; rw [h1]; decide)]; ring
      · rw [ih3 hp (Nat.zero_lt_of_lt h2), ih6 hp h2]; ring
    have h65_step (hp : 1 < d 0) (hq : 1 < d (Fin.last (m + 2))) :
        @momentS3 (d (Fin.castSucc 0)) (d (Fin.last (m + 2))) μNext =
          2 * @momentS6 (d (Fin.castSucc 0)) (d (Fin.last (m + 2))) μNext +
          @momentS5 (d (Fin.castSucc 0)) (d (Fin.last (m + 2))) μNext := by
      have r3 := @momentS3_mul_stdGaussianMatrix (d (Fin.castSucc 0)) d' (d (Fin.last (m + 2)))
        hp (Nat.zero_lt_of_lt hq) _ hprob hB hL4
      have r6 := @momentS6_mul_stdGaussianMatrix (d (Fin.castSucc 0)) d' (d (Fin.last (m + 2)))
        hp hq _ hprob hB hL4
      have r5 := @momentS5_mul_stdGaussianMatrix (d (Fin.castSucc 0)) d' (d (Fin.last (m + 2)))
        hp hq _ hprob hB hL4
      dsimp only [μNext, dPrev] at *; rw [r3, r6, r5]; ring
    refine ⟨fun hp hq ↦ (@momentS1_mul_stdGaussianMatrix (d (Fin.castSucc 0)) d' _ hp hq _ hprob
        hB hL4).trans (by linear_combination 3 * h14 hp),
      fun hp hq ↦ (@momentS3_mul_stdGaussianMatrix (d (Fin.castSucc 0)) d' _ hp hq _ hprob
        hB hL4).trans (h356' hp),
      fun hp hq ↦ (@momentS4_mul_stdGaussianMatrix (d (Fin.castSucc 0)) d' _ hp hq _ hprob
        hB hL4).trans (h14 hp), h65_step,
      fun hp hq ↦ (@momentS6_mul_stdGaussianMatrix (d (Fin.castSucc 0)) d' _ hp hq _ hprob
        hB hL4).trans (h36 hp)⟩
/-- Closed-form `S_1` of `chainPrefixProd` on `m + 1` Gaussian factors. -/
theorem momentS1_chainPrefixProd {m : ℕ} (d : Fin (m + 2) → ℕ)
    (hp : 0 < d 0) (hq : 0 < d (Fin.last (m + 1))) :
    momentS1 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) =
      3 * gaussianProductS3 (m + 1) d := (moments_chainPrefixProd_ind m d).1 hp hq
/-- Closed-form `S_3` of `chainPrefixProd` on `m + 1` Gaussian factors. -/
theorem momentS3_chainPrefixProd {m : ℕ} (d : Fin (m + 2) → ℕ)
    (hp : 1 < d 0) (hq : 0 < d (Fin.last (m + 1))) :
    momentS3 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) =
      gaussianProductS3 (m + 1) d := (moments_chainPrefixProd_ind m d).2.1 hp hq
/-- Closed-form `S_4` of `chainPrefixProd` on `m + 1` Gaussian factors. -/
theorem momentS4_chainPrefixProd {m : ℕ} (d : Fin (m + 2) → ℕ)
    (hp : 0 < d 0) (hq : 1 < d (Fin.last (m + 1))) :
    momentS4 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) =
      gaussianProductS3 (m + 1) d := (moments_chainPrefixProd_ind m d).2.2.1 hp hq
/-- Closed-form `S_6` of `chainPrefixProd` on `m + 1` Gaussian factors. -/
theorem momentS6_chainPrefixProd {m : ℕ} (d : Fin (m + 2) → ℕ)
    (hp : 1 < d 0) (hq : 1 < d (Fin.last (m + 1))) :
    momentS6 ((stdGaussianChainMeasure (m + 1) d).map (chainPrefixProd d)) =
      gaussianProductS6 (m + 1) d := (moments_chainPrefixProd_ind m d).2.2.2.2 hp hq
/-- Exact expected Schatten-4 functional of the unnormalized Gaussian product `chainPrefixProd`. -/
theorem integral_schattenFourPow_chainPrefixProd (m : ℕ) (d : Fin (m + 2) → ℕ) :
    ∫ G : gaussChainSpace (m + 1) d, schattenFourPow (chainPrefixProd d G)
        ∂(stdGaussianChainMeasure (m + 1) d) =
      (d 0 : ℝ) * (d (Fin.last (m + 1)) : ℝ) *
          ((d 0 : ℝ) + (d (Fin.last (m + 1)) : ℝ) + 1) * gaussianProductS3 (m + 1) d +
        (d 0 : ℝ) * (d (Fin.last (m + 1)) : ℝ) *
          ((d 0 : ℝ) - 1) * ((d (Fin.last (m + 1)) : ℝ) - 1) * gaussianProductS6 (m + 1) d := by
  rw [← integral_map (measurable_chainPrefixProd d).aemeasurable
      continuous_schattenFourPow.aestronglyMeasurable,
    integral_schattenFourPow_eq_S (isBilatOrthInvariant_chainPrefixProd m d)
      (memLp_entry_map_chainPrefixProd_four m d)]
  rcases Nat.eq_zero_or_pos (d 0) with hp0 | hp; · simp [hp0]
  rcases Nat.eq_zero_or_pos (d (Fin.last (m + 1))) with hq0 | hq; · simp [hq0]
  rw [momentS1_chainPrefixProd d hp hq]
  rcases Nat.eq_or_lt_of_le hp with hp1 | hp1 <;> rcases Nat.eq_or_lt_of_le hq with hq1 | hq1
  · rw [show (d 0 : ℝ) = 1 by exact_mod_cast hp1.symm,
      show (d (Fin.last (m + 1)) : ℝ) = 1 by exact_mod_cast hq1.symm]; norm_num
  · rw [momentS4_chainPrefixProd d hp hq1,
      show (d 0 : ℝ) = 1 by exact_mod_cast hp1.symm]; ring
  · rw [momentS3_chainPrefixProd d hp1 hq,
      show (d (Fin.last (m + 1)) : ℝ) = 1 by exact_mod_cast hq1.symm]; ring
  · rw [momentS3_chainPrefixProd d hp1 hq, momentS4_chainPrefixProd d hp hq1,
      momentS6_chainPrefixProd d hp1 hq1]; ring
private lemma normalizedPrefixProd_eq_smul : ∀ {r : ℕ} (d : Fin (r + 1) → ℕ)
    (G : gaussChainSpace r d), normalizedPrefixProd d G =
      (∏ i : Fin r, (Real.sqrt (d i.succ : ℝ))⁻¹) • chainPrefixProd d G
  | 0, _, _ => by simp [normalizedPrefixProd_zero, chainPrefixProd_zero]
  | r + 1, d, G => by
    rw [normalizedPrefixProd_succ, chainPrefixProd_succ, normalizedPrefixProd_eq_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_castSucc]; rfl
/-- `normalizedGaussianProduct` factors as a deterministic scalar times `chainPrefixProd`. -/
theorem normalizedGaussianProduct_eq_smul_chainPrefixProd {k : ℕ} (d : Fin (k + 3) → ℕ)
    (G : gaussChainSpace (k + 2) d) :
    normalizedGaussianProduct d G = ((Real.sqrt (d 1 : ℝ))⁻¹ *
      ∏ i : Fin (k + 1), (Real.sqrt (d ⟨i.1 + 1, by omega⟩ : ℝ))⁻¹) • chainPrefixProd d G := by
  rw [normalizedGaussianProduct_def, normalizedPrefixProd_eq_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← chainPrefixProd_succ]; congr 1
  rw [show (∏ x : Fin (k + 1), (Real.sqrt (d x.succ.castSucc : ℝ))⁻¹) =
    ∏ x : Fin (k + 1), (Real.sqrt (d ⟨x.1 + 1, by omega⟩ : ℝ))⁻¹ from
    Finset.prod_congr rfl fun _ _ ↦ by congr 3, mul_comm]
/-- Every entry of `normalizedGaussianProductLaw d` lies in `L^r` for all finite `r : ℝ≥0`. -/
theorem memLp_entry_normalizedGaussianProductLaw {k : ℕ} (d : Fin (k + 3) → ℕ)
    (i : Fin (d 0)) (j : Fin (d (Fin.last (k + 2)))) (r : ℝ≥0) :
    MemLp (fun A : Matrix (Fin (d 0)) (Fin (d (Fin.last (k + 2)))) ℝ ↦ A i j) r
      (normalizedGaussianProductLaw d) := by
  rw [normalizedGaussianProductLaw_def, memLp_map_measure_iff
    (by fun_prop : Continuous fun A : Matrix _ _ ℝ ↦ A i j).aestronglyMeasurable
    (measurable_normalizedGaussianProduct d).aemeasurable]
  simp_rw [Function.comp_def, normalizedGaussianProduct_eq_smul_chainPrefixProd, Matrix.smul_apply,
    smul_eq_mul]; exact (memLp_entry_chainPrefixProd d i j r).const_mul _
/-- **Exact expected Schatten-4 functional of `A_r` (`lowerbound.tex:137`)**:
`E[h(A_r)] = (p q (p + q + 1) S_3 + p q (p - 1)(q - 1) S_6) / (d_1^2 ∏ d_i^2)`. -/
theorem integral_schattenFourPow_normalizedGaussianProduct {k : ℕ} (d : Fin (k + 3) → ℕ) :
    ∫ A : Matrix (Fin (d 0)) (Fin (d (Fin.last (k + 2)))) ℝ,
        schattenFourPow A ∂(normalizedGaussianProductLaw d) =
      ((d 0 : ℝ) * (d (Fin.last (k + 2)) : ℝ) *
          ((d 0 : ℝ) + (d (Fin.last (k + 2)) : ℝ) + 1) * gaussianProductS3 (k + 2) d +
        (d 0 : ℝ) * (d (Fin.last (k + 2)) : ℝ) *
          ((d 0 : ℝ) - 1) * ((d (Fin.last (k + 2)) : ℝ) - 1) * gaussianProductS6 (k + 2) d) /
      ((d 1 : ℝ) ^ 2 * ∏ i : Fin (k + 1), (d ⟨i.1 + 1, by omega⟩ : ℝ) ^ 2) := by
  rw [normalizedGaussianProductLaw_def, integral_map
    (measurable_normalizedGaussianProduct d).aemeasurable
    continuous_schattenFourPow.aestronglyMeasurable]
  simp_rw [normalizedGaussianProduct_eq_smul_chainPrefixProd, schattenFourPow_smul,
    integral_const_mul, integral_schattenFourPow_chainPrefixProd]
  have hsq (n : ℕ) : ((Real.sqrt (n : ℝ))⁻¹) ^ 4 = ((n : ℝ) ^ 2)⁻¹ := by
    rw [inv_pow, show (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [mul_pow, inv_pow, ← Finset.prod_pow]; simp_rw [← inv_pow, hsq]
  rw [div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib]; ring
end ChainClosedForm

/-! ### 5. Repaired Lemma 1 and Denominator Erratum Witness -/
section Lemma1AndErratum
/-- **Erratum witness for `lowerbound.tex:20` (`d_r^2` vs `d_1^2`)**:
for `d = ![2, 4, 2]`, `E[h(A_2)] = 31 / 16 < 5 = p q (p + q + 1) / d_2^2`. -/
theorem erratum_lemma1_dr_sq_counterexample :
    let d : Fin 3 → ℕ := ![2, 4, 2]
    (∫ A, schattenFourPow A ∂(normalizedGaussianProductLaw d)) = 31 / 16 ∧
      (∫ A, schattenFourPow A ∂(normalizedGaussianProductLaw d)) <
        (d 0 : ℝ) * (d 2 : ℝ) * ((d 0 : ℝ) + (d 2 : ℝ) + 1) / (d 2 : ℝ) ^ 2 := by
  intro d; rw [integral_schattenFourPow_normalizedGaussianProduct (k := 0) d,
    show gaussianProductS3 2 d = 24 by simp [gaussianProductS3_def, d]; norm_num,
    show gaussianProductS6 2 d = 4 by simp [gaussianProductS6_def, d]]
  simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.last]; norm_num
private lemma normalizedS3_eq {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hd : ∀ i : Fin (k + 1), 1 ≤ d ⟨i.1 + 1, by omega⟩) :
    gaussianProductS3 (k + 2) d / ∏ i : Fin (k + 1), (d ⟨i.1 + 1, by omega⟩ : ℝ) ^ 2 =
      ∏ i : Fin (k + 1), (1 + 2 / (d ⟨i.1 + 1, by omega⟩ : ℝ)) := by
  rw [gaussianProductS3_def]
  change (∏ i : Fin (k + 1), (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) + 2)) /
    (∏ i : Fin (k + 1), (d ⟨i.1 + 1, by omega⟩ : ℝ) ^ 2) = _
  rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : (0 : ℝ) < d ⟨i.1 + 1, by omega⟩ := Nat.cast_pos.mpr (hd i); field_simp
private lemma prod_split_trichotomy {n : ℕ} (f : Fin n → ℝ) (j : Fin n) :
    ∏ i : Fin n, f i =
      (∏ i, if i < j then f i else 1) * f j * (∏ i, if j < i then f i else 1) := by
  calc ∏ i : Fin n, f i = ∏ i : Fin n, (if i < j then f i else 1) *
        (if i = j then f i else 1) * (if j < i then f i else 1) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h, ne_of_lt h, not_lt.mpr (le_of_lt h)]
        · simp
        · simp [h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
    _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
private lemma prod_ite_div_sq {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (a b : Fin n → ℝ) :
    (∏ i, if P i then a i else 1) / (∏ i, if P i then b i ^ 2 else 1) =
      ∏ i, if P i then a i / b i ^ 2 else 1 := by
  rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
private lemma normalizedS6_eq {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hd : ∀ i : Fin (k + 1), 1 ≤ d ⟨i.1 + 1, by omega⟩) :
    gaussianProductS6 (k + 2) d / ∏ i : Fin (k + 1), (d ⟨i.1 + 1, by omega⟩ : ℝ) ^ 2 =
      ∑ j : Fin (k + 1), (1 / (d ⟨j.1 + 1, by omega⟩ : ℝ)) *
        (∏ i, if i < j then 1 + 2 / (d ⟨i.1 + 1, by omega⟩ : ℝ) else 1) *
        (∏ i, if j < i then 1 - 1 / (d ⟨i.1 + 1, by omega⟩ : ℝ) else 1) := by
  rw [gaussianProductS6_def, Finset.sum_div]
  change (∑ j : Fin (k + 1), ((∏ i : Fin (k + 1), if i < j then
        (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) + 2) else 1) *
      (d ⟨j.1 + 1, by omega⟩ : ℝ) * (∏ i : Fin (k + 1), if j < i then
        (d ⟨i.1 + 1, by omega⟩ : ℝ) * ((d ⟨i.1 + 1, by omega⟩ : ℝ) - 1) else 1)) /
    ∏ i : Fin (k + 1), (d ⟨i.1 + 1, by omega⟩ : ℝ) ^ 2) = _
  have hdne : ∀ i : Fin (k + 1), (d ⟨i.1 + 1, by omega⟩ : ℝ) ≠ 0 := fun i ↦ by
    exact_mod_cast (Nat.pos_of_ne_zero fun h ↦ by have := hd i; omega).ne'
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prod_split_trichotomy (fun i : Fin (k + 1) ↦ (d ⟨i.1 + 1, by omega⟩ : ℝ) ^ 2) j,
    show ∀ x y z u v w : ℝ, (x * y * z) / (u * v * w) = (y / v) * (x / u) * (z / w) by intros; ring,
    prod_ite_div_sq, prod_ite_div_sq,
    show (d ⟨j.1 + 1, by omega⟩ : ℝ) / (d ⟨j.1 + 1, by omega⟩ : ℝ) ^ 2 =
      1 / (d ⟨j.1 + 1, by omega⟩ : ℝ) by have := hdne j; field_simp]; congr 1
  · congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs; · have := hdne i; field_simp
    · rfl
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs; · have := hdne i; field_simp
    · rfl
private lemma mean_diff_formula {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hd : ∀ i : Fin (k + 1), 1 ≤ d ⟨i.1 + 1, by omega⟩) :
    (∫ A, schattenFourPow A ∂(normalizedGaussianProductLaw d)) -
      (∫ A, schattenFourPow A
        ∂(singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1))) =
      ((d 0 : ℝ) * (d (Fin.last (k + 2)) : ℝ) *
          ((d 0 : ℝ) + (d (Fin.last (k + 2)) : ℝ) + 1) / (d 1 : ℝ) ^ 2) *
        ((∏ i : Fin (k + 1), (1 + 2 / (d ⟨i.1 + 1, by omega⟩ : ℝ))) - 1) +
      ((d 0 : ℝ) * (d (Fin.last (k + 2)) : ℝ) *
          ((d 0 : ℝ) - 1) * ((d (Fin.last (k + 2)) : ℝ) - 1) / (d 1 : ℝ) ^ 2) *
        ∑ j : Fin (k + 1), (1 / (d ⟨j.1 + 1, by omega⟩ : ℝ)) *
          (∏ i, if i < j then 1 + 2 / (d ⟨i.1 + 1, by omega⟩ : ℝ) else 1) *
          (∏ i, if j < i then 1 - 1 / (d ⟨i.1 + 1, by omega⟩ : ℝ) else 1) := by
  rw [integral_schattenFourPow_normalizedGaussianProduct,
    integral_schattenFourPow_singleNormalizedGaussianLaw, ← normalizedS3_eq d hd,
    ← normalizedS6_eq d hd]; ring
private lemma one_le_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (1 ≤ ·) (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl hf
private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self _ _))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self _ _)).trans (h1 a (Finset.mem_insert_self _ _)))
/-- **Quantitative lower bound for repaired Lemma 1 (`lowerbound.tex:20`)**: when `2 ≤ p, 2 ≤ q`
and `2 ≤ d_i`, `E[h(A_r)] - E[h(A_1)] ≥ (p q (p - 1)(q - 1) / d_1^2) * 2^{-k} ∑ (1 / d_j)`. -/
theorem integral_schattenFourPow_normalizedGaussianProduct_sub_single_ge {k : ℕ}
    (d : Fin (k + 3) → ℕ) (hp : 2 ≤ d 0) (hq : 2 ≤ d (Fin.last (k + 2)))
    (hd : ∀ i : Fin (k + 1), 2 ≤ d ⟨i.1 + 1, by omega⟩) :
    ((d 0 : ℝ) * (d (Fin.last (k + 2)) : ℝ) * ((d 0 : ℝ) - 1) *
        ((d (Fin.last (k + 2)) : ℝ) - 1) / (d 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-(k : ℤ)) *
        ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩ ≤
      (∫ A, schattenFourPow A ∂(normalizedGaussianProductLaw d)) -
        (∫ A, schattenFourPow A
          ∂(singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1))) := by
  rw [mean_diff_formula d fun i ↦ le_trans (by norm_num : 1 ≤ 2) (hd i)]
  have hp1 : (1 : ℝ) ≤ d 0 - 1 := by linarith [show (2 : ℝ) ≤ d 0 from Nat.cast_le.mpr hp]
  have hq1 : (1 : ℝ) ≤ d (Fin.last (k + 2)) - 1 := by
    linarith [show (2 : ℝ) ≤ d (Fin.last (k + 2)) from Nat.cast_le.mpr hq]
  have hpos : ∀ i : Fin (k + 1), (0 : ℝ) < d ⟨i.1 + 1, by omega⟩ := fun i ↦
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : 0 < 2) (hd i))
  have hS3 : 0 ≤ ((d 0 : ℝ) * d (Fin.last (k + 2)) * (d 0 + d (Fin.last (k + 2)) + 1) /
      (d 1 : ℝ) ^ 2) * ((∏ i : Fin (k + 1), (1 + 2 / (d ⟨i.1 + 1, by omega⟩ : ℝ))) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_finset_prod_real _ _ fun i _ ↦ by
      linarith [div_nonneg zero_le_two (hpos i).le]))
  have hterm : ∀ j : Fin (k + 1), (2 : ℝ) ^ (-(k : ℤ)) * (1 / (d ⟨j.1 + 1, by omega⟩ : ℝ)) ≤
      (1 / (d ⟨j.1 + 1, by omega⟩ : ℝ)) *
        (∏ i, if i < j then 1 + 2 / (d ⟨i.1 + 1, by omega⟩ : ℝ) else 1) *
        (∏ i, if j < i then 1 - 1 / (d ⟨i.1 + 1, by omega⟩ : ℝ) else 1) := fun j ↦ by
    have hL : 1 ≤ ∏ i : Fin (k + 1), if i < j then 1 + 2 / (d ⟨i.1 + 1, by omega⟩ : ℝ) else 1 :=
      one_le_finset_prod_real _ _ fun i _ ↦ by
        split_ifs <;> linarith [div_nonneg zero_le_two (hpos i).le]
    have hR : (2 : ℝ) ^ (-(k : ℤ)) ≤
        ∏ i : Fin (k + 1), if j < i then 1 - 1 / (d ⟨i.1 + 1, by omega⟩ : ℝ) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl j h).elim),
        one_mul, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
      have hcard : ∏ _i ∈ Finset.univ.erase j, (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ k := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin]; rfl
      rw [← hcard]; refine finset_prod_le_prod_real _ _ _ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
      split_ifs
      · linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
          (show (2 : ℝ) ≤ _ from Nat.cast_le.mpr (hd i))]
      · norm_num
    have hj0 : 0 ≤ 1 / (d ⟨j.1 + 1, by omega⟩ : ℝ) := one_div_nonneg.mpr (hpos j).le
    calc (2 : ℝ) ^ (-(k : ℤ)) * (1 / (d ⟨j.1 + 1, by omega⟩ : ℝ))
        = (1 / (d ⟨j.1 + 1, by omega⟩ : ℝ)) * 1 * (2 : ℝ) ^ (-(k : ℤ)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hL hj0) hR (by positivity)
          (mul_nonneg hj0 (zero_le_one.trans hL))
  calc _ = 0 + ((d 0 : ℝ) * d (Fin.last (k + 2)) * (d 0 - 1) * (d (Fin.last (k + 2)) - 1) /
        (d 1 : ℝ) ^ 2) * ((2 : ℝ) ^ (-(k : ℤ)) * ∑ j : Fin (k + 1),
          (1 : ℝ) / d ⟨j.1 + 1, by omega⟩) := by ring
    _ ≤ _ := add_le_add hS3 (mul_le_mul_of_nonneg_left
        (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity))
private lemma prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 0 ≤ (∏ i ∈ s, (1 + a i)) - 1 ∧
      (∏ i ∈ s, (1 + a i)) - 1 ≤ (∏ i ∈ s, (1 + a i)) * ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert x s hx ih =>
    have has : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih1, ih2⟩ := ih has; have hax := ha x (Finset.mem_insert_self x s)
    have hsum := Finset.sum_nonneg has
    rw [Finset.prod_insert hx, Finset.sum_insert hx]; refine ⟨by nlinarith, ?_⟩
    linarith [mul_le_mul_of_nonneg_right
      (show ∏ i ∈ s, (1 + a i) ≤ (1 + a x) * ∏ i ∈ s, (1 + a i) by nlinarith)
      (show 0 ≤ a x + ∑ i ∈ s, a i by linarith)]
private lemma abs_weight_sub_one_le {k N : ℕ} (hN : 2 ≤ N) (d : Fin (k + 3) → ℕ)
    (hdi : ∀ i : Fin (k + 1), (N : ℝ) ≤ d ⟨i.1 + 1, by omega⟩) (j : Fin (k + 1)) :
    |(∏ i, if i < j then 1 + 2 / (d ⟨i.1 + 1, by omega⟩ : ℝ) else 1) *
        (∏ i, if j < i then 1 - 1 / (d ⟨i.1 + 1, by omega⟩ : ℝ) else 1) - 1| ≤
      ((2 : ℝ) ^ (k + 2) * (k + 1)) / N := by
  let idx : Fin (k + 1) → Fin (k + 3) := fun i ↦ ⟨i.1 + 1, by omega⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hd0 (i : Fin (k + 1)) : (0 : ℝ) < d (idx i) := by linarith [hdi i]
  have hd1 (i : Fin (k + 1)) : 1 / (d (idx i) : ℝ) ≤ 1 :=
    (div_le_one (hd0 i)).mpr (by linarith [hdi i])
  let a : Fin (k + 1) → ℝ := fun i ↦ if i < j then 2 / (d (idx i) : ℝ) else 0
  have ha0 (i : Fin (k + 1)) : 0 ≤ a i := by have := hd0 i; dsimp only [a]; split_ifs <;> positivity
  have ha1 (i : Fin (k + 1)) : a i ≤ 1 := by
    dsimp only [a]; split_ifs
    · exact (div_le_one (hd0 i)).mpr (by linarith [hdi i])
    · exact zero_le_one
  let L : ℝ := ∏ i : Fin (k + 1), (1 + a i)
  have hLeq : L = ∏ i, if i < j then 1 + 2 / (d (idx i) : ℝ) else 1 :=
    Finset.prod_congr rfl fun _ _ ↦ by dsimp only [a]; split_ifs <;> simp
  let R : ℝ := ∏ i, if j < i then 1 - 1 / (d (idx i) : ℝ) else 1
  obtain ⟨hL1, hL2⟩ := prod_one_add_sub_one_le Finset.univ a fun i _ ↦ ha0 i
  have hLle : L ≤ (2 : ℝ) ^ (k + 1) := (finset_prod_le_prod_real _ _ (fun _ ↦ 2)
    (fun i _ ↦ by linarith [ha0 i]) fun i _ ↦ by linarith [ha1 i]).trans_eq (by simp)
  have hsum_a : ∑ i, a i ≤ 2 * ((k : ℝ) + 1) / N :=
    (Finset.sum_le_sum fun i _ ↦ by
      dsimp only [a]; split_ifs
      · exact div_le_div_of_nonneg_left zero_le_two hN0 (hdi i)
      · positivity).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hL_ub : L - 1 ≤ ((2 : ℝ) ^ (k + 2) * (k + 1)) / N :=
    hL2.trans ((mul_le_mul hLle hsum_a (Finset.sum_nonneg fun i _ ↦ ha0 i)
      (by positivity)).trans_eq (by ring))
  have hR_le : R ≤ 1 := (finset_prod_le_prod_real _ _ (fun _ ↦ 1)
    (fun i _ ↦ by split_ifs <;> linarith [hd1 i]) fun i _ ↦ by
      have := hd0 i; split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / d (idx i) by positivity]).trans_eq
    Finset.prod_const_one
  have h1N : 1 / (N : ℝ) ≤ 1 := (div_le_one hN0).mpr (by linarith)
  have hR_ge : 1 - ((k : ℝ) + 1) / N ≤ R := by
    have hpow : (1 - 1 / (N : ℝ)) ^ (k + 1) ≤ R :=
      (finset_prod_le_prod_real Finset.univ (fun _ ↦ 1 - 1 / (N : ℝ)) _ (fun _ _ ↦ by linarith)
        fun i _ ↦ by
          split_ifs; · linarith [one_div_le_one_div_of_le hN0 (hdi i)]
          · linarith [show (0 : ℝ) ≤ 1 / N by positivity]).trans_eq' (by simp)
    have hbern := one_add_mul_le_pow
      (show (-2 : ℝ) ≤ -(1 / (N : ℝ)) by linarith [show (0 : ℝ) ≤ 1 / N by positivity]) (k + 1)
    rw [← sub_eq_add_neg] at hbern
    exact ((show 1 - ((k : ℝ) + 1) / N = 1 + ((k + 1 : ℕ) : ℝ) * -(1 / (N : ℝ)) by push_cast; ring)
      ▸ hbern).trans hpow
  have hR0 : 0 ≤ R := Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith [hd1 i]
  rw [← hLeq, show L * R - 1 = (L - 1) * R + (R - 1) by ring, abs_le]
  have hC1 : ((k : ℝ) + 1) / N ≤ ((2 : ℝ) ^ (k + 2) * (k + 1)) / N :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.one_le_pow (k + 2) 2 (by norm_num))) hN0.le
  constructor <;> nlinarith
/-- Uniform relative-error bound for repaired Lemma 1 (`lowerbound.tex:20`, `d_1^2`). -/
theorem abs_mean_schattenFourPow_diff_div_sub_one_le {k N : ℕ} (hN : 2 ≤ N)
    (d : Fin (k + 3) → ℕ) (hd : ∀ i, N ≤ d i) :
    let p : ℝ := d 0; let q : ℝ := d (Fin.last (k + 2))
    let main := (p * q * (p - 1) * (q - 1) / (d 1 : ℝ) ^ 2) *
      ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩
    |((∫ A, schattenFourPow A ∂(normalizedGaussianProductLaw d)) -
        (∫ A, schattenFourPow A
          ∂(singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)))) / main - 1| ≤
      ((2 : ℝ) ^ (k + 2) * (10 + (k + 1))) / N := by
  intro p q main; dsimp only [p, q, main]
  let idx : Fin (k + 1) → Fin (k + 3) := fun i ↦ ⟨i.1 + 1, by omega⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hp : (N : ℝ) ≤ d 0 := Nat.cast_le.mpr (hd 0)
  have hq : (N : ℝ) ≤ d (Fin.last (k + 2)) := Nat.cast_le.mpr (hd (Fin.last (k + 2)))
  have hd1 : (N : ℝ) ≤ d 1 := Nat.cast_le.mpr (hd 1)
  have hdi (i : Fin (k + 1)) : (N : ℝ) ≤ d (idx i) := Nat.cast_le.mpr (hd _)
  have hd_pos (i : Fin (k + 1)) : (0 : ℝ) < d (idx i) := by linarith [hdi i]
  have hSpos : 0 < ∑ j : Fin (k + 1), (1 : ℝ) / d (idx j) :=
    Finset.sum_pos (fun j _ ↦ by have := hd_pos j; positivity) ⟨0, Finset.mem_univ _⟩
  rw [mean_diff_formula d fun _ ↦ le_trans (by omega) (hd _)]; simp only [mul_assoc]
  set P : ℝ := ∏ i : Fin (k + 1), (1 + 2 / (d (idx i) : ℝ))
  let W : Fin (k + 1) → ℝ := fun j ↦ (∏ i, if i < j then 1 + 2 / (d (idx i) : ℝ) else 1) *
    (∏ i, if j < i then 1 - 1 / (d (idx i) : ℝ) else 1)
  set S : ℝ := ∑ j : Fin (k + 1), (1 : ℝ) / d (idx j); have hS0 := hSpos.ne'
  have hd10 : (d 1 : ℝ) ≠ 0 := by linarith
  have hp0 : (d 0 : ℝ) ≠ 0 := by linarith
  have hq0 : (d (Fin.last (k + 2)) : ℝ) ≠ 0 := by linarith
  have hp10 : (d 0 : ℝ) - 1 ≠ 0 := by linarith
  have hq10 : (d (Fin.last (k + 2)) : ℝ) - 1 ≠ 0 := by linarith
  have hW : (∑ j, (1 / (d (idx j) : ℝ)) * (W j - 1)) = (∑ j, (1 / (d (idx j) : ℝ)) * W j) - S := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; rfl
  rw [show (((d 0 : ℝ) * (d (Fin.last (k + 2)) * (d 0 + d (Fin.last (k + 2)) + 1)) /
        (d 1 : ℝ) ^ 2) * (P - 1) +
        ((d 0 : ℝ) * (d (Fin.last (k + 2)) * ((d 0 - 1) * (d (Fin.last (k + 2)) - 1))) /
        (d 1 : ℝ) ^ 2) * ∑ j, (1 / (d (idx j) : ℝ)) * W j) /
      (((d 0 : ℝ) * (d (Fin.last (k + 2)) * ((d 0 - 1) * (d (Fin.last (k + 2)) - 1))) /
        (d 1 : ℝ) ^ 2) * S) - 1 =
      (((d 0 : ℝ) + d (Fin.last (k + 2)) + 1) / ((d 0 - 1) * (d (Fin.last (k + 2)) - 1))) *
        ((P - 1) / S) + (∑ j, (1 / (d (idx j) : ℝ)) * (W j - 1)) / S by
    rw [hW, add_div, add_sub_assoc]; congr 1 <;> field_simp [hp0, hq0, hd10, hp10, hq10, hS0]]
  have hP_bd : 0 ≤ P - 1 ∧ P - 1 ≤ (2 : ℝ) ^ (k + 2) * S := by
    obtain ⟨h1, h2⟩ := prod_one_add_sub_one_le Finset.univ
      (fun i : Fin (k + 1) ↦ 2 / (d (idx i) : ℝ)) fun i _ ↦ by have := hd_pos i; positivity
    have hPle : P ≤ (2 : ℝ) ^ (k + 1) := (finset_prod_le_prod_real _ _ (fun _ ↦ 2)
      (fun i _ ↦ by have := hd_pos i; positivity) fun i _ ↦ by
        linarith [(div_le_one (hd_pos i)).mpr (by linarith [hdi i] : 2 ≤ (d (idx i) : ℝ))]).trans_eq
      (by simp)
    rw [show ∑ i : Fin (k + 1), 2 / (d (idx i) : ℝ) = 2 * S by
      simp only [S, div_eq_mul_inv, one_mul, ← Finset.mul_sum]] at h2
    exact ⟨h1, h2.trans ((by gcongr : P * (2 * S) ≤ (2 : ℝ) ^ (k + 1) * (2 * S)).trans_eq
      (by ring))⟩
  have hrat : ((d 0 : ℝ) + d (Fin.last (k + 2)) + 1) /
      ((d 0 - 1) * (d (Fin.last (k + 2)) - 1)) ≤ 10 / N := by
    rw [div_le_div_iff₀ (by nlinarith) hN0]; nlinarith
  have hnn1 : 0 ≤ ((d 0 : ℝ) + d (Fin.last (k + 2)) + 1) /
      ((d 0 - 1) * (d (Fin.last (k + 2)) - 1)) := div_nonneg (by positivity) (by nlinarith)
  have hT1 : |(((d 0 : ℝ) + d (Fin.last (k + 2)) + 1) /
      ((d 0 - 1) * (d (Fin.last (k + 2)) - 1))) * ((P - 1) / S)| ≤ (2 : ℝ) ^ (k + 2) * 10 / N := by
    rw [abs_of_nonneg (mul_nonneg hnn1 (div_nonneg hP_bd.1 hSpos.le))]
    exact (mul_le_mul hrat ((div_le_iff₀ hSpos).mpr hP_bd.2) (div_nonneg hP_bd.1 hSpos.le)
      (by positivity)).trans_eq (by ring)
  have hT2 : |(∑ j, (1 / (d (idx j) : ℝ)) * (W j - 1)) / S| ≤
      ((2 : ℝ) ^ (k + 2) * (k + 1)) / N := by
    rw [abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
      have := hd_pos j; rw [abs_mul, abs_of_nonneg (by positivity)])).trans
      ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (abs_weight_sub_one_le hN d hdi j)
        (by have := hd_pos j; positivity)).trans_eq (by rw [← Finset.sum_mul, mul_comm]))
  exact (abs_add_le _ _).trans ((add_le_add hT1 hT2).trans_eq (by ring))
private lemma eventually_forall_ge_div_lt (k : ℕ) (d : ℕ → Fin (k + 3) → ℕ)
    (hd : ∀ i : Fin (k + 3), Tendsto (fun n ↦ d n i) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ((2 : ℝ) ^ (k + 2) * (10 + (k + 1))) / N < ε ∧
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ i : Fin (k + 3), N ≤ d n i := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (((2 : ℝ) ^ (k + 2) * (10 + ((k : ℝ) + 1))) / ε)
  refine ⟨max N0 2, le_max_right N0 2, (div_lt_iff₀ (by positivity : (0 : ℝ) < ↑(max N0 2))).mpr
    (((div_lt_iff₀ hε).mp (hN0.trans_le (by exact_mod_cast le_max_left N0 2))).trans_eq
      (mul_comm _ _)), ?_⟩
  simpa [Filter.eventually_atTop] using
    Filter.eventually_all.mpr fun i ↦ tendsto_atTop.mp (hd i) (max N0 2)
/-- **Repaired Lemma 1 (relative excess asymptotic, `lowerbound.tex:20`)**. -/
theorem mean_schattenFourPow_diff_tendsto_one (k : ℕ) (d : ℕ → Fin (k + 3) → ℕ)
    (hd : ∀ i : Fin (k + 3), Tendsto (fun n ↦ d n i) atTop atTop) :
    Tendsto (fun n ↦
        ((∫ A, schattenFourPow A ∂(normalizedGaussianProductLaw (d n))) -
          (∫ A, schattenFourPow A
            ∂(singleNormalizedGaussianLaw (d n 0) (d n (Fin.last (k + 2))) (d n 1)))) /
        (((d n 0 : ℝ) * (d n (Fin.last (k + 2)) : ℝ) * ((d n 0 : ℝ) - 1) *
            ((d n (Fin.last (k + 2)) : ℝ) - 1) / (d n 1 : ℝ) ^ 2) *
          ∑ j : Fin (k + 1), (1 : ℝ) / d n ⟨j.1 + 1, by omega⟩)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN2, hCN, n₀, hn₀⟩ := eventually_forall_ge_div_lt k d hd hε
  exact ⟨n₀, fun n hn ↦ Real.dist_eq _ _ ▸
    (abs_mean_schattenFourPow_diff_div_sub_one_le hN2 (d n) (hn₀ n hn)).trans_lt hCN⟩
/-- **Repaired Lemma 1 (full mean asymptotic, `lowerbound.tex:20`)**. -/
theorem mean_schattenFourPow_tendsto_one (k : ℕ) (d : ℕ → Fin (k + 3) → ℕ)
    (hd : ∀ i : Fin (k + 3), Tendsto (fun n ↦ d n i) atTop atTop) :
    Tendsto (fun n ↦ (∫ A, schattenFourPow A ∂(normalizedGaussianProductLaw (d n))) /
        ((d n 0 : ℝ) * (d n (Fin.last (k + 2)) : ℝ) *
            ((d n 0 : ℝ) + (d n (Fin.last (k + 2)) : ℝ) + 1) / (d n 1 : ℝ) ^ 2 +
          ((d n 0 : ℝ) * (d n (Fin.last (k + 2)) : ℝ) * ((d n 0 : ℝ) - 1) *
              ((d n (Fin.last (k + 2)) : ℝ) - 1) / (d n 1 : ℝ) ^ 2) *
            ∑ j : Fin (k + 1), (1 : ℝ) / d n ⟨j.1 + 1, by omega⟩)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN2, hCN, n₀, hn₀⟩ := eventually_forall_ge_div_lt k d hd hε
  refine ⟨n₀, fun n hn ↦ ?_⟩; have hdn := hn₀ n hn
  have hbd := abs_mean_schattenFourPow_diff_div_sub_one_le hN2 (d n) hdn; dsimp only at hbd
  rw [integral_schattenFourPow_singleNormalizedGaussianLaw] at hbd
  set E := ∫ A, schattenFourPow A ∂(normalizedGaussianProductLaw (d n))
  set E1 := (d n 0 : ℝ) * (d n (Fin.last (k + 2)) : ℝ) *
    ((d n 0 : ℝ) + (d n (Fin.last (k + 2)) : ℝ) + 1) / (d n 1 : ℝ) ^ 2
  set M := ((d n 0 : ℝ) * (d n (Fin.last (k + 2)) : ℝ) * ((d n 0 : ℝ) - 1) *
      ((d n (Fin.last (k + 2)) : ℝ) - 1) / (d n 1 : ℝ) ^ 2) *
    ∑ j : Fin (k + 1), (1 : ℝ) / d n ⟨j.1 + 1, by omega⟩
  have hp1 : 1 ≤ (d n 0 : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ d n 0 from Nat.cast_le.mpr (hN2.trans (hdn 0))]
  have hq1 : 1 ≤ (d n (Fin.last (k + 2)) : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ d n (Fin.last (k + 2)) from Nat.cast_le.mpr (hN2.trans (hdn _))]
  have hp0 : (0 : ℝ) < d n 0 := by linarith
  have hq0 : (0 : ℝ) < d n (Fin.last (k + 2)) := by linarith
  have hd1 : (0 : ℝ) < d n 1 := by
    linarith [show (2 : ℝ) ≤ d n 1 from Nat.cast_le.mpr (hN2.trans (hdn 1))]
  have hS : 0 < ∑ j : Fin (k + 1), (1 : ℝ) / d n ⟨j.1 + 1, by omega⟩ :=
    Finset.sum_pos (fun j _ ↦ by
      have : (2 : ℝ) ≤ d n ⟨j.1 + 1, by omega⟩ := Nat.cast_le.mpr (hN2.trans (hdn _))
      positivity) ⟨0, Finset.mem_univ _⟩
  have hE1pos : 0 ≤ E1 := by positivity
  have hMpos : 0 < M := mul_pos (div_pos (mul_pos (mul_pos (mul_pos hp0 hq0) (by linarith))
    (by linarith)) (pow_pos hd1 2)) hS
  have hEMpos : 0 < E1 + M := by linarith
  have hratio : |E / (E1 + M) - 1| ≤ |(E - E1) / M - 1| := by
    rw [div_sub_one hEMpos.ne', div_sub_one hMpos.ne', sub_add_eq_sub_sub, abs_div, abs_div,
      abs_of_pos hEMpos, abs_of_pos hMpos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hMpos (by linarith)
  rw [Real.dist_eq]; exact (hratio.trans hbd).trans_lt hCN
end Lemma1AndErratum

end Papers.arxiv_2108_09887

end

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

public import Papers.arxiv_2108_09887.Preliminaries
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.LinearAlgebra.Matrix.Cholesky.Topology
import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.MatrixNormal.PDF
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Nonsingular

/-!
# Haar Orthogonal Submatrix Density and Reversed-KL Erratum

Establishes the foundational distributional identities for Lemma `lem:jiang_KL` of Section 2
(`prelim.tex`):

1. **Erratum counterexamples (`erratum_jiang_KL_reversed_eq_top`,
   `erratum_jiang_KLBits_reversed_eq_top`)**:
   For all $1 \le p, q \le d$, $D_{\mathrm{KL}}(\frac{1}{\sqrt{d}}\hat{G} \| \hat{Z}) = \infty$.
2. **Haar uniqueness (`eq_haarOrthonormalRowsMeasure_of_mul_right_invariant`)**:
   Any right-$O(d)$-invariant probability measure supported on $\{U \in \mathbb{R}^{p \times d} :
   U U^\top = I_p\}$ equals `haarOrthonormalRowsMeasure hp`.
3. **Exact density of `haarSubmatrixMeasure` (`haarSubmatrixMeasure_eq_withDensity`)**:
   For $p + q \le d$, `haarSubmatrixMeasure` has density `haarSubmatrixPDF p q d` with respect to
   product Lebesgue measure on `Matrix (Fin p) (Fin q) ℝ`.

## Source correspondence

- `prelim.tex`: `\label{lem:jiang_KL}` (reversed-direction erratum
  and exact submatrix distribution).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2108_09887

/-! ### 1. Erratum Counterexample: Reversed KL Divergence Is Infinite -/

section ReversedKLCounterexample

private lemma abs_topLeftBlock_orthogonal_le_one {p q d : ℕ} (hp : p ≤ d) (hq : q ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin p) (j : Fin q) :
    |topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 1 := by
  have hQ : (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
  have hdiag := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦
    M (Fin.castLE hp i) (Fin.castLE hp i)) hQ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hdiag
  have hsq : ((Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) (Fin.castLE hq j)) ^ 2 ≤ 1 := by
    have hle : (Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) (Fin.castLE hq j) *
        (Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) (Fin.castLE hq j) ≤
        ∑ k : Fin d, (Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) k *
          (Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) k :=
      Finset.single_le_sum (f := fun k : Fin d ↦
        (Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) k *
          (Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) k)
        (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ _)
    rw [sq]
    exact hle.trans_eq hdiag
  have h1 : |topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ) i j| ^ 2 ≤ 1 ^ 2 := by
    simpa [topLeftBlock_apply, sq_abs] using hsq
  nlinarith [abs_nonneg (topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ) i j)]

/-- **Reversed KL divergence counterexample**:
$D_{\mathrm{KL}}\left(\frac{1}{\sqrt{d}} \hat{G} \,\middle\|\, \hat{Z}\right) = \infty$
for every $1 \le p, q \le d$, because $\frac{1}{\sqrt{d}} \hat{G}$ assigns positive probability
to $\{X : X_{0,0} > 2\}$ whereas every orthogonal submatrix satisfies $|X_{0,0}| \le 1$. -/
theorem erratum_jiang_KL_reversed_eq_top {p q d : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hp : p ≤ d) (hq : q ≤ d) :
    InformationTheory.klDiv (scaledStdGaussianMatrix p q ((Real.sqrt (d : ℝ))⁻¹))
      (haarSubmatrixMeasure hp hq) = ⊤ := by
  let i0 : Fin p := ⟨0, hp1⟩
  let j0 : Fin q := ⟨0, hq1⟩
  let S : Set (Matrix (Fin p) (Fin q) ℝ) := {X | 2 < X i0 j0}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const Matrix.measurable_apply
  have hhaar_zero : haarSubmatrixMeasure hp hq S = 0 := by
    have hm : Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
        topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ)) :=
      (measurable_topLeftBlock hp hq).comp measurable_subtype_coe
    rw [haarSubmatrixMeasure_def, Measure.map_apply hm hS_meas]
    have hempty : (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
        topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ)) ⁻¹' S = ∅ := by
      ext Q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        S]
      exact (le_abs_self _).trans ((abs_topLeftBlock_orthogonal_le_one hp hq Q i0 j0).trans
        (by norm_num))
    rw [hempty, measure_empty]
  have hgauss_pos : 0 < scaledStdGaussianMatrix p q ((Real.sqrt (d : ℝ))⁻¹) S := by
    have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (hp1.trans hp)
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hs_pos : 0 < (Real.sqrt (d : ℝ))⁻¹ := inv_pos.mpr hsqrt_pos
    rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def,
      Measure.map_apply (continuous_const_smul _).measurable hS_meas]
    have hpre : (fun G : Matrix (Fin p) (Fin q) ℝ ↦ ((Real.sqrt (d : ℝ))⁻¹) • G) ⁻¹' S =
        (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i0 j0) ⁻¹' Set.Ioi (2 * Real.sqrt (d : ℝ)) := by
      ext G
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Matrix.smul_apply, smul_eq_mul,
        Set.mem_Ioi, S]
      constructor <;> intro h
      · have h1 := mul_lt_mul_of_pos_right h hsqrt_pos
        rw [mul_assoc, mul_comm (G i0 j0), ← mul_assoc,
          inv_mul_cancel₀ hsqrt_pos.ne', one_mul] at h1
        exact h1
      · have h1 := mul_lt_mul_of_pos_left h hs_pos
        have h2 : (Real.sqrt (d : ℝ))⁻¹ * (2 * Real.sqrt (d : ℝ)) = 2 := by
          field_simp [hsqrt_pos.ne']
        rwa [h2] at h1
    rw [hpre]
    have hcoord : (stdGaussianMatrix p q).map (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i0 j0) =
        gaussianReal 0 1 := by
      have hmp := measurePreserving_entry_stdGaussianMatrix p q
      have heval : MeasurePreserving (Function.eval (i0, j0))
          (Measure.pi fun _ : Fin p × Fin q ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
        measurePreserving_eval (fun _ : Fin p × Fin q ↦ gaussianReal 0 1) (i0, j0)
      exact (heval.comp hmp).map_eq
    have hmap : (stdGaussianMatrix p q).map (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i0 j0)
        (Set.Ioi (2 * Real.sqrt (d : ℝ))) =
        (stdGaussianMatrix p q) ((fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i0 j0) ⁻¹'
          Set.Ioi (2 * Real.sqrt (d : ℝ))) :=
      Measure.map_apply Matrix.measurable_apply measurableSet_Ioi
    rw [← hmap, hcoord, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      withDensity_apply _ measurableSet_Ioi]
    rw [lintegral_pos_iff_support (measurable_gaussianPDF 0 1)]
    rw [Measure.restrict_apply (measurableSet_support (measurable_gaussianPDF 0 1))]
    have hsub : Set.Ioi (2 * Real.sqrt (d : ℝ)) ⊆ Function.support (gaussianPDF 0 1) ∩
        Set.Ioi (2 * Real.sqrt (d : ℝ)) := fun x hx ↦
      ⟨(gaussianPDF_pos 0 (by norm_num : (1 : ℝ≥0) ≠ 0) x).ne', hx⟩
    have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioi (2 * Real.sqrt (d : ℝ))) := by
      simp [Real.volume_Ioi]
    exact lt_of_lt_of_le hvol_pos (measure_mono hsub)
  refine InformationTheory.klDiv_of_not_ac fun hac ↦ ?_
  exact hgauss_pos.ne' (hac hhaar_zero)

/-- Same counterexample for base-$2$ KL divergence `klDivBits`. -/
theorem erratum_jiang_KLBits_reversed_eq_top {p q d : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hp : p ≤ d) (hq : q ≤ d) :
    klDivBits (scaledStdGaussianMatrix p q ((Real.sqrt (d : ℝ))⁻¹))
      (haarSubmatrixMeasure hp hq) = ⊤ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [klDivBits_def, erratum_jiang_KL_reversed_eq_top hp1 hq1 hp hq, ENNReal.mul_top]
  simp [hlog2_pos]

end ReversedKLCounterexample

/-! ### 2. Haar Uniqueness on Orthonormal Rows and Transpose Symmetry -/

section HaarUniqueness

private lemma exists_orthogonal_topRows_eq {p d : ℕ} (hp : p ≤ d)
    {U : Matrix (Fin p) (Fin d) ℝ} (hU : U * Uᵀ = 1) :
    ∃ Q : Matrix.orthogonalGroup (Fin d) ℝ,
      topRows hp (Q : Matrix (Fin d) (Fin d) ℝ) = U := by
  obtain ⟨Q, hQ, hsub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq U
    (Fin.castLE_injective hp) (by simpa using hU)
  have hQmem : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa using hQ
  exact ⟨⟨Q, hQmem⟩, hsub⟩

/-- **Uniqueness of right-$O(d)$-invariant probability measures on orthonormal rows**:
any probability measure `μ` on `Matrix (Fin p) (Fin d) ℝ` supported a.e. on `{U | U * Uᵀ = 1}`
and invariant under right multiplication by every $R \in O(d)$ coincides with
`haarOrthonormalRowsMeasure hp`. -/
theorem eq_haarOrthonormalRowsMeasure_of_mul_right_invariant {p d : ℕ} (hp : p ≤ d)
    (μ : Measure (Matrix (Fin p) (Fin d) ℝ)) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ U ∂μ, U * Uᵀ = 1)
    (hinv : ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      μ.map (fun U ↦ U * (R : Matrix (Fin d) (Fin d) ℝ)) = μ) :
    μ = haarOrthonormalRowsMeasure hp := by
  let γ := MeasureTheory.orthogonalHaarProbMeasure d
  ext s hs
  let g : Matrix (Fin p) (Fin d) ℝ → ℝ≥0∞ := s.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hs
  have hmul_meas : Measurable (fun p : Matrix (Fin p) (Fin d) ℝ ×
      Matrix.orthogonalGroup (Fin d) ℝ ↦ p.1 * (p.2 : Matrix (Fin d) (Fin d) ℝ)) := by
    change Measurable (Matrix.ofMeasurableEquiv (Fin p) (Fin d) ℝ ∘
      fun p : Matrix (Fin p) (Fin d) ℝ × Matrix.orthogonalGroup (Fin d) ℝ ↦
        fun i j ↦ ∑ k : Fin d, p.1 i k * (p.2 : Matrix (Fin d) (Fin d) ℝ) k j)
    refine (Matrix.ofMeasurableEquiv (Fin p) (Fin d) ℝ).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
    exact (Matrix.measurable_apply.comp measurable_fst).mul
      ((Matrix.measurable_apply.comp measurable_subtype_coe).comp measurable_snd)
  let f : Matrix (Fin p) (Fin d) ℝ × Matrix.orthogonalGroup (Fin d) ℝ → ℝ≥0∞ :=
    fun p ↦ g (p.1 * (p.2 : Matrix (Fin d) (Fin d) ℝ))
  have hf : Measurable f := hg.comp hmul_meas
  have hLHS : ∫⁻ R, ∫⁻ U, f (U, R) ∂μ ∂γ = μ s := by
    have hinner (R : Matrix.orthogonalGroup (Fin d) ℝ) : ∫⁻ U, f (U, R) ∂μ = μ s := by
      have hmR : Measurable (fun U : Matrix (Fin p) (Fin d) ℝ ↦
          U * (R : Matrix (Fin d) (Fin d) ℝ)) :=
        (continuous_id.matrix_mul continuous_const).measurable
      change ∫⁻ U, g (U * (R : Matrix (Fin d) (Fin d) ℝ)) ∂μ = μ s
      rw [← lintegral_map hg hmR, hinv R]
      exact lintegral_indicator_one hs
    simp_rw [hinner]
    simp [γ]
  have hRHS : ∫⁻ U, ∫⁻ R, f (U, R) ∂γ ∂μ = haarOrthonormalRowsMeasure hp s := by
    have hinner : (fun U : Matrix (Fin p) (Fin d) ℝ ↦ ∫⁻ R, f (U, R) ∂γ) =ᵐ[μ]
        fun _ ↦ haarOrthonormalRowsMeasure hp s := by
      filter_upwards [hsupp] with U hU
      obtain ⟨Q, rfl⟩ := exists_orthogonal_topRows_eq hp hU
      have htop_mul (R : Matrix.orthogonalGroup (Fin d) ℝ) :
          topRows hp (Q : Matrix (Fin d) (Fin d) ℝ) * (R : Matrix (Fin d) (Fin d) ℝ) =
            topRows hp ((Q * R : Matrix.orthogonalGroup (Fin d) ℝ) :
              Matrix (Fin d) (Fin d) ℝ) := by
        ext i j; simp [topRows_apply, Matrix.mul_apply]
      change ∫⁻ R, g (topRows hp (Q : Matrix (Fin d) (Fin d) ℝ) *
        (R : Matrix (Fin d) (Fin d) ℝ)) ∂γ = _
      simp_rw [htop_mul]
      rw [lintegral_mul_left_eq_self (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
          g (topRows hp (R : Matrix (Fin d) (Fin d) ℝ))) Q]
      have hmtop : Measurable (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
          topRows hp (R : Matrix (Fin d) (Fin d) ℝ)) :=
        (measurable_topRows hp).comp measurable_subtype_coe
      rw [← lintegral_map hg hmtop, ← haarOrthonormalRowsMeasure_def]
      exact lintegral_indicator_one hs
    rw [lintegral_congr_ae hinner]
    simp
  have hfub := (lintegral_prod_symm (μ := μ) (ν := γ) f hf.aemeasurable).symm.trans
    (lintegral_prod (μ := μ) (ν := γ) f hf.aemeasurable)
  rw [hLHS, hRHS] at hfub
  exact hfub

/-- Transposing `haarSubmatrixMeasure hp hq` yields `haarSubmatrixMeasure hq hp`. -/
theorem map_transpose_haarSubmatrixMeasure {p q d : ℕ} (hp : p ≤ d) (hq : q ≤ d) :
    (haarSubmatrixMeasure hp hq).map Matrix.transpose = haarSubmatrixMeasure hq hp := by
  have hm_tr : Measurable (Matrix.transpose : Matrix (Fin p) (Fin q) ℝ →
      Matrix (Fin q) (Fin p) ℝ) := continuous_id.matrix_transpose.measurable
  have hm_blk : Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ)) :=
    (measurable_topLeftBlock hp hq).comp measurable_subtype_coe
  have hm_blk' : Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      topLeftBlock hq hp (Q : Matrix (Fin d) (Fin d) ℝ)) :=
    (measurable_topLeftBlock hq hp).comp measurable_subtype_coe
  rw [haarSubmatrixMeasure_def, haarSubmatrixMeasure_def, Measure.map_map hm_tr hm_blk]
  have hcomp : Matrix.transpose ∘ (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
        topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ)) =
      (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
        topLeftBlock hq hp (Q : Matrix (Fin d) (Fin d) ℝ)) ∘ Inv.inv := by
    funext Q
    ext i j
    simp only [Function.comp_apply, Matrix.transpose_apply, topLeftBlock_apply]
    have hinv : ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
        (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
      have h1 : (Q : Matrix (Fin d) (Fin d) ℝ) *
          ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by simp
      have h2 : (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ * (Q : Matrix (Fin d) (Fin d) ℝ) = 1 :=
        (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2
      calc ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
          = ((Q : Matrix (Fin d) (Fin d) ℝ)ᵀ * (Q : Matrix (Fin d) (Fin d) ℝ)) *
              ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
            rw [h2, Matrix.one_mul]
        _ = (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ * ((Q : Matrix (Fin d) (Fin d) ℝ) *
              ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) := by
            rw [Matrix.mul_assoc]
        _ = (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ := by rw [h1, Matrix.mul_one]
    rw [hinv, Matrix.transpose_apply]
  rw [hcomp, ← Measure.map_map hm_blk' measurable_inv, Measure.map_inv_eq_self]

/-- Transposing `scaledStdGaussianMatrix p q s` yields `scaledStdGaussianMatrix q p s`. -/
theorem map_transpose_scaledStdGaussianMatrix (p q : ℕ) (s : ℝ) :
    (scaledStdGaussianMatrix p q s).map Matrix.transpose = scaledStdGaussianMatrix q p s := by
  have hm_tr : Measurable (Matrix.transpose : Matrix (Fin p) (Fin q) ℝ →
      Matrix (Fin q) (Fin p) ℝ) := continuous_id.matrix_transpose.measurable
  have hm_smul : Measurable (fun G : Matrix (Fin p) (Fin q) ℝ ↦ s • G) :=
    (continuous_const_smul s).measurable
  have hm_smul' : Measurable (fun G : Matrix (Fin q) (Fin p) ℝ ↦ s • G) :=
    (continuous_const_smul s).measurable
  rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def,
    scaledStdGaussianMatrix_def, scaledGaussianMatrix_def,
    Measure.map_map hm_tr hm_smul]
  have hcomp : Matrix.transpose ∘ (fun G : Matrix (Fin p) (Fin q) ℝ ↦ s • G) =
      (fun G : Matrix (Fin q) (Fin p) ℝ ↦ s • G) ∘ Matrix.transpose := by
    funext G; simp
  rw [hcomp, ← Measure.map_map hm_smul' hm_tr, map_transpose_stdGaussianMatrix]

end HaarUniqueness

/-! ### 3. Gaussian-to-Haar Cholesky Construction and Exact Submatrix Density -/

section ExactDensity

/-- Space of real $p \times p$ symmetric matrices as a `selfAdjoint.submodule`. -/
abbrev SymMat (p : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)

/-- Totalized lower-triangular Cholesky factor of a symmetric matrix `W`: returns the Cholesky
factor when `W` is positive definite and `1` otherwise. -/
def choleskyMatOrOne {p : ℕ} (W : SymMat p) : Matrix (Fin p) (Fin p) ℝ :=
  @dite _ ((W : Matrix (Fin p) (Fin p) ℝ).PosDef) (Classical.propDecidable _)
    (fun hW ↦ (cholesky ⟨W, hW⟩).1) (fun _ ↦ 1)

/-- Definitional unfolding of `choleskyMatOrOne`. -/
theorem choleskyMatOrOne_def {p : ℕ} (W : SymMat p) :
    choleskyMatOrOne W =
      @dite _ ((W : Matrix (Fin p) (Fin p) ℝ).PosDef) (Classical.propDecidable _)
        (fun hW ↦ (cholesky ⟨W, hW⟩).1) (fun _ ↦ 1) := rfl

/-- When `W` is positive definite, `choleskyMatOrOne W` equals its Cholesky factor. -/
theorem choleskyMatOrOne_of_posDef {p : ℕ} {W : SymMat p}
    (hW : (W : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    choleskyMatOrOne W = (cholesky ⟨W, hW⟩).1 := by
  classical
  exact dite_eq_left hW

/-- Factorization identity $L L^\top = W$ for positive-definite `W`. -/
theorem choleskyMatOrOne_mul_transpose {p : ℕ} {W : SymMat p}
    (hW : (W : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    choleskyMatOrOne W * (choleskyMatOrOne W)ᵀ = (W : Matrix (Fin p) (Fin p) ℝ) := by
  rw [choleskyMatOrOne_of_posDef hW]
  exact cholesky_mul_transpose ⟨W, hW⟩

/-- Positivity of the determinant of `choleskyMatOrOne W` for positive-definite `W`. -/
theorem det_choleskyMatOrOne_pos {p : ℕ} {W : SymMat p}
    (hW : (W : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    0 < (choleskyMatOrOne W).det := by
  rw [choleskyMatOrOne_of_posDef hW]
  have hlow := (cholesky ⟨W, hW⟩).2.1
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  exact Finset.prod_pos fun i _ ↦ (cholesky ⟨W, hW⟩).2.2 i

private lemma det_choleskyMatOrOne_sq {p : ℕ} {W : SymMat p}
    (hW : (W : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    (choleskyMatOrOne W).det ^ 2 = (W : Matrix (Fin p) (Fin p) ℝ).det := by
  have h := congrArg Matrix.det (choleskyMatOrOne_mul_transpose hW)
  simpa [Matrix.det_mul, Matrix.det_transpose, sq] using h

private lemma det_choleskyMatOrOne_eq_sqrt {p : ℕ} {W : SymMat p}
    (hW : (W : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    (choleskyMatOrOne W).det = Real.sqrt (W : Matrix (Fin p) (Fin p) ℝ).det := by
  rw [← det_choleskyMatOrOne_sq hW, Real.sqrt_sq (det_choleskyMatOrOne_pos hW).le]

/-- Measurability of the totalized Cholesky factor map `choleskyMatOrOne`. -/
@[fun_prop]
theorem measurable_choleskyMatOrOne (p : ℕ) : Measurable (choleskyMatOrOne (p := p)) := by
  classical
  let s : Set (SymMat p) := {W : SymMat p | (W : Matrix (Fin p) (Fin p) ℝ).PosDef}
  have hs : MeasurableSet s := (isOpen_posDefMatrix p).measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : PosDefMatrix p → SymMat p) :=
    MeasurableEmbedding.subtype_coe hs
  have hsub_meas : Measurable (fun A : PosDefMatrix p ↦ (cholesky A).1) :=
    measurable_subtype_coe.comp measurable_cholesky
  intro t ht
  have hpre : choleskyMatOrOne ⁻¹' t =
      (Subtype.val '' ((fun A : PosDefMatrix p ↦ (cholesky A).1) ⁻¹' t)) ∪
        (sᶜ ∩ (fun _ : SymMat p ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) ⁻¹' t) := by
    ext W
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hW : (W : Matrix (Fin p) (Fin p) ℝ).PosDef
    · have hWs : W ∈ s := hW
      rw [choleskyMatOrOne_of_posDef hW]
      simp only [hWs, not_true_eq_false, false_and, or_false]
      constructor
      · intro h; exact ⟨⟨W, hW⟩, h, rfl⟩
      · rintro ⟨⟨W', hW'⟩, h1, h2⟩; subst h2; exact h1
    · have hWs : W ∉ s := hW
      have h1 : choleskyMatOrOne W = 1 := dite_eq_right hW
      rw [h1]
      simp only [hWs, not_false_eq_true, true_and]
      constructor
      · intro h; exact Or.inr h
      · rintro (⟨⟨W', hW'⟩, _, h2⟩ | h)
        · exact absurd (h2 ▸ hW') hW
        · exact h
  rw [hpre]
  exact (hemb.measurableSet_image.mpr (hsub_meas ht)).union (hs.compl.inter (measurable_const ht))

/-- Measurability of multiplying on the left by the inverse Cholesky factor `(L(fW a))⁻¹ * fX a`.
-/
theorem measurable_matMul_choleskyInv {p q : ℕ} {α : Type*} [MeasurableSpace α]
    {fW : α → SymMat p} {fX : α → Matrix (Fin p) (Fin q) ℝ}
    (hfW : Measurable fW) (hfX : Measurable fX) :
    Measurable (fun a ↦ (choleskyMatOrOne (fW a))⁻¹ * fX a) := by
  have hm1 : Measurable (fun a ↦ (choleskyMatOrOne (fW a))⁻¹) :=
    measurable_matrix_inv.comp ((measurable_choleskyMatOrOne p).comp hfW)
  change Measurable (Matrix.ofMeasurableEquiv (Fin p) (Fin q) ℝ ∘
    fun a ↦ fun i j ↦ ∑ k : Fin p, (choleskyMatOrOne (fW a))⁻¹ i k * fX a k j)
  exact (Matrix.ofMeasurableEquiv (Fin p) (Fin q) ℝ).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        (hm1.eval_matrix (i := i) (j := k)).mul (hfX.eval_matrix (i := k) (j := j)))

/-- Pushing `stdGaussianMatrix p d` ($p \le d$) forward under $G \mapsto L(G G^\top)^{-1} G$
gives `haarOrthonormalRowsMeasure hp`. -/
private lemma map_cholesky_inv_mul_stdGaussianMatrix {p d : ℕ} (hp : p ≤ d) :
    (stdGaussianMatrix p d).map
        (fun G : Matrix (Fin p) (Fin d) ℝ ↦ (choleskyMatOrOne (gramSym G))⁻¹ * G) =
      haarOrthonormalRowsMeasure hp := by
  have hm_phi : Measurable (fun G : Matrix (Fin p) (Fin d) ℝ ↦
      (choleskyMatOrOne (gramSym G))⁻¹ * G) :=
    measurable_matMul_choleskyInv (measurable_gramSym p d) measurable_id
  have : IsProbabilityMeasure ((stdGaussianMatrix p d).map
      (fun G : Matrix (Fin p) (Fin d) ℝ ↦ (choleskyMatOrOne (gramSym G))⁻¹ * G)) :=
    (Measure.isProbabilityMeasure_map_iff hm_phi.aemeasurable).mpr inferInstance
  refine eq_haarOrthonormalRowsMeasure_of_mul_right_invariant hp _ ?_ ?_
  · have hset : MeasurableSet {U : Matrix (Fin p) (Fin d) ℝ | U * Uᵀ = 1} :=
      (isClosed_singleton.preimage
        (continuous_id.matrix_mul continuous_id.matrix_transpose)).measurableSet
    rw [ae_map_iff hm_phi.aemeasurable hset]
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hp] with G hG
    have hG' : ((gramSym G : SymMat p) : Matrix (Fin p) (Fin p) ℝ).PosDef := by
      simpa [coe_gramSym] using hG
    have hL : choleskyMatOrOne (gramSym G) * (choleskyMatOrOne (gramSym G))ᵀ = G * Gᵀ := by
      simpa [coe_gramSym] using choleskyMatOrOne_mul_transpose (W := gramSym G) hG'
    have hunit : IsUnit (choleskyMatOrOne (gramSym G)).det :=
      isUnit_iff_ne_zero.mpr (det_choleskyMatOrOne_pos (W := gramSym G) hG').ne'
    calc (choleskyMatOrOne (gramSym G))⁻¹ * G * ((choleskyMatOrOne (gramSym G))⁻¹ * G)ᵀ
        = (choleskyMatOrOne (gramSym G))⁻¹ * (G * Gᵀ) * ((choleskyMatOrOne (gramSym G))⁻¹)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (choleskyMatOrOne (gramSym G))⁻¹ *
            (choleskyMatOrOne (gramSym G) * (choleskyMatOrOne (gramSym G))ᵀ) *
            ((choleskyMatOrOne (gramSym G))ᵀ)⁻¹ := by
          rw [hL, Matrix.transpose_nonsing_inv]
      _ = ((choleskyMatOrOne (gramSym G))⁻¹ * choleskyMatOrOne (gramSym G)) *
            ((choleskyMatOrOne (gramSym G))ᵀ * ((choleskyMatOrOne (gramSym G))ᵀ)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ (by simpa using hunit),
            Matrix.mul_one]
  · intro R
    have hmR : Measurable (fun U : Matrix (Fin p) (Fin d) ℝ ↦
        U * (R : Matrix (Fin d) (Fin d) ℝ)) :=
      (continuous_id.matrix_mul continuous_const).measurable
    have hRorth : (R : Matrix (Fin d) (Fin d) ℝ)ᵀ * (R : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2
    have hRorth' : (R : Matrix (Fin d) (Fin d) ℝ) * (R : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).mp R.2
    have hmpR := measurePreserving_mul_right_stdGaussianMatrix (m := p) hRorth
    rw [Measure.map_map hmR hm_phi]
    have hcomp : (fun U : Matrix (Fin p) (Fin d) ℝ ↦ U * (R : Matrix (Fin d) (Fin d) ℝ)) ∘
        (fun G : Matrix (Fin p) (Fin d) ℝ ↦ (choleskyMatOrOne (gramSym G))⁻¹ * G) =
        (fun G : Matrix (Fin p) (Fin d) ℝ ↦ (choleskyMatOrOne (gramSym G))⁻¹ * G) ∘
        (fun G : Matrix (Fin p) (Fin d) ℝ ↦ G * (R : Matrix (Fin d) (Fin d) ℝ)) := by
      funext G
      simp only [Function.comp_apply, Matrix.mul_assoc]
      congr 2
      have hgram : gramSym (G * (R : Matrix (Fin d) (Fin d) ℝ)) = gramSym G := by
        refine Subtype.ext ?_
        simp only [coe_gramSym, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (R : Matrix (Fin d) (Fin d) ℝ), hRorth', Matrix.one_mul]
      rw [hgram]
    rw [hcomp, ← Measure.map_map hm_phi hmpR.measurable, hmpR.map_eq]

private lemma map_topLeft_and_remGram_stdGaussianMatrix {p q d : ℕ} (hpd : p + q ≤ d) :
    (stdGaussianMatrix p d).map (fun G : Matrix (Fin p) (Fin d) ℝ ↦
        (topLeftBlock le_rfl (by omega : q ≤ d) G,
          gramSym (G.submatrix id (fun j : Fin (d - q) ↦ ⟨q + j.1, by omega⟩)))) =
      (stdGaussianMatrix p q).prod
        (nonsingularWishartMeasure (p := p) ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  have hqd : q + (d - q) = d := Nat.add_sub_cancel' (by omega)
  let e : Fin (q + (d - q)) ≃ Fin d := finCongr hqd
  have hmp_tr1 : MeasurePreserving Matrix.transpose (stdGaussianMatrix p d)
      (stdGaussianMatrix d p) :=
    ⟨continuous_id.matrix_transpose.measurable, map_transpose_stdGaussianMatrix p d⟩
  have hmp_reidx : MeasurePreserving
      (fun H : Matrix (Fin d) (Fin p) ℝ ↦ H.submatrix e id)
      (stdGaussianMatrix d p) (stdGaussianMatrix (q + (d - q)) p) := by
    refine ⟨(continuous_id.matrix_submatrix e id).measurable, ?_⟩
    let Q : Matrix (Fin d) (Fin (q + (d - q))) ℝ :=
      Matrix.of fun k i ↦ if e i = k then 1 else 0
    have hQ : Qᵀ * Q = 1 := by
      ext i j
      simp only [Q, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (e i)]
      · simp [e.injective.eq_iff, eq_comm]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfn : (fun H : Matrix (Fin d) (Fin p) ℝ ↦ H.submatrix e id) = fun H ↦ Qᵀ * H := by
      funext H; ext i j
      simp only [Q, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (e i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfn]
    exact (measurePreserving_transpose_mul_stdGaussianMatrix (n := p) hQ).map_eq
  have hmp_split := measurePreserving_splitRows_stdGaussianMatrix q (d - q) p
  have hmp_tr_prod : MeasurePreserving
      (Prod.map (Matrix.transpose : Matrix (Fin q) (Fin p) ℝ → Matrix (Fin p) (Fin q) ℝ)
        (fun Y : Matrix (Fin (d - q)) (Fin p) ℝ ↦ gramSym Yᵀ))
      ((stdGaussianMatrix q p).prod (stdGaussianMatrix (d - q) p))
      ((stdGaussianMatrix p q).prod
        (nonsingularWishartMeasure (p := p) ((d - q : ℕ) : ℝ)
          (1 : Matrix (Fin p) (Fin p) ℝ))) := by
    have h1 : MeasurePreserving Matrix.transpose (stdGaussianMatrix q p)
        (stdGaussianMatrix p q) :=
      ⟨continuous_id.matrix_transpose.measurable, map_transpose_stdGaussianMatrix q p⟩
    have h2 : MeasurePreserving (fun Y : Matrix (Fin (d - q)) (Fin p) ℝ ↦ gramSym Yᵀ)
        (stdGaussianMatrix (d - q) p)
        (nonsingularWishartMeasure (p := p) ((d - q : ℕ) : ℝ)
          (1 : Matrix (Fin p) (Fin p) ℝ)) := by
      have h2a : MeasurePreserving Matrix.transpose (stdGaussianMatrix (d - q) p)
          (stdGaussianMatrix p (d - q)) :=
        ⟨continuous_id.matrix_transpose.measurable, map_transpose_stdGaussianMatrix (d - q) p⟩
      have h2b : MeasurePreserving (gramSym (k := p) (n := d - q))
          (stdGaussianMatrix p (d - q))
          (nonsingularWishartMeasure (p := p) ((d - q : ℕ) : ℝ)
            (1 : Matrix (Fin p) (Fin p) ℝ)) :=
        ⟨measurable_gramSym p (d - q),
          map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (by omega)⟩
      exact h2b.comp h2a
    exact h1.prod h2
  have hcomp := ((hmp_tr_prod.comp hmp_split).comp hmp_reidx).comp hmp_tr1
  have hfun : (Prod.map (Matrix.transpose : Matrix (Fin q) (Fin p) ℝ → Matrix (Fin p) (Fin q) ℝ)
        (fun Y : Matrix (Fin (d - q)) (Fin p) ℝ ↦ gramSym Yᵀ)) ∘
      (fun G : Matrix (Fin (q + (d - q))) (Fin p) ℝ ↦
        (G.submatrix (Fin.castAdd (d - q)) id, G.submatrix (Fin.natAdd q) id)) ∘
      (fun H : Matrix (Fin d) (Fin p) ℝ ↦ H.submatrix e id) ∘ Matrix.transpose =
      fun G : Matrix (Fin p) (Fin d) ℝ ↦
        (topLeftBlock le_rfl (by omega : q ≤ d) G,
          gramSym (G.submatrix id (fun j : Fin (d - q) ↦ ⟨q + j.1, by omega⟩))) := by
    funext G
    refine Prod.ext ?_ ?_
    · ext i j; rfl
    · refine Subtype.ext ?_
      ext i j
      simp only [Function.comp_apply, Prod.map_apply, coe_gramSym, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      rfl
  rw [← hfun]
  exact hcomp.map_eq

private lemma gramSym_eq_add_splitCols {p q d : ℕ} (hq : q ≤ d) (G : Matrix (Fin p) (Fin d) ℝ) :
    gramSym G =
      gramSym (topLeftBlock le_rfl hq G) +
        gramSym (G.submatrix id (fun j : Fin (d - q) ↦ ⟨q + j.1, by omega⟩)) := by
  refine Subtype.ext ?_
  have hqd : q + (d - q) = d := Nat.add_sub_cancel' hq
  let e : Fin (q + (d - q)) ≃ Fin d := finCongr hqd
  ext i j
  simp only [Submodule.coe_add, coe_gramSym, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, topLeftBlock_apply, Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  rfl

private lemma haarSubmatrixMeasure_eq_map_cholesky {p q d : ℕ} (hpd : p + q ≤ d) :
    haarSubmatrixMeasure (by omega : p ≤ d) (by omega : q ≤ d) =
      ((stdGaussianMatrix p q).prod
        (nonsingularWishartMeasure (p := p) ((d - q : ℕ) : ℝ)
          (1 : Matrix (Fin p) (Fin p) ℝ))).map
        (fun pXB : Matrix (Fin p) (Fin q) ℝ × SymMat p ↦
          (choleskyMatOrOne (gramSym pXB.1 + pXB.2))⁻¹ * pXB.1) := by
  have hp : p ≤ d := by omega
  have hq : q ≤ d := by omega
  rw [← map_topLeftBlock_haarOrthonormalRowsMeasure hp hq,
    ← map_cholesky_inv_mul_stdGaussianMatrix hp]
  have hm_phi : Measurable (fun G : Matrix (Fin p) (Fin d) ℝ ↦
      (choleskyMatOrOne (gramSym G))⁻¹ * G) :=
    measurable_matMul_choleskyInv (measurable_gramSym p d) measurable_id
  have hm_psi : Measurable (fun pXB : Matrix (Fin p) (Fin q) ℝ × SymMat p ↦
      (choleskyMatOrOne (gramSym pXB.1 + pXB.2))⁻¹ * pXB.1) :=
    measurable_matMul_choleskyInv
      (((measurable_gramSym p q).comp measurable_fst).add measurable_snd) measurable_fst
  have hm_split : Measurable (fun G : Matrix (Fin p) (Fin d) ℝ ↦
      (topLeftBlock le_rfl hq G,
        gramSym (G.submatrix id (fun j : Fin (d - q) ↦ ⟨q + j.1, by omega⟩)))) :=
    (measurable_topLeftBlock le_rfl hq).prodMk
      ((measurable_gramSym p (d - q)).comp
        (continuous_id.matrix_submatrix id _).measurable)
  rw [← map_topLeft_and_remGram_stdGaussianMatrix hpd,
    Measure.map_map (measurable_topLeftBlock le_rfl hq) hm_phi,
    Measure.map_map hm_psi hm_split]
  congr 1
  funext G
  ext i j
  simp only [Function.comp_apply, topLeftBlock_apply, Matrix.mul_apply, Fin.castLE_rfl, id_eq]
  rw [gramSym_eq_add_splitCols hq G]

/-- Real-valued probability density of the top-left $p \times q$ block $\hat{Z}$ of a Haar
orthogonal matrix $Q \in O(d)$ (for $p + q \le d$). -/
def haarSubmatrixPDFReal (p q d : ℕ) (Z : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  @ite _ ((1 - Z * Zᵀ).PosDef) (Classical.propDecidable _)
    (multivariateGamma p ((d : ℝ) / 2) /
        (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) *
          multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) *
      (1 - Z * Zᵀ).det ^ (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2)))
    0

/-- Definitional unfolding of `haarSubmatrixPDFReal` when `1 - Z * Zᵀ` is positive definite. -/
theorem haarSubmatrixPDFReal_of_posDef {p q d : ℕ} {Z : Matrix (Fin p) (Fin q) ℝ}
    (hZ : (1 - Z * Zᵀ).PosDef) :
    haarSubmatrixPDFReal p q d Z =
      multivariateGamma p ((d : ℝ) / 2) /
          (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) *
            multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) *
        (1 - Z * Zᵀ).det ^ (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2)) := by
  classical
  simp [haarSubmatrixPDFReal, hZ]

/-- Evaluation of `haarSubmatrixPDFReal` outside the positive-definite locus. -/
@[simp]
theorem haarSubmatrixPDFReal_of_not_posDef {p q d : ℕ} {Z : Matrix (Fin p) (Fin q) ℝ}
    (hZ : ¬ (1 - Z * Zᵀ).PosDef) :
    haarSubmatrixPDFReal p q d Z = 0 := by
  classical
  simp [haarSubmatrixPDFReal, hZ]

/-- `ℝ≥0∞`-valued density `haarSubmatrixPDF`. -/
def haarSubmatrixPDF (p q d : ℕ) (Z : Matrix (Fin p) (Fin q) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (haarSubmatrixPDFReal p q d Z)

/-- Definitional unfolding of `haarSubmatrixPDF`. -/
theorem haarSubmatrixPDF_def (p q d : ℕ) (Z : Matrix (Fin p) (Fin q) ℝ) :
    haarSubmatrixPDF p q d Z = ENNReal.ofReal (haarSubmatrixPDFReal p q d Z) := rfl

@[simp]
theorem haarSubmatrixPDF_of_not_posDef {p q d : ℕ} {Z : Matrix (Fin p) (Fin q) ℝ}
    (hZ : ¬ (1 - Z * Zᵀ).PosDef) :
    haarSubmatrixPDF p q d Z = 0 := by
  simp [haarSubmatrixPDF, hZ]

theorem haarSubmatrixPDFReal_nonneg {p q d : ℕ} (hpd : p + q ≤ d)
    (Z : Matrix (Fin p) (Fin q) ℝ) : 0 ≤ haarSubmatrixPDFReal p q d Z := by
  classical
  by_cases hZ : (1 - Z * Zᵀ).PosDef
  · have hk1 : ((p : ℝ) - 1) / 2 < (d : ℝ) / 2 := by
      have : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : p ≤ d)
      linarith
    have hk2 : ((p : ℝ) - 1) / 2 < ((d - q : ℕ) : ℝ) / 2 := by
      have : (p : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ d - q)
      linarith
    have h1 : 0 < multivariateGamma p ((d : ℝ) / 2) := multivariateGamma_pos hk1
    have h2 : 0 < multivariateGamma p (((d - q : ℕ) : ℝ) / 2) := multivariateGamma_pos hk2
    have h3 : 0 < (1 - Z * Zᵀ).det := hZ.det_pos
    rw [haarSubmatrixPDFReal_of_posDef hZ]
    positivity
  · rw [haarSubmatrixPDFReal_of_not_posDef hZ]

@[fun_prop]
theorem measurable_haarSubmatrixPDFReal (p q d : ℕ) :
    Measurable (haarSubmatrixPDFReal p q d) := by
  classical
  have hsub_meas : Measurable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦
      (1 : Matrix (Fin p) (Fin p) ℝ) - Z * Zᵀ) :=
    (continuous_const.sub (continuous_id.matrix_mul continuous_id.matrix_transpose)).measurable
  have hdet_meas : Measurable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦
      ((1 : Matrix (Fin p) (Fin p) ℝ) - Z * Zᵀ).det) :=
    (Continuous.matrix_det continuous_id).measurable.comp hsub_meas
  have hset : MeasurableSet {Z : Matrix (Fin p) (Fin q) ℝ | (1 - Z * Zᵀ).PosDef} :=
    hsub_meas measurableSet_setOfPred_posDef
  unfold haarSubmatrixPDFReal
  refine Measurable.ite hset ?_ measurable_const
  exact measurable_const.mul (hdet_meas.pow_const _)

@[fun_prop]
theorem measurable_haarSubmatrixPDF (p q d : ℕ) :
    Measurable (haarSubmatrixPDF p q d) :=
  (measurable_haarSubmatrixPDFReal p q d).ennreal_ofReal

private def mulLeftMatLin {p q : ℕ} (L : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ where
  toFun Z := L * Z
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

private lemma det_mulLeftMatLin {p q : ℕ} (L : Matrix (Fin p) (Fin p) ℝ) :
    LinearMap.det (mulLeftMatLin (q := q) L) = L.det ^ q := by
  let b : Module.Basis (Fin p × Fin q) ℝ (Matrix (Fin p) (Fin q) ℝ) :=
    Matrix.stdBasis ℝ (Fin p) (Fin q)
  have hrepr (M : Matrix (Fin p) (Fin q) ℝ) (i : Fin p) (j : Fin q) :
      b.repr M (i, j) = M i j := by
    change ((Matrix.stdBasis ℝ (Fin p) (Fin q)).repr M) (i, j) = M i j
    simp [Matrix.stdBasis]
  have hb_mat : LinearMap.toMatrix b b (mulLeftMatLin (q := q) L) =
      Matrix.blockDiagonal (fun _ : Fin q ↦ L) := by
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    rw [LinearMap.toMatrix_apply, hrepr]
    simp only [b, Matrix.stdBasis_eq_single, mulLeftMatLin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.single_apply]
    by_cases hj : j1 = j2
    · subst hj
      simp only [↓reduceIte, and_true]
      rw [Finset.sum_eq_single i2]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hj, Ne.symm hj]
  rw [← LinearMap.det_toMatrix b, hb_mat, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private lemma lintegral_volume_matrix_mul_left {p q : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L.det ≠ 0) {f : Matrix (Fin p) (Fin q) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X : Matrix (Fin p) (Fin q) ℝ, f X =
      ENNReal.ofReal (|L.det| ^ q) * ∫⁻ Z : Matrix (Fin p) (Fin q) ℝ, f (L * Z) := by
  let e : Matrix (Fin p) (Fin q) ℝ ≃ₗ[ℝ] (Fin p × Fin q → ℝ) :=
    { toFun := fun M rc ↦ M rc.1 rc.2
      invFun := fun v i j ↦ v (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he_symm_meas : Measurable (e.symm : (Fin p × Fin q → ℝ) → Matrix (Fin p) (Fin q) ℝ) := by
    change Measurable (Matrix.ofMeasurableEquiv (Fin p) (Fin q) ℝ ∘
      fun v : Fin p × Fin q → ℝ ↦ fun i j ↦ v (i, j))
    exact (Matrix.ofMeasurableEquiv (Fin p) (Fin q) ℝ).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j))
  have he_symm_mp :
      MeasurePreserving e.symm volume (volume : Measure (Matrix (Fin p) (Fin q) ℝ)) := by
    let e2 : (Fin p × Fin q) ≃ (Σ _ : Fin p, Fin q) := (Equiv.sigmaEquivProd (Fin p) (Fin q)).symm
    have h1 := measurePreserving_piCongrLeft
      (fun _ : (Σ _ : Fin p, Fin q) ↦ (volume : Measure ℝ)) e2
    have h2 := TauCeti.measurePreserving_piCurry
      (fun _ : Fin p ↦ fun _ : Fin q ↦ (volume : Measure ℝ))
    have h3 := Matrix.volume_preserving_ofMeasurableEquiv (Fin p) (Fin q) ℝ
    simp only [volume_pi] at h3
    refine ((h3.comp h2).comp h1).congr he_symm_meas (ae_of_all _ fun v ↦ ?_)
    ext i j
    simp only [Function.comp_apply, Matrix.ofMeasurableEquiv_apply, MeasurableEquiv.coe_piCurry, e2]
    rfl
  let T : (Fin p × Fin q → ℝ) →ₗ[ℝ] (Fin p × Fin q → ℝ) :=
    e.toLinearMap.comp ((mulLeftMatLin (q := q) L).comp e.symm.toLinearMap)
  have hTdet : LinearMap.det T = L.det ^ q := by
    rw [LinearMap.det_conj, det_mulLeftMatLin]
  have hTne : LinearMap.det T ≠ 0 := by rw [hTdet]; exact pow_ne_zero q hL
  have hmapT := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (Fin p × Fin q → ℝ))) hTne
  have hT_meas : Measurable T := T.continuous_of_finiteDimensional.measurable
  have hfe_meas : Measurable (fun v : Fin p × Fin q → ℝ ↦ f (e.symm v)) := hf.comp he_symm_meas
  have h1 : ∫⁻ v : Fin p × Fin q → ℝ, f (e.symm (T v)) =
      ENNReal.ofReal |(L.det ^ q)⁻¹| * ∫⁻ v : Fin p × Fin q → ℝ, f (e.symm v) := by
    rw [← lintegral_map hfe_meas hT_meas, hmapT, lintegral_smul_measure, smul_eq_mul, hTdet]
  have hpos : 0 < |L.det| ^ q := pow_pos (abs_pos.mpr hL) q
  have hmul : ENNReal.ofReal (|L.det| ^ q) * ENNReal.ofReal |(L.det ^ q)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul hpos.le, abs_inv, abs_pow, mul_inv_cancel₀ hpos.ne',
      ENNReal.ofReal_one]
  have h2 : ∫⁻ v : Fin p × Fin q → ℝ, f (e.symm v) =
      ENNReal.ofReal (|L.det| ^ q) * ∫⁻ v : Fin p × Fin q → ℝ, f (e.symm (T v)) := by
    rw [h1, ← mul_assoc, hmul, one_mul]
  have hL_eq : ∫⁻ X : Matrix (Fin p) (Fin q) ℝ, f X = ∫⁻ v, f (e.symm v) := by
    rw [← he_symm_mp.map_eq, lintegral_map hf he_symm_mp.measurable]
  have hR_eq : ∫⁻ Z : Matrix (Fin p) (Fin q) ℝ, f (L * Z) = ∫⁻ v, f (e.symm (T v)) := by
    have hfm : Measurable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ f (L * Z)) :=
      hf.comp (continuous_const.matrix_mul continuous_id).measurable
    rw [← he_symm_mp.map_eq, lintegral_map hfm he_symm_mp.measurable]
    refine lintegral_congr fun v ↦ ?_
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  rw [hL_eq, hR_eq, h2]

private lemma joint_density_factorization {p q d : ℕ} (hpd : p + q ≤ d)
    {W : SymMat p} (hW : (W : Matrix (Fin p) (Fin p) ℝ).PosDef)
    (Z : Matrix (Fin p) (Fin q) ℝ) :
    let L := choleskyMatOrOne W
    let X := L * Z
    let B : SymMat p := W - gramSym X
    ENNReal.ofReal (|L.det| ^ q) *
        (matrixNormalPDF 0 (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) X *
          nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ) B) =
      nonsingularWishartPDF (d : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ) W *
        haarSubmatrixPDF p q d Z := by
  intro L X B
  have hL_mul : L * Lᵀ = (W : Matrix (Fin p) (Fin p) ℝ) := choleskyMatOrOne_mul_transpose hW
  have hL_det_pos : 0 < L.det := det_choleskyMatOrOne_pos hW
  have hL_det_sq : L.det ^ 2 = (W : Matrix (Fin p) (Fin p) ℝ).det := det_choleskyMatOrOne_sq hW
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_det_pos.ne'
  have hB_val : (B : Matrix (Fin p) (Fin p) ℝ) = (W : Matrix (Fin p) (Fin p) ℝ) - X * Xᵀ := by
    simp only [B, Submodule.coe_sub, coe_gramSym]
  have hB_coe : (B : Matrix (Fin p) (Fin p) ℝ) = L * (1 - Z * Zᵀ) * Lᵀ := by
    rw [hB_val]
    simp only [X, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL_mul,
      Matrix.mul_assoc]
  have hB_posDef_iff : (B : Matrix (Fin p) (Fin p) ℝ).PosDef ↔ (1 - Z * Zᵀ).PosDef := by
    rw [hB_coe]
    have hL_isUnit : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr hL_unit
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, star_eq_conjTranspose] using
      hL_isUnit.posDef_star_right_conjugate_iff (x := 1 - Z * Zᵀ)
  by_cases hZ : (1 - Z * Zᵀ).PosDef
  · have hB_pd : (B : Matrix (Fin p) (Fin p) ℝ).PosDef := hB_posDef_iff.mpr hZ
    have hd_gt : ((p : ℝ) - 1) / 2 < (d : ℝ) / 2 := by
      have : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : p ≤ d)
      linarith
    have hdq_gt : ((p : ℝ) - 1) / 2 < ((d - q : ℕ) : ℝ) / 2 := by
      have : (p : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ d - q)
      linarith
    have hG1 : 0 < multivariateGamma p ((d : ℝ) / 2) := multivariateGamma_pos hd_gt
    have hG2 : 0 < multivariateGamma p (((d - q : ℕ) : ℝ) / 2) := multivariateGamma_pos hdq_gt
    have hWdet_pos : 0 < (W : Matrix (Fin p) (Fin p) ℝ).det := hW.det_pos
    have hZdet_pos : 0 < (1 - Z * Zᵀ).det := hZ.det_pos
    have hBdet : (B : Matrix (Fin p) (Fin p) ℝ).det =
        (W : Matrix (Fin p) (Fin p) ℝ).det * (1 - Z * Zᵀ).det := by
      rw [hB_coe, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc L.det * (1 - Z * Zᵀ).det * L.det = L.det ^ 2 * (1 - Z * Zᵀ).det := by ring
        _ = (W : Matrix (Fin p) (Fin p) ℝ).det * (1 - Z * Zᵀ).det := by rw [hL_det_sq]
    have htr : (Xᵀ * X).trace + (B : Matrix (Fin p) (Fin p) ℝ).trace =
        (W : Matrix (Fin p) (Fin p) ℝ).trace := by
      have h1 : (Xᵀ * X).trace = (X * Xᵀ).trace := Matrix.trace_mul_comm Xᵀ X
      rw [hB_val, h1, Matrix.trace_sub]
      ring
    have hLpow : |L.det| ^ q = (W : Matrix (Fin p) (Fin p) ℝ).det ^ ((q : ℝ) / 2) := by
      rw [abs_of_pos hL_det_pos, det_choleskyMatOrOne_eq_sqrt hW, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul hWdet_pos.le]
      congr 1; ring
    have hdq_cast : ((d - q : ℕ) : ℝ) = (d : ℝ) - (q : ℝ) := Nat.cast_sub (by omega)
    have hinv1p : ((1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = 1 := by simp
    have hinv1q : ((1 : Matrix (Fin q) (Fin q) ℝ))⁻¹ = 1 := by simp
    rw [matrixNormalPDF_eq_ofReal]
    dsimp only
    rw [matrixNormalPDFReal_of_posDef 0 X Matrix.PosDef.one Matrix.PosDef.one,
      nonsingularWishartPDF_of_posDef _ _ hB_pd,
      nonsingularWishartPDF_of_posDef _ _ hW,
      haarSubmatrixPDF, haarSubmatrixPDFReal, ite_eq_left hZ]
    have hnn_mn : 0 ≤ (2 * Real.pi) ^ (-((Fintype.card (Fin p) : ℝ) * Fintype.card (Fin q)) / 2) *
        (1 : Matrix (Fin p) (Fin p) ℝ).det ^ (-(Fintype.card (Fin q) : ℝ) / 2) *
        (1 : Matrix (Fin q) (Fin q) ℝ).det ^ (-(Fintype.card (Fin p) : ℝ) / 2) *
        Real.exp (-((1 : Matrix (Fin q) (Fin q) ℝ)⁻¹ * (X - 0)ᵀ *
          (1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ * (X - 0)).trace / 2) := by
      simp only [Matrix.det_one, Real.one_rpow, mul_one]
      positivity
    have hnn_W : 0 ≤ (W : Matrix (Fin p) (Fin p) ℝ).det ^ (((d : ℝ) - (p : ℝ) - 1) / 2) *
        Real.exp (-((1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ * (W : Matrix (Fin p) (Fin p) ℝ)).trace / 2) /
        ((2 : ℝ) ^ ((d : ℝ) * (p : ℝ) / 2) * (1 : Matrix (Fin p) (Fin p) ℝ).det ^ ((d : ℝ) / 2) *
          multivariateGamma p ((d : ℝ) / 2)) := by
      simp only [Matrix.det_one, Real.one_rpow, mul_one]
      positivity
    rw [← ENNReal.ofReal_mul hnn_mn, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hnn_W]
    congr 1
    simp only [Fintype.card_fin, Matrix.det_one, hinv1p, hinv1q, Matrix.one_mul, Matrix.mul_one,
      sub_zero, Real.one_rpow, mul_one]
    rw [hLpow, hBdet, Real.mul_rpow hWdet_pos.le hZdet_pos.le]
    have hexp_prod : Real.exp (-((Xᵀ * X).trace / 2)) *
        Real.exp (-((B : Matrix (Fin p) (Fin p) ℝ).trace / 2)) =
        Real.exp (-((W : Matrix (Fin p) (Fin p) ℝ).trace / 2)) := by
      rw [← Real.exp_add]
      congr 1
      linarith [htr]
    have h2pi : (2 * Real.pi) ^ (-((p : ℝ) * (q : ℝ) / 2)) =
        ((2 : ℝ) ^ (((p : ℝ) * (q : ℝ)) / 2) * Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2))⁻¹ := by
      rw [← Real.mul_rpow (by positivity) Real.pi_pos.le, ← Real.rpow_neg (by positivity)]
    have h2pow : (2 : ℝ) ^ (((d - q : ℕ) : ℝ) * (p : ℝ) / 2) *
        (2 : ℝ) ^ (((p : ℝ) * (q : ℝ)) / 2) = (2 : ℝ) ^ ((d : ℝ) * (p : ℝ) / 2) := by
      rw [← Real.rpow_add two_pos, hdq_cast]
      congr 1; ring
    have hWpow : (W : Matrix (Fin p) (Fin p) ℝ).det ^ ((q : ℝ) / 2) *
        (W : Matrix (Fin p) (Fin p) ℝ).det ^ ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) =
        (W : Matrix (Fin p) (Fin p) ℝ).det ^ (((d : ℝ) - (p : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hWdet_pos, hdq_cast]
      congr 1; ring
    have hpi_ne : Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have h2q_ne : (2 : ℝ) ^ (((p : ℝ) * (q : ℝ)) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos two_pos _).ne'
    have h2dq_ne : (2 : ℝ) ^ (((d - q : ℕ) : ℝ) * (p : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos two_pos _).ne'
    have h2d_ne : (2 : ℝ) ^ ((d : ℝ) * (p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hneg_div (x : ℝ) : -x / 2 = -(x / 2) := neg_div 2 x
    simp_rw [hneg_div]
    rw [h2pi]
    field_simp [hG1.ne', hG2.ne', hpi_ne, h2q_ne, h2dq_ne, h2d_ne]
    calc (W : Matrix (Fin p) (Fin p) ℝ).det ^ ((q : ℝ) / 2) *
          Real.exp (-((Xᵀ * X).trace / 2)) *
          (W : Matrix (Fin p) (Fin p) ℝ).det ^ ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
          Real.exp (-((B : Matrix (Fin p) (Fin p) ℝ).trace / 2)) *
          (2 : ℝ) ^ ((p : ℝ) * (d : ℝ) / 2)
        = ((W : Matrix (Fin p) (Fin p) ℝ).det ^ ((q : ℝ) / 2) *
            (W : Matrix (Fin p) (Fin p) ℝ).det ^ ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2)) *
          (Real.exp (-((Xᵀ * X).trace / 2)) *
            Real.exp (-((B : Matrix (Fin p) (Fin p) ℝ).trace / 2))) *
          (2 : ℝ) ^ ((d : ℝ) * (p : ℝ) / 2) := by rw [mul_comm (p : ℝ) (d : ℝ)]; ring
      _ = (W : Matrix (Fin p) (Fin p) ℝ).det ^ (((d : ℝ) - (p : ℝ) - 1) / 2) *
          Real.exp (-((W : Matrix (Fin p) (Fin p) ℝ).trace / 2)) *
          ((2 : ℝ) ^ (((d - q : ℕ) : ℝ) * (p : ℝ) / 2) *
            (2 : ℝ) ^ (((p : ℝ) * (q : ℝ)) / 2)) := by rw [hWpow, hexp_prod, ← h2pow]
      _ = (2 : ℝ) ^ ((q : ℝ) * (p : ℝ) / 2) *
          (2 : ℝ) ^ ((p : ℝ) * ((d - q : ℕ) : ℝ) / 2) *
          (W : Matrix (Fin p) (Fin p) ℝ).det ^ (((d : ℝ) - (p : ℝ) - 1) / 2) *
          Real.exp (-((W : Matrix (Fin p) (Fin p) ℝ).trace / 2)) := by
          rw [mul_comm (p : ℝ) (q : ℝ), mul_comm ((d - q : ℕ) : ℝ) (p : ℝ)]; ring
  · have hB_npd : ¬ (B : Matrix (Fin p) (Fin p) ℝ).PosDef := mt hB_posDef_iff.mp hZ
    rw [nonsingularWishartPDF_of_not_posDef _ _ hB_npd, mul_zero, mul_zero,
      haarSubmatrixPDF, haarSubmatrixPDFReal, ite_eq_right hZ, ENNReal.ofReal_zero, mul_zero]

/-- **Exact density of `haarSubmatrixMeasure` for $p + q \le d$**:
the top-left $p \times q$ block $\hat{Z}$ of a Haar orthogonal $d \times d$ matrix has density
`haarSubmatrixPDF p q d` with respect to product Lebesgue measure on `Matrix (Fin p) (Fin q) ℝ`. -/
theorem haarSubmatrixMeasure_eq_withDensity {p q d : ℕ} (hpd : p + q ≤ d) :
    haarSubmatrixMeasure (by omega : p ≤ d) (by omega : q ≤ d) =
      (volume : Measure (Matrix (Fin p) (Fin q) ℝ)).withDensity (haarSubmatrixPDF p q d) := by
  have hdq : (p : ℝ) - 1 < ((d - q : ℕ) : ℝ) := by
    have : (p : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ d - q)
    linarith
  have hd_gt : (p : ℝ) - 1 < (d : ℝ) := by
    have : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : p ≤ d)
    linarith
  let μX := stdGaussianMatrix p q
  let μB := nonsingularWishartMeasure (p := p) ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
  let μW := nonsingularWishartMeasure (p := p) (d : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
  have hprobB : IsProbabilityMeasure μB :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hdq
  have hprobW : IsProbabilityMeasure μW :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hd_gt
  have hμX : μX = (volume : Measure (Matrix (Fin p) (Fin q) ℝ)).withDensity
      (matrixNormalPDF 0 (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ)) := by
    simpa [μX, stdGaussianMatrix_def] using
      matrixNormalMeasure_eq_withDensity (0 : Matrix (Fin p) (Fin q) ℝ)
        Matrix.PosDef.one Matrix.PosDef.one
  have hμB : μB = (symmetricLebesgue p).withDensity
      (nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)) :=
    nonsingularWishartMeasure_of_posDef Matrix.PosDef.one hdq
  have hμW : μW = (symmetricLebesgue p).withDensity
      (nonsingularWishartPDF (d : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)) :=
    nonsingularWishartMeasure_of_posDef Matrix.PosDef.one hd_gt
  rw [haarSubmatrixMeasure_eq_map_cholesky hpd]
  ext s hs
  have hm_psi : Measurable (fun pXB : Matrix (Fin p) (Fin q) ℝ × SymMat p ↦
      (choleskyMatOrOne (gramSym pXB.1 + pXB.2))⁻¹ * pXB.1) :=
    measurable_matMul_choleskyInv
      (((measurable_gramSym p q).comp measurable_fst).add measurable_snd) measurable_fst
  let g : Matrix (Fin p) (Fin q) ℝ → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hs
  have hL : ((μX.prod μB).map fun pXB ↦
      (choleskyMatOrOne (gramSym pXB.1 + pXB.2))⁻¹ * pXB.1) s =
      ∫⁻ pXB, g ((choleskyMatOrOne (gramSym pXB.1 + pXB.2))⁻¹ * pXB.1) ∂(μX.prod μB) := by
    rw [Measure.map_apply hm_psi hs, ← lintegral_indicator_one (hm_psi hs)]
    rfl
  rw [hL, withDensity_apply _ hs, ← lintegral_indicator hs]
  have hR_ind : ∫⁻ Z, s.indicator (haarSubmatrixPDF p q d) Z =
      ∫⁻ Z, g Z * haarSubmatrixPDF p q d Z := by
    refine lintegral_congr fun Z ↦ ?_
    by_cases hZs : Z ∈ s <;> simp [g, hZs]
  rw [hR_ind]
  have hprod_meas : Measurable (fun pXB : Matrix (Fin p) (Fin q) ℝ × SymMat p ↦
      g ((choleskyMatOrOne (gramSym pXB.1 + pXB.2))⁻¹ * pXB.1)) := hg.comp hm_psi
  rw [lintegral_prod _ hprod_meas.aemeasurable]
  have hshift (X : Matrix (Fin p) (Fin q) ℝ) :
      ∫⁻ B, g ((choleskyMatOrOne (gramSym X + B))⁻¹ * X) ∂μB =
        ∫⁻ W, g ((choleskyMatOrOne W)⁻¹ * X) *
          nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
            (W - gramSym X) ∂(symmetricLebesgue p) := by
    have hinner_meas : Measurable (fun W : SymMat p ↦ g ((choleskyMatOrOne W)⁻¹ * X)) :=
      hg.comp (measurable_matMul_choleskyInv measurable_id measurable_const)
    have hcomm : (fun B : SymMat p ↦ g ((choleskyMatOrOne (gramSym X + B))⁻¹ * X)) =
        fun B ↦ g ((choleskyMatOrOne (B + gramSym X))⁻¹ * X) := by
      funext B; rw [add_comm]
    have hdens_m : Measurable (fun W : SymMat p ↦
        nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
          (W - gramSym X)) :=
      (measurable_nonsingularWishartPDF _ _).comp (measurable_sub_const (gramSym X))
    rw [hcomm, ← lintegral_map hinner_meas (measurable_add_const (gramSym X)), hμB,
      Measure.map_add_right_withDensity (symmetricLebesgue p) _ (gramSym X),
      lintegral_withDensity_eq_lintegral_mul _ hdens_m hinner_meas]
    refine lintegral_congr fun W ↦ mul_comm _ _
  simp_rw [hshift]
  have hF_meas : Measurable (fun pXW : Matrix (Fin p) (Fin q) ℝ × SymMat p ↦
      matrixNormalPDF 0 (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) pXW.1 *
        (g ((choleskyMatOrOne pXW.2)⁻¹ * pXW.1) *
          nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
            (pXW.2 - gramSym pXW.1))) :=
    ((measurable_matrixNormalPDF _ _ _).comp measurable_fst).mul
      ((hg.comp (measurable_matMul_choleskyInv measurable_snd measurable_fst)).mul
        ((measurable_nonsingularWishartPDF _ _).comp
          (measurable_snd.sub ((measurable_gramSym p q).comp measurable_fst))))
  have hX_inner_meas : Measurable (fun X : Matrix (Fin p) (Fin q) ℝ ↦
      ∫⁻ W, g ((choleskyMatOrOne W)⁻¹ * X) *
        nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
          (W - gramSym X) ∂(symmetricLebesgue p)) :=
    ((hg.comp (measurable_matMul_choleskyInv measurable_snd measurable_fst)).mul
      ((measurable_nonsingularWishartPDF _ _).comp
        (measurable_snd.sub ((measurable_gramSym p q).comp measurable_fst)))).lintegral_prod_right'
  rw [hμX, lintegral_withDensity_eq_lintegral_mul _
    (measurable_matrixNormalPDF _ _ _) hX_inner_meas]
  simp only [Pi.mul_apply]
  have hpull : (∫⁻ X, matrixNormalPDF 0 (1 : Matrix (Fin p) (Fin p) ℝ)
          (1 : Matrix (Fin q) (Fin q) ℝ) X *
        ∫⁻ W, g ((choleskyMatOrOne W)⁻¹ * X) *
          nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
            (W - gramSym X) ∂(symmetricLebesgue p)) =
      ∫⁻ X, ∫⁻ W, matrixNormalPDF 0 (1 : Matrix (Fin p) (Fin p) ℝ)
            (1 : Matrix (Fin q) (Fin q) ℝ) X *
          (g ((choleskyMatOrOne W)⁻¹ * X) *
            nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
              (W - gramSym X)) ∂(symmetricLebesgue p) := by
    refine lintegral_congr fun X ↦ ?_
    have hX_m : Measurable (fun W : SymMat p ↦
        g ((choleskyMatOrOne W)⁻¹ * X) *
          nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
            (W - gramSym X)) :=
      (hg.comp (measurable_matMul_choleskyInv measurable_id measurable_const)).mul
        ((measurable_nonsingularWishartPDF _ _).comp (measurable_sub_const _))
    exact (lintegral_const_mul _ hX_m).symm
  rw [hpull, lintegral_lintegral_swap hF_meas.aemeasurable]
  have hW_step (W : SymMat p) :
      ∫⁻ X, matrixNormalPDF 0 (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) X *
          (g ((choleskyMatOrOne W)⁻¹ * X) *
            nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
              (W - gramSym X)) =
        nonsingularWishartPDF (d : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ) W *
          ∫⁻ Z, g Z * haarSubmatrixPDF p q d Z := by
    by_cases hW : (W : Matrix (Fin p) (Fin p) ℝ).PosDef
    · let L := choleskyMatOrOne W
      have hL_pos : 0 < L.det := det_choleskyMatOrOne_pos hW
      have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_pos.ne'
      have hfX_meas : Measurable (fun X : Matrix (Fin p) (Fin q) ℝ ↦
          matrixNormalPDF 0 (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) X *
            (g (L⁻¹ * X) *
              nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
                (W - gramSym X))) :=
        (measurable_matrixNormalPDF _ _ _).mul
          ((hg.comp (continuous_const.matrix_mul continuous_id).measurable).mul
            ((measurable_nonsingularWishartPDF _ _).comp
              (measurable_const.sub (measurable_gramSym p q))))
      have hfZ_meas : Measurable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦
          matrixNormalPDF 0 (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) (L * Z) *
            (g (L⁻¹ * (L * Z)) *
              nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
                (W - gramSym (L * Z)))) :=
        hfX_meas.comp (continuous_const.matrix_mul continuous_id).measurable
      have hgZ_meas : Measurable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦
          g Z * haarSubmatrixPDF p q d Z) := hg.mul (measurable_haarSubmatrixPDF p q d)
      rw [lintegral_volume_matrix_mul_left hL_pos.ne' hfX_meas]
      rw [← lintegral_const_mul _ hfZ_meas]
      rw [← lintegral_const_mul _ hgZ_meas]
      refine lintegral_congr fun Z ↦ ?_
      have hinvZ : L⁻¹ * (L * Z) = Z := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL_unit, Matrix.one_mul]
      rw [hinvZ]
      have hfac := joint_density_factorization hpd hW Z
      calc ENNReal.ofReal (|L.det| ^ q) *
            (matrixNormalPDF 0 (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ)
              (L * Z) *
              (g Z * nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
                (W - gramSym (L * Z))))
          = g Z * (ENNReal.ofReal (|L.det| ^ q) *
              (matrixNormalPDF 0 (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ)
                (L * Z) *
                nonsingularWishartPDF ((d - q : ℕ) : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
                  (W - gramSym (L * Z)))) := by ring
        _ = g Z * (nonsingularWishartPDF (d : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ) W *
              haarSubmatrixPDF p q d Z) := by rw [hfac]
        _ = nonsingularWishartPDF (d : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ) W *
              (g Z * haarSubmatrixPDF p q d Z) := by ring
    · rw [nonsingularWishartPDF_of_not_posDef _ _ hW, zero_mul]
      have hzero (X : Matrix (Fin p) (Fin q) ℝ) :
          ¬ ((W - gramSym X : SymMat p) : Matrix (Fin p) (Fin p) ℝ).PosDef := by
        intro hpdB
        apply hW
        have hpsdX : (X * Xᵀ).PosSemidef := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Matrix.PosSemidef.one (n := Fin q) (R := ℝ)).mul_mul_conjTranspose_same X
        have hsum : (W : Matrix (Fin p) (Fin p) ℝ) =
            ((W - gramSym X : SymMat p) : Matrix (Fin p) (Fin p) ℝ) + X * Xᵀ := by
          simp only [Submodule.coe_sub, coe_gramSym, sub_add_cancel]
        rw [hsum]
        exact hpdB.add_posSemidef hpsdX
      simp_rw [nonsingularWishartPDF_of_not_posDef _ _ (hzero _), mul_zero, lintegral_zero]
  simp_rw [hW_step]
  rw [lintegral_mul_const _ (measurable_nonsingularWishartPDF _ _)]
  have hW_one : ∫⁻ W, nonsingularWishartPDF (d : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ) W
      ∂(symmetricLebesgue p) = 1 := by
    have h1 : μW Set.univ = 1 := measure_univ
    rwa [hμW, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [hW_one, one_mul]

end ExactDensity

end Papers.arxiv_2108_09887

end

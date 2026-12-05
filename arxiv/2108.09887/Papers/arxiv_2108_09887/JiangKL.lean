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

public import Papers.arxiv_2108_09887.HaarSubmatrixDensity

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import TauCeti.Probability.Distributions.MatrixNormal.PDF

/-!
# Jiang–Ma Submatrix Approximation: KL Divergence and Total Variation Bounds

Completes Lemma `lem:jiang_KL` of Section 2 (`prelim.tex`) using the exact submatrix density from
`Papers/arxiv-2108.09887/HaarSubmatrixDensity.lean`:

1. **Moments of $\hat{Z}$**:
   - `integral_det_one_sub_haarSubmatrixMeasure`:
     $\mathbb{E}[\det(I_p - Z Z^\top)] = \prod_{i=0}^{p-1} \frac{d - q - i}{d - i}$ for
     $p + q \le d$.
   - `integral_trace_mul_transpose_haarSubmatrixMeasure`:
     $\mathbb{E}[\mathrm{tr}(Z Z^\top)] = \frac{pq}{d}$ for $1 \le d$, $p, q \le d$.
   - `integral_log_det_one_sub_haarSubmatrixMeasure_le`:
     Jensen's upper bound $\mathbb{E}[\log\det(I_p - Z Z^\top)] \le
     \sum_{i=0}^{p-1} \log \frac{d - q - i}{d - i}$ for $p + q + 1 \le d$.
2. **Repaired KL divergence bound (`klDiv_haarSubmatrix_scaledGaussian_le`)**:
   For $1 \le p, q$ and $4 p q \le d$,
   $$D_{\mathrm{KL}}\left(\hat{Z} \,\middle\|\, \frac{1}{\sqrt{d}} \hat{G}\right)
     \le 16 \frac{pq}{d}$$
   (and `klDivBits_haarSubmatrix_scaledGaussian_le` gives $D_{\mathrm{KL}}^{\mathrm{bits}}
   \le 24 \frac{pq}{d}$).
3. **Unconditional total variation bound (`tvDistHalf_scaledGaussian_haarSubmatrix_le`)**:
   For all $1 \le p, q \le d$,
   $$d_{TV}\left(\frac{1}{\sqrt{d}} \hat{G}, \hat{Z}\right) \le 3 \sqrt{\frac{pq}{d}}.$$

## Source correspondence

- `prelim.tex`:
  `\label{lem:jiang_KL}`, equation `\label{eqn:jiang_KL}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2108_09887

/-! ### 1. Determinant and Trace Moments of `haarSubmatrixMeasure` -/

section SubmatrixMoments

private lemma ae_one_sub_mul_transpose_posDef_haarSubmatrixMeasure {p q d : ℕ} (hpd : p + q ≤ d) :
    ∀ᵐ Z ∂haarSubmatrixMeasure (by omega : p ≤ d) (by omega : q ≤ d), (1 - Z * Zᵀ).PosDef := by
  rw [haarSubmatrixMeasure_eq_withDensity hpd]
  have hs : MeasurableSet {Z : Matrix (Fin p) (Fin q) ℝ | (1 - Z * Zᵀ).PosDef} :=
    (continuous_const.sub
      (continuous_id.matrix_mul continuous_id.matrix_transpose)).measurable
      measurableSet_setOfPred_posDef
  have hs' : MeasurableSet {a : Matrix (Fin p) (Fin q) ℝ | ¬ (1 - a * aᵀ).PosDef} := hs.compl
  rw [ae_iff, withDensity_apply _ hs']
  exact setLIntegral_eq_zero hs' fun Z hZ ↦ by
    exact haarSubmatrixPDF_of_not_posDef hZ

private lemma integral_det_one_sub_haarSubmatrixMeasure {p q d : ℕ} (hpd : p + q ≤ d) :
    ∫ Z, (1 - Z * Zᵀ).det ∂haarSubmatrixMeasure (by omega : p ≤ d) (by omega : q ≤ d) =
      ∏ i : Fin p, (((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / ((d : ℝ) - (i.1 : ℝ)) := by
  have hd_gt : ((p : ℝ) - 1) / 2 < (d : ℝ) / 2 := by
    have : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : p ≤ d)
    linarith
  have hdq_gt : ((p : ℝ) - 1) / 2 < ((d - q : ℕ) : ℝ) / 2 := by
    have : (p : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ d - q)
    linarith
  have hpd2 : p + q ≤ d + 2 := by omega
  have hG1 : 0 < multivariateGamma p ((d : ℝ) / 2) := multivariateGamma_pos hd_gt
  have hG2 : 0 < multivariateGamma p (((d - q : ℕ) : ℝ) / 2) := multivariateGamma_pos hdq_gt
  have hG1' : 0 < multivariateGamma p (((d + 2 : ℕ) : ℝ) / 2) :=
    multivariateGamma_pos (by push_cast; linarith)
  have hG2' : 0 < multivariateGamma p ((((d + 2) - q : ℕ) : ℝ) / 2) := by
    have : (p : ℝ) ≤ (((d + 2) - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ d + 2 - q)
    exact multivariateGamma_pos (by linarith)
  let c : ℝ :=
    (multivariateGamma p ((d : ℝ) / 2) / multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) *
      (multivariateGamma p ((((d + 2) - q : ℕ) : ℝ) / 2) /
        multivariateGamma p (((d + 2 : ℕ) : ℝ) / 2))
  have hshift_eq : (((d + 2) - q : ℕ) : ℝ) = ((d - q : ℕ) : ℝ) + 2 := by
    have : (d + 2) - q = (d - q) + 2 := by omega
    rw [this]; push_cast; ring
  have hpt (Z : Matrix (Fin p) (Fin q) ℝ) :
      haarSubmatrixPDFReal p q d Z * (1 - Z * Zᵀ).det =
        c * haarSubmatrixPDFReal p q (d + 2) Z := by
    by_cases hZ : (1 - Z * Zᵀ).PosDef
    · have hdet_pos : 0 < (1 - Z * Zᵀ).det := hZ.det_pos
      have hpow : (1 - Z * Zᵀ).det ^ ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
            (1 - Z * Zᵀ).det =
          (1 - Z * Zᵀ).det ^ (((((d + 2) - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) := by
        have h1 : (1 - Z * Zᵀ).det ^ (1 : ℝ) = (1 - Z * Zᵀ).det := Real.rpow_one _
        rw [hshift_eq]
        conv_lhs => rhs; rw [← h1]
        rw [← Real.rpow_add hdet_pos]
        congr 1; ring
      have hpi_ne : Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      rw [haarSubmatrixPDFReal_of_posDef hZ, haarSubmatrixPDFReal_of_posDef hZ]
      dsimp only [c]
      calc multivariateGamma p ((d : ℝ) / 2) /
              (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) *
                multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) *
            (1 - Z * Zᵀ).det ^ ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) * (1 - Z * Zᵀ).det
          = multivariateGamma p ((d : ℝ) / 2) /
              (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) *
                multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) *
            ((1 - Z * Zᵀ).det ^ ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
              (1 - Z * Zᵀ).det) := by ring
        _ = multivariateGamma p ((d : ℝ) / 2) /
              (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) *
                multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) *
            (1 - Z * Zᵀ).det ^ (((((d + 2) - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) := by rw [hpow]
        _ = _ := by field_simp [hG1.ne', hG2.ne', hG1'.ne', hG2'.ne', hpi_ne]
    · rw [haarSubmatrixPDFReal_of_not_posDef hZ, haarSubmatrixPDFReal_of_not_posDef hZ]
      simp
  have hint_one : ∫ Z, haarSubmatrixPDFReal p q (d + 2) Z = 1 := by
    have hprob : (haarSubmatrixMeasure (p := p) (q := q) (d := d + 2) (by omega) (by omega))
        Set.univ = 1 := measure_univ
    rw [haarSubmatrixMeasure_eq_withDensity hpd2, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hprob
    have htr : (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ (haarSubmatrixPDF p q (d + 2) Z).toReal) =
        haarSubmatrixPDFReal p q (d + 2) := by
      funext Z
      rw [haarSubmatrixPDF_def, ENNReal.toReal_ofReal (haarSubmatrixPDFReal_nonneg hpd2 Z)]
    rw [← htr, integral_toReal (measurable_haarSubmatrixPDF p q (d + 2)).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hprob, ENNReal.toReal_one]
  have hLHS : ∫ Z, (1 - Z * Zᵀ).det ∂haarSubmatrixMeasure (by omega : p ≤ d) (by omega : q ≤ d) =
      c := by
    rw [haarSubmatrixMeasure_eq_withDensity hpd,
      integral_withDensity_eq_integral_toReal_smul (measurable_haarSubmatrixPDF p q d)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun Z : Matrix (Fin p) (Fin q) ℝ ↦
          (haarSubmatrixPDF p q d Z).toReal • (1 - Z * Zᵀ).det) =
        fun Z ↦ c * haarSubmatrixPDFReal p q (d + 2) Z := by
      funext Z
      rw [smul_eq_mul, haarSubmatrixPDF_def,
        ENNReal.toReal_ofReal (haarSubmatrixPDFReal_nonneg hpd Z), hpt Z]
    rw [heq, integral_const_mul, hint_one, mul_one]
  rw [hLHS]
  have hratio1 : multivariateGamma p ((((d + 2) - q : ℕ) : ℝ) / 2) /
        multivariateGamma p (((d - q : ℕ) : ℝ) / 2) =
      ∏ i : Fin p, ((((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / 2) := by
    rw [multivariateGamma_div_multivariateGamma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : 0 < (((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / 2 := by
      have : (i.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.2
      have : (p : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ d - q)
      linarith
    have heq : (((d + 2) - q : ℕ) : ℝ) / 2 - (i.1 : ℝ) / 2 =
        ((((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / 2) + 1 := by rw [hshift_eq]; ring
    have heq2 : ((d - q : ℕ) : ℝ) / 2 - (i.1 : ℝ) / 2 =
        (((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / 2 := by ring
    rw [heq, heq2, Real.Gamma_add_one hi.ne',
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hi).ne']
  have hratio2 : multivariateGamma p (((d + 2 : ℕ) : ℝ) / 2) /
        multivariateGamma p ((d : ℝ) / 2) =
      ∏ i : Fin p, (((d : ℝ) - (i.1 : ℝ)) / 2) := by
    rw [multivariateGamma_div_multivariateGamma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : 0 < ((d : ℝ) - (i.1 : ℝ)) / 2 := by
      have : (i.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.2
      have : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : p ≤ d)
      linarith
    have heq : ((d + 2 : ℕ) : ℝ) / 2 - (i.1 : ℝ) / 2 = (((d : ℝ) - (i.1 : ℝ)) / 2) + 1 := by
      push_cast; ring
    have heq2 : (d : ℝ) / 2 - (i.1 : ℝ) / 2 = ((d : ℝ) - (i.1 : ℝ)) / 2 := by ring
    rw [heq, heq2, Real.Gamma_add_one hi.ne',
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hi).ne']
  have hc_eq : c =
      (multivariateGamma p ((((d + 2) - q : ℕ) : ℝ) / 2) /
        multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) /
      (multivariateGamma p (((d + 2 : ℕ) : ℝ) / 2) /
        multivariateGamma p ((d : ℝ) / 2)) := by
    dsimp only [c]; field_simp [hG1.ne', hG2.ne', hG1'.ne', hG2'.ne']
  rw [hc_eq, hratio1, hratio2, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  field_simp

private lemma integral_trace_mul_transpose_haarSubmatrixMeasure {p q d : ℕ}
    (hp : p ≤ d) (hq : q ≤ d) (hd : 1 ≤ d) :
    ∫ Z, (Z * Zᵀ).trace ∂haarSubmatrixMeasure hp hq = ((p : ℝ) * (q : ℝ)) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hQ_sq (i j : Fin d) :
      ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ,
        ((Q : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 ∂MeasureTheory.orthogonalHaarProbMeasure d =
        (d : ℝ)⁻¹ := by
    have hcol (j1 j2 : Fin d) :
        ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ,
          ((Q : Matrix (Fin d) (Fin d) ℝ) i j1) ^ 2 ∂MeasureTheory.orthogonalHaarProbMeasure d =
        ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ,
          ((Q : Matrix (Fin d) (Fin d) ℝ) i j2) ^ 2 ∂MeasureTheory.orthogonalHaarProbMeasure d := by
      let σ : Equiv.Perm (Fin d) := Equiv.swap j1 j2
      let P : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦ if σ a = b then 1 else 0
      have hP_orth : P ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff]
        ext a b
        simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ a)]
        · simp [σ.injective.eq_iff, eq_comm]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      let Pg : Matrix.orthogonalGroup (Fin d) ℝ := ⟨P, hP_orth⟩
      have hmp : MeasurePreserving (· * Pg) (MeasureTheory.orthogonalHaarProbMeasure d)
          (MeasureTheory.orthogonalHaarProbMeasure d) :=
        ⟨measurable_mul_const Pg, MeasureTheory.map_mul_right_eq_self _ Pg⟩
      have hm2 : Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
          ((Q : Matrix (Fin d) (Fin d) ℝ) i j2) ^ 2) :=
        (Matrix.measurable_apply.comp measurable_subtype_coe).pow_const 2
      have hmul_eq (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
          ((Q * Pg : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) i j2 =
            (Q : Matrix (Fin d) (Fin d) ℝ) i j1 := by
        change ((Q : Matrix (Fin d) (Fin d) ℝ) * P) i j2 = _
        simp only [P, Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single j1]
        · simp [σ]
        · intro k _ hk
          have hne : σ k ≠ j2 :=
            fun h ↦ hk (σ.injective (h.trans (Equiv.swap_apply_left j1 j2).symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfn : (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
            ((Q : Matrix (Fin d) (Fin d) ℝ) i j1) ^ 2) =
          fun Q ↦ (((Q * Pg : Matrix.orthogonalGroup (Fin d) ℝ) :
            Matrix (Fin d) (Fin d) ℝ) i j2) ^ 2 := by
        funext Q; rw [hmul_eq Q]
      calc ∫ Q, ((Q : Matrix (Fin d) (Fin d) ℝ) i j1) ^ 2
              ∂MeasureTheory.orthogonalHaarProbMeasure d
          = ∫ Q, (((Q * Pg : Matrix.orthogonalGroup (Fin d) ℝ) :
              Matrix (Fin d) (Fin d) ℝ) i j2) ^ 2 ∂MeasureTheory.orthogonalHaarProbMeasure d := by
            rw [hfn]
        _ = ∫ Q, ((Q : Matrix (Fin d) (Fin d) ℝ) i j2) ^ 2
              ∂((MeasureTheory.orthogonalHaarProbMeasure d).map (· * Pg)) :=
            (integral_map hmp.measurable.aemeasurable hm2.aestronglyMeasurable).symm
        _ = ∫ Q, ((Q : Matrix (Fin d) (Fin d) ℝ) i j2) ^ 2
              ∂MeasureTheory.orthogonalHaarProbMeasure d := by rw [hmp.map_eq]
    have hint (k : Fin d) : Integrable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
        ((Q : Matrix (Fin d) (Fin d) ℝ) i k) ^ 2) (MeasureTheory.orthogonalHaarProbMeasure d) := by
      refine Integrable.of_bound
        ((Matrix.measurable_apply.comp measurable_subtype_coe).pow_const 2).aestronglyMeasurable
        1 (ae_of_all _ fun Q ↦ ?_)
      have hQ : (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
      have hd1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i i) hQ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hd1
      have hle : ((Q : Matrix (Fin d) (Fin d) ℝ) i k) ^ 2 ≤ 1 := by
        rw [sq]
        exact (Finset.single_le_sum (f := fun r : Fin d ↦
          (Q : Matrix (Fin d) (Fin d) ℝ) i r * (Q : Matrix (Fin d) (Fin d) ℝ) i r)
          (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ k)).trans_eq hd1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle
    have hsum_one : ∑ k : Fin d, ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ,
          ((Q : Matrix (Fin d) (Fin d) ℝ) i k) ^ 2 ∂MeasureTheory.orthogonalHaarProbMeasure d =
        1 := by
      rw [← integral_finsetSum _ fun k _ ↦ hint k]
      have hae (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
          ∑ k : Fin d, ((Q : Matrix (Fin d) (Fin d) ℝ) i k) ^ 2 = 1 := by
        have hQ : (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
          (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
        have hd1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i i) hQ
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hd1
      simp_rw [hae]
      simp
    have hconst : ∑ k : Fin d, ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ,
          ((Q : Matrix (Fin d) (Fin d) ℝ) i k) ^ 2 ∂MeasureTheory.orthogonalHaarProbMeasure d =
        (d : ℝ) * ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ,
          ((Q : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 ∂MeasureTheory.orthogonalHaarProbMeasure d := by
      calc _ = ∑ _k : Fin d, ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ,
              ((Q : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2
                ∂MeasureTheory.orthogonalHaarProbMeasure d :=
            Finset.sum_congr rfl fun k _ ↦ hcol k j
        _ = _ := by simp
    rw [hconst] at hsum_one
    have := congrArg (fun x : ℝ ↦ (d : ℝ)⁻¹ * x) hsum_one
    simpa [inv_mul_cancel_left₀ hd_pos.ne'] using this
  have hm_blk : Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ)) :=
    (measurable_topLeftBlock hp hq).comp measurable_subtype_coe
  have hcont_tr : Continuous (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ (Z * Zᵀ).trace) :=
    (continuous_id.matrix_mul continuous_id.matrix_transpose).matrix_trace
  rw [haarSubmatrixMeasure_def, integral_map hm_blk.aemeasurable hcont_tr.aestronglyMeasurable]
  have hexp (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
      (topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ) *
        (topLeftBlock hp hq (Q : Matrix (Fin d) (Fin d) ℝ))ᵀ).trace =
        ∑ i : Fin p, ∑ j : Fin q,
          ((Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) (Fin.castLE hq j)) ^ 2 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, topLeftBlock_apply,
      sq]
  simp_rw [hexp]
  have hint_ij (i : Fin p) (j : Fin q) : Integrable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ((Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) (Fin.castLE hq j)) ^ 2)
      (MeasureTheory.orthogonalHaarProbMeasure d) := by
    refine Integrable.of_bound
      ((Matrix.measurable_apply.comp measurable_subtype_coe).pow_const 2).aestronglyMeasurable
      1 (ae_of_all _ fun Q ↦ ?_)
    have hQ : (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
    have hd1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      M (Fin.castLE hp i) (Fin.castLE hp i)) hQ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hd1
    have hle : ((Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) (Fin.castLE hq j)) ^ 2 ≤ 1 := by
      rw [sq]
      exact (Finset.single_le_sum (f := fun r : Fin d ↦
        (Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) r *
          (Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp i) r)
        (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ (Fin.castLE hq j))).trans_eq hd1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint_ij _ j, hQ_sq]
  simp [div_eq_mul_inv, mul_assoc]

private lemma integral_log_det_one_sub_haarSubmatrixMeasure_le {p q d : ℕ} (hpd : p + q ≤ d)
    (hge : p + q + 1 ≤ d) :
    Integrable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ Real.log (1 - Z * Zᵀ).det)
        (haarSubmatrixMeasure (by omega : p ≤ d) (by omega : q ≤ d)) ∧
      ∫ Z, Real.log (1 - Z * Zᵀ).det
          ∂haarSubmatrixMeasure (by omega : p ≤ d) (by omega : q ≤ d) ≤
        ∑ i : Fin p, Real.log ((((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / ((d : ℝ) - (i.1 : ℝ))) := by
  let μ := haarSubmatrixMeasure (by omega : p ≤ d) (by omega : q ≤ d)
  have hdet_pos_ae : ∀ᵐ Z ∂μ, 0 < (1 - Z * Zᵀ).det :=
    (ae_one_sub_mul_transpose_posDef_haarSubmatrixMeasure hpd).mono fun _ h ↦ h.det_pos
  have hdet_le_one_ae : ∀ᵐ Z ∂μ, (1 - Z * Zᵀ).det ≤ 1 := by
    filter_upwards [ae_one_sub_mul_transpose_posDef_haarSubmatrixMeasure hpd] with Z hZ
    rw [hZ.isHermitian.det_eq_prod_eigenvalues]
    refine Finset.prod_le_one₀ (fun i _ ↦ (hZ.eigenvalues_pos i).le) fun i _ ↦ ?_
    have hnorm : ‖hZ.isHermitian.eigenvectorBasis i‖ = 1 :=
      hZ.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hquad : 0 ≤ dotProduct (hZ.isHermitian.eigenvectorBasis i).ofLp
        ((Z * Zᵀ) *ᵥ (hZ.isHermitian.eigenvectorBasis i).ofLp) := by
      have hpsd : (Z * Zᵀ).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.PosSemidef.one (n := Fin q) (R := ℝ)).mul_mul_conjTranspose_same Z
      simpa using hpsd.dotProduct_mulVec_nonneg (hZ.isHermitian.eigenvectorBasis i).ofLp
    have hinner : dotProduct (hZ.isHermitian.eigenvectorBasis i).ofLp
        ((1 - Z * Zᵀ) *ᵥ (hZ.isHermitian.eigenvectorBasis i).ofLp) =
        hZ.isHermitian.eigenvalues i := by
      have h1 : (1 - Z * Zᵀ) *ᵥ (hZ.isHermitian.eigenvectorBasis i).ofLp =
          hZ.isHermitian.eigenvalues i • (hZ.isHermitian.eigenvectorBasis i).ofLp := by
        simpa using hZ.isHermitian.mulVec_eigenvectorBasis i
      rw [h1, dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct (hZ.isHermitian.eigenvectorBasis i).ofLp
          (hZ.isHermitian.eigenvectorBasis i).ofLp = 1 := by
        have := EuclideanSpace.norm_sq_eq (hZ.isHermitian.eigenvectorBasis i)
        rw [hnorm, one_pow] at this
        simpa [dotProduct, sq] using this.symm
      rw [hdot, mul_one]
    have hdot1 : dotProduct (hZ.isHermitian.eigenvectorBasis i).ofLp
        ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ (hZ.isHermitian.eigenvectorBasis i).ofLp) = 1 := by
      rw [Matrix.one_mulVec]
      have := EuclideanSpace.norm_sq_eq (hZ.isHermitian.eigenvectorBasis i)
      rw [hnorm, one_pow] at this
      simpa [dotProduct, sq] using this.symm
    rw [Matrix.sub_mulVec, dotProduct_sub, hdot1] at hinner
    have hle : hZ.isHermitian.eigenvalues i ≤ 1 := by
      rw [← hinner]
      exact sub_le_self 1 hquad
    simpa using hle
  have hint_log : Integrable
      (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ Real.log (1 - Z * Zᵀ).det) μ := by
    have hpd1 : p + q ≤ d - 1 := by omega
    have hG_pos (k : ℕ) (hk : p + q ≤ k) :
        0 < multivariateGamma p ((k : ℝ) / 2) ∧
          0 < multivariateGamma p (((k - q : ℕ) : ℝ) / 2) := by
      have hpk : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : p ≤ k)
      have hpkq : (p : ℝ) ≤ ((k - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ k - q)
      exact ⟨multivariateGamma_pos (by linarith), multivariateGamma_pos (by linarith)⟩
    let c' : ℝ :=
      (multivariateGamma p ((d : ℝ) / 2) / multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) *
        (multivariateGamma p ((((d - 1) - q : ℕ) : ℝ) / 2) /
          multivariateGamma p (((d - 1 : ℕ) : ℝ) / 2))
    have hc'_pos : 0 < c' := by
      have ⟨h1, h2⟩ := hG_pos d hpd
      have ⟨h3, h4⟩ := hG_pos (d - 1) hpd1
      positivity
    have hshift1 : (((d - 1) - q : ℕ) : ℝ) = ((d - q : ℕ) : ℝ) - 1 := by
      have : (d - 1) - q + 1 = d - q := by omega
      have hcast : (((d - 1) - q : ℕ) : ℝ) + 1 = ((d - q : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hinv_int : Integrable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦
        (1 - Z * Zᵀ).det ^ (-(1 / 2 : ℝ))) μ := by
      have hmeas_inv : Measurable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦
          (1 - Z * Zᵀ).det ^ (-(1 / 2 : ℝ))) :=
        ((Continuous.matrix_det (continuous_const.sub
          (continuous_id.matrix_mul continuous_id.matrix_transpose))).measurable).pow_const _
      refine ⟨hmeas_inv.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hμ_eq : μ = (volume : Measure (Matrix (Fin p) (Fin q) ℝ)).withDensity
          (haarSubmatrixPDF p q d) := haarSubmatrixMeasure_eq_withDensity hpd
      rw [hμ_eq, lintegral_withDensity_eq_lintegral_mul _ (measurable_haarSubmatrixPDF p q d)
        (hmeas_inv.eNorm)]
      have hle_lint : ∫⁻ Z, haarSubmatrixPDF p q d Z *
            ‖(1 - Z * Zᵀ).det ^ (-(1 / 2 : ℝ))‖ₑ ≤
          ENNReal.ofReal c' * ∫⁻ Z, haarSubmatrixPDF p q (d - 1) Z := by
        rw [← lintegral_const_mul _ (measurable_haarSubmatrixPDF p q (d - 1))]
        refine lintegral_mono fun Z ↦ ?_
        by_cases hZ : (1 - Z * Zᵀ).PosDef
        · have hdet_pos : 0 < (1 - Z * Zᵀ).det := hZ.det_pos
          have hr_pos : 0 < (1 - Z * Zᵀ).det ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hdet_pos _
          rw [Real.eNorm_eq_ofReal hr_pos.le,
            haarSubmatrixPDF_def, ← ENNReal.ofReal_mul (haarSubmatrixPDFReal_nonneg hpd Z),
            haarSubmatrixPDF_def, ← ENNReal.ofReal_mul hc'_pos.le]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have ⟨h1, h2⟩ := hG_pos d hpd
          have ⟨h3, h4⟩ := hG_pos (d - 1) hpd1
          have hpi_ne : Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos Real.pi_pos _).ne'
          have hpow : (1 - Z * Zᵀ).det ^ ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
                (1 - Z * Zᵀ).det ^ (-(1 / 2 : ℝ)) =
              (1 - Z * Zᵀ).det ^ (((((d - 1) - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) := by
            rw [← Real.rpow_add hdet_pos, hshift1]; congr 1; ring
          rw [haarSubmatrixPDFReal_of_posDef hZ, haarSubmatrixPDFReal_of_posDef hZ]
          dsimp only [c']
          calc multivariateGamma p ((d : ℝ) / 2) /
                  (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) *
                    multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) *
                (1 - Z * Zᵀ).det ^ ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
                (1 - Z * Zᵀ).det ^ (-(1 / 2 : ℝ))
              = multivariateGamma p ((d : ℝ) / 2) /
                  (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) *
                    multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) *
                ((1 - Z * Zᵀ).det ^ ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
                  (1 - Z * Zᵀ).det ^ (-(1 / 2 : ℝ))) := by ring
            _ = multivariateGamma p ((d : ℝ) / 2) /
                  (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) *
                    multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) *
                (1 - Z * Zᵀ).det ^ (((((d - 1) - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) := by rw [hpow]
            _ = _ := by field_simp [h1.ne', h2.ne', h3.ne', h4.ne', hpi_ne]
        · rw [haarSubmatrixPDF_of_not_posDef hZ, haarSubmatrixPDF_of_not_posDef hZ]
          simp
      have hprob1 : ∫⁻ Z, haarSubmatrixPDF p q (d - 1) Z = 1 := by
        have h1 : haarSubmatrixMeasure (p := p) (q := q) (d := d - 1) (by omega) (by omega)
            Set.univ = 1 := measure_univ
        rwa [haarSubmatrixMeasure_eq_withDensity hpd1, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ] at h1
      rw [hprob1, mul_one] at hle_lint
      exact lt_of_le_of_lt hle_lint ENNReal.ofReal_lt_top
    have hlog_meas : Measurable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ Real.log (1 - Z * Zᵀ).det) :=
      Real.measurable_log.comp
        ((Continuous.matrix_det (continuous_const.sub
          (continuous_id.matrix_mul continuous_id.matrix_transpose))).measurable)
    refine (hinv_int.const_mul 2).mono' hlog_meas.aestronglyMeasurable ?_
    filter_upwards [hdet_pos_ae, hdet_le_one_ae] with Z hpos hle1
    have hlog_nonpos : Real.log (1 - Z * Zᵀ).det ≤ 0 := Real.log_nonpos hpos.le hle1
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos]
    have hinv_pos : 0 < (1 - Z * Zᵀ).det ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hpos _
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_rpow hpos] at h1
    linarith
  refine ⟨hint_log, ?_⟩
  let m : ℝ := ∏ i : Fin p, (((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / ((d : ℝ) - (i.1 : ℝ))
  have hm_pos : 0 < m := by
    refine Finset.prod_pos fun i _ ↦ div_pos ?_ ?_
    · have : (i.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.2
      have : (p : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ d - q)
      linarith
    · have : (i.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.2
      have : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : p ≤ d)
      linarith
  have hm_eq : ∫ Z, (1 - Z * Zᵀ).det ∂μ = m := integral_det_one_sub_haarSubmatrixMeasure hpd
  have hint_det : Integrable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ (1 - Z * Zᵀ).det) μ := by
    have hcont : Continuous (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ (1 - Z * Zᵀ).det) :=
      Continuous.matrix_det (continuous_const.sub
        (continuous_id.matrix_mul continuous_id.matrix_transpose))
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [hdet_pos_ae, hdet_le_one_ae] with Z hpos hle1
    rw [Real.norm_of_nonneg hpos.le]; exact hle1
  have hpt : ∀ᵐ Z ∂μ, Real.log (1 - Z * Zᵀ).det ≤ Real.log m + ((1 - Z * Zᵀ).det / m - 1) := by
    filter_upwards [hdet_pos_ae] with Z hpos
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpos hm_pos)
    rw [Real.log_div hpos.ne' hm_pos.ne'] at h1
    linarith
  have hle_jensen : ∫ Z, Real.log (1 - Z * Zᵀ).det ∂μ ≤ Real.log m := by
    have hrhs_int : Integrable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦
        Real.log m + ((1 - Z * Zᵀ).det / m - 1)) μ :=
      (integrable_const _).add ((hint_det.div_const m).sub (integrable_const _))
    have hmono := integral_mono_ae hint_log hrhs_int hpt
    have hrhs_eval : ∫ Z, (Real.log m + ((1 - Z * Zᵀ).det / m - 1)) ∂μ = Real.log m := by
      have hint1 : Integrable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ (1 - Z * Zᵀ).det / m) μ :=
        hint_det.div_const m
      have hsub : ∫ Z, ((1 - Z * Zᵀ).det / m - 1) ∂μ = 0 := by
        calc ∫ Z, ((1 - Z * Zᵀ).det / m - 1) ∂μ
            = (∫ Z, (1 - Z * Zᵀ).det / m ∂μ) - ∫ _ : Matrix (Fin p) (Fin q) ℝ, (1 : ℝ) ∂μ :=
              integral_sub hint1 (integrable_const _)
          _ = (∫ Z, (1 - Z * Zᵀ).det ∂μ) / m - 1 := by
              rw [integral_div, integral_const, probReal_univ, smul_eq_mul, mul_one]
          _ = 0 := by rw [hm_eq, div_self hm_pos.ne', sub_self]
      calc ∫ Z, (Real.log m + ((1 - Z * Zᵀ).det / m - 1)) ∂μ
          = (∫ _ : Matrix (Fin p) (Fin q) ℝ, Real.log m ∂μ) +
              ∫ Z, ((1 - Z * Zᵀ).det / m - 1) ∂μ :=
            integral_add (integrable_const _) (hint1.sub (integrable_const _))
        _ = Real.log m + 0 := by
            rw [hsub, integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ = Real.log m := add_zero _
    linarith only [hmono, hrhs_eval]
  refine hle_jensen.trans_eq ?_
  dsimp only [m]
  rw [Real.log_prod]
  intro i _
  have hnum : 0 < ((d - q : ℕ) : ℝ) - (i.1 : ℝ) := by
    have : (i.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.2
    have : (p : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ d - q)
    linarith
  have hden : 0 < (d : ℝ) - (i.1 : ℝ) := by
    have : (i.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.2
    have : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : p ≤ d)
    linarith
  exact (div_pos hnum hden).ne'

end SubmatrixMoments

/-! ### 2. Elementary Stirling/Logarithm Bound and Repaired KL Divergence Bound -/

section KLBound

private lemma neg_log_one_sub_sub_le_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) - x ≤ x ^ 2 := by
  have h1mx_pos : 0 < 1 - x := by linarith
  have ht_nn : 0 ≤ x + x ^ 2 := by positivity
  have hexp : 1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2 ≤ Real.exp (x + x ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg ht_nn 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hpoly : 1 ≤ (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) * (1 - x) := by
    have hx2 : x ^ 2 ≤ 1 / 4 := by
      calc x ^ 2 = x * x := sq x
        _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hx1 hx1 hx0 (by norm_num)
        _ = 1 / 4 := by norm_num
    have hx3 : x ^ 3 ≤ 1 / 8 := by
      calc x ^ 3 = x ^ 2 * x := by ring
        _ ≤ (1 / 4) * (1 / 2) := mul_le_mul hx2 hx1 hx0 (by norm_num)
        _ = 1 / 8 := by norm_num
    have hrem_fac : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by linarith only [hx1, hx2, hx3]
    have hrem : 0 ≤ (1 / 2 : ℝ) * (x ^ 2 * (1 - x - x ^ 2 - x ^ 3)) :=
      mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg x) hrem_fac)
    have hid : (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) * (1 - x) - 1 =
        (1 / 2 : ℝ) * (x ^ 2 * (1 - x - x ^ 2 - x ^ 3)) := by ring
    linarith only [hrem, hid]
  have hprod : 1 ≤ Real.exp (x + x ^ 2) * (1 - x) :=
    hpoly.trans (mul_le_mul_of_nonneg_right hexp h1mx_pos.le)
  have hle : Real.exp (-(x + x ^ 2)) ≤ 1 - x := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (x + x ^ 2) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hpos.le)
    simpa [inv_mul_cancel_left₀ hpos.ne'] using this
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  linarith

private lemma abs_log_Gamma_sub_stirling_le {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2)| ≤
      2 / x := by
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (x : ℂ)) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos])
    (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; linarith [Real.pi_pos])
    (Complex.ofReal_ne_zero.mpr hx.ne')
  have hGpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hGpos.le,
    Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real, Real.norm_of_nonneg hx.le,
    Real.cos_pi_div_two] at hst
  simpa using hst

private lemma single_index_kl_bound {p q d i : ℕ} (hpq : p ≤ q)
    (h4 : 4 * p * q ≤ d) (hi : i < p) :
    Real.log (Real.Gamma (((d : ℝ) - (i : ℝ)) / 2)) -
        Real.log (Real.Gamma ((((d - q : ℕ) : ℝ) - (i : ℝ)) / 2)) +
        ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
          Real.log ((((d - q : ℕ) : ℝ) - (i : ℝ)) / ((d : ℝ) - (i : ℝ))) -
        ((q : ℝ) / 2) * Real.log ((d : ℝ) / 2) + (q : ℝ) / 2 ≤
      ((p : ℝ) - 1 - 2 * (i : ℝ)) * (q : ℝ) / (2 * (d : ℝ)) + 16 * (q : ℝ) / (d : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hdp : 4 * p ≤ d := by nlinarith
  have hdq : 4 * q ≤ d := by nlinarith
  have hpi : (i : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hi
  have hpq_r : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  have hq_pos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hd_ge_4pq : 4 * (p : ℝ) * (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast h4
  have hd_ge_4p : 4 * (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdp
  have hd_ge_4q : 4 * (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdq
  have hd_pos : 0 < (d : ℝ) := by linarith only [hq_pos, hd_ge_4q]
  have hdq_cast : ((d - q : ℕ) : ℝ) = (d : ℝ) - (q : ℝ) := Nat.cast_sub (by omega)
  rw [hdq_cast]
  set A : ℝ := ((d : ℝ) - (i : ℝ)) / 2
  set B : ℝ := ((d : ℝ) - (q : ℝ) - (i : ℝ)) / 2
  have hA_lo38 : (3 / 8 : ℝ) * (d : ℝ) ≤ A := by
    dsimp [A]; linarith only [hpi, hi_nn, hd_ge_4p]
  have hB_lo : (d : ℝ) / 4 ≤ B := by
    dsimp [B]; linarith only [hpi, hi_nn, hd_ge_4p, hd_ge_4q]
  have hA_pos : 0 < A := by linarith only [hd_pos, hA_lo38]
  have hB_pos : 0 < B := by linarith only [hd_pos, hB_lo]
  have hAB : A - B = (q : ℝ) / 2 := by dsimp [A, B]; ring
  have hBA_div : (((d : ℝ) - (q : ℝ) - (i : ℝ)) / ((d : ℝ) - (i : ℝ))) = B / A := by
    dsimp [A, B]; field_simp
  rw [hBA_div]
  have hstA := (abs_le.mp (abs_log_Gamma_sub_stirling_le hA_pos)).2
  have hstB := (abs_le.mp (abs_log_Gamma_sub_stirling_le hB_pos)).1
  have hG_diff : Real.log (Real.Gamma A) - Real.log (Real.Gamma B) ≤
      (A - 1 / 2) * Real.log A - (B - 1 / 2) * Real.log B - (q : ℝ) / 2 + 2 / A + 2 / B := by
    linarith only [hstA, hstB, hAB]
  have herr_AB : 2 / A + 2 / B ≤ 14 * (q : ℝ) / (d : ℝ) := by
    have h1 : 2 / A ≤ 2 / ((3 / 8 : ℝ) * (d : ℝ)) := by gcongr
    have h2 : 2 / B ≤ 2 / ((d : ℝ) / 4) := by gcongr
    have h14 : 2 / ((3 / 8 : ℝ) * (d : ℝ)) + 2 / ((d : ℝ) / 4) = (40 / 3 : ℝ) / (d : ℝ) := by
      field_simp [hd_pos.ne']; ring
    have hq_le : (40 / 3 : ℝ) / (d : ℝ) ≤ 14 * (q : ℝ) / (d : ℝ) := by
      have : (40 / 3 : ℝ) ≤ 14 * (q : ℝ) := by linarith only [hq_pos]
      exact div_le_div_of_nonneg_right this hd_pos.le
    linarith only [h1, h2, h14, hq_le]
  have halg : (A - 1 / 2) * Real.log A - (B - 1 / 2) * Real.log B +
        (((d : ℝ) - (q : ℝ) - (p : ℝ) - 1) / 2) * Real.log (B / A) -
        ((q : ℝ) / 2) * Real.log ((d : ℝ) / 2) =
      ((q : ℝ) / 2) * Real.log (A / ((d : ℝ) / 2)) +
        (((p : ℝ) - (i : ℝ)) / 2) * (-Real.log (B / A)) := by
    rw [Real.log_div hB_pos.ne' hA_pos.ne',
      Real.log_div hA_pos.ne' (by positivity : (d : ℝ) / 2 ≠ 0)]
    dsimp [A, B]; ring
  have hlog1 : Real.log (A / ((d : ℝ) / 2)) ≤ -(i : ℝ) / (d : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hA_pos (by positivity : 0 < (d : ℝ) / 2))
    have h2 : A / ((d : ℝ) / 2) - 1 = -(i : ℝ) / (d : ℝ) := by
      dsimp [A]; field_simp [hd_pos.ne']; ring
    linarith only [h1, h2]
  set x : ℝ := (q : ℝ) / ((d : ℝ) - (i : ℝ))
  have hdi_lo : (3 / 4 : ℝ) * (d : ℝ) ≤ (d : ℝ) - (i : ℝ) := by
    linarith only [hpi, hd_ge_4p]
  have hdi_pos : 0 < (d : ℝ) - (i : ℝ) := by linarith only [hd_pos, hdi_lo]
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 / 2 := by
    dsimp [x]; rw [div_le_iff₀ hdi_pos]
    linarith only [hdi_lo, hd_ge_4q]
  have hBA_eq : B / A = 1 - x := by dsimp [A, B, x]; field_simp [hdi_pos.ne']; ring
  have hlog2 : -Real.log (B / A) ≤ x + x ^ 2 := by
    rw [hBA_eq]; linarith only [neg_log_one_sub_sub_le_sq hx_nn hx_le]
  have hpi_nn : 0 ≤ ((p : ℝ) - (i : ℝ)) / 2 := by linarith only [hpi]
  have hx_diff : x - (q : ℝ) / (d : ℝ) ≤ 2 * (i : ℝ) * (q : ℝ) / ((d : ℝ) ^ 2) := by
    have h1 : x - (q : ℝ) / (d : ℝ) = (i : ℝ) * (q : ℝ) / (((d : ℝ) - (i : ℝ)) * (d : ℝ)) := by
      dsimp [x]; field_simp [hdi_pos.ne', hd_pos.ne']; ring
    rw [h1]
    have hden : (1 / 2 : ℝ) * (d : ℝ) ^ 2 ≤ ((d : ℝ) - (i : ℝ)) * (d : ℝ) := by
      have hdi_half : (1 / 2 : ℝ) * (d : ℝ) ≤ (d : ℝ) - (i : ℝ) := by linarith only [hd_pos, hdi_lo]
      calc (1 / 2 : ℝ) * (d : ℝ) ^ 2 = ((1 / 2 : ℝ) * (d : ℝ)) * (d : ℝ) := by ring
        _ ≤ ((d : ℝ) - (i : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_right hdi_half hd_pos.le
    have h2 : (i : ℝ) * (q : ℝ) / (((d : ℝ) - (i : ℝ)) * (d : ℝ)) ≤
        (i : ℝ) * (q : ℝ) / ((1 / 2 : ℝ) * (d : ℝ) ^ 2) := by gcongr
    have h3 : (i : ℝ) * (q : ℝ) / ((1 / 2 : ℝ) * (d : ℝ) ^ 2) =
        2 * (i : ℝ) * (q : ℝ) / (d : ℝ) ^ 2 := by
      field_simp [hd_pos.ne']
    linarith only [h2, h3]
  have hp2_le_d : (p : ℝ) ^ 2 ≤ (d : ℝ) / 4 := by
    have h1 : (p : ℝ) ^ 2 ≤ (p : ℝ) * (q : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hpq_r hp_nn
    linarith only [h1, hd_ge_4pq]
  have herr1 : (((p : ℝ) - (i : ℝ)) / 2) * (x - (q : ℝ) / (d : ℝ)) ≤ (q : ℝ) / (16 * (d : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hx_diff hpi_nn
    have h2 : (((p : ℝ) - (i : ℝ)) / 2) * (2 * (i : ℝ) * (q : ℝ) / (d : ℝ) ^ 2) =
        ((p : ℝ) - (i : ℝ)) * (i : ℝ) * (q : ℝ) / (d : ℝ) ^ 2 := by ring
    have hid_pi : (p : ℝ) ^ 2 / 4 - ((p : ℝ) - (i : ℝ)) * (i : ℝ) =
        ((p : ℝ) - 2 * (i : ℝ)) ^ 2 / 4 := by ring
    have hsq_nn : 0 ≤ ((p : ℝ) - 2 * (i : ℝ)) ^ 2 / 4 := by positivity
    have h3 : ((p : ℝ) - (i : ℝ)) * (i : ℝ) ≤ (d : ℝ) / 16 := by
      linarith only [hid_pi, hsq_nn, hp2_le_d]
    have h4 : ((p : ℝ) - (i : ℝ)) * (i : ℝ) * (q : ℝ) / (d : ℝ) ^ 2 ≤
        ((d : ℝ) / 16) * (q : ℝ) / (d : ℝ) ^ 2 := by gcongr
    have h5 : ((d : ℝ) / 16) * (q : ℝ) / (d : ℝ) ^ 2 = (q : ℝ) / (16 * (d : ℝ)) := by
      field_simp [hd_pos.ne']
    linarith only [h1, h2, h4, h5]
  have hx_le_2q : x ≤ 2 * (q : ℝ) / (d : ℝ) := by
    dsimp [x]
    calc (q : ℝ) / ((d : ℝ) - (i : ℝ)) ≤ (q : ℝ) / ((1 / 2 : ℝ) * (d : ℝ)) := by
          gcongr; linarith only [hd_pos, hdi_lo]
      _ = 2 * (q : ℝ) / (d : ℝ) := by field_simp [hd_pos.ne']
  have herr2 : (((p : ℝ) - (i : ℝ)) / 2) * x ^ 2 ≤ (q : ℝ) / (2 * (d : ℝ)) := by
    have h1 : (((p : ℝ) - (i : ℝ)) / 2) * x ^ 2 ≤
        ((p : ℝ) / 2) * (2 * (q : ℝ) / (d : ℝ)) ^ 2 := by
      gcongr
      linarith only [hi_nn]
    have h2 : ((p : ℝ) / 2) * (2 * (q : ℝ) / (d : ℝ)) ^ 2 =
        2 * ((p : ℝ) * (q : ℝ)) * (q : ℝ) / (d : ℝ) ^ 2 := by ring
    have h3 : 2 * ((p : ℝ) * (q : ℝ)) * (q : ℝ) / (d : ℝ) ^ 2 ≤
        2 * ((d : ℝ) / 4) * (q : ℝ) / (d : ℝ) ^ 2 := by
      have hpq4 : (p : ℝ) * (q : ℝ) ≤ (d : ℝ) / 4 := by linarith only [hd_ge_4pq]
      gcongr
    have h4 : 2 * ((d : ℝ) / 4) * (q : ℝ) / (d : ℝ) ^ 2 = (q : ℝ) / (2 * (d : ℝ)) := by
      field_simp [hd_pos.ne']; ring
    linarith only [h1, h2, h3, h4]
  have herr3 : ((q : ℝ) / 2) * (-(i : ℝ) / (d : ℝ)) +
        (((p : ℝ) - (i : ℝ)) / 2) * ((q : ℝ) / (d : ℝ)) =
      ((p : ℝ) - 1 - 2 * (i : ℝ)) * (q : ℝ) / (2 * (d : ℝ)) + (q : ℝ) / (2 * (d : ℝ)) := by
    ring
  have hmain : ((q : ℝ) / 2) * Real.log (A / ((d : ℝ) / 2)) +
        (((p : ℝ) - (i : ℝ)) / 2) * (-Real.log (B / A)) ≤
      ((p : ℝ) - 1 - 2 * (i : ℝ)) * (q : ℝ) / (2 * (d : ℝ)) +
        (q : ℝ) / (2 * (d : ℝ)) + (q : ℝ) / (16 * (d : ℝ)) + (q : ℝ) / (2 * (d : ℝ)) := by
    have h1 : ((q : ℝ) / 2) * Real.log (A / ((d : ℝ) / 2)) ≤ ((q : ℝ) / 2) * (-(i : ℝ) / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog1 (by positivity)
    have h2 : (((p : ℝ) - (i : ℝ)) / 2) * (-Real.log (B / A)) ≤
        (((p : ℝ) - (i : ℝ)) / 2) * ((q : ℝ) / (d : ℝ) + (x - (q : ℝ) / (d : ℝ)) + x ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog2]) hpi_nn
    have hsplit : (((p : ℝ) - (i : ℝ)) / 2) *
          ((q : ℝ) / (d : ℝ) + (x - (q : ℝ) / (d : ℝ)) + x ^ 2) =
        (((p : ℝ) - (i : ℝ)) / 2) * ((q : ℝ) / (d : ℝ)) +
        (((p : ℝ) - (i : ℝ)) / 2) * (x - (q : ℝ) / (d : ℝ)) +
        (((p : ℝ) - (i : ℝ)) / 2) * x ^ 2 := by ring
    linarith only [h1, h2, hsplit, herr1, herr2, herr3]
  have hsum_err : 14 * (q : ℝ) / (d : ℝ) + (q : ℝ) / (2 * (d : ℝ)) +
      (q : ℝ) / (16 * (d : ℝ)) + (q : ℝ) / (2 * (d : ℝ)) ≤ 16 * (q : ℝ) / (d : ℝ) := by
    have hpos : 0 ≤ (q : ℝ) / (d : ℝ) := by positivity
    calc 14 * (q : ℝ) / (d : ℝ) + (q : ℝ) / (2 * (d : ℝ)) +
          (q : ℝ) / (16 * (d : ℝ)) + (q : ℝ) / (2 * (d : ℝ))
        = (14 + 1 / 2 + 1 / 16 + 1 / 2) * ((q : ℝ) / (d : ℝ)) := by ring
      _ ≤ 16 * ((q : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ = 16 * (q : ℝ) / (d : ℝ) := by ring
  linarith only [hG_diff, herr_AB, halg, hmain, hsum_err]

private lemma sum_fin_linear_anti_symm (p : ℕ) :
    ∑ i : Fin p, ((p : ℝ) - 1 - 2 * (i.1 : ℝ)) = 0 := by
  have h1 : ∑ i : Fin p, ((p : ℝ) - 1 - 2 * (i.1 : ℝ)) =
      (p : ℝ) * ((p : ℝ) - 1) - 2 * ∑ i : Fin p, (i.1 : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have h2 : 2 * ∑ i : Fin p, (i.1 : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    have hnat : (∑ i ∈ Finset.range p, i) * 2 = p * (p - 1) := Finset.sum_range_id_mul_two p
    have hfin : ∑ i : Fin p, (i.1 : ℝ) = ((∑ i ∈ Finset.range p, i : ℕ) : ℝ) := by
      have h0 : (∑ i : Fin p, i.1) = ∑ i ∈ Finset.range p, i :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) p
      have h1' : (∑ i : Fin p, (i.1 : ℝ)) = ((∑ i : Fin p, i.1 : ℕ) : ℝ) := by push_cast; rfl
      rw [h1', h0]
    rw [hfin]
    have hcast : ((∑ i ∈ Finset.range p, i : ℕ) : ℝ) * 2 = ((p * (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rcases p with _ | p
    · simp
    · simp only [Nat.add_sub_cancel] at hcast ⊢
      push_cast at hcast ⊢
      linarith
  linarith

/-- Repaired KL divergence bound when $p \le q$ and $4 p q \le d$. -/
private lemma klDiv_haarSubmatrix_scaledGaussian_le_of_le {p q d : ℕ} (hp1 : 1 ≤ p)
    (hpq : p ≤ q) (h4 : 4 * p * q ≤ d) :
    InformationTheory.klDiv (haarSubmatrixMeasure (by nlinarith : p ≤ d) (by nlinarith : q ≤ d))
      (scaledStdGaussianMatrix p q ((Real.sqrt (d : ℝ))⁻¹)) ≤
        ENNReal.ofReal (16 * (p * q : ℝ) / d) := by
  have hq1 : 1 ≤ q := hp1.trans hpq
  have hpd : p + q ≤ d := by nlinarith
  have hge : p + q + 1 ≤ d := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  let μ := haarSubmatrixMeasure (by nlinarith : p ≤ d) (by nlinarith : q ≤ d)
  let ν := scaledStdGaussianMatrix p q ((Real.sqrt (d : ℝ))⁻¹)
  have hμ_eq : μ = (volume : Measure (Matrix (Fin p) (Fin q) ℝ)).withDensity
      (haarSubmatrixPDF p q d) := haarSubmatrixMeasure_eq_withDensity hpd
  have hν_eq : ν = (volume : Measure (Matrix (Fin p) (Fin q) ℝ)).withDensity
      (matrixNormalPDF 0 ((d : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
        (1 : Matrix (Fin q) (Fin q) ℝ)) := by
    have hs : ((Real.sqrt (d : ℝ))⁻¹) ^ 2 = (d : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hd_pos.le]
    have hU : ((d : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (inv_pos.mpr hd_pos)
    simpa [ν, scaledStdGaussianMatrix_def, scaledGaussianMatrix_eq_matrixNormalMeasure, hs] using
      matrixNormalMeasure_eq_withDensity (0 : Matrix (Fin p) (Fin q) ℝ) hU Matrix.PosDef.one
  let fReal := matrixNormalPDFReal 0 ((d : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
    (1 : Matrix (Fin q) (Fin q) ℝ)
  have hU_pd : ((d : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hd_pos)
  have hU_inv : ((d : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      (d : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have h1 : ((d : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) *
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hd_pos.ne', one_smul]
    exact Matrix.inv_eq_left_inv h1
  have hfReal_pos (Z : Matrix (Fin p) (Fin q) ℝ) : 0 < fReal Z :=
    matrixNormalPDFReal_pos 0 Z hU_pd Matrix.PosDef.one
  have hfReal_formula (Z : Matrix (Fin p) (Fin q) ℝ) :
      fReal Z =
        ((d : ℝ) / (2 * Real.pi)) ^ (((p : ℝ) * (q : ℝ)) / 2) *
          Real.exp (-((d : ℝ) * (Z * Zᵀ).trace / 2)) := by
    dsimp [fReal]
    rw [matrixNormalPDFReal_of_posDef 0 Z hU_pd Matrix.PosDef.one]
    have hdetU : ((d : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).det = (d : ℝ)⁻¹ ^ p := by
      simp
    have hinv1q : (1 : Matrix (Fin q) (Fin q) ℝ)⁻¹ = 1 := by simp
    have htr : ((1 : Matrix (Fin q) (Fin q) ℝ)⁻¹ * (Z - 0)ᵀ *
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * (Z - 0)).trace =
        (d : ℝ) * (Z * Zᵀ).trace := by
      rw [hU_inv, hinv1q]
      simp [Matrix.trace_mul_comm Zᵀ Z]
    simp only [Fintype.card_fin, hdetU, Matrix.det_one, Real.one_rpow, mul_one, htr]
    have h1 : (2 * Real.pi) ^ (-((p : ℝ) * (q : ℝ)) / 2) *
          ((d : ℝ)⁻¹ ^ p) ^ (-(q : ℝ) / 2) =
        ((d : ℝ) / (2 * Real.pi)) ^ (((p : ℝ) * (q : ℝ)) / 2) := by
      have hp1' : ((d : ℝ)⁻¹ ^ (p : ℕ)) = (d : ℝ)⁻¹ ^ (p : ℝ) := (Real.rpow_natCast _ _).symm
      rw [hp1', ← Real.rpow_mul (inv_nonneg.mpr hd_pos.le),
        Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le,
        Real.div_rpow hd_pos.le (by positivity : 0 ≤ 2 * Real.pi)]
      have he1 : -((p : ℝ) * (-(q : ℝ) / 2)) = ((p : ℝ) * (q : ℝ)) / 2 := by ring
      have he2 : -((p : ℝ) * (q : ℝ)) / 2 = -(((p : ℝ) * (q : ℝ)) / 2) := by ring
      rw [he1, he2, Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi), mul_comm, ← div_eq_mul_inv]
    rw [h1]
    have hneg : -((d : ℝ) * (Z * Zᵀ).trace) / 2 = -((d : ℝ) * (Z * Zᵀ).trace / 2) := by ring
    rw [hneg]
  have hν_vol_ac : (volume : Measure (Matrix (Fin p) (Fin q) ℝ)) ≪ ν := by
    rw [hν_eq]
    exact withDensity_absolutelyContinuous' (measurable_matrixNormalPDF _ _ _).aemeasurable
      (ae_of_all _ fun Z ↦ (matrixNormalPDF_pos 0 Z hU_pd Matrix.PosDef.one).ne')
  have hμν : μ ≪ ν := (hμ_eq ▸ withDensity_absolutelyContinuous _ _).trans hν_vol_ac
  have hrn_vol : μ.rnDeriv ν =ᵐ[volume]
      fun Z ↦ haarSubmatrixPDF p q d Z *
        (matrixNormalPDF 0 ((d : ℝ)⁻¹ • 1) 1 Z)⁻¹ := by
    rw [hμ_eq, hν_eq]
    have : SigmaFinite ((volume : Measure (Matrix (Fin p) (Fin q) ℝ)).withDensity
        (haarSubmatrixPDF p q d)) :=
      SigmaFinite.withDensity_of_ne_top' (fun Z ↦ ENNReal.ofReal_ne_top)
    have hr1 : ((volume : Measure (Matrix (Fin p) (Fin q) ℝ)).withDensity
          (haarSubmatrixPDF p q d)).rnDeriv
        ((volume : Measure (Matrix (Fin p) (Fin q) ℝ)).withDensity
          (matrixNormalPDF 0 ((d : ℝ)⁻¹ • 1) 1)) =ᵐ[volume]
        fun Z ↦ (matrixNormalPDF 0 ((d : ℝ)⁻¹ • 1) 1 Z)⁻¹ *
          ((volume : Measure (Matrix (Fin p) (Fin q) ℝ)).withDensity
            (haarSubmatrixPDF p q d)).rnDeriv volume Z :=
      Measure.rnDeriv_withDensity_right _ _ (measurable_matrixNormalPDF _ _ _).aemeasurable
        (ae_of_all _ fun Z ↦ (matrixNormalPDF_pos 0 Z hU_pd Matrix.PosDef.one).ne')
        (ae_of_all _ fun Z ↦ matrixNormalPDF_ne_top _ _ _ Z)
    have hr2 : ((volume : Measure (Matrix (Fin p) (Fin q) ℝ)).withDensity
          (haarSubmatrixPDF p q d)).rnDeriv volume =ᵐ[volume] haarSubmatrixPDF p q d :=
      Measure.rnDeriv_withDensity _ (measurable_haarSubmatrixPDF p q d)
    filter_upwards [hr1, hr2] with Z hZ1 hZ2
    rw [hZ1, hZ2, mul_comm]
  have hrn_μ : μ.rnDeriv ν =ᵐ[μ]
      fun Z ↦ haarSubmatrixPDF p q d Z *
        (matrixNormalPDF 0 ((d : ℝ)⁻¹ • 1) 1 Z)⁻¹ :=
    (hμ_eq ▸ withDensity_absolutelyContinuous _ _) hrn_vol
  let c0 : ℝ := Real.log (multivariateGamma p ((d : ℝ) / 2) /
      (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) * multivariateGamma p (((d - q : ℕ) : ℝ) / 2))) -
    (((p : ℝ) * (q : ℝ)) / 2) * Real.log ((d : ℝ) / (2 * Real.pi))
  have hd_gt : ((p : ℝ) - 1) / 2 < (d : ℝ) / 2 := by
    have : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : p ≤ d)
    linarith
  have hdq_gt : ((p : ℝ) - 1) / 2 < ((d - q : ℕ) : ℝ) / 2 := by
    have : (p : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ d - q)
    linarith
  have hG1 : 0 < multivariateGamma p ((d : ℝ) / 2) := multivariateGamma_pos hd_gt
  have hG2 : 0 < multivariateGamma p (((d - q : ℕ) : ℝ) / 2) := multivariateGamma_pos hdq_gt
  have hconst_pos : 0 < multivariateGamma p ((d : ℝ) / 2) /
      (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) * multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) := by
    positivity
  have hllr_ae : MeasureTheory.llr μ ν =ᵐ[μ]
      fun Z ↦ c0 + (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) * Real.log (1 - Z * Zᵀ).det +
        ((d : ℝ) / 2) * (Z * Zᵀ).trace) := by
    filter_upwards [hrn_μ, ae_one_sub_mul_transpose_posDef_haarSubmatrixMeasure hpd] with
      Z hZrn hZpd
    have hZdet : 0 < (1 - Z * Zᵀ).det := hZpd.det_pos
    have hg_pos : 0 < haarSubmatrixPDFReal p q d Z := by
      rw [haarSubmatrixPDFReal_of_posDef hZpd]
      positivity
    have hf_pos : 0 < fReal Z := hfReal_pos Z
    have htoReal : (μ.rnDeriv ν Z).toReal = haarSubmatrixPDFReal p q d Z / fReal Z := by
      rw [hZrn, ENNReal.toReal_mul, haarSubmatrixPDF_def, ENNReal.toReal_ofReal hg_pos.le,
        ENNReal.toReal_inv, matrixNormalPDF_eq_ofReal, ENNReal.toReal_ofReal hf_pos.le,
        div_eq_mul_inv]
    change Real.log (μ.rnDeriv ν Z).toReal = _
    rw [htoReal, Real.log_div hg_pos.ne' hf_pos.ne']
    have hg_formula : haarSubmatrixPDFReal p q d Z =
        (multivariateGamma p ((d : ℝ) / 2) /
          (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) * multivariateGamma p (((d - q : ℕ) : ℝ) / 2))) *
          (1 - Z * Zᵀ).det ^ ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) :=
      haarSubmatrixPDFReal_of_posDef hZpd
    rw [hg_formula, hfReal_formula Z,
      Real.log_mul hconst_pos.ne' (Real.rpow_pos_of_pos hZdet _).ne',
      Real.log_mul (Real.rpow_pos_of_pos (div_pos hd_pos (by positivity)) _).ne'
        (Real.exp_pos _).ne',
      Real.log_rpow hZdet,
      Real.log_rpow (div_pos hd_pos (by positivity)),
      Real.log_exp]
    dsimp [c0]
    ring
  obtain ⟨hlog_int, hlog_le⟩ := integral_log_det_one_sub_haarSubmatrixMeasure_le hpd hge
  have htr_int : Integrable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ (Z * Zᵀ).trace) μ := by
    have hcont : Continuous (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ (Z * Zᵀ).trace) :=
      (continuous_id.matrix_mul continuous_id.matrix_transpose).matrix_trace
    have hm_blk : Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
        topLeftBlock (by omega : p ≤ d) (by omega : q ≤ d) (Q : Matrix (Fin d) (Fin d) ℝ)) :=
      (measurable_topLeftBlock (by omega : p ≤ d) (by omega : q ≤ d)).comp measurable_subtype_coe
    rw [show μ = (MeasureTheory.orthogonalHaarProbMeasure d).map
        (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
          topLeftBlock (by omega : p ≤ d) (by omega : q ≤ d) (Q : Matrix (Fin d) (Fin d) ℝ)) from
      haarSubmatrixMeasure_def _ _]
    rw [integrable_map_measure hcont.aestronglyMeasurable hm_blk.aemeasurable]
    refine Integrable.of_bound (hcont.measurable.comp hm_blk).aestronglyMeasurable
      ((p : ℝ) * (q : ℝ)) (ae_of_all _ fun Q ↦ ?_)
    have htr_eq : (topLeftBlock (by omega : p ≤ d) (by omega : q ≤ d)
        (Q : Matrix (Fin d) (Fin d) ℝ) *
        (topLeftBlock (by omega : p ≤ d) (by omega : q ≤ d)
          (Q : Matrix (Fin d) (Fin d) ℝ))ᵀ).trace =
        ∑ i : Fin p, ∑ j : Fin q,
          ((Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE (by omega) i)
            (Fin.castLE (by omega) j)) ^ 2 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        topLeftBlock_apply, sq]
    have htr_nn : 0 ≤ (topLeftBlock (by omega : p ≤ d) (by omega : q ≤ d)
        (Q : Matrix (Fin d) (Fin d) ℝ) *
        (topLeftBlock (by omega : p ≤ d) (by omega : q ≤ d)
          (Q : Matrix (Fin d) (Fin d) ℝ))ᵀ).trace := by
      rw [htr_eq]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Function.comp_apply, Real.norm_of_nonneg htr_nn, htr_eq]
    calc ∑ i : Fin p, ∑ j : Fin q,
            ((Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE (by omega) i)
              (Fin.castLE (by omega) j)) ^ 2
        ≤ ∑ _i : Fin p, ∑ _j : Fin q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hQ : (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
            (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
          have hd1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦
            M (Fin.castLE (by omega : p ≤ d) i) (Fin.castLE (by omega : p ≤ d) i)) hQ
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hd1
          rw [sq]
          exact (Finset.single_le_sum (f := fun r : Fin d ↦
            (Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE (by omega : p ≤ d) i) r *
              (Q : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE (by omega : p ≤ d) i) r)
            (fun _ _ ↦ mul_self_nonneg _)
            (Finset.mem_univ (Fin.castLE (by omega : q ≤ d) j))).trans_eq hd1
      _ = (p : ℝ) * (q : ℝ) := by simp
  have hrhs_int : Integrable (fun Z : Matrix (Fin p) (Fin q) ℝ ↦
      c0 + (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) * Real.log (1 - Z * Zᵀ).det +
        ((d : ℝ) / 2) * (Z * Zᵀ).trace)) μ :=
    (integrable_const _).add ((hlog_int.const_mul _).add (htr_int.const_mul _))
  have hllr_int : Integrable (MeasureTheory.llr μ ν) μ := hrhs_int.congr hllr_ae.symm
  rw [InformationTheory.klDiv_of_ac_of_integrable hμν hllr_int, probReal_univ,
    measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_congr_ae hllr_ae]
  have h1 : ∫ Z, (c0 + (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) * Real.log (1 - Z * Zᵀ).det +
        ((d : ℝ) / 2) * (Z * Zᵀ).trace)) ∂μ =
      (∫ _ : Matrix (Fin p) (Fin q) ℝ, c0 ∂μ) +
        ((∫ Z, (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) * Real.log (1 - Z * Zᵀ).det) ∂μ) +
          ∫ Z, ((d : ℝ) / 2) * (Z * Zᵀ).trace ∂μ) := by
    have hsub : ∫ Z, (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) * Real.log (1 - Z * Zᵀ).det +
          ((d : ℝ) / 2) * (Z * Zᵀ).trace) ∂μ =
        (∫ Z, (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) * Real.log (1 - Z * Zᵀ).det) ∂μ) +
          ∫ Z, ((d : ℝ) / 2) * (Z * Zᵀ).trace ∂μ :=
      integral_add (hlog_int.const_mul _) (htr_int.const_mul _)
    calc ∫ Z, (c0 + (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) * Real.log (1 - Z * Zᵀ).det +
            ((d : ℝ) / 2) * (Z * Zᵀ).trace)) ∂μ
        = (∫ _ : Matrix (Fin p) (Fin q) ℝ, c0 ∂μ) +
            ∫ Z, (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) * Real.log (1 - Z * Zᵀ).det +
              ((d : ℝ) / 2) * (Z * Zᵀ).trace) ∂μ :=
          integral_add (integrable_const _) ((hlog_int.const_mul _).add (htr_int.const_mul _))
      _ = _ := by rw [hsub]
  rw [h1, integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_trace_mul_transpose_haarSubmatrixMeasure (by omega) (by omega) (by omega)]
  have hcoeff_nn : 0 ≤ (((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2 := by
    have : (p : ℝ) + 1 ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p + 1 ≤ d - q)
    linarith
  have hkl_exp : c0 + (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
        (∑ i : Fin p, Real.log ((((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / ((d : ℝ) - (i.1 : ℝ)))) +
        ((d : ℝ) / 2) * (((p : ℝ) * (q : ℝ)) / (d : ℝ))) =
      ∑ i : Fin p, (Real.log (Real.Gamma (((d : ℝ) - (i.1 : ℝ)) / 2)) -
        Real.log (Real.Gamma ((((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / 2)) +
        ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
          Real.log ((((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / ((d : ℝ) - (i.1 : ℝ))) -
        ((q : ℝ) / 2) * Real.log ((d : ℝ) / 2) + (q : ℝ) / 2) := by
    have hG_div : multivariateGamma p ((d : ℝ) / 2) /
          (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) *
            multivariateGamma p (((d - q : ℕ) : ℝ) / 2)) =
        (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2))⁻¹ *
          ∏ i : Fin p, (Real.Gamma ((d : ℝ) / 2 - (i.1 : ℝ) / 2) /
            Real.Gamma (((d - q : ℕ) : ℝ) / 2 - (i.1 : ℝ) / 2)) := by
      rw [← multivariateGamma_div_multivariateGamma]
      ring
    have hlogG : Real.log (multivariateGamma p ((d : ℝ) / 2) /
          (Real.pi ^ (((p : ℝ) * (q : ℝ)) / 2) *
            multivariateGamma p (((d - q : ℕ) : ℝ) / 2))) =
        -(((p : ℝ) * (q : ℝ)) / 2) * Real.log Real.pi +
          ∑ i : Fin p, (Real.log (Real.Gamma (((d : ℝ) - (i.1 : ℝ)) / 2)) -
            Real.log (Real.Gamma ((((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / 2))) := by
      have hi1 (i : Fin p) : 0 < (d : ℝ) / 2 - (i.1 : ℝ) / 2 := by
        have : (i.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.2
        have : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : p ≤ d)
        linarith
      have hi2 (i : Fin p) : 0 < ((d - q : ℕ) : ℝ) / 2 - (i.1 : ℝ) / 2 := by
        have : (i.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.2
        have : (p : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ d - q)
        linarith
      have hterm_ne (i : Fin p) : Real.Gamma ((d : ℝ) / 2 - (i.1 : ℝ) / 2) /
          Real.Gamma (((d - q : ℕ) : ℝ) / 2 - (i.1 : ℝ) / 2) ≠ 0 :=
        div_ne_zero (Real.Gamma_pos_of_pos (hi1 i)).ne' (Real.Gamma_pos_of_pos (hi2 i)).ne'
      have hprod_ne : ∏ i : Fin p, (Real.Gamma ((d : ℝ) / 2 - (i.1 : ℝ) / 2) /
          Real.Gamma (((d - q : ℕ) : ℝ) / 2 - (i.1 : ℝ) / 2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hterm_ne i
      rw [hG_div, Real.log_mul (inv_ne_zero (Real.rpow_pos_of_pos Real.pi_pos _).ne') hprod_ne,
        Real.log_inv, Real.log_rpow Real.pi_pos, Real.log_prod (fun i _ ↦ hterm_ne i)]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Real.log_div (Real.Gamma_pos_of_pos (hi1 i)).ne' (Real.Gamma_pos_of_pos (hi2 i)).ne']
      congr 2 <;> ring_nf
    have hlog_pi_d : -(((p : ℝ) * (q : ℝ)) / 2) * Real.log Real.pi -
          (((p : ℝ) * (q : ℝ)) / 2) * Real.log ((d : ℝ) / (2 * Real.pi)) +
          ((d : ℝ) / 2) * (((p : ℝ) * (q : ℝ)) / (d : ℝ)) =
        (p : ℝ) * (-(q : ℝ) / 2 * Real.log ((d : ℝ) / 2) + (q : ℝ) / 2) := by
      have h1 : Real.log ((d : ℝ) / (2 * Real.pi)) = Real.log ((d : ℝ) / 2) - Real.log Real.pi := by
        rw [show (d : ℝ) / (2 * Real.pi) = ((d : ℝ) / 2) / Real.pi by ring,
          Real.log_div (by positivity) Real.pi_pos.ne']
      rw [h1]
      field_simp [hd_pos.ne']
      ring
    dsimp [c0]
    rw [hlogG]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [hlog_pi_d]
  have hle_step : c0 + (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
        ∫ Z, Real.log (1 - Z * Zᵀ).det ∂μ +
        ((d : ℝ) / 2) * (((p : ℝ) * (q : ℝ)) / (d : ℝ))) ≤
      c0 + (((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
        (∑ i : Fin p, Real.log ((((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / ((d : ℝ) - (i.1 : ℝ)))) +
        ((d : ℝ) / 2) * (((p : ℝ) * (q : ℝ)) / (d : ℝ))) := by
    gcongr
  refine hle_step.trans ?_
  rw [hkl_exp]
  calc ∑ i : Fin p, (Real.log (Real.Gamma (((d : ℝ) - (i.1 : ℝ)) / 2)) -
          Real.log (Real.Gamma ((((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / 2)) +
          ((((d - q : ℕ) : ℝ) - (p : ℝ) - 1) / 2) *
            Real.log ((((d - q : ℕ) : ℝ) - (i.1 : ℝ)) / ((d : ℝ) - (i.1 : ℝ))) -
          ((q : ℝ) / 2) * Real.log ((d : ℝ) / 2) + (q : ℝ) / 2)
      ≤ ∑ i : Fin p, (((p : ℝ) - 1 - 2 * (i.1 : ℝ)) * (q : ℝ) / (2 * (d : ℝ)) +
          16 * (q : ℝ) / (d : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ single_index_kl_bound hpq h4 i.2
    _ = (∑ i : Fin p, ((p : ℝ) - 1 - 2 * (i.1 : ℝ))) * ((q : ℝ) / (2 * (d : ℝ))) +
          (p : ℝ) * (16 * (q : ℝ) / (d : ℝ)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_mul, div_eq_mul_inv, mul_assoc]
    _ = 16 * ((p : ℝ) * (q : ℝ)) / (d : ℝ) := by rw [sum_fin_linear_anti_symm]; ring

/-- **Repaired Jiang–Ma KL divergence bound**:
for $p, q \ge 1$ and $4 p q \le d$,
$$D_{\mathrm{KL}}\left(\hat{Z} \,\middle\|\, \frac{1}{\sqrt{d}} \hat{G}\right)
  \le 16 \frac{pq}{d}.$$ -/
theorem klDiv_haarSubmatrix_scaledGaussian_le {p q d : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (h4 : 4 * p * q ≤ d) :
    InformationTheory.klDiv (haarSubmatrixMeasure (by nlinarith : p ≤ d) (by nlinarith : q ≤ d))
      (scaledStdGaussianMatrix p q ((Real.sqrt (d : ℝ))⁻¹)) ≤
        ENNReal.ofReal (16 * (p * q : ℝ) / d) := by
  by_cases hpq : p ≤ q
  · exact klDiv_haarSubmatrix_scaledGaussian_le_of_le hp1 hpq h4
  · have hqp : q ≤ p := by omega
    have h4' : 4 * q * p ≤ d := by nlinarith
    have hm_tr : Measurable (Matrix.transpose : Matrix (Fin q) (Fin p) ℝ →
        Matrix (Fin p) (Fin q) ℝ) := continuous_id.matrix_transpose.measurable
    have h1 := InformationTheory.klDiv_map_le
      (haarSubmatrixMeasure (by nlinarith : q ≤ d) (by nlinarith : p ≤ d))
      (scaledStdGaussianMatrix q p ((Real.sqrt (d : ℝ))⁻¹)) hm_tr
    rw [map_transpose_haarSubmatrixMeasure, map_transpose_scaledStdGaussianMatrix] at h1
    refine h1.trans ?_
    have h2 := klDiv_haarSubmatrix_scaledGaussian_le_of_le hq1 hqp h4'
    simpa [mul_comm (p : ℝ) (q : ℝ)] using h2

/-- Base-$2$ version of the repaired Jiang–Ma KL divergence bound:
for $p, q \ge 1$ and $4 p q \le d$, `klDivBits` is bounded by `ENNReal.ofReal (24 * pq / d)`. -/
theorem klDivBits_haarSubmatrix_scaledGaussian_le {p q d : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (h4 : 4 * p * q ≤ d) :
    klDivBits (haarSubmatrixMeasure (by nlinarith : p ≤ d) (by nlinarith : q ≤ d))
      (scaledStdGaussianMatrix p q ((Real.sqrt (d : ℝ))⁻¹)) ≤
        ENNReal.ofReal (24 * (p * q : ℝ) / d) := by
  have hinv_le : (Real.log 2)⁻¹ ≤ 3 / 2 := by
    have hgt : (2 / 3 : ℝ) ≤ Real.log 2 := by
      have hb := Real.exp_bound (x := (2 / 3 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb
      have hexp : Real.exp (2 / 3 : ℝ) ≤ 2 := by linarith [(abs_le.mp hb).2]
      have := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    calc (Real.log 2)⁻¹ ≤ (2 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hgt
      _ = 3 / 2 := by norm_num
  rw [klDivBits_def]
  calc ENNReal.ofReal (Real.log 2)⁻¹ *
        InformationTheory.klDiv (haarSubmatrixMeasure _ _)
          (scaledStdGaussianMatrix p q (Real.sqrt (d : ℝ))⁻¹)
      ≤ ENNReal.ofReal (3 / 2) * ENNReal.ofReal (16 * (p * q : ℝ) / d) := by
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hinv_le)
          (klDiv_haarSubmatrix_scaledGaussian_le hp1 hq1 h4)
    _ = ENNReal.ofReal (24 * (p * q : ℝ) / d) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- **Unconditional Jiang–Ma total variation bound**: for ALL $1 \le p, q \le d$,
$$d_{TV}\left(\frac{1}{\sqrt{d}} \hat{G}, \hat{Z}\right) \le 3 \sqrt{\frac{pq}{d}}.$$ -/
theorem tvDistHalf_scaledGaussian_haarSubmatrix_le {p q d : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hp : p ≤ d) (hq : q ≤ d) :
    tvDistHalf (scaledStdGaussianMatrix p q ((Real.sqrt (d : ℝ))⁻¹))
      (haarSubmatrixMeasure hp hq) ≤ 3 * Real.sqrt ((p * q : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (hp1.trans hp)
  by_cases h4 : 4 * p * q ≤ d
  · have hkl := klDiv_haarSubmatrix_scaledGaussian_le hp1 hq1 h4
    have hkl_ne_top : InformationTheory.klDiv (haarSubmatrixMeasure _ _)
        (scaledStdGaussianMatrix p q (Real.sqrt (d : ℝ))⁻¹) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
    have hpinsker := tvDistHalf_le_sqrt_half_klDiv
      (haarSubmatrixMeasure _ _) (scaledStdGaussianMatrix p q (Real.sqrt (d : ℝ))⁻¹) hkl_ne_top
    have hkl_real : (InformationTheory.klDiv (haarSubmatrixMeasure _ _)
        (scaledStdGaussianMatrix p q (Real.sqrt (d : ℝ))⁻¹)).toReal ≤
        16 * (p * q : ℝ) / d :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hkl)
    rw [tvDistHalf_comm]
    refine hpinsker.trans ?_
    calc Real.sqrt ((1 / 2 : ℝ) * (InformationTheory.klDiv (haarSubmatrixMeasure _ _)
            (scaledStdGaussianMatrix p q (Real.sqrt (d : ℝ))⁻¹)).toReal)
        ≤ Real.sqrt ((1 / 2 : ℝ) * (16 * (p * q : ℝ) / d)) := by gcongr
      _ = Real.sqrt (8 * ((p * q : ℝ) / d)) := by ring_nf
      _ ≤ Real.sqrt (9 * ((p * q : ℝ) / d)) := by gcongr; norm_num
      _ = 3 * Real.sqrt ((p * q : ℝ) / d) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  · have hlt : (d : ℝ) < 4 * ((p : ℝ) * (q : ℝ)) := by
      have h1 : d < 4 * (p * q) := by linarith [Nat.lt_of_not_ge h4]
      exact_mod_cast h1
    have hquarter : (1 / 4 : ℝ) < (p * q : ℝ) / d := by
      rw [lt_div_iff₀ hd_pos]
      linarith
    have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt ((p * q : ℝ) / d) := by
      have := Real.sqrt_le_sqrt hquarter.le
      rwa [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    calc tvDistHalf (scaledStdGaussianMatrix p q (Real.sqrt (d : ℝ))⁻¹) (haarSubmatrixMeasure hp hq)
        ≤ 1 := tvDistHalf_le_one _ _
      _ ≤ 3 * (1 / 2 : ℝ) := by norm_num
      _ ≤ 3 * Real.sqrt ((p * q : ℝ) / d) := by gcongr

end KLBound

end Papers.arxiv_2108_09887

end

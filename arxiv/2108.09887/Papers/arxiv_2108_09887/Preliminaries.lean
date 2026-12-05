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
public import PaperLib.Probability.LogSobolev.Gaussian

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Poincare
import TauCeti.Probability.Moments.Variance

/-!
# Preliminaries: Pinsker's Inequality, Gaussian Poincaré, and Shebrawi–Albadawi Trace Inequality

Formalizes the preliminary inequalities of Section 2 (`prelim.tex`) and the Gaussian
operator-norm moment bound used in the variance recurrence:

1. **Pinsker's inequality (`lem:pinsker`)**:
   - `tvDistHalf_le_sqrt_half_klDiv`: natural-log Pinsker inequality
     $d_{TV}(\mu, \nu) \le \sqrt{\frac{1}{2} D_{\mathrm{KL}}(\mu \| \nu)}$
     for finite relative entropy (`klDiv μ ν ≠ ⊤`).
   - `tvDistHalf_le_sqrt_half_klDivBits`: base-2 KL Pinsker inequality matching `prelim.tex`
     ($\log 2 \le 1$, so $D_{\mathrm{KL}}^{\mathrm{nats}} \le D_{\mathrm{KL}}^{\mathrm{bits}}$).
2. **Gaussian Poincaré inequality**:
   - `variance_le_sum_integral_fderiv_sq_pi_gaussianReal`: $C^1$ (`ContDiff ℝ 1`)
     $\mathrm{Var}(f(X)) \le \mathbb{E}\|\nabla f(X)\|_2^2$ on $\mathbb{R}^n$ via smooth
     cutoff approximation and `TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi`,
     specialized to matrices in `variance_le_sum_integral_fderiv_sq_stdGaussianMatrix`.
3. **Shebrawi–Albadawi trace inequality (`lem:trace_inequality`)**:
   - `trace_mul_pow_le_opNorm_pow_mul_trace_pow` and `trace_mul_pow_le_min`:
     for symmetric positive-semidefinite matrices $A, B \in \mathbb{R}^{n \times n}$ and $k \ge 1$,
     $\mathrm{tr}((AB)^k) \le \min(\|A\|_{\mathrm{op}}^k \mathrm{tr}(B^k),
     \|B\|_{\mathrm{op}}^k \mathrm{tr}(A^k))$.
4. **Eighth-moment operator-norm bound for standard Gaussian matrices**:
   - `integral_opNorm_pow_eight_stdGaussianMatrix_le`:
     $\mathbb{E}\|G\|_{\mathrm{op}}^8 \le C_{\mathrm{op}} \max(p, q)^4$
     for $G \sim \mathcal{G}_{p, q}$ ($p \ge 1$).

## Main declarations

- `tvDistHalf_le_sqrt_half_klDiv`, `tvDistHalf_le_sqrt_half_klDivBits`
- `variance_le_sum_integral_fderiv_sq_pi_gaussianReal`
- `variance_le_sum_integral_fderiv_sq_stdGaussianMatrix`
- `trace_mul_pow_le_opNorm_pow_mul_trace_pow`, `trace_mul_pow_le_min`
- `integral_opNorm_pow_eight_stdGaussianMatrix_le`

## Source correspondence

- `prelim.tex`:
  - `\label{lem:pinsker}`: `tvDistHalf_le_sqrt_half_klDivBits`, `tvDistHalf_le_sqrt_half_klDiv`.
  - Gaussian Poincaré inequality (lines 49–54):
    `variance_le_sum_integral_fderiv_sq_pi_gaussianReal`,
    `variance_le_sum_integral_fderiv_sq_stdGaussianMatrix`.
  - `\label{lem:trace_inequality}`: `trace_mul_pow_le_min`.

## Formalization Notes

See `README.md#formalization-notes` (KL direction in `prelim.tex` lines 11–15;
`lem:jiang_KL` is treated in `Papers/arxiv_2108_09887/JiangKL.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Filter
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix.Norms.L2Operator
open scoped MatrixOrder NNReal Topology

namespace Papers.arxiv_2108_09887

/-! ### 1. Pinsker's Inequality (`lem:pinsker`) -/

section Pinsker

/-- **Pinsker's inequality (natural-logarithm form)**:
for probability measures `μ` and `ν` with finite `klDiv μ ν`,
`tvDistHalf μ ν ≤ √((1 / 2) * (klDiv μ ν).toReal)`. -/
theorem tvDistHalf_le_sqrt_half_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : InformationTheory.klDiv μ ν ≠ ⊤) :
    tvDistHalf μ ν ≤ Real.sqrt ((1 / 2 : ℝ) * (InformationTheory.klDiv μ ν).toReal) := by
  have h := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  have htoReal : (etvDist μ ν).toReal ^ 2 ≤ 2 * (InformationTheory.klDiv μ ν).toReal := by
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin) h
    simpa [ENNReal.toReal_pow, ENNReal.toReal_mul] using hr
  have htv : (tvDistHalf μ ν) ^ 2 ≤ (1 / 2 : ℝ) * (InformationTheory.klDiv μ ν).toReal := by
    rw [tvDistHalf_def, tvDist]
    nlinarith
  exact Real.le_sqrt_of_sq_le htv

/-- **Pinsker's inequality (base-$2$ logarithm form)**:
for probability measures `μ` and `ν` with finite `klDivBits μ ν`,
`tvDistHalf μ ν ≤ √((1 / 2) * (klDivBits μ ν).toReal)`. -/
theorem tvDistHalf_le_sqrt_half_klDivBits {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDivBits μ ν ≠ ⊤) :
    tvDistHalf μ ν ≤ Real.sqrt ((1 / 2 : ℝ) * (klDivBits μ ν).toReal) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hinv_ge_one : 1 ≤ (Real.log 2)⁻¹ :=
    (one_le_inv₀ hlog2_pos).mpr hlog2_le_one
  have hkl_ne_top : InformationTheory.klDiv μ ν ≠ ⊤ := by
    intro htop
    apply hfin
    rw [klDivBits_def, htop, ENNReal.mul_top]
    simp [hlog2_pos]
  have hnats := tvDistHalf_le_sqrt_half_klDiv μ ν hkl_ne_top
  refine hnats.trans (Real.sqrt_le_sqrt ?_)
  rw [klDivBits_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hlog2_pos.le)]
  have hkl_nn : 0 ≤ (InformationTheory.klDiv μ ν).toReal := ENNReal.toReal_nonneg
  nlinarith

end Pinsker

/-! ### 2. Gaussian Poincaré Inequality on `ℝⁿ` and on Matrices -/

section Poincare

/-- **Gaussian Poincaré inequality on `ι → ℝ`**:
for a continuously differentiable (`ContDiff ℝ 1`) function `f : (ι → ℝ) → ℝ` with `f ∈ L²`
and `‖fderiv ℝ f ·‖ ∈ L²` under `Measure.pi (fun _ ↦ gaussianReal 0 1)`,
`Var[f] ≤ ∑ i, ∫ x, (fderiv ℝ f x (Pi.single i 1)) ^ 2`. -/
theorem variance_le_sum_integral_fderiv_sq_pi_gaussianReal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_mem : MemLp f 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hdf_mem : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    Var[f; Measure.pi fun _ : ι ↦ gaussianReal 0 1] ≤
      ∑ i : ι, ∫ x, (fderiv ℝ f x (Pi.single i 1)) ^ 2
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmem : ∀ i ≤ 1, MemLp (iteratedFDeriv ℝ i f) 2 μ := by
    intro i hi
    interval_cases i
    · exact hf_mem.congr_norm
        (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (.of_forall fun x ↦ norm_iteratedFDeriv_zero.symm)
    · exact hdf_mem.congr_norm
        (hf.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
        (.of_forall fun x ↦ by simp only [norm_norm, norm_iteratedFDeriv_one])
  obtain ⟨g, hg, hgL, hlim⟩ := TauCeti.exists_contDiff_hasCompactSupport_approximation
    (μ := μ) ENNReal.ofNat_ne_top (m := (1 : ℕ∞)) hf 1 le_rfl hmem
  have hvalue : Tendsto (fun n ↦ eLpNorm (g n - f) 2 μ) atTop (𝓝 0) := by
    refine (hlim 0 zero_le_one).congr fun n ↦ eLpNorm_congr_norm_ae ?_ ?_ ?_
    · exact (((hg n).1.continuous_iteratedFDeriv (by simp)).sub
        (hf.continuous_iteratedFDeriv (by simp))).aestronglyMeasurable
    · exact ((hg n).1.continuous.sub hf.continuous).aestronglyMeasurable
    · exact .of_forall fun x ↦ by
        simp only [iteratedFDeriv_zero_eq_comp, Pi.sub_apply, Function.comp_apply,
          ← map_sub, LinearIsometryEquiv.norm_map]
  have hgL2 (n : ℕ) : MemLp (g n) 2 μ :=
    (hgL n 0 zero_le_one).congr_norm (hg n).1.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ norm_iteratedFDeriv_zero)
  have hvar := tendsto_variance_of_tendsto_eLpNorm_sub hf_mem hgL2 hvalue
  let df : ι → (ι → ℝ) → ℝ := fun i x ↦ fderiv ℝ f x (Pi.single i 1)
  let dg : ι → ℕ → (ι → ℝ) → ℝ := fun i n x ↦ fderiv ℝ (g n) x (Pi.single i 1)
  have hdf_i (i : ι) : MemLp (df i) 2 μ := by
    let ei : ι → ℝ := Pi.single i 1
    have hei : ‖ei‖ ≤ 1 := by simp only [ei, Pi.norm_single, norm_one, le_rfl]
    refine (hdf_mem.const_mul 1).mono
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have h1 : |fderiv ℝ f x ei| ≤ ‖fderiv ℝ f x‖ * ‖ei‖ := (fderiv ℝ f x).le_opNorm ei
    have h2 : ‖fderiv ℝ f x‖ * ‖ei‖ ≤ ‖fderiv ℝ f x‖ := by
      simpa using mul_le_mul_of_nonneg_left hei (norm_nonneg (fderiv ℝ f x))
    simpa [df, ei, one_mul, Real.norm_eq_abs] using h1.trans h2
  have hdg_i (i : ι) (n : ℕ) : MemLp (dg i n) 2 μ := by
    let ei : ι → ℝ := Pi.single i 1
    have hei : ‖ei‖ ≤ 1 := by simp only [ei, Pi.norm_single, norm_one, le_rfl]
    have hg_norm_mem : MemLp (fun x ↦ ‖fderiv ℝ (g n) x‖) 2 μ :=
      (hgL n 1 le_rfl).congr_norm
        ((hg n).1.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
        (.of_forall fun x ↦ by simp only [norm_norm, norm_iteratedFDeriv_one])
    refine (hg_norm_mem.const_mul 1).mono
      ((((hg n).1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have h1 : |fderiv ℝ (g n) x ei| ≤ ‖fderiv ℝ (g n) x‖ * ‖ei‖ :=
      (fderiv ℝ (g n) x).le_opNorm ei
    have h2 : ‖fderiv ℝ (g n) x‖ * ‖ei‖ ≤ ‖fderiv ℝ (g n) x‖ := by
      simpa using mul_le_mul_of_nonneg_left hei (norm_nonneg (fderiv ℝ (g n) x))
    simpa [dg, ei, one_mul, Real.norm_eq_abs] using h1.trans h2
  have hlim_i (i : ι) : Tendsto (fun n ↦ eLpNorm (dg i n - df i) 2 μ) atTop (𝓝 0) := by
    let ei : ι → ℝ := Pi.single i 1
    have hle (n : ℕ) :
        eLpNorm (dg i n - df i) 2 μ ≤
          eLpNorm (iteratedFDeriv ℝ 1 (g n) - iteratedFDeriv ℝ 1 f) 2 μ := by
      refine eLpNorm_mono_ae
        ((((hg n).1.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
          ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have hdiff : dg i n x - df i x =
          (iteratedFDeriv ℝ 1 (g n) x - iteratedFDeriv ℝ 1 f x) (fun _ ↦ ei) := by
        simp [dg, df, ei, iteratedFDeriv_one_apply]
      rw [Pi.sub_apply, hdiff]
      have hnorm : ‖(iteratedFDeriv ℝ 1 (g n) x - iteratedFDeriv ℝ 1 f x) (fun _ ↦ ei)‖ ≤
          ‖iteratedFDeriv ℝ 1 (g n) x - iteratedFDeriv ℝ 1 f x‖ * ∏ _ : Fin 1, ‖ei‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      simpa [ei, Pi.norm_single] using hnorm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim 1 le_rfl)
      (fun _ ↦ bot_le) hle
  have henergy_i (i : ι) :
      Tendsto (fun n ↦ ∫ x, (dg i n x) ^ 2 ∂μ) atTop (𝓝 (∫ x, (df i x) ^ 2 ∂μ)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hdf_i i) (hdg_i i) (hlim_i i)
  have henergy :
      Tendsto (fun n ↦ ∑ i : ι, ∫ x, (dg i n x) ^ 2 ∂μ) atTop
        (𝓝 (∑ i : ι, ∫ x, (df i x) ^ 2 ∂μ)) := by
    classical
    have hsum : ∀ s : Finset ι,
        Tendsto (fun n ↦ ∑ i ∈ s, ∫ x, (dg i n x) ^ 2 ∂μ) atTop
          (𝓝 (∑ i ∈ s, ∫ x, (df i x) ^ 2 ∂μ)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simpa [Finset.sum_insert ha] using (henergy_i a).add ih
    exact hsum Finset.univ
  refine le_of_tendsto_of_tendsto' hvar henergy fun n ↦ ?_
  obtain ⟨A, hA⟩ := (hg n).2.exists_bound_of_continuous (hg n).1.continuous
  obtain ⟨B, hB⟩ := ((hg n).2.fderiv ℝ).exists_bound_of_continuous
    ((hg n).1.continuous_fderiv one_ne_zero)
  refine TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi (hg n).1
    ⟨A, fun x ↦ by simpa only [Real.norm_eq_abs] using hA x⟩
    ⟨B, fun x i ↦ ?_⟩
  have h1 : |fderiv ℝ (g n) x (Pi.single i 1)| ≤ ‖fderiv ℝ (g n) x‖ * ‖(Pi.single i 1 : ι → ℝ)‖ :=
    (fderiv ℝ (g n) x).le_opNorm _
  have h2 : ‖fderiv ℝ (g n) x‖ * ‖(Pi.single i 1 : ι → ℝ)‖ ≤ B := by
    simpa [Pi.norm_single] using hB x
  exact h1.trans h2

/-- **Gaussian Poincaré inequality for `stdGaussianMatrix m n`**:
for any continuously differentiable (`ContDiff ℝ 1`) function `f : Matrix (Fin m) (Fin n) ℝ → ℝ`
with `f ∈ L²` and `‖fderiv ℝ f ·‖ ∈ L²`,
`Var[f; stdGaussianMatrix m n] ≤ ∑ i, ∑ j, ∫ G, (fderiv ℝ f G (Matrix.single i j 1)) ^ 2`. -/
theorem variance_le_sum_integral_fderiv_sq_stdGaussianMatrix {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_mem : MemLp f 2 (TauCeti.Probability.stdGaussianMatrix m n))
    (hdf_mem : MemLp (fun G ↦ ‖fderiv ℝ f G‖) 2 (TauCeti.Probability.stdGaussianMatrix m n)) :
    Var[f; TauCeti.Probability.stdGaussianMatrix m n] ≤
      ∑ i : Fin m, ∑ j : Fin n,
        ∫ G, (fderiv ℝ f G (Matrix.single i j 1)) ^ 2
          ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
  let eMat : (Fin m × Fin n → ℝ) ≃L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    { toFun := fun x ↦ Matrix.of fun i j ↦ x (i, j)
      invFun := fun G p ↦ G p.1 p.2
      left_inv := fun x ↦ by ext ⟨i, j⟩; rfl
      right_inv := fun G ↦ by ext i j; rfl
      map_add' := fun x y ↦ by ext i j; rfl
      map_smul' := fun c x ↦ by ext i j; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        change Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ fun p : Fin m × Fin n ↦ G p.1 p.2)
        fun_prop }
  let μπ : Measure (Fin m × Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hmp : MeasurePreserving eMat μπ (TauCeti.Probability.stdGaussianMatrix m n) :=
    TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix m n
  let g : (Fin m × Fin n → ℝ) → ℝ := fun x ↦ f (eMat x)
  have hg_cd : ContDiff ℝ 1 g := hf.comp (eMat.contDiff.of_le le_top)
  have hg_mem : MemLp g 2 μπ := hf_mem.comp_measurePreserving hmp
  have hdg_eq (x : Fin m × Fin n → ℝ) :
      fderiv ℝ g x = (fderiv ℝ f (eMat x)).comp eMat.toContinuousLinearMap :=
    ((hf.differentiable one_ne_zero (eMat x)).hasFDerivAt.comp x eMat.hasFDerivAt).fderiv
  have hdg_mem : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μπ := by
    have hnorm_mem : MemLp (fun x ↦ ‖fderiv ℝ f (eMat x)‖) 2 μπ :=
      hdf_mem.comp_measurePreserving hmp
    exact (hnorm_mem.const_mul ‖(eMat : (Fin m × Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ)‖).mono
      (hg_cd.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity), mul_comm,
          hdg_eq x]
        exact ContinuousLinearMap.opNorm_comp_le _ _)
  have hpoinc := variance_le_sum_integral_fderiv_sq_pi_gaussianReal hg_cd hg_mem hdg_mem
  have hvar_eq : Var[f; TauCeti.Probability.stdGaussianMatrix m n] = Var[g; μπ] := by
    rw [← hmp.map_eq, variance_map hf.continuous.measurable.aemeasurable
      hmp.measurable.aemeasurable]
    rfl
  rw [hvar_eq]
  refine hpoinc.trans_eq ?_
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsingle : eMat (Pi.single p (1 : ℝ)) = Matrix.single p.1 p.2 (1 : ℝ) := by
    ext i j
    change (Pi.single p (1 : ℝ) : Fin m × Fin n → ℝ) (i, j) = Matrix.single p.1 p.2 (1 : ℝ) i j
    simp only [Pi.single_apply, Matrix.single_apply, Prod.ext_iff]
    split_ifs <;> tauto
  have hcont : Continuous fun G : Matrix (Fin m) (Fin n) ℝ ↦
      (fderiv ℝ f G (Matrix.single p.1 p.2 1)) ^ 2 :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [hdg_eq x, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsingle]

end Poincare

/-! ### 3. Shebrawi–Albadawi Trace Inequality (`lem:trace_inequality`) -/

section TraceInequality

/-- If $0 \le X \le Y$ in the Loewner order on real symmetric matrices, then
$\mathrm{tr}(X^k) \le \mathrm{tr}(Y^k)$ for all $k \in \mathbb{N}$. -/
theorem trace_pow_le_of_posSemidef_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosSemidef) (hXY : X ≤ Y) (k : ℕ) :
    (X ^ k).trace ≤ (Y ^ k).trace := by
  have hY : Y.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp ((Matrix.nonneg_iff_posSemidef.mpr hX).trans hXY)
  rw [Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hX.isHermitian,
    Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hY.isHermitian]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig_X : hX.isHermitian.eigenvalues (e i) = hX.isHermitian.eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  have heig_Y : hY.isHermitian.eigenvalues (e i) = hY.isHermitian.eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [heig_X, heig_Y]
  have hXnn : 0 ≤ hX.isHermitian.eigenvalues₀ i := by
    rw [← heig_X]
    exact hX.eigenvalues_nonneg _
  have hmono : hX.isHermitian.eigenvalues₀ i ≤ hY.isHermitian.eigenvalues₀ i := by
    have hdiff : (Y - X).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hXY)
    have hquad : ∀ v : EuclideanSpace ℝ n,
        RCLike.re ⟪(Matrix.toEuclideanLin X) v, v⟫_ℝ ≤
          RCLike.re ⟪(Matrix.toEuclideanLin Y) v, v⟫_ℝ := fun v ↦ by
      have h0 : 0 ≤ dotProduct v.ofLp ((Y - X) *ᵥ v.ofLp) := by
        simpa using hdiff.dotProduct_mulVec_nonneg v.ofLp
      simp only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h0
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
        using h0
    have hTx := Matrix.isSymmetric_toEuclideanLin_iff.mpr hX.isHermitian
    have hTy := Matrix.isSymmetric_toEuclideanLin_iff.mpr hY.isHermitian
    exact LinearMap.IsSymmetric.eigenvalue_mono hTx hTy finrank_euclideanSpace hquad i
  exact pow_le_pow_left₀ hXnn hmono k

/-- For any real Hermitian (symmetric) matrix $A$, $A \le \|A\|_{\mathrm{op}} \cdot 1$
in the Loewner order. -/
theorem isHermitian_le_l2_opNorm_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A ≤ ‖A‖ • (1 : Matrix n n ℝ) := by
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hA.eq]
  · intro x
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
    have hv_norm : ‖v‖ ^ 2 = dotProduct x x := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, dotProduct, sq]
    have hcs : |dotProduct x (A *ᵥ x)| ≤ ‖A‖ * dotProduct x x := by
      have hinner : dotProduct x (A *ᵥ x) = ⟪v, A.toEuclideanLin v⟫_ℝ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, v, dotProduct_comm]
      rw [hinner]
      calc |⟪v, A.toEuclideanLin v⟫_ℝ| = ‖⟪v, A.toEuclideanLin v⟫_ℝ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖A‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec v) (norm_nonneg v)
        _ = ‖A‖ * (‖v‖ ^ 2) := by ring
        _ = ‖A‖ * dotProduct x x := by rw [hv_norm]
    have hbound := (abs_le.mp hcs).2
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact hbound

/-- **Shebrawi–Albadawi trace inequality (one-sided form)**:
for real symmetric positive-semidefinite matrices $A, B$ and $k \ge 1$,
$\mathrm{tr}((A B)^k) \le \|A\|_{\mathrm{op}}^k \mathrm{tr}(B^k)$. -/
theorem trace_mul_pow_le_opNorm_pow_mul_trace_pow {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    ((A * B) ^ k).trace ≤ ‖A‖ ^ k * (B ^ k).trace := by
  let S := CFC.sqrt B
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hS_sq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hS_tr : Sᵀ = S := by simpa using hS_herm.eq
  have hcyc : ((A * B) ^ k).trace = ((S * A * S) ^ k).trace := by
    have hB_fac : A * B = (A * S) * S := by rw [← hS_sq, Matrix.mul_assoc]
    have hSAS : S * A * S = S * (A * S) := by rw [Matrix.mul_assoc]
    rw [hB_fac, hSAS]
    exact Matrix.trace_mul_pow_comm_of_ne_zero (A * S) S (Nat.one_le_iff_ne_zero.mp hk)
  have hSAS_psd : (S * A * S).PosSemidef := by
    simpa [hS_tr] using hA.mul_mul_conjTranspose_same S
  have hA_le : A ≤ ‖A‖ • (1 : Matrix n n ℝ) := isHermitian_le_l2_opNorm_smul_one hA.isHermitian
  have hSAS_le : S * A * S ≤ ‖A‖ • B := by
    have hdiff : (‖A‖ • (1 : Matrix n n ℝ) - A).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hA_le)
    have hcong : (S * (‖A‖ • (1 : Matrix n n ℝ) - A) * S).PosSemidef := by
      simpa [hS_tr] using hdiff.mul_mul_conjTranspose_same S
    have heq : S * (‖A‖ • (1 : Matrix n n ℝ) - A) * S = ‖A‖ • B - S * A * S := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hS_sq]
    rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, ← heq]
    exact hcong
  have htr_mono := trace_pow_le_of_posSemidef_le hSAS_psd hSAS_le k
  rw [hcyc]
  refine htr_mono.trans_eq ?_
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul]

/-- **Shebrawi–Albadawi trace inequality**:
for real symmetric positive-semidefinite matrices $A, B$ and $k \ge 1$,
$\mathrm{tr}((AB)^k) \le \min(\|A\|_{\mathrm{op}}^k \mathrm{tr}(B^k),
\|B\|_{\mathrm{op}}^k \mathrm{tr}(A^k))$. -/
theorem trace_mul_pow_le_min {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    ((A * B) ^ k).trace ≤ min (‖A‖ ^ k * (B ^ k).trace) (‖B‖ ^ k * (A ^ k).trace) := by
  refine le_min (trace_mul_pow_le_opNorm_pow_mul_trace_pow hA hB hk) ?_
  rw [Matrix.trace_mul_pow_comm_of_ne_zero A B (Nat.one_le_iff_ne_zero.mp hk)]
  exact trace_mul_pow_le_opNorm_pow_mul_trace_pow hB hA hk

end TraceInequality

/-! ### 4. Eighth-Moment Operator-Norm Bound for Standard Gaussian Matrices -/

section GaussianOpNormMoment

private lemma pow_eight_abs (x : ℝ) : |x| ^ 8 = x ^ 8 := by
  have h : (8 : ℕ) = 2 * 4 := rfl
  rw [h, pow_mul, sq_abs, ← pow_mul]

private lemma add_pow_eight_le (a b : ℝ) :
    (a + b) ^ 8 ≤ 128 * (a ^ 8 + b ^ 8) := by
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h4 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h8 : (a ^ 4 + b ^ 4) ^ 2 ≤ 2 * (a ^ 8 + b ^ 8) := by nlinarith [sq_nonneg (a ^ 4 - b ^ 4)]
  calc (a + b) ^ 8 = ((a + b) ^ 2) ^ 4 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    _ = 16 * ((a ^ 2 + b ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ 16 * (2 * (a ^ 4 + b ^ 4)) ^ 2 := by gcongr
    _ = 64 * (a ^ 4 + b ^ 4) ^ 2 := by ring
    _ ≤ 64 * (2 * (a ^ 8 + b ^ 8)) := by gcongr
    _ = 128 * (a ^ 8 + b ^ 8) := by ring

/-- Any sub-Gaussian random variable `X` (`HasSubgaussianMGF X c μ` with `c > 0` and
`IsProbabilityMeasure μ`) satisfies `𝔼[X ^ 8] ≤ 1935360 * c ^ 4`. -/
private lemma integral_pow_eight_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hX_sub : HasSubgaussianMGF X c μ) :
    Integrable (fun x ↦ X x ^ 8) μ ∧ ∫ x, X x ^ 8 ∂μ ≤ 1935360 * (c : ℝ) ^ 4 := by
  let t : ℝ := (Real.sqrt (2 * (c : ℝ)))⁻¹
  have hc_pos : 0 < (c : ℝ) := hc
  have ht_pos : 0 < t := by positivity
  have ht_pow8 : t ^ 8 = (16 * (c : ℝ) ^ 4)⁻¹ := by
    have hsq : (Real.sqrt (2 * (c : ℝ))) ^ 2 = 2 * (c : ℝ) := Real.sq_sqrt (by positivity)
    dsimp [t]
    rw [inv_pow, show (Real.sqrt (2 * (c : ℝ))) ^ 8 = ((Real.sqrt (2 * (c : ℝ))) ^ 2) ^ 4 by ring,
      hsq]
    ring_nf
  have hpt (x : Ω) : X x ^ 8 ≤ (Nat.factorial 8 : ℝ) / t ^ 8 *
      (Real.exp (t * X x) + Real.exp (-t * X x)) := by
    have hexp_bound : |t * X x| ^ 8 / (Nat.factorial 8 : ℝ) ≤ Real.exp |t * X x| := by
      have := Real.sum_le_exp_of_nonneg (abs_nonneg (t * X x)) 9
      have hterm : |t * X x| ^ 8 / (Nat.factorial 8 : ℝ) ≤
          ∑ i ∈ Finset.range 9, |t * X x| ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum (f := fun i ↦ |t * X x| ^ i / (Nat.factorial i : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
      exact hterm.trans this
    have habs_exp : Real.exp |t * X x| ≤ Real.exp (t * X x) + Real.exp (-t * X x) := by
      rcases le_total 0 (t * X x) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-t * X x)]
      · rw [abs_of_nonpos h, neg_mul]; linarith [Real.exp_pos (t * X x)]
    have hmul : (t * X x) ^ 8 ≤ (Nat.factorial 8 : ℝ) *
        (Real.exp (t * X x) + Real.exp (-t * X x)) := by
      have h1 : (t * X x) ^ 8 / (Nat.factorial 8 : ℝ) ≤
          Real.exp (t * X x) + Real.exp (-t * X x) := by
        calc (t * X x) ^ 8 / (Nat.factorial 8 : ℝ)
            = |t * X x| ^ 8 / (Nat.factorial 8 : ℝ) := by rw [pow_eight_abs]
          _ ≤ Real.exp |t * X x| := hexp_bound
          _ ≤ Real.exp (t * X x) + Real.exp (-t * X x) := habs_exp
      calc (t * X x) ^ 8 = (t * X x) ^ 8 / (Nat.factorial 8 : ℝ) * (Nat.factorial 8 : ℝ) := by
            field_simp
        _ ≤ (Real.exp (t * X x) + Real.exp (-t * X x)) * (Nat.factorial 8 : ℝ) := by
            gcongr
        _ = (Nat.factorial 8 : ℝ) * (Real.exp (t * X x) + Real.exp (-t * X x)) := mul_comm _ _
    rw [mul_pow] at hmul
    calc X x ^ 8 = (t ^ 8)⁻¹ * (t ^ 8 * X x ^ 8) := by
          have ht8_ne : t ^ 8 ≠ 0 := (pow_pos ht_pos 8).ne'
          field_simp
      _ ≤ (t ^ 8)⁻¹ * ((Nat.factorial 8 : ℝ) * (Real.exp (t * X x) + Real.exp (-t * X x))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (Nat.factorial 8 : ℝ) / t ^ 8 * (Real.exp (t * X x) + Real.exp (-t * X x)) := by ring
  have hint_pos : Integrable (fun x ↦ Real.exp (t * X x)) μ := hX_sub.integrable_exp_mul t
  have hint_neg : Integrable (fun x ↦ Real.exp (-t * X x)) μ := by
    simpa [neg_mul] using hX_sub.integrable_exp_mul (-t)
  have hint_rhs : Integrable (fun x ↦ (Nat.factorial 8 : ℝ) / t ^ 8 *
      (Real.exp (t * X x) + Real.exp (-t * X x))) μ :=
    (hint_pos.add hint_neg).const_mul _
  have hint_lhs : Integrable (fun x ↦ X x ^ 8) μ := by
    have hm : AEStronglyMeasurable (fun x ↦ X x ^ 8) μ :=
      (hX_sub.aestronglyMeasurable.pow 8)
    exact hint_rhs.mono' hm (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt x)
  refine ⟨hint_lhs, ?_⟩
  have hmgf_pos : ∫ x, Real.exp (t * X x) ∂μ ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) :=
    hX_sub.mgf_le t
  have hmgf_neg : ∫ x, Real.exp (-t * X x) ∂μ ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := by
    have h1 := hX_sub.mgf_le (-t)
    simpa [mgf, neg_mul] using h1
  have hct : (c : ℝ) * t ^ 2 / 2 = 1 / 4 := by
    have hsq : (Real.sqrt (2 * (c : ℝ))) ^ 2 = 2 * (c : ℝ) := Real.sq_sqrt (by positivity)
    dsimp [t]
    rw [inv_pow, hsq]
    field_simp
    ring
  have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
    have := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith [(abs_le.mp this).2]
  have hcalc : ∫ x, X x ^ 8 ∂μ ≤ (Nat.factorial 8 : ℝ) / t ^ 8 * (2 * Real.exp (1 / 4)) := by
    calc ∫ x, X x ^ 8 ∂μ ≤ ∫ x, (Nat.factorial 8 : ℝ) / t ^ 8 *
            (Real.exp (t * X x) + Real.exp (-t * X x)) ∂μ :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (Nat.factorial 8 : ℝ) / t ^ 8 *
            (∫ x, Real.exp (t * X x) ∂μ + ∫ x, Real.exp (-t * X x) ∂μ) := by
          rw [integral_const_mul, integral_add hint_pos hint_neg]
      _ ≤ (Nat.factorial 8 : ℝ) / t ^ 8 *
            (Real.exp ((c : ℝ) * t ^ 2 / 2) + Real.exp ((c : ℝ) * t ^ 2 / 2)) := by
          gcongr
      _ = (Nat.factorial 8 : ℝ) / t ^ 8 * (2 * Real.exp (1 / 4)) := by rw [hct]; ring
  refine hcalc.trans ?_
  rw [ht_pow8]
  have hfac : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hfac]
  calc 40320 / (16 * (c : ℝ) ^ 4)⁻¹ * (2 * Real.exp (1 / 4))
      ≤ 40320 * (16 * (c : ℝ) ^ 4) * (2 * (3 / 2 : ℝ)) := by
        rw [div_inv_eq_mul]
        gcongr
    _ = 1935360 * (c : ℝ) ^ 4 := by ring

/-- **Eighth-moment operator-norm bound for standard Gaussian matrices**:
for $p \ge 1$, any $q \in \mathbb{N}$, and $G \sim \mathcal{G}_{p, q}$, the Euclidean operator
norm $\|G\|_{\mathrm{op}}$ has finite $8$th moment and
$\mathbb{E}\|G\|_{\mathrm{op}}^8 \le C_{\mathrm{op}} \max(p, q)^4$,
with $C_{\mathrm{op}} = 279936000$. -/
theorem integral_opNorm_pow_eight_stdGaussianMatrix_le {p q : ℕ} (hp : 1 ≤ p) :
    Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦ ‖G‖ ^ 8)
        (TauCeti.Probability.stdGaussianMatrix p q) ∧
      ∫ G : Matrix (Fin p) (Fin q) ℝ, ‖G‖ ^ 8
          ∂(TauCeti.Probability.stdGaussianMatrix p q) ≤
        279936000 * (max (p : ℝ) (q : ℝ)) ^ 4 := by
  let μ := TauCeti.Probability.stdGaussianMatrix p q
  let γ := stdGaussian (EuclideanSpace ℝ (Fin p × Fin q))
  let Iₚ : Matrix (Fin p) (Fin p) ℝ := 1
  let Iq : Matrix (Fin q) (Fin q) ℝ := 1
  let φ : EuclideanSpace ℝ (Fin p × Fin q) → ℝ := fun x ↦
    ‖(Iₚ * (Matrix.of fun i j ↦ x.ofLp (i, j)) * Iq).toEuclideanLin.toContinuousLinearMap‖
  have hlip_base := TauCeti.Probability.lipschitzWith_opNorm_mul_mul Iₚ Iq
  have hnorm1_p : ‖Iₚ.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Iₚ‖ ≤ 1
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact Matrix.l2_opNorm_one_le
  have hnorm1_q : ‖Iq.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Iq‖ ≤ 1
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact Matrix.l2_opNorm_one_le
  have hlip : LipschitzWith 1 φ := by
    refine hlip_base.weaken ?_
    have hmul : ‖Iₚ.toEuclideanLin.toContinuousLinearMap‖ *
        ‖Iq.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      calc ‖Iₚ.toEuclideanLin.toContinuousLinearMap‖ * ‖Iq.toEuclideanLin.toContinuousLinearMap‖
          ≤ 1 * 1 := mul_le_mul hnorm1_p hnorm1_q (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact_mod_cast hmul
  have hsub := hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hlip
  have hpow8 := integral_pow_eight_le_of_hasSubgaussianMGF (c := 1) one_pos (by simpa using hsub)
  have hchevet := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le Iₚ Iq
  have htr_p : (Iₚᵀ * Iₚ).trace = (p : ℝ) := by simp [Iₚ, Matrix.trace]
  have htr_q : (Iqᵀ * Iq).trace = (q : ℝ) := by simp [Iq, Matrix.trace]
  have hmean_nn : 0 ≤ ∫ G : Matrix (Fin p) (Fin q) ℝ,
      ‖(Iₚ * G * Iq).toEuclideanLin.toContinuousLinearMap‖ ∂μ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hmean_le : ∫ G : Matrix (Fin p) (Fin q) ℝ,
      ‖(Iₚ * G * Iq).toEuclideanLin.toContinuousLinearMap‖ ∂μ ≤
      2 * Real.sqrt (max (p : ℝ) (q : ℝ)) := by
    refine hchevet.trans ?_
    rw [htr_p, htr_q]
    have hsp : Real.sqrt (p : ℝ) ≤ Real.sqrt (max (p : ℝ) (q : ℝ)) :=
      Real.sqrt_le_sqrt (le_max_left _ _)
    have hsq : Real.sqrt (q : ℝ) ≤ Real.sqrt (max (p : ℝ) (q : ℝ)) :=
      Real.sqrt_le_sqrt (le_max_right _ _)
    calc ‖Iₚ.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (q : ℝ) +
          Real.sqrt (p : ℝ) * ‖Iq.toEuclideanLin.toContinuousLinearMap‖
        ≤ 1 * Real.sqrt (max (p : ℝ) (q : ℝ)) + Real.sqrt (max (p : ℝ) (q : ℝ)) * 1 := by
          gcongr
      _ = 2 * Real.sqrt (max (p : ℝ) (q : ℝ)) := by ring
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix p q
  have hφ_eq (G : Matrix (Fin p) (Fin q) ℝ) :
      φ (WithLp.toLp 2 fun r : Fin p × Fin q ↦ G r.1 r.2) = ‖G‖ := by
    have hmat : Iₚ * (Matrix.of fun i j ↦ G i j) * Iq = G := by
      ext i j; simp [Iₚ, Iq]
    change ‖(Iₚ * (Matrix.of fun i j ↦ G i j) * Iq).toEuclideanLin.toContinuousLinearMap‖ = ‖G‖
    rw [hmat]
    rfl
  have hmean_eq : ∫ y, φ y ∂γ =
      ∫ G : Matrix (Fin p) (Fin q) ℝ,
        ‖(Iₚ * G * Iq).toEuclideanLin.toContinuousLinearMap‖ ∂μ := by
    have h1 := integral_map (μ := μ) hmp.measurable.aemeasurable
      hlip.continuous.aestronglyMeasurable
    rw [hmp.map_eq] at h1
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
    rfl
  let m : ℝ := ∫ y, φ y ∂γ
  have hm_nn : 0 ≤ m := by dsimp [m]; rw [hmean_eq]; exact hmean_nn
  have hm_le : m ≤ 2 * Real.sqrt (max (p : ℝ) (q : ℝ)) := by
    dsimp [m]; rw [hmean_eq]; exact hmean_le
  have hφ_cont : Continuous fun x : EuclideanSpace ℝ (Fin p × Fin q) ↦ (φ x - m) ^ 8 :=
    (hlip.continuous.sub continuous_const).pow 8
  have hdiff_mem : Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦ (‖G‖ - m) ^ 8) μ := by
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin p × Fin q) ↦ (φ x - m) ^ 8) γ := hpow8.1
    have h1_map : Integrable (fun x : EuclideanSpace ℝ (Fin p × Fin q) ↦ (φ x - m) ^ 8)
        (μ.map (fun G : Matrix (Fin p) (Fin q) ℝ ↦
          WithLp.toLp 2 fun r : Fin p × Fin q ↦ G r.1 r.2)) :=
      hmp.map_eq.symm ▸ h1
    have h2 := (integrable_map_measure hφ_cont.aestronglyMeasurable
      hmp.measurable.aemeasurable).mp h1_map
    refine h2.congr (ae_of_all _ fun G ↦ ?_)
    simp only [Function.comp_apply, hφ_eq]
  have hdiff_int : ∫ G : Matrix (Fin p) (Fin q) ℝ, (‖G‖ - m) ^ 8 ∂μ ≤ 1935360 := by
    have h2 := hpow8.2
    simp only [NNReal.coe_one, one_pow, mul_one] at h2
    have hmap_int : ∫ G : Matrix (Fin p) (Fin q) ℝ, (‖G‖ - m) ^ 8 ∂μ =
        ∫ y, (φ y - m) ^ 8 ∂γ := by
      have hi := integral_map (μ := μ) hmp.measurable.aemeasurable hφ_cont.aestronglyMeasurable
      rw [hmp.map_eq] at hi
      rw [hi]
      refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
      simp only [hφ_eq]
    rw [hmap_int]
    exact h2
  have hpt_le (G : Matrix (Fin p) (Fin q) ℝ) : ‖G‖ ^ 8 ≤ 128 * (m ^ 8 + (‖G‖ - m) ^ 8) := by
    have h1 : ‖G‖ = m + (‖G‖ - m) := by ring
    have h2 : |m + (‖G‖ - m)| ^ 8 ≤ 128 * (|m| ^ 8 + |‖G‖ - m| ^ 8) :=
      (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 8).trans
        (add_pow_eight_le |m| |‖G‖ - m|)
    rw [← h1, pow_eight_abs, pow_eight_abs, pow_eight_abs] at h2
    exact h2
  have hcont_norm8 : Continuous (fun G : Matrix (Fin p) (Fin q) ℝ ↦ ‖G‖ ^ 8) :=
    continuous_norm.pow 8
  have hint_rhs : Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦ 128 * (m ^ 8 + (‖G‖ - m) ^ 8)) μ :=
    ((integrable_const (m ^ 8)).add hdiff_mem).const_mul 128
  have hint_lhs : Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦ ‖G‖ ^ 8) μ :=
    hint_rhs.mono' hcont_norm8.aestronglyMeasurable (ae_of_all _ fun G ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt_le G)
  refine ⟨hint_lhs, ?_⟩
  have hm8_le : m ^ 8 ≤ 256 * (max (p : ℝ) (q : ℝ)) ^ 4 := by
    have hmax_nn : 0 ≤ max (p : ℝ) (q : ℝ) := by positivity
    calc m ^ 8 ≤ (2 * Real.sqrt (max (p : ℝ) (q : ℝ))) ^ 8 :=
          pow_le_pow_left₀ hm_nn hm_le 8
      _ = 256 * ((Real.sqrt (max (p : ℝ) (q : ℝ))) ^ 2) ^ 4 := by ring
      _ = 256 * (max (p : ℝ) (q : ℝ)) ^ 4 := by rw [Real.sq_sqrt hmax_nn]
  have hmax_ge_one : (1 : ℝ) ≤ (max (p : ℝ) (q : ℝ)) ^ 4 := by
    have h1 : (1 : ℝ) ≤ max (p : ℝ) (q : ℝ) :=
      le_trans (by exact_mod_cast hp) (le_max_left _ _)
    exact one_le_pow₀ h1
  calc ∫ G : Matrix (Fin p) (Fin q) ℝ, ‖G‖ ^ 8 ∂μ
      ≤ ∫ G : Matrix (Fin p) (Fin q) ℝ, 128 * (m ^ 8 + (‖G‖ - m) ^ 8) ∂μ :=
        integral_mono hint_lhs hint_rhs hpt_le
    _ = 128 * (m ^ 8 + ∫ G : Matrix (Fin p) (Fin q) ℝ, (‖G‖ - m) ^ 8 ∂μ) := by
        rw [integral_const_mul, integral_add (integrable_const _) hdiff_mem,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ 128 * (256 * (max (p : ℝ) (q : ℝ)) ^ 4 + 1935360 * (max (p : ℝ) (q : ℝ)) ^ 4) := by
        gcongr
        nlinarith [hdiff_int, hmax_ge_one]
    _ = 247758848 * (max (p : ℝ) (q : ℝ)) ^ 4 := by ring
    _ ≤ 279936000 * (max (p : ℝ) (q : ℝ)) ^ 4 := by
        gcongr
        norm_num

end GaussianOpNormMoment

end Papers.arxiv_2108_09887

end

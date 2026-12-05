module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Joel A. Tropp, Madeleine
   Udell, "Randomized Nyström Preconditioning", arXiv:2110.02820,
   https://arxiv.org/abs/2110.02820, DOI: https://doi.org/10.1137/21m1466244. Original paper
   copyright (c) 2021 Zachary Frangella, Joel A. Tropp, Madeleine Udell, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GordonComparisonExtra
public import Papers.arxiv_2110_02820.ConditionBounds
public import Papers.arxiv_2110_02820.Defs
public import Papers.arxiv_2110_02820.Preconditioner
public import Papers.arxiv_2110_02820.RandomizedNystrom

import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.InverseGamma.Basic
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments
import TauCeti.Probability.Distributions.Wishart.Nonsingular

/-!
# Adaptive Rank Selection by Monitoring the Eigenvalue Ratio (`AdaRankRatProp`)

Proves `` (`NystromPCG.tex:378-385`, `Appendix.tex:235-246`) together with
its supporting Gordon escape tail bound and second-moment Frobenius bound for
`‖A - nystromApprox A Ω‖`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_02820.measureReal_opNorm_sub_nystromApprox_gt_le_gordon`
- `Papers.arxiv_2110_02820.integral_opNorm_sub_nystromApprox_sq_le_frobenius`
- `Papers.arxiv_2110_02820.adaRankRatProp`, `adaRankRatProp_zero`, `adaRankRatProp_of_posDef`

## Source correspondence

Adapted from `arXiv:2110.02820`:
- `` (`NystromPCG.tex:378-385`, `Appendix.tex:235-246`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_02820

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped InnerProductSpace RealInnerProductSpace Matrix MatrixOrder

private abbrev SymMat (k : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hg : Integrable g ν) : Integrable (g ∘ f) μ := by
  have hmeas := hg.aestronglyMeasurable
  rw [← hmp.map_eq] at hg hmeas
  exact (integrable_map_measure hmeas hmp.measurable.aemeasurable).mp hg

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq] at hg ⊢; exact (integral_map hmp.measurable.aemeasurable hg).symm

private lemma measurable_opNorm_sub_nystromApprox {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ := by
  have hcont : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
      ‖M.toEuclideanLin.toContinuousLinearMap‖ :=
    continuous_norm.comp Matrix.continuous_toEuclideanCLM
  exact hcont.measurable.comp
    ((continuous_const.sub continuous_id).measurable.comp (measurable_nystromApprox A))

private lemma opNorm_sub_nystromApprox_le_nthEig_zero {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (Ω : Matrix (Fin n) (Fin l) ℝ) :
    ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ≤ nthEig hA.isHermitian 0 := by
  rw [← nthEig_zero_eq_l2_opNorm (posSemidef_sub_nystromApprox hA Ω)]
  refine nthEig_le_of_le (posSemidef_sub_nystromApprox hA Ω).isHermitian hA.isHermitian ?_ 0
  rw [Matrix.le_iff, sub_sub_cancel]; exact posSemidef_nystromApprox hA Ω

private lemma continuous_l2_opNorm_pow4 (r k : ℕ) :
    Continuous fun M : Matrix (Fin r) (Fin k) ℝ ↦
      ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 4 := by
  let φ : Matrix (Fin r) (Fin k) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)).pow 4

/-! ### 1. Gordon escape tail bound for Nyström error -/

section GordonEscape

private lemma exists_orthogonal_diagonal_nthEig' {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ * V = 1 ∧
      A = V * Matrix.diagonal (fun i : Fin n ↦ nthEig hA i.1) * Vᵀ := by
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let σ : Fin n ≃ Fin n := c.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := U.submatrix id σ
  have hUtU : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hVtV : Vᵀ * V = 1 := by
    ext i j
    simpa only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, σ.apply_eq_iff_eq] using congrFun (congrFun hUtU (σ i)) (σ j)
  refine ⟨V, hVtV, ?_⟩
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hA.spectral_theorem
  refine hspec.trans ?_; ext r s
  simp only [V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine (Equiv.sum_comp σ fun j ↦ U r j * hA.eigenvalues j * U s j).symm.trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  have heig : hA.eigenvalues (σ j) = nthEig hA j.1 := by
    rw [nthEig_of_lt _ j.isLt]; exact hA.eigenvalues_apply_equivOfCardEq (c j)
  rw [heig]

private lemma l2_opNorm_orthogonal_conj {n : ℕ} {V M : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) :
    ‖(V * M * Vᵀ).toEuclideanLin.toContinuousLinearMap‖ =
      ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  change ‖V * M * Vᵀ‖ = ‖M‖
  have hle1 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) : ‖Q‖ ≤ 1 := by
    have hsq : ‖Q‖ * ‖Q‖ = ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self Q,
        Matrix.conjTranspose_eq_transpose_of_trivial, hQ]
    have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    nlinarith [norm_nonneg Q]
  have hconj (Q B : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) : ‖Q * B * Qᵀ‖ ≤ ‖B‖ := by
    have hQ1 := hle1 Q hQ
    have hQt1 := hle1 Qᵀ (by rw [Matrix.transpose_transpose]; exact _root_.mul_eq_one_comm.mp hQ)
    have hm1 := Matrix.l2_opNorm_mul (Q * B) Qᵀ
    have hm2 := Matrix.l2_opNorm_mul Q B
    nlinarith [norm_nonneg Q, norm_nonneg B, norm_nonneg Qᵀ, norm_nonneg (Q * B)]
  refine le_antisymm (hconj V M hV) ?_
  have hM : M = Vᵀ * (V * M * Vᵀ) * Vᵀᵀ := by
    rw [Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one,
      ← Matrix.mul_assoc, hV, Matrix.one_mul]
  exact (congrArg norm hM).trans_le (hconj Vᵀ (V * M * Vᵀ)
    (by rw [Matrix.transpose_transpose]; exact _root_.mul_eq_one_comm.mp hV))

private lemma cfcSqrt_diagonal_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  refine CFC.sqrt_unique ?_ (Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ Real.sqrt_nonneg _).nonneg
  rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd i)

private lemma integral_sq_le_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_int : Integrable f μ)
    (hf2_int : Integrable (fun x ↦ (f x) ^ 2) μ) : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  set m : ℝ := ∫ x, f x ∂μ
  have h0 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun x ↦ (f x) ^ 2 - 2 * m * f x) μ :=
    hf2_int.sub (hf_int.const_mul (2 * m))
  rw [show (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x) ^ 2 - 2 * m * f x + m ^ 2 from
      funext fun x ↦ by ring,
    integral_add h1 (integrable_const _), integral_sub hf2_int (hf_int.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  change 0 ≤ (∫ x, (f x) ^ 2 ∂μ) - 2 * m * m + m ^ 2 at h0; nlinarith

private lemma gaussian_width_ellipsoid_le {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_def : S = {u | ‖u‖ = 1 ∧ (∀ i, d i = 0 → u i = 0) ∧
      ∑ i : Fin n, (if d i = 0 then 0 else (u i) ^ 2 / d i) ≤ δ / α})
    (hSne : S.Nonempty) :
    ∫ g : EuclideanSpace ℝ (Fin n), sSup ((fun u ↦ ⟪g, u⟫) '' S)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      Real.sqrt ((1 + δ) * ∑ i : Fin n, d i / (d i + α)) := by
  let ν := stdGaussian (EuclideanSpace ℝ (Fin n))
  let c : Fin n → ℝ := fun i ↦ (1 + δ) * d i / (d i + α)
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦
    div_nonneg (mul_nonneg (by linarith) (hd i)) (by linarith [hd i])
  have hS_unit : ∀ u ∈ S, ‖u‖ = 1 := fun u hu ↦ by rw [hS_def] at hu; exact hu.1
  have hpt (g : EuclideanSpace ℝ (Fin n)) :
      sSup ((fun u ↦ ⟪g, u⟫) '' S) ≤ Real.sqrt (∑ i : Fin n, (g i) ^ 2 * c i) := by
    refine csSup_le (hSne.image _) ?_; rintro _ ⟨u, hu, rfl⟩
    rw [hS_def] at hu; obtain ⟨hu1, hu0, hu_ell⟩ := hu
    let a : Fin n → ℝ := fun i ↦ g i * Real.sqrt (c i)
    let b : Fin n → ℝ := fun i ↦ if d i = 0 then 0 else u i / Real.sqrt (c i)
    have hinner : ⟪g, u⟫ = ∑ i : Fin n, a i * b i := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, a, b]
      by_cases hdi : d i = 0
      · simp [hdi, hu0 i hdi]
      · have hci : 0 < c i := div_pos (mul_pos (by linarith)
          (lt_of_le_of_ne (hd i) (Ne.symm hdi))) (by linarith [hd i])
        simp only [hdi, ↓reduceIte]; field_simp [(Real.sqrt_pos.mpr hci).ne']
    have ha_sum : ∑ i : Fin n, (a i) ^ 2 = ∑ i : Fin n, (g i) ^ 2 * c i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; rw [mul_pow, Real.sq_sqrt (hc_nn i)]
    have hb_sum : ∑ i : Fin n, (b i) ^ 2 ≤ 1 := by
      have hterm (i : Fin n) : (b i) ^ 2 =
          (1 / (1 + δ)) * ((u i) ^ 2 + α * (if d i = 0 then 0 else (u i) ^ 2 / d i)) := by
        dsimp [b]; by_cases hdi : d i = 0
        · simp [hdi, hu0 i hdi]
        · have hci : 0 < c i := div_pos (mul_pos (by linarith)
            (lt_of_le_of_ne (hd i) (Ne.symm hdi))) (by linarith [hd i])
          simp only [hdi, ↓reduceIte, div_pow, Real.sq_sqrt hci.le, c]
          field_simp [hdi, (by linarith : 1 + δ ≠ 0), (by linarith [hd i] : d i + α ≠ 0)]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show ∑ i : Fin n, (u i) ^ 2 = 1 by rw [← EuclideanSpace.real_norm_sq_eq, hu1, one_pow]]
      have hmul := mul_le_mul_of_nonneg_left hu_ell hα.le
      rw [mul_div_cancel₀ _ hα.ne'] at hmul
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
        (one_div_mul_cancel (by linarith))
    have hsq_le : ⟪g, u⟫ ^ 2 ≤ ∑ i : Fin n, (g i) ^ 2 * c i := by
      rw [hinner]; exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b).trans
        ((mul_le_mul_of_nonneg_left hb_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
          (by rw [mul_one, ha_sum]))
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ sSup ((fun u ↦ ⟪g, u⟫) '' S)
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ Real.sqrt (∑ i : Fin n, (g i) ^ 2 * c i)
  have hint_coord (w : Fin n → ℝ) (i : Fin n) :
      Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2 * w i)
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    integrable_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i)
      (((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).mul_const (w i))
  have hint_w (w : Fin n → ℝ) :
      Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (g i) ^ 2 * w i) ν := by
    dsimp [ν]
    rw [← map_pi_eq_stdGaussian, integrable_map_measure
      (show Continuous fun g : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (g i) ^ 2 * w i by
        fun_prop).aestronglyMeasurable (WithLp.measurable_toLp 2 _).aemeasurable]
    exact MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint_coord w i
  have hnorm_int : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖) ν := by
    have hsq : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖ ^ 2) ν := by
      simpa only [EuclideanSpace.real_norm_sq_eq, mul_one] using hint_w (fun _ ↦ 1)
    exact ((integrable_const (1 : ℝ)).add hsq).mono' continuous_norm.aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg g)]; simp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖g‖ - 1)])
  have hbdd (z : EuclideanSpace ℝ (Fin n)) : BddAbove ((fun u ↦ ⟪z, u⟫) '' S) :=
    ⟨‖z‖, by
      rintro _ ⟨u, hu, rfl⟩; exact (real_inner_le_norm z u).trans (by rw [hS_unit u hu, mul_one])⟩
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    have hstep (a b : EuclideanSpace ℝ (Fin n)) : f a - f b ≤ dist a b := by
      rw [sub_le_iff_le_add]; refine csSup_le (hSne.image _) ?_; rintro _ ⟨u, hu, rfl⟩
      have h1 : ⟪a, u⟫ - ⟪b, u⟫ ≤ dist a b := by
        rw [← inner_sub_left, dist_eq_norm]
        exact (real_inner_le_norm (a - b) u).trans (by rw [hS_unit u hu, mul_one])
      linarith [le_csSup (hbdd b) ⟨u, hu, rfl⟩]
    exact abs_le.mpr ⟨by linarith [hstep y x, dist_comm x y], hstep x y⟩
  have hf_int : Integrable f ν := by
    refine hnorm_int.mono' hf_lip.continuous.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; have ⟨u₀, hu₀⟩ := hSne
    refine ⟨?_, csSup_le (hSne.image _) (by
      rintro _ ⟨u, hu, rfl⟩; exact (real_inner_le_norm g u).trans (by rw [hS_unit u hu, mul_one]))⟩
    linarith [(abs_le.mp ((abs_real_inner_le_norm g u₀).trans (by rw [hS_unit u₀ hu₀, mul_one]))).1,
      le_csSup (hbdd g) ⟨u₀, hu₀, rfl⟩]
  have hh_sq_eq : (fun g : EuclideanSpace ℝ (Fin n) ↦ (h g) ^ 2) =
      fun g ↦ ∑ i : Fin n, (g i) ^ 2 * c i := funext fun g ↦
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hc_nn i))
  have hh2_int : Integrable (fun g ↦ (h g) ^ 2) ν := hh_sq_eq ▸ hint_w c
  have hh_int : Integrable h ν :=
    ((integrable_const (1 : ℝ)).add hh2_int).mono'
      (Real.continuous_sqrt.comp (show Continuous fun g : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, (g i) ^ 2 * c i by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; simp only [Pi.add_apply]
        nlinarith [sq_nonneg (h g - 1)])
  have hh2_val : ∫ g, (h g) ^ 2 ∂ν = (1 + δ) * ∑ i : Fin n, d i / (d i + α) := by
    rw [hh_sq_eq]; dsimp [ν]
    rw [← map_pi_eq_stdGaussian, integral_map (WithLp.measurable_toLp 2 _).aemeasurable
      (show Continuous fun g : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (g i) ^ 2 * c i by
        fun_prop).aestronglyMeasurable]
    change ∫ x : Fin n → ℝ, ∑ i : Fin n, (x i) ^ 2 * c i
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = _
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_coord c i]
    have hcoord (i : Fin n) : ∫ x : Fin n → ℝ, (x i) ^ 2 * c i
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = c i := by
      rw [integral_mul_const,
        integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i)
          (continuous_pow 2).aestronglyMeasurable,
        show ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 by simpa using integral_sq_gaussianReal 0 1,
        one_mul]
    simp_rw [hcoord, c, Finset.mul_sum, mul_div_assoc]
  exact (integral_mono hf_int hh_int hpt).trans (by
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _), ← hh2_val]
    exact Real.sqrt_le_sqrt (integral_sq_le_of_integrable hh_int hh2_int))

open scoped Matrix.Norms.L2Operator in
/-- **Gordon escape tail bound for randomized Nyström error**: for `1 ≤ l`, positive semidefinite
`A : Matrix (Fin n) (Fin n) ℝ`, and `α, δ > 0`,
`ℙ[‖A - nystromApprox A Ω‖ > α / δ] ≤ exp (-(max 0 (√(l - 1 / 2) - √((1 + δ) d_eff(α))))² / 2)`.
-/
theorem measureReal_opNorm_sub_nystromApprox_gt_le_gordon {n l : ℕ} (hl : 1 ≤ l)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    (TauCeti.Probability.stdGaussianMatrix n l).real
        {Ω : Matrix (Fin n) (Fin l) ℝ | α / δ < ‖A - nystromApprox A Ω‖} ≤
      Real.exp (-(max 0 (Real.sqrt ((l : ℝ) - 1 / 2) -
        Real.sqrt ((1 + δ) * effDim A α))) ^ 2 / 2) := by
  by_cases hn : n = 0
  · subst hn
    rw [show {Ω : Matrix (Fin 0) (Fin l) ℝ | α / δ < ‖A - nystromApprox A Ω‖} = ∅ by
      ext Ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [Subsingleton.elim (A - nystromApprox A Ω) 0, norm_zero]; exact (div_pos hα hδ).le,
      measureReal_empty]; exact (Real.exp_pos _).le
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨V, hVtV, hAdiag⟩ := exists_orthogonal_diagonal_nthEig' hA.isHermitian
  let d : Fin n → ℝ := fun i ↦ nthEig hA.isHermitian i.1
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ nthEig_nonneg hA i.1
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd_nn
  have hred : (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} =
      (stdGaussianMatrix n l).real {Ω | α / δ < ‖D - nystromApprox D Ω‖} := by
    have hset : {Ω : Matrix (Fin n) (Fin l) ℝ | α / δ < ‖A - nystromApprox A Ω‖} =
        (fun Ω ↦ Vᵀ * Ω) ⁻¹' {Ω' | α / δ < ‖D - nystromApprox D Ω'‖} := by
      ext Ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [show A - nystromApprox A Ω = V * (D - nystromApprox D (Vᵀ * Ω)) * Vᵀ by
        rw [hAdiag, nystromApprox_mul_mul_transpose, Matrix.mul_sub, Matrix.sub_mul]]
      exact Iff.of_eq (congrArg (α / δ < ·) (l2_opNorm_orthogonal_conj hVtV))
    rw [hset]
    exact (measurePreserving_transpose_mul_stdGaussianMatrix (n := l) hVtV).measureReal_preimage
      (measurableSet_lt measurable_const (measurable_opNorm_sub_nystromApprox D)).nullMeasurableSet
  rw [hred, effDim_eq_sum_nthEig hA hα, ← Fin.sum_univ_eq_sum_range]
  let S : Set (EuclideanSpace ℝ (Fin n)) := {u |
    ‖u‖ = 1 ∧ (∀ i, d i = 0 → u i = 0) ∧
      ∑ i : Fin n, (if d i = 0 then 0 else (u i) ^ 2 / d i) ≤ δ / α}
  have hsub_ker : {Ω : Matrix (Fin n) (Fin l) ℝ | α / δ < ‖D - nystromApprox D Ω‖} ⊆
      {Ω : Matrix (Fin n) (Fin l) ℝ | ∃ u ∈ S, Ωᵀ *ᵥ u.ofLp = 0} := by
    intro Ω hΩ; simp only [Set.mem_ofPred_eq] at hΩ ⊢
    set E : Matrix (Fin n) (Fin n) ℝ := D - nystromApprox D Ω
    have hE_psd : E.PosSemidef := posSemidef_sub_nystromApprox hD Ω
    have hE_pos : 0 < ‖E‖ := (div_pos hα hδ).trans hΩ
    obtain ⟨v, hv1, hEv⟩ := hE_psd.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
    have hE_norm : hE_psd.isHermitian.isSymm.maxEigenvalue = ‖E‖ :=
      hE_psd.maxEigenvalue_eq_l2_opNorm
    rw [hE_norm] at hEv
    let s : Fin n → ℝ := fun i ↦ Real.sqrt (d i)
    let Sm : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal s
    have hSm : CFC.sqrt D = Sm := cfcSqrt_diagonal_nonneg hd_nn
    set Q : Matrix (Fin n) (Fin n) ℝ := (Sm * Ω).complRangeProjector
    have hE_eq : E = Sm * Q * Sm := by
      dsimp [E, Q]; rw [nystromApprox_eq_sqrt_rangeProjector_sqrt hD Ω, hSm,
        Matrix.complRangeProjector_eq_one_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
        ← hSm, CFC.sqrt_mul_sqrt_self D hD.nonneg]
    let w : Fin n → ℝ := Q *ᵥ (Sm *ᵥ v)
    have hSw : Sm *ᵥ w = ‖E‖ • v := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hE_eq, hEv]
    have hΩt_v : Ωᵀ *ᵥ v = 0 := by
      have hQ_orth : (Sm * Ω)ᵀ * Q = 0 := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_complRangeProjector,
          Matrix.transpose_zero] using
            congrArg Matrix.transpose (Matrix.complRangeProjector_mul_eq_zero (Sm * Ω))
      have h0 : (Sm * Ω)ᵀ *ᵥ w = 0 := by
        dsimp [w]; rw [Matrix.mulVec_mulVec, hQ_orth, Matrix.zero_mulVec]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec, hSw,
        Matrix.mulVec_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left hE_pos.ne'
    have hww : dotProduct w w = ‖E‖ := by
      have hdot (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
          dotProduct (M *ᵥ x) y = dotProduct x (Mᵀ *ᵥ y) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      dsimp [w]
      rw [hdot, Matrix.mulVec_mulVec, Matrix.transpose_complRangeProjector,
        Matrix.complRangeProjector_mul_self, hdot Sm v _, Matrix.diagonal_transpose,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hE_eq, hEv, dotProduct_smul, smul_eq_mul,
        hv1, mul_one]
    have hv0 (i : Fin n) (hdi : d i = 0) : v i = 0 := by
      have hi := congrFun hSw i
      simp only [Sm, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, s, hdi, Real.sqrt_zero,
        zero_mul] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left hE_pos.ne'
    have hw_sq (i : Fin n) : (w i) ^ 2 = ‖E‖ ^ 2 * (if d i = 0 then 0 else (v i) ^ 2 / d i) := by
      have hi : s i * w i = ‖E‖ * v i := by
        simpa only [Sm, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun hSw i
      by_cases hdi : d i = 0
      · simp only [hdi, ↓reduceIte, mul_zero]
        have hP_row (j : Fin n) : (Sm * Ω).rangeProjector i j = 0 := by
          rw [Matrix.rangeProjector_def, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun k _ ↦ by simp [Sm, s, hdi, Matrix.diagonal_mul]
        have hwi0 : w i = 0 := by
          have hQw : w i = (Sm *ᵥ v) i - ((Sm * Ω).rangeProjector *ᵥ (Sm *ᵥ v)) i := by
            dsimp [w, Q]; rw [Matrix.complRangeProjector_eq_one_sub, Matrix.sub_mulVec,
              Matrix.one_mulVec, Pi.sub_apply]
          rw [hQw, show (Sm *ᵥ v) i = 0 by simp [Sm, s, hdi, Matrix.mulVec_diagonal],
            zero_sub, neg_eq_zero]; simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun k _ ↦ by rw [hP_row k, zero_mul]
        rw [hwi0, zero_pow two_ne_zero]
      · have hdi_pos : 0 < d i := lt_of_le_of_ne (hd_nn i) (Ne.symm hdi)
        have hwi : w i = ‖E‖ * v i / s i :=
          (eq_div_iff (Real.sqrt_pos.mpr hdi_pos).ne').mpr (by linarith)
        simp only [hdi, ↓reduceIte]; rw [hwi, div_pow, mul_pow, Real.sq_sqrt hdi_pos.le,
          mul_div_assoc]
    have hsum_w : ‖E‖ = ‖E‖ ^ 2 * ∑ i : Fin n, (if d i = 0 then 0 else (v i) ^ 2 / d i) :=
      hww.symm.trans (by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← sq, hw_sq i])
    have hell : ∑ i : Fin n, (if d i = 0 then 0 else (v i) ^ 2 / d i) ≤ δ / α := by
      have heq : ∑ i : Fin n, (if d i = 0 then 0 else (v i) ^ 2 / d i) = ‖E‖⁻¹ := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hE_pos.ne')
        rw [← hsum_w, sq, mul_assoc, mul_inv_cancel₀ hE_pos.ne', mul_one]
      rw [heq, ← one_div]
      exact (one_div_le_one_div_of_le (div_pos hα hδ) hΩ.le).trans_eq (one_div_div α δ)
    refine ⟨WithLp.toLp 2 v, ⟨?_, hv0, hell⟩, hΩt_v⟩
    rw [EuclideanSpace.norm_eq]; change Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) = 1
    rw [show ∑ i : Fin n, ‖v i‖ ^ 2 = 1 by
      simpa only [Real.norm_eq_abs, sq_abs, ← sq, dotProduct] using hv1, Real.sqrt_one]
  by_cases hSne : S.Nonempty
  · have hS_closed : IsClosed S := by
      change IsClosed ({u : EuclideanSpace ℝ (Fin n) | ‖u‖ = 1} ∩ ({u | ∀ i, d i = 0 → u i = 0} ∩
        {u | ∑ i : Fin n, (if d i = 0 then 0 else (u i) ^ 2 / d i) ≤ δ / α}))
      refine IsClosed.inter (isClosed_eq continuous_norm continuous_const) (IsClosed.inter ?_ ?_)
      · rw [show {u : EuclideanSpace ℝ (Fin n) | ∀ i, d i = 0 → u i = 0} =
            ⋂ i : Fin n, {u | d i = 0 → u i = 0} by ext u; simp]
        refine isClosed_iInter fun i ↦ ?_; by_cases hdi : d i = 0
        · simpa [hdi] using isClosed_eq (EuclideanSpace.proj i).continuous continuous_const
        · simp [hdi]
      · let wt : Fin n → ℝ := fun i ↦ if d i = 0 then 0 else (d i)⁻¹
        refine isClosed_le ?_ continuous_const
        rw [show (fun u : EuclideanSpace ℝ (Fin n) ↦
            ∑ i : Fin n, (if d i = 0 then 0 else (u i) ^ 2 / d i)) =
            fun u ↦ ∑ i : Fin n, wt i * (u i) ^ 2 from funext fun u ↦ Finset.sum_congr rfl fun i _ ↦
              by by_cases hdi : d i = 0 <;> simp [wt, hdi, div_eq_mul_inv, mul_comm]]
        fun_prop
    have hS_cpt : IsCompact S :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset hS_closed
        fun u hu ↦ by simpa [Metric.mem_sphere] using hu.1
    exact (measureReal_mono hsub_ker).trans
      (measureReal_exists_transpose_mulVec_eq_zero_le_of_compact_sphere hl hS_cpt hSne
        (fun _ hu ↦ hu.1) (gaussian_width_ellipsoid_le hd_nn hα hδ rfl hSne))
  · rw [show {Ω : Matrix (Fin n) (Fin l) ℝ | α / δ < ‖D - nystromApprox D Ω‖} = ∅ by
      ext Ω; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hΩ ↦ let ⟨u, hu, _⟩ := hsub_ker hΩ; hSne ⟨u, hu⟩,
      measureReal_empty]; exact (Real.exp_pos _).le

end GordonEscape

/-! ### 2. Second-moment Frobenius bound for Nyström error -/

section SecondMomentFrobenius

private lemma memLp_sq_coord_pi_gaussianReal {ι : Type*} [Fintype ι] (q : ι) :
    MemLp (fun x : ι → ℝ ↦ (x q) ^ 2) 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have h4 : MemLp (fun t : ℝ ↦ t) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  have hq4 := h4.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) q)
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa [sq] using hq4.fun_mul hq4

private lemma integral_sq_sum_sq_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫ x : ι → ℝ, (∑ q : ι, c q * (x q) ^ 2) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      (∑ q : ι, c q) ^ 2 + 2 * ∑ q : ι, (c q) ^ 2 := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hint_pair (p q : ι) : Integrable (fun x : ι → ℝ ↦ c p * c q * ((x p) ^ 2 * (x q) ^ 2)) μ :=
    ((memLp_sq_coord_pi_gaussianReal p).integrable_mul
      (memLp_sq_coord_pi_gaussianReal q)).const_mul (c p * c q)
  have hexp (x : ι → ℝ) : (∑ q : ι, c q * (x q) ^ 2) ^ 2 =
      ∑ p : ι, ∑ q : ι, c p * c q * ((x p) ^ 2 * (x q) ^ 2) := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint_pair p q]
  have hinner (p : ι) : ∫ x : ι → ℝ, (∑ q : ι, c p * c q * ((x p) ^ 2 * (x q) ^ 2)) ∂μ =
      (∑ q : ι, c p * c q) + 2 * (c p) ^ 2 := by
    rw [MeasureTheory.integral_finsetSum _ fun q _ ↦ hint_pair p q]
    have hterm (q : ι) : ∫ x : ι → ℝ, c p * c q * ((x p) ^ 2 * (x q) ^ 2) ∂μ =
        c p * c q + if p = q then 2 * (c p) ^ 2 else 0 := by
      rw [integral_const_mul]; by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte]
        have h4 : ∫ x : ι → ℝ, (x p) ^ 2 * (x p) ^ 2 ∂μ = ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 := by
          simpa only [show ∀ t : ℝ, t ^ 2 * t ^ 2 = t ^ 4 by intro t; ring] using
            integral_comp_mp (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) p)
              (continuous_pow 4).aestronglyMeasurable
        rw [h4, show ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 by
          simpa only [sub_zero, NNReal.coe_one, one_pow, mul_one] using
            integral_sub_pow_four_gaussianReal 0 1]; ring
      · simp only [hpq, ↓reduceIte, add_zero]
        have hind : IndepFun (fun x : ι → ℝ ↦ (x p) ^ 2) (fun x : ι → ℝ ↦ (x q) ^ 2) μ :=
          ((iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
            (fun _ ↦ aemeasurable_id)).indepFun hpq).comp (measurable_id.pow_const 2)
            (measurable_id.pow_const 2)
        have h1 (r : ι) : ∫ x : ι → ℝ, (x r) ^ 2 ∂μ = 1 := by
          rw [integral_comp_mp (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) r)
            (continuous_pow 2).aestronglyMeasurable]; simpa using integral_sq_gaussianReal 0 1
        rw [hind.integral_fun_mul_eq_mul_integral
          ((measurable_pi_apply p).pow_const 2).aestronglyMeasurable
          ((measurable_pi_apply q).pow_const 2).aestronglyMeasurable, h1 p, h1 q, mul_one, mul_one]
    simp_rw [hterm, Finset.sum_add_distrib]; simp
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [sq, Finset.sum_mul]

private lemma lintegral_opNorm_diag_mul_gaussian_mul_pow4_le {r k : ℕ}
    {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) {lamK : ℝ} (hlam : ∀ i, d i ≤ lamK)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef) :
    let S2 : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun i : Fin r ↦ Real.sqrt (d i))
    ∫⁻ G : Matrix (Fin r) (Fin k) ℝ,
        ENNReal.ofReal (‖(S2 * G * B).toEuclideanLin.toContinuousLinearMap‖ ^ 4)
        ∂(stdGaussianMatrix r k) ≤
      ENNReal.ofReal (((∑ i : Fin r, d i) + lamK) ^ 2 * ((Bᵀ * B).trace) ^ 2) := by
  intro S2
  obtain ⟨U, hUtU, hBdiag⟩ := exists_orthogonal_diagonal_nthEig' hB.isHermitian
  let b : Fin k → ℝ := fun j ↦ nthEig hB.isHermitian j.1
  let Db : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal b
  have htrB : (Bᵀ * B).trace = ∑ j : Fin k, (b j) ^ 2 := by
    have hBtB : Bᵀ * B = U * Matrix.diagonal (fun j ↦ (b j) ^ 2) * Uᵀ := by
      rw [hBdiag, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ, hUtU, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal b), Matrix.diagonal_mul_diagonal]; simp only [sq, b]
    rw [hBtB, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  have hfrob_le (G : Matrix (Fin r) (Fin k) ℝ) :
      ‖(S2 * G * B).toEuclideanLin.toContinuousLinearMap‖ ^ 4 ≤
        (((S2 * G * B)ᵀ * (S2 * G * B)).trace) ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _)
      (l2_opNorm_le_sqrt_trace_transpose_mul (S2 * G * B)) 2
    rw [Real.sq_sqrt (trace_transpose_mul_nonneg _)] at h2
    exact (by ring : _ ^ 4 = (_ ^ 2) ^ 2).trans_le (pow_le_pow_left₀ (sq_nonneg _) h2 2)
  have hfrob_eq (G : Matrix (Fin r) (Fin k) ℝ) : ((S2 * G * B)ᵀ * (S2 * G * B)).trace =
      ∑ q : Fin r × Fin k, (d q.1 * (b q.2) ^ 2) * ((G * U) q.1 q.2) ^ 2 := by
    let M : Matrix (Fin r) (Fin k) ℝ := S2 * (G * U) * Db
    have hMB : S2 * G * B = M * Uᵀ := by
      conv_lhs => rw [hBdiag]
      dsimp [M, Db, b]; simp only [Matrix.mul_assoc]
    have htr : ((M * Uᵀ)ᵀ * (M * Uᵀ)).trace = (Mᵀ * M).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ,
        ← Matrix.mul_assoc U, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
    rw [hMB, htr, show (Mᵀ * M).trace = ∑ i : Fin r, ∑ j : Fin k, (M i j) ^ 2 by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show M i j = Real.sqrt (d i) * (G * U) i j * b j by
      simp [M, S2, Db, Matrix.diagonal_mul, Matrix.mul_diagonal], mul_pow, mul_pow,
      Real.sq_sqrt (hd i)]; ring
  let c : Fin r × Fin k → ℝ := fun q ↦ d q.1 * (b q.2) ^ 2
  have hmpE := (measurePreserving_entry_stdGaussianMatrix r k).comp
    (measurePreserving_mul_right_stdGaussianMatrix (m := r) hUtU)
  have hint_pi : Integrable (fun x : Fin r × Fin k → ℝ ↦
      (∑ q : Fin r × Fin k, c q * (x q) ^ 2) ^ 2)
      (Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) :=
    (memLp_finsetSum Finset.univ fun q _ ↦
      (memLp_sq_coord_pi_gaussianReal q).const_mul (c q)).integrable_sq
  have hcomp : (fun G : Matrix (Fin r) (Fin k) ℝ ↦ (((S2 * G * B)ᵀ * (S2 * G * B)).trace) ^ 2) =
      (fun x : Fin r × Fin k → ℝ ↦ (∑ q : Fin r × Fin k, c q * (x q) ^ 2) ^ 2) ∘
        ((fun H : Matrix (Fin r) (Fin k) ℝ ↦ fun p : Fin r × Fin k ↦ H p.1 p.2) ∘
          fun G ↦ G * U) := funext fun G ↦ by simp only [Function.comp_apply, hfrob_eq G, c]
  have hint_frob : Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦
      (((S2 * G * B)ᵀ * (S2 * G * B)).trace) ^ 2) (stdGaussianMatrix r k) := by
    rw [hcomp]; exact integrable_comp_mp hmpE hint_pi
  have hint_op : Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦
      ‖(S2 * G * B).toEuclideanLin.toContinuousLinearMap‖ ^ 4) (stdGaussianMatrix r k) :=
    hint_frob.mono' (((continuous_l2_opNorm_pow4 r k).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun G ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hfrob_le G)
  have hfrob_int : ∫ G : Matrix (Fin r) (Fin k) ℝ,
      (((S2 * G * B)ᵀ * (S2 * G * B)).trace) ^ 2 ∂(stdGaussianMatrix r k) =
      (∑ q : Fin r × Fin k, c q) ^ 2 + 2 * ∑ q : Fin r × Fin k, (c q) ^ 2 := by
    rw [show (∫ G, (((S2 * G * B)ᵀ * (S2 * G * B)).trace) ^ 2 ∂stdGaussianMatrix r k) =
        ∫ G, (fun x : Fin r × Fin k → ℝ ↦ (∑ q : Fin r × Fin k, c q * (x q) ^ 2) ^ 2)
          (((fun H : Matrix (Fin r) (Fin k) ℝ ↦ fun p : Fin r × Fin k ↦ H p.1 p.2) ∘
            fun G ↦ G * U) G) ∂stdGaussianMatrix r k from congrArg (integral _) hcomp,
      integral_comp_mp hmpE hint_pi.aestronglyMeasurable, integral_sq_sum_sq_pi_gaussianReal c]
  have hsum_c : ∑ q : Fin r × Fin k, c q = (∑ i : Fin r, d i) * (∑ j : Fin k, (b j) ^ 2) := by
    rw [Fintype.sum_prod_type]; simp_rw [c, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum_c2 : ∑ q : Fin r × Fin k, (c q) ^ 2 =
      (∑ i : Fin r, (d i) ^ 2) * (∑ j : Fin k, ((b j) ^ 2) ^ 2) := by
    rw [Fintype.sum_prod_type]; simp_rw [c, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hb4_le : ∑ j : Fin k, ((b j) ^ 2) ^ 2 ≤ (∑ j : Fin k, (b j) ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun m _ ↦ sq_nonneg (b m)) (Finset.mem_univ j)) (sq_nonneg (b j))
  have hd2_le : ∑ i : Fin r, (d i) ^ 2 ≤ lamK * ∑ i : Fin r, d i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (hlam i) (hd i)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_op (ae_of_all _ fun _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ G, ‖(S2 * G * B).toEuclideanLin.toContinuousLinearMap‖ ^ 4 ∂(stdGaussianMatrix r k)
      ≤ (∑ q : Fin r × Fin k, c q) ^ 2 + 2 * ∑ q : Fin r × Fin k, (c q) ^ 2 :=
        (integral_mono hint_op hint_frob hfrob_le).trans_eq hfrob_int
    _ ≤ ((∑ i : Fin r, d i) ^ 2 + 2 * (lamK * ∑ i : Fin r, d i)) *
          (∑ j : Fin k, (b j) ^ 2) ^ 2 := by
        rw [hsum_c, hsum_c2, mul_pow]
        linarith [mul_le_mul hd2_le hb4_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          ((Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hd2_le)]
    _ ≤ ((∑ i : Fin r, d i) + lamK) ^ 2 * ((Bᵀ * B).trace) ^ 2 := by
        rw [htrB]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg lamK]) (sq_nonneg _)

private lemma lintegral_trace_inv_sq_nonsingularWishartMeasure_le {k p : ℕ} (hk : 1 ≤ k)
    (hp : 4 ≤ p) :
    ∫⁻ W : SymMat k, ENNReal.ofReal (((W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace) ^ 2)
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 ≤
      ENNReal.ofReal ((k : ℝ) ^ 2 / (((p : ℝ) - 1) * ((p : ℝ) - 3))) := by
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hn : (k : ℝ) - 1 < (k : ℝ) + p := by linarith
  have hmeas_tr : Measurable fun B : SymMat k ↦
      ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ).trace) ^ 2) :=
    ((Finset.measurable_sum _ fun i _ ↦
      selfAdjoint.measurable_coe_apply i i).pow_const 2).ennreal_ofReal
  have hpush : ∫⁻ W : SymMat k, ENNReal.ofReal (((W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace) ^ 2)
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 =
      ∫⁻ B : SymMat k, ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ).trace) ^ 2)
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 := by
    rw [inverseWishartMeasure_def, inv_one, lintegral_map hmeas_tr measurable_symmetricInv]
    exact lintegral_congr fun W ↦ by simp [coe_symmetricInv]
  rw [hpush]
  have hcs (B : SymMat k) : ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ).trace) ^ 2) ≤
      ENNReal.ofReal (k : ℝ) *
        ∑ i : Fin k, ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ 2) :=
    (ENNReal.ofReal_le_ofReal (by
      simpa [Matrix.trace, Matrix.diag] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
          (fun _ ↦ (1 : ℝ)) (fun i : Fin k ↦ (B : Matrix (Fin k) (Fin k) ℝ) i i))).trans_eq (by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k),
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _])
  have hdiag_int (i : Fin k) :
      ∫⁻ B : SymMat k, ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ 2)
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 =
      ENNReal.ofReal (1 / (((p : ℝ) - 1) * ((p : ℝ) - 3))) := by
    have hmap := map_coe_apply_inverseWishartMeasure_one (p := k) (n := (k : ℝ) + p) hn i
    rw [show ((k : ℝ) + p - k + 1) / 2 = ((p : ℝ) + 1) / 2 by ring] at hmap
    have h1 := lintegral_map (μ := inverseWishartMeasure ((k : ℝ) + p) 1)
      (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 : ℕ)))
      ((measurable_id.pow_const 2).ennreal_ofReal) (selfAdjoint.measurable_coe_apply i i)
    rw [hmap] at h1
    have hml : ∫⁻ B : SymMat k, ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ 2)
          ∂inverseWishartMeasure ((k : ℝ) + p) 1 =
        ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (2 : ℝ))
          ∂inverseGammaMeasure (((p : ℝ) + 1) / 2) (1 / 2) :=
      h1.symm.trans (lintegral_congr fun x ↦ by norm_cast)
    rw [hml, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_rpow_inverseGammaMeasure_iff (by positivity) (by norm_num) 2).2 (by linarith))
        ((ae_pos_inverseGammaMeasure _ _).mono fun x hx ↦ Real.rpow_nonneg hx.le _),
      integral_rpow_inverseGammaMeasure (by positivity) (by norm_num) (by linarith)]
    congr 1
    have hG1 := Real.Gamma_add_one (show (((p : ℝ) - 1) / 2) ≠ 0 by linarith)
    have hG2 := Real.Gamma_add_one (show (((p : ℝ) - 3) / 2) ≠ 0 by linarith)
    have hGpos : Real.Gamma (((p : ℝ) - 3) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [show ((p : ℝ) + 1) / 2 - 2 = ((p : ℝ) - 3) / 2 by ring,
      show ((p : ℝ) + 1) / 2 = ((p : ℝ) - 1) / 2 + 1 by ring, hG1,
      show ((p : ℝ) - 1) / 2 = ((p : ℝ) - 3) / 2 + 1 by ring, hG2,
      show ((1 / 2 : ℝ) ^ (2 : ℝ)) = (1 / 4 : ℝ) by norm_num]
    field_simp [hGpos, (by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ) - 3 ≠ 0),
      (by linarith : (p : ℝ) - 3 + 2 ≠ 0)]; ring
  calc ∫⁻ B : SymMat k, ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ).trace) ^ 2)
        ∂inverseWishartMeasure ((k : ℝ) + p) 1
      ≤ ENNReal.ofReal (k : ℝ) * ∑ i : Fin k, ∫⁻ B : SymMat k,
          ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ 2)
          ∂inverseWishartMeasure ((k : ℝ) + p) 1 :=
        (lintegral_mono hcs).trans_eq (by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun i _ ↦
            ((selfAdjoint.measurable_coe_apply i i).pow_const 2).ennreal_ofReal])
    _ = ENNReal.ofReal ((k : ℝ) ^ 2 / (((p : ℝ) - 1) * ((p : ℝ) - 3))) := by
        simp_rw [hdiag_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma integrable_opNorm_sub_nystromApprox_sq {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
        ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (stdGaussianMatrix n l) := by
  refine (integrable_const (nthEig hA.isHermitian 0 ^ 2)).mono'
    ((measurable_opNorm_sub_nystromApprox (l := l) A).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun Ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_sub_nystromApprox_le_nthEig_zero hA Ω) 2

private lemma norm_tail_cast' {k r m l : ℕ} (hm : m = r)
    {A : Matrix (Fin (k + r)) (Fin (k + r)) ℝ} (hA : A.PosSemidef)
    (M : Matrix (Fin (k + r)) (Fin l) ℝ) (Ω1 : Matrix (Fin k) (Fin l) ℝ) :
    ‖(Matrix.diagonal (fun i : Fin m ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1))) *
        M.submatrix (fun i : Fin m ↦ ⟨k + i.1, by omega⟩) id *
        Ω1.pinv).toEuclideanLin.toContinuousLinearMap‖ =
      ‖(Matrix.diagonal (fun i : Fin r ↦ Real.sqrt (nthEig hA.isHermitian (k + i.1))) *
          M.submatrix (Fin.natAdd k) id * Ω1.pinv).toEuclideanLin.toContinuousLinearMap‖ := by
  subst hm; rfl

open scoped Matrix.Norms.L2Operator in
/-- **Second-moment Frobenius bound for randomized Nyström approximation**: for positive
semidefinite `A : Matrix (Fin n) (Fin n) ℝ` and split `k` with `k + 4 ≤ l` (`p = l - k ≥ 4`),
`𝔼[‖A - nystromApprox A Ω‖²] ≤ (λ_{k+1} + (k / √((p - 1)(p - 3))) * (∑_{j ≥ k} λ_j + λ_{k+1}))²`.
-/
theorem integral_opNorm_sub_nystromApprox_sq_le_frobenius {n l k : ℕ} (hkl : k + 4 ≤ l)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    let p : ℕ := l - k
    let lamK : ℝ := nthEig hA.isHermitian k
    let tailSum : ℝ := ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖ ^ 2
        ∂(TauCeti.Probability.stdGaussianMatrix n l) ≤
      (lamK + ((k : ℝ) / Real.sqrt (((p : ℝ) - 1) * ((p : ℝ) - 3))) *
        (tailSum + lamK)) ^ 2 := by
  intro p lamK tailSum
  by_cases hkn : n ≤ k
  · have hae : (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖A - nystromApprox A Ω‖ ^ 2) =ᵐ[
        stdGaussianMatrix n l] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_vecMul_injective_stdGaussianMatrix (k := n) (n := l) (by omega)]
        with Ω hΩ; simp [nystromApprox_eq_self_of_vecMul_injective hA hΩ]
    rw [integral_congr_ae hae, integral_zero]; exact sq_nonneg _
  by_cases hk0 : k = 0
  · subst hk0
    have hmono := integral_mono (integrable_opNorm_sub_nystromApprox_sq (l := l) hA)
      (integrable_const (lamK ^ 2)) fun Ω ↦
        pow_le_pow_left₀ (norm_nonneg _) (opNorm_sub_nystromApprox_le_nthEig_zero hA Ω) 2
    rw [integral_const, probReal_univ, one_smul] at hmono; exact hmono.trans_eq (by simp [lamK])
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hl : l = k + (l - k) := by omega
  have hp : 4 ≤ l - k := by omega
  have hn : n = k + (n - k) := by omega
  change ∫ Ω : Matrix (Fin n) (Fin l) ℝ,
      ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ^ 2
      ∂(stdGaussianMatrix n l) ≤
    (nthEig hA.isHermitian k +
      ((k : ℝ) / Real.sqrt ((((l - k : ℕ) : ℝ) - 1) * (((l - k : ℕ) : ℝ) - 3))) *
        ((∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j) + nthEig hA.isHermitian k)) ^ 2
  generalize l - k = p' at hl hp ⊢; generalize n - k = r at hn ⊢; subst hl; subst hn
  let d : Fin r → ℝ := fun i ↦ nthEig hA.isHermitian (k + i.1)
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ nthEig_nonneg hA _
  have hd_le : ∀ i, d i ≤ nthEig hA.isHermitian k := fun i ↦
    nthEig_antitone hA (Nat.le_add_right k i.1)
  have hsum_d : ∑ i : Fin r, d i = ∑ j ∈ Finset.Ico k (k + r), nthEig hA.isHermitian j := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ nthEig hA.isHermitian (k + m)),
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  let S2 : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun i : Fin r ↦ Real.sqrt (d i))
  let μ₁ := stdGaussianMatrix k (k + p'); let μ₂ := stdGaussianMatrix r (k + p')
  let f4 : Matrix (Fin k) (Fin (k + p')) ℝ × Matrix (Fin r) (Fin (k + p')) ℝ → ℝ :=
    fun q ↦ ‖(S2 * q.2 * q.1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 4
  have hm4 := (continuous_l2_opNorm_pow4 r k).measurable
  have hf4_meas : Measurable f4 := hm4.comp (TauCeti.measurable_matrix_mul.comp
    (((continuous_const.matrix_mul continuous_id).measurable.comp measurable_snd).prodMk
      (Matrix.measurable_pinv.comp measurable_fst)))
  let Tsum : ℝ := ∑ j ∈ Finset.Ico k (k + r), nthEig hA.isHermitian j
  let lk : ℝ := nthEig hA.isHermitian k
  have hTlk_nn : 0 ≤ Tsum + lk :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ nthEig_nonneg hA _) (nthEig_nonneg hA k)
  have hlint_prod : ∫⁻ q, ENNReal.ofReal (f4 q) ∂(μ₁.prod μ₂) ≤
      ENNReal.ofReal ((Tsum + lk) ^ 2 * ((k : ℝ) ^ 2 / (((p' : ℝ) - 1) * ((p' : ℝ) - 3)))) := by
    rw [lintegral_prod _ hf4_meas.ennreal_ofReal.aemeasurable]
    have hae_inner : ∀ᵐ Ω₁ ∂μ₁, ∫⁻ Ω₂, ENNReal.ofReal (f4 (Ω₁, Ω₂)) ∂μ₂ ≤
        ENNReal.ofReal ((Tsum + lk) ^ 2 *
          (((gramSym Ω₁ : Matrix (Fin k) (Fin k) ℝ)⁻¹).trace) ^ 2) := by
      filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p')
        (Nat.le_add_right k p')] with Ω₁ hΩ₁
      let B : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
      have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have hBtB : Bᵀ * B = (Ω₁ * Ω₁ᵀ)⁻¹ := by
        rw [show Bᵀ = B by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB_psd.isHermitian.eq,
          CFC.sqrt_mul_sqrt_self _ hΩ₁.inv.posSemidef.nonneg]
      have hm1 : Measurable fun Ω₂ : Matrix (Fin r) (Fin (k + p')) ℝ ↦ S2 * Ω₂ * Ω₁.pinv :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
      have hm2 : Measurable fun G : Matrix (Fin r) (Fin k) ℝ ↦ S2 * G * B :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
      have hL := lintegral_map (μ := μ₂) hm4.ennreal_ofReal hm1
      have hR := lintegral_map (μ := stdGaussianMatrix r k) hm4.ennreal_ofReal hm2
      rw [map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt S2 hΩ₁] at hL
      rw [show (∫⁻ Ω₂, ENNReal.ofReal (f4 (Ω₁, Ω₂)) ∂μ₂) =
          ∫⁻ G, ENNReal.ofReal (‖(S2 * G * B).toEuclideanLin.toContinuousLinearMap‖ ^ 4)
            ∂(stdGaussianMatrix r k) from hL.symm.trans hR, coe_gramSym]
      simpa only [hsum_d, hBtB] using
        lintegral_opNorm_diag_mul_gaussian_mul_pow4_le hd_nn hd_le hB_psd
    have hmapW : (stdGaussianMatrix k (k + p')).map (gramSym (k := k) (n := k + p')) =
        nonsingularWishartMeasure ((k : ℝ) + p') (1 : Matrix (Fin k) (Fin k) ℝ) := by
      rw [show ((k : ℝ) + p') = ((k + p' : ℕ) : ℝ) by push_cast; ring]
      exact map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (Nat.le_add_right k p')
    have hmeas_w : Measurable fun W : SymMat k ↦
        ENNReal.ofReal (((W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace) ^ 2) := by
      have htr_inv : Measurable fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace := by
        simpa [Function.comp_def, coe_symmetricInv, Matrix.trace, Matrix.diag] using
          (Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply (p := k) i i).comp
            measurable_symmetricInv
      exact (htr_inv.pow_const 2).ennreal_ofReal
    calc ∫⁻ Ω₁, ∫⁻ Ω₂, ENNReal.ofReal (f4 (Ω₁, Ω₂)) ∂μ₂ ∂μ₁
        ≤ ENNReal.ofReal ((Tsum + lk) ^ 2) *
            ∫⁻ W : SymMat k, ENNReal.ofReal (((W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace) ^ 2)
              ∂nonsingularWishartMeasure ((k : ℝ) + p') 1 := by
          refine (lintegral_mono_ae hae_inner).trans_eq ?_
          simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hmapW,
            lintegral_map hmeas_w (measurable_gramSym k (k + p'))]
      _ ≤ ENNReal.ofReal ((Tsum + lk) ^ 2 *
            ((k : ℝ) ^ 2 / (((p' : ℝ) - 1) * ((p' : ℝ) - 3)))) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _)]
          exact mul_le_mul_right (lintegral_trace_inv_sq_nonsingularWishartMeasure_le hk_pos hp) _
  have hf4_int : Integrable f4 (μ₁.prod μ₂) :=
    ⟨hf4_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q ↦ by dsimp [f4]; positivity)]
      exact hlint_prod.trans_lt ENNReal.ofReal_lt_top⟩
  have hf4_integral : ∫ q, f4 q ∂(μ₁.prod μ₂) ≤
      (Tsum + lk) ^ 2 * ((k : ℝ) ^ 2 / (((p' : ℝ) - 1) * ((p' : ℝ) - 3))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf4_int
      (ae_of_all _ fun q ↦ by dsimp [f4]; positivity)] at hlint_prod
    have hpR : (4 : ℝ) ≤ p' := by exact_mod_cast hp
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (by nlinarith)))).mp hlint_prod
  obtain ⟨V, hVtV, hAdiag⟩ := exists_orthogonal_diagonal_nthEig' hA.isHermitian
  let φ : Matrix (Fin (k + r)) (Fin (k + p')) ℝ →
      Matrix (Fin k) (Fin (k + p')) ℝ × Matrix (Fin r) (Fin (k + p')) ℝ :=
    fun Ω ↦ ((Vᵀ * Ω).submatrix (Fin.castAdd r) id, (Vᵀ * Ω).submatrix (Fin.natAdd k) id)
  have hmp : MeasurePreserving φ (stdGaussianMatrix (k + r) (k + p')) (μ₁.prod μ₂) :=
    (measurePreserving_splitRows_stdGaussianMatrix k r (k + p')).comp
      (measurePreserving_transpose_mul_stdGaussianMatrix hVtV)
  let Y : Matrix (Fin (k + r)) (Fin (k + p')) ℝ → ℝ :=
    fun Ω ↦ ‖(S2 * (φ Ω).2 * (φ Ω).1.pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
  have hY2_eq : (fun Ω ↦ (Y Ω) ^ 2) = f4 ∘ φ := funext fun Ω ↦ by dsimp [Y, f4]; ring
  have hY_int : Integrable Y (stdGaussianMatrix (k + r) (k + p')) :=
    integrable_comp_mp hmp (integrable_opNorm_mul_mul_pinv_sq_prod (k := k) (by omega : 2 ≤ p') S2)
  have hY2_int : Integrable (fun Ω ↦ (Y Ω) ^ 2) (stdGaussianMatrix (k + r) (k + p')) := by
    rw [hY2_eq]; exact integrable_comp_mp hmp hf4_int
  have hY2_le : ∫ Ω, (Y Ω) ^ 2 ∂(stdGaussianMatrix (k + r) (k + p')) ≤
      (Tsum + lk) ^ 2 * ((k : ℝ) ^ 2 / (((p' : ℝ) - 1) * ((p' : ℝ) - 3))) := by
    rw [show (∫ Ω, (Y Ω) ^ 2 ∂stdGaussianMatrix (k + r) (k + p')) =
        ∫ Ω, f4 (φ Ω) ∂stdGaussianMatrix (k + r) (k + p') from congrArg (integral _) hY2_eq,
      integral_comp_mp hmp hf4_meas.aestronglyMeasurable]
    exact hf4_integral
  have hcast : (Fin.castLE (Nat.le_add_right k r) : Fin k → Fin (k + r)) = Fin.castAdd r :=
    funext fun _ ↦ Fin.ext rfl
  have hae_le : ∀ᵐ Ω ∂(stdGaussianMatrix (k + r) (k + p')),
      ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
        lk ^ 2 + 2 * lk * Y Ω + (Y Ω) ^ 2 := by
    filter_upwards [(measurePreserving_fst.comp hmp).quasiMeasurePreserving.ae
      (ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p') (Nat.le_add_right k p'))]
      with Ω hΩ1
    have hblk := opNorm_sub_nystromApprox_le_block (Nat.le_add_right k r) hA hVtV hAdiag Ω
      (by simpa only [hcast, Function.comp_apply] using hΩ1)
    have hblk' : ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ≤ lk + Y Ω := by
      have h1 : ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ≤
          lk + ‖(Matrix.diagonal (fun i : Fin ((k + r) - k) ↦
            Real.sqrt (nthEig hA.isHermitian (k + i.1))) *
              (Vᵀ * Ω).submatrix (fun i : Fin ((k + r) - k) ↦ ⟨k + i.1, by omega⟩) id *
              ((Vᵀ * Ω).submatrix (Fin.castLE (Nat.le_add_right k r)) id).pinv
            ).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := hblk
      simp only [hcast] at h1
      exact h1.trans_eq (by rw [norm_tail_cast' (Nat.add_sub_cancel_left k r) hA (Vᵀ * Ω) (φ Ω).1])
    linarith [pow_le_pow_left₀ (norm_nonneg _) hblk' 2,
      show (lk + Y Ω) ^ 2 = lk ^ 2 + 2 * lk * Y Ω + (Y Ω) ^ 2 by ring]
  have h1_int : Integrable (fun Ω ↦ lk ^ 2 + 2 * lk * Y Ω) (stdGaussianMatrix (k + r) (k + p')) :=
    (integrable_const (lk ^ 2)).add (hY_int.const_mul (2 * lk))
  have hmono := integral_mono_ae (integrable_opNorm_sub_nystromApprox_sq hA)
    (h1_int.add hY2_int) hae_le
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add h1_int hY2_int, integral_add (integrable_const _) (hY_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  have hY_mean_le : ∫ Ω, Y Ω ∂(stdGaussianMatrix (k + r) (k + p')) ≤
      Real.sqrt (∫ Ω, (Y Ω) ^ 2 ∂(stdGaussianMatrix (k + r) (k + p'))) := by
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt (integral_sq_le_of_integrable hY_int hY2_int)
  have hsqrt_le : Real.sqrt (∫ Ω, (Y Ω) ^ 2 ∂(stdGaussianMatrix (k + r) (k + p'))) ≤
      ((k : ℝ) / Real.sqrt (((p' : ℝ) - 1) * ((p' : ℝ) - 3))) * (Tsum + lk) :=
    (Real.sqrt_le_sqrt hY2_le).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hTlk_nn, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg k), mul_comm])
  have hY2_nn : 0 ≤ ∫ Ω, (Y Ω) ^ 2 ∂(stdGaussianMatrix (k + r) (k + p')) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hlk_nn : 0 ≤ lk := nthEig_nonneg hA k
  calc ∫ Ω, ‖(A - nystromApprox A Ω).toEuclideanLin.toContinuousLinearMap‖ ^ 2
        ∂(stdGaussianMatrix (k + r) (k + p'))
      ≤ (lk + Real.sqrt (∫ Ω, (Y Ω) ^ 2 ∂(stdGaussianMatrix (k + r) (k + p')))) ^ 2 := by
        have := Real.sq_sqrt hY2_nn; nlinarith [hmono, hY_mean_le, hlk_nn]
    _ ≤ (lk + ((k : ℝ) / Real.sqrt (((p' : ℝ) - 1) * ((p' : ℝ) - 3))) * (Tsum + lk)) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hlk_nn (Real.sqrt_nonneg _)) (add_le_add_right hsqrt_le lk) 2

end SecondMomentFrobenius

/-! ### 3. Core tail bound for `AdaRankRatProp` -/

section CoreTailBound

private def taylor4 (x : ℝ) : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24
private def taylor5 (x : ℝ) : ℝ := taylor4 x + x ^ 5 / 120

private lemma exp_neg_le_inv_taylor5 {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (taylor5 x)⁻¹ := by
  rw [Real.exp_neg]
  have h := Real.sum_le_exp_of_nonneg hx 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  exact inv_anti₀ (by dsimp [taylor5, taylor4]; positivity)
    (by dsimp [taylor5, taylor4]; norm_num at h ⊢; linarith)

private lemma exp_neg_le_inv_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (taylor4 x)⁻¹ :=
  (exp_neg_le_inv_taylor5 hx).trans
    (inv_anti₀ (by dsimp [taylor4]; positivity) (by dsimp [taylor5]; linarith [pow_nonneg hx 5]))

private def bootSteps (m : ℕ) (a_lb : ℝ) (steps : List (ℝ × ℝ)) (u₀ : ℝ) : Prop :=
  List.foldr (fun (p : ℝ × ℝ) (f : ℝ → Prop) (u : ℝ) ↦
    0 ≤ p.1 ∧ (1 + u) * ((m : ℝ) / 2) ≤ p.1 ^ 2 ∧ p.1 ≤ a_lb ∧
      1 ≤ p.2 * taylor5 ((a_lb - p.1) ^ 2 / 2) ∧ f p.2) (fun _ ↦ True) steps u₀

private lemma gordon_bootstrap_list {m l : ℕ} {d δ a_lb : ℝ}
    (hl : 2 * m + 1 ≤ l) (hd : d ≤ (m : ℝ) / 2) (hδ0 : 0 < δ)
    (hgor : δ < Real.exp (-(max 0 (Real.sqrt ((l : ℝ) - 1 / 2) -
      Real.sqrt ((1 + δ) * d))) ^ 2 / 2))
    (ha_nn : 0 ≤ a_lb) (ha_sq : a_lb ^ 2 ≤ 2 * (m : ℝ) + 1 / 2) :
    ∀ (steps : List (ℝ × ℝ)) (u₀ : ℝ), δ < u₀ → bootSteps m a_lb steps u₀ →
      δ < (steps.foldl (fun (_ : ℝ) (p : ℝ × ℝ) ↦ p.2) u₀)
  | [], _, hu, _ => hu
  | p :: ps, u₀, hu, ⟨hb0, hbsq, hba, hu1, hrest⟩ => by
      refine gordon_bootstrap_list hl hd hδ0 hgor ha_nn ha_sq ps p.2 ?_ hrest
      have hl_ge : 2 * (m : ℝ) + 1 / 2 ≤ (l : ℝ) - 1 / 2 := by
        have : (2 * m + 1 : ℝ) ≤ l := by exact_mod_cast hl
        linarith
      have hsqrt_a : a_lb ≤ Real.sqrt ((l : ℝ) - 1 / 2) := by
        rw [← Real.sqrt_sq ha_nn]; exact Real.sqrt_le_sqrt (ha_sq.trans hl_ge)
      have hsqrt_b : Real.sqrt ((1 + δ) * d) ≤ p.1 := by
        rw [← Real.sqrt_sq hb0]
        exact Real.sqrt_le_sqrt (((mul_le_mul_of_nonneg_left hd (by linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans hbsq)
      have hgap : a_lb - p.1 ≤ max 0 (Real.sqrt ((l : ℝ) - 1 / 2) - Real.sqrt ((1 + δ) * d)) :=
        (by linarith : a_lb - p.1 ≤ _).trans (le_max_right _ _)
      have hx_le : (a_lb - p.1) ^ 2 / 2 ≤
          (max 0 (Real.sqrt ((l : ℝ) - 1 / 2) - Real.sqrt ((1 + δ) * d))) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hgap 2) two_pos.le
      exact hgor.trans_le (((Real.exp_le_exp.mpr (by linarith)).trans
        (exp_neg_le_inv_taylor5 (x := (a_lb - p.1) ^ 2 / 2) (by positivity))).trans
        ((inv_le_iff_one_le_mul₀' (by dsimp [taylor5, taylor4]; positivity)).mpr (by linarith)))

private lemma tail_effDim_linear_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {α : ℝ} (hα : 0 < α) {s k : ℕ} (hsk : s ≤ k) :
    let lam := nthEig hA.isHermitian
    let d_tail (t : ℕ) : ℝ := ∑ j ∈ Finset.Ico t n, lam j / (lam j + α)
    ∑ j ∈ Finset.Ico k n, lam j ≤ α * d_tail s + (d_tail s - ((k - s : ℕ) : ℝ)) * lam k := by
  intro lam d_tail
  by_cases hkn : k < n
  · have hsplit := (Finset.sum_Ico_consecutive (fun j ↦ lam j / (lam j + α)) hsk hkn.le).symm
    have hmid : ((k - s : ℕ) : ℝ) * (lam k / (lam k + α)) ≤
        ∑ j ∈ Finset.Ico s k, lam j / (lam j + α) := by
      rw [show ((k - s : ℕ) : ℝ) * (lam k / (lam k + α)) =
          ∑ _j ∈ Finset.Ico s k, lam k / (lam k + α) by
        simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hle : lam k ≤ lam j := nthEig_antitone hA (Finset.mem_Ico.mp hj).2.le
      rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (nthEig_nonneg hA k) hα)
        (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hα)]; nlinarith
    have htail : (∑ j ∈ Finset.Ico k n, lam j) / (lam k + α) ≤ d_tail k := by
      dsimp [d_tail]; rw [Finset.sum_div]
      exact Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (nthEig_nonneg hA j)
        (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hα)
        (by linarith [nthEig_antitone hA (Finset.mem_Ico.mp hj).1])
    have hden : 0 < lam k + α := add_pos_of_nonneg_of_pos (nthEig_nonneg hA k) hα
    have hmul := mul_le_mul_of_nonneg_right
      ((add_le_add hmid htail).trans_eq hsplit.symm) hden.le
    rw [add_mul, div_mul_cancel₀ _ hden.ne', mul_assoc, div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  · have hge : n ≤ k := not_lt.mp hkn
    rw [Finset.Ico_eq_empty_of_le hge, Finset.sum_empty,
      show lam k = 0 from nthEig_of_ge _ hge, mul_zero, add_zero]
    exact mul_nonneg hα.le (Finset.sum_nonneg fun j _ ↦
      div_nonneg (nthEig_nonneg hA j) (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hα).le)

private lemma tail_effDim_eig_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {α D : ℝ} (hα : 0 < α) {s k : ℕ} (hsk : s ≤ k)
    (hD : ∑ j ∈ Finset.Ico s n, nthEig hA.isHermitian j / (nthEig hA.isHermitian j + α) ≤ D)
    (hpos : 0 < ((k - s + 1 : ℕ) : ℝ) - D) :
    nthEig hA.isHermitian k / α ≤ D / (((k - s + 1 : ℕ) : ℝ) - D) := by
  set lam := nthEig hA.isHermitian
  by_cases hkn : k < n
  · have hsum_le : ∑ j ∈ Finset.Ico s (k + 1), lam j / (lam j + α) ≤ D :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hkn) fun j _ _ ↦
        div_nonneg (nthEig_nonneg hA j)
          (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hα).le).trans hD
    have hlow : ((k - s + 1 : ℕ) : ℝ) * (lam k / (lam k + α)) ≤
        ∑ j ∈ Finset.Ico s (k + 1), lam j / (lam j + α) := by
      rw [show ((k - s + 1 : ℕ) : ℝ) * (lam k / (lam k + α)) =
          ∑ _j ∈ Finset.Ico s (k + 1), lam k / (lam k + α) by
        simp [Finset.sum_const, Nat.card_Ico, show k + 1 - s = k - s + 1 by omega, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hle : lam k ≤ lam j := nthEig_antitone hA (by have := (Finset.mem_Ico.mp hj).2; omega)
      rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (nthEig_nonneg hA k) hα)
        (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hα)]; nlinarith
    have hden : 0 < lam k + α := add_pos_of_nonneg_of_pos (nthEig_nonneg hA k) hα
    have hmul := mul_le_mul_of_nonneg_right (hlow.trans hsum_le) hden.le
    rw [mul_assoc, div_mul_cancel₀ _ hden.ne'] at hmul; rw [div_le_div_iff₀ hα hpos]; linarith
  · rw [show lam k = 0 from nthEig_of_ge _ (not_lt.mp hkn), zero_div]
    exact div_nonneg ((Finset.sum_nonneg fun j _ ↦ div_nonneg (nthEig_nonneg hA j)
      (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hα).le).trans hD) hpos.le

private lemma d_tail_succ_le_of_eig_gt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {α D t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) {s : ℕ}
    (hD : ∑ j ∈ Finset.Ico s n, nthEig hA.isHermitian j / (nthEig hA.isHermitian j + α) ≤ D)
    (hgt : t * α < nthEig hA.isHermitian s) :
    ∑ j ∈ Finset.Ico (s + 1) n, nthEig hA.isHermitian j / (nthEig hA.isHermitian j + α) ≤
      D - t / (t + 1) := by
  set lam := nthEig hA.isHermitian
  have hsn : s < n := by
    by_contra hge
    linarith [mul_nonneg ht hα.le, show lam s = 0 from nthEig_of_ge _ (not_lt.mp hge)]
  have hsplit : ∑ j ∈ Finset.Ico s n, lam j / (lam j + α) =
      lam s / (lam s + α) + ∑ j ∈ Finset.Ico (s + 1) n, lam j / (lam j + α) := by
    rw [← Finset.sum_Ico_consecutive (fun j ↦ lam j / (lam j + α)) (Nat.le_succ s) hsn]; simp
  have hterm : t / (t + 1) ≤ lam s / (lam s + α) := by
    rw [div_le_div_iff₀ (by linarith) (add_pos_of_nonneg_of_pos (nthEig_nonneg hA s) hα)]
    nlinarith
  linarith

private lemma affine_le_of_endpoints {a b x xmax M : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ xmax)
    (h0 : a ≤ M) (h1 : a + b * xmax ≤ M) : a + b * x ≤ M := by
  by_cases hb : 0 ≤ b
  · exact (add_le_add_right (mul_le_mul_of_nonneg_left hxm hb) a).trans h1
  · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hx0]

open scoped Matrix.Norms.L2Operator in
private lemma prob_le_of_frob1_affine {n l s k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {α δ D xmax c1 : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hsk : s ≤ k) (hkl : k + 2 ≤ l)
    (hD : ∑ j ∈ Finset.Ico s n, nthEig hA.isHermitian j / (nthEig hA.isHermitian j + α) ≤ D)
    (hxm : nthEig hA.isHermitian k / α ≤ xmax)
    (hc1_nn : 0 ≤ c1) (hc1 : (k : ℝ) / (((l - k : ℕ) : ℝ) - 1) ≤ c1)
    (hv0 : c1 * D ≤ 1) (hv1 : c1 * D + (1 + c1 * (D - ((k - s : ℕ) : ℝ))) * xmax ≤ 1) :
    (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ := by
  let ν := stdGaussianMatrix n l
  have hmarkov : (α / δ) * ν.real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤
      ∫ Ω, ‖A - nystromApprox A Ω‖ ∂ν :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun _ h ↦ le_of_lt (by simpa using h))
      (div_pos hα hδ).le).trans (mul_meas_ge_le_integral_of_nonneg (μ := ν)
        (ae_of_all ν fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ norm_nonneg (A - nystromApprox A Ω))
        (integrable_opNorm_sub_nystromApprox (l := l) hA) (α / δ))
  have hfrob := integral_opNorm_sub_nystromApprox_le_frobenius hkl hA; dsimp only at hfrob
  set x : ℝ := nthEig hA.isHermitian k / α
  have hS_nn : 0 ≤ ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j :=
    Finset.sum_nonneg fun j _ ↦ nthEig_nonneg hA j
  have hS_le : ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j ≤
      α * (D + (D - ((k - s : ℕ) : ℝ)) * x) := by
    have hlin := tail_effDim_linear_bound hA hα hsk; dsimp only at hlin
    have h1 : α * D + (D - ((k - s : ℕ) : ℝ)) * nthEig hA.isHermitian k =
        α * (D + (D - ((k - s : ℕ) : ℝ)) * x) := by dsimp [x]; field_simp [hα.ne']
    nlinarith [nthEig_nonneg hA k]
  have hB_le : nthEig hA.isHermitian k +
      ((k : ℝ) / (((l - k : ℕ) : ℝ) - 1)) * ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j ≤ α := by
    have haff := affine_le_of_endpoints (div_nonneg (nthEig_nonneg hA k) hα.le) hxm hv0 hv1
    have hxe : nthEig hA.isHermitian k = α * x := by dsimp [x]; field_simp [hα.ne']
    nlinarith [mul_le_mul hc1 hS_le hS_nn hc1_nn]
  exact ((le_div_iff₀' (div_pos hα hδ)).mpr (hmarkov.trans (hfrob.trans hB_le))).trans_eq
    (by field_simp [hα.ne', hδ.ne'])

open scoped Matrix.Norms.L2Operator in
private lemma prob_le_of_frob2_affine {n l s k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {α δ u D xmax c2 : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hδu : δ ≤ u)
    (hsk : s ≤ k) (hkl : k + 4 ≤ l)
    (hD : ∑ j ∈ Finset.Ico s n, nthEig hA.isHermitian j / (nthEig hA.isHermitian j + α) ≤ D)
    (hxm : nthEig hA.isHermitian k / α ≤ xmax) (hc2_nn : 0 ≤ c2)
    (hc2 : (k : ℝ) / Real.sqrt ((((l - k : ℕ) : ℝ) - 1) * (((l - k : ℕ) : ℝ) - 3)) ≤ c2)
    (hB_bound : ∃ M : ℝ, 0 ≤ M ∧ c2 * D ≤ M ∧
      c2 * D + (1 + c2 * (D - ((k - s : ℕ) : ℝ) + 1)) * xmax ≤ M ∧ u * M ^ 2 ≤ 1) :
    (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ := by
  obtain ⟨M, hM_nn, hv0, hv1, huM⟩ := hB_bound
  let ν := stdGaussianMatrix n l
  have hmarkov : (α / δ) ^ 2 * ν.real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤
      ∫ Ω, ‖A - nystromApprox A Ω‖ ^ 2 ∂ν :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun _ h ↦
        pow_le_pow_left₀ (div_pos hα hδ).le (le_of_lt (by simpa using h)) 2) (sq_nonneg _)).trans
      (mul_meas_ge_le_integral_of_nonneg (μ := ν)
        (ae_of_all ν fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ sq_nonneg ‖A - nystromApprox A Ω‖)
        (integrable_opNorm_sub_nystromApprox_sq (l := l) hA) ((α / δ) ^ 2))
  have hfrob := integral_opNorm_sub_nystromApprox_sq_le_frobenius hkl hA; dsimp only at hfrob
  set x : ℝ := nthEig hA.isHermitian k / α
  set S : ℝ := (∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j) + nthEig hA.isHermitian k
  have hS_nn : 0 ≤ S :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ nthEig_nonneg hA j) (nthEig_nonneg hA k)
  have hS_le : S ≤ α * (D + (D - ((k - s : ℕ) : ℝ) + 1) * x) := by
    have hlin := tail_effDim_linear_bound hA hα hsk; dsimp only at hlin
    have h1 : α * D + (D - ((k - s : ℕ) : ℝ)) * nthEig hA.isHermitian k + nthEig hA.isHermitian k =
        α * (D + (D - ((k - s : ℕ) : ℝ) + 1) * x) := by dsimp [x]; field_simp [hα.ne']; ring
    dsimp [S]; nlinarith [nthEig_nonneg hA k]
  have hB_le : nthEig hA.isHermitian k +
      ((k : ℝ) / Real.sqrt ((((l - k : ℕ) : ℝ) - 1) * (((l - k : ℕ) : ℝ) - 3))) * S ≤ α * M := by
    have haff := affine_le_of_endpoints (div_nonneg (nthEig_nonneg hA k) hα.le) hxm hv0 hv1
    have hxe : nthEig hA.isHermitian k = α * x := by dsimp [x]; field_simp [hα.ne']
    nlinarith [mul_le_mul hc2 hS_le hS_nn hc2_nn]
  have h1 : ν.real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ ^ 2 * M ^ 2 :=
    ((le_div_iff₀' (sq_pos_of_pos (div_pos hα hδ))).mpr (hmarkov.trans (hfrob.trans
      (pow_le_pow_left₀ (add_nonneg (nthEig_nonneg hA k) (mul_nonneg (by positivity) hS_nn))
        hB_le 2)))).trans_eq (by field_simp [hα.ne', hδ.ne'])
  nlinarith [mul_le_mul_of_nonneg_right hδu (sq_nonneg M)]

private lemma c2_le_of_sq {k l p0 : ℕ} {c2 : ℝ} (hp0 : 4 ≤ p0) (hl : k + p0 ≤ l)
    (hc2_nn : 0 ≤ c2) (hsq : (k : ℝ) ^ 2 ≤ c2 ^ 2 * (((p0 : ℝ) - 1) * ((p0 : ℝ) - 3))) :
    (k : ℝ) / Real.sqrt ((((l - k : ℕ) : ℝ) - 1) * (((l - k : ℕ) : ℝ) - 3)) ≤ c2 := by
  have hp_ge : (p0 : ℝ) ≤ ((l - k : ℕ) : ℝ) := by exact_mod_cast (show p0 ≤ l - k by omega)
  have hp0R : (4 : ℝ) ≤ p0 := by exact_mod_cast hp0
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by nlinarith)), ← Real.sqrt_sq (Nat.cast_nonneg k),
    ← Real.sqrt_sq hc2_nn, ← Real.sqrt_mul (sq_nonneg c2)]
  exact Real.sqrt_le_sqrt (hsq.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg c2)))

private lemma c1_le_of_p0 {k l p0 : ℕ} (hp0 : 2 ≤ p0) (hl : k + p0 ≤ l) :
    (k : ℝ) / (((l - k : ℕ) : ℝ) - 1) ≤ (k : ℝ) / ((p0 : ℝ) - 1) := by
  have hp_ge : (p0 : ℝ) ≤ ((l - k : ℕ) : ℝ) := by exact_mod_cast (show p0 ≤ l - k by omega)
  have hp0R : (2 : ℝ) ≤ p0 := by exact_mod_cast hp0
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by linarith) (by linarith)

open scoped Matrix.Norms.L2Operator in
private lemma prob_opNorm_sub_nystromApprox_gt_le_of_m_ge_16 {n l m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {α δ : ℝ}
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm16 : 16 ≤ m) (hl : 2 * m + 1 ≤ l) (hd : effDim A α ≤ (m : ℝ) / 2)
    (hgor : δ < Real.exp (-(max 0 (Real.sqrt ((l : ℝ) - 1 / 2) -
      Real.sqrt ((1 + δ) * effDim A α))) ^ 2 / 2)) :
    (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ := by
  set M : ℝ := (m : ℝ) / 2
  have hM8 : 8 ≤ M := by
    have : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    dsimp [M]; linarith
  have ht4_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : taylor4 x ≤ taylor4 y := by
    dsimp [taylor4]
    linarith [pow_le_pow_left₀ hx hxy 2, pow_le_pow_left₀ hx hxy 3, pow_le_pow_left₀ hx hxy 4]
  have hstep : ∀ {u c : ℝ}, δ < u → 0 ≤ c → c ≤ 2 → 1 + u ≤ (2 - c) ^ 2 →
      δ < (taylor4 ((c ^ 2 / 2) * M))⁻¹ := by
    intro u c hδu hc0 hc2 hu
    have hl_ge : 4 * M ≤ (l : ℝ) - 1 / 2 := by
      have : (2 * m + 1 : ℝ) ≤ l := by exact_mod_cast hl
      dsimp [M]; linarith
    have h1 : 2 * Real.sqrt M ≤ Real.sqrt ((l : ℝ) - 1 / 2) := by
      conv_lhs => rw [← Real.sqrt_sq two_pos.le, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt ((1 + δ) * effDim A α) ≤ (2 - c) * Real.sqrt M := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 - c), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hd (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
    have hgap : c * Real.sqrt M ≤
        max 0 (Real.sqrt ((l : ℝ) - 1 / 2) - Real.sqrt ((1 + δ) * effDim A α)) :=
      (by linarith : c * Real.sqrt M ≤ _).trans (le_max_right _ _)
    have hsq := pow_le_pow_left₀ (mul_nonneg hc0 (Real.sqrt_nonneg M)) hgap 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    exact hgor.trans_le ((Real.exp_le_exp.mpr (by linarith)).trans
      (exp_neg_le_inv_taylor4 (by positivity)))
  have hstep8 {u c v : ℝ} (hδu : δ < u) (hc : 0 ≤ c ∧ c ≤ 2 ∧ 1 + u ≤ (2 - c) ^ 2 ∧
      0 < v ∧ 1 ≤ v * taylor4 ((c ^ 2 / 2) * 8)) : δ < v := by
    have ht := ht4_mono (by positivity) (by nlinarith : (c ^ 2 / 2) * 8 ≤ (c ^ 2 / 2) * M)
    exact (hstep hδu hc.1 hc.2.1 hc.2.2.1).trans_le
      ((inv_le_iff_one_le_mul₀' (by dsimp [taylor4]; positivity)).mpr
        (by nlinarith [hc.2.2.2.1, hc.2.2.2.2]))
  have hδ_27 : δ < 27 / 100 := hstep8 hδ1 (c := 58 / 100) (by dsimp [taylor4]; norm_num)
  have hδ_06 : δ < 6 / 100 := hstep8 hδ_27 (c := 87 / 100) (by dsimp [taylor4]; norm_num)
  have hδ_t4 : δ ≤ (taylor4 ((47 / 100 : ℝ) * M))⁻¹ :=
    (hstep hδ_06 (c := 97 / 100) (by norm_num) (by norm_num) (by norm_num)).le.trans
      (inv_anti₀ (by dsimp [taylor4]; positivity) (ht4_mono (by positivity) (by nlinarith)))
  set k : ℕ := (3 * m) / 4
  have hk_lo : (3 / 2 : ℝ) * M - 3 / 4 ≤ (k : ℝ) := by
    have : 3 * (m : ℝ) ≤ 4 * (k : ℝ) + 3 := by exact_mod_cast (show 3 * m ≤ 4 * k + 3 by omega)
    dsimp [M]; linarith
  have hk_hi : (k : ℝ) ≤ (3 / 2 : ℝ) * M := by
    have : 4 * (k : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (show 4 * k ≤ 3 * m by omega)
    dsimp [M]; linarith
  have hD0 : ∑ j ∈ Finset.Ico 0 n, nthEig hA.isHermitian j / (nthEig hA.isHermitian j + α) ≤ M := by
    rw [Nat.Ico_zero_eq_range, ← effDim_eq_sum_nthEig hA hα]; exact hd
  have hxm : nthEig hA.isHermitian k / α ≤ 2 := by
    have hpos : 0 < ((k - 0 + 1 : ℕ) : ℝ) - M := by rw [Nat.sub_zero]; push_cast; linarith
    refine (tail_effDim_eig_bound hA hα (Nat.zero_le k) hD0 hpos).trans ?_
    rw [div_le_iff₀ hpos, Nat.sub_zero]; push_cast; linarith
  have hc2 : (k : ℝ) / Real.sqrt ((((l - k : ℕ) : ℝ) - 1) * (((l - k : ℕ) : ℝ) - 3)) ≤ 2 / 3 := by
    have hp_ge : (5 / 2 : ℝ) * M - 2 ≤ ((l - k : ℕ) : ℝ) - 3 := by
      have h2R : ((2 * m + 1 - k : ℕ) : ℝ) ≤ ((l - k : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * m + 1 - k ≤ l - k by omega)
      rw [Nat.cast_sub (by omega : k ≤ 2 * m + 1)] at h2R; push_cast at h2R
      dsimp [M] at hk_hi ⊢; linarith
    have hp3_pos : 0 < ((l - k : ℕ) : ℝ) - 3 := by linarith
    have hsq_le : (((l - k : ℕ) : ℝ) - 3) ≤
        Real.sqrt ((((l - k : ℕ) : ℝ) - 1) * (((l - k : ℕ) : ℝ) - 3)) := by
      conv_lhs => rw [← Real.sqrt_sq hp3_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [div_le_iff₀ (lt_of_lt_of_le hp3_pos hsq_le)]; nlinarith
  refine prob_le_of_frob2_affine hA hα hδ0 hδ_t4 (Nat.zero_le k) (by omega) hD0 hxm
    (by norm_num) hc2 ⟨(2 / 3 : ℝ) * M, by positivity, le_rfl, by rw [Nat.sub_zero]; linarith, ?_⟩
  rw [inv_mul_le_iff₀ (by dsimp [taylor4]; positivity), mul_one]
  set t : ℝ := M - 8
  have ht_nn : 0 ≤ t := by dsimp [t]; linarith
  rw [show M = 8 + t by dsimp [t]; ring]; dsimp [taylor4]
  let P : ℝ := 2010611 / 3515625 + 36737147 / 14062500 * t + 96980233 / 112500000 * t ^ 2 +
    12354937 / 150000000 * t ^ 3 + 4879681 / 2400000000 * t ^ 4
  have hdiff : 1 + 47 / 100 * (8 + t) + (47 / 100 * (8 + t)) ^ 2 / 2 +
      (47 / 100 * (8 + t)) ^ 3 / 6 + (47 / 100 * (8 + t)) ^ 4 / 24 - (2 / 3 * (8 + t)) ^ 2 = P := by
    dsimp [P]; ring
  linarith [show 0 ≤ P by dsimp [P]; positivity]

private def frob2Cond (s k p0 : ℕ) (u D xm c2 M : ℝ) : Prop :=
  0 ≤ c2 ∧ (k : ℝ) ^ 2 ≤ c2 ^ 2 * (((p0 : ℝ) - 1) * ((p0 : ℝ) - 3)) ∧
    0 ≤ M ∧ c2 * D ≤ M ∧ c2 * D + (1 + c2 * (D - ((k - s : ℕ) : ℝ) + 1)) * xm ≤ M ∧ u * M ^ 2 ≤ 1

open scoped Matrix.Norms.L2Operator in
private lemma prob_opNorm_sub_nystromApprox_gt_le {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hl : 2 * Nat.ceil (2 * effDim A α) + 1 ≤ l) :
    (stdGaussianMatrix n l).real
        {Ω : Matrix (Fin n) (Fin l) ℝ | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans hδ1
  push Not at hδ1
  by_cases hlam0 : nthEig hA.isHermitian 0 ≤ α / δ
  · have hemp : {Ω : Matrix (Fin n) (Fin l) ℝ | α / δ < ‖A - nystromApprox A Ω‖} = ∅ := by
      ext Ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (opNorm_sub_nystromApprox_le_nthEig_zero hA Ω).trans hlam0
    rw [hemp, measureReal_empty]; exact hδ.le
  push Not at hlam0
  by_cases hgor : Real.exp (-(max 0 (Real.sqrt ((l : ℝ) - 1 / 2) -
      Real.sqrt ((1 + δ) * effDim A α))) ^ 2 / 2) ≤ δ
  · exact (measureReal_opNorm_sub_nystromApprox_gt_le_gordon (by omega) hA hα hδ).trans hgor
  push Not at hgor
  set m : ℕ := Nat.ceil (2 * effDim A α)
  have hd_le : effDim A α ≤ (m : ℝ) / 2 := by linarith [Nat.le_ceil (2 * effDim A α)]
  have hm2 : 2 ≤ m := by
    have hn_pos : 0 < n := by
      by_contra h0; rw [nthEig_of_ge _ (by omega)] at hlam0
      exact not_lt_of_ge (div_pos hα hδ).le hlam0
    have h0_le : nthEig hA.isHermitian 0 / (nthEig hA.isHermitian 0 + α) ≤ effDim A α := by
      rw [effDim_eq_sum_nthEig hA hα]
      exact Finset.single_le_sum (fun j _ ↦ div_nonneg (nthEig_nonneg hA j)
        (add_pos_of_nonneg_of_pos (nthEig_nonneg hA j) hα).le) (Finset.mem_range.mpr hn_pos)
    have hterm : 1 / 2 < nthEig hA.isHermitian 0 / (nthEig hA.isHermitian 0 + α) := by
      rw [div_lt_div_iff₀ two_pos (add_pos_of_nonneg_of_pos (nthEig_nonneg hA 0) hα)]
      nlinarith [(div_lt_iff₀ hδ).mp hlam0]
    by_contra hlt
    have : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    linarith [Nat.le_ceil (2 * effDim A α)]
  by_cases hm16 : 16 ≤ m
  · exact prob_opNorm_sub_nystromApprox_gt_le_of_m_ge_16 hA hα hδ hδ1 hm16 hl hd_le hgor
  let dT (s : ℕ) : ℝ :=
    ∑ j ∈ Finset.Ico s n, nthEig hA.isHermitian j / (nthEig hA.isHermitian j + α)
  have hD1_of_u : ∀ {u : ℝ}, δ < u → dT 1 ≤ (m : ℝ) / 2 - 1 / (1 + u) := by
    intro u hδu
    have hD0 : dT 0 ≤ (m : ℝ) / 2 := by
      dsimp [dT]; rw [Nat.Ico_zero_eq_range, ← effDim_eq_sum_nthEig hA hα]; exact hd_le
    have hgt : u⁻¹ * α < nthEig hA.isHermitian 0 :=
      (mul_lt_mul_of_pos_right ((inv_lt_inv₀ (hδ.trans hδu) hδ).mpr hδu) hα).trans
        (by simpa [div_eq_mul_inv, mul_comm] using hlam0)
    have heq : u⁻¹ / (u⁻¹ + 1) = 1 / (1 + u) := by field_simp [(hδ.trans hδu).ne']
    simpa only [dT, heq] using
      d_tail_succ_le_of_eig_gt hA hα (inv_nonneg.mpr (hδ.trans hδu).le) hD0 hgt
  have hBoot (a_lb : ℝ) (steps : List (ℝ × ℝ))
      (h : 0 ≤ a_lb ∧ a_lb ^ 2 ≤ 2 * (m : ℝ) + 1 / 2 ∧ bootSteps m a_lb steps 1 :=
        by dsimp [bootSteps, taylor5, taylor4]; norm_num) :
      δ < steps.foldl (fun (_ : ℝ) (p : ℝ × ℝ) ↦ p.2) 1 :=
    gordon_bootstrap_list hl hd_le hδ hgor h.1 h.2.1 steps 1 hδ1 h.2.2
  have hF1 {s k p0 : ℕ} {D : ℝ} (hD : dT s ≤ D) (hnat : s ≤ k ∧ 2 ≤ p0 ∧ k + p0 ≤ l := by omega)
      (hC : 0 < ((k - s + 1 : ℕ) : ℝ) - D ∧ (k : ℝ) / ((p0 : ℝ) - 1) ≤ 1 ∧ D ≤ 1 ∧
        D + (1 + (D - ((k - s : ℕ) : ℝ))) * (D / (((k - s + 1 : ℕ) : ℝ) - D)) ≤ 1 :=
        by norm_num) :
      (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ :=
    prob_le_of_frob1_affine hA hα hδ hnat.1 (by omega) hD
      (tail_effDim_eig_bound hA hα hnat.1 hD hC.1) (c1 := 1) zero_le_one
      ((c1_le_of_p0 hnat.2.1 hnat.2.2).trans hC.2.1) (by simpa using hC.2.2.1)
      (by simpa using hC.2.2.2)
  have hF2 {s k p0 : ℕ} {u D xm c2 M : ℝ} (hδu : δ ≤ u) (hnat : s ≤ k ∧ 4 ≤ p0 ∧ k + p0 ≤ l)
      (hD : dT s ≤ D) (hxm : nthEig hA.isHermitian k / α ≤ xm) (hc : frob2Cond s k p0 u D xm c2 M) :
      (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ :=
    prob_le_of_frob2_affine hA hα hδ hδu hnat.1 (by omega) hD hxm hc.1
      (c2_le_of_sq hnat.2.1 hnat.2.2 hc.1 hc.2.1)
      ⟨_, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  have hF2t {s k p0 : ℕ} {u D c2 M : ℝ} (hδu : δ ≤ u) (hD : dT s ≤ D)
      (hnat : s ≤ k ∧ 4 ≤ p0 ∧ k + p0 ≤ l := by omega)
      (hC : 0 < ((k - s + 1 : ℕ) : ℝ) - D ∧
        frob2Cond s k p0 u D (D / (((k - s + 1 : ℕ) : ℝ) - D)) c2 M :=
        by dsimp [frob2Cond]; norm_num) :
      (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ :=
    hF2 hδu hnat hD (tail_effDim_eig_bound hA hα hnat.1 hD hC.1) hC.2
  have hSplit {s p0 : ℕ} {u D t c2 M : ℝ} (hδu : δ ≤ u) (hDs : dT s ≤ D)
      (hnext : dT (s + 1) ≤ D - t / (t + 1) →
        (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ)
      (hnat : 4 ≤ p0 ∧ s + p0 ≤ l := by omega)
      (hc : 0 ≤ t ∧ frob2Cond s s p0 u D t c2 M := by dsimp [frob2Cond]; norm_num) :
      (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ := by
    by_cases hlam : nthEig hA.isHermitian s ≤ t * α
    · exact hF2 hδu ⟨le_rfl, hnat⟩ hDs ((div_le_iff₀ hα).mpr hlam) hc.2
    · exact hnext (d_tail_succ_le_of_eig_gt hA hα hc.1 hDs (not_le.mp hlam))
  have hC1 (k p0 : ℕ) (a_lb : ℝ) (steps : List (ℝ × ℝ))
      (hnat : 1 ≤ k ∧ 2 ≤ p0 ∧ k + p0 ≤ l := by omega)
      (hBC : let D := (m : ℝ) / 2 - 1 / (1 + steps.foldl (fun (_ : ℝ) (p : ℝ × ℝ) ↦ p.2) 1)
        (0 ≤ a_lb ∧ a_lb ^ 2 ≤ 2 * (m : ℝ) + 1 / 2 ∧ bootSteps m a_lb steps 1) ∧
        (0 < ((k - 1 + 1 : ℕ) : ℝ) - D ∧ (k : ℝ) / ((p0 : ℝ) - 1) ≤ 1 ∧ D ≤ 1 ∧
          D + (1 + (D - ((k - 1 : ℕ) : ℝ))) * (D / (((k - 1 + 1 : ℕ) : ℝ) - D)) ≤ 1) :=
        by dsimp [bootSteps, taylor5, taylor4]; norm_num) :
      (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ :=
    hF1 (hD1_of_u (hBoot a_lb steps hBC.1)) hnat hBC.2
  have hC2 (k p0 : ℕ) (a_lb c2 M : ℝ) (steps : List (ℝ × ℝ))
      (hnat : 1 ≤ k ∧ 4 ≤ p0 ∧ k + p0 ≤ l := by omega)
      (hBC : let u := steps.foldl (fun (_ : ℝ) (p : ℝ × ℝ) ↦ p.2) 1
        let D := (m : ℝ) / 2 - 1 / (1 + u)
        (0 ≤ a_lb ∧ a_lb ^ 2 ≤ 2 * (m : ℝ) + 1 / 2 ∧ bootSteps m a_lb steps 1) ∧
        (0 < ((k - 1 + 1 : ℕ) : ℝ) - D ∧
          frob2Cond 1 k p0 u D (D / (((k - 1 + 1 : ℕ) : ℝ) - D)) c2 M) :=
        by dsimp [bootSteps, frob2Cond, taylor5, taylor4]; norm_num) :
      (stdGaussianMatrix n l).real {Ω | α / δ < ‖A - nystromApprox A Ω‖} ≤ δ :=
    have hu := hBoot a_lb steps hBC.1; hF2t hu.le (hD1_of_u hu) hnat hBC.2
  have hm_lt : m < 16 := by omega
  interval_cases m
  · exact hC1 2 3 (2121 / 1000) [(283 / 200, 781 / 1000), (267 / 200, 92 / 125),
      (659 / 500, 73 / 100)]
  · exact hC1 3 4 (2549 / 1000) [(1733 / 1000, 359 / 500), (803 / 500, 643 / 1000),
      (157 / 100, 621 / 1000), (39 / 25, 31 / 50)]
  · have hu : δ < 51 / 100 := hBoot (583 / 200) [(2, 659 / 1000), (911 / 500, 69 / 125),
      (881 / 500, 129 / 250), (871 / 500, 51 / 100)]
    exact hSplit (s := 1) (p0 := 8) (t := 3 / 5) (c2 := 17 / 100) (M := 11 / 10) hu.le
      (hD1_of_u hu) fun hD2 ↦ hF1 (s := 2) (k := 4) (p0 := 5) hD2
  · have hu : δ < 2 / 5 := hBoot (81 / 25) [(2237 / 1000, 303 / 500), (501 / 250, 467 / 1000),
      (479 / 250, 209 / 500), (1883 / 1000, 2 / 5)]
    exact hSplit (s := 1) (p0 := 10) (t := 4 / 5) (c2 := 63 / 500) (M := 135 / 100) hu.le
      (hD1_of_u hu) fun hD2 ↦ hSplit (s := 2) (p0 := 9) (t := 3 / 5) (c2 := 289 / 1000)
        (M := 145 / 100) hu.le hD2 fun hD3 ↦ hF1 (s := 3) (k := 5) (p0 := 6) hD3
  · have hu : δ < 31 / 100 := hBoot (707 / 200) [(49 / 20, 557 / 1000), (1081 / 500, 391 / 1000),
      (2043 / 1000, 33 / 100), (999 / 500, 31 / 100)]
    exact hSplit (s := 1) (p0 := 12) (t := 4 / 5) (c2 := 101 / 1000) (M := 135 / 100) hu.le
      (hD1_of_u hu) fun hD2 ↦ hSplit (s := 2) (p0 := 11) (t := 4 / 5) (c2 := 28 / 125)
        (M := 175 / 100) hu.le hD2 fun hD3 ↦
        hF2t (s := 3) (k := 6) (p0 := 7) (c2 := 49 / 40) (M := 178 / 100) hu.le hD3
  · have hu : δ < 23 / 100 := hBoot (3807 / 1000) [(1323 / 500, 511 / 1000), (23 / 10, 323 / 1000),
      (269 / 125, 32 / 125), (2097 / 1000, 117 / 500), (2079 / 1000, 23 / 100)]
    exact hSplit (s := 1) (p0 := 14) (t := 6 / 5) (c2 := 21 / 250) (M := 19 / 10) hu.le
      (hD1_of_u hu) fun hD2 ↦
      hF2t (s := 2) (k := 6) (p0 := 9) (c2 := 867 / 1000) (M := 207 / 100) hu.le hD2
  · have hu : δ < 17 / 100 := hBoot (2031 / 500) [(2829 / 1000, 469 / 1000), (97 / 40, 33 / 125),
      (2249 / 1000, 49 / 250), (547 / 250, 22 / 125), (2169 / 1000, 17 / 100)]
    exact hSplit (s := 1) (p0 := 16) (t := 4 / 5) (c2 := 9 / 125) (M := 15 / 10) hu.le
      (hD1_of_u hu) fun hD2 ↦
      hF2t (s := 2) (k := 7) (p0 := 10) (c2 := 441 / 500) (M := 24 / 10) hu.le hD2
  · exact hC2 7 12 (4301 / 1000) (88 / 125) (265 / 100) [(3, 431 / 1000), (1269 / 500, 107 / 500),
      (1169 / 500, 149 / 1000), (1137 / 500, 27 / 200)]
  · exact hC2 8 13 (4527 / 1000) (731 / 1000) (31 / 10) [(3163 / 1000, 99 / 250),
      (1321 / 500, 43 / 250), (2421 / 1000, 113 / 1000), (59 / 25, 1 / 10)]
  · exact hC2 8 15 (4743 / 1000) (309 / 500) (32 / 10) [(3317 / 1000, 91 / 250),
      (2739 / 1000, 69 / 500), (1251 / 500, 43 / 500), (611 / 250, 2 / 25)]
  · exact hC2 9 16 (4949 / 1000) (129 / 200) (35 / 10) [(693 / 200, 167 / 500),
      (283 / 100, 11 / 100), (2581 / 1000, 33 / 500), (253 / 100, 13 / 200)]
  · exact hC2 9 18 (5147 / 1000) (141 / 250) (38 / 10) [(1803 / 500, 307 / 1000),
      (583 / 200, 11 / 125), (133 / 50, 13 / 250)]
  · exact hC2 10 19 (2669 / 500) (59 / 100) 4 [(1871 / 500, 141 / 500), (749 / 250, 7 / 100),
      (2737 / 1000, 21 / 500)]
  · exact hC2 10 21 (2761 / 500) (66 / 125) (45 / 10) [(3873 / 1000, 259 / 1000),
      (3073 / 1000, 7 / 125), (563 / 200, 7 / 200)]

end CoreTailBound

/-! ### 4. Main Proposition (`AdaRankRatProp`) and `τ = 0` companions -/

section AdaRankRatProp

open scoped Matrix.Norms.L2Operator in
/-- **Adaptive rank selection by monitoring `λ̂_ℓ / μ` (``,
`NystromPCG.tex:378-385`)**: for any positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ`,
regularization `μ > 0`, tolerance `τ > 0`, failure probability `δ > 0`, and sketch size
`l ≥ 2 * ⌈2 * effDim A (τ * μ)⌉₊ + 1`,
`ℙ[(κ₂(P⁻¹/² A_μ P⁻¹/²) - (λ̂_l + μ) / μ)_+ ≤ τ / δ] ≥ 1 - δ`. -/
theorem adaRankRatProp {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ τ δ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hδ : 0 < δ)
    (hl : 2 * Nat.ceil (2 * effDim A (τ * μ)) + 1 ≤ l) :
    1 - δ ≤ (TauCeti.Probability.stdGaussianMatrix n l).real
      {Ω : Matrix (Fin n) (Fin l) ℝ |
        max ((symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber -
          (eigValOrZero (nystromApprox A Ω) l + μ) / μ) 0 ≤ τ / δ} := by
  let ν := stdGaussianMatrix n l
  have hsub : {Ω : Matrix (Fin n) (Fin l) ℝ | ‖A - nystromApprox A Ω‖ ≤ (τ * μ) / δ} ⊆
      {Ω | max ((symmPrecond (nystromPrecond (nystromApprox A Ω) l μ)
        (regMatrix A μ)).l2CondNumber -
          (eigValOrZero (nystromApprox A Ω) l + μ) / μ) 0 ≤ τ / δ} := by
    intro Ω hΩ; simp only [Set.mem_ofPred_eq] at hΩ ⊢
    refine max_le ?_ (div_pos hτ hδ).le
    have hcond := nystromPrecond_cond_le_div_mu hA (posSemidef_nystromApprox hA Ω)
      (nystromApprox_le hA Ω) (rank_nystromApprox_le A Ω) hμ
    have hdiv : ‖A - nystromApprox A Ω‖ / μ ≤ τ / δ := by
      rw [div_le_iff₀ hμ]; simpa [mul_div_assoc, mul_comm] using hΩ
    linarith [add_div (eigValOrZero (nystromApprox A Ω) l + μ) ‖A - nystromApprox A Ω‖ μ]
  have hmeas_gt : MeasurableSet
      {Ω : Matrix (Fin n) (Fin l) ℝ | (τ * μ) / δ < ‖A - nystromApprox A Ω‖} :=
    measurableSet_lt measurable_const (measurable_opNorm_sub_nystromApprox A)
  have htail := prob_opNorm_sub_nystromApprox_gt_le hA (mul_pos hτ hμ) hδ hl
  refine (show 1 - δ ≤ ν.real {Ω | ‖A - nystromApprox A Ω‖ ≤ (τ * μ) / δ} by
    rw [show {Ω : Matrix (Fin n) (Fin l) ℝ | ‖A - nystromApprox A Ω‖ ≤ (τ * μ) / δ} =
        ({Ω | (τ * μ) / δ < ‖A - nystromApprox A Ω‖})ᶜ by ext Ω; simp [not_lt],
      probReal_compl_eq_one_sub hmeas_gt]; linarith).trans (measureReal_mono hsub)

open scoped Matrix.Norms.L2Operator in
/-- **Zero-tolerance companion to ``**: when `A` is positive semidefinite
and the sketch size satisfies `A.rank ≤ l`, the Nyström approximation is exact almost surely under
`stdGaussianMatrix n l`, so the excess condition number vanishes with probability `1 ≥ 1 - δ`. -/
theorem adaRankRatProp_zero {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (hl : A.rank ≤ l) :
    1 - δ ≤ (TauCeti.Probability.stdGaussianMatrix n l).real
      {Ω : Matrix (Fin n) (Fin l) ℝ |
        max ((symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber -
          (eigValOrZero (nystromApprox A Ω) l + μ) / μ) 0 ≤ 0 / δ} := by
  let ν := stdGaussianMatrix n l; set k : ℕ := A.rank
  have hkn : k ≤ n := by simpa using A.rank_le_card_height
  obtain ⟨V, hVtV, hAdiag⟩ := exists_orthogonal_diagonal_nthEig' hA.isHermitian
  let φ : Matrix (Fin n) (Fin l) ℝ → Matrix (Fin k) (Fin l) ℝ :=
    fun Ω ↦ (Vᵀ * Ω).submatrix (Fin.castLE hkn) id
  have hmp : MeasurePreserving φ ν (stdGaussianMatrix k l) := by
    let Q : Matrix (Fin n) (Fin k) ℝ := V.submatrix id (Fin.castLE hkn)
    have hQtQ : Qᵀ * Q = 1 := by
      ext i j; simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff]
        using congrFun (congrFun hVtV (Fin.castLE hkn i)) (Fin.castLE hkn j)
    rw [show φ = fun Ω ↦ Qᵀ * Ω from funext fun Ω ↦ by ext i j; simp [φ, Q, Matrix.mul_apply]]
    exact measurePreserving_transpose_mul_stdGaussianMatrix hQtQ
  let s : Set (Matrix (Fin n) (Fin l) ℝ) := {Ω |
    max ((symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber -
      (eigValOrZero (nystromApprox A Ω) l + μ) / μ) 0 ≤ 0 / δ}
  have hae_mem : ∀ᵐ Ω ∂ν, Ω ∈ s := by
    filter_upwards [hmp.quasiMeasurePreserving.ae (ae_posDef_mul_transpose_stdGaussianMatrix hl)]
      with Ω hΩ1
    change max _ 0 ≤ 0 / δ; rw [zero_div]
    have hblk := opNorm_sub_nystromApprox_le_block hkn hA hVtV hAdiag Ω hΩ1; dsimp only at hblk
    have hS2 : Matrix.diagonal (fun i : Fin (n - k) ↦
        Real.sqrt (nthEig hA.isHermitian (k + i.1))) = 0 := by
      ext i j; simp [Matrix.diagonal_apply, nthEig_eq_zero_of_rank_le hA (Nat.le_add_right k i.1)]
    rw [nthEig_eq_zero_of_rank_le hA le_rfl, hS2, Matrix.zero_mul, Matrix.zero_mul, norm_zero,
      zero_pow two_ne_zero, add_zero] at hblk
    have hcond := nystromPrecond_cond_le_div_mu hA (posSemidef_nystromApprox hA Ω)
      (nystromApprox_le hA Ω) (rank_nystromApprox_le A Ω) hμ
    rw [le_antisymm hblk (norm_nonneg _), add_zero] at hcond; exact max_le (by linarith) le_rfl
  change 1 - δ ≤ ν.real s
  rw [Measure.real, measure_congr (MeasureTheory.ae_eq_univ.mpr (by rwa [ae_iff] at hae_mem)),
    measure_univ, ENNReal.toReal_one]; linarith

open scoped Matrix.Norms.L2Operator in
/-- **Positive-definite version of ``**: for positive definite `A`, `μ > 0`,
`0 ≤ τ`, `0 < δ`, and `2 * ⌈2 * effDim A (τ * μ)⌉₊ + 1 ≤ l`, combining `τ = 0` and `0 < τ`. -/
theorem adaRankRatProp_of_posDef {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {μ τ δ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) (hδ : 0 < δ)
    (hl : 2 * Nat.ceil (2 * effDim A (τ * μ)) + 1 ≤ l) :
    1 - δ ≤ (TauCeti.Probability.stdGaussianMatrix n l).real
      {Ω : Matrix (Fin n) (Fin l) ℝ |
        max ((symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber -
          (eigValOrZero (nystromApprox A Ω) l + μ) / μ) 0 ≤ τ / δ} := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · rw [show effDim A (0 * μ) = (n : ℝ) by
      rw [zero_mul, effDim_def, regMatrix_zero,
        Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
        Matrix.trace_one, Fintype.card_fin]] at hl
    have hceil : 2 * n ≤ Nat.ceil (2 * (n : ℝ)) := by exact_mod_cast Nat.le_ceil (2 * (n : ℝ))
    have : A.rank ≤ n := by simpa using A.rank_le_card_height
    exact adaRankRatProp_zero hA.posSemidef hμ hδ (by omega)
  · exact adaRankRatProp hA.posSemidef hμ hτ_pos hδ hl

end AdaRankRatProp

end Papers.arxiv_2110_02820

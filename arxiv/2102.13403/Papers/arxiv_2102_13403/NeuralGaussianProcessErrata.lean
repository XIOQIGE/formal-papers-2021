module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwu Guo, Andrea Manzoni, Maurice Amendt,
   Paolo Conti, Jan S. Hesthaven, "Multi-fidelity regression using artificial neural networks:
   efficient approximation of parameter-dependent output quantities",
   arXiv:2102.13403 (v1), https://arxiv.org/abs/2102.13403,
   DOI: https://doi.org/10.1016/j.cma.2021.114378. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2102_13403.NeuralGaussianProcess
public import Papers.arxiv_2102_13403.NeuralGaussianProcessKernel

import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Neural-Network Gaussian Processes: Section 2.3 Counterexamples

Formalization of compiling counterexamples documenting three mathematical statement discrepancies
in Section 2.3 of Mengwu Guo, Andrea Manzoni, Maurice Amendt, Paolo Conti, and Jan S. Hesthaven,
*Multi-fidelity regression using artificial neural networks: efficient approximation of
parameter-dependent output quantities* (`arXiv:2102.13403v1`), proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.erratum_nngp_bias_offDiag_ne_identity`: off-diagonal bias covariance equals
  `σb ^ 2` across distinct inputs rather than `0 = (σb ^ 2 • 1) 0 1`.
* `ProbabilityTheory.erratum_nngp_secondMoment_ne_cov`,
  `ProbabilityTheory.erratum_nngp_secondMoment_ne_cov_relu`,
  `ProbabilityTheory.erratum_nngp_summand_cov_ne_postAct_cov`: summand variance equals the
  uncentered second moment `σw ^ 2 * E[ϕ(Z)^2]` rather than the centered variance
  `σw ^ 2 * Var[ϕ(Z)]` whenever `E[ϕ(Z)] ≠ 0`.
* `ProbabilityTheory.erratum_nngp_finiteWidth_not_indepFun`: finite-width layer-2 neuron
  pre-activations are identically distributed and uncorrelated (`cov = 0`) yet statistically
  dependent (`cov((z₂₁)^2, (z₂₂)^2) > 0`).

## Source correspondence & errata

From `main.tex` (`arXiv:2102.13403v1`, Section 2.3, lines 218–229):
in line 222: (1) bias covariance is `σ_b^2` across all `(x, x')`, not `σ_b^2 I`
(`erratum_nngp_bias_offDiag_ne_identity`); (2) summand covariance is the uncentered second moment
`σ_w^2 E[x^1 ⊗ x^1]`, not `σ_w^2 Cov[x^1]` when `E[ϕ(z^1)] ≠ 0` (`erratum_nngp_secondMoment_ne_cov`,
`erratum_nngp_secondMoment_ne_cov_relu`, `erratum_nngp_summand_cov_ne_postAct_cov`);
(3) finite-width neurons are uncorrelated and identically distributed yet not independent
(`erratum_nngp_finiteWidth_not_indepFun`). See also `Papers/arxiv-2102.13403/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2102_13403

open Filter Finset Matrix MeasureTheory _root_.ProbabilityTheory WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  have hcosh : 0 < Real.cosh u := Real.cosh_pos u
  have hsq : |Real.sinh u| ≤ Real.cosh u := by
    have h1 := Real.sqrt_le_sqrt (by linarith [Real.cosh_sq_sub_sinh_sq u] :
      Real.sinh u ^ 2 ≤ Real.cosh u ^ 2)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hcosh.le] at h1
  rwa [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh, div_le_one hcosh]
private lemma iIndepFun_comp_measurePreserving {ι Ω Ω₀ : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {Q : Measure Ω₀} [IsProbabilityMeasure P]
    {g : Ω → Ω₀} (hg : MeasurePreserving g P Q) {F : ∀ i, Ω₀ → β i}
    (hF_meas : ∀ i, Measurable (F i)) (hF : iIndepFun F Q) :
    iIndepFun (fun i ω ↦ F i (g ω)) P := by
  have : IsProbabilityMeasure Q := hF.isProbabilityMeasure
  have hcomp_m (i : ι) : Measurable (fun ω ↦ F i (g ω)) := (hF_meas i).comp hg.measurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hcomp_m]
  have hmap : P.map (fun ω i ↦ F i (g ω)) = Q.map (fun u i ↦ F i u) := by
    rw [← hg.map_eq, Measure.map_map (measurable_pi_iff.mpr hF_meas) hg.measurable]; rfl
  rw [hmap, hF.map_fun_eq_infinitePi_map hF_meas]
  congr 1; ext i : 1; rw [← hg.map_eq, Measure.map_map (hF_meas i) hg.measurable]; rfl
private lemma indepFun_comp_measurePreserving {Ω Ω₀ α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {Q : Measure Ω₀} [IsProbabilityMeasure P]
    {g : Ω → Ω₀} (hg : MeasurePreserving g P Q) {F₁ : Ω₀ → α} {F₂ : Ω₀ → β}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) (hind : F₁ ⟂ᵢ[Q] F₂) :
    (fun ω ↦ F₁ (g ω)) ⟂ᵢ[P] (fun ω ↦ F₂ (g ω)) := by
  have : IsProbabilityMeasure Q :=
    ⟨by
      rw [← hg.map_eq, Measure.map_apply_of_aemeasurable hg.aemeasurable MeasurableSet.univ]
      simp⟩
  have hm1 : Measurable (fun ω ↦ F₁ (g ω)) := hF₁.comp hg.measurable
  have hm2 : Measurable (fun ω ↦ F₂ (g ω)) := hF₂.comp hg.measurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable]
  have hlhs : P.map (fun ω ↦ (F₁ (g ω), F₂ (g ω))) = Q.map (fun u ↦ (F₁ u, F₂ u)) := by
    rw [← hg.map_eq, Measure.map_map (hF₁.prodMk hF₂) hg.measurable]; rfl
  have hrhs1 : P.map (fun ω ↦ F₁ (g ω)) = Q.map F₁ := by
    rw [← hg.map_eq, Measure.map_map hF₁ hg.measurable]; rfl
  have hrhs2 : P.map (fun ω ↦ F₂ (g ω)) = Q.map F₂ := by
    rw [← hg.map_eq, Measure.map_map hF₂ hg.measurable]; rfl
  rw [hlhs, hrhs1, hrhs2]
  exact hind.map_prod_eq_prod_map_map hF₁.aemeasurable hF₂.aemeasurable
private lemma memLp_two_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hUV : U ⟂ᵢ[P] V) :
    MemLp (fun ω ↦ U ω * V ω) 2 P :=
  (memLp_two_iff_integrable_sq (hU.aestronglyMeasurable.mul hV.aestronglyMeasurable)).mpr
    (((hUV.comp (continuous_pow 2).measurable (continuous_pow 2).measurable).integrable_mul
      hU.integrable_sq hV.integrable_sq).congr (.of_forall fun ω ↦ (mul_pow (U ω) (V ω) 2).symm))

/-! ### 3. Compiling Counterexamples for Section 2.3 Statement Discrepancies -/

section Counterexamples

private lemma exists_twoLayer_iid_params (d k : ℕ) (σb σw : ℝ) :
    let vB : ℝ≥0 := NNReal.mk (σb ^ 2) (sq_nonneg σb)
    let vW : ℝ≥0 :=
      NNReal.mk (σw ^ 2 / (d : ℝ)) (div_nonneg (sq_nonneg σw) (Nat.cast_nonneg d))
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (b₂ : Fin k → Ω → ℝ) (wStd : Fin k → ℕ → Ω → ℝ) (b₁ : ℕ → Ω → ℝ) (W₁ : ℕ → Fin d → Ω → ℝ),
      iIndepFun b₂ P ∧ (∀ i, HasLaw (b₂ i) (gaussianReal 0 vB) P) ∧
      IndepFun (fun ω i ↦ b₂ i ω)
        (fun ω ↦ (fun i j ↦ wStd i j ω, fun j ↦ (b₁ j ω, fun r ↦ W₁ j r ω))) P ∧
      iIndepFun (fun j ω ↦ (fun i ↦ wStd i j ω, b₁ j ω, fun r ↦ W₁ j r ω)) P ∧
      (∀ j, IdentDistrib (fun ω ↦ (fun i ↦ wStd i j ω, b₁ j ω, fun r ↦ W₁ j r ω))
        (fun ω ↦ (fun i ↦ wStd i 0 ω, b₁ 0 ω, fun r ↦ W₁ 0 r ω)) P P) ∧
      IndepFun (fun ω i ↦ wStd i 0 ω) (fun ω ↦ (b₁ 0 ω, fun r ↦ W₁ 0 r ω)) P ∧
      iIndepFun (fun i ↦ wStd i 0) P ∧
      (∀ i, MemLp (wStd i 0) 2 P) ∧ (∀ i, ∫ ω, wStd i 0 ω ∂P = 0) ∧
      (∀ i, Var[wStd i 0; P] = 1) ∧ HasLaw (b₁ 0) (gaussianReal 0 vB) P ∧
      (∀ r, HasLaw (W₁ 0 r) (gaussianReal 0 vW) P) ∧
      IndepFun (b₁ 0) (fun ω r ↦ W₁ 0 r ω) P ∧ iIndepFun (W₁ 0) P := by
  intro vB vW
  let μB : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 vB
  let μW2 : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μW1 : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 vW
  let μStep : Measure ((Fin k → ℝ) × ℝ × (Fin d → ℝ)) :=
    μW2.prod ((gaussianReal 0 vB).prod μW1)
  let Ω := (Fin k → ℝ) × (ℕ → (Fin k → ℝ) × ℝ × (Fin d → ℝ))
  let P : Measure Ω := μB.prod (Measure.infinitePi fun _ ↦ μStep)
  let b₂ : Fin k → Ω → ℝ := fun i ω ↦ ω.1 i
  let wStd : Fin k → ℕ → Ω → ℝ := fun i j ω ↦ (ω.2 j).1 i
  let b₁ : ℕ → Ω → ℝ := fun j ω ↦ (ω.2 j).2.1
  let W₁ : ℕ → Fin d → Ω → ℝ := fun j r ω ↦ (ω.2 j).2.2 r
  have hb2_indep : iIndepFun b₂ P := iIndepFun_comp_measurePreserving measurePreserving_fst
    (fun i ↦ measurable_pi_apply i) (iIndepFun_pi fun _ ↦ aemeasurable_id)
  have hb2_law (i : Fin k) : HasLaw (b₂ i) (gaussianReal 0 vB) P :=
    ((measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 vB) i).comp
      (measurePreserving_fst (μ := μB) (ν := Measure.infinitePi fun _ ↦ μStep))).hasLaw
  have hrearr : Measurable (fun seq : ℕ → (Fin k → ℝ) × ℝ × (Fin d → ℝ) ↦
      (fun i j ↦ (seq j).1 i, fun j ↦ ((seq j).2.1, fun r ↦ (seq j).2.2 r))) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
      (measurable_pi_iff.mpr fun j ↦
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j))).prodMk
          (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r).comp
            (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))))
  have hstep_mp (j : ℕ) : MeasurePreserving (fun ω : Ω ↦ ω.2 j) P μStep :=
    (measurePreserving_eval_infinitePi (fun _ ↦ μStep) j).comp measurePreserving_snd
  have hw0_mp : MeasurePreserving (fun ω : Ω ↦ (ω.2 0).1) P μW2 :=
    measurePreserving_fst.comp (hstep_mp 0)
  have hw_law (i : Fin k) : HasLaw (wStd i 0) (gaussianReal 0 1) P :=
    ((measurePreserving_eval _ i).comp hw0_mp).hasLaw
  have hbw1_mp : MeasurePreserving (fun ω : Ω ↦ (ω.2 0).2) P ((gaussianReal 0 vB).prod μW1) :=
    measurePreserving_snd.comp (hstep_mp 0)
  have hW1_mp : MeasurePreserving (fun ω : Ω ↦ (ω.2 0).2.2) P μW1 :=
    measurePreserving_snd.comp hbw1_mp
  exact ⟨Ω, inferInstance, P, inferInstance, b₂, wStd, b₁, W₁, hb2_indep, hb2_law,
    indepFun_prod (μ := μB) (ν := Measure.infinitePi fun _ ↦ μStep) measurable_id hrearr,
    iIndepFun_comp_measurePreserving measurePreserving_snd (fun j ↦ measurable_pi_apply j)
      (iIndepFun_infinitePi fun _ ↦ measurable_id),
    fun j ↦ (hstep_mp j).hasLaw.identDistrib (hstep_mp 0).hasLaw,
    indepFun_comp_measurePreserving (hstep_mp 0) measurable_fst measurable_snd
      (indepFun_prod measurable_id measurable_id),
    iIndepFun_comp_measurePreserving hw0_mp (fun i ↦ measurable_pi_apply i)
      (iIndepFun_pi fun _ ↦ aemeasurable_id),
    fun i ↦ (hw_law i).hasGaussianLaw.memLp_two,
    fun i ↦ by rw [(hw_law i).integral_eq, integral_id_gaussianReal],
    fun i ↦ by rw [(hw_law i).variance_eq, variance_id_gaussianReal]; simp,
    (measurePreserving_fst.comp hbw1_mp).hasLaw,
    fun r ↦ ((measurePreserving_eval _ r).comp hW1_mp).hasLaw,
    indepFun_comp_measurePreserving hbw1_mp measurable_fst measurable_snd
      (indepFun_prod measurable_id measurable_id),
    iIndepFun_comp_measurePreserving hW1_mp (fun r ↦ measurable_pi_apply r)
      (iIndepFun_pi fun _ ↦ aemeasurable_id)⟩

/-- **Bias off-diagonal covariance counterexample**: for arbitrary `σb ≠ 0` and arbitrary `σw : ℝ`,
on distinct inputs `x₀ = fun _ : Fin 1 ↦ 0` and `x₁ = fun _ : Fin 1 ↦ 1`:
1. On an explicit probability space `(Ω, P)` realizing the shared bias `b ~ N(0, σb ^ 2)` across
   `x₀` and `x₁` together with i.i.d. Section 2.3 layer-1 and layer-2 weights and biases, the
   off-diagonal `(0, 1)` entry of the `2 × 2` bias covariance matrix equals `cov[b, b; P] = σb ^ 2`,
   disagreeing with `(σb ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 = 0`, while the second-layer
   pre-activations converge in distribution to `N(0, K^2(X, X))`.
2. For `ϕ = Real.tanh`, `ω ↦ Real.tanh (ω x₀) * Real.tanh (ω x₁)` is Bochner integrable under
   `P1 = gaussianProcessLaw 0 (nngpBaseKernel σb σw (d := 1)) _`, and the off-diagonal `(0, 1)`
   entry `nngpLayerKernel σb σw Real.tanh 2 x₀ x₁` equals
   `σb ^ 2 + σw ^ 2 * ∫ ω, Real.tanh (ω x₀) * Real.tanh (ω x₁) ∂P1`, which differs from
   `(σb ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 + σw ^ 2 * ∫ ... = 0 + σw ^ 2 * ∫ ...`. -/
theorem erratum_nngp_bias_offDiag_ne_identity (σb σw : ℝ) (hσb : σb ≠ 0) :
    let X : Fin 2 → (Fin 1 → ℝ) := Fin.cases (fun _ ↦ 0) (fun _ _ ↦ 1)
    let x₀ : Fin 1 → ℝ := X 0
    let x₁ : Fin 1 → ℝ := X 1
    let hK1 : IsCovarianceKernel (nngpBaseKernel σb σw (d := 1)) :=
      isCovarianceKernel_nngpBaseKernel σb σw
    let P1 : Measure ((Fin 1 → ℝ) → ℝ) :=
      gaussianProcessLaw 0 (nngpBaseKernel σb σw (d := 1)) hK1
    x₀ ≠ x₁ ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (b : Ω → ℝ) (wStd : Fin 1 → ℕ → Ω → ℝ) (b₁ : ℕ → Ω → ℝ) (W₁ : ℕ → Fin 1 → Ω → ℝ),
        HasLaw b (gaussianReal 0 (NNReal.mk (σb ^ 2) (sq_nonneg σb))) P ∧
        cov[b, b; P] = σb ^ 2 ∧
        (σb ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 = 0 ∧
        cov[b, b; P] ≠ (σb ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 ∧
        TendstoInDistribution
          (layerPreActEuclid σw X (fun _ ↦ b) wStd
            (fun j x ω ↦ Real.tanh (b₁ j ω + ∑ r : Fin 1, W₁ j r ω * x r)))
          atTop id (fun _ ↦ P)
          (multivariateGaussian 0 (Matrix.of fun p q : Fin 1 × Fin 2 ↦
            nngpLayerKernel σb σw Real.tanh 2 (X p.2) (X q.2)))) ∧
      Integrable (fun ω : (Fin 1 → ℝ) → ℝ ↦ Real.tanh (ω x₀) * Real.tanh (ω x₁)) P1 ∧
      nngpLayerKernel σb σw Real.tanh 2 x₀ x₁ =
        σb ^ 2 + σw ^ 2 * ∫ ω, Real.tanh (ω x₀) * Real.tanh (ω x₁) ∂P1 ∧
      nngpLayerKernel σb σw Real.tanh 2 x₀ x₁ ≠
        0 + σw ^ 2 * ∫ ω, Real.tanh (ω x₀) * Real.tanh (ω x₁) ∂P1 ∧
      nngpLayerKernel σb σw Real.tanh 2 x₀ x₁ ≠
        (σb ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 +
          σw ^ 2 * ∫ ω, Real.tanh (ω x₀) * Real.tanh (ω x₁) ∂P1 := by
  intro X x₀ x₁ hK1 P1
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by
    have a0 : x₀ 0 = 0 := rfl; have a1 : x₁ 0 = 1 := rfl
    have h0 := congrFun h 0; linarith
  obtain ⟨Ω, _, P, _, b₂, wStd, b₁, W₁, hb2_indep, hb2_law, hb2_bw_indep, hstep_indep,
    hstep_ident, hw_bw_indep, hw_indep, hw_lp, hw_mean, hw_var, hb1_law, hW1_law, hb1_W1_indep,
    hW1_indep⟩ := exists_twoLayer_iid_params 1 1 σb σw
  let b : Ω → ℝ := b₂ 0
  have hb_cov : cov[b, b; P] = σb ^ 2 := by
    rw [covariance_self (hb2_law 0).aemeasurable, (hb2_law 0).variance_eq, variance_id_gaussianReal]
    rfl
  have hid01 : (σb ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 = 0 := by simp
  have hσb2 : σb ^ 2 ≠ 0 := pow_ne_zero 2 hσb
  have hb_ne : cov[b, b; P] ≠ (σb ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 := by
    rw [hb_cov, hid01]; exact hσb2
  obtain ⟨htanh_m, htanh_g⟩ := measurable_and_linear_growth_tanh
  have hmat_eq :
      (Matrix.of fun p q : Fin 1 × Fin 2 ↦
        if p.1 = q.1 then nngpLayerKernel σb σw Real.tanh 2 (X p.2) (X q.2) else 0) =
      Matrix.of fun p q : Fin 1 × Fin 2 ↦ nngpLayerKernel σb σw Real.tanh 2 (X p.2) (X q.2) := by
    ext p q; simp [Subsingleton.elim p.1 q.1]
  have hclt := tendstoInDistribution_secondLayerPreAct_nngpLayerKernel (by decide : 0 < 1) σb σw
    htanh_m htanh_g X hb2_indep hb2_law hb2_bw_indep hstep_indep hstep_ident hw_bw_indep hw_indep
    hw_lp hw_mean hw_var hb1_law hW1_law hb1_W1_indep hW1_indep HasLaw.id
  have hb2_eq : (fun _ : Fin 1 ↦ b) = b₂ := by ext i ω; simp [b, Subsingleton.elim i 0]
  obtain ⟨hint, heq⟩ :=
    nngpLayerKernel_succ_eq_integral_gaussianProcessLaw σb σw htanh_m htanh_g (d := 1) le_rfl x₀ x₁
  change Integrable (fun ω : (Fin 1 → ℝ) → ℝ ↦ Real.tanh (ω x₀) * Real.tanh (ω x₁)) P1 at hint
  change nngpLayerKernel σb σw Real.tanh 2 x₀ x₁ =
      σb ^ 2 + σw ^ 2 * ∫ ω, Real.tanh (ω x₀) * Real.tanh (ω x₁) ∂P1 at heq
  have hne_zero : nngpLayerKernel σb σw Real.tanh 2 x₀ x₁ ≠
      0 + σw ^ 2 * ∫ ω, Real.tanh (ω x₀) * Real.tanh (ω x₁) ∂P1 := by
    rw [heq]; intro h; apply hσb2; linarith
  exact ⟨hx_ne, ⟨Ω, inferInstance, P, inferInstance, b, wStd, b₁, W₁, hb2_law 0, hb_cov, hid01,
    hb_ne, hb2_eq ▸ hmat_eq ▸ hclt⟩, hint, heq, hne_zero, hid01 ▸ hne_zero⟩

/-- **Raw second moment vs. variance counterexample (`Real.tanh · + 1`)**: under `gaussianReal 0 1`,
`ϕ = fun t ↦ Real.tanh t + 1` has `∫ u, ϕ u ∂N(0, 1) = 1 ≠ 0`, so
`Var[ϕ; N(0, 1)] = ∫ u, (ϕ u) ^ 2 ∂N(0, 1) - 1 ≠ ∫ u, (ϕ u) ^ 2 ∂N(0, 1)`. -/
theorem erratum_nngp_secondMoment_ne_cov :
    ∫ u, (Real.tanh u + 1) ∂(gaussianReal 0 1) = 1 ∧
      Var[fun t ↦ Real.tanh t + 1; gaussianReal 0 1] =
        ∫ u, (Real.tanh u + 1) ^ 2 ∂(gaussianReal 0 1) - 1 ∧
      ∫ u, (Real.tanh u + 1) ^ 2 ∂(gaussianReal 0 1) ≠
        Var[fun t ↦ Real.tanh t + 1; gaussianReal 0 1] := by
  let μ : Measure ℝ := gaussianReal 0 1
  obtain ⟨htanh_meas, htanh_growth⟩ := measurable_and_linear_growth_tanh
  have htanh_lp : MemLp Real.tanh 2 μ :=
    memLp_two_comp_of_linear_growth IsGaussian.hasGaussianLaw_id htanh_meas htanh_growth
  have htanh_mean : ∫ u, Real.tanh u ∂μ = 0 := by
    simpa [μ, integral_id_gaussianReal] using
      IsGaussian.integral_comp_sub_eq_zero_of_odd μ (fun x ↦ Real.tanh_neg x)
  have hϕ_mean : ∫ u, (Real.tanh u + 1) ∂μ = 1 := by
    rw [integral_add (htanh_lp.integrable one_le_two) (integrable_const (1 : ℝ)), htanh_mean]
    simp [μ]
  have hvar := variance_eq_sub (htanh_lp.add (memLp_const (1 : ℝ)))
  change Var[fun t ↦ Real.tanh t + 1; μ] =
      ∫ x, (Real.tanh x + 1) ^ 2 ∂μ - (∫ x, (Real.tanh x + 1) ∂μ) ^ 2 at hvar
  rw [hϕ_mean, one_pow] at hvar
  exact ⟨hϕ_mean, hvar, fun heq ↦ by linarith⟩

/-- **Raw second moment vs. variance counterexample (`NeuralNetwork.relu`)**: under
`gaussianReal 0 1`, `NeuralNetwork.relu` has closed-form uncentered second moment `1 / 2` and
variance `1 / 2 - 1 / (2 * Real.pi)`, which strictly differ. -/
theorem erratum_nngp_secondMoment_ne_cov_relu :
    ∫ z, (NeuralNetwork.relu z) ^ 2 ∂(gaussianReal 0 1) = 1 / 2 ∧
      Var[NeuralNetwork.relu; gaussianReal 0 1] = 1 / 2 - 1 / (2 * Real.pi) ∧
      ∫ z, (NeuralNetwork.relu z) ^ 2 ∂(gaussianReal 0 1) ≠
        Var[NeuralNetwork.relu; gaussianReal 0 1] := by
  let μ : Measure ℝ := gaussianReal 0 1
  obtain ⟨hrelu_meas, hrelu_growth⟩ := measurable_and_linear_growth_relu
  have hrelu_lp : MemLp NeuralNetwork.relu 2 μ :=
    memLp_two_comp_of_linear_growth IsGaussian.hasGaussianLaw_id hrelu_meas hrelu_growth
  have hsym : μ.map (fun x : ℝ ↦ -x) = μ := IsGaussian.map_neg_eq_self μ (by simp [μ])
  have hneg_eq : ∫ u, NeuralNetwork.relu (-u) ∂μ = ∫ u, NeuralNetwork.relu u ∂μ :=
    (integral_map measurable_neg.aemeasurable hrelu_meas.aestronglyMeasurable).symm.trans
      (by rw [hsym])
  have hsum_abs (u : ℝ) : NeuralNetwork.relu u + NeuralNetwork.relu (-u) = |u| := by
    rw [NeuralNetwork.relu_def, NeuralNetwork.relu_def]
    rcases le_total 0 u with hu | hu
    · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu), add_zero, abs_of_nonneg hu]
    · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu), zero_add, abs_of_nonpos hu]
  have hint_neg : Integrable (fun u ↦ NeuralNetwork.relu (-u)) μ :=
    (MeasurePreserving.integrable_comp ⟨measurable_neg, hsym⟩
      hrelu_meas.aestronglyMeasurable).mpr (hrelu_lp.integrable one_le_two)
  have hmean_sq : (∫ u, NeuralNetwork.relu u ∂μ) ^ 2 = 1 / (2 * Real.pi) := by
    have h1 : ∫ u, |u| ∂μ = ∫ u, (NeuralNetwork.relu u + NeuralNetwork.relu (-u)) ∂μ :=
      integral_congr_ae (.of_forall fun u ↦ (hsum_abs u).symm)
    rw [integral_add (hrelu_lp.integrable one_le_two) hint_neg, hneg_eq] at h1
    have habs := TauCeti.Probability.integral_abs_gaussianReal 1
    simp only [NNReal.coe_one] at habs
    have hmean : ∫ u, NeuralNetwork.relu u ∂μ = √(2 / Real.pi) / 2 := by linarith
    rw [hmean, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hsq_meas : Measurable (fun u : ℝ ↦ (NeuralNetwork.relu u) ^ 2) :=
    (continuous_pow 2).measurable.comp hrelu_meas
  have hneg_sq_eq : ∫ u, (NeuralNetwork.relu (-u)) ^ 2 ∂μ = ∫ u, (NeuralNetwork.relu u) ^ 2 ∂μ :=
    (integral_map measurable_neg.aemeasurable hsq_meas.aestronglyMeasurable).symm.trans
      (by rw [hsym])
  have hint_neg_sq : Integrable (fun u ↦ (NeuralNetwork.relu (-u)) ^ 2) μ :=
    (MeasurePreserving.integrable_comp ⟨measurable_neg, hsym⟩
      hsq_meas.aestronglyMeasurable).mpr hrelu_lp.integrable_sq
  have hsum_sq (u : ℝ) : (NeuralNetwork.relu u) ^ 2 + (NeuralNetwork.relu (-u)) ^ 2 = u ^ 2 := by
    rw [NeuralNetwork.relu_def, NeuralNetwork.relu_def]
    rcases le_total 0 u with hu | hu
    · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)]; ring
    · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu)]; ring
  have hsecond : ∫ z, (NeuralNetwork.relu z) ^ 2 ∂μ = 1 / 2 := by
    have hsq_id : ∫ u, u ^ 2 ∂μ = 1 := by
      simpa [μ] using TauCeti.Probability.integral_sq_gaussianReal 0 1
    have h1 : ∫ u, u ^ 2 ∂μ =
        ∫ u, ((NeuralNetwork.relu u) ^ 2 + (NeuralNetwork.relu (-u)) ^ 2) ∂μ :=
      integral_congr_ae (.of_forall fun u ↦ (hsum_sq u).symm)
    rw [integral_add hrelu_lp.integrable_sq hint_neg_sq, hneg_sq_eq, hsq_id] at h1; linarith
  have hvar : Var[NeuralNetwork.relu; μ] = 1 / 2 - 1 / (2 * Real.pi) := by
    rw [variance_eq_sub hrelu_lp]; simp only [Pi.pow_apply]; rw [hsecond, hmean_sq]
  have hne : (1 / 2 : ℝ) ≠ 1 / 2 - 1 / (2 * Real.pi) := by
    have hpi : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    linarith
  exact ⟨hsecond, hvar, by rw [hsecond, hvar]; exact hne⟩

/-- **Section 2.3 summand variance counterexample**: for `M₁ ≥ 1` and `σw ≠ 0`, on a product
probability space `(Ω, P)` with `W ~ N(0, σw ^ 2 / M₁)` independent of `Z ~ N(0, 1)`, the
Section 2.3 summand `V ω = Real.sqrt M₁ * W ω * NeuralNetwork.relu (Z ω)` has variance
`Var[V; P] = σw ^ 2 * (1 / 2) = σw ^ 2 * ∫ ω, (NeuralNetwork.relu (Z ω)) ^ 2 ∂P`, which strictly
differs from `σw ^ 2 * Var[fun ω ↦ NeuralNetwork.relu (Z ω); P]`. -/
theorem erratum_nngp_summand_cov_ne_postAct_cov {M₁ : ℕ} (hM₁ : 1 ≤ M₁) {σw : ℝ}
    (hσw : σw ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W Z : Ω → ℝ),
      HasLaw W (gaussianReal 0 ⟨σw ^ 2 / (M₁ : ℝ),
        div_nonneg (sq_nonneg σw) (Nat.cast_nonneg M₁)⟩) P ∧
      HasLaw Z (gaussianReal 0 1) P ∧
      W ⟂ᵢ[P] Z ∧
      let V : Ω → ℝ := fun ω ↦ Real.sqrt M₁ * W ω * NeuralNetwork.relu (Z ω)
      ∫ ω, V ω ∂P = 0 ∧
      Var[V; P] = σw ^ 2 * (1 / 2) ∧
      Var[V; P] = σw ^ 2 * ∫ ω, (NeuralNetwork.relu (Z ω)) ^ 2 ∂P ∧
      Var[V; P] ≠ σw ^ 2 * Var[fun ω ↦ NeuralNetwork.relu (Z ω); P] := by
  let vW : ℝ≥0 := ⟨σw ^ 2 / (M₁ : ℝ), div_nonneg (sq_nonneg σw) (Nat.cast_nonneg M₁)⟩
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 vW).prod (gaussianReal 0 1)
  let W : ℝ × ℝ → ℝ := Prod.fst
  let Z : ℝ × ℝ → ℝ := Prod.snd
  let V : ℝ × ℝ → ℝ := fun ω ↦ Real.sqrt M₁ * W ω * NeuralNetwork.relu (Z ω)
  have hW_law : HasLaw W (gaussianReal 0 vW) P := measurePreserving_fst.hasLaw
  have hZ_law : HasLaw Z (gaussianReal 0 1) P := measurePreserving_snd.hasLaw
  have hWZ : W ⟂ᵢ[P] Z := indepFun_prod measurable_id measurable_id
  obtain ⟨hrelu_m, hrelu_g⟩ := measurable_and_linear_growth_relu
  have hW_lp : MemLp W 2 P := hW_law.hasGaussianLaw.memLp_two
  have hR_lp : MemLp (fun ω ↦ NeuralNetwork.relu (Z ω)) 2 P :=
    memLp_two_comp_of_linear_growth hZ_law.hasGaussianLaw hrelu_m hrelu_g
  have hWR : W ⟂ᵢ[P] (fun ω ↦ NeuralNetwork.relu (Z ω)) := hWZ.comp measurable_id hrelu_m
  have hV_lp : MemLp V 2 P := by
    simpa only [V, mul_assoc] using
      (memLp_two_mul_of_indepFun hW_lp hR_lp hWR).const_mul (Real.sqrt M₁)
  have hW_mean : ∫ ω, W ω ∂P = 0 := by rw [hW_law.integral_eq, integral_id_gaussianReal]
  have hV_mean : ∫ ω, V ω ∂P = 0 := by
    have hV_eq : V = fun ω ↦ Real.sqrt M₁ * (W ω * NeuralNetwork.relu (Z ω)) :=
      funext fun _ ↦ by ring
    rw [hV_eq, integral_const_mul, hWR.integral_fun_mul_eq_mul_integral
      hW_lp.aestronglyMeasurable hR_lp.aestronglyMeasurable, hW_mean, zero_mul, mul_zero]
  have hW_sq : ∫ ω, (W ω) ^ 2 ∂P = σw ^ 2 / (M₁ : ℝ) := by
    have h1 := hW_law.integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).measurable.aestronglyMeasurable
    change ∫ ω, (W ω) ^ 2 ∂P = ∫ x, x ^ 2 ∂(gaussianReal 0 vW) at h1
    have hvW : (vW : ℝ) = σw ^ 2 / (M₁ : ℝ) := rfl
    rw [h1, TauCeti.Probability.integral_sq_gaussianReal 0 vW, hvW]; ring
  obtain ⟨hrelu_sq_id, hrelu_var_id, _⟩ := erratum_nngp_secondMoment_ne_cov_relu
  have hR_sq : ∫ ω, (NeuralNetwork.relu (Z ω)) ^ 2 ∂P = 1 / 2 := by
    have h1 := hZ_law.integral_comp (f := fun x : ℝ ↦ (NeuralNetwork.relu x) ^ 2)
      ((continuous_pow 2).measurable.comp hrelu_m).aestronglyMeasurable
    change ∫ ω, (NeuralNetwork.relu (Z ω)) ^ 2 ∂P =
      ∫ x, (NeuralNetwork.relu x) ^ 2 ∂(gaussianReal 0 1) at h1
    exact h1.trans hrelu_sq_id
  have hW2R2 : (fun ω ↦ (W ω) ^ 2) ⟂ᵢ[P] (fun ω ↦ (NeuralNetwork.relu (Z ω)) ^ 2) :=
    hWR.comp (continuous_pow 2).measurable (continuous_pow 2).measurable
  have hM1_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr hM₁
  have hV_sq : ∫ ω, (V ω) ^ 2 ∂P = σw ^ 2 * ∫ ω, (NeuralNetwork.relu (Z ω)) ^ 2 ∂P := by
    have hpt : (fun ω ↦ (V ω) ^ 2) =
        fun ω ↦ (M₁ : ℝ) * ((W ω) ^ 2 * (NeuralNetwork.relu (Z ω)) ^ 2) := by
      ext ω; dsimp [V]; rw [mul_pow, mul_pow, Real.sq_sqrt hM1_pos.le]; ring
    rw [hpt, integral_const_mul, hW2R2.integral_fun_mul_eq_mul_integral
      hW_lp.integrable_sq.aestronglyMeasurable hR_lp.integrable_sq.aestronglyMeasurable,
      hW_sq, ← mul_assoc, mul_div_cancel₀ _ hM1_pos.ne']
  have hV_var1 : Var[V; P] = σw ^ 2 * ∫ ω, (NeuralNetwork.relu (Z ω)) ^ 2 ∂P := by
    rw [variance_eq_sub hV_lp]; simp only [Pi.pow_apply]; rw [hV_sq, hV_mean]; ring
  have hV_var2 : Var[V; P] = σw ^ 2 * (1 / 2) := by rw [hV_var1, hR_sq]
  have hR_var : Var[fun ω ↦ NeuralNetwork.relu (Z ω); P] = 1 / 2 - 1 / (2 * Real.pi) :=
    ((hZ_law.identDistrib HasLaw.id).comp hrelu_m).variance_eq.trans hrelu_var_id
  have hne : Var[V; P] ≠ σw ^ 2 * Var[fun ω ↦ NeuralNetwork.relu (Z ω); P] := by
    rw [hV_var2, hR_var]
    have hσ : 0 < σw ^ 2 := sq_pos_of_ne_zero hσw
    have hpi : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    nlinarith
  exact ⟨ℝ × ℝ, inferInstance, P, inferInstance, W, Z, hW_law, hZ_law, hWZ,
    hV_mean, hV_var2, hV_var1, hne⟩

private lemma measurable_tanh_add01 :
    Measurable (fun ω : Fin 6 → ℝ ↦ Real.tanh (ω 0 + ω 1)) :=
  (NeuralNetwork.contDiff_tanh (k := 0)).continuous.measurable.comp
    ((measurable_pi_apply 0).add (measurable_pi_apply 1))

private lemma pi6_upd_even24 {i : Fin 6} (hi : i = 2 ∨ i = 4) (ω : Fin 6 → ℝ) :
    Function.update ω i 0 0 = ω 0 ∧ Function.update ω i 0 1 = ω 1 ∧
      Function.update ω i 0 3 = ω 3 ∧ Function.update ω i 0 5 = ω 5 := by
  rcases hi with rfl | rfl <;>
    refine ⟨Function.update_of_ne ?_ _ _, Function.update_of_ne ?_ _ _,
      Function.update_of_ne ?_ _ _, Function.update_of_ne ?_ _ _⟩ <;>
    decide

private lemma pi6_upd_odd35 {i : Fin 6} (hi : i = 3 ∨ i = 5) (ω : Fin 6 → ℝ) :
    Function.update ω i 0 0 = ω 0 ∧ Function.update ω i 0 1 = ω 1 ∧
      Function.update ω i 0 2 = ω 2 ∧ Function.update ω i 0 4 = ω 4 := by
  rcases hi with rfl | rfl <;>
    refine ⟨Function.update_of_ne ?_ _ _, Function.update_of_ne ?_ _ _,
      Function.update_of_ne ?_ _ _, Function.update_of_ne ?_ _ _⟩ <;>
    decide

private lemma indepFun_pi6_erase {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (i : Fin 6) {F : ℝ → α} {G : (Fin 6 → ℝ) → β} (hF : Measurable F) (hG : Measurable G)
    (hG_ind : ∀ ω : Fin 6 → ℝ, G (Function.update ω i 0) = G ω) :
    IndepFun (fun ω : Fin 6 → ℝ ↦ F (ω i)) G (Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) := by
  let P := Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1
  have hpi : iIndepFun (fun j (ω : Fin 6 → ℝ) ↦ ω j) P := iIndepFun_pi fun _ ↦ aemeasurable_id
  let rebuild : (Finset.univ.erase i → ℝ) → (Fin 6 → ℝ) := fun u j ↦
    if hj : j = i then 0 else u ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
  have hreb : Measurable rebuild := measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · simp [rebuild, hj]
    · simp only [rebuild, dite_eq_right hj]; exact measurable_pi_apply _
  have hind := (hpi.indepFun_finset {i} (Finset.univ.erase i)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _))
    fun j ↦ measurable_pi_apply j).comp
    (hF.comp (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩)) (hG.comp hreb)
  refine hind.congr .rfl (.of_forall fun ω ↦ (congrArg G ?_).trans (hG_ind ω))
  ext j; by_cases hj : j = i <;> simp [rebuild, hj]

private lemma integral_pi6_coord_mul_eq_zero (i : Fin 6) {G : (Fin 6 → ℝ) → ℝ}
    (hG : Measurable G) (hG_ind : ∀ ω : Fin 6 → ℝ, G (Function.update ω i 0) = G ω) :
    ∫ ω, ω i * G ω ∂(Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) = 0 := by
  have hind := indepFun_pi6_erase i measurable_id hG hG_ind
  dsimp only [id_eq] at hind
  rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
      hG.aestronglyMeasurable,
    ((measurePreserving_eval (fun _ : Fin 6 ↦ gaussianReal 0 1) i).hasLaw).integral_eq,
    integral_id_gaussianReal, zero_mul]

private lemma integral_pi6_coord_sq_mul_eq (i : Fin 6) {G : (Fin 6 → ℝ) → ℝ}
    (hG : Measurable G) (hG_ind : ∀ ω : Fin 6 → ℝ, G (Function.update ω i 0) = G ω) :
    ∫ ω, (ω i) ^ 2 * G ω ∂(Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) =
      ∫ ω, G ω ∂(Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) := by
  let P := Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1
  have hind := indepFun_pi6_erase i (continuous_pow 2).measurable hG hG_ind
  rw [hind.integral_fun_mul_eq_mul_integral
      ((continuous_pow 2).measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
      hG.aestronglyMeasurable]
  have h1 := ((measurePreserving_eval (fun _ : Fin 6 ↦ gaussianReal 0 1) i).hasLaw).integral_comp
    (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).measurable.aestronglyMeasurable
  change ∫ ω, (ω i) ^ 2 ∂P = ∫ x, x ^ 2 ∂(gaussianReal 0 1) at h1
  rw [h1, TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num

private lemma integral_pi6_add_coord_mul (i : Fin 6) {F G H : (Fin 6 → ℝ) → ℝ}
    (hFH : Integrable (fun ω ↦ F ω * H ω) (Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1))
    (hAll : Integrable (fun ω ↦ (F ω + ω i * G ω) * H ω)
      (Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1))
    (hGH_m : Measurable (fun ω ↦ G ω * H ω))
    (hGH_ind : ∀ ω : Fin 6 → ℝ, G (Function.update ω i 0) * H (Function.update ω i 0) = G ω * H ω) :
    ∫ ω, (F ω + ω i * G ω) * H ω ∂(Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) =
      ∫ ω, F ω * H ω ∂(Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) := by
  rw [show (fun ω ↦ (F ω + ω i * G ω) * H ω) = (fun ω ↦ F ω * H ω) + fun ω ↦ ω i * (G ω * H ω)
      from funext fun _ ↦ by dsimp; ring,
    Pi.add_def, integral_add hFH ((hAll.sub hFH).congr (.of_forall fun ω ↦ by
      simp only [Pi.sub_apply]; ring)),
    integral_pi6_coord_mul_eq_zero i hGH_m hGH_ind, add_zero]

private lemma integral_pi6_add_coord_sq_mul (i : Fin 6) {F G H : (Fin 6 → ℝ) → ℝ}
    (hFH : Integrable (fun ω ↦ F ω * H ω) (Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1))
    (hAll : Integrable (fun ω ↦ (F ω + (ω i) ^ 2 * G ω) * H ω)
      (Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1))
    (hGH_m : Measurable (fun ω ↦ G ω * H ω))
    (hGH_ind : ∀ ω : Fin 6 → ℝ, G (Function.update ω i 0) * H (Function.update ω i 0) = G ω * H ω) :
    ∫ ω, (F ω + (ω i) ^ 2 * G ω) * H ω ∂(Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) =
      ∫ ω, F ω * H ω ∂(Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) +
        ∫ ω, G ω * H ω ∂(Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) := by
  rw [show (fun ω ↦ (F ω + (ω i) ^ 2 * G ω) * H ω) =
      (fun ω ↦ F ω * H ω) + fun ω ↦ (ω i) ^ 2 * (G ω * H ω) from funext fun _ ↦ by dsimp; ring,
    Pi.add_def, integral_add hFH ((hAll.sub hFH).congr (.of_forall fun ω ↦ by
      simp only [Pi.sub_apply]; ring)),
    integral_pi6_coord_sq_mul_eq i hGH_m hGH_ind]

private lemma memLp_two_coord_sq_pi6 (i : Fin 6) :
    MemLp (fun ω : Fin 6 → ℝ ↦ (ω i) ^ 2) 2 (Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) := by
  have h4 : MemLp (fun ω : Fin 6 → ℝ ↦ ω i) 4 (Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) :=
    ((measurePreserving_eval (fun _ : Fin 6 ↦ gaussianReal 0 1) i).hasLaw).hasGaussianLaw.memLp
      (by simp)
  refine (memLp_two_iff_integrable_sq
    ((continuous_pow 2).measurable.comp (measurable_pi_apply i)).aestronglyMeasurable).mpr
    (h4.integrable_norm_pow'.congr (.of_forall fun ω ↦ ?_))
  simp only [Real.norm_eq_abs]; calc |ω i| ^ 4 = (|ω i| ^ 2) ^ 2 := by ring
    _ = ((ω i) ^ 2) ^ 2 := by rw [sq_abs]

private lemma memLp_two_z_and_sq_pi6 (ib iw : Fin 6) :
    let P := Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1
    let z : (Fin 6 → ℝ) → ℝ := fun ω ↦ ω ib + ω iw * Real.tanh (ω 0 + ω 1)
    MemLp z 2 P ∧ MemLp (fun ω ↦ (z ω) ^ 2) 2 P := by
  intro P z
  have hz_m : Measurable z :=
    (measurable_pi_apply ib).add ((measurable_pi_apply iw).mul measurable_tanh_add01)
  have hcoord (i : Fin 6) : MemLp (fun ω : Fin 6 → ℝ ↦ ω i) 2 P :=
    (measurePreserving_eval (fun _ : Fin 6 ↦ gaussianReal 0 1) i).hasLaw.hasGaussianLaw.memLp_two
  have hprod : MemLp (fun ω : Fin 6 → ℝ ↦ ω iw * Real.tanh (ω 0 + ω 1)) 2 P :=
    (hcoord iw).norm.mono' ((measurable_pi_apply iw).mul measurable_tanh_add01).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_le_one _))
  refine ⟨(hcoord ib).add hprod, ?_⟩
  refine (((memLp_two_coord_sq_pi6 ib).const_mul 2).add
    ((memLp_two_coord_sq_pi6 iw).const_mul 2)).mono'
    ((continuous_pow 2).measurable.comp hz_m).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hg_sq : (Real.tanh (ω 0 + ω 1)) ^ 2 ≤ 1 := by
    have h := abs_tanh_le_one (ω 0 + ω 1)
    nlinarith [sq_abs (Real.tanh (ω 0 + ω 1)), abs_nonneg (Real.tanh (ω 0 + ω 1))]
  have hmul_le : (ω iw * Real.tanh (ω 0 + ω 1)) ^ 2 ≤ (ω iw) ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hg_sq
  dsimp [z]; nlinarith [sq_nonneg (ω ib - ω iw * Real.tanh (ω 0 + ω 1))]

private lemma identDistrib_z_pi6 :
    let P := Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1
    IdentDistrib (fun ω : Fin 6 → ℝ ↦ ω 2 + ω 4 * Real.tanh (ω 0 + ω 1))
      (fun ω : Fin 6 → ℝ ↦ ω 3 + ω 5 * Real.tanh (ω 0 + ω 1)) P P := by
  intro P
  have hz1_m : Measurable (fun ω : Fin 6 → ℝ ↦ ω 2 + ω 4 * Real.tanh (ω 0 + ω 1)) :=
    (measurable_pi_apply 2).add ((measurable_pi_apply 4).mul measurable_tanh_add01)
  have hz2_m : Measurable (fun ω : Fin 6 → ℝ ↦ ω 3 + ω 5 * Real.tanh (ω 0 + ω 1)) :=
    (measurable_pi_apply 3).add ((measurable_pi_apply 5).mul measurable_tanh_add01)
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 6 ↦ ℝ) σ
  have hmp : MeasurePreserving e P P := by
    simpa [P] using measurePreserving_piCongrLeft (fun _ : Fin 6 ↦ gaussianReal 0 1) σ
  have hcomp : (fun ω : Fin 6 → ℝ ↦ ω 3 + ω 5 * Real.tanh (ω 0 + ω 1)) ∘ e =
      fun ω : Fin 6 → ℝ ↦ ω 2 + ω 4 * Real.tanh (ω 0 + ω 1) := by
    ext ω
    have he (i : Fin 6) : e ω (σ i) = ω i :=
      MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ ↦ ℝ) ω i
    have h0 : e ω 0 = ω 0 := by simpa [show σ 0 = 0 by decide] using he 0
    have h1 : e ω 1 = ω 1 := by simpa [show σ 1 = 1 by decide] using he 1
    have h3 : e ω 3 = ω 2 := by simpa [show σ 2 = 3 by decide] using he 2
    have h5 : e ω 5 = ω 4 := by simpa [show σ 4 = 5 by decide] using he 4
    dsimp; rw [h0, h1, h3, h5]
  exact ⟨hz1_m.aemeasurable, hz2_m.aemeasurable,
    by rw [← hcomp, ← Measure.map_map hz2_m e.measurable, hmp.map_eq]⟩

private lemma integral_pi6_tanh_z21_z22_sq :
    let P := Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1
    let g : (Fin 6 → ℝ) → ℝ := fun ω ↦ Real.tanh (ω 0 + ω 1)
    let z₂₁ : (Fin 6 → ℝ) → ℝ := fun ω ↦ ω 2 + ω 4 * g ω
    let z₂₂ : (Fin 6 → ℝ) → ℝ := fun ω ↦ ω 3 + ω 5 * g ω
    MemLp (fun ω ↦ (g ω) ^ 2) 2 P ∧
      ∫ ω, (z₂₁ ω) ^ 2 ∂P = 1 + ∫ ω, (g ω) ^ 2 ∂P ∧
      ∫ ω, (z₂₂ ω) ^ 2 ∂P = 1 + ∫ ω, (g ω) ^ 2 ∂P ∧
      ∫ ω, (z₂₁ ω) ^ 2 * (z₂₂ ω) ^ 2 ∂P =
        1 + 2 * (∫ ω, (g ω) ^ 2 ∂P) + ∫ ω, ((g ω) ^ 2) ^ 2 ∂P := by
  intro P g z₂₁ z₂₂
  obtain ⟨_, hz21_sq_lp⟩ := memLp_two_z_and_sq_pi6 2 4
  obtain ⟨_, hz22_sq_lp⟩ := memLp_two_z_and_sq_pi6 3 5
  have hsq_m (i : Fin 6) : Measurable (fun ω : Fin 6 → ℝ ↦ (ω i) ^ 2) :=
    (continuous_pow 2).measurable.comp (measurable_pi_apply i)
  have hg_m : Measurable g := measurable_tanh_add01
  have hg2_m : Measurable (fun ω ↦ (g ω) ^ 2) := (continuous_pow 2).measurable.comp hg_m
  have hz22_m : Measurable z₂₂ := (measurable_pi_apply 3).add ((measurable_pi_apply 5).mul hg_m)
  have hg_sq_le (ω : Fin 6 → ℝ) : (g ω) ^ 2 ≤ 1 := by
    have h := abs_tanh_le_one (ω 0 + ω 1); nlinarith [sq_abs (g ω), abs_nonneg (g ω)]
  have hg2_lp : MemLp (fun ω ↦ (g ω) ^ 2) 2 P :=
    (memLp_const (1 : ℝ)).mono' hg2_m.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg_sq_le ω)
  let A₁ : (Fin 6 → ℝ) → ℝ := fun ω ↦ (ω 2) ^ 2 + (ω 4) ^ 2 * (g ω) ^ 2
  let A₂ : (Fin 6 → ℝ) → ℝ := fun ω ↦ (ω 3) ^ 2 + (ω 5) ^ 2 * (g ω) ^ 2
  have hA1_m : Measurable A₁ := (hsq_m 2).add ((hsq_m 4).mul hg2_m)
  have hA2_m : Measurable A₂ := (hsq_m 3).add ((hsq_m 5).mul hg2_m)
  have hwg2_lp (iw : Fin 6) : MemLp (fun ω : Fin 6 → ℝ ↦ (ω iw) ^ 2 * (g ω) ^ 2) 2 P :=
    (memLp_two_coord_sq_pi6 iw).mono' ((hsq_m iw).mul hg2_m).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_of_le_one_right (sq_nonneg _) (hg_sq_le ω))
  have hA1_lp : MemLp A₁ 2 P := (memLp_two_coord_sq_pi6 2).add (hwg2_lp 4)
  have hA2_lp : MemLp A₂ 2 P := (memLp_two_coord_sq_pi6 3).add (hwg2_lp 5)
  have h_one (i : Fin 6) : ∫ ω, (ω i) ^ 2 ∂P = 1 := by
    simpa [P] using integral_pi6_coord_sq_mul_eq i (G := fun _ ↦ (1 : ℝ)) measurable_const
      (fun _ ↦ rfl)
  have h5g := integral_pi6_coord_sq_mul_eq 5 hg2_m fun ω ↦ by
    obtain ⟨u0, u1, _, _⟩ := pi6_upd_odd35 (Or.inr rfl) ω; dsimp [g]; rw [u0, u1]
  change ∫ ω, (ω 5) ^ 2 * (g ω) ^ 2 ∂P = ∫ ω, (g ω) ^ 2 ∂P at h5g
  have hz21_m : ∫ ω, (z₂₁ ω) ^ 2 ∂P = 1 + ∫ ω, (g ω) ^ 2 ∂P := by
    have h1 := integral_pi6_add_coord_mul 2 (F := A₁) (G := fun ω ↦ 2 * ω 4 * g ω)
      (H := fun _ ↦ 1)
      ((hA1_lp.integrable one_le_two).congr (.of_forall fun ω ↦ (mul_one (A₁ ω)).symm))
      ((hz21_sq_lp.integrable one_le_two).congr (.of_forall fun ω ↦ by
        dsimp [z₂₁, A₁]; ring))
      (((measurable_const.mul (measurable_pi_apply 4)).mul hg_m).mul measurable_const) fun ω ↦ by
        obtain ⟨u0, u1, _, _⟩ := pi6_upd_even24 (Or.inl rfl) ω
        dsimp [g]; rw [Function.update_of_ne (by decide), u0, u1]
    have h4g := integral_pi6_coord_sq_mul_eq 4 hg2_m fun ω ↦ by
      obtain ⟨u0, u1, _, _⟩ := pi6_upd_even24 (Or.inr rfl) ω; dsimp [g]; rw [u0, u1]
    change ∫ ω, (ω 4) ^ 2 * (g ω) ^ 2 ∂P = ∫ ω, (g ω) ^ 2 ∂P at h4g
    have hz21_eq : ∫ ω, (z₂₁ ω) ^ 2 ∂P = ∫ ω, A₁ ω ∂P := by
      rw [integral_congr_ae (.of_forall fun ω ↦
        show (z₂₁ ω) ^ 2 = (A₁ ω + ω 2 * (2 * ω 4 * g ω)) * 1 by dsimp [z₂₁, A₁]; ring)]
      exact h1.trans (integral_congr_ae (.of_forall fun ω ↦ mul_one (A₁ ω)))
    rw [hz21_eq, integral_add ((memLp_two_coord_sq_pi6 2).integrable one_le_two)
      ((hwg2_lp 4).integrable one_le_two), h_one 2, h4g]
  refine ⟨hg2_lp, hz21_m,
    ((identDistrib_z_pi6.comp (continuous_pow 2).measurable).integral_eq).symm.trans hz21_m, ?_⟩
  have h1 : Integrable (fun ω ↦ A₁ ω * (z₂₂ ω) ^ 2) P := hA1_lp.integrable_mul hz22_sq_lp
  have h12 : Integrable (fun ω ↦ A₁ ω * A₂ ω) P := hA1_lp.integrable_mul hA2_lp
  have hs1 := integral_pi6_add_coord_mul 2 (F := A₁) (G := fun ω ↦ 2 * ω 4 * g ω)
    (H := fun ω ↦ (z₂₂ ω) ^ 2) h1 ((hz21_sq_lp.integrable_mul hz22_sq_lp).congr
      (.of_forall fun ω ↦ by dsimp [z₂₁, A₁]; ring))
    (((measurable_const.mul (measurable_pi_apply 4)).mul hg_m).mul
      ((continuous_pow 2).measurable.comp hz22_m)) fun ω ↦ by
      obtain ⟨u0, u1, u3, u5⟩ := pi6_upd_even24 (Or.inl rfl) ω
      dsimp [g, z₂₂]; rw [Function.update_of_ne (by decide), u0, u1, u3, u5]
  have hs2 := integral_pi6_add_coord_mul 3 (F := A₂) (G := fun ω ↦ 2 * ω 5 * g ω)
    (H := A₁) (h12.congr (.of_forall fun ω ↦ mul_comm (A₁ ω) (A₂ ω)))
    (h1.congr (.of_forall fun ω ↦ by dsimp [z₂₂, A₂]; ring))
    (((measurable_const.mul (measurable_pi_apply 5)).mul hg_m).mul hA1_m) fun ω ↦ by
      obtain ⟨u0, u1, u2, u4⟩ := pi6_upd_odd35 (Or.inl rfl) ω
      dsimp [g, A₁]; rw [Function.update_of_ne (by decide), u0, u1, u2, u4]
  have hs3 := integral_pi6_add_coord_sq_mul 2 (F := fun ω ↦ (ω 4) ^ 2 * (g ω) ^ 2)
    (G := fun _ ↦ 1) (H := A₂) ((hwg2_lp 4).integrable_mul hA2_lp)
    (h12.congr (.of_forall fun ω ↦ by dsimp [A₁]; ring))
    (measurable_const.mul hA2_m) fun ω ↦ by
      obtain ⟨u0, u1, u3, u5⟩ := pi6_upd_even24 (Or.inl rfl) ω
      dsimp [g, A₂]; rw [u0, u1, u3, u5]
  have h4sq := integral_pi6_coord_sq_mul_eq 4 (hg2_m.mul hA2_m) fun ω ↦ by
    obtain ⟨u0, u1, u3, u5⟩ := pi6_upd_even24 (Or.inr rfl) ω; dsimp [g, A₂]; rw [u0, u1, u3, u5]
  have hs4 := integral_pi6_add_coord_sq_mul 3 (F := fun ω ↦ (ω 5) ^ 2 * (g ω) ^ 2)
    (G := fun _ ↦ 1) (H := fun ω ↦ (g ω) ^ 2) ((hwg2_lp 5).integrable_mul hg2_lp)
    ((hA2_lp.integrable_mul hg2_lp).congr (.of_forall fun ω ↦ by dsimp [A₂]; ring))
    (measurable_const.mul hg2_m) fun ω ↦ by
      obtain ⟨u0, u1, _, _⟩ := pi6_upd_odd35 (Or.inl rfl) ω
      dsimp [g]; rw [u0, u1]
  have h5sq := integral_pi6_coord_sq_mul_eq 5 (hg2_m.mul hg2_m) fun ω ↦ by
    obtain ⟨u0, u1, _, _⟩ := pi6_upd_odd35 (Or.inr rfl) ω; dsimp [g]; rw [u0, u1]
  have hA2m : ∫ ω, A₂ ω ∂P = 1 + ∫ ω, (g ω) ^ 2 ∂P := by
    rw [integral_add ((memLp_two_coord_sq_pi6 3).integrable one_le_two)
      ((hwg2_lp 5).integrable one_le_two), h_one 3, h5g]
  have step1 : ∫ ω, (z₂₁ ω) ^ 2 * (z₂₂ ω) ^ 2 ∂P = ∫ ω, A₁ ω * (z₂₂ ω) ^ 2 ∂P := by
    rw [integral_congr_ae (.of_forall fun ω ↦
      show (z₂₁ ω) ^ 2 * (z₂₂ ω) ^ 2 = (A₁ ω + ω 2 * (2 * ω 4 * g ω)) * (z₂₂ ω) ^ 2 by
        dsimp [z₂₁, A₁]; ring)]
    exact hs1
  have step2 : ∫ ω, A₁ ω * (z₂₂ ω) ^ 2 ∂P = ∫ ω, A₁ ω * A₂ ω ∂P := by
    rw [integral_congr_ae (.of_forall fun ω ↦
      show A₁ ω * (z₂₂ ω) ^ 2 = (A₂ ω + ω 3 * (2 * ω 5 * g ω)) * A₁ ω by
        dsimp [z₂₂, A₂]; ring), hs2]
    exact integral_congr_ae (.of_forall fun ω ↦ mul_comm (A₂ ω) (A₁ ω))
  have step3 : ∫ ω, A₁ ω * A₂ ω ∂P = ∫ ω, (g ω) ^ 2 * A₂ ω ∂P + ∫ ω, A₂ ω ∂P := by
    rw [integral_congr_ae (.of_forall fun ω ↦
      show A₁ ω * A₂ ω = ((ω 4) ^ 2 * (g ω) ^ 2 + (ω 2) ^ 2 * 1) * A₂ ω by
        dsimp [A₁]; ring), hs3]
    congr 1
    · rw [integral_congr_ae (.of_forall fun ω ↦ mul_assoc ((ω 4) ^ 2) ((g ω) ^ 2) (A₂ ω))]
      exact h4sq
    · exact integral_congr_ae (.of_forall fun ω ↦ one_mul (A₂ ω))
  have step4 : ∫ ω, (g ω) ^ 2 * A₂ ω ∂P = ∫ ω, ((g ω) ^ 2) ^ 2 ∂P + ∫ ω, (g ω) ^ 2 ∂P := by
    rw [integral_congr_ae (.of_forall fun ω ↦
      show (g ω) ^ 2 * A₂ ω = ((ω 5) ^ 2 * (g ω) ^ 2 + (ω 3) ^ 2 * 1) * (g ω) ^ 2 by
        dsimp [A₂]; ring), hs4]
    congr 1
    · refine (integral_congr_ae (.of_forall fun ω ↦
        mul_assoc ((ω 5) ^ 2) ((g ω) ^ 2) ((g ω) ^ 2))).trans (h5sq.trans ?_)
      exact integral_congr_ae (.of_forall fun ω ↦ (sq ((g ω) ^ 2)).symm)
    · exact integral_congr_ae (.of_forall fun ω ↦ one_mul ((g ω) ^ 2))
  rw [step1, step2, step3, step4, hA2m]; ring

/-- **Finite-width cross-neuron non-independence counterexample**: on
`P = Measure.pi (fun _ : Fin 6 ↦ gaussianReal 0 1)` realizing a random neural network with input
dimension `d = 1`, hidden width `M₁ = 1`, output width `M₂ = 2`, `σb = 1`, `σw = 1`, and
`ϕ = Real.tanh` evaluated at `x = fun _ ↦ 1`, the two second-layer pre-activations
`z₂₁ ω = ω 2 + ω 4 * Real.tanh (ω 0 + ω 1)` and `z₂₂ ω = ω 3 + ω 5 * Real.tanh (ω 0 + ω 1)`
satisfy `cov[z₂₁, z₂₂; P] = 0` and `IdentDistrib z₂₁ z₂₂ P P`, yet
`cov[fun ω ↦ (z₂₁ ω) ^ 2, fun ω ↦ (z₂₂ ω) ^ 2; P] > 0`, and therefore `¬ IndepFun z₂₁ z₂₂ P`. -/
theorem erratum_nngp_finiteWidth_not_indepFun :
    let P : Measure (Fin 6 → ℝ) := Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1
    let z₂₁ : (Fin 6 → ℝ) → ℝ := fun ω ↦ ω 2 + ω 4 * Real.tanh (ω 0 + ω 1)
    let z₂₂ : (Fin 6 → ℝ) → ℝ := fun ω ↦ ω 3 + ω 5 * Real.tanh (ω 0 + ω 1)
    cov[z₂₁, z₂₂; P] = 0 ∧ IdentDistrib z₂₁ z₂₂ P P ∧
      0 < cov[fun ω ↦ (z₂₁ ω) ^ 2, fun ω ↦ (z₂₂ ω) ^ 2; P] ∧ ¬ IndepFun z₂₁ z₂₂ P := by
  intro P z₂₁ z₂₂
  let g : (Fin 6 → ℝ) → ℝ := fun ω ↦ Real.tanh (ω 0 + ω 1)
  have hg_c : Continuous g :=
    (NeuralNetwork.contDiff_tanh (k :=
      0)).continuous.comp ((continuous_apply 0).add (continuous_apply 1))
  have hz22_m : Measurable z₂₂ :=
    (measurable_pi_apply 3).add ((measurable_pi_apply 5).mul hg_c.measurable)
  obtain ⟨hz21_lp, hz21_sq_lp⟩ := memLp_two_z_and_sq_pi6 2 4
  obtain ⟨hz22_lp, hz22_sq_lp⟩ := memLp_two_z_and_sq_pi6 3 5
  have hcoord_lp (i : Fin 6) : MemLp (fun ω : Fin 6 → ℝ ↦ ω i) 2 P :=
    (measurePreserving_eval (fun _ : Fin 6 ↦ gaussianReal 0 1) i).hasLaw.hasGaussianLaw.memLp_two
  have hmean_z (ib iw : Fin 6) (hiw0 : iw ≠ 0) (hiw1 : iw ≠ 1) :
      ∫ ω, (ω ib + ω iw * g ω) ∂P = 0 := by
    have hprod_int : Integrable (fun ω : Fin 6 → ℝ ↦ ω iw * g ω) P :=
      ((memLp_two_z_and_sq_pi6 ib iw).1.sub (hcoord_lp ib)).integrable one_le_two |>.congr
        (.of_forall fun ω ↦ by simp [g])
    rw [integral_add ((hcoord_lp ib).integrable one_le_two) hprod_int,
      ((measurePreserving_eval (fun _ : Fin 6 ↦ gaussianReal 0 1) ib).hasLaw).integral_eq,
      integral_id_gaussianReal, integral_pi6_coord_mul_eq_zero iw hg_c.measurable
        (fun ω ↦ by dsimp [g]; rw [Function.update_of_ne hiw0.symm,
          Function.update_of_ne hiw1.symm]),
      add_zero]
  have hcov_zero : cov[z₂₁, z₂₂; P] = 0 := by
    rw [covariance_eq_sub hz21_lp hz22_lp]
    change (∫ ω, z₂₁ ω * z₂₂ ω ∂P) - (∫ ω, z₂₁ ω ∂P) * (∫ ω, z₂₂ ω ∂P) = 0
    rw [hmean_z 2 4 (by decide) (by decide), hmean_z 3 5 (by decide) (by decide), mul_zero,
      sub_zero]
    have h1 := integral_pi6_add_coord_mul 4 (F := fun ω ↦ ω 2) (G := g) (H := z₂₂)
      ((hcoord_lp 2).integrable_mul hz22_lp) (hz21_lp.integrable_mul hz22_lp)
      (hg_c.measurable.mul hz22_m) fun ω ↦ by
        obtain ⟨u0, u1, u3, u5⟩ := pi6_upd_even24 (Or.inr rfl) ω
        dsimp [g, z₂₂]; rw [u0, u1, u3, u5]
    rw [show (fun ω ↦ (ω 2 + ω 4 * g ω) * z₂₂ ω) = fun ω ↦ z₂₁ ω * z₂₂ ω from rfl,
      integral_pi6_coord_mul_eq_zero 2 hz22_m fun ω ↦ by
        obtain ⟨u0, u1, u3, u5⟩ := pi6_upd_even24 (Or.inl rfl) ω; dsimp [z₂₂]; rw [u0, u1, u3, u5]]
      at h1
    exact h1
  obtain ⟨hg2_lp, hz21_m, hz22_m, hprod_sq⟩ := integral_pi6_tanh_z21_z22_sq
  have hcov_sq_eq_var :
      cov[fun ω ↦ (z₂₁ ω) ^ 2, fun ω ↦ (z₂₂ ω) ^ 2; P] = Var[fun ω ↦ (g ω) ^ 2; P] := by
    rw [covariance_eq_sub hz21_sq_lp hz22_sq_lp, variance_eq_sub hg2_lp]
    change (∫ ω, (z₂₁ ω) ^ 2 * (z₂₂ ω) ^ 2 ∂P) -
        (∫ ω, (z₂₁ ω) ^ 2 ∂P) * (∫ ω, (z₂₂ ω) ^ 2 ∂P) =
      (∫ ω, ((g ω) ^ 2) ^ 2 ∂P) - (∫ ω, (g ω) ^ 2 ∂P) ^ 2
    rw [hprod_sq, hz21_m, hz22_m]; ring
  have hvar_pos : 0 < Var[fun ω ↦ (g ω) ^ 2; P] := by
    by_contra hnot
    have hae_vol := (TauCeti.Probability.pi_volume_absolutelyContinuous_pi_gaussianReal
      (Fin 6)).ae_eq (ae_eq_integral_of_variance_eq_zero hg2_lp
        (le_antisymm (not_lt.mp hnot) (variance_nonneg _ P)))
    have heq_all : (fun ω : Fin 6 → ℝ ↦ (g ω) ^ 2) = fun _ ↦ ∫ ω, (g ω) ^ 2 ∂P :=
      ((hg_c.pow 2).ae_eq_iff_eq (Measure.pi fun _ : Fin 6 ↦ volume) continuous_const).mp hae_vol
    have h0 := congrFun heq_all (fun _ ↦ 0)
    have h1 := congrFun heq_all (fun _ ↦ 1)
    simp only [g, add_zero, Real.tanh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    rw [← h0] at h1
    have htanh2 : Real.tanh (1 + 1) = 0 := sq_eq_zero_iff.mp h1
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at htanh2
    rcases htanh2 with hsinh | hcosh
    · rw [Real.sinh_eq, div_eq_zero_iff] at hsinh
      rcases hsinh with hnum | hden
      · linarith [Real.exp_lt_exp.mpr (by norm_num : -(1 + 1 : ℝ) < 1 + 1)]
      · norm_num at hden
    · exact (Real.cosh_pos (1 + 1)).ne' hcosh
  have hcov_sq_pos : 0 < cov[fun ω ↦ (z₂₁ ω) ^ 2, fun ω ↦ (z₂₂ ω) ^ 2; P] :=
    hcov_sq_eq_var ▸ hvar_pos
  exact ⟨hcov_zero, identDistrib_z_pi6, hcov_sq_pos, fun hind ↦ hcov_sq_pos.ne'
    ((hind.comp (continuous_pow 2).measurable (continuous_pow 2).measurable).covariance_eq_zero
      hz21_sq_lp hz22_sq_lp)⟩

end Counterexamples
end ProbabilityTheory

end Papers.arxiv_2102_13403

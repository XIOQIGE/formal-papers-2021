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

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2102_13403.NeuralGaussianProcessKernel

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Neural-Network Gaussian Processes: Wide-Layer Central Limit Asymptotics

Formalization of the wide-layer multivariate central limit theorem and inductive Gaussian process
convergence from Section 2.3 of Mengwu Guo, Andrea Manzoni, Maurice Amendt, Paolo Conti, and Jan S.
Hesthaven, *Multi-fidelity regression using artificial neural networks: efficient approximation of
parameter-dependent output quantities* (`arXiv:2102.13403v1`), proved under standard Lean axioms.
(The Section 2.3 counterexamples are formalized separately in
`Papers.«arxiv-2102.13403».NeuralGaussianProcessErrata`.)

## Main declarations

* `ProbabilityTheory.firstLayerPreAct`, `ProbabilityTheory.firstLayerPostAct`,
  `ProbabilityTheory.firstLayerPreAct_eq_affineLayer_eval`,
  `ProbabilityTheory.firstLayerPostAct_eq_multidimAct_affineLayer_eval`,
  `ProbabilityTheory.identDistrib_firstLayerRow_of_indepFun`,
  `ProbabilityTheory.iIndepFun_firstLayerPreAct`, `ProbabilityTheory.identDistrib_firstLayerPreAct`,
  `ProbabilityTheory.iIndepFun_firstLayerPostAct`,
  `ProbabilityTheory.identDistrib_firstLayerPostAct`,
  `ProbabilityTheory.integral_firstLayerPreAct_eq_zero`,
  `ProbabilityTheory.mean_and_covariance_firstLayerPreAct_eq_nngpBaseKernel`,
  `ProbabilityTheory.exists_nontrivial_firstLayerPreAct_witness`,
  `ProbabilityTheory.nngpJointGramMatrix`, `ProbabilityTheory.posSemidef_nngpJointGramMatrix`,
  `ProbabilityTheory.layerPreActEuclid`,
  `ProbabilityTheory.tendstoInDistribution_layerPreActEuclid`,
  `ProbabilityTheory.layerPreActEuclid_firstLayerPostAct`,
  `ProbabilityTheory.tendstoInDistribution_secondLayerPreAct_of_firstLayerPostAct`,
  `ProbabilityTheory.tendstoInDistribution_secondLayerPreAct_nngpLayerKernel`,
  `ProbabilityTheory.iIndepFun_and_hasLaw_neuron_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_layerPreActEuclid_nngpLayerKernel`,
  `ProbabilityTheory.exists_nngp_inductive_step_realization`.

## Source correspondence

From `main.tex` (`arXiv:2102.13403v1`, Section 2.3, lines 218–229):
lines 220–228 (`firstLayerPreAct`, `firstLayerPostAct`, `iIndepFun_firstLayerPreAct`,
`identDistrib_firstLayerPreAct`, `iIndepFun_firstLayerPostAct`, `identDistrib_firstLayerPostAct`,
`mean_and_covariance_firstLayerPreAct_eq_nngpBaseKernel`,
`exists_nontrivial_firstLayerPreAct_witness`, `nngpJointGramMatrix`, `layerPreActEuclid`,
`tendstoInDistribution_layerPreActEuclid`,
`tendstoInDistribution_secondLayerPreAct_of_firstLayerPostAct`,
`iIndepFun_and_hasLaw_neuron_multivariateGaussian`,
`tendstoInDistribution_layerPreActEuclid_nngpLayerKernel`). For the Section 2.3 statement
discrepancies and compiling counterexamples, see
`Papers.«arxiv-2102.13403».NeuralGaussianProcessErrata`.
-/

@[expose] public section

namespace Papers.arxiv_2102_13403

open Filter Finset Matrix MeasureTheory _root_.ProbabilityTheory WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private lemma hasLaw_multivariateGaussian_zero_of_hasGaussianLaw {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hV : HasGaussianLaw V P) (hm : ∫ ω, V ω ∂P = 0)
    (hcov : ∀ p q : ι, cov[fun ω ↦ V ω p, fun ω ↦ V ω q; P] = S p q) :
    HasLaw V (multivariateGaussian 0 S) P := by
  refine ⟨hV.aemeasurable, ?_⟩
  have : IsGaussian (P.map V) := hV.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [integral_map hV.aemeasurable (f := fun u : EuclideanSpace ℝ ι ↦ u) (by fun_prop),
      integral_id_multivariateGaussian, hm]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun p q ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS,
      covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
        (Measurable.aestronglyMeasurable (by fun_prop)) hV.aemeasurable]
    have hproj (r : ι) : (fun u : EuclideanSpace ℝ ι ↦
        ⟪(EuclideanSpace.basisFun ι ℝ).toBasis r, u⟫) ∘ V = fun ω ↦ V ω r := by
      ext ω; simp [PiLp.inner_apply]
    rw [hproj p, hproj q, hcov p q]; simp
private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  have hcosh : 0 < Real.cosh u := Real.cosh_pos u
  have hsq : |Real.sinh u| ≤ Real.cosh u := by
    have h1 := Real.sqrt_le_sqrt (by linarith [Real.cosh_sq_sub_sinh_sq u] :
      Real.sinh u ^ 2 ≤ Real.cosh u ^ 2)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hcosh.le] at h1
  rwa [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh, div_le_one hcosh]
private lemma memLp_two_comp_of_linear_growth_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    {ϕ : ℝ → ℝ} (hϕ_meas : Measurable ϕ) (hϕ_growth : ∃ C ≥ 0, ∀ u, |ϕ u| ≤ C * (1 + |u|)) :
    MemLp (fun ω ↦ ϕ (Z ω)) 2 P := by
  obtain ⟨C, _, hC⟩ := hϕ_growth
  exact (((memLp_const (1 : ℝ)).add hZ.norm).const_mul C).mono'
    (hϕ_meas.comp_aemeasurable hZ.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC (Z ω)))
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

/-! ### 2. Finite-Width Layer-1 Exactness and Inductive Multivariate Central Limit Theorem -/

section FirstLayerExactness

/-- Pre-activation `z_i^1(x)(ω) = b₁ i ω + ∑ j : Fin d, W₁ i j ω * x j` of neuron `i` in the first
hidden layer at input `x : Fin d → ℝ`. -/
def firstLayerPreAct {Ω : Type*} {M₁ d : ℕ} (b₁ : Fin M₁ → Ω → ℝ)
    (W₁ : Fin M₁ → Fin d → Ω → ℝ) (i : Fin M₁) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  b₁ i ω + ∑ j : Fin d, W₁ i j ω * x j
theorem firstLayerPreAct_def {Ω : Type*} {M₁ d : ℕ} (b₁ : Fin M₁ → Ω → ℝ)
    (W₁ : Fin M₁ → Fin d → Ω → ℝ) (i : Fin M₁) (x : Fin d → ℝ) (ω : Ω) :
    firstLayerPreAct b₁ W₁ i x ω = b₁ i ω + ∑ j : Fin d, W₁ i j ω * x j := rfl
/-- Post-activation `x_i^1(x)(ω) = ϕ (firstLayerPreAct b₁ W₁ i x ω)` of neuron `i` in the first
hidden layer under scalar activation `ϕ : ℝ → ℝ`. -/
def firstLayerPostAct {Ω : Type*} {M₁ d : ℕ} (ϕ : ℝ → ℝ) (b₁ : Fin M₁ → Ω → ℝ)
    (W₁ : Fin M₁ → Fin d → Ω → ℝ) (i : Fin M₁) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  ϕ (firstLayerPreAct b₁ W₁ i x ω)
theorem firstLayerPostAct_def {Ω : Type*} {M₁ d : ℕ} (ϕ : ℝ → ℝ) (b₁ : Fin M₁ → Ω → ℝ)
    (W₁ : Fin M₁ → Fin d → Ω → ℝ) (i : Fin M₁) (x : Fin d → ℝ) (ω : Ω) :
    firstLayerPostAct ϕ b₁ W₁ i x ω = ϕ (firstLayerPreAct b₁ W₁ i x ω) := rfl
/-- Samplewise identification of `firstLayerPreAct` with `NeuralNetwork.AffineLayer.eval`. -/
theorem firstLayerPreAct_eq_affineLayer_eval {Ω : Type*} {M₁ d : ℕ} (b₁ : Fin M₁ → Ω → ℝ)
    (W₁ : Fin M₁ → Fin d → Ω → ℝ) (i : Fin M₁) (x : Fin d → ℝ) (ω : Ω) :
    (NeuralNetwork.AffineLayer.mk (Matrix.of fun r s ↦ W₁ r s ω) (fun r ↦ b₁ r ω)).eval x i =
      firstLayerPreAct b₁ W₁ i x ω := by
  simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, firstLayerPreAct,
    add_comm]
/-- Samplewise identification of `firstLayerPostAct` with `NeuralNetwork.multidimAct ϕ`. -/
theorem firstLayerPostAct_eq_multidimAct_affineLayer_eval {Ω : Type*} {M₁ d : ℕ} (ϕ : ℝ → ℝ)
    (b₁ : Fin M₁ → Ω → ℝ) (W₁ : Fin M₁ → Fin d → Ω → ℝ) (i : Fin M₁) (x : Fin d → ℝ) (ω : Ω) :
    NeuralNetwork.multidimAct ϕ ((NeuralNetwork.AffineLayer.mk (Matrix.of fun r s ↦ W₁ r s ω)
      (fun r ↦ b₁ r ω)).eval x) i = firstLayerPostAct ϕ b₁ W₁ i x ω := by
  rw [NeuralNetwork.multidimAct_apply, firstLayerPreAct_eq_affineLayer_eval, firstLayerPostAct_def]
/-- If within each neuron `i` the bias `b₁ i` is independent of `W₁ i` and the weights `W₁ i j`
are mutually independent across `j`, with identically distributed biases and weights across neurons,
then the full rows `(b₁ i, W₁ i)` are identically distributed across `i, i' : Fin M₁`. -/
theorem identDistrib_firstLayerRow_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M₁ d : ℕ} {b₁ : Fin M₁ → Ω → ℝ} {W₁ : Fin M₁ → Fin d → Ω → ℝ}
    (hbW : ∀ i, IndepFun (b₁ i) (fun ω j ↦ W₁ i j ω) P) (hW : ∀ i, iIndepFun (W₁ i) P)
    (hb_ident : ∀ i i', IdentDistrib (b₁ i) (b₁ i') P P)
    (hW_ident : ∀ i i' j, IdentDistrib (W₁ i j) (W₁ i' j) P P) (i i' : Fin M₁) :
    IdentDistrib (fun ω ↦ (b₁ i ω, fun j ↦ W₁ i j ω))
      (fun ω ↦ (b₁ i' ω, fun j ↦ W₁ i' j ω)) P P := by
  have hb_m (q : Fin M₁) : AEMeasurable (b₁ q) P := (hb_ident q q).aemeasurable_fst
  have hW_m (q : Fin M₁) (j : Fin d) : AEMeasurable (W₁ q j) P :=
    (hW_ident q q j).aemeasurable_fst
  have hW_vec (q : Fin M₁) : AEMeasurable (fun ω j ↦ W₁ q j ω) P :=
    aemeasurable_pi_iff.mpr (hW_m q)
  refine ⟨(hb_m i).prodMk (hW_vec i), (hb_m i').prodMk (hW_vec i'), ?_⟩
  rw [(hbW i).map_prod_eq_prod_map_map (hb_m i) (hW_vec i),
    (hbW i').map_prod_eq_prod_map_map (hb_m i') (hW_vec i'),
    (hW i).map_fun_eq_pi_map (hW_m i), (hW i').map_fun_eq_pi_map (hW_m i'),
    (hb_ident i i').map_eq]
  congr 2; ext j : 1; exact (hW_ident i i' j).map_eq
/-- Mutual independence of `(b₁ i, W₁ i)` implies mutual independence of `firstLayerPreAct`. -/
theorem iIndepFun_firstLayerPreAct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ d m : ℕ} {b₁ : Fin M₁ → Ω → ℝ} {W₁ : Fin M₁ → Fin d → Ω → ℝ}
    (hrow_indep : iIndepFun (fun i ω ↦ (b₁ i ω, fun j ↦ W₁ i j ω)) P)
    (X : Fin m → (Fin d → ℝ)) : iIndepFun (fun i ω r ↦ firstLayerPreAct b₁ W₁ i (X r) ω) P :=
  hrow_indep.comp (fun _ (p : ℝ × (Fin d → ℝ)) r ↦ p.1 + ∑ j : Fin d, p.2 j * X r j)
    (fun _ ↦ by fun_prop)
/-- Identical distribution of `(b₁ i, W₁ i)` implies identical distribution of
`firstLayerPreAct`. -/
theorem identDistrib_firstLayerPreAct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ d m : ℕ} {b₁ : Fin M₁ → Ω → ℝ} {W₁ : Fin M₁ → Fin d → Ω → ℝ} {i i' : Fin M₁}
    (hrow_ident : IdentDistrib (fun ω ↦ (b₁ i ω, fun j ↦ W₁ i j ω))
      (fun ω ↦ (b₁ i' ω, fun j ↦ W₁ i' j ω)) P P) (X : Fin m → (Fin d → ℝ)) :
    IdentDistrib (fun ω r ↦ firstLayerPreAct b₁ W₁ i (X r) ω)
      (fun ω r ↦ firstLayerPreAct b₁ W₁ i' (X r) ω) P P := by
  let G : (ℝ × (Fin d → ℝ)) → (Fin m → ℝ) := fun p r ↦ p.1 + ∑ j : Fin d, p.2 j * X r j
  have hG : Measurable G := measurable_pi_iff.mpr fun r ↦ measurable_fst.add
    (Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp measurable_snd).mul (measurable_const))
  exact hrow_ident.comp hG
/-- Mutual independence of `(b₁ i, W₁ i)` and measurability of `ϕ` imply mutual independence of
`firstLayerPostAct`. -/
theorem iIndepFun_firstLayerPostAct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ d m : ℕ} {ϕ : ℝ → ℝ} (hϕ : Measurable ϕ) {b₁ : Fin M₁ → Ω → ℝ}
    {W₁ : Fin M₁ → Fin d → Ω → ℝ}
    (hrow_indep : iIndepFun (fun i ω ↦ (b₁ i ω, fun j ↦ W₁ i j ω)) P)
    (X : Fin m → (Fin d → ℝ)) : iIndepFun (fun i ω r ↦ firstLayerPostAct ϕ b₁ W₁ i (X r) ω) P :=
  (iIndepFun_firstLayerPreAct hrow_indep X).comp (fun _ ↦ NeuralNetwork.multidimAct ϕ)
    (fun _ ↦ measurable_pi_iff.mpr fun r ↦ hϕ.comp (measurable_pi_apply r))
/-- Identical distribution of `(b₁ i, W₁ i)` and measurability of `ϕ` imply identical distribution
of `firstLayerPostAct`. -/
theorem identDistrib_firstLayerPostAct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ d m : ℕ} {ϕ : ℝ → ℝ} (hϕ : Measurable ϕ) {b₁ : Fin M₁ → Ω → ℝ}
    {W₁ : Fin M₁ → Fin d → Ω → ℝ} {i i' : Fin M₁}
    (hrow_ident : IdentDistrib (fun ω ↦ (b₁ i ω, fun j ↦ W₁ i j ω))
      (fun ω ↦ (b₁ i' ω, fun j ↦ W₁ i' j ω)) P P) (X : Fin m → (Fin d → ℝ)) :
    IdentDistrib (fun ω r ↦ firstLayerPostAct ϕ b₁ W₁ i (X r) ω)
      (fun ω r ↦ firstLayerPostAct ϕ b₁ W₁ i' (X r) ω) P P :=
  (identDistrib_firstLayerPreAct hrow_ident X).comp
    (measurable_pi_iff.mpr fun r ↦ hϕ.comp (measurable_pi_apply r))
/-- When `b₁ i` and `W₁ i j` are integrable with zero expectation, `firstLayerPreAct b₁ W₁ i x`
has zero expectation at every input `x : Fin d → ℝ`. -/
theorem integral_firstLayerPreAct_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ d : ℕ} {b₁ : Fin M₁ → Ω → ℝ} {W₁ : Fin M₁ → Fin d → Ω → ℝ} {i : Fin M₁}
    (hb_int : Integrable (b₁ i) P) (hW_int : ∀ j, Integrable (W₁ i j) P)
    (hb_mean : ∫ ω, b₁ i ω ∂P = 0) (hW_mean : ∀ j, ∫ ω, W₁ i j ω ∂P = 0) (x : Fin d → ℝ) :
    ∫ ω, firstLayerPreAct b₁ W₁ i x ω ∂P = 0 := by
  simp only [firstLayerPreAct]
  rw [integral_add hb_int (integrable_finsetSum Finset.univ fun j _ ↦ (hW_int j).mul_const (x j)),
    hb_mean, zero_add, integral_finsetSum Finset.univ fun j _ ↦ (hW_int j).mul_const (x j)]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_mul_const, hW_mean j, zero_mul]

/-- **First-layer exact `nngpBaseKernel` mean and covariance**: when `0 < d`, `b₁ i` has mean `0`
and variance `σb ^ 2`, each `W₁ i j` has mean `0` and variance `σw ^ 2 / d`, `b₁ i` is independent
of each `W₁ i j`, and `W₁ i j` are pairwise independent across `j : Fin d`, the first-layer
pre-activation `firstLayerPreAct b₁ W₁ i` has mean `0` and covariance
`nngpBaseKernel σb σw x x'` at all `x, x' : Fin d → ℝ`. -/
theorem mean_and_covariance_firstLayerPreAct_eq_nngpBaseKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M₁ d : ℕ} (hd : 0 < d) {σb σw : ℝ} {b₁ : Fin M₁ → Ω → ℝ} {W₁ : Fin M₁ → Fin d → Ω → ℝ}
    {i : Fin M₁} (hb_lp : MemLp (b₁ i) 2 P) (hW_lp : ∀ j, MemLp (W₁ i j) 2 P)
    (hb_mean : ∫ ω, b₁ i ω ∂P = 0) (hb_var : Var[b₁ i; P] = σb ^ 2)
    (hW_mean : ∀ j, ∫ ω, W₁ i j ω ∂P = 0) (hW_var : ∀ j, Var[W₁ i j; P] = σw ^ 2 / (d : ℝ))
    (hbW_indep : ∀ j, IndepFun (b₁ i) (W₁ i j) P)
    (hW_indep : Pairwise fun j j' ↦ IndepFun (W₁ i j) (W₁ i j') P) (x x' : Fin d → ℝ) :
    ∫ ω, firstLayerPreAct b₁ W₁ i x ω ∂P = 0 ∧
      cov[firstLayerPreAct b₁ W₁ i x, firstLayerPreAct b₁ W₁ i x'; P] =
        nngpBaseKernel σb σw x x' := by
  refine ⟨integral_firstLayerPreAct_eq_zero (hb_lp.integrable one_le_two)
    (fun j ↦ (hW_lp j).integrable one_le_two) hb_mean hW_mean x, ?_⟩
  have hsum_lp (u : Fin d → ℝ) : MemLp (fun ω ↦ ∑ j : Fin d, W₁ i j ω * u j) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hW_lp j).mul_const (u j)
  have hpre (u : Fin d → ℝ) :
      firstLayerPreAct b₁ W₁ i u = b₁ i + fun ω ↦ ∑ j : Fin d, W₁ i j ω * u j := rfl
  have hcr : cov[b₁ i, fun ω ↦ ∑ j : Fin d, W₁ i j ω * x' j; P] = 0 := by
    rw [covariance_fun_sum_right (fun j ↦ (hW_lp j).mul_const (x' j)) hb_lp]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [covariance_mul_const_right, (hbW_indep j).covariance_eq_zero hb_lp (hW_lp j), zero_mul]
  have hcl : cov[fun ω ↦ ∑ j : Fin d, W₁ i j ω * x j, b₁ i; P] = 0 := by
    rw [covariance_fun_sum_left (fun j ↦ (hW_lp j).mul_const (x j)) hb_lp]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [covariance_mul_const_left,
        (hbW_indep j).symm.covariance_eq_zero (hW_lp j) hb_lp, zero_mul]
  have hw : cov[fun ω ↦ ∑ j : Fin d, W₁ i j ω * x j,
      fun ω ↦ ∑ j' : Fin d, W₁ i j' ω * x' j'; P] = (σw ^ 2 / (d : ℝ)) * dotProduct x x' := by
    rw [covariance_fun_sum_fun_sum (fun j ↦ (hW_lp j).mul_const (x j))
      (fun j' ↦ (hW_lp j').mul_const (x' j'))]
    have hrow (j : Fin d) :
        ∑ j' : Fin d, cov[fun ω ↦ W₁ i j ω * x j, fun ω ↦ W₁ i j' ω * x' j'; P] =
          (σw ^ 2 / (d : ℝ)) * (x j * x' j) := by
      rw [Finset.sum_eq_single j]
      · rw [covariance_mul_const_left, covariance_mul_const_right,
          covariance_self (hW_lp j).aestronglyMeasurable.aemeasurable, hW_var j]; ring
      · intro j' _ hne
        rw [covariance_mul_const_left, covariance_mul_const_right,
          (hW_indep hne.symm).covariance_eq_zero (hW_lp j) (hW_lp j')]; ring
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hrow, ← Finset.mul_sum]; rfl
  rw [hpre x, hpre x', covariance_add_left hb_lp (hsum_lp x) (hb_lp.add (hsum_lp x')),
    covariance_add_right hb_lp hb_lp (hsum_lp x'),
    covariance_add_right (hsum_lp x) hb_lp (hsum_lp x'),
    covariance_self hb_lp.aestronglyMeasurable.aemeasurable, hb_var, hcr, hcl, hw, add_zero,
    zero_add, nngpBaseKernel_of_pos σb σw hd]

/-- Non-degenerate multi-neuron, multi-input witness for `iIndepFun_firstLayerPreAct` and
`mean_and_covariance_firstLayerPreAct_eq_nngpBaseKernel` with `d = 2`, `M₁ = 2`, `σb = 1`, `σw = 1`,
distinct inputs `X 0 ≠ X 1`, and strictly nonzero off-diagonal covariance
`nngpBaseKernel 1 1 (X 0) (X 1) = 3 / 2 ≠ 0`. -/
theorem exists_nontrivial_firstLayerPreAct_witness :
    let X : Fin 2 → (Fin 2 → ℝ) := Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun _ _ ↦ 1)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (b₁ : Fin 2 → Ω → ℝ) (W₁ : Fin 2 → Fin 2 → Ω → ℝ),
      X 0 ≠ X 1 ∧
      nngpBaseKernel 1 1 (X 0) (X 1) = 3 / 2 ∧
      nngpBaseKernel 1 1 (X 0) (X 1) ≠ 0 ∧
      iIndepFun (fun i ω ↦ (b₁ i ω, fun j ↦ W₁ i j ω)) P ∧
      iIndepFun (fun i ω r ↦ firstLayerPreAct b₁ W₁ i (X r) ω) P ∧
      (∀ i, MemLp (b₁ i) 2 P) ∧ (∀ i j, MemLp (W₁ i j) 2 P) ∧
      (∀ i, ∫ ω, b₁ i ω ∂P = 0) ∧ (∀ i, Var[b₁ i; P] = 1 ^ 2) ∧
      (∀ i j, ∫ ω, W₁ i j ω ∂P = 0) ∧ (∀ i j, Var[W₁ i j; P] = 1 ^ 2 / (2 : ℝ)) ∧
      (∀ i j, IndepFun (b₁ i) (W₁ i j) P) ∧
      (∀ i, Pairwise fun j j' ↦ IndepFun (W₁ i j) (W₁ i j') P) ∧
      (∀ i x, ∫ ω, firstLayerPreAct b₁ W₁ i x ω ∂P = 0) ∧
      (∀ i x x', cov[firstLayerPreAct b₁ W₁ i x, firstLayerPreAct b₁ W₁ i x'; P] =
        nngpBaseKernel 1 1 x x') ∧
      cov[firstLayerPreAct b₁ W₁ 0 (X 0), firstLayerPreAct b₁ W₁ 0 (X 1); P] ≠ 0 := by
  intro X
  let μW : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (1 / 2)
  let μRow : Measure (ℝ × (Fin 2 → ℝ)) := (gaussianReal 0 1).prod μW
  let Ω := Fin 2 → ℝ × (Fin 2 → ℝ)
  let P : Measure Ω := Measure.pi fun _ : Fin 2 ↦ μRow
  let b₁ : Fin 2 → Ω → ℝ := fun i ω ↦ (ω i).1
  let W₁ : Fin 2 → Fin 2 → Ω → ℝ := fun i j ω ↦ (ω i).2 j
  have hX_ne : X 0 ≠ X 1 := fun h ↦ by
    have h0 : X 0 1 = 0 := rfl
    have h1 : X 1 1 = 1 := rfl
    have heq := congrFun h 1
    linarith
  have hK_val : nngpBaseKernel 1 1 (X 0) (X 1) = 3 / 2 := by
    rw [nngpBaseKernel_of_pos 1 1 (by decide)]
    have h00 : X 0 0 = 1 := rfl
    have h01 : X 0 1 = 0 := rfl
    have h10 : X 1 0 = 1 := rfl
    have h11 : X 1 1 = 1 := rfl
    simp only [dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]
    norm_num
  have hK_ne : nngpBaseKernel 1 1 (X 0) (X 1) ≠ 0 := by rw [hK_val]; norm_num
  have hrow_indep : iIndepFun (fun i ω ↦ (b₁ i ω, fun j ↦ W₁ i j ω)) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hrow_mp (i : Fin 2) : MeasurePreserving (fun ω : Ω ↦ ω i) P μRow :=
    measurePreserving_eval (fun _ : Fin 2 ↦ μRow) i
  have hb_law (i : Fin 2) : HasLaw (b₁ i) (gaussianReal 0 1) P :=
    (measurePreserving_fst.comp (hrow_mp i)).hasLaw
  have hW_row_mp (i : Fin 2) : MeasurePreserving (fun ω : Ω ↦ (ω i).2) P μW :=
    measurePreserving_snd.comp (hrow_mp i)
  have hW_law (i j : Fin 2) : HasLaw (W₁ i j) (gaussianReal 0 (1 / 2)) P :=
    ((measurePreserving_eval _ j).comp (hW_row_mp i)).hasLaw
  have hb_lp (i : Fin 2) : MemLp (b₁ i) 2 P := (hb_law i).hasGaussianLaw.memLp_two
  have hW_lp (i j : Fin 2) : MemLp (W₁ i j) 2 P := (hW_law i j).hasGaussianLaw.memLp_two
  have hb_mean (i : Fin 2) : ∫ ω, b₁ i ω ∂P = 0 := by
    rw [(hb_law i).integral_eq, integral_id_gaussianReal]
  have hb_var (i : Fin 2) : Var[b₁ i; P] = 1 ^ 2 := by
    rw [(hb_law i).variance_eq, variance_id_gaussianReal]; simp
  have hW_mean (i j : Fin 2) : ∫ ω, W₁ i j ω ∂P = 0 := by
    rw [(hW_law i j).integral_eq, integral_id_gaussianReal]
  have hW_var (i j : Fin 2) : Var[W₁ i j; P] = 1 ^ 2 / (2 : ℝ) := by
    rw [(hW_law i j).variance_eq, variance_id_gaussianReal]; simp
  have hbW_indep (i j : Fin 2) : IndepFun (b₁ i) (W₁ i j) P :=
    indepFun_comp_measurePreserving (hrow_mp i) measurable_fst
      ((measurable_pi_apply j).comp measurable_snd)
      (indepFun_prod measurable_id (measurable_pi_apply j))
  have hW_indep (i : Fin 2) : Pairwise fun j j' ↦ IndepFun (W₁ i j) (W₁ i j') P :=
    fun _ _ hj ↦ (iIndepFun_comp_measurePreserving (hW_row_mp i) (fun q ↦ measurable_pi_apply q)
      (iIndepFun_pi fun _ ↦ aemeasurable_id)).indepFun hj
  have hmc (i : Fin 2) (x x' : Fin 2 → ℝ) :=
    mean_and_covariance_firstLayerPreAct_eq_nngpBaseKernel (by decide : 0 < 2) (hb_lp i)
      (hW_lp i) (hb_mean i) (hb_var i) (hW_mean i) (hW_var i) (hbW_indep i) (hW_indep i) x x'
  refine ⟨Ω, inferInstance, P, inferInstance, b₁, W₁, hX_ne, hK_val, hK_ne, hrow_indep,
    iIndepFun_firstLayerPreAct hrow_indep X, hb_lp, hW_lp, hb_mean, hb_var, hW_mean, hW_var,
    hbW_indep, hW_indep, fun i x ↦ (hmc i x x).1, fun i x x' ↦ (hmc i x x').2, ?_⟩
  rw [(hmc 0 (X 0) (X 1)).2]
  exact hK_ne

end FirstLayerExactness

section InductiveLayerCLT

/-- Block-diagonal `(k × m) × (k × m)` joint Gram matrix across `k` output neurons at `m` input
locations, with diagonal neuron blocks `(r, s) ↦ σb ^ 2 + σw ^ 2 * M r s` (`p.1 = q.1`) and zero
off-diagonal blocks (`p.1 ≠ q.1`). -/
def nngpJointGramMatrix (σb σw : ℝ) {k m : ℕ} (M : Fin m → Fin m → ℝ) :
    Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then σb ^ 2 + σw ^ 2 * M p.2 q.2 else 0

theorem nngpJointGramMatrix_def (σb σw : ℝ) {k m : ℕ} (M : Fin m → Fin m → ℝ) :
    nngpJointGramMatrix σb σw (k := k) M =
      Matrix.of fun p q ↦ if p.1 = q.1 then σb ^ 2 + σw ^ 2 * M p.2 q.2 else 0 := rfl
@[simp, grind =] theorem nngpJointGramMatrix_apply (σb σw : ℝ) {k m : ℕ} (M : Fin m → Fin m → ℝ)
    (p q : Fin k × Fin m) : nngpJointGramMatrix σb σw M p q =
      if p.1 = q.1 then σb ^ 2 + σw ^ 2 * M p.2 q.2 else 0 := rfl
theorem nngpJointGramMatrix_diag_block (σb σw : ℝ) {k m : ℕ}
    (M : Fin m → Fin m → ℝ) (i : Fin k) (r s : Fin m) :
    nngpJointGramMatrix σb σw M (i, r) (i, s) = σb ^ 2 + σw ^ 2 * M r s := by
  simp [nngpJointGramMatrix]
theorem nngpJointGramMatrix_offDiag_block (σb σw : ℝ) {k m : ℕ} (M : Fin m → Fin m → ℝ)
    {i i' : Fin k} (hne : i ≠ i') (r s : Fin m) :
    nngpJointGramMatrix σb σw M (i, r) (i', s) = 0 := by simp [nngpJointGramMatrix, hne]

private lemma posSemidef_const_add_smul {m : ℕ} (σb σw : ℝ) {M : Fin m → Fin m → ℝ}
    (hM : (Matrix.of M).PosSemidef) :
    (Matrix.of fun r s : Fin m ↦ σb ^ 2 + σw ^ 2 * M r s).PosSemidef := by
  have hconst : (Matrix.of fun _ _ : Fin m ↦ σb ^ 2).PosSemidef := by
    have h := (isCovarianceKernel_const (T := Fin m) (sq_nonneg σb) Finset.univ).submatrix
      (fun r : Fin m ↦ ⟨r, Finset.mem_univ r⟩)
    have heq : ((Matrix.of fun _ _ : ↥(Finset.univ : Finset (Fin m)) ↦ σb ^ 2).submatrix
        (fun r : Fin m ↦ ⟨r, Finset.mem_univ r⟩)
        (fun r : Fin m ↦ ⟨r, Finset.mem_univ r⟩)) = Matrix.of fun _ _ : Fin m ↦ σb ^ 2 := by
      ext; rfl
    rwa [heq] at h
  have hadd : (Matrix.of fun r s : Fin m ↦ σb ^ 2 + σw ^ 2 * M r s) =
      (Matrix.of fun _ _ : Fin m ↦ σb ^ 2) + σw ^ 2 • Matrix.of M := by ext; simp
  exact hadd ▸ hconst.add (hM.smul (sq_nonneg σw))
/-- Whenever `Matrix.of M` is positive semidefinite, `nngpJointGramMatrix σb σw M` is positive
semidefinite. -/
theorem posSemidef_nngpJointGramMatrix (σb σw : ℝ) {k m : ℕ} {M : Fin m → Fin m → ℝ}
    (hM : (Matrix.of M).PosSemidef) : (nngpJointGramMatrix σb σw (k := k) M).PosSemidef := by
  have hsingle := posSemidef_const_add_smul σb σw hM
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun p q ↦ by
    simp only [nngpJointGramMatrix_apply, star_trivial]
    by_cases hpq : q.1 = p.1
    · have hsym := congrFun (congrFun hM.isHermitian.eq p.2) q.2
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial] at hsym
      simp [hpq, hsym]
    · simp [hpq, show p.1 ≠ q.1 from fun h ↦ hpq h.symm]) fun v ↦ ?_
  have hsplit : star v ⬝ᵥ ((nngpJointGramMatrix σb σw M) *ᵥ v) = ∑ i : Fin k,
      star (fun r : Fin m ↦ v (i, r)) ⬝ᵥ
        ((Matrix.of fun r s : Fin m ↦ σb ^ 2 + σw ^ 2 * M r s) *ᵥ (fun s : Fin m ↦ v (i, s))) := by
    simp only [dotProduct, Matrix.mulVec, nngpJointGramMatrix_apply, Matrix.of_apply,
      Pi.star_apply, star_trivial]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun s _ ↦ by simp
    · intro i' _ hne; exact Finset.sum_eq_zero fun s _ ↦ by simp [hne.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact hsplit ▸ Finset.sum_nonneg fun i _ ↦ hsingle.dotProduct_mulVec_nonneg (fun r ↦ v (i, r))
/-- Pre-activation random vector in `EuclideanSpace ℝ (Fin k × Fin m)` for `k` neurons at
`m` inputs `X : Fin m → T` with hidden width `N + 1`, biases `b`, standardized weights `wStd`,
weight scale `σw`, and previous-layer post-activations `h`. -/
noncomputable def layerPreActEuclid {Ω T : Type*} {k m : ℕ} (σw : ℝ) (X : Fin m → T)
    (b : Fin k → Ω → ℝ) (wStd : Fin k → ℕ → Ω → ℝ) (h : ℕ → T → Ω → ℝ) (N : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k × Fin m) :=
  toLp 2 fun p : Fin k × Fin m ↦
    b p.1 ω + ∑ j : Fin (N + 1), (σw / Real.sqrt (N + 1 : ℝ)) * wStd p.1 j ω * h j (X p.2) ω
theorem layerPreActEuclid_def {Ω T : Type*} {k m : ℕ} (σw : ℝ) (X : Fin m → T)
    (b : Fin k → Ω → ℝ) (wStd : Fin k → ℕ → Ω → ℝ) (h : ℕ → T → Ω → ℝ) (N : ℕ) (ω : Ω) :
    layerPreActEuclid σw X b wStd h N ω = toLp 2 fun p : Fin k × Fin m ↦
      b p.1 ω + ∑ j : Fin (N + 1), (σw / Real.sqrt (N + 1 : ℝ)) * wStd p.1 j ω * h j (X p.2) ω :=
  rfl
@[simp, grind =] theorem layerPreActEuclid_apply {Ω T : Type*} {k m : ℕ} (σw : ℝ) (X : Fin m → T)
    (b : Fin k → Ω → ℝ) (wStd : Fin k → ℕ → Ω → ℝ) (h : ℕ → T → Ω → ℝ) (N : ℕ) (ω : Ω)
    (p : Fin k × Fin m) : layerPreActEuclid σw X b wStd h N ω p =
      b p.1 ω + ∑ j : Fin (N + 1), (σw / Real.sqrt (N + 1 : ℝ)) * wStd p.1 j ω * h j (X p.2) ω :=
  rfl
private lemma memLp_two_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hUV : U ⟂ᵢ[P] V) :
    MemLp (fun ω ↦ U ω * V ω) 2 P :=
  (memLp_two_iff_integrable_sq (hU.aestronglyMeasurable.mul hV.aestronglyMeasurable)).mpr
    (((hUV.comp (continuous_pow 2).measurable (continuous_pow 2).measurable).integrable_mul
      hU.integrable_sq hV.integrable_sq).congr (.of_forall fun ω ↦ (mul_pow (U ω) (V ω) 2).symm))
private lemma memLp_two_toLp_of_forall {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ p, MemLp (f p) 2 P) :
    MemLp (fun ω ↦ toLp 2 (fun p ↦ f p ω)) 2 P := by
  classical
  have heq : (fun ω ↦ toLp 2 (fun p ↦ f p ω)) =
      fun ω ↦ ∑ p : ι, f p ω • EuclideanSpace.single p (1 : ℝ) := by
    ext ω q; simp [EuclideanSpace.single, Pi.single_apply]
  exact heq ▸ memLp_finsetSum Finset.univ fun p _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single p (1 : ℝ))).comp_memLp' (hf p)
private lemma hasLaw_bias_euclid_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k m : ℕ} (σb : ℝ) {b : Fin k → Ω → ℝ}
    (hb_indep : iIndepFun b P)
    (hb_law : ∀ i, HasLaw (b i) (gaussianReal 0 (NNReal.mk (σb ^ 2) (sq_nonneg σb))) P) :
    HasLaw (fun ω ↦ toLp 2 (fun p : Fin k × Fin m ↦ b p.1 ω))
      (multivariateGaussian 0 (nngpJointGramMatrix σb 0 (fun _ _ ↦ 0))) P := by
  have hb_gauss : ∀ i : Fin k, HasGaussianLaw (b i) P := fun i ↦ (hb_law i).hasGaussianLaw
  have hb_vec_gauss : HasGaussianLaw (fun ω i ↦ b i ω) P := hb_indep.hasGaussianLaw hb_gauss
  let L : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k × Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k × Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun p : Fin k × Fin m ↦ ContinuousLinearMap.proj (R := ℝ) p.1)
  have hpsd : (nngpJointGramMatrix σb 0 (k := k) (m := m) (fun _ _ ↦ 0)).PosSemidef :=
    posSemidef_nngpJointGramMatrix σb 0
      ((show (Matrix.of fun _ _ : Fin m ↦ (0 : ℝ)) = 0 from by ext; simp) ▸ Matrix.PosSemidef.zero)
  refine hasLaw_multivariateGaussian_zero_of_hasGaussianLaw hpsd (hb_vec_gauss.map_fun L) ?_
    fun p q ↦ ?_
  · change ∫ ω, L (fun i ↦ b i ω) ∂P = 0
    rw [L.integral_comp_comm hb_vec_gauss.integrable]
    have hb0 : ∫ ω, (fun i : Fin k ↦ b i ω) ∂P = 0 := by
      ext i; rw [eval_integral (fun q : Fin k ↦ (hb_gauss q).integrable), (hb_law i).integral_eq,
        integral_id_gaussianReal, Pi.zero_apply]
    rw [hb0, map_zero]
  · simp only [nngpJointGramMatrix_apply, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    by_cases hpq : p.1 = q.1
    · rw [ite_eq_left hpq, hpq, covariance_self (hb_law q.1).aemeasurable,
        (hb_law q.1).variance_eq, variance_id_gaussianReal]; rfl
    · rw [ite_eq_right hpq]
      exact (hb_indep.indepFun hpq).covariance_eq_zero (hb_gauss p.1).memLp_two
        (hb_gauss q.1).memLp_two
private lemma tendstoInDistribution_add_indep_multivariateGaussian {ι Ω Ω' : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : Ω → EuclideanSpace ℝ ι} {S : ℕ → Ω → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hB : HasLaw B (multivariateGaussian 0 S₁) P) (hBS : ∀ N, B ⟂ᵢ[P] S N)
    (hS : TendstoInDistribution S atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) (multivariateGaussian 0 S₂))
    (hZ : HasLaw Z (multivariateGaussian 0 (S₁ + S₂)) P') :
    TendstoInDistribution (fun N ω ↦ B ω + S N ω) atTop Z (fun _ ↦ P) P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun N ↦ hB.aemeasurable.add (hS.forall_aemeasurable N)) hZ.aemeasurable fun t ↦ ?_
  have hchar (N : ℕ) : charFun (P.map (fun ω ↦ B ω + S N ω)) t =
      charFun (multivariateGaussian 0 S₁) t * charFun (P.map (S N)) t := by
    rw [congrFun ((hBS N).charFun_map_fun_add_eq_mul hB.aemeasurable
      (hS.forall_aemeasurable N)) t, Pi.mul_apply, hB.map_eq]
  simp_rw [hchar]
  have hconv := TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hS₁ hS₂
  rw [zero_add] at hconv; rw [hZ.map_eq, ← hconv, charFun_conv]
  have hSt := hS.tendsto_charFun t; rw [Measure.map_id] at hSt
  exact hSt.const_mul (charFun (multivariateGaussian 0 S₁) t)
private lemma summand_mean_and_covMatrix_eq {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k m : ℕ} (σw : ℝ) (X : Fin m → T)
    {wStd : Fin k → ℕ → Ω → ℝ} {h : ℕ → T → Ω → ℝ}
    (hw_h_indep : IndepFun (fun ω i ↦ wStd i 0 ω) (fun ω r ↦ h 0 (X r) ω) P)
    (hw_indep : iIndepFun (fun i ↦ wStd i 0) P)
    (hw_lp : ∀ i, MemLp (wStd i 0) 2 P) (hw_mean : ∀ i, ∫ ω, wStd i 0 ω ∂P = 0)
    (hw_var : ∀ i, Var[wStd i 0; P] = 1) (hh_lp : ∀ r, MemLp (h 0 (X r)) 2 P) :
    let Y₀ : Ω → EuclideanSpace ℝ (Fin k × Fin m) :=
      fun ω ↦ toLp 2 fun p : Fin k × Fin m ↦ σw * wStd p.1 0 ω * h 0 (X p.2) ω
    MemLp Y₀ 2 P ∧ ∫ ω, Y₀ ω ∂P = 0 ∧ TauCeti.covMatrix (P.map Y₀) =
      nngpJointGramMatrix 0 σw (fun r s ↦ ∫ ω, h 0 (X r) ω * h 0 (X s) ω ∂P) := by
  intro Y₀
  have hwh_coord (i : Fin k) (r : Fin m) : wStd i 0 ⟂ᵢ[P] h 0 (X r) :=
    hw_h_indep.comp (measurable_pi_apply i) (measurable_pi_apply r)
  have hcoord_lp (p : Fin k × Fin m) :
      MemLp (fun ω ↦ σw * wStd p.1 0 ω * h 0 (X p.2) ω) 2 P := by
    simpa only [mul_assoc] using
      (memLp_two_mul_of_indepFun (hw_lp p.1) (hh_lp p.2) (hwh_coord p.1 p.2)).const_mul σw
  have hY0_lp : MemLp Y₀ 2 P := memLp_two_toLp_of_forall hcoord_lp
  have hcoord_mean (p : Fin k × Fin m) : ∫ ω, σw * wStd p.1 0 ω * h 0 (X p.2) ω ∂P = 0 := by
    rw [show (fun ω ↦ σw * wStd p.1 0 ω * h 0 (X p.2) ω) =
        fun ω ↦ σw * (wStd p.1 0 ω * h 0 (X p.2) ω) from funext fun _ ↦ by ring,
      integral_const_mul, (hwh_coord p.1 p.2).integral_fun_mul_eq_mul_integral
        (hw_lp p.1).aestronglyMeasurable (hh_lp p.2).aestronglyMeasurable,
      hw_mean p.1, zero_mul, mul_zero]
  have hY0_mean : ∫ ω, Y₀ ω ∂P = 0 := by
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k × Fin m ↦ ℝ)).symm
    change ∫ ω, eLp (fun p : Fin k × Fin m ↦ σw * wStd p.1 0 ω * h 0 (X p.2) ω) ∂P = 0
    rw [ContinuousLinearEquiv.integral_comp_comm]
    ext p; simp only [eLp, PiLp.continuousLinearEquiv_symm_apply, ofLp_toLp]
    rw [eval_integral (fun q ↦ (hcoord_lp q).integrable one_le_two), hcoord_mean p]; rfl
  refine ⟨hY0_lp, hY0_mean, ?_⟩; ext p q
  rw [covMatrix_map_apply hY0_lp p q, covariance_eq_sub (hcoord_lp p) (hcoord_lp q)]
  change (∫ ω, (σw * wStd p.1 0 ω * h 0 (X p.2) ω) *
      (σw * wStd q.1 0 ω * h 0 (X q.2) ω) ∂P) -
    (∫ ω, σw * wStd p.1 0 ω * h 0 (X p.2) ω ∂P) *
      (∫ ω, σw * wStd q.1 0 ω * h 0 (X q.2) ω ∂P) = _
  rw [hcoord_mean p, hcoord_mean q, mul_zero, sub_zero]
  have hind_prod : (fun ω ↦ wStd p.1 0 ω * wStd q.1 0 ω) ⟂ᵢ[P]
      (fun ω ↦ h 0 (X p.2) ω * h 0 (X q.2) ω) :=
    hw_h_indep.comp ((measurable_pi_apply p.1).mul (measurable_pi_apply q.1))
      ((measurable_pi_apply p.2).mul (measurable_pi_apply q.2))
  have hint_prod : ∫ ω, (wStd p.1 0 ω * wStd q.1 0 ω) * (h 0 (X p.2) ω * h 0 (X q.2) ω) ∂P =
      (∫ ω, wStd p.1 0 ω * wStd q.1 0 ω ∂P) * ∫ ω, h 0 (X p.2) ω * h 0 (X q.2) ω ∂P :=
    hind_prod.integral_fun_mul_eq_mul_integral
      ((hw_lp p.1).aestronglyMeasurable.mul (hw_lp q.1).aestronglyMeasurable)
      ((hh_lp p.2).aestronglyMeasurable.mul (hh_lp q.2).aestronglyMeasurable)
  rw [show (fun ω ↦ (σw * wStd p.1 0 ω * h 0 (X p.2) ω) *
        (σw * wStd q.1 0 ω * h 0 (X q.2) ω)) = fun ω ↦ σw ^ 2 * ((wStd p.1 0 ω *
        wStd q.1 0 ω) * (h 0 (X p.2) ω * h 0 (X q.2) ω)) from funext fun _ ↦ by ring,
    integral_const_mul, hint_prod]
  by_cases hpq : p.1 = q.1
  · have hw_sq : ∫ ω, wStd p.1 0 ω * wStd q.1 0 ω ∂P = 1 := by
      rw [hpq]; have hvar := variance_eq_sub (hw_lp q.1)
      rw [hw_var q.1, hw_mean q.1] at hvar; simp only [Pi.pow_apply, sq] at hvar; linarith
    rw [hw_sq, one_mul]; simp [nngpJointGramMatrix, hpq]
  · have hw_cross : ∫ ω, wStd p.1 0 ω * wStd q.1 0 ω ∂P = 0 := by
      rw [(hw_indep.indepFun hpq).integral_fun_mul_eq_mul_integral
        (hw_lp p.1).aestronglyMeasurable (hw_lp q.1).aestronglyMeasurable, hw_mean p.1, zero_mul]
    simp [nngpJointGramMatrix, hpq, hw_cross]
/-- **Inductive layer-step multivariate central limit theorem**: given square-integrable
previous-layer post-activations `h` at finite input locations `X : Fin m → T`, zero-mean
unit-variance standardized weights `wStd : Fin k → ℕ → Ω → ℝ` with i.i.d. summand tuples
`j ↦ (wStd · j, h j (X ·))`, `wStd · 0` independent of `h 0 (X ·)` and mutually independent
across `i : Fin k`, and i.i.d. Gaussian biases `b : Fin k → Ω → ℝ` with law
`gaussianReal 0 (NNReal.mk (σb ^ 2) (sq_nonneg σb))` independent of `(wStd, h)`, the
`(k × m)`-dimensional pre-activation vector `layerPreActEuclid σw X b wStd h N` converges in
distribution as `N → ∞` to `multivariateGaussian 0` with covariance
`nngpJointGramMatrix σb σw (fun r s ↦ ∫ ω, h 0 (X r) ω * h 0 (X s) ω ∂P)`. -/
theorem tendstoInDistribution_layerPreActEuclid {Ω Ω' T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {k m : ℕ} (σb σw : ℝ) (X : Fin m → T)
    {b : Fin k → Ω → ℝ} {wStd : Fin k → ℕ → Ω → ℝ} {h : ℕ → T → Ω → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin k × Fin m)}
    (hb_indep : iIndepFun b P)
    (hb_law : ∀ i, HasLaw (b i) (gaussianReal 0 (NNReal.mk (σb ^ 2) (sq_nonneg σb))) P)
    (hb_wh_indep : IndepFun (fun ω i ↦ b i ω)
      (fun ω ↦ (fun i j ↦ wStd i j ω, fun j x ↦ h j x ω)) P)
    (hsum_indep : iIndepFun (fun j ω ↦ (fun i ↦ wStd i j ω, fun r ↦ h j (X r) ω)) P)
    (hsum_ident : ∀ j, IdentDistrib (fun ω ↦ (fun i ↦ wStd i j ω, fun r ↦ h j (X r) ω))
      (fun ω ↦ (fun i ↦ wStd i 0 ω, fun r ↦ h 0 (X r) ω)) P P)
    (hw_h_indep : IndepFun (fun ω i ↦ wStd i 0 ω) (fun ω r ↦ h 0 (X r) ω) P)
    (hw_indep : iIndepFun (fun i ↦ wStd i 0) P) (hw_lp : ∀ i, MemLp (wStd i 0) 2 P)
    (hw_mean : ∀ i, ∫ ω, wStd i 0 ω ∂P = 0) (hw_var : ∀ i, Var[wStd i 0; P] = 1)
    (hh_lp : ∀ r, MemLp (h 0 (X r)) 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0
      (nngpJointGramMatrix σb σw (fun r s ↦ ∫ ω, h 0 (X r) ω * h 0 (X s) ω ∂P))) P') :
    TendstoInDistribution (layerPreActEuclid σw X b wStd h) atTop Z (fun _ ↦ P) P' := by
  let M : Fin m → Fin m → ℝ := fun r s ↦ ∫ ω, h 0 (X r) ω * h 0 (X s) ω ∂P
  have hM_psd : (Matrix.of M).PosSemidef := by
    have hsub := ((isCovarianceKernel_secondMoment P (Y := fun r : Fin m ↦ h 0 (X r)) hh_lp)
      Finset.univ).submatrix (fun r : Fin m ↦ ⟨r, Finset.mem_univ r⟩)
    have heq : ((Matrix.of fun i j : ↥(Finset.univ : Finset (Fin m)) ↦ M i.1 j.1).submatrix
        (fun r : Fin m ↦ ⟨r, Finset.mem_univ r⟩)
        (fun r : Fin m ↦ ⟨r, Finset.mem_univ r⟩)) = Matrix.of M := by ext; rfl
    rwa [heq] at hsub
  let Φ : ((Fin k → ℝ) × (Fin m → ℝ)) → EuclideanSpace ℝ (Fin k × Fin m) :=
    fun uv ↦ toLp 2 fun p : Fin k × Fin m ↦ σw * uv.1 p.1 * uv.2 p.2
  have hΦ_meas : Measurable Φ :=
    (by fun_prop : Measurable (toLp 2 : _ → EuclideanSpace ℝ (Fin k × Fin m))).comp
      (measurable_pi_iff.mpr fun p ↦ (measurable_const.mul ((measurable_pi_apply p.1).comp
        measurable_fst)).mul ((measurable_pi_apply p.2).comp measurable_snd))
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin k × Fin m) :=
    fun j ω ↦ Φ (fun i ↦ wStd i j ω, fun r ↦ h j (X r) ω)
  obtain ⟨hY0_lp, hY0_mean, hcov_Y0⟩ :=
    summand_mean_and_covMatrix_eq σw X hw_h_indep hw_indep hw_lp hw_mean hw_var hh_lp
  have hclt_shift := (tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (hsum_indep.comp (fun _ ↦ Φ) (fun _ ↦ hΦ_meas))
    (fun j ↦ (hsum_ident j).comp hΦ_meas) hY0_lp
    (HasLaw.id (μ := multivariateGaussian 0 (TauCeti.covMatrix (P.map (Y 0)))))).comp_tendsto
    (tendsto_add_atTop_nat 1)
  rw [hcov_Y0] at hclt_shift
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin k × Fin m) := fun N ω ↦ toLp 2 fun p : Fin k × Fin m ↦
    ∑ j : Fin (N + 1), (σw / Real.sqrt (N + 1 : ℝ)) * wStd p.1 j ω * h j (X p.2) ω
  have hS_eq (N : ℕ) (ω : Ω) : (√((N + 1 : ℕ) : ℝ))⁻¹ •
      (∑ j ∈ Finset.range (N + 1), Y j ω - ((N + 1 : ℕ) : ℝ) • ∫ ω', Y 0 ω' ∂P) = S N ω := by
    ext p; rw [hY0_mean, smul_zero, sub_zero]; simp only [S, Y, Φ, PiLp.smul_apply, smul_eq_mul]
    have hsum_apply : (∑ j ∈ Finset.range (N + 1),
        toLp 2 (fun q : Fin k × Fin m ↦ σw * wStd q.1 j ω * h j (X q.2) ω)) p =
        ∑ j ∈ Finset.range (N + 1), σw * wStd p.1 j ω * h j (X p.2) ω := by
      change (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k × Fin m ↦ ℝ)
        (∑ j ∈ Finset.range (N + 1), _)) p = _
      rw [map_sum, Finset.sum_apply]; rfl
    rw [hsum_apply, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Nat.cast_add, Nat.cast_one]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
  have hS_meas (N : ℕ) : AEMeasurable (S N) P :=
    (hclt_shift.forall_aemeasurable N).congr (.of_forall (hS_eq N))
  let B : Ω → EuclideanSpace ℝ (Fin k × Fin m) :=
    fun ω ↦ toLp 2 (fun p : Fin k × Fin m ↦ b p.1 ω)
  let SB : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ := nngpJointGramMatrix σb 0 (fun _ _ ↦ 0)
  have hSB : SB.PosSemidef := posSemidef_nngpJointGramMatrix σb 0
    ((show (Matrix.of fun _ _ : Fin m ↦ (0 : ℝ)) = 0 from by ext; simp) ▸ Matrix.PosSemidef.zero)
  have hB_law := hasLaw_bias_euclid_multivariateGaussian (m := m) σb hb_indep hb_law
  have hBS_indep (N : ℕ) : B ⟂ᵢ[P] S N := by
    have hbLift : Measurable (fun u : Fin k → ℝ ↦ toLp 2 (fun p : Fin k × Fin m ↦ u p.1)) :=
      (by fun_prop : Measurable (toLp 2 : _ → EuclideanSpace ℝ (Fin k × Fin m))).comp
        (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply p.1)
    have hwhLift : Measurable (fun wu : (Fin k → ℕ → ℝ) × (ℕ → T → ℝ) ↦
        toLp 2 fun p : Fin k × Fin m ↦ ∑ j : Fin (N + 1),
          (σw / Real.sqrt (N + 1 : ℝ)) * wu.1 p.1 j * wu.2 j (X p.2)) := by
      refine (by fun_prop : Measurable (toLp 2 : _ → EuclideanSpace ℝ (Fin k × Fin m))).comp
        (measurable_pi_iff.mpr fun p ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      have h1 : Measurable (fun wu : (Fin k → ℕ → ℝ) × (ℕ → T → ℝ) ↦ wu.1 p.1 (j : ℕ)) :=
        (measurable_pi_apply (j : ℕ)).comp ((measurable_pi_apply p.1).comp measurable_fst)
      have h2 : Measurable (fun wu : (Fin k → ℕ → ℝ) × (ℕ → T → ℝ) ↦ wu.2 (j : ℕ) (X p.2)) :=
        (measurable_pi_apply (X p.2)).comp ((measurable_pi_apply (j : ℕ)).comp measurable_snd)
      exact (measurable_const.mul h1).mul h2
    exact hb_wh_indep.comp hbLift hwhLift
  have hS_sum : SB + nngpJointGramMatrix 0 σw M = nngpJointGramMatrix σb σw M := by
    ext p q; by_cases hpq : p.1 = q.1 <;> simp [SB, nngpJointGramMatrix, hpq]
  have hadd := tendstoInDistribution_add_indep_multivariateGaussian hSB
    (posSemidef_nngpJointGramMatrix 0 σw hM_psd) hB_law hBS_indep
    (hclt_shift.congr' hS_meas (.of_forall fun N ↦ .of_forall (hS_eq N)) .rfl)
    (hS_sum.symm ▸ hZ)
  exact hadd.congr' (fun N ↦ (hB_law.aemeasurable.add (hS_meas N)).congr
    (.of_forall fun ω ↦ by ext p; rfl))
    (.of_forall fun N ↦ .of_forall fun ω ↦ by ext p; rfl) .rfl

/-- **Finite-to-infinite first-layer bridge (`Fin (N + 1)` vs `ℕ`)**: at width `M₁ = N + 1`,
evaluating `layerPreActEuclid` on the infinite sequence of first-layer neurons
`fun j x ω ↦ ϕ (b₁ j ω + ∑ r : Fin d, W₁ j r ω * x r)` agrees samplewise with summing over the
finite-width `firstLayerPostAct` neurons on `Fin (N + 1)`. -/
theorem layerPreActEuclid_firstLayerPostAct {Ω : Type*} {d k m : ℕ} (σw : ℝ) (ϕ : ℝ → ℝ)
    (X : Fin m → (Fin d → ℝ)) (b₂ : Fin k → Ω → ℝ) (wStd₂ : Fin k → ℕ → Ω → ℝ)
    (b₁ : ℕ → Ω → ℝ) (W₁ : ℕ → Fin d → Ω → ℝ) (N : ℕ) (ω : Ω) :
    layerPreActEuclid σw X b₂ wStd₂
        (fun j x ω ↦ ϕ (b₁ j ω + ∑ r : Fin d, W₁ j r ω * x r)) N ω =
      toLp 2 fun p : Fin k × Fin m ↦
        b₂ p.1 ω + ∑ j : Fin (N + 1), (σw / Real.sqrt (N + 1 : ℝ)) * wStd₂ p.1 j ω *
          firstLayerPostAct ϕ (fun q : Fin (N + 1) ↦ b₁ q.1)
            (fun q : Fin (N + 1) ↦ W₁ q.1) j (X p.2) ω := rfl

/-- **Second-layer multivariate central limit theorem from first-layer post-activations**:
directly instantiates `tendstoInDistribution_layerPreActEuclid` on an infinite width sequence of
i.i.d. first-layer neurons `fun j x ω ↦ ϕ (b₁ j ω + ∑ r : Fin d, W₁ j r ω * x r)` under
square-integrable zero-mean first-layer weights `W₁` (without requiring `W₁` to be Gaussian). -/
theorem tendstoInDistribution_secondLayerPreAct_of_firstLayerPostAct
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d k m : ℕ} (σb σw : ℝ) {ϕ : ℝ → ℝ}
    (hϕ_meas : Measurable ϕ) (hϕ_growth : ∃ C ≥ 0, ∀ u, |ϕ u| ≤ C * (1 + |u|))
    (X : Fin m → (Fin d → ℝ))
    {b₂ : Fin k → Ω → ℝ} {wStd₂ : Fin k → ℕ → Ω → ℝ}
    {b₁ : ℕ → Ω → ℝ} {W₁ : ℕ → Fin d → Ω → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin k × Fin m)}
    (hb2_indep : iIndepFun b₂ P)
    (hb2_law : ∀ i, HasLaw (b₂ i) (gaussianReal 0 (NNReal.mk (σb ^ 2) (sq_nonneg σb))) P)
    (hb2_bw_indep : IndepFun (fun ω i ↦ b₂ i ω)
      (fun ω ↦ (fun i j ↦ wStd₂ i j ω, fun j ↦ (b₁ j ω, fun r ↦ W₁ j r ω))) P)
    (hstep_indep : iIndepFun (fun j ω ↦ (fun i ↦ wStd₂ i j ω, b₁ j ω, fun r ↦ W₁ j r ω)) P)
    (hstep_ident : ∀ j, IdentDistrib
      (fun ω ↦ (fun i ↦ wStd₂ i j ω, b₁ j ω, fun r ↦ W₁ j r ω))
      (fun ω ↦ (fun i ↦ wStd₂ i 0 ω, b₁ 0 ω, fun r ↦ W₁ 0 r ω)) P P)
    (hw_bw_indep : IndepFun (fun ω i ↦ wStd₂ i 0 ω) (fun ω ↦ (b₁ 0 ω, fun r ↦ W₁ 0 r ω)) P)
    (hw_indep : iIndepFun (fun i ↦ wStd₂ i 0) P)
    (hw_lp : ∀ i, MemLp (wStd₂ i 0) 2 P) (hw_mean : ∀ i, ∫ ω, wStd₂ i 0 ω ∂P = 0)
    (hw_var : ∀ i, Var[wStd₂ i 0; P] = 1)
    (hb1_lp : MemLp (b₁ 0) 2 P) (hW1_lp : ∀ r, MemLp (W₁ 0 r) 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (nngpJointGramMatrix σb σw (fun r s ↦
      ∫ ω, ϕ (b₁ 0 ω + ∑ q : Fin d, W₁ 0 q ω * X r q) *
        ϕ (b₁ 0 ω + ∑ q : Fin d, W₁ 0 q ω * X s q) ∂P))) P') :
    TendstoInDistribution
      (layerPreActEuclid σw X b₂ wStd₂
        (fun j x ω ↦ ϕ (b₁ j ω + ∑ r : Fin d, W₁ j r ω * x r)))
      atTop Z (fun _ ↦ P) P' := by
  let evalNeuron : (ℝ × (Fin d → ℝ)) → (Fin m → ℝ) :=
    fun bw r ↦ ϕ (bw.1 + ∑ q : Fin d, bw.2 q * X r q)
  have heval_meas : Measurable evalNeuron := measurable_pi_iff.mpr fun r ↦
    hϕ_meas.comp (by fun_prop)
  let lift1 : ((Fin k → ℕ → ℝ) × (ℕ → ℝ × (Fin d → ℝ))) →
      ((Fin k → ℕ → ℝ) × (ℕ → (Fin d → ℝ) → ℝ)) :=
    fun p ↦ (p.1, fun j x ↦ ϕ ((p.2 j).1 + ∑ q : Fin d, (p.2 j).2 q * x q))
  have hlift1_meas : Measurable lift1 := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun x ↦ hϕ_meas.comp (by fun_prop))
  let lift2 : ((Fin k → ℝ) × ℝ × (Fin d → ℝ)) → ((Fin k → ℝ) × (Fin m → ℝ)) :=
    fun u ↦ (u.1, evalNeuron u.2)
  have hlift2_meas : Measurable lift2 := measurable_fst.prodMk (heval_meas.comp measurable_snd)
  have hh_lp (r : Fin m) :
      MemLp (fun ω ↦ ϕ (b₁ 0 ω + ∑ q : Fin d, W₁ 0 q ω * X r q)) 2 P :=
    memLp_two_comp_of_linear_growth_of_memLp
      (hb1_lp.add (memLp_finsetSum Finset.univ fun q _ ↦ (hW1_lp q).mul_const (X r q)))
      hϕ_meas hϕ_growth
  exact tendstoInDistribution_layerPreActEuclid σb σw X hb2_indep hb2_law
    (hb2_bw_indep.comp measurable_id hlift1_meas)
    (hstep_indep.comp (fun _ ↦ lift2) (fun _ ↦ hlift2_meas))
    (fun j ↦ (hstep_ident j).comp hlift2_meas)
    (hw_bw_indep.comp measurable_id heval_meas)
    hw_indep hw_lp hw_mean hw_var hh_lp hZ

/-- **Second-layer NNGP Gaussian-process limit under Gaussian first-layer weights**: when `0 < d`
and the first-layer parameters `(b₁ 0, W₁ 0)` are independent Gaussian (`b₁ 0 ~ N(0, σb ^ 2)` and
`W₁ 0 r ~ N(0, σw ^ 2 / d)`), `tendstoInDistribution_secondLayerPreAct_of_firstLayerPostAct`
specializes to the recursive NNGP kernel `nngpLayerKernel σb σw ϕ 2`. -/
theorem tendstoInDistribution_secondLayerPreAct_nngpLayerKernel
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d k m : ℕ} (hd : 0 < d) (σb σw : ℝ) {ϕ : ℝ → ℝ}
    (hϕ_meas : Measurable ϕ) (hϕ_growth : ∃ C ≥ 0, ∀ u, |ϕ u| ≤ C * (1 + |u|))
    (X : Fin m → (Fin d → ℝ))
    {b₂ : Fin k → Ω → ℝ} {wStd₂ : Fin k → ℕ → Ω → ℝ}
    {b₁ : ℕ → Ω → ℝ} {W₁ : ℕ → Fin d → Ω → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin k × Fin m)}
    (hb2_indep : iIndepFun b₂ P)
    (hb2_law : ∀ i, HasLaw (b₂ i) (gaussianReal 0 (NNReal.mk (σb ^ 2) (sq_nonneg σb))) P)
    (hb2_bw_indep : IndepFun (fun ω i ↦ b₂ i ω)
      (fun ω ↦ (fun i j ↦ wStd₂ i j ω, fun j ↦ (b₁ j ω, fun r ↦ W₁ j r ω))) P)
    (hstep_indep : iIndepFun (fun j ω ↦ (fun i ↦ wStd₂ i j ω, b₁ j ω, fun r ↦ W₁ j r ω)) P)
    (hstep_ident : ∀ j, IdentDistrib
      (fun ω ↦ (fun i ↦ wStd₂ i j ω, b₁ j ω, fun r ↦ W₁ j r ω))
      (fun ω ↦ (fun i ↦ wStd₂ i 0 ω, b₁ 0 ω, fun r ↦ W₁ 0 r ω)) P P)
    (hw_bw_indep : IndepFun (fun ω i ↦ wStd₂ i 0 ω) (fun ω ↦ (b₁ 0 ω, fun r ↦ W₁ 0 r ω)) P)
    (hw_indep : iIndepFun (fun i ↦ wStd₂ i 0) P)
    (hw_lp : ∀ i, MemLp (wStd₂ i 0) 2 P) (hw_mean : ∀ i, ∫ ω, wStd₂ i 0 ω ∂P = 0)
    (hw_var : ∀ i, Var[wStd₂ i 0; P] = 1)
    (hb1_law : HasLaw (b₁ 0) (gaussianReal 0 (NNReal.mk (σb ^ 2) (sq_nonneg σb))) P)
    (hW1_law : ∀ r, HasLaw (W₁ 0 r)
      (gaussianReal 0
        (NNReal.mk (σw ^ 2 / (d : ℝ)) (div_nonneg (sq_nonneg σw) (Nat.cast_nonneg d))))
      P)
    (hb1_W1_indep : IndepFun (b₁ 0) (fun ω r ↦ W₁ 0 r ω) P)
    (hW1_indep : iIndepFun (W₁ 0) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (Matrix.of fun p q : Fin k × Fin m ↦
      if p.1 = q.1 then nngpLayerKernel σb σw ϕ 2 (X p.2) (X q.2) else 0)) P') :
    TendstoInDistribution
      (layerPreActEuclid σw X b₂ wStd₂
        (fun j x ω ↦ ϕ (b₁ j ω + ∑ r : Fin d, W₁ j r ω * x r)))
      atTop Z (fun _ ↦ P) P' := by
  let z1 : (Fin d → ℝ) → Ω → ℝ := fun x ω ↦ b₁ 0 ω + ∑ r : Fin d, W₁ 0 r ω * x r
  have hz1_gp : IsGaussianProcess z1 P := by
    have hpair : HasGaussianLaw (fun ω ↦ (b₁ 0 ω, fun r ↦ W₁ 0 r ω)) P :=
      _root_.ProbabilityTheory.IndepFun.hasGaussianLaw hb1_law.hasGaussianLaw
        (hW1_indep.hasGaussianLaw fun r ↦ (hW1_law r).hasGaussianLaw) hb1_W1_indep
    refine ⟨fun I ↦ ?_⟩
    let L : (ℝ × (Fin d → ℝ)) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun x : I ↦
      ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ) +
        ∑ r : Fin d, x.1 r • (ContinuousLinearMap.proj (R := ℝ) r).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))
    exact (show L ∘ (fun ω ↦ (b₁ 0 ω, fun r ↦ W₁ 0 r ω)) = fun ω (x : I) ↦ z1 x.1 ω from
      by ext ω x; simp [L, z1, mul_comm]) ▸ hpair.map_fun L
  have hb1_lp : MemLp (b₁ 0) 2 P := hb1_law.hasGaussianLaw.memLp_two
  have hW1_lp (r : Fin d) : MemLp (W₁ 0 r) 2 P := (hW1_law r).hasGaussianLaw.memLp_two
  have hmc (x x' : Fin d → ℝ) := mean_and_covariance_firstLayerPreAct_eq_nngpBaseKernel
    (σb := σb) (σw := σw) (b₁ := fun _ : Fin 1 ↦ b₁ 0) (W₁ := fun _ : Fin 1 ↦ W₁ 0) (i := 0)
    hd hb1_lp hW1_lp (by rw [hb1_law.integral_eq, integral_id_gaussianReal])
    (by rw [hb1_law.variance_eq, variance_id_gaussianReal]; simp)
    (fun r ↦ by rw [(hW1_law r).integral_eq, integral_id_gaussianReal])
    (fun r ↦ by rw [(hW1_law r).variance_eq, variance_id_gaussianReal]; simp)
    (fun r ↦ hb1_W1_indep.comp measurable_id (measurable_pi_apply r))
    (fun _ _ hj ↦ hW1_indep.indepFun hj) x x'
  have hgram_eq :
      nngpJointGramMatrix σb σw (k := k) (fun r s ↦
        ∫ ω, ϕ (b₁ 0 ω + ∑ q : Fin d, W₁ 0 q ω * X r q) *
          ϕ (b₁ 0 ω + ∑ q : Fin d, W₁ 0 q ω * X s q) ∂P) =
        Matrix.of fun p q : Fin k × Fin m ↦
          if p.1 = q.1 then nngpLayerKernel σb σw ϕ 2 (X p.2) (X q.2) else 0 := by
    ext p q; by_cases hpq : p.1 = q.1
    · rw [nngpJointGramMatrix_apply, ite_eq_left hpq, Matrix.of_apply, ite_eq_left hpq,
        nngpLayerKernel_add_two, nngpLayerKernel_one,
        nngpKernelStep_eq_integral_of_isGaussianProcess σb σw hz1_gp
          (fun x ↦ (hmc x x).1) (fun x x' ↦ (hmc x x').2) hϕ_meas (X p.2) (X q.2)]
    · simp [nngpJointGramMatrix, hpq]
  exact tendstoInDistribution_secondLayerPreAct_of_firstLayerPostAct σb σw hϕ_meas hϕ_growth X
    hb2_indep hb2_law hb2_bw_indep hstep_indep hstep_ident hw_bw_indep hw_indep hw_lp hw_mean
    hw_var hb1_lp hW1_lp (hgram_eq.symm ▸ hZ)

/-- **Asymptotic mutual independence and Gaussianity of neuron sub-vectors**: for any random vector
`Z : Ω' → EuclideanSpace ℝ (Fin k × Fin m)` with law
`multivariateGaussian 0 (nngpJointGramMatrix σb σw M)` (`(Matrix.of M).PosSemidef`), the `k`
neuron sub-vectors `i ↦ (fun ω' r ↦ Z ω' (i, r))` are mutually independent (`iIndepFun`), and each
sub-vector `ω' ↦ toLp 2 (fun r ↦ Z ω' (i, r))` has the zero-mean multivariate Gaussian law
`multivariateGaussian 0 (Matrix.of fun r s ↦ σb ^ 2 + σw ^ 2 * M r s)`. -/
theorem iIndepFun_and_hasLaw_neuron_multivariateGaussian {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {k m : ℕ} (σb σw : ℝ) {M : Fin m → Fin m → ℝ}
    (hM : (Matrix.of M).PosSemidef)
    {Z : Ω' → EuclideanSpace ℝ (Fin k × Fin m)}
    (hZ : HasLaw Z (multivariateGaussian 0 (nngpJointGramMatrix σb σw M)) P') :
    iIndepFun (fun (i : Fin k) ω' (r : Fin m) ↦ Z ω' (i, r)) P' ∧
      ∀ i : Fin k, HasLaw (fun ω' ↦ toLp 2 (fun r : Fin m ↦ Z ω' (i, r)))
        (multivariateGaussian 0 (Matrix.of fun r s : Fin m ↦ σb ^ 2 + σw ^ 2 * M r s)) P' := by
  have : IsProbabilityMeasure P' := hZ.isProbabilityMeasure
  have hpsd := posSemidef_nngpJointGramMatrix σb σw (k := k) hM
  let L_uncurry : EuclideanSpace ℝ (Fin k × Fin m) →L[ℝ] (Fin k → Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin k ↦
      ContinuousLinearMap.pi fun r : Fin m ↦ EuclideanSpace.proj (𝕜 := ℝ) (i, r)
  have hZ_gauss : HasGaussianLaw Z P' := hZ.hasGaussianLaw
  have hindep : iIndepFun (fun (i : Fin k) ω' (r : Fin m) ↦ Z ω' (i, r)) P' := by
    refine (hZ_gauss.map_fun L_uncurry).iIndepFun_of_covariance_eval fun i j hij r s ↦ ?_
    have hcov := hZ.covariance_fun_comp
      (f := fun z : EuclideanSpace ℝ (Fin k × Fin m) ↦ z (i, r))
      (g := fun z : EuclideanSpace ℝ (Fin k × Fin m) ↦ z (j, s)) (by fun_prop) (by fun_prop)
    change cov[fun ω ↦ Z ω (i, r), fun ω ↦ Z ω (j, s); P'] = 0
    rw [hcov, covariance_eval_multivariateGaussian hpsd,
      nngpJointGramMatrix_offDiag_block σb σw M hij r s]
  refine ⟨hindep, fun i ↦ ?_⟩
  let Li : EuclideanSpace ℝ (Fin k × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun r : Fin m ↦ EuclideanSpace.proj (𝕜 := ℝ) (i, r))
  refine hasLaw_multivariateGaussian_zero_of_hasGaussianLaw (posSemidef_const_add_smul σb σw hM)
    (hZ_gauss.map_fun Li) ?_ fun r s ↦ ?_
  · change ∫ ω', Li (Z ω') ∂P' = 0
    rw [Li.integral_comp_comm hZ_gauss.integrable, hZ.integral_eq,
      integral_id_multivariateGaussian, map_zero]
  · change cov[fun ω ↦ Z ω (i, r), fun ω ↦ Z ω (i, s); P'] =
      (Matrix.of fun r s : Fin m ↦ σb ^ 2 + σw ^ 2 * M r s) r s
    rw [hZ.covariance_fun_comp (f := fun z : EuclideanSpace ℝ (Fin k × Fin m) ↦ z (i, r))
      (g := fun z : EuclideanSpace ℝ (Fin k × Fin m) ↦ z (i, s)) (by fun_prop) (by fun_prop),
      covariance_eval_multivariateGaussian hpsd, nngpJointGramMatrix_diag_block, Matrix.of_apply]

/-- **Inductive NNGP depth-(l + 1) central limit specialization**: when `1 ≤ l`, `ϕ` is measurable
with at most linear growth, and `zPrev 0` is a zero-mean Gaussian process with covariance
`nngpLayerKernel σb σw ϕ l`, the finite-width pre-activations
`layerPreActEuclid σw X b wStd (fun j x ω ↦ ϕ (zPrev j x ω)) N` converge in distribution as
`N → ∞` to the zero-mean multivariate Gaussian law with block-diagonal covariance entries
`nngpLayerKernel σb σw ϕ (l + 1) (X r) (X s)` on neuron blocks `i = i'` and `0` for `i ≠ i'`. -/
theorem tendstoInDistribution_layerPreActEuclid_nngpLayerKernel
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d k m l : ℕ} (hl : 1 ≤ l) (σb σw : ℝ) {ϕ : ℝ → ℝ}
    (hϕ_meas : Measurable ϕ) (hϕ_growth : ∃ C ≥ 0, ∀ u, |ϕ u| ≤ C * (1 + |u|))
    (X : Fin m → (Fin d → ℝ))
    {b : Fin k → Ω → ℝ} {wStd : Fin k → ℕ → Ω → ℝ} {zPrev : ℕ → (Fin d → ℝ) → Ω → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin k × Fin m)}
    (hb_indep : iIndepFun b P)
    (hb_law : ∀ i, HasLaw (b i) (gaussianReal 0 (NNReal.mk (σb ^ 2) (sq_nonneg σb))) P)
    (hb_wz_indep : IndepFun (fun ω i ↦ b i ω)
      (fun ω ↦ (fun i j ↦ wStd i j ω, fun j x ↦ zPrev j x ω)) P)
    (hsum_indep : iIndepFun (fun j ω ↦ (fun i ↦ wStd i j ω, fun r ↦ zPrev j (X r) ω)) P)
    (hsum_ident : ∀ j, IdentDistrib (fun ω ↦ (fun i ↦ wStd i j ω, fun r ↦ zPrev j (X r) ω))
      (fun ω ↦ (fun i ↦ wStd i 0 ω, fun r ↦ zPrev 0 (X r) ω)) P P)
    (hw_z_indep : IndepFun (fun ω i ↦ wStd i 0 ω) (fun ω r ↦ zPrev 0 (X r) ω) P)
    (hw_indep : iIndepFun (fun i ↦ wStd i 0) P)
    (hw_lp : ∀ i, MemLp (wStd i 0) 2 P) (hw_mean : ∀ i, ∫ ω, wStd i 0 ω ∂P = 0)
    (hw_var : ∀ i, Var[wStd i 0; P] = 1)
    (hz0_gp : IsGaussianProcess (zPrev 0) P) (hz0_mean : ∀ x, ∫ ω, zPrev 0 x ω ∂P = 0)
    (hz0_cov : ∀ x x', cov[zPrev 0 x, zPrev 0 x'; P] = nngpLayerKernel σb σw ϕ l x x')
    (hZ : HasLaw Z (multivariateGaussian 0
      (Matrix.of fun p q : Fin k × Fin m ↦
        if p.1 = q.1 then nngpLayerKernel σb σw ϕ (l + 1) (X p.2) (X q.2) else 0)) P') :
    TendstoInDistribution
      (layerPreActEuclid σw X b wStd (fun j x ω ↦ ϕ (zPrev j x ω))) atTop Z (fun _ ↦ P) P' := by
  let h : ℕ → (Fin d → ℝ) → Ω → ℝ := fun j x ω ↦ ϕ (zPrev j x ω)
  have hact_meas : Measurable (NeuralNetwork.multidimAct ϕ (d := m)) :=
    measurable_pi_iff.mpr fun r ↦ hϕ_meas.comp (measurable_pi_apply r)
  have hprod_act_meas : Measurable (fun uv : (Fin k → ℝ) × (Fin m → ℝ) ↦
      (uv.1, NeuralNetwork.multidimAct ϕ uv.2)) :=
    measurable_fst.prodMk (hact_meas.comp measurable_snd)
  have hm2 : Measurable (fun z : ℕ → (Fin d → ℝ) → ℝ ↦ fun j x ↦ ϕ (z j x)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun x ↦
      hϕ_meas.comp ((measurable_pi_apply x).comp (measurable_pi_apply j))
  have hh_lp (r : Fin m) : MemLp (h 0 (X r)) 2 P :=
    memLp_two_comp_of_linear_growth (hz0_gp.hasGaussianLaw_eval (X r)) hϕ_meas hϕ_growth
  have hgram_eq :
      nngpJointGramMatrix σb σw (k := k) (fun r s ↦ ∫ ω, h 0 (X r) ω * h 0 (X s) ω ∂P) =
        Matrix.of fun p q : Fin k × Fin m ↦
          if p.1 = q.1 then nngpLayerKernel σb σw ϕ (l + 1) (X p.2) (X q.2) else 0 := by
    ext p q; by_cases hpq : p.1 = q.1
    · rw [nngpJointGramMatrix_apply, ite_eq_left hpq, Matrix.of_apply, ite_eq_left hpq,
        nngpLayerKernel_succ_of_one_le σb σw ϕ hl,
        nngpKernelStep_eq_integral_of_isGaussianProcess σb σw hz0_gp hz0_mean hz0_cov hϕ_meas
          (X p.2) (X q.2)]
    · simp [nngpJointGramMatrix, hpq]
  exact tendstoInDistribution_layerPreActEuclid σb σw X hb_indep hb_law
    (hb_wz_indep.comp measurable_id (measurable_fst.prodMk (hm2.comp measurable_snd)))
    (hsum_indep.comp (fun _ ↦ _) (fun _ ↦ hprod_act_meas))
    (fun j ↦ (hsum_ident j).comp hprod_act_meas) (hw_z_indep.comp measurable_id hact_meas)
    hw_indep hw_lp hw_mean hw_var hh_lp (hgram_eq.symm ▸ hZ)

/-- Non-degenerate multi-input, multi-neuron realization witnessing joint satisfiability of all
hypotheses of `tendstoInDistribution_layerPreActEuclid_nngpLayerKernel` on `Fin 2 → ℝ` (`d = 2`,
`k = 2`, `m = 2`, `l = 1`, `σb = 1`, `σw = 1`, `ϕ = Real.tanh`). -/
theorem exists_nngp_inductive_step_realization :
    let X : Fin 2 → (Fin 2 → ℝ) := Fin.cases (fun _ ↦ 0) (fun _ _ ↦ 1)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (b : Fin 2 → Ω → ℝ) (wStd : Fin 2 → ℕ → Ω → ℝ) (zPrev : ℕ → (Fin 2 → ℝ) → Ω → ℝ),
      iIndepFun b P ∧
      (∀ i, HasLaw (b i) (gaussianReal 0 (NNReal.mk (1 ^ 2) (sq_nonneg 1))) P) ∧
      IndepFun (fun ω i ↦ b i ω) (fun ω ↦ (fun i j ↦ wStd i j ω, fun j x ↦ zPrev j x ω)) P ∧
      iIndepFun (fun j ω ↦ (fun i ↦ wStd i j ω, fun r ↦ zPrev j (X r) ω)) P ∧
      (∀ j, IdentDistrib (fun ω ↦ (fun i ↦ wStd i j ω, fun r ↦ zPrev j (X r) ω))
        (fun ω ↦ (fun i ↦ wStd i 0 ω, fun r ↦ zPrev 0 (X r) ω)) P P) ∧
      IndepFun (fun ω i ↦ wStd i 0 ω) (fun ω r ↦ zPrev 0 (X r) ω) P ∧
      iIndepFun (fun i ↦ wStd i 0) P ∧
      (∀ i, MemLp (wStd i 0) 2 P) ∧ (∀ i, ∫ ω, wStd i 0 ω ∂P = 0) ∧
      (∀ i, Var[wStd i 0; P] = 1) ∧ IsGaussianProcess (zPrev 0) P ∧
      (∀ x, ∫ ω, zPrev 0 x ω ∂P = 0) ∧
      (∀ x x', cov[zPrev 0 x, zPrev 0 x'; P] = nngpLayerKernel 1 1 Real.tanh 1 x x') ∧
      TendstoInDistribution
        (layerPreActEuclid 1 X b wStd (fun j x ω ↦ Real.tanh (zPrev j x ω))) atTop id
        (fun _ ↦ P)
        (multivariateGaussian 0 (Matrix.of fun p q : Fin 2 × Fin 2 ↦
          if p.1 = q.1 then nngpLayerKernel 1 1 Real.tanh 2 (X p.2) (X q.2) else 0)) := by
  intro X
  obtain ⟨hϕ_m, hϕ_g⟩ := measurable_and_linear_growth_tanh
  let vB : ℝ≥0 := NNReal.mk (1 ^ 2) (sq_nonneg 1)
  let hK1 := isCovarianceKernel_nngpLayerKernel 1 1 hϕ_m hϕ_g (d := 2) 1
  let μB : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 vB
  let μW : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μZ : Measure ((Fin 2 → ℝ) → ℝ) :=
    gaussianProcessLaw 0 (nngpLayerKernel 1 1 Real.tanh (d := 2) 1) hK1
  let μStep : ℕ → Measure ((Fin 2 → ℝ) × ((Fin 2 → ℝ) → ℝ)) := fun _ ↦ μW.prod μZ
  let Ω := (Fin 2 → ℝ) × (ℕ → (Fin 2 → ℝ) × ((Fin 2 → ℝ) → ℝ))
  let P : Measure Ω := μB.prod (Measure.infinitePi μStep)
  let b : Fin 2 → Ω → ℝ := fun i ω ↦ ω.1 i
  let wStd : Fin 2 → ℕ → Ω → ℝ := fun i j ω ↦ (ω.2 j).1 i
  let zPrev : ℕ → (Fin 2 → ℝ) → Ω → ℝ := fun j x ω ↦ (ω.2 j).2 x
  have hb_indep : iIndepFun b P := iIndepFun_comp_measurePreserving measurePreserving_fst
    (fun i ↦ measurable_pi_apply i) (iIndepFun_pi fun _ ↦ aemeasurable_id)
  have hb_law (i : Fin 2) : HasLaw (b i) (gaussianReal 0 vB) P :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 vB) i).comp
      (measurePreserving_fst (μ := μB) (ν := Measure.infinitePi μStep))).hasLaw
  have hstep_m : Measurable (fun seq : ℕ → (Fin 2 → ℝ) × ((Fin 2 → ℝ) → ℝ) ↦
      (fun i j ↦ (seq j).1 i, fun j x ↦ (seq j).2 x)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun x ↦
        (measurable_pi_apply x).comp (measurable_snd.comp (measurable_pi_apply j)))
  have hb_wz_indep : IndepFun (fun ω i ↦ b i ω)
      (fun ω ↦ (fun i j ↦ wStd i j ω, fun j x ↦ zPrev j x ω)) P :=
    indepFun_prod (μ := μB) (ν := Measure.infinitePi μStep) measurable_id hstep_m
  let projX : ((Fin 2 → ℝ) × ((Fin 2 → ℝ) → ℝ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    fun pq ↦ (pq.1, fun r ↦ pq.2 (X r))
  have hprojX_m : Measurable projX := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply (X r)).comp measurable_snd)
  have hstep_mp (j : ℕ) : MeasurePreserving (fun ω : Ω ↦ ω.2 j) P (μW.prod μZ) :=
    (measurePreserving_eval_infinitePi μStep j).comp measurePreserving_snd
  have hsum_indep : iIndepFun (fun j ω ↦ (fun i ↦ wStd i j ω, fun r ↦ zPrev j (X r) ω)) P :=
    iIndepFun_comp_measurePreserving measurePreserving_snd
      (fun j ↦ hprojX_m.comp (measurable_pi_apply j))
      (iIndepFun_infinitePi (P := μStep) (X := fun _ ↦ projX) (fun _ ↦ hprojX_m))
  have hsum_ident (j : ℕ) : IdentDistrib
      (fun ω ↦ (fun i ↦ wStd i j ω, fun r ↦ zPrev j (X r) ω))
      (fun ω ↦ (fun i ↦ wStd i 0 ω, fun r ↦ zPrev 0 (X r) ω)) P P :=
    ((hasLaw_map hprojX_m.aemeasurable).comp (hstep_mp j).hasLaw).identDistrib
      ((hasLaw_map hprojX_m.aemeasurable).comp (hstep_mp 0).hasLaw)
  have hw_z_indep : IndepFun (fun ω i ↦ wStd i 0 ω) (fun ω r ↦ zPrev 0 (X r) ω) P :=
    indepFun_comp_measurePreserving (hstep_mp 0) measurable_fst
      (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply (X r)).comp measurable_snd)
      (indepFun_prod (μ := μW) (ν := μZ) measurable_id
        (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (X r)))
  have hw0_mp : MeasurePreserving (fun ω : Ω ↦ (ω.2 0).1) P μW :=
    measurePreserving_fst.comp (hstep_mp 0)
  have hw_indep : iIndepFun (fun i ↦ wStd i 0) P := iIndepFun_comp_measurePreserving hw0_mp
    (fun i ↦ measurable_pi_apply i) (iIndepFun_pi fun _ ↦ aemeasurable_id)
  have hw_law (i : Fin 2) : HasLaw (wStd i 0) (gaussianReal 0 1) P :=
    ((measurePreserving_eval _ i).comp hw0_mp).hasLaw
  have hw_lp (i : Fin 2) : MemLp (wStd i 0) 2 P := (hw_law i).hasGaussianLaw.memLp_two
  have hw_mean (i : Fin 2) : ∫ ω, wStd i 0 ω ∂P = 0 := by
    rw [(hw_law i).integral_eq, integral_id_gaussianReal]
  have hw_var (i : Fin 2) : Var[wStd i 0; P] = 1 := by
    rw [(hw_law i).variance_eq, variance_id_gaussianReal]; simp
  have hz0_mp : MeasurePreserving (fun ω : Ω ↦ (ω.2 0).2) P μZ :=
    measurePreserving_snd.comp (hstep_mp 0)
  have hz0_gp : IsGaussianProcess (zPrev 0) P :=
    ⟨fun I ↦ ((hasLaw_restrict_gaussianProcessLaw 0 _ hK1 I).comp hz0_mp.hasLaw).hasGaussianLaw⟩
  have hz0_mean (x : Fin 2 → ℝ) : ∫ ω, zPrev 0 x ω ∂P = 0 :=
    (hz0_mp.hasLaw.integral_comp (measurable_pi_apply x).aestronglyMeasurable).trans
      (integral_eval_gaussianProcessLaw 0 _ hK1 x)
  have hz0_cov (x x' : Fin 2 → ℝ) :
      cov[zPrev 0 x, zPrev 0 x'; P] = nngpLayerKernel 1 1 Real.tanh 1 x x' :=
    (hz0_mp.hasLaw.covariance_fun_comp (measurable_pi_apply x).aemeasurable
      (measurable_pi_apply x').aemeasurable).trans (covariance_eval_gaussianProcessLaw 0 _ hK1 x x')
  exact ⟨Ω, inferInstance, P, inferInstance, b, wStd, zPrev, hb_indep, hb_law, hb_wz_indep,
    hsum_indep, hsum_ident, hw_z_indep, hw_indep, hw_lp, hw_mean, hw_var, hz0_gp, hz0_mean,
    hz0_cov, tendstoInDistribution_layerPreActEuclid_nngpLayerKernel le_rfl 1 1 hϕ_m hϕ_g X
      hb_indep hb_law hb_wz_indep hsum_indep hsum_ident hw_z_indep hw_indep hw_lp hw_mean hw_var
      hz0_gp hz0_mean hz0_cov HasLaw.id⟩

end InductiveLayerCLT

end ProbabilityTheory

end Papers.arxiv_2102_13403

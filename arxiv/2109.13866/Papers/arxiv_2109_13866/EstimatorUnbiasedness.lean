module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Shen, Yan Zhang, Scott Nivison, Zachary
   I. Bell, Michael M. Zavlanos, "Asynchronous Zeroth-Order Distributed Optimization with
   Residual Feedback", arXiv:2109.13866, https://arxiv.org/abs/2109.13866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_13866.LocalSmoothing
public import Papers.arxiv_2109_13866.ProblemSetup

import PaperLib.Optimization.NonsmoothOptimization.SubspaceGaussianSmoothing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Unbiasedness of the Asynchronous Residual-Feedback Gradient Estimator

Conditional expectation given history, unconditional unbiasedness, and inner-product orthogonality
for the asynchronous one-point residual-feedback gradient estimator `asyncGradEst`.

## Main declarations

* `Papers.arxiv_2109_13866.lemma_3_condExp_unbiased_gradient`:
  conditional expectation of `asyncGradEst f μ α x₀ i k` given the step history
  `(Finset.range k).restrict` equals `blockGradProj i (localSmoothGrad gradf i (μ i) x_k)` almost
  surely.
* `Papers.arxiv_2109_13866.lemma_3_unbiased_gradient`:
  unconditional unbiasedness `𝔼[G_{μ_i}(x_k)] = 𝔼[∇_i f_{μ_i}(x_k)]` (Section 3 Lemma 3).
* `Papers.arxiv_2109_13866.lemma_3_inner_grad_eq`,
  `Papers.arxiv_2109_13866.lemma_3_inner_localSmoothGrad_eq`:
  inner-product orthogonality `𝔼[⟪g(x_k), G_{μ_i}(x_k)⟫] = 𝔼[⟪∇_i g(x_k), ∇_i f_{μ_i}(x_k)⟫]`
  and its specialization to `g = localSmoothGrad gradf i (μ i)`.

## Source correspondence

Formalizes Section 3 Lemma 3 (`root.tex`, lines 245–249) and the unbiasedness step
(Eq. (26)) of Theorem 1 in Yi Shen, Yan Zhang, Scott Nivison, Zachary I. Bell, and
Michael M. Zavlanos, "Asynchronous Zeroth-Order Distributed Optimization with Residual Feedback"
(`arXiv:2109.13866v1`, `root.tex`, lines 245–263 and 633–642):

* Lemma 3 (`root.tex`, lines 245–249): `lemma_3_condExp_unbiased_gradient`,
  `lemma_3_unbiased_gradient`.
* Unbiasedness inner-product identity (Eq. (26)): `lemma_3_inner_grad_eq`,
  `lemma_3_inner_localSmoothGrad_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2109_13866

/-! ### Conditional and Unconditional Unbiasedness (Section 3 Lemma 3) -/

section Unbiasedness

private lemma abs_sub_blockEmbed_le {N : ℕ} {n : Fin N → ℕ}
    {f : BlockEuclidean N n → ℝ} {L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hf : ∀ x y : BlockEuclidean N n, |f x - f y| ≤ L₀ * ‖x - y‖)
    (i : Fin N) (μ : ℝ) (x y : BlockEuclidean N n) (u : EuclideanSpace ℝ (Fin (n i))) :
    |f (x + μ • blockEmbed (n := n) i u) - f y| ≤
      L₀ * (‖x - y‖ + |μ| * ‖u‖) := by
  let v : BlockEuclidean N n := blockEmbed (n := n) i u
  calc |f (x + μ • v) - f y|
      ≤ L₀ * ‖(x + μ • v) - y‖ := hf (x + μ • v) y
    _ = L₀ * ‖(x - y) + μ • v‖ := by rw [show (x + μ • v) - y = (x - y) + μ • v by abel]
    _ ≤ L₀ * (‖x - y‖ + ‖μ • v‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hL₀
    _ = L₀ * (‖x - y‖ + |μ| * ‖u‖) := by
        rw [norm_smul, Real.norm_eq_abs, (blockEmbed (n := n) i).norm_map]

private lemma measurable_inner_pair {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {f₁ f₂ : Ω → E} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun ω ↦ ⟪f₁ ω, f₂ ω⟫) :=
  continuous_inner.measurable.comp (hf₁.prodMk hf₂)

private lemma integrable_sq_of_memLp_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 μ) : Integrable (fun ω ↦ X ω ^ 2) μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using hX.integrable_sq

private lemma memLp_finset_sum_block {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι)
    {f : ι → Ω → E} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_select_block {Ω E : Type*} {N : ℕ} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {idx : Ω → Fin N} (hidx : Measurable idx) {g : Fin N → Ω → E}
    (hg : ∀ i : Fin N, Measurable (g i)) :
    Measurable (fun ω ↦ g (idx ω) ω) := by
  rw [show (fun ω ↦ g (idx ω) ω) = fun ω ↦ ∑ i : Fin N, if i = idx ω then g i ω else 0 from
    funext fun ω ↦ by simp]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_ (hg i) measurable_const
  convert hidx (measurableSet_singleton i) using 1
  ext ω; simp [eq_comm]

private lemma memLp_two_asyncGradEst_step_uncond {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {L₀ L₁ fStar : ℝ} {f : BlockEuclidean N n → ℝ}
    {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (k : ℕ)
    (hxk : MemLp (asyncIterate f μ α x₀ k) 2 (asyncMeasure p n))
    (hyk : ∀ j : Fin N, MemLp (fun ω ↦ asyncPrevQuery f μ α x₀ k ω j) 2 (asyncMeasure p n))
    (i : Fin N) :
    MemLp (asyncGradEst f μ α x₀ i k) 2 (asyncMeasure p n) := by
  let X : AsyncSampleSpace N n → ℝ :=
    fun ω ↦ ‖asyncIterate f μ α x₀ k ω - asyncPrevQuery f μ α x₀ k ω i‖
  let U : AsyncSampleSpace N n → ℝ := fun ω ↦ ‖samplePerturb k ω i‖
  have hφ : Measurable (fun st : BlockEuclidean N n ×
      (Fin N → BlockEuclidean N n) ↦ ‖st.1 - st.2 i‖ ^ 2) :=
    (((measurable_fst : Measurable (fun st : BlockEuclidean N n ×
        (Fin N → BlockEuclidean N n) ↦ st.1)).sub
      ((measurable_pi_apply i).comp (measurable_snd : Measurable
        (fun st : BlockEuclidean N n ×
          (Fin N → BlockEuclidean N n) ↦ st.2)))).norm).pow_const 2
  have hindep := (indepFun_asyncState_samplePerturb p h.measurable μ α x₀ k i).comp hφ
    (measurable_id.norm.pow_const 2)
  have hXU2_int : Integrable (fun ω ↦ (X ω * U ω) ^ 2) (asyncMeasure p n) := by
    have hmul := hindep.integrable_mul
      (integrable_sq_of_memLp_real (hxk.sub (hyk i)).norm)
      (integrable_sq_of_memLp_real (memLp_two_norm_samplePerturb p k i))
    change Integrable (fun ω ↦ X ω ^ 2 * U ω ^ 2) (asyncMeasure p n) at hmul
    simpa [mul_pow] using hmul
  have hXU_meas : AEStronglyMeasurable (fun ω ↦ X ω * U ω) (asyncMeasure p n) :=
    ((measurable_asyncIterate h.measurable μ α x₀ k).sub
      ((measurable_pi_apply i).comp (measurable_asyncPrevQuery h.measurable μ α x₀ k))).norm.mul
      (measurable_samplePerturb k i).norm |>.aestronglyMeasurable
  refine ((((memLp_two_iff_integrable_sq hXU_meas).2 hXU2_int).const_mul (L₀ / |μ i|)).add
    ((memLp_two_norm_sq_samplePerturb p k i).const_mul L₀)).mono'
    (measurable_asyncGradEst h.measurable μ α x₀ i k).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hL₀ := h.nonneg_lip
  by_cases hμi : μ i = 0
  · rw [asyncGradEst_def, hμi, div_zero, zero_smul, norm_zero]
    simp only [Pi.add_apply, abs_zero, div_zero, zero_mul, zero_add]
    exact mul_nonneg hL₀ (sq_nonneg _)
  · have hμ_pos : 0 < |μ i| := abs_pos.2 hμi
    rw [asyncGradEst_def, norm_smul, Real.norm_eq_abs, abs_div,
      (blockEmbed (n := n) i).norm_map]
    have hdiff := abs_sub_blockEmbed_le hL₀ h.lipschitz_bound i (μ i)
      (asyncIterate f μ α x₀ k ω) (asyncPrevQuery f μ α x₀ k ω i) (samplePerturb k ω i)
    have hdiv : |f (asyncIterate f μ α x₀ k ω +
          μ i • blockEmbed (n := n) i (samplePerturb k ω i)) -
        f (asyncPrevQuery f μ α x₀ k ω i)| / |μ i| ≤ (L₀ / |μ i|) * (X ω + |μ i| * U ω) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hdiff hμ_pos.le
    calc (|f (asyncIterate f μ α x₀ k ω +
              μ i • blockEmbed (n := n) i (samplePerturb k ω i)) -
            f (asyncPrevQuery f μ α x₀ k ω i)| / |μ i|) * U ω
        ≤ (L₀ / |μ i|) * (X ω + |μ i| * U ω) * U ω :=
          mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      _ = (L₀ / |μ i|) * (X ω * U ω) + L₀ * (U ω ^ 2) := by
          have hμ_ne : |μ i| ≠ 0 := hμ_pos.ne'; field_simp

private lemma memLp_two_asyncIterate_and_prevQuery_uncond {N : ℕ} {n : Fin N → ℕ}
    (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ} {f : BlockEuclidean N n → ℝ}
    {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (k : ℕ) :
    MemLp (asyncIterate f μ α x₀ k) 2 (asyncMeasure p n) ∧
      ∀ i : Fin N, MemLp (fun ω ↦ asyncPrevQuery f μ α x₀ k ω i) 2 (asyncMeasure p n) := by
  induction k with
  | zero => exact ⟨memLp_const x₀, fun _ ↦ memLp_const x₀⟩
  | succ k ih =>
    rcases ih with ⟨hxk, hyk⟩
    have hgrad := memLp_two_asyncGradEst_step_uncond p h μ α x₀ k hxk hyk
    have hstep_mem : MemLp
        (fun ω ↦ α (selectedAgent k ω) • asyncGradEst f μ α x₀ (selectedAgent k ω) k ω)
        2 (asyncMeasure p n) := by
      have hmeas := measurable_select_block (measurable_selectedAgent k) fun i ↦
        (measurable_asyncGradEst h.measurable μ α x₀ i k).const_smul (α i)
      refine (memLp_finset_sum_block Finset.univ fun i _ ↦ by
        simpa only [smul_eq_mul] using (hgrad i).norm.const_mul |α i|).mono'
        hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg (asyncGradEst f μ α x₀ i k ω)))
        (Finset.mem_univ (selectedAgent k ω))
    have hx_succ : MemLp (asyncIterate f μ α x₀ (k + 1)) 2 (asyncMeasure p n) := by
      rw [show asyncIterate f μ α x₀ (k + 1) = asyncIterate f μ α x₀ k -
          fun ω ↦ α (selectedAgent k ω) • asyncGradEst f μ α x₀ (selectedAgent k ω) k ω from
        funext (asyncIterate_succ f μ α x₀ k)]
      exact hxk.sub hstep_mem
    refine ⟨hx_succ, fun j ↦ ?_⟩
    have hy_meas := (measurable_pi_apply j).comp
      (measurable_asyncPrevQuery h.measurable μ α x₀ (k + 1))
    have hpert_j : MemLp (fun ω : AsyncSampleSpace N n ↦
        μ j • (blockEmbed (n := n) j) (samplePerturb k ω j)) 2 (asyncMeasure p n) := by
      have hmeas := ((blockEmbed (n := n) j).continuous.measurable.comp
        (measurable_samplePerturb (N := N) (n := n) k j)).const_smul (μ j)
      refine ((memLp_two_norm_samplePerturb p k j).const_mul |μ j|).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, (blockEmbed (n := n) j).norm_map]
    refine ((hxk.add hpert_j).norm.add (hyk j).norm).mono' hy_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases hij : j = selectedAgent k ω
    · subst hij; rw [asyncPrevQuery_succ_self]; exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [asyncPrevQuery_succ_ne f μ α x₀ k ω hij]; exact le_add_of_nonneg_left (norm_nonneg _)

private lemma memLp_two_asyncGradEst_uncond {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {L₀ L₁ fStar : ℝ} {f : BlockEuclidean N n → ℝ}
    {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N) (k : ℕ) :
    MemLp (asyncGradEst f μ α x₀ i k) 2 (asyncMeasure p n) :=
  memLp_two_asyncGradEst_step_uncond p h μ α x₀ k
    (memLp_two_asyncIterate_and_prevQuery_uncond p h μ α x₀ k).1
    (memLp_two_asyncIterate_and_prevQuery_uncond p h μ α x₀ k).2 i

private lemma measurable_asyncGradEst_pair {N : ℕ} {n : Fin N → ℕ}
    {f : BlockEuclidean N n → ℝ} (hf : Measurable f)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N) (k : ℕ) :
    Measurable (fun q :
        (Finset.range k → Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin (n j)))) ×
          EuclideanSpace ℝ (Fin (n i)) ↦
      ((f ((asyncStatePrefix f μ α x₀ k q.1).1 +
          μ i • blockEmbed (n := n) i q.2) -
        f ((asyncStatePrefix f μ α x₀ k q.1).2 i)) / μ i) •
        blockEmbed (n := n) i q.2) := by
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin (n j)))
  have hst := (measurable_asyncStatePrefix hf μ α x₀ k).comp
    (measurable_fst : Measurable (fun q : (Finset.range k → Step) ×
      EuclideanSpace ℝ (Fin (n i)) ↦ q.1))
  have hemb := (blockEmbed (n := n) i).continuous.measurable.comp
    (measurable_snd : Measurable (fun q : (Finset.range k → Step) ×
      EuclideanSpace ℝ (Fin (n i)) ↦ q.2))
  exact (((hf.comp ((measurable_fst.comp hst).add (hemb.const_smul (μ i)))).sub
    (hf.comp ((measurable_pi_apply i).comp (measurable_snd.comp hst)))).div_const (μ i)).smul hemb

private lemma integral_residualFeedbackEst_stdGaussian {N : ℕ} {n : Fin N → ℕ} {L₀ L₁ fStar : ℝ}
    {f : BlockEuclidean N n → ℝ}
    {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (i : Fin N) {μ : ℝ} (hμ : μ ≠ 0) (x : BlockEuclidean N n) (z : ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin (n i)),
        ((f (x + μ • blockEmbed (n := n) i u) - z) / μ) •
          blockEmbed (n := n) i u
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) =
      blockGradProj i (localSmoothGrad gradf i μ x) := by
  have hU : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin (n i)) → _)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i))))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have heq := Optimization.integral_residualFeedbackEst_eq h.hasLipschitzGrad
    (blockEmbed (n := n) i) hμ x hU (integrable_const z)
    (ProbabilityTheory.indepFun_const_left z id)
  rw [localSmoothGrad_def, blockGradProj_def, ← clm_adjoint_blockEmbed_apply (n := n)]
  exact heq

private lemma integrable_blockGradProj_localSmoothGrad {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {L₀ L₁ fStar : ℝ} {f : BlockEuclidean N n → ℝ}
    {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N) (k : ℕ) :
    Integrable (fun ω : AsyncSampleSpace N n ↦
      blockGradProj i (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω)))
      (asyncMeasure p n) := by
  have hsmooth := lemma_1_hasLipschitzGrad h i (μ i)
  have hx_int := (memLp_two_asyncIterate_and_prevQuery_uncond p h μ α x₀ k).1.integrable one_le_two
  have hmeas : Measurable (fun ω : AsyncSampleSpace N n ↦
      blockGradProj i (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω))) :=
    (blockEmbed (n := n) i).continuous.measurable.comp
      ((blockEmbed (n := n) i).toContinuousLinearMap.adjoint.continuous.measurable.comp
        (hsmooth.continuous_grad.measurable.comp
          (measurable_asyncIterate h.measurable μ α x₀ k)))
  refine ((integrable_const ‖localSmoothGrad gradf i (μ i) 0‖).add
    (hx_int.norm.const_mul L₁)).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [blockGradProj_def, (blockEmbed (n := n) i).norm_map]
  calc ‖(blockEmbed (n := n) i).adjoint
          (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω))‖
      ≤ ‖localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω)‖ := by
        rw [← clm_adjoint_blockEmbed_apply (n := n)]
        exact Optimization.norm_adjoint_isometry_le _ _
    _ ≤ ‖localSmoothGrad gradf i (μ i) 0‖ +
          ‖localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω) -
            localSmoothGrad gradf i (μ i) 0‖ := norm_le_insert' _ _
    _ ≤ ‖localSmoothGrad gradf i (μ i) 0‖ + L₁ * ‖asyncIterate f μ α x₀ k ω - 0‖ :=
        add_le_add_right (hsmooth.lipschitz _ _) _
    _ = ‖localSmoothGrad gradf i (μ i) 0‖ + L₁ * ‖asyncIterate f μ α x₀ k ω‖ := by rw [sub_zero]

/-- Conditional expectation of the asynchronous residual-feedback gradient estimator given the
history up to step `k - 1` equals the block-projected local smoothed gradient evaluated at
`asyncIterate f μ α x₀ k`. -/
theorem lemma_3_condExp_unbiased_gradient {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {L₀ L₁ fStar : ℝ} {f : BlockEuclidean N n → ℝ}
    {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N)
    (hμ : μ i ≠ 0) (k : ℕ) :
    (asyncMeasure p n)[asyncGradEst f μ α x₀ i k |
      MeasurableSpace.comap (fun ω : AsyncSampleSpace N n ↦ (Finset.range k).restrict ω)
        (inferInstance : MeasurableSpace (Finset.range k →
          Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin (n j)))))] =ᵐ[asyncMeasure p n]
      fun ω ↦ blockGradProj i
        (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω)) := by
  let P := asyncMeasure p n
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin (n j)))
  let R := (Finset.range k).restrict (π := fun _ : ℕ ↦ Step)
  have hR_meas : Measurable R := Finset.measurable_restrict (Finset.range k)
  have hmHist : MeasurableSpace.comap R MeasurableSpace.pi ≤ MeasurableSpace.pi :=
    hR_meas.comap_le
  have hLHS_int := (memLp_two_asyncGradEst_uncond p h μ α x₀ i k).integrable one_le_two
  have hRHS_int := integrable_blockGradProj_localSmoothGrad p h μ α x₀ i k
  have hsmooth := lemma_1_hasLipschitzGrad h i (μ i)
  have hdet : Measurable (fun η ↦ blockGradProj i
      (localSmoothGrad gradf i (μ i) (asyncStatePrefix f μ α x₀ k η).1)) :=
    (blockEmbed (n := n) i).continuous.measurable.comp
      ((blockEmbed (n := n) i).toContinuousLinearMap.adjoint.continuous.measurable.comp
        (hsmooth.continuous_grad.measurable.comp
          (measurable_fst.comp (measurable_asyncStatePrefix h.measurable μ α x₀ k))))
  have hRHS_meas : Measurable[MeasurableSpace.comap R MeasurableSpace.pi] (fun ω ↦
      blockGradProj i (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω))) := by
    have heq : (fun ω ↦ blockGradProj i
        (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω))) =
        (fun η ↦ blockGradProj i
          (localSmoothGrad gradf i (μ i) (asyncStatePrefix f μ α x₀ k η).1)) ∘ R := by
      ext ω; rw [Function.comp_apply, asyncIterate_eq_prefix]; rfl
    rw [heq]; exact hdet.comp (measurable_iff_comap_le.2 le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmHist hLHS_int
    (fun _ _ _ ↦ hRHS_int.integrableOn) (fun B hB _ ↦ ?_)
    hRHS_meas.aestronglyMeasurable).symm
  obtain ⟨A, hA, rfl⟩ := hB
  let U : AsyncSampleSpace N n → EuclideanSpace ℝ (Fin (n i)) := fun ω ↦ samplePerturb k ω i
  have hU_meas : Measurable U := measurable_samplePerturb k i
  have hmap : P.map (fun ω ↦ (R ω, U ω)) =
      (P.map R).prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hR_meas.aemeasurable hU_meas.aemeasurable).1
      ((indepFun_restrict_range_step p k).comp measurable_id
        ((measurable_pi_apply i).comp measurable_snd)),
      (samplePerturb_hasLaw p k i).map_eq]
  let Φ : (Finset.range k → Step) × EuclideanSpace ℝ (Fin (n i)) → BlockEuclidean N n :=
    fun q ↦ ((f ((asyncStatePrefix f μ α x₀ k q.1).1 +
        μ i • blockEmbed (n := n) i q.2) -
      f ((asyncStatePrefix f μ α x₀ k q.1).2 i)) / μ i) •
      blockEmbed (n := n) i q.2
  have hΦ_meas := measurable_asyncGradEst_pair h.measurable μ α x₀ i k
  have hcomp_eq : asyncGradEst f μ α x₀ i k = Φ ∘ fun ω ↦ (R ω, U ω) := by
    ext ω; simp only [Function.comp_apply, Φ, asyncGradEst_def, asyncIterate_eq_prefix,
      asyncPrevQuery_eq_prefix, R, U]
  have hΦ_int : Integrable Φ
      ((P.map R).prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i))))) := by
    rw [← hmap]
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      (hR_meas.prodMk hU_meas).aemeasurable).2 (hcomp_eq ▸ hLHS_int)
  let ΦA := (A ×ˢ univ).indicator Φ
  have hLHS_ind : ∫ ω in R ⁻¹' A, asyncGradEst f μ α x₀ i k ω ∂P =
      ∫ z, ΦA z ∂((P.map R).prod
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i))))) := by
    rw [← integral_indicator (hR_meas hA), ← hmap,
      integral_map (hR_meas.prodMk hU_meas).aemeasurable
        (hΦ_meas.indicator (hA.prod MeasurableSet.univ)).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : R ω ∈ A
    · dsimp only
      rw [Set.indicator_of_mem (Set.mem_preimage.2 hω), hcomp_eq, Function.comp_apply,
        Set.indicator_of_mem (Set.mk_mem_prod hω (Set.mem_univ _))]
    · dsimp only
      rw [Set.indicator_of_notMem (fun hmem ↦ hω (Set.mem_preimage.1 hmem)),
        Set.indicator_of_notMem (fun (hmem : (R ω, U ω) ∈ A ×ˢ univ) ↦ hω hmem.1)]
  have hinner : (fun η ↦ ∫ u : EuclideanSpace ℝ (Fin (n i)), ΦA (η, u)
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i))))) =
      A.indicator (fun η ↦ blockGradProj i
        (localSmoothGrad gradf i (μ i) (asyncStatePrefix f μ α x₀ k η).1)) := by
    funext η
    by_cases hη : η ∈ A
    · have hpt : (fun u : EuclideanSpace ℝ (Fin (n i)) ↦ ΦA (η, u)) = fun u ↦ Φ (η, u) := by
        funext u
        exact Set.indicator_of_mem (Set.mk_mem_prod hη (Set.mem_univ u)) _
      rw [hpt, Set.indicator_of_mem hη]
      exact integral_residualFeedbackEst_stdGaussian h i hμ
        (asyncStatePrefix f μ α x₀ k η).1 (f ((asyncStatePrefix f μ α x₀ k η).2 i))
    · have hpt : (fun u : EuclideanSpace ℝ (Fin (n i)) ↦ ΦA (η, u)) = fun _ ↦ 0 := by
        funext u
        exact Set.indicator_of_notMem
          (fun (hmem : (η, u) ∈ A ×ˢ univ) ↦ hη hmem.1) _
      rw [hpt, integral_zero, Set.indicator_of_notMem hη]
  have hLHS_eq : ∫ ω in R ⁻¹' A, asyncGradEst f μ α x₀ i k ω ∂P =
      ∫ ω in R ⁻¹' A, blockGradProj i
        (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω)) ∂P := by
    rw [hLHS_ind, integral_prod _ (hΦ_int.indicator (hA.prod MeasurableSet.univ)),
      hinner, integral_indicator hA,
      setIntegral_map hA hdet.aestronglyMeasurable hR_meas.aemeasurable]
    refine setIntegral_congr_fun (hR_meas hA) fun ω _ ↦ ?_
    rw [asyncIterate_eq_prefix]; rfl
  exact hLHS_eq.symm

/-- Unconditional unbiasedness of the asynchronous residual-feedback gradient estimator
(Section 3 Lemma 3): `𝔼[G_{μ_i}(x_k)] = 𝔼[∇_i f_{μ_i}(x_k)]`. -/
theorem lemma_3_unbiased_gradient {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : BlockEuclidean N n → ℝ}
    {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N)
    (hμ : μ i ≠ 0) (k : ℕ) :
    ∫ ω, asyncGradEst f μ α x₀ i k ω ∂(asyncMeasure p n) =
      ∫ ω, blockGradProj i
        (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω))
        ∂(asyncMeasure p n) := by
  let Step := Fin N × ((j : Fin N) → EuclideanSpace ℝ (Fin (n j)))
  let R := (Finset.range k).restrict (π := fun _ : ℕ ↦ Step)
  have hR_meas : Measurable R := Finset.measurable_restrict (Finset.range k)
  calc ∫ ω, asyncGradEst f μ α x₀ i k ω ∂(asyncMeasure p n)
      = ∫ ω, (asyncMeasure p n)[asyncGradEst f μ α x₀ i k |
          MeasurableSpace.comap R MeasurableSpace.pi] ω ∂(asyncMeasure p n) :=
        (integral_condExp hR_meas.comap_le).symm
    _ = ∫ ω, blockGradProj i
          (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω))
          ∂(asyncMeasure p n) :=
        integral_congr_ae (lemma_3_condExp_unbiased_gradient p h μ α x₀ i hμ k)

/-- Inner-product orthogonality identity for `asyncGradEst`: for any measurable vector field
`g` with `ω ↦ ‖g (asyncIterate f μ α x₀ k ω)‖` in `L²`,
`𝔼[⟪g(x_k), G_{μ_i}(x_k)⟫] = 𝔼[⟪∇_i g(x_k), ∇_i f_{μ_i}(x_k)⟫]`. -/
theorem lemma_3_inner_grad_eq {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N)) {L₀ L₁ fStar : ℝ}
    {f : BlockEuclidean N n → ℝ}
    {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N)
    (hμ : μ i ≠ 0) (k : ℕ)
    {g : BlockEuclidean N n → BlockEuclidean N n}
    (hg_meas : Measurable g)
    (hg_mem : MemLp (fun ω ↦ ‖g (asyncIterate f μ α x₀ k ω)‖) 2 (asyncMeasure p n)) :
    ∫ ω, ⟪g (asyncIterate f μ α x₀ k ω), asyncGradEst f μ α x₀ i k ω⟫
        ∂(asyncMeasure p n) =
      ∫ ω, ⟪blockGradProj i (g (asyncIterate f μ α x₀ k ω)),
        blockGradProj i (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω))⟫
        ∂(asyncMeasure p n) := by
  let P := asyncMeasure p n
  let X := asyncState f μ α x₀ k
  let U : AsyncSampleSpace N n → EuclideanSpace ℝ (Fin (n i)) := fun ω ↦ samplePerturb k ω i
  have hX_meas : Measurable X := measurable_asyncState h.measurable μ α x₀ k
  have hU_meas : Measurable U := measurable_samplePerturb k i
  have hmap : P.map (fun ω ↦ (X ω, U ω)) =
      (P.map X).prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hX_meas.aemeasurable hU_meas.aemeasurable).1
      (indepFun_asyncState_samplePerturb p h.measurable μ α x₀ k i),
      (samplePerturb_hasLaw p k i).map_eq]
  let Φ : (BlockEuclidean N n × (Fin N → BlockEuclidean N n)) ×
      EuclideanSpace ℝ (Fin (n i)) → BlockEuclidean N n :=
    fun q ↦ ((f (q.1.1 + μ i • blockEmbed (n := n) i q.2) - f (q.1.2 i)) / μ i) •
      blockEmbed (n := n) i q.2
  let Ψ : (BlockEuclidean N n × (Fin N → BlockEuclidean N n)) ×
      EuclideanSpace ℝ (Fin (n i)) → ℝ := fun q ↦ ⟪g q.1.1, Φ q⟫
  have hΦ_meas : Measurable Φ := by
    have hq1 : Measurable (fun q : (BlockEuclidean N n ×
        (Fin N → BlockEuclidean N n)) × EuclideanSpace ℝ (Fin (n i)) ↦ q.1) := measurable_fst
    have hemb := (blockEmbed (n := n) i).continuous.measurable.comp
      (measurable_snd : Measurable (fun q : (BlockEuclidean N n ×
        (Fin N → BlockEuclidean N n)) × EuclideanSpace ℝ (Fin (n i)) ↦ q.2))
    exact (((h.measurable.comp ((measurable_fst.comp hq1).add (hemb.const_smul (μ i)))).sub
      (h.measurable.comp ((measurable_pi_apply i).comp
        (measurable_snd.comp hq1)))).div_const (μ i)).smul hemb
  have hΨ_meas := measurable_inner_pair (hg_meas.comp (measurable_fst.comp measurable_fst)) hΦ_meas
  have hLHS_int : Integrable
      (fun ω ↦ ⟪g (asyncIterate f μ α x₀ k ω), asyncGradEst f μ α x₀ i k ω⟫) P := by
    have hmeas := measurable_inner_pair
      (hg_meas.comp (measurable_asyncIterate h.measurable μ α x₀ k))
      (measurable_asyncGradEst h.measurable μ α x₀ i k)
    refine (hg_mem.integrable_mul (memLp_two_asyncGradEst_uncond p h μ α x₀ i k).norm).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
  have hΨ_int : Integrable Ψ
      ((P.map X).prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i))))) := by
    rw [← hmap]
    exact (integrable_map_measure hΨ_meas.aestronglyMeasurable
      (hX_meas.prodMk hU_meas).aemeasurable).2 hLHS_int
  have hmap_int : ∫ ω, Ψ (X ω, U ω) ∂P = ∫ q, Ψ q ∂(P.map (fun ω ↦ (X ω, U ω))) :=
    (integral_map (hX_meas.prodMk hU_meas).aemeasurable hΨ_meas.aestronglyMeasurable).symm
  have hLHS_fub : ∫ ω, ⟪g (asyncIterate f μ α x₀ k ω), asyncGradEst f μ α x₀ i k ω⟫ ∂P =
      ∫ st, (∫ u : EuclideanSpace ℝ (Fin (n i)), ⟪g st.1, Φ (st, u)⟫
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i))))) ∂(P.map X) := by
    change ∫ ω, Ψ (X ω, U ω) ∂P = _
    rw [hmap_int, hmap, integral_prod _ hΨ_int]
  rw [hLHS_fub]
  have hsmooth := lemma_1_hasLipschitzGrad h i (μ i)
  have hRHS_meas : Measurable (fun st :
      BlockEuclidean N n × (Fin N → BlockEuclidean N n) ↦
      ⟪blockGradProj i (g st.1),
        blockGradProj i (localSmoothGrad gradf i (μ i) st.1)⟫) :=
    measurable_inner_pair
      ((blockEmbed (n := n) i).continuous.measurable.comp
        ((blockEmbed (n := n) i).toContinuousLinearMap.adjoint.continuous.measurable.comp
          (hg_meas.comp measurable_fst)))
      ((blockEmbed (n := n) i).continuous.measurable.comp
        ((blockEmbed (n := n) i).toContinuousLinearMap.adjoint.continuous.measurable.comp
          (hsmooth.continuous_grad.measurable.comp measurable_fst)))
  have hinner_eq : (fun st : BlockEuclidean N n × (Fin N → BlockEuclidean N n) ↦
      ∫ u : EuclideanSpace ℝ (Fin (n i)), ⟪g st.1, Φ (st, u)⟫
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i))))) =
      fun st ↦ ⟪blockGradProj i (g st.1),
        blockGradProj i (localSmoothGrad gradf i (μ i) st.1)⟫ := by
    ext st
    have hU_law : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin (n i)) → _)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i))))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hΦ_st_int : Integrable (fun u : EuclideanSpace ℝ (Fin (n i)) ↦ Φ (st, u))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) := by
      simpa using Optimization.integrable_residualFeedbackEst h.hasLipschitzGrad
        (blockEmbed (n := n) i) hμ st.1 hU_law
        (integrable_const (f (st.2 i))) (ProbabilityTheory.indepFun_const_left (f (st.2 i)) id)
    change ∫ u : EuclideanSpace ℝ (Fin (n i)), (innerSL ℝ (g st.1)) (Φ (st, u))
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n i)))) = _
    rw [(innerSL ℝ (g st.1)).integral_comp_comm hΦ_st_int,
      integral_residualFeedbackEst_stdGaussian h i hμ st.1 (f (st.2 i))]
    nth_rw 1 [← blockGradProj_idem i (localSmoothGrad gradf i (μ i) st.1)]
    exact inner_blockGradProj_right i (g st.1) _
  rw [hinner_eq]
  change ∫ st, (fun st' : BlockEuclidean N n × (Fin N → BlockEuclidean N n) ↦
      ⟪blockGradProj i (g st'.1),
        blockGradProj i (localSmoothGrad gradf i (μ i) st'.1)⟫) st ∂(P.map X) = _
  rw [integral_map hX_meas.aemeasurable hRHS_meas.aestronglyMeasurable]; rfl

/-- Specialization of `lemma_3_inner_grad_eq` to `g = localSmoothGrad gradf i (μ i)`. -/
theorem lemma_3_inner_localSmoothGrad_eq {N : ℕ} {n : Fin N → ℕ} (p : PMF (Fin N))
    {L₀ L₁ fStar : ℝ} {f : BlockEuclidean N n → ℝ}
    {gradf : BlockEuclidean N n → BlockEuclidean N n}
    (h : IsSmoothLipschitzBoundedBelow L₀ L₁ fStar f gradf)
    (μ α : Fin N → ℝ) (x₀ : BlockEuclidean N n) (i : Fin N)
    (hμ : μ i ≠ 0) (k : ℕ) :
    ∫ ω, ⟪localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω),
        asyncGradEst f μ α x₀ i k ω⟫ ∂(asyncMeasure p n) =
      ∫ ω, ‖blockGradProj i
        (localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω))‖ ^ 2
        ∂(asyncMeasure p n) := by
  have hsmooth := lemma_1_hasLipschitzGrad h i (μ i)
  have hx_mem := (memLp_two_asyncIterate_and_prevQuery_uncond p h μ α x₀ k).1
  have hg_meas :=
    (hsmooth.continuous_grad.measurable.comp (measurable_asyncIterate h.measurable μ α x₀ k)).norm
  have hg_mem : MemLp (fun ω ↦ ‖localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω)‖)
      2 (asyncMeasure p n) := by
    refine ((memLp_const ‖localSmoothGrad gradf i (μ i) 0‖).add
      (hx_mem.norm.const_mul L₁)).mono'
      hg_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc ‖localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω)‖
        ≤ ‖localSmoothGrad gradf i (μ i) 0‖ +
            ‖localSmoothGrad gradf i (μ i) (asyncIterate f μ α x₀ k ω) -
              localSmoothGrad gradf i (μ i) 0‖ := norm_le_insert' _ _
      _ ≤ ‖localSmoothGrad gradf i (μ i) 0‖ + L₁ * ‖asyncIterate f μ α x₀ k ω - 0‖ :=
          add_le_add_right (hsmooth.lipschitz _ _) _
      _ = ‖localSmoothGrad gradf i (μ i) 0‖ + L₁ * ‖asyncIterate f μ α x₀ k ω‖ := by rw [sub_zero]
  rw [lemma_3_inner_grad_eq p h μ α x₀ i hμ k hsmooth.continuous_grad.measurable hg_mem]
  simp_rw [real_inner_self_eq_norm_sq]

end Unbiasedness

end Papers.arxiv_2109_13866

end

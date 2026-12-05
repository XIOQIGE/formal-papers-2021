module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navjot Singh, Xuanyu Cao, Suhas Diggavi,
   Tamer Basar, "Decentralized Multi-Task Stochastic Optimization With Compressed
   Communications", arXiv:2112.12373, https://arxiv.org/abs/2112.12373. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2112_12373.Problem
public import Papers.arxiv_2112_12373.SampleAlgorithm

import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sample-Feedback Convergence Rates (Lemma 1, Theorem 1, and QCQP Witness)

Formalization of the modified Lagrangian saddle-point bound,
double-sum geometric error contraction, quadratic regularization interval bounds, stochastic Fubini
cost-expectation equivalence, suboptimality and constraint violation convergence rates
(`\eqref{eq:thm_1}`, `\eqref{eq:thm_2}`), and a concrete joint non-vacuity
witness on `qcqpWitnessProblem` and `qcqpCanonicalSource`.

## Main declarations

- **Fubini, measurability, and integrability**: `integral_sum_cost_samplePrimalState_eq`,
  `integrable_expectedCost_samplePrimalState`, `integrable_expectedCost_sampleAvgState`,
  `integrable_constr_samplePrimalState`, `integrable_constr_sampleAvgState`.
- **Geometric and quadratic helpers**: `sample_error_sum_bound`,
  `delta_quadratic_interval_bounds`.
- **Saddle-point and convergence bounds**: `lemma1_sample_saddle_bound`, `thm1_sample_opt_obj`,
  `thm1_sample_opt_constr`, `thm1_sample_opt`.
- **Concrete witness**: `qcqp_thm1_joint_witness`.

## Source correspondence

Anchored to `thr_result_sample.tex`, `proof.tex`, and
`appendix_oracle.tex` (, `\eqref{eq:thm_1}`,
`\eqref{eq:thm_2}`).
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2112_12373

/-! ### 1. Measurability, Lipschitz Continuity, Integrability, and Fubini Helpers -/

section IntegrabilityAndFubini

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ} {Ω : Type*} [MeasurableSpace Ω]

private lemma caratheodory_cost_measurable {P : MultiTaskProblem n d G Ξ}
    (hReg : IsRegularProblem P) (i : Fin n) :
    Measurable (fun p : P.domain × Ξ i ↦ P.cost i (p.1 : EuclideanSpace ℝ (Fin d)) p.2) := by
  by_cases hne : IsEmpty P.domain
  · have : IsEmpty (P.domain × Ξ i) := ⟨fun p ↦ hne.false p.1⟩
    intro s _
    simp [Set.eq_empty_of_isEmpty]
  have : Nonempty P.domain := not_isEmpty_iff.mp hne
  exact MeasureTheory.measurable_of_continuous_left_of_measurable_denseSeq
    (TopologicalSpace.denseRange_denseSeq P.domain)
    (fun ξ ↦ continuous_iff_continuousAt.2 fun x ↦
      (hReg.2.2.1 i ξ x.1 x.2).continuousAt.comp continuous_subtype_val.continuousAt)
    (fun k ↦ (hReg.2.1 i _ (TopologicalSpace.denseSeq P.domain k).2).1)

private lemma integrable_of_sq_integrable_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} (hm : AEStronglyMeasurable h μ)
    (hsq : Integrable (fun ω ↦ h ω ^ 2) μ) : Integrable h μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hsq) hm ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]; change |h ω| ≤ 1 + h ω ^ 2
  nlinarith [abs_nonneg (h ω), sq_abs (h ω)]

private lemma integral_sq_bound_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} (hm : AEStronglyMeasurable h μ)
    (hsq : Integrable (fun ω ↦ h ω ^ 2) μ) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫ ω, h ω ^ 2 ∂μ ≤ B ^ 2) : ∫ ω, h ω ∂μ ≤ B := by
  have hint := integrable_of_sq_integrable_local hm hsq
  set m := ∫ ω, h ω ∂μ
  have hnn : 0 ≤ ∫ ω, (h ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ ω, (h ω - m) ^ 2 ∂μ = ∫ ω, h ω ^ 2 ∂μ - m ^ 2 := by
    have hcongr : (fun ω ↦ (h ω - m) ^ 2) = fun ω ↦ (h ω ^ 2 - 2 * m * h ω) + m ^ 2 := by
      ext ω; ring
    have hsub_int : Integrable (fun ω ↦ h ω ^ 2 - 2 * m * h ω) μ :=
      hsq.sub (hint.const_mul (2 * m))
    rw [hcongr, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hsq (hint.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change ∫ ω, h ω ^ 2 ∂μ - 2 * m * m + m ^ 2 = ∫ ω, h ω ^ 2 ∂μ - m ^ 2; ring
  rw [hexpand] at hnn
  exact (abs_le_of_sq_le_sq' (by linarith : m ^ 2 ≤ B ^ 2) hB).2

private lemma abs_expectedNodeCost_sub_le {P : MultiTaskProblem n d G Ξ} (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hReg : IsRegularProblem P) (i : Fin n)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P.domain) (hv : v ∈ P.domain) :
    |expectedNodeCost P i u - expectedNodeCost P i v| ≤ 2 * P.objectiveBound i * ‖u - v‖ := by
  have _ := hReg.1 i
  have hiu := (hReg.2.1 i u hu).2; have hiv := (hReg.2.1 i v hv).2
  have hgu_int := integrable_of_sq_integrable_local (hReg.2.2.2.1 i u hu).norm (hA3.2.1 i u hu).1
  have hgv_int := integrable_of_sq_integrable_local (hReg.2.2.2.1 i v hv).norm (hA3.2.1 i v hv).1
  have hgu := integral_sq_bound_local (hReg.2.2.2.1 i u hu).norm (hA3.2.1 i u hu).1
    (hA3.1 i).le (hA3.2.1 i u hu).2
  have hgv := integral_sq_bound_local (hReg.2.2.2.1 i v hv).norm (hA3.2.1 i v hv).1
    (hA3.1 i).le (hA3.2.1 i v hv).2
  have hg_sum : Integrable (fun ξ ↦ ‖gradient (fun z ↦ P.cost i z ξ) u‖ +
      ‖gradient (fun z ↦ P.cost i z ξ) v‖) (P.sampleLaw i) := by
    simpa [Pi.add_def] using hgu_int.add hgv_int
  calc |expectedNodeCost P i u - expectedNodeCost P i v|
      = |∫ ξ, (P.cost i u ξ - P.cost i v ξ) ∂P.sampleLaw i| := by
          rw [expectedNodeCost_def, expectedNodeCost_def, ← integral_sub hiu hiv]
    _ ≤ ∫ ξ, |P.cost i u ξ - P.cost i v ξ| ∂P.sampleLaw i := abs_integral_le_integral_abs
    _ ≤ ∫ ξ, (‖gradient (fun z ↦ P.cost i z ξ) u‖ +
          ‖gradient (fun z ↦ P.cost i z ξ) v‖) * ‖u - v‖ ∂P.sampleLaw i :=
          integral_mono (hiu.sub hiv).abs (hg_sum.mul_const _) fun ξ ↦
            abs_cost_sub_le hA2 hReg hu hv ξ
    _ = ((∫ ξ, ‖gradient (fun z ↦ P.cost i z ξ) u‖ ∂P.sampleLaw i) +
          (∫ ξ, ‖gradient (fun z ↦ P.cost i z ξ) v‖ ∂P.sampleLaw i)) * ‖u - v‖ := by
          rw [integral_mul_const, integral_add hgu_int hgv_int]
    _ ≤ (P.objectiveBound i + P.objectiveBound i) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right (add_le_add hgu hgv) (norm_nonneg _)
    _ = 2 * P.objectiveBound i * ‖u - v‖ := by ring

private lemma integrable_expectedNodeCost_of_measurable {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hReg : IsRegularProblem P)
    (src : SampleStochasticSource P Γ ν Ω) {X : Ω → PrimalVec n d} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ primalSet P.domain) (i : Fin n) :
    Integrable (fun ω ↦ expectedNodeCost P i (X ω i)) src.prob := by
  have _ := src.isProb
  obtain ⟨x₀, hx₀⟩ := hA1.1
  have hcont : Continuous (fun u : P.domain ↦ expectedNodeCost P i u.1) := by
    refine continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    let K := 2 * P.objectiveBound i
    have hK : 0 < K := by positivity [hA3.1 i]
    refine ⟨ε / K, div_pos hε hK, fun {v} hv ↦ ?_⟩
    rw [Real.dist_eq]
    have hdist : ‖v.1 - u.1‖ < ε / K := by simpa [Subtype.dist_eq, dist_eq_norm] using hv
    calc |expectedNodeCost P i v.1 - expectedNodeCost P i u.1|
        ≤ K * ‖v.1 - u.1‖ := abs_expectedNodeCost_sub_le hA2 hA3 hReg i v.2 u.2
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
      _ = ε := mul_div_cancel₀ _ hK.ne'
  have hX_sub : Measurable (fun ω ↦ (⟨X ω i, (mem_primalSet_iff.mp (hX_mem ω)) i⟩ :
      P.domain)) := ((PiLp.continuous_apply 2 _ i).measurable.comp hX_meas).subtype_mk
  let M : ℝ := |expectedNodeCost P i x₀| + 4 * P.objectiveBound i * R
  refine Integrable.of_bound (hcont.measurable.comp hX_sub).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := abs_expectedNodeCost_sub_le hA2 hA3 hReg i (hX_mem ω i) hx₀
  have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Fin.pos i)
  have hdiv : R / Real.sqrt n ≤ R := div_le_self hA1.2.2.2.1.le hsqrt
  have hnorm : ‖X ω i - x₀‖ ≤ 2 * R := calc
    ‖X ω i - x₀‖ ≤ ‖X ω i‖ + ‖x₀‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add ((hA1.2.2.2.2 _ (hX_mem ω i)).trans hdiv)
        ((hA1.2.2.2.2 _ hx₀).trans hdiv)
    _ = 2 * R := by ring
  have hmul := mul_le_mul_of_nonneg_left hnorm
    (by positivity [hA3.1 i] : 0 ≤ 2 * P.objectiveBound i)
  rw [Real.norm_eq_abs]
  have htri : |expectedNodeCost P i (X ω i)| ≤
      |expectedNodeCost P i (X ω i) - expectedNodeCost P i x₀| + |expectedNodeCost P i x₀| := by
    simpa [sub_add_cancel] using abs_add_le
      (expectedNodeCost P i (X ω i) - expectedNodeCost P i x₀) (expectedNodeCost P i x₀)
  linarith

private lemma integrable_expectedCost_of_measurable {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hReg : IsRegularProblem P)
    (src : SampleStochasticSource P Γ ν Ω) {X : Ω → PrimalVec n d} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ primalSet P.domain) :
    Integrable (fun ω ↦ expectedCost P (X ω)) src.prob := by
  simpa [expectedCost_def] using integrable_finsetSum Finset.univ fun i _ ↦
    integrable_expectedNodeCost_of_measurable hA1 hA2 hA3 hReg src hX_meas hX_mem i

private lemma integrable_constr_of_measurable {P : MultiTaskProblem n d G Ξ}
    (hReg : IsRegularProblem P) (hA4 : AssumpA4 P) (src : SampleStochasticSource P Γ ν Ω)
    {X : Ω → PrimalVec n d} (hX_meas : Measurable X) (hX_mem : ∀ ω, X ω ∈ primalSet P.domain)
    (e : DirEdge G) :
    Integrable (fun ω ↦ P.constr e (X ω e.src) (X ω e.dst)) src.prob := by
  have : IsProbabilityMeasure src.prob := src.isProb
  have hcont : Continuous (fun z : pairDomain P.domain ↦ P.constr e z.1.fst z.1.snd) :=
    continuousOn_iff_continuous_domRestrict.mp fun z hz ↦ by
      rw [mem_pairDomain_iff] at hz
      exact (hReg.2.2.2.2 e z.fst hz.1 z.snd hz.2).continuousAt.continuousWithinAt
  have hZ_meas : Measurable (fun ω ↦ (⟨WithLp.toLp 2 (X ω e.src, X ω e.dst),
      ⟨(mem_primalSet_iff.mp (hX_mem ω)) e.src, (mem_primalSet_iff.mp (hX_mem ω)) e.dst⟩⟩ :
      pairDomain P.domain)) :=
    ((WithLp.measurable_toLp 2 _).comp
      (((PiLp.continuous_apply 2 _ e.src).measurable.comp hX_meas).prodMk
        ((PiLp.continuous_apply 2 _ e.dst).measurable.comp hX_meas))).subtype_mk
  refine Integrable.of_bound (hcont.measurable.comp hZ_meas).aestronglyMeasurable
    (P.constrValBound e) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact hA4.2 e _ (hX_mem ω e.src) _ (hX_mem ω e.dst)

private lemma measurable_sampleAvgState {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hReg : IsRegularProblem P)
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC_meas : Measurable (Function.uncurry C.eval))
    (src : SampleStochasticSource P Γ ν Ω) (η δ : ℝ) (T : ℕ) :
    Measurable (sampleAvgState P C src η δ T) := by
  rw [funext (sampleAvgState_def P C src η δ T)]
  exact (measurable_const (a := (T : ℝ)⁻¹)).smul (Finset.measurable_sum (Finset.range T) fun t _ ↦
    measurable_samplePrimalState hA1.1 hA1.2.1 hA1.2.2.1 hReg hC_meas src η δ t)

/-- Expected aggregate cost evaluated at `samplePrimalState` is `src.prob`-integrable. -/
theorem integrable_expectedCost_samplePrimalState {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hReg : IsRegularProblem P)
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC_meas : Measurable (Function.uncurry C.eval))
    (src : SampleStochasticSource P Γ ν Ω) (η δ : ℝ) (t : ℕ) :
    Integrable (fun ω ↦ expectedCost P (samplePrimalState P C src η δ t ω)) src.prob :=
  integrable_expectedCost_of_measurable hA1 hA2 hA3 hReg src
    (measurable_samplePrimalState hA1.1 hA1.2.1 hA1.2.2.1 hReg hC_meas src η δ t)
    (samplePrimalState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ t)

/-- Expected aggregate cost evaluated at the time-averaged state `sampleAvgState` is
`src.prob`-integrable. -/
theorem integrable_expectedCost_sampleAvgState {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hReg : IsRegularProblem P)
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC_meas : Measurable (Function.uncurry C.eval))
    (src : SampleStochasticSource P Γ ν Ω) (η δ : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    Integrable (fun ω ↦ expectedCost P (sampleAvgState P C src η δ T ω)) src.prob :=
  integrable_expectedCost_of_measurable hA1 hA2 hA3 hReg src
    (measurable_sampleAvgState hA1 hReg hC_meas src η δ T)
    (sampleAvgState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ hT)

/-- Pairwise edge constraint evaluated at `samplePrimalState` is `src.prob`-integrable. -/
theorem integrable_constr_samplePrimalState {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hA4 : AssumpA4 P) (hReg : IsRegularProblem P)
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC_meas : Measurable (Function.uncurry C.eval))
    (src : SampleStochasticSource P Γ ν Ω) (η δ : ℝ) (t : ℕ) (e : DirEdge G) :
    Integrable (fun ω ↦ P.constr e (samplePrimalState P C src η δ t ω e.src)
      (samplePrimalState P C src η δ t ω e.dst)) src.prob :=
  integrable_constr_of_measurable hReg hA4 src
    (measurable_samplePrimalState hA1.1 hA1.2.1 hA1.2.2.1 hReg hC_meas src η δ t)
    (samplePrimalState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ t) e

/-- Pairwise edge constraint evaluated at `sampleAvgState` is `src.prob`-integrable. -/
theorem integrable_constr_sampleAvgState {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hA4 : AssumpA4 P) (hReg : IsRegularProblem P)
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC_meas : Measurable (Function.uncurry C.eval))
    (src : SampleStochasticSource P Γ ν Ω) (η δ : ℝ) {T : ℕ} (hT : 1 ≤ T) (e : DirEdge G) :
    Integrable (fun ω ↦ P.constr e (sampleAvgState P C src η δ T ω e.src)
      (sampleAvgState P C src η δ T ω e.dst)) src.prob :=
  integrable_constr_of_measurable hReg hA4 src
    (measurable_sampleAvgState hA1 hReg hC_meas src η δ T)
    (sampleAvgState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ hT) e

private lemma fubini_cost_past_node {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hReg : IsRegularProblem P)
    (src : SampleStochasticSource P Γ ν Ω) (t : ℕ) (i : Fin n)
    {X : Ω → P.domain} (hX_past : Measurable[samplePastSigma src t] X) :
    Integrable (fun ω ↦ P.cost i (X ω).1 (src.sample t i ω)) src.prob ∧
      ∫ ω, P.cost i (X ω).1 (src.sample t i ω) ∂src.prob =
        ∫ ω, expectedNodeCost P i (X ω).1 ∂src.prob := by
  have : IsProbabilityMeasure src.prob := src.isProb
  have : IsProbabilityMeasure (P.sampleLaw i) := hReg.1 i
  have hX_meas : Measurable X := hX_past.mono (samplePastSigma_le src t) le_rfl
  have : IsProbabilityMeasure (src.prob.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have hind : X ⟂ᵢ[src.prob] src.sample t i :=
    indep_of_indep_of_le (indep_sample_samplePastSigma src t i).symm
      (measurable_iff_comap_le.mp hX_past) le_rfl
  have hmap : src.prob.map (fun ω ↦ (X ω, src.sample t i ω)) =
      (src.prob.map X).prod (P.sampleLaw i) := by
    rw [hind.map_prod_eq_prod_map_map hX_meas.aemeasurable (src.sample_meas t i).aemeasurable,
      src.sample_law t i]
  let Φ : P.domain × Ξ i → ℝ := fun p ↦ P.cost i p.1.1 p.2
  have hΦ_meas : Measurable Φ := caratheodory_cost_measurable hReg i
  obtain ⟨x₀, hx₀⟩ := hA1.1
  let M₀ : ℝ := (∫ ξ, |P.cost i x₀ ξ| ∂P.sampleLaw i) +
    (2 * P.objectiveBound i) * (2 * (R / Real.sqrt n))
  have hslice_bound (u : P.domain) : ∫ ξ, |P.cost i u.1 ξ| ∂P.sampleLaw i ≤ M₀ := by
    have hix₀ := (hReg.2.1 i x₀ hx₀).2; have hiu := (hReg.2.1 i u.1 u.2).2
    have hgu_int := integrable_of_sq_integrable_local (hReg.2.2.2.1 i u.1 u.2).norm
      (hA3.2.1 i u.1 u.2).1
    have hgx₀_int := integrable_of_sq_integrable_local (hReg.2.2.2.1 i x₀ hx₀).norm
      (hA3.2.1 i x₀ hx₀).1
    have hgu := integral_sq_bound_local (hReg.2.2.2.1 i u.1 u.2).norm (hA3.2.1 i u.1 u.2).1
      (hA3.1 i).le (hA3.2.1 i u.1 u.2).2
    have hgx₀ := integral_sq_bound_local (hReg.2.2.2.1 i x₀ hx₀).norm (hA3.2.1 i x₀ hx₀).1
      (hA3.1 i).le (hA3.2.1 i x₀ hx₀).2
    have hnorm : ‖u.1 - x₀‖ ≤ 2 * (R / Real.sqrt n) := calc
      ‖u.1 - x₀‖ ≤ ‖u.1‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ R / Real.sqrt n + R / Real.sqrt n :=
          add_le_add (hA1.2.2.2.2 u.1 u.2) (hA1.2.2.2.2 x₀ hx₀)
      _ = 2 * (R / Real.sqrt n) := by ring
    have hg_sum : Integrable (fun ξ ↦ ‖gradient (fun z ↦ P.cost i z ξ) u.1‖ +
        ‖gradient (fun z ↦ P.cost i z ξ) x₀‖) (P.sampleLaw i) := by
      simpa [Pi.add_def] using hgu_int.add hgx₀_int
    have hrhs_int : Integrable (fun ξ ↦ |P.cost i x₀ ξ| +
        (‖gradient (fun z ↦ P.cost i z ξ) u.1‖ + ‖gradient (fun z ↦ P.cost i z ξ) x₀‖) *
          (2 * (R / Real.sqrt n))) (P.sampleLaw i) := by
      simpa [Pi.add_def] using hix₀.abs.add (hg_sum.mul_const _)
    have hmono : ∫ ξ, |P.cost i u.1 ξ| ∂P.sampleLaw i ≤
        ∫ ξ, (|P.cost i x₀ ξ| + (‖gradient (fun z ↦ P.cost i z ξ) u.1‖ +
          ‖gradient (fun z ↦ P.cost i z ξ) x₀‖) * (2 * (R / Real.sqrt n))) ∂P.sampleLaw i := by
      refine integral_mono hiu.abs hrhs_int fun ξ ↦ ?_
      have hdiff := abs_cost_sub_le hA2 hReg u.2 hx₀ ξ
      have hgnn : 0 ≤ ‖gradient (fun z ↦ P.cost i z ξ) u.1‖ +
          ‖gradient (fun z ↦ P.cost i z ξ) x₀‖ := by positivity
      have hmul := mul_le_mul_of_nonneg_left hnorm hgnn
      have htri : |P.cost i u.1 ξ| ≤ |P.cost i x₀ ξ| + |P.cost i u.1 ξ - P.cost i x₀ ξ| := by
        simpa [sub_add_cancel] using abs_add_le (P.cost i x₀ ξ) (P.cost i u.1 ξ - P.cost i x₀ ξ)
      linarith
    rw [integral_add hix₀.abs (hg_sum.mul_const _), integral_mul_const,
      integral_add hgu_int hgx₀_int] at hmono
    have hprod := mul_le_mul_of_nonneg_right (by linarith :
        (∫ ξ, ‖gradient (fun z ↦ P.cost i z ξ) u.1‖ ∂P.sampleLaw i +
          ∫ ξ, ‖gradient (fun z ↦ P.cost i z ξ) x₀‖ ∂P.sampleLaw i) ≤ 2 * P.objectiveBound i)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (div_nonneg hA1.2.2.2.1.le (Real.sqrt_nonneg (n : ℝ))))
    linarith
  have hΦ_int : Integrable Φ ((src.prob.map X).prod (P.sampleLaw i)) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have hlin : ∫⁻ p, ‖Φ p‖ₑ ∂((src.prob.map X).prod (P.sampleLaw i)) ≤ ENNReal.ofReal M₀ := by
      rw [lintegral_prod _ hΦ_meas.eNorm.aemeasurable]
      calc ∫⁻ u : P.domain, ∫⁻ ξ : Ξ i, ‖Φ (u, ξ)‖ₑ ∂P.sampleLaw i ∂(src.prob.map X)
          ≤ ∫⁻ _ : P.domain, ENNReal.ofReal M₀ ∂(src.prob.map X) := lintegral_mono fun u ↦ by
            have heq : (fun ξ ↦ ‖Φ (u, ξ)‖ₑ) = fun ξ ↦ ENNReal.ofReal |P.cost i u.1 ξ| :=
              funext fun ξ ↦ by simp [Φ, Real.eNorm_eq_ofReal_abs]
            rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hReg.2.1 i u.1 u.2).2.abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hslice_bound u)
        _ = ENNReal.ofReal M₀ := by simp
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  have hω_int : Integrable (fun ω ↦ Φ (X ω, src.sample t i ω)) src.prob := by
    have h := hΦ_int; rw [← hmap] at h
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      (hX_meas.prodMk (src.sample_meas t i)).aemeasurable).mp h
  refine ⟨hω_int, ?_⟩
  rw [← integral_map (hX_meas.prodMk (src.sample_meas t i)).aemeasurable
      hΦ_meas.aestronglyMeasurable, hmap, integral_prod Φ hΦ_int,
    integral_map hX_meas.aemeasurable hΦ_int.integral_prod_left.aestronglyMeasurable]
  rfl

/-- Fubini / independence identity: expected sum of local sample costs at `samplePrimalState`
equals the expectation of the population aggregate cost `expectedCost`. -/
theorem integral_sum_cost_samplePrimalState_eq {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hReg : IsRegularProblem P)
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC_meas : Measurable (Function.uncurry C.eval))
    (src : SampleStochasticSource P Γ ν Ω) (η δ : ℝ) (t : ℕ) :
    ∫ ω, (∑ i : Fin n, P.cost i (samplePrimalState P C src η δ t ω i)
        (src.sample t i ω)) ∂src.prob =
      ∫ ω, expectedCost P (samplePrimalState P C src η δ t ω) ∂src.prob := by
  have hp_past := measurable_samplePrimalState_past hA1.1 hA1.2.1 hA1.2.2.1 hReg hC_meas src η δ t
  have hmem := samplePrimalState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ t
  have hX (i : Fin n) : Measurable[samplePastSigma src t]
      (fun ω ↦ (⟨samplePrimalState P C src η δ t ω i, hmem ω i⟩ : P.domain)) :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp hp_past).subtype_mk
  have hnode (i : Fin n) := fubini_cost_past_node hA1 hA2 hA3 hReg src t i (hX i)
  have hint_exp (i : Fin n) := integrable_expectedNodeCost_of_measurable hA1 hA2 hA3 hReg src
    (measurable_samplePrimalState hA1.1 hA1.2.1 hA1.2.2.1 hReg hC_meas src η δ t) hmem i
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hnode i).1]
  simp_rw [fun i ↦ (hnode i).2]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_exp i]
  simp [expectedCost_def]

private lemma integrable_modLagrangian_primal {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P)
    (hReg : IsRegularProblem P) {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC_meas : Measurable (Function.uncurry C.eval))
    (src : SampleStochasticSource P Γ ν Ω) (η δ : ℝ) (lam : DualVec G) (t : ℕ) :
    Integrable (fun ω ↦ modLagrangian P δ η (fun i ↦ src.sample t i ω)
      (samplePrimalState P C src η δ t ω) lam) src.prob := by
  have _ := src.isProb
  have hp_past := measurable_samplePrimalState_past hA1.1 hA1.2.1 hA1.2.2.1 hReg hC_meas src η δ t
  have hmem := samplePrimalState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ t
  have hcost (i : Fin n) :
      Integrable (fun ω ↦ P.cost i (samplePrimalState P C src η δ t ω i)
        (src.sample t i ω)) src.prob :=
    (fubini_cost_past_node hA1 hA2 hA3 hReg src t i
      (X := fun ω ↦ (⟨samplePrimalState P C src η δ t ω i, hmem ω i⟩ : P.domain))
      (((PiLp.continuous_apply 2 _ i).measurable.comp hp_past).subtype_mk)).1
  have hcon (e : DirEdge G) :
      Integrable (fun ω ↦ lam e * P.constr e (samplePrimalState P C src η δ t ω e.src)
        (samplePrimalState P C src η δ t ω e.dst) - (δ * η / 2) * lam e ^ 2) src.prob :=
    ((integrable_constr_samplePrimalState hA1 hA4 hReg hC_meas src η δ t e).const_mul _).sub
      (integrable_const _)
  simpa [modLagrangian_def, Pi.add_def] using
    (integrable_finsetSum Finset.univ fun i _ ↦ hcost i).add
      (integrable_finsetSum Finset.univ fun e _ ↦ hcon e)

private lemma integrable_modLagrangian_dual {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hA1 : AssumpA1 P R) (hReg : IsRegularProblem P)
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC_meas : Measurable (Function.uncurry C.eval))
    (src : SampleStochasticSource P Γ ν Ω) (η δ : ℝ)
    {x : PrimalVec n d} (hx : x ∈ primalSet P.domain) (t : ℕ) :
    Integrable (fun ω ↦ modLagrangian P δ η (fun i ↦ src.sample t i ω) x
      (sampleDualState P C src η δ t ω)) src.prob := by
  have _ := src.isProb
  have hcost (i : Fin n) : Integrable (fun ω ↦ P.cost i (x i) (src.sample t i ω)) src.prob := by
    have hi := (hReg.2.1 i (x i) (hx i)).2
    rw [← src.sample_law t i] at hi
    exact (integrable_map_measure (hReg.2.1 i (x i) (hx i)).1.aestronglyMeasurable
      (src.sample_meas t i).aemeasurable).mp hi
  have hl_L2 := memLp_sampleDualState hA1 hReg hC_meas src η δ t
  have hl_sq : Integrable (fun ω ↦ ‖sampleDualState P C src η δ t ω‖ ^ 2) src.prob :=
    (memLp_two_iff_integrable_sq_norm hl_L2.aestronglyMeasurable).mp hl_L2
  have hl_L1 : Integrable (sampleDualState P C src η δ t) src.prob := hl_L2.integrable one_le_two
  have hcon (e : DirEdge G) :
      Integrable (fun ω ↦ sampleDualState P C src η δ t ω e * P.constr e (x e.src) (x e.dst) -
        (δ * η / 2) * sampleDualState P C src η δ t ω e ^ 2) src.prob := by
    have he_meas := (PiLp.continuous_apply 2 _ e).measurable.comp
      (measurable_sampleDualState hA1.1 hA1.2.1 hA1.2.2.1 hReg hC_meas src η δ t)
    have he_int : Integrable (fun ω ↦ sampleDualState P C src η δ t ω e) src.prob :=
      Integrable.mono' hl_L1.norm he_meas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ PiLp.norm_apply_le (sampleDualState P C src η δ t ω) e)
    have he_sq_int : Integrable (fun ω ↦ sampleDualState P C src η δ t ω e ^ 2) src.prob :=
      Integrable.mono' hl_sq (he_meas.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _)
            (PiLp.norm_apply_le (sampleDualState P C src η δ t ω) e) 2)
    exact (he_int.mul_const _).sub (he_sq_int.const_mul _)
  simpa [modLagrangian_def, Pi.add_def] using
    (integrable_finsetSum Finset.univ fun i _ ↦ hcost i).add
      (integrable_finsetSum Finset.univ fun e _ ↦ hcon e)

end IntegrabilityAndFubini

/-! ### 2. Lemma 1: Saddle-Point Bound -/

section Lemma1

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ} {Ω : Type*} [MeasurableSpace Ω]

private lemma saddle_pointwise_step_bound {P : MultiTaskProblem n d G Ξ} {R : ℝ}
    (hSymm : IsSymmetricConstr P) (hReg : IsRegularProblem P) (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (src : SampleStochasticSource P Γ ν Ω)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) {x : PrimalVec n d} (hx : x ∈ primalSet P.domain)
    {lam : DualVec G} (hlam : lam ∈ DualNonneg G) (C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ)
    (t : ℕ) (ω : Ω) :
    modLagrangian P δ η (fun i ↦ src.sample t i ω) (samplePrimalState P C src η δ t ω) lam -
        modLagrangian P δ η (fun i ↦ src.sample t i ω) x (sampleDualState P C src η δ t ω) ≤
      (1 / (2 * η)) * (‖lam - sampleDualState P C src η δ t ω‖ ^ 2 -
          ‖lam - sampleDualState P C src η δ (t + 1) ω‖ ^ 2) +
        (1 / (2 * η)) * (‖x - sampleRawState P C src η δ t ω‖ ^ 2 -
          ‖x - sampleRawState P C src η δ (t + 1) ω‖ ^ 2) +
        (1 / (2 * η)) * ‖samplePrimalState P C src η δ t ω - sampleRawState P C src η δ t ω‖ ^ 2 +
        (η / 2) * ‖dualGradL P δ η (samplePrimalState P C src η δ t ω)
          (sampleDualState P C src η δ t ω)‖ ^ 2 +
        η * ‖primalGradL P (fun i ↦ src.sample t i ω) (samplePrimalState P C src η δ t ω)
          (sampleDualState P C src η δ t ω)‖ ^ 2 := by
  let r := sampleRawState P C src η δ; let p := samplePrimalState P C src η δ
  let l := sampleDualState P C src η δ; let ξ := fun i ↦ src.sample t i ω
  let gx := primalGradL P ξ (p t ω) (l t ω); let gl := dualGradL P δ η (p t ω) (l t ω)
  have hp_mem : p t ω ∈ primalSet P.domain :=
    samplePrimalState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ t ω
  have hl_mem : l t ω ∈ DualNonneg G := sampleDualState_mem P C src η δ t ω
  have h2η : 0 < 2 * η := by positivity
  have hprimal_step : ⟪gx, r t ω - x⟫_ℝ ≤
      (1 / (2 * η)) * (‖x - r t ω‖ ^ 2 - ‖x - r (t + 1) ω‖ ^ 2) + (η / 2) * ‖gx‖ ^ 2 := by
    have hsym_eq : primalGradLSymm P ξ (p t ω) (l t ω) = gx :=
      primalGradLSymm_eq_primalGradL hSymm ξ (p t ω) (sampleDualState_symm hSymm C src η δ t ω)
    have hr1 : r (t + 1) ω = Optimization.metricProj (primalSet P.domain) (r t ω - η • gx) := by
      dsimp only [r]; rw [sampleRawState_succ]
      exact congrArg _ (congrArg _ (congrArg (η • ·) hsym_eq))
    have hproj := fact1_proj_bound_sq (y := r t ω - η • gx) hx
    rw [← hr1, show x - (r t ω - η • gx) = (x - r t ω) + η • gx by abel, norm_add_sq_real,
      inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow,
      show ⟪x - r t ω, gx⟫_ℝ = -⟪gx, r t ω - x⟫_ℝ by
        rw [real_inner_comm, ← inner_neg_right, neg_sub]] at hproj
    rw [← mul_le_mul_iff_right₀ h2η]
    have hmul : ((1 / (2 * η)) * (‖x - r t ω‖ ^ 2 - ‖x - r (t + 1) ω‖ ^ 2) +
        (η / 2) * ‖gx‖ ^ 2) * (2 * η) =
        (‖x - r t ω‖ ^ 2 - ‖x - r (t + 1) ω‖ ^ 2) + η ^ 2 * ‖gx‖ ^ 2 := by field_simp [hη.ne']
    linarith
  have hdual_step : ⟪gl, lam - l t ω⟫_ℝ ≤
      (1 / (2 * η)) * (‖lam - l t ω‖ ^ 2 - ‖lam - l (t + 1) ω‖ ^ 2) + (η / 2) * ‖gl‖ ^ 2 := by
    have hl1 : l (t + 1) ω = Optimization.metricProj (DualNonneg G) (l t ω + η • gl) := by
      dsimp only [l]; rw [sampleDualState_succ, metricProj_dualNonneg]
    have hproj := fact1_proj_bound_sq (y := l t ω + η • gl) hlam
    rw [← hl1, show lam - (l t ω + η • gl) = (lam - l t ω) - η • gl by abel,
      norm_sub_sq_real (lam - l t ω) (η • gl), inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hη, mul_pow, real_inner_comm gl (lam - l t ω)] at hproj
    rw [← mul_le_mul_iff_right₀ h2η]
    have hmul : ((1 / (2 * η)) * (‖lam - l t ω‖ ^ 2 - ‖lam - l (t + 1) ω‖ ^ 2) +
        (η / 2) * ‖gl‖ ^ 2) * (2 * η) =
        (‖lam - l t ω‖ ^ 2 - ‖lam - l (t + 1) ω‖ ^ 2) + η ^ 2 * ‖gl‖ ^ 2 := by field_simp [hη.ne']
    linarith
  have hgrad_p := hasGradientAt_modLagrangian_primal hReg δ η ξ hp_mem (l t ω)
  have hp_tan := local_convexOn_inner_gradient_sub_le
    (convexOn_modLagrangian_primal hA1.2.2.1 hA2 δ η ξ hl_mem) hp_mem hx hgrad_p.differentiableAt
  rw [hgrad_p.gradient] at hp_tan
  have hp_diff : modLagrangian P δ η ξ (p t ω) (l t ω) - modLagrangian P δ η ξ x (l t ω) ≤
      ⟪gx, p t ω - x⟫_ℝ := by
    rw [show ⟪gx, p t ω - x⟫_ℝ = -⟪gx, x - p t ω⟫_ℝ by rw [← inner_neg_right, neg_sub]]; linarith
  have hd_diff : modLagrangian P δ η ξ (p t ω) lam - modLagrangian P δ η ξ (p t ω) (l t ω) ≤
      ⟪gl, lam - l t ω⟫_ℝ := by
    have hid : (modLagrangian P δ η ξ (p t ω) lam - modLagrangian P δ η ξ (p t ω) (l t ω)) -
        ⟪gl, lam - l t ω⟫_ℝ = -(δ * η / 2) * ‖lam - l t ω‖ ^ 2 := by
      dsimp only [gl]
      rw [modLagrangian_eq_inner, modLagrangian_eq_inner, dualGradL_def, inner_sub_left,
        real_inner_smul_left, real_inner_comm (lam - l t ω) (constrVec P (p t ω)),
        inner_sub_left lam (l t ω) (constrVec P (p t ω)), inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm lam (l t ω), norm_sub_sq_real]
      ring
    have hq : 0 ≤ (δ * η / 2) * ‖lam - l t ω‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hδ hη.le) (by norm_num)) (sq_nonneg _)
    linarith
  have hyoung : ⟪gx, p t ω - r t ω⟫_ℝ ≤
      (η / 2) * ‖gx‖ ^ 2 + (1 / (2 * η)) * ‖p t ω - r t ω‖ ^ 2 := by
    have hcs := real_inner_le_norm gx (p t ω - r t ω)
    rw [← mul_le_mul_iff_right₀ h2η]
    have hmul : ((η / 2) * ‖gx‖ ^ 2 + (1 / (2 * η)) * ‖p t ω - r t ω‖ ^ 2) * (2 * η) =
        η ^ 2 * ‖gx‖ ^ 2 + ‖p t ω - r t ω‖ ^ 2 := by field_simp [hη.ne']
    linarith [mul_le_mul_of_nonneg_right hcs h2η.le, sq_nonneg (η * ‖gx‖ - ‖p t ω - r t ω‖),
      show 2 * η * (‖gx‖ * ‖p t ω - r t ω‖) ≤ η ^ 2 * ‖gx‖ ^ 2 + ‖p t ω - r t ω‖ ^ 2 by
        nlinarith [sq_nonneg (η * ‖gx‖ - ‖p t ω - r t ω‖)]]
  have hsplit : ⟪gx, p t ω - x⟫_ℝ = ⟪gx, r t ω - x⟫_ℝ + ⟪gx, p t ω - r t ω⟫_ℝ := by
    rw [← inner_add_right, show (r t ω - x) + (p t ω - r t ω) = p t ω - x by abel]
  linarith

/-- Saddle-point regret bound for the regularized modified Lagrangian along Algorithm 1 iterates. -/
theorem lemma1_sample_saddle_bound {P : MultiTaskProblem n d G Ξ} {R ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hSymm : IsSymmetricConstr P)
    (hReg : IsRegularProblem P) (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hA4 : AssumpA4 P) (hC : IsCompressionOp ν ωc C) (src : SampleStochasticSource P Γ ν Ω)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) {x : PrimalVec n d} (hx : x ∈ primalSet P.domain)
    {lam : DualVec G} (hlam : lam ∈ DualNonneg G) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, (modLagrangian P δ η (fun i ↦ src.sample t i ω)
        (samplePrimalState P C src η δ t ω) lam -
      modLagrangian P δ η (fun i ↦ src.sample t i ω) x
        (sampleDualState P C src η δ t ω)) ∂src.prob ≤
      (1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2) +
      η * (T : ℝ) * ((1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P) +
      (1 / (2 * η)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖samplePrimalState P C src η δ t ω - sampleRawState P C src η δ t ω‖ ^ 2 ∂src.prob +
      η * ((1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 + δ ^ 2 * η ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖sampleDualState P C src η δ t ω‖ ^ 2 ∂src.prob := by
  have : IsProbabilityMeasure src.prob := src.isProb
  let r := sampleRawState P C src η δ; let p := samplePrimalState P C src η δ
  let l := sampleDualState P C src η δ
  let diff (t : ℕ) (ω : Ω) : ℝ :=
    modLagrangian P δ η (fun i ↦ src.sample t i ω) (p t ω) lam -
      modLagrangian P δ η (fun i ↦ src.sample t i ω) x (l t ω)
  have hdiff_int (t : ℕ) : Integrable (diff t) src.prob :=
    (integrable_modLagrangian_primal hA1 hA2 hA3 hA4 hReg hC.2.2.2.1 src η δ lam t).sub
      (integrable_modLagrangian_dual hA1 hReg hC.2.2.2.1 src η δ hx t)
  have hpr_int (t : ℕ) : Integrable (fun ω ↦ ‖p t ω - r t ω‖ ^ 2) src.prob :=
    (memLp_two_iff_integrable_sq_norm
      ((memLp_samplePrimalState hA1 hReg hC.2.2.2.1 src η δ t).sub
        (memLp_sampleRawState hA1 hReg hC.2.2.2.1 src η δ t)).aestronglyMeasurable).mp
      ((memLp_samplePrimalState hA1 hReg hC.2.2.2.1 src η δ t).sub
        (memLp_sampleRawState hA1 hReg hC.2.2.2.1 src η δ t))
  have hgl_int (t : ℕ) :
      Integrable (fun ω ↦ ‖dualGradL P δ η (p t ω) (l t ω)‖ ^ 2) src.prob :=
    (memLp_two_iff_integrable_sq_norm
      (memLp_sampleDualGradL hA1 hReg hC.2.2.2.1 src η δ t).aestronglyMeasurable).mp
      (memLp_sampleDualGradL hA1 hReg hC.2.2.2.1 src η δ t)
  have hgx_int (t : ℕ) :
      Integrable (fun ω ↦ ‖primalGradL P (fun i ↦ src.sample t i ω) (p t ω) (l t ω)‖ ^ 2)
        src.prob :=
    (memLp_two_iff_integrable_sq_norm
      (memLp_samplePrimalGradL hA1 hA3 hReg hC.2.2.2.1 src η δ t).aestronglyMeasurable).mp
      (memLp_samplePrimalGradL hA1 hA3 hReg hC.2.2.2.1 src η δ t)
  let f1 : Ω → ℝ := fun _ ↦ (1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2)
  let f2 : Ω → ℝ := fun ω ↦ (1 / (2 * η)) * ∑ t ∈ Finset.range T, ‖p t ω - r t ω‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦ (η / 2) * ∑ t ∈ Finset.range T, ‖dualGradL P δ η (p t ω) (l t ω)‖ ^ 2
  let f4 : Ω → ℝ := fun ω ↦ η * ∑ t ∈ Finset.range T,
    ‖primalGradL P (fun i ↦ src.sample t i ω) (p t ω) (l t ω)‖ ^ 2
  have hsum_pt (ω : Ω) : ∑ t ∈ Finset.range T, diff t ω ≤ f1 ω + f2 ω + f3 ω + f4 ω := by
    have hstep := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦
      saddle_pointwise_step_bound hSymm hReg hA1 hA2 src hη hδ hx hlam C t ω
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
    have htele_l : ∑ t ∈ Finset.range T, (‖lam - l t ω‖ ^ 2 - ‖lam - l (t + 1) ω‖ ^ 2) ≤
        ‖lam‖ ^ 2 := by
      rw [Finset.sum_range_sub' (fun t ↦ ‖lam - l t ω‖ ^ 2) T, show l 0 ω = 0 from rfl, sub_zero]
      linarith [sq_nonneg ‖lam - l T ω‖]
    have htele_x : ∑ t ∈ Finset.range T, (‖x - r t ω‖ ^ 2 - ‖x - r (t + 1) ω‖ ^ 2) ≤
        4 * R ^ 2 := by
      rw [Finset.sum_range_sub' (fun t ↦ ‖x - r t ω‖ ^ 2) T]
      have hnorm : ‖x - r 0 ω‖ ≤ 2 * R := calc
        ‖x - r 0 ω‖ ≤ ‖x‖ + ‖r 0 ω‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (norm_primalVec_le hA1 hx)
            (norm_primalVec_le hA1 (sampleRawState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ 0 ω))
        _ = 2 * R := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      linarith [sq_nonneg ‖x - r T ω‖]
    have hc : 0 ≤ (1 / (2 * η)) := by positivity
    dsimp only [f1, f2, f3, f4]
    linarith [mul_le_mul_of_nonneg_left htele_l hc, mul_le_mul_of_nonneg_left htele_x hc]
  have hf1 : Integrable f1 src.prob := integrable_const _
  have hf2 : Integrable f2 src.prob := (integrable_finsetSum _ fun t _ ↦ hpr_int t).const_mul _
  have hf3 : Integrable f3 src.prob := (integrable_finsetSum _ fun t _ ↦ hgl_int t).const_mul _
  have hf4 : Integrable f4 src.prob := (integrable_finsetSum _ fun t _ ↦ hgx_int t).const_mul _
  have hf12 : Integrable (fun ω ↦ f1 ω + f2 ω) src.prob := by simpa [Pi.add_def] using hf1.add hf2
  have hf123 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) src.prob := by
    simpa [Pi.add_def] using hf12.add hf3
  have hrhs_int : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω) src.prob := by
    simpa [Pi.add_def] using hf123.add hf4
  have hint := integral_mono (integrable_finsetSum _ fun t _ ↦ hdiff_int t) hrhs_int hsum_pt
  rw [integral_finsetSum _ fun t _ ↦ hdiff_int t, integral_add hf123 hf4, integral_add hf12 hf3,
    integral_add hf1 hf2] at hint
  dsimp only [f1, f2, f3, f4] at hint
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun t _ ↦ hpr_int t,
    integral_finsetSum _ fun t _ ↦ hgl_int t, integral_finsetSum _ fun t _ ↦ hgx_int t] at hint
  have hgl_bound : (η / 2) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖dualGradL P δ η (p t ω) (l t ω)‖ ^ 2 ∂src.prob ≤
      η * (T : ℝ) * constrValNormSq P +
        η * (δ ^ 2 * η ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob := by
    have hb := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦
      fact2_dual_grad_bound hA1 hA4 hReg hC.2.2.2.1 src η δ t
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hb
    have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ η / 2)
    linarith
  have hgx_bound : η * ∑ t ∈ Finset.range T,
        ∫ ω, ‖primalGradL P (fun i ↦ src.sample t i ω) (p t ω) (l t ω)‖ ^ 2 ∂src.prob ≤
      η * (T : ℝ) * ((1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P) +
        η * ((1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob := by
    have hb := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦
      fact2_primal_grad_bound hReg hA1 hA3 hC.2.2.2.1 src η δ t
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum] at hb
    have := mul_le_mul_of_nonneg_left hb hη.le
    linarith
  linarith

end Lemma1

/-! ### 3. Geometric Error Summation and Quadratic `δ` Interval Helpers -/

section SampleConvergenceHelpers

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ} {Ω : Type*} [MeasurableSpace Ω]

private lemma geom_sum_one_sub_half_le {ωc : ℝ} (hω0 : 0 < ωc) (hω1 : ωc < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 - ωc / 2) ^ k ≤ 2 / ωc := by
  rw [geom_sum_eq (by linarith : (1 - ωc / 2 : ℝ) ≠ 1)]
  have hden : 0 < ωc / 2 := by positivity
  have hr_pow : 0 ≤ (1 - ωc / 2 : ℝ) ^ M := pow_nonneg (by linarith) M
  rw [show ((1 - ωc / 2) ^ M - 1) / (1 - ωc / 2 - 1) = (1 - (1 - ωc / 2) ^ M) / (ωc / 2) by
    field_simp [hω0.ne']; ring, show (2 / ωc : ℝ) = 1 / (ωc / 2) by field_simp [hω0.ne']]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

private lemma double_sum_geom_swap (r : ℝ) (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, r ^ k * f (t - 1 - k) =
      ∑ j ∈ Finset.range T, (∑ k ∈ Finset.range (T - 1 - j), r ^ k) * f j := by
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_mul,
      add_zero]
    have hsplit : ∑ k ∈ Finset.range m, r ^ k * f (m - 1 - k) =
        ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * f j := by
      refine Finset.sum_bij (fun k _ ↦ m - 1 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
        (fun j hj ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_range] at hk ⊢; omega
      · rw [Finset.mem_range] at hk₁ hk₂; omega
      · rw [Finset.mem_range] at hj; exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · rw [Finset.mem_range] at hk; rw [show m - 1 - (m - 1 - k) = k by omega]
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show m - j = (m - 1 - j) + 1 by omega, Finset.sum_range_succ, add_mul, add_comm]

/-- Double-sum geometric contraction bound combining `lemma2_sample_error_bound`, geometric
truncation `∑ k < T - 1 - j, (1 - ωc / 2) ^ k ≤ 2 / ωc`, `fact2_primal_grad_bound`, and
`1 + 2 / ωc ^ 2 ≤ 4 / ωc ^ 2`. -/
theorem sample_error_sum_bound {P : MultiTaskProblem n d G Ξ} {R ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (hReg : IsRegularProblem P) (hA1 : AssumpA1 P R) (hA3 : AssumpA3 P)
    (hSymm : IsSymmetricConstr P) (src : SampleStochasticSource P Γ ν Ω)
    {η : ℝ} (hη : 0 < η) (δ : ℝ) (T : ℕ) :
    (1 / (2 * η)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖samplePrimalState P C src η δ t ω - sampleRawState P C src η δ t ω‖ ^ 2 ∂src.prob ≤
      (2 * η / ωc ^ 2) * (T : ℝ) * ((1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P) +
      (2 * η / ωc ^ 2) * ((1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖sampleDualState P C src η δ t ω‖ ^ 2 ∂src.prob := by
  let Gint (s : ℕ) : ℝ := ∫ ω, ‖primalGradL P (fun i ↦ src.sample s i ω)
    (samplePrimalState P C src η δ s ω) (sampleDualState P C src η δ s ω)‖ ^ 2 ∂src.prob
  have hGint_nn (s : ℕ) : 0 ≤ Gint s := integral_nonneg fun _ ↦ sq_nonneg _
  have hlem2 := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦
    lemma2_sample_error_bound hC hReg hA1 hA3 hSymm src η δ t
  simp_rw [← Finset.mul_sum] at hlem2
  rw [double_sum_geom_swap (1 - ωc / 2) Gint T] at hlem2
  have hgeom : ∑ j ∈ Finset.range T, (∑ k ∈ Finset.range (T - 1 - j), (1 - ωc / 2) ^ k) * Gint j ≤
      (2 / ωc) * ∑ j ∈ Finset.range T, Gint j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (geom_sum_one_sub_half_le hC.2.1 hC.2.2.1 (T - 1 - j))
        (hGint_nn j)
  have h1 : (1 / (2 * η)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖samplePrimalState P C src η δ t ω - sampleRawState P C src η δ t ω‖ ^ 2 ∂src.prob ≤
      (2 * η / ωc ^ 2) * ∑ j ∈ Finset.range T, Gint j := by
    have hmul := mul_le_mul_of_nonneg_left
      (hlem2.trans (mul_le_mul_of_nonneg_left hgeom (by positivity [hC.2.1])))
      (by positivity : 0 ≤ 1 / (2 * η))
    exact hmul.trans_eq (by field_simp [hη.ne', hC.2.1.ne'])
  have hGsum : ∑ j ∈ Finset.range T, Gint j ≤
      (T : ℝ) * ((1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P) +
      (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 *
        ∑ t ∈ Finset.range T, ∫ ω, ‖sampleDualState P C src η δ t ω‖ ^ 2 ∂src.prob := by
    have hb := Finset.sum_le_sum (s := Finset.range T) fun j _ ↦
      fact2_primal_grad_bound hReg hA1 hA3 hC.2.2.2.1 src η δ j
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum] at hb
    exact hb.trans_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_left hGsum (by positivity [hC.2.1] : 0 ≤ 2 * η / ωc ^ 2)
  linarith [h1.trans h2]

/-- Quadratic `δ` interval bounds: for `0 < ωc`, `0 < η`,
`64 * η ^ 2 * (1 + m) * Gtilde ^ 2 / ωc ^ 2 ≤ 1`, and `δ` in the closed quadratic interval,
deduce `0 ≤ δ`, `δ * η ^ 2 ≤ 1 / 2`, and
`(4 / ωc ^ 2) * (1 + m) * Gtilde ^ 2 + δ ^ 2 * η ^ 2 - δ / 2 ≤ 0`. -/
theorem delta_quadratic_interval_bounds {m : ℕ} {ωc η Gtilde δ : ℝ} (hω0 : 0 < ωc)
    (hη : 0 < η) (hD : 64 * η ^ 2 * (1 + (m : ℝ)) * Gtilde ^ 2 / ωc ^ 2 ≤ 1)
    (hδ_lo : (1 - Real.sqrt (1 - 64 * η ^ 2 * (1 + (m : ℝ)) * Gtilde ^ 2 / ωc ^ 2)) /
      (4 * η ^ 2) ≤ δ)
    (hδ_hi : δ ≤ (1 + Real.sqrt (1 - 64 * η ^ 2 * (1 + (m : ℝ)) * Gtilde ^ 2 / ωc ^ 2)) /
      (4 * η ^ 2)) :
    0 ≤ δ ∧ δ * η ^ 2 ≤ 1 / 2 ∧
      (4 / ωc ^ 2) * (1 + (m : ℝ)) * Gtilde ^ 2 + δ ^ 2 * η ^ 2 - δ / 2 ≤ 0 := by
  set D : ℝ := 1 - 64 * η ^ 2 * (1 + (m : ℝ)) * Gtilde ^ 2 / ωc ^ 2
  have hD_nn : 0 ≤ D := sub_nonneg.mpr hD
  have hm_nn : 0 ≤ 64 * η ^ 2 * (1 + (m : ℝ)) * Gtilde ^ 2 / ωc ^ 2 := by positivity
  have hsqrt_le_one : Real.sqrt D ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hden : 0 < 4 * η ^ 2 := by positivity
  have hδ0 : 0 ≤ δ := (div_nonneg (sub_nonneg.mpr hsqrt_le_one) hden.le).trans hδ_lo
  have hδη2 : δ * η ^ 2 ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * η ^ 2) :=
      hδ_hi.trans ((div_le_div_of_nonneg_right (show 1 + Real.sqrt D ≤ 2 by linarith)
        hden.le).trans_eq (by field_simp [hη.ne']; ring))
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg η)
    linarith [show 1 / (2 * η ^ 2) * η ^ 2 = 1 / 2 by field_simp [hη.ne']]
  have hquad : (4 / ωc ^ 2) * (1 + (m : ℝ)) * Gtilde ^ 2 + δ ^ 2 * η ^ 2 - δ / 2 ≤ 0 := by
    have hlo' : -Real.sqrt D ≤ 4 * η ^ 2 * δ - 1 := by
      have := mul_le_mul_of_nonneg_left hδ_lo hden.le
      rw [mul_div_cancel₀ _ hden.ne'] at this; linarith
    have hhi' : 4 * η ^ 2 * δ - 1 ≤ Real.sqrt D := by
      have := mul_le_mul_of_nonneg_left hδ_hi hden.le
      rw [mul_div_cancel₀ _ hden.ne'] at this; linarith
    have hsq : (4 * η ^ 2 * δ - 1) ^ 2 ≤ D := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hlo', hhi'⟩) 2
      rwa [sq_abs, Real.sq_sqrt hD_nn] at hpow
    have hid : 16 * η ^ 2 *
        ((4 / ωc ^ 2) * (1 + (m : ℝ)) * Gtilde ^ 2 + δ ^ 2 * η ^ 2 - δ / 2) =
        (4 * η ^ 2 * δ - 1) ^ 2 - D := by
      dsimp only [D]; field_simp [hω0.ne']; ring
    have h16_pos : 0 < 16 * η ^ 2 := by positivity
    nlinarith
  exact ⟨hδ0, hδη2, hquad⟩

end SampleConvergenceHelpers

/-! ### 4. Theorem 1 (`\eqref{eq:thm_1}`, `\eqref{eq:thm_2}`) -/

section Theorem1

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ} {Ω : Type*} [MeasurableSpace Ω]

private lemma one_add_two_div_sq_le_four_div_sq {ωc : ℝ} (hω0 : 0 < ωc) (hω1 : ωc < 1) :
    1 + 2 / ωc ^ 2 ≤ 4 / ωc ^ 2 := by
  rw [show (4 / ωc ^ 2 : ℝ) = 2 / ωc ^ 2 + 2 / ωc ^ 2 by ring]
  linarith [(le_div_iff₀ (sq_pos_of_pos hω0)).mpr (by nlinarith : 1 * ωc ^ 2 ≤ 2)]

private lemma sample_proof_9_ineq {P : MultiTaskProblem n d G Ξ} {R ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hSymm : IsSymmetricConstr P) (hReg : IsRegularProblem P) (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hC : IsCompressionOp ν ωc C)
    (src : SampleStochasticSource P Γ ν Ω) {xStar : PrimalVec n d} (hxStar : IsOptimal P xStar)
    (T : ℕ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hquad : (4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 +
      δ ^ 2 * η ^ 2 - δ / 2 ≤ 0) :
    ∑ t ∈ Finset.range T,
        (∫ ω, expectedCost P (samplePrimalState P C src η δ t ω) ∂src.prob - expectedCost P xStar) +
      (1 / (2 * (δ * η * (T : ℝ) + 1 / η))) * ∑ e : DirEdge G,
        (max (∑ t ∈ Finset.range T, ∫ ω, P.constr e (samplePrimalState P C src η δ t ω e.src)
          (samplePrimalState P C src η δ t ω e.dst) ∂src.prob) 0) ^ 2 ≤
      2 * R ^ 2 / η + η * (T : ℝ) *
        ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P) := by
  have : IsProbabilityMeasure src.prob := src.isProb
  let p := samplePrimalState P C src η δ; let l := sampleDualState P C src η δ
  let r := sampleRawState P C src η δ
  let cSum (e : DirEdge G) : ℝ :=
    ∑ t ∈ Finset.range T, ∫ ω, P.constr e (p t ω e.src) (p t ω e.dst) ∂src.prob
  let cVec : DualVec G := WithLp.toLp 2 cSum
  let denom : ℝ := δ * η * (T : ℝ) + 1 / η
  have hdenom_pos : 0 < denom := by
    linarith [show 0 ≤ δ * η * (T : ℝ) by positivity, show 0 < 1 / η by positivity]
  let lam : DualVec G := denom⁻¹ • dualPosPart cVec
  have hlam : lam ∈ DualNonneg G := fun e ↦ mul_nonneg (inv_nonneg.mpr hdenom_pos.le)
    (dualPosPart_mem_dualNonneg cVec e)
  have hlem1 := lemma1_sample_saddle_bound hSymm hReg hA1 hA2 hA3 hA4 hC src hη hδ
    hxStar.1.1 hlam T
  have herr := sample_error_sum_bound hC hReg hA1 hA3 hSymm src hη δ T
  have h_l_sq_nn : 0 ≤ ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h14 := one_add_two_div_sq_le_four_div_sq hC.2.1 hC.2.2.1
  have hG_nn : 0 ≤ (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hGt_nn : 0 ≤ (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 := by positivity
  have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have hstep_expand (t : ℕ) :
      ∫ ω, (modLagrangian P δ η (fun i ↦ src.sample t i ω) (p t ω) lam -
          modLagrangian P δ η (fun i ↦ src.sample t i ω) xStar (l t ω)) ∂src.prob =
        (∫ ω, expectedCost P (p t ω) ∂src.prob - expectedCost P xStar) +
        (∑ e : DirEdge G, lam e * ∫ ω, P.constr e (p t ω e.src) (p t ω e.dst) ∂src.prob) -
        (δ * η / 2) * ‖lam‖ ^ 2 -
        (∫ ω, ⟪l t ω, constrVec P xStar⟫_ℝ ∂src.prob) +
        (δ * η / 2) * ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob := by
    have hp_int := integrable_modLagrangian_primal hA1 hA2 hA3 hA4 hReg hC.2.2.2.1 src η δ lam t
    have hd_int := integrable_modLagrangian_dual hA1 hReg hC.2.2.2.1 src η δ hxStar.1.1 t
    rw [integral_sub hp_int hd_int]
    have hmem_p := samplePrimalState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ t
    have hcost_p (i : Fin n) :
        Integrable (fun ω ↦ P.cost i (p t ω i) (src.sample t i ω)) src.prob :=
      (fubini_cost_past_node hA1 hA2 hA3 hReg src t i
        (X := fun ω ↦ (⟨p t ω i, hmem_p ω i⟩ : P.domain))
        (((PiLp.continuous_apply 2 _ i).measurable.comp
          (measurable_samplePrimalState_past hA1.1 hA1.2.1 hA1.2.2.1 hReg hC.2.2.2.1
            src η δ t)).subtype_mk)).1
    have hcon_p (e : DirEdge G) :
        Integrable (fun ω ↦ lam e * P.constr e (p t ω e.src) (p t ω e.dst) -
          (δ * η / 2) * lam e ^ 2) src.prob :=
      ((integrable_constr_samplePrimalState hA1 hA4 hReg hC.2.2.2.1 src η δ t e).const_mul _).sub
        (integrable_const _)
    have hp_eq : ∫ ω, modLagrangian P δ η (fun i ↦ src.sample t i ω) (p t ω) lam ∂src.prob =
        ∫ ω, expectedCost P (p t ω) ∂src.prob +
          (∑ e : DirEdge G, lam e * ∫ ω, P.constr e (p t ω e.src) (p t ω e.dst) ∂src.prob) -
          (δ * η / 2) * ‖lam‖ ^ 2 := by
      simp_rw [modLagrangian_def]
      rw [integral_add (integrable_finsetSum _ fun i _ ↦ hcost_p i)
          (integrable_finsetSum _ fun e _ ↦ hcon_p e),
        integral_sum_cost_samplePrimalState_eq hA1 hA2 hA3 hReg hC.2.2.2.1 src η δ t,
        integral_finsetSum _ fun e _ ↦ hcon_p e]
      have hcon_eq (e : DirEdge G) :
          ∫ ω, (lam e * P.constr e (p t ω e.src) (p t ω e.dst) -
              (δ * η / 2) * lam e ^ 2) ∂src.prob =
            lam e * ∫ ω, P.constr e (p t ω e.src) (p t ω e.dst) ∂src.prob -
              (δ * η / 2) * lam e ^ 2 := by
        rw [integral_sub ((integrable_constr_samplePrimalState hA1 hA4 hReg hC.2.2.2.1
            src η δ t e).const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      simp_rw [hcon_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hnorm : ∑ e : DirEdge G, lam e ^ 2 = ‖lam‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        change (lam e) ^ 2 = ‖lam e‖ ^ 2; rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm]; ring
    have hcost_x (i : Fin n) :
        Integrable (fun ω ↦ P.cost i (xStar i) (src.sample t i ω)) src.prob := by
      have hi := (hReg.2.1 i (xStar i) (hxStar.1.1 i)).2
      rw [← src.sample_law t i] at hi
      exact (integrable_map_measure (hReg.2.1 i (xStar i) (hxStar.1.1 i)).1.aestronglyMeasurable
        (src.sample_meas t i).aemeasurable).mp hi
    have hl_L2 := memLp_sampleDualState hA1 hReg hC.2.2.2.1 src η δ t
    have hl_sq : Integrable (fun ω ↦ ‖l t ω‖ ^ 2) src.prob :=
      (memLp_two_iff_integrable_sq_norm hl_L2.aestronglyMeasurable).mp hl_L2
    have hcon_x_int : Integrable (fun ω ↦ ⟪l t ω, constrVec P xStar⟫_ℝ) src.prob :=
      (hl_L2.integrable one_le_two).inner_const (constrVec P xStar)
    have hc_add : Integrable (fun ω ↦ (∑ i : Fin n, P.cost i (xStar i) (src.sample t i ω)) +
        ⟪l t ω, constrVec P xStar⟫_ℝ) src.prob := by
      simpa [Pi.add_def] using (integrable_finsetSum _ fun i _ ↦ hcost_x i).add hcon_x_int
    have hd_eq : ∫ ω, modLagrangian P δ η (fun i ↦ src.sample t i ω) xStar (l t ω) ∂src.prob =
        expectedCost P xStar + ∫ ω, ⟪l t ω, constrVec P xStar⟫_ℝ ∂src.prob -
          (δ * η / 2) * ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob := by
      simp_rw [modLagrangian_eq_inner]
      rw [integral_sub hc_add (hl_sq.const_mul _),
        integral_add (integrable_finsetSum _ fun i _ ↦ hcost_x i) hcon_x_int,
        integral_finsetSum _ fun i _ ↦ hcost_x i, integral_const_mul]
      have hx_cost (i : Fin n) :
          ∫ ω, P.cost i (xStar i) (src.sample t i ω) ∂src.prob =
            expectedNodeCost P i (xStar i) := by
        rw [expectedNodeCost_def, ← src.sample_law t i,
          integral_map (src.sample_meas t i).aemeasurable
            (hReg.2.1 i (xStar i) (hxStar.1.1 i)).1.aestronglyMeasurable]
      simp_rw [hx_cost, ← expectedCost_def]
    rw [hp_eq, hd_eq]; ring
  have hl_feas (t : ℕ) : ∫ ω, ⟪l t ω, constrVec P xStar⟫_ℝ ∂src.prob ≤ 0 := by
    refine integral_nonpos fun ω ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun e _ ↦ ?_
    change constrVec P xStar e * l t ω e ≤ 0; rw [constrVec_apply]
    exact mul_nonpos_of_nonpos_of_nonneg (hxStar.1.2 e) (sampleDualState_mem P C src η δ t ω e)
  have hlhs_ge :
      ∑ t ∈ Finset.range T, (∫ ω, expectedCost P (p t ω) ∂src.prob - expectedCost P xStar) +
        (∑ e : DirEdge G, lam e * cSum e) - (δ * η * (T : ℝ) / 2) * ‖lam‖ ^ 2 +
        (δ * η / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob ≤
      ∑ t ∈ Finset.range T, ∫ ω, (modLagrangian P δ η (fun i ↦ src.sample t i ω) (p t ω) lam -
        modLagrangian P δ η (fun i ↦ src.sample t i ω) xStar (l t ω)) ∂src.prob := by
    simp only [hstep_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    have hswap : ∑ t ∈ Finset.range T, ∑ e : DirEdge G,
          lam e * ∫ ω, P.constr e (p t ω e.src) (p t ω e.dst) ∂src.prob =
        ∑ e : DirEdge G, lam e * cSum e := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
    have hfeas_sum : ∑ t ∈ Finset.range T, ∫ ω, ⟪l t ω, constrVec P xStar⟫_ℝ ∂src.prob ≤ 0 :=
      Finset.sum_nonpos fun t _ ↦ hl_feas t
    rw [hswap]; linarith
  have hrhs_le :
      (1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2) +
        η * (T : ℝ) * ((1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P) +
        (1 / (2 * η)) * ∑ t ∈ Finset.range T, ∫ ω, ‖p t ω - r t ω‖ ^ 2 ∂src.prob +
        η * ((1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 + δ ^ 2 * η ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob ≤
      (1 / (2 * η)) * ‖lam‖ ^ 2 + 2 * R ^ 2 / η +
        η * (T : ℝ) * ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P +
          constrValNormSq P) +
        η * ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 + δ ^ 2 * η ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob := by
    have hc1 : η * (T : ℝ) * ((1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P) +
        (2 * η / ωc ^ 2) * (T : ℝ) * ((1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P) ≤
        η * (T : ℝ) * ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P) :=
      (by ring : _ = η * (T : ℝ) *
        ((1 + 2 / ωc ^ 2) * ((1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P))).trans_le
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h14 hG_nn)
          (mul_nonneg hη.le hT_nn)).trans_eq (by ring))
    have hc2 : η * ((1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob +
        (2 * η / ωc ^ 2) * ((1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob ≤
        η * ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob :=
      (by ring : _ = η * ((1 + 2 / ωc ^ 2) * ((1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2)) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob).trans_le
        ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h14 hGt_nn) hη.le)
          h_l_sq_nn).trans_eq (by ring))
    have hR : (1 / (2 * η)) * (‖lam‖ ^ 2 + 4 * R ^ 2) = (1 / (2 * η)) * ‖lam‖ ^ 2 +
        2 * R ^ 2 / η := by field_simp [hη.ne']; ring
    linarith
  have hcomb := hlhs_ge.trans (hlem1.trans hrhs_le)
  have hdual_drop : η * ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 +
      δ ^ 2 * η ^ 2 - δ / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖l t ω‖ ^ 2 ∂src.prob ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη.le hquad) h_l_sq_nn
  have hlam_eq : (∑ e : DirEdge G, lam e * cSum e) - (denom / 2) * ‖lam‖ ^ 2 =
      (1 / (2 * denom)) * ∑ e : DirEdge G, (max (cSum e) 0) ^ 2 := by
    have hterm (e : DirEdge G) : lam e * cSum e = denom⁻¹ * (max (cSum e) 0) ^ 2 := by
      change denom⁻¹ * max (cSum e) 0 * cSum e = denom⁻¹ * (max (cSum e) 0) ^ 2
      rcases le_total 0 (cSum e) with h | h <;> [rw [max_eq_left h]; rw [max_eq_right h]] <;> ring
    have hnorm : ‖lam‖ ^ 2 = denom⁻¹ ^ 2 * ∑ e : DirEdge G, (max (cSum e) 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change ‖denom⁻¹ * max (cSum e) 0‖ ^ 2 = denom⁻¹ ^ 2 * (max (cSum e) 0) ^ 2
      rw [Real.norm_eq_abs, sq_abs, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, hnorm]
    field_simp [hdenom_pos.ne']; ring
  have hdenom_split : (δ * η * (T : ℝ) / 2) * ‖lam‖ ^ 2 + (1 / (2 * η)) * ‖lam‖ ^ 2 =
      (denom / 2) * ‖lam‖ ^ 2 := by
    dsimp only [denom]; field_simp [hη.ne']
  linarith

/-- Objective suboptimality rate (`\eqref{eq:thm_1}`) for Algorithm 1 sample feedback. -/
theorem thm1_sample_opt_obj {P : MultiTaskProblem n d G Ξ} {R ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hSymm : IsSymmetricConstr P) (hReg : IsRegularProblem P) (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hC : IsCompressionOp ν ωc C)
    (src : SampleStochasticSource P Γ ν Ω) {xStar : PrimalVec n d} (hxStar : IsOptimal P xStar)
    {T : ℕ} {a η δ : ℝ} (hT : 1 ≤ T) (ha : 0 < a)
    (hT_lb : 64 * a ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 ≤ (T : ℝ))
    (hη : η = a / Real.sqrt T)
    (hδ_lo : (1 - Real.sqrt (1 - 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ)
    (hδ_hi : δ ≤ (1 + Real.sqrt (1 - 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2)) :
    ∫ ω, expectedCost P (sampleAvgState P C src η δ T ω) ∂src.prob - expectedCost P xStar ≤
      2 * R ^ 2 / (a * Real.sqrt T) + (a / Real.sqrt T) *
        ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + 2 * constrValNormSq P) := by
  have : IsProbabilityMeasure src.prob := src.isProb
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hη_pos : 0 < η := by rw [hη]; exact div_pos ha hsqrt_pos
  have hD : 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 ≤ 1 := by
    rw [hη, div_pow, Real.sq_sqrt hT_pos.le, show
      64 * (a ^ 2 / (T : ℝ)) * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 =
        (64 * a ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2) / (T : ℝ) by ring,
      div_le_one hT_pos]
    exact hT_lb
  obtain ⟨hδ0, _, hquad⟩ := delta_quadratic_interval_bounds hC.2.1 hη_pos hD hδ_lo hδ_hi
  have h9 := sample_proof_9_ineq hSymm hReg hA1 hA2 hA3 hA4 hC src hxStar T hη_pos hδ0 hquad
  have hnonneg_dual : 0 ≤ (1 / (2 * (δ * η * (T : ℝ) + 1 / η))) * ∑ e : DirEdge G,
      (max (∑ t ∈ Finset.range T, ∫ ω, P.constr e (samplePrimalState P C src η δ t ω e.src)
        (samplePrimalState P C src η δ t ω e.dst) ∂src.prob) 0) ^ 2 := by
    have hden : 0 < δ * η * (T : ℝ) + 1 / η := by positivity
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_bd : ∑ t ∈ Finset.range T,
        (∫ ω, expectedCost P (samplePrimalState P C src η δ t ω) ∂src.prob - expectedCost P xStar) ≤
      2 * R ^ 2 / η + η * (T : ℝ) *
        ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P) := by
    linarith
  have hconv := expectedCost_convexOn hA1.2.2.1 hA2 hReg
  have havg_le (ω : Ω) :
      expectedCost P (sampleAvgState P C src η δ T ω) ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          expectedCost P (samplePrimalState P C src η δ t ω) := by
    have hw : ∑ _ ∈ Finset.range T, ((T : ℝ)⁻¹ : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
    have hc := hconv.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hw
      (fun t _ ↦ samplePrimalState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ t ω)
    rw [sampleAvgState_def, Finset.smul_sum]
    simpa [smul_eq_mul, Finset.mul_sum] using hc
  have havg_int := integrable_expectedCost_sampleAvgState hA1 hA2 hA3 hReg hC.2.2.2.1 src η δ hT
  have hp_int (t : ℕ) := integrable_expectedCost_samplePrimalState hA1 hA2 hA3 hReg hC.2.2.2.1
    src η δ t
  have hint := integral_mono havg_int
    ((integrable_finsetSum _ fun t _ ↦ hp_int t).const_mul ((T : ℝ)⁻¹)) havg_le
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hp_int t] at hint
  have hsub :
      ∫ ω, expectedCost P (sampleAvgState P C src η δ T ω) ∂src.prob - expectedCost P xStar ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          (∫ ω, expectedCost P (samplePrimalState P C src η δ t ω) ∂src.prob -
            expectedCost P xStar) := by
    have hsum_c :
        (T : ℝ)⁻¹ * ∑ _ ∈ Finset.range T, expectedCost P xStar = expectedCost P xStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hT_pos.ne', one_mul]
    rw [Finset.sum_sub_distrib, mul_sub, hsum_c]; linarith
  have hdiv : (T : ℝ)⁻¹ * (2 * R ^ 2 / η + η * (T : ℝ) *
        ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P)) =
      2 * R ^ 2 / (a * Real.sqrt T) + (a / Real.sqrt T) *
        ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P) := by
    rw [hη]
    have hsq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    field_simp [hT_pos.ne', ha.ne', hsqrt_pos.ne']
    rw [mul_assoc, hsq]; ring
  have h2C : (a / Real.sqrt T) *
        ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P) ≤
      (a / Real.sqrt T) *
        ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + 2 * constrValNormSq P) :=
    mul_le_mul_of_nonneg_left (by linarith [constrValNormSq_nonneg P])
      (div_nonneg ha.le hsqrt_pos.le)
  linarith [hsub.trans (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hT_pos.le))]

/-- Constraint violation convergence rate (`\eqref{eq:thm_2}`) for Algorithm 1 sample feedback. -/
theorem thm1_sample_opt_constr {P : MultiTaskProblem n d G Ξ} {R ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hSymm : IsSymmetricConstr P) (hReg : IsRegularProblem P) (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hC : IsCompressionOp ν ωc C)
    (src : SampleStochasticSource P Γ ν Ω) {xStar : PrimalVec n d} (hxStar : IsOptimal P xStar)
    {T : ℕ} {a η δ : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T) (ha : 0 < a)
    (hT_lb : 64 * a ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 ≤ (T : ℝ))
    (hη : η = a / Real.sqrt T)
    (hδ_lo : (1 - Real.sqrt (1 - 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ)
    (hδ_hi : δ ≤ (1 + Real.sqrt (1 - 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2))
    (e : DirEdge G) :
    ∫ ω, P.constr e (sampleAvgState P C src η δ T ω e.src)
        (sampleAvgState P C src η δ T ω e.dst) ∂src.prob ≤
      (T : ℝ) ^ (-(1 / 4 : ℝ)) *
        (Real.sqrt (8 * gradNormConst P * R / a) + Real.sqrt (8 * δ * a * gradNormConst P * R)) +
      (1 / Real.sqrt T) * Real.sqrt (2 * (2 * R ^ 2 * δ +
        (4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P)) +
      (1 / Real.sqrt T) * Real.sqrt (2 * δ * a ^ 2 *
        ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P)) +
      2 * R / (a * Real.sqrt T) := by
  have : IsProbabilityMeasure src.prob := src.isProb
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hη_pos : 0 < η := by rw [hη]; exact div_pos ha hsqrt_pos
  have hD : 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 ≤ 1 := by
    rw [hη, div_pow, Real.sq_sqrt hT_pos.le, show
      64 * (a ^ 2 / (T : ℝ)) * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 =
        (64 * a ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2) / (T : ℝ) by ring,
      div_le_one hT_pos]
    exact hT_lb
  obtain ⟨hδ0, _, hquad⟩ := delta_quadratic_interval_bounds hC.2.1 hη_pos hD hδ_lo hδ_hi
  have h9 := sample_proof_9_ineq hSymm hReg hA1 hA2 hA3 hA4 hC src hxStar T hη_pos hδ0 hquad
  have hdiff_lb : -(4 * gradNormConst P * R * (T : ℝ)) ≤
      ∑ t ∈ Finset.range T,
        (∫ ω, expectedCost P (samplePrimalState P C src η δ t ω) ∂src.prob -
          expectedCost P xStar) := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      (fact3_integral_F_diff_bound hn hA1 hA2 hA3 hReg
        (Eventually.of_forall (samplePrimalState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ t))
        (integrable_expectedCost_samplePrimalState hA1 hA2 hA3 hReg hC.2.2.2.1 src η δ t)
        hxStar.1.1).le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum; linarith
  set cSum : ℝ := ∑ t ∈ Finset.range T,
    ∫ ω, P.constr e (samplePrimalState P C src η δ t ω e.src)
      (samplePrimalState P C src η δ t ω e.dst) ∂src.prob
  set K : ℝ := (4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P
  have hK_nn : 0 ≤ K := add_nonneg (mul_nonneg (by positivity [hC.2.1])
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (constrValNormSq_nonneg P)
  have hdenom_pos : 0 < δ * η * (T : ℝ) + 1 / η := by positivity
  have hmax_sq_sum : (max cSum 0) ^ 2 ≤
      2 * (δ * η * (T : ℝ) + 1 / η) *
        (2 * R ^ 2 / η + η * (T : ℝ) * K + 4 * gradNormConst P * R * (T : ℝ)) := by
    have hsingle : (max cSum 0) ^ 2 ≤ ∑ e' : DirEdge G,
        (max (∑ t ∈ Finset.range T, ∫ ω, P.constr e' (samplePrimalState P C src η δ t ω e'.src)
          (samplePrimalState P C src η δ t ω e'.dst) ∂src.prob) 0) ^ 2 :=
      Finset.single_le_sum (f := fun e' : DirEdge G ↦
        (max (∑ t ∈ Finset.range T, ∫ ω, P.constr e' (samplePrimalState P C src η δ t ω e'.src)
          (samplePrimalState P C src η δ t ω e'.dst) ∂src.prob) 0) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
    have hdiv : (1 / (2 * (δ * η * (T : ℝ) + 1 / η))) * (max cSum 0) ^ 2 ≤
        2 * R ^ 2 / η + η * (T : ℝ) * K + 4 * gradNormConst P * R * (T : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hsingle (by positivity :
        0 ≤ 1 / (2 * (δ * η * (T : ℝ) + 1 / η)))
      linarith
    have := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * (δ * η * (T : ℝ) + 1 / η))
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  have hexp_rhs : 2 * (δ * η * (T : ℝ) + 1 / η) *
        (2 * R ^ 2 / η + η * (T : ℝ) * K + 4 * gradNormConst P * R * (T : ℝ)) =
      (2 * R / η) ^ 2 + 2 * (T : ℝ) * (2 * R ^ 2 * δ + K) +
        2 * (T : ℝ) ^ 2 * δ * η ^ 2 * K + 8 * gradNormConst P * R * (T : ℝ) / η +
        8 * δ * η * gradNormConst P * R * (T : ℝ) ^ 2 := by
    field_simp [hη_pos.ne']; ring
  rw [hexp_rhs] at hmax_sq_sum
  have hsqrt_le : max cSum 0 ≤
      Real.sqrt ((2 * R / η) ^ 2) + Real.sqrt (2 * (T : ℝ) * (2 * R ^ 2 * δ + K)) +
        Real.sqrt (2 * (T : ℝ) ^ 2 * δ * η ^ 2 * K) +
        Real.sqrt (8 * gradNormConst P * R * (T : ℝ) / η) +
        Real.sqrt (8 * δ * η * gradNormConst P * R * (T : ℝ) ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hmax_sq_sum
    rw [Real.sqrt_sq (le_max_right _ _)] at h1
    have hsplit (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        Real.sq_sqrt (add_nonneg hu hv), add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
      linarith [mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
    have hR_nn : 0 ≤ R := hA1.2.2.2.1.le
    have hG_nn : 0 ≤ gradNormConst P := gradNormConst_nonneg P
    have ha1 : 0 ≤ (2 * R / η) ^ 2 := sq_nonneg _
    have ha2 : 0 ≤ 2 * (T : ℝ) * (2 * R ^ 2 * δ + K) := by positivity
    have ha3 : 0 ≤ 2 * (T : ℝ) ^ 2 * δ * η ^ 2 * K := by positivity
    have ha4 : 0 ≤ 8 * gradNormConst P * R * (T : ℝ) / η := by positivity
    have ha5 : 0 ≤ 8 * δ * η * gradNormConst P * R * (T : ℝ) ^ 2 := by positivity
    have s1 := hsplit _ _ (by positivity : 0 ≤ (2 * R / η) ^ 2 + 2 * (T : ℝ) *
        (2 * R ^ 2 * δ + K) + 2 * (T : ℝ) ^ 2 * δ * η ^ 2 * K +
        8 * gradNormConst P * R * (T : ℝ) / η) ha5
    have s2 := hsplit _ _ (by positivity : 0 ≤ (2 * R / η) ^ 2 + 2 * (T : ℝ) *
        (2 * R ^ 2 * δ + K) + 2 * (T : ℝ) ^ 2 * δ * η ^ 2 * K) ha4
    linarith [hsplit _ _ (add_nonneg ha1 ha2) ha3, hsplit _ _ ha1 ha2]
  have hc_avg_le (ω : Ω) :
      P.constr e (sampleAvgState P C src η δ T ω e.src) (sampleAvgState P C src η δ T ω e.dst) ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P.constr e (samplePrimalState P C src η δ t ω e.src)
          (samplePrimalState P C src η δ t ω e.dst) := by
    let pPair (t : ℕ) : PairVec d := WithLp.toLp 2
      (samplePrimalState P C src η δ t ω e.src, samplePrimalState P C src η δ t ω e.dst)
    have hpPair_mem (t : ℕ) : pPair t ∈ pairDomain P.domain :=
      ⟨samplePrimalState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ t ω e.src,
       samplePrimalState_mem hA1.1 hA1.2.1 hA1.2.2.1 C src η δ t ω e.dst⟩
    have hw : ∑ _ ∈ Finset.range T, ((T : ℝ)⁻¹ : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
    have hsum_pair :
        (WithLp.toLp 2 (sampleAvgState P C src η δ T ω e.src,
            sampleAvgState P C src η δ T ω e.dst) : PairVec d) =
          ∑ t ∈ Finset.range T, ((T : ℝ)⁻¹ : ℝ) • pPair t := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [sampleAvgState_apply, pPair, Finset.smul_sum, Prod.fst_sum, Prod.snd_sum]
    have hconv_e := (hA2.2 e).map_sum_le (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hw
      (fun t _ ↦ hpPair_mem t)
    rw [← hsum_pair] at hconv_e
    simpa [pPair, smul_eq_mul, Finset.mul_sum] using hconv_e
  have havg_int := integrable_constr_sampleAvgState hA1 hA4 hReg hC.2.2.2.1 src η δ hT e
  have hp_int (t : ℕ) := integrable_constr_samplePrimalState hA1 hA4 hReg hC.2.2.2.1 src η δ t e
  have hint := integral_mono havg_int
    ((integrable_finsetSum _ fun t _ ↦ hp_int t).const_mul ((T : ℝ)⁻¹)) hc_avg_le
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hp_int t] at hint
  have hc_div : ∫ ω, P.constr e (sampleAvgState P C src η δ T ω e.src)
        (sampleAvgState P C src η δ T ω e.dst) ∂src.prob ≤ max cSum 0 / (T : ℝ) :=
    hint.trans ((div_eq_inv_mul _ _).symm.trans_le
      (div_le_div_of_nonneg_right (le_max_left cSum 0) hT_pos.le))
  set r := Real.sqrt (T : ℝ); set s := Real.sqrt r
  have hr_pos : 0 < r := hsqrt_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hr_sq : r ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
  have hs_sq : s ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hs4 : s ^ 4 = (T : ℝ) := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq, hr_sq]
  have h_rpow : (T : ℝ) ^ (-(1 / 4 : ℝ)) = s⁻¹ := by
    rw [← hs4, ← Real.rpow_natCast s 4, ← Real.rpow_mul hs_pos.le,
      show ((4 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hterm1 : Real.sqrt ((2 * R / η) ^ 2) / (T : ℝ) = 2 * R / (a * r) := by
    rw [Real.sqrt_sq (by positivity [hA1.2.2.2.1.le]), hη]
    field_simp [ha.ne', hr_pos.ne', hT_pos.ne']; rw [hr_sq]
  have hterm2 : Real.sqrt (2 * (T : ℝ) * (2 * R ^ 2 * δ + K)) / (T : ℝ) =
      (1 / r) * Real.sqrt (2 * (2 * R ^ 2 * δ + K)) := by
    rw [show 2 * (T : ℝ) * (2 * R ^ 2 * δ + K) = (2 * (2 * R ^ 2 * δ + K)) * r ^ 2 by
      rw [hr_sq]; ring, Real.sqrt_mul (by positivity [hA1.2.2.2.1.le]), Real.sqrt_sq hr_pos.le,
      ← hr_sq]
    field_simp [hr_pos.ne']
  have hterm3 : Real.sqrt (2 * (T : ℝ) ^ 2 * δ * η ^ 2 * K) / (T : ℝ) =
      (1 / r) * Real.sqrt (2 * δ * a ^ 2 * K) := by
    rw [show 2 * (T : ℝ) ^ 2 * δ * η ^ 2 * K = (2 * δ * a ^ 2 * K) * r ^ 2 by
      rw [hη, div_pow, hr_sq]; field_simp [hT_pos.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_sq hr_pos.le, ← hr_sq]
    field_simp [hr_pos.ne']
  have hterm4 : Real.sqrt (8 * gradNormConst P * R * (T : ℝ) / η) / (T : ℝ) =
      (T : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (8 * gradNormConst P * R / a) := by
    rw [show 8 * gradNormConst P * R * (T : ℝ) / η =
        (8 * gradNormConst P * R / a) * (s ^ 3) ^ 2 by
      rw [hη, ← hs4, ← hs_sq]; field_simp [ha.ne', hs_pos.ne'],
      Real.sqrt_mul (by positivity [gradNormConst_nonneg P, hA1.2.2.2.1.le]),
      Real.sqrt_sq (by positivity), h_rpow, ← hs4]
    field_simp [hs_pos.ne']
  have hterm5 : Real.sqrt (8 * δ * η * gradNormConst P * R * (T : ℝ) ^ 2) / (T : ℝ) =
      (T : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (8 * δ * a * gradNormConst P * R) := by
    rw [show 8 * δ * η * gradNormConst P * R * (T : ℝ) ^ 2 =
        (8 * δ * a * gradNormConst P * R) * (s ^ 3) ^ 2 by
      rw [hη, ← hs4, ← hs_sq]; field_simp [hs_pos.ne'],
      Real.sqrt_mul (by positivity [gradNormConst_nonneg P, hA1.2.2.2.1.le]),
      Real.sqrt_sq (by positivity), h_rpow, ← hs4]
    field_simp [hs_pos.ne']
  have hdiv_sum : max cSum 0 / (T : ℝ) ≤
      Real.sqrt ((2 * R / η) ^ 2) / (T : ℝ) +
        Real.sqrt (2 * (T : ℝ) * (2 * R ^ 2 * δ + K)) / (T : ℝ) +
        Real.sqrt (2 * (T : ℝ) ^ 2 * δ * η ^ 2 * K) / (T : ℝ) +
        Real.sqrt (8 * gradNormConst P * R * (T : ℝ) / η) / (T : ℝ) +
        Real.sqrt (8 * δ * η * gradNormConst P * R * (T : ℝ) ^ 2) / (T : ℝ) := by
    simpa [add_div] using div_le_div_of_nonneg_right hsqrt_le hT_pos.le
  rw [hterm1, hterm2, hterm3, hterm4, hterm5, show 2 * R ^ 2 * δ + K =
    2 * R ^ 2 * δ + (4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P +
      constrValNormSq P by dsimp [K]; ring] at hdiv_sum
  rw [mul_add]; linarith

/-- Main sample-feedback convergence theorem: establishes integrability of
the expected cost and pairwise constraints at `sampleAvgState`, the `O(T^{-1/2})` objective
suboptimality bound (`\eqref{eq:thm_1}`), and the `O(T^{-1/4})` constraint violation bound
(`\eqref{eq:thm_2}`). -/
theorem thm1_sample_opt {P : MultiTaskProblem n d G Ξ} {R ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hSymm : IsSymmetricConstr P) (hReg : IsRegularProblem P) (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hC : IsCompressionOp ν ωc C)
    (src : SampleStochasticSource P Γ ν Ω) {xStar : PrimalVec n d} (hxStar : IsOptimal P xStar)
    {T : ℕ} {a η δ : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T) (ha : 0 < a)
    (hT_lb : 64 * a ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 ≤ (T : ℝ))
    (hη : η = a / Real.sqrt T)
    (hδ_lo : (1 - Real.sqrt (1 - 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ)
    (hδ_hi : δ ≤ (1 + Real.sqrt (1 - 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2)) :
    Integrable (fun ω ↦ expectedCost P (sampleAvgState P C src η δ T ω)) src.prob ∧
    (∀ e : DirEdge G, Integrable (fun ω ↦ P.constr e (sampleAvgState P C src η δ T ω e.src)
      (sampleAvgState P C src η δ T ω e.dst)) src.prob) ∧
    (∫ ω, expectedCost P (sampleAvgState P C src η δ T ω) ∂src.prob - expectedCost P xStar ≤
      2 * R ^ 2 / (a * Real.sqrt T) + (a / Real.sqrt T) *
        ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + 2 * constrValNormSq P)) ∧
    (∀ e : DirEdge G,
      ∫ ω, P.constr e (sampleAvgState P C src η δ T ω e.src)
          (sampleAvgState P C src η δ T ω e.dst) ∂src.prob ≤
        (T : ℝ) ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (8 * gradNormConst P * R / a) + Real.sqrt (8 * δ * a * gradNormConst P * R)) +
        (1 / Real.sqrt T) * Real.sqrt (2 * (2 * R ^ 2 * δ +
          (4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P)) +
        (1 / Real.sqrt T) * Real.sqrt (2 * δ * a ^ 2 *
          ((4 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P + constrValNormSq P)) +
        2 * R / (a * Real.sqrt T)) :=
  ⟨integrable_expectedCost_sampleAvgState hA1 hA2 hA3 hReg hC.2.2.2.1 src η δ hT,
   fun e ↦ integrable_constr_sampleAvgState hA1 hA4 hReg hC.2.2.2.1 src η δ hT e,
   thm1_sample_opt_obj hSymm hReg hA1 hA2 hA3 hA4 hC src hxStar hT ha hT_lb hη hδ_lo hδ_hi,
   fun e ↦ thm1_sample_opt_constr hSymm hReg hA1 hA2 hA3 hA4 hC src hxStar hn hT ha hT_lb hη
     hδ_lo hδ_hi e⟩

end Theorem1

/-! ### 5. Concrete Joint Non-Vacuity Witness on `qcqpWitnessProblem` -/

section ConcreteWitness

private lemma dirEdgeCount_top_fin2 : dirEdgeCount (⊤ : SimpleGraph (Fin 2)) = 2 := by
  classical
  rw [dirEdgeCount_eq_two_mul_card_edgeFinset]
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> simp
  rw [hedge, Finset.card_singleton]

private lemma constrLipMax_qcqp : constrLipMax qcqpWitnessProblem = 12 := by
  have he : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  let e₀ : DirEdge (⊤ : SimpleGraph (Fin 2)) := DirEdge.mk (0, 1) he
  refine le_antisymm ?_ (le_constrLipMax qcqpWitnessProblem e₀)
  have hne : Nonempty (DirEdge (⊤ : SimpleGraph (Fin 2))) := ⟨e₀⟩
  rw [constrLipMax_def]; simp only [hne, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl

/-- Joint non-vacuity witness instantiating every hypothesis of `thm1_sample_opt` simultaneously
on `qcqpWitnessProblem` and `qcqpCanonicalSource` with `T = 147456`, `a = 1`, `η = 1 / 384`,
and `δ = 36864`. -/
theorem qcqp_thm1_joint_witness :
    let T : ℕ := 147456
    let a : ℝ := 1
    let η : ℝ := 1 / 384
    let δ : ℝ := 36864
    Integrable (fun ω ↦ expectedCost qcqpWitnessProblem
      (sampleAvgState qcqpWitnessProblem (randCoordComp 2) qcqpCanonicalSource η δ T ω))
      qcqpCanonicalSource.prob ∧
    (∀ e : DirEdge (⊤ : SimpleGraph (Fin 2)),
      Integrable (fun ω ↦ qcqpWitnessProblem.constr e
        (sampleAvgState qcqpWitnessProblem (randCoordComp 2) qcqpCanonicalSource η δ T ω e.src)
        (sampleAvgState qcqpWitnessProblem (randCoordComp 2) qcqpCanonicalSource η δ T ω e.dst))
        qcqpCanonicalSource.prob) ∧
    (∫ ω, expectedCost qcqpWitnessProblem
        (sampleAvgState qcqpWitnessProblem (randCoordComp 2) qcqpCanonicalSource η δ T ω)
        ∂qcqpCanonicalSource.prob -
      expectedCost qcqpWitnessProblem qcqpWitnessOptimal ≤
      2 * (3 : ℝ) ^ 2 / (a * Real.sqrt T) + (a / Real.sqrt T) *
        ((4 / (1 / 2 : ℝ) ^ 2) * (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
          gradNormSqSum qcqpWitnessProblem + 2 * constrValNormSq qcqpWitnessProblem)) ∧
    (∀ e : DirEdge (⊤ : SimpleGraph (Fin 2)),
      ∫ ω, qcqpWitnessProblem.constr e
          (sampleAvgState qcqpWitnessProblem (randCoordComp 2) qcqpCanonicalSource η δ T ω e.src)
          (sampleAvgState qcqpWitnessProblem (randCoordComp 2) qcqpCanonicalSource η δ T ω e.dst)
          ∂qcqpCanonicalSource.prob ≤
        (T : ℝ) ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (8 * gradNormConst qcqpWitnessProblem * 3 / a) +
            Real.sqrt (8 * δ * a * gradNormConst qcqpWitnessProblem * 3)) +
        (1 / Real.sqrt T) * Real.sqrt (2 * (2 * (3 : ℝ) ^ 2 * δ +
          (4 / (1 / 2 : ℝ) ^ 2) * (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
            gradNormSqSum qcqpWitnessProblem + constrValNormSq qcqpWitnessProblem)) +
        (1 / Real.sqrt T) * Real.sqrt (2 * δ * a ^ 2 *
          ((4 / (1 / 2 : ℝ) ^ 2) * (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
            gradNormSqSum qcqpWitnessProblem + constrValNormSq qcqpWitnessProblem)) +
        2 * (3 : ℝ) / (a * Real.sqrt T)) := by
  have hw := qcqpWitnessProblem_joint_witness
  have hsqrt : Real.sqrt (147456 : ℕ) = 384 := by
    rw [show ((147456 : ℕ) : ℝ) = (384 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη : (1 / 384 : ℝ) = 1 / Real.sqrt (147456 : ℕ) := by rw [hsqrt]
  have hT_lb : 64 * (1 : ℝ) ^ 2 * (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
      constrLipMax qcqpWitnessProblem ^ 2 / (1 / 2 : ℝ) ^ 2 ≤ ((147456 : ℕ) : ℝ) := by
    rw [dirEdgeCount_top_fin2, constrLipMax_qcqp]; norm_num
  have hdisc : Real.sqrt (1 - 64 * (1 / 384 : ℝ) ^ 2 *
      (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
      constrLipMax qcqpWitnessProblem ^ 2 / (1 / 2 : ℝ) ^ 2) = 1 / 2 := by
    rw [dirEdgeCount_top_fin2, constrLipMax_qcqp, Nat.cast_ofNat,
      show 1 - 64 * (1 / 384 : ℝ) ^ 2 * (1 + (2 : ℝ)) * 12 ^ 2 / (1 / 2 : ℝ) ^ 2 =
        (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hδ_lo : (1 - Real.sqrt (1 - 64 * (1 / 384 : ℝ) ^ 2 *
      (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
      constrLipMax qcqpWitnessProblem ^ 2 / (1 / 2 : ℝ) ^ 2)) / (4 * (1 / 384 : ℝ) ^ 2) ≤
      (36864 : ℝ) := by rw [hdisc]; norm_num
  have hδ_hi : (36864 : ℝ) ≤ (1 + Real.sqrt (1 - 64 * (1 / 384 : ℝ) ^ 2 *
      (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
      constrLipMax qcqpWitnessProblem ^ 2 / (1 / 2 : ℝ) ^ 2)) / (4 * (1 / 384 : ℝ) ^ 2) := by
    rw [hdisc]; norm_num
  exact thm1_sample_opt hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1
    hw.2.2.2.2.2.2.2.2 qcqpCanonicalSource hw.2.2.2.2.2.2.2.1 (by omega) (by omega)
    (by norm_num) hT_lb hη hδ_lo hδ_hi

end ConcreteWitness

end Papers.arxiv_2112_12373

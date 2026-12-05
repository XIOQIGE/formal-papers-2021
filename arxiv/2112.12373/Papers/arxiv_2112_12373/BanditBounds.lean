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

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2112_12373.BanditAlgorithm
public import Papers.arxiv_2112_12373.Problem

import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bandit Feedback Gradient Bounds, Error Recurrence, and Surrogate Identities

Formalization of the second-moment gradient bounds (Proposition 1), the compression-error
recurrence and geometric double-sum bound (Lemma 4), and the surrogate-Lagrangian orthogonality
identity (Proposition 2) for Algorithm 2 under two-point bandit feedback.

## Main declarations

- **Measurability, `MemLp`, and Lagrangian integrability**: `memLp_banditGradEst_step`,
  `memLp_dualGradBanditL_step`, `memLp_primalGradBanditL_step`, `integrable_banditLagrangian_step`.
- **Proposition 1**: `prop1_bandit_grad_bound_i`,
  `prop1_bandit_grad_bound_ii`.
- **Lemma 4**: `lemma4_bandit_error_bound`, `sum_bandit_error_bound`.
- **Proposition 2**:
  `integral_banditGradEst_sub_primalGradBanditL_inner_eq_zero`, `prop2_bandit_surrogate_eq`.

## Source correspondence

Anchored to `proof_bandit.tex` and `appendix_bandit.tex`
(, ).
-/

public section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_12373

/-! ### 1. Measurability, Pointwise Estimates, and L² Bounds at Step t -/

section StepMemLp

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {P : MultiTaskProblem n d G Ξ} {R : ℝ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*}

private lemma memLp_two_sq_int [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
  have h : @MemLp Ω E _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace f 2 μ := by
    convert hf
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

private lemma memLp_two_of_sq_int [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hm : AEStronglyMeasurable f μ)
    (hsq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hm).mpr hsq

private lemma sq_integral_le_integral_sq [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set m := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) μ := hf2.sub (hf.const_mul (2 * m))
  have hcon : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * m * f ω) + m ^ 2 := by
    ext ω; ring
  rw [hcon, integral_add h1 (integrable_const (m ^ 2)),
    show (∫ ω, (f ω ^ 2 - 2 * m * f ω) ∂μ) = ∫ ω, f ω ^ 2 ∂μ - 2 * m * m by
      rw [integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul],
    integral_const, probReal_univ, one_smul] at hnn
  linarith

private lemma sq_add_sum_le {ι : Type*} (s : Finset ι) (a : ℝ) (b : ι → ℝ) :
    (a + ∑ i ∈ s, b i) ^ 2 ≤ (1 + (s.card : ℝ)) * (a ^ 2 + ∑ i ∈ s, b i ^ 2) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hk : (0 : ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
    have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := b)
    have hprod : 0 ≤ ((s.card : ℝ) * a - ∑ i ∈ s, b i) ^ 2 +
        (1 + (s.card : ℝ)) * ((s.card : ℝ) * ∑ i ∈ s, b i ^ 2 - (∑ i ∈ s, b i) ^ 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hcs))
    have hid : ((s.card : ℝ) * a - ∑ i ∈ s, b i) ^ 2 +
        (1 + (s.card : ℝ)) * ((s.card : ℝ) * ∑ i ∈ s, b i ^ 2 - (∑ i ∈ s, b i) ^ 2) =
        (s.card : ℝ) * ((1 + (s.card : ℝ)) * (a ^ 2 + ∑ i ∈ s, b i ^ 2) -
          (a + ∑ i ∈ s, b i) ^ 2) := by ring
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hk).mp (hid ▸ hprod))

private lemma norm_grad_constr_fst_le (hA3 : AssumpA3 P) (hReg : IsRegularProblem P)
    (e : DirEdge G) {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P.domain) (hv : v ∈ P.domain) :
    ‖gradient (fun z ↦ P.constr e z v) u‖ ≤ constrLipMax P := by
  refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans
    ((hA3.2.2.2 e u hu v hv).trans (le_constrLipMax P e))
  rw [← gradient_constr_fst hReg e hu hv, norm_pairVec_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma norm_grad_constr_snd_le (hA3 : AssumpA3 P) (hReg : IsRegularProblem P)
    (e : DirEdge G) {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P.domain) (hv : v ∈ P.domain) :
    ‖gradient (fun z ↦ P.constr e u z) v‖ ≤ constrLipMax P := by
  refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans
    ((hA3.2.2.2 e u hu v hv).trans (le_constrLipMax P e))
  rw [← gradient_constr_snd hReg e hu hv, norm_pairVec_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma memLp_sq_of_lintegral_le [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure Ω} {f : Ω → E}
    (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hlin : ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    MemLp f 2 μ ∧ ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ B := by
  have hsq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := ⟨(hf.norm.pow_const 2).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, show (fun ω ↦ ‖‖f ω‖ ^ 2‖ₑ) =
        fun ω ↦ ENNReal.ofReal (‖f ω‖ ^ 2) from funext fun ω ↦ Real.eNorm_of_nonneg (sq_nonneg _)]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top⟩
  refine ⟨memLp_two_of_sq_int hf.aestronglyMeasurable hsq, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB,
    ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hlin

private lemma integrable_of_memLp_two_inner [MeasurableSpace Ω] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure Ω} {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm _ _))

private lemma constr_pair_measurable (hReg : IsRegularProblem P) (e : DirEdge G)
    {m : MeasurableSpace Ω} {f₁ f₂ : Ω → EuclideanSpace ℝ (Fin d)} (hf₁ : Measurable[m] f₁)
    (hf₂ : Measurable[m] f₂) (hf₁m : ∀ ω, f₁ ω ∈ P.domain) (hf₂m : ∀ ω, f₂ ω ∈ P.domain) :
    Measurable[m] (fun ω ↦ P.constr e (f₁ ω) (f₂ ω)) := by
  have hg_cont : Continuous (fun z : pairDomain P.domain ↦ P.constr e z.1.fst z.1.snd) :=
    continuous_iff_continuousAt.mpr fun q ↦ by
      have hd : ContinuousAt (fun p : PairVec d ↦ P.constr e p.fst p.snd) q.1 :=
        (WithLp.toLp_ofLp 2 q.1 : WithLp.toLp 2 (q.1.fst, q.1.snd) = q.1) ▸
          (hReg.2.2.2.2 e q.1.fst q.2.1 q.1.snd q.2.2).continuousAt
      exact ContinuousAt.comp hd continuous_subtype_val.continuousAt
  exact hg_cont.measurable.comp (((WithLp.measurable_toLp 2 _).comp (hf₁.prodMk hf₂)).subtype_mk
    (h := fun ω ↦ ⟨hf₁m ω, hf₂m ω⟩))

private lemma gradient_constr_coord_measurable (hReg : IsRegularProblem P) (e : DirEdge G)
    (fstFlag : Bool) {m : MeasurableSpace Ω} {f₁ f₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hf₁ : Measurable[m] f₁) (hf₂ : Measurable[m] f₂)
    (hf₁m : ∀ ω, f₁ ω ∈ P.domain) (hf₂m : ∀ ω, f₂ ω ∈ P.domain) :
    Measurable[m] (fun ω ↦ if fstFlag then gradient (fun z ↦ P.constr e z (f₂ ω)) (f₁ ω)
      else gradient (fun z ↦ P.constr e (f₁ ω) z) (f₂ ω)) := by
  have hrew : (fun ω ↦ if fstFlag then gradient (fun z ↦ P.constr e z (f₂ ω)) (f₁ ω)
      else gradient (fun z ↦ P.constr e (f₁ ω) z) (f₂ ω)) = fun ω ↦
      let g := gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd)
        (WithLp.toLp 2 (f₁ ω, f₂ ω))
      if fstFlag then g.fst else g.snd := by
    ext1 ω; cases fstFlag
    exacts [(gradient_constr_snd hReg e (hf₁m ω) (hf₂m ω)).symm,
      (gradient_constr_fst hReg e (hf₁m ω) (hf₂m ω)).symm]
  rw [hrew]
  have hg_meas : Measurable (gradient (fun z : PairVec d ↦ P.constr e z.fst z.snd)) := by
    borelize (PairVec d →L[ℝ] ℝ)
    exact (InnerProductSpace.toDual ℝ (PairVec d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ _)
  have hproj : Continuous (fun g : PairVec d ↦ if fstFlag then g.fst else g.snd) := by
    cases fstFlag <;> [exact continuous_snd.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous;
      exact continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous]
  exact (hproj.measurable.comp hg_meas).comp ((WithLp.measurable_toLp 2 _).comp (hf₁.prodMk hf₂))

lemma memLp_dualGradBanditL_step [MeasurableSpace Ω] (hA1 : AssumpA1 P R) (hA4 : AssumpA4 P)
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) :
    MemLp (fun ω ↦ dualGradBanditL P δ η (banditPrimalState C src δ η t ω)
      (banditDualState C src δ η t ω)) 2 src.prob := by
  have hx := banditPrimalState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t
  have hl := banditDualState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t
  have hx_mem := banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t
  have hmeas : Measurable (fun ω ↦ dualGradBanditL P δ η (banditPrimalState C src δ η t ω)
      (banditDualState C src δ η t ω)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun e ↦
      (constr_pair_measurable hReg e ((PiLp.continuous_apply 2 _ e.src).measurable.comp hx)
        ((PiLp.continuous_apply 2 _ e.dst).measurable.comp hx)
        (fun ω ↦ hx_mem ω e.src) (fun ω ↦ hx_mem ω e.dst)).sub
      ((continuous_const_mul (δ * η)).measurable.comp
        ((PiLp.continuous_apply 2 _ e).measurable.comp hl)))
  obtain ⟨B, _, hB⟩ := norm_banditDualState_le C src δ η hA1 hA4 hA5 hζ0 hζr t
  exact MemLp.of_bound hmeas.aestronglyMeasurable
    (Real.sqrt (constrValNormSq P) + |δ * η| * B) (Eventually.of_forall fun ω ↦
      (norm_dualGradBanditL_le δ η (hx_mem ω) hA4 _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg _))))

private lemma banditGradEst_norm_sq_le (hA1 : AssumpA1 P R) (hA3 : AssumpA3 P)
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ : 0 < ζ) (hζr : ζ ≤ r)
    (u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (ξ : ∀ i, Ξ i)
    {x : PrimalVec n d} (hx : x ∈ primalSet (shrunkSet P.domain y₀ r ζ)) (lam : DualVec G) :
    ‖banditGradEst P ζ u ξ x lam‖ ^ 2 ≤ (1 + (dirEdgeCount G : ℝ)) *
      (((d : ℝ) ^ 2 / (4 * ζ ^ 2)) * ∑ i : Fin n,
          (P.cost i (x i + ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i) -
            P.cost i (x i - ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i)) ^ 2 +
        4 * constrLipMax P ^ 2 * ‖lam‖ ^ 2) := by
  have hx_dom : x ∈ primalSet P.domain := fun i ↦ shrunkSet_subset hA1 hA5 hζ.le hζr (hx i)
  have hcoord (i : Fin n) : ‖banditGradEst P ζ u ξ x lam i‖ ^ 2 ≤ (1 + (dirEdgeCount G : ℝ)) *
      (((d : ℝ) ^ 2 / (4 * ζ ^ 2)) *
          (P.cost i (x i + ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i) -
            P.cost i (x i - ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i)) ^ 2 +
        4 * constrLipMax P ^ 2 *
          ∑ e : DirEdge G, if e.src = i then lam e ^ 2 else 0) := by
    let outEdges : Finset (DirEdge G) := Finset.univ.filter fun e ↦ e.src = i
    have htri : ‖banditGradEst P ζ u ξ x lam i‖ ≤ ((d : ℝ) / (2 * ζ)) *
        |P.cost i (x i + ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i) -
          P.cost i (x i - ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i)| +
        ∑ e ∈ outEdges, (2 * constrLipMax P * |lam e|) := by
      rw [banditGradEst_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (u i).2, mul_one]
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num),
          ← Finset.sum_filter (p := fun e : DirEdge G ↦ e.src = i)]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le outEdges _) (by norm_num)).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e he ↦ ?_
        have hei : e.src = i := (Finset.mem_filter.mp he).2; subst hei
        rw [norm_smul, Real.norm_eq_abs, show (2 : ℝ) * constrLipMax P * |lam e| =
          2 * (|lam e| * constrLipMax P) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_grad_constr_fst_le hA3 hReg e (hx_dom e.src) (hx_dom e.dst)) (abs_nonneg _))
          (by norm_num)
    have hcs := sq_add_sum_le outEdges (((d : ℝ) / (2 * ζ)) *
      |P.cost i (x i + ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i) -
        P.cost i (x i - ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i)|)
      (fun e ↦ 2 * constrLipMax P * |lam e|)
    have hcard : (1 : ℝ) + (outEdges.card : ℝ) ≤ 1 + (dirEdgeCount G : ℝ) := by
      gcongr; rw [dirEdgeCount_def]; exact Finset.card_le_univ outEdges
    have hsq_eq : (((d : ℝ) / (2 * ζ)) *
          |P.cost i (x i + ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i) -
            P.cost i (x i - ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i)|) ^ 2 +
        ∑ e ∈ outEdges, (2 * constrLipMax P * |lam e|) ^ 2 =
        ((d : ℝ) ^ 2 / (4 * ζ ^ 2)) *
          (P.cost i (x i + ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i) -
            P.cost i (x i - ζ • (u i : EuclideanSpace ℝ (Fin d))) (ξ i)) ^ 2 +
        4 * constrLipMax P ^ 2 * ∑ e : DirEdge G, if e.src = i then lam e ^ 2 else 0 := by
      rw [← Finset.sum_filter (p := fun e : DirEdge G ↦ e.src = i), Finset.mul_sum,
        mul_pow, sq_abs]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun e _ ↦ by rw [mul_pow, mul_pow, sq_abs]; ring
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hcs.trans ?_)
    rw [hsq_eq]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2; congr 1
  rw [Finset.sum_comm, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem e.src (Finset.mem_univ _) (fun i _ hi ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Real.norm_eq_abs, sq_abs]

private lemma indep_sample_of_step [MeasurableSpace Ω]
    {src : BanditStochasticSource P Γ ν y₀ r ζ Ω} (t : ℕ) (i : Fin n) {β : Type*}
    [MeasurableSpace β] {Y : Ω → β} (hY : Measurable[banditStepSigma src t ⊔
      MeasurableSpace.comap (src.dir t i) inferInstance] Y) :
    src.sample t i ⟂ᵢ[src.prob] Y :=
  indep_of_indep_of_le (indep_sample_banditStepSigma_sup_dir src t i) le_rfl
    (measurable_iff_comap_le.mp hY)

private lemma banditGradEst_sq_int_bound [MeasurableSpace Ω] (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r)
    (hReg : IsRegularProblem P) (hζ : 0 < ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) :
    MemLp (fun ω ↦ banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
        (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)) 2 src.prob ∧
      ∫ ω, ‖banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)‖ ^ 2 ∂src.prob ≤
        4 * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P +
        4 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 *
          ∫ ω, ‖banditDualState C src δ η t ω‖ ^ 2 ∂src.prob := by
  let x := banditPrimalState C src δ η t
  let lam := banditDualState C src δ η t
  have hx_step := (banditIterates_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t).2.2.2.1
  have hx_meas := banditPrimalState_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t
  have hl_meas := banditDualState_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t
  have hgrad_meas := banditGradEst_measurable hA1 hA5 hReg hζ.le hζr (fun i ↦ src.dir_meas t i)
    (fun i ↦ src.sample_meas t i) hx_meas (banditPrimalState_mem C src δ η hA1 hA5 t) hl_meas
  have hton (i : Fin n) : Integrable (fun ω ↦ (P.cost i (x ω i + ζ • (src.dir t i ω :
        EuclideanSpace ℝ (Fin d))) (src.sample t i ω) - P.cost i (x ω i - ζ • (src.dir t i ω :
        EuclideanSpace ℝ (Fin d))) (src.sample t i ω)) ^ 2) src.prob ∧
      ∫ ω, (P.cost i (x ω i + ζ • (src.dir t i ω : EuclideanSpace ℝ (Fin d)))
          (src.sample t i ω) - P.cost i (x ω i - ζ • (src.dir t i ω :
          EuclideanSpace ℝ (Fin d))) (src.sample t i ω)) ^ 2 ∂src.prob ≤
        16 * P.objectiveBound i ^ 2 * ζ ^ 2 := by
    have hxi_step : Measurable[banditStepSigma src t] (fun ω ↦ x ω i) :=
      (PiLp.continuous_apply 2 _ i).measurable.comp hx_step
    have hpair_meas : Measurable[banditStepSigma src t ⊔
        MeasurableSpace.comap (src.dir t i) inferInstance] (fun ω ↦ (x ω i, src.dir t i ω)) :=
      (hxi_step.mono le_sup_left le_rfl).prodMk ((measurable_iff_comap_le (m₁ :=
        MeasurableSpace.comap (src.dir t i) inferInstance).mpr le_rfl).mono le_sup_right le_rfl)
    exact tonelli_cost_diff_sq_bound hA1 hA2 hA3 hA5 hReg hζ.le hζr (src.sample_meas t i)
      (src.sample_law t i) (hxi_step.mono (banditStepSigma_le src t) le_rfl)
      (fun ω ↦ banditPrimalState_mem C src δ η hA1 hA5 t ω i)
      (src.dir_meas t i) (indep_sample_of_step t i hpair_meas)
  have hlam_sq := memLp_two_sq_int (memLp_banditDualState hA1 hA5 hReg hζ.le hζr hC src δ η hA4 t)
  have hcost_sum := integrable_finsetSum Finset.univ fun i _ ↦ (hton i).1
  have hrhs_int : Integrable (fun ω ↦ (1 + (dirEdgeCount G : ℝ)) * (((d : ℝ) ^ 2 / (4 * ζ ^ 2)) *
      ∑ i : Fin n, (P.cost i (x ω i + ζ • (src.dir t i ω : EuclideanSpace ℝ (Fin d)))
          (src.sample t i ω) - P.cost i (x ω i - ζ • (src.dir t i ω :
          EuclideanSpace ℝ (Fin d))) (src.sample t i ω)) ^ 2 +
      4 * constrLipMax P ^ 2 * ‖lam ω‖ ^ 2)) src.prob :=
    ((hcost_sum.const_mul _).add (hlam_sq.const_mul _)).const_mul _
  have hgrad_sq_int : Integrable (fun ω ↦ ‖banditGradEst P ζ (fun i ↦ src.dir t i ω)
      (fun i ↦ src.sample t i ω) (x ω) (lam ω)‖ ^ 2) src.prob :=
    hrhs_int.mono' (hgrad_meas.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (banditGradEst_norm_sq_le hA1 hA3 hA5 hReg
        hζ hζr _ _ (banditPrimalState_mem C src δ η hA1 hA5 t ω) _))
  refine ⟨memLp_two_of_sq_int hgrad_meas.aestronglyMeasurable hgrad_sq_int, ?_⟩
  have hint := integral_mono hgrad_sq_int hrhs_int fun ω ↦
    banditGradEst_norm_sq_le hA1 hA3 hA5 hReg hζ hζr _ _
      (banditPrimalState_mem C src δ η hA1 hA5 t ω) _
  rw [integral_const_mul, integral_add (hcost_sum.const_mul _) (hlam_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hton i).1]
    at hint
  have hsum_le : ∑ i : Fin n, ∫ ω, (P.cost i (x ω i + ζ • (src.dir t i ω :
        EuclideanSpace ℝ (Fin d))) (src.sample t i ω) - P.cost i (x ω i - ζ • (src.dir t i ω :
        EuclideanSpace ℝ (Fin d))) (src.sample t i ω)) ^ 2 ∂src.prob ≤
      16 * ζ ^ 2 * gradNormSqSum P :=
    (Finset.sum_le_sum fun i _ ↦ (hton i).2).trans_eq <| by
      rw [gradNormSqSum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine hint.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hsum_le (by positivity)) le_rfl) (by positivity)).trans_eq ?_)
  field_simp [hζ.ne']
  ring

lemma memLp_banditGradEst_step [MeasurableSpace Ω] (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ)
    (t : ℕ) :
    MemLp (fun ω ↦ banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
      (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)) 2 src.prob := by
  rcases eq_or_lt_of_le hζ0 with rfl | hζ_pos
  · have hgrad_meas := banditGradEst_measurable hA1 hA5 hReg hζ0 hζr (fun i ↦ src.dir_meas t i)
      (fun i ↦ src.sample_meas t i)
      (banditPrimalState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t)
      (banditPrimalState_mem C src δ η hA1 hA5 t)
      (banditDualState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t)
    obtain ⟨B, hB0, hB⟩ := norm_banditDualState_le C src δ η hA1 hA4 hA5 hζ0 hζr t
    have hcm := constrLipMax_nonneg P fun e ↦ (hA3.2.2.1 e).le
    refine MemLp.of_bound hgrad_meas.aestronglyMeasurable
      (2 * Real.sqrt (n : ℝ) * (dirEdgeCount G : ℝ) * constrLipMax P * B)
      (Eventually.of_forall fun ω ↦ ?_)
    let x := banditPrimalState C src δ η t ω
    let lam := banditDualState C src δ η t ω
    have hx_dom := banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t ω
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2]
    have hcoord (i : Fin n) : ‖banditGradEst P 0 (fun j ↦ src.dir t j ω)
        (fun j ↦ src.sample t j ω) x lam i‖ ≤ 2 * (dirEdgeCount G : ℝ) * constrLipMax P * B := by
      rw [banditGradEst_apply, mul_zero, div_zero, zero_smul, zero_add, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      have hsum : ‖∑ e : DirEdge G, if e.src = i then
          lam e • gradient (fun z ↦ P.constr e z (x e.dst)) (x i) else 0‖ ≤
          (dirEdgeCount G : ℝ) * (B * constrLipMax P) := by
        refine (norm_sum_le Finset.univ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
          (B * constrLipMax P) fun e _ ↦ ?_).trans_eq ?_)
        · split_ifs with hei
          · subst hei; rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((PiLp.norm_apply_le lam e).trans (hB ω))
              (norm_grad_constr_fst_le hA3 hReg e (hx_dom e.src) (hx_dom e.dst))
              (norm_nonneg _) hB0
          · rw [norm_zero]; exact mul_nonneg hB0 hcm
        · rw [Finset.card_univ, ← dirEdgeCount_def, nsmul_eq_mul]
      linarith
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  · exact (banditGradEst_sq_int_bound hA1 hA2 hA3 hA4 hA5 hReg hζ_pos hζr hC src δ η t).1

private noncomputable def projClosedBall (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨Optimization.metricProj (Metric.closedBall 0 1) u, Optimization.metricProj_mem
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ isClosed_closedBall (convex_closedBall 0 1) u⟩

private lemma measurable_projClosedBall (d : ℕ) : Measurable (projClosedBall d) :=
  (Optimization.continuous_metricProj _).measurable.subtype_mk

private lemma projClosedBall_eq_of_mem {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.closedBall 0 1) : (projClosedBall d u).1 = u :=
  Optimization.metricProj_eq_self hu

lemma ballSmoothedFun_cost_measurable (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r)
    (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) (i : Fin n) :
    Measurable (fun p : shrunkSet P.domain y₀ r ζ × Ξ i ↦
      NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z p.2) p.1.1) := by
  have : Nonempty (shrunkSet P.domain y₀ r ζ) := ⟨⟨y₀, center_mem_shrunkSet hA5⟩⟩
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let μB := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
  have : IsProbabilityMeasure μB := isProbabilityMeasure_uniformBallMeasure zero_le_one
  rw [show (fun p : shrunkSet P.domain y₀ r ζ × Ξ i ↦
      NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z p.2) p.1.1) = fun p ↦
        NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) p.2) p.1.1 from
    funext fun p ↦ (ballSmoothedFun_cost_metricProj_eq hA1 hA5 hζ0 hζr i p.2 p.1.2).symm]
  refine measurable_of_continuous_left_of_measurable_denseSeq
    (TopologicalSpace.denseRange_denseSeq _) (fun ξ ↦ ?_) (fun k ↦ ?_)
  · have hc := continuous_cost_metricProj hA1 hReg i ξ
    rcases eq_or_lt_of_le hζ0 with rfl | hζ_pos
    · have h0 : (fun x : shrunkSet P.domain y₀ r 0 ↦ NonsmoothOptimization.ballSmoothedFun 0
          (fun w ↦ P.cost i (Optimization.metricProj P.domain w) ξ) x.1) =
          fun x ↦ P.cost i (Optimization.metricProj P.domain x.1) ξ :=
        funext fun _ ↦ NonsmoothOptimization.ballSmoothedFun_zero_radius _ _
      change Continuous (fun x : shrunkSet P.domain y₀ r 0 ↦ NonsmoothOptimization.ballSmoothedFun 0
        (fun w ↦ P.cost i (Optimization.metricProj P.domain w) ξ) x.1)
      rw [h0]; exact hc.comp continuous_subtype_val
    · exact (NonsmoothOptimization.contDiff_ballSmoothedFun_of_continuous
        hc hζ_pos).continuous.comp continuous_subtype_val
  · let q := TopologicalSpace.denseSeq (shrunkSet P.domain y₀ r ζ) k
    let f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → Ξ i → ℝ := fun u ξ ↦
      P.cost i (Optimization.metricProj P.domain (q.1 + ζ • u.1)) ξ
    have hf_meas : Measurable (Function.uncurry f) :=
      measurable_of_continuous_left_of_measurable_denseSeq (TopologicalSpace.denseRange_denseSeq _)
        (fun ξ ↦ (continuous_cost_metricProj hA1 hReg i ξ).comp (continuous_const.add
          (continuous_subtype_val.const_smul ζ)))
        (fun j ↦ by
          let u := TopologicalSpace.denseSeq (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) j
          have hu1 : ‖u.1‖ ≤ 1 := by simpa only [mem_closedBall_zero_iff] using u.2
          have hmem := add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr q.2 hu1
          rw [show (fun ξ ↦ Function.uncurry f (u, ξ)) = fun ξ ↦ P.cost i (q.1 + ζ • u.1) ξ from
            funext fun ξ ↦ by dsimp only [f, Function.uncurry]; rw [Optimization.metricProj_eq_self
              hmem]]
          exact (hReg.2.1 i (q.1 + ζ • u.1) hmem).1)
    let g : EuclideanSpace ℝ (Fin d) → Ξ i → ℝ := fun u ξ ↦ f (projClosedBall d u) ξ
    have hg_meas : StronglyMeasurable (Function.uncurry g) :=
      (hf_meas.comp ((measurable_projClosedBall d).prodMap measurable_id)).stronglyMeasurable
    have heq : (fun ξ ↦ NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) ξ) q.1) =
        fun ξ ↦ ∫ u, g u ξ ∂μB := funext fun ξ ↦ by
      rw [NonsmoothOptimization.ballSmoothedFun_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1]
        with u hu
      simp only [g, f, projClosedBall_eq_of_mem hu]
    rw [heq]
    exact (hg_meas.integral_prod_left).measurable

private lemma gradient_ballSmoothedFun_cost_measurable (hA1 : AssumpA1 P R)
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ : 0 < ζ) (hζr : ζ ≤ r) (i : Fin n) :
    Measurable (fun p : shrunkSet P.domain y₀ r ζ × Ξ i ↦
      gradient (NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) p.2)) p.1.1) := by
  by_cases hd : d = 0
  · subst hd
    rw [show (fun p : shrunkSet P.domain y₀ r ζ × Ξ i ↦
        gradient (NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) p.2)) p.1.1) =
        fun _ ↦ 0 from funext fun _ ↦ Subsingleton.elim _ _]
    exact measurable_const
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : Nonempty (shrunkSet P.domain y₀ r ζ) := ⟨⟨y₀, center_mem_shrunkSet hA5⟩⟩
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hd_pos⟩ 1, ?_⟩⟩
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_eq_single ⟨0, hd_pos⟩ (fun k _ hk ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · simp [EuclideanSpace.single, hk]
    · simp [EuclideanSpace.single]
  let μS := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have : IsProbabilityMeasure μS := isProbabilityMeasure_uniformSphereMeasure
  let c_d : ℝ := (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / (2 * ζ)
  refine measurable_of_continuous_left_of_measurable_denseSeq
    (TopologicalSpace.denseRange_denseSeq _) (fun ξ ↦ ?_) (fun k ↦ ?_)
  · have hc := continuous_cost_metricProj hA1 hReg i ξ
    rw [show (fun x : shrunkSet P.domain y₀ r ζ ↦
        gradient (NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) ξ)) x.1) =
        fun x ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          NonsmoothOptimization.twoPointEstimator
            (fun z ↦ P.cost i (Optimization.metricProj P.domain z) ξ) ζ x.1 (u : _) ∂μS from
        funext fun x ↦ NonsmoothOptimization.gradient_ballSmoothedFun_of_continuous hc hζ x.1]
    exact (NonsmoothOptimization.continuous_integral_twoPointEstimator hc ζ).comp
      continuous_subtype_val
  · let q := TopologicalSpace.denseSeq (shrunkSet P.domain y₀ r ζ) k
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Ξ i →
        EuclideanSpace ℝ (Fin d) := fun u ξ ↦
      NonsmoothOptimization.twoPointEstimator
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) ξ) ζ q.1 (u : _)
    have hf_meas : StronglyMeasurable (Function.uncurry f) := by
      refine (measurable_of_continuous_left_of_measurable_denseSeq
        (TopologicalSpace.denseRange_denseSeq _) (fun ξ ↦ ?_) (fun j ↦ ?_)).stronglyMeasurable
      · have hc := continuous_cost_metricProj hA1 hReg i ξ
        simp only [f, NonsmoothOptimization.twoPointEstimator_def]
        exact (((hc.comp (continuous_const.add (continuous_subtype_val.const_smul ζ))).sub
          (hc.comp (continuous_const.sub (continuous_subtype_val.const_smul ζ)))).smul
            continuous_subtype_val).const_smul c_d
      · let u := TopologicalSpace.denseSeq (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) j
        have hu1 : ‖(u : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
          rw [mem_sphere_zero_iff_norm.mp u.2]
        have hmem_p := add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr q.2 hu1
        have hmem_m := sub_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr q.2 hu1
        have hm_plus := (hReg.2.1 i _ hmem_p).1
        have hm_minus := (hReg.2.1 i _ hmem_m).1
        rw [show (fun ξ ↦ Function.uncurry f (u, ξ)) = fun ξ ↦ c_d • ((P.cost i
            (q.1 + ζ • (u : EuclideanSpace ℝ (Fin d))) ξ - P.cost i
            (q.1 - ζ • (u : EuclideanSpace ℝ (Fin d))) ξ) • (u : EuclideanSpace ℝ (Fin d))) from
          funext fun ξ ↦ by
            simp only [Function.uncurry, f, NonsmoothOptimization.twoPointEstimator_def, c_d,
              Optimization.metricProj_eq_self hmem_p, Optimization.metricProj_eq_self hmem_m]]
        exact ((hm_plus.sub hm_minus).smul
          (measurable_const (a := (u : EuclideanSpace ℝ (Fin d))))).const_smul c_d
    rw [show (fun ξ ↦ gradient (NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) ξ)) q.1) =
        fun ξ ↦ ∫ u, f u ξ ∂μS from funext fun ξ ↦
          NonsmoothOptimization.gradient_ballSmoothedFun_of_continuous
            (continuous_cost_metricProj hA1 hReg i ξ) hζ q.1]
    exact (hf_meas.integral_prod_left).measurable

private lemma gradient_ballSmoothedFun_step_memLp [MeasurableSpace Ω] (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (hζ : 0 < ζ) (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ)
    (t : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ gradient (NonsmoothOptimization.ballSmoothedFun ζ
      (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)))
      (banditPrimalState C src δ η t ω i)) 2 src.prob := by
  let x := banditPrimalState C src δ η t
  have hx_step : Measurable[banditStepSigma src t] (fun ω ↦ x ω i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp
      (banditIterates_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t).2.2.2.1
  have hx_meas : Measurable (fun ω ↦ x ω i) := hx_step.mono (banditStepSigma_le src t) le_rfl
  have hg_meas : Measurable (fun ω ↦ gradient (NonsmoothOptimization.ballSmoothedFun ζ
      (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω))) (x ω i)) :=
    (gradient_ballSmoothedFun_cost_measurable hA1 hA5 hReg hζ hζr i).comp
      ((hx_meas.subtype_mk (h := fun ω ↦ banditPrimalState_mem C src δ η hA1 hA5 t ω i)).prodMk
        (src.sample_meas t i))
  by_cases hd : d = 0
  · subst hd
    rw [show (fun ω ↦ gradient (NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)))
        (x ω i)) = fun _ ↦ 0 from funext fun _ ↦ Subsingleton.elim _ _]
    exact MemLp.zero
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let μS := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have : IsProbabilityMeasure μS := isProbabilityMeasure_uniformSphereMeasure
  have hest_eq (ω : Ω) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      NonsmoothOptimization.twoPointEstimator
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω))
          ζ (x ω i) (u : EuclideanSpace ℝ (Fin d)) =
        NonsmoothOptimization.twoPointEstimator (fun z ↦ P.cost i z (src.sample t i ω))
          ζ (x ω i) (u : EuclideanSpace ℝ (Fin d)) := by
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by rw [mem_sphere_zero_iff_norm.mp u.2]
    rw [NonsmoothOptimization.twoPointEstimator_def, NonsmoothOptimization.twoPointEstimator_def,
      Optimization.metricProj_eq_self (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr
        (banditPrimalState_mem C src δ η hA1 hA5 t ω i) hu1),
      Optimization.metricProj_eq_self (sub_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr
        (banditPrimalState_mem C src δ η hA1 hA5 t ω i) hu1)]
  have hnorm_le (ω : Ω) : ‖gradient (NonsmoothOptimization.ballSmoothedFun ζ
      (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω))) (x ω i)‖ ^ 2 ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖NonsmoothOptimization.twoPointEstimator
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω))
          ζ (x ω i) (u : _)‖ ^ 2 ∂μS := by
    have hc := continuous_cost_metricProj hA1 hReg i (src.sample t i ω)
    rw [NonsmoothOptimization.gradient_ballSmoothedFun_of_continuous hc hζ (x ω i)]
    let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) := fun u ↦
      NonsmoothOptimization.twoPointEstimator
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω))
        ζ (x ω i) (u : _)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm φ) 2).trans
      (sq_integral_le_integral_sq
        (NonsmoothOptimization.integrable_twoPointEstimator hc ζ (x ω i)).norm
        (NonsmoothOptimization.integrable_norm_twoPointEstimator_sq hc ζ (x ω i)))
  let Φ : Ω × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖NonsmoothOptimization.twoPointEstimator
      (fun z ↦ P.cost i z (src.sample t i p.1)) ζ (x p.1 i) (p.2 : _)‖ ^ 2)
  have hΦ_meas : Measurable Φ := by
    have hx_fst : Measurable (fun p : Ω × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        x p.1 i) := hx_meas.comp measurable_fst
    have hu_snd : Measurable (fun p : Ω × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (p.2 : EuclideanSpace ℝ (Fin d))) := continuous_subtype_val.measurable.comp measurable_snd
    have hξ_fst : Measurable (fun p : Ω × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        src.sample t i p.1) := (src.sample_meas t i).comp measurable_fst
    have hc1 := (caratheodory_cost_measurable hReg i).comp
      (((hx_fst.add (hu_snd.const_smul ζ)).subtype_mk (h := fun p ↦
        add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr
          (banditPrimalState_mem C src δ η hA1 hA5 t p.1 i)
          (by rw [mem_sphere_zero_iff_norm.mp p.2.2]))).prodMk hξ_fst)
    have hc2 := (caratheodory_cost_measurable hReg i).comp
      (((hx_fst.sub (hu_snd.const_smul ζ)).subtype_mk (h := fun p ↦
        sub_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr
          (banditPrimalState_mem C src δ η hA1 hA5 t p.1 i)
          (by rw [mem_sphere_zero_iff_norm.mp p.2.2]))).prodMk hξ_fst)
    have hest : Measurable (fun p : Ω × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        NonsmoothOptimization.twoPointEstimator (fun z ↦ P.cost i z (src.sample t i p.1))
          ζ (x p.1 i) (p.2 : _)) := by
      simp only [NonsmoothOptimization.twoPointEstimator_def]
      exact ((hc1.sub hc2).smul hu_snd).const_smul
        ((finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / (2 * ζ))
    exact ENNReal.measurable_ofReal.comp ((hest.norm).pow_const 2)
  have hlin_u (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ∫⁻ ω, Φ (ω, u) ∂src.prob ≤ ENNReal.ofReal (4 * (d : ℝ) ^ 2 * P.objectiveBound i ^ 2) := by
    obtain ⟨hint_u, hbd_u⟩ := tonelli_cost_diff_sq_bound hA1 hA2 hA3 hA5 hReg hζ.le hζr
      (src.sample_meas t i) (src.sample_law t i) hx_meas
      (fun ω ↦ banditPrimalState_mem C src δ η hA1 hA5 t ω i) measurable_const
      (indep_sample_of_step t i ((hx_step.mono le_sup_left le_rfl).prodMk measurable_const))
    have hrew : (fun ω ↦ ‖NonsmoothOptimization.twoPointEstimator (fun z ↦ P.cost i z
        (src.sample t i ω)) ζ (x ω i) (u : _)‖ ^ 2) = fun ω ↦ ((d : ℝ) ^ 2 / (4 * ζ ^ 2)) *
        (P.cost i (x ω i + ζ • (u : _)) (src.sample t i ω) -
          P.cost i (x ω i - ζ • (u : _)) (src.sample t i ω)) ^ 2 := funext fun ω ↦ by
      rw [NonsmoothOptimization.twoPointEstimator_def, finrank_euclideanSpace_fin, norm_smul,
        norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp u.2, mul_one, mul_pow, sq_abs]; ring
    have hint_est : Integrable (fun ω ↦ ‖NonsmoothOptimization.twoPointEstimator
        (fun z ↦ P.cost i z (src.sample t i ω)) ζ (x ω i) (u : _)‖ ^ 2) src.prob :=
      hrew ▸ hint_u.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_est (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hrew, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hbd_u (by positivity)).trans_eq ?_
    field_simp [hζ.ne']; ring
  have hlin : ∫⁻ ω, ENNReal.ofReal (‖gradient (NonsmoothOptimization.ballSmoothedFun ζ
      (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω))) (x ω i)‖ ^ 2)
      ∂src.prob ≤ ENNReal.ofReal (4 * (d : ℝ) ^ 2 * P.objectiveBound i ^ 2) := by
    calc ∫⁻ ω, ENNReal.ofReal (‖gradient (NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)))
          (x ω i)‖ ^ 2) ∂src.prob
        ≤ ∫⁻ ω, ∫⁻ u, Φ (ω, u) ∂μS ∂src.prob := lintegral_mono fun ω ↦ by
            have hle := ENNReal.ofReal_le_ofReal (hnorm_le ω)
            have hsq_int := NonsmoothOptimization.integrable_norm_twoPointEstimator_sq
              (continuous_cost_metricProj hA1 hReg i (src.sample t i ω)) ζ (x ω i)
            rw [ofReal_integral_eq_lintegral_ofReal hsq_int
              (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hle
            simpa only [Φ, hest_eq] using hle
      _ = ∫⁻ u, ∫⁻ ω, Φ (ω, u) ∂src.prob ∂μS :=
            lintegral_lintegral_swap (f := fun ω u ↦ Φ (ω, u)) hΦ_meas.aemeasurable
      _ ≤ ∫⁻ _, ENNReal.ofReal (4 * (d : ℝ) ^ 2 * P.objectiveBound i ^ 2) ∂μS :=
            lintegral_mono hlin_u
      _ = ENNReal.ofReal (4 * (d : ℝ) ^ 2 * P.objectiveBound i ^ 2) := by simp
  exact (memLp_sq_of_lintegral_le hg_meas (by positivity) hlin).1

lemma memLp_primalGradBanditL_step [MeasurableSpace Ω] (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (hζ : 0 < ζ) (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ)
    (t : ℕ) :
    MemLp (fun ω ↦ primalGradBanditL P ζ (fun i ↦ src.sample t i ω)
      (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)) 2 src.prob := by
  let x := banditPrimalState C src δ η t
  let lam := banditDualState C src δ η t
  have hx_meas := banditPrimalState_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t
  have hl_meas := banditDualState_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t
  have hx_dom := banditPrimalState_mem_domain C src δ η hA1 hA5 hζ.le hζr t
  have hedge_sum_meas (i : Fin n) : Measurable (fun ω ↦ ∑ e : DirEdge G,
      ((if e.src = i then lam ω e • gradient (fun z ↦ P.constr e z (x ω e.dst)) (x ω i) else 0) +
       (if e.dst = i then lam ω e • gradient (fun z ↦ P.constr e (x ω e.src) z) (x ω i)
         else 0))) := by
    refine Finset.measurable_sum Finset.univ fun e _ ↦ Measurable.add ?_ ?_
    · by_cases he : e.src = i <;> simp only [he, ↓reduceIte]
      · refine ((PiLp.continuous_apply 2 _ e).measurable.comp hl_meas).smul ?_
        simpa using gradient_constr_coord_measurable hReg e true
          ((PiLp.continuous_apply 2 _ i).measurable.comp hx_meas)
          ((PiLp.continuous_apply 2 _ e.dst).measurable.comp hx_meas)
          (fun ω ↦ hx_dom ω i) (fun ω ↦ hx_dom ω e.dst)
      · exact measurable_const
    · by_cases he : e.dst = i <;> simp only [he, ↓reduceIte]
      · refine ((PiLp.continuous_apply 2 _ e).measurable.comp hl_meas).smul ?_
        simpa using gradient_constr_coord_measurable hReg e false
          ((PiLp.continuous_apply 2 _ e.src).measurable.comp hx_meas)
          ((PiLp.continuous_apply 2 _ i).measurable.comp hx_meas)
          (fun ω ↦ hx_dom ω e.src) (fun ω ↦ hx_dom ω i)
      · exact measurable_const
  obtain ⟨B, hB0, hB⟩ := norm_banditDualState_le C src δ η hA1 hA4 hA5 hζ.le hζr t
  have hcm := constrLipMax_nonneg P fun e' ↦ (hA3.2.2.1 e').le
  have hcoord (i : Fin n) : MemLp (fun ω ↦ primalGradBanditL P ζ (fun j ↦ src.sample t j ω)
      (x ω) (lam ω) i) 2 src.prob := by
    have hcost := gradient_ballSmoothedFun_step_memLp hA1 hA2 hA3 hA5 hReg hζ hζr hC src δ η t i
    have hsum_mem : MemLp (fun ω ↦ ∑ e : DirEdge G,
        ((if e.src = i then lam ω e • gradient (fun z ↦ P.constr e z (x ω e.dst)) (x ω i) else 0) +
         (if e.dst = i then lam ω e • gradient (fun z ↦ P.constr e (x ω e.src) z) (x ω i)
           else 0))) 2 src.prob := by
      refine MemLp.of_bound (hedge_sum_meas i).aestronglyMeasurable
        ((dirEdgeCount G : ℝ) * (2 * B * constrLipMax P)) (Eventually.of_forall fun ω ↦ ?_)
      refine (norm_sum_le Finset.univ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
        (2 * B * constrLipMax P) fun e _ ↦ ?_).trans_eq ?_)
      · have hlam_bd : |lam ω e| ≤ B := (PiLp.norm_apply_le (lam ω) e).trans (hB ω)
        have h1 : ‖if e.src = i then lam ω e • gradient (fun z ↦ P.constr e z (x ω e.dst)) (x ω i)
            else 0‖ ≤ B * constrLipMax P := by
          split_ifs with he
          · subst he; rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hlam_bd
              (norm_grad_constr_fst_le hA3 hReg e (hx_dom ω e.src) (hx_dom ω e.dst))
              (norm_nonneg _) hB0
          · rw [norm_zero]; exact mul_nonneg hB0 hcm
        have h2 : ‖if e.dst = i then lam ω e • gradient (fun z ↦ P.constr e (x ω e.src) z) (x ω i)
            else 0‖ ≤ B * constrLipMax P := by
          split_ifs with he
          · subst he; rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hlam_bd
              (norm_grad_constr_snd_le hA3 hReg e (hx_dom ω e.src) (hx_dom ω e.dst))
              (norm_nonneg _) hB0
          · rw [norm_zero]; exact mul_nonneg hB0 hcm
        exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      · rw [Finset.card_univ, ← dirEdgeCount_def, nsmul_eq_mul]
    rw [show (fun ω ↦ primalGradBanditL P ζ (fun j ↦ src.sample t j ω) (x ω) (lam ω) i) =
        fun ω ↦ gradient (NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω))) (x ω i) +
          ∑ e : DirEdge G, ((if e.src = i then
            lam ω e • gradient (fun z ↦ P.constr e z (x ω e.dst)) (x ω i) else 0) +
          (if e.dst = i then lam ω e • gradient (fun z ↦ P.constr e (x ω e.src) z) (x ω i)
            else 0)) from funext fun ω ↦ primalGradBanditL_apply _ _ _ _ _ _]
    exact hcost.add hsum_mem
  have hmeas_all : Measurable (fun ω ↦ primalGradBanditL P ζ (fun i ↦ src.sample t i ω)
      (x ω) (lam ω)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
      ((gradient_ballSmoothedFun_cost_measurable hA1 hA5 hReg hζ hζr i).comp
        ((((PiLp.continuous_apply 2 _ i).measurable.comp hx_meas).subtype_mk
          (h := fun ω ↦ banditPrimalState_mem C src δ η hA1 hA5 t ω i)).prodMk
          (src.sample_meas t i))).add (hedge_sum_meas i))
  have hsq_all : Integrable (fun ω ↦ ‖primalGradBanditL P ζ (fun i ↦ src.sample t i ω)
      (x ω) (lam ω)‖ ^ 2) src.prob := by
    rw [show (fun ω ↦ ‖primalGradBanditL P ζ (fun i ↦ src.sample t i ω) (x ω) (lam ω)‖ ^ 2) =
        fun ω ↦ ∑ i : Fin n, ‖primalGradBanditL P ζ (fun j ↦ src.sample t j ω)
          (x ω) (lam ω) i‖ ^ 2 from funext fun ω ↦ by rw [PiLp.norm_sq_eq_of_L2]]
    exact integrable_finsetSum Finset.univ fun i _ ↦ memLp_two_sq_int (hcoord i)
  exact memLp_two_of_sq_int hmeas_all.aestronglyMeasurable hsq_all

lemma integrable_banditLagrangian_step [MeasurableSpace Ω] (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r)
    (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ)
    {x : Ω → PrimalVec n d} (hx_step : Measurable[banditStepSigma src t] x)
    (hx_mem : ∀ ω, x ω ∈ primalSet (shrunkSet P.domain y₀ r ζ))
    {lam : Ω → DualVec G} (hlam_meas : Measurable lam)
    (hlam_bd : ∃ B : ℝ, ∀ ω, ‖lam ω‖ ≤ B) :
    Integrable (fun ω ↦ banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω) (x ω) (lam ω))
      src.prob := by
  have hx_meas : Measurable x := hx_step.mono (banditStepSigma_le src t) le_rfl
  have hx_dom : ∀ ω, x ω ∈ primalSet P.domain := fun ω i ↦
    shrunkSet_subset hA1 hA5 hζ0 hζr (hx_mem ω i)
  let μB := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
  have : IsProbabilityMeasure μB := isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hcost_int (i : Fin n) : Integrable (fun ω ↦ NonsmoothOptimization.ballSmoothedFun ζ
      (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)) (x ω i))
      src.prob := by
    have hsm_eq (ω : Ω) : NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)) (x ω i) =
        NonsmoothOptimization.ballSmoothedFun ζ (fun z ↦ P.cost i z (src.sample t i ω)) (x ω i) :=
      ballSmoothedFun_cost_metricProj_eq hA1 hA5 hζ0 hζr i (src.sample t i ω) (hx_mem ω i)
    have hmeas_sm : Measurable (fun ω ↦ NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)) (x ω i)) := by
      simp_rw [hsm_eq]
      exact (ballSmoothedFun_cost_measurable hA1 hA5 hReg hζ0 hζr i).comp
        ((((PiLp.continuous_apply 2 _ i).measurable.comp hx_meas).subtype_mk
          (h := fun ω ↦ hx_mem ω i)).prodMk (src.sample_meas t i))
    have hy0_int : Integrable (fun ω ↦ P.cost i y₀ (src.sample t i ω)) src.prob :=
      (integrable_map_measure (hReg.2.1 i y₀ hA5.center_mem).1.aestronglyMeasurable
        (src.sample_meas t i).aemeasurable).1 (by
          rw [src.sample_law t i]; exact (hReg.2.1 i y₀ hA5.center_mem).2)
    have hdiff_meas : Measurable (fun ω ↦ NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)) (x ω i) -
        P.cost i y₀ (src.sample t i ω)) :=
      hmeas_sm.sub ((hReg.2.1 i y₀ hA5.center_mem).1.comp (src.sample_meas t i))
    have h1n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast i.pos)
    have hdiff_bound (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ P.domain) :
        ∫ ξ, |P.cost i z ξ - P.cost i y₀ ξ| ∂P.sampleLaw i ≤ 4 * P.objectiveBound i * R := by
      have : IsProbabilityMeasure (P.sampleLaw i) := hReg.1 i
      have hsq_bd : ∫ ξ, |P.cost i z ξ - P.cost i y₀ ξ| ^ 2 ∂P.sampleLaw i ≤
          (4 * P.objectiveBound i * R) ^ 2 := by
        simp_rw [sq_abs]
        have hf5 := fact5_cost_diff_sq_bound (i := i) hA2 hA3 hReg hz hA5.center_mem
        have hz_le : ‖z‖ ≤ R := (hA1.2.2.2.2 z hz).trans (div_le_self hA1.2.2.2.1.le h1n)
        have hy_le : ‖y₀‖ ≤ R :=
          (hA1.2.2.2.2 y₀ hA5.center_mem).trans (div_le_self hA1.2.2.2.1.le h1n)
        have hsq_diff : ‖z - y₀‖ ^ 2 ≤ (2 * R) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le z y₀).trans (by linarith)) 2
        exact hf5.trans ((mul_le_mul_of_nonneg_left hsq_diff (by positivity)).trans_eq (by ring))
      have hint_abs : Integrable (fun ξ ↦ |P.cost i z ξ - P.cost i y₀ ξ|) (P.sampleLaw i) :=
        ((hReg.2.1 i z hz).2.sub (hReg.2.1 i y₀ hA5.center_mem).2).abs
      have hint_sq : Integrable (fun ξ ↦ |P.cost i z ξ - P.cost i y₀ ξ| ^ 2) (P.sampleLaw i) := by
        simp_rw [sq_abs]; exact integrable_cost_sub_sq hA2 hA3 hReg hz hA5.center_mem
      exact (abs_le_of_sq_le_sq' ((sq_integral_le_integral_sq hint_abs hint_sq).trans hsq_bd)
        (mul_nonneg (mul_nonneg (by norm_num) (hA3.1 i).le) hA1.2.2.2.1.le)).2
    let Φ : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal |P.cost i (x p.1 i + ζ • (projClosedBall d p.2).1) (src.sample t i p.1) -
        P.cost i y₀ (src.sample t i p.1)|
    have hΦ_meas : Measurable Φ := by
      have hxi_fst : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ x p.1 i) :=
        ((PiLp.continuous_apply 2 _ i).measurable.comp hx_meas).comp measurable_fst
      have hu_snd : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦
          (projClosedBall d p.2).1) :=
        continuous_subtype_val.measurable.comp ((measurable_projClosedBall d).comp measurable_snd)
      have hξ_fst : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ src.sample t i p.1) :=
        (src.sample_meas t i).comp measurable_fst
      have hmem (p : Ω × EuclideanSpace ℝ (Fin d)) :=
        add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr (hx_mem p.1 i)
          (by simpa only [mem_closedBall_zero_iff] using (projClosedBall d p.2).2)
      have hc1 := (caratheodory_cost_measurable hReg i).comp
        (((hxi_fst.add (hu_snd.const_smul ζ)).subtype_mk (h := hmem)).prodMk hξ_fst)
      have hc2 := (hReg.2.1 i y₀ hA5.center_mem).1.comp hξ_fst
      exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hc1.sub hc2))
    have hlin_u (u : EuclideanSpace ℝ (Fin d)) :
        ∫⁻ ω, Φ (ω, u) ∂src.prob ≤ ENNReal.ofReal (4 * P.objectiveBound i * R) := by
      let z : Ω → P.domain := fun ω ↦ ⟨x ω i + ζ • (projClosedBall d u).1,
        add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr (hx_mem ω i)
          (by simpa only [mem_closedBall_zero_iff] using (projClosedBall d u).2)⟩
      have hz_step : Measurable[banditStepSigma src t] z :=
        (((PiLp.continuous_apply 2 _ i).measurable.comp hx_step).add measurable_const).subtype_mk
      have hz_meas : Measurable z := hz_step.mono (banditStepSigma_le src t) le_rfl
      have hind : src.sample t i ⟂ᵢ[src.prob] z :=
        indep_sample_of_step t i (hz_step.mono le_sup_left le_rfl)
      have hmap : src.prob.map (fun ω ↦ (src.sample t i ω, z ω)) =
          (P.sampleLaw i).prod (src.prob.map z) := by
        rw [hind.map_prod_eq_prod_map_map (src.sample_meas t i).aemeasurable hz_meas.aemeasurable,
          src.sample_law t i]
      let ψ : Ξ i × P.domain → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal |P.cost i p.2.1 p.1 - P.cost i y₀ p.1|
      have hψ_meas : Measurable ψ := ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          (((caratheodory_cost_measurable hReg i).comp (measurable_snd.prodMk measurable_fst)).sub
            ((hReg.2.1 i y₀ hA5.center_mem).1.comp measurable_fst)))
      have : IsProbabilityMeasure (P.sampleLaw i) := hReg.1 i
      have : IsProbabilityMeasure (src.prob.map z) :=
        ⟨by rw [Measure.map_apply hz_meas .univ]; simp⟩
      change ∫⁻ ω, ψ (src.sample t i ω, z ω) ∂src.prob ≤ _
      rw [← lintegral_map hψ_meas ((src.sample_meas t i).prodMk hz_meas), hmap,
        lintegral_prod_symm _ hψ_meas.aemeasurable]
      calc ∫⁻ w : P.domain, ∫⁻ ξ : Ξ i, ψ (ξ, w) ∂(P.sampleLaw i) ∂(src.prob.map z)
          = ∫⁻ w : P.domain, ENNReal.ofReal (∫ ξ, |P.cost i w.1 ξ - P.cost i y₀ ξ| ∂P.sampleLaw i)
              ∂(src.prob.map z) := lintegral_congr fun w ↦
            (ofReal_integral_eq_lintegral_ofReal
              (((hReg.2.1 i w.1 w.2).2.sub (hReg.2.1 i y₀ hA5.center_mem).2).abs)
              (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
        _ ≤ ∫⁻ _ : P.domain, ENNReal.ofReal (4 * P.objectiveBound i * R) ∂(src.prob.map z) :=
            lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hdiff_bound w.1 w.2)
        _ = ENNReal.ofReal (4 * P.objectiveBound i * R) := by simp
    have hdiff_fin : HasFiniteIntegral (fun ω ↦ NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)) (x ω i) -
        P.cost i y₀ (src.sample t i ω)) src.prob := by
      rw [hasFiniteIntegral_iff_eNorm]
      have hlin_diff : ∫⁻ ω, ‖NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)) (x ω i) -
            P.cost i y₀ (src.sample t i ω)‖ₑ ∂src.prob ≤
          ENNReal.ofReal (4 * P.objectiveBound i * R) := by
        calc ∫⁻ ω, ‖NonsmoothOptimization.ballSmoothedFun ζ
              (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω))
              (x ω i) - P.cost i y₀ (src.sample t i ω)‖ₑ ∂src.prob
            ≤ ∫⁻ ω, ∫⁻ u, Φ (ω, u) ∂μB ∂src.prob := lintegral_mono fun ω ↦ by
              rw [Real.eNorm_eq_ofReal_abs]
              have haeB := ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
              let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
                fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)
              have hφ : Continuous φ := continuous_cost_metricProj hA1 hReg i (src.sample t i ω)
              have hae_eq : ∀ᵐ u ∂μB, φ (x ω i + ζ • u) =
                  P.cost i (x ω i + ζ • (projClosedBall d u).1) (src.sample t i ω) := by
                filter_upwards [haeB] with u hu
                dsimp only [φ]
                rw [projClosedBall_eq_of_mem hu, Optimization.metricProj_eq_self
                  (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ0 hζr (hx_mem ω i)
                    (by simpa only [mem_closedBall_zero_iff] using hu))]
              have hball_int : Integrable (fun u ↦ φ (x ω i + ζ • u)) μB := by
                have hcont_on : ContinuousOn (fun u ↦ φ (x ω i + ζ • u))
                    (Metric.closedBall 0 1) :=
                  (hφ.comp (continuous_const.add (continuous_id.const_smul ζ))).continuousOn
                obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
                  1).exists_bound_of_continuousOn hcont_on
                have hasm := hcont_on.aestronglyMeasurable_of_isCompact (μ := μB)
                  (isCompact_closedBall 0 1) measurableSet_closedBall
                rw [Measure.restrict_eq_self_of_ae_mem haeB] at hasm
                exact Integrable.of_bound hasm M (by filter_upwards [haeB] with u hu; exact hM u hu)
              have hsub_int := hball_int.sub (integrable_const (P.cost i y₀ (src.sample t i ω)))
              have hrew : NonsmoothOptimization.ballSmoothedFun ζ φ (x ω i) -
                    P.cost i y₀ (src.sample t i ω) =
                  ∫ u, (P.cost i (x ω i + ζ • (projClosedBall d u).1) (src.sample t i ω) -
                    P.cost i y₀ (src.sample t i ω)) ∂μB := by
                have hc_eq : P.cost i y₀ (src.sample t i ω) =
                    ∫ _ : EuclideanSpace ℝ (Fin d), P.cost i y₀ (src.sample t i ω) ∂μB := by
                  rw [integral_const, probReal_univ, one_smul]
                rw [NonsmoothOptimization.ballSmoothedFun_def]; conv_lhs => rhs; rw [hc_eq]
                change (∫ u, φ (x ω i + ζ • u) ∂μB) -
                    ∫ u, P.cost i y₀ (src.sample t i ω) ∂μB = _
                rw [← integral_sub hball_int (integrable_const _)]
                exact integral_congr_ae (by
                  filter_upwards [hae_eq] with u hu; simp only [hu])
              rw [hrew]
              have hnorm_int : |∫ u, (P.cost i (x ω i + ζ • (projClosedBall d u).1)
                  (src.sample t i ω) - P.cost i y₀ (src.sample t i ω)) ∂μB| ≤
                  ∫ u, |P.cost i (x ω i + ζ • (projClosedBall d u).1) (src.sample t i ω) -
                    P.cost i y₀ (src.sample t i ω)| ∂μB := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u ↦
                  P.cost i (x ω i + ζ • (projClosedBall d u).1) (src.sample t i ω) -
                    P.cost i y₀ (src.sample t i ω))
              have hint_abs : Integrable (fun u ↦ |P.cost i (x ω i + ζ • (projClosedBall d u).1)
                  (src.sample t i ω) - P.cost i y₀ (src.sample t i ω)|) μB :=
                hsub_int.abs.congr (by filter_upwards [hae_eq] with u hu; simp [hu])
              have hle := ENNReal.ofReal_le_ofReal hnorm_int
              rwa [ofReal_integral_eq_lintegral_ofReal hint_abs
                (Eventually.of_forall fun _ ↦ abs_nonneg _)] at hle
          _ = ∫⁻ u, ∫⁻ ω, Φ (ω, u) ∂src.prob ∂μB :=
                lintegral_lintegral_swap (f := fun ω u ↦ Φ (ω, u)) hΦ_meas.aemeasurable
          _ ≤ ∫⁻ _, ENNReal.ofReal (4 * P.objectiveBound i * R) ∂μB := lintegral_mono hlin_u
          _ = ENNReal.ofReal (4 * P.objectiveBound i * R) := by simp
      exact lt_of_le_of_lt hlin_diff ENNReal.ofReal_lt_top
    have hdiff_int : Integrable (fun ω ↦ NonsmoothOptimization.ballSmoothedFun ζ
        (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)) (x ω i) -
        P.cost i y₀ (src.sample t i ω)) src.prob := ⟨hdiff_meas.aestronglyMeasurable, hdiff_fin⟩
    rw [show (fun ω ↦ NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)) (x ω i)) =
        (fun ω ↦ NonsmoothOptimization.ballSmoothedFun ζ
          (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)) (x ω i) -
          P.cost i y₀ (src.sample t i ω)) +
        fun ω ↦ P.cost i y₀ (src.sample t i ω) from funext fun _ ↦ (sub_add_cancel _ _).symm]
    exact hdiff_int.add hy0_int
  have hconstr_int (e : DirEdge G) : Integrable (fun ω ↦
      lam ω e * P.constr e (x ω e.src) (x ω e.dst) - (δ * η / 2) * lam ω e ^ 2) src.prob := by
    obtain ⟨B, hB⟩ := hlam_bd
    let ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure src.prob
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ω₀)
    have hc_meas : Measurable (fun ω ↦ P.constr e (x ω e.src) (x ω e.dst)) :=
      constr_pair_measurable hReg e ((PiLp.continuous_apply 2 _ e.src).measurable.comp hx_meas)
        ((PiLp.continuous_apply 2 _ e.dst).measurable.comp hx_meas)
        (fun ω ↦ hx_dom ω e.src) (fun ω ↦ hx_dom ω e.dst)
    have hlam_e : Measurable (fun ω ↦ lam ω e) :=
      (PiLp.continuous_apply 2 _ e).measurable.comp hlam_meas
    refine Integrable.of_bound
      ((hlam_e.mul hc_meas).sub (measurable_const.mul (hlam_e.pow_const 2))).aestronglyMeasurable
      (B * P.constrValBound e + |δ * η / 2| * B ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    have h1 : |lam ω e| ≤ B := (PiLp.norm_apply_le (lam ω) e).trans (hB ω)
    have h2 : |P.constr e (x ω e.src) (x ω e.dst)| ≤ P.constrValBound e :=
      hA4.2 e _ (hx_dom ω e.src) _ (hx_dom ω e.dst)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hB0
    · rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2) (abs_nonneg _)
  change Integrable (fun ω ↦ (∑ i : Fin n, NonsmoothOptimization.ballSmoothedFun ζ
    (fun z ↦ P.cost i (Optimization.metricProj P.domain z) (src.sample t i ω)) (x ω i)) +
    ∑ e : DirEdge G, (lam ω e * P.constr e (x ω e.src) (x ω e.dst) -
      (δ * η / 2) * lam ω e ^ 2)) src.prob
  exact (integrable_finsetSum Finset.univ fun i _ ↦ hcost_int i).add
    (integrable_finsetSum Finset.univ fun e _ ↦ hconstr_int e)

end StepMemLp

/-! ### 2. Proposition 1: Gradient Second-Moment Bounds -/

section Proposition1

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {P : MultiTaskProblem n d G Ξ} {R : ℝ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- Proposition 1(i): second-moment bound on `banditGradEst`. -/
theorem prop1_bandit_grad_bound_i (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ : 0 < ζ)
    (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    (δ η : ℝ) (t : ℕ) :
    ∫ ω, ‖banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
        (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)‖ ^ 2 ∂src.prob ≤
      4 * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) * gradNormSqSum P +
      4 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 *
        ∫ ω, ‖banditDualState C src δ η t ω‖ ^ 2 ∂src.prob :=
  (banditGradEst_sq_int_bound hA1 hA2 hA3 hA4 hA5 hReg hζ hζr hC src δ η t).2

/-- Proposition 1(ii): second-moment bound on `dualGradBanditL`. -/
theorem prop1_bandit_grad_bound_ii (hA1 : AssumpA1 P R) (hA4 : AssumpA4 P)
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) :
    ∫ ω, ‖dualGradBanditL P δ η (banditPrimalState C src δ η t ω)
        (banditDualState C src δ η t ω)‖ ^ 2 ∂src.prob ≤
      2 * constrValNormSq P +
      2 * δ ^ 2 * η ^ 2 * ∫ ω, ‖banditDualState C src δ η t ω‖ ^ 2 ∂src.prob := by
  let p := banditPrimalState C src δ η
  let l := banditDualState C src δ η
  have hd := memLp_two_sq_int (memLp_dualGradBanditL_step hA1 hA4 hA5 hReg hζ0 hζr hC src δ η t)
  have hl := memLp_two_sq_int (memLp_banditDualState hA1 hA5 hReg hζ0 hζr hC src δ η hA4 t)
  have hrhs : Integrable (fun ω ↦ 2 * constrValNormSq P + 2 * δ ^ 2 * η ^ 2 * ‖l t ω‖ ^ 2)
      src.prob := (integrable_const _).add (hl.const_mul _)
  refine (integral_mono hd hrhs fun ω ↦ ?_).trans_eq ?_
  · rw [show dualGradBanditL P δ η (p t ω) (l t ω) = constrVec P (p t ω) - (δ * η) • l t ω from by
      ext e; simp [dualGradBanditL_apply, constrVec_apply]]
    have h2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (constrVec P (p t ω)) ((δ * η) • l t ω)) 2
    have hcon : ‖constrVec P (p t ω)‖ ^ 2 ≤ constrValNormSq P :=
      (pow_le_pow_left₀ (norm_nonneg _)
        (norm_constrVec_le (banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t ω) hA4)
        2).trans_eq (Real.sq_sqrt (constrValNormSq_nonneg P))
    have hlam : ‖(δ * η) • l t ω‖ ^ 2 = δ ^ 2 * η ^ 2 * ‖l t ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    nlinarith [sq_nonneg (‖constrVec P (p t ω)‖ - ‖(δ * η) • l t ω‖)]
  · rw [integral_add (integrable_const _) (hl.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul]

end Proposition1

/-! ### 3. Lemma 4: Bandit Compression-Error Recurrence and Double-Sum Bound -/

section Lemma4

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {P : MultiTaskProblem n d G Ξ} {R : ℝ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

private lemma young_norm_add_sq {E : Type*} [NormedAddCommGroup E] (a b : E) {α : ℝ}
    (hα : 0 < α) : ‖a + b‖ ^ 2 ≤ (1 + α) * ‖a‖ ^ 2 + (1 + 1 / α) * ‖b‖ ^ 2 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2ab : 2 * ‖a‖ * ‖b‖ ≤ α * ‖a‖ ^ 2 + (1 / α) * ‖b‖ ^ 2 := by
    rw [← mul_le_mul_iff_right₀ hα]
    have hid : (α * ‖a‖ ^ 2 + (1 / α) * ‖b‖ ^ 2) * α = α ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      field_simp [hα.ne']
    nlinarith [sq_nonneg (α * ‖a‖ - ‖b‖)]
  linarith

private lemma lemma4_arith_step {ωc η S₀ S₁ G₀ : ℝ} (hω_pos : 0 < ωc) (hS₀ : 0 ≤ S₀)
    (hG₀ : 0 ≤ G₀) (h : S₁ ≤ (1 - ωc) * ((1 + ωc / 2) * S₀ + (1 + 2 / ωc) * (η ^ 2 * G₀))) :
    S₁ ≤ (1 - ωc / 2) * S₀ + (2 * η ^ 2 / ωc) * G₀ := by
  have hc1 : (1 - ωc) * (1 + ωc / 2) ≤ 1 - ωc / 2 := by nlinarith [sq_nonneg ωc]
  have hc2 : (1 - ωc) * (1 + 2 / ωc) ≤ 2 / ωc := by
    rw [le_div_iff₀ hω_pos, show (1 - ωc) * (1 + 2 / ωc) * ωc = 2 - ωc - ωc ^ 2 by
      field_simp [hω_pos.ne']; ring]
    nlinarith [sq_nonneg ωc]
  have h1 := mul_le_mul_of_nonneg_right hc1 hS₀
  have h2 := mul_le_mul_of_nonneg_right hc2 (mul_nonneg (sq_nonneg η) hG₀)
  linarith [show (1 - ωc) * ((1 + ωc / 2) * S₀) = (1 - ωc) * (1 + ωc / 2) * S₀ by ring,
    show (1 - ωc) * ((1 + 2 / ωc) * (η ^ 2 * G₀)) = (1 - ωc) * (1 + 2 / ωc) * (η ^ 2 * G₀) by
      ring, show (2 * η ^ 2 / ωc) * G₀ = (2 / ωc) * (η ^ 2 * G₀) by ring]

private lemma lemma4_sum_step (ωc η : ℝ) (Gint : ℕ → ℝ) (s : ℕ) :
    (1 - ωc / 2) * ((2 * η ^ 2 / ωc) * ∑ k ∈ Finset.range s,
      (1 - ωc / 2) ^ k * Gint (s - 1 - k)) + (2 * η ^ 2 / ωc) * Gint s =
      (2 * η ^ 2 / ωc) * ∑ k ∈ Finset.range (s + 1),
        (1 - ωc / 2) ^ k * Gint (s + 1 - 1 - k) := by
  rw [Finset.sum_range_succ']
  simp_rw [show ∀ k, s + 1 - 1 - (k + 1) = s - 1 - k from fun k ↦ by omega,
    show s + 1 - 1 - 0 = s from by omega, pow_zero, one_mul, pow_succ', mul_assoc]
  rw [← Finset.mul_sum, mul_add]; ring_nf

private lemma bandit_comp_step (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r)
    (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (s : ℕ) :
    ∫ ω, ‖banditRawState C src δ η (s + 1) ω - banditCopyState C src δ η (s + 1) ω‖ ^ 2
        ∂src.prob ≤
      (1 - ωc) * ∫ ω, ‖banditRawState C src δ η (s + 1) ω - banditCopyState C src δ η s ω‖ ^ 2
        ∂src.prob := by
  let rState := banditRawState C src δ η
  let cState := banditCopyState C src δ η
  have hraw_meas := banditRawState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η (s + 1)
  have hcopy_meas := banditCopyState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η s
  have hz_memLp := (memLp_banditRawState hA1 hA5 hReg hζ0 hζr hC src δ η (s + 1)).sub
    (memLp_banditCopyState hA1 hA5 hReg hζ0 hζr hC src δ η s)
  have hz_coord_meas (i : Fin n) : Measurable (fun ω ↦ rState (s + 1) ω i - cState s ω i) :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp hraw_meas).sub
      ((PiLp.continuous_apply 2 _ i).measurable.comp hcopy_meas)
  have hz_coord_memLp (i : Fin n) : MemLp (fun ω ↦ rState (s + 1) ω i - cState s ω i) 2 src.prob :=
    hz_memLp.mono ((hz_coord_meas i).aestronglyMeasurable) (Eventually.of_forall fun ω ↦
      PiLp.norm_apply_le (rState (s + 1) ω - cState s ω) i)
  have hcoord (i : Fin n) :
      Integrable (fun ω ↦ ‖(rState (s + 1) ω i - cState s ω i) -
        C.eval (src.compSeed (s + 1) i ω) (rState (s + 1) ω i - cState s ω i)‖ ^ 2) src.prob ∧
      ∫ ω, ‖(rState (s + 1) ω i - cState s ω i) -
        C.eval (src.compSeed (s + 1) i ω) (rState (s + 1) ω i - cState s ω i)‖ ^ 2 ∂src.prob ≤
        (1 - ωc) * ∫ ω, ‖rState (s + 1) ω i - cState s ω i‖ ^ 2 ∂src.prob := by
    have hz_past : Measurable[banditPastSigma src (s + 1)]
        (fun ω ↦ rState (s + 1) ω i - cState s ω i) :=
      ((PiLp.continuous_apply 2 _ i).measurable.comp
        (banditIterates_measurable hA1 hA5 hReg hζ0 hζr hC src δ η (s + 1)).1).sub
        ((PiLp.continuous_apply 2 _ i).measurable.comp
          ((banditIterates_measurable hA1 hA5 hReg hζ0 hζr hC src δ η s).2.2.1.mono
            (banditStepSigma_le_past_succ src s) le_rfl))
    exact tonelli_comp_contraction hC (src.compSeed_meas (s + 1) i) (src.compSeed_law (s + 1) i)
      (hz_coord_meas i) (hz_coord_memLp i)
      (indep_of_indep_of_le (indep_compSeed_banditPastSigma src (s + 1) i) le_rfl
        (measurable_iff_comap_le.mp hz_past))
  have heq1 : (fun ω ↦ ‖rState (s + 1) ω - cState (s + 1) ω‖ ^ 2) = fun ω ↦ ∑ i : Fin n,
      ‖(rState (s + 1) ω i - cState s ω i) -
        C.eval (src.compSeed (s + 1) i ω) (rState (s + 1) ω i - cState s ω i)‖ ^ 2 := by
    ext ω; rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [rState, cState, banditCopyState_succ, banditCommUpdate_succ, sub_add_eq_sub_sub]
  have heq2 : (fun ω ↦ ‖rState (s + 1) ω - cState s ω‖ ^ 2) =
      fun ω ↦ ∑ i : Fin n, ‖rState (s + 1) ω i - cState s ω i‖ ^ 2 :=
    funext fun ω ↦ by rw [PiLp.norm_sq_eq_of_L2]; rfl
  rw [heq1, integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1,
    heq2, integral_finsetSum Finset.univ fun i _ ↦ memLp_two_sq_int (hz_coord_memLp i),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ (hcoord i).2

/-- Lemma 4: compression-error recurrence bound for Algorithm 2. -/
theorem lemma4_bandit_error_bound {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (hReg : IsRegularProblem P) (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    (δ η : ℝ) (t : ℕ) :
    ∫ ω, ‖banditPrimalState C src δ η t ω - banditRawState C src δ η t ω‖ ^ 2 ∂src.prob ≤
      (2 * η ^ 2 / ωc) * ∑ k ∈ Finset.range t, (1 - ωc / 2) ^ k *
        ∫ ω', ‖banditGradEst P ζ (fun i ↦ src.dir (t - 1 - k) i ω')
          (fun i ↦ src.sample (t - 1 - k) i ω')
          (banditPrimalState C src δ η (t - 1 - k) ω')
          (banditDualState C src δ η (t - 1 - k) ω')‖ ^ 2 ∂src.prob := by
  let rState := banditRawState C src δ η
  let cState := banditCopyState C src δ η
  let pState := banditPrimalState C src δ η
  let lState := banditDualState C src δ η
  let S (s : ℕ) := ∫ ω, ‖rState s ω - cState s ω‖ ^ 2 ∂src.prob
  have hS_memLp (s : ℕ) := (memLp_banditRawState hA1 hA5 hReg hζ0 hζr hC src δ η s).sub
    (memLp_banditCopyState hA1 hA5 hReg hζ0 hζr hC src δ η s)
  have hstep1 : ∫ ω, ‖pState t ω - rState t ω‖ ^ 2 ∂src.prob ≤ S t := by
    refine integral_mono (memLp_two_sq_int ((memLp_banditPrimalState hA1 hA5 hReg hζ0 hζr hC src δ η
      t).sub (memLp_banditRawState hA1 hA5 hReg hζ0 hζr hC src δ η t)))
      (memLp_two_sq_int (hS_memLp t)) fun ω ↦ ?_
    rw [norm_sub_rev]; rcases t with _ | s
    · dsimp only [pState, cState, rState]
      rw [banditPrimalState_zero, banditCopyState_zero, banditRawState_zero]
      exact fact1_proj_bound_sq (banditRawState_mem C src δ η hA1 hA5 0 ω)
    · dsimp only [pState, cState, rState]; rw [banditPrimalState_succ]
      exact fact1_proj_bound_sq (banditRawState_mem C src δ η hA1 hA5 (s + 1) ω)
  have hS_rec : ∀ s : ℕ, S s ≤ (2 * η ^ 2 / ωc) * ∑ k ∈ Finset.range s, (1 - ωc / 2) ^ k *
      ∫ ω', ‖banditGradEst P ζ (fun i ↦ src.dir (s - 1 - k) i ω')
        (fun i ↦ src.sample (s - 1 - k) i ω') (pState (s - 1 - k) ω')
        (lState (s - 1 - k) ω')‖ ^ 2 ∂src.prob := by
    intro s; induction s with
    | zero => dsimp only [S, rState, cState]; simp
    | succ s ih =>
      have hS_comp := bandit_comp_step hA1 hA5 hReg hζ0 hζr hC src δ η s
      have hz_memLp := (memLp_banditRawState hA1 hA5 hReg hζ0 hζr hC src δ η (s + 1)).sub
        (memLp_banditCopyState hA1 hA5 hReg hζ0 hζr hC src δ η s)
      have hgrad_sq_int := memLp_two_sq_int
        (memLp_banditGradEst_step hA1 hA2 hA3 hA4 hA5 hReg hζ0 hζr hC src δ η s)
      have hS_sq_int := memLp_two_sq_int (hS_memLp s)
      have hstep_int : Integrable (fun ω ↦ (1 + ωc / 2) * ‖(rState s - cState s) ω‖ ^ 2 +
          (1 + 2 / ωc) * (η ^ 2 * ‖banditGradEst P ζ (fun i ↦ src.dir s i ω)
            (fun i ↦ src.sample s i ω) (pState s ω) (lState s ω)‖ ^ 2)) src.prob :=
        (hS_sq_int.const_mul _).add ((hgrad_sq_int.const_mul _).const_mul _)
      have hz_int := integral_mono (memLp_two_sq_int hz_memLp) hstep_int fun ω ↦ by
        change ‖rState (s + 1) ω - cState s ω‖ ^ 2 ≤ _
        rw [show rState (s + 1) ω - cState s ω =
          (rState s ω - cState s ω) + (rState (s + 1) ω - rState s ω) by abel]
        have hy := young_norm_add_sq (rState s ω - cState s ω) (rState (s + 1) ω - rState s ω)
          (by linarith [hC.2.1] : 0 < ωc / 2)
        rw [show 1 / (ωc / 2) = 2 / ωc by ring] at hy
        have hproj : ‖rState (s + 1) ω - rState s ω‖ ^ 2 ≤ η ^ 2 * ‖banditGradEst P ζ
            (fun i ↦ src.dir s i ω) (fun i ↦ src.sample s i ω) (pState s ω) (lState s ω)‖ ^ 2 := by
          rw [norm_sub_rev]
          have hp := fact1_proj_bound_sq (banditRawState_mem C src δ η hA1 hA5 s ω)
            (y := rState s ω - η • banditGradEst P ζ (fun i ↦ src.dir s i ω)
              (fun i ↦ src.sample s i ω) (pState s ω) (lState s ω))
          change ‖rState s ω - rState (s + 1) ω‖ ^ 2 ≤ _ at hp
          rwa [sub_sub_cancel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hp
        have hc_pos : 0 ≤ 1 + 2 / ωc := by have := hC.2.1; positivity
        exact hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hproj hc_pos))
      rw [integral_add (hS_sq_int.const_mul _) ((hgrad_sq_int.const_mul _).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at hz_int
      let Gint (u : ℕ) := ∫ ω', ‖banditGradEst P ζ (fun i ↦ src.dir u i ω')
        (fun i ↦ src.sample u i ω') (pState u ω') (lState u ω')‖ ^ 2 ∂src.prob
      have hS_rec1 : S (s + 1) ≤ (1 - ωc / 2) * S s + (2 * η ^ 2 / ωc) * Gint s :=
        lemma4_arith_step hC.2.1 (integral_nonneg fun _ ↦ sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _)
          (hS_comp.trans (mul_le_mul_of_nonneg_left hz_int (by linarith [hC.2.2.1])))
      exact (hS_rec1.trans (add_le_add (mul_le_mul_of_nonneg_left ih (by linarith [hC.2.2.1]))
        le_rfl)).trans_eq (lemma4_sum_step ωc η Gint s)
  exact hstep1.trans (hS_rec t)

private lemma geom_double_sum_le {ωc η : ℝ} (hω0 : 0 < ωc) (hω1 : ωc < 1) {a : ℕ → ℝ}
    (ha : ∀ u, 0 ≤ a u) (T : ℕ) :
    ∑ t ∈ Finset.range T, (2 * η ^ 2 / ωc) * ∑ k ∈ Finset.range t,
        (1 - ωc / 2) ^ k * a (t - 1 - k) ≤
      (4 * η ^ 2 / ωc ^ 2) * ∑ t ∈ Finset.range T, a t := by
  let q := 1 - ωc / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have h1q : 0 < 1 - q := by dsimp [q]; linarith
  rw [← Finset.mul_sum]
  have hswap : ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, q ^ k * a (t - 1 - k) =
      ∑ u ∈ Finset.range T, a u * ∑ t ∈ Finset.Ico (u + 1) T, q ^ (t - 1 - u) := by
    have href (t : ℕ) : ∑ k ∈ Finset.range t, q ^ k * a (t - 1 - k) =
        ∑ u ∈ Finset.range t, q ^ (t - 1 - u) * a u := by
      rw [← Finset.sum_range_reflect (fun k ↦ q ^ k * a (t - 1 - k)) t]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hut := Finset.mem_range.mp hu
      rw [show t - 1 - (t - 1 - u) = u by omega]
    simp_rw [href]
    have hext (t : ℕ) (ht : t ∈ Finset.range T) :
        ∑ u ∈ Finset.range t, q ^ (t - 1 - u) * a u =
        ∑ u ∈ Finset.range T, if t ∈ Finset.Ico (u + 1) T then q ^ (t - 1 - u) * a u else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have := Finset.mem_range.mp ht; omega
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum, show (Finset.range T).filter
      (fun t ↦ t ∈ Finset.Ico (u + 1) T) = Finset.Ico (u + 1) T from by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hgeom (N : ℕ) : ∑ j ∈ Finset.range N, q ^ j ≤ 2 / ωc := by
    rw [geom_sum_eq hq_lt.ne, show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by ring,
      show 2 / ωc = 1 / (1 - q) by dsimp [q]; field_simp [hω0.ne']; ring]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 N)) h1q.le
  have hIco (u : ℕ) : ∑ t ∈ Finset.Ico (u + 1) T, q ^ (t - 1 - u) ≤ 2 / ωc := by
    rw [Finset.sum_Ico_eq_sum_range (fun t ↦ q ^ (t - 1 - u)) (u + 1) T]
    simp_rw [show ∀ k, u + 1 + k - 1 - u = k from fun _ ↦ by omega]
    exact hgeom _
  have hsum_le : ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, q ^ k * a (t - 1 - k) ≤
      (2 / ωc) * ∑ u ∈ Finset.range T, a u := by
    rw [hswap, Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hIco u) (ha u)
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  rw [← mul_assoc]; congr 1; field_simp [hω0.ne']; ring

/-- Double-sum geometric bound summing `lemma4_bandit_error_bound` over `t < T`. -/
theorem sum_bandit_error_bound {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (hReg : IsRegularProblem P) (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    (δ η : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ∫ ω, ‖banditPrimalState C src δ η t ω - banditRawState C src δ η t ω‖ ^ 2 ∂src.prob ≤
      (4 * η ^ 2 / ωc ^ 2) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)‖ ^ 2 ∂src.prob := by
  refine (Finset.sum_le_sum fun t _ ↦
    lemma4_bandit_error_bound hC hReg hA1 hA2 hA3 hA4 hA5 hζ0 hζr src δ η t).trans ?_
  exact geom_double_sum_le (a := fun u ↦ ∫ ω, ‖banditGradEst P ζ (fun i ↦ src.dir u i ω)
    (fun i ↦ src.sample u i ω) (banditPrimalState C src δ η u ω)
    (banditDualState C src δ η u ω)‖ ^ 2 ∂src.prob) hC.2.1 hC.2.2.1
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) T

end Lemma4

/-! ### 4. Proposition 2: Surrogate-Lagrangian Expectation Identity -/

section Proposition2

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {P : MultiTaskProblem n d G Ξ} {R : ℝ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- Per-step orthogonality: `𝔼[⟪p^{(t)} - ∇_x L̃_t, x^{(t)} - xRef⟫] = 0`. -/
theorem integral_banditGradEst_sub_primalGradBanditL_inner_eq_zero (hd : 1 ≤ d)
    (hSymm : IsSymmetricConstr P) (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P)
    (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ : 0 < ζ)
    (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ)
    (xRef : PrimalVec n d) (t : ℕ) :
    ∫ ω, ⟪banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
        (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω) -
      primalGradBanditL P ζ (fun i ↦ src.sample t i ω)
        (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω),
      banditPrimalState C src δ η t ω - xRef⟫_ℝ ∂src.prob = 0 := by
  let x := banditPrimalState C src δ η t
  let lam := banditDualState C src δ η t
  let p := fun ω ↦ banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
    (x ω) (lam ω)
  let g := fun ω ↦ primalGradBanditL P ζ (fun i ↦ src.sample t i ω) (x ω) (lam ω)
  have hp_memLp := memLp_banditGradEst_step hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr hC src δ η t
  have hg_memLp := memLp_primalGradBanditL_step hA1 hA2 hA3 hA4 hA5 hReg hζ hζr hC src δ η t
  have hx_memLp : MemLp (fun ω ↦ x ω - xRef) 2 src.prob :=
    (memLp_banditPrimalState hA1 hA5 hReg hζ.le hζr hC src δ η t).sub (memLp_const xRef)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let μS := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have : IsProbabilityMeasure μS := isProbabilityMeasure_uniformSphereMeasure
  have hint_i (i : Fin n) : Integrable (fun ω ↦ ⟪p ω i - g ω i, x ω i - xRef i⟫_ℝ) src.prob :=
    integrable_of_memLp_two_inner
      ((hp_memLp.sub hg_memLp).mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        (hp_memLp.sub hg_memLp).aestronglyMeasurable) (Eventually.of_forall fun ω ↦
          PiLp.norm_apply_le (p ω - g ω) i))
      (hx_memLp.mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        hx_memLp.aestronglyMeasurable) (Eventually.of_forall fun ω ↦
          PiLp.norm_apply_le (x ω - xRef) i))
  have hcoord (i : Fin n) : ∫ ω, ⟪p ω i - g ω i, x ω i - xRef i⟫_ℝ ∂src.prob = 0 := by
    let S_P := primalSet (n := n) (shrunkSet P.domain y₀ r ζ)
    let S_L := { l : DualVec G // ∀ e : DirEdge G, l e.swap = l e }
    let ΞVec := ∀ j : Fin n, Ξ j
    let Y : Ω → S_P × S_L × ΞVec := fun ω ↦
      (⟨x ω, banditPrimalState_mem C src δ η hA1 hA5 t ω⟩,
       ⟨lam ω, banditDualState_symm C src δ η hSymm t ω⟩,
       fun j ↦ src.sample t j ω)
    have hiter := banditIterates_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t
    have hY_meas : Measurable Y :=
      ((banditPrimalState_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t).subtype_mk).prodMk
        (((banditDualState_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t).subtype_mk).prodMk
          (measurable_pi_iff.mpr fun j ↦ src.sample_meas t j))
    have hind : src.dir t i ⟂ᵢ[src.prob] Y := by
      refine indep_of_indep_of_le (indep_dir_banditStepSigma_sup_sample src t i) le_rfl ?_
      change MeasurableSpace.comap Y
        (MeasurableSpace.comap Prod.fst (MeasurableSpace.comap Subtype.val inferInstance) ⊔
          MeasurableSpace.comap Prod.snd
            (MeasurableSpace.comap Prod.fst (MeasurableSpace.comap Subtype.val inferInstance) ⊔
              MeasurableSpace.comap Prod.snd
                (⨆ j : Fin n, MeasurableSpace.comap (fun f : ΞVec ↦ f j) inferInstance))) ≤ _
      simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine sup_le ?_ (sup_le ?_ ?_)
      · exact (measurable_iff_comap_le.mp hiter.2.2.2.1).trans le_sup_left
      · exact (measurable_iff_comap_le.mp hiter.2.1).trans (le_sup_left.trans le_sup_left)
      · exact le_sup_right
    have hmap : src.prob.map (fun ω ↦ (src.dir t i ω, Y ω)) = μS.prod (src.prob.map Y) := by
      rw [hind.map_prod_eq_prod_map_map (src.dir_meas t i).aemeasurable hY_meas.aemeasurable,
        src.dir_law t i]
    let p_i (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : S_P × S_L × ΞVec) :
        EuclideanSpace ℝ (Fin d) :=
      ((d : ℝ) / (2 * ζ)) • ((P.cost i (y.1.1 i + ζ • (u : EuclideanSpace ℝ (Fin d)))
          (y.2.2 i) - P.cost i (y.1.1 i - ζ • (u : EuclideanSpace ℝ (Fin d))) (y.2.2 i)) •
          (u : EuclideanSpace ℝ (Fin d))) +
        (2 : ℝ) • ∑ e : DirEdge G, if e.src = i then
          y.2.1.1 e • gradient (fun z ↦ P.constr e z (y.1.1 e.dst)) (y.1.1 i) else 0
    let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (S_P × S_L × ΞVec) → ℝ := fun q ↦
      ⟪p_i q.1 q.2 - primalGradBanditL P ζ q.2.2.2 q.2.1.1 q.2.2.1.1 i, q.2.1.1 i - xRef i⟫_ℝ
    have hφ_eq (ω : Ω) : φ (src.dir t i ω, Y ω) = ⟪p ω i - g ω i, x ω i - xRef i⟫_ℝ := rfl
    have hφ_meas : Measurable φ := by
      let Dom := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (S_P × S_L × ΞVec)
      have hu_m : Measurable (fun q : Dom ↦ (q.1 : EuclideanSpace ℝ (Fin d))) :=
        continuous_subtype_val.measurable.comp measurable_fst
      have hxv_m : Measurable (fun q : Dom ↦ q.2.1.1) :=
        measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
      have hlv_m : Measurable (fun q : Dom ↦ q.2.2.1.1) :=
        measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have hξvi_m : Measurable (fun q : Dom ↦ q.2.2.2 i) :=
        (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hxvi_m : Measurable (fun q : Dom ↦ q.2.1.1 i) :=
        (PiLp.continuous_apply 2 _ i).measurable.comp hxv_m
      have hxv_dom (q : Dom) (j : Fin n) : q.2.1.1 j ∈ P.domain :=
        shrunkSet_subset hA1 hA5 hζ.le hζr (q.2.1.2 j)
      have hc_p := (caratheodory_cost_measurable hReg i).comp
        (((hxvi_m.add (hu_m.const_smul ζ)).subtype_mk (h := fun q ↦
          add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr (q.2.1.2 i)
            (by rw [mem_sphere_zero_iff_norm.mp q.1.2]))).prodMk hξvi_m)
      have hc_m := (caratheodory_cost_measurable hReg i).comp
        (((hxvi_m.sub (hu_m.const_smul ζ)).subtype_mk (h := fun q ↦
          sub_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr (q.2.1.2 i)
            (by rw [mem_sphere_zero_iff_norm.mp q.1.2]))).prodMk hξvi_m)
      have hedge_m (e : DirEdge G) (fstFlag : Bool) :
          Measurable (fun q : Dom ↦ if (if fstFlag then e.src else e.dst) = i then
            q.2.2.1.1 e • (if fstFlag then gradient (fun z ↦ P.constr e z (q.2.1.1 e.dst))
              (q.2.1.1 i) else gradient (fun z ↦ P.constr e (q.2.1.1 e.src) z) (q.2.1.1 i))
            else 0) := by
        by_cases he : (if fstFlag then e.src else e.dst) = i <;> simp only [he, ↓reduceIte]
        · refine ((PiLp.continuous_apply 2 _ e).measurable.comp hlv_m).smul ?_
          cases fstFlag
          · simpa using gradient_constr_coord_measurable hReg e false
              ((PiLp.continuous_apply 2 _ e.src).measurable.comp hxv_m) hxvi_m
              (fun q ↦ hxv_dom q e.src) (fun q ↦ hxv_dom q i)
          · simpa using gradient_constr_coord_measurable hReg e true hxvi_m
              ((PiLp.continuous_apply 2 _ e.dst).measurable.comp hxv_m)
              (fun q ↦ hxv_dom q i) (fun q ↦ hxv_dom q e.dst)
        · exact measurable_const
      have hp_m : Measurable (fun q : Dom ↦ p_i q.1 q.2) :=
        (((hc_p.sub hc_m).smul hu_m).const_smul ((d : ℝ) / (2 * ζ))).add
          ((Finset.measurable_sum Finset.univ fun e _ ↦ hedge_m e true).const_smul (2 : ℝ))
      have hg_m : Measurable (fun q : Dom ↦ primalGradBanditL P ζ q.2.2.2 q.2.1.1 q.2.2.1.1 i) :=
        ((gradient_ballSmoothedFun_cost_measurable hA1 hA5 hReg hζ hζr i).comp
          ((hxvi_m.subtype_mk (h := fun q ↦ q.2.1.2 i)).prodMk hξvi_m)).add
          (Finset.measurable_sum Finset.univ fun e _ ↦ (hedge_m e true).add (hedge_m e false))
      exact continuous_inner.measurable.comp ((hp_m.sub hg_m).prodMk (hxvi_m.sub measurable_const))
    have hcomp_int : Integrable (fun ω ↦ φ (src.dir t i ω, Y ω)) src.prob := by
      simpa only [hφ_eq] using hint_i i
    have hprod_int : Integrable φ (μS.prod (src.prob.map Y)) := by
      rw [← hmap]; exact (integrable_map_measure hφ_meas.aestronglyMeasurable
        ((src.dir_meas t i).prodMk hY_meas).aemeasurable).mpr hcomp_int
    have hinner_eq : ∀ y : S_P × S_L × ΞVec, ∫ u, φ (u, y) ∂μS = 0 := by
      rintro ⟨⟨xv, hxv⟩, ⟨lv, hlv⟩, ξv⟩
      let φc : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun z ↦ P.cost i (Optimization.metricProj P.domain z) (ξv i)
      have hφc : Continuous φc := continuous_cost_metricProj hA1 hReg i (ξv i)
      have hp_eq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
          p_i u (⟨xv, hxv⟩, ⟨lv, hlv⟩, ξv) = ((d : ℝ) / (2 * ζ)) •
            ((φc (xv i + ζ • (u : EuclideanSpace ℝ (Fin d))) -
              φc (xv i - ζ • (u : EuclideanSpace ℝ (Fin d)))) •
              (u : EuclideanSpace ℝ (Fin d))) +
            (2 : ℝ) • ∑ e : DirEdge G, if e.src = i then
              lv e • gradient (fun z ↦ P.constr e z (xv e.dst)) (xv i) else 0 := by
        have hu1 : ‖(u : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp u.2).le
        simp only [p_i, φc,
          Optimization.metricProj_eq_self (add_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr
            (hxv i) hu1),
          Optimization.metricProj_eq_self (sub_smul_mem_domain_of_mem_shrunkSet hA1 hA5 hζ.le hζr
            (hxv i) hu1)]
      have hu_cont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          p_i u (⟨xv, hxv⟩, ⟨lv, hlv⟩, ξv)) := by
        rw [show (fun u ↦ p_i u (⟨xv, hxv⟩, ⟨lv, hlv⟩, ξv)) =
            fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ((d : ℝ) / (2 * ζ)) •
            ((φc (xv i + ζ • (u : EuclideanSpace ℝ (Fin d))) -
              φc (xv i - ζ • (u : EuclideanSpace ℝ (Fin d)))) •
              (u : EuclideanSpace ℝ (Fin d))) +
            (2 : ℝ) • ∑ e : DirEdge G, if e.src = i then
              lv e • gradient (fun z ↦ P.constr e z (xv e.dst)) (xv i) else 0 from
          funext hp_eq]
        exact ((((hφc.comp (continuous_const.add (continuous_subtype_val.const_smul ζ))).sub
          (hφc.comp (continuous_const.sub (continuous_subtype_val.const_smul ζ)))).smul
            continuous_subtype_val).const_smul ((d : ℝ) / (2 * ζ))).add continuous_const
      obtain ⟨B, hB⟩ := (isCompact_iff_isCompact_univ.1 (isCompact_sphere
        (0 : EuclideanSpace ℝ (Fin d)) 1)).exists_bound_of_continuousOn hu_cont.continuousOn
      have hpi_int : Integrable (fun u ↦ p_i u (⟨xv, hxv⟩, ⟨lv, hlv⟩, ξv)) μS :=
        Integrable.of_bound hu_cont.aestronglyMeasurable B
          (Eventually.of_forall fun u ↦ hB u trivial)
      have hdiff_int := hpi_int.sub (integrable_const (primalGradBanditL P ζ ξv xv lv i))
      have hint_in : ∫ u, ⟪p_i u (⟨xv, hxv⟩, ⟨lv, hlv⟩, ξv) - primalGradBanditL P ζ ξv xv lv i,
          xv i - xRef i⟫_ℝ ∂μS =
          ⟪∫ u, (p_i u (⟨xv, hxv⟩, ⟨lv, hlv⟩, ξv) - primalGradBanditL P ζ ξv xv lv i) ∂μS,
            xv i - xRef i⟫_ℝ := by
        simp_rw [real_inner_comm (xv i - xRef i)]; exact integral_inner hdiff_int (xv i - xRef i)
      change ∫ u, ⟪p_i u (⟨xv, hxv⟩, ⟨lv, hlv⟩, ξv) - primalGradBanditL P ζ ξv xv lv i,
        xv i - xRef i⟫_ℝ ∂μS = 0
      rw [hint_in, integral_sub hpi_int (integrable_const _), integral_const, probReal_univ,
        one_smul, integral_banditGradEst_single_eq hd hSymm hA1 hA5 hReg hζ hζr ξv hxv hlv,
        sub_self, inner_zero_left]
    have : IsProbabilityMeasure (src.prob.map Y) :=
      ⟨by rw [Measure.map_apply hY_meas .univ]; simp⟩
    calc ∫ ω, ⟪p ω i - g ω i, x ω i - xRef i⟫_ℝ ∂src.prob
        = ∫ ω, φ (src.dir t i ω, Y ω) ∂src.prob := rfl
      _ = ∫ q, φ q ∂(μS.prod (src.prob.map Y)) := by
            rw [← hmap, integral_map ((src.dir_meas t i).prodMk hY_meas).aemeasurable
              hφ_meas.aestronglyMeasurable]
      _ = ∫ y, ∫ u, φ (u, y) ∂μS ∂(src.prob.map Y) := integral_prod_symm φ hprod_int
      _ = 0 := by simp [hinner_eq]
  rw [show (fun ω ↦ ⟪p ω - g ω, x ω - xRef⟫_ℝ) = fun ω ↦ ∑ i : Fin n,
      ⟪p ω i - g ω i, x ω i - xRef i⟫_ℝ from funext fun _ ↦ PiLp.inner_apply _ _,
    integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  exact Finset.sum_eq_zero fun i _ ↦ hcoord i

/-- Proposition 2: surrogate-difference sum equals Lagrangian-difference
sum in expectation. -/
theorem prop2_bandit_surrogate_eq (hd : 1 ≤ d) (hSymm : IsSymmetricConstr P)
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P)
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ : 0 < ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) {xRef : PrimalVec n d}
    (hxRef : xRef ∈ primalSet (shrunkSet P.domain y₀ r ζ)) (lam : DualVec G) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω,
      (banditSurrogate P δ η ζ
          (banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
            (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω))
          (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)
          (banditPrimalState C src δ η t ω) lam -
        banditSurrogate P δ η ζ
          (banditGradEst P ζ (fun i ↦ src.dir t i ω) (fun i ↦ src.sample t i ω)
            (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω))
          (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω)
          xRef (banditDualState C src δ η t ω)) ∂src.prob =
    ∑ t ∈ Finset.range T, ∫ ω,
      (banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω)
          (banditPrimalState C src δ η t ω) lam -
        banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω)
          xRef (banditDualState C src δ η t ω)) ∂src.prob := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hl_int1 : Integrable (fun ω ↦ banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω)
      (banditPrimalState C src δ η t ω) lam) src.prob :=
    integrable_banditLagrangian_step hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr src δ η t
      (banditIterates_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t).2.2.2.1
      (banditPrimalState_mem C src δ η hA1 hA5 t) measurable_const ⟨‖lam‖, fun _ ↦ le_rfl⟩
  have hl_int2 : Integrable (fun ω ↦ banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω)
      xRef (banditDualState C src δ η t ω)) src.prob := by
    obtain ⟨B, _, hB⟩ := norm_banditDualState_le C src δ η hA1 hA4 hA5 hζ.le hζr t
    exact integrable_banditLagrangian_step hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr src δ η t
      measurable_const (fun _ ↦ hxRef)
      (banditDualState_measurable hA1 hA5 hReg hζ.le hζr hC src δ η t) ⟨B, hB⟩
  have hl_sub : Integrable (fun ω ↦ banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω)
      (banditPrimalState C src δ η t ω) lam - banditLagrangian P δ η ζ (fun i ↦ src.sample t i ω)
      xRef (banditDualState C src δ η t ω)) src.prob := hl_int1.sub hl_int2
  have hinn_int : Integrable (fun ω ↦ ⟪banditGradEst P ζ (fun i ↦ src.dir t i ω)
      (fun i ↦ src.sample t i ω) (banditPrimalState C src δ η t ω)
      (banditDualState C src δ η t ω) - primalGradBanditL P ζ (fun i ↦ src.sample t i ω)
      (banditPrimalState C src δ η t ω) (banditDualState C src δ η t ω),
      banditPrimalState C src δ η t ω - xRef⟫_ℝ) src.prob :=
    integrable_of_memLp_two_inner
      ((memLp_banditGradEst_step hA1 hA2 hA3 hA4 hA5 hReg hζ.le hζr hC src δ η t).sub
        (memLp_primalGradBanditL_step hA1 hA2 hA3 hA4 hA5 hReg hζ hζr hC src δ η t))
      ((memLp_banditPrimalState hA1 hA5 hReg hζ.le hζr hC src δ η t).sub (memLp_const xRef))
  simp_rw [banditSurrogate_sub_eq]
  rw [integral_add hl_sub hinn_int,
    integral_banditGradEst_sub_primalGradBanditL_inner_eq_zero hd hSymm hA1 hA2 hA3 hA4 hA5 hReg
      hζ hζr hC src δ η xRef t, add_zero]
end Proposition2
end Papers.arxiv_2112_12373

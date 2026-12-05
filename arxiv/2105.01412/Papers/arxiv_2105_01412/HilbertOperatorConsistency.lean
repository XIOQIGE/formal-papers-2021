module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01412.OperatorEstimator

import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration

/-!
# Hilbert-Space Consistency of the FPCA Operator Estimator (`p:main1`, `p:main2`)

Formalizes population covariance properties, sample-filtration joint measurability of `hatRho`,
and Propositions `p:main1` and `p:main2` of Hörmann, Kuenzer, and Rice (`arXiv:2105.01412v1`,
L433–445, L1055–1148):
* Population covariance `popCovXHS`, `popCovX`, its positivity, compactness, and `O(n⁻¹)`
  Hilbert–Schmidt rate for `hatCovXHS - popCovXHS` and `hatCovEpsX`.
* Sample σ-algebra measurability of `hatCovXInvTrunc`, `hatRho`, and `empiricalPredErrNuclear`
  via Bernstein polynomial approximation (`sampleEstimator_hatRho`).
* Proposition `p:main1` (`predictionConsistency_hatRho_hilbert`): both out-of-sample and in-sample
  prediction consistency (`a:consist`) when `H₂` is a separable Hilbert space and `m_n = o(√n)`.
* Proposition `p:main2` (`hilbertGaussConsistency_hatRho`): trace-norm error consistency
  (`a:consist2`) when `ρ` is Hilbert–Schmidt and `m_n = o(√n)`.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

public section

section PopulationCovarianceAndRates

variable {H₁ H₂ Ω E : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {M : RegressionModel P (H₁ := H₁) (H₂ := H₂)}

private lemma integrable_norm_sq_of_memLp_four {α G : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsFiniteMeasure Q] [NormedAddCommGroup G] {Z : α → G} (hZ : MemLp Z 4 Q) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 2) Q :=
  ((hZ.mono_exponent (p := 2) (by norm_num)).integrable_norm_rpow (by norm_num)
    (by norm_num)).congr (Eventually.of_forall fun ω ↦ by simp)

private lemma integrable_norm_pow_four_of_memLp_four {α G : Type*} [MeasurableSpace α]
    {Q : Measure α} [NormedAddCommGroup G] {Z : α → G} (hZ : MemLp Z 4 Q) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 4) Q := by
  simpa using hZ.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma continuous_gauge_diag {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : TauCeti.OperatorGauge ℝ H H) (B : H → H → g.Carrier)
    (hB_clm : ∀ v u, (B v u).toContinuousLinearMap = InnerProductSpace.rankOne ℝ v u)
    (hB_norm : ∀ v u, ‖B v u‖ = ‖v‖ * ‖u‖) : Continuous (fun x : H ↦ B x x) := by
  rw [Metric.continuous_iff]; intro y ε hε
  refine ⟨min 1 (ε / (2 * ‖y‖ + 2)), lt_min one_pos (div_pos hε (by positivity)), fun x hx ↦ ?_⟩
  have hsub : B x x - B y y = B (x - y) x + B y (x - y) :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective (by
      simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, hB_clm]
      ext z; simp only [sub_apply, add_apply, InnerProductSpace.rankOne_apply, inner_sub_left,
        smul_sub, sub_smul]; abel)
  have hnx : ‖x‖ ≤ ‖y‖ + 1 := by
    have := norm_sub_norm_le x y; linarith [hx.trans_le (min_le_left _ _), dist_eq_norm x y]
  calc dist (B x x) (B y y) = ‖B x x - B y y‖ := dist_eq_norm _ _
    _ ≤ ‖B (x - y) x‖ + ‖B y (x - y)‖ := hsub ▸ norm_add_le _ _
    _ = ‖x - y‖ * (‖x‖ + ‖y‖) := by simp only [hB_norm]; ring
    _ ≤ dist x y * (2 * ‖y‖ + 1) :=
        dist_eq_norm x y ▸ mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    _ < (ε / (2 * ‖y‖ + 2)) * (2 * ‖y‖ + 2) := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (hx.trans_le (min_le_right _ _)) (by linarith) dist_nonneg (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma continuous_rankOneNuclear_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Continuous (fun x : H ↦ ProbabilityTheory.rankOneNuclear x x) :=
  continuous_gauge_diag (TauCeti.nuclearGauge ℝ H H) ProbabilityTheory.rankOneNuclear
    ProbabilityTheory.toContinuousLinearMap_rankOneNuclear ProbabilityTheory.norm_rankOneNuclear

private lemma continuous_rankOneHS_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Continuous (fun x : H ↦ ProbabilityTheory.rankOneHS x x) :=
  continuous_gauge_diag ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H)
    ProbabilityTheory.rankOneHS ProbabilityTheory.toContinuousLinearMap_rankOneHS
    ProbabilityTheory.norm_rankOneHS

private lemma integrable_rankOneHS_Xstar (hs : HilbertSetting P μ M) :
    Integrable (fun ω ↦ ProbabilityTheory.rankOneHS (M.Xstar ω) (M.Xstar ω)) P :=
  (integrable_norm_sq_of_memLp_four hs.memLp_Xstar_four).mono'
    (continuous_rankOneHS_self.comp_aestronglyMeasurable M.measurable_Xstar.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by rw [ProbabilityTheory.norm_rankOneHS, ← sq])

/-- Population covariate covariance `C_X` in the Hilbert–Schmidt Banach carrier. -/
noncomputable def popCovXHS (_hs : HilbertSetting P μ M) :
    ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H₁ H₁).Carrier :=
  ∫ ω, ProbabilityTheory.rankOneHS (M.Xstar ω) (M.Xstar ω) ∂P

/-- Population covariate covariance operator `C_X = E[X ⊗ X] : H₁ →L[ℝ] H₁`. -/
noncomputable def popCovX (hs : HilbertSetting P μ M) : H₁ →L[ℝ] H₁ :=
  (popCovXHS hs).toContinuousLinearMap

theorem popCovX_apply_inner (hs : HilbertSetting P μ M) (x y : H₁) :
    ⟪popCovX hs x, y⟫_ℝ = ∫ ω, ⟪M.Xstar ω, x⟫_ℝ * ⟪M.Xstar ω, y⟫_ℝ ∂P := by
  let L : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H₁ H₁).Carrier →L[ℝ] ℝ :=
    ((innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ H₁ x)).comp
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)
  rw [show ⟪popCovX hs x, y⟫_ℝ = L (popCovXHS hs) by simp [L, popCovX, real_inner_comm],
    popCovXHS, ← L.integral_comp_comm (integrable_rankOneHS_Xstar hs)]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    simp [L, ProbabilityTheory.toContinuousLinearMap_rankOneHS,
      InnerProductSpace.rankOne_apply, real_inner_comm y])

theorem isSymmetric_popCovX (hs : HilbertSetting P μ M) :
    (popCovX hs : H₁ →ₗ[ℝ] H₁).IsSymmetric := fun x y ↦ by
  simp only [ContinuousLinearMap.coe_coe, popCovX_apply_inner]
  rw [real_inner_comm (popCovX hs y) x, popCovX_apply_inner]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

theorem isPositive_popCovX (hs : HilbertSetting P μ M) : (popCovX hs).IsPositive :=
  (ContinuousLinearMap.isPositive_iff _).mpr ⟨isSymmetric_popCovX hs, fun x ↦ by
    rw [popCovX_apply_inner hs x x]; exact integral_nonneg fun _ ↦ mul_self_nonneg _⟩

theorem isHilbertSchmidt_popCovX (hs : HilbertSetting P μ M) : (popCovX hs).IsHilbertSchmidt := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H₁
  rw [popCovX, ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ← TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b]
  exact (popCovXHS hs).mem_finiteSubmodule

theorem isCompactOperator_popCovX (hs : HilbertSetting P μ M) : IsCompactOperator (popCovX hs) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H₁
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    ((isHilbertSchmidt_popCovX hs).hilbertSchmidtEnergy_ne_top b)

private lemma hsCarrier_norm_sq_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (S : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) :
    ‖S‖ ^ 2 = S.toContinuousLinearMap.hilbertSchmidtInner S.toContinuousLinearMap := by
  simp [ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
    TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt]

private lemma norm_toContinuousLinearMap_le_hsCarrier {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) :
    ‖S.toContinuousLinearMap‖ ≤ ‖S‖ := by
  let b₀ := (exists_hilbertBasis ℝ H).choose_spec.choose
  simpa [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt] using
    ContinuousLinearMap.norm_le_hilbertSchmidtNorm S.toContinuousLinearMap b₀
      ((TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b₀).mp
        S.mem_finiteSubmodule)

private lemma toContinuousLinearMap_avg_rankOneHS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Y : ℤ → H) (n : ℕ) :
    ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      ProbabilityTheory.rankOneHS (Y (k : ℤ)) (Y (k : ℤ))).toContinuousLinearMap =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, InnerProductSpace.rankOne ℝ (Y (k : ℤ)) (Y (k : ℤ)) := by
  rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      ProbabilityTheory.toContinuousLinearMap_rankOneHS])

private lemma hilbertSchmidtInner_sum_left {α E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (s : Finset α) (f : α → E →L[ℝ] F) (hf : ∀ a ∈ s, (f a).IsHilbertSchmidt)
    {T : E →L[ℝ] F} (hT : T.IsHilbertSchmidt) :
    (∑ a ∈ s, f a).hilbertSchmidtInner T = ∑ a ∈ s, (f a).hilbertSchmidtInner T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ContinuousLinearMap.hilbertSchmidtInner_add_left (hf a (Finset.mem_insert_self a s))
        (ContinuousLinearMap.IsHilbertSchmidt.finset_sum fun x hx ↦
          hf x (Finset.mem_insert_of_mem hx)) hT,
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

private lemma hilbertSchmidtInner_sum_right {α E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : E →L[ℝ] F} (hS : S.IsHilbertSchmidt) (s : Finset α) (f : α → E →L[ℝ] F)
    (hf : ∀ a ∈ s, (f a).IsHilbertSchmidt) :
    S.hilbertSchmidtInner (∑ a ∈ s, f a) = ∑ a ∈ s, S.hilbertSchmidtInner (f a) := by
  rw [← ContinuousLinearMap.hilbertSchmidtInner_conj_symm,
    hilbertSchmidtInner_sum_left s f hf hS, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ ContinuousLinearMap.hilbertSchmidtInner_conj_symm _ _

private lemma hilbertSchmidtInner_rankOne {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v₁ v₂ : F) (u₁ u₂ : E) :
    (InnerProductSpace.rankOne ℝ v₁ u₁).hilbertSchmidtInner
        (InnerProductSpace.rankOne ℝ v₂ u₂) = ⟪v₁, v₂⟫_ℝ * ⟪u₁, u₂⟫_ℝ := by
  rw [ContinuousLinearMap.hilbertSchmidtInner_def]
  set b₀ := (exists_hilbertBasis ℝ E).choose_spec.choose
  simp_rw [show ∀ i, ⟪InnerProductSpace.rankOne ℝ v₁ u₁ (b₀ i),
      InnerProductSpace.rankOne ℝ v₂ u₂ (b₀ i)⟫_ℝ = (⟪u₁, b₀ i⟫_ℝ * ⟪b₀ i, u₂⟫_ℝ) * ⟪v₁, v₂⟫_ℝ
    from fun i ↦ by
      simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]; rw [real_inner_comm u₂ (b₀ i)]; ring,
    tsum_mul_right, b₀.tsum_inner_mul_inner u₁ u₂, mul_comm]

private lemma hsNorm_sq_avg_sub_popCovX (hs : HilbertSetting P μ M) (Y : ℤ → H₁) (n : ℕ) :
    ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        ProbabilityTheory.rankOneHS (Y (k : ℤ)) (Y (k : ℤ)) - popCovXHS hs‖ ^ 2 =
      (n : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          ⟪Y (k : ℤ), Y (l : ℤ)⟫_ℝ ^ 2 -
        2 * (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ⟪Y (k : ℤ), popCovX hs (Y (k : ℤ))⟫_ℝ +
        ‖popCovXHS hs‖ ^ 2 := by
  let A : H₁ →L[ℝ] H₁ :=
    (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, InnerProductSpace.rankOne ℝ (Y (k : ℤ)) (Y (k : ℤ))
  have hsub : ∀ k ∈ Finset.range n,
      (InnerProductSpace.rankOne ℝ (Y (k : ℤ)) (Y (k : ℤ))).IsHilbertSchmidt :=
    fun k _ ↦ isHilbertSchmidt_rankOne _ _
  have hA_hs : A.IsHilbertSchmidt :=
    (ContinuousLinearMap.IsHilbertSchmidt.finset_sum hsub).smul (n : ℝ)⁻¹
  have hC_hs := isHilbertSchmidt_popCovX hs
  have hAA : A.hilbertSchmidtInner A = (n : ℝ)⁻¹ ^ 2 *
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ⟪Y (k : ℤ), Y (l : ℤ)⟫_ℝ ^ 2 := by
    simp only [A, ContinuousLinearMap.hilbertSchmidtInner_smul_left,
      ContinuousLinearMap.hilbertSchmidtInner_smul_right, starRingEnd_apply, star_trivial,
      hilbertSchmidtInner_sum_left _ _ hsub (ContinuousLinearMap.IsHilbertSchmidt.finset_sum hsub)]
    rw [Finset.sum_congr rfl fun k hk ↦
      hilbertSchmidtInner_sum_right (hsub k hk) (Finset.range n) _ hsub]
    simp_rw [hilbertSchmidtInner_rankOne, ← sq]; ring
  have hAC : A.hilbertSchmidtInner (popCovX hs) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ⟪Y (k : ℤ), popCovX hs (Y (k : ℤ))⟫_ℝ := by
    simp only [A, ContinuousLinearMap.hilbertSchmidtInner_smul_left, starRingEnd_apply,
      star_trivial, hilbertSchmidtInner_sum_left _ _ hsub hC_hs]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    let b₀ := (exists_hilbertBasis ℝ H₁).choose_spec.choose
    rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum (hsub k hk) hC_hs b₀]
    simp_rw [show ∀ i, ⟪InnerProductSpace.rankOne ℝ (Y (k : ℤ)) (Y (k : ℤ)) (b₀ i),
        popCovX hs (b₀ i)⟫_ℝ = ⟪Y (k : ℤ), b₀ i⟫_ℝ * ⟪b₀ i, popCovX hs (Y (k : ℤ))⟫_ℝ from
      fun i ↦ by rw [InnerProductSpace.rankOne_apply, inner_smul_left, RCLike.conj_to_real,
        ← (isSymmetric_popCovX hs).apply_clm (Y (k : ℤ)) (b₀ i),
        real_inner_comm (popCovX hs (Y (k : ℤ)))], b₀.tsum_inner_mul_inner]
  rw [hsCarrier_norm_sq_eq, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    toContinuousLinearMap_avg_rankOneHS Y n]
  change (A - popCovX hs).hilbertSchmidtInner (A - popCovX hs) = _
  rw [ContinuousLinearMap.hilbertSchmidtInner_sub_left hA_hs hC_hs (hA_hs.sub hC_hs),
    ContinuousLinearMap.hilbertSchmidtInner_sub_right hA_hs hA_hs hC_hs,
    ContinuousLinearMap.hilbertSchmidtInner_sub_right hC_hs hA_hs hC_hs,
    ← ContinuousLinearMap.hilbertSchmidtInner_conj_symm (popCovX hs) A, starRingEnd_apply,
    star_trivial, hAA, hAC, hsCarrier_norm_sq_eq (popCovXHS hs)]
  change _ = _ + (popCovX hs).hilbertSchmidtInner (popCovX hs); ring

omit [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace Ω] in
private lemma hatCovXHS_eq_avg_rankOneHS (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    hatCovXHS X n ω = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      ProbabilityTheory.rankOneHS (X (k : ℤ) ω) (X (k : ℤ) ω) :=
  TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective (by
    rw [toContinuousLinearMap_hatCovXHS, toContinuousLinearMap_avg_rankOneHS (fun k ↦ X k ω) n,
      hatCovX_def])

private lemma integrable_sq_hatCovXHS_sub_popCovXHS (hs : HilbertSetting P μ M) (n : ℕ) :
    Integrable (fun ω ↦ ‖hatCovXHS M.X n ω - popCovXHS hs‖ ^ 2) P := by
  have heq : (fun ω ↦ ‖hatCovXHS M.X n ω - popCovXHS hs‖ ^ 2) = fun ω ↦
      (n : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ ^ 2 -
        2 * (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ⟪M.X (k : ℤ) ω, popCovX hs (M.X (k : ℤ) ω)⟫_ℝ +
        ‖popCovXHS hs‖ ^ 2 := funext fun ω ↦ by
    rw [hatCovXHS_eq_avg_rankOneHS, hsNorm_sq_avg_sub_popCovX hs (fun k ↦ M.X k ω)]
  have hint_kl : ∀ k l : ℕ, Integrable (fun ω ↦ ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ ^ 2) P :=
    fun k l ↦ ((integrable_norm_pow_four_of_memLp_four (hs.memLp_X_four k)).add
      (integrable_norm_pow_four_of_memLp_four (hs.memLp_X_four l))).mono'
      ((continuous_inner.measurable.comp
        ((M.measurable_X k).prodMk (M.measurable_X l))).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ ^ 2 ≤
            ‖M.X (k : ℤ) ω‖ ^ 2 * ‖M.X (l : ℤ) ω‖ ^ 2 := by
          rw [← sq_abs ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq
            (mul_pow _ _ _)
        nlinarith [sq_nonneg (‖M.X (k : ℤ) ω‖ ^ 2 - ‖M.X (l : ℤ) ω‖ ^ 2)])
  have hint_k : ∀ k : ℕ, Integrable (fun ω ↦ ⟪M.X (k : ℤ) ω, popCovX hs (M.X (k : ℤ) ω)⟫_ℝ) P :=
    fun k ↦ ((integrable_norm_sq_of_memLp_four (hs.memLp_X_four k)).const_mul
      ‖popCovX hs‖).mono' (continuous_inner.measurable.comp ((M.measurable_X k).prodMk
        ((popCovX hs).continuous.measurable.comp (M.measurable_X k)))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((popCovX hs).le_opNorm _) (norm_nonneg _))).trans_eq (by ring))
  rw [heq]
  exact (((MeasureTheory.integrable_finsetSum _ fun k _ ↦
    MeasureTheory.integrable_finsetSum _ fun l _ ↦ hint_kl k l).const_mul _).sub
    ((MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_k k).const_mul _)).add
    (integrable_const _)

theorem integral_sq_hilbertSchmidtNorm_hatCovXHS_sub_popCovXHS_le (hs : HilbertSetting P μ M) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ∫ ω, ‖hatCovXHS M.X n ω - popCovXHS hs‖ ^ 2 ∂P ≤ C := by
  let Pinf := Measure.infinitePi fun _ : ℤ ↦ μ
  refine ⟨4 * (eLpNorm (causalFunProcess hs.fX 0) 4 Pinf).toReal ^ 3 *
    ∑' m : ℕ, (eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
      causalFunProcess hs.fX 0 z.1 - coupledApprox hs.fX m 0 z) 4 (Pinf.prod Pinf)).toReal,
    fun n hn ↦ ?_⟩
  have hpop_eq : popCovXHS hs = ∫ z, ProbabilityTheory.rankOneHS (causalFunProcess hs.fX 0 z)
      (causalFunProcess hs.fX 0 z) ∂Pinf := by
    have hmap := (M.stationary_X 0).map_eq.symm.trans (hs.identDistrib_X_coord 0).map_eq
    have h1 := MeasureTheory.integral_map (μ := P) M.measurable_Xstar.aemeasurable
      continuous_rankOneHS_self.aestronglyMeasurable
    have h2 := MeasureTheory.integral_map (μ := Pinf)
      (measurable_causalFunProcess hs.measurable_fX 0).aemeasurable
      continuous_rankOneHS_self.aestronglyMeasurable
    change (∫ ω, ProbabilityTheory.rankOneHS (M.Xstar ω) (M.Xstar ω) ∂P) = _
    rw [← h1, hmap, h2]
  let f : (ℤ → H₁) → ℝ := fun seq ↦
    (n : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ⟪seq (k : ℤ), seq (l : ℤ)⟫_ℝ ^ 2 -
      2 * (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ⟪seq (k : ℤ), popCovX hs (seq (k : ℤ))⟫_ℝ +
      ‖popCovXHS hs‖ ^ 2
  have hf_meas : Measurable f :=
    ((((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
        Finset.measurable_fun_sum (Finset.range n) fun l _ ↦
          (continuous_inner.measurable.comp
            ((measurable_pi_apply (k : ℤ)).prodMk (measurable_pi_apply (l : ℤ)))).pow_const
              2).const_mul _).sub
      ((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
        continuous_inner.measurable.comp ((measurable_pi_apply (k : ℤ)).prodMk
          ((popCovX hs).continuous.measurable.comp (measurable_pi_apply (k : ℤ))))).const_mul
        _)).add_const _)
  have hint_eq : ∫ ω, ‖hatCovXHS M.X n ω - popCovXHS hs‖ ^ 2 ∂P =
      ∫ z, ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        ProbabilityTheory.rankOneHS (causalFunProcess hs.fX (k : ℤ) z)
          (causalFunProcess hs.fX (k : ℤ) z) - popCovXHS hs‖ ^ 2 ∂Pinf := by
    rw [show (fun ω ↦ ‖hatCovXHS M.X n ω - popCovXHS hs‖ ^ 2) = fun ω ↦ f (fun k ↦ M.X k ω) from
        funext fun ω ↦ by
          rw [hatCovXHS_eq_avg_rankOneHS, hsNorm_sq_avg_sub_popCovX hs (fun k ↦ M.X k ω)],
      show (fun z ↦ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        ProbabilityTheory.rankOneHS (causalFunProcess hs.fX (k : ℤ) z)
          (causalFunProcess hs.fX (k : ℤ) z) - popCovXHS hs‖ ^ 2) =
        fun z ↦ f (fun k ↦ causalFunProcess hs.fX k z) from
        funext fun z ↦ hsNorm_sq_avg_sub_popCovX hs (fun k ↦ causalFunProcess hs.fX k z) n]
    exact (hs.identDistrib_X_causal.comp hf_meas).integral_eq
  rw [hint_eq, hpop_eq]
  exact ProbabilityTheory.isLpMApproximable_covariance_rate hs.measurable_fX μ hs.l4_mApprox hn

end PopulationCovarianceAndRates

section ErrorCrossCovarianceRates

variable {H₁ H₂ Ω E : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {M : RegressionModel P (H₁ := H₁) (H₂ := H₂)}

private lemma integrable_hatCovEpsX_term (hs : HilbertSetting P μ M) (k l : ℕ) :
    Integrable (fun ω ↦ ⟪M.ε (k : ℤ) ω, M.ε (l : ℤ) ω⟫_ℝ * ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ)
      P := by
  refine ((((integrable_norm_pow_four_of_memLp_four (hs.memLp_ε_four k)).add
    (integrable_norm_pow_four_of_memLp_four (hs.memLp_ε_four l))).add
    (integrable_norm_pow_four_of_memLp_four (hs.memLp_X_four k))).add
    (integrable_norm_pow_four_of_memLp_four (hs.memLp_X_four l))).mono'
    (((continuous_inner.measurable.comp ((M.measurable_ε k).prodMk (M.measurable_ε l))).mul
      (continuous_inner.measurable.comp
        ((M.measurable_X k).prodMk (M.measurable_X l))))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  have hle := mul_le_mul (abs_real_inner_le_norm (M.ε (k : ℤ) ω) (M.ε (l : ℤ) ω))
    (abs_real_inner_le_norm (M.X (k : ℤ) ω) (M.X (l : ℤ) ω)) (abs_nonneg _) (by positivity)
  nlinarith [sq_nonneg (‖M.ε (k : ℤ) ω‖ ^ 2 - ‖M.ε (l : ℤ) ω‖ ^ 2),
    sq_nonneg (‖M.X (k : ℤ) ω‖ ^ 2 - ‖M.X (l : ℤ) ω‖ ^ 2),
    sq_nonneg (‖M.ε (k : ℤ) ω‖ * ‖M.ε (l : ℤ) ω‖ - ‖M.X (k : ℤ) ω‖ * ‖M.X (l : ℤ) ω‖)]

omit [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] [CompleteSpace H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂] [MeasurableSpace Ω] in
theorem sq_hilbertSchmidtNorm_hatCovEpsX_eq (ε : ℤ → Ω → H₂) (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    (hatCovEpsX ε X n ω).hilbertSchmidtNorm ^ 2 =
      (n : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        ⟪ε (k : ℤ) ω, ε (l : ℤ) ω⟫_ℝ * ⟪X (k : ℤ) ω, X (l : ℤ) ω⟫_ℝ := by
  have hsub : ∀ k ∈ Finset.range n,
      (InnerProductSpace.rankOne ℝ (ε (k : ℤ) ω) (X (k : ℤ) ω)).IsHilbertSchmidt :=
    fun k _ ↦ isHilbertSchmidt_rankOne _ _
  have hinner := ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm
    (hatCovEpsX ε X n ω)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hinner
  rw [← hinner, hatCovEpsX_def, hatCovYX_def,
    ContinuousLinearMap.hilbertSchmidtInner_smul_left,
    ContinuousLinearMap.hilbertSchmidtInner_smul_right, starRingEnd_apply, star_trivial,
    hilbertSchmidtInner_sum_left _ _ hsub (ContinuousLinearMap.IsHilbertSchmidt.finset_sum hsub),
    Finset.sum_congr rfl fun k hk ↦
      hilbertSchmidtInner_sum_right (hsub k hk) (Finset.range n) _ hsub]
  simp_rw [hilbertSchmidtInner_rankOne]; ring

theorem integrable_sq_hilbertSchmidtNorm_hatCovEpsX (hs : HilbertSetting P μ M) (n : ℕ) :
    Integrable (fun ω ↦ (hatCovEpsX M.ε M.X n ω).hilbertSchmidtNorm ^ 2) P := by
  simp_rw [sq_hilbertSchmidtNorm_hatCovEpsX_eq]
  exact (MeasureTheory.integrable_finsetSum _ fun k _ ↦
    MeasureTheory.integrable_finsetSum _ fun l _ ↦ integrable_hatCovEpsX_term hs k l).const_mul _

theorem integral_sq_hilbertSchmidtNorm_hatCovEpsX_eq (hs : HilbertSetting P μ M) (n : ℕ) :
    ∫ ω, (hatCovEpsX M.ε M.X n ω).hilbertSchmidtNorm ^ 2 ∂P =
      (n : ℝ)⁻¹ * (∫ ω, ‖M.εstar ω‖ ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hatCovEpsX_zero]
  simp_rw [sq_hilbertSchmidtNorm_hatCovEpsX_eq]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun k _ ↦
    MeasureTheory.integrable_finsetSum _ fun l _ ↦ integrable_hatCovEpsX_term hs k l]
  have hoff : ∀ k l : ℕ, k < l →
      ∫ ω, ⟪M.ε (k : ℤ) ω, M.ε (l : ℤ) ω⟫_ℝ * ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ ∂P = 0 := by
    intro k l hkl
    let g : H₁ × H₁ × H₂ → H₂ := fun p ↦ ⟪p.1, p.2.1⟫_ℝ • p.2.2
    have hg_cont : Continuous g :=
      (continuous_inner.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).smul
        (continuous_snd.comp continuous_snd)
    have hY_meas : Measurable (fun ω ↦ (M.X (k : ℤ) ω, M.X (l : ℤ) ω, M.ε (k : ℤ) ω)) :=
      (M.measurable_X k).prodMk ((M.measurable_X l).prodMk (M.measurable_ε k))
    have hg_int : Integrable (fun ω ↦ g (M.X (k : ℤ) ω, M.X (l : ℤ) ω, M.ε (k : ℤ) ω)) P := by
      refine ((((integrable_norm_pow_four_of_memLp_four (hs.memLp_X_four k)).add
        (integrable_norm_pow_four_of_memLp_four (hs.memLp_X_four l))).add
        (integrable_norm_pow_four_of_memLp_four (hs.memLp_ε_four k))).add
        (integrable_const (1 : ℝ))).mono' (hg_cont.measurable.comp hY_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]; simp only [g, norm_smul, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_right
        (abs_real_inner_le_norm (M.X (k : ℤ) ω) (M.X (l : ℤ) ω)) (norm_nonneg (M.ε (k : ℤ) ω))
      nlinarith [sq_nonneg (‖M.X (k : ℤ) ω‖ ^ 2 - ‖M.X (l : ℤ) ω‖ ^ 2),
        sq_nonneg (‖M.X (k : ℤ) ω‖ * ‖M.X (l : ℤ) ω‖ - ‖M.ε (k : ℤ) ω‖),
        sq_nonneg (‖M.ε (k : ℤ) ω‖ ^ 2 - 1), norm_nonneg (M.X (k : ℤ) ω),
        norm_nonneg (M.X (l : ℤ) ω), norm_nonneg (M.ε (k : ℤ) ω)]
    have hbilin := (hs.errorIndep.indep_ε_gt_pair (Int.ofNat_lt.mpr hkl)).integral_bilin_comp_comp
      (M.measurable_ε l).aemeasurable hY_meas.aemeasurable
      ((integrable_map_measure aestronglyMeasurable_id (M.measurable_ε l).aemeasurable).2
        ((hs.memLp_ε_four l).integrable (by norm_num)))
      ((integrable_map_measure hg_cont.aestronglyMeasurable hY_meas.aemeasurable).2 hg_int)
      (innerSL ℝ)
    simp only [id_eq] at hbilin
    rw [show (fun ω ↦ ⟪M.ε (k : ℤ) ω, M.ε (l : ℤ) ω⟫_ℝ * ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ) =
        fun ω ↦ innerSL ℝ (M.ε (l : ℤ) ω) (g (M.X (k : ℤ) ω, M.X (l : ℤ) ω, M.ε (k : ℤ) ω)) from
        funext fun ω ↦ by
          simp only [g, innerSL_apply_apply, inner_smul_right, real_inner_comm (M.ε (l : ℤ) ω)]
          ring,
      hbilin, ((isErrorIndep_iff M).mp hs.errorIndep).1 l |>.2, map_zero, zero_apply]
  have hrow : ∀ k ∈ Finset.range n, ∫ ω, ∑ l ∈ Finset.range n,
        ⟪M.ε (k : ℤ) ω, M.ε (l : ℤ) ω⟫_ℝ * ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ ∂P =
      (∫ ω, ‖M.εstar ω‖ ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) := fun k hk ↦ by
    rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ integrable_hatCovEpsX_term hs k l,
      Finset.sum_eq_single k]
    · simp_rw [real_inner_self_eq_norm_sq]
      exact (((hs.errorIndep.indep_ε_X k).comp (measurable_norm.pow_const 2)
        (measurable_norm.pow_const 2)).integral_fun_mul_eq_mul_integral
        ((M.measurable_ε k).norm.pow_const 2).aestronglyMeasurable
        ((M.measurable_X k).norm.pow_const 2).aestronglyMeasurable).trans (by
          rw [((M.identDistrib_ε k).comp (measurable_norm.pow_const 2)).integral_eq,
            ((M.stationary_X k).comp (measurable_norm.pow_const 2)).integral_eq]; rfl)
    · intro l _ hlk
      rcases lt_or_gt_of_ne hlk with hlt | hgt
      · rw [show (fun ω ↦ ⟪M.ε (k : ℤ) ω, M.ε (l : ℤ) ω⟫_ℝ * ⟪M.X (k : ℤ) ω, M.X (l : ℤ) ω⟫_ℝ) =
            fun ω ↦ ⟪M.ε (l : ℤ) ω, M.ε (k : ℤ) ω⟫_ℝ * ⟪M.X (l : ℤ) ω, M.X (k : ℤ) ω⟫_ℝ from
            funext fun ω ↦ by rw [real_inner_comm (M.ε _ ω), real_inner_comm (M.X _ ω)]]
        exact hoff l k hlt
      · exact hoff k l hgt
    · exact fun h ↦ absurd hk h
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

end ErrorCrossCovarianceRates

section EstimatorMeasurability

section PureSampleSpace

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
  [mΩ : MeasurableSpace Ω]

private def opPow (T : H₁ →L[ℝ] H₁) : ℕ → H₁ →L[ℝ] H₁
  | 0 => 1
  | d + 1 => T ∘L opPow T d

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] in
private lemma opPow_comm {T : H₁ →L[ℝ] H₁} (d : ℕ) (x : H₁) :
    opPow T d (T x) = T (opPow T d x) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [opPow, ContinuousLinearMap.comp_apply, ih]

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] in
private lemma isSymmetric_opPow {T : H₁ →L[ℝ] H₁} (hT : (T : H₁ →ₗ[ℝ] H₁).IsSymmetric) (d : ℕ) :
    (opPow T d : H₁ →ₗ[ℝ] H₁).IsSymmetric := by
  induction d with
  | zero => intro u v; simp [opPow]
  | succ d ih =>
    intro u v; simp only [ContinuousLinearMap.coe_coe, opPow, ContinuousLinearMap.comp_apply]
    rw [hT.apply_clm, ih.apply_clm, opPow_comm]

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] in
private lemma opPow_eigvec {T : H₁ →L[ℝ] H₁} {v : H₁} {c : ℝ} (hv : T v = c • v) (d : ℕ) :
    opPow T d v = c ^ d • v := by
  induction d with
  | zero => simp [opPow]
  | succ d ih =>
    simp only [opPow, ContinuousLinearMap.comp_apply, ih, map_smul, hv, smul_smul, pow_succ]

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [BorelSpace H₁] in
private lemma measurable_uncurry_opPow {T : Ω → H₁ →L[ℝ] H₁}
    (hT : Measurable (fun p : Ω × H₁ ↦ T p.1 p.2)) (d : ℕ) :
    Measurable (fun p : Ω × H₁ ↦ opPow (T p.1) d p.2) := by
  induction d with
  | zero => simpa [opPow] using measurable_snd
  | succ d ih => exact hT.comp (measurable_fst.prodMk ih)

omit [CompleteSpace H₁] in
private lemma measurable_uncurry_hatCovX (X : ℤ → Ω → H₁) (n : ℕ)
    (hX : ∀ k : ℕ, k < n → Measurable (X (k : ℤ))) :
    Measurable (fun p : Ω × H₁ ↦ hatCovX X n p.1 p.2) := by
  simp_rw [hatCovX_apply]
  refine Measurable.const_smul (Finset.measurable_fun_sum (Finset.range n) fun k hk ↦ ?_) _
  have hXk : Measurable (fun p : Ω × H₁ ↦ X (k : ℤ) p.1) :=
    (hX k (Finset.mem_range.mp hk)).comp measurable_fst
  exact (continuous_inner.measurable.comp (hXk.prodMk measurable_snd)).smul hXk

omit [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace Ω] in
private lemma opPow_smul_hatCovX_succ (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) (c : ℝ) (r : ℕ) (y : H₁) :
    opPow (c • hatCovX X n ω) (r + 1) y = ∑ j ∈ Finset.range n,
      ((c * (hatSpecDecomp X n ω).eigval j) ^ (r + 1) *
        ⟪(hatSpecDecomp X n ω).eigvec j, y⟫_ℝ) • (hatSpecDecomp X n ω).eigvec j := by
  let d := hatSpecDecomp X n ω
  induction r with
  | zero =>
    rw [opPow, opPow, ContinuousLinearMap.comp_apply, one_apply_eq_self, smul_apply]
    conv_lhs => rw [hatCovX_eq_sum_rankOne_eigvec X n ω]
    simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
  | succ r ih =>
    rw [opPow, ContinuousLinearMap.comp_apply, ih, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_apply, d.apply_eigvec j, smul_smul, smul_smul]; congr 1; ring

omit [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace Ω] in
private lemma bernsteinEval_eq_sum (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) (c : ℝ)
    (N : ℕ) (f : C(unitInterval, ℝ)) (hf0 : f 0 = 0)
    (hc : ∀ j : ℕ, c * (hatSpecDecomp X n ω).eigval j ∈ unitInterval) (x : H₁) :
    (∑ r : Fin (N + 1), if r.1 = 0 then (0 : H₁) else
        (f (bernstein.z r) * (N.choose r.1 : ℝ)) •
          opPow (c • hatCovX X n ω) r.1 (opPow (1 - c • hatCovX X n ω) (N - r.1) x)) =
      ∑ j ∈ Finset.range n,
        (bernsteinApproximation N f ⟨c * (hatSpecDecomp X n ω).eigval j, hc j⟩ *
          ⟪(hatSpecDecomp X n ω).eigvec j, x⟫_ℝ) • (hatSpecDecomp X n ω).eigvec j := by
  let d := hatSpecDecomp X n ω
  have hsym : ((1 - c • hatCovX X n ω : H₁ →L[ℝ] H₁) : H₁ →ₗ[ℝ] H₁).IsSymmetric := fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, smul_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [(isSymmetric_hatCovX X n ω).apply_clm u v]
  have heig : ∀ j, (1 - c • hatCovX X n ω) (d.eigvec j) = (1 - c * d.eigval j) • d.eigvec j :=
    fun j ↦ by simp only [sub_apply, one_apply_eq_self, smul_apply, d.apply_eigvec j, smul_smul,
      sub_smul, one_smul]
  have hterm : ∀ r : Fin (N + 1), (if r.1 = 0 then (0 : H₁) else
        (f (bernstein.z r) * (N.choose r.1 : ℝ)) •
          opPow (c • hatCovX X n ω) r.1 (opPow (1 - c • hatCovX X n ω) (N - r.1) x)) =
      ∑ j ∈ Finset.range n, (bernstein N r ⟨c * d.eigval j, hc j⟩ * f (bernstein.z r) *
        ⟪d.eigvec j, x⟫_ℝ) • d.eigvec j := fun r ↦ by
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · simp only [hr0, ↓reduceIte]; have hr : r = 0 := Fin.ext hr0; subst hr
      symm; exact Finset.sum_eq_zero fun j _ ↦ by simp [hf0]
    · simp only [hrpos.ne', ↓reduceIte]
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
      rw [hr', opPow_smul_hatCovX_succ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← (isSymmetric_opPow hsym (N - (r' + 1))).apply_clm (d.eigvec j) x,
        opPow_eigvec (heig j), inner_smul_left, RCLike.conj_to_real]
      congr 1; simp only [bernstein_apply, d]; rw [Nat.succ_eq_add_one]; ring
  simp_rw [hterm, Finset.sum_comm (s := Finset.univ) (t := Finset.range n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bernsteinApproximation.apply, Finset.sum_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [d, smul_eq_mul]

private noncomputable def rampV (mn : ℝ) (M k : ℕ) : ℝ :=
  if 0 < mn then mn⁻¹ / M else 2 / (k + 2 : ℝ)

private lemma rampV_pos (mn : ℝ) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : 0 < rampV mn M k := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases hm : 0 < mn <;> simp only [rampV, hm, ↓reduceIte] <;> positivity

private noncomputable def rampCont (mn : ℝ) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    C(unitInterval, ℝ) where
  toFun t := max 0 (min 1 (((t : ℝ) - (1 - (k + 2 : ℝ)⁻¹) * rampV mn M k) /
      (rampV mn M k - (1 - (k + 2 : ℝ)⁻¹) * rampV mn M k))) *
    ((M : ℝ) * max (t : ℝ) (rampV mn M k))⁻¹
  continuous_toFun := ((continuous_const.max (continuous_const.min
    ((continuous_subtype_val.sub continuous_const).div_const _))).mul
    ((continuous_const.mul (continuous_subtype_val.max continuous_const)).inv₀ fun t ↦
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (lt_of_lt_of_le (rampV_pos mn hM k) (le_max_right _ _)).ne'))

private noncomputable def rampDeg (mn : ℝ) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : ℕ :=
  ((bernsteinApproximation_uniform (rampCont mn hM k)).eventually
    (Metric.ball_mem_nhds (rampCont mn hM k)
      (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹))).exists.choose

private lemma rampCont_of_ge (mn : ℝ) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) {t : unitInterval}
    (ht : rampV mn M k ≤ (t : ℝ)) : rampCont mn hM k t = ((M : ℝ) * t)⁻¹ := by
  have huv : 0 < rampV mn M k - (1 - (k + 2 : ℝ)⁻¹) * rampV mn M k := by
    nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < k + 2), rampV_pos mn hM k]
  have h1 : 1 ≤ ((t : ℝ) - (1 - (k + 2 : ℝ)⁻¹) * rampV mn M k) /
      (rampV mn M k - (1 - (k + 2 : ℝ)⁻¹) * rampV mn M k) := (one_le_div huv).mpr (by linarith)
  simp only [rampCont, ContinuousMap.coe_mk, min_eq_left h1, max_eq_right zero_le_one, one_mul,
    max_eq_left ht]

private lemma rampCont_of_le (mn : ℝ) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) {t : unitInterval}
    (ht : (t : ℝ) ≤ (1 - (k + 2 : ℝ)⁻¹) * rampV mn M k) : rampCont mn hM k t = 0 := by
  have huv : 0 < rampV mn M k - (1 - (k + 2 : ℝ)⁻¹) * rampV mn M k := by
    nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < k + 2), rampV_pos mn hM k]
  have hle : ((t : ℝ) - (1 - (k + 2 : ℝ)⁻¹) * rampV mn M k) /
      (rampV mn M k - (1 - (k + 2 : ℝ)⁻¹) * rampV mn M k) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) huv.le
  simp only [rampCont, ContinuousMap.coe_mk, min_eq_right (hle.trans zero_le_one), max_eq_left hle,
    zero_mul]

private lemma rampCont_zero (mn : ℝ) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : rampCont mn hM k 0 = 0 :=
  rampCont_of_le mn hM k (mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀
    (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]))) (rampV_pos mn hM k).le)

omit [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace Ω] in
private lemma tendsto_bernstein_rampCutoff (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n M : ℕ)
    (hM : 1 ≤ M) (ω : Ω) (hMeig : ∀ j, (hatSpecDecomp X n ω).eigval j ≤ (M : ℝ)) {j : ℕ}
    (hj : j ∈ Finset.range n) :
    let t : unitInterval := ⟨(M : ℝ)⁻¹ * (hatSpecDecomp X n ω).eigval j,
      ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) ((hatSpecDecomp X n ω).eigval_nonneg j),
       inv_mul_le_one_of_le₀ (hMeig j) (Nat.cast_nonneg M)⟩⟩
    Tendsto (fun k ↦ bernsteinApproximation (rampDeg (m n) hM k) (rampCont (m n) hM k) t) atTop
      (𝓝 (if j < truncationParam X m n ω then ((hatSpecDecomp X n ω).eigval j)⁻¹ else 0)) := by
  intro t
  have hber_err : Tendsto (fun k ↦ bernsteinApproximation (rampDeg (m n) hM k)
      (rampCont (m n) hM k) t - rampCont (m n) hM k t) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ by
        have hspec := ((bernsteinApproximation_uniform (rampCont (m n) hM k)).eventually
          (Metric.ball_mem_nhds (rampCont (m n) hM k)
            (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹))).exists.choose_spec
        rw [dist_eq_norm] at hspec
        simpa [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm
          (bernsteinApproximation (rampDeg (m n) hM k) (rampCont (m n) hM k) -
            rampCont (m n) hM k) t).trans hspec.le))
  have hj_iff : j < truncationParam X m n ω ↔
      0 < (hatSpecDecomp X n ω).eigval j ∧ (m n)⁻¹ ≤ (hatSpecDecomp X n ω).eigval j :=
    ⟨fun hlt ↦ ⟨eigval_pos_of_lt_truncationParam X m n ω hlt,
        inv_le_eigval_of_lt_truncationParam X m n ω hlt⟩, fun ⟨hpos, hinv⟩ ↦ by
      have hle : j + 1 ≤ truncationParam X m n ω := by
        rw [truncationParam_def]; exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by simpa using ⟨hpos, hinv⟩⟩)
      omega⟩
  have hMt : (M : ℝ) * t = (hatSpecDecomp X n ω).eigval j := by
    dsimp only [t]; rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hf_lim : Tendsto (fun k ↦ rampCont (m n) hM k t) atTop
      (𝓝 (if j < truncationParam X m n ω then ((hatSpecDecomp X n ω).eigval j)⁻¹ else 0)) := by
    by_cases hjT : j < truncationParam X m n ω
    · simp only [hjT, ↓reduceIte, ← hMt]; have hcond := hj_iff.mp hjT
      have hev : ∀ᶠ k : ℕ in atTop, rampV (m n) M k ≤ (t : ℝ) := by
        by_cases hm : 0 < m n
        · refine Eventually.of_forall fun k ↦ ?_
          simp only [rampV, hm, ↓reduceIte, t, div_eq_mul_inv]; rw [mul_comm ((m n)⁻¹)]
          exact mul_le_mul_of_nonneg_left hcond.2 (by positivity)
        · have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) * ((k : ℝ) + 2)⁻¹) atTop (𝓝 (2 * 0)) :=
            tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [mul_zero] at hlim
          exact (hlim.congr fun k ↦ by simp [rampV, hm, div_eq_mul_inv]).eventually
            (eventually_le_nhds (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM)) hcond.1))
      obtain ⟨K', hK'⟩ := eventually_atTop.mp hev
      exact tendsto_atTop_of_eventually_const (i₀ := K') fun k hk ↦ rampCont_of_ge (m n) hM k
        (hK' k hk)
    · simp only [hjT, ↓reduceIte]
      have hnot : ¬ (0 < (hatSpecDecomp X n ω).eigval j ∧
          (m n)⁻¹ ≤ (hatSpecDecomp X n ω).eigval j) := fun h ↦ hjT (hj_iff.mpr h)
      have hev : ∀ᶠ k : ℕ in atTop, (t : ℝ) ≤ (1 - ((k : ℝ) + 2)⁻¹) * rampV (m n) M k := by
        by_cases hm : 0 < m n
        · have hlt : (hatSpecDecomp X n ω).eigval j < (m n)⁻¹ := by
            by_contra hge; exact hnot ⟨(inv_pos.mpr hm).trans_le (not_lt.mp hge), not_lt.mp hge⟩
          have htlt : (t : ℝ) < (m n)⁻¹ / M := by
            simp only [t]; rw [div_eq_mul_inv, mul_comm]; gcongr
          have hlim : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * ((m n)⁻¹ / M)) atTop
              (𝓝 ((1 - 0) * ((m n)⁻¹ / M))) :=
            (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul tendsto_const_nhds
          rw [sub_zero, one_mul] at hlim
          exact (hlim.congr fun k ↦ by
            simp only [rampV, hm, ↓reduceIte]).eventually (eventually_ge_nhds htlt)
        · have heig0 : (hatSpecDecomp X n ω).eigval j = 0 :=
            le_antisymm (not_lt.mp fun hp ↦ hnot ⟨hp, (inv_nonpos.mpr (not_lt.mp hm)).trans
              ((hatSpecDecomp X n ω).eigval_nonneg j)⟩) ((hatSpecDecomp X n ω).eigval_nonneg j)
          rw [show (t : ℝ) = 0 from by simp [t, heig0]]
          exact Eventually.of_forall fun k : ℕ ↦ mul_nonneg (sub_nonneg.mpr
            (inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])))
            (rampV_pos (m n) hM k).le
      obtain ⟨K', hK'⟩ := eventually_atTop.mp hev
      exact tendsto_atTop_of_eventually_const (i₀ := K') fun k hk ↦ rampCont_of_le (m n) hM k
        (hK' k hk)
  simpa using hber_err.add hf_lim

private lemma measurable_uncurry_hatCovXInvTrunc_aux (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ)
    (hX : ∀ k : ℕ, k < n → Measurable (X (k : ℤ))) :
    Measurable (fun p : Ω × H₁ ↦ hatCovXInvTrunc X m n p.1 p.2) := by
  let Mof : Ω → ℕ := fun ω ↦
    Nat.ceil (1 + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖X (k : ℤ) ω‖ ^ 2)
  have hMof_meas : Measurable Mof := (measurable_const.add (measurable_const.mul
    (Finset.measurable_fun_sum _ fun k hk ↦
      (hX k (Finset.mem_range.mp hk)).norm.pow_const 2))).nat_ceil
  have hMof_pos : ∀ ω, 1 ≤ Mof ω := fun ω ↦ Nat.one_le_ceil_iff.mpr (by
    linarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun k (_ : k ∈ Finset.range n) ↦ sq_nonneg ‖X (k : ℤ) ω‖)])
  have hMof_eig : ∀ ω j, (hatSpecDecomp X n ω).eigval j ≤ (Mof ω : ℝ) := fun ω j ↦ by
    have htr : (hatCovX X n ω).operatorTrace =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖X (k : ℤ) ω‖ ^ 2 := by
      rw [hatCovX_def, ContinuousLinearMap.operatorTrace_smul,
        ContinuousLinearMap.operatorTrace_finset_sum]
      · simp_rw [ContinuousLinearMap.operatorTrace_rankOne, real_inner_self_eq_norm_sq]
      · exact fun k _ ↦ ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
          (ContinuousLinearMap.rankOne_mem_traceClass _ _)
          (exists_hilbertBasis ℝ H₁).choose_spec.choose
    have hle_tr : (hatSpecDecomp X n ω).eigval j ≤ (hatCovX X n ω).operatorTrace := by
      by_cases hj : j < n
      · rw [operatorTrace_hatCovX]; simpa only [← hatSpecDecomp_eigval_eq_posEigval] using
          Finset.single_le_sum (f := (hatSpecDecomp X n ω).eigval)
            (fun r _ ↦ (hatSpecDecomp X n ω).eigval_nonneg r) (Finset.mem_range.mpr hj)
      · rw [eigval_hatSpecDecomp_eq_zero_of_ge X n ω (not_lt.mp hj), operatorTrace_hatCovX]
        exact Finset.sum_nonneg fun _ _ ↦ ContinuousLinearMap.posEigval_nonneg _ _
    exact hle_tr.trans (htr ▸ le_trans (by linarith) (Nat.le_ceil _))
  have hpiece_meas : ∀ M : ℕ, Measurable (fun p : Ω × H₁ ↦
      if Mof p.1 = M then hatCovXInvTrunc X m n p.1 p.2 else 0) := fun M ↦ by
    by_cases hM : 1 ≤ M
    · let approx : ℕ → Ω × H₁ → H₁ := fun k p ↦ if Mof p.1 = M then
        ∑ r : Fin (rampDeg (m n) hM k + 1), if r.1 = 0 then (0 : H₁) else
          (rampCont (m n) hM k (bernstein.z r) * ((rampDeg (m n) hM k).choose r.1 : ℝ)) •
            opPow ((M : ℝ)⁻¹ • hatCovX X n p.1) r.1
              (opPow (1 - (M : ℝ)⁻¹ • hatCovX X n p.1) (rampDeg (m n) hM k - r.1) p.2) else 0
      have hS_meas : Measurable (fun p : Ω × H₁ ↦ ((M : ℝ)⁻¹ • hatCovX X n p.1) p.2) :=
        (measurable_uncurry_hatCovX X n hX).const_smul _
      have hIS_meas : Measurable (fun p : Ω × H₁ ↦ (1 - (M : ℝ)⁻¹ • hatCovX X n p.1) p.2) := by
        simp_rw [sub_apply, one_apply_eq_self]; exact measurable_snd.sub hS_meas
      have happrox_meas : ∀ k : ℕ, Measurable (approx k) := fun k ↦
        Measurable.ite ((hMof_meas (MeasurableSet.singleton M)).preimage measurable_fst)
          (Finset.measurable_fun_sum Finset.univ fun r _ ↦ by
            by_cases hr0 : r.1 = 0
            · simp [hr0, measurable_const]
            · simp only [hr0, ↓reduceIte]
              exact ((measurable_uncurry_opPow (T := fun ω ↦ (M : ℝ)⁻¹ • hatCovX X n ω) hS_meas
                r.1).comp (measurable_fst.prodMk (measurable_uncurry_opPow
                  (T := fun ω ↦ 1 - (M : ℝ)⁻¹ • hatCovX X n ω) hIS_meas
                  (rampDeg (m n) hM k - r.1)))).const_smul _) measurable_const
      refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
      by_cases hMp : Mof p.1 = M
      · simp only [approx, hMp, ↓reduceIte]
        have hMeig : ∀ j, (hatSpecDecomp X n p.1).eigval j ≤ (M : ℝ) :=
          fun j ↦ (hMof_eig p.1 j).trans_eq (by rw [hMp])
        have hc_mem : ∀ j : ℕ, (M : ℝ)⁻¹ * (hatSpecDecomp X n p.1).eigval j ∈ unitInterval :=
          fun j ↦ ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
            ((hatSpecDecomp X n p.1).eigval_nonneg j),
            inv_mul_le_one_of_le₀ (hMeig j) (Nat.cast_nonneg M)⟩
        simp_rw [fun k ↦ bernsteinEval_eq_sum X n p.1 (M : ℝ)⁻¹ (rampDeg (m n) hM k)
          (rampCont (m n) hM k) (rampCont_zero (m n) hM k) hc_mem p.2]
        have hrhs_eq : (∑ j ∈ Finset.range n, ((if j < truncationParam X m n p.1 then
            ((hatSpecDecomp X n p.1).eigval j)⁻¹ else 0) * ⟪(hatSpecDecomp X n p.1).eigvec j,
              p.2⟫_ℝ) • (hatSpecDecomp X n p.1).eigvec j) = hatCovXInvTrunc X m n p.1 p.2 := by
          rw [hatCovXInvTrunc_apply, show Finset.range (truncationParam X m n p.1) =
              (Finset.range n).filter (fun j ↦ j < truncationParam X m n p.1) from by
            ext j; simp only [Finset.mem_range, Finset.mem_filter]
            exact ⟨fun hj ↦ ⟨hj.trans_le (truncationParam_le X m n p.1), hj⟩, fun h ↦ h.2⟩,
            Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        simpa only [hrhs_eq] using tendsto_finsetSum (Finset.range n) fun j hj ↦
          ((tendsto_bernstein_rampCutoff X m n M hM p.1 hMeig hj).mul_const
            ⟪(hatSpecDecomp X n p.1).eigvec j, p.2⟫_ℝ).smul_const ((hatSpecDecomp X n p.1).eigvec j)
      · simp only [approx, hMp, ↓reduceIte]; exact tendsto_const_nhds
    · exact (show (fun p : Ω × H₁ ↦
          if Mof p.1 = M then hatCovXInvTrunc X m n p.1 p.2 else 0) = fun _ ↦ 0 from by
        ext p; simp [show Mof p.1 ≠ M from fun h ↦ hM (h ▸ hMof_pos p.1)]) ▸ measurable_const
  intro s hs_meas
  rw [show (fun p : Ω × H₁ ↦ hatCovXInvTrunc X m n p.1 p.2) ⁻¹' s =
      ⋃ M : ℕ, (Mof ∘ Prod.fst) ⁻¹' {M} ∩
        (fun p : Ω × H₁ ↦ if Mof p.1 = M then hatCovXInvTrunc X m n p.1 p.2 else 0) ⁻¹' s from by
    ext p; exact ⟨fun hp ↦ Set.mem_iUnion.mpr ⟨Mof p.1, rfl, by simpa using hp⟩, fun hp ↦ by
      rcases Set.mem_iUnion.mp hp with ⟨M, hMp, hps⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at hMp hps
      simpa [hMp] using hps⟩]
  exact MeasurableSet.iUnion fun M ↦
    ((hMof_meas (MeasurableSet.singleton M)).preimage measurable_fst).inter (hpiece_meas M hs_meas)

private lemma measurable_uncurry_hatRho_aux (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (m : ℕ → ℝ) (n : ℕ)
    (hX : ∀ k : ℕ, k < n → Measurable (X (k : ℤ)))
    (hY : ∀ k : ℕ, k < n → Measurable (Y (k : ℤ))) :
    Measurable (fun p : Ω × H₁ ↦ hatRho X Y m n p.1 p.2) := by
  simp_rw [hatRho_apply, hatCovYX_apply]
  have hinv := measurable_uncurry_hatCovXInvTrunc_aux X m n hX
  refine Measurable.const_smul (Finset.measurable_fun_sum (Finset.range n) fun k hk ↦ ?_) _
  exact (continuous_inner.measurable.comp (((hX k (Finset.mem_range.mp hk)).comp
    measurable_fst).prodMk hinv)).smul ((hY k (Finset.mem_range.mp hk)).comp measurable_fst)

end PureSampleSpace

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Sample σ-algebra generated by the training sample `(X_k, ε_k)_{k < n}`. -/
@[instance_reducible]
noncomputable def sampleSigma_hatRho (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (n : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (k : Fin n) ↦ (M.X (k : ℤ) ω, M.ε (k : ℤ) ω)) inferInstance

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [SecondCountableTopology H₂] in
theorem sampleSigma_hatRho_le (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (n : ℕ) :
    sampleSigma_hatRho M n ≤ mΩ :=
  (measurable_pi_iff.mpr fun k : Fin n ↦ (M.measurable_X k.1).prodMk (M.measurable_ε k.1)).comap_le

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [SecondCountableTopology H₂] in
theorem measurable_X_sampleSigma_hatRho (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (n k : ℕ) (hk : k < n) : Measurable[sampleSigma_hatRho M n] (M.X (k : ℤ)) :=
  (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ H₁ × H₂) ⟨k, hk⟩)).comp
    (comap_measurable _)

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [SecondCountableTopology H₂] in
theorem measurable_ε_sampleSigma_hatRho (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (n k : ℕ) (hk : k < n) : Measurable[sampleSigma_hatRho M n] (M.ε (k : ℤ)) :=
  (measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin n ↦ H₁ × H₂) ⟨k, hk⟩)).comp
    (comap_measurable _)

omit [SecondCountableTopology H₂] in
theorem measurable_hatCovXInvTrunc_apply (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (m : ℕ → ℝ) (n : ℕ) :
    @Measurable (Ω × H₁) H₁ (@Prod.instMeasurableSpace Ω H₁ (sampleSigma_hatRho M n) _) _
      (fun p ↦ hatCovXInvTrunc M.X m n p.1 p.2) :=
  measurable_uncurry_hatCovXInvTrunc_aux (mΩ := sampleSigma_hatRho M n) M.X m n
    (measurable_X_sampleSigma_hatRho M n)

theorem measurable_hatRho_uncurry (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    (m : ℕ → ℝ) (n : ℕ) :
    @Measurable (Ω × H₁) H₂ (@Prod.instMeasurableSpace Ω H₁ (sampleSigma_hatRho M n) _) _
      (Function.uncurry (fun ω x ↦ hatRho M.X M.Y m n ω x)) :=
  measurable_uncurry_hatRho_aux (mΩ := sampleSigma_hatRho M n) M.X M.Y m n
    (measurable_X_sampleSigma_hatRho M n) fun k hk ↦ by
      change Measurable[sampleSigma_hatRho M n] (fun ω ↦ M.Y (k : ℤ) ω)
      simp_rw [RegressionModel.Y_apply]
      exact (M.measurable_ρ.comp (measurable_X_sampleSigma_hatRho M n k hk)).add
        (measurable_ε_sampleSigma_hatRho M n k hk)

/-- `SampleEstimator` instance packaging `hatRho` over `sampleSigma_hatRho M n`. -/
noncomputable def sampleEstimator_hatRho (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (m : ℕ → ℝ)
    (indep_Xstar :
      ∀ n : ℕ, Indep (sampleSigma_hatRho M n) (MeasurableSpace.comap M.Xstar inferInstance) P)
    (indep_εstar :
      ∀ n : ℕ, Indep (sampleSigma_hatRho M n) (MeasurableSpace.comap M.εstar inferInstance) P) :
    SampleEstimator P M where
  sampleSigma := sampleSigma_hatRho M
  sampleSigma_le := sampleSigma_hatRho_le M
  ρHat n ω x := hatRho M.X M.Y m n ω x
  measurable_ρHat_uncurry := measurable_hatRho_uncurry M m
  measurable_X_sample := measurable_X_sampleSigma_hatRho M
  measurable_ε_sample := measurable_ε_sampleSigma_hatRho M
  indep_sample_Xstar := indep_Xstar
  indep_sample_εstar := indep_εstar

theorem measurable_hatRho_eval (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (m : ℕ → ℝ) (n : ℕ)
    {Z : Ω → H₁} (hZ : Measurable Z) : Measurable (fun ω ↦ hatRho M.X M.Y m n ω (Z ω)) :=
  ((measurable_hatRho_uncurry M m n).mono
    (MeasurableSpace.prod_mono (sampleSigma_hatRho_le M n) le_rfl) le_rfl).comp
    (measurable_id.prodMk hZ)

theorem measurable_norm_empiricalPredErrNuclear_hatRho {H₂' : Type*} [NormedAddCommGroup H₂']
    [InnerProductSpace ℝ H₂'] [CompleteSpace H₂'] [SecondCountableTopology H₂']
    [MeasurableSpace H₂'] [BorelSpace H₂']
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂')) (m : ℕ → ℝ) (n : ℕ) :
    Measurable (fun ω ↦ ‖empiricalPredErrNuclear M.ρ (fun m' ω' x ↦ hatRho M.X M.Y m m' ω' x)
      M.X n ω‖) := by
  have hterm : ∀ k : ℕ, StronglyMeasurable (fun ω ↦ ProbabilityTheory.rankOneNuclear
      (hatRho M.X M.Y m n ω (M.X (k : ℤ) ω) - M.ρ (M.X (k : ℤ) ω))
      (hatRho M.X M.Y m n ω (M.X (k : ℤ) ω) - M.ρ (M.X (k : ℤ) ω))) := fun k ↦
    continuous_rankOneNuclear_self.comp_stronglyMeasurable
      ((measurable_hatRho_eval M m n (M.measurable_X k)).sub
        (M.measurable_ρ.comp (M.measurable_X k))).stronglyMeasurable
  have hsum : StronglyMeasurable (fun ω ↦ empiricalPredErrNuclear M.ρ
      (fun m' ω' x ↦ hatRho M.X M.Y m m' ω' x) M.X n ω) := by
    simp_rw [empiricalPredErrNuclear_def, ← ProbabilityTheory.rankOneNuclear_def]
    refine (continuous_const_smul (n : ℝ)⁻¹).comp_stronglyMeasurable ?_
    convert Finset.stronglyMeasurable_sum (Finset.range n) fun k _ ↦ hterm k using 1
    ext ω; simp [Finset.sum_apply]
  exact hsum.norm.measurable

end EstimatorMeasurability

section MainProposition1

variable {H₁ H₂ Ω E : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {M : RegressionModel P (H₁ := H₁) (H₂ := H₂)}

private lemma countable_of_orthonormal {B H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SecondCountableTopology H] {b : B → H} (hb : Orthonormal ℝ b) :
    Countable B := by
  have hdist : Pairwise fun i j : B ↦ 1 ≤ dist (b i) (b j) := fun i j hij ↦ by
    by_contra hlt
    have hsq : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hb.1 i, hb.1 j, hb.2 hij]; norm_num
    linarith [pow_lt_pow_left₀ (not_le.mp hlt) dist_nonneg two_ne_zero]
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hDc.to_subtype
  let φ : B → D := fun i ↦ ⟨_, (hDd.inter_open_nonempty (Metric.ball (b i) (1 / 2))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))).some_mem.2⟩
  exact Function.Injective.countable fun i j hij ↦ by
    by_contra hne
    have hball : ∀ k, dist (φ k : H) (b k) < 1 / 2 := fun k ↦ Metric.mem_ball.mp
      (hDd.inter_open_nonempty (Metric.ball (b k) (1 / 2)) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr (by norm_num))).some_mem.1
    have hi := dist_comm (φ i : H) (b i) ▸ hball i
    rw [congrArg Subtype.val hij] at hi; linarith [dist_triangle (b i) (φ j : H) (b j), hball j,
      hdist hne]

omit [CompleteSpace H₁] [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] in
private lemma norm_sq_sub_finiteRankOrthoProj_eigvec {T : H₁ →L[ℝ] H₁}
    (d : T.PositiveSpectralDecomposition) (K : ℕ) (x : H₁) :
    ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K)) x‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ j ∈ Finset.range K, ⟪d.eigvec j, x⟫_ℝ ^ 2 := by
  classical
  let J := (Finset.range K).filter (fun j : ℕ ↦ (j : ℕ∞) < d.rankPos)
  have hpyth := ContinuousLinearMap.norm_sq_finiteRankOrthoProj_add_norm_sq_sub
    (J := J) d.eigvec_ortho (fun j hj ↦ d.eigvec_norm j (Finset.mem_filter.mp hj).2) x
  have hfilt : ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K) =
      ContinuousLinearMap.finiteRankOrthoProj d.eigvec J := by
    rw [ContinuousLinearMap.finiteRankOrthoProj_def, ContinuousLinearMap.finiteRankOrthoProj_def]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn ↦ ?_
    rw [d.eigvec_zero_of_ge j fun hlt ↦ hjn (Finset.mem_filter.mpr ⟨hj, hlt⟩)]; ext; simp
  have hproj_sq : ‖ContinuousLinearMap.finiteRankOrthoProj d.eigvec J x‖ ^ 2 =
      ∑ j ∈ Finset.range K, ⟪d.eigvec j, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.finiteRankOrthoProj_apply, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [inner_sum, Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [inner_smul_right, d.eigvec_ortho hkj.symm, mul_zero]) (fun h ↦ absurd hj h),
        inner_smul_right, real_inner_self_eq_norm_sq,
        d.eigvec_norm j (Finset.mem_filter.mp hj).2, one_pow, mul_one, ← sq]]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn ↦ ?_
    rw [d.eigvec_zero_of_ge j fun hlt ↦ hjn (Finset.mem_filter.mpr ⟨hj, hlt⟩),
      inner_zero_left, zero_pow two_ne_zero]
  rw [hfilt]; linarith

omit [SecondCountableTopology H₂] in
private lemma exists_spectral_tail_with_gap (hs : HilbertSetting P μ M) (hpop0 : popCovX hs ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℕ) (d : (popCovX hs).PositiveSpectralDecomposition),
      1 ≤ K ∧ 0 < d.eigval (K - 1) ∧ d.eigval K < d.eigval (K - 1) ∧
      ∫ ω, ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K))
        (M.Xstar ω)‖ ^ 2 ∂P < η := by
  classical
  obtain ⟨d⟩ := ContinuousLinearMap.exists_positiveSpectralDecomposition
    (isCompactOperator_popCovX hs) (isPositive_popCovX hs)
  let Ipos := {i : ℕ // (i : ℕ∞) < d.rankPos}
  let s : Set H₁ := Set.range fun i : Ipos ↦ d.eigvec i.1
  have hs_ortho : Orthonormal ℝ ((↑) : s → H₁) :=
    ⟨fun ⟨_, i, rfl⟩ ↦ d.eigvec_norm i.1 i.2, fun ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne ↦
      d.eigvec_ortho fun hij ↦ hne (Subtype.ext (congrArg (fun k ↦ d.eigvec k.1)
        (Subtype.ext hij)))⟩
  obtain ⟨B, b, hBs, hb_coe⟩ := hs_ortho.exists_hilbertBasis_extension
  have : Countable B := countable_of_orthonormal b.orthonormal
  have hX2_int := integrable_norm_sq_of_memLp_four hs.memLp_Xstar_four
  have hae_orth : ∀ᵐ ω ∂P, ∀ β : B, (β : H₁) ∉ s → ⟪b β, M.Xstar ω⟫_ℝ = 0 := by
    rw [ae_all_iff]; intro β; by_cases hβs : (β : H₁) ∈ s
    · exact Eventually.of_forall fun _ h ↦ absurd hβs h
    · have hC0 : ⟪popCovX hs (b β), b β⟫_ℝ = 0 := by
        rw [← (d.hasSum_inner_self (b β)).tsum_eq]; convert tsum_zero with k
        by_cases hk : (k : ℕ∞) < d.rankPos
        · have h0 := b.orthonormal.2 (show (⟨d.eigvec k, hBs ⟨⟨k, hk⟩, rfl⟩⟩ : B) ≠ β from
            fun h ↦ hβs (h ▸ ⟨⟨k, hk⟩, rfl⟩))
          rw [hb_coe] at h0 ⊢; dsimp only at h0 ⊢; rw [h0]; ring
        · rw [d.eigval_eq_zero_of_ge hk, zero_mul]
      have hint0 : ∫ ω, ⟪b β, M.Xstar ω⟫_ℝ ^ 2 ∂P = 0 := by
        have h := popCovX_apply_inner hs (b β) (b β); rw [hC0] at h
        exact (integral_congr_ae (Eventually.of_forall fun ω ↦ by
          rw [real_inner_comm (b β), sq])).trans h.symm
      have hint_meas : Integrable (fun ω ↦ ⟪b β, M.Xstar ω⟫_ℝ ^ 2) P :=
        hX2_int.mono' ((continuous_inner.measurable.comp
          (measurable_const.prodMk M.measurable_Xstar)).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs ⟪b β, M.Xstar ω⟫_ℝ]
            have h := abs_real_inner_le_norm (b β) (M.Xstar ω); rw [b.orthonormal.1 β, one_mul] at h
            exact pow_le_pow_left₀ (abs_nonneg _) h 2)
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint_meas).mp hint0] with ω hω _ using sq_eq_zero_iff.mp hω
  have hsum_norm : ∀ᵐ ω ∂P, ∑' k : ℕ, ⟪d.eigvec k, M.Xstar ω⟫_ℝ ^ 2 = ‖M.Xstar ω‖ ^ 2 := by
    filter_upwards [hae_orth] with ω hω
    have hparse : ∑' i : B, ⟪b i, M.Xstar ω⟫_ℝ ^ 2 = ‖M.Xstar ω‖ ^ 2 := by
      simpa only [real_inner_comm (M.Xstar ω), ← sq, real_inner_self_eq_norm_sq] using
        b.tsum_inner_mul_inner (M.Xstar ω) (M.Xstar ω)
    let emb : Ipos → B := fun i ↦ ⟨d.eigvec i.1, hBs ⟨i, rfl⟩⟩
    have hemb_inj : Function.Injective emb := fun i j hij ↦ by
      by_contra hne
      have h0 : ⟪d.eigvec i.1, d.eigvec j.1⟫_ℝ = 0 := d.eigvec_ortho (fun h ↦ hne (Subtype.ext h))
      have heq : d.eigvec i.1 = d.eigvec j.1 := congrArg Subtype.val hij
      rw [heq, real_inner_self_eq_norm_sq, d.eigvec_norm j.1 j.2] at h0; norm_num at h0
    have hsupp : Function.support (fun β : B ↦ ⟪b β, M.Xstar ω⟫_ℝ ^ 2) ⊆ Set.range emb :=
      fun β hβ ↦ by by_contra hnot; exact hβ (by simp [hω β fun ⟨i, hi⟩ ↦ hnot ⟨i, Subtype.ext hi⟩])
    have hsum_eq : ∑' i : Ipos, ⟪d.eigvec i.1, M.Xstar ω⟫_ℝ ^ 2 =
        ∑' β : B, ⟪b β, M.Xstar ω⟫_ℝ ^ 2 := by
      rw [show (fun i : Ipos ↦ ⟪d.eigvec i.1, M.Xstar ω⟫_ℝ ^ 2) =
          fun i ↦ ⟪b (emb i), M.Xstar ω⟫_ℝ ^ 2 from funext fun i ↦ by rw [hb_coe],
        ← tsum_subtype_eq_of_support_subset hsupp,
        ← (Equiv.ofInjective emb hemb_inj).tsum_eq
          (fun β : Set.range emb ↦ ⟪b β.1, M.Xstar ω⟫_ℝ ^ 2)]; rfl
    have hsupp_nat : Function.support (fun k : ℕ ↦ ⟪d.eigvec k, M.Xstar ω⟫_ℝ ^ 2) ⊆
        {k : ℕ | (k : ℕ∞) < d.rankPos} := fun k hk ↦ by
      by_contra hge; exact hk (by simp [d.eigvec_zero_of_ge k hge])
    rw [← tsum_subtype_eq_of_support_subset hsupp_nat]; exact hsum_eq.trans hparse
  have hbound_K : ∀ K : ℕ, ∀ ω : Ω,
      ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K))
        (M.Xstar ω)‖ ^ 2 ≤ ‖M.Xstar ω‖ ^ 2 := fun K ω ↦ by
    rw [norm_sq_sub_finiteRankOrthoProj_eigvec]
    linarith [Finset.sum_nonneg
      fun j (_ : j ∈ Finset.range K) ↦ sq_nonneg ⟪d.eigvec j, M.Xstar ω⟫_ℝ]
  have hdom : Tendsto (fun K ↦ ∫ ω, ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec
      (Finset.range K)) (M.Xstar ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖M.Xstar ω‖ ^ 2) (fun K ↦
      (((ContinuousLinearMap.continuous _).measurable.comp M.measurable_Xstar).norm.pow_const
        2).aestronglyMeasurable) hX2_int (fun K ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbound_K K ω) ?_
    filter_upwards [hsum_norm] with ω hω
    simp_rw [norm_sq_sub_finiteRankOrthoProj_eigvec, ← hω]
    have hlim := (tendsto_const_nhds (x := ∑' k : ℕ, ⟪d.eigvec k, M.Xstar ω⟫_ℝ ^ 2)).sub
      (d.summable_inner_sq (M.Xstar ω)).tendsto_sum_tsum_nat
    rwa [sub_self] at hlim
  obtain ⟨K₀, hK₀⟩ := (hdom.eventually (gt_mem_nhds hη)).exists
  by_cases hK0_pos : 0 < d.eigval K₀
  · have hex : ∃ n : ℕ, K₀ < n ∧ d.eigval n < d.eigval K₀ := by
      obtain ⟨n, hn⟩ := (d.tendsto_eigval_zero.eventually (gt_mem_nhds hK0_pos)).exists
      by_cases hKn : K₀ < n
      · exact ⟨n, hKn, hn⟩
      · exact absurd (hn.trans_le (d.antitone_eigval (not_lt.mp hKn))) (lt_irrefl _)
    let K := Nat.find hex; have hK_spec := Nat.find_spec hex
    have hKm1 : d.eigval (K - 1) = d.eigval K₀ := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hK_spec.1) with hEq | hLt
      · rw [← hEq]
      · exact le_antisymm (d.antitone_eigval (Nat.le_sub_one_of_lt hK_spec.1)) (not_lt.mp fun h ↦
          Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one) ⟨hLt, h⟩)
    have hK0_int : Integrable (fun ω ↦ ‖(1 - ContinuousLinearMap.finiteRankOrthoProj d.eigvec
        (Finset.range K₀)) (M.Xstar ω)‖ ^ 2) P :=
      hX2_int.mono' (((ContinuousLinearMap.continuous _).measurable.comp
        M.measurable_Xstar).norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbound_K K₀ ω)
    refine ⟨K, d, by omega, hKm1 ▸ hK0_pos, hKm1 ▸ hK_spec.2, lt_of_le_of_lt
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hK0_int
        (Eventually.of_forall fun ω ↦ by
          dsimp only
          rw [norm_sq_sub_finiteRankOrthoProj_eigvec, norm_sq_sub_finiteRankOrthoProj_eigvec]
          linarith [Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun j ↦ ⟪d.eigvec j, M.Xstar ω⟫_ℝ ^ 2)
            (Finset.range_mono (le_of_lt hK_spec.1)) fun _ _ _ ↦ sq_nonneg _])) hK₀⟩
  · obtain ⟨K₁, _, hK1p, _⟩ := d.exists_spectralGap hpop0
    have hK0_rank : ¬ (K₀ : ℕ∞) < d.rankPos := fun h ↦ hK0_pos ((d.eigval_pos_iff K₀).mpr h)
    let r := d.rankPos.toNat
    have hr_eq : (r : ℕ∞) = d.rankPos :=
      ENat.natCast_toNat fun h ↦ hK0_rank (h ▸ WithTop.coe_lt_top K₀)
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hlt0 := (d.eigval_pos_iff 0).mp (hK1p.trans_le (d.antitone_eigval (Nat.zero_le _)))
      rw [← hr_eq, show (r : ℕ∞) = 0 from by simp [show r = 0 by omega]] at hlt0
      exact lt_irrefl 0 hlt0
    have hr_le : r ≤ K₀ := by
      by_contra hlt; exact hK0_rank (hr_eq ▸ Nat.cast_lt.mpr (not_le.mp hlt))
    have hproj_eq : ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range r) =
        ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K₀) := by
      rw [ContinuousLinearMap.finiteRankOrthoProj_def, ContinuousLinearMap.finiteRankOrthoProj_def]
      refine Finset.sum_subset (Finset.range_mono hr_le) fun j _ hjr ↦ ?_
      rw [d.eigvec_zero_of_ge j (hr_eq ▸ not_lt.mpr (Nat.cast_le.mpr
        (not_lt.mp (Finset.mem_range.not.mp hjr))))]; ext; simp
    refine ⟨r, d, hr_pos, (d.eigval_pos_iff (r - 1)).mpr (hr_eq ▸ Nat.cast_lt.mpr (by omega)), ?_,
      hproj_eq ▸ hK₀⟩
    rw [d.eigval_eq_zero_of_ge (by rw [← hr_eq]; exact lt_irrefl _)]
    exact (d.eigval_pos_iff (r - 1)).mpr (hr_eq ▸ Nat.cast_lt.mpr (by omega))

private lemma measureReal_le_integral_sq_div {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {f : α → ℝ} (hf : Integrable (fun ω ↦ f ω ^ 2) Q)
    {a : ℝ} (ha : 0 < a) : Q.real {ω | a ≤ f ω} ≤ (∫ ω, f ω ^ 2 ∂Q) / a ^ 2 :=
  (measureReal_mono fun _ hω ↦ pow_le_pow_left₀ ha.le hω 2).trans ((le_div_iff₀' (sq_pos_of_pos
    ha)).mpr (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hf _))

private lemma prob_hatRho_err_le (hs : HilbertSetting P μ M) {m : ℕ → ℝ}
    (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / Real.sqrt n) atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z : Ω → H₁, Measurable Z → IdentDistrib Z M.Xstar P P →
      P.real {ω | ε ≤ ‖hatRho M.X M.Y m n ω (Z ω) - M.ρ (Z ω)‖} < δ := by
  have hX2_int := integrable_norm_sq_of_memLp_four hs.memLp_Xstar_four
  have hid_pre : ∀ {Z : Ω → H₁}, Measurable Z → IdentDistrib Z M.Xstar P P →
      ∀ {s : Set H₁}, MeasurableSet s → P (Z ⁻¹' s) = P (M.Xstar ⁻¹' s) :=
    fun {_} hZ hZd {_} hs_m ↦ by rw [← Measure.map_apply hZ hs_m, hZd.map_eq,
      Measure.map_apply M.measurable_Xstar hs_m]
  by_cases hpop0 : popCovX hs = 0
  · obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H₁
    have hae_D : ∀ᵐ ω ∂P, ∀ x ∈ D, ⟪x, M.Xstar ω⟫_ℝ = 0 := (ae_ball_iff hDc).mpr fun x _ ↦ by
      have hint0 : ∫ ω, ⟪x, M.Xstar ω⟫_ℝ ^ 2 ∂P = 0 := by
        have h := popCovX_apply_inner hs x x; rw [hpop0, zero_apply, inner_zero_left] at h
        exact (integral_congr_ae (Eventually.of_forall fun ω ↦ by
          rw [real_inner_comm x, sq])).trans h.symm
      have hint_meas : Integrable (fun ω ↦ ⟪x, M.Xstar ω⟫_ℝ ^ 2) P :=
        (hX2_int.const_mul (‖x‖ ^ 2)).mono' ((continuous_inner.measurable.comp
          (measurable_const.prodMk M.measurable_Xstar)).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs ⟪x, M.Xstar ω⟫_ℝ]
            exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x (M.Xstar ω))
              2).trans_eq (mul_pow _ _ _))
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint_meas).mp hint0] with ω hω using sq_eq_zero_iff.mp hω
    have hXae : M.Xstar =ᵐ[P] 0 := by
      filter_upwards [hae_D] with ω hω
      have hclosed : IsClosed {x : H₁ | ⟪x, M.Xstar ω⟫_ℝ = 0} :=
        isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
      have huniv := hDd.closure_eq ▸ hclosed.closure_subset_iff.mpr hω
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        simpa [real_inner_self_eq_norm_sq] using huniv (Set.mem_univ (M.Xstar ω))))
    refine ⟨0, fun n _ Z hZ hZd ↦ ?_⟩
    have hm0 : P {ω | Z ω ≠ 0} = 0 :=
      (hid_pre hZ hZd (MeasurableSet.singleton 0).compl).trans (ae_iff.mp hXae)
    have hsub : {ω | ε ≤ ‖hatRho M.X M.Y m n ω (Z ω) - M.ρ (Z ω)‖} ⊆ {ω | Z ω ≠ 0} := fun ω hω h0 ↦
      by simp only [Set.mem_ofPred_eq, h0, map_zero, hs.hρ, sub_self, norm_zero] at hω; linarith
    have hreal0 : P.real {ω | ε ≤ ‖hatRho M.X M.Y m n ω (Z ω) - M.ρ (Z ω)‖} = 0 :=
      le_antisymm ((measureReal_mono hsub).trans_eq (by simp [measureReal_def, hm0]))
        measureReal_nonneg; linarith
  · let c : ℝ := max 1 ‖hs.ρOp‖
    have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hc_op : ‖hs.ρOp‖ ≤ c := le_max_right _ _
    obtain ⟨R, hR0, hR_tail⟩ : ∃ R : ℝ, 0 < R ∧ (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) / R ^ 2 < δ / 5 := by
      let M2 := ∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P; have hM2 : 0 ≤ M2 := integral_nonneg fun _ ↦ sq_nonneg _
      refine ⟨Real.sqrt (10 * (M2 + 1) / δ), Real.sqrt_pos.mpr (by positivity), ?_⟩
      rw [Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
      exact (show M2 < 2 * (M2 + 1) by linarith).trans_eq (by field_simp; ring)
    let η : ℝ := δ * ε ^ 2 / (50 * c ^ 2)
    obtain ⟨K, d, hK1, hlam_pos, hgap_lt, htail_lt⟩ := exists_spectral_tail_with_gap hs hpop0
      (by positivity : 0 < η)
    let lamK := d.eigval (K - 1); let gap := d.eigval (K - 1) - d.eigval K
    have hgap : 0 < gap := sub_pos.mpr hgap_lt
    let PiK := ContinuousLinearMap.finiteRankOrthoProj d.eigvec (Finset.range K)
    let δ_gap := min (lamK / 2) (gap / 2)
    have hδ_gap : 0 < δ_gap := lt_min (half_pos hlam_pos) (half_pos hgap)
    obtain ⟨C_X, hC_X⟩ := integral_sq_hilbertSchmidtNorm_hatCovXHS_sub_popCovXHS_le hs
    let α1 := c * (2 * Real.sqrt K / gap) * R
    let M_ε := (∫ ω, ‖M.εstar ω‖ ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P)
    have hcov_tend : Tendsto (fun n : ℕ ↦ C_X / ((n : ℝ) * δ_gap ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hδ_gap))
    have hdk_tend : Tendsto (fun n : ℕ ↦ 9 * α1 ^ 2 * C_X / ((n : ℝ) * ε ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hε))
    have hnoise_tend : Tendsto (fun n : ℕ ↦
        9 * R ^ 2 * (m n / Real.sqrt n) ^ 2 * M_ε / ε ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul (hm_rate.pow 2)).mul_const M_ε).div_const (ε ^ 2)
    have hminv_ev : ∀ᶠ n : ℕ in atTop, (m n)⁻¹ ≤ lamK / 2 :=
      (hm_inf.eventually_ge_atTop (2 / lamK)).mono fun n hn ↦ by
        refine (inv_le_iff_one_le_mul₀ ((by positivity : 0 < 2 / lamK).trans_le hn)).mpr ?_
        have h1 := mul_le_mul_of_nonneg_right hn (half_pos hlam_pos).le
        have h2 : (2 / lamK) * (lamK / 2) = 1 := by
          rw [div_mul_div_comm, mul_comm lamK 2, div_self (mul_ne_zero two_ne_zero hlam_pos.ne')]
        linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and ((hm_inf.eventually_gt_atTop
      0).and (hminv_ev.and ((hcov_tend.eventually (gt_mem_nhds (by positivity : 0 < δ / 5))).and
        ((hdk_tend.eventually (gt_mem_nhds (by positivity : 0 < δ / 5))).and
          (hnoise_tend.eventually (gt_mem_nhds (by positivity : 0 < δ / 5))))))))
    refine ⟨N, fun n hn Z hZ hZd ↦ ?_⟩
    obtain ⟨hn1, hmpos, hminv, hp1, hp2, hp3⟩ := hN n hn
    let E1 : Set Ω := {ω | δ_gap ≤ ‖hatCovXHS M.X n ω - popCovXHS hs‖}
    let E2 : Set Ω := {ω | R ≤ ‖Z ω‖}
    let E3 : Set Ω := {ω | ε / 3 ≤ c * ‖(1 - PiK) (Z ω)‖}
    let E4 : Set Ω := {ω | ε / 3 ≤ α1 * ‖hatCovXHS M.X n ω - popCovXHS hs‖}
    let E5 : Set Ω := {ω | ε / 3 ≤ m n * R * (hatCovEpsX M.ε M.X n ω).hilbertSchmidtNorm}
    have hdiv_iff : ∀ a b : ℝ, 0 < a → (ε / 3 ≤ a * b ↔ ε / (3 * a) ≤ b) := fun a b ha ↦ by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3), div_le_iff₀ (by positivity : (0 : ℝ) < 3 * a)]
      constructor <;> intro h <;> linarith
    have hsub_ev : {ω | ε ≤ ‖hatRho M.X M.Y m n ω (Z ω) - M.ρ (Z ω)‖} ⊆
        E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
      intro ω hω; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
      have h1lt : ‖hatCovXHS M.X n ω - popCovXHS hs‖ < δ_gap := not_le.mp h1
      have h2lt : ‖Z ω‖ < R := not_le.mp h2
      have h3lt : c * ‖(1 - PiK) (Z ω)‖ < ε / 3 := not_le.mp h3
      have h4lt : α1 * ‖hatCovXHS M.X n ω - popCovXHS hs‖ < ε / 3 := not_le.mp h4
      have h5lt : m n * R * (hatCovEpsX M.ε M.X n ω).hilbertSchmidtNorm < ε / 3 := not_le.mp h5
      have hcov_op : ‖hatCovX M.X n ω - popCovX hs‖ ≤ ‖hatCovXHS M.X n ω - popCovXHS hs‖ := by
        simpa [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
          toContinuousLinearMap_hatCovXHS, popCovX] using
          norm_toContinuousLinearMap_le_hsCarrier (hatCovXHS M.X n ω - popCovXHS hs)
      have hK_le_Tn : K ≤ truncationParam M.X m n ω := by
        refine le_truncationParam_of_le_posEigval M.X m n ω hK1 hmpos ?_
        rw [← hatSpecDecomp_eigval_eq_posEigval]
        linarith [abs_sub_lt_iff.mp ((ContinuousLinearMap.abs_eigval_sub_le_norm
          (hatSpecDecomp M.X n ω) d (K - 1)).trans_lt ((hcov_op.trans_lt h1lt).trans_le
            (min_le_left _ _)))]
      have hgap_hat : gap / 2 < d.eigval (K - 1) - (hatSpecDecomp M.X n ω).eigval K := by
        linarith [abs_sub_lt_iff.mp ((ContinuousLinearMap.abs_eigval_sub_le_norm
          (hatSpecDecomp M.X n ω) d K).trans_lt ((hcov_op.trans_lt h1lt).trans_le
            (min_le_right _ _)))]
      have hproj_norm : ‖(1 - hatProj M.X n K ω) ∘L PiK‖ ≤
          (2 * Real.sqrt K / gap) * ‖hatCovXHS M.X n ω - popCovXHS hs‖ := by
        have hdk := ContinuousLinearMap.positive_eigenproj_davisKahan_le (hatSpecDecomp M.X n ω) d
          (J := Finset.range K) subset_rfl (sub_pos.mp (lt_trans (half_pos hgap) hgap_hat))
        have hdiv : Real.sqrt K * ‖popCovX hs - hatCovX M.X n ω‖ /
            (d.eigval (K - 1) - (hatSpecDecomp M.X n ω).eigval K) ≤
            (2 * Real.sqrt K / gap) * ‖hatCovXHS M.X n ω - popCovXHS hs‖ := by
          rw [norm_sub_rev]
          exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcov_op
            (Real.sqrt_nonneg _)) (half_pos hgap) hgap_hat.le).trans_eq (by ring)
        simpa [hatProj_def, PiK] using hdk.trans hdiv
      have ht1 : ‖hs.ρOp ((1 - hatProj M.X n (truncationParam M.X m n ω) ω) (Z ω))‖ ≤
          α1 * ‖hatCovXHS M.X n ω - popCovXHS hs‖ + c * ‖(1 - PiK) (Z ω)‖ := by
        have hnorm_p : ‖(1 - hatProj M.X n (truncationParam M.X m n ω) ω) (Z ω)‖ ≤
            (2 * Real.sqrt K / gap) * ‖hatCovXHS M.X n ω - popCovXHS hs‖ * R +
              ‖(1 - PiK) (Z ω)‖ := by
          have hlin : (1 - hatProj M.X n K ω) (Z ω) = ((1 - hatProj M.X n K ω) ∘L PiK) (Z ω) +
              (1 - hatProj M.X n K ω) ((1 - PiK) (Z ω)) := by
            conv_lhs => rw [show Z ω = PiK (Z ω) + (1 - PiK) (Z ω) by simp [sub_apply], map_add]
            rw [← ContinuousLinearMap.comp_apply]
          exact (norm_one_sub_hatProj_le_of_le M.X n ω hK_le_Tn (Z ω)).trans (by
            rw [hlin]; exact (norm_add_le _ _).trans (add_le_add
              ((((1 - hatProj M.X n K ω) ∘L PiK).le_opNorm (Z ω)).trans
                (mul_le_mul hproj_norm h2lt.le (norm_nonneg _) (by positivity)))
              (((1 - hatProj M.X n K ω).le_opNorm _).trans
                (mul_le_of_le_one_left (norm_nonneg _) (norm_sub_hatProj_le_one M.X n K ω)))))
        exact ((hs.ρOp.le_opNorm _).trans (mul_le_mul hc_op hnorm_p (norm_nonneg _) hc.le)).trans_eq
          (by dsimp [α1]; ring)
      have ht2 : ‖hatCovEpsX M.ε M.X n ω (hatCovXInvTrunc M.X m n ω (Z ω))‖ ≤
          m n * R * (hatCovEpsX M.ε M.X n ω).hilbertSchmidtNorm := by
        let b₀ := (exists_hilbertBasis ℝ H₁).choose_spec.choose
        have hE_norm := ContinuousLinearMap.norm_le_hilbertSchmidtNorm (hatCovEpsX M.ε M.X n ω) b₀
          ((isHilbertSchmidt_hatCovEpsX M.ε M.X n ω).hilbertSchmidtEnergy_ne_top b₀)
        have hinv_norm : ‖hatCovXInvTrunc M.X m n ω (Z ω)‖ ≤ m n * R :=
          ((hatCovXInvTrunc M.X m n ω).le_opNorm (Z ω)).trans
            (mul_le_mul (norm_hatCovXInvTrunc_le M.X m n ω hmpos) h2lt.le (norm_nonneg _) hmpos.le)
        exact (((hatCovEpsX M.ε M.X n ω).le_opNorm _).trans (mul_le_mul hE_norm hinv_norm
          (norm_nonneg _) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))).trans_eq (by ring)
      dsimp only [Set.mem_ofPred_eq] at hω
      rw [show hatRho M.X M.Y m n ω (Z ω) - M.ρ (Z ω) = -(hs.ρOp - hatRho M.X M.Y m n ω) (Z ω)
          by simp [hs.hρ, sub_apply], norm_neg, sub_hatRho_eq M hs.hρ m n ω, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hω
      have := (norm_sub_le _ _).trans (add_le_add ht1 ht2); linarith
    have hcov_int := integrable_sq_hatCovXHS_sub_popCovXHS hs n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hE1 : P.real E1 < δ / 5 := (measureReal_le_integral_sq_div hcov_int hδ_gap).trans_lt
      (((div_le_div_of_nonneg_right ((le_div_iff₀' hn_pos).mpr (hC_X n hn1))
        (by positivity)).trans_eq (div_div _ _ _)).trans_lt hp1)
    have hE2 : P.real E2 < δ / 5 := by
      have hid : P.real E2 = P.real {ω | R ≤ ‖M.Xstar ω‖} := congrArg ENNReal.toReal
        (hid_pre hZ hZd (measurable_norm measurableSet_Ici))
      rw [hid]; exact (measureReal_le_integral_sq_div hX2_int hR0).trans_lt hR_tail
    have hE3 : P.real E3 < δ / 5 := by
      have hid : P.real E3 = P.real {ω | ε / (3 * c) ≤ ‖(1 - PiK) (M.Xstar ω)‖} := by
        rw [show {ω | ε / (3 * c) ≤ ‖(1 - PiK) (M.Xstar ω)‖} =
          {ω | ε / 3 ≤ c * ‖(1 - PiK) (M.Xstar ω)‖} from Set.ext fun ω ↦ (hdiv_iff c _ hc).symm]
        exact congrArg ENNReal.toReal (hid_pre hZ hZd
          (((ContinuousLinearMap.continuous _).measurable.norm.const_mul c) measurableSet_Ici))
      have htail_int : Integrable (fun ω ↦ ‖(1 - PiK) (M.Xstar ω)‖ ^ 2) P :=
        hX2_int.mono' (((ContinuousLinearMap.continuous _).measurable.comp
          M.measurable_Xstar).norm.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
              norm_sq_sub_finiteRankOrthoProj_eigvec]
            linarith [Finset.sum_nonneg
              fun j (_ : j ∈ Finset.range K) ↦ sq_nonneg ⟪d.eigvec j, M.Xstar ω⟫_ℝ])
      rw [hid]; exact (measureReal_le_integral_sq_div htail_int (by positivity)).trans_lt
        ((div_lt_iff₀ (by positivity)).mpr (htail_lt.trans (by
          rw [show (δ / 5) * (ε / (3 * c)) ^ 2 = (50 / 45) * η by dsimp [η]; ring]
          linarith [show 0 < η from by positivity])))
    have hE4 : P.real E4 < δ / 5 := by
      by_cases hα0 : α1 = 0
      · rw [show E4 = ∅ from by ext ω; simp [E4, hα0]; linarith]; simp; linarith
      · rw [show E4 = {ω | ε / (3 * α1) ≤ ‖hatCovXHS M.X n ω - popCovXHS hs‖} from
          Set.ext fun ω ↦ hdiv_iff α1 _ (lt_of_le_of_ne (by positivity) (Ne.symm hα0))]
        exact (measureReal_le_integral_sq_div hcov_int (by positivity)).trans_lt
          (((div_le_div_of_nonneg_right ((le_div_iff₀' hn_pos).mpr (hC_X n hn1))
            (by positivity)).trans_eq (by field_simp; ring)).trans_lt hp2)
    have hE5 : P.real E5 < δ / 5 := by
      rw [show E5 = {ω | ε / (3 * (m n * R)) ≤ (hatCovEpsX M.ε M.X n ω).hilbertSchmidtNorm} from
        Set.ext fun ω ↦ hdiv_iff (m n * R) _ (by positivity)]
      have h1 := measureReal_le_integral_sq_div (integrable_sq_hilbertSchmidtNorm_hatCovEpsX hs n)
        (by positivity : 0 < ε / (3 * (m n * R)))
      rw [integral_sq_hilbertSchmidtNorm_hatCovEpsX_eq hs n, mul_assoc (n : ℝ)⁻¹] at h1
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (h1.trans_eq (by
        simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp; ring)).trans_lt hp3
    linarith [measureReal_mono (μ := P) hsub_ev,
      measureReal_union_le (μ := P) (E1 ∪ E2 ∪ E3 ∪ E4) E5,
      measureReal_union_le (μ := P) (E1 ∪ E2 ∪ E3) E4,
      measureReal_union_le (μ := P) (E1 ∪ E2) E3, measureReal_union_le (μ := P) E1 E2]

theorem outOfSampleConsistent_hatRho_hilbert (hs : HilbertSetting P μ M) {m : ℕ → ℝ}
    (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / Real.sqrt n) atTop (𝓝 0)) :
    OutOfSampleConsistent P M.ρ (fun n ω x ↦ hatRho M.X M.Y m n ω x) M.Xstar := by
  rw [outOfSampleConsistent_iff]; intro ε hε
  have hreal : Tendsto
      (fun n ↦ P.real {ω | ε ≤ ‖hatRho M.X M.Y m n ω (M.Xstar ω) - M.ρ (M.Xstar ω)‖})
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := prob_hatRho_err_le hs hm_inf hm_rate hε hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hN n hn M.Xstar M.measurable_Xstar (IdentDistrib.refl M.measurable_Xstar.aemeasurable)
  refine (ENNReal.tendsto_ofReal hreal).congr' (Eventually.of_forall fun n ↦ ?_) |> fun h ↦ by
    simpa only [ENNReal.ofReal_zero] using h
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

theorem inSampleConsistent_hatRho_hilbert (hs : HilbertSetting P μ M) {m : ℕ → ℝ}
    (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / Real.sqrt n) atTop (𝓝 0)) :
    InSampleConsistent P M.ρ (fun n ω x ↦ hatRho M.X M.Y m n ω x) M.X := by
  have hm : ∀ n k : ℕ, Measurable (fun ω ↦
      ‖hatRho M.X M.Y m n ω (M.X (k : ℤ) ω) - M.ρ (M.X (k : ℤ) ω)‖) := fun n k ↦
    ((measurable_hatRho_eval M m n (M.measurable_X k)).sub
      (M.measurable_ρ.comp (M.measurable_X k))).norm
  rw [inSampleConsistent_iff_avg hm]; intro ε hε; rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := prob_hatRho_err_le hs hm_inf hm_rate hε hδ
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hsum : ∑ k ∈ Finset.range n,
      P.real {ω | ε ≤ ‖hatRho M.X M.Y m n ω (M.X (k : ℤ) ω) - M.ρ (M.X (k : ℤ) ω)‖} <
      (n : ℝ) * δ := by
    simpa [nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn1⟩
      (fun k _ ↦ hN n (le_trans (le_max_right _ _) hn) (M.X (k : ℤ)) (M.measurable_X k)
        (M.stationary_X k))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))]
  exact (mul_lt_mul_of_pos_left hsum (inv_pos.mpr hn_pos)).trans_eq (by field_simp)

/-- **Proposition `p:main1` (`L433–437`, `L1055–1065`):**
when `H₂` is a separable Hilbert space, Assumption `a:hilbertsetting` holds, and `m_n = o(√n)`
with `m_n → ∞`, the single-truncated FPCA estimator `hatRho` satisfies Assumption `a:consist`
(both out-of-sample and in-sample prediction consistency). -/
theorem predictionConsistency_hatRho_hilbert (hs : HilbertSetting P μ M) {m : ℕ → ℝ}
    (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / Real.sqrt n) atTop (𝓝 0)) :
    PredictionConsistency P M.ρ (fun n ω x ↦ hatRho M.X M.Y m n ω x) M.X M.Xstar :=
  (predictionConsistency_iff ..).mpr ⟨outOfSampleConsistent_hatRho_hilbert hs hm_inf hm_rate,
    inSampleConsistent_hatRho_hilbert hs hm_inf hm_rate⟩

/-- **Proposition `p:main2` (`L439–445`, `L1077–1148`):**
when `H₂` is a separable Hilbert space, Assumption `a:hilbertsetting` holds, the regression
operator `hs.ρOp` is Hilbert–Schmidt, and `m_n = o(√n)` with `m_n → ∞`, the single-truncated
FPCA estimator `hatRho` satisfies Assumption `a:consist2` (`HilbertGaussConsistency`). -/
theorem hilbertGaussConsistency_hatRho (hs : HilbertSetting P μ M) (hρ_hs : hs.ρOp.IsHilbertSchmidt)
    {m : ℕ → ℝ} (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / Real.sqrt n) atTop (𝓝 0)) :
    HilbertGaussConsistency P M.ρ (fun n ω x ↦ hatRho M.X M.Y m n ω x) M.X := by
  rw [hilbertGaussConsistency_iff]
  let b₁ := (exists_hilbertBasis ℝ H₁).choose_spec.choose
  have hpt : ∀ n : ℕ, 0 < m n → ∀ ω : Ω,
      ‖empiricalPredErrNuclear M.ρ (fun m' ω' x ↦ hatRho M.X M.Y m m' ω' x) M.X n ω‖ ≤
        hs.ρOp.hilbertSchmidtNorm ^ 2 * (m n)⁻¹ +
          m n * (hatCovEpsX M.ε M.X n ω).hilbertSchmidtNorm ^ 2 := by
    intro n hmpos ω
    let E_n := empiricalPredErrNuclear M.ρ (fun m' ω' x ↦ hatRho M.X M.Y m m' ω' x) M.X n ω
    have hnorm_eq : ‖E_n‖ = E_n.toContinuousLinearMap.nuclearENorm.toReal := by
      rw [← (TauCeti.NuclearOperator.traceClassEquiv ℝ H₂ H₂).norm_map,
        TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass,
        TauCeti.NuclearOperator.toContinuousLinearMap_traceClassEquiv]
    let T := truncationParam M.X m n ω; let PiPerp := 1 - hatProj M.X n T ω
    let C := hatCovX M.X n ω; let Ci := hatCovXInvTrunc M.X m n ω
    let Ehat := hatCovEpsX M.ε M.X n ω; let A := hs.ρOp ∘L PiPerp; let B := Ehat ∘L Ci
    have hclm_eq : E_n.toContinuousLinearMap =
        (hs.ρOp ∘L (PiPerp ∘L C)) ∘L ContinuousLinearMap.adjoint (hs.ρOp ∘L PiPerp) +
          (Ehat ∘L Ci) ∘L ContinuousLinearMap.adjoint Ehat := by
      have h1 := toContinuousLinearMap_empiricalPredErrNuclear_clm hs.ρOp
        (fun m' ω' ↦ hatRho M.X M.Y m m' ω') M.X n ω
      rw [← hs.hρ] at h1; rw [(h1 : E_n.toContinuousLinearMap = _), ← neg_sub hs.ρOp]
      simp only [map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg,
        ← hatCovX_def, sub_hatRho_eq M hs.hρ m n ω]
      change (A - B) ∘L C ∘L ContinuousLinearMap.adjoint (A - B) = _
      have hBA : B ∘L C ∘L ContinuousLinearMap.adjoint A = 0 := by
        rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_one_sub_hatProj M.X n T ω).adjoint_eq]
        change (Ehat ∘L Ci) ∘L C ∘L (PiPerp ∘L ContinuousLinearMap.adjoint hs.ρOp) = 0
        rw [show (Ehat ∘L Ci) ∘L C ∘L (PiPerp ∘L ContinuousLinearMap.adjoint hs.ρOp) =
            Ehat ∘L (((Ci ∘L C) ∘L PiPerp) ∘L ContinuousLinearMap.adjoint hs.ρOp) by
          simp only [ContinuousLinearMap.comp_assoc], hatCovXInvTrunc_comp_hatCovX,
          hatProj_comp_one_sub_hatProj, ContinuousLinearMap.zero_comp,
          ContinuousLinearMap.comp_zero]
      have hAB : A ∘L C ∘L ContinuousLinearMap.adjoint B = 0 := by
        rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_hatCovXInvTrunc M.X m n ω).adjoint_eq]
        change (hs.ρOp ∘L PiPerp) ∘L C ∘L (Ci ∘L ContinuousLinearMap.adjoint Ehat) = 0
        rw [show (hs.ρOp ∘L PiPerp) ∘L C ∘L (Ci ∘L ContinuousLinearMap.adjoint Ehat) =
            hs.ρOp ∘L ((PiPerp ∘L (C ∘L Ci)) ∘L ContinuousLinearMap.adjoint Ehat) by
          simp only [ContinuousLinearMap.comp_assoc], hatCovX_comp_hatCovXInvTrunc,
          one_sub_hatProj_comp_hatProj, ContinuousLinearMap.zero_comp,
          ContinuousLinearMap.comp_zero]
      have hBB : B ∘L C ∘L ContinuousLinearMap.adjoint B =
          (Ehat ∘L Ci) ∘L ContinuousLinearMap.adjoint Ehat := by
        rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_hatCovXInvTrunc M.X m n ω).adjoint_eq]
        change (Ehat ∘L Ci) ∘L C ∘L (Ci ∘L ContinuousLinearMap.adjoint Ehat) = _
        rw [show (Ehat ∘L Ci) ∘L C ∘L (Ci ∘L ContinuousLinearMap.adjoint Ehat) =
            Ehat ∘L (Ci ∘L C ∘L Ci) ∘L ContinuousLinearMap.adjoint Ehat by
          simp only [ContinuousLinearMap.comp_assoc],
          hatCovXInvTrunc_comp_hatCovX_comp_hatCovXInvTrunc]; rfl
      rw [map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, hBA, hAB, hBB]
      ext x; simp only [A, sub_apply, add_apply, zero_apply, ContinuousLinearMap.comp_apply]; abel
    have hhs_comp : ∀ {S : H₁ →L[ℝ] H₂} {K_op : H₁ →L[ℝ] H₁} {c_op : ℝ}, S.IsHilbertSchmidt →
        ‖K_op‖ ≤ c_op → (S ∘L K_op).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm * c_op :=
      fun {S K_op c_op} hS hK ↦ by
        have hSn := ContinuousLinearMap.hilbertSchmidtNorm_nonneg S
        have hle := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le (1 : H₂ →L[ℝ] H₂) S K_op b₁
          (hS.hilbertSchmidtEnergy_ne_top b₁)
        rw [show (1 : H₂ →L[ℝ] H₂) ∘L S ∘L K_op = S ∘L K_op from by ext x; simp] at hle
        exact hle.trans ((mul_le_mul (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le hSn)
          hK (norm_nonneg _) (by positivity)).trans_eq (by rw [one_mul]))
    have hn1 := hhs_comp hρ_hs (one_sub_hatProj_comp_hatCovX_norm_le M.X m n ω hmpos)
    have hn2 : (ContinuousLinearMap.adjoint (hs.ρOp ∘L PiPerp)).hilbertSchmidtNorm ≤
        hs.ρOp.hilbertSchmidtNorm := by
      rw [ContinuousLinearMap.hilbertSchmidtNorm_adjoint]; simpa only [mul_one] using
        hhs_comp hρ_hs (norm_sub_hatProj_le_one M.X n T ω)
    have hn3 := hhs_comp (isHilbertSchmidt_hatCovEpsX M.ε M.X n ω)
      (norm_hatCovXInvTrunc_le M.X m n ω hmpos)
    have hEhs_nn := ContinuousLinearMap.hilbertSchmidtNorm_nonneg Ehat
    have hadd_le : E_n.toContinuousLinearMap.nuclearENorm ≤
        ENNReal.ofReal (hs.ρOp.hilbertSchmidtNorm ^ 2 * (m n)⁻¹) +
          ENNReal.ofReal (m n * Ehat.hilbertSchmidtNorm ^ 2) := by
      rw [hclm_eq]; refine (ContinuousLinearMap.nuclearENorm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((hρ_hs.comp_right _).nuclearENorm_comp_le_ofReal (hρ_hs.comp_right _).adjoint).trans
          (ENNReal.ofReal_le_ofReal ((mul_le_mul hn1 hn2
            (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
            (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
              (inv_nonneg.mpr hmpos.le))).trans_eq (by ring)))
      · refine (((isHilbertSchmidt_hatCovEpsX M.ε M.X n ω).comp_right _).nuclearENorm_comp_le_ofReal
            (isHilbertSchmidt_hatCovEpsX M.ε M.X n ω).adjoint).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [ContinuousLinearMap.hilbertSchmidtNorm_adjoint]
        exact (mul_le_mul_of_nonneg_right hn3 hEhs_nn).trans_eq (by ring)
    rw [hnorm_eq]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) hadd_le).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  let M_ε := (∫ ω, ‖M.εstar ω‖ ^ 2 ∂P) * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P)
  let upper : ℕ → ℝ := fun n ↦ hs.ρOp.hilbertSchmidtNorm ^ 2 * (m n)⁻¹ + (m n / n) * M_ε
  have hdom : ∀ n, Integrable (fun ω ↦ hs.ρOp.hilbertSchmidtNorm ^ 2 * (m n)⁻¹ +
      m n * (hatCovEpsX M.ε M.X n ω).hilbertSchmidtNorm ^ 2) P := fun n ↦
    (integrable_const _).add ((integrable_sq_hilbertSchmidtNorm_hatCovEpsX hs n).const_mul _)
  refine ⟨(hm_inf.eventually_gt_atTop 0).mono fun n hmpos ↦ (hdom n).mono'
    (measurable_norm_empiricalPredErrNuclear_hatRho M m n).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt n hmpos ω),
    ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦ hs.ρOp.hilbertSchmidtNorm ^ 2 * (m n)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hm_inf)
  have h2 : Tendsto (fun n ↦ (m n / n) * M_ε) atTop (𝓝 0) := by
    have hdiv := by simpa using hm_rate.mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    simpa using (hdiv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      symm; rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv,
        ← Real.sqrt_mul hn0.le, Real.sqrt_mul_self hn0.le])).mul_const M_ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [upper] using h1.add h2)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hm_inf.eventually_gt_atTop 0] with n hmpos
  have hmle := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (hdom n)
    (Eventually.of_forall (hpt n hmpos))
  rw [integral_add (integrable_const _)
      ((integrable_sq_hilbertSchmidtNorm_hatCovEpsX hs n).const_mul _),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_sq_hilbertSchmidtNorm_hatCovEpsX_eq hs n] at hmle
  exact hmle.trans_eq (by dsimp only [upper, M_ε]; ring)

end MainProposition1
end
end Papers.arxiv_2105_01412

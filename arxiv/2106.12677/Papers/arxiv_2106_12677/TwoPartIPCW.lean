module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2106_12677.CensoringMAR

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Pooled Logistic Censoring, IPCW Regression Moments, and Two-Part Zero-Inflated Models

Formalization under standard Lean axioms of Web-Appendix D pooled logistic censoring estimation,
IPCW complete-data regression moment equations, and the §7.2–§7.3 two-part zero-inflated regression
factorization for treated duration `Tr(m, k)` of Judith J. Lok, *Optimal estimation of coarse
structural nested mean models with application to initiating ART in HIV infected patients*
(`arXiv:2106.12677`).

## Main declarations

* §1 (`PooledCensoringAndMoments`): `logisticCensorSurv`, `pooledLogisticCensorScore`,
  `integral_pooledLogisticCensorScore_eq_zero`, `ipcw_condExp_sigmaL_moment_eq_zero`,
  `ipcw_outcomeCondExp_moment_eq_zero`.
* §2 (`TwoPartZeroInflated`, `TwoPartTreatedCount`): `twoPart_condExp_eq`,
  `treatedCount_ne_zero_iff_A`, `setOf_treatedCount_ne_zero_eq`, `treatedCount_twoPart_condExp_on`,
  `treatedCount_twoPart_condExp_overlineAZero_succ`, `treatedCount_twoPart_condExp_overlineAZero`,
  `treatedCount_twoPart_condExp_uncensored`, `ipcw_treatedCount_twoPart_moment_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

/-! ### 1. Pooled Logistic Censoring and IPCW Outcome-Regression Moments -/

section PooledCensoringAndMoments
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Web-Appendix D pooled logistic censoring survival probability
`c_p(\overline{l}_{p-1}, \overline{a}_{p-1}; α) = σ(⟨α, x_{C,p}⟩)`. -/
def logisticCensorSurv {qDim : ℕ}
    (xC : ∀ p : ℕ, (Fin p → Cov × Bool) → EuclideanSpace ℝ (Fin qDim))
    (α : EuclideanSpace ℝ (Fin qDim)) (p : ℕ) (hla : Fin p → Cov × Bool) : ℝ :=
  logisticProb ⟪α, xC p hla⟫_ℝ
omit [MeasurableSpace Cov] in
lemma logisticCensorSurv_def {qDim : ℕ}
    (xC : ∀ p : ℕ, (Fin p → Cov × Bool) → EuclideanSpace ℝ (Fin qDim))
    (α : EuclideanSpace ℝ (Fin qDim)) (p : ℕ) (hla : Fin p → Cov × Bool) :
    logisticCensorSurv xC α p hla = logisticProb ⟪α, xC p hla⟫_ℝ := rfl

/-- Pooled logistic censoring score over `p = 0, ..., K` (Web-Appendix D). -/
def pooledLogisticCensorScore {qDim : ℕ} (C : ℕ → Ω → Bool)
    (xC : ∀ p : ℕ, (Fin p → Cov × Bool) → EuclideanSpace ℝ (Fin qDim))
    (α : EuclideanSpace ℝ (Fin qDim)) (ω : Ω) : EuclideanSpace ℝ (Fin qDim) := by
  classical
  exact ∑ p ∈ Finset.range (K + 1), if ω ∈ uncensoredBefore C p then
    ((if C p ω = false then (1 : ℝ) else 0) -
      logisticCensorSurv xC α p (histLA sys p ω)) • xC p (histLA sys p ω) else 0

/-- Unbiasedness of the pooled logistic censoring score at a correctly specified `α_*`. -/
theorem integral_pooledLogisticCensorScore_eq_zero {qDim : ℕ} {P : Measure Ω}
    [IsFiniteMeasure P] (C : ℕ → Ω → Bool)
    (xC : ∀ p : ℕ, (Fin p → Cov × Bool) → EuclideanSpace ℝ (Fin qDim))
    {αStar : EuclideanSpace ℝ (Fin qDim)} (hC : ∀ j, Measurable (C j))
    (hcMod : IsCorrectCensoringModel sys C P (logisticCensorSurv xC αStar))
    (hx_meas : ∀ p ≤ K, Measurable (xC p)) (hx_bdd : ∀ p ≤ K, ∃ Cx : ℝ, ∀ u, ‖xC p u‖ ≤ Cx) :
    ∫ ω, pooledLogisticCensorScore sys C xC αStar ω ∂P = 0 := by
  let t := fun p ω ↦ ((if C p ω = false then (1 : ℝ) else 0) -
    logisticCensorSurv xC αStar p (histLA sys p ω)) • xC p (histLA sys p ω)
  have hlog_m : Measurable logisticProb :=
    (measurable_const.add (Real.continuous_exp.measurable.comp measurable_neg)).inv
  have hterm_int : ∀ p ∈ Finset.range (K + 1),
      Integrable ((uncensoredBefore C p).indicator (t p)) P := fun p hp ↦ by
    have hpK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); obtain ⟨Cx0, hCx0⟩ := hx_bdd p hpK
    rw [integrable_indicator_iff (measurableSet_uncensoredBefore hC p)]
    have hmeas : Measurable (t p) :=
      ((measurable_const.ite ((hC p) (measurableSet_singleton false)) measurable_const).sub
        (hlog_m.comp ((continuous_const.inner continuous_id).measurable.comp
          ((hx_meas p hpK).comp (measurable_histLA sys p))))).smul
        ((hx_meas p hpK).comp (measurable_histLA sys p))
    refine (integrable_const (2 * max Cx0 0)).mono' hmeas.aestronglyMeasurable.restrict
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hd : |(if C p ω = false then (1 : ℝ) else 0) -
        logisticCensorSurv xC αStar p (histLA sys p ω)| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (by split_ifs <;> norm_num) (by
        rw [logisticCensorSurv_def, abs_of_pos (logisticProb_pos _)]
        exact (logisticProb_lt_one _).le)).trans_eq one_add_one_eq_two)
    exact mul_le_mul hd ((hCx0 _).trans (le_max_left _ _)) (norm_nonneg _) zero_le_two
  have hsum : pooledLogisticCensorScore sys C xC αStar =
      fun ω ↦ ∑ p ∈ Finset.range (K + 1), (uncensoredBefore C p).indicator (t p) ω := by
    classical funext ω; rw [pooledLogisticCensorScore]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : ω ∈ uncensoredBefore C p <;> simp [t, h]
  rw [hsum, integral_finsetSum _ hterm_int]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hp_set := measurableSet_uncensoredBefore hC p
  rw [integral_indicator hp_set]; apply PiLp.ext fun j ↦ ?_
  change (EuclideanSpace.proj (𝕜 := ℝ) j) _ = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
    ((integrable_indicator_iff hp_set).mp (hterm_int p hp))]
  simp only [t, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨Cx0, hCx0⟩ := hx_bdd p hpK
  let indC : Ω → ℝ := fun ω ↦ if C p ω = false then (1 : ℝ) else 0
  let xj : Ω → ℝ := fun ω ↦ xC p (histLA sys p ω) j
  have hxj_m : Measurable[sigmaCompletePast sys p] xj :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hx_meas p hpK)).comp
      (measurable_histLA_sigmaCompletePast sys p)
  have hindC_int : Integrable indC (P.restrict (uncensoredBefore C p)) :=
    integrable_indC_false (hC p) _
  have hcongr : (fun ω ↦ (indC ω - logisticCensorSurv xC αStar p (histLA sys p ω)) * xj ω)
      =ᵐ[P.restrict (uncensoredBefore C p)] fun ω ↦ xj ω * (indC ω -
        (P.restrict (uncensoredBefore C p))[indC | sigmaCompletePast sys p] ω) := by
    filter_upwards [hcMod p (hpK.trans (Nat.le_succ K))] with ω hω
    rw [censorSurvCondExp_def, condExpOn_def] at hω; rw [hω]; ring
  rw [setIntegral_congr_ae hp_set ((ae_restrict_iff' hp_set).mp hcongr)]
  refine integral_mul_sub_condExp_eq_zero (sigmaCompletePast_le sys p) hxj_m.aestronglyMeasurable
    hindC_int ((hindC_int.sub integrable_condExp).bdd_mul (c := max Cx0 0)
      (hxj_m.mono (sigmaCompletePast_le sys p) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_))
  dsimp only [xj]; rw [Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (xC p (histLA sys p ω)) j).trans ((hCx0 _).trans (le_max_left _ _))

/-- General IPCW `sigmaL m`-regression moment identity (§7.2–§7.3): for any `sigmaCompleteData`-
measurable event `E ⊆ sys.overlineAZero m` and `sigmaCompleteData`-measurable integrable `Z`,
`ipcwWeight * (Z - condExpOn E (sigmaL m) P Z)` is orthogonal to bounded `g(\overline{L}_m)`. -/
theorem ipcw_condExp_sigmaL_moment_eq_zero [StandardBorelSpace Ω] {C : ℕ → Ω → Bool}
    {P : Measure Ω} [IsFiniteMeasure P] {cMod : ∀ p : ℕ, (Fin p → Cov × Bool) → ℝ} {c₀ : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hC : ∀ j, Measurable (C j))
    (hMAR : IsCensoringMAR sys C P) (hcMod : IsCorrectCensoringModel sys C P cMod)
    (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p)) (hc_pos : ∀ p ≤ K + 1,
      ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)), c₀ ≤ cMod p (histLA sys p ω))
    {m k : ℕ} (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1)
    {E : Set Ω} (hE_sub : E ⊆ sys.overlineAZero m) (hE_m : MeasurableSet[sigmaCompleteData sys] E)
    {Z : Ω → ℝ} (hZ_m : Measurable[sigmaCompleteData sys] Z) (hZ_int : Integrable Z P)
    {g : (Fin (m + 1) → Cov) → ℝ} (hg_m : Measurable g) (hg_bdd : ∃ Cg : ℝ, ∀ x, |g x| ≤ Cg) :
    ∫ ω in E ∩ uncensoredBefore C (k + 1),
      ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω)) m k ω *
        (Z ω - condExpOn E (sys.sigmaL m) P Z ω) * g (sys.histL m ω) ∂P = 0 := by
  obtain ⟨Cg0, hCg0⟩ := hg_bdd; have hE_Ω : MeasurableSet E := sigmaCompleteData_le sys _ hE_m
  let w := ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω)) m k
  let F : Ω → ℝ := E.indicator fun ω ↦
    (Z ω - condExpOn E (sys.sigmaL m) P Z ω) * g (sys.histL m ω)
  have hF_m : Measurable[sigmaCompleteData sys] F :=
    ((hZ_m.sub ((measurable_condExpOn E (sys.sigmaL m) P Z).mono
      (sigmaL_le_sigmaCompleteData sys (hm.trans (Nat.le_succ K))) le_rfl)).mul
      (hg_m.comp (measurable_histL_sigmaCompleteData sys (hm.trans (Nat.le_succ K))))).indicator
      hE_m
  have hF_int : Integrable F P := by
    rw [integrable_indicator_iff hE_Ω]
    have hce_int : Integrable (condExpOn E (sys.sigmaL m) P Z) (P.restrict E) := by
      rw [condExpOn_def]; exact integrable_condExp
    refine ((hZ_int.integrableOn.sub hce_int).bdd_mul (c := max Cg0 0)
      ((hg_m.comp (sys.measurable_histL m)).aestronglyMeasurable.restrict)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hCg0 _).trans (le_max_left _ _))).congr
      (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hLHS : ∫ ω in E ∩ uncensoredBefore C (k + 1), w ω * (Z ω - condExpOn E (sys.sigmaL m) P
      Z ω) * g (sys.histL m ω) ∂P = ∫ ω in uncensoredBefore C (k + 1), w ω * F ω ∂P := by
    rw [← Measure.restrict_restrict hE_Ω, ← integral_indicator hE_Ω]
    refine setIntegral_congr_ae (measurableSet_uncensoredBefore hC (k + 1))
      (Eventually.of_forall fun ω _ ↦ ?_); by_cases hω : ω ∈ E <;> simp [F, hω, mul_assoc]
  rw [hLHS, integral_ipcw_eq_censorPrefixWeight sys hc₀_pos hc₀_le hC hMAR hcMod hc_meas hc_pos hm
    hmk hk hF_m hF_int]
  let hLFalse : ∀ j, Ω → Fin j → Cov × Bool := fun j ω i ↦ (sys.L i.1 ω, false)
  let WL : Ω → ℝ := fun ω ↦ ∏ j ∈ Finset.range (m + 1), clampUnit (cMod j (hLFalse j ω))
  have hWL_m : Measurable[sys.sigmaL m] WL := Finset.measurable_prod _ fun j hj ↦
    have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    (measurable_clampUnit.comp (hc_meas j (by omega))).comp (by
      rw [measurable_iff_comap_le, show hLFalse j = fun ω (i : Fin j) ↦ (sys.L i.1 ω, false)
        from rfl, MeasurableSpace.comap_process_pi]
      exact iSup_le fun i ↦ Measurable.comap_le
        ((sys.measurable_L_sigmaL (Nat.le_of_lt (i.2.trans_le hjm))).prodMk measurable_const))
  have hWL_eq : (fun ω ↦ censorPrefixWeight sys cMod m ω * F ω) =
      E.indicator fun ω ↦ (WL ω * g (sys.histL m ω)) *
        (Z ω - (P.restrict E)[Z | sys.sigmaL m] ω) := by
    ext ω; by_cases hω : ω ∈ E
    · have hweq : censorPrefixWeight sys cMod m ω = WL ω := by
        rw [censorPrefixWeight_def]; refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [show histLA sys j ω = hLFalse j ω from funext fun i ↦ Prod.ext rfl (by
          simp [hLFalse, histLA_def, (hE_sub hω) i.1
            (i.2.trans_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))])]
      simp only [Set.indicator_of_mem hω, F, hweq, condExpOn_def]; ring
    · simp [F, hω]
  rw [hWL_eq, integral_indicator hE_Ω]
  have hWg_m : AEStronglyMeasurable[sys.sigmaL m] (fun ω ↦ WL ω * g (sys.histL m ω))
      (P.restrict E) := (hWL_m.mul (hg_m.comp (@Measurable.of_comap_le _ _ (sys.sigmaL m) _
        (sys.histL m) le_rfl))).aestronglyMeasurable
  exact integral_mul_sub_condExp_eq_zero (sys.sigmaL_le m) hWg_m hZ_int.integrableOn
    ((hZ_int.integrableOn.sub integrable_condExp).bdd_mul (c := max Cg0 0)
      (hWg_m.mono (sys.sigmaL_le m)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hbd : |WL ω| ≤ 1 := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (clampUnit_mem_Icc _).1)]
          exact Finset.prod_le_one₀ (fun _ _ ↦ (clampUnit_mem_Icc _).1)
            (fun _ _ ↦ (clampUnit_mem_Icc _).2)
        exact (mul_le_mul hbd ((hCg0 _).trans (le_max_left _ _)) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _)))

/-- IPCW outcome-regression moment identity (§7.2–§7.3): `H(k) - outcomeCondExp` weighted
by `ipcwWeight` is orthogonal to bounded functions of `\overline{L}_m` on
`\overline{A}_{m-1}=0 ∩ \overline{C}_k=0`. -/
theorem ipcw_outcomeCondExp_moment_eq_zero [StandardBorelSpace Ω] {C : ℕ → Ω → Bool}
    {P : Measure Ω} [IsFiniteMeasure P] {cMod : ∀ p : ℕ, (Fin p → Cov × Bool) → ℝ} {c₀ : ℝ}
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hC : ∀ j, Measurable (C j)) (hMAR : IsCensoringMAR sys C P)
    (hcMod : IsCorrectCensoringModel sys C P cMod) (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p))
    (hc_pos : ∀ p ≤ K + 1, ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)),
      c₀ ≤ cMod p (histLA sys p ω)) (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    {m k : ℕ} (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P)
    {g : (Fin (m + 1) → Cov) → ℝ} (hg_m : Measurable g) (hg_bdd : ∃ Cg : ℝ, ∀ x, |g x| ≤ Cg) :
    ∫ ω in sys.overlineAZero m ∩ uncensoredBefore C (k + 1),
      ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω)) m k ω *
        (mimickingHParam sys γ ψStar k ω - outcomeCondExp sys P γ ψStar m k ω) *
        g (sys.histL m ω) ∂P = 0 :=
  ipcw_condExp_sigmaL_moment_eq_zero sys hc₀_pos hc₀_le hC hMAR hcMod hc_meas hc_pos hm hmk hk
    Subset.rfl (measurableSet_overlineAZero_sigmaCompleteData sys (hm.trans (Nat.le_succ K)))
    (measurable_mimickingHParam_sigmaCompleteData sys hγ_meas hk) hH_int hg_m hg_bdd


end PooledCensoringAndMoments

/-! ### 2. Two-Part Zero-Inflated Regression Identities (§7.2–§7.3) -/

section TwoPartZeroInflated

/-- General two-part zero-inflated regression identity: if `Z` vanishes outside a measurable set
`E` (`E.indicator Z = Z`), then `E[Z | m'] = P(E | m') * E[Z | m', E]` a.e. -/
theorem twoPart_condExp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    [IsFiniteMeasure μ] {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ) {E : Set Ω}
    (hmE : MeasurableSet[mΩ] E) {Z : Ω → ℝ} (hZ_int : Integrable Z μ)
    (hZ_ind : E.indicator Z = Z) : μ[Z | m'] =ᵐ[μ] fun ω ↦
      μ[E.indicator (fun _ ↦ (1 : ℝ)) | m'] ω * (μ.restrict E)[Z | m'] ω := by
  let EB := (μ.restrict E)[Z | m']
  have hEB_m : StronglyMeasurable[m'] EB := stronglyMeasurable_condExp
  have hBE : Integrable (fun ω ↦ EB ω * E.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    rw [show (fun ω ↦ EB ω * E.indicator (fun _ ↦ (1 : ℝ)) ω) = E.indicator EB by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω], integrable_indicator_iff hmE]
    exact integrable_condExp
  have hce : μ[fun ω ↦ EB ω * E.indicator (fun _ ↦ (1 : ℝ)) ω | m'] =ᵐ[μ] fun ω ↦
      μ[E.indicator (fun _ ↦ (1 : ℝ)) | m'] ω * EB ω := (condExp_mul_of_stronglyMeasurable_left
    hEB_m hBE ((integrable_const (1 : ℝ)).indicator hmE)).trans (Eventually.of_forall
      fun ω ↦ mul_comm _ _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hZ_int
    (fun _ _ _ ↦ (integrable_condExp.congr hce).integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.mul hEB_m).aestronglyMeasurable).symm
  have hsΩ := hm' _ hs
  rw [setIntegral_congr_ae hsΩ ((ae_restrict_iff' hsΩ).mp (ae_restrict_of_ae hce.symm)),
    setIntegral_condExp hm' hBE hs, ← integral_indicator hsΩ,
    show s.indicator (fun ω ↦ EB ω * E.indicator (fun _ ↦ (1 : ℝ)) ω) = (s ∩ E).indicator EB from
      by ext ω; by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ E <;> simp [h1, h2],
    integral_indicator (hsΩ.inter hmE), ← Measure.restrict_restrict (t := E) hsΩ,
    setIntegral_condExp hm' hZ_int.integrableOn hs, Measure.restrict_restrict (t := E) hsΩ,
    ← integral_indicator (hsΩ.inter hmE),
    show (s ∩ E).indicator Z = s.indicator (E.indicator Z) by
      ext ω; by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ E <;> simp [h1, h2],
    hZ_ind, integral_indicator hsΩ]

end TwoPartZeroInflated

section TwoPartTreatedCount
variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

lemma treatedCount_ne_zero_iff_A {m k : ℕ} (hmk : m < k) (hk : k ≤ K + 1) (ω : Ω) :
    sys.treatedCount m k ω ≠ 0 ↔ sys.A (k - 1) ω = true := by
  constructor
  · intro hne; by_contra hfalse; have hk_sub : k - 1 ≤ K := by omega
    exact hne (Finset.sum_eq_zero fun j hj ↦ by
      have hj_le : j ≤ k - 1 := by have := (Finset.mem_Ico.mp hj).2; omega
      have hAj : sys.A j ω = false := by
        by_contra htrue
        exact hfalse (sys.A_mono_le hj_le hk_sub (Bool.eq_true_of_not_eq_false htrue))
      simp [hAj])
  · intro hA; have h1 : (0 : ℕ) < if sys.A (k - 1) ω = true then 1 else 0 := by simp [hA]
    exact ne_of_gt (h1.trans_le (Finset.single_le_sum (a := k - 1)
      (f := fun j ↦ if sys.A j ω = true then 1 else 0) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)))

lemma setOf_treatedCount_ne_zero_eq {m k : ℕ} (hmk : m < k) (hk : k ≤ K + 1) :
    {ω | sys.treatedCount m k ω ≠ 0} = {ω | sys.A (k - 1) ω = true} :=
  Set.ext fun ω ↦ treatedCount_ne_zero_iff_A sys hmk hk ω

private lemma integrable_treatedCount_real (P : Measure Ω) [IsFiniteMeasure P] (m k : ℕ) :
    Integrable (fun ω ↦ (sys.treatedCount m k ω : ℝ)) P :=
  Integrable.of_bound
    (measurable_from_top.comp (sys.measurable_treatedCount m k)).aestronglyMeasurable
    (k : ℝ) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by split_ifs <;> omega).trans
        (by rw [smul_eq_mul, mul_one, Nat.card_Ico]; exact Nat.sub_le k m))

/-- Two-part zero-inflated conditional expectation factorization for `Tr(m, k)` on any measurable
conditioning event `E₀`. -/
theorem treatedCount_twoPart_condExp_on {P : Measure Ω} [IsFiniteMeasure P] {m k : ℕ}
    (hmk : m < k) (hk : k ≤ K + 1) {E₀ : Set Ω} :
    condExpOn E₀ (sys.sigmaL m) P (fun ω ↦ (sys.treatedCount m k ω : ℝ)) =ᵐ[P.restrict E₀]
      fun ω ↦ condExpOn E₀ (sys.sigmaL m) P (fun ω' ↦ boolInd (sys.A (k - 1) ω')) ω *
        condExpOn (E₀ ∩ {ω' | sys.treatedCount m k ω' ≠ 0}) (sys.sigmaL m) P
          (fun ω' ↦ (sys.treatedCount m k ω' : ℝ)) ω := by
  let Epos : Set Ω := {ω | sys.treatedCount m k ω ≠ 0}
  have hmE : MeasurableSet Epos :=
    (sys.measurable_treatedCount m k) (MeasurableSet.compl (measurableSet_singleton 0))
  have htp := twoPart_condExp_eq (P.restrict E₀) (sys.sigmaL_le m) hmE
    ((integrable_treatedCount_real sys P m k).integrableOn) (by
      ext ω; by_cases h : sys.treatedCount m k ω = 0 <;> simp [Epos, h])
  have hbool : Epos.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (sys.A (k - 1) ω) := by
    ext ω; rw [Set.indicator_apply]; by_cases h : sys.A (k - 1) ω = true
    · simp [h, (treatedCount_ne_zero_iff_A sys hmk hk ω).mpr h, Epos, boolInd_def]
    · have hm : ω ∉ Epos := fun h' ↦ h ((treatedCount_ne_zero_iff_A sys hmk hk ω).mp h')
      simp [Bool.eq_false_iff.mpr h, hm, boolInd_def]
  have hres : (P.restrict E₀).restrict Epos = P.restrict (E₀ ∩ Epos) := by
    rw [Measure.restrict_restrict hmE, Set.inter_comm]
  filter_upwards [htp] with ω hω; simpa only [condExpOn_def, hbool, hres] using hω

/-- Two-part regression identity for `E[Tr(m, k) | \overline{L}_m, \overline{A}_m = 0]`
(§7.2–§7.3). -/
theorem treatedCount_twoPart_condExp_overlineAZero_succ {P : Measure Ω} [IsFiniteMeasure P]
    {m k : ℕ} (hmk : m < k) (hk : k ≤ K + 1) :
    condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P
        (fun ω ↦ (sys.treatedCount m k ω : ℝ)) =ᵐ[P.restrict (sys.overlineAZero (m + 1))]
      fun ω ↦ condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P
          (fun ω' ↦ boolInd (sys.A (k - 1) ω')) ω *
        condExpOn (sys.overlineAZero (m + 1) ∩ {ω' | sys.treatedCount m k ω' ≠ 0})
          (sys.sigmaL m) P (fun ω' ↦ (sys.treatedCount m k ω' : ℝ)) ω :=
  treatedCount_twoPart_condExp_on sys hmk hk

/-- Two-part regression identity for `E[Tr(m, k) | \overline{L}_m, \overline{A}_{m-1} = 0]`
(§7.2). -/
theorem treatedCount_twoPart_condExp_overlineAZero {P : Measure Ω} [IsFiniteMeasure P]
    {m k : ℕ} (hmk : m < k) (hk : k ≤ K + 1) :
    condExpOn (sys.overlineAZero m) (sys.sigmaL m) P
        (fun ω ↦ (sys.treatedCount m k ω : ℝ)) =ᵐ[P.restrict (sys.overlineAZero m)]
      fun ω ↦ condExpOn (sys.overlineAZero m) (sys.sigmaL m) P
          (fun ω' ↦ boolInd (sys.A (k - 1) ω')) ω *
        condExpOn (sys.overlineAZero m ∩ {ω' | sys.treatedCount m k ω' ≠ 0})
          (sys.sigmaL m) P (fun ω' ↦ (sys.treatedCount m k ω' : ℝ)) ω :=
  treatedCount_twoPart_condExp_on sys hmk hk

/-- Restricted-to-uncensored (`uncensoredBefore C (k + 1)`) two-part regression identity
(§7.2–§7.3). -/
theorem treatedCount_twoPart_condExp_uncensored {P : Measure Ω} [IsFiniteMeasure P]
    (C : ℕ → Ω → Bool) {m k : ℕ} (hmk : m < k) (hk : k ≤ K + 1) (E₀ : Set Ω) :
    condExpOn (E₀ ∩ uncensoredBefore C (k + 1)) (sys.sigmaL m) P
        (fun ω ↦ (sys.treatedCount m k ω : ℝ)) =ᵐ[P.restrict (E₀ ∩ uncensoredBefore C (k + 1))]
      fun ω ↦ condExpOn (E₀ ∩ uncensoredBefore C (k + 1)) (sys.sigmaL m) P
          (fun ω' ↦ boolInd (sys.A (k - 1) ω')) ω *
        condExpOn ((E₀ ∩ uncensoredBefore C (k + 1)) ∩ {ω' | sys.treatedCount m k ω' ≠ 0})
          (sys.sigmaL m) P (fun ω' ↦ (sys.treatedCount m k ω' : ℝ)) ω :=
  treatedCount_twoPart_condExp_on sys hmk hk

/-- IPCW complete-data two-part moment identities on `E₀ ∩ uncensoredBefore C (k + 1)` (valid
for `E₀ = sys.overlineAZero (m + 1)` or `E₀ = sys.overlineAZero m`): the indicator regression for
`A_{k-1} = 1`, positive-duration regression on `Tr(m, k) ≠ 0`, and their two-part product yield
mean-zero IPCW estimating equations against bounded `g(\overline{L}_m)`. -/
theorem ipcw_treatedCount_twoPart_moment_eq_zero [StandardBorelSpace Ω] {C : ℕ → Ω → Bool}
    {P : Measure Ω} [IsFiniteMeasure P] {cMod : ∀ p : ℕ, (Fin p → Cov × Bool) → ℝ} {c₀ : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hC : ∀ j, Measurable (C j))
    (hMAR : IsCensoringMAR sys C P) (hcMod : IsCorrectCensoringModel sys C P cMod)
    (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p)) (hc_pos : ∀ p ≤ K + 1,
      ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)), c₀ ≤ cMod p (histLA sys p ω))
    {m k : ℕ} (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1)
    {E₀ : Set Ω} (hE₀_sub : E₀ ⊆ sys.overlineAZero m)
    (hE₀_m : MeasurableSet[sigmaCompleteData sys] E₀)
    {g : (Fin (m + 1) → Cov) → ℝ} (hg_m : Measurable g) (hg_bdd : ∃ Cg : ℝ, ∀ x, |g x| ≤ Cg) :
    let Epos := {ω | sys.treatedCount m k ω ≠ 0}
    let pPos := condExpOn E₀ (sys.sigmaL m) P (fun ω ↦ boolInd (sys.A (k - 1) ω))
    let ePos := condExpOn (E₀ ∩ Epos) (sys.sigmaL m) P (fun ω ↦ (sys.treatedCount m k ω : ℝ))
    (∫ ω in E₀ ∩ uncensoredBefore C (k + 1),
      ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω)) m k ω *
        (boolInd (sys.A (k - 1) ω) - pPos ω) * g (sys.histL m ω) ∂P = 0) ∧
    (∫ ω in (E₀ ∩ Epos) ∩ uncensoredBefore C (k + 1),
      ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω)) m k ω *
        ((sys.treatedCount m k ω : ℝ) - ePos ω) * g (sys.histL m ω) ∂P = 0) ∧
    (∫ ω in E₀ ∩ uncensoredBefore C (k + 1),
      ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω)) m k ω *
        ((sys.treatedCount m k ω : ℝ) - pPos ω * ePos ω) * g (sys.histL m ω) ∂P = 0) := by
  intro Epos pPos ePos; have hk1 : k - 1 < K + 1 := by omega
  have hAk1_m : Measurable[sigmaCompleteData sys] (fun ω ↦ boolInd (sys.A (k - 1) ω)) :=
    (@measurable_boolInd Ω (sys.sigmaABefore (K + 1)) (sys.A (k - 1))
      (sys.measurable_A_sigmaABefore hk1)).mono le_sup_right le_rfl
  have hAk1_int : Integrable (fun ω ↦ boolInd (sys.A (k - 1) ω)) P :=
    Integrable.of_bound (measurable_boolInd (sys.measurable_A (k - 1))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by cases sys.A (k - 1) ω <;> simp [boolInd_def])
  have hEpos_m : MeasurableSet[sigmaCompleteData sys] Epos := by
    rw [show Epos = {ω | sys.A (k - 1) ω = true} from setOf_treatedCount_ne_zero_eq sys hmk hk]
    exact ((sys.measurable_A_sigmaABefore hk1).mono le_sup_right le_rfl)
      (measurableSet_singleton true)
  let fTr : ℕ → ℝ := fun n ↦ if n < k then ((k - n : ℕ) : ℝ) else 0
  let Tr' : Ω → ℝ := fun ω ↦ fTr (sys.initTime ω)
  have hTr'_m : Measurable[sigmaCompleteData sys] Tr' :=
    (measurable_from_top (f := fTr)).comp (measurable_initTime_sigmaCompleteData sys)
  have hTr'_int : Integrable Tr' P := Integrable.of_bound ((measurable_from_top (f := fTr)).comp
    sys.measurable_initTime).aestronglyMeasurable (k : ℝ) (Eventually.of_forall fun ω ↦ by
      dsimp only [Tr', fTr]; rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
      split_ifs <;> [exact_mod_cast Nat.sub_le k (sys.initTime ω); positivity])
  have hTr_eq : ∀ {S : Set Ω}, S ⊆ E₀ → MeasurableSet S →
      (fun ω ↦ (sys.treatedCount m k ω : ℝ)) =ᵐ[P.restrict S] Tr' := fun {S} hS hSm ↦
    ae_restrict_of_forall_mem hSm fun ω hω ↦ by
      have hmT := (sys.mem_overlineAZero_iff_le_initTime (hm.trans (Nat.le_succ K))).mp
        (hE₀_sub (hS hω))
      simp only [Tr', fTr, sys.treatedCount_eq_sub_of_le_initTime hmT hk]; split_ifs <;> simp
  have hE₀_Ω := sigmaCompleteData_le sys _ hE₀_m; have hEpos_Ω := sigmaCompleteData_le sys _ hEpos_m
  have hC_Ω := measurableSet_uncensoredBefore hC (k + 1)
  have h1 := ipcw_condExp_sigmaL_moment_eq_zero sys hc₀_pos hc₀_le hC hMAR hcMod hc_meas hc_pos
    hm hmk hk hE₀_sub hE₀_m hAk1_m hAk1_int hg_m hg_bdd
  have h2' := ipcw_condExp_sigmaL_moment_eq_zero sys hc₀_pos hc₀_le hC hMAR hcMod hc_meas hc_pos
    hm hmk hk (Set.inter_subset_left.trans hE₀_sub) (hE₀_m.inter hEpos_m) hTr'_m hTr'_int hg_m
    hg_bdd
  have h3' := ipcw_condExp_sigmaL_moment_eq_zero sys hc₀_pos hc₀_le hC hMAR hcMod hc_meas hc_pos
    hm hmk hk hE₀_sub hE₀_m hTr'_m hTr'_int hg_m hg_bdd
  refine ⟨h1, (setIntegral_congr_ae ((hE₀_Ω.inter hEpos_Ω).inter hC_Ω) ((ae_restrict_iff'
      ((hE₀_Ω.inter hEpos_Ω).inter hC_Ω)).mp (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
        (hTr_eq Set.inter_subset_left (hE₀_Ω.inter hEpos_Ω)),
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
        (condExpOn_congr_ae (hTr_eq Set.inter_subset_left (hE₀_Ω.inter hEpos_Ω)).symm)] with
      ω htr hce; rw [htr, hce]))).trans h2', (setIntegral_congr_ae (hE₀_Ω.inter hC_Ω)
      ((ae_restrict_iff' (hE₀_Ω.inter hC_Ω)).mp (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
        (hTr_eq Subset.rfl hE₀_Ω),
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
        (treatedCount_twoPart_condExp_on sys (P := P) hmk hk (E₀ := E₀)),
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
        (condExpOn_congr_ae (hTr_eq Subset.rfl hE₀_Ω).symm)] with ω htr htp hce
    rw [htr, ← htp, hce]))).trans h3'⟩

end TwoPartTreatedCount


end Papers.arxiv_2106_12677

end

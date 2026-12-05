module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import Papers.arxiv_2107_06330.ContinuousSwitching
public import Papers.arxiv_2107_06330.DiscreteSwitching
public import Papers.arxiv_2107_06330.SemiDiscreteSwitching
public import Papers.arxiv_2107_06330.DiscreteTransition
public import Papers.arxiv_2107_06330.DiscretizationEvents
public import Papers.arxiv_2107_06330.DiscretizationMoments
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\Omega(\sqrt{\eta})$ Discretization Lower Bound and Refutation of Theorem 4.2 (Subsection 4.1)

Combines the disjoint switching-disagreement events `disagreeEvent N k₁` and event-restricted
innovation lower bounds `setIntegral_sq_disagreeEvent_ge` to prove the sharp global `L²(sup)`
lower bound
$$\mathbb{E}\Big[\sup_{0 \le t \le 1} \|\beta_t - \beta_t^{\eta}\|^2\Big] \ge
  c_{\mathrm{sqrt}} \sqrt{\eta}$$
at $\eta = N^{-1}$ ($N \ge 10^{20}$) for the coupled harmonic replica-exchange switching SDE and
semi-discrete Euler interpolation (`d = 1, τ₁ = 1, τ₂ = 4, r = 1, T = 1`,
`U(x) = \frac{1}{2}\|x\|^2`).
This yields a complete standard-Lean-axioms refutation (`disproof_theorem2_discretization`)
of the $O(\eta)$ discretization-error claim in Theorem 4.2 (`main26.tex:382-390`), together with
an explicit standing-hypothesis non-vacuity theorem (`theorem2_hypotheses_nonvacuous`).

## Main declarations

* `Papers.arxiv_2107_06330.cSqrtLower`, `Papers.arxiv_2107_06330.cSqrtLower_def`,
  `Papers.arxiv_2107_06330.cSqrtLower_pos`: explicit positive constant
  `cSqrtLower = (1 / 5) * cPostVar * cDisagreeProb`.
* `Papers.arxiv_2107_06330.aestronglyMeasurable_sSup_norm_sub`,
  `Papers.arxiv_2107_06330.memLp_sSup_norm_sub`: measurability and `L²(reLDMeasure 1)`
  integrability of the running supremum `ω ↦ sSup {‖contSwitchingBeta t ω - discSwitchingBeta t ω‖ |
  t ∈ [0, 1]}`.
* `Papers.arxiv_2107_06330.sqrt_lower_bound_discretization`:
  `cSqrtLower * √(N⁻¹) ≤ ∫ ω, (sSup {‖β_t - β_t^η‖ | t ∈ [0, 1]})^2 ∂reLDMeasure 1` for
  `10 ^ 20 ≤ N`.
* `Papers.arxiv_2107_06330.theorem2_hypotheses_nonvacuous`:
  joint verification of all standing and local hypotheses of Theorem 4.2 on the coupled harmonic
  switching diffusion (`d = 1, τ₁ = 1, τ₂ = 4, r = 1, T = 1, α = 1, a = 1, b = 0, β₀ = 0,
  Φ₁ = 0, Φ₂ = 0`) for every `N ≥ 10 ^ 20`.
* `Papers.arxiv_2107_06330.disproof_theorem2_discretization`:
  refutation under all standing and local hypotheses showing that no constants `C₁, C₂, C₃ : ℝ`
  can satisfy the `O(η)` bound of Theorem 4.2 (`main26.tex:382-390`).

## Source correspondence

* `main26.tex`:
  Subsection 4.1, Theorem 4.2 (`lines 382–390`).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Constant, Running-Supremum Measurability, and `Ω(√η)` Lower Bound -/

section GlobalLowerBound

/-- Explicit positive constant `cSqrtLower := (1 / 5) * cPostVar * cDisagreeProb` for the
`Ω(√η)` lower bound on `E[sup_{t ∈ [0, 1]} ‖β_t - β_t^η‖²]`. -/
def cSqrtLower : ℝ := (1 / 5 : ℝ) * cPostVar * cDisagreeProb

/-- Definitional unfolding of `cSqrtLower`. -/
theorem cSqrtLower_def : cSqrtLower = (1 / 5 : ℝ) * cPostVar * cDisagreeProb := by rfl

/-- Positivity of `cSqrtLower`. -/
theorem cSqrtLower_pos : 0 < cSqrtLower := by
  rw [cSqrtLower_def]
  exact mul_pos (mul_pos (by norm_num) cPostVar_pos) cDisagreeProb_pos

/-- Almost-everywhere strong measurability of the compact-horizon running supremum difference
`ω ↦ sSup ((fun t ↦ ‖contSwitchingBeta 1 4 1 0 t ω - discSwitchingBeta η 1 4 1 0 t ω‖) ''
Set.Icc 0 1)` when `0 < η`. -/
theorem aestronglyMeasurable_sSup_norm_sub {η : ℝ} (hη : 0 < η) :
    AEStronglyMeasurable
      (fun ω : ReLDSpace 1 ↦
        sSup ((fun t ↦
          ‖contSwitchingBeta 1 4 1 0 t ω - discSwitchingBeta η 1 4 1 0 t ω‖) ''
            Set.Icc (0 : ℝ≥0) 1))
      (reLDMeasure 1) := by
  let P := reLDMeasure 1
  let X (t : ℝ≥0) (ω : ReLDSpace 1) : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
    contSwitchingBeta 1 4 1 0 t ω - discSwitchingBeta η 1 4 1 0 t ω
  let S (ω : ReLDSpace 1) : ℝ := sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc (0 : ℝ≥0) 1)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) 1)
  let _ : Countable D := hDc.to_subtype
  have hX_meas (s : ℝ≥0) : Measurable (fun ω : ReLDSpace 1 ↦ ‖X s ω‖) := by
    have hc : Measurable (contSwitchingBeta (d := 1) 1 4 1 0 s) :=
      (((isVectorMultiItoProcess_contSwitchingBeta 1 4 1 0).isStronglyPredictable.stronglyAdapted
        s).mono ((reLDFiltration 1 1).le s)).measurable
    have hd : Measurable (discSwitchingBeta (d := 1) η 1 4 1 0 s) :=
      (((isVectorMultiItoProcess_discSwitchingBeta hη 1 4 one_pos
        0).isStronglyPredictable.stronglyAdapted s).mono
          ((reLDGridFiltration 1 1 η).le s)).measurable
    exact (hc.sub hd).norm
  have hsup_meas : Measurable (fun ω : ReLDSpace 1 ↦ ⨆ d : D, ENNReal.ofReal ‖X d.1.1 ω‖) :=
    Measurable.iSup fun d : D ↦ (hX_meas d.1.1).ennreal_ofReal
  refine (hsup_meas.ennreal_toReal.aestronglyMeasurable).congr ?_
  filter_upwards [(isVectorMultiItoProcess_contSwitchingBeta 1 4 1 0).ae_continuous] with ω hωc
  have hω : Continuous (fun t ↦ X t ω) := hωc.sub (continuous_discSwitchingBeta hη 1 4 1 0 ω)
  have hcont : Continuous (fun s : Set.Icc (0 : ℝ≥0) 1 ↦ ‖X s.1 ω‖) :=
    hω.norm.comp continuous_subtype_val
  have hbdd : BddAbove ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1) :=
    (isCompact_Icc.image hω.norm).bddAbove
  have hS_nn : 0 ≤ S ω :=
    (norm_nonneg (X 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hfin : (⨆ d : D, ENNReal.ofReal ‖X d.1.1 ω‖) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (iSup_le fun d ↦
      ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨d.1.1, d.1.2, rfl⟩)) ENNReal.ofReal_lt_top)
  have heq_enn : ENNReal.ofReal (S ω) = ⨆ d : D, ENNReal.ofReal ‖X d.1.1 ω‖ := by
    refine le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_)
      (iSup_le fun d ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨d.1.1, d.1.2, rfl⟩))
    refine csSup_le ⟨‖X 0 ω‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
      (hcont.continuousAt (x := ⟨t, ht⟩)) ε hε
    obtain ⟨d, hdist, hdD⟩ := Metric.dense_iff.mp hDd ⟨t, ht⟩ δ hδ
    have hlt : dist ‖X d.1 ω‖ ‖X t ω‖ < ε := hclose (Metric.mem_ball.mp hdist)
    rw [Real.dist_eq] at hlt
    have hle_sup : ‖X d.1 ω‖ ≤ (⨆ x : D, ENNReal.ofReal ‖X x.1.1 ω‖).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
      exact le_iSup (fun x : D ↦ ENNReal.ofReal ‖X x.1.1 ω‖) ⟨d, hdD⟩
    linarith [(abs_lt.mp hlt).1]
  rw [← heq_enn, ENNReal.toReal_ofReal hS_nn]

/-- The compact-horizon running supremum difference
`ω ↦ sSup ((fun t ↦ ‖contSwitchingBeta 1 4 1 0 t ω - discSwitchingBeta η 1 4 1 0 t ω‖) ''
Set.Icc 0 1)` belongs to `L²(reLDMeasure 1)` when `0 < η`. -/
theorem memLp_sSup_norm_sub {η : ℝ} (hη : 0 < η) :
    MemLp
      (fun ω : ReLDSpace 1 ↦
        sSup ((fun t ↦
          ‖contSwitchingBeta 1 4 1 0 t ω - discSwitchingBeta η 1 4 1 0 t ω‖) ''
            Set.Icc (0 : ℝ≥0) 1))
      2 (reLDMeasure 1) := by
  let S (ω : ReLDSpace 1) : ℝ :=
    sSup ((fun t ↦ ‖contSwitchingBeta 1 4 1 0 t ω - discSwitchingBeta η 1 4 1 0 t ω‖) ''
      Set.Icc (0 : ℝ≥0) 1)
  let S₁ (ω : ReLDSpace 1) : ℝ :=
    sSup ((fun t ↦ ‖contSwitchingBeta 1 4 1 0 t ω‖) '' Set.Icc (0 : ℝ≥0) 1)
  let S₂ (ω : ReLDSpace 1) : ℝ :=
    sSup ((fun t ↦ ‖discSwitchingBeta η 1 4 1 0 t ω‖) '' Set.Icc (0 : ℝ≥0) 1)
  have hdom : MemLp (fun ω ↦ S₁ ω + S₂ ω) 2 (reLDMeasure 1) :=
    (memLp_sSup_norm_contSwitchingBeta 1 4 1 0 1).add
      (memLp_sSup_norm_discSwitchingBeta hη 1 4 one_pos 0 1)
  refine hdom.mono (aestronglyMeasurable_sSup_norm_sub hη) ?_
  filter_upwards [(isVectorMultiItoProcess_contSwitchingBeta 1 4 1 0).ae_continuous] with ω hωc
  have hωd := continuous_discSwitchingBeta hη 1 4 1 0 ω
  have hbdd : BddAbove ((fun t ↦ ‖contSwitchingBeta 1 4 1 0 t ω -
      discSwitchingBeta η 1 4 1 0 t ω‖) '' Set.Icc (0 : ℝ≥0) 1) :=
    (isCompact_Icc.image (hωc.sub hωd).norm).bddAbove
  have hbdd1 : BddAbove ((fun t ↦ ‖contSwitchingBeta 1 4 1 0 t ω‖) '' Set.Icc (0 : ℝ≥0) 1) :=
    (isCompact_Icc.image hωc.norm).bddAbove
  have hbdd2 : BddAbove ((fun t ↦ ‖discSwitchingBeta η 1 4 1 0 t ω‖) '' Set.Icc (0 : ℝ≥0) 1) :=
    (isCompact_Icc.image hωd.norm).bddAbove
  have hS_nn : 0 ≤ S ω :=
    (norm_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hS1_nn : 0 ≤ S₁ ω :=
    (norm_nonneg _).trans (le_csSup hbdd1 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hS2_nn : 0 ≤ S₂ ω :=
    (norm_nonneg _).trans (le_csSup hbdd2 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  rw [Real.norm_of_nonneg hS_nn, Real.norm_of_nonneg (add_nonneg hS1_nn hS2_nn)]
  refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (norm_sub_le _ _).trans
    (add_le_add (le_csSup hbdd1 ⟨t, ht, rfl⟩) (le_csSup hbdd2 ⟨t, ht, rfl⟩))

/-- `Ω(√η)` global `L²(sup)` discretization error lower bound at step `η = N⁻¹` for `10 ^ 20 ≤ N`:
`cSqrtLower * √(N⁻¹) ≤ E[sup_{t ∈ [0, 1]} ‖contSwitchingBeta t - discSwitchingBeta t‖²]`. -/
theorem sqrt_lower_bound_discretization {N : ℕ} (hN : 10 ^ 20 ≤ N) :
    let η : ℝ := (N : ℝ)⁻¹
    cSqrtLower * Real.sqrt η ≤
      ∫ ω,
        (sSup ((fun t ↦
          ‖contSwitchingBeta 1 4 1 0 t ω - discSwitchingBeta η 1 4 1 0 t ω‖) ''
            Set.Icc (0 : ℝ≥0) 1)) ^ 2 ∂reLDMeasure 1 := by
  intro η
  let P := reLDMeasure 1
  let I : Finset ℕ := Finset.Ico (N / 4) (N / 2 - 1)
  let S (ω : ReLDSpace 1) : ℝ :=
    sSup ((fun t ↦ ‖contSwitchingBeta 1 4 1 0 t ω - discSwitchingBeta η 1 4 1 0 t ω‖) ''
      Set.Icc (0 : ℝ≥0) 1)
  have hNpos : 0 < N := by omega
  have hηpos : 0 < η := inv_pos.mpr (by positivity)
  have hS2_int : Integrable (fun ω ↦ (S ω) ^ 2) P := (memLp_sSup_norm_sub hηpos).integrable_sq
  have hc_lp : MemLp
      (fun ω : ReLDSpace 1 ↦ (contSwitchingBeta 1 4 1 0 1 ω).ofLp (0, 0)) 2 P :=
    (memLp_two_euclidean_iff.mp
      ((isVectorMultiItoProcess_contSwitchingBeta 1 4 1 0).memLp 1)) (0, 0)
  have hd_lp : MemLp
      (fun ω : ReLDSpace 1 ↦ (discSwitchingBeta η 1 4 1 0 1 ω).ofLp (0, 0)) 2 P :=
    (memLp_two_euclidean_iff.mp
      ((isVectorMultiItoProcess_discSwitchingBeta hηpos 1 4 one_pos 0).memLp 1)) (0, 0)
  have hcoord2_int : Integrable
      (fun ω : ReLDSpace 1 ↦
        ((contSwitchingBeta 1 4 1 0 1 ω).ofLp (0, 0) -
          (discSwitchingBeta η 1 4 1 0 1 ω).ofLp (0, 0)) ^ 2) P :=
    (hc_lp.sub hd_lp).integrable_sq
  have hae_le : ∀ᵐ ω ∂P,
      ((contSwitchingBeta 1 4 1 0 1 ω).ofLp (0, 0) -
        (discSwitchingBeta η 1 4 1 0 1 ω).ofLp (0, 0)) ^ 2 ≤ (S ω) ^ 2 := by
    filter_upwards [(isVectorMultiItoProcess_contSwitchingBeta 1 4 1 0).ae_continuous] with ω hωc
    have hωd := continuous_discSwitchingBeta hηpos 1 4 1 0 ω
    have hbdd : BddAbove ((fun t ↦ ‖contSwitchingBeta 1 4 1 0 t ω -
        discSwitchingBeta η 1 4 1 0 t ω‖) '' Set.Icc (0 : ℝ≥0) 1) :=
      (isCompact_Icc.image (hωc.sub hωd).norm).bddAbove
    have hcoord_le :
        ((contSwitchingBeta 1 4 1 0 1 ω).ofLp (0, 0) -
          (discSwitchingBeta η 1 4 1 0 1 ω).ofLp (0, 0)) ^ 2 ≤
          ‖contSwitchingBeta 1 4 1 0 1 ω - discSwitchingBeta η 1 4 1 0 1 ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun j : Fin 2 × Fin 1 ↦
            ((contSwitchingBeta 1 4 1 0 1 ω - discSwitchingBeta η 1 4 1 0 1 ω).ofLp j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0, 0))
    have hnorm_le : ‖contSwitchingBeta 1 4 1 0 1 ω - discSwitchingBeta η 1 4 1 0 1 ω‖ ≤ S ω :=
      le_csSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    exact hcoord_le.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
  have hk₁_term (k₁ : ℕ) (hk₁ : k₁ ∈ I) :
      cDisagreeProb * η * Real.sqrt η * cPostVar ≤
        ∫ ω in disagreeEvent N k₁, (S ω) ^ 2 ∂P :=
    (setIntegral_sq_disagreeEvent_ge hN hk₁).trans
      (setIntegral_mono_ae_restrict hcoord2_int.integrableOn hS2_int.integrableOn
        (ae_restrict_of_ae hae_le))
  have hmeas (k₁ : ℕ) (_ : k₁ ∈ I) : MeasurableSet (disagreeEvent N k₁) :=
    ((reLDFullClockFiltration 1).le _) _ (measurableSet_disagreeEvent N k₁)
  have hdisj : (I : Set ℕ).Pairwise (Function.onFun Disjoint (disagreeEvent N)) :=
    (pairwise_disjoint_disagreeEvent hNpos).set_pairwise (I : Set ℕ)
  have hcard : (1 / 5 : ℝ) ≤ (I.card : ℝ) * η := by
    have hI_card : I.card = N / 2 - 1 - N / 4 := Nat.card_Ico (N / 4) (N / 2 - 1)
    have h5 : N ≤ 5 * (N / 2 - 1 - N / 4) := by omega
    have h5r : (N : ℝ) ≤ 5 * (I.card : ℝ) := by exact_mod_cast (hI_card ▸ h5)
    have hNη : (N : ℝ) * η = 1 := mul_inv_cancel₀ (by positivity)
    have hmul : (N : ℝ) * η ≤ (5 * (I.card : ℝ)) * η :=
      mul_le_mul_of_nonneg_right h5r hηpos.le
    linarith
  calc cSqrtLower * Real.sqrt η
      = (1 / 5 : ℝ) * (cPostVar * cDisagreeProb * Real.sqrt η) := by rw [cSqrtLower_def]; ring
    _ ≤ ((I.card : ℝ) * η) * (cPostVar * cDisagreeProb * Real.sqrt η) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg cPostVar_pos.le cDisagreeProb_pos.le) (Real.sqrt_nonneg _))
    _ = ∑ _k₁ ∈ I, (cDisagreeProb * η * Real.sqrt η * cPostVar) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ k₁ ∈ I, ∫ ω in disagreeEvent N k₁, (S ω) ^ 2 ∂P := Finset.sum_le_sum hk₁_term
    _ = ∫ ω in ⋃ k₁ ∈ I, disagreeEvent N k₁, (S ω) ^ 2 ∂P :=
        (integral_biUnion_finset I hmeas hdisj fun _ _ ↦ hS2_int.integrableOn).symm
    _ ≤ ∫ ω, (S ω) ^ 2 ∂P := setIntegral_le_integral hS2_int (.of_forall fun ω ↦ sq_nonneg (S ω))

end GlobalLowerBound

/-! ### 2. Standing-Hypothesis Non-Vacuity and Case-2 Refutation of Theorem 2 -/

section Theorem2Refutation

/-- Non-vacuity of all standing and local hypotheses of Theorem 2 (`main26.tex:382-390`) on the
canonical coupled harmonic switching system `(d = 1, U = harmonicEnergy 1, τ₁ = 1, τ₂ = 4, r = 1,
T = 1, α = 1, a = 1, b = 0, β₀ = 0, Φ₁ = 0, Φ₂ = 0)` at time step `η = N⁻¹` for every
`N ≥ 10 ^ 20`. -/
theorem theorem2_hypotheses_nonvacuous {N : ℕ} (hN : 10 ^ 20 ≤ N) :
    let η : ℝ := (N : ℝ)⁻¹
    ContDiff ℝ ⊤ (harmonicEnergy 1) ∧
      IsAlphaSmooth (harmonicEnergy 1) 1 ∧
      IsDissipativeEnergy (harmonicEnergy 1) 1 0 ∧
      ((0 : ℝ) < 1 ∧ (1 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ≥0) < 1) ∧
      (0 < η ∧ η < min 1 ((1 : ℝ) / (1 : ℝ) ^ 2) ∧ (1 : ℝ) * η ≤ 1) ∧
      IsFilteredIndepPreBrownian (reLDFiltration 1 1) (reLDBrownian 1) (reLDMeasure 1) ∧
      IsFilteredIndepPreBrownian (reLDGridFiltration 1 1 η) (reLDBrownian 1) (reLDMeasure 1) ∧
      IsVectorMultiItoProcess (reLDFiltration 1 1) (reLDBrownian 1) (reLDMeasure 1)
        (fun j ↦ (isFilteredIndepPreBrownian_reLD 1 1).coord_isFilteredPreBrownianReal j)
        (contSwitchingBeta 1 4 1 0) (fun _ ↦ 0)
        (fun s ω ↦ twoChainDrift (harmonicEnergy 1) (contSwitchingBeta 1 4 1 0 s ω))
        (contDiffColPred 1 4 1 0) ∧
      (∀ᵐ ω ∂reLDMeasure 1, ∀ t j,
        contDiffColPred 1 4 1 0 j t ω =
          twoChainDiffCol 1 1 4 (contSwitchState 1 4 1 0 t ω) j) ∧
      IsVectorMultiItoProcess (reLDGridFiltration 1 1 η) (reLDBrownian 1) (reLDMeasure 1)
        (fun j ↦ (isFilteredIndepPreBrownian_reLDGrid 1 1 η).coord_isFilteredPreBrownianReal j)
        (discSwitchingBeta η 1 4 1 0) (fun _ ↦ 0)
        (discDriftPred η 1 4 1 0) (discDiffColPred η 1 4 1 0) ∧
      (∀ t ω j,
        discDiffColPred η 1 4 1 0 j t ω =
          twoChainDiffCol 1 1 4 (discSwitchState η 1 4 1 0 t ω) j) ∧
      (∀ k ω, discGridBeta η 1 4 1 0 (k + 1) ω =
        discGridBeta η 1 4 1 0 k ω +
          ((gridTime η (k + 1) : ℝ) - (gridTime η k : ℝ)) •
            twoChainDrift (harmonicEnergy 1) (discGridBeta η 1 4 1 0 k ω) +
          ∑ j : Fin 2 × Fin 1,
            (reLDBrownian 1 j (gridTime η (k + 1)) ω - reLDBrownian 1 j (gridTime η k) ω) •
              twoChainDiffCol 1 1 4 (discGridState η 1 4 1 0 k ω) j) ∧
      (∀ k : ℕ,
        MeasureTheory.condExp (reLDGridFiltration 1 1 η (gridTime η k)) (reLDMeasure 1)
          (Set.indicator {ω | discStepFlip η 1 4 1 0 k ω} (fun _ ↦ (1 : ℝ))) =ᵐ[reLDMeasure 1]
          fun ω ↦ 1 * clippedSwapRate (harmonicEnergy 1) 1 4
            (twoChainSplit₀ (discGridBeta η 1 4 1 0 k ω))
            (twoChainSplit₁ (discGridBeta η 1 4 1 0 k ω)) * η) ∧
      (contSwitchingBeta 1 4 1 0 0 =ᵐ[reLDMeasure 1] (fun _ ↦ 0) ∧
        ∀ ω : ReLDSpace 1, discSwitchingBeta η 1 4 1 0 0 ω = 0) := by
  intro η
  have hNpos : 0 < N := by omega
  have hηpos : 0 < η := inv_pos.mpr (by positivity)
  have hη_lt1 : η < 1 := by
    rw [show η = (N : ℝ)⁻¹ from rfl, inv_lt_one_iff₀]
    right; exact_mod_cast (by omega : 1 < N)
  have hcont_diff : ContDiff ℝ ⊤ (harmonicEnergy 1) := by
    rw [show harmonicEnergy 1 = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 from funext (harmonicEnergy_def 1)]
    exact contDiff_const.mul (contDiff_norm_sq ℝ)
  refine ⟨hcont_diff, isAlphaSmooth_harmonicEnergy 1, isDissipativeEnergy_harmonicEnergy 1,
    ⟨by norm_num, by norm_num, by norm_num, zero_lt_one⟩,
    ⟨hηpos, lt_min hη_lt1 (by simpa using hη_lt1), by rw [one_mul]; exact hη_lt1.le⟩,
    isFilteredIndepPreBrownian_reLD 1 1, isFilteredIndepPreBrownian_reLDGrid 1 1 η,
    isVectorMultiItoProcess_contSwitchingBeta 1 4 1 0, contDiffColPred_ae_eq 1 4 1 0,
    isVectorMultiItoProcess_discSwitchingBeta hηpos 1 4 one_pos 0,
    fun t ω j ↦ discDiffColPred_def η 1 4 1 0 j t ω,
    fun k ω ↦ discGridBeta_succ η 1 4 1 0 k ω,
    fun k ↦ condExp_discGridState_flip_ae_eq hηpos 1 4 one_pos (by linarith) 0 k,
    ⟨(isVectorMultiItoProcess_contSwitchingBeta 1 4 1 0).zero_ae_eq
        (fun j ↦ .of_forall (continuous_reLDBrownian 1 j)),
      fun ω ↦ discSwitchingBeta_zero η 1 4 1 0 ω⟩⟩

/-- Refutation of Theorem 4.2 (`main26.tex:382-390`) under all standing and local hypotheses:
for the smooth dissipative harmonic energy `harmonicEnergy 1` (`α = 1, a = 1, b = 0`), temperatures
`τ₁ = 1 < τ₂ = 4`, rate `r = 1`, horizon `T = 1`, zero initial condition `β₀ = 0`, exact
gradient (`Φ₂ = 0`), and exact swapping rate (`Φ₁ = 0`), there exist no constants `C₁, C₂, C₃`
satisfying the claimed `O(η)` upper bound for all valid step sizes `0 < η < min 1 (a / α²)`. -/
theorem disproof_theorem2_discretization :
    ¬ ∃ C₁ C₂ C₃ : ℝ,
      ∀ η : ℝ,
        ContDiff ℝ ⊤ (harmonicEnergy 1) →
        IsAlphaSmooth (harmonicEnergy 1) 1 →
        IsDissipativeEnergy (harmonicEnergy 1) 1 0 →
        (0 : ℝ) < 1 → (1 : ℝ) < 4 → (0 : ℝ) < 1 → (0 : ℝ≥0) < 1 →
        0 < η → η < min 1 ((1 : ℝ) / (1 : ℝ) ^ 2) → (1 : ℝ) * η ≤ 1 →
        IsFilteredIndepPreBrownian (reLDFiltration 1 1) (reLDBrownian 1) (reLDMeasure 1) →
        IsFilteredIndepPreBrownian (reLDGridFiltration 1 1 η) (reLDBrownian 1) (reLDMeasure 1) →
        IsVectorMultiItoProcess (reLDFiltration 1 1) (reLDBrownian 1) (reLDMeasure 1)
          (fun j ↦ (isFilteredIndepPreBrownian_reLD 1 1).coord_isFilteredPreBrownianReal j)
          (contSwitchingBeta 1 4 1 0) (fun _ ↦ 0)
          (fun s ω ↦ twoChainDrift (harmonicEnergy 1) (contSwitchingBeta 1 4 1 0 s ω))
          (contDiffColPred 1 4 1 0) →
        (∀ᵐ ω ∂reLDMeasure 1, ∀ t j,
          contDiffColPred 1 4 1 0 j t ω =
            twoChainDiffCol 1 1 4 (contSwitchState 1 4 1 0 t ω) j) →
        IsVectorMultiItoProcess (reLDGridFiltration 1 1 η) (reLDBrownian 1) (reLDMeasure 1)
          (fun j ↦ (isFilteredIndepPreBrownian_reLDGrid 1 1 η).coord_isFilteredPreBrownianReal j)
          (discSwitchingBeta η 1 4 1 0) (fun _ ↦ 0)
          (discDriftPred η 1 4 1 0) (discDiffColPred η 1 4 1 0) →
        (∀ t ω j,
          discDiffColPred η 1 4 1 0 j t ω =
            twoChainDiffCol 1 1 4 (discSwitchState η 1 4 1 0 t ω) j) →
        (∀ k ω, discGridBeta η 1 4 1 0 (k + 1) ω =
          discGridBeta η 1 4 1 0 k ω +
            ((gridTime η (k + 1) : ℝ) - (gridTime η k : ℝ)) •
              twoChainDrift (harmonicEnergy 1) (discGridBeta η 1 4 1 0 k ω) +
            ∑ j : Fin 2 × Fin 1,
              (reLDBrownian 1 j (gridTime η (k + 1)) ω - reLDBrownian 1 j (gridTime η k) ω) •
                twoChainDiffCol 1 1 4 (discGridState η 1 4 1 0 k ω) j) →
        (∀ k : ℕ,
          MeasureTheory.condExp (reLDGridFiltration 1 1 η (gridTime η k)) (reLDMeasure 1)
            (Set.indicator {ω | discStepFlip η 1 4 1 0 k ω} (fun _ ↦ (1 : ℝ))) =ᵐ[
              reLDMeasure 1]
            fun ω ↦ 1 * clippedSwapRate (harmonicEnergy 1) 1 4
              (twoChainSplit₀ (discGridBeta η 1 4 1 0 k ω))
              (twoChainSplit₁ (discGridBeta η 1 4 1 0 k ω)) * η) →
        contSwitchingBeta 1 4 1 0 0 =ᵐ[reLDMeasure 1] (fun _ ↦ 0) →
        (∀ ω : ReLDSpace 1, discSwitchingBeta η 1 4 1 0 0 ω = 0) →
        ∫ ω,
          (sSup ((fun t ↦
            ‖contSwitchingBeta 1 4 1 0 t ω - discSwitchingBeta η 1 4 1 0 t ω‖) ''
              Set.Icc (0 : ℝ≥0) 1)) ^ 2 ∂reLDMeasure 1 ≤
          C₁ * η +
            C₂ * (⨆ _k : ℕ, ∫ _ω, ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂reLDMeasure 1) +
            C₃ * (⨆ _k : ℕ, Real.sqrt (∫ _ω, |(0 : ℝ)| ^ 2 ∂reLDMeasure 1)) := by
  rintro ⟨C₁, C₂, C₃, hbound⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((max C₁ 0 / cSqrtLower) ^ 2)
  let N : ℕ := max (10 ^ 20) (M + 1)
  have hN : 10 ^ 20 ≤ N := le_max_left _ _
  have hNpos : 0 < N := by omega
  have hMN : (M : ℝ) < (N : ℝ) := by
    have : M < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_right _ _)
    exact_mod_cast this
  have hsq_lt : (max C₁ 0 / cSqrtLower) ^ 2 < (N : ℝ) := hM.trans hMN
  have hdiv_lt : max C₁ 0 / cSqrtLower < Real.sqrt (N : ℝ) :=
    Real.lt_sqrt_of_sq_lt hsq_lt
  have hmul_lt : max C₁ 0 < cSqrtLower * Real.sqrt (N : ℝ) :=
    mul_comm (Real.sqrt (N : ℝ)) cSqrtLower ▸ (div_lt_iff₀ cSqrtLower_pos).mp hdiv_lt
  let η : ℝ := (N : ℝ)⁻¹
  have hηpos : 0 < η := inv_pos.mpr (by positivity)
  have hsqrt_eq : Real.sqrt (N : ℝ) * η = Real.sqrt η := by
    dsimp only [η]
    rw [Real.sqrt_inv, ← div_eq_mul_inv]
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    have hpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpos.ne']
    exact hsq
  have hstrict : C₁ * η < cSqrtLower * Real.sqrt η := by
    calc C₁ * η ≤ max C₁ 0 * η := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hηpos.le
      _ < (cSqrtLower * Real.sqrt (N : ℝ)) * η := mul_lt_mul_of_pos_right hmul_lt hηpos
      _ = cSqrtLower * (Real.sqrt (N : ℝ) * η) := by ring
      _ = cSqrtLower * Real.sqrt η := by rw [hsqrt_eq]
  obtain ⟨hcd, has, hdiss, ⟨hτ1, hτ12, hr, hT⟩, ⟨hηp, hηm, hrη⟩, hB1, hB2, hI1, hI1ae, hI2,
      hI2df, hgrid, hce, ⟨hz1, hz2⟩⟩ := theorem2_hypotheses_nonvacuous hN
  have hup := hbound η hcd has hdiss hτ1 hτ12 hr hT hηp hηm hrη hB1 hB2 hI1 hI1ae hI2 hI2df
    hgrid hce hz1 hz2
  simp only [norm_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, Real.sqrt_zero, ciSup_const, mul_zero, add_zero] at hup
  have hlo := sqrt_lower_bound_discretization hN
  linarith

end Theorem2Refutation

end

end

end Papers.arxiv_2107_06330

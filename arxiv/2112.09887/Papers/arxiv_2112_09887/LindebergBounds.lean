module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: González, M., Martín-Chávez, P., del
   Puerto, I, "Diffusion approximation of controlled branching processes using limit theorems
   for random step processes", arXiv:2112.09887, https://arxiv.org/abs/2112.09887, DOI:
   https://doi.org/10.1080/15326349.2022.2066131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09887.LindebergCondition
import Mathlib.Probability.Independence.Integration

/-!
# Pointwise and $L^1$ Bounds for $A_{n+1,k}(z)$, $B_{n+1,k}(z)$, and $G_{n+1,k}(z)$

This module formalizes the pointwise upper bounds on $A_{n+1,k}(z)$, $B_{n+1,k}(z)$, and
$G_{n+1,k}(z)$ via Lemma 2.1, Cauchy–Schwarz, Markov/Chebyshev, and fractional
moment inequalities, together with the resulting $L^1(P)$ and in-probability convergence rates
(`eq:conv1`, `eq:conv2`, `c.1)`, `c.2)`, and `c)`) in Section 3 of González, Martín-Chávez,
and del Puerto (`arXiv:2112.09887`, *Stochastic Models* 39(1), 2023, 232–248) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2112_09887.ControlledBranchingProcess.integral_sq_control_eq`:
  $E[\phi_{n}(z)^2] = \nu^2(z) + \varepsilon(z)^2$.
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.lindebergDiagTerm_le`:
  $A_{n+1,k}(z) \le \varepsilon(z)\,\tau_n(\theta) +
  (\nu^2(z) + \varepsilon(z)^2)\frac{4\sigma^4}{(n+1)^2\theta^2}$ via Lemma 2.1(1).
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.abs_lindebergOffDiagTerm_le`:
  $|B_{n+1,k}(z)| \le \frac{\sqrt{2}\sigma^3}{(n+1)\theta}(\nu^2(z) + \varepsilon(z)^2)^{3/4}$
  via Lemma 2.1(2) and Cauchy–Schwarz.
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.lindebergControlTailTerm_le`:
  $G_{n+1,k}(z) \le \sigma^2 \sqrt{\nu^2(z) + \varepsilon(z)^2} \frac{\sqrt{\nu^2(z)}}{(n+1)\theta}$
  via Cauchy–Schwarz and Chebyshev.
* `Papers.arxiv_2112_09887.IsCriticalCBP.tendsto_expectation_lindebergDiagTerm_sum`:
  equations (15)–(16).
* `Papers.arxiv_2112_09887.IsCriticalCBP.tendsto_expectation_lindebergOffDiagTerm_sum`:
  $L^1(P)$ convergence of $(n+1)^{-2}\sum_{k=1}^{\lfloor (n+1)T \rfloor} |B_{n+1,k}(Z_{k-1})|$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.tendsto_expectation_lindebergControlTailTerm_sum`:
  $L^1(P)$ convergence of $(n+1)^{-2}\sum_{k=1}^{\lfloor (n+1)T \rfloor} G_{n+1,k}(Z_{k-1})$
  (`c.2)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09887`):
* Section 3, substeps `c.1)` and `c.2)`, eqs. (15)–(16):
  all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2112_09887

namespace Papers.arxiv_2112_09887

/-! ### 1. Second moment of control variable and conditioning on $\phi_{k-1}(z)$ -/

namespace ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma measurable_abs_of_measurable {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[m] f) : Measurable[m] (fun ω ↦ |f ω|) :=
  (continuous_abs.measurable : Measurable (abs : ℝ → ℝ)).comp hf

/-- Second moment of the control variable $\phi_n(z)$:
$E[\phi_n(z)^2] = \nu^2(z) + \varepsilon(z)^2$. -/
theorem integral_sq_control_eq (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n z : ℕ) :
    ∫ ω, (cbp.control n z ω : ℝ) ^ 2 ∂P =
      cbp.controlVar z + (cbp.controlMean z) ^ 2 := by
  have hvar := cbp.variance_control_eq n z
  have hae : AEMeasurable (fun ω ↦ (cbp.control n z ω : ℝ)) P :=
    (measurable_from_top.comp (cbp.measurable_control n z)).aemeasurable
  rw [variance_eq_integral hae, cbp.integral_control_eq n z] at hvar
  have hexpand : ∀ ω, ((cbp.control n z ω : ℝ) - cbp.controlMean z) ^ 2 =
      ((cbp.control n z ω : ℝ) ^ 2 -
        2 * cbp.controlMean z * (cbp.control n z ω : ℝ)) + (cbp.controlMean z) ^ 2 := fun _ ↦ by
    ring
  have hint1 : Integrable (fun ω ↦ (cbp.control n z ω : ℝ)) P :=
    (cbp.memLp_control_at n z).integrable one_le_two
  have hint2 : Integrable (fun ω ↦ (cbp.control n z ω : ℝ) ^ 2) P :=
    (cbp.memLp_control_at n z).integrable_sq
  simp_rw [hexpand] at hvar
  rw [integral_add
      (f := fun ω ↦ (cbp.control n z ω : ℝ) ^ 2 - 2 * cbp.controlMean z * (cbp.control n z ω : ℝ))
      (g := fun _ ↦ (cbp.controlMean z) ^ 2)
      (hint2.sub (hint1.const_mul _)) (integrable_const _),
    integral_sub
      (f := fun ω ↦ (cbp.control n z ω : ℝ) ^ 2)
      (g := fun ω ↦ 2 * cbp.controlMean z * (cbp.control n z ω : ℝ))
      hint2 (hint1.const_mul _),
    integral_const_mul, integral_const,
    probReal_univ, one_smul, cbp.integral_control_eq n z] at hvar
  linarith

@[instance_reducible]
private noncomputable def offspringBlockSigma (cbp : ControlledBranchingProcess Ω P) (r : ℕ) :
    MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma cbp.ingredient {i | ∃ j, i = Sum.inl (r, j)}

private lemma measurable_offspring_blockSigma (cbp : ControlledBranchingProcess Ω P) (r j : ℕ) :
    Measurable[cbp.offspringBlockSigma r] (cbp.offspring r j) :=
  TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
    (S := {i | ∃ j', i = Sum.inl (r, j')}) (i := Sum.inl (r, j)) ⟨j, rfl⟩

private lemma measurable_centeredOffspring_blockSigma (cbp : ControlledBranchingProcess Ω P)
    (r j : ℕ) :
    Measurable[cbp.offspringBlockSigma r] (cbp.centeredOffspring r j) :=
  (measurable_from_top.comp (cbp.measurable_offspring_blockSigma r j)).sub measurable_const

private lemma measurable_centeredOffspringSumAt_blockSigma (cbp : ControlledBranchingProcess Ω P)
    (k l : ℕ) :
    Measurable[cbp.offspringBlockSigma (k - 1)] (cbp.centeredOffspringSumAt k l) :=
  Finset.measurable_sum _ fun j _ ↦ cbp.measurable_centeredOffspring_blockSigma (k - 1) j

private lemma indepFun_control_event_of_offspringBlockSigma
    (cbp : ControlledBranchingProcess Ω P)
    (r z l : ℕ) {f : Ω → ℝ} (hf : Measurable[cbp.offspringBlockSigma r] f) :
    IndepFun (Set.indicator {ω | cbp.control r z ω = l} (fun _ ↦ (1 : ℝ))) f P := by
  let S₁ : Set CBPIngredientIdx := {Sum.inr (Sum.inl r)}
  let S₂ : Set CBPIngredientIdx := {i | ∃ j, i = Sum.inl (r, j)}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro i hi1 ⟨j, rfl⟩
    simp [S₁] at hi1
  have hblock : Indep (TauCeti.Probability.blockSigma cbp.ingredient S₁)
      (cbp.offspringBlockSigma r) P :=
    TauCeti.Probability.indep_blockSigma_of_disjoint cbp.iIndep cbp.measurable_ingredient hdisj
  have hctrl_meas : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₁]
      (cbp.control r z) :=
    cbp.measurable_control_blockSigma (S := S₁) rfl z
  have hind_meas : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₁]
      (Set.indicator {ω | cbp.control r z ω = l} (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (hctrl_meas (measurableSet_singleton l))
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hblock hf.comap_le)
    hind_meas.comap_le

private lemma integral_eq_tsum_controlLevel (cbp : ControlledBranchingProcess Ω P)
    (r z : ℕ) {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, f ω ∂P = ∑' l : ℕ, ∫ ω in {ω | cbp.control r z ω = l}, f ω ∂P := by
  let E : ℕ → Set Ω := fun l ↦ {ω | cbp.control r z ω = l}
  have hE_meas : ∀ l, MeasurableSet (E l) := fun l ↦
    (cbp.measurable_control r z) (measurableSet_singleton l)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun l₁ l₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hE_union : (⋃ l, E l) = univ := by ext ω; simp [E]
  rw [← setIntegral_univ, ← hE_union, integral_iUnion hE_meas hE_disj hf.integrableOn]

private lemma integral_control_level_tsum (cbp : ControlledBranchingProcess Ω P)
    (r z : ℕ) (H : ℕ → Ω → ℝ)
    (hH_meas : ∀ l, Measurable[cbp.offspringBlockSigma r] (H l))
    (hH_int : Integrable (fun ω ↦ H (cbp.control r z ω) ω) P) :
    ∫ ω, H (cbp.control r z ω) ω ∂P =
      ∑' l : ℕ, P.real {ω | cbp.control r z ω = l} * ∫ ω, H l ω ∂P := by
  have hE_meas : ∀ l, MeasurableSet {ω | cbp.control r z ω = l} := fun l ↦
    (cbp.measurable_control r z) (measurableSet_singleton l)
  have h_piece : ∀ l,
      ∫ ω in {ω | cbp.control r z ω = l}, H (cbp.control r z ω) ω ∂P =
        P.real {ω | cbp.control r z ω = l} * ∫ ω, H l ω ∂P := by
    intro l
    have hcongr : Set.EqOn (fun ω ↦ H (cbp.control r z ω) ω) (H l)
        {ω | cbp.control r z ω = l} := by
      intro ω (hω : cbp.control r z ω = l); simp [hω]
    rw [setIntegral_congr_fun (hE_meas l) hcongr]
    have hind := cbp.indepFun_control_event_of_offspringBlockSigma r z l (hH_meas l)
    have hmul : ∫ ω, ((Set.indicator {ω | cbp.control r z ω = l} (fun _ ↦ (1 : ℝ))) * H l) ω ∂P =
        ∫ ω in {ω | cbp.control r z ω = l}, H l ω ∂P := by
      rw [← integral_indicator (hE_meas l)]
      congr 1 with ω; simp only [Pi.mul_apply]
      by_cases hω : ω ∈ {ω | cbp.control r z ω = l} <;> simp [hω]
    have hH_amb : Measurable (H l) :=
      (hH_meas l).mono
        (TauCeti.Probability.blockSigma_le (Z := cbp.ingredient) _ fun i _ ↦
          cbp.measurable_ingredient i) le_rfl
    rw [← hmul, IndepFun.integral_mul_eq_mul_integral hind
      (measurable_const.indicator (hE_meas l)).aestronglyMeasurable hH_amb.aestronglyMeasurable,
      integral_indicator (hE_meas l), setIntegral_const, smul_eq_mul, mul_one]
  rw [cbp.integral_eq_tsum_controlLevel r z hH_int]
  simp_rw [h_piece]

private lemma tsum_prob_control_mul_nat_eq (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (r z : ℕ) :
    (∑' l : ℕ, P.real {ω | cbp.control r z ω = l} * (l : ℝ)) = cbp.controlMean z := by
  have hint : Integrable (fun ω ↦ (cbp.control r z ω : ℝ)) P :=
    (cbp.memLp_control_at r z).integrable one_le_two
  have hE_meas : ∀ l, MeasurableSet {ω | cbp.control r z ω = l} := fun l ↦
    (cbp.measurable_control r z) (measurableSet_singleton l)
  have h_piece : ∀ l, ∫ ω in {ω | cbp.control r z ω = l}, (cbp.control r z ω : ℝ) ∂P =
      P.real {ω | cbp.control r z ω = l} * (l : ℝ) := by
    intro l
    have hcongr : Set.EqOn (fun ω ↦ (cbp.control r z ω : ℝ)) (fun _ ↦ (l : ℝ))
        {ω | cbp.control r z ω = l} := fun ω (hω : cbp.control r z ω = l) ↦ by simp [hω]
    rw [setIntegral_congr_fun (hE_meas l) hcongr, setIntegral_const, smul_eq_mul]
  rw [← cbp.integral_control_eq r z, cbp.integral_eq_tsum_controlLevel r z hint]
  simp_rw [h_piece]

private lemma tsum_prob_control_mul_sq_eq (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (r z : ℕ) :
    (∑' l : ℕ, P.real {ω | cbp.control r z ω = l} * (l : ℝ) ^ 2) =
      cbp.controlVar z + (cbp.controlMean z) ^ 2 := by
  have hint : Integrable (fun ω ↦ (cbp.control r z ω : ℝ) ^ 2) P :=
    (cbp.memLp_control_at r z).integrable_sq
  have hE_meas : ∀ l, MeasurableSet {ω | cbp.control r z ω = l} := fun l ↦
    (cbp.measurable_control r z) (measurableSet_singleton l)
  have h_piece : ∀ l,
      ∫ ω in {ω | cbp.control r z ω = l}, (cbp.control r z ω : ℝ) ^ 2 ∂P =
        P.real {ω | cbp.control r z ω = l} * (l : ℝ) ^ 2 := by
    intro l
    have hcongr : Set.EqOn (fun ω ↦ (cbp.control r z ω : ℝ) ^ 2) (fun _ ↦ (l : ℝ) ^ 2)
        {ω | cbp.control r z ω = l} := fun ω (hω : cbp.control r z ω = l) ↦ by simp [hω]
    rw [setIntegral_congr_fun (hE_meas l) hcongr, setIntegral_const, smul_eq_mul]
  rw [← cbp.integral_sq_control_eq r z, cbp.integral_eq_tsum_controlLevel r z hint]
  simp_rw [h_piece]

/-! ### 2. Pointwise bounds on $A_{n+1,k}(z)$, $B_{n+1,k}(z)$, and $G_{n+1,k}(z)$ -/

/-- **Pointwise bound on $A_{n+1,k}(z)$** (Section 3, substep `c.1)`, via Lemma 2.1(1)):
for $k \ge 1$ and $\theta > 0$,
$$A_{n+1,k}(z) \le \varepsilon(z)\,E[(X_{0,0}-m)^2\mathbb{I}_{\{|X_{0,0}-m| > (n+1)\theta/2\}}] +
(\nu^2(z) + \varepsilon(z)^2)\frac{4\sigma^4}{(n+1)^2\theta^2}.$$ -/
theorem lindebergDiagTerm_le (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) (z : ℕ) :
    cbp.lindebergDiagTerm n k θ z ≤
      cbp.controlMean z *
          (∫ ω, (cbp.centeredOffspring 0 0 ω) ^ 2 *
            Set.indicator {ω' | ((n : ℝ) + 1) * θ / 2 < |cbp.centeredOffspring 0 0 ω'|} 1 ω ∂P) +
        (cbp.controlVar z + (cbp.controlMean z) ^ 2) *
          (4 * cbp.offspringVar ^ 2 / (((n : ℝ) + 1) * θ) ^ 2) := by
  let M : ℝ := ((n : ℝ) + 1) * θ
  have hM : 0 < M := by dsimp only [M]; positivity
  let H : ℕ → Ω → ℝ := fun l ω ↦
    (∑ j ∈ Finset.range l, (cbp.centeredOffspring (k - 1) j ω) ^ 2) *
      Set.indicator {ω' | M < |cbp.centeredOffspringSumAt k l ω'|} 1 ω
  have hH_meas : ∀ l, Measurable[cbp.offspringBlockSigma (k - 1)] (H l) := fun l ↦ by
    have hset : MeasurableSet[cbp.offspringBlockSigma (k - 1)]
        {ω' | M < |cbp.centeredOffspringSumAt k l ω'|} :=
      measurableSet_lt measurable_const
        (measurable_abs_of_measurable (cbp.measurable_centeredOffspringSumAt_blockSigma k l))
    exact (Finset.measurable_sum _ fun j _ ↦
      (cbp.measurable_centeredOffspring_blockSigma (k - 1) j).pow_const 2).mul
      (measurable_const.indicator hset)
  have hint : Integrable (fun ω ↦ H (cbp.control (k - 1) z ω) ω) P :=
    integrable_mul_indicator_one (cbp.integrable_sum_sq_centeredOffspring k z)
      (measurableSet_lt measurable_const
        (measurable_abs_of_measurable (cbp.measurable_fixedControlCenteredOffspringSum k z)))
  have h_decomp : cbp.lindebergDiagTerm n k θ z =
      ∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * ∫ ω, H l ω ∂P :=
    cbp.integral_control_level_tsum (k - 1) z H hH_meas hint
  let tailVar : ℝ := ∫ ω, (cbp.centeredOffspring 0 0 ω) ^ 2 *
    Set.indicator {ω' | M / 2 < |cbp.centeredOffspring 0 0 ω'|} 1 ω ∂P
  have h_level_bound : ∀ l : ℕ,
      ∫ ω, H l ω ∂P ≤ (l : ℝ) * tailVar + (l : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / M ^ 2) := by
    intro l
    have hpt_l : ∀ ω, H l ω ≤
        (∑ j ∈ Finset.range l, (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
          Set.indicator {ω' | M / 2 < |cbp.centeredOffspring (k - 1) j ω'|} 1 ω) +
        (∑ j ∈ Finset.range l, ((cbp.offspring (k - 1) j ω : ℝ) - cbp.offspringMean) ^ 2 *
          Set.indicator {ω' | M / 2 < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω) := by
      intro ω
      dsimp only [H]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      change (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
          Set.indicator {ω' | M < |cbp.centeredOffspringSumAt k l ω'|} 1 ω ≤
        (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
          Set.indicator {ω' | M / 2 < |cbp.centeredOffspring (k - 1) j ω'|} 1 ω +
        (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
          Set.indicator {ω' | M / 2 < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      by_cases hM_gt : M < |cbp.centeredOffspringSumAt k l ω|
      · have hsum_split : cbp.centeredOffspringSumAt k l ω =
            cbp.centeredOffspring (k - 1) j ω + cbp.leaveOneOutOffspringSum k l j ω :=
          (Finset.add_sum_erase (Finset.range l) _ hj).symm
        have htri : M < |cbp.centeredOffspring (k - 1) j ω| +
            |cbp.leaveOneOutOffspringSum k l j ω| := by
          rw [hsum_split] at hM_gt
          exact hM_gt.trans_le (abs_add_le _ _)
        have hor : M / 2 < |cbp.centeredOffspring (k - 1) j ω| ∨
            M / 2 < |cbp.leaveOneOutOffspringSum k l j ω| := by
          by_contra! hnot; linarith [hnot.1, hnot.2]
        have hmem0 : ω ∈ {ω' | M < |cbp.centeredOffspringSumAt k l ω'|} := hM_gt
        rw [Set.indicator_of_mem hmem0, Pi.one_apply]
        rcases hor with h1 | h2
        · have hmem1 : ω ∈ {ω' | M / 2 < |cbp.centeredOffspring (k - 1) j ω'|} := h1
          rw [Set.indicator_of_mem hmem1, Pi.one_apply]
          have hnn : (0 : ℝ) ≤ Set.indicator
              {ω' | M / 2 < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω :=
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
          exact le_add_of_nonneg_right hnn
        · have hmem2 : ω ∈ {ω' | M / 2 < |cbp.leaveOneOutOffspringSum k l j ω'|} := h2
          rw [Set.indicator_of_mem hmem2, Pi.one_apply]
          have hnn : (0 : ℝ) ≤ Set.indicator
              {ω' | M / 2 < |cbp.centeredOffspring (k - 1) j ω'|} 1 ω :=
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
          exact le_add_of_nonneg_left hnn
      · rw [Set.indicator_of_notMem hM_gt]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hint1 : Integrable (fun ω ↦ ∑ j ∈ Finset.range l,
        (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
          Set.indicator {ω' | M / 2 < |cbp.centeredOffspring (k - 1) j ω'|} 1 ω) P := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      refine Integrable.mono' ((cbp.memLp_centeredOffspring (k - 1) j).integrable_sq)
        (((cbp.measurable_centeredOffspring (k - 1) j).pow_const 2).mul
          (measurable_const.indicator (measurableSet_lt measurable_const
            (measurable_abs_of_measurable
              (cbp.measurable_centeredOffspring (k - 1) j))))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      by_cases hω : M / 2 < |cbp.centeredOffspring (k - 1) j ω| <;> simp [hω, sq_nonneg]
    have hint2 : Integrable (fun ω ↦ ∑ j ∈ Finset.range l,
        ((cbp.offspring (k - 1) j ω : ℝ) - cbp.offspringMean) ^ 2 *
          Set.indicator {ω' | M / 2 < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω) P := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have hmeas_l : Measurable (cbp.leaveOneOutOffspringSum k l j) :=
        Finset.measurable_sum _ fun j' _ ↦ cbp.measurable_centeredOffspring (k - 1) j'
      refine Integrable.mono' ((cbp.memLp_centeredOffspring (k - 1) j).integrable_sq)
        (((cbp.measurable_centeredOffspring (k - 1) j).pow_const 2).mul
          (measurable_const.indicator
            (measurableSet_lt measurable_const
              (measurable_abs_of_measurable hmeas_l)))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      change (cbp.centeredOffspring (k - 1) j ω) ^ 2 * _ ≤ (cbp.centeredOffspring (k - 1) j ω) ^ 2
      by_cases hω : M / 2 < |cbp.leaveOneOutOffspringSum k l j ω| <;>
        simp [hω, sq_nonneg]
    have hsigma_le : cbp.offspringBlockSigma (k - 1) ≤ mΩ :=
      TauCeti.Probability.blockSigma_le (Z := cbp.ingredient) _ fun i _ ↦
        cbp.measurable_ingredient i
    have hint_H : Integrable (H l) P := by
      refine Integrable.mono' (hint1.add hint2)
        ((hH_meas l).mono hsigma_le le_rfl).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      exact hpt_l ω
    have h_ident : ∀ j : ℕ,
        ∫ ω, (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
          Set.indicator {ω' | M / 2 < |cbp.centeredOffspring (k - 1) j ω'|} 1 ω ∂P = tailVar := by
      intro j
      let φ : ℕ → ℝ := fun x ↦ ((x : ℝ) - cbp.offspringMean) ^ 2 *
        Set.indicator {y : ℝ | M / 2 < |y - cbp.offspringMean|} 1 (x : ℝ)
      have hid : IdentDistrib (cbp.offspring (k - 1) j) (cbp.offspring 0 0) P P :=
        (cbp.identDistrib_offspring (k - 1) j).trans (cbp.identDistrib_offspring 0 0).symm
      exact (hid.comp (measurable_from_top : Measurable φ)).integral_eq
    have h1_eq : ∫ ω, (∑ j ∈ Finset.range l,
        (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
          Set.indicator {ω' | M / 2 < |cbp.centeredOffspring (k - 1) j ω'|} 1 ω) ∂P =
        (l : ℝ) * tailVar := by
      rw [integral_finsetSum _ fun j _ ↦ by
        refine Integrable.mono' ((cbp.memLp_centeredOffspring (k - 1) j).integrable_sq)
          (((cbp.measurable_centeredOffspring (k - 1) j).pow_const 2).mul
            (measurable_const.indicator (measurableSet_lt measurable_const
              (measurable_abs_of_measurable
                (cbp.measurable_centeredOffspring (k - 1) j))))).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
        by_cases hω : M / 2 < |cbp.centeredOffspring (k - 1) j ω| <;> simp [hω, sq_nonneg]]
      simp_rw [h_ident]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2_le : ∫ ω, (∑ j ∈ Finset.range l,
        ((cbp.offspring (k - 1) j ω : ℝ) - cbp.offspringMean) ^ 2 *
          Set.indicator {ω' | M / 2 < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω) ∂P ≤
        (l : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / M ^ 2) := by
      have hlem := cbp.integral_sum_sq_indicator_leaveOneOut_le k l (half_pos hM)
      refine hlem.trans_eq ?_
      field_simp [hM.ne']; ring
    calc ∫ ω, H l ω ∂P
        ≤ ∫ ω, ((∑ j ∈ Finset.range l, (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
            Set.indicator {ω' | M / 2 < |cbp.centeredOffspring (k - 1) j ω'|} 1 ω) +
          (∑ j ∈ Finset.range l, ((cbp.offspring (k - 1) j ω : ℝ) - cbp.offspringMean) ^ 2 *
            Set.indicator {ω' | M / 2 < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω)) ∂P :=
          integral_mono hint_H (hint1.add hint2) hpt_l
      _ = (l : ℝ) * tailVar +
          ∫ ω, (∑ j ∈ Finset.range l, ((cbp.offspring (k - 1) j ω : ℝ) - cbp.offspringMean) ^ 2 *
            Set.indicator {ω' | M / 2 < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω) ∂P := by
          rw [integral_add hint1 hint2, h1_eq]
      _ ≤ (l : ℝ) * tailVar + (l : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / M ^ 2) := by
          gcongr
  have h_summable_pow : ∀ p : ℕ, p ≤ 2 →
      Summable (fun l : ℕ ↦ P.real {ω | cbp.control (k - 1) z ω = l} * (l : ℝ) ^ p) := by
    intro p hp
    have hint_p : Integrable (fun ω ↦ (cbp.control (k - 1) z ω : ℝ) ^ p) P := by
      interval_cases p
      · simp
      · simpa using (cbp.memLp_control_at (k - 1) z).integrable one_le_two
      · exact (cbp.memLp_control_at (k - 1) z).integrable_sq
    let E : ℕ → Set Ω := fun l ↦ {ω | cbp.control (k - 1) z ω = l}
    have hE_meas : ∀ l, MeasurableSet (E l) := fun l ↦
      (cbp.measurable_control (k - 1) z) (measurableSet_singleton l)
    have hE_disj : Pairwise (Function.onFun Disjoint E) := fun l₁ l₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have h_piece : ∀ l,
        ∫ ω in E l, (cbp.control (k - 1) z ω : ℝ) ^ p ∂P = P.real (E l) * (l : ℝ) ^ p := by
      intro l
      have hcongr : Set.EqOn (fun ω ↦ (cbp.control (k - 1) z ω : ℝ) ^ p)
          (fun _ ↦ (l : ℝ) ^ p) (E l) := by
        intro ω hω; simp [E] at hω; simp [hω]
      rw [setIntegral_congr_fun (hE_meas l) hcongr, setIntegral_const, smul_eq_mul]
    have hhas := hasSum_integral_iUnion hE_meas hE_disj hint_p.integrableOn
    simp_rw [h_piece] at hhas
    exact hhas.summable
  have hsum1 : Summable (fun l : ℕ ↦
      P.real {ω | cbp.control (k - 1) z ω = l} * ((l : ℝ) * tailVar)) := by
    simpa [mul_assoc, mul_left_comm] using (h_summable_pow 1 (by omega)).mul_right tailVar
  have hsum2 : Summable (fun l : ℕ ↦
      P.real {ω | cbp.control (k - 1) z ω = l} *
        ((l : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / M ^ 2))) := by
    simpa [mul_assoc] using
      (h_summable_pow 2 le_rfl).mul_right (4 * cbp.offspringVar ^ 2 / M ^ 2)
  have hsum12 : Summable (fun l : ℕ ↦
      P.real {ω | cbp.control (k - 1) z ω = l} *
        ((l : ℝ) * tailVar + (l : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / M ^ 2))) :=
    (hsum1.add hsum2).congr fun l ↦ (mul_add _ _ _).symm
  rw [h_decomp]
  calc ∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * ∫ ω, H l ω ∂P
      ≤ ∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} *
          ((l : ℝ) * tailVar + (l : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / M ^ 2)) :=
        Summable.tsum_le_tsum
          (fun l ↦ mul_le_mul_of_nonneg_left (h_level_bound l) measureReal_nonneg)
          (hsum12.of_nonneg_of_le
            (fun l ↦ mul_nonneg measureReal_nonneg (integral_nonneg fun ω ↦
              mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)))
            (fun l ↦ mul_le_mul_of_nonneg_left (h_level_bound l) measureReal_nonneg))
          hsum12
    _ = (∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * ((l : ℝ) * tailVar)) +
        (∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} *
          ((l : ℝ) ^ 2 * (4 * cbp.offspringVar ^ 2 / M ^ 2))) := by
        simp_rw [mul_add]
        exact Summable.tsum_add hsum1 hsum2
    _ = (∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * (l : ℝ)) * tailVar +
        (∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * (l : ℝ) ^ 2) *
          (4 * cbp.offspringVar ^ 2 / M ^ 2) := by
        simp_rw [← mul_assoc]
        rw [tsum_mul_right, tsum_mul_right]
    _ = cbp.controlMean z * tailVar +
        (cbp.controlVar z + (cbp.controlMean z) ^ 2) *
          (4 * cbp.offspringVar ^ 2 / (((n : ℝ) + 1) * θ) ^ 2) := by
        rw [cbp.tsum_prob_control_mul_nat_eq (k - 1) z,
          cbp.tsum_prob_control_mul_sq_eq (k - 1) z]

/-- **Pointwise bound on $|B_{n+1,k}(z)|$** (Section 3, substep `c.1)`, via Cauchy–Schwarz,
Markov, Lemma 2.1(2), and concave fractional moment inequality):
$$|B_{n+1,k}(z)| \le \frac{\sqrt{2}\sigma^3}{(n+1)\theta}
(\nu^2(z) + \varepsilon(z)^2)^{3/4}.$$ -/
theorem abs_lindebergOffDiagTerm_le (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) (z : ℕ) :
    |cbp.lindebergOffDiagTerm n k θ z| ≤
      (Real.sqrt 2 * cbp.offspringVar * Real.sqrt cbp.offspringVar / (((n : ℝ) + 1) * θ)) *
        (cbp.controlVar z + (cbp.controlMean z) ^ 2) ^ (3 / 4 : ℝ) := by
  let M : ℝ := ((n : ℝ) + 1) * θ
  have hM : 0 < M := by dsimp only [M]; positivity
  let D : ℕ → Ω → ℝ := fun l ω ↦
    ∑ j ∈ Finset.range l, ∑ j' ∈ (Finset.range l).erase j,
      cbp.centeredOffspring (k - 1) j ω * cbp.centeredOffspring (k - 1) j' ω
  let H : ℕ → Ω → ℝ := fun l ω ↦
    D l ω * Set.indicator {ω' | M < |cbp.centeredOffspringSumAt k l ω'|} 1 ω
  have hD_meas : ∀ l, Measurable[cbp.offspringBlockSigma (k - 1)] (D l) := fun l ↦
    Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun j' _ ↦
      (cbp.measurable_centeredOffspring_blockSigma (k - 1) j).mul
        (cbp.measurable_centeredOffspring_blockSigma (k - 1) j')
  have hH_meas : ∀ l, Measurable[cbp.offspringBlockSigma (k - 1)] (H l) := fun l ↦ by
    have hset : MeasurableSet[cbp.offspringBlockSigma (k - 1)]
        {ω' | M < |cbp.centeredOffspringSumAt k l ω'|} :=
      measurableSet_lt measurable_const
        (measurable_abs_of_measurable (cbp.measurable_centeredOffspringSumAt_blockSigma k l))
    exact (hD_meas l).mul (measurable_const.indicator hset)
  have hint : Integrable (fun ω ↦ H (cbp.control (k - 1) z ω) ω) P :=
    integrable_mul_indicator_one (cbp.integrable_offDiag_centeredOffspring k z)
      (measurableSet_lt measurable_const
        (measurable_abs_of_measurable (cbp.measurable_fixedControlCenteredOffspringSum k z)))
  have h_decomp : cbp.lindebergOffDiagTerm n k θ z =
      ∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * ∫ ω, H l ω ∂P :=
    cbp.integral_control_level_tsum (k - 1) z H hH_meas hint
  let C₀ : ℝ := Real.sqrt 2 * cbp.offspringVar * Real.sqrt cbp.offspringVar / M
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) cbp.offspringVar_nonneg) (Real.sqrt_nonneg _))
      hM.le
  have h_level_bound : ∀ l : ℕ, |∫ ω, H l ω ∂P| ≤ C₀ * (l : ℝ) ^ (3 / 2 : ℝ) := by
    intro l
    have hD_meas_amb : Measurable (D l) :=
      Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun j' _ ↦
        (cbp.measurable_centeredOffspring (k - 1) j).mul
          (cbp.measurable_centeredOffspring (k - 1) j')
    have hD_sq_int : Integrable (fun ω ↦ (D l ω) ^ 2) P := by
      have hmem : MemLp (D l) 2 P := by
        refine memLp_finsetSum _ fun j _ ↦ memLp_finsetSum _ fun j' hj' ↦ ?_
        have hne : j ≠ j' := (Finset.mem_erase.mp hj').1.symm
        change MemLp (cbp.centeredOffspring (k - 1) j * cbp.centeredOffspring (k - 1) j') 2 P
        rw [memLp_two_iff_integrable_sq
          ((cbp.measurable_centeredOffspring (k - 1) j).mul
            (cbp.measurable_centeredOffspring (k - 1) j')).aestronglyMeasurable]
        have hind : IndepFun (fun ω ↦ (cbp.centeredOffspring (k - 1) j ω) ^ 2)
            (fun ω ↦ (cbp.centeredOffspring (k - 1) j' ω) ^ 2) P :=
          (cbp.indepFun_centeredOffspring (fun h ↦ hne (Prod.mk.inj h).2)).comp
            (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        have hsq_eq : (fun ω ↦ (cbp.centeredOffspring (k - 1) j ω *
            cbp.centeredOffspring (k - 1) j' ω) ^ 2) =
            (fun ω' ↦ (cbp.centeredOffspring (k - 1) j ω') ^ 2) *
              (fun ω' ↦ (cbp.centeredOffspring (k - 1) j' ω') ^ 2) :=
          funext fun ω ↦ by simp only [Pi.mul_apply]; ring
        dsimp only [Pi.mul_apply]
        rw [hsq_eq]
        exact IndepFun.integrable_mul hind
          ((cbp.memLp_centeredOffspring (k - 1) j).integrable_sq)
          ((cbp.memLp_centeredOffspring (k - 1) j').integrable_sq)
      exact hmem.integrable_sq
    let ind : Ω → ℝ := Set.indicator {ω' | M < |cbp.centeredOffspringSumAt k l ω'|} 1
    have hind_meas : Measurable ind :=
      measurable_const.indicator
        (measurableSet_lt measurable_const
          (measurable_abs_of_measurable (cbp.measurable_centeredOffspringSumAt k l)))
    have hind_sq_eq : ∀ ω, (ind ω) ^ 2 = ind ω := fun ω ↦ by
      dsimp only [ind]
      by_cases hω : M < |cbp.centeredOffspringSumAt k l ω| <;> simp [hω]
    have hind_sq_int : Integrable (fun ω ↦ (ind ω) ^ 2) P := by
      simp_rw [hind_sq_eq]
      exact (integrable_const (1 : ℝ)).indicator
        (measurableSet_lt measurable_const
          (measurable_abs_of_measurable (cbp.measurable_centeredOffspringSumAt k l)))
    have hind_int_le : ∫ ω, (ind ω) ^ 2 ∂P ≤ (l : ℝ) * cbp.offspringVar / M ^ 2 := by
      simp_rw [hind_sq_eq]
      have hset : MeasurableSet {ω' | M < |cbp.centeredOffspringSumAt k l ω'|} :=
        measurableSet_lt measurable_const
          (measurable_abs_of_measurable (cbp.measurable_centeredOffspringSumAt k l))
      rw [integral_indicator hset]
      change ∫ _ in {ω' | M < |cbp.centeredOffspringSumAt k l ω'|}, (1 : ℝ) ∂P ≤ _
      rw [setIntegral_const, smul_eq_mul, mul_one]
      have hsub : {ω' | M < |cbp.centeredOffspringSumAt k l ω'|} ⊆
          {ω' | M ^ 2 ≤ (cbp.centeredOffspringSumAt k l ω') ^ 2} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        nlinarith [abs_nonneg (cbp.centeredOffspringSumAt k l ω),
          sq_abs (cbp.centeredOffspringSumAt k l ω)]
      have hmark := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (cbp.memLp_centeredOffspringSumAt k l).integrable_sq (M ^ 2)
      rw [cbp.integral_sq_centeredOffspringSumAt k l] at hmark
      exact (le_div_iff₀' (sq_pos_of_pos hM)).mpr
        ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg M)).trans hmark)
    have hD_sq_le : ∫ ω, (D l ω) ^ 2 ∂P ≤ 2 * (l : ℝ) ^ 2 * cbp.offspringVar ^ 2 := by
      rcases eq_or_ne l 0 with rfl | hl0
      · simp [D]
      · have hl1_nat : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
        have hD_prod : ∀ ω, D l ω =
            ∑ p ∈ Finset.range l ×ˢ Finset.range l with p.1 ≠ p.2,
              ((cbp.offspring (k - 1) p.1 ω : ℝ) - cbp.offspringMean) *
                ((cbp.offspring (k - 1) p.2 ω : ℝ) - cbp.offspringMean) := fun ω ↦ by
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext j'
          simp [Finset.mem_erase, ne_comm, and_comm]
        simp_rw [hD_prod]
        rw [cbp.integral_sq_offDiagOffspringSum_eq k l hl1_nat]
        have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl1_nat
        have hsub : ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) := by
          rw [Nat.cast_sub hl1_nat]; linarith
        nlinarith [sq_nonneg cbp.offspringVar]
    have hcs := integral_abs_mul_le_sqrt_mul_sqrt
      (by positivity : 0 ≤ 2 * (l : ℝ) ^ 2 * cbp.offspringVar ^ 2)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) cbp.offspringVar_nonneg) (sq_nonneg _))
      hD_meas_amb hind_meas hD_sq_int hind_sq_int hD_sq_le hind_int_le
    have hsqrt_prod :
        Real.sqrt (2 * (l : ℝ) ^ 2 * cbp.offspringVar ^ 2) *
          Real.sqrt ((l : ℝ) * cbp.offspringVar / M ^ 2) =
        C₀ * (l : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (Nat.cast_nonneg l), Real.sqrt_sq cbp.offspringVar_nonneg,
        Real.sqrt_div (mul_nonneg (Nat.cast_nonneg l) cbp.offspringVar_nonneg),
        Real.sqrt_mul (Nat.cast_nonneg l),
        Real.sqrt_sq hM.le]
      have hl32 : (l : ℝ) * Real.sqrt (l : ℝ) = (l : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg l) (by norm_num)]
        congr 1; norm_num
      dsimp only [C₀]
      calc Real.sqrt 2 * (l : ℝ) * cbp.offspringVar *
            (Real.sqrt (l : ℝ) * Real.sqrt cbp.offspringVar / M)
          = (Real.sqrt 2 * cbp.offspringVar * Real.sqrt cbp.offspringVar / M) *
              ((l : ℝ) * Real.sqrt (l : ℝ)) := by ring
        _ = (Real.sqrt 2 * cbp.offspringVar * Real.sqrt cbp.offspringVar / M) *
              (l : ℝ) ^ (3 / 2 : ℝ) := by rw [hl32]
    calc |∫ ω, H l ω ∂P|
        ≤ ∫ ω, |D l ω * ind ω| ∂P := abs_integral_le_integral_abs
      _ ≤ Real.sqrt (2 * (l : ℝ) ^ 2 * cbp.offspringVar ^ 2) *
            Real.sqrt ((l : ℝ) * cbp.offspringVar / M ^ 2) := hcs
      _ = C₀ * (l : ℝ) ^ (3 / 2 : ℝ) := hsqrt_prod
  have hsum_32 : Summable (fun l : ℕ ↦
      P.real {ω | cbp.control (k - 1) z ω = l} * (l : ℝ) ^ (3 / 2 : ℝ)) := by
    have hint_32 : Integrable (fun ω ↦ ((cbp.control (k - 1) z ω : ℝ) ^ 2) ^ (3 / 4 : ℝ)) P :=
      (integral_rpow_le_rpow_integral
        ((measurable_from_top.comp (cbp.measurable_control (k - 1) z)).pow_const 2)
        (fun _ ↦ sq_nonneg _) (cbp.memLp_control_at (k - 1) z).integrable_sq
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).1
    let E : ℕ → Set Ω := fun l ↦ {ω | cbp.control (k - 1) z ω = l}
    have hE_meas : ∀ l, MeasurableSet (E l) := fun l ↦
      (cbp.measurable_control (k - 1) z) (measurableSet_singleton l)
    have hE_disj : Pairwise (Function.onFun Disjoint E) := fun l₁ l₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have h_piece : ∀ l,
        ∫ ω in E l, ((cbp.control (k - 1) z ω : ℝ) ^ 2) ^ (3 / 4 : ℝ) ∂P =
          P.real (E l) * (l : ℝ) ^ (3 / 2 : ℝ) := by
      intro l
      have hpow : ((l : ℝ) ^ 2) ^ (3 / 4 : ℝ) = (l : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (l : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg l)]
        congr 1; norm_num
      have hcongr : Set.EqOn (fun ω ↦ ((cbp.control (k - 1) z ω : ℝ) ^ 2) ^ (3 / 4 : ℝ))
          (fun _ ↦ (l : ℝ) ^ (3 / 2 : ℝ)) (E l) := by
        intro ω hω; simp [E] at hω; simp [hω, hpow]
      rw [setIntegral_congr_fun (hE_meas l) hcongr, setIntegral_const, smul_eq_mul]
    have hhas := hasSum_integral_iUnion hE_meas hE_disj hint_32.integrableOn
    simp_rw [h_piece] at hhas
    exact hhas.summable
  have htsum_32_le :
      (∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * (l : ℝ) ^ (3 / 2 : ℝ)) ≤
        (cbp.controlVar z + (cbp.controlMean z) ^ 2) ^ (3 / 4 : ℝ) := by
    have hfrac := (integral_rpow_le_rpow_integral
      ((measurable_from_top.comp (cbp.measurable_control (k - 1) z)).pow_const 2)
      (fun _ ↦ sq_nonneg _) (cbp.memLp_control_at (k - 1) z).integrable_sq
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).2
    let E : ℕ → Set Ω := fun l ↦ {ω | cbp.control (k - 1) z ω = l}
    have hE_meas : ∀ l, MeasurableSet (E l) := fun l ↦
      (cbp.measurable_control (k - 1) z) (measurableSet_singleton l)
    have hE_disj : Pairwise (Function.onFun Disjoint E) := fun l₁ l₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hE_union : (⋃ l, E l) = univ := by ext ω; simp [E]
    have h_piece : ∀ l,
        ∫ ω in E l, ((cbp.control (k - 1) z ω : ℝ) ^ 2) ^ (3 / 4 : ℝ) ∂P =
          P.real (E l) * (l : ℝ) ^ (3 / 2 : ℝ) := by
      intro l
      have hpow : ((l : ℝ) ^ 2) ^ (3 / 4 : ℝ) = (l : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (l : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg l)]
        congr 1; norm_num
      have hcongr : Set.EqOn (fun ω ↦ ((cbp.control (k - 1) z ω : ℝ) ^ 2) ^ (3 / 4 : ℝ))
          (fun _ ↦ (l : ℝ) ^ (3 / 2 : ℝ)) (E l) := by
        intro ω hω; simp [E] at hω; simp [hω, hpow]
      rw [setIntegral_congr_fun (hE_meas l) hcongr, setIntegral_const, smul_eq_mul]
    rw [← cbp.integral_sq_control_eq (k - 1) z]
    have hsum_frac := hasSum_integral_iUnion hE_meas hE_disj
      (integral_rpow_le_rpow_integral
        ((measurable_from_top.comp (cbp.measurable_control (k - 1) z)).pow_const 2)
        (fun _ ↦ sq_nonneg _) (cbp.memLp_control_at (k - 1) z).integrable_sq
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).1.integrableOn
    rw [hE_union, setIntegral_univ] at hsum_frac
    have hsum_piece : HasSum
        (fun l : ℕ ↦ P.real {ω | cbp.control (k - 1) z ω = l} * (l : ℝ) ^ (3 / 2 : ℝ)) _ :=
      hsum_frac.congr_fun fun l ↦ (h_piece l).symm
    rw [← hsum_piece.tsum_eq] at hfrac
    exact hfrac
  rw [h_decomp]
  have hsum_maj : Summable (fun l : ℕ ↦
      P.real {ω | cbp.control (k - 1) z ω = l} * (C₀ * (l : ℝ) ^ (3 / 2 : ℝ))) := by
    simpa [mul_assoc, mul_left_comm] using hsum_32.mul_left C₀
  have hsum_abs : Summable (fun l : ℕ ↦
      ‖P.real {ω | cbp.control (k - 1) z ω = l} * ∫ ω, H l ω ∂P‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hsum_maj
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (h_level_bound l) measureReal_nonneg
  have hpull : ∀ l : ℕ,
      P.real {ω | cbp.control (k - 1) z ω = l} * (C₀ * (l : ℝ) ^ (3 / 2 : ℝ)) =
        C₀ * (P.real {ω | cbp.control (k - 1) z ω = l} * (l : ℝ) ^ (3 / 2 : ℝ)) := fun _ ↦ by
    ring
  calc |∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * ∫ ω, H l ω ∂P|
      ≤ ∑' l : ℕ, ‖P.real {ω | cbp.control (k - 1) z ω = l} * ∫ ω, H l ω ∂P‖ :=
        norm_tsum_le_tsum_norm hsum_abs
    _ ≤ ∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * (C₀ * (l : ℝ) ^ (3 / 2 : ℝ)) :=
        Summable.tsum_le_tsum (fun l ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_left (h_level_bound l) measureReal_nonneg)
          hsum_abs hsum_maj
    _ = C₀ * ∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * (l : ℝ) ^ (3 / 2 : ℝ) := by
        simp_rw [hpull]
        exact tsum_mul_left
    _ ≤ C₀ * (cbp.controlVar z + (cbp.controlMean z) ^ 2) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left htsum_32_le hC₀_nn

/-- **Pointwise bound on $G_{n+1,k}(z)$** (Section 3, substep `c.2)`, via Cauchy–Schwarz and
Chebyshev):
$$G_{n+1,k}(z) \le \sigma^2 \sqrt{\nu^2(z) + \varepsilon(z)^2}
\frac{\sqrt{\nu^2(z)}}{(n+1)\theta}.$$ -/
theorem lindebergControlTailTerm_le (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n k : ℕ) {θ : ℝ} (hθ : 0 < θ) (z : ℕ) :
    cbp.lindebergControlTailTerm n k θ z ≤
      cbp.offspringVar * Real.sqrt (cbp.controlVar z + (cbp.controlMean z) ^ 2) *
        (Real.sqrt (cbp.controlVar z) / (((n : ℝ) + 1) * θ)) := by
  let M : ℝ := ((n : ℝ) + 1) * θ
  have hM : 0 < M := by dsimp only [M]; positivity
  let H : ℕ → Ω → ℝ := fun l ω ↦
    (cbp.centeredOffspringSumAt k l ω) ^ 2 *
      (if M < |(l : ℝ) - cbp.controlMean z| then (1 : ℝ) else 0)
  have hH_meas : ∀ l, Measurable[cbp.offspringBlockSigma (k - 1)] (H l) := fun l ↦
    ((cbp.measurable_centeredOffspringSumAt_blockSigma k l).pow_const 2).mul measurable_const
  have hint : Integrable (fun ω ↦
      (cbp.fixedControlCenteredOffspringSum k z ω) ^ 2 *
      Set.indicator {ω' | ((n : ℝ) + 1) * θ <
        |(cbp.control (k - 1) z ω' : ℝ) - cbp.controlMean z|} 1 ω) P :=
    integrable_mul_indicator_one (cbp.integrable_sq_fixedControlCenteredOffspringSum k z)
      (measurableSet_lt measurable_const
        (measurable_abs_of_measurable
          ((measurable_from_top.comp (cbp.measurable_control (k - 1) z)).sub measurable_const)))
  have hint_H : Integrable (fun ω ↦ H (cbp.control (k - 1) z ω) ω) P := by
    refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [H]
    rw [fixedControlCenteredOffspringSum_def]
    by_cases hω : M < |(cbp.control (k - 1) z ω : ℝ) - cbp.controlMean z| <;> simp [M, hω]
  have h_eq1 : cbp.lindebergControlTailTerm n k θ z =
      ∫ ω, H (cbp.control (k - 1) z ω) ω ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [H]
    rw [fixedControlCenteredOffspringSum_def]
    by_cases hω : M < |(cbp.control (k - 1) z ω : ℝ) - cbp.controlMean z| <;> simp [M, hω]
  have h_decomp := cbp.integral_control_level_tsum (k - 1) z H hH_meas hint_H
  have hH_int : ∀ l, ∫ ω, H l ω ∂P =
      cbp.offspringVar *
        ((l : ℝ) * (if M < |(l : ℝ) - cbp.controlMean z| then (1 : ℝ) else 0)) := by
    intro l
    dsimp only [H]
    rw [integral_mul_const, cbp.integral_sq_centeredOffspringSumAt k l]
    ring
  let g : Ω → ℝ := fun ω ↦ (cbp.control (k - 1) z ω : ℝ) *
    Set.indicator {ω' | M < |(cbp.control (k - 1) z ω' : ℝ) - cbp.controlMean z|} 1 ω
  have hg_int : Integrable g P := by
    refine Integrable.mono' ((cbp.memLp_control_at (k - 1) z).integrable one_le_two)
      ((measurable_from_top.comp (cbp.measurable_control (k - 1) z)).mul
        (measurable_const.indicator (measurableSet_lt measurable_const
          (measurable_abs_of_measurable
            ((measurable_from_top.comp (cbp.measurable_control (k - 1) z)).sub
              measurable_const))))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
    by_cases hω : M < |(cbp.control (k - 1) z ω : ℝ) - cbp.controlMean z| <;> simp [hω]
  have hE_meas : ∀ l, MeasurableSet {ω | cbp.control (k - 1) z ω = l} := fun l ↦
    (cbp.measurable_control (k - 1) z) (measurableSet_singleton l)
  have h_piece_g : ∀ l, ∫ ω in {ω | cbp.control (k - 1) z ω = l}, g ω ∂P =
      P.real {ω | cbp.control (k - 1) z ω = l} *
        ((l : ℝ) * (if M < |(l : ℝ) - cbp.controlMean z| then (1 : ℝ) else 0)) := by
    intro l
    have hcongr : Set.EqOn g (fun _ ↦
        (l : ℝ) * (if M < |(l : ℝ) - cbp.controlMean z| then (1 : ℝ) else 0))
        {ω | cbp.control (k - 1) z ω = l} := by
      intro ω (hω : cbp.control (k - 1) z ω = l)
      dsimp only [g]
      by_cases hl : M < |(l : ℝ) - cbp.controlMean z| <;> simp [hω, hl]
    rw [setIntegral_congr_fun (hE_meas l) hcongr, setIntegral_const, smul_eq_mul]
  have hg_tsum : ∫ ω, g ω ∂P =
      ∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} *
        ((l : ℝ) * (if M < |(l : ℝ) - cbp.controlMean z| then (1 : ℝ) else 0)) := by
    rw [cbp.integral_eq_tsum_controlLevel (k - 1) z hg_int]
    simp_rw [h_piece_g]
  have hpull_H : ∀ l : ℕ,
      P.real {ω | cbp.control (k - 1) z ω = l} *
        (cbp.offspringVar *
          ((l : ℝ) * (if M < |(l : ℝ) - cbp.controlMean z| then (1 : ℝ) else 0))) =
      cbp.offspringVar *
        (P.real {ω | cbp.control (k - 1) z ω = l} *
          ((l : ℝ) * (if M < |(l : ℝ) - cbp.controlMean z| then (1 : ℝ) else 0))) :=
    fun _ ↦ by ring
  have h_tsum_H : (∑' l : ℕ, P.real {ω | cbp.control (k - 1) z ω = l} * ∫ ω, H l ω ∂P) =
      cbp.offspringVar * ∫ ω, g ω ∂P := by
    simp_rw [hH_int, hpull_H]
    rw [tsum_mul_left, ← hg_tsum]
  let ind : Ω → ℝ :=
    Set.indicator {ω' | M < |(cbp.control (k - 1) z ω' : ℝ) - cbp.controlMean z|} 1
  have hind_meas : Measurable ind :=
    measurable_const.indicator (measurableSet_lt measurable_const
      (measurable_abs_of_measurable
        ((measurable_from_top.comp (cbp.measurable_control (k - 1) z)).sub measurable_const)))
  have hind_sq_eq : ∀ ω, (ind ω) ^ 2 = ind ω := fun ω ↦ by
    dsimp only [ind]
    by_cases hω : M < |(cbp.control (k - 1) z ω : ℝ) - cbp.controlMean z| <;> simp [hω]
  have hind_sq_int : Integrable (fun ω ↦ (ind ω) ^ 2) P := by
    simp_rw [hind_sq_eq]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const
      (measurable_abs_of_measurable
        ((measurable_from_top.comp (cbp.measurable_control (k - 1) z)).sub measurable_const)))
  have hind_int_le : ∫ ω, (ind ω) ^ 2 ∂P ≤ cbp.controlVar z / M ^ 2 := by
    simp_rw [hind_sq_eq]
    have hset : MeasurableSet {ω' | M < |(cbp.control (k - 1) z ω' : ℝ) - cbp.controlMean z|} :=
      measurableSet_lt measurable_const
        (measurable_abs_of_measurable
          ((measurable_from_top.comp (cbp.measurable_control (k - 1) z)).sub measurable_const))
    rw [integral_indicator hset]
    change ∫ _ in {ω' | M < |(cbp.control (k - 1) z ω' : ℝ) - cbp.controlMean z|}, (1 : ℝ) ∂P ≤ _
    rw [setIntegral_const, smul_eq_mul, mul_one]
    have hsub : {ω' | M < |(cbp.control (k - 1) z ω' : ℝ) - cbp.controlMean z|} ⊆
        {ω' | M ^ 2 ≤ ((cbp.control (k - 1) z ω' : ℝ) - cbp.controlMean z) ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      nlinarith [abs_nonneg ((cbp.control (k - 1) z ω : ℝ) - cbp.controlMean z),
        sq_abs ((cbp.control (k - 1) z ω : ℝ) - cbp.controlMean z)]
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((cbp.memLp_control_at (k - 1) z).sub (memLp_const (cbp.controlMean z))).integrable_sq (M ^ 2)
    have hvar_eq : ∫ ω, ((cbp.control (k - 1) z ω : ℝ) - cbp.controlMean z) ^ 2 ∂P =
        cbp.controlVar z := by
      have hvar := cbp.variance_control_eq (k - 1) z
      have hae : AEMeasurable (fun ω ↦ (cbp.control (k - 1) z ω : ℝ)) P :=
        (measurable_from_top.comp (cbp.measurable_control (k - 1) z)).aemeasurable
      rw [variance_eq_integral hae, cbp.integral_control_eq (k - 1) z] at hvar
      exact hvar
    dsimp only [Pi.sub_apply] at hmark
    rw [hvar_eq] at hmark
    exact (le_div_iff₀' (sq_pos_of_pos hM)).mpr
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg M)).trans hmark)
  have hg_le_cs : ∫ ω, g ω ∂P ≤
      Real.sqrt (cbp.controlVar z + (cbp.controlMean z) ^ 2) *
        (Real.sqrt (cbp.controlVar z) / M) := by
    have h_abs : ∫ ω, g ω ∂P ≤
        ∫ ω, |(cbp.control (k - 1) z ω : ℝ) * ind ω| ∂P :=
      integral_mono hg_int hg_int.abs (fun ω ↦ le_abs_self _)
    have hcs := h_abs.trans (integral_abs_mul_le_sqrt_mul_sqrt
      (add_nonneg (cbp.controlVar_nonneg z) (sq_nonneg _))
      (div_nonneg (cbp.controlVar_nonneg z) (sq_nonneg M))
      (measurable_from_top.comp (cbp.measurable_control (k - 1) z))
      hind_meas (cbp.memLp_control_at (k - 1) z).integrable_sq hind_sq_int
      (le_of_eq (cbp.integral_sq_control_eq (k - 1) z)) hind_int_le)
    rwa [Real.sqrt_div (cbp.controlVar_nonneg z), Real.sqrt_sq hM.le] at hcs
  rw [h_eq1, h_decomp, h_tsum_H]
  calc cbp.offspringVar * ∫ ω, g ω ∂P
      ≤ cbp.offspringVar * (Real.sqrt (cbp.controlVar z + (cbp.controlMean z) ^ 2) *
          (Real.sqrt (cbp.controlVar z) / M)) :=
        mul_le_mul_of_nonneg_left hg_le_cs cbp.offspringVar_nonneg
    _ = cbp.offspringVar * Real.sqrt (cbp.controlVar z + (cbp.controlMean z) ^ 2) *
          (Real.sqrt (cbp.controlVar z) / (((n : ℝ) + 1) * θ)) := by ring

end ControlledBranchingProcess

end Papers.arxiv_2112_09887

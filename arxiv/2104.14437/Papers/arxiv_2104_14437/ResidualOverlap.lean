module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamol Pender, Sergio Palomo, "Overlap Times
   in the Infinite Server Queue", arXiv:2104.14437v1, https://arxiv.org/abs/2104.14437v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14437.Defs
public import Papers.arxiv_2104_14437.PointProcessBridge
public import TauCeti.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Residual Overlap Process, Moments, and Conditional Distributions

Formalization of Section 4 ("Residual Overlap Time") of Sergio Palomo and Jamol Pender,
*Overlap Times in the Infinite Server Queue* (`arXiv:2104.14437`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_14437.residualOverlapCount_sum_dirac`,
  `Papers.arxiv_2104_14437.exists_ordered_points_residualOverlapCount`: finite-configuration
  representation of the residual overlap count $O(t, \delta)$.
* `Papers.arxiv_2104_14437.integral_residualOverlapCount`,
  `Papers.arxiv_2104_14437.variance_residualOverlapCount`,
  `Papers.arxiv_2104_14437.not_source_variance_residualOverlapCount`: mean and variance of
  $O(t, \delta)$ (Theorem 4.1, Eqs. (98)–(99)) together with a counterexample showing the missing
  covariance term in the source variance expression.
* `Papers.arxiv_2104_14437.measureReal_arrivalsDuringResidualWindow_pos`,
  `Papers.arxiv_2104_14437.measureReal_arrivalsDuringResidualWindow_zero`: distribution of
  $N((\mathcal{S} - \delta)^+)$ for general service laws (Proposition 4.2).
* `Papers.arxiv_2104_14437.measureReal_arrivalsDuringResidualWindow_exp_pos`,
  `Papers.arxiv_2104_14437.measureReal_arrivalsDuringResidualWindow_exp_zero`: closed-form
  distribution of $N((\mathcal{S} - \delta)^+)$ for exponential service times (Corollary 4.3).
* `Papers.arxiv_2104_14437.measureReal_arrivalsDuringResidual_exp_pos`,
  `Papers.arxiv_2104_14437.measureReal_arrivalsDuringResidual_exp_zero`,
  `Papers.arxiv_2104_14437.not_source_arrivalsDuringResidual_exp_zero`: distribution of
  $Z(t, \delta)$ under exponential tagged service times (Proposition 4.4, unnumbered PMF display
  at `main.tex` lines 836–837) and counterexample at $k = 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_14437

open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Finite-Configuration Representation of $O(t, \delta)$ (Eq. (50)) -/

private lemma natFloor_sum_dirac_apply {m : ℕ} (x : Fin m → ℝ × ℝ) (B : Set (ℝ × ℝ))
    [DecidablePred fun j : Fin m ↦ x j ∈ B] :
    ⌊((∑ j : Fin m, Measure.dirac (x j)) B).toNNReal⌋₊ =
      (Finset.univ.filter fun j : Fin m ↦ x j ∈ B).card := by
  have hsum_apply : ∀ s : Finset (Fin m), (∑ j ∈ s, Measure.dirac (x j)) B =
      ∑ j ∈ s, (Measure.dirac (x j)) B := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsum : (∑ j : Fin m, Measure.dirac (x j)) B =
      ((Finset.univ.filter fun j : Fin m ↦ x j ∈ B).card : ℝ≥0∞) := by
    rw [hsum_apply]
    simp only [Measure.dirac_apply, indicator_apply, Pi.one_apply, Finset.sum_boole]
  rw [hsum, ENNReal.toNNReal_natCast, Nat.floor_natCast]

/-- Finite point-configuration representation of the residual overlap count $O(t, \delta)$
for any finite sum of Dirac masses $\mu = \sum_j \delta_{(A_j, S_j)}$ (Eq. (50)). -/
theorem residualOverlapCount_sum_dirac {m : ℕ} (x : Fin m → ℝ × ℝ) (t δ S_tag : ℝ) :
    residualOverlapCount (∑ j : Fin m, Measure.dirac (x j)) t δ S_tag =
      (Finset.univ.filter fun j : Fin m ↦
        t < (x j).1 ∧ (x j).1 ≤ t + max (S_tag - δ) 0 ∧ δ ≤ (x j).2).card +
      if δ ≤ S_tag then
        (Finset.univ.filter fun j : Fin m ↦
          0 < (x j).1 ∧ (x j).1 ≤ t ∧ δ ≤ max ((x j).1 + (x j).2 - t) 0).card
      else 0 := by
  classical
  rw [residualOverlapCount_def, arrivalsDuringResidual_def, residualQueueLength_def,
    natFloor_sum_dirac_apply, natFloor_sum_dirac_apply]
  congr 1
  congr 2
  ext j
  simp [mem_prod, mem_Ioc, mem_Ici, and_assoc]

/-- Ordered finite-configuration representation of $O(t, \delta)$ on any finite integer-valued
marked point measure $\mu$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_ordered_points_residualOverlapCount (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (hint : μ.IsIntegerValued) (t δ S_tag : ℝ) :
    ∃ x : Fin ⌊(μ univ).toNNReal⌋₊ → ℝ × ℝ,
      Monotone (fun j ↦ (x j).1) ∧
      μ = ∑ j : Fin ⌊(μ univ).toNNReal⌋₊, Measure.dirac (x j) ∧
      residualOverlapCount μ t δ S_tag =
        (Finset.univ.filter fun j ↦
          t < (x j).1 ∧ (x j).1 ≤ t + max (S_tag - δ) 0 ∧ δ ≤ (x j).2).card +
        if δ ≤ S_tag then
          (Finset.univ.filter fun j ↦
            0 < (x j).1 ∧ (x j).1 ≤ t ∧ δ ≤ max ((x j).1 + (x j).2 - t) 0).card
        else 0 := by
  obtain ⟨x, hmono, hμ⟩ := exists_ordered_points_of_finite_integer μ hint
  refine ⟨x, hmono, hμ, ?_⟩
  conv_lhs => rw [hμ]
  exact residualOverlapCount_sum_dirac x t δ S_tag

/-! ### Mean and Variance of $O(t, \delta)$ (Theorem 4.1) -/

private lemma arrivalIntensity_const_Ioc_Ici {lam : ℝ} (hlam : 0 ≤ lam) (G : Measure ℝ)
    [IsProbabilityMeasure G] (t δ s : ℝ) :
    arrivalIntensity (fun _ ↦ lam) G (Ioc t (t + max (s - δ) 0) ×ˢ Ici δ) =
      ENNReal.ofReal (lam * max (s - δ) 0 * G.real (Ici δ)) := by
  rw [arrivalIntensity_def,
    prod_withDensity_Ioc_prod (fun _ ↦ hlam)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) G (Ici δ),
    setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le (le_add_of_nonneg_right (le_max_right _ _)),
    add_sub_cancel_left, measureReal_def]
  conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top G (Ici δ))]
  rw [← ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) hlam)]
  congr 1; ring

private lemma residualQueue_integral_nonneg {lam t δ : ℝ} (hlam : 0 ≤ lam) (G : Measure ℝ) :
    0 ≤ lam * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u)) :=
  mul_nonneg hlam (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg)

private lemma memLp_residualOverlap_rate {lam δ mQ : ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] (hmem : MemLp (fun s ↦ max (s - δ) 0) 2 G) :
    MemLp (fun s ↦ lam * max (s - δ) 0 * G.real (Ici δ) + if δ ≤ s then mQ else 0) 2 G := by
  have h1 : MemLp (fun s ↦ lam * max (s - δ) 0 * G.real (Ici δ)) 2 G := by
    simpa only [mul_assoc, mul_comm (G.real (Ici δ))] using
      hmem.const_mul (lam * G.real (Ici δ))
  have hm : Measurable fun s : ℝ ↦ if δ ≤ s then mQ else 0 := by
    have heq : (fun s : ℝ ↦ if δ ≤ s then mQ else 0) = (Ici δ).indicator (fun _ ↦ mQ) := by
      ext s; simp [indicator_apply, mem_Ici]
    rw [heq]
    exact measurable_const.indicator measurableSet_Ici
  have h2 : MemLp (fun s ↦ if δ ≤ s then mQ else 0) 2 G :=
    MemLp.of_bound hm.aestronglyMeasurable |mQ| (ae_of_all _ fun s ↦ by split_ifs <;> simp)
  exact h1.add h2

private lemma integral_residualOverlap_rate {lam δ mQ : ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] (hmem : MemLp (fun s ↦ max (s - δ) 0) 2 G) :
    (∫ s, (lam * max (s - δ) 0 * G.real (Ici δ) + if δ ≤ s then mQ else 0) ∂G) =
      lam * (∫ s, max (s - δ) 0 ∂G) * G.real (Ici δ) + G.real (Ici δ) * mQ := by
  have hintX : Integrable (fun s ↦ max (s - δ) 0) G := hmem.integrable one_le_two
  have hint1 : Integrable (fun s ↦ lam * max (s - δ) 0 * G.real (Ici δ)) G := by
    simpa only [mul_assoc, mul_comm (G.real (Ici δ))] using
      hintX.const_mul (lam * G.real (Ici δ))
  have hind_eq : (fun s : ℝ ↦ if δ ≤ s then mQ else 0) = (Ici δ).indicator (fun _ ↦ mQ) := by
    ext s; simp [indicator_apply, mem_Ici]
  have hint2 : Integrable (fun s ↦ if δ ≤ s then mQ else 0) G := by
    rw [hind_eq]; exact (integrable_const mQ).indicator measurableSet_Ici
  rw [integral_add hint1 hint2]
  have hI1 : (∫ s, lam * max (s - δ) 0 * G.real (Ici δ) ∂G) =
      lam * (∫ s, max (s - δ) 0 ∂G) * G.real (Ici δ) := by
    have hrew : (fun s ↦ lam * max (s - δ) 0 * G.real (Ici δ)) =
        fun s ↦ (lam * G.real (Ici δ)) * max (s - δ) 0 := by ext s; ring
    rw [hrew, integral_const_mul]; ring
  have hI2 : (∫ s, (if δ ≤ s then mQ else 0) ∂G) = G.real (Ici δ) * mQ := by
    rw [hind_eq, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]
  rw [hI1, hI2]

private lemma variance_residualOverlap_rate {lam δ mQ : ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] (hmem : MemLp (fun s ↦ max (s - δ) 0) 2 G) :
    variance (fun s ↦ lam * max (s - δ) 0 * G.real (Ici δ) + if δ ≤ s then mQ else 0) G =
      lam ^ 2 * G.real (Ici δ) ^ 2 * variance (fun s ↦ max (s - δ) 0) G +
        mQ ^ 2 * G.real (Ici δ) * (1 - G.real (Ici δ)) +
        2 * lam * G.real (Ici δ) * mQ * (∫ s, max (s - δ) 0 ∂G) * (1 - G.real (Ici δ)) := by
  let gBar := G.real (Ici δ)
  let mEx := ∫ s, max (s - δ) 0 ∂G
  let vEx := variance (fun s ↦ max (s - δ) 0) G
  let X : ℝ → ℝ := fun s ↦ max (s - δ) 0
  let I : ℝ → ℝ := (Ici δ).indicator (fun _ ↦ (1 : ℝ))
  let Z : ℝ → ℝ := fun s ↦ lam * X s * gBar + if δ ≤ s then mQ else 0
  have hZ_eq : Z = fun s ↦ (lam * gBar) * X s + mQ * I s := by
    ext s
    dsimp [Z, X, I]
    rw [indicator_apply]
    split_ifs with h1 h2 h2
    · simp; ring
    · exact absurd (mem_Ici.mpr h1) h2
    · exact absurd (mem_Ici.mp h2) h1
    · simp; ring
  have hZ_mem : MemLp Z 2 G := memLp_residualOverlap_rate hmem
  have hintX : Integrable X G := hmem.integrable one_le_two
  have hintX2 : Integrable (fun s ↦ X s ^ 2) G :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hintI : Integrable I G := (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hI_int : (∫ s, I s ∂G) = gBar := by
    dsimp [I, gBar]
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  have hZ_sq : (fun s ↦ Z s ^ 2) = fun s ↦
      (lam * gBar) ^ 2 * X s ^ 2 + (2 * (lam * gBar) * mQ * X s + mQ ^ 2 * I s) := by
    ext s
    rw [hZ_eq]
    dsimp [X, I]
    rw [indicator_apply]
    split_ifs with hs
    · simp; ring
    · have hmax : max (s - δ) 0 = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge hs))
      simp [hmax]
  have htail_int : (∫ s, (2 * (lam * gBar) * mQ * X s + mQ ^ 2 * I s) ∂G) =
      2 * (lam * gBar) * mQ * mEx + mQ ^ 2 * gBar := by
    rw [integral_add (hintX.const_mul _) (hintI.const_mul _),
      integral_const_mul, integral_const_mul, hI_int]
  have hEZ2 : (∫ s, Z s ^ 2 ∂G) =
      (lam * gBar) ^ 2 * (∫ s, X s ^ 2 ∂G) + 2 * (lam * gBar) * mQ * mEx + mQ ^ 2 * gBar := by
    have hsplit : (∫ s, ((lam * gBar) ^ 2 * X s ^ 2 +
        (2 * (lam * gBar) * mQ * X s + mQ ^ 2 * I s)) ∂G) =
        (∫ s, (lam * gBar) ^ 2 * X s ^ 2 ∂G) +
          ∫ s, (2 * (lam * gBar) * mQ * X s + mQ ^ 2 * I s) ∂G :=
      integral_add (hintX2.const_mul _) ((hintX.const_mul _).add (hintI.const_mul _))
    rw [hZ_sq, hsplit, integral_const_mul, htail_int]
    ring
  have hEX2 : (∫ s, X s ^ 2 ∂G) = vEx + mEx ^ 2 := by
    have hv := variance_eq_sub hmem
    dsimp [vEx, mEx, X] at hv ⊢
    linarith
  have hEZ : (∫ s, Z s ∂G) = lam * mEx * gBar + gBar * mQ :=
    integral_residualOverlap_rate hmem
  rw [variance_eq_sub hZ_mem]
  change (∫ s, Z s ^ 2 ∂G) - (∫ s, Z s ∂G) ^ 2 = _
  rw [hEZ2, hEX2, hEZ]
  dsimp [gBar, mEx, vEx]
  ring

private def residualQueueSet (t δ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t ∧ δ ≤ max (p.1 + p.2 - t) 0}

private lemma measurableSet_residualQueueSet (t δ : ℝ) :
    MeasurableSet (residualQueueSet t δ) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const
        (((measurable_fst.add measurable_snd).sub_const t).max measurable_const)))

private def residualOverlapRate (lam t δ : ℝ) (hlam : 0 ≤ lam) (G : Measure ℝ) (s : ℝ) : ℝ≥0 :=
  ⟨lam * max (s - δ) 0 * G.real (Ici δ) +
      if δ ≤ s then lam * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u)) else 0,
    add_nonneg (mul_nonneg (mul_nonneg hlam (le_max_right _ _)) measureReal_nonneg)
      (by split_ifs; exacts [residualQueue_integral_nonneg hlam G, le_rfl])⟩

private lemma measurable_residualOverlapRate (lam t δ : ℝ) (hlam : 0 ≤ lam) (G : Measure ℝ) :
    Measurable (residualOverlapRate lam t δ hlam G) := by
  refine Measurable.subtype_mk ?_
  let mQ := lam * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u))
  have hind_eq : (fun s : ℝ ↦ if δ ≤ s then mQ else 0) = (Ici δ).indicator (fun _ ↦ mQ) := by
    ext s; simp [indicator_apply, mem_Ici]
  have hfun : (fun s : ℝ ↦ lam * max (s - δ) 0 * G.real (Ici δ) + if δ ≤ s then mQ else 0) =
      fun s : ℝ ↦ lam * max (s - δ) 0 * G.real (Ici δ) + (Ici δ).indicator (fun _ ↦ mQ) s := by
    ext s; exact congrArg (lam * max (s - δ) 0 * G.real (Ici δ) + ·) (congrFun hind_eq s)
  change Measurable (fun s : ℝ ↦ lam * max (s - δ) 0 * G.real (Ici δ) + if δ ≤ s then mQ else 0)
  rw [hfun]
  exact (((measurable_sub_const δ).max measurable_const).const_mul lam |>.mul_const _).add
    (measurable_const.indicator measurableSet_Ici)

private lemma residualOverlapRate_ae_eq {lam t δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (G : Measure ℝ) [IsProbabilityMeasure G] :
    ∀ᵐ s ∂G, (residualOverlapRate lam t δ hlam G s : ℝ≥0∞) =
      arrivalIntensity (fun _ ↦ lam) G (Ioc t (t + max (s - δ) 0) ×ˢ Ici δ) +
        if decide (δ ≤ s) = true then
          arrivalIntensity (fun _ ↦ lam) G (residualQueueSet t δ) else 0 := by
  refine ae_of_all _ fun s ↦ ?_
  have hB_eq : arrivalIntensity (fun _ ↦ lam) G (residualQueueSet t δ) =
      ENNReal.ofReal (lam * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u))) := by
    change ((volume.withDensity fun _ ↦ ENNReal.ofReal lam).prod G)
        {p | 0 < p.1 ∧ p.1 ≤ t ∧ δ ≤ max (p.1 + p.2 - t) 0} =
      ENNReal.ofReal (lam * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u)))
    rw [← prod_withDensity_residual_queue_set hlam hδ G,
      ENNReal.ofReal_toReal (prod_withDensity_residual_queue_set_lt_top lam t δ G).ne]
  rw [arrivalIntensity_const_Ioc_Ici hlam G t δ s, hB_eq, ← ENNReal.ofReal_coe_nnreal]
  by_cases hs : δ ≤ s
  · have hr_val : (residualOverlapRate lam t δ hlam G s : ℝ) =
        lam * max (s - δ) 0 * G.real (Ici δ) + lam * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u)) := by
      simp [residualOverlapRate, hs]
      rfl
    simp only [hs, decide_true, ↓reduceIte]
    rw [hr_val, ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg hlam (le_max_right _ _)) measureReal_nonneg)
      (residualQueue_integral_nonneg hlam G)]
  · have hr_val :
        (residualOverlapRate lam t δ hlam G s : ℝ) = lam * max (s - δ) 0 * G.real (Ici δ) := by
      simp [residualOverlapRate, hs]
      rfl
    simp [hs, hr_val]

private lemma measurable_decide_le (δ : ℝ) : Measurable fun s : ℝ ↦ decide (δ ≤ s) := by
  have heq : (fun s : ℝ ↦ decide (δ ≤ s)) = fun s ↦ if s ∈ Ici δ then true else false := by
    ext s; simp
  rw [heq]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

private lemma residualOverlapCount_eq_sum_floor (N : Measure (ℝ × ℝ)) (t δ S_tag : ℝ) :
    (residualOverlapCount N t δ S_tag : ℝ) =
      ((⌊(N (Ioc t (t + max (S_tag - δ) 0) ×ˢ Ici δ)).toNNReal⌋₊ +
        if decide (δ ≤ S_tag) = true then
          ⌊(N (residualQueueSet t δ)).toNNReal⌋₊ else 0 : ℕ) : ℝ) := by
  simp [residualOverlapCount_def, arrivalsDuringResidual_def, residualQueueLength_def,
    residualQueueSet]

/-- Mean of the residual overlap count $O(t, \delta)$ in an $M/G/\infty$ queue (Theorem 4.1,
Eq. (51)). -/
theorem integral_residualOverlapCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ} {G : Measure ℝ}
    {lam t δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hmem : MemLp (fun s ↦ max (s - δ) 0) 2 G)
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) :
    (∫ ω, (residualOverlapCount (N ω) t δ (S_tag ω) : ℝ) ∂P) =
      lam * (∫ s, max (s - δ) 0 ∂G) * G.real (Ici δ) +
        G.real (Ici δ) * (lam * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u))) := by
  have _ : IsProbabilityMeasure G := hS.isProbabilityMeasure_iff.1 ‹_›
  have hint_eq := integral_sum_disjoint_count_with_tag hN hS hind t
    (measurable_sub_const δ) measurableSet_Ici (measurableSet_residualQueueSet t δ)
    (measurable_decide_le δ)
    (fun _ ↦ prod_withDensity_Ioc_prod_lt_top
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) G univ)
    (prod_withDensity_residual_queue_set_lt_top lam t δ G)
    (fun s ↦ disjoint_left.mpr fun p hp1 hp2 ↦ not_le.mpr hp1.1.1 hp2.2.1)
    (measurable_residualOverlapRate lam t δ hlam G) (residualOverlapRate_ae_eq hlam hδ G)
  have hfun : (fun ω ↦ (residualOverlapCount (N ω) t δ (S_tag ω) : ℝ)) = _ :=
    funext fun ω ↦ residualOverlapCount_eq_sum_floor (N ω) t δ (S_tag ω)
  rw [hfun, hint_eq]
  exact integral_residualOverlap_rate hmem

/-- Variance of the residual overlap count $O(t, \delta)$ in an $M/G/\infty$ queue (Theorem 4.1,
corrected Eq. (99) including the covariance term between post-arrival and pre-arrival residual
overlaps). -/
theorem variance_residualOverlapCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ} {G : Measure ℝ}
    {lam t δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hmem : MemLp (fun s ↦ max (s - δ) 0) 2 G)
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) :
    let gBar := G.real (Ici δ)
    let gCdf := 1 - gBar
    let mEx := ∫ s, max (s - δ) 0 ∂G
    let vEx := variance (fun s ↦ max (s - δ) 0) G
    let mQ := lam * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u))
    variance (fun ω ↦ (residualOverlapCount (N ω) t δ (S_tag ω) : ℝ)) P =
      (lam ^ 2 * vEx + lam * mEx) * gBar ^ 2 + gBar * gCdf * (lam * mEx) +
        mQ * (gBar * gCdf + gBar ^ 2) + gBar * gCdf * mQ ^ 2 +
        2 * lam * mQ * gBar * gCdf * mEx := by
  have _ : IsProbabilityMeasure G := hS.isProbabilityMeasure_iff.1 ‹_›
  dsimp only
  have hvar_eq := variance_sum_disjoint_count_with_tag hN hS hind t
    (measurable_sub_const δ) measurableSet_Ici (measurableSet_residualQueueSet t δ)
    (measurable_decide_le δ)
    (fun _ ↦ prod_withDensity_Ioc_prod_lt_top
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) G univ)
    (prod_withDensity_residual_queue_set_lt_top lam t δ G)
    (fun s ↦ disjoint_left.mpr fun p hp1 hp2 ↦ not_le.mpr hp1.1.1 hp2.2.1)
    (measurable_residualOverlapRate lam t δ hlam G) (residualOverlapRate_ae_eq hlam hδ G)
    (memLp_residualOverlap_rate hmem)
  have hfun : (fun ω ↦ (residualOverlapCount (N ω) t δ (S_tag ω) : ℝ)) = _ :=
    funext fun ω ↦ residualOverlapCount_eq_sum_floor (N ω) t δ (S_tag ω)
  rw [hfun, hvar_eq]
  change (∫ s, (lam * max (s - δ) 0 * G.real (Ici δ) +
      if δ ≤ s then lam * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u)) else 0) ∂G) +
    variance (fun s ↦ lam * max (s - δ) 0 * G.real (Ici δ) +
      if δ ≤ s then lam * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u)) else 0) G = _
  rw [integral_residualOverlap_rate hmem, variance_residualOverlap_rate hmem]
  ring

private lemma measureReal_Ici_expMeasure {mu x : ℝ} (hmu : 0 < mu) (hx : 0 ≤ x) :
    (expMeasure mu).real (Ici x) = Real.exp (-(mu * x)) := by
  rw [measureReal_congr Ioi_ae_eq_Ici.symm, measureReal_Ioi_expMeasure hmu x, ite_eq_left hx]

/-- Counterexample showing that the un-corrected Eq. (99) variance formula in `arXiv:2104.14437`
(which omits the covariance between pre-arrival and post-arrival residual overlaps) fails for
unit-rate Poisson arrivals and unit-rate exponential service times at `(t, δ) = (1, 1)`. -/
theorem not_source_variance_residualOverlapCount :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure (ℝ × ℝ)) (S_tag : Ω → ℝ),
      IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ (1 : ℝ)) (expMeasure 1)) ∧
      HasLaw S_tag (expMeasure 1) P ∧
      IndepFun N S_tag P ∧
      let G := expMeasure 1
      let gBar := G.real (Ici (1 : ℝ))
      let gCdf := 1 - gBar
      let mEx := ∫ s, max (s - 1) 0 ∂G
      let vEx := variance (fun s ↦ max (s - 1) 0) G
      let mQ := (1 : ℝ) * ∫ u in Ioc 0 (1 : ℝ), G.real (Ici (1 + 1 - u))
      variance (fun ω ↦ (residualOverlapCount (N ω) 1 1 (S_tag ω) : ℝ)) P ≠
        ((1 : ℝ) ^ 2 * vEx + 1 * mEx) * gBar ^ 2 + gBar * gCdf * (1 * mEx) +
          mQ * (gBar * gCdf + gBar ^ 2) + gBar * gCdf * mQ ^ 2 := by
  let G : Measure ℝ := expMeasure 1
  have _ : IsProbabilityMeasure G := isProbabilityMeasure_expMeasure zero_lt_one
  obtain ⟨Ω, instM, P, instP, N, S_tag, hN, hS, hind⟩ :=
    exists_marked_poisson_process_with_tag (fun _ ↦ (1 : ℝ)) G
  refine ⟨Ω, instM, P, instP, N, S_tag, hN, hS, hind, ?_⟩
  have hmem : MemLp (fun s ↦ max (s - (1 : ℝ)) 0) 2 G := by
    have h0 : MemLp (fun _ : ℝ ↦ (0 : ℝ)) 2 G := memLp_const 0
    have hid : MemLp (fun s : ℝ ↦ s - (1 : ℝ)) 2 G :=
      (memLp_id_expMeasure zero_lt_one).sub (memLp_const 1)
    have hle : ∀ s : ℝ, ‖max (s - (1 : ℝ)) 0‖ ≤ ‖s - 1‖ + ‖(0 : ℝ)‖ := by
      intro s
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, add_zero]
      rcases le_total 0 (s - 1) with hs | hs
      · rw [max_eq_left hs, abs_of_nonneg hs]
      · rw [max_eq_right hs, abs_zero]; exact abs_nonneg _
    exact (hid.norm.add h0.norm).mono'
      (((measurable_id.sub_const 1).max measurable_const).aestronglyMeasurable)
      (ae_of_all _ hle)
  have hvar := variance_residualOverlapCount (t := 1) zero_le_one zero_lt_one hmem hN hS hind
  dsimp only
  intro heq
  rw [hvar] at heq
  have hgBar : 0 < G.real (Ici (1 : ℝ)) := by
    rw [show G = expMeasure 1 from rfl, measureReal_Ici_expMeasure zero_lt_one zero_le_one]
    exact Real.exp_pos _
  have hgCdf : 0 < 1 - G.real (Ici (1 : ℝ)) := by
    rw [show G = expMeasure 1 from rfl, measureReal_Ici_expMeasure zero_lt_one zero_le_one]
    have hexp : Real.exp (-(1 * (1 : ℝ))) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hmEx : 0 < ∫ s, max (s - (1 : ℝ)) 0 ∂G := by
    have hsplit : (∫ s, max (s - (1 : ℝ)) 0 ∂G) =
        (∫ s in Iic (1 : ℝ), max (s - (1 : ℝ)) 0 ∂G) +
          ∫ s in Ioi (1 : ℝ), max (s - (1 : ℝ)) 0 ∂G := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hmem.integrable one_le_two).integrableOn
          (hmem.integrable one_le_two).integrableOn,
        Iic_union_Ioi, setIntegral_univ]
    have hleft : (∫ s in Iic (1 : ℝ), max (s - (1 : ℝ)) 0 ∂G) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ max_eq_right (sub_nonpos.mpr hs)
    have hright : (∫ s in Ioi (1 : ℝ), max (s - (1 : ℝ)) 0 ∂G) = Real.exp (-1) := by
      have hcongr : (∫ s in Ioi (1 : ℝ), max (s - (1 : ℝ)) 0 ∂G) =
          ∫ s in Ioi (1 : ℝ), (s - 1) ∂G :=
        setIntegral_congr_fun measurableSet_Ioi fun _ hs ↦
          max_eq_left (sub_nonneg.mpr (le_of_lt hs))
      rw [hcongr, ← Measure.toNNReal_smul_integral_cond_eq_setIntegral G (Ioi 1) _
        (measure_ne_top G _), NNReal.smul_def, smul_eq_mul]
      change (expMeasure 1).real (Ioi 1) *
        ∫ s, (s - 1) ∂ProbabilityTheory.cond (expMeasure 1) (Ioi 1) = Real.exp (-1)
      have hid_meas : Measurable (fun x : ℝ ↦ x) := measurable_id
      have h1 : (∫ s, (s - 1) ∂ProbabilityTheory.cond (expMeasure 1) (Ioi 1)) =
          ∫ y, y ∂(ProbabilityTheory.cond (expMeasure 1) (Ioi 1)).map (fun x ↦ x - 1) :=
        (integral_map (measurable_sub_const 1).aemeasurable hid_meas.aestronglyMeasurable).symm
      rw [h1, map_sub_cond_expMeasure zero_lt_one zero_le_one,
        integral_id_expMeasure zero_lt_one, measureReal_Ioi_expMeasure zero_lt_one 1,
        ite_eq_left zero_le_one]
      norm_num
    rw [hsplit, hleft, hright, zero_add]
    exact Real.exp_pos _
  have hmQ : 0 < (1 : ℝ) * ∫ u in Ioc 0 (1 : ℝ), G.real (Ici (1 + 1 - u)) := by
    rw [one_mul]
    have hle : (∫ _ in Ioc 0 (1 : ℝ), Real.exp (-2)) ≤
        ∫ u in Ioc 0 (1 : ℝ), G.real (Ici (1 + 1 - u)) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        measurableSet_Ioc fun u hu ↦ ?_
      · have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hmono : Monotone (fun u : ℝ ↦ G.real (Ici (1 + 1 - u))) :=
          fun _ _ huv ↦ measureReal_mono (Ici_subset_Ici.mpr (by linarith))
        exact hconst.mono' hmono.measurable.aestronglyMeasurable.restrict
          (ae_of_all _ fun _ ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      · rw [show G = expMeasure 1 from rfl,
          measureReal_Ici_expMeasure zero_lt_one (by linarith [hu.2])]
        exact Real.exp_le_exp.mpr (by linarith [hu.1])
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one, sub_zero,
      one_mul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hpos : 0 < 2 * (1 : ℝ) * ((1 : ℝ) * ∫ u in Ioc 0 (1 : ℝ), G.real (Ici (1 + 1 - u))) *
      G.real (Ici (1 : ℝ)) * (1 - G.real (Ici (1 : ℝ))) * ∫ s, max (s - (1 : ℝ)) 0 ∂G := by
    positivity
  linarith

/-! ### Distribution of $N((\mathcal{S} - \delta)^+)$ (Proposition 4.2 & Corollary 4.3) -/

private lemma poisson_pmf_real_le_one {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.exp (-x) * x ^ k / (Nat.factorial k : ℝ) ≤ 1 := by
  have hpow : x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx k
  calc Real.exp (-x) * x ^ k / (Nat.factorial k : ℝ)
      = Real.exp (-x) * (x ^ k / (Nat.factorial k : ℝ)) := by ring
    _ ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma measureReal_arrivalsDuringResidualWindow_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ}
    {G G_tag : Measure ℝ} [IsProbabilityMeasure G] {lam t δ : ℝ} (hlam : 0 ≤ lam)
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    (hS : HasLaw S_tag G_tag P) (hind : IndepFun N S_tag P) (k : ℕ) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω - δ) = k} =
      ∫ s, Real.exp (-(lam * max (s - δ) 0)) * (lam * max (s - δ) 0) ^ k /
        (Nat.factorial k : ℝ) ∂G_tag := by
  have _ : IsProbabilityMeasure G_tag := hS.isProbabilityMeasure_iff.1 ‹_›
  let r : ℝ → ℝ≥0 := fun s ↦ ⟨lam * max (s - δ) 0, mul_nonneg hlam (le_max_right _ _)⟩
  have hr_meas : Measurable r :=
    Measurable.subtype_mk
      (((measurable_id.sub_const δ).max measurable_const).const_mul lam)
  have hr_eq : ∀ᵐ s ∂G_tag, (r s : ℝ≥0∞) =
      arrivalIntensity (fun _ ↦ lam) G (Ioc t (t + max (s - δ) 0) ×ˢ univ) := by
    refine ae_of_all _ fun s ↦ ?_
    rw [arrivalIntensity_def,
      prod_withDensity_Ioc_prod (fun _ ↦ hlam)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) G univ,
      setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (le_add_of_nonneg_right (le_max_right _ _)),
      add_sub_cancel_left, measure_univ, mul_one, mul_comm (max (s - δ) 0) lam]
    exact ENNReal.ofReal_coe_nnreal.symm
  have hsub : Measurable fun s : ℝ ↦ s - δ := measurable_sub_const δ
  have heq := measureReal_single_count_with_tag_eq hN hS hind t
    hsub MeasurableSet.univ
    (fun _ ↦ prod_withDensity_Ioc_prod_lt_top
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) G univ)
    hr_meas hr_eq k
  simp_rw [arrivalsDuringService_def]
  exact heq

private lemma integrable_exp_posPart_pow {lam δ : ℝ} (hlam : 0 ≤ lam) (G : Measure ℝ)
    [IsProbabilityMeasure G] (k : ℕ) :
    Integrable (fun s ↦ Real.exp (-(lam * max (s - δ) 0)) * (lam * max (s - δ) 0) ^ k /
      (Nat.factorial k : ℝ)) G := by
  have hm : Measurable fun s ↦ Real.exp (-(lam * max (s - δ) 0)) * (lam * max (s - δ) 0) ^ k /
      (Nat.factorial k : ℝ) :=
    (((((measurable_sub_const δ).max measurable_const).const_mul lam).neg.exp).mul
      ((((measurable_sub_const δ).max measurable_const).const_mul lam).pow_const k)).div_const _
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ ?_)
  have hnn : 0 ≤ Real.exp (-(lam * max (s - δ) 0)) * (lam * max (s - δ) 0) ^ k /
      (Nat.factorial k : ℝ) := by positivity
  rw [Real.norm_of_nonneg hnn]
  exact poisson_pmf_real_le_one (mul_nonneg hlam (le_max_right _ _)) k

private lemma integral_eq_setIntegral_Iic_add_Ioi {f : ℝ → ℝ} {G : Measure ℝ}
    (hf : Integrable f G) (δ : ℝ) :
    (∫ s, f s ∂G) = (∫ s in Iic δ, f s ∂G) + ∫ s in Ioi δ, f s ∂G := by
  rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn,
    Iic_union_Ioi, setIntegral_univ]

/-- Distribution of $N((\mathcal{S} - \delta)^+)$ at positive counts $k \ge 1$ for a general
service-time distribution $G$ (Proposition 4.2). -/
theorem measureReal_arrivalsDuringResidualWindow_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ}
    {G : Measure ℝ} {lam t δ : ℝ} (hlam : 0 ≤ lam)
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω - δ) = k} =
      (lam ^ k / (Nat.factorial k : ℝ)) * Real.exp (lam * δ) *
        (∫ s, (s - δ) ^ k * Real.exp (-(lam * s)) ∂ProbabilityTheory.cond G (Ioi δ)) *
        G.real (Ioi δ) := by
  have _ : IsProbabilityMeasure G := hS.isProbabilityMeasure_iff.1 ‹_›
  rw [measureReal_arrivalsDuringResidualWindow_eq hlam hN hS hind k]
  let f : ℝ → ℝ := fun s ↦
    Real.exp (-(lam * max (s - δ) 0)) * (lam * max (s - δ) 0) ^ k / (Nat.factorial k : ℝ)
  have hleft : (∫ s in Iic δ, f s ∂G) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hmax : max (s - δ) 0 = 0 := max_eq_right (sub_nonpos.mpr hs)
    dsimp [f]
    rw [hmax, mul_zero, zero_pow (Nat.one_le_iff_ne_zero.mp hk), mul_zero, zero_div]
  have hright : (∫ s in Ioi δ, f s ∂G) =
      (lam ^ k / (Nat.factorial k : ℝ) * Real.exp (lam * δ)) *
        ∫ s in Ioi δ, (s - δ) ^ k * Real.exp (-(lam * s)) ∂G := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hmax : max (s - δ) 0 = s - δ := max_eq_left (sub_nonneg.mpr (le_of_lt hs))
    dsimp [f]
    rw [hmax, mul_pow]
    have hexp : Real.exp (-(lam * (s - δ))) = Real.exp (lam * δ) * Real.exp (-(lam * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  rw [integral_eq_setIntegral_Iic_add_Ioi (integrable_exp_posPart_pow hlam G k) δ,
    hleft, zero_add, hright,
    ← Measure.toNNReal_smul_integral_cond_eq_setIntegral G (Ioi δ) _ (measure_ne_top G _),
    NNReal.smul_def, smul_eq_mul]
  change (lam ^ k / (Nat.factorial k : ℝ) * Real.exp (lam * δ)) *
    (G.real (Ioi δ) *
      ∫ s, (s - δ) ^ k * Real.exp (-(lam * s)) ∂ProbabilityTheory.cond G (Ioi δ)) = _
  ring

/-- Probability that $N((\mathcal{S} - \delta)^+) = 0$ for a general service-time distribution $G$
(Proposition 4.2). -/
theorem measureReal_arrivalsDuringResidualWindow_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ}
    {G : Measure ℝ} {lam t δ : ℝ} (hlam : 0 ≤ lam)
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω - δ) = 0} =
      G.real (Iic δ) + Real.exp (lam * δ) *
        (∫ s, Real.exp (-(lam * s)) ∂ProbabilityTheory.cond G (Ioi δ)) * G.real (Ioi δ) := by
  have _ : IsProbabilityMeasure G := hS.isProbabilityMeasure_iff.1 ‹_›
  rw [measureReal_arrivalsDuringResidualWindow_eq hlam hN hS hind 0]
  let f : ℝ → ℝ := fun s ↦ Real.exp (-(lam * max (s - δ) 0))
  have hf_eq : (fun s ↦ Real.exp (-(lam * max (s - δ) 0)) *
      (lam * max (s - δ) 0) ^ 0 / (Nat.factorial 0 : ℝ)) = f := by
    ext s; simp [f]
  have hf_int : Integrable f G := hf_eq ▸ integrable_exp_posPart_pow hlam G 0
  rw [hf_eq]
  have hleft : (∫ s in Iic δ, f s ∂G) = G.real (Iic δ) := by
    have hcongr : (∫ s in Iic δ, f s ∂G) = ∫ _ in Iic δ, (1 : ℝ) ∂G := by
      refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
      have hmax : max (s - δ) 0 = 0 := max_eq_right (sub_nonpos.mpr hs)
      simp [f, hmax]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
  have hright : (∫ s in Ioi δ, f s ∂G) =
      Real.exp (lam * δ) * ∫ s in Ioi δ, Real.exp (-(lam * s)) ∂G := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hmax : max (s - δ) 0 = s - δ := max_eq_left (sub_nonneg.mpr (le_of_lt hs))
    dsimp [f]
    rw [hmax, ← Real.exp_add]
    congr 1; ring
  rw [integral_eq_setIntegral_Iic_add_Ioi hf_int δ, hleft, hright,
    ← Measure.toNNReal_smul_integral_cond_eq_setIntegral G (Ioi δ) _ (measure_ne_top G _),
    NNReal.smul_def, smul_eq_mul]
  change G.real (Iic δ) + Real.exp (lam * δ) *
    (G.real (Ioi δ) * ∫ s, Real.exp (-(lam * s)) ∂ProbabilityTheory.cond G (Ioi δ)) = _
  ring

private lemma integral_exp_poisson_posPart {lam mu δ : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hδ : 0 ≤ δ) (k : ℕ) :
    (∫ s, Real.exp (-(lam * max (s - δ) 0)) * (lam * max (s - δ) 0) ^ k /
      (Nat.factorial k : ℝ) ∂expMeasure mu) =
      if k = 0 then 1 - (lam / (lam + mu)) * Real.exp (-(mu * δ))
      else (mu / (lam + mu)) * (lam / (lam + mu)) ^ k * Real.exp (-(mu * δ)) := by
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have hlm : 0 < lam + mu := add_pos_of_nonneg_of_pos hlam hmu
  let f : ℝ → ℝ := fun s ↦
    Real.exp (-(lam * max (s - δ) 0)) * (lam * max (s - δ) 0) ^ k / (Nat.factorial k : ℝ)
  have hsplit := integral_eq_setIntegral_Iic_add_Ioi
    (integrable_exp_posPart_pow (δ := δ) hlam (expMeasure mu) k) δ
  have hright_eval : (∫ s in Ioi δ, f s ∂expMeasure mu) =
      (mu / (lam + mu)) * (lam / (lam + mu)) ^ k * Real.exp (-(mu * δ)) := by
    have hcongr : (∫ s in Ioi δ, f s ∂expMeasure mu) =
        ∫ s in Ioi δ, (lam ^ k / (Nat.factorial k : ℝ)) *
          ((s - δ) ^ k * Real.exp (-(lam * (s - δ)))) ∂expMeasure mu := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hmax : max (s - δ) 0 = s - δ := max_eq_left (sub_nonneg.mpr (le_of_lt hs))
      dsimp [f]
      rw [hmax, mul_pow]
      ring
    rw [hcongr, integral_const_mul,
      ← Measure.toNNReal_smul_integral_cond_eq_setIntegral (expMeasure mu) (Ioi δ) _
        (measure_ne_top _ _),
      NNReal.smul_def, smul_eq_mul]
    change (lam ^ k / (Nat.factorial k : ℝ)) * ((expMeasure mu).real (Ioi δ) *
      ∫ s, (s - δ) ^ k * Real.exp (-(lam * (s - δ)))
        ∂ProbabilityTheory.cond (expMeasure mu) (Ioi δ)) = _
    rw [measureReal_Ioi_expMeasure hmu δ, ite_eq_left hδ]
    have hg_meas : Measurable fun y : ℝ ↦ y ^ k * Real.exp (-(lam * y)) :=
      (measurable_id.pow_const k).mul (measurable_id.const_mul lam).neg.exp
    have hmap : (∫ s, (s - δ) ^ k * Real.exp (-(lam * (s - δ)))
        ∂ProbabilityTheory.cond (expMeasure mu) (Ioi δ)) =
        ∫ y, y ^ k * Real.exp (-(lam * y)) ∂expMeasure mu := by
      have h1 : (∫ s, (s - δ) ^ k * Real.exp (-(lam * (s - δ)))
          ∂ProbabilityTheory.cond (expMeasure mu) (Ioi δ)) =
          ∫ y, y ^ k * Real.exp (-(lam * y))
            ∂(ProbabilityTheory.cond (expMeasure mu) (Ioi δ)).map (fun x ↦ x - δ) :=
        (integral_map (measurable_sub_const δ).aemeasurable hg_meas.aestronglyMeasurable).symm
      rw [h1, map_sub_cond_expMeasure hmu hδ]
    rw [hmap, integral_expMeasure_eq_integral_Ioi hmu]
    have hexp_int : (∫ y in Ioi (0 : ℝ), (mu * Real.exp (-(mu * y))) •
        (y ^ k * Real.exp (-(lam * y)))) =
        (mu / (lam + mu)) * ∫ y, y ^ k ∂expMeasure (lam + mu) := by
      rw [integral_expMeasure_eq_integral_Ioi hlm, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp only [smul_eq_mul]
      have hexp_sum : Real.exp (-(mu * y)) * Real.exp (-(lam * y)) =
          Real.exp (-((lam + mu) * y)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc mu * Real.exp (-(mu * y)) * (y ^ k * Real.exp (-(lam * y)))
          = mu * y ^ k * (Real.exp (-(mu * y)) * Real.exp (-(lam * y))) := by ring
        _ = mu * y ^ k * Real.exp (-((lam + mu) * y)) := by rw [hexp_sum]
        _ = (mu / (lam + mu)) * ((lam + mu) * Real.exp (-((lam + mu) * y)) * y ^ k) := by
            field_simp [hlm.ne']
    rw [hexp_int, integral_pow_expMeasure hlm k]
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [div_pow]
    field_simp [hfac, hlm.ne']
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl, hsplit, hright_eval]
    have hleft0 : (∫ s in Iic δ, f s ∂expMeasure mu) = 1 - Real.exp (-(mu * δ)) := by
      have hcongr : (∫ s in Iic δ, f s ∂expMeasure mu) = ∫ _ in Iic δ, (1 : ℝ) ∂expMeasure mu := by
        refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
        have hmax : max (s - δ) 0 = 0 := max_eq_right (sub_nonpos.mpr hs)
        simp [f, hmax]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, ← compl_Ioi,
        measureReal_compl measurableSet_Ioi, probReal_univ,
        measureReal_Ioi_expMeasure hmu δ, ite_eq_left hδ]
    rw [hleft0]
    simp only [pow_zero, mul_one]
    field_simp [hlm.ne']
    ring
  · rw [ite_eq_right hk, hsplit, hright_eval]
    have hleft_pos : (∫ s in Iic δ, f s ∂expMeasure mu) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hmax : max (s - δ) 0 = 0 := max_eq_right (sub_nonpos.mpr hs)
      dsimp [f]
      rw [hmax, mul_zero, zero_pow hk, mul_zero, zero_div]
    rw [hleft_pos, zero_add]

/-- Positive-count probabilities of $N((\mathcal{S} - \delta)^+)$ for an exponential service time
$\mathcal{S} \sim \mathrm{Exp}(\mu)$ (Corollary 4.3, Eq. (53)). -/
theorem measureReal_arrivalsDuringResidualWindow_exp_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ}
    {G : Measure ℝ} [IsProbabilityMeasure G] {lam mu t δ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hδ : 0 ≤ δ)
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    (hS : HasLaw S_tag (expMeasure mu) P) (hind : IndepFun N S_tag P) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω - δ) = k} =
      (mu / (lam + mu)) * (lam / (lam + mu)) ^ k * Real.exp (-(mu * δ)) := by
  rw [measureReal_arrivalsDuringResidualWindow_eq hlam.le hN hS hind k,
    integral_exp_poisson_posPart hlam.le hmu hδ k, ite_eq_right (Nat.one_le_iff_ne_zero.mp hk)]

/-- Zero-count probability of $N((\mathcal{S} - \delta)^+)$ for an exponential service time
$\mathcal{S} \sim \mathrm{Exp}(\mu)$ (Corollary 4.3, Eq. (54)). -/
theorem measureReal_arrivalsDuringResidualWindow_exp_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ}
    {G : Measure ℝ} [IsProbabilityMeasure G] {lam mu t δ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hδ : 0 ≤ δ)
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    (hS : HasLaw S_tag (expMeasure mu) P) (hind : IndepFun N S_tag P) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω - δ) = 0} =
      1 - (lam / (lam + mu)) * Real.exp (-(mu * δ)) := by
  rw [measureReal_arrivalsDuringResidualWindow_eq hlam.le hN hS hind 0,
    integral_exp_poisson_posPart hlam.le hmu hδ 0, ite_eq_left rfl]

/-! ### Distribution of $Z(t, \delta)$ under Exponential Tagged Service (Proposition 4.4) -/

private lemma measureReal_arrivalsDuringResidual_exp_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ}
    {G : Measure ℝ} [IsProbabilityMeasure G] {lam mu t δ : ℝ} (hlam : 0 ≤ lam)
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    (hS : HasLaw S_tag (expMeasure mu) P) (hind : IndepFun N S_tag P) (k : ℕ) :
    P.real {ω | arrivalsDuringResidual (N ω) t δ (S_tag ω) = k} =
      ∫ s, Real.exp (-(lam * G.real (Ici δ) * max (s - δ) 0)) *
        (lam * G.real (Ici δ) * max (s - δ) 0) ^ k / (Nat.factorial k : ℝ) ∂expMeasure mu := by
  let lam' : ℝ := lam * G.real (Ici δ)
  have hlam' : 0 ≤ lam' := mul_nonneg hlam measureReal_nonneg
  let r : ℝ → ℝ≥0 := fun s ↦ ⟨lam' * max (s - δ) 0, mul_nonneg hlam' (le_max_right _ _)⟩
  have hr_meas : Measurable r :=
    Measurable.subtype_mk
      (((measurable_id.sub_const δ).max measurable_const).const_mul lam')
  have hr_eq : ∀ᵐ s ∂expMeasure mu, (r s : ℝ≥0∞) =
      arrivalIntensity (fun _ ↦ lam) G (Ioc t (t + max (s - δ) 0) ×ˢ Ici δ) := by
    refine ae_of_all _ fun s ↦ ?_
    rw [arrivalIntensity_const_Ioc_Ici hlam G t δ s]
    have hcomm : lam * max (s - δ) 0 * G.real (Ici δ) = lam' * max (s - δ) 0 := by
      dsimp [lam']; ring
    rw [hcomm]
    exact ENNReal.ofReal_coe_nnreal.symm
  have hsub : Measurable fun s : ℝ ↦ s - δ := measurable_sub_const δ
  have heq := measureReal_single_count_with_tag_eq hN hS hind t
    hsub measurableSet_Ici
    (fun _ ↦ prod_withDensity_Ioc_prod_lt_top
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) G univ)
    hr_meas hr_eq k
  simp_rw [arrivalsDuringResidual_def]
  exact heq

/-- Distribution of $Z(t, \delta) = \mathrm{arrivalsDuringResidual}$ at positive counts $k \ge 1$
when the tagged customer's service time is $\mathrm{Exp}(\mu)$ (Proposition 4.4, unnumbered PMF
display at `main.tex` lines 836–837). -/
theorem measureReal_arrivalsDuringResidual_exp_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ}
    {G : Measure ℝ} [IsProbabilityMeasure G] {lam mu t δ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hδ : 0 ≤ δ)
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    (hS : HasLaw S_tag (expMeasure mu) P) (hind : IndepFun N S_tag P) {k : ℕ} (hk : 1 ≤ k) :
    let rho := lam / (lam + mu)
    let gBar := G.real (Ici δ)
    let gCdf := 1 - gBar
    P.real {ω | arrivalsDuringResidual (N ω) t δ (S_tag ω) = k} =
      (1 - rho) * rho ^ k * Real.exp (-(mu * δ)) * gBar ^ k / (1 - rho * gCdf) ^ (k + 1) := by
  dsimp only
  let gBar := G.real (Ici δ)
  let rho := lam / (lam + mu)
  let d := 1 - rho * (1 - gBar)
  let lam' := lam * gBar
  have hlam' : 0 ≤ lam' := mul_nonneg hlam.le measureReal_nonneg
  rw [measureReal_arrivalsDuringResidual_exp_eq hlam.le hN hS hind k,
    integral_exp_poisson_posPart hlam' hmu hδ k, ite_eq_right (Nat.one_le_iff_ne_zero.mp hk)]
  have hlm : 0 < lam + mu := add_pos hlam hmu
  have hlm' : 0 < lam' + mu := add_pos_of_nonneg_of_pos hlam' hmu
  have hden : d = (lam' + mu) / (lam + mu) := by
    dsimp [d, rho, lam']
    field_simp [hlm.ne']
    ring
  have hd_pos : 0 < d := by rw [hden]; exact div_pos hlm' hlm
  have h1 : mu / (lam' + mu) = (1 - rho) / d := by
    rw [hden]
    dsimp [rho]
    field_simp [hlm.ne', hlm'.ne']
    ring
  have h2 : lam' / (lam' + mu) = rho * gBar / d := by
    rw [hden]
    dsimp [rho, lam']
    field_simp [hlm.ne', hlm'.ne']
  change mu / (lam' + mu) * (lam' / (lam' + mu)) ^ k * Real.exp (-(mu * δ)) =
    (1 - rho) * rho ^ k * Real.exp (-(mu * δ)) * gBar ^ k / d ^ (k + 1)
  rw [h1, h2, div_pow, mul_pow, pow_succ]
  field_simp [hd_pos.ne']

/-- Probability that $Z(t, \delta) = 0$ when the tagged customer's service time is
$\mathrm{Exp}(\mu)$ (corrected Proposition 4.4 at $k = 0$). -/
theorem measureReal_arrivalsDuringResidual_exp_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ}
    {G : Measure ℝ} [IsProbabilityMeasure G] {lam mu t δ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hδ : 0 ≤ δ)
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    (hS : HasLaw S_tag (expMeasure mu) P) (hind : IndepFun N S_tag P) :
    let rho := lam / (lam + mu)
    let gBar := G.real (Ici δ)
    let gCdf := 1 - gBar
    P.real {ω | arrivalsDuringResidual (N ω) t δ (S_tag ω) = 0} =
      1 - rho * gBar * Real.exp (-(mu * δ)) / (1 - rho * gCdf) := by
  dsimp only
  let gBar := G.real (Ici δ)
  let lam' := lam * gBar
  have hlam' : 0 ≤ lam' := mul_nonneg hlam.le measureReal_nonneg
  rw [measureReal_arrivalsDuringResidual_exp_eq hlam.le hN hS hind 0,
    integral_exp_poisson_posPart hlam' hmu hδ 0, ite_eq_left rfl]
  have hlm : 0 < lam + mu := add_pos hlam hmu
  have hlm' : 0 < lam' + mu := add_pos_of_nonneg_of_pos hlam' hmu
  have hden : 1 - (lam / (lam + mu)) * (1 - gBar) = (lam' + mu) / (lam + mu) := by
    dsimp [lam']
    field_simp [hlm.ne']
    ring
  rw [hden]
  dsimp [lam']
  field_simp [hlm.ne', hlm'.ne']
  ring

/-- Counterexample showing that the unnumbered PMF display in Proposition 4.4 (`main.tex` lines
836–837) of `arXiv:2104.14437` does not hold at $k = 0$ for
unit-rate Poisson arrivals and unit-rate exponential service times at $\delta = 1$. -/
theorem not_source_arrivalsDuringResidual_exp_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure (ℝ × ℝ)) (S_tag : Ω → ℝ),
      IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ (1 : ℝ)) (expMeasure 1)) ∧
      HasLaw S_tag (expMeasure 1) P ∧
      IndepFun N S_tag P ∧
      let rho := (1 : ℝ) / (1 + 1)
      let gBar := (expMeasure 1).real (Ici (1 : ℝ))
      let gCdf := 1 - gBar
      P.real {ω | arrivalsDuringResidual (N ω) 1 1 (S_tag ω) = 0} ≠
        (1 - rho) * rho ^ 0 * Real.exp (-(1 * 1)) * gBar ^ 0 / (1 - rho * gCdf) ^ (0 + 1) := by
  let G : Measure ℝ := expMeasure 1
  have _ : IsProbabilityMeasure G := isProbabilityMeasure_expMeasure zero_lt_one
  obtain ⟨Ω, instM, P, instP, N, S_tag, hN, hS, hind⟩ :=
    exists_marked_poisson_process_with_tag (fun _ ↦ (1 : ℝ)) G
  refine ⟨Ω, instM, P, instP, N, S_tag, hN, hS, hind, ?_⟩
  dsimp only
  have hzero := measureReal_arrivalsDuringResidual_exp_zero (t := 1)
    zero_lt_one zero_lt_one zero_le_one hN hS hind
  dsimp only at hzero
  rw [hzero]
  have hgBar : (expMeasure 1).real (Ici (1 : ℝ)) = Real.exp (-1) := by
    have hIci : (expMeasure 1).real (Ici (1 : ℝ)) = (expMeasure 1).real (Ioi (1 : ℝ)) :=
      measureReal_congr Ioi_ae_eq_Ici.symm
    rw [hIci, measureReal_Ioi_expMeasure zero_lt_one 1, ite_eq_left zero_le_one]
    norm_num
  rw [hgBar]
  simp only [pow_zero, mul_one, zero_add, pow_one]
  intro heq
  have hden : 0 < 1 - (1 : ℝ) / (1 + 1) * (1 - Real.exp (-1)) := by
    have hexp : 0 < Real.exp (-1) := Real.exp_pos _
    linarith
  have hmul := congrArg (fun x : ℝ ↦ x * (1 - (1 : ℝ) / (1 + 1) * (1 - Real.exp (-1)))) heq
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne'] at hmul
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hexp_lt : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  nlinarith

end Papers.arxiv_2104_14437

end

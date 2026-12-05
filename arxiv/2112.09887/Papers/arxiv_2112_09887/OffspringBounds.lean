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

public import Papers.arxiv_2112_09887.Moments

import Mathlib.Probability.Independence.Integration

/-!
# Truncated Leave-One-Out Tail and Fourth-Moment Offspring Sum Estimates

This module proves Lemma 2.1 from Section 2 of González, Martín-Chávez, and
del Puerto (`arXiv:2112.09887`, *Stochastic Models* 39(1), 2023, 232–248) under standard Lean
axioms:

1. **Truncated leave-one-out tail bound (Lemma 2.1(1))**:
   `ControlledBranchingProcess.integral_sum_sq_indicator_leaveOneOut_le`:
   $$E\left[\sum_{j=0}^{l-1} (X_{k-1,j} - m)^2 \mathbb{I}_{\{|\tilde{S}_k^j(l)| > M\}}\right] \le
   \frac{l^2 \sigma^4}{M^2}.$$
2. **Fourth-moment off-diagonal product identity (Lemma 2.1(2))**:
   `ControlledBranchingProcess.integral_sq_offDiagOffspringSum_eq`:
   $$E\left[\left(\sum_{j \ne j'} (X_{k-1,j} - m)(X_{k-1,j'} - m)\right)^2\right] =
   2 l (l - 1) \sigma^4.$$

## Main declarations

* `Papers.arxiv_2112_09887.ControlledBranchingProcess.leaveOneOutOffspringSum`: leave-one-out
  centered offspring sum $\tilde{S}_k^j(l)$.
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.integral_sum_sq_indicator_leaveOneOut_le`:
  truncated leave-one-out expectation bound.
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.integral_sq_offDiagOffspringSum_eq`:
  off-diagonal quadratic cross-sum second-moment identity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09887`):
* Section 2, Lemma 2.1 (`\label{lema1}`, lines 200–208):
  `ControlledBranchingProcess.leaveOneOutOffspringSum`,
  `ControlledBranchingProcess.integral_sum_sq_indicator_leaveOneOut_le`,
  `ControlledBranchingProcess.integral_sq_offDiagOffspringSum_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2112_09887

namespace Papers.arxiv_2112_09887

namespace ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Leave-one-out centered offspring sum
$\tilde{S}_k^j(l) = \sum_{j' \in \{0, \dots, l-1\} \setminus \{j\}} (X_{k-1,j'} - m)$. -/
noncomputable def leaveOneOutOffspringSum (cbp : ControlledBranchingProcess Ω P)
    (k l j : ℕ) (ω : Ω) : ℝ :=
  ∑ j' ∈ (Finset.range l).erase j, cbp.centeredOffspring (k - 1) j' ω

/-- Definitional unfolding of `ControlledBranchingProcess.leaveOneOutOffspringSum`. -/
lemma leaveOneOutOffspringSum_def (cbp : ControlledBranchingProcess Ω P)
    (k l j : ℕ) (ω : Ω) :
    cbp.leaveOneOutOffspringSum k l j ω =
      ∑ j' ∈ (Finset.range l).erase j, cbp.centeredOffspring (k - 1) j' ω := rfl

private lemma measurable_leaveOneOutOffspringSum (cbp : ControlledBranchingProcess Ω P)
    (k l j : ℕ) : Measurable (cbp.leaveOneOutOffspringSum k l j) :=
  Finset.measurable_sum _ fun j' _ ↦ cbp.measurable_centeredOffspring (k - 1) j'

private lemma memLp_leaveOneOutOffspringSum (cbp : ControlledBranchingProcess Ω P)
    [IsFiniteMeasure P] (k l j : ℕ) :
    MemLp (cbp.leaveOneOutOffspringSum k l j) 2 P :=
  memLp_finsetSum _ fun j' _ ↦ cbp.memLp_centeredOffspring (k - 1) j'

private lemma integral_sq_leaveOneOutOffspringSum (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (k l j : ℕ) :
    ∫ ω, (cbp.leaveOneOutOffspringSum k l j ω) ^ 2 ∂P =
      (((Finset.range l).erase j).card : ℝ) * cbp.offspringVar := by
  simp only [leaveOneOutOffspringSum, sq, Finset.sum_mul_sum]
  have hint_prod : ∀ i ∈ (Finset.range l).erase j, ∀ i' ∈ (Finset.range l).erase j,
      Integrable (fun ω ↦ cbp.centeredOffspring (k - 1) i ω *
        cbp.centeredOffspring (k - 1) i' ω) P :=
    fun i _ i' _ ↦ (cbp.memLp_centeredOffspring (k - 1) i).integrable_mul
      (cbp.memLp_centeredOffspring (k - 1) i')
  rw [integral_finsetSum _
    fun i hi ↦ integrable_finsetSum _ fun i' hi' ↦ hint_prod i hi i' hi']
  have hrow : ∀ i ∈ (Finset.range l).erase j,
      (∫ ω, ∑ i' ∈ (Finset.range l).erase j, cbp.centeredOffspring (k - 1) i ω *
        cbp.centeredOffspring (k - 1) i' ω ∂P) = cbp.offspringVar := fun i hi ↦ by
    rw [integral_finsetSum _ fun i' hi' ↦ hint_prod i hi i' hi',
      Finset.sum_eq_single i
        (fun i' _ hne ↦
          cbp.integral_mul_centeredOffspring_eq_zero fun h ↦ hne (Prod.mk.inj h).2.symm)
        (fun hni ↦ absurd hi hni)]
    simp_rw [← sq]
    exact cbp.integral_sq_centeredOffspring (k - 1) i
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]

/-- **Lemma 2.1(1)**: truncated leave-one-out tail expectation bound
$$E\left[\sum_{j=0}^{l-1} (X_{k-1,j} - m)^2 \mathbb{I}_{\{|\tilde{S}_k^j(l)| > M\}}\right] \le
\frac{l^2 \sigma^4}{M^2}$$
for all $k \ge 1$, $l \ge 1$, and $M > 0$. -/
theorem integral_sum_sq_indicator_leaveOneOut_le (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (k l : ℕ) {M : ℝ} (hM : 0 < M) :
    ∫ ω, (∑ j ∈ Finset.range l,
      ((cbp.offspring (k - 1) j ω : ℝ) - cbp.offspringMean) ^ 2 *
        Set.indicator {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω) ∂P ≤
      (l : ℝ) ^ 2 * cbp.offspringVar ^ 2 / M ^ 2 := by
  have hmeas_ing : ∀ i, Measurable (cbp.ingredient i) := cbp.measurable_ingredient
  have hterm_int : ∀ j ∈ Finset.range l,
      Integrable (fun ω ↦ (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
        Set.indicator {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω) P := by
    intro j _
    have hset : MeasurableSet {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} :=
      measurableSet_lt measurable_const (cbp.measurable_leaveOneOutOffspringSum k l j).norm
    have hmul_comm : (fun ω ↦ (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
        Set.indicator {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω) =
        fun ω ↦ Set.indicator {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω *
          (cbp.centeredOffspring (k - 1) j ω) ^ 2 := funext fun _ ↦ mul_comm _ _
    rw [hmul_comm]
    refine ((cbp.memLp_centeredOffspring (k - 1) j).integrable_sq).bdd_mul (c := 1)
      ((measurable_const.indicator hset).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} <;> simp [hω]
  change ∫ ω, (∑ j ∈ Finset.range l, (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
    Set.indicator {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω) ∂P ≤ _
  rw [integral_finsetSum _ hterm_int]
  have hterm_le : ∀ j ∈ Finset.range l,
      (∫ ω, (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
        Set.indicator {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω ∂P) ≤
        (l : ℝ) * cbp.offspringVar ^ 2 / M ^ 2 := by
    intro j _
    have hset : MeasurableSet {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} :=
      measurableSet_lt measurable_const (cbp.measurable_leaveOneOutOffspringSum k l j).norm
    have hind : IndepFun (fun ω ↦ (cbp.centeredOffspring (k - 1) j ω) ^ 2)
        (Set.indicator {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} (fun _ ↦ (1 : ℝ))) P := by
      let S₁ : Set CBPIngredientIdx := {Sum.inl (k - 1, j)}
      let S₂ : Set CBPIngredientIdx :=
        {i | ∃ j' ∈ (Finset.range l).erase j, i = Sum.inl (k - 1, j')}
      have hdisj : Disjoint S₁ S₂ := by
        rw [Set.disjoint_singleton_left]
        rintro ⟨j', hj', h⟩
        have heq := (Prod.mk.inj (Sum.inl.inj h)).2
        exact (Finset.mem_erase.mp hj').1 heq.symm
      have hm1 : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₁]
          (fun ω ↦ (cbp.centeredOffspring (k - 1) j ω) ^ 2) :=
        ((measurable_from_top.comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
            (S := S₁) (i := Sum.inl (k - 1, j)) (mem_singleton _))).sub
          measurable_const).pow_const 2
      have hm2 : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₂]
          (Set.indicator {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} (fun _ ↦ (1 : ℝ))) := by
        have hmeas_s : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₂]
            (cbp.leaveOneOutOffspringSum k l j) :=
          Finset.measurable_sum _ fun j' hj' ↦
            (measurable_from_top.comp
              (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
                (S := S₂) (i := Sum.inl (k - 1, j')) ⟨j', hj', rfl⟩)).sub
              measurable_const
        let m₂ := TauCeti.Probability.blockSigma cbp.ingredient S₂
        have hset2 : @MeasurableSet Ω m₂ {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} :=
          measurableSet_Ioi.preimage hmeas_s.norm
        exact measurable_const.indicator hset2
      exact indep_of_indep_of_le
        (TauCeti.Probability.indep_blockSigma_of_disjoint cbp.iIndep hmeas_ing hdisj)
        hm1.comap_le hm2.comap_le
    change ∫ ω, ((fun ω' ↦ (cbp.centeredOffspring (k - 1) j ω') ^ 2) *
      (Set.indicator {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} (fun _ ↦ (1 : ℝ)))) ω ∂P ≤ _
    rw [hind.integral_mul_eq_mul_integral
      ((cbp.memLp_centeredOffspring (k - 1) j).integrable_sq.aestronglyMeasurable)
      ((measurable_const.indicator hset).aestronglyMeasurable),
      cbp.integral_sq_centeredOffspring, integral_indicator hset, setIntegral_const, smul_eq_mul,
      mul_one]
    have hcheb : M ^ 2 * P.real {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} ≤
        (l : ℝ) * cbp.offspringVar := by
      have hsub : {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} ⊆
          {ω' | M ^ 2 ≤ (cbp.leaveOneOutOffspringSum k l j ω') ^ 2} := fun ω' hω' ↦ by
        simp only [mem_ofPred_eq] at hω' ⊢
        calc M ^ 2 ≤ |cbp.leaveOneOutOffspringSum k l j ω'| ^ 2 :=
              pow_le_pow_left₀ hM.le hω'.le 2
          _ = (cbp.leaveOneOutOffspringSum k l j ω') ^ 2 := sq_abs _
      have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((cbp.memLp_leaveOneOutOffspringSum k l j).integrable_sq) (M ^ 2)
      have hcard : (((Finset.range l).erase j).card : ℝ) ≤ (l : ℝ) := by
        exact_mod_cast (Finset.card_erase_le.trans (Finset.card_range l).le)
      calc M ^ 2 * P.real {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|}
          ≤ M ^ 2 * P.real {ω' | M ^ 2 ≤ (cbp.leaveOneOutOffspringSum k l j ω') ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg M)
        _ ≤ ∫ ω', (cbp.leaveOneOutOffspringSum k l j ω') ^ 2 ∂P := hmark
        _ = (((Finset.range l).erase j).card : ℝ) * cbp.offspringVar :=
            cbp.integral_sq_leaveOneOutOffspringSum k l j
        _ ≤ (l : ℝ) * cbp.offspringVar :=
            mul_le_mul_of_nonneg_right hcard cbp.offspringVar_nonneg
    have hprob_le : P.real {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} ≤
        (l : ℝ) * cbp.offspringVar / M ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos hM)).mpr hcheb
    calc cbp.offspringVar * P.real {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|}
        ≤ cbp.offspringVar * ((l : ℝ) * cbp.offspringVar / M ^ 2) :=
          mul_le_mul_of_nonneg_left hprob_le cbp.offspringVar_nonneg
      _ = (l : ℝ) * cbp.offspringVar ^ 2 / M ^ 2 := by ring
  calc ∑ j ∈ Finset.range l,
      ∫ ω, (cbp.centeredOffspring (k - 1) j ω) ^ 2 *
        Set.indicator {ω' | M < |cbp.leaveOneOutOffspringSum k l j ω'|} 1 ω ∂P
      ≤ ∑ _ ∈ Finset.range l, ((l : ℝ) * cbp.offspringVar ^ 2 / M ^ 2) :=
        Finset.sum_le_sum hterm_le
    _ = (l : ℝ) ^ 2 * cbp.offspringVar ^ 2 / M ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma integral_quad_centeredOffspring_of_ne (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] {k a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d) :
    ∫ ω, cbp.centeredOffspring (k - 1) a ω * cbp.centeredOffspring (k - 1) b ω *
      cbp.centeredOffspring (k - 1) c ω * cbp.centeredOffspring (k - 1) d ω ∂P =
      if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then cbp.offspringVar ^ 2 else 0 := by
  have hmeas_ing : ∀ i, Measurable (cbp.ingredient i) := cbp.measurable_ingredient
  by_cases hmatch : (c = a ∧ d = b) ∨ (c = b ∧ d = a)
  · rw [ite_eq_left hmatch]
    have hsq_eq : ∀ ω, cbp.centeredOffspring (k - 1) a ω * cbp.centeredOffspring (k - 1) b ω *
        cbp.centeredOffspring (k - 1) c ω * cbp.centeredOffspring (k - 1) d ω =
        ((fun ω' ↦ (cbp.centeredOffspring (k - 1) a ω') ^ 2) *
          (fun ω' ↦ (cbp.centeredOffspring (k - 1) b ω') ^ 2)) ω := by
      intro ω
      simp only [Pi.mul_apply]
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    simp_rw [hsq_eq]
    have hind : IndepFun (fun ω ↦ (cbp.centeredOffspring (k - 1) a ω) ^ 2)
        (fun ω ↦ (cbp.centeredOffspring (k - 1) b ω) ^ 2) P :=
      (cbp.indepFun_centeredOffspring (fun h ↦ hab (Prod.mk.inj h).2)).comp
        (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [hind.integral_mul_eq_mul_integral
      ((cbp.memLp_centeredOffspring (k - 1) a).integrable_sq.aestronglyMeasurable)
      ((cbp.memLp_centeredOffspring (k - 1) b).integrable_sq.aestronglyMeasurable),
      cbp.integral_sq_centeredOffspring, cbp.integral_sq_centeredOffspring, sq]
  · rw [ite_eq_right hmatch]
    have h_iso : (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) := by
      by_cases hac : a = c
      · subst hac
        by_cases had : a = d
        · exact absurd had hcd
        · exact Or.inr ⟨hab.symm, fun hbd ↦ hmatch (Or.inl ⟨rfl, hbd.symm⟩)⟩
      · by_cases had : a = d
        · subst had
          exact Or.inr ⟨fun hbc ↦ hmatch (Or.inr ⟨hbc.symm, rfl⟩), hab.symm⟩
        · exact Or.inl ⟨hac, had⟩
    rcases h_iso with ⟨hac, had⟩ | ⟨hbc, hbd⟩
    · have hind : IndepFun (cbp.centeredOffspring (k - 1) a)
          (fun ω ↦ cbp.centeredOffspring (k - 1) b ω * cbp.centeredOffspring (k - 1) c ω *
            cbp.centeredOffspring (k - 1) d ω) P := by
        let S₁ : Set CBPIngredientIdx := {Sum.inl (k - 1, a)}
        let S₂ : Set CBPIngredientIdx :=
          {Sum.inl (k - 1, b), Sum.inl (k - 1, c), Sum.inl (k - 1, d)}
        have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂, hab, hac, had]
        have hm1 : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₁]
            (cbp.centeredOffspring (k - 1) a) :=
          (measurable_from_top.comp
            (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
              (S := S₁) (i := Sum.inl (k - 1, a)) (mem_singleton _))).sub measurable_const
        have hm2 : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₂]
            (fun ω ↦ cbp.centeredOffspring (k - 1) b ω * cbp.centeredOffspring (k - 1) c ω *
              cbp.centeredOffspring (k - 1) d ω) := by
          have hm_b : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₂]
                (cbp.centeredOffspring (k - 1) b) :=
            (measurable_from_top.comp
              (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
                (S := S₂) (i := Sum.inl (k - 1, b)) (by simp [S₂]))).sub measurable_const
          have hm_c : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₂]
                (cbp.centeredOffspring (k - 1) c) :=
            (measurable_from_top.comp
              (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
                (S := S₂) (i := Sum.inl (k - 1, c)) (by simp [S₂]))).sub measurable_const
          have hm_d : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₂]
                (cbp.centeredOffspring (k - 1) d) :=
            (measurable_from_top.comp
              (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
                (S := S₂) (i := Sum.inl (k - 1, d)) (by simp [S₂]))).sub measurable_const
          exact (hm_b.mul hm_c).mul hm_d
        exact indep_of_indep_of_le
          (TauCeti.Probability.indep_blockSigma_of_disjoint cbp.iIndep hmeas_ing hdisj)
          hm1.comap_le hm2.comap_le
      have hreas : ∀ ω, cbp.centeredOffspring (k - 1) a ω * cbp.centeredOffspring (k - 1) b ω *
          cbp.centeredOffspring (k - 1) c ω * cbp.centeredOffspring (k - 1) d ω =
          (cbp.centeredOffspring (k - 1) a *
            (fun ω' ↦ cbp.centeredOffspring (k - 1) b ω' * cbp.centeredOffspring (k - 1) c ω' *
              cbp.centeredOffspring (k - 1) d ω')) ω := fun _ ↦ by
        simp only [Pi.mul_apply]; ring
      simp_rw [hreas]
      rw [hind.integral_mul_eq_mul_integral
        ((cbp.memLp_centeredOffspring (k - 1) a).integrable one_le_two).aestronglyMeasurable
        ((((cbp.measurable_centeredOffspring (k - 1) b).mul
          (cbp.measurable_centeredOffspring (k - 1) c)).mul
          (cbp.measurable_centeredOffspring (k - 1) d)).aestronglyMeasurable),
        cbp.integral_centeredOffspring, zero_mul]
    · have hind : IndepFun (cbp.centeredOffspring (k - 1) b)
          (fun ω ↦ cbp.centeredOffspring (k - 1) a ω * cbp.centeredOffspring (k - 1) c ω *
            cbp.centeredOffspring (k - 1) d ω) P := by
        let S₁ : Set CBPIngredientIdx := {Sum.inl (k - 1, b)}
        let S₂ : Set CBPIngredientIdx :=
          {Sum.inl (k - 1, a), Sum.inl (k - 1, c), Sum.inl (k - 1, d)}
        have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂, hab.symm, hbc, hbd]
        have hm1 : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₁]
            (cbp.centeredOffspring (k - 1) b) :=
          (measurable_from_top.comp
            (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
              (S := S₁) (i := Sum.inl (k - 1, b)) (mem_singleton _))).sub measurable_const
        have hm2 : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₂]
            (fun ω ↦ cbp.centeredOffspring (k - 1) a ω * cbp.centeredOffspring (k - 1) c ω *
              cbp.centeredOffspring (k - 1) d ω) := by
          have hm_a : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₂]
                (cbp.centeredOffspring (k - 1) a) :=
            (measurable_from_top.comp
              (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
                (S := S₂) (i := Sum.inl (k - 1, a)) (by simp [S₂]))).sub measurable_const
          have hm_c : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₂]
                (cbp.centeredOffspring (k - 1) c) :=
            (measurable_from_top.comp
              (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
                (S := S₂) (i := Sum.inl (k - 1, c)) (by simp [S₂]))).sub measurable_const
          have hm_d : Measurable[TauCeti.Probability.blockSigma cbp.ingredient S₂]
                (cbp.centeredOffspring (k - 1) d) :=
            (measurable_from_top.comp
              (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
                (S := S₂) (i := Sum.inl (k - 1, d)) (by simp [S₂]))).sub measurable_const
          exact (hm_a.mul hm_c).mul hm_d
        exact indep_of_indep_of_le
          (TauCeti.Probability.indep_blockSigma_of_disjoint cbp.iIndep hmeas_ing hdisj)
          hm1.comap_le hm2.comap_le
      have hreas : ∀ ω, cbp.centeredOffspring (k - 1) a ω * cbp.centeredOffspring (k - 1) b ω *
          cbp.centeredOffspring (k - 1) c ω * cbp.centeredOffspring (k - 1) d ω =
          (cbp.centeredOffspring (k - 1) b *
            (fun ω' ↦ cbp.centeredOffspring (k - 1) a ω' * cbp.centeredOffspring (k - 1) c ω' *
              cbp.centeredOffspring (k - 1) d ω')) ω := fun _ ↦ by
        simp only [Pi.mul_apply]; ring
      simp_rw [hreas]
      rw [hind.integral_mul_eq_mul_integral
        ((cbp.memLp_centeredOffspring (k - 1) b).integrable one_le_two).aestronglyMeasurable
        ((((cbp.measurable_centeredOffspring (k - 1) a).mul
          (cbp.measurable_centeredOffspring (k - 1) c)).mul
          (cbp.measurable_centeredOffspring (k - 1) d)).aestronglyMeasurable),
        cbp.integral_centeredOffspring, zero_mul]

/-- **Lemma 2.1(2)**: exact second moment of the off-diagonal centered product
sum:
$$E\left[\left(\sum_{j \ne j'} (X_{k-1,j} - m)(X_{k-1,j'} - m)\right)^2\right] =
2 l (l - 1) \sigma^4$$
for all $k \ge 1$ and $l \ge 1$. -/
theorem integral_sq_offDiagOffspringSum_eq (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (k l : ℕ) (hl : 1 ≤ l) :
    ∫ ω, (∑ p ∈ (Finset.range l ×ˢ Finset.range l).filter (fun p ↦ p.1 ≠ p.2),
      ((cbp.offspring (k - 1) p.1 ω : ℝ) - cbp.offspringMean) *
        ((cbp.offspring (k - 1) p.2 ω : ℝ) - cbp.offspringMean)) ^ 2 ∂P =
      2 * (l : ℝ) * ((l : ℝ) - 1) * cbp.offspringVar ^ 2 := by
  let D : Finset (ℕ × ℕ) := (Finset.range l ×ˢ Finset.range l).filter (fun p ↦ p.1 ≠ p.2)
  change ∫ ω, (∑ p ∈ D, cbp.centeredOffspring (k - 1) p.1 ω *
    cbp.centeredOffspring (k - 1) p.2 ω) ^ 2 ∂P = _
  simp_rw [sq, Finset.sum_mul_sum]
  have h_pair_memLp : ∀ p ∈ D, MemLp (fun ω ↦ cbp.centeredOffspring (k - 1) p.1 ω *
      cbp.centeredOffspring (k - 1) p.2 ω) 2 P := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    change MemLp (cbp.centeredOffspring (k - 1) p.1 * cbp.centeredOffspring (k - 1) p.2) 2 P
    rw [memLp_two_iff_integrable_sq
      (((cbp.measurable_centeredOffspring (k - 1) p.1).mul
        (cbp.measurable_centeredOffspring (k - 1) p.2)).aestronglyMeasurable)]
    have hind : IndepFun (fun ω ↦ (cbp.centeredOffspring (k - 1) p.1 ω) ^ 2)
        (fun ω ↦ (cbp.centeredOffspring (k - 1) p.2 ω) ^ 2) P :=
      (cbp.indepFun_centeredOffspring (fun h ↦ hp_ne (Prod.mk.inj h).2)).comp
        (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hsq : ∀ ω, ((cbp.centeredOffspring (k - 1) p.1 *
        cbp.centeredOffspring (k - 1) p.2) ω) ^ 2 =
        ((fun ω' ↦ (cbp.centeredOffspring (k - 1) p.1 ω') ^ 2) *
          (fun ω' ↦ (cbp.centeredOffspring (k - 1) p.2 ω') ^ 2)) ω := fun _ ↦ by
      simp only [Pi.mul_apply]; ring
    simp_rw [hsq]
    exact hind.integrable_mul
      ((cbp.memLp_centeredOffspring (k - 1) p.1).integrable_sq)
      ((cbp.memLp_centeredOffspring (k - 1) p.2).integrable_sq)
  have hint_quad : ∀ p ∈ D, ∀ q ∈ D,
      Integrable (fun ω ↦ (cbp.centeredOffspring (k - 1) p.1 ω *
        cbp.centeredOffspring (k - 1) p.2 ω) *
        (cbp.centeredOffspring (k - 1) q.1 ω *
          cbp.centeredOffspring (k - 1) q.2 ω)) P :=
    fun p hp q hq ↦ (h_pair_memLp p hp).integrable_mul (h_pair_memLp q hq)
  rw [integral_finsetSum _
    fun p hp ↦ integrable_finsetSum _ fun q hq ↦ hint_quad p hp q hq]
  have hrow : ∀ p ∈ D,
      (∫ ω, ∑ q ∈ D, (cbp.centeredOffspring (k - 1) p.1 ω *
        cbp.centeredOffspring (k - 1) p.2 ω) *
        (cbp.centeredOffspring (k - 1) q.1 ω *
          cbp.centeredOffspring (k - 1) q.2 ω) ∂P) = 2 * cbp.offspringVar ^ 2 := by
    intro p hp
    rw [integral_finsetSum _ fun q hq ↦ hint_quad p hp q hq]
    have hp_mem := Finset.mem_filter.mp hp
    have hp1 : p.1 ∈ Finset.range l := (Finset.mem_product.mp hp_mem.1).1
    have hp2 : p.2 ∈ Finset.range l := (Finset.mem_product.mp hp_mem.1).2
    have hp_ne : p.1 ≠ p.2 := hp_mem.2
    have hp_swap : (p.2, p.1) ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hp_ne.symm⟩
    have hne_swap : p ≠ (p.2, p.1) := fun h ↦ hp_ne (congrArg Prod.fst h)
    have hterm_q : ∀ q ∈ D,
        (∫ ω, (cbp.centeredOffspring (k - 1) p.1 ω * cbp.centeredOffspring (k - 1) p.2 ω) *
          (cbp.centeredOffspring (k - 1) q.1 ω * cbp.centeredOffspring (k - 1) q.2 ω) ∂P) =
          if q = p ∨ q = (p.2, p.1) then cbp.offspringVar ^ 2 else 0 := by
      intro q hq
      have hq_ne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have hassoc : ∀ ω, (cbp.centeredOffspring (k - 1) p.1 ω *
          cbp.centeredOffspring (k - 1) p.2 ω) *
          (cbp.centeredOffspring (k - 1) q.1 ω * cbp.centeredOffspring (k - 1) q.2 ω) =
          cbp.centeredOffspring (k - 1) p.1 ω * cbp.centeredOffspring (k - 1) p.2 ω *
            cbp.centeredOffspring (k - 1) q.1 ω *
            cbp.centeredOffspring (k - 1) q.2 ω := fun _ ↦ by ring
      simp_rw [hassoc]
      rw [cbp.integral_quad_centeredOffspring_of_ne hp_ne hq_ne]
      have hiff : ((q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1)) ↔
          (q = p ∨ q = (p.2, p.1)) := by
        cases p; cases q; simp [Prod.mk.injEq]
      simp [hiff]
    rw [Finset.sum_congr rfl hterm_q, ← Finset.sum_filter,
      show D.filter (fun q ↦ q = p ∨ q = (p.2, p.1)) = {p, (p.2, p.1)} by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun h1 ↦ h1 ▸ hp) (fun h2 ↦ h2 ▸ hp_swap), h⟩⟩,
      Finset.sum_pair hne_swap]
    ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  have hD_card : D.card = l * (l - 1) := by
    let diag : Finset (ℕ × ℕ) := (Finset.range l).image (fun j ↦ (j, j))
    have hdiag_sub : diag ⊆ Finset.range l ×ˢ Finset.range l := by
      rintro ⟨a, b⟩ hab
      rcases Finset.mem_image.mp hab with ⟨j, hj, h⟩
      cases h
      exact Finset.mem_product.mpr ⟨hj, hj⟩
    have hD_eq : D = (Finset.range l ×ˢ Finset.range l) \ diag := by
      ext ⟨a, b⟩
      simp only [D, diag, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product,
        Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hab, hne⟩
        refine ⟨hab, ?_⟩
        rintro ⟨j, _, h⟩
        cases h
        exact hne rfl
      · rintro ⟨hab, hnd⟩
        refine ⟨hab, fun heq ↦ hnd ⟨a, hab.1, by simp [heq]⟩⟩
    rw [hD_eq, Finset.card_sdiff_of_subset hdiag_sub,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_product, Finset.card_range]
    have hmul_sub : l * (l - 1) = l * l - l := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  rw [hD_card, Nat.cast_mul, Nat.cast_sub hl, Nat.cast_one]
  ring

end ControlledBranchingProcess

end Papers.arxiv_2112_09887

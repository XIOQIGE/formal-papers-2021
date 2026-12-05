module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2109_02817.SampleSplitting

/-!
# Exact Finite-Sample Distribution of $Q_n$ — Theorem 4.1

This module establishes the exact finite-sample conditional probability mass function of the
follow-up statistic $Q_n$ (and $n Q_n$) given $\{0 < M_u(n) < M(n)\}$ for Ross Maller, Sidney
Resnick, and Soudabeh Shemehsavar, *Exact and Asymptotic Tests for Sufficient Followup in Censored
Survival Data* (`arXiv:2109.02817`, Section 4, Theorem 4.1 `\label{thQ}`).

## Main declarations

- `Papers.arxiv_2109_02817.finiteSampleA`, `finiteSampleB`: exact Case A and Case B
  numerator integrals $A_n(k)$ and $B_n(k)$ (Eqs. (4.8), (4.9)).
- `Papers.arxiv_2109_02817.denomFn_eq_measureReal_event`: exact denominator formula
  $D_n = P(0 < M_u(n) < M(n))$ (Eq. (4.10)).
- `Papers.arxiv_2109_02817.cond_followupCount_eq`, `cond_followupStat_eq`: Theorem 4.1
  (Eq. (4.7)).
- `Papers.arxiv_2109_02817.finiteSampleA_eq_iterated`,
  `finiteSampleB_eq_iterated`, `finiteSampleA_eq_iterated_of_rightEndpoint`,
  `finiteSampleB_eq_iterated_of_rightEndpoint`: iterated-integral forms of $A_n(k)$ and $B_n(k)$.

## Source correspondence

- Theorem 4.1, Eqs. (4.7)–(4.10): Section 4 exact finite-sample distribution of $Q_n$ and its
  iterated-integral representations.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2109_02817

section Theorem41

private lemma integrableOn_binomial_jointMaxLawMeasure (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n m k : ℕ)
    {qFun : ℝ → ℝ → unitInterval} (hqFun_meas : Measurable fun z : ℝ × ℝ ↦ qFun z.1 z.2)
    (S : Set (ℝ × ℝ)) :
    IntegrableOn (fun z : ℝ × ℝ ↦ (binomial m (qFun z.1 z.2)).real {k}) S
      (jointMaxLawMeasure μF μG p n) := by
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
  refine Integrable.integrableOn (Integrable.of_bound
    ((measurable_binomial_real_singleton m k).comp hqFun_meas).aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ ?_))
  rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one

/-- Case A numerator $A_n(k)$ from Eq. `\label{Qdis3}`, integrated against
`jointMaxLawMeasure μF μG p n` over `{z | 2 * z.1 ≤ z.2}`. -/
def finiteSampleA (μF μG : Measure ℝ) (p : ℝ) (n k : ℕ) : ℝ :=
  ∫ z in {z : ℝ × ℝ | 2 * z.1 ≤ z.2},
    (binomial (n - 2) (rhoAUnit μF μG p z.1 z.2)).real {k} ∂(jointMaxLawMeasure μF μG p n)

/-- Definitional unfolding of `finiteSampleA`. -/
theorem finiteSampleA_def (μF μG : Measure ℝ) (p : ℝ) (n k : ℕ) :
    finiteSampleA μF μG p n k =
      ∫ z in {z : ℝ × ℝ | 2 * z.1 ≤ z.2},
        (binomial (n - 2) (rhoAUnit μF μG p z.1 z.2)).real {k}
        ∂(jointMaxLawMeasure μF μG p n) := rfl

/-- Case B numerator $B_n(k)$ from Eq. `\label{Qdis2}`, integrated against
`jointMaxLawMeasure μF μG p n` over `{z | z.2 < 2 * z.1}`. -/
def finiteSampleB (μF μG : Measure ℝ) (p : ℝ) (n k : ℕ) : ℝ :=
  ∫ z in {z : ℝ × ℝ | z.2 < 2 * z.1},
    (binomial (n - 2) (rhoBUnit μF μG p z.1 z.2)).real {k} ∂(jointMaxLawMeasure μF μG p n)

/-- Definitional unfolding of `finiteSampleB`. -/
theorem finiteSampleB_def (μF μG : Measure ℝ) (p : ℝ) (n k : ℕ) :
    finiteSampleB μF μG p n k =
      ∫ z in {z : ℝ × ℝ | z.2 < 2 * z.1},
        (binomial (n - 2) (rhoBUnit μF μG p z.1 z.2)).real {k}
        ∂(jointMaxLawMeasure μF μG p n) := rfl

/-- Decomposition of the unconditional integral of `binomial (n - 2) (rhoUnit ...)` into
`finiteSampleA + finiteSampleB`. -/
theorem finiteSampleA_add_finiteSampleB (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    finiteSampleA μF μG p n k + finiteSampleB μF μG p n k =
      ∫ z, (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
        ∂(jointMaxLawMeasure μF μG p n) := by
  let SA : Set (ℝ × ℝ) := {z | 2 * z.1 ≤ z.2}
  let SB : Set (ℝ × ℝ) := {z | z.2 < 2 * z.1}
  have hSA_meas : MeasurableSet SA :=
    measurableSet_le (measurable_const.mul measurable_fst) measurable_snd
  have hSB_meas : MeasurableSet SB :=
    measurableSet_lt measurable_snd (measurable_const.mul measurable_fst)
  have hdisj : Disjoint SA SB :=
    Set.disjoint_left.mpr fun z (h1 : 2 * z.1 ≤ z.2) (h2 : z.2 < 2 * z.1) ↦ h1.not_gt h2
  have hunion : SA ∪ SB = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, SA, SB]
    exact le_or_gt _ _
  have hA : finiteSampleA μF μG p n k =
      ∫ z in SA, (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
        ∂(jointMaxLawMeasure μF μG p n) := by
    rw [finiteSampleA_def]
    exact setIntegral_congr_fun hSA_meas fun z hz ↦ by rw [rhoUnit_of_le μF μG p hz]
  have hB : finiteSampleB μF μG p n k =
      ∫ z in SB, (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
        ∂(jointMaxLawMeasure μF μG p n) := by
    rw [finiteSampleB_def]
    exact setIntegral_congr_fun hSB_meas fun z hz ↦ by rw [rhoUnit_of_lt μF μG p hz]
  rw [hA, hB, ← setIntegral_union hdisj hSB_meas
    (integrableOn_binomial_jointMaxLawMeasure μF μG hp0 hp1 n (n - 2) k
      (measurable_rhoUnit μF μG hp0 hp1) SA)
    (integrableOn_binomial_jointMaxLawMeasure μF μG hp0 hp1 n (n - 2) k
      (measurable_rhoUnit μF μG hp0 hp1) SB),
    hunion, setIntegral_univ]

/-- Exact formula for $D_n = P(0 < M_u(n) < M(n))$ from Eq. `\label{Qdis4}`. -/
theorem denomFn_eq_measureReal_event (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (sampleMeasure n μF μG p).real
        {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω} =
      denomFn μF μG p n := by
  let ν := obsPairMeasure μF μG p
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  let _ := isProbabilityMeasure_obsPairMeasure μF μG hp0 hp1
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0 hp1
  let P_pi := obsPairPiMeasure n μF μG p
  have hPpi_prob : IsProbabilityMeasure P_pi := by
    dsimp only [P_pi]; rw [obsPairPiMeasure_def]; infer_instance
  let E_mid : Set (Fin n → ℝ × Bool) :=
    {y | 0 < pairMaxUncensored y ∧ pairMaxUncensored y < pairMaxTime y}
  let E_zero : Set (Fin n → ℝ × Bool) := {y | ∀ i : Fin n, (y i).2 = false}
  let F_max (ℓ : Fin n) : Set (Fin n → ℝ × Bool) :=
    {y | 0 < (y ℓ).1 ∧ (y ℓ).2 = true ∧ ∀ j : Fin n, j ≠ ℓ → (y j).1 < (y ℓ).1}
  let E_eq : Set (Fin n → ℝ × Bool) := ⋃ ℓ : Fin n, F_max ℓ
  have hE_mid_meas : MeasurableSet E_mid :=
    (measurableSet_lt measurable_const measurable_pairMaxUncensored).inter
      (measurableSet_lt measurable_pairMaxUncensored measurable_pairMaxTime)
  have hF_meas (ℓ : Fin n) : MeasurableSet (F_max ℓ) := by
    have heq : F_max ℓ = {y : Fin n → ℝ × Bool | 0 < (y ℓ).1} ∩
        ({y | (y ℓ).2 = true} ∩ ⋂ j : Fin n, {y | j ≠ ℓ → (y j).1 < (y ℓ).1}) := by
      ext y; simp [F_max]
    rw [heq]
    refine (measurableSet_lt measurable_const
        (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) ℓ))).inter
      (((measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) ℓ))
          (measurableSet_singleton true)).inter (MeasurableSet.iInter fun (j : Fin n) ↦ ?_))
    by_cases hj : j = ℓ
    · simp [hj]
    · simp only [forall_prop_of_true hj]
      exact measurableSet_lt
        (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) j))
        (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) ℓ))
  have hdisj_F : Pairwise (Disjoint on F_max) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ (hy1.2.2 _ hne.symm).asymm (hy2.2.2 _ hne)
  have hdisj_zm : Disjoint E_zero E_mid := Set.disjoint_left.mpr fun y hz hm ↦ by
    have hU : pairUncensoredFinset y = ∅ := by
      ext i; simp [pairUncensoredFinset_def, hz i]
    change 0 < pairMaxUncensored y ∧ pairMaxUncensored y < pairMaxTime y at hm
    rw [pairMaxUncensored_def, hU, dite_eq_right Finset.not_nonempty_empty] at hm
    exact (lt_irrefl 0 hm.1).elim
  have hdisj_ze : Disjoint E_zero E_eq := Set.disjoint_left.mpr fun y hz he ↦ by
    obtain ⟨ℓ, hyℓ⟩ := Set.mem_iUnion.mp he; have := hz ℓ; rw [hyℓ.2.1] at this; contradiction
  have hdisj_me : Disjoint E_mid E_eq := Set.disjoint_left.mpr fun y hm he ↦ by
    obtain ⟨ℓ, hyℓ⟩ := Set.mem_iUnion.mp he
    have hM : pairMaxTime y = (y ℓ).1 := by
      rw [pairMaxTime_def, dite_eq_left ⟨ℓ, Finset.mem_univ ℓ⟩]
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
        (Finset.le_sup' (fun i ↦ (y i).1) (Finset.mem_univ ℓ))
      by_cases hj : j = ℓ
      · rw [hj]
      · exact (hyℓ.2.2 j hj).le
    have hMu : (y ℓ).1 ≤ pairMaxUncensored y := by
      rw [pairMaxUncensored_def,
        dite_eq_left ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hyℓ.2.1⟩⟩]
      exact Finset.le_sup' (fun i ↦ (y i).1) (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hyℓ.2.1⟩)
    linarith [hm.2, hM]
  have hae_cover : ∀ᵐ y ∂P_pi, y ∈ E_zero ∪ E_mid ∪ E_eq := by
    filter_upwards [ae_obsPairPiMeasure_good μF μG hp0 hp1 n] with y ⟨hpos, hdist⟩
    by_cases hU : (pairUncensoredFinset y).Nonempty
    · obtain ⟨ℓ, hℓ_mem, hℓ_eq⟩ := Finset.exists_mem_eq_sup' hU (fun i ↦ (y i).1)
      have hMu : pairMaxUncensored y = (y ℓ).1 := by
        rw [pairMaxUncensored_def, dite_eq_left hU, hℓ_eq]
      have hFne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨ℓ, Finset.mem_univ ℓ⟩
      have hle : pairMaxUncensored y ≤ pairMaxTime y := by
        rw [hMu, pairMaxTime_def, dite_eq_left hFne]
        exact Finset.le_sup' (fun i ↦ (y i).1) (Finset.mem_univ ℓ)
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inl (Or.inr ⟨hMu ▸ hpos ℓ, hlt⟩)
      · refine Or.inr (Set.mem_iUnion.mpr
          ⟨ℓ, hpos ℓ, (Finset.mem_filter.mp hℓ_mem).2, fun j hj ↦ ?_⟩)
        have hj_le : (y j).1 ≤ pairMaxTime y := by
          rw [pairMaxTime_def, dite_eq_left hFne]
          exact Finset.le_sup' (fun i ↦ (y i).1) (Finset.mem_univ j)
        rw [← heq, hMu] at hj_le; exact lt_of_le_of_ne hj_le (hdist j ℓ hj)
    · refine Or.inl (Or.inl fun i ↦ ?_)
      cases hci : (y i).2
      · rfl
      · exact (hU ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩).elim
  have hsum_prob : P_pi.real E_zero + P_pi.real E_mid + P_pi.real E_eq = 1 := by
    have huniv : P_pi (E_zero ∪ E_mid ∪ E_eq) = 1 := by
      have heq : (E_zero ∪ E_mid ∪ E_eq : Set (Fin n → ℝ × Bool)) =ᵐ[P_pi] Set.univ :=
        hae_cover.mono fun _ hy ↦ ⟨fun _ ↦ trivial, fun _ ↦ hy⟩
      exact (measure_congr heq).trans measure_univ
    rw [measure_union (Disjoint.union_left hdisj_ze hdisj_me) (MeasurableSet.iUnion hF_meas),
      measure_union hdisj_zm hE_mid_meas] at huniv
    have h1 := congrArg ENNReal.toReal huniv
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one] at h1
    exact h1
  have hzero_val :
      P_pi.real E_zero = (∫ z in Set.Ioi (0 : ℝ), improperSurvival μF p z ∂μG) ^ n := by
    have hE0 : E_zero = Set.univ.pi fun _ : Fin n ↦ Set.univ ×ˢ {false} := by ext y; simp [E_zero]
    rw [measureReal_def, hE0,
      show P_pi = Measure.pi fun _ : Fin n ↦ ν from obsPairPiMeasure_def n μF μG p,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    congr 1
    rw [show ν (Set.univ ×ˢ {false}) = ∫⁻ y in Set.univ ×ˢ {false}, (1 : ℝ≥0∞) ∂ν by simp,
      lintegral_obsPairMeasure_false μF μG hp0 hp1 measurable_const]
    simp_rw [mul_one]
    have hnot : {a : ℝ | ¬ (0 < a)} = Set.Iic 0 := by ext x; simp [not_lt]
    have hae_pos : (Set.univ : Set ℝ) =ᵐ[μG] Set.Ioi 0 :=
      (ae_iff.mpr (hnot ▸ measure_Iic_zero μG)).mono fun x (hx : 0 < x) ↦ by simp [hx]
    rw [← setLIntegral_univ, setLIntegral_congr hae_pos,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_improperSurvival_measure μF μG hp0 hp1).integrableOn
        (ae_of_all _ fun z ↦ improperSurvival_nonneg hp1 z),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun z _ ↦
        improperSurvival_nonneg hp1 z)]
  have heq_val : P_pi.real E_eq =
      (n : ℝ) * p * ∫ t in Set.Ioi (0 : ℝ), obsCdf μF μG p t ^ (n - 1) * survivalFun μG t ∂μF := by
    rcases n with _ | m
    · have hE0 : E_eq = ∅ := by ext y; simp [E_eq]
      simp [hE0]
    · have hF_val (ℓ : Fin (m + 1)) : P_pi (F_max ℓ) = ENNReal.ofReal
          (p * ∫ t in Set.Ioi (0 : ℝ), obsCdf μF μG p t ^ m * survivalFun μG t ∂μF) := by
        let e : (Fin (m + 1) → ℝ × Bool) ≃ᵐ (ℝ × Bool) × (Fin m → ℝ × Bool) :=
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × Bool) ℓ
        have hmp : MeasurePreserving e P_pi (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) := by
          dsimp only [P_pi]; rw [obsPairPiMeasure_def]
          exact measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) ℓ
        let W : Set ((ℝ × Bool) × (Fin m → ℝ × Bool)) :=
          {w | 0 < w.1.1 ∧ w.1.2 = true ∧ ∀ j : Fin m, (w.2 j).1 < w.1.1}
        have hW_meas : MeasurableSet W := by
          have heq : W = {w : (ℝ × Bool) × (Fin m → ℝ × Bool) | 0 < w.1.1} ∩
              ({w | w.1.2 = true} ∩ ⋂ j : Fin m, {w | (w.2 j).1 < w.1.1}) := by
            ext w; simp [W]
          rw [heq]
          exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
            (((measurable_snd.comp measurable_fst) (measurableSet_singleton true)).inter
              (MeasurableSet.iInter fun j ↦
                measurableSet_lt (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
                  (measurable_fst.comp measurable_fst)))
        have hpre : F_max ℓ = e ⁻¹' W := by
          ext y
          simp only [F_max, W, Set.mem_preimage, Set.mem_ofPred_eq, e,
            MeasurableEquiv.piFinSuccAbove_apply]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun j ↦ h3 (ℓ.succAbove j) (ℓ.succAbove_ne j)⟩,
            fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun j hj ↦ by
              obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; exact h3 k⟩⟩
        rw [hpre, hmp.measure_preimage hW_meas.nullMeasurableSet, Measure.prod_apply hW_meas]
        have hsec (y₁ : ℝ × Bool) :
            (Measure.pi fun _ : Fin m ↦ ν) (Prod.mk y₁ ⁻¹' W) =
              if 0 < y₁.1 ∧ y₁.2 = true then
                (ENNReal.ofReal (obsCdf μF μG p y₁.1)) ^ m else 0 := by
          by_cases hy : 0 < y₁.1 ∧ y₁.2 = true
          · rw [ite_eq_left hy, show Prod.mk y₁ ⁻¹' W = Set.univ.pi fun _ : Fin m ↦
                {v : ℝ × Bool | v.1 < y₁.1} from by ext z; simp [W, hy],
              Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              obsPairMeasure_fst_lt μF μG hp0 hp1 y₁.1]
          · rw [ite_eq_right hy, show Prod.mk y₁ ⁻¹' W = ∅ from by
              ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, W]
              exact fun h ↦ hy ⟨h.1, h.2.1⟩, measure_empty]
        simp_rw [hsec]
        have hf_meas : Measurable ((Set.Ioi (0 : ℝ)).indicator
            fun t ↦ (ENNReal.ofReal (obsCdf μF μG p t)) ^ m) :=
          ((ENNReal.measurable_ofReal.comp
            (measurable_obsCdf μF μG hp0 hp1)).pow_const m).indicator measurableSet_Ioi
        dsimp only [ν]
        rw [show (fun y₁ : ℝ × Bool ↦ if 0 < y₁.1 ∧ y₁.2 = true then
              (ENNReal.ofReal (obsCdf μF μG p y₁.1)) ^ m else 0) =
            (Set.univ ×ˢ ({true} : Set Bool)).indicator (fun y₁ ↦ (Set.Ioi (0 : ℝ)).indicator
              (fun t ↦ (ENNReal.ofReal (obsCdf μF μG p t)) ^ m) y₁.1) from by
                ext ⟨t, b⟩; cases b <;> by_cases ht : (0 : ℝ) < t <;> simp [ht],
          lintegral_indicator (MeasurableSet.univ.prod (measurableSet_singleton true)),
          lintegral_obsPairMeasure_true μF μG hp0 hp1 hf_meas]
        have hcongr : ∫⁻ t, ENNReal.ofReal (p * survivalFun μG t) *
              (Set.Ioi (0 : ℝ)).indicator
                (fun t ↦ (ENNReal.ofReal (obsCdf μF μG p t)) ^ m) t ∂μF =
            ∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (p * (obsCdf μF μG p t ^ m * survivalFun μG t)) ∂μF := by
          rw [← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
              ← ENNReal.ofReal_pow (obsCdf_nonneg μF μG hp0 t),
              ← ENNReal.ofReal_mul (mul_nonneg hp0 (survivalFun_nonneg μG t))]
            congr 1; ring
          · simp [ht]
        have hint_prod : IntegrableOn (fun t ↦ obsCdf μF μG p t ^ m * survivalFun μG t)
            (Set.Ioi 0) μF := by
          refine Integrable.integrableOn (Integrable.of_bound
            (((measurable_obsCdf μF μG hp0 hp1).pow_const m).mul
              (measurable_survivalFun μG)).aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_))
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (obsCdf_nonneg μF μG hp0 t) _)
            (survivalFun_nonneg μG t))]
          exact (mul_le_of_le_one_left (survivalFun_nonneg μG t)
            (pow_le_one₀ (obsCdf_nonneg μF μG hp0 t) (obsCdf_le_one μF μG hp1 t))).trans
            (survivalFun_le_one μG t)
        rw [hcongr, ← integral_const_mul]
        exact (ofReal_integral_eq_lintegral_ofReal (hint_prod.const_mul p) (ae_of_all _ fun t ↦
          mul_nonneg hp0 (mul_nonneg (pow_nonneg (obsCdf_nonneg μF μG hp0 t) _)
            (survivalFun_nonneg μG t)))).symm
      rw [measureReal_def]; dsimp only [E_eq]; rw [measure_iUnion hdisj_F hF_meas, tsum_fintype]
      simp_rw [hF_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (mul_nonneg hp0 (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
          mul_nonneg (pow_nonneg (obsCdf_nonneg μF μG hp0 t) _) (survivalFun_nonneg μG t)))]
      simp only [Nat.add_sub_cancel]; ring
  have hmid_sample : (sampleMeasure n μF μG p).real
        {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω} =
      P_pi.real E_mid := by
    have hpre : {ω : Fin n → (ℝ × Bool) × ℝ |
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω} =
        (fun ω i ↦ obsPair (ω i)) ⁻¹' E_mid := by
      ext ω; simp [E_mid, pairMaxUncensored_obsPair, pairMaxTime_obsPair]
    rw [measureReal_def, measureReal_def, hpre,
      sampleMeasure_event_eq_obsPairPiMeasure μF μG hp0 hp1 n _ hE_mid_meas]
  rw [hmid_sample, denomFn_def]; linarith [hsum_prob, hzero_val, heq_val]

/-- Theorem 4.1 (`\label{thQ}`, Eq. `\label{Qdis}`): conditional probability mass function of
`followupCount ω` ($n Q_n$) given `{0 < M_u(n) < M(n)}` for `2 < n` and `0 < denomFn μF μG p n`
(generalizing `\label{thQ}` from `k ≤ n - 2` to all `k : ℕ`). -/
theorem cond_followupCount_eq (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n k : ℕ} (hn : 2 < n)
    (hD : 0 < denomFn μF μG p n) :
    (cond (sampleMeasure n μF μG p)
        {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}).real
        {ω | followupCount ω = k} =
      (finiteSampleA μF μG p n k + finiteSampleB μF μG p n k) / denomFn μF μG p n := by
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0 hp1
  let E : Set (Fin n → (ℝ × Bool) × ℝ) :=
    {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_const measurable_sampleMaxUncensored).inter
      (measurableSet_lt measurable_sampleMaxUncensored measurable_sampleMaxTime)
  have hnum : (sampleMeasure n μF μG p).real (E ∩ {ω | followupCount ω = k}) =
      finiteSampleA μF μG p n k + finiteSampleB μF μG p n k := by
    have hset : E ∩ {ω | followupCount ω = k} =
        {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ (Set.univ : Set (ℝ × ℝ)) ∧
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
          followupCount ω = k} := by ext ω; simp [E, and_assoc]
    rw [hset, measureReal_followupCount_eq_of_mem μF μG hp0 hp1 hn MeasurableSet.univ,
      setIntegral_univ, finiteSampleA_add_finiteSampleB μF μG hp0 hp1 n k]
  have hmul : (cond (sampleMeasure n μF μG p) E).real {ω | followupCount ω = k} *
      denomFn μF μG p n = finiteSampleA μF μG p n k + finiteSampleB μF μG p n k := by
    rw [measureReal_def, cond_apply hE_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, denomFn_eq_measureReal_event μF μG hp0 hp1 n,
      hnum, mul_comm _ (finiteSampleA μF μG p n k + finiteSampleB μF μG p n k), mul_assoc,
      inv_mul_cancel₀ hD.ne', mul_one]
  exact eq_div_of_mul_eq hD.ne' hmul

/-- Theorem 4.1 (`\label{thQ}`, Eq. `\label{Qdis}`) written directly for `followupStat ω = k / n`.
-/
theorem cond_followupStat_eq (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n k : ℕ} (hn : 2 < n)
    (hD : 0 < denomFn μF μG p n) :
    (cond (sampleMeasure n μF μG p)
        {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}).real
        {ω | followupStat ω = (k : ℝ) / n} =
      (finiteSampleA μF μG p n k + finiteSampleB μF μG p n k) / denomFn μF μG p n := by
  have hset : {ω : Fin n → (ℝ × Bool) × ℝ | followupStat ω = (k : ℝ) / n} =
      {ω | followupCount ω = k} := by
    ext ω; have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Set.mem_ofPred_eq, followupStat_def]; rw [div_left_inj₀ hn0, Nat.cast_inj]
  rw [hset]; exact cond_followupCount_eq μF μG hp0 hp1 hn hD

private lemma jointMaxLawMeasure_fst_eq_null (μF μG : Measure ℝ)
    [IsFiniteMeasure μG] [NullSingletonClass μF] (p : ℝ) (n : ℕ) (c : ℝ) :
    jointMaxLawMeasure μF μG p n {z : ℝ × ℝ | z.1 = c} = 0 := by
  refine withDensity_absolutelyContinuous (μF.prod μG) _ ?_
  rw [show {z : ℝ × ℝ | z.1 = c} = ({c} : Set ℝ) ×ˢ Set.univ from by ext ⟨a, b⟩; simp,
    Measure.prod_prod, measure_singleton, zero_mul]

private lemma jointMaxLawMeasure_snd_eq_two_mul_fst_null (μF μG : Measure ℝ)
    [IsProbabilityMeasure μG] [NullSingletonClass μG]
    (p : ℝ) (n : ℕ) :
    jointMaxLawMeasure μF μG p n {z : ℝ × ℝ | z.2 = 2 * z.1} = 0 := by
  refine withDensity_absolutelyContinuous (μF.prod μG) _ ?_
  have hm : MeasurableSet {z : ℝ × ℝ | z.2 = 2 * z.1} :=
    measurableSet_eq_fun measurable_snd (measurable_const.mul measurable_fst)
  rw [Measure.prod_apply hm]
  have hsec (t : ℝ) : μG (Prod.mk t ⁻¹' {z : ℝ × ℝ | z.2 = 2 * z.1}) = 0 := by
    rw [show Prod.mk t ⁻¹' {z : ℝ × ℝ | z.2 = 2 * z.1} = {2 * t} from by ext x; simp,
      measure_singleton]
  simp_rw [hsec, lintegral_zero]

/-- Set-integral equivalence for $A_n(k)$ (Eq. `\label{Qdis3}`) over
$[0, \tau_H / 2] \times [2t, \tau_H]$ when `rightEndpoint (obsMeasure μF μG p) = (τH : EReal)`. -/
theorem finiteSampleA_eq_setIntegral_of_rightEndpoint (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τH : ℝ}
    (hτH : rightEndpoint (obsMeasure μF μG p) = (τH : EReal)) (n k : ℕ) :
    finiteSampleA μF μG p n k =
      ∫ z in {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 (τH / 2) ∧ z.2 ∈ Set.Icc (2 * z.1) τH},
        (binomial (n - 2) (rhoAUnit μF μG p z.1 z.2)).real {k}
        ∂(jointMaxLawMeasure μF μG p n) := by
  rw [finiteSampleA_def]
  refine setIntegral_congr_set ?_
  filter_upwards [ae_le_of_rightEndpoint_jointMaxLawMeasure μF μG hp0 hp1 hτH n] with z hz
  simp only [Set.mem_Icc]
  exact ⟨fun h2 ↦ ⟨⟨hz.1.le, by linarith [hz.2.2]⟩, ⟨h2, hz.2.2⟩⟩, fun hmem ↦ hmem.2.1⟩

/-- Set-integral split equivalence for $B_n(k)$ (Eq. `\label{Qdis2}`) over
`[0, τ_H/2] × [t, 2t] ∪ [τ_H/2, τ_H] × [t, τ_H]` when
`rightEndpoint (obsMeasure μF μG p) = (τH : EReal)`. -/
theorem finiteSampleB_eq_add_setIntegral_of_rightEndpoint (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τH : ℝ}
    (hτH : rightEndpoint (obsMeasure μF μG p) = (τH : EReal)) (n k : ℕ) :
    finiteSampleB μF μG p n k =
      (∫ z in {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 (τH / 2) ∧ z.2 ∈ Set.Icc z.1 (2 * z.1)},
          (binomial (n - 2) (rhoBUnit μF μG p z.1 z.2)).real {k}
          ∂(jointMaxLawMeasure μF μG p n)) +
        (∫ z in {z : ℝ × ℝ | z.1 ∈ Set.Icc (τH / 2) τH ∧ z.2 ∈ Set.Icc z.1 τH},
          (binomial (n - 2) (rhoBUnit μF μG p z.1 z.2)).real {k}
          ∂(jointMaxLawMeasure μF μG p n)) := by
  let S₁ : Set (ℝ × ℝ) := {z | z.1 ∈ Set.Icc 0 (τH / 2) ∧ z.2 ∈ Set.Icc z.1 (2 * z.1)}
  let S₂ : Set (ℝ × ℝ) := {z | z.1 ∈ Set.Icc (τH / 2) τH ∧ z.2 ∈ Set.Icc z.1 τH}
  let S₂' : Set (ℝ × ℝ) := {z | z.1 ∈ Set.Ioc (τH / 2) τH ∧ z.2 ∈ Set.Icc z.1 τH}
  have hS₂'_meas : MeasurableSet S₂' :=
    (measurable_fst measurableSet_Ioc).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hhalf : ∀ᵐ z ∂(jointMaxLawMeasure μF μG p n), z.1 ≠ τH / 2 :=
    ae_iff.mpr (by simpa [Set.compl_ofPred] using jointMaxLawMeasure_fst_eq_null μF μG p n (τH / 2))
  have hS₂_ae : S₂ =ᵐ[jointMaxLawMeasure μF μG p n] S₂' := by
    filter_upwards [hhalf] with z hz
    simp only [S₂, S₂', Set.mem_Icc, Set.mem_Ioc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_le_of_ne h1.1 hz.symm, h1.2⟩, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1.1.le, h1.2⟩, h2⟩⟩
  have hB_ae : {z : ℝ × ℝ | z.2 < 2 * z.1} =ᵐ[jointMaxLawMeasure μF μG p n] (S₁ ∪ S₂') := by
    have h2 : ∀ᵐ z ∂(jointMaxLawMeasure μF μG p n), z.2 ≠ 2 * z.1 := ae_iff.mpr
      (by simpa [Set.compl_ofPred] using jointMaxLawMeasure_snd_eq_two_mul_fst_null μF μG p n)
    filter_upwards [ae_le_of_rightEndpoint_jointMaxLawMeasure μF μG hp0 hp1 hτH n,
      h2, hhalf] with z hz hz2 hzhalf
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, S₁, S₂']
    constructor
    · intro hlt
      rcases lt_or_gt_of_ne hzhalf with hlo | hhi
      · exact Or.inl ⟨⟨hz.1.le, hlo.le⟩, ⟨hz.2.1.le, hlt.le⟩⟩
      · exact Or.inr ⟨⟨hhi, (hz.2.1.trans_le hz.2.2).le⟩, ⟨hz.2.1.le, hz.2.2⟩⟩
    · rintro (⟨_, h21⟩ | ⟨h1, h22⟩)
      · exact lt_of_le_of_ne h21.2 hz2
      · linarith [h1.1, h22.2]
  have hS₂_int : ∫ z in S₂', (binomial (n - 2) (rhoBUnit μF μG p z.1 z.2)).real {k}
        ∂(jointMaxLawMeasure μF μG p n) =
      ∫ z in S₂, (binomial (n - 2) (rhoBUnit μF μG p z.1 z.2)).real {k}
        ∂(jointMaxLawMeasure μF μG p n) := setIntegral_congr_set hS₂_ae.symm
  rw [finiteSampleB_def, setIntegral_congr_set hB_ae,
    setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ S₁) (h2 : _ ∈ S₂') ↦ h1.1.2.not_gt h2.1.1)
      hS₂'_meas
      (integrableOn_binomial_jointMaxLawMeasure μF μG hp0 hp1 n (n - 2) k
        (measurable_rhoBUnit μF μG hp0 hp1) S₁)
      (integrableOn_binomial_jointMaxLawMeasure μF μG hp0 hp1 n (n - 2) k
        (measurable_rhoBUnit μF μG hp0 hp1) S₂'),
    hS₂_int]

private lemma setIntegral_jointMaxLawMeasure_eq_iterated (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) {B : ℝ → Set ℝ}
    (hAB : MeasurableSet {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 ∈ B z.1})
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable fun z : ℝ × ℝ ↦ f z.1 z.2)
    (hf_nn : ∀ t x, 0 ≤ f t x) (hf_le : ∀ t x, f t x ≤ 1) :
    ∫ z in {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 ∈ B z.1}, f z.1 z.2 ∂(jointMaxLawMeasure μF μG p n) =
      ∫ t in A, ∫ x in B t, f t x * jointMaxDensityWeight μF μG p n t x ∂μG ∂μF := by
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
  have hweight_nn (z : ℝ × ℝ) : 0 ≤ jointMaxDensityWeight μF μG p n z.1 z.2 := by
    rw [jointMaxDensityWeight_def]; split_ifs
    · have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        rcases n with _ | _ | k
        · simp
        · simp
        · exact mul_nonneg (Nat.cast_nonneg _)
            (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k + 2)))
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hnn hp0)
        (pow_nonneg (add_nonneg (censoredIncrement_nonneg μF μG hp1 z.1 z.2)
          (obsCdf_nonneg μF μG hp0 z.1)) _)) (survivalFun_nonneg μG z.1))
        (improperSurvival_nonneg hp1 z.2)
    · exact le_rfl
  have hlint_fin : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (jointMaxDensityWeight μF μG p n z.1 z.2)
      ∂(μF.prod μG)) < ⊤ := by
    have hlt := measure_lt_top (jointMaxLawMeasure μF μG p n) Set.univ
    rwa [jointMaxLawMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hlt
  have hint_weight :
      Integrable (fun z : ℝ × ℝ ↦ jointMaxDensityWeight μF μG p n z.1 z.2) (μF.prod μG) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (measurable_jointMaxDensityWeight μF μG hp0 hp1 n).aestronglyMeasurable
      (ae_of_all _ hweight_nn)).mp hlint_fin.ne
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2 * jointMaxDensityWeight μF μG p n z.1 z.2)
      (μF.prod μG) :=
    hint_weight.bdd_mul hf_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hf_nn z.1 z.2)]; exact hf_le z.1 z.2)
  have hdm : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (jointMaxDensityWeight μF μG p n z.1 z.2) :=
    ENNReal.measurable_ofReal.comp (measurable_jointMaxDensityWeight μF μG hp0 hp1 n)
  have hwd : ∫ z in {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 ∈ B z.1}, f z.1 z.2 ∂(jointMaxLawMeasure μF μG p n) =
      ∫ z in {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 ∈ B z.1},
        jointMaxDensityWeight μF μG p n z.1 z.2 * f z.1 z.2 ∂(μF.prod μG) := by
    rw [jointMaxLawMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul hdm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hAB]
    exact setIntegral_congr_fun hAB fun z _ ↦ by
      rw [ENNReal.toReal_ofReal (hweight_nn z), smul_eq_mul]
  have hind_mul : ∫ z in {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 ∈ B z.1},
        jointMaxDensityWeight μF μG p n z.1 z.2 * f z.1 z.2 ∂(μF.prod μG) =
      ∫ z : ℝ × ℝ, {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 ∈ B z.1}.indicator
        (fun z ↦ f z.1 z.2 * jointMaxDensityWeight μF μG p n z.1 z.2) z ∂(μF.prod μG) := by
    rw [← integral_indicator hAB]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 ∈ B z.1} <;> simp [hz, mul_comm]
  rw [hwd, hind_mul, integral_prod _ (hint_prod.indicator hAB)]
  have hinner (t : ℝ) :
      ∫ x, {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 ∈ B z.1}.indicator
          (fun z ↦ f z.1 z.2 * jointMaxDensityWeight μF μG p n z.1 z.2) (t, x) ∂μG =
        A.indicator (fun t ↦ ∫ x in B t, f t x * jointMaxDensityWeight μF μG p n t x ∂μG) t := by
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht]
      have hsec_meas : MeasurableSet (B t) := by
        rw [show B t = Prod.mk t ⁻¹' {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 ∈ B z.1} from by ext x; simp [ht]]
        exact hAB.preimage (measurable_const.prodMk measurable_id)
      rw [← integral_indicator hsec_meas]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ B t <;> simp [ht, hx]
    · rw [Set.indicator_of_notMem ht]
      have hzero : (fun x ↦ {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 ∈ B z.1}.indicator
          (fun z ↦ f z.1 z.2 * jointMaxDensityWeight μF μG p n z.1 z.2) (t, x)) = fun _ ↦ 0 := by
        ext x; simp [ht]
      rw [hzero, integral_zero]
  simp_rw [hinner]; rw [integral_indicator hA]

private lemma measurable_binom_rhoA (μF μG : Measure ℝ) [IsFiniteMeasure μF] [IsFiniteMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    Measurable fun z : ℝ × ℝ ↦ (binomial (n - 2) (rhoAUnit μF μG p z.1 z.2)).real {k} :=
  (measurable_binomial_real_singleton (n - 2) k).comp (measurable_rhoAUnit μF μG hp0 hp1)

private lemma measurable_binom_rhoB (μF μG : Measure ℝ) [IsFiniteMeasure μF] [IsFiniteMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    Measurable fun z : ℝ × ℝ ↦ (binomial (n - 2) (rhoBUnit μF μG p z.1 z.2)).real {k} :=
  (measurable_binomial_real_singleton (n - 2) k).comp (measurable_rhoBUnit μF μG hp0 hp1)

/-- General iterated-integral representation of `finiteSampleA` over `(0, ∞)`. -/
theorem finiteSampleA_eq_iterated (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    finiteSampleA μF μG p n k =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ici (2 * t),
        (binomial (n - 2) (rhoAUnit μF μG p t x)).real {k} *
          jointMaxDensityWeight μF μG p n t x ∂μG ∂μF := by
  have hS : {z : ℝ × ℝ | 2 * z.1 ≤ z.2} =ᵐ[jointMaxLawMeasure μF μG p n]
      {z : ℝ × ℝ | z.1 ∈ Set.Ioi (0 : ℝ) ∧ z.2 ∈ Set.Ici (2 * z.1)} := by
    filter_upwards [ae_mem_support_jointMaxLawMeasure μF μG p n] with z hz
    simp only [Set.mem_Ioi, Set.mem_Ici]; exact ⟨fun h ↦ ⟨hz.1, h⟩, fun h ↦ h.2⟩
  have hAB : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Set.Ioi (0 : ℝ) ∧ z.2 ∈ Set.Ici (2 * z.1)} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (measurable_const.mul measurable_fst) measurable_snd)
  rw [finiteSampleA_def, setIntegral_congr_set hS]
  exact setIntegral_jointMaxLawMeasure_eq_iterated μF μG hp0 hp1 n measurableSet_Ioi
    (B := fun t ↦ Set.Ici (2 * t)) hAB
    (f := fun t x ↦ (binomial (n - 2) (rhoAUnit μF μG p t x)).real {k})
    (measurable_binom_rhoA μF μG hp0 hp1 n k)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)

/-- General iterated-integral representation of `finiteSampleB` over `(0, ∞)`. -/
theorem finiteSampleB_eq_iterated (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    finiteSampleB μF μG p n k =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioo t (2 * t),
        (binomial (n - 2) (rhoBUnit μF μG p t x)).real {k} *
          jointMaxDensityWeight μF μG p n t x ∂μG ∂μF := by
  have hS : {z : ℝ × ℝ | z.2 < 2 * z.1} =ᵐ[jointMaxLawMeasure μF μG p n]
      {z : ℝ × ℝ | z.1 ∈ Set.Ioi (0 : ℝ) ∧ z.2 ∈ Set.Ioo z.1 (2 * z.1)} := by
    filter_upwards [ae_mem_support_jointMaxLawMeasure μF μG p n] with z hz
    simp only [Set.mem_Ioi, Set.mem_Ioo]; exact ⟨fun h ↦ ⟨hz.1, hz.2, h⟩, fun h ↦ h.2.2⟩
  have hAB : MeasurableSet
      {z : ℝ × ℝ | z.1 ∈ Set.Ioi (0 : ℝ) ∧ z.2 ∈ Set.Ioo z.1 (2 * z.1)} := by
    have heq : {z : ℝ × ℝ | z.1 ∈ Set.Ioi (0 : ℝ) ∧ z.2 ∈ Set.Ioo z.1 (2 * z.1)} =
        {z | (0 : ℝ) < z.1} ∩ ({z | z.1 < z.2} ∩ {z | z.2 < 2 * z.1}) := by
      ext z; simp
    rw [heq]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst)))
  rw [finiteSampleB_def, setIntegral_congr_set hS]
  exact setIntegral_jointMaxLawMeasure_eq_iterated μF μG hp0 hp1 n measurableSet_Ioi
    (B := fun t ↦ Set.Ioo t (2 * t)) hAB
    (f := fun t x ↦ (binomial (n - 2) (rhoBUnit μF μG p t x)).real {k})
    (measurable_binom_rhoB μF μG hp0 hp1 n k)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)

/-- Iterated-integral equivalence for $A_n(k)$ (Eq. `\label{Qdis3}`) when
`rightEndpoint (obsMeasure μF μG p) = (τH : EReal)`. -/
theorem finiteSampleA_eq_iterated_of_rightEndpoint (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τH : ℝ}
    (hτH : rightEndpoint (obsMeasure μF μG p) = (τH : EReal)) (n k : ℕ) :
    finiteSampleA μF μG p n k =
      ∫ t in Set.Icc 0 (τH / 2), ∫ x in Set.Icc (2 * t) τH,
        (binomial (n - 2) (rhoAUnit μF μG p t x)).real {k} *
          jointMaxDensityWeight μF μG p n t x ∂μG ∂μF := by
  rw [finiteSampleA_eq_setIntegral_of_rightEndpoint μF μG hp0 hp1 hτH n k]
  have hAB : MeasurableSet
      {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 (τH / 2) ∧ z.2 ∈ Set.Icc (2 * z.1) τH} := by
    have heq : {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 (τH / 2) ∧ z.2 ∈ Set.Icc (2 * z.1) τH} =
        (Prod.fst ⁻¹' Set.Icc 0 (τH / 2)) ∩
          ({z | 2 * z.1 ≤ z.2} ∩ {z | z.2 ≤ τH}) := by
      ext z; simp [and_assoc]
    rw [heq]
    exact (measurable_fst measurableSet_Icc).inter
      ((measurableSet_le (measurable_const.mul measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  exact setIntegral_jointMaxLawMeasure_eq_iterated μF μG hp0 hp1 n measurableSet_Icc
    (B := fun t ↦ Set.Icc (2 * t) τH) hAB
    (f := fun t x ↦ (binomial (n - 2) (rhoAUnit μF μG p t x)).real {k})
    (measurable_binom_rhoA μF μG hp0 hp1 n k)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)

/-- Iterated-integral split equivalence for $B_n(k)$ (Eq. `\label{Qdis2}`) when
`rightEndpoint (obsMeasure μF μG p) = (τH : EReal)`. -/
theorem finiteSampleB_eq_iterated_of_rightEndpoint (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τH : ℝ}
    (hτH : rightEndpoint (obsMeasure μF μG p) = (τH : EReal)) (n k : ℕ) :
    finiteSampleB μF μG p n k =
      (∫ t in Set.Icc 0 (τH / 2), ∫ x in Set.Icc t (2 * t),
          (binomial (n - 2) (rhoBUnit μF μG p t x)).real {k} *
            jointMaxDensityWeight μF μG p n t x ∂μG ∂μF) +
        (∫ t in Set.Icc (τH / 2) τH, ∫ x in Set.Icc t τH,
          (binomial (n - 2) (rhoBUnit μF μG p t x)).real {k} *
            jointMaxDensityWeight μF μG p n t x ∂μG ∂μF) := by
  have hAB1 : MeasurableSet
      {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 (τH / 2) ∧ z.2 ∈ Set.Icc z.1 (2 * z.1)} := by
    have heq : {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 (τH / 2) ∧ z.2 ∈ Set.Icc z.1 (2 * z.1)} =
        (Prod.fst ⁻¹' Set.Icc 0 (τH / 2)) ∩
          ({z | z.1 ≤ z.2} ∩ {z | z.2 ≤ 2 * z.1}) := by
      ext z; simp [and_assoc]
    rw [heq]
    exact (measurable_fst measurableSet_Icc).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.mul measurable_fst)))
  have hAB2 : MeasurableSet
      {z : ℝ × ℝ | z.1 ∈ Set.Icc (τH / 2) τH ∧ z.2 ∈ Set.Icc z.1 τH} := by
    have heq : {z : ℝ × ℝ | z.1 ∈ Set.Icc (τH / 2) τH ∧ z.2 ∈ Set.Icc z.1 τH} =
        (Prod.fst ⁻¹' Set.Icc (τH / 2) τH) ∩
          ({z | z.1 ≤ z.2} ∩ {z | z.2 ≤ τH}) := by
      ext z; simp [and_assoc]
    rw [heq]
    exact (measurable_fst measurableSet_Icc).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have h1 := setIntegral_jointMaxLawMeasure_eq_iterated μF μG hp0 hp1 n measurableSet_Icc
    (B := fun t ↦ Set.Icc t (2 * t)) hAB1
    (f := fun t x ↦ (binomial (n - 2) (rhoBUnit μF μG p t x)).real {k})
    (measurable_binom_rhoB μF μG hp0 hp1 n k)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)
  have h2 := setIntegral_jointMaxLawMeasure_eq_iterated μF μG hp0 hp1 n measurableSet_Icc
    (B := fun t ↦ Set.Icc t τH) hAB2
    (f := fun t x ↦ (binomial (n - 2) (rhoBUnit μF μG p t x)).real {k})
    (measurable_binom_rhoB μF μG hp0 hp1 n k)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)
  rw [finiteSampleB_eq_add_setIntegral_of_rightEndpoint μF μG hp0 hp1 hτH n k, h1, h2]

end Theorem41

end Papers.arxiv_2109_02817

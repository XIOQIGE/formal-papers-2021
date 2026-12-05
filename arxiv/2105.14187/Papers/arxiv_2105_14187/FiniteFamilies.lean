module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mirasierra, Martina Mammarella,
   Fabrizio Dabbene, Teodoro Alamo, "Prediction error quantification through probabilistic
   scaling -- EXTENDED VERSION", arXiv:2105.14187, https://arxiv.org/abs/2105.14187. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14187.ConditionedUQ

/-!
# Simultaneous Uncertainty Quantification for Finite Families of Estimators

This module formalizes Section 4 (`Uncertainty quantification for finite families of estimators`) of
Mirasierra, Mammarella, Dabbene, and Alamo (`arXiv:2105.14187`):

1. **Simultaneous probabilistic guarantee (`Theorem 4.1`)**:
   For a nonempty finite family
   $\mathcal{F} = \{(T_j(\cdot), \hat{\sigma}_j(\cdot))\}_{j \in \iota}$ of predictors and
   positive scale estimators, if $\varepsilon, \delta \in (0, 1)$ and $1 \le r \le N$
   satisfy $\mathbf{B}(r - 1; N, \varepsilon) \le \delta / |\iota|$, then with probability at least
   $1 - \delta$ over $N$ i.i.d. samples $\{(x_i, y_i)\}_{i=1}^N \sim \mathrm{Pr}_{\mathbb{W}}$,
   the scaling factors
   $\bar{\gamma}_j = \mathrm{max}^{(r)}\{|y_i - T_j(x_i)| / \hat{\sigma}_j(x_i)\}_{i=1}^N$
   satisfy $\mathrm{Pr}_{\mathbb{W}}\{|y - T_j(x)| > \bar{\gamma}_j \hat{\sigma}_j(x)\} \le
   \varepsilon$ and
   $\mathrm{Pr}_{\mathbb{W}}\{|y - T_j(x)| \le \bar{\gamma}_j \hat{\sigma}_j(x)\} \ge
   1 - \varepsilon$ simultaneously for **every** $j \in \iota$ (`theorem_families`,
   `theorem_families_ge`).
2. **Sample complexity for finite families (`Remark 4`)**:
   Drawing $N \ge \frac{7.47}{\varepsilon} \ln \frac{|\iota|}{\delta}$ (or sharply
   $N \ge \frac{(1 + \sqrt{3})^2}{\varepsilon} \ln \frac{|\iota|}{\delta}$) i.i.d. samples and
   setting $r = \lfloor \varepsilon N / 2 \rfloor$ ensures
   $\mathbf{B}(r - 1; N, \varepsilon) \le \delta / |\iota|$, and for $|\iota| \ge 2$ automatically
   guarantees $1 \le r \le N$, yielding the simultaneous $(1 - \delta)$ guarantee with sample
   complexity growing logarithmically in $|\iota|$.
3. **Empirical bound-width selection (`Remark 4`)**:
   Existence of a family member $j^* \in \iota$ minimizing the empirical cumulative bound width
   $\sum_{i=1}^N \bar{\gamma}_j \hat{\sigma}_j(x_i)$, inheriting the simultaneous $(1 - \delta)$
   tail and coverage guarantees (`exists_min_familyEmpiricalBoundWidth`,
   `exists_min_familyEmpiricalBoundWidth_guarantee`).

## Main declarations

- `Papers.arxiv_2105_14187.theorem_families`, `Papers.arxiv_2105_14187.theorem_families_ge`:
  Theorem 4.1 simultaneous finite union-bound failure bound and positive
  $(1 - \delta)$ tail/coverage guarantee across all family members.
- `Papers.arxiv_2105_14187.finiteFamilySampleComplexity`,
  `Papers.arxiv_2105_14187.sharpFiniteFamilySampleComplexity`,
  `Papers.arxiv_2105_14187.one_le_sampleRank_of_two_le_card`,
  `Papers.arxiv_2105_14187.one_le_sampleRank_of_sharp_two_le_card`,
  `Papers.arxiv_2105_14187.theorem_families_sample_complexity`,
  `Papers.arxiv_2105_14187.theorem_families_sample_complexity_of_two_le_card`,
  `Papers.arxiv_2105_14187.theorem_families_sample_complexity_sharp`:
  Remark 4 logarithmic family-size sample complexity guarantees.
- `Papers.arxiv_2105_14187.familyEmpiricalBoundWidth`,
  `Papers.arxiv_2105_14187.exists_min_familyEmpiricalBoundWidth`,
  `Papers.arxiv_2105_14187.exists_min_familyEmpiricalBoundWidth_guarantee`:
  Remark 4 empirical width criterion, minimizer existence, and inherited $(1 - \delta)$ guarantee.

## Source correspondence

- `main.tex` (`arXiv:2105.14187`, Section 4):
  - Theorem 4.1 (lines 391–415): `theorem_families`, `theorem_families_ge`.
  - Remark 4 (`Sample complexity for finite families`, lines 417–419):
    `finiteFamilySampleComplexity`, `sharpFiniteFamilySampleComplexity`,
    `one_le_sampleRank_of_two_le_card`, `one_le_sampleRank_of_sharp_two_le_card`,
    `theorem_families_sample_complexity`, `theorem_families_sample_complexity_of_two_le_card`,
    `theorem_families_sample_complexity_sharp`, `familyEmpiricalBoundWidth`,
    `exists_min_familyEmpiricalBoundWidth`, `exists_min_familyEmpiricalBoundWidth_guarantee`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace Papers.arxiv_2105_14187

/-! ### Simultaneous finite-family guarantee (`Theorem 4.1`) -/

section FiniteFamilies

/-- **Theorem 4.1**: for a nonempty finite family of measurable predictors and
positive scale estimators `{(T j, σ_hat j)}_{j : ι}`, if `ε, δ ∈ (0, 1)`, `1 ≤ r ≤ N`, and
`binomialCdf (r - 1) N ε ≤ δ / Fintype.card ι`, then the event that at least one family member
`j : ι` fails the `ε`-accuracy bound has probability at most `δ`. -/
theorem theorem_families {E Ω ι : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T σ_hat : ι → E → ℝ} (hT : ∀ j : ι, Measurable (T j))
    (hσ_meas : ∀ j : ι, Measurable (σ_hat j)) (hσ : ∀ j : ι, ∀ x : E, 0 < σ_hat j x)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {r N : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hbin : binomialCdf (r - 1) N ε ≤ δ / (Fintype.card ι : ℝ))
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ∃ j : ι, ε < P_W.real
        {w : E × ℝ |
          conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω) * σ_hat j w.1 <
            |w.2 - T j w.1|}} ≤ δ := by
  let B : ι → Set Ω := fun j ↦
    {ω : Ω | ε < P_W.real
      {w : E × ℝ |
        conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω) * σ_hat j w.1 <
          |w.2 - T j w.1|}}
  have hunion :
      {ω : Ω | ∃ j : ι, ε < P_W.real
          {w : E × ℝ |
            conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω) * σ_hat j w.1 <
              |w.2 - T j w.1|}} = ⋃ j : ι, B j := by
    ext ω
    simp [B]
  have hmember : ∀ j : ι, P.real (B j) ≤ δ / (Fintype.card ι : ℝ) := by
    intro j
    let γ : E × ℝ → ℝ := normalizedResidual (T j) (σ_hat j)
    have hγ_meas : Measurable γ :=
      (measurable_snd.sub ((hT j).comp measurable_fst)).norm.div ((hσ_meas j).comp measurable_fst)
    let μ : Measure ℝ := P_W.map γ
    have : IsProbabilityMeasure μ := ⟨by
      rw [Measure.map_apply_of_aemeasurable hγ_meas.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    let Q : Fin N → Ω → ℝ := fun i ω ↦ γ (W i ω)
    have hQ_indep : iIndepFun Q P := hW_indep.comp (fun _ ↦ γ) (fun _ ↦ hγ_meas)
    have hQ_law : ∀ i : Fin N, HasLaw (Q i) μ P := fun i ↦
      ⟨hγ_meas.comp_aemeasurable (hW_law i).aemeasurable, by
        change Measure.map (γ ∘ W i) P = μ
        rw [← AEMeasurable.map_map_of_aemeasurable hγ_meas.aemeasurable (hW_law i).aemeasurable,
          (hW_law i).map_eq]⟩
    have hprop := property_generalizedMax (μ := μ) hε0 hε1 hr1 hrN hbin hQ_indep hQ_law
    have hevent :
        B j = {ω : Ω | ε < μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω))} := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, μ, conditionedScalingFactor_def, Q, γ]
      rw [map_measureReal_apply hγ_meas measurableSet_Ioi]
      have hset :
          {w : E × ℝ |
            generalizedMax r (fun i ↦ normalizedResidual (T j) (σ_hat j) (W i ω)) *
              σ_hat j w.1 < |w.2 - T j w.1|} =
            normalizedResidual (T j) (σ_hat j) ⁻¹'
              Set.Ioi (generalizedMax r fun i ↦ normalizedResidual (T j) (σ_hat j) (W i ω)) := by
        ext w
        exact (normalizedResidual_gt_iff_of_pos (hσ j w.1) _).symm
      rw [hset]
    rw [hevent]
    exact hprop
  rw [hunion]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc P.real (⋃ j : ι, B j) ≤ ∑ j : ι, P.real (B j) := measureReal_iUnion_fintype_le B
    _ ≤ ∑ _j : ι, (δ / (Fintype.card ι : ℝ)) := Finset.sum_le_sum fun j _ ↦ hmember j
    _ = (Fintype.card ι : ℝ) * (δ / (Fintype.card ι : ℝ)) := by simp
    _ = δ := mul_div_cancel₀ δ hcard_pos.ne'

/-- Positive `1 - δ` / `1 - ε` confidence form of **Theorem 4.1 (`main.tex:400–401`)**:
with probability at least `1 - δ`, simultaneously for every `j : ι` both
the tail probability is at most `ε` and the coverage probability is at least `1 - ε`. -/
theorem theorem_families_ge {E Ω ι : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T σ_hat : ι → E → ℝ} (hT : ∀ j : ι, Measurable (T j))
    (hσ_meas : ∀ j : ι, Measurable (σ_hat j)) (hσ : ∀ j : ι, ∀ x : E, 0 < σ_hat j x)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {r N : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hbin : binomialCdf (r - 1) N ε ≤ δ / (Fintype.card ι : ℝ))
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    1 - δ ≤ P.real {ω : Ω | ∀ j : ι, P_W.real
        {w : E × ℝ |
          conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω) * σ_hat j w.1 <
            |w.2 - T j w.1|} ≤ ε} ∧
      1 - δ ≤ P.real {ω : Ω | ∀ j : ι, 1 - ε ≤ P_W.real
        {w : E × ℝ |
          |w.2 - T j w.1| ≤
            conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω) * σ_hat j w.1}} := by
  let bad : Set Ω :=
    {ω : Ω | ∃ j : ι, ε < P_W.real
      {w : E × ℝ |
        conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω) * σ_hat j w.1 <
          |w.2 - T j w.1|}}
  have hbad_le : P.real bad ≤ δ :=
    theorem_families hT hσ_meas hσ hε0 hε1 hr1 hrN hbin hW_indep hW_law
  let good : ι → Set Ω := fun j ↦
    {ω : Ω | P_W.real
      {w : E × ℝ |
        conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω) * σ_hat j w.1 <
          |w.2 - T j w.1|} ≤ ε}
  have hcompl_eq :
      {ω : Ω | ∀ j : ι, P_W.real
        {w : E × ℝ |
          conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω) * σ_hat j w.1 <
            |w.2 - T j w.1|} ≤ ε} = badᶜ := by
    ext ω
    simp [bad]
  have hinter_eq : (⋂ j : ι, good j) = badᶜ := by
    ext ω
    simp [good, bad]
  have hgood_null : ∀ j : ι, NullMeasurableSet (good j) P := by
    intro j
    let γ : E × ℝ → ℝ := normalizedResidual (T j) (σ_hat j)
    let c : Ω → ℝ := fun ω ↦ conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω)
    have hγ_meas : Measurable γ :=
      (measurable_snd.sub ((hT j).comp measurable_fst)).norm.div ((hσ_meas j).comp measurable_fst)
    have htail_anti : Antitone (fun t : ℝ ↦ (P_W.map γ).real (Set.Ioi t)) :=
      fun _ _ h ↦ measureReal_mono (Set.Ioi_subset_Ioi h)
    have hc_ae : AEMeasurable c P :=
      ((measurable_generalizedMax N r).comp
        (Measurable.of_eval fun i ↦ hγ_meas.comp (measurable_pi_apply i))).comp_aemeasurable
        (AEMeasurable.of_eval fun i ↦ (hW_law i).aemeasurable)
    have hpre_eq : (fun ω : Ω ↦ (P_W.map γ).real (Set.Ioi (c ω))) ⁻¹' Set.Iic ε = good j := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, good, Set.mem_ofPred_eq]
      rw [map_measureReal_apply hγ_meas measurableSet_Ioi]
      have hset : γ ⁻¹' Set.Ioi (c ω) = {w : E × ℝ | c ω * σ_hat j w.1 < |w.2 - T j w.1|} := by
        ext w
        exact normalizedResidual_gt_iff_of_pos (hσ j w.1) _
      rw [hset]
    rw [← hpre_eq]
    exact (htail_anti.measurable.comp_aemeasurable hc_ae).nullMeasurable measurableSet_Iic
  have hnull : NullMeasurableSet badᶜ P := by
    rw [← hinter_eq]
    exact NullMeasurableSet.iInter hgood_null
  have hsum_P : P.real bad + P.real badᶜ = 1 := by
    have h := congrArg ENNReal.toReal (measure_add_measure_compl₀ hnull.of_compl)
    rw [ENNReal.toReal_add (measure_ne_top P bad) (measure_ne_top P badᶜ), measure_univ,
      ENNReal.toReal_one] at h
    exact h
  have h1 : 1 - δ ≤ P.real badᶜ := by linarith
  have hcov_eq :
      {ω : Ω | ∀ j : ι, 1 - ε ≤ P_W.real
        {w : E × ℝ |
          |w.2 - T j w.1| ≤
            conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω) * σ_hat j w.1}} =
        badᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← hcompl_eq]
    refine forall_congr' fun j ↦ ?_
    let γ : E × ℝ → ℝ := normalizedResidual (T j) (σ_hat j)
    let c : ℝ := conditionedScalingFactor (T j) (σ_hat j) r N (fun i ↦ W i ω)
    have hγ_meas : Measurable γ :=
      (measurable_snd.sub ((hT j).comp measurable_fst)).norm.div ((hσ_meas j).comp measurable_fst)
    let A : Set (E × ℝ) := {w : E × ℝ | c * σ_hat j w.1 < |w.2 - T j w.1|}
    have hA_eq : A = γ ⁻¹' Set.Ioi c := by
      ext w
      exact (normalizedResidual_gt_iff_of_pos (hσ j w.1) _).symm
    have hAc : Aᶜ = {w : E × ℝ | |w.2 - T j w.1| ≤ c * σ_hat j w.1} := by
      ext w
      simp [A]
    have hsum_W : P_W.real A + P_W.real Aᶜ = 1 := by
      have h := congrArg ENNReal.toReal
        (measure_add_measure_compl (μ := P_W) (hA_eq ▸ hγ_meas measurableSet_Ioi))
      rw [ENNReal.toReal_add (measure_ne_top P_W A) (measure_ne_top P_W Aᶜ), measure_univ,
        ENNReal.toReal_one] at h
      exact h
    rw [← hAc]
    change 1 - ε ≤ P_W.real Aᶜ ↔ P_W.real A ≤ ε
    constructor <;> intro h <;> linarith
  rw [hcompl_eq, hcov_eq]
  exact ⟨h1, h1⟩

/-! ### Logarithmic sample complexity and empirical bound-width selection (`Remark 4`) -/

/-- Sample complexity lower bound $\frac{7.47}{\varepsilon} \ln \frac{n_{\mathcal{F}}}{\delta}$
for a finite family of cardinality `nF` (`Remark 4`). -/
noncomputable def finiteFamilySampleComplexity (ε δ : ℝ) (nF : ℕ) : ℝ :=
  sampleComplexityBound ε (δ / (nF : ℝ))

/-- Definitional unfolding of `finiteFamilySampleComplexity`. -/
lemma finiteFamilySampleComplexity_def (ε δ : ℝ) (nF : ℕ) :
    finiteFamilySampleComplexity ε δ nF = (7.47 / ε) * Real.log ((nF : ℝ) / δ) := by
  rw [finiteFamilySampleComplexity, sampleComplexityBound_def, one_div_div]

/-- Sharp sample complexity lower bound
$\frac{(1 + \sqrt{3})^2}{\varepsilon} \ln \frac{n_{\mathcal{F}}}{\delta}$
for a finite family of cardinality `nF` (`Remark 4` with sharp constant from `main.tex:259`). -/
noncomputable def sharpFiniteFamilySampleComplexity (ε δ : ℝ) (nF : ℕ) : ℝ :=
  sharpSampleComplexityBound ε (δ / (nF : ℝ))

/-- Definitional unfolding of `sharpFiniteFamilySampleComplexity`. -/
lemma sharpFiniteFamilySampleComplexity_def (ε δ : ℝ) (nF : ℕ) :
    sharpFiniteFamilySampleComplexity ε δ nF =
      ((1 + Real.sqrt 3) ^ 2 / ε) * Real.log ((nF : ℝ) / δ) := by
  rw [sharpFiniteFamilySampleComplexity, sharpSampleComplexityBound_def, one_div_div]

private lemma half_le_exp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
  linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]

private lemma div_card_le_exp_sharp {nF : ℕ} (hnF : 2 ≤ nF) {δ : ℝ} (hδ1 : δ < 1) :
    δ / (nF : ℝ) ≤ Real.exp (-2 / (1 + Real.sqrt 3) ^ 2) := by
  have hnF2 : (2 : ℝ) ≤ (nF : ℝ) := by exact_mod_cast hnF
  have hdiv_le : δ / (nF : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hdenom : (4 : ℝ) < (1 + Real.sqrt 3) ^ 2 := by
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hexp_le : Real.exp (-1 / 2) ≤ Real.exp (-2 / (1 + Real.sqrt 3) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hfrac : 2 / (1 + Real.sqrt 3) ^ 2 < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [neg_div, neg_div]
    linarith
  exact hdiv_le.trans (half_le_exp_neg_half.trans hexp_le)

private lemma div_card_le_exp {nF : ℕ} (hnF : 2 ≤ nF) {δ : ℝ} (hδ1 : δ < 1) :
    δ / (nF : ℝ) ≤ Real.exp (-2 / 7.47) :=
  (div_card_le_exp_sharp hnF hδ1).trans
    (Real.exp_le_exp.mpr (by
      have hlt := one_add_sqrt_three_sq_lt
      have hpos : 0 < (1 + Real.sqrt 3) ^ 2 := by positivity
      have hdiv : 2 / 7.47 ≤ 2 / (1 + Real.sqrt 3) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) hpos hlt.le
      rw [neg_div, neg_div]
      linarith))

/-- When `2 ≤ Fintype.card ι`, `ε, δ ∈ (0, 1)`, and
`N ≥ finiteFamilySampleComplexity ε δ (Fintype.card ι)`, the canonical rank `sampleRank ε N`
automatically satisfies `1 ≤ sampleRank ε N ∧ sampleRank ε N ≤ N`. -/
theorem one_le_sampleRank_of_two_le_card {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : finiteFamilySampleComplexity ε δ (Fintype.card ι) ≤ (N : ℝ)) :
    1 ≤ sampleRank ε N ∧ sampleRank ε N ≤ N := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  exact one_le_sampleRank_of_le_exp hε0 hε1 (div_pos hδ0 hcard_pos)
    (div_card_le_exp hcard hδ1) hN

/-- When `2 ≤ Fintype.card ι`, `ε, δ ∈ (0, 1)`, and
`N ≥ sharpFiniteFamilySampleComplexity ε δ (Fintype.card ι)`, the canonical rank `sampleRank ε N`
automatically satisfies `1 ≤ sampleRank ε N ∧ sampleRank ε N ≤ N`. -/
theorem one_le_sampleRank_of_sharp_two_le_card {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : sharpFiniteFamilySampleComplexity ε δ (Fintype.card ι) ≤ (N : ℝ)) :
    1 ≤ sampleRank ε N ∧ sampleRank ε N ≤ N := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  exact one_le_sampleRank_of_sharp_le_exp hε0 hε1 (div_pos hδ0 hcard_pos)
    (div_card_le_exp_sharp hcard hδ1) hN

/-- **Remark 4 (`Sample complexity for finite families`)**: drawing
`N ≥ finiteFamilySampleComplexity ε δ (Fintype.card ι)` samples with `r = sampleRank ε N ≥ 1`
satisfies the hypothesis of `theorem_families` and hence yields the simultaneous `(1 - δ)`
guarantee across all `j : ι`. -/
theorem theorem_families_sample_complexity {E Ω ι : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T σ_hat : ι → E → ℝ} (hT : ∀ j : ι, Measurable (T j))
    (hσ_meas : ∀ j : ι, Measurable (σ_hat j)) (hσ : ∀ j : ι, ∀ x : E, 0 < σ_hat j x)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : finiteFamilySampleComplexity ε δ (Fintype.card ι) ≤ (N : ℝ))
    (hr1 : 1 ≤ sampleRank ε N)
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ∃ j : ι, ε < P_W.real
        {w : E × ℝ |
          conditionedScalingFactor (T j) (σ_hat j) (sampleRank ε N) N (fun i ↦ W i ω) *
            σ_hat j w.1 < |w.2 - T j w.1|}} ≤ δ := by
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hδ'_pos : 0 < δ / (Fintype.card ι : ℝ) := div_pos hδ0 hcard_pos
  have hδ'_lt1 : δ / (Fintype.card ι : ℝ) < 1 := by
    rw [div_lt_one hcard_pos]
    linarith
  have hrN : sampleRank ε N ≤ N := by
    rw [sampleRank_def]
    exact Nat.floor_le_of_le (by nlinarith)
  have hbin : binomialCdf (sampleRank ε N - 1) N ε ≤ δ / (Fintype.card ι : ℝ) :=
    lemma_complexity_bound_mitad_epsilon hε0 hε1 hδ'_pos hδ'_lt1 hN
  exact theorem_families hT hσ_meas hσ hε0 hε1 hr1 hrN hbin hW_indep hW_law

/-- Unconditional-rank variant of `theorem_families_sample_complexity` when `2 ≤ Fintype.card ι`:
the rank condition `1 ≤ sampleRank ε N` holds automatically from `hN`. -/
theorem theorem_families_sample_complexity_of_two_le_card {E Ω ι : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T σ_hat : ι → E → ℝ} (hT : ∀ j : ι, Measurable (T j))
    (hσ_meas : ∀ j : ι, Measurable (σ_hat j)) (hσ : ∀ j : ι, ∀ x : E, 0 < σ_hat j x)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : finiteFamilySampleComplexity ε δ (Fintype.card ι) ≤ (N : ℝ))
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ∃ j : ι, ε < P_W.real
        {w : E × ℝ |
          conditionedScalingFactor (T j) (σ_hat j) (sampleRank ε N) N (fun i ↦ W i ω) *
            σ_hat j w.1 < |w.2 - T j w.1|}} ≤ δ :=
  theorem_families_sample_complexity hT hσ_meas hσ hε0 hε1 hδ0 hδ1 hN
    (one_le_sampleRank_of_two_le_card hcard hε0 hε1 hδ0 hδ1 hN).1 hW_indep hW_law

/-- Sharp **Remark 4** finite-family sample complexity guarantee using the constant
`(1 + √3)^2` when `2 ≤ Fintype.card ι`, establishing both the `≤ δ` failure bound and the
positive `1 - δ` tail and coverage bounds. -/
theorem theorem_families_sample_complexity_sharp {E Ω ι : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T σ_hat : ι → E → ℝ} (hT : ∀ j : ι, Measurable (T j))
    (hσ_meas : ∀ j : ι, Measurable (σ_hat j)) (hσ : ∀ j : ι, ∀ x : E, 0 < σ_hat j x)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : sharpFiniteFamilySampleComplexity ε δ (Fintype.card ι) ≤ (N : ℝ))
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ∃ j : ι, ε < P_W.real
        {w : E × ℝ |
          conditionedScalingFactor (T j) (σ_hat j) (sampleRank ε N) N (fun i ↦ W i ω) *
            σ_hat j w.1 < |w.2 - T j w.1|}} ≤ δ ∧
      1 - δ ≤ P.real {ω : Ω | ∀ j : ι, P_W.real
        {w : E × ℝ |
          conditionedScalingFactor (T j) (σ_hat j) (sampleRank ε N) N (fun i ↦ W i ω) *
            σ_hat j w.1 < |w.2 - T j w.1|} ≤ ε} ∧
      1 - δ ≤ P.real {ω : Ω | ∀ j : ι, 1 - ε ≤ P_W.real
        {w : E × ℝ |
          |w.2 - T j w.1| ≤
            conditionedScalingFactor (T j) (σ_hat j) (sampleRank ε N) N (fun i ↦ W i ω) *
              σ_hat j w.1}} := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  have hδ'_pos : 0 < δ / (Fintype.card ι : ℝ) := div_pos hδ0 hcard_pos
  have hδ'_lt1 : δ / (Fintype.card ι : ℝ) < 1 := by
    rw [div_lt_one hcard_pos]
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  obtain ⟨hr1, hrN⟩ := one_le_sampleRank_of_sharp_two_le_card hcard hε0 hε1 hδ0 hδ1 hN
  have hbin : binomialCdf (sampleRank ε N - 1) N ε ≤ δ / (Fintype.card ι : ℝ) :=
    lemma_complexity_bound_mitad_epsilon_sharp hε0 hε1 hδ'_pos hδ'_lt1 hN
  exact ⟨theorem_families hT hσ_meas hσ hε0 hε1 hr1 hrN hbin hW_indep hW_law,
    theorem_families_ge hT hσ_meas hσ hε0 hε1 hr1 hrN hbin hW_indep hW_law⟩

/-- Empirical cumulative bound width $\sum_{i=1}^N \bar{\gamma}_j \hat{\sigma}_j(x_i)$ used in
**Remark 4** to select the sharpest family member on the sample set. -/
noncomputable def familyEmpiricalBoundWidth {E : Type*} (T σ_hat : E → ℝ) (r N : ℕ)
    (samples : Fin N → E × ℝ) : ℝ :=
  ∑ i : Fin N, conditionedScalingFactor T σ_hat r N samples * σ_hat (samples i).1

/-- Definitional unfolding of `familyEmpiricalBoundWidth`. -/
lemma familyEmpiricalBoundWidth_def {E : Type*} (T σ_hat : E → ℝ) (r N : ℕ)
    (samples : Fin N → E × ℝ) :
    familyEmpiricalBoundWidth T σ_hat r N samples =
      ∑ i : Fin N, conditionedScalingFactor T σ_hat r N samples * σ_hat (samples i).1 :=
  rfl

/-- For any nonempty finite family `ι`, there exists an index `jStar : ι` minimizing the
empirical cumulative bound width `familyEmpiricalBoundWidth`. -/
theorem exists_min_familyEmpiricalBoundWidth {E ι : Type*} [Finite ι] [Nonempty ι]
    (T σ_hat : ι → E → ℝ) (r N : ℕ) (samples : Fin N → E × ℝ) :
    ∃ jStar : ι, ∀ j : ι,
      familyEmpiricalBoundWidth (T jStar) (σ_hat jStar) r N samples ≤
        familyEmpiricalBoundWidth (T j) (σ_hat j) r N samples := by
  cases nonempty_fintype ι
  obtain ⟨jStar, _, hjStar⟩ :=
    Finset.exists_min_image Finset.univ
      (fun j : ι ↦ familyEmpiricalBoundWidth (T j) (σ_hat j) r N samples)
      Finset.univ_nonempty
  exact ⟨jStar, fun j ↦ hjStar j (Finset.mem_univ j)⟩

/-- **Remark 4** combined selection and confidence guarantee: on every sample realization `ω`,
there exists an empirical bound-width minimizer `jStar : ι`, and with probability at least `1 - δ`
such a minimizer satisfies both the `ε`-tail and `(1 - ε)`-coverage probabilistic guarantees. -/
theorem exists_min_familyEmpiricalBoundWidth_guarantee {E Ω ι : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T σ_hat : ι → E → ℝ} (hT : ∀ j : ι, Measurable (T j))
    (hσ_meas : ∀ j : ι, Measurable (σ_hat j)) (hσ : ∀ j : ι, ∀ x : E, 0 < σ_hat j x)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {r N : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hbin : binomialCdf (r - 1) N ε ≤ δ / (Fintype.card ι : ℝ))
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    (∀ ω : Ω, ∃ jStar : ι, ∀ j : ι,
      familyEmpiricalBoundWidth (T jStar) (σ_hat jStar) r N (fun i ↦ W i ω) ≤
        familyEmpiricalBoundWidth (T j) (σ_hat j) r N (fun i ↦ W i ω)) ∧
    1 - δ ≤ P.real {ω : Ω | ∃ jStar : ι,
      (∀ j : ι,
        familyEmpiricalBoundWidth (T jStar) (σ_hat jStar) r N (fun i ↦ W i ω) ≤
          familyEmpiricalBoundWidth (T j) (σ_hat j) r N (fun i ↦ W i ω)) ∧
      P_W.real {w : E × ℝ |
        conditionedScalingFactor (T jStar) (σ_hat jStar) r N (fun i ↦ W i ω) *
          σ_hat jStar w.1 < |w.2 - T jStar w.1|} ≤ ε ∧
      1 - ε ≤ P_W.real {w : E × ℝ |
        |w.2 - T jStar w.1| ≤
          conditionedScalingFactor (T jStar) (σ_hat jStar) r N (fun i ↦ W i ω) *
            σ_hat jStar w.1}} := by
  refine ⟨fun ω ↦ exists_min_familyEmpiricalBoundWidth T σ_hat r N (fun i ↦ W i ω), ?_⟩
  have hge :=
    (theorem_families_ge hT hσ_meas hσ hε0 hε1 hr1 hrN hbin hW_indep hW_law).1
  refine hge.trans (measureReal_mono fun ω hω ↦ ?_)
  obtain ⟨jStar, hjStar⟩ := exists_min_familyEmpiricalBoundWidth T σ_hat r N (fun i ↦ W i ω)
  have htail : P_W.real {w : E × ℝ |
      conditionedScalingFactor (T jStar) (σ_hat jStar) r N (fun i ↦ W i ω) *
        σ_hat jStar w.1 < |w.2 - T jStar w.1|} ≤ ε := hω jStar
  let γ : E × ℝ → ℝ := normalizedResidual (T jStar) (σ_hat jStar)
  let c : ℝ := conditionedScalingFactor (T jStar) (σ_hat jStar) r N (fun i ↦ W i ω)
  have hγ_meas : Measurable γ :=
    (measurable_snd.sub ((hT jStar).comp measurable_fst)).norm.div
      ((hσ_meas jStar).comp measurable_fst)
  let A : Set (E × ℝ) := {w : E × ℝ | c * σ_hat jStar w.1 < |w.2 - T jStar w.1|}
  have hA_eq : A = γ ⁻¹' Set.Ioi c := by
    ext w
    exact (normalizedResidual_gt_iff_of_pos (hσ jStar w.1) _).symm
  have hAc : Aᶜ = {w : E × ℝ | |w.2 - T jStar w.1| ≤ c * σ_hat jStar w.1} := by
    ext w
    simp [A]
  have hsum_W : P_W.real A + P_W.real Aᶜ = 1 := by
    have h := congrArg ENNReal.toReal
      (measure_add_measure_compl (μ := P_W) (hA_eq ▸ hγ_meas measurableSet_Ioi))
    rw [ENNReal.toReal_add (measure_ne_top P_W A) (measure_ne_top P_W Aᶜ), measure_univ,
      ENNReal.toReal_one] at h
    exact h
  have hcov : 1 - ε ≤ P_W.real Aᶜ := by
    have : P_W.real A ≤ ε := htail
    linarith
  rw [hAc] at hcov
  exact ⟨jStar, hjStar, htail, hcov⟩

end FiniteFamilies

end Papers.arxiv_2105_14187

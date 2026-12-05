module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaka Sakata, Yoshiyuki Kabashima,
   "Decision Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing",
   arXiv:2110.10877, https://arxiv.org/abs/2110.10877, DOI:
   https://doi.org/10.1109/tit.2023.3276696. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10877.BeliefPropagation
public import Papers.arxiv_2110_10877.ReplicaDensity
public import Papers.arxiv_2110_10877.ReplicaMoments

/-!
# State Evolution of Belief Propagation and Self-Averaging Cavity Distributions

Conditional disorder-averaged BP cavity distributions, Bethe-tree state-evolution operators, exact
equivalence between BP state evolution and replica-symmetric population dynamics, and self-averaging
empirical cavity distributions from Section V-B of Ayaka Sakata and Yoshiyuki Kabashima, *Decision
Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing*, arXiv:2110.10877
(`GT_ROC_IEEE_arxiv.tex`, ll. 1499--1699).

## Main declarations

* `Papers.arxiv_2110_10877.condDisorderWeight`, `Papers.arxiv_2110_10877.bpFDistPlus`,
  `Papers.arxiv_2110_10877.bpFDistMinus`, `Papers.arxiv_2110_10877.bpVDistPlus`,
  `Papers.arxiv_2110_10877.bpVDistMinus`
* `Papers.arxiv_2110_10877.bpStateEvolItemUpdate`,
  `Papers.arxiv_2110_10877.bpStateEvolPoolUpdatePlus`,
  `Papers.arxiv_2110_10877.bpStateEvolPoolUpdateMinus`,
  `Papers.arxiv_2110_10877.bpStateEvolStep`,
  `Papers.arxiv_2110_10877.bpStateEvolTrajectory`
* `Papers.arxiv_2110_10877.bpStateEvolItemUpdate_eq_rsItemCavityUpdate`,
  `Papers.arxiv_2110_10877.bpStateEvolPoolUpdatePlus_eq_rsPoolCavityUpdatePlus`,
  `Papers.arxiv_2110_10877.bpStateEvolPoolUpdateMinus_eq_rsPoolCavityUpdateMinus`,
  `Papers.arxiv_2110_10877.integral_bpStateEvolPoolUpdateMinus_eq_sub`,
  `Papers.arxiv_2110_10877.bpStateEvolTrajectory_eq_pdTrajectory`
* `Papers.arxiv_2110_10877.empiricalFDistPlus`, `Papers.arxiv_2110_10877.empiricalFDistMinus`,
  `Papers.arxiv_2110_10877.empiricalVDistPlus`, `Papers.arxiv_2110_10877.empiricalVDistMinus`
* `Papers.arxiv_2110_10877.expected_empiricalFDistPlus_univ`,
  `Papers.arxiv_2110_10877.expected_empiricalFDistMinus_univ`,
  `Papers.arxiv_2110_10877.expected_empiricalVDistPlus_univ`,
  `Papers.arxiv_2110_10877.expected_empiricalVDistMinus_univ`,
  `Papers.arxiv_2110_10877.printedEmpiricalFDistMinus_expected_univ_ne_one`,
  `Papers.arxiv_2110_10877.printedEmpiricalVDistMinus_expected_univ_ne_one`

## Source correspondence

* `GT_ROC_IEEE_arxiv.tex`:
  - Sec. V-B, `\label{eq:cavity_1}`--`\label{eq:hcavity_0}` (ll. 1507--1522):
    `condDisorderWeight`, `bpFDistPlus`, `bpFDistMinus`, `bpVDistPlus`, `bpVDistMinus`,
    `isProbabilityMeasure_bpFDistPlus`, `isProbabilityMeasure_bpFDistMinus`,
    `isProbabilityMeasure_bpVDistPlus`, `isProbabilityMeasure_bpVDistMinus`.
  - Sec. V-B, `\label{eq:SE_h_0}` (ll. 1539--1593) and
    initial-condition correspondence (ll. 1627--1635): `bpStateEvolItemUpdate`,
    `bpStateEvolPoolUpdatePlus`, `bpStateEvolPoolUpdateMinus`, `bpStateEvolStep`,
    `bpStateEvolTrajectory`, `bpStateEvolItemUpdate_eq_rsItemCavityUpdate`,
    `bpStateEvolPoolUpdatePlus_eq_rsPoolCavityUpdatePlus`,
    `bpStateEvolPoolUpdateMinus_eq_rsPoolCavityUpdateMinus`,
    `integral_bpStateEvolPoolUpdateMinus_eq_sub`, `bpStateEvolTrajectory_eq_pdTrajectory`.
  - Sec. V-B, `\label{eq:pi_BP_SA_+}`--`\label{eq:pih_BP_SA_-}` (ll. 1602--1616):
    `empiricalFDistPlus`, `empiricalFDistMinus`, `empiricalVDistPlus`, `empiricalVDistMinus`,
    `expected_empiricalFDistPlus_univ`, `expected_empiricalFDistMinus_univ`,
    `expected_empiricalVDistPlus_univ`, `expected_empiricalVDistMinus_univ`,
    `printedEmpiricalFDistMinus_expected_univ_ne_one`,
    `printedEmpiricalVDistMinus_expected_univ_ne_one`.

## Formalization Notes

Two denominator typos in the empirical negative-item self-averaging formulas of Section V-B
(`GT_ROC_IEEE_arxiv.tex`, ll. 1606 and 1610) are corrected in `empiricalFDistMinus` and
`empiricalVDistMinus` (and witnessed on `disjointPooling42` at $\theta = 1/4$):
1. On l. 1606, $\frac{1}{N\theta C}\sum_{i=1}^N \sum_{\nu \in \mathcal{G}(i)} (1 - x_i^{(0)})
   \delta(m_{i \to \nu}^{(t)} - m)$ uses $N\theta C$ instead of $N(1-\theta)C$, giving
   prior-expected total mass $(1-\theta)/\theta = 3 \neq 1$.
2. On l. 1610, $\frac{1}{MK\theta}\sum_{\nu=1}^M \sum_{i \in \mathcal{M}(\nu)} (1 - x_i^{(0)})
   \delta(\tilde{m}_{\nu \to i}^{(t)} - \tilde{m})$ uses $MK\theta$ (and repeats $i \to \nu$ in
   the subscript of $\tilde{m}$) instead of $MK(1-\theta)$ and $\tilde{m}_{\nu \to i}^{(t)}$,
   giving prior-expected total mass $(1-\theta)/\theta = 3 \neq 1$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2110_10877

/-! ### 1. Conditional Disorder-Averaged BP Cavity Distributions -/

section ConditionalCavityDistributions

private lemma finset_sum_measure_apply_se {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Conditional disorder probability $P_{\mathrm{rand}}(\bm{y}, \bm{c}, \bm{x}^{(0)} \mid
x_i^{(0)} = b)$ of a `(K, C)`-regular `M`-test realization given item `i` has state `b`. -/
noncomputable def condDisorderWeight (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (b : Bool) (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (x0 : Fin N → Bool) : ℝ :=
  (if x0 i = b then disorderProb pTP pFP θ M C c y x0 else 0) /
    (if b then θ else 1 - θ)

theorem condDisorderWeight_nonneg {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (M C : ℕ) (i : Fin N) (b : Bool) (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (x0 : Fin N → Bool) :
    0 ≤ condDisorderWeight pTP pFP θ M C i b c y x0 := by
  rw [condDisorderWeight]
  refine div_nonneg ?_ ?_
  · split_ifs
    · exact disorderProb_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ M C c y x0
    · exact le_rfl
  · cases b <;> simp <;> linarith

private lemma sum_bernoulliItemPrior_filter_eq {N : ℕ} (θ : ℝ) (i : Fin N) (b : Bool) :
    (∑ x0 : Fin N → Bool with x0 i = b, bernoulliItemPrior θ x0) =
      if b then θ else 1 - θ := by
  classical
  let e : ({j : Fin N // j ≠ i} → Bool) ≃ {x0 : Fin N → Bool // x0 i = b} :=
    { toFun := fun xRest ↦
        ⟨fun j ↦ if hji : j = i then b else xRest ⟨j, hji⟩, by simp⟩
      invFun := fun ⟨x0, _⟩ j ↦ x0 j.1
      left_inv := fun xRest ↦ by
        ext j; simp [j.2]
      right_inv := fun ⟨x0, hxi⟩ ↦ by
        ext j; by_cases hji : j = i
        · subst hji; simp [hxi]
        · simp [hji] }
  rw [Finset.sum_subtype (Finset.univ.filter fun x0 : Fin N → Bool ↦ x0 i = b)
      (p := fun x0 : Fin N → Bool ↦ x0 i = b)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun x0 ↦ bernoulliItemPrior θ x0),
    ← Equiv.sum_comp e]
  have hterm : ∀ xRest : {j : Fin N // j ≠ i} → Bool,
      bernoulliItemPrior θ (e xRest).1 =
        (if b then θ else 1 - θ) *
          ∏ j : {j : Fin N // j ≠ i}, (if xRest j then θ else 1 - θ) := fun xRest ↦ by
    rw [bernoulliItemPrior_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase i)
        (fun j ↦ if (e xRest).1 j then θ else 1 - θ)]
      refine Finset.prod_bij
        (fun (j : {j // j ∈ Finset.univ.erase i}) _ ↦
          (⟨j.1, (Finset.mem_erase.mp j.2).1⟩ : {j : Fin N // j ≠ i}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun (j₁ : {j // j ∈ Finset.univ.erase i}) _
          (j₂ : {j // j ∈ Finset.univ.erase i}) _ h ↦
          Subtype.ext (congrArg (Subtype.val : {j : Fin N // j ≠ i} → Fin N) h))
        (fun j _ ↦ ⟨⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
          Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun j _ ↦ by
          have hji : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
          simp [e, hji])
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum1 : (∑ xRest : {j : Fin N // j ≠ i} → Bool,
      ∏ j : {j : Fin N // j ≠ i}, (if xRest j then θ else 1 - θ)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {j : Fin N // j ≠ i}) (u : Bool) ↦ if u then θ else 1 - θ)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [Fintype.sum_bool]; simp
  rw [hsum1, mul_one]

/-- Total conditional disorder mass equals `1` whenever `0 < regularPoolingCount N K M C` and
`θ ∈ (0, 1)`, `pTP, pFP ∈ [0, 1]`. -/
theorem sum_condDisorderWeight_eq_one (pTP pFP : ℝ) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (i : Fin N) (b : Bool) :
    (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
      condDisorderWeight pTP pFP θ M C i b c y x0) = 1 := by
  classical
  have hden : (if b then θ else 1 - θ) ≠ 0 := by cases b <;> simp <;> linarith
  simp_rw [condDisorderWeight, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hden]
  calc (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        if x0 i = b then disorderProb pTP pFP θ M C c y x0 else 0)
    _ = ∑ c : GroupTestingPool N K → Bool, ∑ x0 : Fin N → Bool,
          (if x0 i = b then
            ∑ y : TestOutcome c, disorderProb pTP pFP θ M C c y x0
          else 0) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x0 _ ↦ ?_
        by_cases hx : x0 i = b
        · simp only [hx, ↓reduceIte]
        · simp only [hx, ↓reduceIte, Finset.sum_const_zero]
    _ = ∑ c : GroupTestingPool N K → Bool, ∑ x0 : Fin N → Bool,
          (if x0 i = b then
            if IsRegularPooling N K M C c then
              bernoulliItemPrior θ x0 / (regularPoolingCount N K M C : ℝ)
            else 0
          else 0) := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x0 _ ↦ ?_
        by_cases hx : x0 i = b
        · simp only [hx, ↓reduceIte]
          by_cases hc : IsRegularPooling N K M C c
          · simp only [disorderProb_of_isRegularPooling pTP pFP θ hc, ← Finset.sum_div,
              ← Finset.sum_mul, hc, ↓reduceIte]
            rw [sum_groupTestLikelihood pTP pFP c x0, one_mul]
          · simp only [disorderProb_of_not_isRegularPooling pTP pFP θ hc, hc, ↓reduceIte,
              Finset.sum_const, nsmul_zero]
        · simp only [hx, ↓reduceIte]
    _ = (∑ c : GroupTestingPool N K → Bool,
          if IsRegularPooling N K M C c then (1 : ℝ) else 0) *
          ((∑ x0 : Fin N → Bool with x0 i = b, bernoulliItemPrior θ x0) /
            (regularPoolingCount N K M C : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : IsRegularPooling N K M C c
        · simp only [hc, ↓reduceIte, one_mul, Finset.sum_filter, ite_div, zero_div, Finset.sum_div]
        · simp only [hc, ↓reduceIte, zero_mul, ite_self, Finset.sum_const, nsmul_zero]
    _ = if b then θ else 1 - θ := by
        have hcard : (∑ c : GroupTestingPool N K → Bool,
            if IsRegularPooling N K M C c then (1 : ℝ) else 0) =
            (regularPoolingCount N K M C : ℝ) := by
          rw [← Finset.sum_filter, ← regularPoolingFinset_def, Finset.sum_const, nsmul_eq_mul,
            mul_one, ← regularPoolingCount_def]
        rw [hcard, sum_bernoulliItemPrior_filter_eq]
        have hpos : (regularPoolingCount N K M C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hreg.ne'
        field_simp [hpos]

/-- Conditional disorder-averaged F-cavity distribution $\pi_{\mathrm{BP}}^{(t)}(m \mid 1)$
(`\label{eq:cavity_1}`, l. 1508). -/
noncomputable def bpFDistPlus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (t : ℕ) : Measure ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
    ENNReal.ofReal (condDisorderWeight pTP pFP θ M C i true c y x0) •
      Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).1 i ν)

/-- Conditional disorder-averaged F-cavity distribution $\pi_{\mathrm{BP}}^{(t)}(m \mid 0)$
(`\label{eq:cavity_0}`, l. 1510). -/
noncomputable def bpFDistMinus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (t : ℕ) : Measure ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
    ENNReal.ofReal (condDisorderWeight pTP pFP θ M C i false c y x0) •
      Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).1 i ν)

/-- Conditional disorder-averaged V-cavity distribution $\tilde{\pi}_{\mathrm{BP}}^{(t)}(\tilde{m}
\mid 1)$ (`\label{eq:hcavity_1}`, l. 1515). -/
noncomputable def bpVDistPlus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (t : ℕ) : Measure ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
    ENNReal.ofReal (condDisorderWeight pTP pFP θ M C i true c y x0) •
      Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).2 ν i)

/-- Conditional disorder-averaged V-cavity distribution $\tilde{\pi}_{\mathrm{BP}}^{(t)}(\tilde{m}
\mid 0)$ (`\label{eq:hcavity_0}`, l. 1517). -/
noncomputable def bpVDistMinus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (t : ℕ) : Measure ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
    ENNReal.ofReal (condDisorderWeight pTP pFP θ M C i false c y x0) •
      Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).2 ν i)

private lemma isProbabilityMeasure_dirac_mixture {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (i : Fin N) (b : Bool)
    (val : ∀ c : GroupTestingPool N K → Bool, TestOutcome c → (Fin N → Bool) → ℝ) :
    IsProbabilityMeasure
      (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        ENNReal.ofReal (condDisorderWeight pTP pFP θ M C i b c y x0) •
          Measure.dirac (val c y x0)) := by
  rw [isProbabilityMeasure_iff]
  simp only [finset_sum_measure_apply_se, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  have hnonneg : ∀ c : GroupTestingPool N K → Bool, ∀ y : TestOutcome c,
      ∀ x0 : Fin N → Bool, 0 ≤ condDisorderWeight pTP pFP θ M C i b c y x0 :=
    condDisorderWeight_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le M C i b
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun x0 _ ↦ hnonneg _ _ x0),
    ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ Finset.sum_nonneg fun x0 _ ↦ hnonneg _ y x0),
    ← ENNReal.ofReal_sum_of_nonneg
      (fun c _ ↦ Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x0 _ ↦ hnonneg c y x0),
    sum_condDisorderWeight_eq_one pTP pFP hθ₀ hθ₁ hreg i b, ENNReal.ofReal_one]

/-- `bpFDistPlus` is a Borel probability measure. -/
theorem isProbabilityMeasure_bpFDistPlus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (i : Fin N) (ν : GroupTestingPool N K) (t : ℕ) :
    IsProbabilityMeasure (bpFDistPlus pTP pFP θ M C i ν t) :=
  isProbabilityMeasure_dirac_mixture hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg i true _

/-- `bpFDistMinus` is a Borel probability measure. -/
theorem isProbabilityMeasure_bpFDistMinus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (i : Fin N) (ν : GroupTestingPool N K) (t : ℕ) :
    IsProbabilityMeasure (bpFDistMinus pTP pFP θ M C i ν t) :=
  isProbabilityMeasure_dirac_mixture hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg i false _

/-- `bpVDistPlus` is a Borel probability measure. -/
theorem isProbabilityMeasure_bpVDistPlus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (i : Fin N) (ν : GroupTestingPool N K) (t : ℕ) :
    IsProbabilityMeasure (bpVDistPlus pTP pFP θ M C i ν t) :=
  isProbabilityMeasure_dirac_mixture hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg i true _

/-- `bpVDistMinus` is a Borel probability measure. -/
theorem isProbabilityMeasure_bpVDistMinus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (i : Fin N) (ν : GroupTestingPool N K) (t : ℕ) :
    IsProbabilityMeasure (bpVDistMinus pTP pFP θ M C i ν t) :=
  isProbabilityMeasure_dirac_mixture hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg i false _

end ConditionalCavityDistributions

/-! ### 2. Bethe-Tree State Evolution and Equivalence to Population Dynamics -/

section TreeStateEvolution

/-- Bethe-tree BP state-evolution variable-node update (`\label{eq:SE_1}`, l. 1540). -/
noncomputable def bpStateEvolItemUpdate (θ : ℝ) (C : ℕ) (piHat : Measure ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin (C - 1) ↦ piHat).map (cavityItemCombine θ)

/-- Bethe-tree BP state-evolution positive-item pool-node update (`\label{eq:SE_h_1}`,
ll. 1559--1565). -/
noncomputable def bpStateEvolPoolUpdatePlus (pTP pFP θ : ℝ) (K : ℕ)
    (pi0 pi1 : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal pTP •
      (Measure.pi fun _ : Fin (K - 1) ↦
        ENNReal.ofReal (1 - θ) • pi0 + ENNReal.ofReal θ • pi1).map
        (cavityPoolCombine pTP pFP) +
    ENNReal.ofReal (1 - pTP) •
      (Measure.pi fun _ : Fin (K - 1) ↦
        ENNReal.ofReal (1 - θ) • pi0 + ENNReal.ofReal θ • pi1).map
        (cavityPoolCombine (1 - pTP) (1 - pFP))

/-- Bethe-tree BP state-evolution negative-item pool-node update (`\label{eq:SE_h_0}`,
ll. 1572--1592). -/
noncomputable def bpStateEvolPoolUpdateMinus (pTP pFP θ : ℝ) (K : ℕ)
    (pi0 pi1 : Measure ℝ) : Measure ℝ :=
  ∑ u : Fin (K - 1) → Bool,
    ENNReal.ofReal (∏ k : Fin (K - 1), if u k then θ else 1 - θ) •
      (let pPos := if (∃ k, u k = true) then pTP else pFP
       let prodU := Measure.pi fun k : Fin (K - 1) ↦ if u k then pi1 else pi0
       ENNReal.ofReal pPos • prodU.map (cavityPoolCombine pTP pFP) +
         ENNReal.ofReal (1 - pPos) • prodU.map (cavityPoolCombine (1 - pTP) (1 - pFP)))

/-- Synchronous one-step BP state-evolution map on `(π(m|0), π(m|1), π̂(m̂|0), π̂(m̂|1))`. -/
noncomputable def bpStateEvolStep (pTP pFP θ : ℝ) (K C : ℕ)
    (st : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ) :
    Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ :=
  (bpStateEvolItemUpdate θ C st.2.2.1,
   bpStateEvolItemUpdate θ C st.2.2.2,
   bpStateEvolPoolUpdateMinus pTP pFP θ K st.1 st.2.1,
   bpStateEvolPoolUpdatePlus pTP pFP θ K st.1 st.2.1)

/-- `t`-step BP state-evolution trajectory starting from `(δ_θ, δ_θ, δ_{1/2}, δ_{1/2})`
(ll. 1628--1635). -/
noncomputable def bpStateEvolTrajectory (pTP pFP θ : ℝ) (K C : ℕ) :
    ℕ → Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ
  | 0 => (Measure.dirac θ, Measure.dirac θ, Measure.dirac (1 / 2), Measure.dirac (1 / 2))
  | t + 1 => bpStateEvolStep pTP pFP θ K C (bpStateEvolTrajectory pTP pFP θ K C t)

/-- `\label{eq:SE_1}` coincides identically with the RS variable-cavity operator
`rsItemCavityUpdate`. -/
theorem bpStateEvolItemUpdate_eq_rsItemCavityUpdate (θ : ℝ) (C : ℕ) (piHat : Measure ℝ) :
    bpStateEvolItemUpdate θ C piHat = rsItemCavityUpdate θ C piHat := rfl

/-- `\label{eq:SE_h_1}` coincides identically with the RS positive pool-cavity operator
`rsPoolCavityUpdatePlus`. -/
theorem bpStateEvolPoolUpdatePlus_eq_rsPoolCavityUpdatePlus (pTP pFP θ : ℝ) (K : ℕ)
    (pi0 pi1 : Measure ℝ) :
    bpStateEvolPoolUpdatePlus pTP pFP θ K pi0 pi1 =
      rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1 := rfl

/-- `\label{eq:SE_h_0}` coincides identically with the RS negative pool-cavity operator
`rsPoolCavityUpdateMinus`. -/
theorem bpStateEvolPoolUpdateMinus_eq_rsPoolCavityUpdateMinus (pTP pFP θ : ℝ) (K : ℕ)
    (pi0 pi1 : Measure ℝ) :
    bpStateEvolPoolUpdateMinus pTP pFP θ K pi0 pi1 =
      rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1 := rfl

/-- Signed-difference representation (`\label{eq:SE_h_0}`, ll. 1584--1591) of
`bpStateEvolPoolUpdateMinus` relative to `bpStateEvolPoolUpdatePlus` for any bounded
Borel-measurable observable `g : ℝ → ℝ`. -/
theorem integral_bpStateEvolPoolUpdateMinus_eq_sub {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (K : ℕ) (pi0 pi1 : Measure ℝ)
    [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1]
    {g : ℝ → ℝ} (hg : Measurable g) (hbdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    ∫ mHat, g mHat ∂(bpStateEvolPoolUpdateMinus pTP pFP θ K pi0 pi1) =
      (∫ mHat, g mHat ∂(bpStateEvolPoolUpdatePlus pTP pFP θ K pi0 pi1)) -
        (1 - θ) ^ (K - 1) * (pTP - pFP) *
          ((∫ mHat, g mHat ∂((Measure.pi fun _ : Fin (K - 1) ↦ pi0).map
              (cavityPoolCombine pTP pFP))) -
            ∫ mHat, g mHat ∂((Measure.pi fun _ : Fin (K - 1) ↦ pi0).map
              (cavityPoolCombine (1 - pTP) (1 - pFP)))) := by
  rw [bpStateEvolPoolUpdateMinus_eq_rsPoolCavityUpdateMinus,
    bpStateEvolPoolUpdatePlus_eq_rsPoolCavityUpdatePlus]
  exact integral_rsPoolCavityUpdateMinus_eq_sub hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ K pi0 pi1 hg hbdd

/-- The `t`-step BP state-evolution trajectory starting from `(δ_θ, δ_θ, δ_{1/2}, δ_{1/2})`
equals the `t`-step RS population-dynamics trajectory `pdTrajectory pTP pFP θ K C
(pdStandardInit θ) t` for every `t : ℕ`. -/
theorem bpStateEvolTrajectory_eq_pdTrajectory (pTP pFP θ : ℝ) (K C t : ℕ) :
    bpStateEvolTrajectory pTP pFP θ K C t =
      pdTrajectory pTP pFP θ K C (pdStandardInit θ) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [bpStateEvolTrajectory, ih, pdTrajectory_succ]
    rfl

end TreeStateEvolution

/-! ### 3. Self-Averaging Empirical Cavity Distributions and Normalization Errata -/

section SelfAveraging

/-- Empirical defective-item F-cavity distribution (`\label{eq:pi_BP_SA_+}`, l. 1603). -/
noncomputable def empiricalFDistPlus (θ : ℝ) {N K : ℕ} (C : ℕ)
    (c : GroupTestingPool N K → Bool) (m : Fin N → GroupTestingPool N K → ℝ)
    (x0 : Fin N → Bool) : Measure ℝ :=
  ENNReal.ofReal (1 / ((N : ℝ) * θ * (C : ℝ))) •
    ∑ i : Fin N, ∑ ν ∈ activeItemPools c i,
      ENNReal.ofReal (boolReal (x0 i)) • Measure.dirac (m i ν)

/-- Corrected empirical non-defective-item F-cavity distribution (`\label{eq:pi_BP_SA_+}`,
l. 1606, normalized by $N(1-\theta)C$). -/
noncomputable def empiricalFDistMinus (θ : ℝ) {N K : ℕ} (C : ℕ)
    (c : GroupTestingPool N K → Bool) (m : Fin N → GroupTestingPool N K → ℝ)
    (x0 : Fin N → Bool) : Measure ℝ :=
  ENNReal.ofReal (1 / ((N : ℝ) * (1 - θ) * (C : ℝ))) •
    ∑ i : Fin N, ∑ ν ∈ activeItemPools c i,
      ENNReal.ofReal (1 - boolReal (x0 i)) • Measure.dirac (m i ν)

/-- Empirical defective-item V-cavity distribution (`\label{eq:pi_BP_SA_+}`, l. 1608). -/
noncomputable def empiricalVDistPlus (θ : ℝ) {N K : ℕ} (M : ℕ)
    (c : GroupTestingPool N K → Bool) (mTilde : GroupTestingPool N K → Fin N → ℝ)
    (x0 : Fin N → Bool) : Measure ℝ :=
  ENNReal.ofReal (1 / ((M : ℝ) * (K : ℝ) * θ)) •
    ∑ ν ∈ activePools c, ∑ i ∈ poolItems ν,
      ENNReal.ofReal (boolReal (x0 i)) • Measure.dirac (mTilde ν i)

/-- Corrected empirical non-defective-item V-cavity distribution (`\label{eq:pih_BP_SA_-}`,
l. 1610, normalized by $MK(1-\theta)$ with V-cavity messages $\tilde{m}_{\nu \to i}$). -/
noncomputable def empiricalVDistMinus (θ : ℝ) {N K : ℕ} (M : ℕ)
    (c : GroupTestingPool N K → Bool) (mTilde : GroupTestingPool N K → Fin N → ℝ)
    (x0 : Fin N → Bool) : Measure ℝ :=
  ENNReal.ofReal (1 / ((M : ℝ) * (K : ℝ) * (1 - θ))) •
    ∑ ν ∈ activePools c, ∑ i ∈ poolItems ν,
      ENNReal.ofReal (1 - boolReal (x0 i)) • Measure.dirac (mTilde ν i)

/-- Printed l. 1606 negative F-cavity empirical measure with denominator $N\theta C$. -/
noncomputable def printedEmpiricalFDistMinus (θ : ℝ) {N K : ℕ} (C : ℕ)
    (c : GroupTestingPool N K → Bool) (m : Fin N → GroupTestingPool N K → ℝ)
    (x0 : Fin N → Bool) : Measure ℝ :=
  ENNReal.ofReal (1 / ((N : ℝ) * θ * (C : ℝ))) •
    ∑ i : Fin N, ∑ ν ∈ activeItemPools c i,
      ENNReal.ofReal (1 - boolReal (x0 i)) • Measure.dirac (m i ν)

/-- Printed l. 1610 negative V-cavity empirical measure with denominator $MK\theta$. -/
noncomputable def printedEmpiricalVDistMinus (θ : ℝ) {N K : ℕ} (M : ℕ)
    (c : GroupTestingPool N K → Bool) (mTilde : GroupTestingPool N K → Fin N → ℝ)
    (x0 : Fin N → Bool) : Measure ℝ :=
  ENNReal.ofReal (1 / ((M : ℝ) * (K : ℝ) * θ)) •
    ∑ ν ∈ activePools c, ∑ i ∈ poolItems ν,
      ENNReal.ofReal (1 - boolReal (x0 i)) • Measure.dirac (mTilde ν i)

private lemma expected_sum_boolReal {N : ℕ} (θ : ℝ) :
    (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * ∑ i : Fin N, boolReal (x0 i)) =
      (N : ℝ) * θ := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hitem : ∀ i : Fin N,
      (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * boolReal (x0 i)) = θ := fun i ↦ by
    have hsplit : (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * boolReal (x0 i)) =
        ∑ x0 : Fin N → Bool with x0 i = true, bernoulliItemPrior θ x0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x0 _ ↦ ?_
      cases x0 i <;> simp
    rw [hsplit, sum_bernoulliItemPrior_filter_eq]; simp
  simp [hitem]

private lemma expected_sum_one_sub_boolReal {N : ℕ} (θ : ℝ) :
    (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * ∑ i : Fin N, (1 - boolReal (x0 i))) =
      (N : ℝ) * (1 - θ) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hitem : ∀ i : Fin N,
      (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * (1 - boolReal (x0 i))) = 1 - θ := fun i ↦ by
    have hsplit : (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * (1 - boolReal (x0 i))) =
        ∑ x0 : Fin N → Bool with x0 i = false, bernoulliItemPrior θ x0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x0 _ ↦ ?_
      cases x0 i <;> simp
    rw [hsplit, sum_bernoulliItemPrior_filter_eq]; simp
  simp [hitem]; ring

/-- Total mass of `empiricalFDistPlus` on a `(K, C)`-regular configuration with `0 < C`. -/
theorem empiricalFDistPlus_univ_of_isRegularPooling {θ : ℝ} (hθ₀ : 0 ≤ θ) {N K M C : ℕ}
    (hC : 0 < C) {c : GroupTestingPool N K → Bool} (hc : IsRegularPooling N K M C c)
    (m : Fin N → GroupTestingPool N K → ℝ) (x0 : Fin N → Bool) :
    (empiricalFDistPlus θ C c m x0) Set.univ =
      ENNReal.ofReal ((∑ i : Fin N, boolReal (x0 i)) / ((N : ℝ) * θ)) := by
  rw [empiricalFDistPlus, smul_apply, smul_eq_mul]
  simp only [finset_sum_measure_apply_se, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ boolReal_nonneg _), Finset.sum_const,
    (isRegularPooling_iff.mp hc).2, nsmul_eq_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg C) (boolReal_nonneg _)),
    ← Finset.mul_sum]
  have h1 : 0 ≤ 1 / ((N : ℝ) * θ * (C : ℝ)) := by positivity
  rw [← ENNReal.ofReal_mul h1]
  congr 1
  have hC' : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  field_simp [hC']

/-- Total mass of `empiricalFDistMinus` on a `(K, C)`-regular configuration with `0 < C`. -/
theorem empiricalFDistMinus_univ_of_isRegularPooling {θ : ℝ} (hθ₁ : θ ≤ 1) {N K M C : ℕ}
    (hC : 0 < C) {c : GroupTestingPool N K → Bool} (hc : IsRegularPooling N K M C c)
    (m : Fin N → GroupTestingPool N K → ℝ) (x0 : Fin N → Bool) :
    (empiricalFDistMinus θ C c m x0) Set.univ =
      ENNReal.ofReal ((∑ i : Fin N, (1 - boolReal (x0 i))) / ((N : ℝ) * (1 - θ))) := by
  rw [empiricalFDistMinus, smul_apply, smul_eq_mul]
  simp only [finset_sum_measure_apply_se, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ one_sub_boolReal_nonneg _), Finset.sum_const,
    (isRegularPooling_iff.mp hc).2, nsmul_eq_mul,
    ← ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg C) (one_sub_boolReal_nonneg _)),
    ← Finset.mul_sum]
  have h1 : 0 ≤ 1 / ((N : ℝ) * (1 - θ) * (C : ℝ)) := by
    have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
    positivity
  rw [← ENNReal.ofReal_mul h1]
  congr 1
  have hC' : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  field_simp [hC']

private lemma sum_activePools_sum_poolItems_eq_C_mul {N K M C : ℕ}
    {c : GroupTestingPool N K → Bool} (hc : IsRegularPooling N K M C c) (f : Fin N → ℝ) :
    (∑ ν ∈ activePools c, ∑ i ∈ poolItems ν, f i) = (C : ℝ) * ∑ i : Fin N, f i := by
  calc (∑ ν ∈ activePools c, ∑ i ∈ poolItems ν, f i)
    _ = ∑ ν ∈ activePools c, ∑ i : Fin N, (if i ∈ poolItems ν then f i else 0) := by
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ i : Fin N, ∑ ν ∈ activePools c, (if i ∈ poolItems ν then f i else 0) := Finset.sum_comm
    _ = ∑ i : Fin N, ∑ ν ∈ activeItemPools c i, f i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hact : activeItemPools c i = (activePools c).filter (fun ν ↦ i ∈ poolItems ν) := by
          ext ν; simp
        rw [hact, Finset.sum_filter]
    _ = (C : ℝ) * ∑ i : Fin N, f i := by
        simp [Finset.sum_const, (isRegularPooling_iff.mp hc).2, Finset.mul_sum]

/-- Prior-expected total mass of `empiricalFDistPlus` equals `1`. -/
theorem expected_empiricalFDistPlus_univ {θ : ℝ} (hθ₀ : 0 < θ) {N K M C : ℕ}
    (hN : 0 < N) (hC : 0 < C) {c : GroupTestingPool N K → Bool}
    (hc : IsRegularPooling N K M C c) (m : Fin N → GroupTestingPool N K → ℝ) :
    (∑ x0 : Fin N → Bool,
      bernoulliItemPrior θ x0 * ((empiricalFDistPlus θ C c m x0) Set.univ).toReal) = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [empiricalFDistPlus_univ_of_isRegularPooling hθ₀.le hC hc,
    ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun _ _ ↦ boolReal_nonneg _)
      (mul_nonneg (Nat.cast_nonneg N) hθ₀.le)),
    mul_div_assoc', ← Finset.sum_div, expected_sum_boolReal]
  field_simp [hN', hθ₀.ne']

/-- Prior-expected total mass of the corrected `empiricalFDistMinus` equals `1`. -/
theorem expected_empiricalFDistMinus_univ {θ : ℝ} (hθ₁ : θ < 1) {N K M C : ℕ}
    (hN : 0 < N) (hC : 0 < C) {c : GroupTestingPool N K → Bool}
    (hc : IsRegularPooling N K M C c) (m : Fin N → GroupTestingPool N K → ℝ) :
    (∑ x0 : Fin N → Bool,
      bernoulliItemPrior θ x0 * ((empiricalFDistMinus θ C c m x0) Set.univ).toReal) = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.ne'
  simp_rw [empiricalFDistMinus_univ_of_isRegularPooling hθ₁.le hC hc,
    ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun _ _ ↦ one_sub_boolReal_nonneg _)
      (mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hθ₁.le))),
    mul_div_assoc', ← Finset.sum_div, expected_sum_one_sub_boolReal]
  field_simp [hN', h1θ]

/-- Prior-expected total mass of `empiricalVDistPlus` equals `1`. -/
theorem expected_empiricalVDistPlus_univ {θ : ℝ} (hθ₀ : 0 < θ) {N K M C : ℕ}
    (hM : 0 < M) (hK : 0 < K) (hmul : N * C = K * M) {c : GroupTestingPool N K → Bool}
    (hc : IsRegularPooling N K M C c) (mTilde : GroupTestingPool N K → Fin N → ℝ) :
    (∑ x0 : Fin N → Bool,
      bernoulliItemPrior θ x0 * ((empiricalVDistPlus θ M c mTilde x0) Set.univ).toReal) = 1 := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hmul' : (N : ℝ) * (C : ℝ) = (K : ℝ) * (M : ℝ) := by exact_mod_cast hmul
  have huniv : ∀ x0 : Fin N → Bool,
      ((empiricalVDistPlus θ M c mTilde x0) Set.univ).toReal =
        ((C : ℝ) * ∑ i : Fin N, boolReal (x0 i)) / ((M : ℝ) * (K : ℝ) * θ) := fun x0 ↦ by
    rw [empiricalVDistPlus, smul_apply, smul_eq_mul]
    simp only [finset_sum_measure_apply_se, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ boolReal_nonneg _),
      ← ENNReal.ofReal_sum_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ boolReal_nonneg _),
      sum_activePools_sum_poolItems_eq_C_mul hc]
    have h1 : 0 ≤ 1 / ((M : ℝ) * (K : ℝ) * θ) := by positivity
    rw [← ENNReal.ofReal_mul h1, ENNReal.toReal_ofReal (mul_nonneg h1
      (mul_nonneg (Nat.cast_nonneg C) (Finset.sum_nonneg fun _ _ ↦ boolReal_nonneg _))),
      one_div_mul_eq_div]
  simp only [huniv, mul_div_assoc', ← Finset.sum_div,
    mul_left_comm (bernoulliItemPrior θ _) (C : ℝ), ← Finset.mul_sum, expected_sum_boolReal]
  calc ((C : ℝ) * ((N : ℝ) * θ)) / ((M : ℝ) * (K : ℝ) * θ)
    _ = (((N : ℝ) * (C : ℝ)) * θ) / (((K : ℝ) * (M : ℝ)) * θ) := by ring
    _ = 1 := by rw [hmul']; field_simp [hK', hM', hθ₀.ne']

/-- Prior-expected total mass of the corrected `empiricalVDistMinus` equals `1`. -/
theorem expected_empiricalVDistMinus_univ {θ : ℝ} (hθ₁ : θ < 1) {N K M C : ℕ}
    (hM : 0 < M) (hK : 0 < K) (hmul : N * C = K * M) {c : GroupTestingPool N K → Bool}
    (hc : IsRegularPooling N K M C c) (mTilde : GroupTestingPool N K → Fin N → ℝ) :
    (∑ x0 : Fin N → Bool,
      bernoulliItemPrior θ x0 * ((empiricalVDistMinus θ M c mTilde x0) Set.univ).toReal) = 1 := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.ne'
  have hmul' : (N : ℝ) * (C : ℝ) = (K : ℝ) * (M : ℝ) := by exact_mod_cast hmul
  have huniv : ∀ x0 : Fin N → Bool,
      ((empiricalVDistMinus θ M c mTilde x0) Set.univ).toReal =
        ((C : ℝ) * ∑ i : Fin N, (1 - boolReal (x0 i))) / ((M : ℝ) * (K : ℝ) * (1 - θ)) :=
    fun x0 ↦ by
      rw [empiricalVDistMinus, smul_apply, smul_eq_mul]
      simp only [finset_sum_measure_apply_se, smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ one_sub_boolReal_nonneg _),
        ← ENNReal.ofReal_sum_of_nonneg
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ one_sub_boolReal_nonneg _),
        sum_activePools_sum_poolItems_eq_C_mul hc]
      have h1 : 0 ≤ 1 / ((M : ℝ) * (K : ℝ) * (1 - θ)) := by
        have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁.le
        positivity
      rw [← ENNReal.ofReal_mul h1, ENNReal.toReal_ofReal (mul_nonneg h1
        (mul_nonneg (Nat.cast_nonneg C) (Finset.sum_nonneg fun _ _ ↦ one_sub_boolReal_nonneg _))),
        one_div_mul_eq_div]
  simp only [huniv, mul_div_assoc', ← Finset.sum_div,
    mul_left_comm (bernoulliItemPrior θ _) (C : ℝ), ← Finset.mul_sum,
    expected_sum_one_sub_boolReal]
  calc ((C : ℝ) * ((N : ℝ) * (1 - θ))) / ((M : ℝ) * (K : ℝ) * (1 - θ))
    _ = (((N : ℝ) * (C : ℝ)) * (1 - θ)) / (((K : ℝ) * (M : ℝ)) * (1 - θ)) := by ring
    _ = 1 := by rw [hmul']; field_simp [hK', hM', h1θ]

/-- Erratum counterexample (l. 1606): on `disjointPooling42` (`N = 4, K = 2, M = 2, C = 1`) at
`θ = 1 / 4`, the printed denominator $N\theta C$ gives prior-expected total mass `3 ≠ 1`. -/
theorem printedEmpiricalFDistMinus_expected_univ_ne_one
    (m : Fin 4 → GroupTestingPool 4 2 → ℝ) :
    (∑ x0 : Fin 4 → Bool,
      bernoulliItemPrior (1 / 4) x0 *
        ((printedEmpiricalFDistMinus (1 / 4) 1 disjointPooling42 m x0) Set.univ).toReal) = 3 := by
  have hc := isRegularPooling_disjointPooling42
  have huniv : ∀ x0 : Fin 4 → Bool,
      ((printedEmpiricalFDistMinus (1 / 4) 1 disjointPooling42 m x0) Set.univ).toReal =
        (∑ i : Fin 4, (1 - boolReal (x0 i))) / ((4 : ℝ) * (1 / 4)) := fun x0 ↦ by
    rw [printedEmpiricalFDistMinus, smul_apply, smul_eq_mul]
    simp only [finset_sum_measure_apply_se, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
      Finset.sum_const, (isRegularPooling_iff.mp hc).2, nsmul_eq_mul, Nat.cast_one, one_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ one_sub_boolReal_nonneg _), Nat.cast_ofNat]
    have h1 : 0 ≤ 1 / ((4 : ℝ) * (1 / 4)) := by norm_num
    rw [← ENNReal.ofReal_mul h1, ENNReal.toReal_ofReal (mul_nonneg h1
      (Finset.sum_nonneg fun _ _ ↦ one_sub_boolReal_nonneg _))]
    ring
  simp_rw [huniv, mul_div_assoc', ← Finset.sum_div, expected_sum_one_sub_boolReal]
  norm_num

/-- Erratum counterexample (l. 1610): on `disjointPooling42` (`N = 4, K = 2, M = 2, C = 1`) at
`θ = 1 / 4`, the printed denominator $MK\theta$ gives prior-expected total mass `3 ≠ 1`. -/
theorem printedEmpiricalVDistMinus_expected_univ_ne_one
    (mTilde : GroupTestingPool 4 2 → Fin 4 → ℝ) :
    (∑ x0 : Fin 4 → Bool,
      bernoulliItemPrior (1 / 4) x0 *
        ((printedEmpiricalVDistMinus (1 / 4) 2 disjointPooling42 mTilde x0) Set.univ).toReal) =
      3 := by
  have hc := isRegularPooling_disjointPooling42
  have huniv : ∀ x0 : Fin 4 → Bool,
      ((printedEmpiricalVDistMinus (1 / 4) 2 disjointPooling42 mTilde x0) Set.univ).toReal =
        (∑ i : Fin 4, (1 - boolReal (x0 i))) / ((2 : ℝ) * (2 : ℝ) * (1 / 4)) := fun x0 ↦ by
    rw [printedEmpiricalVDistMinus, smul_apply, smul_eq_mul]
    simp only [finset_sum_measure_apply_se, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ one_sub_boolReal_nonneg _),
      ← ENNReal.ofReal_sum_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ one_sub_boolReal_nonneg _),
      sum_activePools_sum_poolItems_eq_C_mul hc, Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h1 : 0 ≤ 1 / ((2 : ℝ) * (2 : ℝ) * (1 / 4)) := by norm_num
    rw [← ENNReal.ofReal_mul h1, ENNReal.toReal_ofReal (mul_nonneg h1
      (Finset.sum_nonneg fun _ _ ↦ one_sub_boolReal_nonneg _)), one_div_mul_eq_div]
  simp_rw [huniv, mul_div_assoc', ← Finset.sum_div, expected_sum_one_sub_boolReal]
  norm_num

end SelfAveraging

end Papers.arxiv_2110_10877

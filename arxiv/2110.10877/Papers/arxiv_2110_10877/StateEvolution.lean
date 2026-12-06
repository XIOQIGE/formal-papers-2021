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

import Mathlib.Tactic.Linter.Style

/-!
# State Evolution of Belief Propagation and Self-Averaging Cavity Distributions

Conditional disorder-averaged BP cavity distributions, Bethe-tree state-evolution operators, exact
equivalence between BP state evolution and replica-symmetric population dynamics, and self-averaging
empirical cavity distributions from Section V-B of Ayaka Sakata and Yoshiyuki Kabashima, *Decision
Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing*, arXiv:2110.10877
(`GT_ROC_IEEE_arxiv.tex`, ll. 1499--1699).

## Main declarations

* `Papers.arxiv_2110_10877.condDisorderWeight`, `Papers.arxiv_2110_10877.regularEdgePoolingCount`,
  `Papers.arxiv_2110_10877.condEdgeDisorderWeight`, `Papers.arxiv_2110_10877.bpFDistPlus`,
  `Papers.arxiv_2110_10877.bpFDistMinus`, `Papers.arxiv_2110_10877.bpVDistPlus`,
  `Papers.arxiv_2110_10877.bpVDistMinus`, `Papers.arxiv_2110_10877.bpFDistPlus_zero`,
  `Papers.arxiv_2110_10877.bpFDistMinus_zero`, `Papers.arxiv_2110_10877.bpVDistPlus_zero`,
  `Papers.arxiv_2110_10877.bpVDistMinus_zero`, `Papers.arxiv_2110_10877.bpFDistPlus_Ioo_eq_one`,
  `Papers.arxiv_2110_10877.bpFDistMinus_Ioo_eq_one`,
  `Papers.arxiv_2110_10877.bpVDistPlus_Ioo_eq_one`,
  `Papers.arxiv_2110_10877.bpVDistMinus_Ioo_eq_one`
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
  - Sec. V-B, Eqs. (66)--(69) (ll. 1507--1522):
    `condDisorderWeight`, `regularEdgePoolingCount`, `condEdgeDisorderWeight`, `bpFDistPlus`,
    `bpFDistMinus`, `bpVDistPlus`, `bpVDistMinus`, `isProbabilityMeasure_bpFDistPlus`,
    `isProbabilityMeasure_bpFDistMinus`, `isProbabilityMeasure_bpVDistPlus`,
    `isProbabilityMeasure_bpVDistMinus`, `bpFDistPlus_zero`, `bpFDistMinus_zero`,
    `bpVDistPlus_zero`, `bpVDistMinus_zero`, `bpFDistPlus_Ioo_eq_one`, `bpFDistMinus_Ioo_eq_one`,
    `bpVDistPlus_Ioo_eq_one`, `bpVDistMinus_Ioo_eq_one`.
  - Sec. V-B, Eqs. (70)--(72) (ll. 1539--1593) and
    initial-condition correspondence (ll. 1627--1635): `bpStateEvolItemUpdate`,
    `bpStateEvolPoolUpdatePlus`, `bpStateEvolPoolUpdateMinus`, `bpStateEvolStep`,
    `bpStateEvolTrajectory`, `bpStateEvolItemUpdate_eq_rsItemCavityUpdate`,
    `bpStateEvolPoolUpdatePlus_eq_rsPoolCavityUpdatePlus`,
    `bpStateEvolPoolUpdateMinus_eq_rsPoolCavityUpdateMinus`,
    `integral_bpStateEvolPoolUpdateMinus_eq_sub`, `bpStateEvolTrajectory_eq_pdTrajectory`.
  - Sec. V-B, Eqs. (73)--(76) (ll. 1602--1616):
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

public section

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

theorem condDisorderWeight_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (b : Bool) (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (x0 : Fin N → Bool) :
    condDisorderWeight pTP pFP θ M C i b c y x0 =
      (if x0 i = b then disorderProb pTP pFP θ M C c y x0 else 0) /
        (if b then θ else 1 - θ) := by rfl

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

/-- Active-edge `(K, C)`-regular `M`-test poolings on which candidate pool `ν` is tested
(`c ν = true`). -/
def regularEdgePoolingFinset (N K M C : ℕ) (ν : GroupTestingPool N K) :
    Finset (GroupTestingPool N K → Bool) :=
  (regularPoolingFinset N K M C).filter (fun c ↦ c ν = true)

theorem regularEdgePoolingFinset_def (N K M C : ℕ) (ν : GroupTestingPool N K) :
    regularEdgePoolingFinset N K M C ν =
      (regularPoolingFinset N K M C).filter (fun c ↦ c ν = true) := by rfl

/-- Number of `(K, C)`-regular `M`-test poolings on which candidate pool `ν` is tested. -/
def regularEdgePoolingCount (N K M C : ℕ) (ν : GroupTestingPool N K) : ℕ :=
  (regularEdgePoolingFinset N K M C ν).card

theorem regularEdgePoolingCount_def (N K M C : ℕ) (ν : GroupTestingPool N K) :
    regularEdgePoolingCount N K M C ν = (regularEdgePoolingFinset N K M C ν).card := by rfl

/-- Whenever at least one `(K, C)`-regular `M`-test pooling exists and `0 < M`, every candidate
pool `ν` is active in at least one `(K, C)`-regular `M`-test pooling (by $S_N$-symmetry). -/
theorem regularEdgePoolingCount_pos_of_pos {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M) (ν : GroupTestingPool N K) :
    0 < regularEdgePoolingCount N K M C ν := by
  classical
  obtain ⟨c0, hc0⟩ := regularPoolingCount_pos_iff.mp hreg
  have hact0 : (activePools c0).Nonempty := Finset.card_pos.mp (hc0.1.symm ▸ hM)
  obtain ⟨ν0, hν0_mem⟩ := hact0
  have hν0 : c0 ν0 = true := (mem_activePools_iff).mp hν0_mem
  have hcard_in : Fintype.card {x : Fin N // x ∈ poolItems ν0} =
      Fintype.card {x : Fin N // x ∈ poolItems ν} := by
    simp [Fintype.card_coe, card_poolItems]
  have hcard_out : Fintype.card {x : Fin N // ¬ x ∈ poolItems ν0} =
      Fintype.card {x : Fin N // ¬ x ∈ poolItems ν} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, card_poolItems, card_poolItems]
  let eIn := Fintype.equivOfCardEq hcard_in
  let eOut := Fintype.equivOfCardEq hcard_out
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ poolItems ν0)).symm.trans
      ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (· ∈ poolItems ν)))
  have hσ_mem : ∀ x : Fin N, σ x ∈ poolItems ν ↔ x ∈ poolItems ν0 := by
    intro x
    by_cases hx : x ∈ poolItems ν0
    · have h1 : (Equiv.sumCompl (· ∈ poolItems ν0)).symm x = Sum.inl ⟨x, hx⟩ :=
        (Equiv.sumCompl (· ∈ poolItems ν0)).symm_apply_eq.mpr rfl
      have hx' : σ x ∈ poolItems ν := by
        dsimp [σ]
        rw [h1, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
        exact (eIn ⟨x, hx⟩).2
      simp [hx, hx']
    · have h1 : (Equiv.sumCompl (· ∈ poolItems ν0)).symm x = Sum.inr ⟨x, hx⟩ :=
        (Equiv.sumCompl (· ∈ poolItems ν0)).symm_apply_eq.mpr rfl
      have hx' : σ x ∉ poolItems ν := by
        dsimp [σ]
        rw [h1, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
        exact (eOut ⟨x, hx⟩).2
      simp [hx, hx']
  let pushPool : GroupTestingPool N K ≃ GroupTestingPool N K :=
    { toFun := fun η ↦ ⟨η.1.map σ.toEmbedding, by simp [η.2]⟩
      invFun := fun η ↦ ⟨η.1.map σ.symm.toEmbedding, by simp [η.2]⟩
      left_inv := fun η ↦ Subtype.ext (by ext x; simp)
      right_inv := fun η ↦ Subtype.ext (by ext x; simp) }
  have hpush_ν0 : pushPool ν0 = ν := by
    apply GroupTestingPool.ext
    ext x
    change x ∈ (poolItems ν0).map σ.toEmbedding ↔ x ∈ poolItems ν
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hσ_mem y).mpr hy
    · intro hx
      refine ⟨σ.symm x, ?_, σ.apply_symm_apply x⟩
      exact (hσ_mem (σ.symm x)).mp (by simpa using hx)
  let c1 : GroupTestingPool N K → Bool := fun η ↦ c0 (pushPool.symm η)
  have hc1_ν : c1 ν = true := by
    simp only [c1, ← hpush_ν0, Equiv.symm_apply_apply, hν0]
  have hc1_act : activePools c1 = (activePools c0).map pushPool.toEmbedding := by
    ext η
    simp only [mem_activePools_iff, c1, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro h; exact ⟨pushPool.symm η, h, pushPool.apply_symm_apply η⟩
    · rintro ⟨η0, h, rfl⟩; simpa using h
  have hc1_item : ∀ i : Fin N,
      activeItemPools c1 i = (activeItemPools c0 (σ.symm i)).map pushPool.toEmbedding := by
    intro i; ext η
    simp only [mem_activeItemPools_iff, c1, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨pushPool.symm η, ⟨h1, ?_⟩, pushPool.apply_symm_apply η⟩
      rw [poolItems_def] at h2
      have h2' : i ∈ (pushPool (pushPool.symm η)).1 := by simpa using h2
      change i ∈ (pushPool.symm η).1.map σ.toEmbedding at h2'
      rw [Finset.mem_map] at h2'
      obtain ⟨y, hy, hyEq⟩ := h2'
      change σ y = i at hyEq
      rwa [← σ.symm_apply_apply y, hyEq] at hy
    · rintro ⟨η0, ⟨h1, h2⟩, rfl⟩
      refine ⟨by simpa using h1, ?_⟩
      change i ∈ η0.1.map σ.toEmbedding
      rw [Finset.mem_map]
      exact ⟨σ.symm i, h2, σ.apply_symm_apply i⟩
  have hc1_reg : IsRegularPooling N K M C c1 := by
    rw [isRegularPooling_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hc1_act, Finset.card_map, hc0.1]
    · rw [hc1_item i, Finset.card_map, hc0.2 (σ.symm i)]
  rw [regularEdgePoolingCount_def]
  exact Finset.card_pos.mpr ⟨c1, Finset.mem_filter.mpr
    ⟨by simpa [regularPoolingFinset_def] using hc1_reg, hc1_ν⟩⟩

/-- Conditional disorder probability $P_{\mathrm{rand}}(\bm{y}, \bm{c}, \bm{x}^{(0)} \mid
x_i^{(0)} = b, c_\nu = 1)$ of a `(K, C)`-regular `M`-test realization conditioned on item `i`
having state `b` and pool `ν` being active (`c ν = true`). -/
noncomputable def condEdgeDisorderWeight (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (b : Bool)
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) : ℝ :=
  if IsRegularPooling N K M C c ∧ c ν = true ∧ x0 i = b then
    groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 /
      ((regularEdgePoolingCount N K M C ν : ℝ) * (if b then θ else 1 - θ))
  else 0

theorem condEdgeDisorderWeight_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (b : Bool)
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) :
    condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0 =
      if IsRegularPooling N K M C c ∧ c ν = true ∧ x0 i = b then
        groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 /
          ((regularEdgePoolingCount N K M C ν : ℝ) * (if b then θ else 1 - θ))
      else 0 := by rfl

theorem condEdgeDisorderWeight_nonneg {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ}
    (M C : ℕ) (i : Fin N) (ν : GroupTestingPool N K) (b : Bool)
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) :
    0 ≤ condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0 := by
  rw [condEdgeDisorderWeight]
  by_cases hcond : IsRegularPooling N K M C c ∧ c ν = true ∧ x0 i = b
  · simp only [hcond]
    refine div_nonneg (mul_nonneg (groupTestLikelihood_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ c y x0)
        (bernoulliItemPrior_nonneg hθ₀ hθ₁ x0)) (mul_nonneg (Nat.cast_nonneg _) ?_)
    cases b <;> simp <;> linarith
  · simp only [hcond, ↓reduceIte, le_rfl]

/-- Total edge-conditioned disorder mass equals `1` whenever `0 < regularPoolingCount N K M C`,
`0 < M`, and `θ ∈ (0, 1)`. -/
theorem sum_condEdgeDisorderWeight_eq_one (pTP pFP : ℝ) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (b : Bool) :
    (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
      condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0) = 1 := by
  classical
  have hedge : 0 < regularEdgePoolingCount N K M C ν :=
    regularEdgePoolingCount_pos_of_pos hreg hM ν
  have hdenb : (if b then θ else 1 - θ) ≠ 0 := by cases b <;> simp <;> linarith
  have hdenE : (regularEdgePoolingCount N K M C ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hedge.ne'
  have hden : (regularEdgePoolingCount N K M C ν : ℝ) * (if b then θ else 1 - θ) ≠ 0 :=
    mul_ne_zero hdenE hdenb
  have hite_div : ∀ (P : Prop) [Decidable P] (a d : ℝ),
      (if P then a / d else 0) = (if P then a else 0) / d := by
    intro P _ a d
    by_cases hP : P <;> simp [hP]
  calc (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0)
    _ = (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
          if IsRegularPooling N K M C c ∧ c ν = true ∧ x0 i = b then
            groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0
          else 0) / ((regularEdgePoolingCount N K M C ν : ℝ) * (if b then θ else 1 - θ)) := by
        simp_rw [condEdgeDisorderWeight, hite_div, ← Finset.sum_div]
    _ = ((regularEdgePoolingCount N K M C ν : ℝ) * (if b then θ else 1 - θ)) /
          ((regularEdgePoolingCount N K M C ν : ℝ) * (if b then θ else 1 - θ)) := by
        congr 1
        calc (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
              if IsRegularPooling N K M C c ∧ c ν = true ∧ x0 i = b then
                groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0
              else 0)
          _ = ∑ c ∈ regularEdgePoolingFinset N K M C ν, ∑ x0 : Fin N → Bool with x0 i = b,
                ∑ y : TestOutcome c,
                  groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 := by
              rw [regularEdgePoolingFinset_def, regularPoolingFinset_def, Finset.sum_filter,
                Finset.sum_filter]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              by_cases hc : IsRegularPooling N K M C c
              · by_cases hν : c ν = true
                · simp only [hc, hν, true_and, ↓reduceIte,
                    Finset.sum_comm (s := (Finset.univ : Finset (TestOutcome c))),
                    Finset.sum_filter]
                  refine Finset.sum_congr rfl fun x0 _ ↦ ?_
                  by_cases hx : x0 i = b <;> simp only [hx, ↓reduceIte, Finset.sum_const_zero]
                · have hν' : c ν = false := Bool.eq_false_iff.mpr hν
                  simp only [hc, hν', Bool.false_eq_true, and_false, false_and, ↓reduceIte,
                    Finset.sum_const_zero]
              · simp only [hc, false_and, ↓reduceIte, Finset.sum_const_zero]
          _ = ∑ c ∈ regularEdgePoolingFinset N K M C ν, ∑ x0 : Fin N → Bool with x0 i = b,
                bernoulliItemPrior θ x0 := by
              refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x0 _ ↦ ?_
              rw [← Finset.sum_mul, sum_groupTestLikelihood, one_mul]
          _ = (regularEdgePoolingCount N K M C ν : ℝ) * (if b then θ else 1 - θ) := by
              simp_rw [sum_bernoulliItemPrior_filter_eq, Finset.sum_const,
                ← regularEdgePoolingCount_def, nsmul_eq_mul]
    _ = 1 := div_self hden

/-- Conditional disorder-averaged F-cavity distribution $\pi_{\mathrm{BP}}^{(t)}(m \mid 1)$
on an incident edge `(i, ν)` (`i ∈ poolItems ν`) conditioned on `c ν = true` and `x_i^{(0)} = 1`
(Eq. (66), l. 1508). -/
noncomputable def bpFDistPlus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (_hi : i ∈ poolItems ν) (t : ℕ) : Measure ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
    ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν true c y x0) •
      Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).1 i ν)

theorem bpFDistPlus_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    bpFDistPlus pTP pFP θ M C i ν hi t =
      ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν true c y x0) •
          Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).1 i ν) := by rfl

/-- Conditional disorder-averaged F-cavity distribution $\pi_{\mathrm{BP}}^{(t)}(m \mid 0)$
on an incident edge `(i, ν)` (`i ∈ poolItems ν`) conditioned on `c ν = true` and `x_i^{(0)} = 0`
(Eq. (67), l. 1510). -/
noncomputable def bpFDistMinus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (_hi : i ∈ poolItems ν) (t : ℕ) : Measure ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
    ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν false c y x0) •
      Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).1 i ν)

theorem bpFDistMinus_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    bpFDistMinus pTP pFP θ M C i ν hi t =
      ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν false c y x0) •
          Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).1 i ν) := by rfl

/-- Conditional disorder-averaged V-cavity distribution $\tilde{\pi}_{\mathrm{BP}}^{(t)}(\tilde{m}
\mid 1)$ on an incident edge `(i, ν)` (`i ∈ poolItems ν`) conditioned on `c ν = true` and
`x_i^{(0)} = 1` (Eq. (68), l. 1515). -/
noncomputable def bpVDistPlus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (_hi : i ∈ poolItems ν) (t : ℕ) : Measure ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
    ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν true c y x0) •
      Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).2 ν i)

theorem bpVDistPlus_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    bpVDistPlus pTP pFP θ M C i ν hi t =
      ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν true c y x0) •
          Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).2 ν i) := by rfl

/-- Conditional disorder-averaged V-cavity distribution $\tilde{\pi}_{\mathrm{BP}}^{(t)}(\tilde{m}
\mid 0)$ on an incident edge `(i, ν)` (`i ∈ poolItems ν`) conditioned on `c ν = true` and
`x_i^{(0)} = 0` (Eq. (69), l. 1517). -/
noncomputable def bpVDistMinus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (_hi : i ∈ poolItems ν) (t : ℕ) : Measure ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
    ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν false c y x0) •
      Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).2 ν i)

theorem bpVDistMinus_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    bpVDistMinus pTP pFP θ M C i ν hi t =
      ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν false c y x0) •
          Measure.dirac ((bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).2 ν i) := by rfl

private lemma isProbabilityMeasure_edge_dirac_mixture {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (b : Bool)
    (val : ∀ c : GroupTestingPool N K → Bool, TestOutcome c → (Fin N → Bool) → ℝ) :
    IsProbabilityMeasure
      (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0) •
          Measure.dirac (val c y x0)) := by
  rw [isProbabilityMeasure_iff]
  simp only [finset_sum_measure_apply_se, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  have hnonneg : ∀ c : GroupTestingPool N K → Bool, ∀ y : TestOutcome c,
      ∀ x0 : Fin N → Bool, 0 ≤ condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0 :=
    condEdgeDisorderWeight_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le M C i ν b
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun x0 _ ↦ hnonneg _ _ x0),
    ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ Finset.sum_nonneg fun x0 _ ↦ hnonneg _ y x0),
    ← ENNReal.ofReal_sum_of_nonneg
      (fun c _ ↦ Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x0 _ ↦ hnonneg c y x0),
    sum_condEdgeDisorderWeight_eq_one pTP pFP hθ₀ hθ₁ hreg hM i ν b, ENNReal.ofReal_one]

/-- `bpFDistPlus` is a Borel probability measure. -/
theorem isProbabilityMeasure_bpFDistPlus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    IsProbabilityMeasure (bpFDistPlus pTP pFP θ M C i ν hi t) :=
  isProbabilityMeasure_edge_dirac_mixture hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg hM i ν true _

/-- `bpFDistMinus` is a Borel probability measure. -/
theorem isProbabilityMeasure_bpFDistMinus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    IsProbabilityMeasure (bpFDistMinus pTP pFP θ M C i ν hi t) :=
  isProbabilityMeasure_edge_dirac_mixture hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg hM i ν false _

/-- `bpVDistPlus` is a Borel probability measure. -/
theorem isProbabilityMeasure_bpVDistPlus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    IsProbabilityMeasure (bpVDistPlus pTP pFP θ M C i ν hi t) :=
  isProbabilityMeasure_edge_dirac_mixture hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg hM i ν true _

/-- `bpVDistMinus` is a Borel probability measure. -/
theorem isProbabilityMeasure_bpVDistMinus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    IsProbabilityMeasure (bpVDistMinus pTP pFP θ M C i ν hi t) :=
  isProbabilityMeasure_edge_dirac_mixture hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg hM i ν false _

private lemma edge_dirac_mixture_eq_const {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (b : Bool) (a : ℝ)
    (val : ∀ c : GroupTestingPool N K → Bool, TestOutcome c → (Fin N → Bool) → ℝ)
    (hval : ∀ c y x0, IsRegularPooling N K M C c → c ν = true → x0 i = b → val c y x0 = a) :
    (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
      ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0) •
        Measure.dirac (val c y x0)) = Measure.dirac a := by
  have hterm : ∀ c (y : TestOutcome c) x0,
      ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0) •
        Measure.dirac (val c y x0) =
      ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0) •
        Measure.dirac a := fun c y x0 ↦ by
    by_cases hcond : IsRegularPooling N K M C c ∧ c ν = true ∧ x0 i = b
    · rw [hval c y x0 hcond.1 hcond.2.1 hcond.2.2]
    · rw [condEdgeDisorderWeight]
      simp only [hcond, ↓reduceIte, ENNReal.ofReal_zero, zero_smul]
  simp_rw [hterm, ← Finset.sum_smul]
  have hnonneg := condEdgeDisorderWeight_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le M C i ν b
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun x0 _ ↦ hnonneg _ _ x0),
    ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ Finset.sum_nonneg fun x0 _ ↦ hnonneg _ y x0),
    ← ENNReal.ofReal_sum_of_nonneg
      (fun c _ ↦ Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x0 _ ↦ hnonneg c y x0),
    sum_condEdgeDisorderWeight_eq_one pTP pFP hθ₀ hθ₁ hreg hM i ν b, ENNReal.ofReal_one, one_smul]

private lemma bpTrajectory_mem_Ioo {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (c : GroupTestingPool N K → Bool) (y : TestOutcome c)
    (t : ℕ) :
    (∀ i ν, c ν = true → i ∈ poolItems ν →
      (bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).1 i ν ∈ Set.Ioo 0 1) ∧
    (∀ ν i, c ν = true → i ∈ poolItems ν →
      (bpTrajectory pTP pFP θ c y (bpStandardInit θ c) t).2 ν i ∈ Set.Ioo 0 1) := by
  induction t with
  | zero =>
    refine ⟨fun i ν hc hi ↦ ?_, fun ν i hc hi ↦ ?_⟩
    · rw [bpTrajectory_zero, bpStandardInit_fst]; simp [hc, hi, hθ₀, hθ₁]
    · rw [bpTrajectory_zero, bpStandardInit_snd]; simp [hc, hi]; norm_num
  | succ t ih =>
    refine ⟨fun i ν hc hi ↦ ?_, fun ν i hc hi ↦ ?_⟩
    · rw [bpTrajectory_succ]
      exact bpItemToPoolStep_mem_Ioo hθ₀ hθ₁ ih.2 hc hi
    · rw [bpTrajectory_succ]
      exact bpPoolToItemStep_mem_Ioo hpTP₀ hpTP₁ hpFP₀ hpFP₁ y
        (fun j μ hμ hj ↦ Set.Ioo_subset_Icc_self (ih.1 j μ hμ hj)) hc hi

private lemma edge_dirac_mixture_Ioo_eq_one {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (b : Bool)
    (val : ∀ c : GroupTestingPool N K → Bool, TestOutcome c → (Fin N → Bool) → ℝ)
    (hval : ∀ c y x0, IsRegularPooling N K M C c → c ν = true → x0 i = b →
      val c y x0 ∈ Set.Ioo 0 1) :
    (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
      ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0) •
        Measure.dirac (val c y x0)) (Set.Ioo 0 1) = 1 := by
  rw [finset_sum_measure_apply_se]
  have hterm : ∀ c : GroupTestingPool N K → Bool,
      (∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0) •
          Measure.dirac (val c y x0)) (Set.Ioo 0 1) =
      ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        ENNReal.ofReal (condEdgeDisorderWeight pTP pFP θ M C i ν b c y x0) := fun c ↦ by
    simp only [finset_sum_measure_apply_se, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x0 _ ↦ ?_
    by_cases hcond : IsRegularPooling N K M C c ∧ c ν = true ∧ x0 i = b
    · rw [Measure.dirac_apply_of_mem (hval c y x0 hcond.1 hcond.2.1 hcond.2.2), mul_one]
    · rw [condEdgeDisorderWeight]
      simp only [hcond, ↓reduceIte, ENNReal.ofReal_zero, zero_mul]
  simp_rw [hterm]
  have hnonneg := condEdgeDisorderWeight_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le M C i ν b
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun x0 _ ↦ hnonneg _ _ x0),
    ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ Finset.sum_nonneg fun x0 _ ↦ hnonneg _ y x0),
    ← ENNReal.ofReal_sum_of_nonneg
      (fun c _ ↦ Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x0 _ ↦ hnonneg c y x0),
    sum_condEdgeDisorderWeight_eq_one pTP pFP hθ₀ hθ₁ hreg hM i ν b, ENNReal.ofReal_one]

/-- Every `bpFDistPlus` lies strictly in `(0, 1)` with full probability `1` (no sentinel `0`). -/
theorem bpFDistPlus_Ioo_eq_one {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    bpFDistPlus pTP pFP θ M C i ν hi t (Set.Ioo 0 1) = 1 :=
  edge_dirac_mixture_Ioo_eq_one hpTP₀.le hpTP₁.le hpFP₀.le hpFP₁.le hθ₀ hθ₁ hreg hM i ν true _
    fun c y _ _ hc _ ↦ (bpTrajectory_mem_Ioo hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y t).1 i ν hc hi

/-- Every `bpFDistMinus` lies strictly in `(0, 1)` with full probability `1` (no sentinel `0`). -/
theorem bpFDistMinus_Ioo_eq_one {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    bpFDistMinus pTP pFP θ M C i ν hi t (Set.Ioo 0 1) = 1 :=
  edge_dirac_mixture_Ioo_eq_one hpTP₀.le hpTP₁.le hpFP₀.le hpFP₁.le hθ₀ hθ₁ hreg hM i ν false _
    fun c y _ _ hc _ ↦ (bpTrajectory_mem_Ioo hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y t).1 i ν hc hi

/-- Every `bpVDistPlus` lies strictly in `(0, 1)` with full probability `1` (no sentinel `0`). -/
theorem bpVDistPlus_Ioo_eq_one {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    bpVDistPlus pTP pFP θ M C i ν hi t (Set.Ioo 0 1) = 1 :=
  edge_dirac_mixture_Ioo_eq_one hpTP₀.le hpTP₁.le hpFP₀.le hpFP₁.le hθ₀ hθ₁ hreg hM i ν true _
    fun c y _ _ hc _ ↦ (bpTrajectory_mem_Ioo hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y t).2 ν i hc hi

/-- Every `bpVDistMinus` lies strictly in `(0, 1)` with full probability `1` (no sentinel `0`). -/
theorem bpVDistMinus_Ioo_eq_one {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) (t : ℕ) :
    bpVDistMinus pTP pFP θ M C i ν hi t (Set.Ioo 0 1) = 1 :=
  edge_dirac_mixture_Ioo_eq_one hpTP₀.le hpTP₁.le hpFP₀.le hpFP₁.le hθ₀ hθ₁ hreg hM i ν false _
    fun c y _ _ hc _ ↦ (bpTrajectory_mem_Ioo hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y t).2 ν i hc hi

/-- At `t = 0`, `bpFDistPlus` equals `δ_θ`. -/
theorem bpFDistPlus_zero {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) :
    bpFDistPlus pTP pFP θ M C i ν hi 0 = Measure.dirac θ :=
  edge_dirac_mixture_eq_const hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg hM i ν true θ _
    fun c _ _ _ hc _ ↦ by rw [bpTrajectory_zero, bpStandardInit_fst]; simp [hc, hi]

/-- At `t = 0`, `bpFDistMinus` equals `δ_θ`. -/
theorem bpFDistMinus_zero {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) :
    bpFDistMinus pTP pFP θ M C i ν hi 0 = Measure.dirac θ :=
  edge_dirac_mixture_eq_const hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg hM i ν false θ _
    fun c _ _ _ hc _ ↦ by rw [bpTrajectory_zero, bpStandardInit_fst]; simp [hc, hi]

/-- At `t = 0`, `bpVDistPlus` equals `δ_{1/2}`. -/
theorem bpVDistPlus_zero {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) :
    bpVDistPlus pTP pFP θ M C i ν hi 0 = Measure.dirac (1 / 2) :=
  edge_dirac_mixture_eq_const hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg hM i ν true (1 / 2) _
    fun c _ _ _ hc _ ↦ by rw [bpTrajectory_zero, bpStandardInit_snd]; simp [hc, hi]

/-- At `t = 0`, `bpVDistMinus` equals `δ_{1/2}`. -/
theorem bpVDistMinus_zero {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hreg : 0 < regularPoolingCount N K M C) (hM : 0 < M)
    (i : Fin N) (ν : GroupTestingPool N K) (hi : i ∈ poolItems ν) :
    bpVDistMinus pTP pFP θ M C i ν hi 0 = Measure.dirac (1 / 2) :=
  edge_dirac_mixture_eq_const hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hreg hM i ν false (1 / 2) _
    fun c _ _ _ hc _ ↦ by rw [bpTrajectory_zero, bpStandardInit_snd]; simp [hc, hi]

end ConditionalCavityDistributions

/-! ### 2. Bethe-Tree State Evolution and Equivalence to Population Dynamics -/

section TreeStateEvolution

/-- Bethe-tree BP state-evolution variable-node update (Eq. (70), l. 1540). -/
noncomputable def bpStateEvolItemUpdate (θ : ℝ) (C : ℕ) (piHat : Measure ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin (C - 1) ↦ piHat).map (cavityItemCombine θ)

/-- Bethe-tree BP state-evolution positive-item pool-node update (Eq. (71),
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

/-- Bethe-tree BP state-evolution negative-item pool-node update (Eq. (72),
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

/-- Eq. (70) coincides identically with the RS variable-cavity operator
`rsItemCavityUpdate`. -/
theorem bpStateEvolItemUpdate_eq_rsItemCavityUpdate (θ : ℝ) (C : ℕ) (piHat : Measure ℝ) :
    bpStateEvolItemUpdate θ C piHat = rsItemCavityUpdate θ C piHat := by
  rw [bpStateEvolItemUpdate, rsItemCavityUpdate_def, rsItemCombineMeasure_def]

/-- Eq. (71) coincides identically with the RS positive pool-cavity operator
`rsPoolCavityUpdatePlus`. -/
theorem bpStateEvolPoolUpdatePlus_eq_rsPoolCavityUpdatePlus (pTP pFP θ : ℝ) (K : ℕ)
    (pi0 pi1 : Measure ℝ) :
    bpStateEvolPoolUpdatePlus pTP pFP θ K pi0 pi1 =
      rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1 := by
  rw [bpStateEvolPoolUpdatePlus, rsPoolCavityUpdatePlus_def, rsPriorMixtureMeasure_def]

/-- Eq. (72) coincides identically with the RS negative pool-cavity operator
`rsPoolCavityUpdateMinus`. -/
theorem bpStateEvolPoolUpdateMinus_eq_rsPoolCavityUpdateMinus (pTP pFP θ : ℝ) (K : ℕ)
    (pi0 pi1 : Measure ℝ) :
    bpStateEvolPoolUpdateMinus pTP pFP θ K pi0 pi1 =
      rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1 := by
  rw [bpStateEvolPoolUpdateMinus, rsPoolCavityUpdateMinus_def]

/-- Signed-difference representation (Eq. (72), ll. 1584--1591) of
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
  | zero => rw [bpStateEvolTrajectory, pdTrajectory_zero, pdStandardInit_def]
  | succ t ih =>
    simp_rw [bpStateEvolTrajectory, ih, pdTrajectory_succ, bpStateEvolStep, pdStep_def,
      bpStateEvolItemUpdate_eq_rsItemCavityUpdate,
      bpStateEvolPoolUpdatePlus_eq_rsPoolCavityUpdatePlus,
      bpStateEvolPoolUpdateMinus_eq_rsPoolCavityUpdateMinus]

end TreeStateEvolution

/-! ### 3. Self-Averaging Empirical Cavity Distributions and Normalization Errata -/

section SelfAveraging

/-- Empirical defective-item F-cavity distribution (Eq. (73), l. 1603). -/
noncomputable def empiricalFDistPlus (θ : ℝ) {N K : ℕ} (C : ℕ)
    (c : GroupTestingPool N K → Bool) (m : Fin N → GroupTestingPool N K → ℝ)
    (x0 : Fin N → Bool) : Measure ℝ :=
  ENNReal.ofReal (1 / ((N : ℝ) * θ * (C : ℝ))) •
    ∑ i : Fin N, ∑ ν ∈ activeItemPools c i,
      ENNReal.ofReal (boolReal (x0 i)) • Measure.dirac (m i ν)

/-- Corrected empirical non-defective-item F-cavity distribution (Eq. (74),
l. 1606, normalized by $N(1-\theta)C$). -/
noncomputable def empiricalFDistMinus (θ : ℝ) {N K : ℕ} (C : ℕ)
    (c : GroupTestingPool N K → Bool) (m : Fin N → GroupTestingPool N K → ℝ)
    (x0 : Fin N → Bool) : Measure ℝ :=
  ENNReal.ofReal (1 / ((N : ℝ) * (1 - θ) * (C : ℝ))) •
    ∑ i : Fin N, ∑ ν ∈ activeItemPools c i,
      ENNReal.ofReal (1 - boolReal (x0 i)) • Measure.dirac (m i ν)

/-- Empirical defective-item V-cavity distribution (Eq. (75), l. 1608). -/
noncomputable def empiricalVDistPlus (θ : ℝ) {N K : ℕ} (M : ℕ)
    (c : GroupTestingPool N K → Bool) (mTilde : GroupTestingPool N K → Fin N → ℝ)
    (x0 : Fin N → Bool) : Measure ℝ :=
  ENNReal.ofReal (1 / ((M : ℝ) * (K : ℝ) * θ)) •
    ∑ ν ∈ activePools c, ∑ i ∈ poolItems ν,
      ENNReal.ofReal (boolReal (x0 i)) • Measure.dirac (mTilde ν i)

/-- Corrected empirical non-defective-item V-cavity distribution (Eq. (76),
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

attribute [nolint defsWithUnderscore]
  bpFDistMinus bpFDistPlus bpStateEvolItemUpdate bpStateEvolPoolUpdateMinus
  bpStateEvolPoolUpdatePlus bpStateEvolStep bpStateEvolTrajectory bpVDistMinus bpVDistPlus
  condDisorderWeight condEdgeDisorderWeight empiricalFDistMinus empiricalFDistPlus
  empiricalVDistMinus empiricalVDistPlus printedEmpiricalFDistMinus printedEmpiricalVDistMinus
  regularEdgePoolingCount regularEdgePoolingFinset

end Papers.arxiv_2110_10877

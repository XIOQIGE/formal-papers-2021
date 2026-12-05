module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Beyond Pointwise
   Submodularity: Non-Monotone Adaptive Submodular Maximization subject to Knapsack and
   $k$-System Constraints", arXiv:2104.04853, https://arxiv.org/abs/2104.04853. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AdaptiveSubmodular.Greedy
public import Papers.arxiv_2104_04853.KnapsackDefs

import Papers.arxiv_2104_04853.DisjointConcat

/-!
# Knapsack-Constrained Non-Monotone Adaptive Submodular Maximization

This module formalizes Section 3.2 of Shaojie Tang, *Beyond Pointwise Submodularity: Non-Monotone
Adaptive Submodular Maximization subject to Knapsack and $k$-System Constraints*
(`monotoneandnonmonotone-knapsack-k-system.tex`), building on the
knapsack feasibility and Algorithm 1 policy definitions in `Papers.arxiv_2104_04853.KnapsackDefs`
and the disjoint-range concatenation inequality in `Papers.arxiv_2104_04853.DisjointConcat`.
All proofs use standard Lean axioms.

* **Generalized rejected-item bound and Wolsey critical-index dominance**:
  pointwise-submodularity-free rejected-item terminal marginal inequality
  `knapsack_mul_rejected_le_expectedUtility`, tight concatenation bound
  `knapsack_greedySampled_tight_bound`, feasible-comparator bound
  `knapsack_greedySampled_bound_of_feasible`, and Lemma 2 (``)
  `knapsack_greedySampled_bound`.
* **Main approximation guarantees**: Corollaries 1–2 (``, ``), Equation
  `` (`knapsack_opt_le_weighted_candidates`), parametric approximation
  `knapsack_sad_parametric_approx`, Theorem 1 `knapsack_sad_one_tenth_approx` (`1/10`-approximation
  at `(δ₀, δ₁, δ₂) = (1/2, 1/5, 2/5)`), and the Section 3.2 equivalence remark
  (`knapsackCandidate2_half_eq_candidate3`, `knapsackSADPolicy_half_eq_mix_two`).

## Main declarations

* `Papers.arxiv_2104_04853.knapsack_mul_rejected_le_expectedUtility`
* `Papers.arxiv_2104_04853.knapsack_greedySampled_tight_bound`
* `Papers.arxiv_2104_04853.knapsack_greedySampled_bound_of_feasible`
* `Papers.arxiv_2104_04853.knapsack_greedySampled_bound`
* `Papers.arxiv_2104_04853.knapsack_candidate2_bound`
* `Papers.arxiv_2104_04853.knapsack_candidate3_bound`
* `Papers.arxiv_2104_04853.knapsack_opt_le_weighted_candidates`
* `Papers.arxiv_2104_04853.knapsack_sad_parametric_approx`
* `Papers.arxiv_2104_04853.knapsack_sad_one_tenth_approx`
* `Papers.arxiv_2104_04853.knapsackCandidate2_half_eq_candidate3`
* `Papers.arxiv_2104_04853.knapsackSADPolicy_half_eq_mix_two`

## Source correspondence

* `monotoneandnonmonotone-knapsack-k-system.tex`:
  * Section 3.2, generalized Lemma 5 (lines 347–357):
    `Papers.arxiv_2104_04853.knapsack_mul_rejected_le_expectedUtility`.
  * Section 3.2, Lemma 2 (``, Equation ``):
    `Papers.arxiv_2104_04853.knapsack_greedySampled_tight_bound`,
    `Papers.arxiv_2104_04853.knapsack_greedySampled_bound_of_feasible`,
    `Papers.arxiv_2104_04853.knapsack_greedySampled_bound`.
  * Section 3.2, Corollary 1 (``):
    `Papers.arxiv_2104_04853.knapsack_candidate2_bound`.
  * Section 3.2, Corollary 2 (``):
    `Papers.arxiv_2104_04853.knapsack_candidate3_bound`.
  * Section 3.2, Equation `` and Theorem 1 (line 369):
    `Papers.arxiv_2104_04853.knapsack_opt_le_weighted_candidates`,
    `Papers.arxiv_2104_04853.knapsack_sad_parametric_approx`,
    `Papers.arxiv_2104_04853.knapsack_sad_one_tenth_approx`.
  * Section 3.2, Remark (line 399):
    `Papers.arxiv_2104_04853.knapsackCandidate2_half_eq_candidate3`,
    `Papers.arxiv_2104_04853.knapsackSADPolicy_half_eq_mix_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_04853

open AdaptiveSubmodular
open scoped BigOperators NNReal ENNReal

/-! ### Generalized Lemma 5, Wolsey critical-index bound, Lemma 2, and Corollaries 1–2 -/

section LemmaTwoAndCorollaries
variable {E O : Type*} [Fintype E] [Fintype O]

/-- **Rejected-Item Terminal Marginal Bound**: for any nonnegative adaptive submodular `(f, p)` and
`0 ≤ σ ≤ 1`, `σ` times the expected sum of positive terminal marginals over rejected items is at
most `(knapsackGreedySampled f p c b σ).expectedUtility f p` without pointwise submodularity. -/
theorem knapsack_mul_rejected_le_expectedUtility
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    (c : E → ℝ) (b : ℝ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    σ * (∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
      (by
        classical
        exact ∑ φ : E → O, (p φ).toReal *
          ∑ e ∈ (deferredRejectedSet f p (knapsackFeasibleSets c b) c S φ).filter
              (fun e ↦ 0 < condMarginal f p e ((knapsackGreedyDet f p c b S).finalObs φ)),
            condMarginal f p e ((knapsackGreedyDet f p c b S).finalObs φ))) ≤
    (knapsackGreedySampled f p c b σ).expectedUtility f p := by
  classical
  have hgain := mul_rejected_le_gain hf_sub (knapsackFeasibleSets c b) c h0 h1
  have hempty : 0 ≤ emptyExpected f p := emptyExpected_nonneg p (fun φ ↦ hf_nonneg ∅ φ)
  rw [knapsackGreedySampled_def]
  simp_rw [knapsackGreedyDet_def]
  linarith

private lemma sum_deferredPrefixFinset_succ_eq
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w c : E → ℝ)
    (S : Finset E) (φ : E → O)
    (t : Fin (deferredSelectedList f p ℱ w S φ).length) :
    ∑ x ∈ deferredPrefixFinset f p ℱ w S φ t.succ, c x =
      ∑ j : Fin (deferredSelectedList f p ℱ w S φ).length,
        if j ≤ t then c (deferredStepItem f p ℱ w S φ j) else 0 := by
  classical
  let L := deferredSelectedList f p ℱ w S φ
  have hpref_sum_step : ∀ j : Fin L.length,
      ∑ x ∈ deferredPrefixFinset f p ℱ w S φ j.succ, c x =
        ∑ x ∈ deferredPrefixFinset f p ℱ w S φ j.castSucc, c x +
          c (deferredStepItem f p ℱ w S φ j) := by
    intro j
    have hnot : deferredStepItem f p ℱ w S φ j ∉
        deferredPrefixFinset f p ℱ w S φ j.castSucc := by
      intro hm
      have hsucc := deferredPrefixFinset_succ f p ℱ w S φ j
      have hc1 : (deferredPrefixFinset f p ℱ w S φ j.succ).card = j.val + 1 := by
        rw [card_deferredPrefixFinset]; rfl
      have hc2 : (deferredPrefixFinset f p ℱ w S φ j.castSucc).card = j.val := by
        rw [card_deferredPrefixFinset]; rfl
      rw [hsucc, Finset.insert_eq_of_mem hm, hc2] at hc1
      omega
    rw [deferredPrefixFinset_succ, Finset.sum_insert hnot, add_comm]
  have hpref_nat_eq : ∀ (k : ℕ) (hk : k ≤ L.length),
      ∑ x ∈ deferredPrefixFinset f p ℱ w S φ ⟨k, Nat.lt_succ_of_le hk⟩, c x =
        ∑ j : Fin L.length, if j.val < k then c (deferredStepItem f p ℱ w S φ j) else 0 := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (L.length + 1)) = 0 := rfl
      simp [h0]
    | succ u ih =>
      have hu_lt : u < L.length := Nat.lt_of_succ_le hk
      let ju : Fin L.length := ⟨u, hu_lt⟩
      have hcast : ju.castSucc = (⟨u, Nat.lt_succ_of_le (Nat.le_of_lt hu_lt)⟩ :
          Fin (L.length + 1)) := rfl
      have hsucc : ju.succ = (⟨u + 1, Nat.lt_succ_of_le hk⟩ : Fin (L.length + 1)) := rfl
      rw [← hsucc, hpref_sum_step ju, hcast, ih (Nat.le_of_lt hu_lt)]
      have hstep : ∀ j : Fin L.length,
          (if j.val < u + 1 then c (deferredStepItem f p ℱ w S φ j) else 0) =
          (if j.val < u then c (deferredStepItem f p ℱ w S φ j) else 0) +
            if j = ju then c (deferredStepItem f p ℱ w S φ j) else 0 := fun j ↦ by
        by_cases hju : j = ju
        · subst hju; simp [ju]
        · have hneq : j.val ≠ u := fun heq ↦ hju (Fin.ext heq)
          have hiff : j.val < u + 1 ↔ j.val < u := by omega
          simp [hju, hiff]
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
  have hlen : t.succ.val ≤ L.length := t.isLt
  have heq := hpref_nat_eq t.succ.val hlen
  have hfin : (⟨t.succ.val, Nat.lt_succ_of_le hlen⟩ : Fin (L.length + 1)) = t.succ := by
    ext; rfl
  rw [hfin] at heq
  rw [heq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : j.val < t.succ.val ↔ j ≤ t := by
    simp only [Fin.val_succ, Nat.lt_succ_iff, Fin.le_def]
  simp only [hiff]

private lemma knapsack_density_charge_le [Nonempty E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    (S : Finset E) {φ : E → O} (hφ : φ ∈ p.support)
    (t_star : Fin (deferredSelectedList f p (knapsackFeasibleSets c b) c S φ).length) :
    (condMarginal f p (deferredStepItem f p (knapsackFeasibleSets c b) c S φ t_star)
        (deferredStepObs f p (knapsackFeasibleSets c b) c S φ t_star.castSucc) /
      c (deferredStepItem f p (knapsackFeasibleSets c b) c S φ t_star)) *
      ∑ x ∈ deferredPrefixFinset f p (knapsackFeasibleSets c b) c S φ t_star.succ, c x ≤
    ∑ j : Fin (deferredSelectedList f p (knapsackFeasibleSets c b) c S φ).length,
      condMarginal f p (deferredStepItem f p (knapsackFeasibleSets c b) c S φ j)
        (deferredStepObs f p (knapsackFeasibleSets c b) c S φ j.castSucc) := by
  let ℱ := knapsackFeasibleSets c b
  let ρ (i : Fin (deferredSelectedList f p ℱ c S φ).length) : ℝ :=
    condMarginal f p (deferredStepItem f p ℱ c S φ i) (deferredStepObs f p ℱ c S φ i.castSucc) /
      c (deferredStepItem f p ℱ c S φ i)
  have hanti : Antitone ρ := antitone_step_score hf_sub (isHereditaryFamily_knapsackFeasibleSets
    (fun e ↦ le_of_lt (hc_pos e)) (le_trans (le_of_lt (hc_pos (Classical.arbitrary E)))
      (hc_le _))) hc_pos S hφ
  change ρ t_star * ∑ x ∈ deferredPrefixFinset f p ℱ c S φ t_star.succ, c x ≤ _
  rw [sum_deferredPrefixFinset_succ_eq f p ℱ c c S φ t_star, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j ≤ t_star
  · simp only [hj, ↓reduceIte]
    have hρ_le : ρ t_star ≤ ρ j := hanti hj
    have hc_nn : 0 ≤ c (deferredStepItem f p ℱ c S φ j) := le_of_lt (hc_pos _)
    have hmul := mul_le_mul_of_nonneg_right hρ_le hc_nn
    dsimp only [ρ] at hmul
    rwa [div_mul_cancel₀ _ (ne_of_gt (hc_pos _))] at hmul
  · simp only [hj, ↓reduceIte, mul_zero]
    exact le_of_lt (condMarginal_deferredStepItem_pos f p ℱ c S φ j)

private lemma exists_knapsack_critical_index [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    (S U : Finset E) {φ : E → O} (hφ : φ ∈ p.support)
    (hQ : ((U \ ((hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S).selectedSet φ ∪
        deferredRejectedSet f p (knapsackFeasibleSets c b) c S φ)).filter
      (fun q ↦ 0 < condMarginal f p q
        ((hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S).finalObs φ))).Nonempty) :
    ∃ (t_star : Fin (deferredSelectedList f p (knapsackFeasibleSets c b) c S φ).length)
      (q_star : E),
      q_star ∈ (U \ ((hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S).selectedSet φ ∪
          deferredRejectedSet f p (knapsackFeasibleSets c b) c S φ)).filter
        (fun q ↦ 0 < condMarginal f p q
          ((hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S).finalObs φ)) ∧
      b < ∑ x ∈ deferredPrefixFinset f p (knapsackFeasibleSets c b) c S φ t_star.succ, c x +
        c q_star ∧
      ∀ q ∈ (U \ ((hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S).selectedSet φ ∪
          deferredRejectedSet f p (knapsackFeasibleSets c b) c S φ)).filter
        (fun q ↦ 0 < condMarginal f p q
          ((hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S).finalObs φ)),
        insert q (deferredPrefixFinset f p (knapsackFeasibleSets c b) c S φ t_star.castSucc) ∈
          knapsackFeasibleSets c b := by
  let ℱ := knapsackFeasibleSets c b
  let dg := hereditaryGreedyDet f p ℱ c S
  let L := deferredSelectedList f p ℱ c S φ
  let K := deferredRejectedSet f p ℱ c S φ
  let Q := (U \ (dg.selectedSet φ ∪ K)).filter (fun q ↦ 0 < condMarginal f p q (dg.finalObs φ))
  obtain ⟨q₀, hq₀⟩ : Q.Nonempty := hQ
  have hq₀_not : q₀ ∉ dg.selectedSet φ ∪ K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq₀).1).2
  have hq₀_not_mem := insert_notMem_of_notMem_selected_union_rejected hf_sub ℱ hc_pos S hφ
    hq₀_not (Finset.mem_filter.mp hq₀).2
  have hq₀_not_sel : q₀ ∉ dg.selectedSet φ := fun hm ↦ hq₀_not (Finset.mem_union_left _ hm)
  have hV_gt : b < ∑ x ∈ dg.selectedSet φ, c x + c q₀ := by
    have hnot : ¬ (∑ x ∈ insert q₀ (dg.selectedSet φ), c x ≤ b) := by
      simpa only [ℱ, mem_knapsackFeasibleSets_iff] using hq₀_not_mem
    rw [Finset.sum_insert hq₀_not_sel, add_comm] at hnot
    exact lt_of_not_ge hnot
  have hm_pos : 0 < L.length := by
    by_contra hm0
    have hdg_empty : dg.selectedSet φ = ∅ := by
      rw [← deferredPrefixFinset_last f p ℱ c S φ]
      have h0 : Fin.last L.length = 0 := by ext; simp [Nat.eq_zero_of_not_pos hm0]
      rw [h0, deferredPrefixFinset_zero]
    have hq₀_le : c q₀ ≤ b := hc_le q₀
    rw [hdg_empty, Finset.sum_empty, zero_add] at hV_gt
    linarith
  have hcrit_exists : ∀ q ∈ Q, ∃ i : Fin L.length,
      b < ∑ x ∈ deferredPrefixFinset f p ℱ c S φ i.succ, c x + c q := by
    intro q hq
    refine ⟨⟨L.length - 1, Nat.sub_lt hm_pos Nat.one_pos⟩, ?_⟩
    have hlast_eq : (⟨L.length - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ : Fin L.length).succ =
        Fin.last L.length := by
      ext; change L.length - 1 + 1 = L.length; omega
    rw [hlast_eq, deferredPrefixFinset_last]
    have hq_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
    have hq_not_mem := insert_notMem_of_notMem_selected_union_rejected hf_sub ℱ hc_pos S hφ
      hq_not (Finset.mem_filter.mp hq).2
    have hq_not_sel : q ∉ dg.selectedSet φ := fun hm ↦ hq_not (Finset.mem_union_left _ hm)
    have hnot : ¬ (∑ x ∈ insert q (dg.selectedSet φ), c x ≤ b) := by
      simpa only [ℱ, mem_knapsackFeasibleSets_iff] using hq_not_mem
    rw [Finset.sum_insert hq_not_sel, add_comm] at hnot
    exact lt_of_not_ge hnot
  let crit (q : E) : Fin L.length :=
    if hq : q ∈ Q then
      Finset.min' (Finset.univ.filter (fun i : Fin L.length ↦
        b < ∑ x ∈ deferredPrefixFinset f p ℱ c S φ i.succ, c x + c q))
        (by
          obtain ⟨i, hi⟩ := hcrit_exists q hq
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    else ⟨0, hm_pos⟩
  have hcrit_spec : ∀ q ∈ Q,
      b < ∑ x ∈ deferredPrefixFinset f p ℱ c S φ (crit q).succ, c x + c q ∧
      ∀ j : Fin L.length, j < crit q →
        ∑ x ∈ deferredPrefixFinset f p ℱ c S φ j.succ, c x + c q ≤ b := by
    intro q hq
    have hne : (Finset.univ.filter (fun i : Fin L.length ↦
        b < ∑ x ∈ deferredPrefixFinset f p ℱ c S φ i.succ, c x + c q)).Nonempty := by
      obtain ⟨i, hi⟩ := hcrit_exists q hq
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hcrit_eq : crit q = Finset.min' _ hne := by simp only [crit, hq, ↓reduceDIte]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have hmem := Finset.min'_mem _ hne
      rw [← hcrit_eq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · by_contra hgt
      have hmem : j ∈ Finset.univ.filter (fun i : Fin L.length ↦
          b < ∑ x ∈ deferredPrefixFinset f p ℱ c S φ i.succ, c x + c q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hgt⟩
      have hle := Finset.min'_le _ j hmem
      rw [← hcrit_eq] at hle
      exact (lt_irrefl j) (lt_of_lt_of_le hj hle)
  let t_star : Fin L.length := (Q.image crit).min' (Finset.Nonempty.image ⟨q₀, hq₀⟩ crit)
  obtain ⟨q_star, hq_star_Q, hcrit_q_star⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Q.image crit) (Finset.Nonempty.image ⟨q₀, hq₀⟩ crit))
  have ht_star_le : ∀ q ∈ Q, t_star ≤ crit q := fun q hq ↦
    Finset.min'_le (Q.image crit) (crit q) (Finset.mem_image_of_mem crit hq)
  refine ⟨t_star, q_star, hq_star_Q, ?_, fun q hq ↦ ?_⟩
  · have htmp := (hcrit_spec q_star hq_star_Q).1
    rwa [show crit q_star = t_star from hcrit_q_star] at htmp
  · have hq_not_pref : q ∉ deferredPrefixFinset f p ℱ c S φ t_star.castSucc := by
      intro hm
      have hsub_last := monotone_deferredPrefixFinset f p ℱ c S φ
        (Fin.le_last t_star.castSucc) hm
      rw [deferredPrefixFinset_last] at hsub_last
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
        (Finset.mem_union_left _ hsub_last)
    rw [mem_knapsackFeasibleSets_iff, Finset.sum_insert hq_not_pref, add_comm]
    cases htv : t_star.val with
    | zero =>
      have ht0 : t_star.castSucc = 0 := by ext; exact htv
      rw [ht0, deferredPrefixFinset_zero, Finset.sum_empty, zero_add]
      exact hc_le q
    | succ u =>
      have hu_lt : u < L.length := Nat.lt_of_succ_lt (htv ▸ t_star.isLt : u + 1 < L.length)
      let j : Fin L.length := ⟨u, hu_lt⟩
      have hj_succ : j.succ = t_star.castSucc := by ext; simp [j, htv]
      have hj_lt : j < t_star := by
        change j.val < t_star.val; simp only [j, htv]; exact Nat.lt_succ_self u
      rw [← hj_succ]
      exact (hcrit_spec q hq).2 j (lt_of_lt_of_le hj_lt (ht_star_le q hq))

private lemma knapsack_unconsidered_step_bound [DecidableEq E] [Nonempty E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    {d_star : DetPolicy E O} (hd_feas : ∀ φ ∈ p.support, d_star.selectedSet φ ∈
      knapsackFeasibleSets c b)
    (S : Finset E) {φ : E → O} (hφ : φ ∈ p.support) :
    ∑ q ∈ (d_star.selectedSet φ \
        ((hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S).selectedSet φ ∪
          deferredRejectedSet f p (knapsackFeasibleSets c b) c S φ)).filter
        (fun q ↦ 0 < condMarginal f p q
          ((hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S).finalObs φ)),
      condMarginal f p q ((hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S).finalObs φ) ≤
    (∑ i : Fin (deferredSelectedList f p (knapsackFeasibleSets c b) c S φ).length,
      condMarginal f p (deferredStepItem f p (knapsackFeasibleSets c b) c S φ i)
        (deferredStepObs f p (knapsackFeasibleSets c b) c S φ i.castSucc)) +
      singletonExpected f p (bestSingletonItem f p) := by
  let ℱ := knapsackFeasibleSets c b
  let dg := hereditaryGreedyDet f p ℱ c S
  let L := deferredSelectedList f p ℱ c S φ
  let K := deferredRejectedSet f p ℱ c S φ
  let ψ_fin := dg.finalObs φ
  let Q := (d_star.selectedSet φ \ (dg.selectedSet φ ∪ K)).filter
    (fun q ↦ 0 < condMarginal f p q ψ_fin)
  have hsteps_nn : 0 ≤ ∑ i : Fin L.length,
      condMarginal f p (deferredStepItem f p ℱ c S φ i) (deferredStepObs f p ℱ c S φ i.castSucc) :=
    Finset.sum_nonneg fun i _ ↦ le_of_lt (condMarginal_deferredStepItem_pos f p ℱ c S φ i)
  have hbest_nn : 0 ≤ singletonExpected f p (bestSingletonItem f p) :=
    singletonExpected_nonneg p _ (fun φ' ↦ hf_nonneg _ φ')
  by_cases hQ_empty : Q = ∅
  · change ∑ q ∈ Q, condMarginal f p q ψ_fin ≤ _
    rw [hQ_empty, Finset.sum_empty]
    linarith
  obtain ⟨t_star, q_star, hq_star_Q, hb_lt, hprefix_insert_mem⟩ :=
    exists_knapsack_critical_index hf_sub hc_pos hc_le S (d_star.selectedSet φ) hφ
      (Finset.nonempty_iff_ne_empty.mpr hQ_empty)
  have hq_star_bound : condMarginal f p q_star ψ_fin ≤
      singletonExpected f p (bestSingletonItem f p) := by
    have hq_star_not : q_star ∉ dg.selectedSet φ ∪ K :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq_star_Q).1).2
    have hq_star_not_dom : q_star ∉ ψ_fin.dom := by
      rw [dg.dom_finalObs φ]
      exact fun hm ↦ hq_star_not (Finset.mem_union_left _ hm)
    have hpos_fin : 0 < probConsistent p ψ_fin :=
      probConsistent_pos_iff.mpr ⟨φ, hφ, dg.finalObs_consistentWith_self φ⟩
    exact (hf_sub.condMarginal_le_singletonExpected (fun φ' ↦ hf_nonneg _ φ') hpos_fin
      hq_star_not_dom).trans (singletonExpected_le_bestSingletonItem f p q_star)
  let ρ : ℝ :=
    condMarginal f p (deferredStepItem f p ℱ c S φ t_star)
      (deferredStepObs f p ℱ c S φ t_star.castSucc) /
      c (deferredStepItem f p ℱ c S φ t_star)
  have hQ_erase_div : ∀ q ∈ Q.erase q_star, condMarginal f p q ψ_fin ≤ ρ * c q := by
    intro q hq_er
    have hq : q ∈ Q := Finset.mem_of_mem_erase hq_er
    have hq_not : q ∉ dg.selectedSet φ ∪ K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
    have hdiv : condMarginal f p q ψ_fin / c q ≤ ρ :=
      div_le_step_div_of_notMem_selected_union_rejected hf_sub ℱ hc_pos S hφ hq_not
        (Finset.mem_filter.mp hq).2 t_star (hprefix_insert_mem q hq)
    exact (div_le_iff₀ (hc_pos q)).mp hdiv
  have hρ_nn : 0 ≤ ρ :=
    div_nonneg (le_of_lt (condMarginal_deferredStepItem_pos f p ℱ c S φ t_star))
      (le_of_lt (hc_pos _))
  have hQ_erase_sum : ∑ q ∈ Q.erase q_star, condMarginal f p q ψ_fin ≤
      ρ * ∑ q ∈ Q.erase q_star, c q := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq ↦ hQ_erase_div q hq
  have hcost_Q_erase : ∑ q ∈ Q.erase q_star, c q ≤
      ∑ x ∈ deferredPrefixFinset f p ℱ c S φ t_star.succ, c x := by
    have hQ_sub : Q ⊆ d_star.selectedSet φ := fun x hx ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
    have hsplit : ∑ q ∈ Q.erase q_star, c q + c q_star = ∑ q ∈ Q, c q :=
      Finset.sum_erase_add Q c hq_star_Q
    have hQ_le_dstar : ∑ q ∈ Q, c q ≤ ∑ x ∈ d_star.selectedSet φ, c x :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ_sub (fun x _ _ ↦ le_of_lt (hc_pos x))
    have hdstar_le_b : ∑ x ∈ d_star.selectedSet φ, c x ≤ b :=
      mem_knapsackFeasibleSets_iff.mp (hd_feas φ hφ)
    linarith
  have hcharge := knapsack_density_charge_le hf_sub hc_pos hc_le S hφ t_star
  have hsplit_Q : ∑ q ∈ Q, condMarginal f p q ψ_fin =
      ∑ q ∈ Q.erase q_star, condMarginal f p q ψ_fin + condMarginal f p q_star ψ_fin :=
    (Finset.sum_erase_add Q (fun q ↦ condMarginal f p q ψ_fin) hq_star_Q).symm
  have hfinal_erase : ∑ q ∈ Q.erase q_star, condMarginal f p q ψ_fin ≤
      ∑ j : Fin L.length,
        condMarginal f p (deferredStepItem f p ℱ c S φ j)
          (deferredStepObs f p ℱ c S φ j.castSucc) :=
    hQ_erase_sum.trans ((mul_le_mul_of_nonneg_left hcost_Q_erase hρ_nn).trans hcharge)
  change ∑ q ∈ Q, condMarginal f p q ψ_fin ≤ _
  linarith

/-- **Tight Knapsack Bernoulli-Greedy Concatenation Bound**: for any nonnegative adaptive
submodular `(f, p)`, positive costs `0 < c e` with `c e ≤ b`, `0 < σ ≤ 1`, and any
knapsack-feasible policy `π_star`,
`(π_star.concat (knapsackGreedySampled f p c b σ)).expectedUtility f p ≤
(1 + 1 / σ) * (knapsackGreedySampled f p c b σ).expectedUtility f p +
singletonExpected f p (bestSingletonItem f p)`. -/
theorem knapsack_greedySampled_tight_bound [Nonempty E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {π_star : AdaptivePolicy E O} (hfeas : IsKnapsackFeasible p c b π_star) :
    (π_star.concat (knapsackGreedySampled f p c b σ)).expectedUtility f p ≤
      (1 + 1 / σ) * (knapsackGreedySampled f p c b σ).expectedUtility f p +
        singletonExpected f p (bestSingletonItem f p) := by
  classical
  rw [knapsackGreedySampled_def]
  refine expectedUtility_concat_hereditaryGreedySampled_sub_le hf_sub (fun φ ↦ hf_nonneg ∅ φ)
    (knapsackFeasibleSets c b) c hσ_pos hσ_le zero_le_one π_star fun d_star hd_star S φ hφ ↦ ?_
  simpa only [one_mul] using
    knapsack_unconsidered_step_bound hf_nonneg hf_sub hc_pos hc_le
      (fun φ' hφ' ↦ mem_knapsackFeasibleSets_iff.mpr
        (isKnapsackFeasible_iff.mp hfeas d_star hd_star φ' hφ')) S hφ

/-- **Knapsack Bernoulli-Greedy Concatenation Bound (Feasible Comparator)**: for any nonnegative
adaptive submodular `(f, p)`, positive item costs `0 < c e` with `c e ≤ b`, `0 < σ ≤ 1`, and any
knapsack-feasible adaptive policy `π_star`,
`(π_star.concat (knapsackGreedySampled f p c b σ)).expectedUtility f p ≤
(2 + 1 / σ) * (knapsackGreedySampled f p c b σ).expectedUtility f p +
singletonExpected f p (bestSingletonItem f p)`. -/
theorem knapsack_greedySampled_bound_of_feasible [Nonempty E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {π_star : AdaptivePolicy E O} (hfeas : IsKnapsackFeasible p c b π_star) :
    (π_star.concat (knapsackGreedySampled f p c b σ)).expectedUtility f p ≤
      (2 + 1 / σ) * (knapsackGreedySampled f p c b σ).expectedUtility f p +
        singletonExpected f p (bestSingletonItem f p) := by
  have htight := knapsack_greedySampled_tight_bound hf_nonneg hf_sub hc_pos hc_le hσ_pos hσ_le hfeas
  have hnn : 0 ≤ (knapsackGreedySampled f p c b σ).expectedUtility f p :=
    AdaptivePolicy.expectedUtility_nonneg hf_nonneg p _
  linarith

/-- **Knapsack Bernoulli-Greedy Concatenation Bound**: for any nonnegative adaptive submodular
`(f, p)`, positive item costs `0 < c e` with `c e ≤ b`, `0 < σ ≤ 1`, and optimal knapsack-feasible
policy `π_opt`,
`(π_opt.concat (knapsackGreedySampled f p c b σ)).expectedUtility f p ≤
(2 + 1 / σ) * (knapsackGreedySampled f p c b σ).expectedUtility f p +
singletonExpected f p (bestSingletonItem f p)`. -/
theorem knapsack_greedySampled_bound [Nonempty E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKnapsackPolicy f p c b π_opt) :
    (π_opt.concat (knapsackGreedySampled f p c b σ)).expectedUtility f p ≤
      (2 + 1 / σ) * (knapsackGreedySampled f p c b σ).expectedUtility f p +
        singletonExpected f p (bestSingletonItem f p) :=
  knapsack_greedySampled_bound_of_feasible hf_nonneg hf_sub hc_pos hc_le hσ_pos hσ_le
    hopt.isKnapsackFeasible

/-- Concatenation upper bound for `knapsackCandidate2` (`π^2`) with sampling parameter
`0 < δ₀ ≤ 1` against an optimal knapsack-feasible policy `π_opt`. -/
theorem knapsack_candidate2_bound [Nonempty E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    {δ₀ : ℝ} (h0 : 0 < δ₀) (h1 : δ₀ ≤ 1)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKnapsackPolicy f p c b π_opt) :
    (π_opt.concat (knapsackCandidate2 f p c b δ₀)).expectedUtility f p ≤
      (2 + 1 / δ₀) * (knapsackCandidate2 f p c b δ₀).expectedUtility f p +
        singletonExpected f p (bestSingletonItem f p) := by
  rw [knapsackCandidate2_def]
  exact knapsack_greedySampled_bound hf_nonneg hf_sub hc_pos hc_le h0 h1 hopt

/-- Concatenation upper bound for `knapsackCandidate3` (`π^3`) with sampling parameter
`0 ≤ δ₀ < 1` (corresponding to `1 - δ₀ ∈ (0, 1]`) against an optimal knapsack-feasible policy
`π_opt`. -/
theorem knapsack_candidate3_bound [Nonempty E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (h1 : δ₀ < 1)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKnapsackPolicy f p c b π_opt) :
    (π_opt.concat (knapsackCandidate3 f p c b δ₀)).expectedUtility f p ≤
      (2 + 1 / (1 - δ₀)) * (knapsackCandidate3 f p c b δ₀).expectedUtility f p +
        singletonExpected f p (bestSingletonItem f p) := by
  rw [knapsackCandidate3_def]
  exact knapsack_greedySampled_bound hf_nonneg hf_sub hc_pos hc_le (sub_pos.mpr h1)
    (sub_le_self 1 h0) hopt

end LemmaTwoAndCorollaries

/-! ### Main Theorem 1 (1/10-approximation), parametric bound, and Section 3.2 remark -/

section MainTheorem
variable {E O : Type*} [Fintype E] [Fintype O]

/-- Weighted candidate upper bound: for `0 < δ₀ < 1`, nonnegative adaptive submodular `(f, p)`,
positive item costs `0 < c e` with `c e ≤ b`, and optimal knapsack-feasible policy `π_opt`, the
weighted sum of expected utilities of `knapsackCandidate1`, `knapsackCandidate2`, and
`knapsackCandidate3` dominates `π_opt.expectedUtility f p`. -/
theorem knapsack_opt_le_weighted_candidates [Nonempty E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    {δ₀ : ℝ} (h0 : 0 < δ₀) (h1 : δ₀ < 1)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKnapsackPolicy f p c b π_opt) :
    π_opt.expectedUtility f p ≤
      (2 + 1 / δ₀) * (knapsackCandidate2 f p c b δ₀).expectedUtility f p +
        (2 + 1 / (1 - δ₀)) * (knapsackCandidate3 f p c b δ₀).expectedUtility f p +
        2 * (knapsackCandidate1 f p).expectedUtility f p := by
  have hbuild : ∀ T : Finset E, ∀ φ ∈ p.support,
      (knapsackGreedyDet f p c b T).selectedSet φ ⊆ T := fun T φ _ ↦
    selectedSet_knapsackGreedyDet_subset f p c b T φ
  have hcomb := expectedUtility_le_concat_bernoulliSample_add_one_sub (le_of_lt h0) (le_of_lt h1)
    hf_nonneg hf_sub π_opt hbuild
  rw [← knapsackGreedySampled_eq_bernoulliSample, ← knapsackCandidate2_def,
    ← knapsackGreedySampled_eq_bernoulliSample, ← knapsackCandidate3_def] at hcomb
  have h2 := knapsack_candidate2_bound hf_nonneg hf_sub hc_pos hc_le h0 (le_of_lt h1) hopt
  have h3 := knapsack_candidate3_bound hf_nonneg hf_sub hc_pos hc_le (le_of_lt h0) h1 hopt
  rw [expectedUtility_knapsackCandidate1]
  linarith

/-- **Parametric Approximation Ratio for `knapsackSADPolicy`**: for any `0 < δ₀ < 1`, nonnegative
adaptive submodular `(f, p)`, positive item costs `0 < c e` with `c e ≤ b`, and optimal
knapsack-feasible policy `π_opt`, setting `δ₁ = 2 / denom` and `δ₂ = (2 + 1 / δ₀) / denom` with
`denom = 6 + 1 / δ₀ + 1 / (1 - δ₀)` yields
`(1 / denom) * π_opt.expectedUtility f p ≤
(knapsackSADPolicy f p c b δ₀ δ₁ δ₂).expectedUtility f p`. -/
theorem knapsack_sad_parametric_approx [Nonempty E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    {δ₀ : ℝ} (h0 : 0 < δ₀) (h1 : δ₀ < 1)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKnapsackPolicy f p c b π_opt) :
    let denom : ℝ := 6 + 1 / δ₀ + 1 / (1 - δ₀)
    (1 / denom) * π_opt.expectedUtility f p ≤
      (knapsackSADPolicy f p c b δ₀ (2 / denom) ((2 + 1 / δ₀) / denom)).expectedUtility f p := by
  intro denom
  have h1m0 : 0 < 1 - δ₀ := sub_pos.mpr h1
  have hden_pos : 0 < denom := by positivity
  have hw1_nn : 0 ≤ 2 / denom := by positivity
  have hw2_nn : 0 ≤ (2 + 1 / δ₀) / denom := by positivity
  have hden_eq : denom = 2 + (2 + 1 / δ₀) + (2 + 1 / (1 - δ₀)) := by dsimp [denom]; ring
  have hw12_le : 2 / denom + (2 + 1 / δ₀) / denom ≤ 1 := by
    rw [← add_div, div_le_one hden_pos, hden_eq]
    have : 0 ≤ 2 + 1 / (1 - δ₀) := by positivity
    linarith
  have hw3_eq : 1 - 2 / denom - (2 + 1 / δ₀) / denom = (2 + 1 / (1 - δ₀)) / denom := by
    have h1 : denom = 2 + (2 + 1 / δ₀) + (2 + 1 / (1 - δ₀)) := hden_eq
    have hdn : denom ≠ 0 := ne_of_gt hden_pos
    have hsub : 1 - 2 / denom - (2 + 1 / δ₀) / denom =
        (denom - 2 - (2 + 1 / δ₀)) / denom := by
      rw [← div_self hdn]
      ring
    rw [hsub]
    congr 1
    linarith [h1]
  rw [knapsackSADPolicy_def, AdaptivePolicy.expectedUtility_mix3 hw1_nn hw2_nn hw12_le, hw3_eq]
  have hbound := knapsack_opt_le_weighted_candidates hf_nonneg hf_sub hc_pos hc_le h0 h1 hopt
  have hdiv := div_le_div_of_nonneg_right hbound (le_of_lt hden_pos)
  calc
    (1 / denom) * π_opt.expectedUtility f p = π_opt.expectedUtility f p / denom := by ring
    _ ≤ ((2 + 1 / δ₀) * (knapsackCandidate2 f p c b δ₀).expectedUtility f p +
          (2 + 1 / (1 - δ₀)) * (knapsackCandidate3 f p c b δ₀).expectedUtility f p +
          2 * (knapsackCandidate1 f p).expectedUtility f p) / denom := hdiv
    _ = (2 / denom) * (knapsackCandidate1 f p).expectedUtility f p +
          ((2 + 1 / δ₀) / denom) * (knapsackCandidate2 f p c b δ₀).expectedUtility f p +
          ((2 + 1 / (1 - δ₀)) / denom) * (knapsackCandidate3 f p c b δ₀).expectedUtility f p := by
        ring

/-- **`1 / 10`-Approximation Guarantee for `knapsackSADPolicy`**: for any nonnegative adaptive
submodular objective `(f, p)`, positive item costs `0 < c e` with `c e ≤ b`, and optimal
knapsack-feasible policy `π_opt`, `knapsackSADPolicy` with parameters `δ₀ = 1 / 2`, `δ₁ = 1 / 5`,
and `δ₂ = 2 / 5` achieves at least `1 / 10` of the optimal expected utility. -/
theorem knapsack_sad_one_tenth_approx [Nonempty E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {c : E → ℝ} {b : ℝ} (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKnapsackPolicy f p c b π_opt) :
    (1 / 10 : ℝ) * π_opt.expectedUtility f p ≤
      (knapsackSADPolicy f p c b (1 / 2) (1 / 5) (2 / 5)).expectedUtility f p := by
  have hparam := knapsack_sad_parametric_approx hf_nonneg hf_sub hc_pos hc_le
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hopt
  have hden : (6 + 1 / (1 / 2 : ℝ) + 1 / (1 - (1 / 2 : ℝ))) = 10 := by norm_num
  have hw1 : (2 : ℝ) / 10 = 1 / 5 := by norm_num
  have hw2 : (2 + 1 / (1 / 2 : ℝ)) / 10 = 2 / 5 := by norm_num
  simpa only [hden, hw1, hw2] using hparam

/-- At `δ₀ = 1 / 2`, the candidate policies `knapsackCandidate2` and `knapsackCandidate3` are
identical randomized adaptive policies. -/
theorem knapsackCandidate2_half_eq_candidate3
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) :
    knapsackCandidate2 f p c b (1 / 2) = knapsackCandidate3 f p c b (1 / 2) := by
  rw [knapsackCandidate2_def, knapsackCandidate3_def, knapsackGreedySampled_def,
    knapsackGreedySampled_def, hereditaryGreedySampled_def, hereditaryGreedySampled_def]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf]

/-- At `(δ₀, δ₁, δ₂) = (1 / 2, 1 / 5, 2 / 5)`, `knapsackSADPolicy` equals the binary mixture of
`knapsackCandidate1` (probability `1 / 5`) and `knapsackCandidate2` (probability `4 / 5`). -/
theorem knapsackSADPolicy_half_eq_mix_two [Nonempty E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) :
    knapsackSADPolicy f p c b (1 / 2) (1 / 5) (2 / 5) =
      AdaptivePolicy.mix (1 / 5) (knapsackCandidate1 f p) (knapsackCandidate2 f p c b (1 / 2)) := by
  rw [knapsackSADPolicy_def]
  exact AdaptivePolicy.mix3_eq_mix_of_eq (by norm_num) (by norm_num) (by norm_num)
    (knapsackCandidate1 f p) (knapsackCandidate2_half_eq_candidate3 f p c b)

end MainTheorem

end Papers.arxiv_2104_04853

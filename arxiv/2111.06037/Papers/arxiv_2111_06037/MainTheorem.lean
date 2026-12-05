module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Constrained Stochastic
   Submodular Maximization with State-Dependent Costs", arXiv:2111.06037 (v1),
   https://arxiv.org/abs/2111.06037. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06037.FukunagaExpectation

/-!
# Adaptive Policy, Main Approximation Theorem, and Instantiations

This module completes the formalization of `arXiv:2111.06037v1` (Sections 4.2–4.4) under standard
Lean axioms:

1. **Inner and Outer Constrained Adaptive Policy $\pi^{io}$**:
   `sortedScheduleList`, `greedySchedulePolicyFrom`, `greedySchedulePolicy`, and
   `innerOuterAdaptivePolicy`, together with support feasibility
   `innerOuterAdaptivePolicy_feasible` under both the inner state-dependent cost constraint and
   the downward-closed outer constraint.
2. **Expected utility lower bound**: `innerOuterAdaptivePolicy_utility_ge_psiC`
   coupling $(R^{io}, \Phi)$ with $v \sim h$ to show
   $f_{\mathrm{avg}}(\pi^{io}) \ge \mathbb{E}_{v \sim h}[f(\psi^c(v))]$.
3. **Main Approximation Theorem (Theorem 1) and Section 4.4 instantiations**:
   `innerOuterAdaptivePolicy_approx_ratio` proving the approximation factor
   $(1 - \min\{2\beta, 1/2\})\gamma(1 - e^{-\min\{\beta, 1/4\}} - \varepsilon)$, along with
   `theorem1_matroid_crs` and `theorem1_knapsack_crs`.
4. **Non-vacuity witness and errata counterexamples**:
   `nonvacuity_uniform_matroid_witness` verifying all hypotheses of Theorem 1 jointly on a
   non-degenerate 2-item, 2-state, 1-uniform-matroid instance, and machine-checked counterexamples
   `erratum_lattice_submodular_requires_le` and `erratum_one_indexed_start_times_empty`.

## Main declarations

* `Papers.arxiv_2111_06037.sortedScheduleList`,
  `Papers.arxiv_2111_06037.greedySchedulePolicyFrom`,
  `Papers.arxiv_2111_06037.greedySchedulePolicy`,
  `Papers.arxiv_2111_06037.innerOuterAdaptivePolicy`.
* `Papers.arxiv_2111_06037.innerOuterAdaptivePolicy_feasible`,
  `Papers.arxiv_2111_06037.innerOuterAdaptivePolicy_utility_ge_psiC`,
  `Papers.arxiv_2111_06037.innerOuterAdaptivePolicy_approx_ratio` (Theorem 1).
* `Papers.arxiv_2111_06037.theorem1_matroid_crs`,
  `Papers.arxiv_2111_06037.theorem1_knapsack_crs`.
* `Papers.arxiv_2111_06037.nonvacuity_uniform_matroid_witness`,
  `Papers.arxiv_2111_06037.erratum_lattice_submodular_requires_le`,
  `Papers.arxiv_2111_06037.erratum_one_indexed_start_times_empty`.

## Source correspondence

From `ISR-template-v2.tex` (Sections 4.2–4.4):

* Algorithm 1: `sortedScheduleList`, `greedySchedulePolicyFrom`,
  `greedySchedulePolicy`, `innerOuterAdaptivePolicy`, `innerOuterAdaptivePolicy_feasible`.
* Lemma 6: `innerOuterAdaptivePolicy_utility_ge_psiC`.
* Theorem 1: `innerOuterAdaptivePolicy_approx_ratio`.
* Section 4.4 (matroid and multiple-knapsack CRSs): `theorem1_matroid_crs`,
  `theorem1_knapsack_crs`.

## Formalization Notes

1. Section 2: `erratum_lattice_submodular_requires_le` demonstrates on a
   2-item instance that omitting $u \le v$ in $f(u \vee s\mathbf{1}_i) - f(u) \ge
   f(v \vee s\mathbf{1}_i) - f(v)$ excludes monotone submodular functions such as
   $f(u) = \min\{u(0) + u(1), 1\}$.
2. Sections 3 and 4.2: `erratum_one_indexed_start_times_empty` demonstrates
   that 1-indexed start times $[C - c_i(B)] = \{1, \dots, C - c_i(B)\}$ become empty whenever
   $c_i(B) = C$, preventing selection of a feasible full-budget item at $t = 0$.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2111_06037

/-! ### Algorithm 1: Sorted Execution and Adaptive Policy $\pi^{io}$ -/

section AdaptiveExecution

variable {I : Type*} {B C : ℕ}

/-- Lexicographic order `(t i, i) ≤ (t j, j)` sorting items in nondecreasing order of start time
`t i`, breaking ties by the linear order on `I`. -/
def scheduleOrderRel [LinearOrder I] (t : I → Fin (C + 1)) (i j : I) : Prop :=
  (t i).val < (t j).val ∨ ((t i).val = (t j).val ∧ i ≤ j)

/-- Decidability of the lexicographic schedule order `scheduleOrderRel t`. -/
scoped instance instDecidableRelScheduleOrderRel [LinearOrder I] (t : I → Fin (C + 1)) :
    DecidableRel (scheduleOrderRel t) :=
  fun i j ↦ inferInstanceAs
    (Decidable ((t i).val < (t j).val ∨ ((t i).val = (t j).val ∧ i ≤ j)))

/-- Transitivity of the lexicographic schedule order `scheduleOrderRel t`. -/
scoped instance instIsTransScheduleOrderRel [LinearOrder I] (t : I → Fin (C + 1)) :
    IsTrans I (scheduleOrderRel t) where
  trans a b c h1 h2 := by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩

/-- Antisymmetry of the lexicographic schedule order `scheduleOrderRel t`. -/
scoped instance instStdAntisymmScheduleOrderRel [LinearOrder I] (t : I → Fin (C + 1)) :
    Std.Antisymm (scheduleOrderRel t) where
  antisymm a b h1 h2 := by
    rcases h1 with h1 | ⟨_, l1⟩ <;> rcases h2 with h2 | ⟨_, l2⟩
    · omega
    · omega
    · omega
    · exact le_antisymm l1 l2

/-- Totality of the lexicographic schedule order `scheduleOrderRel t`. -/
scoped instance instStdTotalScheduleOrderRel [LinearOrder I] (t : I → Fin (C + 1)) :
    Std.Total (scheduleOrderRel t) where
  total a b := by
    rcases lt_trichotomy (t a).val (t b).val with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)

/-- Sequence $\sigma^{io}$ of items in `S` sorted in nondecreasing order of start time `t i` with
tie-breaking by the linear order on `I`. -/
def sortedScheduleList [LinearOrder I] (S : Finset I) (t : I → Fin (C + 1)) : List I :=
  S.sort (scheduleOrderRel t)

/-- Unfolding formula for `sortedScheduleList`. -/
lemma sortedScheduleList_def [LinearOrder I] (S : Finset I) (t : I → Fin (C + 1)) :
    sortedScheduleList S t = S.sort (scheduleOrderRel t) := by
  unfold sortedScheduleList
  rfl

private lemma mem_sortedScheduleList [LinearOrder I] (S : Finset I) (t : I → Fin (C + 1))
    (i : I) : i ∈ sortedScheduleList S t ↔ i ∈ S := by
  rw [sortedScheduleList_def]
  exact Finset.mem_sort (scheduleOrderRel t)

private lemma sortedScheduleList_nodup [LinearOrder I] (S : Finset I) (t : I → Fin (C + 1)) :
    (sortedScheduleList S t).Nodup := by
  rw [sortedScheduleList_def]
  exact Finset.sort_nodup (r := scheduleOrderRel t) S

private lemma sortedScheduleList_pairwise [LinearOrder I] (S : Finset I) (t : I → Fin (C + 1)) :
    (sortedScheduleList S t).Pairwise (scheduleOrderRel t) := by
  rw [sortedScheduleList_def]
  exact Finset.pairwise_sort S (scheduleOrderRel t)

/-- Sequential adaptive execution scanning a list `rest` from already-selected set `sel` and
accumulated spent cost `spent`: selects the next unselected item `i` iff `spent ≤ (t i).val`. -/
def greedySchedulePolicyFrom [DecidableEq I] (c : I → Fin B → ℕ)
    (sel : Finset I) (spent : ℕ) :
    List I → (I → Fin (C + 1)) → AdaptivePolicyFrom I B sel
  | [], _ => .stop
  | i :: rest, t =>
    if hi : i ∉ sel then
      if spent ≤ (t i).val then
        .select i hi fun s ↦
          greedySchedulePolicyFrom c (insert i sel) (spent + c i s) rest t
      else
        greedySchedulePolicyFrom c sel spent rest t
    else
      greedySchedulePolicyFrom c sel spent rest t

/-- Deterministic adaptive policy executing the sorted schedule `sortedScheduleList S t` from
initial set `∅` and initial spent cost `0`. -/
def greedySchedulePolicy [DecidableEq I] [LinearOrder I]
    (c : I → Fin B → ℕ) (S : Finset I) (t : I → Fin (C + 1)) : AdaptivePolicy I B :=
  greedySchedulePolicyFrom c ∅ 0 (sortedScheduleList S t) t

/-- Unfolding formula for `greedySchedulePolicy`. -/
lemma greedySchedulePolicy_def [DecidableEq I] [LinearOrder I]
    (c : I → Fin B → ℕ) (S : Finset I) (t : I → Fin (C + 1)) :
    greedySchedulePolicy c S t =
      greedySchedulePolicyFrom c ∅ 0 (sortedScheduleList S t) t := by
  unfold greedySchedulePolicy
  rfl

private lemma greedySchedulePolicyFrom_subset [DecidableEq I] (c : I → Fin B → ℕ)
    (rest : List I) (sel : Finset I) (spent : ℕ)
    (t : I → Fin (C + 1)) (φ : I → Fin B) :
    (greedySchedulePolicyFrom c sel spent rest t).selectedSet φ ⊆ sel ∪ rest.toFinset := by
  induction rest generalizing sel spent with
  | nil =>
    rw [greedySchedulePolicyFrom, AdaptivePolicyFrom.selectedSet_stop]
    exact Finset.subset_union_left
  | cons i tail ih =>
    rw [greedySchedulePolicyFrom]
    by_cases hi : i ∉ sel
    · rw [dite_eq_left hi]
      by_cases hle : spent ≤ (t i).val
      · simp only [hle, ↓reduceIte, AdaptivePolicyFrom.selectedSet_select]
        refine (ih (insert i sel) (spent + c i (φ i))).trans ?_
        intro j hj
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hj ⊢
        rcases hj with (rfl | hsel) | htail
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hsel
        · exact Or.inr (Or.inr htail)
      · simp only [hle, ↓reduceIte]
        refine (ih sel spent).trans ?_
        intro j hj
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hj ⊢
        rcases hj with hsel | htail
        · exact Or.inl hsel
        · exact Or.inr (Or.inr htail)
    · simp only [hi, ↓reduceDIte]
      refine (ih sel spent).trans ?_
      intro j hj
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hj ⊢
      rcases hj with hsel | htail
      · exact Or.inl hsel
      · exact Or.inr (Or.inr htail)

/-- Every realization branch of `greedySchedulePolicy c S t` selects a subset of `S`. -/
lemma greedySchedulePolicy_selectedSet_subset [DecidableEq I] [LinearOrder I]
    (c : I → Fin B → ℕ) (S : Finset I) (t : I → Fin (C + 1)) (φ : I → Fin B) :
    (greedySchedulePolicy c S t).selectedSet φ ⊆ S := by
  rw [greedySchedulePolicy_def]
  have hsub := greedySchedulePolicyFrom_subset c (sortedScheduleList S t) ∅ 0 t φ
  intro i hi
  have hmem := hsub hi
  simp only [Finset.empty_union, List.mem_toFinset, mem_sortedScheduleList] at hmem
  exact hmem

private lemma greedySchedulePolicyFrom_cost_le [DecidableEq I] (c : I → Fin B → ℕ)
    (rest : List I) (sel : Finset I) (spent : ℕ)
    (t : I → Fin (C + 1)) (φ : I → Fin B)
    (hspent : spent = ∑ j ∈ sel, c j (φ j))
    (hsel_le : spent ≤ C)
    (hrest_le : ∀ i ∈ rest, (t i).val + c i (φ i) ≤ C) :
    ∑ j ∈ (greedySchedulePolicyFrom c sel spent rest t).selectedSet φ, c j (φ j) ≤ C := by
  induction rest generalizing sel spent with
  | nil =>
    rw [greedySchedulePolicyFrom, AdaptivePolicyFrom.selectedSet_stop, ← hspent]
    exact hsel_le
  | cons i tail ih =>
    rw [greedySchedulePolicyFrom]
    by_cases hi : i ∉ sel
    · rw [dite_eq_left hi]
      by_cases hle : spent ≤ (t i).val
      · simp only [hle, ↓reduceIte, AdaptivePolicyFrom.selectedSet_select]
        refine ih (insert i sel) (spent + c i (φ i)) ?_ ?_ ?_
        · rw [Finset.sum_insert hi, hspent, add_comm]
        · have hi_le := hrest_le i (List.mem_cons_self ..)
          omega
        · exact fun j hj ↦ hrest_le j (List.mem_cons_of_mem i hj)
      · simp only [hle, ↓reduceIte]
        exact ih sel spent hspent hsel_le fun j hj ↦ hrest_le j (List.mem_cons_of_mem i hj)
    · simp only [hi, ↓reduceDIte]
      exact ih sel spent hspent hsel_le fun j hj ↦ hrest_le j (List.mem_cons_of_mem i hj)

private lemma greedySchedulePolicyFrom_mem_of_bound [DecidableEq I] [LinearOrder I]
    (c : I → Fin B → ℕ)
    (rest : List I) (sel : Finset I) (spent : ℕ)
    (t : I → Fin (C + 1)) (φ : I → Fin B)
    (hpair : rest.Pairwise (scheduleOrderRel t))
    (hnodup : rest.Nodup)
    (hdisj : ∀ j ∈ rest, j ∉ sel)
    (hspent : spent = ∑ j ∈ sel, c j (φ j))
    {i : I} (hi_mem : i ∈ rest)
    (hbound : spent + (∑ j ∈ rest.toFinset.erase i,
      if (t j).val ≤ (t i).val then c j (φ j) else 0) ≤ (t i).val) :
    i ∈ (greedySchedulePolicyFrom c sel spent rest t).selectedSet φ := by
  induction rest generalizing sel spent with
  | nil =>
    cases hi_mem
  | cons k tail ih =>
    rw [List.pairwise_cons] at hpair
    rw [List.nodup_cons] at hnodup
    rcases hpair with ⟨hk_pair, htail_pair⟩
    rcases hnodup with ⟨hk_not_tail, htail_nodup⟩
    rw [greedySchedulePolicyFrom]
    have hk_not_sel : k ∉ sel := hdisj k (List.mem_cons_self ..)
    simp only [hk_not_sel, not_false_eq_true, ↓reduceDIte]
    by_cases hki : k = i
    · subst hki
      have hle : spent ≤ (t k).val := Nat.le_trans (Nat.le_add_right _ _) hbound
      simp only [hle, ↓reduceIte, AdaptivePolicyFrom.selectedSet_select]
      exact AdaptivePolicyFrom.subset_selectedSet _ φ (Finset.mem_insert_self k sel)
    · have hi_tail : i ∈ tail := (List.mem_cons.mp hi_mem).resolve_left (Ne.symm hki)
      have hki_ord : scheduleOrderRel t k i := hk_pair i hi_tail
      have htk_le : (t k).val ≤ (t i).val := by
        rcases hki_ord with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      have htoFinset : (k :: tail).toFinset.erase i = insert k (tail.toFinset.erase i) := by
        ext j
        simp only [Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro ⟨hji, rfl | hj⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hji, hj⟩
        · rintro (rfl | ⟨hji, hj⟩)
          · exact ⟨hki, Or.inl rfl⟩
          · exact ⟨hji, Or.inr hj⟩
      have hk_not_erase : k ∉ tail.toFinset.erase i := by
        simp [hk_not_tail]
      have hbound_tail : (spent + c k (φ k)) + (∑ j ∈ tail.toFinset.erase i,
          if (t j).val ≤ (t i).val then c j (φ j) else 0) ≤ (t i).val := by
        rw [htoFinset, Finset.sum_insert hk_not_erase] at hbound
        simp only [htk_le, ↓reduceIte] at hbound
        omega
      have hdisj_tail : ∀ j ∈ tail, j ∉ insert k sel := by
        intro j hj hmem
        rcases Finset.mem_insert.mp hmem with rfl | hjsel
        · exact hk_not_tail hj
        · exact hdisj j (List.mem_cons_of_mem k hj) hjsel
      by_cases hle : spent ≤ (t k).val
      · simp only [hle, ↓reduceIte, AdaptivePolicyFrom.selectedSet_select]
        exact ih (insert k sel) (spent + c k (φ k)) htail_pair htail_nodup hdisj_tail
          (by rw [Finset.sum_insert hk_not_sel, hspent, add_comm]) hi_tail hbound_tail
      · simp only [hle, ↓reduceIte]
        exact ih sel spent htail_pair htail_nodup
          (fun j hj ↦ hdisj j (List.mem_cons_of_mem k hj))
          hspent hi_tail (Nat.le_trans (by omega) hbound_tail)

/-- **Algorithm 1**: Inner and Outer Constrained Adaptive Policy $\pi^{io}$
sampling $R^{io} \sim \text{subsetBoolPMF}(\bar{y})$, applying the monotone
$(\beta, \gamma)$-balanced CRS $\chi$ to obtain $S = \chi(R^{io})$, sampling start times
$t \sim \text{startTimePMF}(y)$, and executing `greedySchedulePolicy c S t`. -/
noncomputable def innerOuterAdaptivePolicy [Fintype I] [DecidableEq I] [LinearOrder I]
    (χ : Finset I → PMF (Finset I)) (c : I → Fin B → ℕ)
    (y : I → Fin (C + 1) → ℝ) (hy0 : ∀ i t, 0 ≤ y i t)
    (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1) : PMF (AdaptivePolicy I B) :=
  (subsetBoolPMF (scheduleMarginal y) (scheduleMarginal_nonneg hy0) hy_marg1).bind fun w ↦
    (χ (boolVecToFinset w)).bind fun S ↦
      (ProbabilityTheory.prodPMF (startTimePMF y hy0)).map fun t ↦
        greedySchedulePolicy c S t

/-- Unfolding formula for `innerOuterAdaptivePolicy`. -/
lemma innerOuterAdaptivePolicy_def [Fintype I] [DecidableEq I] [LinearOrder I]
    (χ : Finset I → PMF (Finset I)) (c : I → Fin B → ℕ)
    (y : I → Fin (C + 1) → ℝ) (hy0 : ∀ i t, 0 ≤ y i t)
    (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1) :
    innerOuterAdaptivePolicy χ c y hy0 hy_marg1 =
      (subsetBoolPMF (scheduleMarginal y) (scheduleMarginal_nonneg hy0) hy_marg1).bind fun w ↦
        (χ (boolVecToFinset w)).bind fun S ↦
          (ProbabilityTheory.prodPMF (startTimePMF y hy0)).map fun t ↦
            greedySchedulePolicy c S t := by
  unfold innerOuterAdaptivePolicy
  rfl

/-- Every policy in the support of `innerOuterAdaptivePolicy` is feasible with respect to both the
inner state-dependent budget constraint and the downward-closed outer constraint. -/
theorem innerOuterAdaptivePolicy_feasible [Fintype I] [DecidableEq I] [LinearOrder I]
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) {β γ : ℝ}
    {y : I → Fin (C + 1) → ℝ}
    (hy : IsScaledP1Feasible outerFamily p c C (min β (1 / 4)) y)
    (hy0 : ∀ i t, 0 ≤ y i t) (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
    {χ : Finset I → PMF (Finset I)}
    (hχ : IsBalancedCRS outerFamily (scheduleMarginal y)
      (scheduleMarginal_nonneg hy0) hy_marg1 γ χ)
    {π : AdaptivePolicy I B}
    (hπ : π ∈ (innerOuterAdaptivePolicy χ c y hy0 hy_marg1).support) :
    IsFeasiblePolicy outerFamily c C π := by
  rw [innerOuterAdaptivePolicy_def] at hπ
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hπ
  rcases hπ with ⟨w, hw, S, hS, t, ht, rfl⟩
  rw [isBalancedCRS_iff] at hχ
  rcases hχ.2.1 (boolVecToFinset w) S hS with ⟨hSR, hS_outer⟩
  rw [isScaledP1Feasible_def] at hy
  have hy_hor : ∀ i t, C < t.val + maxItemCost c i → y i t = 0 := hy.2.1
  rw [isFeasiblePolicy_iff]
  refine ⟨fun φ ↦ ?_, fun φ ↦ hOuter (greedySchedulePolicy_selectedSet_subset c S t φ) hS_outer⟩
  rw [greedySchedulePolicy_def]
  refine greedySchedulePolicyFrom_cost_le c (sortedScheduleList S t) ∅ 0 t φ
    (by simp) (Nat.zero_le C) fun i hi ↦ ?_
  rw [mem_sortedScheduleList] at hi
  have hiw : w i = true := (mem_boolVecToFinset w i).mp (hSR hi)
  have hmarg_pos : 0 < scheduleMarginal y i := by
    rw [subsetBoolPMF_def, PMF.mem_support_iff, ProbabilityTheory.prodPMF_apply, ne_eq,
      Finset.prod_eq_zero_iff] at hw
    have hwi : bernoulliBoolPMF (scheduleMarginal y i) (scheduleMarginal_nonneg hy0 i)
        (hy_marg1 i) (w i) ≠ 0 := fun h0 ↦ hw ⟨i, Finset.mem_univ i, h0⟩
    rw [hiw, bernoulliBoolPMF_true, ne_eq, ENNReal.ofReal_eq_zero] at hwi
    exact lt_of_not_ge hwi
  rw [PMF.mem_support_iff, ProbabilityTheory.prodPMF_apply, ne_eq, Finset.prod_eq_zero_iff] at ht
  have hti : startTimePMF y hy0 i (t i) ≠ 0 := fun h0 ↦ ht ⟨i, Finset.mem_univ i, h0⟩
  rw [startTimePMF_def] at hti
  simp only [hmarg_pos, ↓reduceDIte, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero] at hti
  have hyit_ne : y i (t i) ≠ 0 := by
    intro h0
    apply hti
    simp [h0]
  have hhor_le : (t i).val + maxItemCost c i ≤ C := by
    by_contra hgt
    exact hyit_ne (hy_hor i (t i) (Nat.not_le.mp hgt))
  exact (Nat.add_le_add_left (cost_le_maxItemCost c i (φ i)) _).trans hhor_le

end AdaptiveExecution

/-! ### Coupling Analysis and Main Theorem (Theorem 1) -/

section CouplingAndMainTheorem

variable {I : Type*} {B C : ℕ}

private def coupleStateVec (w : I → Bool) (φ : I → Fin B) : I → Fin (B + 1) :=
  fun i ↦ if w i then (φ i).succ else 0

private lemma supportSet_coupleStateVec [Fintype I] (w : I → Bool) (φ : I → Fin B) :
    supportSet (coupleStateVec w φ) = boolVecToFinset w := by
  ext i
  simp only [mem_supportSet, coupleStateVec, mem_boolVecToFinset]
  cases w i <;> simp [Fin.succ_ne_zero]

private lemma mixedStatePMF_eq_sum_couple [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (z : I → ℝ) (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (v : I → Fin (B + 1)) :
    (mixedStatePMF p z hz0 hz1 v).toReal =
      ∑ w : I → Bool, ∑ φ : I → Fin B,
        if coupleStateVec w φ = v then
          (subsetBoolPMF z hz0 hz1 w).toReal * (ProbabilityTheory.prodPMF p φ).toReal
        else 0 := by
  let term : I → Bool → Fin B → ℝ := fun i b s ↦
    if (if b then s.succ else (0 : Fin (B + 1))) = v i then
      (bernoulliBoolPMF (z i) (hz0 i) (hz1 i) b).toReal * (p i s).toReal
    else 0
  have hprod_eq : ∀ (w : I → Bool) (φ : I → Fin B),
      (if coupleStateVec w φ = v then
        (subsetBoolPMF z hz0 hz1 w).toReal * (ProbabilityTheory.prodPMF p φ).toReal
      else 0) = ∏ i : I, term i (w i) (φ i) := by
    intro w φ
    by_cases hcv : coupleStateVec w φ = v
    · simp only [hcv, ↓reduceIte, subsetBoolPMF_def, ProbabilityTheory.toReal_prodPMF_apply,
        ← Finset.prod_mul_distrib, term]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : (if w i then (φ i).succ else (0 : Fin (B + 1))) = v i := congr_fun hcv i
      simp [hi]
    · simp only [hcv, ↓reduceIte]
      have hex : ∃ i : I, (if w i then (φ i).succ else (0 : Fin (B + 1))) ≠ v i := by
        by_contra h
        push Not at h
        exact hcv (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
      simp [term, hi₀]
  simp_rw [hprod_eq]
  have hswap : (∑ w : I → Bool, ∑ φ : I → Fin B, ∏ i : I, term i (w i) (φ i)) =
      ∑ u : I → Bool × Fin B, ∏ i : I, term i (u i).1 (u i).2 := by
    let e : (I → Bool × Fin B) ≃ (I → Bool) × (I → Fin B) :=
      Equiv.arrowProdEquivProdArrow (α := I) (β := fun _ ↦ Bool) (γ := fun _ ↦ Fin B)
    rw [← Fintype.sum_prod_type
      (f := fun q : (I → Bool) × (I → Fin B) ↦ ∏ i : I, term i (q.1 i) (q.2 i))]
    exact (Fintype.sum_equiv e (fun u ↦ ∏ i : I, term i (u i).1 (u i).2)
      (fun q ↦ ∏ i : I, term i (q.1 i) (q.2 i)) (fun _ ↦ rfl)).symm
  rw [hswap, ← Fintype.prod_sum (fun i (u : Bool × Fin B) ↦ term i u.1 u.2),
    toReal_mixedStatePMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases hvi : v i using Fin.cases with
  | zero =>
    have hf : (∑ s : Fin B, term i false s) =
        (bernoulliBoolPMF (z i) (hz0 i) (hz1 i) false).toReal := by
      simp only [term, Bool.false_eq_true, ↓reduceIte, hvi]
      rw [← Finset.mul_sum]
      have hpi : (∑ s : Fin B, (p i s).toReal) = 1 := (p i).isProbDist_toProbDist.sum_eq_one
      rw [hpi, mul_one]
    have ht : (∑ s : Fin B, term i true s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by simp [term, hvi, Fin.succ_ne_zero]
    rw [hf, ht, bernoulliBoolPMF_false, mixedCoordPMF_zero]
    ring
  | succ s₀ =>
    have hf : (∑ s : Fin B, term i false s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by simp [term, hvi, (Fin.succ_ne_zero s₀).symm]
    have ht : (∑ s : Fin B, term i true s) =
        (bernoulliBoolPMF (z i) (hz0 i) (hz1 i) true).toReal * (p i s₀).toReal := by
      rw [Finset.sum_eq_single s₀]
      · simp [term, hvi]
      · intro s _ hsne
        have hne : s.succ ≠ s₀.succ := fun h ↦ hsne (Fin.succ_inj.mp h)
        simp [term, hvi, hne]
      · simp
    rw [hf, ht, bernoulliBoolPMF_true, mixedCoordPMF_succ, ENNReal.toReal_mul]
    ring

private lemma psiC_couple_le_greedy [Fintype I] [DecidableEq I] [LinearOrder I]
    (c : I → Fin B → ℕ) (w : I → Bool) (φ : I → Fin B)
    (S : Finset I) (hSR : S ⊆ boolVecToFinset w)
    (t : I → Fin (C + 1)) (z : I → Fin (B + 1))
    (hz : z = fun i ↦ if maskVec (coupleStateVec w φ) S i = coupleStateVec w φ i ∧
        psiBDet c (coupleStateVec w φ) t i = coupleStateVec w φ i then
      coupleStateVec w φ i else 0) :
    z ≤ restrictRealization φ ((greedySchedulePolicy c S t).selectedSet φ) := by
  intro i
  rw [hz]
  dsimp only
  split_ifs with hboth
  · by_cases hvi0 : coupleStateVec w φ i = 0
    · rw [hvi0]
      exact Fin.zero_le _
    · have hi_mem_S : i ∈ S := by
        by_contra hni
        rw [maskVec_apply_of_notMem _ hni] at hboth
        exact hvi0 hboth.1.symm
      have hwi : w i = true := (mem_boolVecToFinset w i).mp (hSR hi_mem_S)
      have hvi_eq : coupleStateVec w φ i = (φ i).succ := by
        simp [coupleStateVec, hwi]
      have hsum_v : (∑ i' ∈ Finset.univ.erase i,
          if (t i').val ≤ (t i).val then
            extItemCost c i' (coupleStateVec w φ i')
          else 0) ≤ (t i).val := by
        have hb := hboth.2
        rw [psiBDet_def] at hb
        dsimp only at hb
        split_ifs at hb with hcond
        · exact hcond.2
        · exact absurd hb (Ne.symm hvi0)
      have hsum_S : (∑ i' ∈ (sortedScheduleList S t).toFinset.erase i,
          if (t i').val ≤ (t i).val then c i' (φ i') else 0) ≤ (t i).val := by
        have heq_on : (∑ i' ∈ (sortedScheduleList S t).toFinset.erase i,
            if (t i').val ≤ (t i).val then c i' (φ i') else 0) =
            ∑ i' ∈ (sortedScheduleList S t).toFinset.erase i,
              if (t i').val ≤ (t i).val then
                extItemCost c i' (coupleStateVec w φ i')
              else 0 := by
          refine Finset.sum_congr rfl fun i' hi' ↦ ?_
          have hi'S : i' ∈ S := (mem_sortedScheduleList S t i').mp
            (List.mem_toFinset.mp (Finset.mem_of_mem_erase hi'))
          have hi'w : w i' = true := (mem_boolVecToFinset w i').mp (hSR hi'S)
          simp [coupleStateVec, hi'w]
        rw [heq_on]
        have hsub : (sortedScheduleList S t).toFinset.erase i ⊆ Finset.univ.erase i :=
          Finset.erase_subset_erase i (Finset.subset_univ _)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _).trans hsum_v
      have hi_sel : i ∈ (greedySchedulePolicy c S t).selectedSet φ := by
        rw [greedySchedulePolicy_def]
        refine greedySchedulePolicyFrom_mem_of_bound c (sortedScheduleList S t) ∅ 0 t φ
          (sortedScheduleList_pairwise S t) (sortedScheduleList_nodup S t)
          (fun _ _ ↦ Finset.notMem_empty _) (by simp)
          ((mem_sortedScheduleList S t i).mpr hi_mem_S)
          (by simpa using hsum_S)
      rw [hvi_eq, restrictRealization_of_mem φ hi_sel]
  · exact Fin.zero_le _

private lemma randExpectedUtility_bind_finite [Fintype I] [DecidableEq I]
    {α : Type*} [Fintype α]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    (ν : PMF α) (κ : α → PMF (AdaptivePolicy I B))
    (K : Finset (AdaptivePolicy I B))
    (hK : ∀ a ∈ ν.support, ∀ π ∈ (κ a).support, π ∈ K) :
    randExpectedUtility p f (ν.bind κ) =
      ∑ a : α, (ν a).toReal * randExpectedUtility p f (κ a) := by
  have hsupp_bind : ∀ π ∉ K, (ν.bind κ) π = 0 := by
    intro π hπ
    by_contra hne
    have hmem : π ∈ (ν.bind κ).support := (PMF.mem_support_iff _ _).mpr hne
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨a, ha, hπa⟩
    exact hπ (hK a ha π hπa)
  have hsupp_each : ∀ a ∈ ν.support, ∀ π ∉ K, κ a π = 0 := by
    intro a ha π hπ
    by_contra hne
    exact hπ (hK a ha π ((PMF.mem_support_iff _ _).mpr hne))
  rw [randExpectedUtility_def, tsum_eq_sum (s := K) (fun π hπ ↦ by simp [hsupp_bind π hπ])]
  have hexp : ∀ a : α, (ν a).toReal * randExpectedUtility p f (κ a) =
      ∑ π ∈ K, (ν a).toReal * ((κ a π).toReal * expectedUtility p f π) := by
    intro a
    by_cases ha : a ∈ ν.support
    · rw [randExpectedUtility_def,
        tsum_eq_sum (s := K) (fun π hπ ↦ by simp [hsupp_each a ha π hπ]), Finset.mul_sum]
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (ν.apply_ne_top a) ((κ a).apply_ne_top π)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, mul_assoc]

private lemma randExpectedUtility_map_finite [Fintype I] [DecidableEq I]
    {α : Type*} [Fintype α]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    (ν : PMF α) (g : α → AdaptivePolicy I B) :
    randExpectedUtility p f (ν.map g) =
      ∑ a : α, (ν a).toReal * expectedUtility p f (g a) := by
  classical
  have h := randExpectedUtility_bind_finite p f ν (fun a ↦ PMF.pure (g a))
    ((Finset.univ : Finset α).image g) (fun a _ π hπ ↦ by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hπ
      subst hπ
      exact Finset.mem_image_of_mem g (Finset.mem_univ a))
  have hmap : ν.map g = ν.bind (fun a ↦ PMF.pure (g a)) := rfl
  rw [hmap]
  simpa only [randExpectedUtility_pure] using h

/-- **Lemma 6**: The expected utility of the adaptive policy $\pi^{io}$
(`innerOuterAdaptivePolicy`) is at least $\mathbb{E}_{v \sim h}[f(\psi^c(v))]$. -/
theorem innerOuterAdaptivePolicy_utility_ge_psiC [Fintype I] [DecidableEq I] [LinearOrder I]
    {outerFamily : Set (Finset I)} (p : I → PMF (Fin B))
    {f : (I → Fin (B + 1)) → ℝ} (hf_mono : Monotone f)
    (c : I → Fin B → ℕ) {γ : ℝ} {y : I → Fin (C + 1) → ℝ} (hy0 : ∀ i t, 0 ≤ y i t)
    (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
    {χ : Finset I → PMF (Finset I)}
    (hχ : IsBalancedCRS outerFamily (scheduleMarginal y)
      (scheduleMarginal_nonneg hy0) hy_marg1 γ χ) :
    mixedStateExpectation p (scheduleMarginal y)
        (scheduleMarginal_nonneg hy0) hy_marg1
        (fun v ↦ ∑ z : I → Fin (B + 1), (psiC χ c y hy0 v z).toReal * f z) ≤
      randExpectedUtility p f (innerOuterAdaptivePolicy χ c y hy0 hy_marg1) := by
  classical
  let K : Finset (AdaptivePolicy I B) :=
    (Finset.univ (α := Finset I × (I → Fin (C + 1)))).image
      (fun q ↦ greedySchedulePolicy c q.1 q.2)
  have hK_mem : ∀ S t, greedySchedulePolicy c S t ∈ K := fun S t ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ (S, t))
  let κ_w : (I → Bool) → PMF (AdaptivePolicy I B) := fun w ↦
    (χ (boolVecToFinset w)).bind fun S ↦
      (ProbabilityTheory.prodPMF (startTimePMF y hy0)).map fun t ↦
        greedySchedulePolicy c S t
  have hrhs_eq : randExpectedUtility p f (innerOuterAdaptivePolicy χ c y hy0 hy_marg1) =
      ∑ w : I → Bool, (subsetBoolPMF (scheduleMarginal y)
          (scheduleMarginal_nonneg hy0) hy_marg1 w).toReal *
        ∑ φ : I → Fin B, (ProbabilityTheory.prodPMF p φ).toReal *
          ∑ S : Finset I, (χ (boolVecToFinset w) S).toReal *
            ∑ t : I → Fin (C + 1), (ProbabilityTheory.prodPMF (startTimePMF y hy0) t).toReal *
              f (restrictRealization φ ((greedySchedulePolicy c S t).selectedSet φ)) := by
    rw [innerOuterAdaptivePolicy_def,
      randExpectedUtility_bind_finite p f
        (subsetBoolPMF (scheduleMarginal y) (scheduleMarginal_nonneg hy0) hy_marg1)
        κ_w K (fun w _ π hπ ↦ by
          simp only [κ_w, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hπ
          rcases hπ with ⟨S, _, t, _, rfl⟩
          exact hK_mem S t)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    refine congrArg ((subsetBoolPMF (scheduleMarginal y)
      (scheduleMarginal_nonneg hy0) hy_marg1 w).toReal * ·) ?_
    dsimp only [κ_w]
    rw [randExpectedUtility_bind_finite p f (χ (boolVecToFinset w)) _ K (fun S _ π hπ ↦ by
      rw [PMF.mem_support_map_iff] at hπ
      rcases hπ with ⟨t, _, rfl⟩
      exact hK_mem S t)]
    simp_rw [randExpectedUtility_map_finite, expectedUtility_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext t
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  have hlhs_eq : mixedStateExpectation p (scheduleMarginal y)
      (scheduleMarginal_nonneg hy0) hy_marg1
      (fun v ↦ ∑ z : I → Fin (B + 1), (psiC χ c y hy0 v z).toReal * f z) =
      ∑ w : I → Bool, (subsetBoolPMF (scheduleMarginal y)
          (scheduleMarginal_nonneg hy0) hy_marg1 w).toReal *
        ∑ φ : I → Fin B, (ProbabilityTheory.prodPMF p φ).toReal *
          ∑ z : I → Fin (B + 1),
            (psiC χ c y hy0 (coupleStateVec w φ) z).toReal * f z := by
    rw [mixedStateExpectation_def]
    simp_rw [mixedStatePMF_eq_sum_couple]
    have hpush : ∀ v : I → Fin (B + 1),
        (∑ w : I → Bool, ∑ φ : I → Fin B,
          if coupleStateVec w φ = v then
            (subsetBoolPMF (scheduleMarginal y)
              (scheduleMarginal_nonneg hy0) hy_marg1 w).toReal *
              (ProbabilityTheory.prodPMF p φ).toReal
          else 0) * (∑ z : I → Fin (B + 1), (psiC χ c y hy0 v z).toReal * f z) =
        ∑ w : I → Bool, ∑ φ : I → Fin B,
          if coupleStateVec w φ = v then
            (subsetBoolPMF (scheduleMarginal y)
              (scheduleMarginal_nonneg hy0) hy_marg1 w).toReal *
              (ProbabilityTheory.prodPMF p φ).toReal *
              (∑ z : I → Fin (B + 1), (psiC χ c y hy0 v z).toReal * f z)
          else 0 := by
      intro v
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hpush]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.sum_eq_single (coupleStateVec w φ)]
    · simp only [↓reduceIte, mul_assoc]
    · intro v _ hv
      simp [Ne.symm hv]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hlhs_eq, hrhs_eq]
  refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun φ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let v := coupleStateVec w φ
  let g : Finset I → (I → Fin (C + 1)) → I → Fin (B + 1) := fun S t i ↦
    if maskVec v S i = v i ∧ psiBDet c v t i = v i then v i else 0
  have hpsiC : ∀ z : I → Fin (B + 1), (psiC χ c y hy0 v z).toReal =
      ∑ S : Finset I, (χ (boolVecToFinset w) S).toReal *
        ∑ t : I → Fin (C + 1), (ProbabilityTheory.prodPMF (startTimePMF y hy0) t).toReal *
          if z = g S t then (1 : ℝ) else 0 := by
    intro z
    rw [psiC_def, combineCRS₂_def, psiA_def, psiB_def, supportSet_coupleStateVec,
      PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun z₁ _ ↦
        ENNReal.mul_ne_top ((χ (boolVecToFinset w)).map (maskVec v) |>.apply_ne_top z₁)
          (PMF.apply_ne_top _ _)]
    have hmapA : ∀ z₁ : I → Fin (B + 1),
        (((χ (boolVecToFinset w)).map (maskVec v)) z₁).toReal =
          ∑ S : Finset I, (χ (boolVecToFinset w) S).toReal *
            if z₁ = maskVec v S then (1 : ℝ) else 0 := by
      intro z₁
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun S _ ↦ by
        split_ifs
        · exact (χ _).apply_ne_top S
        · exact ENNReal.zero_ne_top]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> simp
    have hmapB : ∀ z₂ : I → Fin (B + 1),
        (((ProbabilityTheory.prodPMF (startTimePMF y hy0)).map (psiBDet c v)) z₂).toReal =
          ∑ t : I → Fin (C + 1), (ProbabilityTheory.prodPMF (startTimePMF y hy0) t).toReal *
            if z₂ = psiBDet c v t then (1 : ℝ) else 0 := by
      intro z₂
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun t _ ↦ by
        split_ifs
        · exact (ProbabilityTheory.prodPMF _).apply_ne_top t
        · exact ENNReal.zero_ne_top]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    have hinner : ∀ z₁ : I → Fin (B + 1),
        (((χ (boolVecToFinset w)).map (maskVec v)) z₁ *
          ((ProbabilityTheory.prodPMF (startTimePMF y hy0)).map (psiBDet c v)).bind
            (fun z₂ ↦ PMF.pure fun i ↦ if z₁ i = v i ∧ z₂ i = v i then v i else 0) z).toReal =
        (((χ (boolVecToFinset w)).map (maskVec v)) z₁).toReal *
          ∑ t : I → Fin (C + 1), (ProbabilityTheory.prodPMF (startTimePMF y hy0) t).toReal *
            if z = (fun i ↦ if z₁ i = v i ∧ psiBDet c v t i = v i then v i else 0) then
              (1 : ℝ)
            else 0 := by
      intro z₁
      rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun z₂ _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      congr 1
      simp_rw [ENNReal.toReal_mul, hmapB, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single (psiBDet c v t)]
      · simp only [↓reduceIte, mul_one, PMF.pure_apply]
        split_ifs <;> simp
      · intro z₂ _ hz₂
        simp [hz₂]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner, hmapA, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_eq_single (maskVec v S)]
    · simp only [↓reduceIte, mul_one, g]
    · intro z₁ _ hz₁
      simp [hz₁]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  change ∑ z, (psiC χ c y hy0 v z).toReal * f z ≤ _
  simp_rw [hpsiC, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hmul_st : ∀ x : I → Fin (B + 1),
      ((χ (boolVecToFinset w) S).toReal *
        ∑ t : I → Fin (C + 1), (ProbabilityTheory.prodPMF (startTimePMF y hy0) t).toReal *
          if x = g S t then (1 : ℝ) else 0) * f x =
      ∑ t : I → Fin (C + 1), (χ (boolVecToFinset w) S).toReal *
        ((ProbabilityTheory.prodPMF (startTimePMF y hy0) t).toReal *
          if x = g S t then (1 : ℝ) else 0) * f x := by
    intro x
    rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hmul_st]
  conv_lhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (N := ℝ) fun t _ ↦ ?_
  have hpull : ∀ z : I → Fin (B + 1),
      (χ (boolVecToFinset w) S).toReal *
        ((ProbabilityTheory.prodPMF (startTimePMF y hy0) t).toReal *
          if z = g S t then (1 : ℝ) else 0) * f z =
      (χ (boolVecToFinset w) S).toReal *
        (ProbabilityTheory.prodPMF (startTimePMF y hy0) t).toReal *
        if z = g S t then f (g S t) else 0 := by
    intro z
    split_ifs with hz
    · subst hz; ring
    · ring
  simp_rw [hpull, ← Finset.mul_sum]
  rw [Finset.sum_eq_single (g S t)]
  · simp only [↓reduceIte, ← mul_assoc]
    by_cases hS_supp : S ∈ (χ (boolVecToFinset w)).support
    · refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      rw [isBalancedCRS_iff] at hχ
      have hSR : S ⊆ boolVecToFinset w := (hχ.2.1 (boolVecToFinset w) S hS_supp).1
      exact hf_mono (psiC_couple_le_greedy c w φ S hSR t (g S t) rfl)
    · rw [PMF.mem_support_iff, not_not] at hS_supp
      rw [hS_supp, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul]
  · intro z _ hz
    simp only [hz, ↓reduceIte]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- **Main Theorem (Theorem 1)**: Assume `outerFamily` is nonempty and downward-closed and item
costs are monotone in the state (Assumption 1). For every $\beta \ge 0$ and $\varepsilon > 0$, there
exists a fractional schedule $y$ feasible for the scaled continuous relaxation
`IsScaledP1Feasible outerFamily p c C (min β (1 / 4)) y` such that for any monotone
$(\beta, \gamma)$-balanced CRS $\chi$ with respect to $\bar{y}$, the adaptive policy $\pi^{io}$
(`innerOuterAdaptivePolicy χ c y ...`) is feasible and achieves expected utility
$$f_{\mathrm{avg}}(\pi^{io}) \ge
  (1 - \min\{2\beta, 1/2\})\gamma(1 - e^{-\min\{\beta, 1/4\}} - \varepsilon)
  f_{\mathrm{avg}}(\pi^{\mathrm{opt}}).$$ -/
theorem innerOuterAdaptivePolicy_approx_ratio [Fintype I] [DecidableEq I] [LinearOrder I]
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (hOuterNE : outerFamily.Nonempty)
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ}
    (hf_nonneg : ∀ u, 0 ≤ f u) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (c : I → Fin B → ℕ) (hc : ∀ i, Monotone (c i))
    (C : ℕ) {β γ : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : I → Fin (C + 1) → ℝ,
      IsScaledP1Feasible outerFamily p c C (min β (1 / 4)) y ∧
      ∀ (hy0 : ∀ i t, 0 ≤ y i t) (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
        (χ : Finset I → PMF (Finset I)),
        IsMonotoneBalancedCRS outerFamily (scheduleMarginal y)
          (scheduleMarginal_nonneg hy0) hy_marg1 γ χ →
        (∀ π ∈ (innerOuterAdaptivePolicy χ c y hy0 hy_marg1).support,
          IsFeasiblePolicy outerFamily c C π) ∧
        (1 - min (2 * β) (1 / 2)) * γ * (1 - Real.exp (-min β (1 / 4)) - ε) *
            optPolicyValue p f outerFamily c C ≤
          randExpectedUtility p f (innerOuterAdaptivePolicy χ c y hy0 hy_marg1) := by
  obtain ⟨y, hy_feas, hy_approx⟩ := continuousGreedy_min_beta_quarter
    hOuter hOuterNE p hf_nonneg hf_mono hf_sub c C hβ hε
  refine ⟨y, hy_feas, fun hy0 hy_marg1 χ hχ ↦ ?_⟩
  have hχ_bal : IsBalancedCRS outerFamily (scheduleMarginal y)
      (scheduleMarginal_nonneg hy0) hy_marg1 γ χ := (isMonotoneBalancedCRS_iff.mp hχ).1
  refine ⟨fun π hπ ↦
    innerOuterAdaptivePolicy_feasible hOuter p c hy_feas hy0 hy_marg1 hχ_bal hπ, ?_⟩
  have h1 := psiC_expectation_ge hOuter p hf_nonneg hf_mono hf_sub c hc hβ
    hy_feas hy0 hy_marg1 hχ
  have h2 := innerOuterAdaptivePolicy_utility_ge_psiC p hf_mono c hy0 hy_marg1 hχ_bal
  have hγ0 : 0 ≤ γ := (isBalancedCRS_iff.mp hχ_bal).1.1
  have hcoef_nn : 0 ≤ (1 - min (2 * β) (1 / 2)) * γ :=
    mul_nonneg (by linarith [min_le_right (2 * β) (1 / 2)]) hγ0
  calc (1 - min (2 * β) (1 / 2)) * γ * (1 - Real.exp (-min β (1 / 4)) - ε) *
          optPolicyValue p f outerFamily c C
      = ((1 - min (2 * β) (1 / 2)) * γ) *
          ((1 - Real.exp (-min β (1 / 4)) - ε) * optPolicyValue p f outerFamily c C) := by ring
    _ ≤ ((1 - min (2 * β) (1 / 2)) * γ) *
          multilinearExtension (subsetExpectedUtility p f) (scheduleMarginal y) :=
        mul_le_mul_of_nonneg_left hy_approx hcoef_nn
    _ ≤ mixedStateExpectation p (scheduleMarginal y)
          (scheduleMarginal_nonneg hy0) hy_marg1
          (fun v ↦ ∑ z : I → Fin (B + 1), (psiC χ c y hy0 v z).toReal * f z) := h1
    _ ≤ randExpectedUtility p f (innerOuterAdaptivePolicy χ c y hy0 hy_marg1) := h2

end CouplingAndMainTheorem

/-! ### Section 4.4 Instantiations: Matroid and Multiple-Knapsack CRSs -/

section ConcreteInstantiations

variable {I : Type*} {B C : ℕ}

/-- **Section 4.4 (Matroid outer constraint)**: Given a monotone $(b, (1 - e^{-b})/b)$-balanced CRS
for a matroid constraint $\mathcal{I}^{out}$ with $b \in (0, 1]$, Algorithm 1 achieves
approximation factor
$(1 - \min\{2b, 1/2\})\frac{1 - e^{-b}}{b}(1 - e^{-\min\{b, 1/4\}} - \varepsilon)$. -/
theorem theorem1_matroid_crs [Fintype I] [DecidableEq I] [LinearOrder I]
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (hOuterNE : outerFamily.Nonempty)
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ}
    (hf_nonneg : ∀ u, 0 ≤ f u) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (c : I → Fin B → ℕ) (hc : ∀ i, Monotone (c i))
    (C : ℕ) {b : ℝ} (hb0 : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : I → Fin (C + 1) → ℝ,
      IsScaledP1Feasible outerFamily p c C (min b (1 / 4)) y ∧
      ∀ (hy0 : ∀ i t, 0 ≤ y i t) (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
        (χ : Finset I → PMF (Finset I)),
        IsMonotoneBalancedCRS outerFamily (scheduleMarginal y)
          (scheduleMarginal_nonneg hy0) hy_marg1 ((1 - Real.exp (-b)) / b) χ →
        (∀ π ∈ (innerOuterAdaptivePolicy χ c y hy0 hy_marg1).support,
          IsFeasiblePolicy outerFamily c C π) ∧
        (1 - min (2 * b) (1 / 2)) * ((1 - Real.exp (-b)) / b) *
            (1 - Real.exp (-min b (1 / 4)) - ε) *
            optPolicyValue p f outerFamily c C ≤
          randExpectedUtility p f (innerOuterAdaptivePolicy χ c y hy0 hy_marg1) :=
  innerOuterAdaptivePolicy_approx_ratio hOuter hOuterNE p hf_nonneg hf_mono hf_sub c hc C
    hb0.le hε

/-- **Section 4.4 (Multiple knapsack outer constraints)**: Given a monotone
$(1 - \varepsilon', 1 - \varepsilon')$-balanced CRS for the intersection of a fixed number of
knapsack constraints with $0 \le \varepsilon' \le 1$, Algorithm 1 achieves approximation factor
$(1 - \min\{2(1 - \varepsilon'), 1/2\})(1 - \varepsilon')
(1 - e^{-\min\{1 - \varepsilon', 1/4\}} - \varepsilon)$. -/
theorem theorem1_knapsack_crs [Fintype I] [DecidableEq I] [LinearOrder I]
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (hOuterNE : outerFamily.Nonempty)
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ}
    (hf_nonneg : ∀ u, 0 ≤ f u) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (c : I → Fin B → ℕ) (hc : ∀ i, Monotone (c i))
    (C : ℕ) {ε' : ℝ} (hε'1 : ε' ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : I → Fin (C + 1) → ℝ,
      IsScaledP1Feasible outerFamily p c C (min (1 - ε') (1 / 4)) y ∧
      ∀ (hy0 : ∀ i t, 0 ≤ y i t) (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
        (χ : Finset I → PMF (Finset I)),
        IsMonotoneBalancedCRS outerFamily (scheduleMarginal y)
          (scheduleMarginal_nonneg hy0) hy_marg1 (1 - ε') χ →
        (∀ π ∈ (innerOuterAdaptivePolicy χ c y hy0 hy_marg1).support,
          IsFeasiblePolicy outerFamily c C π) ∧
        (1 - min (2 * (1 - ε')) (1 / 2)) * (1 - ε') *
            (1 - Real.exp (-min (1 - ε') (1 / 4)) - ε) *
            optPolicyValue p f outerFamily c C ≤
          randExpectedUtility p f (innerOuterAdaptivePolicy χ c y hy0 hy_marg1) :=
  innerOuterAdaptivePolicy_approx_ratio hOuter hOuterNE p hf_nonneg hf_mono hf_sub c hc C
    (sub_nonneg.mpr hε'1) hε

end ConcreteInstantiations

/-! ### Non-Vacuity Witness and Errata Counterexamples -/

section NonVacuityAndErrata

/-- Deterministic priority CRS on a 2-element ground set selecting the minimum element when
nonempty. -/
noncomputable def twoItemMinCRS (R : Finset (Fin 2)) : PMF (Finset (Fin 2)) :=
  if h : R.Nonempty then PMF.pure {R.min' h} else PMF.pure ∅

private lemma twoItemMinCRS_isMonotoneBalancedCRS {z : Fin 2 → ℝ}
    (hz0 : ∀ i, 0 ≤ z i) (hz_quarter : ∀ i, z i ≤ 1 / 4) (hz1 : ∀ i, z i ≤ 1) :
    IsMonotoneBalancedCRS {S : Finset (Fin 2) | S.card ≤ 1} z hz0 hz1 (3 / 4) twoItemMinCRS := by
  rw [isMonotoneBalancedCRS_iff, isBalancedCRS_iff]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_⟩
  · intro R S hS
    dsimp only [twoItemMinCRS] at hS
    split_ifs at hS with hR
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hS
      subst hS
      refine ⟨Finset.singleton_subset_iff.mpr (Finset.min'_mem R hR), ?_⟩
      change ({R.min' hR} : Finset (Fin 2)).card ≤ 1
      simp only [Finset.card_singleton, le_rfl]
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hS
      subst hS
      refine ⟨Finset.empty_subset R, ?_⟩
      change (∅ : Finset (Fin 2)).card ≤ 1
      exact Nat.zero_le 1
  · intro i
    rw [crsCondMemProb_def]
    fin_cases i
    · change (3 / 4 : ℝ) ≤ ∑ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 0,
          ProbabilityTheory.otherTypeDist
            (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) 0 wo *
            crsMemProb twoItemMinCRS (boolVecToFinset
              (ProbabilityTheory.extendProfile 0 true wo)) 0
      have h1 : ∀ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 0,
          crsMemProb twoItemMinCRS (boolVecToFinset
            (ProbabilityTheory.extendProfile 0 true wo)) 0 = 1 := by
        intro wo
        let R := boolVecToFinset (ProbabilityTheory.extendProfile (0 : Fin 2) true wo)
        have h0R : (0 : Fin 2) ∈ R := by simp [R]
        have hRne : R.Nonempty := ⟨0, h0R⟩
        have hmin0 : R.min' hRne = 0 :=
          le_antisymm (Finset.min'_le R 0 h0R) (Fin.zero_le _)
        rw [crsMemProb_def]
        dsimp only [twoItemMinCRS]
        split_ifs with h'
        · rw [Finset.sum_eq_single {R.min' h'}]
          · have hmin0' : R.min' h' = 0 := hmin0
            rw [hmin0']
            simp
          · intro S _ hSne
            have hSne' : S ≠ {(boolVecToFinset
                (ProbabilityTheory.extendProfile (0 : Fin 2) true wo)).min' h'} := hSne
            simp [PMF.pure_apply, hSne']
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        · exact absurd hRne h'
      simp_rw [h1, mul_one]
      have hsum1 : (∑ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 0,
          ProbabilityTheory.otherTypeDist
            (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) 0 wo) = 1 := by
        simpa [PMF.toProbDist_apply] using
          ProbabilityTheory.sum_otherTypeDist
            (fun j ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j)).isProbDist_toProbDist) 0
      rw [hsum1]
      norm_num
    · change (3 / 4 : ℝ) ≤ ∑ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 1,
          ProbabilityTheory.otherTypeDist
            (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) 1 wo *
            crsMemProb twoItemMinCRS (boolVecToFinset
              (ProbabilityTheory.extendProfile 1 true wo)) 1
      let j0 : {j : Fin 2 // j ≠ 1} := ⟨0, by decide⟩
      have hother_sum1 : (∑ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 1,
          ProbabilityTheory.otherTypeDist
            (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) 1 wo) = 1 := by
        simpa [PMF.toProbDist_apply] using
          ProbabilityTheory.sum_otherTypeDist
            (fun j ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j)).isProbDist_toProbDist) 1
      have h1 : ∀ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 1,
          crsMemProb twoItemMinCRS (boolVecToFinset
            (ProbabilityTheory.extendProfile 1 true wo)) 1 = 1 ∨
            wo j0 = true := by
        intro wo
        by_cases hw0 : wo j0 = true
        · exact Or.inr hw0
        · left
          have hw0f : wo j0 = false := Bool.eq_false_iff.mpr hw0
          let R := boolVecToFinset (ProbabilityTheory.extendProfile (1 : Fin 2) true wo)
          have h1R : (1 : Fin 2) ∈ R := by simp [R]
          have h0_not_R : (0 : Fin 2) ∉ R := by
            rw [mem_boolVecToFinset]
            have hne : (0 : Fin 2) ≠ 1 := by decide
            have hext : ProbabilityTheory.extendProfile (1 : Fin 2) true wo (0 : Fin 2) =
                wo ⟨0, hne⟩ := ProbabilityTheory.extendProfile_ne hne true wo
            have hj0_eq : (⟨0, hne⟩ : {j : Fin 2 // j ≠ 1}) = j0 := rfl
            rw [hext, hj0_eq, hw0f]
            exact Bool.false_ne_true
          have hR_eq : R = {(1 : Fin 2)} := by
            ext x
            fin_cases x <;> simp [h0_not_R, h1R]
          have hRne : R.Nonempty := ⟨1, h1R⟩
          have hmin1 : R.min' hRne = 1 := by
            have hmem : R.min' hRne ∈ ({1} : Finset (Fin 2)) := hR_eq ▸ Finset.min'_mem R hRne
            exact Finset.mem_singleton.mp hmem
          rw [crsMemProb_def]
          dsimp only [twoItemMinCRS]
          split_ifs with h'
          · rw [Finset.sum_eq_single {R.min' h'}]
            · have hmin1' : R.min' h' = 1 := hmin1
              rw [hmin1']
              simp
            · intro S _ hSne
              have hSne' : S ≠ {(boolVecToFinset
                  (ProbabilityTheory.extendProfile (1 : Fin 2) true wo)).min' h'} := hSne
              simp [PMF.pure_apply, hSne']
            · intro hnot
              exact absurd (Finset.mem_univ _) hnot
          · exact absurd hRne h'
      have hbad : (∑ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 1,
          ProbabilityTheory.otherTypeDist
            (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) 1 wo *
            (if wo j0 = true then (1 : ℝ) else 0)) ≤ 1 / 4 := by
        let wo_t : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 1 := fun _ ↦ true
        rw [Finset.sum_eq_single wo_t]
        · simp only [wo_t, ↓reduceIte, mul_one, ProbabilityTheory.otherTypeDist_apply]
          have huniv : (Finset.univ : Finset {j : Fin 2 // j ≠ 1}) = {j0} := by
            ext ⟨x, hx⟩
            fin_cases x
            · simp [j0]
            · exact absurd rfl hx
          rw [huniv, Finset.prod_singleton, bernoulliBoolPMF_true,
            ENNReal.toReal_ofReal (hz0 0)]
          exact hz_quarter 0
        · intro wo _ hne
          have hwf : wo j0 = false := by
            by_contra hwt
            apply hne
            funext ⟨x, hx⟩
            fin_cases x
            · exact Bool.eq_true_of_not_eq_false hwt
            · exact absurd rfl hx
          simp [hwf]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      have hge1 : (1 : ℝ) ≤ ∑ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 1,
          ProbabilityTheory.otherTypeDist
            (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) 1 wo *
            (crsMemProb twoItemMinCRS (boolVecToFinset
              (ProbabilityTheory.extendProfile 1 true wo)) 1 +
              if wo j0 = true then (1 : ℝ) else 0) := by
        conv_lhs => rw [← hother_sum1]
        refine Finset.sum_le_sum fun wo _ ↦ ?_
        have hnn := ProbabilityTheory.otherTypeDist_nonneg
          (F := fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal)
          (fun j _ ↦ ENNReal.toReal_nonneg) 1 wo
        rcases h1 wo with hc | hw0
        · have hpos : (1 : ℝ) ≤ crsMemProb twoItemMinCRS
              (boolVecToFinset (ProbabilityTheory.extendProfile 1 true wo)) 1 +
              if wo j0 = true then (1 : ℝ) else 0 := by
            split_ifs <;> linarith
          nlinarith
        · have hpos : (1 : ℝ) ≤ crsMemProb twoItemMinCRS
              (boolVecToFinset (ProbabilityTheory.extendProfile 1 true wo)) 1 +
              if wo j0 = true then (1 : ℝ) else 0 := by
            simp only [hw0, ↓reduceIte]
            linarith [crsMemProb_nonneg twoItemMinCRS (boolVecToFinset
              (ProbabilityTheory.extendProfile 1 true wo)) 1]
          nlinarith
      have hsplit : (∑ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 1,
          ProbabilityTheory.otherTypeDist
            (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) 1 wo *
            (crsMemProb twoItemMinCRS (boolVecToFinset
              (ProbabilityTheory.extendProfile 1 true wo)) 1 +
              if wo j0 = true then (1 : ℝ) else 0)) =
          (∑ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 1,
            ProbabilityTheory.otherTypeDist
              (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) 1 wo *
              crsMemProb twoItemMinCRS (boolVecToFinset
                (ProbabilityTheory.extendProfile 1 true wo)) 1) +
          (∑ wo : ProbabilityTheory.OtherTypes (fun _ : Fin 2 ↦ Bool) 1,
            ProbabilityTheory.otherTypeDist
              (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) 1 wo *
              (if wo j0 = true then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun wo _ ↦ by ring
      linarith
  · intro R R' hRR' i hiR
    have hRne : R.Nonempty := ⟨i, hiR⟩
    have hR'ne : R'.Nonempty := ⟨i, hRR' hiR⟩
    rw [crsMemProb_def, crsMemProb_def]
    dsimp only [twoItemMinCRS]
    simp only [hRne, hR'ne, ↓reduceDIte]
    rw [Finset.sum_eq_single {R'.min' hR'ne}, Finset.sum_eq_single {R.min' hRne}]
    · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, Finset.mem_singleton]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        have hmin_eq : R'.min' hR'ne = R.min' hRne :=
          le_antisymm (Finset.min'_le R' _ (hRR' (Finset.min'_mem R hRne)))
            (Finset.min'_le R _ (h1 ▸ hiR))
        exact h1.trans hmin_eq
      · norm_num
      · exact le_rfl
    · intro S _ hSne
      simp [PMF.pure_apply, hSne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
    · intro S _ hSne
      simp [PMF.pure_apply, hSne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

/-- Non-degenerate 2-item, 2-state, 1-uniform-matroid witness verifying jointly all hypotheses of
Theorem 1 (`innerOuterAdaptivePolicy_approx_ratio`) with a concrete monotone `(1/4, 3/4)`-balanced
CRS. -/
theorem nonvacuity_uniform_matroid_witness :
    let outerFamily : Set (Finset (Fin 2)) := {S | S.card ≤ 1}
    let p : Fin 2 → PMF (Fin 2) := fun _ ↦
      (bernoulliBoolPMF (1 / 2) (by norm_num) (by norm_num)).map (fun b ↦ if b then 1 else 0)
    let f : (Fin 2 → Fin 3) → ℝ := fun u ↦ (max (u 0).val (u 1).val : ℝ)
    let c : Fin 2 → Fin 2 → ℕ := fun i s ↦ (i.val + 1) * (s.val + 1)
    ∃ y : Fin 2 → Fin 4 → ℝ,
      IsScaledP1Feasible outerFamily p c 3 (min (1 / 4 : ℝ) (1 / 4)) y ∧
      ∀ (hy0 : ∀ i t, 0 ≤ y i t) (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1),
        IsMonotoneBalancedCRS outerFamily (scheduleMarginal y)
          (scheduleMarginal_nonneg hy0) hy_marg1 (3 / 4) twoItemMinCRS ∧
        (∀ π ∈ (innerOuterAdaptivePolicy twoItemMinCRS c y hy0 hy_marg1).support,
          IsFeasiblePolicy outerFamily c 3 π) ∧
        (1 - min (2 * (1 / 4 : ℝ)) (1 / 2)) * (3 / 4) *
            (1 - Real.exp (-min (1 / 4 : ℝ) (1 / 4)) - (1 / 16)) *
            optPolicyValue p f outerFamily c 3 ≤
          randExpectedUtility p f (innerOuterAdaptivePolicy twoItemMinCRS c y hy0 hy_marg1) := by
  intro outerFamily p f c
  have hOuter : IsLowerSet outerFamily := fun S T hST hT ↦
    (Finset.card_le_card hST).trans hT
  have hOuterNE : outerFamily.Nonempty :=
    ⟨∅, by change (∅ : Finset (Fin 2)).card ≤ 1; exact Nat.zero_le 1⟩
  have hf_nonneg : ∀ u : Fin 2 → Fin 3, 0 ≤ f u := fun u ↦ by
    dsimp only [f]
    exact le_max_of_le_left (Nat.cast_nonneg _)
  have hf_mono : Monotone f := by
    intro u v huv
    dsimp only [f]
    exact_mod_cast max_le_max (Fin.le_def.mp (huv 0)) (Fin.le_def.mp (huv 1))
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro u v
    dsimp only [f, Pi.sup_apply, Pi.inf_apply]
    have h0_sup : ((u 0 ⊔ v 0).val : ℝ) = max ((u 0).val : ℝ) ((v 0).val : ℝ) := by
      rcases le_total (u 0) (v 0) with h | h
      · simp [sup_eq_right.mpr h, Fin.le_def.mp h]
      · simp [sup_eq_left.mpr h, Fin.le_def.mp h]
    have h1_sup : ((u 1 ⊔ v 1).val : ℝ) = max ((u 1).val : ℝ) ((v 1).val : ℝ) := by
      rcases le_total (u 1) (v 1) with h | h
      · simp [sup_eq_right.mpr h, Fin.le_def.mp h]
      · simp [sup_eq_left.mpr h, Fin.le_def.mp h]
    have h0_inf : ((u 0 ⊓ v 0).val : ℝ) = min ((u 0).val : ℝ) ((v 0).val : ℝ) := by
      rcases le_total (u 0) (v 0) with h | h
      · simp [inf_eq_left.mpr h, Fin.le_def.mp h]
      · simp [inf_eq_right.mpr h, Fin.le_def.mp h]
    have h1_inf : ((u 1 ⊓ v 1).val : ℝ) = min ((u 1).val : ℝ) ((v 1).val : ℝ) := by
      rcases le_total (u 1) (v 1) with h | h
      · simp [inf_eq_left.mpr h, Fin.le_def.mp h]
      · simp [inf_eq_right.mpr h, Fin.le_def.mp h]
    rw [h0_sup, h1_sup, h0_inf, h1_inf]
    have hmax : max (max ((u 0).val : ℝ) ((v 0).val : ℝ))
        (max ((u 1).val : ℝ) ((v 1).val : ℝ)) ≤
        max (max ((u 0).val : ℝ) ((u 1).val : ℝ))
          (max ((v 0).val : ℝ) ((v 1).val : ℝ)) := by
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hmin : max (min ((u 0).val : ℝ) ((v 0).val : ℝ))
        (min ((u 1).val : ℝ) ((v 1).val : ℝ)) ≤
        min (max ((u 0).val : ℝ) ((u 1).val : ℝ))
          (max ((v 0).val : ℝ) ((v 1).val : ℝ)) := by
      refine max_le (le_min ?_ ?_) (le_min ?_ ?_)
      · exact (min_le_left _ _).trans (le_max_left _ _)
      · exact (min_le_right _ _).trans (le_max_left _ _)
      · exact (min_le_left _ _).trans (le_max_right _ _)
      · exact (min_le_right _ _).trans (le_max_right _ _)
    rcases le_total (max ((u 0).val : ℝ) ((u 1).val : ℝ))
        (max ((v 0).val : ℝ) ((v 1).val : ℝ)) with h | h
    · rw [max_eq_right h] at hmax
      rw [min_eq_left h] at hmin
      linarith
    · rw [max_eq_left h] at hmax
      rw [min_eq_right h] at hmin
      linarith
  have hc : ∀ i, Monotone (c i) := by
    intro i s₁ s₂ hs
    dsimp only [c]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Fin.le_def.mp hs) 1)
  obtain ⟨y, hy_feas, hy_main⟩ := innerOuterAdaptivePolicy_approx_ratio
    hOuter hOuterNE p hf_nonneg hf_mono hf_sub c hc 3 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 16)
  refine ⟨y, hy_feas, fun hy0 hy_marg1 ↦ ?_⟩
  have hy_marg_le_quarter : ∀ i : Fin 2, scheduleMarginal y i ≤ 1 / 4 := by
    rw [isScaledP1Feasible_def] at hy_feas
    obtain ⟨w, hw_poly, hw_eq⟩ := mem_scaledOuterPolytope_iff.mp hy_feas.2.2.2.1
    intro i
    have hi_eq : scheduleMarginal y i = min (1 / 4 : ℝ) (1 / 4) * w i := (congr_fun hw_eq i).symm
    have hw_le1 : w i ≤ 1 := by
      rw [outerPolytope_def] at hw_poly
      have hconv : Convex ℝ {x : Fin 2 → ℝ | x i ≤ 1} := by
        intro x hx y hy a b ha hb hab
        change a * x i + b * y i ≤ 1
        have hx' : x i ≤ 1 := hx
        have hy' : y i ≤ 1 := hy
        nlinarith
      have hsub : convexHull ℝ (setIndicatorVec '' outerFamily) ⊆ {x : Fin 2 → ℝ | x i ≤ 1} :=
        convexHull_min (by
          rintro x ⟨S, _, rfl⟩
          rw [Set.mem_ofPred_eq, setIndicatorVec_apply]
          split_ifs <;> norm_num) hconv
      exact hsub hw_poly
    have hmin : min (1 / 4 : ℝ) (1 / 4) = 1 / 4 := min_self _
    rw [hi_eq, hmin]
    linarith
  have hχ := twoItemMinCRS_isMonotoneBalancedCRS (scheduleMarginal_nonneg hy0)
    hy_marg_le_quarter hy_marg1
  obtain ⟨hfeas, hratio⟩ := hy_main hy0 hy_marg1 twoItemMinCRS hχ
  exact ⟨hχ, hfeas, hratio⟩

/-- **Erratum 1 counterexample (Section 2)**: Requiring $f(u \vee s\mathbf{1}_i) - f(u) \ge
f(v \vee s\mathbf{1}_i) - f(v)$ for arbitrary $u, v \in [0; B]^I$ without $u \le v$ fails on the
monotone lattice-submodular function $f(u) = \min\{u(0) + u(1), 1\}$ on $[0; 1]^{\{0, 1\}}$. -/
theorem erratum_lattice_submodular_requires_le :
    let f : (Fin 2 → Fin 2) → ℝ := fun u ↦ (min ((u 0).val + (u 1).val) 1 : ℝ)
    Monotone f ∧ TauCeti.IsSubmodular f ∧
      ¬ (∀ (u v : Fin 2 → Fin 2) (i : Fin 2) (s : Fin 2),
        f (v ⊔ unitExtVec i s) - f v ≤ f (u ⊔ unitExtVec i s) - f u) := by
  intro f
  refine ⟨?_, ?_, fun hall ↦ ?_⟩
  · intro u v huv
    dsimp only [f]
    have h0 : (u 0).val ≤ (v 0).val := Fin.le_def.mp (huv 0)
    have h1 : (u 1).val ≤ (v 1).val := Fin.le_def.mp (huv 1)
    have hmin : min ((u 0).val + (u 1).val) 1 ≤ min ((v 0).val + (v 1).val) 1 := by omega
    exact_mod_cast hmin
  · rw [TauCeti.isSubmodular_def]
    intro u v
    dsimp only [f]
    have hsup0 : (u 0 ⊔ v 0).val = max (u 0).val (v 0).val := by
      rcases le_total (u 0) (v 0) with h | h
      · simp [sup_eq_right.mpr h, Fin.le_def.mp h]
      · simp [sup_eq_left.mpr h, Fin.le_def.mp h]
    have hsup1 : (u 1 ⊔ v 1).val = max (u 1).val (v 1).val := by
      rcases le_total (u 1) (v 1) with h | h
      · simp [sup_eq_right.mpr h, Fin.le_def.mp h]
      · simp [sup_eq_left.mpr h, Fin.le_def.mp h]
    have hinf0 : (u 0 ⊓ v 0).val = min (u 0).val (v 0).val := by
      rcases le_total (u 0) (v 0) with h | h
      · simp [inf_eq_left.mpr h, Fin.le_def.mp h]
      · simp [inf_eq_right.mpr h, Fin.le_def.mp h]
    have hinf1 : (u 1 ⊓ v 1).val = min (u 1).val (v 1).val := by
      rcases le_total (u 1) (v 1) with h | h
      · simp [inf_eq_left.mpr h, Fin.le_def.mp h]
      · simp [inf_eq_right.mpr h, Fin.le_def.mp h]
    have hnat : min ((u 0 ⊔ v 0).val + (u 1 ⊔ v 1).val) 1 +
        min ((u 0 ⊓ v 0).val + (u 1 ⊓ v 1).val) 1 ≤
        min ((u 0).val + (u 1).val) 1 + min ((v 0).val + (v 1).val) 1 := by
      rw [hsup0, hsup1, hinf0, hinf1]
      omega
    exact_mod_cast hnat
  · have h := hall (unitExtVec 1 1) 0 0 1
    dsimp only [f] at h
    have h1 : (((unitExtVec 1 1 : Fin 2 → Fin 2) ⊔ unitExtVec 0 1) 0).val = 1 := by
      simp
    have h2 : (((unitExtVec 1 1 : Fin 2 → Fin 2) ⊔ unitExtVec 0 1) 1).val = 1 := by
      simp
    have h3 : ((unitExtVec 1 1 : Fin 2 → Fin 2) 0).val = 0 := by simp
    have h4 : ((unitExtVec 1 1 : Fin 2 → Fin 2) 1).val = 1 := by simp
    have h5 : (((0 : Fin 2 → Fin 2) ⊔ unitExtVec 0 1) 0).val = 1 := by simp
    have h6 : (((0 : Fin 2 → Fin 2) ⊔ unitExtVec 0 1) 1).val = 0 := by simp
    rw [h1, h2, h3, h4, h5, h6] at h
    norm_num at h

/-- **Erratum 2 counterexample (Sections 3 and 4.2)**: When an item has maximum cost $c_i(B) = C$,
the 1-indexed start-time interval $[C - c_i(B)] = \{t \in \mathbb{N} \mid 1 \le t \wedge
t \le C - c_i(B)\}$ is empty, whereas $t = 0$ is feasible ($0 + c_i(B) \le C$). -/
theorem erratum_one_indexed_start_times_empty :
    let C := 1
    let cost := 1
    {t : ℕ | 1 ≤ t ∧ t ≤ C - cost} = ∅ ∧ 0 + cost ≤ C := by
  refine ⟨?_, by decide⟩
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  omega

end NonVacuityAndErrata

end Papers.arxiv_2111_06037

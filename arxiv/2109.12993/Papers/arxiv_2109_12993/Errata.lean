module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uroš Čibej, Aaron Li, István Miklós, Sohaib
   Nasir, Varun Srikanth, "Constructing bounded degree graphs with prescribed degree and
   neighbor degree sequences", arXiv:2109.12993, https://arxiv.org/abs/2109.12993. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai
public import Papers.arxiv_2109_12993.Defs
public import Papers.arxiv_2109_12993.DegreeRealizations
public import Papers.arxiv_2109_12993.MaxSumDP
public import Papers.arxiv_2109_12993.TreeIntegerProgram

import PaperLib.Combinatorics.Caterpillar.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_12993.IntegerProgram

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2109.12993`)

Formalization of genuine-carrier compiling counterexamples for every compiled-source discrepancy
identified in Uroš Čibej, Aaron Li, István Miklós, Sohaib Nasir, and Varun Srikanth,
*Constructing bounded degree graphs with prescribed degree and neighbor degree sequences*
(`arXiv:2109.12993`, `main.tex`).

## Main declarations

1. **Gale–Ryser ascending-order typo (`main.tex:276, 282`)**:
   `erratum_galeRyser_ascending_counterexample`.
2. **Gale–Ryser truncation missing sum hypothesis (`main.tex:290, 299`)**:
   `erratum_galeRyser_truncation_counterexample`.
3. **Loopless multigraph condition index typo (`main.tex:325`,
   `eq:loopless-multigraph-condition`)**:
   `looplessTypoEnsemble`, `erratum_loopless_index_typo_counterexample`.
4. **Max-sum DP `l = 1` omission (`main.tex:592, 621`)**:
   `dpOmitOne`, `truncDPOmitOne`, `erratum_dp_omit_one_counterexample`.
5. **Un-decoupled 2-indexed `\tilde{t}_{l, k}` (`main.tex:621`)**:
   `tildeRecBad`, `erratum_tilde_dp_two_index_counterexample`.
6. **Erdős–Gallai `k(k + 1)` typo in Theorem 20 (`main.tex:649`)**:
   `erratum_erdosGallai_k_plus_one_counterexample`.
7. **Tree IP omissions & index/subset-guard typos (`main.tex:660-691`)**:
   - Missing `∑ h(λ) x_λ = 2n - 2`: `erratum_treeIP_missing_degree_sum_counterexample`.
   - Unguarded `-2` on inactive/empty color subsets: `erratum_treeIP_unguarded_empty_colorSet`,
     `erratum_treeIP_unguarded_inactive_colorSet`.
   - Ordered `(h(λ), j) ∈ I` vs unordered `s(h(λ), j) ∈ I`:
     `erratum_treeIP_ordered_pair_counterexample`.
8. **Reversed caterpillar inequality `∑_{j > 1} N(λ, j) ≤ 2` (`main.tex:696`)**:
   - False non-necessity on `P_3`: `erratum_caterpillar_reversed_ineq_p3`.
   - False sufficiency / non-exclusion on `S(K_{1,3})`:
     `erratum_caterpillar_reversed_ineq_subdivided_claw`.
-/

public section

namespace Papers.arxiv_2109_12993

open scoped Graph Sym2

/-! ### Private Stub-Star & Bucket Classification Helpers -/

section Helpers

private def s1 : StubStar := ⟨{1}, fun _ hx ↦ by simp at hx; omega⟩
private def s2 : StubStar := ⟨{2}, fun _ hx ↦ by simp at hx; omega⟩
private def s3 : StubStar := ⟨{3}, fun _ hx ↦ by simp at hx; omega⟩
private def s11 : StubStar := ⟨{1, 1}, fun _ hx ↦ by simp at hx; omega⟩
private def s22 : StubStar := ⟨{2, 2}, fun _ hx ↦ by simp at hx; omega⟩
private def s31 : StubStar := ⟨{3, 1}, fun _ hx ↦ by simp at hx; omega⟩
private def s222 : StubStar := ⟨{2, 2, 2}, fun _ hx ↦ by simp at hx; omega⟩
private def s321 : StubStar := ⟨{3, 2, 1}, fun _ hx ↦ by simp at hx; omega⟩

@[simp] private lemma s1_labels : s1.labels = {1} := (rfl)
@[simp] private lemma s2_labels : s2.labels = {2} := (rfl)
@[simp] private lemma s3_labels : s3.labels = {3} := (rfl)
@[simp] private lemma s11_labels : s11.labels = {1, 1} := (rfl)
@[simp] private lemma s22_labels : s22.labels = {2, 2} := (rfl)
@[simp] private lemma s31_labels : s31.labels = {3, 1} := (rfl)
@[simp] private lemma s222_labels : s222.labels = {2, 2, 2} := (rfl)
@[simp] private lemma s321_labels : s321.labels = {3, 2, 1} := (rfl)

@[simp] private lemma s1_deg : s1.degree = 1 := by rw [StubStar.degree_def, s1_labels]; decide
@[simp] private lemma s2_deg : s2.degree = 1 := by rw [StubStar.degree_def, s2_labels]; decide
@[simp] private lemma s3_deg : s3.degree = 1 := by rw [StubStar.degree_def, s3_labels]; decide
@[simp] private lemma s11_deg : s11.degree = 2 := by rw [StubStar.degree_def, s11_labels]; decide
@[simp] private lemma s22_deg : s22.degree = 2 := by rw [StubStar.degree_def, s22_labels]; decide
@[simp] private lemma s31_deg : s31.degree = 2 := by rw [StubStar.degree_def, s31_labels]; decide
@[simp] private lemma s222_deg : s222.degree = 3 := by rw [StubStar.degree_def, s222_labels]; decide
@[simp] private lemma s321_deg : s321.degree = 3 := by rw [StubStar.degree_def, s321_labels]; decide

@[simp] private lemma s1_sum : s1.labelSum = 1 := by rw [StubStar.labelSum_def, s1_labels]; decide
@[simp] private lemma s2_sum : s2.labelSum = 2 := by rw [StubStar.labelSum_def, s2_labels]; decide
@[simp] private lemma s3_sum : s3.labelSum = 3 := by rw [StubStar.labelSum_def, s3_labels]; decide
@[simp] private lemma s11_sum : s11.labelSum = 2 := by
  rw [StubStar.labelSum_def, s11_labels]; decide
@[simp] private lemma s22_sum : s22.labelSum = 4 := by
  rw [StubStar.labelSum_def, s22_labels]; decide
@[simp] private lemma s31_sum : s31.labelSum = 4 := by
  rw [StubStar.labelSum_def, s31_labels]; decide
@[simp] private lemma s222_sum : s222.labelSum = 6 := by
  rw [StubStar.labelSum_def, s222_labels]; decide
@[simp] private lemma s321_sum : s321.labelSum = 6 := by
  rw [StubStar.labelSum_def, s321_labels]; decide

@[simp] private lemma s1_count (j : ℕ) : s1.count j = if j = 1 then 1 else 0 := by
  rw [StubStar.count_def, s1_labels, Multiset.count_singleton]
@[simp] private lemma s2_count (j : ℕ) : s2.count j = if j = 2 then 1 else 0 := by
  rw [StubStar.count_def, s2_labels, Multiset.count_singleton]
@[simp] private lemma s3_count (j : ℕ) : s3.count j = if j = 3 then 1 else 0 := by
  rw [StubStar.count_def, s3_labels, Multiset.count_singleton]

@[simp] private lemma s11_count (j : ℕ) : s11.count j = if j = 1 then 2 else 0 := by
  rw [StubStar.count_def, s11_labels]; change Multiset.count j (1 ::ₘ {1}) = _
  rw [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega

@[simp] private lemma s22_count (j : ℕ) : s22.count j = if j = 2 then 2 else 0 := by
  rw [StubStar.count_def, s22_labels]; change Multiset.count j (2 ::ₘ {2}) = _
  rw [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega

@[simp] private lemma s31_count (j : ℕ) :
    s31.count j = (if j = 3 then 1 else 0) + (if j = 1 then 1 else 0) := by
  rw [StubStar.count_def, s31_labels]; change Multiset.count j (3 ::ₘ {1}) = _
  rw [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega

@[simp] private lemma s222_count (j : ℕ) : s222.count j = if j = 2 then 3 else 0 := by
  rw [StubStar.count_def, s222_labels]; change Multiset.count j (2 ::ₘ 2 ::ₘ {2}) = _
  rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega

@[simp] private lemma s321_count (j : ℕ) :
    s321.count j =
      (if j = 3 then 1 else 0) + (if j = 2 then 1 else 0) + (if j = 1 then 1 else 0) := by
  rw [StubStar.count_def, s321_labels]; change Multiset.count j (3 ::ₘ 2 ::ₘ {1}) = _
  rw [Multiset.count_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega

private lemma count_eq_zero_of_gt {s : StubStar} {Δ j : ℕ}
    (hlab : ∀ x ∈ s.labels, x ≤ Δ) (hj : Δ < j ∨ j = 0) : s.count j = 0 := by
  rw [StubStar.count_def, Multiset.count_eq_zero]
  intro hmem
  rcases hj with hj | rfl
  · have := hlab j hmem; omega
  · exact Nat.lt_irrefl 0 (s.labels_pos 0 hmem)

private lemma stubStar_ext_bounded {s t : StubStar} {Δ : ℕ}
    (hs : ∀ x ∈ s.labels, x ≤ Δ) (ht : ∀ x ∈ t.labels, x ≤ Δ)
    (hcnt : ∀ j ∈ Finset.Icc 1 Δ, s.count j = t.count j) : s = t := by
  refine StubStar.ext (Multiset.ext.mpr fun j ↦ ?_)
  rw [← StubStar.count_def, ← StubStar.count_def]
  by_cases hj : j ∈ Finset.Icc 1 Δ
  · exact hcnt j hj
  · rw [Finset.mem_Icc] at hj
    have hgt : Δ < j ∨ j = 0 := by omega
    rw [count_eq_zero_of_gt hs hgt, count_eq_zero_of_gt ht hgt]

private def bp1 : BoundedPartition 1 := ⟨s1, by simp⟩
private def bp2_2 : BoundedPartition 2 := ⟨s2, by simp⟩
private def bp2_11 : BoundedPartition 2 := ⟨s11, by simp⟩
private def bp3_2 : BoundedPartition 3 := ⟨s2, by simp⟩
private def bp3_31 : BoundedPartition 3 := ⟨s31, by simp⟩
private def bp3_222 : BoundedPartition 3 := ⟨s222, by simp⟩
private def bp3_321 : BoundedPartition 3 := ⟨s321, by simp⟩

private lemma eq_bp1 (p : BoundedPartition 1) : p = bp1 := by
  apply Subtype.ext; apply stubStar_ext_bounded p.2.2.2 bp1.2.2.2
  intro j hj; obtain rfl : j = 1 := by rw [Finset.mem_Icc] at hj; omega
  have h1 := p.1.sum_count_eq_degree p.2.2.2
  rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at h1
  have hdeg := p.2.1; have hle := p.2.2.1; simp only [bp1, s1_count, ↓reduceIte]; omega

private lemma eq_bp2_2_of_deg_labelSum {p : BoundedPartition 2}
    (hd : p.1.degree = 1) (hf : p.1.labelSum = 2) : p = bp2_2 := by
  apply Subtype.ext; apply stubStar_ext_bounded p.2.2.2 bp2_2.2.2.2
  have h1 := p.1.sum_count_eq_degree p.2.2.2
  have h2 := p.1.sum_mul_count_eq_labelSum p.2.2.2
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h1 h2
  intro j hj; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  interval_cases j <;> simp [bp2_2] <;> omega

private lemma eq_bp2_11_of_deg_labelSum {p : BoundedPartition 2}
    (hd : p.1.degree = 2) (hf : p.1.labelSum = 2) : p = bp2_11 := by
  apply Subtype.ext; apply stubStar_ext_bounded p.2.2.2 bp2_11.2.2.2
  have h1 := p.1.sum_count_eq_degree p.2.2.2
  have h2 := p.1.sum_mul_count_eq_labelSum p.2.2.2
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h1 h2
  intro j hj; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  interval_cases j <;> simp [bp2_11] <;> omega

private lemma eq_bp3_222_or_bp3_321_of_deg_labelSum {p : BoundedPartition 3}
    (hd : p.1.degree = 3) (hf : p.1.labelSum = 6) : p = bp3_222 ∨ p = bp3_321 := by
  have h1 := p.1.sum_count_eq_degree p.2.2.2
  have h2 := p.1.sum_mul_count_eq_labelSum p.2.2.2
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at h1 h2
  have h3le : p.1.count 3 = 0 ∨ p.1.count 3 = 1 := by omega
  rcases h3le with hc3 | hc3
  · left; apply Subtype.ext; apply stubStar_ext_bounded p.2.2.2 bp3_222.2.2.2
    intro j hj; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> simp [bp3_222] <;> omega
  · right; apply Subtype.ext; apply stubStar_ext_bounded p.2.2.2 bp3_321.2.2.2
    intro j hj; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> simp [bp3_321] <;> omega

private lemma sum_boundedPartition_one {M : Type*} [AddCommMonoid M]
    (f : BoundedPartition 1 → M) : (∑ p : BoundedPartition 1, f p) = f bp1 :=
  Finset.sum_eq_single bp1 (fun p _ hp ↦ absurd (eq_bp1 p) hp)
    (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma sum_pair_support_eq {α M : Type*} [Fintype α] [AddCommMonoid M]
    (a b : α) (hab : a ≠ b) (f : α → M) (hf : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    (∑ x : α, f x) = f a + f b := by
  classical
  rw [← Finset.sum_subset (s₁ := ({a, b} : Finset α)) (Finset.subset_univ _)]
  · exact Finset.sum_pair hab
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hf x hx.1 hx.2

private lemma sum_triple_support_eq {α M : Type*} [Fintype α] [AddCommMonoid M]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → M)
    (hf : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    (∑ x : α, f x) = f a + f b + f c := by
  classical
  rw [← Finset.sum_subset (s₁ := ({a, b, c} : Finset α)) (Finset.subset_univ _)]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hf x hx.1 hx.2.1 hx.2.2

private lemma feasible_of_sat {Var : Type*} [Fintype Var] {P : IPFeasibilityProblem Var}
    {x : Var → ℤ} (h : P.SatisfiedBy x) : P.IsFeasible :=
  IPFeasibilityProblem.isFeasible_iff.mpr ⟨x, IPFeasibilityProblem.satisfiedBy_iff.mp h⟩

private lemma orderedColorPairs_1 : orderedColorPairs 1 = {(1, 1)} := by
  ext ⟨a, b⟩; simp only [mem_orderedColorPairs_iff, Finset.mem_singleton, Prod.mk.injEq]; omega

private lemma colorSet_1 : colorSet 1 = {s(1, 1)} := by
  rw [← image_orderedColorPairs_eq_colorSet, orderedColorPairs_1]; simp

private lemma mem_colorSet_11 : ({s(1, 1)} : Finset (Sym2 ℕ)) ⊆ colorSet 1 :=
  Finset.singleton_subset_iff.mpr (mk_mem_colorSet_iff.mpr (by decide))

private lemma orderedColorPairs_2 : orderedColorPairs 2 = {(1, 1), (1, 2), (2, 2)} := by
  ext ⟨a, b⟩
  simp only [mem_orderedColorPairs_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma orderedColorPairs_3 :
    orderedColorPairs 3 = {(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)} := by
  ext ⟨a, b⟩
  simp only [mem_orderedColorPairs_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma dfPairCount_p3 (d f : ℕ) :
    dfPairCount (![1, 2, 1] : Fin 3 → ℕ) (![2, 2, 2] : Fin 3 → ℕ) d f =
      (if d = 1 ∧ f = 2 then 2 else 0) + (if d = 2 ∧ f = 2 then 1 else 0) := by
  rw [dfPairCount_def, Finset.card_filter, Fin.sum_univ_three]
  change (if 1 = d ∧ 2 = f then 1 else 0) + (if 2 = d ∧ 2 = f then 1 else 0) +
    (if 1 = d ∧ 2 = f then 1 else 0) = _
  have h1 : (1 = d ∧ 2 = f) ↔ (d = 1 ∧ f = 2) := by rw [eq_comm (a := d), eq_comm (a := f)]
  have h2 : (2 = d ∧ 2 = f) ↔ (d = 2 ∧ f = 2) := by rw [eq_comm (a := d), eq_comm (a := f)]
  simp only [h1, h2]
  split_ifs <;> omega

private lemma p3_x_part_classification (x : TreeIPVar 2 → ℤ)
    (hx : (forestIP (![1, 2, 1] : Fin 3 → ℕ) (![2, 2, 2] : Fin 3 → ℕ) 2).SatisfiedBy x) :
    x (.part bp2_2) = 2 ∧ x (.part bp2_11) = 1 ∧
      ∀ p : BoundedPartition 2, p ≠ bp2_2 → p ≠ bp2_11 → x (.part p) = 0 := by
  obtain ⟨hnn, _, hbox, _, _, _⟩ := (forestIP_satisfiedBy_iff _ _ _ _).mp hx
  have hother : ∀ p : BoundedPartition 2, p ≠ bp2_2 → p ≠ bp2_11 → x (.part p) = 0 := by
    intro p hp2 hp11
    have hd1 := p.2.1; have hd2 := p.2.2.1
    have hf1 := hd1.trans p.1.degree_le_labelSum
    have hf2 : p.1.labelSum ≤ 4 := by
      have hs : p.1.labelSum ≤ p.1.degree * 2 := by
        simpa [StubStar.labelSum_def, StubStar.degree_def] using
          Multiset.sum_le_card_nsmul p.1.labels 2 p.2.2.2
      omega
    have hmem : (p.1.degree, p.1.labelSum) ∈ Finset.Icc 1 2 ×ˢ Finset.Icc 1 (2 * 2) := by
      simp only [Finset.mem_product, Finset.mem_Icc]; omega
    have hb := hbox (p.1.degree, p.1.labelSum) hmem
    have hne12 : ¬ (p.1.degree = 1 ∧ p.1.labelSum = 2) := fun ⟨hd, hf⟩ ↦
      hp2 (eq_bp2_2_of_deg_labelSum hd hf)
    have hne22 : ¬ (p.1.degree = 2 ∧ p.1.labelSum = 2) := fun ⟨hd, hf⟩ ↦
      hp11 (eq_bp2_11_of_deg_labelSum hd hf)
    rw [dfPairCount_p3] at hb
    have h0 : ∑ q : BoundedPartition 2 with q.1.degree = p.1.degree ∧ q.1.labelSum = p.1.labelSum,
        x (.part q) = 0 := by
      rw [hb]; split_ifs at * <;> omega
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hnn q).mp h0
    exact hsum0 p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl, rfl⟩)
  have h12 : x (.part bp2_2) = 2 := by
    have hb := hbox (1, 2) (by decide)
    rw [dfPairCount_p3, show (∑ p : BoundedPartition 2 with p.1.degree = 1 ∧ p.1.labelSum = 2,
        x (.part p)) = x (.part bp2_2) from Finset.sum_eq_single bp2_2
      (fun p hp hpne ↦ absurd (eq_bp2_2_of_deg_labelSum (Finset.mem_filter.mp hp).2.1
        (Finset.mem_filter.mp hp).2.2) hpne)
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [bp2_2]⟩) hnot)] at hb
    simpa using hb
  have h22 : x (.part bp2_11) = 1 := by
    have hb := hbox (2, 2) (by decide)
    rw [dfPairCount_p3, show (∑ p : BoundedPartition 2 with p.1.degree = 2 ∧ p.1.labelSum = 2,
        x (.part p)) = x (.part bp2_11) from Finset.sum_eq_single bp2_11
      (fun p hp hpne ↦ absurd (eq_bp2_11_of_deg_labelSum (Finset.mem_filter.mp hp).2.1
        (Finset.mem_filter.mp hp).2.2) hpne)
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [bp2_11]⟩) hnot)] at hb
    simpa using hb
  exact ⟨h12, h22, hother⟩

end Helpers

/-! ### 1. Gale–Ryser Ascending-Order Erratum (`main.tex:276, 282`) -/

section GaleRyserAscending

/-- **Erratum 1 (`main.tex:276, 282`)**: Theorem 10 (`main.tex:276`) prints ascending ordering
`d₁ 0 ≤ d₁ 1 ≤ ...` where antitone ordering is required. The pair `d₁ = ![1, 3]`, `d₂ = ![2, 2]`
is monotone, has equal degree sum `4 = 4`, and satisfies every ascending prefix bound
`∑_{g < k} d₁ g ≤ ∑_h min k (d₂ h)`, yet is not bipartite-graphical (`d₁ 1 = 3 > 2` parts). -/
theorem erratum_galeRyser_ascending_counterexample :
    Monotone (![1, 3] : Fin 2 → ℕ) ∧
    (∑ g : Fin 2, (![1, 3] : Fin 2 → ℕ) g) = ∑ h : Fin 2, (![2, 2] : Fin 2 → ℕ) h ∧
    (∀ k : ℕ,
      (∑ g : Fin 2 with g.1 < k, (![1, 3] : Fin 2 → ℕ) g) ≤
        ∑ h : Fin 2, min k ((![2, 2] : Fin 2 → ℕ) h)) ∧
    ¬ SimpleGraph.IsBipartiteGraphical (![1, 3] : Fin 2 → ℕ) (![2, 2] : Fin 2 → ℕ) := by
  refine ⟨by decide, by decide, fun k ↦ ?_, fun hbip ↦ ?_⟩
  · simp only [Finset.sum_filter, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · obtain rfl : k = 0 := by omega
      simp
    · decide
    · have hmin : min k 2 = 2 := min_eq_right (by omega)
      have hk0 : (0 : ℕ) < k := by omega
      have hk1 : (1 : ℕ) < k := by omega
      simp only [hmin, hk0, hk1, ↓reduceIte]
      omega
  · obtain ⟨A, hA01, hrow, _⟩ :=
      (SimpleGraph.isBipartiteGraphical_iff_exists_isZeroOneValued _ _).mp hbip
    have h1 := congrFun hrow 1
    simp only [Matrix.rowSum_apply, Fin.sum_univ_two, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    rcases hA01 1 0 with h0 | h0 <;> rcases hA01 1 1 with h1' | h1' <;> omega

end GaleRyserAscending

/-! ### 2. Gale–Ryser Truncation Missing Sum Hypothesis (`main.tex:290, 299`) -/

section GaleRyserTruncation

/-- **Erratum 2 (`main.tex:290, 299`)**: Lemma 11 (`main.tex:290`) claims that for any antitone
bipartite degree sequence `(d₁, d₂)` and `k ≥ max_j d₂ j`, the Gale–Ryser inequality holds,
omitting the equal/bounded sum assumption `∑ d₁ ≤ ∑ d₂` used at `main.tex:299`. On
`d₁ = ![3, 3]`, `d₂ = ![1, 1]`, every `k ≥ 1` has `∀ j, d₂ j ≤ k` yet violates the Gale–Ryser
inequality (`3 > 2` for `k = 1`, `6 > 2` for `k ≥ 2`). -/
theorem erratum_galeRyser_truncation_counterexample :
    Antitone (![3, 3] : Fin 2 → ℕ) ∧
    (∀ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j ≤ 2) ∧
    ¬ ((∑ i : Fin 2 with i.1 < 2, (![3, 3] : Fin 2 → ℕ) i) ≤
        ∑ j : Fin 2, min 2 ((![1, 1] : Fin 2 → ℕ) j)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j ≤ k) ∧
      ¬ ((∑ i : Fin 2 with i.1 < k, (![3, 3] : Fin 2 → ℕ) i) ≤
          ∑ j : Fin 2, min k ((![1, 1] : Fin 2 → ℕ) j))) := by
  refine ⟨by decide, by decide, by decide, fun k hk ↦ ⟨fun j ↦ ?_, fun hle ↦ ?_⟩⟩
  · fin_cases j <;> simp <;> omega
  · simp only [Finset.sum_filter, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    rcases eq_or_ne k 1 with rfl | hk2
    · norm_num at hle
    · have hmin : min k 1 = 1 := min_eq_right hk
      have hk0 : (0 : ℕ) < k := by omega
      have hk1 : (1 : ℕ) < k := by omega
      simp only [hmin, hk0, hk1, ↓reduceIte] at hle
      omega

end GaleRyserTruncation

/-! ### 3. Loopless Multigraph Condition Index Typo (`main.tex:325`) -/

section LooplessIndexTypo

/-- 4-vertex ensemble `![{2, 2}, {1, 1}, {2}, {2}]` exhibiting the `N(λ, i)` vs `N(λ', i)` typo
in `eq:loopless-multigraph-condition` (`main.tex:325`). -/
def looplessTypoEnsemble : Fin 4 → StubStar
  | 0 => s22
  | 1 => s11
  | 2 => s2
  | 3 => s2

@[simp] theorem looplessTypoEnsemble_0 : (looplessTypoEnsemble 0).labels = {2, 2} := (rfl)
@[simp] theorem looplessTypoEnsemble_1 : (looplessTypoEnsemble 1).labels = {1, 1} := (rfl)
@[simp] theorem looplessTypoEnsemble_2 : (looplessTypoEnsemble 2).labels = {2} := (rfl)
@[simp] theorem looplessTypoEnsemble_3 : (looplessTypoEnsemble 3).labels = {2} := (rfl)

private lemma s22_ne_s11 : s22 ≠ s11 := fun h ↦ absurd (congrArg StubStar.labels h) (by decide)
private lemma s22_ne_s2 : s22 ≠ s2 := fun h ↦ absurd (congrArg StubStar.labels h) (by decide)
private lemma s11_ne_s2 : s11 ≠ s2 := fun h ↦ absurd (congrArg StubStar.labels h) (by decide)

private lemma looplessTypoEnsemble_count_eq (p : StubStar) :
    ensembleCount looplessTypoEnsemble p =
      (if p = s22 then 1 else 0) + (if p = s11 then 1 else 0) + (if p = s2 then 2 else 0) := by
  rw [ensembleCount_def, Finset.card_filter, Fin.sum_univ_four]
  change (if s22 = p then 1 else 0) + (if s11 = p then 1 else 0) +
      (if s2 = p then 1 else 0) + (if s2 = p then 1 else 0) = _
  simp only [eq_comm (a := s22), eq_comm (a := s11), eq_comm (a := s2)]
  by_cases h1 : p = s22
  · subst h1; simp [s22_ne_s11, s22_ne_s2]
  · by_cases h2 : p = s11
    · subst h2; simp [s22_ne_s11.symm, s11_ne_s2]
    · by_cases h3 : p = s2
      · subst h3; simp [s22_ne_s2.symm, s11_ne_s2.symm]
      · simp [h1, h2, h3]

private lemma looplessTypo_mem_bounded (v : Fin 4) :
    (looplessTypoEnsemble v).degree ≤ 2 ∧
      ∀ x ∈ (looplessTypoEnsemble v).labels, x ≤ 2 := by
  fin_cases v <;> simp [looplessTypoEnsemble]

private lemma looplessTypo_s_mem :
    s22 ∈ boundedPartitionFinset 2 ∧ s11 ∈ boundedPartitionFinset 2 ∧
      s2 ∈ boundedPartitionFinset 2 := by
  simp only [mem_boundedPartitionFinset_iff]
  refine ⟨⟨by simp, by simp, fun x hx ↦ by simp at hx; omega⟩,
    ⟨by simp, by simp, fun x hx ↦ by simp at hx; omega⟩,
    ⟨by simp, by simp, fun x hx ↦ by simp at hx; omega⟩⟩

/-- **Erratum 3 (`main.tex:325`, `eq:loopless-multigraph-condition`)**: `main.tex:325` prints
`x_{λ'} N(λ, i)` on the RHS instead of `x_{λ'} N(λ', i)`. On `looplessTypoEnsemble`, the ensemble
satisfies `EnsembleMultigraphCond 2` (so it is multigraph-realizable) and every `i ∈ {1, 2}` and
`p` with `p.degree = i` satisfies the literal `main.tex:325` inequality `2 * (min 1 x_p * N(p, i))
≤ ∑_{p': deg=i} x_{p'} * N(p, i)` (`4 ≤ 4` for `p = {2, 2}` because `x_{{1,1}} = 1` contributes
`N({2, 2}, 2) = 2`), yet `EnsembleLooplessCond 2` fails (`4 > 2`) and the ensemble has no loopless
realization (`{2, 2}` has 2 stubs to degree 2 and only itself as a degree-2 vertex with `{2}`
stubs). -/
theorem erratum_loopless_index_typo_counterexample :
    EnsembleMultigraphCond 2 looplessTypoEnsemble ∧
    IsMultigraphEnsembleRealizable looplessTypoEnsemble ∧
    (∀ i ∈ Finset.Icc 1 2, ∀ p ∈ boundedPartitionFinset 2, p.degree = i →
      2 * (min 1 (ensembleCount looplessTypoEnsemble p) * p.count i) ≤
        ∑ p' ∈ (boundedPartitionFinset 2).filter (fun q ↦ q.degree = i),
          ensembleCount looplessTypoEnsemble p' * p.count i) ∧
    ¬ EnsembleLooplessCond 2 looplessTypoEnsemble ∧
    ¬ IsLooplessEnsembleRealizable looplessTypoEnsemble := by
  have hdeg : ∀ v, (looplessTypoEnsemble v).degree ≤ 2 := fun v ↦ (looplessTypo_mem_bounded v).1
  have hlab : ∀ v x, x ∈ (looplessTypoEnsemble v).labels → x ≤ 2 :=
    fun v x hx ↦ (looplessTypo_mem_bounded v).2 x hx
  have ⟨hs22, hs11, hs2⟩ := looplessTypo_s_mem
  have hdeg1_sum : ∀ f : StubStar → ℕ,
      (∑ p ∈ (boundedPartitionFinset 2).filter (fun q ↦ q.degree = 1),
        ensembleCount looplessTypoEnsemble p * f p) = 2 * f s2 := fun f ↦ by
    rw [Finset.sum_eq_single s2]
    · rw [looplessTypoEnsemble_count_eq]; simp [s22_ne_s2.symm, s11_ne_s2.symm]
    · intro p hp hpne; rw [Finset.mem_filter] at hp
      have hp22 : p ≠ s22 := fun h ↦ by subst h; simp at hp
      have hp11 : p ≠ s11 := fun h ↦ by subst h; simp at hp
      simp [looplessTypoEnsemble_count_eq, hp22, hp11, hpne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs2, s2_deg⟩) hnot
  have hdeg2_sum : ∀ f : StubStar → ℕ,
      (∑ p ∈ (boundedPartitionFinset 2).filter (fun q ↦ q.degree = 2),
        ensembleCount looplessTypoEnsemble p * f p) = f s22 + f s11 := fun f ↦ by
    rw [← Finset.sum_subset (s₁ := ({s22, s11} : Finset StubStar))]
    · rw [Finset.sum_pair s22_ne_s11]
      simp [looplessTypoEnsemble_count_eq, s22_ne_s11, s22_ne_s11.symm, s22_ne_s2, s11_ne_s2]
    · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact Finset.mem_filter.mpr ⟨hs22, s22_deg⟩
      · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_filter.mpr ⟨hs11, s11_deg⟩
    · intro p hp hnot; rw [Finset.mem_filter] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hp2 : p ≠ s2 := fun h ↦ by subst h; simp at hp
      simp [looplessTypoEnsemble_count_eq, hnot.1, hnot.2, hp2]
  have hcond : EnsembleMultigraphCond 2 looplessTypoEnsemble := by
    rw [ensembleMultigraphCond_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      interval_cases i
      · rw [hdeg1_sum (fun p ↦ p.count 1)]; simp
      · rw [hdeg2_sum (fun p ↦ p.count 2)]; simp
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · rw [hdeg1_sum (fun p ↦ p.count 2), hdeg2_sum (fun p ↦ p.count 1)]; simp
      · rw [hdeg2_sum (fun p ↦ p.count 1), hdeg1_sum (fun p ↦ p.count 2)]; simp
      · exact absurd rfl hij
  have hreal : IsMultigraphEnsembleRealizable looplessTypoEnsemble :=
    (isMultigraphEnsembleRealizable_iff_cond hdeg hlab).mpr hcond
  have hbad_ineq : ∀ i ∈ Finset.Icc 1 2, ∀ p ∈ boundedPartitionFinset 2, p.degree = i →
      2 * (min 1 (ensembleCount looplessTypoEnsemble p) * p.count i) ≤
        ∑ p' ∈ (boundedPartitionFinset 2).filter (fun q ↦ q.degree = i),
          ensembleCount looplessTypoEnsemble p' * p.count i := by
    intro i hi p hp hpi; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    interval_cases i
    · rw [hdeg1_sum (fun _ ↦ p.count 1)]
      by_cases hps2 : p = s2
      · subst hps2; simp
      · have hp22 : p ≠ s22 := fun h ↦ by subst h; simp at hpi
        have hp11 : p ≠ s11 := fun h ↦ by subst h; simp at hpi
        simp [looplessTypoEnsemble_count_eq, hps2, hp22, hp11]
    · rw [hdeg2_sum (fun _ ↦ p.count 2)]
      have hcnt_le : p.count 2 ≤ 2 := by
        rw [StubStar.count_def]
        exact (Multiset.count_le_card 2 p.labels).trans (StubStar.degree_def p ▸ hpi).le
      have hmin_le : min 1 (ensembleCount looplessTypoEnsemble p) ≤ 1 := min_le_left _ _
      nlinarith
  have hnot_cond : ¬ EnsembleLooplessCond 2 looplessTypoEnsemble := by
    rw [ensembleLooplessCond_iff]; rintro ⟨_, hloop⟩
    have hi2 := hloop 2 (by decide)
    have hle_sup : min 1 (ensembleCount looplessTypoEnsemble s22) * s22.count 2 ≤
        ((boundedPartitionFinset 2).filter (fun p ↦ p.degree = 2)).sup
          (fun p ↦ min 1 (ensembleCount looplessTypoEnsemble p) * p.count 2) :=
      Finset.le_sup (f := fun p ↦ min 1 (ensembleCount looplessTypoEnsemble p) * p.count 2)
        (Finset.mem_filter.mpr ⟨hs22, s22_deg⟩)
    have hcnt22 : ensembleCount looplessTypoEnsemble s22 = 1 := by
      simp [looplessTypoEnsemble_count_eq, s22_ne_s11, s22_ne_s2]
    have hrhs : ∑ p ∈ (boundedPartitionFinset 2).filter (fun q ↦ q.degree = 2),
        ensembleCount looplessTypoEnsemble p * p.count 2 = 2 := by
      rw [hdeg2_sum (fun p ↦ p.count 2)]; simp
    rw [hrhs] at hi2; simp only [hcnt22, s22_count, ↓reduceIte, min_self, one_mul] at hle_sup
    omega
  have hnot_real : ¬ IsLooplessEnsembleRealizable looplessTypoEnsemble :=
    (isLooplessEnsembleRealizable_iff_cond hdeg hlab).not.mpr hnot_cond
  exact ⟨hcond, hreal, hbad_ineq, hnot_cond, hnot_real⟩

end LooplessIndexTypo

/-! ### 4. Max-Sum DP `l = 1` Omission (`main.tex:592, 621`) -/

section DPOmitOne

/-- Literal DP table from `main.tex:591-592` evaluating the recurrence only for `l > 1` (`l + 2`),
leaving `l = 0` and `l = 1` (`k > 0`) at `0`. -/
def dpOmitOne (s : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | l + 2, k =>
      (Finset.range (k + 1)).sup fun k' ↦
        dpOmitOne s (l + 1) (k - k') + (l + 2) * min k' (s (l + 2))

/-- Literal truncated DP table from `main.tex:620-621` evaluating the recurrence only for `l > 1`
(`l + 2`), leaving `l = 0` and `l = 1` (`k > 0`) at `0`. -/
def truncDPOmitOne (s : ℕ → ℕ) (k₀ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | l + 2, k =>
      (Finset.range (k + 1)).sup fun k' ↦
        truncDPOmitOne s k₀ (l + 1) (k - k') + min (l + 2) k₀ * min k' (s (l + 2))

@[simp] theorem dpOmitOne_one_left (s : ℕ → ℕ) (k : ℕ) : dpOmitOne s 1 k = 0 := (rfl)

@[simp] theorem truncDPOmitOne_one_left (s : ℕ → ℕ) (k₀ k : ℕ) :
    truncDPOmitOne s k₀ 1 k = 0 := (rfl)

/-- **Erratum 4 (`main.tex:592, 621`)**: Lemma 19 (`eq:dp-for-maxsum`) and `eq:tdp-for-maxsum`
restrict the recurrences to `∀ l > 1` without specifying `t_{0, k} = 0` or evaluating `l = 1`. On
`u = ![1, 1]`, the true values are `maxAtMostSum u 1 2 = 2`, `maxAtMostSum u 2 2 = 2`,
`truncMaxAtMostSum u 2 1 2 = 2`, and `truncDPRec s 2 1 2 = 2`, whereas leaving `l = 1`
uninitialized at `0` produces `dpOmitOne s 1 2 = 0`, `dpOmitOne s 2 2 = 0`, and
`truncDPOmitOne s 2 1 2 = 0`. -/
theorem erratum_dp_omit_one_counterexample :
    let u : Fin 2 → ℕ := ![1, 1]
    let s : ℕ → ℕ := fun r ↦ (Finset.univ.filter fun v ↦ u v = r).card
    maxAtMostSum u 1 2 = 2 ∧
    maxAtMostSum u 2 2 = 2 ∧
    truncMaxAtMostSum u 2 1 2 = 2 ∧
    truncDPRec s 2 1 2 = 2 ∧
    dpOmitOne s 1 2 = 0 ∧
    dpOmitOne s 2 2 = 0 ∧
    truncDPOmitOne s 2 1 2 = 0 ∧
    dpOmitOne s 1 2 ≠ maxAtMostSum u 1 2 ∧
    truncDPOmitOne s 2 1 2 ≠ truncMaxAtMostSum u 2 1 2 := by
  dsimp only
  set u : Fin 2 → ℕ := ![1, 1]
  set s : ℕ → ℕ := fun r ↦ (Finset.univ.filter fun v ↦ u v = r).card
  have hs1 : s 1 = 2 := by decide
  have hs2 : s 2 = 0 := by decide
  have ht12 : maxAtMostSum u 1 2 = 2 := by
    rw [maxAtMostSum_one_left, show (Finset.univ.filter fun v ↦ u v = 1).card = 2 from hs1]; rfl
  have ht22 : maxAtMostSum u 2 2 = 2 := by
    rw [maxAtMostSum_rec u (by omega : 1 ≤ 2) 2]
    simp only [Nat.reduceSub, maxAtMostSum_one_left,
      show (Finset.univ.filter fun v ↦ u v = 1).card = 2 from hs1,
      show (Finset.univ.filter fun v ↦ u v = 2).card = 0 from hs2]
    decide
  have htr12 : truncDPRec s 2 1 2 = 2 := by
    rw [truncDPRec_succ]
    simp only [truncDPRec_zero_left, zero_add, show min 1 2 = 1 from rfl, one_mul, hs1]; decide
  have httrunc : truncMaxAtMostSum u 2 1 2 = 2 := by
    rw [truncMaxAtMostSum_eq_truncDPRec u 2 1 2, htr12]
  have hbad22 : dpOmitOne s 2 2 = 0 := by simp [dpOmitOne, hs2]
  have hne1 : dpOmitOne s 1 2 ≠ maxAtMostSum u 1 2 := by rw [dpOmitOne_one_left, ht12]; decide
  have hne2 : truncDPOmitOne s 2 1 2 ≠ truncMaxAtMostSum u 2 1 2 := by
    rw [truncDPOmitOne_one_left, httrunc]; decide
  exact ⟨ht12, ht22, httrunc, htr12, rfl, hbad22, rfl, hne1, hne2⟩

end DPOmitOne

/-! ### 5. Un-Decoupled 2-Indexed `\tilde{t}_{l, k}` (`main.tex:621`) -/

section TildeDPTwoIndex

/-- Literal 2-index recurrence from `main.tex:621`, using `min (l + 1) k` (the changing recursive
parameter `k`) rather than a fixed threshold `k₀`. -/
def tildeRecBad (s : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, k =>
      (Finset.range (k + 1)).sup fun k' ↦
        tildeRecBad s l (k - k') + min (l + 1) k * min k' (s (l + 1))

/-- **Erratum 5 (`main.tex:621`, `eq:tdp-for-maxsum`)**: `main.tex:621` writes `min {l, k}`
using the recursive second index `k` instead of holding the truncation threshold `k₀` fixed across
subcalls `\tilde{t}_{l-1, k - k'}`. On `u = ![3, 2]`, the true truncated max-at-most sum for
threshold `k₀ = 2` is `truncMaxAtMostSum u 2 3 2 = 4`, whereas `tildeRecBad s 3 2 = 3 ≠ 4`. -/
theorem erratum_tilde_dp_two_index_counterexample :
    let u : Fin 2 → ℕ := ![3, 2]
    let s : ℕ → ℕ := fun r ↦ (Finset.univ.filter fun v ↦ u v = r).card
    truncMaxAtMostSum u 2 3 2 = 4 ∧
    truncDPRec s 2 3 2 = 4 ∧
    tildeRecBad s 3 2 = 3 ∧
    tildeRecBad s 3 2 ≠ truncMaxAtMostSum u 2 3 2 := by
  dsimp only
  set u : Fin 2 → ℕ := ![3, 2]
  set s : ℕ → ℕ := fun r ↦ (Finset.univ.filter fun v ↦ u v = r).card
  have hs1 : s 1 = 0 := by decide
  have hs2 : s 2 = 1 := by decide
  have hs3 : s 3 = 1 := by decide
  have htr1 : ∀ k, truncDPRec s 2 1 k = 0 := fun k ↦ by simp [truncDPRec_succ, hs1]
  have htr2 : ∀ k, truncDPRec s 2 2 k = min 2 2 * min k 1 := fun k ↦ by
    rw [truncDPRec_succ]; simp only [htr1, hs2, zero_add]
    refine le_antisymm (Finset.sup_le fun k' hk' ↦ ?_) ?_
    · rw [Finset.mem_range] at hk'; exact Nat.mul_le_mul_left _ (min_le_min (by omega) le_rfl)
    · exact Finset.le_sup (f := fun k' ↦ 2 * min k' 1) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have htr32 : truncDPRec s 2 3 2 = 4 := by rw [truncDPRec_succ]; simp only [htr2, hs3]; decide
  have htmax : truncMaxAtMostSum u 2 3 2 = 4 := by
    rw [truncMaxAtMostSum_eq_truncDPRec u 2 3 2, htr32]
  have hbad1 : ∀ k, tildeRecBad s 1 k = 0 := fun k ↦ by simp [tildeRecBad, hs1]
  have hbad20 : tildeRecBad s 2 0 = 0 := by rw [tildeRecBad]; simp [hbad1]
  have hbad21 : tildeRecBad s 2 1 = 1 := by
    rw [tildeRecBad]; simp only [hbad1, hs2, zero_add]; decide
  have hbad22 : tildeRecBad s 2 2 = 2 := by
    rw [tildeRecBad]; simp only [hbad1, hs2, zero_add]; decide
  have hbad32 : tildeRecBad s 3 2 = 3 := by
    rw [tildeRecBad, show Finset.range 3 = {0, 1, 2} by decide, Finset.sup_insert,
      Finset.sup_insert, Finset.sup_singleton, hbad22, hbad21, hbad20, hs3]; decide
  exact ⟨htmax, htr32, hbad32, by omega⟩

end TildeDPTwoIndex

/-! ### 6. Erdős–Gallai `k(k + 1)` Typo in Theorem 20 (`main.tex:649`) -/

section ErdosGallaiKPlusOne

/-- **Erratum 6 (`main.tex:649`, Theorem 20)**: the displayed Erdős–Gallai inequality in
Theorem 20 prints `k(k + 1)` in place of `k(k - 1)`. On `n = 2`, `D = ![2, 2]`, `F = ![4, 4]`,
no simple-graph realization exists (`n = 2` caps degree at `1`), yet the ensemble `S v = {2, 2}`
satisfies `EnsembleMultigraphCond 2`, all off-diagonal Gale–Ryser inequalities, and the literal
`k(k + 1)` inequality at every `(i, k) ∈ {1, 2} × {1, 2}`, while the corrected `k(k - 1)`
inequality `IsErdosGallaiPrefix` fails at `i = 2, k = 1` (`2 > 0 + 1`). -/
theorem erratum_erdosGallai_k_plus_one_counterexample :
    let D : Fin 2 → ℕ := ![2, 2]
    let F : Fin 2 → ℕ := ![4, 4]
    let S : Fin 2 → StubStar := fun _ ↦ ⟨{2, 2}, fun _ hx ↦ by simp at hx; omega⟩
    ¬ IsSimpleDFRealizable D F ∧
    (∀ v, (S v).degree = D v ∧ (S v).labelSum = F v) ∧
    EnsembleMultigraphCond 2 S ∧
    (∀ i ∈ Finset.Icc 1 2, ∀ j ∈ Finset.Icc 1 2, i ≠ j → ∀ k ∈ Finset.Icc 1 1,
      (∑ u : Fin 2 with u.1 < k,
        bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u)) ≤
        ∑ w : Fin 2, min k (bipartiteDegRight i j S w)) ∧
    (∀ i ∈ Finset.Icc 1 2, ∀ k ∈ Finset.Icc 1 2,
      maxAtMostSum (monoDegSeq i S) i k ≤
        k * (k + 1) +
          ((∑ p ∈ (boundedPartitionFinset 2).filter (fun q ↦ q.degree = i),
              ensembleCount S p * min k (p.count i)) -
            truncMaxAtMostSum (monoDegSeq i S) k i k)) ∧
    ¬ SimpleGraph.IsErdosGallaiPrefix (monoDegSeq 2 S ∘ Tuple.sortDesc (monoDegSeq 2 S)) 1 := by
  dsimp only
  set D : Fin 2 → ℕ := ![2, 2]
  set F : Fin 2 → ℕ := ![4, 4]
  set S : Fin 2 → StubStar := fun _ ↦ s22
  have hnot_simple : ¬ IsSimpleDFRealizable D F := by
    simp only [isSimpleDFRealizable_iff, isSimpleDFRealization_iff]
    rintro ⟨G, hD, _⟩
    have hd0 : (G.neighborSet (0 : Fin 2)).ncard = 2 := hD 0
    have hsub : G.neighborSet (0 : Fin 2) ⊆ ({1} : Set (Fin 2)) := by
      intro w hw
      fin_cases w
      · exact absurd (G.loopless.irrefl 0 hw) id
      · rfl
    have hle : (G.neighborSet (0 : Fin 2)).ncard ≤ ({1} : Set (Fin 2)).ncard :=
      Set.ncard_le_ncard hsub
    rw [hd0, Set.ncard_singleton] at hle
    omega
  have halign : ∀ v, (S v).degree = D v ∧ (S v).labelSum = F v := fun v ↦ by
    fin_cases v <;> simp [S, D, F]
  have hs22_mem : s22 ∈ boundedPartitionFinset 2 := by
    simp only [mem_boundedPartitionFinset_iff]
    exact ⟨by simp, by simp, fun x hx ↦ by simp at hx; omega⟩
  have hcnt : ∀ p : StubStar, ensembleCount S p = if p = s22 then 2 else 0 := fun p ↦ by
    rw [ensembleCount_def, Finset.card_filter, Fin.sum_univ_two]
    by_cases hp : p = s22
    · subst hp; simp [S]
    · have hne : s22 ≠ p := Ne.symm hp
      simp [S, hp, hne]
  have hsum2 : ∀ f : StubStar → ℕ,
      (∑ p ∈ (boundedPartitionFinset 2).filter (fun q ↦ q.degree = 2),
        ensembleCount S p * f p) = 2 * f s22 := fun f ↦ by
    rw [Finset.sum_eq_single s22]
    · simp [hcnt]
    · intro p _ hpne; simp [hcnt, hpne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs22_mem, s22_deg⟩) hnot
  have hsum1 : ∀ f : StubStar → ℕ,
      (∑ p ∈ (boundedPartitionFinset 2).filter (fun q ↦ q.degree = 1),
        ensembleCount S p * f p) = 0 := fun f ↦ Finset.sum_eq_zero fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    have hne : p ≠ s22 := fun h ↦ by subst h; simp at hp
    simp [hcnt, hne]
  have hmulti : EnsembleMultigraphCond 2 S := by
    rw [ensembleMultigraphCond_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      interval_cases i
      · rw [hsum1]; exact ⟨0, rfl⟩
      · rw [hsum2, s22_count]; simp only [↓reduceIte, Nat.reduceMul]; exact ⟨2, rfl⟩
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · rw [hsum1, hsum2]; simp
      · rw [hsum2, hsum1]; simp
      · exact absurd rfl hij
  have hbip : ∀ i ∈ Finset.Icc 1 2, ∀ j ∈ Finset.Icc 1 2, i ≠ j → ∀ k ∈ Finset.Icc 1 1,
      (∑ u : Fin 2 with u.1 < k,
        bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u)) ≤
        ∑ w : Fin 2, min k (bipartiteDegRight i j S w) := by
    intro i hi j hj hij k hk
    have hL0 : ∀ v : Fin 2, bipartiteDegLeft i j S v = 0 := fun v ↦ by
      rw [bipartiteDegLeft_apply]
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      interval_cases i <;> interval_cases j <;> simp [S] at *
    simp_rw [hL0]
    simp
  have hmono1 : monoDegSeq 1 S = fun _ ↦ 0 := by ext v; simp [S, monoDegSeq_apply]
  have hmono2 : monoDegSeq 2 S = fun _ ↦ 2 := by ext v; simp [S, monoDegSeq_apply]
  have hkplus1 : ∀ i ∈ Finset.Icc 1 2, ∀ k ∈ Finset.Icc 1 2,
      maxAtMostSum (monoDegSeq i S) i k ≤
        k * (k + 1) +
          ((∑ p ∈ (boundedPartitionFinset 2).filter (fun q ↦ q.degree = i),
              ensembleCount S p * min k (p.count i)) -
            truncMaxAtMostSum (monoDegSeq i S) k i k) := by
    intro i hi k hk
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    interval_cases i
    · have hmax0 : ∀ l m, maxAtMostSum (monoDegSeq 1 S) l m = 0 := fun l m ↦ by
        rw [maxAtMostSum_def]
        refine Finset.sup_eq_zero.mpr fun A _ ↦ Finset.sum_eq_zero fun v _ ↦ by rw [hmono1]
      rw [hmax0, hsum1]; omega
    · rw [hsum2, show s22.count 2 = 2 by simp]
      have hs_eq : (fun r ↦ (Finset.univ.filter fun v : Fin 2 ↦ monoDegSeq 2 S v = r).card) =
          fun r ↦ if r = 2 then 2 else 0 := by
        ext r; rw [hmono2]; by_cases hr : r = 2
        · subst hr; decide
        · simp [hr, Ne.symm hr]
      have hmax2 : ∀ m, maxAtMostSum (monoDegSeq 2 S) 2 m = 2 * min m 2 := fun m ↦ by
        rw [maxAtMostSum_rec (monoDegSeq 2 S) (by omega : 1 ≤ 2) m]
        simp only [Nat.reduceSub, maxAtMostSum_one_left, hmono2,
          show (Finset.univ.filter fun _ : Fin 2 ↦ (2 : ℕ) = 1).card = 0 by decide,
          min_zero, zero_add]
        refine le_antisymm (Finset.sup_le fun k' hk' ↦ ?_) ?_
        · rw [Finset.mem_range] at hk'
          exact Nat.mul_le_mul_left 2 (min_le_min (by omega) le_rfl)
        · exact Finset.le_sup (f := fun k' ↦ 2 * min k' 2)
            (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have htrunc2 : ∀ m, truncMaxAtMostSum (monoDegSeq 2 S) m 2 m = min 2 m * min m 2 := fun m ↦ by
        have htr1 : ∀ x, truncDPRec (fun r ↦ if r = 2 then 2 else 0) m 1 x = 0 := fun x ↦ by
          rw [truncDPRec_succ]; simp
        rw [truncMaxAtMostSum_eq_truncDPRec, hs_eq, truncDPRec_succ]
        simp only [htr1, zero_add]
        refine le_antisymm (Finset.sup_le fun k' hk' ↦ ?_) ?_
        · rw [Finset.mem_range] at hk'
          exact Nat.mul_le_mul_left _ (min_le_min (by omega) le_rfl)
        · exact Finset.le_sup (f := fun k' ↦ min 2 m * min k' 2)
            (Finset.mem_range.mpr (Nat.lt_succ_self m))
      rw [hmax2, htrunc2]
      interval_cases k <;> decide
  have hfail_eg :
      ¬ SimpleGraph.IsErdosGallaiPrefix (monoDegSeq 2 S ∘ Tuple.sortDesc (monoDegSeq 2 S)) 1 := by
    have hcomp : monoDegSeq 2 S ∘ Tuple.sortDesc (monoDegSeq 2 S) = fun _ : Fin 2 ↦ 2 := by
      ext idx; simp [hmono2]
    rw [hcomp, SimpleGraph.isErdosGallaiPrefix_iff]
    decide
  exact ⟨hnot_simple, halign, hmulti, hbip, hkplus1, hfail_eg⟩

end ErdosGallaiKPlusOne

/-! ### 7. Tree IP Omissions, Inactive `-2` Bound, and Ordered Pairs (`main.tex:660-691`) -/

section TreeIPOmissions

private def onesWitness (n k : ℕ) : TreeIPVar 1 → ℤ
  | .part _ => (n : ℤ)
  | .parity _ => (k : ℤ)
  | .colorSub I _ => if I = ∅ then 1 else 0

private lemma forestIP_ones_sat {n k : ℕ} (hk : 1 ≤ k) (hn : n = 2 * k) :
    (forestIP (fun _ : Fin n ↦ 1) (fun _ : Fin n ↦ 1) 1).SatisfiedBy (onesWitness n k) := by
  rw [forestIP_satisfiedBy_iff]
  refine ⟨fun _ ↦ by dsimp only [onesWitness]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_boundedPartition_one]; rfl
  · intro df hdf
    rw [show Finset.Icc 1 1 ×ˢ Finset.Icc 1 (1 * 1) = {(1, 1)} by decide,
      Finset.mem_singleton] at hdf
    subst hdf
    have hdf11 : dfPairCount (fun _ : Fin n ↦ 1) (fun _ : Fin n ↦ 1) 1 1 = n := by
      rw [dfPairCount_def]; simp
    rw [hdf11, Finset.sum_filter, sum_boundedPartition_one]
    simp [onesWitness, bp1]
  · intro i hi j hj hij
    rw [Finset.mem_Icc] at hi hj; omega
  · intro i; fin_cases i
    rw [Finset.sum_filter, sum_boundedPartition_one]
    simp only [onesWitness, bp1, s1_deg, zero_add, ↓reduceIte, s1_count, Nat.cast_one, one_mul]
    omega
  · intro I hI
    rw [colorSet_1, Finset.subset_singleton_iff] at hI
    rcases hI with rfl | rfl
    · simp only [onesWitness, ↓reduceIte, le_refl, zero_le_one, sub_self, mul_zero, true_and]
      rw [sum_boundedPartition_one, sum_boundedPartition_one]
      simp [multiChromaticDeg_empty, Finset.filter_false]
    · have hne : ({s(1, 1)} : Finset (Sym2 ℕ)) ≠ ∅ := by simp
      simp only [onesWitness, hne, ↓reduceIte, le_refl, zero_le_one, sub_zero, mul_one, mul_zero,
        add_zero, true_and]
      rw [sum_boundedPartition_one, sum_boundedPartition_one]
      have hord : (orderedColorPairs 1).filter (fun q ↦ s(q.1, q.2) ∈ ({s(1, 1)} : Finset _) ∧
          q.1 ≠ q.2) = ∅ := by
        rw [orderedColorPairs_1, Finset.filter_singleton]; simp
      have hi1 : (Finset.Icc 1 1).filter (fun i ↦ s(i, i) ∈ ({s(1, 1)} : Finset (Sym2 ℕ))) =
          {1} := by simp
      have hj1 : (Finset.Icc 1 1).filter (fun j ↦ s(bp1.1.degree, j) ∈
          ({s(1, 1)} : Finset (Sym2 ℕ))) = {1} := by simp [bp1]
      rw [hord, hi1, hj1]
      simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sum_filter,
        sum_boundedPartition_one, bp1, s1_deg, s1_count, ↓reduceIte, Nat.cast_one, one_mul,
        min_self, zero_add, multiChromaticDeg_singleton, chromaticDeg_self]
      omega

/-- **Erratum 7a (`main.tex:660-691`)**: the inequality system of Theorem 21 omits the tree
degree-sum equation `∑_λ h(λ) x_λ = 2n - 2` and therefore characterizes forests rather than trees.
On `n = 4`, `D = ![1, 1, 1, 1]`, `F = ![1, 1, 1, 1]` (`K₂ ⊔ K₂`), `forestIP` is feasible (and the
witness satisfies the literal `main.tex:676-689` inequality for every nonempty subset `I` without
slack), yet no tree realization exists and `treeIP` is infeasible. -/
theorem erratum_treeIP_missing_degree_sum_counterexample :
    let D : Fin 4 → ℕ := ![1, 1, 1, 1]
    let F : Fin 4 → ℕ := ![1, 1, 1, 1]
    (forestIP D F 1).IsFeasible ∧
    (∃ x : TreeIPVar 1 → ℤ, (forestIP D F 1).SatisfiedBy x ∧
      ∀ I : Finset (Sym2 ℕ), I ⊆ colorSet 1 → I.Nonempty →
        ((∑ q ∈ (orderedColorPairs 1).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
            ((∑ p : BoundedPartition 1 with p.1.degree = q.1, (p.1.count q.2 : ℤ) * x (.part p)) +
             (∑ p : BoundedPartition 1 with p.1.degree = q.2,
               (p.1.count q.1 : ℤ) * x (.part p)))) +
          ∑ i ∈ (Finset.Icc 1 1).filter (fun i ↦ s(i, i) ∈ I),
            ∑ p : BoundedPartition 1 with p.1.degree = i, (p.1.count i : ℤ) * x (.part p)) ≤
          2 * (∑ p : BoundedPartition 1,
            (min 1 (∑ j ∈ (Finset.Icc 1 1).filter (fun j ↦ s(p.1.degree, j) ∈ I),
              p.1.count j) : ℤ) * x (.part p)) - 2) ∧
    ¬ IsTreeDFRealizable D F ∧
    ¬ (treeIP D F 1).IsFeasible := by
  dsimp only
  set D : Fin 4 → ℕ := ![1, 1, 1, 1]
  set F : Fin 4 → ℕ := ![1, 1, 1, 1]
  have hD4 : (![1, 1, 1, 1] : Fin 4 → ℕ) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
  have hsat : (forestIP D F 1).SatisfiedBy (onesWitness 4 2) := by
    simpa [D, F, hD4] using forestIP_ones_sat (n := 4) (k := 2) (by decide) rfl
  have hnonempty_lit : ∀ I : Finset (Sym2 ℕ), I ⊆ colorSet 1 → I.Nonempty →
      ((∑ q ∈ (orderedColorPairs 1).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
          ((∑ p : BoundedPartition 1 with p.1.degree = q.1,
              (p.1.count q.2 : ℤ) * onesWitness 4 2 (.part p)) +
           (∑ p : BoundedPartition 1 with p.1.degree = q.2,
             (p.1.count q.1 : ℤ) * onesWitness 4 2 (.part p)))) +
        ∑ i ∈ (Finset.Icc 1 1).filter (fun i ↦ s(i, i) ∈ I),
          ∑ p : BoundedPartition 1 with p.1.degree = i,
            (p.1.count i : ℤ) * onesWitness 4 2 (.part p)) ≤
        2 * (∑ p : BoundedPartition 1,
          (min 1 (∑ j ∈ (Finset.Icc 1 1).filter (fun j ↦ s(p.1.degree, j) ∈ I),
            p.1.count j) : ℤ) * onesWitness 4 2 (.part p)) - 2 := by
    intro I hI hIne
    rw [colorSet_1, Finset.subset_singleton_iff] at hI
    obtain rfl : I = {s(1, 1)} := hI.resolve_left hIne.ne_empty
    have hs := ((forestIP_satisfiedBy_iff D F 1 (onesWitness 4 2)).mp hsat).2.2.2.2.2
      {s(1, 1)} mem_colorSet_11
    have hx0 : onesWitness 4 2 (.colorSub {s(1, 1)} mem_colorSet_11) = 0 := by simp [onesWitness]
    linarith [hs.2.2.2]
  have hnot_tree : ¬ IsTreeDFRealizable D F := by
    classical
    simp only [isTreeDFRealizable_iff, isSimpleDFRealization_iff]
    rintro ⟨G, hT, hD, _⟩
    have hsum_deg : ∑ v : Fin 4, G.degree v = 4 := by
      have hdv : ∀ v : Fin 4, G.degree v = 1 := fun v ↦ by
        rw [← G.ncard_neighborSet v, hD v]; fin_cases v <;> rfl
      simp [hdv]
    have hedges := G.sum_degrees_eq_twice_card_edges
    have hcard := hT.card_edgeFinset
    simp at hcard
    omega
  have hnot_ip : ¬ (treeIP D F 1).IsFeasible := by
    rw [IPFeasibilityProblem.isFeasible_iff]
    rintro ⟨y, hy⟩
    have hy' := IPFeasibilityProblem.satisfiedBy_iff.mpr hy
    rw [treeIP_satisfiedBy_iff] at hy'
    have htot := ((forestIP_satisfiedBy_iff D F 1 y).mp hy'.1).2.1
    have hdegsum := hy'.2
    rw [sum_boundedPartition_one] at htot hdegsum
    simp only [bp1, s1_deg, Nat.cast_one, one_mul] at htot hdegsum
    omega
  exact ⟨feasible_of_sat hsat, ⟨onesWitness 4 2, hsat, hnonempty_lit⟩, hnot_tree, hnot_ip⟩

/-- **Erratum 7b (`main.tex:680-688`, empty subset `I = ∅`)**: even on `K₂` (`n = 2, D = ![1, 1],
F = ![1, 1]`), which is tree-realizable and `treeIP`-feasible, the unguarded RHS `2 * supp(D_∅) - 2`
evaluates to `-2 < 0` on every `treeIP` solution. -/
theorem erratum_treeIP_unguarded_empty_colorSet :
    let D : Fin 2 → ℕ := ![1, 1]
    let F : Fin 2 → ℕ := ![1, 1]
    IsTreeDFRealizable D F ∧
    (treeIP D F 1).IsFeasible ∧
    ∀ x : TreeIPVar 1 → ℤ, (treeIP D F 1).SatisfiedBy x →
      ¬ ((0 : ℤ) ≤
        2 * (∑ p : BoundedPartition 1,
          (min 1 (∑ j ∈ (Finset.Icc 1 1).filter (fun j ↦ s(p.1.degree, j) ∈ (∅ : Finset (Sym2 ℕ))),
            p.1.count j) : ℤ) * x (.part p)) - 2) := by
  dsimp only
  set D : Fin 2 → ℕ := ![1, 1]
  set F : Fin 2 → ℕ := ![1, 1]
  have htree : IsTreeDFRealizable D F := by
    simp only [isTreeDFRealizable_iff, isSimpleDFRealization_iff]
    refine ⟨SimpleGraph.pathGraph 2, SimpleGraph.isTree_pathGraph.mpr (by decide), fun v ↦ ?_,
      fun v ↦ ?_⟩
    · rw [(SimpleGraph.pathGraph 2).ncard_neighborSet v,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      fin_cases v <;> decide
    · rw [simpleNeighborDegSum_eq_sum_degree]
      fin_cases v <;> decide
  have hD2 : (![1, 1] : Fin 2 → ℕ) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
  have hsat : (treeIP D F 1).SatisfiedBy (onesWitness 2 1) := by
    rw [treeIP_satisfiedBy_iff]
    refine ⟨by simpa [D, F, hD2] using forestIP_ones_sat (n := 2) (k := 1) (by decide) rfl, ?_⟩
    rw [sum_boundedPartition_one]; simp [onesWitness, bp1]
  refine ⟨htree, feasible_of_sat hsat, fun y _ ↦ ?_⟩
  simp

private lemma p3_isCaterpillarDFRealizable :
    IsCaterpillarDFRealizable (![1, 2, 1] : Fin 3 → ℕ) (![2, 2, 2] : Fin 3 → ℕ) := by
  simp only [isCaterpillarDFRealizable_iff, isSimpleDFRealization_iff]
  refine ⟨SimpleGraph.pathGraph 3, SimpleGraph.isCaterpillar_pathGraph (by decide),
    fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [(SimpleGraph.pathGraph 3).ncard_neighborSet v,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases v <;> decide
  · rw [simpleNeighborDegSum_eq_sum_degree]
    fin_cases v <;> decide

private lemma p3_isTreeDFRealizable :
    IsTreeDFRealizable (![1, 2, 1] : Fin 3 → ℕ) (![2, 2, 2] : Fin 3 → ℕ) := by
  obtain ⟨G, hcat, hDF⟩ := isCaterpillarDFRealizable_iff.mp p3_isCaterpillarDFRealizable
  exact isTreeDFRealizable_iff.mpr ⟨G, hcat.isTree, hDF⟩

private def p3Witness : TreeIPVar 2 → ℤ
  | .part p => if p = bp2_2 then 2 else if p = bp2_11 then 1 else 0
  | .parity _ => 0
  | .colorSub I _ => if s(1, 2) ∈ I then 0 else 1

private lemma multiChromaticDeg_subset_2 {I : Finset (Sym2 ℕ)} (hI : I ⊆ colorSet 2)
    (s : StubStar) :
    multiChromaticDeg I s =
      (if s(1, 1) ∈ I then chromaticDeg 1 1 s else 0) +
      (if s(1, 2) ∈ I then chromaticDeg 1 2 s else 0) +
      (if s(2, 2) ∈ I then chromaticDeg 2 2 s else 0) := by
  rw [multiChromaticDeg_def, ← Finset.inter_eq_right.mpr hI, ← Finset.filter_mem_eq_inter,
    Finset.sum_filter, ← image_orderedColorPairs_eq_colorSet,
    Finset.sum_image (injOn_orderedColorPairs 2), orderedColorPairs_2,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1, 2) ≠ (2, 2))]
  simp [add_assoc]

private lemma treeIP_p3_sat_witness :
    (treeIP (![1, 2, 1] : Fin 3 → ℕ) (![2, 2, 2] : Fin 3 → ℕ) 2).SatisfiedBy p3Witness := by
  have h2ne11 : bp2_2 ≠ bp2_11 := fun h ↦ by
    have := congrArg (fun p : BoundedPartition 2 ↦ p.1.degree) h
    simp [bp2_2, bp2_11] at this
  have hsum_bp2 : ∀ f : BoundedPartition 2 → ℤ,
      (∑ p : BoundedPartition 2, f p * p3Witness (.part p)) = f bp2_2 * 2 + f bp2_11 * 1 :=
    fun f ↦ by
      refine (sum_pair_support_eq bp2_2 bp2_11 h2ne11 (fun p ↦ f p * p3Witness (.part p))
        fun p hp2 hp11 ↦ by simp [p3Witness, hp2, hp11]).trans ?_
      simp [p3Witness, h2ne11.symm]
  rw [treeIP_satisfiedBy_iff, forestIP_satisfiedBy_iff]
  refine ⟨⟨fun p ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [p3Witness]; split_ifs <;> norm_num
  · simpa using hsum_bp2 (fun _ ↦ 1)
  · intro df hdf
    rw [Finset.sum_filter]
    have hfx := hsum_bp2 (fun p ↦ if p.1.degree = df.1 ∧ p.1.labelSum = df.2 then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul] at hfx
    rw [hfx, dfPairCount_p3]
    simp only [bp2_2, bp2_11, s2_deg, s2_sum, s11_deg, s11_sum]
    split_ifs <;> omega
  · intro i hi j hj hij
    rw [Finset.mem_Icc] at hi hj
    obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 2 := by omega
    rw [Finset.sum_filter, Finset.sum_filter]
    have h1 := hsum_bp2 (fun p ↦ if p.1.degree = 1 then (p.1.count 2 : ℤ) else 0)
    have h2 := hsum_bp2 (fun p ↦ if p.1.degree = 2 then (p.1.count 1 : ℤ) else 0)
    simp only [ite_mul, zero_mul] at h1 h2
    rw [h1, h2]
    simp [bp2_2, bp2_11]
  · intro i
    rw [Finset.sum_filter]
    have h1 := hsum_bp2 (fun p ↦ if p.1.degree = i.1 + 1 then (p.1.count (i.1 + 1) : ℤ) else 0)
    simp only [ite_mul, zero_mul] at h1
    rw [h1]
    fin_cases i <;> simp [p3Witness, bp2_2, bp2_11]
  · intro I hI
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hs_deg : ∀ i j : ℕ,
        (∑ p : BoundedPartition 2 with p.1.degree = i, (p.1.count j : ℤ) * p3Witness (.part p)) =
          (if 1 = i then (s2.count j : ℤ) * 2 else 0) +
          (if 2 = i then (s11.count j : ℤ) * 1 else 0) := fun i j ↦ by
      rw [Finset.sum_filter]
      have h1 := hsum_bp2 (fun p ↦ if p.1.degree = i then (p.1.count j : ℤ) else 0)
      simp only [ite_mul, zero_mul] at h1
      simpa [bp2_2, bp2_11] using h1
    refine ⟨by dsimp only [p3Witness]; split_ifs <;> norm_num,
      by dsimp only [p3Witness]; split_ifs <;> norm_num, ?_, ?_⟩
    · rw [hsum_bp2 (fun p ↦ (min 1 (multiChromaticDeg I p.1) : ℤ))]
      by_cases h12 : s(1, 2) ∈ I <;>
        simp [h12, multiChromaticDeg_subset_2 hI, bp2_2, bp2_11, chromaticDeg_def, p3Witness]
    · have hlhs_q : (∑ q ∈ (orderedColorPairs 2).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
          ((∑ p : BoundedPartition 2 with p.1.degree = q.1,
              (p.1.count q.2 : ℤ) * p3Witness (.part p)) +
           (∑ p : BoundedPartition 2 with p.1.degree = q.2,
              (p.1.count q.1 : ℤ) * p3Witness (.part p)))) =
          if s(1, 2) ∈ I then 4 else 0 := by
        rw [Finset.sum_filter, orderedColorPairs_2, Finset.sum_insert (by decide),
          Finset.sum_pair (by decide : (1, 2) ≠ (2, 2))]
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, hs_deg, s2_count, s11_count]
        by_cases h12 : s(1, 2) ∈ I <;> simp [h12]
      have hlhs_i : (∑ i ∈ (Finset.Icc 1 2).filter (fun i ↦ s(i, i) ∈ I),
          ∑ p : BoundedPartition 2 with p.1.degree = i,
            (p.1.count i : ℤ) * p3Witness (.part p)) = 0 := by
        rw [Finset.sum_filter, hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
        simp [hs_deg]
      have hrhs_s := hsum_bp2 (fun p ↦
        (min 1 (∑ j ∈ (Finset.Icc 1 2).filter (fun j ↦ s(p.1.degree, j) ∈ I), p.1.count j) : ℤ))
      rw [hlhs_q, hlhs_i, hrhs_s, hIcc2]
      rw [Finset.sum_filter, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      have hsym : s(2, 1) = s(1, 2) := Sym2.eq_swap
      by_cases h12 : s(1, 2) ∈ I <;> simp [h12, hsym, p3Witness, bp2_2, bp2_11]
  · rw [hsum_bp2 (fun p ↦ (p.1.degree : ℤ))]
    simp [bp2_2, bp2_11]

/-- **Erratum 7b (nonempty inactive subset, `main.tex:680-688`)**: on `P₃` (`D = ![1, 2, 1]`,
`F = ![2, 2, 2]`), which is tree-realizable and `treeIP`-feasible, even a nonempty unused color
subset `I = {s(1, 1)}` yields `LHS = 0` while the unguarded RHS `2 * supp(D_I) - 2` evaluates
to `-2 < 0` on every `treeIP` solution. -/
theorem erratum_treeIP_unguarded_inactive_colorSet :
    let D : Fin 3 → ℕ := ![1, 2, 1]
    let F : Fin 3 → ℕ := ![2, 2, 2]
    let I : Finset (Sym2 ℕ) := {s(1, 1)}
    IsTreeDFRealizable D F ∧
    (treeIP D F 2).IsFeasible ∧
    ∀ x : TreeIPVar 2 → ℤ, (treeIP D F 2).SatisfiedBy x →
      ¬ ((0 : ℤ) ≤
        2 * (∑ p : BoundedPartition 2,
          (min 1 (∑ j ∈ (Finset.Icc 1 2).filter (fun j ↦ s(p.1.degree, j) ∈ I),
            p.1.count j) : ℤ) * x (.part p)) - 2) := by
  dsimp only
  set D : Fin 3 → ℕ := ![1, 2, 1]
  set F : Fin 3 → ℕ := ![2, 2, 2]
  set I : Finset (Sym2 ℕ) := {s(1, 1)}
  refine ⟨p3_isTreeDFRealizable, feasible_of_sat treeIP_p3_sat_witness, fun x hx ↦ ?_⟩
  rw [treeIP_satisfiedBy_iff] at hx
  obtain ⟨_, _, hxother⟩ := p3_x_part_classification x hx.1
  have h2ne11 : bp2_2 ≠ bp2_11 := fun h ↦ by
    have := congrArg (fun p : BoundedPartition 2 ↦ p.1.degree) h
    simp [bp2_2, bp2_11] at this
  have hsum := sum_pair_support_eq bp2_2 bp2_11 h2ne11
    (fun p ↦ (min 1 (∑ j ∈ (Finset.Icc 1 2).filter (fun j ↦ s(p.1.degree, j) ∈ I),
      p.1.count j) : ℤ) * x (.part p))
    (fun p hp2 hp11 ↦ by simp [hxother p hp2 hp11])
  rw [hsum, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_filter,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp [I, bp2_2, bp2_11]

/-- **Erratum 7c (`main.tex:677, 681`, ordered pairs `(h(λ), j) ∈ I`)**: `main.tex:681` sums over
`j` with ordered `(h(λ), j) ∈ I` rather than unordered `s(h(λ), j) ∈ I`. On `P₃` (`D = ![1, 2, 1]`,
`F = ![2, 2, 2]`), with `I_ord = {(1, 2)}`, `IsTreeDFRealizable D F` holds and `treeIP` is
feasible, yet every `treeIP` solution has `x_{{2}} = 2` and `x_{{1,1}} = 1`, giving ordered-pair
LHS `4 > 2` (ordered-pair RHS `2 * 2 - 2 = 2`). -/
theorem erratum_treeIP_ordered_pair_counterexample :
    let D : Fin 3 → ℕ := ![1, 2, 1]
    let F : Fin 3 → ℕ := ![2, 2, 2]
    let I_ord : Finset (ℕ × ℕ) := {(1, 2)}
    IsTreeDFRealizable D F ∧
    (treeIP D F 2).IsFeasible ∧
    ∀ x : TreeIPVar 2 → ℤ, (treeIP D F 2).SatisfiedBy x →
      ¬ ((∑ q ∈ I_ord.filter (fun q ↦ q.1 ≠ q.2),
            ((∑ p : BoundedPartition 2 with p.1.degree = q.1, (p.1.count q.2 : ℤ) * x (.part p)) +
             (∑ p : BoundedPartition 2 with p.1.degree = q.2,
               (p.1.count q.1 : ℤ) * x (.part p)))) ≤
          2 * (∑ p : BoundedPartition 2,
            (min 1 (∑ j ∈ (Finset.Icc 1 2).filter (fun j ↦ (p.1.degree, j) ∈ I_ord),
              p.1.count j) : ℤ) * x (.part p)) - 2) := by
  dsimp only
  set D : Fin 3 → ℕ := ![1, 2, 1]
  set F : Fin 3 → ℕ := ![2, 2, 2]
  set I_ord : Finset (ℕ × ℕ) := {(1, 2)}
  refine ⟨p3_isTreeDFRealizable, feasible_of_sat treeIP_p3_sat_witness, fun x hx ↦ ?_⟩
  rw [treeIP_satisfiedBy_iff] at hx
  obtain ⟨hx2, hx11, hxother⟩ := p3_x_part_classification x hx.1
  have h2ne11 : bp2_2 ≠ bp2_11 := fun h ↦ by
    have := congrArg (fun p : BoundedPartition 2 ↦ p.1.degree) h
    simp [bp2_2, bp2_11] at this
  have hcollapse : ∀ g : BoundedPartition 2 → ℤ,
      (∑ p : BoundedPartition 2, g p * x (.part p)) = g bp2_2 * 2 + g bp2_11 * 1 := fun g ↦ by
    rw [sum_pair_support_eq bp2_2 bp2_11 h2ne11 (fun p ↦ g p * x (.part p))
      (fun p hp2 hp11 ↦ by simp [hxother p hp2 hp11]), hx2, hx11]
  have hlhs_f : I_ord.filter (fun q ↦ q.1 ≠ q.2) = {(1, 2)} := by decide
  rw [hlhs_f, Finset.sum_singleton, Finset.sum_filter, Finset.sum_filter]
  have h1 := hcollapse (fun p ↦ if p.1.degree = 1 then (p.1.count 2 : ℤ) else 0)
  have h2 := hcollapse (fun p ↦ if p.1.degree = 2 then (p.1.count 1 : ℤ) else 0)
  have hr := hcollapse (fun p ↦
    (min 1 (∑ j ∈ (Finset.Icc 1 2).filter (fun j ↦ (p.1.degree, j) ∈ I_ord), p.1.count j) : ℤ))
  simp only [ite_mul, zero_mul] at h1 h2
  rw [h1, h2, hr, show Finset.Icc 1 2 = {1, 2} by decide]
  simp [I_ord, bp2_2, bp2_11]

end TreeIPOmissions

/-! ### 8. Reversed Caterpillar Inequality (`main.tex:696`) -/

section CaterpillarReversedIneq

/-- **Erratum 8a (`main.tex:696`, false non-necessity on `P₃`)**: `main.tex:696` prints the
reversed inequality `∑_{j > 1} N(λ, j) ≤ 2` instead of `∑_{j > 1} N(λ, j) > 2`. On `P₃`
(`D = ![1, 2, 1]`, `F = ![2, 2, 2]`), which is a caterpillar and `caterpillarIP`-feasible, the only
degree-2 partition `{1, 1}` with label sum `2` has `0 ≤ 2` stubs larger than `1`, so forcing
`x_λ = 0` under literal `main.tex:696` makes the system unsatisfiable. -/
theorem erratum_caterpillar_reversed_ineq_p3 :
    let D : Fin 3 → ℕ := ![1, 2, 1]
    let F : Fin 3 → ℕ := ![2, 2, 2]
    IsCaterpillarDFRealizable D F ∧
    (caterpillarIP D F 2).IsFeasible ∧
    ¬ ∃ x : TreeIPVar 2 → ℤ, (treeIP D F 2).SatisfiedBy x ∧
      ∀ p : BoundedPartition 2, 1 < p.1.degree →
        (∑ j ∈ Finset.Icc 2 2, p.1.count j) ≤ 2 → x (.part p) = 0 := by
  dsimp only
  set D : Fin 3 → ℕ := ![1, 2, 1]
  set F : Fin 3 → ℕ := ![2, 2, 2]
  have hfeas : (caterpillarIP D F 2).IsFeasible := by
    refine feasible_of_sat ((caterpillarIP_satisfiedBy_iff D F 2 p3Witness).mpr
      ⟨treeIP_p3_sat_witness, fun p hd hcnt ↦ ?_⟩)
    by_cases hp2 : p = bp2_2
    · subst hp2; simp [bp2_2] at hd
    · by_cases hp11 : p = bp2_11
      · subst hp11; simp [bp2_11] at hcnt
      · simp [p3Witness, hp2, hp11]
  refine ⟨p3_isCaterpillarDFRealizable, hfeas, ?_⟩
  rintro ⟨x, hx, hbad⟩
  rw [treeIP_satisfiedBy_iff] at hx
  obtain ⟨_, hx11, _⟩ := p3_x_part_classification x hx.1
  have h0 := hbad bp2_11 (by simp [bp2_11]) (by simp [bp2_11])
  omega

private lemma dfPairCount_claw (d f : ℕ) :
    dfPairCount (![3, 2, 2, 2, 1, 1, 1] : Fin 7 → ℕ)
      (![6, 4, 4, 4, 2, 2, 2] : Fin 7 → ℕ) d f =
      (if d = 3 ∧ f = 6 then 1 else 0) + (if d = 2 ∧ f = 4 then 3 else 0) +
        (if d = 1 ∧ f = 2 then 3 else 0) := by
  rw [dfPairCount_def, Finset.card_filter, Fin.sum_univ_seven]
  change (if 3 = d ∧ 6 = f then 1 else 0) + (if 2 = d ∧ 4 = f then 1 else 0) +
      (if 2 = d ∧ 4 = f then 1 else 0) + (if 2 = d ∧ 4 = f then 1 else 0) +
      (if 1 = d ∧ 2 = f then 1 else 0) + (if 1 = d ∧ 2 = f then 1 else 0) +
      (if 1 = d ∧ 2 = f then 1 else 0) = _
  have h36 : (3 = d ∧ 6 = f) ↔ (d = 3 ∧ f = 6) := by rw [eq_comm (a := d), eq_comm (a := f)]
  have h24 : (2 = d ∧ 4 = f) ↔ (d = 2 ∧ f = 4) := by rw [eq_comm (a := d), eq_comm (a := f)]
  have h12 : (1 = d ∧ 2 = f) ↔ (d = 1 ∧ f = 2) := by rw [eq_comm (a := d), eq_comm (a := f)]
  simp only [h36, h24, h12]
  split_ifs <;> omega

private def clawWitness : TreeIPVar 3 → ℤ
  | .part p => if p = bp3_222 then 1 else if p = bp3_31 then 3 else if p = bp3_2 then 3 else 0
  | .parity _ => 0
  | .colorSub I _ => if s(1, 2) ∈ I ∨ s(2, 3) ∈ I then 0 else 1

private lemma multiChromaticDeg_subset_3 {I : Finset (Sym2 ℕ)} (hI : I ⊆ colorSet 3)
    (s : StubStar) :
    multiChromaticDeg I s =
      (if s(1, 1) ∈ I then chromaticDeg 1 1 s else 0) +
      (if s(1, 2) ∈ I then chromaticDeg 1 2 s else 0) +
      (if s(1, 3) ∈ I then chromaticDeg 1 3 s else 0) +
      (if s(2, 2) ∈ I then chromaticDeg 2 2 s else 0) +
      (if s(2, 3) ∈ I then chromaticDeg 2 3 s else 0) +
      (if s(3, 3) ∈ I then chromaticDeg 3 3 s else 0) := by
  rw [multiChromaticDeg_def, ← Finset.inter_eq_right.mpr hI, ← Finset.filter_mem_eq_inter,
    Finset.sum_filter, ← image_orderedColorPairs_eq_colorSet,
    Finset.sum_image (injOn_orderedColorPairs 3), orderedColorPairs_3,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2, 3) ≠ (3, 3))]
  simp [add_assoc]

/-- **Erratum 8b (`main.tex:696`, false sufficiency on `S(K_{1,3})`)**: on the 7-vertex subdivided
claw `S(K_{1,3})` (`D = ![3, 2, 2, 2, 1, 1, 1]`, `F = ![6, 4, 4, 4, 2, 2, 2]`), `(D, F)` is
tree-realizable but not caterpillar-realizable; the subdivided-claw ensemble `{2, 2, 2} ↦ 1`,
`{3, 1} ↦ 3`, `{2} ↦ 3` satisfies `treeIP` with `x_{{2,2,2}} = 1`, where `{2, 2, 2}` has
`∑_{j ∈ [2, 3]} N(λ, j) = 3 > 2` (so literal `main.tex:696` fails to forbid `{2, 2, 2}`), whereas
the repaired `caterpillarIP` zeroes out `{2, 2, 2}` and is infeasible. -/
theorem erratum_caterpillar_reversed_ineq_subdivided_claw :
    let D : Fin 7 → ℕ := ![3, 2, 2, 2, 1, 1, 1]
    let F : Fin 7 → ℕ := ![6, 4, 4, 4, 2, 2, 2]
    IsTreeDFRealizable D F ∧
    ¬ IsCaterpillarDFRealizable D F ∧
    (∃ x : TreeIPVar 3 → ℤ, (treeIP D F 3).SatisfiedBy x ∧
      ∃ p : BoundedPartition 3, p.1.labels = {2, 2, 2} ∧ x (.part p) = 1 ∧
        ¬ ((∑ j ∈ Finset.Icc 2 3, p.1.count j) ≤ 2) ∧
        2 < ∑ j ∈ Finset.Icc 2 3, p.1.count j) ∧
    ¬ (caterpillarIP D F 3).IsFeasible := by
  dsimp only
  set D : Fin 7 → ℕ := ![3, 2, 2, 2, 1, 1, 1]
  set F : Fin 7 → ℕ := ![6, 4, 4, 4, 2, 2, 2]
  have htree : IsTreeDFRealizable D F := by
    simp only [isTreeDFRealizable_iff, isSimpleDFRealization_iff]
    refine ⟨SimpleGraph.subdividedClaw, SimpleGraph.isTree_subdividedClaw, fun v ↦ ?_,
      fun v ↦ ?_⟩
    · rw [SimpleGraph.subdividedClaw.ncard_neighborSet v,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      fin_cases v <;> decide
    · rw [simpleNeighborDegSum_eq_sum_degree]
      fin_cases v <;> decide
  have hnot_cat : ¬ IsCaterpillarDFRealizable D F := by
    classical
    simp only [isCaterpillarDFRealizable_iff, isSimpleDFRealization_iff]
    rintro ⟨G, hcat, hD, hF⟩
    have hdeg0 : (G.neighborFinset (0 : Fin 7)).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, ← G.ncard_neighborSet 0]; exact hD 0
    have hsum0 : ∑ w ∈ G.neighborFinset (0 : Fin 7), G.degree w = 6 := by
      rw [← simpleNeighborDegSum_eq_sum_degree]; exact hF 0
    have hle2 : ∀ w ∈ G.neighborFinset (0 : Fin 7), G.degree w ≤ 2 := fun w hw ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hw0 : w ≠ 0 := (G.ne_of_adj hw).symm
      rw [← G.ncard_neighborSet w, hD w]
      fin_cases w <;> simp_all [D]
    have heq2 : ∀ w ∈ G.neighborFinset (0 : Fin 7), G.degree w = 2 := fun w hw ↦ by
      by_contra hne
      have hw1 : G.degree w ≤ 1 := by have := hle2 w hw; omega
      have hsplit := Finset.add_sum_erase (G.neighborFinset (0 : Fin 7)) (fun u ↦ G.degree u) hw
      have hrest : ∑ u ∈ (G.neighborFinset (0 : Fin 7)).erase w, G.degree u ≤
          ∑ _u ∈ (G.neighborFinset (0 : Fin 7)).erase w, 2 :=
        Finset.sum_le_sum fun u hu ↦ hle2 u (Finset.mem_erase.mp hu).2
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hw, hdeg0] at hrest
      omega
    obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, h13, h23⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (G.neighborFinset (0 : Fin 7)).card)
    have hnt : ∀ u ∈ G.neighborFinset (0 : Fin 7), (G.neighborSet u).Nontrivial := fun u hu ↦
      SimpleGraph.isNonLeaf_iff_two_le_degree.mpr (by rw [heq2 u hu])
    have hnt₁ := hnt u₁ hu₁
    have hnt₂ := hnt u₂ hu₂
    have hnt₃ := hnt u₃ hu₃
    rw [SimpleGraph.mem_neighborFinset] at hu₁ hu₂ hu₃
    rcases hcat.isCaterpillarForest.2 0 u₁ u₂ u₃ hu₁ hu₂ hu₃ hnt₁ hnt₂ hnt₃ with h | h | h
    · exact h12 h
    · exact h13 h
    · exact h23 h
  have h222_31 : bp3_222 ≠ bp3_31 := fun h ↦ by
    have := congrArg (fun p : BoundedPartition 3 ↦ p.1.degree) h; simp [bp3_222, bp3_31] at this
  have h222_2 : bp3_222 ≠ bp3_2 := fun h ↦ by
    have := congrArg (fun p : BoundedPartition 3 ↦ p.1.degree) h; simp [bp3_222, bp3_2] at this
  have h31_2 : bp3_31 ≠ bp3_2 := fun h ↦ by
    have := congrArg (fun p : BoundedPartition 3 ↦ p.1.degree) h; simp [bp3_31, bp3_2] at this
  have hsum_bp3 : ∀ f : BoundedPartition 3 → ℤ,
      (∑ p : BoundedPartition 3, f p * clawWitness (.part p)) =
        f bp3_222 * 1 + f bp3_31 * 3 + f bp3_2 * 3 := fun f ↦ by
    rw [sum_triple_support_eq bp3_222 bp3_31 bp3_2 h222_31 h222_2 h31_2
      (fun p ↦ f p * clawWitness (.part p)) (fun p h1 h2 h3 ↦ by simp [clawWitness, h1, h2, h3])]
    simp [clawWitness, h222_31.symm, h222_2.symm, h31_2.symm]
  have hsat : (treeIP D F 3).SatisfiedBy clawWitness := by
    rw [treeIP_satisfiedBy_iff, forestIP_satisfiedBy_iff]
    refine ⟨⟨fun p ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only [clawWitness]; split_ifs <;> norm_num
    · simpa using hsum_bp3 (fun _ ↦ 1)
    · intro df hdf
      rw [Finset.sum_filter]
      have hfx := hsum_bp3 (fun p ↦ if p.1.degree = df.1 ∧ p.1.labelSum = df.2 then 1 else 0)
      simp only [ite_mul, one_mul, zero_mul] at hfx
      rw [hfx, dfPairCount_claw]
      simp only [bp3_222, bp3_31, bp3_2, s222_deg, s222_sum, s31_deg, s31_sum, s2_deg, s2_sum]
      split_ifs <;> omega
    · intro i hi j hj hij
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      rw [Finset.sum_filter, Finset.sum_filter]
      have h1 := hsum_bp3 (fun p ↦ if p.1.degree = i then (p.1.count j : ℤ) else 0)
      have h2 := hsum_bp3 (fun p ↦ if p.1.degree = j then (p.1.count i : ℤ) else 0)
      simp only [ite_mul, zero_mul] at h1 h2
      rw [h1, h2]
      interval_cases i <;> interval_cases j <;> simp [bp3_222, bp3_31, bp3_2] at *
    · intro i
      rw [Finset.sum_filter]
      have h1 := hsum_bp3 (fun p ↦ if p.1.degree = i.1 + 1 then (p.1.count (i.1 + 1) : ℤ) else 0)
      simp only [ite_mul, zero_mul] at h1
      rw [h1]
      fin_cases i <;> simp [clawWitness, bp3_222, bp3_31, bp3_2]
    · intro I hI
      have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
      have hs_deg : ∀ i j : ℕ,
          (∑ p : BoundedPartition 3 with p.1.degree = i,
              (p.1.count j : ℤ) * clawWitness (.part p)) =
            (if 3 = i then (s222.count j : ℤ) * 1 else 0) +
            (if 2 = i then (s31.count j : ℤ) * 3 else 0) +
            (if 1 = i then (s2.count j : ℤ) * 3 else 0) := fun i j ↦ by
        rw [Finset.sum_filter]
        have h1 := hsum_bp3 (fun p ↦ if p.1.degree = i then (p.1.count j : ℤ) else 0)
        simp only [ite_mul, zero_mul] at h1
        simpa [bp3_222, bp3_31, bp3_2] using h1
      refine ⟨by dsimp only [clawWitness]; split_ifs <;> norm_num,
        by dsimp only [clawWitness]; split_ifs <;> norm_num, ?_, ?_⟩
      · rw [hsum_bp3 (fun p ↦ (min 1 (multiChromaticDeg I p.1) : ℤ))]
        by_cases h12 : s(1, 2) ∈ I <;> by_cases h23 : s(2, 3) ∈ I <;>
          simp [h12, h23, multiChromaticDeg_subset_3 hI, bp3_222, bp3_31, bp3_2,
            chromaticDeg_def, clawWitness]
      · have hlhs_q : (∑ q ∈ (orderedColorPairs 3).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
            ((∑ p : BoundedPartition 3 with p.1.degree = q.1,
                (p.1.count q.2 : ℤ) * clawWitness (.part p)) +
             (∑ p : BoundedPartition 3 with p.1.degree = q.2,
                (p.1.count q.1 : ℤ) * clawWitness (.part p)))) =
            (if s(1, 2) ∈ I then 6 else 0) + (if s(2, 3) ∈ I then 6 else 0) := by
          rw [Finset.sum_filter, orderedColorPairs_3, Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2, 3) ≠ (3, 3))]
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, hs_deg,
            s222_count, s31_count, s2_count]
          by_cases h12 : s(1, 2) ∈ I <;> by_cases h23 : s(2, 3) ∈ I <;>
            simp [h12, h23]
        have hlhs_i : (∑ i ∈ (Finset.Icc 1 3).filter (fun i ↦ s(i, i) ∈ I),
            ∑ p : BoundedPartition 3 with p.1.degree = i,
              (p.1.count i : ℤ) * clawWitness (.part p)) = 0 := by
          rw [Finset.sum_filter, hIcc3, Finset.sum_insert (by decide),
            Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
          simp [hs_deg]
        have hrhs_s := hsum_bp3 (fun p ↦ (min 1 (∑ j ∈ (Finset.Icc 1 3).filter
          (fun j ↦ s(p.1.degree, j) ∈ I), p.1.count j) : ℤ))
        rw [hlhs_q, hlhs_i, hrhs_s, hIcc3]
        simp only [Finset.sum_filter,
          Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
          Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
        have hsym12 : s(2, 1) = s(1, 2) := Sym2.eq_swap
        have hsym23 : s(3, 2) = s(2, 3) := Sym2.eq_swap
        by_cases h12 : s(1, 2) ∈ I <;> by_cases h23 : s(2, 3) ∈ I <;>
          simp [h12, h23, hsym12, hsym23, clawWitness, bp3_222, bp3_31, bp3_2]
    · rw [hsum_bp3 (fun p ↦ (p.1.degree : ℤ))]
      simp [bp3_222, bp3_31, bp3_2]
  have hcnt222 : ∑ j ∈ Finset.Icc 2 3, bp3_222.1.count j = 3 := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    simp [bp3_222]
  have hnot_cat_ip : ¬ (caterpillarIP D F 3).IsFeasible := by
    rw [IPFeasibilityProblem.isFeasible_iff]
    rintro ⟨y, hy⟩
    have hy' := IPFeasibilityProblem.satisfiedBy_iff.mpr hy
    rw [caterpillarIP_satisfiedBy_iff, treeIP_satisfiedBy_iff, forestIP_satisfiedBy_iff] at hy'
    obtain ⟨⟨⟨hnn, _, hbox, _, hpar, _⟩, _⟩, hcat0⟩ := hy'
    have hdeg3_other : ∀ p : BoundedPartition 3, p.1.degree = 3 →
        p ≠ bp3_222 → p ≠ bp3_321 → y (.part p) = 0 := by
      intro p hpdeg hp222 hp321
      have hne6 : p.1.labelSum ≠ 6 := fun h6 ↦
        (eq_bp3_222_or_bp3_321_of_deg_labelSum hpdeg h6).elim hp222 hp321
      have hf1 : 1 ≤ p.1.labelSum := (p.2.1).trans p.1.degree_le_labelSum
      have hf2 : p.1.labelSum ≤ 9 := by
        have hs : p.1.labelSum ≤ p.1.degree * 3 := by
          simpa [StubStar.labelSum_def, StubStar.degree_def] using
            Multiset.sum_le_card_nsmul p.1.labels 3 p.2.2.2
        omega
      have hb := hbox (3, p.1.labelSum)
        (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨hf1, hf2⟩⟩)
      rw [dfPairCount_claw] at hb
      have h0 : ∑ q : BoundedPartition 3 with q.1.degree = 3 ∧ q.1.labelSum = p.1.labelSum,
          y (.part q) = 0 := by
        rw [hb]; split_ifs at * <;> omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hnn q).mp h0 p
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpdeg, rfl⟩)
    have h222_zero : y (.part bp3_222) = 0 :=
      hcat0 bp3_222 (by simp [bp3_222]) (by rw [hcnt222]; decide)
    have h321_eq_one : y (.part bp3_321) = 1 := by
      have hb := hbox (3, 6) (by decide)
      rw [dfPairCount_claw] at hb
      have heq : (∑ p : BoundedPartition 3 with p.1.degree = 3 ∧ p.1.labelSum = 6,
          y (.part p)) = y (.part bp3_321) := by
        refine Finset.sum_eq_single bp3_321 (fun p hp hpne ↦ ?_) (fun hnot ↦ ?_)
        · rw [Finset.mem_filter] at hp
          rcases eq_bp3_222_or_bp3_321_of_deg_labelSum hp.2.1 hp.2.2 with rfl | rfl
          · exact h222_zero
          · exact absurd rfl hpne
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [bp3_321]⟩) hnot
      rw [heq] at hb; simpa using hb
    have hpar3 := hpar ⟨2, by omega⟩
    dsimp only at hpar3
    have hpar_lhs : (∑ p : BoundedPartition 3 with p.1.degree = 3,
        (p.1.count 3 : ℤ) * y (.part p)) = 1 := by
      rw [Finset.sum_eq_single bp3_321]
      · rw [h321_eq_one]; simp [bp3_321]
      · intro p hp hpne
        rw [Finset.mem_filter] at hp
        by_cases hp222 : p = bp3_222
        · subst hp222; simp [h222_zero]
        · rw [hdeg3_other p hp.2 hp222 hpne, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [bp3_321]⟩) hnot
    rw [hpar_lhs] at hpar3
    omega
  refine ⟨htree, hnot_cat, ⟨clawWitness, hsat, bp3_222, rfl, by simp [clawWitness], by omega,
    by omega⟩, hnot_cat_ip⟩

end CaterpillarReversedIneq

end Papers.arxiv_2109_12993

module

/- Source paper attribution (adapted work):
Authors: Santanu Mandal and Ranjit Mehatari
Title: "On the Seidel spectrum of threshold graphs"
Source: arXiv:2101.03364 (v1), https://arxiv.org/abs/2101.03364
Copyright (c) 2021 Santanu Mandal and Ranjit Mehatari (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors is implied. -/

public import Papers.arxiv_2101_03364.QuotientSpectrum

/-!
# Threshold Graphs with Few Distinct Seidel Eigenvalues

Formalization of Section 4 (excluding the nonexistence of `3` distinct eigenvalues in
`NoThreeEigenvalues.lean`) of Santanu Mandal and Ranjit Mehatari,
*On the Seidel spectrum of threshold graphs* (`arXiv:2101.03364v1`):

1. **Exact distinct Seidel eigenvalue count & `2k ≤ |spec(S)| ≤ 2k + 2`**:
   - `Papers.arxiv_2101_03364.card_seidelDistinctEigenvalues_blockBinaryString`,
     `Papers.arxiv_2101_03364.two_mul_le_card_seidelDistinctEigenvalues_blockBinaryString`,
     `Papers.arxiv_2101_03364.card_seidelDistinctEigenvalues_blockBinaryString_le`,
     `Papers.arxiv_2101_03364.exists_two_mul_le_card_seidelDistinctEigenvalues_le_add_two`.
2. **Characterization of `2` distinct Seidel eigenvalues (`K_n` and `K_{1, n-1}`)**:
   - `Papers.arxiv_2101_03364.starGraphIso`,
     `Papers.arxiv_2101_03364.starGraphIso_apply`,
     `Papers.arxiv_2101_03364.theorem_4_1_two_distinct_eigenvalues`,
     `Papers.arxiv_2101_03364.theorem_4_1_two_distinct_eigenvalues_star_last`.
3. **Repaired characterization of `4` distinct Seidel eigenvalues and counterexample on `01011`**:
   - `Papers.arxiv_2101_03364.charpoly_seidelQuotientMatrix_one_t1_s2_one`,
     `Papers.arxiv_2101_03364.seidelSpectrumMultiset_one_t1_s2_one`,
     `Papers.arxiv_2101_03364.theorem_4_3_four_distinct_eigenvalues`,
     `Papers.arxiv_2101_03364.theorem_4_3_printed_counterexample`.
4. **Repaired characterization of `5` distinct Seidel eigenvalues and counterexample on `01011`**:
   - `Papers.arxiv_2101_03364.theorem_4_4_five_distinct_eigenvalues`,
     `Papers.arxiv_2101_03364.theorem_4_4_printed_counterexample`.

## Main declarations

- `Papers.arxiv_2101_03364.card_seidelDistinctEigenvalues_blockBinaryString`,
  `Papers.arxiv_2101_03364.two_mul_le_card_seidelDistinctEigenvalues_blockBinaryString`,
  `Papers.arxiv_2101_03364.card_seidelDistinctEigenvalues_blockBinaryString_le`,
  `Papers.arxiv_2101_03364.exists_two_mul_le_card_seidelDistinctEigenvalues_le_add_two`
- `Papers.arxiv_2101_03364.starGraphIso`,
  `Papers.arxiv_2101_03364.theorem_4_1_two_distinct_eigenvalues`,
  `Papers.arxiv_2101_03364.theorem_4_1_two_distinct_eigenvalues_star_last`
- `Papers.arxiv_2101_03364.charpoly_seidelQuotientMatrix_one_t1_s2_one`,
  `Papers.arxiv_2101_03364.seidelSpectrumMultiset_one_t1_s2_one`,
  `Papers.arxiv_2101_03364.theorem_4_3_four_distinct_eigenvalues`,
  `Papers.arxiv_2101_03364.theorem_4_3_printed_counterexample`
- `Papers.arxiv_2101_03364.theorem_4_4_five_distinct_eigenvalues`,
  `Papers.arxiv_2101_03364.theorem_4_4_printed_counterexample`

## Source correspondence

From `Seidel_Threshold_21_01_09_RM.tex`, Section 4 (lines 601–654):
- Lines 607–620: `theorem_4_1_two_distinct_eigenvalues`,
  `theorem_4_1_two_distinct_eigenvalues_star_last`.
- Line 621: `card_seidelDistinctEigenvalues_blockBinaryString`,
  `two_mul_le_card_seidelDistinctEigenvalues_blockBinaryString`,
  `card_seidelDistinctEigenvalues_blockBinaryString_le`,
  `exists_two_mul_le_card_seidelDistinctEigenvalues_le_add_two`.
- Lines 627–641: `charpoly_seidelQuotientMatrix_one_t1_s2_one`,
  `seidelSpectrumMultiset_one_t1_s2_one`, `theorem_4_3_four_distinct_eigenvalues`,
  `theorem_4_3_printed_counterexample`.
- Lines 645–653: `theorem_4_4_five_distinct_eigenvalues`, `theorem_4_4_printed_counterexample`.

## Formalization notes

- Section 4 inherits the paper's standing scope of connected threshold graphs on `n ≥ 2` vertices
  for the classifications of `2`, `4`, or `5` distinct Seidel eigenvalues; the unconditional
  nonexistence of `3` distinct Seidel eigenvalues is formalized in `NoThreeEigenvalues.lean`.
- In Section 4 (lines 627–641), the `4`-eigenvalue classification prints only
  `0 1^{t_1} 0^{s_2} 1` and `0^{s_1} 1^{t_1}` (`s_1 > 1, t_1 > 1`), assuming in Case II that
  `S` cannot avoid `±1` outside `Q_S` unless `s_1 = 1 = t_2`. In fact, `0 1^{t_1} 0 1^{t_2}`
  (`t_1 ≥ 1, t_2 > 1`) has `∑ s_i = 2` (so `-1` occurs outside `Q_S` zero times and is not in
  `Q_S`), and `0^{s_1} 1 0^{s_2} 1` (`s_1 > 1, s_2 ≥ 1`) has `∑ t_i = 2`, giving `4` distinct
  eigenvalues in both families (`theorem_4_3_four_distinct_eigenvalues`,
  `theorem_4_3_printed_counterexample` on `01011`).
- In Section 4 (lines 645–653), the `5`-eigenvalue classification prints
  `0 1^{t_1} 0^{s_2} 1^{t_2}` (`t_2 > 1`) and `0^{s_1} 1^{t_1} 0^{s_2} 1` (`s_1 > 1`) without
  requiring `s_2 > 1` in the first family or `t_1 > 1` in the second; when `s_2 = 1` or
  `t_1 = 1` respectively, the distinct eigenvalue count drops to `4`
  (`theorem_4_4_five_distinct_eigenvalues`, `theorem_4_4_printed_counterexample` on `01011`).
-/

public section

namespace Papers.arxiv_2101_03364

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Distinct Seidel Eigenvalue Count and Bounds -/

section DistinctEigenvalueCount

private lemma card_union_replicate (S : Finset ℝ) (a : ℝ) (n : ℕ) :
    (S ∪ (Multiset.replicate n a).toFinset).card =
      S.card + (if a ∉ S ∧ 0 < n then 1 else 0) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hrep : (Multiset.replicate n a).toFinset = {a} := by ext x; simp [hn]
    rw [hrep, Finset.union_singleton]
    by_cases ha : a ∈ S <;> [simp [Finset.insert_eq_of_mem ha, ha];
      simp [Finset.card_insert_of_notMem ha, ha, hpos]]

/-- Exact formula for the number of distinct real Seidel eigenvalues of
`creationThresholdGraph (blockBinaryString s t)` when `1 ≤ k`, `∀ i, 1 ≤ s i`, and
`∀ i, 1 ≤ t i`. -/
theorem card_seidelDistinctEigenvalues_blockBinaryString {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t))).card =
      2 * k +
        (if 1 < t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ∧ k < ∑ i : Fin k, s i
          then 1 else 0) +
        (if 1 < s ⟨0, hk⟩ ∧ k < ∑ i : Fin k, t i then 1 else 0) := by
  rw [seidelDistinctEigenvalues_def, seidelSpectrumMultiset_blockBinaryString hs ht,
    Multiset.toFinset_add, Multiset.toFinset_add]
  set S₀ := (seidelQuotientMatrix s t).charpoly.roots.toFinset
  set ns := (∑ i : Fin k, s i) - k; set nt := (∑ i : Fin k, t i) - k
  have hmem (x : ℝ) : x ∈ S₀ ↔ (seidelQuotientMatrix s t).charpoly.IsRoot x := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
  have hmem1 : (1 : ℝ) ∈ S₀ ∪ (Multiset.replicate ns (-1)).toFinset ↔ (1 : ℝ) ∈ S₀ := by
    by_cases h0 : ns = 0 <;> [simp [h0]; (simp [h0]; norm_num)]
  rw [card_union_replicate]; simp only [hmem1]
  rw [card_union_replicate, card_toFinset_roots_seidelQuotientMatrix hs ht]
  have hsum_s : k ≤ ∑ i : Fin k, s i :=
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, s i := Finset.sum_le_sum fun i _ ↦ hs i
  have hsum_t : k ≤ ∑ i : Fin k, t i :=
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, t i := Finset.sum_le_sum fun i _ ↦ ht i
  have hneg : ((-1 : ℝ) ∉ S₀ ∧ 0 < ns) ↔
      (1 < t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ∧ k < ∑ i : Fin k, s i) := by
    rw [hmem]; refine and_congr ?_ (by omega)
    rcases lt_or_eq_of_le (ht ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) with hlt | heq
    · exact iff_of_true (seidelQuotientMatrix_not_isRoot_neg_one_of_one_lt_last hk hs ht hlt) hlt
    · have hrt : (seidelQuotientMatrix s t).charpoly.IsRoot (-1) := by
        rw [← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← Multiset.count_pos,
          seidelQuotientMatrix_neg_one_simple_of_last_eq_one hk hs ht heq.symm]; omega
      exact iff_of_false (not_not.mpr hrt) (by omega)
  have hpos : ((1 : ℝ) ∉ S₀ ∧ 0 < nt) ↔ (1 < s ⟨0, hk⟩ ∧ k < ∑ i : Fin k, t i) := by
    rw [hmem]; refine and_congr ?_ (by omega)
    rcases lt_or_eq_of_le (hs ⟨0, hk⟩) with hlt | heq
    · exact iff_of_true (seidelQuotientMatrix_not_isRoot_pos_one_of_one_lt_head hk hs ht hlt) hlt
    · have hrt : (seidelQuotientMatrix s t).charpoly.IsRoot 1 := by
        rw [← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← Multiset.count_pos,
          seidelQuotientMatrix_pos_one_simple_of_head_eq_one hk hs ht heq.symm]; omega
      exact iff_of_false (not_not.mpr hrt) (by omega)
  simp only [hneg, hpos]

/-- Lower bound `2 * k ≤ |spec(S)|` on the number of distinct real Seidel eigenvalues of
`creationThresholdGraph (blockBinaryString s t)` (`∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`). -/
theorem two_mul_le_card_seidelDistinctEigenvalues_blockBinaryString {k : ℕ}
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    2 * k ≤ (seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t))).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [card_seidelDistinctEigenvalues_blockBinaryString hk hs ht]; omega

/-- Upper bound `|spec(S)| ≤ 2 * k + 2` on the number of distinct real Seidel eigenvalues of
`creationThresholdGraph (blockBinaryString s t)` (`∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`). -/
theorem card_seidelDistinctEigenvalues_blockBinaryString_le {k : ℕ}
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t))).card ≤
      2 * k + 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hle : (seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t))).card ≤
        (blockBinaryString s t).length := by
      rw [seidelDistinctEigenvalues_def]
      exact (Multiset.toFinset_card_le _).trans_eq
        (by rw [card_seidelSpectrumMultiset, Fintype.card_fin])
    have hlen0 : (blockBinaryString s t).length = 0 := by rw [length_blockBinaryString]; simp
    omega
  · rw [card_seidelDistinctEigenvalues_blockBinaryString hk hs ht]; split_ifs <;> omega

/-- Every finite connected threshold graph on `2 ≤ Fintype.card V` vertices admits a positive
block-run realization `blockBinaryString s t` (`1 ≤ k`) whose distinct Seidel eigenvalue count
lies in `[2 * k, 2 * k + 2]`. -/
theorem exists_two_mul_le_card_seidelDistinctEigenvalues_le_add_two {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (s t : Fin k → ℕ),
      (∀ i, 1 ≤ s i) ∧ (∀ i, 1 ≤ t i) ∧
        Nonempty (G ≃g creationThresholdGraph (blockBinaryString s t)) ∧
        2 * k ≤ (seidelDistinctEigenvalues G).card ∧
        (seidelDistinctEigenvalues G).card ≤ 2 * k + 2 := by
  obtain ⟨k, hk, s, t, hs, ht, ⟨e⟩⟩ := exists_blockBinaryString_of_connected hcard hG hconn
  refine ⟨k, hk, s, t, hs, ht, ⟨e⟩, ?_, ?_⟩
  · rw [seidelDistinctEigenvalues_eq_of_iso e]
    exact two_mul_le_card_seidelDistinctEigenvalues_blockBinaryString hs ht
  · rw [seidelDistinctEigenvalues_eq_of_iso e]
    exact card_seidelDistinctEigenvalues_blockBinaryString_le hs ht

end DistinctEigenvalueCount

/-! ### 2. Classification of Threshold Graphs with Two Distinct Seidel Eigenvalues -/

section TwoDistinctEigenvalues

/-- Explicit graph isomorphism `starGraph r₁ ≃g starGraph r₂` induced by `Equiv.swap r₁ r₂`. -/
def starGraphIso {V : Type*} [DecidableEq V] (r₁ r₂ : V) : starGraph r₁ ≃g starGraph r₂ where
  toEquiv := Equiv.swap r₁ r₂
  map_rel_iff' {u v} := by
    have hsw (x : V) : Equiv.swap r₁ r₂ x = r₂ ↔ x = r₁ := by
      have hinj := (Equiv.swap r₁ r₂).injective
      calc Equiv.swap r₁ r₂ x = r₂ ↔ Equiv.swap r₁ r₂ x = Equiv.swap r₁ r₂ r₁ := by simp
        _ ↔ x = r₁ := hinj.eq_iff
    simp only [starGraph_adj, ne_eq, (Equiv.swap r₁ r₂).injective.ne_iff, hsw]

/-- Evaluation of `Papers.arxiv_2101_03364.starGraphIso`. -/
@[simp, grind =]
theorem starGraphIso_apply {V : Type*} [DecidableEq V] (r₁ r₂ x : V) :
    starGraphIso r₁ r₂ x = Equiv.swap r₁ r₂ x := by
  delta starGraphIso; rfl

private def creationThresholdGraphCongr {b₁ b₂ : List Bool} (h : b₁ = b₂) :
    creationThresholdGraph b₁ ≃g creationThresholdGraph b₂ where
  toEquiv := finCongr (congrArg List.length h)
  map_rel_iff' := by subst h; intro u v; rfl

private def finCongrTopIso {m n : ℕ} (h : m = n) :
    (⊤ : SimpleGraph (Fin m)) ≃g (⊤ : SimpleGraph (Fin n)) where
  toEquiv := finCongr h
  map_rel_iff' {u v} := by simp

private def finCongrStarIso {m n : ℕ} (h : m = n) (r : Fin m) :
    starGraph r ≃g starGraph (finCongr h r) where
  toEquiv := finCongr h
  map_rel_iff' {u v} := by simp [starGraph_adj]

private lemma creationThresholdGraph_complete_iso {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (creationThresholdGraph (blockBinaryString ![1] ![n - 1]) ≃g
      (⊤ : SimpleGraph (Fin n))) := by
  have h1 : (fun _ : Fin 1 ↦ (1 : ℕ)) = ![1] := funext fun i ↦ by fin_cases i; rfl
  have h2 : (fun _ : Fin 1 ↦ n - 1) = ![n - 1] := funext fun i ↦ by fin_cases i; rfl
  have hseq : blockBinaryString ![1] ![n - 1] =
      blockBinaryString (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ n - 1) := by rw [h1, h2]
  have htop := creationThresholdGraph_blockBinaryString_complete hn
  have hlen : (blockBinaryString (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ n - 1)).length = n := by
    rw [length_blockBinaryString]; simp; omega
  exact ⟨(creationThresholdGraphCongr hseq).trans
    (Iso.refl.trans (by rw [htop]; exact finCongrTopIso hlen))⟩

private lemma creationThresholdGraph_star_last_iso {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (creationThresholdGraph (blockBinaryString ![n - 1] ![1]) ≃g
      starGraph (⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin n)) := by
  have h1 : (fun _ : Fin 1 ↦ n - 1) = ![n - 1] := funext fun i ↦ by fin_cases i; rfl
  have h2 : (fun _ : Fin 1 ↦ (1 : ℕ)) = ![1] := funext fun i ↦ by fin_cases i; rfl
  have hseq : blockBinaryString ![n - 1] ![1] =
      blockBinaryString (fun _ : Fin 1 ↦ n - 1) (fun _ : Fin 1 ↦ 1) := by rw [h1, h2]
  have hstar := creationThresholdGraph_blockBinaryString_star hn
  have hlen : (blockBinaryString (fun _ : Fin 1 ↦ n - 1) (fun _ : Fin 1 ↦ 1)).length = n := by
    rw [length_blockBinaryString]; simp; omega
  let r : Fin (blockBinaryString (fun _ : Fin 1 ↦ n - 1) (fun _ : Fin 1 ↦ 1)).length :=
    ⟨n - 1, by simp⟩
  have hcast : finCongr hlen r = ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by ext; rfl
  refine ⟨(creationThresholdGraphCongr hseq).trans ?_⟩
  rw [hstar]; exact (finCongrStarIso hlen r).trans (by rw [hcast])

private lemma fin_one_eq_const {α : Type*} (f : Fin 1 → α) : f = ![f 0] :=
  funext fun i ↦ by fin_cases i; rfl

/-- A finite connected threshold graph on `2 ≤ Fintype.card V` vertices has exactly `2` distinct
real Seidel eigenvalues if and only if it is isomorphic to the complete graph `⊤` or the star graph
`starGraph (⟨0, _⟩ : Fin (Fintype.card V))`. -/
theorem theorem_4_1_two_distinct_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    (seidelDistinctEigenvalues G).card = 2 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) ∨
        Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) := by
  constructor
  · intro h2
    obtain ⟨k, hk, s, t, hs, ht, ⟨e⟩⟩ := exists_blockBinaryString_of_connected hcard hG hconn
    have he2 : (seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t))).card =
        2 := by rw [← seidelDistinctEigenvalues_eq_of_iso e]; exact h2
    have hkle := two_mul_le_card_seidelDistinctEigenvalues_blockBinaryString hs ht
    have hk1 : k = 1 := by omega
    subst hk1
    rw [card_seidelDistinctEigenvalues_blockBinaryString le_rfl hs ht] at he2
    have hsum : s 0 + t 0 = Fintype.card V := by
      have hlen : (blockBinaryString s t).length = Fintype.card V := by
        simpa using Fintype.card_congr e.symm.toEquiv
      rw [length_blockBinaryString, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] at hlen; exact hlen
    have hs_eq : s = ![s 0] := fin_one_eq_const s
    have ht_eq : t = ![t 0] := fin_one_eq_const t
    have hcases : s 0 = 1 ∨ t 0 = 1 := by
      have hs0 := hs 0; have ht0 := ht 0
      by_contra hnot; push Not at hnot
      have hs1 : 1 < s 0 := by omega
      have ht1 : 1 < t 0 := by omega
      simp [Finset.univ_unique, Fin.default_eq_zero, hs1, ht1] at he2
    rcases hcases with hs1 | ht1
    · left; rw [hs_eq, ht_eq, hs1, show t 0 = Fintype.card V - 1 by omega] at e
      obtain ⟨eTop⟩ := creationThresholdGraph_complete_iso hcard; exact ⟨e.trans eTop⟩
    · right; rw [hs_eq, ht_eq, show s 0 = Fintype.card V - 1 by omega, ht1] at e
      obtain ⟨eStar⟩ := creationThresholdGraph_star_last_iso hcard
      exact ⟨e.trans (eStar.trans (starGraphIso _ (⟨0, by omega⟩ : Fin (Fintype.card V))))⟩
  · rintro (h | h)
    · rcases h with ⟨e⟩
      obtain ⟨eTop⟩ := creationThresholdGraph_complete_iso hcard
      rw [seidelDistinctEigenvalues_eq_of_iso (e.trans eTop.symm),
        card_seidelDistinctEigenvalues_blockBinaryString le_rfl
          (fun i ↦ by fin_cases i; decide) (fun i ↦ by fin_cases i; simp; omega)]
      simp
    · rcases h with ⟨e⟩
      obtain ⟨eStar⟩ := creationThresholdGraph_star_last_iso hcard
      have e' := e.trans ((starGraphIso (⟨0, by omega⟩ : Fin (Fintype.card V)) _).trans eStar.symm)
      rw [seidelDistinctEigenvalues_eq_of_iso e',
        card_seidelDistinctEigenvalues_blockBinaryString le_rfl
          (fun i ↦ by fin_cases i; simp; omega) (fun i ↦ by fin_cases i; decide)]
      simp

/-- Variant of `Papers.arxiv_2101_03364.theorem_4_1_two_distinct_eigenvalues` with the star
center at the last vertex `⟨Fintype.card V - 1, _⟩`. -/
theorem theorem_4_1_two_distinct_eigenvalues_star_last {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    (seidelDistinctEigenvalues G).card = 2 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) ∨
        Nonempty (G ≃g starGraph
          (⟨Fintype.card V - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin (Fintype.card V)))
      := by
  rw [theorem_4_1_two_distinct_eigenvalues hcard hG hconn]
  refine or_congr_right ⟨fun ⟨e⟩ ↦ ⟨e.trans (starGraphIso (⟨0, by omega⟩ :
    Fin (Fintype.card V)) _)⟩,
    fun ⟨e⟩ ↦ ⟨e.trans (starGraphIso _ (⟨0, by omega⟩ : Fin (Fintype.card V)))⟩⟩

end TwoDistinctEigenvalues

/-! ### 3. Classification of Four Distinct Seidel Eigenvalues and Counterexample -/

section FourDistinctEigenvalues

/-- Explicit factored characteristic polynomial of the `4 × 4` Seidel quotient matrix `Q_S` for
`0 1^{t₁} 0^{s₂} 1` (`blockBinaryString ![1, s₂] ![t₁, 1]`) when `1 ≤ t₁` and `1 ≤ s₂`. -/
theorem charpoly_seidelQuotientMatrix_one_t1_s2_one {t₁ s₂ : ℕ} (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) :
    (seidelQuotientMatrix ![1, s₂] ![t₁, 1]).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) *
        (Polynomial.X ^ 2 - Polynomial.C ((s₂ : ℝ) - (t₁ : ℝ)) * Polynomial.X -
          Polynomial.C (1 + (t₁ : ℝ) + (s₂ : ℝ) + 2 * (t₁ : ℝ) * (s₂ : ℝ))) := by
  have hev3 : ¬ Even 3 := by decide
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0  | 0, 1 => -(t₁ : ℝ)    | 0, 2 => (s₂ : ℝ)     | 0, 3 => -1
    | 1, 0 => -1 | 1, 1 => 1 - (t₁ : ℝ) | 1, 2 => (s₂ : ℝ)     | 1, 3 => -1
    | 2, 0 => 1  | 2, 1 => (t₁ : ℝ)     | 2, 2 => (s₂ : ℝ) - 1 | 2, 3 => -1
    | 3, 0 => -1 | 3, 1 => -(t₁ : ℝ)    | 3, 2 => -(s₂ : ℝ)    | 3, 3 => 0
  have hre : Matrix.reindex (finCongr rfl : Fin (2 * 2) ≃ Fin 4)
      (finCongr rfl : Fin (2 * 2) ≃ Fin 4) (seidelQuotientMatrix ![1, s₂] ![t₁, 1]) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, seidelQuotientMatrix_apply, blockPartSize_def, hev3,
        Nat.cast_sub ht₁, Nat.cast_sub hs₂]
  rw [← Matrix.charpoly_reindex (finCongr rfl : Fin (2 * 2) ≃ Fin 4), hre, Matrix.charpoly,
    det_fin_four]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, M, Matrix.of_apply,
    ↓reduceIte, Fin.reduceEq, zero_sub, map_sub, map_add, map_mul, map_neg, map_zero,
    map_one, map_ofNat]
  ring

/-- Explicit real Seidel spectrum multiset of `creationThresholdGraph (blockBinaryString ![1, s₂]
![t₁, 1])` (`0 1^{t₁} 0^{s₂} 1`) when `1 ≤ t₁` and `1 ≤ s₂`: `1` with multiplicity `t₁`, `-1` with
multiplicity `s₂`, and the two simple roots `((s₂ - t₁) ± √Δ) / 2` where
`Δ = (s₂ - t₁)^2 + 4 (1 + t₁ + s₂ + 2 t₁ s₂)`. -/
theorem seidelSpectrumMultiset_one_t1_s2_one {t₁ s₂ : ℕ} (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) :
    let Δ := ((s₂ : ℝ) - (t₁ : ℝ)) ^ 2 +
      4 * (1 + (t₁ : ℝ) + (s₂ : ℝ) + 2 * (t₁ : ℝ) * (s₂ : ℝ))
    seidelSpectrumMultiset (creationThresholdGraph (blockBinaryString ![1, s₂] ![t₁, 1])) =
      Multiset.replicate t₁ 1 + Multiset.replicate s₂ (-1) +
        {((s₂ : ℝ) - (t₁ : ℝ) + Real.sqrt Δ) / 2,
          ((s₂ : ℝ) - (t₁ : ℝ) - Real.sqrt Δ) / 2} := by
  intro Δ
  have hs : ∀ i : Fin 2, 1 ≤ (![1, s₂] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i
    · simp
    · simpa using hs₂
  have ht : ∀ i : Fin 2, 1 ≤ (![t₁, 1] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i
    · simpa using ht₁
    · simp
  let b : ℝ := (s₂ : ℝ) - (t₁ : ℝ)
  let c : ℝ := 1 + (t₁ : ℝ) + (s₂ : ℝ) + 2 * (t₁ : ℝ) * (s₂ : ℝ)
  let r₁ : ℝ := (b + Real.sqrt Δ) / 2
  let r₂ : ℝ := (b - Real.sqrt Δ) / 2
  have ht₁_pos : (0 : ℝ) < t₁ := Nat.cast_pos.mpr (by omega)
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr (by omega)
  have hΔ_nonneg : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_nonneg
  have hquad : Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C c =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    have hsum : r₁ + r₂ = b := by dsimp [r₁, r₂]; ring
    have hprod : r₁ * r₂ = -c := by
      have hdiff : r₁ * r₂ = (b ^ 2 - Real.sqrt Δ ^ 2) / 4 := by dsimp [r₁, r₂]; ring
      rw [hdiff, hsq]; dsimp [b, c, Δ]; ring
    calc Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C c
        = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X + Polynomial.C (r₁ * r₂) := by
          rw [hsum, hprod, map_neg]; ring
      _ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
          simp only [map_add, map_mul]; ring
  have hcp :
      ((creationThresholdGraph (blockBinaryString ![1, s₂] ![t₁, 1])).seidelMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C 1) ^ t₁ *
          ((Polynomial.X - Polynomial.C (-1)) ^ s₂ *
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) := by
    rw [charpoly_seidelMatrix_blockBinaryString hs ht,
      charpoly_seidelQuotientMatrix_one_t1_s2_one ht₁ hs₂,
      show Polynomial.X ^ 2 - Polynomial.C ((s₂ : ℝ) - (t₁ : ℝ)) * Polynomial.X -
          Polynomial.C (1 + (t₁ : ℝ) + (s₂ : ℝ) + 2 * (t₁ : ℝ) * (s₂ : ℝ)) =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) from hquad]
    have hsum_s : (∑ i : Fin 2, (![1, s₂] : Fin 2 → ℕ) i) - 2 = s₂ - 1 := by
      rw [Fin.sum_univ_two]; simp; omega
    have hsum_t : (∑ i : Fin 2, (![t₁, 1] : Fin 2 → ℕ) i) - 2 = t₁ - 1 := by
      rw [Fin.sum_univ_two]; simp
    rw [hsum_s, hsum_t,
      show (Polynomial.X - Polynomial.C (1 : ℝ)) ^ t₁ =
        (Polynomial.X - Polynomial.C 1) ^ (t₁ - 1) * (Polynomial.X - Polynomial.C 1) from by
        rw [← pow_succ, show t₁ - 1 + 1 = t₁ from by omega],
      show (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ s₂ =
        (Polynomial.X - Polynomial.C (-1)) ^ (s₂ - 1) * (Polynomial.X - Polynomial.C (-1)) from by
        rw [← pow_succ, show s₂ - 1 + 1 = s₂ from by omega]]
    simp only [map_neg, map_one]; ring
  have hne (a : ℝ) : Polynomial.X - Polynomial.C a ≠ 0 := (Polynomial.monic_X_sub_C a).ne_zero
  have hne_pow (a : ℝ) (m : ℕ) : (Polynomial.X - Polynomial.C a) ^ m ≠ 0 :=
    ((Polynomial.monic_X_sub_C a).pow m).ne_zero
  rw [seidelSpectrumMultiset_def, hcp,
    Polynomial.roots_mul (mul_ne_zero (hne_pow _ _) (mul_ne_zero (hne_pow _ _)
      (mul_ne_zero (hne _) (hne _)))),
    Polynomial.roots_mul (mul_ne_zero (hne_pow _ _) (mul_ne_zero (hne _) (hne _))),
    Polynomial.roots_mul (mul_ne_zero (hne _) (hne _)),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton, ← add_assoc]
  rfl

/-- Repaired characterization of finite connected threshold graphs (`2 ≤ Fintype.card V`) with
exactly `4` distinct real Seidel eigenvalues. -/
theorem theorem_4_3_four_distinct_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    (seidelDistinctEigenvalues G).card = 4 ↔
      (∃ s₁ t₁, 1 < s₁ ∧ 1 < t₁ ∧
        Nonempty (G ≃g creationThresholdGraph (blockBinaryString ![s₁] ![t₁]))) ∨
      (∃ t₁ s₂, 1 ≤ t₁ ∧ 1 ≤ s₂ ∧
        Nonempty (G ≃g creationThresholdGraph (blockBinaryString ![1, s₂] ![t₁, 1]))) ∨
      (∃ t₁ t₂, 1 ≤ t₁ ∧ 1 < t₂ ∧
        Nonempty (G ≃g creationThresholdGraph (blockBinaryString ![1, 1] ![t₁, t₂]))) ∨
      (∃ s₁ s₂, 1 < s₁ ∧ 1 ≤ s₂ ∧
        Nonempty (G ≃g creationThresholdGraph (blockBinaryString ![s₁, s₂] ![1, 1]))) := by
  constructor
  · intro h4
    obtain ⟨k, hk, s, t, hs, ht, ⟨e⟩⟩ := exists_blockBinaryString_of_connected hcard hG hconn
    have h4' : (seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t))).card =
        4 := by rw [← seidelDistinctEigenvalues_eq_of_iso e]; exact h4
    have hle := two_mul_le_card_seidelDistinctEigenvalues_blockBinaryString hs ht
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rw [card_seidelDistinctEigenvalues_blockBinaryString hk hs ht] at h4'
    rcases hk_cases with rfl | rfl
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h4'
      have hs0 := hs 0; have ht0 := ht 0
      have hboth : 1 < s 0 ∧ 1 < t 0 := by
        by_contra hnot
        have hnot' : ¬ (1 < t 0 ∧ 1 < s 0) := fun ⟨a, b⟩ ↦ hnot ⟨b, a⟩
        simp [hnot, hnot'] at h4'
      rw [fin_one_eq_const s, fin_one_eq_const t] at e
      exact .inl ⟨s 0, t 0, hboth.1, hboth.2, ⟨e⟩⟩
    · have hs0 := hs 0; have hs1 := hs 1; have ht0 := ht 0; have ht1 := ht 1
      rw [Fin.sum_univ_two s, Fin.sum_univ_two t] at h4'
      have hA : ¬ (1 < t 1 ∧ 2 < s 0 + s 1) := by
        by_contra h; simp [h] at h4'; split_ifs at h4' <;> omega
      have hB : ¬ (1 < s 0 ∧ 2 < t 0 + t 1) := by
        by_contra h; simp [h] at h4'; split_ifs at h4' <;> omega
      rw [show s = ![s 0, s 1] from funext fun i ↦ by fin_cases i <;> rfl,
        show t = ![t 0, t 1] from funext fun i ↦ by fin_cases i <;> rfl] at e
      by_cases hs0_1 : s 0 = 1
      · by_cases ht1_1 : t 1 = 1
        · right; left; refine ⟨t 0, s 1, ht0, hs1, ?_⟩; rw [hs0_1, ht1_1] at e; exact ⟨e⟩
        · right; right; left; refine ⟨t 0, t 1, ht0, by omega, ?_⟩
          rw [hs0_1, show s 1 = 1 by omega] at e; exact ⟨e⟩
      · have ht_both : t 0 = 1 ∧ t 1 = 1 := by omega
        right; right; right; refine ⟨s 0, s 1, by omega, hs1, ?_⟩
        rw [ht_both.1, ht_both.2] at e; exact ⟨e⟩
  · rintro (⟨s₁, t₁, hs₁, ht₁, ⟨e⟩⟩ | ⟨t₁, s₂, ht₁, hs₂, ⟨e⟩⟩ |
        ⟨t₁, t₂, ht₁, ht₂, ⟨e⟩⟩ | ⟨s₁, s₂, hs₁, hs₂, ⟨e⟩⟩)
    · rw [seidelDistinctEigenvalues_eq_of_iso e,
        card_seidelDistinctEigenvalues_blockBinaryString le_rfl
          (fun i ↦ by fin_cases i; simp; omega) (fun i ↦ by fin_cases i; simp; omega)]
      simp [Finset.univ_unique, Fin.default_eq_zero, hs₁, ht₁]
    · rw [seidelDistinctEigenvalues_eq_of_iso e,
        card_seidelDistinctEigenvalues_blockBinaryString (by omega : 1 ≤ 2)
          (fun i ↦ by fin_cases i <;> simp; omega) (fun i ↦ by fin_cases i <;> simp; omega)]
      simp
    · rw [seidelDistinctEigenvalues_eq_of_iso e,
        card_seidelDistinctEigenvalues_blockBinaryString (by omega : 1 ≤ 2)
          (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp; all_goals omega)]
      simp [Fin.sum_univ_two]
    · rw [seidelDistinctEigenvalues_eq_of_iso e,
        card_seidelDistinctEigenvalues_blockBinaryString (by omega : 1 ≤ 2)
          (fun i ↦ by fin_cases i <;> simp; all_goals omega) (fun i ↦ by fin_cases i <;> simp)]
      simp [Fin.sum_univ_two]

private lemma charpoly_01011_eq :
    ((creationThresholdGraph [false, true, false, true, true]).seidelMatrix ℝ).charpoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X + 3) * (Polynomial.X ^ 2 - Polynomial.X - 4) := by
  have hb_eq : [false, true, false, true, true] = blockBinaryString ![1, 1] ![1, 2] := by decide
  have hs : ∀ i : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have ht : ∀ i : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hev3 : ¬ Even 3 := by decide
  have hre : Matrix.reindex (finCongr rfl : Fin (2 * 2) ≃ Fin 4)
      (finCongr rfl : Fin (2 * 2) ≃ Fin 4) (seidelQuotientMatrix ![1, 1] ![1, 2]) =
      Matrix.of fun i j : Fin 4 ↦ match i, j with
        | 0, 0 => 0  | 0, 1 => -1 | 0, 2 => 1  | 0, 3 => -2
        | 1, 0 => -1 | 1, 1 => 0  | 1, 2 => 1  | 1, 3 => -2
        | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => 0  | 2, 3 => -2
        | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [seidelQuotientMatrix_apply, blockPartSize_def, hev3]
  have hQcp : (seidelQuotientMatrix ![1, 1] ![1, 2]).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 3) * (Polynomial.X ^ 2 - Polynomial.X - 4) := by
    rw [← Matrix.charpoly_reindex (finCongr rfl : Fin (2 * 2) ≃ Fin 4), hre, Matrix.charpoly,
      det_fin_four]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, zero_sub, map_neg, map_one, map_ofNat]
    norm_num; ring
  rw [hb_eq, charpoly_seidelMatrix_blockBinaryString hs ht, hQcp]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_self, pow_zero,
    mul_one]
  ring

private lemma seidelDistinctEigenvalues_01011 :
    seidelDistinctEigenvalues (creationThresholdGraph [false, true, false, true, true]) =
      {1, -3, (1 + Real.sqrt 17) / 2, (1 - Real.sqrt 17) / 2} ∧
      (seidelDistinctEigenvalues (creationThresholdGraph [false, true, false, true, true])).card =
        4 := by
  let r₁ := (1 + Real.sqrt 17) / 2; let r₂ := (1 - Real.sqrt 17) / 2
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hq : Polynomial.X ^ 2 - Polynomial.X - 4 =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    have h1 : r₁ + r₂ = 1 := by dsimp [r₁, r₂]; ring
    have h2 : r₁ * r₂ = -4 := by dsimp [r₁, r₂]; linear_combination -hsq / 4
    calc Polynomial.X ^ 2 - Polynomial.X - 4
        = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X + Polynomial.C (r₁ * r₂) := by
          rw [h1, h2]; simp [sub_eq_add_neg, Polynomial.C_ofNat]
      _ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
          simp only [map_add, map_mul]; ring
  have hne (a : ℝ) : Polynomial.X - Polynomial.C a ≠ 0 := (Polynomial.monic_X_sub_C a).ne_zero
  have hne_sq : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 ≠ 0 :=
    ((Polynomial.monic_X_sub_C (1 : ℝ)).pow 2).ne_zero
  have hfac : (Polynomial.X - 1) ^ 2 * (Polynomial.X + 3) *
      (Polynomial.X ^ 2 - Polynomial.X - 4) =
      (Polynomial.X - Polynomial.C 1) ^ 2 *
        ((Polynomial.X - Polynomial.C (-3)) *
          ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) := by
    rw [hq]; simp only [map_neg, map_one, map_ofNat]; ring
  have hroots : seidelSpectrumMultiset (creationThresholdGraph [false, true, false, true, true]) =
      {1, 1, -3, r₁, r₂} := by
    rw [seidelSpectrumMultiset_def, charpoly_01011_eq, hfac,
      Polynomial.roots_mul (mul_ne_zero hne_sq
        (mul_ne_zero (hne _) (mul_ne_zero (hne _) (hne _)))),
      Polynomial.roots_mul (mul_ne_zero (hne _) (mul_ne_zero (hne _) (hne _))),
      Polynomial.roots_mul (mul_ne_zero (hne _) (hne _)),
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have heigs : seidelDistinctEigenvalues (creationThresholdGraph [false, true, false, true, true]) =
      {1, -3, r₁, r₂} := by rw [seidelDistinctEigenvalues_def, hroots]; ext x; simp
  have hlo : (4 : ℝ) < Real.sqrt 17 :=
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 17 < 5 :=
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : (1 : ℝ) ∉ ({-3, r₁, r₂} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by norm_num, by dsimp [r₁]; linarith, by dsimp [r₂]; linarith⟩
  have h2 : (-3 : ℝ) ∉ ({r₁, r₂} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by dsimp [r₁]; linarith, by dsimp [r₂]; linarith⟩
  have h3 : r₁ ∉ ({r₂} : Finset ℝ) := by
    simp only [Finset.mem_singleton]; dsimp [r₁, r₂]; linarith
  refine ⟨heigs, ?_⟩
  rw [heigs, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- Concrete counterexample on `b = [false, true, false, true, true]` (`01011`) refuting the
printed classification of threshold graphs with `4` distinct Seidel eigenvalues. -/
theorem theorem_4_3_printed_counterexample :
    let b : List Bool := [false, true, false, true, true]
    let G := creationThresholdGraph b
    G.IsThresholdGraph ∧ G.Connected ∧
      (G.seidelMatrix ℝ).charpoly =
        (Polynomial.X - 1) ^ 2 * (Polynomial.X + 3) *
          (Polynomial.X ^ 2 - Polynomial.X - 4) ∧
      seidelDistinctEigenvalues G =
        {1, -3, (1 + Real.sqrt 17) / 2, (1 - Real.sqrt 17) / 2} ∧
      (seidelDistinctEigenvalues G).card = 4 ∧
      (∀ s₁ t₁, 1 < s₁ → 1 < t₁ →
        ¬ Nonempty (G ≃g creationThresholdGraph (blockBinaryString ![s₁] ![t₁]))) ∧
      (∀ t₁ s₂, 1 ≤ t₁ → 1 ≤ s₂ →
        ¬ Nonempty (G ≃g creationThresholdGraph (blockBinaryString ![1, s₂] ![t₁, 1]))) := by
  intro b G
  have hb_eq : b = blockBinaryString ![1, 1] ![1, 2] := by decide
  have hs : ∀ i : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have ht : ∀ i : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  let e0 : G ≃g creationThresholdGraph (blockBinaryString ![1, 1] ![1, 2]) :=
    creationThresholdGraphCongr hb_eq
  have hconn : G.Connected := e0.connected_iff.mpr
    (connected_creationThresholdGraph_blockBinaryString (by omega) hs ht)
  refine ⟨isThresholdGraph_creationThresholdGraph b, hconn, charpoly_01011_eq,
    seidelDistinctEigenvalues_01011.1, seidelDistinctEigenvalues_01011.2, ?_, ?_⟩
  · rintro s₁ t₁ hs₁ ht₁ ⟨h⟩
    have h' : Nonempty (creationThresholdGraph (blockBinaryString ![1, 1] ![1, 2]) ≃g
        creationThresholdGraph (blockBinaryString ![s₁] ![t₁])) := ⟨e0.symm.trans h⟩
    rw [iso_creationThresholdGraph_blockBinaryString_iff hs ht
      (fun i ↦ by fin_cases i; simp; omega) (fun i ↦ by fin_cases i; simp; omega)] at h'
    rcases h' with ⟨hk, _, _⟩; omega
  · rintro t₁ s₂ ht₁ hs₂ ⟨h⟩
    have h' : Nonempty (creationThresholdGraph (blockBinaryString ![1, 1] ![1, 2]) ≃g
        creationThresholdGraph (blockBinaryString ![1, s₂] ![t₁, 1])) := ⟨e0.symm.trans h⟩
    rw [iso_creationThresholdGraph_blockBinaryString_iff hs ht
      (fun i ↦ by fin_cases i <;> simp; omega) (fun i ↦ by fin_cases i <;> simp; omega)] at h'
    rcases h' with ⟨hk, _, hteq⟩; have h1 := congrFun hteq 1; simp at h1

end FourDistinctEigenvalues

/-! ### 4. Classification of Five Distinct Seidel Eigenvalues and Counterexample -/

section FiveDistinctEigenvalues

/-- Repaired characterization of finite connected threshold graphs (`2 ≤ Fintype.card V`) with
exactly `5` distinct real Seidel eigenvalues. -/
theorem theorem_4_4_five_distinct_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    (seidelDistinctEigenvalues G).card = 5 ↔
      (∃ t₁ s₂ t₂, 1 ≤ t₁ ∧ 1 < s₂ ∧ 1 < t₂ ∧
        Nonempty (G ≃g creationThresholdGraph (blockBinaryString ![1, s₂] ![t₁, t₂]))) ∨
      (∃ s₁ t₁ s₂, 1 < s₁ ∧ 1 < t₁ ∧ 1 ≤ s₂ ∧
        Nonempty (G ≃g creationThresholdGraph (blockBinaryString ![s₁, s₂] ![t₁, 1]))) := by
  constructor
  · intro h5
    obtain ⟨k, hk, s, t, hs, ht, ⟨e⟩⟩ := exists_blockBinaryString_of_connected hcard hG hconn
    have h5' : (seidelDistinctEigenvalues (creationThresholdGraph (blockBinaryString s t))).card =
        5 := by rw [← seidelDistinctEigenvalues_eq_of_iso e]; exact h5
    have hle := two_mul_le_card_seidelDistinctEigenvalues_blockBinaryString hs ht
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · have hup := card_seidelDistinctEigenvalues_blockBinaryString_le hs ht; omega
    · rw [card_seidelDistinctEigenvalues_blockBinaryString (by omega) hs ht] at h5'
      have hs0 := hs 0; have hs1 := hs 1; have ht0 := ht 0; have ht1 := ht 1
      rw [Fin.sum_univ_two s, Fin.sum_univ_two t] at h5'
      rw [show s = ![s 0, s 1] from funext fun i ↦ by fin_cases i <;> rfl,
        show t = ![t 0, t 1] from funext fun i ↦ by fin_cases i <;> rfl] at e
      by_cases hA : 1 < t 1 ∧ 2 < s 0 + s 1
      · have hB : ¬ (1 < s 0 ∧ 2 < t 0 + t 1) := by by_contra hB; simp [hA, hB] at h5'
        left; refine ⟨t 0, s 1, t 1, ht0, by omega, hA.1, ?_⟩
        rw [show s 0 = 1 by omega] at e; exact ⟨e⟩
      · have hB : 1 < s 0 ∧ 2 < t 0 + t 1 := by by_contra hB; simp [hA, hB] at h5'
        right; refine ⟨s 0, t 0, s 1, hB.1, by omega, hs1, ?_⟩
        rw [show t 1 = 1 by omega] at e; exact ⟨e⟩
  · rintro (⟨t₁, s₂, t₂, ht₁, hs₂, ht₂, ⟨e⟩⟩ | ⟨s₁, t₁, s₂, hs₁, ht₁, hs₂, ⟨e⟩⟩)
    · rw [seidelDistinctEigenvalues_eq_of_iso e,
        card_seidelDistinctEigenvalues_blockBinaryString (by omega : 1 ≤ 2)
          (fun i ↦ by fin_cases i <;> simp; omega)
          (fun i ↦ by
            fin_cases i
            · simpa using ht₁
            · simp; omega)]
      simp [Fin.sum_univ_two, show 1 < t₂ from ht₂, show 2 < 1 + s₂ by omega]
    · rw [seidelDistinctEigenvalues_eq_of_iso e,
        card_seidelDistinctEigenvalues_blockBinaryString (by omega : 1 ≤ 2)
          (fun i ↦ by
            fin_cases i
            · simp; omega
            · simpa using hs₂)
          (fun i ↦ by fin_cases i <;> simp; omega)]
      simp [Fin.sum_univ_two, show 1 < s₁ from hs₁, show 2 < t₁ + 1 by omega]

/-- Concrete counterexample on `b = blockBinaryString ![1, 1] ![1, 2]` (`01011`) refuting the
unguarded `t₂ > 1` sufficiency condition for `5` distinct Seidel eigenvalues: `t₂ = 2 > 1` holds,
yet the graph has `4 ≠ 5` distinct Seidel eigenvalues. -/
theorem theorem_4_4_printed_counterexample :
    let b := blockBinaryString ![1, 1] ![1, 2]
    let G := creationThresholdGraph b
    b = [false, true, false, true, true] ∧
      G.IsThresholdGraph ∧ G.Connected ∧
      1 < (![1, 2] : Fin 2 → ℕ) 1 ∧
      (seidelDistinctEigenvalues G).card = 4 ∧
      (seidelDistinctEigenvalues G).card ≠ 5 := by
  intro b G
  have hb_eq : b = [false, true, false, true, true] := by decide
  have hs : ∀ i : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have ht : ∀ i : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hconn : G.Connected :=
    connected_creationThresholdGraph_blockBinaryString (by omega) hs ht
  have h4 : (seidelDistinctEigenvalues G).card = 4 := by
    rw [seidelDistinctEigenvalues_eq_of_iso (creationThresholdGraphCongr hb_eq)]
    exact seidelDistinctEigenvalues_01011.2
  refine ⟨hb_eq, isThresholdGraph_creationThresholdGraph b, hconn, by decide, h4, by omega⟩

end FiveDistinctEigenvalues

end Papers.arxiv_2101_03364

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nastaran Haghparast, Morteza Hasanvand,
   Yumiko Ohno, "The existence of uniform hypergraphs for which interpolation property of
   complete coloring fails", arXiv:2103.02034, https://arxiv.org/abs/2103.02034. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CompleteColoring
public import Papers.arxiv_2103_02034.SmallThreeUniform

import Mathlib.Data.Finset.Sort

/-!
# Counterexamples for All Ranks `k ≥ 3` and Introductory Theorems

This module formalizes Section 2 (Theorem 2.1, all ranks `k ≥ 3`) together with the two
introductory literature theorems cited in Section 1 (Theorem 1.1, Harary–Hedetniemi–Prins 1967,
and Theorem 1.2, Edwards–Rzazewski 2020) from Haghparast, Hasanvand, and Ohno (`arXiv:2103.02034`),
using canonical `Hypergraph` and `SimpleGraph` APIs under standard Lean axioms.

## Main declarations

- **Section 1 literature results**: `thm_graphs` (Theorem 1.1, proved directly from
  `SimpleGraph.harary_hedetniemi_prins`) and `thm_k_9` (Theorem 1.2, proved directly from
  the Section 2 construction).
- **Section 2 `k`-uniform construction (`k ≥ 4`)**: `seqAdjCount`, `seqEdge`, `kUniformHypergraph`,
  `kUniformHypergraph_isUniform`, `kUniformHypergraph_order`, `kUniform_a1`, `kUniform_a2`,
  `kUniform_a3`.
- **Extremal colorings and missing intermediate colorings**: `kUniformColoringPart`,
  `kUniformColoringPos`, `kUniformHypergraph_strongChromaticNumber`,
  `kUniform_le_achromaticNumber`, `kUniform_not_hasCompleteColoring`.
- **Main Section 2 theorem**: `sec2_k_uniform_interpolation_failure`.

## Source correspondence

- Theorem 1.1 (`Manuscript.tex`, Section 1): `thm_graphs`.
- Theorem 1.2 (`Manuscript.tex`, Section 1): `thm_k_9`.
- Theorem 2.1 (`Manuscript.tex`, Section 2):
  `seqAdjCount`, `seqEdge`, `kUniformHypergraph`, `kUniform_a1`, `kUniform_a2`, `kUniform_a3`,
  `kUniformColoringPart`, `kUniformColoringPos`, `kUniform_not_hasCompleteColoring`,
  `sec2_k_uniform_interpolation_failure`.
-/

public section

namespace Papers.arxiv_2103_02034

open scoped Finset Hypergraph

/-! ### Section 1: Introductory Theorems -/

section Section1Results

/-- **Theorem 1.1 (Harary–Hedetniemi–Prins 1967).** Every finite simple graph `G`
admits a complete `t`-coloring for every `t` satisfying `χ(G) ≤ t ≤ ψ(G)`. -/
theorem thm_graphs {V : Type*} [Finite V] (G : SimpleGraph V) (t : ℕ)
    (hχt : G.chromaticNumber.toNat ≤ t) (htψ : t ≤ G.completeAchromaticNumber) :
    G.HasCompleteColoring t :=
  SimpleGraph.harary_hedetniemi_prins G t hχt htψ

end Section1Results

/-! ### Section 2: `k`-Uniform Counterexamples for `k ≥ 4` -/

section Section2

/-- Number of pairs `i < j` in `Fin k` whose image values under `p : Fin k → Fin r` differ by `1`
(`f(p_1, …, p_k)` in Section 2). -/
def seqAdjCount {k r : ℕ} (p : Fin k → Fin r) : ℕ :=
  (Finset.univ.filter fun ij : Fin k × Fin k ↦
    ij.1 < ij.2 ∧ ((p ij.1).val + 1 = (p ij.2).val ∨ (p ij.2).val + 1 = (p ij.1).val)).card

/-- Definitional unfolding of `seqAdjCount`. -/
lemma seqAdjCount_def {k r : ℕ} (p : Fin k → Fin r) :
    seqAdjCount p =
      (Finset.univ.filter fun ij : Fin k × Fin k ↦
        ij.1 < ij.2 ∧
          ((p ij.1).val + 1 = (p ij.2).val ∨ (p ij.2).val + 1 = (p ij.1).val)).card := by
  rfl

/-- The `k`-element vertex subset `{(i, p i) | i : Fin k}` associated to a sequence
`p : Fin k → Fin r`. -/
def seqEdge {k r : ℕ} (p : Fin k → Fin r) : Set (Fin k × Fin r) :=
  Set.range fun i : Fin k ↦ (i, p i)

/-- Definitional unfolding of `seqEdge`. -/
lemma seqEdge_def {k r : ℕ} (p : Fin k → Fin r) :
    seqEdge p = Set.range fun i : Fin k ↦ (i, p i) := by rfl

/-- Membership characterization for `seqEdge`. -/
@[simp, grind =]
theorem mem_seqEdge_iff {k r : ℕ} {p : Fin k → Fin r} {v : Fin k × Fin r} :
    v ∈ seqEdge p ↔ p v.1 = v.2 := by
  rw [seqEdge_def, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    have hv := Prod.ext_iff.mp hi
    rw [← hv.1, ← hv.2]
  · intro hv
    exact ⟨v.1, Prod.ext rfl hv⟩

private def seqEdgeFinset {k r : ℕ} (p : Fin k → Fin r) : Finset (Fin k × Fin r) :=
  Finset.univ.image fun i : Fin k ↦ (i, p i)

private lemma coe_seqEdgeFinset {k r : ℕ} (p : Fin k → Fin r) :
    (seqEdgeFinset p : Set (Fin k × Fin r)) = seqEdge p := by
  ext v
  simp only [seqEdgeFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ, seqEdge_def]

private lemma card_seqEdgeFinset {k r : ℕ} (p : Fin k → Fin r) : #(seqEdgeFinset p) = k := by
  have hinj : Function.Injective (fun i : Fin k ↦ (i, p i)) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  rw [seqEdgeFinset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The `k`-uniform hypergraph `H` on `Fin k × Fin r` from Section 2, with hyperedge set `E₁ ∪ E₂`
generated by admissible sequences (`E₁` has `seqAdjCount p ≤ 1`; `E₂` has `StrictMono p`). -/
def kUniformHypergraph (k r : ℕ) : Hypergraph (Fin k × Fin r) where
  vertexSet := Set.univ
  edgeSet :=
    {e | ∃ p : Fin k → Fin r, Function.Injective p ∧ seqAdjCount p ≤ 1 ∧ e = seqEdge p} ∪
      {e | ∃ p : Fin k → Fin r, StrictMono p ∧ e = seqEdge p}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `kUniformHypergraph k r` is `Set.univ`. -/
@[simp]
theorem kUniformHypergraph_vertexSet (k r : ℕ) :
    V(kUniformHypergraph k r) = Set.univ := by rfl

/-- Characterization of the hyperedge set of `kUniformHypergraph k r`. -/
theorem mem_kUniformHypergraph_edgeSet {k r : ℕ} {e : Set (Fin k × Fin r)} :
    e ∈ E(kUniformHypergraph k r) ↔
      (∃ p : Fin k → Fin r, Function.Injective p ∧ seqAdjCount p ≤ 1 ∧ e = seqEdge p) ∨
        (∃ p : Fin k → Fin r, StrictMono p ∧ e = seqEdge p) :=
  Iff.rfl

/-- Every hyperedge of `kUniformHypergraph k r` is generated by an injective sequence `p`. -/
private lemma exists_inj_seq_of_mem_edgeSet {k r : ℕ} {e : Set (Fin k × Fin r)}
    (he : e ∈ E(kUniformHypergraph k r)) :
    ∃ p : Fin k → Fin r, Function.Injective p ∧ e = seqEdge p := by
  rcases mem_kUniformHypergraph_edgeSet.mp he with ⟨p, hinj, _, rfl⟩ | ⟨p, hmono, rfl⟩
  · exact ⟨p, hinj, rfl⟩
  · exact ⟨p, hmono.injective, rfl⟩

/-- `kUniformHypergraph k r` is `k`-uniform. -/
theorem kUniformHypergraph_isUniform (k r : ℕ) :
    (kUniformHypergraph k r).IsUniform k := by
  intro e he
  obtain ⟨p, _, rfl⟩ := exists_inj_seq_of_mem_edgeSet he
  rw [← coe_seqEdgeFinset p]
  exact ⟨(seqEdgeFinset p).finite_toSet, by rw [Set.ncard_coe_finset, card_seqEdgeFinset]⟩

/-- `kUniformHypergraph k r` has order `k * r`. -/
theorem kUniformHypergraph_order (k r : ℕ) :
    (kUniformHypergraph k r).order = k * r := by
  rw [Hypergraph.order_def, kUniformHypergraph_vertexSet, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Property `(a1)` (Section 2): no hyperedge of `kUniformHypergraph k r` contains two distinct
vertices in the same position `j`. -/
theorem kUniform_a1 {k r : ℕ} {e : Set (Fin k × Fin r)} (he : e ∈ E(kUniformHypergraph k r))
    {i₁ i₂ : Fin k} {j : Fin r} (h₁ : (i₁, j) ∈ e) (h₂ : (i₂, j) ∈ e) : i₁ = i₂ := by
  obtain ⟨p, hinj, rfl⟩ := exists_inj_seq_of_mem_edgeSet he
  exact hinj ((mem_seqEdge_iff.mp h₁).trans (mem_seqEdge_iff.mp h₂).symm)

/-- Property `(a2)` (Section 2): no hyperedge of `kUniformHypergraph k r` contains two distinct
vertices in the same part `i`. -/
theorem kUniform_a2 {k r : ℕ} {e : Set (Fin k × Fin r)} (he : e ∈ E(kUniformHypergraph k r))
    {i : Fin k} {j₁ j₂ : Fin r} (h₁ : (i, j₁) ∈ e) (h₂ : (i, j₂) ∈ e) : j₁ = j₂ := by
  obtain ⟨p, _, rfl⟩ := exists_inj_seq_of_mem_edgeSet he
  exact (mem_seqEdge_iff.mp h₁).symm.trans (mem_seqEdge_iff.mp h₂)

/-- Property `(a3)` (Section 2): when `3 * (2 * k + 3) ≤ r`, any two vertices in different parts
and different positions lie together in a hyperedge of `kUniformHypergraph k r`. -/
theorem kUniform_a3 {k r : ℕ} (hr : 3 * (2 * k + 3) ≤ r)
    {i i' : Fin k} {j j' : Fin r} (hi : i ≠ i') (hj : j ≠ j') :
    ∃ e ∈ E(kUniformHypergraph k r), (i, j) ∈ e ∧ (i', j') ∈ e := by
  let inBlock (b : Fin 3) (x : Fin r) : Prop :=
    b.val * (2 * k + 3) ≤ x.val ∧ x.val ≤ b.val * (2 * k + 3) + (2 * k + 2)
  have hb_disj : ∀ {b₁ b₂ : Fin 3} {x : Fin r}, inBlock b₁ x → inBlock b₂ x → b₁ = b₂ := by
    intro b₁ b₂ x h1 h2
    have h1a := h1.1; have h1b := h1.2; have h2a := h2.1; have h2b := h2.2
    rcases lt_trichotomy b₁.val b₂.val with hlt | heq | hgt
    · have hmul : (b₁.val + 1) * (2 * k + 3) ≤ b₂.val * (2 * k + 3) :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · exact Fin.ext heq
    · have hmul : (b₂.val + 1) * (2 * k + 3) ≤ b₁.val * (2 * k + 3) :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have hex_b : ∃ b : Fin 3, ¬ inBlock b j ∧ ¬ inBlock b j' := by
    by_contra hno
    push Not at hno
    let f : Fin 3 → Fin 2 := fun b ↦ if inBlock b j then 0 else 1
    have hlt : Fintype.card (Fin 2) < Fintype.card (Fin 3) := by decide
    obtain ⟨b₁, b₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    dsimp only [f] at hfeq
    split_ifs at hfeq with h1 h2 h2
    · exact hne (hb_disj h1 h2)
    · exact absurd hfeq (by decide)
    · exact absurd hfeq (by decide)
    · exact hne (hb_disj (hno b₁ h1) (hno b₂ h2))
  obtain ⟨b, hbj, hbj'⟩ := hex_b
  let s : ℕ := b.val * (2 * k + 3)
  have hs_lt : s + 2 * k + 2 < r := by
    have h1 : b.val ≤ 2 := Nat.lt_succ_iff.mp b.isLt
    have h2 : (b.val + 1) * (2 * k + 3) ≤ 3 * (2 * k + 3) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt b.isLt)
    rw [Nat.add_mul, Nat.one_mul] at h2
    dsimp only [s]
    omega
  let p : Fin k → Fin r := fun t ↦
    if t = i then j
    else if t = i' then j'
    else ⟨s + 2 * t.val + 2, by omega⟩
  have hp_i : p i = j := by simp [p]
  have hp_i' : p i' = j' := by simp [p, hi.symm]
  have hp_other : ∀ {t : Fin k}, t ≠ i → t ≠ i' → p t = ⟨s + 2 * t.val + 2, by omega⟩ := by
    intro t ht1 ht2
    simp [p, ht1, ht2]
  have hdist_j : ∀ {t : Fin k}, t ≠ i → t ≠ i' →
      ¬ ((p t).val + 1 = j.val ∨ j.val + 1 = (p t).val) ∧ (p t).val ≠ j.val := by
    intro t ht1 ht2
    rw [hp_other ht1 ht2]
    dsimp only [inBlock, s] at hbj ⊢
    omega
  have hdist_j' : ∀ {t : Fin k}, t ≠ i → t ≠ i' →
      ¬ ((p t).val + 1 = j'.val ∨ j'.val + 1 = (p t).val) ∧ (p t).val ≠ j'.val := by
    intro t ht1 ht2
    rw [hp_other ht1 ht2]
    dsimp only [inBlock, s] at hbj' ⊢
    omega
  have hp_inj : Function.Injective p := by
    intro a c hac
    by_cases hai : a = i <;> by_cases hai' : a = i' <;>
      by_cases hci : c = i <;> by_cases hci' : c = i'
    all_goals try exact hai.trans hci.symm
    all_goals try exact hai'.trans hci'.symm
    all_goals try exact absurd (hai.symm.trans hai') hi
    all_goals try exact absurd (hci.symm.trans hci') hi
    · rw [hai, hp_i, hci', hp_i'] at hac; exact absurd hac hj
    · rw [hai, hp_i] at hac; exact absurd (congrArg Fin.val hac).symm (hdist_j hci hci').2
    · rw [hai', hp_i', hci, hp_i] at hac; exact absurd hac.symm hj
    · rw [hai', hp_i'] at hac; exact absurd (congrArg Fin.val hac).symm (hdist_j' hci hci').2
    · rw [hci, hp_i] at hac; exact absurd (congrArg Fin.val hac) (hdist_j hai hai').2
    · rw [hci', hp_i'] at hac; exact absurd (congrArg Fin.val hac) (hdist_j' hai hai').2
    · rw [hp_other hai hai', hp_other hci hci', Fin.ext_iff] at hac
      dsimp only at hac
      exact Fin.ext (by omega)
  let target : Fin k × Fin k := if i < i' then (i, i') else (i', i)
  have hsub : (Finset.univ.filter fun ij : Fin k × Fin k ↦
      ij.1 < ij.2 ∧ ((p ij.1).val + 1 = (p ij.2).val ∨ (p ij.2).val + 1 = (p ij.1).val)) ⊆
      {target} := by
    rintro ⟨a, c⟩ hmem
    rw [Finset.mem_filter] at hmem
    rcases hmem.2 with ⟨hac, hadj⟩
    have hp_pair : (a = i ∧ c = i') ∨ (a = i' ∧ c = i) := by
      have ha_mem : a = i ∨ a = i' := by
        by_contra hna
        rw [not_or] at hna
        by_cases hci : c = i
        · rw [hci, hp_i] at hadj
          exact (hdist_j hna.1 hna.2).1 hadj
        · by_cases hci' : c = i'
          · rw [hci', hp_i'] at hadj
            exact (hdist_j' hna.1 hna.2).1 hadj
          · rw [hp_other hna.1 hna.2, hp_other hci hci'] at hadj
            dsimp only at hadj
            omega
      have hc_mem : c = i ∨ c = i' := by
        by_contra hnc
        rw [not_or] at hnc
        rcases ha_mem with rfl | rfl
        · rw [hp_i] at hadj
          exact (hdist_j hnc.1 hnc.2).1 hadj.symm
        · rw [hp_i'] at hadj
          exact (hdist_j' hnc.1 hnc.2).1 hadj.symm
      rcases ha_mem with rfl | rfl <;> rcases hc_mem with rfl | rfl
      · exact absurd rfl hac.ne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hac.ne
    rw [Finset.mem_singleton]
    rcases hp_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [target, hac]
    · have hnot : ¬ (c < a) := not_lt.mpr hac.le
      simp [target, hnot]
  have hadj_le : seqAdjCount p ≤ 1 := by
    rw [seqAdjCount_def]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton target)
  refine ⟨seqEdge p, mem_kUniformHypergraph_edgeSet.mpr (Or.inl ⟨p, hp_inj, hadj_le, rfl⟩),
    mem_seqEdge_iff.mpr hp_i, mem_seqEdge_iff.mpr hp_i'⟩

/-- The canonical part coloring `(i, j) ↦ i` of `kUniformHypergraph k r`. -/
def kUniformColoringPart (k r : ℕ) (v : Fin k × Fin r) : Fin k :=
  v.1

/-- Definitional unfolding of `kUniformColoringPart`. -/
lemma kUniformColoringPart_def (k r : ℕ) :
    kUniformColoringPart k r = fun v : Fin k × Fin r ↦ v.1 := by rfl

/-- Evaluation of `kUniformColoringPart`. -/
@[simp, grind =]
theorem kUniformColoringPart_apply (k r : ℕ) (v : Fin k × Fin r) :
    kUniformColoringPart k r v = v.1 := by rfl

/-- When `k ≤ r` and `0 < r`, `kUniformColoringPart k r` is a complete `k`-coloring of
`kUniformHypergraph k r`. -/
theorem kUniformColoringPart_isCompleteColoring {k r : ℕ} (hkr : k ≤ r) (hr : 0 < r) :
    (kUniformHypergraph k r).IsCompleteColoring k k (kUniformColoringPart k r) := by
  refine Hypergraph.isCompleteColoring_of_surjective_fin (kUniformHypergraph_vertexSet k r)
    (fun i ↦ ⟨(i, ⟨0, hr⟩), rfl⟩) ?_ ?_
  · intro e he ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
    simp only [kUniformColoringPart_apply] at heq
    subst heq
    exact Prod.ext rfl (kUniform_a2 he h1 h2)
  · intro s hs
    have hsuniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs)
    let p : Fin k → Fin r := Fin.castLE hkr
    have hp_mono : StrictMono p := fun _ _ h ↦ h
    refine ⟨seqEdge p, mem_kUniformHypergraph_edgeSet.mpr (Or.inr ⟨p, hp_mono, rfl⟩), ?_⟩
    rw [hsuniv, Finset.coe_univ]
    intro i _
    exact ⟨(i, p i), mem_seqEdge_iff.mpr rfl, rfl⟩

/-- When `k ≤ r` and `0 < r`, `kUniformHypergraph k r` has strong chromatic number `k`. -/
theorem kUniformHypergraph_strongChromaticNumber {k r : ℕ} (hkr : k ≤ r) (hr : 0 < r) :
    (kUniformHypergraph k r).strongChromaticNumber = k := by
  refine le_antisymm (kUniformColoringPart_isCompleteColoring hkr hr).strongChromaticNumber_le ?_
  let p : Fin k → Fin r := Fin.castLE hkr
  have hp_mono : StrictMono p := fun _ _ h ↦ h
  have hne : E(kUniformHypergraph k r).Nonempty :=
    ⟨seqEdge p, mem_kUniformHypergraph_edgeSet.mpr (Or.inr ⟨p, hp_mono, rfl⟩)⟩
  exact (kUniformHypergraph_isUniform k r).le_strongChromaticNumber Set.finite_univ hne

/-- The canonical position coloring `(i, j) ↦ j` of `kUniformHypergraph k r`. -/
def kUniformColoringPos (k r : ℕ) (v : Fin k × Fin r) : Fin r :=
  v.2

/-- Definitional unfolding of `kUniformColoringPos`. -/
lemma kUniformColoringPos_def (k r : ℕ) :
    kUniformColoringPos k r = fun v : Fin k × Fin r ↦ v.2 := by rfl

/-- Evaluation of `kUniformColoringPos`. -/
@[simp, grind =]
theorem kUniformColoringPos_apply (k r : ℕ) (v : Fin k × Fin r) :
    kUniformColoringPos k r v = v.2 := by rfl

/-- When `0 < k`, `kUniformColoringPos k r` is a complete `r`-coloring of
`kUniformHypergraph k r`. -/
theorem kUniformColoringPos_isCompleteColoring {k r : ℕ} (hk : 0 < k) :
    (kUniformHypergraph k r).IsCompleteColoring k r (kUniformColoringPos k r) := by
  refine Hypergraph.isCompleteColoring_of_surjective_fin (kUniformHypergraph_vertexSet k r)
    (fun j ↦ ⟨(⟨0, hk⟩, j), rfl⟩) ?_ ?_
  · intro e he ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
    simp only [kUniformColoringPos_apply] at heq
    subst heq
    exact Prod.ext (kUniform_a1 he h1 h2) rfl
  · intro s hs
    let p : Fin k → Fin r := s.orderEmbOfFin hs
    have hp_mono : StrictMono p := (s.orderEmbOfFin hs).strictMono
    refine ⟨seqEdge p, mem_kUniformHypergraph_edgeSet.mpr (Or.inr ⟨p, hp_mono, rfl⟩), ?_⟩
    intro j hj
    have hj' : j ∈ Set.range p := by
      rw [Finset.range_orderEmbOfFin s hs]
      exact hj
    obtain ⟨i, rfl⟩ := hj'
    exact ⟨(i, p i), mem_seqEdge_iff.mpr rfl, rfl⟩

/-- When `0 < k`, `r ≤ (kUniformHypergraph k r).achromaticNumber k`. -/
theorem kUniform_le_achromaticNumber {k r : ℕ} (hk : 0 < k) :
    r ≤ (kUniformHypergraph k r).achromaticNumber k :=
  Hypergraph.le_achromaticNumber Set.finite_univ
    (Hypergraph.hasCompleteColoring_of_isCompleteColoring
      (kUniformColoringPos_isCompleteColoring hk))

/-- Non-existence of complete `t`-colorings for `k ≥ 4`, `3 * (2 * k + 3) ≤ r`,
`((k - 2) / (k - 1)) * r + k + 1 ≤ t`, and `t < r` (Section 2). -/
theorem kUniform_not_hasCompleteColoring {k r t : ℕ} (hk : 4 ≤ k)
    (hr : 3 * (2 * k + 3) ≤ r) (ht_lo : (k - 2) * r + (k + 1) * (k - 1) ≤ t * (k - 1))
    (ht_hi : t < r) :
    ¬ (kUniformHypergraph k r).HasCompleteColoring k t := by
  classical
  have ht_gt : k + 1 < t := by
    by_contra hle
    push Not at hle
    zify [show 2 ≤ k by omega, show 1 ≤ k by omega] at hk hr ht_lo hle
    nlinarith
  have ht1 : 1 ≤ t := by omega
  intro hcol
  obtain ⟨c, hc⟩ := (Hypergraph.hasCompleteColoring_iff_fin ht1).mp hcol
  have hsurj : Function.Surjective c := by
    have hnc : (Set.range c).ncard = t := by
      have himg : c '' V(kUniformHypergraph k r) = Set.range c := by
        rw [kUniformHypergraph_vertexSet, Set.image_univ]
      rw [Set.ncard_def, ← himg, hc.1, ENat.toNat_natCast]
    have huniv : Set.range c = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hnc]) Set.finite_univ
    exact Set.range_eq_univ.mp huniv
  let X : Finset (Fin t) := Finset.univ.filter fun x ↦
    ∃ (i₁ i₂ : Fin k) (j₁ j₂ : Fin r), i₁ ≠ i₂ ∧ c (i₁, j₁) = x ∧ c (i₂, j₂) = x
  let Y : Finset (Fin t) := Finset.univ \ X
  have hX_pos_unique : ∀ x ∈ X, ∃ j₀ : Fin r, ∀ i j, c (i, j) = x → j = j₀ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨i₁, i₂, j₁, j₂, hne, h1, h2⟩ := hx.2
    have hj12 : j₁ = j₂ := by
      by_contra hjne
      obtain ⟨e, he, hm1, hm2⟩ := kUniform_a3 hr hne hjne
      have heq := hc.2.1 e he hm1 hm2 (h1.trans h2.symm)
      exact hne (Prod.ext_iff.mp heq).1
    subst hj12
    refine ⟨j₁, fun i j hij ↦ ?_⟩
    by_contra hjne
    have hneq_part : i ≠ i₁ ∨ i ≠ i₂ := by
      by_cases hi1 : i = i₁
      · exact Or.inr (hi1 ▸ hne)
      · exact Or.inl hi1
    rcases hneq_part with hni | hni
    · obtain ⟨e, he, hm1, hm2⟩ := kUniform_a3 hr hni hjne
      have heq := hc.2.1 e he hm1 hm2 (hij.trans h1.symm)
      exact hni (Prod.ext_iff.mp heq).1
    · obtain ⟨e, he, hm1, hm2⟩ := kUniform_a3 hr hni hjne
      have heq := hc.2.1 e he hm1 hm2 (hij.trans h2.symm)
      exact hni (Prod.ext_iff.mp heq).1
  have hY_part_unique : ∀ y ∈ Y, ∃ i₀ : Fin k,
      (∃ j : Fin r, c (i₀, j) = y) ∧ (∀ i j, c (i, j) = y → i = i₀) := by
    intro y hy
    obtain ⟨⟨i₀, j₀⟩, hij⟩ := hsurj y
    refine ⟨i₀, ⟨j₀, hij⟩, fun i j hij' ↦ ?_⟩
    by_contra hne
    have hyX : y ∈ X := Finset.mem_filter.mpr
      ⟨Finset.mem_univ y, ⟨i, i₀, j, j₀, hne, hij', hij⟩⟩
    exact (Finset.mem_sdiff.mp hy).2 hyX
  choose posOf hposOf using fun x : {x : Fin t // x ∈ X} ↦ hX_pos_unique x.1 x.2
  let P_X : Finset (Fin r) := X.attach.image posOf
  have hP_X_lt : P_X.card < r := by
    calc P_X.card ≤ X.attach.card := Finset.card_image_le
      _ = X.card := Finset.card_attach
      _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ X
      _ = t := Fintype.card_fin t
      _ < r := ht_hi
  have hex_j₀ : ∃ j₀ : Fin r, j₀ ∉ P_X := by
    by_contra hno
    push Not at hno
    have hle : (Finset.univ : Finset (Fin r)).card ≤ P_X.card :=
      Finset.card_le_card fun j _ ↦ hno j
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  have hcol_j₀_Y : ∀ i : Fin k, c (i, j₀) ∈ Y := by
    intro i
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hX ↦ hj₀ ?_⟩
    refine Finset.mem_image.mpr ⟨⟨c (i, j₀), hX⟩, Finset.mem_attach _ _, ?_⟩
    exact (hposOf ⟨c (i, j₀), hX⟩ i j₀ rfl).symm
  have hcol_j₀_inj : Function.Injective (fun i : Fin k ↦ c (i, j₀)) := by
    intro i₁ i₂ heq
    by_contra hne
    have hX : c (i₁, j₀) ∈ X := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨i₁, i₂, j₀, j₀, hne, rfl, heq.symm⟩⟩
    exact (Finset.mem_sdiff.mp (hcol_j₀_Y i₁)).2 hX
  choose partOf hpartOf_ex hpartOf_uniq using fun y : {y : Fin t // y ∈ Y} ↦ hY_part_unique y.1 y.2
  have hpartOf_eq : ∀ {y : Fin t} (hy : y ∈ Y) {i : Fin k} {j : Fin r},
      c (i, j) = y → partOf ⟨y, hy⟩ = i :=
    fun {y} hy {_ _} hij ↦ (hpartOf_uniq ⟨y, hy⟩ _ _ hij).symm
  have hpartOf_inj : Function.Injective partOf := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    by_contra hne
    have hyne : y₁ ≠ y₂ := fun h ↦ hne (Subtype.ext h)
    have hrest : (k - 2) ≤ (Finset.univ \ ({y₁, y₂} : Finset (Fin t))).card := by
      have hcard2 : ({y₁, y₂} : Finset (Fin t)).card = 2 := Finset.card_pair hyne
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hcard2]
      omega
    obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq hrest
    have hdisj1 : y₂ ∉ S₀ := fun h ↦
      (Finset.mem_sdiff.mp (hS₀sub h)).2 (by simp)
    have hdisj2 : y₁ ∉ insert y₂ S₀ := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hyne, fun h ↦ (Finset.mem_sdiff.mp (hS₀sub h)).2 (by simp)⟩
    let S : Finset (Fin t) := insert y₁ (insert y₂ S₀)
    have hScard : S.card = k := by
      rw [Finset.card_insert_of_notMem hdisj2, Finset.card_insert_of_notMem hdisj1, hS₀card]
      omega
    have hSnc : (S : Set (Fin t)).ncard = k := by rw [Set.ncard_coe_finset, hScard]
    have hSsub : (S : Set (Fin t)) ⊆ c '' V(kUniformHypergraph k r) := by
      rw [kUniformHypergraph_vertexSet, Set.image_univ, Set.range_eq_univ.mpr hsurj]
      exact Set.subset_univ _
    obtain ⟨e, he, hce⟩ := hc.2.2 S hSsub S.finite_toSet hSnc
    obtain ⟨p, _, rfl⟩ := exists_inj_seq_of_mem_edgeSet he
    obtain ⟨v₁, hv₁, hcv₁⟩ := hce (Finset.mem_coe.mpr (Finset.mem_insert_self y₁ _))
    obtain ⟨v₂, hv₂, hcv₂⟩ := hce (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ _)))
    have hp1 : v₁.1 = partOf ⟨y₁, hy₁⟩ := (hpartOf_eq hy₁ hcv₁).symm
    have hp2 : v₂.1 = partOf ⟨y₂, hy₂⟩ := (hpartOf_eq hy₂ hcv₂).symm
    have hveq1 : v₁.1 = v₂.1 := hp1.trans (heq.trans hp2.symm)
    have hveq2 : v₁.2 = v₂.2 := (mem_seqEdge_iff.mp hv₁).symm.trans
      (hveq1 ▸ mem_seqEdge_iff.mp hv₂)
    exact hyne (hcv₁.symm.trans (congrArg c (Prod.ext hveq1 hveq2) |>.trans hcv₂))
  have hY_card : Y.card = k := by
    have hge : k ≤ Y.card := by
      calc k = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
        _ ≤ Y.card := Finset.card_le_card_of_injOn (fun i ↦ c (i, j₀))
            (fun i _ ↦ hcol_j₀_Y i) (fun _ _ _ _ h ↦ hcol_j₀_inj h)
    have hle : Y.card ≤ k := by
      calc Y.card = Y.attach.card := Finset.card_attach.symm
        _ ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card_of_injOn partOf (fun _ _ ↦ Finset.mem_univ _)
              fun _ _ _ _ h ↦ hpartOf_inj h
        _ = k := Fintype.card_fin k
    omega
  let y : Fin k → Fin t := fun i ↦ c (i, j₀)
  have hy_mem : ∀ i : Fin k, y i ∈ Y := hcol_j₀_Y
  have hy_part : ∀ (i a : Fin k) (b : Fin r), c (a, b) = y i → a = i := by
    intro i a b hab
    exact (hpartOf_uniq ⟨y i, hy_mem i⟩ a b hab).trans
      ((hpartOf_uniq ⟨y i, hy_mem i⟩ i j₀ rfl).symm)
  have hb1 : ∀ x : {x : Fin t // x ∈ X}, ∀ i : Fin k, c (i, posOf x) = x.1 := by
    rintro ⟨x, hx⟩ i
    let restY : Finset (Fin t) := (Finset.univ.erase i).image y
    have hrestY_card : restY.card = k - 1 := by
      rw [Finset.card_image_of_injective _ hcol_j₀_inj,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hx_not : x ∉ restY := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨a, _, ha⟩ := hmem
      exact (Finset.mem_sdiff.mp (ha ▸ hy_mem a)).2 hx
    let S : Finset (Fin t) := insert x restY
    have hScard : S.card = k := by
      rw [Finset.card_insert_of_notMem hx_not, hrestY_card]
      omega
    have hSnc : (S : Set (Fin t)).ncard = k := by rw [Set.ncard_coe_finset, hScard]
    have hSsub : (S : Set (Fin t)) ⊆ c '' V(kUniformHypergraph k r) := by
      rw [kUniformHypergraph_vertexSet, Set.image_univ, Set.range_eq_univ.mpr hsurj]
      exact Set.subset_univ _
    obtain ⟨e, he, hce⟩ := hc.2.2 S hSsub S.finite_toSet hSnc
    obtain ⟨p, _, rfl⟩ := exists_inj_seq_of_mem_edgeSet he
    obtain ⟨v, hv, hcv⟩ := hce (Finset.mem_coe.mpr (Finset.mem_insert_self x restY))
    have hvi : v.1 = i := by
      by_contra hvne
      have hy_in : y v.1 ∈ (S : Set (Fin t)) := Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨v.1, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ _⟩, rfl⟩))
      obtain ⟨w, hw, hcw⟩ := hce hy_in
      have hwi : w.1 = v.1 := hy_part v.1 w.1 w.2 hcw
      have hweqv : w = v := Prod.ext hwi ((mem_seqEdge_iff.mp hw).symm.trans
        (hwi ▸ mem_seqEdge_iff.mp hv))
      have hxy : x = y v.1 := hcv.symm.trans (hweqv ▸ hcw)
      exact (Finset.mem_sdiff.mp (hxy ▸ hy_mem v.1)).2 hx
    have hvp : v.2 = posOf ⟨x, hx⟩ := hposOf ⟨x, hx⟩ v.1 v.2 hcv
    rw [← hvi, ← hvp]
    exact hcv
  have hposOf_inj : Function.Injective posOf := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    have h1 := hb1 ⟨x₁, hx₁⟩ ⟨0, by omega⟩
    have h2 := hb1 ⟨x₂, hx₂⟩ ⟨0, by omega⟩
    rw [heq] at h1
    exact Subtype.ext (h1.symm.trans h2)
  have hP_X_card : P_X.card = t - k := by
    have hX_card : X.card = t - k := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin t)) X
      have hsub : X ⊆ Finset.univ := Finset.subset_univ X
      rw [Finset.inter_eq_right.mpr hsub, Finset.card_univ, Fintype.card_fin] at h
      change Y.card + X.card = t at h
      omega
    dsimp only [P_X]
    rw [Finset.card_image_of_injective _ hposOf_inj, Finset.card_attach, hX_card]
  let nonX : Finset (Fin r) := Finset.univ \ P_X
  have hnonX_card : nonX.card = r - (t - k) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hP_X_card]
  have hblock_fit : (nonX.card + 1) * (k - 1) ≤ r := by
    zify [show 2 ≤ k by omega, show 1 ≤ k by omega, show t - k ≤ r by omega,
      show k ≤ t by omega] at hk ht_lo hnonX_card ⊢
    nlinarith
  have hex_block : ∃ q : Fin (nonX.card + 1), ∀ d : Fin (k - 1),
      (⟨q.val * (k - 1) + d.val, by
        have hlt : (q.val + 1) * (k - 1) ≤ (nonX.card + 1) * (k - 1) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.isLt)
        have hmul : q.val * (k - 1) + (k - 1) = (q.val + 1) * (k - 1) := by ring
        omega⟩ : Fin r) ∈ P_X := by
    by_contra hno
    push Not at hno
    have hex_bad : ∀ q : Fin (nonX.card + 1), ∃ j ∈ nonX,
        q.val * (k - 1) ≤ j.val ∧ j.val < (q.val + 1) * (k - 1) := fun q ↦ by
      obtain ⟨d, hd⟩ := hno q
      let j : Fin r := ⟨q.val * (k - 1) + d.val, by
        have hlt : (q.val + 1) * (k - 1) ≤ (nonX.card + 1) * (k - 1) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.isLt)
        have hmul : q.val * (k - 1) + (k - 1) = (q.val + 1) * (k - 1) := by ring
        omega⟩
      refine ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hd⟩, ?_, ?_⟩
      · dsimp only [j]; omega
      · have hmul : q.val * (k - 1) + (k - 1) = (q.val + 1) * (k - 1) := by ring
        dsimp only [j]; omega
    choose g hg using hex_bad
    let g' : Fin (nonX.card + 1) → nonX := fun q ↦ ⟨g q, (hg q).1⟩
    have hlt : Fintype.card nonX < Fintype.card (Fin (nonX.card + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact Nat.lt_succ_self _
    obtain ⟨q₁, q₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g' hlt
    have hgeq : g q₁ = g q₂ := congrArg Subtype.val heq
    have h1a := (hg q₁).2.1; have h1b := (hg q₁).2.2
    have h2a := (hg q₂).2.1; have h2b := (hg q₂).2.2
    rw [← hgeq] at h2a h2b
    rcases lt_trichotomy q₁.val q₂.val with hltq | heqq | hgtq
    · have hm : (q₁.val + 1) * (k - 1) ≤ q₂.val * (k - 1) :=
        Nat.mul_le_mul_right _ hltq
      omega
    · exact hne (Fin.ext heqq)
    · have hm : (q₂.val + 1) * (k - 1) ≤ q₁.val * (k - 1) :=
        Nat.mul_le_mul_right _ hgtq
      omega
  obtain ⟨q₀, hq₀⟩ := hex_block
  let s : ℕ := q₀.val * (k - 1)
  have hs_le : s + (k - 1) ≤ r := by
    have hlt : (q₀.val + 1) * (k - 1) ≤ (nonX.card + 1) * (k - 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q₀.isLt)
    have hmul : s + (k - 1) = (q₀.val + 1) * (k - 1) := by dsimp only [s]; ring
    omega
  let jBlock (d : Fin (k - 1)) : Fin r := ⟨s + d.val, by omega⟩
  have hjBlock_X : ∀ d : Fin (k - 1), ∃ x : {x : Fin t // x ∈ X}, posOf x = jBlock d := by
    intro d
    obtain ⟨x, _, hpx⟩ := Finset.mem_image.mp (hq₀ d)
    exact ⟨x, hpx⟩
  choose xBlock hxBlock using hjBlock_X
  have hxBlock_col : ∀ (i : Fin k) (d : Fin (k - 1)), c (i, jBlock d) = (xBlock d).1 := by
    intro i d
    have h := hb1 (xBlock d) i
    rwa [hxBlock d] at h
  have hxBlock_inj : Function.Injective (fun d : Fin (k - 1) ↦ (xBlock d).1) := by
    intro d₁ d₂ heq
    have hpx : posOf (xBlock d₁) = posOf (xBlock d₂) :=
      congrArg posOf (Subtype.ext heq)
    rw [hxBlock d₁, hxBlock d₂] at hpx
    exact Fin.ext (by have := congrArg Fin.val hpx; dsimp [jBlock] at this; omega)
  let Z : Finset (Fin t) :=
    insert (y ⟨1, by omega⟩) ((Finset.univ : Finset (Fin (k - 1))).image fun d ↦ (xBlock d).1)
  have hy1_not : y ⟨1, by omega⟩ ∉
      (Finset.univ : Finset (Fin (k - 1))).image fun d ↦ (xBlock d).1 := by
    intro hmem
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_sdiff.mp (hy_mem ⟨1, by omega⟩)).2 (hd ▸ (xBlock d).2)
  have hZcard : Z.card = k := by
    rw [Finset.card_insert_of_notMem hy1_not,
      Finset.card_image_of_injective _ hxBlock_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have hZnc : (Z : Set (Fin t)).ncard = k := by rw [Set.ncard_coe_finset, hZcard]
  have hZsub : (Z : Set (Fin t)) ⊆ c '' V(kUniformHypergraph k r) := by
    rw [kUniformHypergraph_vertexSet, Set.image_univ, Set.range_eq_univ.mpr hsurj]
    exact Set.subset_univ _
  obtain ⟨e, he, hce⟩ := hc.2.2 Z hZsub Z.finite_toSet hZnc
  have hp_props : ∀ (p : Fin k → Fin r), e = seqEdge p →
      p ⟨1, by omega⟩ ∉ Finset.image jBlock Finset.univ ∧
        ∀ d : Fin (k - 1), ∃ i : Fin k, i ≠ ⟨1, by omega⟩ ∧ p i = jBlock d := by
    intro p hep
    subst hep
    obtain ⟨v₁, hv₁, hcv₁⟩ := hce (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    have hv1_part : v₁.1 = ⟨1, by omega⟩ := hy_part ⟨1, by omega⟩ v₁.1 v₁.2 hcv₁
    have hp1 : c (⟨1, by omega⟩, p ⟨1, by omega⟩) = y ⟨1, by omega⟩ := by
      have hv1_snd : p ⟨1, by omega⟩ = v₁.2 := by
        rw [← hv1_part]
        exact mem_seqEdge_iff.mp hv₁
      have hv1_eq : (⟨1, by omega⟩, p ⟨1, by omega⟩) = v₁ :=
        Prod.ext hv1_part.symm hv1_snd
      rw [hv1_eq]
      exact hcv₁
    have h1 : p ⟨1, by omega⟩ ∉ Finset.image jBlock Finset.univ := by
      intro himg
      obtain ⟨d, _, hd⟩ := Finset.mem_image.mp himg
      have hsame := hp1.symm.trans (hd ▸ hxBlock_col ⟨1, by omega⟩ d)
      exact (Finset.mem_sdiff.mp (hy_mem ⟨1, by omega⟩)).2 (hsame ▸ (xBlock d).2)
    refine ⟨h1, fun d ↦ ?_⟩
    obtain ⟨v, hv, hcv⟩ := hce (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩)))
    have hvi : v.1 ≠ ⟨1, by omega⟩ := by
      intro h1eq
      have hv_eq : v = (⟨1, by omega⟩, p ⟨1, by omega⟩) := by
        refine Prod.ext h1eq ?_
        rw [← mem_seqEdge_iff.mp hv, h1eq]
      have hbad : y ⟨1, by omega⟩ = (xBlock d).1 := by
        rw [← hp1, ← hv_eq]
        exact hcv
      exact (Finset.mem_sdiff.mp (hy_mem ⟨1, by omega⟩)).2 (hbad ▸ (xBlock d).2)
    have hvp : p v.1 = jBlock d := by
      rw [mem_seqEdge_iff.mp hv, ← hxBlock d]
      exact hposOf (xBlock d) v.1 v.2 hcv
    exact ⟨v.1, hvi, hvp⟩
  have hpi_not_one_range : ∀ {p : Fin k → Fin r}, e = seqEdge p → Function.Injective p →
      ∀ i : Fin k, i ≠ ⟨1, by omega⟩ → ∃ d : Fin (k - 1), p i = jBlock d := by
    intro p hep hpinj i hi
    obtain ⟨_, hhit⟩ := hp_props p hep
    choose idx hidx_ne hidx_eq using hhit
    have hidx_inj : Function.Injective idx := fun d₁ d₂ h ↦ by
      have heq := hidx_eq d₁
      rw [h, hidx_eq d₂] at heq
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp [jBlock] at this; omega)
    let U : Finset (Fin k) := Finset.univ.erase ⟨1, by omega⟩
    have hcard_eq : #(Finset.univ.image idx) = #U := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have himg_eq : Finset.univ.image idx = U :=
      Finset.eq_of_subset_of_card_le
        (fun a ha ↦ by
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ha
          exact Finset.mem_erase.mpr ⟨hidx_ne d, Finset.mem_univ _⟩)
        hcard_eq.ge
    have hi_mem : i ∈ Finset.univ.image idx :=
      himg_eq ▸ Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hi_mem
    exact ⟨d, hidx_eq d⟩
  rcases mem_kUniformHypergraph_edgeSet.mp he with ⟨p, hpinj, hadj, hep⟩ | ⟨p, hmono, hep⟩
  · obtain ⟨_, hhit⟩ := hp_props p hep
    obtain ⟨i₀, _, hi₀⟩ := hhit ⟨0, by omega⟩
    obtain ⟨i₁, _, hi₁⟩ := hhit ⟨1, by omega⟩
    obtain ⟨i₂, _, hi₂⟩ := hhit ⟨2, by omega⟩
    let mkPair (a b : Fin k) : Fin k × Fin k := if a < b then (a, b) else (b, a)
    have hmem01 : mkPair i₀ i₁ ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦
        ij.1 < ij.2 ∧ ((p ij.1).val + 1 = (p ij.2).val ∨ (p ij.2).val + 1 = (p ij.1).val)) := by
      have hne : i₀ ≠ i₁ := fun h ↦ by
        have h01 : p i₀ = p i₁ := congrArg p h
        rw [hi₀, hi₁] at h01
        have hval := congrArg Fin.val h01
        dsimp [jBlock] at hval; omega
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hne with h | h
        · simp [mkPair, h]
        · simpa [mkPair, not_lt.mpr h.le] using h
      · rcases lt_or_gt_of_ne hne with h | h
        · simp [mkPair, h, hi₀, hi₁, jBlock]
        · simp [mkPair, not_lt.mpr h.le, hi₀, hi₁, jBlock]
    have hmem12 : mkPair i₁ i₂ ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦
        ij.1 < ij.2 ∧ ((p ij.1).val + 1 = (p ij.2).val ∨ (p ij.2).val + 1 = (p ij.1).val)) := by
      have hne : i₁ ≠ i₂ := fun h ↦ by
        have h12 : p i₁ = p i₂ := congrArg p h
        rw [hi₁, hi₂] at h12
        have hval := congrArg Fin.val h12
        dsimp [jBlock] at hval; omega
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hne with h | h
        · simp [mkPair, h]
        · simpa [mkPair, not_lt.mpr h.le] using h
      · rcases lt_or_gt_of_ne hne with h | h
        · simp [mkPair, h, hi₁, hi₂, jBlock]
        · simp [mkPair, not_lt.mpr h.le, hi₁, hi₂, jBlock]
    have hpair_ne : mkPair i₀ i₁ ≠ mkPair i₁ i₂ := by
      intro h
      have h02 : i₀ ≠ i₂ := fun h' ↦ by
        have h02p : p i₀ = p i₂ := congrArg p h'
        rw [hi₀, hi₂] at h02p
        have hval := congrArg Fin.val h02p
        dsimp [jBlock] at hval; omega
      by_cases h01 : i₀ < i₁ <;> by_cases h12 : i₁ < i₂ <;>
        simp only [mkPair, h01, h12, ↓reduceIte, Prod.mk.injEq] at h
      · exact h02 (h.1.trans h.2)
      · exact h02 h.1
      · exact h02 h.2
      · exact h02 (h.2.trans h.1)
    have hcard2 : 2 ≤ seqAdjCount p := by
      rw [seqAdjCount_def]
      calc 2 = ({mkPair i₀ i₁, mkPair i₁ i₂} : Finset (Fin k × Fin k)).card :=
            (Finset.card_pair hpair_ne).symm
        _ ≤ _ := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨hmem01, Finset.singleton_subset_iff.mpr hmem12⟩)
    omega
  · obtain ⟨hnot1, _⟩ := hp_props p hep
    obtain ⟨d₀, hd₀⟩ := hpi_not_one_range hep hmono.injective ⟨0, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
    obtain ⟨d₂, hd₂⟩ := hpi_not_one_range hep hmono.injective ⟨2, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
    have hlt01 : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ :=
      hmono (Fin.lt_def.mpr (by dsimp only; omega))
    have hlt12 : p ⟨1, by omega⟩ < p ⟨2, by omega⟩ :=
      hmono (Fin.lt_def.mpr (by dsimp only; omega))
    rw [hd₀] at hlt01
    rw [hd₂] at hlt12
    have hv1 : s ≤ (p ⟨1, by omega⟩).val ∧ (p ⟨1, by omega⟩).val < s + (k - 1) := by
      have h0 := Fin.lt_def.mp hlt01
      have h2 := Fin.lt_def.mp hlt12
      dsimp [jBlock] at h0 h2
      omega
    refine hnot1 (Finset.mem_image.mpr ⟨⟨(p ⟨1, by omega⟩).val - s, by omega⟩,
      Finset.mem_univ _, Fin.ext ?_⟩)
    dsimp [jBlock]
    omega

/-- **Theorem 2.1 (Section 2, `arXiv:2103.02034`).** For every integer `k ≥ 3`, there exists a
finite `k`-uniform hypergraph `H` admitting a complete `χ(H)`-coloring and a complete
`ψ(H)`-coloring, yet admitting no complete `t`-coloring for some `t` with `χ(H) < t < ψ(H)`
(and hence failing the complete coloring interpolation property). -/
theorem sec2_k_uniform_interpolation_failure {k : ℕ} (hk : 3 ≤ k) :
    ∃ (V : Type) (H : Hypergraph V),
      V(H).Finite ∧
      H.IsUniform k ∧
      H.HasCompleteColoring k H.strongChromaticNumber ∧
      H.HasCompleteColoring k (H.achromaticNumber k) ∧
      (∃ t : ℕ, H.strongChromaticNumber < t ∧ t < H.achromaticNumber k ∧
        ¬ H.HasCompleteColoring k t) ∧
      ¬ H.HasCompleteInterpolation k := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · obtain ⟨V, H, hV, hu, -, hχ, hψ, hgap, hno, hint⟩ := thm_9v
    refine ⟨V, H, hV, hu, hχ, hψ, ⟨H.strongChromaticNumber + 1, Nat.lt_succ_self _, ?_, ?_⟩, hint⟩
    · omega
    · exact hno (H.strongChromaticNumber + 1) (Nat.lt_succ_self _) (by omega)
  · have hk4' : 4 ≤ k := hk4
    let r : ℕ := (k + 3) * (2 * k + 3)
    let t : ℕ := r - 1
    have hr_pos : 0 < r := by positivity
    have hkr : k ≤ r := by dsimp [r]; nlinarith
    have hr3 : 3 * (2 * k + 3) ≤ r := by dsimp [r]; nlinarith
    have hχ_eq : (kUniformHypergraph k r).strongChromaticNumber = k :=
      kUniformHypergraph_strongChromaticNumber hkr hr_pos
    have hr_le_ψ : r ≤ (kUniformHypergraph k r).achromaticNumber k :=
      kUniform_le_achromaticNumber (by omega)
    have hχ_col : (kUniformHypergraph k r).HasCompleteColoring k
        ((kUniformHypergraph k r).strongChromaticNumber) := by
      rw [hχ_eq]
      exact Hypergraph.hasCompleteColoring_of_isCompleteColoring
        (kUniformColoringPart_isCompleteColoring hkr hr_pos)
    have hψ_col : (kUniformHypergraph k r).HasCompleteColoring k
        ((kUniformHypergraph k r).achromaticNumber k) :=
      Hypergraph.hasCompleteColoring_achromaticNumber Set.finite_univ
        ⟨r, Hypergraph.hasCompleteColoring_of_isCompleteColoring
          (kUniformColoringPos_isCompleteColoring (by omega))⟩
    have ht_lo : (k - 2) * r + (k + 1) * (k - 1) ≤ t * (k - 1) := by
      have hr1 : 1 ≤ r := by dsimp [r]; nlinarith
      dsimp [t]
      zify [show 2 ≤ k by omega, show 1 ≤ k by omega, hr1]
      dsimp [r]
      nlinarith
    have ht_hi : t < r := by dsimp [t]; omega
    have hno_t : ¬ (kUniformHypergraph k r).HasCompleteColoring k t :=
      kUniform_not_hasCompleteColoring hk4' hr3 ht_lo ht_hi
    have hχ_lt_t : (kUniformHypergraph k r).strongChromaticNumber < t := by
      rw [hχ_eq]
      have hk1r : k + 1 < r := by dsimp [r]; nlinarith
      dsimp [t]; omega
    have ht_lt_ψ : t < (kUniformHypergraph k r).achromaticNumber k := lt_of_lt_of_le ht_hi hr_le_ψ
    have hnot_interp : ¬ (kUniformHypergraph k r).HasCompleteInterpolation k := by
      intro hint
      exact hno_t (hint _ t hχ_col le_rfl hχ_lt_t ht_lt_ψ.le)
    exact ⟨Fin k × Fin r, kUniformHypergraph k r, Set.finite_univ,
      kUniformHypergraph_isUniform k r, hχ_col, hψ_col, ⟨t, hχ_lt_t, ht_lt_ψ, hno_t⟩, hnot_interp⟩

/-- **Theorem 1.2 (Edwards–Rzazewski 2020).** For every `k ≥ 9`, there exists a
finite `k`-uniform hypergraph admitting complete `χ(H)`- and `ψ(H)`-colorings that fails
complete coloring interpolation at some intermediate `t` (`χ(H) < t < ψ(H)`). -/
theorem thm_k_9 {k : ℕ} (hk : 9 ≤ k) :
    ∃ (V : Type) (H : Hypergraph V),
      V(H).Finite ∧
      H.IsUniform k ∧
      H.HasCompleteColoring k H.strongChromaticNumber ∧
      H.HasCompleteColoring k (H.achromaticNumber k) ∧
      (∃ t : ℕ, H.strongChromaticNumber < t ∧ t < H.achromaticNumber k ∧
        ¬ H.HasCompleteColoring k t) ∧
      ¬ H.HasCompleteInterpolation k :=
  sec2_k_uniform_interpolation_failure (by omega)

end Section2

end Papers.arxiv_2103_02034

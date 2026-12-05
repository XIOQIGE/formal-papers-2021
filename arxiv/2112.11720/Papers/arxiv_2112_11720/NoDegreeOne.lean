module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon,
   Boram Park, "Tight bound for independent domination of cubic graphs without $4$-cycles",
   arXiv:2112.11720, https://arxiv.org/abs/2112.11720, DOI: https://doi.org/10.1002/jgt.22968.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11720.ForbiddenConfigs

import Papers.arxiv_2112_11720.SurgicalReductions

/-!
# Absence of Degree-One Vertices in a Minimal Counterexample

Formalizes Claim 2.2 from Section 2 of Cho, Choi,
Kwon, and Park (`arXiv:2112.11720`): a minimal counterexample to the weighted independent
domination bound for $C_4$-free subcubic graphs contains no $1$-vertex, so every vertex has degree
$2$ or $3$. All results rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_11720.IsMinimalCounterexample.degree_ne_one`: every vertex in a minimal
  counterexample has degree distinct from `1`.
- `Papers.arxiv_2112_11720.IsMinimalCounterexample.two_le_degree`: every vertex in a minimal
  counterexample has degree at least `2`.
- `Papers.arxiv_2112_11720.IsMinimalCounterexample.degree_eq_two_or_three`: every vertex in a
  minimal counterexample has degree `2` or `3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.11720`):
- Section 2, lines 387–493 (`\begin{claim}`): elimination
  of $1$-vertices via pendant-cycle elimination, Case 1 (adjacent pendant-bearing $3$-vertices and
  $6$-cycle surgery), and Case 2 (non-adjacent pendant-bearing $3$-vertices, double $5$-cycle
  surgery in Case 2-1, and Key Lemma discharging in Case 2-2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

/-! ### 1. Local Neighborhood, Independent-Set, Weight-Partition, and Cut-Bound Helpers -/

section Helpers

variable {V : Type*}

private lemma adj_of_pair [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {v a b : V}
    (hN : G.neighborFinset v = {a, b}) : G.Adj v a ∧ G.Adj v b :=
  ⟨(mem_neighborFinset _ _ _).mp (by rw [hN]; simp),
   (mem_neighborFinset _ _ _).mp (by rw [hN]; simp)⟩

private lemma adj_of_triple [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {v a b c : V}
    (hN : G.neighborFinset v = {a, b, c}) : G.Adj v a ∧ G.Adj v b ∧ G.Adj v c :=
  ⟨(mem_neighborFinset _ _ _).mp (by rw [hN]; simp),
   (mem_neighborFinset _ _ _).mp (by rw [hN]; simp),
   (mem_neighborFinset _ _ _).mp (by rw [hN]; simp)⟩

private lemma card_triple [DecidableEq V] {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma card_quad [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset V).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), card_triple hbc hbd hcd]

private lemma ne_of_neighborFinset_pair [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {v a b : V} (hN : G.neighborFinset v = {a, b}) (hd : G.degree v = 2) : a ≠ b := by
  rintro rfl
  have h : ({a, a} : Finset V).card = 2 := by rw [← hN, card_neighborFinset_eq_degree, hd]
  simp at h

private lemma ne_of_neighborFinset_triple [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {v a b c : V} (hN : G.neighborFinset v = {a, b, c}) (hd : G.degree v = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hcard : ({a, b, c} : Finset V).card = 3 := by rw [← hN, card_neighborFinset_eq_degree, hd]
  have h2 : ∀ x y : V, ({x, y} : Finset V).card ≤ 2 := fun _ _ ↦ Finset.card_le_two
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; have := h2 a c; simp only [Finset.insert_idem] at hcard; omega
  · rintro rfl; have := h2 a b
    have heq : ({a, b, a} : Finset V) = {a, b} := by ext; simp [or_comm]
    rw [heq] at hcard; omega
  · rintro rfl; have := h2 a b
    have heq : ({a, b, b} : Finset V) = {a, b} := by ext; simp
    rw [heq] at hcard; omega

private lemma neighborFinset_eq_singleton_of_degree_one {G : SimpleGraph V} [G.LocallyFinite]
    {v u : V} (hd : G.degree v = 1) (hvu : G.Adj v u) : G.neighborFinset v = {u} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr hvu))
    (by rw [card_neighborFinset_eq_degree, hd, Finset.card_singleton])).symm

private lemma neighborFinset_eq_pair [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {v a b : V} (hd : G.degree v = 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    G.neighborFinset v = {a, b} :=
  (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption)
    (by rw [card_neighborFinset_eq_degree, hd, Finset.card_pair hab])).symm

private lemma neighborFinset_eq_triple [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {v a b c : V} (hd : G.degree v = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) :
    G.neighborFinset v = {a, b, c} :=
  (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption)
    (by rw [card_neighborFinset_eq_degree, hd, card_triple hab hac hbc])).symm

private lemma exists_other_neighbor_of_degree_two [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {v a : V} (hd : G.degree v = 2) (ha : G.Adj v a) :
    ∃ b : V, b ≠ a ∧ G.Adj v b ∧ G.neighborFinset v = {a, b} := by
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr ha),
      card_neighborFinset_eq_degree, hd]; omega : 0 < ((G.neighborFinset v).erase a).card)
  obtain ⟨hba, hvb⟩ := Finset.mem_erase.mp hb
  rw [mem_neighborFinset] at hvb
  exact ⟨b, hba, hvb, neighborFinset_eq_pair hd hba.symm ha hvb⟩

private lemma exists_third_neighbor_of_degree_three [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {v a b : V} (hd : G.degree v = 3) (hab : a ≠ b)
    (ha : G.Adj v a) (hb : G.Adj v b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj v c ∧ G.neighborFinset v = {a, b, c} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hd, Finset.card_pair hab]
    omega : 0 < (G.neighborFinset v \ ({a, b} : Finset V)).card)
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hc
  exact ⟨c, hc.2.1, hc.2.2, hc.1,
    neighborFinset_eq_triple hd hab (Ne.symm hc.2.1) (Ne.symm hc.2.2) ha hb hc.1⟩

private lemma exists_two_other_neighbors_of_degree_three [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {v a : V} (hd : G.degree v = 3) (ha : G.Adj v a) :
    ∃ b c : V, b ≠ c ∧ b ≠ a ∧ c ≠ a ∧ G.Adj v b ∧ G.Adj v c ∧
      G.neighborFinset v = {a, b, c} := by
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr ha),
      card_neighborFinset_eq_degree, hd]; omega : 0 < ((G.neighborFinset v).erase a).card)
  obtain ⟨hba, hvb⟩ := Finset.mem_erase.mp hb; rw [mem_neighborFinset] at hvb
  obtain ⟨c, hca, hcb, hvc, hNv⟩ := exists_third_neighbor_of_degree_three hd hba.symm ha hvb
  exact ⟨b, c, hcb.symm, hba, hca, hvb, hvc, hNv⟩

private lemma ne_of_deg1_ne_neighbor {G : SimpleGraph V} [G.LocallyFinite]
    {v w u u' : V} (hNv : G.neighborFinset v = {u}) (hwu' : G.Adj w u') (hu : u ≠ u') :
    v ≠ w := by
  rintro rfl; have := (mem_neighborFinset _ _ _).mpr hwu'
  rw [hNv, Finset.mem_singleton] at this; exact hu this.symm

private lemma not_adj_of_singleton {G : SimpleGraph V} [G.LocallyFinite]
    {v u w : V} (hNv : G.neighborFinset v = {u}) (hwu : w ≠ u) : ¬ G.Adj v w := fun h ↦ by
  have := (mem_neighborFinset _ _ _).mpr h; rw [hNv, Finset.mem_singleton] at this; exact hwu this

private lemma not_adj_of_pair [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {v a b w : V} (hNv : G.neighborFinset v = {a, b}) (hwa : w ≠ a) (hwb : w ≠ b) :
    ¬ G.Adj v w := fun h ↦ by
  have := (mem_neighborFinset _ _ _).mpr h
  rw [hNv, Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim hwa hwb

private lemma not_adj_of_triple [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {v a b c w : V} (hNv : G.neighborFinset v = {a, b, c})
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) : ¬ G.Adj v w := fun h ↦ by
  have := (mem_neighborFinset _ _ _).mpr h
  rw [hNv] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h1 | h1 | h1 <;> [exact hwa h1; exact hwb h1; exact hwc h1]

private lemma isIndepSet_singleton {G : SimpleGraph V} (a : V) :
    G.IsIndepSet (({a} : Finset V) : Set V) := by simp [IsIndepSet]

private lemma isIndepSet_insert [DecidableEq V] {G : SimpleGraph V} {a : V} {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (ha : ∀ b ∈ S, ¬ G.Adj a b) :
    G.IsIndepSet ((insert a S : Finset V) : Set V) := by
  intro x hx y hy hxy hadj
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact hxy rfl
  · exact ha y hy hadj
  · exact ha x hx hadj.symm
  · exact hS hx hy hxy hadj

private lemma isIndepSet_pair [DecidableEq V] {G : SimpleGraph V} {a b : V} (h : ¬ G.Adj a b) :
    G.IsIndepSet (({a, b} : Finset V) : Set V) :=
  isIndepSet_insert (isIndepSet_singleton b) fun _ hx ↦ by rw [Finset.mem_singleton] at hx; rwa [hx]

private lemma sub1 {s U : Finset V} {a : V} (h : s = {a}) (ha : a ∈ U) : s ⊆ U := by
  rw [h]; exact Finset.singleton_subset_iff.mpr ha

private lemma sub2 [DecidableEq V] {s U : Finset V} {a b : V} (h : s = {a, b})
    (ha : a ∈ U) (hb : b ∈ U) : s ⊆ U := by
  rw [h]; exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩

private lemma sub3 [DecidableEq V] {s U : Finset V} {a b c : V} (h : s = {a, b, c})
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : s ⊆ U := by
  rw [h]
  exact Finset.insert_subset_iff.mpr ⟨ha,
    Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hc⟩⟩

private lemma finsetClosedNeighborFinset_insert [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (a : V) (S : Finset V) :
    G.finsetClosedNeighborFinset (insert a S) =
      insert a (G.neighborFinset a) ∪ G.finsetClosedNeighborFinset S := by
  ext w
  simp only [G.mem_finsetClosedNeighborFinset, Finset.mem_union, Finset.mem_insert,
    mem_neighborFinset]
  grind

private lemma setWeight_deg_partition [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {D₁ D₂ D₃ : Finset V}
    (h1 : ∀ v ∈ D₁, G.degree v = 1) (h2 : ∀ v ∈ D₂, G.degree v = 2)
    (h3 : ∀ v ∈ D₃, G.degree v = 3) :
    setWeight G (D₁ ∪ D₂ ∪ D₃) = 9 * D₁.card + 6 * D₂.card + 5 * D₃.card := by
  have hd12 : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun v h₁ h₂ ↦ by
    have := h1 v h₁; have := h2 v h₂; omega
  have hd123 : Disjoint (D₁ ∪ D₂) D₃ := Finset.disjoint_left.mpr fun v h₁₂ h₃ ↦ by
    have := h3 v h₃
    rcases Finset.mem_union.mp h₁₂ with h₁ | h₂
    · have := h1 v h₁; omega
    · have := h2 v h₂; omega
  have hsum : ∀ (D : Finset V) (k : ℕ), (∀ v ∈ D, G.degree v = k) →
      setWeight G D = vertexWeightOfDegree k * D.card := fun D k hk ↦ by
    rw [setWeight_def]
    have hc : ∑ v ∈ D, vertexWeight G v = ∑ _v ∈ D, vertexWeightOfDegree k :=
      Finset.sum_congr rfl fun v hv ↦ by simp [vertexWeight_def, hk v hv]
    rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [setWeight_union_of_disjoint G hd123, setWeight_union_of_disjoint G hd12,
    hsum D₁ 1 h1, hsum D₂ 2 h2, hsum D₃ 3 h3]
  simp

private lemma setWeight_deg_one_two_three [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {v₁ a b : V} {D₃ : Finset V} (hv₁ : G.degree v₁ = 1) (ha : G.degree a = 2)
    (hb : G.degree b = 2) (hab : a ≠ b) (h3 : ∀ v ∈ D₃, G.degree v = 3) :
    setWeight G (({v₁} : Finset V) ∪ {a, b} ∪ D₃) = 21 + 5 * D₃.card := by
  have h := setWeight_deg_partition (G := G) (D₁ := {v₁}) (D₂ := {a, b}) (D₃ := D₃)
    (fun v hv ↦ by rw [Finset.mem_singleton] at hv; rw [hv]; exact hv₁)
    (fun v hv ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                   rcases hv with rfl | rfl <;> assumption) h3
  rw [h, Finset.card_singleton, Finset.card_pair hab]

private lemma cutNeighborCount_compl_le_sub_card [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {U A : Finset V} {u : V}
    (hA : A ⊆ G.neighborFinset u ∩ U) :
    cutNeighborCount G Uᶜ u ≤ G.degree u - A.card := by
  rw [cutNeighborCount_def]
  have hdisj : Disjoint (G.neighborFinset u ∩ Uᶜ) (G.neighborFinset u ∩ U) :=
    Finset.disjoint_left.mpr fun w h1 h2 ↦
      (Finset.mem_compl.mp (Finset.mem_inter.mp h1).2) (Finset.mem_inter.mp h2).2
  have hunion : (G.neighborFinset u ∩ Uᶜ) ∪ (G.neighborFinset u ∩ U) = G.neighborFinset u := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hsum : (G.neighborFinset u ∩ Uᶜ).card + (G.neighborFinset u ∩ U).card = G.degree u := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_neighborFinset_eq_degree]
  have hle := Finset.card_le_card hA; omega

private lemma cutNeighborCount_compl_le_sub_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {U : Finset V} {u a : V}
    (hua : G.Adj u a) (haU : a ∈ U) : cutNeighborCount G Uᶜ u ≤ G.degree u - 1 := by
  simpa using cutNeighborCount_compl_le_sub_card (G := G) (U := U) (A := {a}) (u := u)
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hua,
      haU⟩))

private lemma cutNeighborCount_compl_le_sub_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {U : Finset V} {u a b : V}
    (hab : a ≠ b) (hua : G.Adj u a) (hub : G.Adj u b) (haU : a ∈ U) (hbU : b ∈ U) :
    cutNeighborCount G Uᶜ u ≤ G.degree u - 2 := by
  have h := cutNeighborCount_compl_le_sub_card (G := G) (U := U) (A := {a, b}) (u := u)
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hua, haU⟩
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hub, hbU⟩)
  rwa [Finset.card_pair hab] at h

private lemma sum_cutNeighborCount_compl_eq_subset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {U B : Finset V} (hBU : B ⊆ U)
    (hzero : ∀ u ∈ U, u ∉ B → G.neighborFinset u ⊆ U) :
    ∑ u ∈ U, cutNeighborCount G Uᶜ u = ∑ u ∈ B, cutNeighborCount G Uᶜ u := by
  symm
  refine Finset.sum_subset hBU fun u huU huB ↦ ?_
  rw [cutNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw; simp only [Finset.mem_inter, Finset.mem_compl] at hw
  exact hw.2 (hzero u huU huB hw.1)

private lemma weightChange_le_sum_of_cut_le_one [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hsub : IsSubcubic G) {U E : Finset V}
    (hcut : ∀ w : ↑(U : Set V)ᶜ, cutNeighborCount G U w.1 ≤ 1)
    (hE : ∀ w : ↑(U : Set V)ᶜ, ∀ u ∈ U, G.Adj w.1 u → w.1 ∈ E) :
    weightChange G U ≤
      ∑ v ∈ E, (vertexWeightOfDegree (G.degree v - 1) - vertexWeightOfDegree (G.degree v)) := by
  classical
  let g : V → ℕ := fun v ↦
    vertexWeightOfDegree (G.degree v - 1) - vertexWeightOfDegree (G.degree v)
  rw [weightChange_eq_sum_vertexWeightOfDegree G hsub U]
  calc
    ∑ w : ↑(U : Set V)ᶜ,
        (vertexWeightOfDegree (G.degree w.1 - cutNeighborCount G U w.1) -
          vertexWeightOfDegree (G.degree w.1))
        ≤ ∑ w : ↑(U : Set V)ᶜ, if w.1 ∈ E then g w.1 else 0 :=
      Finset.sum_le_sum fun w _ ↦ by
        by_cases hk0 : cutNeighborCount G U w.1 = 0
        · simp [hk0]
        · have hk1 : cutNeighborCount G U w.1 = 1 := by have := hcut w; omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← cutNeighborCount_def]; omega :
            0 < (G.neighborFinset w.1 ∩ U).card)
          simp only [Finset.mem_inter, mem_neighborFinset] at hu
          simp [hk1, hE w u hu.2 hu.1, g]
    _ = ∑ v ∈ Finset.univ.filter (fun v ↦ v ∉ U), if v ∈ E then g v else 0 :=
      Finset.sum_bij (fun w _ ↦ w.1)
        (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w.1, w.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    _ ≤ ∑ v ∈ (Finset.univ : Finset V), if v ∈ E then g v else 0 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ v ∈ E, g v := by simp [Finset.sum_ite_mem]

private lemma weightChange_le_eight_of_two_boundary [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hsub : IsSubcubic G) {U : Finset V} {b₁ b₂ : V}
    (hb₁ : b₁ ∈ U) (hb₂ : b₂ ∈ U) (hzero : ∀ u ∈ U, u ≠ b₁ → u ≠ b₂ → G.neighborFinset u ⊆ U)
    (hc1 : cutNeighborCount G Uᶜ b₁ ≤ 1) (hc2 : cutNeighborCount G Uᶜ b₂ ≤ 1)
    (hd1 : ∀ w ∉ U, G.Adj b₁ w → 2 ≤ G.degree w)
    (hd2 : ∀ w ∉ U, G.Adj b₂ w → 2 ≤ G.degree w) :
    weightChange G U ≤ 8 := by
  classical
  have hsum_compl : ∑ v : ↑(U : Set V)ᶜ, cutNeighborCount G U v.1 ≤ 2 := by
    rw [sum_cutNeighborCount_eq, sum_cutNeighborCount_compl_eq_subset (B := {b₁, b₂})
      (sub2 rfl hb₁ hb₂)
      (fun u huU huB ↦ hzero u huU (fun h ↦ huB (by simp [h])) (fun h ↦ huB (by simp [h])))]
    by_cases h12 : b₁ = b₂
    · subst h12; simp; omega
    · rw [Finset.sum_pair h12]; omega
  rw [weightChange_eq_sum_vertexWeightOfDegree G hsub U]
  calc
    ∑ v : ↑(U : Set V)ᶜ,
        (vertexWeightOfDegree (G.degree v.1 - cutNeighborCount G U v.1) -
          vertexWeightOfDegree (G.degree v.1))
        ≤ ∑ v : ↑(U : Set V)ᶜ, 4 * cutNeighborCount G U v.1 :=
      Finset.sum_le_sum fun v _ ↦ by
        by_cases hk0 : cutNeighborCount G U v.1 = 0
        · simp [hk0]
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← cutNeighborCount_def]; omega :
            0 < (G.neighborFinset v.1 ∩ U).card)
          simp only [Finset.mem_inter, mem_neighborFinset] at hu
          have h2 : 2 ≤ G.degree v.1 := by
            by_cases h1 : u = b₁
            · exact hd1 v.1 v.2 (h1 ▸ hu.1.symm)
            · by_cases h2 : u = b₂
              · exact hd2 v.1 v.2 (h2 ▸ hu.1.symm)
              · exact absurd (hzero u hu.2 h1 h2 ((mem_neighborFinset _ _ _).mpr hu.1.symm)) v.2
          have h3 := (isSubcubic_def G).mp hsub v.1
          have hkd : cutNeighborCount G U v.1 ≤ G.degree v.1 := by
            have := induce_compl_degree_add_cutNeighborCount G U v; omega
          have hk2 : cutNeighborCount G U v.1 ≤ 2 := by
            have := Finset.single_le_sum (f := fun w : ↑(U : Set V)ᶜ ↦
              cutNeighborCount G U w.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v); omega
          set d := G.degree v.1; set k := cutNeighborCount G U v.1
          interval_cases d <;> interval_cases k <;> simp
    _ = 4 * ∑ v : ↑(U : Set V)ᶜ, cutNeighborCount G U v.1 := by rw [← Finset.mul_sum]
    _ ≤ 8 := by omega

end Helpers

/-! ### 2. Minimal-Counterexample Local Structural Corollaries -/

namespace IsMinimalCounterexample

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

private lemma degree_eq_three_of_adj_pendant_hub (hG : IsMinimalCounterexample G)
    {u v₁ w : V} (hdu : G.degree u = 3) (huv₁ : G.Adj u v₁) (hdv₁ : G.degree v₁ = 1)
    (huw : G.Adj u w) (hwv₁ : w ≠ v₁) : G.degree w = 3 := by
  have h1 := hG.one_le_degree w; have h3 := (isSubcubic_def G).mp hG.isSubcubic w
  have hne1 : G.degree w ≠ 1 := fun hdw1 ↦ by
    classical
    have hsub : ({v₁, w} : Finset V) ⊆ degreeNeighborFinset G 1 u := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> rw [mem_degreeNeighborFinset]
      · exact ⟨huv₁, hdv₁⟩
      · exact ⟨huw, hdw1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hwv₁.symm, ← degreeNeighborCount_def] at hcard
    have hle1 := hG.degreeNeighborCount_one_le_one u; omega
  have hne2 : G.degree w ≠ 2 := fun hdw2 ↦
    hG.not_degree_three_with_one_and_two_neighbor hdu huv₁ hdv₁ huw hdw2
  omega

private lemma degreeNeighborCount_one_eq_zero_of_adj_deg2 (hG : IsMinimalCounterexample G)
    {v w : V} (hdv : G.degree v = 3) (hvw : G.Adj v w) (hdw : G.degree w = 2) :
    degreeNeighborCount G 1 v = 0 := by
  by_contra hne
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degreeNeighborCount_def]; omega :
    0 < (degreeNeighborFinset G 1 v).card)
  rw [mem_degreeNeighborFinset] at hu
  exact hG.not_degree_three_with_one_and_two_neighbor hdv hu.1 hu.2 hvw hdw

private lemma degree_eq_two_of_path_from_pendant (hG : IsMinimalCounterexample G)
    {u₁ v₁ x w : V} (hdu₁ : G.degree u₁ = 3) (hu₁v₁ : G.Adj u₁ v₁) (hdv₁ : G.degree v₁ = 1)
    (hu₁x : G.Adj u₁ x) (hdx : G.degree x = 3) (hx_no1 : degreeNeighborCount G 1 x = 0)
    (hxw : G.Adj x w) (hwu₁ : w ≠ u₁) : G.degree w = 2 := by
  have h1 := hG.one_le_degree w; have h3 := (isSubcubic_def G).mp hG.isSubcubic w
  have hne1 : G.degree w ≠ 1 := fun hdw1 ↦ by
    have : 1 ≤ degreeNeighborCount G 1 x := by
      rw [degreeNeighborCount_def]
      exact Finset.card_pos.mpr ⟨w, (mem_degreeNeighborFinset _ _ _ _).mpr ⟨hxw, hdw1⟩⟩
    omega
  have hne3 : G.degree w ≠ 3 := fun hdw3 ↦
    hG.not_path_three_three_three_with_one_neighbor hwu₁.symm hu₁x hxw hdu₁ hdx hdw3 hu₁v₁ hdv₁
      hx_no1
  omega

private lemma two_le_degree_of_no_deg1_neighbor (hG : IsMinimalCounterexample G)
    {u w : V} (hu_no1 : degreeNeighborCount G 1 u = 0) (huw : G.Adj u w) : 2 ≤ G.degree w := by
  have h1 := hG.one_le_degree w
  by_contra hlt2
  have : 1 ≤ degreeNeighborCount G 1 u := by
    rw [degreeNeighborCount_def]
    exact Finset.card_pos.mpr ⟨w, (mem_degreeNeighborFinset _ _ _ _).mpr ⟨huw, by omega⟩⟩
  omega

private lemma two_le_degree_of_adj_deg2 (hG : IsMinimalCounterexample G)
    {u w : V} (hdu : G.degree u = 2) (huw : G.Adj u w) : 2 ≤ G.degree w := by
  have h1 := hG.one_le_degree w
  by_contra hlt2
  exact hG.not_degree_one_adj_degree_le_two (by omega) huw.symm (by omega)

/-! ### 3. Case 1: Adjacent Pendant-Bearing $3$-Vertices -/

private lemma case1_subcase_y_in_X [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₁ u₂ v₁ v₂ x x₁ x₂ y y₁ y₂ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x}) (hNu₂ : G.neighborFinset u₂ = {v₂, y, u₁})
    (hNx : G.neighborFinset x = {u₁, x₁, x₂}) (hNy : G.neighborFinset y = {u₂, y₁, y₂})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3)
    (hdv₁ : G.degree v₁ = 1) (hdv₂ : G.degree v₂ = 1)
    (hdx : G.degree x = 3) (hdx₁ : G.degree x₁ = 2) (hdx₂ : G.degree x₂ = 2)
    (hdy : G.degree y = 3) (hxy : x ≠ y)
    (hy₁_notD : y₁ ∉ ({u₁, u₂, v₁, v₂} : Finset V))
    (hy₁x : y₁ ≠ x) (hy₁y : y₁ ≠ y)
    (hx₁_adj_y₁ : G.Adj x₁ y₁) (hy₁_adj_y : G.Adj y₁ y)
    (hy_t1 : degreeNeighborCount G 1 y = 1) : False := by
  have ⟨hu₁v₁, hu₁u₂, hu₁x⟩ := adj_of_triple hNu₁
  have ⟨hu₂v₂, hu₂y, _⟩ := adj_of_triple hNu₂
  have ⟨_, hxx₁, hxx₂⟩ := adj_of_triple hNx
  have ⟨_, _, hyy₂⟩ := adj_of_triple hNy
  have ⟨_, _, hu₂x⟩ := ne_of_neighborFinset_triple hNu₁ hdu₁
  have ⟨_, _, hyu₁⟩ := ne_of_neighborFinset_triple hNu₂ hdu₂
  have ⟨_, _, hx₁x₂⟩ := ne_of_neighborFinset_triple hNx hdx
  have hNv₁ := neighborFinset_eq_singleton_of_degree_one hdv₁ hu₁v₁.symm
  have hNv₂ := neighborFinset_eq_singleton_of_degree_one hdv₂ hu₂v₂.symm
  have hdy₁_ne1 : G.degree y₁ ≠ 1 := fun h1 ↦
    hG.not_degree_one_adj_degree_le_two h1 hx₁_adj_y₁.symm (by omega)
  have hdy₂ : G.degree y₂ = 1 := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [← degreeNeighborCount_def]; omega :
      0 < (degreeNeighborFinset G 1 y).card)
    rw [mem_degreeNeighborFinset] at hw
    have hw_mem : w ∈ G.neighborFinset y := (mem_neighborFinset _ _ _).mpr hw.1
    rw [hNy] at hw_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl | rfl <;> [omega; exact absurd hw.2 hdy₁_ne1; exact hw.2]
  have hNy₂ := neighborFinset_eq_singleton_of_degree_one hdy₂ hyy₂.symm
  have hdy₁ := hG.degree_eq_three_of_adj_pendant_hub hdy hyy₂ hdy₂ hy₁_adj_y.symm
    (fun h ↦ hdy₁_ne1 (h ▸ hdy₂))
  have hy₁_no1 := hG.degreeNeighborCount_one_eq_zero_of_adj_deg2 hdy₁ hx₁_adj_y₁.symm hdx₁
  have hNx₁ := neighborFinset_eq_pair hdx₁ hy₁x.symm hxx₁.symm hx₁_adj_y₁
  have hnot_xy : ¬ G.Adj x y := fun hadj ↦
    not_two_common_neighbors_of_isC4Free hG.isC4Free hu₂x.symm hyu₁.symm
      hu₁x.symm hu₁u₂.symm hadj hu₂y
  have hv₁v₂ := ne_of_deg1_ne_neighbor hNv₁ hu₂v₂.symm hu₁u₂.ne
  have hv₁y₂ := ne_of_deg1_ne_neighbor hNv₁ hyy₂.symm hyu₁.symm
  have hv₂y₂ := ne_of_deg1_ne_neighbor hNv₂ hyy₂.symm hu₂y.ne
  have hy₁u₁ : y₁ ≠ u₁ := fun h ↦ hy₁_notD (by simp [h])
  have hy₁u₂ : y₁ ≠ u₂ := fun h ↦ hy₁_notD (by simp [h])
  let S : Finset V := {x, v₁, v₂, y}
  have hS_card : S.card = 4 :=
    card_quad (by rintro rfl; omega) (by rintro rfl; omega) hxy hv₁v₂ (by rintro rfl; omega)
      (by rintro rfl; omega)
  have hS_indep : G.IsIndepSet (S : Set V) := by
    refine isIndepSet_insert (isIndepSet_insert
      (isIndepSet_pair (not_adj_of_singleton hNv₂ hu₂y.ne.symm)) ?_) ?_
    · intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact not_adj_of_singleton hNv₁ (by rintro rfl; omega)
      · exact not_adj_of_singleton hNv₁ hyu₁
    · intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact fun h ↦ not_adj_of_singleton hNv₁ hu₁x.ne.symm h.symm
      · exact fun h ↦ not_adj_of_singleton hNv₂ hu₂x.symm h.symm
      · exact hnot_xy
  let D₁ : Finset V := {v₁, v₂, y₂}
  let D₂ : Finset V := {x₁, x₂}
  let D₃ : Finset V := {x, u₁, u₂, y, y₁}
  let U : Finset V := D₁ ∪ D₂ ∪ D₃
  have hU_eq : G.finsetClosedNeighborFinset S = U := by
    simp only [S, finsetClosedNeighborFinset_insert, G.finsetClosedNeighborFinset_singleton,
      closedNeighborFinset_def, hNx, hNv₁, hNv₂, hNy]
    ext w; simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hwU : setWeight G U = 64 := by
    have h := setWeight_deg_partition (G := G) (D₁ := D₁) (D₂ := D₂) (D₃ := D₃)
      (fun v hv ↦ by simp only [D₁, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl | rfl <;> assumption)
      (fun v hv ↦ by simp only [D₂, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl <;> assumption)
      (fun v hv ↦ by simp only [D₃, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
    have h3 : D₃.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hu₁x.ne.symm, hu₂x.symm, hxy, hy₁x.symm]),
        card_quad hu₁u₂.ne hyu₁.symm hy₁u₁.symm hu₂y.ne hy₁u₂.symm hy₁y.symm]
    rw [h, card_triple hv₁v₂ hv₁y₂ hv₂y₂, Finset.card_pair hx₁x₂, h3]
  have hwc : weightChange G U ≤ 8 := by
    refine weightChange_le_eight_of_two_boundary hG.isSubcubic (b₁ := x₂) (b₂ := y₁)
      (by simp [U, D₂]) (by simp [U, D₃]) ?_ ?_ ?_
      (fun _ _ h ↦ hG.two_le_degree_of_adj_deg2 hdx₂ h)
      (fun _ _ h ↦ hG.two_le_degree_of_no_deg1_neighbor hy₁_no1 h)
    · intro u huU hu1 hu2
      simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at huU
      rcases huU with ((rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl)
      · exact sub1 hNv₁ (by simp [U, D₃])
      · exact sub1 hNv₂ (by simp [U, D₃])
      · exact sub1 hNy₂ (by simp [U, D₃])
      · exact sub2 hNx₁ (by simp [U, D₃]) (by simp [U, D₃])
      · exact absurd rfl hu1
      · exact sub3 hNx (by simp [U, D₃]) (by simp [U, D₂]) (by simp [U, D₂])
      · exact sub3 hNu₁ (by simp [U, D₁]) (by simp [U, D₃]) (by simp [U, D₃])
      · exact sub3 hNu₂ (by simp [U, D₁]) (by simp [U, D₃]) (by simp [U, D₃])
      · exact sub3 hNy (by simp [U, D₃]) (by simp [U, D₃]) (by simp [U, D₁])
      · exact absurd rfl hu2
    · have := cutNeighborCount_compl_le_sub_one (U := U) hxx₂.symm (by simp [U, D₃]); omega
    · have := cutNeighborCount_compl_le_sub_two (U := U) (by rintro rfl; omega : x₁ ≠ y)
        hx₁_adj_y₁.symm hy₁_adj_y (by simp [U, D₂]) (by simp [U, D₃]); omega
  have hkey := hG.keyLemma (S := S) ⟨x, by simp [S]⟩ hS_indep
  rw [hU_eq, hwU, hS_card] at hkey; omega

private lemma case1_subcase_y_not_in_X [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₁ u₂ v₁ v₂ x x₁ x₂ y y₁ y₂ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x}) (hNu₂ : G.neighborFinset u₂ = {v₂, y, u₁})
    (hNx : G.neighborFinset x = {u₁, x₁, x₂}) (hNy : G.neighborFinset y = {u₂, y₁, y₂})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3)
    (hdv₁ : G.degree v₁ = 1) (hdv₂ : G.degree v₂ = 1)
    (hdx : G.degree x = 3) (hdx₁ : G.degree x₁ = 2) (hdx₂ : G.degree x₂ = 2)
    (hdy : G.degree y = 3) (hxy : x ≠ y)
    (hx₁_notD : x₁ ∉ ({u₁, u₂, v₁, v₂} : Finset V))
    (hy₁_notD : y₁ ∉ ({u₁, u₂, v₁, v₂} : Finset V))
    (hy₁x : y₁ ≠ x) (hx₁y : x₁ ≠ y) (hx₁y₁ : x₁ ≠ y₁)
    (hx₁_adj_y₁ : G.Adj x₁ y₁) (hy₁_adj_y : G.Adj y₁ y)
    (hy_no1 : degreeNeighborCount G 1 y = 0) : False := by
  have ⟨hu₁v₁, hu₁u₂, hu₁x⟩ := adj_of_triple hNu₁
  have ⟨hu₂v₂, hu₂y, _⟩ := adj_of_triple hNu₂
  have ⟨_, hxx₁, _⟩ := adj_of_triple hNx
  have ⟨_, _, hu₂x⟩ := ne_of_neighborFinset_triple hNu₁ hdu₁
  have ⟨_, _, hyu₁⟩ := ne_of_neighborFinset_triple hNu₂ hdu₂
  have hNv₁ := neighborFinset_eq_singleton_of_degree_one hdv₁ hu₁v₁.symm
  have hNv₂ := neighborFinset_eq_singleton_of_degree_one hdv₂ hu₂v₂.symm
  have hy₁u₂ : y₁ ≠ u₂ := fun h ↦ hy₁_notD (by simp [h])
  have hdy₁ := hG.degree_eq_two_of_path_from_pendant hdu₂ hu₂v₂ hdv₂ hu₂y hdy hy_no1
    hy₁_adj_y.symm hy₁u₂
  have hNx₁ := neighborFinset_eq_pair hdx₁ hy₁x.symm hxx₁.symm hx₁_adj_y₁
  have hNy₁ := neighborFinset_eq_pair hdy₁ hx₁y hx₁_adj_y₁.symm hy₁_adj_y
  have hv₁v₂ := ne_of_deg1_ne_neighbor hNv₁ hu₂v₂.symm hu₁u₂.ne
  let S : Finset V := {x₁, v₁, u₂}
  have hS_card : S.card = 3 :=
    card_triple (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)
  have hS_indep : G.IsIndepSet (S : Set V) := by
    refine isIndepSet_insert (isIndepSet_pair (not_adj_of_singleton hNv₁ hu₁u₂.ne.symm)) ?_
    intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact fun h ↦ not_adj_of_singleton hNv₁ (fun h1 ↦ hx₁_notD (by simp [h1])) h.symm
    · exact fun h ↦ not_adj_of_triple hNu₂ (fun h1 ↦ hx₁_notD (by simp [h1])) hx₁y
        (fun h1 ↦ hx₁_notD (by simp [h1])) h.symm
  let D₁ : Finset V := {v₁, v₂}
  let D₂ : Finset V := {x₁, y₁}
  let D₃ : Finset V := {x, u₁, u₂, y}
  let U : Finset V := D₁ ∪ D₂ ∪ D₃
  have hU_eq : G.finsetClosedNeighborFinset S = U := by
    simp only [S, finsetClosedNeighborFinset_insert, G.finsetClosedNeighborFinset_singleton,
      closedNeighborFinset_def, hNx₁, hNv₁, hNu₂]
    ext w; simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hwU : setWeight G U = 50 := by
    have h := setWeight_deg_partition (G := G) (D₁ := D₁) (D₂ := D₂) (D₃ := D₃)
      (fun v hv ↦ by simp only [D₁, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl <;> assumption)
      (fun v hv ↦ by simp only [D₂, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl <;> assumption)
      (fun v hv ↦ by simp only [D₃, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl | rfl | rfl <;> assumption)
    rw [h, Finset.card_pair hv₁v₂, Finset.card_pair hx₁y₁,
      card_quad hu₁x.ne.symm hu₂x.symm hxy hu₁u₂.ne hyu₁.symm hu₂y.ne]
  have hwc : weightChange G U ≤ 8 := by
    refine weightChange_le_eight_of_two_boundary hG.isSubcubic (b₁ := x) (b₂ := y)
      (by simp [U, D₃]) (by simp [U, D₃]) ?_ ?_ ?_ ?_
      (fun _ _ h ↦ hG.two_le_degree_of_no_deg1_neighbor hy_no1 h)
    · intro u huU hu1 hu2
      simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at huU
      rcases huU with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)
      · exact sub1 hNv₁ (by simp [U, D₃])
      · exact sub1 hNv₂ (by simp [U, D₃])
      · exact sub2 hNx₁ (by simp [U, D₃]) (by simp [U, D₂])
      · exact sub2 hNy₁ (by simp [U, D₂]) (by simp [U, D₃])
      · exact absurd rfl hu1
      · exact sub3 hNu₁ (by simp [U, D₁]) (by simp [U, D₃]) (by simp [U, D₃])
      · exact sub3 hNu₂ (by simp [U, D₁]) (by simp [U, D₃]) (by simp [U, D₃])
      · exact absurd rfl hu2
    · have := cutNeighborCount_compl_le_sub_two (U := U) (by rintro rfl; omega : u₁ ≠ x₁)
        hu₁x.symm hxx₁ (by simp [U, D₃]) (by simp [U, D₂]); omega
    · have := cutNeighborCount_compl_le_sub_two (U := U) hy₁u₂.symm
        hu₂y.symm hy₁_adj_y.symm (by simp [U, D₃]) (by simp [U, D₂]); omega
    · intro w hwU hxw
      have hmem := (mem_neighborFinset _ _ _).mpr hxw
      rw [hNx] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> [exact absurd (by simp [U, D₃]) hwU;
        exact absurd (by simp [U, D₂]) hwU; omega]
  have hkey := hG.keyLemma (S := S) ⟨x₁, by simp [S]⟩ hS_indep
  rw [hU_eq, hwU, hS_card] at hkey; omega

private lemma not_case1 [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₁ u₂ v₁ x x₁ x₂ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x}) (hNx : G.neighborFinset x = {u₁, x₁, x₂})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3) (hdv₁ : G.degree v₁ = 1)
    (hdx : G.degree x = 3) (hdx₁ : G.degree x₁ = 2) (hdx₂ : G.degree x₂ = 2)
    (hNxu₂ : ¬ G.Adj x u₂) (hu₂_t1 : degreeNeighborCount G 1 u₂ = 1) : False := by
  have ⟨_, hu₁u₂, _⟩ := adj_of_triple hNu₁
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by rw [← degreeNeighborCount_def]; omega :
    0 < (degreeNeighborFinset G 1 u₂).card)
  rw [mem_degreeNeighborFinset] at hv₂; obtain ⟨hu₂v₂, hdv₂⟩ := hv₂
  obtain ⟨y, hyv₂, _, hu₂y, hNu₂'⟩ :=
    exists_third_neighbor_of_degree_three hdu₂ (by rintro rfl; omega : v₂ ≠ u₁) hu₂v₂ hu₁u₂.symm
  have hNu₂ : G.neighborFinset u₂ = {v₂, y, u₁} := by rw [hNu₂']; ext; simp; grind
  have hdy := hG.degree_eq_three_of_adj_pendant_hub hdu₂ hu₂v₂ hdv₂ hu₂y hyv₂
  have hxy : x ≠ y := fun h ↦ hNxu₂ (h ▸ hu₂y.symm)
  obtain ⟨x₁', y₁, hx₁'_notD, hy₁_notD, _, hx₁'y, hy₁x, hy₁y, hx₁'y₁, hxx₁', hx₁'y₁_adj,
    hy₁y_adj⟩ :=
    hG.case1_exists_six_cycle hNu₁ hNu₂ hdu₁ hdu₂ hdv₁ hdv₂ hxy
  have hx₁'_mem := (mem_neighborFinset _ _ _).mpr hxx₁'
  rw [hNx] at hx₁'_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁'_mem
  have hcore : ∀ {a b : V}, G.neighborFinset x = {u₁, a, b} →
      G.degree a = 2 → G.degree b = 2 →
      a ∉ ({u₁, u₂, v₁, v₂} : Finset V) → a ≠ y → a ≠ y₁ → G.Adj a y₁ → False := by
    intro a b hNx' hda hdb ha_notD hay hay₁ hay₁_adj
    have hy₁u₂ : y₁ ≠ u₂ := fun h ↦ hy₁_notD (by simp [h])
    obtain ⟨y₂, _, _, _, hNy⟩ :=
      exists_third_neighbor_of_degree_three hdy hy₁u₂.symm hu₂y.symm hy₁y_adj.symm
    have ht1_le := hG.degreeNeighborCount_one_le_one y
    rcases (by omega : degreeNeighborCount G 1 y = 1 ∨ degreeNeighborCount G 1 y = 0) with h1 | h0
    · exact hG.case1_subcase_y_in_X hNu₁ hNu₂ hNx' hNy hdu₁ hdu₂ hdv₁ hdv₂ hdx hda hdb hdy hxy
        hy₁_notD hy₁x hy₁y hay₁_adj hy₁y_adj h1
    · exact hG.case1_subcase_y_not_in_X hNu₁ hNu₂ hNx' hNy hdu₁ hdu₂ hdv₁ hdv₂ hdx hda hdb hdy hxy
        ha_notD hy₁_notD hy₁x hay hay₁ hay₁_adj hy₁y_adj h0
  rcases hx₁'_mem with h | rfl | rfl
  · exact hx₁'_notD (by simp [h])
  · exact hcore hNx hdx₁ hdx₂ hx₁'_notD hx₁'y hx₁'y₁ hx₁'y₁_adj
  · exact hcore (by rw [hNx]; ext; simp; grind) hdx₂ hdx₁ hx₁'_notD hx₁'y hx₁'y₁ hx₁'y₁_adj

/-! ### 4. Case 2: Non-Adjacent Pendant-Bearing $3$-Vertices -/

private lemma case2_exists_deg2_two_step [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₁ v₁ x u₂ x₁ x₂ x'₁ x'₂ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x}) (hNx : G.neighborFinset x = {u₁, x₁, x₂})
    (hNx₁ : G.neighborFinset x₁ = {x, x'₁}) (hNx₂ : G.neighborFinset x₂ = {x, x'₂})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3) (hdv₁ : G.degree v₁ = 1)
    (hdx : G.degree x = 3) (hdx₁ : G.degree x₁ = 2) (hdx₂ : G.degree x₂ = 2) :
    G.degree x'₁ = 2 ∨ G.degree x'₂ = 2 := by
  have ⟨hu₁v₁, hu₁u₂, hu₁x⟩ := adj_of_triple hNu₁
  have ⟨_, hxx₁, hxx₂⟩ := adj_of_triple hNx
  have ⟨_, hx₁x'₁⟩ := adj_of_pair hNx₁
  have ⟨_, hx₂x'₂⟩ := adj_of_pair hNx₂
  have ⟨_, _, hu₂x⟩ := ne_of_neighborFinset_triple hNu₁ hdu₁
  have ⟨_, _, hx₁x₂⟩ := ne_of_neighborFinset_triple hNx hdx
  have hxx'₁ := ne_of_neighborFinset_pair hNx₁ hdx₁
  have hNv₁ := neighborFinset_eq_singleton_of_degree_one hdv₁ hu₁v₁.symm
  have hdx'₁_ge2 := hG.two_le_degree_of_adj_deg2 hdx₁ hx₁x'₁
  have hdx'₂_ge2 := hG.two_le_degree_of_adj_deg2 hdx₂ hx₂x'₂
  have hdx'₁_le3 := (isSubcubic_def G).mp hG.isSubcubic x'₁
  have hdx'₂_le3 := (isSubcubic_def G).mp hG.isSubcubic x'₂
  by_contra hnot; push Not at hnot
  have hdx'₁ : G.degree x'₁ = 3 := by omega
  have hdx'₂ : G.degree x'₂ = 3 := by omega
  have hx'₁x'₂ : x'₁ ≠ x'₂ := fun h ↦
    not_two_common_neighbors_of_isC4Free hG.isC4Free hxx'₁ hx₁x₂ hxx₁ hx₁x'₁.symm hxx₂
      (h ▸ hx₂x'₂).symm
  have hx'₁u₂ : x'₁ ≠ u₂ := fun h ↦
    not_two_common_neighbors_of_isC4Free hG.isC4Free hu₂x.symm (by rintro rfl; omega : u₁ ≠ x₁)
      hu₁x.symm hu₁u₂.symm hxx₁ (h ▸ hx₁x'₁).symm
  have hx'₂u₂ : x'₂ ≠ u₂ := fun h ↦
    not_two_common_neighbors_of_isC4Free hG.isC4Free hu₂x.symm (by rintro rfl; omega : u₁ ≠ x₂)
      hu₁x.symm hu₁u₂.symm hxx₂ (h ▸ hx₂x'₂).symm
  let S : Finset V := {x, v₁}
  have hS_indep : G.IsIndepSet (S : Set V) :=
    isIndepSet_pair fun h ↦ not_adj_of_singleton hNv₁ hu₁x.ne.symm h.symm
  let D₁ : Finset V := {v₁}
  let D₂ : Finset V := {x₁, x₂}
  let D₃ : Finset V := {x, u₁}
  let U : Finset V := D₁ ∪ D₂ ∪ D₃
  have hU_eq : G.finsetClosedNeighborFinset S = U := by
    simp only [S, finsetClosedNeighborFinset_insert, G.finsetClosedNeighborFinset_singleton,
      closedNeighborFinset_def, hNx, hNv₁]
    ext w; simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hwU : setWeight G U = 31 := by
    have h := setWeight_deg_one_two_three (G := G) (D₃ := D₃) hdv₁ hdx₁ hdx₂ hx₁x₂
      (fun v hv ↦ by simp only [D₃, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl <;> assumption)
    rw [h, Finset.card_pair hu₁x.ne.symm]
  have hmem_ext : ∀ w : ↑(U : Set V)ᶜ, ∀ u ∈ U, G.Adj w.1 u →
      (u = x₁ ∧ w.1 = x'₁) ∨ (u = x₂ ∧ w.1 = x'₂) ∨ (u = u₁ ∧ w.1 = u₂) := by
    intro w u huU hwu
    simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with (hu | (hu | hu)) | (hu | hu) <;>
      (rw [hu] at hwu; have hm := (mem_neighborFinset _ _ _).mpr hwu.symm)
    · rw [hNv₁, Finset.mem_singleton] at hm; exact absurd (by rw [hm]; simp [U, D₃]) w.2
    · rw [hNx₁, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun h ↦ absurd (by rw [h]; simp [U, D₃]) w.2) fun h ↦ Or.inl ⟨hu, h⟩
    · rw [hNx₂, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun h ↦ absurd (by rw [h]; simp [U, D₃]) w.2) fun h ↦ Or.inr (Or.inl ⟨hu, h⟩)
    · rw [hNx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> exact absurd (by rw [h]; simp [U, D₂, D₃]) w.2
    · rw [hNu₁] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd (by rw [h]; simp [U, D₁]) w.2
      · exact Or.inr (Or.inr ⟨hu, h⟩)
      · exact absurd (by rw [h]; simp [U, D₃]) w.2
  have hwc_le := weightChange_le_sum_of_cut_le_one hG.isSubcubic (U := U) (E := {x'₁, x'₂, u₂})
    (fun w ↦ by
      rw [cutNeighborCount_def, Finset.card_le_one]
      intro a ha b hb; simp only [Finset.mem_inter, mem_neighborFinset] at ha hb
      rcases hmem_ext w a ha.2 ha.1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
        rcases hmem_ext w b hb.2 hb.1 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> grind)
    (fun w u huU hwu ↦ by
      rcases hmem_ext w u huU hwu with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h])
  rw [Finset.sum_insert (by simp [hx'₁x'₂, hx'₁u₂]), Finset.sum_pair hx'₂u₂,
    hdx'₁, hdx'₂, hdu₂] at hwc_le
  simp at hwc_le
  have hkey := hG.keyLemma (S := S) ⟨x, by simp [S]⟩ hS_indep
  rw [hU_eq, hwU, Finset.card_pair (by rintro rfl; omega : x ≠ v₁)] at hkey; omega

private lemma case2_2_x''1_ne_u2 [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₁ v₁ x u₂ x₁ x₂ y₁ y₂ x'₁ x''₁ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x}) (hNx : G.neighborFinset x = {u₁, x₁, x₂})
    (hNu₂ : G.neighborFinset u₂ = {u₁, y₁, y₂})
    (hNx₁ : G.neighborFinset x₁ = {x, x'₁}) (hNx'₁ : G.neighborFinset x'₁ = {x₁, x''₁})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3) (hdv₁ : G.degree v₁ = 1)
    (hdx : G.degree x = 3) (hdx₁ : G.degree x₁ = 2) (hdx₂ : G.degree x₂ = 2)
    (hdy₁ : G.degree y₁ = 2) (hdy₂ : G.degree y₂ = 2) (hdx'₁ : G.degree x'₁ = 2) :
    x''₁ ≠ u₂ := by
  rintro rfl
  have ⟨hu₁v₁, hu₁u₂, hu₁x⟩ := adj_of_triple hNu₁
  have ⟨_, hxx₁, _⟩ := adj_of_triple hNx
  have ⟨_, hx₁x'₁⟩ := adj_of_pair hNx₁
  have ⟨_, hx'₁u₂⟩ := adj_of_pair hNx'₁
  have ⟨_, _, hu₂x⟩ := ne_of_neighborFinset_triple hNu₁ hdu₁
  have hNv₁ := neighborFinset_eq_singleton_of_degree_one hdv₁ hu₁v₁.symm
  let S : Finset V := {u₁, x'₁}
  have hu₁x'₁ : u₁ ≠ x'₁ := by rintro rfl; omega
  have hS_indep : G.IsIndepSet (S : Set V) :=
    isIndepSet_pair (not_adj_of_triple hNu₁ (by rintro rfl; omega) (by rintro rfl; omega)
      (by rintro rfl; omega))
  let D₁ : Finset V := {v₁}
  let D₂ : Finset V := {x₁, x'₁}
  let D₃ : Finset V := {u₁, x, x''₁}
  let U : Finset V := D₁ ∪ D₂ ∪ D₃
  have hU_eq : G.finsetClosedNeighborFinset S = U := by
    simp only [S, finsetClosedNeighborFinset_insert, G.finsetClosedNeighborFinset_singleton,
      closedNeighborFinset_def, hNu₁, hNx'₁]
    ext w; simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hwU : setWeight G U = 36 := by
    have h := setWeight_deg_one_two_three (G := G) (D₃ := D₃) hdv₁ hdx₁ hdx'₁ hx₁x'₁.ne
      (fun v hv ↦ by simp only [D₃, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl | rfl <;> assumption)
    rw [h, card_triple hu₁x.ne hu₁u₂.ne hu₂x.symm]
  have hwc : weightChange G U ≤ 8 := by
    refine weightChange_le_eight_of_two_boundary hG.isSubcubic (b₁ := x) (b₂ := x''₁)
      (by simp [U, D₃]) (by simp [U, D₃]) ?_ ?_ ?_ ?_ ?_
    · intro u huU hu1 hu2
      simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at huU
      rcases huU with (rfl | (rfl | rfl)) | (rfl | rfl | rfl)
      · exact sub1 hNv₁ (by simp [U, D₃])
      · exact sub2 hNx₁ (by simp [U, D₃]) (by simp [U, D₂])
      · exact sub2 hNx'₁ (by simp [U, D₂]) (by simp [U, D₃])
      · exact sub3 hNu₁ (by simp [U, D₁]) (by simp [U, D₃]) (by simp [U, D₃])
      · exact absurd rfl hu1
      · exact absurd rfl hu2
    · have := cutNeighborCount_compl_le_sub_two (U := U) (by rintro rfl; omega : u₁ ≠ x₁)
        hu₁x.symm hxx₁ (by simp [U, D₃]) (by simp [U, D₂]); omega
    · have := cutNeighborCount_compl_le_sub_two (U := U) hu₁x'₁
        hu₁u₂.symm hx'₁u₂.symm (by simp [U, D₃]) (by simp [U, D₂]); omega
    · intro w hwU hxw
      have hmem := (mem_neighborFinset _ _ _).mpr hxw
      rw [hNx] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> [exact absurd (by simp [U, D₃]) hwU;
        exact absurd (by simp [U, D₂]) hwU; omega]
    · intro w hwU hu₂w
      have hmem := (mem_neighborFinset _ _ _).mpr hu₂w
      rw [hNu₂] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> [exact absurd (by simp [U, D₃]) hwU; omega; omega]
  have hkey := hG.keyLemma (S := S) ⟨u₁, by simp [S]⟩ hS_indep
  rw [hU_eq, hwU, Finset.card_pair hu₁x'₁] at hkey; omega

private lemma case2_2_adj_x''1_y2 [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₁ v₁ x u₂ x₁ x₂ y₁ y₂ x'₁ x'₂ y'₁ x''₁ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x}) (hNx : G.neighborFinset x = {u₁, x₁, x₂})
    (hNu₂ : G.neighborFinset u₂ = {u₁, y₁, y₂})
    (hNx₁ : G.neighborFinset x₁ = {x, x'₁}) (hNx₂ : G.neighborFinset x₂ = {x, x'₂})
    (hNy₁ : G.neighborFinset y₁ = {u₂, y'₁}) (hNx'₁ : G.neighborFinset x'₁ = {x₁, x''₁})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3) (hdv₁ : G.degree v₁ = 1)
    (hdx : G.degree x = 3) (hdx₁ : G.degree x₁ = 2) (hdx₂ : G.degree x₂ = 2)
    (hdy₁ : G.degree y₁ = 2) (hdy₂ : G.degree y₂ = 2)
    (hdx'₁ : G.degree x'₁ = 2) (hdy'₁ : G.degree y'₁ = 2) (hdx''₁ : G.degree x''₁ = 3)
    (hx_no1 : degreeNeighborCount G 1 x = 0) (hu₂_no1 : degreeNeighborCount G 1 u₂ = 0)
    (hnot_x' : ¬ G.Adj x'₁ x'₂)
    (hx''₁_ne_u₁ : x''₁ ≠ u₁) (hx''₁_ne_x : x''₁ ≠ x) (hx''₁_ne_u₂ : x''₁ ≠ u₂) :
    G.Adj x''₁ y₂ ∧ y₂ ∉ ({u₁, v₁, x, u₂, x'₁, x₁, x''₁} : Finset V) := by
  classical
  have ⟨hu₁v₁, hu₁u₂, hu₁x⟩ := adj_of_triple hNu₁
  have ⟨_, hxx₁, _⟩ := adj_of_triple hNx
  have ⟨_, hx₁x'₁⟩ := adj_of_pair hNx₁
  have ⟨_, hx'₁x''₁⟩ := adj_of_pair hNx'₁
  have ⟨_, _, hu₂x⟩ := ne_of_neighborFinset_triple hNu₁ hdu₁
  have hNv₁ := neighborFinset_eq_singleton_of_degree_one hdv₁ hu₁v₁.symm
  have hx''₁_no1 := hG.degreeNeighborCount_one_eq_zero_of_adj_deg2 hdx''₁ hx'₁x''₁.symm hdx'₁
  let S : Finset V := {u₁, x'₁}
  have hu₁x'₁ : u₁ ≠ x'₁ := by rintro rfl; omega
  have hS_indep : G.IsIndepSet (S : Set V) :=
    isIndepSet_pair (not_adj_of_triple hNu₁ (by rintro rfl; omega) (by rintro rfl; omega)
      (by rintro rfl; omega))
  let D₁ : Finset V := {v₁}
  let D₂ : Finset V := {x₁, x'₁}
  let D₃ : Finset V := {u₁, x, u₂, x''₁}
  let U : Finset V := D₁ ∪ D₂ ∪ D₃
  have hU_eq : G.finsetClosedNeighborFinset S = U := by
    simp only [S, finsetClosedNeighborFinset_insert, G.finsetClosedNeighborFinset_singleton,
      closedNeighborFinset_def, hNu₁, hNx'₁]
    ext w; simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hwU : setWeight G U = 41 := by
    have h := setWeight_deg_one_two_three (G := G) (D₃ := D₃) hdv₁ hdx₁ hdx'₁ hx₁x'₁.ne
      (fun v hv ↦ by simp only [D₃, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl | rfl | rfl <;> assumption)
    rw [h, card_quad hu₁x.ne hu₁u₂.ne hx''₁_ne_u₁.symm hu₂x.symm hx''₁_ne_x.symm hx''₁_ne_u₂.symm]
  have hzero : ∀ u ∈ U, u ∉ ({x, u₂, x''₁} : Finset V) → G.neighborFinset u ⊆ U := by
    intro u huU huB
    simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with (rfl | (rfl | rfl)) | (rfl | rfl | rfl | rfl)
    · exact sub1 hNv₁ (by simp [U, D₃])
    · exact sub2 hNx₁ (by simp [U, D₃]) (by simp [U, D₂])
    · exact sub2 hNx'₁ (by simp [U, D₂]) (by simp [U, D₃])
    · exact sub3 hNu₁ (by simp [U, D₁]) (by simp [U, D₃]) (by simp [U, D₃])
    · exact absurd (by simp) huB
    · exact absurd (by simp) huB
    · exact absurd (by simp) huB
  have hex_iso : ∃ w : ↑(U : Set V)ᶜ, G.degree w.1 ≤ cutNeighborCount G U w.1 := by
    by_contra hno_iso; push Not at hno_iso
    obtain ⟨z, hx''₁z, hdz⟩ := hG.exists_degree_three_neighbor x''₁
    have hz_notU : z ∉ U := fun hzU ↦ by
      simp only [U, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzU
      rcases hzU with (rfl | (rfl | rfl)) | (rfl | rfl | rfl | rfl)
      · omega
      · omega
      · omega
      · exact not_adj_of_triple hNu₁ (by rintro rfl; omega) hx''₁_ne_u₂ hx''₁_ne_x hx''₁z.symm
      · exact not_adj_of_triple hNx hx''₁_ne_u₁ (by rintro rfl; omega) (by rintro rfl; omega)
          hx''₁z.symm
      · exact not_adj_of_triple hNu₂ hx''₁_ne_u₁ (by rintro rfl; omega) (by rintro rfl; omega)
          hx''₁z.symm
      · exact hx''₁z.ne rfl
    let z' : ↑(U : Set V)ᶜ := ⟨z, hz_notU⟩
    have hz'_cut_pos : 1 ≤ cutNeighborCount G U z'.1 := by
      rw [cutNeighborCount_def]
      exact Finset.card_pos.mpr ⟨x''₁, Finset.mem_inter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr hx''₁z.symm, by simp [U, D₃]⟩⟩
    have hsum_cut : ∑ v : ↑(U : Set V)ᶜ, cutNeighborCount G U v.1 ≤ 5 := by
      rw [sum_cutNeighborCount_eq,
        sum_cutNeighborCount_compl_eq_subset (B := {x, u₂, x''₁})
          (sub3 rfl (by simp [U, D₃]) (by simp [U, D₃]) (by simp [U, D₃])) hzero,
        Finset.sum_insert (by simp [hu₂x.symm, hx''₁_ne_x.symm]), Finset.sum_pair hx''₁_ne_u₂.symm]
      have hcx := cutNeighborCount_compl_le_sub_two (U := U) (by rintro rfl; omega : u₁ ≠ x₁)
        hu₁x.symm hxx₁ (by simp [U, D₃]) (by simp [U, D₂])
      have hcu₂ := cutNeighborCount_compl_le_sub_one (U := U) hu₁u₂.symm (by simp [U, D₃])
      have hcx''₁ := cutNeighborCount_compl_le_sub_one (U := U) hx'₁x''₁.symm (by simp [U, D₂])
      omega
    have hwc_le : weightChange G U ≤ 13 := by
      rw [weightChange_eq_sum_vertexWeightOfDegree G hG.isSubcubic U]
      have h1 := (Finset.add_sum_erase (Finset.univ : Finset ↑(U : Set V)ᶜ)
        (fun v ↦ vertexWeightOfDegree (G.degree v.1 - cutNeighborCount G U v.1) -
          vertexWeightOfDegree (G.degree v.1)) (Finset.mem_univ z')).symm
      have h2 := (Finset.add_sum_erase (Finset.univ : Finset ↑(U : Set V)ᶜ)
        (fun v ↦ 3 * cutNeighborCount G U v.1) (Finset.mem_univ z')).symm
      have hz'_gain : vertexWeightOfDegree (G.degree z'.1 - cutNeighborCount G U z'.1) -
          vertexWeightOfDegree (G.degree z'.1) + 2 ≤ 3 * cutNeighborCount G U z'.1 := by
        have hklt := hno_iso z'
        rcases (by have : G.degree z'.1 = 3 := hdz; omega :
          cutNeighborCount G U z'.1 = 1 ∨ cutNeighborCount G U z'.1 = 2) with hk | hk <;>
          simp [z', hdz, hk]
      have hrest : ∑ v ∈ (Finset.univ : Finset ↑(U : Set V)ᶜ).erase z',
          (vertexWeightOfDegree (G.degree v.1 - cutNeighborCount G U v.1) -
            vertexWeightOfDegree (G.degree v.1)) ≤
          ∑ v ∈ (Finset.univ : Finset ↑(U : Set V)ᶜ).erase z', 3 * cutNeighborCount G U v.1 :=
        Finset.sum_le_sum fun v _ ↦
          vertexWeightOfDegree_sub_le_three_mul_of_lt
            ((isSubcubic_def G).mp hG.isSubcubic v.1) (hno_iso v)
      have h3sum : ∑ v : ↑(U : Set V)ᶜ, 3 * cutNeighborCount G U v.1 ≤ 15 := by
        rw [← Finset.mul_sum]; omega
      omega
    have hkey := hG.keyLemma (S := S) ⟨u₁, by simp [S]⟩ hS_indep
    rw [hU_eq, hwU, Finset.card_pair hu₁x'₁] at hkey; omega
  obtain ⟨⟨w, hwU⟩, hw_iso⟩ := hex_iso
  have hNw_sub_U : G.neighborFinset w ⊆ U := by
    have hle : (G.neighborFinset w).card ≤ (G.neighborFinset w ∩ U).card := by
      rw [G.card_neighborFinset_eq_degree, ← cutNeighborCount_def]; exact hw_iso
    rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle]
    exact Finset.inter_subset_right
  have hNw_sub_B : G.neighborFinset w ⊆ {x, u₂, x''₁} := fun u hu ↦ by
    by_contra huB
    exact hwU (hzero u (hNw_sub_U hu) huB
      ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu).symm))
  have hnot_both_xu₂ : ¬ (G.Adj w x ∧ G.Adj w u₂) := fun ⟨hwx, hwu₂⟩ ↦
    not_two_common_neighbors_of_isC4Free hG.isC4Free hu₂x.symm
      (fun h ↦ hwU (by rw [h]; simp [U, D₃])) hwx.symm hwu₂.symm hu₁x.symm hu₁u₂.symm
  have hdw_ge2 : 2 ≤ G.degree w := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [card_neighborFinset_eq_degree]; exact hG.one_le_degree w :
        0 < (G.neighborFinset w).card)
    have huB := hNw_sub_B hu; have hwu : G.Adj u w := ((mem_neighborFinset _ _ _).mp hu).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at huB
    rcases huB with rfl | rfl | rfl
    · exact hG.two_le_degree_of_no_deg1_neighbor hx_no1 hwu
    · exact hG.two_le_degree_of_no_deg1_neighbor hu₂_no1 hwu
    · exact hG.two_le_degree_of_no_deg1_neighbor hx''₁_no1 hwu
  have hdw2 : G.degree w = 2 := by
    have h3 := (isSubcubic_def G).mp hG.isSubcubic w
    by_contra hne2
    have heq := Finset.eq_of_subset_of_card_le hNw_sub_B
      (by rw [card_triple hu₂x.symm hx''₁_ne_x.symm hx''₁_ne_u₂.symm, card_neighborFinset_eq_degree]
          omega)
    exact hnot_both_xu₂ ⟨(mem_neighborFinset _ _ _).mp (by rw [heq]; simp),
      (mem_neighborFinset _ _ _).mp (by rw [heq]; simp)⟩
  have hwx''₁ : G.Adj w x''₁ := by
    by_contra hnot
    have hsub : G.neighborFinset w ⊆ {x, u₂} := fun u hu ↦ by
      have huB := hNw_sub_B hu; simp only [Finset.mem_insert, Finset.mem_singleton] at huB ⊢
      rcases huB with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl;
        exact absurd ((mem_neighborFinset _ _ _).mp hu) hnot]
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hu₂x.symm, card_neighborFinset_eq_degree, hdw2])
    exact hnot_both_xu₂ ⟨(mem_neighborFinset _ _ _).mp (by rw [heq]; simp),
      (mem_neighborFinset _ _ _).mp (by rw [heq]; simp)⟩
  obtain ⟨u, hux''₁, hwu, _⟩ := exists_other_neighbor_of_degree_two hdw2 hwx''₁
  have huB := hNw_sub_B ((mem_neighborFinset _ _ _).mpr hwu)
  simp only [Finset.mem_insert, Finset.mem_singleton] at huB
  rcases huB with rfl | rfl | rfl
  · have hw_mem := (mem_neighborFinset _ _ _).mpr hwu.symm
    rw [hNx] at hw_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl | rfl
    · exact absurd (by simp [U, D₃]) hwU
    · exact absurd (by simp [U, D₂]) hwU
    · have hm := (mem_neighborFinset _ _ _).mpr hwx''₁
      rw [hNx₂, Finset.mem_insert, Finset.mem_singleton] at hm
      exact False.elim (hm.elim hx''₁_ne_x fun h ↦ hnot_x' (h ▸ hx'₁x''₁))
  · have hw_mem := (mem_neighborFinset _ _ _).mpr hwu.symm
    rw [hNu₂] at hw_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl | rfl
    · exact absurd (by simp [U, D₃]) hwU
    · have hm := (mem_neighborFinset _ _ _).mpr hwx''₁
      rw [hNy₁, Finset.mem_insert, Finset.mem_singleton] at hm
      exact False.elim (hm.elim hx''₁_ne_u₂ fun h ↦ by rw [h] at hdx''₁; omega)
    · refine ⟨hwx''₁.symm, fun hmem ↦ hwU ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h <;> rw [h] <;> simp [U, D₁, D₂, D₃]
  · exact absurd rfl hux''₁

private lemma case2_2_z_neighbors_degrees [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₂ x₁ x'₁ y₂ x''₁ z a b : V}
    (hNx'₁ : G.neighborFinset x'₁ = {x₁, x''₁}) (hNy₂ : G.neighborFinset y₂ = {u₂, x''₁})
    (hNx''₁ : G.neighborFinset x''₁ = {x'₁, y₂, z}) (hNz : G.neighborFinset z = {x''₁, a, b})
    (hdu₂ : G.degree u₂ = 3) (hdx₁ : G.degree x₁ = 2) (hdx'₁ : G.degree x'₁ = 2)
    (hdy₂ : G.degree y₂ = 2) (hdx''₁ : G.degree x''₁ = 3) (hdz : G.degree z = 3)
    (hx₁_ne_y₂ : x₁ ≠ y₂) (hu₂_ne_x''₁ : u₂ ≠ x''₁) (hu₂_ne_z : u₂ ≠ z) :
    (G.degree a = 2 ∧ G.degree b = 2) ∨
      (G.degree a = 1 ∧ G.degree b = 3) ∨
      (G.degree a = 3 ∧ G.degree b = 1) := by
  have ⟨hx'₁x₁, hx'₁x''₁⟩ := adj_of_pair hNx'₁
  have ⟨hy₂u₂, _⟩ := adj_of_pair hNy₂
  have ⟨_, hx''₁y₂, hx''₁z⟩ := adj_of_triple hNx''₁
  have ⟨_, hza, hzb⟩ := adj_of_triple hNz
  have ⟨hx'₁y₂, _, _⟩ := ne_of_neighborFinset_triple hNx''₁ hdx''₁
  have ⟨hx''₁a, hx''₁b, hab⟩ := ne_of_neighborFinset_triple hNz hdz
  have hN_closed : G.closedNeighborFinset x''₁ = {x''₁, x'₁, y₂, z} := by
    rw [closedNeighborFinset_def, hNx''₁]
  have hx₁_not : x₁ ∉ G.closedNeighborFinset x''₁ := by
    rw [hN_closed]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by rintro rfl; omega, hx'₁x₁.ne.symm, hx₁_ne_y₂, by rintro rfl; omega⟩
  have hu₂_not : u₂ ∉ G.closedNeighborFinset x''₁ := by
    rw [hN_closed]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hu₂_ne_x''₁, by rintro rfl; omega, hy₂u₂.ne.symm, hu₂_ne_z⟩
  have hnot_z : ∀ {q : V}, G.Adj z q → q ≠ x''₁ → q ∉ G.closedNeighborFinset x''₁ :=
    fun hzq hq ↦ by
      rw [hN_closed]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hq, fun h ↦ hG.not_triangle_with_degree_two hdx'₁ hx'₁x''₁ hx''₁z (h ▸ hzq),
        fun h ↦ hG.not_triangle_with_degree_two hdy₂ hx''₁y₂.symm hx''₁z (h ▸ hzq), hzq.ne.symm⟩
  have ha_not := hnot_z hza hx''₁a.symm
  have hb_not := hnot_z hzb hx''₁b.symm
  have hsetW : setWeight G (G.closedNeighborFinset x''₁) = 22 := by
    rw [hN_closed,
      setWeight_insert_of_notMem G (by simp [hx'₁x''₁.ne.symm, hx''₁y₂.ne, hx''₁z.ne]),
      setWeight_insert_of_notMem G (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                                       exact ⟨hx'₁y₂, by rintro rfl; omega⟩),
      setWeight_insert_of_notMem G (by simp [show y₂ ≠ z by rintro rfl; omega]),
      setWeight_singleton, vertexWeight_of_degree_three hdx''₁, vertexWeight_of_degree_two hdx'₁,
      vertexWeight_of_degree_two hdy₂, vertexWeight_of_degree_three hdz]
  have hwc :
      weightChange G (G.closedNeighborFinset x''₁) =
        4 + (vertexWeightOfDegree (G.degree a - 1) - vertexWeightOfDegree (G.degree a)) +
          (vertexWeightOfDegree (G.degree b - 1) - vertexWeightOfDegree (G.degree b)) := by
    rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free x''₁, hNx''₁,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                            exact ⟨hx'₁y₂, by rintro rfl; omega⟩),
      Finset.sum_pair (by rintro rfl; omega : y₂ ≠ z)]
    have hself := G.self_mem_closedNeighborFinset x''₁
    have hs1 : G.neighborFinset x'₁ \ G.closedNeighborFinset x''₁ = {x₁} := by
      ext w; simp only [Finset.mem_sdiff, hNx'₁, Finset.mem_insert, Finset.mem_singleton]; grind
    have hs2 : G.neighborFinset y₂ \ G.closedNeighborFinset x''₁ = {u₂} := by
      ext w; simp only [Finset.mem_sdiff, hNy₂, Finset.mem_insert, Finset.mem_singleton]; grind
    have hs3 : G.neighborFinset z \ G.closedNeighborFinset x''₁ = {a, b} := by
      ext w; simp only [Finset.mem_sdiff, hNz, Finset.mem_insert, Finset.mem_singleton]; grind
    rw [hs1, hs2, hs3, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair hab,
      hdx₁, hdu₂]
    simp; omega
  have hkey := hG.keyLemma_singleton x''₁; rw [hsetW, hwc] at hkey
  have ha1 := hG.one_le_degree a; have ha3 := (isSubcubic_def G).mp hG.isSubcubic a
  have hb1 := hG.one_le_degree b; have hb3 := (isSubcubic_def G).mp hG.isSubcubic b
  rcases (by omega : G.degree a = 1 ∨ G.degree a = 2 ∨ G.degree a = 3) with ha | ha | ha <;>
    rcases (by omega : G.degree b = 1 ∨ G.degree b = 2 ∨ G.degree b = 3) with hb | hb | hb
  · exfalso
    have hcard := Finset.card_le_card (show ({a, b} : Finset V) ⊆ degreeNeighborFinset G 1 z from
      fun q hq ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                    rcases hq with rfl | rfl <;> rw [mem_degreeNeighborFinset] <;> exact ⟨‹_›, ‹_›⟩)
    rw [Finset.card_pair hab, ← degreeNeighborCount_def] at hcard
    have hle1 := hG.degreeNeighborCount_one_le_one z; omega
  · exact absurd (hG.not_degree_three_with_one_and_two_neighbor hdz hza ha hzb hb) id
  · exact Or.inr (Or.inl ⟨ha, hb⟩)
  · exact absurd (hG.not_degree_three_with_one_and_two_neighbor hdz hzb hb hza ha) id
  · exact Or.inl ⟨ha, hb⟩
  · rw [ha, hb] at hkey; simp at hkey
  · exact Or.inr (Or.inr ⟨ha, hb⟩)
  · rw [ha, hb] at hkey; simp at hkey
  · rw [ha, hb] at hkey; simp at hkey

private lemma case2_2_adj_z_y''1_and_pendant [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₁ v₁ x u₂ x₁ y₁ y₂ x'₁ y'₁ x''₁ y''₁ z a b : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x}) (hNu₂ : G.neighborFinset u₂ = {u₁, y₁, y₂})
    (hNx₁ : G.neighborFinset x₁ = {x, x'₁}) (hNy₁ : G.neighborFinset y₁ = {u₂, y'₁})
    (hNy₂ : G.neighborFinset y₂ = {u₂, x''₁}) (hNx'₁ : G.neighborFinset x'₁ = {x₁, x''₁})
    (hNy'₁ : G.neighborFinset y'₁ = {y₁, y''₁})
    (hNx''₁ : G.neighborFinset x''₁ = {x'₁, y₂, z}) (hNz : G.neighborFinset z = {x''₁, a, b})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3) (hdv₁ : G.degree v₁ = 1)
    (hdx₁ : G.degree x₁ = 2) (hdy₁ : G.degree y₁ = 2) (hdy₂ : G.degree y₂ = 2)
    (hdx'₁ : G.degree x'₁ = 2) (hdy'₁ : G.degree y'₁ = 2)
    (hdx''₁ : G.degree x''₁ = 3) (hdy''₁ : G.degree y''₁ = 3) (hdz : G.degree z = 3)
    (hx''₁_ne_u₂ : x''₁ ≠ u₂) (hx'₁_ne_y₂ : x'₁ ≠ y₂) (hx'₁_ne_y₁ : x'₁ ≠ y₁)
    (hx'₁_ne_y'₁ : x'₁ ≠ y'₁) (hy₂_ne_y'₁ : y₂ ≠ y'₁)
    (hz_ne_x : z ≠ x) (hz_ne_u₂ : z ≠ u₂)
    (hu₁_ne_y''₁ : u₁ ≠ y''₁) (hy''₁_ne_x''₁ : y''₁ ≠ x''₁)
    (hdeg_ab : (G.degree a = 2 ∧ G.degree b = 2) ∨
      (G.degree a = 1 ∧ G.degree b = 3) ∨
      (G.degree a = 3 ∧ G.degree b = 1)) :
    G.Adj z y''₁ ∧ ∃ z₁ : V, G.degree z₁ = 1 ∧ G.neighborFinset z = {x''₁, y''₁, z₁} := by
  have ⟨_, hy₁y'₁⟩ := adj_of_pair hNy₁
  have ⟨_, _, hx''₁z⟩ := adj_of_triple hNx''₁
  have ⟨_, hza, hzb⟩ := adj_of_triple hNz
  have ⟨_, _, hy₁_ne_y₂⟩ := ne_of_neighborFinset_triple hNu₂ hdu₂
  have ⟨_, _, hab⟩ := ne_of_neighborFinset_triple hNz hdz
  let S₂ : Finset V := {x''₁, y₁}
  have hx''₁_ne_y₁ : x''₁ ≠ y₁ := by rintro rfl; omega
  have hS₂_indep : G.IsIndepSet (S₂ : Set V) :=
    isIndepSet_pair fun h ↦ not_adj_of_pair hNy₁ hx''₁_ne_u₂ (by rintro rfl; omega) h.symm
  let D₂ : Finset V := {x'₁, y₂, y₁, y'₁}
  let D₃ : Finset V := {x''₁, z, u₂}
  let U₂ : Finset V := ∅ ∪ D₂ ∪ D₃
  have hU₂_eq : G.finsetClosedNeighborFinset S₂ = U₂ := by
    simp only [S₂, finsetClosedNeighborFinset_insert, G.finsetClosedNeighborFinset_singleton,
      closedNeighborFinset_def, hNx''₁, hNy₁]
    ext w
    simp only [U₂, D₂, D₃, Finset.empty_union, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    grind
  have hwU₂ : setWeight G U₂ = 39 := by
    have h := setWeight_deg_partition (G := G) (D₁ := ∅) (D₂ := D₂) (D₃ := D₃)
      (fun _ hv ↦ absurd hv (Finset.notMem_empty _))
      (fun v hv ↦ by simp only [D₂, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl | rfl | rfl <;> assumption)
      (fun v hv ↦ by simp only [D₃, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl | rfl <;> assumption)
    rw [h, Finset.card_empty,
      card_quad hx'₁_ne_y₂ hx'₁_ne_y₁ hx'₁_ne_y'₁ hy₁_ne_y₂.symm hy₂_ne_y'₁ hy₁y'₁.ne,
      card_triple hx''₁z.ne hx''₁_ne_u₂ hz_ne_u₂]
  have hkey := hG.keyLemma (S := S₂) ⟨x''₁, by simp [S₂]⟩ hS₂_indep
  rw [hU₂_eq, hwU₂, Finset.card_pair hx''₁_ne_y₁] at hkey
  have hzy''₁ : G.Adj z y''₁ := by
    by_contra hnot_adj
    have hmem_ext : ∀ w : ↑(U₂ : Set V)ᶜ, ∀ u ∈ U₂, G.Adj w.1 u →
        (u = x'₁ ∧ w.1 = x₁) ∨ (u = u₂ ∧ w.1 = u₁) ∨ (u = y'₁ ∧ w.1 = y''₁) ∨
          (u = z ∧ (w.1 = a ∨ w.1 = b)) := by
      intro w u huU hwu
      simp only [U₂, D₂, D₃, Finset.empty_union, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at huU
      rcases huU with (hu | hu | hu | hu) | (hu | hu | hu) <;>
        (rw [hu] at hwu; have hm := (mem_neighborFinset _ _ _).mpr hwu.symm)
      · rw [hNx'₁, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim (fun h ↦ Or.inl ⟨hu, h⟩) fun h ↦ absurd (by rw [h]; simp [U₂, D₃]) w.2
      · rw [hNy₂, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> exact absurd (by rw [h]; simp [U₂, D₃]) w.2
      · rw [hNy₁, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> exact absurd (by rw [h]; simp [U₂, D₂, D₃]) w.2
      · rw [hNy'₁, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim (fun h ↦ absurd (by rw [h]; simp [U₂, D₂]) w.2)
          fun h ↦ Or.inr (Or.inr (Or.inl ⟨hu, h⟩))
      · rw [hNx''₁] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> exact absurd (by rw [h]; simp [U₂, D₂, D₃]) w.2
      · rw [hNz] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> [exact absurd (by rw [h]; simp [U₂, D₃]) w.2;
          exact Or.inr (Or.inr (Or.inr ⟨hu, Or.inl h⟩));
          exact Or.inr (Or.inr (Or.inr ⟨hu, Or.inr h⟩))]
      · rw [hNu₂] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> [exact Or.inr (Or.inl ⟨hu, h⟩);
          exact absurd (by rw [h]; simp [U₂, D₂]) w.2; exact absurd (by rw [h]; simp [U₂, D₂]) w.2]
    have hnot_zx₁ : ¬ G.Adj z x₁ :=
      fun h ↦ not_adj_of_pair hNx₁ hz_ne_x (by rintro rfl; omega) h.symm
    have hnot_zu₁ : ¬ G.Adj z u₁ :=
      fun h ↦ not_adj_of_triple hNu₁ (by rintro rfl; omega) hz_ne_u₂ hz_ne_x h.symm
    have hwc_le := weightChange_le_sum_of_cut_le_one hG.isSubcubic (U := U₂)
      (E := {x₁, u₁, y''₁, a, b})
      (fun w ↦ by
        rw [cutNeighborCount_def, Finset.card_le_one]
        intro p hp q hq; simp only [Finset.mem_inter, mem_neighborFinset] at hp hq
        have hp1 := hp.1.symm; have hq1 := hq.1.symm
        rcases hmem_ext w p hp.2 hp.1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, _⟩ <;>
          rcases hmem_ext w q hq.2 hq.1 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, _⟩ <;>
          grind)
      (fun w u huU hwu ↦ by
        rcases hmem_ext w u huU hwu with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ <;> simp [h])
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                              exact ⟨by rintro rfl; omega, by rintro rfl; omega,
                                fun h ↦ hnot_zx₁ (h ▸ hza), fun h ↦ hnot_zx₁ (h ▸ hzb)⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                            exact ⟨hu₁_ne_y''₁, fun h ↦ hnot_zu₁ (h ▸ hza),
                              fun h ↦ hnot_zu₁ (h ▸ hzb)⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                            exact ⟨fun h ↦ hnot_adj (h ▸ hza), fun h ↦ hnot_adj (h ▸ hzb)⟩),
      Finset.sum_pair hab, hdx₁, hdu₁, hdy''₁] at hwc_le
    rcases hdeg_ab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb] at hwc_le <;> omega
  have hy''₁_mem := (mem_neighborFinset _ _ _).mpr hzy''₁
  rw [hNz] at hy''₁_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy''₁_mem
  rcases hy''₁_mem with h | rfl | rfl
  · exact absurd h hy''₁_ne_x''₁
  · rcases hdeg_ab with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ <;> [omega; omega; exact ⟨hzy''₁, b, hb, hNz⟩]
  · rcases hdeg_ab with ⟨_, hb⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ <;>
      [omega; exact ⟨hzy''₁, a, ha, by rw [hNz]; ext; simp; grind⟩; omega]

private lemma case2_2_final_contradiction [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₁ v₁ x u₂ x₁ x₂ y₁ y₂ x'₁ y'₁ x''₁ y''₁ z z₁ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x}) (hNx : G.neighborFinset x = {u₁, x₁, x₂})
    (hNu₂ : G.neighborFinset u₂ = {u₁, y₁, y₂})
    (hNx₁ : G.neighborFinset x₁ = {x, x'₁}) (hNy₁ : G.neighborFinset y₁ = {u₂, y'₁})
    (hNy₂ : G.neighborFinset y₂ = {u₂, x''₁}) (hNx'₁ : G.neighborFinset x'₁ = {x₁, x''₁})
    (hNy'₁ : G.neighborFinset y'₁ = {y₁, y''₁})
    (hNx''₁ : G.neighborFinset x''₁ = {x'₁, y₂, z}) (hNz : G.neighborFinset z = {x''₁, y''₁, z₁})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3) (hdv₁ : G.degree v₁ = 1)
    (hdx : G.degree x = 3) (hdx₁ : G.degree x₁ = 2) (hdx₂ : G.degree x₂ = 2)
    (hdy₁ : G.degree y₁ = 2) (hdy₂ : G.degree y₂ = 2) (hdx'₁ : G.degree x'₁ = 2)
    (hdy'₁ : G.degree y'₁ = 2) (hdx''₁ : G.degree x''₁ = 3) (hdy''₁ : G.degree y''₁ = 3)
    (hdz : G.degree z = 3) (hdz₁ : G.degree z₁ = 1) (hx_no1 : degreeNeighborCount G 1 x = 0)
    (hx''₁_ne_u₁ : x''₁ ≠ u₁) (hx''₁_ne_x : x''₁ ≠ x) (hx''₁_ne_u₂ : x''₁ ≠ u₂)
    (hx'₁_ne_y₂ : x'₁ ≠ y₂) (hx₁_ne_y₂ : x₁ ≠ y₂) (hx₁_ne_y₁ : x₁ ≠ y₁)
    (hx'₁_ne_y₁ : x'₁ ≠ y₁) (hx₁_ne_y'₁ : x₁ ≠ y'₁) (hx'₁_ne_y'₁ : x'₁ ≠ y'₁)
    (hy₂_ne_y'₁ : y₂ ≠ y'₁) (hz_ne_u₁ : z ≠ u₁) (hz_ne_x : z ≠ x) (hz_ne_u₂ : z ≠ u₂)
    (hu₁_ne_y''₁ : u₁ ≠ y''₁) (hy''₁_ne_x''₁ : y''₁ ≠ x''₁) : False := by
  have ⟨hu₁v₁, hu₁u₂, hu₁x⟩ := adj_of_triple hNu₁
  have ⟨_, hxx₁, _⟩ := adj_of_triple hNx
  have ⟨_, hu₂y₁, _⟩ := adj_of_triple hNu₂
  have ⟨_, hx₁x'₁⟩ := adj_of_pair hNx₁
  have ⟨_, hy₁y'₁⟩ := adj_of_pair hNy₁
  have ⟨_, hy'₁y''₁⟩ := adj_of_pair hNy'₁
  have ⟨_, _, hx''₁z⟩ := adj_of_triple hNx''₁
  have ⟨_, hzy''₁, hzz₁⟩ := adj_of_triple hNz
  have ⟨_, _, hu₂x⟩ := ne_of_neighborFinset_triple hNu₁ hdu₁
  have ⟨_, _, hy₁_ne_y₂⟩ := ne_of_neighborFinset_triple hNu₂ hdu₂
  have hNv₁ := neighborFinset_eq_singleton_of_degree_one hdv₁ hu₁v₁.symm
  have hNz₁ := neighborFinset_eq_singleton_of_degree_one hdz₁ hzz₁.symm
  have hv₁z₁ := ne_of_deg1_ne_neighbor hNv₁ hzz₁.symm hz_ne_u₁.symm
  have hy''₁_ne_x : y''₁ ≠ x := fun h ↦
    not_adj_of_triple hNx hz_ne_u₁ (by rintro rfl; omega) (by rintro rfl; omega) (h ▸ hzy''₁.symm)
  have hy''₁_ne_u₂ : y''₁ ≠ u₂ := fun h ↦
    hG.not_triangle_with_degree_two hdy₁ hy₁y'₁ (h ▸ hy'₁y''₁) hu₂y₁
  let S₃ : Finset V := {u₁, x₁, y₂, y'₁, z}
  have hS₃_card : S₃.card = 5 := by
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨by rintro rfl; omega, by rintro rfl; omega, by rintro rfl; omega, hz_ne_u₁.symm⟩),
      card_quad hx₁_ne_y₂ hx₁_ne_y'₁ (by rintro rfl; omega) hy₂_ne_y'₁ (by rintro rfl; omega)
        (by rintro rfl; omega)]
  have hS₃_indep : G.IsIndepSet (S₃ : Set V) := by
    refine isIndepSet_insert (isIndepSet_insert (isIndepSet_insert
      (isIndepSet_pair (not_adj_of_pair hNy'₁ (by rintro rfl; omega) hzy''₁.ne)) ?_) ?_) ?_
    · intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> exact not_adj_of_pair hNy₂ (by first | exact hz_ne_u₂ |
        (rintro rfl; omega)) (by first | exact hx''₁z.ne.symm | (rintro rfl; omega))
    · intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> exact not_adj_of_pair hNx₁ (by first | exact hz_ne_x |
        (rintro rfl; omega)) (by first | exact hx'₁_ne_y₂.symm | exact hx'₁_ne_y'₁.symm |
        (rintro rfl; omega))
    · intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> exact not_adj_of_triple hNu₁ (by rintro rfl; omega)
        (by first | exact hz_ne_u₂ | (rintro rfl; omega))
        (by first | exact hz_ne_x | (rintro rfl; omega))
  let D₁ : Finset V := {v₁, z₁}
  let D₂ : Finset V := {x₁, x'₁, y₁, y'₁, y₂}
  let D₃ : Finset V := {u₁, x, u₂, x''₁, z, y''₁}
  let U₃ : Finset V := D₁ ∪ D₂ ∪ D₃
  have h1U : ∀ q ∈ D₁, q ∈ U₃ := fun _ h ↦ Finset.mem_union_left D₃ (Finset.mem_union_left D₂ h)
  have h2U : ∀ q ∈ D₂, q ∈ U₃ := fun _ h ↦ Finset.mem_union_left D₃ (Finset.mem_union_right D₁ h)
  have h3U : ∀ q ∈ D₃, q ∈ U₃ := fun _ h ↦ Finset.mem_union_right (D₁ ∪ D₂) h
  have hU₃_eq : G.finsetClosedNeighborFinset S₃ = U₃ := by
    simp only [S₃, finsetClosedNeighborFinset_insert, G.finsetClosedNeighborFinset_singleton,
      closedNeighborFinset_def, hNu₁, hNx₁, hNy₂, hNy'₁, hNz]
    ext w; simp only [U₃, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hwU₃ : setWeight G U₃ = 78 := by
    have h := setWeight_deg_partition (G := G) (D₁ := D₁) (D₂ := D₂) (D₃ := D₃)
      (fun v hv ↦ by simp only [D₁, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl <;> assumption)
      (fun v hv ↦ by simp only [D₂, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun v hv ↦ by simp only [D₃, Finset.mem_insert, Finset.mem_singleton] at hv
                     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    have h2 : D₂.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hx₁x'₁.ne, hx₁_ne_y₁, hx₁_ne_y'₁, hx₁_ne_y₂]),
        card_quad hx'₁_ne_y₁ hx'₁_ne_y'₁ hx'₁_ne_y₂ hy₁y'₁.ne hy₁_ne_y₂ hy₂_ne_y'₁.symm]
    have h3 : D₃.card = 6 := by
      rw [Finset.card_insert_of_notMem
            (by simp [hu₁x.ne, hu₁u₂.ne, hx''₁_ne_u₁.symm, hz_ne_u₁.symm, hu₁_ne_y''₁]),
        Finset.card_insert_of_notMem
            (by simp [hu₂x.symm, hx''₁_ne_x.symm, hz_ne_x.symm, hy''₁_ne_x.symm]),
        card_quad hx''₁_ne_u₂.symm hz_ne_u₂.symm hy''₁_ne_u₂.symm hx''₁z.ne hy''₁_ne_x''₁.symm
          hzy''₁.ne]
    rw [h, Finset.card_pair hv₁z₁, h2, h3]
  have hy''₁_no1 := hG.degreeNeighborCount_one_eq_zero_of_adj_deg2 hdy''₁ hy'₁y''₁.symm hdy'₁
  have hwc : weightChange G U₃ ≤ 8 := by
    refine weightChange_le_eight_of_two_boundary hG.isSubcubic (b₁ := x) (b₂ := y''₁)
      (h3U _ (by simp [D₃])) (h3U _ (by simp [D₃])) ?_ ?_ ?_
      (fun _ _ h ↦ hG.two_le_degree_of_no_deg1_neighbor hx_no1 h)
      (fun _ _ h ↦ hG.two_le_degree_of_no_deg1_neighbor hy''₁_no1 h)
    · intro u huU hu1 hu2
      simp only [U₃, D₁, D₂, D₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at huU
      rcases huU with ((rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact sub1 hNv₁ (h3U _ (by simp [D₃]))
      · exact sub1 hNz₁ (h3U _ (by simp [D₃]))
      · exact sub2 hNx₁ (h3U _ (by simp [D₃])) (h2U _ (by simp [D₂]))
      · exact sub2 hNx'₁ (h2U _ (by simp [D₂])) (h3U _ (by simp [D₃]))
      · exact sub2 hNy₁ (h3U _ (by simp [D₃])) (h2U _ (by simp [D₂]))
      · exact sub2 hNy'₁ (h2U _ (by simp [D₂])) (h3U _ (by simp [D₃]))
      · exact sub2 hNy₂ (h3U _ (by simp [D₃])) (h3U _ (by simp [D₃]))
      · exact sub3 hNu₁ (h1U _ (by simp [D₁])) (h3U _ (by simp [D₃])) (h3U _ (by simp [D₃]))
      · exact absurd rfl hu1
      · exact sub3 hNu₂ (h3U _ (by simp [D₃])) (h2U _ (by simp [D₂])) (h2U _ (by simp [D₂]))
      · exact sub3 hNx''₁ (h2U _ (by simp [D₂])) (h2U _ (by simp [D₂])) (h3U _ (by simp [D₃]))
      · exact sub3 hNz (h3U _ (by simp [D₃])) (h3U _ (by simp [D₃])) (h1U _ (by simp [D₁]))
      · exact absurd rfl hu2
    · have := cutNeighborCount_compl_le_sub_two (U := U₃) (by rintro rfl; omega : u₁ ≠ x₁)
        hu₁x.symm hxx₁ (h3U _ (by simp [D₃])) (h2U _ (by simp [D₂])); omega
    · have := cutNeighborCount_compl_le_sub_two (U := U₃) (by rintro rfl; omega : y'₁ ≠ z)
        hy'₁y''₁.symm hzy''₁.symm (h2U _ (by simp [D₂])) (h3U _ (by simp [D₃])); omega
  have hkey := hG.keyLemma (S := S₃) ⟨u₁, by simp [S₃]⟩ hS₃_indep
  rw [hU₃_eq, hwU₃, hS₃_card] at hkey; omega

private lemma not_case2_2 [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₁ v₁ x u₂ x₁ x₂ y₁ y₂ x'₁ x'₂ y'₁ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x}) (hNx : G.neighborFinset x = {u₁, x₁, x₂})
    (hNu₂ : G.neighborFinset u₂ = {u₁, y₁, y₂})
    (hNx₁ : G.neighborFinset x₁ = {x, x'₁}) (hNx₂ : G.neighborFinset x₂ = {x, x'₂})
    (hNy₁ : G.neighborFinset y₁ = {u₂, y'₁})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3) (hdv₁ : G.degree v₁ = 1)
    (hdx : G.degree x = 3) (hdx₁ : G.degree x₁ = 2) (hdx₂ : G.degree x₂ = 2)
    (hdy₁ : G.degree y₁ = 2) (hdy₂ : G.degree y₂ = 2)
    (hdx'₁ : G.degree x'₁ = 2) (hdy'₁ : G.degree y'₁ = 2)
    (hx_no1 : degreeNeighborCount G 1 x = 0) (hu₂_no1 : degreeNeighborCount G 1 u₂ = 0)
    (hnot_x' : ¬ G.Adj x'₁ x'₂) : False := by
  have ⟨_, hu₁u₂, hu₁x⟩ := adj_of_triple hNu₁
  have ⟨_, hxx₁, _⟩ := adj_of_triple hNx
  have ⟨_, hu₂y₁, hu₂y₂⟩ := adj_of_triple hNu₂
  have ⟨_, hx₁x'₁⟩ := adj_of_pair hNx₁
  have ⟨_, hy₁y'₁⟩ := adj_of_pair hNy₁
  have ⟨_, _, hu₂x⟩ := ne_of_neighborFinset_triple hNu₁ hdu₁
  obtain ⟨x''₁, _, hx'₁x''₁, hNx'₁⟩ := exists_other_neighbor_of_degree_two hdx'₁ hx₁x'₁.symm
  have hdx''₁ : G.degree x''₁ = 3 := by
    obtain ⟨w, hw, hdw⟩ := hG.exists_degree_three_neighbor x'₁
    have hm := (mem_neighborFinset _ _ _).mpr hw; rw [hNx'₁] at hm
    rcases Finset.mem_insert.mp hm with rfl | h <;> [omega; rw [Finset.mem_singleton.mp h] at hdw]
    exact hdw
  obtain ⟨y''₁, _, hy'₁y''₁, hNy'₁⟩ := exists_other_neighbor_of_degree_two hdy'₁ hy₁y'₁.symm
  have hdy''₁ : G.degree y''₁ = 3 := by
    obtain ⟨w, hw, hdw⟩ := hG.exists_degree_three_neighbor y'₁
    have hm := (mem_neighborFinset _ _ _).mpr hw; rw [hNy'₁] at hm
    rcases Finset.mem_insert.mp hm with rfl | h <;> [omega; rw [Finset.mem_singleton.mp h] at hdw]
    exact hdw
  have hx''₁_ne_u₂ :=
    hG.case2_2_x''1_ne_u2 hNu₁ hNx hNu₂ hNx₁ hNx'₁ hdu₁ hdu₂ hdv₁ hdx hdx₁ hdx₂ hdy₁ hdy₂ hdx'₁
  have hx''₁_ne_u₁ : x''₁ ≠ u₁ := fun h ↦
    not_adj_of_triple hNu₁ (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)
      (h ▸ hx'₁x''₁.symm)
  have hx''₁_ne_x : x''₁ ≠ x := fun h ↦
    hG.not_triangle_with_degree_two hdx₁ hx₁x'₁ (h ▸ hx'₁x''₁) hxx₁
  obtain ⟨hx''₁y₂, hy₂_notU1⟩ :=
    hG.case2_2_adj_x''1_y2 hNu₁ hNx hNu₂ hNx₁ hNx₂ hNy₁ hNx'₁ hdu₁ hdu₂ hdv₁ hdx hdx₁ hdx₂ hdy₁
      hdy₂ hdx'₁ hdy'₁ hdx''₁ hx_no1 hu₂_no1 hnot_x' hx''₁_ne_u₁ hx''₁_ne_x hx''₁_ne_u₂
  have hx'₁_ne_y₂ : x'₁ ≠ y₂ := fun h ↦ hy₂_notU1 (by simp [h])
  have hx₁_ne_y₂ : x₁ ≠ y₂ := fun h ↦ hy₂_notU1 (by simp [h])
  have hNy₂ := neighborFinset_eq_pair hdy₂ hx''₁_ne_u₂.symm hu₂y₂.symm hx''₁y₂.symm
  obtain ⟨z, _, _, hx''₁z, hNx''₁⟩ :=
    exists_third_neighbor_of_degree_three hdx''₁ hx'₁_ne_y₂ hx'₁x''₁.symm hx''₁y₂
  have hdz : G.degree z = 3 := by
    obtain ⟨w, hw, hdw⟩ := hG.exists_degree_three_neighbor x''₁
    have hm := (mem_neighborFinset _ _ _).mpr hw; rw [hNx''₁] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> [omega; omega; exact hdw]
  have hz_ne_u₁ : z ≠ u₁ := fun h ↦
    not_adj_of_triple hNu₁ (by rintro rfl; omega) hx''₁_ne_u₂ hx''₁_ne_x (h ▸ hx''₁z.symm)
  have hz_ne_x : z ≠ x := fun h ↦
    not_adj_of_triple hNx hx''₁_ne_u₁ (by rintro rfl; omega) (by rintro rfl; omega)
      (h ▸ hx''₁z.symm)
  have hz_ne_u₂ : z ≠ u₂ := fun h ↦
    not_adj_of_triple hNu₂ hx''₁_ne_u₁ (by rintro rfl; omega) (by rintro rfl; omega)
      (h ▸ hx''₁z.symm)
  have hx₁_ne_y₁ : x₁ ≠ y₁ := fun h ↦
    not_two_common_neighbors_of_isC4Free hG.isC4Free hu₂x.symm (by rintro rfl; omega : u₁ ≠ x₁)
      hu₁x.symm hu₁u₂.symm hxx₁ (h ▸ hu₂y₁)
  have hx'₁_ne_y₁ : x'₁ ≠ y₁ := fun h ↦
    not_adj_of_pair hNy₁ hx''₁_ne_u₂ (by rintro rfl; omega) (h ▸ hx'₁x''₁)
  have hx₁_ne_y'₁ : x₁ ≠ y'₁ := fun h ↦
    not_adj_of_pair hNx₁ (by rintro rfl; omega) hx'₁_ne_y₁.symm (h ▸ hy₁y'₁.symm)
  have hx'₁_ne_y'₁ : x'₁ ≠ y'₁ := fun h ↦
    not_adj_of_pair hNx'₁ hx₁_ne_y₁.symm (by rintro rfl; omega) (h ▸ hy₁y'₁.symm)
  have hy₂_ne_y'₁ : y₂ ≠ y'₁ := fun h ↦
    hG.not_triangle_with_degree_two hdy₁ hu₂y₁.symm hu₂y₂ (h ▸ hy₁y'₁.symm)
  have hu₁_ne_y''₁ : u₁ ≠ y''₁ := fun h ↦
    not_adj_of_triple hNu₁ (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)
      (h ▸ hy'₁y''₁.symm)
  have hy''₁_ne_x''₁ : y''₁ ≠ x''₁ := fun h ↦
    not_adj_of_triple hNx''₁ hx'₁_ne_y'₁.symm hy₂_ne_y'₁.symm (by rintro rfl; omega)
      (h ▸ hy'₁y''₁.symm)
  obtain ⟨a, b, _, _, _, _, _, hNz⟩ :=
    exists_two_other_neighbors_of_degree_three hdz hx''₁z.symm
  have hdeg_ab :=
    hG.case2_2_z_neighbors_degrees hNx'₁ hNy₂ hNx''₁ hNz hdu₂ hdx₁ hdx'₁ hdy₂ hdx''₁ hdz
      hx₁_ne_y₂ hx''₁_ne_u₂.symm hz_ne_u₂.symm
  obtain ⟨_, z₁, hdz₁, hNz'⟩ :=
    hG.case2_2_adj_z_y''1_and_pendant hNu₁ hNu₂ hNx₁ hNy₁ hNy₂ hNx'₁ hNy'₁ hNx''₁ hNz
      hdu₁ hdu₂ hdv₁ hdx₁ hdy₁ hdy₂ hdx'₁ hdy'₁ hdx''₁ hdy''₁ hdz hx''₁_ne_u₂ hx'₁_ne_y₂
      hx'₁_ne_y₁ hx'₁_ne_y'₁ hy₂_ne_y'₁ hz_ne_x hz_ne_u₂ hu₁_ne_y''₁ hy''₁_ne_x''₁ hdeg_ab
  exact hG.case2_2_final_contradiction hNu₁ hNx hNu₂ hNx₁ hNy₁ hNy₂ hNx'₁ hNy'₁ hNx''₁ hNz'
    hdu₁ hdu₂ hdv₁ hdx hdx₁ hdx₂ hdy₁ hdy₂ hdx'₁ hdy'₁ hdx''₁ hdy''₁ hdz hdz₁ hx_no1
    hx''₁_ne_u₁ hx''₁_ne_x hx''₁_ne_u₂ hx'₁_ne_y₂ hx₁_ne_y₂ hx₁_ne_y₁ hx'₁_ne_y₁ hx₁_ne_y'₁
    hx'₁_ne_y'₁ hy₂_ne_y'₁ hz_ne_u₁ hz_ne_x hz_ne_u₂ hu₁_ne_y''₁ hy''₁_ne_x''₁

private lemma not_case2 [DecidableEq V] (hG : IsMinimalCounterexample G)
    {u₁ u₂ v₁ x x₁ x₂ : V}
    (hNu₁ : G.neighborFinset u₁ = {v₁, u₂, x}) (hNx : G.neighborFinset x = {u₁, x₁, x₂})
    (hdu₁ : G.degree u₁ = 3) (hdu₂ : G.degree u₂ = 3) (hdv₁ : G.degree v₁ = 1)
    (hdx : G.degree x = 3) (hdx₁ : G.degree x₁ = 2) (hdx₂ : G.degree x₂ = 2)
    (hNxu₂ : ¬ G.Adj x u₂)
    (hx_no1 : degreeNeighborCount G 1 x = 0) (hu₂_no1 : degreeNeighborCount G 1 u₂ = 0) :
    False := by
  have ⟨hu₁v₁, hu₁u₂, _⟩ := adj_of_triple hNu₁
  have ⟨_, hxx₁, hxx₂⟩ := adj_of_triple hNx
  obtain ⟨y₁, y₂, _, hy₁u₁, hy₂u₁, hu₂y₁, hu₂y₂, hNu₂⟩ :=
    exists_two_other_neighbors_of_degree_three hdu₂ hu₁u₂.symm
  have hdy₁ := hG.degree_eq_two_of_path_from_pendant hdu₁ hu₁v₁ hdv₁ hu₁u₂ hdu₂ hu₂_no1 hu₂y₁ hy₁u₁
  have hdy₂ := hG.degree_eq_two_of_path_from_pendant hdu₁ hu₁v₁ hdv₁ hu₁u₂ hdu₂ hu₂_no1 hu₂y₂ hy₂u₁
  obtain ⟨x'₁, _, _, hNx₁⟩ := exists_other_neighbor_of_degree_two hdx₁ hxx₁.symm
  obtain ⟨x'₂, _, _, hNx₂⟩ := exists_other_neighbor_of_degree_two hdx₂ hxx₂.symm
  obtain ⟨y'₁, _, _, hNy₁⟩ := exists_other_neighbor_of_degree_two hdy₁ hu₂y₁.symm
  obtain ⟨y'₂, _, _, hNy₂⟩ := exists_other_neighbor_of_degree_two hdy₂ hu₂y₂.symm
  have hx'_deg2 := hG.case2_exists_deg2_two_step hNu₁ hNx hNx₁ hNx₂ hdu₁ hdu₂ hdv₁ hdx hdx₁ hdx₂
  have hNu₁_swap : G.neighborFinset u₁ = {v₁, x, u₂} := by rw [hNu₁]; ext; simp; tauto
  have hy'_deg2 := hG.case2_exists_deg2_two_step hNu₁_swap hNu₂ hNy₁ hNy₂ hdu₁ hdx hdv₁ hdu₂
    hdy₁ hdy₂
  have hsolve : ∀ {a₁ a₂ a'₁ a'₂ b₁ b₂ b'₁ b'₂ : V},
      G.neighborFinset x = {u₁, a₁, a₂} → G.neighborFinset u₂ = {u₁, b₁, b₂} →
      G.degree a₁ = 2 → G.degree a₂ = 2 → G.degree b₁ = 2 → G.degree b₂ = 2 →
      G.neighborFinset a₁ = {x, a'₁} → G.neighborFinset a₂ = {x, a'₂} →
      G.neighborFinset b₁ = {u₂, b'₁} → G.neighborFinset b₂ = {u₂, b'₂} →
      G.degree a'₁ = 2 → G.degree b'₁ = 2 → False := by
    intro a₁ a₂ a'₁ a'₂ b₁ b₂ b'₁ b'₂ hNx' hNu₂' hda₁ hda₂ hdb₁ hdb₂
      hNa₁ hNa₂ hNb₁ hNb₂ hda'₁ hdb'₁
    by_cases hadj_a : G.Adj a'₁ a'₂
    · by_cases hadj_b : G.Adj b'₁ b'₂
      · have ⟨_, hxa₁, hxa₂⟩ := adj_of_triple hNx'
        have ⟨_, hu₂b₁, hu₂b₂⟩ := adj_of_triple hNu₂'
        have hNa₁a₂ : ¬ G.Adj a₁ a₂ := fun h ↦
          hG.not_triangle_with_degree_two hda₁ h hxa₂.symm hxa₁
        have hNb₁b₂ : ¬ G.Adj b₁ b₂ := fun h ↦
          hG.not_triangle_with_degree_two hdb₁ h hu₂b₂.symm hu₂b₁
        exact hG.not_case2_1_config hNu₁_swap hdu₁ hdv₁ hdx hdu₂ hNxu₂ hNx' hNu₂'
          hda₁ hda₂ hdb₁ hdb₂ hNa₁a₂ hNb₁b₂ hNa₁ hNa₂ hNb₁ hNb₂ hda'₁ hdb'₁ hadj_a hadj_b
      · exact hG.not_case2_2 hNu₁_swap hNu₂' hNx' hNb₁ hNb₂ hNa₁
          hdu₁ hdx hdv₁ hdu₂ hdb₁ hdb₂ hda₁ hda₂ hdb'₁ hda'₁ hu₂_no1 hx_no1 hadj_b
    · exact hG.not_case2_2 hNu₁ hNx' hNu₂' hNa₁ hNa₂ hNb₁
        hdu₁ hdu₂ hdv₁ hdx hda₁ hda₂ hdb₁ hdb₂ hda'₁ hdb'₁ hx_no1 hu₂_no1 hadj_a
  rcases hx'_deg2 with h1 | h1 <;> rcases hy'_deg2 with h2 | h2
  · exact hsolve hNx hNu₂ hdx₁ hdx₂ hdy₁ hdy₂ hNx₁ hNx₂ hNy₁ hNy₂ h1 h2
  · exact hsolve hNx (by rw [hNu₂]; ext; simp; grind) hdx₁ hdx₂ hdy₂ hdy₁ hNx₁ hNx₂ hNy₂ hNy₁ h1 h2
  · exact hsolve (by rw [hNx]; ext; simp; grind) hNu₂ hdx₂ hdx₁ hdy₁ hdy₂ hNx₂ hNx₁ hNy₁ hNy₂ h1 h2
  · exact hsolve (by rw [hNx]; ext; simp; grind) (by rw [hNu₂]; ext; simp; grind)
      hdx₂ hdx₁ hdy₂ hdy₁ hNx₂ hNx₁ hNy₂ hNy₁ h1 h2

/-! ### 5. Main Theorem and Degree Corollaries -/

/-- No vertex in a minimal counterexample has degree `1`. -/
theorem degree_ne_one (hG : IsMinimalCounterexample G) (v : V) : G.degree v ≠ 1 := by
  classical
  intro hdv0
  let X : Finset V := Finset.univ.filter fun u ↦ G.degree u = 3 ∧ degreeNeighborCount G 1 u = 1
  have hX_ne : X.Nonempty := by
    obtain ⟨u₀, hvu₀, hdu₀⟩ := hG.exists_degree_three_neighbor v
    have ht1_pos : 1 ≤ degreeNeighborCount G 1 u₀ := by
      rw [degreeNeighborCount_def]
      exact Finset.card_pos.mpr ⟨v, (mem_degreeNeighborFinset _ _ _ _).mpr ⟨hvu₀.symm, hdv0⟩⟩
    have ht1_le := hG.degreeNeighborCount_one_le_one u₀
    exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hdu₀, by omega⟩⟩
  have hex_end : ∃ u₁ ∈ X, (G.neighborFinset u₁ ∩ X).card ≤ 1 := by
    by_contra hall; push Not at hall
    exact hG.not_exists_pendant_cycle_component hX_ne
      (fun u hu ↦ (Finset.mem_filter.mp hu).2.1)
      (fun u hu ↦ (Finset.mem_filter.mp hu).2.2) fun u hu ↦ hall u hu
  obtain ⟨u₁, hu₁X, hu₁_degX⟩ := hex_end
  have ⟨hdu₁, hu₁_t1⟩ := (Finset.mem_filter.mp hu₁X).2
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by rw [← degreeNeighborCount_def]; omega :
    0 < (degreeNeighborFinset G 1 u₁).card)
  obtain ⟨hu₁v₁, hdv₁⟩ := (mem_degreeNeighborFinset _ _ _ _).mp hv₁
  obtain ⟨a, b, hab, hav₁, hbv₁, hu₁a, hu₁b, hNu₁'⟩ :=
    exists_two_other_neighbors_of_degree_three hdu₁ hu₁v₁
  have hnot_both_X : ¬ (a ∈ X ∧ b ∈ X) := fun ⟨haX, hbX⟩ ↦ by
    have hcard := Finset.card_le_card (show ({a, b} : Finset V) ⊆ G.neighborFinset u₁ ∩ X from
      fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;>
          exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ‹_›, ‹_›⟩)
    rw [Finset.card_pair hab] at hcard; omega
  have hex_xu₂ : ∃ x u₂ : V, x ∉ X ∧ G.neighborFinset u₁ = {v₁, u₂, x} ∧
      G.Adj u₁ x ∧ G.Adj u₁ u₂ ∧ x ≠ v₁ ∧ u₂ ≠ v₁ := by
    by_cases haX : a ∈ X
    · exact ⟨b, a, fun h ↦ hnot_both_X ⟨haX, h⟩, hNu₁', hu₁b, hu₁a, hbv₁, hav₁⟩
    · exact ⟨a, b, haX, by rw [hNu₁']; ext; simp; grind, hu₁a, hu₁b, hav₁, hbv₁⟩
  obtain ⟨x, u₂, hx_notX, hNu₁, hu₁x, hu₁u₂, hxv₁, hu₂v₁⟩ := hex_xu₂
  have hdx := hG.degree_eq_three_of_adj_pendant_hub hdu₁ hu₁v₁ hdv₁ hu₁x hxv₁
  have hdu₂ := hG.degree_eq_three_of_adj_pendant_hub hdu₁ hu₁v₁ hdv₁ hu₁u₂ hu₂v₁
  have hNxu₂ : ¬ G.Adj x u₂ := fun h ↦
    hG.not_triangle_with_degree_one_neighbor hu₁x h hu₁u₂.symm hu₁v₁ hdv₁
  have hx_no1 : degreeNeighborCount G 1 x = 0 := by
    have hle := hG.degreeNeighborCount_one_le_one x
    by_contra hne0; exact hx_notX (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdx, by omega⟩)
  obtain ⟨x₁, x₂, _, hx₁u₁, hx₂u₁, hxx₁, hxx₂, hNx⟩ :=
    exists_two_other_neighbors_of_degree_three hdx hu₁x.symm
  have hdx₁ := hG.degree_eq_two_of_path_from_pendant hdu₁ hu₁v₁ hdv₁ hu₁x hdx hx_no1 hxx₁ hx₁u₁
  have hdx₂ := hG.degree_eq_two_of_path_from_pendant hdu₁ hu₁v₁ hdv₁ hu₁x hdx hx_no1 hxx₂ hx₂u₁
  have hu₂_t1_le := hG.degreeNeighborCount_one_le_one u₂
  rcases (by omega : degreeNeighborCount G 1 u₂ = 1 ∨ degreeNeighborCount G 1 u₂ = 0) with h1 | h0
  · exact hG.not_case1 hNu₁ hNx hdu₁ hdu₂ hdv₁ hdx hdx₁ hdx₂ hNxu₂ h1
  · exact hG.not_case2 hNu₁ hNx hdu₁ hdu₂ hdv₁ hdx hdx₁ hdx₂ hNxu₂ hx_no1 h0

/-- Every vertex in a minimal counterexample has degree at least `2`. -/
theorem two_le_degree (hG : IsMinimalCounterexample G) (v : V) : 2 ≤ G.degree v := by
  have := hG.one_le_degree v; have := hG.degree_ne_one v; omega

/-- Every vertex in a minimal counterexample has degree `2` or `3`. -/
theorem degree_eq_two_or_three (hG : IsMinimalCounterexample G) (v : V) :
    G.degree v = 2 ∨ G.degree v = 3 := by
  have := hG.two_le_degree v; have := (isSubcubic_def G).mp hG.isSubcubic v; omega

end IsMinimalCounterexample

end Papers.arxiv_2112_11720

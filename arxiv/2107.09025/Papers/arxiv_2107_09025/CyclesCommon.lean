module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.Abel

/-!
# Shared Cycle-Graph Helpers and Range-Loop Utilities

Common basic properties of `SimpleGraph.cycleGraph`, degree and isolation lemmas for
`inducedSumGraph`, cycle reparametrization, finite cycle-labeling builders, and verified range
iteration helpers for Rupert Li, *"The spum and sum-diameter of graphs: labelings of sum graphs"*
(`arXiv:2107.09025`).

## Main declarations

- `card_cycleGraph_verts`, `cycleGraph_degree`, `cycleGraph_not_isIsolated`,
  `cycleGraph_minDegree`, `cycleGraph_maxDegree`: order and 2-regularity of
  `SimpleGraph.cycleGraph n` for $n \ge 3$
- `degree_addIsolated_inr`, `isolated_not_sum_mem`, `not_zero_mem_of_maxDegree_le_two`,
  `addIsolatedCycleIso`, `finite_cycle_labeling`: isolation helpers and cycle labeling builders
- `anyInRange`, `anyInRange_true_of_exists`, `anyInRange_false_of_forall`,
  `forall_false_of_anyInRange_false`, `exists_cycleGraph_reparam`: verified range iteration and
  cycle reparametrization
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

open Finset

/-! ### 1. Basic Cycle Properties and Isolation Helpers -/

/-- `SimpleGraph.cycleGraph n` has `n` vertices. -/
lemma card_cycleGraph_verts (n : ℕ) : Fintype.card (Fin n) = n := Fintype.card_fin n

/-- For `n ≥ 3`, every vertex of `SimpleGraph.cycleGraph n` has degree `2`. -/
lemma cycleGraph_degree {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact SimpleGraph.cycleGraph_degree_three_le

/-- For `n ≥ 3`, `SimpleGraph.cycleGraph n` has no isolated vertices. -/
lemma cycleGraph_not_isIsolated {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ¬ (SimpleGraph.cycleGraph n).IsIsolated v := fun hv ↦ by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact hv (v + 1) (TauCeti.cycleGraph_adj_add_one hn v)

/-- For `n ≥ 3`, `SimpleGraph.cycleGraph n` has minimum degree `2`. -/
lemma cycleGraph_minDegree {n : ℕ} (hn : 3 ≤ n) : (SimpleGraph.cycleGraph n).minDegree = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := (SimpleGraph.cycleGraph n).exists_minimal_degree_vertex
  rw [hv, cycleGraph_degree hn v]

/-- For `n ≥ 3`, `SimpleGraph.cycleGraph n` has maximum degree `2`. -/
lemma cycleGraph_maxDegree {n : ℕ} (hn : 3 ≤ n) : (SimpleGraph.cycleGraph n).maxDegree = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := (SimpleGraph.cycleGraph n).exists_maximal_degree_vertex
  rw [hv, cycleGraph_degree hn v]

/-- Every isolated vertex `e (Sum.inr j)` has degree `0` in `inducedSumGraph L`. -/
lemma degree_addIsolated_inr {V : Type*} {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (e : addIsolated G k ≃g inducedSumGraph L) (j : Fin k) :
    (inducedSumGraph L).degree (e (Sum.inr j)) = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
  intro w hw
  have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
  rw [← e.apply_symm_apply w] at hadj
  have hG := e.map_adj_iff.mp hadj
  rcases hsym : e.symm w with i | j' <;> rw [hsym] at hG
  · exact addIsolated_adj_inr_inl hG
  · exact addIsolated_adj_inr_inr hG

/-- No isolated label `z ∈ L \ vertexLabels e` is adjacent to any distinct label `x ∈ L`. -/
lemma isolated_not_sum_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (e : addIsolated G k ≃g inducedSumGraph L) {z x : ℤ}
    (hz : z ∈ L \ vertexLabels e) (hx : x ∈ L) (hne : z ≠ x) : z + x ∉ L := by
  intro hm
  obtain ⟨u, hu⟩ := e.surjective ⟨z, (mem_sdiff.mp hz).1⟩
  rcases u with v | idx
  · have hvz : (e (Sum.inl v)).1 = z := congrArg Subtype.val hu
    exact (mem_sdiff.mp hz).2 (hvz ▸ mem_image_of_mem _ (mem_univ v))
  · have hadj : (inducedSumGraph L).Adj (e (Sum.inr idx)) ⟨x, hx⟩ := by
      rw [hu]; exact inducedSumGraph_adj.mpr ⟨hne, hm⟩
    have hpos : 0 < (inducedSumGraph L).degree (e (Sum.inr idx)) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨⟨x, hx⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
    have := degree_addIsolated_inr e idx; omega

/-- In an integral sum labeling of a graph of order `≥ 4` with maximum degree `≤ 2`, `0 ∉ L`. -/
lemma not_zero_mem_of_maxDegree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 4 ≤ Fintype.card V) (hmax : ∀ v : V, G.degree v ≤ 2)
    {k : ℕ} {L : Finset ℤ} (e : addIsolated G k ≃g inducedSumGraph L) : (0 : ℤ) ∉ L := by
  intro hz0
  have hcardL : 4 ≤ L.card := by have := card_eq_add_isolated e; omega
  have hsub : L.erase 0 ⊆ ((inducedSumGraph L).neighborFinset ⟨0, hz0⟩).image Subtype.val := by
    intro x hx; obtain ⟨hne, hxL⟩ := mem_erase.mp hx
    exact mem_image.mpr ⟨⟨x, hxL⟩,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (inducedSumGraph_adj.mpr ⟨hne.symm, by simpa⟩),
      rfl⟩
  have hdeg3 : 3 ≤ (inducedSumGraph L).degree ⟨0, hz0⟩ := by
    have hc := card_le_card hsub; rw [card_erase_of_mem hz0] at hc
    rw [card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    omega
  obtain ⟨u, hu⟩ := e.surjective ⟨0, hz0⟩
  rcases u with v | i
  · rw [← hu, degree_in_inducedSumGraph_eq e v] at hdeg3; have := hmax v; omega
  · rw [← hu, degree_addIsolated_inr e i] at hdeg3; omega

/-! ### 2. Cycle Isomorphism Builders -/

/-- Reusable builder constructing `addIsolated (cycleGraph n) k ≃g inducedSumGraph L` from an
injective cycle vertex labeling `f : Fin n → ℤ` and isolated vertex labeling `iso : Fin k → ℤ`. -/
noncomputable def addIsolatedCycleIso {n k : ℕ} {L : Finset ℤ} (f : Fin n → ℤ) (iso : Fin k → ℤ)
    (hL : L = univ.image f ∪ univ.image iso)
    (hf_inj : Function.Injective f) (hiso_inj : Function.Injective iso)
    (hdisj : ∀ i j, f i ≠ iso j)
    (hcyc : ∀ i j : Fin n, i ≠ j →
      (f i + f j ∈ L ↔ (i - j).val = 1 ∨ (j - i).val = 1))
    (hiso_adj : ∀ j : Fin k, ∀ x ∈ L, iso j ≠ x → iso j + x ∉ L) :
    addIsolated (SimpleGraph.cycleGraph n) k ≃g inducedSumGraph L := by
  classical
  have hfL : ∀ i, f i ∈ L := fun i ↦ hL ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hisoL : ∀ j, iso j ∈ L := fun j ↦ hL ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  let toF : Fin n ⊕ Fin k → L := Sum.elim (fun i ↦ ⟨f i, hfL i⟩) (fun j ↦ ⟨iso j, hisoL j⟩)
  have hbij : Function.Bijective toF := by
    refine ⟨?_, ?_⟩
    · rintro (i₁ | j₁) (i₂ | j₂) hEq
      · exact congrArg Sum.inl (hf_inj (congrArg Subtype.val hEq))
      · exact absurd (congrArg Subtype.val hEq) (hdisj i₁ j₂)
      · exact absurd (congrArg Subtype.val hEq).symm (hdisj i₂ j₁)
      · exact congrArg Sum.inr (hiso_inj (congrArg Subtype.val hEq))
    · rintro ⟨x, hx⟩; rw [hL] at hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact ⟨Sum.inl i, rfl⟩
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact ⟨Sum.inr j, rfl⟩
  refine ⟨Equiv.ofBijective toF hbij, ?_⟩
  rintro (i₁ | j₁) (i₂ | j₂)
  · change (f i₁ ≠ f i₂ ∧ f i₁ + f i₂ ∈ L) ↔
      (addIsolated (SimpleGraph.cycleGraph n) k).Adj (Sum.inl i₁) (Sum.inl i₂)
    rw [addIsolated_adj_inl_inl]
    by_cases hij : i₁ = i₂
    · subst hij; simp
    · rw [SimpleGraph.cycleGraph_adj']
      exact ⟨fun h ↦ (hcyc i₁ i₂ hij).mp h.2, fun h ↦ ⟨hf_inj.ne hij, (hcyc i₁ i₂ hij).mpr h⟩⟩
  · change (f i₁ ≠ iso j₂ ∧ f i₁ + iso j₂ ∈ L) ↔
      (addIsolated (SimpleGraph.cycleGraph n) k).Adj (Sum.inl i₁) (Sum.inr j₂)
    simp only [addIsolated_adj_inl_inr, iff_false, not_and]
    exact fun _ hm ↦ hiso_adj j₂ (f i₁) (hfL i₁) (hdisj i₁ j₂).symm (by rwa [add_comm])
  · change (iso j₁ ≠ f i₂ ∧ iso j₁ + f i₂ ∈ L) ↔
      (addIsolated (SimpleGraph.cycleGraph n) k).Adj (Sum.inr j₁) (Sum.inl i₂)
    simp only [addIsolated_adj_inr_inl, iff_false, not_and]
    exact fun hne hm ↦ hiso_adj j₁ (f i₂) (hfL i₂) hne hm
  · change (iso j₁ ≠ iso j₂ ∧ iso j₁ + iso j₂ ∈ L) ↔
      (addIsolated (SimpleGraph.cycleGraph n) k).Adj (Sum.inr j₁) (Sum.inr j₂)
    simp only [addIsolated_adj_inr_inr, iff_false, not_and]
    exact fun hne hm ↦ hiso_adj j₁ (iso j₂) (hisoL j₂) hne hm

/-- Finite certificate builder producing an integral cycle sum labeling `L` from explicit cycle
and isolated label lists. -/
lemma finite_cycle_labeling (verts isos : List ℤ)
    (hcert :
      let n := verts.length; let k := isos.length; let L := verts.toFinset ∪ isos.toFinset
      verts.Nodup ∧ isos.Nodup ∧ (∀ x ∈ verts, x ∉ isos) ∧
      (∀ i : Fin n, ∀ j : Fin n, i ≠ j →
        (verts[i.1] + verts[j.1] ∈ L ↔ (i - j).val = 1 ∨ (j - i).val = 1)) ∧
      (∀ j : Fin k, ∀ x ∈ L, isos[j.1] ≠ x → isos[j.1] + x ∉ L)) :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph verts.length) isos.length
      (verts.toFinset ∪ isos.toFinset) := by
  obtain ⟨hvn, hin, hdisj, hcyc, hiso⟩ := hcert
  have hImg : ∀ (l : List ℤ), univ.image (fun i : Fin l.length ↦ l[i.1]) = l.toFinset := fun l ↦ by
    ext x; simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩
  refine ⟨addIsolatedCycleIso (fun i : Fin verts.length ↦ verts[i.1])
    (fun j : Fin isos.length ↦ isos[j.1]) (by rw [hImg, hImg])
    (fun _ _ h ↦ List.nodup_iff_injective_getElem.mp hvn h)
    (fun _ _ h ↦ List.nodup_iff_injective_getElem.mp hin h)
    (fun i j h ↦ hdisj _ (List.getElem_mem i.2) (h ▸ List.getElem_mem j.2)) hcyc hiso⟩

/-! ### 3. Range Iteration and Cycle Reparametrization -/

/-- Generic loop testing `f w = true` for some `w ∈ [lo, lo + cnt)`. -/
def anyInRange (lo : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | cnt + 1 => match f lo with
    | true => true
    | false => anyInRange (Nat.add lo 1) f cnt

/-- `anyInRange lo f cnt = true` whenever `f w = true` for some `lo ≤ w < lo + cnt`. -/
lemma anyInRange_true_of_exists (f : ℕ → Bool) :
    ∀ cnt lo w, lo ≤ w → w < lo + cnt → f w = true → anyInRange lo f cnt = true
  | 0, _, _, h1, h2, _ => by omega
  | cnt + 1, lo, w, h1, h2, hfw => by
    dsimp [anyInRange]
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · rw [hfw]
    · cases hfl : f lo
      · change anyInRange (lo + 1) f cnt = true
        simpa [hfl] using anyInRange_true_of_exists f cnt (lo + 1) w (by omega) (by omega) hfw
      · rfl

/-- `anyInRange lo f cnt = false` iff `f w = false` for every `lo ≤ w < lo + cnt`. -/
lemma anyInRange_false_of_forall (f : ℕ → Bool) :
    ∀ cnt lo, (∀ w, lo ≤ w → w < lo + cnt → f w = false) → anyInRange lo f cnt = false
  | 0, _, _ => rfl
  | cnt + 1, lo, h => by
    dsimp [anyInRange]
    rw [h lo le_rfl (by omega)]
    exact anyInRange_false_of_forall f cnt (lo + 1) fun w hw1 hw2 ↦
      h w (by omega) (by omega)

/-- Extracting pointwise `f w = false` on `[lo, lo + cnt)` from `anyInRange lo f cnt = false`. -/
lemma forall_false_of_anyInRange_false (f : ℕ → Bool) :
    ∀ cnt lo, anyInRange lo f cnt = false → ∀ w, lo ≤ w → w < lo + cnt → f w = false
  | 0, _, _, _, h1, h2 => by omega
  | cnt + 1, lo, ha, w, h1, h2 => by
    dsimp [anyInRange] at ha
    cases hfl : f lo with
    | true => rw [hfl] at ha; cases ha
    | false =>
      rw [hfl] at ha
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact hfl
      · exact forall_false_of_anyInRange_false f cnt (lo + 1) ha w (by omega) (by omega)

/-- Cyclic rotation/reflection of `Fin n` placing `i₀` at `0` with `g 1` and `g ⟨n - 1, _⟩`
chosen via `rev`. -/
lemma exists_cycleGraph_reparam {n : ℕ} (hn : 3 ≤ n) (i₀ : Fin n) (rev : Bool) :
    ∃ g : Fin n ≃ Fin n, g ⟨0, by omega⟩ = i₀ ∧
      (∀ i : Fin n, (SimpleGraph.cycleGraph n).Adj (g i) (g (i + ⟨1, by omega⟩))) ∧
      (rev = false → g ⟨1, by omega⟩ = i₀ + ⟨1, by omega⟩ ∧
        g ⟨n - 1, by omega⟩ = i₀ - ⟨1, by omega⟩) ∧
      (rev = true → g ⟨1, by omega⟩ = i₀ - ⟨1, by omega⟩ ∧
        g ⟨n - 1, by omega⟩ = i₀ + ⟨1, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hlast : (⟨m + 3 - 1, by omega⟩ : Fin (m + 3)) = -1 := by
    ext; simp [Nat.mod_eq_of_lt (show m + 2 < m + 3 by omega),
      Fin.val_neg' (1 : Fin (m + 3))]
  have hzero : (⟨0, by omega⟩ : Fin (m + 3)) = 0 := rfl
  have hone : (⟨1, by omega⟩ : Fin (m + 3)) = 1 := by
    ext; simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega)]
  have hadj_diff : ∀ x y : Fin (m + 3), (x - y = 1 ∨ y - x = 1) →
      (SimpleGraph.cycleGraph (m + 3)).Adj x y := fun x y h ↦ by
    rw [SimpleGraph.cycleGraph_adj]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  simp only [hzero, hone]
  cases rev with
  | false =>
    refine ⟨Equiv.addLeft i₀, by simp, fun i ↦ hadj_diff _ _ (Or.inr (by
      change (i₀ + (i + 1)) - (i₀ + i) = 1; abel)),
      fun _ ↦ ⟨rfl, by rw [hlast]; change i₀ + (-1 : Fin (m + 3)) = i₀ - 1; abel⟩, by simp⟩
  | true =>
    refine ⟨(Equiv.neg (Fin (m + 3))).trans (Equiv.addLeft i₀), by simp,
      fun i ↦ hadj_diff _ _ (Or.inl (by
        change (i₀ + -i) - (i₀ + -(i + 1)) = 1; abel)),
      by simp, fun _ ↦ ⟨by change i₀ + (-1 : Fin (m + 3)) = i₀ - 1; abel,
        by rw [hlast]; change i₀ + -(-1 : Fin (m + 3)) = i₀ + 1; abel⟩⟩

end Papers.arxiv_2107_09025

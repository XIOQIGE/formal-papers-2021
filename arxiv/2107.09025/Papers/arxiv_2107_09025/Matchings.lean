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
public import Papers.arxiv_2107_09025.DegreeBounds
public import PaperLib.Combinatorics.SimpleGraph.Kneser

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Spum and Integral Spum of Matchings

Formalization of Section 6 (`\label{section: spum ispum nK2}`, Theorems 6.1 and 6.2) of
Rupert Li, *"The spum and sum-diameter of graphs: labelings of sum graphs"* (`arXiv:2107.09025`).

## Main declarations

- `matchingGraph`, `matchingGraph_def`, `matchingGraph_adj`, `card_matchingGraph_verts`,
  `matchingGraph_not_isIsolated`, `matchingGraph_degree`, `matchingGraph_minDegree`,
  `matchingGraph_maxDegree`, `matchingGraphOneIsoTop`
- `spum_matchingGraph`: $\sigma(nK_2) = 1$,
  $\mathrm{spum}(nK_2) = 4n - 2$ ($n \ge 1$)
- `ispum_matchingGraph`: $\zeta(nK_2) = 0$,
  $\mathrm{ispum}(nK_2) = 4$ if $n = 2$ else $4n - 3$ ($n \ge 1$)
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

open Finset

/-! ### 1. Matching Graph Carrier and Basic Degree Properties -/

/-- The matching graph `n K_2` constructed as the disjoint union of `n` copies of `K_2`. -/
def matchingGraph (n : ℕ) : SimpleGraph (Σ _ : Fin n, Fin 2) :=
  SimpleGraph.disjointUnion (fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin 2)))

/-- Definitional unfolding of `matchingGraph`. -/
lemma matchingGraph_def (n : ℕ) :
    matchingGraph n = SimpleGraph.disjointUnion (fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin 2))) := rfl

/-- Adjacency characterization for `matchingGraph`. -/
@[simp]
lemma matchingGraph_adj {n : ℕ} (x y : Σ _ : Fin n, Fin 2) :
    (matchingGraph n).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩; by_cases hij : i = j
  · subst hij; rw [matchingGraph_def, SimpleGraph.disjointUnion_adj_mk_mk]; simp
  · rw [matchingGraph_def]
    exact iff_of_false (SimpleGraph.not_disjointUnion_adj_of_ne _ hij) (fun ⟨h, _⟩ ↦ hij h)

/-- Decidability of adjacency in `matchingGraph n`. -/
instance instDecidableRelMatchingGraphAdj (n : ℕ) : DecidableRel (matchingGraph n).Adj :=
  fun x y ↦ decidable_of_iff (x.1 = y.1 ∧ x.2 ≠ y.2) (matchingGraph_adj x y).symm

/-- The matching graph `matchingGraph n` has `2 * n` vertices. -/
lemma card_matchingGraph_verts (n : ℕ) :
    Fintype.card (Σ _ : Fin n, Fin 2) = 2 * n := by simp [mul_comm]

/-- Every vertex in `matchingGraph n` is non-isolated. -/
lemma matchingGraph_not_isIsolated (n : ℕ) (v : Σ _ : Fin n, Fin 2) :
    ¬ (matchingGraph n).IsIsolated v := by
  intro hiso; rcases v with ⟨i, a⟩
  refine hiso ⟨i, a + 1⟩ ((matchingGraph_adj _ _).mpr ⟨rfl, by dsimp only; fin_cases a <;> decide⟩)

/-- Every vertex in `matchingGraph n` has degree `1`. -/
lemma matchingGraph_degree (n : ℕ) (v : Σ _ : Fin n, Fin 2) : (matchingGraph n).degree v = 1 := by
  rcases v with ⟨i, a⟩
  have hnb : (matchingGraph n).neighborFinset ⟨i, a⟩ = {⟨i, a + 1⟩} := by
    ext ⟨j, b⟩; simp only [SimpleGraph.mem_neighborFinset, matchingGraph_adj, mem_singleton,
      Sigma.mk.inj_iff]
    refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun ⟨h1, h⟩ ↦ ?_⟩
    · subst h1; refine ⟨rfl, heq_of_eq ?_⟩; fin_cases a <;> fin_cases b <;> simp_all
    · subst h1; subst h; exact ⟨rfl, by fin_cases a <;> decide⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, card_singleton]

/-- For `1 ≤ n`, `matchingGraph n` has minimum degree `1`. -/
lemma matchingGraph_minDegree {n : ℕ} (hn : 1 ≤ n) : (matchingGraph n).minDegree = 1 := by
  have : Nonempty (Σ _ : Fin n, Fin 2) := ⟨⟨⟨0, hn⟩, 0⟩⟩
  obtain ⟨v, hv⟩ := (matchingGraph n).exists_minimal_degree_vertex; rw [hv, matchingGraph_degree]

/-- For `1 ≤ n`, `matchingGraph n` has maximum degree `1`. -/
lemma matchingGraph_maxDegree {n : ℕ} (hn : 1 ≤ n) : (matchingGraph n).maxDegree = 1 := by
  have : Nonempty (Σ _ : Fin n, Fin 2) := ⟨⟨⟨0, hn⟩, 0⟩⟩
  obtain ⟨v, hv⟩ := (matchingGraph n).exists_maximal_degree_vertex; rw [hv, matchingGraph_degree]

/-- The single-edge matching `matchingGraph 1` is isomorphic to `K_2`. -/
def matchingGraphOneIsoTop : matchingGraph 1 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun x := x.2
  invFun a := ⟨0, a⟩
  left_inv x := by rcases x with ⟨i, a⟩; fin_cases i; rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩; fin_cases i; fin_cases j; simp

/-! ### 2. Induced Sum Graph Isomorphism Builders and Spum of Matchings -/

private noncomputable def inducedSumGraphIsoOfBij {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {L : Finset ℤ} (f : V ⊕ Fin k → ℤ) (hf_mem : ∀ x, f x ∈ L) (hf_inj : Function.Injective f)
    (hf_surj : ∀ y ∈ L, ∃ x, f x = y)
    (hf_adj : ∀ x y, (f x ≠ f y ∧ f x + f y ∈ L) ↔ (addIsolated G k).Adj x y) :
    addIsolated G k ≃g inducedSumGraph L where
  toEquiv := Equiv.ofBijective (fun x ↦ ⟨f x, hf_mem x⟩)
    ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := hf_surj y hy; ⟨x, Subtype.ext hx⟩⟩
  map_rel_iff' {x y} := inducedSumGraph_adj.trans (hf_adj x y)

private noncomputable def inducedSumGraphZeroIsoOfBij {V : Type*} {G : SimpleGraph V}
    {L : Finset ℤ} (f : V → ℤ) (hf_mem : ∀ x, f x ∈ L) (hf_inj : Function.Injective f)
    (hf_surj : ∀ y ∈ L, ∃ x, f x = y)
    (hf_adj : ∀ x y, (f x ≠ f y ∧ f x + f y ∈ L) ↔ G.Adj x y) :
    addIsolated G 0 ≃g inducedSumGraph L :=
  inducedSumGraphIsoOfBij (Sum.elim f Fin.elim0)
    (fun x ↦ match x with | Sum.inl v => hf_mem v | Sum.inr i => Fin.elim0 i)
    (fun x y h ↦ match x, y with
      | Sum.inl _, Sum.inl _ => congrArg Sum.inl (hf_inj h)
      | Sum.inr i, _ => Fin.elim0 i | _, Sum.inr i => Fin.elim0 i)
    (fun y hy ↦ let ⟨x, hx⟩ := hf_surj y hy; ⟨Sum.inl x, hx⟩)
    (fun x y ↦ match x, y with
      | Sum.inl u, Sum.inl v => (hf_adj u v).trans addIsolated_adj_inl_inl.symm
      | Sum.inr i, _ => Fin.elim0 i | _, Sum.inr i => Fin.elim0 i)

private lemma spum_matchingGraph_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : Finset ℤ, IsSumLabelingWith (matchingGraph n) 1 L ∧ labelRange L = 4 * n - 2 := by
  let L : Finset ℤ := Icc (2 * (n : ℤ) - 1) (4 * (n : ℤ) - 2) ∪ {6 * (n : ℤ) - 3}
  let lblᵥ : (Σ _ : Fin n, Fin 2) → ℤ
    | ⟨i, 0⟩ => 2 * (n : ℤ) - 1 + i.1 | ⟨i, 1⟩ => 4 * (n : ℤ) - 2 - i.1
  let lbl : (Σ _ : Fin n, Fin 2) ⊕ Fin 1 → ℤ := Sum.elim lblᵥ (fun _ ↦ 6 * (n : ℤ) - 3)
  have hL_bd : ∀ z ∈ L, 2 * (n : ℤ) - 1 ≤ z ∧ z ≤ 6 * (n : ℤ) - 3 := fun z hz ↦ by
    rcases mem_union.mp hz with h | h <;> [rw [mem_Icc] at h; rw [mem_singleton] at h] <;> omega
  have hmem_L : ∀ x, lbl x ∈ L := fun
    | Sum.inl ⟨_, a⟩ =>
      mem_union_left _ (mem_Icc.mpr (by fin_cases a <;> dsimp [lbl, lblᵥ] <;> omega))
    | Sum.inr _ => mem_union_right _ (mem_singleton_self _)
  have hinj : Function.Injective lbl := by
    rintro (⟨i, a⟩ | i) (⟨j, b⟩ | j) hEq
    · fin_cases a <;> fin_cases b <;> dsimp [lbl, lblᵥ] at hEq <;>
        first | omega | (have hij : i = j := Fin.ext (by omega); subst hij; rfl)
    · fin_cases a <;> dsimp [lbl, lblᵥ] at hEq <;> omega
    · fin_cases b <;> dsimp [lbl, lblᵥ] at hEq <;> omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have hsurj : ∀ y ∈ L, ∃ x, lbl x = y := fun y hy ↦ match mem_union.mp hy with
    | Or.inl hIcc => by
        rw [mem_Icc] at hIcc; by_cases hle : y ≤ 3 * (n : ℤ) - 2
        · exact ⟨Sum.inl ⟨⟨(y - (2 * n - 1)).toNat, by omega⟩, 0⟩, by dsimp [lbl, lblᵥ]; omega⟩
        · exact ⟨Sum.inl ⟨⟨(4 * n - 2 - y).toNat, by omega⟩, 1⟩, by dsimp [lbl, lblᵥ]; omega⟩
    | Or.inr hsing => ⟨Sum.inr 0, (mem_singleton.mp hsing).symm⟩
  have h01 : ∀ i j : Fin n,
      (lblᵥ ⟨i, 0⟩ ≠ lblᵥ ⟨j, 1⟩ ∧ lblᵥ ⟨i, 0⟩ + lblᵥ ⟨j, 1⟩ ∈ L) ↔ i = j := fun i j ↦ by
    dsimp [lblᵥ]; refine ⟨fun ⟨_, hs⟩ ↦ ?_, fun hij ↦ ⟨by omega, mem_union_right _
      (mem_singleton.mpr (by have := congrArg Fin.val hij; omega))⟩⟩
    rcases mem_union.mp hs with h | h <;> [rw [mem_Icc] at h; rw [mem_singleton] at h]
    exacts [by omega, Fin.ext (by omega)]
  have hadj : ∀ x y, (lbl x ≠ lbl y ∧ lbl x + lbl y ∈ L) ↔
      (addIsolated (matchingGraph n) 1).Adj x y := by
    rintro (⟨i, a⟩ | k) (⟨j, b⟩ | l)
    · rw [addIsolated_adj_inl_inl, matchingGraph_adj]; fin_cases a <;> fin_cases b
      · refine ⟨fun ⟨hne, hs⟩ ↦ ?_, fun ⟨_, h⟩ ↦ absurd rfl h⟩
        dsimp [lbl, lblᵥ] at hne hs; rcases mem_union.mp hs with h | h <;>
          [rw [mem_Icc] at h; rw [mem_singleton] at h] <;> omega
      · simpa [lbl] using h01 i j
      · simpa [lbl, ne_comm, add_comm] using (h01 j i).trans eq_comm
      · refine ⟨fun ⟨_, hs⟩ ↦ ?_, fun ⟨_, h⟩ ↦ absurd rfl h⟩
        have hbd := (hL_bd _ hs).2; dsimp [lbl, lblᵥ] at hbd; omega
    · simp only [addIsolated_adj_inl_inr, iff_false, not_and]; intro _ hs
      have := (hL_bd _ hs).2; fin_cases a <;> dsimp [lbl, lblᵥ] at this <;> omega
    · simp only [addIsolated_adj_inr_inl, iff_false, not_and]; intro _ hs
      have := (hL_bd _ hs).2; fin_cases b <;> dsimp [lbl, lblᵥ] at this <;> omega
    · simp only [addIsolated_adj_inr_inr, iff_false, not_and]; intro _ hs
      have := (hL_bd _ hs).2; dsimp [lbl] at this; omega
  have hrng := labelRange_eq_of_bounds (L := L) ⟨_, mem_union_right _ (mem_singleton_self _)⟩
    (a := 2 * (n : ℤ) - 1) (b := 6 * (n : ℤ) - 3)
    (mem_union_left _ (mem_Icc.mpr ⟨le_rfl, by omega⟩)) (fun z hz ↦ (hL_bd z hz).1)
    (mem_union_right _ (mem_singleton_self _)) (fun z hz ↦ (hL_bd z hz).2)
  exact ⟨L, ⟨fun z hz ↦ by have := (hL_bd z hz).1; omega,
    ⟨inducedSumGraphIsoOfBij lbl hmem_L hinj hsurj hadj⟩⟩, by omega⟩

/-- For all `n ≥ 1`, `sumNumber (matchingGraph n) = 1` and `spum (matchingGraph n) = 4 * n - 2`.
-/
theorem spum_matchingGraph {n : ℕ} (hn : 1 ≤ n) :
    sumNumber (matchingGraph n) = 1 ∧ spum (matchingGraph n) = 4 * n - 2 := by
  obtain ⟨L, hL, hr⟩ := spum_matchingGraph_upper hn
  have : Nonempty (Σ _ : Fin n, Fin 2) := ⟨⟨⟨0, hn⟩, 0⟩⟩
  have hσ : sumNumber (matchingGraph n) = 1 := le_antisymm (sumNumber_le_of_isSumLabelingWith hL)
    (sumNumber_pos_of_no_isolated (matchingGraph_not_isIsolated n))
  refine ⟨hσ, le_antisymm (hr ▸ spum_le_of_labeling (hσ ▸ hL)) ?_⟩
  have hbd := spum_ge_degree_bound (matchingGraph n) (matchingGraph_not_isIsolated n)
  rw [card_matchingGraph_verts, matchingGraph_maxDegree hn, matchingGraph_minDegree hn] at hbd
  omega

/-! ### 3. Integral Spum of Matchings -/

private lemma int_card_Icc {a b : ℤ} (h : a ≤ b) : ((Icc a b).card : ℤ) = b + 1 - a := by
  rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]

private def negIso (L : Finset ℤ) : inducedSumGraph L ≃g inducedSumGraph (L.image (-·)) where
  toFun x := ⟨-x.1, mem_image_of_mem _ x.2⟩
  invFun y := ⟨-y.1, by obtain ⟨x, hx, hxy⟩ := mem_image.mp y.2; simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv y := Subtype.ext (neg_neg y.1)
  map_rel_iff' {u v} := by
    simp only [inducedSumGraph_adj, Equiv.coe_fn_mk, ne_eq, neg_inj]
    refine ⟨fun ⟨hne, hm⟩ ↦ ?_, fun ⟨hne, hm⟩ ↦ ⟨hne, neg_add u.1 v.1 ▸ mem_image_of_mem _ hm⟩⟩
    obtain ⟨w, hw, _⟩ := mem_image.mp hm; exact ⟨hne, (by linarith : u.1 + v.1 = w) ▸ hw⟩

private lemma matchingGraph_zero_isol_degree {n : ℕ} {L : Finset ℤ}
    (e : addIsolated (matchingGraph n) 0 ≃g inducedSumGraph L) (x : L) :
    (inducedSumGraph L).degree x = 1 := by
  obtain ⟨v | i, hv⟩ := e.toEquiv.surjective x
  · have hv' : e (Sum.inl v) = x := hv
    rw [← hv', degree_in_inducedSumGraph_eq e v, matchingGraph_degree]
  · exact Fin.elim0 i

private lemma not_two_neighbors_of_degree_one {n : ℕ} {L : Finset ℤ}
    (e : addIsolated (matchingGraph n) 0 ≃g inducedSumGraph L) {x y₁ y₂ : ℤ}
    (hx : x ∈ L) (hy₁ : y₁ ∈ L) (hy₂ : y₂ ∈ L)
    (hne₁ : x ≠ y₁) (hsum₁ : x + y₁ ∈ L) (hne₂ : x ≠ y₂) (hsum₂ : x + y₂ ∈ L) : y₁ = y₂ := by
  have hm {y} (hy : y ∈ L) (hn : x ≠ y) (hs : x + y ∈ L) :
      (⟨y, hy⟩ : L) ∈ (inducedSumGraph L).neighborFinset ⟨x, hx⟩ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (inducedSumGraph_adj.mpr ⟨hn, hs⟩)
  exact congrArg Subtype.val (card_le_one.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree,
    matchingGraph_zero_isol_degree e ⟨x, hx⟩]) _ (hm hy₁ hne₁ hsum₁) _ (hm hy₂ hne₂ hsum₂))

private lemma not_all_pos_of_matching_zero {n : ℕ} (hn : 1 ≤ n) {L : Finset ℤ}
    (e : addIsolated (matchingGraph n) 0 ≃g inducedSumGraph L) (hall : ∀ x ∈ L, 0 < x) : False := by
  have hL : L.Nonempty := ⟨(e (Sum.inl ⟨⟨0, hn⟩, 0⟩)).1, (e (Sum.inl ⟨⟨0, hn⟩, 0⟩)).2⟩
  have hdeg0 : (inducedSumGraph L).degree ⟨L.max' hL, max'_mem L hL⟩ = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero]; ext y
    simpa [SimpleGraph.mem_neighborFinset] using
      isIsolated_max_inducedSumGraph hL (by rwa [isPositiveLabels_def]) y
  have hdeg1 := matchingGraph_zero_isol_degree e ⟨L.max' hL, max'_mem L hL⟩; omega

private lemma mem_neg_and_pos_of_matching_zero {n : ℕ} (hn : 3 ≤ n) {L : Finset ℤ}
    (e : addIsolated (matchingGraph n) 0 ≃g inducedSumGraph L) :
    (0 : ℤ) ∉ L ∧ (L.filter (· < 0)).Nonempty ∧ (L.filter (0 < ·)).Nonempty := by
  have hcard : L.card = 2 * n := by rw [card_eq_add_isolated e, card_matchingGraph_verts, add_zero]
  have hz : (0 : ℤ) ∉ L := fun hz0 ↦ by
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := one_lt_card.mp
      (by rw [card_erase_of_mem hz0, hcard]; omega : 1 < (L.erase 0).card)
    rw [mem_erase] at hy₁ hy₂
    exact hne (not_two_neighbors_of_degree_one e hz0 hy₁.2 hy₂.2
      hy₁.1.symm (by simpa using hy₁.2) hy₂.1.symm (by simpa using hy₂.2))
  refine ⟨hz, ?_, ?_⟩ <;> by_contra hemp <;>
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
  · exact not_all_pos_of_matching_zero (by omega) e fun x hx ↦
      lt_of_le_of_ne (not_lt.mp (hemp hx)) (fun h0 ↦ hz (h0.symm ▸ hx))
  · refine not_all_pos_of_matching_zero (by omega) (e.trans (negIso L)) fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp (hemp hx)) (fun h0 ↦ hz (h0 ▸ hx)))

private lemma neg_image_stats {L : Finset ℤ} (hz : (0 : ℤ) ∉ L)
    (hS₁ : (L.filter (· < 0)).Nonempty) (hS₂ : (L.filter (0 < ·)).Nonempty) :
    (0 : ℤ) ∉ L.image (-·) ∧ ∃ (hS₁' : ((L.image (-·)).filter (· < 0)).Nonempty)
      (hS₂' : ((L.image (-·)).filter (0 < ·)).Nonempty),
      ((L.image (-·)).filter (0 < ·)).min' hS₂' = -((L.filter (· < 0)).max' hS₁) ∧
      ((L.image (-·)).filter (· < 0)).max' hS₁' = -((L.filter (0 < ·)).min' hS₂) := by
  have ⟨x₂, hx₂⟩ := hS₂; have ⟨x₁, hx₁⟩ := hS₁
  refine ⟨fun h ↦ by obtain ⟨w, hw, _⟩ := mem_image.mp h; exact hz ((by omega : w = 0) ▸ hw),
    ⟨-x₂, mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx₂).1,
      neg_neg_iff_pos.mpr (mem_filter.mp hx₂).2⟩⟩,
    ⟨-x₁, mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx₁).1,
      neg_pos.mpr (mem_filter.mp hx₁).2⟩⟩, ?_, ?_⟩
  · refine le_antisymm (min'_le _ _ (mem_filter.mpr ⟨mem_image_of_mem _
        (mem_filter.mp (max'_mem _ hS₁)).1, neg_pos.mpr (mem_filter.mp (max'_mem _ hS₁)).2⟩))
      (le_min' _ _ _ fun y hy ↦ by
        obtain ⟨x, hxL, rfl⟩ := mem_image.mp (mem_filter.mp hy).1
        exact neg_le_neg (le_max' _ x (mem_filter.mpr ⟨hxL, neg_pos.mp (mem_filter.mp hy).2⟩)))
  · refine le_antisymm (max'_le _ _ _ fun y hy ↦ by
      have hy' := mem_filter.mp hy; obtain ⟨x, hxL, rfl⟩ := mem_image.mp hy'.1
      exact neg_le_neg (min'_le _ x (mem_filter.mpr ⟨hxL, neg_lt_zero.mp hy'.2⟩)))
      (le_max' _ _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp (min'_mem _ hS₂)).1,
        neg_neg_iff_pos.mpr (mem_filter.mp (min'_mem _ hS₂)).2⟩))

private lemma add_mem_pos_of_mem_union {L S₃ : Finset ℤ} {p y : ℤ}
    (hy_U : y ∈ L.filter (· < 0) ∪ L.filter (0 < ·) ∪ S₃ ∪ (L.filter (0 < ·)).image (· - p))
    (hy_pos : 0 < y) (hy_nL : y ∉ L) (hS₃_le : ∀ z ∈ S₃, z ≤ 0) : y + p ∈ L.filter (0 < ·) := by
  simp only [mem_union] at hy_U; rcases hy_U with ((h1 | h2) | h3) | h4
  exacts [absurd (mem_filter.mp h1).2 (by omega), absurd (mem_filter.mp h2).1 hy_nL,
    absurd (hS₃_le y h3) (by omega),
    by obtain ⟨w, hw, _⟩ := mem_image.mp h4; exact (by omega : y + p = w) ▸ hw]

private lemma balanced_structure {n : ℕ} (hn : 3 ≤ n) {L : Finset ℤ}
    (e : addIsolated (matchingGraph n) 0 ≃g inducedSumGraph L)
    (hrange : (labelRange L : ℤ) = 4 * (n : ℤ) - 4) (hz : (0 : ℤ) ∉ L)
    (hS₁ : (L.filter (· < 0)).Nonempty) (hS₂ : (L.filter (0 < ·)).Nonempty)
    (hbal : (L.filter (0 < ·)).min' hS₂ ≤ -(L.filter (· < 0)).max' hS₁) :
    let S₁ := L.filter (· < 0); let S₂ := L.filter (0 < ·)
    let p := S₂.min' hS₂; let q := S₁.max' hS₁
    let S₃ := S₁.image (· + p); let S₄ := S₂.image (· - p)
    have hL : L.Nonempty := hS₂.mono (filter_subset _ _)
    q = -p ∧ Icc (L.min' hL) (L.max' hL) = S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∧
      Icc (-2 * p) (-p) ⊆ S₁ ∧ Icc p (2 * p) ⊆ S₂ ∧
      p ≤ (n : ℤ) - 1 ∧ Disjoint L (Icc (2 * p + 1) (3 * p)) := by
  intro S₁ S₂ p q S₃ S₄ hL
  have hpq : p ≤ -q := hbal
  obtain ⟨hp_L, hp_pos⟩ := mem_filter.mp (S₂.min'_mem hS₂)
  obtain ⟨hq_L, hq_neg⟩ := mem_filter.mp (S₁.max'_mem hS₁)
  have hS₁₂_union : S₁ ∪ S₂ = L := by
    ext x; simp only [mem_union, mem_filter, S₁, S₂]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hx ↦ ?_⟩
    rcases lt_trichotomy x 0 with h | rfl | h; exacts [Or.inl ⟨hx, h⟩, absurd hx hz, Or.inr ⟨hx, h⟩]
  have hS₁₂_disj : Disjoint S₁ S₂ := disjoint_left.mpr fun x h1 h2 ↦ by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hS₁₂_card : (S₁.card : ℤ) + S₂.card = 2 * n := by exact_mod_cast (by
    rw [← card_union_of_disjoint hS₁₂_disj, hS₁₂_union,
      card_eq_add_isolated e, card_matchingGraph_verts, add_zero])
  have hS₃_card : S₃.card = S₁.card := card_image_of_injective _ (fun a b h ↦ by omega)
  have hS₄_card : S₄.card = S₂.card := card_image_of_injective _ (fun a b h ↦ by omega)
  have hS₁_bd : ∀ x ∈ S₁, L.min' hL ≤ x ∧ x ≤ q :=
    fun x hx ↦ ⟨L.min'_le x (mem_filter.mp hx).1, S₁.le_max' x hx⟩
  have hS₂_bd : ∀ x ∈ S₂, p ≤ x ∧ x ≤ L.max' hL :=
    fun x hx ↦ ⟨S₂.min'_le x hx, L.le_max' x (mem_filter.mp hx).1⟩
  have hS₃_bd : ∀ y ∈ S₃, L.min' hL < y ∧ y ≤ q + p := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; have := hS₁_bd x hx; omega
  have hS₄_bd : ∀ y ∈ S₄, 0 ≤ y ∧ y < L.max' hL := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; have := hS₂_bd x hx; omega
  have hU_sub : S₁ ∪ S₂ ∪ S₃ ∪ S₄ ⊆ Icc (L.min' hL) (L.max' hL) := fun y hy ↦ by
    have := L.min'_le q hq_L; have := L.le_max' p hp_L; simp only [mem_union] at hy
    rcases hy with ((h | h) | h) | h <;>
      [have := hS₁_bd y h; have := hS₂_bd y h; have := hS₃_bd y h; have := hS₄_bd y h] <;>
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hS₃₄_le : (S₃ ∩ S₄).card ≤ 1 := (card_le_card (fun x hx ↦ mem_singleton.mpr <| by
    have := (hS₃_bd x (mem_inter.mp hx).1).2; have := (hS₄_bd x (mem_inter.mp hx).2).1; omega
    : S₃ ∩ S₄ ⊆ {0})).trans (by simp)
  have h_sub_p_le : ((S₁ ∩ S₃) ∪ ((S₂ ∩ S₄) \ {p})).card ≤ 1 := by
    have hnbr : ∀ x ∈ (S₁ ∩ S₃) ∪ ((S₂ ∩ S₄) \ {p}), ∃ y ∈ L, p ≠ y ∧ p + y ∈ L ∧
        y = if x < 0 then x - p else x := fun x hx ↦ by
      rcases mem_union.mp hx with h13 | h24
      · obtain ⟨hx1, hx3⟩ := mem_inter.mp h13; obtain ⟨y, hy1, _⟩ := mem_image.mp hx3
        have := (mem_filter.mp hx1).2; have := (mem_filter.mp hy1).2
        exact ⟨y, (mem_filter.mp hy1).1, by omega,
          (by omega : p + y = x) ▸ (mem_filter.mp hx1).1, by split_ifs; omega⟩
      · obtain ⟨h24', hne⟩ := mem_sdiff.mp h24; obtain ⟨hx2, hx4⟩ := mem_inter.mp h24'
        obtain ⟨y, hy2, _⟩ := mem_image.mp hx4; have := (mem_filter.mp hx2).2
        exact ⟨x, (mem_filter.mp hx2).1, Ne.symm (notMem_singleton.mp hne),
          (by omega : p + x = y) ▸ (mem_filter.mp hy2).1, by split_ifs <;> omega⟩
    refine card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
    obtain ⟨y₁, h1L, hne1, hs1, rfl⟩ := hnbr x₁ hx₁
    obtain ⟨y₂, h2L, hne2, hs2, heq'⟩ := hnbr x₂ hx₂
    have heq := not_two_neighbors_of_degree_one e hp_L h1L h2L hne1 hs1 hne2 hs2
    rw [heq'] at heq; split_ifs at heq <;> omega
  have h13_24_sub : (S₁ ∩ S₃) ∪ (S₂ ∩ S₄) ⊆ insert p ((S₁ ∩ S₃) ∪ ((S₂ ∩ S₄) \ {p})) := fun x hx ↦
    (mem_union.mp hx).elim (fun h ↦ mem_insert_of_mem (mem_union_left _ h)) fun h ↦
      if hxp : x = p then hxp ▸ mem_insert_self _ _
      else mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨h, notMem_singleton.mpr hxp⟩))
  have h13_24_le : ((S₁ ∩ S₃) ∪ (S₂ ∩ S₄)).card ≤ 2 :=
    (card_le_card h13_24_sub).trans ((card_insert_le _ _).trans (by omega))
  have hinter_eq : (S₁ ∪ S₂) ∩ (S₃ ∪ S₄) = (S₁ ∩ S₃) ∪ (S₂ ∩ S₄) := by
    ext x; simp only [mem_inter, mem_union]; refine ⟨fun ⟨h12, h34⟩ ↦ ?_, ?_⟩
    · rcases h12 with h1 | h2 <;> rcases h34 with h3 | h4
      exacts [Or.inl ⟨h1, h3⟩, by have := (hS₁_bd _ h1).2; have := (hS₄_bd _ h4).1; omega,
        by have := (hS₂_bd _ h2).1; have := (hS₃_bd _ h3).2; omega, Or.inr ⟨h2, h4⟩]
    · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> [exact ⟨Or.inl a, Or.inl b⟩; exact ⟨Or.inr a, Or.inr b⟩]
  have hU_card : S₁.card + S₂.card + S₃.card + S₄.card =
      (S₁ ∪ S₂ ∪ S₃ ∪ S₄).card + (S₃ ∩ S₄).card + ((S₁ ∩ S₃) ∪ (S₂ ∩ S₄)).card := by
    have := card_union_of_disjoint hS₁₂_disj; have := card_union_add_card_inter S₃ S₄
    have h12_34 := card_union_add_card_inter (S₁ ∪ S₂) (S₃ ∪ S₄)
    rw [hinter_eq] at h12_34; simp only [union_assoc] at h12_34 ⊢; omega
  have hIcc_card : (Icc (L.min' hL) (L.max' hL)).card = 4 * n - 3 := by
    have := int_card_Icc (L.min'_le _ (L.max'_mem hL)); have := intCast_labelRange hL; omega
  have hU_le := hIcc_card ▸ card_le_card hU_sub
  have h13_24_eq : ((S₁ ∩ S₃) ∪ (S₂ ∩ S₄)).card = 2 := by omega
  have hU_eq : Icc (L.min' hL) (L.max' hL) = S₁ ∪ S₂ ∪ S₃ ∪ S₄ :=
    (eq_of_subset_of_card_le hU_sub (by omega)).symm
  have hp_mem_24 : p ∈ S₂ ∩ S₄ := by
    by_contra h; rw [sdiff_singleton_eq_erase, erase_eq_of_notMem h] at h_sub_p_le; omega
  have h2p_S₂ : 2 * p ∈ S₂ := by
    obtain ⟨y, hy2, _⟩ := mem_image.mp (mem_inter.mp hp_mem_24).2
    exact (by omega : 2 * p = y) ▸ hy2
  have hq_eq : q = -p := by
    obtain ⟨z, hz34⟩ := card_pos.mp (by omega : 0 < (S₃ ∩ S₄).card)
    have := (hS₃_bd z (mem_inter.mp hz34).1).2; have := (hS₄_bd z (mem_inter.mp hz34).2).1
    obtain ⟨y, hy1, _⟩ := mem_image.mp (mem_inter.mp hz34).1
    have hle := S₁.le_max' (-p) ((by omega : -p = y) ▸ hy1); change -p ≤ q at hle; omega
  have hmp_S₁ : -p ∈ S₁ := hq_eq ▸ S₁.max'_mem hS₁; have hmp_L : -p ∈ L := hq_eq ▸ hq_L
  have hmp_S₃ : -p ∈ S₃ := by
    by_contra hmp_nmem
    have hpos : 0 < ((S₁ ∩ S₃) ∪ ((S₂ ∩ S₄) \ {p})).card := by
      have := card_le_card h13_24_sub
      have := card_insert_le p ((S₁ ∩ S₃) ∪ ((S₂ ∩ S₄) \ {p})); omega
    obtain ⟨z, hz'⟩ := card_pos.mp hpos
    have huniq : ∀ {w}, w ∈ L → -p ≠ w → -p + w ∈ L → w = 2 * p := fun hw hne hs ↦
      not_two_neighbors_of_degree_one e hmp_L hw (mem_filter.mp h2p_S₂).1 hne hs (by omega)
        (by rw [show -p + 2 * p = p by omega]; exact hp_L)
    rcases mem_union.mp hz' with h13 | h24
    · obtain ⟨hz1, hz3⟩ := mem_inter.mp h13; obtain ⟨y, hy1, _⟩ := mem_image.mp hz3
      have := (mem_filter.mp hz1).2; have := huniq (mem_filter.mp hz1).1
        (fun h ↦ hmp_nmem (h ▸ hz3)) (by rw [show -p + z = y by omega]; exact (mem_filter.mp hy1).1)
      omega
    · obtain ⟨h24', hne_p⟩ := mem_sdiff.mp h24; obtain ⟨hz2, hz4⟩ := mem_inter.mp h24'
      obtain ⟨w, hw2, _⟩ := mem_image.mp hz4; have := (mem_filter.mp hz2).2
      have := notMem_singleton.mp hne_p; have := huniq (mem_filter.mp hw2).1 (by omega)
        (by rw [show -p + w = z by omega]; exact (mem_filter.mp hz2).1); omega
  have hm2p_S₁ : -2 * p ∈ S₁ := by
    obtain ⟨y, hy1, _⟩ := mem_image.mp hmp_S₃; exact (by omega : -2 * p = y) ▸ hy1
  have hmin_mp := L.min'_le _ hmp_L; have hmax_p := L.le_max' _ hp_L
  have hIcc_pos : Icc p (2 * p) ⊆ S₂ := fun x hx ↦ by
    rw [mem_Icc] at hx; by_cases hxp : x = p; · exact hxp ▸ S₂.min'_mem hS₂
    by_cases hx2p : x = 2 * p; · exact hx2p ▸ h2p_S₂
    exact (by omega : x - p + p = x) ▸ add_mem_pos_of_mem_union
      (hU_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      (fun hL' ↦ by have := S₂.min'_le (x - p) (mem_filter.mpr ⟨hL', by omega⟩); omega)
      (fun z hz' ↦ by have := (hS₃_bd z hz').2; omega)
  have hIcc_neg : Icc (-2 * p) (-p) ⊆ S₁ := fun x hx ↦ by
    rw [mem_Icc] at hx; by_cases hxp : x = -p; · exact hxp ▸ hmp_S₁
    by_cases hx2p : x = -2 * p; · exact hx2p ▸ hm2p_S₁
    have hxp_U : x + p ∈ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := hU_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [mem_union] at hxp_U; rcases hxp_U with ((hx1 | hx2) | hx3) | hx4
    exacts [by have := (hS₁_bd _ hx1).2; omega, by have := (hS₂_bd _ hx2).1; omega,
      by obtain ⟨y, hy1, _⟩ := mem_image.mp hx3; exact (by omega : x = y) ▸ hy1,
      by have := (hS₄_bd _ hx4).1; omega]
  have hp_le_n : p ≤ (n : ℤ) - 1 := by
    have hc1 : ((Icc (-2 * p) (-p)).card : ℤ) ≤ S₁.card := Int.ofNat_le.mpr (card_le_card hIcc_neg)
    have hc2 : ((Icc p (2 * p)).card : ℤ) ≤ S₂.card := Int.ofNat_le.mpr (card_le_card hIcc_pos)
    rw [int_card_Icc (by omega)] at hc1 hc2; omega
  have hdisj : Disjoint L (Icc (2 * p + 1) (3 * p)) := disjoint_left.mpr fun x hxL hxIcc ↦ by
    rw [mem_Icc] at hxIcc
    have hxm_L : x - p ∈ L := (mem_filter.mp (hIcc_pos (mem_Icc.mpr ⟨by omega, by omega⟩))).1
    have := not_two_neighbors_of_degree_one e hp_L hxm_L (mem_filter.mp hm2p_S₁).1
      (by omega) (by rw [show p + (x - p) = x by omega]; exact hxL)
      (by omega) (by rw [show p + -2 * p = -p by omega]; exact hmp_L); omega
  exact ⟨hq_eq, hU_eq, hIcc_neg, hIcc_pos, hp_le_n, hdisj⟩

private lemma contradiction_of_pos_extra {n : ℕ} (hn : 3 ≤ n) {L : Finset ℤ}
    (e : addIsolated (matchingGraph n) 0 ≃g inducedSumGraph L)
    (hrange : (labelRange L : ℤ) = 4 * (n : ℤ) - 4) (hz : (0 : ℤ) ∉ L)
    (hS₁ : (L.filter (· < 0)).Nonempty) (hS₂ : (L.filter (0 < ·)).Nonempty)
    (hbal : (L.filter (0 < ·)).min' hS₂ ≤ -(L.filter (· < 0)).max' hS₁)
    (hex : ∃ x ∈ L, 2 * (L.filter (0 < ·)).min' hS₂ < x) : False := by
  obtain ⟨hq_eq, hU_eq, hIcc_neg, hIcc_pos, _, hdisj⟩ :=
    balanced_structure hn e hrange hz hS₁ hS₂ hbal
  set S₁ := L.filter (· < 0); set S₂ := L.filter (0 < ·); set p := S₂.min' hS₂
  have hL : L.Nonempty := hS₂.mono (filter_subset _ _)
  have hp_pos : 0 < p := (mem_filter.mp (S₂.min'_mem hS₂)).2
  have hS₃_le : ∀ z ∈ S₁.image (· + p), z ≤ 0 := fun z hz' ↦ by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz'
    have h1 : w ≤ S₁.max' hS₁ := S₁.le_max' w hw; have h2 : p ≤ -S₁.max' hS₁ := hbal; omega
  obtain ⟨x, hxL, hx_gt⟩ := hex
  have hx_nmem := disjoint_left.mp hdisj hxL; rw [mem_Icc] at hx_nmem
  have hmax_ge : 3 * p + 1 ≤ L.max' hL := le_trans (by omega) (L.le_max' x hxL)
  have mem_neg : ∀ z, -2 * p ≤ z → z ≤ -p → z ∈ L := fun z h1 h2 ↦
    (mem_filter.mp (hIcc_neg (mem_Icc.mpr ⟨h1, h2⟩))).1
  have mem_pos : ∀ z, p ≤ z → z ≤ 2 * p → z ∈ L := fun z h1 h2 ↦
    (mem_filter.mp (hIcc_pos (mem_Icc.mpr ⟨h1, h2⟩))).1
  have hmin_le : L.min' hL ≤ -p := L.min'_le (-p) (mem_neg (-p) (by omega) le_rfl)
  have add_mem : ∀ z, 2 * p + 1 ≤ z → z ≤ 3 * p → z + p ∈ L := fun z h1 h2 ↦
    (mem_filter.mp (add_mem_pos_of_mem_union (hU_eq ▸ mem_Icc.mpr ⟨by omega, by omega⟩)
      (by omega) (fun h ↦ disjoint_left.mp hdisj h (mem_Icc.mpr ⟨h1, h2⟩)) hS₃_le)).1
  rcases eq_or_lt_of_le (by omega : 1 ≤ p) with hp1 | hp_gt
  · have h4_L : (4 : ℤ) ∈ L := (by omega : 3 + p = 4) ▸ add_mem 3 (by omega) (by omega)
    have := not_two_neighbors_of_degree_one e (mem_neg (-2) (by omega) (by omega))
      (mem_pos 1 (by omega) (by omega)) h4_L (by omega)
      ((by omega : (-2 : ℤ) + 1 = -1) ▸ mem_neg (-1) (by omega) (by omega))
      (by omega) ((by omega : (-2 : ℤ) + 4 = 2) ▸ mem_pos 2 (by omega) (by omega)); omega
  · have h4pm1_L : 4 * p - 1 ∈ L :=
      (by omega : 3 * p - 1 + p = 4 * p - 1) ▸ add_mem (3 * p - 1) (by omega) (by omega)
    have := not_two_neighbors_of_degree_one e (mem_pos (2 * p) (by omega) le_rfl)
      (mem_neg (-p) (by omega) le_rfl) (mem_pos (2 * p - 1) (by omega) (by omega)) (by omega)
      (by rw [show 2 * p + -p = p by omega]; exact mem_pos p le_rfl (by omega)) (by omega)
      ((by omega : 2 * p + (2 * p - 1) = 4 * p - 1) ▸ h4pm1_L); omega

private lemma contradiction_of_balanced {n : ℕ} (hn : 3 ≤ n) {L : Finset ℤ}
    (e : addIsolated (matchingGraph n) 0 ≃g inducedSumGraph L)
    (hrange : (labelRange L : ℤ) = 4 * (n : ℤ) - 4) (hz : (0 : ℤ) ∉ L)
    (hS₁ : (L.filter (· < 0)).Nonempty) (hS₂ : (L.filter (0 < ·)).Nonempty)
    (hbal : (L.filter (0 < ·)).min' hS₂ ≤ -(L.filter (· < 0)).max' hS₁) : False := by
  obtain ⟨hq_eq, _, hIcc_neg, hIcc_pos, hp_le, _⟩ :=
    balanced_structure hn e hrange hz hS₁ hS₂ hbal
  set S₁ := L.filter (· < 0); set S₂ := L.filter (0 < ·); set p := S₂.min' hS₂
  have hp_pos : 0 < p := (mem_filter.mp (S₂.min'_mem hS₂)).2
  have hcardL := card_eq_add_isolated e; rw [card_matchingGraph_verts, add_zero] at hcardL
  let K := Icc (-2 * p) (-p) ∪ Icc p (2 * p)
  have hK_sub : K ⊆ L :=
    union_subset (hIcc_neg.trans (filter_subset _ _)) (hIcc_pos.trans (filter_subset _ _))
  have hK_card : (K.card : ℤ) = 2 * p + 2 := by
    rw [card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega),
      Nat.cast_add, int_card_Icc (by omega), int_card_Icc (by omega)]; omega
  rcases eq_or_lt_of_le hp_le with hp_eq | hp_lt
  · have hL_eq_K : L = K := (eq_of_subset_of_card_le hK_sub (by omega)).symm
    have hn_L : (n : ℤ) ∈ L := hL_eq_K ▸ mem_union_right _ (mem_Icc.mpr ⟨by omega, by omega⟩)
    obtain ⟨⟨y, hyL⟩, hyN⟩ := card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree,
      matchingGraph_zero_isol_degree e ⟨(n : ℤ), hn_L⟩]; decide :
      0 < ((inducedSumGraph L).neighborFinset ⟨(n : ℤ), hn_L⟩).card)
    rw [SimpleGraph.mem_neighborFinset, inducedSumGraph_adj] at hyN
    have hyK : y ∈ K := hL_eq_K ▸ hyL; have hsumK : (n : ℤ) + y ∈ K := hL_eq_K ▸ hyN.2
    rcases mem_union.mp hyK with hy1 | hy2 <;>
      rcases mem_union.mp hsumK with hs1 | hs2 <;> rw [mem_Icc] at * <;> omega
  · obtain ⟨x, hxL, hx_nmem⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hK_sub, fun heq ↦ by have := congrArg (fun s : Finset ℤ ↦ (s.card : ℤ)) heq; omega⟩)
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hx_lt : x < -2 * p := by
        have hx_le : x ≤ -p := hq_eq ▸ S₁.le_max' x (mem_filter.mpr ⟨hxL, hx_neg⟩)
        by_contra hge; exact hx_nmem (mem_union_left _ (mem_Icc.mpr ⟨by omega, hx_le⟩))
      obtain ⟨hz', hS₁', hS₂', hp', hq'⟩ := neg_image_stats hz hS₁ hS₂
      exact contradiction_of_pos_extra hn (e.trans (negIso L))
        (by rw [labelRange_neg]; exact hrange) hz' hS₁' hS₂'
        (by rw [hp', hq']; change -(S₁.max' hS₁) ≤ -(-p); rw [hq_eq])
        ⟨-x, mem_image_of_mem _ hxL,
          by rw [hp']; change 2 * (-(S₁.max' hS₁)) < -x; rw [hq_eq]; omega⟩
    · exact hz hxL
    · have hx_gt : 2 * p < x := by
        have hx_ge : p ≤ x := S₂.min'_le x (mem_filter.mpr ⟨hxL, hx_pos⟩)
        by_contra hle; exact hx_nmem (mem_union_right _ (mem_Icc.mpr ⟨hx_ge, by omega⟩))
      exact contradiction_of_pos_extra hn e hrange hz hS₁ hS₂ hbal ⟨x, hxL, hx_gt⟩

private lemma ispum_matchingGraph_one :
    integralSumNumber (matchingGraph 1) = 0 ∧ ispum (matchingGraph 1) = 1 := by
  let L : Finset ℤ := {0, 1}
  let lbl : (Σ _ : Fin 1, Fin 2) → ℤ := fun ⟨_, a⟩ ↦ if a = 0 then 0 else 1
  have hiso : addIsolated (matchingGraph 1) 0 ≃g inducedSumGraph L :=
    inducedSumGraphZeroIsoOfBij lbl (fun ⟨i, a⟩ ↦ by fin_cases i; fin_cases a <;> decide)
      (fun ⟨i, a⟩ ⟨j, b⟩ hEq ↦ by
        fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;> simp_all [lbl])
      (fun y hy ↦ (mem_insert.mp hy).elim (fun h ↦ ⟨⟨0, 0⟩, h.symm⟩)
        (fun h ↦ ⟨⟨0, 1⟩, (mem_singleton.mp h).symm⟩))
      (fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
        rw [matchingGraph_adj]; fin_cases i; fin_cases j
        fin_cases a <;> fin_cases b <;> simp [lbl, L])
  have hζ : integralSumNumber (matchingGraph 1) = 0 :=
    Nat.le_zero.mp (integralSumNumber_le_of_isIntegralSumLabelingWith ⟨hiso⟩)
  have hrng := labelRange_le_of_subset_Icc (L := L) ⟨0, by decide⟩ (a := 0) (b := 1)
    fun x hx ↦ by simp only [L, mem_insert, mem_singleton] at hx; omega
  have hle : ispum (matchingGraph 1) ≤ labelRange L := ispum_le_of_labeling (hζ ▸ ⟨hiso⟩)
  refine ⟨hζ, le_antisymm (by omega) ?_⟩
  obtain ⟨L', hL', _⟩ := exists_ispum_labeling (matchingGraph 1); obtain ⟨e'⟩ := hζ ▸ hL'
  have hcard : L'.card = 2 := by rw [card_eq_add_isolated e', card_matchingGraph_verts]
  have := card_le_labelRange_add_one L' (card_pos.mp (by omega)); omega

private lemma ispum_matchingGraph_two :
    integralSumNumber (matchingGraph 2) = 0 ∧ ispum (matchingGraph 2) = 4 := by
  let L : Finset ℤ := {-2, -1, 1, 2}
  let lbl : (Σ _ : Fin 2, Fin 2) → ℤ :=
    fun ⟨i, a⟩ ↦ if i = 0 then (if a = 0 then -2 else 1) else (if a = 0 then -1 else 2)
  have hiso : addIsolated (matchingGraph 2) 0 ≃g inducedSumGraph L :=
    inducedSumGraphZeroIsoOfBij lbl (fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> decide)
      (fun ⟨i, a⟩ ⟨j, b⟩ hEq ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all [lbl])
      (fun y hy ↦ by
        simp only [L, mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl
        exacts [⟨⟨0, 0⟩, rfl⟩, ⟨⟨1, 0⟩, rfl⟩, ⟨⟨0, 1⟩, rfl⟩, ⟨⟨1, 1⟩, rfl⟩])
      (fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
        rw [matchingGraph_adj]
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [lbl, L])
  have hζ : integralSumNumber (matchingGraph 2) = 0 :=
    Nat.le_zero.mp (integralSumNumber_le_of_isIntegralSumLabelingWith ⟨hiso⟩)
  have hrng := labelRange_le_of_subset_Icc (L := L) ⟨-2, by decide⟩ (a := -2) (b := 2)
    fun x hx ↦ by simp only [L, mem_insert, mem_singleton] at hx; omega
  have hle : ispum (matchingGraph 2) ≤ labelRange L := ispum_le_of_labeling (hζ ▸ ⟨hiso⟩)
  refine ⟨hζ, le_antisymm (by omega) ?_⟩
  have hbd := ispum_ge_degree_bound (matchingGraph 2) (matchingGraph_not_isIsolated 2)
  rw [card_matchingGraph_verts, matchingGraph_maxDegree (by omega)] at hbd; omega

private lemma ispum_matchingGraph_upper_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ L : Finset ℤ, IsIntegralSumLabelingWith (matchingGraph n) 0 L ∧ labelRange L = 4 * n - 3 := by
  let L : Finset ℤ :=
    insert (-1) ((range (2 * n - 2)).image (fun k : ℕ ↦ 2 * (k : ℤ) + 1)) ∪ {4 * (n : ℤ) - 4}
  let lbl : (Σ _ : Fin n, Fin 2) → ℤ := fun ⟨i, a⟩ ↦
    if i.1 = 0 then (if a = 0 then -1 else 4 * (n : ℤ) - 4)
    else (if a = 0 then 2 * (i.1 : ℤ) - 1 else 4 * (n : ℤ) - 3 - 2 * (i.1 : ℤ))
  have hL_prop : ∀ z ∈ L,
      z = 4 * (n : ℤ) - 4 ∨ z = -1 ∨ (1 ≤ z ∧ z ≤ 4 * (n : ℤ) - 5 ∧ z % 2 = 1) := fun z hz ↦ by
    rcases mem_union.mp hz with h1 | h2
    · rcases mem_insert.mp h1 with rfl | hImg
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hImg; rw [mem_range] at hk
        exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · exact Or.inl (mem_singleton.mp h2)
  have hmem : ∀ x, lbl x ∈ L := fun ⟨i, a⟩ ↦ by
    by_cases hi : i.1 = 0; · fin_cases a <;> simp [lbl, hi, L]
    fin_cases a <;> refine mem_union_left _ (mem_insert_of_mem (mem_image.mpr ?_))
    · exact ⟨i.1 - 1, mem_range.mpr (by omega), by dsimp [lbl]; split_ifs; omega⟩
    · exact ⟨2 * n - 2 - i.1, mem_range.mpr (by omega), by dsimp [lbl]; split_ifs; omega⟩
  have hinj : Function.Injective lbl := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hEq; fin_cases a <;> fin_cases b <;> dsimp [lbl] at hEq <;>
      split_ifs at hEq; any_goals omega
    all_goals (have hij : i = j := Fin.ext (by omega); subst hij; rfl)
  have hsurj : ∀ y ∈ L, ∃ x, lbl x = y := fun y hy ↦ by
    rcases mem_union.mp hy with h1 | h2
    · rcases mem_insert.mp h1 with hy1 | hImg
      · exact ⟨⟨⟨0, by omega⟩, 0⟩, by simp [lbl, hy1]⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hImg; rw [mem_range] at hk
        by_cases hk_lt : k < n - 1
        · exact ⟨⟨⟨k + 1, by omega⟩, 0⟩, by dsimp [lbl]; omega⟩
        · exact ⟨⟨⟨2 * n - 2 - k, by omega⟩, 1⟩, by dsimp [lbl]; split_ifs <;> omega⟩
    · exact ⟨⟨⟨0, by omega⟩, 1⟩, by rw [mem_singleton.mp h2]; simp [lbl]⟩
  have h01 : ∀ i j : Fin n,
      (lbl ⟨i, 0⟩ ≠ lbl ⟨j, 1⟩ ∧ lbl ⟨i, 0⟩ + lbl ⟨j, 1⟩ ∈ L) ↔ i = j := fun i j ↦ by
    dsimp [lbl]; by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp only [hi, hj, ↓reduceIte]
    · exact ⟨fun _ ↦ Fin.ext (by omega), fun _ ↦ ⟨by omega, mem_union_left _
        (mem_insert_of_mem (mem_image.mpr ⟨2 * n - 3, mem_range.mpr (by omega), by omega⟩))⟩⟩
    rotate_right
    · refine ⟨fun ⟨_, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, mem_union_right _
        (mem_singleton.mpr (by have := congrArg Fin.val h; omega))⟩⟩
      rcases hL_prop _ hs with h | h | ⟨_, _, _⟩ <;> [exact Fin.ext (by omega); omega; omega]
    all_goals exact ⟨fun ⟨_, hs⟩ ↦ by rcases hL_prop _ hs with h | h | ⟨_, _, _⟩ <;> omega,
      fun h ↦ absurd (congrArg Fin.val h) (by omega)⟩
  have hdiag : ∀ a : Fin 2, ∀ i j : Fin n,
      ¬ (lbl ⟨i, a⟩ ≠ lbl ⟨j, a⟩ ∧ lbl ⟨i, a⟩ + lbl ⟨j, a⟩ ∈ L) := fun a i j ⟨hne, hs⟩ ↦ by
    fin_cases a <;> dsimp [lbl] at hne hs <;> split_ifs at hne hs <;>
      first | exact absurd rfl hne | (rcases hL_prop _ hs with h | h | ⟨_, _, _⟩ <;> omega)
  have hadj : ∀ x y, (lbl x ≠ lbl y ∧ lbl x + lbl y ∈ L) ↔ (matchingGraph n).Adj x y := by
    rintro ⟨i, a⟩ ⟨j, b⟩; rw [matchingGraph_adj]; fin_cases a <;> fin_cases b
    · exact ⟨fun h ↦ absurd h (hdiag 0 i j), fun ⟨_, h⟩ ↦ absurd rfl h⟩
    · simpa using h01 i j
    · simpa [ne_comm, add_comm] using (h01 j i).trans eq_comm
    · exact ⟨fun h ↦ absurd h (hdiag 1 i j), fun ⟨_, h⟩ ↦ absurd rfl h⟩
  have hrng := labelRange_eq_of_bounds (L := L) ⟨_, mem_union_right _ (mem_singleton_self _)⟩
    (a := -1) (b := 4 * (n : ℤ) - 4) (mem_union_left _ (mem_insert_self _ _))
    (fun z hz ↦ by rcases hL_prop z hz with rfl | rfl | ⟨_, _, _⟩ <;> omega)
    (mem_union_right _ (mem_singleton_self _))
    (fun z hz ↦ by rcases hL_prop z hz with rfl | rfl | ⟨_, _, _⟩ <;> omega)
  exact ⟨L, ⟨inducedSumGraphZeroIsoOfBij lbl hmem hinj hsurj hadj⟩, by omega⟩

/-- For all `n ≥ 1`, `integralSumNumber (matchingGraph n) = 0` and
`ispum (matchingGraph n) = if n = 2 then 4 else 4 * n - 3`. -/
theorem ispum_matchingGraph {n : ℕ} (hn : 1 ≤ n) :
    integralSumNumber (matchingGraph n) = 0 ∧
      ispum (matchingGraph n) = if n = 2 then 4 else 4 * n - 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn2; · simpa using ispum_matchingGraph_one
  rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3; · simpa using ispum_matchingGraph_two
  simp only [eq_false (by omega : n ≠ 2), ↓reduceIte]
  obtain ⟨L₀, hL₀, hr₀⟩ := ispum_matchingGraph_upper_ge_three hn3
  have hζ : integralSumNumber (matchingGraph n) = 0 :=
    Nat.le_zero.mp (integralSumNumber_le_of_isIntegralSumLabelingWith hL₀)
  refine ⟨hζ, le_antisymm (hr₀ ▸ ispum_le_of_labeling (hζ ▸ hL₀)) ?_⟩
  by_contra hlt
  have : Nonempty (Σ _ : Fin n, Fin 2) := ⟨⟨⟨0, hn⟩, 0⟩⟩
  have hbd := ispum_ge_degree_bound (matchingGraph n) (matchingGraph_not_isIsolated n)
  rw [card_matchingGraph_verts, matchingGraph_maxDegree hn] at hbd
  obtain ⟨L, hL, hrng⟩ := exists_ispum_labeling (matchingGraph n); obtain ⟨e⟩ := hζ ▸ hL
  have hrng_eq : (labelRange L : ℤ) = 4 * (n : ℤ) - 4 := by omega
  obtain ⟨hz, hS₁, hS₂⟩ := mem_neg_and_pos_of_matching_zero hn3 e
  by_cases hbal : (L.filter (0 < ·)).min' hS₂ ≤ -(L.filter (· < 0)).max' hS₁
  · exact contradiction_of_balanced hn3 e hrng_eq hz hS₁ hS₂ hbal
  · obtain ⟨hz', hS₁', hS₂', hp', hq'⟩ := neg_image_stats hz hS₁ hS₂
    exact contradiction_of_balanced hn3 (e.trans (negIso L))
      (by rw [labelRange_neg]; exact hrng_eq) hz' hS₁' hS₂' (by rw [hp', hq']; omega)

end Papers.arxiv_2107_09025

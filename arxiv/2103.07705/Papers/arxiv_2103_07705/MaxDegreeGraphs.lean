module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Martínez-Pérez, José M. Rodríguez,
   "Upper and lower bounds for topological indices on unicyclic graphs", arXiv:2103.07705,
   https://arxiv.org/abs/2103.07705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07705.MaxDegreeSeq

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.BranchComponents
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Extremal Unicyclic Graph Classes `\mathcal{H}_n^\Delta` and `\mathcal{K}_n^\Delta`

Formalization (under standard Lean axioms) of the extremal graph constructions and
characterizations in Section 4 of Martínez-Pérez and Rodríguez, *Upper and lower bounds for
topological indices on unicyclic graphs* (`arXiv:2103.07705v1`, lines 778–790):

1. **Geometric family `\mathcal{H}_n^\Delta`**: `cycleWithAttachedPaths`, unicyclicity, degree and
   sorted degree sequence formulas, `InClassH`, and the characterization
   `inClassH_iff_isUnicyclic_and_sortedDegSeq_eq`.
2. **Extremal class `\mathcal{K}_n^\Delta` and canonical witness `graphK`**: `InClassK`,
   `graphK` (`K_n^\Delta`), unicyclicity, sorted degree sequence `zSeq n Δ`, membership
   `graphK_inClassK`, and nonemptiness `exists_inClassK`.

## Main declarations

* `Papers.arxiv_2103_07705.CycleAttachedPathVertex`,
  `Papers.arxiv_2103_07705.cycleWithAttachedPaths`,
  `Papers.arxiv_2103_07705.cycleWithAttachedPaths_isUnicyclic`,
  `Papers.arxiv_2103_07705.sortedDegSeq_cycleWithAttachedPaths`,
  `Papers.arxiv_2103_07705.InClassH`,
  `Papers.arxiv_2103_07705.inClassH_iff_isUnicyclic_and_sortedDegSeq_eq`
* `Papers.arxiv_2103_07705.InClassK`, `Papers.arxiv_2103_07705.graphKCycleLen`,
  `Papers.arxiv_2103_07705.graphKPendantCount`, `Papers.arxiv_2103_07705.GraphKVertex`,
  `Papers.arxiv_2103_07705.graphK`, `Papers.arxiv_2103_07705.graphK_isUnicyclic`,
  `Papers.arxiv_2103_07705.sortedDegSeq_graphK`,
  `Papers.arxiv_2103_07705.graphK_inClassK`, `Papers.arxiv_2103_07705.exists_inClassK`,
  `Papers.arxiv_2103_07705.inClassK_iff_iso_graphK_of_case1`

## Source correspondence

Corresponds to `\mathcal{H}_n^\Delta` and `\mathcal{K}_n^\Delta` (including `K_n^\Delta` and the
Case-1 uniqueness remark `\mathcal{K}_n^\Delta = \{K_n^\Delta\}`) in Section 4 of
Martínez-Pérez and Rodríguez (`arXiv:2103.07705`, lines 778–790).

## Formalization Notes

In the definition of `\mathcal{H}_n^\Delta` in Section 4 (`arXiv:2103.07705`, line 779), the
attached path lengths are written `m_1, ..., m_{\Delta - 2} \ge 0`; if any `m_i = 0`, the cycle
length `k` could exceed `n - \Delta + 2` and the central vertex would have degree strictly less
than `\Delta`. Requiring `m_i \ge 1` (number of new vertices per attached path) restores
`d = \Delta`, `k \le n - \Delta + 2`, and equivalence with unicyclic graphs of degree sequence `y`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2103_07705

/-! ### 1. Private Helpers -/

private lemma card_filter_ge_mg (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val).card = n - k := by
  refine Eq.trans ?_ (Fintype.card_fin (n - k))
  refine Finset.card_bij (fun i hi ↦ ⟨i.val - k, by have := (Finset.mem_filter.mp hi).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j _ ↦ ?_)
  · have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
    have hv := congrArg Fin.val h; exact Fin.ext (by dsimp only at hv; omega)
  · have hj := j.isLt
    exact ⟨⟨k + j.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩

private lemma sum_fin_congr_mg {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a = b) (f : Fin a → M) :
    ∑ i : Fin a, f i = ∑ j : Fin b, f (Fin.cast h.symm j) := by
  subst h; rfl

private lemma decSort_eq_of_card_le_mg {V : Type*} [Fintype V] {n : ℕ} (hV : Fintype.card V = n)
    (a : V → ℝ) (y : Fin n → ℝ) (hy : Antitone y)
    (hcount : ∀ c : ℝ, (Finset.univ.filter fun v : V ↦ c ≤ a v).card =
      (Finset.univ.filter fun i : Fin n ↦ c ≤ y i).card) :
    TauCeti.decSort (fun i : Fin (Fintype.card V) ↦ a ((Fintype.equivFin V).symm i)) =
      y ∘ Fin.cast hV := by
  let x : Fin (Fintype.card V) → ℝ :=
    TauCeti.decSort (fun i : Fin (Fintype.card V) ↦ a ((Fintype.equivFin V).symm i))
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort
    (fun i : Fin (Fintype.card V) ↦ a ((Fintype.equivFin V).symm i))
  have hcard_x : ∀ c : ℝ, (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ c ≤ x i).card =
      (Finset.univ.filter fun i : Fin n ↦ c ≤ y i).card := fun c ↦ by
    rw [← hcount c]
    refine Finset.card_bij (fun i _ ↦ (Fintype.equivFin V).symm (σ i)) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ σ.injective ((Fintype.equivFin V).symm.injective h)) (fun v hv ↦ ?_)
    · have hi' := (Finset.mem_filter.mp hi).2
      change c ≤ TauCeti.decSort _ i at hi'; rw [hσ] at hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
    · refine ⟨σ.symm (Fintype.equivFin V v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change c ≤ TauCeti.decSort _ (σ.symm (Fintype.equivFin V v))
        rw [hσ, Function.comp_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        exact (Finset.mem_filter.mp hv).2
      · simp
  have hiff : ∀ (j : Fin (Fintype.card V)) (c : ℝ), c ≤ x j ↔ c ≤ y (Fin.cast hV j) :=
    fun j c ↦ by
      rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone (TauCeti.decSort_antitone _),
        ← Tuple.lt_card_ge_iff_apply_ge_of_antitone hy, hcard_x c]; rfl
  ext j; change x j = y (Fin.cast hV j)
  exact le_antisymm ((hiff j (x j)).mp le_rfl) ((hiff j (y (Fin.cast hV j))).mpr le_rfl)

/-! ### 2. Geometric Family `\mathcal{H}_n^\Delta` -/

/-- Vertex type for `cycleWithAttachedPaths k m`: `k` cycle vertices together with `d`
disjoint attached paths of lengths `m 0, ..., m (d - 1)`. -/
abbrev CycleAttachedPathVertex (k d : ℕ) (m : Fin d → ℕ) : Type :=
  Fin k ⊕ Σ j : Fin d, Fin (m j)

/-- The graph obtained from `SimpleGraph.cycleGraph k` by attaching `d` disjoint paths of
positive vertex counts `m 0, ..., m (d - 1)` to vertex `0` of the cycle. -/
def cycleWithAttachedPaths (k : ℕ) {d : ℕ} (m : Fin d → ℕ) :
    SimpleGraph (CycleAttachedPathVertex k d m) where
  Adj
    | Sum.inl u, Sum.inl v => (SimpleGraph.cycleGraph k).Adj u v
    | Sum.inl u, Sum.inr ⟨_, t⟩ => u.val = 0 ∧ t.val = 0
    | Sum.inr ⟨_, t⟩, Sum.inl u => u.val = 0 ∧ t.val = 0
    | Sum.inr ⟨j₁, t₁⟩, Sum.inr ⟨j₂, t₂⟩ =>
        j₁ = j₂ ∧ (t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val)
  symm := ⟨by
    rintro (u | _) (v | _) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨j, t⟩) h
    · exact (SimpleGraph.cycleGraph k).loopless.irrefl u h
    · omega⟩

/-- Definitional unfolding of adjacency in `cycleWithAttachedPaths`. -/
theorem cycleWithAttachedPaths_def (k : ℕ) {d : ℕ} (m : Fin d → ℕ) :
    (cycleWithAttachedPaths k m).Adj = fun x y ↦ match x, y with
      | Sum.inl u, Sum.inl v => (SimpleGraph.cycleGraph k).Adj u v
      | Sum.inl u, Sum.inr ⟨_, t⟩ => u.val = 0 ∧ t.val = 0
      | Sum.inr ⟨_, t⟩, Sum.inl u => u.val = 0 ∧ t.val = 0
      | Sum.inr ⟨j₁, t₁⟩, Sum.inr ⟨j₂, t₂⟩ =>
          j₁ = j₂ ∧ (t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val) := rfl

@[simp, grind =]
theorem cycleWithAttachedPaths_adj_inl_inl (k : ℕ) {d : ℕ} (m : Fin d → ℕ) (u v : Fin k) :
    (cycleWithAttachedPaths k m).Adj (Sum.inl u) (Sum.inl v) ↔
      (SimpleGraph.cycleGraph k).Adj u v := Iff.rfl

@[simp, grind =]
theorem cycleWithAttachedPaths_adj_inl_inr (k : ℕ) {d : ℕ} (m : Fin d → ℕ)
    (u : Fin k) (p : Σ j : Fin d, Fin (m j)) :
    (cycleWithAttachedPaths k m).Adj (Sum.inl u) (Sum.inr p) ↔ u.val = 0 ∧ p.2.val = 0 := Iff.rfl

@[simp, grind =]
theorem cycleWithAttachedPaths_adj_inr_inl (k : ℕ) {d : ℕ} (m : Fin d → ℕ)
    (p : Σ j : Fin d, Fin (m j)) (u : Fin k) :
    (cycleWithAttachedPaths k m).Adj (Sum.inr p) (Sum.inl u) ↔ u.val = 0 ∧ p.2.val = 0 := Iff.rfl

@[simp, grind =]
theorem cycleWithAttachedPaths_adj_inr_inr (k : ℕ) {d : ℕ} (m : Fin d → ℕ)
    (p q : Σ j : Fin d, Fin (m j)) :
    (cycleWithAttachedPaths k m).Adj (Sum.inr p) (Sum.inr q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := Iff.rfl

/-- Decidable adjacency on `cycleWithAttachedPaths k m`. -/
instance instDecidableRelCycleWithAttachedPaths (k : ℕ) {d : ℕ} (m : Fin d → ℕ) :
    DecidableRel (cycleWithAttachedPaths k m).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph k).Adj u v))
  | Sum.inl u, Sum.inr ⟨_, t⟩ => inferInstanceAs (Decidable (u.val = 0 ∧ t.val = 0))
  | Sum.inr ⟨_, t⟩, Sum.inl u => inferInstanceAs (Decidable (u.val = 0 ∧ t.val = 0))
  | Sum.inr ⟨j₁, t₁⟩, Sum.inr ⟨j₂, t₂⟩ =>
      inferInstanceAs (Decidable (j₁ = j₂ ∧ (t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val)))

/-- Cardinality of `CycleAttachedPathVertex k d m`. -/
theorem card_cycleAttachedPathVertex (k : ℕ) {d : ℕ} (m : Fin d → ℕ) :
    Fintype.card (CycleAttachedPathVertex k d m) = k + ∑ j : Fin d, m j := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; simp

/-- Degree of `Sum.inl u` in `cycleWithAttachedPaths k m` for `3 ≤ k` and `∀ j, 1 ≤ m j`. -/
theorem degree_cycleWithAttachedPaths_inl {k d : ℕ} (hk : 3 ≤ k) {m : Fin d → ℕ}
    (hm : ∀ j, 1 ≤ m j) (u : Fin k) :
    (cycleWithAttachedPaths k m).degree (Sum.inl u) = if u.val = 0 then 2 + d else 2 := by
  classical
  let s1 : Finset (CycleAttachedPathVertex k d m) :=
    ((SimpleGraph.cycleGraph k).neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩
  let s2 : Finset (CycleAttachedPathVertex k d m) :=
    if u.val = 0 then (Finset.univ : Finset (Fin d)).map
      ⟨fun j ↦ Sum.inr ⟨j, ⟨0, hm j⟩⟩, fun j₁ j₂ h ↦ by cases h; rfl⟩ else ∅
  have hN : (cycleWithAttachedPaths k m).neighborFinset (Sum.inl u) = s1 ∪ s2 := by
    ext (v | ⟨j, t⟩)
    · by_cases hu : u.val = 0 <;> simp [s1, s2, SimpleGraph.mem_neighborFinset, hu]
    · simp only [s1, s2, SimpleGraph.mem_neighborFinset, cycleWithAttachedPaths_adj_inl_inr,
        Finset.mem_union, Finset.mem_map, reduceCtorEq, and_false, exists_false, false_or]
      by_cases hu : u.val = 0
      · simp only [hu, ↓reduceIte, true_and, Finset.mem_map, Finset.mem_univ, true_and]
        refine ⟨fun ht ↦ ⟨j, congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext ht.symm)))⟩,
          fun ⟨_, h⟩ ↦ by cases h; rfl⟩
      · simp [hu]
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂; obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx₁
    dsimp only [s2] at hx₂; split_ifs at hx₂
    · obtain ⟨j, _, h⟩ := Finset.mem_map.mp hx₂; cases h
    · exact Finset.notMem_empty _ hx₂
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_union_of_disjoint hdisj]
  have hc1 : s1.card = 2 := by
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  rw [hc1]; dsimp only [s2]; split_ifs <;> simp

/-- Degree of `Sum.inr ⟨j, t⟩` in `cycleWithAttachedPaths k m` for `3 ≤ k` and `∀ j, 1 ≤ m j`. -/
theorem degree_cycleWithAttachedPaths_inr {k d : ℕ} (hk : 3 ≤ k) {m : Fin d → ℕ}
    (hm : ∀ j, 1 ≤ m j) (p : Σ j : Fin d, Fin (m j)) :
    (cycleWithAttachedPaths k m).degree (Sum.inr p) =
      if p.2.val + 1 = m p.1 then 1 else 2 := by
  classical
  rcases p with ⟨j, t⟩; dsimp only; have hk0 : 0 < k := by omega
  have hmj := hm j; have ht := t.isLt
  let sPrev : Finset (CycleAttachedPathVertex k d m) :=
    if ht0 : t.val = 0 then {Sum.inl ⟨0, hk0⟩} else {Sum.inr ⟨j, ⟨t.val - 1, by omega⟩⟩}
  let sNext : Finset (CycleAttachedPathVertex k d m) :=
    if hlast : t.val + 1 = m j then ∅ else {Sum.inr ⟨j, ⟨t.val + 1, by omega⟩⟩}
  have hN : (cycleWithAttachedPaths k m).neighborFinset (Sum.inr ⟨j, t⟩) = sPrev ∪ sNext := by
    ext (u | ⟨j', t'⟩)
    · dsimp only [sPrev, sNext]
      rw [SimpleGraph.mem_neighborFinset, cycleWithAttachedPaths_adj_inr_inl]
      split_ifs with ht0 hlast <;> simp [ht0, Fin.ext_iff]
    · have ht' := t'.isLt; dsimp only [sPrev, sNext]
      rw [SimpleGraph.mem_neighborFinset, cycleWithAttachedPaths_adj_inr_inr, Finset.mem_union]
      split_ifs with ht0 hlast <;>
        simp only [Finset.mem_singleton, Finset.notMem_empty, reduceCtorEq, false_or, or_false,
          Sum.inr.injEq]
      · refine ⟨fun ⟨hj, h⟩ ↦ ?_, False.elim⟩
        subst hj; have := t'.isLt; rcases h with h | h <;> omega
      · refine ⟨fun ⟨hj, h⟩ ↦ ?_, fun h ↦ by cases h; exact ⟨rfl, Or.inl rfl⟩⟩
        subst hj; rcases h with h | h
        · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
        · omega
      · refine ⟨fun ⟨hj, h⟩ ↦ ?_, fun h ↦ by cases h; exact ⟨rfl, Or.inr (by dsimp only; omega)⟩⟩
        subst hj; have := t'.isLt; rcases h with h | h
        · omega
        · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · refine ⟨fun ⟨hj, h⟩ ↦ ?_, fun h ↦ ?_⟩
        · subst hj; rcases h with h | h
          · right; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
        · rcases h with h | h <;> cases h
          · exact ⟨rfl, Or.inr (by dsimp only; omega)⟩
          · exact ⟨rfl, Or.inl rfl⟩
  have hdisj : Disjoint sPrev sNext := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; dsimp only [sPrev] at hx1; dsimp only [sNext] at hx2
    split_ifs at hx1 hx2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hx1 hx2
    · rw [hx1] at hx2; cases hx2
    · rw [hx1] at hx2; simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, Fin.ext_iff] at hx2
      omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_union_of_disjoint hdisj]
  have hp : sPrev.card = 1 := by dsimp only [sPrev]; split_ifs <;> simp
  have hn : sNext.card = if t.val + 1 = m j then 0 else 1 := by
    dsimp only [sNext]; split_ifs <;> simp
  rw [hp, hn]; split_ifs <;> simp

/-- `cycleWithAttachedPaths k m` is unicyclic for `3 ≤ k` and `∀ j, 1 ≤ m j`. -/
theorem cycleWithAttachedPaths_isUnicyclic {k d : ℕ} (hk : 3 ≤ k) {m : Fin d → ℕ}
    (hm : ∀ j, 1 ≤ m j) : (cycleWithAttachedPaths k m).IsUnicyclic := by
  have hk0 : 0 < k := by omega
  let v0 : CycleAttachedPathVertex k d m := Sum.inl ⟨0, hk0⟩
  have hreach_inl : ∀ u : Fin k, (cycleWithAttachedPaths k m).Reachable v0 (Sum.inl u) := fun u ↦ by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact (SimpleGraph.connected_cycleGraph_add_one (n := k') ⟨0, hk0⟩ u).map ⟨Sum.inl, fun h ↦ h⟩
  have hreach_inr : ∀ (j : Fin d) (t : ℕ) (ht : t < m j),
      (cycleWithAttachedPaths k m).Reachable v0 (Sum.inr ⟨j, ⟨t, ht⟩⟩) := by
    intro j t; induction t with
    | zero =>
      intro ht; exact SimpleGraph.Adj.reachable
        (show (cycleWithAttachedPaths k m).Adj v0 (Sum.inr ⟨j, ⟨0, ht⟩⟩) from ⟨rfl, rfl⟩)
    | succ t ih =>
      intro ht; exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        (show (cycleWithAttachedPaths k m).Adj (Sum.inr ⟨j, ⟨t, by omega⟩⟩)
          (Sum.inr ⟨j, ⟨t + 1, ht⟩⟩) from ⟨rfl, Or.inl rfl⟩))
  have hconn : (cycleWithAttachedPaths k m).Connected :=
    { preconnected := fun x y ↦ by
        have rx : (cycleWithAttachedPaths k m).Reachable v0 x := by
          rcases x with u | ⟨j, t⟩
          · exact hreach_inl u
          · exact hreach_inr j t.val t.isLt
        have ry : (cycleWithAttachedPaths k m).Reachable v0 y := by
          rcases y with u | ⟨j, t⟩
          · exact hreach_inl u
          · exact hreach_inr j t.val t.isLt
        exact rx.symm.trans ry
      nonempty := ⟨v0⟩ }
  have hhand := (cycleWithAttachedPaths k m).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hhand
  simp_rw [degree_cycleWithAttachedPaths_inl hk hm,
    degree_cycleWithAttachedPaths_inr hk hm] at hhand
  have hleft : ∑ u : Fin k, (if u.val = 0 then 2 + d else 2) = 2 * k + d := by
    have hpt : ∀ u : Fin k, (if u.val = 0 then 2 + d else 2) =
        2 + (if u = ⟨0, hk0⟩ then d else 0) := fun u ↦ by
      by_cases hu : u = ⟨0, hk0⟩
      · simp [hu]
      · simp [hu, show u.val ≠ 0 from fun h ↦ hu (Fin.ext h)]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  have hright : ∑ p : Σ j : Fin d, Fin (m j), (if p.2.val + 1 = m p.1 then 1 else 2) =
      2 * (∑ j : Fin d, m j) - d := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ j : Fin d,
        ∑ t : Fin (m j), (if t.val + 1 = m j then 1 else 2) = 2 * m j - 1 := fun j ↦ by
      have hmj := hm j
      have hpt : ∀ t : Fin (m j), (if t.val + 1 = m j then 1 else 2) +
          (if t = ⟨m j - 1, by omega⟩ then 1 else 0) = 2 := fun t ↦ by
        have ht := t.isLt; by_cases h : t = ⟨m j - 1, by omega⟩
        · simp [h, show m j - 1 + 1 = m j by omega]
        · simp [h, show t.val + 1 ≠ m j from fun h' ↦ h (Fin.ext (by dsimp only; omega))]
      have hs := congrArg (Finset.sum Finset.univ) (funext hpt)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hs
      simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hs; omega
    simp_rw [hinner]
    have hadd : (∑ j : Fin d, (2 * m j - 1)) + d = 2 * ∑ j : Fin d, m j := by
      have : d = ∑ _j : Fin d, 1 := by simp
      conv_lhs => arg 2; rw [this]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by have := hm j; omega
    omega
  have hsum_m_ge : d ≤ ∑ j : Fin d, m j := calc
    d = ∑ _j : Fin d, 1 := by simp
    _ ≤ ∑ j : Fin d, m j := Finset.sum_le_sum fun j _ ↦ hm j
  rw [hleft, hright] at hhand
  refine ⟨hconn, ?_⟩; rw [card_cycleAttachedPathVertex]; omega

/-- Sorted degree sequence of `cycleWithAttachedPaths k m` matches `ySeq n Δ`. -/
theorem sortedDegSeq_cycleWithAttachedPaths {k Δ n : ℕ} (hk : 3 ≤ k) (hΔ : 3 ≤ Δ)
    {m : Fin (Δ - 2) → ℕ} (hm : ∀ j, 1 ≤ m j) (hsum : k + ∑ j, m j = n) :
    sortedDegSeq (cycleWithAttachedPaths k m) =
      ySeq n Δ ∘ Fin.cast (by rw [card_cycleAttachedPathVertex, hsum]) := by
  have hcard : Fintype.card (CycleAttachedPathVertex k (Δ - 2) m) = n := by
    rw [card_cycleAttachedPathVertex, hsum]
  have hsm : Δ - 2 ≤ ∑ j : Fin (Δ - 2), m j := calc
    Δ - 2 = ∑ _j : Fin (Δ - 2), 1 := by simp
    _ ≤ ∑ j : Fin (Δ - 2), m j := Finset.sum_le_sum fun j _ ↦ hm j
  have hn : 4 ≤ n := by omega
  have hΔ2 : Δ ≤ n - 1 := by omega
  have hD3 : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  rw [sortedDegSeq_def]
  refine decSort_eq_of_card_le_mg hcard (fun v ↦ ((cycleWithAttachedPaths k m).degree v : ℝ))
    (ySeq n Δ) (ySeq_antitone (by omega)) fun c ↦ ?_
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hdeg_inl : ∀ u : Fin k, ((cycleWithAttachedPaths k m).degree (Sum.inl u) : ℝ) =
      if u.val = 0 then (Δ : ℝ) else 2 := fun u ↦ by
    rw [degree_cycleWithAttachedPaths_inl hk hm u]
    split_ifs <;> simp [show (2 + (Δ - 2) : ℕ) = Δ by omega]
  have hdeg_inr : ∀ (j : Fin (Δ - 2)) (t : Fin (m j)),
      ((cycleWithAttachedPaths k m).degree (Sum.inr ⟨j, t⟩) : ℝ) =
        if t.val + 1 = m j then 1 else 2 := fun j t ↦ by
    rw [degree_cycleWithAttachedPaths_inr hk hm ⟨j, t⟩]; split_ifs <;> simp
  simp_rw [hdeg_inl, hdeg_inr]
  have hinl : ∑ u : Fin k, (if c ≤ (if u.val = 0 then (Δ : ℝ) else 2) then 1 else 0) =
      if c ≤ 2 then k else if c ≤ (Δ : ℝ) then 1 else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
    have hrest : ∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
        (if c ≤ (if u.val = 0 then (Δ : ℝ) else 2) then 1 else 0) =
        if c ≤ 2 then k - 1 else 0 := by
      have hs : ∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
            (if c ≤ (if u.val = 0 then (Δ : ℝ) else 2) then 1 else 0) =
          ∑ _u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (if c ≤ 2 then 1 else 0) :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp [show u.val ≠ 0 from fun h0 ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h0)]
      rw [hs, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]; split_ifs <;> simp
    rw [hrest]; simp only [↓reduceIte]; split_ifs <;> first | omega | linarith
  have hsum_inr : ∀ j : Fin (Δ - 2),
      ∑ t : Fin (m j), (if c ≤ (if t.val + 1 = m j then (1 : ℝ) else 2) then 1 else 0) =
        if c ≤ 1 then m j else if c ≤ 2 then m j - 1 else 0 := fun j ↦ by
    have hmj := hm j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m j - 1, by omega⟩ : Fin (m j)))]
    have hrest : ∑ t ∈ Finset.univ.erase (⟨m j - 1, by omega⟩ : Fin (m j)),
        (if c ≤ (if t.val + 1 = m j then (1 : ℝ) else 2) then 1 else 0) =
        if c ≤ 2 then m j - 1 else 0 := by
      have hs : ∑ t ∈ Finset.univ.erase (⟨m j - 1, by omega⟩ : Fin (m j)),
            (if c ≤ (if t.val + 1 = m j then (1 : ℝ) else 2) then 1 else 0) =
          ∑ _t ∈ Finset.univ.erase (⟨m j - 1, by omega⟩ : Fin (m j)),
            (if c ≤ 2 then 1 else 0) := Finset.sum_congr rfl fun t ht ↦ by
        have := t.isLt
        simp [show t.val + 1 ≠ m j from fun h ↦
          (Finset.mem_erase.mp ht).1 (Fin.ext (by dsimp only; omega))]
      rw [hs, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]; split_ifs <;> simp
    rw [hrest, ite_eq_left (show (m j - 1 : ℕ) + 1 = m j by omega)]
    split_ifs <;> first | omega | linarith
  have hrhs : (Finset.univ.filter fun i : Fin n ↦ c ≤ ySeq n Δ i).card =
      (if c ≤ (Δ : ℝ) then 1 else 0) + (n - Δ + 1) * (if c ≤ ((2 : ℕ) : ℝ) then 1 else 0) +
        (Δ - 2) * (if c ≤ ((1 : ℕ) : ℝ) then 1 else 0) := by
    rw [Finset.card_filter]; simp_rw [ySeq_def]
    exact sum_ySeq_nat hn hΔ hΔ2 (fun r : ℕ ↦ if c ≤ (r : ℝ) then 1 else 0)
  have hsub : (∑ j : Fin (Δ - 2), (m j - 1)) + (Δ - 2) = ∑ j : Fin (Δ - 2), m j := by
    have : Δ - 2 = ∑ _j : Fin (Δ - 2), 1 := by simp
    conv_lhs => arg 2; rw [this]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by have := hm j; omega
  rw [hinl, Finset.sum_congr rfl fun j _ ↦ hsum_inr j, hrhs]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  split_ifs <;> simp only [Finset.sum_const_zero, mul_one, mul_zero, add_zero, zero_add] <;>
    first | omega | linarith

/-- The extremal unicyclic family `\mathcal{H}_n^\Delta` of graphs obtained from a cycle `C_k`
(`3 ≤ k ≤ n - Δ + 2`) by attaching `Δ - 2` disjoint paths of positive vertex counts `m_j ≥ 1`
summing with `k` to `n` to a single cycle vertex. -/
def InClassH {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∃ (k : ℕ) (m : Fin (Δ - 2) → ℕ),
    3 ≤ k ∧ k ≤ Fintype.card V - Δ + 2 ∧ (∀ j, 1 ≤ m j) ∧
      k + ∑ j, m j = Fintype.card V ∧ Nonempty (G ≃g cycleWithAttachedPaths k m)

/-- Definitional unfolding of `InClassH`. -/
theorem inClassH_def {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ) :
    InClassH G Δ ↔ ∃ (k : ℕ) (m : Fin (Δ - 2) → ℕ),
      3 ≤ k ∧ k ≤ Fintype.card V - Δ + 2 ∧ (∀ j, 1 ≤ m j) ∧
        k + ∑ j, m j = Fintype.card V ∧ Nonempty (G ≃g cycleWithAttachedPaths k m) := Iff.rfl

/-- Equivalence characterization of `InClassH`. -/
@[simp, grind =]
theorem inClassH_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ} :
    InClassH G Δ ↔ ∃ (k : ℕ) (m : Fin (Δ - 2) → ℕ),
      3 ≤ k ∧ k ≤ Fintype.card V - Δ + 2 ∧ (∀ j, 1 ≤ m j) ∧
        k + ∑ j, m j = Fintype.card V ∧ Nonempty (G ≃g cycleWithAttachedPaths k m) := Iff.rfl

/-- Graph isomorphisms preserve membership in `\mathcal{H}_n^\Delta`. -/
theorem Iso.inClassH_iff {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (Δ : ℕ) :
    InClassH G₁ Δ ↔ InClassH G₂ Δ := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  constructor <;> rintro ⟨k, m, hk1, hk2, hm, hsum, ⟨iso⟩⟩
  · exact ⟨k, m, hk1, hcard ▸ hk2, hm, hcard ▸ hsum, ⟨e.symm.trans iso⟩⟩
  · exact ⟨k, m, hk1, hcard.symm ▸ hk2, hm, hcard.symm ▸ hsum, ⟨e.trans iso⟩⟩

private lemma exists_adj_notMem_support {V : Type*} {G : SimpleGraph V} {u₀ : V}
    (c : G.Walk u₀ u₀) : ∀ {x y : V}, G.Walk x y → x ∉ c.support → y ∈ c.support →
      ∃ a b : V, a ∉ c.support ∧ b ∈ c.support ∧ G.Adj a b
  | _, _, .nil, hx, hy => absurd hy hx
  | _, _, .cons (v := b) hab q, hx, hy => by
    by_cases hb : b ∈ c.support
    · exact ⟨_, b, hx, hb, hab⟩
    · exact exists_adj_notMem_support c q hb hy

private lemma pathGraph_walk_val_le {M : ℕ} : ∀ {a b : Fin M}
    (p : (SimpleGraph.pathGraph M).Walk a b), b.val ≤ a.val + p.length
  | _, _, .nil => le_rfl
  | _, _, .cons h q => by
    have h1 := pathGraph_walk_val_le q; rw [SimpleGraph.pathGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]; omega

private lemma pathGraph_eq_zero_or_last_of_degree_le_one {M : ℕ} (hM : 2 ≤ M) {a : Fin M}
    (ha : (SimpleGraph.pathGraph M).degree a ≤ 1) : a.val = 0 ∨ a.val = M - 1 := by
  classical
  by_contra hnot
  let b₁ : Fin M := ⟨a.val - 1, by omega⟩; let b₂ : Fin M := ⟨a.val + 1, by omega⟩
  have hne : b₁ ≠ b₂ := fun h ↦ by have := congrArg Fin.val h; dsimp only [b₁, b₂] at this; omega
  have hsub : ({b₁, b₂} : Finset (Fin M)) ⊆ (SimpleGraph.pathGraph M).neighborFinset a := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    rcases hw with rfl | rfl
    · right; dsimp only [b₁]; omega
    · left; rfl
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hc; omega

private lemma cycleGraph_adj_val_iff {k : ℕ} (hk : 3 ≤ k) (u v : Fin k) :
    (SimpleGraph.cycleGraph k).Adj u v ↔
      (u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val := by
  have : NeZero k := ⟨by omega⟩
  have h1 : (1 : Fin k).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < k)
  constructor
  · intro h; rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h' | h'
    · left; have hv := congrArg Fin.val h'; rw [Fin.val_add, h1] at hv; exact hv.symm
    · right; have hv := congrArg Fin.val h'; rw [Fin.val_add, h1] at hv; exact hv.symm
  · rintro (h | h)
    · have : v = u + 1 := Fin.ext (by rw [Fin.val_add, h1]; exact h.symm)
      rw [this]; exact TauCeti.cycleGraph_adj_add_one hk u
    · have : u = v + 1 := Fin.ext (by rw [Fin.val_add, h1]; exact h.symm)
      rw [this]; exact (TauCeti.cycleGraph_adj_add_one hk v).symm

private def walkGToH {V : Type*} {G : SimpleGraph V} {v₀ w₁ : V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ≠ v₀) (hb : b ≠ v₀), (∀ z ∈ p.support, z ≠ v₀) →
      ((G.deleteEdges {s(v₀, w₁)}).induce ({v₀}ᶜ : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | u, _, .cons (v := v) hadj q, ha, hb, hp =>
    have hq : ∀ z ∈ q.support, z ≠ v₀ := fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)
    have hne : ¬(SimpleGraph.fromEdgeSet {s(v₀, w₁)}).Adj u v := fun heq ↦ by
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at heq
      have hv0 : v₀ ∈ s(u, v) := by rw [heq.1]; simp
      rcases Sym2.mem_iff.mp hv0 with hu | hv
      · exact ha hu.symm
      · exact hq v q.start_mem_support hv.symm
    SimpleGraph.Walk.cons (v := ⟨v, hq v q.start_mem_support⟩)
      (SimpleGraph.induce_adj.mpr ⟨hadj, hne⟩)
      (walkGToH q (hq v q.start_mem_support) hb hq)

private lemma walkGToH_length {V : Type*} {G : SimpleGraph V} {v₀ w₁ : V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ≠ v₀) (hb : b ≠ v₀) (hp : ∀ z ∈ p.support, z ≠ v₀),
      (walkGToH (w₁ := w₁) p ha hb hp).length = p.length
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ q, _, _, _ => congrArg (· + 1) (walkGToH_length q _ _ _)

private lemma walkGToH_support_map {V : Type*} {G : SimpleGraph V} {v₀ w₁ : V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ≠ v₀) (hb : b ≠ v₀) (hp : ∀ z ∈ p.support, z ≠ v₀),
      (walkGToH (w₁ := w₁) p ha hb hp).support.map Subtype.val = p.support
  | _, _, .nil, _, _, _ => rfl
  | u, _, .cons _ q, _, _, _ => congrArg (u :: ·) (walkGToH_support_map q _ _ _)

private def walkInduceToComponent {V : Type*} {H : SimpleGraph V} {C : H.ConnectedComponent} :
    ∀ {u v : V}, H.Walk u v → (hu : H.connectedComponentMk u = C) →
      (hv : H.connectedComponentMk v = C) → C.toSimpleGraph.Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _ => .nil
  | _, _, .cons (v := w) hadj q, hu, hv =>
    have hw : H.connectedComponentMk w = C :=
      (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hu
    SimpleGraph.Walk.cons (v := ⟨w, hw⟩)
      ((SimpleGraph.ConnectedComponent.toSimpleGraph_adj C hu hw).mpr hadj)
      (walkInduceToComponent q hw hv)

private lemma walkInduceToComponent_length {V : Type*} {H : SimpleGraph V}
    {C : H.ConnectedComponent} :
    ∀ {u v : V} (p : H.Walk u v) (hu : H.connectedComponentMk u = C)
      (hv : H.connectedComponentMk v = C),
      (walkInduceToComponent p hu hv).length = p.length
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ q, _, _ => congrArg (· + 1) (walkInduceToComponent_length q _ _)

/-- For `n ≥ 4` and `3 ≤ Δ`, `G ∈ \mathcal{H}_n^\Delta` iff `G` is unicyclic and its sorted
degree sequence is `ySeq n Δ`. -/
theorem inClassH_iff_isUnicyclic_and_sortedDegSeq_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ) :
    InClassH G Δ ↔ G.IsUnicyclic ∧ sortedDegSeq G = ySeq (Fintype.card V) Δ := by
  classical
  constructor
  · rintro ⟨k, m, hk1, _, hm, hsum, ⟨e⟩⟩
    exact ⟨(SimpleGraph.Iso.isUnicyclic_iff e).mpr (cycleWithAttachedPaths_isUnicyclic hk1 hm),
      by rw [Iso.sortedDegSeq_eq e, sortedDegSeq_cycleWithAttachedPaths hk1 hΔ1 hm hsum]; ext; rfl⟩
  · rintro ⟨hG, hseq⟩
    have hseqNat : sortedDegSeqNat G = ySeqNat (Fintype.card V) Δ := by
      ext i; have h1 := congrFun hseq i; rw [sortedDegSeq_eq_natCast, ySeq_def] at h1
      exact Nat.cast_injective h1
    let x : Fin (Fintype.card V) → ℕ := fun i ↦ G.degree ((Fintype.equivFin V).symm i)
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
    let enumV : Fin (Fintype.card V) ≃ V := σ.trans (Fintype.equivFin V).symm
    have hdeg_enum : ∀ i, G.degree (enumV i) = ySeqNat (Fintype.card V) Δ i := fun i ↦ by
      have hi := congrFun hseqNat i; rw [sortedDegSeqNat_def] at hi
      change TauCeti.decSort x i = _ at hi; rw [hσ] at hi; exact hi
    let v₀ : V := enumV ⟨0, by omega⟩
    have hv0_deg : G.degree v₀ = Δ := by rw [hdeg_enum ⟨0, by omega⟩, ySeqNat_zero]
    have hu_deg_le : ∀ u : V, u ≠ v₀ → G.degree u ≤ 2 := fun u huv ↦ by
      have hne0 : (enumV.symm u).val ≠ 0 := fun h0 ↦ huv (by
        have hidx : enumV.symm u = ⟨0, by omega⟩ := Fin.ext h0
        rw [← enumV.apply_symm_apply u, hidx])
      have hdu : G.degree u = ySeqNat (Fintype.card V) Δ (enumV.symm u) := by
        rw [← hdeg_enum (enumV.symm u), enumV.apply_symm_apply]
      rw [hdu, ySeqNat_def, ite_eq_right hne0]; split_ifs <;> omega
    have hCyc := hG.not_isAcyclic; rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle] at hCyc
    push Not at hCyc; obtain ⟨u₀, c₀, hc₀⟩ := hCyc
    have hv0_mem : v₀ ∈ c₀.support := by
      by_contra hv0_nmem
      obtain ⟨a, b, ha, hb, hab⟩ :=
        exists_adj_notMem_support c₀ (hG.1 v₀ u₀).some hv0_nmem c₀.start_mem_support
      let c₁ := c₀.rotate b hb; have hc₁ : c₁.IsCycle := hc₀.rotate hb
      have hsnd_mem : c₁.snd ∈ c₀.support := by
        rw [← c₀.mem_support_rotate_iff _ hb]; exact SimpleGraph.Walk.getVert_mem_support c₁ 1
      have hpen_mem : c₁.penultimate ∈ c₀.support := by
        rw [← c₀.mem_support_rotate_iff _ hb]
        exact SimpleGraph.Walk.getVert_mem_support c₁ (c₁.length - 1)
      have hsub : ({a, c₁.snd, c₁.penultimate} : Finset V) ⊆ G.neighborFinset b := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
        exacts [hab.symm, c₁.adj_snd hc₁.not_nil, (c₁.adj_penultimate hc₁.not_nil).symm]
      have hcard3 : ({a, c₁.snd, c₁.penultimate} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ ha (h ▸ hsnd_mem), fun h ↦ ha (h ▸ hpen_mem)⟩),
          Finset.card_pair hc₁.snd_ne_penultimate]
      have h3 : 3 ≤ G.degree b := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]; exact Finset.card_le_card hsub
      have := hu_deg_le b (fun h ↦ hv0_nmem (h ▸ hb)); omega
    let c := c₀.rotate v₀ hv0_mem; have hc : c.IsCycle := hc₀.rotate hv0_mem
    let k := c.length; have hk : 3 ≤ k := hc.three_le_length
    let w₁ := c.snd; let w₂ := c.penultimate
    have hw1_adj : G.Adj v₀ w₁ := c.adj_snd hc.not_nil
    have hw2_adj : G.Adj w₂ v₀ := c.adj_penultimate hc.not_nil
    have hw12 : w₁ ≠ w₂ := hc.snd_ne_penultimate
    have hw1_ne : w₁ ≠ v₀ := hw1_adj.ne'; have hw2_ne : w₂ ≠ v₀ := hw2_adj.ne
    let e₀ : Sym2 V := s(v₀, w₁)
    have he₀_mem : e₀ ∈ (SimpleGraph.SimpleCycle.ofWalk c hc).edges := by
      rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, ← c.cons_tail_eq hc.not_nil,
        SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self ..
    let T := G.deleteEdges {e₀}
    have hT : T.IsTree := SimpleGraph.IsUnicyclic.deleteEdge_isTree_of_mem hG he₀_mem
    have hdeg_T_v0 : T.degree v₀ = Δ - 1 := by
      have hTN : T.neighborFinset v₀ = (G.neighborFinset v₀).erase w₁ := by
        ext u; simp only [T, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Finset.mem_erase, ne_eq]
        refine ⟨fun ⟨hadj, hne⟩ ↦ ⟨fun hu ↦ hne (by subst hu; rfl), hadj⟩,
          fun ⟨hne, hadj⟩ ↦ ⟨hadj, fun heq ↦ ?_⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, hu⟩ | ⟨hvw, _⟩
        · exact hne hu
        · exact hw1_ne hvw.symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hTN,
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v₀ w₁).mpr hw1_adj),
        SimpleGraph.card_neighborFinset_eq_degree, hv0_deg]
    let S := ({v₀}ᶜ : Set V); let H := T.induce S
    have hH_acyc : H.IsAcyclic := hT.isAcyclic.comap
      (SimpleGraph.Embedding.induce (G := T) S).toHom
      (SimpleGraph.Embedding.induce (G := T) S).injective
    have hH_deg_le : ∀ u : S, H.degree u ≤ 2 := fun u ↦ by
      have h1 : H.degree u ≤ G.degree u.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card_of_injOn Subtype.val
          (fun y hy ↦ Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G u.1 y.1).mpr
            (SimpleGraph.deleteEdges_le _ ((SimpleGraph.mem_neighborFinset H u y).mp hy))))
          (fun _ _ _ _ h ↦ Subtype.ext h)
      exact h1.trans (hu_deg_le u.1 u.2)
    have hHT_adj : ∀ u v : S, H.Adj u v ↔ G.Adj u.1 v.1 := fun u v ↦ by
      simp only [H, T, SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ ?_⟩⟩
      have hmem : v₀ ∈ s(u.1, v.1) := by rw [heq]; simp [e₀]
      rcases Sym2.mem_iff.mp hmem with hu | hv
      · exact u.2 hu.symm
      · exact v.2 hv.symm
    have hw2_T : w₂ ∈ T.neighborSet v₀ := by
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨hw2_adj.symm, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hw12 h.symm
      · exact hw1_ne h.symm
    let compEquiv := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v₀
    let K₀ : H.ConnectedComponent := H.connectedComponentMk ⟨w₂, hw2_ne⟩
    have hcard_rem : Fintype.card {x : ↥(T.neighborSet v₀) // x.1 ≠ w₂} = Δ - 2 := by
      have hcard_N : Fintype.card ↥(T.neighborSet v₀) = Δ - 1 := by
        rw [SimpleGraph.card_neighborSet_eq_degree, hdeg_T_v0]
      have hcompl := Fintype.card_subtype_compl (fun x : ↥(T.neighborSet v₀) ↦ x.1 = w₂)
      simp only [ne_eq] at hcompl ⊢
      have huniq : Fintype.card {x : ↥(T.neighborSet v₀) // x.1 = w₂} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨⟨w₂, hw2_T⟩, rfl⟩, fun y ↦ Subtype.ext (Subtype.ext y.2)⟩
      omega
    let eRem : Fin (Δ - 2) ≃ {x : ↥(T.neighborSet v₀) // x.1 ≠ w₂} :=
      (Fintype.equivFinOfCardEq hcard_rem).symm
    let compOf : Fin (Δ - 2) → H.ConnectedComponent := fun j ↦
      H.connectedComponentMk ⟨(eRem j).1.1, (T.ne_of_adj (eRem j).1.2).symm⟩
    have hcomp_apply : ∀ y : ↥(T.neighborSet v₀),
        compEquiv y = H.connectedComponentMk ⟨y.1, (T.ne_of_adj y.2).symm⟩ := fun y ↦ by
      rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply]
    have hcomp_ne : ∀ j : Fin (Δ - 2), compOf j ≠ K₀ := fun j heq ↦ by
      have h1 : compEquiv (eRem j).1 = compEquiv ⟨w₂, hw2_T⟩ := by
        simpa only [hcomp_apply] using heq
      exact (eRem j).2 (congrArg Subtype.val (compEquiv.injective h1))
    have hcomp_inj : Function.Injective compOf := fun j₁ j₂ heq ↦ by
      have h1 : compEquiv (eRem j₁).1 = compEquiv (eRem j₂).1 := by
        simpa only [hcomp_apply] using heq
      exact eRem.injective (Subtype.ext (compEquiv.injective h1))
    have hc_tail_not_nil : ¬c.tail.Nil := by
      rw [SimpleGraph.Walk.not_nil_iff_lt_length, SimpleGraph.Walk.length_tail]; omega
    have hq_support : ∀ z ∈ c.tail.dropLast.support, z ≠ v₀ := fun z hz heq ↦ by
      subst heq; have hnodup := hc.support_nodup
      rw [← c.cons_tail_eq hc.not_nil, SimpleGraph.Walk.support_cons, List.tail_cons,
        ← c.tail.support_dropLast_concat hc_tail_not_nil] at hnodup
      exact (List.nodup_append.mp hnodup).2.2 v₀ hz v₀ (List.mem_singleton_self v₀) rfl
    have hpen_tail : c.tail.penultimate = w₂ := by
      dsimp only [w₂]; conv_rhs => rw [← c.cons_tail_eq hc.not_nil]
      exact (SimpleGraph.Walk.penultimate_cons_of_not_nil (c.adj_snd hc.not_nil)
        c.tail hc_tail_not_nil).symm
    let qG : G.Walk w₁ w₂ := c.tail.dropLast.copy rfl hpen_tail
    have hqG_len : qG.length = k - 2 := by
      dsimp only [qG, k]; rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_dropLast,
        SimpleGraph.Walk.length_tail]; omega
    have hqG_supp : ∀ z ∈ qG.support, z ≠ v₀ := fun z hz ↦ by
      dsimp only [qG] at hz; rw [SimpleGraph.Walk.support_copy] at hz; exact hq_support z hz
    let qH : H.Walk ⟨w₁, hw1_ne⟩ ⟨w₂, hw2_ne⟩ := walkGToH (w₁ := w₁) qG hw1_ne hw2_ne hqG_supp
    have hK0_w1 : H.connectedComponentMk ⟨w₁, hw1_ne⟩ = K₀ :=
      SimpleGraph.ConnectedComponent.sound qH.reachable
    let xw1 : K₀.supp := ⟨⟨w₁, hw1_ne⟩, hK0_w1⟩; let xw2 : K₀.supp := ⟨⟨w₂, hw2_ne⟩, rfl⟩
    have hxw_ne : xw1 ≠ xw2 := fun h ↦ hw12 (congrArg (fun z : K₀.supp ↦ z.1.1) h)
    have hK_deg_le_one : ∀ (C : H.ConnectedComponent) (x : C.supp),
        G.Adj x.1.1 v₀ → C.toSimpleGraph.degree x ≤ 1 := fun C x hxv0 ↦ by
      have hsub : (C.toSimpleGraph.neighborFinset x).map
          ⟨fun y : C.supp ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩ ⊆
          (G.neighborFinset x.1.1).erase v₀ := by
        intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨z.1.2, (hHT_adj x.1 z.1).mp ((SimpleGraph.mem_neighborFinset _ x z).mp hz)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem
        ((SimpleGraph.mem_neighborFinset G x.1.1 v₀).mpr hxv0),
        SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hdx := hu_deg_le x.1.1 x.1.2; omega
    let compIso (C : H.ConnectedComponent) :
        C.toSimpleGraph ≃g SimpleGraph.pathGraph (Fintype.card C.supp) :=
      Classical.choice
        ((hH_acyc.isTree_connectedComponent C).nonempty_iso_pathGraph_of_degree_le_two
          (fun x ↦ le_trans (((C.toSimpleGraph_hom).toCopy Subtype.val_injective).degree_le x)
            (hH_deg_le x.1)))
    have hdeg_end : ∀ {C : H.ConnectedComponent} (hM2 : 2 ≤ Fintype.card C.supp) (x : C.supp)
        (hx : C.toSimpleGraph.degree x ≤ 1)
        (iso : C.toSimpleGraph ≃g SimpleGraph.pathGraph (Fintype.card C.supp)),
        (iso x).val = 0 ∨ (iso x).val = Fintype.card C.supp - 1 := fun hM2 x hx iso ↦
      pathGraph_eq_zero_or_last_of_degree_le_one hM2 (by simpa only [iso.degree_eq x] using hx)
    let iso0 := compIso K₀
    let φ0 : K₀.toSimpleGraph ≃g SimpleGraph.pathGraph (Fintype.card K₀.supp) :=
      if (iso0 xw1).val = 0 then iso0 else iso0.trans (TauCeti.pathGraphRevIso _)
    have hM0_2 : 2 ≤ Fintype.card K₀.supp := Fintype.one_lt_card_iff.mpr ⟨xw1, xw2, hxw_ne⟩
    have hφ0_w1 : (φ0 xw1).val = 0 := by
      have h1 := hdeg_end hM0_2 xw1 (hK_deg_le_one K₀ xw1 hw1_adj.symm) iso0
      dsimp only [φ0]; split_ifs with h
      · exact h
      · have he : (iso0 xw1).val = Fintype.card K₀.supp - 1 := h1.resolve_left h
        simp only [RelIso.trans_apply, TauCeti.pathGraphRevIso_apply, Fin.val_rev, he]; omega
    have hφ0_w2 : (φ0 xw2).val = Fintype.card K₀.supp - 1 := by
      have hne : (φ0 xw1).val ≠ (φ0 xw2).val := fun h ↦ hxw_ne (φ0.injective (Fin.ext h))
      have h2 := hdeg_end hM0_2 xw2 (hK_deg_le_one K₀ xw2 hw2_adj) φ0; omega
    have hM0_eq : Fintype.card K₀.supp = k - 1 := by
      have hle : Fintype.card K₀.supp ≤ k - 1 := by
        let pK0 : K₀.toSimpleGraph.Walk xw1 xw2 := walkInduceToComponent qH hK0_w1 rfl
        have hlen := pathGraph_walk_val_le (pK0.map φ0.toHom)
        have hplen : (pK0.map φ0.toHom).length = k - 2 := by
          rw [SimpleGraph.Walk.length_map, walkInduceToComponent_length, walkGToH_length, hqG_len]
        change (φ0 xw2).val ≤ (φ0 xw1).val + (pK0.map φ0.toHom).length at hlen
        rw [hplen, hφ0_w1, hφ0_w2, zero_add] at hlen; omega
      have hge : k - 1 ≤ Fintype.card K₀.supp := by
        have hnodup : qG.support.Nodup := by
          have hnd := hc.support_nodup
          rw [← c.cons_tail_eq hc.not_nil, SimpleGraph.Walk.support_cons, List.tail_cons,
            ← c.tail.support_dropLast_concat hc_tail_not_nil] at hnd
          dsimp only [qG]; rw [SimpleGraph.Walk.support_copy]; exact (List.nodup_append.mp hnd).1
        have hndH : qH.support.Nodup :=
          List.Nodup.of_map Subtype.val (by rw [walkGToH_support_map]; exact hnodup)
        have hinj : Function.Injective (fun t : Fin qH.support.length ↦
            (⟨qH.support[t], (SimpleGraph.ConnectedComponent.sound
              (qH.takeUntil _ (List.getElem_mem t.isLt)).reachable).symm.trans hK0_w1⟩ :
              K₀.supp)) := fun a b hab ↦
          List.nodup_iff_injective_getElem.mp hndH
            (Subtype.ext (congrArg (fun z : K₀.supp ↦ z.1.1) hab))
        have hcard_le := Fintype.card_le_of_injective _ hinj
        have hqH_len : qH.support.length = k - 1 := by
          rw [SimpleGraph.Walk.length_support, walkGToH_length, hqG_len]; omega
        rw [Fintype.card_fin, hqH_len] at hcard_le
        exact hcard_le
      omega
    let m : Fin (Δ - 2) → ℕ := fun j ↦ Fintype.card (compOf j).supp
    have hm : ∀ j, 1 ≤ m j := fun j ↦ Fintype.card_pos_iff.mpr
      ⟨⟨⟨(eRem j).1.1, (T.ne_of_adj (eRem j).1.2).symm⟩, rfl⟩⟩
    let xRoot (j : Fin (Δ - 2)) : (compOf j).supp :=
      ⟨⟨(eRem j).1.1, (T.ne_of_adj (eRem j).1.2).symm⟩, rfl⟩
    let φj (j : Fin (Δ - 2)) : (compOf j).toSimpleGraph ≃g SimpleGraph.pathGraph (m j) :=
      if (compIso (compOf j) (xRoot j)).val = 0 then compIso (compOf j)
      else (compIso (compOf j)).trans (TauCeti.pathGraphRevIso _)
    have hφj_root : ∀ j, (φj j (xRoot j)).val = 0 := fun j ↦ by
      dsimp only [φj]; split_ifs with h
      · exact h
      · have hM2 : 2 ≤ m j := by
          by_contra hlt; have hm1 : m j = 1 := by have := hm j; omega
          have : (compIso (compOf j) (xRoot j)).val < m j := (compIso (compOf j) (xRoot j)).isLt
          omega
        have h1 := hdeg_end hM2 (xRoot j)
          (hK_deg_le_one _ (xRoot j) (SimpleGraph.deleteEdges_le _ (eRem j).1.2).symm)
          (compIso (compOf j))
        have he : (compIso (compOf j) (xRoot j)).val = m j - 1 := h1.resolve_left h
        simp only [RelIso.trans_apply, TauCeti.pathGraphRevIso_apply, Fin.val_rev, he]
        omega
    have hK0_adj_v0 : ∀ y : K₀.supp, G.Adj v₀ y.1.1 ↔ y = xw1 ∨ y = xw2 := fun y ↦ by
      refine ⟨fun hadj ↦ ?_, fun h ↦ by rcases h with rfl | rfl; exacts [hw1_adj, hw2_adj.symm]⟩
      by_cases hy1 : y.1.1 = w₁
      · left; exact Subtype.ext (Subtype.ext hy1)
      · right
        have hTadj : T.Adj v₀ y.1.1 := ⟨hadj, fun heq ↦ by
          rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at heq
          rcases Sym2.eq_iff.mp heq.1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact hy1 h
          · exact hw1_ne h.symm⟩
        have heq : compEquiv ⟨y.1.1, hTadj⟩ = compEquiv ⟨w₂, hw2_T⟩ := by
          rw [hcomp_apply, hcomp_apply]; exact y.2
        have hv : y.1.1 = w₂ :=
          congrArg (Subtype.val : ↥(T.neighborSet v₀) → V) (compEquiv.injective heq)
        exact Subtype.ext (Subtype.ext hv)
    have hKj_adj_v0 : ∀ (j : Fin (Δ - 2)) (y : (compOf j).supp),
        G.Adj v₀ y.1.1 ↔ y = xRoot j := fun j y ↦ by
      refine ⟨fun hadj ↦ ?_, fun h ↦ by subst h; exact SimpleGraph.deleteEdges_le _ (eRem j).1.2⟩
      have hy1 : y.1.1 ≠ w₁ := fun heq ↦ hcomp_ne j (by
        have hy_comp : H.connectedComponentMk ⟨y.1.1, y.1.2⟩ = compOf j := y.2
        rw [← hy_comp, ← hK0_w1]; congr 1; exact Subtype.ext heq)
      have hTadj : T.Adj v₀ y.1.1 := ⟨hadj, fun heq ↦ by
        rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at heq
        rcases Sym2.eq_iff.mp heq.1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact hy1 h
        · exact hw1_ne h.symm⟩
      have heq : compEquiv ⟨y.1.1, hTadj⟩ = compEquiv (eRem j).1 := by
        rw [hcomp_apply, hcomp_apply]; exact y.2
      have hv : y.1.1 = (eRem j).1.1 :=
        congrArg (Subtype.val : ↥(T.neighborSet v₀) → V) (compEquiv.injective heq)
      exact Subtype.ext (Subtype.ext hv)
    have hdisj_adj : ∀ {C₁ C₂ : H.ConnectedComponent} (hC : C₁ ≠ C₂)
        (x : C₁.supp) (y : C₂.supp), ¬G.Adj x.1.1 y.1.1 := fun hC x y hadj ↦
      hC (x.2.symm.trans ((SimpleGraph.ConnectedComponent.sound
        ((hHT_adj x.1 y.1).mpr hadj).reachable).trans y.2))
    have hC_adj : ∀ {C : H.ConnectedComponent} (a b : C.supp),
        H.Adj a.1 b.1 ↔ C.toSimpleGraph.Adj a b := fun {C} a b ↦
      (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C a.2 b.2).symm
    let f : CycleAttachedPathVertex k (Δ - 2) m → V := fun
      | Sum.inl u => if hu : u.val = 0 then v₀ else (φ0.symm ⟨u.val - 1, by omega⟩).1.1
      | Sum.inr ⟨j, t⟩ => ((φj j).symm t).1.1
    have hf_inl_inr : ∀ u j t, f (Sum.inl u) ≠ f (Sum.inr ⟨j, t⟩) := fun u j t h ↦ by
      dsimp only [f] at h; by_cases hu : u.val = 0
      · rw [dite_eq_left hu] at h; exact ((φj j).symm t).1.2 h.symm
      · rw [dite_eq_right hu] at h
        exact hcomp_ne j (((φj j).symm t).2.symm.trans
          ((congrArg H.connectedComponentMk (Subtype.ext h.symm)).trans
            (φ0.symm ⟨u.val - 1, by omega⟩).2))
    have hf_inj : Function.Injective f := by
      rintro (u₁ | ⟨j₁, t₁⟩) (u₂ | ⟨j₂, t₂⟩) h
      · dsimp only [f] at h; by_cases hu1 : u₁.val = 0 <;> by_cases hu2 : u₂.val = 0
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · rw [dite_eq_left hu1, dite_eq_right hu2] at h
          exact absurd h.symm (φ0.symm ⟨u₂.val - 1, by omega⟩).1.2
        · rw [dite_eq_right hu1, dite_eq_left hu2] at h
          exact absurd h (φ0.symm ⟨u₁.val - 1, by omega⟩).1.2
        · rw [dite_eq_right hu1, dite_eq_right hu2] at h
          have he := congrArg Fin.val (φ0.symm.injective (Subtype.ext (Subtype.ext h)))
          dsimp only at he; exact congrArg Sum.inl (Fin.ext (by omega))
      · exact absurd h (hf_inl_inr _ _ _)
      · exact absurd h.symm (hf_inl_inr _ _ _)
      · dsimp only [f] at h
        have hj : j₁ = j₂ := hcomp_inj (((φj j₁).symm t₁).2.symm.trans
          ((congrArg H.connectedComponentMk (Subtype.ext h)).trans ((φj j₂).symm t₂).2))
        subst hj; exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ((φj j₁).symm.injective
          (Subtype.ext (Subtype.ext h)))))
    have hf_surj : Function.Surjective f := fun v ↦ by
      by_cases hv : v = v₀
      · subst hv; exact ⟨Sum.inl ⟨0, by omega⟩, by simp [f]⟩
      · obtain ⟨⟨x, hx⟩, hxeq⟩ := compEquiv.surjective (H.connectedComponentMk ⟨v, hv⟩)
        rw [hcomp_apply] at hxeq
        by_cases hxw : x = w₂
        · subst hxw; let t := φ0 ⟨⟨v, hv⟩, hxeq.symm⟩
          refine ⟨Sum.inl ⟨t.val + 1, by omega⟩, ?_⟩
          dsimp only [f]; rw [dite_eq_right (by omega)]
          have ht : (⟨t.val + 1 - 1, by omega⟩ : Fin (Fintype.card K₀.supp)) = t :=
            Fin.ext (by dsimp only; omega)
          rw [ht]; simp [t]
        · let j := eRem.symm ⟨⟨x, hx⟩, hxw⟩
          have hj_comp : H.connectedComponentMk ⟨v, hv⟩ = compOf j := by
            rw [← hxeq]; dsimp only [compOf, j]; rw [eRem.apply_symm_apply]
          let t := φj j ⟨⟨v, hv⟩, hj_comp⟩
          exact ⟨Sum.inr ⟨j, t⟩, by dsimp only [f]; simp [t]⟩
    have hadj_inl0 : ∀ u : Fin k, u.val ≠ 0 →
        (G.Adj v₀ (φ0.symm ⟨u.val - 1, by omega⟩).1.1 ↔
          (SimpleGraph.cycleGraph k).Adj ⟨0, by omega⟩ u) := fun u hu ↦ by
      rw [hK0_adj_v0]
      have hval : ∀ z : K₀.supp, (z = xw1 ∨ z = xw2) ↔ (φ0 z).val = 0 ∨ (φ0 z).val = k - 2 := by
        intro z; constructor
        · rintro (rfl | rfl)
          · left; exact hφ0_w1
          · right; omega
        · rintro (h | h)
          · left; exact φ0.injective (Fin.ext (h.trans hφ0_w1.symm))
          · right; exact φ0.injective (Fin.ext (h.trans (by omega)))
      rw [hval, φ0.apply_symm_apply, cycleGraph_adj_val_iff hk]; dsimp only
      rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < k)]; have hu_lt := u.isLt
      constructor
      · rintro (h | h)
        · left; omega
        · right; rcases eq_or_lt_of_le (show u.val + 1 ≤ k by omega) with h' | h'
          · rw [h', Nat.mod_self]
          · omega
      · rintro (h | h)
        · left; omega
        · right; rcases eq_or_lt_of_le (show u.val + 1 ≤ k by omega) with h' | h'
          · omega
          · rw [Nat.mod_eq_of_lt h'] at h; omega
    have hadj_inl_inr : ∀ (u₁ : Fin k) (j₂ : Fin (Δ - 2)) (t₂ : Fin (m j₂)),
        G.Adj (f (Sum.inl u₁)) (f (Sum.inr ⟨j₂, t₂⟩)) ↔ u₁.val = 0 ∧ t₂.val = 0 := fun u₁ j₂ t₂ ↦ by
      by_cases hu1 : u₁.val = 0
      · dsimp only [f]; rw [dite_eq_left hu1, hKj_adj_v0 j₂ ((φj j₂).symm t₂)]
        refine ⟨fun h ↦ ⟨hu1, ?_⟩, fun ⟨_, ht⟩ ↦ ?_⟩
        · have := congrArg Fin.val (congrArg (φj j₂) h)
          rw [(φj j₂).apply_symm_apply, hφj_root j₂] at this; exact this
        · exact (φj j₂).injective (Fin.ext (by
            rw [(φj j₂).apply_symm_apply, hφj_root j₂, ht]))
      · dsimp only [f]; rw [dite_eq_right hu1]
        exact ⟨fun h ↦ absurd h (hdisj_adj (hcomp_ne j₂).symm
          (φ0.symm ⟨u₁.val - 1, by omega⟩) ((φj j₂).symm t₂)), fun h ↦ absurd h.1 hu1⟩
    let iso : cycleWithAttachedPaths k m ≃g G :=
      { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
        map_rel_iff' := by
          rintro (u₁ | ⟨j₁, t₁⟩) (u₂ | ⟨j₂, t₂⟩)
          · change G.Adj (f (Sum.inl u₁)) (f (Sum.inl u₂)) ↔ (SimpleGraph.cycleGraph k).Adj u₁ u₂
            by_cases hu1 : u₁.val = 0 <;> by_cases hu2 : u₂.val = 0
            · have heq : u₁ = u₂ := Fin.ext (hu1.trans hu2.symm); subst heq
              simp only [G.loopless.irrefl, (SimpleGraph.cycleGraph k).loopless.irrefl]
            · dsimp only [f]; rw [dite_eq_left hu1, dite_eq_right hu2,
                show u₁ = ⟨0, by omega⟩ from Fin.ext hu1]; exact hadj_inl0 u₂ hu2
            · dsimp only [f]; rw [dite_eq_right hu1, dite_eq_left hu2, G.adj_comm,
                (SimpleGraph.cycleGraph k).adj_comm,
                show u₂ = ⟨0, by omega⟩ from Fin.ext hu2]; exact hadj_inl0 u₁ hu1
            · dsimp only [f]; rw [dite_eq_right hu1, dite_eq_right hu2, ← hHT_adj,
                hC_adj (φ0.symm _) (φ0.symm _), (φ0.symm).map_rel_iff, SimpleGraph.pathGraph_adj,
                cycleGraph_adj_val_iff hk]; dsimp only
              have hu1_lt := u₁.isLt; have hu2_lt := u₂.isLt
              constructor <;> rintro (h | h)
              · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · left; rcases eq_or_lt_of_le (show u₁.val + 1 ≤ k by omega) with h' | h'
                · rw [h', Nat.mod_self] at h; omega
                · rw [Nat.mod_eq_of_lt h'] at h; omega
              · right; rcases eq_or_lt_of_le (show u₂.val + 1 ≤ k by omega) with h' | h'
                · rw [h', Nat.mod_self] at h; omega
                · rw [Nat.mod_eq_of_lt h'] at h; omega
          · exact hadj_inl_inr u₁ j₂ t₂
          · change G.Adj (f (Sum.inr ⟨j₁, t₁⟩)) (f (Sum.inl u₂)) ↔ u₂.val = 0 ∧ t₁.val = 0
            rw [G.adj_comm]; exact hadj_inl_inr u₂ j₁ t₁
          · change G.Adj (f (Sum.inr ⟨j₁, t₁⟩)) (f (Sum.inr ⟨j₂, t₂⟩)) ↔
              j₁ = j₂ ∧ (t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val)
            by_cases hj : j₁ = j₂
            · subst hj; dsimp only [f]
              rw [← hHT_adj, hC_adj ((φj j₁).symm t₁) ((φj j₁).symm t₂),
                (φj j₁).symm.map_rel_iff, SimpleGraph.pathGraph_adj]; simp
            · dsimp only [f]
              exact ⟨fun h ↦ absurd h (hdisj_adj (fun heq ↦ hj (hcomp_inj heq))
                ((φj j₁).symm t₁) ((φj j₂).symm t₂)), fun h ↦ absurd h.1 hj⟩ }
    have hcard_eq : k + ∑ j, m j = Fintype.card V := by
      rw [← card_cycleAttachedPathVertex k m, Fintype.card_congr iso.toEquiv]
    have hsm : Δ - 2 ≤ ∑ j : Fin (Δ - 2), m j := calc
      Δ - 2 = ∑ _j : Fin (Δ - 2), 1 := by simp
      _ ≤ ∑ j : Fin (Δ - 2), m j := Finset.sum_le_sum fun j _ ↦ hm j
    exact ⟨k, m, hk, by omega, hm, hcard_eq, ⟨iso.symm⟩⟩

/-- Every graph in `\mathcal{H}_n^\Delta` is unicyclic. -/
theorem InClassH.isUnicyclic {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hH : InClassH G Δ) : G.IsUnicyclic := by
  rcases hH with ⟨k, m, hk1, _, hm, _, ⟨e⟩⟩
  exact (SimpleGraph.Iso.isUnicyclic_iff e).mpr (cycleWithAttachedPaths_isUnicyclic hk1 hm)

/-- Every graph in `\mathcal{H}_n^\Delta` has sorted degree sequence `ySeq n Δ`. -/
theorem InClassH.sortedDegSeq_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ)
    (hH : InClassH G Δ) : sortedDegSeq G = ySeq (Fintype.card V) Δ :=
  ((inClassH_iff_isUnicyclic_and_sortedDegSeq_eq hn hΔ1).mp hH).2

/-- Every graph in `\mathcal{H}_n^\Delta` has maximum degree `Δ`. -/
theorem InClassH.maxDegree_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ)
    (hH : InClassH G Δ) : G.maxDegree = Δ := by
  have : Nonempty V := hH.isUnicyclic.1.nonempty
  have h0 := congrFun (hH.sortedDegSeq_eq hn hΔ1) ⟨0, Fintype.card_pos⟩
  rw [sortedDegSeq_zero_eq_maxDegree, ySeq_zero] at h0; exact_mod_cast h0

/-! ### 3. Extremal Class `\mathcal{K}_n^\Delta` and Concrete Witness `graphK` -/

/-- The extremal unicyclic class `\mathcal{K}_n^\Delta` of unicyclic graphs whose sorted degree
sequence is `zSeq n Δ`. -/
def InClassK {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : Prop :=
  G.IsUnicyclic ∧ sortedDegSeq G = zSeq (Fintype.card V) Δ

/-- Definitional unfolding of `InClassK`. -/
theorem inClassK_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) :
    InClassK G Δ ↔ G.IsUnicyclic ∧ sortedDegSeq G = zSeq (Fintype.card V) Δ := Iff.rfl

/-- Equivalence characterization of `InClassK`. -/
@[simp, grind =]
theorem inClassK_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} :
    InClassK G Δ ↔ G.IsUnicyclic ∧ sortedDegSeq G = zSeq (Fintype.card V) Δ := Iff.rfl

private lemma zSeq_cast_card {n m Δ : ℕ} (h : n = m) (i : Fin n) :
    zSeq n Δ i = zSeq m Δ (Fin.cast h i) := by
  subst h; rfl

/-- Graph isomorphisms preserve membership in `\mathcal{K}_n^\Delta`. -/
theorem Iso.inClassK_iff {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (Δ : ℕ) : InClassK G₁ Δ ↔ InClassK G₂ Δ := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [inClassK_def, inClassK_def, SimpleGraph.Iso.isUnicyclic_iff e, Iso.sortedDegSeq_eq e]
  constructor <;> rintro ⟨hU, hseq⟩ <;> refine ⟨hU, ?_⟩
  · ext j; have h1 := congrFun hseq (Fin.cast hcard.symm j)
    dsimp only [Function.comp_apply] at h1
    rw [Fin.cast_cast, Fin.cast_eq_self] at h1
    exact h1.trans (zSeq_cast_card hcard.symm j).symm
  · ext i; have h1 := congrFun hseq (Fin.cast hcard i)
    exact h1.trans (zSeq_cast_card hcard i).symm

/-- Every graph in `\mathcal{K}_n^\Delta` has maximum degree `Δ`. -/
theorem InClassK.maxDegree_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ Fintype.card V - 1)
    (hK : InClassK G Δ) : G.maxDegree = Δ := by
  have : Nonempty V := hK.1.1.nonempty
  have h0 := congrFun hK.2 ⟨0, Fintype.card_pos⟩; rw [sortedDegSeq_zero_eq_maxDegree] at h0
  have hz0 : zSeq (Fintype.card V) Δ ⟨0, Fintype.card_pos⟩ = (Δ : ℝ) := by
    rw [zSeq_def, (zSeqNat_mem_S2nDelta hn hΔ1 hΔ2).zero_eq Fintype.card_pos]
  rw [hz0] at h0; exact_mod_cast h0

/-- Cycle length of the canonical extremal graph `K_n^\Delta`. -/
def graphKCycleLen (n Δ : ℕ) : ℕ :=
  let q := n / (Δ - 1)
  if q = 1 ∨ n = 2 * Δ - 2 then 3 else if n - q * (Δ - 1) + 1 = 1 then q else q + 1

/-- Pendant counts attached to each cycle vertex of `K_n^\Delta`. -/
def graphKPendantCount (n Δ : ℕ) (w : Fin (graphKCycleLen n Δ)) : ℕ :=
  let q := n / (Δ - 1)
  if q = 1 ∨ n = 2 * Δ - 2 then
    if w.val = 0 then Δ - 2 else if w.val = 1 then n - 1 - Δ else 0
  else if n - q * (Δ - 1) + 1 = 1 then Δ - 2
  else if w.val < q then Δ - 2 else n - q * (Δ - 1) + 1 - 2

/-- Vertex type of `graphK n Δ`. -/
abbrev GraphKVertex (n Δ : ℕ) : Type :=
  Fin (graphKCycleLen n Δ) ⊕ Σ w : Fin (graphKCycleLen n Δ), Fin (graphKPendantCount n Δ w)

/-- The canonical extremal graph `K_n^\Delta` realizing `\mathcal{K}_n^\Delta`. -/
def graphK (n Δ : ℕ) : SimpleGraph (GraphKVertex n Δ) :=
  (SimpleGraph.cycleGraph (graphKCycleLen n Δ)).attachPendants (graphKPendantCount n Δ)

/-- Decidable adjacency instance on `graphK n Δ`. -/
instance instDecidableRelGraphK (n Δ : ℕ) : DecidableRel (graphK n Δ).Adj :=
  inferInstanceAs
    (DecidableRel ((SimpleGraph.cycleGraph (graphKCycleLen n Δ)).attachPendants
      (graphKPendantCount n Δ)).Adj)

private lemma three_le_graphKCycleLen {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    3 ≤ graphKCycleLen n Δ := by
  dsimp only [graphKCycleLen]
  by_cases hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2
  · rw [ite_eq_left hc]
  · have ⟨hq2, _, _, _, hr1⟩ := zSeq_case2_bounds hn hΔ1 hΔ2 hc
    rw [ite_eq_right hc]; split_ifs with hr
    · exact hr1 hr
    · omega

private lemma sum_graphKPendantCount_case1 {M : Type*} [AddCommMonoid M] {n Δ : ℕ}
    (hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2) (g : ℕ → M) :
    ∑ w : Fin (graphKCycleLen n Δ), g (graphKPendantCount n Δ w) =
      g (Δ - 2) + g (n - 1 - Δ) + g 0 := by
  have hlen : graphKCycleLen n Δ = 3 := by dsimp only [graphKCycleLen]; rw [ite_eq_left hc]
  rw [sum_fin_congr_mg hlen, Fin.sum_univ_three]
  dsimp only [graphKPendantCount]; simp [hc]

private lemma sum_graphKPendantCount_case2a {M : Type*} [AddCommMonoid M] {n Δ : ℕ}
    (hc : ¬(n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2)) (hr : n - (n / (Δ - 1)) * (Δ - 1) + 1 = 1)
    (g : ℕ → M) :
    ∑ w : Fin (graphKCycleLen n Δ), g (graphKPendantCount n Δ w) = (n / (Δ - 1)) • g (Δ - 2) := by
  have hlen : graphKCycleLen n Δ = n / (Δ - 1) := by
    dsimp only [graphKCycleLen]; rw [ite_eq_right hc, ite_eq_left hr]
  have hconst : ∀ w : Fin (graphKCycleLen n Δ), graphKPendantCount n Δ w = Δ - 2 := fun w ↦ by
    dsimp only [graphKPendantCount]; rw [ite_eq_right hc, ite_eq_left hr]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen]

private lemma sum_graphKPendantCount_case2b {M : Type*} [AddCommMonoid M] {n Δ : ℕ}
    (hc : ¬(n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2)) (hr : ¬n - (n / (Δ - 1)) * (Δ - 1) + 1 = 1)
    (g : ℕ → M) :
    ∑ w : Fin (graphKCycleLen n Δ), g (graphKPendantCount n Δ w) =
      (n / (Δ - 1)) • g (Δ - 2) + g (n - (n / (Δ - 1)) * (Δ - 1) + 1 - 2) := by
  have hlen : graphKCycleLen n Δ = n / (Δ - 1) + 1 := by
    dsimp only [graphKCycleLen]; rw [ite_eq_right hc, ite_eq_right hr]
  rw [sum_fin_congr_mg hlen, Fin.sum_univ_castSucc]
  have hhead : ∑ j : Fin (n / (Δ - 1)),
      g (graphKPendantCount n Δ (Fin.cast hlen.symm j.castSucc)) = (n / (Δ - 1)) • g (Δ - 2) := by
    have hs : ∀ j : Fin (n / (Δ - 1)),
        graphKPendantCount n Δ (Fin.cast hlen.symm j.castSucc) = Δ - 2 := fun j ↦ by
      dsimp only [graphKPendantCount]
      rw [ite_eq_right hc, ite_eq_right hr,
        ite_eq_left (show (Fin.cast hlen.symm j.castSucc).val < n / (Δ - 1) from j.isLt)]
    simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hlast : graphKPendantCount n Δ (Fin.cast hlen.symm (Fin.last (n / (Δ - 1)))) =
      n - (n / (Δ - 1)) * (Δ - 1) + 1 - 2 := by
    dsimp only [graphKPendantCount]
    rw [ite_eq_right hc, ite_eq_right hr,
      ite_eq_right (show ¬(Fin.cast hlen.symm (Fin.last (n / (Δ - 1)))).val < n / (Δ - 1) by simp)]
  rw [hhead, hlast]

/-- Cardinality of `GraphKVertex n Δ` equals `n` for `n ≥ 4` and `3 ≤ Δ ≤ n - 1`. -/
theorem card_graphK {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    Fintype.card (GraphKVertex n Δ) = n := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  simp only [Fintype.card_fin]
  by_cases hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2
  · have hlen : graphKCycleLen n Δ = 3 := by dsimp only [graphKCycleLen]; rw [ite_eq_left hc]
    rw [sum_graphKPendantCount_case1 hc (fun t ↦ t), hlen]; omega
  · have ⟨hq2, _, hr_ge, _, _⟩ := zSeq_case2_bounds hn hΔ1 hΔ2 hc
    have hqle : (n / (Δ - 1)) * (Δ - 1) ≤ n := Nat.div_mul_le_self n (Δ - 1)
    have hcalc : (n / (Δ - 1)) + (n / (Δ - 1)) * (Δ - 2) = (n / (Δ - 1)) * (Δ - 1) := by
      calc (n / (Δ - 1)) + (n / (Δ - 1)) * (Δ - 2)
          = (n / (Δ - 1)) * (1 + (Δ - 2)) := by ring
        _ = (n / (Δ - 1)) * (Δ - 1) := by congr 1; omega
    by_cases hr : n - (n / (Δ - 1)) * (Δ - 1) + 1 = 1
    · have hlen : graphKCycleLen n Δ = n / (Δ - 1) := by
        dsimp only [graphKCycleLen]; rw [ite_eq_right hc, ite_eq_left hr]
      rw [sum_graphKPendantCount_case2a hc hr (fun t ↦ t), hlen]; simp only [smul_eq_mul]; omega
    · have hlen : graphKCycleLen n Δ = n / (Δ - 1) + 1 := by
        dsimp only [graphKCycleLen]; rw [ite_eq_right hc, ite_eq_right hr]
      rw [sum_graphKPendantCount_case2b hc hr (fun t ↦ t), hlen]; simp only [smul_eq_mul]; omega

/-- `graphK n Δ` is unicyclic for `n ≥ 4` and `3 ≤ Δ ≤ n - 1`. -/
theorem graphK_isUnicyclic {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    (graphK n Δ).IsUnicyclic := by
  change ((SimpleGraph.cycleGraph (graphKCycleLen n Δ)).attachPendants
    (graphKPendantCount n Δ)).IsUnicyclic
  rw [SimpleGraph.isUnicyclic_attachPendants_iff]
  exact cycleGraph_isUnicyclic (three_le_graphKCycleLen hn hΔ1 hΔ2)

/-- The sorted degree sequence of `graphK n Δ` equals `zSeq n Δ`. -/
theorem sortedDegSeq_graphK {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    sortedDegSeq (graphK n Δ) = zSeq n Δ ∘ Fin.cast (card_graphK hn hΔ1 hΔ2) := by
  have hcard := card_graphK hn hΔ1 hΔ2
  have hk3 := three_le_graphKCycleLen hn hΔ1 hΔ2
  have hcyc_deg : ∀ w : Fin (graphKCycleLen n Δ),
      (SimpleGraph.cycleGraph (graphKCycleLen n Δ)).degree w = 2 := by
    obtain ⟨k', hk'⟩ : ∃ k', graphKCycleLen n Δ = k' + 3 := ⟨graphKCycleLen n Δ - 3, by omega⟩
    rw [hk']; exact fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  rw [sortedDegSeq_def]
  refine decSort_eq_of_card_le_mg hcard (fun v ↦ ((graphK n Δ).degree v : ℝ))
    (zSeq n Δ) (zSeq_antitone hn hΔ1 hΔ2) fun c ↦ ?_
  have hdeg_inl : ∀ w : Fin (graphKCycleLen n Δ),
      ((graphK n Δ).degree (Sum.inl w) : ℝ) = ((2 + graphKPendantCount n Δ w : ℕ) : ℝ) := by
    intro w; congr 1; change ((SimpleGraph.cycleGraph _).attachPendants _).degree (Sum.inl w) = _
    rw [SimpleGraph.degree_attachPendants_inl, hcyc_deg w]
  have hdeg_inr : ∀ p : Σ w : Fin (graphKCycleLen n Δ), Fin (graphKPendantCount n Δ w),
      ((graphK n Δ).degree (Sum.inr p) : ℝ) = 1 := fun p ↦ by
    change (((SimpleGraph.cycleGraph _).attachPendants _).degree (Sum.inr p) : ℝ) = 1
    rw [SimpleGraph.degree_attachPendants_inr]; norm_num
  have hpend : ∑ p : Σ w : Fin (graphKCycleLen n Δ), Fin (graphKPendantCount n Δ w),
      (if c ≤ ((graphK n Δ).degree (Sum.inr p) : ℝ) then 1 else 0) =
      if c ≤ 1 then n - graphKCycleLen n Δ else 0 := by
    simp_rw [hdeg_inr]
    have hsig : Fintype.card (Σ w : Fin (graphKCycleLen n Δ), Fin (graphKPendantCount n Δ w)) =
        n - graphKCycleLen n Δ := by
      have hsum := hcard; rw [Fintype.card_sum, Fintype.card_fin] at hsum; omega
    rw [Finset.sum_const, Finset.card_univ, hsig, smul_eq_mul]; split_ifs <;> simp
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type, hpend]
  simp_rw [hdeg_inl]
  by_cases hc1 : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2
  · have hlen : graphKCycleLen n Δ = 3 := by dsimp only [graphKCycleLen]; rw [ite_eq_left hc1]
    have hlhs := sum_graphKPendantCount_case1 hc1 (fun p ↦ if c ≤ ((2 + p : ℕ) : ℝ) then 1 else 0)
    have hrhs : ∑ i : Fin n, (if c ≤ zSeq n Δ i then 1 else 0) =
        (if c ≤ (Δ : ℝ) then 1 else 0) + (if c ≤ ((n - Δ + 1 : ℕ) : ℝ) then 1 else 0) +
          (if c ≤ ((2 : ℕ) : ℝ) then 1 else 0) +
          (n - 3) * (if c ≤ ((1 : ℕ) : ℝ) then 1 else 0) := by
      simp_rw [zSeq_def]
      exact sum_zSeq_case1_nat hn hc1 (fun k ↦ if c ≤ (k : ℝ) then 1 else 0)
    rw [hlhs, hrhs, hlen, show 2 + (Δ - 2) = Δ by omega, show 2 + (n - 1 - Δ) = n - Δ + 1 by omega,
      show 2 + 0 = 2 by rfl]
    simp only [Nat.cast_ofNat, Nat.cast_one]; split_ifs <;> omega
  · have ⟨hq2, hqn, hr_ge, _, _⟩ := zSeq_case2_bounds hn hΔ1 hΔ2 hc1
    have hrhs : ∑ i : Fin n, (if c ≤ zSeq n Δ i then 1 else 0) =
        (n / (Δ - 1)) * (if c ≤ (Δ : ℝ) then 1 else 0) +
          (if c ≤ ((n - (n / (Δ - 1)) * (Δ - 1) + 1 : ℕ) : ℝ) then 1 else 0) +
          (n - n / (Δ - 1) - 1) * (if c ≤ ((1 : ℕ) : ℝ) then 1 else 0) := by
      simp_rw [zSeq_def]
      exact sum_zSeq_case2_nat hn hΔ1 hΔ2 hc1 (fun k ↦ if c ≤ (k : ℝ) then 1 else 0)
    by_cases hr : n - (n / (Δ - 1)) * (Δ - 1) + 1 = 1
    · have hlen : graphKCycleLen n Δ = n / (Δ - 1) := by
        dsimp only [graphKCycleLen]; rw [ite_eq_right hc1, ite_eq_left hr]
      have hlhs := sum_graphKPendantCount_case2a hc1 hr
        (fun p ↦ if c ≤ ((2 + p : ℕ) : ℝ) then 1 else 0)
      rw [hlhs, hrhs, hlen, hr, show 2 + (Δ - 2) = Δ by omega]
      simp only [smul_eq_mul, Nat.cast_one]; split_ifs <;> omega
    · have hlen : graphKCycleLen n Δ = n / (Δ - 1) + 1 := by
        dsimp only [graphKCycleLen]; rw [ite_eq_right hc1, ite_eq_right hr]
      have hlhs := sum_graphKPendantCount_case2b hc1 hr
        (fun p ↦ if c ≤ ((2 + p : ℕ) : ℝ) then 1 else 0)
      rw [hlhs, hrhs, hlen, show 2 + (Δ - 2) = Δ by omega,
        show 2 + (n - (n / (Δ - 1)) * (Δ - 1) + 1 - 2) =
          n - (n / (Δ - 1)) * (Δ - 1) + 1 by omega]
      simp only [smul_eq_mul, Nat.cast_one]; split_ifs <;> omega

/-- `graphK n Δ` belongs to `\mathcal{K}_n^\Delta` for `n ≥ 4` and `3 ≤ Δ ≤ n - 1`. -/
theorem graphK_inClassK {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    InClassK (graphK n Δ) Δ := by
  refine ⟨graphK_isUnicyclic hn hΔ1 hΔ2, ?_⟩
  rw [sortedDegSeq_graphK hn hΔ1 hΔ2]
  ext i; exact (zSeq_cast_card (card_graphK hn hΔ1 hΔ2) i).symm

/-- For `n ≥ 4` and `3 ≤ Δ ≤ n - 1`, `graphK n Δ` has maximum degree `Δ`. -/
theorem graphK_maxDegree {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    (graphK n Δ).maxDegree = Δ :=
  (graphK_inClassK hn hΔ1 hΔ2).maxDegree_eq
    (by rw [card_graphK hn hΔ1 hΔ2]; exact hn) hΔ1
    (by rw [card_graphK hn hΔ1 hΔ2]; exact hΔ2)

/-- Nonemptiness of `\mathcal{K}_n^\Delta` for every `n ≥ 4` and `3 ≤ Δ ≤ n - 1`. -/
theorem exists_inClassK {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.maxDegree = Δ ∧ InClassK G Δ :=
  ⟨GraphKVertex n Δ, inferInstance, graphK n Δ, inferInstance,
    card_graphK hn hΔ1 hΔ2, graphK_maxDegree hn hΔ1 hΔ2, graphK_inClassK hn hΔ1 hΔ2⟩

/-- In Case 1 (`n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2`), `n - 1 - Δ ≤ Δ - 2` and `graphK n Δ` is up to
isomorphism the unique graph in `\mathcal{K}_n^\Delta`. -/
theorem inClassK_iff_iso_graphK_of_case1 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hn : 4 ≤ Fintype.card V) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ Fintype.card V - 1)
    (hc : Fintype.card V / (Δ - 1) = 1 ∨ Fintype.card V = 2 * Δ - 2) :
    Fintype.card V - 1 - Δ ≤ Δ - 2 ∧
      (InClassK G Δ ↔ Nonempty (G ≃g graphK (Fintype.card V) Δ)) := by
  have hb := zSeq_case1_bounds hn hΔ1 hΔ2 hc
  refine ⟨by omega, ⟨fun hK ↦ ?_, fun ⟨e⟩ ↦
    (Iso.inClassK_iff e Δ).mpr (graphK_inClassK hn hΔ1 hΔ2)⟩⟩
  have : DecidableEq V := Classical.decEq V
  have hseqNat : sortedDegSeqNat G = zSeqNat (Fintype.card V) Δ := by
    ext i; have h1 := congrFun hK.2 i; rw [sortedDegSeq_eq_natCast, zSeq_def] at h1
    exact Nat.cast_injective h1
  let x : Fin (Fintype.card V) → ℕ := fun i ↦ G.degree ((Fintype.equivFin V).symm i)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  let enumV : Fin (Fintype.card V) ≃ V := σ.trans (Fintype.equivFin V).symm
  have hdeg_enum : ∀ i, G.degree (enumV i) = zSeqNat (Fintype.card V) Δ i := fun i ↦ by
    have hi := congrFun hseqNat i; rw [sortedDegSeqNat_def] at hi
    change TauCeti.decSort x i = _ at hi; rw [hσ] at hi; exact hi
  have hmem_np : ∀ v : V, v ∈ G.nonPendantSet ↔ (enumV.symm v).val < 3 := fun v ↦ by
    rw [SimpleGraph.mem_nonPendantSet_iff, SimpleGraph.isPendant_iff]
    have hdv : G.degree v = zSeqNat (Fintype.card V) Δ (enumV.symm v) := by
      rw [← hdeg_enum (enumV.symm v), enumV.apply_symm_apply]
    rw [hdv, zSeqNat_def]; dsimp only; rw [ite_eq_left hc]; split_ifs <;> omega
  have hlen : graphKCycleLen (Fintype.card V) Δ = 3 := by
    dsimp only [graphKCycleLen]; rw [ite_eq_left hc]
  let eB_equiv : G.nonPendantSet ≃ Fin (graphKCycleLen (Fintype.card V) Δ) :=
    { toFun := fun v ↦ ⟨(enumV.symm v.1).val, by rw [hlen]; exact (hmem_np v.1).mp v.2⟩
      invFun := fun w ↦ ⟨enumV ⟨w.val, by omega⟩,
        (hmem_np _).mpr (by rw [enumV.symm_apply_apply]; dsimp only; omega)⟩
      left_inv := fun v ↦ Subtype.ext (by
        dsimp only
        have hfin : (⟨(enumV.symm v.1).val, _⟩ : Fin (Fintype.card V)) = enumV.symm v.1 :=
          Fin.ext rfl
        rw [hfin, enumV.apply_symm_apply])
      right_inv := fun w ↦ Fin.ext (by simp) }
  have hB_uni : (G.deletePendants).IsUnicyclic := hK.1.deletePendants
  have hB_card : Fintype.card G.nonPendantSet = 3 := by
    rw [Fintype.card_congr eB_equiv, Fintype.card_fin, hlen]
  have hB_le : ∀ u : G.nonPendantSet, (G.deletePendants).degree u ≤ 2 := fun u ↦ by
    have := (G.deletePendants).degree_lt_card_verts u; omega
  have hB_deg : ∀ u : G.nonPendantSet, (G.deletePendants).degree u = 2 := fun u ↦ by
    by_contra hne
    have hsum : ∑ w : G.nonPendantSet, (G.deletePendants).degree w <
        ∑ _w : G.nonPendantSet, 2 :=
      Finset.sum_lt_sum (fun w _ ↦ hB_le w) ⟨u, Finset.mem_univ u, by have := hB_le u; omega⟩
    have hdegsum := IsUnicyclic.sum_degree_eq hB_uni
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hB_card] at hsum hdegsum; omega
  have hB_adj : ∀ u v : G.nonPendantSet, (G.deletePendants).Adj u v ↔ u ≠ v := fun u v ↦ by
    refine ⟨(G.deletePendants).ne_of_adj, fun huv ↦ ?_⟩
    by_contra hnot
    have hsub : (G.deletePendants).neighborFinset u ⊆ (Finset.univ.erase u).erase v :=
      fun w hw ↦ by
        have hadj := (SimpleGraph.mem_neighborFinset _ u w).mp hw
        exact Finset.mem_erase.mpr ⟨fun hwv ↦ hnot (hwv ▸ hadj),
          Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_univ w⟩⟩
    have hcard_le := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hB_deg u,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hB_card] at hcard_le; omega
  have hC_adj : ∀ a b : Fin (graphKCycleLen (Fintype.card V) Δ),
      (SimpleGraph.cycleGraph (graphKCycleLen (Fintype.card V) Δ)).Adj a b ↔ a ≠ b := fun a b ↦ by
    have hm1 : (a.val + 1) % graphKCycleLen (Fintype.card V) Δ = (a.val + 1) % 3 := by congr 1
    have hm2 : (b.val + 1) % graphKCycleLen (Fintype.card V) Δ = (b.val + 1) % 3 := by congr 1
    rw [cycleGraph_adj_val_iff (by omega), hm1, hm2, ne_eq, Fin.ext_iff]
    have ha := a.isLt; have hb := b.isLt; omega
  let eB : G.deletePendants ≃g SimpleGraph.cycleGraph (graphKCycleLen (Fintype.card V) Δ) :=
    { toEquiv := eB_equiv
      map_rel_iff' := fun {a b} ↦ by rw [hC_adj, hB_adj, ne_eq, ne_eq, eB_equiv.apply_eq_iff_eq] }
  have hc_count : ∀ v : G.nonPendantSet,
      G.degree v.1 - (G.deletePendants).degree v =
        graphKPendantCount (Fintype.card V) Δ (eB v) := fun v ↦ by
    have hdv : G.degree v.1 = zSeqNat (Fintype.card V) Δ (enumV.symm v.1) := by
      rw [← hdeg_enum (enumV.symm v.1), enumV.apply_symm_apply]
    have hev : (eB v).val = (enumV.symm v.1).val := rfl
    have hvlt : (enumV.symm v.1).val < 3 := (hmem_np v.1).mp v.2
    rw [hB_deg v, hdv, zSeqNat_def]; dsimp only [graphKPendantCount]
    rw [ite_eq_left hc, ite_eq_left hc, hev]; split_ifs <;> omega
  obtain ⟨e₁⟩ := SimpleGraph.exists_iso_attachPendants_deletePendants hK.1.1 hK.1.not_isAcyclic
  exact ⟨e₁.trans (SimpleGraph.attachPendantsCongr eB hc_count)⟩

end Papers.arxiv_2103_07705

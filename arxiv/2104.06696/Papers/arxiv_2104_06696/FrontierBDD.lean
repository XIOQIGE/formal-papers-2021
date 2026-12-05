module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Sasaki, "Cost-constrained Minimal
   Steiner Tree Enumeration by Binary Decision Diagram", arXiv:2104.06696,
   https://arxiv.org/abs/2104.06696. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06696.FrontierLemmas

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Frontier-Based BDD Construction (Algorithm 1)

This module formalizes Algorithm 1 of Section 3.2 in Yuya Sasaki, *Cost-constrained Minimal
Steiner Tree Enumeration by Binary Decision Diagram* (`arXiv:2104.06696`, `main.tex:681-715`):

- `constructFrontierBDD`: constructs the layered BDD by merging reachable locally valid states
  by `FrontierEquiv` classes with minimum-cost tracking (`main.tex:602-603`), routing
  `repairedIsOneSink` transitions to `.oneSink` and `isZeroSink`/invalid states to `.zeroSink`.
- `constructFrontierBDD_sound`: every accepted assignment defines a minimal Steiner tree.
- `constructFrontierBDD_complete`: every cost-constrained minimal Steiner tree of cost `≤ θ` is
  accepted.
- `constructFrontierBDD_exact_costConstrained`: exact equivalence after filtering by exact cost
  `≤ θ` (`main.tex:602-603, 759`).

## Main definitions

* `Papers.arxiv_2104_06696.prefixEdgeSet`, `Papers.arxiv_2104_06696.fullEdgeSet`
* `Papers.arxiv_2104_06696.constructFrontierBDD`

## Main results

* `Papers.arxiv_2104_06696.constructFrontierBDD_sound`
* `Papers.arxiv_2104_06696.constructFrontierBDD_complete`
* `Papers.arxiv_2104_06696.constructFrontierBDD_exact_costConstrained`
-/

public section

namespace Papers.arxiv_2104_06696

open SimpleGraph

/-! ### Section 3: Algorithm 1 (`constructFrontierBDD`, `main.tex:681-715`) -/

section Algorithm1

variable {V : Type*} [DecidableEq V] {m : ℕ}

omit [DecidableEq V] in
private lemma sym2_out_eq (e : Sym2 V) : s(e.out.1, e.out.2) = e := Quot.out_eq e

omit [DecidableEq V] in
private lemma sym2_out_fst_mem (e : Sym2 V) : e.out.1 ∈ e := by
  have h : e.out.1 ∈ s(e.out.1, e.out.2) := by simp
  rwa [sym2_out_eq e] at h

/-- Prefix edge subset selected by Boolean vector `x : Fin m → Bool` among the first `i` edges. -/
@[expose] def prefixEdgeSet (edges : Fin m → Sym2 V) (x : Fin m → Bool) (i : ℕ) :
    Finset (Sym2 V) :=
  (Finset.univ.filter fun j : Fin m => j.val < i ∧ x j = true).image edges

/-- Full edge subset selected by Boolean vector `x : Fin m → Bool`. -/
@[expose] def fullEdgeSet (edges : Fin m → Sym2 V) (x : Fin m → Bool) : Finset (Sym2 V) :=
  prefixEdgeSet edges x m

theorem fullEdgeSet_eq_image (edges : Fin m → Sym2 V) (x : Fin m → Bool) :
    fullEdgeSet edges x = (Finset.univ.filter fun j : Fin m => x j = true).image edges := by
  unfold fullEdgeSet prefixEdgeSet
  congr 1; ext j; simp

@[simp] theorem prefixEdgeSet_zero (edges : Fin m → Sym2 V) (x : Fin m → Bool) :
    prefixEdgeSet edges x 0 = ∅ := by
  ext e; simp [prefixEdgeSet]

theorem prefixEdgeSet_subset_processed (edges : Fin m → Sym2 V) (x : Fin m → Bool) (i : ℕ) :
    prefixEdgeSet edges x i ⊆ processedEdges edges i := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_image.mpr
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩, rfl⟩

theorem prefixEdgeSet_succ (edges : Fin m → Sym2 V) (x : Fin m → Bool) {i : ℕ} (hi : i < m) :
    prefixEdgeSet edges x (i + 1) =
      if x ⟨i, hi⟩ then insert (edges ⟨i, hi⟩) (prefixEdgeSet edges x i)
      else prefixEdgeSet edges x i := by
  ext e
  split_ifs with hx
  · simp only [prefixEdgeSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨hjlt, hjx⟩, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hlt | heq
      · exact Or.inr ⟨j, ⟨hlt, hjx⟩, rfl⟩
      · exact Or.inl (congrArg edges (Fin.ext heq))
    · rintro (rfl | ⟨j, ⟨hlt, hjx⟩, rfl⟩)
      · exact ⟨⟨i, hi⟩, ⟨Nat.lt_succ_self i, hx⟩, rfl⟩
      · exact ⟨j, ⟨Nat.lt_succ_of_lt hlt, hjx⟩, rfl⟩
  · simp only [prefixEdgeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨hjlt, hjx⟩, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hlt | heq
      · exact ⟨j, ⟨hlt, hjx⟩, rfl⟩
      · exfalso
        have : j = ⟨i, hi⟩ := Fin.ext heq
        subst this
        exact hx hjx
    · rintro ⟨j, ⟨hlt, hjx⟩, rfl⟩
      exact ⟨j, ⟨Nat.lt_succ_of_lt hlt, hjx⟩, rfl⟩

private lemma fullEdgeSet_eq_prefix_of_tailAllFalse {edges : Fin m → Sym2 V}
    {x : Fin m → Bool} {i : ℕ} (htail : LayeredBDD.tailAllFalse x i = true) :
    fullEdgeSet edges x = prefixEdgeSet edges x i := by
  have hfalse := LayeredBDD.tailAllFalse_eq_true_iff.mp htail
  ext e
  simp only [fullEdgeSet, prefixEdgeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, ⟨_, hjx⟩, rfl⟩
    refine ⟨j, ⟨?_, hjx⟩, rfl⟩
    by_contra hge
    have := hfalse j (Nat.le_of_not_lt hge)
    rw [hjx] at this
    exact Bool.noConfusion this
  · rintro ⟨j, ⟨_, hjx⟩, rfl⟩
    exact ⟨j, ⟨j.is_lt, hjx⟩, rfl⟩

/-- Suffix edge subset selected by `x` at indices `j ≥ i`. -/
private def suffixEdgeSet (edges : Fin m → Sym2 V) (x : Fin m → Bool) (i : ℕ) :
    Finset (Sym2 V) :=
  (Finset.univ.filter fun j : Fin m => i ≤ j.val ∧ x j = true).image edges

private lemma suffixEdgeSet_subset_unprocessed (edges : Fin m → Sym2 V) (x : Fin m → Bool) (i : ℕ) :
    suffixEdgeSet edges x i ⊆ unprocessedEdges edges i := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_image.mpr
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩, rfl⟩

private lemma fullEdgeSet_eq_prefix_union_suffix (edges : Fin m → Sym2 V) (x : Fin m → Bool)
    (i : ℕ) :
    fullEdgeSet edges x = prefixEdgeSet edges x i ∪ suffixEdgeSet edges x i := by
  ext e
  simp only [fullEdgeSet, prefixEdgeSet, suffixEdgeSet, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨_, hjx⟩, rfl⟩
    by_cases h : j.val < i
    · exact Or.inl ⟨j, ⟨h, hjx⟩, rfl⟩
    · exact Or.inr ⟨j, ⟨Nat.le_of_not_lt h, hjx⟩, rfl⟩
  · rintro (⟨j, ⟨_, hjx⟩, rfl⟩ | ⟨j, ⟨_, hjx⟩, rfl⟩)
    · exact ⟨j, ⟨j.is_lt, hjx⟩, rfl⟩
    · exact ⟨j, ⟨j.is_lt, hjx⟩, rfl⟩

private lemma suffixEdgeSet_eq_empty_iff {edges : Fin m → Sym2 V}
    {x : Fin m → Bool} {i : ℕ} :
    suffixEdgeSet edges x i = ∅ ↔ LayeredBDD.tailAllFalse x i = true := by
  rw [LayeredBDD.tailAllFalse_eq_true_iff]
  constructor
  · intro hemp j hj
    by_contra hne
    have htrue : x j = true := Bool.eq_true_of_not_eq_false hne
    have hmem : edges j ∈ suffixEdgeSet edges x i :=
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, htrue⟩, rfl⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  · intro hall
    ext e
    simp only [suffixEdgeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_exists, not_and]
    rintro j ⟨hj, htrue⟩ _
    rw [hall j hj] at htrue
    exact Bool.noConfusion htrue

private def stepEdge (edges : Fin m → Sym2 V) {i : ℕ} (hi : i < m)
    (S : Finset (Sym2 V)) (b : Bool) : Finset (Sym2 V) :=
  if b then insert (edges ⟨i, hi⟩) S else S

/-- Congruence of extended frontier attributes on the frontier and unprocessed endpoints. -/
private lemma frontierEquiv_extended {edges : Fin m → Sym2 V} {T : Finset V} {i : ℕ}
    {S₁ S₂ : Finset (Sym2 V)}
    (hS₁ : S₁ ⊆ processedEdges edges i) (hS₂ : S₂ ⊆ processedEdges edges i)
    (hEq : FrontierEquiv edges T i S₁ S₂) :
    (∀ x y, (x ∈ frontier edges i ∨ x ∈ edgeVerts (unprocessedEdges edges i)) →
      (y ∈ frontier edges i ∨ y ∈ edgeVerts (unprocessedEdges edges i)) →
      (SameComp S₁ x y ↔ SameComp S₂ x y)) ∧
    (∀ x, (x ∈ frontier edges i ∨ x ∈ edgeVerts (unprocessedEdges edges i)) →
      presentDeg S₁ x = presentDeg S₂ x) ∧
    (∀ x, (x ∈ frontier edges i ∨ x ∈ edgeVerts (unprocessedEdges edges i)) →
      (0 < terminalCount T S₁ x ↔ 0 < terminalCount T S₂ x)) := by
  have hiso : ∀ {S : Finset (Sym2 V)}, S ⊆ processedEdges edges i → ∀ x,
      x ∉ frontier edges i → x ∈ edgeVerts (unprocessedEdges edges i) → x ∉ edgeVerts S := by
    intro S hS x hnotF hxU hxS
    exact hnotF (mem_frontier_of_mem_edgeVerts hS Finset.Subset.rfl hxS hxU)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    by_cases hxF : x ∈ frontier edges i
    · by_cases hyF : y ∈ frontier edges i
      · exact hEq.sameComp_iff x hxF y hyF
      · have hyU : y ∈ edgeVerts (unprocessedEdges edges i) := hy.resolve_left hyF
        have h1 := hiso hS₁ y hyF hyU
        have h2 := hiso hS₂ y hyF hyU
        constructor
        · intro hr
          have := (sameComp_eq_of_not_mem_edgeVerts h1).mp (sameComp_symm hr)
          subst this; exact sameComp_refl S₂ y
        · intro hr
          have := (sameComp_eq_of_not_mem_edgeVerts h2).mp (sameComp_symm hr)
          subst this; exact sameComp_refl S₁ y
    · have hxU : x ∈ edgeVerts (unprocessedEdges edges i) := hx.resolve_left hxF
      rw [sameComp_eq_of_not_mem_edgeVerts (hiso hS₁ x hxF hxU),
        sameComp_eq_of_not_mem_edgeVerts (hiso hS₂ x hxF hxU)]
  · intro x hx
    by_cases hxF : x ∈ frontier edges i
    · exact hEq.presentDeg_eq x hxF
    · have hxU : x ∈ edgeVerts (unprocessedEdges edges i) := hx.resolve_left hxF
      have h1 : presentDeg S₁ x = 0 := by
        by_contra h
        exact hiso hS₁ x hxF hxU (mem_edgeVerts_of_presentDeg_pos (Nat.pos_of_ne_zero h))
      have h2 : presentDeg S₂ x = 0 := by
        by_contra h
        exact hiso hS₂ x hxF hxU (mem_edgeVerts_of_presentDeg_pos (Nat.pos_of_ne_zero h))
      exact h1.trans h2.symm
  · intro x hx
    by_cases hxF : x ∈ frontier edges i
    · exact hEq.terminalCount_pos_iff x hxF
    · have hxU : x ∈ edgeVerts (unprocessedEdges edges i) := hx.resolve_left hxF
      simp only [terminalCount_pos_iff,
        sameComp_eq_of_not_mem_edgeVerts (hiso hS₁ x hxF hxU),
        sameComp_eq_of_not_mem_edgeVerts (hiso hS₂ x hxF hxU)]

/-- `isZeroSink` is invariant under `FrontierEquiv` (at the same `minCost`). -/
private lemma isZeroSink_congr {edges : Fin m → Sym2 V} {T : Finset V} {c : Sym2 V → ℕ}
    {θ minCost : ℕ} {i : ℕ} (hi : i < m) {S₁ S₂ : Finset (Sym2 V)} {u v : V}
    (he : edges ⟨i, hi⟩ = s(u, v))
    (hS₁ : S₁ ⊆ processedEdges edges i) (hS₂ : S₂ ⊆ processedEdges edges i)
    (hEq : FrontierEquiv edges T i S₁ S₂) (b : Bool) :
    isZeroSink edges T c θ i S₁ minCost u v b ↔ isZeroSink edges T c θ i S₂ minCost u v b := by
  classical
  have ⟨hsame, hdeg, htc⟩ := frontierEquiv_extended hS₁ hS₂ hEq
  have huU : u ∈ edgeVerts (unprocessedEdges edges i) :=
    mem_edgeVerts.mpr ⟨s(u, v), by
      rw [unprocessedEdges_eq_insert_succ edges hi, he]; exact Finset.mem_insert_self _ _, by simp⟩
  have hvU : v ∈ edgeVerts (unprocessedEdges edges i) :=
    mem_edgeVerts.mpr ⟨s(u, v), by
      rw [unprocessedEdges_eq_insert_succ edges hi, he]; exact Finset.mem_insert_self _ _, by simp⟩
  have hunp : ∀ w, w ∈ edgeVerts (unprocessedEdges edges i) →
      unprocessedCount edges i S₁ w = unprocessedCount edges i S₂ w := by
    intro w hwU
    rw [unprocessedCount_eq_sum, unprocessedCount_eq_sum]
    congr 1
    ext f
    simp only [Finset.mem_filter]
    exact and_congr_right fun hf => hsame w f (Or.inr hwU) (Or.inl hf)
  cases b
  · simp only [isZeroSink_false_iff, htc u (Or.inr huU), htc v (Or.inr hvU),
      hunp u huU, hunp v hvU, hdeg u (Or.inr huU), hdeg v (Or.inr hvU)]
  · simp only [isZeroSink_true_iff, hsame u v (Or.inr huU) (Or.inr hvU),
      hdeg u (Or.inr huU), hdeg v (Or.inr hvU)]

/-- `FrontierEquiv` is preserved by one edge step `stepEdge`. -/
private lemma frontierEquiv_step {edges : Fin m → Sym2 V} (hinj : Function.Injective edges)
    {T : Finset V} {i : ℕ} (hi : i < m) {S₁ S₂ : Finset (Sym2 V)}
    (hV₁ : LocallyValid edges T i S₁) (hV₂ : LocallyValid edges T i S₂)
    (hEq : FrontierEquiv edges T i S₁ S₂) (b : Bool) :
    FrontierEquiv edges T (i + 1) (stepEdge edges hi S₁ b) (stepEdge edges hi S₂ b) := by
  let e := edges ⟨i, hi⟩
  let u := e.out.1
  let v := e.out.2
  have huv : e = s(u, v) := (sym2_out_eq e).symm
  let R₀ : Finset (Sym2 V) := if b then {e} else ∅
  have hR₀ : R₀ ⊆ unprocessedEdges edges i := by
    intro e' he'
    simp only [R₀] at he'
    split_ifs at he'
    · rw [Finset.mem_singleton.mp he', unprocessedEdges_eq_insert_succ edges hi]
      exact Finset.mem_insert_self _ _
    · exact absurd he' (Finset.notMem_empty _)
  have hstep1 : stepEdge edges hi S₁ b = S₁ ∪ R₀ := by
    simp only [stepEdge, R₀, e]; split_ifs <;> simp
  have hstep2 : stepEdge edges hi S₂ b = S₂ ∪ R₀ := by
    simp only [stepEdge, R₀, e]; split_ifs <;> simp
  have ⟨hsame_ext, hdeg_ext, htc_ext⟩ :=
    frontierEquiv_extended hV₁.subset_processed hV₂.subset_processed hEq
  have hF1_sub : ∀ f ∈ frontier edges (i + 1),
      f ∈ frontier edges i ∨ f ∈ edgeVerts (unprocessedEdges edges i) := fun f hf => by
    obtain ⟨_, ⟨e₂, he₂, hfe₂⟩⟩ := mem_frontier_iff.mp hf
    refine Or.inr (mem_edgeVerts.mpr ⟨e₂, ?_, hfe₂⟩)
    rw [unprocessedEdges_eq_insert_succ edges hi]
    exact Finset.mem_insert_of_mem he₂
  have hsame_step : ∀ a b',
      (a ∈ frontier edges i ∨ a ∈ edgeVerts (unprocessedEdges edges i)) →
      (b' ∈ frontier edges i ∨ b' ∈ edgeVerts (unprocessedEdges edges i)) →
      (SameComp (stepEdge edges hi S₁ b) a b' ↔ SameComp (stepEdge edges hi S₂ b) a b') := by
    intro a b' ha hb'
    cases b
    · simpa [stepEdge] using hsame_ext a b' ha hb'
    · rw [hstep1, hstep2]
      have hsub_or : ∀ z, (z ∈ frontier edges i ∨ z ∈ edgeVerts (unprocessedEdges edges i)) →
          (z ∈ frontier edges i ∨ z ∈ edgeVerts R₀) ∨
            (z ∉ edgeVerts (S₁ ∪ R₀) ∧ z ∉ edgeVerts (S₂ ∪ R₀)) := by
        intro z hz
        by_cases hzF : z ∈ frontier edges i
        · exact Or.inl (Or.inl hzF)
        · by_cases hzR : z ∈ edgeVerts R₀
          · exact Or.inl (Or.inr hzR)
          · refine Or.inr ⟨?_, ?_⟩
            · intro hmem
              obtain ⟨e', he', hze'⟩ := mem_edgeVerts.mp hmem
              rcases Finset.mem_union.mp he' with h | h
              · exact hzF (mem_frontier_of_mem_edgeVerts hV₁.subset_processed Finset.Subset.rfl
                  (mem_edgeVerts.mpr ⟨e', h, hze'⟩) (hz.resolve_left hzF))
              · exact hzR (mem_edgeVerts.mpr ⟨e', h, hze'⟩)
            · intro hmem
              obtain ⟨e', he', hze'⟩ := mem_edgeVerts.mp hmem
              rcases Finset.mem_union.mp he' with h | h
              · exact hzF (mem_frontier_of_mem_edgeVerts hV₂.subset_processed Finset.Subset.rfl
                  (mem_edgeVerts.mpr ⟨e', h, hze'⟩) (hz.resolve_left hzF))
              · exact hzR (mem_edgeVerts.mpr ⟨e', h, hze'⟩)
      rcases hsub_or a ha with ha' | ⟨ha1, ha2⟩
      · rcases hsub_or b' hb' with hb'' | ⟨hb1, hb2⟩
        · exact ⟨sameComp_union_transfer hV₁.subset_processed hR₀
              (fun f₁ hf₁ f₂ hf₂ h => (hEq.sameComp_iff f₁ hf₁ f₂ hf₂).mp h) ha' hb'',
            sameComp_union_transfer hV₂.subset_processed hR₀
              (fun f₁ hf₁ f₂ hf₂ h => (hEq.sameComp_iff f₁ hf₁ f₂ hf₂).mpr h) ha' hb''⟩
        · constructor
          · intro hr; rw [(sameComp_eq_of_not_mem_edgeVerts hb1).mp (sameComp_symm hr)]
            exact sameComp_refl _ _
          · intro hr; rw [(sameComp_eq_of_not_mem_edgeVerts hb2).mp (sameComp_symm hr)]
            exact sameComp_refl _ _
      · rw [sameComp_eq_of_not_mem_edgeVerts ha1, sameComp_eq_of_not_mem_edgeVerts ha2]
  have he_not1 : e ∉ S₁ := fun h => mem_edges_not_mem_processed hinj hi (hV₁.subset_processed h)
  have he_not2 : e ∉ S₂ := fun h => mem_edges_not_mem_processed hinj hi (hV₂.subset_processed h)
  have huU : u ∈ edgeVerts (unprocessedEdges edges i) :=
    mem_edgeVerts.mpr ⟨e, by
      rw [unprocessedEdges_eq_insert_succ edges hi]; exact Finset.mem_insert_self _ _,
      by rw [huv]; simp⟩
  have hvU : v ∈ edgeVerts (unprocessedEdges edges i) :=
    mem_edgeVerts.mpr ⟨e, by
      rw [unprocessedEdges_eq_insert_succ edges hi]; exact Finset.mem_insert_self _ _,
      by rw [huv]; simp⟩
  refine ⟨fun f₁ hf₁ f₂ hf₂ => hsame_step f₁ f₂ (hF1_sub f₁ hf₁) (hF1_sub f₂ hf₂), ?_, ?_⟩
  · -- `terminalCount_pos_iff` on `frontier edges (i + 1)`
    have hdir : ∀ {A B : Finset (Sym2 V)},
        LocallyValid edges T i A → LocallyValid edges T i B →
        FrontierEquiv edges T i A B →
        (∀ x y, (x ∈ frontier edges i ∨ x ∈ edgeVerts (unprocessedEdges edges i)) →
          (y ∈ frontier edges i ∨ y ∈ edgeVerts (unprocessedEdges edges i)) →
          SameComp (stepEdge edges hi A b) x y → SameComp (stepEdge edges hi B b) x y) →
        ∀ f ∈ frontier edges (i + 1),
          0 < terminalCount T (stepEdge edges hi A b) f →
          0 < terminalCount T (stepEdge edges hi B b) f := by
      intro A B hVA hVB hEqAB hsameAB f hf hpos
      obtain ⟨t, ht, hft⟩ := terminalCount_pos_iff.mp hpos
      by_cases hproc : ∃ e' ∈ processedEdges edges i, t ∈ e'
      · obtain ⟨f₀, hf₀, htf₀⟩ := hVA.past_terminals_reach_frontier t ht hproc
        have hposB : 0 < terminalCount T B f₀ :=
          (hEqAB.terminalCount_pos_iff f₀ hf₀).mp
            (terminalCount_pos_iff.mpr ⟨t, ht, sameComp_symm htf₀⟩)
        obtain ⟨t', ht', hf₀t'⟩ := terminalCount_pos_iff.mp hposB
        have hff₀A : SameComp (stepEdge edges hi A b) f f₀ :=
          sameComp_trans hft (sameComp_mono (by simp only [stepEdge]; split_ifs <;> simp) htf₀)
        have hff₀B : SameComp (stepEdge edges hi B b) f f₀ :=
          hsameAB f f₀ (hF1_sub f hf) (Or.inl hf₀) hff₀A
        exact terminalCount_pos_iff.mpr ⟨t', ht',
          sameComp_trans hff₀B (sameComp_mono (by simp only [stepEdge]; split_ifs <;> simp) hf₀t')⟩
      · by_cases hte : t ∈ e
        · have htU : t ∈ edgeVerts (unprocessedEdges edges i) :=
            mem_edgeVerts.mpr ⟨e, by
              rw [unprocessedEdges_eq_insert_succ edges hi]; exact Finset.mem_insert_self _ _, hte⟩
          exact terminalCount_pos_iff.mpr ⟨t, ht, hsameAB f t (hF1_sub f hf) (Or.inr htU) hft⟩
        · have htnotA : t ∉ edgeVerts (stepEdge edges hi A b) := by
            intro h
            obtain ⟨e', he', hte'⟩ := mem_edgeVerts.mp h
            simp only [stepEdge] at he'
            split_ifs at he' with hb
            · rcases Finset.mem_insert.mp he' with rfl | hA
              · exact hte hte'
              · exact hproc ⟨e', hVA.subset_processed hA, hte'⟩
            · exact hproc ⟨e', hVA.subset_processed he', hte'⟩
          have hft_eq : f = t :=
            ((sameComp_eq_of_not_mem_edgeVerts htnotA).mp (sameComp_symm hft)).symm
          subst hft_eq
          exact terminalCount_pos_iff.mpr ⟨f, ht, sameComp_refl _ _⟩
    intro f hf
    exact ⟨hdir hV₁ hV₂ hEq (fun x y hx hy h => (hsame_step x y hx hy).mp h) f hf,
      hdir hV₂ hV₁ (frontierEquiv_symm hEq) (fun x y hx hy h => (hsame_step x y hx hy).mpr h) f hf⟩
  · -- `presentDeg_eq` on `frontier edges (i + 1)`
    intro f hf
    simp only [stepEdge]
    split_ifs
    · change incidentCount (insert e S₁) f = incidentCount (insert e S₂) f
      rw [incidentCount_insert he_not1, incidentCount_insert he_not2]
      have hdeq := hdeg_ext f (hF1_sub f hf)
      change incidentCount S₁ f = incidentCount S₂ f at hdeq
      rw [hdeq]
    · exact hdeg_ext f (hF1_sub f hf)

/-- `LocallyValid` at step `i + 1` is invariant under `FrontierEquiv` at step `i`. -/
private lemma locallyValid_step_iff {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges)
    {T : Finset V} {i : ℕ} (hi : i < m) {S₁ S₂ : Finset (Sym2 V)}
    (hV₁ : LocallyValid edges T i S₁) (hV₂ : LocallyValid edges T i S₂)
    (hEq : FrontierEquiv edges T i S₁ S₂) (b : Bool) :
    LocallyValid edges T (i + 1) (stepEdge edges hi S₁ b) ↔
      LocallyValid edges T (i + 1) (stepEdge edges hi S₂ b) := by
  have hdir : ∀ {A B : Finset (Sym2 V)},
      LocallyValid edges T i A → LocallyValid edges T i B →
      FrontierEquiv edges T i A B →
      LocallyValid edges T (i + 1) (stepEdge edges hi A b) →
      LocallyValid edges T (i + 1) (stepEdge edges hi B b) := by
    intro A B hVA hVB hEqAB hLVA
    let e := edges ⟨i, hi⟩
    let u := e.out.1
    let v := e.out.2
    have huv : e = s(u, v) := (sym2_out_eq e).symm
    have ⟨hsame_ext, hdeg_ext, htc_ext⟩ :=
      frontierEquiv_extended hVA.subset_processed hVB.subset_processed hEqAB
    have huU : u ∈ edgeVerts (unprocessedEdges edges i) :=
      mem_edgeVerts.mpr ⟨e, by
        rw [unprocessedEdges_eq_insert_succ edges hi]; exact Finset.mem_insert_self _ _,
        by rw [huv]; simp⟩
    have hvU : v ∈ edgeVerts (unprocessedEdges edges i) :=
      mem_edgeVerts.mpr ⟨e, by
        rw [unprocessedEdges_eq_insert_succ edges hi]; exact Finset.mem_insert_self _ _,
        by rw [huv]; simp⟩
    have hR₀ : (if b then ({e} : Finset (Sym2 V)) else ∅) ⊆ unprocessedEdges edges i := by
      intro e' he'; split_ifs at he'
      · rw [Finset.mem_singleton.mp he', unprocessedEdges_eq_insert_succ edges hi]
        exact Finset.mem_insert_self _ _
      · exact absurd he' (Finset.notMem_empty _)
    have hstepA : stepEdge edges hi A b = A ∪ (if b then {e} else ∅) := by
      simp only [stepEdge, e]; split_ifs <;> simp
    have hstepB : stepEdge edges hi B b = B ∪ (if b then {e} else ∅) := by
      simp only [stepEdge, e]; split_ifs <;> simp
    have hF1_sub : ∀ f ∈ frontier edges (i + 1),
        f ∈ frontier edges i ∨ f ∈ edgeVerts (unprocessedEdges edges i) := fun f hf => by
      obtain ⟨_, ⟨e₂, he₂, hfe₂⟩⟩ := mem_frontier_iff.mp hf
      refine Or.inr (mem_edgeVerts.mpr ⟨e₂, ?_, hfe₂⟩)
      rw [unprocessedEdges_eq_insert_succ edges hi]
      exact Finset.mem_insert_of_mem he₂
    have hsame_ab : ∀ x y,
        (x ∈ frontier edges i ∨ x ∈ edgeVerts (unprocessedEdges edges i)) →
        (y ∈ frontier edges i ∨ y ∈ edgeVerts (unprocessedEdges edges i)) →
        SameComp (stepEdge edges hi A b) x y → SameComp (stepEdge edges hi B b) x y := by
      intro x y hx hy hxy
      cases b
      · simpa [stepEdge] using (hsame_ext x y hx hy).mp hxy
      · rw [hstepA] at hxy; rw [hstepB]
        by_cases hxF : x ∈ frontier edges i ∨ x ∈ edgeVerts ({e} : Finset (Sym2 V))
        · by_cases hyF : y ∈ frontier edges i ∨ y ∈ edgeVerts ({e} : Finset (Sym2 V))
          · exact sameComp_union_transfer hVA.subset_processed (by simpa using hR₀)
              (fun f₁ hf₁ f₂ hf₂ h => (hEqAB.sameComp_iff f₁ hf₁ f₂ hf₂).mp h) hxF hyF hxy
          · push Not at hyF
            have hynot : y ∉ edgeVerts (A ∪ {e}) := by
              intro h
              obtain ⟨e', he', hye'⟩ := mem_edgeVerts.mp h
              rcases Finset.mem_union.mp he' with hA | he0
              · exact hyF.1 (mem_frontier_of_mem_edgeVerts hVA.subset_processed Finset.Subset.rfl
                  (mem_edgeVerts.mpr ⟨e', hA, hye'⟩) (hy.resolve_left hyF.1))
              · exact hyF.2 (mem_edgeVerts.mpr ⟨e', he0, hye'⟩)
            rw [(sameComp_eq_of_not_mem_edgeVerts hynot).mp (sameComp_symm hxy)]
            exact sameComp_refl _ _
        · push Not at hxF
          have hxnot : x ∉ edgeVerts (A ∪ {e}) := by
            intro h
            obtain ⟨e', he', hxe'⟩ := mem_edgeVerts.mp h
            rcases Finset.mem_union.mp he' with hA | he0
            · exact hxF.1 (mem_frontier_of_mem_edgeVerts hVA.subset_processed Finset.Subset.rfl
                (mem_edgeVerts.mpr ⟨e', hA, hxe'⟩) (hx.resolve_left hxF.1))
            · exact hxF.2 (mem_edgeVerts.mpr ⟨e', he0, hxe'⟩)
          rw [(sameComp_eq_of_not_mem_edgeVerts hxnot).mp hxy]
          exact sameComp_refl _ _
    have he_notA : e ∉ A := fun h => mem_edges_not_mem_processed hinj hi (hVA.subset_processed h)
    have he_notB : e ∉ B := fun h => mem_edges_not_mem_processed hinj hi (hVB.subset_processed h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `subset_processed`
      intro e' he'
      rw [processedEdges_succ edges hi]
      simp only [stepEdge] at he'
      split_ifs at he'
      · rcases Finset.mem_insert.mp he' with rfl | hB
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hVB.subset_processed hB)
      · exact Finset.mem_insert_of_mem (hVB.subset_processed he')
    · -- `acyclic`
      rw [hstepB]
      exact isAcyclic_union_of_frontierEquiv hinj hVA.subset_processed hVB.subset_processed hR₀
        hVB.acyclic hEqAB (hstepA ▸ hLVA.acyclic)
    · -- `no_past_nonterminal_leaf`
      intro w hwF1 hwT
      by_cases hwe : w ∈ e
      · have hwU : w ∈ edgeVerts (unprocessedEdges edges i) :=
          mem_edgeVerts.mpr ⟨e, by
            rw [unprocessedEdges_eq_insert_succ edges hi]; exact Finset.mem_insert_self _ _, hwe⟩
        have hdeq :
            presentDeg (stepEdge edges hi B b) w = presentDeg (stepEdge edges hi A b) w := by
          simp only [stepEdge]
          split_ifs
          · change incidentCount (insert e B) w = incidentCount (insert e A) w
            rw [incidentCount_insert he_notB, incidentCount_insert he_notA]
            have h1 := hdeg_ext w (Or.inr hwU)
            change incidentCount A w = incidentCount B w at h1
            omega
          · exact (hdeg_ext w (Or.inr hwU)).symm
        rw [hdeq]
        exact hLVA.no_past_nonterminal_leaf w hwF1 hwT
      · have hwF0 : w ∉ frontier edges i := by
          intro hw0
          obtain ⟨⟨e₁, he₁, hwe₁⟩, ⟨e₂, he₂, hwe₂⟩⟩ := mem_frontier_iff.mp hw0
          rw [unprocessedEdges_eq_insert_succ edges hi, Finset.mem_insert] at he₂
          rcases he₂ with rfl | he₂
          · exact hwe hwe₂
          · refine hwF1 (mem_frontier_iff.mpr ⟨⟨e₁, ?_, hwe₁⟩, ⟨e₂, he₂, hwe₂⟩⟩)
            rw [processedEdges_succ edges hi]
            exact Finset.mem_insert_of_mem he₁
        have hdeg_eq : presentDeg (stepEdge edges hi B b) w = presentDeg B w := by
          simp only [stepEdge]
          split_ifs
          · change incidentCount (insert e B) w = incidentCount B w
            simp [incidentCount_insert he_notB, hwe]
          · rfl
        rw [hdeg_eq]
        exact hVB.no_past_nonterminal_leaf w hwF0 hwT
    · -- `past_terminals_reach_frontier`
      intro t ht hproc1
      by_cases hproc0 : ∃ e' ∈ processedEdges edges i, t ∈ e'
      · obtain ⟨f₀, hf₀, htf₀⟩ := hVB.past_terminals_reach_frontier t ht hproc0
        have hposA : 0 < terminalCount T A f₀ :=
          (hEqAB.terminalCount_pos_iff f₀ hf₀).mpr
            (terminalCount_pos_iff.mpr ⟨t, ht, sameComp_symm htf₀⟩)
        obtain ⟨t', ht', hf₀t'⟩ := terminalCount_pos_iff.mp hposA
        have ht'proc : ∃ e' ∈ processedEdges edges (i + 1), t' ∈ e' := by
          by_cases hteq : t' = f₀
          · subst hteq
            obtain ⟨e₁, he₁, hf₀e₁⟩ := (mem_frontier_iff.mp hf₀).1
            exact ⟨e₁, by
              rw [processedEdges_succ edges hi]; exact Finset.mem_insert_of_mem he₁, hf₀e₁⟩
          · obtain ⟨e₁, he₁, ht'e₁⟩ :=
              incidentCount_pos_iff.mp (presentDeg_pos_of_sameComp_ne hf₀t' (Ne.symm hteq)).2
            exact ⟨e₁, by
              rw [processedEdges_succ edges hi]
              exact Finset.mem_insert_of_mem (hVA.subset_processed he₁), ht'e₁⟩
        obtain ⟨f₁, hf₁, ht'f₁⟩ := hLVA.past_terminals_reach_frontier t' ht' ht'proc
        have hf₀f₁A : SameComp (stepEdge edges hi A b) f₀ f₁ :=
          sameComp_trans (sameComp_mono (by simp only [stepEdge]; split_ifs <;> simp) hf₀t') ht'f₁
        have hf₀f₁B : SameComp (stepEdge edges hi B b) f₀ f₁ :=
          hsame_ab f₀ f₁ (Or.inl hf₀) (hF1_sub f₁ hf₁) hf₀f₁A
        exact ⟨f₁, hf₁, sameComp_trans
          (sameComp_mono (by simp only [stepEdge]; split_ifs <;> simp) htf₀) hf₀f₁B⟩
      · obtain ⟨e', he', hte'⟩ := hproc1
        rw [processedEdges_succ edges hi, Finset.mem_insert] at he'
        have hte : t ∈ e :=
          he'.elim (fun h => by simpa [e, ← h] using hte') fun h => absurd ⟨e', h, hte'⟩ hproc0
        have htU : t ∈ edgeVerts (unprocessedEdges edges i) :=
          mem_edgeVerts.mpr ⟨e, by
            rw [unprocessedEdges_eq_insert_succ edges hi]; exact Finset.mem_insert_self _ _, hte⟩
        obtain ⟨f₁, hf₁, htf₁A⟩ := hLVA.past_terminals_reach_frontier t ht
          ⟨e, by rw [processedEdges_succ edges hi]; exact Finset.mem_insert_self _ _, hte⟩
        exact ⟨f₁, hf₁, hsame_ab t f₁ (Or.inr htU) (hF1_sub f₁ hf₁) htf₁A⟩
    · -- `edges_reach_frontier`
      intro e' he'
      simp only [stepEdge] at he'
      split_ifs at he' with hb
      · rcases Finset.mem_insert.mp he' with rfl | hB
        · have heA : e ∈ stepEdge edges hi A true := by simp [stepEdge, e]
          obtain ⟨f₁, hf₁, huf₁A⟩ := hLVA.edges_reach_frontier e (by simpa [hb] using heA)
          refine ⟨f₁, hf₁, fun z hz => ?_⟩
          have hzU : z ∈ edgeVerts (unprocessedEdges edges i) :=
            mem_edgeVerts.mpr ⟨e, by
              rw [unprocessedEdges_eq_insert_succ edges hi]; exact Finset.mem_insert_self _ _, hz⟩
          exact hsame_ab z f₁ (Or.inr hzU) (hF1_sub f₁ hf₁) (by simpa [hb] using huf₁A z hz)
        · obtain ⟨f₀, hf₀, hwf₀⟩ := hVB.edges_reach_frontier e' hB
          have hdegB : 0 < presentDeg B f₀ := by
            obtain ⟨z, hz⟩ : ∃ z, z ∈ e' := ⟨e'.out.1, sym2_out_fst_mem e'⟩
            exact presentDeg_pos_of_mem_edgeVerts_sameComp
              (mem_edgeVerts.mpr ⟨e', hB, hz⟩) (hwf₀ z hz)
          have hdegA : 0 < presentDeg A f₀ := by rwa [hEqAB.presentDeg_eq f₀ hf₀]
          obtain ⟨eA, heA, hf₀eA⟩ := incidentCount_pos_iff.mp hdegA
          obtain ⟨f₁, hf₁, hA_reach⟩ := hLVA.edges_reach_frontier eA
            (by simp only [stepEdge, hb, ↓reduceIte]; exact Finset.mem_insert_of_mem heA)
          have hf₀f₁B := hsame_ab f₀ f₁ (Or.inl hf₀) (hF1_sub f₁ hf₁) (hA_reach f₀ hf₀eA)
          exact ⟨f₁, hf₁, fun z hz => sameComp_trans
            (sameComp_mono (by simp [stepEdge, hb]) (hwf₀ z hz)) hf₀f₁B⟩
      · obtain ⟨f₀, hf₀, hwf₀⟩ := hVB.edges_reach_frontier e' he'
        have hdegB : 0 < presentDeg B f₀ := by
          obtain ⟨z, hz⟩ : ∃ z, z ∈ e' := ⟨e'.out.1, sym2_out_fst_mem e'⟩
          exact presentDeg_pos_of_mem_edgeVerts_sameComp
            (mem_edgeVerts.mpr ⟨e', he', hz⟩) (hwf₀ z hz)
        have hdegA : 0 < presentDeg A f₀ := by rwa [hEqAB.presentDeg_eq f₀ hf₀]
        obtain ⟨eA, heA, hf₀eA⟩ := incidentCount_pos_iff.mp hdegA
        obtain ⟨f₁, hf₁, hA_reach⟩ := hLVA.edges_reach_frontier eA
          (by simp only [stepEdge, hb, Bool.false_eq_true, ↓reduceIte]; exact heA)
        have hf₀f₁B := hsame_ab f₀ f₁ (Or.inl hf₀) (hF1_sub f₁ hf₁) (hA_reach f₀ hf₀eA)
        exact ⟨f₁, hf₁, fun z hz => sameComp_trans
          (sameComp_mono (by simp [stepEdge, hb]) (hwf₀ z hz)) hf₀f₁B⟩
    · -- `not_complete`
      intro w
      have hle : terminalCount T (stepEdge edges hi B b) w ≤ T.card := terminalCount_le_card
      suffices hne : terminalCount T (stepEdge edges hi B b) w ≠ T.card by omega
      intro heq
      have hallB : ∀ t ∈ T, SameComp (stepEdge edges hi B b) w t := terminalCount_eq_card_iff.mp heq
      cases b
      · have := terminalCount_eq_card_iff.mpr hallB
        have hlt := hVB.not_complete w
        simp only [stepEdge, Bool.false_eq_true, ↓reduceIte] at this
        omega
      · -- Since `B` wasn't complete, some two terminals must be connected via `e`, so `u` connects
        -- all terminals in `stepEdge A true`, contradicting `hLVA.not_complete u`!
        have hnotB : ¬ ∀ t ∈ T, SameComp B w t := fun h => by
          have := terminalCount_eq_card_iff.mpr h; have := hVB.not_complete w; omega
        push Not at hnotB
        obtain ⟨t₀, ht₀, hnot_wt0⟩ := hnotB
        have hwt0 : SameComp (insert e B) w t₀ := by simpa [stepEdge] using hallB t₀ ht₀
        -- Any walk from `w` to `t₀` in `insert e B` that isn't in `B` must pass through `u` or `v`.
        have hwu : SameComp (insert e B) u t₀ := by
          obtain ⟨p⟩ := sameComp_iff.mp hwt0
          have hpass : ∀ {x y : V},
              (SimpleGraph.fromEdgeSet ((insert e B : Finset (Sym2 V)) : Set (Sym2 V))).Walk x y →
              ¬ SameComp B x y → SameComp (insert e B) u y := by
            intro x y p
            induction p with
            | @nil z => intro h; exact absurd (sameComp_refl B z) h
            | @cons x' c _ hadj q ih =>
              intro hnot
              have hmem := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hadj).1
              rcases Finset.mem_insert.mp hmem with hEq' | hB'
              · have hc_in : c ∈ s(u, v) := huv ▸ hEq' ▸ by simp
                rcases Sym2.mem_iff.mp hc_in with rfl | rfl
                · exact sameComp_iff.mpr ⟨q⟩
                · exact sameComp_trans
                    (sameComp_of_mem_edge (huv ▸ Finset.mem_insert_self e B))
                    (sameComp_iff.mpr ⟨q⟩)
              · exact ih fun hcb => hnot (sameComp_trans (sameComp_of_mem_edge hB') hcb)
          exact hpass p hnot_wt0
        have hall_uB : ∀ t ∈ T, SameComp (stepEdge edges hi B true) u t := fun t ht =>
          sameComp_trans hwu (sameComp_trans (sameComp_symm (hallB t₀ ht₀)) (hallB t ht))
        have hall_uA : ∀ t ∈ T, SameComp (stepEdge edges hi A true) u t := by
          intro t ht
          by_cases hproc0 : ∃ e' ∈ processedEdges edges i, t ∈ e'
          · obtain ⟨f₀, hf₀, htf₀⟩ := hVA.past_terminals_reach_frontier t ht hproc0
            have hposB : 0 < terminalCount T B f₀ :=
              (hEqAB.terminalCount_pos_iff f₀ hf₀).mp
                (terminalCount_pos_iff.mpr ⟨t, ht, sameComp_symm htf₀⟩)
            obtain ⟨t', ht', hf₀t'⟩ := terminalCount_pos_iff.mp hposB
            have huf₀B : SameComp (stepEdge edges hi B true) u f₀ :=
              sameComp_trans (hall_uB t' ht')
                (sameComp_symm (sameComp_mono (by simp [stepEdge]) hf₀t'))
            have huf₀A : SameComp (stepEdge edges hi A true) u f₀ := by
              rw [hstepA]
              have hB' : SameComp (B ∪ {e}) u f₀ := by simpa [hstepB] using huf₀B
              exact sameComp_union_transfer hVB.subset_processed (by simpa using hR₀)
                (fun f₁ hf₁ f₂ hf₂ h => (hEqAB.sameComp_iff f₁ hf₁ f₂ hf₂).mpr h)
                (Or.inr (mem_edgeVerts.mpr ⟨e, Finset.mem_singleton_self e, by rw [huv]; simp⟩))
                (Or.inl hf₀) hB'
            exact sameComp_trans huf₀A (sameComp_symm (sameComp_mono (by simp [stepEdge]) htf₀))
          · by_cases hte : t ∈ e
            · rw [huv] at hte
              rcases Sym2.mem_iff.mp hte with rfl | rfl
              · exact sameComp_refl _ _
              · exact sameComp_of_mem_edge (by simp [stepEdge, ← huv, e])
            · have htnotB : t ∉ edgeVerts (stepEdge edges hi B true) := by
                intro h
                obtain ⟨e', he', hte'⟩ := mem_edgeVerts.mp h
                simp only [stepEdge, ↓reduceIte] at he'
                rcases Finset.mem_insert.mp he' with rfl | hB
                · exact hte hte'
                · exact hproc0 ⟨e', hVB.subset_processed hB, hte'⟩
              have hut : u = t := ((sameComp_eq_of_not_mem_edgeVerts htnotB).mp
                (sameComp_symm (hall_uB t ht))).symm
              subst hut; exact sameComp_refl _ _
        have := terminalCount_eq_card_iff.mpr hall_uA
        have hlt := hLVA.not_complete u
        omega
  exact ⟨hdir hV₁ hV₂ hEq, hdir hV₂ hV₁ (frontierEquiv_symm hEq)⟩

/-- Any strict prefix of a minimal Steiner tree (with nonempty unprocessed suffix `R`) is
`LocallyValid` at step `i`. -/
private lemma locallyValid_of_extension {G : SimpleGraph V} {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) {T : Finset V} (hT : 2 ≤ T.card) {i : ℕ}
    {S R : Finset (Sym2 V)}
    (hS : S ⊆ processedEdges edges i) (hR : R ⊆ unprocessedEdges edges i)
    (hRne : R.Nonempty) (hM : IsMinimalSteinerTree G T (S ∪ R)) :
    LocallyValid edges T i S := by
  have hdisj : Disjoint S R :=
    (disjoint_processedEdges_unprocessedEdges hinj i).mono hS hR
  have hAcSR : (SimpleGraph.fromEdgeSet ((S ∪ R : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic :=
    (isAcyclic_fromEdgeSet_iff_induce_treeVerts T hM.isSteinerTree.subset_edgeSet).mpr
      hM.isSteinerTree.isTree.isAcyclic
  have hreach_F : ∀ a ∈ treeVerts T (S ∪ R), (∃ e ∈ processedEdges edges i, a ∈ e) →
      ∃ f ∈ frontier edges i, SameComp S a f := by
    intro a ha hproc
    by_cases haR : a ∈ edgeVerts R
    · obtain ⟨e₁, he₁, hae₁⟩ := hproc
      obtain ⟨e₂, he₂, hae₂⟩ := mem_edgeVerts.mp haR
      exact ⟨a, mem_frontier_iff.mpr ⟨⟨e₁, he₁, hae₁⟩, ⟨e₂, hR he₂, hae₂⟩⟩, sameComp_refl S a⟩
    · obtain ⟨e₀, he₀R⟩ := hRne
      let x₀ := e₀.out.1
      have hx₀R : x₀ ∈ edgeVerts R := mem_edgeVerts.mpr ⟨e₀, he₀R, sym2_out_fst_mem e₀⟩
      have hx₀_in : x₀ ∈ treeVerts T (S ∪ R) :=
        mem_treeVerts_of_mem_edge (Finset.mem_union_right S he₀R) (sym2_out_fst_mem e₀)
      obtain ⟨w⟩ := sameComp_iff.mp (induce_treeVerts_reachable_iff.mp
        (hM.isSteinerTree.isTree.connected ⟨a, ha⟩ ⟨x₀, hx₀_in⟩))
      have hfirst : ∀ {x y : V}
          (p : (SimpleGraph.fromEdgeSet ((S ∪ R : Finset (Sym2 V)) : Set (Sym2 V))).Walk x y),
          x ∉ edgeVerts R → y ∈ edgeVerts R → ∃ f ∈ frontier edges i, SameComp S x f := by
        intro x y p
        induction p with
        | nil => intro h1 h2; exact absurd h2 h1
        | @cons x' c _ hadj q ih =>
          intro hxnot hyR
          have hmem := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hadj).1
          have hS' : s(x', c) ∈ S := by
            rcases Finset.mem_union.mp hmem with h | h
            · exact h
            · exact absurd (mem_edgeVerts.mpr ⟨s(x', c), h, by simp⟩) hxnot
          by_cases hcR : c ∈ edgeVerts R
          · exact ⟨c, mem_frontier_of_mem_edgeVerts hS hR
              (mem_edgeVerts.mpr ⟨s(x', c), hS', by simp⟩) hcR, sameComp_of_mem_edge hS'⟩
          · obtain ⟨f, hf, hcf⟩ := ih hcR hyR
            exact ⟨f, hf, sameComp_trans (sameComp_of_mem_edge hS') hcf⟩
      exact hfirst w haR hx₀R
  refine ⟨hS, ?_, ?_, ?_, ?_, ?_⟩
  · -- `acyclic`
    intro v c hc
    have hle := SimpleGraph.fromEdgeSet_mono
      (Finset.coe_subset.mpr (Finset.subset_union_left (s₁ := S) (s₂ := R)))
    have hall : ∀ e ∈ c.edges,
        e ∈ (SimpleGraph.fromEdgeSet ((S ∪ R : Finset (Sym2 V)) : Set (Sym2 V))).edgeSet :=
      fun e he => SimpleGraph.edgeSet_mono hle (c.edges_subset_edgeSet he)
    exact hAcSR (c.transfer _ hall) (hc.transfer hall)
  · -- `no_past_nonterminal_leaf`
    intro v hvF hvT hdeg1
    have hR0 : incidentCount R v = 0 := by
      by_contra hpos
      exact hvF (mem_frontier_of_mem_edgeVerts hS hR
        (mem_edgeVerts_of_presentDeg_pos (by omega : 0 < presentDeg S v))
        (mem_edgeVerts_of_presentDeg_pos (Nat.pos_of_ne_zero hpos)))
    have h1 : incidentCount (S ∪ R) v = 1 := by
      rw [incidentCount_union hdisj, hR0]; exact hdeg1
    exact hvT ((isMinimalSteinerTree_iff_leaves_subset_terminals hT hM.isSteinerTree).mp hM v h1)
  · -- `past_terminals_reach_frontier`
    intro t ht hproc
    exact hreach_F t (mem_treeVerts_of_mem_terminals ht) hproc
  · -- `edges_reach_frontier`
    intro e heS
    let a := e.out.1
    have hae : a ∈ e := sym2_out_fst_mem e
    obtain ⟨f, hf, haf⟩ := hreach_F a
      (mem_treeVerts_of_mem_edge (Finset.mem_union_left R heS) hae) ⟨e, hS heS, hae⟩
    refine ⟨f, hf, fun u hu => ?_⟩
    have hua : SameComp S u a := by
      have : s(u, a) = e ∨ u = a := by
        have heq := sym2_out_eq e
        rw [← heq] at hu
        rcases Sym2.mem_iff.mp hu with hua' | hub'
        · exact Or.inr hua'
        · exact Or.inl (by rw [hub', Sym2.eq_swap]; exact heq)
      rcases this with h | hua_eq
      · exact sameComp_of_mem_edge (h ▸ heS)
      · rw [hua_eq]; exact sameComp_refl S a
    exact sameComp_trans hua haf
  · -- `not_complete`
    intro v
    have hle : terminalCount T S v ≤ T.card := terminalCount_le_card
    suffices hne : terminalCount T S v ≠ T.card by omega
    intro hcard
    have hall := terminalCount_eq_card_iff.mp hcard
    obtain ⟨e₀, he₀R⟩ := hRne
    induction e₀ using Sym2.ind with
    | _ x y =>
      let H := SimpleGraph.fromEdgeSet ((S ∪ R : Finset (Sym2 V)) : Set (Sym2 V))
      let K := H.induce (treeVerts T (S ∪ R))
      have hx_in : x ∈ treeVerts T (S ∪ R) :=
        mem_treeVerts_of_mem_edge (Finset.mem_union_right S he₀R) (by simp)
      have hy_in : y ∈ treeVerts T (S ∪ R) :=
        mem_treeVerts_of_mem_edge (Finset.mem_union_right S he₀R) (by simp)
      have hxy : K.Adj ⟨x, hx_in⟩ ⟨y, hy_in⟩ :=
        (fromEdgeSet_adj_iff_of_subset hM.isSteinerTree.subset_edgeSet).mpr
          (Finset.mem_union_right S he₀R)
      let _ : Fintype (treeVerts T (S ∪ R)) := (finite_treeVerts T (S ∪ R)).fintype
      obtain ⟨lx, hlx_reach, hlx_deg⟩ := exists_leaf_in_bridge_side hM.isSteinerTree.isTree hxy
      obtain ⟨ly, hly_reach, hly_deg⟩ := exists_leaf_in_bridge_side hM.isSteinerTree.isTree hxy.symm
      have hleaves := (isMinimalSteinerTree_iff_leaves_subset_terminals hT hM.isSteinerTree).mp hM
      have hlxT : lx.1 ∈ T := hleaves lx.1 (by
        rw [← degree_induce_treeVerts_eq_incidentCount hM.isSteinerTree.subset_edgeSet lx]
        convert hlx_deg)
      have hlyT : ly.1 ∈ T := hleaves ly.1 (by
        rw [← degree_induce_treeVerts_eq_incidentCount hM.isSteinerTree.subset_edgeSet ly]
        convert hly_deg)
      have hS_reach : SameComp S lx.1 ly.1 :=
        sameComp_trans (sameComp_symm (hall lx.1 hlxT)) (hall ly.1 hlyT)
      obtain ⟨w⟩ := sameComp_iff.mp hS_reach
      have hle_del : SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) ≤ H.deleteEdges {s(x, y)} := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]
        exact ⟨⟨Finset.mem_union_left R hab.1, hab.2⟩,
          fun hEq => Finset.disjoint_left.mp hdisj hab.1 (hEq ▸ he₀R)⟩
      have hw_supp : ∀ z ∈ w.support, z ∈ treeVerts T (S ∪ R) := by
        have hstep : ∀ {p₁ p₂ : V}
            (p : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Walk p₁ p₂),
            p₁ ∈ treeVerts T (S ∪ R) → ∀ q ∈ p.support, q ∈ treeVerts T (S ∪ R) := by
          intro p₁ p₂ p hp₁ q hq
          induction p with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hq
            exact hq ▸ hp₁
          | @cons u' b' _ hab p' ih =>
            have he' := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hab).1
            rcases List.mem_cons.mp hq with rfl | hrest
            · exact hp₁
            · exact ih (mem_treeVerts_of_mem_edge (Finset.mem_union_left R he') (by simp)) hrest
        exact hstep w lx.2
      let wK : (K.deleteEdges {s(⟨x, hx_in⟩, ⟨y, hy_in⟩)}).Walk lx ly :=
        (w.induce (treeVerts T (S ∪ R)) hw_supp).map
          { toFun := id
            map_rel' := by
              intro a b hab
              have h1 := hle_del hab
              rw [SimpleGraph.deleteEdges_adj] at h1 ⊢
              exact ⟨h1.1, fun hEq => h1.2 (by simpa using congrArg (Sym2.map Subtype.val) hEq)⟩ }
      have hly_reach' : (K.deleteEdges {s(⟨x, hx_in⟩, ⟨y, hy_in⟩)}).Reachable ⟨y, hy_in⟩ ly := by
        simpa only [Sym2.eq_swap] using hly_reach
      have hbr : K.IsBridge s(⟨x, hx_in⟩, ⟨y, hy_in⟩) :=
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hM.isSteinerTree.isTree.isAcyclic) hxy
      exact SimpleGraph.isBridge_iff.mp hbr
        (hlx_reach.trans (SimpleGraph.Reachable.trans ⟨wK⟩ hly_reach'.symm))

/-- Recursive set of surviving reachable locally valid partial edge sets at layer `i` in
Algorithm 1 (`main.tex:681-715`). -/
private noncomputable def reachableStates (edges : Fin m → Sym2 V) (T : Finset V)
    (c : Sym2 V → ℕ) (θ : ℕ) : (i : ℕ) → Finset (Finset (Sym2 V))
  | 0 => {∅}
  | i + 1 => by
    classical
    if hi : i < m then
      let prev := reachableStates edges T c θ i
      let u := (edges ⟨i, hi⟩).out.1
      let v := (edges ⟨i, hi⟩).out.2
      let stepOf : Finset (Sym2 V) → Bool → Finset (Finset (Sym2 V)) := fun S b =>
        let cls := prev.filter (FrontierEquiv edges T i S)
        let mc := if h : cls.Nonempty then cls.inf' h (steinerCost c) else steinerCost c S
        let S' := stepEdge edges hi S b
        if repairedIsOneSink edges T c θ i S mc u v b then ∅
        else if isZeroSink edges T c θ i S mc u v b ∨ ¬ LocallyValid edges T (i + 1) S' then ∅
        else {S'}
      exact prev.biUnion fun S => stepOf S false ∪ stepOf S true
    else exact ∅

private lemma reachableStates_zero (edges : Fin m → Sym2 V) (T : Finset V)
    (c : Sym2 V → ℕ) (θ : ℕ) :
    reachableStates edges T c θ 0 = {∅} := rfl

private noncomputable def frontierClass (edges : Fin m → Sym2 V) (T : Finset V)
    (c : Sym2 V → ℕ) (θ : ℕ) (i : ℕ) (S : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) := by
  classical
  exact (reachableStates edges T c θ i).filter (FrontierEquiv edges T i S)

private noncomputable def layerClasses (edges : Fin m → Sym2 V) (T : Finset V)
    (c : Sym2 V → ℕ) (θ : ℕ) (i : ℕ) : Finset (Finset (Finset (Sym2 V))) := by
  classical
  exact (reachableStates edges T c θ i).image (frontierClass edges T c θ i)

private noncomputable def classMinCost (c : Sym2 V → ℕ) (C : Finset (Finset (Sym2 V))) : ℕ :=
  if h : C.Nonempty then C.inf' h (steinerCost c) else 0

private lemma reachableStates_locallyValid (edges : Fin m → Sym2 V) {T : Finset V} (hT : 2 ≤ T.card)
    (c : Sym2 V → ℕ) (θ : ℕ) :
    ∀ i S, S ∈ reachableStates edges T c θ i → LocallyValid edges T i S := by
  classical
  intro i
  cases i with
  | zero =>
    intro S hS
    rw [reachableStates_zero, Finset.mem_singleton] at hS
    subst hS
    refine ⟨by simp, by simp, fun v _ _ => by simp,
      fun _ _ ⟨_, he, _⟩ => by simp at he, fun _ he => by simp at he, fun v => ?_⟩
    have hsub : T.filter (SameComp ∅ v ·) ⊆ {v} := by
      intro t ht
      have hr := (Finset.mem_filter.mp ht).2
      have hnot : v ∉ edgeVerts (∅ : Finset (Sym2 V)) := by simp
      exact Finset.mem_singleton.mpr ((sameComp_eq_of_not_mem_edgeVerts hnot).mp hr).symm
    have hle : terminalCount T ∅ v ≤ 1 := by
      rw [terminalCount_eq_card_filter]
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  | succ i =>
    intro S' hS'
    unfold reachableStates at hS'
    split_ifs at hS' with hi
    · simp only [Finset.mem_biUnion, Finset.mem_union] at hS'
      obtain ⟨S, -, h | h⟩ := hS'
      · generalize hmc :
            (if hne : ((reachableStates edges T c θ i).filter (FrontierEquiv edges T i S)).Nonempty
             then ((reachableStates edges T c θ i).filter (FrontierEquiv edges T i S)).inf' hne
               (steinerCost c)
             else steinerCost c S) = mc at h
        split_ifs at h with h1 h2
        · exact absurd h (Finset.notMem_empty _)
        · exact absurd h (Finset.notMem_empty _)
        · rw [Finset.mem_singleton.mp h]
          exact not_not.mp (not_or.mp h2).2
      · generalize hmc :
            (if hne : ((reachableStates edges T c θ i).filter (FrontierEquiv edges T i S)).Nonempty
             then ((reachableStates edges T c θ i).filter (FrontierEquiv edges T i S)).inf' hne
               (steinerCost c)
             else steinerCost c S) = mc at h
        split_ifs at h with h1 h2
        · exact absurd h (Finset.notMem_empty _)
        · exact absurd h (Finset.notMem_empty _)
        · rw [Finset.mem_singleton.mp h]
          exact not_not.mp (not_or.mp h2).2
    · exact absurd hS' (Finset.notMem_empty _)

private lemma mem_frontierClass_self {edges : Fin m → Sym2 V} {T : Finset V} {c : Sym2 V → ℕ}
    {θ i : ℕ} {S : Finset (Sym2 V)} (hS : S ∈ reachableStates edges T c θ i) :
    S ∈ frontierClass edges T c θ i S := by
  classical
  unfold frontierClass
  exact Finset.mem_filter.mpr ⟨hS, frontierEquiv_refl edges T i S⟩

private lemma frontierClass_eq_of_equiv {edges : Fin m → Sym2 V} {T : Finset V} {c : Sym2 V → ℕ}
    {θ i : ℕ} {S₁ S₂ : Finset (Sym2 V)} (hEq : FrontierEquiv edges T i S₁ S₂) :
    frontierClass edges T c θ i S₁ = frontierClass edges T c θ i S₂ := by
  classical
  unfold frontierClass
  ext S
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ =>
    ⟨fun h => frontierEquiv_trans (frontierEquiv_symm hEq) h, fun h => frontierEquiv_trans hEq h⟩

omit [DecidableEq V] in
private lemma classMinCost_le_of_mem {c : Sym2 V → ℕ} {C : Finset (Finset (Sym2 V))}
    {S : Finset (Sym2 V)} (hS : S ∈ C) :
    classMinCost c C ≤ steinerCost c S := by
  unfold classMinCost
  have hne : C.Nonempty := ⟨S, hS⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (steinerCost c) hS

/-- Algorithm 1 (`main.tex:681-715`): frontier-based layered BDD construction merging nodes by
`FrontierEquiv` equivalence classes, tracking minimum prefix cost per class, routing
`repairedIsOneSink` transitions to `.oneSink`, and pruning `isZeroSink` / invalid states to
`.zeroSink`. -/
noncomputable def constructFrontierBDD (edges : Fin m → Sym2 V) (T : Finset V)
    (c : Sym2 V → ℕ) (θ : ℕ) : LayeredBDD m := by
  classical
  let L : Fin (m + 1) → Finset (Finset (Finset (Sym2 V))) :=
    fun i => layerClasses edges T c θ i.val
  let eFin : ∀ i : Fin (m + 1), L i ≃ Fin (L i).card := fun i => (L i).equivFin
  let stepTarget : (i : Fin m) → Fin (L i.castSucc).card → Bool → BDDTarget (L i.succ).card :=
    fun i idx b =>
      let C : Finset (Finset (Sym2 V)) := ((eFin i.castSucc).symm idx).1
      let hCmem : C ∈ L i.castSucc := ((eFin i.castSucc).symm idx).2
      let hCne : C.Nonempty := by
        obtain ⟨S, hS, hCeq⟩ := Finset.mem_image.mp hCmem
        exact ⟨S, hCeq ▸ mem_frontierClass_self hS⟩
      let S := Classical.choose hCne
      let u := (edges i).out.1
      let v := (edges i).out.2
      let mc := classMinCost c C
      let S' := stepEdge edges i.is_lt S b
      if repairedIsOneSink edges T c θ i.val S mc u v b then .oneSink
      else if h0 : isZeroSink edges T c θ i.val S mc u v b ∨
          ¬ LocallyValid edges T (i.val + 1) S' then .zeroSink
      else
        if hnext : frontierClass edges T c θ (i.val + 1) S' ∈ L i.succ then
          .node (eFin i.succ ⟨frontierClass edges T c θ (i.val + 1) S', hnext⟩)
        else .zeroSink
  exact
    { layerSize := fun i => (L i).card
      root_unique := by
        change (layerClasses edges T c θ 0).card = 1
        unfold layerClasses
        simp [reachableStates]
      zeroArc := fun i idx => stepTarget i idx false
      oneArc := fun i idx => stepTarget i idx true
      lastAccept := fun _ => false }

private lemma repairedIsOneSink_congr {G : SimpleGraph V} {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) (hedges : ∀ j, edges j ∈ G.edgeSet)
    {T : Finset V} (hT : 2 ≤ T.card) {c : Sym2 V → ℕ} {θ minCost : ℕ}
    {i : ℕ} (hi : i < m) {S₁ S₂ : Finset (Sym2 V)} {u v : V}
    (he : edges ⟨i, hi⟩ = s(u, v))
    (hV₁ : LocallyValid edges T i S₁) (hV₂ : LocallyValid edges T i S₂)
    (hEq : FrontierEquiv edges T i S₁ S₂) (b : Bool) :
    repairedIsOneSink edges T c θ i S₁ minCost u v b ↔
      repairedIsOneSink edges T c θ i S₂ minCost u v b := by
  cases b
  · simp [repairedIsOneSink_iff]
  · rw [repairedIsOneSink_iff_isMinimalSteinerTree_and_cost hinj hedges hT hi he hV₁,
      repairedIsOneSink_iff_isMinimalSteinerTree_and_cost hinj hedges hT hi he hV₂]
    have hR : ({s(u, v)} : Finset (Sym2 V)) ⊆ unprocessedEdges edges i := by
      intro e' he'
      rw [Finset.mem_singleton.mp he', unprocessedEdges_eq_insert_succ edges hi, he]
      exact Finset.mem_insert_self _ _
    have hm := mergeNode_equivalence hinj hedges hT hV₁ hV₂ hEq hR
    simpa [Finset.union_comm] using and_congr_left' hm

/-- Soundness of Algorithm 1 (`main.tex:681-715`): every Boolean assignment `x` accepted by
`constructFrontierBDD edges T c θ` defines a minimal Steiner tree `fullEdgeSet edges x`. -/
theorem constructFrontierBDD_sound {G : SimpleGraph V} {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) (hedges : ∀ j, edges j ∈ G.edgeSet)
    {T : Finset V} (hT : 2 ≤ T.card) (c : Sym2 V → ℕ) (θ : ℕ)
    (x : Fin m → Bool)
    (hacc : (constructFrontierBDD edges T c θ).eval x = true) :
    IsMinimalSteinerTree G T (fullEdgeSet edges x) := by
  classical
  let D := constructFrontierBDD edges T c θ
  let L : Fin (m + 1) → Finset (Finset (Finset (Sym2 V))) :=
    fun i => layerClasses edges T c θ i.val
  let eFin : ∀ i : Fin (m + 1), L i ≃ Fin (L i).card := fun i => (L i).equivFin
  suffices hinv : ∀ (i : ℕ) (hi : i ≤ m) (idx : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩)),
      D.evalFrom x i hi idx = true →
      LocallyValid edges T i (prefixEdgeSet edges x i) →
      (∀ S ∈ ((eFin ⟨i, Nat.lt_succ_of_le hi⟩).symm idx).1,
        FrontierEquiv edges T i (prefixEdgeSet edges x i) S) →
      IsMinimalSteinerTree G T (fullEdgeSet edges x) by
    have hLV0 : LocallyValid edges T 0 (prefixEdgeSet edges x 0) := by
      rw [prefixEdgeSet_zero]
      exact reachableStates_locallyValid edges hT c θ 0 ∅ (by simp [reachableStates_zero])
    refine hinv 0 (Nat.zero_le m) D.rootNode (LayeredBDD.eval_eq D x ▸ hacc) hLV0 fun S hS => ?_
    have hCmem := ((eFin 0).symm D.rootNode).2
    obtain ⟨S₀, hS₀, hCeq⟩ := Finset.mem_image.mp hCmem
    simp only [Fin.val_zero, reachableStates_zero, Finset.mem_singleton] at hS₀
    subst hS₀
    change S ∈ ((eFin 0).symm D.rootNode).1 at hS
    rw [← hCeq] at hS
    have hSe : S = ∅ := by
      have := (Finset.mem_filter.mp hS).1
      simpa only [Fin.val_zero, reachableStates_zero, Finset.mem_singleton] using this
    subst hSe
    rw [prefixEdgeSet_zero]
    exact frontierEquiv_refl edges T 0 ∅
  intro i hi
  induction hd : m - i generalizing i with
  | zero =>
    intro idx heval _ _
    have him : i = m := by omega
    subst i
    rw [LayeredBDD.evalFrom_last] at heval
    simp [D, constructFrontierBDD] at heval
  | succ d ih =>
    intro idx heval hLVx hEqx
    have hlt : i < m := by omega
    rw [LayeredBDD.evalFrom_step D x hlt idx] at heval
    let fi : Fin m := ⟨i, hlt⟩
    let C := ((eFin fi.castSucc).symm idx).1
    have hCmem : C ∈ L fi.castSucc := ((eFin fi.castSucc).symm idx).2
    have hCne : C.Nonempty := by
      obtain ⟨S₀, hS₀, hCeq⟩ := Finset.mem_image.mp hCmem
      exact ⟨S₀, hCeq ▸ mem_frontierClass_self hS₀⟩
    let S := Classical.choose hCne
    have hSC : S ∈ C := Classical.choose_spec hCne
    have hSreach : S ∈ reachableStates edges T c θ i := by
      obtain ⟨S₀, _, hCeq⟩ := Finset.mem_image.mp hCmem
      rw [← hCeq] at hSC
      exact (Finset.mem_filter.mp hSC).1
    have hLVS : LocallyValid edges T i S := reachableStates_locallyValid edges hT c θ i S hSreach
    have hEq_xS : FrontierEquiv edges T i (prefixEdgeSet edges x i) S := hEqx S hSC
    let u := (edges fi).out.1
    let v := (edges fi).out.2
    have huv : edges fi = s(u, v) := (sym2_out_eq (edges fi)).symm
    let mc := classMinCost c C
    let b := x fi
    have harc_def : D.arc fi idx b =
        (if repairedIsOneSink edges T c θ i S mc u v b then .oneSink
         else if isZeroSink edges T c θ i S mc u v b ∨
             ¬ LocallyValid edges T (i + 1) (stepEdge edges hlt S b) then .zeroSink
         else if hnext :
             frontierClass edges T c θ (i + 1) (stepEdge edges hlt S b) ∈ L fi.succ then
           .node (eFin fi.succ ⟨frontierClass edges T c θ (i + 1) (stepEdge edges hlt S b), hnext⟩)
         else .zeroSink) := by
      cases b <;> rfl
    rw [harc_def] at heval
    by_cases h1 : repairedIsOneSink edges T c θ i S mc u v b
    · -- `.oneSink`: `repairedIsOneSink` holds!
      simp only [h1, ↓reduceIte] at heval
      have hb : b = true := (repairedIsOneSink_iff.mp h1).1
      have hminS : IsMinimalSteinerTree G T (insert s(u, v) S) :=
        ((repairedIsOneSink_iff_isMinimalSteinerTree_and_cost hinj hedges hT hlt huv hLVS).mp
          (hb ▸ h1)).1
      have hminX : IsMinimalSteinerTree G T (insert s(u, v) (prefixEdgeSet edges x i)) := by
        have hR : ({s(u, v)} : Finset (Sym2 V)) ⊆ unprocessedEdges edges i := by
          intro e' he'
          rw [Finset.mem_singleton.mp he', unprocessedEdges_eq_insert_succ edges hlt, huv]
          exact Finset.mem_insert_self _ _
        have hm := mergeNode_equivalence hinj hedges hT hLVx hLVS hEq_xS hR
        simpa [Finset.union_comm] using hm.mpr (by simpa [Finset.union_comm] using hminS)
      have hfull : fullEdgeSet edges x = insert s(u, v) (prefixEdgeSet edges x i) := by
        have hxi : x ⟨i, hlt⟩ = true := hb
        rw [fullEdgeSet_eq_prefix_of_tailAllFalse heval, prefixEdgeSet_succ edges x hlt, huv]
        simp [hxi]
      rwa [hfull]
    · by_cases h0 : isZeroSink edges T c θ i S mc u v b ∨
          ¬ LocallyValid edges T (i + 1) (stepEdge edges hlt S b)
      · simp only [h1, h0, ↓reduceIte] at heval
        exact Bool.noConfusion heval
      · by_cases hnext : frontierClass edges T c θ (i + 1) (stepEdge edges hlt S b) ∈ L fi.succ
        · simp only [h1, h0, hnext, ↓reduceIte, ↓reduceDIte] at heval
          have hLV_S' : LocallyValid edges T (i + 1) (stepEdge edges hlt S b) :=
            not_not.mp (not_or.mp h0).2
          have hLV_x' : LocallyValid edges T (i + 1) (prefixEdgeSet edges x (i + 1)) := by
            rw [prefixEdgeSet_succ edges x hlt]
            exact (locallyValid_step_iff hinj hlt hLVx hLVS hEq_xS b).mpr hLV_S'
          have hEq_step : FrontierEquiv edges T (i + 1)
              (prefixEdgeSet edges x (i + 1)) (stepEdge edges hlt S b) := by
            rw [prefixEdgeSet_succ edges x hlt]
            exact frontierEquiv_step hinj hlt hLVx hLVS hEq_xS b
          refine ih (i + 1) hlt (by omega) _ heval hLV_x' fun S₁ hS₁ => ?_
          change S₁ ∈ ((eFin fi.succ).symm (eFin fi.succ ⟨_, hnext⟩)).1 at hS₁
          rw [Equiv.symm_apply_apply] at hS₁
          exact frontierEquiv_trans hEq_step (Finset.mem_filter.mp hS₁).2
        · simp only [h1, h0, hnext, ↓reduceIte, ↓reduceDIte] at heval
          exact Bool.noConfusion heval

/-- Completeness of Algorithm 1 (`main.tex:681-715`): every Boolean assignment `x` whose edge set
`fullEdgeSet edges x` is a cost-constrained minimal Steiner tree of cost `≤ θ` is accepted by
`constructFrontierBDD edges T c θ`. -/
theorem constructFrontierBDD_complete {G : SimpleGraph V} {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) (hedges : ∀ j, edges j ∈ G.edgeSet)
    {T : Finset V} (hT : 2 ≤ T.card) (c : Sym2 V → ℕ) (θ : ℕ)
    (x : Fin m → Bool)
    (hCM : IsCostConstrainedMinimalSteinerTree G T c θ (fullEdgeSet edges x)) :
    (constructFrontierBDD edges T c θ).eval x = true := by
  classical
  let D := constructFrontierBDD edges T c θ
  let L : Fin (m + 1) → Finset (Finset (Finset (Sym2 V))) :=
    fun i => layerClasses edges T c θ i.val
  let eFin : ∀ i : Fin (m + 1), L i ≃ Fin (L i).card := fun i => (L i).equivFin
  suffices hinv : ∀ (i : ℕ) (hi : i ≤ m),
      (hx_mem : prefixEdgeSet edges x i ∈ reachableStates edges T c θ i) →
      (suffixEdgeSet edges x i).Nonempty →
      D.evalFrom x i hi
        (eFin ⟨i, Nat.lt_succ_of_le hi⟩ ⟨frontierClass edges T c θ i (prefixEdgeSet edges x i),
          Finset.mem_image.mpr ⟨prefixEdgeSet edges x i, hx_mem, rfl⟩⟩) = true by
    have hne0 : (suffixEdgeSet edges x 0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hfull : fullEdgeSet edges x = ∅ := by
        rw [fullEdgeSet_eq_prefix_union_suffix edges x 0, prefixEdgeSet_zero, hemp,
          Finset.empty_union]
      have hLV0 := reachableStates_locallyValid edges hT c θ 0 ∅ (by simp [reachableStates])
      exact not_isOneSink_false (Finset.card_pos.mp (by omega)) hLV0
        (hfull ▸ hCM.isMinimalSteinerTree.isSteinerTree)
    have hmem0 : prefixEdgeSet edges x 0 ∈ reachableStates edges T c θ 0 := by
      simp [reachableStates_zero]
    have hidx0 : (eFin 0 ⟨frontierClass edges T c θ 0 (prefixEdgeSet edges x 0),
        Finset.mem_image.mpr ⟨prefixEdgeSet edges x 0, hmem0, rfl⟩⟩) = D.rootNode := by
      apply Fin.ext
      have hlt := (eFin 0 ⟨frontierClass edges T c θ 0 (prefixEdgeSet edges x 0),
        Finset.mem_image.mpr ⟨prefixEdgeSet edges x 0, hmem0, rfl⟩⟩).isLt
      have h1 : (L 0).card = 1 := D.root_unique
      change _ = 0
      omega
    rw [LayeredBDD.eval_eq, ← hidx0]
    exact hinv 0 (Nat.zero_le m) hmem0 hne0
  intro i hi
  induction hd : m - i generalizing i with
  | zero =>
    intro _ hne
    have him : i = m := by omega
    subst i
    obtain ⟨e, he⟩ := hne
    have := suffixEdgeSet_subset_unprocessed edges x m he
    rw [unprocessedEdges_self] at this
    exact absurd this (Finset.notMem_empty _)
  | succ d ih =>
    intro hx_mem hne
    have hlt : i < m := by omega
    let fi : Fin m := ⟨i, hlt⟩
    let px := prefixEdgeSet edges x i
    let C := frontierClass edges T c θ i px
    have hCmem : C ∈ L fi.castSucc := Finset.mem_image.mpr ⟨px, hx_mem, rfl⟩
    let idx : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩) := eFin fi.castSucc ⟨C, hCmem⟩
    change D.evalFrom x i hi idx = true
    rw [LayeredBDD.evalFrom_step D x hlt idx]
    have hCeq : ((eFin fi.castSucc).symm idx).1 = C := by
      simp only [idx, Equiv.symm_apply_apply]
    have hCne : ((eFin fi.castSucc).symm idx).1.Nonempty := by
      rw [hCeq]; exact ⟨px, mem_frontierClass_self hx_mem⟩
    let S := Classical.choose hCne
    have hSC : S ∈ C := hCeq ▸ Classical.choose_spec hCne
    have hSreach : S ∈ reachableStates edges T c θ i := (Finset.mem_filter.mp hSC).1
    have hEq_xS : FrontierEquiv edges T i px S := (Finset.mem_filter.mp hSC).2
    have hLVx : LocallyValid edges T i px := reachableStates_locallyValid edges hT c θ i px hx_mem
    have hLVS : LocallyValid edges T i S := reachableStates_locallyValid edges hT c θ i S hSreach
    let u := (edges fi).out.1
    let v := (edges fi).out.2
    have huv : edges fi = s(u, v) := (sym2_out_eq (edges fi)).symm
    let mc := classMinCost c ((eFin fi.castSucc).symm idx).1
    have hmc_le : mc ≤ steinerCost c px := by
      dsimp only [mc]; rw [hCeq]
      exact classMinCost_le_of_mem (mem_frontierClass_self hx_mem)
    let b := x fi
    have harc_def : D.arc fi idx b =
        (if repairedIsOneSink edges T c θ i S mc u v b then .oneSink
         else if isZeroSink edges T c θ i S mc u v b ∨
             ¬ LocallyValid edges T (i + 1) (stepEdge edges hlt S b) then .zeroSink
         else if hnext :
             frontierClass edges T c θ (i + 1) (stepEdge edges hlt S b) ∈ L fi.succ then
           .node (eFin fi.succ ⟨frontierClass edges T c θ (i + 1) (stepEdge edges hlt S b), hnext⟩)
         else .zeroSink) := by
      cases b <;> rfl
    rw [harc_def]
    have hpx_succ : prefixEdgeSet edges x (i + 1) = stepEdge edges hlt px b :=
      prefixEdgeSet_succ edges x hlt
    have hfull_decomp : fullEdgeSet edges x =
        (if b then insert s(u, v) px else px) ∪ suffixEdgeSet edges x (i + 1) := by
      rw [fullEdgeSet_eq_prefix_union_suffix edges x (i + 1), hpx_succ]
      simp only [stepEdge]
      rw [show edges ⟨i, hlt⟩ = s(u, v) from huv]
    by_cases hsuff_ne : (suffixEdgeSet edges x (i + 1)).Nonempty
    · -- Still have remaining edges after step `i`: cannot hit `.oneSink` or `.zeroSink`!
      have hLV_x' : LocallyValid edges T (i + 1) (prefixEdgeSet edges x (i + 1)) :=
        locallyValid_of_extension hinj hT (prefixEdgeSet_subset_processed edges x (i + 1))
          (suffixEdgeSet_subset_unprocessed edges x (i + 1)) hsuff_ne
          (by rw [← fullEdgeSet_eq_prefix_union_suffix edges x (i + 1)]
              exact hCM.isMinimalSteinerTree)
      have hLV_S' : LocallyValid edges T (i + 1) (stepEdge edges hlt S b) :=
        (locallyValid_step_iff hinj hlt hLVx hLVS hEq_xS b).mp (hpx_succ ▸ hLV_x')
      have hnot1 : ¬ repairedIsOneSink edges T c θ i S mc u v b := by
        intro h1
        have h1x := (repairedIsOneSink_congr hinj hedges hT hlt huv hLVx hLVS hEq_xS b).mpr h1
        have hb : b = true := (repairedIsOneSink_iff.mp h1x).1
        have htc : terminalCount T (prefixEdgeSet edges x (i + 1)) u = T.card := by
          rw [hpx_succ, stepEdge, huv]; simp only [hb, ↓reduceIte]
          exact (repairedIsOneSink_iff.mp h1x).2.2.1
        have hlt_c := hLV_x'.not_complete u
        omega
      have hnot0 : ¬ isZeroSink edges T c θ i S mc u v b := by
        intro hz
        have hzx :=
          (isZeroSink_congr hlt huv hLVx.subset_processed hLVS.subset_processed hEq_xS b).mpr hz
        exact isZeroSink_sound hinj hedges hT hlt huv hLVx hmc_le hzx
          (suffixEdgeSet_subset_unprocessed edges x (i + 1)) (hfull_decomp ▸ hCM)
      have hpx'_mem : prefixEdgeSet edges x (i + 1) ∈ reachableStates edges T c θ (i + 1) := by
        unfold reachableStates
        simp only [hlt, ↓reduceDIte]
        refine Finset.mem_biUnion.mpr ⟨px, hx_mem, ?_⟩
        have hcls_eq : (reachableStates edges T c θ i).filter (FrontierEquiv edges T i px) = C :=
          rfl
        have hCne_px : C.Nonempty := ⟨px, mem_frontierClass_self hx_mem⟩
        have hmc_eq :
            (if h : C.Nonempty then C.inf' h (steinerCost c) else steinerCost c px) = mc := by
          dsimp only [mc]; rw [hCeq]; unfold classMinCost
          simp only [hCne_px, ↓reduceDIte]
        have hnot1x : ¬ repairedIsOneSink edges T c θ i px mc u v b := fun h =>
          hnot1 ((repairedIsOneSink_congr hinj hedges hT hlt huv hLVx hLVS hEq_xS b).mp h)
        have hnot0x : ¬ isZeroSink edges T c θ i px mc u v b := fun h =>
          hnot0 ((isZeroSink_congr hlt huv hLVx.subset_processed hLVS.subset_processed hEq_xS b).mp
            h)
        cases hb : b
        · refine Finset.mem_union_left _ ?_
          rw [hb] at hnot1x hnot0x
          dsimp only [u, v, fi] at hnot1x hnot0x
          rw [hcls_eq, hmc_eq]
          have hlv : LocallyValid edges T (i + 1) (stepEdge edges hlt px false) := by
            rwa [← hb, ← hpx_succ]
          simp only [hnot1x, hnot0x, hlv, not_true_eq_false, or_self, ↓reduceIte]
          exact Finset.mem_singleton.mpr (by rw [hpx_succ, hb])
        · refine Finset.mem_union_right _ ?_
          rw [hb] at hnot1x hnot0x
          dsimp only [u, v, fi] at hnot1x hnot0x
          rw [hcls_eq, hmc_eq]
          have hlv : LocallyValid edges T (i + 1) (stepEdge edges hlt px true) := by
            rwa [← hb, ← hpx_succ]
          simp only [hnot1x, hnot0x, hlv, not_true_eq_false, or_self, ↓reduceIte]
          exact Finset.mem_singleton.mpr (by rw [hpx_succ, hb])
      have hcls_next : frontierClass edges T c θ (i + 1) (stepEdge edges hlt S b) =
          frontierClass edges T c θ (i + 1) (prefixEdgeSet edges x (i + 1)) := by
        apply frontierClass_eq_of_equiv
        rw [hpx_succ]
        exact frontierEquiv_symm (frontierEquiv_step hinj hlt hLVx hLVS hEq_xS b)
      have hnext_mem : frontierClass edges T c θ (i + 1) (stepEdge edges hlt S b) ∈ L fi.succ := by
        rw [hcls_next]
        exact Finset.mem_image.mpr ⟨prefixEdgeSet edges x (i + 1), hpx'_mem, rfl⟩
      simp only [hnot1, hnot0, hLV_S', not_true_eq_false, or_self, ↓reduceIte, hnext_mem,
        ↓reduceDIte]
      have hnode_eq :
          eFin fi.succ ⟨frontierClass edges T c θ (i + 1) (stepEdge edges hlt S b), hnext_mem⟩ =
          eFin fi.succ ⟨frontierClass edges T c θ (i + 1) (prefixEdgeSet edges x (i + 1)),
            Finset.mem_image.mpr ⟨prefixEdgeSet edges x (i + 1), hpx'_mem, rfl⟩⟩ := by
        congr 1; exact Subtype.ext hcls_next
      rw [hnode_eq]
      exact ih (i + 1) hlt (by omega) hpx'_mem hsuff_ne
    · -- No edges after step `i`: `b = true` and `repairedIsOneSink` fires!
      rw [Finset.not_nonempty_iff_eq_empty] at hsuff_ne
      have htail : LayeredBDD.tailAllFalse x (i + 1) = true :=
        suffixEdgeSet_eq_empty_iff.mp hsuff_ne
      have hb : b = true := by
        by_contra hbf
        have hbf' : b = false := Bool.eq_false_iff.mpr hbf
        have hfull_eq : fullEdgeSet edges x = px := by
          rw [hfull_decomp, hbf', hsuff_ne]; simp
        exact not_isOneSink_false (Finset.card_pos.mp (by omega)) hLVx
          (hfull_eq ▸ hCM.isMinimalSteinerTree.isSteinerTree)
      have hfull_eq : fullEdgeSet edges x = insert s(u, v) px := by
        rw [hfull_decomp, hb, hsuff_ne]; simp
      have hcost_x : mc + c s(u, v) ≤ θ := by
        have he_notpx : s(u, v) ∉ px := fun h =>
          mem_edges_not_mem_processed hinj hlt (huv.symm ▸ hLVx.subset_processed h)
        have hcm_le := hCM.cost_le
        rw [hfull_eq, steinerCost_insert c he_notpx] at hcm_le
        omega
      have h1x : repairedIsOneSink edges T c θ i px mc u v b := by
        rw [hb]
        exact (repairedIsOneSink_iff_isMinimalSteinerTree_and_cost hinj hedges hT hlt huv hLVx).mpr
          ⟨hfull_eq ▸ hCM.isMinimalSteinerTree, hcost_x⟩
      have h1S : repairedIsOneSink edges T c θ i S mc u v b :=
        (repairedIsOneSink_congr hinj hedges hT hlt huv hLVx hLVS hEq_xS b).mp h1x
      simp only [h1S, ↓reduceIte]
      exact htail

/-- Exact characterization of cost-constrained minimal Steiner trees via Algorithm 1
(`main.tex:602-603, 681-715, 759`): `x` is accepted by `constructFrontierBDD` and has exact cost
at most `θ` if and only if `fullEdgeSet edges x` is a cost-constrained minimal Steiner tree. -/
theorem constructFrontierBDD_exact_costConstrained {G : SimpleGraph V} {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) (hedges : ∀ j, edges j ∈ G.edgeSet)
    {T : Finset V} (hT : 2 ≤ T.card) (c : Sym2 V → ℕ) (θ : ℕ)
    (x : Fin m → Bool) :
    ((constructFrontierBDD edges T c θ).eval x = true ∧ steinerCost c (fullEdgeSet edges x) ≤ θ) ↔
      IsCostConstrainedMinimalSteinerTree G T c θ (fullEdgeSet edges x) :=
  ⟨fun ⟨hacc, hle⟩ => ⟨constructFrontierBDD_sound hinj hedges hT c θ x hacc, hle⟩,
    fun hCM => ⟨constructFrontierBDD_complete hinj hedges hT c θ x hCM, hCM.cost_le⟩⟩

end Algorithm1

end Papers.arxiv_2104_06696

end

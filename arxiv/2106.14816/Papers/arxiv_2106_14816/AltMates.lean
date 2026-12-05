module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14816.AltPath
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Partial Involutions, Cycle Toggling, and Trail Tracing in `A ⊕ B`

Constructs the good-side (`goodMate`) and agent-side (`agentMate`) partial involutions on
`symmDiffEdges A B` (Section 2.2, `main.tex:334-341`), proves generic uniqueness and degree
accounting for toggling `goodMate`-closed edge subsets, proves `toggle_altCycle`, and constructs
forward trail tracing (`traceTrail`, `trailVertices`, `exists_cycle_of_loop`) used by
`AltDecomp.lean` to prove the 4-way alternating decomposition dichotomy.

## Main definitions

* `goodMate`: good-side partial involution pairing the two edges of `A ⊕ B` incident to a degree-2
  good.
* `agentMate`: agent-side partial involution pairing `min(a_i, b_i)` `A \ B` and `B \ A` edges at
  each agent `i`.
* `stepFlag`, `altNext`, `traceTrail`, `trailVertices`: deterministic alternating trail tracer.

## Main results

* `toggle_altCycle`: toggling `B` along an alternating cycle in `A ⊕ B` preserves all bundle
  sizes and allocated goods while strictly reducing `allocDist A B`.
* `traceTrail_spec`, `trailVertices_walk`, `exists_cycle_of_loop`: trail soundness and cycle
  extraction on revisit.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Good-side and agent-side partial involutions on `A ⊕ B` -/

section Involutions

variable {n m : ℕ}

private theorem map_fst_zip_eq_take {α β : Type*} :
    ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).map Prod.fst = l₁.take l₂.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: t₁, _ :: t₂ => by simp [map_fst_zip_eq_take t₁ t₂]

private theorem map_snd_zip_eq_take {α β : Type*} :
    ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).map Prod.snd = l₂.take l₁.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: t₁, b :: t₂ => by simp [map_snd_zip_eq_take t₁ t₂]

private theorem list_getElem_congr {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    {hi : i < l.length} {hj : j < l.length} : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Good-side partial involution on `A ⊕ B`: pairs the unique `A \ B` and `B \ A` edges incident
to the same good `g`, returning `none` if `g` has degree `1` in `A ⊕ B`. -/
noncomputable def goodMate (A B : BundleAllocation n m) (e : Fin n × Fin m) :
    Option (Fin n × Fin m) :=
  let S_A := allocEdges A \ allocEdges B
  let S_B := allocEdges B \ allocEdges A
  if e ∈ S_A then
    (S_B.filter fun e' => e'.2 = e.2).toList.head?
  else if e ∈ S_B then
    (S_A.filter fun e' => e'.2 = e.2).toList.head?
  else none

/-- Deterministic pairing of `min(|A_i \ B_i|, |B_i \ A_i|)` goods at agent `i`. -/
private def agentPairs (A B : BundleAllocation n m) (i : Fin n) : List (Fin m × Fin m) :=
  ((A.bundle i \ B.bundle i).sort (· ≤ ·)).zip ((B.bundle i \ A.bundle i).sort (· ≤ ·))

/-- Agent-side partial involution on `A ⊕ B`: pairs `min(a_i, b_i)` `A \ B` edges with `B \ A`
edges at each agent `i` (`main.tex:337`). -/
def agentMate (A B : BundleAllocation n m) (e : Fin n × Fin m) :
    Option (Fin n × Fin m) :=
  let S_A := allocEdges A \ allocEdges B
  let S_B := allocEdges B \ allocEdges A
  if e ∈ S_A then
    ((agentPairs A B e.1).find? fun p => p.1 == e.2).map fun p => (e.1, p.2)
  else if e ∈ S_B then
    ((agentPairs A B e.1).find? fun p => p.2 == e.2).map fun p => (e.1, p.1)
  else none

theorem goodMate_mem_symmDiff {A B : BundleAllocation n m} {e e' : Fin n × Fin m}
    (h : goodMate A B e = some e') :
    e ∈ symmDiffEdges A B ∧ e' ∈ symmDiffEdges A B ∧ e'.2 = e.2 ∧ e'.1 ≠ e.1 ∧
      ((e ∈ allocEdges A \ allocEdges B ∧ e' ∈ allocEdges B \ allocEdges A) ∨
        (e ∈ allocEdges B \ allocEdges A ∧ e' ∈ allocEdges A \ allocEdges B)) := by
  unfold goodMate at h
  dsimp only at h
  split_ifs at h with h1 h2
  · have hmem := Finset.mem_toList.1 (List.mem_of_head? h)
    obtain ⟨he'B, he'g⟩ := Finset.mem_filter.1 hmem
    have hne : e'.1 ≠ e.1 := fun hEq => by
      have : e' = e := Prod.ext hEq he'g
      rw [this] at he'B
      exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 he'B).1
    exact ⟨mem_symmDiffEdges_sdiff.2 (Or.inl h1), mem_symmDiffEdges_sdiff.2 (Or.inr he'B),
      he'g, hne, Or.inl ⟨h1, he'B⟩⟩
  · have hmem := Finset.mem_toList.1 (List.mem_of_head? h)
    obtain ⟨he'A, he'g⟩ := Finset.mem_filter.1 hmem
    have hne : e'.1 ≠ e.1 := fun hEq => by
      have : e' = e := Prod.ext hEq he'g
      rw [this] at he'A
      exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 he'A).1
    exact ⟨mem_symmDiffEdges_sdiff.2 (Or.inr h2), mem_symmDiffEdges_sdiff.2 (Or.inl he'A),
      he'g, hne, Or.inr ⟨h2, he'A⟩⟩

private theorem goodMate_unique_in_B {A B : BundleAllocation n m} {g : Fin m}
    {e₁ e₂ : Fin n × Fin m}
    (h1 : e₁ ∈ (allocEdges B \ allocEdges A).filter fun e' => e'.2 = g)
    (h2 : e₂ ∈ (allocEdges B \ allocEdges A).filter fun e' => e'.2 = g) :
    e₁ = e₂ := by
  obtain ⟨h1B, h1g⟩ := Finset.mem_filter.1 h1
  obtain ⟨h2B, h2g⟩ := Finset.mem_filter.1 h2
  have h1m := mem_allocEdges.1 (Finset.mem_sdiff.1 h1B).1
  have h2m := mem_allocEdges.1 (Finset.mem_sdiff.1 h2B).1
  exact Prod.ext (B.eq_of_mem_bundle h1m (h1g.trans h2g.symm ▸ h2m)) (h1g.trans h2g.symm)

private theorem goodMate_unique_in_A {A B : BundleAllocation n m} {g : Fin m}
    {e₁ e₂ : Fin n × Fin m}
    (h1 : e₁ ∈ (allocEdges A \ allocEdges B).filter fun e' => e'.2 = g)
    (h2 : e₂ ∈ (allocEdges A \ allocEdges B).filter fun e' => e'.2 = g) :
    e₁ = e₂ := by
  obtain ⟨h1A, h1g⟩ := Finset.mem_filter.1 h1
  obtain ⟨h2A, h2g⟩ := Finset.mem_filter.1 h2
  have h1m := mem_allocEdges.1 (Finset.mem_sdiff.1 h1A).1
  have h2m := mem_allocEdges.1 (Finset.mem_sdiff.1 h2A).1
  exact Prod.ext (A.eq_of_mem_bundle h1m (h1g.trans h2g.symm ▸ h2m)) (h1g.trans h2g.symm)

theorem goodMate_symm {A B : BundleAllocation n m} {e e' : Fin n × Fin m} :
    goodMate A B e = some e' ↔ goodMate A B e' = some e := by
  suffices ∀ {x y : Fin n × Fin m}, goodMate A B x = some y → goodMate A B y = some x from
    ⟨this, this⟩
  intro x y hxy
  obtain ⟨_, _, hyg, _, hpar⟩ := goodMate_mem_symmDiff hxy
  unfold goodMate; dsimp only
  rcases hpar with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
  · have hynA : y ∉ allocEdges A \ allocEdges B := fun h =>
      (Finset.mem_sdiff.1 hyB).2 (Finset.mem_sdiff.1 h).1
    rw [ite_eq_right hynA, ite_eq_left hyB]
    have hx_mem : x ∈ (allocEdges A \ allocEdges B).filter fun e' => e'.2 = y.2 :=
      Finset.mem_filter.2 ⟨hxA, hyg.symm⟩
    cases hlist : ((allocEdges A \ allocEdges B).filter fun e' => e'.2 = y.2).toList with
    | nil => have := Finset.mem_toList.2 hx_mem; rw [hlist] at this; cases this
    | cons z _ =>
      have hz := Finset.mem_toList.1 (hlist ▸ List.mem_cons_self)
      simp [goodMate_unique_in_A hz hx_mem]
  · rw [ite_eq_left hyA]
    have hx_mem : x ∈ (allocEdges B \ allocEdges A).filter fun e' => e'.2 = y.2 :=
      Finset.mem_filter.2 ⟨hxB, hyg.symm⟩
    cases hlist : ((allocEdges B \ allocEdges A).filter fun e' => e'.2 = y.2).toList with
    | nil => have := Finset.mem_toList.2 hx_mem; rw [hlist] at this; cases this
    | cons z _ =>
      have hz := Finset.mem_toList.1 (hlist ▸ List.mem_cons_self)
      simp [goodMate_unique_in_B hz hx_mem]

theorem goodMate_none_of_mem_A {A B : BundleAllocation n m} {e : Fin n × Fin m}
    (he : e ∈ allocEdges A \ allocEdges B) (hnone : goodMate A B e = none) :
    e.2 ∈ A.allocatedGoods ∧ e.2 ∉ B.allocatedGoods := by
  refine ⟨BundleAllocation.mem_allocatedGoods.2
      ⟨e.1, mem_allocEdges.1 (Finset.mem_sdiff.1 he).1⟩, ?_⟩
  intro hB
  obtain ⟨j, hj⟩ := BundleAllocation.mem_allocatedGoods.1 hB
  have hne : j ≠ e.1 := fun h => (Finset.mem_sdiff.1 he).2 (mem_allocEdges.2 (h ▸ hj))
  have hjnA : (j, e.2) ∉ allocEdges A := fun h =>
    hne (A.eq_of_mem_bundle (mem_allocEdges.1 h) (mem_allocEdges.1 (Finset.mem_sdiff.1 he).1))
  have hmem : (j, e.2) ∈ (allocEdges B \ allocEdges A).filter fun e' => e'.2 = e.2 :=
    Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨mem_allocEdges.2 hj, hjnA⟩, rfl⟩
  unfold goodMate at hnone; dsimp only at hnone; rw [ite_eq_left he] at hnone
  cases hlist : ((allocEdges B \ allocEdges A).filter fun e' => e'.2 = e.2).toList with
  | nil => have := Finset.mem_toList.2 hmem; rw [hlist] at this; cases this
  | cons _ _ => rw [hlist] at hnone; cases hnone

theorem goodMate_none_of_mem_B {A B : BundleAllocation n m} {e : Fin n × Fin m}
    (he : e ∈ allocEdges B \ allocEdges A) (hnone : goodMate A B e = none) :
    e.2 ∈ B.allocatedGoods ∧ e.2 ∉ A.allocatedGoods := by
  refine ⟨BundleAllocation.mem_allocatedGoods.2
      ⟨e.1, mem_allocEdges.1 (Finset.mem_sdiff.1 he).1⟩, ?_⟩
  intro hA
  obtain ⟨j, hj⟩ := BundleAllocation.mem_allocatedGoods.1 hA
  have hne : j ≠ e.1 := fun h => (Finset.mem_sdiff.1 he).2 (mem_allocEdges.2 (h ▸ hj))
  have hjnB : (j, e.2) ∉ allocEdges B := fun h =>
    hne (B.eq_of_mem_bundle (mem_allocEdges.1 h) (mem_allocEdges.1 (Finset.mem_sdiff.1 he).1))
  have hmem : (j, e.2) ∈ (allocEdges A \ allocEdges B).filter fun e' => e'.2 = e.2 :=
    Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨mem_allocEdges.2 hj, hjnB⟩, rfl⟩
  have hnotA : e ∉ allocEdges A \ allocEdges B := fun h =>
    (Finset.mem_sdiff.1 he).2 (Finset.mem_sdiff.1 h).1
  unfold goodMate at hnone; dsimp only at hnone
  rw [ite_eq_right hnotA, ite_eq_left he] at hnone
  cases hlist : ((allocEdges A \ allocEdges B).filter fun e' => e'.2 = e.2).toList with
  | nil => have := Finset.mem_toList.2 hmem; rw [hlist] at this; cases this
  | cons _ _ => rw [hlist] at hnone; cases hnone

private theorem mem_agentPairs_iff {A B : BundleAllocation n m} {i : Fin n} {g₁ g₂ : Fin m} :
    (g₁, g₂) ∈ agentPairs A B i →
      g₁ ∈ A.bundle i \ B.bundle i ∧ g₂ ∈ B.bundle i \ A.bundle i := fun h =>
  ⟨(Finset.mem_sort _).1 (List.of_mem_zip h).1, (Finset.mem_sort _).1 (List.of_mem_zip h).2⟩

private theorem agentPairs_fst_nodup (A B : BundleAllocation n m) (i : Fin n) :
    ((agentPairs A B i).map Prod.fst).Nodup := by
  unfold agentPairs
  rw [map_fst_zip_eq_take]
  exact (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)

private theorem agentPairs_snd_nodup (A B : BundleAllocation n m) (i : Fin n) :
    ((agentPairs A B i).map Prod.snd).Nodup := by
  unfold agentPairs
  rw [map_snd_zip_eq_take]
  exact (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)

private theorem agentPairs_unique_fst {A B : BundleAllocation n m} {i : Fin n}
    {g₁ g₂ g₂' : Fin m}
    (h1 : (g₁, g₂) ∈ agentPairs A B i) (h2 : (g₁, g₂') ∈ agentPairs A B i) : g₂ = g₂' := by
  rw [List.mem_iff_getElem] at h1 h2
  obtain ⟨k₁, hk₁, he1⟩ := h1
  obtain ⟨k₂, hk₂, he2⟩ := h2
  have hkEq : k₁ = k₂ := Fin.mk.inj
    (List.nodup_iff_injective_getElem.1 (agentPairs_fst_nodup A B i)
      (a₁ := ⟨k₁, by simp [hk₁]⟩) (a₂ := ⟨k₂, by simp [hk₂]⟩) (by simp [he1, he2]))
  subst hkEq
  exact congrArg Prod.snd (he1.symm.trans he2)

private theorem agentPairs_unique_snd {A B : BundleAllocation n m} {i : Fin n}
    {g₁ g₁' g₂ : Fin m}
    (h1 : (g₁, g₂) ∈ agentPairs A B i) (h2 : (g₁', g₂) ∈ agentPairs A B i) : g₁ = g₁' := by
  rw [List.mem_iff_getElem] at h1 h2
  obtain ⟨k₁, hk₁, he1⟩ := h1
  obtain ⟨k₂, hk₂, he2⟩ := h2
  have hkEq : k₁ = k₂ := Fin.mk.inj
    (List.nodup_iff_injective_getElem.1 (agentPairs_snd_nodup A B i)
      (a₁ := ⟨k₁, by simp [hk₁]⟩) (a₂ := ⟨k₂, by simp [hk₂]⟩) (by simp [he1, he2]))
  subst hkEq
  exact congrArg Prod.fst (he1.symm.trans he2)

theorem agentMate_mem_symmDiff {A B : BundleAllocation n m} {e e' : Fin n × Fin m}
    (h : agentMate A B e = some e') :
    e ∈ symmDiffEdges A B ∧ e' ∈ symmDiffEdges A B ∧ e'.1 = e.1 ∧ e'.2 ≠ e.2 ∧
      ((e ∈ allocEdges A \ allocEdges B ∧ e' ∈ allocEdges B \ allocEdges A) ∨
        (e ∈ allocEdges B \ allocEdges A ∧ e' ∈ allocEdges A \ allocEdges B)) := by
  unfold agentMate at h; dsimp only at h
  split_ifs at h with h1 h2
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨g1, g2⟩, hfind, rfl⟩ := h
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp_eq : g1 = e.2 := by simpa using List.find?_some hfind
    subst hp_eq
    have ⟨hA, hB⟩ := mem_agentPairs_iff hp_mem
    have he'B : (e.1, g2) ∈ allocEdges B \ allocEdges A := by
      simp only [Finset.mem_sdiff, mem_allocEdges] at hB ⊢; exact hB
    have hne : g2 ≠ e.2 := fun hEq => by
      subst hEq; exact (Finset.mem_sdiff.1 hB).2 (Finset.mem_sdiff.1 hA).1
    exact ⟨mem_symmDiffEdges_sdiff.2 (Or.inl h1), mem_symmDiffEdges_sdiff.2 (Or.inr he'B),
      rfl, hne, Or.inl ⟨h1, he'B⟩⟩
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨g1, g2⟩, hfind, rfl⟩ := h
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp_eq : g2 = e.2 := by simpa using List.find?_some hfind
    subst hp_eq
    have ⟨hA, hB⟩ := mem_agentPairs_iff hp_mem
    have he'A : (e.1, g1) ∈ allocEdges A \ allocEdges B := by
      simp only [Finset.mem_sdiff, mem_allocEdges] at hA ⊢; exact hA
    have hne : g1 ≠ e.2 := fun hEq => by
      subst hEq; exact (Finset.mem_sdiff.1 hA).2 (Finset.mem_sdiff.1 hB).1
    exact ⟨mem_symmDiffEdges_sdiff.2 (Or.inr h2), mem_symmDiffEdges_sdiff.2 (Or.inl he'A),
      rfl, hne, Or.inr ⟨h2, he'A⟩⟩

theorem agentMate_symm {A B : BundleAllocation n m} {e e' : Fin n × Fin m} :
    agentMate A B e = some e' ↔ agentMate A B e' = some e := by
  suffices ∀ {x y : Fin n × Fin m}, agentMate A B x = some y → agentMate A B y = some x from
    ⟨this, this⟩
  intro x y hxy
  obtain ⟨_, _, _, _, hpar⟩ := agentMate_mem_symmDiff hxy
  unfold agentMate at hxy ⊢; dsimp only at hxy ⊢
  rcases hpar with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
  · rw [ite_eq_left hxA, Option.map_eq_some_iff] at hxy
    obtain ⟨⟨g1, g2⟩, hfind, hyEq⟩ := hxy
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hg1 : g1 = x.2 := by simpa using List.find?_some hfind
    subst hg1
    have hynA : y ∉ allocEdges A \ allocEdges B := fun h =>
      (Finset.mem_sdiff.1 hyB).2 (Finset.mem_sdiff.1 h).1
    rw [ite_eq_right hynA, ite_eq_left hyB, Option.map_eq_some_iff]
    have hy1' : y.1 = x.1 := (congrArg Prod.fst hyEq).symm
    have hy2' : y.2 = g2 := (congrArg Prod.snd hyEq).symm
    have hp_mem' : (x.2, y.2) ∈ agentPairs A B y.1 := by rwa [hy1', hy2']
    cases hf : (agentPairs A B y.1).find? (fun p => p.2 == y.2) with
    | none => have := List.find?_eq_none.1 hf (x.2, y.2) hp_mem'; simp at this
    | some q =>
      have hq_mem := List.mem_of_find?_eq_some hf
      have hq2 : q.2 = y.2 := by simpa using List.find?_some hf
      have hq1 : q.1 = x.2 := agentPairs_unique_snd (hq2 ▸ hq_mem) hp_mem'
      exact ⟨q, rfl, Prod.ext hy1' hq1⟩
  · have hxnA : x ∉ allocEdges A \ allocEdges B := fun h =>
      (Finset.mem_sdiff.1 hxB).2 (Finset.mem_sdiff.1 h).1
    rw [ite_eq_right hxnA, ite_eq_left hxB, Option.map_eq_some_iff] at hxy
    obtain ⟨⟨g1, g2⟩, hfind, hyEq⟩ := hxy
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hg2 : g2 = x.2 := by simpa using List.find?_some hfind
    subst hg2
    rw [ite_eq_left hyA, Option.map_eq_some_iff]
    have hy1' : y.1 = x.1 := (congrArg Prod.fst hyEq).symm
    have hy2' : y.2 = g1 := (congrArg Prod.snd hyEq).symm
    have hp_mem' : (y.2, x.2) ∈ agentPairs A B y.1 := by rwa [hy1', hy2']
    cases hf : (agentPairs A B y.1).find? (fun p => p.1 == y.2) with
    | none => have := List.find?_eq_none.1 hf (y.2, x.2) hp_mem'; simp at this
    | some q =>
      have hq_mem := List.mem_of_find?_eq_some hf
      have hq1 : q.1 = y.2 := by simpa using List.find?_some hf
      have hq2 : q.2 = x.2 := agentPairs_unique_fst (hq1 ▸ hq_mem) hp_mem'
      exact ⟨q, rfl, Prod.ext hy1' hq2⟩

theorem card_lt_of_agentMate_none_A {A B : BundleAllocation n m} {e : Fin n × Fin m}
    (he : e ∈ allocEdges A \ allocEdges B) (hnone : agentMate A B e = none) :
    (B.bundle e.1).card < (A.bundle e.1).card := by
  unfold agentMate at hnone; dsimp only at hnone
  rw [ite_eq_left he, Option.map_eq_none_iff] at hnone
  have he_mem : e.2 ∈ A.bundle e.1 \ B.bundle e.1 := Finset.mem_sdiff.2
    ⟨mem_allocEdges.1 (Finset.mem_sdiff.1 he).1,
      fun h => (Finset.mem_sdiff.1 he).2 (mem_allocEdges.2 h)⟩
  have hnot : e.2 ∉ (agentPairs A B e.1).map Prod.fst := fun hmem => by
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmem
    have := List.find?_eq_none.1 hnone p hp; simp [hpe] at this
  have hsub : (agentPairs A B e.1).map Prod.fst =
      ((A.bundle e.1 \ B.bundle e.1).sort (· ≤ ·)).take
        ((B.bundle e.1 \ A.bundle e.1).sort (· ≤ ·)).length := map_fst_zip_eq_take _ _
  have hlt_len : ((B.bundle e.1 \ A.bundle e.1).sort (· ≤ ·)).length <
      ((A.bundle e.1 \ B.bundle e.1).sort (· ≤ ·)).length := by
    by_contra hge; push Not at hge
    rw [hsub, List.take_of_length_le hge] at hnot
    exact hnot ((Finset.mem_sort _).2 he_mem)
  rw [Finset.length_sort, Finset.length_sort] at hlt_len
  have h1 := (Finset.card_sdiff_add_card_inter (A.bundle e.1) (B.bundle e.1)).symm
  have h2 := (Finset.card_sdiff_add_card_inter (B.bundle e.1) (A.bundle e.1)).symm
  rw [Finset.inter_comm] at h2
  omega

theorem card_lt_of_agentMate_none_B {A B : BundleAllocation n m} {e : Fin n × Fin m}
    (he : e ∈ allocEdges B \ allocEdges A) (hnone : agentMate A B e = none) :
    (A.bundle e.1).card < (B.bundle e.1).card := by
  have hnotA : e ∉ allocEdges A \ allocEdges B := fun h =>
    (Finset.mem_sdiff.1 he).2 (Finset.mem_sdiff.1 h).1
  unfold agentMate at hnone; dsimp only at hnone
  rw [ite_eq_right hnotA, ite_eq_left he, Option.map_eq_none_iff] at hnone
  have he_mem : e.2 ∈ B.bundle e.1 \ A.bundle e.1 := Finset.mem_sdiff.2
    ⟨mem_allocEdges.1 (Finset.mem_sdiff.1 he).1,
      fun h => (Finset.mem_sdiff.1 he).2 (mem_allocEdges.2 h)⟩
  have hnot : e.2 ∉ (agentPairs A B e.1).map Prod.snd := fun hmem => by
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmem
    have := List.find?_eq_none.1 hnone p hp; simp [hpe] at this
  have hsub : (agentPairs A B e.1).map Prod.snd =
      ((B.bundle e.1 \ A.bundle e.1).sort (· ≤ ·)).take
        ((A.bundle e.1 \ B.bundle e.1).sort (· ≤ ·)).length := map_snd_zip_eq_take _ _
  have hlt_len : ((A.bundle e.1 \ B.bundle e.1).sort (· ≤ ·)).length <
      ((B.bundle e.1 \ A.bundle e.1).sort (· ≤ ·)).length := by
    by_contra hge; push Not at hge
    rw [hsub, List.take_of_length_le hge] at hnot
    exact hnot ((Finset.mem_sort _).2 he_mem)
  rw [Finset.length_sort, Finset.length_sort] at hlt_len
  have h1 := (Finset.card_sdiff_add_card_inter (A.bundle e.1) (B.bundle e.1)).symm
  have h2 := (Finset.card_sdiff_add_card_inter (B.bundle e.1) (A.bundle e.1)).symm
  rw [Finset.inter_comm] at h2
  omega

end Involutions

/-! ### Generic toggling & degree accounting for `goodMate`-closed edge sets -/

section ToggleAccounting

variable {n m : ℕ}

theorem toggle_pair_good_uniq {A B : BundleAllocation n m}
    (K : Finset (Fin n × Fin m)) (hK : K ⊆ symmDiffEdges A B)
    (hgood_closed : ∀ e ∈ K, ∀ e', goodMate A B e = some e' → e' ∈ K) :
    ∀ x y g, (x, g) ∈ symmDiff (allocEdges B) K →
      (y, g) ∈ symmDiff (allocEdges B) K → x = y := by
  intro x y g hx hy
  rw [Finset.mem_symmDiff] at hx hy
  have hcase (z : Fin n) (hz : (z, g) ∈ allocEdges B ∧ (z, g) ∉ K ∨
      (z, g) ∈ K ∧ (z, g) ∉ allocEdges B) :
      (z, g) ∈ allocEdges A ∨ ((z, g) ∈ allocEdges B ∧ (z, g) ∉ K) := by
    rcases hz with ⟨hB, hnK⟩ | ⟨hK', hnB⟩
    · exact Or.inr ⟨hB, hnK⟩
    · rcases mem_symmDiffEdges_sdiff.1 (hK hK') with hA | hB
      · exact Or.inl (Finset.mem_sdiff.1 hA).1
      · exact absurd (Finset.mem_sdiff.1 hB).1 hnB
  have hmate_AB {u v : Fin n} (huA : (u, g) ∈ allocEdges A) (hunB : (u, g) ∉ allocEdges B)
      (hvB : (v, g) ∈ allocEdges B) (huv : u ≠ v) :
      goodMate A B (u, g) = some (v, g) := by
    have hvnA : (v, g) ∉ allocEdges A := fun h =>
      huv (A.eq_of_mem_bundle (mem_allocEdges.1 huA) (mem_allocEdges.1 h))
    unfold goodMate; dsimp only
    rw [ite_eq_left (Finset.mem_sdiff.2 ⟨huA, hunB⟩)]
    have hvBA : (v, g) ∈ (allocEdges B \ allocEdges A).filter fun e' => e'.2 = g :=
      Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hvB, hvnA⟩, rfl⟩
    cases hlist : ((allocEdges B \ allocEdges A).filter fun e' => e'.2 = g).toList with
    | nil => have := Finset.mem_toList.2 hvBA; rw [hlist] at this; cases this
    | cons z _ =>
      have hz := Finset.mem_toList.1 (hlist ▸ List.mem_cons_self)
      simp [goodMate_unique_in_B hz hvBA]
  rcases hcase x hx with hxA | ⟨hxB, hxnK⟩ <;> rcases hcase y hy with hyA | ⟨hyB, hynK⟩
  · exact A.eq_of_mem_bundle (mem_allocEdges.1 hxA) (mem_allocEdges.1 hyA)
  · rcases hx with ⟨hxB, _⟩ | ⟨hxK, hxnB⟩
    · exact B.eq_of_mem_bundle (mem_allocEdges.1 hxB) (mem_allocEdges.1 hyB)
    · by_contra hxy
      exact hynK (hgood_closed (x, g) hxK (y, g) (hmate_AB hxA hxnB hyB hxy))
  · rcases hy with ⟨hyB, _⟩ | ⟨hyK, hynB⟩
    · exact B.eq_of_mem_bundle (mem_allocEdges.1 hxB) (mem_allocEdges.1 hyB)
    · by_contra hxy
      exact hxnK (hgood_closed (y, g) hyK (x, g) (hmate_AB hyA hynB hxB (Ne.symm hxy)))
  · exact B.eq_of_mem_bundle (mem_allocEdges.1 hxB) (mem_allocEdges.1 hyB)

theorem toggle_pair_good_uniq_left {A B : BundleAllocation n m}
    (K : Finset (Fin n × Fin m)) (hK : K ⊆ symmDiffEdges A B)
    (hgood_closed : ∀ e ∈ K, ∀ e', goodMate A B e = some e' → e' ∈ K) :
    ∀ x y g, (x, g) ∈ symmDiff (allocEdges A) K →
      (y, g) ∈ symmDiff (allocEdges A) K → x = y := by
  have hsymm_gm : ∀ e e', goodMate B A e = some e' → goodMate A B e = some e' := by
    intro e e' h
    obtain ⟨_, _, hg, _, hpar⟩ := goodMate_mem_symmDiff h
    unfold goodMate; dsimp only
    rcases hpar with ⟨hB, hA⟩ | ⟨hA, hB⟩
    · have hnA : e ∉ allocEdges A \ allocEdges B := fun h1 =>
        (Finset.mem_sdiff.1 hB).2 (Finset.mem_sdiff.1 h1).1
      rw [ite_eq_right hnA, ite_eq_left hB]
      have hmem : e' ∈ (allocEdges A \ allocEdges B).filter fun x => x.2 = e.2 :=
        Finset.mem_filter.2 ⟨hA, hg⟩
      cases hlist : ((allocEdges A \ allocEdges B).filter fun x => x.2 = e.2).toList with
      | nil => have := Finset.mem_toList.2 hmem; rw [hlist] at this; cases this
      | cons z _ =>
        have hz := Finset.mem_toList.1 (hlist ▸ List.mem_cons_self)
        simp [goodMate_unique_in_A hz hmem]
    · rw [ite_eq_left hA]
      have hmem : e' ∈ (allocEdges B \ allocEdges A).filter fun x => x.2 = e.2 :=
        Finset.mem_filter.2 ⟨hB, hg⟩
      cases hlist : ((allocEdges B \ allocEdges A).filter fun x => x.2 = e.2).toList with
      | nil => have := Finset.mem_toList.2 hmem; rw [hlist] at this; cases this
      | cons z _ =>
        have hz := Finset.mem_toList.1 (hlist ▸ List.mem_cons_self)
        simp [goodMate_unique_in_B hz hmem]
  exact toggle_pair_good_uniq (A := B) (B := A) K
    (symmDiffEdges_comm A B ▸ hK)
    (fun e he e' hm => hgood_closed e he e' (hsymm_gm e e' hm))

theorem toggle_card_balance {A B : BundleAllocation n m}
    (K : Finset (Fin n × Fin m)) (hK : K ⊆ symmDiffEdges A B)
    (huniq : ∀ x y g, (x, g) ∈ symmDiff (allocEdges B) K →
      (y, g) ∈ symmDiff (allocEdges B) K → x = y)
    (i : Fin n) :
    ((toggleEdges B K huniq).bundle i).card +
        (K.filter fun e => e.1 = i ∧ e ∈ allocEdges B \ allocEdges A).card =
      (B.bundle i).card +
        (K.filter fun e => e.1 = i ∧ e ∈ allocEdges A \ allocEdges B).card := by
  let S_rm := (K.filter fun e => e.1 = i ∧ e ∈ allocEdges B \ allocEdges A).image Prod.snd
  let S_add := (K.filter fun e => e.1 = i ∧ e ∈ allocEdges A \ allocEdges B).image Prod.snd
  have hcard_rm : S_rm.card =
      (K.filter fun e => e.1 = i ∧ e ∈ allocEdges B \ allocEdges A).card :=
    Finset.card_image_of_injOn fun e₁ h1 e₂ h2 hEq =>
      Prod.ext ((Finset.mem_filter.1 h1).2.1.trans (Finset.mem_filter.1 h2).2.1.symm) hEq
  have hcard_add : S_add.card =
      (K.filter fun e => e.1 = i ∧ e ∈ allocEdges A \ allocEdges B).card :=
    Finset.card_image_of_injOn fun e₁ h1 e₂ h2 hEq =>
      Prod.ext ((Finset.mem_filter.1 h1).2.1.trans (Finset.mem_filter.1 h2).2.1.symm) hEq
  have hsub_rm : S_rm ⊆ B.bundle i := fun g hg => by
    obtain ⟨⟨_, _⟩, hmem, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨_, rfl, hBA⟩ := Finset.mem_filter.1 hmem
    exact mem_allocEdges.1 (Finset.mem_sdiff.1 hBA).1
  have hdisj_add : Disjoint (B.bundle i \ S_rm) S_add := Finset.disjoint_left.2 fun g h1 h2 => by
    obtain ⟨⟨_, _⟩, hmem, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨_, rfl, hAB⟩ := Finset.mem_filter.1 hmem
    exact (Finset.mem_sdiff.1 hAB).2 (mem_allocEdges.2 (Finset.mem_sdiff.1 h1).1)
  have hbundle : (toggleEdges B K huniq).bundle i = (B.bundle i \ S_rm) ∪ S_add := by
    ext g
    rw [← mem_allocEdges, allocEdges_toggleEdges, Finset.mem_symmDiff, mem_allocEdges,
      Finset.mem_union, Finset.mem_sdiff]
    have hrm_iff : g ∈ S_rm ↔ (i, g) ∈ K ∧ g ∈ B.bundle i := by
      simp only [S_rm, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨_, _⟩, ⟨hK', rfl, hB, _⟩, rfl⟩; exact ⟨hK', mem_allocEdges.1 hB⟩
      · rintro ⟨hK', hB⟩
        have hnA : (i, g) ∉ allocEdges A := by
          rcases mem_symmDiffEdges_sdiff.1 (hK hK') with hA | hBA
          · exact absurd (mem_allocEdges.2 hB) (Finset.mem_sdiff.1 hA).2
          · exact (Finset.mem_sdiff.1 hBA).2
        exact ⟨(i, g), ⟨hK', rfl, mem_allocEdges.2 hB, hnA⟩, rfl⟩
    have hadd_iff : g ∈ S_add ↔ (i, g) ∈ K ∧ g ∉ B.bundle i := by
      simp only [S_add, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨_, _⟩, ⟨hK', rfl, _, hnB⟩, rfl⟩
        exact ⟨hK', fun h => hnB (mem_allocEdges.2 h)⟩
      · rintro ⟨hK', hnB⟩
        have hA : (i, g) ∈ allocEdges A := by
          rcases mem_symmDiffEdges_sdiff.1 (hK hK') with hAB | hBA
          · exact (Finset.mem_sdiff.1 hAB).1
          · exact absurd (mem_allocEdges.1 (Finset.mem_sdiff.1 hBA).1) hnB
        exact ⟨(i, g), ⟨hK', rfl, hA, fun h => hnB (mem_allocEdges.1 h)⟩, rfl⟩
    rw [hrm_iff, hadd_iff]; tauto
  rw [hbundle, Finset.card_union_of_disjoint hdisj_add, Finset.card_sdiff_of_subset hsub_rm,
    hcard_rm, hcard_add]
  have hle : (K.filter fun e => e.1 = i ∧ e ∈ allocEdges B \ allocEdges A).card ≤
      (B.bundle i).card := hcard_rm ▸ Finset.card_le_card hsub_rm
  omega

/-- If every edge in `S` has its `agentMate` inside `S`, then `S` contains equally many `A \ B`
and `B \ A` edges at every agent `i`. -/
theorem agent_balance_of_agentMate_closed {A B : BundleAllocation n m}
    (S : Finset (Fin n × Fin m))
    (hclosed : ∀ e ∈ S, ∃ e' ∈ S, agentMate A B e = some e') (i : Fin n) :
    (S.filter fun e => e.1 = i ∧ e ∈ allocEdges A \ allocEdges B).card =
      (S.filter fun e => e.1 = i ∧ e ∈ allocEdges B \ allocEdges A).card := by
  classical
  refine Finset.card_bij
    (fun e he => (agentMate A B e).get (by
      obtain ⟨e', _, hm⟩ := hclosed e (Finset.mem_filter.1 he).1; simp [hm])) ?_ ?_ ?_
  · intro e he
    obtain ⟨heS, hei, heAB⟩ := Finset.mem_filter.1 he
    obtain ⟨e', he'S, hm⟩ := hclosed e heS
    have hget : (agentMate A B e).get (by simp [hm]) = e' := by simp [hm]
    rw [hget]
    obtain ⟨_, _, he'1, _, hpar⟩ := agentMate_mem_symmDiff hm
    rcases hpar with ⟨_, he'BA⟩ | ⟨heBA, _⟩
    · exact Finset.mem_filter.2 ⟨he'S, he'1.trans hei, he'BA⟩
    · exact absurd (Finset.mem_sdiff.1 heAB).1 (Finset.mem_sdiff.1 heBA).2
  · intro e₁ h1 e₂ h2 hEq
    obtain ⟨e₁', _, hm1⟩ := hclosed e₁ (Finset.mem_filter.1 h1).1
    obtain ⟨e₂', _, hm2⟩ := hclosed e₂ (Finset.mem_filter.1 h2).1
    have h1g : (agentMate A B e₁).get (by simp [hm1]) = e₁' := by simp [hm1]
    have h2g : (agentMate A B e₂).get (by simp [hm2]) = e₂' := by simp [hm2]
    rw [h1g, h2g] at hEq
    subst hEq
    exact Option.some.inj ((agentMate_symm.1 hm1).symm.trans (agentMate_symm.1 hm2))
  · intro e' he'
    obtain ⟨he'S, he'i, he'BA⟩ := Finset.mem_filter.1 he'
    obtain ⟨e, heS, hm⟩ := hclosed e' he'S
    obtain ⟨_, _, he1, _, hpar⟩ := agentMate_mem_symmDiff hm
    have hms := agentMate_symm.1 hm
    rcases hpar with ⟨he'AB, _⟩ | ⟨_, heAB⟩
    · exact absurd (Finset.mem_sdiff.1 he'AB).1 (Finset.mem_sdiff.1 he'BA).2
    · refine ⟨e, Finset.mem_filter.2 ⟨heS, he1.trans he'i, heAB⟩, ?_⟩
      simp [hms]

theorem toggle_isHeavyOnly {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {p : R} {A B : BundleAllocation n m}
    (K : Finset (Fin n × Fin m)) (hK : K ⊆ symmDiffEdges A B)
    (huniq : ∀ x y g, (x, g) ∈ symmDiff (allocEdges B) K →
      (y, g) ∈ symmDiff (allocEdges B) K → x = y)
    (hHA : IsHeavyOnly W p A) (hHB : IsHeavyOnly W p B) :
    IsHeavyOnly W p (toggleEdges B K huniq) := by
  rw [isHeavyOnly_iff]
  intro a g hg
  have hmem : (a, g) ∈ symmDiff (allocEdges B) K := by
    have := mem_allocEdges.2 hg; rwa [allocEdges_toggleEdges] at this
  rw [Finset.mem_symmDiff] at hmem
  rcases hmem with ⟨hB, _⟩ | ⟨hK', _⟩
  · exact isHeavyOnly_iff.1 hHB a g (mem_allocEdges.1 hB)
  · rcases mem_symmDiffEdges_sdiff.1 (hK hK') with hA | hB
    · exact isHeavyOnly_iff.1 hHA a g (mem_allocEdges.1 (Finset.mem_sdiff.1 hA).1)
    · exact isHeavyOnly_iff.1 hHB a g (mem_allocEdges.1 (Finset.mem_sdiff.1 hB).1)

end ToggleAccounting

/-! ### Toggling along an alternating cycle (Observation 2 / Theorem `binaryNSW`) -/

section CycleToggle

variable {n m : ℕ}

/-- Toggling `B` along an alternating cycle `vs` in `A ⊕ B` yields a valid allocation `B'` with
the exact same bundle sizes for every agent, same allocated goods, and strictly smaller distance
to `A`. -/
theorem toggle_altCycle {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {p : R}
    {A B : BundleAllocation n m} {vs : List (Fin n ⊕ Fin m)}
    (hcyc : IsTwoAllocAltCycle A B vs) :
    ∃ B' : BundleAllocation n m,
      (IsHeavyOnly W p A → IsHeavyOnly W p B → IsHeavyOnly W p B') ∧
      B'.allocatedGoods = B.allocatedGoods ∧
      (∀ i : Fin n, (B'.bundle i).card = (B.bundle i).card) ∧
      allocDist A B' < allocDist A B := by
  classical
  rw [isTwoAllocAltCycle_iff] at hcyc
  obtain ⟨hlen4, hnd, u, hhead, hw, hsd, halt, _, _, _, _, _⟩ := hcyc
  set ws := vs ++ [u]
  set es := walkEdges ws
  have hlen_e : es.length + 1 = ws.length := walkEdges_length_of_walk hw
  have hws_len : ws.length = vs.length + 1 := by simp [ws]
  have hes_len : es.length = vs.length := by omega
  have hvs_ne : vs ≠ [] := by intro h; rw [h] at hlen4; simp at hlen4
  have hu_eq : vs[0]'(by omega) = u := by
    rw [List.head?_eq_some_head hvs_ne, List.head_eq_getElem] at hhead
    exact Option.some.inj hhead
  have hws_last : ws[es.length]'(by omega) = u := by
    simp only [ws]; rw [List.getElem_append_right (by omega)]
    rw [list_getElem_congr (hj := by simp) (show es.length - vs.length = 0 by omega)]
    rfl
  have hws_lt : ∀ (r : ℕ) (hr : r < vs.length), vs[r]'hr = ws[r]'(by omega) := fun r hr =>
    (List.getElem_append_left (as := vs) (bs := [u]) hr).symm
  have hws_0 : ws[0]'(by omega) = u := by
    simp only [ws]; rw [List.getElem_append_left (by omega)]; exact hu_eq
  have hes_even : es.length % 2 = 0 := by
    have ha := isAgent_getElem_of_walk hw (k := es.length) (by omega)
    rw [hws_last, hws_0] at ha
    by_cases hm : es.length % 2 = 0
    · exact hm
    · simp only [hm, ite_false] at ha
      cases hu_b : isAgent u <;> simp [hu_b] at ha
  have hws_getElem_edge : ∀ (k : ℕ) (hk : k < es.length),
      bipEdge (ws[k]'(by omega)) (ws[k + 1]'(by omega)) = some (es[k]'hk) := fun k hk =>
    walkEdges_getElem_of_walk hw hk
  have hes_nd : es.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro k₁ k₂ hEq
    dsimp only at hEq
    have hb1 := hws_getElem_edge k₁.1 k₁.2
    have hb2 := hws_getElem_edge k₂.1 k₂.2
    rw [hEq] at hb1
    have hws_inj : ∀ (a b : ℕ) (ha : a < ws.length) (hb : b < ws.length),
        ws[a]'ha = ws[b]'hb →
          a = b ∨ (a = 0 ∧ b = vs.length) ∨ (a = vs.length ∧ b = 0) := by
      intro a b ha hb hEqv
      by_cases haL : a < vs.length <;> by_cases hbL : b < vs.length
      · rw [List.getElem_append_left haL, List.getElem_append_left hbL] at hEqv
        left; exact Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
          (a₁ := ⟨a, haL⟩) (a₂ := ⟨b, hbL⟩) hEqv)
      · have hbE : b = vs.length := by omega
        subst hbE
        have hlast_vs : ws[vs.length]'hb = u :=
          (list_getElem_congr hes_len.symm).trans hws_last
        rw [List.getElem_append_left haL, hlast_vs, ← hu_eq] at hEqv
        have ha0 : a = 0 := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
          (a₁ := ⟨a, haL⟩) (a₂ := ⟨0, by omega⟩) hEqv)
        exact Or.inr (Or.inl ⟨ha0, rfl⟩)
      · have haE : a = vs.length := by omega
        subst haE
        have hlast_vs : ws[vs.length]'ha = u :=
          (list_getElem_congr hes_len.symm).trans hws_last
        rw [hlast_vs, List.getElem_append_left hbL, ← hu_eq] at hEqv
        have hb0 : b = 0 := (Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
          (a₁ := ⟨0, by omega⟩) (a₂ := ⟨b, hbL⟩) hEqv)).symm
        exact Or.inr (Or.inr ⟨rfl, hb0⟩)
      · left; omega
    rcases mem_bipEdge_endpoints hb1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_bipEdge_endpoints hb2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rcases hws_inj k₁.1 k₂.1 (by omega) (by omega) (h1.trans h3.symm) with h | h | h
      · exact Fin.ext h
      · omega
      · omega
    · rcases hws_inj k₁.1 (k₂.1 + 1) (by omega) (by omega) (h1.trans h4.symm) with h | h | h <;>
        rcases hws_inj (k₁.1 + 1) k₂.1 (by omega) (by omega) (h2.trans h3.symm) with h' | h' | h'
      all_goals omega
    · rcases hws_inj k₁.1 (k₂.1 + 1) (by omega) (by omega) (h1.trans h4.symm) with h | h | h <;>
        rcases hws_inj (k₁.1 + 1) k₂.1 (by omega) (by omega) (h2.trans h3.symm) with h' | h' | h'
      all_goals omega
    · rcases hws_inj k₁.1 k₂.1 (by omega) (by omega) (h1.trans h3.symm) with h | h | h
      · exact Fin.ext h
      · omega
      · omega
  let K : Finset (Fin n × Fin m) := es.toFinset
  have hK_sub : K ⊆ symmDiffEdges A B := fun e he => hsd e (List.mem_toFinset.1 he)
  have hK_ne : K.Nonempty := ⟨es[0]'(by omega), List.mem_toFinset.2 (List.getElem_mem _)⟩
  have hhas_good_mate : ∀ e ∈ K, ∃ e' ∈ K, goodMate A B e = some e' := by
    intro e he
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 he)
    have hbe := hws_getElem_edge k hk
    rw [hke] at hbe
    have hother : ∃ (k' : ℕ) (hk' : k' < es.length), k' ≠ k ∧ (es[k']'hk').2 = e.2 := by
      rcases mem_bipEdge_endpoints hbe with ⟨_, hv⟩ | ⟨hv, _⟩
      · by_cases hlast : k + 1 = es.length
        · have h0 : ws[0]'(by omega) = Sum.inr e.2 :=
            hws_0.trans (hws_last.symm.trans ((list_getElem_congr hlast.symm).trans hv))
          have hb0 := hws_getElem_edge 0 (by omega)
          rw [h0] at hb0
          rcases mem_bipEdge_endpoints hb0 with ⟨ha, _⟩ | ⟨hg, _⟩
          · cases ha
          · exact ⟨0, by omega, by omega, (Sum.inr.inj hg).symm⟩
        · have hb1 := hws_getElem_edge (k + 1) (by omega)
          rw [hv] at hb1
          rcases mem_bipEdge_endpoints hb1 with ⟨ha, _⟩ | ⟨hg, _⟩
          · cases ha
          · exact ⟨k + 1, by omega, by omega, (Sum.inr.inj hg).symm⟩
      · by_cases hk0 : k = 0
        · subst hk0
          have hL : ws[es.length - 1 + 1]'(by omega) = Sum.inr e.2 :=
            (list_getElem_congr (show es.length - 1 + 1 = es.length by omega)).trans
              (hws_last.trans (hws_0.symm.trans hv))
          have hbL := hws_getElem_edge (es.length - 1) (by omega)
          rw [hL] at hbL
          rcases mem_bipEdge_endpoints hbL with ⟨_, hg⟩ | ⟨_, ha⟩
          · exact ⟨es.length - 1, by omega, by omega, (Sum.inr.inj hg).symm⟩
          · cases ha
        · have hk1 : ws[k - 1 + 1]'(by omega) = Sum.inr e.2 :=
            (list_getElem_congr (show k - 1 + 1 = k by omega)).trans hv
          have hb1 := hws_getElem_edge (k - 1) (by omega)
          rw [hk1] at hb1
          rcases mem_bipEdge_endpoints hb1 with ⟨_, hg⟩ | ⟨_, ha⟩
          · exact ⟨k - 1, by omega, by omega, (Sum.inr.inj hg).symm⟩
          · cases ha
    obtain ⟨k', hk', hne, hg'⟩ := hother
    set e' := es[k']'hk'
    have hne_e : e' ≠ e := fun hEq =>
      hne (Fin.mk.inj (List.nodup_iff_injective_getElem.1 hes_nd
        (a₁ := ⟨k', hk'⟩) (a₂ := ⟨k, hk⟩) (hEq.trans hke.symm)))
    have he'K : e' ∈ K := List.mem_toFinset.2 (List.getElem_mem _)
    refine ⟨e', he'K, ?_⟩
    unfold goodMate; dsimp only
    rcases mem_symmDiffEdges_sdiff.1 (hK_sub he) with h1A | h1B
    · rw [ite_eq_left h1A]
      rcases mem_symmDiffEdges_sdiff.1 (hK_sub he'K) with h2A | h2B
      · exfalso
        have := A.eq_of_mem_bundle (mem_allocEdges.1 (Finset.mem_sdiff.1 h2A).1)
          (hg'.symm ▸ mem_allocEdges.1 (Finset.mem_sdiff.1 h1A).1)
        exact hne_e (Prod.ext this hg')
      · have hmem : e' ∈ (allocEdges B \ allocEdges A).filter fun x => x.2 = e.2 :=
          Finset.mem_filter.2 ⟨h2B, hg'⟩
        cases hlist : ((allocEdges B \ allocEdges A).filter fun x => x.2 = e.2).toList with
        | nil => have := Finset.mem_toList.2 hmem; rw [hlist] at this; cases this
        | cons z _ =>
          have hz := Finset.mem_toList.1 (hlist ▸ List.mem_cons_self)
          simp [goodMate_unique_in_B hz hmem]
    · have hnA : e ∉ allocEdges A \ allocEdges B := fun h =>
        (Finset.mem_sdiff.1 h1B).2 (Finset.mem_sdiff.1 h).1
      rw [ite_eq_right hnA, ite_eq_left h1B]
      rcases mem_symmDiffEdges_sdiff.1 (hK_sub he'K) with h2A | h2B
      · have hmem : e' ∈ (allocEdges A \ allocEdges B).filter fun x => x.2 = e.2 :=
          Finset.mem_filter.2 ⟨h2A, hg'⟩
        cases hlist : ((allocEdges A \ allocEdges B).filter fun x => x.2 = e.2).toList with
        | nil => have := Finset.mem_toList.2 hmem; rw [hlist] at this; cases this
        | cons z _ =>
          have hz := Finset.mem_toList.1 (hlist ▸ List.mem_cons_self)
          simp [goodMate_unique_in_A hz hmem]
      · exfalso
        have := B.eq_of_mem_bundle (mem_allocEdges.1 (Finset.mem_sdiff.1 h2B).1)
          (hg'.symm ▸ mem_allocEdges.1 (Finset.mem_sdiff.1 h1B).1)
        exact hne_e (Prod.ext this hg')
  have hgood_closed : ∀ e ∈ K, ∀ e', goodMate A B e = some e' → e' ∈ K := fun e he e' hm => by
    obtain ⟨e'', he''K, hm'⟩ := hhas_good_mate e he
    rwa [Option.some.inj (hm.symm.trans hm')]
  have huniq := toggle_pair_good_uniq K hK_sub hgood_closed
  let B' := toggleEdges B K huniq
  have hagent_bal (i : Fin n) :
      (K.filter fun e => e.1 = i ∧ e ∈ allocEdges B \ allocEdges A).card =
        (K.filter fun e => e.1 = i ∧ e ∈ allocEdges A \ allocEdges B).card := by
    by_cases hi_vs : Sum.inl i ∈ vs
    · obtain ⟨idx, hidx, hvs_idx⟩ := List.mem_iff_getElem.1 hi_vs
      have hws_idx : ws[idx]'(by omega) = Sum.inl i := by
        simp [ws, List.getElem_append_left hidx, hvs_idx]
      have hk_pair : ∃ (k1 k2 : ℕ) (hk1 : k1 < es.length) (hk2 : k2 < es.length),
          (es[k1]'hk1).1 = i ∧ (es[k2]'hk2).1 = i ∧
          ((k1 % 2 = 0) ↔ (k2 % 2 ≠ 0)) ∧
          (∀ e ∈ K, e.1 = i → e = es[k1]'hk1 ∨ e = es[k2]'hk2) := by
        have h1_fst : (es[idx]'(by omega)).1 = i := by
          have hb := hws_getElem_edge idx (by omega); rw [hws_idx] at hb
          rcases mem_bipEdge_endpoints hb with ⟨ha, _⟩ | ⟨hg, _⟩
          · exact (Sum.inl.inj ha).symm
          · cases hg
        by_cases h0 : idx = 0
        · subst h0
          have h2_fst : (es[es.length - 1]'(by omega)).1 = i := by
            have hb := hws_getElem_edge (es.length - 1) (by omega)
            have hsucc : ws[es.length - 1 + 1]'(by omega) = Sum.inl i :=
              (list_getElem_congr (show es.length - 1 + 1 = es.length by omega)).trans
                (hws_last.trans (hws_0.symm.trans hws_idx))
            rw [hsucc] at hb
            rcases mem_bipEdge_endpoints hb with ⟨_, hg⟩ | ⟨_, ha⟩
            · cases hg
            · exact (Sum.inl.inj ha).symm
          refine ⟨0, es.length - 1, by omega, by omega, h1_fst, h2_fst, by omega, ?_⟩
          intro e heK he1
          obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 heK)
          have hb := hws_getElem_edge q hq
          rcases mem_bipEdge_endpoints hb with ⟨ha, _⟩ | ⟨_, ha⟩
          · rw [he1] at ha
            have hq0 : q = 0 := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
              (a₁ := ⟨q, by omega⟩) (a₂ := ⟨0, hidx⟩)
              (by dsimp only; rw [hws_lt q (by omega), ha, ← hvs_idx]))
            left; exact list_getElem_congr hq0
          · rw [he1] at ha
            by_cases hqL : q + 1 = vs.length
            · right; exact list_getElem_congr (by omega)
            · have hq1 : q + 1 = 0 := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
                (a₁ := ⟨q + 1, by omega⟩) (a₂ := ⟨0, hidx⟩)
                (by dsimp only; rw [hws_lt (q + 1) (by omega), ha, ← hvs_idx]))
              omega
        · have h2_fst : (es[idx - 1]'(by omega)).1 = i := by
            have hb := hws_getElem_edge (idx - 1) (by omega)
            have hsucc : ws[idx - 1 + 1]'(by omega) = Sum.inl i :=
              (list_getElem_congr (show idx - 1 + 1 = idx by omega)).trans hws_idx
            rw [hsucc] at hb
            rcases mem_bipEdge_endpoints hb with ⟨_, hg⟩ | ⟨_, ha⟩
            · cases hg
            · exact (Sum.inl.inj ha).symm
          refine ⟨idx, idx - 1, by omega, by omega, h1_fst, h2_fst, by omega, ?_⟩
          intro e heK he1
          obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 heK)
          have hb := hws_getElem_edge q hq
          rcases mem_bipEdge_endpoints hb with ⟨ha, _⟩ | ⟨_, ha⟩
          · rw [he1] at ha
            have hq_idx : q = idx := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
              (a₁ := ⟨q, by omega⟩) (a₂ := ⟨idx, hidx⟩)
              (by dsimp only; rw [hws_lt q (by omega), ha, ← hvs_idx]))
            left; exact list_getElem_congr hq_idx
          · rw [he1] at ha
            by_cases hqL : q + 1 = vs.length
            · have hidx0 : idx = 0 := (Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
                (a₁ := ⟨0, by omega⟩) (a₂ := ⟨idx, hidx⟩)
                (by
                  dsimp only
                  have hlast_q : ws[q + 1]'(by omega) = u :=
                    (list_getElem_congr (show q + 1 = es.length by omega)).trans hws_last
                  rw [hu_eq, ← hlast_q, ha, ← hvs_idx]))).symm
              exact absurd hidx0 h0
            · have hq1_idx : q + 1 = idx := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
                (a₁ := ⟨q + 1, by omega⟩) (a₂ := ⟨idx, hidx⟩)
                (by dsimp only; rw [hws_lt (q + 1) (by omega), ha, ← hvs_idx]))
              right; exact list_getElem_congr (by omega)
      obtain ⟨k1, k2, hk1, hk2, h1_fst, h2_fst, hpar_diff, h_only⟩ := hk_pair
      have hopp : (es[k1]'hk1 ∈ allocEdges A \ allocEdges B) ↔
          (es[k2]'hk2 ∉ allocEdges A \ allocEdges B) := by
        have hp1 := edgesAlternate_parity halt hk1
        have hp2 := edgesAlternate_parity halt hk2
        by_cases h1 : k1 % 2 = 0
        · have h2 : k2 % 2 ≠ 0 := hpar_diff.1 h1
          simp only [h1, h2, ↓reduceIte] at hp1 hp2; tauto
        · have h2 : k2 % 2 = 0 := by by_contra hn; exact h1 (hpar_diff.2 hn)
          simp only [h1, h2, ↓reduceIte] at hp1 hp2; tauto
      have he1_sd := hsd (es[k1]'hk1) (List.getElem_mem _)
      have he2_sd := hsd (es[k2]'hk2) (List.getElem_mem _)
      have hK1 : es[k1]'hk1 ∈ K := List.mem_toFinset.2 (List.getElem_mem _)
      have hK2 : es[k2]'hk2 ∈ K := List.mem_toFinset.2 (List.getElem_mem _)
      by_cases h1AB : es[k1]'hk1 ∈ allocEdges A \ allocEdges B
      · have h2BA : es[k2]'hk2 ∈ allocEdges B \ allocEdges A := by
          rcases mem_symmDiffEdges_sdiff.1 he2_sd with h | h
          · exact absurd h (hopp.1 h1AB)
          · exact h
        have hsetA : K.filter (fun e => e.1 = i ∧ e ∈ allocEdges A \ allocEdges B) =
            {es[k1]'hk1} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨heK, he1, heAB⟩ => (h_only e heK he1).elim id
              fun h => absurd (h ▸ heAB) (hopp.1 h1AB),
            fun h => h ▸ ⟨hK1, h1_fst, h1AB⟩⟩
        have hsetB : K.filter (fun e => e.1 = i ∧ e ∈ allocEdges B \ allocEdges A) =
            {es[k2]'hk2} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨heK, he1, heBA⟩ => (h_only e heK he1).elim
              (fun h => absurd (Finset.mem_sdiff.1 (h ▸ heBA)).1 (Finset.mem_sdiff.1 h1AB).2) id,
            fun h => h ▸ ⟨hK2, h2_fst, h2BA⟩⟩
        rw [hsetA, hsetB, Finset.card_singleton, Finset.card_singleton]
      · have h1BA : es[k1]'hk1 ∈ allocEdges B \ allocEdges A := by
          rcases mem_symmDiffEdges_sdiff.1 he1_sd with h | h
          · exact absurd h h1AB
          · exact h
        have h2AB : es[k2]'hk2 ∈ allocEdges A \ allocEdges B := by
          by_contra h; exact h1AB (hopp.2 h)
        have hsetA : K.filter (fun e => e.1 = i ∧ e ∈ allocEdges A \ allocEdges B) =
            {es[k2]'hk2} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨heK, he1, heAB⟩ => (h_only e heK he1).elim
              (fun h => absurd (h ▸ heAB) h1AB) id,
            fun h => h ▸ ⟨hK2, h2_fst, h2AB⟩⟩
        have hsetB : K.filter (fun e => e.1 = i ∧ e ∈ allocEdges B \ allocEdges A) =
            {es[k1]'hk1} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨heK, he1, heBA⟩ => (h_only e heK he1).elim id
              fun h => absurd (Finset.mem_sdiff.1 (h ▸ heBA)).1 (Finset.mem_sdiff.1 h2AB).2,
            fun h => h ▸ ⟨hK1, h1_fst, h1BA⟩⟩
        rw [hsetA, hsetB, Finset.card_singleton, Finset.card_singleton]
    · have hnone : ∀ e ∈ K, e.1 ≠ i := fun e heK he1 => by
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 heK)
        have hb := hws_getElem_edge q hq
        rcases mem_bipEdge_endpoints hb with ⟨ha, _⟩ | ⟨_, ha⟩
        · rw [he1] at ha
          exact hi_vs (by
            have := List.getElem_mem (l := vs) (n := q) (by omega)
            rwa [hws_lt q (by omega), ha] at this)
        · rw [he1] at ha
          by_cases hqL : q + 1 = vs.length
          · exact hi_vs (by
              have hu_i : u = Sum.inl i :=
                hws_last.symm.trans
                  ((list_getElem_congr (show es.length = q + 1 by omega)).trans ha)
              rw [← hu_i, ← hu_eq]; exact List.getElem_mem _)
          · exact hi_vs (by
              have := List.getElem_mem (l := vs) (n := q + 1) (by omega)
              rwa [hws_lt (q + 1) (by omega), ha] at this)
      rw [Finset.filter_eq_empty_iff.2 fun e he h => hnone e he h.1,
        Finset.filter_eq_empty_iff.2 fun e he h => hnone e he h.1]
  refine ⟨B', fun hHA hHB => toggle_isHeavyOnly K hK_sub huniq hHA hHB, ?_, ?_, ?_⟩
  · ext g
    simp only [BundleAllocation.mem_allocatedGoods, ← mem_allocEdges, B', allocEdges_toggleEdges,
      Finset.mem_symmDiff]
    by_cases hgK : ∃ a, (a, g) ∈ K
    · obtain ⟨a, ha⟩ := hgK
      obtain ⟨e', he'K, hmate⟩ := hhas_good_mate (a, g) ha
      obtain ⟨_, _, he'g, _, hpar⟩ := goodMate_mem_symmDiff hmate
      have he'p : (e'.1, g) = e' := Prod.ext rfl he'g.symm
      rcases hpar with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · exact ⟨fun _ => ⟨e'.1, he'p.symm ▸ (Finset.mem_sdiff.1 hB).1⟩,
          fun _ => ⟨a, Or.inr ⟨ha, (Finset.mem_sdiff.1 hA).2⟩⟩⟩
      · exact ⟨fun _ => ⟨a, (Finset.mem_sdiff.1 hB).1⟩,
          fun _ => ⟨e'.1, Or.inr ⟨he'p.symm ▸ he'K, he'p.symm ▸ (Finset.mem_sdiff.1 hA).2⟩⟩⟩
    · push Not at hgK
      exact ⟨fun ⟨a, h⟩ => h.elim (fun h1 => ⟨a, h1.1⟩) (fun h2 => absurd h2.1 (hgK a)),
        fun ⟨a, ha⟩ => ⟨a, Or.inl ⟨ha, hgK a⟩⟩⟩
  · intro i
    have hb := toggle_card_balance K hK_sub huniq i
    have ha := hagent_bal i
    dsimp only [B']
    omega
  · rw [allocDist_comm A B', allocDist_comm A B,
      allocDist_toggleEdges_subset B A K (symmDiffEdges_comm A B ▸ hK_sub)]
    have hpos : 0 < K.card := Finset.card_pos.2 hK_ne
    have hle : K.card ≤ allocDist B A := by
      rw [allocDist_eq_card]; exact Finset.card_le_card (symmDiffEdges_comm A B ▸ hK_sub)
    omega

end CycleToggle

/-! ### Alternating trail tracing and cycle extraction on revisit -/

section TrailTracing

variable {n m : ℕ}

/-- Alternating step flag at index `k` starting from `b0`: `b0` on even `k`, `!b0` on odd `k`. -/
def stepFlag (b0 : Bool) (k : ℕ) : Bool :=
  if k % 2 = 0 then b0 else !b0

@[simp]
theorem stepFlag_zero (b0 : Bool) : stepFlag b0 0 = b0 := by
  simp [stepFlag]

theorem stepFlag_of_even (b0 : Bool) {k : ℕ} (hk : k % 2 = 0) : stepFlag b0 k = b0 := by
  simp [stepFlag, hk]

theorem stepFlag_of_odd (b0 : Bool) {k : ℕ} (hk : k % 2 ≠ 0) : stepFlag b0 k = !b0 := by
  simp [stepFlag, hk]

theorem stepFlag_succ (b0 : Bool) (k : ℕ) :
    stepFlag b0 (k + 1) = !(stepFlag b0 k) := by
  unfold stepFlag
  cases b0 <;> by_cases hm : k % 2 = 0 <;> simp [hm] <;> omega

/-- Alternating next-edge map: `goodMate` when `b = true`, `agentMate` when `b = false`. -/
noncomputable def altNext (A B : BundleAllocation n m) (b : Bool) (e : Fin n × Fin m) :
    Option (Fin n × Fin m) :=
  if b then goodMate A B e else agentMate A B e

@[simp]
theorem altNext_true (A B : BundleAllocation n m) (e : Fin n × Fin m) :
    altNext A B true e = goodMate A B e := by rfl

@[simp]
theorem altNext_false (A B : BundleAllocation n m) (e : Fin n × Fin m) :
    altNext A B false e = agentMate A B e := by rfl

theorem altNext_symm {A B : BundleAllocation n m} {b : Bool} {e e' : Fin n × Fin m} :
    altNext A B b e = some e' ↔ altNext A B b e' = some e := by
  cases b
  · exact agentMate_symm
  · exact goodMate_symm

theorem altNext_mem_sd {A B : BundleAllocation n m} {b : Bool} {e e' : Fin n × Fin m}
    (h : altNext A B b e = some e') : e' ∈ symmDiffEdges A B := by
  cases b
  · exact (agentMate_mem_symmDiff h).2.1
  · exact (goodMate_mem_symmDiff h).2.1

theorem altNext_ne {A B : BundleAllocation n m} {b : Bool} {e e' : Fin n × Fin m}
    (h : altNext A B b e = some e') : e' ≠ e := by
  cases b
  · intro hEq; exact (agentMate_mem_symmDiff h).2.2.2.1 (congrArg Prod.snd hEq)
  · intro hEq; exact (goodMate_mem_symmDiff h).2.2.2.1 (congrArg Prod.fst hEq)

theorem altNext_parity {A B : BundleAllocation n m} {b : Bool} {e e' : Fin n × Fin m}
    (h : altNext A B b e = some e') :
    (e ∈ allocEdges A \ allocEdges B) ↔ (e' ∉ allocEdges A \ allocEdges B) := by
  have hpar : (e ∈ allocEdges A \ allocEdges B ∧ e' ∈ allocEdges B \ allocEdges A) ∨
      (e ∈ allocEdges B \ allocEdges A ∧ e' ∈ allocEdges A \ allocEdges B) := by
    cases b
    · exact (agentMate_mem_symmDiff h).2.2.2.2
    · exact (goodMate_mem_symmDiff h).2.2.2.2
  rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ h' => (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h').1, fun _ => h1⟩
  · exact ⟨fun h' => absurd (Finset.mem_sdiff.1 h').1 (Finset.mem_sdiff.1 h1).2,
      fun h' => absurd h2 h'⟩

/-- Follow alternating involutions forward from `acc` with fixed initial flag `b0`. -/
noncomputable def traceTrail (A B : BundleAllocation n m) (b0 : Bool) :
    ℕ → List (Fin n × Fin m) → List (Fin n × Fin m)
  | 0, acc => acc
  | fuel + 1, acc =>
    match acc.getLast? with
    | none => acc
    | some cur =>
      match altNext A B (stepFlag b0 (acc.length - 1)) cur with
      | none => acc
      | some nxt =>
        if nxt ∈ acc then acc
        else traceTrail A B b0 fuel (acc ++ [nxt])

private theorem traceTrail_zero (A B : BundleAllocation n m) (b0 : Bool)
    (acc : List (Fin n × Fin m)) : traceTrail A B b0 0 acc = acc := by rfl

private theorem traceTrail_succ_eq (A B : BundleAllocation n m) (b0 : Bool) (f : ℕ)
    (acc : List (Fin n × Fin m)) (hne : acc ≠ []) :
    traceTrail A B b0 (f + 1) acc =
      match altNext A B (stepFlag b0 (acc.length - 1)) (acc.getLast hne) with
      | none => acc
      | some nxt =>
        if nxt ∈ acc then acc
        else traceTrail A B b0 f (acc ++ [nxt]) := by
  conv_lhs => unfold traceTrail
  rw [List.getLast?_eq_some_getLast hne]

theorem traceTrail_head? {A B : BundleAllocation n m} (b0 : Bool) :
    ∀ (f : ℕ) (acc : List (Fin n × Fin m)), acc ≠ [] →
      (traceTrail A B b0 f acc).head? = acc.head? := by
  intro f
  induction f with
  | zero => intro acc _; rfl
  | succ f ih =>
    intro acc hne
    rw [traceTrail_succ_eq A B b0 f acc hne]
    cases altNext A B (stepFlag b0 (acc.length - 1)) (acc.getLast hne) with
    | none => rfl
    | some nxt =>
      dsimp only
      split_ifs
      · rfl
      · rw [ih (acc ++ [nxt]) (by simp), List.head?_append_of_ne_nil _ hne]

private theorem traceTrail_spec_aux {A B : BundleAllocation n m} (b0 : Bool) :
    ∀ (fuel : ℕ) (acc res : List (Fin n × Fin m)),
      res = traceTrail A B b0 fuel acc →
      acc ≠ [] →
      acc.Nodup →
      (∀ e ∈ acc, e ∈ symmDiffEdges A B) →
      (∀ (k : ℕ) (hk : k + 1 < acc.length),
        altNext A B (stepFlag b0 k) (acc[k]'(by omega)) = some (acc[k + 1]'hk)) →
      res ≠ [] ∧
      res.Nodup ∧
      (∀ e ∈ res, e ∈ symmDiffEdges A B) ∧
      acc.length ≤ res.length ∧
      (∀ e ∈ acc, e ∈ res) ∧
      (∀ (k : ℕ) (hk : k + 1 < res.length),
        altNext A B (stepFlag b0 k) (res[k]'(by omega)) = some (res[k + 1]'hk)) ∧
      (res.length < acc.length + fuel →
        ∀ last, res.getLast? = some last →
          match altNext A B (stepFlag b0 (res.length - 1)) last with
          | none => True
          | some nxt => nxt ∈ res) := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc res hres hne hnd hsd hlink
    rw [traceTrail_zero] at hres; subst hres
    exact ⟨hne, hnd, hsd, le_rfl, fun _ h => h, hlink, fun hlt => by omega⟩
  | succ fuel ih =>
    intro acc res hres hne hnd hsd hlink
    have hlast_eq : acc.getLast? = some (acc.getLast hne) := List.getLast?_eq_some_getLast hne
    have hstep := traceTrail_succ_eq A B b0 fuel acc hne
    cases hnxt : altNext A B (stepFlag b0 (acc.length - 1)) (acc.getLast hne) with
    | none =>
      rw [hnxt] at hstep
      have hEqRes : res = acc := hres.trans hstep
      clear hres hstep; subst res
      refine ⟨hne, hnd, hsd, le_rfl, fun _ h => h, hlink, fun _ last hlast => ?_⟩
      have hEq : last = acc.getLast hne := Option.some.inj (hlast.symm.trans hlast_eq)
      rw [hEq, hnxt]; trivial
    | some nxt =>
      rw [hnxt] at hstep
      dsimp only at hstep
      by_cases hmem : nxt ∈ acc
      · rw [ite_eq_left hmem] at hstep
        have hEqRes : res = acc := hres.trans hstep
        clear hres hstep; subst res
        refine ⟨hne, hnd, hsd, le_rfl, fun _ h => h, hlink, fun _ last hlast => ?_⟩
        have hEq : last = acc.getLast hne := Option.some.inj (hlast.symm.trans hlast_eq)
        rw [hEq, hnxt]; exact hmem
      · rw [ite_eq_right hmem] at hstep
        have hEqRes : res = traceTrail A B b0 fuel (acc ++ [nxt]) := hres.trans hstep
        have hne' : acc ++ [nxt] ≠ [] := by simp
        have hnd' : (acc ++ [nxt]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy =>
            hmem (by simp only [List.mem_singleton] at hy; rwa [← hy, ← hxy])⟩
        have hsd' : ∀ e ∈ acc ++ [nxt], e ∈ symmDiffEdges A B := fun e he => by
          rcases List.mem_append.1 he with h1 | h2
          · exact hsd e h1
          · simp only [List.mem_singleton] at h2; exact h2 ▸ altNext_mem_sd hnxt
        have hlink' : ∀ (k : ℕ) (hk : k + 1 < (acc ++ [nxt]).length),
            altNext A B (stepFlag b0 k) ((acc ++ [nxt])[k]'(by omega)) =
              some ((acc ++ [nxt])[k + 1]'hk) := by
          intro k hk
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hkl : k + 1 < acc.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hkl]
            exact hlink k hkl
          · have hkE : k = acc.length - 1 := by omega
            subst hkE
            have hpos : 0 < acc.length := List.length_pos_of_ne_nil hne
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            rw [list_getElem_congr (hj := by simp)
              (show acc.length - 1 + 1 - acc.length = 0 by omega)]
            simp only [List.getElem_singleton]
            rwa [← List.getLast_eq_getElem hne]
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih (acc ++ [nxt]) res hEqRes hne' hnd' hsd' hlink'
        refine ⟨r1, r2, r3, ?_, fun e he => r5 e (List.mem_append_left _ he), r6, fun hlt => ?_⟩
        · simp only [List.length_append, List.length_singleton] at r4; omega
        · exact r7 (by simp only [List.length_append, List.length_singleton]; omega)

theorem traceTrail_spec {A B : BundleAllocation n m} (b0 : Bool)
    (fuel : ℕ) (acc : List (Fin n × Fin m))
    (hne : acc ≠ []) (hnd : acc.Nodup)
    (hsd : ∀ e ∈ acc, e ∈ symmDiffEdges A B)
    (hlink : ∀ (k : ℕ) (hk : k + 1 < acc.length),
      altNext A B (stepFlag b0 k) (acc[k]'(by omega)) = some (acc[k + 1]'hk)) :
    let res := traceTrail A B b0 fuel acc
    res ≠ [] ∧
    res.Nodup ∧
    (∀ e ∈ res, e ∈ symmDiffEdges A B) ∧
    acc.length ≤ res.length ∧
    (∀ e ∈ acc, e ∈ res) ∧
    (∀ (k : ℕ) (hk : k + 1 < res.length),
      altNext A B (stepFlag b0 k) (res[k]'(by omega)) = some (res[k + 1]'hk)) ∧
    (res.length < acc.length + fuel →
      ∀ last, res.getLast? = some last →
        match altNext A B (stepFlag b0 (res.length - 1)) last with
        | none => True
        | some nxt => nxt ∈ res) :=
  traceTrail_spec_aux b0 fuel acc _ rfl hne hnd hsd hlink

/-- Vertex list corresponding to an edge trail `es` starting with step flag `b0`. -/
def trailVertices (b0 : Bool) (es : List (Fin n × Fin m)) (hne : es ≠ []) :
    List (Fin n ⊕ Fin m) :=
  let e0 := es[0]'(List.length_pos_of_ne_nil hne)
  (if b0 then Sum.inl e0.1 else Sum.inr e0.2) ::
    (es.zipIdx.map fun ⟨e, k⟩ => if stepFlag b0 k then Sum.inr e.2 else Sum.inl e.1)

@[simp]
theorem trailVertices_length (b0 : Bool) (es : List (Fin n × Fin m)) (hne : es ≠ []) :
    (trailVertices b0 es hne).length = es.length + 1 := by
  simp [trailVertices]

theorem trailVertices_head? (b0 : Bool) (es : List (Fin n × Fin m)) (hne : es ≠ []) :
    (trailVertices b0 es hne).head? =
      some (if b0 then Sum.inl (es[0]'(List.length_pos_of_ne_nil hne)).1
        else Sum.inr (es[0]'(List.length_pos_of_ne_nil hne)).2) := by
  simp [trailVertices]

theorem trailVertices_getLast? (b0 : Bool) (es : List (Fin n × Fin m)) (hne : es ≠ []) :
    (trailVertices b0 es hne).getLast? =
      some (if stepFlag b0 (es.length - 1) then Sum.inr (es.getLast hne).2
        else Sum.inl (es.getLast hne).1) := by
  have hpos : 0 < es.length := List.length_pos_of_ne_nil hne
  have hne_v : trailVertices b0 es hne ≠ [] := by simp [trailVertices]
  rw [List.getLast?_eq_some_getLast hne_v]
  congr 1
  rw [List.getLast_eq_getElem]
  have hlen_v : (trailVertices b0 es hne).length = es.length + 1 := trailVertices_length b0 es hne
  rw [list_getElem_congr (hj := by omega)
    (show (trailVertices b0 es hne).length - 1 = (es.length - 1) + 1 by omega)]
  simp [trailVertices, List.getLast_eq_getElem]

theorem trailVertices_walk {A B : BundleAllocation n m} (b0 : Bool)
    (es : List (Fin n × Fin m)) (hne : es ≠ [])
    (hlink : ∀ (k : ℕ) (hk : k + 1 < es.length),
      altNext A B (stepFlag b0 k) (es[k]'(by omega)) = some (es[k + 1]'hk)) :
    IsBipartiteWalk (trailVertices b0 es hne) ∧
      walkEdges (trailVertices b0 es hne) = es ∧
      EdgesAlternate (allocEdges A \ allocEdges B) es := by
  have hlen : (trailVertices b0 es hne).length = es.length + 1 := trailVertices_length b0 es hne
  have hstep : ∀ (k : ℕ) (hk : k < es.length),
      bipEdge ((trailVertices b0 es hne)[k]'(by omega))
        ((trailVertices b0 es hne)[k + 1]'(by omega)) = some (es[k]'hk) := by
    intro k hk
    cases k with
    | zero =>
      simp only [trailVertices, List.getElem_cons_zero, List.getElem_cons_succ,
        List.getElem_map, List.getElem_zipIdx, zero_add, stepFlag, Nat.zero_mod, ↓reduceIte]
      cases b0 <;> simp
    | succ k' =>
      have hl := hlink k' hk
      simp only [trailVertices, List.getElem_cons_succ, List.getElem_map, List.getElem_zipIdx,
        zero_add]
      rw [stepFlag_succ]
      cases hf : stepFlag b0 k'
      · rw [hf] at hl
        have h1 := (agentMate_mem_symmDiff hl).2.2.1
        simp [← h1]
      · rw [hf] at hl
        have h2 := (goodMate_mem_symmDiff hl).2.2.1
        simp [← h2]
  obtain ⟨hw, he⟩ := isBipartiteWalk_of_getElem (trailVertices b0 es hne) es hlen hstep
  exact ⟨hw, he, edgesAlternate_of_getElem es fun k hk => altNext_parity (hlink k hk)⟩

/-- If `traceTrail` hits an already-visited edge `nxt ∈ es`, then `A ⊕ B` has a vertex-simple
alternating cycle `IsTwoAllocAltCycle A B`. -/
theorem exists_cycle_of_loop {A B : BundleAllocation n m} (b0 : Bool)
    (es : List (Fin n × Fin m)) (hne : es ≠ []) (hnd : es.Nodup)
    (hsd : ∀ e ∈ es, e ∈ symmDiffEdges A B)
    (hlink : ∀ (k : ℕ) (hk : k + 1 < es.length),
      altNext A B (stepFlag b0 k) (es[k]'(by omega)) = some (es[k + 1]'hk))
    {nxt : Fin n × Fin m} (hmem : nxt ∈ es)
    (hstep : altNext A B (stepFlag b0 (es.length - 1)) (es.getLast hne) = some nxt) :
    ∃ cyc : List (Fin n ⊕ Fin m), IsTwoAllocAltCycle A B cyc := by
  have hpos : 0 < es.length := List.length_pos_of_ne_nil hne
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hmem
  have hlast_eq : es[es.length - 1]'(by omega) = es.getLast hne :=
    (List.getLast_eq_getElem hne).symm
  have hj0 : j = 0 := by
    by_contra hne0
    have hj_prev : j - 1 + 1 < es.length := by omega
    have hprev := hlink (j - 1) hj_prev
    have hidx : j - 1 + 1 = j := by omega
    have hprev' : altNext A B (stepFlag b0 (j - 1)) (es[j - 1]'(by omega)) = some nxt := by
      simpa [hidx, hje] using hprev
    by_cases hfl : stepFlag b0 (es.length - 1) = stepFlag b0 (j - 1)
    · rw [hfl] at hstep
      have hEq := Option.some.inj ((altNext_symm.1 hstep).symm.trans (altNext_symm.1 hprev'))
      have hEq' : es[es.length - 1]'(by omega) = es[j - 1]'(by omega) := hlast_eq.trans hEq
      have := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
        (a₁ := ⟨es.length - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩) hEq')
      omega
    · have hfl' : stepFlag b0 (es.length - 1) = stepFlag b0 j := by
        have h1 := stepFlag_succ b0 (j - 1)
        rw [hidx] at h1
        cases hs1 : stepFlag b0 (es.length - 1) <;> cases hs2 : stepFlag b0 (j - 1) <;>
          simp_all
      by_cases hjL : j + 1 < es.length
      · have hnext := hlink j hjL
        rw [hje, ← hfl'] at hnext
        have hEq := Option.some.inj ((altNext_symm.1 hstep).symm.trans hnext)
        have hEq' : es[es.length - 1]'(by omega) = es[j + 1]'hjL := hlast_eq.trans hEq
        have := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
          (a₁ := ⟨es.length - 1, by omega⟩) (a₂ := ⟨j + 1, hjL⟩) hEq')
        have h2 := stepFlag_succ b0 j
        rw [← this] at h2
        cases h : stepFlag b0 j <;> simp_all
      · have hjE : j = es.length - 1 := by omega
        subst hjE
        exact altNext_ne hstep (hje.symm.trans hlast_eq)
  subst hj0
  have hflag_opp : stepFlag b0 (es.length - 1) = !b0 := by
    by_contra hne_opp
    have hfl : stepFlag b0 (es.length - 1) = b0 := by
      cases hs : stepFlag b0 (es.length - 1) <;> cases b0 <;> simp_all
    by_cases hlen1 : es.length = 1
    · have : es.getLast hne = nxt := by
        rw [List.getLast_eq_getElem, ← hje]; congr 1; omega
      exact altNext_ne hstep this.symm
    · have h0 := hlink 0 (by omega)
      have h0' : altNext A B b0 nxt = some (es[1]'(by omega)) := by
        simpa [stepFlag, hje] using h0
      rw [hfl] at hstep
      have hEq := Option.some.inj ((altNext_symm.1 hstep).symm.trans h0')
      have hEq' : es[es.length - 1]'(by omega) = es[1]'(by omega) := hlast_eq.trans hEq
      have heqL := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
        (a₁ := ⟨es.length - 1, by omega⟩) (a₂ := ⟨1, by omega⟩) hEq')
      rw [heqL] at hfl
      simp [stepFlag] at hfl
  obtain ⟨hw, he, halt⟩ := trailVertices_walk b0 es hne hlink
  refine exists_cycle_of_not_nodup_vertices hw
    (by rw [he]; exact hnd) (by rw [he]; exact hsd) (by rw [he]; exact halt) ?_
  intro hnd_v
  have hlen_v : (trailVertices b0 es hne).length = es.length + 1 := trailVertices_length b0 es hne
  have hlast_v : (trailVertices b0 es hne)[es.length]'(by omega) =
      if stepFlag b0 (es.length - 1) then Sum.inr (es[es.length - 1]'(by omega)).2
      else Sum.inl (es[es.length - 1]'(by omega)).1 := by
    rw [list_getElem_congr (hj := by omega) (show es.length = (es.length - 1) + 1 by omega)]
    simp [trailVertices]
  have hv0 : (trailVertices b0 es hne)[0]'(by omega) =
      (trailVertices b0 es hne)[es.length]'(by omega) := by
    rw [hlast_v, hflag_opp]
    simp only [trailVertices, List.getElem_cons_zero]
    rw [hflag_opp] at hstep
    cases b0
    · have hg := (goodMate_mem_symmDiff hstep).2.2.1
      rw [← hje, ← hlast_eq] at hg
      simp [hg]
    · have ha := (agentMate_mem_symmDiff hstep).2.2.1
      rw [← hje, ← hlast_eq] at ha
      simp [ha]
  have hidx := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd_v
    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨es.length, by omega⟩) hv0)
  omega

end TrailTracing

end Papers.arxiv_2106_14816

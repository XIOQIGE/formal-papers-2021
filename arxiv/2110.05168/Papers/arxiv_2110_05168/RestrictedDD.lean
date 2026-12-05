module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Chromý, Markus Sinnl, "On Solving the
   Minimum Common String Partition Problem by Decision Diagrams", arXiv:2110.05168,
   https://arxiv.org/abs/2110.05168. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2110_05168.ExactDD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricted Decision Diagram, Algorithm 1, Greedy Equivalence, and Complexity Bounds

This module formalizes Section 3.3 (`main.tex:229-285`), Algorithm 1 (``,
`main.tex:236-267`), and the width-1 greedy remark (`main.tex:487`) of Chromý and Sinnl
(`arXiv:2110.05168`):

- Descending-length sorting `sortBlocksDesc` (`main.tex:271`).
- Layer-by-layer BFS table construction (`assocLookup`, `insertMin`, `expandLayer`,
  `restrictLayer`, `layerAt`), computing minimal `r`-`u` path weights `c(u)` and restricting
  each layer to at most `W` minimum-weight nodes (`alg1UpperBound`), as well as the unrestricted
  exact variant (`alg1Exact`, `main.tex:277`).
- The induced restricted decision diagram `mcspRestrictedDD`, proved to satisfy
  `DecisionDiagram.IsRestrictedFor` (`Sol(D') ⊆ Sol(D) = Sol(MCSP)` and `Opt(D') ≥ Opt(MCSP)`).
- Full loop-invariant and correctness proofs: for `1 ≤ W`, Algorithm 1 returns the exact minimum
  `r`-`T` path weight of `mcspRestrictedDD`, realized by a valid `CommonStringPartition s₁ s₂` and
  upper-bounding `mcspOptVal`; skipping restriction computes `mcspOptVal` exactly.
- Exact equivalence between `DD₁` (width `W = 1`) and the greedy longest-block heuristic
  (`main.tex:487`).
- Exact layer-width (`≤ W`, pre-restriction `≤ 2W`), transition-count (`≤ 2 W n³`), bit-work
  (`≤ 2 W n⁴`), and asymptotic `O(W n⁴)` complexity bounds (`main.tex:277-282`).
-/

public section

namespace Papers.arxiv_2110_05168

open Cslib

/-! ## Descending-Length Block Sorting (`main.tex:271`) -/

/-- Sort blocks in non-increasing order of length `t_i` (`main.tex:271`). -/
@[expose]
def sortBlocksDesc (blocks : List BlockSpec) : List BlockSpec :=
  blocks.mergeSort (fun a b ↦ decide (b.len ≤ a.len))

lemma sortBlocksDesc_perm (blocks : List BlockSpec) :
    (sortBlocksDesc blocks).Perm blocks :=
  List.mergeSort_perm blocks _

lemma sortBlocksDesc_pairwise (blocks : List BlockSpec) :
    (sortBlocksDesc blocks).Pairwise (fun a b ↦ b.len ≤ a.len) := by
  have hs := List.pairwise_mergeSort (le := fun a b : BlockSpec ↦ decide (b.len ≤ a.len))
    (fun a b c hab hbc ↦ decide_eq_true (Nat.le_trans (of_decide_eq_true hbc)
      (of_decide_eq_true hab)))
    (fun a b ↦ by
      rw [Bool.or_eq_true]
      rcases le_total b.len a.len with h | h
      · left; exact decide_eq_true h
      · right; exact decide_eq_true h)
    blocks
  exact hs.imp (fun h ↦ of_decide_eq_true h)

lemma sortBlocksDesc_nodup {blocks : List BlockSpec} (h : blocks.Nodup) :
    (sortBlocksDesc blocks).Nodup :=
  (sortBlocksDesc_perm blocks).nodup_iff.mpr h

lemma sortBlocksDesc_sublist {blocks ys : List BlockSpec}
    (hpw : ys.Pairwise (fun a b ↦ b.len ≤ a.len)) (hsub : ys.Sublist blocks) :
    ys.Sublist (sortBlocksDesc blocks) := by
  unfold sortBlocksDesc
  apply List.sublist_mergeSort
  · intro a b c hab hbc
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
  · intro a b
    rw [Bool.or_eq_true]
    rcases le_total b.len a.len with h | h
    · left; exact decide_eq_true h
    · right; exact decide_eq_true h
  · exact hpw.imp (fun h ↦ decide_eq_true h)
  · exact hsub

lemma mem_sortBlocksDesc_allBlocksGeTwo_iff {α : Type*} [DecidableEq α] {s₁ s₂ : List α}
    (hlen : s₁.length = s₂.length) {b : BlockSpec} :
    b ∈ sortBlocksDesc (allBlocksGeTwo s₁ s₂) ↔ IsValidBlock s₁ s₂ b ∧ 2 ≤ b.len := by
  rw [(sortBlocksDesc_perm _).mem_iff, mem_allBlocksGeTwo_iff hlen]

/-! ## Association-List Layer Table Primitives (`main.tex:246-264`) -/

/-- Decidable-equality lookup in an association list `List (α × ℤ)`. -/
@[expose]
def assocLookup {α : Type*} [DecidableEq α] : List (α × ℤ) → α → Option ℤ
  | [], _ => none
  | (k, c) :: rest, u => if k = u then some c else assocLookup rest u

/-- Insert `(u, w)` into an association list `L`, updating `u`'s stored weight to `min c w` if `u`
is already present (`main.tex:248-257, 275`). -/
@[expose]
def insertMin {α : Type*} [DecidableEq α] : List (α × ℤ) → α → ℤ → List (α × ℤ)
  | [], u, w => [(u, w)]
  | (v, c) :: rest, u, w =>
    if v = u then (v, min c w) :: rest
    else (v, c) :: insertMin rest u w

lemma insertMin_ne_nil {α : Type*} [DecidableEq α] (L : List (α × ℤ)) (u : α) (w : ℤ) :
    insertMin L u w ≠ [] := by
  cases L with
  | nil => simp [insertMin]
  | cons e rest =>
    dsimp [insertMin]
    split_ifs <;> simp

lemma insertMin_length_le {α : Type*} [DecidableEq α] (L : List (α × ℤ)) (u : α) (w : ℤ) :
    (insertMin L u w).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertMin]
  | cons e rest ih =>
    dsimp [insertMin]
    split_ifs
    · simp
    · simp only [List.length_cons]
      omega

lemma assocLookup_insertMin {α : Type*} [DecidableEq α] (L : List (α × ℤ)) (u v : α) (w : ℤ) :
    assocLookup (insertMin L u w) v =
      if v = u then
        some (match assocLookup L u with | none => w | some c => min c w)
      else
        assocLookup L v := by
  induction L with
  | nil =>
    simp only [insertMin, assocLookup]
    by_cases h : v = u
    · subst h; simp
    · have h' : u ≠ v := Ne.symm h
      simp [h, h']
  | cons e rest ih =>
    rcases e with ⟨k, c⟩
    dsimp only [insertMin]
    by_cases hku : k = u
    · subst hku
      simp only [↓reduceIte, assocLookup]
      by_cases hvk : v = k
      · subst hvk; simp
      · have h' : k ≠ v := Ne.symm hvk
        simp [hvk, h']
    · simp only [hku, ↓reduceIte, assocLookup]
      by_cases hkv : k = v
      · subst hkv
        simp [hku]
      · simp [hkv, ih]

private lemma mem_map_fst_insertMin {α : Type*} [DecidableEq α] (L : List (α × ℤ))
    (u a : α) (w : ℤ) :
    a ∈ (insertMin L u w).map Prod.fst ↔ a = u ∨ a ∈ L.map Prod.fst := by
  induction L with
  | nil => simp [insertMin]
  | cons e rest ih =>
    rcases e with ⟨k, c⟩
    dsimp only [insertMin]
    split_ifs with hku
    · subst hku
      simp only [List.map_cons, List.mem_cons]
      tauto
    · simp only [List.map_cons, List.mem_cons, ih]
      tauto

lemma insertMin_keys_nodup {α : Type*} [DecidableEq α] {L : List (α × ℤ)}
    (hnd : (L.map Prod.fst).Nodup) (u : α) (w : ℤ) :
    ((insertMin L u w).map Prod.fst).Nodup := by
  induction L with
  | nil => simp [insertMin]
  | cons e rest ih =>
    rcases e with ⟨k, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [insertMin]
    split_ifs with hku
    · simp [hnd.1, hnd.2]
    · simp only [List.map_cons, List.nodup_cons, mem_map_fst_insertMin]
      exact ⟨by tauto, ih hnd.2⟩

lemma assocLookup_eq_some_iff_mem {α : Type*} [DecidableEq α] {L : List (α × ℤ)}
    (hnd : (L.map Prod.fst).Nodup) {u : α} {c : ℤ} :
    assocLookup L u = some c ↔ (u, c) ∈ L := by
  induction L with
  | nil => simp [assocLookup]
  | cons e rest ih =>
    rcases e with ⟨k, w⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [assocLookup, List.mem_cons]
    by_cases hku : k = u
    · subst hku
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro h; left; exact h.symm
      · rintro (rfl | hmem)
        · rfl
        · exact absurd (List.mem_map.mpr ⟨(k, c), hmem, rfl⟩) hnd.1
    · simp only [hku, ↓reduceIte, ih hnd.2, Prod.mk.injEq, Ne.symm hku, false_and, false_or]

/-- Exact minimum characterization of `insertMin` in terms of `assocLookup`. -/
private lemma assocLookup_insertMin_iff {α : Type*} [DecidableEq α]
    (L : List (α × ℤ)) (u v : α) (w c : ℤ) :
    assocLookup (insertMin L u w) v = some c ↔
      ((assocLookup L v = some c ∨ (v = u ∧ c = w)) ∧
       (∀ c₀, assocLookup L v = some c₀ → c ≤ c₀) ∧
       (v = u → c ≤ w)) := by
  rw [assocLookup_insertMin]
  by_cases hvu : v = u
  · subst hvu
    simp only [↓reduceIte, Option.some.injEq, true_and, forall_true_left]
    cases h : assocLookup L v with
    | none =>
      simp only [reduceCtorEq, false_or, IsEmpty.forall_iff, implies_true, true_and]
      constructor
      · rintro rfl; exact ⟨rfl, le_refl _⟩
      · rintro ⟨rfl, _⟩; rfl
    | some c₀ =>
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨?_, fun c₁ hc₁ ↦ hc₁ ▸ min_le_left _ _, min_le_right _ _⟩
        rcases le_total c₀ w with hle | hle
        · left; exact (min_eq_left hle).symm
        · right; exact min_eq_right hle
      · rintro ⟨(heq | rfl), hle0, hlew⟩
        · rw [← heq]
          exact min_eq_left (heq ▸ hlew)
        · exact min_eq_right (hle0 c₀ rfl)
  · simp only [hvu, ↓reduceIte, false_and, or_false, IsEmpty.forall_iff, and_true]
    constructor
    · intro h
      refine ⟨h, fun c₀ hc₀ ↦ ?_⟩
      rw [h] at hc₀
      exact le_of_eq (Option.some.inj hc₀)
    · rintro ⟨h, _⟩
      exact h

private lemma assocLookup_insertMin_exists_le_old {α : Type*} [DecidableEq α]
    (L : List (α × ℤ)) (u v : α) (w c₀ : ℤ) (h : assocLookup L v = some c₀) :
    ∃ c, assocLookup (insertMin L u w) v = some c ∧ c ≤ c₀ := by
  rw [assocLookup_insertMin]
  split_ifs with hvu
  · subst hvu
    rw [h]
    exact ⟨min c₀ w, rfl, min_le_left _ _⟩
  · exact ⟨c₀, h, le_refl _⟩

private lemma assocLookup_insertMin_exists_le_new {α : Type*} [DecidableEq α]
    (L : List (α × ℤ)) (u : α) (w : ℤ) :
    ∃ c, assocLookup (insertMin L u w) u = some c ∧ c ≤ w := by
  rw [assocLookup_insertMin]
  simp only [↓reduceIte]
  cases assocLookup L u with
  | none => exact ⟨w, rfl, le_refl _⟩
  | some c₀ => exact ⟨min c₀ w, rfl, min_le_right _ _⟩

/-! ## Layer Expansion and Width Restriction (`main.tex:246-260`) -/

/-- Single-node transition step in Algorithm 1 (`main.tex:247-258`): updates `u[x_i = 0]` with
weight `c` and, if the `1`-arc is defined, updates `u[x_i = 1]` with weight `c - t_i + 1`. -/
@[expose]
def expandStep {n : ℕ} (b : BlockSpec) (acc : List (MCSPState n × ℤ))
    (entry : MCSPState n × ℤ) : List (MCSPState n × ℤ) :=
  let acc0 := insertMin acc entry.1 entry.2
  if blockUncovered entry.1 b then
    insertMin acc0 (clearBlock entry.1 b) (entry.2 - (b.len : ℤ) + 1)
  else
    acc0

/-- Expand layer `L_i` across block `b_i` to form the pre-restriction layer `L_{i+1}`
(`main.tex:247-258`). -/
@[expose]
def expandLayer {n : ℕ} (b : BlockSpec) (L : List (MCSPState n × ℤ)) : List (MCSPState n × ℤ) :=
  L.foldl (expandStep b) []

/-- Restrict a layer to at most `W` nodes with minimal path weight (`main.tex:259, 277`). -/
@[expose]
def restrictLayer {α : Type*} (W : ℕ) (L : List (α × ℤ)) : List (α × ℤ) :=
  (L.mergeSort (fun e₁ e₂ ↦ decide (e₁.2 ≤ e₂.2))).take W

lemma expandStep_keys_nodup {n : ℕ} (b : BlockSpec) {acc : List (MCSPState n × ℤ)}
    (hnd : (acc.map Prod.fst).Nodup) (entry : MCSPState n × ℤ) :
    ((expandStep b acc entry).map Prod.fst).Nodup := by
  unfold expandStep
  split_ifs
  · exact insertMin_keys_nodup (insertMin_keys_nodup hnd _ _) _ _
  · exact insertMin_keys_nodup hnd _ _

lemma expandStep_length_le {n : ℕ} (b : BlockSpec) (acc : List (MCSPState n × ℤ))
    (entry : MCSPState n × ℤ) :
    (expandStep b acc entry).length ≤ acc.length + 2 := by
  unfold expandStep
  dsimp only
  split_ifs
  · have h1 := insertMin_length_le acc entry.1 entry.2
    have h2 := insertMin_length_le (insertMin acc entry.1 entry.2)
      (clearBlock entry.1 b) (entry.2 - (b.len : ℤ) + 1)
    omega
  · have h1 := insertMin_length_le acc entry.1 entry.2
    omega

lemma expandStep_ne_nil {n : ℕ} (b : BlockSpec) (acc : List (MCSPState n × ℤ))
    (entry : MCSPState n × ℤ) :
    expandStep b acc entry ≠ [] := by
  unfold expandStep
  split_ifs
  · exact insertMin_ne_nil _ _ _
  · exact insertMin_ne_nil _ _ _

private lemma foldl_expandStep_keys_nodup {n : ℕ} (b : BlockSpec)
    (L acc : List (MCSPState n × ℤ)) (hnd : (acc.map Prod.fst).Nodup) :
    ((L.foldl (expandStep b) acc).map Prod.fst).Nodup := by
  induction L generalizing acc with
  | nil => exact hnd
  | cons e rest ih =>
    exact ih (expandStep b acc e) (expandStep_keys_nodup b hnd e)

private lemma foldl_expandStep_length_le {n : ℕ} (b : BlockSpec)
    (L acc : List (MCSPState n × ℤ)) :
    (L.foldl (expandStep b) acc).length ≤ acc.length + 2 * L.length := by
  induction L generalizing acc with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (expandStep b acc e)
    have h2 := expandStep_length_le b acc e
    omega

private lemma foldl_expandStep_ne_nil {n : ℕ} (b : BlockSpec)
    (L acc : List (MCSPState n × ℤ)) (h : acc ≠ [] ∨ L ≠ []) :
    L.foldl (expandStep b) acc ≠ [] := by
  induction L generalizing acc with
  | nil =>
    rcases h with hacc | hL
    · exact hacc
    · exact absurd rfl hL
  | cons e rest ih =>
    simp only [List.foldl_cons]
    exact ih (expandStep b acc e) (Or.inl (expandStep_ne_nil b acc e))

lemma expandLayer_keys_nodup {n : ℕ} (b : BlockSpec) (L : List (MCSPState n × ℤ)) :
    ((expandLayer b L).map Prod.fst).Nodup :=
  foldl_expandStep_keys_nodup b L [] List.nodup_nil

/-- Pre-restriction layer width bound (`main.tex:277`): expanding a layer `L` produces at most
`2 * L.length` nodes. -/
theorem expandLayer_length_le {n : ℕ} (b : BlockSpec) (L : List (MCSPState n × ℤ)) :
    (expandLayer b L).length ≤ 2 * L.length := by
  simpa [expandLayer] using foldl_expandStep_length_le b L []

lemma expandLayer_ne_nil {n : ℕ} (b : BlockSpec) {L : List (MCSPState n × ℤ)} (hL : L ≠ []) :
    expandLayer b L ≠ [] :=
  foldl_expandStep_ne_nil b L [] (Or.inr hL)

lemma expandLayer_singleton_true {n : ℕ} (b : BlockSpec) {u : MCSPState n} {c : ℤ}
    (hunc : blockUncovered u b = true) (hne : u ≠ clearBlock u b) :
    expandLayer b [(u, c)] = [(u, c), (clearBlock u b, c - (b.len : ℤ) + 1)] := by
  simp [expandLayer, expandStep, insertMin, hunc, hne]

lemma restrictLayer_length_le {α : Type*} (W : ℕ) (L : List (α × ℤ)) :
    (restrictLayer W L).length ≤ W := by
  unfold restrictLayer
  rw [List.length_take]
  exact Nat.min_le_left _ _

lemma restrictLayer_length_eq {α : Type*} (W : ℕ) (L : List (α × ℤ)) :
    (restrictLayer W L).length = min W L.length := by
  unfold restrictLayer
  rw [List.length_take, (List.mergeSort_perm L _).length_eq]

lemma restrictLayer_subset {α : Type*} (W : ℕ) (L : List (α × ℤ)) :
    ∀ e ∈ restrictLayer W L, e ∈ L := by
  intro e he
  have hmem := List.mem_of_mem_take he
  exact (List.mergeSort_perm L _).subset hmem

lemma restrictLayer_keys_nodup {α : Type*} {W : ℕ} {L : List (α × ℤ)}
    (hnd : (L.map Prod.fst).Nodup) :
    ((restrictLayer W L).map Prod.fst).Nodup := by
  unfold restrictLayer
  have hperm : ((L.mergeSort (fun e₁ e₂ ↦ decide (e₁.2 ≤ e₂.2))).map Prod.fst).Perm
      (L.map Prod.fst) := (List.mergeSort_perm L _).map Prod.fst
  have hnd' : ((L.mergeSort (fun e₁ e₂ ↦ decide (e₁.2 ≤ e₂.2))).map Prod.fst).Nodup :=
    hperm.nodup_iff.mpr hnd
  rw [List.map_take]
  exact List.Nodup.sublist (List.take_sublist W _) hnd'

lemma restrictLayer_ne_nil {α : Type*} {W : ℕ} {L : List (α × ℤ)}
    (hW : 1 ≤ W) (hL : L ≠ []) : restrictLayer W L ≠ [] := by
  intro hempty
  have hlen := congrArg List.length hempty
  rw [restrictLayer_length_eq, List.length_nil] at hlen
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
  omega

/-- Minimal-weight selection property of `restrictLayer` (`main.tex:230, 277`): every retained
entry has weight at most that of every discarded entry. -/
theorem restrictLayer_le_discarded {α : Type*} (W : ℕ) (L : List (α × ℤ))
    {e₁ e₂ : α × ℤ} (h₁ : e₁ ∈ restrictLayer W L) (h₂ : e₂ ∈ L)
    (h₂_not : e₂ ∉ restrictLayer W L) :
    e₁.2 ≤ e₂.2 := by
  let S := L.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))
  have hsorted : S.Pairwise (fun a b ↦ a.2 ≤ b.2) := by
    have hs := List.pairwise_mergeSort (le := fun a b : α × ℤ ↦ decide (a.2 ≤ b.2))
      (fun a b c hab hbc ↦ decide_eq_true (Int.le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total a.2 b.2 with h | h
        · left; exact decide_eq_true h
        · right; exact decide_eq_true h)
      L
    exact hs.imp (fun h ↦ of_decide_eq_true h)
  have hS : S = S.take W ++ S.drop W := (List.take_append_drop W S).symm
  have hpw : (S.take W ++ S.drop W).Pairwise (fun a b ↦ a.2 ≤ b.2) := hS ▸ hsorted
  rw [List.pairwise_append] at hpw
  have he₂S : e₂ ∈ S := (List.mergeSort_perm L _).symm.subset h₂
  rw [hS, List.mem_append] at he₂S
  rcases he₂S with he₂take | he₂drop
  · exact absurd he₂take h₂_not
  · exact hpw.2.2 e₁ h₁ e₂ he₂drop

/-! ## Exact Transition Semantics of `expandLayer` -/

/-- One-step transition predicate from `(u, cu)` to `(v, w)` across block `b`. -/
@[expose]
def BlockStep {n : ℕ} (b : BlockSpec) (u : MCSPState n) (cu : ℤ)
    (d : Bool) (v : MCSPState n) (w : ℤ) : Prop :=
  (d = false ∧ v = u ∧ w = cu) ∨
  (d = true ∧ blockUncovered u b = true ∧ v = clearBlock u b ∧ w = cu - (b.len : ℤ) + 1)

private lemma assocLookup_expandStep_iff {n : ℕ} (b : BlockSpec)
    (acc : List (MCSPState n × ℤ)) (hd : MCSPState n × ℤ) (v : MCSPState n) (w : ℤ) :
    assocLookup (expandStep b acc hd) v = some w ↔
      ((assocLookup acc v = some w ∨ ∃ d, BlockStep b hd.1 hd.2 d v w) ∧
       (∀ c₀, assocLookup acc v = some c₀ → w ≤ c₀) ∧
       (∀ d w', BlockStep b hd.1 hd.2 d v w' → w ≤ w')) := by
  unfold expandStep
  split_ifs with hunc
  · rw [assocLookup_insertMin_iff]
    constructor
    · rintro ⟨(h0 | ⟨hv1, rfl⟩), hle0, hle1⟩
      · obtain ⟨(hacc | ⟨hv0, rfl⟩), hle_acc, hle_hd0⟩ :=
          (assocLookup_insertMin_iff acc hd.1 v hd.2 w).mp h0
        · refine ⟨Or.inl hacc, hle_acc, ?_⟩
          intro d w' hs
          rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩
          · exact hle_hd0 rfl
          · exact hle1 rfl
        · refine ⟨Or.inr ⟨false, Or.inl ⟨rfl, hv0, rfl⟩⟩, hle_acc, ?_⟩
          intro d w' hs
          rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩
          · exact le_refl _
          · exact hle1 rfl
      · refine ⟨Or.inr ⟨true, Or.inr ⟨rfl, hunc, hv1, rfl⟩⟩, ?_, ?_⟩
        · intro c₀ hc₀
          obtain ⟨c1, hc1, hle⟩ := assocLookup_insertMin_exists_le_old acc hd.1 v hd.2 c₀ hc₀
          exact le_trans (hle0 c1 hc1) hle
        · intro d w' hs
          rcases hs with ⟨rfl, hv0, rfl⟩ | ⟨rfl, _, _, rfl⟩
          · obtain ⟨c1, hc1, hle⟩ := assocLookup_insertMin_exists_le_new acc hd.1 hd.2
            rw [hv0] at hle0
            exact le_trans (hle0 c1 hc1) hle
          · exact le_refl _
    · rintro ⟨(hacc | ⟨d, hs⟩), hle_acc, hle_hd⟩
      · refine ⟨Or.inl ((assocLookup_insertMin_iff acc hd.1 v hd.2 w).mpr
          ⟨Or.inl hacc, hle_acc, fun hv ↦ hle_hd false hd.2 (Or.inl ⟨rfl, hv, rfl⟩)⟩), ?_, ?_⟩
        · intro c₀ hc₀
          obtain ⟨(hacc' | ⟨hv0, rfl⟩), _, _⟩ :=
            (assocLookup_insertMin_iff acc hd.1 v hd.2 c₀).mp hc₀
          · exact hle_acc c₀ hacc'
          · exact hle_hd false hd.2 (Or.inl ⟨rfl, hv0, rfl⟩)
        · intro hv1
          exact hle_hd true _ (Or.inr ⟨rfl, hunc, hv1, rfl⟩)
      · rcases hs with ⟨rfl, hv0, rfl⟩ | ⟨rfl, _, hv1, rfl⟩
        · refine ⟨Or.inl ((assocLookup_insertMin_iff acc hd.1 v hd.2 hd.2).mpr
            ⟨Or.inr ⟨hv0, rfl⟩, hle_acc, fun _ ↦ le_refl _⟩), ?_, ?_⟩
          · intro c₀ hc₀
            obtain ⟨(hacc' | ⟨_, rfl⟩), _, _⟩ :=
              (assocLookup_insertMin_iff acc hd.1 v hd.2 c₀).mp hc₀
            · exact hle_acc c₀ hacc'
            · exact le_refl _
          · intro hv1
            exact hle_hd true _ (Or.inr ⟨rfl, hunc, hv1, rfl⟩)
        · refine ⟨Or.inr ⟨hv1, rfl⟩, ?_, fun _ ↦ le_refl _⟩
          intro c₀ hc₀
          obtain ⟨(hacc' | ⟨hv0, rfl⟩), _, _⟩ :=
            (assocLookup_insertMin_iff acc hd.1 v hd.2 c₀).mp hc₀
          · exact hle_acc c₀ hacc'
          · exact hle_hd false hd.2 (Or.inl ⟨rfl, hv0, rfl⟩)
  · rw [assocLookup_insertMin_iff]
    constructor
    · rintro ⟨(hacc | ⟨hv0, rfl⟩), hle_acc, hle_hd0⟩
      · refine ⟨Or.inl hacc, hle_acc, ?_⟩
        intro d w' hs
        rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, htrue, _, _⟩
        · exact hle_hd0 rfl
        · exact absurd htrue hunc
      · refine ⟨Or.inr ⟨false, Or.inl ⟨rfl, hv0, rfl⟩⟩, hle_acc, ?_⟩
        intro d w' hs
        rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, htrue, _, _⟩
        · exact le_refl _
        · exact absurd htrue hunc
    · rintro ⟨(hacc | ⟨d, hs⟩), hle_acc, hle_hd⟩
      · exact ⟨Or.inl hacc, hle_acc, fun hv ↦ hle_hd false hd.2 (Or.inl ⟨rfl, hv, rfl⟩)⟩
      · rcases hs with ⟨rfl, hv0, rfl⟩ | ⟨rfl, htrue, _, _⟩
        · exact ⟨Or.inr ⟨hv0, rfl⟩, hle_acc, fun _ ↦ le_refl _⟩
        · exact absurd htrue hunc

private lemma assocLookup_expandStep_exists_le_old {n : ℕ} (b : BlockSpec)
    (acc : List (MCSPState n × ℤ)) (hd : MCSPState n × ℤ) (v : MCSPState n) (c₀ : ℤ)
    (h : assocLookup acc v = some c₀) :
    ∃ w, assocLookup (expandStep b acc hd) v = some w ∧ w ≤ c₀ := by
  unfold expandStep
  split_ifs
  · obtain ⟨c1, hc1, hle1⟩ := assocLookup_insertMin_exists_le_old acc hd.1 v hd.2 c₀ h
    obtain ⟨c2, hc2, hle2⟩ :=
      assocLookup_insertMin_exists_le_old _ (clearBlock hd.1 b) v (hd.2 - (b.len : ℤ) + 1) c1 hc1
    exact ⟨c2, hc2, le_trans hle2 hle1⟩
  · exact assocLookup_insertMin_exists_le_old acc hd.1 v hd.2 c₀ h

private lemma assocLookup_expandStep_exists_le_step {n : ℕ} (b : BlockSpec)
    (acc : List (MCSPState n × ℤ)) (hd : MCSPState n × ℤ) (d : Bool) (v : MCSPState n) (w' : ℤ)
    (hs : BlockStep b hd.1 hd.2 d v w') :
    ∃ w, assocLookup (expandStep b acc hd) v = some w ∧ w ≤ w' := by
  unfold expandStep
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hunc, rfl, rfl⟩
  · split_ifs
    · obtain ⟨c1, hc1, hle1⟩ := assocLookup_insertMin_exists_le_new acc hd.1 hd.2
      obtain ⟨c2, hc2, hle2⟩ :=
        assocLookup_insertMin_exists_le_old _ (clearBlock hd.1 b) hd.1
          (hd.2 - (b.len : ℤ) + 1) c1 hc1
      exact ⟨c2, hc2, le_trans hle2 hle1⟩
    · exact assocLookup_insertMin_exists_le_new acc hd.1 hd.2
  · simp only [hunc, ↓reduceIte]
    exact assocLookup_insertMin_exists_le_new _ (clearBlock hd.1 b) (hd.2 - (b.len : ℤ) + 1)

private lemma foldl_expandStep_spec {n : ℕ} (b : BlockSpec)
    (L acc : List (MCSPState n × ℤ)) :
    ∀ v c, assocLookup (L.foldl (expandStep b) acc) v = some c ↔
      ((assocLookup acc v = some c ∨
        ∃ e ∈ L, ∃ d, BlockStep b e.1 e.2 d v c) ∧
      (∀ c₀, assocLookup acc v = some c₀ → c ≤ c₀) ∧
      (∀ e ∈ L, ∀ d w, BlockStep b e.1 e.2 d v w → c ≤ w)) := by
  induction L generalizing acc with
  | nil =>
    intro v c
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false,
      IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · intro h
      refine ⟨h, fun c₀ hc₀ ↦ ?_⟩
      rw [h] at hc₀
      exact le_of_eq (Option.some.inj hc₀)
    · rintro ⟨h, _⟩; exact h
  | cons hd tl ih =>
    intro v c
    simp only [List.foldl_cons]
    rw [ih (expandStep b acc hd) v c]
    constructor
    · rintro ⟨(h1 | ⟨e, he, d, hstep⟩), hmin_exp, hmin_tl⟩
      · obtain ⟨(hacc | ⟨d, hstep⟩), hmin_acc, hmin_hd⟩ :=
          (assocLookup_expandStep_iff b acc hd v c).mp h1
        · refine ⟨Or.inl hacc, hmin_acc, ?_⟩
          intro e he d' w' hs
          rcases List.mem_cons.mp he with rfl | hetl
          · exact hmin_hd d' w' hs
          · exact hmin_tl e hetl d' w' hs
        · refine ⟨Or.inr ⟨hd, List.mem_cons_self .., d, hstep⟩, hmin_acc, ?_⟩
          intro e he d' w' hs
          rcases List.mem_cons.mp he with rfl | hetl
          · exact hmin_hd d' w' hs
          · exact hmin_tl e hetl d' w' hs
      · refine ⟨Or.inr ⟨e, List.mem_cons_of_mem _ he, d, hstep⟩, ?_, ?_⟩
        · intro c₀ hc₀
          obtain ⟨w, hw, hwle⟩ := assocLookup_expandStep_exists_le_old b acc hd v c₀ hc₀
          exact le_trans (hmin_exp w hw) hwle
        · intro e' he' d' w' hs'
          rcases List.mem_cons.mp he' with he'_eq | hetl
          · subst he'_eq
            obtain ⟨w, hw, hwle⟩ := assocLookup_expandStep_exists_le_step b acc e' d' v w' hs'
            exact le_trans (hmin_exp w hw) hwle
          · exact hmin_tl e' hetl d' w' hs'
    · rintro ⟨(hacc | ⟨e, he, d, hstep⟩), hmin_acc, hmin_L⟩
      · refine ⟨Or.inl ((assocLookup_expandStep_iff b acc hd v c).mpr
          ⟨Or.inl hacc, hmin_acc, fun d w hs ↦ hmin_L hd (List.mem_cons_self ..) d w hs⟩), ?_, ?_⟩
        · intro c₀ hc₀
          obtain ⟨(h0 | ⟨d, hs⟩), _, _⟩ := (assocLookup_expandStep_iff b acc hd v c₀).mp hc₀
          · exact hmin_acc c₀ h0
          · exact hmin_L hd (List.mem_cons_self ..) d c₀ hs
        · intro e' he' d' w' hs'
          exact hmin_L e' (List.mem_cons_of_mem _ he') d' w' hs'
      · rcases List.mem_cons.mp he with he_eq | hetl
        · subst he_eq
          refine ⟨Or.inl ((assocLookup_expandStep_iff b acc e v c).mpr
            ⟨Or.inr ⟨d, hstep⟩, hmin_acc,
             fun d' w' hs' ↦ hmin_L e (List.mem_cons_self ..) d' w' hs'⟩), ?_, ?_⟩
          · intro c₀ hc₀
            obtain ⟨(h0 | ⟨d', hs'⟩), _, _⟩ := (assocLookup_expandStep_iff b acc e v c₀).mp hc₀
            · exact hmin_acc c₀ h0
            · exact hmin_L e (List.mem_cons_self ..) d' c₀ hs'
          · intro e' he' d' w' hs'
            exact hmin_L e' (List.mem_cons_of_mem _ he') d' w' hs'
        · refine ⟨Or.inr ⟨e, hetl, d, hstep⟩, ?_, ?_⟩
          · intro c₀ hc₀
            obtain ⟨(h0 | ⟨d', hs'⟩), _, _⟩ := (assocLookup_expandStep_iff b acc hd v c₀).mp hc₀
            · exact hmin_acc c₀ h0
            · exact hmin_L hd (List.mem_cons_self ..) d' c₀ hs'
          · intro e' he' d' w' hs'
            exact hmin_L e' (List.mem_cons_of_mem _ he') d' w' hs'

/-- Exact specification of `expandLayer`: `assocLookup (expandLayer b L) v = some c` iff `c` is
the minimum transition weight into `v` over all entries in `L`. -/
theorem expandLayer_lookup_eq_some_iff {n : ℕ} (b : BlockSpec) (L : List (MCSPState n × ℤ))
    (v : MCSPState n) (c : ℤ) :
    assocLookup (expandLayer b L) v = some c ↔
      (∃ e ∈ L, ∃ d, BlockStep b e.1 e.2 d v c) ∧
      (∀ e ∈ L, ∀ d w, BlockStep b e.1 e.2 d v w → c ≤ w) := by
  unfold expandLayer
  rw [foldl_expandStep_spec]
  simp [assocLookup]

/-- Existence of a lookup entry in `expandLayer` whenever any valid transition reaches `v`. -/
lemma expandLayer_lookup_isSome_of_step {n : ℕ} (b : BlockSpec) (L : List (MCSPState n × ℤ))
    {e : MCSPState n × ℤ} (he : e ∈ L) {d : Bool} {v : MCSPState n} {w : ℤ}
    (hstep : BlockStep b e.1 e.2 d v w) :
    ∃ c, assocLookup (expandLayer b L) v = some c ∧ c ≤ w := by
  have hmem : v ∈ (expandLayer b L).map Prod.fst := by
    have hfold : ∀ (M acc : List (MCSPState n × ℤ)),
        (v ∈ acc.map Prod.fst ∨ ∃ e' ∈ M, ∃ d' w', BlockStep b e'.1 e'.2 d' v w') →
        v ∈ (M.foldl (expandStep b) acc).map Prod.fst := by
      intro M
      induction M with
      | nil =>
        intro acc h
        rcases h with hacc | ⟨_, hnil, _⟩
        · exact hacc
        · cases hnil
      | cons hd tl ih =>
        intro acc h
        simp only [List.foldl_cons]
        apply ih
        rcases h with hacc | ⟨e', he', d', w', hs'⟩
        · left
          unfold expandStep
          split_ifs
          · rw [mem_map_fst_insertMin, mem_map_fst_insertMin]; exact Or.inr (Or.inr hacc)
          · rw [mem_map_fst_insertMin]; exact Or.inr hacc
        · rcases List.mem_cons.mp he' with rfl | hetl
          · left
            unfold expandStep
            rcases hs' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hunc, rfl, rfl⟩
            · split_ifs
              · rw [mem_map_fst_insertMin, mem_map_fst_insertMin]; exact Or.inr (Or.inl rfl)
              · rw [mem_map_fst_insertMin]; exact Or.inl rfl
            · simp only [hunc, ↓reduceIte, mem_map_fst_insertMin]
              exact Or.inl trivial
          · right; exact ⟨e', hetl, d', w', hs'⟩
    exact hfold L [] (Or.inr ⟨e, he, d, w, hstep⟩)
  rcases List.mem_map.mp hmem with ⟨⟨v', c⟩, hvc, rfl⟩
  have hlook : assocLookup (expandLayer b L) v' = some c :=
    (assocLookup_eq_some_iff_mem (expandLayer_keys_nodup b L)).mpr hvc
  refine ⟨c, hlook, ?_⟩
  exact ((expandLayer_lookup_eq_some_iff b L v' c).mp hlook).2 e he d w hstep

/-! ## Algorithm 1 (``, `main.tex:236-267`) and Induced Restricted DD -/

/-- Layer `k` constructed by Algorithm 1 (`main.tex:243-260`). When `doRestrict = true`, each
newly constructed layer is restricted to at most `W` minimum-weight nodes; when
`doRestrict = false`, the restriction step is skipped (`main.tex:277`), constructing the exact
reachable DD layers. -/
@[expose]
def layerAt (n : ℕ) (blocks : List BlockSpec) (W : ℕ) (doRestrict : Bool) :
    ℕ → List (MCSPState n × ℤ)
  | 0 => [(rootState n, (n : ℤ))]
  | k + 1 =>
    if hk : k < blocks.length then
      let expanded := expandLayer blocks[k] (layerAt n blocks W doRestrict k)
      if doRestrict then restrictLayer W expanded else expanded
    else
      layerAt n blocks W doRestrict k

lemma layerAt_zero (n : ℕ) (blocks : List BlockSpec) (W : ℕ) (doRestrict : Bool) :
    layerAt n blocks W doRestrict 0 = [(rootState n, (n : ℤ))] := by
  rfl

lemma layerAt_keys_nodup (n : ℕ) (blocks : List BlockSpec) (W : ℕ) (doRestrict : Bool) (k : ℕ) :
    ((layerAt n blocks W doRestrict k).map Prod.fst).Nodup := by
  induction k with
  | zero => simp [layerAt]
  | succ k ih =>
    dsimp [layerAt]
    split_ifs
    · exact restrictLayer_keys_nodup (expandLayer_keys_nodup _ _)
    · exact expandLayer_keys_nodup _ _
    · exact ih

lemma layerAt_ne_nil (n : ℕ) (blocks : List BlockSpec) (W : ℕ) (doRestrict : Bool)
    (hW : doRestrict = true → 1 ≤ W) (k : ℕ) :
    layerAt n blocks W doRestrict k ≠ [] := by
  induction k with
  | zero => simp [layerAt]
  | succ k ih =>
    dsimp [layerAt]
    split_ifs with hk hres
    · exact restrictLayer_ne_nil (hW hres) (expandLayer_ne_nil _ ih)
    · exact expandLayer_ne_nil _ ih
    · exact ih

/-- Layer width bound (`main.tex:230, 277`): for `1 ≤ W`, every restricted layer `L_k` satisfies
`1 ≤ |L_k| ≤ W`. -/
theorem layerAt_width_le (n : ℕ) (blocks : List BlockSpec) {W : ℕ} (hW : 1 ≤ W) (k : ℕ) :
    1 ≤ (layerAt n blocks W true k).length ∧ (layerAt n blocks W true k).length ≤ W := by
  constructor
  · exact List.length_pos_of_ne_nil (layerAt_ne_nil n blocks W true (fun _ ↦ hW) k)
  · induction k with
    | zero => simpa [layerAt] using hW
    | succ k ih =>
      dsimp [layerAt]
      split_ifs
      · exact restrictLayer_length_le W _
      · exact ih

/-- Pre-restriction layer width is at most `2 * W` (`main.tex:277`). -/
theorem expandedLayer_width_le (n : ℕ) (blocks : List BlockSpec) {W : ℕ} (hW : 1 ≤ W)
    (k : Fin blocks.length) :
    (expandLayer blocks[k.1] (layerAt n blocks W true k.1)).length ≤ 2 * W := by
  calc (expandLayer blocks[k.1] (layerAt n blocks W true k.1)).length
      ≤ 2 * (layerAt n blocks W true k.1).length := expandLayer_length_le _ _
    _ ≤ 2 * W := Nat.mul_le_mul_left 2 (layerAt_width_le n blocks hW k.1).2

/-- Minimum weight across a layer (lines 16–17 of Algorithm 1, `main.tex:261-264`). -/
@[expose]
def minLayerWeight {α : Type*} : List (α × ℤ) → Option ℤ
  | [] => none
  | (_, c) :: rest => some (rest.foldl (fun acc e ↦ min acc e.2) c)

lemma minLayerWeight_cons {α : Type*} (hd : α × ℤ) (tl : List (α × ℤ)) :
    minLayerWeight (hd :: tl) = some (tl.foldl (fun acc e ↦ min acc e.2) hd.2) := by
  rfl

private lemma foldl_min_spec {α : Type*} (L : List (α × ℤ)) (init : ℤ) :
    (L.foldl (fun acc e ↦ min acc e.2) init = init ∨
      ∃ e ∈ L, L.foldl (fun acc e ↦ min acc e.2) init = e.2) ∧
    L.foldl (fun acc e ↦ min acc e.2) init ≤ init ∧
    ∀ e ∈ L, L.foldl (fun acc e ↦ min acc e.2) init ≤ e.2 := by
  induction L generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨hmem, hle_init, hle_tl⟩ := ih (min init hd.2)
    refine ⟨?_, le_trans hle_init (min_le_left _ _), ?_⟩
    · rcases hmem with heq | ⟨e, he, heq⟩
      · rcases le_total init hd.2 with h | h
        · left; rw [min_eq_left h] at heq ⊢; exact heq
        · right; refine ⟨hd, List.mem_cons_self .., ?_⟩; rw [min_eq_right h] at heq ⊢; exact heq
      · right; exact ⟨e, List.mem_cons_of_mem _ he, heq⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | hetl
      · exact le_trans hle_init (min_le_right _ _)
      · exact hle_tl e hetl

lemma minLayerWeight_eq_some_iff {α : Type*} {L : List (α × ℤ)} {c : ℤ} :
    minLayerWeight L = some c ↔
      (∃ e ∈ L, e.2 = c) ∧ (∀ e ∈ L, c ≤ e.2) := by
  cases L with
  | nil => simp [minLayerWeight]
  | cons hd tl =>
    simp only [minLayerWeight, Option.some.injEq]
    obtain ⟨hmem, hle_hd, hle_tl⟩ := foldl_min_spec tl hd.2
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rcases hmem with heq | ⟨e, he, heq⟩
        · exact ⟨hd, List.mem_cons_self .., heq.symm⟩
        · exact ⟨e, List.mem_cons_of_mem _ he, heq.symm⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | hetl
        · exact hle_hd
        · exact hle_tl e hetl
    · rintro ⟨⟨e, he, rfl⟩, hmin⟩
      have h1 : tl.foldl (fun acc x ↦ min acc x.2) hd.2 ≤ e.2 := by
        rcases List.mem_cons.mp he with rfl | hetl
        · exact hle_hd
        · exact hle_tl e hetl
      have h2 : e.2 ≤ tl.foldl (fun acc x ↦ min acc x.2) hd.2 := by
        rcases hmem with heq | ⟨e', he', heq⟩
        · rw [heq]; exact hmin hd (List.mem_cons_self ..)
        · rw [heq]; exact hmin e' (List.mem_cons_of_mem _ he')
      exact le_antisymm h1 h2

/-- Algorithm 1 (``, `main.tex:236-267`) on a given block list, width bound `W`,
and restriction flag `doRestrict`. -/
@[expose]
def runAlg1OnBlocks (n : ℕ) (blocks : List BlockSpec) (W : ℕ) (doRestrict : Bool) : ℤ :=
  (minLayerWeight (layerAt n blocks W doRestrict blocks.length)).getD (n : ℤ)

/-- **Algorithm 1 (``, `main.tex:236-267`)**: computes the MCSP upper bound via
a restricted decision diagram of layer width at most `W` using blocks sorted in descending order
of length. -/
@[expose]
def alg1UpperBound {α : Type*} [DecidableEq α] (s₁ s₂ : List α) (W : ℕ) : ℤ :=
  runAlg1OnBlocks s₁.length (sortBlocksDesc (allBlocksGeTwo s₁ s₂)) W true

lemma alg1UpperBound_eq_minLayerWeight {α : Type*} [DecidableEq α] (s₁ s₂ : List α) (W : ℕ) :
    let blocks := sortBlocksDesc (allBlocksGeTwo s₁ s₂)
    alg1UpperBound s₁ s₂ W =
      (minLayerWeight (layerAt s₁.length blocks W true blocks.length)).getD (s₁.length : ℤ) := by
  rfl

/-- Unrestricted exact DD variant of Algorithm 1 (`main.tex:277`: "By skipping this step, we get an
exact DD construction"). -/
@[expose]
def alg1Exact {α : Type*} [DecidableEq α] (s₁ s₂ : List α) : ℤ :=
  runAlg1OnBlocks s₁.length (sortBlocksDesc (allBlocksGeTwo s₁ s₂)) 0 false

/-! ## Induced Restricted Decision Diagram `mcspRestrictedDD` (`main.tex:229-231`) -/

/-- Boolean layer-membership predicate defining the nodes retained in the restricted decision
diagram `D'` built by Algorithm 1. -/
@[expose]
def alg1KeepNode (n : ℕ) (blocks : List BlockSpec) (W : ℕ) (doRestrict : Bool)
    (k : Fin (blocks.length + 2)) (u : MCSPStageState n blocks.length k) : Bool :=
  if k.1 ≤ blocks.length then
    (assocLookup (layerAt n blocks W doRestrict k.1) u.bits).isSome
  else
    true

lemma alg1KeepNode_root (n : ℕ) (blocks : List BlockSpec) (W : ℕ) (doRestrict : Bool)
    (R : Type*) [Ring R] :
    alg1KeepNode n blocks W doRestrict 0 (mcspExactDD n blocks R).root = true := by
  unfold alg1KeepNode
  have hbits : ((mcspExactDD n blocks R).root).bits = rootState n :=
    mcspExactDD_root_bits n blocks R
  simp [hbits, layerAt, assocLookup]

lemma alg1KeepNode_terminal (n : ℕ) (blocks : List BlockSpec) (W : ℕ) (doRestrict : Bool)
    (R : Type*) [Ring R] :
    alg1KeepNode n blocks W doRestrict (Fin.last (blocks.length + 1))
      (mcspExactDD n blocks R).terminal = true := by
  simp [alg1KeepNode]

/-- The restricted decision diagram `D'` induced by Algorithm 1 (`main.tex:229-231`), over any
weight ring `R` (e.g. `ℤ` or `ℝ`). -/
@[expose]
def mcspRestrictedDD (n : ℕ) (blocks : List BlockSpec) (W : ℕ) (doRestrict : Bool)
    (R : Type*) [Ring R] : DecisionDiagram (blocks.length + 1) R :=
  (mcspExactDD n blocks R).restrict
    (alg1KeepNode n blocks W doRestrict)
    (alg1KeepNode_root n blocks W doRestrict R)
    (alg1KeepNode_terminal n blocks W doRestrict R)

/-- **Restrictedness of `D'` (`main.tex:229-231`)**: `mcspRestrictedDD` is a restricted decision
diagram for `mcspBoolProblem` over any ordered ring `R` (in particular `ℝ` and `ℤ`), so
`Sol(D') ⊆ Sol(D) = Sol(MCSP)` and every optimal solution of `D'` has weight at least the optimal
MCSP value. -/
theorem mcspRestrictedDD_isRestrictedFor
    {n : ℕ} {blocks : List BlockSpec} {W : ℕ} {doRestrict : Bool}
    {R : Type*} [Ring R] [LE R]
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n) :
    (mcspRestrictedDD n blocks W doRestrict R).IsRestrictedFor (mcspBoolProblem n blocks R) :=
  DecisionDiagram.restrict_isRestrictedFor (mcspExactDD_isExactWeightedFor hbounds) _ _ _

/-- `Sol(D') ⊆ Sol(D)` for the restricted DD built by Algorithm 1 (`main.tex:230`). -/
theorem mcspRestrictedDD_sol_subset
    (n : ℕ) (blocks : List BlockSpec) (W : ℕ) (doRestrict : Bool) (R : Type*) [Ring R] :
    (mcspRestrictedDD n blocks W doRestrict R).sol ⊆ (mcspExactDD n blocks R).sol :=
  DecisionDiagram.restrict_sol_subset _ _ _ _

/-! ## Core Loop Invariant and Algorithm 1 Correctness (`main.tex:236-279`) -/

section Alg1Correctness

variable {n : ℕ} {blocks : List BlockSpec} {W : ℕ} {doRestrict : Bool}

private lemma restrictedDD_arcWeight_eq {j : Fin (blocks.length + 1)}
    (u : (mcspRestrictedDD n blocks W doRestrict ℤ).Node j.castSucc) (d : Bool) :
    (mcspRestrictedDD n blocks W doRestrict ℤ).arcWeight j u d =
      (mcspExactDD n blocks ℤ).arcWeight j u.1 d :=
  DecisionDiagram.restrict_arcWeight j u d

private lemma restrictedDD_arcTarget_eq_some_iff {j : Fin (blocks.length + 1)}
    {u : (mcspRestrictedDD n blocks W doRestrict ℤ).Node j.castSucc}
    {v : (mcspRestrictedDD n blocks W doRestrict ℤ).Node j.succ} {d : Bool} :
    (mcspRestrictedDD n blocks W doRestrict ℤ).arcTarget j u d = some v ↔
      (mcspExactDD n blocks ℤ).arcTarget j u.1 d = some v.1 :=
  DecisionDiagram.restrict_arcTarget_eq_some_iff

private lemma restrictedDD_arcTarget_block_iff
    {j : Fin (blocks.length + 1)} (hj : j.1 < blocks.length)
    (u : (mcspRestrictedDD n blocks W doRestrict ℤ).Node j.castSucc)
    (v : (mcspRestrictedDD n blocks W doRestrict ℤ).Node j.succ) (d : Bool) :
    (mcspRestrictedDD n blocks W doRestrict ℤ).arcTarget j u d = some v ↔
      (d = false ∧ v.1.bits = u.1.bits) ∨
      (d = true ∧ blockUncovered u.1.bits blocks[j.1] = true ∧
        v.1.bits = clearBlock u.1.bits blocks[j.1]) := by
  rw [restrictedDD_arcTarget_eq_some_iff, mcspExactDD_arcTarget_block hj]
  cases d with
  | false =>
    simp only [↓reduceIte, Bool.false_eq_true, false_and, or_false, true_and]
    constructor
    · intro h
      have hv := Option.some.inj h
      rw [← hv]; rfl
    · intro hbits
      congr 1
      exact MCSPStageState.ext hbits.symm
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte, false_and, false_or, true_and]
    by_cases hunc : blockUncovered (stageBits u.1) blocks[j.1] = true
    · simp only [hunc, ↓reduceIte]
      constructor
      · intro h
        have hv := Option.some.inj h
        rw [← hv]; exact ⟨hunc, rfl⟩
      · intro hbits
        congr 1
        exact MCSPStageState.ext hbits.2.symm
    · simp only [hunc]
      constructor
      · intro h; cases h
      · intro h; exact absurd h.1 hunc

/-- **Core Loop Invariant of Algorithm 1**: at every layer `k ≤ blocks.length`, for every retained
node `u` in `mcspRestrictedDD` with stored weight `c`, `c` is the exact minimum `r`-`u` partial
path weight in `mcspRestrictedDD` (realized by some partial path `p` and `≤ q.weight` for all
partial paths `q`). -/
theorem layerAt_minPathWeight_invariant (k : Fin (blocks.length + 1))
    (u : (mcspRestrictedDD n blocks W doRestrict ℤ).Node k.castSucc) (c : ℤ)
    (hlook : assocLookup (layerAt n blocks W doRestrict k.1) u.1.bits = some c) :
    (∃ p : (mcspRestrictedDD n blocks W doRestrict ℤ).PartialPath k.castSucc u,
      p.weight = c) ∧
    (∀ q : (mcspRestrictedDD n blocks W doRestrict ℤ).PartialPath k.castSucc u,
      c ≤ q.weight) := by
  revert u c hlook
  refine Fin.induction ?_ ?_ k
  · intro u c hlook
    have hu : u = (mcspRestrictedDD n blocks W doRestrict ℤ).root :=
      (mcspRestrictedDD n blocks W doRestrict ℤ).root_unique u
    subst hu
    have hc : c = (n : ℤ) := by
      have h0 : assocLookup (layerAt n blocks W doRestrict 0) (rootState n) = some (n : ℤ) := by
        simp [layerAt, assocLookup]
      change assocLookup (layerAt n blocks W doRestrict 0) (rootState n) = some c at hlook
      rw [h0] at hlook
      exact (Option.some.inj hlook).symm
    subst hc
    refine ⟨⟨DecisionDiagram.PartialPath.nil,
      DecisionDiagram.PartialPath.weight_nil (mcspRestrictedDD n blocks W doRestrict ℤ)⟩, ?_⟩
    intro q
    have hr : q = DecisionDiagram.PartialPath.nil := DecisionDiagram.PartialPath.eq_nil q
    have hq : q.weight = (n : ℤ) := by
      rw [hr]
      exact DecisionDiagram.PartialPath.weight_nil (mcspRestrictedDD n blocks W doRestrict ℤ)
    exact le_of_eq hq.symm
  · intro j ih v c hlook
    have hj : j.1 < blocks.length := j.2
    have hv_mem_layer : (v.1.bits, c) ∈ layerAt n blocks W doRestrict (j.1 + 1) :=
      (assocLookup_eq_some_iff_mem (layerAt_keys_nodup n blocks W doRestrict (j.1 + 1))).mp hlook
    have hv_mem_exp : (v.1.bits, c) ∈
        expandLayer blocks[j.1] (layerAt n blocks W doRestrict j.1) := by
      dsimp only [layerAt] at hv_mem_layer
      simp only [hj, ↓reduceDIte] at hv_mem_layer
      split_ifs at hv_mem_layer
      · exact restrictLayer_subset W _ _ hv_mem_layer
      · exact hv_mem_layer
    have hv_look_exp :
        assocLookup (expandLayer blocks[j.1] (layerAt n blocks W doRestrict j.1)) v.1.bits =
          some c :=
      (assocLookup_eq_some_iff_mem (expandLayer_keys_nodup _ _)).mpr hv_mem_exp
    obtain ⟨⟨e, he_mem, d, hstep⟩, hmin_exp⟩ :=
      (expandLayer_lookup_eq_some_iff blocks[j.1] _ v.1.bits c).mp hv_look_exp
    constructor
    · -- Existence of a partial path achieving weight `c`.
      have he_look : assocLookup (layerAt n blocks W doRestrict j.1) e.1 = some e.2 :=
        (assocLookup_eq_some_iff_mem (layerAt_keys_nodup _ _ _ _ _)).mpr he_mem
      have hroot_eq : j.castSucc.castSucc.1 = 0 → e.1 = rootState n := by
        intro h0
        have hj0 : j.1 = 0 := h0
        rw [hj0] at he_mem
        simp only [layerAt, List.mem_singleton] at he_mem
        exact congrArg Prod.fst he_mem
      let u0 : MCSPStageState n blocks.length j.castSucc.castSucc :=
        mkStageState j.castSucc.castSucc e.1 hroot_eq
          (by rw [Fin.val_castSucc, Fin.val_castSucc]; omega)
      have hu_keep : alg1KeepNode n blocks W doRestrict j.castSucc.castSucc u0 = true := by
        unfold alg1KeepNode
        have hle : j.1 ≤ blocks.length := Nat.le_of_lt hj
        simp only [Fin.val_castSucc, hle, ↓reduceIte, u0, mkStageState_bits, he_look,
          Option.isSome_some]
      let u : (mcspRestrictedDD n blocks W doRestrict ℤ).Node j.castSucc.castSucc := ⟨u0, hu_keep⟩
      obtain ⟨p, hp⟩ := (ih u e.2 he_look).1
      have harc : (mcspRestrictedDD n blocks W doRestrict ℤ).arcTarget j.castSucc u d = some v := by
        rw [restrictedDD_arcTarget_block_iff (by rw [Fin.val_castSucc]; exact hj)]
        rcases hstep with ⟨rfl, hv_eq, rfl⟩ | ⟨rfl, hunc, hv_eq, rfl⟩
        · left; exact ⟨rfl, hv_eq⟩
        · right; exact ⟨rfl, hunc, hv_eq⟩
      refine ⟨DecisionDiagram.PartialPath.snoc p d harc, ?_⟩
      rw [DecisionDiagram.PartialPath.weight_snoc p d harc, hp]
      rcases hstep with ⟨rfl, _, rfl⟩ | ⟨rfl, _, _, rfl⟩
      · rw [restrictedDD_arcWeight_eq,
          mcspExactDD_arcWeight_block_false (by rw [Fin.val_castSucc]; exact hj), add_zero]
      · rw [restrictedDD_arcWeight_eq,
          mcspExactDD_arcWeight_block_true (by rw [Fin.val_castSucc]; exact hj)]
        dsimp only [Fin.val_castSucc]
        omega
    · -- Every partial path `q` into `v` has weight `≥ c`.
      intro q
      obtain ⟨u, q', d', harc', rfl⟩ := DecisionDiagram.PartialPath.cases_succ (j := j.castSucc) q
      have hu_keep : (assocLookup (layerAt n blocks W doRestrict j.1) u.1.bits).isSome = true := by
        have h := u.2
        unfold alg1KeepNode at h
        have hle : j.castSucc.castSucc.1 ≤ blocks.length := by
          rw [Fin.val_castSucc, Fin.val_castSucc]; omega
        simpa [hle] using h
      obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.mp hu_keep
      have hcu_mem : (u.1.bits, cu) ∈ layerAt n blocks W doRestrict j.1 :=
        (assocLookup_eq_some_iff_mem (layerAt_keys_nodup _ _ _ _ _)).mp hcu
      have hq'_ge : cu ≤ q'.weight := (ih u cu hcu).2 q'
      have harc_step := (restrictedDD_arcTarget_block_iff
        (by rw [Fin.val_castSucc]; exact hj) u v d').mp harc'
      rw [DecisionDiagram.PartialPath.weight_snoc q' d' harc']
      rcases harc_step with ⟨rfl, hv_eq⟩ | ⟨rfl, hunc, hv_eq⟩
      · rw [restrictedDD_arcWeight_eq,
          mcspExactDD_arcWeight_block_false (by rw [Fin.val_castSucc]; exact hj), add_zero]
        have hle := hmin_exp (u.1.bits, cu) hcu_mem false cu (Or.inl ⟨rfl, hv_eq, rfl⟩)
        exact le_trans hle hq'_ge
      · rw [restrictedDD_arcWeight_eq,
          mcspExactDD_arcWeight_block_true (by rw [Fin.val_castSucc]; exact hj)]
        dsimp only [Fin.val_castSucc]
        have hle := hmin_exp (u.1.bits, cu) hcu_mem true (cu - (blocks[j.1].len : ℤ) + 1)
          (Or.inr ⟨rfl, hunc, hv_eq, rfl⟩)
        omega

/-- When restriction is skipped (`doRestrict = false`), every node reachable in `mcspExactDD` at
layer `k ≤ blocks.length` is retained in `layerAt`, with stored weight at most the partial path
weight (`main.tex:277`). -/
theorem layerAt_exact_reachable {k : Fin (blocks.length + 1)}
    {u : (mcspExactDD n blocks ℤ).Node k.castSucc}
    (p : (mcspExactDD n blocks ℤ).PartialPath k.castSucc u) :
    ∃ c, assocLookup (layerAt n blocks W false k.1) u.bits = some c ∧ c ≤ p.weight := by
  revert u p
  refine Fin.induction
    (motive := fun k ↦ ∀ {u : (mcspExactDD n blocks ℤ).Node k.castSucc}
      (p : (mcspExactDD n blocks ℤ).PartialPath k.castSucc u),
      ∃ c, assocLookup (layerAt n blocks W false k.1) (stageBits u) = some c ∧ c ≤ p.weight)
    ?_ ?_ k
  · intro u p
    have hu : u = (mcspExactDD n blocks ℤ).root := (mcspExactDD n blocks ℤ).root_unique u
    subst hu
    have hr : p = DecisionDiagram.PartialPath.nil := DecisionDiagram.PartialPath.eq_nil p
    have hp : p.weight = (n : ℤ) := by
      rw [hr]
      exact DecisionDiagram.PartialPath.weight_nil (mcspExactDD n blocks ℤ)
    refine ⟨(n : ℤ), ?_, le_of_eq hp.symm⟩
    simp [layerAt, assocLookup, mcspExactDD_root_bits]
  · intro j ih v p
    obtain ⟨u, p', d, harc, rfl⟩ := DecisionDiagram.PartialPath.cases_succ (j := j.castSucc) p
    have hj : j.1 < blocks.length := j.2
    obtain ⟨cu, hcu, hcule⟩ := ih p'
    have hcu_mem : (u.bits, cu) ∈ layerAt n blocks W false j.1 :=
      (assocLookup_eq_some_iff_mem (layerAt_keys_nodup _ _ _ _ _)).mp hcu
    have harc_eq := harc
    rw [mcspExactDD_arcTarget_block (by rw [Fin.val_castSucc]; exact hj)] at harc_eq
    have hlayer : layerAt n blocks W false (j.1 + 1) =
        expandLayer blocks[j.1] (layerAt n blocks W false j.1) := by
      simp [layerAt, hj]
    rw [Fin.val_succ, hlayer]
    cases d with
    | false =>
      simp only [↓reduceIte] at harc_eq
      have hv_eq : v.bits = u.bits := by
        have hv := Option.some.inj harc_eq
        rw [← hv]; rfl
      obtain ⟨c, hc, hcle⟩ := expandLayer_lookup_isSome_of_step blocks[j.1] _ hcu_mem
        (Or.inl ⟨rfl, hv_eq, rfl⟩)
      refine ⟨c, hc, ?_⟩
      rw [DecisionDiagram.PartialPath.weight_snoc p' false harc,
        mcspExactDD_arcWeight_block_false (by rw [Fin.val_castSucc]; exact hj), add_zero]
      exact le_trans hcle hcule
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte] at harc_eq
      split_ifs at harc_eq with hunc
      have hv_eq : v.bits = clearBlock u.bits blocks[j.1] := by
        have hv := Option.some.inj harc_eq
        rw [← hv]; rfl
      obtain ⟨c, hc, hcle⟩ := expandLayer_lookup_isSome_of_step blocks[j.1] _ hcu_mem
        (Or.inr ⟨rfl, hunc, hv_eq, rfl⟩)
      refine ⟨c, hc, ?_⟩
      rw [DecisionDiagram.PartialPath.weight_snoc p' true harc,
        mcspExactDD_arcWeight_block_true (by rw [Fin.val_castSucc]; exact hj)]
      dsimp only [Fin.val_castSucc]
      omega

/-- **Exact characterization of `runAlg1OnBlocks`**: whenever `doRestrict = false` or `1 ≤ W`,
Algorithm 1 returns the exact minimum `r`-`T` path weight of `mcspRestrictedDD`. -/
theorem runAlg1OnBlocks_eq_minPathWeight (hW : doRestrict = true → 1 ≤ W) :
    (∃ p : (mcspRestrictedDD n blocks W doRestrict ℤ).Path,
      p.weight = runAlg1OnBlocks n blocks W doRestrict) ∧
    (∀ q : (mcspRestrictedDD n blocks W doRestrict ℤ).Path,
      runAlg1OnBlocks n blocks W doRestrict ≤ q.weight) := by
  have hne : layerAt n blocks W doRestrict blocks.length ≠ [] :=
    layerAt_ne_nil n blocks W doRestrict hW blocks.length
  cases hL : layerAt n blocks W doRestrict blocks.length with
  | nil => exact absurd hL hne
  | cons hd tl =>
    let res := tl.foldl (fun acc e ↦ min acc e.2) hd.2
    have hmin_eq : minLayerWeight (layerAt n blocks W doRestrict blocks.length) = some res := by
      simp [hL, minLayerWeight, res]
    have hrun : runAlg1OnBlocks n blocks W doRestrict = res := by
      simp [runAlg1OnBlocks, hmin_eq]
    rw [hrun]
    obtain ⟨⟨e, he_mem, he_val⟩, hmin_all⟩ := minLayerWeight_eq_some_iff.mp hmin_eq
    have he_look : assocLookup (layerAt n blocks W doRestrict blocks.length) e.1 = some e.2 :=
      (assocLookup_eq_some_iff_mem (layerAt_keys_nodup _ _ _ _ _)).mpr he_mem
    constructor
    · -- Build an `r`-`T` path of weight `res`.
      have hroot_eq : (Fin.last blocks.length).castSucc.1 = 0 → e.1 = rootState n := by
        intro h0
        have hm0 : blocks.length = 0 := h0
        rw [hm0] at he_mem
        simp only [layerAt, List.mem_singleton] at he_mem
        exact congrArg Prod.fst he_mem
      let u0 : MCSPStageState n blocks.length (Fin.last blocks.length).castSucc :=
        mkStageState (Fin.last blocks.length).castSucc e.1 hroot_eq
          (by rw [Fin.val_castSucc, Fin.val_last]; omega)
      have hu_keep : alg1KeepNode n blocks W doRestrict (Fin.last blocks.length).castSucc u0 =
          true := by
        unfold alg1KeepNode
        simp only [Fin.val_castSucc, Fin.val_last, le_refl, ↓reduceIte, u0, mkStageState_bits,
          he_look, Option.isSome_some]
      let u : (mcspRestrictedDD n blocks W doRestrict ℤ).Node (Fin.last blocks.length).castSucc :=
        ⟨u0, hu_keep⟩
      obtain ⟨p, hp⟩ := (layerAt_minPathWeight_invariant (Fin.last blocks.length) u e.2 he_look).1
      have harc : (mcspRestrictedDD n blocks W doRestrict ℤ).arcTarget
          (Fin.last blocks.length) u true =
          some (mcspRestrictedDD n blocks W doRestrict ℤ).terminal := by
        rw [restrictedDD_arcTarget_eq_some_iff, mcspExactDD_arcTarget_last]
        simp [show ((mcspRestrictedDD n blocks W doRestrict ℤ).terminal).1 =
            (mcspExactDD n blocks ℤ).terminal from
          congrArg Subtype.val DecisionDiagram.restrict_terminal]
      let pfull := DecisionDiagram.PartialPath.snoc p true harc
      refine ⟨DecisionDiagram.Path.ofPartialPath pfull, ?_⟩
      rw [DecisionDiagram.Path.weight_ofPartialPath pfull]
      dsimp only [pfull]
      rw [DecisionDiagram.PartialPath.weight_snoc p true harc, hp, he_val,
        restrictedDD_arcWeight_eq, mcspExactDD_arcWeight_last, add_zero]
    · -- Every `r`-`T` path `q` has weight `≥ res`.
      intro q
      let u := q.node (Fin.last blocks.length).castSucc
      have hu_keep : (assocLookup (layerAt n blocks W doRestrict blocks.length) u.1.bits).isSome =
          true := by
        have h := u.2
        unfold alg1KeepNode at h
        simpa using h
      obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.mp hu_keep
      have hcu_mem : (u.1.bits, cu) ∈ layerAt n blocks W doRestrict blocks.length :=
        (assocLookup_eq_some_iff_mem (layerAt_keys_nodup _ _ _ _ _)).mp hcu
      have hres_le : res ≤ cu := hmin_all (u.1.bits, cu) hcu_mem
      let hpref := q.toPartialPathPrefix (Fin.last blocks.length).castSucc
      have hcu_le : cu ≤ hpref.weight :=
        (layerAt_minPathWeight_invariant (Fin.last blocks.length) u cu hcu).2 hpref
      have hq_eq : q.weight = hpref.weight := by
        rw [DecisionDiagram.Path.weight_eq_prefix_add_last q,
          restrictedDD_arcWeight_eq, mcspExactDD_arcWeight_last, add_zero]
      rw [hq_eq]
      exact le_trans hres_le hcu_le

end Alg1Correctness

/-- **Algorithm 1 Upper-Bound Correctness (`main.tex:236-267`)**: for any two related strings
`s₁, s₂` and layer width bound `1 ≤ W`, Algorithm 1 returns the exact objective value of a valid
`CommonStringPartition s₁ s₂`, which is an upper bound on the optimal MCSP objective value
`mcspOptVal s₁ s₂ hrel`. -/
theorem alg1UpperBound_valid_upper_bound {α : Type*} [DecidableEq α]
    {s₁ s₂ : List α} (hrel : StringsRelated s₁ s₂) {W : ℕ} (hW : 1 ≤ W) :
    (∃ P : CommonStringPartition s₁ s₂, (P.size : ℤ) = alg1UpperBound s₁ s₂ W) ∧
    (mcspOptVal s₁ s₂ hrel : ℤ) ≤ alg1UpperBound s₁ s₂ W := by
  let blocks := sortBlocksDesc (allBlocksGeTwo s₁ s₂)
  have hvalid : ∀ b ∈ blocks, IsValidBlock s₁ s₂ b := fun b hb ↦
    ((mem_sortBlocksDesc_allBlocksGeTwo_iff hrel.length_eq).mp hb).1
  obtain ⟨p, hp⟩ := (runAlg1OnBlocks_eq_minPathWeight (n := s₁.length) (blocks := blocks)
    (W := W) (doRestrict := true) (fun _ ↦ hW)).1
  let pExact := DecisionDiagram.restrictPathEmbed p
  obtain ⟨P, hP⟩ := mcspExactDD_path_to_partition (W := ℤ) hrel hvalid pExact
  have hPeq : (P.size : ℤ) = alg1UpperBound s₁ s₂ W := by
    have hrew : pExact.weight = p.weight := DecisionDiagram.restrictPathEmbed_weight p
    rw [hP, hrew, hp]
    rfl
  refine ⟨⟨P, hPeq⟩, ?_⟩
  rw [← hPeq]
  exact_mod_cast mcspOptVal_le hrel P

/-- **Exact DD Algorithm Correctness (`main.tex:277`)**: skipping the restriction step in
Algorithm 1 computes the exact optimal objective value of the MCSP. -/
theorem alg1Exact_eq_mcspOptVal {α : Type*} [DecidableEq α]
    {s₁ s₂ : List α} (hrel : StringsRelated s₁ s₂) :
    alg1Exact s₁ s₂ = (mcspOptVal s₁ s₂ hrel : ℤ) := by
  let blocks := sortBlocksDesc (allBlocksGeTwo s₁ s₂)
  have hcomplete : ∀ b, b ∈ blocks ↔ IsValidBlock s₁ s₂ b ∧ 2 ≤ b.len := fun _ ↦
    mem_sortBlocksDesc_allBlocksGeTwo_iff hrel.length_eq
  have hvalid : ∀ b ∈ blocks, IsValidBlock s₁ s₂ b := fun b hb ↦ ((hcomplete b).mp hb).1
  obtain ⟨p, hp⟩ := (runAlg1OnBlocks_eq_minPathWeight (n := s₁.length) (blocks := blocks)
    (W := 0) (doRestrict := false) (by simp)).1
  -- Upper bound: `mcspOptVal ≤ alg1Exact`.
  obtain ⟨P, hP⟩ := mcspExactDD_path_to_partition (W := ℤ) hrel hvalid
    (DecisionDiagram.restrictPathEmbed p)
  have hge : (mcspOptVal s₁ s₂ hrel : ℤ) ≤ alg1Exact s₁ s₂ := by
    have hPeq : (P.size : ℤ) = alg1Exact s₁ s₂ := by
      have hrew : (DecisionDiagram.restrictPathEmbed p).weight = p.weight :=
        DecisionDiagram.restrictPathEmbed_weight p
      rw [hP, hrew, hp]
      rfl
    rw [← hPeq]
    exact_mod_cast mcspOptVal_le hrel P
  -- Lower bound: `alg1Exact ≤ mcspOptVal`.
  obtain ⟨Popt, hPopt⟩ := exists_commonStringPartition_optVal hrel
  obtain ⟨q, hq⟩ := mcspExactDD_partition_to_path (W := ℤ) hrel hcomplete Popt
  let hpref := q.toPartialPathPrefix (Fin.last blocks.length).castSucc
  obtain ⟨c, hc_look, hc_le⟩ := layerAt_exact_reachable (W := 0) hpref
  have hne : layerAt s₁.length blocks 0 false blocks.length ≠ [] :=
    layerAt_ne_nil _ _ _ false (by simp) _
  cases hL : layerAt s₁.length blocks 0 false blocks.length with
  | nil => exact absurd hL hne
  | cons hd tl =>
    let res := tl.foldl (fun acc e ↦ min acc e.2) hd.2
    have hmin_eq : minLayerWeight (layerAt s₁.length blocks 0 false blocks.length) = some res := by
      simp [hL, minLayerWeight, res]
    have halg_eq : alg1Exact s₁ s₂ = res := by
      simp [alg1Exact, runAlg1OnBlocks, blocks, hmin_eq]
    have hres_le_c : res ≤ c := by
      have hmem : ((q.node (Fin.last blocks.length).castSucc).bits, c) ∈
          layerAt s₁.length blocks 0 false blocks.length :=
        (assocLookup_eq_some_iff_mem (layerAt_keys_nodup _ _ _ _ _)).mp hc_look
      exact (minLayerWeight_eq_some_iff.mp hmin_eq).2 _ hmem
    have hq_eq : q.weight = hpref.weight := by
      rw [DecisionDiagram.Path.weight_eq_prefix_add_last q, mcspExactDD_arcWeight_last, add_zero]
    have hle : alg1Exact s₁ s₂ ≤ (mcspOptVal s₁ s₂ hrel : ℤ) := by
      calc alg1Exact s₁ s₂ = res := halg_eq
        _ ≤ c := hres_le_c
        _ ≤ hpref.weight := hc_le
        _ = q.weight := hq_eq.symm
        _ = (Popt.size : ℤ) := hq
        _ = (mcspOptVal s₁ s₂ hrel : ℤ) := by rw [hPopt]
    exact le_antisymm hle hge

/-! ## Width-1 Restricted DD Equals the Greedy Approach (`main.tex:487`) -/

/-- Direct greedy block selection scanning `blocks` in order and taking every block whose
positions are still uncovered (`main.tex:487`). -/
@[expose]
def greedyStepState {n : ℕ} (blocks : List BlockSpec) : ℕ → MCSPState n × ℤ
  | 0 => (rootState n, (n : ℤ))
  | k + 1 =>
    if hk : k < blocks.length then
      let (st, c) := greedyStepState blocks k
      let b := blocks[k]
      if blockUncovered st b then
        (clearBlock st b, c - (b.len : ℤ) + 1)
      else
        (st, c)
    else
      greedyStepState blocks k

lemma greedyStepState_zero {n : ℕ} (blocks : List BlockSpec) :
    greedyStepState (n := n) blocks 0 = (rootState n, (n : ℤ)) := by
  rfl

lemma greedyStepState_succ_of_lt {n : ℕ} (blocks : List BlockSpec) {k : ℕ}
    (hk : k < blocks.length) :
    greedyStepState (n := n) blocks (k + 1) =
      let (st, c) := greedyStepState (n := n) blocks k
      let b := blocks[k]
      if blockUncovered st b then (clearBlock st b, c - (b.len : ℤ) + 1) else (st, c) := by
  simp [greedyStepState, hk]

lemma greedyStepState_succ_of_not_lt {n : ℕ} (blocks : List BlockSpec) {k : ℕ}
    (hk : ¬ k < blocks.length) :
    greedyStepState (n := n) blocks (k + 1) = greedyStepState (n := n) blocks k := by
  simp [greedyStepState, hk]

private lemma restrictLayer_one_singleton {α : Type*} (e : α × ℤ) :
    restrictLayer 1 [e] = [e] := by
  unfold restrictLayer
  have hperm := List.mergeSort_perm [e] (fun e₁ e₂ ↦ decide (e₁.2 ≤ e₂.2))
  rw [List.perm_singleton.mp hperm]
  rfl

private lemma restrictLayer_one_pair_lt {α : Type*} {e₁ e₂ : α × ℤ} (hlt : e₂.2 < e₁.2) :
    restrictLayer 1 [e₁, e₂] = [e₂] := by
  have hlen : (restrictLayer 1 [e₁, e₂]).length = 1 := by
    rw [restrictLayer_length_eq]
    simp
  cases h : restrictLayer 1 [e₁, e₂] with
  | nil => simp [h] at hlen
  | cons x tl =>
    have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa [h] using hlen)
    subst htl
    have hx_mem : x ∈ [e₁, e₂] :=
      restrictLayer_subset 1 [e₁, e₂] x (by rw [h]; exact List.mem_cons_self ..)
    rcases List.mem_pair.mp hx_mem with hxe₁ | hxe₂
    · subst hxe₁
      exfalso
      have he2_not : e₂ ∉ restrictLayer 1 [x, e₂] := by
        rw [h, List.mem_singleton]
        intro heq; rw [heq] at hlt; omega
      have hle := restrictLayer_le_discarded 1 [x, e₂]
        (by rw [h]; exact List.mem_cons_self ..) (by simp) he2_not
      omega
    · subst hxe₂; rfl

/-- **Width-1 Greedy Equivalence (`main.tex:487`)**: when all blocks have length at least `2`
and fit within `n`, the restricted decision diagram `DD₁` (layer width `W = 1`) maintains at
every layer the exact greedy state `(st_k, c_k)`, always selecting block `b_k` whenever it is
non-overlapping because `c_k - t_k + 1 < c_k`. -/
theorem layerAt_width_one_eq_greedy (n : ℕ) (blocks : List BlockSpec)
    (hge2 : ∀ b ∈ blocks, 2 ≤ b.len)
    (hbounds : ∀ b ∈ blocks, b.k₁ + b.len ≤ n) (k : ℕ) :
    layerAt n blocks 1 true k = [greedyStepState blocks k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < blocks.length
    · dsimp only [layerAt, greedyStepState]
      simp only [hk, ↓reduceDIte, ↓reduceIte]
      rw [ih]
      set cur := greedyStepState blocks k
      set b := blocks[k]
      have hb2 : 2 ≤ b.len := hge2 b (List.getElem_mem hk)
      have hbk1 : b.k₁ + b.len ≤ n := hbounds b (List.getElem_mem hk)
      by_cases hunc : blockUncovered cur.1 b = true
      · simp only [hunc, ↓reduceIte]
        have hne_state : cur.1 ≠ clearBlock cur.1 b := by
          intro heq
          have hpos : b.k₁ < n := by omega
          have h1 := ((blockUncovered_eq_true_iff cur.1 b).mp hunc).1 ⟨b.k₁, hpos⟩ (le_refl _)
            (by dsimp only; omega)
          have h2 : (clearBlock cur.1 b).1 ⟨b.k₁, hpos⟩ = false := by
            rw [clearBlock_fst]
            have hr : b.k₁ ≤ b.k₁ ∧ b.k₁ < b.k₁ + b.len := ⟨le_refl _, by omega⟩
            simp [hr]
          rw [← heq, h1] at h2
          exact Bool.false_ne_true h2.symm
        have hexp : expandLayer b [cur] = [cur, (clearBlock cur.1 b, cur.2 - (b.len : ℤ) + 1)] := by
          simp [expandLayer, expandStep, insertMin, hunc, hne_state]
        rw [hexp]
        exact restrictLayer_one_pair_lt (by omega)
      · simp only [hunc]
        have hexp : expandLayer b [cur] = [cur] := by
          simp [expandLayer, expandStep, insertMin, hunc]
        rw [hexp]
        exact restrictLayer_one_singleton cur
    · dsimp only [layerAt, greedyStepState]
      simp only [hk, ↓reduceDIte]
      exact ih

/-! ## Transition-Count, Bit-Work, and `O(W n^4)` Complexity Bounds (`main.tex:277-282`) -/

/-- Total number of outgoing transitions examined across all layers of Algorithm 1 is at most
`2 * W * |B| ≤ 2 * W * n^3` (`main.tex:281-282`). -/
theorem alg1_total_transitions_le {α : Type*} [DecidableEq α]
    (s₁ s₂ : List α) {W : ℕ} (hW : 1 ≤ W) :
    let blocks := sortBlocksDesc (allBlocksGeTwo s₁ s₂)
    (∑ k : Fin blocks.length, 2 * (layerAt s₁.length blocks W true k.1).length) ≤
      2 * W * s₁.length ^ 3 := by
  intro blocks
  have hsum :
      (∑ k : Fin blocks.length, 2 * (layerAt s₁.length blocks W true k.1).length) ≤
        ∑ _k : Fin blocks.length, (2 * W) := by
    apply Finset.sum_le_sum
    intro k _
    exact Nat.mul_le_mul_left 2 (layerAt_width_le s₁.length blocks hW k.1).2
  have hblen : blocks.length ≤ s₁.length ^ 3 := by
    rw [(sortBlocksDesc_perm _).length_eq]
    exact allBlocksGeTwo_length_le_cube s₁ s₂
  calc (∑ k : Fin blocks.length, 2 * (layerAt s₁.length blocks W true k.1).length)
      ≤ ∑ _k : Fin blocks.length, (2 * W) := hsum
    _ = blocks.length * (2 * W) := by simp
    _ = 2 * W * blocks.length := by ring
    _ ≤ 2 * W * s₁.length ^ 3 := Nat.mul_le_mul_left (2 * W) hblen

/-- Total bitstring-hashing work (`O(n)` per transition across all layers) is bounded by
`2 * W * n^4` (`main.tex:275, 281-282`). -/
theorem alg1_total_bit_work_le {α : Type*} [DecidableEq α]
    (s₁ s₂ : List α) {W : ℕ} (hW : 1 ≤ W) :
    let blocks := sortBlocksDesc (allBlocksGeTwo s₁ s₂)
    s₁.length * (∑ k : Fin blocks.length, 2 * (layerAt s₁.length blocks W true k.1).length) ≤
      2 * W * s₁.length ^ 4 := by
  intro blocks
  calc s₁.length * (∑ k : Fin blocks.length, 2 * (layerAt s₁.length blocks W true k.1).length)
      ≤ s₁.length * (2 * W * s₁.length ^ 3) :=
        Nat.mul_le_mul_left s₁.length (alg1_total_transitions_le s₁ s₂ hW)
    _ = 2 * W * s₁.length ^ 4 := by ring

/-- Asymptotic complexity simplification (`main.tex:282`):
`n^3 + n^3 log(n^3) + W n^4 ≤ 5 W n^4` for all `1 ≤ W` and `1 ≤ n`, witnessing
`O(n^3 + n^3 log(n^3) + W n^4) = O(W n^4)`. -/
theorem alg1_complexity_dominance {W n : ℕ} (hW : 1 ≤ W) (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 + (n : ℝ) ^ 3 * Real.log ((n : ℝ) ^ 3) + (W : ℝ) * (n : ℝ) ^ 4 ≤
      5 * (W : ℝ) * (n : ℝ) ^ 4 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hWR : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : Real.log ((n : ℝ) ^ 3) ≤ 3 * (n : ℝ) := by
    rw [Real.log_pow]
    have h1 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
    have h2 : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith
    push_cast
    linarith
  have hn3_le_n4 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    have : (n : ℝ) ^ 3 * 1 ≤ (n : ℝ) ^ 3 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hnR (by positivity)
    linarith [show (n : ℝ) ^ 3 * (n : ℝ) = (n : ℝ) ^ 4 by ring]
  have hterm2 : (n : ℝ) ^ 3 * Real.log ((n : ℝ) ^ 3) ≤ 3 * (n : ℝ) ^ 4 := by
    calc (n : ℝ) ^ 3 * Real.log ((n : ℝ) ^ 3)
        ≤ (n : ℝ) ^ 3 * (3 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 3 * (n : ℝ) ^ 4 := by ring
  have hn4_le_Wn4 : (n : ℝ) ^ 4 ≤ (W : ℝ) * (n : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_right hWR (show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity)
    linarith
  linarith

end Papers.arxiv_2110_05168

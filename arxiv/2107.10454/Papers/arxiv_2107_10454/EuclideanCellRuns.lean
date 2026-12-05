module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.EuclideanPhases2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal Cell Runs, 4-Way Child Partition Gluing & `AroraCellDecomp` (`main.tex:507-510`)

This module provides the combinatorial infrastructure for extracting a portal-respecting quadtree
cell decomposition (`AroraCellDecomp`) from any 3-phase-patched atomic walk (`fullAroraPatch`):
1. `maximalRuns` and its endpoint, flatten, length, and sub-predicate invariants;
2. `splitByPartition` and 4-way child gluing (`gluesTo_of_flatten`, `perm_flatMap_fin4`);
3. `AroraCellDecomp`, leaf triangle-inequality bounds, and `crossing_side_classify`.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators

/-! ### Maximal Contiguous Runs & 4-Way Child Partition Gluing -/

section MaximalRuns

/-- Extract all maximal nonempty contiguous sublists of elements satisfying `P`. -/
def maximalRuns {α : Type*} (P : α → Bool) : List α → List (List α)
  | [] => []
  | a :: tl =>
    if P a then
      match tl with
      | [] => [[a]]
      | b :: tl' =>
        if P b then
          match maximalRuns P (b :: tl') with
          | [] => [[a]]
          | r :: rs => (a :: r) :: rs
        else
          [a] :: maximalRuns P (b :: tl')
    else
      maximalRuns P tl

theorem maximalRuns_ne_nil {α : Type*} (P : α → Bool) :
    ∀ L : List α, ∀ r ∈ maximalRuns P L, r ≠ []
  | [], _, hr => by cases hr
  | a :: tl, r, hr => by
    unfold maximalRuns at hr
    by_cases hPa : P a = true
    · simp only [hPa, ↓reduceIte] at hr
      cases tl with
      | nil => simp only [List.mem_singleton] at hr; subst hr; exact List.cons_ne_nil _ _
      | cons b tl' =>
        by_cases hPb : P b = true
        · simp only [hPb, ↓reduceIte] at hr
          cases hrec : maximalRuns P (b :: tl') with
          | nil =>
            rw [hrec] at hr; simp only [List.mem_singleton] at hr
            subst hr; exact List.cons_ne_nil _ _
          | cons r₀ rs =>
            rw [hrec] at hr
            rcases List.mem_cons.mp hr with rfl | hmem
            · exact List.cons_ne_nil _ _
            · exact maximalRuns_ne_nil P (b :: tl') r (hrec ▸ List.mem_cons_of_mem _ hmem)
        · simp only [hPb, Bool.false_eq_true, ↓reduceIte] at hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact List.cons_ne_nil _ _
          · exact maximalRuns_ne_nil P (b :: tl') r hmem
    · simp only [hPa, Bool.false_eq_true, ↓reduceIte] at hr
      exact maximalRuns_ne_nil P tl r hr

theorem maximalRuns_head_of_P {α : Type*} (P : α → Bool) (a : α) (tl : List α)
    (hPa : P a = true) :
    ∃ r rs, maximalRuns P (a :: tl) = (a :: r) :: rs := by
  unfold maximalRuns
  simp only [hPa, ↓reduceIte]
  cases tl with
  | nil => exact ⟨[], [], rfl⟩
  | cons b tl' =>
    by_cases hPb : P b = true
    · simp only [hPb, ↓reduceIte]
      cases hrec : maximalRuns P (b :: tl') with
      | nil => exact ⟨[], [], rfl⟩
      | cons r₀ rs => exact ⟨r₀, rs, rfl⟩
    · simp only [hPb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], maximalRuns P (b :: tl'), rfl⟩

theorem maximalRuns_all_P {α : Type*} (P : α → Bool) :
    ∀ L : List α, ∀ r ∈ maximalRuns P L, ∀ s ∈ r, P s = true
  | [], _, hr, _, _ => by cases hr
  | a :: tl, r, hr, s, hs => by
    unfold maximalRuns at hr
    by_cases hPa : P a = true
    · simp only [hPa, ↓reduceIte] at hr
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hr; subst hr
        simp only [List.mem_singleton] at hs; subst hs; exact hPa
      | cons b tl' =>
        by_cases hPb : P b = true
        · simp only [hPb, ↓reduceIte] at hr
          cases hrec : maximalRuns P (b :: tl') with
          | nil =>
            rw [hrec] at hr; simp only [List.mem_singleton] at hr; subst hr
            simp only [List.mem_singleton] at hs; subst hs; exact hPa
          | cons r₀ rs =>
            rw [hrec] at hr
            rcases List.mem_cons.mp hr with rfl | hmem
            · rcases List.mem_cons.mp hs with rfl | hsr
              · exact hPa
              · exact maximalRuns_all_P P (b :: tl') r₀ (hrec ▸ List.mem_cons_self) s hsr
            · exact maximalRuns_all_P P (b :: tl') r (hrec ▸ List.mem_cons_of_mem _ hmem) s hs
        · simp only [hPb, Bool.false_eq_true, ↓reduceIte] at hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · simp only [List.mem_singleton] at hs; subst hs; exact hPa
          · exact maximalRuns_all_P P (b :: tl') r hmem s hs
    · simp only [hPa, Bool.false_eq_true, ↓reduceIte] at hr
      exact maximalRuns_all_P P tl r hr s hs

theorem maximalRuns_flatten_eq_filter {α : Type*} (P : α → Bool) :
    ∀ L : List α, (maximalRuns P L).flatten = L.filter P
  | [] => rfl
  | a :: tl => by
    unfold maximalRuns
    rw [List.filter_cons]
    by_cases hPa : P a = true
    · simp only [hPa, ↓reduceIte]
      cases tl with
      | nil => simp
      | cons b tl' =>
        by_cases hPb : P b = true
        · simp only [hPb, ↓reduceIte]
          have ih := maximalRuns_flatten_eq_filter P (b :: tl')
          obtain ⟨r₀, rs, hrec⟩ := maximalRuns_head_of_P P b tl' hPb
          rw [hrec] at ih ⊢
          simp only [List.flatten_cons, List.cons_append] at ih ⊢
          rw [ih]
        · simp only [hPb, Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.singleton_append]
          rw [maximalRuns_flatten_eq_filter P (b :: tl')]
    · simp only [hPa, Bool.false_eq_true, ↓reduceIte]
      exact maximalRuns_flatten_eq_filter P tl

theorem maximalRuns_eq_singleton_of_all {α : Type*} (P : α → Bool) :
    ∀ L : List α, L ≠ [] → (∀ s ∈ L, P s = true) → maximalRuns P L = [L]
  | [], hne, _ => absurd rfl hne
  | [a], _, hall => by
    have hPa := hall a List.mem_cons_self
    simp [maximalRuns, hPa]
  | a :: b :: tl, _, hall => by
    have hPa := hall a List.mem_cons_self
    have hPb := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := maximalRuns_eq_singleton_of_all P (b :: tl) (List.cons_ne_nil _ _)
      (fun s hs ↦ hall s (List.mem_cons_of_mem _ hs))
    simp [maximalRuns, hPa, hPb, ih]

theorem maximalRuns_length_le {α : Type*} (P : α → Bool) :
    ∀ L : List α,
      (maximalRuns P L).length ≤ (L.consecutivePairs.filter fun e ↦ P e.1 != P e.2).length + 1
  | [] => by simp [maximalRuns]
  | [a] => by
    by_cases hPa : P a = true <;> simp [maximalRuns, hPa, List.consecutivePairs]
  | a :: b :: tl => by
    have ih := maximalRuns_length_le P (b :: tl)
    rw [List.consecutivePairs_cons_cons, List.filter_cons]
    by_cases hPa : P a = true <;> by_cases hPb : P b = true
    · obtain ⟨r₀, rs, hrec⟩ := maximalRuns_head_of_P P b tl hPb
      have hmr : maximalRuns P (a :: b :: tl) = (a :: b :: r₀) :: rs := by
        simp [maximalRuns, hPa, hPb, hrec]
      have hne : (P a != P b) = false := by simp [hPa, hPb]
      rw [hmr, hne]
      rw [hrec] at ih
      simpa using ih
    · have hmr : maximalRuns P (a :: b :: tl) = [a] :: maximalRuns P (b :: tl) := by
        simp [maximalRuns, hPa, hPb]
      have hne : (P a != P b) = true := by simp [hPa, hPb]
      rw [hmr, hne]
      simp only [↓reduceIte, List.length_cons]
      omega
    · have hmr : maximalRuns P (a :: b :: tl) = maximalRuns P (b :: tl) := by
        simp [maximalRuns, hPa]
      have hne : (P a != P b) = true := by simp [hPa, hPb]
      rw [hmr, hne]
      simp only [↓reduceIte, List.length_cons]
      omega
    · have hmr : maximalRuns P (a :: b :: tl) = maximalRuns P (b :: tl) := by
        simp [maximalRuns, hPa]
      have hne : (P a != P b) = false := by simp [hPa, hPb]
      rw [hmr, hne]
      simpa using ih

private theorem maximalRuns_endpoints_idx {α : Type*} (P : α → Bool) :
    ∀ (L : List α) (hL : L ≠ []) (i : ℕ) (hi : i < (maximalRuns P L).length),
      let r := (maximalRuns P L)[i]'hi
      have hr : r ≠ [] := maximalRuns_ne_nil P L r (List.getElem_mem hi)
      (if i = 0 ∧ P (L.head hL) = true then r.head hr = L.head hL
        else ∃ sPrev, (sPrev, r.head hr) ∈ L.consecutivePairs ∧ P sPrev = false) ∧
      (if i + 1 = (maximalRuns P L).length ∧ P (L.getLast hL) = true then
          r.getLast hr = L.getLast hL
        else ∃ sNext, (r.getLast hr, sNext) ∈ L.consecutivePairs ∧ P sNext = false)
  | [], hL, _, _ => absurd rfl hL
  | [a], _, i, hi => by
    by_cases hPa : P a = true
    · have hmr : maximalRuns P [a] = [[a]] := by simp [maximalRuns, hPa]
      have hi0 : i = 0 := by rw [hmr] at hi; simp at hi; omega
      subst hi0
      simp [hmr, hPa]
    · have hmr : maximalRuns P [a] = [] := by simp [maximalRuns, hPa]
      rw [hmr] at hi; simp at hi
  | a :: b :: tl, _, i, hi => by
    have htl_ne : b :: tl ≠ [] := List.cons_ne_nil _ _
    have hcp : (a :: b :: tl).consecutivePairs = (a, b) :: (b :: tl).consecutivePairs :=
      List.consecutivePairs_cons_cons a b tl
    have hgl_eq : (a :: b :: tl).getLast (List.cons_ne_nil _ _) = (b :: tl).getLast htl_ne :=
      List.getLast_cons htl_ne
    by_cases hPa : P a = true
    · by_cases hPb : P b = true
      · obtain ⟨r₀, rs, hrec⟩ := maximalRuns_head_of_P P b tl hPb
        have hmr : maximalRuns P (a :: b :: tl) = (a :: b :: r₀) :: rs := by
          simp [maximalRuns, hPa, hPb, hrec]
        have hi' : i < (maximalRuns P (b :: tl)).length := by
          rw [hmr] at hi; rw [hrec]; simpa using hi
        obtain ⟨h1, h2⟩ := maximalRuns_endpoints_idx P (b :: tl) htl_ne i hi'
        cases i with
        | zero =>
          simp only [hmr, hPa, List.head_cons, and_self, ↓reduceIte, List.getElem_cons_zero]
          refine ⟨trivial, ?_⟩
          have hr₀_ne : b :: r₀ ≠ [] := List.cons_ne_nil _ _
          have hlast_eq : (a :: b :: r₀).getLast (List.cons_ne_nil _ _) =
              (b :: r₀).getLast hr₀_ne := List.getLast_cons hr₀_ne
          rw [hlast_eq, hgl_eq]
          simp only [hrec, List.length_cons, List.getElem_cons_zero] at h2 ⊢
          by_cases hcond : 0 + 1 = rs.length + 1 ∧ P ((b :: tl).getLast htl_ne) = true
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at h2 ⊢; exact h2
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at h2 ⊢
            obtain ⟨sN, hsN, hPN⟩ := h2
            exact ⟨sN, hcp ▸ List.mem_cons_of_mem _ hsN, hPN⟩
        | succ i' =>
          simp only [hmr, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte,
            List.getElem_cons_succ, List.length_cons, hgl_eq]
          simp only [hrec, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte,
            List.getElem_cons_succ, List.length_cons] at h1 h2
          refine ⟨?_, ?_⟩
          · obtain ⟨sP, hsP, hPP⟩ := h1
            exact ⟨sP, hcp ▸ List.mem_cons_of_mem _ hsP, hPP⟩
          · by_cases hcond : i' + 1 + 1 = rs.length + 1 ∧ P ((b :: tl).getLast htl_ne) = true
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at h2 ⊢; exact h2
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at h2 ⊢
              obtain ⟨sN, hsN, hPN⟩ := h2
              exact ⟨sN, hcp ▸ List.mem_cons_of_mem _ hsN, hPN⟩
      · have hmr : maximalRuns P (a :: b :: tl) = [a] :: maximalRuns P (b :: tl) := by
          simp [maximalRuns, hPa, hPb]
        cases i with
        | zero =>
          simp only [hmr, hPa, List.head_cons, and_self, ↓reduceIte, List.getElem_cons_zero,
            List.getLast_singleton, hgl_eq, List.length_cons]
          refine ⟨trivial, ?_⟩
          have hnot : ¬ (0 + 1 = (maximalRuns P (b :: tl)).length + 1 ∧
              P ((b :: tl).getLast htl_ne) = true) := by
            rintro ⟨hlen, hlast⟩
            have hmem_gl : (b :: tl).getLast htl_ne ∈ (b :: tl).filter P :=
              List.mem_filter.mpr ⟨List.getLast_mem htl_ne, hlast⟩
            rw [← maximalRuns_flatten_eq_filter] at hmem_gl
            obtain ⟨u, hu, _⟩ := List.mem_flatten.mp hmem_gl
            have : (maximalRuns P (b :: tl)).length = 0 := by omega
            have := List.length_pos_of_mem hu; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
          exact ⟨b, hcp ▸ List.mem_cons_self, by simp [hPb]⟩
        | succ i' =>
          have hi' : i' < (maximalRuns P (b :: tl)).length := by rw [hmr] at hi; simpa using hi
          obtain ⟨h1, h2⟩ := maximalRuns_endpoints_idx P (b :: tl) htl_ne i' hi'
          have hPb_f : ¬ (i' = 0 ∧ P ((b :: tl).head htl_ne) = true) := by simp [hPb]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hPb_f] at h1
          simp only [hmr, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte,
            List.getElem_cons_succ, List.length_cons, hgl_eq]
          refine ⟨?_, ?_⟩
          · obtain ⟨sP, hsP, hPP⟩ := h1
            exact ⟨sP, hcp ▸ List.mem_cons_of_mem _ hsP, hPP⟩
          · by_cases hcond : i' + 1 = (maximalRuns P (b :: tl)).length ∧
                P ((b :: tl).getLast htl_ne) = true
            · have hcond' : i' + 1 + 1 = (maximalRuns P (b :: tl)).length + 1 ∧
                  P ((b :: tl).getLast htl_ne) = true := ⟨by omega, hcond.2⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at h2
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond' h]; exact h2
            · have hcond' : ¬ (i' + 1 + 1 = (maximalRuns P (b :: tl)).length + 1 ∧
                  P ((b :: tl).getLast htl_ne) = true) := fun ⟨hA, hB⟩ ↦ hcond ⟨by omega, hB⟩
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at h2
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond']
              obtain ⟨sN, hsN, hPN⟩ := h2
              exact ⟨sN, hcp ▸ List.mem_cons_of_mem _ hsN, hPN⟩
    · have hmr : maximalRuns P (a :: b :: tl) = maximalRuns P (b :: tl) := by
        simp [maximalRuns, hPa]
      have hi' : i < (maximalRuns P (b :: tl)).length := by rwa [hmr] at hi
      obtain ⟨h1, h2⟩ := maximalRuns_endpoints_idx P (b :: tl) htl_ne i hi'
      have hPa_f : ¬ (i = 0 ∧ P ((a :: b :: tl).head (List.cons_ne_nil _ _)) = true) := by
        simp [hPa]
      simp only [hmr, hPa_f, ↓reduceIte, hgl_eq]
      refine ⟨?_, ?_⟩
      · by_cases h0 : i = 0 ∧ P ((b :: tl).head htl_ne) = true
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at h1
          simp only [List.head_cons] at h1
          exact ⟨a, by rw [h1, hcp]; exact List.mem_cons_self, by simp [hPa]⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0] at h1
          obtain ⟨sP, hsP, hPP⟩ := h1
          exact ⟨sP, hcp ▸ List.mem_cons_of_mem _ hsP, hPP⟩
      · by_cases hcond : i + 1 = (maximalRuns P (b :: tl)).length ∧
            P ((b :: tl).getLast htl_ne) = true
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at h2 ⊢; exact h2
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at h2 ⊢
          obtain ⟨sN, hsN, hPN⟩ := h2
          exact ⟨sN, hcp ▸ List.mem_cons_of_mem _ hsN, hPN⟩

theorem maximalRuns_endpoints {α : Type*} (P : α → Bool) {L : List α} (hL : L ≠ [])
    {r : List α} (hr_mem : r ∈ maximalRuns P L) (hr : r ≠ []) :
    (r.head hr = L.head hL ∨
      ∃ sPrev, (sPrev, r.head hr) ∈ L.consecutivePairs ∧ P sPrev = false) ∧
    (r.getLast hr = L.getLast hL ∨
      ∃ sNext, (r.getLast hr, sNext) ∈ L.consecutivePairs ∧ P sNext = false) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr_mem
  obtain ⟨h1, h2⟩ := maximalRuns_endpoints_idx P L hL i hi
  constructor
  · split_ifs at h1
    · exact Or.inl h1
    · exact Or.inr h1
  · split_ifs at h2
    · exact Or.inl h2
    · exact Or.inr h2

theorem maximalRuns_consecutivePairs_sub {α : Type*} (P : α → Bool) :
    ∀ L : List α, ∀ r ∈ maximalRuns P L, ∀ e ∈ r.consecutivePairs, e ∈ L.consecutivePairs
  | [], _, hr, _, _ => by cases hr
  | [a], r, hr, e, he => by
    by_cases hPa : P a = true
    · have hmr : maximalRuns P [a] = [[a]] := by simp [maximalRuns, hPa]
      rw [hmr, List.mem_singleton] at hr; subst hr
      simp [List.consecutivePairs] at he
    · have hmr : maximalRuns P [a] = [] := by simp [maximalRuns, hPa]
      rw [hmr] at hr; cases hr
  | a :: b :: tl, r, hr, e, he => by
    have hcp : (a :: b :: tl).consecutivePairs = (a, b) :: (b :: tl).consecutivePairs :=
      List.consecutivePairs_cons_cons a b tl
    rw [hcp]
    unfold maximalRuns at hr
    by_cases hPa : P a = true
    · simp only [hPa, ↓reduceIte] at hr
      by_cases hPb : P b = true
      · simp only [hPb, ↓reduceIte] at hr
        obtain ⟨r₀, rs, hrec⟩ := maximalRuns_head_of_P P b tl hPb
        rw [hrec] at hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · rw [List.consecutivePairs_cons_cons] at he
          rcases List.mem_cons.mp he with rfl | htl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _
              (maximalRuns_consecutivePairs_sub P (b :: tl) (b :: r₀)
                (hrec ▸ List.mem_cons_self) e htl)
        · exact List.mem_cons_of_mem _
            (maximalRuns_consecutivePairs_sub P (b :: tl) r
              (hrec ▸ List.mem_cons_of_mem _ hmem) e he)
      · simp only [hPb, Bool.false_eq_true, ↓reduceIte] at hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · simp [List.consecutivePairs] at he
        · exact List.mem_cons_of_mem _
            (maximalRuns_consecutivePairs_sub P (b :: tl) r hmem e he)
    · simp only [hPa, Bool.false_eq_true, ↓reduceIte] at hr
      exact List.mem_cons_of_mem _ (maximalRuns_consecutivePairs_sub P (b :: tl) r hr e he)

/-- Splitting a list into maximal contiguous monochromatic chunks under a `Fin 4` coloring. -/
def splitByPartition {α : Type*} (f : α → Fin 4) : List α → List (Fin 4 × List α)
  | [] => []
  | a :: tl =>
    match splitByPartition f tl with
    | [] => [(f a, [a])]
    | (c, r) :: rs =>
      if f a = c then (c, a :: r) :: rs else (f a, [a]) :: (c, r) :: rs

theorem splitByPartition_head_color {α : Type*} (f : α → Fin 4) (a : α) (tl : List α) :
    ∃ r rs, splitByPartition f (a :: tl) = (f a, a :: r) :: rs := by
  unfold splitByPartition
  cases hrec : splitByPartition f tl with
  | nil => exact ⟨[], [], rfl⟩
  | cons p rs =>
    rcases p with ⟨c, r⟩
    by_cases hEq : f a = c
    · subst hEq; exact ⟨r, rs, by simp⟩
    · exact ⟨[], (c, r) :: rs, by simp [hEq]⟩

theorem splitByPartition_ne_nil {α : Type*} (f : α → Fin 4) :
    ∀ L : List α, ∀ p ∈ splitByPartition f L, p.2 ≠ []
  | [], _, hp => by cases hp
  | a :: tl, p, hp => by
    unfold splitByPartition at hp
    cases hrec : splitByPartition f tl with
    | nil =>
      rw [hrec] at hp; simp only [List.mem_singleton] at hp; subst hp; exact List.cons_ne_nil _ _
    | cons q rs =>
      rcases q with ⟨c, r⟩
      rw [hrec] at hp
      by_cases hEq : f a = c
      · simp only [hEq, ↓reduceIte] at hp
        rcases List.mem_cons.mp hp with rfl | hm
        · exact List.cons_ne_nil _ _
        · exact splitByPartition_ne_nil f tl p (hrec ▸ List.mem_cons_of_mem _ hm)
      · simp only [hEq, ↓reduceIte] at hp
        rcases List.mem_cons.mp hp with rfl | hm
        · exact List.cons_ne_nil _ _
        · exact splitByPartition_ne_nil f tl p (hrec ▸ hm)

theorem splitByPartition_flatten {α : Type*} (f : α → Fin 4) :
    ∀ L : List α, ((splitByPartition f L).map Prod.snd).flatten = L
  | [] => rfl
  | a :: tl => by
    have ih := splitByPartition_flatten f tl
    unfold splitByPartition
    cases hrec : splitByPartition f tl with
    | nil => rw [hrec] at ih; simp at ih; simp [ih]
    | cons q rs =>
      rcases q with ⟨c, r⟩
      rw [hrec] at ih
      by_cases hEq : f a = c <;> simp [hEq, ← ih]

theorem maximalRuns_sub {α : Type*} (P Q : α → Bool) (hQP : ∀ s, Q s = true → P s = true) :
    ∀ L : List α, maximalRuns Q L = (maximalRuns P L).flatMap (maximalRuns Q)
  | [] => rfl
  | a :: tl => by
    by_cases hPa : P a = true
    · cases tl with
      | nil =>
        have hmrP : maximalRuns P [a] = [[a]] := by simp [maximalRuns, hPa]
        rw [hmrP]; simp
      | cons b tl' =>
        by_cases hPb : P b = true
        · obtain ⟨r₀, rs, hrecP⟩ := maximalRuns_head_of_P P b tl' hPb
          have hmrP : maximalRuns P (a :: b :: tl') = (a :: b :: r₀) :: rs := by
            simp [maximalRuns, hPa, hPb, hrecP]
          have ih := maximalRuns_sub P Q hQP (b :: tl')
          rw [hrecP, List.flatMap_cons] at ih
          rw [hmrP, List.flatMap_cons]
          by_cases hQa : Q a = true
          · by_cases hQb : Q b = true
            · obtain ⟨u, us, hrecQ⟩ := maximalRuns_head_of_P Q b r₀ hQb
              have hQa_r : maximalRuns Q (a :: b :: r₀) = (a :: b :: u) :: us := by
                simp [maximalRuns, hQa, hQb, hrecQ]
              have hQ_btl : maximalRuns Q (b :: tl') =
                  (b :: u) :: (us ++ rs.flatMap (maximalRuns Q)) := by
                rw [ih, hrecQ, List.cons_append]
              rw [hQa_r, List.cons_append]
              simp [maximalRuns, hQa, hQb, hQ_btl]
            · have hQa_r : maximalRuns Q (a :: b :: r₀) = [a] :: maximalRuns Q (b :: r₀) := by
                simp [maximalRuns, hQa, hQb]
              rw [hQa_r, List.cons_append, ← ih]
              simp [maximalRuns, hQa, hQb]
          · have hQa_r : maximalRuns Q (a :: b :: r₀) = maximalRuns Q (b :: r₀) := by
              simp [maximalRuns, hQa]
            rw [hQa_r, ← ih]
            simp [maximalRuns, hQa]
        · have hQb : Q b = false := by
            cases h : Q b
            · rfl
            · exact absurd (hQP b h) hPb
          have hmrP : maximalRuns P (a :: b :: tl') = [a] :: maximalRuns P (b :: tl') := by
            simp [maximalRuns, hPa, hPb]
          have ih := maximalRuns_sub P Q hQP (b :: tl')
          rw [hmrP, List.flatMap_cons, ← ih]
          by_cases hQa : Q a = true
          · simp [maximalRuns, hQa, hQb]
          · simp [maximalRuns, hQa]
    · have hPaf : P a = false := by cases h : P a <;> simp_all
      have hQa : Q a = false := by
        cases h : Q a
        · rfl
        · exact absurd (hQP a h) hPa
      have hmrP : maximalRuns P (a :: tl) = maximalRuns P tl := by
        conv_lhs => unfold maximalRuns
        simp [hPaf]
      have hmrQ : maximalRuns Q (a :: tl) = maximalRuns Q tl := by
        conv_lhs => unfold maximalRuns
        simp [hQa]
      rw [hmrP, hmrQ]
      exact maximalRuns_sub P Q hQP tl

theorem maximalRuns_eq_splitByPartition_filter {α : Type*} (f : α → Fin 4) (c : Fin 4) :
    ∀ L : List α,
      maximalRuns (fun s ↦ decide (f s = c)) L =
        ((splitByPartition f L).filter fun p ↦ decide (p.1 = c)).map Prod.snd
  | [] => rfl
  | [a] => by
    by_cases h : f a = c <;> simp [maximalRuns, splitByPartition, h]
  | a :: b :: tl => by
    have ih := maximalRuns_eq_splitByPartition_filter f c (b :: tl)
    obtain ⟨r₀, rs, hrec⟩ := splitByPartition_head_color f b tl
    rw [hrec] at ih
    by_cases hab : f a = f b
    · have hsp : splitByPartition f (a :: b :: tl) = (f b, a :: b :: r₀) :: rs := by
        unfold splitByPartition; rw [hrec]; simp [hab]
      rw [hsp]
      by_cases hbc : f b = c
      · have hac : f a = c := hab.trans hbc
        simp only [List.filter_cons, decide_eq_true hbc, ↓reduceIte, List.map_cons] at ih ⊢
        simp [maximalRuns, hac, hbc, ih]
      · have hac : f a ≠ c := by rw [hab]; exact hbc
        simp only [List.filter_cons, decide_eq_false hbc, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        simp [maximalRuns, hac, ih]
    · have hsp : splitByPartition f (a :: b :: tl) = (f a, [a]) :: (f b, b :: r₀) :: rs := by
        unfold splitByPartition; rw [hrec]; simp [hab]
      rw [hsp]
      by_cases hac : f a = c
      · have hbc : f b ≠ c := by intro h; exact hab (hac.trans h.symm)
        simp only [List.filter_cons, decide_eq_true hac, decide_eq_false hbc,
          Bool.false_eq_true, ↓reduceIte, List.map_cons] at ih ⊢
        simp [maximalRuns, hac, hbc, ih]
      · rw [List.filter_cons, decide_eq_false hac]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← ih]
        simp [maximalRuns, hac]

theorem maximalRuns_congr {α : Type*} {P Q : α → Bool} :
    ∀ L : List α, (∀ x ∈ L, P x = Q x) → maximalRuns P L = maximalRuns Q L
  | [], _ => rfl
  | [a], h => by
    have ha := h a List.mem_cons_self
    simp [maximalRuns, ha]
  | a :: b :: tl, h => by
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := maximalRuns_congr (b :: tl) fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    conv_lhs => unfold maximalRuns
    conv_rhs => unfold maximalRuns
    simp [ha, hb, ih]

private theorem perm_filter_fin4 {β : Type*} :
    ∀ M : List (Fin 4 × β),
      ((M.filter fun p ↦ decide (p.1 = 0)) ++ (M.filter fun p ↦ decide (p.1 = 1)) ++
        (M.filter fun p ↦ decide (p.1 = 2)) ++ (M.filter fun p ↦ decide (p.1 = 3))).Perm M
  | [] => List.Perm.refl _
  | p :: tl => by
    have ih := perm_filter_fin4 tl
    rcases p with ⟨c, x⟩
    fin_cases c
    · simp only [List.filter_cons]
      exact List.Perm.cons _ ih
    · simp only [List.filter_cons]
      refine (List.Perm.append_right _ (List.Perm.append_right _ List.perm_middle)).trans ?_
      rw [List.cons_append, List.cons_append]
      exact List.Perm.cons _ ih
    · simp only [List.filter_cons]
      refine (List.Perm.append_right _ List.perm_middle).trans ?_
      rw [List.cons_append]
      exact List.Perm.cons _ ih
    · simp only [List.filter_cons]
      exact List.perm_middle.trans (List.Perm.cons _ ih)

theorem perm_flatMap_fin4 {α β : Type*} (g : α → List (Fin 4 × β)) :
    ∀ L : List α,
      ((L.flatMap fun r ↦ ((g r).filter fun p ↦ decide (p.1 = 0)).map Prod.snd) ++
       (L.flatMap fun r ↦ ((g r).filter fun p ↦ decide (p.1 = 1)).map Prod.snd) ++
       (L.flatMap fun r ↦ ((g r).filter fun p ↦ decide (p.1 = 2)).map Prod.snd) ++
       (L.flatMap fun r ↦ ((g r).filter fun p ↦ decide (p.1 = 3)).map Prod.snd)).Perm
        (L.flatMap fun r ↦ (g r).map Prod.snd)
  | [] => List.Perm.refl _
  | a :: tl => by
    have ih := perm_flatMap_fin4 g tl
    have hp := (perm_filter_fin4 (g a)).map Prod.snd
    simp only [List.map_append] at hp
    simp only [List.flatMap_cons]
    set A0 := ((g a).filter fun p ↦ decide (p.1 = 0)).map Prod.snd
    set A1 := ((g a).filter fun p ↦ decide (p.1 = 1)).map Prod.snd
    set A2 := ((g a).filter fun p ↦ decide (p.1 = 2)).map Prod.snd
    set A3 := ((g a).filter fun p ↦ decide (p.1 = 3)).map Prod.snd
    set B0 := tl.flatMap fun r ↦ ((g r).filter fun p ↦ decide (p.1 = 0)).map Prod.snd
    set B1 := tl.flatMap fun r ↦ ((g r).filter fun p ↦ decide (p.1 = 1)).map Prod.snd
    set B2 := tl.flatMap fun r ↦ ((g r).filter fun p ↦ decide (p.1 = 2)).map Prod.snd
    set B3 := tl.flatMap fun r ↦ ((g r).filter fun p ↦ decide (p.1 = 3)).map Prod.snd
    have hswap : ∀ X Y Z W : List β, ((X ++ Y) ++ (Z ++ W)).Perm ((X ++ Z) ++ (Y ++ W)) := by
      intro X Y Z W
      rw [List.append_assoc, List.append_assoc]
      refine List.Perm.append_left X ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right W List.perm_append_comm
    have hrearr : ((A0 ++ B0) ++ (A1 ++ B1) ++ (A2 ++ B2) ++ (A3 ++ B3)).Perm
        ((A0 ++ A1 ++ A2 ++ A3) ++ (B0 ++ B1 ++ B2 ++ B3)) := by
      have h1 := hswap A0 B0 A1 B1
      have h2 := hswap (A0 ++ A1) (B0 ++ B1) A2 B2
      have h3 := hswap (A0 ++ A1 ++ A2) (B0 ++ B1 ++ B2) A3 B3
      exact ((h1.append_right _).trans h2 |>.append_right _).trans h3
    exact hrearr.trans (hp.append ih)

/-- Endpoint pair `(first.p, last.q)` of a nonempty atomic walk segment, or `none` if empty. -/
@[expose] def runPair {D : ℕ} (r : List (AtomicStep D)) :
    Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  match r.head?, r.getLast? with
  | some s₁, some s₂ => some (s₁.p, s₂.q)
  | _, _ => none

/-- Endpoint pairs of a list of atomic walk segments. -/
@[expose] def runListPairs {D : ℕ} (rs : List (List (AtomicStep D))) :
    List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  rs.filterMap runPair

theorem runListPairs_eq_filterMap {D : ℕ} (rs : List (List (AtomicStep D))) :
    runListPairs rs = rs.filterMap runPair := rfl

@[simp] theorem runListPairs_nil {D : ℕ} :
    runListPairs ([] : List (List (AtomicStep D))) = [] := rfl

theorem runListPairs_cons {D : ℕ} (r : List (AtomicStep D)) (rs : List (List (AtomicStep D))) :
    runListPairs (r :: rs) =
      match runPair r with
      | none => runListPairs rs
      | some e => e :: runListPairs rs := by
  unfold runListPairs; cases h : runPair r <;> simp [h]

theorem runPair_of_ne_nil {D : ℕ} {r : List (AtomicStep D)} (hr : r ≠ []) :
    runPair r = some ((r.head hr).p, (r.getLast hr).q) := by
  unfold runPair
  rw [List.head?_eq_some_head hr, List.getLast?_eq_some_getLast hr]

theorem runListPairs_append {D : ℕ} (rs₁ rs₂ : List (List (AtomicStep D))) :
    runListPairs (rs₁ ++ rs₂) = runListPairs rs₁ ++ runListPairs rs₂ :=
  List.filterMap_append

theorem runListPairs_perm {D : ℕ} {rs₁ rs₂ : List (List (AtomicStep D))} (h : rs₁.Perm rs₂) :
    (runListPairs rs₁).Perm (runListPairs rs₂) :=
  h.filterMap runPair

theorem runListPairs_length_of_ne_nil {D : ℕ} {rs : List (List (AtomicStep D))}
    (hne : ∀ r ∈ rs, r ≠ []) :
    (runListPairs rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r tl ih =>
    unfold runListPairs
    rw [List.filterMap_cons, runPair_of_ne_nil (hne r List.mem_cons_self)]
    simp only [List.length_cons]
    exact congrArg (· + 1) (ih fun u hu ↦ hne u (List.mem_cons_of_mem _ hu))

theorem gluesTo_of_flatten {D : ℕ} :
    ∀ (L : List (List (AtomicStep D))) (hL : L ≠ []) (hne : ∀ u ∈ L, u ≠ []),
      (∀ e ∈ L.flatten.consecutivePairs, e.1.q = e.2.p) →
      have hfl : L.flatten ≠ [] := by
        cases L with
        | nil => exact absurd rfl hL
        | cons u tl =>
          simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
          intro hu; exact absurd hu (hne u List.mem_cons_self)
      GluesTo (runListPairs L) [((L.flatten.head hfl).p, (L.flatten.getLast hfl).q)]
  | [], hL, _, _ => absurd rfl hL
  | [u], _, hne, _ => by
    have hu : u ≠ [] := hne u List.mem_cons_self
    simp only [runListPairs, List.filterMap_cons, runPair_of_ne_nil hu, List.filterMap_nil,
      List.flatten_singleton]
    exact GluesTo.refl _
  | u :: v :: tl, _, hne, hch => by
    have hu : u ≠ [] := hne u List.mem_cons_self
    have hv : v ≠ [] := hne v (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest_ne : (v :: tl).flatten ≠ [] := by
      simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro h; exact absurd h hv
    have hcp := consecutivePairs_append u (v :: tl).flatten hu hrest_ne
    have hch_rest : ∀ e ∈ (v :: tl).flatten.consecutivePairs, e.1.q = e.2.p := fun e he ↦
      hch e (by
        rw [List.flatten_cons, hcp]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ he))
    have hjoin : (u.getLast hu).q = ((v :: tl).flatten.head hrest_ne).p :=
      hch _ (by rw [List.flatten_cons, hcp]; exact List.mem_append_right _ List.mem_cons_self)
    have ih := gluesTo_of_flatten (v :: tl) (List.cons_ne_nil _ _)
      (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)) hch_rest
    dsimp only at ih ⊢
    have hfl_ne : (u :: v :: tl).flatten ≠ [] := by simp [hu]
    have hhd : ((u :: v :: tl).flatten.head hfl_ne).p = (u.head hu).p := by
      have h1 : (u :: v :: tl).flatten.head hfl_ne = u.head hu := by
        simp only [List.flatten_cons]; exact List.head_append_of_ne_nil hu
      rw [h1]
    have hgl : ((u :: v :: tl).flatten.getLast hfl_ne).q =
        ((v :: tl).flatten.getLast hrest_ne).q := by
      have h1 : (u :: v :: tl).flatten.getLast hfl_ne = (v :: tl).flatten.getLast hrest_ne := by
        simp only [List.flatten_cons]; exact List.getLast_append_of_ne_nil _ hrest_ne
      rw [h1]
    rw [hhd, hgl]
    have hstep1 : runListPairs (u :: v :: tl) =
        ((u.head hu).p, (u.getLast hu).q) :: runListPairs (v :: tl) := by
      unfold runListPairs; rw [List.filterMap_cons, runPair_of_ne_nil hu]
    rw [hstep1]
    rw [← hjoin] at ih
    have h1 := gluesTo_append (GluesTo.refl [((u.head hu).p, (u.getLast hu).q)]) ih
    simp only [List.singleton_append] at h1
    exact GluesTo.trans h1 (GluesTo.concat _ _ _ [])

theorem gluesTo_flatMap {X : Type*} {α : Type*} (g h : α → List (X × X)) :
    ∀ L : List α, (∀ a ∈ L, GluesTo (g a) (h a)) → GluesTo (L.flatMap g) (L.flatMap h)
  | [], _ => GluesTo.refl []
  | a :: tl, hall => by
    simp only [List.flatMap_cons]
    exact gluesTo_append (hall a List.mem_cons_self)
      (gluesTo_flatMap g h tl fun b hb ↦ hall b (List.mem_cons_of_mem _ hb))

end MaximalRuns

/-! ### `AroraCellDecomp` Structure & Geometric Crossing Classification -/

section CellDecompBase

/-- Boolean predicate: atomic step `s` belongs to level-`ℓ` quadtree cell `(cx, cy)`. -/
@[expose] def inCellBool (D ℓ cx cy : ℕ) (s : AtomicStep D) : Bool :=
  decide (s.cx.val / 2 ^ (D - ℓ) = cx ∧ s.cy.val / 2 ^ (D - ℓ) = cy)

theorem inCellBool_eq_decide (D ℓ cx cy : ℕ) (s : AtomicStep D) :
    inCellBool D ℓ cx cy s =
      decide (s.cx.val / 2 ^ (D - ℓ) = cx ∧ s.cy.val / 2 ^ (D - ℓ) = cy) := rfl

/-- A `(m, R_cap)`-portal-respecting quadtree cell decomposition of a single segment walk from
`pStart` to `pEnd` on a depth-`D` quadtree grid. -/
structure AroraCellDecomp (D m R_cap : ℕ) (pStart pEnd : EuclideanSpace ℝ (Fin 2)) where
  /-- Endpoint-tag pairs for cell `(ℓ, cx, cy)` (`0 ≤ ℓ ≤ D`, `cx, cy < 2^ℓ`). -/
  tags : (ℓ cx cy : ℕ) → List (EndpointTag m × EndpointTag m)
  /-- Nonnegative sub-walk length inside cell `(ℓ, cx, cy)`. -/
  len : (ℓ cx cy : ℕ) → ℝ
  /-- Whether leaf cell `(lx, ly)`'s integer center is visited by this segment. -/
  visitsLeaf : Fin (2 ^ D) → Fin (2 ^ D) → Bool
  len_nonneg : ∀ ℓ cx cy, 0 ≤ len ℓ cx cy
  root_tags : tags 0 0 0 = [(.segStart, .segEnd)]
  card_le : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ D → ∀ cx < 2 ^ ℓ, ∀ cy < 2 ^ ℓ, (tags ℓ cx cy).length ≤ R_cap
  internal_len : ∀ ℓ, ℓ < D → ∀ cx < 2 ^ ℓ, ∀ cy < 2 ^ ℓ,
    len ℓ cx cy = len (ℓ + 1) (2 * cx) (2 * cy) + len (ℓ + 1) (2 * cx + 1) (2 * cy) +
      len (ℓ + 1) (2 * cx) (2 * cy + 1) + len (ℓ + 1) (2 * cx + 1) (2 * cy + 1)
  internal_glue : ∀ ℓ, ℓ < D → ∀ cx < 2 ^ ℓ, ∀ cy < 2 ^ ℓ,
    let pts (ℓ' cx' cy' : ℕ) :=
      (tags ℓ' cx' cy').map fun e ↦
        (tagPt D ℓ' cx' cy' m pStart pEnd e.1, tagPt D ℓ' cx' cy' m pStart pEnd e.2)
    GluesTo
      (pts (ℓ + 1) (2 * cx) (2 * cy) ++ pts (ℓ + 1) (2 * cx + 1) (2 * cy) ++
        pts (ℓ + 1) (2 * cx) (2 * cy + 1) ++ pts (ℓ + 1) (2 * cx + 1) (2 * cy + 1))
      (pts ℓ cx cy)
  leaf_lower_bound : ∀ lx ly : Fin (2 ^ D),
    let pts := (tags D lx.val ly.val).map fun e ↦
      (tagPt D D lx.val ly.val m pStart pEnd e.1, tagPt D D lx.val ly.val m pStart pEnd e.2)
    if visitsLeaf lx ly then
      ∃ i : Fin pts.length,
        ∑ j : Fin pts.length,
          (if j = i then
            dist (pts[j.val]'j.isLt).1 (leafCenter lx ly) +
              dist (leafCenter lx ly) (pts[j.val]'j.isLt).2
          else dist (pts[j.val]'j.isLt).1 (pts[j.val]'j.isLt).2) ≤
        len D lx.val ly.val
    else
      ∑ j : Fin pts.length, dist (pts[j.val]'j.isLt).1 (pts[j.val]'j.isLt).2 ≤
        len D lx.val ly.val

/-- Triangle-inequality lower bound on any valid atomic walk segment. -/
theorem dist_endpoints_le_walkAtomicLen {D : ℕ} :
    ∀ (r : List (AtomicStep D)) (hr : r ≠ []),
      (∀ e ∈ r.consecutivePairs, e.1.q = e.2.p) →
      dist (r.head hr).p (r.getLast hr).q ≤ walkAtomicLen r
  | [], hr, _ => absurd rfl hr
  | [s], _, _ => by simp [AtomicStep.len]
  | s₁ :: s₂ :: tl, _, hch => by
    have htl_ne : s₂ :: tl ≠ [] := List.cons_ne_nil _ _
    have h12 : s₁.q = s₂.p :=
      hch (s₁, s₂) (by rw [List.consecutivePairs_cons_cons]; exact List.mem_cons_self)
    have ih := dist_endpoints_le_walkAtomicLen (s₂ :: tl) htl_ne fun e he ↦
      hch e (by rw [List.consecutivePairs_cons_cons]; exact List.mem_cons_of_mem _ he)
    rw [List.head_cons, List.getLast_cons htl_ne, walkAtomicLen_cons, AtomicStep.len_eq]
    rw [List.head_cons] at ih
    have htri := dist_triangle s₁.p s₁.q ((s₂ :: tl).getLast htl_ne).q
    rw [h12] at htri ⊢
    linarith

theorem dist_via_point_le_walkAtomicLen {D : ℕ} (x : EuclideanSpace ℝ (Fin 2)) :
    ∀ (r : List (AtomicStep D)) (hr : r ≠ []),
      (∀ e ∈ r.consecutivePairs, e.1.q = e.2.p) →
      (∃ s ∈ r, s.p = x ∨ s.q = x) →
      dist (r.head hr).p x + dist x (r.getLast hr).q ≤ walkAtomicLen r
  | [], hr, _, _ => absurd rfl hr
  | [s], _, _, ⟨s', hs', hpx⟩ => by
    simp only [List.mem_singleton] at hs'; subst hs'
    simp only [List.head_cons, List.getLast_singleton, walkAtomicLen_cons, walkAtomicLen_nil,
      add_zero, AtomicStep.len]
    rcases hpx with hp | hq
    · rw [hp, dist_self, zero_add]
    · rw [hq, dist_self, add_zero]
  | s₁ :: s₂ :: tl, _, hch, ⟨s', hs', hpx⟩ => by
    have htl_ne : s₂ :: tl ≠ [] := List.cons_ne_nil _ _
    have h12 : s₁.q = s₂.p :=
      hch (s₁, s₂) (by rw [List.consecutivePairs_cons_cons]; exact List.mem_cons_self)
    have hch_tl : ∀ e ∈ (s₂ :: tl).consecutivePairs, e.1.q = e.2.p := fun e he ↦
      hch e (by rw [List.consecutivePairs_cons_cons]; exact List.mem_cons_of_mem _ he)
    rw [List.head_cons, List.getLast_cons htl_ne, walkAtomicLen_cons, AtomicStep.len_eq]
    rcases List.mem_cons.mp hs' with hs1 | hmem_tl
    · rw [hs1] at hpx
      rcases hpx with hp | hq
      · have htl := dist_endpoints_le_walkAtomicLen (s₂ :: tl) htl_ne hch_tl
        have htri := dist_triangle s₁.p s₁.q ((s₂ :: tl).getLast htl_ne).q
        rw [hp, h12] at htri ⊢
        rw [dist_self, zero_add]
        rw [List.head_cons] at htl
        linarith
      · have htl := dist_endpoints_le_walkAtomicLen (s₂ :: tl) htl_ne hch_tl
        rw [List.head_cons, ← h12, hq] at htl
        rw [hq]
        linarith
    · have ih := dist_via_point_le_walkAtomicLen x (s₂ :: tl) htl_ne hch_tl ⟨s', hmem_tl, hpx⟩
      rw [List.head_cons] at ih
      have htri := dist_triangle s₁.p s₁.q x
      rw [h12] at htri ⊢
      linarith

private theorem adj_div_cross_case {a b w cx : ℕ} (hw : 0 < w)
    (hadj : a + 1 = b ∨ b + 1 = a) (hdiff : (a / w = cx) ≠ (b / w = cx)) :
    (0 < cx ∧ max a b = cx * w) ∨ (max a b = (cx + 1) * w) := by
  have hcase : ∀ x y : ℕ, x + 1 = y → (x / w = cx) ≠ (y / w = cx) →
      (0 < cx ∧ y = cx * w) ∨ (y = (cx + 1) * w) := by
    intro x y hxy hne
    by_cases hx : x / w = cx
    · have hy : y / w ≠ cx := fun h ↦ hne (propext ⟨fun _ ↦ h, fun _ ↦ hx⟩)
      have hx_hi : x + 1 ≤ (cx + 1) * w := by
        have := Nat.lt_mul_div_succ x hw; rw [mul_comm, hx] at this; omega
      have hy_ge : (cx + 1) * w ≤ y := by
        have hy_div_ge : cx ≤ y / w := by rw [← hx]; exact Nat.div_le_div_right (by omega)
        have hy_div_gt : cx + 1 ≤ y / w := by omega
        exact (Nat.mul_le_mul_right w hy_div_gt).trans (Nat.div_mul_le_self y w)
      exact Or.inr (by omega)
    · have hy : y / w = cx := by
        by_contra hny; exact hne (propext ⟨fun h ↦ absurd h hx, fun h ↦ absurd h hny⟩)
      have hy_lo : cx * w ≤ y := by rw [← hy]; exact Nat.div_mul_le_self y w
      have hx_lt : x < cx * w := by
        have hx_div_le : x / w ≤ cx := by rw [← hy]; exact Nat.div_le_div_right (by omega)
        have hx_div_lt : x / w + 1 ≤ cx := by omega
        have h1 : x < (x / w + 1) * w := by
          have := Nat.lt_mul_div_succ x hw; rw [mul_comm] at this; exact this
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right w hx_div_lt)
      have hcx_pos : 0 < cx := by
        by_contra h0; have hc0 : cx = 0 := by omega
        rw [hc0, zero_mul] at hx_lt; omega
      exact Or.inl ⟨hcx_pos, by omega⟩
  rcases hadj with h1 | h2
  · rw [Nat.max_eq_right (by omega)]; exact hcase a b h1 hdiff
  · rw [Nat.max_eq_left (by omega)]
    exact hcase b a h2 fun h ↦ hdiff h.symm

/-- Crossing-side classification for any adjacent pair `(s₁, s₂)` entering or leaving cell
`(ℓ, cx, cy)`. -/
theorem crossing_side_classify {D ℓ cx cy : ℕ} (hℓD : ℓ ≤ D)
    (_hcx : cx < 2 ^ ℓ) (_hcy : cy < 2 ^ ℓ) {s₁ s₂ : AtomicStep D}
    (hadj : AdjSteps s₁ s₂)
    (hflip : inCellBool D ℓ cx cy s₁ != inCellBool D ℓ cx cy s₂) :
    let w := 2 ^ (D - ℓ)
    (isVertCross (cx * w) s₁ s₂ ∧ 0 < cx ∧ cy * w ≤ s₁.cy.val ∧ s₁.cy.val < (cy + 1) * w) ∨
    (isVertCross ((cx + 1) * w) s₁ s₂ ∧ cx + 1 < 2 ^ ℓ ∧ cy * w ≤ s₁.cy.val ∧
      s₁.cy.val < (cy + 1) * w) ∨
    (isHorizCross (cy * w) s₁ s₂ ∧ 0 < cy ∧ cx * w ≤ s₁.cx.val ∧ s₁.cx.val < (cx + 1) * w) ∨
    (isHorizCross ((cy + 1) * w) s₁ s₂ ∧ cy + 1 < 2 ^ ℓ ∧ cx * w ≤ s₁.cx.val ∧
      s₁.cx.val < (cx + 1) * w) := by
  set w := 2 ^ (D - ℓ)
  have hw_pos : 0 < w := Nat.two_pow_pos _
  have hpow : 2 ^ ℓ * w = 2 ^ D := by rw [← pow_add, Nat.add_sub_cancel' hℓD]
  have hdiff_bool : inCellBool D ℓ cx cy s₁ ≠ inCellBool D ℓ cx cy s₂ := by
    intro h; simp [h] at hflip
  rcases hadj.2 with ⟨hx, hy⟩ | ⟨hy, hx_adj⟩ | ⟨hx, hy_adj⟩
  · exfalso; apply hdiff_bool; simp [inCellBool, hx, hy]
  · have hcy_eq : s₁.cy.val / w = cy := by
      by_contra hne
      apply hdiff_bool
      have h1 : inCellBool D ℓ cx cy s₁ = false := by
        unfold inCellBool; exact decide_eq_false fun h ↦ hne h.2
      have h2 : inCellBool D ℓ cx cy s₂ = false := by
        unfold inCellBool; rw [← hy]; exact decide_eq_false fun h ↦ hne h.2
      rw [h1, h2]
    have hcy_lo : cy * w ≤ s₁.cy.val := by rw [← hcy_eq]; exact Nat.div_mul_le_self _ _
    have hcy_hi : s₁.cy.val < (cy + 1) * w := by
      have := Nat.lt_mul_div_succ s₁.cy.val hw_pos; rw [mul_comm, hcy_eq] at this; exact this
    have hx_diff : (s₁.cx.val / w = cx) ≠ (s₂.cx.val / w = cx) := by
      intro heq; apply hdiff_bool
      unfold inCellBool
      dsimp only [w] at hcy_eq heq
      rw [← hy]
      exact Bool.eq_iff_iff.mpr (by simp [hcy_eq, heq])
    have hmax_lt : max s₁.cx.val s₂.cx.val < 2 ^ D := max_lt s₁.cx.isLt s₂.cx.isLt
    rcases adj_div_cross_case hw_pos hx_adj hx_diff with ⟨hcx0, hmax⟩ | hmax
    · left
      refine ⟨⟨hy, ?_⟩, hcx0, hcy_lo, hcy_hi⟩
      rcases hx_adj with h1 | h2
      · rw [Nat.max_eq_right (by omega)] at hmax; exact Or.inl ⟨by omega, hmax⟩
      · rw [Nat.max_eq_left (by omega)] at hmax; exact Or.inr ⟨hmax, by omega⟩
    · right; left
      have hcx1 : cx + 1 < 2 ^ ℓ := by
        have : (cx + 1) * w < 2 ^ ℓ * w := by rw [hpow, ← hmax]; exact hmax_lt
        exact (Nat.mul_lt_mul_right hw_pos).mp this
      refine ⟨⟨hy, ?_⟩, hcx1, hcy_lo, hcy_hi⟩
      rcases hx_adj with h1 | h2
      · rw [Nat.max_eq_right (by omega)] at hmax; exact Or.inl ⟨by omega, hmax⟩
      · rw [Nat.max_eq_left (by omega)] at hmax; exact Or.inr ⟨hmax, by omega⟩
  · have hcx_eq : s₁.cx.val / w = cx := by
      by_contra hne
      apply hdiff_bool
      have h1 : inCellBool D ℓ cx cy s₁ = false := by
        unfold inCellBool; exact decide_eq_false fun h ↦ hne h.1
      have h2 : inCellBool D ℓ cx cy s₂ = false := by
        unfold inCellBool; rw [← hx]; exact decide_eq_false fun h ↦ hne h.1
      rw [h1, h2]
    have hcx_lo : cx * w ≤ s₁.cx.val := by rw [← hcx_eq]; exact Nat.div_mul_le_self _ _
    have hcx_hi : s₁.cx.val < (cx + 1) * w := by
      have := Nat.lt_mul_div_succ s₁.cx.val hw_pos; rw [mul_comm, hcx_eq] at this; exact this
    have hy_diff : (s₁.cy.val / w = cy) ≠ (s₂.cy.val / w = cy) := by
      intro heq; apply hdiff_bool
      unfold inCellBool
      dsimp only [w] at hcx_eq heq
      rw [← hx]
      exact Bool.eq_iff_iff.mpr (by simp [hcx_eq, heq])
    have hmax_lt : max s₁.cy.val s₂.cy.val < 2 ^ D := max_lt s₁.cy.isLt s₂.cy.isLt
    rcases adj_div_cross_case hw_pos hy_adj hy_diff with ⟨hcy0, hmax⟩ | hmax
    · right; right; left
      refine ⟨⟨hx, ?_⟩, hcy0, hcx_lo, hcx_hi⟩
      rcases hy_adj with h1 | h2
      · rw [Nat.max_eq_right (by omega)] at hmax; exact Or.inl ⟨by omega, hmax⟩
      · rw [Nat.max_eq_left (by omega)] at hmax; exact Or.inr ⟨hmax, by omega⟩
    · right; right; right
      have hcy1 : cy + 1 < 2 ^ ℓ := by
        have : (cy + 1) * w < 2 ^ ℓ * w := by rw [hpow, ← hmax]; exact hmax_lt
        exact (Nat.mul_lt_mul_right hw_pos).mp this
      refine ⟨⟨hx, ?_⟩, hcy1, hcx_lo, hcx_hi⟩
      rcases hy_adj with h1 | h2
      · rw [Nat.max_eq_right (by omega)] at hmax; exact Or.inl ⟨by omega, hmax⟩
      · rw [Nat.max_eq_left (by omega)] at hmax; exact Or.inr ⟨hmax, by omega⟩

theorem consecutivePairs_adj {D : ℕ} :
    ∀ (W : List (AtomicStep D)), ValidAtomicWalk W →
      ∀ e ∈ W.consecutivePairs, AdjSteps e.1 e.2
  | [], hW, _, _ => absurd rfl hW.1
  | [_], _, _, he => by simp [List.consecutivePairs] at he
  | s₁ :: s₂ :: tl, hW, e, he => by
    rw [List.consecutivePairs_cons_cons] at he
    rcases List.mem_cons.mp he with rfl | htl
    · exact hW.2 0 (by simp)
    · exact consecutivePairs_adj (s₂ :: tl)
        ⟨List.cons_ne_nil _ _, fun i hi ↦ hW.2 (i + 1) (by simpa using hi)⟩ e htl

end CellDecompBase

end Papers.arxiv_2107_10454

end

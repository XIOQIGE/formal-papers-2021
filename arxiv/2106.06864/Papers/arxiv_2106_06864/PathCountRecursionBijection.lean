module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
   Bin-Shun Sun, Yuan-Ting Huang, "On the Refinement of Certain Statistics on Alternating
   Words", arXiv:2106.06864v1, https://arxiv.org/abs/2106.06864. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2106_06864.GeneratingFunctions
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Four-Class Bijection Infrastructure for `N(v)`

This module provides interior-vector padding (`padInnerVec`, `padInnerVecTo`) and the four-class
bijective decomposition `pathCount_recursion_raw` used in
`Papers.arxiv_2106_06864.PathCountRecursion` to prove Theorem 3.8 of Chia-An Hsu, Hsu-Lin Chien,
Han-Chun Chan, Bin-Shun Sun, and Yuan-Ting Huang, *"On the Refinement of Certain Statistics on
Alternating Words"* (`arXiv:2106.06864v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_06864

private lemma list_count_map_finRev_gen {n : ℕ} (w : List (Fin n)) (k : Fin n) :
    (w.map Fin.rev).count k = w.count (Fin.rev k) := by
  induction w with
  | nil => simp
  | cons a tail ih =>
    by_cases h : Fin.rev a = k
    · have ha : a = Fin.rev k := by rw [← h, Fin.rev_rev]
      simp [ha, ih]
    · have ha : a ≠ Fin.rev k := fun heq ↦ h (by rw [heq, Fin.rev_rev])
      simp [h, ha, ih]

private lemma list_map_finRev_finRev_gen {n : ℕ} (w : List (Fin n)) :
    (w.map Fin.rev).map Fin.rev = w := by
  induction w with
  | nil => rfl
  | cons a tail ih => simp [Fin.rev_rev, ih]

/-! ### Interior-Vector Padding `(0, u, 0)` -/

/-- Pad an interior reflection vector `u ∈ ℤ^m` by zeros at both boundary plates to form
`ū = (0, u, 0) ∈ ℤ^{m + 2}`. -/
def padInnerVec {m : ℕ} (u : Fin m → ℤ) : Fin (m + 2) → ℤ :=
  Fin.cons 0 (Fin.snoc u 0)

@[simp]
lemma padInnerVec_zero {m : ℕ} (u : Fin m → ℤ) : padInnerVec u 0 = 0 := by simp [padInnerVec]

@[simp]
lemma padInnerVec_last {m : ℕ} (u : Fin m → ℤ) : padInnerVec u (Fin.last (m + 1)) = 0 := by
  simp [padInnerVec]

@[simp]
lemma padInnerVec_succ_castSucc {m : ℕ} (u : Fin m → ℤ) (j : Fin m) :
    padInnerVec u (Fin.succ (Fin.castSucc j)) = u j := by
  simp [padInnerVec]

@[simp]
lemma padInnerVec_inner {m : ℕ} (u : Fin m → ℤ) (j : Fin m) :
    padInnerVec u ⟨j.val + 1, by omega⟩ = u j := by
  have heq : (⟨j.val + 1, by omega⟩ : Fin (m + 2)) = Fin.succ (Fin.castSucc j) := Fin.ext rfl
  rw [heq, padInnerVec_succ_castSucc]

@[simp]
lemma padInnerVec_eq_zero_iff {m : ℕ} (u : Fin m → ℤ) :
    padInnerVec u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr_fun h (Fin.succ (Fin.castSucc j))
  · subst h; ext k
    refine Fin.cases ?_ (fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i) k <;> simp [padInnerVec]

@[simp]
lemma sum_padInnerVec {m : ℕ} (u : Fin m → ℤ) :
    ∑ k : Fin (m + 2), padInnerVec u k = ∑ j : Fin m, u j := by
  rw [Fin.sum_univ_succ, padInnerVec_zero, zero_add, Fin.sum_univ_castSucc]
  simp [padInnerVec]

@[simp]
lemma revVec_padInnerVec {m : ℕ} (u : Fin m → ℤ) :
    revVec (padInnerVec u) = padInnerVec (revVec u) := by
  ext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · simp [revVec_apply, Fin.rev_zero]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [revVec_apply]
    · have hrev : Fin.rev (Fin.succ (Fin.castSucc j)) = Fin.succ (Fin.castSucc (Fin.rev j)) := by
        ext; simp [Fin.rev]; omega
      simp [revVec_apply, hrev]

/-- Pad an interior reflection vector `u ∈ ℤ^{n - 2}` by zeros at the first and `n`-th plates to
form `ū = (0, u, 0) ∈ ℤ^n` (`2 ≤ n`). -/
def padInnerVecTo (n : ℕ) (hn : 2 ≤ n) (u : Fin (n - 2) → ℤ) : Fin n → ℤ :=
  fun k ↦ if h0 : k.val = 0 then 0
    else if hlast : k.val = n - 1 then 0
    else u ⟨k.val - 1, by omega⟩

@[simp]
lemma padInnerVecTo_zero {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 2) → ℤ) :
    padInnerVecTo n hn u ⟨0, by omega⟩ = 0 := by simp [padInnerVecTo]

@[simp]
lemma padInnerVecTo_last {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 2) → ℤ) :
    padInnerVecTo n hn u ⟨n - 1, by omega⟩ = 0 := by
  by_cases h : n - 1 = 0 <;> simp [padInnerVecTo, h]

@[simp]
lemma padInnerVecTo_inner {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 2) → ℤ) (j : Fin (n - 2)) :
    padInnerVecTo n hn u ⟨j.val + 1, by omega⟩ = u j := by
  simp only [padInnerVecTo, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  have hne : j.val + 1 ≠ n - 1 := by omega
  simp [hne]

@[simp]
lemma padInnerVecTo_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 2) → ℤ) :
    padInnerVecTo n hn u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr_fun h ⟨j.val + 1, by omega⟩
  · subst h; ext k; simp only [padInnerVecTo, Pi.zero_apply]; split_ifs <;> rfl

lemma padInnerVecTo_eq_padInnerVec {m : ℕ} (u : Fin (m + 1) → ℤ) :
    padInnerVecTo (m + 3) (by omega) u = padInnerVec u := by
  ext k
  by_cases hk0 : k.val = 0
  · have h0 : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [h0, padInnerVecTo_zero (n := m + 3) (by omega)]; exact (padInnerVec_zero u).symm
  · by_cases hklast : k.val = m + 2
    · have hl : k = ⟨m + 3 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hl, padInnerVecTo_last (n := m + 3) (by omega)]; exact (padInnerVec_last u).symm
    · have hlt : k.val - 1 < m + 1 := by omega
      have hkeq : k = ⟨(⟨k.val - 1, hlt⟩ : Fin (m + 1)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hkeq, padInnerVecTo_inner, padInnerVec_inner]

/-! ### Four-Class Path Decomposition on `Fin (m + 3)` -/

private def isInnerPlate {m : ℕ} (k : Fin (m + 3)) : Bool :=
  decide (0 < k.val ∧ k.val < m + 2)

private lemma isInnerPlate_eq_true_iff {m : ℕ} (k : Fin (m + 3)) :
    isInnerPlate k = true ↔ 0 < k.val ∧ k.val < m + 2 := by
  simp [isInnerPlate]

private lemma isInnerPlate_eq_false_iff {m : ℕ} (k : Fin (m + 3)) :
    isInnerPlate k = false ↔ k = 0 ∨ k = Fin.last (m + 2) := by
  simp only [isInnerPlate, decide_eq_false_iff_not, not_and, not_lt, Fin.ext_iff, Fin.val_zero,
    Fin.val_last]
  have := k.isLt; omega

private def shiftInnerDown {m : ℕ} :
    ∀ (w : List (Fin (m + 3))), (∀ x ∈ w, isInnerPlate x = true) → List (Fin (m + 1))
  | [], _ => []
  | a :: rest, hw =>
    have ha := (isInnerPlate_eq_true_iff a).mp (hw a List.mem_cons_self)
    ⟨a.val - 1, by omega⟩ ::
      shiftInnerDown rest (fun x hx ↦ hw x (List.mem_cons_of_mem a hx))

private def shiftInnerUp {m : ℕ} (w : List (Fin (m + 1))) : List (Fin (m + 3)) :=
  w.map fun j ↦ ⟨j.val + 1, by omega⟩

private lemma shiftInnerUp_shiftInnerDown {m : ℕ} :
    ∀ (w : List (Fin (m + 3))) (hw : ∀ x ∈ w, isInnerPlate x = true),
      shiftInnerUp (shiftInnerDown w hw) = w
  | [], _ => rfl
  | a :: rest, hw => by
    have ha := (isInnerPlate_eq_true_iff a).mp (hw a List.mem_cons_self)
    have ih := shiftInnerUp_shiftInnerDown rest (fun x hx ↦ hw x (List.mem_cons_of_mem a hx))
    have ha' : (⟨(⟨a.val - 1, by omega⟩ : Fin (m + 1)).val + 1, by omega⟩ : Fin (m + 3)) = a :=
      Fin.ext (by dsimp; omega)
    simp only [shiftInnerDown, shiftInnerUp, List.map_cons, ha']
    exact congr_arg (a :: ·) ih

private lemma shiftInnerDown_shiftInnerUp {m : ℕ} (w : List (Fin (m + 1)))
    (hw : ∀ x ∈ shiftInnerUp w, isInnerPlate x = true) :
    shiftInnerDown (shiftInnerUp w) hw = w :=
  List.map_injective_iff.mpr
    (fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
    (shiftInnerUp_shiftInnerDown _ hw)

private lemma shiftInnerUp_isInner {m : ℕ} (w : List (Fin (m + 1))) :
    ∀ x ∈ shiftInnerUp w, isInnerPlate x = true := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  rw [isInnerPlate_eq_true_iff]; dsimp; omega

private lemma isAlternatingWord_shiftInnerUp_iff {m : ℕ} (w : List (Fin (m + 1))) :
    IsAlternatingWord (shiftInnerUp w) ↔ IsAlternatingWord w :=
  isAlternatingWord_map_strictMono_iff
    (fun x y ↦ ⟨fun h ↦ Fin.lt_def.mpr (by have := Fin.lt_def.mp h; dsimp at this; omega),
      fun h ↦ Fin.lt_def.mpr (by have := Fin.lt_def.mp h; dsimp; omega)⟩) w

private lemma list_count_shiftInnerUp_zero {m : ℕ} (w : List (Fin (m + 1))) :
    (shiftInnerUp w).count 0 = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
  have := congr_arg Fin.val hj; dsimp at this; omega

private lemma list_count_shiftInnerUp_last {m : ℕ} (w : List (Fin (m + 1))) :
    (shiftInnerUp w).count (Fin.last (m + 2)) = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
  have := congr_arg Fin.val hj; simp only [Fin.val_last] at this; omega

private lemma list_count_shiftInnerUp_inner {m : ℕ} (w : List (Fin (m + 1))) (j : Fin (m + 1)) :
    (shiftInnerUp w).count ⟨j.val + 1, by omega⟩ = w.count j := by
  induction w with
  | nil => simp [shiftInnerUp]
  | cons a tail ih =>
    by_cases h : a = j
    · subst h
      simp only [shiftInnerUp, List.map_cons, List.count_cons_self]
      exact congr_arg (· + 1) ih
    · have hne : (⟨a.val + 1, by omega⟩ : Fin (m + 3)) ≠ ⟨j.val + 1, by omega⟩ :=
        fun heq ↦ h (Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega))
      simp only [shiftInnerUp, List.map_cons, List.count_cons, h, hne, beq_iff_eq,
        ↓reduceIte, add_zero]
      exact ih

private lemma isAlternatingWord_cons_toDual_iff {α : Type*} [Preorder α] (a : α) (l : List α) :
    IsAlternatingWord (a :: l) ↔
      (∀ b ∈ l.head?, b < a) ∧ IsAlternatingWord (l.map OrderDual.toDual) := by
  rw [isAlternatingWord_def, isAlternatingWord_def]
  constructor
  · intro h
    refine ⟨?_, fun k hk ↦ ?_⟩
    · cases l with
      | nil => simp
      | cons b rest => simpa using h 0 (by simp)
    · have hk' : k + 1 + 1 < (a :: l).length := by simp at hk ⊢; omega
      have hstep := h (k + 1) hk'
      have hpar : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
      simp only [List.getElem_map, List.getElem_cons_succ, hpar] at hstep ⊢
      split_ifs at hstep ⊢ <;> exact hstep
  · rintro ⟨hh, ht⟩ k hk
    cases k with
    | zero =>
      cases l with
      | nil => simp at hk
      | cons b rest => simpa using hh b (by simp)
    | succ k' =>
      have hk' : k' + 1 < (l.map OrderDual.toDual).length := by simp at hk ⊢; omega
      have hstep := ht k' hk'
      have hpar : Even (k' + 1) ↔ ¬ Even k' := Nat.even_add_one
      simp only [List.getElem_map, List.getElem_cons_succ, hpar] at hstep ⊢
      split_ifs at hstep ⊢ <;> exact hstep

private lemma isAlternatingWord_append_of_odd {α : Type*} [Preorder α] {w₁ w₂ : List α}
    (ho : Odd w₁.length) :
    IsAlternatingWord (w₁ ++ w₂) ↔
      IsAlternatingWord w₁ ∧
        (∀ k (hk : k + 1 < w₂.length),
          if Even k then w₂[k] < w₂[k + 1] else w₂[k + 1] < w₂[k]) ∧
        ∀ x ∈ w₁.getLast?, ∀ y ∈ w₂.head?, y < x := by
  have hne₁ : w₁ ≠ [] := fun h ↦ by simp [h] at ho
  obtain ⟨a₁, t₁, rfl⟩ := List.exists_cons_of_ne_nil hne₁
  have he₁ : Even (t₁.map OrderDual.toDual).length := by
    rcases ho with ⟨r, hr⟩; simp only [List.length_cons] at hr
    simp only [List.length_map]; exact ⟨r, by omega⟩
  rw [List.cons_append, isAlternatingWord_cons_toDual_iff, List.map_append,
    isAlternatingWord_append_of_even he₁, isAlternatingWord_cons_toDual_iff]
  simp only [isAlternatingWord_def, List.length_map, List.getElem_map,
    OrderDual.toDual_lt_toDual]
  cases w₂ with
  | nil => simp
  | cons a₂ t₂ =>
    cases t₁ with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq',
        List.length_nil, not_lt_zero, IsEmpty.forall_iff, implies_true, List.map_nil,
        List.getLast?_nil, reduceCtorEq, and_true, true_and, List.head?_nil, and_self,
        List.getLast?_singleton]
      exact And.comm
    | cons b₁ r₁ =>
      have hlast_map : ((b₁ :: r₁).map OrderDual.toDual).getLast? =
          ((a₁ :: b₁ :: r₁).getLast?).map OrderDual.toDual := List.getLast?_map
      rw [hlast_map]
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq,
        List.map_cons]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨⟨h1, h2⟩, h3, ?_⟩
        obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp (by simp : (a₁ :: b₁ :: r₁).getLast? ≠ none)
        have h4' := h4 (OrderDual.toDual z) (by simp [hz])
        intro x hx y hy
        rw [hz, Option.some.injEq] at hx; subst hx; subst hy; exact h4' a₂ rfl
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨h1, h2, h3, ?_⟩
        intro x hx y hy
        simp only [Option.map_eq_some_iff] at hx hy ⊢
        rcases hx with ⟨z, hz, rfl⟩
        subst hy; exact h4 z hz a₂ rfl

private lemma isAlternatingWord_map_finRev_iff {n : ℕ} (w : List (Fin n)) :
    IsAlternatingWord (w.map Fin.rev) ↔
      ∀ k (hk : k + 1 < w.length), if Even k then w[k] < w[k + 1] else w[k + 1] < w[k] := by
  simp only [isAlternatingWord_def, List.length_map, List.getElem_map]
  constructor <;> intro h k hk <;> specialize h k hk <;> split_ifs at h ⊢ <;>
    first | exact Fin.rev_lt_rev.mp h | exact Fin.rev_lt_rev.mpr h

private abbrev RecClass1 {m : ℕ} (v : Fin (m + 3) → ℤ) :=
  {Q : GlassPath (m + 3) // Q.CorrespondsToVec (v - Pi.single 0 1 - Pi.single ⟨1, by omega⟩ 1)}

private abbrev RecClass2 {m : ℕ} (v : Fin (m + 3) → ℤ) :=
  {Q : GlassPath (m + 3) // Q.CorrespondsToVec (revVec (v - Pi.single (Fin.last (m + 2)) 1))}

private abbrev RecClass3 {m : ℕ} (v : Fin (m + 3) → ℤ) :=
  Σ U : {U : GlassPath (m + 1) //
      U.StartsAtFirstPlate ∧ Odd U.plates.length ∧ U.reflectionVec ≠ Pi.single 0 1},
    {Q : GlassPath (m + 3) //
      Q.CorrespondsToVec (v - padInnerVec U.1.reflectionVec - Pi.single 0 1)}

private abbrev RecClass4 {m : ℕ} (v : Fin (m + 3) → ℤ) :=
  Σ U : {U : GlassPath (m + 1) // U.StartsAtFirstPlate ∧ U.plates ≠ [] ∧ Even U.plates.length},
    {Q : GlassPath (m + 3) //
      Q.CorrespondsToVec
        (revVec (v - padInnerVec U.1.reflectionVec - Pi.single (Fin.last (m + 2)) 1))}

private abbrev RecFourClasses {m : ℕ} (v : Fin (m + 3) → ℤ) :=
  RecClass1 v ⊕ RecClass2 v ⊕ RecClass3 v ⊕ RecClass4 v

private lemma head_map_finRev_lt_last {m : ℕ} (Q : GlassPath (m + 3)) (hQ : Q.StartsAtFirstPlate) :
    ∀ b ∈ (Q.plates.map Fin.rev).head?, b < Fin.last (m + 2) := by
  intro b hb
  cases hQp : Q.plates with
  | nil => simp [hQp] at hb
  | cons c rest =>
    simp only [hQp, List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    have hc : (0 : Fin (m + 3)) < c :=
      (GlassPath.startsAtFirstPlate_def Q).mp hQ c (by simp [hQp])
    simpa using Fin.rev_lt_rev.mpr hc

private def recClass1Bwd {m : ℕ} (v : Fin (m + 3) → ℤ) :
    RecClass1 v → {P : GlassPath (m + 3) // P.CorrespondsToVec v}
  | ⟨Q, hQ⟩ =>
    have hQ' := (GlassPath.correspondsToVec_iff Q _).mp hQ
    have halt : IsAlternatingWord (⟨1, by omega⟩ :: 0 :: Q.plates) := by
      rw [isAlternatingWord_cons_finRev_iff]
      refine ⟨fun b hb ↦ ?_, ?_⟩
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb; exact Nat.zero_lt_one
      · rw [List.map_cons, isAlternatingWord_cons_finRev_iff, list_map_finRev_finRev_gen]
        exact ⟨head_map_finRev_lt_last Q hQ'.1, Q.isAlternating⟩
    ⟨⟨⟨1, by omega⟩ :: 0 :: Q.plates, halt⟩, (GlassPath.correspondsToVec_iff _ _).mpr ⟨by
      rw [GlassPath.startsAtFirstPlate_mk]
      intro x hx; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx; exact Nat.one_pos, by
      ext k
      have hk := congr_fun hQ'.2 k
      simp only [GlassPath.reflectionVec_apply, Pi.sub_apply, List.count_cons] at hk ⊢
      push_cast at hk ⊢
      by_cases hk0 : k = 0
      · subst hk0; simp at hk ⊢; omega
      · by_cases hk1 : k = ⟨1, by omega⟩
        · rw [hk1] at hk ⊢; simp at hk ⊢; omega
        · have hk0' : (0 : Fin (m + 3)) ≠ k := Ne.symm hk0
          rw [Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk0] at hk
          simp only [hk0', beq_iff_eq, ↓reduceIte, add_zero, sub_zero] at hk ⊢; omega⟩⟩

private def recClass2Bwd {m : ℕ} (v : Fin (m + 3) → ℤ) :
    RecClass2 v → {P : GlassPath (m + 3) // P.CorrespondsToVec v}
  | ⟨Q, hQ⟩ =>
    have hQ' := (GlassPath.correspondsToVec_iff Q _).mp hQ
    have halt : IsAlternatingWord (Fin.last (m + 2) :: Q.plates.map Fin.rev) := by
      rw [isAlternatingWord_cons_finRev_iff, list_map_finRev_finRev_gen]
      exact ⟨head_map_finRev_lt_last Q hQ'.1, Q.isAlternating⟩
    ⟨⟨Fin.last (m + 2) :: Q.plates.map Fin.rev, halt⟩, (GlassPath.correspondsToVec_iff _ _).mpr ⟨by
      rw [GlassPath.startsAtFirstPlate_mk]
      intro x hx; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx; exact Nat.succ_pos (m + 1), by
      ext k
      have hk := congr_fun hQ'.2 (Fin.rev k)
      simp only [GlassPath.reflectionVec_apply, revVec_apply, Fin.rev_rev, Pi.sub_apply,
        List.count_cons, list_count_map_finRev_gen] at hk ⊢
      push_cast at hk ⊢
      by_cases hkl : k = Fin.last (m + 2)
      · subst hkl; simp at hk ⊢; omega
      · have hkl' : Fin.last (m + 2) ≠ k := Ne.symm hkl
        simp [hkl, hkl'] at hk ⊢; omega⟩⟩

private def recClass3Bwd {m : ℕ} (v : Fin (m + 3) → ℤ) :
    RecClass3 v → {P : GlassPath (m + 3) // P.CorrespondsToVec v}
  | ⟨⟨U, _, hUodd, _⟩, ⟨Q, hQ⟩⟩ =>
    have hQ' := (GlassPath.correspondsToVec_iff Q _).mp hQ
    have hpre_odd : Odd (shiftInnerUp U.plates).length := by simpa [shiftInnerUp] using hUodd
    have halt : IsAlternatingWord (shiftInnerUp U.plates ++ 0 :: Q.plates) := by
      rw [isAlternatingWord_append_of_odd hpre_odd]
      refine ⟨(isAlternatingWord_shiftInnerUp_iff U.plates).mpr U.isAlternating, ?_, ?_⟩
      · rw [← isAlternatingWord_map_finRev_iff, List.map_cons, isAlternatingWord_cons_finRev_iff,
          list_map_finRev_finRev_gen]
        exact ⟨head_map_finRev_lt_last Q hQ'.1, Q.isAlternating⟩
      · intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        have hxmem := List.mem_of_getLast? hx
        have hxi := (isInnerPlate_eq_true_iff x).mp (shiftInnerUp_isInner U.plates x hxmem)
        exact Fin.lt_def.mpr hxi.1
    ⟨⟨shiftInnerUp U.plates ++ 0 :: Q.plates, halt⟩, (GlassPath.correspondsToVec_iff _ _).mpr ⟨by
      rw [GlassPath.startsAtFirstPlate_mk]
      cases hUp : U.plates with
      | nil => rw [hUp, List.length_nil] at hUodd; exact absurd hUodd Nat.not_odd_zero
      | cons u₀ urest =>
        intro x hx
        simp only [shiftInnerUp, List.map_cons, List.cons_append, List.head?_cons,
          Option.mem_def, Option.some.injEq] at hx
        subst hx; dsimp; omega, by
      ext k
      have hk := congr_fun hQ'.2 k
      simp only [GlassPath.reflectionVec_apply, Pi.sub_apply, List.count_append,
        List.count_cons] at hk ⊢
      push_cast at hk ⊢
      by_cases hk0 : k = 0
      · subst hk0; simp [list_count_shiftInnerUp_zero] at hk ⊢; omega
      · by_cases hkl : k = Fin.last (m + 2)
        · subst hkl; simp [list_count_shiftInnerUp_last] at hk ⊢; omega
        · have hk0_val : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          have hkl_val : k.val ≠ m + 2 := fun h ↦ hkl (Fin.ext h)
          have hlt : k.val - 1 < m + 1 := by have := k.isLt; omega
          let j : Fin (m + 1) := ⟨k.val - 1, hlt⟩
          have hkeq : k = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hkeq] at hk ⊢
          simp [list_count_shiftInnerUp_inner] at hk ⊢; omega⟩⟩

private def recClass4Bwd {m : ℕ} (v : Fin (m + 3) → ℤ) :
    RecClass4 v → {P : GlassPath (m + 3) // P.CorrespondsToVec v}
  | ⟨⟨U, _, hUne, hUeven⟩, ⟨Q, hQ⟩⟩ =>
    have hQ' := (GlassPath.correspondsToVec_iff Q _).mp hQ
    have hpre_even : Even (shiftInnerUp U.plates).length := by simpa [shiftInnerUp] using hUeven
    have halt :
        IsAlternatingWord (shiftInnerUp U.plates ++ Fin.last (m + 2) :: Q.plates.map Fin.rev) := by
      rw [isAlternatingWord_append_of_even hpre_even]
      refine ⟨(isAlternatingWord_shiftInnerUp_iff U.plates).mpr U.isAlternating, ?_, ?_⟩
      · rw [isAlternatingWord_cons_finRev_iff, list_map_finRev_finRev_gen]
        exact ⟨head_map_finRev_lt_last Q hQ'.1, Q.isAlternating⟩
      · intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        have hxmem := List.mem_of_getLast? hx
        have hxi := (isInnerPlate_eq_true_iff x).mp (shiftInnerUp_isInner U.plates x hxmem)
        exact Fin.lt_def.mpr hxi.2
    ⟨⟨shiftInnerUp U.plates ++ Fin.last (m + 2) :: Q.plates.map Fin.rev, halt⟩,
      (GlassPath.correspondsToVec_iff _ _).mpr ⟨by
        rw [GlassPath.startsAtFirstPlate_mk]
        cases hUp : U.plates with
        | nil => exact absurd hUp hUne
        | cons u₀ urest =>
          intro x hx
          simp only [shiftInnerUp, List.map_cons, List.cons_append, List.head?_cons,
            Option.mem_def, Option.some.injEq] at hx
          subst hx; dsimp; omega, by
        ext k
        have hk := congr_fun hQ'.2 (Fin.rev k)
        simp only [GlassPath.reflectionVec_apply, revVec_apply, Fin.rev_rev, Pi.sub_apply,
          List.count_append, List.count_cons, list_count_map_finRev_gen] at hk ⊢
        push_cast at hk ⊢
        by_cases hk0 : k = 0
        · subst hk0; simp [list_count_shiftInnerUp_zero] at hk ⊢; omega
        · by_cases hkl : k = Fin.last (m + 2)
          · subst hkl; simp [list_count_shiftInnerUp_last] at hk ⊢; omega
          · have hk0_val : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
            have hkl_val : k.val ≠ m + 2 := fun h ↦ hkl (Fin.ext h)
            have hlt : k.val - 1 < m + 1 := by have := k.isLt; omega
            obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), k = ⟨j.val + 1, by omega⟩ :=
              ⟨⟨k.val - 1, hlt⟩, Fin.ext (by dsimp; omega)⟩
            have hrevk : Fin.rev k = ⟨(Fin.rev j).val + 1, by omega⟩ := by
              ext; simp only [Fin.val_rev, hj]; omega
            have hrevj : (⟨j.val + 1, by omega⟩ : Fin (m + 3)).rev =
                ⟨(Fin.rev j).val + 1, by omega⟩ := by rw [← hj]; exact hrevk
            have hne_last :
                (Fin.last (m + 2) == (⟨j.val + 1, by omega⟩ : Fin (m + 3))) = false :=
              beq_eq_false_iff_ne.mpr (by rw [← hj]; exact Ne.symm hkl)
            rw [hrevk, Pi.single_eq_of_ne hkl] at hk
            rw [hj] at hk ⊢
            rw [hrevj, hne_last]
            simp only [list_count_shiftInnerUp_inner, padInnerVec_inner,
              GlassPath.reflectionVec_apply, Bool.false_eq_true, ↓reduceIte, add_zero,
              sub_zero] at hk ⊢; omega⟩⟩

private def recFourClassesBwd {m : ℕ} (v : Fin (m + 3) → ℤ) :
    RecFourClasses v → {P : GlassPath (m + 3) // P.CorrespondsToVec v} :=
  Sum.elim (recClass1Bwd v)
    (Sum.elim (recClass2Bwd v) (Sum.elim (recClass3Bwd v) (recClass4Bwd v)))

private lemma shiftInnerUp_cons_head_ne_zero_last {m : ℕ} {w : List (Fin (m + 1))} (hw : w ≠ [])
    {b : Fin (m + 3)} {l₁ l₂ : List (Fin (m + 3))}
    (h : b :: l₁ = shiftInnerUp w ++ l₂) (hb : b.val = 0 ∨ b.val = m + 2) : False := by
  obtain ⟨u₀, urest, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp only [shiftInnerUp, List.map_cons, List.cons_append, List.cons.injEq, Fin.ext_iff] at h
  rcases h with ⟨h0, _⟩; omega

private lemma class1_ne_inner_prefix {m : ℕ} {U : GlassPath (m + 1)} (hUne : U.plates ≠ [])
    {c : Fin (m + 3)} {R₁ R₂ : List (Fin (m + 3))}
    (h : (⟨1, by omega⟩ : Fin (m + 3)) :: 0 :: R₁ = shiftInnerUp U.plates ++ c :: R₂) :
    U.reflectionVec = Pi.single 0 1 ∧ c = 0 := by
  obtain ⟨u₀, urest, hUp⟩ := List.exists_cons_of_ne_nil hUne
  rw [hUp, shiftInnerUp, List.map_cons, List.cons_append, List.cons.injEq] at h
  rcases h with ⟨hu0, htail⟩
  have hu0' : u₀ = 0 := by
    have hval : 1 = u₀.val + 1 := Fin.ext_iff.mp hu0
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  subst hu0'
  cases hurest : urest with
  | nil =>
    rw [hurest, List.map_nil, List.nil_append, List.cons.injEq] at htail
    refine ⟨?_, htail.1.symm⟩
    ext j
    simp only [GlassPath.reflectionVec_apply, hUp, hurest, List.count_singleton, Pi.single_apply]
    by_cases hj : j = 0
    · simp [hj]
    · have hj' : (0 : Fin (m + 1)) ≠ j := Ne.symm hj; simp [hj, hj']
  | cons u₁ urest' =>
    rw [hurest] at htail
    exact False.elim (shiftInnerUp_cons_head_ne_zero_last (by simp) htail (by simp))

private lemma recFourClassesBwd_bijective {m : ℕ} (v : Fin (m + 3) → ℤ)
    (hv0 : v 0 ≠ 0) (hvn : v (Fin.last (m + 2)) ≠ 0) :
    Function.Bijective (recFourClassesBwd v) := by
  constructor
  · intro x y hxy
    have hp : (recFourClassesBwd v x).1.plates = (recFourClassesBwd v y).1.plates :=
      congr_arg (fun z ↦ z.1.plates) hxy
    rcases x with ⟨Q₁, _⟩ | ⟨Q₁, _⟩ | ⟨⟨U₁, _, hUo₁, hUne1₁⟩, ⟨Q₁, _⟩⟩ |
        ⟨⟨U₁, _, hUne₁, hUe₁⟩, ⟨Q₁, _⟩⟩ <;>
      rcases y with ⟨Q₂, _⟩ | ⟨Q₂, _⟩ | ⟨⟨U₂, _, hUo₂, hUne1₂⟩, ⟨Q₂, _⟩⟩ |
        ⟨⟨U₂, _, hUne₂, hUe₂⟩, ⟨Q₂, _⟩⟩
    · simp only [recFourClassesBwd, Sum.elim_inl, recClass1Bwd, List.cons.injEq, true_and] at hp
      exact congr_arg Sum.inl (Subtype.ext (GlassPath.ext hp))
    · simp only [recFourClassesBwd, Sum.elim_inl, Sum.elim_inr, recClass1Bwd, recClass2Bwd,
        List.cons.injEq, Fin.ext_iff, Fin.val_last] at hp; omega
    · exact False.elim (hUne1₂ (class1_ne_inner_prefix
        (fun (h : U₂.plates = []) ↦ by rw [h, List.length_nil] at hUo₂; exact Nat.not_odd_zero hUo₂)
        (by dsimp only [recFourClassesBwd, Sum.elim_inl, Sum.elim_inr,
              recClass1Bwd, recClass3Bwd] at hp; exact hp)).1)
    · have hc := (class1_ne_inner_prefix hUne₂
        (by dsimp only [recFourClassesBwd, Sum.elim_inl, Sum.elim_inr,
              recClass1Bwd, recClass4Bwd] at hp; exact hp)).2
      have hval := congr_arg Fin.val hc; simp only [Fin.val_last, Fin.val_zero] at hval; omega
    · simp only [recFourClassesBwd, Sum.elim_inl, Sum.elim_inr, recClass1Bwd, recClass2Bwd,
        List.cons.injEq, Fin.ext_iff, Fin.val_last] at hp; omega
    · simp only [recFourClassesBwd, Sum.elim_inr, Sum.elim_inl, recClass2Bwd, List.cons.injEq,
        eq_self, true_and] at hp
      have hq : Q₁.plates = Q₂.plates := by
        rw [← list_map_finRev_finRev_gen Q₁.plates, ← list_map_finRev_finRev_gen Q₂.plates]
        exact congr_arg (List.map Fin.rev) hp
      exact congr_arg (Sum.inr ∘ Sum.inl) (Subtype.ext (GlassPath.ext hq))
    · exact False.elim (shiftInnerUp_cons_head_ne_zero_last
        (fun (h : U₂.plates = []) ↦ by rw [h, List.length_nil] at hUo₂; exact Nat.not_odd_zero hUo₂)
        (by dsimp only [recFourClassesBwd, Sum.elim_inr, Sum.elim_inl,
              recClass2Bwd, recClass3Bwd] at hp; exact hp) (by simp))
    · exact False.elim (shiftInnerUp_cons_head_ne_zero_last hUne₂
        (by dsimp only [recFourClassesBwd, Sum.elim_inr, Sum.elim_inl,
              recClass2Bwd, recClass4Bwd] at hp; exact hp) (by simp))
    · exact False.elim (hUne1₁ (class1_ne_inner_prefix
        (fun (h : U₁.plates = []) ↦ by rw [h, List.length_nil] at hUo₁; exact Nat.not_odd_zero hUo₁)
        (by dsimp only [recFourClassesBwd, Sum.elim_inl, Sum.elim_inr,
              recClass1Bwd, recClass3Bwd] at hp; exact hp.symm)).1)
    · exact False.elim (shiftInnerUp_cons_head_ne_zero_last
        (fun (h : U₁.plates = []) ↦ by rw [h, List.length_nil] at hUo₁; exact Nat.not_odd_zero hUo₁)
        (by dsimp only [recFourClassesBwd, Sum.elim_inr, Sum.elim_inl,
              recClass2Bwd, recClass3Bwd] at hp; exact hp.symm) (by simp))
    · have hsp1 := list_span_append_cons isInnerPlate (shiftInnerUp U₁.plates) 0 Q₁.plates
        (shiftInnerUp_isInner U₁.plates) (by simp [isInnerPlate])
      have hsp2 := list_span_append_cons isInnerPlate (shiftInnerUp U₂.plates) 0 Q₂.plates
        (shiftInnerUp_isInner U₂.plates) (by simp [isInnerPlate])
      change shiftInnerUp U₁.plates ++ 0 :: Q₁.plates =
        shiftInnerUp U₂.plates ++ 0 :: Q₂.plates at hp
      rw [hp, hsp2, Prod.mk.injEq, List.cons.injEq, eq_self, true_and] at hsp1
      have hu : U₁.plates = U₂.plates :=
        (List.map_injective_iff
            (f := fun j : Fin (m + 1) ↦ (⟨j.val + 1, by omega⟩ : Fin (m + 3)))).mpr
          (fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)) hsp1.1.symm
      have hU12 : U₁ = U₂ := GlassPath.ext hu
      have hQ12 : Q₁ = Q₂ := GlassPath.ext hsp1.2.symm
      subst hU12; subst hQ12; rfl
    · have hsp1 := list_span_append_cons isInnerPlate (shiftInnerUp U₁.plates) 0 Q₁.plates
        (shiftInnerUp_isInner U₁.plates) (by simp [isInnerPlate])
      have hsp2 := list_span_append_cons isInnerPlate (shiftInnerUp U₂.plates) (Fin.last (m + 2))
        (Q₂.plates.map Fin.rev) (shiftInnerUp_isInner U₂.plates) (by simp [isInnerPlate])
      change shiftInnerUp U₁.plates ++ 0 :: Q₁.plates =
        shiftInnerUp U₂.plates ++ Fin.last (m + 2) :: Q₂.plates.map Fin.rev at hp
      rw [hp, hsp2, Prod.mk.injEq, List.cons.injEq, Fin.ext_iff, Fin.val_last,
        Fin.val_zero] at hsp1; omega
    · have hc := (class1_ne_inner_prefix hUne₁
        (by dsimp only [recFourClassesBwd, Sum.elim_inl, Sum.elim_inr,
              recClass1Bwd, recClass4Bwd] at hp; exact hp.symm)).2
      have hval := congr_arg Fin.val hc; simp only [Fin.val_last, Fin.val_zero] at hval; omega
    · exact False.elim (shiftInnerUp_cons_head_ne_zero_last hUne₁
        (by dsimp only [recFourClassesBwd, Sum.elim_inr, Sum.elim_inl,
              recClass2Bwd, recClass4Bwd] at hp; exact hp.symm) (by simp))
    · have hsp1 := list_span_append_cons isInnerPlate (shiftInnerUp U₁.plates) (Fin.last (m + 2))
        (Q₁.plates.map Fin.rev) (shiftInnerUp_isInner U₁.plates) (by simp [isInnerPlate])
      have hsp2 := list_span_append_cons isInnerPlate (shiftInnerUp U₂.plates) 0 Q₂.plates
        (shiftInnerUp_isInner U₂.plates) (by simp [isInnerPlate])
      change shiftInnerUp U₁.plates ++ Fin.last (m + 2) :: Q₁.plates.map Fin.rev =
        shiftInnerUp U₂.plates ++ 0 :: Q₂.plates at hp
      rw [hp, hsp2, Prod.mk.injEq, List.cons.injEq, Fin.ext_iff, Fin.val_last,
        Fin.val_zero] at hsp1; omega
    · have hsp1 := list_span_append_cons isInnerPlate (shiftInnerUp U₁.plates) (Fin.last (m + 2))
        (Q₁.plates.map Fin.rev) (shiftInnerUp_isInner U₁.plates) (by simp [isInnerPlate])
      have hsp2 := list_span_append_cons isInnerPlate (shiftInnerUp U₂.plates) (Fin.last (m + 2))
        (Q₂.plates.map Fin.rev) (shiftInnerUp_isInner U₂.plates) (by simp [isInnerPlate])
      change shiftInnerUp U₁.plates ++ Fin.last (m + 2) :: Q₁.plates.map Fin.rev =
        shiftInnerUp U₂.plates ++ Fin.last (m + 2) :: Q₂.plates.map Fin.rev at hp
      rw [hp, hsp2, Prod.mk.injEq, List.cons.injEq, eq_self, true_and] at hsp1
      have hu : U₁.plates = U₂.plates :=
        (List.map_injective_iff
            (f := fun j : Fin (m + 1) ↦ (⟨j.val + 1, by omega⟩ : Fin (m + 3)))).mpr
          (fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)) hsp1.1.symm
      have hq : Q₁.plates = Q₂.plates := by
        rw [← list_map_finRev_finRev_gen Q₁.plates, ← list_map_finRev_finRev_gen Q₂.plates]
        exact (congr_arg (List.map Fin.rev) hsp1.2).symm
      have hU12 : U₁ = U₂ := GlassPath.ext hu; have hQ12 : Q₁ = Q₂ := GlassPath.ext hq
      subst hU12; subst hQ12; rfl
  · rintro ⟨P, hP⟩
    have hP' := (GlassPath.correspondsToVec_iff P v).mp hP
    have h0_mem : (0 : Fin (m + 3)) ∈ P.plates := by
      rw [← List.count_pos_iff]
      have hk := congr_fun hP'.2 0
      simp only [GlassPath.reflectionVec_apply] at hk
      omega
    have hlast_mem : Fin.last (m + 2) ∈ P.plates := by
      rw [← List.count_pos_iff]
      have hk := congr_fun hP'.2 (Fin.last (m + 2))
      simp only [GlassPath.reflectionVec_apply] at hk
      omega
    cases hPp : P.plates with
    | nil => simp [hPp] at h0_mem
    | cons a rest =>
      have ha_pos : 0 < a.val :=
        (GlassPath.startsAtFirstPlate_def P).mp hP'.1 a (by simp [hPp])
      by_cases ha1 : a = ⟨1, by omega⟩
      · rw [ha1] at hPp
        cases hrest : rest with
        | nil => simp [hPp, hrest] at h0_mem
        | cons b tail =>
          have haltP := P.isAlternating
          rw [hPp, hrest, isAlternatingWord_cons_finRev_iff, List.map_cons,
            isAlternatingWord_cons_finRev_iff, list_map_finRev_finRev_gen] at haltP
          have hb0 : b = 0 := by
            have hb_lt : b < (⟨1, by omega⟩ : Fin (m + 3)) := haltP.1 b (by simp)
            simp only [Fin.lt_def] at hb_lt
            ext; dsimp at hb_lt ⊢; omega
          subst hb0
          let Q : GlassPath (m + 3) := ⟨tail, haltP.2.2⟩
          have hQ : Q.CorrespondsToVec (v - Pi.single 0 1 - Pi.single ⟨1, by omega⟩ 1) := by
            rw [GlassPath.correspondsToVec_iff]
            refine ⟨?_, ?_⟩
            · rw [GlassPath.startsAtFirstPlate_mk]
              intro c hc
              cases htail : tail with
              | nil => simp [htail] at hc
              | cons d drest =>
                simp only [htail, List.head?_cons, Option.mem_def, Option.some.injEq] at hc
                subst hc
                have hd := haltP.2.1 (Fin.rev d) (by simp [htail])
                have hlt := Fin.rev_lt_rev.mp (by simpa using hd : Fin.rev d < Fin.rev 0)
                exact Fin.lt_def.mp hlt
            · ext k
              have hk := congr_fun hP'.2 k
              simp only [Q, GlassPath.reflectionVec_apply, hPp, hrest, List.count_cons,
                Pi.sub_apply] at hk ⊢
              push_cast at hk ⊢
              by_cases hk0 : k = 0
              · subst hk0; simp at hk ⊢; omega
              · by_cases hk1 : k = ⟨1, by omega⟩
                · rw [hk1] at hk ⊢; simp at hk ⊢; omega
                · have hk0' : (0 : Fin (m + 3)) ≠ k := Ne.symm hk0
                  have hk1' : (⟨1, by omega⟩ : Fin (m + 3)) ≠ k := Ne.symm hk1
                  simp only [Pi.single_apply, hk0, hk1, hk0', hk1', beq_iff_eq,
                    ↓reduceIte, add_zero, sub_zero] at hk ⊢
                  omega
          refine ⟨Sum.inl ⟨Q, hQ⟩, Subtype.ext (GlassPath.ext ?_)⟩
          rw [hPp, hrest]; rfl
      · by_cases hal : a = Fin.last (m + 2)
        · rw [hal] at hPp
          have haltP := P.isAlternating
          rw [hPp, isAlternatingWord_cons_finRev_iff] at haltP
          let Q : GlassPath (m + 3) := ⟨rest.map Fin.rev, haltP.2⟩
          have hQ : Q.CorrespondsToVec (revVec (v - Pi.single (Fin.last (m + 2)) 1)) := by
            rw [GlassPath.correspondsToVec_iff]
            refine ⟨?_, ?_⟩
            · rw [GlassPath.startsAtFirstPlate_mk]
              intro c hc
              cases hrest : rest with
              | nil => simp [hrest] at hc
              | cons d drest =>
                simp only [hrest, List.map_cons, List.head?_cons, Option.mem_def,
                  Option.some.injEq] at hc
                subst hc
                have hd := haltP.1 d (by simp [hrest])
                have hlt := Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (by
                  have := Fin.lt_def.mp hd; simp at this; omega))
                simpa using Fin.lt_def.mp hlt
            · ext k
              have hk := congr_fun hP'.2 (Fin.rev k)
              simp only [Q, GlassPath.reflectionVec_apply, revVec_apply, hPp,
                List.count_cons, list_count_map_finRev_gen, Pi.sub_apply] at hk ⊢
              push_cast at hk ⊢
              by_cases hk0 : k = 0
              · subst hk0
                have hrev0 : Fin.rev (0 : Fin (m + 3)) = Fin.last (m + 2) := by
                  ext; simp [Fin.rev]
                rw [hrev0] at hk
                simp at hk ⊢; omega
              · have hrev_ne : Fin.rev k ≠ Fin.last (m + 2) :=
                  fun h ↦ hk0 (by have := congr_arg Fin.rev h; simpa using this)
                simp [hrev_ne] at hk ⊢; omega
          refine ⟨Sum.inr (Sum.inl ⟨Q, hQ⟩), Subtype.ext (GlassPath.ext ?_)⟩
          rw [hPp]
          dsimp only [recFourClassesBwd, Sum.elim_inr, Sum.elim_inl, recClass2Bwd, Q]
          rw [list_map_finRev_finRev_gen]
        · have ha_gt1 : 1 < a.val := by
            have : a.val ≠ 1 := fun h1 ↦ ha1 (Fin.ext h1)
            omega
          have ha_lt : a.val < m + 2 := by
            have : a.val ≠ m + 2 := fun hl ↦ hal (Fin.ext hl)
            have := a.isLt; omega
          obtain ⟨pre, c, suf, _, hsplit, hpre_in, hpc⟩ :=
            list_span_first_hit isInnerPlate P.plates ⟨0, h0_mem, by simp [isInnerPlate]⟩
          have hpre_ne : pre ≠ [] := by
            intro hnil
            rw [hnil, List.nil_append, hPp, List.cons.injEq] at hsplit
            rcases hsplit with ⟨rfl, _⟩
            have htrue : isInnerPlate a = true := (isInnerPlate_eq_true_iff a).mpr ⟨ha_pos, ha_lt⟩
            rw [htrue] at hpc
            exact absurd hpc (by decide)
          have hpre_head : pre.head? = some a := by
            cases hpre : pre with
            | nil => exact absurd hpre hpre_ne
            | cons p₀ prest =>
              rw [hpre, List.cons_append, hPp, List.cons.injEq] at hsplit
              simp [hsplit.1]
          have halt_split := P.isAlternating
          rw [hsplit] at halt_split
          let u_list := shiftInnerDown pre hpre_in
          have hu_up : shiftInnerUp u_list = pre := shiftInnerUp_shiftInnerDown pre hpre_in
          have hU_alt : IsAlternatingWord u_list :=
            (isAlternatingWord_shiftInnerUp_iff u_list).mp (hu_up ▸ ?_)
          swap
          · cases Nat.even_or_odd pre.length with
            | inl he => exact ((isAlternatingWord_append_of_even he).mp halt_split).1
            | inr ho => exact ((isAlternatingWord_append_of_odd ho).mp halt_split).1
          let U : GlassPath (m + 1) := ⟨u_list, hU_alt⟩
          have hUstart : U.StartsAtFirstPlate := by
            rw [GlassPath.startsAtFirstPlate_mk]
            intro j hj
            have hmap_head : pre.head? = some ⟨j.val + 1, by omega⟩ := by
              rw [← hu_up]
              change
                (u_list.map
                  (fun x : Fin (m + 1) ↦ (⟨x.val + 1, by omega⟩ : Fin (m + 3)))).head? = _
              rw [List.head?_map]
              change
                Option.map
                  (fun x : Fin (m + 1) ↦ (⟨x.val + 1, by omega⟩ : Fin (m + 3)))
                  u_list.head? = _
              rw [hj]
              rfl
            rw [hpre_head, Option.some.injEq] at hmap_head
            have hval := congr_arg Fin.val hmap_head
            dsimp at hval
            omega
          rcases Nat.even_or_odd pre.length with he | ho
          · have hsplit_e := (isAlternatingWord_append_of_even he).mp halt_split
            have hc_eq : c = Fin.last (m + 2) := by
              have hbridge :=
                hsplit_e.2.2 _ (List.getLast?_eq_some_getLast hpre_ne) c (by simp)
              have hlast_in := (isInnerPlate_eq_true_iff _).mp
                (hpre_in _ (List.getLast_mem hpre_ne))
              rcases (isInnerPlate_eq_false_iff c).mp hpc with rfl | rfl
              · have := Fin.lt_def.mp hbridge; simp at this
              · rfl
            subst hc_eq
            have hcons_alt := hsplit_e.2.1
            rw [isAlternatingWord_cons_finRev_iff] at hcons_alt
            let Q : GlassPath (m + 3) := ⟨suf.map Fin.rev, hcons_alt.2⟩
            have hQ : Q.CorrespondsToVec
                (revVec (v - padInnerVec U.reflectionVec - Pi.single (Fin.last (m + 2)) 1)) := by
              rw [GlassPath.correspondsToVec_iff]
              refine ⟨?_, ?_⟩
              · rw [GlassPath.startsAtFirstPlate_mk]
                intro d hd
                cases hsuf : suf with
                | nil => simp [hsuf] at hd
                | cons s₀ srest =>
                  simp only [hsuf, List.map_cons, List.head?_cons, Option.mem_def,
                    Option.some.injEq] at hd
                  subst hd
                  have hs := hcons_alt.1 s₀ (by simp [hsuf])
                  have hlt := Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (by
                    have := Fin.lt_def.mp hs; simp at this; omega))
                  simpa using Fin.lt_def.mp hlt
              · ext k
                have hk := congr_fun hP'.2 (Fin.rev k)
                simp only [Q, GlassPath.reflectionVec_apply, revVec_apply,
                  Pi.sub_apply] at hk ⊢
                rw [hsplit, ← hu_up] at hk
                simp only [List.count_append, List.count_cons, list_count_map_finRev_gen] at hk ⊢
                push_cast at hk ⊢
                by_cases hk0 : k = 0
                · subst hk0
                  have hrev0 : Fin.rev (0 : Fin (m + 3)) = Fin.last (m + 2) := by
                    ext; simp [Fin.rev]
                  rw [hrev0] at hk
                  simp [list_count_shiftInnerUp_last] at hk ⊢; omega
                · by_cases hkl : k = Fin.last (m + 2)
                  · subst hkl
                    have hrevl : Fin.rev (Fin.last (m + 2)) = (0 : Fin (m + 3)) := by
                      ext; simp [Fin.rev]
                    rw [hrevl] at hk
                    simp [list_count_shiftInnerUp_zero] at hk ⊢; omega
                  · have hk0_val : 0 < k.val :=
                      Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
                    have hkl_val : k.val < m + 2 := by
                      have := k.isLt
                      have hne : k.val ≠ m + 2 := fun h ↦ hkl (Fin.ext h)
                      omega
                    have hlt : k.val - 1 < m + 1 := by omega
                    let j : Fin (m + 1) := ⟨k.val - 1, hlt⟩
                    have hrevk : Fin.rev k = ⟨(Fin.rev j).val + 1, by omega⟩ := by
                      ext; simp only [Fin.val_rev, j]; omega
                    rw [hrevk] at hk ⊢
                    rw [list_count_shiftInnerUp_inner] at hk
                    rw [padInnerVec_inner]
                    have hne2 :
                        (⟨(Fin.rev j).val + 1, by omega⟩ : Fin (m + 3)) ≠ Fin.last (m + 2) :=
                      Fin.ne_of_val_ne (by dsimp [Fin.last]; omega)
                    have hbeq2 :
                        (Fin.last (m + 2) ==
                          (⟨(Fin.rev j).val + 1, by omega⟩ : Fin (m + 3))) = false :=
                      beq_eq_false_iff_ne.mpr (Ne.symm hne2)
                    rw [Pi.single_eq_of_ne hne2]
                    rw [hbeq2] at hk
                    simp only [U, GlassPath.reflectionVec_apply, Bool.false_eq_true,
                      ↓reduceIte, add_zero] at hk ⊢
                    omega
            have hUne : U.plates ≠ [] := by
              intro hnil
              have : pre = [] := by
                rw [← hu_up]
                change shiftInnerUp U.plates = []
                simp [hnil, shiftInnerUp]
              exact hpre_ne this
            have hUeven : Even U.plates.length := by
              have hlen : U.plates.length = pre.length := by
                simpa [shiftInnerUp] using congr_arg List.length hu_up
              rwa [hlen]
            refine ⟨Sum.inr (Sum.inr (Sum.inr ⟨⟨U, hUstart, hUne, hUeven⟩, ⟨Q, hQ⟩⟩)),
              Subtype.ext (GlassPath.ext ?_)⟩
            rw [hsplit]
            dsimp only [recFourClassesBwd, Sum.elim_inr, recClass4Bwd, Q]
            rw [list_map_finRev_finRev_gen, hu_up]
          · have hsplit_o := (isAlternatingWord_append_of_odd ho).mp halt_split
            have hc_eq : c = 0 := by
              have hbridge :=
                hsplit_o.2.2 _ (List.getLast?_eq_some_getLast hpre_ne) c (by simp)
              have hlast_in := (isInnerPlate_eq_true_iff _).mp
                (hpre_in _ (List.getLast_mem hpre_ne))
              rcases (isInnerPlate_eq_false_iff c).mp hpc with rfl | rfl
              · rfl
              · have := Fin.lt_def.mp hbridge; simp at this; omega
            subst hc_eq
            have hQ_alt : IsAlternatingWord suf := by
              rw [isAlternatingWord_def]
              intro k hk
              have hs := hsplit_o.2.1 (k + 1) (by simp; omega)
              have hpar : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
              simp only [List.getElem_cons_succ] at hs
              split_ifs at hs ⊢ with hek <;> simp_all
            let Q : GlassPath (m + 3) := ⟨suf, hQ_alt⟩
            have hQ : Q.CorrespondsToVec (v - padInnerVec U.reflectionVec - Pi.single 0 1) := by
              rw [GlassPath.correspondsToVec_iff]
              refine ⟨?_, ?_⟩
              · rw [GlassPath.startsAtFirstPlate_mk]
                intro d hd
                cases hsuf : suf with
                | nil => simp [hsuf] at hd
                | cons s₀ srest =>
                  simp only [hsuf, List.head?_cons, Option.mem_def, Option.some.injEq] at hd
                  subst hd
                  have hs := hsplit_o.2.1 0 (by simp [hsuf])
                  simp only [hsuf, List.getElem_cons_zero, List.getElem_cons_succ] at hs
                  exact Fin.lt_def.mp hs
              · ext k
                have hk := congr_fun hP'.2 k
                simp only [Q, GlassPath.reflectionVec_apply, Pi.sub_apply] at hk ⊢
                rw [hsplit, ← hu_up] at hk
                simp only [List.count_append, List.count_cons] at hk ⊢
                push_cast at hk ⊢
                by_cases hk0 : k = 0
                · subst hk0
                  simp [list_count_shiftInnerUp_zero] at hk ⊢; omega
                · by_cases hkl : k = Fin.last (m + 2)
                  · subst hkl
                    simp [list_count_shiftInnerUp_last] at hk ⊢; omega
                  · have hk0_val : 0 < k.val :=
                      Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
                    have hkl_val : k.val < m + 2 := by
                      have := k.isLt
                      have hne : k.val ≠ m + 2 := fun h ↦ hkl (Fin.ext h)
                      omega
                    have hlt : k.val - 1 < m + 1 := by omega
                    let j : Fin (m + 1) := ⟨k.val - 1, hlt⟩
                    have hkeq : k = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
                    rw [hkeq] at hk ⊢
                    rw [list_count_shiftInnerUp_inner] at hk
                    rw [padInnerVec_inner]
                    have hne0 : (⟨j.val + 1, by omega⟩ : Fin (m + 3)) ≠ 0 :=
                      Fin.ne_of_val_ne (by dsimp; omega)
                    have hbeq0 :
                        ((0 : Fin (m + 3)) == (⟨j.val + 1, by omega⟩ : Fin (m + 3))) = false :=
                      beq_eq_false_iff_ne.mpr (Ne.symm hne0)
                    rw [Pi.single_eq_of_ne hne0]
                    rw [hbeq0] at hk
                    simp only [U, GlassPath.reflectionVec_apply, Bool.false_eq_true,
                      ↓reduceIte, add_zero] at hk ⊢
                    omega
            have hUodd : Odd U.plates.length := by
              have hlen : U.plates.length = pre.length := by
                simpa [shiftInnerUp] using congr_arg List.length hu_up
              rwa [hlen]
            have hUne1 : U.reflectionVec ≠ Pi.single 0 1 := by
              intro h01
              have hlen1 : U.plates.length = 1 := by
                have hs := U.sum_reflectionVec
                simp only [h01, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte,
                  GlassPath.length_def] at hs
                exact (Nat.cast_injective hs).symm
              cases hpre : pre with
              | nil => exact absurd hpre hpre_ne
              | cons p₀ prest =>
                rw [hpre] at hpre_head
                simp only [List.head?_cons, Option.some.injEq] at hpre_head
                subst hpre_head
                have hlen_p : pre.length = 1 := by
                  have hlu : U.plates.length = pre.length := by
                    simpa [shiftInnerUp] using congr_arg List.length hu_up
                  omega
                have hprest : prest = [] := by
                  simp only [hpre, List.length_cons, Nat.add_eq_right,
                    List.length_eq_zero_iff] at hlen_p
                  exact hlen_p
                subst hprest
                have hc0 := congr_fun h01 0
                simp only [U, u_list, shiftInnerDown, hpre, GlassPath.reflectionVec_apply,
                  List.count_singleton] at hc0
                have hval0 : (⟨p₀.val - 1, by omega⟩ : Fin (m + 1)) = 0 := by
                  by_contra hne
                  have hbeq : ((⟨p₀.val - 1, by omega⟩ : Fin (m + 1)) == 0) = false :=
                    beq_eq_false_iff_ne.mpr hne
                  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, CharP.cast_eq_zero,
                    Pi.single_eq_same, zero_ne_one] at hc0
                apply ha1; ext; have := congr_arg Fin.val hval0; dsimp at this; omega
            refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨⟨U, hUstart, hUodd, hUne1⟩, ⟨Q, hQ⟩⟩)),
              Subtype.ext (GlassPath.ext ?_)⟩
            rw [hsplit]
            dsimp only [recFourClassesBwd, Sum.elim_inr, Sum.elim_inl, recClass3Bwd, Q]
            rw [hu_up]

/-- Raw four-class decomposition of `pathCount v` on `Fin (m + 3)` whenever `v 0 ≠ 0` and
`v (Fin.last (m + 2)) ≠ 0`. -/
theorem pathCount_recursion_raw {m : ℕ} (v : Fin (m + 3) → ℤ)
    (hv0 : v 0 ≠ 0) (hvn : v (Fin.last (m + 2)) ≠ 0) :
    (pathCount v : ℤ) =
      (pathCount (v - Pi.single 0 1 - Pi.single ⟨1, by omega⟩ 1) : ℤ) +
        (pathCount (revVec (v - Pi.single (Fin.last (m + 2)) 1)) : ℤ) +
        (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1),
          (pathCount u : ℤ) * (pathCount (v - padInnerVec u - Pi.single 0 1) : ℤ)) +
        (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
          (pathCount u : ℤ) *
            (pathCount (revVec (v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1)) : ℤ)) := by
  classical
  have hsingle_nn : ∀ (i k : Fin (m + 3)), (0 : ℤ) ≤ (Pi.single i 1 : Fin (m + 3) → ℤ) k :=
    fun i k ↦ by by_cases h : k = i <;> simp [h]
  have hpad_nn : ∀ u : Fin (m + 1) → ℤ, pathCount u ≠ 0 → ∀ k, 0 ≤ padInnerVec u k := by
    intro u hu k
    have hunn : ∀ j, 0 ≤ u j := fun j ↦ by
      by_contra hlt; exact hu (pathCount_eq_zero_of_neg ⟨j, not_le.mp hlt⟩)
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> [simp; simpa using hunn j]
  by_cases hvneg : ∃ k : Fin (m + 3), v k < 0
  · rcases hvneg with ⟨k, hk⟩
    have hlhs : pathCount v = 0 := pathCount_eq_zero_of_neg ⟨k, hk⟩
    have hc1 : pathCount (v - Pi.single 0 1 - Pi.single ⟨1, by omega⟩ 1) = 0 :=
      pathCount_eq_zero_of_neg ⟨k, by
        have h0 := hsingle_nn 0 k; have h1 := hsingle_nn ⟨1, by omega⟩ k
        simp only [Pi.sub_apply]; omega⟩
    have hc2 : pathCount (revVec (v - Pi.single (Fin.last (m + 2)) 1)) = 0 :=
      pathCount_eq_zero_of_neg ⟨Fin.rev k, by
        have hl := hsingle_nn (Fin.last (m + 2)) k
        simp only [revVec_apply, Fin.rev_rev, Pi.sub_apply]; omega⟩
    have hc3 : (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1),
        (pathCount u : ℤ) * (pathCount (v - padInnerVec u - Pi.single 0 1) : ℤ)) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun u ↦ ?_
      by_cases hu : pathCount u = 0
      · simp [hu]
      · have hpad := hpad_nn u hu k; have h0 := hsingle_nn 0 k
        have hpc : pathCount (v - padInnerVec u - Pi.single 0 1) = 0 :=
          pathCount_eq_zero_of_neg ⟨k, by simp only [Pi.sub_apply]; omega⟩
        simp [hpc]
    have hc4 : (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
        (pathCount u : ℤ) *
          (pathCount (revVec (v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1)) : ℤ)) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun u ↦ ?_
      by_cases hu : pathCount u = 0
      · simp [hu]
      · have hpad := hpad_nn u hu k; have hl := hsingle_nn (Fin.last (m + 2)) k
        have hpc : pathCount (revVec (v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1)) = 0 :=
          pathCount_eq_zero_of_neg ⟨Fin.rev k, by
            simp only [revVec_apply, Fin.rev_rev, Pi.sub_apply]; omega⟩
        simp [hpc]
    rw [hlhs, hc1, hc2, hc3, hc4]; simp
  · push Not at hvneg
    let _ := Fintype.ofFinite (RecClass1 v); let _ := Fintype.ofFinite (RecClass2 v)
    let B : ℕ := (∑ i : Fin (m + 3), v i).toNat
    let S_u : Finset (Fin (m + 1) → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (0 : ℤ) B
    have hsub_u : ∀ u : Fin (m + 1) → ℤ, pathCount u ≠ 0 →
        (∀ j, u j ≤ v ⟨j.val + 1, by omega⟩) → u ∈ S_u := by
      intro u hu hle; rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_Icc]
      refine ⟨by_contra fun hlt ↦ hu (pathCount_eq_zero_of_neg ⟨j, not_le.mp hlt⟩), ?_⟩
      have hle1 := hle j
      have hle2 : v ⟨j.val + 1, by omega⟩ ≤ ∑ i : Fin (m + 3), v i :=
        Finset.single_le_sum (fun i _ ↦ hvneg i) (Finset.mem_univ _)
      have hB : ((∑ i : Fin (m + 3), v i).toNat : ℤ) = ∑ i : Fin (m + 3), v i :=
        Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ ↦ hvneg i)
      dsimp only [B]; omega
    have hfinsum_prop : ∀ (P : Prop) (h : P) (c : ℤ), (∑ᶠ (_ : P), c) = c := fun P h c ↦ by
      have : Unique P := ⟨⟨h⟩, fun _ ↦ rfl⟩; exact finsum_unique (f := fun _ : P ↦ c)
    have hfinsum_not : ∀ (P : Prop) (h : ¬ P) (c : ℤ), (∑ᶠ (_ : P), c) = 0 := fun P h c ↦ by
      have : IsEmpty P := ⟨h⟩; exact finsum_of_isEmpty (f := fun _ : P ↦ c)
    let S3 := S_u.filter (fun u ↦ Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1)
    let T3 := Σ u : S3, {U : GlassPath (m + 1) // U.CorrespondsToVec u.1} ×
      {Q : GlassPath (m + 3) // Q.CorrespondsToVec (v - padInnerVec u.1 - Pi.single 0 1)}
    let _ (u : S3) : Fintype {U : GlassPath (m + 1) // U.CorrespondsToVec u.1} := Fintype.ofFinite _
    let _ (u : S3) : Fintype {Q : GlassPath (m + 3) //
        Q.CorrespondsToVec (v - padInnerVec u.1 - Pi.single 0 1)} := Fintype.ofFinite _
    have hbij3 : RecClass3 v ≃ T3 :=
      { toFun := fun ⟨⟨U, hUstart, hUodd, hUne1⟩, ⟨Q, hQ⟩⟩ ↦
          have huS : U.reflectionVec ∈ S_u := by
            refine hsub_u U.reflectionVec ?_ fun j ↦ ?_
            · rw [pathCount_def, ← Nat.pos_iff_ne_zero]
              have _ : Nonempty {P : GlassPath (m + 1) // P.CorrespondsToVec U.reflectionVec} :=
                ⟨⟨U, (GlassPath.correspondsToVec_iff U _).mpr ⟨hUstart, rfl⟩⟩⟩
              exact Nat.card_pos
            · have hpc : pathCount (v - padInnerVec U.reflectionVec - Pi.single 0 1) ≠ 0 := by
                rw [pathCount_def, ← Nat.pos_iff_ne_zero]
                have _ : Nonempty {P : GlassPath (m + 3) //
                    P.CorrespondsToVec (v - padInnerVec U.reflectionVec - Pi.single 0 1)} :=
                  ⟨⟨Q, hQ⟩⟩
                exact Nat.card_pos
              by_contra hgt; apply hpc; refine pathCount_eq_zero_of_neg ⟨⟨j.val + 1, by omega⟩, ?_⟩
              have h0ne : (⟨j.val + 1, by omega⟩ : Fin (m + 3)) ≠ 0 :=
                Fin.ne_of_val_ne (by dsimp; omega)
              simp only [Pi.sub_apply, padInnerVec_inner, Pi.single_eq_of_ne h0ne]; omega
          have huodd : Odd (∑ j, U.reflectionVec j) := by
            rw [U.sum_reflectionVec, GlassPath.length_def]
            rcases hUodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
          ⟨⟨U.reflectionVec, Finset.mem_filter.mpr ⟨huS, huodd, hUne1⟩⟩,
            ⟨⟨U, (GlassPath.correspondsToVec_iff U _).mpr ⟨hUstart, rfl⟩⟩, ⟨Q, hQ⟩⟩⟩
        invFun := fun ⟨⟨u, hu⟩, ⟨⟨U, hU⟩, ⟨Q, hQ⟩⟩⟩ ↦
          have hU' := (GlassPath.correspondsToVec_iff U u).mp hU
          have hu_prop := (Finset.mem_filter.mp hu).2
          have hUodd : Odd U.plates.length := by
            have hlen : (U.plates.length : ℤ) = ∑ j, u j := by
              rw [← U.length_def, ← U.sum_reflectionVec, hU'.2]
            rcases hu_prop.1 with ⟨r, hr⟩; exact ⟨r.toNat, by omega⟩
          ⟨⟨U, hU'.1, hUodd, hU'.2.symm ▸ hu_prop.2⟩, ⟨Q, by simpa [hU'.2] using hQ⟩⟩
        left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨u, hu⟩, ⟨⟨U, hU⟩, ⟨Q, hQ⟩⟩⟩ ↦ by
          have hU' := (GlassPath.correspondsToVec_iff U u).mp hU; rcases hU' with ⟨_, rfl⟩; rfl }
    let g3 : (Fin (m + 1) → ℤ) → ℤ :=
      fun u ↦ (pathCount u : ℤ) * (pathCount (v - padInnerVec u - Pi.single 0 1) : ℤ)
    have hsum3 : (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1), g3 u) =
        (Nat.card (RecClass3 v) : ℤ) := by
      have hfin : (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1), g3 u) =
          ∑ u ∈ S_u, if Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1 then g3 u else 0 := by
        rw [finsum_eq_sum_of_support_subset _ (s := S_u)]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases ho : Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1
          · rw [ite_eq_left ho, hfinsum_prop _ ho]
          · rw [ite_eq_right ho, hfinsum_not _ ho]
        · intro u hu; rw [Function.mem_support] at hu
          by_cases ho : Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1
          · rw [hfinsum_prop _ ho] at hu
            have hpu : pathCount u ≠ 0 := fun h0 ↦ by simp [g3, h0] at hu
            have hpq : pathCount (v - padInnerVec u - Pi.single 0 1) ≠ 0 :=
              fun h0 ↦ by simp [g3, h0] at hu
            refine hsub_u u hpu fun j ↦ ?_; by_contra hgt; apply hpq
            refine pathCount_eq_zero_of_neg ⟨⟨j.val + 1, by omega⟩, ?_⟩
            have h0ne : (⟨j.val + 1, by omega⟩ : Fin (m + 3)) ≠ 0 :=
              Fin.ne_of_val_ne (by dsimp; omega)
            simp only [Pi.sub_apply, padInnerVec_inner, Pi.single_eq_of_ne h0ne]; omega
          · rw [hfinsum_not _ ho] at hu; exact absurd rfl hu
      rw [hfin, Nat.card_congr hbij3, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hterm3 : ∀ u : S3, Fintype.card
          ({U : GlassPath (m + 1) // U.CorrespondsToVec u.1} ×
            {Q : GlassPath (m + 3) // Q.CorrespondsToVec (v - padInnerVec u.1 - Pi.single 0 1)}) =
          pathCount u.1 * pathCount (v - padInnerVec u.1 - Pi.single 0 1) := by
        intro u; rw [Fintype.card_prod, pathCount_def, pathCount_def,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      simp_rw [hterm3]; dsimp only [S3]; push_cast
      change (∑ u ∈ S_u, if Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1 then g3 u else 0) =
        ∑ x : S_u.filter (fun u ↦ Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1), g3 x.1
      rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach _ g3, Finset.sum_filter]
    let S4 := S_u.filter (fun u ↦ u ≠ 0 ∧ Even (∑ j, u j))
    let T4 := Σ u : S4, {U : GlassPath (m + 1) // U.CorrespondsToVec u.1} ×
      {Q : GlassPath (m + 3) //
        Q.CorrespondsToVec (revVec (v - padInnerVec u.1 - Pi.single (Fin.last (m + 2)) 1))}
    let _ (u : S4) : Fintype {U : GlassPath (m + 1) // U.CorrespondsToVec u.1} :=
      Fintype.ofFinite _
    let _ (u : S4) : Fintype {Q : GlassPath (m + 3) //
        Q.CorrespondsToVec (revVec (v - padInnerVec u.1 - Pi.single (Fin.last (m + 2)) 1))} :=
      Fintype.ofFinite _
    have hbij4 : RecClass4 v ≃ T4 :=
      { toFun := fun ⟨⟨U, hUstart, hUne, hUeven⟩, ⟨Q, hQ⟩⟩ ↦
          have huS : U.reflectionVec ∈ S_u := by
            refine hsub_u U.reflectionVec ?_ fun j ↦ ?_
            · rw [pathCount_def, ← Nat.pos_iff_ne_zero]
              have _ : Nonempty {P : GlassPath (m + 1) // P.CorrespondsToVec U.reflectionVec} :=
                ⟨⟨U, (GlassPath.correspondsToVec_iff U _).mpr ⟨hUstart, rfl⟩⟩⟩
              exact Nat.card_pos
            · have hpc : pathCount (revVec (v - padInnerVec U.reflectionVec -
                  Pi.single (Fin.last (m + 2)) 1)) ≠ 0 := by
                rw [pathCount_def, ← Nat.pos_iff_ne_zero]
                have _ : Nonempty {P : GlassPath (m + 3) // P.CorrespondsToVec
                    (revVec (v - padInnerVec U.reflectionVec - Pi.single (Fin.last (m + 2)) 1))} :=
                  ⟨⟨Q, hQ⟩⟩
                exact Nat.card_pos
              by_contra hgt; apply hpc
              refine pathCount_eq_zero_of_neg ⟨Fin.rev ⟨j.val + 1, by omega⟩, ?_⟩
              have hlne : (⟨j.val + 1, by omega⟩ : Fin (m + 3)) ≠ Fin.last (m + 2) :=
                Fin.ne_of_val_ne (by dsimp [Fin.last]; omega)
              simp only [revVec_apply, Fin.rev_rev, Pi.sub_apply, padInnerVec_inner,
                Pi.single_eq_of_ne hlne]; omega
          have hune0 : U.reflectionVec ≠ 0 := fun h0 ↦ hUne
            ((GlassPath.eq_empty_iff_plates_eq_nil U).mp
              ((GlassPath.reflectionVec_eq_zero_iff U).mp h0))
          have hueven : Even (∑ j, U.reflectionVec j) := by
            rw [U.sum_reflectionVec, GlassPath.length_def]
            rcases hUeven with ⟨r, hr⟩; exact ⟨r, by omega⟩
          ⟨⟨U.reflectionVec, Finset.mem_filter.mpr ⟨huS, hune0, hueven⟩⟩,
            ⟨⟨U, (GlassPath.correspondsToVec_iff U _).mpr ⟨hUstart, rfl⟩⟩, ⟨Q, hQ⟩⟩⟩
        invFun := fun ⟨⟨u, hu⟩, ⟨⟨U, hU⟩, ⟨Q, hQ⟩⟩⟩ ↦
          have hU' := (GlassPath.correspondsToVec_iff U u).mp hU
          have hu_prop := (Finset.mem_filter.mp hu).2
          have hUne : U.plates ≠ [] := fun hnil ↦ hu_prop.1 (by
            rw [← hU'.2, GlassPath.reflectionVec_eq_zero_iff]
            exact (GlassPath.eq_empty_iff_plates_eq_nil U).mpr hnil)
          have hUeven : Even U.plates.length := by
            have hlen : (U.plates.length : ℤ) = ∑ j, u j := by
              rw [← U.length_def, ← U.sum_reflectionVec, hU'.2]
            rcases hu_prop.2 with ⟨r, hr⟩; exact ⟨r.toNat, by omega⟩
          ⟨⟨U, hU'.1, hUne, hUeven⟩, ⟨Q, by simpa [hU'.2] using hQ⟩⟩
        left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨u, hu⟩, ⟨⟨U, hU⟩, ⟨Q, hQ⟩⟩⟩ ↦ by
          have hU' := (GlassPath.correspondsToVec_iff U u).mp hU; rcases hU' with ⟨_, rfl⟩; rfl }
    let g4 : (Fin (m + 1) → ℤ) → ℤ := fun u ↦ (pathCount u : ℤ) *
      (pathCount (revVec (v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1)) : ℤ)
    have hsum4 : (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)), g4 u) =
        (Nat.card (RecClass4 v) : ℤ) := by
      have hfin : (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)), g4 u) =
          ∑ u ∈ S_u, if u ≠ 0 ∧ Even (∑ j, u j) then g4 u else 0 := by
        rw [finsum_eq_sum_of_support_subset _ (s := S_u)]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases he : u ≠ 0 ∧ Even (∑ j, u j)
          · rw [ite_eq_left he, hfinsum_prop _ he]
          · rw [ite_eq_right he, hfinsum_not _ he]
        · intro u hu; rw [Function.mem_support] at hu
          by_cases he : u ≠ 0 ∧ Even (∑ j, u j)
          · rw [hfinsum_prop _ he] at hu
            have hpu : pathCount u ≠ 0 := fun h0 ↦ by simp [g4, h0] at hu
            have hpq :
                pathCount (revVec (v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1)) ≠ 0 :=
              fun h0 ↦ by simp [g4, h0] at hu
            refine hsub_u u hpu fun j ↦ ?_; by_contra hgt; apply hpq
            refine pathCount_eq_zero_of_neg ⟨Fin.rev ⟨j.val + 1, by omega⟩, ?_⟩
            have hlne : (⟨j.val + 1, by omega⟩ : Fin (m + 3)) ≠ Fin.last (m + 2) :=
              Fin.ne_of_val_ne (by dsimp [Fin.last]; omega)
            simp only [revVec_apply, Fin.rev_rev, Pi.sub_apply, padInnerVec_inner,
              Pi.single_eq_of_ne hlne]; omega
          · rw [hfinsum_not _ he] at hu; exact absurd rfl hu
      rw [hfin, Nat.card_congr hbij4, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hterm4 : ∀ u : S4, Fintype.card
          ({U : GlassPath (m + 1) // U.CorrespondsToVec u.1} ×
            {Q : GlassPath (m + 3) //
              Q.CorrespondsToVec (revVec (v - padInnerVec u.1 - Pi.single (Fin.last (m + 2)) 1))}) =
          pathCount u.1 *
            pathCount (revVec (v - padInnerVec u.1 - Pi.single (Fin.last (m + 2)) 1)) := fun u ↦ by
        rw [Fintype.card_prod, pathCount_def, pathCount_def,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      simp_rw [hterm4]; dsimp only [S4]; push_cast
      change (∑ u ∈ S_u, if u ≠ 0 ∧ Even (∑ j, u j) then g4 u else 0) =
        ∑ x : S_u.filter (fun u ↦ u ≠ 0 ∧ Even (∑ j, u j)), g4 x.1
      rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach _ g4, Finset.sum_filter]
    have heq_nat : pathCount v = Nat.card (RecFourClasses v) := by
      rw [pathCount_def]
      exact (Nat.card_congr (Equiv.ofBijective _ (recFourClassesBwd_bijective v hv0 hvn))).symm
    have hcard_sum : Nat.card (RecFourClasses v) = Nat.card (RecClass1 v) +
        Nat.card (RecClass2 v) + Nat.card (RecClass3 v) + Nat.card (RecClass4 v) := by
      let _ : Finite (RecClass3 v) := Finite.of_equiv T3 hbij3.symm
      let _ : Finite (RecClass4 v) := Finite.of_equiv T4 hbij4.symm
      let _ := Fintype.ofFinite (RecClass3 v); let _ := Fintype.ofFinite (RecClass4 v)
      simp only [Nat.card_eq_fintype_card, Fintype.card_sum]; ring
    rw [heq_nat, hcard_sum]; push_cast; rw [hsum3, hsum4]; simp only [pathCount_def]

end Papers.arxiv_2106_06864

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2106_06864.Defs
import Mathlib.Tactic

/-!
# Structural Decompositions and Reversal Symmetry for Glass-Plate Paths

This module formalizes Section 1 and the Section 3 reversal bijection from Chia-An Hsu,
Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun, and Yuan-Ting Huang, *"On the Refinement of Certain
Statistics on Alternating Words"* (`arXiv:2106.06864v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_06864.pathCountFrom_eq_split`: first-reflection decomposition for
  `pathCountFrom`.
* `Papers.arxiv_2106_06864.pathCountFrom_eq_two_step`: two-reflection decomposition for
  `pathCountFrom`.
* `Papers.arxiv_2106_06864.pathCount_eq_pathCount_revVec`: even-length path reversal symmetry
  `N(v) = N(revVec v)` (Section 3, p. 5).
* `Papers.arxiv_2106_06864.alternatingWordCount_eq_totalPathCount`: bijection `N_{n,m} = a^n_m`
  between alternating words and glass-plate paths for `n ≥ 2` and `m ≥ 2` (Section 1, p. 2).
* `Papers.arxiv_2106_06864.example_1_2_totalPathCount`,
  `Papers.arxiv_2106_06864.example_1_2_pathCount_211`,
  `Papers.arxiv_2106_06864.example_1_2_distinctVecCount`: verification of Section 1, Example 1.2
  (`a^3_4 = 8`, `N(2, 1, 1) = 2`, `b^3_4 = 6`).
-/

public section

namespace Papers.arxiv_2106_06864

/-! ### Alternating Word Structural Lemmas -/

lemma IsAlternatingWord.getElem_succ_lt_of_even {α : Type*} [Preorder α] {w : List α}
    (hw : IsAlternatingWord w) {k : ℕ} (hk : k + 1 < w.length) (he : Even k) :
    w[k + 1] < w[k] := by
  rw [isAlternatingWord_def] at hw
  simpa [he] using hw k hk

lemma IsAlternatingWord.lt_getElem_succ_of_odd {α : Type*} [Preorder α] {w : List α}
    (hw : IsAlternatingWord w) {k : ℕ} (hk : k + 1 < w.length) (ho : ¬ Even k) :
    w[k] < w[k + 1] := by
  rw [isAlternatingWord_def] at hw
  simpa [ho] using hw k hk

lemma isAlternatingWord_map_strictMono_iff {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : ∀ x y, f x < f y ↔ x < y) (w : List α) :
    IsAlternatingWord (w.map f) ↔ IsAlternatingWord w := by
  simp only [isAlternatingWord_def, List.length_map, List.getElem_map]
  constructor <;> intro h k hk <;> specialize h k hk <;> split_ifs at h ⊢ <;>
    first | exact (hf _ _).mp h | exact (hf _ _).mpr h

lemma isAlternatingWord_cons_map_strictAnti_iff {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : ∀ x y, f x < f y ↔ y < x) (a : α) (rest : List α) :
    IsAlternatingWord (a :: rest) ↔
      (∀ b ∈ rest.head?, b < a) ∧ IsAlternatingWord (rest.map f) := by
  cases rest with
  | nil => simp
  | cons b tail =>
    simp only [isAlternatingWord_def, List.head?_cons, Option.mem_def, Option.some.injEq]
    constructor
    · intro h
      refine ⟨fun x hx ↦ hx ▸ by simpa using h 0 (by simp), fun k hk ↦ ?_⟩
      simp only [List.length_map, List.length_cons] at hk
      have hstep := h (k + 1) (by simp; omega)
      have hpar : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
      simp only [List.getElem_map, List.getElem_cons_succ] at hstep ⊢
      split_ifs with he <;> rw [hf] <;> simpa [hpar, he] using hstep
    · rintro ⟨hba, hrest⟩ k hk
      cases k with
      | zero => simpa using hba b rfl
      | succ m =>
        simp only [List.length_cons] at hk
        have hstep := hrest m (by simp; omega)
        have hpar : Even (m + 1) ↔ ¬ Even m := Nat.even_add_one
        simp only [List.getElem_map, List.getElem_cons_succ] at hstep ⊢
        split_ifs with he
        · simpa [hpar.mp he, hf] using hstep
        · have hme : Even m := by by_contra hne; exact he (hpar.mpr hne)
          simpa [hme, hf] using hstep

@[simp]
lemma isAlternatingWord_cons_finRev_iff {n : ℕ} (a : Fin n) (rest : List (Fin n)) :
    IsAlternatingWord (a :: rest) ↔
      (∀ b ∈ rest.head?, b < a) ∧ IsAlternatingWord (rest.map Fin.rev) :=
  isAlternatingWord_cons_map_strictAnti_iff (fun _ _ ↦ Fin.rev_lt_rev) a rest

lemma isAlternatingWord_append_of_even {α : Type*} [Preorder α] {w₁ w₂ : List α}
    (he : Even w₁.length) :
    IsAlternatingWord (w₁ ++ w₂) ↔
      IsAlternatingWord w₁ ∧ IsAlternatingWord w₂ ∧
        ∀ x ∈ w₁.getLast?, ∀ y ∈ w₂.head?, x < y := by
  cases hw₁ : w₁ with
  | nil => simp
  | cons a₁ t₁ =>
    rw [← hw₁]
    have hlen₁ : 2 ≤ w₁.length := by
      rcases he with ⟨r, hr⟩; have : 0 < w₁.length := by simp [hw₁]
      omega
    cases hw₂ : w₂ with
    | nil => simp
    | cons a₂ t₂ =>
      rw [← hw₂]
      simp only [isAlternatingWord_def]
      have hpos₂ : 0 < w₂.length := by simp [hw₂]
      have hlast : w₁.getLast? = some (w₁[w₁.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem (by omega)
      have hhead : w₂.head? = some (w₂[0]'(by omega)) := by simp [hw₂]
      have hodd_pred : ¬ Even (w₁.length - 1) := by rcases he with ⟨r, hr⟩; rintro ⟨s, hs⟩; omega
      constructor
      · intro h
        refine ⟨fun k hk ↦ ?_, fun j hj ↦ ?_, fun x hx y hy ↦ ?_⟩
        · have hk' : k + 1 < (w₁ ++ w₂).length := by simp; omega
          have hstep := h k hk'
          have h0 : (w₁ ++ w₂)[k] = w₁[k] := List.getElem_append_left (by omega)
          have h1 : (w₁ ++ w₂)[k + 1] = w₁[k + 1] := List.getElem_append_left hk
          rwa [h0, h1] at hstep
        · have hj' : w₁.length + j + 1 < (w₁ ++ w₂).length := by simp; omega
          have hstep := h (w₁.length + j) hj'
          have hpar : Even (w₁.length + j) ↔ Even j := by
            rcases he with ⟨r, hr⟩
            exact ⟨fun ⟨s, hs⟩ ↦ ⟨s - r, by omega⟩, fun ⟨s, hs⟩ ↦ ⟨r + s, by omega⟩⟩
          have h0 : (w₁ ++ w₂)[w₁.length + j] = w₂[j] := by
            rw [List.getElem_append_right (by omega)]; simp
          have h1 : (w₁ ++ w₂)[w₁.length + j + 1] = w₂[j + 1] := by
            rw [List.getElem_append_right (by omega)]; congr 1; omega
          simpa [h0, h1, hpar] using hstep
        · rw [hlast, Option.mem_def, Option.some.injEq] at hx
          rw [hhead, Option.mem_def, Option.some.injEq] at hy; subst hx hy
          have hstep := h (w₁.length - 1) (by simp; omega)
          have h0 : (w₁ ++ w₂)[w₁.length - 1]'(by simp; omega) = w₁[w₁.length - 1] :=
            List.getElem_append_left (by omega)
          have h1 : (w₁ ++ w₂)[w₁.length - 1 + 1]'(by simp; omega) = w₂[0] := by
            rw [List.getElem_append_right (by omega)]; congr 1; omega
          simpa [hodd_pred, h0, h1] using hstep
      · rintro ⟨h₁, h₂, hmid⟩ k hk
        have hk_len : k + 1 < w₁.length + w₂.length := by simpa using hk
        by_cases hk₁ : k + 1 < w₁.length
        · have h0 : (w₁ ++ w₂)[k] = w₁[k] := List.getElem_append_left (by omega)
          have h1 : (w₁ ++ w₂)[k + 1] = w₁[k + 1] := List.getElem_append_left hk₁
          rw [h0, h1]; exact h₁ k hk₁
        · by_cases hk_eq : k + 1 = w₁.length
          · have hk_val : k = w₁.length - 1 := by omega
            subst hk_val
            have h0 : (w₁ ++ w₂)[w₁.length - 1] = w₁[w₁.length - 1] :=
              List.getElem_append_left (by omega)
            have h1 : (w₁ ++ w₂)[w₁.length - 1 + 1] = w₂[0] := by
              rw [List.getElem_append_right (by omega)]; congr 1; omega
            simpa [hodd_pred, h0, h1] using
              hmid (w₁[w₁.length - 1]'(by omega)) (by simp [hlast])
                (w₂[0]'(by omega)) (by simp [hhead])
          · have hge : w₁.length ≤ k := by omega
            have hstep := h₂ (k - w₁.length) (by omega)
            have hpar : Even k ↔ Even (k - w₁.length) := by
              rcases he with ⟨r, hr⟩
              exact ⟨fun ⟨s, hs⟩ ↦ ⟨s - r, by omega⟩, fun ⟨s, hs⟩ ↦ ⟨s + r, by omega⟩⟩
            have h0 : (w₁ ++ w₂)[k] = w₂[k - w₁.length] := List.getElem_append_right hge
            have h1 : (w₁ ++ w₂)[k + 1] = w₂[k - w₁.length + 1] := by
              rw [List.getElem_append_right (by omega)]; congr 1; omega
            simpa [h0, h1, hpar] using hstep

lemma isAlternatingWord_concat_iff {α : Type*} [Preorder α] (w : List α) (b : α) :
    IsAlternatingWord (w ++ [b]) ↔
      IsAlternatingWord w ∧
        ∀ a ∈ w.getLast?, if Even w.length then a < b else b < a := by
  cases hw : w with
  | nil => simp
  | cons x xs =>
    rw [← hw]
    simp only [isAlternatingWord_def]
    have hpos : 0 < w.length := by simp [hw]
    have hlast : w.getLast? = some (w[w.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem (by omega)
    have hpar_pred : Even (w.length - 1) ↔ ¬ Even w.length := by
      have h1 : w.length = (w.length - 1) + 1 := by omega
      conv_rhs => rw [h1, Nat.even_add_one]
      exact not_not.symm
    constructor
    · intro h
      refine ⟨fun k hk ↦ ?_, fun a ha ↦ ?_⟩
      · have hk' : k + 1 < (w ++ [b]).length := by simp; omega
        have hstep := h k hk'
        have h0 : (w ++ [b])[k] = w[k] := List.getElem_append_left (by omega)
        have h1 : (w ++ [b])[k + 1] = w[k + 1] := List.getElem_append_left hk
        rwa [h0, h1] at hstep
      · rw [hlast, Option.mem_def, Option.some.injEq] at ha; subst ha
        have hlen_wb : (w.length - 1) + 1 < (w ++ [b]).length := by simp; omega
        have hstep := h (w.length - 1) hlen_wb
        have h0 : (w ++ [b])[w.length - 1]'(by simp) = w[w.length - 1] :=
          List.getElem_append_left (by omega)
        have h1 : (w ++ [b])[w.length - 1 + 1]'hlen_wb = b := by
          rw [List.getElem_append_right (by omega)]; simp [Nat.sub_add_cancel hpos]
        rw [h0, h1] at hstep
        split_ifs with he <;> simpa [hpar_pred, he] using hstep
    · rintro ⟨hw_alt, hend⟩ k hk
      have hk_len : k + 1 < w.length + 1 := by simpa using hk
      by_cases hk_lt : k + 1 < w.length
      · have h0 : (w ++ [b])[k] = w[k] := List.getElem_append_left (by omega)
        have h1 : (w ++ [b])[k + 1] = w[k + 1] := List.getElem_append_left hk_lt
        rw [h0, h1]; exact hw_alt k hk_lt
      · have hk_val : k = w.length - 1 := by omega
        subst hk_val
        have h_a := hend (w[w.length - 1]'(by omega)) (by simp [hlast])
        have h0 : (w ++ [b])[w.length - 1] = w[w.length - 1] :=
          List.getElem_append_left (by omega)
        have h1 : (w ++ [b])[w.length - 1 + 1] = b := by
          rw [List.getElem_append_right (by omega)]; simp [Nat.sub_add_cancel hpos]
        rw [h0, h1]
        split_ifs with he
        · simpa [hpar_pred.mp he] using h_a
        · have hev : Even w.length := by by_contra hnot; exact he (hpar_pred.mpr hnot)
          simpa [hev] using h_a

lemma isAlternatingWord_reverse_map_strictAnti_of_even {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : ∀ x y, f x < f y ↔ y < x) {w : List α}
    (hw : IsAlternatingWord w) (he : Even w.length) :
    IsAlternatingWord (w.reverse.map f) := by
  rw [isAlternatingWord_def] at hw ⊢
  intro k hk
  have hk_len : k + 1 < w.length := by simpa using hk
  have hstep := hw (w.length - 2 - k) (by omega)
  have hpar : Even (w.length - 2 - k) ↔ Even k := by
    rcases he with ⟨r, hr⟩
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨r - 1 - s, by omega⟩, fun ⟨s, hs⟩ ↦ ⟨r - 1 - s, by omega⟩⟩
  simp only [List.getElem_map, List.getElem_reverse]
  have h1 : w[w.length - 1 - (k + 1)]'(by omega) = w[w.length - 2 - k]'(by omega) := by
    congr 1; omega
  have h2 : w[w.length - 1 - k]'(by omega) = w[w.length - 2 - k + 1]'(by omega) := by
    congr 1; omega
  split_ifs with hek <;> rw [hf, h1, h2] <;> simpa [hpar, hek] using hstep

/-! ### Glass-Plate Path Properties -/

@[simp]
lemma GlassPath.eq_empty_iff_plates_eq_nil {n : ℕ} (P : GlassPath n) :
    P = GlassPath.empty n ↔ P.plates = [] :=
  ⟨by rintro rfl; exact GlassPath.empty_plates n,
    fun h ↦ GlassPath.ext (h.trans (GlassPath.empty_plates n).symm)⟩

@[simp]
lemma GlassPath.length_eq_zero_iff {n : ℕ} (P : GlassPath n) :
    P.length = 0 ↔ P = GlassPath.empty n := by
  rw [GlassPath.length_def, List.length_eq_zero_iff, P.eq_empty_iff_plates_eq_nil]

lemma GlassPath.startsAtFirstPlate_of_two_le_length {n : ℕ} {P : GlassPath n}
    (hP : 2 ≤ P.length) : P.StartsAtFirstPlate := by
  rw [GlassPath.startsAtFirstPlate_def]
  intro x hx
  cases hw : P.plates with
  | nil => simp [GlassPath.length_def, hw] at hP
  | cons a rest =>
    cases rest with
    | nil => simp [GlassPath.length_def, hw] at hP
    | cons b tail =>
      rw [hw, List.head?_cons, Option.mem_def, Option.some.injEq] at hx; subst hx
      have h0 := P.isAlternating; rw [hw, isAlternatingWord_def] at h0
      exact Nat.lt_of_le_of_lt (Nat.zero_le b.val) (by simpa using h0 0 (by simp))

lemma GlassPath.startsAtFirstPlate_of_even_length {n : ℕ} {P : GlassPath n}
    (he : Even P.length) : P.StartsAtFirstPlate := by
  rcases Nat.eq_zero_or_pos P.length with h0 | hpos
  · rw [P.length_eq_zero_iff.mp h0]; exact GlassPath.startsAtFirstPlate_empty n
  · rcases he with ⟨r, hr⟩; exact P.startsAtFirstPlate_of_two_le_length (by omega)

lemma GlassPath.reflectionVec_nonneg {n : ℕ} (P : GlassPath n) (k : Fin n) :
    0 ≤ P.reflectionVec k := by
  rw [GlassPath.reflectionVec_apply]
  exact Int.natCast_nonneg _

private lemma sum_count_fin {n : ℕ} (w : List (Fin n)) :
    (∑ k : Fin n, w.count k) = w.length := by
  induction w with
  | nil => simp
  | cons a tail ih =>
    have hcons : ∀ k : Fin n, (a :: tail).count k = tail.count k + (if k = a then 1 else 0) := by
      intro k; by_cases hka : k = a
      · subst hka; simp
      · simp [Ne.symm hka, hka]
    simp_rw [hcons]; rw [Finset.sum_add_distrib, ih]; simp

lemma GlassPath.sum_reflectionVec {n : ℕ} (P : GlassPath n) :
    ∑ k : Fin n, P.reflectionVec k = (P.length : ℤ) := by
  simp only [GlassPath.reflectionVec_apply, GlassPath.length_def]
  exact_mod_cast sum_count_fin P.plates

@[simp]
lemma GlassPath.reflectionVec_eq_zero_iff {n : ℕ} (P : GlassPath n) :
    P.reflectionVec = 0 ↔ P = GlassPath.empty n := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact GlassPath.reflectionVec_empty n⟩
  have hsum := P.sum_reflectionVec
  rw [h] at hsum; simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
  exact P.length_eq_zero_iff.mp (by omega)

/-! ### Finiteness of Bounded-Length Words and Paths -/

private lemma finite_list_length_eq (α : Type*) [Finite α] (m : ℕ) :
    Finite {w : List α // w.length = m} := by
  refine Finite.of_injective (fun (w : {w : List α // w.length = m}) (i : Fin m) ↦
    w.1[i.val]'(by omega)) fun w₁ w₂ h ↦ Subtype.ext ?_
  exact List.ext_getElem (by omega) fun i _ _ ↦ congr_fun h ⟨i, by omega⟩

instance instFiniteAlternatingWordLength (n m : ℕ) :
    Finite {w : List (Fin n) // IsAlternatingWord w ∧ w.length = m} := by
  have _ := finite_list_length_eq (Fin n) m
  exact Finite.of_injective (fun w ↦ (⟨w.1, w.2.2⟩ : {w : List (Fin n) // w.length = m}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

instance instFiniteGlassPathLength (n m : ℕ) : Finite {P : GlassPath n // P.length = m} := by
  have _ := finite_list_length_eq (Fin n) m
  exact Finite.of_injective
    (fun P ↦ (⟨P.1.plates, P.1.length_def.symm.trans P.2⟩ : {w : List (Fin n) // w.length = m}))
    fun _ _ h ↦ Subtype.ext (GlassPath.ext (Subtype.mk.inj h))

instance instFiniteGlassPathReflectionVec {n : ℕ} (v : Fin n → ℤ) :
    Finite {P : GlassPath n // P.reflectionVec = v} :=
  Finite.of_injective
    (fun P ↦ (⟨P.1, by have h := P.1.sum_reflectionVec; rw [P.2] at h; omega⟩ :
      {P : GlassPath n // P.length = (∑ k, v k).toNat}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

instance instFiniteGlassPathCorrespondsToVec {n : ℕ} (v : Fin n → ℤ) :
    Finite {P : GlassPath n // P.CorrespondsToVec v} :=
  Finite.of_injective
    (fun P ↦ (⟨P.1, ((GlassPath.correspondsToVec_iff P.1 v).mp P.2).2⟩ :
      {P : GlassPath n // P.reflectionVec = v}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

instance instFiniteGlassPathStartsAtPlateVec {n : ℕ} (i : Fin n) (v : Fin n → ℤ) :
    Finite {P : GlassPath n // P.StartsAtPlate i ∧ P.reflectionVec = v} :=
  Finite.of_injective (fun P ↦ (⟨P.1, P.2.2⟩ : {P : GlassPath n // P.reflectionVec = v}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

instance instFiniteGlassPathTotal (n m : ℕ) :
    Finite {P : GlassPath n // P.StartsAtFirstPlate ∧ ∑ k, P.reflectionVec k = (m : ℤ)} :=
  Finite.of_injective
    (fun P ↦ (⟨P.1, by have h := P.1.sum_reflectionVec; have hm := P.2.2; omega⟩ :
      {P : GlassPath n // P.length = m}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

instance instFiniteDistinctVec (n m : ℕ) :
    Finite {v : Fin n → ℤ // (∃ P : GlassPath n, P.CorrespondsToVec v) ∧ ∑ k, v k = (m : ℤ)} := by
  refine Finite.of_injective
    (fun v (k : Fin n) ↦ (⟨(v.1 k).toNat, by
      rcases v.2.1 with ⟨P, hP⟩
      rcases (GlassPath.correspondsToVec_iff P v.1).mp hP with ⟨_, hv⟩; rw [← hv]
      have hle : P.plates.count k ≤ P.plates.length := List.count_le_length
      have hsum := P.sum_reflectionVec; have hm := v.2.2; rw [← hv] at hm
      simp only [GlassPath.reflectionVec_apply, GlassPath.length_def] at hsum hm ⊢
      omega⟩ : Fin (m + 1))) fun v₁ v₂ h ↦ Subtype.ext (funext fun k ↦ ?_)
  have h1 : 0 ≤ v₁.1 k := by
    rcases v₁.2.1 with ⟨P, hP⟩
    rcases (GlassPath.correspondsToVec_iff P v₁.1).mp hP with ⟨_, hv⟩
    rw [← hv]; exact P.reflectionVec_nonneg k
  have h2 : 0 ≤ v₂.1 k := by
    rcases v₂.2.1 with ⟨P, hP⟩
    rcases (GlassPath.correspondsToVec_iff P v₂.1).mp hP with ⟨_, hv⟩
    rw [← hv]; exact P.reflectionVec_nonneg k
  have hnat : (v₁.1 k).toNat = (v₂.1 k).toNat := congr_arg Fin.val (congr_fun h k)
  omega

/-! ### Structural Decompositions, Reversal Symmetry, and Section 1 Identities -/

lemma pathCount_eq_zero_of_neg {n : ℕ} {v : Fin n → ℤ} (hneg : ∃ k, v k < 0) :
    pathCount v = 0 := by
  rw [pathCount_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨P, hP⟩ ↦ ?_⟩)
  have hv := ((GlassPath.correspondsToVec_iff P v).mp hP).2
  rcases hneg with ⟨k, hk⟩; have hnn := P.reflectionVec_nonneg k; rw [hv] at hnn; omega

lemma pathCountFrom_eq_zero_of_neg {n : ℕ} (i : Fin n) {v : Fin n → ℤ}
    (hneg : ∃ k, v k < 0) : pathCountFrom i v = 0 := by
  rw [pathCountFrom_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨P, _, hv⟩ ↦ ?_⟩)
  rcases hneg with ⟨k, hk⟩; have hnn := P.reflectionVec_nonneg k; rw [hv] at hnn; omega

@[simp, grind =]
lemma pathCount_zero (n : ℕ) : pathCount (0 : Fin n → ℤ) = 1 := by
  rw [pathCount_def]
  have _ : Unique {P : GlassPath n // P.CorrespondsToVec 0} :=
    { default := ⟨GlassPath.empty n, (GlassPath.correspondsToVec_iff _ _).mpr
        ⟨GlassPath.startsAtFirstPlate_empty n, GlassPath.reflectionVec_empty n⟩⟩
      uniq := fun ⟨P, hP⟩ ↦ Subtype.ext
        (P.reflectionVec_eq_zero_iff.mp ((GlassPath.correspondsToVec_iff P 0).mp hP).2) }
  exact Nat.card_unique

@[simp, grind =]
lemma pathCountFrom_zero {n : ℕ} (i : Fin n) : pathCountFrom i 0 = 1 := by
  rw [pathCountFrom_def]
  have _ : Unique {P : GlassPath n // P.StartsAtPlate i ∧ P.reflectionVec = 0} :=
    { default := ⟨GlassPath.empty n, GlassPath.startsAtPlate_empty i,
        GlassPath.reflectionVec_empty n⟩
      uniq := fun ⟨P, _, hv⟩ ↦ Subtype.ext (P.reflectionVec_eq_zero_iff.mp hv) }
  exact Nat.card_unique

lemma pathCount_eq_pathCountFrom_zero {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) :
    pathCount v = pathCountFrom ⟨0, hn⟩ v := by
  simp only [pathCount_def, pathCountFrom_def, GlassPath.correspondsToVec_iff]
  exact Nat.card_congr
    { toFun := fun ⟨P, hs, hv⟩ ↦ ⟨P, (P.startsAtPlate_zero_iff hn).mpr hs, hv⟩
      invFun := fun ⟨P, hs, hv⟩ ↦ ⟨P, (P.startsAtPlate_zero_iff hn).mp hs, hv⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

lemma pathCountFrom_last {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) :
    pathCountFrom ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ v = if v = 0 then 1 else 0 := by
  split_ifs with hv
  · subst hv; exact pathCountFrom_zero _
  · rw [pathCountFrom_def]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨P, hs, hvec⟩ ↦ hv ?_⟩)
    rw [← hvec]
    cases hw : P.plates with
    | nil =>
      have hemp : P = GlassPath.empty n := P.eq_empty_iff_plates_eq_nil.mpr hw
      simp [hemp]
    | cons a rest =>
      rw [GlassPath.startsAtPlate_def] at hs
      have hlt : n - 1 < a.val := Fin.lt_def.mp (hs a (by simp [hw]))
      omega

lemma exists_correspondsToVec_iff_pathCount_pos {n : ℕ} (v : Fin n → ℤ) :
    (∃ P : GlassPath n, P.CorrespondsToVec v) ↔ 0 < pathCount v := by
  rw [pathCount_def, Nat.card_pos_iff]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨⟨⟨P, hP⟩⟩, inferInstance⟩, fun ⟨⟨⟨P, hP⟩⟩, _⟩ ↦ ⟨P, hP⟩⟩

lemma exists_correspondsToVec_iff_pathCount_ne_zero {n : ℕ} (v : Fin n → ℤ) :
    (∃ P : GlassPath n, P.CorrespondsToVec v) ↔ pathCount v ≠ 0 := by
  rw [exists_correspondsToVec_iff_pathCount_pos, Nat.pos_iff_ne_zero]

private lemma list_count_map_finRev {n : ℕ} (w : List (Fin n)) (k : Fin n) :
    (w.map Fin.rev).count k = w.count (Fin.rev k) := by
  induction w with
  | nil => simp
  | cons a tail ih =>
    by_cases h : Fin.rev a = k
    · have ha : a = Fin.rev k := by rw [← h, Fin.rev_rev]
      simp [ha, ih]
    · have ha : a ≠ Fin.rev k := fun heq ↦ h (by rw [heq, Fin.rev_rev])
      simp [h, ha, ih]

private lemma list_map_finRev_finRev {n : ℕ} (w : List (Fin n)) :
    (w.map Fin.rev).map Fin.rev = w := by
  induction w with
  | nil => rfl
  | cons a tail ih => simp [Fin.rev_rev, ih]

lemma sum_revVec {n : ℕ} (v : Fin n → ℤ) : ∑ k : Fin n, revVec v k = ∑ k : Fin n, v k := by
  simp only [revVec_apply]
  exact Equiv.sum_comp Fin.revPerm v

/-- First-reflection decomposition for `pathCountFrom`: every nonempty path starting at plate
`i` splits uniquely at its first reflection `a > i`, followed by an inverted path starting at
`Fin.rev a`. -/
theorem pathCountFrom_eq_split {n : ℕ} (i : Fin n) (v : Fin n → ℤ) :
    pathCountFrom i v =
      (if v = 0 then 1 else 0) +
        ∑ a : Fin n with i < a, pathCountFrom (Fin.rev a) (revVec (v - Pi.single a 1)) := by
  classical
  split_ifs with hv
  · subst hv; rw [pathCountFrom_zero]
    suffices hsum :
        (∑ a : Fin n with i < a,
          pathCountFrom (Fin.rev a) (revVec ((0 : Fin n → ℤ) - Pi.single a 1))) = 0 by omega
    refine Finset.sum_eq_zero fun a _ ↦
      pathCountFrom_eq_zero_of_neg (Fin.rev a) ⟨Fin.rev a, by simp⟩
  · rw [zero_add, pathCountFrom_def]
    let TailType (a : {a : Fin n // i < a}) :=
      {Q : GlassPath n //
        Q.StartsAtPlate (Fin.rev a.1) ∧ Q.reflectionVec = revVec (v - Pi.single a.1 1)}
    have e : {P : GlassPath n // P.StartsAtPlate i ∧ P.reflectionVec = v} ≃
        Σ a : {a : Fin n // i < a}, TailType a :=
      { toFun := fun ⟨P, hs, hvec⟩ ↦
          have hne : P.plates ≠ [] := fun hnil ↦ hv <|
            hvec ▸ P.reflectionVec_eq_zero_iff.mpr (P.eq_empty_iff_plates_eq_nil.mpr hnil)
          let a := P.plates.head hne; let rest := P.plates.tail
          have hcons : a :: rest = P.plates := List.cons_head_tail hne
          have ha : i < a := (GlassPath.startsAtPlate_def i P).mp hs a (by rw [← hcons]; simp)
          have halt := (isAlternatingWord_cons_finRev_iff a rest).mp (hcons.symm ▸ P.isAlternating)
          ⟨⟨a, ha⟩, ⟨⟨rest.map Fin.rev, halt.2⟩,
            (GlassPath.startsAtPlate_def (Fin.rev a) _).mpr fun y hy ↦ by
              cases hrh : rest.head? with
              | none => simp [hrh] at hy
              | some b =>
                simp only [List.head?_map, hrh, Option.map_some, Option.mem_def,
                  Option.some.injEq] at hy; subst hy
                exact Fin.rev_lt_rev.mpr (halt.1 b (by simp [hrh])),
            by
              ext k
              simp only [GlassPath.reflectionVec_apply, list_count_map_finRev, revVec_apply,
                Pi.sub_apply]
              rw [← hvec, GlassPath.reflectionVec_apply, ← hcons]
              by_cases hka : Fin.rev k = a
              · rw [hka]; simp
              · simp [hka, Ne.symm hka]⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨Q, hQs, hQv⟩⟩ ↦
          have halt : IsAlternatingWord (a :: Q.plates.map Fin.rev) := by
            rw [isAlternatingWord_cons_finRev_iff, list_map_finRev_finRev]
            refine ⟨fun b hb ↦ ?_, Q.isAlternating⟩
            cases hQh : Q.plates.head? with
            | none => simp [hQh] at hb
            | some c =>
              simp only [List.head?_map, hQh, Option.map_some, Option.mem_def,
                Option.some.injEq] at hb; subst hb
              exact Fin.rev_lt_rev.mp
                (by
                  simpa using
                    (GlassPath.startsAtPlate_def (Fin.rev a) Q).mp hQs c (by simp [hQh]))
          ⟨⟨a :: Q.plates.map Fin.rev, halt⟩, by simp [ha], by
            ext k; simp only [GlassPath.reflectionVec_apply, List.count_cons, list_count_map_finRev]
            have hQk := congr_fun hQv (Fin.rev k)
            simp only [GlassPath.reflectionVec_apply, revVec_apply, Fin.rev_rev, Pi.sub_apply]
              at hQk
            by_cases hka : k = a
            · subst hka; simp [hQk]
            · simp [beq_false_of_ne (Ne.symm hka), hQk, hka]⟩
        left_inv := fun ⟨P, _, hvec⟩ ↦ Subtype.ext <| GlassPath.ext <| by
          have hne : P.plates ≠ [] := fun hnil ↦ hv <|
            hvec ▸ P.reflectionVec_eq_zero_iff.mpr (P.eq_empty_iff_plates_eq_nil.mpr hnil)
          change P.plates.head hne :: (P.plates.tail.map Fin.rev).map Fin.rev = P.plates
          rw [list_map_finRev_finRev]; exact List.cons_head_tail hne
        right_inv := fun ⟨⟨a, ha⟩, ⟨Q, hQs, hQv⟩⟩ ↦
          Sigma.ext rfl <| heq_of_eq <| Subtype.ext <| GlassPath.ext <|
            list_map_finRev_finRev Q.plates }
    rw [Nat.card_congr e]
    let _ := Fintype.ofFinite {a : Fin n // i < a}
    let _ (a : {a : Fin n // i < a}) := Fintype.ofFinite (TailType a)
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hcard : ∀ a : {a : Fin n // i < a},
        Fintype.card (TailType a) =
          pathCountFrom (Fin.rev a.1) (revVec (v - Pi.single a.1 1)) :=
      fun _ ↦ by rw [pathCountFrom_def, Nat.card_eq_fintype_card]
    simp_rw [hcard]; symm
    exact Finset.sum_subtype (Finset.univ.filter (fun a : Fin n ↦ i < a)) (fun _ ↦ by simp) _

/-- Two-reflection decomposition for `pathCountFrom`: classifying paths starting at plate `i` into
the empty path, singleton paths `[j]` (`i < j`), and paths whose first two reflections `b > i` and
`a < b` leave a tail starting at plate `a`. -/
theorem pathCountFrom_eq_two_step {n : ℕ} (i : Fin n) (v : Fin n → ℤ) :
    pathCountFrom i v =
      (if v = 0 then 1 else 0) +
        (∑ j : Fin n with i < j, if v = Pi.single j 1 then 1 else 0) +
        ∑ b : Fin n with i < b, ∑ a : Fin n with a < b,
          pathCountFrom a (v - Pi.single b 1 - Pi.single a 1) := by
  rw [pathCountFrom_eq_split i v]
  have hinner : ∀ b : Fin n,
      pathCountFrom (Fin.rev b) (revVec (v - Pi.single b 1)) =
        (if v = Pi.single b 1 then 1 else 0) +
          ∑ a : Fin n with a < b, pathCountFrom a (v - Pi.single b 1 - Pi.single a 1) := by
    intro b; rw [pathCountFrom_eq_split (Fin.rev b)]; congr 1
    · have hzero : revVec (v - Pi.single b 1) = 0 ↔ v = Pi.single b 1 := by
        refine ⟨fun h ↦ funext fun k ↦ ?_, by rintro rfl; ext k; simp⟩
        have hk := congr_fun h (Fin.rev k)
        simp only [revVec_apply, Fin.rev_rev, Pi.sub_apply, Pi.zero_apply] at hk; omega
      exact if_congr hzero rfl rfl
    · refine Finset.sum_bij (fun c _ ↦ Fin.rev c) ?_ ?_ ?_ ?_
      · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact Fin.rev_lt_rev.mp (by simpa using hc)
      · intro c₁ _ c₂ _ h; exact Fin.rev_inj.mp h
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ⟨Fin.rev a, by simpa using Fin.rev_lt_rev.mpr ha, Fin.rev_rev a⟩
      · intro c _; congr 1; ext k; simp only [revVec_apply, Fin.rev_rev, Pi.sub_apply]
        by_cases hkc : k = Fin.rev c
        · subst hkc; simp
        · have hne : Fin.rev k ≠ c := fun h ↦ hkc (by rw [← h, Fin.rev_rev])
          simp [hkc, hne]
  simp_rw [hinner]; rw [Finset.sum_add_distrib, add_assoc]

private def revEvenPath {n : ℕ} (P : GlassPath n) (he : Even P.length) : GlassPath n :=
  ⟨P.plates.reverse.map Fin.rev,
    isAlternatingWord_reverse_map_strictAnti_of_even (fun _ _ ↦ Fin.rev_lt_rev)
      P.isAlternating (P.length_def ▸ he)⟩

private lemma revEvenPath_length {n : ℕ} (P : GlassPath n) (he : Even P.length) :
    (revEvenPath P he).length = P.length := by simp [revEvenPath, GlassPath.length_def]

private lemma revEvenPath_reflectionVec {n : ℕ} (P : GlassPath n) (he : Even P.length) :
    (revEvenPath P he).reflectionVec = revVec P.reflectionVec := by
  ext k; simp [revEvenPath, list_count_map_finRev]

private lemma revEvenPath_inv {n : ℕ} (P : GlassPath n) (he : Even P.length) :
    revEvenPath (revEvenPath P he) (by rwa [revEvenPath_length]) = P := by
  apply GlassPath.ext; simp only [revEvenPath, List.map_reverse, List.reverse_reverse]
  exact list_map_finRev_finRev P.plates

/-- Even-length path reversal bijection: when `∑ k, v k` is even, reversing and inverting every
plate establishes a bijection between paths corresponding to `v` and paths corresponding to
`revVec v`. -/
theorem pathCount_eq_pathCount_revVec {n : ℕ} {v : Fin n → ℤ}
    (he : Even (∑ k : Fin n, v k)) : pathCount v = pathCount (revVec v) := by
  by_cases hneg : ∃ k, v k < 0
  · rcases hneg with ⟨k, hk⟩
    rw [pathCount_eq_zero_of_neg ⟨k, hk⟩,
      pathCount_eq_zero_of_neg ⟨Fin.rev k, by simpa using hk⟩]
  · simp only [pathCount_def, GlassPath.correspondsToVec_iff]
    have hlen_even : ∀ P : GlassPath n, P.reflectionVec = v → Even P.length := fun P hv ↦ by
      have hsum : (P.length : ℤ) = ∑ k, v k := by rw [← P.sum_reflectionVec, hv]
      have he' : Even (P.length : ℤ) := hsum.symm ▸ he; simpa using he'
    have hlen_even' : ∀ P : GlassPath n, P.reflectionVec = revVec v → Even P.length :=
      fun P hv ↦ by
        have hsum : (P.length : ℤ) = ∑ k, v k := by rw [← P.sum_reflectionVec, hv, sum_revVec]
        have he' : Even (P.length : ℤ) := hsum.symm ▸ he; simpa using he'
    exact Nat.card_congr
      { toFun := fun ⟨P, _, hv⟩ ↦
          ⟨revEvenPath P (hlen_even P hv),
            GlassPath.startsAtFirstPlate_of_even_length
              (by rw [revEvenPath_length]; exact hlen_even P hv),
            by rw [revEvenPath_reflectionVec, hv]⟩
        invFun := fun ⟨Q, _, hQ⟩ ↦
          ⟨revEvenPath Q (hlen_even' Q hQ),
            GlassPath.startsAtFirstPlate_of_even_length
              (by rw [revEvenPath_length]; exact hlen_even' Q hQ),
            by rw [revEvenPath_reflectionVec, hQ, revVec_revVec]⟩
        left_inv := fun ⟨P, _, hv⟩ ↦ Subtype.ext (revEvenPath_inv P (hlen_even P hv))
        right_inv := fun ⟨Q, _, hQ⟩ ↦ Subtype.ext (revEvenPath_inv Q (hlen_even' Q hQ)) }

/-- Alternating words of length `m ≥ 2` over `Fin n` (`n ≥ 2`) are in bijection with glass-plate
paths of length `m` starting at the first plate. -/
theorem alternatingWordCount_eq_totalPathCount {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    alternatingWordCount n m = totalPathCount n m := by
  rw [alternatingWordCount_def, totalPathCount_def]
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  exact Nat.card_congr
    { toFun := fun ⟨w, hw, hlen⟩ ↦
        let P : GlassPath n := ⟨w, hw⟩
        have hP2 : 2 ≤ P.length := by simp [P, hlen, hm]
        have hs0 : P.StartsAtPlate ⟨0, hn0⟩ :=
          (P.startsAtPlate_zero_iff hn0).mpr (P.startsAtFirstPlate_of_two_le_length hP2)
        ⟨P, (P.startsAtPlate_zero_iff hn0).mp hs0, by
          have hp := P.sum_reflectionVec; simpa [P, GlassPath.length_def, hlen] using hp⟩
      invFun := fun ⟨P, _, hsum⟩ ↦
        ⟨P.plates, P.isAlternating, by
          have hp := P.sum_reflectionVec; rw [GlassPath.length_def] at hp; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨P, _, _⟩ ↦ Subtype.ext (GlassPath.ext rfl) }

/-! ### Computable Enumeration and Section 1 Concrete Examples -/

private def altWordsList (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | m + 1 =>
    (altWordsList n m).flatMap fun w ↦
      ((List.finRange n).filter fun b ↦
        match w.getLast? with
        | none => true
        | some a => if m % 2 == 0 then decide (a < b) else decide (b < a)).map
        fun b ↦ w ++ [b]

private lemma nodup_altWordsList (n : ℕ) : ∀ m : ℕ, (altWordsList n m).Nodup
  | 0 => by simp [altWordsList]
  | m + 1 => by
    rw [altWordsList, List.nodup_flatMap]
    refine ⟨fun w _ ↦ List.Nodup.map (fun _ _ h ↦ (List.append_singleton_inj.mp h).2)
      ((List.nodup_finRange n).filter _), ?_⟩
    refine (nodup_altWordsList n m).pairwise_of_forall_ne fun w₁ _ w₂ _ hne x hx₁ hx₂ ↦ ?_
    rcases List.mem_map.mp hx₁ with ⟨b₁, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨b₂, _, heq⟩
    have h1 := congr_arg List.length heq
    simp only [List.length_append, List.length_singleton] at h1
    exact hne (List.append_inj_left heq.symm (by omega))

private lemma mem_altWordsList_iff (n : ℕ) :
    ∀ (m : ℕ) (w : List (Fin n)),
      w ∈ altWordsList n m ↔ IsAlternatingWord w ∧ w.length = m
  | 0, w => by
    simp only [altWordsList, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; simp, fun ⟨_, hw⟩ ↦ hw⟩
  | m + 1, w => by
    rw [altWordsList, List.mem_flatMap]
    constructor
    · rintro ⟨w', hw', hw_mem⟩
      rcases List.mem_map.mp hw_mem with ⟨b, hb_filt, rfl⟩
      rw [List.mem_filter] at hb_filt
      rcases (mem_altWordsList_iff n m w').mp hw' with ⟨hw'_alt, hw'_len⟩
      refine ⟨(isAlternatingWord_concat_iff w' b).mpr ⟨hw'_alt, fun a ha ↦ ?_⟩, by simp [hw'_len]⟩
      have hguard := hb_filt.2; rw [ha, ← hw'_len] at hguard
      split_ifs with he
      · simpa [Nat.even_iff.mp he] using hguard
      · have hmod : w'.length % 2 ≠ 0 := fun h0 ↦ he (Nat.even_iff.mpr h0)
        simpa [hmod] using hguard
    · rintro ⟨hw_alt, hw_len⟩
      have hne : w ≠ [] := fun h ↦ by simp [h] at hw_len
      let w' := w.dropLast; let b := w.getLast hne
      have hw_eq : w' ++ [b] = w := List.dropLast_append_getLast hne
      have hw'_len : w'.length = m := by
        have hl := congr_arg List.length hw_eq
        simp only [List.length_append, List.length_singleton, hw_len] at hl; omega
      rcases (isAlternatingWord_concat_iff w' b).mp (hw_eq.symm ▸ hw_alt) with ⟨hw'_alt, hend⟩
      refine ⟨w', (mem_altWordsList_iff n m w').mpr ⟨hw'_alt, hw'_len⟩,
        List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, ?_⟩, hw_eq⟩⟩
      cases hlast : w'.getLast? with
      | none => rfl
      | some a =>
        have ha := hend a (by simp [hlast]); rw [hw'_len] at ha
        by_cases he : Even m
        · simpa [he, Nat.even_iff.mp he] using ha
        · have hmod : m % 2 ≠ 0 := fun h0 ↦ he (Nat.even_iff.mpr h0)
          simpa [he, hmod] using ha

private def altWordsFinset (n m : ℕ) : Finset (List (Fin n)) :=
  ⟨altWordsList n m, nodup_altWordsList n m⟩

private lemma mem_altWordsFinset_iff (n m : ℕ) (w : List (Fin n)) :
    w ∈ altWordsFinset n m ↔ IsAlternatingWord w ∧ w.length = m :=
  mem_altWordsList_iff n m w

private lemma alternatingWordCount_eq_card (n m : ℕ) :
    alternatingWordCount n m = (altWordsFinset n m).card := by
  rw [alternatingWordCount_def]
  have e := Equiv.subtypeEquivRight fun w ↦ (mem_altWordsFinset_iff n m w).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Within `3` glass plates, there are `8` paths starting at the first plate with `4`
reflections. -/
theorem example_1_2_totalPathCount : totalPathCount 3 4 = 8 := by
  rw [← alternatingWordCount_eq_totalPathCount (by decide) (by decide),
    alternatingWordCount_eq_card]
  decide

/-- Within `3` glass plates, the reflection vector `(2, 1, 1)` is realized by exactly `2` paths
starting at the first plate (`[1, 0, 2, 0]` and `[2, 0, 1, 0]` in `0`-indexed plates). -/
theorem example_1_2_pathCount_211 : pathCount (![2, 1, 1] : Fin 3 → ℤ) = 2 := by
  let S : Finset (List (Fin 3)) :=
    (altWordsFinset 3 4).filter fun w ↦
      decide ((∀ x ∈ w.head?, 0 < x.val) ∧
        (fun k : Fin 3 ↦ (w.count k : ℤ)) = (![2, 1, 1] : Fin 3 → ℤ))
  have hcard : pathCount (![2, 1, 1] : Fin 3 → ℤ) = S.card := by
    simp only [pathCount_def, GlassPath.correspondsToVec_iff, GlassPath.startsAtFirstPlate_def,
      GlassPath.reflectionVec_def]
    have e :
        {P : GlassPath 3 //
          (∀ x ∈ P.plates.head?, 0 < x.val) ∧
            (fun k ↦ (P.plates.count k : ℤ)) = (![2, 1, 1] : Fin 3 → ℤ)} ≃
        {w : List (Fin 3) // w ∈ S} :=
      { toFun := fun ⟨P, hs, hv⟩ ↦
          ⟨P.plates, Finset.mem_filter.mpr
            ⟨(mem_altWordsFinset_iff 3 4 P.plates).mpr ⟨P.isAlternating, by
              have hsum := P.sum_reflectionVec
              rw [GlassPath.reflectionVec_def, hv, Fin.sum_univ_three] at hsum
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                GlassPath.length_def] at hsum; omega⟩,
            decide_eq_true ⟨hs, hv⟩⟩⟩
        invFun := fun ⟨w, hw⟩ ↦
          let hmem := Finset.mem_filter.mp hw
          let halt := (mem_altWordsFinset_iff 3 4 w).mp hmem.1
          let hdec := of_decide_eq_true hmem.2
          ⟨⟨w, halt.1⟩, hdec.1, hdec.2⟩
        left_inv := fun ⟨P, _, _⟩ ↦ Subtype.ext (GlassPath.ext rfl)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard]; decide

/-- Within `3` glass plates, the `8` paths of length `4` starting at the first plate determine `6`
distinct reflection vectors. -/
theorem example_1_2_distinctVecCount : distinctVecCount 3 4 = 6 := by
  let V : Finset (Fin 3 → ℤ) :=
    ((altWordsFinset 3 4).filter fun w ↦ decide (∀ x ∈ w.head?, 0 < x.val)).image
      fun w (k : Fin 3) ↦ (w.count k : ℤ)
  have hcard : distinctVecCount 3 4 = V.card := by
    simp only [distinctVecCount_def, GlassPath.correspondsToVec_iff,
      GlassPath.startsAtFirstPlate_def, GlassPath.reflectionVec_def]
    have e :
        {v : Fin 3 → ℤ //
          (∃ P : GlassPath 3,
            (∀ x ∈ P.plates.head?, 0 < x.val) ∧ (fun k ↦ (P.plates.count k : ℤ)) = v) ∧
            ∑ k, v k = ((4 : ℕ) : ℤ)} ≃
        {v : Fin 3 → ℤ // v ∈ V} :=
      Equiv.subtypeEquivRight fun v ↦ by
        simp only [V, Finset.mem_image, Finset.mem_filter, mem_altWordsFinset_iff,
          decide_eq_true_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨P, hs, rfl⟩, hsum⟩
          rw [← GlassPath.reflectionVec_def, P.sum_reflectionVec, GlassPath.length_def] at hsum
          exact ⟨P.plates, ⟨⟨P.isAlternating, by omega⟩, hs⟩, rfl⟩
        · rintro ⟨w, ⟨⟨hw, hlen⟩, hs⟩, rfl⟩
          let P : GlassPath 3 := ⟨w, hw⟩
          have hp := P.sum_reflectionVec
          exact ⟨⟨P, hs, rfl⟩, by simpa [P, GlassPath.length_def, hlen] using hp⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard]; decide

end Papers.arxiv_2106_06864

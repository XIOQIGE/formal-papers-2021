module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Acute Tours in the Plane",
   arXiv:2112.00064, https://arxiv.org/abs/2112.00064. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00064.Defs
public import Papers.arxiv_2112_00064.EquitablePartition
public import Papers.arxiv_2112_00064.Quadruples

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating Paths, Quadrant Symmetries, and Case 1 (`arXiv:2112.00064`, Section 3.2)

This module formalizes the alternating opposite-quadrant path helpers, balanced quadrant
partition symmetry transfers (`rot90`, `reflectX`, `reflectY`), and **Case 1**
(`main.tex:256-259`) of Ahmad Biniaz, *Acute Tours in the Plane* (`arXiv:2112.00064`).

## Main definitions

* `Papers.arxiv_2112_00064.interleave`
* `Papers.arxiv_2112_00064.interleaveCounted`
* `Papers.arxiv_2112_00064.IsBalancedQuadrantPartition`
* `Papers.arxiv_2112_00064.case1TourList`
* `Papers.arxiv_2112_00064.buildCase1Counted`

## Main results

* `Papers.arxiv_2112_00064.interleaveCounted_eq`
* `Papers.arxiv_2112_00064.case1TourList_isAcute`
* `Papers.arxiv_2112_00064.acuteTour_case1`

## References

* Ahmad Biniaz, *Acute Tours in the Plane*, `arXiv:2112.00064` (2021), Section 3.2 (Case 1).
-/

public section

namespace Papers.arxiv_2112_00064

open scoped EuclideanGeometry RealInnerProductSpace

/-! ### Alternating opposite-quadrant interleaving -/

/-- Interleave two lists alternately, starting from the first list:
`interleave [a₀, a₁, …] [b₀, b₁, …] = [a₀, b₀, a₁, b₁, …]`. -/
def interleave {α : Type*} : List α → List α → List α
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => a :: b :: interleave as bs

/-- Step-counted version of `interleave`, returning `(interleave as bs, steps)` where `steps`
counts each emitted list element (`as.length + bs.length`). -/
def interleaveCounted {α : Type*} : List α → List α → List α × ℕ
  | [], bs => (bs, bs.length)
  | a :: as, [] => (a :: as, as.length + 1)
  | a :: as, b :: bs =>
    let res := interleaveCounted as bs
    (a :: b :: res.1, res.2 + 2)

/-- `interleaveCounted` computes `interleave` in `as.length + bs.length` steps. -/
theorem interleaveCounted_eq {α : Type*} :
    ∀ (as bs : List α), interleaveCounted as bs = (interleave as bs, as.length + bs.length)
  | [], bs => by simp [interleaveCounted, interleave]
  | a :: as, [] => by simp [interleaveCounted, interleave]
  | a :: as, b :: bs => by
    simp only [interleaveCounted, interleave, interleaveCounted_eq as bs, List.length_cons]
    ext
    · rfl
    · omega

/-- Length of an interleaved list. -/
theorem interleave_length {α : Type*} :
    ∀ (as bs : List α), (interleave as bs).length = as.length + bs.length
  | [], bs => by simp [interleave]
  | a :: as, [] => by simp [interleave]
  | a :: as, b :: bs => by
    simp only [interleave, List.length_cons, interleave_length as bs]; omega

/-- Membership characterization for `interleave`. -/
theorem mem_interleave {α : Type*} :
    ∀ {as bs : List α} {x : α}, x ∈ interleave as bs ↔ x ∈ as ∨ x ∈ bs
  | [], bs, x => by simp [interleave]
  | a :: as, [], x => by simp [interleave]
  | a :: as, b :: bs, x => by
    simp only [interleave, List.mem_cons, mem_interleave (as := as) (bs := bs)]
    tauto

/-- Interleaving two disjoint duplicate-free lists produces a duplicate-free list. -/
theorem interleave_nodup {α : Type*} :
    ∀ {as bs : List α}, as.Nodup → bs.Nodup → (∀ x, x ∈ as → x ∉ bs) →
      (interleave as bs).Nodup
  | [], bs, _, hb, _ => by simpa [interleave] using hb
  | a :: as, [], ha, _, _ => by simpa [interleave] using ha
  | a :: as, b :: bs, ha, hb, hdisj => by
    rw [List.nodup_cons] at ha hb
    rw [interleave, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, interleave_nodup ha.2 hb.2 (fun x hx hxb ↦
      hdisj x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b hxb))⟩
    · intro hmem
      simp only [List.mem_cons, mem_interleave] at hmem
      rcases hmem with rfl | h1 | h2
      · exact hdisj a (List.mem_cons_self ..) (List.mem_cons_self ..)
      · exact ha.1 h1
      · exact hdisj a (List.mem_cons_self ..) (List.mem_cons_of_mem b h2)
    · intro hmem
      rw [mem_interleave] at hmem
      rcases hmem with h1 | h2
      · exact hdisj b (List.mem_cons_of_mem a h1) (List.mem_cons_self ..)
      · exact hb.1 h2

theorem interleave_getElem_mem {α : Type*} :
    ∀ (as bs : List α), (as.length = bs.length ∨ as.length = bs.length + 1) →
      ∀ (k : ℕ) (hk : k < (interleave as bs).length),
        (k % 2 = 0 → (interleave as bs)[k] ∈ as) ∧
        (k % 2 = 1 → (interleave as bs)[k] ∈ bs)
  | [], [], _, k, hk => by simp [interleave] at hk
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | [a], [], _, k, hk => by
    have hk0 : k = 0 := by simp [interleave] at hk; omega
    subst hk0
    exact ⟨fun _ ↦ by simp [interleave], fun h ↦ by omega⟩
  | _ :: _ :: _, [], hlen, _, _ => by simp at hlen
  | a :: as, b :: bs, hlen, k, hk => by
    have hlen' : as.length = bs.length ∨ as.length = bs.length + 1 := by
      simp only [List.length_cons] at hlen; omega
    match k with
    | 0 => exact ⟨fun _ ↦ by simp [interleave], fun h ↦ by omega⟩
    | 1 => exact ⟨fun h ↦ by omega, fun _ ↦ by simp [interleave]⟩
    | k + 2 =>
      have hk' : k < (interleave as bs).length := by
        simp only [interleave, List.length_cons] at hk; omega
      have ih := interleave_getElem_mem as bs hlen' k hk'
      exact ⟨fun h ↦ List.mem_cons_of_mem a (ih.1 (by omega)),
        fun h ↦ List.mem_cons_of_mem b (ih.2 (by omega))⟩

/-! ### Balanced quadrant partition predicate and symmetry transfers -/

/-- A four-way partition of `S` into opposite closed-quadrant pairs of equal cardinalities, each
at least `k`. Unlike `IsStdEquitablePartition`, this predicate is invariant under `rot90`,
`reflectX`, and `reflectY`. -/
def IsBalancedQuadrantPartition (S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Prop :=
  Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
  Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄ ∧
  S₁ ∪ S₂ ∪ S₃ ∪ S₄ = S ∧
  S₁.card = S₃.card ∧ S₂.card = S₄.card ∧
  k ≤ S₁.card ∧ k ≤ S₂.card ∧
  (S₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ stdQuadrant 0 ∧
  (S₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ stdQuadrant 1 ∧
  (S₃ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ stdQuadrant 2 ∧
  (S₄ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ stdQuadrant 3

/-- Characterization of `IsBalancedQuadrantPartition`. -/
theorem isBalancedQuadrantPartition_iff (S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) :
    IsBalancedQuadrantPartition S S₁ S₂ S₃ S₄ k ↔
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
      Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄ ∧
      S₁ ∪ S₂ ∪ S₃ ∪ S₄ = S ∧
      S₁.card = S₃.card ∧ S₂.card = S₄.card ∧
      k ≤ S₁.card ∧ k ≤ S₂.card ∧
      (S₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ stdQuadrant 0 ∧
      (S₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ stdQuadrant 1 ∧
      (S₃ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ stdQuadrant 2 ∧
      (S₄ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ stdQuadrant 3 := by
  rfl

/-- Every standard equitable partition on `n ≥ 20` points is a balanced quadrant partition with
at least `5` points per quadrant (`main.tex:239`). -/
theorem isBalancedQuadrantPartition_five_of_std {S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsStdEquitablePartition S S₁ S₂ S₃ S₄) (h20 : 20 ≤ S.card) :
    IsBalancedQuadrantPartition S S₁ S₂ S₃ S₄ 5 := by
  rcases (isStdEquitablePartition_iff _ _ _ _ _).mp hpart with
    ⟨h12, h13, h14, h23, h24, h34, hunion, hc1, hc3, hc2, hc4, hq1, hq2, hq3, hq4⟩
  exact (isBalancedQuadrantPartition_iff _ _ _ _ _ _).mpr
    ⟨h12, h13, h14, h23, h24, h34, hunion, by omega, by omega, by omega, by omega,
      hq1, hq2, hq3, hq4⟩

private lemma disjoint_image_of_equiv {f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} (h : Disjoint A B) :
    Disjoint (A.image f) (B.image f) := by
  rw [Finset.disjoint_left]
  intro z hzA hzB
  rcases Finset.mem_image.mp hzA with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hzB with ⟨b, hb, hba⟩
  exact Finset.disjoint_left.mp h ha ((f.injective hba) ▸ hb)

theorem reflectX_mem_stdQuadrant_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 3) : reflectX p ∈ stdQuadrant 0 := by
  rw [mem_stdQuadrant_three] at hp
  exact (mem_stdQuadrant_zero).mpr ⟨by simp [hp.1], by simp [hp.2]⟩

theorem reflectX_mem_stdQuadrant_one {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 2) : reflectX p ∈ stdQuadrant 1 := by
  rw [mem_stdQuadrant_two] at hp
  exact (mem_stdQuadrant_one).mpr ⟨by simp [hp.1], by simp [hp.2]⟩

theorem reflectX_mem_stdQuadrant_two {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 1) : reflectX p ∈ stdQuadrant 2 := by
  rw [mem_stdQuadrant_one] at hp
  exact (mem_stdQuadrant_two).mpr ⟨by simp [hp.1], by simp [hp.2]⟩

theorem reflectX_mem_stdQuadrant_three {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 0) : reflectX p ∈ stdQuadrant 3 := by
  rw [mem_stdQuadrant_zero] at hp
  exact (mem_stdQuadrant_three).mpr ⟨by simp [hp.1], by simp [hp.2]⟩

theorem reflectY_mem_stdQuadrant_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 1) : reflectY p ∈ stdQuadrant 0 := by
  rw [mem_stdQuadrant_one] at hp
  exact (mem_stdQuadrant_zero).mpr ⟨by simp [hp.1], by simp [hp.2]⟩

theorem reflectY_mem_stdQuadrant_one {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 0) : reflectY p ∈ stdQuadrant 1 := by
  rw [mem_stdQuadrant_zero] at hp
  exact (mem_stdQuadrant_one).mpr ⟨by simp [hp.1], by simp [hp.2]⟩

theorem reflectY_mem_stdQuadrant_two {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 3) : reflectY p ∈ stdQuadrant 2 := by
  rw [mem_stdQuadrant_three] at hp
  exact (mem_stdQuadrant_two).mpr ⟨by simp [hp.1], by simp [hp.2]⟩

theorem reflectY_mem_stdQuadrant_three {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdQuadrant 2) : reflectY p ∈ stdQuadrant 3 := by
  rw [mem_stdQuadrant_two] at hp
  exact (mem_stdQuadrant_three).mpr ⟨by simp [hp.1], by simp [hp.2]⟩

private lemma isBalancedQuadrantPartition_of_equiv
    {S T₁ T₂ T₃ T₄ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h12 : Disjoint T₁ T₂) (h13 : Disjoint T₁ T₃) (h14 : Disjoint T₁ T₄)
    (h23 : Disjoint T₂ T₃) (h24 : Disjoint T₂ T₄) (h34 : Disjoint T₃ T₄)
    (hunion : T₁ ∪ T₂ ∪ T₃ ∪ T₄ = S)
    (hc13 : T₁.card = T₃.card) (hc24 : T₂.card = T₄.card)
    (hk1 : k ≤ T₁.card) (hk2 : k ≤ T₂.card)
    (hq1 : ∀ p ∈ T₁, φ p ∈ stdQuadrant 0) (hq2 : ∀ p ∈ T₂, φ p ∈ stdQuadrant 1)
    (hq3 : ∀ p ∈ T₃, φ p ∈ stdQuadrant 2) (hq4 : ∀ p ∈ T₄, φ p ∈ stdQuadrant 3) :
    IsBalancedQuadrantPartition (S.image φ)
      (T₁.image φ) (T₂.image φ) (T₃.image φ) (T₄.image φ) k := by
  have hinj := φ.injective
  refine (isBalancedQuadrantPartition_iff _ _ _ _ _ _).mpr
    ⟨disjoint_image_of_equiv h12, disjoint_image_of_equiv h13,
      disjoint_image_of_equiv h14, disjoint_image_of_equiv h23,
      disjoint_image_of_equiv h24, disjoint_image_of_equiv h34, ?_,
      by rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj, hc13],
      by rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj, hc24],
      by rw [Finset.card_image_of_injective _ hinj]; exact hk1,
      by rw [Finset.card_image_of_injective _ hinj]; exact hk2,
      ?_, ?_, ?_, ?_⟩
  · rw [← Finset.image_union, ← Finset.image_union, ← Finset.image_union, hunion]
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact hq1 p hp
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact hq2 p hp
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact hq3 p hp
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact hq4 p hp

theorem isBalancedQuadrantPartition_rot90
    {S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (h : IsBalancedQuadrantPartition S S₁ S₂ S₃ S₄ k) :
    IsBalancedQuadrantPartition (S.image rot90)
      (S₄.image rot90) (S₁.image rot90) (S₂.image rot90) (S₃.image rot90) k := by
  rcases (isBalancedQuadrantPartition_iff _ _ _ _ _ _).mp h with
    ⟨h12, h13, h14, h23, h24, h34, hunion, hc13, hc24, hk1, hk2, hq1, hq2, hq3, hq4⟩
  refine isBalancedQuadrantPartition_of_equiv rot90 h14.symm h24.symm h34.symm h12 h13 h23
    (by rw [← hunion]; ext x; simp only [Finset.mem_union]; tauto)
    hc24.symm hc13 (by omega) hk1
    (fun _ hp ↦ rot90_mem_stdQuadrant_zero (hq4 hp))
    (fun _ hp ↦ rot90_mem_stdQuadrant_one (hq1 hp))
    (fun _ hp ↦ rot90_mem_stdQuadrant_two (hq2 hp))
    (fun _ hp ↦ rot90_mem_stdQuadrant_three (hq3 hp))

theorem isBalancedQuadrantPartition_reflectX
    {S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (h : IsBalancedQuadrantPartition S S₁ S₂ S₃ S₄ k) :
    IsBalancedQuadrantPartition (S.image reflectX)
      (S₄.image reflectX) (S₃.image reflectX) (S₂.image reflectX) (S₁.image reflectX) k := by
  rcases (isBalancedQuadrantPartition_iff _ _ _ _ _ _).mp h with
    ⟨h12, h13, h14, h23, h24, h34, hunion, hc13, hc24, hk1, hk2, hq1, hq2, hq3, hq4⟩
  refine isBalancedQuadrantPartition_of_equiv reflectX h34.symm h24.symm h14.symm
    h23.symm h13.symm h12.symm
    (by rw [← hunion]; ext x; simp only [Finset.mem_union]; tauto)
    hc24.symm hc13.symm (by omega) (by omega)
    (fun _ hp ↦ reflectX_mem_stdQuadrant_zero (hq4 hp))
    (fun _ hp ↦ reflectX_mem_stdQuadrant_one (hq3 hp))
    (fun _ hp ↦ reflectX_mem_stdQuadrant_two (hq2 hp))
    (fun _ hp ↦ reflectX_mem_stdQuadrant_three (hq1 hp))

theorem isBalancedQuadrantPartition_reflectY
    {S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (h : IsBalancedQuadrantPartition S S₁ S₂ S₃ S₄ k) :
    IsBalancedQuadrantPartition (S.image reflectY)
      (S₂.image reflectY) (S₁.image reflectY) (S₄.image reflectY) (S₃.image reflectY) k := by
  rcases (isBalancedQuadrantPartition_iff _ _ _ _ _ _).mp h with
    ⟨h12, h13, h14, h23, h24, h34, hunion, hc13, hc24, hk1, hk2, hq1, hq2, hq3, hq4⟩
  refine isBalancedQuadrantPartition_of_equiv reflectY h12.symm h24 h23 h14 h13 h34.symm
    (by rw [← hunion]; ext x; simp only [Finset.mem_union]; tauto)
    hc24 hc13 hk2 hk1
    (fun _ hp ↦ reflectY_mem_stdQuadrant_zero (hq2 hp))
    (fun _ hp ↦ reflectY_mem_stdQuadrant_one (hq1 hp))
    (fun _ hp ↦ reflectY_mem_stdQuadrant_two (hq4 hp))
    (fun _ hp ↦ reflectY_mem_stdQuadrant_three (hq3 hp))

private lemma set3_swap23 {α : Type*} (a b c : α) : ({a, c, b} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma finset4_swap23 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, c, b, d} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set3_pull3' {α : Type*} (a b c : α) : ({c, a, b} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma finset4_pull3' {α : Type*} [DecidableEq α] (a b c d : α) :
    ({c, a, b, d} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set3_rev3' {α : Type*} (a b c : α) : ({c, b, a} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma finset4_rev3' {α : Type*} [DecidableEq α] (a b c d : α) :
    ({c, b, a, d} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem isTypeC_rot90 {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h : IsTypeCQuadrantQuadruple p₁ p₂ p₃ p₄) :
    IsTypeCQuadrantQuadruple (rot90 p₄) (rot90 p₁) (rot90 p₂) (rot90 p₃) := by
  rw [isTypeCQuadrantQuadruple_iff] at h ⊢
  rcases h with ⟨hw, ha, hb⟩ | ⟨hw, ha, hb⟩ | ⟨hw, ha, hb⟩ | ⟨hw, ha, hb⟩
  · refine Or.inr (Or.inl ⟨?_, by rw [angle_map_equiv]; exact hb,
        by rw [angle_map_equiv]; exact ha⟩)
    have hm := isWeaklyConcaveObtuseWithCenter_map rot90 hw
    have h' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hm).2
    exact isWeaklyConcaveObtuseWithCenter_perm hm (set3_pull3' _ _ _) (finset4_pull3' _ _ _ _)
      h'.2.2 h'.1 h'.2.1
  · refine Or.inr (Or.inr (Or.inl ⟨?_, by rw [angle_map_equiv]; exact ha,
        by rw [angle_map_equiv]; exact hb⟩))
    have hm := isWeaklyConcaveObtuseWithCenter_map rot90 hw
    have h' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hm).2
    exact isWeaklyConcaveObtuseWithCenter_perm hm (set3_pull3' _ _ _) (finset4_pull3' _ _ _ _)
      h'.2.2 h'.1 h'.2.1
  · refine Or.inr (Or.inr (Or.inr ⟨?_, by rw [angle_map_equiv]; exact hb,
        by rw [angle_map_equiv]; exact ha⟩))
    have hm := isWeaklyConcaveObtuseWithCenter_map rot90 hw
    have h' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hm).2
    exact isWeaklyConcaveObtuseWithCenter_perm hm (set3_pull3' _ _ _) (finset4_pull3' _ _ _ _)
      h'.2.2 h'.1 h'.2.1
  · refine Or.inl ⟨isWeaklyConcaveObtuseWithCenter_map rot90 hw,
      by rw [angle_map_equiv]; exact ha, by rw [angle_map_equiv]; exact hb⟩

theorem isTypeC_reflectX {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h : IsTypeCQuadrantQuadruple p₁ p₂ p₃ p₄) :
    IsTypeCQuadrantQuadruple (reflectX p₄) (reflectX p₃) (reflectX p₂) (reflectX p₁) := by
  rw [isTypeCQuadrantQuadruple_iff] at h ⊢
  rcases h with ⟨hw, ha, hb⟩ | ⟨hw, ha, hb⟩ | ⟨hw, ha, hb⟩ | ⟨hw, ha, hb⟩
  · refine Or.inr (Or.inr (Or.inr ⟨?_, by rw [angle_map_equiv]; exact hb,
        by rw [angle_map_equiv]; exact ha⟩))
    have hm := isWeaklyConcaveObtuseWithCenter_map reflectX hw
    have h' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hm).2
    exact isWeaklyConcaveObtuseWithCenter_perm hm (set3_rev3' _ _ _) (finset4_rev3' _ _ _ _)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.2.1)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.1)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.2.2)
  · refine Or.inr (Or.inr (Or.inl ⟨?_, by rw [angle_map_equiv]; exact hb,
        by rw [angle_map_equiv]; exact ha⟩))
    have hm := isWeaklyConcaveObtuseWithCenter_map reflectX hw
    have h' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hm).2
    exact isWeaklyConcaveObtuseWithCenter_perm hm (set3_rev3' _ _ _) (finset4_rev3' _ _ _ _)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.2.1)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.1)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.2.2)
  · refine Or.inr (Or.inl ⟨?_, by rw [angle_map_equiv]; exact hb,
        by rw [angle_map_equiv]; exact ha⟩)
    have hm := isWeaklyConcaveObtuseWithCenter_map reflectX hw
    have h' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hm).2
    exact isWeaklyConcaveObtuseWithCenter_perm hm (set3_rev3' _ _ _) (finset4_rev3' _ _ _ _)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.2.1)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.1)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.2.2)
  · refine Or.inl ⟨?_, by rw [angle_map_equiv]; exact hb,
        by rw [angle_map_equiv]; exact ha⟩
    have hm := isWeaklyConcaveObtuseWithCenter_map reflectX hw
    have h' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hm).2
    exact isWeaklyConcaveObtuseWithCenter_perm hm (set3_rev3' _ _ _) (finset4_rev3' _ _ _ _)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.2.1)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.1)
      (by rw [EuclideanGeometry.angle_comm]; exact h'.2.2)

theorem isWeaklyObtuse_center_q1_reflectY {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h : IsWeaklyConcaveObtuseWithCenter p₁ p₂ p₃ p₄) :
    IsWeaklyConcaveObtuseWithCenter (reflectY p₁) (reflectY p₂) (reflectY p₄) (reflectY p₃) := by
  have hm := isWeaklyConcaveObtuseWithCenter_map reflectY h
  have h' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hm).2
  exact isWeaklyConcaveObtuseWithCenter_perm hm (set3_swap23 _ _ _) (finset4_swap23 _ _ _ _)
    (by rw [EuclideanGeometry.angle_comm]; exact h'.2.2)
    (by rw [EuclideanGeometry.angle_comm]; exact h'.2.1)
    (by rw [EuclideanGeometry.angle_comm]; exact h'.1)

/-! ### Case 1: One upward and one downward quadruple (`main.tex:256-259`) -/

/-- Explicit tour vertex list for Case 1 (`main.tex:256-259`):
`p₁ p₃ p₄ p₂ ⊕ interleave B₄ B₂ ⊕ q₄ q₂ q₁ q₃ ⊕ interleave B₁ B₃`. -/
def case1TourList (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) : List (EuclideanSpace ℝ (Fin 2)) :=
  [p₁, p₃, p₄, p₂] ++ interleave B₄ B₂ ++ [q₄, q₂, q₁, q₃] ++ interleave B₁ B₃

/-- Unfolding equation for `case1TourList`. -/
theorem case1TourList_eq (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) :
    case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄ =
      [p₁, p₃, p₄, p₂] ++ interleave B₄ B₂ ++ [q₄, q₂, q₁, q₃] ++ interleave B₁ B₃ := by
  rfl

private def case1Quad (n₂ k : ℕ) : Fin 4 :=
  if k = 0 then 0
  else if k = 1 then 2
  else if k ≤ 5 + n₂ then (if k % 2 = 0 then 3 else 1)
  else (if k % 2 = 0 then 0 else 2)

theorem case1TourList_length (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) :
    (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length =
      8 + (B₄.length + B₂.length) + (B₁.length + B₃.length) := by
  simp only [case1TourList, List.length_append, List.length_cons, List.length_nil,
    interleave_length]
  omega

private lemma case1_getElem_head (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hk : k < (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length) (hk4 : k < 4) :
    (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[k] = [p₁, p₃, p₄, p₂][k] := by
  unfold case1TourList at hk ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega)]

private lemma case1_getElem_I2 (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hk : k < (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length)
    (hlo : 4 ≤ k) (hhi : k < 4 + (interleave B₄ B₂).length) :
    (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[k] =
      (interleave B₄ B₂)[k - 4]'(by omega) := by
  unfold case1TourList at hk ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  simp

private lemma case1_getElem_mid (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hk : k < (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length)
    (hlo : 4 + (interleave B₄ B₂).length ≤ k) (hhi : k < 8 + (interleave B₄ B₂).length) :
    (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[k] =
      [q₄, q₂, q₁, q₃][k - (4 + (interleave B₄ B₂).length)]'(by simp; omega) := by
  unfold case1TourList at hk ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

private lemma case1_getElem_I1 (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hk : k < (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length)
    (hlo : 8 + (interleave B₄ B₂).length ≤ k) :
    (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[k] =
      (interleave B₁ B₃)[k - (8 + (interleave B₄ B₂).length)]'(by
        have := case1TourList_length p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄
        simp only [interleave_length] at hlo ⊢; omega) := by
  unfold case1TourList at hk ⊢
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

private lemma case1TourList_getElem_quad
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2)}
    {B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))}
    (hp1 : p₁ ∈ stdQuadrant 0) (hp2 : p₂ ∈ stdQuadrant 1)
    (hp3 : p₃ ∈ stdQuadrant 2) (hp4 : p₄ ∈ stdQuadrant 3)
    (hq1 : q₁ ∈ stdQuadrant 0) (hq2 : q₂ ∈ stdQuadrant 1)
    (hq3 : q₃ ∈ stdQuadrant 2) (hq4 : q₄ ∈ stdQuadrant 3)
    (hB1 : ∀ x ∈ B₁, x ∈ stdQuadrant 0) (hB2 : ∀ x ∈ B₂, x ∈ stdQuadrant 1)
    (hB3 : ∀ x ∈ B₃, x ∈ stdQuadrant 2) (hB4 : ∀ x ∈ B₄, x ∈ stdQuadrant 3)
    (h13 : B₁.length = B₃.length) (h24 : B₄.length = B₂.length)
    (k : ℕ) (hk : k < (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length) :
    (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[k] ∈
      stdQuadrant (case1Quad (interleave B₄ B₂).length k) := by
  have hI2_len : (interleave B₄ B₂).length = 2 * B₂.length := by rw [interleave_length, h24]; omega
  have hI1_len : (interleave B₁ B₃).length = 2 * B₁.length := by rw [interleave_length, h13]; omega
  by_cases h0 : k = 0
  · subst h0; rw [case1_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ 0 hk (by omega)]
    simpa [case1Quad] using hp1
  by_cases h1 : k = 1
  · subst h1; rw [case1_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ 1 hk (by omega)]
    simpa [case1Quad] using hp3
  by_cases h2 : k = 2
  · subst h2; rw [case1_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ 2 hk (by omega)]
    simpa [case1Quad, show 2 ≤ 5 + (interleave B₄ B₂).length by omega] using hp4
  by_cases h3 : k = 3
  · subst h3; rw [case1_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ 3 hk (by omega)]
    simpa [case1Quad, show 3 ≤ 5 + (interleave B₄ B₂).length by omega] using hp2
  by_cases hI2 : k < 4 + (interleave B₄ B₂).length
  · have hk' : k - 4 < (interleave B₄ B₂).length := by omega
    rw [case1_getElem_I2 _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) hI2]
    have hmem := interleave_getElem_mem B₄ B₂ (Or.inl h24) (k - 4) hk'
    by_cases hpar : k % 2 = 0
    · have hq : case1Quad (interleave B₄ B₂).length k = 3 := by
        simp [case1Quad, h0, h1, show k ≤ 5 + (interleave B₄ B₂).length by omega, hpar]
      rw [hq]; exact hB4 _ (hmem.1 (by omega))
    · have hq : case1Quad (interleave B₄ B₂).length k = 1 := by
        simp [case1Quad, h0, h1, show k ≤ 5 + (interleave B₄ B₂).length by omega, hpar]
      rw [hq]; exact hB2 _ (hmem.2 (by omega))
  by_cases hq4k : k = 4 + (interleave B₄ B₂).length
  · rw [case1_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) (by omega)]
    have hidx : k - (4 + (interleave B₄ B₂).length) = 0 := by omega
    simp only [hidx, List.getElem_cons_zero]
    have hq : case1Quad (interleave B₄ B₂).length k = 3 := by
      simp [case1Quad, h0, h1, show k ≤ 5 + (interleave B₄ B₂).length by omega,
        show k % 2 = 0 by omega]
    rw [hq]; exact hq4
  by_cases hq2k : k = 5 + (interleave B₄ B₂).length
  · rw [case1_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) (by omega)]
    have hidx : k - (4 + (interleave B₄ B₂).length) = 1 := by omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
    have hq : case1Quad (interleave B₄ B₂).length k = 1 := by
      simp [case1Quad, h0, h1, show k ≤ 5 + (interleave B₄ B₂).length by omega,
        show ¬(k % 2 = 0) by omega]
    rw [hq]; exact hq2
  by_cases hq1k : k = 6 + (interleave B₄ B₂).length
  · rw [case1_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) (by omega)]
    have hidx : k - (4 + (interleave B₄ B₂).length) = 2 := by omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
    have hq : case1Quad (interleave B₄ B₂).length k = 0 := by
      simp [case1Quad, h0, h1, show ¬(k ≤ 5 + (interleave B₄ B₂).length) by omega,
        show k % 2 = 0 by omega]
    rw [hq]; exact hq1
  by_cases hq3k : k = 7 + (interleave B₄ B₂).length
  · rw [case1_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega) (by omega)]
    have hidx : k - (4 + (interleave B₄ B₂).length) = 3 := by omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
    have hq : case1Quad (interleave B₄ B₂).length k = 2 := by
      simp [case1Quad, h0, h1, show ¬(k ≤ 5 + (interleave B₄ B₂).length) by omega,
        show ¬(k % 2 = 0) by omega]
    rw [hq]; exact hq3
  · have hlenL := case1TourList_length p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄
    have hk' : k - (8 + (interleave B₄ B₂).length) < (interleave B₁ B₃).length := by omega
    rw [case1_getElem_I1 _ _ _ _ _ _ _ _ _ _ _ _ k hk (by omega)]
    have hmem := interleave_getElem_mem B₁ B₃ (Or.inl h13)
      (k - (8 + (interleave B₄ B₂).length)) hk'
    by_cases hpar : k % 2 = 0
    · have hq : case1Quad (interleave B₄ B₂).length k = 0 := by
        simp [case1Quad, h0, h1, show ¬(k ≤ 5 + (interleave B₄ B₂).length) by omega, hpar]
      rw [hq]; exact hB1 _ (hmem.1 (by omega))
    · have hq : case1Quad (interleave B₄ B₂).length k = 2 := by
        simp [case1Quad, h0, h1, show ¬(k ≤ 5 + (interleave B₄ B₂).length) by omega, hpar]
      rw [hq]; exact hB3 _ (hmem.2 (by omega))

private lemma case1Quad_mid {n₂ k : ℕ} (h2 : 2 ≤ k) (hhi : k ≤ 5 + n₂) :
    case1Quad n₂ k = if k % 2 = 0 then 3 else 1 := by
  unfold case1Quad
  simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, hhi, ↓reduceIte]

private lemma case1Quad_tail {n₂ k : ℕ} (hlo : 6 + n₂ ≤ k) :
    case1Quad n₂ k = if k % 2 = 0 then 0 else 2 := by
  unfold case1Quad
  simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show ¬(k ≤ 5 + n₂) by omega, ↓reduceIte]

private lemma case1Quad_opp {m₂ m₁ i : ℕ}
    (hi : i < 8 + 2 * m₂ + 2 * m₁)
    (hne0 : i ≠ 0) (hne1 : i ≠ 1) (hne4 : i ≠ 4 + 2 * m₂) (hne5 : i ≠ 5 + 2 * m₂) :
    case1Quad (2 * m₂) i = case1Quad (2 * m₂) ((i + 1) % (8 + 2 * m₂ + 2 * m₁)) + 2 ∧
      case1Quad (2 * m₂) ((i + 2) % (8 + 2 * m₂ + 2 * m₁)) =
        case1Quad (2 * m₂) ((i + 1) % (8 + 2 * m₂ + 2 * m₁)) + 2 := by
  set N := 8 + 2 * m₂ + 2 * m₁
  by_cases h1 : i + 1 < N
  · rw [Nat.mod_eq_of_lt h1]
    by_cases h2 : i + 2 < N
    · rw [Nat.mod_eq_of_lt h2]
      by_cases hmid : i ≤ 3 + 2 * m₂
      · rw [case1Quad_mid (by omega) (by omega), case1Quad_mid (by omega) (by omega),
          case1Quad_mid (by omega) (by omega)]
        by_cases hpar : i % 2 = 0
        · simp only [hpar, show ¬((i + 1) % 2 = 0) by omega, show (i + 2) % 2 = 0 by omega,
            ↓reduceIte]
          decide
        · simp only [hpar, show (i + 1) % 2 = 0 by omega, show ¬((i + 2) % 2 = 0) by omega,
            ↓reduceIte]
          decide
      · rw [case1Quad_tail (by omega), case1Quad_tail (by omega), case1Quad_tail (by omega)]
        by_cases hpar : i % 2 = 0
        · simp only [hpar, show ¬((i + 1) % 2 = 0) by omega, show (i + 2) % 2 = 0 by omega,
            ↓reduceIte]
          decide
        · simp only [hpar, show (i + 1) % 2 = 0 by omega, show ¬((i + 2) % 2 = 0) by omega,
            ↓reduceIte]
          decide
    · have heq : i + 2 = N := by omega
      rw [heq, Nat.mod_self, case1Quad_tail (by omega), case1Quad_tail (by omega)]
      simp only [show i % 2 = 0 by omega, show ¬((i + 1) % 2 = 0) by omega, case1Quad, ↓reduceIte]
      decide
  · have heq1 : i + 1 = N := by omega
    have heq2 : i + 2 = N + 1 := by omega
    rw [heq1, Nat.mod_self, heq2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
      case1Quad_tail (by omega)]
    simp only [show ¬(i % 2 = 0) by omega, case1Quad, ↓reduceIte]
    decide

/-- **Case 1 cyclic acuteness (`main.tex:256-259`)**: every cyclic triple of `case1TourList` has
angle at most `π / 2`. -/
theorem case1TourList_isAcute
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2)}
    {B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))}
    (hp1 : p₁ ∈ stdQuadrant 0) (hp2 : p₂ ∈ stdQuadrant 1)
    (hp3 : p₃ ∈ stdQuadrant 2) (hp4 : p₄ ∈ stdQuadrant 3)
    (hq1 : q₁ ∈ stdQuadrant 0) (hq2 : q₂ ∈ stdQuadrant 1)
    (hq3 : q₃ ∈ stdQuadrant 2) (hq4 : q₄ ∈ stdQuadrant 3)
    (hB1 : ∀ x ∈ B₁, x ∈ stdQuadrant 0) (hB2 : ∀ x ∈ B₂, x ∈ stdQuadrant 1)
    (hB3 : ∀ x ∈ B₃, x ∈ stdQuadrant 2) (hB4 : ∀ x ∈ B₄, x ∈ stdQuadrant 3)
    (h13 : B₁.length = B₃.length) (h24 : B₄.length = B₂.length)
    (hP : IsUpward p₁ p₂ p₃ p₄) (hQ : IsDownward q₁ q₂ q₃ q₄) :
    let L := case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄
    ∀ i : Fin L.length,
      ∠ (L[i.val]) (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by rw [case1TourList_length]; omega)))
        (L[(i.val + 2) % L.length]'(Nat.mod_lt _ (by rw [case1TourList_length]; omega))) ≤
          Real.pi / 2 := by
  dsimp only
  intro i
  have hI2_len : (interleave B₄ B₂).length = 2 * B₂.length := by rw [interleave_length, h24]; omega
  have hL_len : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length =
      8 + 2 * B₂.length + 2 * B₁.length := by
    rw [case1TourList_length]; omega
  have hL_pos : 0 < (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length := by omega
  have hP' := (isUpward_iff p₁ p₂ p₃ p₄).mp hP
  have hQ' := (isDownward_iff q₁ q₂ q₃ q₄).mp hQ
  by_cases hi0 : i.val = 0
  · have h1 : (i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length = 1 := by
      rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length = 2 := by
      rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
    have he0 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[i.val] = p₁ := by
      rw [case1_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega)]; simp [hi0]
    have he1 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = p₃ := by
      rw [case1_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h1]
    have he2 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = p₄ := by
      rw [case1_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h2]
    rw [he0, he1, he2, EuclideanGeometry.angle_comm]; exact hP'.2
  by_cases hi1 : i.val = 1
  · have h1 : (i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length = 2 := by
      rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length = 3 := by
      rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
    have he0 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[i.val] = p₃ := by
      rw [case1_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega)]; simp [hi1]
    have he1 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = p₄ := by
      rw [case1_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h1]
    have he2 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = p₂ := by
      rw [case1_getElem_head _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos) (by omega)]
      simp [h2]
    rw [he0, he1, he2, EuclideanGeometry.angle_comm]; exact hP'.1
  by_cases hi4 : i.val = 4 + 2 * B₂.length
  · have h1 : (i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length =
        5 + 2 * B₂.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length =
        6 + 2 * B₂.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have he0 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[i.val] = q₄ := by
      rw [case1_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega) (by omega)]
      have hidx : i.val - (4 + (interleave B₄ B₂).length) = 0 := by omega
      simp [hidx]
    have he1 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₂ := by
      rw [case1_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos)
        (by omega) (by omega)]
      have hidx : (i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length -
          (4 + (interleave B₄ B₂).length) = 1 := by omega
      simp [hidx]
    have he2 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₁ := by
      rw [case1_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos)
        (by omega) (by omega)]
      have hidx : (i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length -
          (4 + (interleave B₄ B₂).length) = 2 := by omega
      simp [hidx]
    rw [he0, he1, he2, EuclideanGeometry.angle_comm]; exact hQ'.2
  by_cases hi5 : i.val = 5 + 2 * B₂.length
  · have h1 : (i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length =
        6 + 2 * B₂.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length =
        7 + 2 * B₂.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have he0 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[i.val] = q₂ := by
      rw [case1_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ i.val i.isLt (by omega) (by omega)]
      have hidx : i.val - (4 + (interleave B₄ B₂).length) = 1 := by omega
      simp [hidx]
    have he1 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[
        (i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₁ := by
      rw [case1_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos)
        (by omega) (by omega)]
      have hidx : (i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length -
          (4 + (interleave B₄ B₂).length) = 2 := by omega
      simp [hidx]
    have he2 : (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄)[
        (i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length]'(
        Nat.mod_lt _ hL_pos) = q₃ := by
      rw [case1_getElem_mid _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ hL_pos)
        (by omega) (by omega)]
      have hidx : (i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length -
          (4 + (interleave B₄ B₂).length) = 3 := by omega
      simp [hidx]
    rw [he0, he1, he2, EuclideanGeometry.angle_comm]; exact hQ'.1
  · have hq0 := case1TourList_getElem_quad hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4
      hB1 hB2 hB3 hB4 h13 h24 i.val i.isLt
    have hq1' := case1TourList_getElem_quad hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4
      hB1 hB2 hB3 hB4 h13 h24
      ((i.val + 1) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length)
      (Nat.mod_lt _ hL_pos)
    have hq2' := case1TourList_getElem_quad hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4
      hB1 hB2 hB3 hB4 h13 h24
      ((i.val + 2) % (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).length)
      (Nat.mod_lt _ hL_pos)
    have hopp := case1Quad_opp (m₂ := B₂.length) (m₁ := B₁.length) (i := i.val)
      (by omega) hi0 hi1 hi4 hi5
    rw [← hL_len, ← hI2_len] at hopp
    rw [hopp.1] at hq0
    rw [hopp.2] at hq2'
    exact opposite_quadrant_obs _ hq1' hq0 hq2'

/-- **Case 1** (`main.tex:256-259`): given a balanced quadrant partition with two disjoint
quadruples `P` (upward) and `Q` (downward), `S` admits an acute spanning tour. -/
theorem acuteTour_case1 {S S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (hpart : IsBalancedQuadrantPartition S S₁ S₂ S₃ S₄ k)
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2)}
    (hp1 : p₁ ∈ S₁) (hp2 : p₂ ∈ S₂) (hp3 : p₃ ∈ S₃) (hp4 : p₄ ∈ S₄)
    (hq1 : q₁ ∈ S₁) (hq2 : q₂ ∈ S₂) (hq3 : q₃ ∈ S₃) (hq4 : q₄ ∈ S₄)
    (hne1 : p₁ ≠ q₁) (hne2 : p₂ ≠ q₂) (hne3 : p₃ ≠ q₃) (hne4 : p₄ ≠ q₄)
    (hP : IsUpward p₁ p₂ p₃ p₄) (hQ : IsDownward q₁ q₂ q₃ q₄) :
    ∃ T : SpanningTour S, T.IsAcute := by
  rcases (isBalancedQuadrantPartition_iff _ _ _ _ _ _).mp hpart with
    ⟨h12, h13, h14, h23, h24, h34, hunion, hc13, hc24, _, _, hsq1, hsq2, hsq3, hsq4⟩
  let R₁ := (S₁.erase p₁).erase q₁
  let R₂ := (S₂.erase p₂).erase q₂
  let R₃ := (S₃.erase p₃).erase q₃
  let R₄ := (S₄.erase p₄).erase q₄
  have hR1_card : R₁.card + 2 = S₁.card := by
    have hq_in : q₁ ∈ S₁.erase p₁ := Finset.mem_erase.mpr ⟨hne1.symm, hq1⟩
    have h1 := Finset.card_erase_add_one hq_in
    have h2 := Finset.card_erase_add_one hp1
    dsimp only [R₁]; omega
  have hR2_card : R₂.card + 2 = S₂.card := by
    have hq_in : q₂ ∈ S₂.erase p₂ := Finset.mem_erase.mpr ⟨hne2.symm, hq2⟩
    have h1 := Finset.card_erase_add_one hq_in
    have h2 := Finset.card_erase_add_one hp2
    dsimp only [R₂]; omega
  have hR3_card : R₃.card + 2 = S₃.card := by
    have hq_in : q₃ ∈ S₃.erase p₃ := Finset.mem_erase.mpr ⟨hne3.symm, hq3⟩
    have h1 := Finset.card_erase_add_one hq_in
    have h2 := Finset.card_erase_add_one hp3
    dsimp only [R₃]; omega
  have hR4_card : R₄.card + 2 = S₄.card := by
    have hq_in : q₄ ∈ S₄.erase p₄ := Finset.mem_erase.mpr ⟨hne4.symm, hq4⟩
    have h1 := Finset.card_erase_add_one hq_in
    have h2 := Finset.card_erase_add_one hp4
    dsimp only [R₄]; omega
  let B₁ := R₁.toList
  let B₂ := R₂.toList
  let B₃ := R₃.toList
  let B₄ := R₄.toList
  have hB1_len : B₁.length = R₁.card := Finset.length_toList R₁
  have hB2_len : B₂.length = R₂.card := Finset.length_toList R₂
  have hB3_len : B₃.length = R₃.card := Finset.length_toList R₃
  have hB4_len : B₄.length = R₄.card := Finset.length_toList R₄
  have hB1_sub : ∀ x ∈ B₁, x ∈ S₁ := fun x hx ↦
    Finset.erase_subset p₁ S₁ (Finset.erase_subset q₁ _ (Finset.mem_toList.mp hx))
  have hB2_sub : ∀ x ∈ B₂, x ∈ S₂ := fun x hx ↦
    Finset.erase_subset p₂ S₂ (Finset.erase_subset q₂ _ (Finset.mem_toList.mp hx))
  have hB3_sub : ∀ x ∈ B₃, x ∈ S₃ := fun x hx ↦
    Finset.erase_subset p₃ S₃ (Finset.erase_subset q₃ _ (Finset.mem_toList.mp hx))
  have hB4_sub : ∀ x ∈ B₄, x ∈ S₄ := fun x hx ↦
    Finset.erase_subset p₄ S₄ (Finset.erase_subset q₄ _ (Finset.mem_toList.mp hx))
  have hB1_ne : ∀ x ∈ B₁, x ≠ p₁ ∧ x ≠ q₁ := fun x hx ↦ by
    have hx' := Finset.mem_toList.mp hx
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).1, (Finset.mem_erase.mp hx').1⟩
  have hB2_ne : ∀ x ∈ B₂, x ≠ p₂ ∧ x ≠ q₂ := fun x hx ↦ by
    have hx' := Finset.mem_toList.mp hx
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).1, (Finset.mem_erase.mp hx').1⟩
  have hB3_ne : ∀ x ∈ B₃, x ≠ p₃ ∧ x ≠ q₃ := fun x hx ↦ by
    have hx' := Finset.mem_toList.mp hx
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).1, (Finset.mem_erase.mp hx').1⟩
  have hB4_ne : ∀ x ∈ B₄, x ≠ p₄ ∧ x ≠ q₄ := fun x hx ↦ by
    have hx' := Finset.mem_toList.mp hx
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).1, (Finset.mem_erase.mp hx').1⟩
  let L := case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄
  have hI2_nd : (interleave B₄ B₂).Nodup :=
    interleave_nodup (Finset.nodup_toList R₄) (Finset.nodup_toList R₂)
      (fun x hx4 hx2 ↦ Finset.disjoint_left.mp h24 (hB2_sub x hx2) (hB4_sub x hx4))
  have hI1_nd : (interleave B₁ B₃).Nodup :=
    interleave_nodup (Finset.nodup_toList R₁) (Finset.nodup_toList R₃)
      (fun x hx1 hx3 ↦ Finset.disjoint_left.mp h13 (hB1_sub x hx1) (hB3_sub x hx3))
  have hnd : L.Nodup := by
    dsimp only [L, case1TourList]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨?_, hI2_nd, ?_⟩, ?_, ?_⟩, hI1_nd, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ Finset.disjoint_left.mp h13 hp1 (h ▸ hp3),
        fun h ↦ Finset.disjoint_left.mp h14 hp1 (h ▸ hp4),
        fun h ↦ Finset.disjoint_left.mp h12 hp1 (h ▸ hp2)⟩,
        ⟨fun h ↦ Finset.disjoint_left.mp h34 hp3 (h ▸ hp4),
          fun h ↦ Finset.disjoint_left.mp h23 hp2 (h ▸ hp3)⟩,
        fun h ↦ Finset.disjoint_left.mp h24 hp2 (h ▸ hp4)⟩
    · intro x hx y hy hxy; subst hxy
      rw [mem_interleave] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with hy | hy
      · exact Finset.disjoint_left.mp h14 hp1 (hB4_sub _ hy)
      · exact Finset.disjoint_left.mp h12 hp1 (hB2_sub _ hy)
      · exact Finset.disjoint_left.mp h34 hp3 (hB4_sub _ hy)
      · exact Finset.disjoint_left.mp h23 (hB2_sub _ hy) hp3
      · exact (hB4_ne _ hy).1 rfl
      · exact Finset.disjoint_left.mp h24 (hB2_sub _ hy) hp4
      · exact Finset.disjoint_left.mp h24 hp2 (hB4_sub _ hy)
      · exact (hB2_ne _ hy).1 rfl
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ Finset.disjoint_left.mp h24 (h ▸ hq2) hq4,
        fun h ↦ Finset.disjoint_left.mp h14 (h ▸ hq1) hq4,
        fun h ↦ Finset.disjoint_left.mp h34 (h ▸ hq3) hq4⟩,
        ⟨fun h ↦ Finset.disjoint_left.mp h12 (h ▸ hq1) hq2,
          fun h ↦ Finset.disjoint_left.mp h23 hq2 (h ▸ hq3)⟩,
        fun h ↦ Finset.disjoint_left.mp h13 hq1 (h ▸ hq3)⟩
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave]
        at hx hy
      rcases hy with rfl | rfl | rfl | rfl
      · rcases hx with (rfl | rfl | rfl | rfl) | (hx | hx)
        · exact Finset.disjoint_left.mp h14 hp1 hq4
        · exact Finset.disjoint_left.mp h34 hp3 hq4
        · exact hne4 rfl
        · exact Finset.disjoint_left.mp h24 hp2 hq4
        · exact (hB4_ne _ hx).2 rfl
        · exact Finset.disjoint_left.mp h24 (hB2_sub _ hx) hq4
      · rcases hx with (rfl | rfl | rfl | rfl) | (hx | hx)
        · exact Finset.disjoint_left.mp h12 hp1 hq2
        · exact Finset.disjoint_left.mp h23 hq2 hp3
        · exact Finset.disjoint_left.mp h24 hq2 hp4
        · exact hne2 rfl
        · exact Finset.disjoint_left.mp h24 hq2 (hB4_sub _ hx)
        · exact (hB2_ne _ hx).2 rfl
      · rcases hx with (rfl | rfl | rfl | rfl) | (hx | hx)
        · exact hne1 rfl
        · exact Finset.disjoint_left.mp h13 hq1 hp3
        · exact Finset.disjoint_left.mp h14 hq1 hp4
        · exact Finset.disjoint_left.mp h12 hq1 hp2
        · exact Finset.disjoint_left.mp h14 hq1 (hB4_sub _ hx)
        · exact Finset.disjoint_left.mp h12 hq1 (hB2_sub _ hx)
      · rcases hx with (rfl | rfl | rfl | rfl) | (hx | hx)
        · exact Finset.disjoint_left.mp h13 hp1 hq3
        · exact hne3 rfl
        · exact Finset.disjoint_left.mp h34 hq3 hp4
        · exact Finset.disjoint_left.mp h23 hp2 hq3
        · exact Finset.disjoint_left.mp h34 hq3 (hB4_sub _ hx)
        · exact Finset.disjoint_left.mp h23 (hB2_sub _ hx) hq3
    · intro x hx y hy hxy; subst hxy
      rw [mem_interleave] at hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_interleave] at hx
      rcases hy with hy | hy
      · rcases hx with ((rfl | rfl | rfl | rfl) | (hx | hx)) | (rfl | rfl | rfl | rfl)
        · exact (hB1_ne _ hy).1 rfl
        · exact Finset.disjoint_left.mp h13 (hB1_sub _ hy) hp3
        · exact Finset.disjoint_left.mp h14 (hB1_sub _ hy) hp4
        · exact Finset.disjoint_left.mp h12 (hB1_sub _ hy) hp2
        · exact Finset.disjoint_left.mp h14 (hB1_sub _ hy) (hB4_sub _ hx)
        · exact Finset.disjoint_left.mp h12 (hB1_sub _ hy) (hB2_sub _ hx)
        · exact Finset.disjoint_left.mp h14 (hB1_sub _ hy) hq4
        · exact Finset.disjoint_left.mp h12 (hB1_sub _ hy) hq2
        · exact (hB1_ne _ hy).2 rfl
        · exact Finset.disjoint_left.mp h13 (hB1_sub _ hy) hq3
      · rcases hx with ((rfl | rfl | rfl | rfl) | (hx | hx)) | (rfl | rfl | rfl | rfl)
        · exact Finset.disjoint_left.mp h13 hp1 (hB3_sub _ hy)
        · exact (hB3_ne _ hy).1 rfl
        · exact Finset.disjoint_left.mp h34 (hB3_sub _ hy) hp4
        · exact Finset.disjoint_left.mp h23 hp2 (hB3_sub _ hy)
        · exact Finset.disjoint_left.mp h34 (hB3_sub _ hy) (hB4_sub _ hx)
        · exact Finset.disjoint_left.mp h23 (hB2_sub _ hx) (hB3_sub _ hy)
        · exact Finset.disjoint_left.mp h34 (hB3_sub _ hy) hq4
        · exact Finset.disjoint_left.mp h23 hq2 (hB3_sub _ hy)
        · exact Finset.disjoint_left.mp h13 hq1 (hB3_sub _ hy)
        · exact (hB3_ne _ hy).2 rfl
  have hS : L.toFinset = S := by
    ext x
    rw [List.mem_toFinset, ← hunion]
    simp only [L, case1TourList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      mem_interleave, Finset.mem_union]
    constructor
    · rintro ((((rfl | rfl | rfl | rfl) | (hx | hx)) | (rfl | rfl | rfl | rfl)) | (hx | hx))
      · exact Or.inl (Or.inl (Or.inl hp1))
      · exact Or.inl (Or.inr hp3)
      · exact Or.inr hp4
      · exact Or.inl (Or.inl (Or.inr hp2))
      · exact Or.inr (hB4_sub _ hx)
      · exact Or.inl (Or.inl (Or.inr (hB2_sub _ hx)))
      · exact Or.inr hq4
      · exact Or.inl (Or.inl (Or.inr hq2))
      · exact Or.inl (Or.inl (Or.inl hq1))
      · exact Or.inl (Or.inr hq3)
      · exact Or.inl (Or.inl (Or.inl (hB1_sub _ hx)))
      · exact Or.inl (Or.inr (hB3_sub _ hx))
    · rintro (((hx | hx) | hx) | hx)
      · by_cases hx1 : x = p₁
        · exact Or.inl (Or.inl (Or.inl (Or.inl hx1)))
        by_cases hx2 : x = q₁
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hx2))))
        exact Or.inr (Or.inl (Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩)))
      · by_cases hx1 : x = p₂
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hx1)))))
        by_cases hx2 : x = q₂
        · exact Or.inl (Or.inr (Or.inr (Or.inl hx2)))
        exact Or.inl (Or.inl (Or.inr (Or.inr (Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩)))))
      · by_cases hx1 : x = p₃
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hx1))))
        by_cases hx2 : x = q₃
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hx2))))
        exact Or.inr (Or.inr (Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩)))
      · by_cases hx1 : x = p₄
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hx1)))))
        by_cases hx2 : x = q₄
        · exact Or.inl (Or.inr (Or.inl hx2))
        exact Or.inl (Or.inl (Or.inr (Or.inl (Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩)))))
  refine ⟨SpanningTour.ofCycleList L hnd hS, SpanningTour.isAcute_ofCycleList L hnd hS ?_ ?_⟩
  · rw [case1TourList_length]; omega
  · exact case1TourList_isAcute (hsq1 hp1) (hsq2 hp2) (hsq3 hp3) (hsq4 hp4)
      (hsq1 hq1) (hsq2 hq2) (hsq3 hq3) (hsq4 hq4)
      (fun x hx ↦ hsq1 (hB1_sub x hx)) (fun x hx ↦ hsq2 (hB2_sub x hx))
      (fun x hx ↦ hsq3 (hB3_sub x hx)) (fun x hx ↦ hsq4 (hB4_sub x hx))
      (by omega) (by omega) hP hQ


/-- `interleave` commutes with `List.map`. -/
theorem interleave_map {α β : Type*} (f : α → β) :
    ∀ (as bs : List α), (interleave as bs).map f = interleave (as.map f) (bs.map f)
  | [], bs => by simp [interleave]
  | a :: as, [] => by simp [interleave]
  | a :: as, b :: bs => by simp [interleave, interleave_map f as bs]

/-- `case1TourList` commutes with `List.map`. -/
theorem case1TourList_map (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) :
    (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄).map f =
      case1TourList (f p₁) (f p₂) (f p₃) (f p₄) (f q₁) (f q₂) (f q₃) (f q₄)
        (B₁.map f) (B₂.map f) (B₃.map f) (B₄.map f) := by
  simp [case1TourList, interleave_map]

/-- Step-counted Case 1 tour builder (`main.tex:256-259`), emitting `case1TourList` in
`8 + (B₄.length + B₂.length) + (B₁.length + B₃.length)` primitive list steps. -/
def buildCase1Counted (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) × ℕ :=
  let i2 := interleaveCounted B₄ B₂
  let i1 := interleaveCounted B₁ B₃
  ([p₁, p₃, p₄, p₂] ++ i2.1 ++ [q₄, q₂, q₁, q₃] ++ i1.1, 8 + i2.2 + i1.2)

/-- Exact output and step count of `buildCase1Counted`. -/
theorem buildCase1Counted_eq (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ B₃ B₄ : List (EuclideanSpace ℝ (Fin 2))) :
    buildCase1Counted p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄ =
      (case1TourList p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ B₁ B₂ B₃ B₄,
        8 + (B₄.length + B₂.length) + (B₁.length + B₃.length)) := by
  simp [buildCase1Counted, case1TourList, interleaveCounted_eq]

end Papers.arxiv_2112_00064

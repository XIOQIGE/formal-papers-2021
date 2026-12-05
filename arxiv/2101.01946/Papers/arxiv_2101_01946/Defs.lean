module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, "Tight quasi-symmetric
   designs", arXiv:2101.01946v1, https://arxiv.org/abs/2101.01946v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Basic Parameter Identities for Tight Quasi-Symmetric Designs

This module defines the combinatorial objects introduced in Peter J. Cameron's
*Tight quasi-symmetric designs* (`arXiv:2101.01946v1`):

- The set of pairwise block intersection sizes `intersectionSizes` and the *degree*
  `designDegree` of a uniform block family `B : Finset (Finset V)` (without repeated blocks).
- The *strength* predicate `HasStrength` built on the canonical `Finset.IsTDesign` carrier.
- *Quasi-symmetric designs* `IsQuasiSymmetricDesign` (`2`-designs of degree `2`).
- The *block graph* `blockGraph` of a quasi-symmetric design, the *triangular graph*
  `triangularGraph` (canonical alias for `SimpleGraph.johnsonGraph V 2`), and the incidence
  matrices `pairBlockIncidence` (`M`), `pointBlockIncidence` (`N`), and `pointPairIncidence` (`K`).
- Fundamental parameter bounds and counting identities (`4 ≤ v`, `2 ≤ k ≤ v - 2`, unique
  intersection sizes `x < y < k`, replication number `r` satisfying `r * (k - 1) = l * (v - 1)`
  and `#B * k = v * r`).
-/

public section

namespace Papers.arxiv_2101_01946

open Finset

section BasicDefs

variable {V : Type*}

/-- The set of cardinalities `#(B₁ ∩ B₂)` of pairwise intersections of distinct blocks
`B₁ ≠ B₂` in `B`. -/
def intersectionSizes [DecidableEq V] (B : Finset (Finset V)) : Finset ℕ :=
  (B.offDiag).image fun p ↦ #(p.1 ∩ p.2)

/-- Definitional unfolding of `intersectionSizes`. -/
lemma intersectionSizes_def [DecidableEq V] (B : Finset (Finset V)) :
    intersectionSizes B = (B.offDiag).image fun p ↦ #(p.1 ∩ p.2) := by
  rfl

/-- Membership characterization for `intersectionSizes`. -/
@[simp]
lemma mem_intersectionSizes [DecidableEq V] {B : Finset (Finset V)} {m : ℕ} :
    m ∈ intersectionSizes B ↔ ∃ B₁ ∈ B, ∃ B₂ ∈ B, B₁ ≠ B₂ ∧ #(B₁ ∩ B₂) = m := by
  simp only [intersectionSizes, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨B₁, B₂, ⟨h₁, h₂, hne⟩, rfl⟩
    exact ⟨B₁, h₁, B₂, h₂, hne, rfl⟩
  · rintro ⟨B₁, h₁, B₂, h₂, hne, rfl⟩
    exact ⟨B₁, B₂, ⟨h₁, h₂, hne⟩, rfl⟩

/-- The *degree* of a block family `B : Finset (Finset V)` is the number of distinct
cardinalities of pairwise intersections of distinct blocks in `B`. -/
def designDegree [DecidableEq V] (B : Finset (Finset V)) : ℕ :=
  #(intersectionSizes B)

/-- Definitional unfolding of `designDegree`. -/
lemma designDegree_def [DecidableEq V] (B : Finset (Finset V)) :
    designDegree B = #(intersectionSizes B) := by
  rfl

/-- A block family `B` on a finite point set `V` of size `v` has *strength* `t` (with uniform
block size `k`) if `t ≤ v`, `B` is a `t`-`(v, k, l)`-design for some `l > 0`, and `t` is maximal
with this property among `t' ≤ v`. -/
def HasStrength [Fintype V] (B : Finset (Finset V)) (v k t : ℕ) : Prop :=
  t ≤ v ∧ (∃ l, B.IsTDesign t v k l) ∧ ∀ t', t < t' → t' ≤ v → ¬ ∃ l, B.IsTDesign t' v k l

/-- Definitional unfolding of `HasStrength`. -/
lemma hasStrength_def [Fintype V] (B : Finset (Finset V)) (v k t : ℕ) :
    HasStrength B v k t ↔
      t ≤ v ∧ (∃ l, B.IsTDesign t v k l) ∧
        ∀ t', t < t' → t' ≤ v → ¬ ∃ l, B.IsTDesign t' v k l := by
  rfl

/-- A *quasi-symmetric design* on `V` with parameters `(v, k, l)` is a `2`-`(v, k, l)`-design
(without repeated blocks) of degree `2`. -/
def IsQuasiSymmetricDesign [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (v k l : ℕ) : Prop :=
  B.IsBIBD v k l ∧ designDegree B = 2

/-- Definitional unfolding of `IsQuasiSymmetricDesign`. -/
lemma isQuasiSymmetricDesign_def [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (v k l : ℕ) :
    IsQuasiSymmetricDesign B v k l ↔ B.IsBIBD v k l ∧ designDegree B = 2 := by
  rfl

/-- Characterization of `IsQuasiSymmetricDesign`. -/
@[simp]
lemma isQuasiSymmetricDesign_iff [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} {v k l : ℕ} :
    IsQuasiSymmetricDesign B v k l ↔ B.IsBIBD v k l ∧ designDegree B = 2 := by
  rfl

/-- The *block graph* `Γ` of a block family `B` with respect to an intersection size `y`:
vertices are blocks `B₁, B₂ : B`, adjacent when `B₁ ≠ B₂` and `#(B₁.1 ∩ B₂.1) = y`. -/
def blockGraph [DecidableEq V] (B : Finset (Finset V)) (y : ℕ) : SimpleGraph B where
  Adj b₁ b₂ := b₁ ≠ b₂ ∧ #(b₁.1 ∩ b₂.1) = y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `blockGraph`. -/
@[simp]
lemma blockGraph_adj [DecidableEq V] (B : Finset (Finset V)) (y : ℕ) (b₁ b₂ : B) :
    (blockGraph B y).Adj b₁ b₂ ↔ b₁ ≠ b₂ ∧ #(b₁.1 ∩ b₂.1) = y := by
  rfl

/-- Decidability of adjacency in `blockGraph`. -/
scoped instance instDecidableRelBlockGraphAdj [DecidableEq V] (B : Finset (Finset V)) (y : ℕ) :
    DecidableRel (blockGraph B y).Adj :=
  fun b₁ b₂ ↦ decidable_of_iff (b₁ ≠ b₂ ∧ #(b₁.1 ∩ b₂.1) = y) (blockGraph_adj B y b₁ b₂).symm

/-- The *triangular graph* `T(v)` on `V`, defined via the canonical Johnson graph carrier
`SimpleGraph.johnsonGraph V 2`. -/
abbrev triangularGraph (V : Type*) [DecidableEq V] :
    SimpleGraph {P : Finset V // #P = 2} :=
  SimpleGraph.johnsonGraph V 2

/-- The pair-block incidence matrix `M` over `ℝ`: rows are `2`-subsets `P` of `V`, columns are
blocks `b : B`, with `(P, b)` entry `1` if `P ⊆ b` and `0` otherwise. -/
def pairBlockIncidence [DecidableEq V] (B : Finset (Finset V)) :
    Matrix {P : Finset V // #P = 2} B ℝ :=
  Matrix.of fun P b ↦ if P.1 ⊆ b.1 then 1 else 0

/-- Entry formula for `pairBlockIncidence`. -/
@[simp]
lemma pairBlockIncidence_apply [DecidableEq V] (B : Finset (Finset V))
    (P : {P : Finset V // #P = 2}) (b : B) :
    pairBlockIncidence B P b = if P.1 ⊆ b.1 then 1 else 0 := by
  rfl

/-- The point-block incidence matrix `N` over `ℝ`: rows are points `p : V`, columns are blocks
`b : B`, with `(p, b)` entry `1` if `p ∈ b` and `0` otherwise. -/
def pointBlockIncidence [DecidableEq V] (B : Finset (Finset V)) : Matrix V B ℝ :=
  Matrix.of fun p b ↦ if p ∈ b.1 then 1 else 0

/-- Entry formula for `pointBlockIncidence`. -/
@[simp]
lemma pointBlockIncidence_apply [DecidableEq V] (B : Finset (Finset V)) (p : V) (b : B) :
    pointBlockIncidence B p b = if p ∈ b.1 then 1 else 0 := by
  rfl

/-- The point-pair incidence matrix `K` over `ℝ`: rows are points `p : V`, columns are
`2`-subsets `P` of `V`, with `(p, P)` entry `1` if `p ∈ P` and `0` otherwise. -/
def pointPairIncidence (V : Type*) [DecidableEq V] :
    Matrix V {P : Finset V // #P = 2} ℝ :=
  Matrix.of fun p P ↦ if p ∈ P.1 then 1 else 0

/-- Entry formula for `pointPairIncidence`. -/
@[simp]
lemma pointPairIncidence_apply [DecidableEq V] (p : V) (P : {P : Finset V // #P = 2}) :
    pointPairIncidence V p P = if p ∈ P.1 then 1 else 0 := by
  rfl

/-- The `e`-subset-block incidence matrix `W_{e, B}` over `ℝ`: rows are `e`-subsets of `V`,
columns are blocks `b : B`, with `(E, b)` entry `1` if `E ⊆ b` and `0` otherwise. -/
def subsetBlockIncidence [DecidableEq V] (e : ℕ) (B : Finset (Finset V)) :
    Matrix {E : Finset V // #E = e} B ℝ :=
  Matrix.of fun E b ↦ if E.1 ⊆ b.1 then 1 else 0

/-- Entry formula for `subsetBlockIncidence`. -/
@[simp]
lemma subsetBlockIncidence_apply [DecidableEq V] (e : ℕ) (B : Finset (Finset V))
    (E : {E : Finset V // #E = e}) (b : B) :
    subsetBlockIncidence e B E b = if E.1 ⊆ b.1 then 1 else 0 := by
  rfl

/-- Indicator vector `f_x` on `2`-subsets of `V`: `1` if `x ∈ P` and `0` otherwise. -/
def pairPointIndicator [DecidableEq V] (x : V) : {P : Finset V // #P = 2} → ℝ :=
  fun P ↦ if x ∈ P.1 then 1 else 0

/-- Entry formula for `pairPointIndicator`. -/
@[simp]
lemma pairPointIndicator_apply [DecidableEq V] (x : V) (P : {P : Finset V // #P = 2}) :
    pairPointIndicator x P = if x ∈ P.1 then 1 else 0 := by
  rfl

/-- Indicator vector `g_x` on blocks `b : B`: `1` if `x ∈ b` and `0` otherwise. -/
def blockPointIndicator [DecidableEq V] (B : Finset (Finset V)) (x : V) : B → ℝ :=
  fun b ↦ if x ∈ b.1 then 1 else 0

/-- Entry formula for `blockPointIndicator`. -/
@[simp]
lemma blockPointIndicator_apply [DecidableEq V] (B : Finset (Finset V)) (x : V) (b : B) :
    blockPointIndicator B x b = if x ∈ b.1 then 1 else 0 := by
  rfl

/-- A block family of degree `2` has unique intersection sizes `x < y` with
`intersectionSizes B = {x, y}`. -/
lemma exists_unique_pair_of_designDegree_eq_two [DecidableEq V] {B : Finset (Finset V)}
    (hdeg : designDegree B = 2) :
    ∃ x y : ℕ, x < y ∧ intersectionSizes B = {x, y} := by
  rw [designDegree_def, card_eq_two] at hdeg
  obtain ⟨a, b, hab, heq⟩ := hdeg
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, heq⟩
  · exact ⟨b, a, hgt, by rw [heq, pair_comm]⟩

end BasicDefs

section ParameterBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every intersection size of two distinct `k`-subsets of a `v`-set lies in
`[2 * k - v, k - 1]`. -/
lemma intersectionSize_bounds {B : Finset (Finset V)} {v k m : ℕ}
    (hV : Fintype.card V = v) (hk : ∀ β ∈ B, #β = k) (hm : m ∈ intersectionSizes B) :
    2 * k ≤ m + v ∧ m < k := by
  rw [mem_intersectionSizes] at hm
  obtain ⟨B₁, hB₁, B₂, hB₂, hne, rfl⟩ := hm
  have h1 : #B₁ = k := hk B₁ hB₁
  have h2 : #B₂ = k := hk B₂ hB₂
  constructor
  · have hunion : #(B₁ ∪ B₂) ≤ v := by
      rw [← hV]
      exact (card_le_univ _).trans (by simp)
    have hci := card_union_add_card_inter B₁ B₂
    omega
  · by_contra hge
    push Not at hge
    have hle : #(B₁ ∩ B₂) ≤ #B₁ := card_le_card inter_subset_left
    have hsub1 : B₁ ⊆ B₂ := by
      have : B₁ ∩ B₂ = B₁ := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact this ▸ inter_subset_right
    exact hne (eq_of_subset_of_card_le hsub1 (by omega))

/-- The degree of a uniform family of `k`-subsets on `v` points is at most `min k (v - k)`. -/
lemma designDegree_le_min {B : Finset (Finset V)} {v k : ℕ}
    (hV : Fintype.card V = v) (hk : ∀ β ∈ B, #β = k) :
    designDegree B ≤ min k (v - k) := by
  have hsub : intersectionSizes B ⊆ Finset.Ico (2 * k - v) k := by
    intro m hm
    rw [mem_Ico]
    have ⟨hlo, hhi⟩ := intersectionSize_bounds hV hk hm
    omega
  have hcard : #(intersectionSizes B) ≤ #(Finset.Ico (2 * k - v) k) := card_le_card hsub
  rw [Nat.card_Ico] at hcard
  rw [designDegree_def]
  omega

/-- A uniform family of `k`-subsets on `v` points with degree `2` satisfies `2 ≤ k`,
`k + 2 ≤ v`, and `4 ≤ v`. -/
lemma bounds_of_designDegree_eq_two {B : Finset (Finset V)} {v k : ℕ}
    (hV : Fintype.card V = v) (hk : ∀ β ∈ B, #β = k) (hdeg : designDegree B = 2) :
    2 ≤ k ∧ k + 2 ≤ v ∧ 4 ≤ v := by
  have hle := designDegree_le_min hV hk
  rw [hdeg] at hle
  omega

/-- For a quasi-symmetric design, `2 ≤ k`, `k + 2 ≤ v`, and `4 ≤ v`. -/
lemma IsQuasiSymmetricDesign.param_bounds {B : Finset (Finset V)} {v k l : ℕ}
    (hQS : IsQuasiSymmetricDesign B v k l) :
    2 ≤ k ∧ k + 2 ≤ v ∧ 4 ≤ v :=
  bounds_of_designDegree_eq_two hQS.1.card_ground (fun _ h ↦ hQS.1.card_block h) hQS.2

/-- In a quasi-symmetric design, there exist `x < y < k` such that every pair of distinct
blocks intersects in `x` or `y` points, and both `x` and `y` occur. -/
lemma IsQuasiSymmetricDesign.exists_inter_sizes {B : Finset (Finset V)} {v k l : ℕ}
    (hQS : IsQuasiSymmetricDesign B v k l) :
    ∃ x y : ℕ, x < y ∧ y < k ∧ intersectionSizes B = {x, y} ∧
      ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y := by
  obtain ⟨x, y, hxy, heq⟩ := exists_unique_pair_of_designDegree_eq_two hQS.2
  have hy_mem : y ∈ intersectionSizes B := by rw [heq]; simp
  have hyk : y < k :=
    (intersectionSize_bounds hQS.1.card_ground (fun _ h ↦ hQS.1.card_block h) hy_mem).2
  refine ⟨x, y, hxy, hyk, heq, fun b₁ b₂ hne ↦ ?_⟩
  have hmem : #(b₁.1 ∩ b₂.1) ∈ intersectionSizes B := by
    rw [mem_intersectionSizes]
    exact ⟨b₁.1, b₁.2, b₂.1, b₂.2, Subtype.coe_ne_coe.mpr hne, rfl⟩
  rw [heq, mem_insert, mem_singleton] at hmem
  exact hmem

/-- In any `(v, k, l)`-BIBD, every point `p` satisfies
`#(B.filter (p ∈ ·)) * (k - 1) = l * (v - 1)`. -/
lemma bibd_replication_eq {B : Finset (Finset V)} {v k l : ℕ}
    (hB : B.IsBIBD v k l) (p : V) :
    #(B.filter (p ∈ ·)) * (k - 1) = l * (v - 1) := by
  have h := hB.card_filter_mem_mul_eq (by omega : 1 ≤ 2) p
  simpa using h

/-- Double-counting point-block incidences in a `(v, k, l)`-BIBD:
`#B * k = v * r` when every point lies in `r` blocks. -/
lemma bibd_card_mul_k_eq {B : Finset (Finset V)} {v k l : ℕ}
    (hB : B.IsBIBD v k l) {r : ℕ}
    (hr : ∀ p : V, #(B.filter (p ∈ ·)) = r) :
    #B * k = v * r := by
  have h1 : ∑ b ∈ B, #b = ∑ p : V, #(B.filter (p ∈ ·)) := by
    simpa [bipartiteAbove, bipartiteBelow] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (r := fun (b : Finset V) (p : V) ↦ p ∈ b) (s := B) (t := univ))
  rw [Finset.sum_const_nat (fun b hb ↦ hB.card_block hb)] at h1
  rw [Finset.sum_const_nat (fun p _ ↦ hr p)] at h1
  simpa [hB.card_ground] using h1

/-- In a `(v, k, l)`-BIBD with `2 ≤ k < v`, all points have the same replication number `r`
satisfying `l < r`, `r * (k - 1) = l * (v - 1)`, and `#B * k = v * r`. -/
lemma bibd_exists_replication {B : Finset (Finset V)} {v k l : ℕ}
    (hB : B.IsBIBD v k l) (hk : 2 ≤ k) (hkv : k < v) :
    ∃ r : ℕ, l < r ∧ r * (k - 1) = l * (v - 1) ∧ #B * k = v * r ∧
      ∀ p : V, #(B.filter (p ∈ ·)) = r := by
  have hvpos : 0 < Fintype.card V := by rw [hB.card_ground]; omega
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp hvpos
  have hall : ∀ p : V, #(B.filter (p ∈ ·)) = #(B.filter (p₀ ∈ ·)) := by
    intro p
    have h1 := bibd_replication_eq hB p
    have h2 := bibd_replication_eq hB p₀
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) (h1.trans h2.symm)
  refine ⟨#(B.filter (p₀ ∈ ·)), ?_, bibd_replication_eq hB p₀,
    bibd_card_mul_k_eq hB hall, hall⟩
  have hmul := bibd_replication_eq hB p₀
  have hl : 0 < l := hB.pos
  have hlt : k - 1 < v - 1 := by omega
  nlinarith

omit [DecidableEq V] in
/-- In a `(v, k, l)`-BIBD, `#B * k.choose 2 = l * v.choose 2`. -/
lemma bibd_card_mul_choose_two {B : Finset (Finset V)} {v k l : ℕ}
    (hB : B.IsBIBD v k l) :
    #B * k.choose 2 = l * v.choose 2 :=
  hB.card_mul_choose_eq

end ParameterBounds

end Papers.arxiv_2101_01946

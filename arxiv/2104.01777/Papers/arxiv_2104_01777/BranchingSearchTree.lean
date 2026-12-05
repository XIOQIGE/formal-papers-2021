module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01777.BridgesAndCones
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Branching Search-Tree Algorithm, Theorem 2.1, and Corollary 2.1 (Section 2)

Formalization of the top-down branching search-tree algorithm, Theorem 2.1 (`\label{tconehead}`,
`main.tex:421-495`), and Corollary 2.1 (`main.tex:499-502`) for `arXiv:2104.01777`.

## Main definitions

- `bstBranches`: the 1 or 2 branching decompositions of a sub-polygon `S` (`4 ≤ S.card`) induced
  by Theorem 1.1 (Cases B/C) or Corollary 1.1 (Case A) (`main.tex:360-377`).
- `BSTChild`: parent-child relation in the branching search tree.
- `BSTGenerated`, `BSTReachable`: sub-problems generated from the root polygon `P(n, w)`.
- `bstReachableFinset`: the finite set of all distinct sub-problems encountered in the tree.

## Main results

- `theorem_2_1`: every sub-problem generated in the branching search-tree
  algorithm is either a triangle (`S.card = 3`) or a cone (`∃ c : Cone w, c.subpolygon = S`).
- `corollary_2_1`, `corollary_2_1_isBigO`: there are at most `5 * (1 + (n - 2) ^ 2) = O(n ^ 2)`
  distinct sub-problems encountered in the branching search-tree algorithm.
-/

public section

namespace Papers.arxiv_2104_01777

/-! ### Section 1: Boundary Adjacency Inside a Sub-Polygon -/

/-- Two distinct elements `a, b` of `Fin S.card` are boundary-adjacent in `S` iff one of the
two strict arcs between `subEmb S a` and `subEmb S b` contains no vertices of `S`. -/
theorem isBoundaryAdj_subEmb_iff {n : ℕ} (S : Finset (Fin n)) (a b : Fin S.card) (hab : a ≠ b) :
    IsBoundaryAdj a b ↔
      (S ∩ strictArc (subEmb S a) (subEmb S b) = ∅) ∨
      (S ∩ strictArc (subEmb S b) (subEmb S a) = ∅) := by
  have hdir : ∀ x y : Fin S.card, x ≠ y →
      (cwDist x y = 1 ↔ S ∩ strictArc (subEmb S x) (subEmb S y) = ∅) := by
    intro x y hxy
    have hpos : 0 < cwDist x y := Nat.pos_of_ne_zero fun h ↦ hxy (cwDist_eq_zero_iff.mp h)
    constructor
    · intro hd1
      ext z
      simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
      intro hzS hz_arc
      have hz_img : z ∈ (Finset.univ : Finset (Fin S.card)).image (subEmb S) := by
        rwa [subEmb_range]
      rcases Finset.mem_image.mp hz_img with ⟨i, _, rfl⟩
      have hi := inStrictArc_iff.mp ((inStrictArc_orderEmb (subEmb S) x y i).mp hz_arc)
      omega
    · intro hempty
      by_contra hne1
      let i : Fin S.card := cwShift 1 x
      have hi_arc : InStrictArc x y i := by
        rw [inStrictArc_iff, cwDist_cwShift_self x (by have := cwDist_lt x y; omega)]
        omega
      have hmem : subEmb S i ∈ S ∩ strictArc (subEmb S x) (subEmb S y) :=
        Finset.mem_inter.mpr ⟨subEmb_mem S i,
          mem_strictArc.mpr ((inStrictArc_orderEmb (subEmb S) x y i).mpr hi_arc)⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
  rw [isBoundaryAdj_iff, hdir a b hab, hdir b a hab.symm]

theorem subEmb_surj {n : ℕ} {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) :
    ∃ i : Fin S.card, subEmb S i = x := by
  have hx' : x ∈ (Finset.univ : Finset (Fin S.card)).image (subEmb S) := by
    rwa [subEmb_range]
  rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

/-! ### Section 2: Definition of the Branching Search Tree (`main.tex:360-388`) -/

/-- The 1 or 2 branching decompositions of a sub-polygon `S` (`4 ≤ S.card`) in the
branching search-tree algorithm (`main.tex:360-377`):
- **Case A** (`v₁` adjacent in `S` to both `v₂` and `v₃`): Corollary 1.1 branches two ways,
  adding internal edge `(v₂, v₃)` or `(v₁, v₄)`.
- **Case B** (`v₁` adjacent in `S` to exactly one of `{v₂, v₃}`): Theorem 1.1 adds the single
  internal edge from `v₁` to the non-adjacent vertex in `{v₂, v₃}`.
- **Case C** (`v₁` adjacent in `S` to neither `v₂` nor `v₃`): Theorem 1.1 adds both `(v₁, v₂)`
  and `(v₁, v₃)`, creating three area-disjoint sub-polygons. -/
noncomputable def bstBranches {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) (hS : 4 ≤ S.card) :
    List (List (Finset (Fin n))) :=
  let wS := subWeight w S
  let r₁ := rankVert wS ⟨0, by omega⟩
  let r₂ := rankVert wS ⟨1, by omega⟩
  let r₃ := rankVert wS ⟨2, by omega⟩
  let r₄ := rankVert wS ⟨3, by omega⟩
  let v₁ := subEmb S r₁
  let v₂ := subEmb S r₂
  let v₃ := subEmb S r₃
  let v₄ := subEmb S r₄
  let _ : Decidable (IsBoundaryAdj r₁ r₂) := Classical.propDecidable _
  let _ : Decidable (IsBoundaryAdj r₁ r₃) := Classical.propDecidable _
  let _ : Decidable (InStrictArc v₁ v₃ v₂) := Classical.propDecidable _
  if IsBoundaryAdj r₁ r₂ ∧ IsBoundaryAdj r₁ r₃ then
    [[S ∩ cwArc v₂ v₃, S ∩ cwArc v₃ v₂],
     [S ∩ cwArc v₁ v₄, S ∩ cwArc v₄ v₁]]
  else if IsBoundaryAdj r₁ r₂ then
    [[S ∩ cwArc v₁ v₃, S ∩ cwArc v₃ v₁]]
  else if IsBoundaryAdj r₁ r₃ then
    [[S ∩ cwArc v₁ v₂, S ∩ cwArc v₂ v₁]]
  else
    let p := if InStrictArc v₁ v₃ v₂ then v₂ else v₃
    let q := if InStrictArc v₁ v₃ v₂ then v₃ else v₂
    [[S ∩ cwArc v₁ p, insert v₁ (S ∩ cwArc p q), S ∩ cwArc q v₁]]

theorem bstBranches_caseA {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) (hS : 4 ≤ S.card)
    {r₁ r₂ r₃ r₄ : Fin S.card}
    (h1 : r₁ = rankVert (subWeight w S) ⟨0, by omega⟩)
    (h2 : r₂ = rankVert (subWeight w S) ⟨1, by omega⟩)
    (h3 : r₃ = rankVert (subWeight w S) ⟨2, by omega⟩)
    (h4 : r₄ = rankVert (subWeight w S) ⟨3, by omega⟩)
    (h12 : IsBoundaryAdj r₁ r₂) (h13 : IsBoundaryAdj r₁ r₃) :
    bstBranches w S hS =
      [[S ∩ cwArc (subEmb S r₂) (subEmb S r₃), S ∩ cwArc (subEmb S r₃) (subEmb S r₂)],
       [S ∩ cwArc (subEmb S r₁) (subEmb S r₄), S ∩ cwArc (subEmb S r₄) (subEmb S r₁)]] := by
  subst h1 h2 h3 h4; unfold bstBranches; dsimp only; split_ifs with h
  · rfl
  · exact absurd ⟨h12, h13⟩ h

theorem bstBranches_caseB1 {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) (hS : 4 ≤ S.card)
    {r₁ r₂ r₃ : Fin S.card}
    (h1 : r₁ = rankVert (subWeight w S) ⟨0, by omega⟩)
    (h2 : r₂ = rankVert (subWeight w S) ⟨1, by omega⟩)
    (h3 : r₃ = rankVert (subWeight w S) ⟨2, by omega⟩)
    (h12 : IsBoundaryAdj r₁ r₂) (h13 : ¬ IsBoundaryAdj r₁ r₃) :
    bstBranches w S hS =
      [[S ∩ cwArc (subEmb S r₁) (subEmb S r₃), S ∩ cwArc (subEmb S r₃) (subEmb S r₁)]] := by
  subst h1 h2 h3; unfold bstBranches; dsimp only; split_ifs with ha
  · exact absurd ha.2 h13
  · rfl

theorem bstBranches_caseB2 {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) (hS : 4 ≤ S.card)
    {r₁ r₂ r₃ : Fin S.card}
    (h1 : r₁ = rankVert (subWeight w S) ⟨0, by omega⟩)
    (h2 : r₂ = rankVert (subWeight w S) ⟨1, by omega⟩)
    (h3 : r₃ = rankVert (subWeight w S) ⟨2, by omega⟩)
    (h12 : ¬ IsBoundaryAdj r₁ r₂) (h13 : IsBoundaryAdj r₁ r₃) :
    bstBranches w S hS =
      [[S ∩ cwArc (subEmb S r₁) (subEmb S r₂), S ∩ cwArc (subEmb S r₂) (subEmb S r₁)]] := by
  subst h1 h2 h3; unfold bstBranches; dsimp only; split_ifs with ha
  · exact absurd ha.1 h12
  · rfl

theorem bstBranches_caseC {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) (hS : 4 ≤ S.card)
    {r₁ r₂ r₃ : Fin S.card}
    (h1 : r₁ = rankVert (subWeight w S) ⟨0, by omega⟩)
    (h2 : r₂ = rankVert (subWeight w S) ⟨1, by omega⟩)
    (h3 : r₃ = rankVert (subWeight w S) ⟨2, by omega⟩)
    (h12 : ¬ IsBoundaryAdj r₁ r₂) (h13 : ¬ IsBoundaryAdj r₁ r₃) :
    (InStrictArc (subEmb S r₁) (subEmb S r₃) (subEmb S r₂) →
      bstBranches w S hS =
        [[S ∩ cwArc (subEmb S r₁) (subEmb S r₂),
          insert (subEmb S r₁) (S ∩ cwArc (subEmb S r₂) (subEmb S r₃)),
          S ∩ cwArc (subEmb S r₃) (subEmb S r₁)]]) ∧
    (¬ InStrictArc (subEmb S r₁) (subEmb S r₃) (subEmb S r₂) →
      bstBranches w S hS =
        [[S ∩ cwArc (subEmb S r₁) (subEmb S r₃),
          insert (subEmb S r₁) (S ∩ cwArc (subEmb S r₃) (subEmb S r₂)),
          S ∩ cwArc (subEmb S r₂) (subEmb S r₁)]]) := by
  subst h1 h2 h3; unfold bstBranches; dsimp only
  constructor <;> (intro harc; split_ifs with ha)
  · exact absurd ha.1 h12
  · rfl
  · exact absurd ha.1 h12
  · rfl

/-- The finite set of all immediate child sub-problems generated when expanding `S`. -/
noncomputable def bstChildrenFinset {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  if hS : 4 ≤ S.card then
    ((bstBranches w S hS).flatten).toFinset
  else
    ∅

/-- `S'` is an immediate child sub-problem of `S` in the branching search tree. -/
def BSTChild {n : ℕ} (w : Fin n → ℝ) (S S' : Finset (Fin n)) : Prop :=
  ∃ hS : 4 ≤ S.card, ∃ B ∈ bstBranches w S hS, S' ∈ B

theorem bstChild_of_mem {n : ℕ} {w : Fin n → ℝ} {S S' : Finset (Fin n)} (hS : 4 ≤ S.card)
    {B : List (Finset (Fin n))} (hB : B ∈ bstBranches w S hS) (hS' : S' ∈ B) :
    BSTChild w S S' :=
  ⟨hS, B, hB, hS'⟩

theorem mem_bstChildrenFinset_iff {n : ℕ} {w : Fin n → ℝ} {S S' : Finset (Fin n)} :
    S' ∈ bstChildrenFinset w S ↔ BSTChild w S S' := by
  unfold bstChildrenFinset BSTChild
  split_ifs with hS
  · simp [List.mem_toFinset, List.mem_flatten, hS]
  · simp [hS]

theorem card_bstChildrenFinset_le {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) :
    (bstChildrenFinset w S).card ≤ 4 := by
  unfold bstChildrenFinset
  split_ifs with hS
  · calc ((bstBranches w S hS).flatten.toFinset).card
        ≤ (bstBranches w S hS).flatten.length := List.toFinset_card_le _
      _ ≤ 4 := by
        unfold bstBranches
        dsimp only
        split_ifs <;> simp
  · simp

/-- `BSTGenerated w S` holds if `S` is a sub-problem generated (as a proper descendant of the root
`Finset.univ`) in the branching search-tree algorithm (`main.tex:421-425`). -/
inductive BSTGenerated {n : ℕ} (w : Fin n → ℝ) : Finset (Fin n) → Prop
  | base {S : Finset (Fin n)} : BSTChild w Finset.univ S → BSTGenerated w S
  | step {S S' : Finset (Fin n)} : BSTGenerated w S → BSTChild w S S' → BSTGenerated w S'

/-- `BSTReachable w S` holds if `S` is either the root `Finset.univ` or generated in the tree. -/
def BSTReachable {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  S = Finset.univ ∨ BSTGenerated w S

theorem bstReachable_root {n : ℕ} (w : Fin n → ℝ) : BSTReachable w Finset.univ :=
  Or.inl rfl

theorem bstReachable_step {n : ℕ} {w : Fin n → ℝ} {S S' : Finset (Fin n)}
    (hR : BSTReachable w S) (hC : BSTChild w S S') : BSTReachable w S' := by
  rcases hR with rfl | hG
  · exact Or.inr (BSTGenerated.base hC)
  · exact Or.inr (BSTGenerated.step hG hC)

/-! ### Section 3: Helper Lemmas for Theorem 2.1 -/

private theorem isTriangle_or_cone_of_cwArc {n : ℕ} {w : Fin n → ℝ} {u v : Fin n}
    (hdist : 2 ≤ cwDist u v)
    (hmin : ∀ x : Fin n, InStrictArc u v x → w u < w x ∧ w v < w x) :
    (cwArc u v).card = 3 ∨ ∃ c : Cone w, c.subpolygon = cwArc u v := by
  right
  exact ⟨⟨u, v, none, isBridge_iff.mpr ⟨hdist, hmin⟩, fun _ h ↦ by simp at h⟩,
    Cone.subpolygon_none _ rfl⟩

private theorem isTriangle_or_cone_of_insert_cwArc {n : ℕ} {w : Fin n → ℝ} {u v z : Fin n}
    (huv : u ≠ v) (hz_arc : InStrictArc v u z) (hzu : w z < w u) (hzv : w z < w v)
    (hmin : ∀ x : Fin n, InStrictArc u v x → w u < w x ∧ w v < w x) :
    (insert z (cwArc u v)).card = 3 ∨ ∃ c : Cone w, c.subpolygon = insert z (cwArc u v) := by
  have hpos : 0 < cwDist u v := Nat.pos_of_ne_zero fun h ↦ huv (cwDist_eq_zero_iff.mp h)
  by_cases hd1 : cwDist u v = 1
  · left
    have hz_not : z ∉ cwArc u v := not_mem_cwArc_of_inStrictArc huv hz_arc
    rw [Finset.card_insert_of_notMem hz_not, card_cwArc, hd1]
  · right
    refine ⟨⟨u, v, some z, isBridge_iff.mpr ⟨by omega, hmin⟩, fun z' h ↦ ?_⟩,
      Cone.subpolygon_some _ rfl⟩
    cases h
    exact ⟨hz_arc, hzu, hzv⟩

/-- If `cwDist z u = 1`, `u ≠ v`, and `z ≠ v`, then `cwArc z v = insert z (cwArc u v)` and
`InStrictArc v u z`. -/
private theorem cwArc_of_cwNext_left {n : ℕ} {z u v : Fin n}
    (hzu : cwDist z u = 1) (huv : u ≠ v) (hzv : z ≠ v) :
    cwArc z v = insert z (cwArc u v) ∧ InStrictArc v u z := by
  have hzu_ne : z ≠ u := fun h ↦ by rw [h, cwDist_self] at hzu; omega
  have hzv_pos : 0 < cwDist z v := Nat.pos_of_ne_zero fun h ↦ hzv (cwDist_eq_zero_iff.mp h)
  have hzv_ne1 : cwDist z v ≠ 1 := fun h ↦
    huv (by rw [← cwShift_cwDist z u, hzu, ← h, cwShift_cwDist])
  have hu_in : InStrictArc z v u := inStrictArc_iff.mpr ⟨by omega, by omega⟩
  have hsum := cwDist_add_of_inStrictArc hu_in
  have hzu_n := cwDist_add_symm hzu_ne
  have huv_n := cwDist_add_symm huv
  have hzv_n := cwDist_add_symm hzv
  have hvz_pos : 0 < cwDist v z := Nat.pos_of_ne_zero fun h ↦ hzv.symm (cwDist_eq_zero_iff.mp h)
  have hz_arc : InStrictArc v u z := inStrictArc_iff.mpr ⟨by omega, by omega⟩
  refine ⟨?_, hz_arc⟩
  ext x
  simp only [Finset.mem_insert]
  constructor
  · intro hx
    by_cases hxz : x = z
    · exact Or.inl hxz
    · right
      by_cases hxu : x = u
      · rw [hxu, mem_cwArc, cwDist_self]; exact Nat.zero_le _
      · by_cases hxv : x = v
        · rw [hxv, mem_cwArc]
        · have hx_in : InStrictArc z v x := inStrictArc_of_mem_cwArc_ne hx hxz hxv
          have hx_ge : 1 < cwDist z x := by
            have h1 := (inStrictArc_iff.mp hx_in).1
            have hne : cwDist z x ≠ 1 := fun h ↦ hxu (by
              rw [← cwShift_cwDist z x, h, ← hzu, cwShift_cwDist])
            omega
          exact mem_cwArc_of_inStrictArc (inStrictArc_right_of_lt_cwDist hu_in hx_in (by omega))
  · rintro (rfl | hx)
    · rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _
    · exact (Finset.mem_inter.mp ((cwArc_inter_cwArc_right hu_in).symm ▸ hx)).1

/-- Symmetric helper: if `cwDist v z = 1`, `u ≠ v`, and `u ≠ z`, then
`cwArc u z = insert z (cwArc u v)` and `InStrictArc v u z`. -/
private theorem cwArc_of_cwPrev_right {n : ℕ} {u v z : Fin n}
    (hvz : cwDist v z = 1) (huv : u ≠ v) (huz : u ≠ z) :
    cwArc u z = insert z (cwArc u v) ∧ InStrictArc v u z := by
  have hvz_ne : v ≠ z := fun h ↦ by rw [h, cwDist_self] at hvz; omega
  have huv_n := cwDist_add_symm huv
  have huz_n := cwDist_add_symm huz
  have hvz_n := cwDist_add_symm hvz_ne
  have hzu_pos : 0 < cwDist z u := Nat.pos_of_ne_zero fun h ↦ huz.symm (cwDist_eq_zero_iff.mp h)
  have hvu_ne1 : cwDist v u ≠ 1 := fun h ↦
    huz (by rw [← cwShift_cwDist v z, hvz, ← h, cwShift_cwDist])
  have hvu_pos : 0 < cwDist v u := Nat.pos_of_ne_zero fun h ↦ huv.symm (cwDist_eq_zero_iff.mp h)
  have hz_arc : InStrictArc v u z := inStrictArc_iff.mpr ⟨by omega, by omega⟩
  have hsum := cwDist_add_of_inStrictArc hz_arc
  have hv_in : InStrictArc u z v := by
    have huv_pos : 0 < cwDist u v := Nat.pos_of_ne_zero fun h ↦ huv (cwDist_eq_zero_iff.mp h)
    exact inStrictArc_iff.mpr ⟨by omega, by omega⟩
  refine ⟨?_, hz_arc⟩
  ext x
  simp only [Finset.mem_insert]
  constructor
  · intro hx
    by_cases hxz : x = z
    · exact Or.inl hxz
    · right
      have hle := mem_cwArc.mp hx
      have hne : cwDist u x ≠ cwDist u z := fun h ↦ hxz (by
        rw [← cwShift_cwDist u x, h, cwShift_cwDist])
      rw [mem_cwArc]; omega
  · rintro (rfl | hx)
    · rw [mem_cwArc]
    · exact (Finset.mem_inter.mp ((cwArc_inter_cwArc_left hv_in).symm ▸ hx)).1

/-- Uniqueness of the 1st, 2nd, 3rd smallest-weight vertices. -/
theorem rankVert_zero_eq_of_isMin {m : ℕ} (hm : 1 ≤ m) {g : Fin m → ℝ}
    (hg : Function.Injective g) {a : Fin m} (ha : IsMinVert g a) :
    rankVert g ⟨0, by omega⟩ = a := by
  by_contra hne
  have h1 := isMinVert_iff.mp (rankVert_isMinVert hm hg) a (Ne.symm hne)
  have h2 := isMinVert_iff.mp ha (rankVert g ⟨0, by omega⟩) hne
  linarith

theorem rankVert_one_eq_of_isSecond {m : ℕ} (hm : 2 ≤ m) {g : Fin m → ℝ}
    (hg : Function.Injective g) {a b : Fin m} (ha : rankVert g ⟨0, by omega⟩ = a)
    (hb : IsSecondMinVert g a b) :
    rankVert g ⟨1, by omega⟩ = b := by
  by_contra hne
  have h1' := isSecondMinVert_iff.mp (rankVert_isSecondMinVert hm hg)
  rw [ha] at h1'
  have hb' := isSecondMinVert_iff.mp hb
  have h1 := h1'.2 b hb'.1 (Ne.symm hne)
  have h2 := hb'.2 (rankVert g ⟨1, by omega⟩) h1'.1 hne
  linarith

theorem rankVert_two_eq_of_isThird {m : ℕ} (hm : 3 ≤ m) {g : Fin m → ℝ}
    (hg : Function.Injective g) {a b c : Fin m} (ha : rankVert g ⟨0, by omega⟩ = a)
    (hb : rankVert g ⟨1, by omega⟩ = b) (hc : IsThirdMinVert g a b c) :
    rankVert g ⟨2, by omega⟩ = c := by
  by_contra hne
  have h1' := isThirdMinVert_iff.mp (rankVert_isThirdMinVert hm hg)
  rw [ha, hb] at h1'
  have hc' := isThirdMinVert_iff.mp hc
  have h1 := h1'.2.2 c hc'.1 hc'.2.1 (Ne.symm hne)
  have h2 := hc'.2.2 (rankVert g ⟨2, by omega⟩) h1'.1 h1'.2.1 hne
  linarith

/-- Base step of Theorem 2.1 (`main.tex:428-466`): every child of `Finset.univ` is either a
triangle or a cone. -/
private theorem bstChild_univ_isTriangle_or_cone {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) {S' : Finset (Fin n)} (hchild : BSTChild w Finset.univ S') :
    S'.card = 3 ∨ ∃ c : Cone w, c.subpolygon = S' := by
  rcases hchild with ⟨hS, B, hB, hS'⟩
  have hcardU : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  let e := subEmb (Finset.univ : Finset (Fin n))
  let wS := subWeight w (Finset.univ : Finset (Fin n))
  have hwS : Function.Injective wS := subWeight_injective hw _
  let r₁ := rankVert wS ⟨0, by omega⟩
  let r₂ := rankVert wS ⟨1, by omega⟩
  let r₃ := rankVert wS ⟨2, by omega⟩
  let r₄ := rankVert wS ⟨3, by omega⟩
  let v₁ := e r₁; let v₂ := e r₂; let v₃ := e r₃; let v₄ := e r₄
  have hr₁ := isMinVert_iff.mp (rankVert_isMinVert (by omega) hwS)
  have hr₂ := isSecondMinVert_iff.mp (rankVert_isSecondMinVert (by omega) hwS)
  have hr₃ := isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)
  have hr₄ := isFourthMinVert_iff.mp (rankVert_isFourthMinVert (by omega) hwS)
  have hsurj : ∀ x : Fin n, ∃ i : Fin (Finset.univ : Finset (Fin n)).card, e i = x :=
    fun x ↦ subEmb_surj (Finset.mem_univ x)
  have hv1_lt : ∀ x : Fin n, x ≠ v₁ → w v₁ < w x := by
    intro x hx; obtain ⟨i, rfl⟩ := hsurj x
    have h := hr₁ i (fun h ↦ hx (congrArg e h))
    dsimp only [wS] at h; rw [subWeight_apply, subWeight_apply] at h; exact h
  have hv2_ne1 : v₂ ≠ v₁ := e.injective.ne hr₂.1
  have hv2_lt : ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → w v₂ < w x := by
    intro x hx1 hx2; obtain ⟨i, rfl⟩ := hsurj x
    have h := hr₂.2 i (fun h ↦ hx1 (congrArg e h)) (fun h ↦ hx2 (congrArg e h))
    dsimp only [wS] at h; rw [subWeight_apply, subWeight_apply] at h; exact h
  have hv3_ne1 : v₃ ≠ v₁ := e.injective.ne hr₃.1
  have hv3_ne2 : v₃ ≠ v₂ := e.injective.ne hr₃.2.1
  have hv3_lt : ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → x ≠ v₃ → w v₃ < w x := by
    intro x hx1 hx2 hx3; obtain ⟨i, rfl⟩ := hsurj x
    have h := hr₃.2.2 i (fun h ↦ hx1 (congrArg e h)) (fun h ↦ hx2 (congrArg e h))
      (fun h ↦ hx3 (congrArg e h))
    dsimp only [wS] at h; rw [subWeight_apply, subWeight_apply] at h; exact h
  have hv4_ne1 : v₄ ≠ v₁ := e.injective.ne hr₄.1
  have hv4_ne2 : v₄ ≠ v₂ := e.injective.ne hr₄.2.1
  have hv4_ne3 : v₄ ≠ v₃ := e.injective.ne hr₄.2.2.1
  have hv4_lt : ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → x ≠ v₃ → x ≠ v₄ → w v₄ < w x := by
    intro x hx1 hx2 hx3 hx4; obtain ⟨i, rfl⟩ := hsurj x
    have h := hr₄.2.2.2 i (fun h ↦ hx1 (congrArg e h)) (fun h ↦ hx2 (congrArg e h))
      (fun h ↦ hx3 (congrArg e h)) (fun h ↦ hx4 (congrArg e h))
    dsimp only [wS] at h; rw [subWeight_apply, subWeight_apply] at h; exact h
  have hadj_iff : ∀ a b : Fin (Finset.univ : Finset (Fin n)).card, a ≠ b →
      (IsBoundaryAdj a b ↔ IsBoundaryAdj (e a) (e b)) := by
    intro a b hab
    rw [isBoundaryAdj_subEmb_iff Finset.univ a b hab]
    have hst : ∀ x y : Fin n, x ≠ y → (Finset.univ ∩ strictArc x y = ∅ ↔ cwDist x y = 1) := by
      intro x y hxy
      rw [Finset.univ_inter]
      have hpos : 0 < cwDist x y := Nat.pos_of_ne_zero fun h ↦ hxy (cwDist_eq_zero_iff.mp h)
      rw [← Finset.card_eq_zero, card_strictArc hxy]; omega
    rw [hst _ _ (e.injective.ne hab), hst _ _ (e.injective.ne hab.symm), isBoundaryAdj_iff]
  unfold bstBranches at hB
  dsimp only at hB
  simp only [Finset.univ_inter] at hB
  split_ifs at hB with hA hB1 hB2 h23
  · -- Case A: `v₁` is boundary-adjacent to both `v₂` and `v₃`.
    have h12 : IsBoundaryAdj v₁ v₂ := (hadj_iff r₁ r₂ hr₂.1.symm).mp hA.1
    have h13 : IsBoundaryAdj v₁ v₃ := (hadj_iff r₁ r₃ hr₃.1.symm).mp hA.2
    have horder : (cwDist v₁ v₂ = 1 ∧ cwDist v₃ v₁ = 1) ∨
        (cwDist v₁ v₃ = 1 ∧ cwDist v₂ v₁ = 1) := by
      rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h12 with h2 | h2 <;>
      rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h13 with h3 | h3
      · exfalso; exact hv3_ne2 (h3.trans h2.symm)
      · left; exact ⟨h2 ▸ cwDist_cwNext (by omega) v₁, h3 ▸ cwDist_cwPrev_self (by omega) v₁⟩
      · right; exact ⟨h3 ▸ cwDist_cwNext (by omega) v₁, h2 ▸ cwDist_cwPrev_self (by omega) v₁⟩
      · exfalso; exact hv3_ne2 (h3.trans h2.symm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · -- Branch 1: `cwArc v₂ v₃` and `cwArc v₃ v₂`.
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
      rcases horder with ⟨d12, d31⟩ | ⟨d13, d21⟩
      · have d32 : cwDist v₃ v₂ = 2 := by
          have h2 : cwNext v₃ = v₁ := ((cwDist_eq_one_iff (by omega)).mp d31).symm
          have h1 : cwNext v₁ = v₂ := ((cwDist_eq_one_iff (by omega)).mp d12).symm
          have hprev : cwPrev v₁ = v₃ := by rw [← h2, cwPrev_cwNext]
          rw [← hprev, ← h1]; exact Triangulation.cwDist_prev_next (by omega) v₁
        have hsum23 := cwDist_add_symm hv3_ne2.symm
        rcases hS' with rfl | rfl
        · change (cwArc v₂ v₃).card = 3 ∨ _
          apply isTriangle_or_cone_of_cwArc (by omega)
          intro x hx
          have hx1 : x ≠ v₁ := fun h ↦ by
            subst h
            have h1_in : InStrictArc v₃ v₂ v₁ := inStrictArc_iff.mpr ⟨by omega, by omega⟩
            exact not_inStrictArc_of_mem_cwArc hv3_ne2 (mem_cwArc_of_inStrictArc h1_in) hx
          exact ⟨hv2_lt x hx1 (inStrictArc_ne_left hx),
            hv3_lt x hx1 (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩
        · change (cwArc v₃ v₂).card = 3 ∨ _; left; rw [card_cwArc, d32]
      · have d23 : cwDist v₂ v₃ = 2 := by
          have h2 : cwNext v₂ = v₁ := ((cwDist_eq_one_iff (by omega)).mp d21).symm
          have h1 : cwNext v₁ = v₃ := ((cwDist_eq_one_iff (by omega)).mp d13).symm
          have hprev : cwPrev v₁ = v₂ := by rw [← h2, cwPrev_cwNext]
          rw [← hprev, ← h1]; exact Triangulation.cwDist_prev_next (by omega) v₁
        have hsum23 := cwDist_add_symm hv3_ne2.symm
        rcases hS' with rfl | rfl
        · change (cwArc v₂ v₃).card = 3 ∨ _; left; rw [card_cwArc, d23]
        · change (cwArc v₃ v₂).card = 3 ∨ _
          apply isTriangle_or_cone_of_cwArc (by omega)
          intro x hx
          have hx1 : x ≠ v₁ := fun h ↦ by
            subst h
            have h1_in : InStrictArc v₂ v₃ v₁ := inStrictArc_iff.mpr ⟨by omega, by omega⟩
            exact not_inStrictArc_of_mem_cwArc hv3_ne2.symm (mem_cwArc_of_inStrictArc h1_in) hx
          exact ⟨hv3_lt x hx1 (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
            hv2_lt x hx1 (inStrictArc_ne_right hx)⟩
    · -- Branch 2: `cwArc v₁ v₄` and `cwArc v₄ v₁`.
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
      rcases horder with ⟨d12, d31⟩ | ⟨d13, d21⟩
      · rcases hS' with rfl | rfl
        · change (cwArc v₁ v₄).card = 3 ∨ _
          obtain ⟨heq, hz_arc⟩ := cwArc_of_cwNext_left d12 hv4_ne2.symm hv4_ne1.symm
          rw [heq]
          apply isTriangle_or_cone_of_insert_cwArc hv4_ne2.symm hz_arc
            (hv1_lt v₂ hv2_ne1) (hv1_lt v₄ hv4_ne1)
          intro x hx
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv4_ne2
            (mem_cwArc_of_inStrictArc hz_arc) (h ▸ hx)
          have hx3 : x ≠ v₃ := fun h ↦ by
            subst h
            have h3' := cwArc_of_cwPrev_right d31 hv4_ne3 hv4_ne1
            have h3_in : InStrictArc v₄ v₁ v₃ := inStrictArc_of_mem_cwArc_ne
              (by rw [h3'.1]; exact Finset.mem_insert_of_mem (by rw [mem_cwArc]))
              hv4_ne3.symm hv3_ne1
            exact not_inStrictArc_of_mem_cwArc hv4_ne2
              (mem_cwArc_of_inStrictArc (inStrictArc_trans_left hz_arc h3_in)) hx
          exact ⟨hv2_lt x hx1 (inStrictArc_ne_left hx),
            hv4_lt x hx1 (inStrictArc_ne_left hx) hx3 (inStrictArc_ne_right hx)⟩
        · change (cwArc v₄ v₁).card = 3 ∨ _
          obtain ⟨heq, hz_arc⟩ := cwArc_of_cwPrev_right d31 hv4_ne3 hv4_ne1
          rw [heq]
          apply isTriangle_or_cone_of_insert_cwArc hv4_ne3 hz_arc
            (hv1_lt v₄ hv4_ne1) (hv1_lt v₃ hv3_ne1)
          intro x hx
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv4_ne3.symm
            (mem_cwArc_of_inStrictArc hz_arc) (h ▸ hx)
          have hx2 : x ≠ v₂ := fun h ↦ by
            subst h
            have h2' := cwArc_of_cwNext_left d12 hv4_ne2.symm hv4_ne1.symm
            have h2_in : InStrictArc v₁ v₄ v₂ := inStrictArc_of_mem_cwArc_ne
              (by
                rw [h2'.1]
                exact Finset.mem_insert_of_mem
                  (by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _))
              hv2_ne1 hv4_ne2.symm
            exact not_inStrictArc_of_mem_cwArc hv4_ne3.symm
              (mem_cwArc_of_inStrictArc (inStrictArc_trans_right hz_arc h2_in)) hx
          exact ⟨hv4_lt x hx1 hx2 (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
            hv3_lt x hx1 hx2 (inStrictArc_ne_right hx)⟩
      · rcases hS' with rfl | rfl
        · change (cwArc v₁ v₄).card = 3 ∨ _
          obtain ⟨heq, hz_arc⟩ := cwArc_of_cwNext_left d13 hv4_ne3.symm hv4_ne1.symm
          rw [heq]
          apply isTriangle_or_cone_of_insert_cwArc hv4_ne3.symm hz_arc
            (hv1_lt v₃ hv3_ne1) (hv1_lt v₄ hv4_ne1)
          intro x hx
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv4_ne3
            (mem_cwArc_of_inStrictArc hz_arc) (h ▸ hx)
          have hx2 : x ≠ v₂ := fun h ↦ by
            subst h
            have h2' := cwArc_of_cwPrev_right d21 hv4_ne2 hv4_ne1
            have h2_in : InStrictArc v₄ v₁ v₂ := inStrictArc_of_mem_cwArc_ne
              (by rw [h2'.1]; exact Finset.mem_insert_of_mem (by rw [mem_cwArc]))
              hv4_ne2.symm hv2_ne1
            exact not_inStrictArc_of_mem_cwArc hv4_ne3
              (mem_cwArc_of_inStrictArc (inStrictArc_trans_left hz_arc h2_in)) hx
          exact ⟨hv3_lt x hx1 hx2 (inStrictArc_ne_left hx),
            hv4_lt x hx1 hx2 (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩
        · change (cwArc v₄ v₁).card = 3 ∨ _
          obtain ⟨heq, hz_arc⟩ := cwArc_of_cwPrev_right d21 hv4_ne2 hv4_ne1
          rw [heq]
          apply isTriangle_or_cone_of_insert_cwArc hv4_ne2 hz_arc
            (hv1_lt v₄ hv4_ne1) (hv1_lt v₂ hv2_ne1)
          intro x hx
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv4_ne2.symm
            (mem_cwArc_of_inStrictArc hz_arc) (h ▸ hx)
          have hx3 : x ≠ v₃ := fun h ↦ by
            subst h
            have h3' := cwArc_of_cwNext_left d13 hv4_ne3.symm hv4_ne1.symm
            have h3_in : InStrictArc v₁ v₄ v₃ := inStrictArc_of_mem_cwArc_ne
              (by
                rw [h3'.1]
                exact Finset.mem_insert_of_mem
                  (by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _))
              hv3_ne1 hv4_ne3.symm
            exact not_inStrictArc_of_mem_cwArc hv4_ne2.symm
              (mem_cwArc_of_inStrictArc (inStrictArc_trans_right hz_arc h3_in)) hx
          exact ⟨hv4_lt x hx1 (inStrictArc_ne_right hx) hx3 (inStrictArc_ne_left hx),
            hv2_lt x hx1 (inStrictArc_ne_right hx)⟩
  · -- Case B1: `v₁` adjacent to `v₂`, not to `v₃`.
    have h12 : IsBoundaryAdj v₁ v₂ := (hadj_iff r₁ r₂ hr₂.1.symm).mp hB1
    have h13_not : ¬ IsBoundaryAdj v₁ v₃ := fun h ↦ hA ⟨hB1, (hadj_iff r₁ r₃ hr₃.1.symm).mpr h⟩
    have h13_dist : 2 ≤ cwDist v₁ v₃ ∧ 2 ≤ cwDist v₃ v₁ := by
      have hpos1 : 0 < cwDist v₁ v₃ :=
        Nat.pos_of_ne_zero fun h ↦ hv3_ne1.symm (cwDist_eq_zero_iff.mp h)
      have hpos2 : 0 < cwDist v₃ v₁ :=
        Nat.pos_of_ne_zero fun h ↦ hv3_ne1 (cwDist_eq_zero_iff.mp h)
      rw [isBoundaryAdj_iff] at h13_not; push Not at h13_not; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
    rcases isBoundaryAdj_iff.mp h12 with d12 | d21
    · rcases hS' with rfl | rfl
      · change (cwArc v₁ v₃).card = 3 ∨ _
        obtain ⟨heq, hz_arc⟩ := cwArc_of_cwNext_left d12 hv3_ne2.symm hv3_ne1.symm
        rw [heq]
        apply isTriangle_or_cone_of_insert_cwArc hv3_ne2.symm hz_arc
          (hv1_lt v₂ hv2_ne1) (hv1_lt v₃ hv3_ne1)
        intro x hx
        have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2
          (mem_cwArc_of_inStrictArc hz_arc) (h ▸ hx)
        exact ⟨hv2_lt x hx1 (inStrictArc_ne_left hx),
          hv3_lt x hx1 (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩
      · change (cwArc v₃ v₁).card = 3 ∨ _
        apply isTriangle_or_cone_of_cwArc h13_dist.2
        intro x hx
        have hx2 : x ≠ v₂ := fun h ↦ by
          subst h
          have h2_in : InStrictArc v₁ v₃ v₂ := inStrictArc_iff.mpr ⟨by omega, by omega⟩
          exact not_inStrictArc_of_mem_cwArc hv3_ne1.symm (mem_cwArc_of_inStrictArc h2_in) hx
        exact ⟨hv3_lt x (inStrictArc_ne_right hx) hx2 (inStrictArc_ne_left hx),
          hv1_lt x (inStrictArc_ne_right hx)⟩
    · rcases hS' with rfl | rfl
      · change (cwArc v₁ v₃).card = 3 ∨ _
        apply isTriangle_or_cone_of_cwArc h13_dist.1
        intro x hx
        have hx2 : x ≠ v₂ := fun h ↦ by
          subst h
          have h2' := cwArc_of_cwPrev_right d21 hv3_ne2 hv3_ne1
          have h2_in : InStrictArc v₃ v₁ v₂ := inStrictArc_of_mem_cwArc_ne
            (by rw [h2'.1]; exact Finset.mem_insert_of_mem (by rw [mem_cwArc]))
            hv3_ne2.symm hv2_ne1
          exact not_inStrictArc_of_mem_cwArc hv3_ne1 (mem_cwArc_of_inStrictArc h2_in) hx
        exact ⟨hv1_lt x (inStrictArc_ne_left hx),
          hv3_lt x (inStrictArc_ne_left hx) hx2 (inStrictArc_ne_right hx)⟩
      · change (cwArc v₃ v₁).card = 3 ∨ _
        obtain ⟨heq, hz_arc⟩ := cwArc_of_cwPrev_right d21 hv3_ne2 hv3_ne1
        rw [heq]
        apply isTriangle_or_cone_of_insert_cwArc hv3_ne2 hz_arc
          (hv1_lt v₃ hv3_ne1) (hv1_lt v₂ hv2_ne1)
        intro x hx
        have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2.symm
          (mem_cwArc_of_inStrictArc hz_arc) (h ▸ hx)
        exact ⟨hv3_lt x hx1 (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
          hv2_lt x hx1 (inStrictArc_ne_right hx)⟩
  · -- Case B2: `v₁` adjacent to `v₃`, not to `v₂`.
    have h13 : IsBoundaryAdj v₁ v₃ := (hadj_iff r₁ r₃ hr₃.1.symm).mp hB2
    have h12_not : ¬ IsBoundaryAdj v₁ v₂ := fun h ↦ hB1 ((hadj_iff r₁ r₂ hr₂.1.symm).mpr h)
    have h12_dist : 2 ≤ cwDist v₁ v₂ ∧ 2 ≤ cwDist v₂ v₁ := by
      have hpos1 : 0 < cwDist v₁ v₂ :=
        Nat.pos_of_ne_zero fun h ↦ hv2_ne1.symm (cwDist_eq_zero_iff.mp h)
      have hpos2 : 0 < cwDist v₂ v₁ :=
        Nat.pos_of_ne_zero fun h ↦ hv2_ne1 (cwDist_eq_zero_iff.mp h)
      rw [isBoundaryAdj_iff] at h12_not; push Not at h12_not; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
    rcases isBoundaryAdj_iff.mp h13 with d13 | d31
    · rcases hS' with rfl | rfl
      · change (cwArc v₁ v₂).card = 3 ∨ _
        obtain ⟨heq, hz_arc⟩ := cwArc_of_cwNext_left d13 hv3_ne2 hv2_ne1.symm
        rw [heq]
        apply isTriangle_or_cone_of_insert_cwArc hv3_ne2 hz_arc
          (hv1_lt v₃ hv3_ne1) (hv1_lt v₂ hv2_ne1)
        intro x hx
        have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2.symm
          (mem_cwArc_of_inStrictArc hz_arc) (h ▸ hx)
        exact ⟨hv3_lt x hx1 (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
          hv2_lt x hx1 (inStrictArc_ne_right hx)⟩
      · change (cwArc v₂ v₁).card = 3 ∨ _
        apply isTriangle_or_cone_of_cwArc h12_dist.2
        intro x hx
        have hx3 : x ≠ v₃ := fun h ↦ by
          subst h
          have h3_in : InStrictArc v₁ v₂ v₃ := inStrictArc_iff.mpr ⟨by omega, by omega⟩
          exact not_inStrictArc_of_mem_cwArc hv2_ne1.symm (mem_cwArc_of_inStrictArc h3_in) hx
        exact ⟨hv2_lt x (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
          hv1_lt x (inStrictArc_ne_right hx)⟩
    · rcases hS' with rfl | rfl
      · change (cwArc v₁ v₂).card = 3 ∨ _
        apply isTriangle_or_cone_of_cwArc h12_dist.1
        intro x hx
        have hx3 : x ≠ v₃ := fun h ↦ by
          subst h
          have h3' := cwArc_of_cwPrev_right d31 hv3_ne2.symm hv2_ne1
          have h3_in : InStrictArc v₂ v₁ v₃ := inStrictArc_of_mem_cwArc_ne
            (by rw [h3'.1]; exact Finset.mem_insert_of_mem (by rw [mem_cwArc]))
            hv3_ne2 hv3_ne1
          exact not_inStrictArc_of_mem_cwArc hv2_ne1 (mem_cwArc_of_inStrictArc h3_in) hx
        exact ⟨hv1_lt x (inStrictArc_ne_left hx),
          hv2_lt x (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩
      · change (cwArc v₂ v₁).card = 3 ∨ _
        obtain ⟨heq, hz_arc⟩ := cwArc_of_cwPrev_right d31 hv3_ne2.symm hv2_ne1
        rw [heq]
        apply isTriangle_or_cone_of_insert_cwArc hv3_ne2.symm hz_arc
          (hv1_lt v₂ hv2_ne1) (hv1_lt v₃ hv3_ne1)
        intro x hx
        have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2
          (mem_cwArc_of_inStrictArc hz_arc) (h ▸ hx)
        exact ⟨hv2_lt x hx1 (inStrictArc_ne_left hx),
          hv3_lt x hx1 (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩
  · -- Case C1: `v₁` adjacent to neither `v₂` nor `v₃`, with `InStrictArc v₁ v₃ v₂`.
    change InStrictArc v₁ v₃ v₂ at h23
    have h12_not : ¬ IsBoundaryAdj v₁ v₂ := fun h ↦ hB1 ((hadj_iff r₁ r₂ hr₂.1.symm).mpr h)
    have h13_not : ¬ IsBoundaryAdj v₁ v₃ := fun h ↦ hB2 ((hadj_iff r₁ r₃ hr₃.1.symm).mpr h)
    have h12_dist : 2 ≤ cwDist v₁ v₂ ∧ 2 ≤ cwDist v₂ v₁ := by
      have hpos1 : 0 < cwDist v₁ v₂ :=
        Nat.pos_of_ne_zero fun h ↦ hv2_ne1.symm (cwDist_eq_zero_iff.mp h)
      have hpos2 : 0 < cwDist v₂ v₁ :=
        Nat.pos_of_ne_zero fun h ↦ hv2_ne1 (cwDist_eq_zero_iff.mp h)
      rw [isBoundaryAdj_iff] at h12_not; push Not at h12_not; omega
    have h13_dist : 2 ≤ cwDist v₁ v₃ ∧ 2 ≤ cwDist v₃ v₁ := by
      have hpos1 : 0 < cwDist v₁ v₃ :=
        Nat.pos_of_ne_zero fun h ↦ hv3_ne1.symm (cwDist_eq_zero_iff.mp h)
      have hpos2 : 0 < cwDist v₃ v₁ :=
        Nat.pos_of_ne_zero fun h ↦ hv3_ne1 (cwDist_eq_zero_iff.mp h)
      rw [isBoundaryAdj_iff] at h13_not; push Not at h13_not; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
    have h1_in_32 : InStrictArc v₃ v₂ v₁ := by
      have h1 := cwDist_add_of_inStrictArc h23
      have h2 := cwDist_add_symm hv3_ne2.symm
      have h3 := cwDist_add_symm hv3_ne1
      have h4 := cwDist_add_symm hv2_ne1
      have h23_pos : 0 < cwDist v₂ v₃ :=
        Nat.pos_of_ne_zero fun h ↦ hv3_ne2.symm (cwDist_eq_zero_iff.mp h)
      exact inStrictArc_iff.mpr ⟨by omega, by omega⟩
    rcases hS' with rfl | rfl | rfl
    · change (cwArc v₁ v₂).card = 3 ∨ _
      apply isTriangle_or_cone_of_cwArc h12_dist.1
      intro x hx
      exact ⟨hv1_lt x (inStrictArc_ne_left hx),
        hv2_lt x (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩
    · change (insert v₁ (cwArc v₂ v₃)).card = 3 ∨ _
      apply isTriangle_or_cone_of_insert_cwArc hv3_ne2.symm h1_in_32
        (hv1_lt v₂ hv2_ne1) (hv1_lt v₃ hv3_ne1)
      intro x hx
      have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2
        (mem_cwArc_of_inStrictArc h1_in_32) (h ▸ hx)
      exact ⟨hv2_lt x hx1 (inStrictArc_ne_left hx),
        hv3_lt x hx1 (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩
    · change (cwArc v₃ v₁).card = 3 ∨ _
      apply isTriangle_or_cone_of_cwArc h13_dist.2
      intro x hx
      have hx2 : x ≠ v₂ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne1.symm
        (mem_cwArc_of_inStrictArc h23) (h ▸ hx)
      exact ⟨hv3_lt x (inStrictArc_ne_right hx) hx2 (inStrictArc_ne_left hx),
        hv1_lt x (inStrictArc_ne_right hx)⟩
  · -- Case C2: `v₁` adjacent to neither `v₂` nor `v₃`, with `¬ InStrictArc v₁ v₃ v₂`.
    change ¬ InStrictArc v₁ v₃ v₂ at h23
    have h12_not : ¬ IsBoundaryAdj v₁ v₂ := fun h ↦ hB1 ((hadj_iff r₁ r₂ hr₂.1.symm).mpr h)
    have h13_not : ¬ IsBoundaryAdj v₁ v₃ := fun h ↦ hB2 ((hadj_iff r₁ r₃ hr₃.1.symm).mpr h)
    have h12_dist : 2 ≤ cwDist v₁ v₂ ∧ 2 ≤ cwDist v₂ v₁ := by
      have hpos1 : 0 < cwDist v₁ v₂ :=
        Nat.pos_of_ne_zero fun h ↦ hv2_ne1.symm (cwDist_eq_zero_iff.mp h)
      have hpos2 : 0 < cwDist v₂ v₁ :=
        Nat.pos_of_ne_zero fun h ↦ hv2_ne1 (cwDist_eq_zero_iff.mp h)
      rw [isBoundaryAdj_iff] at h12_not; push Not at h12_not; omega
    have h13_dist : 2 ≤ cwDist v₁ v₃ ∧ 2 ≤ cwDist v₃ v₁ := by
      have hpos1 : 0 < cwDist v₁ v₃ :=
        Nat.pos_of_ne_zero fun h ↦ hv3_ne1.symm (cwDist_eq_zero_iff.mp h)
      have hpos2 : 0 < cwDist v₃ v₁ :=
        Nat.pos_of_ne_zero fun h ↦ hv3_ne1 (cwDist_eq_zero_iff.mp h)
      rw [isBoundaryAdj_iff] at h13_not; push Not at h13_not; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
    have h32 : InStrictArc v₁ v₂ v₃ := by
      rcases mem_cwArc_or_inStrictArc hv2_ne1.symm v₃ with h | h
      · exact inStrictArc_of_mem_cwArc_ne h hv3_ne1 hv3_ne2
      · exfalso; apply h23
        have h1 := cwDist_add_of_inStrictArc h
        have h2 := cwDist_add_symm hv2_ne1.symm
        have h3 := cwDist_add_symm hv3_ne1.symm
        have h23_pos : 0 < cwDist v₂ v₃ :=
          Nat.pos_of_ne_zero fun h ↦ hv3_ne2.symm (cwDist_eq_zero_iff.mp h)
        exact inStrictArc_iff.mpr ⟨by omega, by omega⟩
    have h1_in_23 : InStrictArc v₂ v₃ v₁ := by
      have h1 := cwDist_add_of_inStrictArc h32
      have h2 := cwDist_add_symm hv3_ne2
      have h3 := cwDist_add_symm hv3_ne1
      have h4 := cwDist_add_symm hv2_ne1
      have h32_pos : 0 < cwDist v₃ v₂ :=
        Nat.pos_of_ne_zero fun h ↦ hv3_ne2 (cwDist_eq_zero_iff.mp h)
      exact inStrictArc_iff.mpr ⟨by omega, by omega⟩
    rcases hS' with rfl | rfl | rfl
    · change (cwArc v₁ v₃).card = 3 ∨ _
      apply isTriangle_or_cone_of_cwArc h13_dist.1
      intro x hx
      have hx2 : x ≠ v₂ := fun h ↦ by
        subst h; exact lt_irrefl _ (lt_trans (inStrictArc_iff.mp hx).2 (inStrictArc_iff.mp h32).2)
      exact ⟨hv1_lt x (inStrictArc_ne_left hx),
        hv3_lt x (inStrictArc_ne_left hx) hx2 (inStrictArc_ne_right hx)⟩
    · change (insert v₁ (cwArc v₃ v₂)).card = 3 ∨ _
      apply isTriangle_or_cone_of_insert_cwArc hv3_ne2 h1_in_23
        (hv1_lt v₃ hv3_ne1) (hv1_lt v₂ hv2_ne1)
      intro x hx
      have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2.symm
        (mem_cwArc_of_inStrictArc h1_in_23) (h ▸ hx)
      exact ⟨hv3_lt x hx1 (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
        hv2_lt x hx1 (inStrictArc_ne_right hx)⟩
    · change (cwArc v₂ v₁).card = 3 ∨ _
      apply isTriangle_or_cone_of_cwArc h12_dist.2
      intro x hx
      have hx3 : x ≠ v₃ := fun h ↦ not_inStrictArc_of_mem_cwArc hv2_ne1.symm
        (mem_cwArc_of_inStrictArc h32) (h ▸ hx)
      exact ⟨hv2_lt x (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
        hv1_lt x (inStrictArc_ne_right hx)⟩

/-- Inductive step of Theorem 2.1 (`main.tex:467-495`): every child of a cone `c : Cone w` is
either a triangle or a cone. -/
private theorem bstChild_cone_isTriangle_or_cone {n : ℕ} {w : Fin n → ℝ}
    (hw : Function.Injective w) (c : Cone w) {S' : Finset (Fin n)}
    (hchild : BSTChild w c.subpolygon S') :
    S'.card = 3 ∨ ∃ c' : Cone w, c'.subpolygon = S' := by
  rcases hchild with ⟨hS, B, hB, hS'⟩
  let S := c.subpolygon
  have hScard : 4 ≤ S.card := hS
  let e := subEmb S
  let wS := subWeight w S
  have hwS : Function.Injective wS := subWeight_injective hw S
  let r₁ := rankVert wS ⟨0, by omega⟩
  let r₂ := rankVert wS ⟨1, by omega⟩
  let r₃ := rankVert wS ⟨2, by omega⟩
  let r₄ := rankVert wS ⟨3, by omega⟩
  let v₁ := e r₁; let v₂ := e r₂; let v₃ := e r₃; let v₄ := e r₄
  have hu_ne_v : c.u ≠ c.v := c.isBridge.ne
  have hbr := isBridge_iff.mp c.isBridge
  cases h_apex : c.apex with
  | some z =>
    have hSeq : S = insert z (cwArc c.u c.v) := c.subpolygon_some h_apex
    obtain ⟨hz_arc, hzu, hzv⟩ := c.apex_valid z h_apex
    have hz_not : z ∉ cwArc c.u c.v := not_mem_cwArc_of_inStrictArc hu_ne_v hz_arc
    have hz_mem : z ∈ S := by rw [hSeq]; exact Finset.mem_insert_self _ _
    have hu_mem : c.u ∈ S := by
      rw [hSeq]
      exact Finset.mem_insert_of_mem (by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _)
    have hv_mem : c.v ∈ S := by rw [hSeq]; exact Finset.mem_insert_of_mem (by rw [mem_cwArc])
    obtain ⟨iz, hiz⟩ := subEmb_surj hz_mem
    obtain ⟨iu, hiu⟩ := subEmb_surj hu_mem
    obtain ⟨iv, hiv⟩ := subEmb_surj hv_mem
    have h_other : ∀ x ∈ S, x ≠ z → x ≠ c.u → x ≠ c.v → InStrictArc c.u c.v x :=
      fun x hx hxz hxu hxv ↦
        inStrictArc_of_mem_cwArc_ne ((Finset.mem_insert.mp (hSeq ▸ hx)).resolve_left hxz) hxu hxv
    have hr1_eq : r₁ = iz := rankVert_zero_eq_of_isMin (by omega) hwS
      (isMinVert_iff.mpr fun i hi ↦ by
        simp only [wS, subWeight_apply, hiz]
        have hne_z : e i ≠ z := fun h ↦ hi (e.injective (h.trans hiz.symm))
        by_cases hxu : e i = c.u
        · rwa [hxu]
        · by_cases hxv : e i = c.v
          · rwa [hxv]
          · exact lt_trans hzu (hbr.2 _ (h_other (e i) (subEmb_mem S i) hne_z hxu hxv)).1)
    have hv1_eq : v₁ = z := by dsimp [v₁]; rw [hr1_eq, hiz]
    have h23_cases : (r₂ = iu ∧ r₃ = iv) ∨ (r₂ = iv ∧ r₃ = iu) := by
      rcases lt_or_gt_of_ne (hw.ne hu_ne_v) with huv | hvu
      · left
        have hr2 : r₂ = iu := rankVert_one_eq_of_isSecond (by omega) hwS hr1_eq
          (isSecondMinVert_iff.mpr ⟨fun h ↦ hz_not (by
            have : c.u = z := by rw [← hiu, h, hiz]
            rw [← this, mem_cwArc, cwDist_self]; exact Nat.zero_le _),
           fun i hi1 hi2 ↦ by
            simp only [wS, subWeight_apply, hiu]
            have hne_z : e i ≠ z := fun h ↦ hi1 (e.injective (h.trans hiz.symm))
            have hne_u : e i ≠ c.u := fun h ↦ hi2 (e.injective (h.trans hiu.symm))
            by_cases hxv : e i = c.v
            · rwa [hxv]
            · exact (hbr.2 _ (h_other (e i) (subEmb_mem S i) hne_z hne_u hxv)).1⟩)
        have hr3 : r₃ = iv := rankVert_two_eq_of_isThird (by omega) hwS hr1_eq hr2
          (isThirdMinVert_iff.mpr ⟨fun h ↦ hz_not (by
            have : c.v = z := by rw [← hiv, h, hiz]
            rw [← this, mem_cwArc]),
           fun h ↦ hu_ne_v (by rw [← hiu, ← hiv, h]),
           fun i hi1 hi2 hi3 ↦ by
            simp only [wS, subWeight_apply, hiv]
            have hne_z : e i ≠ z := fun h ↦ hi1 (e.injective (h.trans hiz.symm))
            have hne_u : e i ≠ c.u := fun h ↦ hi2 (e.injective (h.trans hiu.symm))
            have hne_v : e i ≠ c.v := fun h ↦ hi3 (e.injective (h.trans hiv.symm))
            exact (hbr.2 _ (h_other (e i) (subEmb_mem S i) hne_z hne_u hne_v)).2⟩)
        exact ⟨hr2, hr3⟩
      · right
        have hr2 : r₂ = iv := rankVert_one_eq_of_isSecond (by omega) hwS hr1_eq
          (isSecondMinVert_iff.mpr ⟨fun h ↦ hz_not (by
            have : c.v = z := by rw [← hiv, h, hiz]
            rw [← this, mem_cwArc]),
           fun i hi1 hi2 ↦ by
            simp only [wS, subWeight_apply, hiv]
            have hne_z : e i ≠ z := fun h ↦ hi1 (e.injective (h.trans hiz.symm))
            have hne_v : e i ≠ c.v := fun h ↦ hi2 (e.injective (h.trans hiv.symm))
            by_cases hxu : e i = c.u
            · rwa [hxu]
            · exact (hbr.2 _ (h_other (e i) (subEmb_mem S i) hne_z hxu hne_v)).2⟩)
        have hr3 : r₃ = iu := rankVert_two_eq_of_isThird (by omega) hwS hr1_eq hr2
          (isThirdMinVert_iff.mpr ⟨fun h ↦ hz_not (by
            have : c.u = z := by rw [← hiu, h, hiz]
            rw [← this, mem_cwArc, cwDist_self]; exact Nat.zero_le _),
           fun h ↦ hu_ne_v (by rw [← hiu, ← hiv, h]),
           fun i hi1 hi2 hi3 ↦ by
            simp only [wS, subWeight_apply, hiu]
            have hne_z : e i ≠ z := fun h ↦ hi1 (e.injective (h.trans hiz.symm))
            have hne_v : e i ≠ c.v := fun h ↦ hi2 (e.injective (h.trans hiv.symm))
            have hne_u : e i ≠ c.u := fun h ↦ hi3 (e.injective (h.trans hiu.symm))
            exact (hbr.2 _ (h_other (e i) (subEmb_mem S i) hne_z hne_u hne_v)).1⟩)
        exact ⟨hr2, hr3⟩
    have hadj_zu : IsBoundaryAdj iz iu := by
      have hne : iz ≠ iu := fun h ↦ hz_not (by
        have : z = c.u := by rw [← hiz, h, hiu]
        rw [this, mem_cwArc, cwDist_self]; exact Nat.zero_le _)
      rw [isBoundaryAdj_subEmb_iff S iz iu hne, hiz, hiu]
      left; ext x
      simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
      intro hxS hx_arc; rw [hSeq, Finset.mem_insert] at hxS
      rcases hxS with rfl | hcw
      · exact inStrictArc_ne_left hx_arc rfl
      · exact not_inStrictArc_of_mem_cwArc hu_ne_v hcw (inStrictArc_trans_right hz_arc hx_arc)
    have hadj_zv : IsBoundaryAdj iz iv := by
      have hne : iz ≠ iv := fun h ↦ hz_not (by
        have : z = c.v := by rw [← hiz, h, hiv]
        rw [this, mem_cwArc])
      rw [isBoundaryAdj_subEmb_iff S iz iv hne, hiz, hiv]
      right; ext x
      simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
      intro hxS hx_arc; rw [hSeq, Finset.mem_insert] at hxS
      rcases hxS with rfl | hcw
      · exact inStrictArc_ne_right hx_arc rfl
      · exact not_inStrictArc_of_mem_cwArc hu_ne_v hcw (inStrictArc_trans_left hz_arc hx_arc)
    have hA : IsBoundaryAdj r₁ r₂ ∧ IsBoundaryAdj r₁ r₃ := by
      rw [hr1_eq]
      rcases h23_cases with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [h2, h3]; exact ⟨hadj_zu, hadj_zv⟩
      · rw [h2, h3]; exact ⟨hadj_zv, hadj_zu⟩
    unfold bstBranches at hB; dsimp only at hB
    have hB_cases : B = [S ∩ cwArc v₂ v₃, S ∩ cwArc v₃ v₂] ∨
        B = [S ∩ cwArc v₁ v₄, S ∩ cwArc v₄ v₁] := by
      split_ifs at hB with hIfA
      · simpa only [List.mem_cons, List.not_mem_nil, or_false] using hB
      · exact absurd hA hIfA
    have hv4_in : InStrictArc c.u c.v v₄ := by
      have hr4 := isFourthMinVert_iff.mp (rankVert_isFourthMinVert hScard hwS)
      change r₄ ≠ r₁ ∧ r₄ ≠ r₂ ∧ r₄ ≠ r₃ ∧ _ at hr4
      apply h_other v₄ (subEmb_mem S r₄)
      · exact fun h ↦ hr4.1 (e.injective (h.trans hv1_eq.symm))
      · rcases h23_cases with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact fun h ↦ hr4.2.1 (e.injective (by change e r₄ = c.u at h; rw [h, ← hiu, ← h2]))
        · exact fun h ↦ hr4.2.2.1 (e.injective (by change e r₄ = c.u at h; rw [h, ← hiu, ← h3]))
      · rcases h23_cases with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact fun h ↦ hr4.2.2.1 (e.injective (by change e r₄ = c.v at h; rw [h, ← hiv, ← h3]))
        · exact fun h ↦ hr4.2.1 (e.injective (by change e r₄ = c.v at h; rw [h, ← hiv, ← h2]))
    have hv4_lt_arc : ∀ x : Fin n, InStrictArc c.u c.v x → x ≠ v₄ → w v₄ < w x := by
      intro x hx hne
      obtain ⟨ix, rfl⟩ := subEmb_surj
        (hSeq.symm ▸ Finset.mem_insert_of_mem (mem_cwArc_of_inStrictArc hx))
      have hr4 := isFourthMinVert_iff.mp (rankVert_isFourthMinVert hScard hwS)
      change r₄ ≠ r₁ ∧ r₄ ≠ r₂ ∧ r₄ ≠ r₃ ∧
        ∀ y, y ≠ r₁ → y ≠ r₂ → y ≠ r₃ → y ≠ r₄ → wS r₄ < wS y at hr4
      simpa [wS, subWeight_apply, v₄, e] using hr4.2.2.2 ix
        (fun h ↦ hz_not (by
          have heq : e ix = z := by rw [h, ← hv1_eq]
          rw [← heq]
          exact mem_cwArc_of_inStrictArc hx))
        (by rcases h23_cases with ⟨h2, _⟩ | ⟨h2, _⟩
            · exact fun h ↦ inStrictArc_ne_left hx (by change e ix = c.u; rw [h, h2, hiu])
            · exact fun h ↦ inStrictArc_ne_right hx (by change e ix = c.v; rw [h, h2, hiv]))
        (by rcases h23_cases with ⟨_, h3⟩ | ⟨_, h3⟩
            · exact fun h ↦ inStrictArc_ne_right hx (by change e ix = c.v; rw [h, h3, hiv])
            · exact fun h ↦ inStrictArc_ne_left hx (by change e ix = c.u; rw [h, h3, hiu]))
        (fun h ↦ hne (congrArg e h))
    rcases hB_cases with rfl | rfl
    · -- Branch 1: `S ∩ cwArc v₂ v₃` and `S ∩ cwArc v₃ v₂`.
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
      have h_uv_inter : S ∩ cwArc c.u c.v = cwArc c.u c.v := by
        rw [hSeq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, and_iff_right_iff_imp]
        exact Or.inr
      have h_vu_inter : S ∩ cwArc c.v c.u = {z, c.u, c.v} := by
        rw [hSeq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · by_cases hxu : x = c.u
            · exact Or.inr (Or.inl hxu)
            · by_cases hxv : x = c.v
              · exact Or.inr (Or.inr hxv)
              · exfalso; exact not_inStrictArc_of_mem_cwArc hu_ne_v.symm h2
                  (inStrictArc_of_mem_cwArc_ne h1 hxu hxv)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, mem_cwArc_of_inStrictArc hz_arc⟩
          · exact ⟨Or.inr (by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _), by rw [mem_cwArc]⟩
          · exact ⟨Or.inr (by rw [mem_cwArc]), by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _⟩
      have htri_card : ({z, c.u, c.v} : Finset (Fin n)).card = 3 := by
        have hzu_ne : z ≠ c.u := fun h ↦ hz_not (by
          rw [h, mem_cwArc, cwDist_self]; exact Nat.zero_le _)
        have hzv_ne : z ≠ c.v := fun h ↦ hz_not (by rw [h, mem_cwArc])
        rw [Finset.card_insert_of_notMem (by simp [hzu_ne, hzv_ne]),
          Finset.card_insert_of_notMem (by simp [hu_ne_v]), Finset.card_singleton]
      have hpair : (v₂ = c.u ∧ v₃ = c.v) ∨ (v₂ = c.v ∧ v₃ = c.u) := by
        rcases h23_cases with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · left; exact ⟨by dsimp [v₂]; rw [h2, hiu], by dsimp [v₃]; rw [h3, hiv]⟩
        · right; exact ⟨by dsimp [v₂]; rw [h2, hiv], by dsimp [v₃]; rw [h3, hiu]⟩
      rcases hpair with ⟨hv2u, hv3v⟩ | ⟨hv2v, hv3u⟩
      · rcases hS' with rfl | rfl
        · change (S ∩ cwArc v₂ v₃).card = 3 ∨ _
          rw [hv2u, hv3v, h_uv_inter]; exact isTriangle_or_cone_of_cwArc hbr.1 hbr.2
        · change (S ∩ cwArc v₃ v₂).card = 3 ∨ _
          left; rw [hv2u, hv3v, h_vu_inter, htri_card]
      · rcases hS' with rfl | rfl
        · change (S ∩ cwArc v₂ v₃).card = 3 ∨ _
          left; rw [hv2v, hv3u, h_vu_inter, htri_card]
        · change (S ∩ cwArc v₃ v₂).card = 3 ∨ _
          rw [hv2v, hv3u, h_uv_inter]; exact isTriangle_or_cone_of_cwArc hbr.1 hbr.2
    · -- Branch 2: `S ∩ cwArc z v₄` and `S ∩ cwArc v₄ z`.
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
      have h1 := cwDist_add_of_inStrictArc hv4_in
      have h2 := cwDist_add_of_inStrictArc hz_arc
      have h3 := cwDist_add_symm hu_ne_v
      have h4v_pos : 0 < cwDist v₄ c.v :=
        Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv4_in) (cwDist_eq_zero_iff.mp h)
      have hzu_pos : 0 < cwDist z c.u :=
        Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hz_arc) (cwDist_eq_zero_iff.mp h)
      have hu4_pos := (inStrictArc_iff.mp hv4_in).1
      have hvz_pos := (inStrictArc_iff.mp hz_arc).1
      have hd4z : cwDist v₄ z = cwDist v₄ c.v + cwDist c.v z := cwDist_add_of_sum_lt (by omega)
      have hd4u : cwDist v₄ c.u = cwDist v₄ c.v + cwDist c.v c.u := cwDist_add_of_sum_lt (by omega)
      have hdv4 : cwDist c.v v₄ = cwDist c.v c.u + cwDist c.u v₄ := cwDist_add_of_sum_lt (by omega)
      have hdz4 : cwDist z v₄ = cwDist z c.u + cwDist c.u v₄ := cwDist_add_of_sum_lt (by omega)
      have hz_in_4u : InStrictArc v₄ c.u z := inStrictArc_iff.mpr ⟨by omega, by omega⟩
      have hz_in_v4 : InStrictArc c.v v₄ z := inStrictArc_iff.mpr ⟨by omega, by omega⟩
      have hu_in_z4 : InStrictArc z v₄ c.u := inStrictArc_iff.mpr ⟨by omega, by omega⟩
      have hv_in_4z : InStrictArc v₄ z c.v := inStrictArc_iff.mpr ⟨by omega, by omega⟩
      have h_z4_eq : S ∩ cwArc z v₄ = insert z (cwArc c.u v₄) := by
        rw [hSeq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h1x, h2x⟩
          · exact Or.inl rfl
          · right
            rcases mem_cwArc_or_mem_cwArc_of_inStrictArc hv4_in h1x with hL | hR
            · exact hL
            · by_cases hx4 : x = v₄
              · rw [hx4, mem_cwArc]
              · exfalso
                have hx_in : InStrictArc v₄ z x := by
                  by_cases hxv : x = c.v
                  · rwa [hxv]
                  · exact inStrictArc_trans_left hv_in_4z (inStrictArc_of_mem_cwArc_ne hR hx4 hxv)
                exact not_inStrictArc_of_mem_cwArc (inStrictArc_ne_left hz_in_4u) h2x hx_in
        · rintro (rfl | hx)
          · exact ⟨Or.inl rfl, by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _⟩
          · exact ⟨Or.inr (Finset.mem_inter.mp ((cwArc_inter_cwArc_left hv4_in).symm ▸ hx)).1,
              (Finset.mem_inter.mp ((cwArc_inter_cwArc_right hu_in_z4).symm ▸ hx)).1⟩
      have h_4z_eq : S ∩ cwArc v₄ z = insert z (cwArc v₄ c.v) := by
        rw [hSeq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h1x, h2x⟩
          · exact Or.inl rfl
          · right
            rcases mem_cwArc_or_mem_cwArc_of_inStrictArc hv4_in h1x with hL | hR
            · by_cases hx4 : x = v₄
              · rw [hx4, mem_cwArc, cwDist_self]; exact Nat.zero_le _
              · exfalso
                have hx_in : InStrictArc z v₄ x := by
                  by_cases hxu : x = c.u
                  · rwa [hxu]
                  · exact inStrictArc_trans_right hu_in_z4 (inStrictArc_of_mem_cwArc_ne hL hxu hx4)
                exact not_inStrictArc_of_mem_cwArc (inStrictArc_ne_left hz_in_4u).symm h2x hx_in
            · exact hR
        · rintro (rfl | hx)
          · exact ⟨Or.inl rfl, by rw [mem_cwArc]⟩
          · exact ⟨Or.inr (Finset.mem_inter.mp ((cwArc_inter_cwArc_right hv4_in).symm ▸ hx)).1,
              (Finset.mem_inter.mp ((cwArc_inter_cwArc_left hv_in_4z).symm ▸ hx)).1⟩
      rcases hS' with rfl | rfl
      · change (S ∩ cwArc v₁ v₄).card = 3 ∨ _
        rw [hv1_eq, h_z4_eq]
        apply isTriangle_or_cone_of_insert_cwArc (inStrictArc_ne_left hv4_in).symm hz_in_4u
          hzu (lt_trans hzu (hbr.2 v₄ hv4_in).1)
        intro x hx
        have hx_uv := inStrictArc_trans_left hv4_in hx
        exact ⟨(hbr.2 x hx_uv).1, hv4_lt_arc x hx_uv (inStrictArc_ne_right hx)⟩
      · change (S ∩ cwArc v₄ v₁).card = 3 ∨ _
        rw [hv1_eq, h_4z_eq]
        apply isTriangle_or_cone_of_insert_cwArc (inStrictArc_ne_right hv4_in) hz_in_v4
          (lt_trans hzu (hbr.2 v₄ hv4_in).1) hzv
        intro x hx
        have hx_uv := inStrictArc_trans_right hv4_in hx
        exact ⟨hv4_lt_arc x hx_uv (inStrictArc_ne_left hx), (hbr.2 x hx_uv).2⟩
  | none =>
    have hSeq : S = cwArc c.u c.v := c.subpolygon_none h_apex
    have hu_mem : c.u ∈ S := by rw [hSeq, mem_cwArc, cwDist_self]; exact Nat.zero_le _
    have hv_mem : c.v ∈ S := by rw [hSeq, mem_cwArc]
    obtain ⟨iu, hiu⟩ := subEmb_surj hu_mem
    obtain ⟨iv, hiv⟩ := subEmb_surj hv_mem
    have h_other : ∀ x ∈ S, x ≠ c.u → x ≠ c.v → InStrictArc c.u c.v x := fun x hx hxu hxv ↦
      inStrictArc_of_mem_cwArc_ne (hSeq ▸ hx) hxu hxv
    have hadj_uv : IsBoundaryAdj iu iv := by
      have hne : iu ≠ iv := fun h ↦ hu_ne_v (by rw [← hiu, h, hiv])
      rw [isBoundaryAdj_subEmb_iff S iu iv hne, hiu, hiv]
      right; ext x
      simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
      intro hxS hx_arc; exact not_inStrictArc_of_mem_cwArc hu_ne_v (hSeq ▸ hxS) hx_arc
    have hv12_cases : (r₁ = iu ∧ r₂ = iv ∧ w c.u < w c.v) ∨
        (r₁ = iv ∧ r₂ = iu ∧ w c.v < w c.u) := by
      rcases lt_or_gt_of_ne (hw.ne hu_ne_v) with huv | hvu
      · left
        have hr1 : r₁ = iu := rankVert_zero_eq_of_isMin (by omega) hwS
          (isMinVert_iff.mpr fun i hi ↦ by
            simp only [wS, subWeight_apply, hiu]
            have hne_u : e i ≠ c.u := fun h ↦ hi (e.injective (h.trans hiu.symm))
            by_cases hxv : e i = c.v
            · rwa [hxv]
            · exact (hbr.2 _ (h_other (e i) (subEmb_mem S i) hne_u hxv)).1)
        have hr2 : r₂ = iv := rankVert_one_eq_of_isSecond (by omega) hwS hr1
          (isSecondMinVert_iff.mpr ⟨fun h ↦ hu_ne_v (by rw [← hiu, ← hiv, h]), fun i hi1 hi2 ↦ by
            simp only [wS, subWeight_apply, hiv]
            have hne_u : e i ≠ c.u := fun h ↦ hi1 (e.injective (h.trans hiu.symm))
            have hne_v : e i ≠ c.v := fun h ↦ hi2 (e.injective (h.trans hiv.symm))
            exact (hbr.2 _ (h_other (e i) (subEmb_mem S i) hne_u hne_v)).2⟩)
        exact ⟨hr1, hr2, huv⟩
      · right
        have hr1 : r₁ = iv := rankVert_zero_eq_of_isMin (by omega) hwS
          (isMinVert_iff.mpr fun i hi ↦ by
            simp only [wS, subWeight_apply, hiv]
            have hne_v : e i ≠ c.v := fun h ↦ hi (e.injective (h.trans hiv.symm))
            by_cases hxu : e i = c.u
            · rwa [hxu]
            · exact (hbr.2 _ (h_other (e i) (subEmb_mem S i) hxu hne_v)).2)
        have hr2 : r₂ = iu := rankVert_one_eq_of_isSecond (by omega) hwS hr1
          (isSecondMinVert_iff.mpr ⟨fun h ↦ hu_ne_v (by rw [← hiu, ← hiv, h]), fun i hi1 hi2 ↦ by
            simp only [wS, subWeight_apply, hiu]
            have hne_v : e i ≠ c.v := fun h ↦ hi1 (e.injective (h.trans hiv.symm))
            have hne_u : e i ≠ c.u := fun h ↦ hi2 (e.injective (h.trans hiu.symm))
            exact (hbr.2 _ (h_other (e i) (subEmb_mem S i) hne_u hne_v)).1⟩)
        exact ⟨hr1, hr2, hvu⟩
    have hv3_in : InStrictArc c.u c.v v₃ := by
      have hr3 := isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)
      change r₃ ≠ r₁ ∧ r₃ ≠ r₂ ∧ _ at hr3
      apply h_other v₃ (subEmb_mem S r₃)
      · rcases hv12_cases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact fun h ↦ hr3.1 (e.injective (by change e r₃ = c.u at h; rw [h, ← hiu, ← h1]))
        · exact fun h ↦ hr3.2.1 (e.injective (by change e r₃ = c.u at h; rw [h, ← hiu, ← h2]))
      · rcases hv12_cases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact fun h ↦ hr3.2.1 (e.injective (by change e r₃ = c.v at h; rw [h, ← hiv, ← h2]))
        · exact fun h ↦ hr3.1 (e.injective (by change e r₃ = c.v at h; rw [h, ← hiv, ← h1]))
    have hv3_lt_arc : ∀ x : Fin n, InStrictArc c.u c.v x → x ≠ v₃ → w v₃ < w x := by
      intro x hx hne
      obtain ⟨ix, rfl⟩ := subEmb_surj (hSeq.symm ▸ mem_cwArc_of_inStrictArc hx)
      have hr3 := isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)
      change r₃ ≠ r₁ ∧ r₃ ≠ r₂ ∧ ∀ y, y ≠ r₁ → y ≠ r₂ → y ≠ r₃ → wS r₃ < wS y at hr3
      simpa [wS, subWeight_apply, v₃, e] using hr3.2.2 ix
        (by rcases hv12_cases with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
            · exact fun h ↦ inStrictArc_ne_left hx (by change e ix = c.u; rw [h, h1, hiu])
            · exact fun h ↦ inStrictArc_ne_right hx (by change e ix = c.v; rw [h, h1, hiv]))
        (by rcases hv12_cases with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
            · exact fun h ↦ inStrictArc_ne_right hx (by change e ix = c.v; rw [h, h2, hiv])
            · exact fun h ↦ inStrictArc_ne_left hx (by change e ix = c.u; rw [h, h2, hiu]))
        (fun h ↦ hne (congrArg e h))
    have hv4_in : InStrictArc c.u c.v v₄ := by
      have hr4 := isFourthMinVert_iff.mp (rankVert_isFourthMinVert hScard hwS)
      change r₄ ≠ r₁ ∧ r₄ ≠ r₂ ∧ r₄ ≠ r₃ ∧ _ at hr4
      apply h_other v₄ (subEmb_mem S r₄)
      · rcases hv12_cases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact fun h ↦ hr4.1 (e.injective (by change e r₄ = c.u at h; rw [h, ← hiu, ← h1]))
        · exact fun h ↦ hr4.2.1 (e.injective (by change e r₄ = c.u at h; rw [h, ← hiu, ← h2]))
      · rcases hv12_cases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact fun h ↦ hr4.2.1 (e.injective (by change e r₄ = c.v at h; rw [h, ← hiv, ← h2]))
        · exact fun h ↦ hr4.1 (e.injective (by change e r₄ = c.v at h; rw [h, ← hiv, ← h1]))
    have hv4_lt_arc : ∀ x : Fin n, InStrictArc c.u c.v x → x ≠ v₃ → x ≠ v₄ → w v₄ < w x := by
      intro x hx hne3 hne4
      obtain ⟨ix, rfl⟩ := subEmb_surj (hSeq.symm ▸ mem_cwArc_of_inStrictArc hx)
      have hr4 := isFourthMinVert_iff.mp (rankVert_isFourthMinVert hScard hwS)
      change r₄ ≠ r₁ ∧ r₄ ≠ r₂ ∧ r₄ ≠ r₃ ∧
        ∀ y, y ≠ r₁ → y ≠ r₂ → y ≠ r₃ → y ≠ r₄ → wS r₄ < wS y at hr4
      simpa [wS, subWeight_apply, v₄, e] using hr4.2.2.2 ix
        (by rcases hv12_cases with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
            · exact fun h ↦ inStrictArc_ne_left hx (by change e ix = c.u; rw [h, h1, hiu])
            · exact fun h ↦ inStrictArc_ne_right hx (by change e ix = c.v; rw [h, h1, hiv]))
        (by rcases hv12_cases with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
            · exact fun h ↦ inStrictArc_ne_right hx (by change e ix = c.v; rw [h, h2, hiv])
            · exact fun h ↦ inStrictArc_ne_left hx (by change e ix = c.u; rw [h, h2, hiu]))
        (fun h ↦ hne3 (congrArg e h)) (fun h ↦ hne4 (congrArg e h))
    have h12_adj : IsBoundaryAdj r₁ r₂ := by
      rcases hv12_cases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · rw [h1, h2]; exact hadj_uv
      · rw [h1, h2]; exact isBoundaryAdj_symm hadj_uv
    have hcw_ge3 : 3 ≤ cwDist c.u c.v := by
      have : S.card = cwDist c.u c.v + 1 := by rw [hSeq, card_cwArc]
      omega
    have hvu_pos : 0 < cwDist c.v c.u :=
      Nat.pos_of_ne_zero fun h ↦ hu_ne_v.symm (cwDist_eq_zero_iff.mp h)
    have hvu_sum := cwDist_add_symm hu_ne_v
    unfold bstBranches at hB; dsimp only at hB
    rcases hv12_cases with ⟨hr1u, hr2v, huv_lt⟩ | ⟨hr1v, hr2u, hvu_lt⟩
    · have hv1_eq : v₁ = c.u := by dsimp [v₁]; rw [hr1u, hiu]
      have hv2_eq : v₂ = c.v := by dsimp [v₂]; rw [hr2v, hiv]
      by_cases hadj13 : IsBoundaryAdj r₁ r₃
      · have hA : IsBoundaryAdj r₁ r₂ ∧ IsBoundaryAdj r₁ r₃ := ⟨h12_adj, hadj13⟩
        have hB' : B = [S ∩ cwArc v₂ v₃, S ∩ cwArc v₃ v₂] ∨
            B = [S ∩ cwArc v₁ v₄, S ∩ cwArc v₄ v₁] := by
          split_ifs at hB with hIfA
          · simpa only [List.mem_cons, List.not_mem_nil, or_false] using hB
          · exact absurd hA hIfA
        have hd_u3 : cwDist c.u v₃ = 1 := by
          have hr3_ne := (isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)).1.symm
          rw [isBoundaryAdj_subEmb_iff S r₁ r₃ hr3_ne] at hadj13
          change (S ∩ strictArc v₁ v₃ = ∅) ∨ (S ∩ strictArc v₃ v₁ = ∅) at hadj13
          rw [hv1_eq] at hadj13
          rcases hadj13 with hL | hR
          · by_contra hne1
            have hpos := (inStrictArc_iff.mp hv3_in).1
            let x := cwShift 1 c.u
            have hx_u3 : InStrictArc c.u v₃ x := by
              rw [inStrictArc_iff, cwDist_cwShift_self c.u (by have := cwDist_lt c.u c.v; omega)]
              omega
            have hmem : x ∈ S ∩ strictArc c.u v₃ :=
              Finset.mem_inter.mpr ⟨hSeq.symm ▸ mem_cwArc_of_inStrictArc
                (inStrictArc_trans_left hv3_in hx_u3), mem_strictArc.mpr hx_u3⟩
            rw [hL] at hmem; exact Finset.notMem_empty _ hmem
          · exfalso
            have h1 := cwDist_add_of_inStrictArc hv3_in
            have h2 := cwDist_add_symm (inStrictArc_ne_left hv3_in)
            have h3 := cwDist_lt c.u c.v
            have h5 : 0 < cwDist v₃ c.v :=
              Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv3_in) (cwDist_eq_zero_iff.mp h)
            have hv_in : InStrictArc v₃ c.u c.v :=
              inStrictArc_iff.mpr ⟨by omega, by have := (inStrictArc_iff.mp hv3_in).1; omega⟩
            have hmem : c.v ∈ S ∩ strictArc v₃ c.u :=
              Finset.mem_inter.mpr ⟨hv_mem, mem_strictArc.mpr hv_in⟩
            rw [hR] at hmem; exact Finset.notMem_empty _ hmem
        have hsum_u3 := cwDist_add_of_inStrictArc hv3_in
        rcases hB' with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
          rcases hS' with rfl | rfl
          · change (S ∩ cwArc v₂ v₃).card = 3 ∨ _
            left; rw [hv2_eq, hSeq, cwArc_inter_cwArc_wrap_left hv3_in]
            have hv_not : c.v ∉ cwArc c.u v₃ := fun h ↦ by
              have := mem_cwArc.mp h; have := (inStrictArc_iff.mp hv3_in).2; omega
            rw [Finset.card_insert_of_notMem hv_not, card_cwArc, hd_u3]
          · change (S ∩ cwArc v₃ v₂).card = 3 ∨ _
            rw [hv2_eq, hSeq, cwArc_inter_cwArc_right hv3_in]
            apply isTriangle_or_cone_of_cwArc (by omega)
            intro x hx
            have hx_uv := inStrictArc_trans_right hv3_in hx
            exact ⟨hv3_lt_arc x hx_uv (inStrictArc_ne_left hx), (hbr.2 x hx_uv).2⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
          have h3_ne_4 : v₃ ≠ v₄ :=
            e.injective.ne (isFourthMinVert_iff.mp (rankVert_isFourthMinVert hS hwS)).2.2.1.symm
          have hv4_in_3v : InStrictArc v₃ c.v v₄ := by
            have h1 := (inStrictArc_iff.mp hv4_in).1
            have hne1 : cwDist c.u v₄ ≠ 1 := fun h ↦ h3_ne_4 (by
              rw [← cwShift_cwDist c.u v₃, hd_u3, ← h, cwShift_cwDist])
            exact inStrictArc_right_of_lt_cwDist hv3_in hv4_in (by omega)
          rcases hS' with rfl | rfl
          · change (S ∩ cwArc v₁ v₄).card = 3 ∨ _
            rw [hv1_eq, hSeq, cwArc_inter_cwArc_left hv4_in]
            obtain ⟨heq, hu_arc⟩ :=
              cwArc_of_cwNext_left hd_u3 h3_ne_4 (inStrictArc_ne_left hv4_in).symm
            rw [heq]
            apply isTriangle_or_cone_of_insert_cwArc h3_ne_4 hu_arc
              (hbr.2 v₃ hv3_in).1 (hbr.2 v₄ hv4_in).1
            intro x hx
            have hx_uv := inStrictArc_trans_right hv3_in (inStrictArc_trans_left hv4_in_3v hx)
            exact ⟨hv3_lt_arc x hx_uv (inStrictArc_ne_left hx),
              hv4_lt_arc x hx_uv (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩
          · change (S ∩ cwArc v₄ v₁).card = 3 ∨ _
            rw [hv1_eq, hSeq, cwArc_inter_cwArc_wrap hv4_in]
            have h1 := cwDist_add_of_inStrictArc hv4_in
            have h4v_pos : 0 < cwDist v₄ c.v :=
              Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv4_in) (cwDist_eq_zero_iff.mp h)
            have hu_arc : InStrictArc c.v v₄ c.u :=
              inStrictArc_of_sum_lt hvu_pos (inStrictArc_iff.mp hv4_in).1 (by omega)
            apply isTriangle_or_cone_of_insert_cwArc (inStrictArc_ne_right hv4_in) hu_arc
              (hbr.2 v₄ hv4_in).1 huv_lt
            intro x hx
            have hx_uv := inStrictArc_trans_right hv4_in hx
            have hx3 : x ≠ v₃ := fun h ↦
              inStrictArc_ne_left (inStrictArc_trans_right hv4_in_3v (h ▸ hx)) rfl
            exact ⟨hv4_lt_arc x hx_uv hx3 (inStrictArc_ne_left hx), (hbr.2 x hx_uv).2⟩
      · have hA_not : ¬ (IsBoundaryAdj r₁ r₂ ∧ IsBoundaryAdj r₁ r₃) := fun h ↦ hadj13 h.2
        have hB' : B = [S ∩ cwArc v₁ v₃, S ∩ cwArc v₃ v₁] := by
          split_ifs at hB with hIfA
          · exact absurd hIfA hA_not
          · simpa only [List.mem_cons, List.not_mem_nil, or_false] using hB
        subst hB'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
        have hd_u3 : 2 ≤ cwDist c.u v₃ := by
          have hpos := (inStrictArc_iff.mp hv3_in).1
          by_contra hlt2; have hd1 : cwDist c.u v₃ = 1 := by omega
          apply hadj13
          have hr3_ne := (isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)).1.symm
          rw [isBoundaryAdj_subEmb_iff S r₁ r₃ hr3_ne]
          change (S ∩ strictArc v₁ v₃ = ∅) ∨ (S ∩ strictArc v₃ v₁ = ∅)
          left; rw [hv1_eq]; ext x
          simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
          intro _ hx; have := inStrictArc_iff.mp hx; omega
        rcases hS' with rfl | rfl
        · change (S ∩ cwArc v₁ v₃).card = 3 ∨ _
          rw [hv1_eq, hSeq, cwArc_inter_cwArc_left hv3_in]
          apply isTriangle_or_cone_of_cwArc hd_u3
          intro x hx
          have hx_uv := inStrictArc_trans_left hv3_in hx
          exact ⟨(hbr.2 x hx_uv).1, hv3_lt_arc x hx_uv (inStrictArc_ne_right hx)⟩
        · change (S ∩ cwArc v₃ v₁).card = 3 ∨ _
          rw [hv1_eq, hSeq, cwArc_inter_cwArc_wrap hv3_in]
          have h1 := cwDist_add_of_inStrictArc hv3_in
          have h3v_pos : 0 < cwDist v₃ c.v :=
            Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv3_in) (cwDist_eq_zero_iff.mp h)
          have hu_arc : InStrictArc c.v v₃ c.u :=
            inStrictArc_of_sum_lt hvu_pos (inStrictArc_iff.mp hv3_in).1 (by omega)
          apply isTriangle_or_cone_of_insert_cwArc (inStrictArc_ne_right hv3_in) hu_arc
            (hbr.2 v₃ hv3_in).1 huv_lt
          intro x hx
          have hx_uv := inStrictArc_trans_right hv3_in hx
          exact ⟨hv3_lt_arc x hx_uv (inStrictArc_ne_left hx), (hbr.2 x hx_uv).2⟩
    · have hv1_eq : v₁ = c.v := by dsimp [v₁]; rw [hr1v, hiv]
      have hv2_eq : v₂ = c.u := by dsimp [v₂]; rw [hr2u, hiu]
      by_cases hadj13 : IsBoundaryAdj r₁ r₃
      · have hA : IsBoundaryAdj r₁ r₂ ∧ IsBoundaryAdj r₁ r₃ := ⟨h12_adj, hadj13⟩
        have hB' : B = [S ∩ cwArc v₂ v₃, S ∩ cwArc v₃ v₂] ∨
            B = [S ∩ cwArc v₁ v₄, S ∩ cwArc v₄ v₁] := by
          split_ifs at hB with hIfA
          · simpa only [List.mem_cons, List.not_mem_nil, or_false] using hB
          · exact absurd hA hIfA
        have hd_3v : cwDist v₃ c.v = 1 := by
          have hr3_ne := (isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)).1.symm
          rw [isBoundaryAdj_subEmb_iff S r₁ r₃ hr3_ne] at hadj13
          change (S ∩ strictArc v₁ v₃ = ∅) ∨ (S ∩ strictArc v₃ v₁ = ∅) at hadj13
          rw [hv1_eq] at hadj13
          rcases hadj13 with hL | hR
          · exfalso
            have h1 := cwDist_add_of_inStrictArc hv3_in
            have h3v_pos : 0 < cwDist v₃ c.v :=
              Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv3_in) (cwDist_eq_zero_iff.mp h)
            have hu_in : InStrictArc c.v v₃ c.u :=
              inStrictArc_of_sum_lt hvu_pos (inStrictArc_iff.mp hv3_in).1 (by omega)
            have hmem : c.u ∈ S ∩ strictArc c.v v₃ :=
              Finset.mem_inter.mpr ⟨hu_mem, mem_strictArc.mpr hu_in⟩
            rw [hL] at hmem; exact Finset.notMem_empty _ hmem
          · by_contra hne1
            have hpos : 0 < cwDist v₃ c.v :=
              Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv3_in) (cwDist_eq_zero_iff.mp h)
            let x := cwShift 1 v₃
            have hx_3v : InStrictArc v₃ c.v x := by
              rw [inStrictArc_iff, cwDist_cwShift_self v₃ (by have := cwDist_lt v₃ c.v; omega)]
              omega
            have hmem : x ∈ S ∩ strictArc v₃ c.v :=
              Finset.mem_inter.mpr ⟨hSeq.symm ▸ mem_cwArc_of_inStrictArc
                (inStrictArc_trans_right hv3_in hx_3v), mem_strictArc.mpr hx_3v⟩
            rw [hR] at hmem; exact Finset.notMem_empty _ hmem
        have hsum_u3 := cwDist_add_of_inStrictArc hv3_in
        rcases hB' with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
          rcases hS' with rfl | rfl
          · change (S ∩ cwArc v₂ v₃).card = 3 ∨ _
            rw [hv2_eq, hSeq, cwArc_inter_cwArc_left hv3_in]
            apply isTriangle_or_cone_of_cwArc (by omega)
            intro x hx
            have hx_uv := inStrictArc_trans_left hv3_in hx
            exact ⟨(hbr.2 x hx_uv).1, hv3_lt_arc x hx_uv (inStrictArc_ne_right hx)⟩
          · change (S ∩ cwArc v₃ v₂).card = 3 ∨ _
            left; rw [hv2_eq, hSeq, cwArc_inter_cwArc_wrap hv3_in]
            have hu_not : c.u ∉ cwArc v₃ c.v := fun h ↦
              inStrictArc_ne_left (inStrictArc_trans_right hv3_in
                (inStrictArc_of_mem_cwArc_ne h (inStrictArc_ne_left hv3_in).symm hu_ne_v)) rfl
            rw [Finset.card_insert_of_notMem hu_not, card_cwArc, hd_3v]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
          have h3_ne_4 : v₃ ≠ v₄ :=
            e.injective.ne (isFourthMinVert_iff.mp (rankVert_isFourthMinVert hS hwS)).2.2.1.symm
          have h4v_pos : 0 < cwDist v₄ c.v :=
            Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv4_in) (cwDist_eq_zero_iff.mp h)
          have hv4_in_u3 : InStrictArc c.u v₃ v₄ := by
            have h1 := cwDist_add_of_inStrictArc hv4_in
            have hne1 : cwDist v₄ c.v ≠ 1 := fun h ↦ h3_ne_4 (by
              have h2 := cwDist_add_symm (inStrictArc_ne_right hv3_in)
              have h3 := cwDist_add_symm (inStrictArc_ne_right hv4_in)
              have : cwDist c.v v₃ = cwDist c.v v₄ := by omega
              rw [← cwShift_cwDist c.v v₃, this, cwShift_cwDist])
            exact inStrictArc_iff.mpr ⟨(inStrictArc_iff.mp hv4_in).1, by omega⟩
          rcases hS' with rfl | rfl
          · change (S ∩ cwArc v₁ v₄).card = 3 ∨ _
            rw [hv1_eq, hSeq, cwArc_inter_cwArc_wrap_left hv4_in]
            have h1 := cwDist_add_of_inStrictArc hv4_in
            have hu4_pos := (inStrictArc_iff.mp hv4_in).1
            have hv_arc : InStrictArc v₄ c.u c.v := inStrictArc_of_sum_lt h4v_pos hvu_pos (by omega)
            apply isTriangle_or_cone_of_insert_cwArc (inStrictArc_ne_left hv4_in).symm hv_arc
              hvu_lt (hbr.2 v₄ hv4_in).2
            intro x hx
            have hx_uv := inStrictArc_trans_left hv4_in hx
            have hx3 : x ≠ v₃ := fun h ↦ by
              subst h
              exact lt_irrefl _
                (lt_trans (inStrictArc_iff.mp hx).2 (inStrictArc_iff.mp hv4_in_u3).2)
            exact ⟨(hbr.2 x hx_uv).1, hv4_lt_arc x hx_uv hx3 (inStrictArc_ne_right hx)⟩
          · change (S ∩ cwArc v₄ v₁).card = 3 ∨ _
            rw [hv1_eq, hSeq, cwArc_inter_cwArc_right hv4_in]
            obtain ⟨heq, hv_arc⟩ :=
              cwArc_of_cwPrev_right hd_3v h3_ne_4.symm (inStrictArc_ne_right hv4_in)
            rw [heq]
            apply isTriangle_or_cone_of_insert_cwArc h3_ne_4.symm hv_arc
              (hbr.2 v₄ hv4_in).2 (hbr.2 v₃ hv3_in).2
            intro x hx
            have hx_uv := inStrictArc_trans_left hv3_in (inStrictArc_trans_right hv4_in_u3 hx)
            exact ⟨hv4_lt_arc x hx_uv (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
              hv3_lt_arc x hx_uv (inStrictArc_ne_right hx)⟩
      · have hA_not : ¬ (IsBoundaryAdj r₁ r₂ ∧ IsBoundaryAdj r₁ r₃) := fun h ↦ hadj13 h.2
        have hB' : B = [S ∩ cwArc v₁ v₃, S ∩ cwArc v₃ v₁] := by
          split_ifs at hB with hIfA
          · exact absurd hIfA hA_not
          · simpa only [List.mem_cons, List.not_mem_nil, or_false] using hB
        subst hB'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
        have hd_3v : 2 ≤ cwDist v₃ c.v := by
          have hpos : 0 < cwDist v₃ c.v :=
            Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv3_in) (cwDist_eq_zero_iff.mp h)
          by_contra hlt2; have hd1 : cwDist v₃ c.v = 1 := by omega
          apply hadj13
          have hr3_ne := (isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)).1.symm
          rw [isBoundaryAdj_subEmb_iff S r₁ r₃ hr3_ne]
          change (S ∩ strictArc v₁ v₃ = ∅) ∨ (S ∩ strictArc v₃ v₁ = ∅)
          right; rw [hv1_eq]; ext x
          simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
          intro _ hx; have := inStrictArc_iff.mp hx; omega
        rcases hS' with rfl | rfl
        · change (S ∩ cwArc v₁ v₃).card = 3 ∨ _
          rw [hv1_eq, hSeq, cwArc_inter_cwArc_wrap_left hv3_in]
          have h1 := cwDist_add_of_inStrictArc hv3_in
          have hu3_pos := (inStrictArc_iff.mp hv3_in).1
          have hv_arc : InStrictArc v₃ c.u c.v :=
            inStrictArc_of_sum_lt (by omega) hvu_pos (by omega)
          apply isTriangle_or_cone_of_insert_cwArc (inStrictArc_ne_left hv3_in).symm hv_arc
            hvu_lt (hbr.2 v₃ hv3_in).2
          intro x hx
          have hx_uv := inStrictArc_trans_left hv3_in hx
          exact ⟨(hbr.2 x hx_uv).1, hv3_lt_arc x hx_uv (inStrictArc_ne_right hx)⟩
        · change (S ∩ cwArc v₃ v₁).card = 3 ∨ _
          rw [hv1_eq, hSeq, cwArc_inter_cwArc_right hv3_in]
          apply isTriangle_or_cone_of_cwArc hd_3v
          intro x hx
          have hx_uv := inStrictArc_trans_right hv3_in hx
          exact ⟨hv3_lt_arc x hx_uv (inStrictArc_ne_left hx), (hbr.2 x hx_uv).2⟩

/-- **Theorem 2.1 (`\label{tconehead}`, `main.tex:421-495`)**:
Every sub-problem generated in the branching search-tree algorithm on `P(n, w)` (`n ≥ 4`, distinct
weights `w`) is either a triangle (`S.card = 3`) or a cone (`∃ c : Cone w, c.subpolygon = S`). -/
theorem theorem_2_1 {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ} (hw : Function.Injective w)
    {S : Finset (Fin n)} (hgen : BSTGenerated w S) :
    S.card = 3 ∨ ∃ c : Cone w, c.subpolygon = S := by
  induction hgen with
  | base hchild => exact bstChild_univ_isTriangle_or_cone hn hw hchild
  | step _ hchild ih =>
    rcases ih with htri | ⟨c, rfl⟩
    · exfalso; rcases hchild with ⟨h4, _⟩; omega
    · exact bstChild_cone_isTriangle_or_cone hw c hchild

/-! ### Section 4: Corollary 2.1 — Quadratic Bound on Distinct Sub-Problems (`main.tex:499-502`) -/

/-- The finite set of all distinct sub-problems encountered in the branching search-tree
algorithm on `P(n, w)`. -/
noncomputable def bstReachableFinset {n : ℕ} (w : Fin n → ℝ) : Finset (Finset (Fin n)) :=
  let _ := Classical.decPred (BSTReachable w)
  Finset.univ.filter (BSTReachable w)

theorem mem_bstReachableFinset_iff {n : ℕ} {w : Fin n → ℝ} {S : Finset (Fin n)} :
    S ∈ bstReachableFinset w ↔ BSTReachable w S := by
  classical
  unfold bstReachableFinset
  simp

/-- **Corollary 2.1 (`main.tex:499-502`)**: for `n ≥ 4` and distinct weights `w`, the number of
distinct sub-problems encountered in the branching search-tree algorithm is at most
`5 * (1 + (n - 2) ^ 2)` (and hence `≤ 5 * n ^ 2`). -/
theorem corollary_2_1 {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ} (hw : Function.Injective w) :
    (bstReachableFinset w).card ≤ 5 * (1 + (n - 2) ^ 2) := by
  classical
  let parents : Finset (Finset (Fin n)) :=
    insert Finset.univ ((Finset.univ : Finset (Cone w)).image Cone.subpolygon)
  have hsub : bstReachableFinset w ⊆ parents ∪ parents.biUnion (bstChildrenFinset w) := by
    intro S hS
    rw [mem_bstReachableFinset_iff] at hS
    simp only [Finset.mem_union, Finset.mem_biUnion, mem_bstChildrenFinset_iff]
    rcases hS with rfl | hgen
    · left; exact Finset.mem_insert_self _ _
    · rcases hgen with hbase | ⟨hprev, hchild⟩
      · right; exact ⟨Finset.univ, Finset.mem_insert_self _ _, hbase⟩
      · rcases theorem_2_1 hn hw hprev with htri | ⟨c, rfl⟩
        · exfalso; rcases hchild with ⟨h4, _⟩; omega
        · right
          exact ⟨c.subpolygon, Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ c)), hchild⟩
  have hpar_card : parents.card ≤ 1 + (n - 2) ^ 2 := by
    calc parents.card
        ≤ ((Finset.univ : Finset (Cone w)).image Cone.subpolygon).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Cone w)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = Fintype.card (Cone w) + 1 := by simp
      _ ≤ (n - 2) ^ 2 + 1 := Nat.add_le_add_right (card_cones_le (by omega) hw) 1
      _ = 1 + (n - 2) ^ 2 := add_comm _ _
  have hch_card : (parents.biUnion (bstChildrenFinset w)).card ≤ 4 * parents.card := by
    calc (parents.biUnion (bstChildrenFinset w)).card
        ≤ ∑ P ∈ parents, (bstChildrenFinset w P).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ parents, 4 := Finset.sum_le_sum fun P _ ↦ card_bstChildrenFinset_le w P
      _ = 4 * parents.card := by simp [mul_comm]
  calc (bstReachableFinset w).card
      ≤ (parents ∪ parents.biUnion (bstChildrenFinset w)).card := Finset.card_le_card hsub
    _ ≤ parents.card + (parents.biUnion (bstChildrenFinset w)).card := Finset.card_union_le _ _
    _ ≤ parents.card + 4 * parents.card := Nat.add_le_add_left hch_card _
    _ = 5 * parents.card := by omega
    _ ≤ 5 * (1 + (n - 2) ^ 2) := Nat.mul_le_mul_left 5 hpar_card

/-- Explicit `O(n^2)` asymptotic form of Corollary 2.1 (`main.tex:499-502`). -/
theorem corollary_2_1_isBigO (f_w : ∀ n : ℕ, { w : Fin n → ℝ // Function.Injective w }) :
    (fun n : ℕ ↦ ((bstReachableFinset (f_w n).1).card : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5, Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
  have h1 : (bstReachableFinset (f_w n).1).card ≤ 5 * (1 + (n - 2) ^ 2) :=
    corollary_2_1 hn (f_w n).2
  have h2 : 1 + (n - 2) ^ 2 ≤ n ^ 2 := by
    have hsub : n - 2 + 2 = n := by omega
    have h3 : 1 + (n - 2) * (n - 2) ≤ n * n := by nlinarith
    simpa [sq] using h3
  have h3 : (bstReachableFinset (f_w n).1).card ≤ 5 * n ^ 2 :=
    le_trans h1 (Nat.mul_le_mul_left 5 h2)
  rw [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  exact_mod_cast h3

end Papers.arxiv_2104_01777

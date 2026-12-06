module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.SignCrossing
public import Papers.arxiv_2108_12879.HalfPlane

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Path Subdivisions, Disjoint Sign-Crossing Replacements, and Grid Segment Geometry

This module provides the three reusable combinatorial and geometric building blocks for
**Lemma 9** (`lem: ringblow` in `per-hadw.tex`):

1. **Odd-Path Subdivision** (`subdivGraph`, `subdivMatchingEquiv`): replacing each edge `e_r` of a
   finite graph `G` by an odd-length path of `2 * L r + 1` edges yields a canonical bijection on
   perfect matchings in which all edges of the same parity along the `r`-th path have identical
   matching membership.
2. **Simultaneous Disjoint Sign-Crossing Replacement** (`replaceCrossingsGraph`,
   `perfMatchWeightedInt_replaceCrossingsGraph`): replacing a list `C` of pairwise edge-disjoint
   crossings simultaneously with `signCrossingGadget` copies is weight-preserving isomorphic to
   iterated `CrossingState.insertList`, so Corollary 4 (`corollary_multipleCrossings`) applies
   directly. When crossings occur in same-parity twin pairs, every sign cancels to `+1`,
   preserving `#PerfMatch` exactly.
3. **Straight-Line Segment Geometry & L¹-Diamond Gadget Drawing** (`segment_re`, `segment_im`,
   `signCrossingPos`,
   `signCrossingPos_mem_openBox`, `signCrossingPos_disjoint`): explicit integer coordinates for
   `signCrossingGadget` inside `[x₀ - 2, x₀ + 2] × [y₀ - 2, y₀ + 2]` whose 7 open edges are
   pairwise disjoint and lie strictly inside the open box `(x₀ - 2, x₀ + 2) × (y₀ - 2, y₀ + 2)`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

/-! ### 1. Odd-Path Subdivision -/

section OddPathSubdivision

variable {V : Type*}

/-- Vertex type of the odd-path subdivision of a graph with `m` indexed edges, where edge `r` is
subdivided into a path of length `2 * L r + 1` (introducing `2 * L r` internal vertices). -/
abbrev SubdivVert (V : Type*) (m : ℕ) (L : Fin m → ℕ) : Type _ :=
  V ⊕ (r : Fin m) × Fin (2 * L r)

/-- The `k`-th vertex (`0 ≤ k ≤ 2 * L r + 1`) along the subdivided path for edge `r`, with
`k = 0` mapped to `E[r].1` and `k = 2 * L r + 1` mapped to `E[r].2`. -/
@[expose]
def pathVert (E : List (V × V)) (L : Fin E.length → ℕ) (r : Fin E.length)
    (k : Fin (2 * L r + 2)) : SubdivVert V E.length L :=
  if h0 : k.1 = 0 then
    Sum.inl E[r].1
  else if hlast : k.1 = 2 * L r + 1 then
    Sum.inl E[r].2
  else
    Sum.inr ⟨r, ⟨k.1 - 1, by omega⟩⟩

/-- The `k`-th edge (`0 ≤ k < 2 * L r + 1`) along the subdivided path for edge `r`. -/
@[expose]
def pathEdge (E : List (V × V)) (L : Fin E.length → ℕ) (r : Fin E.length)
    (k : Fin (2 * L r + 1)) : Sym2 (SubdivVert V E.length L) :=
  s(pathVert E L r k.castSucc, pathVert E L r k.succ)

theorem pathVert_eq (E : List (V × V)) (L : Fin E.length → ℕ) (r : Fin E.length)
    (k : Fin (2 * L r + 2)) :
    pathVert E L r k =
      if h0 : k.1 = 0 then Sum.inl E[r].1
      else if hlast : k.1 = 2 * L r + 1 then Sum.inl E[r].2
      else Sum.inr ⟨r, ⟨k.1 - 1, by omega⟩⟩ := rfl

theorem pathEdge_eq (E : List (V × V)) (L : Fin E.length → ℕ) (r : Fin E.length)
    (k : Fin (2 * L r + 1)) :
    pathEdge E L r k = s(pathVert E L r k.castSucc, pathVert E L r k.succ) := rfl

theorem pathVert_zero (E : List (V × V)) (L : Fin E.length → ℕ) (r : Fin E.length) :
    pathVert E L r ⟨0, by omega⟩ = Sum.inl E[r].1 := by
  simp [pathVert]

theorem pathVert_last (E : List (V × V)) (L : Fin E.length → ℕ) (r : Fin E.length) :
    pathVert E L r ⟨2 * L r + 1, by omega⟩ = Sum.inl E[r].2 := by
  simp [pathVert]

theorem pathVert_mid (E : List (V × V)) (L : Fin E.length → ℕ) (r : Fin E.length)
    (j : Fin (2 * L r)) :
    pathVert E L r ⟨j.1 + 1, by omega⟩ = Sum.inr ⟨r, j⟩ := by
  have h1 : j.1 + 1 ≠ 0 := by omega
  have h2 : j.1 + 1 ≠ 2 * L r + 1 := by have := j.2; omega
  simp only [pathVert, h1, h2, ↓reduceDIte, Nat.add_sub_cancel]

theorem pathVert_injective {E : List (V × V)} (hE_ne : ∀ r : Fin E.length, E[r].1 ≠ E[r].2)
    (L : Fin E.length → ℕ) (r : Fin E.length) :
    Function.Injective (pathVert E L r) := by
  intro x y hxy
  have hx := x.2; have hy := y.2
  unfold pathVert at hxy
  by_cases hx0 : x.1 = 0
  · simp only [hx0, ↓reduceDIte] at hxy
    by_cases hy0 : y.1 = 0
    · exact Fin.ext (by omega)
    · simp only [hy0, ↓reduceDIte] at hxy
      by_cases hyL : y.1 = 2 * L r + 1
      · simp only [hyL, ↓reduceDIte] at hxy
        exact (hE_ne r (Sum.inl.inj hxy)).elim
      · simp only [hyL, ↓reduceDIte] at hxy; cases hxy
  · simp only [hx0, ↓reduceDIte] at hxy
    by_cases hxL : x.1 = 2 * L r + 1
    · simp only [hxL, ↓reduceDIte] at hxy
      by_cases hy0 : y.1 = 0
      · simp only [hy0, ↓reduceDIte] at hxy
        exact (hE_ne r (Sum.inl.inj hxy).symm).elim
      · simp only [hy0, ↓reduceDIte] at hxy
        by_cases hyL : y.1 = 2 * L r + 1
        · exact Fin.ext (by omega)
        · simp only [hyL, ↓reduceDIte] at hxy; cases hxy
    · simp only [hxL, ↓reduceDIte] at hxy
      by_cases hy0 : y.1 = 0
      · simp only [hy0, ↓reduceDIte] at hxy; cases hxy
      · simp only [hy0, ↓reduceDIte] at hxy
        by_cases hyL : y.1 = 2 * L r + 1
        · simp only [hyL, ↓reduceDIte] at hxy; cases hxy
        · simp only [hyL, ↓reduceDIte] at hxy
          have hval := congrArg (fun p : (r : Fin E.length) × Fin (2 * L r) ↦ p.2.1)
            (Sum.inr.inj hxy)
          dsimp only at hval
          exact Fin.ext (by omega)

theorem pathVert_ne_of_adj_step {E : List (V × V)} (hE_ne : ∀ r : Fin E.length, E[r].1 ≠ E[r].2)
    (L : Fin E.length → ℕ) (r : Fin E.length) (k : Fin (2 * L r + 1)) :
    pathVert E L r k.castSucc ≠ pathVert E L r k.succ := fun h ↦ by
  have := congrArg Fin.val (pathVert_injective hE_ne L r h)
  simp only [Fin.val_castSucc, Fin.val_succ] at this
  omega

/-- Simple graph obtained by replacing each edge `E[r]` of `G` by a path of odd length
`2 * L r + 1`. -/
@[expose]
def subdivGraph (E : List (V × V)) (hE_ne : ∀ r : Fin E.length, E[r].1 ≠ E[r].2)
    (L : Fin E.length → ℕ) : SimpleGraph (SubdivVert V E.length L) where
  Adj x y := ∃ (r : Fin E.length) (k : Fin (2 * L r + 1)), s(x, y) = pathEdge E L r k
  symm := ⟨fun _ _ ⟨r, k, h⟩ ↦ ⟨r, k, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x ⟨r, k, h⟩ ↦ by
    have hdiag : (pathEdge E L r k).IsDiag := h ▸ Sym2.mk_isDiag_iff.mpr rfl
    exact pathVert_ne_of_adj_step hE_ne L r k (Sym2.mk_isDiag_iff.mp hdiag)⟩

theorem mem_edgeSet_subdivGraph {E : List (V × V)} (hE_ne : ∀ r : Fin E.length, E[r].1 ≠ E[r].2)
    (L : Fin E.length → ℕ) {e : Sym2 (SubdivVert V E.length L)} :
    e ∈ (subdivGraph E hE_ne L).edgeSet ↔
      ∃ (r : Fin E.length) (k : Fin (2 * L r + 1)), e = pathEdge E L r k := by
  induction e using Sym2.ind with | _ a b => rfl

theorem pathEdge_mem_subdivGraph {E : List (V × V)} (hE_ne : ∀ r : Fin E.length, E[r].1 ≠ E[r].2)
    (L : Fin E.length → ℕ) (r : Fin E.length) (k : Fin (2 * L r + 1)) :
    pathEdge E L r k ∈ (subdivGraph E hE_ne L).edgeSet :=
  ⟨r, k, rfl⟩

theorem pathEdge_inj {E : List (V × V)} (hE_ne : ∀ r : Fin E.length, E[r].1 ≠ E[r].2)
    (hE_uniq : ∀ r₁ r₂ : Fin E.length, s(E[r₁].1, E[r₁].2) = s(E[r₂].1, E[r₂].2) → r₁ = r₂)
    (L : Fin E.length → ℕ)
    {r₁ r₂ : Fin E.length} {k₁ : Fin (2 * L r₁ + 1)} {k₂ : Fin (2 * L r₂ + 1)}
    (h : pathEdge E L r₁ k₁ = pathEdge E L r₂ k₂) :
    (⟨r₁, k₁⟩ : (r : Fin E.length) × Fin (2 * L r + 1)) = ⟨r₂, k₂⟩ := by
  have hcheck : ∀ (r : Fin E.length) (k : Fin (2 * L r + 1)),
      (k.1 = 0 ∧ L r = 0 ∧ pathEdge E L r k = s(Sum.inl E[r].1, Sum.inl E[r].2)) ∨
      ∃ j : Fin (2 * L r), Sum.inr ⟨r, j⟩ ∈ pathEdge E L r k := by
    intro r k
    have hk := k.2
    by_cases hL : L r = 0
    · left
      have hk0 : k.1 = 0 := by omega
      refine ⟨hk0, hL, ?_⟩
      have h1 : k.castSucc = ⟨0, by omega⟩ := Fin.ext hk0
      have h2 : k.succ = ⟨2 * L r + 1, by omega⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
      simp only [pathEdge, h1, h2, pathVert_zero, pathVert_last]
    · right
      by_cases hk0 : k.1 = 0
      · let j0 : Fin (2 * L r) := ⟨0, by omega⟩
        refine ⟨j0, ?_⟩
        have h2 : k.succ = ⟨j0.1 + 1, by omega⟩ := Fin.ext (by simp [j0, hk0])
        rw [pathEdge, h2, pathVert_mid]
        exact Sym2.mem_mk_right _ _
      · let jm : Fin (2 * L r) := ⟨k.1 - 1, by omega⟩
        refine ⟨jm, ?_⟩
        have h1 : k.castSucc = ⟨jm.1 + 1, by omega⟩ :=
          Fin.ext (by simp [Fin.val_castSucc, jm]; omega)
        rw [pathEdge, h1, pathVert_mid]
        exact Sym2.mem_mk_left _ _
  have hr : r₁ = r₂ := by
    rcases hcheck r₁ k₁ with ⟨hk1, hL1, he1⟩ | ⟨j₁, hj₁⟩
    · rcases hcheck r₂ k₂ with ⟨hk2, hL2, he2⟩ | ⟨j₂, hj₂⟩
      · rw [he1, he2] at h
        exact hE_uniq r₁ r₂ (Sym2.map.injective Sum.inl_injective h)
      · rw [← h, he1] at hj₂
        simp only [Sym2.mem_iff, reduceCtorEq, or_self] at hj₂
    · rw [h] at hj₁
      have hfrom : ∀ x : Fin (2 * L r₂ + 2),
          Sum.inr ⟨r₁, j₁⟩ = pathVert E L r₂ x → r₁ = r₂ := fun x heq ↦ by
        unfold pathVert at heq
        by_cases hx0 : x.1 = 0
        · simp only [hx0, ↓reduceDIte] at heq; cases heq
        · simp only [hx0, ↓reduceDIte] at heq
          by_cases hxL : x.1 = 2 * L r₂ + 1
          · simp only [hxL, ↓reduceDIte] at heq; cases heq
          · simp only [hxL, ↓reduceDIte] at heq
            exact (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1
      rcases Sym2.mem_iff.mp hj₁ with heq | heq
      · exact hfrom _ heq
      · exact hfrom _ heq
  subst hr
  congr 1
  apply Fin.ext
  by_contra hne
  have hstep : ∀ (a b : Fin (2 * L r₁ + 1)), a.1 < b.1 →
      pathEdge E L r₁ a ≠ pathEdge E L r₁ b := by
    intro a b hab heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val (pathVert_injective hE_ne L r₁ h1)
      simp only [Fin.val_castSucc] at this; omega
    · have := congrArg Fin.val (pathVert_injective hE_ne L r₁ h1)
      simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h' ↦ hne (congrArg Fin.val h'))) with hlt | hgt
  · exact hstep k₁ k₂ hlt h
  · exact hstep k₂ k₁ hgt h.symm

/-- Exact bijection between perfect matchings of `G` and perfect matchings of its odd-path
subdivision `subdivGraph E hE_ne L`, with exact parity characterization of path edges. -/
theorem exists_subdivMatchingEquiv [Finite V]
    (G : SimpleGraph V) (E : List (V × V))
    (hE_ne : ∀ r : Fin E.length, E[r].1 ≠ E[r].2)
    (hE_uniq : ∀ r₁ r₂ : Fin E.length, s(E[r₁].1, E[r₁].2) = s(E[r₂].1, E[r₂].2) → r₁ = r₂)
    (hE_cov : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ ∃ r : Fin E.length, e = s(E[r].1, E[r].2))
    (L : Fin E.length → ℕ) :
    ∃ e : PerfectMatchingEdges G ≃ PerfectMatchingEdges (subdivGraph E hE_ne L),
      ∀ (M : PerfectMatchingEdges G) (r : Fin E.length) (k : Fin (2 * L r + 1)),
        (pathEdge E L r k ∈ (e M).1 ↔
          if k.1 % 2 = 0 then s(E[r].1, E[r].2) ∈ M.1 else s(E[r].1, E[r].2) ∉ M.1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Helper: which path edges are incident to a given vertex `x`?
  have hmem_inl : ∀ (v : V) (r : Fin E.length) (k : Fin (2 * L r + 1)),
      Sum.inl v ∈ pathEdge E L r k ↔
        (v = E[r].1 ∧ k.1 = 0) ∨ (v = E[r].2 ∧ k.1 = 2 * L r) := by
    intro v r k
    have hk := k.2
    simp only [pathEdge, Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · unfold pathVert at h; simp only [Fin.val_castSucc] at h
        by_cases h1 : k.1 = 0
        · simp only [h1, ↓reduceDIte] at h; exact Or.inl ⟨Sum.inl.inj h, h1⟩
        · simp only [h1, ↓reduceDIte] at h
          have h2 : k.1 ≠ 2 * L r + 1 := by omega
          simp only [h2, ↓reduceDIte] at h; cases h
      · unfold pathVert at h; simp only [Fin.val_succ] at h
        have h1 : k.1 + 1 ≠ 0 := by omega
        simp only [h1, ↓reduceDIte] at h
        by_cases h2 : k.1 + 1 = 2 * L r + 1
        · simp only [h2, ↓reduceDIte] at h; exact Or.inr ⟨Sum.inl.inj h, by omega⟩
        · simp only [h2, ↓reduceDIte] at h; cases h
    · rintro (⟨rfl, hk0⟩ | ⟨rfl, hkl⟩)
      · left; have : k.castSucc = ⟨0, by omega⟩ := Fin.ext hk0; rw [this, pathVert_zero]
      · right; have : k.succ = ⟨2 * L r + 1, by omega⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
        rw [this, pathVert_last]
  have hmem_inr : ∀ (r₀ : Fin E.length) (j : Fin (2 * L r₀)) (r : Fin E.length)
      (k : Fin (2 * L r + 1)),
      Sum.inr ⟨r₀, j⟩ ∈ pathEdge E L r k ↔
        ∃ hrr : r = r₀, k.1 = j.1 ∨ k.1 = j.1 + 1 := by
    intro r₀ j r k
    have hk := k.2; have hj := j.2
    simp only [pathEdge, Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · unfold pathVert at h; simp only [Fin.val_castSucc] at h
        by_cases h1 : k.1 = 0
        · simp only [h1, ↓reduceDIte] at h; cases h
        · simp only [h1, ↓reduceDIte] at h
          have h2 : k.1 ≠ 2 * L r + 1 := by omega
          simp only [h2, ↓reduceDIte] at h
          rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h) with ⟨hrr, hjj⟩
          have hr_eq : r = r₀ := hrr.symm
          subst hr_eq
          have hj_eq : j = ⟨k.1 - 1, by omega⟩ := eq_of_heq hjj
          have := congrArg Fin.val hj_eq; dsimp only at this
          exact ⟨rfl, Or.inr (by omega)⟩
      · unfold pathVert at h; simp only [Fin.val_succ] at h
        have h1 : k.1 + 1 ≠ 0 := by omega
        simp only [h1, ↓reduceDIte] at h
        by_cases h2 : k.1 + 1 = 2 * L r + 1
        · simp only [h2, ↓reduceDIte] at h; cases h
        · simp only [h2, ↓reduceDIte] at h
          rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h) with ⟨hrr, hjj⟩
          have hr_eq : r = r₀ := hrr.symm
          subst hr_eq
          have hj_eq : j = ⟨k.1 + 1 - 1, by omega⟩ := eq_of_heq hjj
          have := congrArg Fin.val hj_eq; dsimp only at this
          exact ⟨rfl, Or.inl (by omega)⟩
    · rintro ⟨rfl, hk | hk⟩
      · right
        have h2 : k.succ = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
        rw [h2, pathVert_mid]
      · left
        have h1 : k.castSucc = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [Fin.val_castSucc]; omega)
        rw [h1, pathVert_mid]
  -- Forward map: take even steps on matched edges `r`, odd steps on unmatched edges `r`.
  let mkSub : PerfectMatchingEdges G → Finset (Sym2 (SubdivVert V E.length L)) := fun M ↦
    (Finset.univ.filter fun p : (r : Fin E.length) × Fin (2 * L r + 1) ↦
      if p.2.1 % 2 = 0 then s(E[p.1].1, E[p.1].2) ∈ M.1 else s(E[p.1].1, E[p.1].2) ∉ M.1).image
      fun p ↦ pathEdge E L p.1 p.2
  have hpe_inj : Function.Injective (fun p : (r : Fin E.length) × Fin (2 * L r + 1) ↦
      pathEdge E L p.1 p.2) := fun ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ h ↦ pathEdge_inj hE_ne hE_uniq L h
  have hmkSub_mem : ∀ (M : PerfectMatchingEdges G) (r : Fin E.length) (k : Fin (2 * L r + 1)),
      pathEdge E L r k ∈ mkSub M ↔
        if k.1 % 2 = 0 then s(E[r].1, E[r].2) ∈ M.1 else s(E[r].1, E[r].2) ∉ M.1 := by
    intro M r k
    simp only [mkSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, hpeq⟩
      have : p = ⟨r, k⟩ := hpe_inj hpeq
      subst this; exact hp
    · intro h; exact ⟨⟨r, k⟩, h, rfl⟩
  have hmkSub_pm : ∀ M : PerfectMatchingEdges G,
      (∀ e ∈ mkSub M, e ∈ (subdivGraph E hE_ne L).edgeSet) ∧
      ∀ x : SubdivVert V E.length L, ((mkSub M).filter (fun e ↦ x ∈ e)).card = 1 := by
    intro M
    constructor
    · intro e he
      obtain ⟨⟨r, k⟩, _, rfl⟩ := Finset.mem_image.mp he
      exact pathEdge_mem_subdivGraph hE_ne L r k
    · intro x
      rw [Finset.filter_image, Finset.card_image_of_injective _ hpe_inj, Finset.filter_filter]
      rcases x with v | ⟨r₀, j⟩
      · -- For `Sum.inl v`, the incident edges in `mkSub M` are in bijection with `{e ∈ M | v ∈ e}`.
        have hcard :
            (Finset.univ.filter fun p : (r : Fin E.length) × Fin (2 * L r + 1) ↦
              (if p.2.1 % 2 = 0 then s(E[p.1].1, E[p.1].2) ∈ M.1
                else s(E[p.1].1, E[p.1].2) ∉ M.1) ∧ Sum.inl v ∈ pathEdge E L p.1 p.2).card =
            (M.1.filter (fun e ↦ v ∈ e)).card := by
          refine Finset.card_bij (fun p _ ↦ s(E[p.1].1, E[p.1].2)) ?_ ?_ ?_
          · intro ⟨r, k⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_inl] at hp ⊢
            rcases hp.2 with ⟨rfl, hk0⟩ | ⟨rfl, hkl⟩
            · have hm := hp.1; simp only [hk0, Nat.zero_mod, ↓reduceIte] at hm
              exact ⟨hm, Sym2.mem_mk_left _ _⟩
            · have hm := hp.1
              have hev : (2 * L r) % 2 = 0 := Nat.mul_mod_right 2 (L r)
              simp only [hkl, hev, ↓reduceIte] at hm
              exact ⟨hm, Sym2.mem_mk_right _ _⟩
          · intro ⟨r₁, k₁⟩ hp₁ ⟨r₂, k₂⟩ hp₂ hEq
            have hr : r₁ = r₂ := hE_uniq r₁ r₂ hEq
            subst hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_inl] at hp₁ hp₂
            congr 1; apply Fin.ext
            rcases hp₁.2 with ⟨hv1, hk1⟩ | ⟨hv1, hk1⟩ <;>
              rcases hp₂.2 with ⟨hv2, hk2⟩ | ⟨hv2, hk2⟩
            · omega
            · exact (hE_ne r₁ (hv1.symm.trans hv2)).elim
            · exact (hE_ne r₁ (hv2.symm.trans hv1)).elim
            · omega
          · intro e he
            simp only [Finset.mem_filter] at he
            obtain ⟨r, rfl⟩ := (hE_cov e).mp (M.2.1 e he.1)
            rcases Sym2.mem_iff.mp he.2 with rfl | rfl
            · refine ⟨⟨r, ⟨0, by omega⟩⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_inl,
                Nat.zero_mod, ↓reduceIte]
              exact ⟨he.1, Or.inl trivial⟩
            · refine ⟨⟨r, ⟨2 * L r, by omega⟩⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_inl,
                Nat.mul_mod_right, ↓reduceIte]
              exact ⟨he.1, Or.inr trivial⟩
        rw [hcard, M.2.2 v]
      · -- For internal vertex `(r₀, j)`, one of `k = j` or `k = j + 1` has the right parity!
        have hfilt :
            (Finset.univ.filter fun p : (r : Fin E.length) × Fin (2 * L r + 1) ↦
              (if p.2.1 % 2 = 0 then s(E[p.1].1, E[p.1].2) ∈ M.1
                else s(E[p.1].1, E[p.1].2) ∉ M.1) ∧ Sum.inr ⟨r₀, j⟩ ∈ pathEdge E L p.1 p.2) =
            {if (j.1 % 2 = 0 ↔ s(E[r₀].1, E[r₀].2) ∈ M.1) then
              (⟨r₀, ⟨j.1, by have := j.2; omega⟩⟩ : (r : Fin E.length) × Fin (2 * L r + 1))
             else
              ⟨r₀, ⟨j.1 + 1, by have := j.2; omega⟩⟩} := by
          ext ⟨r, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_inr, Finset.mem_singleton]
          constructor
          · rintro ⟨hpar, rfl, hk | hk⟩
            · split_ifs with hiff
              · congr 1; exact Fin.ext hk
              · exfalso
                by_cases hj0 : j.1 % 2 = 0
                · simp only [hk, hj0, ↓reduceIte] at hpar
                  exact hiff ⟨fun _ ↦ hpar, fun _ ↦ hj0⟩
                · simp only [hk, hj0, ↓reduceIte] at hpar
                  exact hiff ⟨fun h ↦ (hj0 h).elim, fun h ↦ (hpar h).elim⟩
            · split_ifs with hiff
              · exfalso
                by_cases hj0 : j.1 % 2 = 0
                · have hk1 : ¬ k.1 % 2 = 0 := by omega
                  simp only [hk1, ↓reduceIte] at hpar
                  exact hpar (hiff.mp hj0)
                · have hk0 : k.1 % 2 = 0 := by omega
                  simp only [hk0, ↓reduceIte] at hpar
                  exact hj0 (hiff.mpr hpar)
              · congr 1; exact Fin.ext hk
          · intro heq
            split_ifs at heq with hiff
            · rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hk⟩
              have hk' : k.1 = j.1 := congrArg Fin.val (eq_of_heq hk)
              refine ⟨?_, rfl, Or.inl hk'⟩
              rw [hk']
              by_cases hj0 : j.1 % 2 = 0
              · simp only [hj0, ↓reduceIte]; exact hiff.mp hj0
              · simp only [hj0, ↓reduceIte]; exact fun h ↦ hj0 (hiff.mpr h)
            · rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hk⟩
              have hk' : k.1 = j.1 + 1 := congrArg Fin.val (eq_of_heq hk)
              refine ⟨?_, rfl, Or.inr hk'⟩
              rw [hk']
              by_cases hj0 : j.1 % 2 = 0
              · have hk1 : ¬ (j.1 + 1) % 2 = 0 := by omega
                simp only [hk1, ↓reduceIte]
                exact fun h ↦ hiff ⟨fun _ ↦ h, fun _ ↦ hj0⟩
              · have hk0 : (j.1 + 1) % 2 = 0 := by omega
                simp only [hk0, ↓reduceIte]
                by_contra hnot
                exact hiff ⟨fun h ↦ (hj0 h).elim, fun h ↦ (hnot h).elim⟩
        rw [hfilt, Finset.card_singleton]
  let toSub : PerfectMatchingEdges G → PerfectMatchingEdges (subdivGraph E hE_ne L) :=
    fun M ↦ ⟨mkSub M, ⟨(hmkSub_pm M).1, fun x ↦ by convert (hmkSub_pm M).2 x⟩⟩
  have hbij : Function.Bijective toSub := by
    constructor
    · intro M₁ M₂ h
      apply Subtype.ext; ext e
      by_cases he : e ∈ G.edgeSet
      · obtain ⟨r, rfl⟩ := (hE_cov e).mp he
        have h1 := (hmkSub_mem M₁ r ⟨0, by omega⟩)
        have h2 := (hmkSub_mem M₂ r ⟨0, by omega⟩)
        simp only [Nat.zero_mod, ↓reduceIte] at h1 h2
        have heq : pathEdge E L r ⟨0, by omega⟩ ∈ mkSub M₁ ↔
            pathEdge E L r ⟨0, by omega⟩ ∈ mkSub M₂ := by
          have := congrArg Subtype.val h; exact Finset.ext_iff.mp this _
        exact h1.symm.trans (heq.trans h2)
      · exact ⟨fun h1 ↦ (he (M₁.2.1 e h1)).elim, fun h2 ↦ (he (M₂.2.1 e h2)).elim⟩
    · intro M'
      have hM'22 : ∀ x : SubdivVert V E.length L, (M'.1.filter (fun e ↦ x ∈ e)).card = 1 :=
        fun x ↦ by convert M'.2.2 x
      -- In any perfect matching `M'` of `subdivGraph`, along each path `r`, the steps alternate!
      have halt : ∀ (r : Fin E.length) (k : Fin (2 * L r + 1)),
          (pathEdge E L r k ∈ M'.1 ↔
            if k.1 % 2 = 0 then pathEdge E L r ⟨0, by omega⟩ ∈ M'.1
            else pathEdge E L r ⟨0, by omega⟩ ∉ M'.1) := by
        intro r
        have hind : ∀ (t : ℕ) (ht : t < 2 * L r + 1),
            (pathEdge E L r ⟨t, ht⟩ ∈ M'.1 ↔
              if t % 2 = 0 then pathEdge E L r ⟨0, by omega⟩ ∈ M'.1
              else pathEdge E L r ⟨0, by omega⟩ ∉ M'.1) := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t ih =>
            intro ht
            have hprev := ih (by omega)
            have htlt : t < 2 * L r := by omega
            have hinc : M'.1.filter (fun e ↦ Sum.inr ⟨r, ⟨t, htlt⟩⟩ ∈ e) =
                (if pathEdge E L r ⟨t, by omega⟩ ∈ M'.1
                  then {pathEdge E L r ⟨t, by omega⟩} else ∅) ∪
                (if pathEdge E L r ⟨t + 1, ht⟩ ∈ M'.1
                  then {pathEdge E L r ⟨t + 1, ht⟩} else ∅) := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨heM, hvin⟩
                obtain ⟨r', k', rfl⟩ := (mem_edgeSet_subdivGraph hE_ne L).mp (M'.2.1 e heM)
                obtain ⟨rfl, hk | hk⟩ := (hmem_inr r ⟨t, htlt⟩ r' k').mp hvin
                · left
                  have hk_eq : k' = ⟨t, by omega⟩ := Fin.ext hk
                  rw [hk_eq] at heM ⊢; simp [heM]
                · right
                  have hk_eq : k' = ⟨t + 1, ht⟩ := Fin.ext hk
                  rw [hk_eq] at heM ⊢; simp [heM]
              · rintro (h | h)
                · split_ifs at h with hm
                  · rw [Finset.mem_singleton.mp h]
                    exact ⟨hm, (hmem_inr r ⟨t, htlt⟩ r ⟨t, by omega⟩).mpr ⟨rfl, Or.inl rfl⟩⟩
                  · exact (Finset.notMem_empty _ h).elim
                · split_ifs at h with hm
                  · rw [Finset.mem_singleton.mp h]
                    exact ⟨hm, (hmem_inr r ⟨t, htlt⟩ r ⟨t + 1, ht⟩).mpr ⟨rfl, Or.inr rfl⟩⟩
                  · exact (Finset.notMem_empty _ h).elim
            have hne_pe : pathEdge E L r ⟨t, by omega⟩ ≠ pathEdge E L r ⟨t + 1, ht⟩ := fun h ↦ by
              have hsig := pathEdge_inj hE_ne hE_uniq L h
              have hval := congrArg (fun p : (r : Fin E.length) × Fin (2 * L r + 1) ↦ p.2.1) hsig
              dsimp only at hval; omega
            have hcard1 := hM'22 (Sum.inr ⟨r, ⟨t, htlt⟩⟩)
            rw [hinc] at hcard1
            have hxor :
                pathEdge E L r ⟨t + 1, ht⟩ ∈ M'.1 ↔ pathEdge E L r ⟨t, by omega⟩ ∉ M'.1 := by
              by_cases h1 : pathEdge E L r ⟨t, by omega⟩ ∈ M'.1 <;>
                by_cases h2 : pathEdge E L r ⟨t + 1, ht⟩ ∈ M'.1 <;>
                simp only [h1, h2, ↓reduceIte, Finset.union_empty, Finset.empty_union,
                  Finset.card_singleton, Finset.card_empty] at hcard1 ⊢
              · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne_pe),
                  Finset.card_singleton, Finset.card_singleton] at hcard1
                omega
              · simp
              · simp
              · omega
            rw [hxor, hprev]
            by_cases ht0 : t % 2 = 0
            · have ht1 : ¬ (t + 1) % 2 = 0 := by omega
              simp only [ht0, ht1, ↓reduceIte]
            · have ht1 : (t + 1) % 2 = 0 := by omega
              simp only [ht0, ht1, ↓reduceIte, not_not]
        intro k; exact hind k.1 k.2
      -- Reconstruct `M : PerfectMatchingEdges G` from `M'`.
      let Mset : Finset (Sym2 V) :=
        (Finset.univ.filter fun r : Fin E.length ↦ pathEdge E L r ⟨0, by omega⟩ ∈ M'.1).image
          fun r ↦ s(E[r].1, E[r].2)
      have hMset_mem : ∀ r : Fin E.length,
          s(E[r].1, E[r].2) ∈ Mset ↔ pathEdge E L r ⟨0, by omega⟩ ∈ M'.1 := by
        intro r
        simp only [Mset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r', hr', heq⟩
          have : r' = r := hE_uniq r' r heq
          subst this; exact hr'
        · intro h; exact ⟨r, h, rfl⟩
      have hM_pm :
          (∀ e ∈ Mset, e ∈ G.edgeSet) ∧ ∀ v : V, (Mset.filter (fun e ↦ v ∈ e)).card = 1 := by
        constructor
        · intro e he
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
          exact (hE_cov _).mpr ⟨r, rfl⟩
        · intro v
          have hcard1 : (Mset.filter (fun e ↦ v ∈ e)).card =
              (Finset.univ.filter fun r : Fin E.length ↦
                pathEdge E L r ⟨0, by omega⟩ ∈ M'.1 ∧ v ∈ s(E[r].1, E[r].2)).card := by
            have hfeq : Mset.filter (fun e ↦ v ∈ e) =
                (Finset.univ.filter fun r : Fin E.length ↦
                  pathEdge E L r ⟨0, by omega⟩ ∈ M'.1 ∧ v ∈ s(E[r].1, E[r].2)).image
                  fun r ↦ s(E[r].1, E[r].2) := by
              ext e
              simp only [Mset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨r, hr, rfl⟩, hv⟩; exact ⟨r, ⟨hr, hv⟩, rfl⟩
              · rintro ⟨r, ⟨hr, hv⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, hv⟩
            rw [hfeq, Finset.card_image_of_injective _ hE_uniq]
          have hcard2 :
              (Finset.univ.filter fun r : Fin E.length ↦
                pathEdge E L r ⟨0, by omega⟩ ∈ M'.1 ∧ v ∈ s(E[r].1, E[r].2)).card =
              (M'.1.filter (fun e ↦ Sum.inl v ∈ e)).card := by
            refine Finset.card_bij
              (fun r _ ↦
                if v = E[r].1 then pathEdge E L r ⟨0, by omega⟩
                else pathEdge E L r ⟨2 * L r, by omega⟩) ?_ ?_ ?_
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
              split_ifs with hv1
              · exact ⟨hr.1, (hmem_inl v r ⟨0, by omega⟩).mpr (Or.inl ⟨hv1, rfl⟩)⟩
              · have hv2 : v = E[r].2 := (Sym2.mem_iff.mp hr.2).resolve_left hv1
                have hlm : pathEdge E L r ⟨2 * L r, by omega⟩ ∈ M'.1 := by
                  rw [halt r ⟨2 * L r, by omega⟩]
                  simp only [Nat.mul_mod_right, ↓reduceIte]; exact hr.1
                exact ⟨hlm, (hmem_inl v r ⟨2 * L r, by omega⟩).mpr (Or.inr ⟨hv2, rfl⟩)⟩
            · intro r₁ _ r₂ _ hEq
              split_ifs at hEq <;>
                · have hsig := pathEdge_inj hE_ne hE_uniq L hEq
                  exact (Sigma.mk.inj_iff.mp hsig).1
            · intro e' he'
              simp only [Finset.mem_filter] at he'
              obtain ⟨r, k, rfl⟩ := (mem_edgeSet_subdivGraph hE_ne L).mp (M'.2.1 e' he'.1)
              obtain ⟨rfl, hk0⟩ | ⟨rfl, hkl⟩ := (hmem_inl v r k).mp he'.2
              · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
                rw [hk_eq] at he' ⊢
                refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.1,
                  Sym2.mem_mk_left _ _⟩, by simp⟩
              · have hk_eq : k = ⟨2 * L r, by omega⟩ := Fin.ext hkl
                rw [hk_eq] at he' ⊢
                have h0m : pathEdge E L r ⟨0, by omega⟩ ∈ M'.1 := by
                  have h := (halt r ⟨2 * L r, by omega⟩).mp he'.1
                  simp only [Nat.mul_mod_right, ↓reduceIte] at h; exact h
                refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0m,
                  Sym2.mem_mk_right _ _⟩, by simp only [(hE_ne r).symm, ↓reduceIte]⟩
          rw [hcard1, hcard2, hM'22 (Sum.inl v)]
      refine ⟨⟨Mset, hM_pm⟩, Subtype.ext ?_⟩
      ext e
      by_cases he : e ∈ (subdivGraph E hE_ne L).edgeSet
      · obtain ⟨r, k, rfl⟩ := (mem_edgeSet_subdivGraph hE_ne L).mp he
        change pathEdge E L r k ∈ mkSub ⟨Mset, hM_pm⟩ ↔ pathEdge E L r k ∈ M'.1
        rw [hmkSub_mem, hMset_mem, halt r k]
      · exact ⟨fun h1 ↦ (he ((hmkSub_pm _).1 e h1)).elim, fun h2 ↦ (he (M'.2.1 e h2)).elim⟩
  refine ⟨Equiv.ofBijective toSub hbij, fun M r k ↦ ?_⟩
  exact hmkSub_mem M r k

/-- In any perfect matching `M'` of `subdivGraph E hE_ne L`, two path edges on the same original
edge `r` with the same index parity have identical matching membership. -/
theorem subdiv_same_parity_iff [Finite V]
    (G : SimpleGraph V) (E : List (V × V))
    (hE_ne : ∀ r : Fin E.length, E[r].1 ≠ E[r].2)
    (hE_uniq : ∀ r₁ r₂ : Fin E.length, s(E[r₁].1, E[r₁].2) = s(E[r₂].1, E[r₂].2) → r₁ = r₂)
    (hE_cov : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ ∃ r : Fin E.length, e = s(E[r].1, E[r].2))
    (L : Fin E.length → ℕ)
    (M' : PerfectMatchingEdges (subdivGraph E hE_ne L))
    (r : Fin E.length) (k₁ k₂ : Fin (2 * L r + 1)) (hpar : k₁.1 % 2 = k₂.1 % 2) :
    pathEdge E L r k₁ ∈ M'.1 ↔ pathEdge E L r k₂ ∈ M'.1 := by
  obtain ⟨e, he⟩ := exists_subdivMatchingEquiv G E hE_ne hE_uniq hE_cov L
  obtain ⟨M, rfl⟩ := e.surjective M'
  rw [he M r k₁, he M r k₂, hpar]

/-- Odd-path subdivision preserves `perfMatchCount` exactly. -/
theorem perfMatchCount_subdivGraph [Finite V]
    (G : SimpleGraph V) (E : List (V × V))
    (hE_ne : ∀ r : Fin E.length, E[r].1 ≠ E[r].2)
    (hE_uniq : ∀ r₁ r₂ : Fin E.length, s(E[r₁].1, E[r₁].2) = s(E[r₂].1, E[r₂].2) → r₁ = r₂)
    (hE_cov : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ ∃ r : Fin E.length, e = s(E[r].1, E[r].2))
    (L : Fin E.length → ℕ) :
    perfMatchCount (subdivGraph E hE_ne L) = perfMatchCount G := by
  obtain ⟨e, _⟩ := exists_subdivMatchingEquiv G E hE_ne hE_uniq hE_cov L
  rw [perfMatchCount_eq, perfMatchCount_eq]
  exact Nat.card_congr
    ((perfectMatchingEquivEdges (subdivGraph E hE_ne L)).trans
      (e.symm.trans (perfectMatchingEquivEdges G).symm))

end OddPathSubdivision

/-! ### 2. Simultaneous Disjoint Sign-Crossing Replacement -/

section DisjointCrossings

variable {U : Type*}

/-- Validity predicate for a list `C` of pairwise edge-disjoint crossings in `H`. Each crossing
`((u₁, u₂), (v₁, v₂))` consists of two distinct edges `s(u₁, u₂) ≠ s(v₁, v₂)` of `H`, and no two
entries of `C` share an edge. -/
@[expose]
def DisjointCrossingList (H : SimpleGraph U) (C : List ((U × U) × (U × U))) : Prop :=
  (∀ c ∈ C, H.Adj c.1.1 c.1.2 ∧ H.Adj c.2.1 c.2.2 ∧ s(c.1.1, c.1.2) ≠ s(c.2.1, c.2.2)) ∧
  ∀ (i j : Fin C.length), i ≠ j →
    s(C[i].1.1, C[i].1.2) ≠ s(C[j].1.1, C[j].1.2) ∧
    s(C[i].1.1, C[i].1.2) ≠ s(C[j].2.1, C[j].2.2) ∧
    s(C[i].2.1, C[i].2.2) ≠ s(C[j].1.1, C[j].1.2) ∧
    s(C[i].2.1, C[i].2.2) ≠ s(C[j].2.1, C[j].2.2)

/-- Simultaneous replacement of all crossings in `C` by disjoint copies of `signCrossingGadget`.
Port `0` connects to `u₁`, port `1` to `v₁`, port `2` to `u₂`, and port `3` to `v₂`. -/
@[expose]
def replaceCrossingsGraph (H : SimpleGraph U) (C : List ((U × U) × (U × U))) :
    SimpleGraph (U ⊕ Fin C.length × Fin 6) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b =>
        H.Adj a b ∧ ∀ c ∈ C, s(a, b) ≠ s(c.1.1, c.1.2) ∧ s(a, b) ≠ s(c.2.1, c.2.2)
    | Sum.inl a, Sum.inr (idx, p) =>
        let c := C[idx]
        (a = c.1.1 ∧ p = 0) ∨ (a = c.2.1 ∧ p = 1) ∨ (a = c.1.2 ∧ p = 2) ∨ (a = c.2.2 ∧ p = 3)
    | Sum.inr (idx, p), Sum.inl a =>
        let c := C[idx]
        (a = c.1.1 ∧ p = 0) ∨ (a = c.2.1 ∧ p = 1) ∨ (a = c.1.2 ∧ p = 2) ∨ (a = c.2.2 ∧ p = 3)
    | Sum.inr (idx₁, p), Sum.inr (idx₂, q) =>
        idx₁ = idx₂ ∧ signCrossingGadget.Adj p q
  symm := ⟨by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩) h
    · exact ⟨h.1.symm, fun c hc ↦ by rw [Sym2.eq_swap]; exact h.2 c hc⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨i, p⟩) h
    · exact H.loopless.irrefl a h.1
    · exact signCrossingGadget.loopless.irrefl p h.2⟩

/-- Edge weights on `replaceCrossingsGraph H C`: weight `-1` solely on `s(4, 5)` inside each
sign-crossing gadget copy, and weight `1` on all other edges. -/
@[expose]
def replaceCrossingsWeight {U : Type*} (C : List ((U × U) × (U × U))) :
    Sym2 (U ⊕ Fin C.length × Fin 6) → ℤ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inr (i, p), Sum.inr (j, q) => if i = j then signCrossingWeight (R := ℤ) s(p, q) else 1
    | _, _ => 1, by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩)
    · rfl
    · rfl
    · rfl
    · by_cases h : i = j
      · subst h; simp only [↓reduceIte, Sym2.eq_swap]
      · simp only [h, Ne.symm h, ↓reduceIte]⟩

theorem replaceCrossingsWeight_inl_inl {U : Type*} (C : List ((U × U) × (U × U))) (a b : U) :
    replaceCrossingsWeight C s(Sum.inl a, Sum.inl b) = 1 := rfl

theorem replaceCrossingsWeight_inl_inr {U : Type*} (C : List ((U × U) × (U × U)))
    (a : U) (i : Fin C.length) (p : Fin 6) :
    replaceCrossingsWeight C s(Sum.inl a, Sum.inr (i, p)) = 1 := rfl

theorem replaceCrossingsWeight_inr_inl {U : Type*} (C : List ((U × U) × (U × U)))
    (i : Fin C.length) (p : Fin 6) (a : U) :
    replaceCrossingsWeight C s(Sum.inr (i, p), Sum.inl a) = 1 := rfl

theorem replaceCrossingsWeight_inr_inr {U : Type*} (C : List ((U × U) × (U × U)))
    (i j : Fin C.length) (p q : Fin 6) :
    replaceCrossingsWeight C s(Sum.inr (i, p), Sum.inr (j, q)) =
      if i = j then signCrossingWeight (R := ℤ) s(p, q) else 1 := rfl

theorem replaceCrossingsWeight_eq_neg_one_iff {U : Type*} (C : List ((U × U) × (U × U)))
    (x y : U ⊕ Fin C.length × Fin 6) :
    replaceCrossingsWeight C s(x, y) = -1 ↔
      ∃ i : Fin C.length,
        (x = Sum.inr (i, 4) ∧ y = Sum.inr (i, 5)) ∨ (x = Sum.inr (i, 5) ∧ y = Sum.inr (i, 4)) := by
  rcases x with a | ⟨i, p⟩ <;> rcases y with b | ⟨j, q⟩
  · simp [replaceCrossingsWeight]
  · simp [replaceCrossingsWeight]
  · simp [replaceCrossingsWeight]
  · simp only [replaceCrossingsWeight, Sym2.lift_mk]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, signCrossingWeight_eq, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · intro h
        by_cases h45 : s(p, q) = s(4, 5)
        · rcases Sym2.eq_iff.mp h45 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨i, Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
          · exact ⟨i, Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
        · simp only [h45, ↓reduceIte] at h; omega
      · rintro ⟨k, ⟨⟨rfl, rfl⟩, ⟨-, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨-, rfl⟩⟩⟩
        · simp
        · simp [Sym2.eq_swap]
    · simp only [hij, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · intro h; omega
      · rintro ⟨k, ⟨⟨rfl, -⟩, ⟨h2, -⟩⟩ | ⟨⟨rfl, -⟩, ⟨h2, -⟩⟩⟩ <;> exact (hij h2.symm).elim

/-- Equivalence on `Sym2` induced by a bijection on vertices. -/
private def sym2Equiv {α β : Type*} (e : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv x := by induction x using Sym2.ind with | _ a b => simp
  right_inv x := by induction x using Sym2.ind with | _ a b => simp

/-- Equivalence on `PerfectMatchingEdges` induced by a graph isomorphism. -/
private def perfectMatchingEquivIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (iso : G₁ ≃g G₂) : PerfectMatchingEdges G₁ ≃ PerfectMatchingEdges G₂ where
  toFun M := ⟨M.1.map (sym2Equiv iso.toEquiv).toEmbedding, by
    classical
    refine ⟨fun e he ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
      induction e₀ using Sym2.ind with | _ a b => exact iso.map_rel_iff.mpr (M.2.1 _ he₀)
    · have hfilt : (M.1.map (sym2Equiv iso.toEquiv).toEmbedding).filter (fun e ↦ v ∈ e) =
          (M.1.filter (fun e ↦ iso.symm v ∈ e)).map (sym2Equiv iso.toEquiv).toEmbedding := by
        ext e; simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨e₀, he₀, rfl⟩, hvin⟩
          obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hvin
          exact ⟨e₀, ⟨he₀, by simpa using ha⟩, rfl⟩
        · rintro ⟨e₀, ⟨he₀, hvin⟩, rfl⟩
          exact ⟨⟨e₀, he₀, rfl⟩,
            Sym2.mem_map.mpr ⟨iso.symm v, hvin, iso.apply_symm_apply v⟩⟩
      convert (by rw [hfilt, Finset.card_map]; convert M.2.2 (iso.symm v) :
        ((M.1.map (sym2Equiv iso.toEquiv).toEmbedding).filter (fun e ↦ v ∈ e)).card = 1)⟩
  invFun M := ⟨M.1.map (sym2Equiv iso.toEquiv).symm.toEmbedding, by
    classical
    refine ⟨fun e he ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
      induction e₀ using Sym2.ind with | _ a b => exact iso.symm.map_rel_iff.mpr (M.2.1 _ he₀)
    · have hfilt : (M.1.map (sym2Equiv iso.toEquiv).symm.toEmbedding).filter (fun e ↦ v ∈ e) =
          (M.1.filter (fun e ↦ iso v ∈ e)).map (sym2Equiv iso.toEquiv).symm.toEmbedding := by
        ext e; simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨e₀, he₀, rfl⟩, hvin⟩
          obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hvin
          refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
          change iso (iso.symm a) ∈ e₀
          rwa [iso.apply_symm_apply]
        · rintro ⟨e₀, ⟨he₀, hvin⟩, rfl⟩
          exact ⟨⟨e₀, he₀, rfl⟩,
            Sym2.mem_map.mpr ⟨iso v, hvin, iso.symm_apply_apply v⟩⟩
      convert (by rw [hfilt, Finset.card_map]; convert M.2.2 (iso v) :
        ((M.1.map (sym2Equiv iso.toEquiv).symm.toEmbedding).filter (fun e ↦ v ∈ e)).card = 1)⟩
  left_inv M := Subtype.ext (by
    ext e; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, h⟩; rwa [← h, Equiv.symm_apply_apply]
    · intro he; exact ⟨sym2Equiv iso.toEquiv e, ⟨e, he, rfl⟩, Equiv.symm_apply_apply _ e⟩)
  right_inv M := Subtype.ext (by
    ext e; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, h⟩; rwa [← h, Equiv.apply_symm_apply]
    · intro he; exact ⟨(sym2Equiv iso.toEquiv).symm e, ⟨e, he, rfl⟩, Equiv.apply_symm_apply _ e⟩)

/-- Weight-preserving graph isomorphism between `(G₁, w₁)` and `(G₂, w₂)` preserves
`perfMatchWeighted`. -/
theorem perfMatchWeighted_congr_iso {V₁ V₂ R : Type*} [Finite V₁] [Finite V₂] [CommRing R]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (w₁ : Sym2 V₁ → R) (w₂ : Sym2 V₂ → R)
    (iso : G₁ ≃g G₂) (hw : ∀ x y : V₁, w₂ s(iso x, iso y) = w₁ s(x, y)) :
    perfMatchWeighted G₁ w₁ = perfMatchWeighted G₂ w₂ := by
  classical
  have : Fintype V₁ := Fintype.ofFinite V₁
  have : Fintype V₂ := Fintype.ofFinite V₂
  have : Fintype (PerfectMatchingEdges G₁) := Fintype.ofFinite _
  have : Fintype (PerfectMatchingEdges G₂) := Fintype.ofFinite _
  rw [perfMatchWeighted_eq_sum_edges, perfMatchWeighted_eq_sum_edges]
  have hsum : (∑ M : PerfectMatchingEdges G₁, ∏ e ∈ M.1, w₁ e) =
      ∑ M : PerfectMatchingEdges G₂, ∏ e ∈ M.1, w₂ e := by
    refine Fintype.sum_equiv (perfectMatchingEquivIso iso) _ _ fun M ↦ ?_
    change (∏ e ∈ M.1, w₁ e) = ∏ e ∈ M.1.map (sym2Equiv iso.toEquiv).toEmbedding, w₂ e
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b => exact (hw a b).symm
  convert hsum using 1 <;> exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

private noncomputable def reconEdges [Fintype U] [DecidableEq U]
    (C : List ((U × U) × (U × U)))
    (S : Finset (Sym2 (U ⊕ Fin C.length × Fin 6))) : Finset (Sym2 U) :=
  (Finset.univ.filter fun e : Sym2 U ↦ Sym2.map Sum.inl e ∈ S) ∪
    (C.attach.toFinset.filter fun c ↦
      ∃ idx : Fin C.length, C[idx] = c.1 ∧
        s(Sum.inl c.1.1.1, Sum.inr (idx, 0)) ∈ S).image (fun c ↦ s(c.1.1.1, c.1.1.2)) ∪
    (C.attach.toFinset.filter fun c ↦
      ∃ idx : Fin C.length, C[idx] = c.1 ∧
        s(Sum.inl c.1.2.1, Sum.inr (idx, 1)) ∈ S).image (fun c ↦ s(c.1.2.1, c.1.2.2))

private def replaceCrossingsConsIso (H : SimpleGraph U) (c : (U × U) × (U × U))
    (cs : List ((U × U) × (U × U))) :
    replaceCrossingsGraph H (c :: cs) ≃g
      insertSignCrossing (replaceCrossingsGraph H cs)
        (Sum.inl c.1.1) (Sum.inl c.1.2) (Sum.inl c.2.1) (Sum.inl c.2.2) where
  toFun := fun x ↦ match x with
    | Sum.inl a => Sum.inl (Sum.inl a)
    | Sum.inr (idx, p) =>
        Fin.cases (Sum.inr p) (fun idx' ↦ Sum.inl (Sum.inr (idx', p))) idx
  invFun := fun y ↦ match y with
    | Sum.inl (Sum.inl a) => Sum.inl a
    | Sum.inl (Sum.inr (idx', p)) => Sum.inr (idx'.succ, p)
    | Sum.inr p => Sum.inr (0, p)
  left_inv := by
    rintro (a | ⟨idx, p⟩)
    · rfl
    · exact Fin.cases rfl (fun _ ↦ rfl) idx
  right_inv := by rintro ((a | ⟨idx', p⟩) | p) <;> rfl
  map_rel_iff' := by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩)
    · simp only [replaceCrossingsGraph, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨hab, hcs_ab⟩, hne1, hne2⟩
        exact ⟨hab, ⟨fun h ↦ hne1 (congrArg (Sym2.map Sum.inl) h),
          fun h ↦ hne2 (congrArg (Sym2.map Sum.inl) h)⟩, hcs_ab⟩
      · rintro ⟨hab, ⟨hne1, hne2⟩, hcs_ab⟩
        exact ⟨⟨hab, hcs_ab⟩, fun h ↦ hne1 (Sym2.map.injective Sum.inl_injective h),
          fun h ↦ hne2 (Sym2.map.injective Sum.inl_injective h)⟩
    · exact Fin.cases
        (by simp [replaceCrossingsGraph, insertSignCrossing_adj_inl_inr])
        (fun j' ↦ by simp [replaceCrossingsGraph, insertSignCrossing_adj_inl_inl]) j
    · exact Fin.cases
        (by simp [replaceCrossingsGraph, insertSignCrossing_adj_inr_inl])
        (fun i' ↦ by simp [replaceCrossingsGraph, insertSignCrossing_adj_inl_inl]) i
    · exact Fin.cases
        (Fin.cases (by simp [replaceCrossingsGraph, insertSignCrossing_adj_inr_inr])
          (fun j' ↦ by
            simp [replaceCrossingsGraph, insertSignCrossing_adj_inr_inl,
              (Fin.succ_ne_zero j').symm]) j)
        (fun i' ↦ Fin.cases
          (by simp [replaceCrossingsGraph, insertSignCrossing_adj_inl_inr, Fin.succ_ne_zero i'])
          (fun j' ↦ by simp [replaceCrossingsGraph, insertSignCrossing_adj_inl_inl]) j) i

private theorem replaceCrossingsCons_weight (H : SimpleGraph U) (c : (U × U) × (U × U))
    (cs : List ((U × U) × (U × U))) (e : Sym2 (U ⊕ Fin (c :: cs).length × Fin 6)) :
    insertSignCrossingWeight (replaceCrossingsWeight cs)
      (sym2Equiv (replaceCrossingsConsIso H c cs).toEquiv e) =
    replaceCrossingsWeight (c :: cs) e := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with a | ⟨i, p⟩ <;> rcases y with b | ⟨j, q⟩
    · rfl
    · exact Fin.cases rfl (fun _ ↦ rfl) j
    · exact Fin.cases rfl (fun _ ↦ rfl) i
    · exact Fin.cases
        (Fin.cases (by simp [sym2Equiv, replaceCrossingsConsIso, replaceCrossingsWeight])
          (fun j' ↦ by
            simp [sym2Equiv, replaceCrossingsConsIso, replaceCrossingsWeight,
              (Fin.succ_ne_zero j').symm]) j)
        (fun i' ↦ Fin.cases
          (by
            simp [sym2Equiv, replaceCrossingsConsIso, replaceCrossingsWeight, Fin.succ_ne_zero i'])
          (fun j' ↦ by
            simp [sym2Equiv, replaceCrossingsConsIso, replaceCrossingsWeight]) j) i

private theorem replaceCrossingsCons_recon_eq [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (c : (U × U) × (U × U)) (cs : List ((U × U) × (U × U)))
    (E : PerfectMatchingEdges (replaceCrossingsGraph H (c :: cs))) :
    let u₁ : U ⊕ Fin cs.length × Fin 6 := Sum.inl c.1.1
    let u₂ : U ⊕ Fin cs.length × Fin 6 := Sum.inl c.1.2
    let v₁ : U ⊕ Fin cs.length × Fin 6 := Sum.inl c.2.1
    let v₂ : U ⊕ Fin cs.length × Fin 6 := Sum.inl c.2.2
    let ePM := perfectMatchingEquivIso (replaceCrossingsConsIso H c cs)
    reconEdges (c :: cs) E.1 =
      reconEdges cs
        ((Finset.univ.filter fun e : Sym2 (U ⊕ Fin cs.length × Fin 6) ↦
            Sym2.map Sum.inl e ∈ (ePM E).1) ∪
          (if externalEdge u₁ u₂ v₁ v₂ 0 ∈ (ePM E).1 then {s(u₁, u₂)} else ∅) ∪
          (if externalEdge u₁ u₂ v₁ v₂ 1 ∈ (ePM E).1 then {s(v₁, v₂)} else ∅)) := by
  intro u₁ u₂ v₁ v₂ ePM
  let mapE := sym2Equiv (replaceCrossingsConsIso H c cs).toEquiv
  have hmap_mem : ∀ e, mapE e ∈ (ePM E).1 ↔ e ∈ E.1 := fun e ↦ by
    simp [ePM, perfectMatchingEquivIso, mapE]
  have hinl_iff : ∀ e : Sym2 U,
      Sym2.map Sum.inl (Sym2.map Sum.inl e) ∈ (ePM E).1 ↔ Sym2.map Sum.inl e ∈ E.1 := fun e ↦ by
    induction e using Sym2.ind with | _ a b => exact hmap_mem s(Sum.inl a, Sum.inl b)
  have h0_iff : externalEdge u₁ u₂ v₁ v₂ 0 ∈ (ePM E).1 ↔
      s(Sum.inl c.1.1, Sum.inr ((0 : Fin (c :: cs).length), 0)) ∈ E.1 :=
    hmap_mem s(Sum.inl c.1.1, Sum.inr (0, 0))
  have h1_iff : externalEdge u₁ u₂ v₁ v₂ 1 ∈ (ePM E).1 ↔
      s(Sum.inl c.2.1, Sum.inr ((0 : Fin (c :: cs).length), 1)) ∈ E.1 :=
    hmap_mem s(Sum.inl c.2.1, Sum.inr (0, 1))
  have hsucc0_iff : ∀ (idx : Fin cs.length) (a : U),
      Sym2.map Sum.inl s(Sum.inl a, Sum.inr (idx, (0 : Fin 6))) ∈ (ePM E).1 ↔
        s(Sum.inl a, Sum.inr (idx.succ, 0)) ∈ E.1 := fun idx a ↦
    hmap_mem s(Sum.inl a, Sum.inr (idx.succ, 0))
  have hsucc1_iff : ∀ (idx : Fin cs.length) (a : U),
      Sym2.map Sum.inl s(Sum.inl a, Sum.inr (idx, (1 : Fin 6))) ∈ (ePM E).1 ↔
        s(Sum.inl a, Sum.inr (idx.succ, 1)) ∈ E.1 := fun idx a ↦
    hmap_mem s(Sum.inl a, Sum.inr (idx.succ, 1))
  ext e
  simp only [reconEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, List.mem_toFinset, List.mem_attach, Subtype.exists, h0_iff, h1_iff]
  constructor
  · rintro ((he | ⟨x, hx, ⟨idx, hidx, hmem⟩, rfl⟩) | ⟨x, hx, ⟨idx, hidx, hmem⟩, rfl⟩)
    · left; left; left; left; exact (hinl_iff e).mpr he
    · refine Fin.cases ?_ ?_ idx hidx hmem
      · intro hidx hmem; change c = x at hidx; subst hidx
        left; left; left; right
        simp only [hmem, ↓reduceIte, Finset.mem_singleton]; rfl
      · intro idx' hidx hmem; change cs[idx'] = x at hidx
        left; right
        refine ⟨x, by rw [← hidx]; exact List.getElem_mem _, ⟨idx', hidx, ?_⟩, rfl⟩
        left; left; exact (hsucc0_iff idx' x.1.1).mpr hmem
    · refine Fin.cases ?_ ?_ idx hidx hmem
      · intro hidx hmem; change c = x at hidx; subst hidx
        left; left; right
        simp only [hmem, ↓reduceIte, Finset.mem_singleton]; rfl
      · intro idx' hidx hmem; change cs[idx'] = x at hidx
        right
        refine ⟨x, by rw [← hidx]; exact List.getElem_mem _, ⟨idx', hidx, ?_⟩, rfl⟩
        left; left; exact (hsucc1_iff idx' x.2.1).mpr hmem
  · rintro ((((he | he) | he) | ⟨x, hx, ⟨idx', hidx, hmem⟩, rfl⟩) |
        ⟨x, hx, ⟨idx', hidx, hmem⟩, rfl⟩)
    · left; left; exact (hinl_iff e).mp he
    · split_ifs at he with h0
      · rw [Finset.mem_singleton] at he
        have he' : e = s(c.1.1, c.1.2) := Sym2.map.injective Sum.inl_injective he
        subst he'; left; right
        exact ⟨c, List.mem_cons_self .., ⟨0, rfl, h0⟩, rfl⟩
      · exact (Finset.notMem_empty _ he).elim
    · split_ifs at he with h1
      · rw [Finset.mem_singleton] at he
        have he' : e = s(c.2.1, c.2.2) := Sym2.map.injective Sum.inl_injective he
        subst he'; right
        exact ⟨c, List.mem_cons_self .., ⟨0, rfl, h1⟩, rfl⟩
      · exact (Finset.notMem_empty _ he).elim
    · rcases hmem with (hmem | hmem) | hmem
      · left; right
        exact ⟨x, List.mem_cons_of_mem c hx, ⟨idx'.succ, hidx, (hsucc0_iff idx' x.1.1).mp hmem⟩,
          rfl⟩
      · exfalso; split_ifs at hmem with h0
        · rw [Finset.mem_singleton] at hmem; simp [u₁, u₂] at hmem
        · exact Finset.notMem_empty _ hmem
      · exfalso; split_ifs at hmem with h1
        · rw [Finset.mem_singleton] at hmem; simp [v₁, v₂] at hmem
        · exact Finset.notMem_empty _ hmem
    · rcases hmem with (hmem | hmem) | hmem
      · right
        exact ⟨x, List.mem_cons_of_mem c hx, ⟨idx'.succ, hidx, (hsucc1_iff idx' x.2.1).mp hmem⟩,
          rfl⟩
      · exfalso; split_ifs at hmem with h0
        · rw [Finset.mem_singleton] at hmem; simp [u₁, u₂] at hmem
        · exact Finset.notMem_empty _ hmem
      · exfalso; split_ifs at hmem with h1
        · rw [Finset.mem_singleton] at hmem; simp [v₁, v₂] at hmem
        · exact Finset.notMem_empty _ hmem

/-- Exact evaluation of `perfMatchWeightedInt` on `replaceCrossingsGraph H C`: each crossing
`((u₁, u₂), (v₁, v₂)) ∈ C` multiplies every perfect matching `M` of `H` by `-1` if both edges
are in `M` and `1` otherwise. -/
theorem perfMatchWeightedInt_replaceCrossingsGraph [Finite U]
    (H : SimpleGraph U) (C : List ((U × U) × (U × U))) (hC : DisjointCrossingList H C) :
    perfMatchWeightedInt (replaceCrossingsGraph H C) (replaceCrossingsWeight C) =
      (let : DecidableEq U := Classical.decEq U
       let : Fintype (PerfectMatchingEdges H) := Fintype.ofFinite _
       ∑ M : PerfectMatchingEdges H,
         (C.map fun c ↦
           if s(c.1.1, c.1.2) ∈ M.1 ∧ s(c.2.1, c.2.2) ∈ M.1 then (-1 : ℤ) else 1).prod) := by
  classical
  have : Fintype U := Fintype.ofFinite U
  suffices hgen : ∀ (C : List ((U × U) × (U × U))), DisjointCrossingList H C →
      ∀ (ψ : Finset (Sym2 U) → ℤ),
        (∑ E : PerfectMatchingEdges (replaceCrossingsGraph H C),
          ψ (reconEdges C E.1) * ∏ e ∈ E.1, replaceCrossingsWeight C e) =
        ∑ M : PerfectMatchingEdges H,
          ψ M.1 * (C.map fun c ↦
            if s(c.1.1, c.1.2) ∈ M.1 ∧ s(c.2.1, c.2.2) ∈ M.1 then (-1 : ℤ) else 1).prod by
    have h1 := hgen C hC (fun _ ↦ (1 : ℤ))
    simp only [one_mul] at h1
    rw [perfMatchWeightedInt_eq, perfMatchWeighted_eq_sum_edges]
    convert h1 using 1 <;> exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  intro C hC
  induction C with
  | nil =>
    intro ψ
    let ePM : PerfectMatchingEdges (replaceCrossingsGraph H []) ≃ PerfectMatchingEdges H :=
      { toFun := fun E ↦ ⟨Finset.univ.filter (fun e : Sym2 U ↦ Sym2.map Sum.inl e ∈ E.1), by
          constructor
          · intro e he
            have h1 := E.2.1 _ (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with | _ a b => exact h1.1
          · intro v
            have hcard : (Finset.univ.filter (fun e : Sym2 U ↦ Sym2.map Sum.inl e ∈ E.1) |>.filter
                (fun e ↦ v ∈ e)).card = (E.1.filter (fun e ↦ Sum.inl v ∈ e)).card := by
              refine Finset.card_bij (fun e _ ↦ Sym2.map Sum.inl e) ?_ ?_ ?_
              · intro e he
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                exact ⟨he.1, by induction e using Sym2.ind with | _ a b => simpa using he.2⟩
              · intro e₁ _ e₂ _ h; exact Sym2.map.injective Sum.inl_injective h
              · intro e he
                simp only [Finset.mem_filter] at he
                induction e using Sym2.ind with
                | _ x y =>
                  rcases x with a | ⟨i, _⟩; swap; · exact i.elim0
                  rcases y with b | ⟨j, _⟩; swap; · exact j.elim0
                  refine ⟨s(a, b), ?_, rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨he.1, by simpa using he.2⟩
            rw [hcard]; convert E.2.2 (Sum.inl v)⟩
        invFun := fun M ↦ ⟨M.1.image (Sym2.map Sum.inl), by
          constructor
          · intro e he
            obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
            induction e₀ using Sym2.ind with | _ a b => exact ⟨M.2.1 _ he₀, by simp⟩
          · rintro (v | ⟨i, _⟩)
            · have hcard : ((M.1.image (Sym2.map (Sum.inl : U → U ⊕ Fin 0 × Fin 6))).filter
                  (fun e ↦ Sum.inl v ∈ e)).card = (M.1.filter (fun e ↦ v ∈ e)).card := by
                rw [Finset.filter_image, Finset.card_image_of_injective _
                  (Sym2.map.injective Sum.inl_injective)]
                congr 1; ext e; induction e using Sym2.ind with | _ a b => simp
              convert hcard.trans (M.2.2 v)
            · exact i.elim0⟩
        left_inv := fun E ↦ Subtype.ext (by
          ext e
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          induction e using Sym2.ind with
          | _ x y =>
            rcases x with a | ⟨i, _⟩; swap; · exact i.elim0
            rcases y with b | ⟨j, _⟩; swap; · exact j.elim0
            constructor
            · rintro ⟨e₀, he₀, heq⟩; rwa [← heq]
            · intro h; exact ⟨s(a, b), h, rfl⟩)
        right_inv := fun M ↦ Subtype.ext (by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            (Sym2.map.injective Sum.inl_injective).eq_iff, exists_eq_right]) }
    refine Fintype.sum_equiv ePM _ _ fun E ↦ ?_
    have hw1 : (∏ e ∈ E.1, replaceCrossingsWeight ([] : List ((U × U) × (U × U))) e) = 1 :=
      Finset.prod_eq_one fun e _ ↦ by
        induction e using Sym2.ind with
        | _ x y =>
          rcases x with a | ⟨i, _⟩; swap; · exact i.elim0
          rcases y with b | ⟨j, _⟩; swap; · exact j.elim0
          rfl
    simp only [hw1, reconEdges, List.map_nil, List.prod_nil, mul_one, List.attach_nil,
      List.toFinset_nil, Finset.filter_empty, Finset.image_empty, Finset.union_empty]
    rfl
  | cons c cs ih =>
    intro ψ
    have hcs : DisjointCrossingList H cs :=
      ⟨fun x hx ↦ hC.1 x (List.mem_cons_of_mem c hx),
        fun i j hij ↦ hC.2 i.succ j.succ (fun h ↦ hij (Fin.succ_inj.mp h))⟩
    have hc_adj := hC.1 c (List.mem_cons_self ..)
    have hc_disj : ∀ x ∈ cs,
        s(c.1.1, c.1.2) ≠ s(x.1.1, x.1.2) ∧ s(c.1.1, c.1.2) ≠ s(x.2.1, x.2.2) ∧
        s(c.2.1, c.2.2) ≠ s(x.1.1, x.1.2) ∧ s(c.2.1, c.2.2) ≠ s(x.2.1, x.2.2) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact hC.2 0 ⟨j + 1, by simp [hj]⟩ (by simp [Fin.ext_iff])
    let Gcs := replaceCrossingsGraph H cs
    let u₁ : U ⊕ Fin cs.length × Fin 6 := Sum.inl c.1.1
    let u₂ : U ⊕ Fin cs.length × Fin 6 := Sum.inl c.1.2
    let v₁ : U ⊕ Fin cs.length × Fin 6 := Sum.inl c.2.1
    let v₂ : U ⊕ Fin cs.length × Fin 6 := Sum.inl c.2.2
    have hu_adj : Gcs.Adj u₁ u₂ :=
      ⟨hc_adj.1, fun x hx ↦ ⟨(hc_disj x hx).1, (hc_disj x hx).2.1⟩⟩
    have hv_adj : Gcs.Adj v₁ v₂ :=
      ⟨hc_adj.2.1, fun x hx ↦ ⟨(hc_disj x hx).2.2.1, (hc_disj x hx).2.2.2⟩⟩
    have huv_ne : s(u₁, u₂) ≠ s(v₁, v₂) := fun h ↦
      hc_adj.2.2 (Sym2.map.injective Sum.inl_injective h)
    let ψ' : Finset (Sym2 (U ⊕ Fin cs.length × Fin 6)) → ℤ := fun S ↦ ψ (reconEdges cs S)
    have hstep := sum_insertSignCrossing_mul Gcs (replaceCrossingsWeight cs)
      u₁ u₂ v₁ v₂ hu_adj hv_adj huv_ne rfl rfl ψ'
    let ePM := perfectMatchingEquivIso (replaceCrossingsConsIso H c cs)
    have hmem_recon_c : ∀ M : PerfectMatchingEdges Gcs,
        (s(u₁, u₂) ∈ M.1 ↔ s(c.1.1, c.1.2) ∈ reconEdges cs M.1) ∧
        (s(v₁, v₂) ∈ M.1 ↔ s(c.2.1, c.2.2) ∈ reconEdges cs M.1) := by
      intro M
      constructor
      · simp only [reconEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, List.mem_toFinset, List.mem_attach, Subtype.exists]
        constructor
        · intro h; exact Or.inl (Or.inl h)
        · rintro ((h | ⟨x, hx, _, heq⟩) | ⟨x, hx, _, heq⟩)
          · exact h
          · exact ((hc_disj x hx).1 heq.symm).elim
          · exact ((hc_disj x hx).2.1 heq.symm).elim
      · simp only [reconEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, List.mem_toFinset, List.mem_attach, Subtype.exists]
        constructor
        · intro h; exact Or.inl (Or.inl h)
        · rintro ((h | ⟨x, hx, _, heq⟩) | ⟨x, hx, _, heq⟩)
          · exact h
          · exact ((hc_disj x hx).2.2.1 heq.symm).elim
          · exact ((hc_disj x hx).2.2.2 heq.symm).elim
    have hsum1 :
        (∑ E : PerfectMatchingEdges (replaceCrossingsGraph H (c :: cs)),
          ψ (reconEdges (c :: cs) E.1) * ∏ e ∈ E.1, replaceCrossingsWeight (c :: cs) e) =
        ∑ E : PerfectMatchingEdges (insertSignCrossing Gcs u₁ u₂ v₁ v₂),
          ψ' ((Finset.univ.filter fun e : Sym2 (U ⊕ Fin cs.length × Fin 6) ↦
                Sym2.map Sum.inl e ∈ E.1) ∪
            (if externalEdge u₁ u₂ v₁ v₂ 0 ∈ E.1 then {s(u₁, u₂)} else ∅) ∪
            (if externalEdge u₁ u₂ v₁ v₂ 1 ∈ E.1 then {s(v₁, v₂)} else ∅)) *
          ∏ e ∈ E.1, insertSignCrossingWeight (replaceCrossingsWeight cs) e := by
      refine Fintype.sum_equiv ePM _ _ fun E ↦ ?_
      have hrec := replaceCrossingsCons_recon_eq H c cs E
      dsimp only [ψ']
      rw [hrec]
      congr 1
      change (∏ e ∈ E.1, replaceCrossingsWeight (c :: cs) e) =
        ∏ e ∈ E.1.map (sym2Equiv (replaceCrossingsConsIso H c cs).toEquiv).toEmbedding,
          insertSignCrossingWeight (replaceCrossingsWeight cs) e
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun e _ ↦ (replaceCrossingsCons_weight H c cs e).symm
    have hih := ih hcs (fun S ↦ ψ S * (if s(c.1.1, c.1.2) ∈ S ∧ s(c.2.1, c.2.2) ∈ S then -1 else 1))
    calc _ = ∑ M : PerfectMatchingEdges Gcs,
               (ψ' M.1 * (if s(u₁, u₂) ∈ M.1 ∧ s(v₁, v₂) ∈ M.1 then (-1 : ℤ) else 1)) *
               ∏ e ∈ M.1, replaceCrossingsWeight cs e := by
             rw [hsum1]
             convert hstep using 1
             · refine Finset.sum_congr (by ext; simp) fun E _ ↦ ?_
               congr 1; congr 1; ext y
               by_cases h0 : externalEdge u₁ u₂ v₁ v₂ 0 ∈ E.1 <;>
                 by_cases h1 : externalEdge u₁ u₂ v₁ v₂ 1 ∈ E.1 <;>
                 simp [h0, h1]
             · refine Finset.sum_congr (by ext; simp) fun M _ ↦ ?_
               congr 2; split_ifs <;> simp_all
         _ = ∑ M : PerfectMatchingEdges H,
               (ψ M.1 * (if s(c.1.1, c.1.2) ∈ M.1 ∧ s(c.2.1, c.2.2) ∈ M.1 then -1 else 1)) *
               (cs.map fun x ↦
                 if s(x.1.1, x.1.2) ∈ M.1 ∧ s(x.2.1, x.2.2) ∈ M.1 then (-1 : ℤ) else 1).prod := by
             convert hih using 1
             refine Finset.sum_congr (by ext; simp) fun M _ ↦ ?_
             congr 2
             simp only [(hmem_recon_c M).1, (hmem_recon_c M).2]
         _ = _ := by
             refine Finset.sum_congr rfl fun M _ ↦ ?_
             simp only [List.map_cons, List.prod_cons]; ring

/-- **Twin-Crossing Cancellation Theorem**: if a disjoint crossing list `C` is formed by flattening
twin pairs `((a₁, b₁), (a₂, b₂))` whose edges have identical matching membership in every perfect
matching of `H`, then `perfMatchWeightedInt (replaceCrossingsGraph H C) (replaceCrossingsWeight C)`
equals `(perfMatchCount H : ℤ)`! -/
theorem perfMatchWeightedInt_replaceCrossingsGraph_of_twinPairs [Finite U]
    (H : SimpleGraph U)
    (pairs : List (((U × U) × (U × U)) × ((U × U) × (U × U))))
    (hC : DisjointCrossingList H (pairs.flatMap fun p ↦ [p.1, p.2]))
    (htwin : ∀ p ∈ pairs, ∀ M : PerfectMatchingEdges H,
      (s(p.1.1.1, p.1.1.2) ∈ M.1 ↔ s(p.2.1.1, p.2.1.2) ∈ M.1) ∧
      (s(p.1.2.1, p.1.2.2) ∈ M.1 ↔ s(p.2.2.1, p.2.2.2) ∈ M.1)) :
    perfMatchWeightedInt
        (replaceCrossingsGraph H (pairs.flatMap fun p ↦ [p.1, p.2]))
        (replaceCrossingsWeight (pairs.flatMap fun p ↦ [p.1, p.2])) =
      (perfMatchCount H : ℤ) := by
  classical
  have : Fintype U := Fintype.ofFinite U
  have : Fintype (PerfectMatchingEdges H) := Fintype.ofFinite _
  rw [perfMatchWeightedInt_replaceCrossingsGraph H _ hC]
  have hone : ∀ M : PerfectMatchingEdges H,
      ((pairs.flatMap fun p ↦ [p.1, p.2]).map fun c ↦
        if s(c.1.1, c.1.2) ∈ M.1 ∧ s(c.2.1, c.2.2) ∈ M.1 then (-1 : ℤ) else 1).prod = 1 := by
    intro M
    induction pairs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.prod_cons]
      have h1 := htwin p (List.mem_cons_self ..) M
      have hpair :
          (if s(p.1.1.1, p.1.1.2) ∈ M.1 ∧ s(p.1.2.1, p.1.2.2) ∈ M.1 then (-1 : ℤ) else 1) *
          (if s(p.2.1.1, p.2.1.2) ∈ M.1 ∧ s(p.2.2.1, p.2.2.2) ∈ M.1 then (-1 : ℤ) else 1) = 1 := by
        simp only [h1.1, h1.2]
        split_ifs <;> norm_num
      have hrest :
          ((ps.flatMap fun q ↦ [q.1, q.2]).map fun c ↦
            if s(c.1.1, c.1.2) ∈ M.1 ∧ s(c.2.1, c.2.2) ∈ M.1 then (-1 : ℤ) else 1).prod = 1 :=
        ih (by
          refine ⟨fun c hc ↦ hC.1 c (by simp [hc]), fun i j hij ↦ ?_⟩
          have hi : i.1 + 2 < ((p :: ps).flatMap fun q ↦ [q.1, q.2]).length := by
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
            omega
          have hj : j.1 + 2 < ((p :: ps).flatMap fun q ↦ [q.1, q.2]).length := by
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
            omega
          have hne : (⟨i.1 + 2, hi⟩ : Fin _) ≠ ⟨j.1 + 2, hj⟩ := fun h ↦
            hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          simpa [List.flatMap_cons] using hC.2 ⟨i.1 + 2, hi⟩ ⟨j.1 + 2, hj⟩ hne)
          (fun q hq ↦ htwin q (List.mem_cons_of_mem p hq))
      rw [← mul_assoc, hpair, one_mul, hrest]
  simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [perfMatchCount_eq, Nat.card_eq_fintype_card, Fintype.card_congr (perfectMatchingEquivEdges H)]
  convert rfl

end DisjointCrossings

/-! ### 3. Straight-Line Segment Geometry & L¹-Diamond Sign-Crossing Drawing -/

section SegmentGeometry

open Complex Set

theorem segment_re (z₁ z₂ : ℂ) (t : unitInterval) :
    (_root_.Path.segment z₁ z₂ t).re = (1 - (t : ℝ)) * z₁.re + (t : ℝ) * z₂.re := by
  simp [_root_.Path.segment, AffineMap.lineMap_apply_module]

theorem segment_im (z₁ z₂ : ℂ) (t : unitInterval) :
    (_root_.Path.segment z₁ z₂ t).im = (1 - (t : ℝ)) * z₁.im + (t : ℝ) * z₂.im := by
  simp [_root_.Path.segment, AffineMap.lineMap_apply_module]

theorem segment_injective {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    Function.Injective (_root_.Path.segment z₁ z₂) := by
  intro t₁ t₂ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [segment_re, segment_re] at hre
  rw [segment_im, segment_im] at him
  by_contra hne_t
  have hne_val : (t₁ : ℝ) - (t₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hne_t (Subtype.ext heq))
  have hr : z₁.re = z₂.re := by
    have : ((t₁ : ℝ) - (t₂ : ℝ)) * (z₂.re - z₁.re) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact (hne_val h1).elim
    · linarith
  have hi : z₁.im = z₂.im := by
    have : ((t₁ : ℝ) - (t₂ : ℝ)) * (z₂.im - z₁.im) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact (hne_val h1).elim
    · linarith
  exact hne (Complex.ext hr hi)

theorem segment_range_symm (z₁ z₂ : ℂ) :
    Set.range (_root_.Path.segment z₂ z₁) = Set.range (_root_.Path.segment z₁ z₂) := by
  ext w
  simp only [Set.mem_range]
  constructor <;> rintro ⟨t, rfl⟩
  · refine ⟨⟨1 - (t : ℝ), ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩, ?_⟩
    apply Complex.ext
    · simp only [segment_re]; ring
    · simp only [segment_im]; ring
  · refine ⟨⟨1 - (t : ℝ), ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩, ?_⟩
    apply Complex.ext
    · simp only [segment_re]; ring
    · simp only [segment_im]; ring

theorem segment_re_bounds {z₁ z₂ : ℂ} {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    min z₁.re z₂.re ≤ (_root_.Path.segment z₁ z₂ t).re ∧
    (_root_.Path.segment z₁ z₂ t).re ≤ max z₁.re z₂.re := by
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [segment_re]
  constructor
  · have h1 := min_le_left z₁.re z₂.re
    have h2 := min_le_right z₁.re z₂.re
    nlinarith
  · have h1 := le_max_left z₁.re z₂.re
    have h2 := le_max_right z₁.re z₂.re
    nlinarith

theorem segment_im_bounds {z₁ z₂ : ℂ} {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    min z₁.im z₂.im ≤ (_root_.Path.segment z₁ z₂ t).im ∧
    (_root_.Path.segment z₁ z₂ t).im ≤ max z₁.im z₂.im := by
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [segment_im]
  constructor
  · have h1 := min_le_left z₁.im z₂.im
    have h2 := min_le_right z₁.im z₂.im
    nlinarith
  · have h1 := le_max_left z₁.im z₂.im
    have h2 := le_max_right z₁.im z₂.im
    nlinarith

theorem segment_re_strict {z₁ z₂ : ℂ} (hne : z₁.re ≠ z₂.re) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) :
    min z₁.re z₂.re < (_root_.Path.segment z₁ z₂ t).re ∧
    (_root_.Path.segment z₁ z₂ t).re < max z₁.re z₂.re := by
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [segment_re]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]; constructor <;> nlinarith
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]; constructor <;> nlinarith

theorem segment_im_strict {z₁ z₂ : ℂ} (hne : z₁.im ≠ z₂.im) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) :
    min z₁.im z₂.im < (_root_.Path.segment z₁ z₂ t).im ∧
    (_root_.Path.segment z₁ z₂ t).im < max z₁.im z₂.im := by
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [segment_im]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]; constructor <;> nlinarith
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]; constructor <;> nlinarith

theorem segment_disjoint_of_same_apex {a b₁ b₂ : ℂ}
    (hb : b₁.im = b₂.im) (hab : b₁.im ≠ a.im) (hne : b₁.re ≠ b₂.re) :
    Disjoint ((_root_.Path.segment a b₁) '' Ioo 0 1) ((_root_.Path.segment a b₂) '' Ioo 0 1) := by
  rw [Set.disjoint_left]
  rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
  have him := congrArg Complex.im heq
  have hre := congrArg Complex.re heq
  rw [segment_im, segment_im, hb] at him
  rw [segment_re, segment_re] at hre
  have ht_eq : (t₁ : ℝ) = (t₂ : ℝ) := by
    have : ((t₂ : ℝ) - (t₁ : ℝ)) * (b₂.im - a.im) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact (hab (by linarith)).elim
  have ht1_pos : 0 < (t₁ : ℝ) := ht₁.1
  have : (t₁ : ℝ) * (b₂.re - b₁.re) = 0 := by rw [← ht_eq] at hre; linarith
  rcases mul_eq_zero.mp this with h1 | h2
  · linarith
  · exact hne (by linarith)

/-- Explicit integer coordinates for the 6 vertices of `signCrossingGadget` centered at `(x₀, y₀)`:
ports `0, 1, 2, 3` sit at the four compass points `(0, 2), (2, 0), (0, -2), (-2, 0)` on the
boundary of the radius-2 L¹-diamond, and internal vertices `4, 5` sit at `(1, 1)` and `(-1, -1)`. -/
@[expose]
def signCrossingPos (x₀ y₀ : ℝ) : Fin 6 → ℂ
  | 0 => ⟨x₀, y₀ + 2⟩
  | 1 => ⟨x₀ + 2, y₀⟩
  | 2 => ⟨x₀, y₀ - 2⟩
  | 3 => ⟨x₀ - 2, y₀⟩
  | 4 => ⟨x₀ + 1, y₀ + 1⟩
  | 5 => ⟨x₀ - 1, y₀ - 1⟩

theorem signCrossingPos_0 (x₀ y₀ : ℝ) : signCrossingPos x₀ y₀ 0 = ⟨x₀, y₀ + 2⟩ := rfl
theorem signCrossingPos_1 (x₀ y₀ : ℝ) : signCrossingPos x₀ y₀ 1 = ⟨x₀ + 2, y₀⟩ := rfl
theorem signCrossingPos_2 (x₀ y₀ : ℝ) : signCrossingPos x₀ y₀ 2 = ⟨x₀, y₀ - 2⟩ := rfl
theorem signCrossingPos_3 (x₀ y₀ : ℝ) : signCrossingPos x₀ y₀ 3 = ⟨x₀ - 2, y₀⟩ := rfl
theorem signCrossingPos_4 (x₀ y₀ : ℝ) : signCrossingPos x₀ y₀ 4 = ⟨x₀ + 1, y₀ + 1⟩ := rfl
theorem signCrossingPos_5 (x₀ y₀ : ℝ) : signCrossingPos x₀ y₀ 5 = ⟨x₀ - 1, y₀ - 1⟩ := rfl

theorem signCrossingPos_eq (x₀ y₀ : ℝ) (p : Fin 6) :
    signCrossingPos x₀ y₀ p = match p with
      | 0 => ⟨x₀, y₀ + 2⟩
      | 1 => ⟨x₀ + 2, y₀⟩
      | 2 => ⟨x₀, y₀ - 2⟩
      | 3 => ⟨x₀ - 2, y₀⟩
      | 4 => ⟨x₀ + 1, y₀ + 1⟩
      | 5 => ⟨x₀ - 1, y₀ - 1⟩ := by
  fin_cases p <;> rfl

theorem signCrossingPos_inj (x₀ y₀ : ℝ) : Function.Injective (signCrossingPos x₀ y₀) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp only [signCrossingPos, Complex.mk.injEq] at h ⊢
  all_goals linarith

/-- Every open interior point of every edge of `signCrossingGadget` placed by `signCrossingPos`
lies strictly inside the open square `(x₀ - 2, x₀ + 2) × (y₀ - 2, y₀ + 2)`. -/
theorem signCrossingPos_mem_openBox (x₀ y₀ : ℝ) {p q : Fin 6} (h : signCrossingGadget.Adj p q)
    {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    x₀ - 2 < (_root_.Path.segment (signCrossingPos x₀ y₀ p) (signCrossingPos x₀ y₀ q) t).re ∧
    (_root_.Path.segment (signCrossingPos x₀ y₀ p) (signCrossingPos x₀ y₀ q) t).re < x₀ + 2 ∧
    y₀ - 2 < (_root_.Path.segment (signCrossingPos x₀ y₀ p) (signCrossingPos x₀ y₀ q) t).im ∧
    (_root_.Path.segment (signCrossingPos x₀ y₀ p) (signCrossingPos x₀ y₀ q) t).im < y₀ + 2 := by
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [segment_re, segment_im]
  fin_cases p <;> fin_cases q
  all_goals first
    | (exfalso; revert h; decide)
    | (dsimp only [signCrossingPos]; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith)

private def signCrossingEdgeId (a b : Fin 6) : Fin 7 :=
  if (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) then 0
  else if (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 4) then 1
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 2
  else if (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) then 3
  else if (a = 5 ∧ b = 3) ∨ (a = 3 ∧ b = 5) then 4
  else if (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) then 5
  else 6

/-- All 7 open edges of `signCrossingGadget` placed by `signCrossingPos` are pairwise disjoint. -/
theorem signCrossingPos_disjoint (x₀ y₀ : ℝ) {p q p' q' : Fin 6}
    (h1 : signCrossingGadget.Adj p q) (h2 : signCrossingGadget.Adj p' q')
    (hne : s(p, q) ≠ s(p', q')) :
    Disjoint
      ((_root_.Path.segment (signCrossingPos x₀ y₀ p) (signCrossingPos x₀ y₀ q)) '' Ioo 0 1)
      ((_root_.Path.segment (signCrossingPos x₀ y₀ p') (signCrossingPos x₀ y₀ q')) '' Ioo 0 1) := by
  let region (k : Fin 7) (dx dy : ℝ) : Prop :=
    match k with
    | 0 => 0 < dx ∧ 0 < dy ∧ dx < dy
    | 1 => 0 < dx ∧ 0 < dy ∧ dy < dx
    | 2 => 0 < dx ∧ dy < 0
    | 3 => dx < 0 ∧ dy < 0 ∧ dy < dx
    | 4 => dx < 0 ∧ dy < 0 ∧ dx < dy
    | 5 => dx < 0 ∧ 0 < dy
    | 6 => dx = dy
  have hmem : ∀ a b : Fin 6, signCrossingGadget.Adj a b →
      ∀ t ∈ Ioo (0 : unitInterval) 1,
        region (signCrossingEdgeId a b)
          ((_root_.Path.segment (signCrossingPos x₀ y₀ a) (signCrossingPos x₀ y₀ b) t).re - x₀)
          ((_root_.Path.segment (signCrossingPos x₀ y₀ a)
            (signCrossingPos x₀ y₀ b) t).im - y₀) := by
    intro a b hab t ht
    have ht0 : 0 < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    rw [segment_re, segment_im]
    fin_cases a <;> fin_cases b
    all_goals first
      | (exfalso; revert hab; decide)
      | (dsimp only [signCrossingEdgeId, region, signCrossingPos]
         simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
           and_false, or_false, and_true, or_true, ↓reduceIte]
         first
           | (refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
           | (refine ⟨?_, ?_⟩ <;> nlinarith)
           | linarith)
  have hid_ne : signCrossingEdgeId p q ≠ signCrossingEdgeId p' q' := by
    have hall : ∀ a b c d : Fin 6, signCrossingGadget.Adj a b → signCrossingGadget.Adj c d →
        s(a, b) ≠ s(c, d) → signCrossingEdgeId a b ≠ signCrossingEdgeId c d := by decide
    exact hall p q p' q' h1 h2 hne
  rw [Set.disjoint_left]
  rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
  have hr1 := hmem p q h1 t₁ ht₁
  have hr2 := hmem p' q' h2 t₂ ht₂
  rw [heq] at hr2
  generalize signCrossingEdgeId p q = k₁ at hr1 hid_ne
  generalize signCrossingEdgeId p' q' = k₂ at hr2 hid_ne
  fin_cases k₁ <;> fin_cases k₂
  all_goals first
    | (exfalso; exact hid_ne rfl)
    | (dsimp only [region] at hr1 hr2; linarith)

end SegmentGeometry

end Papers.arxiv_2108_12879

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

public import CslibFrontier.Computability.Complexity.Problems.Permanent.Matching
public import Papers.arxiv_2108_12879.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-!
# Caterpillar Vertex Splitting for Bipartite Perfect Matchings

Replaces each vertex of `bipartiteGraph A` (`n = A.length ≥ 1`) by a `(2n - 1)`-vertex path,
preserving `#PerfMatch` exactly while bounding all vertex degrees by `3`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Cslib.Complexity


/-! ### 1. Caterpillar Vertex Splitting (Exact Bijection, Max Degree ≤ 3) -/

section Caterpillar

/-- Vertex type of the caterpillar graph associated with an `n × n` Boolean table (`n ≥ 1`):
side `s : Bool` (`false` = left, `true` = right), vertex index `i : Fin n`, and path position
`p : Fin (2 * n - 1)`. -/
abbrev CatVert (n : ℕ) : Type := Bool × Fin n × Fin (2 * n - 1)

/-- Adjacency predicate of `caterpillarGraph A`. -/
@[expose]
def caterpillarAdj (A : List (List Bool)) (u v : CatVert A.length) : Prop :=
  (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2.1 + 1 = v.2.2.1 ∨ v.2.2.1 + 1 = u.2.2.1)) ∨
  (u.1 = false ∧ v.1 = true ∧ u.2.2.1 = 2 * v.2.1.1 ∧ v.2.2.1 = 2 * u.2.1.1 ∧
    A[u.2.1].getD v.2.1 false = true) ∨
  (v.1 = false ∧ u.1 = true ∧ v.2.2.1 = 2 * u.2.1.1 ∧ u.2.2.1 = 2 * v.2.1.1 ∧
    A[v.2.1].getD u.2.1 false = true)

/-- The caterpillar simple graph obtained by replacing each vertex of `bipartiteGraph A` by a
`(2n - 1)`-vertex path. -/
@[expose]
def caterpillarGraph (A : List (List Bool)) : SimpleGraph (CatVert A.length) where
  Adj := caterpillarAdj A
  symm := ⟨by
    rintro ⟨su, iu, pu⟩ ⟨sv, iv, pv⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩)⟩
  loopless := ⟨by
    rintro ⟨s, i, p⟩ (⟨_, _, h3⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · omega
    · simp_all
    · simp_all⟩

theorem caterpillarGraph_adj (A : List (List Bool)) (u v : CatVert A.length) :
    (caterpillarGraph A).Adj u v ↔ caterpillarAdj A u v := Iff.rfl

theorem caterpillarAdj_eq (A : List (List Bool)) (u v : CatVert A.length) :
    caterpillarAdj A u v ↔
      (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2.1 + 1 = v.2.2.1 ∨ v.2.2.1 + 1 = u.2.2.1)) ∨
      (u.1 = false ∧ v.1 = true ∧ u.2.2.1 = 2 * v.2.1.1 ∧ v.2.2.1 = 2 * u.2.1.1 ∧
        A[u.2.1].getD v.2.1 false = true) ∨
      (v.1 = false ∧ u.1 = true ∧ v.2.2.1 = 2 * u.2.1.1 ∧ u.2.2.1 = 2 * v.2.1.1 ∧
        A[v.2.1].getD u.2.1 false = true) := Iff.rfl

theorem caterpillarGraph_degree_le_three (A : List (List Bool)) (u : CatVert A.length)
    [DecidableRel (caterpillarGraph A).Adj] :
    (caterpillarGraph A).degree u ≤ 3 := by
  rcases u with ⟨s, i, p⟩
  let S : Finset (CatVert A.length) :=
    (Finset.univ.filter fun v : CatVert A.length ↦
      v.1 = s ∧ v.2.1 = i ∧ (v.2.2.1 + 1 = p.1 ∨ p.1 + 1 = v.2.2.1)) ∪
    (Finset.univ.filter fun v : CatVert A.length ↦
      v.1 = !s ∧ 2 * v.2.1.1 = p.1 ∧ v.2.2.1 = 2 * i.1)
  have hsub : (caterpillarGraph A).neighborFinset (s, i, p) ⊆ S := by
    intro v hv
    rw [mem_neighborFinset] at hv
    dsimp only [caterpillarGraph, caterpillarAdj] at hv
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
    · exact Or.inr ⟨by simp [h1, h2], h3.symm, h4⟩
    · exact Or.inr ⟨by simp [h1, h2], h4.symm, h3⟩
  have hcard1 : (Finset.univ.filter fun v : CatVert A.length ↦
      v.1 = s ∧ v.2.1 = i ∧ (v.2.2.1 + 1 = p.1 ∨ p.1 + 1 = v.2.2.1)).card ≤ 2 := by
    have hsub1 : (Finset.univ.filter fun v : CatVert A.length ↦
        v.1 = s ∧ v.2.1 = i ∧ (v.2.2.1 + 1 = p.1 ∨ p.1 + 1 = v.2.2.1)) ⊆
        (Finset.univ.filter fun v : CatVert A.length ↦
          v.1 = s ∧ v.2.1 = i ∧ v.2.2.1 + 1 = p.1) ∪
        (Finset.univ.filter fun v : CatVert A.length ↦
          v.1 = s ∧ v.2.1 = i ∧ p.1 + 1 = v.2.2.1) := by
      intro v hv
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv.2.2 with h | h
      · exact Or.inl ⟨hv.1, hv.2.1, h⟩
      · exact Or.inr ⟨hv.1, hv.2.1, h⟩
    have hcA : (Finset.univ.filter fun v : CatVert A.length ↦
        v.1 = s ∧ v.2.1 = i ∧ v.2.2.1 + 1 = p.1).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rcases a with ⟨sa, ia, pa⟩; rcases b with ⟨sb, ib, pb⟩
        dsimp only at ha hb
        simp only [Prod.mk.injEq]
        refine ⟨ha.1.trans hb.1.symm, ha.2.1.trans hb.2.1.symm, Fin.ext (by omega)⟩
    have hcB : (Finset.univ.filter fun v : CatVert A.length ↦
        v.1 = s ∧ v.2.1 = i ∧ p.1 + 1 = v.2.2.1).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rcases a with ⟨sa, ia, pa⟩; rcases b with ⟨sb, ib, pb⟩
        dsimp only at ha hb
        simp only [Prod.mk.injEq]
        refine ⟨ha.1.trans hb.1.symm, ha.2.1.trans hb.2.1.symm, Fin.ext (by omega)⟩
    exact (Finset.card_le_card hsub1).trans ((Finset.card_union_le _ _).trans (by omega))
  have hcard2 : (Finset.univ.filter fun v : CatVert A.length ↦
      v.1 = !s ∧ 2 * v.2.1.1 = p.1 ∧ v.2.2.1 = 2 * i.1).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases a with ⟨sa, ia, pa⟩; rcases b with ⟨sb, ib, pb⟩
      dsimp only at ha hb
      simp only [Prod.mk.injEq]
      refine ⟨ha.1.trans hb.1.symm, Fin.ext (by omega), Fin.ext (by omega)⟩
  calc (caterpillarGraph A).degree (s, i, p)
      = ((caterpillarGraph A).neighborFinset (s, i, p)).card := rfl
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ 3 := by omega

/-- Matching adjacency on `caterpillarGraph A` induced by a permutation `σ` of `Fin n`:
each left caterpillar `(false, i)` uses external edge at `2 * σ i`, each right caterpillar
`(true, j)` uses external edge at `2 * σ⁻¹ j`, and the remaining even-length subpaths match
uniquely. -/
private def catPermAdj {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : CatVert n) : Prop :=
  (u.1 = false ∧ v.1 = true ∧ u.2.2.1 = 2 * (σ u.2.1).1 ∧ v.2.1 = σ u.2.1 ∧
    v.2.2.1 = 2 * u.2.1.1) ∨
  (v.1 = false ∧ u.1 = true ∧ v.2.2.1 = 2 * (σ v.2.1).1 ∧ u.2.1 = σ v.2.1 ∧
    u.2.2.1 = 2 * v.2.1.1) ∨
  (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧
    let k := if u.1 = false then (σ u.2.1).1 else (σ.symm u.2.1).1
    ((u.2.2.1 < 2 * k ∧ Even u.2.2.1 ∧ v.2.2.1 = u.2.2.1 + 1) ∨
     (v.2.2.1 < 2 * k ∧ Even v.2.2.1 ∧ u.2.2.1 = v.2.2.1 + 1) ∨
     (2 * k < u.2.2.1 ∧ Odd u.2.2.1 ∧ v.2.2.1 = u.2.2.1 + 1) ∨
     (2 * k < v.2.2.1 ∧ Odd v.2.2.1 ∧ u.2.2.1 = v.2.2.1 + 1)))

private def catPermSubgraph (A : List (List Bool)) (σ : Equiv.Perm (Fin A.length))
    (hσ : ∀ i : Fin A.length, A[i].getD (σ i) false = true) :
    (caterpillarGraph A).Subgraph where
  verts := Set.univ
  Adj := catPermAdj σ
  adj_sub := by
    rintro ⟨su, iu, pu⟩ ⟨sv, iv, pv⟩ (h | h | h)
    · rcases h with ⟨h1, h2, h3, h4, h5⟩
      subst h4
      exact Or.inr (Or.inl ⟨h1, h2, h3, h5, hσ iu⟩)
    · rcases h with ⟨h1, h2, h3, h4, h5⟩
      subst h4
      exact Or.inr (Or.inr ⟨h1, h2, h3, h5, hσ iv⟩)
    · rcases h with ⟨h1, h2, h3 | h3 | h3 | h3⟩
      · exact Or.inl ⟨h1, h2, Or.inl h3.2.2.symm⟩
      · exact Or.inl ⟨h1, h2, Or.inr h3.2.2.symm⟩
      · exact Or.inl ⟨h1, h2, Or.inl h3.2.2.symm⟩
      · exact Or.inl ⟨h1, h2, Or.inr h3.2.2.symm⟩
  edge_vert _ := Set.mem_univ _
  symm := ⟨by
    rintro ⟨su, iu, pu⟩ ⟨sv, iv, pv⟩ (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · rcases h with ⟨rfl, rfl, h3 | h3 | h3 | h3⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inl h3)⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl h3⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr (Or.inr h3))⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr (Or.inl h3))⟩)⟩

private lemma catPermSubgraph_isPerfectMatching (A : List (List Bool))
    (σ : Equiv.Perm (Fin A.length))
    (hσ : ∀ i : Fin A.length, A[i].getD (σ i) false = true) :
    (catPermSubgraph A σ hσ).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  rintro ⟨s, i, p⟩
  let k : ℕ := if s = false then (σ i).1 else (σ.symm i).1
  have hk_lt : k < A.length := by
    dsimp only [k]
    split_ifs <;> exact Fin.isLt _
  rcases lt_trichotomy p.1 (2 * k) with hlt | heq | hgt
  · rcases Nat.even_or_odd p.1 with hev | hodd
    · have hp1 : p.1 + 1 < 2 * A.length - 1 := by omega
      refine ⟨(s, i, ⟨p.1 + 1, hp1⟩), ?_, ?_⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨hlt, hev, rfl⟩⟩)
      · rintro ⟨sv, iv, pv⟩ h
        dsimp only [catPermSubgraph, catPermAdj] at h
        rcases h with h | h | h
        · exfalso; rcases h with ⟨hs, -, hp, -, -⟩
          simp only [k, hs, ↓reduceIte] at hlt; omega
        · exfalso; rcases h with ⟨-, hs, -, hiv, hp⟩
          simp only [k, hs, Bool.true_eq_false, ↓reduceIte] at hlt
          rw [hiv, Equiv.symm_apply_apply] at hlt; omega
        · rcases h with ⟨rfl, rfl, h1 | h1 | h1 | h1⟩
          · exact Prod.ext rfl (Prod.ext rfl (Fin.ext h1.2.2))
          · exfalso
            obtain ⟨t, ht⟩ := h1.2.1
            obtain ⟨r, hr⟩ := hev
            omega
          · exfalso; omega
          · exfalso; omega
    · have hp1 : p.1 - 1 < 2 * A.length - 1 := by omega
      have hpos : 0 < p.1 := by obtain ⟨r, hr⟩ := hodd; omega
      have hev1 : Even (p.1 - 1) := by obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
      refine ⟨(s, i, ⟨p.1 - 1, hp1⟩), ?_, ?_⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨by dsimp only; omega, hev1,
          by dsimp only; omega⟩)⟩)
      · rintro ⟨sv, iv, pv⟩ h
        dsimp only [catPermSubgraph, catPermAdj] at h
        rcases h with h | h | h
        · exfalso; rcases h with ⟨hs, -, hp, -, -⟩
          simp only [k, hs, ↓reduceIte] at hlt; omega
        · exfalso; rcases h with ⟨-, hs, -, hiv, hp⟩
          simp only [k, hs, Bool.true_eq_false, ↓reduceIte] at hlt
          rw [hiv, Equiv.symm_apply_apply] at hlt; omega
        · rcases h with ⟨rfl, rfl, h1 | h1 | h1 | h1⟩
          · exfalso; obtain ⟨r, hr⟩ := hodd; obtain ⟨t, ht⟩ := h1.2.1; omega
          · exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
          · exfalso; omega
          · exfalso; omega
  · cases s
    · simp only [k, ↓reduceIte] at heq
      have hp2 : 2 * i.1 < 2 * A.length - 1 := by omega
      refine ⟨(true, σ i, ⟨2 * i.1, hp2⟩), Or.inl ⟨rfl, rfl, heq, rfl, rfl⟩, ?_⟩
      rintro ⟨sv, iv, pv⟩ h
      dsimp only [catPermSubgraph, catPermAdj] at h
      rcases h with h | h | h
      · rcases h with ⟨-, hsv, -, rfl, hpv⟩
        exact Prod.ext hsv (Prod.ext rfl (Fin.ext hpv))
      · exfalso; exact Bool.false_ne_true h.2.1
      · exfalso
        rcases h with ⟨rfl, rfl, h1 | h1 | h1 | h1⟩ <;> simp only [↓reduceIte] at h1
        · omega
        · obtain ⟨t, ht⟩ := h1.2.1; omega
        · omega
        · obtain ⟨t, ht⟩ := h1.2.1; omega
    · simp only [k, Bool.true_eq_false, ↓reduceIte] at heq
      have hp2 : 2 * i.1 < 2 * A.length - 1 := by omega
      refine ⟨(false, σ.symm i, ⟨2 * i.1, hp2⟩),
        Or.inr (Or.inl ⟨rfl, rfl, by simp, (σ.apply_symm_apply i).symm, heq⟩), ?_⟩
      rintro ⟨sv, iv, pv⟩ h
      dsimp only [catPermSubgraph, catPermAdj] at h
      rcases h with h | h | h
      · exfalso; exact Bool.false_ne_true h.1.symm
      · rcases h with ⟨hsv, -, hpv, hiv, -⟩
        have hiv' : iv = σ.symm i := by rw [hiv, Equiv.symm_apply_apply]
        subst hiv'
        exact Prod.ext hsv (Prod.ext rfl (Fin.ext (by simpa using hpv)))
      · exfalso
        rcases h with ⟨rfl, rfl, h1 | h1 | h1 | h1⟩ <;> simp only [Bool.true_eq_false,
          ↓reduceIte] at h1
        · omega
        · obtain ⟨t, ht⟩ := h1.2.1; omega
        · omega
        · obtain ⟨t, ht⟩ := h1.2.1; omega
  · rcases Nat.even_or_odd p.1 with hev | hodd
    · have hp1 : p.1 - 1 < 2 * A.length - 1 := by omega
      obtain ⟨r, hr⟩ := hev
      have hodd1 : Odd (p.1 - 1) := ⟨r - 1, by omega⟩
      refine ⟨(s, i, ⟨p.1 - 1, hp1⟩), ?_, ?_⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, hodd1,
          by dsimp only; omega⟩))⟩)
      · rintro ⟨sv, iv, pv⟩ h
        dsimp only [catPermSubgraph, catPermAdj] at h
        rcases h with h | h | h
        · exfalso; rcases h with ⟨hs, -, hp, -, -⟩
          simp only [k, hs, ↓reduceIte] at hgt; omega
        · exfalso; rcases h with ⟨-, hs, -, hiv, hp⟩
          simp only [k, hs, Bool.true_eq_false, ↓reduceIte] at hgt
          rw [hiv, Equiv.symm_apply_apply] at hgt; omega
        · rcases h with ⟨rfl, rfl, h1 | h1 | h1 | h1⟩
          · exfalso; omega
          · exfalso; omega
          · exfalso; obtain ⟨t, ht⟩ := h1.2.1; omega
          · exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
    · have hp1 : p.1 + 1 < 2 * A.length - 1 := by
        obtain ⟨r, hr⟩ := hodd
        have := p.2
        omega
      refine ⟨(s, i, ⟨p.1 + 1, hp1⟩), ?_, ?_⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨hgt, hodd, rfl⟩))⟩)
      · rintro ⟨sv, iv, pv⟩ h
        dsimp only [catPermSubgraph, catPermAdj] at h
        rcases h with h | h | h
        · exfalso; rcases h with ⟨hs, -, hp, -, -⟩
          simp only [k, hs, ↓reduceIte] at hgt; omega
        · exfalso; rcases h with ⟨-, hs, -, hiv, hp⟩
          simp only [k, hs, Bool.true_eq_false, ↓reduceIte] at hgt
          rw [hiv, Equiv.symm_apply_apply] at hgt; omega
        · rcases h with ⟨rfl, rfl, h1 | h1 | h1 | h1⟩
          · exfalso; omega
          · exfalso; omega
          · exact Prod.ext rfl (Prod.ext rfl (Fin.ext h1.2.2))
          · exfalso; obtain ⟨r, hr⟩ := hodd; obtain ⟨t, ht⟩ := h1.2.1; omega

/-- Helper: in any perfect matching `M` of `caterpillarGraph A`, within each caterpillar `(s, i)`,
there is a unique `k : Fin A.length` whose even port `2 * k` is matched to an external edge, and
all internal edges are uniquely determined by `k`. -/
private lemma caterpillar_matching_structure {A : List (List Bool)}
    {M : (caterpillarGraph A).Subgraph} (hM : M.IsPerfectMatching) (s : Bool) (i : Fin A.length) :
    ∃! k : Fin A.length,
      (∃ v : CatVert A.length, M.Adj (s, i, ⟨2 * k.1, by omega⟩) v ∧ v.1 ≠ s) := by
  classical
  have hpm := Subgraph.isPerfectMatching_iff.mp hM
  -- Partner function inside `M`
  let partner : CatVert A.length → CatVert A.length := fun u ↦ Classical.choose (hpm u)
  have hpadj : ∀ u, M.Adj u (partner u) := fun u ↦ (Classical.choose_spec (hpm u)).1
  have hpuniq : ∀ u v, M.Adj u v → v = partner u := fun u v h ↦
    (Classical.choose_spec (hpm u)).2 v h
  have hpinv : ∀ u, partner (partner u) = u := fun u ↦
    (hpuniq (partner u) u (hpadj u).symm).symm
  -- Every odd position in caterpillar `(s, i)` must match an even position in caterpillar `(s, i)`.
  have hodd_internal : ∀ (t : Fin (A.length - 1)),
      let u : CatVert A.length := (s, i, ⟨2 * t.1 + 1, by omega⟩)
      (partner u).1 = s ∧ (partner u).2.1 = i ∧ Even (partner u).2.2.1 := by
    intro t
    set u : CatVert A.length := (s, i, ⟨2 * t.1 + 1, by omega⟩)
    have hadj := M.adj_sub (hpadj u)
    dsimp only [caterpillarGraph, caterpillarAdj, u] at hadj
    rcases hadj with ⟨h1, h2, h3⟩ | ⟨_, _, h3, _, _⟩ | ⟨_, _, _, h4, _⟩
    · refine ⟨h1.symm, h2.symm, ?_⟩
      dsimp only [u] at h3 ⊢
      rcases h3 with h3 | h3
      · exact ⟨t.1 + 1, by omega⟩
      · exact ⟨t.1, by omega⟩
    · exfalso; omega
    · exfalso; omega
  -- Define injective map from odd indices `Fin (n - 1)` into even indices `Fin n`.
  let f : Fin (A.length - 1) → Fin A.length := fun t ↦
    ⟨(partner (s, i, ⟨2 * t.1 + 1, by omega⟩)).2.2.1 / 2, by
      have := (partner (s, i, ⟨2 * t.1 + 1, by omega⟩)).2.2.2; omega⟩
  have hf_eq : ∀ t : Fin (A.length - 1),
      partner (s, i, ⟨2 * t.1 + 1, by omega⟩) = (s, i, ⟨2 * (f t).1, by omega⟩) := by
    intro t
    obtain ⟨h1, h2, ⟨r, hr⟩⟩ := hodd_internal t
    apply Prod.ext h1 (Prod.ext h2 (Fin.ext _))
    dsimp only [f]
    omega
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have heq : partner (s, i, ⟨2 * t₁.1 + 1, by omega⟩) =
        partner (s, i, ⟨2 * t₂.1 + 1, by omega⟩) := by
      rw [hf_eq t₁, hf_eq t₂]
      exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by simp only [h])))
    have hpre := congrArg partner heq
    rw [hpinv, hpinv] at hpre
    have hval := congrArg (fun x : CatVert A.length ↦ x.2.2.1) hpre
    exact Fin.ext (by dsimp at hval; omega)
  -- The image of `f` has size `n - 1` inside `Fin n`, so its complement has size `1`.
  have hpos : 0 < A.length := Fin.pos i
  let img : Finset (Fin A.length) := Finset.univ.image f
  have himg_card : img.card = A.length - 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : (Finset.univ \ img).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      himg_card]
    omega
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hmem_iff : ∀ j : Fin A.length,
      (∃ v : CatVert A.length, M.Adj (s, i, ⟨2 * j.1, by omega⟩) v ∧ v.1 ≠ s) ↔ j ∉ img := by
    intro j
    constructor
    · rintro ⟨v, hv, hvs⟩ hj
      rw [Finset.mem_image] at hj
      obtain ⟨t, -, rfl⟩ := hj
      have h1 : partner (s, i, ⟨2 * (f t).1, by omega⟩) = (s, i, ⟨2 * t.1 + 1, by omega⟩) := by
        rw [← hf_eq t, hpinv]
      have h2 : v = partner (s, i, ⟨2 * (f t).1, by omega⟩) := hpuniq _ _ hv
      rw [h2, h1] at hvs
      exact hvs rfl
    · intro hj
      refine ⟨partner (s, i, ⟨2 * j.1, by omega⟩), hpadj _, ?_⟩
      intro hs
      have hadj := M.adj_sub (hpadj (s, i, ⟨2 * j.1, by omega⟩))
      rcases hadj with ⟨_, h2, h3⟩ | ⟨h1, h2, _, _, _⟩ | ⟨h1, h2, _, _, _⟩
      · dsimp only at h3
        have hodd_p : Odd (partner (s, i, ⟨2 * j.1, by omega⟩)).2.2.1 := by
          rcases h3 with h3 | h3
          · exact ⟨j.1, by omega⟩
          · exact ⟨j.1 - 1, by omega⟩
        obtain ⟨t, ht⟩ := hodd_p
        have ht_lt : t < A.length - 1 := by
          have := (partner (s, i, ⟨2 * j.1, by omega⟩)).2.2.2; omega
        have hp_eq : partner (s, i, ⟨2 * j.1, by omega⟩) = (s, i, ⟨2 * t + 1, by omega⟩) :=
          Prod.ext hs (Prod.ext h2.symm (Fin.ext ht))
        have hback : partner (s, i, ⟨2 * t + 1, by omega⟩) = (s, i, ⟨2 * j.1, by omega⟩) := by
          rw [← hp_eq, hpinv]
        apply hj
        rw [Finset.mem_image]
        refine ⟨⟨t, ht_lt⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        have := congrArg (fun x : CatVert A.length ↦ x.2.2.1) (hf_eq ⟨t, ht_lt⟩)
        rw [hback] at this
        dsimp at this
        omega
      · simp_all
      · simp_all
  refine ⟨k, ?_, ?_⟩
  · dsimp only
    rw [hmem_iff]
    have : k ∈ Finset.univ \ img := by rw [hk_eq]; exact Finset.mem_singleton_self k
    exact (Finset.mem_sdiff.mp this).2
  · intro j hj
    rw [hmem_iff] at hj
    have : j ∈ Finset.univ \ img := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hk_eq, Finset.mem_singleton] at this
    exact this

/-- Exact count preservation for caterpillar vertex splitting (`n = A.length ≥ 1`). -/
theorem perfMatchCount_caterpillarGraph (A : List (List Bool)) (hn : 0 < A.length) :
    perfMatchCount (caterpillarGraph A) = BipartitePerfectMatchingCount A := by
  classical
  rw [bipartitePerfectMatchingCount_eq_zeroOnePermanent, zeroOnePermanent_eq_card,
    perfMatchCount_eq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  let F : {σ : Equiv.Perm (Fin A.length) // ∀ i : Fin A.length, A[i].getD (σ i) false = true} →
      {M : (caterpillarGraph A).Subgraph // M.IsPerfectMatching} :=
    fun σ ↦ ⟨catPermSubgraph A σ.1 σ.2, catPermSubgraph_isPerfectMatching A σ.1 σ.2⟩
  refine Nat.card_eq_of_bijective F ⟨?_, ?_⟩
  · -- Injectivity of `F`
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ h
    apply Subtype.ext
    ext i
    have hadj : (catPermSubgraph A σ hσ).Adj
        (false, i, ⟨2 * (σ i).1, by omega⟩) (true, σ i, ⟨2 * i.1, by omega⟩) :=
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hsub : (catPermSubgraph A σ hσ) = (catPermSubgraph A τ hτ) := congrArg Subtype.val h
    rw [hsub] at hadj
    dsimp only [catPermSubgraph, catPermAdj] at hadj
    rcases hadj with ⟨-, -, -, h4, -⟩ | ⟨h1, -, -, -, -⟩ | ⟨h1, -, -⟩
    · exact congrArg Fin.val h4
    · exact (Bool.false_ne_true h1.symm).elim
    · exact (Bool.false_ne_true h1).elim
  · -- Surjectivity of `F`
    rintro ⟨M, hM⟩
    have hpm := Subgraph.isPerfectMatching_iff.mp hM
    let partner : CatVert A.length → CatVert A.length := fun u ↦ Classical.choose (hpm u)
    have hpadj : ∀ u, M.Adj u (partner u) := fun u ↦ (Classical.choose_spec (hpm u)).1
    have hpuniq : ∀ u v, M.Adj u v → v = partner u := fun u v h ↦
      (Classical.choose_spec (hpm u)).2 v h
    have hpinv : ∀ u, partner (partner u) = u := fun u ↦
      (hpuniq (partner u) u (hpadj u).symm).symm
    -- Extract the unique external partner `fL i` for each left caterpillar and `fR j` for each
    -- right.
    let fL : Fin A.length → Fin A.length := fun i ↦
      Classical.choose (caterpillar_matching_structure hM false i)
    let fR : Fin A.length → Fin A.length := fun j ↦
      Classical.choose (caterpillar_matching_structure hM true j)
    have hfL_spec : ∀ i, ∃ v, M.Adj (false, i, ⟨2 * (fL i).1, by omega⟩) v ∧ v.1 ≠ false :=
      fun i ↦ (Classical.choose_spec (caterpillar_matching_structure hM false i)).1
    have hfL_uniq : ∀ i k,
        (∃ v, M.Adj (false, i, ⟨2 * k.1, by omega⟩) v ∧ v.1 ≠ false) → k = fL i :=
      fun i k hk ↦ (Classical.choose_spec (caterpillar_matching_structure hM false i)).2 k hk
    have hfR_uniq : ∀ j k,
        (∃ v, M.Adj (true, j, ⟨2 * k.1, by omega⟩) v ∧ v.1 ≠ true) → k = fR j :=
      fun j k hk ↦ (Classical.choose_spec (caterpillar_matching_structure hM true j)).2 k hk
    -- Show `fL` and `fR` are inverses and `A[i].getD (fL i) false = true`.
    have hfL_edge : ∀ i, M.Adj (false, i, ⟨2 * (fL i).1, by omega⟩)
        (true, fL i, ⟨2 * i.1, by omega⟩) ∧ A[i].getD (fL i) false = true := by
      intro i
      obtain ⟨v, hv, hvs⟩ := hfL_spec i
      have hadj := M.adj_sub hv
      dsimp only [caterpillarGraph, caterpillarAdj] at hadj
      rcases hadj with ⟨h1, -, -⟩ | ⟨-, h2, h3, h4, h5⟩ | ⟨-, h2, -, -, -⟩
      · exact (hvs h1.symm).elim
      · have hv_eq : v = (true, fL i, ⟨2 * i.1, by omega⟩) := by
          rcases v with ⟨sv, iv, pv⟩
          dsimp only at h2 h3 h4
          exact Prod.ext h2 (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext h4))
        rw [hv_eq] at hv h5
        exact ⟨hv, h5⟩
      · exact (Bool.false_ne_true h2).elim
    have hRL : ∀ i, fR (fL i) = i := by
      intro i
      exact (hfR_uniq (fL i) i ⟨(false, i, ⟨2 * (fL i).1, by omega⟩),
        (hfL_edge i).1.symm, Bool.false_ne_true⟩).symm
    have hLR : ∀ j, fL (fR j) = j := by
      intro j
      obtain ⟨v, hv, hvs⟩ := (Classical.choose_spec (caterpillar_matching_structure hM true j)).1
      have hadj := M.adj_sub hv
      dsimp only [caterpillarGraph, caterpillarAdj] at hadj
      rcases hadj with ⟨h1, -, -⟩ | ⟨h1, -, -, -, -⟩ | ⟨h1, -, h3, h4, -⟩
      · exact (hvs h1.symm).elim
      · exact (Bool.false_ne_true h1.symm).elim
      · have hv_eq : v = (false, fR j, ⟨2 * j.1, by omega⟩) := by
          rcases v with ⟨sv, iv, pv⟩
          dsimp only at h1 h3 h4
          exact Prod.ext h1 (Prod.ext (Fin.ext (by dsimp only [fR]; omega)) (Fin.ext h3))
        rw [hv_eq] at hv
        exact (hfL_uniq (fR j) j ⟨(true, j, ⟨2 * (fR j).1, by omega⟩), hv.symm,
          fun h ↦ Bool.false_ne_true h.symm⟩).symm
    let σ : Equiv.Perm (Fin A.length) := ⟨fL, fR, hRL, hLR⟩
    have hσ : ∀ i : Fin A.length, A[i].getD (σ i) false = true := fun i ↦ (hfL_edge i).2
    refine ⟨⟨σ, hσ⟩, ?_⟩
    apply Subtype.ext
    -- Helper: for any caterpillar `(s, i)` with external position `2 * k`, the internal edges of
    -- `M` agree with `catPermAdj σ`.
    have hcat_internal : ∀ (s : Bool) (i : Fin A.length) (p : Fin (2 * A.length - 1)),
        let k := if s = false then (σ i).1 else (σ.symm i).1
        ((hlt : p.1 < 2 * k) → Even p.1 →
          M.Adj (s, i, p) (s, i, ⟨p.1 + 1, by
            have : k < A.length := by dsimp only [k]; split_ifs <;> exact Fin.isLt _
            omega⟩)) ∧
        (2 * k < p.1 → (hodd : Odd p.1) →
          M.Adj (s, i, p) (s, i, ⟨p.1 + 1, by
            obtain ⟨r, hr⟩ := hodd; have := p.2; omega⟩)) := by
      intro s i
      let k := if s = false then (σ i).1 else (σ.symm i).1
      have hk_ext : ∀ p : Fin (2 * A.length - 1), p.1 ≠ 2 * k →
          (partner (s, i, p)).1 = s ∧ (partner (s, i, p)).2.1 = i ∧
          ((partner (s, i, p)).2.2.1 + 1 = p.1 ∨ p.1 + 1 = (partner (s, i, p)).2.2.1) := by
        intro p hpne
        have hadj := M.adj_sub (hpadj (s, i, p))
        dsimp only [caterpillarGraph, caterpillarAdj] at hadj
        rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, _, _⟩ | ⟨h1, h2, _, h4, _⟩
        · exact ⟨h1.symm, h2.symm, h3.symm⟩
        · exfalso
          have hj : (partner (s, i, p)).2.1 = fL i := hfL_uniq i _ ⟨partner (s, i, p), by
            have hpeq : p = ⟨2 * (partner (s, i, p)).2.1.1, by omega⟩ := Fin.ext h3
            convert hpadj (s, i, p) using 1
            exact Prod.ext h1.symm (Prod.ext rfl hpeq.symm), by simp [h2]⟩
          simp only [k, h1, ↓reduceIte] at hpne
          exact hpne (h3.trans (by rw [hj]; rfl))
        · exfalso
          have hj : (partner (s, i, p)).2.1 = fR i := hfR_uniq i _ ⟨partner (s, i, p), by
            have hpeq : p = ⟨2 * (partner (s, i, p)).2.1.1, by omega⟩ := Fin.ext h4
            convert hpadj (s, i, p) using 1
            exact Prod.ext h2.symm (Prod.ext rfl hpeq.symm), by simp [h1]⟩
          simp only [k, h2, Bool.true_eq_false, ↓reduceIte] at hpne
          exact hpne (h4.trans (by rw [hj]; rfl))
      -- Forward induction on `t` for `2 * t < 2 * k`
      have hk_lt : k < A.length := by dsimp [k]; split_ifs <;> exact Fin.isLt _
      have hfwd : ∀ t (ht : 2 * t < 2 * k),
          M.Adj (s, i, ⟨2 * t, by omega⟩) (s, i, ⟨2 * t + 1, by omega⟩) := by
        intro t
        induction t with
        | zero =>
          intro ht
          obtain ⟨h1, h2, h3⟩ := hk_ext ⟨0, by omega⟩ (by dsimp only; omega)
          dsimp only at h3
          have hval : (partner (s, i, ⟨0, by omega⟩)).2.2.1 = 1 := by omega
          have heq : partner (s, i, ⟨0, by omega⟩) = (s, i, ⟨1, by omega⟩) :=
            Prod.ext h1 (Prod.ext h2 (Fin.ext hval))
          simpa [heq] using hpadj (s, i, ⟨0, by omega⟩)
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          obtain ⟨h1, h2, h3⟩ := hk_ext ⟨2 * (t + 1), by omega⟩ (by dsimp only; omega)
          dsimp only at h3
          rcases h3 with h3 | h3
          · exfalso
            have heq1 : partner (s, i, ⟨2 * (t + 1), by omega⟩) = (s, i, ⟨2 * t + 1, by omega⟩) :=
              Prod.ext h1 (Prod.ext h2 (Fin.ext (by dsimp only; omega)))
            have hadj1 : M.Adj (s, i, ⟨2 * t + 1, by omega⟩) (s, i, ⟨2 * (t + 1), by omega⟩) := by
              rw [← heq1]; exact (hpadj _).symm
            have hu1 := hpuniq _ _ hprev.symm
            have hu2 := hpuniq _ _ hadj1
            have := congrArg (fun x : CatVert A.length ↦ x.2.2.1) (hu1.trans hu2.symm)
            dsimp at this; omega
          · have heq : partner (s, i, ⟨2 * (t + 1), by omega⟩) =
              (s, i, ⟨2 * (t + 1) + 1, by omega⟩) :=
              Prod.ext h1 (Prod.ext h2 (Fin.ext (by dsimp only; omega)))
            simpa [heq] using hpadj (s, i, ⟨2 * (t + 1), by omega⟩)
      -- Backward induction on `d = (n - 2) - t` for `2 * k < 2 * t + 1`
      have hbwd : ∀ d t (hd : t + d + 2 = A.length) (ht : 2 * k < 2 * t + 1),
          M.Adj (s, i, ⟨2 * t + 1, by omega⟩) (s, i, ⟨2 * t + 2, by omega⟩) := by
        intro d
        induction d with
        | zero =>
          intro t hd ht
          -- Here `2 * t + 2 = 2 * A.length - 2` is the last vertex
          obtain ⟨h1, h2, h3⟩ := hk_ext ⟨2 * t + 2, by omega⟩ (by dsimp only; omega)
          dsimp only at h3
          have hle : (partner (s, i, ⟨2 * t + 2, by omega⟩)).2.2.1 < 2 * A.length - 1 := Fin.isLt _
          have hval : (partner (s, i, ⟨2 * t + 2, by omega⟩)).2.2.1 = 2 * t + 1 := by omega
          have heq : partner (s, i, ⟨2 * t + 2, by omega⟩) = (s, i, ⟨2 * t + 1, by omega⟩) :=
            Prod.ext h1 (Prod.ext h2 (Fin.ext hval))
          exact (by simpa [heq] using hpadj (s, i, ⟨2 * t + 2, by omega⟩) : M.Adj _ _).symm
        | succ d ih =>
          intro t hd ht
          have hnext := ih (t + 1) (by omega) (by omega)
          obtain ⟨h1, h2, h3⟩ := hk_ext ⟨2 * t + 2, by omega⟩ (by dsimp only; omega)
          dsimp only at h3
          rcases h3 with h3 | h3
          · have heq : partner (s, i, ⟨2 * t + 2, by omega⟩) = (s, i, ⟨2 * t + 1, by omega⟩) :=
              Prod.ext h1 (Prod.ext h2 (Fin.ext (by dsimp only; omega)))
            exact (by simpa [heq] using hpadj (s, i, ⟨2 * t + 2, by omega⟩) : M.Adj _ _).symm
          · exfalso
            have heq1 : partner (s, i, ⟨2 * t + 2, by omega⟩) =
                (s, i, ⟨2 * (t + 1) + 1, by omega⟩) :=
              Prod.ext h1 (Prod.ext h2 (Fin.ext (by dsimp only; omega)))
            have hadj1 : M.Adj (s, i, ⟨2 * (t + 1) + 1, by omega⟩)
                (s, i, ⟨2 * t + 2, by omega⟩) := by
              rw [← heq1]; exact (hpadj _).symm
            have hu1 := hpuniq _ _ hnext
            have hu2 := hpuniq _ _ hadj1
            have := congrArg (fun x : CatVert A.length ↦ x.2.2.1) (hu1.trans hu2.symm)
            dsimp at this; omega
      intro p
      constructor
      · intro hlt ⟨t, ht⟩
        have hres := hfwd t (by omega)
        convert hres using 1
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
      · intro hgt ⟨t, ht⟩
        have hres := hbwd (A.length - 2 - t) t (by have := p.2; omega) (by omega)
        convert hres using 1
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
    -- Since both `catPermSubgraph A σ hσ` and `M` are perfect matchings, `≤` implies `=`.
    have hle : ∀ u v, (catPermSubgraph A σ hσ).Adj u v → M.Adj u v := by
      rintro ⟨su, iu, pu⟩ ⟨sv, iv, pv⟩ h
      dsimp only [catPermSubgraph, catPermAdj] at h
      rcases h with h | h | h
      · rcases h with ⟨rfl, rfl, h3, rfl, h5⟩
        convert (hfL_edge iu).1 using 1
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext h3))
        · exact Prod.ext rfl (Prod.ext rfl (Fin.ext h5))
      · rcases h with ⟨rfl, rfl, h3, rfl, h5⟩
        exact (by
          convert (hfL_edge iv).1 using 1
          · exact Prod.ext rfl (Prod.ext rfl (Fin.ext h3))
          · exact Prod.ext rfl (Prod.ext rfl (Fin.ext h5)) : M.Adj _ _).symm
      · rcases h with ⟨rfl, rfl, h1 | h1 | h1 | h1⟩
        · convert (hcat_internal su iu pu).1 h1.1 h1.2.1 using 1
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext h1.2.2))
        · exact (by
            convert (hcat_internal su iu pv).1 h1.1 h1.2.1 using 1
            exact Prod.ext rfl (Prod.ext rfl (Fin.ext h1.2.2)) : M.Adj _ _).symm
        · convert (hcat_internal su iu pu).2 h1.1 h1.2.1 using 1
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext h1.2.2))
        · exact (by
            convert (hcat_internal su iu pv).2 h1.1 h1.2.1 using 1
            exact Prod.ext rfl (Prod.ext rfl (Fin.ext h1.2.2)) : M.Adj _ _).symm
    have hpm1 := Subgraph.isPerfectMatching_iff.mp (catPermSubgraph_isPerfectMatching A σ hσ)
    ext u v
    · simp only [F, catPermSubgraph, Set.mem_univ, hM.2 u]
    · constructor
      · exact hle u v
      · intro huv
        obtain ⟨w, hw, _⟩ := hpm1 u
        have hvw : v = w := (hpuniq u v huv).trans (hpuniq u w (hle u w hw)).symm
        rwa [hvw]

end Caterpillar

end Papers.arxiv_2108_12879

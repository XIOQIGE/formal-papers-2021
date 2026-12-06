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

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# `K_4 - e` Diamond-Chain Padding to 3-Regular Graphs

Attaches `M` chains of `k` vertex-disjoint `K_4 - e` diamonds to degree-deficit pairs of a graph
`H` of maximum degree `≤ 3`, making every vertex `3`-regular while recovering `perfMatchCount H`
by exact integer division by `2^(k * M)`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

/-! ### 2. `K_4 - e` Diamond-Chain Padding to 3-Regular Graphs -/

section DiamondChains

/-- Adjacency of a single `K_4 - e` diamond on `Fin 4`: all pairs except `{0, 3}` are adjacent. -/
@[expose]
def diamondAdj (a b : Fin 4) : Prop :=
  a ≠ b ∧ ¬ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0))

/-- Vertex type of the `3`-regular extension of a graph `H` on `Fin V₁` by attaching `M` chains
of `k` diamonds (`K_4 - e`). -/
abbrev ThreeRegVert (V₁ M k : ℕ) : Type :=
  Fin V₁ ⊕ (Fin M × Fin k × Fin 4)

/-- The simple graph obtained by attaching `M` chains of `k` diamonds (`k ≥ 1`) to pairs of
vertices `(leftEnd r, rightEnd r)` of `H`. -/
@[expose]
def threeRegGraph {V₁ M k : ℕ} (_hk : 0 < k) (H : SimpleGraph (Fin V₁))
    (leftEnd rightEnd : Fin M → Fin V₁) : SimpleGraph (ThreeRegVert V₁ M k) where
  Adj x y := match x, y with
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr (r, t, c) =>
        (u = leftEnd r ∧ t.1 = 0 ∧ c = 0) ∨ (u = rightEnd r ∧ t.1 + 1 = k ∧ c = 3)
    | .inr (r, t, c), .inl u =>
        (u = leftEnd r ∧ t.1 = 0 ∧ c = 0) ∨ (u = rightEnd r ∧ t.1 + 1 = k ∧ c = 3)
    | .inr (r₁, t₁, c₁), .inr (r₂, t₂, c₂) =>
        r₁ = r₂ ∧ (
          (t₁ = t₂ ∧ diamondAdj c₁ c₂) ∨
          (t₁.1 + 1 = t₂.1 ∧ c₁ = 3 ∧ c₂ = 0) ∨
          (t₂.1 + 1 = t₁.1 ∧ c₂ = 3 ∧ c₁ = 0))
  symm := ⟨by
    rintro (u | ⟨r₁, t₁, c₁⟩) (v | ⟨r₂, t₂, c₂⟩) h
    · exact h.symm
    · exact h
    · exact h
    · rcases h with ⟨rfl, ⟨rfl, hne, hnot⟩ | h | h⟩
      · exact ⟨rfl, Or.inl ⟨rfl, hne.symm,
          fun hc ↦ hnot (hc.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
            (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))⟩⟩
      · exact ⟨rfl, Or.inr (Or.inr h)⟩
      · exact ⟨rfl, Or.inr (Or.inl h)⟩⟩
  loopless := ⟨by
    rintro (u | ⟨r, t, c⟩) h
    · exact H.loopless.irrefl u h
    · rcases h with ⟨-, ⟨-, hne, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩⟩
      · exact hne rfl
      · omega
      · omega⟩

theorem diamondAdj_iff (a b : Fin 4) :
    diamondAdj a b ↔ a ≠ b ∧ ¬ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) := Iff.rfl

theorem threeRegGraph_adj_inl_inl {V₁ M k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin V₁))
    (leftEnd rightEnd : Fin M → Fin V₁) (u v : Fin V₁) :
    (threeRegGraph hk H leftEnd rightEnd).Adj (.inl u) (.inl v) ↔ H.Adj u v := Iff.rfl

theorem threeRegGraph_adj_inl_inr {V₁ M k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin V₁))
    (leftEnd rightEnd : Fin M → Fin V₁) (u : Fin V₁) (r : Fin M) (t : Fin k) (c : Fin 4) :
    (threeRegGraph hk H leftEnd rightEnd).Adj (.inl u) (.inr (r, t, c)) ↔
      (u = leftEnd r ∧ t.1 = 0 ∧ c = 0) ∨ (u = rightEnd r ∧ t.1 + 1 = k ∧ c = 3) := Iff.rfl

theorem threeRegGraph_adj_inr_inl {V₁ M k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin V₁))
    (leftEnd rightEnd : Fin M → Fin V₁) (u : Fin V₁) (r : Fin M) (t : Fin k) (c : Fin 4) :
    (threeRegGraph hk H leftEnd rightEnd).Adj (.inr (r, t, c)) (.inl u) ↔
      (u = leftEnd r ∧ t.1 = 0 ∧ c = 0) ∨ (u = rightEnd r ∧ t.1 + 1 = k ∧ c = 3) := Iff.rfl

theorem threeRegGraph_adj_inr_inr {V₁ M k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin V₁))
    (leftEnd rightEnd : Fin M → Fin V₁) (r₁ r₂ : Fin M) (t₁ t₂ : Fin k) (c₁ c₂ : Fin 4) :
    (threeRegGraph hk H leftEnd rightEnd).Adj (.inr (r₁, t₁, c₁)) (.inr (r₂, t₂, c₂)) ↔
      r₁ = r₂ ∧ ((t₁ = t₂ ∧ diamondAdj c₁ c₂) ∨
        (t₁.1 + 1 = t₂.1 ∧ c₁ = 3 ∧ c₂ = 0) ∨
        (t₂.1 + 1 = t₁.1 ∧ c₂ = 3 ∧ c₁ = 0)) := Iff.rfl

/-- Every diamond vertex in `threeRegGraph` has degree exactly `3`. -/
theorem threeRegGraph_degree_inr {V₁ M k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin V₁))
    (leftEnd rightEnd : Fin M → Fin V₁) (r : Fin M) (t : Fin k) (c : Fin 4)
    [DecidableRel (threeRegGraph hk H leftEnd rightEnd).Adj] :
    (threeRegGraph hk H leftEnd rightEnd).degree (.inr (r, t, c)) = 3 := by
  let G := threeRegGraph hk H leftEnd rightEnd
  fin_cases c
  · -- `c = 0`: neighbors are `(r, t, 1)`, `(r, t, 2)`, and `.inl (leftEnd r)` or `(r, t-1, 3)`
    by_cases ht : t.1 = 0
    · have hS : G.neighborFinset (.inr (r, t, 0)) =
          {.inl (leftEnd r), .inr (r, t, 1), .inr (r, t, 2)} := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases x with u | ⟨r', t', c'⟩
        · constructor
          · rintro (⟨rfl, -, -⟩ | ⟨-, -, hc⟩)
            · exact Or.inl rfl
            · exact (by decide : (0 : Fin 4) ≠ 3) hc |>.elim
          · rintro (h | h | h)
            · cases h; exact Or.inl ⟨rfl, ht, rfl⟩
            · cases h
            · cases h
        · constructor
          · rintro ⟨rfl, ⟨rfl, hne, hnot⟩ | ⟨-, h0, -⟩ | ⟨hstep, -, -⟩⟩
            · fin_cases c'
              · exact (hne rfl).elim
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
            · exact (by decide : (0 : Fin 4) ≠ 3) h0 |>.elim
            · omega
          · rintro (h | h | h)
            · cases h
            · cases h; exact ⟨rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩
            · cases h; exact ⟨rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩
      change (G.neighborFinset (.inr (r, t, 0))).card = 3
      rw [hS, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
    · have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht
      let tprev : Fin k := ⟨t.1 - 1, by omega⟩
      have hS : G.neighborFinset (.inr (r, t, 0)) =
          {.inr (r, tprev, 3), .inr (r, t, 1), .inr (r, t, 2)} := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases x with u | ⟨r', t', c'⟩
        · constructor
          · rintro (⟨-, h0, -⟩ | ⟨-, -, hc⟩)
            · exact (ht h0).elim
            · exact (by decide : (0 : Fin 4) ≠ 3) hc |>.elim
          · rintro (h | h | h) <;> cases h
        · constructor
          · rintro ⟨rfl, ⟨rfl, hne, hnot⟩ | ⟨-, h0, -⟩ | ⟨hstep, rfl, -⟩⟩
            · fin_cases c'
              · exact (hne rfl).elim
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
            · exact (by decide : (0 : Fin 4) ≠ 3) h0 |>.elim
            · exact Or.inl (congrArg Sum.inr
                (Prod.ext rfl (Prod.ext (Fin.ext (by dsimp [tprev]; omega)) rfl)))
          · rintro (h | h | h)
            · cases h; exact ⟨rfl, Or.inr (Or.inr ⟨by dsimp [tprev]; omega, rfl, rfl⟩)⟩
            · cases h; exact ⟨rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩
            · cases h; exact ⟨rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩
      change (G.neighborFinset (.inr (r, t, 0))).card = 3
      rw [hS, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
  · -- `c = 1`: neighbors are `(r, t, 0)`, `(r, t, 2)`, `(r, t, 3)`
    have hS : G.neighborFinset (.inr (r, t, 1)) =
        {.inr (r, t, 0), .inr (r, t, 2), .inr (r, t, 3)} := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases x with u | ⟨r', t', c'⟩
      · constructor
        · rintro (⟨-, -, hc⟩ | ⟨-, -, hc⟩) <;> exact (by decide : (1 : Fin 4) ≠ _ ) hc |>.elim
        · rintro (h | h | h) <;> cases h
      · constructor
        · rintro ⟨rfl, ⟨rfl, hne, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1⟩⟩
          · fin_cases c'
            · exact Or.inl rfl
            · exact (hne rfl).elim
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · exact (by decide : (1 : Fin 4) ≠ 3) h1 |>.elim
          · exact (by decide : (1 : Fin 4) ≠ 0) h1 |>.elim
        · rintro (h | h | h) <;> cases h <;> exact ⟨rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩
    change (G.neighborFinset (.inr (r, t, 1))).card = 3
    rw [hS, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  · -- `c = 2`: neighbors are `(r, t, 0)`, `(r, t, 1)`, `(r, t, 3)`
    have hS : G.neighborFinset (.inr (r, t, 2)) =
        {.inr (r, t, 0), .inr (r, t, 1), .inr (r, t, 3)} := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases x with u | ⟨r', t', c'⟩
      · constructor
        · rintro (⟨-, -, hc⟩ | ⟨-, -, hc⟩) <;> exact (by decide : (2 : Fin 4) ≠ _ ) hc |>.elim
        · rintro (h | h | h) <;> cases h
      · constructor
        · rintro ⟨rfl, ⟨rfl, hne, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1⟩⟩
          · fin_cases c'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact (hne rfl).elim
            · exact Or.inr (Or.inr rfl)
          · exact (by decide : (2 : Fin 4) ≠ 3) h1 |>.elim
          · exact (by decide : (2 : Fin 4) ≠ 0) h1 |>.elim
        · rintro (h | h | h) <;> cases h <;> exact ⟨rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩
    change (G.neighborFinset (.inr (r, t, 2))).card = 3
    rw [hS, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  · -- `c = 3`: neighbors are `(r, t, 1)`, `(r, t, 2)`, and `.inl (rightEnd r)` or `(r, t+1, 0)`
    by_cases ht : t.1 + 1 = k
    · have hS : G.neighborFinset (.inr (r, t, 3)) =
          {.inl (rightEnd r), .inr (r, t, 1), .inr (r, t, 2)} := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases x with u | ⟨r', t', c'⟩
        · constructor
          · rintro (⟨-, -, hc⟩ | ⟨rfl, -, -⟩)
            · exact (by decide : (3 : Fin 4) ≠ 0) hc |>.elim
            · exact Or.inl rfl
          · rintro (h | h | h)
            · cases h; exact Or.inr ⟨rfl, ht, rfl⟩
            · cases h
            · cases h
        · constructor
          · rintro ⟨rfl, ⟨rfl, hne, hnot⟩ | ⟨hstep, -, -⟩ | ⟨-, -, h0⟩⟩
            · fin_cases c'
              · exact (hnot (Or.inr ⟨rfl, rfl⟩)).elim
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact (hne rfl).elim
            · have := t'.2; omega
            · exact (by decide : (3 : Fin 4) ≠ 0) h0 |>.elim
          · rintro (h | h | h)
            · cases h
            · cases h; exact ⟨rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩
            · cases h; exact ⟨rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩
      change (G.neighborFinset (.inr (r, t, 3))).card = 3
      rw [hS, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
    · have htlt : t.1 + 1 < k := by have := t.2; omega
      let tnext : Fin k := ⟨t.1 + 1, htlt⟩
      have hS : G.neighborFinset (.inr (r, t, 3)) =
          {.inr (r, tnext, 0), .inr (r, t, 1), .inr (r, t, 2)} := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases x with u | ⟨r', t', c'⟩
        · constructor
          · rintro (⟨-, -, hc⟩ | ⟨-, h1, -⟩)
            · exact (by decide : (3 : Fin 4) ≠ 0) hc |>.elim
            · exact (ht h1).elim
          · rintro (h | h | h) <;> cases h
        · constructor
          · rintro ⟨rfl, ⟨rfl, hne, hnot⟩ | ⟨hstep, -, rfl⟩ | ⟨-, -, h0⟩⟩
            · fin_cases c'
              · exact (hnot (Or.inr ⟨rfl, rfl⟩)).elim
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact (hne rfl).elim
            · exact Or.inl (congrArg Sum.inr
                (Prod.ext rfl (Prod.ext (Fin.ext (by dsimp [tnext]; omega)) rfl)))
            · exact (by decide : (3 : Fin 4) ≠ 0) h0 |>.elim
          · rintro (h | h | h)
            · cases h; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
            · cases h; exact ⟨rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩
            · cases h; exact ⟨rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩
      change (G.neighborFinset (.inr (r, t, 3))).card = 3
      rw [hS, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]

/-- Degree of an original vertex `.inl u` in `threeRegGraph` equals its degree in `H` plus the
number of chain endpoints attached to `u`. -/
theorem threeRegGraph_degree_inl {V₁ M k : ℕ} (hk : 0 < k) (H : SimpleGraph (Fin V₁))
    (leftEnd rightEnd : Fin M → Fin V₁) (u : Fin V₁)
    [DecidableRel (threeRegGraph hk H leftEnd rightEnd).Adj] [DecidableRel H.Adj] :
    (threeRegGraph hk H leftEnd rightEnd).degree (.inl u) =
      H.degree u +
      (Finset.univ.filter fun r : Fin M ↦ leftEnd r = u).card +
      (Finset.univ.filter fun r : Fin M ↦ rightEnd r = u).card := by
  let G := threeRegGraph hk H leftEnd rightEnd
  let S₀ : Finset (ThreeRegVert V₁ M k) := (H.neighborFinset u).image Sum.inl
  let S₁ : Finset (ThreeRegVert V₁ M k) :=
    (Finset.univ.filter fun r : Fin M ↦ leftEnd r = u).image
      fun r ↦ Sum.inr (r, ⟨0, hk⟩, 0)
  let S₂ : Finset (ThreeRegVert V₁ M k) :=
    (Finset.univ.filter fun r : Fin M ↦ rightEnd r = u).image
      fun r ↦ Sum.inr (r, ⟨k - 1, by omega⟩, 3)
  have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun x hx0 hx1 ↦ by
    rcases Finset.mem_image.mp hx0 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨_, _, h⟩
    cases h
  have hdisj02 : Disjoint S₀ S₂ := Finset.disjoint_left.mpr fun x hx0 hx2 ↦ by
    rcases Finset.mem_image.mp hx0 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    cases h
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact (by decide : (3 : Fin 4) ≠ 0) h.2.2
  have heq : G.neighborFinset (.inl u) = S₀ ∪ S₁ ∪ S₂ := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_union, S₀, S₁, S₂, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases x with v | ⟨r, t, c⟩
    · constructor
      · intro h; exact Or.inl (Or.inl ⟨v, h, rfl⟩)
      · rintro ((⟨v', hv', hv''⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)
        · cases hv''; exact hv'
        · cases h
        · cases h
    · constructor
      · rintro (⟨hu, ht, hc⟩ | ⟨hu, ht, hc⟩)
        · exact Or.inl (Or.inr ⟨r, hu.symm, by
            congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext ht.symm) hc.symm)⟩)
        · exact Or.inr ⟨r, hu.symm, by
            congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only; omega)) hc.symm)⟩
      · rintro ((⟨_, _, h⟩ | ⟨r', hr', h⟩) | ⟨r', hr', h⟩)
        · cases h
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact Or.inl ⟨hr'.symm, rfl, rfl⟩
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact Or.inr ⟨hr'.symm, by dsimp only; omega, rfl⟩
  change (G.neighborFinset (.inl u)).card = _
  rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
    Finset.card_union_of_disjoint hdisj01]
  have hc0 : S₀.card = H.degree u :=
    Finset.card_image_of_injective _ Sum.inl_injective
  have hc1 : S₁.card = (Finset.univ.filter fun r : Fin M ↦ leftEnd r = u).card :=
    Finset.card_image_of_injective _ fun a b h ↦ by simpa using h
  have hc2 : S₂.card = (Finset.univ.filter fun r : Fin M ↦ rightEnd r = u).card :=
    Finset.card_image_of_injective _ fun a b h ↦ by simpa using h
  rw [hc0, hc1, hc2]

/-- Parity helper: in any perfect matching `ℳ` of a finite graph, any vertex subset `A` of odd
cardinality must have at least one matching edge crossing between `A` and `Aᶜ`; in fact, the
number of vertices of `A` matched outside `A` has the same parity as `A.card`. -/
private lemma even_card_matched_inside {V : Type*}
    {G : SimpleGraph V} {ℳ : G.Subgraph} (hℳ : ℳ.IsPerfectMatching) (A : Finset V)
    [DecidablePred fun x ↦ ∃ y ∈ A, ℳ.Adj x y] :
    Even (A.filter fun x ↦ ∃ y ∈ A, ℳ.Adj x y).card := by
  have hpm := Subgraph.isPerfectMatching_iff.mp hℳ
  let partner : V → V := fun x ↦ Classical.choose (hpm x)
  have hpadj : ∀ x, ℳ.Adj x (partner x) := fun x ↦ (Classical.choose_spec (hpm x)).1
  have hpuniq : ∀ x y, ℳ.Adj x y → y = partner x := fun x y h ↦
    (Classical.choose_spec (hpm x)).2 y h
  have hpinv : ∀ x, partner (partner x) = x := fun x ↦
    (hpuniq (partner x) x (hpadj x).symm).symm
  have hpne : ∀ x, partner x ≠ x := fun x h ↦
    G.loopless.irrefl x (ℳ.adj_sub (by have := hpadj x; rwa [h] at this))
  let B := A.filter fun x ↦ ∃ y ∈ A, ℳ.Adj x y
  have hB_inv : ∀ x ∈ B, partner x ∈ B := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxA, y, hyA, hxy⟩ := hx
    have hy : y = partner x := hpuniq x y hxy
    subst hy
    exact ⟨hyA, x, hxA, hxy.symm⟩
  -- Free involution `partner` on `B` has even cardinality.
  have hinv_card : ∀ (S : Finset V), (∀ x ∈ S, partner x ∈ S) → Even S.card := by
    classical
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hS
      by_cases hne : S.Nonempty
      · obtain ⟨x, hx⟩ := hne
        let S' := (S.erase x).erase (partner x)
        have hsub : S' ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
          · intro hEq
            have hx' : x ∈ S' := hEq.symm ▸ hx
            exact (Finset.notMem_erase x S) (Finset.mem_of_mem_erase hx')
        have hS' : ∀ z ∈ S', partner z ∈ S' := by
          intro z hz
          have hz1 : z ≠ partner x := (Finset.mem_erase.mp hz).1
          have hz2 : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          have hzS : z ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hS z hzS⟩⟩
          · intro h; exact hz2 (by rw [← hpinv z, h, hpinv])
          · intro h; exact hz1 (by rw [← hpinv z, h])
        have hev := ih S' hsub hS'
        have hpx : partner x ∈ S.erase x := Finset.mem_erase.mpr ⟨hpne x, hS x hx⟩
        have hcard : S.card = S'.card + 2 := by
          have h1 := Finset.card_erase_add_one hpx
          have h2 := Finset.card_erase_add_one hx
          dsimp only [S']
          omega
        rw [hcard]
        obtain ⟨m, hm⟩ := hev
        exact ⟨m + 1, by omega⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Even.zero
  exact hinv_card B hB_inv

/-- Exact analysis of a single chain `r` inside a perfect matching `ℳ` of `threeRegGraph`:
1. The left external edge `(leftEnd r, (r, 0, 0))` is used iff the right external edge
   `(rightEnd r, (r, k-1, 3))` is used iff every junction edge `((r, t, 3), (r, t+1, 0))` is used.
2. When used, every diamond `(r, t)` uses `(1, 2)` uniquely (1 matching).
3. When unused, every diamond `(r, t)` uses either `{(0,1),(2,3)}` or `{(0,2),(1,3)}` (`2^k`
   matchings). -/
private lemma threeRegGraph_chain_structure {V₁ M k : ℕ} (hk : 0 < k)
    (H : SimpleGraph (Fin V₁)) (leftEnd rightEnd : Fin M → Fin V₁)
    {ℳ : (threeRegGraph hk H leftEnd rightEnd).Subgraph} (hℳ : ℳ.IsPerfectMatching)
    [DecidableRel ℳ.Adj] (r : Fin M) :
    let usedL : Bool := decide (ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0)))
    let usedR : Bool := decide (ℳ.Adj (.inl (rightEnd r)) (.inr (r, ⟨k - 1, by omega⟩, 3)))
    usedL = usedR ∧
    (∀ t : Fin k, (ht : t.1 + 1 < k) →
      decide (ℳ.Adj (.inr (r, t, 3)) (.inr (r, ⟨t.1 + 1, ht⟩, 0))) = usedL) ∧
    (∀ t : Fin k,
      if usedL = true then
        ℳ.Adj (.inr (r, t, 1)) (.inr (r, t, 2))
      else
        (ℳ.Adj (.inr (r, t, 0)) (.inr (r, t, 1)) ∧ ℳ.Adj (.inr (r, t, 2)) (.inr (r, t, 3))) ∨
        (ℳ.Adj (.inr (r, t, 0)) (.inr (r, t, 2)) ∧ ℳ.Adj (.inr (r, t, 1)) (.inr (r, t, 3)))) := by
  classical
  let G := threeRegGraph hk H leftEnd rightEnd
  have hpm := Subgraph.isPerfectMatching_iff.mp hℳ
  let partner : ThreeRegVert V₁ M k → ThreeRegVert V₁ M k := fun x ↦ Classical.choose (hpm x)
  have hpadj : ∀ x, ℳ.Adj x (partner x) := fun x ↦ (Classical.choose_spec (hpm x)).1
  have hpuniq : ∀ x y, ℳ.Adj x y → y = partner x := fun x y h ↦
    (Classical.choose_spec (hpm x)).2 y h
  -- First, for any prefix `P m = {(r, t, c) | t < m}` (`1 ≤ m ≤ k`), only `(r, 0, 0)` can cross out
  -- on the left and only `(r, m-1, 3)` can cross out on the right!
  have hprefix_parity : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k),
      let bL := ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0))
      let bR :=
        if hlt : m < k then
          ℳ.Adj (.inr (r, ⟨m - 1, by omega⟩, 3)) (.inr (r, ⟨m, hlt⟩, 0))
        else
          ℳ.Adj (.inl (rightEnd r)) (.inr (r, ⟨k - 1, by omega⟩, 3))
      bL ↔ bR := by
    intro m hm1 hmk
    let A : Finset (ThreeRegVert V₁ M k) :=
      Finset.univ.filter fun x ↦ match x with
        | .inl _ => False
        | .inr (r', t', _) => r' = r ∧ t'.1 < m
    have hAcard : Even A.card := by
      let e : Fin m × Fin 4 ↪ ThreeRegVert V₁ M k :=
        ⟨fun p ↦ .inr (r, ⟨p.1.1, by omega⟩, p.2), fun ⟨t₁, c₁⟩ ⟨t₂, c₂⟩ h ↦ by
          simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
          exact Prod.ext (Fin.ext h.2.1) h.2.2⟩
      have hAeq : A = Finset.univ.map e := by
        ext x
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        rcases x with u | ⟨r', t', c'⟩
        · simp
        · constructor
          · rintro ⟨rfl, ht⟩; exact ⟨(⟨t'.1, ht⟩, c'), rfl⟩
          · rintro ⟨⟨t₀, c₀⟩, h⟩
            have h' := Sum.inr.inj h
            simp only [Prod.mk.injEq] at h'
            rcases h' with ⟨rfl, ht_eq, rfl⟩
            exact ⟨rfl, by rw [← ht_eq]; exact t₀.2⟩
      rw [hAeq, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      exact ⟨2 * m, by ring⟩
    let Bin := A.filter fun x ↦ ∃ y ∈ A, ℳ.Adj x y
    let Bout := A.filter fun x ↦ ¬ ∃ y ∈ A, ℳ.Adj x y
    have hev_in : Even Bin.card := even_card_matched_inside hℳ A
    have hsum : Bin.card + Bout.card = A.card := Finset.card_filter_add_card_filter_not _
    have hev_out : Even Bout.card := by
      obtain ⟨a, ha⟩ := hAcard
      obtain ⟨b, hb⟩ := hev_in
      exact ⟨a - b, by omega⟩
    let vL : ThreeRegVert V₁ M k := .inr (r, ⟨0, hk⟩, 0)
    let vR : ThreeRegVert V₁ M k := .inr (r, ⟨m - 1, by omega⟩, 3)
    have hvL_ne_vR : vL ≠ vR := by
      intro h; simp only [vL, vR, Sum.inr.injEq, Prod.mk.injEq] at h
      exact (by decide : (0 : Fin 4) ≠ 3) h.2.2
    -- Every `x ∈ Bout` must be either `vL` (when `bL` holds) or `vR` (when `bR` holds)!
    have hBout_sub : Bout ⊆ {vL, vR} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxA, hnot⟩ := hx
      have hpx_notA : partner x ∉ A := fun hpA ↦ hnot ⟨partner x, hpA, hpadj x⟩
      have hadj := ℳ.adj_sub (hpadj x)
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hpx_notA
      rcases x with u | ⟨r', t', c'⟩
      · exact hxA.elim
      · rcases hxA with ⟨hr', ht'⟩
        subst hr'
        rcases hpx : partner (.inr (r', t', c')) with u | ⟨r₂, t₂, c₂⟩
        · rw [hpx] at hadj
          rcases hadj with ⟨-, ht0, hc0⟩ | ⟨-, htk, hc3⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inl (congrArg Sum.inr (Prod.ext rfl (Prod.ext (Fin.ext ht0) hc0)))
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            have hm_eq : m = k := by omega
            exact Or.inr (congrArg Sum.inr
              (Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only; omega)) hc3)))
        · rw [hpx] at hadj hpx_notA
          rcases hadj with ⟨rfl, ⟨rfl, -⟩ | ⟨hstep, rfl, -⟩ | ⟨hstep, -, rfl⟩⟩
          · exact (hpx_notA ⟨rfl, ht'⟩).elim
          · have ht2 : ¬ t₂.1 < m := fun h ↦ hpx_notA ⟨rfl, h⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (congrArg Sum.inr
              (Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)))
          · exact (hpx_notA ⟨rfl, by omega⟩).elim
    have hvL_mem : vL ∈ Bout ↔ ℳ.Adj (.inl (leftEnd r)) vL := by
      simp only [Bout, Finset.mem_filter, A, Finset.mem_univ, true_and]
      have hvLA : vL ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, vL]
        omega
      constructor
      · rintro ⟨-, hnot⟩
        have hadj := ℳ.adj_sub (hpadj vL)
        rcases hpx : partner vL with u | ⟨r₂, t₂, c₂⟩
        · rw [hpx] at hadj
          rcases hadj with ⟨rfl, -, -⟩ | ⟨-, -, hc⟩
          · exact (hpx ▸ hpadj vL).symm
          · exact (by decide : (0 : Fin 4) ≠ 3) hc |>.elim
        · exfalso; apply hnot
          refine ⟨.inr (r₂, t₂, c₂), ?_, hpx ▸ hpadj vL⟩
          rw [hpx] at hadj
          rcases hadj with ⟨rfl, ⟨rfl, -⟩ | ⟨-, h0, -⟩ | ⟨hstep, -, -⟩⟩
          · exact ⟨rfl, by dsimp only [vL]; omega⟩
          · exact (by decide : (0 : Fin 4) ≠ 3) h0 |>.elim
          · dsimp only [vL] at hstep; omega
      · intro hadj
        refine ⟨⟨rfl, by dsimp only [vL]; omega⟩, ?_⟩
        rintro ⟨y, hyA, hyadj⟩
        have hy : y = .inl (leftEnd r) := (hpuniq vL y hyadj).trans (hpuniq vL _ hadj.symm).symm
        subst hy
        exact hyA
    have hvR_mem : vR ∈ Bout ↔
        (if hlt : m < k then
          ℳ.Adj vR (.inr (r, ⟨m, hlt⟩, 0))
        else
          ℳ.Adj (.inl (rightEnd r)) vR) := by
      simp only [Bout, Finset.mem_filter, A, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, hnot⟩
        have hadj := ℳ.adj_sub (hpadj vR)
        split_ifs with hlt
        · rcases hpx : partner vR with u | ⟨r₂, t₂, c₂⟩
          · rw [hpx] at hadj
            rcases hadj with ⟨-, -, hc⟩ | ⟨-, htk, -⟩
            · exact (by decide : (3 : Fin 4) ≠ 0) hc |>.elim
            · dsimp only [vR] at htk; omega
          · rw [hpx] at hadj
            rcases hadj with ⟨rfl, ⟨rfl, -⟩ | ⟨hstep, -, rfl⟩ | ⟨-, -, h0⟩⟩
            · exfalso
              exact hnot ⟨.inr (r, ⟨m - 1, by omega⟩, c₂), ⟨rfl, by dsimp only; omega⟩,
                hpx ▸ hpadj vR⟩
            · have ht2 : t₂ = ⟨m, hlt⟩ := Fin.ext (by dsimp only [vR] at hstep ⊢; omega)
              have hadj' : ℳ.Adj vR (.inr (r, t₂, 0)) := hpx ▸ hpadj vR
              rwa [ht2] at hadj'
            · exact (by decide : (3 : Fin 4) ≠ 0) h0 |>.elim
        · have hm_eq : m = k := by omega
          rcases hpx : partner vR with u | ⟨r₂, t₂, c₂⟩
          · rw [hpx] at hadj
            rcases hadj with ⟨-, -, hc⟩ | ⟨rfl, -, -⟩
            · exact (by decide : (3 : Fin 4) ≠ 0) hc |>.elim
            · exact (hpx ▸ hpadj vR).symm
          · exfalso
            rw [hpx] at hadj
            rcases hadj with ⟨rfl, ⟨rfl, -⟩ | ⟨hstep, -, -⟩ | ⟨-, -, h0⟩⟩
            · exact hnot ⟨.inr (r, ⟨m - 1, by omega⟩, c₂), ⟨rfl, by dsimp only; omega⟩,
                hpx ▸ hpadj vR⟩
            · have := t₂.2; dsimp only [vR] at hstep; omega
            · exact (by decide : (3 : Fin 4) ≠ 0) h0 |>.elim
      · intro hadj
        refine ⟨⟨rfl, by dsimp only [vR]; omega⟩, ?_⟩
        rintro ⟨y, hyA, hyadj⟩
        split_ifs at hadj with hlt
        · have hy := (hpuniq vR y hyadj).trans (hpuniq vR _ hadj).symm
          subst hy; simp only at hyA; omega
        · have hy := (hpuniq vR y hyadj).trans (hpuniq vR _ hadj.symm).symm
          subst hy; exact hyA
    -- Since `Bout ⊆ {vL, vR}` and `Even Bout.card` and `vL ≠ vR`, `vL ∈ Bout ↔ vR ∈ Bout`!
    have hiff : vL ∈ Bout ↔ vR ∈ Bout := by
      by_cases hL : vL ∈ Bout <;> by_cases hR : vR ∈ Bout
      · exact ⟨fun _ ↦ hR, fun _ ↦ hL⟩
      · exfalso
        have hEq : Bout = {vL} := by
          ext x; constructor
          · intro hx
            rcases Finset.mem_insert.mp (hBout_sub hx) with rfl | hx2
            · exact Finset.mem_singleton_self _
            · rw [Finset.mem_singleton.mp hx2] at hx; exact (hR hx).elim
          · intro hx; rw [Finset.mem_singleton.mp hx]; exact hL
        rw [hEq, Finset.card_singleton] at hev_out
        exact Nat.not_even_one hev_out
      · exfalso
        have hEq : Bout = {vR} := by
          ext x; constructor
          · intro hx
            rcases Finset.mem_insert.mp (hBout_sub hx) with rfl | hx2
            · exact (hL hx).elim
            · exact hx2
          · intro hx; rw [Finset.mem_singleton.mp hx]; exact hR
        rw [hEq, Finset.card_singleton] at hev_out
        exact Nat.not_even_one hev_out
      · exact ⟨fun h ↦ (hL h).elim, fun h ↦ (hR h).elim⟩
    have hcomb := hvL_mem.symm.trans (hiff.trans hvR_mem)
    dsimp only [vL, vR] at hcomb
    split_ifs at hcomb ⊢ with hlt
    · exact hcomb
    · have hmk' : (⟨m - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      simpa [hmk'] using hcomb
  -- Extract `usedL = usedR` (at `m = k`) and junction equalities (at `m = t + 1 < k`).
  have hLR : decide (ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0))) =
      decide (ℳ.Adj (.inl (rightEnd r)) (.inr (r, ⟨k - 1, by omega⟩, 3))) := by
    have h := hprefix_parity k (by omega) le_rfl
    simp only [lt_self_iff_false, ↓reduceDIte] at h
    exact decide_eq_decide.mpr h
  have hjunc : ∀ t : Fin k, (ht : t.1 + 1 < k) →
      decide (ℳ.Adj (.inr (r, t, 3)) (.inr (r, ⟨t.1 + 1, ht⟩, 0))) =
      decide (ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0))) := by
    intro t ht
    have h := hprefix_parity (t.1 + 1) (by omega) (by omega)
    simp only [ht, ↓reduceDIte, Nat.add_sub_cancel] at h
    exact (decide_eq_decide.mpr h).symm
  refine ⟨hLR, hjunc, fun t ↦ ?_⟩
  -- Finally, determine the matching inside diamond `(r, t)`.
  have h0_ext : ℳ.Adj (.inr (r, t, 0)) (.inr (r, t, 1)) ∨ ℳ.Adj (.inr (r, t, 0)) (.inr (r, t, 2)) ↔
      ¬ ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0)) := by
    have h0_out :
        (if ht0 : t.1 = 0 then ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0))
         else ℳ.Adj (.inr (r, ⟨t.1 - 1, by omega⟩, 3)) (.inr (r, t, 0))) ↔
        ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0)) := by
      split_ifs with ht0
      · exact Iff.rfl
      · have hj := hjunc ⟨t.1 - 1, by omega⟩ (by dsimp only; have := t.2; omega)
        have hteq : (⟨(⟨t.1 - 1, by omega⟩ : Fin k).1 + 1,
            by dsimp only; have := t.2; omega⟩ : Fin k) = t :=
          Fin.ext (by dsimp only; omega)
        rw [hteq] at hj
        exact decide_eq_decide.mp hj
    constructor
    · rintro (h1 | h2) hL
      · have hout := h0_out.mpr hL
        split_ifs at hout with ht0
        · have ht_eq : t = ⟨0, hk⟩ := Fin.ext ht0
          rw [ht_eq] at h1
          have := (hpuniq _ _ h1).trans (hpuniq _ _ hout.symm).symm
          cases this
        · have := (hpuniq _ _ h1).trans (hpuniq _ _ hout.symm).symm
          simp only [Sum.inr.injEq, Prod.mk.injEq] at this
          exact (by decide : (1 : Fin 4) ≠ 3) this.2.2
      · have hout := h0_out.mpr hL
        split_ifs at hout with ht0
        · have ht_eq : t = ⟨0, hk⟩ := Fin.ext ht0
          rw [ht_eq] at h2
          have := (hpuniq _ _ h2).trans (hpuniq _ _ hout.symm).symm
          cases this
        · have := (hpuniq _ _ h2).trans (hpuniq _ _ hout.symm).symm
          simp only [Sum.inr.injEq, Prod.mk.injEq] at this
          exact (by decide : (2 : Fin 4) ≠ 3) this.2.2
    · intro hnL
      have hnout : ¬ (if ht0 : t.1 = 0 then ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0))
          else ℳ.Adj (.inr (r, ⟨t.1 - 1, by omega⟩, 3)) (.inr (r, t, 0))) :=
        fun h ↦ hnL (h0_out.mp h)
      have hadj := ℳ.adj_sub (hpadj (.inr (r, t, 0)))
      rcases hpx : partner (.inr (r, t, 0)) with u | ⟨r₂, t₂, c₂⟩
      · rw [hpx] at hadj
        rcases hadj with ⟨rfl, ht0, -⟩ | ⟨-, -, hc⟩
        · exfalso
          simp only [ht0, ↓reduceDIte] at hnout
          have ht_eq : t = ⟨0, hk⟩ := Fin.ext ht0
          have hadj' : ℳ.Adj (.inr (r, t, 0)) (.inl (leftEnd r)) := hpx ▸ hpadj _
          rw [ht_eq] at hadj'
          exact hnout hadj'.symm
        · exact (by decide : (0 : Fin 4) ≠ 3) hc |>.elim
      · rw [hpx] at hadj
        rcases hadj with ⟨rfl, ⟨rfl, hne, hnot⟩ | ⟨-, h0, -⟩ | ⟨hstep, rfl, -⟩⟩
        · fin_cases c₂
          · exact (hne rfl).elim
          · exact Or.inl (hpx ▸ hpadj _)
          · exact Or.inr (hpx ▸ hpadj _)
          · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
        · exact (by decide : (0 : Fin 4) ≠ 3) h0 |>.elim
        · exfalso
          have ht0 : ¬ t.1 = 0 := by omega
          simp only [ht0, ↓reduceDIte] at hnout
          have ht2 : t₂ = ⟨t.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hadj' : ℳ.Adj (.inr (r, t, 0)) (.inr (r, t₂, 3)) := hpx ▸ hpadj _
          rw [ht2] at hadj'
          exact hnout hadj'.symm
  -- Similarly for vertex `3` of diamond `(r, t)`
  have h3_ext : ℳ.Adj (.inr (r, t, 1)) (.inr (r, t, 3)) ∨ ℳ.Adj (.inr (r, t, 2)) (.inr (r, t, 3)) ↔
      ¬ ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0)) := by
    have h3_out :
        (if ht1 : t.1 + 1 < k then ℳ.Adj (.inr (r, t, 3)) (.inr (r, ⟨t.1 + 1, ht1⟩, 0))
         else ℳ.Adj (.inl (rightEnd r)) (.inr (r, ⟨k - 1, by omega⟩, 3))) ↔
        ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0)) := by
      split_ifs with ht1
      · exact decide_eq_decide.mp (hjunc t ht1)
      · exact (decide_eq_decide.mp hLR).symm
    constructor
    · rintro (h1 | h2) hL
      · have hout := h3_out.mpr hL
        split_ifs at hout with ht1
        · have := (hpuniq _ _ h1.symm).trans (hpuniq _ _ hout).symm
          simp only [Sum.inr.injEq, Prod.mk.injEq] at this
          exact (by decide : (1 : Fin 4) ≠ 0) this.2.2
        · have ht_eq : t = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; have := t.2; omega)
          rw [ht_eq] at h1
          have := (hpuniq _ _ h1.symm).trans (hpuniq _ _ hout.symm).symm
          cases this
      · have hout := h3_out.mpr hL
        split_ifs at hout with ht1
        · have := (hpuniq _ _ h2.symm).trans (hpuniq _ _ hout).symm
          simp only [Sum.inr.injEq, Prod.mk.injEq] at this
          exact (by decide : (2 : Fin 4) ≠ 0) this.2.2
        · have ht_eq : t = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; have := t.2; omega)
          rw [ht_eq] at h2
          have := (hpuniq _ _ h2.symm).trans (hpuniq _ _ hout.symm).symm
          cases this
    · intro hnL
      have hnout : ¬ (if ht1 : t.1 + 1 < k then ℳ.Adj (.inr (r, t, 3)) (.inr (r, ⟨t.1 + 1, ht1⟩, 0))
          else ℳ.Adj (.inl (rightEnd r)) (.inr (r, ⟨k - 1, by omega⟩, 3))) :=
        fun h ↦ hnL (h3_out.mp h)
      have hadj := ℳ.adj_sub (hpadj (.inr (r, t, 3)))
      rcases hpx : partner (.inr (r, t, 3)) with u | ⟨r₂, t₂, c₂⟩
      · rw [hpx] at hadj
        rcases hadj with ⟨-, -, hc⟩ | ⟨rfl, htk, -⟩
        · exact (by decide : (3 : Fin 4) ≠ 0) hc |>.elim
        · exfalso
          have hnt1 : ¬ t.1 + 1 < k := by omega
          simp only [hnt1, ↓reduceDIte] at hnout
          have ht_eq : t = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hadj' : ℳ.Adj (.inr (r, t, 3)) (.inl (rightEnd r)) := hpx ▸ hpadj _
          rw [ht_eq] at hadj'
          exact hnout hadj'.symm
      · rw [hpx] at hadj
        rcases hadj with ⟨rfl, ⟨rfl, hne, hnot⟩ | ⟨hstep, -, rfl⟩ | ⟨-, -, h0⟩⟩
        · fin_cases c₂
          · exact (hnot (Or.inr ⟨rfl, rfl⟩)).elim
          · exact Or.inl (hpx ▸ hpadj _).symm
          · exact Or.inr (hpx ▸ hpadj _).symm
          · exact (hne rfl).elim
        · exfalso
          have ht1 : t.1 + 1 < k := by have := t₂.2; omega
          simp only [ht1, ↓reduceDIte] at hnout
          have ht2 : t₂ = ⟨t.1 + 1, ht1⟩ := Fin.ext (by dsimp only; omega)
          have hadj' : ℳ.Adj (.inr (r, t, 3)) (.inr (r, t₂, 0)) := hpx ▸ hpadj _
          rw [ht2] at hadj'
          exact hnout hadj'
        · exact (by decide : (3 : Fin 4) ≠ 0) h0 |>.elim
  -- Now look at `partner (.inr (r, t, 1))`, which must be `(r, t, 0)`, `(r, t, 2)`, or `(r, t, 3)`.
  have h1_nbrs : partner (.inr (r, t, 1)) = .inr (r, t, 0) ∨
      partner (.inr (r, t, 1)) = .inr (r, t, 2) ∨
      partner (.inr (r, t, 1)) = .inr (r, t, 3) := by
    have hadj := ℳ.adj_sub (hpadj (.inr (r, t, 1)))
    rcases hpx : partner (.inr (r, t, 1)) with u | ⟨r₂, t₂, c₂⟩
    · rw [hpx] at hadj
      rcases hadj with ⟨-, -, hc⟩ | ⟨-, -, hc⟩ <;> exact (by decide : (1 : Fin 4) ≠ _) hc |>.elim
    · rw [hpx] at hadj
      rcases hadj with ⟨rfl, ⟨rfl, hne, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1⟩⟩
      · fin_cases c₂
        · exact Or.inl rfl
        · exact (hne rfl).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact (by decide : (1 : Fin 4) ≠ 3) h1 |>.elim
      · exact (by decide : (1 : Fin 4) ≠ 0) h1 |>.elim
  split_ifs with hL
  · rw [decide_eq_true_eq] at hL
    rcases h1_nbrs with h0 | h2 | h3
    · exfalso; exact (h0_ext.mp (Or.inl (h0 ▸ hpadj _).symm)) hL
    · exact h2 ▸ hpadj _
    · exfalso; exact (h3_ext.mp (Or.inl (h3 ▸ hpadj _))) hL
  · rw [decide_eq_true_eq] at hL
    rcases h0_ext.mpr hL with h01 | h02
    · left
      refine ⟨h01, ?_⟩
      rcases h3_ext.mpr hL with h13 | h23
      · exfalso
        have := (hpuniq _ _ h01.symm).trans (hpuniq _ _ h13).symm
        simp only [Sum.inr.injEq, Prod.mk.injEq] at this
        exact (by decide : (0 : Fin 4) ≠ 3) this.2.2
      · exact h23
    · right
      refine ⟨h02, ?_⟩
      rcases h3_ext.mpr hL with h13 | h23
      · exact h13
      · exfalso
        have := (hpuniq _ _ h02.symm).trans (hpuniq _ _ h23).symm
        simp only [Sum.inr.injEq, Prod.mk.injEq] at this
        exact (by decide : (0 : Fin 4) ≠ 3) this.2.2

/-- Exact recovery of `perfMatchCount H` from `perfMatchCount (threeRegGraph hk H leftEnd rightEnd)`
by integer division by `2^(k * M)`, when `k ≥ 4 * V₁ + 1`, `M ≤ 2 * V₁`, and `∀ v, H.degree v ≤
  3`. -/
theorem perfMatchCount_threeRegGraph_div {V₁ M k : ℕ} (hk : 0 < k)
    (H : SimpleGraph (Fin V₁)) [DecidableRel H.Adj] (leftEnd rightEnd : Fin M → Fin V₁)
    (hdeg : ∀ u : Fin V₁, H.degree u ≤ 3)
    (hM_le : M ≤ 2 * V₁) (hk_ge : 4 * V₁ + 1 ≤ k) :
    perfMatchCount (threeRegGraph hk H leftEnd rightEnd) / 2 ^ (k * M) = perfMatchCount H := by
  classical
  let G := threeRegGraph hk H leftEnd rightEnd
  -- Partition perfect matchings of `G` by `S : Finset (Fin M)` = set of used chains.
  let usedChains : {ℳ : G.Subgraph // ℳ.IsPerfectMatching} → Finset (Fin M) := fun ℳ ↦
    Finset.univ.filter fun r ↦ ℳ.1.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0))
  -- 1. Count matchings with `usedChains ℳ = ∅`: exact bijection with
  -- `{N : H.Subgraph // N.IsPerfectMatching} × (Fin M → Fin k → Bool)`.
  let zeroMatch := {ℳ : {ℳ : G.Subgraph // ℳ.IsPerfectMatching} // usedChains ℳ = ∅}
  let nonzeroMatch := {ℳ : {ℳ : G.Subgraph // ℳ.IsPerfectMatching} // usedChains ℳ ≠ ∅}
  have hsplit : Fintype.card {ℳ : G.Subgraph // ℳ.IsPerfectMatching} =
      Fintype.card zeroMatch + Fintype.card nonzeroMatch := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr
      { toFun := fun ℳ ↦ if h : usedChains ℳ = ∅ then .inl ⟨ℳ, h⟩ else .inr ⟨ℳ, h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun ℳ ↦ by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro (⟨ℳ, h⟩ | ⟨ℳ, h⟩)
          · simp [h]
          · simp [h] }
  let mkZero : {N : H.Subgraph // N.IsPerfectMatching} × (Fin M → Fin k → Bool) → zeroMatch :=
    fun ⟨⟨N, hN⟩, b⟩ ↦
      let M' : G.Subgraph :=
        { verts := Set.univ
          Adj := fun x y ↦ match x, y with
            | .inl u, .inl v => N.Adj u v
            | .inr (r₁, t₁, c₁), .inr (r₂, t₂, c₂) =>
                r₁ = r₂ ∧ t₁ = t₂ ∧
                if b r₁ t₁ = false then
                  ((c₁ = 0 ∧ c₂ = 1) ∨ (c₁ = 1 ∧ c₂ = 0) ∨
                   (c₁ = 2 ∧ c₂ = 3) ∨ (c₁ = 3 ∧ c₂ = 2))
                else
                  ((c₁ = 0 ∧ c₂ = 2) ∨ (c₁ = 2 ∧ c₂ = 0) ∨
                   (c₁ = 1 ∧ c₂ = 3) ∨ (c₁ = 3 ∧ c₂ = 1))
            | _, _ => False
          adj_sub := by
            rintro (u | ⟨r₁, t₁, c₁⟩) (v | ⟨r₂, t₂, c₂⟩) h
            · exact N.adj_sub h
            · exact h.elim
            · exact h.elim
            · rcases h with ⟨rfl, rfl, h⟩
              refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
              split_ifs at h
              · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  exact ⟨by decide, by decide⟩
              · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  exact ⟨by decide, by decide⟩
          edge_vert := fun _ ↦ Set.mem_univ _
          symm := ⟨by
            rintro (u | ⟨r₁, t₁, c₁⟩) (v | ⟨r₂, t₂, c₂⟩) h
            · exact h.symm
            · exact h.elim
            · exact h.elim
            · rcases h with ⟨rfl, rfl, h⟩
              refine ⟨rfl, rfl, ?_⟩
              split_ifs at h ⊢ <;>
                rcases h with h | h | h | h
              · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
              · exact Or.inl ⟨h.2, h.1⟩
              · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
              · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
              · exact Or.inl ⟨h.2, h.1⟩
              · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))⟩ }
      have hM' : M'.IsPerfectMatching := by
        rw [Subgraph.isPerfectMatching_iff]
        rintro (u | ⟨r, t, c⟩)
        · obtain ⟨v, hv, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp hN) u
          refine ⟨.inl v, hv, fun w hw ↦ ?_⟩
          cases w with
          | inl w => exact congrArg Sum.inl (huniq w hw)
          | inr _ => exact hw.elim
        · cases hb : b r t <;> fin_cases c
          · refine ⟨.inr (r, t, 1), ⟨rfl, rfl, by simp [hb]⟩, ?_⟩
            rintro (u | ⟨r', t', c'⟩) hw
            · exact hw.elim
            · rcases hw with ⟨rfl, rfl, hc⟩; simp only [hb, ↓reduceIte] at hc
              rcases hc with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
              · rfl
              all_goals exact (by decide : (0 : Fin 4) ≠ _) h |>.elim
          · refine ⟨.inr (r, t, 0), ⟨rfl, rfl, by simp [hb]⟩, ?_⟩
            rintro (u | ⟨r', t', c'⟩) hw
            · exact hw.elim
            · rcases hw with ⟨rfl, rfl, hc⟩; simp only [hb, ↓reduceIte] at hc
              rcases hc with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
              · exact (by decide : (1 : Fin 4) ≠ 0) h |>.elim
              · rfl
              all_goals exact (by decide : (1 : Fin 4) ≠ _) h |>.elim
          · refine ⟨.inr (r, t, 3), ⟨rfl, rfl, by simp [hb]⟩, ?_⟩
            rintro (u | ⟨r', t', c'⟩) hw
            · exact hw.elim
            · rcases hw with ⟨rfl, rfl, hc⟩; simp only [hb, ↓reduceIte] at hc
              rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
              · exact (by decide : (2 : Fin 4) ≠ 0) h |>.elim
              · exact (by decide : (2 : Fin 4) ≠ 1) h |>.elim
              · rfl
              · exact (by decide : (2 : Fin 4) ≠ 3) h |>.elim
          · refine ⟨.inr (r, t, 2), ⟨rfl, rfl, by simp [hb]⟩, ?_⟩
            rintro (u | ⟨r', t', c'⟩) hw
            · exact hw.elim
            · rcases hw with ⟨rfl, rfl, hc⟩; simp only [hb, ↓reduceIte] at hc
              rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
              · exact (by decide : (3 : Fin 4) ≠ 0) h |>.elim
              · exact (by decide : (3 : Fin 4) ≠ 1) h |>.elim
              · exact (by decide : (3 : Fin 4) ≠ 2) h |>.elim
              · rfl
          · refine ⟨.inr (r, t, 2), ⟨rfl, rfl, by simp [hb]⟩, ?_⟩
            rintro (u | ⟨r', t', c'⟩) hw
            · exact hw.elim
            · rcases hw with ⟨rfl, rfl, hc⟩; simp only [hb, Bool.true_eq_false, ↓reduceIte] at hc
              rcases hc with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
              · rfl
              all_goals exact (by decide : (0 : Fin 4) ≠ _) h |>.elim
          · refine ⟨.inr (r, t, 3), ⟨rfl, rfl, by simp [hb]⟩, ?_⟩
            rintro (u | ⟨r', t', c'⟩) hw
            · exact hw.elim
            · rcases hw with ⟨rfl, rfl, hc⟩; simp only [hb, Bool.true_eq_false, ↓reduceIte] at hc
              rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
              · exact (by decide : (1 : Fin 4) ≠ 0) h |>.elim
              · exact (by decide : (1 : Fin 4) ≠ 2) h |>.elim
              · rfl
              · exact (by decide : (1 : Fin 4) ≠ 3) h |>.elim
          · refine ⟨.inr (r, t, 0), ⟨rfl, rfl, by simp [hb]⟩, ?_⟩
            rintro (u | ⟨r', t', c'⟩) hw
            · exact hw.elim
            · rcases hw with ⟨rfl, rfl, hc⟩; simp only [hb, Bool.true_eq_false, ↓reduceIte] at hc
              rcases hc with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
              · exact (by decide : (2 : Fin 4) ≠ 0) h |>.elim
              · rfl
              all_goals exact (by decide : (2 : Fin 4) ≠ _) h |>.elim
          · refine ⟨.inr (r, t, 1), ⟨rfl, rfl, by simp [hb]⟩, ?_⟩
            rintro (u | ⟨r', t', c'⟩) hw
            · exact hw.elim
            · rcases hw with ⟨rfl, rfl, hc⟩; simp only [hb, Bool.true_eq_false, ↓reduceIte] at hc
              rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
              · exact (by decide : (3 : Fin 4) ≠ 0) h |>.elim
              · exact (by decide : (3 : Fin 4) ≠ 2) h |>.elim
              · exact (by decide : (3 : Fin 4) ≠ 1) h |>.elim
              · rfl
      ⟨⟨M', hM'⟩, by
        ext r; simp [usedChains, M']⟩
  have hzero_bij : Function.Bijective mkZero := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨N₁, hN₁⟩, b₁⟩ ⟨⟨N₂, hN₂⟩, b₂⟩ h
      have hM_eq : (mkZero (⟨N₁, hN₁⟩, b₁)).1.1 = (mkZero (⟨N₂, hN₂⟩, b₂)).1.1 :=
        congrArg (fun x ↦ x.1.1) h
      refine Prod.ext (Subtype.ext ?_) (funext fun r ↦ funext fun t ↦ ?_)
      · ext u v
        · simp only [hN₁.2 u, hN₂.2 u]
        · have := congrFun (congrFun (congrArg Subgraph.Adj hM_eq) (.inl u)) (.inl v)
          simpa [mkZero] using this
      · have := congrFun (congrFun (congrArg Subgraph.Adj hM_eq)
          (.inr (r, t, 0))) (.inr (r, t, 1))
        cases hb1 : b₁ r t <;> cases hb2 : b₂ r t <;> simp [mkZero, hb1, hb2] at this ⊢
    · rintro ⟨⟨ℳ, hℳ⟩, hzero⟩
      have hnoL : ∀ r : Fin M, ¬ ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0)) := by
        intro r hr
        have : r ∈ usedChains ⟨ℳ, hℳ⟩ := by simp [usedChains, hr]
        rw [hzero] at this
        exact Finset.notMem_empty r this
      have hnoR : ∀ r : Fin M, ¬ ℳ.Adj (.inl (rightEnd r)) (.inr (r, ⟨k - 1, by omega⟩, 3)) := by
        intro r hr
        have hst := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ r).1
        have hfalse : decide (ℳ.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0))) = false :=
          decide_eq_false (hnoL r)
        rw [hfalse] at hst
        exact (of_decide_eq_false hst.symm) hr
      let N : H.Subgraph :=
        { verts := Set.univ
          Adj := fun u v ↦ ℳ.Adj (.inl u) (.inl v)
          adj_sub := fun h ↦ ℳ.adj_sub h
          edge_vert := fun _ ↦ Set.mem_univ _
          symm := ⟨fun _ _ h ↦ h.symm⟩ }
      have hN : N.IsPerfectMatching := by
        rw [Subgraph.isPerfectMatching_iff]
        intro u
        obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp hℳ) (.inl u)
        rcases w with v | ⟨r, t, c⟩
        · refine ⟨v, hw, fun v' hv' ↦ Sum.inl.inj (huniq (.inl v') hv')⟩
        · exfalso
          rcases ℳ.adj_sub hw with ⟨rfl, ht0, rfl⟩ | ⟨rfl, htk, rfl⟩
          · have ht : t = ⟨0, hk⟩ := Fin.ext ht0
            rw [ht] at hw
            exact hnoL r hw
          · have ht : t = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [ht] at hw
            exact hnoR r hw
      let b : Fin M → Fin k → Bool := fun r t ↦
        decide (ℳ.Adj (.inr (r, t, 0)) (.inr (r, t, 2)))
      refine ⟨(⟨N, hN⟩, b), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      have hpm_mk := Subgraph.isPerfectMatching_iff.mp (mkZero (⟨N, hN⟩, b)).1.2
      have hpm_M := Subgraph.isPerfectMatching_iff.mp hℳ
      have hle : ∀ x y, (mkZero (⟨N, hN⟩, b)).1.1.Adj x y → ℳ.Adj x y := by
        rintro (u | ⟨r₁, t₁, c₁⟩) (v | ⟨r₂, t₂, c₂⟩) h
        · exact h
        · exact h.elim
        · exact h.elim
        · rcases h with ⟨rfl, rfl, h⟩
          have hst := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ r₁).2.2 t₁
          have hfalse : decide (ℳ.Adj (.inl (leftEnd r₁)) (.inr (r₁, ⟨0, hk⟩, 0))) = false :=
            decide_eq_false (hnoL r₁)
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hst
          cases hb : b r₁ t₁
          · simp only [hb, ↓reduceIte] at h
            have hnot02 : ¬ ℳ.Adj (.inr (r₁, t₁, 0)) (.inr (r₁, t₁, 2)) :=
              of_decide_eq_false hb
            rcases hst with ⟨h01, h23⟩ | ⟨h02, _⟩
            · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h01
              · exact h01.symm
              · exact h23
              · exact h23.symm
            · exact (hnot02 h02).elim
          · simp only [hb, Bool.true_eq_false, ↓reduceIte] at h
            have h02 : ℳ.Adj (.inr (r₁, t₁, 0)) (.inr (r₁, t₁, 2)) :=
              of_decide_eq_true hb
            rcases hst with ⟨h01, _⟩ | ⟨_, h13⟩
            · exfalso
              obtain ⟨_, _, huniq⟩ := hpm_M (.inr (r₁, t₁, 0))
              have := (huniq _ h01).trans (huniq _ h02).symm
              simp only [Sum.inr.injEq, Prod.mk.injEq] at this
              exact (by decide : (1 : Fin 4) ≠ 2) this.2.2
            · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h02
              · exact h02.symm
              · exact h13
              · exact h13.symm
      ext x y
      · simp only [mkZero, Set.mem_univ, hℳ.2 x]
      · constructor
        · exact hle x y
        · intro hxy
          obtain ⟨w, hw, _⟩ := hpm_mk x
          obtain ⟨_, _, huniq⟩ := hpm_M x
          have hwy : y = w := (huniq y hxy).trans (huniq w (hle x w hw)).symm
          rwa [hwy]
  have hzero_card : Fintype.card zeroMatch = perfMatchCount H * 2 ^ (k * M) := by
    rw [← Fintype.card_of_bijective hzero_bij, Fintype.card_prod, perfMatchCount_eq,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  -- 2. Upper-bound `Fintype.card nonzeroMatch < 2 ^ (k * M)`.
  have hnonzero_lt : Fintype.card nonzeroMatch < 2 ^ (k * M) := by
    by_cases hM0 : M = 0
    · subst hM0
      have hemp : IsEmpty nonzeroMatch :=
        ⟨fun ⟨ℳ, hne⟩ ↦ hne (Finset.eq_empty_of_isEmpty _)⟩
      simp [Fintype.card_eq_zero]
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      -- Inject `nonzeroMatch` into `Σ S : {S : Finset (Fin M) // S ≠ ∅},
      --   (H.edgeFinset → Bool) × ({r : Fin M // r ∉ S.1} → Fin k → Bool)`.
      let enc : nonzeroMatch →
          Σ S : {S : Finset (Fin M) // S ≠ ∅},
            (H.edgeFinset → Bool) × ({r : Fin M // r ∉ S.1} → Fin k → Bool) :=
        fun ⟨ℳ, hne⟩ ↦
          ⟨⟨usedChains ℳ, hne⟩,
           (fun e ↦ decide (Sym2.map Sum.inl e.1 ∈ ℳ.1.edgeSet),
            fun r t ↦ decide (ℳ.1.Adj (.inr (r.1, t, 0)) (.inr (r.1, t, 2))))⟩
      have henc_inj : Function.Injective enc := by
        rintro ⟨⟨ℳ₁, hℳ₁⟩, hne₁⟩ ⟨⟨ℳ₂, hℳ₂⟩, hne₂⟩ h
        apply Subtype.ext; apply Subtype.ext
        have hS : usedChains ⟨ℳ₁, hℳ₁⟩ = usedChains ⟨ℳ₂, hℳ₂⟩ :=
          congrArg (fun x ↦ x.1.1) h
        have hS_sub : (⟨usedChains ⟨ℳ₁, hℳ₁⟩, hne₁⟩ : { S // S ≠ ∅ }) =
            ⟨usedChains ⟨ℳ₂, hℳ₂⟩, hne₂⟩ := Subtype.ext hS
        have hmemS : ∀ r : Fin M,
            ℳ₁.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0)) ↔
            ℳ₂.Adj (.inl (leftEnd r)) (.inr (r, ⟨0, hk⟩, 0)) := fun r ↦ by
          have := Finset.ext_iff.mp hS r
          simpa [usedChains] using this
        have hpair_heq := (Sigma.mk.inj_iff.mp h).2
        have hEq2 : ∀ e : H.edgeFinset,
            Sym2.map Sum.inl e.1 ∈ ℳ₁.edgeSet ↔ Sym2.map Sum.inl e.1 ∈ ℳ₂.edgeSet := by
          intro e
          have haux_fst : ∀ {α β₁ β₂ : Type} {a₁ a₂ : α} {b₁ : β₁} {b₂ : β₂},
              β₁ = β₂ → HEq (a₁, b₁) (a₂, b₂) → a₁ = a₂ := by
            intro _ _ _ _ _ _ _ hβ h'; subst hβ; exact congrArg Prod.fst (eq_of_heq h')
          have hfst := haux_fst (by rw [hS_sub]) hpair_heq
          exact decide_eq_decide.mp (congrFun hfst e)
        have hEq3 : ∀ (r : Fin M) (hr : r ∉ usedChains ⟨ℳ₁, hℳ₁⟩) (t : Fin k),
            ℳ₁.Adj (.inr (r, t, 0)) (.inr (r, t, 2)) ↔
            ℳ₂.Adj (.inr (r, t, 0)) (.inr (r, t, 2)) := by
          intro r hr t
          have haux_snd : ∀ {α β₁ β₂ : Type} {a₁ a₂ : α} {b₁ : β₁} {b₂ : β₂},
              β₁ = β₂ → HEq (a₁, b₁) (a₂, b₂) → HEq b₁ b₂ := by
            intro _ _ _ _ _ _ _ hβ h'
            subst hβ; exact heq_of_eq (congrArg Prod.snd (eq_of_heq h'))
          have hfn := haux_snd (by rw [hS_sub]) hpair_heq
          have hr2 : r ∉ usedChains ⟨ℳ₂, hℳ₂⟩ := hS ▸ hr
          have harg_heq : HEq (⟨r, hr⟩ : {r // r ∉ usedChains ⟨ℳ₁, hℳ₁⟩})
              (⟨r, hr2⟩ : {r // r ∉ usedChains ⟨ℳ₂, hℳ₂⟩}) := by
            have hsub : ∀ {S₁ S₂ : Finset (Fin M)} (_ : S₁ = S₂) (h1 : r ∉ S₁) (h2 : r ∉ S₂),
                HEq (⟨r, h1⟩ : {r // r ∉ S₁}) (⟨r, h2⟩ : {r // r ∉ S₂}) := by
              rintro S _ rfl _ _; rfl
            exact hsub hS hr hr2
          have hval : decide (ℳ₁.Adj (.inr (r, t, 0)) (.inr (r, t, 2))) =
              decide (ℳ₂.Adj (.inr (r, t, 0)) (.inr (r, t, 2))) :=
            congrFun (congr_heq hfn harg_heq) t
          exact decide_eq_decide.mp hval
        -- Show `ℳ₁.Adj x y → ℳ₂.Adj x y` on all `x, y`, then use perfect-matching uniqueness.
        have hle : ∀ x y, ℳ₁.Adj x y → ℳ₂.Adj x y := by
          have haux : ∀ u v, ℳ₁.Adj (.inl u) (.inl v) → ℳ₂.Adj (.inl u) (.inl v) := by
            intro u v huv
            have heH : s(u, v) ∈ H.edgeFinset := by
              rw [mem_edgeFinset, mem_edgeSet]; exact ℳ₁.adj_sub huv
            have h1 : Sym2.map Sum.inl s(u, v) ∈ ℳ₁.edgeSet := by
              simpa using huv
            have h2 := (hEq2 ⟨s(u, v), heH⟩).mp h1
            simpa using h2
          have hcross : ∀ u r t c,
              ℳ₁.Adj (.inl u) (.inr (r, t, c)) → ℳ₂.Adj (.inl u) (.inr (r, t, c)) := by
            intro u r t c huv
            rcases ℳ₁.adj_sub huv with ⟨rfl, ht0, rfl⟩ | ⟨rfl, htk, rfl⟩
            · have ht : t = ⟨0, hk⟩ := Fin.ext ht0
              rw [ht] at huv ⊢
              exact (hmemS r).mp huv
            · have ht : t = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [ht] at huv ⊢
              have hst1 := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₁ r).1
              have hst2 := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₂ r).1
              have h1 := decide_eq_decide.mp hst1
              have h2 := decide_eq_decide.mp hst2
              exact h2.mp ((hmemS r).mp (h1.mpr huv))
          rintro (u | ⟨r₁, t₁, c₁⟩) (v | ⟨r₂, t₂, c₂⟩) huv
          · exact haux u v huv
          · exact hcross u r₂ t₂ c₂ huv
          · exact (hcross v r₁ t₁ c₁ huv.symm).symm
          · rcases ℳ₁.adj_sub huv with ⟨rfl, ⟨rfl, hne, hnot⟩ | ⟨hstep, rfl, rfl⟩ | ⟨hstep, rfl,
            rfl⟩⟩
            · -- Same diamond `(r₁, t₁)`
              have hst1 := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₁ r₁).2.2 t₁
              have hst2 := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₂ r₁).2.2 t₁
              by_cases hr : r₁ ∈ usedChains ⟨ℳ₁, hℳ₁⟩
              · have hL1 : ℳ₁.Adj (.inl (leftEnd r₁)) (.inr (r₁, ⟨0, hk⟩, 0)) := by
                  simpa [usedChains] using hr
                have hL2 : ℳ₂.Adj (.inl (leftEnd r₁)) (.inr (r₁, ⟨0, hk⟩, 0)) := (hmemS r₁).mp hL1
                simp only [decide_eq_true hL1, ↓reduceIte] at hst1
                simp only [decide_eq_true hL2, ↓reduceIte] at hst2
                have hpm1 := Subgraph.isPerfectMatching_iff.mp hℳ₁
                -- Since `1 ~ 2` in `ℳ₁` and `0, 3` are matched outside diamond `(r₁, t₁)` in `ℳ₁`,
                -- `{c₁, c₂} = {1, 2}`!
                have hc1_ne0 : c₁ ≠ 0 := by
                  rintro rfl
                  -- `0` is matched outside diamond `(r₁, t₁)` when `r₁` is used
                  have h0out : ∃ z, ℳ₁.Adj (.inr (r₁, t₁, 0)) z ∧
                      ∀ c', z ≠ .inr (r₁, t₁, c') := by
                    by_cases ht0 : t₁.1 = 0
                    · have ht : t₁ = ⟨0, hk⟩ := Fin.ext ht0; rw [ht]
                      exact ⟨.inl (leftEnd r₁), hL1.symm, fun _ h ↦ by cases h⟩
                    · have hj := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₁ r₁).2.1
                        ⟨t₁.1 - 1, by omega⟩ (by dsimp only; have := t₁.2; omega)
                      have hteq : (⟨(⟨t₁.1 - 1, by omega⟩ : Fin k).1 + 1,
                          by dsimp only; have := t₁.2; omega⟩ : Fin k) = t₁ :=
                        Fin.ext (by dsimp only; omega)
                      rw [hteq, decide_eq_true hL1] at hj
                      refine ⟨.inr (r₁, ⟨t₁.1 - 1, by omega⟩, 3), (of_decide_eq_true hj).symm,
                        fun _ h ↦ ?_⟩
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
                      have := congrArg Fin.val h.2.1; dsimp at this; omega
                  obtain ⟨z, hz, hzne⟩ := h0out
                  obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 0))
                  exact hzne c₂ ((huniq z hz).trans (huniq _ huv).symm)
                have hc1_ne3 : c₁ ≠ 3 := by
                  rintro rfl
                  have h3out : ∃ z, ℳ₁.Adj (.inr (r₁, t₁, 3)) z ∧
                      ∀ c', z ≠ .inr (r₁, t₁, c') := by
                    by_cases ht1 : t₁.1 + 1 < k
                    · have hj := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₁ r₁).2.1
                        t₁ ht1
                      rw [decide_eq_true hL1] at hj
                      refine ⟨.inr (r₁, ⟨t₁.1 + 1, ht1⟩, 0), of_decide_eq_true hj, fun _ h ↦ ?_⟩
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
                      have := congrArg Fin.val h.2.1; dsimp at this; omega
                    · have hR1 := (decide_eq_decide.mp
                        (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₁ r₁).1).mp hL1
                      have ht : t₁ = ⟨k - 1, by omega⟩ :=
                        Fin.ext (by dsimp only; have := t₁.2; omega)
                      rw [ht]
                      exact ⟨.inl (rightEnd r₁), hR1.symm, fun _ h ↦ by cases h⟩
                  obtain ⟨z, hz, hzne⟩ := h3out
                  obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 3))
                  exact hzne c₂ ((huniq z hz).trans (huniq _ huv).symm)
                fin_cases c₁
                · exact (hc1_ne0 rfl).elim
                · obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 1))
                  have hc2 : c₂ = 2 := by
                    have := (huniq _ huv).trans (huniq _ hst1).symm
                    simpa using this
                  subst hc2; exact hst2
                · obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 2))
                  have hc2 : c₂ = 1 := by
                    have := (huniq _ huv).trans (huniq _ hst1.symm).symm
                    simpa using this
                  subst hc2; exact hst2.symm
                · exact (hc1_ne3 rfl).elim
              · have hnL1 : ¬ ℳ₁.Adj (.inl (leftEnd r₁)) (.inr (r₁, ⟨0, hk⟩, 0)) := by
                  simpa [usedChains] using hr
                have hnL2 : ¬ ℳ₂.Adj (.inl (leftEnd r₁)) (.inr (r₁, ⟨0, hk⟩, 0)) :=
                  fun h ↦ hnL1 ((hmemS r₁).mpr h)
                simp only [decide_eq_false hnL1, Bool.false_eq_true, ↓reduceIte] at hst1
                simp only [decide_eq_false hnL2, Bool.false_eq_true, ↓reduceIte] at hst2
                have hpm1 := Subgraph.isPerfectMatching_iff.mp hℳ₁
                have hpm2 := Subgraph.isPerfectMatching_iff.mp hℳ₂
                have h02_iff := hEq3 r₁ hr t₁
                rcases hst1 with ⟨h01, h23⟩ | ⟨h02, h13⟩
                · have hn02 : ¬ ℳ₁.Adj (.inr (r₁, t₁, 0)) (.inr (r₁, t₁, 2)) := fun h ↦ by
                    obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 0))
                    have := (huniq _ h01).trans (huniq _ h).symm
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
                    exact (by decide : (1 : Fin 4) ≠ 2) this.2.2
                  rcases hst2 with ⟨h01', h23'⟩ | ⟨h02', _⟩
                  · fin_cases c₁
                    · obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 0))
                      have hc2 : c₂ = 1 := by simpa using (huniq _ huv).trans (huniq _ h01).symm
                      subst hc2; exact h01'
                    · obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 1))
                      have hc2 : c₂ = 0 := by
                        simpa using (huniq _ huv).trans (huniq _ h01.symm).symm
                      subst hc2; exact h01'.symm
                    · obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 2))
                      have hc2 : c₂ = 3 := by simpa using (huniq _ huv).trans (huniq _ h23).symm
                      subst hc2; exact h23'
                    · obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 3))
                      have hc2 : c₂ = 2 := by
                        simpa using (huniq _ huv).trans (huniq _ h23.symm).symm
                      subst hc2; exact h23'.symm
                  · exact (hn02 (h02_iff.mpr h02')).elim
                · have h02' : ℳ₂.Adj (.inr (r₁, t₁, 0)) (.inr (r₁, t₁, 2)) := h02_iff.mp h02
                  rcases hst2 with ⟨h01', _⟩ | ⟨_, h13'⟩
                  · exfalso
                    obtain ⟨_, _, huniq⟩ := hpm2 (.inr (r₁, t₁, 0))
                    have := (huniq _ h01').trans (huniq _ h02').symm
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
                    exact (by decide : (1 : Fin 4) ≠ 2) this.2.2
                  · fin_cases c₁
                    · obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 0))
                      have hc2 : c₂ = 2 := by simpa using (huniq _ huv).trans (huniq _ h02).symm
                      subst hc2; exact h02'
                    · obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 1))
                      have hc2 : c₂ = 3 := by simpa using (huniq _ huv).trans (huniq _ h13).symm
                      subst hc2; exact h13'
                    · obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 2))
                      have hc2 : c₂ = 0 := by
                        simpa using (huniq _ huv).trans (huniq _ h02.symm).symm
                      subst hc2; exact h02'.symm
                    · obtain ⟨_, _, huniq⟩ := hpm1 (.inr (r₁, t₁, 3))
                      have hc2 : c₂ = 1 := by
                        simpa using (huniq _ huv).trans (huniq _ h13.symm).symm
                      subst hc2; exact h13'.symm
            · -- Junction `t₁.1 + 1 = t₂.1`
              have ht1 : t₁.1 + 1 < k := by have := t₂.2; omega
              have ht2_eq : t₂ = ⟨t₁.1 + 1, ht1⟩ := Fin.ext hstep.symm
              subst ht2_eq
              have hj1 := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₁ r₁).2.1 t₁ ht1
              have hj2 := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₂ r₁).2.1 t₁ ht1
              exact (decide_eq_decide.mp hj2).mpr ((hmemS r₁).mp ((decide_eq_decide.mp hj1).mp huv))
            · -- Reverse junction `t₂.1 + 1 = t₁.1`
              have ht2 : t₂.1 + 1 < k := by have := t₁.2; omega
              have ht1_eq : t₁ = ⟨t₂.1 + 1, ht2⟩ := Fin.ext hstep.symm
              subst ht1_eq
              have hj1 := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₁ r₁).2.1 t₂ ht2
              have hj2 := (threeRegGraph_chain_structure hk H leftEnd rightEnd hℳ₂ r₁).2.1 t₂ ht2
              exact ((decide_eq_decide.mp hj2).mpr
                ((hmemS r₁).mp ((decide_eq_decide.mp hj1).mp huv.symm))).symm
        have hpm1 := Subgraph.isPerfectMatching_iff.mp hℳ₁
        have hpm2 := Subgraph.isPerfectMatching_iff.mp hℳ₂
        ext x y
        · simp only [hℳ₁.2 x, hℳ₂.2 x]
        · constructor
          · exact hle x y
          · intro hxy
            obtain ⟨w, hw, _⟩ := hpm1 x
            obtain ⟨_, _, huniq⟩ := hpm2 x
            have hwy : y = w := (huniq y hxy).trans (huniq w (hle x w hw)).symm
            rwa [hwy]
      have hcard_le : Fintype.card nonzeroMatch ≤
          ∑ S : {S : Finset (Fin M) // S ≠ ∅},
            Fintype.card ((H.edgeFinset → Bool) × ({r : Fin M // r ∉ S.1} → Fin k → Bool)) := by
        simpa only [Fintype.card_sigma] using Fintype.card_le_of_injective enc henc_inj
      have hedge_le : H.edgeFinset.card ≤ 2 * V₁ := by
        have hhs := H.sum_degrees_eq_twice_card_edges
        have hsum : ∑ u : Fin V₁, H.degree u ≤ 3 * V₁ := by
          calc ∑ u : Fin V₁, H.degree u ≤ ∑ _u : Fin V₁, 3 :=
                Finset.sum_le_sum fun u _ ↦ hdeg u
            _ = 3 * V₁ := by simp [mul_comm]
        omega
      have hterm_le : ∀ S : {S : Finset (Fin M) // S ≠ ∅},
          Fintype.card ((H.edgeFinset → Bool) × ({r : Fin M // r ∉ S.1} → Fin k → Bool)) ≤
            2 ^ (2 * V₁) * 2 ^ (k * (M - 1)) := by
        intro ⟨S, hne⟩
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_coe, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
        have hcompl : Fintype.card {r : Fin M // r ∉ S} = M - S.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        have hScard : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        rw [hcompl]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hedge_le)
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left k (by omega)))
      have hS_count : Fintype.card {S : Finset (Fin M) // S ≠ ∅} ≤ 2 ^ M := by
        calc Fintype.card {S : Finset (Fin M) // S ≠ ∅}
            ≤ Fintype.card (Finset (Fin M)) := Fintype.card_subtype_le _
          _ = 2 ^ M := by rw [Fintype.card_finset, Fintype.card_fin]
      calc Fintype.card nonzeroMatch
          ≤ ∑ _S : {S : Finset (Fin M) // S ≠ ∅}, (2 ^ (2 * V₁) * 2 ^ (k * (M - 1))) :=
            hcard_le.trans (Finset.sum_le_sum fun S _ ↦ hterm_le S)
        _ = Fintype.card {S : Finset (Fin M) // S ≠ ∅} * (2 ^ (2 * V₁) * 2 ^ (k * (M - 1))) := by
            simp
        _ ≤ 2 ^ M * (2 ^ (2 * V₁) * 2 ^ (k * (M - 1))) :=
            Nat.mul_le_mul_right _ hS_count
        _ = 2 ^ (M + 2 * V₁ + k * (M - 1)) := by
            rw [← pow_add, ← pow_add, add_assoc]
        _ < 2 ^ (k * M) := by
            apply Nat.pow_lt_pow_right (by omega)
            have hkM : k * M = k + k * (M - 1) := by
              cases M with
              | zero => omega
              | succ m => simp [Nat.mul_succ, add_comm]
            omega
  -- 3. Combine `hsplit`, `hzero_card`, and `hnonzero_lt` via Euclidean division.
  rw [perfMatchCount_eq, Nat.card_eq_fintype_card, hsplit, hzero_card, mul_comm (perfMatchCount H),
    Nat.mul_add_div (Nat.two_pow_pos (k * M)), Nat.div_eq_of_lt hnonzero_lt, add_zero]

end DiamondChains

end Papers.arxiv_2108_12879

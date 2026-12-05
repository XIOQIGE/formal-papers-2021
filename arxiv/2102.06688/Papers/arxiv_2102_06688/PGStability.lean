module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "The chromatic number of a
   two families of generalized Kneser graphs related to finite generalized quadrangles and
   finite projective 3-spaces", arXiv:2102.06688, https://arxiv.org/abs/2102.06688. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06688.PGLineBounds

import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Stability and Erdős–Ko–Rado Classification for Chambers of `PG(3, q)`

This module establishes the Hilton–Milner-type stability theorem and largest-independent-set
classification for the opposition graph `pgOppGraph F V` on chambers of `PG(3, q)` from
Klaus Metsch (arXiv:2102.06688):
- `theorem_3_1_stabilityA3_ge_five`, `theorem_3_1_stabilityA3` (Theorem 3.1): every maximal
  independent set `X` is a point star `pgPointStar P`, a plane star `pgPlaneStar π`, or satisfies
  `|X| ≤ 9(q + 1)(5q^2 + 1)`.
- `corollary_3_7_stability` (Corollary 3.7): for `q ≥ 43`, every maximal independent set has
  cardinality `(q^2 + q + 1)(q + 1)^2` or at most `9(q + 1)(5q^2 + 1)`.
- `indepNum_pgOppGraph`: for `q ≥ 43`, the independence number of `pgOppGraph F V` is
  `(q^2 + q + 1)(q + 1)^2`.
- `theorem_1_1_a`, `theorem_1_1_b` (Theorem 1.1(a)–(b)): characterization of the largest
  independent sets and bound on all non-star maximal independent sets for `q ≥ 43`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_06688

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- For `q ≥ 43`, the stability bound `9(q + 1)(5q^2 + 1)` is strictly smaller than the size
`(q^2 + q + 1)(q + 1)^2` of a point or plane star. -/
theorem stability_bound_lt_star_card {q : ℕ} (hq : 43 ≤ q) :
    9 * (q + 1) * (5 * q ^ 2 + 1) < (q ^ 2 + q + 1) * (q + 1) ^ 2 := by
  zify
  have hq' : (43 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hnonneg : (0 : ℤ) ≤ (q : ℤ) ^ 2 * ((q : ℤ) - 43) :=
    mul_nonneg (sq_nonneg _) (by omega)
  have hdiff : ((q : ℤ) ^ 2 + q + 1) * (q + 1) ^ 2 - 9 * (q + 1) * (5 * q ^ 2 + 1) =
      (q + 1) * (q ^ 2 * (q - 43) + 2 * q - 8) := by ring
  nlinarith

/-- Stronger threshold form of Theorem 3.1: for `q ≥ 5`, every maximal independent set `X` of
chambers of `PG(3, q)` is either a point star, a plane star, or has at most
`9(q + 1)(5q^2 + 1)` elements. -/
theorem theorem_3_1_stabilityA3_ge_five (hV : Module.finrank F V = 4) (hq : 5 ≤ Nat.card F)
    {X : Set (PGChamber F V)} (hX : Maximal (pgOppGraph F V).IsIndepSet X) :
    (∃ P : Submodule F V, Module.finrank F P = 1 ∧ X = pgPointStar P) ∨
      (∃ π : Submodule F V, Module.finrank F π = 3 ∧ X = pgPlaneStar π) ∨
      X.ncard ≤ 9 * (Nat.card F + 1) * (5 * Nat.card F ^ 2 + 1) := by
  by_cases hskew : ∃ c₁ ∈ X, ∃ c₂ ∈ X, Disjoint c₁.line c₂.line
  · exact Or.inr (Or.inr (lemma_3_6 hV hq hX hskew))
  · push Not at hskew
    let L : Set (Submodule F V) := PGChamber.line '' X
    have hL_dim : ∀ l ∈ L, Module.finrank F l = 2 := by
      rintro _ ⟨c, _, rfl⟩; exact c.finrank_line
    have hL_pair : ∀ l₁ ∈ L, ∀ l₂ ∈ L, ¬ Disjoint l₁ l₂ := by
      rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩
      exact hskew c₁ hc₁ c₂ hc₂
    rcases exists_point_or_plane_of_pairwise_not_disjoint hV hL_dim hL_pair with
      ⟨P, hP, hPL⟩ | ⟨π, hπ, hπL⟩
    · have hsub : X ⊆ pgPointStar P := fun c hc ↦
        (mem_pgPointStar P c).mpr (hPL c.line ⟨c, hc, rfl⟩)
      exact Or.inl ⟨P, hP, Set.Subset.antisymm hsub (hX.2 (isIndepSet_pgPointStar hP) hsub)⟩
    · have hsub : X ⊆ pgPlaneStar π := fun c hc ↦
        (mem_pgPlaneStar π c).mpr (hπL c.line ⟨c, hc, rfl⟩)
      exact Or.inr (Or.inl ⟨π, hπ,
        Set.Subset.antisymm hsub (hX.2 (isIndepSet_pgPlaneStar hπ) hsub)⟩)

/-- Theorem 3.1: for `q ≥ 43`, every maximal independent set `X` of chambers of `PG(3, q)` is
either a point star `pgPointStar P`, a plane star `pgPlaneStar π`, or satisfies
`|X| ≤ 9(q + 1)(5q^2 + 1)`. -/
theorem theorem_3_1_stabilityA3 (hV : Module.finrank F V = 4) (hq : 43 ≤ Nat.card F)
    {X : Set (PGChamber F V)} (hX : Maximal (pgOppGraph F V).IsIndepSet X) :
    (∃ P : Submodule F V, Module.finrank F P = 1 ∧ X = pgPointStar P) ∨
      (∃ π : Submodule F V, Module.finrank F π = 3 ∧ X = pgPlaneStar π) ∨
      X.ncard ≤ 9 * (Nat.card F + 1) * (5 * Nat.card F ^ 2 + 1) :=
  theorem_3_1_stabilityA3_ge_five hV (by omega) hX

/-- Corollary 3.7: for `q ≥ 43`, every maximal independent set `X` of chambers of `PG(3, q)`
satisfies either `|X| = (q^2 + q + 1)(q + 1)^2` or `|X| ≤ 9(q + 1)(5q^2 + 1)`. -/
theorem corollary_3_7_stability (hV : Module.finrank F V = 4) (hq : 43 ≤ Nat.card F)
    {X : Set (PGChamber F V)} (hX : Maximal (pgOppGraph F V).IsIndepSet X) :
    X.ncard = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 ∨
      X.ncard ≤ 9 * (Nat.card F + 1) * (5 * Nat.card F ^ 2 + 1) := by
  rcases theorem_3_1_stabilityA3 hV hq hX with
    ⟨P, hP, rfl⟩ | ⟨π, hπ, rfl⟩ | hbound
  · exact Or.inl (ncard_pgPointStar hV hP)
  · exact Or.inl (ncard_pgPlaneStar hV hπ)
  · exact Or.inr hbound

/-- For `q ≥ 43`, every independent set `X` in `pgOppGraph F V` has cardinality at most
`(q^2 + q + 1)(q + 1)^2`. -/
theorem isIndepSet_ncard_le_star_card (hV : Module.finrank F V = 4) (hq : 43 ≤ Nat.card F)
    {X : Set (PGChamber F V)} (hX : (pgOppGraph F V).IsIndepSet X) :
    X.ncard ≤ (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨M, hXM, hM⟩ := Finite.exists_le_maximal hX
  have hle : X.ncard ≤ M.ncard := Set.ncard_le_ncard hXM (Set.toFinite _)
  rcases corollary_3_7_stability hV hq hM with heq | hbound
  · exact heq ▸ hle
  · exact hle.trans (hbound.trans (stability_bound_lt_star_card hq).le)

/-- For `q ≥ 43`, the independence number of the chamber opposition graph of `PG(3, q)` is
`(q^2 + q + 1)(q + 1)^2`. -/
theorem indepNum_pgOppGraph (hV : Module.finrank F V = 4) (hq : 43 ≤ Nat.card F) :
    (pgOppGraph F V).indepNum = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (pgOppGraph F V).exists_isNIndepSet_indepNum
    rw [← hs.2, ← Set.ncard_coe_finset s]
    exact isIndepSet_ncard_le_star_card hV hq hs.1
  · obtain ⟨P, _, hP⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (h := 1)
      (by rw [finrank_top, hV]; omega)
    let t : Finset (PGChamber F V) := (Set.toFinite (pgPointStar P)).toFinset
    have ht_coe : (t : Set (PGChamber F V)) = pgPointStar P := Set.Finite.coe_toFinset _
    have ht_indep : (pgOppGraph F V).IsIndepSet (t : Set (PGChamber F V)) :=
      ht_coe ▸ isIndepSet_pgPointStar hP
    have ht_card : t.card = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
      rw [← Set.ncard_coe_finset, ht_coe, ncard_pgPointStar hV hP]
    rw [← ht_card]
    exact ht_indep.card_le_indepNum

/-- Theorem 1.1(a): for `q ≥ 43`, the largest independent sets of `pgOppGraph F V` (those of
cardinality `(q^2 + q + 1)(q + 1)^2`) are precisely the point stars `pgPointStar P` and the plane
stars `pgPlaneStar π`. -/
theorem theorem_1_1_a (hV : Module.finrank F V = 4) (hq : 43 ≤ Nat.card F)
    (X : Set (PGChamber F V)) :
    ((pgOppGraph F V).IsIndepSet X ∧
      X.ncard = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2) ↔
    (∃ P : Submodule F V, Module.finrank F P = 1 ∧ X = pgPointStar P) ∨
      (∃ π : Submodule F V, Module.finrank F π = 3 ∧ X = pgPlaneStar π) := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  constructor
  · rintro ⟨hX, hcard⟩
    obtain ⟨M, hXM, hM⟩ := Finite.exists_le_maximal hX
    rcases theorem_3_1_stabilityA3 hV hq hM with
      ⟨P, hP, rfl⟩ | ⟨π, hπ, rfl⟩ | hbound
    · have hEq : X = pgPointStar P :=
        Set.eq_of_subset_of_ncard_le hXM (by rw [hcard, ncard_pgPointStar hV hP]) (Set.toFinite _)
      exact Or.inl ⟨P, hP, hEq⟩
    · have hEq : X = pgPlaneStar π :=
        Set.eq_of_subset_of_ncard_le hXM (by rw [hcard, ncard_pgPlaneStar hV hπ]) (Set.toFinite _)
      exact Or.inr ⟨π, hπ, hEq⟩
    · have hle : X.ncard ≤ M.ncard := Set.ncard_le_ncard hXM (Set.toFinite _)
      have hlt := stability_bound_lt_star_card hq
      omega
  · rintro (⟨P, hP, rfl⟩ | ⟨π, hπ, rfl⟩)
    · exact ⟨isIndepSet_pgPointStar hP, ncard_pgPointStar hV hP⟩
    · exact ⟨isIndepSet_pgPlaneStar hπ, ncard_pgPlaneStar hV hπ⟩

/-- Theorem 1.1(b): for `q ≥ 43`, every maximal independent set of `pgOppGraph F V` that is neither
a point star nor a plane star has at most `9(q + 1)(5q^2 + 1)` elements. -/
theorem theorem_1_1_b (hV : Module.finrank F V = 4) (hq : 43 ≤ Nat.card F)
    {X : Set (PGChamber F V)} (hX : Maximal (pgOppGraph F V).IsIndepSet X)
    (hNoPt : ∀ P : Submodule F V, Module.finrank F P = 1 → X ≠ pgPointStar P)
    (hNoPl : ∀ π : Submodule F V, Module.finrank F π = 3 → X ≠ pgPlaneStar π) :
    X.ncard ≤ 9 * (Nat.card F + 1) * (5 * Nat.card F ^ 2 + 1) := by
  rcases theorem_3_1_stabilityA3 hV hq hX with
    ⟨P, hP, heq⟩ | ⟨π, hπ, heq⟩ | hbound
  · exact False.elim (hNoPt P hP heq)
  · exact False.elim (hNoPl π hπ heq)
  · exact hbound

end Papers.arxiv_2102_06688

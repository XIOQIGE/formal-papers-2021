module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Francois, Hossein Nassajian
   Mojarrad, Duc Hiep Pham, Chun-Yen Shen, "On the two-parameter Erdős-Falconer distance
   problem over finite fields", arXiv:2101.10959v1, https://arxiv.org/abs/2101.10959v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FiniteFieldIncidence.IsoscelesTriples
public import Papers.arxiv_2101_10959.Defs

import PaperLib.Combinatorics.Additive.FiniteFieldIncidence.IsoscelesPillar
import Mathlib.Tactic.Positivity

/-!
# Prime-Field Planar Two-Parameter Erdős–Falconer Distance Set Bound

This module formalizes Section 3 of `arXiv:2101.10959v1` (`main.tex` lines 113–115 and 145–162):
the prime-field planar bipartite distance bound Lemma 3.1 and the prime-field two-parameter
distance bound Theorem 1.4, together with the Section 3 Cauchy–Schwarz counting chain, an
unconditional isotropic-line counterexample to the unrestricted isosceles-triple bound displayed
in `main.tex` line 155, and concrete joint witnesses over `ZMod 5` and active-regime `ZMod 257`.

All Section 3 intermediate inequalities, the proof-step counterexample, and the `ZMod 5` and
`ZMod 257` witnesses are proved under standard Lean axioms; Lemma 3.1 and Theorem 1.4 additionally
invoke the published prime-field nonzero-distance isosceles-triple theorem
`PaperLib.FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples`.

## Main declarations

- `Papers.arxiv_2101_10959.nonzeroDistPairs`,
  `Papers.arxiv_2101_10959.nonzeroDistQuadruples`,
  `Papers.arxiv_2101_10959.nonzeroBipartiteTriples`: nonzero-distance pair, quadruple, and
  bipartite isosceles triple sets on `Fin 2 → F`.
- `Papers.arxiv_2101_10959.card_nonzeroDistPairs_sq_le_card_euclidDistSet_mul_quadruples`,
  `Papers.arxiv_2101_10959.card_nonzeroDistQuadruples_le_card_mul_triples`,
  `Papers.arxiv_2101_10959.card_nonzeroBipartiteTriples_le_nonzeroIsoscelesTriples_union`,
  `Papers.arxiv_2101_10959.card_nonzeroDistPairs_ge`: Cauchy–Schwarz and zero-distance pair
  control bounds.
- `Papers.arxiv_2101_10959.exists_const_card_euclidDistSet_prime_planar_ge`,
  `Papers.arxiv_2101_10959.exists_const_card_euclidDistSet_zmod_planar_ge`: prime-field planar
  bipartite distance lower bound.
- `Papers.arxiv_2101_10959.exists_const_card_twoParamEuclidDistSet_prime_planar_ge`,
  `Papers.arxiv_2101_10959.exists_const_card_twoParamEuclidDistSet_zmod_planar_ge`: prime-field
  planar two-parameter distance lower bound.
- `Papers.arxiv_2101_10959.unrestrictedIsoscelesTriples`,
  `Papers.arxiv_2101_10959.not_exists_const_unrestrictedIsoscelesTriples_lemma_3_1_step`:
  isotropic-line counterexample to the unrestricted `T'` bound in the critical regime
  `p ^ (5 / 4) ≤ |Z| ≤ 2 * p ^ (5 / 4)`.
- `Papers.arxiv_2101_10959.witness_prime_planar_zmod5`,
  `Papers.arxiv_2101_10959.witness_prime_planar_zmod257`: concrete joint witnesses on `ZMod 5`
  and active-regime `ZMod 257`.

## Source correspondence

- `main.tex` lines 151–161 (counting chain in the proof of Lemma 3.1):
  `Papers.arxiv_2101_10959.nonzeroDistPairs`,
  `Papers.arxiv_2101_10959.nonzeroDistQuadruples`,
  `Papers.arxiv_2101_10959.nonzeroBipartiteTriples`,
  `Papers.arxiv_2101_10959.card_nonzeroDistPairs_sq_le_card_euclidDistSet_mul_quadruples`,
  `Papers.arxiv_2101_10959.card_nonzeroDistQuadruples_le_card_mul_triples`,
  `Papers.arxiv_2101_10959.card_nonzeroBipartiteTriples_le_nonzeroIsoscelesTriples_union`,
  `Papers.arxiv_2101_10959.card_nonzeroDistPairs_ge`.
- `main.tex` lines 147–162 (Lemma 3.1):
  `Papers.arxiv_2101_10959.exists_const_card_euclidDistSet_prime_planar_ge`,
  `Papers.arxiv_2101_10959.exists_const_card_euclidDistSet_zmod_planar_ge`.
- `main.tex` lines 113–115 and 146 (Theorem 1.4):
  `Papers.arxiv_2101_10959.exists_const_card_twoParamEuclidDistSet_prime_planar_ge`,
  `Papers.arxiv_2101_10959.exists_const_card_twoParamEuclidDistSet_zmod_planar_ge`.

## Formalization notes

- In `main.tex` lines 154–155 (`arXiv:2101.10959v1`), the intermediate triple count `T'` on
  `Z = X ∪ Y` is defined without excluding zero squared Euclidean distance, whereas the cited
  upper bound `|Z| ^ 3 / p + p ^ (2 / 3) * |Z| ^ (5 / 3) + p ^ (1 / 4) * |Z| ^ 2` holds only for
  nonzero-distance isosceles triples (`nonzeroIsoscelesTriples`). Over primes `p ≡ 1 (mod 4)`,
  parallel isotropic lines violate the unrestricted `T'` display even when
  `p ^ (5 / 4) ≤ |Z| ≤ 2 * p ^ (5 / 4)`
  (`not_exists_const_unrestrictedIsoscelesTriples_lemma_3_1_step`); restricting pairs, quadruples,
  and triples to nonzero squared distance via `card_nonzeroDistPairs_ge` leaves the statements of
  Lemma 3.1 and Theorem 1.4 intact (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2101_10959

open FiniteFieldIncidence
open scoped BigOperators

/-! ### 1. Nonzero-distance counting objects and Cauchy–Schwarz chain -/

/-- Nonzero squared Euclidean distance pairs `{(x, y) ∈ X × Y : ‖x - y‖ ≠ 0}` for planar point
sets `X, Y ⊆ Fin 2 → F`. -/
noncomputable def nonzeroDistPairs {F : Type*} [Ring F]
    (X Y : Finset (Fin 2 → F)) : Finset ((Fin 2 → F) × (Fin 2 → F)) :=
  @Finset.filter ((Fin 2 → F) × (Fin 2 → F))
    (fun pq ↦ euclidDistSq pq.1 pq.2 ≠ 0) (Classical.decPred _) (X ×ˢ Y)

theorem nonzeroDistPairs_def {F : Type*} [Ring F] (X Y : Finset (Fin 2 → F)) :
    nonzeroDistPairs X Y =
      @Finset.filter ((Fin 2 → F) × (Fin 2 → F))
        (fun pq ↦ euclidDistSq pq.1 pq.2 ≠ 0) (Classical.decPred _) (X ×ˢ Y) := by
  rfl

@[simp]
theorem mem_nonzeroDistPairs_iff {F : Type*} [Ring F]
    {X Y : Finset (Fin 2 → F)} {pq : (Fin 2 → F) × (Fin 2 → F)} :
    pq ∈ nonzeroDistPairs X Y ↔
      pq.1 ∈ X ∧ pq.2 ∈ Y ∧ euclidDistSq pq.1 pq.2 ≠ 0 := by
  rw [nonzeroDistPairs_def]
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Nonzero-distance equal-distance quadruples
`{((x, y), (x', y')) ∈ nonzeroDistPairs X Y × nonzeroDistPairs X Y : ‖x - y‖ = ‖x' - y'‖}`. -/
noncomputable def nonzeroDistQuadruples {F : Type*} [Ring F]
    (X Y : Finset (Fin 2 → F)) :
    Finset (((Fin 2 → F) × (Fin 2 → F)) × ((Fin 2 → F) × (Fin 2 → F))) :=
  @Finset.filter (((Fin 2 → F) × (Fin 2 → F)) × ((Fin 2 → F) × (Fin 2 → F)))
    (fun rs ↦ euclidDistSq rs.1.1 rs.1.2 = euclidDistSq rs.2.1 rs.2.2)
    (Classical.decPred _) (nonzeroDistPairs X Y ×ˢ nonzeroDistPairs X Y)

theorem nonzeroDistQuadruples_def {F : Type*} [Ring F] (X Y : Finset (Fin 2 → F)) :
    nonzeroDistQuadruples X Y =
      @Finset.filter (((Fin 2 → F) × (Fin 2 → F)) × ((Fin 2 → F) × (Fin 2 → F)))
        (fun rs ↦ euclidDistSq rs.1.1 rs.1.2 = euclidDistSq rs.2.1 rs.2.2)
        (Classical.decPred _) (nonzeroDistPairs X Y ×ˢ nonzeroDistPairs X Y) := by
  rfl

@[simp]
theorem mem_nonzeroDistQuadruples_iff {F : Type*} [Ring F]
    {X Y : Finset (Fin 2 → F)}
    {rs : ((Fin 2 → F) × (Fin 2 → F)) × ((Fin 2 → F) × (Fin 2 → F))} :
    rs ∈ nonzeroDistQuadruples X Y ↔
      rs.1 ∈ nonzeroDistPairs X Y ∧ rs.2 ∈ nonzeroDistPairs X Y ∧
        euclidDistSq rs.1.1 rs.1.2 = euclidDistSq rs.2.1 rs.2.2 := by
  rw [nonzeroDistQuadruples_def]
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Nonzero-distance bipartite isosceles triples
`{(x, y, y') ∈ X × Y × Y : ‖x - y‖ = ‖x - y'‖ ∧ ‖x - y‖ ≠ 0}`. -/
noncomputable def nonzeroBipartiteTriples {F : Type*} [Ring F]
    (X Y : Finset (Fin 2 → F)) :
    Finset ((Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F)) :=
  @Finset.filter ((Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F))
    (fun t ↦ euclidDistSq t.1 t.2.1 = euclidDistSq t.1 t.2.2 ∧ euclidDistSq t.1 t.2.1 ≠ 0)
    (Classical.decPred _) (X ×ˢ (Y ×ˢ Y))

theorem nonzeroBipartiteTriples_def {F : Type*} [Ring F] (X Y : Finset (Fin 2 → F)) :
    nonzeroBipartiteTriples X Y =
      @Finset.filter ((Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F))
        (fun t ↦ euclidDistSq t.1 t.2.1 = euclidDistSq t.1 t.2.2 ∧ euclidDistSq t.1 t.2.1 ≠ 0)
        (Classical.decPred _) (X ×ˢ (Y ×ˢ Y)) := by
  rfl

@[simp]
theorem mem_nonzeroBipartiteTriples_iff {F : Type*} [Ring F]
    {X Y : Finset (Fin 2 → F)}
    {t : (Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F)} :
    t ∈ nonzeroBipartiteTriples X Y ↔
      t.1 ∈ X ∧ t.2.1 ∈ Y ∧ t.2.2 ∈ Y ∧
        euclidDistSq t.1 t.2.1 = euclidDistSq t.1 t.2.2 ∧ euclidDistSq t.1 t.2.1 ≠ 0 := by
  rw [nonzeroBipartiteTriples_def]
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

private lemma planarDistSq_finTwoArrowEquiv {F : Type*} [Ring F] (x y : Fin 2 → F) :
    planarDistSq (finTwoArrowEquiv F x) (finTwoArrowEquiv F y) = euclidDistSq x y := by
  rw [euclidDistSq_apply, Fin.sum_univ_two]
  exact planarDistSq_apply (x 0) (x 1) (y 0) (y 1)

private lemma euclidDistSq_finTwoArrowEquiv_symm {F : Type*} [Ring F] (a b : F × F) :
    euclidDistSq ((finTwoArrowEquiv F).symm a) ((finTwoArrowEquiv F).symm b) =
      planarDistSq a b := by
  rw [← planarDistSq_finTwoArrowEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma card_filter_product_eq_sum {α β : Type*}
    (A : Finset α) (B : Finset β) (P : α → β → Prop) :
    let _ := Classical.decPred fun ab : α × β ↦ P ab.1 ab.2
    let _ := fun a ↦ Classical.decPred (P a)
    ((A ×ˢ B).filter fun ab ↦ P ab.1 ab.2).card = ∑ a ∈ A, (B.filter (P a)).card := by
  classical
  dsimp only
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
    (fun _ h ↦ (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have heq : (((A ×ˢ B).filter fun ab ↦ P ab.1 ab.2).filter fun ab ↦ ab.1 = a) =
      (B.filter (P a)).image fun b ↦ (a, b) := by
    ext ⟨x, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨⟨⟨_, hb⟩, hp⟩, hx⟩ ↦ ⟨b, ⟨hb, hx ▸ hp⟩, hx.symm, rfl⟩,
      fun ⟨b', ⟨hb, hp⟩, hx, hb'⟩ ↦
        ⟨⟨⟨hx ▸ ha, hb' ▸ hb⟩, by simpa [hx, hb'] using hp⟩, hx.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]

/-- Cauchy–Schwarz bound relating nonzero-distance pairs, distinct distances, and equal-distance
quadruples: `|nonzeroDistPairs X Y|^2 ≤ |euclidDistSet X Y| * |nonzeroDistQuadruples X Y|`. -/
theorem card_nonzeroDistPairs_sq_le_card_euclidDistSet_mul_quadruples {F : Type*} [Ring F]
    (X Y : Finset (Fin 2 → F)) :
    ((nonzeroDistPairs X Y).card : ℝ) ^ 2 ≤
      ((euclidDistSet X Y).card : ℝ) * ((nonzeroDistQuadruples X Y).card : ℝ) := by
  classical
  let P := nonzeroDistPairs X Y
  let D := euclidDistSet X Y
  let Q := nonzeroDistQuadruples X Y
  let ν : F → ℕ := fun t ↦ (P.filter fun pq ↦ euclidDistSq pq.1 pq.2 = t).card
  have hP_sum : P.card = ∑ t ∈ D, ν t :=
    Finset.card_eq_sum_card_fiberwise (s := P) (t := D) (f := fun pq ↦ euclidDistSq pq.1 pq.2)
      (fun pq hpq ↦ by
        rcases mem_nonzeroDistPairs_iff.mp hpq with ⟨hx, hy, _⟩
        exact mem_euclidDistSet_iff.mpr ⟨pq.1, hx, pq.2, hy, rfl⟩)
  have hQ_sum : Q.card = ∑ t ∈ D, ν t ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s := Q) (t := D)
      (f := fun rs ↦ euclidDistSq rs.1.1 rs.1.2) (fun rs hrs ↦ by
        rcases mem_nonzeroDistQuadruples_iff.mp hrs with ⟨h1, _, _⟩
        rcases mem_nonzeroDistPairs_iff.mp h1 with ⟨hx, hy, _⟩
        exact mem_euclidDistSet_iff.mpr ⟨rs.1.1, hx, rs.1.2, hy, rfl⟩)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfib :
        (Q.filter fun rs ↦ euclidDistSq rs.1.1 rs.1.2 = t) =
          (P.filter fun pq ↦ euclidDistSq pq.1 pq.2 = t) ×ˢ
            (P.filter fun pq ↦ euclidDistSq pq.1 pq.2 = t) := by
      ext ⟨pq₁, pq₂⟩
      simp only [Q, Finset.mem_filter, mem_nonzeroDistQuadruples_iff, Finset.mem_product]
      exact ⟨fun ⟨⟨h1, h2, heq⟩, ht1⟩ ↦ ⟨⟨h1, ht1⟩, ⟨h2, heq.symm.trans ht1⟩⟩,
        fun ⟨⟨h1, ht1⟩, ⟨h2, ht2⟩⟩ ↦ ⟨⟨h1, h2, ht1.trans ht2.symm⟩, ht1⟩⟩
    rw [hfib, Finset.card_product, sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ ↦ (1 : ℝ)) (fun t ↦ (ν t : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hP_real : ((P.card : ℕ) : ℝ) = ∑ t ∈ D, (ν t : ℝ) := by exact_mod_cast hP_sum
  have hQ_real : ((Q.card : ℕ) : ℝ) = ∑ t ∈ D, (ν t : ℝ) ^ 2 := by exact_mod_cast hQ_sum
  rw [← hP_real, ← hQ_real] at hcs
  exact hcs

/-- Cauchy–Schwarz bound relating nonzero-distance quadruples and bipartite isosceles triples:
`(nonzeroDistQuadruples X Y).card ≤ X.card * (nonzeroBipartiteTriples X Y).card`. -/
theorem card_nonzeroDistQuadruples_le_card_mul_triples {F : Type*} [Ring F]
    (X Y : Finset (Fin 2 → F)) :
    (nonzeroDistQuadruples X Y).card ≤ X.card * (nonzeroBipartiteTriples X Y).card := by
  classical
  let P := nonzeroDistPairs X Y
  let Q := nonzeroDistQuadruples X Y
  let T := nonzeroBipartiteTriples X Y
  let D₀ := (euclidDistSet X Y).filter (· ≠ 0)
  let m : (Fin 2 → F) → F → ℕ := fun x t ↦ (Y.filter fun y ↦ euclidDistSq x y = t).card
  have hQ_sum : Q.card = ∑ t ∈ D₀, (P.filter fun pq ↦ euclidDistSq pq.1 pq.2 = t).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s := Q) (t := D₀)
      (f := fun rs ↦ euclidDistSq rs.1.1 rs.1.2) (fun rs hrs ↦ by
        rcases mem_nonzeroDistQuadruples_iff.mp hrs with ⟨h1, _, _⟩
        rcases mem_nonzeroDistPairs_iff.mp h1 with ⟨hx, hy, hnz⟩
        exact Finset.mem_filter.mpr ⟨mem_euclidDistSet_iff.mpr ⟨rs.1.1, hx, rs.1.2, hy, rfl⟩, hnz⟩)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfib : (Q.filter fun rs ↦ euclidDistSq rs.1.1 rs.1.2 = t) =
        (P.filter fun pq ↦ euclidDistSq pq.1 pq.2 = t) ×ˢ
          (P.filter fun pq ↦ euclidDistSq pq.1 pq.2 = t) := by
      ext ⟨pq₁, pq₂⟩
      simp only [Q, Finset.mem_filter, mem_nonzeroDistQuadruples_iff, Finset.mem_product]
      exact ⟨fun ⟨⟨h1, h2, heq⟩, ht1⟩ ↦ ⟨⟨h1, ht1⟩, ⟨h2, heq.symm.trans ht1⟩⟩,
        fun ⟨⟨h1, ht1⟩, ⟨h2, ht2⟩⟩ ↦ ⟨⟨h1, h2, ht1.trans ht2.symm⟩, ht1⟩⟩
    rw [hfib, Finset.card_product, sq]
  have hP_fib : ∀ t ∈ D₀,
      (P.filter fun pq ↦ euclidDistSq pq.1 pq.2 = t).card = ∑ x ∈ X, m x t := by
    intro t ht
    have htnz : t ≠ 0 := (Finset.mem_filter.mp ht).2
    have heq : (P.filter fun pq ↦ euclidDistSq pq.1 pq.2 = t) =
        (X ×ˢ Y).filter fun pq ↦ euclidDistSq pq.1 pq.2 = t := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, mem_nonzeroDistPairs_iff, Finset.mem_product]
      exact ⟨fun ⟨⟨hx, hy, _⟩, hd⟩ ↦ ⟨⟨hx, hy⟩, hd⟩,
        fun ⟨⟨hx, hy⟩, hd⟩ ↦ ⟨⟨hx, hy, hd.symm ▸ htnz⟩, hd⟩⟩
    rw [heq]
    simpa only [Finset.filter_congr_decidable] using
      card_filter_product_eq_sum X Y (fun x y ↦ euclidDistSq x y = t)
  have hT_sum : T.card = ∑ t ∈ D₀, ∑ x ∈ X, m x t ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s := T) (t := D₀)
      (f := fun tr ↦ euclidDistSq tr.1 tr.2.1) (fun tr htr ↦ by
        rcases mem_nonzeroBipartiteTriples_iff.mp htr with ⟨hx, hy₁, _, _, hnz⟩
        exact Finset.mem_filter.mpr ⟨mem_euclidDistSet_iff.mpr ⟨tr.1, hx, tr.2.1, hy₁, rfl⟩, hnz⟩)]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htnz : t ≠ 0 := (Finset.mem_filter.mp ht).2
    have heq : (T.filter fun tr ↦ euclidDistSq tr.1 tr.2.1 = t) =
        (X ×ˢ (Y ×ˢ Y)).filter fun tr ↦
          euclidDistSq tr.1 tr.2.1 = t ∧ euclidDistSq tr.1 tr.2.2 = t := by
      ext ⟨x, y₁, y₂⟩
      simp only [T, Finset.mem_filter, mem_nonzeroBipartiteTriples_iff, Finset.mem_product]
      exact ⟨fun ⟨⟨hx, hy₁, hy₂, hiso, _⟩, hd⟩ ↦ ⟨⟨hx, hy₁, hy₂⟩, hd, hiso.symm.trans hd⟩,
        fun ⟨⟨hx, hy₁, hy₂⟩, hd₁, hd₂⟩ ↦
          ⟨⟨hx, hy₁, hy₂, hd₁.trans hd₂.symm, hd₁.symm ▸ htnz⟩, hd₁⟩⟩
    have hstep : ((X ×ˢ (Y ×ˢ Y)).filter fun tr ↦
        euclidDistSq tr.1 tr.2.1 = t ∧ euclidDistSq tr.1 tr.2.2 = t).card =
        ∑ x ∈ X, ((Y ×ˢ Y).filter fun yy ↦
          euclidDistSq x yy.1 = t ∧ euclidDistSq x yy.2 = t).card := by
      convert card_filter_product_eq_sum X (Y ×ˢ Y)
        (fun x yy ↦ euclidDistSq x yy.1 = t ∧ euclidDistSq x yy.2 = t)
    rw [heq, hstep]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hprod : ((Y ×ˢ Y).filter fun yy ↦ euclidDistSq x yy.1 = t ∧ euclidDistSq x yy.2 = t) =
        (Y.filter fun y ↦ euclidDistSq x y = t) ×ˢ (Y.filter fun y ↦ euclidDistSq x y = t) := by
      ext ⟨y₁, y₂⟩; simp [and_left_comm, and_assoc]
    rw [hprod, Finset.card_product, sq]
  rw [hQ_sum, hT_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [hP_fib t ht]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq X (fun _ ↦ (1 : ℝ)) (fun x ↦ (m x t : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact_mod_cast hcs

/-- Transporting `X ∪ Y` along `finTwoArrowEquiv F` to `Z_plane ⊆ F × F` embeds
`nonzeroBipartiteTriples X Y` into `nonzeroIsoscelesTriples Z_plane` with
`|Z_plane| ≤ |X| + |Y|`. -/
theorem card_nonzeroBipartiteTriples_le_nonzeroIsoscelesTriples_union {F : Type*} [Ring F]
    (X Y : Finset (Fin 2 → F)) :
    let _ := Classical.decEq (Fin 2 → F)
    let Z_plane : Finset (F × F) := (X ∪ Y).map (finTwoArrowEquiv F).toEmbedding
    (nonzeroBipartiteTriples X Y).card ≤ (nonzeroIsoscelesTriples Z_plane).card ∧
      Z_plane.card ≤ X.card + Y.card := by
  let _ := Classical.decEq (Fin 2 → F)
  intro _ Z_plane
  let e := finTwoArrowEquiv F
  let e3 := (e.prodCongr (e.prodCongr e)).toEmbedding
  refine ⟨?_, ?_⟩
  · have hsub : (nonzeroBipartiteTriples X Y).map e3 ⊆ nonzeroIsoscelesTriples Z_plane := by
      intro t' ht'
      rcases Finset.mem_map.mp ht' with ⟨⟨x, y₁, y₂⟩, ht, rfl⟩
      rcases mem_nonzeroBipartiteTriples_iff.mp ht with ⟨hx, hy₁, hy₂, hiso, hnz⟩
      have hxZ : e x ∈ Z_plane := Finset.mem_map_of_mem _ (Finset.mem_union_left Y hx)
      have hy₁Z : e y₁ ∈ Z_plane := Finset.mem_map_of_mem _ (Finset.mem_union_right X hy₁)
      have hy₂Z : e y₂ ∈ Z_plane := Finset.mem_map_of_mem _ (Finset.mem_union_right X hy₂)
      refine mem_nonzeroIsoscelesTriples_iff.mpr ⟨hxZ, hy₁Z, hy₂Z, ?_, ?_⟩
      · change planarDistSq (e x) (e y₁) = planarDistSq (e x) (e y₂)
        rw [planarDistSq_finTwoArrowEquiv, planarDistSq_finTwoArrowEquiv, hiso]
      · change planarDistSq (e x) (e y₁) ≠ 0
        rw [planarDistSq_finTwoArrowEquiv]
        exact hnz
    calc (nonzeroBipartiteTriples X Y).card
        = ((nonzeroBipartiteTriples X Y).map e3).card := (Finset.card_map _).symm
      _ ≤ (nonzeroIsoscelesTriples Z_plane).card := Finset.card_le_card hsub
  · exact (Finset.card_map _).trans_le (Finset.card_union_le X Y)

/-- Zero-distance pair control over any finite field `F`: at most `2 * |F| * |X|` pairs in
`X × Y` lie at zero Euclidean squared distance, so
`|X| * |Y| - 2 * |F| * |X| ≤ |nonzeroDistPairs X Y|`. -/
theorem card_nonzeroDistPairs_ge {F : Type*} [Field F] [Fintype F]
    (X Y : Finset (Fin 2 → F)) :
    (X.card : ℝ) * (Y.card : ℝ) - 2 * (Fintype.card F : ℝ) * (X.card : ℝ) ≤
      ((nonzeroDistPairs X Y).card : ℝ) := by
  classical
  let Z0 := (X ×ˢ Y).filter fun pq ↦ euclidDistSq pq.1 pq.2 = 0
  have hP_eq : nonzeroDistPairs X Y = (X ×ˢ Y).filter fun pq ↦ ¬ euclidDistSq pq.1 pq.2 = 0 := by
    ext pq; simp [mem_nonzeroDistPairs_iff, and_assoc]
  have hpart : Z0.card + (nonzeroDistPairs X Y).card = X.card * Y.card := by
    rw [hP_eq, Finset.card_filter_add_card_filter_not, Finset.card_product]
  have hZ0_le : Z0.card ≤ 2 * Fintype.card F * X.card := by
    have hZ0_sum : Z0.card = ∑ x ∈ X, (Y.filter fun y ↦ euclidDistSq x y = 0).card := by
      simpa only [Z0, Finset.filter_congr_decidable] using
        card_filter_product_eq_sum X Y (fun x y ↦ euclidDistSq x y = 0)
    rw [hZ0_sum]
    calc ∑ x ∈ X, (Y.filter fun y ↦ euclidDistSq x y = 0).card
        ≤ ∑ _x ∈ X, (2 * Fintype.card F) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          let e := finTwoArrowEquiv F
          let Y_plane := Y.map e.toEmbedding
          have hmap : (Y.filter fun y ↦ euclidDistSq x y = 0).map e.toEmbedding ⊆
              Y_plane.filter fun y' ↦ planarDistSq (e x) y' = 0 := by
            intro y' hy'
            rcases Finset.mem_map.mp hy' with ⟨y, hy, rfl⟩
            rcases Finset.mem_filter.mp hy with ⟨hyY, h0⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hyY, ?_⟩
            change planarDistSq (e x) (e y) = 0
            rw [planarDistSq_finTwoArrowEquiv, h0]
          calc (Y.filter fun y ↦ euclidDistSq x y = 0).card
              = ((Y.filter fun y ↦ euclidDistSq x y = 0).map e.toEmbedding).card :=
                (Finset.card_map _).symm
            _ ≤ (Y_plane.filter fun y' ↦ planarDistSq (e x) y' = 0).card :=
                Finset.card_le_card hmap
            _ ≤ 2 * Fintype.card F := card_filter_planarDistSq_eq_zero_le (e x) Y_plane
      _ = 2 * Fintype.card F * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpart_real :
      (Z0.card : ℝ) + ((nonzeroDistPairs X Y).card : ℝ) = (X.card : ℝ) * (Y.card : ℝ) := by
    exact_mod_cast hpart
  have hZ0_real : (Z0.card : ℝ) ≤ 2 * (Fintype.card F : ℝ) * (X.card : ℝ) := by
    exact_mod_cast hZ0_le
  linarith

/-! ### 2. Lemma 3.1: Prime-field planar bipartite distance bound -/

private lemma cubic_div_absorb {C p n z : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hn_ge : C * p ^ (5 / 4 : ℝ) ≤ n) (hz_nonneg : 0 ≤ z) (hz_le : z ≤ 2 * n) :
    z ^ 3 / p + p ^ (2 / 3 : ℝ) * z ^ (5 / 3 : ℝ) + p ^ (1 / 4 : ℝ) * z ^ 2 ≤
      (8 + 4 * (C ^ (4 / 3 : ℝ))⁻¹ + 4 * C⁻¹) * (n ^ 3 / p) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_ge
  have ht1 : z ^ 3 / p ≤ 8 * (n ^ 3 / p) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp]
    exact (pow_le_pow_left₀ hz_nonneg hz_le 3).trans_eq (by ring)
  have ht2 : p ^ (2 / 3 : ℝ) * z ^ (5 / 3 : ℝ) ≤ 4 * (C ^ (4 / 3 : ℝ))⁻¹ * (n ^ 3 / p) := by
    have h2_53 : (2 : ℝ) ^ (5 / 3 : ℝ) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (5 / 3 : ℝ) ≤ 2)).trans_eq
        (by norm_num)
    have hz53 : z ^ (5 / 3 : ℝ) ≤ 4 * n ^ (5 / 3 : ℝ) :=
      (Real.rpow_le_rpow hz_nonneg hz_le (by norm_num)).trans
        ((Real.mul_rpow (by norm_num) hn_pos.le).trans_le
          (mul_le_mul_of_nonneg_right h2_53 (by positivity)))
    have hrpow : C ^ (4 / 3 : ℝ) * p ^ (5 / 3 : ℝ) ≤ n ^ (4 / 3 : ℝ) := by
      calc C ^ (4 / 3 : ℝ) * p ^ (5 / 3 : ℝ)
          = (C * p ^ (5 / 4 : ℝ)) ^ (4 / 3 : ℝ) := by
            rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hp.le]; norm_num
        _ ≤ n ^ (4 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hn_ge (by norm_num)
    have hp53 : p ^ (5 / 3 : ℝ) ≤ (C ^ (4 / 3 : ℝ))⁻¹ * n ^ (4 / 3 : ℝ) := by
      have hc_pos : 0 < C ^ (4 / 3 : ℝ) := by positivity
      calc p ^ (5 / 3 : ℝ) = (C ^ (4 / 3 : ℝ))⁻¹ * (C ^ (4 / 3 : ℝ) * p ^ (5 / 3 : ℝ)) := by
            field_simp [hc_pos.ne']
        _ ≤ (C ^ (4 / 3 : ℝ))⁻¹ * n ^ (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
    have hp_split : p * p ^ (2 / 3 : ℝ) = p ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' hp.le (by norm_num)]; norm_num
    have hn_split : n ^ (4 / 3 : ℝ) * n ^ (5 / 3 : ℝ) = n ^ 3 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [← mul_div_assoc, le_div_iff₀ hp]
    calc p ^ (2 / 3 : ℝ) * z ^ (5 / 3 : ℝ) * p
        ≤ p ^ (2 / 3 : ℝ) * (4 * n ^ (5 / 3 : ℝ)) * p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz53 (by positivity)) hp.le
      _ = 4 * (p ^ (5 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) := by rw [← hp_split]; ring
      _ ≤ 4 * ((C ^ (4 / 3 : ℝ))⁻¹ * n ^ (4 / 3 : ℝ) * n ^ (5 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp53 (by positivity)) (by norm_num)
      _ = 4 * (C ^ (4 / 3 : ℝ))⁻¹ * n ^ 3 := by rw [mul_assoc _ (n ^ (4 / 3 : ℝ)), hn_split]; ring
  have ht3 : p ^ (1 / 4 : ℝ) * z ^ 2 ≤ 4 * C⁻¹ * (n ^ 3 / p) := by
    have hz2 : z ^ 2 ≤ 4 * n ^ 2 := (pow_le_pow_left₀ hz_nonneg hz_le 2).trans_eq (by ring)
    have hp_split : p * p ^ (1 / 4 : ℝ) = p ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_one_add' hp.le (by norm_num)]; norm_num
    have hp54 : p ^ (5 / 4 : ℝ) ≤ C⁻¹ * n := by
      calc p ^ (5 / 4 : ℝ) = C⁻¹ * (C * p ^ (5 / 4 : ℝ)) := by field_simp [hC.ne']
        _ ≤ C⁻¹ * n := mul_le_mul_of_nonneg_left hn_ge (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hp]
    calc p ^ (1 / 4 : ℝ) * z ^ 2 * p
        ≤ p ^ (1 / 4 : ℝ) * (4 * n ^ 2) * p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz2 (by positivity)) hp.le
      _ = 4 * (p ^ (5 / 4 : ℝ) * n ^ 2) := by rw [← hp_split]; ring
      _ ≤ 4 * ((C⁻¹ * n) * n ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp54 (by positivity)) (by norm_num)
      _ = 4 * C⁻¹ * n ^ 3 := by ring
  linarith

/-- For every `C > 0`, there exists `c > 0` such that for every finite field `F` of prime
cardinality `p = |F|` and all planar subsets `X, Y ⊆ Fin 2 → F` with `C * p ^ (5 / 4) ≤ |X|` and
`C * p ^ (5 / 4) ≤ |Y|`, the Euclidean distance set satisfies `c * p ≤ |euclidDistSet X Y|`. -/
theorem exists_const_card_euclidDistSet_prime_planar_ge.{u} {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {F : Type u} [Field F] [Fintype F],
        Nat.Prime (Fintype.card F) →
          ∀ (X Y : Finset (Fin 2 → F)),
            C * (Fintype.card F : ℝ) ^ (5 / 4 : ℝ) ≤ (X.card : ℝ) →
            C * (Fintype.card F : ℝ) ^ (5 / 4 : ℝ) ≤ (Y.card : ℝ) →
              c * (Fintype.card F : ℝ) ≤ ((euclidDistSet X Y).card : ℝ) := by
  obtain ⟨C_iso, hC_iso, hmpprs⟩ :=
    PaperLib.FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples.{u}
  let K : ℝ := C_iso * (8 + 4 * (C ^ (4 / 3 : ℝ))⁻¹ + 4 * C⁻¹)
  have hK : 0 < K := by positivity
  let c : ℝ := min (1 / (4 * K)) ((C / 4) ^ 4)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, fun {F} _ _ hp X Y hX hY ↦ ?_⟩
  let _ := Classical.decEq (Fin 2 → F)
  set p : ℝ := (Fintype.card F : ℝ)
  have hp_pos : 0 < p := Nat.cast_pos.mpr hp.pos
  let N : ℕ := min X.card Y.card
  let n : ℝ := (N : ℝ)
  have hn_ge : C * p ^ (5 / 4 : ℝ) ≤ n := by
    change C * p ^ (5 / 4 : ℝ) ≤ ((min X.card Y.card : ℕ) : ℝ)
    rw [Nat.cast_min]
    exact le_min hX hY
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_ge
  rcases Finset.exists_subset_card_eq (Nat.min_le_left X.card Y.card) with ⟨X', hX'sub, hX'card⟩
  rcases Finset.exists_subset_card_eq (Nat.min_le_right X.card Y.card) with ⟨Y', hY'sub, hY'card⟩
  by_cases hlarge : 4 ≤ C * p ^ (1 / 4 : ℝ)
  · let Z_plane : Finset (F × F) := (X' ∪ Y').map (finTwoArrowEquiv F).toEmbedding
    have hunion := card_nonzeroBipartiteTriples_le_nonzeroIsoscelesTriples_union X' Y'
    dsimp only at hunion
    have hz_le : (Z_plane.card : ℝ) ≤ 2 * n := by
      have hz_nat : Z_plane.card ≤ 2 * N :=
        hunion.2.trans_eq (by rw [hX'card, hY'card, two_mul])
      exact (Nat.cast_le.mpr hz_nat).trans_eq (by push_cast; rfl)
    have hT_le : ((nonzeroBipartiteTriples X' Y').card : ℝ) ≤ K * (n ^ 3 / p) := by
      have hsum := cubic_div_absorb hC hp_pos hn_ge (Nat.cast_nonneg _) hz_le
      have hiso_le : ((nonzeroIsoscelesTriples Z_plane).card : ℝ) ≤ K * (n ^ 3 / p) :=
        (hmpprs F hp Z_plane).trans
          ((mul_le_mul_of_nonneg_left hsum hC_iso.le).trans_eq (by ring))
      exact (Nat.cast_le.mpr hunion.1).trans hiso_le
    have hQ_le : ((nonzeroDistQuadruples X' Y').card : ℝ) ≤ K * (n ^ 4 / p) := by
      have hQT : ((nonzeroDistQuadruples X' Y').card : ℝ) ≤
          n * ((nonzeroBipartiteTriples X' Y').card : ℝ) := by
        have hnat := card_nonzeroDistQuadruples_le_card_mul_triples X' Y'
        rw [hX'card] at hnat
        exact (Nat.cast_le.mpr hnat).trans_eq (Nat.cast_mul N _)
      calc ((nonzeroDistQuadruples X' Y').card : ℝ)
          ≤ n * ((nonzeroBipartiteTriples X' Y').card : ℝ) := hQT
        _ ≤ n * (K * (n ^ 3 / p)) := mul_le_mul_of_nonneg_left hT_le hn_pos.le
        _ = K * (n ^ 4 / p) := by ring
    have h4p_le_n : 4 * p ≤ n := by
      have hp_split : p ^ (1 / 4 : ℝ) * p = p ^ (5 / 4 : ℝ) := by
        rw [mul_comm, ← Real.rpow_one_add' hp_pos.le (by norm_num)]; norm_num
      calc 4 * p ≤ (C * p ^ (1 / 4 : ℝ)) * p := mul_le_mul_of_nonneg_right hlarge hp_pos.le
        _ = C * p ^ (5 / 4 : ℝ) := by rw [mul_assoc, hp_split]
        _ ≤ n := hn_ge
    have hP_ge : (1 / 2 : ℝ) * n ^ 2 ≤ ((nonzeroDistPairs X' Y').card : ℝ) := by
      have hpairs := card_nonzeroDistPairs_ge X' Y'
      rw [hX'card, hY'card] at hpairs
      have h2pn : 2 * p * n ≤ (1 / 2 : ℝ) * n ^ 2 := by nlinarith
      linarith
    have hP_sq_ge : (1 / 4 : ℝ) * n ^ 4 ≤ ((nonzeroDistPairs X' Y').card : ℝ) ^ 2 := by
      calc (1 / 4 : ℝ) * n ^ 4 = ((1 / 2 : ℝ) * n ^ 2) ^ 2 := by ring
        _ ≤ ((nonzeroDistPairs X' Y').card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hP_ge 2
    let D' : ℝ := ((euclidDistSet X' Y').card : ℝ)
    have hchain : (1 / 4 : ℝ) * n ^ 4 ≤ D' * (K * (n ^ 4 / p)) :=
      hP_sq_ge.trans ((card_nonzeroDistPairs_sq_le_card_euclidDistSet_mul_quadruples X' Y').trans
        (mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg _)))
    have hmul_p : ((1 / 4 : ℝ) * p) * n ^ 4 ≤ (D' * K) * n ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_right hchain hp_pos.le
      have h2 : D' * (K * (n ^ 4 / p)) * p = (D' * K) * n ^ 4 := by field_simp [hp_pos.ne']
      linarith
    have hp_le_DK : (1 / 4 : ℝ) * p ≤ D' * K :=
      le_of_mul_le_mul_right hmul_p (pow_pos hn_pos 4)
    have hD'_ge : (1 / (4 * K)) * p ≤ D' := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < 4 * K)]
      linarith
    have hD_mono : D' ≤ ((euclidDistSet X Y).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (euclidDistSet_mono hX'sub hY'sub))
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp_pos.le).trans (hD'_ge.trans hD_mono)
  · push Not at hlarge
    have hC4_p : C ^ 4 * p ≤ 256 := by
      have hpow : (C * p ^ (1 / 4 : ℝ)) ^ 4 ≤ (4 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hlarge.le 4
      have hp4 : (p ^ (1 / 4 : ℝ)) ^ 4 = p := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hp_pos.le]; norm_num
      rw [mul_pow, hp4] at hpow
      linarith
    have hX_ne : X.Nonempty := Finset.card_pos.mp
      (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hX))
    have hY_ne : Y.Nonempty := Finset.card_pos.mp
      (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hY))
    have h1_le : (1 : ℝ) ≤ ((euclidDistSet X Y).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (euclidDistSet_nonempty hX_ne hY_ne)
    calc c * p ≤ (C / 4) ^ 4 * p := mul_le_mul_of_nonneg_right (min_le_right _ _) hp_pos.le
      _ = C ^ 4 * p / 256 := by ring
      _ ≤ 1 := by linarith
      _ ≤ ((euclidDistSet X Y).card : ℝ) := h1_le

/-- Specialization of `exists_const_card_euclidDistSet_prime_planar_ge` to prime fields `ZMod p`. -/
theorem exists_const_card_euclidDistSet_zmod_planar_ge {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (X Y : Finset (Fin 2 → ZMod p)),
        C * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (X.card : ℝ) →
        C * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (Y.card : ℝ) →
          c * (p : ℝ) ≤ ((euclidDistSet X Y).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_const_card_euclidDistSet_prime_planar_ge.{0} hC
  refine ⟨c, hc, fun p _ X Y hX hY ↦ ?_⟩
  have hp : Nat.Prime (Fintype.card (ZMod p)) := by rw [ZMod.card p]; exact Fact.out
  simpa only [ZMod.card p] using
    hbound hp X Y (by simpa [ZMod.card p] using hX) (by simpa [ZMod.card p] using hY)

/-! ### 3. Prime-field planar two-parameter distance bound -/

/-- For every `C > 0`, there exists `c > 0` such that for every finite field `F` of prime
cardinality `p = |F|` and every point set `E ⊆ (Fin 2 → F) × (Fin 2 → F)` with
`C * p ^ (13 / 4) ≤ |E|`, the two-parameter Euclidean distance set satisfies
`c * p ^ 2 ≤ |twoParamEuclidDistSet E|`. -/
theorem exists_const_card_twoParamEuclidDistSet_prime_planar_ge.{u} {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {F : Type u} [Field F] [Fintype F],
        Nat.Prime (Fintype.card F) →
          ∀ (E : Finset ((Fin 2 → F) × (Fin 2 → F))),
            C * (Fintype.card F : ℝ) ^ (13 / 4 : ℝ) ≤ (E.card : ℝ) →
              c * (Fintype.card F : ℝ) ^ 2 ≤ ((twoParamEuclidDistSet E).card : ℝ) := by
  obtain ⟨c₁, hc₁, hlmm2⟩ := exists_const_card_euclidDistSet_prime_planar_ge.{u} (half_pos hC)
  refine ⟨c₁ ^ 2, by positivity, fun {F} _ _ hp E hE ↦ ?_⟩
  set p : ℝ := (Fintype.card F : ℝ)
  have hp_pos : 0 < p := Nat.cast_pos.mpr hp.pos
  have hp_split : p ^ (13 / 4 : ℝ) = p ^ 2 * p ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_natCast p 2, ← Real.rpow_add hp_pos]; norm_num
  have hE' : C * p ^ 2 * p ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) := by
    calc C * p ^ 2 * p ^ (5 / 4 : ℝ) = C * p ^ (13 / 4 : ℝ) := by rw [mul_assoc, hp_split]
      _ ≤ (E.card : ℝ) := hE
  let τ : ℝ := (C / 2) * p ^ (5 / 4 : ℝ)
  let Y : Finset (Fin 2 → F) := heavySndSlices E τ
  have hY_card : τ ≤ (Y.card : ℝ) := card_heavySndSlices_ge hC.le (by positivity) hE'
  have hYY : c₁ * p ≤ ((euclidDistSet Y Y).card : ℝ) := hlmm2 hp Y Y hY_card hY_card
  have hslice :
      ∀ z ∈ Y, ∀ t ∈ Y, c₁ * p ≤ ((euclidDistSet (sndSlice E z) (sndSlice E t)).card : ℝ) :=
    fun z hz t ht ↦
      hlmm2 hp (sndSlice E z) (sndSlice E t)
        (mem_heavySndSlices_iff.mp hz).le (mem_heavySndSlices_iff.mp ht).le
  calc c₁ ^ 2 * p ^ 2 = (c₁ * p) * (c₁ * p) := by ring
    _ ≤ (c₁ * p) * ((euclidDistSet Y Y).card : ℝ) :=
        mul_le_mul_of_nonneg_left hYY (by positivity)
    _ ≤ ((twoParamEuclidDistSet E).card : ℝ) :=
        card_twoParamEuclidDistSet_ge_mul_of_sndSlice_bound hslice

/-- Specialization of `exists_const_card_twoParamEuclidDistSet_prime_planar_ge` to prime fields
`ZMod p`. -/
theorem exists_const_card_twoParamEuclidDistSet_zmod_planar_ge {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))),
        C * (p : ℝ) ^ (13 / 4 : ℝ) ≤ (E.card : ℝ) →
          c * (p : ℝ) ^ 2 ≤ ((twoParamEuclidDistSet E).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_const_card_twoParamEuclidDistSet_prime_planar_ge.{0} hC
  refine ⟨c, hc, fun p _ E hE ↦ ?_⟩
  have hp : Nat.Prime (Fintype.card (ZMod p)) := by rw [ZMod.card p]; exact Fact.out
  simpa only [ZMod.card p] using hbound hp E (by simpa [ZMod.card p] using hE)

/-! ### 4. Isotropic-line counterexample for unrestricted planar isosceles triples -/

/-- Unrestricted planar isosceles triple set
`{(a, b, c) ∈ Z × Z × Z : ‖a - b‖ = ‖a - c‖}` for `Z ⊆ Fin 2 → F` (including zero-distance
triples). -/
noncomputable def unrestrictedIsoscelesTriples {F : Type*} [Ring F]
    (Z : Finset (Fin 2 → F)) : Finset ((Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F)) :=
  @Finset.filter ((Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F))
    (fun t ↦ euclidDistSq t.1 t.2.1 = euclidDistSq t.1 t.2.2)
    (Classical.decPred _) (Z ×ˢ (Z ×ˢ Z))

theorem unrestrictedIsoscelesTriples_def {F : Type*} [Ring F] (Z : Finset (Fin 2 → F)) :
    unrestrictedIsoscelesTriples Z =
      @Finset.filter ((Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F))
        (fun t ↦ euclidDistSq t.1 t.2.1 = euclidDistSq t.1 t.2.2)
        (Classical.decPred _) (Z ×ˢ (Z ×ˢ Z)) := by
  rfl

@[simp]
theorem mem_unrestrictedIsoscelesTriples_iff {F : Type*} [Ring F]
    {Z : Finset (Fin 2 → F)} {t : (Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F)} :
    t ∈ unrestrictedIsoscelesTriples Z ↔
      t.1 ∈ Z ∧ t.2.1 ∈ Z ∧ t.2.2 ∈ Z ∧
        euclidDistSq t.1 t.2.1 = euclidDistSq t.1 t.2.2 := by
  rw [unrestrictedIsoscelesTriples_def]
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

private lemma card_unrestrictedIsoscelesTriples_map_symm {F : Type*} [Ring F]
    (Z_plane : Finset (F × F)) :
    (unrestrictedIsoscelesTriples (Z_plane.map (finTwoArrowEquiv F).symm.toEmbedding)).card =
      (isoscelesTriples Z_plane).card := by
  let e := (finTwoArrowEquiv F).symm
  let e3 := e.prodCongr (e.prodCongr e)
  refine (Finset.card_equiv e3 fun t ↦ ?_).symm
  rw [mem_isoscelesTriples_iff, mem_unrestrictedIsoscelesTriples_iff]
  simp only [e3, e, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Finset.mem_map_equiv,
    Equiv.symm_symm, Equiv.apply_symm_apply, euclidDistSq_finTwoArrowEquiv_symm]

/-- Isotropic-line blowup under standard Lean axioms: no positive constant `C` can bound
`unrestrictedIsoscelesTriples Z` across primes `p` by
`C * (|Z| ^ 3 / p + p ^ (2 / 3) * |Z| ^ (5 / 3) + p ^ (1 / 4) * |Z| ^ 2)`, even when `Z` is
restricted to the cardinality window `p ^ (5 / 4) ≤ |Z| ≤ 2 * p ^ (5 / 4)`. -/
theorem not_exists_const_unrestrictedIsoscelesTriples_lemma_3_1_step :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ), Nat.Prime p →
        ∀ (Z : Finset (Fin 2 → ZMod p)),
          (p : ℝ) ^ (5 / 4 : ℝ) ≤ (Z.card : ℝ) →
          (Z.card : ℝ) ≤ 2 * (p : ℝ) ^ (5 / 4 : ℝ) →
            ((unrestrictedIsoscelesTriples Z).card : ℝ) ≤
              C * ((Z.card : ℝ) ^ 3 / (p : ℝ) +
                (p : ℝ) ^ (2 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) +
                (p : ℝ) ^ (1 / 4 : ℝ) * (Z.card : ℝ) ^ 2) := by
  rintro ⟨C, hC, hbound⟩
  let N : ℕ := ⌈(16 * C) ^ 2⌉₊
  rcases exists_prime_gt_and_isSquare_neg_one N with ⟨p, hpN, hp, ⟨i, hi⟩⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let u : ℝ := (p : ℝ) ^ (1 / 12 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hp_pos _
  have hu1 : 1 ≤ u := Real.one_le_rpow hp1 (by norm_num)
  have hu12 : u ^ 12 = (p : ℝ) := by
    rw [← Real.rpow_natCast u 12, ← Real.rpow_mul hp_pos.le]; norm_num
  have hu3 : (p : ℝ) ^ (1 / 4 : ℝ) = u ^ 3 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hp_pos.le]; norm_num
  have hu15 : (p : ℝ) ^ (5 / 4 : ℝ) = u ^ 15 := by
    rw [← Real.rpow_natCast u 15, ← Real.rpow_mul hp_pos.le]; norm_num
  set k : ℕ := ⌈(p : ℝ) ^ (1 / 4 : ℝ)⌉₊ with hk_def
  have hk_le_p : k ≤ p := Nat.ceil_le.mpr
    ((Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)).trans_eq (Real.rpow_one _))
  have hk_lo : u ^ 3 ≤ (k : ℝ) := by rw [← hu3, hk_def]; exact Nat.le_ceil _
  have hk_hi : (k : ℝ) ≤ 2 * u ^ 3 := by
    have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ))).le
    have h1_le_u3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
    linarith [hlt, hu3, h1_le_u3]
  rcases Finset.exists_subset_card_eq (s := (Finset.univ : Finset (ZMod p)))
      (by simpa [ZMod.card] using hk_le_p) with ⟨B, _, hB_card⟩
  let Z_plane : Finset (ZMod p × ZMod p) := isotropicLineUnion i B
  let Z : Finset (Fin 2 → ZMod p) := Z_plane.map (finTwoArrowEquiv (ZMod p)).symm.toEmbedding
  have hZ_card : (Z.card : ℝ) = (k : ℝ) * u ^ 12 := by
    rw [Finset.card_map, card_isotropicLineUnion, hB_card, ZMod.card, Nat.cast_mul, hu12]
  have hZ_lo : (p : ℝ) ^ (5 / 4 : ℝ) ≤ (Z.card : ℝ) := by
    rw [hu15, hZ_card]
    exact (show u ^ 15 = u ^ 3 * u ^ 12 by ring).trans_le
      (mul_le_mul_of_nonneg_right hk_lo (by positivity))
  have hZ_hi : (Z.card : ℝ) ≤ 2 * (p : ℝ) ^ (5 / 4 : ℝ) := by
    rw [hu15, hZ_card]
    exact (mul_le_mul_of_nonneg_right hk_hi (by positivity)).trans_eq (by ring)
  have h_iso_lo : u ^ 39 ≤ ((unrestrictedIsoscelesTriples Z).card : ℝ) := by
    rw [card_unrestrictedIsoscelesTriples_map_symm]
    have hge := card_isoscelesTriples_isotropicLineUnion_ge hi.symm B
    rw [hB_card, ZMod.card] at hge
    have hge_real : (k : ℝ) * (p : ℝ) ^ 3 ≤ ((isoscelesTriples Z_plane).card : ℝ) := by
      exact_mod_cast hge
    rw [← hu12] at hge_real
    exact ((show u ^ 39 = u ^ 3 * (u ^ 12) ^ 3 by ring).trans_le
      (mul_le_mul_of_nonneg_right hk_lo (by positivity))).trans hge_real
  have habsorb := cubic_div_absorb (C := 1) (p := (p : ℝ)) (n := (p : ℝ) ^ (5 / 4 : ℝ))
    (z := (Z.card : ℝ)) zero_lt_one hp_pos (by rw [one_mul]) (Nat.cast_nonneg _) hZ_hi
  have hrhs_u : (8 + 4 * ((1 : ℝ) ^ (4 / 3 : ℝ))⁻¹ + 4 * (1 : ℝ)⁻¹) *
      (((p : ℝ) ^ (5 / 4 : ℝ)) ^ 3 / (p : ℝ)) = 16 * u ^ 33 := by
    rw [Real.one_rpow, inv_one, mul_one, hu15, ← hu12]
    field_simp [pow_ne_zero 12 hu_pos.ne']
    ring
  rw [hrhs_u] at habsorb
  have h_iso_hi : ((unrestrictedIsoscelesTriples Z).card : ℝ) ≤ 16 * C * u ^ 33 :=
    (hbound p hp Z hZ_lo hZ_hi).trans
      ((mul_le_mul_of_nonneg_left habsorb hC.le).trans_eq (by ring))
  have hu6_le : u ^ 6 ≤ 16 * C := by
    have hmul : u ^ 6 * u ^ 33 ≤ (16 * C) * u ^ 33 :=
      (show u ^ 6 * u ^ 33 = u ^ 39 by ring).trans_le (h_iso_lo.trans (by linarith))
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hp_le : (p : ℝ) ≤ (16 * C) ^ 2 := by
    calc (p : ℝ) = (u ^ 6) ^ 2 := by rw [← hu12]; ring
      _ ≤ (16 * C) ^ 2 := pow_le_pow_left₀ (by positivity) hu6_le 2
  have hp_gt : (16 * C) ^ 2 < (p : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hpN)
  linarith

/-! ### 5. Concrete joint witnesses over `ZMod 5` and active-regime `ZMod 257` -/

/-- Concrete joint witness on `ZMod 5` under standard Lean axioms: a proper subset
`S₀ ⊂ Fin 2 → ZMod 5` of cardinality `10 < 25` and a proper subset
`E₀ = Finset.univ ×ˢ S₀ ⊂ (Fin 2 → ZMod 5) × (Fin 2 → ZMod 5)` of cardinality `250 < 625` jointly
satisfy the prime-cardinality and `p ^ (5 / 4)` / `p ^ (13 / 4)` size thresholds at unit constant
`C = 1`, with nonempty `nonzeroDistPairs S₀ S₀`, `4 ≤ |euclidDistSet S₀ S₀|`, and
`20 ≤ |twoParamEuclidDistSet E₀|`. -/
theorem witness_prime_planar_zmod5 :
    let S₀ : Finset (Fin 2 → ZMod 5) :=
      ((Finset.univ : Finset (ZMod 5)) ×ˢ ({0, 1} : Finset (ZMod 5))).map
        (finTwoArrowEquiv (ZMod 5)).symm.toEmbedding
    let E₀ : Finset ((Fin 2 → ZMod 5) × (Fin 2 → ZMod 5)) :=
      (Finset.univ : Finset (Fin 2 → ZMod 5)) ×ˢ S₀
    Nat.Prime (Fintype.card (ZMod 5)) ∧
      S₀.card = 10 ∧
      E₀.card = 250 ∧
      1 * (Fintype.card (ZMod 5) : ℝ) ^ (5 / 4 : ℝ) ≤ (S₀.card : ℝ) ∧
      1 * (Fintype.card (ZMod 5) : ℝ) ^ (13 / 4 : ℝ) ≤ (E₀.card : ℝ) ∧
      (nonzeroDistPairs S₀ S₀).Nonempty ∧
      4 ≤ (euclidDistSet S₀ S₀).card ∧
      20 ≤ (twoParamEuclidDistSet E₀).card := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro S₀ E₀
  have hcard5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hS₀_card : S₀.card = 10 := by
    simp [S₀, Finset.card_map, Finset.card_product, ZMod.card 5]
  have hE₀_card : E₀.card = 250 := by
    simp [E₀, hS₀_card, Finset.card_product, ZMod.card 5]
  have hmemS₀ : ∀ a b : ZMod 5, b ∈ ({0, 1} : Finset (ZMod 5)) →
      (finTwoArrowEquiv (ZMod 5)).symm (a, b) ∈ S₀ := fun a b hb ↦
    Finset.mem_map_of_mem _ (Finset.mem_product.mpr ⟨Finset.mem_univ a, hb⟩)
  have hdistS₀ : ({0, 1, 2, 4} : Finset (ZMod 5)) ⊆ euclidDistSet S₀ S₀ := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact mem_euclidDistSet_iff.mpr ⟨_, hmemS₀ 0 0 (by simp), _, hmemS₀ 0 0 (by simp),
        by rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]; decide⟩
    · exact mem_euclidDistSet_iff.mpr ⟨_, hmemS₀ 1 0 (by simp), _, hmemS₀ 0 0 (by simp),
        by rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]; decide⟩
    · exact mem_euclidDistSet_iff.mpr ⟨_, hmemS₀ 1 1 (by simp), _, hmemS₀ 0 0 (by simp),
        by rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]; decide⟩
    · exact mem_euclidDistSet_iff.mpr ⟨_, hmemS₀ 2 0 (by simp), _, hmemS₀ 0 0 (by simp),
        by rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]; decide⟩
  have hdistU : (Finset.univ : Finset (ZMod 5)) ⊆
      euclidDistSet (Finset.univ : Finset (Fin 2 → ZMod 5)) Finset.univ := by
    intro d _
    let e := (finTwoArrowEquiv (ZMod 5)).symm
    have hd5 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by revert d; decide
    rcases hd5 with rfl | rfl | rfl | rfl | rfl
    · exact mem_euclidDistSet_iff.mpr ⟨e (0, 0), Finset.mem_univ _, e (0, 0), Finset.mem_univ _,
        by rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]; decide⟩
    · exact mem_euclidDistSet_iff.mpr ⟨e (1, 0), Finset.mem_univ _, e (0, 0), Finset.mem_univ _,
        by rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]; decide⟩
    · exact mem_euclidDistSet_iff.mpr ⟨e (1, 1), Finset.mem_univ _, e (0, 0), Finset.mem_univ _,
        by rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]; decide⟩
    · exact mem_euclidDistSet_iff.mpr ⟨e (2, 2), Finset.mem_univ _, e (0, 0), Finset.mem_univ _,
        by rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]; decide⟩
    · exact mem_euclidDistSet_iff.mpr ⟨e (2, 0), Finset.mem_univ _, e (0, 0), Finset.mem_univ _,
        by rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]; decide⟩
  refine ⟨by rw [hcard5]; decide, hS₀_card, hE₀_card, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard5, hS₀_card, one_mul]
    have hpow : ((5 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℝ) ≤ (10 : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)] at hr
    norm_num at hr; exact hr
  · rw [hcard5, hE₀_card, one_mul]
    have hpow : ((5 : ℝ) ^ (13 / 4 : ℝ)) ^ (4 : ℝ) ≤ (250 : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 250)] at hr
    norm_num at hr; exact hr
  · refine ⟨((finTwoArrowEquiv (ZMod 5)).symm (1, 0), (finTwoArrowEquiv (ZMod 5)).symm (0, 0)),
      mem_nonzeroDistPairs_iff.mpr ⟨hmemS₀ 1 0 (by simp), hmemS₀ 0 0 (by simp), ?_⟩⟩
    rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]; decide
  · calc 4 = ({0, 1, 2, 4} : Finset (ZMod 5)).card := by decide
      _ ≤ (euclidDistSet S₀ S₀).card := Finset.card_le_card hdistS₀
  · have hprod : (Finset.univ : Finset (ZMod 5)) ×ˢ ({0, 1, 2, 4} : Finset (ZMod 5)) ⊆
        twoParamEuclidDistSet E₀ := by
      rintro ⟨u, v⟩ huv
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      rcases mem_euclidDistSet_iff.mp (hdistU hu) with ⟨x₁, hx₁, x₂, hx₂, hdx⟩
      rcases mem_euclidDistSet_iff.mp (hdistS₀ hv) with ⟨y₁, hy₁, y₂, hy₂, hdy⟩
      exact mem_twoParamEuclidDistSet_iff.mpr
        ⟨(x₁, y₁), Finset.mem_product.mpr ⟨hx₁, hy₁⟩,
          (x₂, y₂), Finset.mem_product.mpr ⟨hx₂, hy₂⟩, hdx, hdy⟩
    calc 20 = 5 * ({0, 1, 2, 4} : Finset (ZMod 5)).card := by decide
      _ = ((Finset.univ : Finset (ZMod 5)) ×ˢ ({0, 1, 2, 4} : Finset (ZMod 5))).card := by
          rw [Finset.card_product, Finset.card_univ, ZMod.card 5]
      _ ≤ (twoParamEuclidDistSet E₀).card := Finset.card_le_card hprod

private lemma nat_prime_257 : Nat.Prime 257 := by
  by_contra h
  have hle : (257 : ℕ).minFac ^ 2 ≤ 257 := Nat.minFac_sq_le_self (by omega) h
  have h1 : 1 < (257 : ℕ).minFac := (Nat.minFac_prime (by omega)).one_lt
  have hlt : (257 : ℕ).minFac ≤ 16 := by nlinarith
  have hdvd : (257 : ℕ).minFac ∣ 257 := Nat.minFac_dvd 257
  interval_cases (257 : ℕ).minFac <;> omega

private lemma zmod_exists_sq_add_sq (p : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2) (t : ZMod p) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = t := by
  let S := (Finset.univ : Finset (ZMod p)).image (fun x : ZMod p ↦ x ^ 2)
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have := hp.out.two_le
    omega
  have hcard_sq : 2 * S.card = p + 1 := by
    have hS0 : S.erase 0 =
        ((Finset.univ : Finset (ZMod p)).erase 0).image (fun x : ZMod p ↦ x ^ 2) := by
      ext y
      simp only [S, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨hy0, x, hx⟩
        refine ⟨x, fun hx0 ↦ hy0 ?_, hx⟩
        rw [← hx, hx0, zero_pow two_ne_zero]
      · rintro ⟨x, hx0, hx⟩
        exact ⟨hx ▸ pow_ne_zero 2 hx0, x, hx⟩
    have hfib2 :
        2 * (S.erase 0).card = ((Finset.univ : Finset (ZMod p)).erase 0).card := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (ZMod p)).erase 0) (t := S.erase 0)
        (f := fun x : ZMod p ↦ x ^ 2)
        (fun x hx ↦ by rw [Finset.mem_coe, hS0]; exact Finset.mem_image_of_mem _ hx)
      have h2eq : ∀ y ∈ S.erase 0,
          (((Finset.univ : Finset (ZMod p)).erase 0).filter
            fun x : ZMod p ↦ x ^ 2 = y).card = 2 := by
        intro y hy
        rcases Finset.mem_image.mp (hS0 ▸ hy) with ⟨a, ha, rfl⟩
        have hne_neg : a ≠ -a := fun heq ↦ by
          have h2a : (2 : ZMod p) * a = 0 := by linear_combination heq
          exact (Finset.mem_erase.mp ha).1 ((mul_eq_zero.mp h2a).resolve_left h2nz)
        have hset :
            ((Finset.univ : Finset (ZMod p)).erase 0).filter
              (fun x : ZMod p ↦ x ^ 2 = a ^ 2) = {a, -a} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
          exact ⟨fun ⟨_, h⟩ ↦ h, by
            rintro (rfl | rfl)
            · exact ⟨(Finset.mem_erase.mp ha).1, Or.inl rfl⟩
            · exact ⟨neg_ne_zero.mpr (Finset.mem_erase.mp ha).1, Or.inr rfl⟩⟩
        rw [hset, Finset.card_pair hne_neg]
      rw [Finset.sum_congr rfl h2eq, Finset.sum_const, smul_eq_mul, mul_comm] at h
      exact h.symm
    have h0S : (0 : ZMod p) ∈ S :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, zero_pow two_ne_zero⟩
    have hcard_er : ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
    have hS_pos := Finset.card_erase_add_one h0S
    have hp2 : 2 ≤ p := hp.out.two_le
    omega
  let S' := S.image (fun u : ZMod p ↦ t - u)
  have hS'card : S'.card = S.card :=
    Finset.card_image_of_injective _ sub_right_injective
  have hinter : (S ∩ S').Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hdisj : Disjoint S S' := Finset.disjoint_iff_inter_eq_empty.mpr hem
    have hle : S.card + S'.card ≤ p := by
      calc S.card + S'.card = (S ∪ S').card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
        _ = p := ZMod.card p
    omega
  rcases hinter with ⟨s, hs⟩
  rcases Finset.mem_inter.mp hs with ⟨hsS, hsS'⟩
  rcases Finset.mem_image.mp hsS with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hsS' with ⟨u, hu, hu_eq⟩
  rcases Finset.mem_image.mp hu with ⟨b, _, rfl⟩
  exact ⟨a, b, by linear_combination -hu_eq⟩

private lemma zmod257_witness_of_eq (p : ℕ) [hp : Fact p.Prime] (hp_eq : p = 257) :
    ∃ (X : Finset (Fin 2 → ZMod p))
      (E : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))),
      Nat.Prime (Fintype.card (ZMod p)) ∧
      4 ≤ 1 * (Fintype.card (ZMod p) : ℝ) ^ (1 / 4 : ℝ) ∧
      X ⊂ Finset.univ ∧
      E ⊂ Finset.univ ∧
      E.image Prod.fst ⊂ Finset.univ ∧
      E.image Prod.snd ⊂ Finset.univ ∧
      X.card = 1537 ∧
      E.card = 66048 * 1537 ∧
      1 * (Fintype.card (ZMod p) : ℝ) ^ (5 / 4 : ℝ) ≤ (X.card : ℝ) ∧
      1 * (Fintype.card (ZMod p) : ℝ) ^ (13 / 4 : ℝ) ≤ (E.card : ℝ) ∧
      0 < (1 / 2 : ℝ) * (X.card : ℝ) ^ 2 ∧
      (1 / 2 : ℝ) * (X.card : ℝ) ^ 2 ≤ ((nonzeroDistPairs X X).card : ℝ) ∧
      257 ≤ (euclidDistSet X X).card ∧
      257 ^ 2 ≤ (twoParamEuclidDistSet E).card := by
  let rows5 : Finset (ZMod p) := {0, 1, 2, 3, 4}
  have hrow5 : rows5.card = 5 := by
    have hne : ∀ a b : ℕ, a < 5 → b < 5 → a ≠ b → (a : ZMod p) ≠ (b : ZMod p) := by
      intro a b ha hb hab heq
      have hmod : (a : ZMod p).val = (b : ZMod p).val := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hmod
      exact hab hmod
    have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    have h02 : (0 : ZMod p) ≠ 2 := by simpa using hne 0 2 (by omega) (by omega) (by omega)
    have h03 : (0 : ZMod p) ≠ 3 := by simpa using hne 0 3 (by omega) (by omega) (by omega)
    have h04 : (0 : ZMod p) ≠ 4 := by simpa using hne 0 4 (by omega) (by omega) (by omega)
    have h12 : (1 : ZMod p) ≠ 2 := by simpa using hne 1 2 (by omega) (by omega) (by omega)
    have h13 : (1 : ZMod p) ≠ 3 := by simpa using hne 1 3 (by omega) (by omega) (by omega)
    have h14 : (1 : ZMod p) ≠ 4 := by simpa using hne 1 4 (by omega) (by omega) (by omega)
    have h23 : (2 : ZMod p) ≠ 3 := by simpa using hne 2 3 (by omega) (by omega) (by omega)
    have h24 : (2 : ZMod p) ≠ 4 := by simpa using hne 2 4 (by omega) (by omega) (by omega)
    have h34 : (3 : ZMod p) ≠ 4 := by simpa using hne 3 4 (by omega) (by omega) (by omega)
    simp only [rows5, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
      or_self, not_false_eq_true]
  let A : Finset (ZMod p × ZMod p) := Finset.univ ×ˢ rows5
  let B : Finset (ZMod p × ZMod p) := ({0} : Finset (ZMod p)) ×ˢ Finset.univ
  let X : Finset (Fin 2 → ZMod p) := (A ∪ B).map (finTwoArrowEquiv (ZMod p)).symm.toEmbedding
  let U₁ : Finset (Fin 2 → ZMod p) := (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0
  let E : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) := U₁ ×ˢ X
  have hcard_p : Fintype.card (ZMod p) = 257 := by rw [ZMod.card p, hp_eq]
  have hAB_inter : A ∩ B = ({0} : Finset (ZMod p)) ×ˢ rows5 := by
    ext ⟨u, v⟩
    simp only [A, B, Finset.mem_inter, Finset.mem_product, Finset.mem_univ, Finset.mem_singleton,
      true_and, and_comm]
  have hUnion_card : (A ∪ B).card = 1537 := by
    have hA_card : A.card = 257 * 5 := by
      rw [Finset.card_product, Finset.card_univ, hcard_p, hrow5]
    have hB_card : B.card = 257 := by
      rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, hcard_p, one_mul]
    have hI_card : (A ∩ B).card = 5 := by
      rw [hAB_inter, Finset.card_product, Finset.card_singleton, one_mul, hrow5]
    have hadd := Finset.card_union_add_card_inter A B
    rw [hA_card, hB_card, hI_card] at hadd
    omega
  have hX_card : X.card = 1537 := by
    rw [Finset.card_map, hUnion_card]
  have hU1_card : U₁.card = 66048 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      hcard_p, Fintype.card_fin]
    norm_num
  have hE_card : E.card = 66048 * 1537 := by
    rw [Finset.card_product, hU1_card, hX_card]
  have hX_ssub : X ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ X, fun h ↦ by
      have hc := congrArg Finset.card h
      rw [hX_card, Finset.card_univ, Fintype.card_fun, hcard_p, Fintype.card_fin] at hc
      omega⟩
  have hE_fst_ssub : E.image Prod.fst ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩
    have h0 : (0 : Fin 2 → ZMod p) ∈ E.image Prod.fst := h.symm ▸ Finset.mem_univ 0
    rcases Finset.mem_image.mp h0 with ⟨q, hqE, hq0⟩
    have hmem : q.1 ∈ U₁ := (Finset.mem_product.mp hqE).1
    rw [hq0] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hE_snd_ssub : E.image Prod.snd ⊂ Finset.univ := by
    have hsub : E.image Prod.snd ⊆ X := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨q, hqE, rfl⟩
      exact (Finset.mem_product.mp hqE).2
    exact Finset.ssubset_of_subset_of_ssubset hsub hX_ssub
  have hE_ssub : E ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ E, fun h ↦ by
      have hc := congrArg Finset.card h
      rw [hE_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, hcard_p,
        Fintype.card_fin] at hc
      omega⟩
  have h4_le : 4 ≤ 1 * (Fintype.card (ZMod p) : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hcard_p, one_mul]
    have hpow : (4 : ℝ) ^ (4 : ℝ) ≤ (257 : ℝ) := by norm_num
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  have hX_thresh : 1 * (Fintype.card (ZMod p) : ℝ) ^ (5 / 4 : ℝ) ≤ (X.card : ℝ) := by
    rw [hcard_p, hX_card, one_mul]
    have hpow : (257 : ℝ) ^ (5 : ℝ) ≤ (1537 : ℝ) ^ (4 : ℝ) := by norm_num
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 257),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1537)] at hr
    norm_num at hr
    exact hr
  have hE_thresh : 1 * (Fintype.card (ZMod p) : ℝ) ^ (13 / 4 : ℝ) ≤ (E.card : ℝ) := by
    rw [hcard_p, hE_card, one_mul]
    have hpow : (257 : ℝ) ^ (13 : ℝ) ≤ (101515776 : ℝ) ^ (4 : ℝ) := by norm_num
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 257),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 101515776)] at hr
    norm_num at hr
    norm_num
    exact hr
  have hpos_half : 0 < (1 / 2 : ℝ) * (X.card : ℝ) ^ 2 := by
    rw [hX_card]
    positivity
  have hpairs_ge : (1 / 2 : ℝ) * (X.card : ℝ) ^ 2 ≤ ((nonzeroDistPairs X X).card : ℝ) := by
    have hp := card_nonzeroDistPairs_ge X X
    rw [hcard_p, hX_card] at hp
    norm_num at hp
    have hpR : (1572351 : ℝ) ≤ ((nonzeroDistPairs X X).card : ℝ) := by exact_mod_cast hp
    rw [hX_card]
    push_cast
    linarith
  have hmem_row0 : ∀ a : ZMod p, (finTwoArrowEquiv (ZMod p)).symm (a, 0) ∈ X := fun a ↦
    Finset.mem_map_of_mem _ (Finset.mem_union_left B
      (Finset.mem_product.mpr ⟨Finset.mem_univ a, by simp [rows5]⟩))
  have hmem_col0 : ∀ b : ZMod p, (finTwoArrowEquiv (ZMod p)).symm (0, b) ∈ X := fun b ↦
    Finset.mem_map_of_mem _ (Finset.mem_union_right A
      (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl, Finset.mem_univ b⟩))
  have hp_ne2 : p ≠ 2 := by omega
  have hX_full : (Finset.univ : Finset (ZMod p)) ⊆ euclidDistSet X X := by
    intro t _
    rcases zmod_exists_sq_add_sq p hp_ne2 t with ⟨a, b, rfl⟩
    refine mem_euclidDistSet_iff.mpr ⟨_, hmem_row0 a, _, hmem_col0 (-b), ?_⟩
    rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]
    ring
  have hX_card_ge : 257 ≤ (euclidDistSet X X).card :=
    calc 257 = (Finset.univ : Finset (ZMod p)).card := hcard_p.symm
      _ ≤ (euclidDistSet X X).card := Finset.card_le_card hX_full
  have hU1_sub : (Finset.univ : Finset (ZMod p)) ⊆ euclidDistSet U₁ U₁ := by
    intro t _
    let e := (finTwoArrowEquiv (ZMod p)).symm
    have hmemU₁ (u v : ZMod p) (huv : u ≠ 0 ∨ v ≠ 0) : e (u, v) ∈ U₁ := by
      refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
      rcases huv with hu | hv
      · exact hu (by simpa [e] using congr_fun h0 0)
      · exact hv (by simpa [e] using congr_fun h0 1)
    have h2nz : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases zmod_exists_sq_add_sq p hp_ne2 t with ⟨a, b, rfl⟩
    by_cases h1 : a + 1 = 0 ∧ b = 0
    · refine mem_euclidDistSet_iff.mpr
        ⟨e (1, 0), hmemU₁ 1 0 (Or.inl one_ne_zero),
          e (2, 0), hmemU₁ 2 0 (Or.inl h2nz), ?_⟩
      rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]
      rcases h1 with ⟨ha, hb⟩
      rw [eq_neg_of_add_eq_zero_left ha, hb]
      ring
    · have hab' : a + 1 ≠ 0 ∨ b ≠ 0 := not_and_or.mp h1
      refine mem_euclidDistSet_iff.mpr
        ⟨e (a + 1, b), hmemU₁ (a + 1) b hab', e (1, 0), hmemU₁ 1 0 (Or.inl one_ne_zero), ?_⟩
      rw [euclidDistSq_finTwoArrowEquiv_symm, planarDistSq_apply]
      ring
  have hprod_univ :
      (Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)) ⊆
        twoParamEuclidDistSet E := by
    rintro ⟨u, v⟩ _
    rcases mem_euclidDistSet_iff.mp (hU1_sub (Finset.mem_univ u)) with ⟨x₁, hx₁, x₂, hx₂, hdx⟩
    rcases mem_euclidDistSet_iff.mp (hX_full (Finset.mem_univ v)) with ⟨y₁, hy₁, y₂, hy₂, hdy⟩
    exact mem_twoParamEuclidDistSet_iff.mpr
      ⟨(x₁, y₁), Finset.mem_product.mpr ⟨hx₁, hy₁⟩,
        (x₂, y₂), Finset.mem_product.mpr ⟨hx₂, hy₂⟩, hdx, hdy⟩
  have hE_card_ge : 257 ^ 2 ≤ (twoParamEuclidDistSet E).card :=
    calc 257 ^ 2
        = ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))).card := by
            rw [Finset.card_product, Finset.card_univ, hcard_p, sq]
      _ ≤ (twoParamEuclidDistSet E).card := Finset.card_le_card hprod_univ
  exact ⟨X, E, by rw [hcard_p]; exact nat_prime_257, h4_le, hX_ssub, hE_ssub,
    hE_fst_ssub, hE_snd_ssub, hX_card, hE_card, hX_thresh, hE_thresh,
    hpos_half, hpairs_ge, hX_card_ge, hE_card_ge⟩

/-- Active-regime joint witness on `ZMod 257` (`4 ≤ 1 * 257 ^ (1 / 4)`): the `5`-line plus axis
proper subset `X = (ZMod 257 × {0, 1, 2, 3, 4} ∪ {0} × ZMod 257) ⊂ Fin 2 → ZMod 257` of size
`1537 < 66049` and proper product subset
`E = ((Finset.univ.erase 0) ×ˢ X) ⊂ (Fin 2 → ZMod 257) × (Fin 2 → ZMod 257)` (whose first and
second projections are both proper subsets of `Finset.univ`) jointly satisfy `Nat.Prime 257`,
`4 ≤ 1 * 257 ^ (1 / 4)`, `1 * 257 ^ (5 / 4) ≤ |X|`, `1 * 257 ^ (13 / 4) ≤ |E|`, strictly positive
`(1 / 2) * |X| ^ 2 ≤ #(nonzeroDistPairs X X)`, `257 ≤ #(euclidDistSet X X)`, and
`257 ^ 2 ≤ #(twoParamEuclidDistSet E)`. -/
theorem witness_prime_planar_zmod257 :
    ∃ (X : Finset (Fin 2 → ZMod 257))
      (E : Finset ((Fin 2 → ZMod 257) × (Fin 2 → ZMod 257))),
      Nat.Prime (Fintype.card (ZMod 257)) ∧
      4 ≤ 1 * (Fintype.card (ZMod 257) : ℝ) ^ (1 / 4 : ℝ) ∧
      X ⊂ Finset.univ ∧
      E ⊂ Finset.univ ∧
      E.image Prod.fst ⊂ Finset.univ ∧
      E.image Prod.snd ⊂ Finset.univ ∧
      X.card = 1537 ∧
      E.card = 66048 * 1537 ∧
      1 * (Fintype.card (ZMod 257) : ℝ) ^ (5 / 4 : ℝ) ≤ (X.card : ℝ) ∧
      1 * (Fintype.card (ZMod 257) : ℝ) ^ (13 / 4 : ℝ) ≤ (E.card : ℝ) ∧
      0 < (1 / 2 : ℝ) * (X.card : ℝ) ^ 2 ∧
      (1 / 2 : ℝ) * (X.card : ℝ) ^ 2 ≤ ((nonzeroDistPairs X X).card : ℝ) ∧
      257 ≤ (euclidDistSet X X).card ∧
      257 ^ 2 ≤ (twoParamEuclidDistSet E).card :=
  @zmod257_witness_of_eq 257 ⟨nat_prime_257⟩ rfl

end Papers.arxiv_2101_10959

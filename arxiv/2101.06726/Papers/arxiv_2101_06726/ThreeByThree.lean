module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Livinsky, "A construction for bipatite
   Tur\'an numbers", arXiv:2101.06726, https://arxiv.org/abs/2101.06726. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2101_06726.FurediGraph

/-!
# Algebraic Constructions for $K_{3, 3}$ and $K_{3, 2 t ^ 2 + 1}$

This module formalizes the non-asymptotic results of Section 2 ("Construction for $K_{3, 3}$") of
Ivan Livinsky, *A construction for bipartite Turán numbers* (`arXiv:2101.06726v1`):

1. **Square-order finite fields and unit-subgroup linear equations**: over a finite field `F` of
   cardinality `q ^ 2`, the map `x ↦ x ^ q` is additive
   (`Papers.arxiv_2101_06726.add_pow_of_card_eq_sq`), and for any subgroup `H : Subgroup Fˣ` of
   cardinality `q + 1` and nonzero `a, b : F`, every solution `(x, y) ∈ H × H` of
   `a * x + b * y = 1` satisfies the proper quadratic equation
   `a * x ^ 2 - (a ^ (q + 1) - b ^ (q + 1) + 1) * x + a ^ q = 0` with `y = (1 - a * x) / b`,
   yielding at most `2` solutions
   (`Papers.arxiv_2101_06726.ncard_memUnitsSubgroup_add_eq_one_le_two`). When
   `Nat.card H = t * (q + 1)`, coset decomposition over the unique subgroup of order `q + 1` bounds
   the solution count by `2 * t ^ 2`
   (`Papers.arxiv_2101_06726.ncard_memUnitsSubgroup_add_eq_one_le_two_mul_sq`).
2. **$K_{3, 3}$-freeness of $G(q ^ 2, q + 1)$**: any three pairwise distinct vertices of
   `FurediVertex F H` (when `Fintype.card F = q ^ 2` and `Nat.card H = q + 1`) have at most `2`
   common raw neighbors (`Papers.arxiv_2101_06726.natCard_commonRawAdj_three_le_two`), so
   `furediSubgroupGraph F H` and `furediGraph (q ^ 2) _ (q + 1)` are $K_{3, 3}$-free
   (`Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_three_furediGraph_sq`).
3. **Vertex count, circle counts, and exact edge formula for $G(q ^ 2, q + 1)$**: $G(q ^ 2, q + 1)$
   has `(q ^ 2 + 1) * (q - 1) = q ^ 3 - q ^ 2 + q - 1` vertices; the circle `x ^ 2 + y ^ 2 = c`
   (`c ≠ 0`) over `F` of order `q ^ 2` has `q ^ 2 - 1` points for odd `q` and `q ^ 2` points for
   even `q`; accordingly $G(q ^ 2, q + 1)$ has `q ^ 2 - 1` (for odd `q`) or `q ^ 2` (for even `q`)
   vertices of degree `q ^ 2 - 1`, giving `(q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 + 1) / 2` edges when
   `q` is odd (`Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_sq_of_odd`) and
   `(q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2) / 2` edges when `q = 2 ^ k` is even
   (`Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_sq_of_exists_two_pow`,
   `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_sq_of_even`).
4. **$K_{3, 2 t ^ 2 + 1}$-freeness of $G(q ^ 2, t (q + 1))$**: for every prime power `q` and
   `t ∣ q - 1`, `furediGraph (q ^ 2) _ (t * (q + 1))` is $K_{3, 2 t ^ 2 + 1}$-free
   (`Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_two_mul_sq_furediGraph`), with
   `(q ^ 2 + 1) * ((q - 1) / t)` vertices and edge bound `(q ^ 4 - 1) * (q - 1) ≤ 2 * t * #E`.

## Main declarations

- `Papers.arxiv_2101_06726.isPrimePow_even_iff_exists_two_pow`,
  `Papers.arxiv_2101_06726.add_pow_of_card_eq_sq`,
  `Papers.arxiv_2101_06726.sub_pow_of_card_eq_sq`
- `Papers.arxiv_2101_06726.natCard_sq_add_sq_eq_of_card_eq_sq_of_odd`,
  `Papers.arxiv_2101_06726.card_filter_sq_add_sq_eq_of_card_eq_sq_of_odd`,
  `Papers.arxiv_2101_06726.ncard_sq_add_sq_eq_of_card_eq_sq_of_odd`,
  `Papers.arxiv_2101_06726.natCard_sq_add_sq_eq_of_char_two`,
  `Papers.arxiv_2101_06726.card_filter_sq_add_sq_eq_of_char_two`,
  `Papers.arxiv_2101_06726.card_filter_sq_add_sq_eq_of_card_eq_sq_of_even`,
  `Papers.arxiv_2101_06726.ncard_sq_add_sq_eq_of_card_eq_sq_of_even`
- `Papers.arxiv_2101_06726.quadratic_eq_zero_of_memUnitsSubgroup_add_eq_one`,
  `Papers.arxiv_2101_06726.natCard_subgroup_prod_add_eq_one_le_two`,
  `Papers.arxiv_2101_06726.ncard_memUnitsSubgroup_add_eq_one_le_two`,
  `Papers.arxiv_2101_06726.card_filter_memUnitsSubgroup_add_eq_one_le_two`,
  `Papers.arxiv_2101_06726.natCard_subgroup_prod_add_eq_one_le_two_mul_sq`,
  `Papers.arxiv_2101_06726.ncard_memUnitsSubgroup_add_eq_one_le_two_mul_sq`
- `Papers.arxiv_2101_06726.natCard_commonRawAdj_three_le_two`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_three_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_three_furediGraph_sq`,
  `Papers.arxiv_2101_06726.card_furediVertex_of_card_eq_sq`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_sq_mul_sub`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_sq`
- `Papers.arxiv_2101_06726.card_filter_degree_furediSubgroupGraph_eq_of_odd`,
  `Papers.arxiv_2101_06726.card_filter_degree_furediSubgroupGraph_eq_of_even`,
  `Papers.arxiv_2101_06726.card_filter_degree_furediGraph_sq_eq_of_odd`,
  `Papers.arxiv_2101_06726.card_filter_degree_furediGraph_sq_eq_of_even`
- `Papers.arxiv_2101_06726.two_mul_card_edgeFinset_furediSubgroupGraph_of_odd`,
  `Papers.arxiv_2101_06726.two_mul_card_edgeFinset_furediGraph_sq_of_odd`,
  `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_sq_of_odd`,
  `Papers.arxiv_2101_06726.cast_card_edgeFinset_furediGraph_sq_of_odd`,
  `Papers.arxiv_2101_06726.two_mul_card_edgeFinset_furediSubgroupGraph_of_even`,
  `Papers.arxiv_2101_06726.two_mul_card_edgeFinset_furediGraph_sq_of_exists_two_pow`,
  `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_sq_of_exists_two_pow`,
  `Papers.arxiv_2101_06726.cast_card_edgeFinset_furediGraph_sq_of_exists_two_pow`,
  `Papers.arxiv_2101_06726.two_mul_card_edgeFinset_furediGraph_sq_of_even`,
  `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_sq_of_even`,
  `Papers.arxiv_2101_06726.cast_card_edgeFinset_furediGraph_sq_of_even`,
  `Papers.arxiv_2101_06726.two_mul_card_edgeFinset_furediGraph_two_pow_sq`,
  `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_two_pow_sq`,
  `Papers.arxiv_2101_06726.cast_card_edgeFinset_furediGraph_two_pow_sq`
- `Papers.arxiv_2101_06726.natCard_commonRawAdj_three_le_two_mul_sq`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_two_mul_sq_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_two_mul_sq_furediGraph`,
  `Papers.arxiv_2101_06726.mul_card_furediQTVertex_sq_mul`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_sq_mul`,
  `Papers.arxiv_2101_06726.le_two_mul_mul_card_edgeFinset_furediGraph_sq_mul`,
  `Papers.arxiv_2101_06726.div_le_card_edgeFinset_furediGraph_sq_mul`
- `Papers.arxiv_2101_06726.card_furediQTVertex_nine_four`,
  `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_nine_four`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_three_furediGraph_nine_four`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_nine_eight`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_nine_furediGraph_nine_eight`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_four_three`,
  `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_four_three`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_three_furediGraph_four_three`

## Source correspondence

All references below correspond to `arXiv:2101.06726v1` (`main.tex`,
Section 2, lines 83–187; asymptotic Turán limit statements at lines 170 and 190 are formalized in
`TuranAsymptotics.lean`):

- Theorem 2.1 (``, lines 86–88 and 114–141):
  `Papers.arxiv_2101_06726.natCard_commonRawAdj_three_le_two`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_three_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_three_furediGraph_sq`.
- Lemma 2.2 (``, lines 91–112) and coset generalization (lines 177–186):
  `Papers.arxiv_2101_06726.add_pow_of_card_eq_sq`,
  `Papers.arxiv_2101_06726.sub_pow_of_card_eq_sq`,
  `Papers.arxiv_2101_06726.quadratic_eq_zero_of_memUnitsSubgroup_add_eq_one`,
  `Papers.arxiv_2101_06726.natCard_subgroup_prod_add_eq_one_le_two`,
  `Papers.arxiv_2101_06726.ncard_memUnitsSubgroup_add_eq_one_le_two`,
  `Papers.arxiv_2101_06726.card_filter_memUnitsSubgroup_add_eq_one_le_two`,
  `Papers.arxiv_2101_06726.natCard_subgroup_prod_add_eq_one_le_two_mul_sq`,
  `Papers.arxiv_2101_06726.ncard_memUnitsSubgroup_add_eq_one_le_two_mul_sq`.
- Vertex count $|V(G(q^2, q + 1))| = (q^2 + 1)(q - 1) = q^3 - q^2 + q - 1$ (line 142):
  `Papers.arxiv_2101_06726.card_furediVertex_of_card_eq_sq`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_sq_mul_sub`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_sq`.
- Circle solution counts for $x^2 + y^2 = c$ and degree-$(q^2 - 1)$ vertex counts (lines 149–156):
  `Papers.arxiv_2101_06726.isPrimePow_even_iff_exists_two_pow`,
  `Papers.arxiv_2101_06726.card_filter_sq_add_sq_eq_of_card_eq_sq_of_odd`,
  `Papers.arxiv_2101_06726.card_filter_sq_add_sq_eq_of_card_eq_sq_of_even`,
  `Papers.arxiv_2101_06726.card_filter_degree_furediGraph_sq_eq_of_odd`,
  `Papers.arxiv_2101_06726.card_filter_degree_furediGraph_sq_eq_of_even`.
- Exact edge-count theorem for $G(q^2, q + 1)$ (lines 143–166):
  `Papers.arxiv_2101_06726.two_mul_card_edgeFinset_furediGraph_sq_of_odd`,
  `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_sq_of_odd`,
  `Papers.arxiv_2101_06726.cast_card_edgeFinset_furediGraph_sq_of_odd`,
  `Papers.arxiv_2101_06726.two_mul_card_edgeFinset_furediGraph_sq_of_exists_two_pow`,
  `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_sq_of_exists_two_pow`,
  `Papers.arxiv_2101_06726.cast_card_edgeFinset_furediGraph_sq_of_exists_two_pow`,
  `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_sq_of_even`,
  `Papers.arxiv_2101_06726.card_edgeFinset_furediGraph_two_pow_sq`.
- Theorem 2.4 (``, lines 173–186):
  `Papers.arxiv_2101_06726.natCard_commonRawAdj_three_le_two_mul_sq`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_two_mul_sq_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_three_two_mul_sq_furediGraph`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_sq_mul`,
  `Papers.arxiv_2101_06726.le_two_mul_mul_card_edgeFinset_furediGraph_sq_mul`,
  `Papers.arxiv_2101_06726.div_le_card_edgeFinset_furediGraph_sq_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06726

open Finset SimpleGraph

/-! ### 1. Prime-Power Parity and Square-Order Finite Fields -/

/-- A prime power `q` is even if and only if it is a power of `2`. -/
theorem isPrimePow_even_iff_exists_two_pow {q : ℕ} (hq : IsPrimePow q) :
    Even q ↔ ∃ k : ℕ, q = 2 ^ k := by
  constructor
  · intro heven
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff q).mp hq
    have hp_even : Even p := (Nat.even_pow.mp heven).1
    exact ⟨k, by rw [hp.even_iff.mp hp_even]⟩
  · rintro ⟨k, rfl⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hq.ne_one rfl
    exact Nat.even_pow.mpr ⟨even_two, hk0⟩

/-- Over any finite field `F` of square cardinality `Fintype.card F = q ^ 2`, raising to the `q`-th
power is additive: `(x + y) ^ q = x ^ q + y ^ q`. -/
theorem add_pow_of_card_eq_sq {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (x y : F) :
    (x + y) ^ q = x ^ q + y ^ q := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have _ : CharP F p := hchar
  have hdvd : q ∣ p ^ (n : ℕ) := ⟨q, hcard.symm.trans (hF.trans (sq q))⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact add_pow_char_pow x y p k

/-- Over any finite field `F` of square cardinality `Fintype.card F = q ^ 2`, raising to the `q`-th
power preserves subtraction: `(x - y) ^ q = x ^ q - y ^ q`. -/
theorem sub_pow_of_card_eq_sq {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (x y : F) :
    (x - y) ^ q = x ^ q - y ^ q := by
  have h := add_pow_of_card_eq_sq hF (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma exists_sq_eq_neg_one_of_card_eq_sq_of_odd {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hF : Fintype.card F = q ^ 2) (hodd : Odd q) :
    ∃ i : F, i ^ 2 = -1 := by
  have hoddF : Fintype.card F % 2 = 1 := by
    rw [hF]
    exact Nat.odd_iff.mp hodd.pow
  have hchar : ringChar F ≠ 2 := fun h2 ↦ by
    have hev := FiniteField.even_card_of_char_two h2
    omega
  rcases hodd with ⟨m, rfl⟩
  have hdiv : Fintype.card F / 2 = 2 * (m ^ 2 + m) := by
    have hsq : (2 * m + 1) ^ 2 = 2 * (2 * (m ^ 2 + m)) + 1 := by ring
    rw [hF, hsq]
    omega
  have hsq_neg1 : IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_iff hchar (neg_ne_zero.mpr one_ne_zero), hdiv, pow_mul]
    norm_num
  rcases hsq_neg1 with ⟨i, hi⟩
  exact ⟨i, by rw [sq, ← hi]⟩

private noncomputable def sqAddSqEquivUnits {F : Type*} [Field F] {i c : F}
    (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (hc : c ≠ 0) :
    { xy : F × F // xy.1 ^ 2 + xy.2 ^ 2 = c } ≃ Fˣ := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  have h2i : 2 * i ≠ 0 := mul_ne_zero h2 hi0
  have hiy : ∀ z : F, i * (z / (2 * i)) = z / 2 := fun z ↦ by
    rw [mul_comm 2 i, mul_div_assoc', mul_div_mul_left _ _ hi0]
  refine
    { toFun := fun xy ↦
        Units.mk0 (xy.1.1 + i * xy.1.2) (fun h0 ↦ hc (by
          have hprod : (xy.1.1 + i * xy.1.2) * (xy.1.1 - i * xy.1.2) = c := by
            linear_combination xy.2 - xy.1.2 ^ 2 * hi
          rw [h0, zero_mul] at hprod
          exact hprod.symm))
      invFun := fun u ↦
        ⟨(((u : F) + c / (u : F)) / 2, ((u : F) - c / (u : F)) / (2 * i)), by
          have hu0 : (u : F) ≠ 0 := Units.ne_zero u
          have hplus :
              ((u : F) + c / (u : F)) / 2 + i * (((u : F) - c / (u : F)) / (2 * i)) =
                (u : F) := by
            rw [hiy, ← add_div]
            have hnum : (u : F) + c / (u : F) + ((u : F) - c / (u : F)) = 2 * (u : F) := by ring
            rw [hnum, mul_div_cancel_left₀ _ h2]
          have hminus :
              ((u : F) + c / (u : F)) / 2 - i * (((u : F) - c / (u : F)) / (2 * i)) =
                c / (u : F) := by
            rw [hiy, ← sub_div]
            have hnum :
                (u : F) + c / (u : F) - ((u : F) - c / (u : F)) = 2 * (c / (u : F)) := by ring
            rw [hnum, mul_div_cancel_left₀ _ h2]
          have hXY : ∀ X Y : F, X ^ 2 + Y ^ 2 = (X + i * Y) * (X - i * Y) := fun X Y ↦ by
            linear_combination Y ^ 2 * hi
          rw [hXY, hplus, hminus]
          exact mul_div_cancel₀ c hu0⟩
      left_inv := fun xy ↦ by
        ext1
        simp only [Units.val_mk0]
        have hprod : (xy.1.1 + i * xy.1.2) * (xy.1.1 - i * xy.1.2) = c := by
          linear_combination xy.2 - xy.1.2 ^ 2 * hi
        have hu0 : xy.1.1 + i * xy.1.2 ≠ 0 := fun h0 ↦ hc (by
          rw [h0, zero_mul] at hprod
          exact hprod.symm)
        have hdiv : c / (xy.1.1 + i * xy.1.2) = xy.1.1 - i * xy.1.2 := by
          rw [div_eq_iff hu0, mul_comm]
          exact hprod.symm
        rw [hdiv]
        refine Prod.ext ?_ ?_
        · have hnum : xy.1.1 + i * xy.1.2 + (xy.1.1 - i * xy.1.2) = 2 * xy.1.1 := by ring
          rw [hnum, mul_div_cancel_left₀ _ h2]
        · have hnum : xy.1.1 + i * xy.1.2 - (xy.1.1 - i * xy.1.2) = (2 * i) * xy.1.2 := by ring
          rw [hnum, mul_div_cancel_left₀ _ h2i]
      right_inv := fun u ↦ by
        ext
        simp only [Units.val_mk0, hiy, ← add_div]
        have hnum : (u : F) + c / (u : F) + ((u : F) - c / (u : F)) = 2 * (u : F) := by ring
        rw [hnum, mul_div_cancel_left₀ _ h2] }

/-- Over a finite field `F` of odd square cardinality `Fintype.card F = q ^ 2` (`Odd q`), for every
nonzero `c : F`, the quadratic circle `x ^ 2 + y ^ 2 = c` has exactly `q ^ 2 - 1` solutions. -/
theorem natCard_sq_add_sq_eq_of_card_eq_sq_of_odd {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (hodd : Odd q) {c : F} (hc : c ≠ 0) :
    Nat.card { xy : F × F // xy.1 ^ 2 + xy.2 ^ 2 = c } = q ^ 2 - 1 := by
  have hoddF : Fintype.card F % 2 = 1 := by
    rw [hF]
    exact Nat.odd_iff.mp hodd.pow
  have hchar : ringChar F ≠ 2 := fun h2 ↦ by
    have hev := FiniteField.even_card_of_char_two h2
    omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one_of_card_eq_sq_of_odd hF hodd
  rw [Nat.card_congr (sqAddSqEquivUnits hi h2 hc), Nat.card_units, Nat.card_eq_fintype_card, hF]

/-- `Finset.filter` form of `natCard_sq_add_sq_eq_of_card_eq_sq_of_odd`: for odd `q` and nonzero
`c : F` in a field of cardinality `q ^ 2`, `x ^ 2 + y ^ 2 = c` has `q ^ 2 - 1` solutions. -/
theorem card_filter_sq_add_sq_eq_of_card_eq_sq_of_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q : ℕ} (hF : Fintype.card F = q ^ 2) (hodd : Odd q) {c : F} (hc : c ≠ 0) :
    #(Finset.univ.filter fun xy : F × F ↦ xy.1 ^ 2 + xy.2 ^ 2 = c) = q ^ 2 - 1 := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  exact natCard_sq_add_sq_eq_of_card_eq_sq_of_odd hF hodd hc

/-- `Set.ncard` form of `natCard_sq_add_sq_eq_of_card_eq_sq_of_odd`. -/
theorem ncard_sq_add_sq_eq_of_card_eq_sq_of_odd {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (hodd : Odd q) {c : F} (hc : c ≠ 0) :
    Set.ncard { xy : F × F | xy.1 ^ 2 + xy.2 ^ 2 = c } = q ^ 2 - 1 := by
  rw [Set.ncard_ofPred]
  exact natCard_sq_add_sq_eq_of_card_eq_sq_of_odd hF hodd hc

private noncomputable def sqAddSqEquivOfCharTwo {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F = 2) (c : F) :
    { xy : F × F // xy.1 ^ 2 + xy.2 ^ 2 = c } ≃ F := by
  have _ : CharP F 2 := ringChar.of_eq hchar
  have h20 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  let hsq := FiniteField.isSquare_of_char_two hchar c
  let r : F := hsq.choose
  have hr : r ^ 2 = c := by rw [sq, ← hsq.choose_spec]
  refine
    { toFun := fun xy ↦ xy.1.1
      invFun := fun x ↦
        ⟨(x, r - x), by
          have hid : (x + (r - x) - r) ^ 2 = x ^ 2 + (r - x) ^ 2 - r ^ 2 := by
            linear_combination (r ^ 2 + x * (r - x) - x * r - (r - x) * r) * h20
          have h0 : x + (r - x) - r = 0 := by ring
          rw [h0, zero_pow (by norm_num)] at hid
          linear_combination -hid + hr⟩
      left_inv := fun xy ↦ by
        ext1
        refine Prod.ext rfl ?_
        dsimp only
        have hid : (xy.1.1 + xy.1.2 - r) ^ 2 = xy.1.1 ^ 2 + xy.1.2 ^ 2 - r ^ 2 := by
          linear_combination (r ^ 2 + xy.1.1 * xy.1.2 - xy.1.1 * r - xy.1.2 * r) * h20
        rw [xy.2, hr, sub_self] at hid
        have hlin : xy.1.1 + xy.1.2 - r = 0 := eq_zero_of_pow_eq_zero hid
        linear_combination -hlin
      right_inv := fun _ ↦ rfl }

/-- Over any finite field `F` of characteristic `2`, the equation `x ^ 2 + y ^ 2 = c` defines an
affine line and has `Fintype.card F` solutions for every `c : F`. -/
theorem natCard_sq_add_sq_eq_of_char_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) (c : F) :
    Nat.card { xy : F × F // xy.1 ^ 2 + xy.2 ^ 2 = c } = Fintype.card F := by
  rw [Nat.card_congr (sqAddSqEquivOfCharTwo hchar c), Nat.card_eq_fintype_card]

/-- `Finset.filter` form of `natCard_sq_add_sq_eq_of_char_two`. -/
theorem card_filter_sq_add_sq_eq_of_char_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F = 2) (c : F) :
    #(Finset.univ.filter fun xy : F × F ↦ xy.1 ^ 2 + xy.2 ^ 2 = c) = Fintype.card F := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  exact natCard_sq_add_sq_eq_of_char_two hchar c

/-- Over a finite field `F` of even square cardinality `Fintype.card F = q ^ 2` (`Even q`), the
equation `x ^ 2 + y ^ 2 = c` has `q ^ 2` solutions for every `c : F`. -/
theorem card_filter_sq_add_sq_eq_of_card_eq_sq_of_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q : ℕ} (hF : Fintype.card F = q ^ 2) (heven : Even q) (c : F) :
    #(Finset.univ.filter fun xy : F × F ↦ xy.1 ^ 2 + xy.2 ^ 2 = c) = q ^ 2 := by
  have hevenF : Fintype.card F % 2 = 0 := by
    rw [hF]
    exact Nat.even_iff.mp (heven.pow_of_ne_zero (by norm_num))
  have hchar : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr hevenF
  rw [card_filter_sq_add_sq_eq_of_char_two hchar c, hF]

/-- `Set.ncard` form of `card_filter_sq_add_sq_eq_of_card_eq_sq_of_even`. -/
theorem ncard_sq_add_sq_eq_of_card_eq_sq_of_even {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (heven : Even q) (c : F) :
    Set.ncard { xy : F × F | xy.1 ^ 2 + xy.2 ^ 2 = c } = q ^ 2 := by
  classical
  have hevenF : Fintype.card F % 2 = 0 := by
    rw [hF]
    exact Nat.even_iff.mp (heven.pow_of_ne_zero (by norm_num))
  have hchar : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr hevenF
  rw [Set.ncard_ofPred, natCard_sq_add_sq_eq_of_char_two hchar c, hF]

/-! ### 2. Unit-Subgroup Linear Equations in Square-Order Fields -/

section UnitSubgroupLinearEquation

/-- Over a finite field `F` of cardinality `q ^ 2`, if `H : Subgroup Fˣ` has cardinality `q + 1`
and `b : F` is nonzero, every solution `(x, y)` of `a * x + b * y = 1` with `memUnitsSubgroup H x`
and `memUnitsSubgroup H y` satisfies
`a * x ^ 2 - (a ^ (q + 1) - b ^ (q + 1) + 1) * x + a ^ q = 0` and `y = (1 - a * x) / b`. -/
theorem quadratic_eq_zero_of_memUnitsSubgroup_add_eq_one {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ} (hH : Nat.card H = q + 1)
    {a b x y : F} (hb : b ≠ 0)
    (hx : memUnitsSubgroup H x) (hy : memUnitsSubgroup H y) (hxy : a * x + b * y = 1) :
    a * x ^ 2 - (a ^ (q + 1) - b ^ (q + 1) + 1) * x + a ^ q = 0 ∧ y = (1 - a * x) / b := by
  have hH_eq : H = unitsPowKerSubgroup F (q + 1) := eq_unitsPowKerSubgroup_of_card_eq hH
  rw [hH_eq, memUnitsSubgroup_unitsPowKerSubgroup_iff] at hx hy
  have hby : b * y = 1 - a * x := eq_sub_of_add_eq' hxy
  have hy_eq : y = (1 - a * x) / b := (eq_div_iff hb).mpr (by rw [mul_comm, hby])
  have hbpow : b ^ (q + 1) = (1 - a ^ q * x ^ q) * (1 - a * x) := by
    calc
      b ^ (q + 1) = b ^ (q + 1) * y ^ (q + 1) := by rw [hy.2, mul_one]
      _ = (b * y) ^ (q + 1) := (mul_pow b y (q + 1)).symm
      _ = (1 - a * x) ^ (q + 1) := by rw [hby]
      _ = (1 - a * x) ^ q * (1 - a * x) := pow_succ (1 - a * x) q
      _ = (1 - a ^ q * x ^ q) * (1 - a * x) := by
            rw [sub_pow_of_card_eq_sq hF, one_pow, mul_pow]
  have hbx : b ^ (q + 1) * x = (x - a ^ q) * (1 - a * x) := by
    calc
      b ^ (q + 1) * x = (1 - a ^ q * x ^ q) * x * (1 - a * x) := by
            rw [hbpow, mul_right_comm]
      _ = (x - a ^ q * x ^ (q + 1)) * (1 - a * x) := by
            congr 1
            rw [sub_mul, one_mul, mul_assoc, ← pow_succ]
      _ = (x - a ^ q) * (1 - a * x) := by rw [hx.2, mul_one]
  refine ⟨?_, hy_eq⟩
  linear_combination hbx

private lemma eq_or_eq_of_quadratic_eq_zero {F : Type*} [Field F] {a c d x₁ x₂ x₃ : F}
    (ha : a ≠ 0) (hx₁ : a * x₁ ^ 2 - c * x₁ + d = 0)
    (hx₂ : a * x₂ ^ 2 - c * x₂ + d = 0) (hx₃ : a * x₃ ^ 2 - c * x₃ + d = 0) :
    x₁ = x₂ ∨ x₃ = x₁ ∨ x₃ = x₂ := by
  by_cases h12 : x₁ = x₂
  · exact Or.inl h12
  right
  by_cases h31 : x₃ = x₁
  · exact Or.inl h31
  right
  have hdiff12 : (x₁ - x₂) * (a * (x₁ + x₂) - c) = 0 := by
    linear_combination hx₁ - hx₂
  have hsum12 : a * (x₁ + x₂) - c = 0 :=
    (mul_eq_zero.mp hdiff12).resolve_left (sub_ne_zero.mpr h12)
  have hdiff31 : (x₃ - x₁) * (a * (x₃ + x₁) - c) = 0 := by
    linear_combination hx₃ - hx₁
  have hsum31 : a * (x₃ + x₁) - c = 0 :=
    (mul_eq_zero.mp hdiff31).resolve_left (sub_ne_zero.mpr h31)
  have ha32 : a * (x₃ - x₂) = 0 := by
    linear_combination hsum31 - hsum12
  exact sub_eq_zero.mp ((mul_eq_zero.mp ha32).resolve_left ha)

/-- Over a finite field `F` of cardinality `q ^ 2`, if `H : Subgroup Fˣ` has cardinality `q + 1`
and `a, b : F` are nonzero, the equation `a * x + b * y = 1` has at most `2` solutions in
`H × H`. -/
theorem natCard_subgroup_prod_add_eq_one_le_two {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ} (hH : Nat.card H = q + 1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.card { xy : H × H // a * ((xy.1 : Fˣ) : F) + b * ((xy.2 : Fˣ) : F) = 1 } ≤ 2 := by
  classical
  let Sol := { xy : H × H // a * ((xy.1 : Fˣ) : F) + b * ((xy.2 : Fˣ) : F) = 1 }
  let _ : Fintype Sol := Fintype.ofFinite Sol
  change Nat.card Sol ≤ 2
  rw [Nat.card_eq_fintype_card]
  by_contra! hgt
  let e : Fin (Fintype.card Sol) ≃ Sol := (Fintype.equivFin Sol).symm
  let p₁ : Sol := e ⟨0, by omega⟩
  let p₂ : Sol := e ⟨1, by omega⟩
  let p₃ : Sol := e ⟨2, by omega⟩
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    have hidx := congrArg Fin.val (e.injective h)
    norm_num at hidx
  have hp31 : p₃ ≠ p₁ := fun h ↦ by
    have hidx := congrArg Fin.val (e.injective h)
    norm_num at hidx
  have hp32 : p₃ ≠ p₂ := fun h ↦ by
    have hidx := congrArg Fin.val (e.injective h)
    norm_num at hidx
  have quad : ∀ p : Sol,
      a * ((p.1.1 : Fˣ) : F) ^ 2 - (a ^ (q + 1) - b ^ (q + 1) + 1) * ((p.1.1 : Fˣ) : F) +
          a ^ q = 0 ∧
        ((p.1.2 : Fˣ) : F) = (1 - a * ((p.1.1 : Fˣ) : F)) / b := fun p ↦
    quadratic_eq_zero_of_memUnitsSubgroup_add_eq_one hF hH hb
      ((coe_memUnitsSubgroup_iff H p.1.1.1).mpr p.1.1.2)
      ((coe_memUnitsSubgroup_iff H p.1.2.1).mpr p.1.2.2) p.2
  have hinj_x : ∀ u v : Sol, ((u.1.1 : Fˣ) : F) = ((v.1.1 : Fˣ) : F) → u = v := by
    intro u v hx
    have hy : ((u.1.2 : Fˣ) : F) = ((v.1.2 : Fˣ) : F) := by
      rw [(quad u).2, (quad v).2, hx]
    ext1
    refine Prod.ext ?_ ?_
    · ext1
      exact Units.ext hx
    · ext1
      exact Units.ext hy
  rcases eq_or_eq_of_quadratic_eq_zero ha (quad p₁).1 (quad p₂).1 (quad p₃).1 with
      h12 | h31 | h32
  · exact hp12 (hinj_x p₁ p₂ h12)
  · exact hp31 (hinj_x p₃ p₁ h31)
  · exact hp32 (hinj_x p₃ p₂ h32)

private lemma ncard_memUnitsSubgroup_add_eq_one_le_natCard {F : Type*} [Field F] [Finite F]
    (H : Subgroup Fˣ) (a b : F) :
    Set.ncard { xy : F × F |
      memUnitsSubgroup H xy.1 ∧ memUnitsSubgroup H xy.2 ∧ a * xy.1 + b * xy.2 = 1 } ≤
      Nat.card { uv : H × H // a * ((uv.1 : Fˣ) : F) + b * ((uv.2 : Fˣ) : F) = 1 } := by
  rw [Set.ncard_ofPred]
  let uOf {z : F} (hz : memUnitsSubgroup H z) : H :=
    ⟨((memUnitsSubgroup_def H z).mp hz).choose, ((memUnitsSubgroup_def H z).mp hz).choose_spec.1⟩
  have huOf_val : ∀ {z : F} (hz : memUnitsSubgroup H z), ((uOf hz : Fˣ) : F) = z :=
    fun hz ↦ ((memUnitsSubgroup_def H _).mp hz).choose_spec.2
  let f : { xy : F × F //
      memUnitsSubgroup H xy.1 ∧ memUnitsSubgroup H xy.2 ∧ a * xy.1 + b * xy.2 = 1 } →
      { uv : H × H // a * ((uv.1 : Fˣ) : F) + b * ((uv.2 : Fˣ) : F) = 1 } :=
    fun xy ↦ ⟨(uOf xy.2.1, uOf xy.2.2.1), by
      dsimp only
      rw [huOf_val xy.2.1, huOf_val xy.2.2.1]
      exact xy.2.2.2⟩
  refine Nat.card_le_card_of_injective f fun p₁ p₂ hp ↦ ?_
  have h1 : ((uOf p₁.2.1 : Fˣ) : F) = ((uOf p₂.2.1 : Fˣ) : F) :=
    congrArg (fun z : { uv : H × H // _ } ↦ ((z.1.1 : Fˣ) : F)) hp
  have h2 : ((uOf p₁.2.2.1 : Fˣ) : F) = ((uOf p₂.2.2.1 : Fˣ) : F) :=
    congrArg (fun z : { uv : H × H // _ } ↦ ((z.1.2 : Fˣ) : F)) hp
  rw [huOf_val p₁.2.1, huOf_val p₂.2.1] at h1
  rw [huOf_val p₁.2.2.1, huOf_val p₂.2.2.1] at h2
  exact Subtype.ext (Prod.ext h1 h2)

/-- `Set.ncard` bound on unit-subgroup linear solutions: over a finite field `F` of cardinality
`q ^ 2`, if `H : Subgroup Fˣ` has cardinality `q + 1` and `a, b : F` are nonzero,
`a * x + b * y = 1` has at most `2` solutions `(x, y)` with `x, y ∈ H`. -/
theorem ncard_memUnitsSubgroup_add_eq_one_le_two {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ} (hH : Nat.card H = q + 1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    Set.ncard { xy : F × F |
      memUnitsSubgroup H xy.1 ∧ memUnitsSubgroup H xy.2 ∧ a * xy.1 + b * xy.2 = 1 } ≤ 2 :=
  (ncard_memUnitsSubgroup_add_eq_one_le_natCard H a b).trans
    (natCard_subgroup_prod_add_eq_one_le_two hF hH ha hb)

/-- `Finset.filter` form of `ncard_memUnitsSubgroup_add_eq_one_le_two`. -/
theorem card_filter_memUnitsSubgroup_add_eq_one_le_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q : ℕ} (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ}
    [DecidablePred (memUnitsSubgroup H)] (hH : Nat.card H = q + 1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    #(Finset.univ.filter fun xy : F × F ↦
      memUnitsSubgroup H xy.1 ∧ memUnitsSubgroup H xy.2 ∧ a * xy.1 + b * xy.2 = 1) ≤ 2 := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, ← Set.ncard_ofPred]
  exact ncard_memUnitsSubgroup_add_eq_one_le_two hF hH ha hb

/-- Coset-product bound on `H × H`: over a finite field `F` of cardinality `q ^ 2`, if
`H : Subgroup Fˣ` has cardinality `t * (q + 1)` and `a, b : F` are nonzero, then
`a * x + b * y = 1` has at most `2 * t ^ 2` solutions in `H × H`. -/
theorem natCard_subgroup_prod_add_eq_one_le_two_mul_sq {F : Type*} [Field F] [Fintype F]
    {q t : ℕ} (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ} (hH : Nat.card H = t * (q + 1))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.card { xy : H × H // a * ((xy.1 : Fˣ) : F) + b * ((xy.2 : Fˣ) : F) = 1 } ≤ 2 * t ^ 2 := by
  classical
  have h1_lt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by
    by_contra! hq0
    have hq_zero : q = 0 := by omega
    rw [hq_zero] at hF
    omega
  have hdvd_F : q + 1 ∣ Fintype.card F - 1 := by
    rw [hF]
    refine ⟨q - 1, ?_⟩
    zify [hq1, show 1 ≤ q ^ 2 by nlinarith]
    ring
  let H' : Subgroup Fˣ := unitsPowKerSubgroup F (q + 1)
  have hH'_card : Nat.card H' = q + 1 := natCard_unitsPowKerSubgroup hdvd_F
  have hH_eq : H = unitsPowKerSubgroup F (t * (q + 1)) := eq_unitsPowKerSubgroup_of_card_eq hH
  have hle : H' ≤ H := by
    rw [hH_eq]
    exact unitsPowKerSubgroup_le_of_dvd (dvd_mul_left (q + 1) t)
  let K : Subgroup H := H'.subgroupOf H
  have hK_card : Nat.card K = q + 1 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans hH'_card
  have hQ_card : Nat.card (H ⧸ K) = t := by
    have hind : K.index * Nat.card K = Nat.card H := Subgroup.index_mul_card K
    rw [Subgroup.index, hK_card, hH] at hind
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos q) hind
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
  let Sol := { xy : H × H // a * ((xy.1 : Fˣ) : F) + b * ((xy.2 : Fˣ) : F) = 1 }
  let _ : Fintype Sol := Fintype.ofFinite Sol
  let π : Sol → (H ⧸ K) × (H ⧸ K) := fun s ↦ (QuotientGroup.mk s.1.1, QuotientGroup.mk s.1.2)
  have hfiber_le : ∀ c : (H ⧸ K) × (H ⧸ K),
      #(Finset.univ.filter fun s : Sol ↦ π s = c) ≤ 2 := by
    intro c
    let g₁ : H := Quotient.out c.1
    let g₂ : H := Quotient.out c.2
    have ha' : a * ((g₁ : Fˣ) : F) ≠ 0 := mul_ne_zero ha (Units.ne_zero (g₁ : Fˣ))
    have hb' : b * ((g₂ : Fˣ) : F) ≠ 0 := mul_ne_zero hb (Units.ne_zero (g₂ : Fˣ))
    rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
    let φ :
        { s : Sol // s ∈ Finset.univ.filter fun s : Sol ↦ π s = c } →
        { rs : H' × H' //
          (a * ((g₁ : Fˣ) : F)) * ((rs.1 : Fˣ) : F) +
            (b * ((g₂ : Fˣ) : F)) * ((rs.2 : Fˣ) : F) = 1 } := fun s ↦ by
      have hπ : π s.1 = c := (mem_filter.mp s.2).2
      have hc1 : QuotientGroup.mk (s := K) s.1.1.1 = QuotientGroup.mk g₁ :=
        (congrArg Prod.fst hπ).trans (Quotient.out_eq c.1).symm
      have hc2 : QuotientGroup.mk (s := K) s.1.1.2 = QuotientGroup.mk g₂ :=
        (congrArg Prod.snd hπ).trans (Quotient.out_eq c.2).symm
      have hm1 : g₁⁻¹ * s.1.1.1 ∈ K := QuotientGroup.eq.mp hc1.symm
      have hm2 : g₂⁻¹ * s.1.1.2 ∈ K := QuotientGroup.eq.mp hc2.symm
      refine ⟨(⟨((g₁⁻¹ * s.1.1.1 : H) : Fˣ), hm1⟩, ⟨((g₂⁻¹ * s.1.1.2 : H) : Fˣ), hm2⟩), ?_⟩
      dsimp only
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      have hmul1 :
          a * ((g₁ : Fˣ) : F) * (((g₁ : Fˣ) : F)⁻¹ * ((s.1.1.1 : Fˣ) : F)) =
            a * ((s.1.1.1 : Fˣ) : F) := by
        rw [mul_assoc, mul_inv_cancel_left₀ (Units.ne_zero (g₁ : Fˣ))]
      have hmul2 :
          b * ((g₂ : Fˣ) : F) * (((g₂ : Fˣ) : F)⁻¹ * ((s.1.1.2 : Fˣ) : F)) =
            b * ((s.1.1.2 : Fˣ) : F) := by
        rw [mul_assoc, mul_inv_cancel_left₀ (Units.ne_zero (g₂ : Fˣ))]
      rw [hmul1, hmul2]
      exact s.1.2
    have hφ : Function.Injective φ := by
      intro s₁ s₂ heq
      have hr : (((φ s₁).1.1 : H') : Fˣ) = (((φ s₂).1.1 : H') : Fˣ) :=
        congrArg (fun z ↦ (z.1.1 : Fˣ)) heq
      have hs : (((φ s₁).1.2 : H') : Fˣ) = (((φ s₂).1.2 : H') : Fˣ) :=
        congrArg (fun z ↦ (z.1.2 : Fˣ)) heq
      have h1 : g₁⁻¹ * s₁.1.1.1 = g₁⁻¹ * s₂.1.1.1 := Subtype.ext hr
      have h2 : g₂⁻¹ * s₁.1.1.2 = g₂⁻¹ * s₂.1.1.2 := Subtype.ext hs
      ext1
      ext1
      exact Prod.ext (mul_left_cancel h1) (mul_left_cancel h2)
    exact (Nat.card_le_card_of_injective φ hφ).trans
      (natCard_subgroup_prod_add_eq_one_le_two hF hH'_card ha' hb')
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise fun s _ ↦ mem_univ (π s)]
  calc
    ∑ c : (H ⧸ K) × (H ⧸ K), #(Finset.univ.filter fun s : Sol ↦ π s = c)
      ≤ ∑ _c : (H ⧸ K) × (H ⧸ K), 2 := Finset.sum_le_sum fun c _ ↦ hfiber_le c
    _ = Fintype.card ((H ⧸ K) × (H ⧸ K)) * 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 2 * t ^ 2 := by
          rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, hQ_card]
          ring

/-- `Set.ncard` form of the coset-product bound: over a finite field `F` of cardinality `q ^ 2`, if
`H : Subgroup Fˣ` has cardinality `t * (q + 1)` and `a, b : F` are nonzero, `a * x + b * y = 1` has
at most `2 * t ^ 2` solutions `(x, y)` with `x, y ∈ H`. -/
theorem ncard_memUnitsSubgroup_add_eq_one_le_two_mul_sq {F : Type*} [Field F] [Fintype F]
    {q t : ℕ} (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ} (hH : Nat.card H = t * (q + 1))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    Set.ncard { xy : F × F |
      memUnitsSubgroup H xy.1 ∧ memUnitsSubgroup H xy.2 ∧ a * xy.1 + b * xy.2 = 1 } ≤
        2 * t ^ 2 :=
  (ncard_memUnitsSubgroup_add_eq_one_le_natCard H a b).trans
    (natCard_subgroup_prod_add_eq_one_le_two_mul_sq hF hH ha hb)

end UnitSubgroupLinearEquation

/-! ### 3. Common Neighbors of Three Vertices and $K_{3, 3}$ / $K_{3, 2 t ^ 2 + 1}$-Freeness -/

section ThreeCommonNeighbors

private lemma exists_injection_commonRawAdj_three_to_linear_eq {F : Type*} [Field F]
    {H : Subgroup Fˣ} {u₁ u₂ u₃ : FurediVertex F H}
    (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃)
    (w₀ : { w : FurediVertex F H //
      furediRawAdj H u₁ w ∧ furediRawAdj H u₂ w ∧ furediRawAdj H u₃ w }) :
    ∃ (α β : F), α ≠ 0 ∧ β ≠ 0 ∧
      ∃ f : { w : FurediVertex F H //
          furediRawAdj H u₁ w ∧ furediRawAdj H u₂ w ∧ furediRawAdj H u₃ w } →
        { xy : F × F //
          memUnitsSubgroup H xy.1 ∧ memUnitsSubgroup H xy.2 ∧ α * xy.1 + β * xy.2 = 1 },
        Function.Injective f := by
  induction u₁ using FurediVertex.ind with | hmk p₁ hp₁ =>
  induction u₂ using FurediVertex.ind with | hmk p₂ hp₂ =>
  induction u₃ using FurediVertex.ind with | hmk p₃ hp₃ =>
  have hdet₁₂ : p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0 :=
    det_ne_zero_of_common_furediRawAdj hp₁ hp₂ hu₁₂ w₀.2.1 w₀.2.2.1
  have hdet₁₃ : p₁.1 * p₃.2 - p₁.2 * p₃.1 ≠ 0 :=
    det_ne_zero_of_common_furediRawAdj hp₁ hp₃ hu₁₃ w₀.2.1 w₀.2.2.2
  have hdet₂₃ : p₂.1 * p₃.2 - p₂.2 * p₃.1 ≠ 0 :=
    det_ne_zero_of_common_furediRawAdj hp₂ hp₃ hu₂₃ w₀.2.2.1 w₀.2.2.2
  obtain ⟨⟨α, β⟩, ⟨hp₃₁, hp₃₂⟩, _⟩ :=
    existsUnique_linear_combination_of_det_ne_zero hdet₁₂ p₃
  have hα : α ≠ 0 := by
    intro hα0
    apply hdet₂₃
    rw [← hp₃₁, ← hp₃₂, hα0]
    ring
  have hβ : β ≠ 0 := by
    intro hβ0
    apply hdet₁₃
    rw [← hp₃₁, ← hp₃₂, hβ0]
    ring
  refine ⟨α, β, hα, hβ, fun w ↦ ?_, ?_⟩
  · let r : F := commonRawAdjRatio H p₁ p₂ w.1
    let s : F := commonRawAdjRatio H p₁ p₃ w.1
    have hr : memUnitsSubgroup H r :=
      memUnitsSubgroup_commonRawAdjRatio hp₁ hp₂ w.2.1 w.2.2.1
    have hs : memUnitsSubgroup H s :=
      memUnitsSubgroup_commonRawAdjRatio hp₁ hp₃ w.2.1 w.2.2.2
    have hlin : s = α + β * r :=
      commonRawAdjRatio_linear_combination hp₁ hp₃₁ hp₃₂ w.2.1
    refine ⟨(s⁻¹, r * s⁻¹), hs.inv, hr.mul hs.inv, ?_⟩
    have hs_ne : s ≠ 0 := hs.ne_zero
    calc
      α * s⁻¹ + β * (r * s⁻¹) = (α + β * r) * s⁻¹ := by ring
      _ = s * s⁻¹ := by rw [← hlin]
      _ = 1 := mul_inv_cancel₀ hs_ne
  · intro w₁ w₂ heq
    have hx : (commonRawAdjRatio H p₁ p₃ w₁.1)⁻¹ = (commonRawAdjRatio H p₁ p₃ w₂.1)⁻¹ :=
      congrArg (fun z ↦ z.1.1) heq
    have hy :
        commonRawAdjRatio H p₁ p₂ w₁.1 * (commonRawAdjRatio H p₁ p₃ w₁.1)⁻¹ =
          commonRawAdjRatio H p₁ p₂ w₂.1 * (commonRawAdjRatio H p₁ p₃ w₂.1)⁻¹ :=
      congrArg (fun z ↦ z.1.2) heq
    have hs₂_ne : commonRawAdjRatio H p₁ p₃ w₂.1 ≠ 0 :=
      (memUnitsSubgroup_commonRawAdjRatio hp₁ hp₃ w₂.2.1 w₂.2.2.2).ne_zero
    have hinv_ne : (commonRawAdjRatio H p₁ p₃ w₂.1)⁻¹ ≠ 0 := inv_ne_zero hs₂_ne
    rw [hx] at hy
    have hr_eq : commonRawAdjRatio H p₁ p₂ w₁.1 = commonRawAdjRatio H p₁ p₂ w₂.1 :=
      mul_right_cancel₀ hinv_ne hy
    ext1
    exact injOn_commonRawAdjRatio hp₁ hp₂ hu₁₂ w₁.2.1 w₁.2.2.1 w₂.2.1 hr_eq

private lemma free_completeBipartiteGraph_three_of_commonRawAdj_le {F : Type*} [Field F]
    [Finite F] {H : Subgroup Fˣ} {m : ℕ}
    (hbound : ∀ {u₁ u₂ u₃ : FurediVertex F H}, u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      Nat.card { w : FurediVertex F H //
        furediRawAdj H u₁ w ∧ furediRawAdj H u₂ w ∧ furediRawAdj H u₃ w } ≤ m) :
    (completeBipartiteGraph (Fin 3) (Fin (m + 1))).Free (furediSubgroupGraph F H) := by
  rintro ⟨c⟩
  have hne01 : c (Sum.inl 0) ≠ c (Sum.inl 1) := fun h ↦ by
    have := Sum.inl_injective (c.injective h)
    omega
  have hne02 : c (Sum.inl 0) ≠ c (Sum.inl 2) := fun h ↦ by
    have := Sum.inl_injective (c.injective h)
    omega
  have hne12 : c (Sum.inl 1) ≠ c (Sum.inl 2) := fun h ↦ by
    have := Sum.inl_injective (c.injective h)
    omega
  let g : Fin (m + 1) → { w : FurediVertex F H //
      furediRawAdj H (c (Sum.inl 0)) w ∧ furediRawAdj H (c (Sum.inl 1)) w ∧
        furediRawAdj H (c (Sum.inl 2)) w } :=
    fun j ↦
      ⟨c (Sum.inr j),
        (c.toHom.map_adj (by simp [completeBipartiteGraph_adj])).2,
        (c.toHom.map_adj (by simp [completeBipartiteGraph_adj])).2,
        (c.toHom.map_adj (by simp [completeBipartiteGraph_adj])).2⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ hj ↦
    Sum.inr_injective (c.injective (congrArg Subtype.val hj))
  have hle : Nat.card (Fin (m + 1)) ≤ m :=
    (Nat.card_le_card_of_injective g hg_inj).trans (hbound hne01 hne02 hne12)
  rw [Nat.card_fin] at hle
  omega

/-- Over a finite field `F` of cardinality `q ^ 2` with `H : Subgroup Fˣ` of cardinality `q + 1`,
any three pairwise distinct vertices of `FurediVertex F H` have at most `2` common raw
neighbors. -/
theorem natCard_commonRawAdj_three_le_two {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ} (hH : Nat.card H = q + 1)
    {u₁ u₂ u₃ : FurediVertex F H} (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃) :
    Nat.card { w : FurediVertex F H //
      furediRawAdj H u₁ w ∧ furediRawAdj H u₂ w ∧ furediRawAdj H u₃ w } ≤ 2 := by
  by_cases hne : Nonempty { w : FurediVertex F H //
      furediRawAdj H u₁ w ∧ furediRawAdj H u₂ w ∧ furediRawAdj H u₃ w }
  · obtain ⟨w₀⟩ := hne
    obtain ⟨α, β, hα, hβ, f, hf⟩ :=
      exists_injection_commonRawAdj_three_to_linear_eq hu₁₂ hu₁₃ hu₂₃ w₀
    have hcard := ncard_memUnitsSubgroup_add_eq_one_le_two hF hH hα hβ
    rw [Set.ncard_ofPred] at hcard
    exact (Nat.card_le_card_of_injective f hf).trans hcard
  · rw [not_nonempty_iff] at hne
    simp

/-- Over any finite field `F` of cardinality `q ^ 2` and subgroup `H : Subgroup Fˣ` of cardinality
`q + 1`, `furediSubgroupGraph F H` is $K_{3, 3}$-free. -/
theorem free_completeBipartiteGraph_three_three_furediSubgroupGraph {F : Type*} [Field F]
    [Fintype F] {q : ℕ} (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ}
    (hH : Nat.card H = q + 1) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free (furediSubgroupGraph F H) :=
  free_completeBipartiteGraph_three_of_commonRawAdj_le fun hu₁₂ hu₁₃ hu₂₃ ↦
    natCard_commonRawAdj_three_le_two hF hH hu₁₂ hu₁₃ hu₂₃

private lemma add_one_dvd_sq_sub_one (q : ℕ) : q + 1 ∣ q ^ 2 - 1 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · refine ⟨q - 1, ?_⟩
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq1
    zify [hq1, hq2]
    ring

/-- For every prime power `q`, Füredi's graph $G(q ^ 2, q + 1)$ is $K_{3, 3}$-free. -/
theorem free_completeBipartiteGraph_three_three_furediGraph_sq {q : ℕ} (hq : IsPrimePow q) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free
      (furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)) := by
  let hq2 : IsPrimePow (q ^ 2) := hq.pow (by norm_num)
  rw [furediGraph_def]
  refine free_completeBipartiteGraph_three_three_furediSubgroupGraph
    (card_galoisFieldOfPrimePow (q ^ 2) hq2) ?_
  refine natCard_unitsPowKerSubgroup ?_
  rw [card_galoisFieldOfPrimePow]
  exact add_one_dvd_sq_sub_one q

/-- Over a finite field `F` of cardinality `q ^ 2` with `H : Subgroup Fˣ` of cardinality
`t * (q + 1)`, any three pairwise distinct vertices of `FurediVertex F H` have at most
`2 * t ^ 2` common raw neighbors. -/
theorem natCard_commonRawAdj_three_le_two_mul_sq {F : Type*} [Field F] [Fintype F] {q t : ℕ}
    (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ} (hH : Nat.card H = t * (q + 1))
    {u₁ u₂ u₃ : FurediVertex F H} (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃) :
    Nat.card { w : FurediVertex F H //
      furediRawAdj H u₁ w ∧ furediRawAdj H u₂ w ∧ furediRawAdj H u₃ w } ≤ 2 * t ^ 2 := by
  by_cases hne : Nonempty { w : FurediVertex F H //
      furediRawAdj H u₁ w ∧ furediRawAdj H u₂ w ∧ furediRawAdj H u₃ w }
  · obtain ⟨w₀⟩ := hne
    obtain ⟨α, β, hα, hβ, f, hf⟩ :=
      exists_injection_commonRawAdj_three_to_linear_eq hu₁₂ hu₁₃ hu₂₃ w₀
    have hcard := ncard_memUnitsSubgroup_add_eq_one_le_two_mul_sq hF hH hα hβ
    rw [Set.ncard_ofPred] at hcard
    exact (Nat.card_le_card_of_injective f hf).trans hcard
  · rw [not_nonempty_iff] at hne
    simp

/-- Over any finite field `F` of cardinality `q ^ 2` and subgroup `H : Subgroup Fˣ` of cardinality
`t * (q + 1)`, `furediSubgroupGraph F H` is $K_{3, 2 t ^ 2 + 1}$-free. -/
theorem free_completeBipartiteGraph_three_two_mul_sq_furediSubgroupGraph {F : Type*} [Field F]
    [Fintype F] {q t : ℕ} (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ}
    (hH : Nat.card H = t * (q + 1)) :
    (completeBipartiteGraph (Fin 3) (Fin (2 * t ^ 2 + 1))).Free (furediSubgroupGraph F H) :=
  free_completeBipartiteGraph_three_of_commonRawAdj_le fun hu₁₂ hu₁₃ hu₂₃ ↦
    natCard_commonRawAdj_three_le_two_mul_sq hF hH hu₁₂ hu₁₃ hu₂₃

private lemma mul_add_one_dvd_sq_sub_one {q t : ℕ} (hq1 : 1 ≤ q) (ht : t ∣ q - 1) :
    t * (q + 1) ∣ q ^ 2 - 1 := by
  rcases ht with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq1
  have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [hq1, hq2]
    ring
  rw [hsq, hk]
  ring

/-- For every prime power `q` and every `t ∣ q - 1`, Füredi's graph $G(q ^ 2, t (q + 1))$ is
$K_{3, 2 t ^ 2 + 1}$-free. -/
theorem free_completeBipartiteGraph_three_two_mul_sq_furediGraph {q t : ℕ} (hq : IsPrimePow q)
    (ht : t ∣ q - 1) :
    (completeBipartiteGraph (Fin 3) (Fin (2 * t ^ 2 + 1))).Free
      (furediGraph (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))) := by
  let hq2 : IsPrimePow (q ^ 2) := hq.pow (by norm_num)
  rw [furediGraph_def]
  refine free_completeBipartiteGraph_three_two_mul_sq_furediSubgroupGraph
    (card_galoisFieldOfPrimePow (q ^ 2) hq2) ?_
  refine natCard_unitsPowKerSubgroup ?_
  rw [card_galoisFieldOfPrimePow]
  exact mul_add_one_dvd_sq_sub_one hq.one_lt.le ht

end ThreeCommonNeighbors

/-! ### 4. Vertex Counts, Degree-$(q^2 - 1)$ Counts, and Exact Edge Formulas -/

section VertexAndEdgeCounts

/-- Over a finite field `F` of cardinality `q ^ 2` with `H : Subgroup Fˣ` of cardinality `q + 1`,
`FurediVertex F H` has `(q ^ 2 + 1) * (q - 1) = q ^ 3 - q ^ 2 + q - 1` vertices. -/
theorem card_furediVertex_of_card_eq_sq {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ} (hH : Nat.card H = q + 1) :
    Fintype.card (FurediVertex F H) = q ^ 3 - q ^ 2 + q - 1 := by
  have h1_lt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq2 : 2 ≤ q := by
    by_contra! hlt
    interval_cases q <;> omega
  have hprod := natCard_mul_card_furediVertex H
  rw [hH, hF] at hprod
  have hrhs : (q ^ 2) ^ 2 - 1 = (q + 1) * (q ^ 3 - q ^ 2 + q - 1) := by
    rw [← pow_mul]
    have hle1 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hle2 : 1 ≤ q ^ 3 - q ^ 2 + q := by omega
    have hle3 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
    zify [hle1, hle2, hle3]
    ring
  rw [hrhs] at hprod
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) hprod

/-- Factored vertex count `(q ^ 2 + 1) * (q - 1)` of $G(q ^ 2, q + 1)$ for a prime power `q`. -/
theorem card_furediQTVertex_sq_mul_sub {q : ℕ} (hq : IsPrimePow q) :
    Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (q + 1)) =
      (q ^ 2 + 1) * (q - 1) := by
  have hq1 : 1 ≤ q := hq.one_lt.le
  rw [card_furediQTVertex (hq.pow (by norm_num)) (add_one_dvd_sq_sub_one q)]
  have h4 : (q ^ 2) ^ 2 - 1 = (q + 1) * ((q ^ 2 + 1) * (q - 1)) := by
    rw [← pow_mul]
    have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq1
    zify [hq1, hq4]
    ring
  rw [h4, Nat.mul_div_cancel_left _ (Nat.succ_pos q)]

/-- Expanded polynomial vertex count `q ^ 3 - q ^ 2 + q - 1` of $G(q ^ 2, q + 1)$ for a prime
power `q`. -/
theorem card_furediQTVertex_sq {q : ℕ} (hq : IsPrimePow q) :
    Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (q + 1)) =
      q ^ 3 - q ^ 2 + q - 1 := by
  rw [card_furediQTVertex_sq_mul_sub hq]
  have hle1 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq.one_lt.le (by norm_num)
  have hle2 : 1 ≤ q ^ 3 - q ^ 2 + q := by
    have := hq.one_lt
    omega
  zify [hq.one_lt.le, hle1, hle2]
  ring

private lemma natCard_mul_card_filter_degree_eq_card_sub_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (H : Subgroup Fˣ) [Fintype H] :
    Nat.card H *
        #(Finset.univ.filter fun v : FurediVertex F H ↦
          (furediSubgroupGraph F H).degree v = Fintype.card F - 1) =
      ∑ u : H, #(Finset.univ.filter fun xy : F × F ↦ xy.1 ^ 2 + xy.2 ^ 2 = ((u : Fˣ) : F)) := by
  classical
  let S := { p : F × F // p ≠ 0 }
  let π : S → FurediVertex F H := fun p ↦ FurediVertex.mk p.1 p.2
  let D : Finset (FurediVertex F H) :=
    Finset.univ.filter fun v ↦ (furediSubgroupGraph F H).degree v = Fintype.card F - 1
  have hfiber : ∀ v ∈ D, #(Finset.univ.filter fun p : S ↦ π p = v) = Nat.card H := by
    intro v _
    obtain ⟨p₀, hp₀, rfl⟩ := FurediVertex.exists_rep v
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine (Fintype.card_congr (α := H)
      (β := Finset.univ.filter fun p : S ↦ π p = FurediVertex.mk p₀ hp₀)
      { toFun := fun (h : H) ↦
          ⟨⟨(((h : Fˣ) : F) * p₀.1, ((h : Fˣ) : F) * p₀.2), fun h0 ↦ hp₀ (by
              have h1 : ((h : Fˣ) : F) * p₀.1 = 0 := congrArg Prod.fst h0
              have h2 : ((h : Fˣ) : F) * p₀.2 = 0 := congrArg Prod.snd h0
              exact Prod.ext ((mul_eq_zero.mp h1).resolve_left (Units.ne_zero (h : Fˣ)))
                ((mul_eq_zero.mp h2).resolve_left (Units.ne_zero (h : Fˣ))))⟩,
            mem_filter.mpr ⟨mem_univ _, FurediVertex.mk_smul_eq hp₀ h.2⟩⟩
        invFun := fun q ↦
          ((FurediVertex.mk_eq_mk_iff q.1.2 hp₀).mp (mem_filter.mp q.2).2).choose
        left_inv := fun h ↦ by
          have hrel :
              ∃ h' : H, ((h : Fˣ) : F) * p₀.1 = ((h' : Fˣ) : F) * p₀.1 ∧
                ((h : Fˣ) : F) * p₀.2 = ((h' : Fˣ) : F) * p₀.2 := ⟨h, rfl, rfl⟩
          rcases hrel.choose_spec with ⟨h1, h2⟩
          have hp_or : p₀.1 ≠ 0 ∨ p₀.2 ≠ 0 := by
            by_contra hboth
            push Not at hboth
            exact hp₀ (Prod.ext hboth.1 hboth.2)
          have hval : ((hrel.choose : Fˣ) : F) = ((h : Fˣ) : F) := by
            rcases hp_or with hp1 | hp2
            · exact mul_right_cancel₀ hp1 h1.symm
            · exact mul_right_cancel₀ hp2 h2.symm
          ext1
          exact Units.ext hval
        right_inv := fun q ↦ by
          have hrel := (FurediVertex.mk_eq_mk_iff q.1.2 hp₀).mp (mem_filter.mp q.2).2
          rcases hrel.choose_spec with ⟨h1, h2⟩
          ext1
          ext1
          exact Prod.ext h1.symm h2.symm }).symm
  have hlhs :
      Nat.card H * #D =
        #(Finset.univ.filter fun p : S ↦ memUnitsSubgroup H (p.1.1 ^ 2 + p.1.2 ^ 2)) := by
    have hdisj_D :
        Set.PairwiseDisjoint (↑D) (fun v : FurediVertex F H ↦
          Finset.univ.filter fun p : S ↦ π p = v) := by
      intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hpre :
        (Finset.univ.filter fun p : S ↦ memUnitsSubgroup H (p.1.1 ^ 2 + p.1.2 ^ 2)) =
          D.biUnion (fun v ↦ Finset.univ.filter fun p : S ↦ π p = v) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro h
        refine ⟨π p, ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_univ _,
          (degree_furediSubgroupGraph_mk_eq_card_sub_one_iff H p.2).mpr h⟩
      · rintro ⟨v, hv, hpv⟩
        have hdeg : (furediSubgroupGraph F H).degree (π p) = Fintype.card F - 1 := by
          rw [hpv]
          exact (mem_filter.mp hv).2
        exact (degree_furediSubgroupGraph_mk_eq_card_sub_one_iff H p.2).mp hdeg
    rw [hpre, Finset.card_biUnion hdisj_D, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [hlhs]
  let T := Finset.univ.filter fun xy : F × F ↦ memUnitsSubgroup H (xy.1 ^ 2 + xy.2 ^ 2)
  have hST :
      #(Finset.univ.filter fun p : S ↦ memUnitsSubgroup H (p.1.1 ^ 2 + p.1.2 ^ 2)) = #T := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun p ↦ ⟨p.1.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp p.2).2⟩⟩
        invFun := fun xy ↦
          ⟨⟨xy.1, fun h0 ↦ by
              have hm := (mem_filter.mp xy.2).2
              rw [h0] at hm
              simp only [Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow, add_zero, zero_notMem_memUnitsSubgroup] at hm⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp xy.2).2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hST]
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset H))
        (fun u : H ↦ Finset.univ.filter fun xy : F × F ↦ xy.1 ^ 2 + xy.2 ^ 2 = ((u : Fˣ) : F)) := by
    intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro xy h1 h2
    apply hne
    have heq : ((u₁ : Fˣ) : F) = ((u₂ : Fˣ) : F) :=
      (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    ext1
    exact Units.ext heq
  have hbU :
      T = Finset.univ.biUnion
        (fun u : H ↦ Finset.univ.filter fun xy : F × F ↦
          xy.1 ^ 2 + xy.2 ^ 2 = ((u : Fˣ) : F)) := by
    ext xy
    simp only [T, mem_filter, mem_univ, true_and, mem_biUnion, memUnitsSubgroup_def]
    constructor
    · rintro ⟨u, hu, hu_eq⟩
      exact ⟨⟨u, hu⟩, hu_eq.symm⟩
    · rintro ⟨u, hu_eq⟩
      exact ⟨u.1, u.2, hu_eq.symm⟩
  rw [hbU, Finset.card_biUnion hdisj]

/-- Over a finite field `F` of odd square cardinality `Fintype.card F = q ^ 2` (`Odd q`), for every
subgroup `H : Subgroup Fˣ`, `furediSubgroupGraph F H` has `q ^ 2 - 1` vertices of degree
`q ^ 2 - 1`. -/
theorem card_filter_degree_furediSubgroupGraph_eq_of_odd {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hF : Fintype.card F = q ^ 2) (hodd : Odd q) (H : Subgroup Fˣ) :
    #(Finset.univ.filter fun v : FurediVertex F H ↦
      (furediSubgroupGraph F H).degree v = q ^ 2 - 1) = q ^ 2 - 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hmul := natCard_mul_card_filter_degree_eq_card_sub_one H
  have hsum :
      (∑ u : H, #(Finset.univ.filter fun xy : F × F ↦ xy.1 ^ 2 + xy.2 ^ 2 = ((u : Fˣ) : F))) =
        Nat.card H * (q ^ 2 - 1) := by
    have heach :
        ∀ u : H, #(Finset.univ.filter fun xy : F × F ↦ xy.1 ^ 2 + xy.2 ^ 2 = ((u : Fˣ) : F)) =
          q ^ 2 - 1 := fun u ↦
      card_filter_sq_add_sq_eq_of_card_eq_sq_of_odd hF hodd (Units.ne_zero (u : Fˣ))
    simp only [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [hsum, hF] at hmul
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul

/-- Over a finite field `F` of even square cardinality `Fintype.card F = q ^ 2` (`Even q`), for
every subgroup `H : Subgroup Fˣ`, `furediSubgroupGraph F H` has `q ^ 2` vertices of degree
`q ^ 2 - 1`. -/
theorem card_filter_degree_furediSubgroupGraph_eq_of_even {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hF : Fintype.card F = q ^ 2) (heven : Even q) (H : Subgroup Fˣ) :
    #(Finset.univ.filter fun v : FurediVertex F H ↦
      (furediSubgroupGraph F H).degree v = q ^ 2 - 1) = q ^ 2 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hmul := natCard_mul_card_filter_degree_eq_card_sub_one H
  have hsum :
      (∑ u : H, #(Finset.univ.filter fun xy : F × F ↦ xy.1 ^ 2 + xy.2 ^ 2 = ((u : Fˣ) : F))) =
        Nat.card H * q ^ 2 := by
    have heach :
        ∀ u : H, #(Finset.univ.filter fun xy : F × F ↦ xy.1 ^ 2 + xy.2 ^ 2 = ((u : Fˣ) : F)) =
          q ^ 2 := fun u ↦
      card_filter_sq_add_sq_eq_of_card_eq_sq_of_even hF heven ((u : Fˣ) : F)
    simp only [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [hsum, hF] at hmul
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul

private lemma degree_furediGraph_eq {q : ℕ} (hq : IsPrimePow q) (t : ℕ)
    (v : FurediQTVertex q hq t) :
    (furediGraph q hq t).degree v =
      (furediSubgroupGraph (GaloisFieldOfPrimePow q hq)
        (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t)).degree
        (show FurediVertex (GaloisFieldOfPrimePow q hq)
          (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t) from v) := by
  let v' :
      FurediVertex (GaloisFieldOfPrimePow q hq)
        (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t) := v
  rw [← (furediGraph q hq t).card_neighborSet_eq_degree v,
    ← (furediSubgroupGraph (GaloisFieldOfPrimePow q hq)
      (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t)).card_neighborSet_eq_degree v']
  exact Fintype.card_congr (Equiv.refl _)

private lemma card_edgeFinset_furediGraph_eq (q : ℕ) (hq : IsPrimePow q) (t : ℕ) :
    #(furediGraph q hq t).edgeFinset =
      #(furediSubgroupGraph (GaloisFieldOfPrimePow q hq)
        (unitsPowKerSubgroup (GaloisFieldOfPrimePow q hq) t)).edgeFinset := by
  rw [edgeFinset_card, edgeFinset_card]
  exact Fintype.card_congr (Equiv.refl _)

/-- For any odd prime power `q`, $G(q ^ 2, q + 1)$ has exactly `q ^ 2 - 1` vertices of degree
`q ^ 2 - 1`. -/
theorem card_filter_degree_furediGraph_sq_eq_of_odd {q : ℕ} (hq : IsPrimePow q) (hodd : Odd q) :
    #(Finset.univ.filter fun v : FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (q + 1) ↦
      (furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).degree v = q ^ 2 - 1) =
        q ^ 2 - 1 := by
  let hq2 : IsPrimePow (q ^ 2) := hq.pow (by norm_num)
  have h := card_filter_degree_furediSubgroupGraph_eq_of_odd
    (card_galoisFieldOfPrimePow (q ^ 2) hq2) hodd
    (unitsPowKerSubgroup (GaloisFieldOfPrimePow (q ^ 2) hq2) (q + 1))
  rw [← Fintype.card_subtype] at h ⊢
  refine (Fintype.card_congr ?_).trans h
  exact
    { toFun := fun v ↦ ⟨v.1, (degree_furediGraph_eq hq2 (q + 1) v.1).symm.trans v.2⟩
      invFun := fun v ↦ ⟨v.1, (degree_furediGraph_eq hq2 (q + 1) v.1).trans v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- For any even prime power `q`, $G(q ^ 2, q + 1)$ has exactly `q ^ 2` vertices of degree
`q ^ 2 - 1`. -/
theorem card_filter_degree_furediGraph_sq_eq_of_even {q : ℕ} (hq : IsPrimePow q) (heven : Even q) :
    #(Finset.univ.filter fun v : FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (q + 1) ↦
      (furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).degree v = q ^ 2 - 1) = q ^ 2 := by
  let hq2 : IsPrimePow (q ^ 2) := hq.pow (by norm_num)
  have h := card_filter_degree_furediSubgroupGraph_eq_of_even
    (card_galoisFieldOfPrimePow (q ^ 2) hq2) heven
    (unitsPowKerSubgroup (GaloisFieldOfPrimePow (q ^ 2) hq2) (q + 1))
  rw [← Fintype.card_subtype] at h ⊢
  refine (Fintype.card_congr ?_).trans h
  exact
    { toFun := fun v ↦ ⟨v.1, (degree_furediGraph_eq hq2 (q + 1) v.1).symm.trans v.2⟩
      invFun := fun v ↦ ⟨v.1, (degree_furediGraph_eq hq2 (q + 1) v.1).trans v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma two_mul_card_edgeFinset_eq_degree_formula {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hF : Fintype.card F = q ^ 2) {H : Subgroup Fˣ} (hH : Nat.card H = q + 1) :
    let d := #(Finset.univ.filter fun v : FurediVertex F H ↦
      (furediSubgroupGraph F H).degree v = q ^ 2 - 1)
    2 * #(furediSubgroupGraph F H).edgeFinset =
      d * (q ^ 2 - 1) + ((q ^ 3 - q ^ 2 + q - 1) - d) * q ^ 2 := by
  intro d
  rw [← (furediSubgroupGraph F H).sum_degrees_eq_twice_card_edges]
  let p : FurediVertex F H → Prop := fun v ↦ (furediSubgroupGraph F H).degree v = q ^ 2 - 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h1 :
      ∑ v ∈ Finset.univ.filter p, (furediSubgroupGraph F H).degree v = d * (q ^ 2 - 1) := by
    have heq : ∀ v ∈ Finset.univ.filter p, (furediSubgroupGraph F H).degree v = q ^ 2 - 1 :=
      fun v hv ↦ (mem_filter.mp hv).2
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
  have h2 :
      ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ p v), (furediSubgroupGraph F H).degree v =
        ((q ^ 3 - q ^ 2 + q - 1) - d) * q ^ 2 := by
    have heq :
        ∀ v ∈ Finset.univ.filter (fun v ↦ ¬ p v), (furediSubgroupGraph F H).degree v = q ^ 2 := by
      intro v hv
      have hnot : (furediSubgroupGraph F H).degree v ≠ q ^ 2 - 1 := (mem_filter.mp hv).2
      have hor := degree_furediSubgroupGraph_eq_or H v
      rw [hF] at hor
      exact hor.resolve_right hnot
    have hcard_compl :
        #(Finset.univ.filter (fun v ↦ ¬ p v)) = Fintype.card (FurediVertex F H) - d := by
      have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (FurediVertex F H)) p
        (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hadd
      change d + #(Finset.univ.filter (fun v ↦ ¬ p v)) = Fintype.card (FurediVertex F H) at hadd
      omega
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, hcard_compl,
      card_furediVertex_of_card_eq_sq hF hH]
  rw [h1, h2]

private lemma edge_poly_bounds {q : ℕ} (hq2 : 2 ≤ q) :
    q ^ 4 ≤ q ^ 5 ∧ 2 * q ^ 2 ≤ q ^ 5 - q ^ 4 + q ^ 3 := by
  refine ⟨Nat.pow_le_pow_right (by omega) (by norm_num), ?_⟩
  have h23 : 2 * q ^ 2 ≤ q ^ 3 := by
    calc
      2 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq2
      _ = q ^ 3 := by ring
  omega

/-- Over a finite field `F` of odd square cardinality `Fintype.card F = q ^ 2` (`Odd q`) and
`H : Subgroup Fˣ` of cardinality `q + 1`, twice the edge count of `furediSubgroupGraph F H` equals
`q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 + 1`. -/
theorem two_mul_card_edgeFinset_furediSubgroupGraph_of_odd {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hF : Fintype.card F = q ^ 2) (hodd : Odd q) {H : Subgroup Fˣ}
    (hH : Nat.card H = q + 1) :
    2 * #(furediSubgroupGraph F H).edgeFinset = q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 + 1 := by
  have h1_lt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq2 : 2 ≤ q := by
    by_contra! hlt
    interval_cases q <;> omega
  rw [two_mul_card_edgeFinset_eq_degree_formula hF hH,
    card_filter_degree_furediSubgroupGraph_eq_of_odd hF hodd H]
  have hle_sq : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
  have hle_c1 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hle_c2 : 1 ≤ q ^ 3 - q ^ 2 + q := by omega
  have hle_d : q ^ 2 - 1 ≤ q ^ 3 - q ^ 2 + q - 1 := by
    have hdiff : 0 ≤ (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + (q : ℤ) := by
      have hfac : (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + (q : ℤ) = (q : ℤ) * ((q : ℤ) - 1) ^ 2 := by ring
      rw [hfac]
      positivity
    zify [hle_sq, hle_c1, hle_c2]
    linarith
  obtain ⟨hle_p1, hle_p2⟩ := edge_poly_bounds hq2
  zify [hle_sq, hle_c1, hle_c2, hle_d, hle_p1, hle_p2]
  ring

/-- Over a finite field `F` of even square cardinality `Fintype.card F = q ^ 2` (`Even q`) and
`H : Subgroup Fˣ` of cardinality `q + 1`, twice the edge count of `furediSubgroupGraph F H` equals
`q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2`. -/
theorem two_mul_card_edgeFinset_furediSubgroupGraph_of_even {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hF : Fintype.card F = q ^ 2) (heven : Even q) {H : Subgroup Fˣ}
    (hH : Nat.card H = q + 1) :
    2 * #(furediSubgroupGraph F H).edgeFinset = q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 := by
  have h1_lt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq2 : 2 ≤ q := by
    by_contra! hlt
    interval_cases q <;> omega
  rw [two_mul_card_edgeFinset_eq_degree_formula hF hH,
    card_filter_degree_furediSubgroupGraph_eq_of_even hF heven H]
  have hle_sq : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
  have hle_c1 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hle_c2 : 1 ≤ q ^ 3 - q ^ 2 + q := by omega
  have hle_d : q ^ 2 ≤ q ^ 3 - q ^ 2 + q - 1 := by
    have hqm1 : 1 ≤ (q : ℤ) - 1 := by omega
    have hfac :
        (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + (q : ℤ) - 1 = (q : ℤ) * ((q : ℤ) - 1) ^ 2 - 1 := by ring
    have hge : 2 ≤ (q : ℤ) * ((q : ℤ) - 1) ^ 2 := by nlinarith
    zify [hle_c1, hle_c2]
    linarith
  obtain ⟨hle_p1, hle_p2⟩ := edge_poly_bounds hq2
  zify [hle_sq, hle_c1, hle_c2, hle_d, hle_p1, hle_p2]
  ring

/-- Cleared-denominator exact edge count of $G(q ^ 2, q + 1)$ for an odd prime power `q`:
`2 * #E(G(q ^ 2, q + 1)) = q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 + 1`. -/
theorem two_mul_card_edgeFinset_furediGraph_sq_of_odd {q : ℕ} (hq : IsPrimePow q)
    (hodd : Odd q) :
    2 * #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset =
      q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 + 1 := by
  let hq2 : IsPrimePow (q ^ 2) := hq.pow (by norm_num)
  rw [card_edgeFinset_furediGraph_eq]
  refine two_mul_card_edgeFinset_furediSubgroupGraph_of_odd
    (card_galoisFieldOfPrimePow (q ^ 2) hq2) hodd ?_
  refine natCard_unitsPowKerSubgroup ?_
  rw [card_galoisFieldOfPrimePow]
  exact add_one_dvd_sq_sub_one q

/-- Exact natural-number edge count of $G(q ^ 2, q + 1)$ for an odd prime power `q`:
`#E(G(q ^ 2, q + 1)) = (q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 + 1) / 2`. -/
theorem card_edgeFinset_furediGraph_sq_of_odd {q : ℕ} (hq : IsPrimePow q) (hodd : Odd q) :
    #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset =
      (q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 + 1) / 2 := by
  rw [← two_mul_card_edgeFinset_furediGraph_sq_of_odd hq hodd,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- Exact real-valued edge count of $G(q ^ 2, q + 1)$ for an odd prime power `q`:
`(#E(G(q ^ 2, q + 1)) : ℝ) = (q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 + 1) / 2`. -/
theorem cast_card_edgeFinset_furediGraph_sq_of_odd {q : ℕ} (hq : IsPrimePow q) (hodd : Odd q) :
    (#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) =
      ((q : ℝ) ^ 5 - (q : ℝ) ^ 4 + (q : ℝ) ^ 3 - 2 * (q : ℝ) ^ 2 + 1) / 2 := by
  obtain ⟨hle_p1, hle_p2⟩ := edge_poly_bounds hq.two_le
  have hnat :
      ((2 * #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℕ) : ℝ) =
        ((q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_edgeFinset_furediGraph_sq_of_odd hq hodd
  push_cast [hle_p1, hle_p2] at hnat
  linarith

/-- Cleared-denominator exact edge count of $G(q ^ 2, q + 1)$ for an even prime power `q`:
`2 * #E(G(q ^ 2, q + 1)) = q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2`. -/
theorem two_mul_card_edgeFinset_furediGraph_sq_of_even {q : ℕ} (hq : IsPrimePow q)
    (heven : Even q) :
    2 * #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset =
      q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 := by
  let hq2 : IsPrimePow (q ^ 2) := hq.pow (by norm_num)
  rw [card_edgeFinset_furediGraph_eq]
  refine two_mul_card_edgeFinset_furediSubgroupGraph_of_even
    (card_galoisFieldOfPrimePow (q ^ 2) hq2) heven ?_
  refine natCard_unitsPowKerSubgroup ?_
  rw [card_galoisFieldOfPrimePow]
  exact add_one_dvd_sq_sub_one q

/-- Exact natural-number edge count of $G(q ^ 2, q + 1)$ for an even prime power `q`:
`#E(G(q ^ 2, q + 1)) = (q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2) / 2`. -/
theorem card_edgeFinset_furediGraph_sq_of_even {q : ℕ} (hq : IsPrimePow q) (heven : Even q) :
    #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset =
      (q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2) / 2 := by
  rw [← two_mul_card_edgeFinset_furediGraph_sq_of_even hq heven,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- Exact real-valued edge count of $G(q ^ 2, q + 1)$ for an even prime power `q`:
`(#E(G(q ^ 2, q + 1)) : ℝ) = (q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2) / 2`. -/
theorem cast_card_edgeFinset_furediGraph_sq_of_even {q : ℕ} (hq : IsPrimePow q)
    (heven : Even q) :
    (#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) =
      ((q : ℝ) ^ 5 - (q : ℝ) ^ 4 + (q : ℝ) ^ 3 - 2 * (q : ℝ) ^ 2) / 2 := by
  obtain ⟨hle_p1, hle_p2⟩ := edge_poly_bounds hq.two_le
  have hnat :
      ((2 * #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℕ) : ℝ) =
        ((q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_edgeFinset_furediGraph_sq_of_even hq heven
  push_cast [hle_p1, hle_p2] at hnat
  linarith

/-- Cleared-denominator exact edge count of $G(q ^ 2, q + 1)$ when `q = 2 ^ k` is a power of `2`:
`2 * #E(G(q ^ 2, q + 1)) = q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2`. -/
theorem two_mul_card_edgeFinset_furediGraph_sq_of_exists_two_pow {q : ℕ} (hq : IsPrimePow q)
    (hq2 : ∃ k : ℕ, q = 2 ^ k) :
    2 * #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset =
      q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2 :=
  two_mul_card_edgeFinset_furediGraph_sq_of_even hq
    ((isPrimePow_even_iff_exists_two_pow hq).mpr hq2)

/-- Exact natural-number edge count of $G(q ^ 2, q + 1)$ when `q = 2 ^ k` is a power of `2`:
`#E(G(q ^ 2, q + 1)) = (q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2) / 2`. -/
theorem card_edgeFinset_furediGraph_sq_of_exists_two_pow {q : ℕ} (hq : IsPrimePow q)
    (hq2 : ∃ k : ℕ, q = 2 ^ k) :
    #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset =
      (q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2) / 2 :=
  card_edgeFinset_furediGraph_sq_of_even hq ((isPrimePow_even_iff_exists_two_pow hq).mpr hq2)

/-- Exact real-valued edge count of $G(q ^ 2, q + 1)$ when `q = 2 ^ k` is a power of `2`:
`(#E(G(q ^ 2, q + 1)) : ℝ) = (q ^ 5 - q ^ 4 + q ^ 3 - 2 * q ^ 2) / 2`. -/
theorem cast_card_edgeFinset_furediGraph_sq_of_exists_two_pow {q : ℕ} (hq : IsPrimePow q)
    (hq2 : ∃ k : ℕ, q = 2 ^ k) :
    (#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) =
      ((q : ℝ) ^ 5 - (q : ℝ) ^ 4 + (q : ℝ) ^ 3 - 2 * (q : ℝ) ^ 2) / 2 :=
  cast_card_edgeFinset_furediGraph_sq_of_even hq ((isPrimePow_even_iff_exists_two_pow hq).mpr hq2)

/-- Direct `q = 2 ^ k` (`k ≠ 0`) cleared-denominator edge count of $G((2 ^ k) ^ 2, 2 ^ k + 1)$. -/
theorem two_mul_card_edgeFinset_furediGraph_two_pow_sq {k : ℕ} (hk : k ≠ 0) :
    2 * #(furediGraph ((2 ^ k) ^ 2)
        ((Nat.Prime.isPrimePow Nat.prime_two).pow hk |>.pow (by norm_num))
        (2 ^ k + 1)).edgeFinset =
      (2 ^ k) ^ 5 - (2 ^ k) ^ 4 + (2 ^ k) ^ 3 - 2 * (2 ^ k) ^ 2 :=
  two_mul_card_edgeFinset_furediGraph_sq_of_exists_two_pow
    ((Nat.Prime.isPrimePow Nat.prime_two).pow hk) ⟨k, rfl⟩

/-- Direct `q = 2 ^ k` (`k ≠ 0`) natural-number edge count of $G((2 ^ k) ^ 2, 2 ^ k + 1)$. -/
theorem card_edgeFinset_furediGraph_two_pow_sq {k : ℕ} (hk : k ≠ 0) :
    #(furediGraph ((2 ^ k) ^ 2)
        ((Nat.Prime.isPrimePow Nat.prime_two).pow hk |>.pow (by norm_num))
        (2 ^ k + 1)).edgeFinset =
      ((2 ^ k) ^ 5 - (2 ^ k) ^ 4 + (2 ^ k) ^ 3 - 2 * (2 ^ k) ^ 2) / 2 :=
  card_edgeFinset_furediGraph_sq_of_exists_two_pow
    ((Nat.Prime.isPrimePow Nat.prime_two).pow hk) ⟨k, rfl⟩

/-- Direct `q = 2 ^ k` (`k ≠ 0`) real-valued edge count of $G((2 ^ k) ^ 2, 2 ^ k + 1)$. -/
theorem cast_card_edgeFinset_furediGraph_two_pow_sq {k : ℕ} (hk : k ≠ 0) :
    (#(furediGraph ((2 ^ k) ^ 2)
        ((Nat.Prime.isPrimePow Nat.prime_two).pow hk |>.pow (by norm_num))
        (2 ^ k + 1)).edgeFinset : ℝ) =
      (((2 : ℝ) ^ k) ^ 5 - ((2 : ℝ) ^ k) ^ 4 + ((2 : ℝ) ^ k) ^ 3 -
        2 * ((2 : ℝ) ^ k) ^ 2) / 2 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    cast_card_edgeFinset_furediGraph_sq_of_exists_two_pow
      ((Nat.Prime.isPrimePow Nat.prime_two).pow hk) ⟨k, rfl⟩

/-- Cleared-denominator vertex count of $G(q ^ 2, t (q + 1))$ when `hq : IsPrimePow q` and
`t ∣ q - 1`: `t * |V(G(q ^ 2, t (q + 1)))| = (q ^ 2 + 1) * (q - 1)`. -/
theorem mul_card_furediQTVertex_sq_mul {q t : ℕ} (hq : IsPrimePow q) (ht : t ∣ q - 1) :
    t * Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))) =
      (q ^ 2 + 1) * (q - 1) := by
  have hmul := mul_card_furediQTVertex (hq.pow (by norm_num))
    (mul_add_one_dvd_sq_sub_one hq.one_lt.le ht)
  have hrhs : (q ^ 2) ^ 2 - 1 = (q + 1) * ((q ^ 2 + 1) * (q - 1)) := by
    rw [← pow_mul]
    have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq.one_lt.le
    zify [hq.one_lt.le, hq4]
    ring
  have hlhs :
      t * (q + 1) * Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))) =
        (q + 1) * (t * Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num))
          (t * (q + 1)))) := by ring
  rw [hlhs, hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) hmul

/-- Vertex count `(q ^ 2 + 1) * ((q - 1) / t)` of $G(q ^ 2, t (q + 1))$ when `hq : IsPrimePow q`
and `t ∣ q - 1`. -/
theorem card_furediQTVertex_sq_mul {q t : ℕ} (hq : IsPrimePow q) (ht : t ∣ q - 1) :
    Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))) =
      (q ^ 2 + 1) * ((q - 1) / t) := by
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht (Nat.sub_pos_of_lt hq.one_lt)
  have hmul := mul_card_furediQTVertex_sq_mul hq ht
  rcases ht with ⟨k, hk⟩
  rw [hk] at hmul ⊢
  rw [Nat.mul_div_cancel_left k ht_pos]
  refine Nat.eq_of_mul_eq_mul_left ht_pos ?_
  calc
    t * Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1)))
      = (q ^ 2 + 1) * (t * k) := hmul
    _ = t * ((q ^ 2 + 1) * k) := by ring

/-- Natural-number edge lower bound
`(q ^ 4 - 1) * (q - 1) ≤ 2 * t * #(furediGraph (q ^ 2) _ (t * (q + 1))).edgeFinset` when
`hq : IsPrimePow q` and `t ∣ q - 1`. -/
theorem le_two_mul_mul_card_edgeFinset_furediGraph_sq_mul {q t : ℕ} (hq : IsPrimePow q)
    (ht : t ∣ q - 1) :
    (q ^ 4 - 1) * (q - 1) ≤
      2 * t * #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))).edgeFinset := by
  have h := le_two_mul_mul_card_edgeFinset_furediGraph (hq.pow (by norm_num))
    (mul_add_one_dvd_sq_sub_one hq.one_lt.le ht)
  have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq.one_lt.le
    zify [hq.one_lt.le, hq2]
    ring
  have hpow : (q ^ 2) ^ 2 = q ^ 4 := by ring
  rw [hpow, hsq] at h
  have hlhs : (q ^ 4 - 1) * ((q + 1) * (q - 1)) = (q + 1) * ((q ^ 4 - 1) * (q - 1)) := by ring
  have hrhs :
      2 * (t * (q + 1)) *
          #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))).edgeFinset =
        (q + 1) *
          (2 * t * #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))).edgeFinset) := by
    ring
  rw [hlhs, hrhs] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.succ_pos q)

/-- Real-valued edge lower bound
`((q : ℝ) ^ 4 - 1) * ((q : ℝ) - 1) / (2 * (t : ℝ)) ≤ (#E(G(q ^ 2, t (q + 1))) : ℝ)` when
`hq : IsPrimePow q` and `t ∣ q - 1`. -/
theorem div_le_card_edgeFinset_furediGraph_sq_mul {q t : ℕ} (hq : IsPrimePow q)
    (ht : t ∣ q - 1) :
    ((q : ℝ) ^ 4 - 1) * ((q : ℝ) - 1) / (2 * (t : ℝ)) ≤
      (#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))).edgeFinset : ℝ) := by
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht (Nat.sub_pos_of_lt hq.one_lt)
  have h2t_pos : (0 : ℝ) < 2 * (t : ℝ) := by positivity
  rw [div_le_iff₀ h2t_pos]
  have hnat :
      (((q ^ 4 - 1) * (q - 1) : ℕ) : ℝ) ≤
        ((2 * t *
          #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))).edgeFinset : ℕ) : ℝ) := by
    exact_mod_cast le_two_mul_mul_card_edgeFinset_furediGraph_sq_mul hq ht
  push_cast [hq1, hq4] at hnat
  linarith

end VertexAndEdgeCounts

/-! ### 5. Concrete Intended-Domain Benchmarks (`q = 3` and `q = 2`) -/

section Benchmarks

/-- The odd-prime-power graph $G(9, 4)$ (`q = 3`) over $\mathrm{GF}(9)$ has `20` vertices. -/
theorem card_furediQTVertex_nine_four :
    Fintype.card
      (FurediQTVertex 9
        ((Nat.Prime.isPrimePow (p := 3) (by decide)).pow (k := 2) (by norm_num)) 4) = 20 := by
  simpa using card_furediQTVertex_sq (q := 3) (Nat.Prime.isPrimePow (by decide))

/-- The `20`-vertex graph $G(9, 4)$ (`q = 3`) has `86` edges. -/
theorem card_edgeFinset_furediGraph_nine_four :
    #(furediGraph 9 ((Nat.Prime.isPrimePow (p := 3) (by decide)).pow (k := 2) (by norm_num))
        4).edgeFinset = 86 := by
  have h := card_edgeFinset_furediGraph_sq_of_odd (q := 3)
    (Nat.Prime.isPrimePow (by decide)) ⟨1, rfl⟩
  norm_num at h
  exact h

/-- The `20`-vertex, `86`-edge graph $G(9, 4)$ (`q = 3`) is $K_{3, 3}$-free. -/
theorem free_completeBipartiteGraph_three_three_furediGraph_nine_four :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free
      (furediGraph 9
        ((Nat.Prime.isPrimePow (p := 3) (by decide)).pow (k := 2) (by norm_num)) 4) :=
  free_completeBipartiteGraph_three_three_furediGraph_sq (q := 3)
    (Nat.Prime.isPrimePow (by decide))

/-- The coset-scaled graph $G(9, 8)$ (`q = 3, t = 2`) over $\mathrm{GF}(9)$ has `10` vertices. -/
theorem card_furediQTVertex_nine_eight :
    Fintype.card
      (FurediQTVertex 9
        ((Nat.Prime.isPrimePow (p := 3) (by decide)).pow (k := 2) (by norm_num)) 8) = 10 := by
  have h := card_furediQTVertex_sq_mul (q := 3) (t := 2)
    (Nat.Prime.isPrimePow (by decide)) (by decide)
  norm_num at h
  exact h

/-- The `10`-vertex graph $G(9, 8)$ (`q = 3, t = 2`) is $K_{3, 9}$-free. -/
theorem free_completeBipartiteGraph_three_nine_furediGraph_nine_eight :
    (completeBipartiteGraph (Fin 3) (Fin 9)).Free
      (furediGraph 9
        ((Nat.Prime.isPrimePow (p := 3) (by decide)).pow (k := 2) (by norm_num)) 8) :=
  free_completeBipartiteGraph_three_two_mul_sq_furediGraph (q := 3) (t := 2)
    (Nat.Prime.isPrimePow (by decide)) (by decide)

/-- The even-prime-power graph $G(4, 3)$ (`q = 2 = 2 ^ 1`) over $\mathrm{GF}(4)$ has `5`
vertices. -/
theorem card_furediQTVertex_four_three :
    Fintype.card
      (FurediQTVertex 4 ((Nat.Prime.isPrimePow Nat.prime_two).pow (k := 2) (by norm_num)) 3) =
        5 := by
  simpa using card_furediQTVertex_sq (q := 2) (Nat.Prime.isPrimePow Nat.prime_two)

/-- The `5`-vertex graph $G(4, 3)$ (`q = 2 = 2 ^ 1`) has `8` edges. -/
theorem card_edgeFinset_furediGraph_four_three :
    #(furediGraph 4 ((Nat.Prime.isPrimePow Nat.prime_two).pow (k := 2) (by norm_num))
        3).edgeFinset = 8 := by
  have h := card_edgeFinset_furediGraph_sq_of_exists_two_pow (q := 2)
    (Nat.Prime.isPrimePow Nat.prime_two) ⟨1, rfl⟩
  norm_num at h
  exact h

/-- The `5`-vertex, `8`-edge graph $G(4, 3)$ (`q = 2 = 2 ^ 1`) is $K_{3, 3}$-free. -/
theorem free_completeBipartiteGraph_three_three_furediGraph_four_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free
      (furediGraph 4 ((Nat.Prime.isPrimePow Nat.prime_two).pow (k := 2) (by norm_num)) 3) :=
  free_completeBipartiteGraph_three_three_furediGraph_sq (q := 2)
    (Nat.Prime.isPrimePow Nat.prime_two)

end Benchmarks

end Papers.arxiv_2101_06726

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van The, Le Anh Vinh, "A point-plane
   incidence theorem in matrix rings", arXiv:2106.03319, https://arxiv.org/abs/2106.03319.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2106_03319.SumProductExpander

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-Product Equation Bounds and Point-Hyperplane Incidences in Matrix Rings

This module formalizes the main sum-product and point-hyperplane / point-line incidence theorems
of `arXiv:2106.03319` ("A point-plane incidence theorem in matrix rings" by Nguyen Van The and
Le Anh Vinh) under standard Lean axioms, deduced from the spectral expansion of `sumProductDigraph`
established in `Papers.arxiv_2106_03319.SumProductExpander`:

1. **Matrix sum-product equation bounds**: sharp (`C = 1`, exponent `d * n ^ 2 - d * n / 2`) and
   paper-exponent (`C = 1`, exponent `d * n ^ 2 - (d - 1) * n / 2 - 1 / 2`) bounds for the number
   of solutions `sumProductCount A B E Fset` to `∑ i : Fin d, A i * B i = E + F'`, with product
   indexed over `i : Fin d`.
2. **Counterexamples to the literal `1..n` product upper limit**: for `d = 4`, `n = 2` (`1 ≤ d`,
   `2 ≤ n`), concrete `ZMod 3` counterexample and asymptotic disproof over arbitrary odd primes
   `p` showing no universal constant `C > 0` can make the literal `∏ i : Fin n` display in
   `` hold.
3. **Point-hyperplane and point-line incidence bounds**: interedge reformulation of
   `pairHyperplaneIncidenceCount`, general `(d, n)` hyperplane incidence bounds, general-`n`
   matrix-line incidence bounds (`d = 1`), and the `n = 2` point-line incidence bound in
   $M_2(\mathbb{F}_q) \times M_2(\mathbb{F}_q)$.
4. **Intended-domain joint non-vacuity**: concrete non-degenerate point-line and
   point-hyperplane configurations over $\mathbb{Z}/3\mathbb{Z}$ with non-diagonal slopes.

## Main declarations

- `Papers.arxiv_2106_03319.abs_sumProductCount_sub_le_sharp`
- `Papers.arxiv_2106_03319.abs_sumProductCount_sub_le`
- `Papers.arxiv_2106_03319.exists_const_abs_sumProductCount_sub_le`
- `Papers.arxiv_2106_03319.sumProductCount_literal_prod_n_counterexample_zmod3`
- `Papers.arxiv_2106_03319.not_exists_const_sumProductCount_literal_prod_n`
- `Papers.arxiv_2106_03319.pairHyperplaneIncidenceCount_eq_card_interedges`
- `Papers.arxiv_2106_03319.abs_pairHyperplaneIncidenceCount_sub_le_sharp`
- `Papers.arxiv_2106_03319.abs_hyperplaneIncidenceCount_sub_le_sharp`
- `Papers.arxiv_2106_03319.abs_hyperplaneIncidenceCount_sub_le`
- `Papers.arxiv_2106_03319.abs_pairIncidenceCount_sub_le_sharp`
- `Papers.arxiv_2106_03319.abs_incidenceCount_sub_le_sharp`
- `Papers.arxiv_2106_03319.abs_incidenceCount_fin_two_sub_le_pow_three`
- `Papers.arxiv_2106_03319.pairIncidenceCount_fin_two_le`
- `Papers.arxiv_2106_03319.incidenceCount_fin_two_le`
- `Papers.arxiv_2106_03319.intended_domain_nonvacuity_zmod3`
- `Papers.arxiv_2106_03319.intended_domain_nonvacuity_hyperplane_zmod3`

## Source correspondence

- `main.tex` (`arXiv:2106.03319`):
  - Section 1, ``: `pairHyperplaneIncidenceCount_eq_card_interedges`,
    `abs_pairHyperplaneIncidenceCount_sub_le_sharp`, `abs_hyperplaneIncidenceCount_sub_le_sharp`,
    `abs_hyperplaneIncidenceCount_sub_le`, `abs_pairIncidenceCount_sub_le_sharp`,
    `abs_incidenceCount_sub_le_sharp`, `intended_domain_nonvacuity_hyperplane_zmod3`.
  - Section 1, Theorem 1.1 (unnumbered theorem before ``):
    `abs_incidenceCount_fin_two_sub_le_pow_three`, `pairIncidenceCount_fin_two_le`,
    `incidenceCount_fin_two_le`, `intended_domain_nonvacuity_zmod3`.
  - Section 1, Theorem 1.2 (``): `abs_sumProductCount_sub_le_sharp`,
    `abs_sumProductCount_sub_le`, `exists_const_abs_sumProductCount_sub_le`,
    `sumProductCount_literal_prod_n_counterexample_zmod3`,
    `not_exists_const_sumProductCount_literal_prod_n`.

## Formalization Notes

In `arXiv:2106.03319`, the displayed inequality of Theorem 1.2 (``) writes the
product of set cardinalities up to `n` (`|\mathcal{A}_1||\mathcal{B}_1|\cdots|\mathcal{A}_n|
|\mathcal{B}_n|` and `\prod_{i=1}^n |\mathcal{A}_i||\mathcal{B}_i|`) rather than `d`, which is
undefined when `d < n` and false when `d > n` (disproved for `d = 4, n = 2` in
`sumProductCount_literal_prod_n_counterexample_zmod3` and
`not_exists_const_sumProductCount_literal_prod_n`). Replacing the product upper limit by `d`
(`∏ i : Fin d`) yields the sharp bounds proved in `abs_sumProductCount_sub_le_sharp` and
`abs_sumProductCount_sub_le`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_03319

open Finset

/-! ### Matrix Sum-Product Equation Bounds -/

section SumProductBounds

private lemma density_mul_eq_div_pow_sq {d n : ℕ} {F : Type*} [Field F] [Fintype F] (M : ℝ) :
    ((Fintype.card F ^ (d * n ^ 2) : ℕ) : ℝ) /
        (Fintype.card (SumProductVertex d n F) : ℝ) * M =
      M / ((Fintype.card F : ℝ) ^ (n ^ 2)) := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hqd : ((Fintype.card F : ℝ) ^ (d * n ^ 2)) ≠ 0 := pow_ne_zero _ hq.ne'
  rw [card_sumProductVertex, show (d + 1) * n ^ 2 = d * n ^ 2 + n ^ 2 by ring, pow_add]
  push_cast
  rw [div_mul_eq_mul_div, mul_div_mul_left M _ hqd]

private lemma abs_sumProductCount_sub_le_of_isSpectralExpander {d n : ℕ} {F : Type*}
    [Field F] [Fintype F] {μ : ℝ}
    (hexp : (sumProductDigraph d n F).IsSpectralExpander (Fintype.card F ^ (d * n ^ 2)) μ)
    (A B : Fin d → Finset (Matrix (Fin n) (Fin n) F))
    (E Fset : Finset (Matrix (Fin n) (Fin n) F)) :
    |(sumProductCount A B E Fset : ℝ) -
        ((#E : ℝ) * (#Fset : ℝ) * ∏ i : Fin d, ((#(A i) : ℝ) * (#(B i) : ℝ))) /
          ((Fintype.card F : ℝ) ^ (n ^ 2))| ≤
      μ * Real.sqrt ((#E : ℝ) * (#Fset : ℝ) * ∏ i : Fin d, ((#(A i) : ℝ) * (#(B i) : ℝ))) := by
  classical
  let S : Finset (SumProductVertex d n F) := Fintype.piFinset A ×ˢ E
  let T : Finset (SumProductVertex d n F) := Fintype.piFinset B ×ˢ Fset
  have hcard : (#S : ℝ) * (#T : ℝ) =
      (#E : ℝ) * (#Fset : ℝ) * ∏ i : Fin d, ((#(A i) : ℝ) * (#(B i) : ℝ)) := by
    simp only [S, T, Finset.card_product, Fintype.card_piFinset, Nat.cast_mul, Nat.cast_prod,
      Finset.prod_mul_distrib]
    ring
  have hmix := hexp.abs_card_interedges_sub_div_le_mul_sqrt_card S T
  rw [← sumProductCount_eq_card_interedges A B E Fset, hcard, density_mul_eq_div_pow_sq] at hmix
  exact hmix

/-- Sharp sum-product bound over a finite field `F` of order `q`: the number of solutions in
`A_i × B_i × E × Fset` to `∑ i : Fin d, A_i * B_i = E + F'` deviates from
`|E| |Fset| (∏ i, |A_i| |B_i|) / q ^ (n ^ 2)` by at most
`q ^ (d * n ^ 2 - d * n / 2) * √(|E| |Fset| ∏ i, |A_i| |B_i|)`. -/
theorem abs_sumProductCount_sub_le_sharp {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (A B : Fin d → Finset (Matrix (Fin n) (Fin n) F))
    (E Fset : Finset (Matrix (Fin n) (Fin n) F)) :
    |(sumProductCount A B E Fset : ℝ) -
        ((#E : ℝ) * (#Fset : ℝ) * ∏ i : Fin d, ((#(A i) : ℝ) * (#(B i) : ℝ))) /
          ((Fintype.card F : ℝ) ^ (n ^ 2))| ≤
      (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - (d * n : ℝ) / 2) *
        Real.sqrt ((#E : ℝ) * (#Fset : ℝ) * ∏ i : Fin d, ((#(A i) : ℝ) * (#(B i) : ℝ))) :=
  abs_sumProductCount_sub_le_of_isSpectralExpander
    (sumProductDigraph_isSpectralExpander_sharp d n F) A B E Fset

/-- Matrix sum-product bound over a finite field `F` of order `q` with spectral exponent
`d * n ^ 2 - (d - 1) * n / 2 - 1 / 2` and explicit constant `1`. -/
theorem abs_sumProductCount_sub_le {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (A B : Fin d → Finset (Matrix (Fin n) (Fin n) F))
    (E Fset : Finset (Matrix (Fin n) (Fin n) F)) :
    |(sumProductCount A B E Fset : ℝ) -
        ((#E : ℝ) * (#Fset : ℝ) * ∏ i : Fin d, ((#(A i) : ℝ) * (#(B i) : ℝ))) /
          ((Fintype.card F : ℝ) ^ (n ^ 2))| ≤
      (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2) *
        Real.sqrt ((#E : ℝ) * (#Fset : ℝ) * ∏ i : Fin d, ((#(A i) : ℝ) * (#(B i) : ℝ))) :=
  abs_sumProductCount_sub_le_of_isSpectralExpander
    (sumProductDigraph_isSpectralExpander d n F) A B E Fset

/-- Existential-constant matrix sum-product bound: for every `d, n : ℕ`, there exists an explicit
positive constant `C > 0` such that the sum-product count over any finite field `F` satisfies the
`C * q ^ (d * n ^ 2 - (d - 1) * n / 2 - 1 / 2)` error estimate with product over `Fin d`. -/
theorem exists_const_abs_sumProductCount_sub_le (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F]
      (A B : Fin d → Finset (Matrix (Fin n) (Fin n) F))
      (E Fset : Finset (Matrix (Fin n) (Fin n) F)),
      |(sumProductCount A B E Fset : ℝ) -
          ((#E : ℝ) * (#Fset : ℝ) * ∏ i : Fin d, ((#(A i) : ℝ) * (#(B i) : ℝ))) /
            ((Fintype.card F : ℝ) ^ (n ^ 2))| ≤
        C * (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2) *
          Real.sqrt ((#E : ℝ) * (#Fset : ℝ) * ∏ i : Fin d, ((#(A i) : ℝ) * (#(B i) : ℝ))) := by
  obtain ⟨C, hC, hexp⟩ := exists_const_sumProductDigraph_isSpectralExpander d n
  exact ⟨C, hC, fun F _ _ A B E Fset ↦
    abs_sumProductCount_sub_le_of_isSpectralExpander (hexp F) A B E Fset⟩

end SumProductBounds

/-! ### Counterexamples to the Literal `Fin n` Product Upper Limit -/

section LiteralProdCounterexample

private def literalProdFamily (K : Type*) [Zero K] [Fintype K] :
    Fin 4 → Finset (Matrix (Fin 2) (Fin 2) K) :=
  fun i ↦ if i.1 < 2 then {0} else Finset.univ

private def mkFourTuple {K : Type*} [Zero K]
    (x₂ x₃ : Matrix (Fin 2) (Fin 2) K) : Fin 4 → Matrix (Fin 2) (Fin 2) K :=
  fun i ↦ if i = 2 then x₂ else if i = 3 then x₃ else 0

private lemma sumProductCount_literalProdFamily (K : Type*) [Ring K] [Fintype K] :
    sumProductCount (literalProdFamily K) (literalProdFamily K) Finset.univ {0} =
      Fintype.card K ^ 16 := by
  classical
  let M := Matrix (Fin 2) (Fin 2) K
  rw [sumProductCount_def]
  have hcard_quad : Fintype.card ((M × M) × (M × M)) = Fintype.card K ^ 16 := by
    rw [Fintype.card_prod, Fintype.card_prod, card_fin_matrix]; ring
  rw [← hcard_quad, ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun q _ ↦ ((mkFourTuple q.1.1 q.1.2, q.1.1 * q.2.1 + q.1.2 * q.2.2),
      (mkFourTuple q.2.1 q.2.2, 0))) ?_ ?_ ?_
  · rintro ⟨⟨a₂, a₃⟩, ⟨b₂, b₃⟩⟩ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨?_, Finset.mem_singleton_self 0⟩⟩, ?_⟩
    · rw [Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [literalProdFamily, mkFourTuple]
    · rw [Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [literalProdFamily, mkFourTuple]
    · rw [Fin.sum_univ_four]; simp [mkFourTuple]
  · rintro ⟨⟨a₂, a₃⟩, ⟨b₂, b₃⟩⟩ _ ⟨⟨a₂', a₃'⟩, ⟨b₂', b₃'⟩⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have ha₂ : a₂ = a₂' := by simpa [mkFourTuple] using congrFun (Prod.mk.inj h1).1 2
    have ha₃ : a₃ = a₃' := by simpa [mkFourTuple] using congrFun (Prod.mk.inj h1).1 3
    have hb₂ : b₂ = b₂' := by simpa [mkFourTuple] using congrFun (Prod.mk.inj h2).1 2
    have hb₃ : b₃ = b₃' := by simpa [mkFourTuple] using congrFun (Prod.mk.inj h2).1 3
    subst ha₂ ha₃ hb₂ hb₃; rfl
  · rintro ⟨⟨a, e⟩, ⟨b, f⟩⟩ hmem
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Fintype.mem_piFinset, Fintype.mem_piFinset, Finset.mem_singleton] at hmem
    obtain ⟨⟨⟨ha, _⟩, ⟨hb, rfl⟩⟩, hsum⟩ := hmem
    dsimp only at ha hb hsum
    have ha0 : a 0 = 0 := Finset.mem_singleton.mp (by simpa [literalProdFamily] using ha 0)
    have ha1 : a 1 = 0 := Finset.mem_singleton.mp (by simpa [literalProdFamily] using ha 1)
    have hb0 : b 0 = 0 := Finset.mem_singleton.mp (by simpa [literalProdFamily] using hb 0)
    have hb1 : b 1 = 0 := Finset.mem_singleton.mp (by simpa [literalProdFamily] using hb 1)
    have ha_eq : mkFourTuple (a 2) (a 3) = a := by
      ext i r c; fin_cases i <;> simp [mkFourTuple, ha0, ha1]
    have hb_eq : mkFourTuple (b 2) (b 3) = b := by
      ext i r c; fin_cases i <;> simp [mkFourTuple, hb0, hb1]
    have he_eq : a 2 * b 2 + a 3 * b 3 = e := by
      rw [Fin.sum_univ_four, ha0, ha1, hb0, hb1] at hsum; simpa using hsum
    exact ⟨((a 2, a 3), (b 2, b 3)), Finset.mem_univ _, by simp [ha_eq, hb_eq, he_eq]⟩

private lemma prod_fin_two_literalProdFamily (K : Type*) [Zero K] [Fintype K] :
    (∏ i : Fin 2,
      ((#(literalProdFamily K ⟨i.1, by omega⟩) : ℝ) *
        (#(literalProdFamily K ⟨i.1, by omega⟩) : ℝ))) = 1 := by
  rw [Fin.prod_univ_two]; simp [literalProdFamily]

private lemma card_univ_matrix_two (K : Type*) [Fintype K] :
    (#(Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K)) : ℝ) = (Fintype.card K : ℝ) ^ 4 := by
  rw [Finset.card_univ, card_fin_matrix]; norm_num

/-- Concrete `d = 4, n = 2` counterexample over `ZMod 3` showing that replacing `∏ i : Fin d` by
`∏ i : Fin n` violates the `C = 1` sum-product inequality. -/
theorem sumProductCount_literal_prod_n_counterexample_zmod3 :
    ∃ (A B : Fin 4 → Finset (Matrix (Fin 2) (Fin 2) (ZMod 3)))
      (E Fset : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))),
      (Fintype.card (ZMod 3) : ℝ) ^
          ((4 * 2 ^ 2 : ℝ) - ((4 - 1 : ℝ) * 2 / 2) - 1 / 2) *
        Real.sqrt ((#E : ℝ) * (#Fset : ℝ) *
          ∏ i : Fin 2, ((#(A ⟨i.1, by omega⟩) : ℝ) * (#(B ⟨i.1, by omega⟩) : ℝ))) <
      |(sumProductCount A B E Fset : ℝ) -
        ((#E : ℝ) * (#Fset : ℝ) *
          ∏ i : Fin 2, ((#(A ⟨i.1, by omega⟩) : ℝ) * (#(B ⟨i.1, by omega⟩) : ℝ))) /
          ((Fintype.card (ZMod 3) : ℝ) ^ (2 ^ 2))| := by
  refine ⟨literalProdFamily (ZMod 3), literalProdFamily (ZMod 3), Finset.univ, {0}, ?_⟩
  rw [sumProductCount_literalProdFamily (ZMod 3), prod_fin_two_literalProdFamily (ZMod 3),
    card_univ_matrix_two (ZMod 3), Finset.card_singleton, ZMod.card 3]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [show |(3 : ℝ) ^ 16 - (3 : ℝ) ^ 4 * 1 * 1 / (3 : ℝ) ^ (2 ^ 2)| = (3 : ℝ) ^ 16 - 1 by
      norm_num,
    show Real.sqrt ((3 : ℝ) ^ 4 * 1 * 1) = (3 : ℝ) ^ 2 by
      rw [show (3 : ℝ) ^ 4 * 1 * 1 = ((3 : ℝ) ^ 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)]
  have hsq_rhs :
      ((3 : ℝ) ^ ((4 * 2 ^ 2 : ℝ) - ((4 - 1 : ℝ) * 2 / 2) - 1 / 2) * (3 : ℝ) ^ 2) ^ 2 =
        (3 : ℝ) ^ 29 := by
    rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show ((4 * 2 ^ 2 : ℝ) - ((4 - 1 : ℝ) * 2 / 2) - 1 / 2) * ((2 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) by
        norm_num,
      Real.rpow_natCast]
    norm_num
  by_contra hle
  push Not at hle
  have hsq_le := pow_le_pow_left₀ (by norm_num) hle 2
  rw [hsq_rhs] at hsq_le
  norm_num at hsq_le

/-- No universal positive constant `C > 0` satisfies the sum-product inequality with the product
truncated at `n` (`∏ i : Fin 2`) for `d = 4, n = 2` across all odd prime fields `ZMod p`. -/
theorem not_exists_const_sumProductCount_literal_prod_n :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], Odd p →
      ∀ (A B : Fin 4 → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
        (E Fset : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        |(sumProductCount A B E Fset : ℝ) -
            ((#E : ℝ) * (#Fset : ℝ) *
              ∏ i : Fin 2, ((#(A ⟨i.1, by omega⟩) : ℝ) * (#(B ⟨i.1, by omega⟩) : ℝ))) /
              ((Fintype.card (ZMod p) : ℝ) ^ (2 ^ 2))| ≤
          C * (Fintype.card (ZMod p) : ℝ) ^
              ((4 * 2 ^ 2 : ℝ) - ((4 - 1 : ℝ) * 2 / 2) - 1 / 2) *
            Real.sqrt ((#E : ℝ) * (#Fset : ℝ) *
              ∏ i : Fin 2, ((#(A ⟨i.1, by omega⟩) : ℝ) * (#(B ⟨i.1, by omega⟩) : ℝ))) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (Nat.ceil (C ^ 2) + 4) 5)
  have hp5 : 5 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hp_ceil : Nat.ceil (C ^ 2) + 4 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hspec := hbound p hp_odd (literalProdFamily (ZMod p)) (literalProdFamily (ZMod p))
    Finset.univ {0}
  rw [sumProductCount_literalProdFamily (ZMod p), prod_fin_two_literalProdFamily (ZMod p),
    card_univ_matrix_two (ZMod p), Finset.card_singleton, ZMod.card p] at hspec
  push_cast at hspec
  have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hdiv : (p : ℝ) ^ 4 * 1 * 1 / (p : ℝ) ^ 4 = 1 := by
    rw [mul_one, mul_one, div_self (by positivity)]
  have hsqrt : Real.sqrt ((p : ℝ) ^ 4 * 1 * 1) = (p : ℝ) ^ 2 := by
    rw [mul_one, mul_one, show (p : ℝ) ^ 4 = ((p : ℝ) ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hdiv, hsqrt] at hspec
  have hp15_ge_one : (1 : ℝ) ≤ (p : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have hp15_le : (p : ℝ) ^ 15 ≤ |(p : ℝ) ^ 16 - 1| := by
    have hdiff : (p : ℝ) ^ 15 ≤ (p : ℝ) ^ 16 - 1 := by
      have hmul : (p : ℝ) ^ 16 = (p : ℝ) * (p : ℝ) ^ 15 := by ring
      nlinarith
    exact hdiff.trans (le_abs_self _)
  have hsq := pow_le_pow_left₀ (by positivity) (hp15_le.trans hspec) 2
  have hrhs_sq :
      (C * (p : ℝ) ^ ((4 * 2 ^ 2 : ℝ) - ((4 - 1 : ℝ) * 2 / 2) - 1 / 2) * (p : ℝ) ^ 2) ^ 2 =
        C ^ 2 * (p : ℝ) ^ 29 := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le,
      show ((4 * 2 ^ 2 : ℝ) - ((4 - 1 : ℝ) * 2 / 2) - 1 / 2) * ((2 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) by
        norm_num,
      Real.rpow_natCast]
    ring
  rw [hrhs_sq, show ((p : ℝ) ^ 15) ^ 2 = (p : ℝ) * (p : ℝ) ^ 29 by ring] at hsq
  have hp_le_C2 : (p : ℝ) ≤ C ^ 2 := le_of_mul_le_mul_right hsq (by positivity)
  have hceil : C ^ 2 ≤ (Nat.ceil (C ^ 2) : ℝ) := Nat.le_ceil (C ^ 2)
  have hp_gt : (Nat.ceil (C ^ 2) : ℝ) + 4 ≤ (p : ℝ) := by exact_mod_cast hp_ceil
  linarith

end LiteralProdCounterexample

/-! ### Point-Hyperplane and Point-Line Incidence Bounds -/

section IncidenceBounds

/-- Over any ring `F`, `pairHyperplaneIncidenceCount P H₀` equals the number of directed arcs in
`sumProductDigraph d n F` from `H₀.map (fun q ↦ (q.1, -q.2))` to `P`. -/
theorem pairHyperplaneIncidenceCount_eq_card_interedges {d n : ℕ} {F : Type*} [Ring F]
    (P H₀ : Finset (SumProductVertex d n F)) :
    pairHyperplaneIncidenceCount P H₀ =
      #((sumProductDigraph d n F).interedges
        (H₀.map ⟨fun q ↦ (q.1, -q.2),
          fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (neg_inj.mp (Prod.mk.inj h).2)⟩) P) := by
  classical
  let emb : SumProductVertex d n F ↪ SumProductVertex d n F :=
    ⟨fun q ↦ (q.1, -q.2), fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (neg_inj.mp (Prod.mk.inj h).2)⟩
  change pairHyperplaneIncidenceCount P H₀ =
    #((sumProductDigraph d n F).interedges (H₀.map emb) P)
  rw [pairHyperplaneIncidenceCount_def]
  refine Finset.card_bij (fun p _ ↦ (emb p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨x, q⟩ hmem
    rw [Finset.mem_filter, Finset.mem_product] at hmem
    rw [Digraph.mk_mem_interedges_iff]
    refine ⟨Finset.mem_map_of_mem emb hmem.1.2, hmem.1.1, ?_⟩
    rw [sumProductDigraph_adj]
    change ∑ i : Fin d, q.1 i * x.1 i = -q.2 + x.2
    dsimp only at hmem; rw [← hmem.2]; abel
  · rintro ⟨x₁, q₁⟩ _ ⟨x₂, q₂⟩ _ h
    obtain ⟨hq, hx⟩ := Prod.mk.inj h
    exact Prod.ext hx (emb.injective hq)
  · rintro ⟨u, x⟩ hmem
    rw [Digraph.mk_mem_interedges_iff] at hmem
    obtain ⟨q, hqH, rfl⟩ := Finset.mem_map.mp hmem.1
    refine ⟨(x, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem.2.1, hqH⟩, ?_⟩, rfl⟩
    have hadj := (sumProductDigraph_adj (emb q) x).mp hmem.2.2
    change ∑ i : Fin d, q.1 i * x.1 i = -q.2 + x.2 at hadj
    dsimp only; rw [hadj]; abel

private lemma abs_pairHyperplaneIncidenceCount_sub_le_of_isSpectralExpander
    {d n : ℕ} {F : Type*} [Field F] [Fintype F] {μ : ℝ}
    (hexp : (sumProductDigraph d n F).IsSpectralExpander (Fintype.card F ^ (d * n ^ 2)) μ)
    (P H₀ : Finset (SumProductVertex d n F)) :
    |(pairHyperplaneIncidenceCount P H₀ : ℝ) -
        ((#P : ℝ) * (#H₀ : ℝ)) / ((Fintype.card F : ℝ) ^ (n ^ 2))| ≤
      μ * Real.sqrt ((#P : ℝ) * (#H₀ : ℝ)) := by
  let emb : SumProductVertex d n F ↪ SumProductVertex d n F :=
    ⟨fun q ↦ (q.1, -q.2), fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (neg_inj.mp (Prod.mk.inj h).2)⟩
  have hmix := hexp.abs_card_interedges_sub_div_le_mul_sqrt_card (H₀.map emb) P
  rw [← pairHyperplaneIncidenceCount_eq_card_interedges P H₀, Finset.card_map,
    mul_comm (#H₀ : ℝ) (#P : ℝ), density_mul_eq_div_pow_sq] at hmix
  exact hmix

/-- Sharp parameter-pair point-hyperplane incidence bound in `M_n(F) ^ (d + 1)` over a finite
field `F` of order `q`: `|I(P, H₀) - |P| |H₀| / q ^ (n ^ 2)| ≤ q ^ (d * n ^ 2 - d * n / 2) *
√(|P| |H₀|)`. -/
theorem abs_pairHyperplaneIncidenceCount_sub_le_sharp {d n : ℕ} {F : Type*}
    [Field F] [Fintype F] (P H₀ : Finset (SumProductVertex d n F)) :
    |(pairHyperplaneIncidenceCount P H₀ : ℝ) -
        ((#P : ℝ) * (#H₀ : ℝ)) / ((Fintype.card F : ℝ) ^ (n ^ 2))| ≤
      (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - (d * n : ℝ) / 2) *
        Real.sqrt ((#P : ℝ) * (#H₀ : ℝ)) :=
  abs_pairHyperplaneIncidenceCount_sub_le_of_isSpectralExpander
    (sumProductDigraph_isSpectralExpander_sharp d n F) P H₀

private lemma exists_param_finset_of_forall_isHyperplane {d n : ℕ} {F : Type*}
    [Ring F] [Finite F] (P : Finset (SumProductVertex d n F))
    (H : Finset (Set (SumProductVertex d n F))) (hH : ∀ S ∈ H, IsHyperplane S) :
    ∃ H₀ : Finset (SumProductVertex d n F),
      hyperplaneIncidenceCount P H = pairHyperplaneIncidenceCount P H₀ ∧ #H₀ = #H := by
  classical
  cases nonempty_fintype F
  let H₀ : Finset (SumProductVertex d n F) := Finset.univ.filter fun q ↦ hyperplane q.1 q.2 ∈ H
  have himg : (H₀.image fun q ↦ hyperplane q.1 q.2) = H := by
    ext S
    simp only [H₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hq, hS⟩ ↦ hS ▸ hq,
      fun hS ↦ let ⟨A, B, hAB⟩ := isHyperplane_iff.mp (hH S hS); ⟨(A, B), hAB ▸ hS, hAB.symm⟩⟩
  exact ⟨H₀, by rw [← himg, hyperplaneIncidenceCount_image_hyperplane],
    by rw [← himg, Finset.card_image_of_injective H₀ hyperplane_injective]⟩

/-- Sharp point-hyperplane incidence bound for a finite set of points `P` and a finite set of
hyperplanes `H` in `M_n(F) ^ (d + 1)` over a finite field `F` of order `q`. -/
theorem abs_hyperplaneIncidenceCount_sub_le_sharp {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : Finset (SumProductVertex d n F))
    (H : Finset (Set (SumProductVertex d n F)))
    (hH : ∀ S ∈ H, IsHyperplane S) :
    |(hyperplaneIncidenceCount P H : ℝ) -
        ((#P : ℝ) * (#H : ℝ)) / ((Fintype.card F : ℝ) ^ (n ^ 2))| ≤
      (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - (d * n : ℝ) / 2) *
        Real.sqrt ((#P : ℝ) * (#H : ℝ)) := by
  obtain ⟨H₀, hinc, hcard⟩ := exists_param_finset_of_forall_isHyperplane P H hH
  rw [hinc, ← hcard]
  exact abs_pairHyperplaneIncidenceCount_sub_le_sharp P H₀

/-- Point-hyperplane incidence bound in `M_n(F) ^ (d + 1)` with spectral exponent
`d * n ^ 2 - (d - 1) * n / 2 - 1 / 2` and constant `1`. -/
theorem abs_hyperplaneIncidenceCount_sub_le {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : Finset (SumProductVertex d n F))
    (H : Finset (Set (SumProductVertex d n F)))
    (hH : ∀ S ∈ H, IsHyperplane S) :
    |(hyperplaneIncidenceCount P H : ℝ) -
        ((#P : ℝ) * (#H : ℝ)) / ((Fintype.card F : ℝ) ^ (n ^ 2))| ≤
      (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2) *
        Real.sqrt ((#P : ℝ) * (#H : ℝ)) := by
  obtain ⟨H₀, hinc, hcard⟩ := exists_param_finset_of_forall_isHyperplane P H hH
  rw [hinc, ← hcard]
  exact abs_pairHyperplaneIncidenceCount_sub_le_of_isSpectralExpander
    (sumProductDigraph_isSpectralExpander d n F) P H₀

private def pairToVertexOne (n : ℕ) (F : Type*) :
    (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) ↪ SumProductVertex 1 n F where
  toFun p := (fun _ ↦ p.1, p.2)
  inj' _ _ h := Prod.ext (congrFun (Prod.mk.inj h).1 0) (Prod.mk.inj h).2

private lemma pairIncidenceCount_eq_pairHyperplane_one {n : ℕ} {F : Type*} [Semiring F]
    (P L₀ : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)) :
    pairIncidenceCount P L₀ =
      pairHyperplaneIncidenceCount (P.map (pairToVertexOne n F))
        (L₀.map (pairToVertexOne n F)) := by
  classical
  rw [pairIncidenceCount_def, pairHyperplaneIncidenceCount_def]
  refine Finset.card_bij
    (fun p _ ↦ (pairToVertexOne n F p.1, pairToVertexOne n F p.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hmem
    rw [Finset.mem_filter, Finset.mem_product] at hmem
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_map_of_mem _ hmem.1.1, Finset.mem_map_of_mem _ hmem.1.2⟩, ?_⟩
    change (∑ _ : Fin 1, y.1 * x.1) + y.2 = x.2
    rw [Fin.sum_univ_one]; exact hmem.2
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    exact Prod.ext ((pairToVertexOne n F).injective (Prod.mk.inj h).1)
      ((pairToVertexOne n F).injective (Prod.mk.inj h).2)
  · rintro ⟨u, v⟩ hmem
    rw [Finset.mem_filter, Finset.mem_product] at hmem
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_map.mp hmem.1.1
    obtain ⟨y, hyL, rfl⟩ := Finset.mem_map.mp hmem.1.2
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxP, hyL⟩, ?_⟩, rfl⟩
    have h2 : (∑ _ : Fin 1, y.1 * x.1) + y.2 = x.2 := hmem.2
    simpa [Fin.sum_univ_one] using h2

/-- Sharp parameter-pair point-line incidence bound in `M_n(F) × M_n(F)` over any finite field
`F` of order `q`: `|I(P, L₀) - |P| |L₀| / q ^ (n ^ 2)| ≤ q ^ (n ^ 2 - n / 2) * √(|P| |L₀|)`. -/
theorem abs_pairIncidenceCount_sub_le_sharp {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (P L₀ : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)) :
    |(pairIncidenceCount P L₀ : ℝ) -
        ((#P : ℝ) * (#L₀ : ℝ)) / ((Fintype.card F : ℝ) ^ (n ^ 2))| ≤
      (Fintype.card F : ℝ) ^ ((n ^ 2 : ℝ) - (n : ℝ) / 2) *
        Real.sqrt ((#P : ℝ) * (#L₀ : ℝ)) := by
  have h := abs_pairHyperplaneIncidenceCount_sub_le_sharp
    (P.map (pairToVertexOne n F)) (L₀.map (pairToVertexOne n F))
  rw [← pairIncidenceCount_eq_pairHyperplane_one P L₀, Finset.card_map, Finset.card_map] at h
  simpa only [Nat.cast_one, one_mul] using h

private lemma exists_param_finset_of_forall_isMatrixLine {n : ℕ} {F : Type*} [Ring F] [Finite F]
    (P : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    (L : Finset (Set (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)))
    (hL : ∀ l ∈ L, IsMatrixLine l) :
    ∃ L₀ : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F),
      incidenceCount P L = pairIncidenceCount P L₀ ∧ #L₀ = #L := by
  classical
  cases nonempty_fintype F
  let L₀ : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :=
    Finset.univ.filter fun q ↦ matrixLine q.1 q.2 ∈ L
  have himg : (L₀.image fun q ↦ matrixLine q.1 q.2) = L := by
    ext l
    simp only [L₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hq, hl⟩ ↦ hl ▸ hq,
      fun hl ↦ let ⟨A, B, hAB⟩ := isMatrixLine_iff.mp (hL l hl); ⟨(A, B), hAB ▸ hl, hAB.symm⟩⟩
  exact ⟨L₀, by rw [← himg, incidenceCount_image_matrixLine],
    by rw [← himg, Finset.card_image_of_injective L₀ matrixLine_injective]⟩

/-- Sharp point-line incidence bound for a finite set of points `P` and a finite set of matrix
lines `L` in `M_n(F) × M_n(F)` over any finite field `F` of order `q`. -/
theorem abs_incidenceCount_sub_le_sharp {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : Finset (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    (L : Finset (Set (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)))
    (hL : ∀ l ∈ L, IsMatrixLine l) :
    |(incidenceCount P L : ℝ) -
        ((#P : ℝ) * (#L : ℝ)) / ((Fintype.card F : ℝ) ^ (n ^ 2))| ≤
      (Fintype.card F : ℝ) ^ ((n ^ 2 : ℝ) - (n : ℝ) / 2) *
        Real.sqrt ((#P : ℝ) * (#L : ℝ)) := by
  obtain ⟨L₀, hinc, hcard⟩ := exists_param_finset_of_forall_isMatrixLine P L hL
  rw [hinc, ← hcard]
  exact abs_pairIncidenceCount_sub_le_sharp P L₀

/-- Sharp two-sided point-line incidence bound in `M_2(F) × M_2(F)` over a finite field `F` of
order `q`, with error term `q ^ 3 * √(|P| |L|)`. -/
theorem abs_incidenceCount_fin_two_sub_le_pow_three {F : Type*} [Field F] [Fintype F]
    (P : Finset (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F))
    (L : Finset (Set (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)))
    (hL : ∀ l ∈ L, IsMatrixLine l) :
    |(incidenceCount P L : ℝ) -
        ((#P : ℝ) * (#L : ℝ)) / ((Fintype.card F : ℝ) ^ 4)| ≤
      (Fintype.card F : ℝ) ^ 3 * Real.sqrt ((#P : ℝ) * (#L : ℝ)) := by
  have h := abs_incidenceCount_sub_le_sharp P L hL
  rw [show (2 ^ 2 : ℕ) = 4 by norm_num,
    show (((2 : ℕ) ^ 2 : ℝ) - ((2 : ℕ) : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h
  exact h

private lemma pow_three_le_sqrt_two_mul_rpow_seven_div_two {F : Type*} [Field F] [Fintype F] :
    (Fintype.card F : ℝ) ^ 3 ≤ Real.sqrt 2 * (Fintype.card F : ℝ) ^ ((7 : ℝ) / 2) := by
  have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hpow : (Fintype.card F : ℝ) ^ 3 ≤ (Fintype.card F : ℝ) ^ ((7 : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  calc (Fintype.card F : ℝ) ^ 3
      ≤ 1 * (Fintype.card F : ℝ) ^ ((7 : ℝ) / 2) := by linarith
    _ ≤ Real.sqrt 2 * (Fintype.card F : ℝ) ^ ((7 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hsqrt2 (by positivity)

/-- Upper bound on parameter-pair point-line incidences in `M_2(F) × M_2(F)` over any finite
field `F` of order `q`: `I(P, L₀) ≤ |P| |L₀| / q ^ 4 + √2 * q ^ (7 / 2) * √(|P| |L₀|)`. -/
theorem pairIncidenceCount_fin_two_le {F : Type*} [Field F] [Fintype F]
    (P L₀ : Finset (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)) :
    (pairIncidenceCount P L₀ : ℝ) ≤
      ((#P : ℝ) * (#L₀ : ℝ)) / ((Fintype.card F : ℝ) ^ 4) +
        Real.sqrt 2 * (Fintype.card F : ℝ) ^ ((7 : ℝ) / 2) *
          Real.sqrt ((#P : ℝ) * (#L₀ : ℝ)) := by
  have habs := abs_pairIncidenceCount_sub_le_sharp P L₀
  rw [show (2 ^ 2 : ℕ) = 4 by norm_num,
    show (((2 : ℕ) ^ 2 : ℝ) - ((2 : ℕ) : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at habs
  have hsub := (le_abs_self _).trans habs
  have herr := mul_le_mul_of_nonneg_right
    (pow_three_le_sqrt_two_mul_rpow_seven_div_two (F := F))
    (Real.sqrt_nonneg ((#P : ℝ) * (#L₀ : ℝ)))
  linarith

/-- Point-line incidence bound in `M_2(F) × M_2(F)` over any finite field `F` of order `q`: for
every finite set of points `P` and finite set of matrix lines `L`,
`I(P, L) ≤ |P| |L| / q ^ 4 + √2 * q ^ (7 / 2) * √(|P| |L|)`. -/
theorem incidenceCount_fin_two_le {F : Type*} [Field F] [Fintype F]
    (P : Finset (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F))
    (L : Finset (Set (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)))
    (hL : ∀ l ∈ L, IsMatrixLine l) :
    (incidenceCount P L : ℝ) ≤
      ((#P : ℝ) * (#L : ℝ)) / ((Fintype.card F : ℝ) ^ 4) +
        Real.sqrt 2 * (Fintype.card F : ℝ) ^ ((7 : ℝ) / 2) *
          Real.sqrt ((#P : ℝ) * (#L : ℝ)) := by
  obtain ⟨L₀, hinc, hcard⟩ := exists_param_finset_of_forall_isMatrixLine P L hL
  rw [hinc, ← hcard]
  exact pairIncidenceCount_fin_two_le P L₀

end IncidenceBounds

/-! ### Intended-Domain Joint Non-Vacuity Check -/

section NonVacuity

/-- Concrete non-degenerate point-line configuration in `M_2(ZMod 3) × M_2(ZMod 3)` with
non-diagonal slope `Matrix.single 0 1 1` and identity slope `1`, witnessing joint satisfiability
of all hypotheses and conclusions of `incidenceCount_fin_two_le`. -/
theorem intended_domain_nonvacuity_zmod3 :
    ∃ (P : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3) × Matrix (Fin 2) (Fin 2) (ZMod 3)))
      (L : Finset (Set (Matrix (Fin 2) (Fin 2) (ZMod 3) × Matrix (Fin 2) (Fin 2) (ZMod 3)))),
      (∀ l ∈ L, IsMatrixLine l) ∧ 1 < #P ∧ 1 < #L ∧ 0 < incidenceCount P L ∧
      (incidenceCount P L : ℝ) ≤
        ((#P : ℝ) * (#L : ℝ)) / ((Fintype.card (ZMod 3) : ℝ) ^ 4) +
          Real.sqrt 2 * (Fintype.card (ZMod 3) : ℝ) ^ ((7 : ℝ) / 2) *
            Real.sqrt ((#P : ℝ) * (#L : ℝ)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let slope₀ : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.single 0 1 1
  let p₁ : Matrix (Fin 2) (Fin 2) (ZMod 3) × Matrix (Fin 2) (Fin 2) (ZMod 3) := (0, 0)
  let p₂ : Matrix (Fin 2) (Fin 2) (ZMod 3) × Matrix (Fin 2) (Fin 2) (ZMod 3) := (1, slope₀)
  let l₁ := matrixLine slope₀ 0
  let l₂ := matrixLine (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0
  have hp_ne : p₁ ≠ p₂ := fun h ↦ by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) ↦ M 0 0) (Prod.mk.inj h).1
  have hl_ne : l₁ ≠ l₂ := fun h ↦ by
    have hsl : slope₀ = 1 := (Prod.mk.inj (matrixLine_injective h)).1
    simpa [slope₀] using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) ↦ M 0 0) hsl
  let P := Finset.cons p₁ {p₂} (Finset.notMem_singleton.mpr hp_ne)
  let L := Finset.cons l₁ {l₂} (Finset.notMem_singleton.mpr hl_ne)
  have hL : ∀ l ∈ L, IsMatrixLine l := fun l hl ↦ by
    rcases Finset.mem_cons.mp hl with rfl | hl₂
    · exact isMatrixLine_iff.mpr ⟨slope₀, 0, rfl⟩
    · rw [Finset.mem_singleton.mp hl₂]; exact isMatrixLine_iff.mpr ⟨1, 0, rfl⟩
  have hcardP : #P = 2 := by rw [Finset.card_cons, Finset.card_singleton]
  have hcardL : #L = 2 := by rw [Finset.card_cons, Finset.card_singleton]
  have hinc_pos : 0 < incidenceCount P L := by
    classical
    rw [incidenceCount_def, Finset.card_pos]
    exact ⟨(p₂, l₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_cons.mpr (Or.inr (Finset.mem_singleton_self p₂)),
        Finset.mem_cons_self l₁ {l₂}⟩, by simp [p₂, l₁]⟩⟩
  exact ⟨P, L, hL, by omega, by omega, hinc_pos, incidenceCount_fin_two_le P L hL⟩

/-- Concrete non-degenerate point-hyperplane configuration in `SumProductVertex 2 2 (ZMod 3)`
(`d = 2, n = 2`, odd prime field `ZMod 3`) with non-diagonal slope `Matrix.single 0 1 1` and
identity slope `1`, witnessing joint satisfiability of all hypotheses and conclusions of
`abs_hyperplaneIncidenceCount_sub_le` and `abs_hyperplaneIncidenceCount_sub_le_sharp`. -/
theorem intended_domain_nonvacuity_hyperplane_zmod3 :
    ∃ (P : Finset (SumProductVertex 2 2 (ZMod 3)))
      (H : Finset (Set (SumProductVertex 2 2 (ZMod 3)))),
      (∀ S ∈ H, IsHyperplane S) ∧ 1 < #P ∧ 1 < #H ∧ 0 < hyperplaneIncidenceCount P H ∧
      |(hyperplaneIncidenceCount P H : ℝ) -
          ((#P : ℝ) * (#H : ℝ)) / ((Fintype.card (ZMod 3) : ℝ) ^ (2 ^ 2))| ≤
        (Fintype.card (ZMod 3) : ℝ) ^ ((2 * 2 ^ 2 : ℝ) - ((2 - 1 : ℝ) * 2 / 2) - 1 / 2) *
          Real.sqrt ((#P : ℝ) * (#H : ℝ)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let slope₀ : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.single 0 1 1
  let A₁ : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 3) := fun _ ↦ slope₀
  let A₂ : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 3) := fun _ ↦ 1
  let p₁ : SumProductVertex 2 2 (ZMod 3) := (fun _ ↦ 0, 0)
  let p₂ : SumProductVertex 2 2 (ZMod 3) := (fun i ↦ if i = 0 then 1 else 0, slope₀)
  let h₁ := hyperplane A₁ 0
  let h₂ := hyperplane A₂ 0
  have hp_ne : p₁ ≠ p₂ := fun h ↦ by
    simpa [p₁, p₂] using
      congrArg (fun p : SumProductVertex 2 2 (ZMod 3) ↦ p.1 0 0 0) h
  have hh_ne : h₁ ≠ h₂ := fun h ↦ by
    have hA : A₁ = A₂ := (Prod.mk.inj (hyperplane_injective h)).1
    simpa [A₁, A₂, slope₀] using
      congrArg (fun A : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 3) ↦ A 0 0 0) hA
  let P := Finset.cons p₁ {p₂} (Finset.notMem_singleton.mpr hp_ne)
  let H := Finset.cons h₁ {h₂} (Finset.notMem_singleton.mpr hh_ne)
  have hH : ∀ S ∈ H, IsHyperplane S := fun S hS ↦ by
    rcases Finset.mem_cons.mp hS with rfl | hS₂
    · exact isHyperplane_iff.mpr ⟨A₁, 0, rfl⟩
    · rw [Finset.mem_singleton.mp hS₂]; exact isHyperplane_iff.mpr ⟨A₂, 0, rfl⟩
  have hcardP : #P = 2 := by rw [Finset.card_cons, Finset.card_singleton]
  have hcardH : #H = 2 := by rw [Finset.card_cons, Finset.card_singleton]
  have hp₂h₁ : p₂ ∈ h₁ := by
    rw [mem_hyperplane_iff, Fin.sum_univ_two]
    simp [A₁]
  have hinc_pos : 0 < hyperplaneIncidenceCount P H := by
    classical
    rw [hyperplaneIncidenceCount_def, Finset.card_pos]
    exact ⟨(p₂, h₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_cons.mpr (Or.inr (Finset.mem_singleton_self p₂)),
        Finset.mem_cons_self h₁ {h₂}⟩, hp₂h₁⟩⟩
  exact ⟨P, H, hH, by omega, by omega, hinc_pos, abs_hyperplaneIncidenceCount_sub_le P H hH⟩

end NonVacuity

end Papers.arxiv_2106_03319

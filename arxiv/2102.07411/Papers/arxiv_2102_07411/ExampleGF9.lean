module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Elia, "On the Fiber Characters of
   $\mathbb F^*_{p^m}$ and related Polynomial Algebras", arXiv:2102.07411,
   https://arxiv.org/abs/2102.07411. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2102_07411.CharFibers
public import Papers.arxiv_2102_07411.QuotientAlgebra

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Worked Example 1 ($\mathbb F_9$) and Fiber-Permutation Counterexample

This module formalizes Example 1 ($\mathbb F_9 = \mathbb F_3[z] / \langle z^2 + z + 2 \rangle$,
Cases 1 and 2) from Section 3.1 of Michele Elia, *On the Fiber Characters of $\mathbb F^*_{p^m}$
and related Polynomial Algebras* (`arXiv:2102.07411v1`), together with the complete quotient-algebra
multiplication tables in `CharPolyQuotient 3 2`, the six off-diagonal errata inequalities in
Case 2 (`main.tex`, lines 428–434), and the permuted-partition counterexample clarifying that the
abstract partition characterization (`main.tex`, lines 75–79) holds only up to fiber permutation
rather than for ordered character fibers.

## Main declarations

- **Finite-image characterization of character fibers**:
  `Papers.arxiv_2102_07411.charFiber_eq_image_range`.
- **Field $\mathbb F_9 = \mathbb F_3[z] / \langle z^2 + z + 2 \rangle$ and primitive generator**:
  `Papers.arxiv_2102_07411.gf9Poly`, `gf9Poly_def`, `monic_gf9Poly`, `natDegree_gf9Poly`,
  `irreducible_gf9Poly`, `instFactIrreducibleGF9Poly`, `GF9`, `instFintypeGF9`, `instCharPGF9`,
  `natCard_gf9`, `gf9_finrank`, `gf9Root`, `gf9Root_def`, `gf9Root_sq_add_add_two`,
  `gf9Root_pow_two` through `gf9Root_pow_eight`, `gf9Root_ne_zero`, `gf9Gen`, `gf9Gen_def`,
  `val_gf9Gen`, `orderOf_gf9Gen`, `gf9Gen_zpowers`.
- **Example 1, Case 1 ($\mathbb F_9$, $n = 2, s = 4$)**:
  `gf9_dvd_two`, `gf9_case1_charFiber_zero`, `gf9_case1_charFiber_one`, `gf9_case1_q1`,
  `gf9_case1_q2`, `gf9_case1_q1_mul_q1`, `gf9_case1_q1_mul_q2`, `gf9_case1_q2_mul_q2`.
- **Example 1, Case 2 ($\mathbb F_9$, $n = 4, s = 2$), table errata, and permutation
  counterexample**:
  `gf9_dvd_four`, `gf9_case2_charFiber_zero` through `gf9_case2_charFiber_three`,
  `gf9_case2_q1` through `gf9_case2_q4`, `gf9_case2_q1_mul_q1` through `gf9_case2_q4_mul_q4`,
  `gf9_case2_q2_mul_q3_ne_table`, `gf9_case2_q3_mul_q2_ne_table`,
  `gf9_case2_q2_mul_q4_ne_table`, `gf9_case2_q4_mul_q2_ne_table`,
  `gf9_case2_q3_mul_q4_ne_table`, `gf9_case2_q4_mul_q3_ne_table`,
  `gf9_case2_permuted_partition_counterexample`.

## Source correspondence

- Section 3.1, Example 1 (`main.tex`, lines 357–442): `gf9Poly` through
  `gf9_case2_q4_mul_q3_ne_table`.
- Abstract (`main.tex`, lines 75–79) and Example 1, Case 2 (`main.tex`, lines 418–435):
  `gf9_case2_permuted_partition_counterexample`.

## Formalization Notes

In `arXiv:2102.07411v1`, Section 3.1, Example 1, Case 2 (`main.tex`, lines 428–434), all six
off-diagonal entries among $\{q_2, q_3, q_4\}$ in rows 2–4 of the $4 \times 4$ multiplication
table repeat `[0, 0, 1, 0, 1]` ($q_2 + q_4$) and `[0, 0, 1, 1, 0]` ($q_2 + q_3$) from row 1. In
`CharPolyQuotient 3 2`, the actual products are $q_2 q_3 = q_1 + q_4$ (`[0, 1, 0, 0, 1]`,
`gf9_case2_q2_mul_q3`), $q_2 q_4 = q_1 + q_3$ (`[0, 1, 0, 1, 0]`, `gf9_case2_q2_mul_q4`), and
$q_3 q_4 = q_1 + q_2$ (`[0, 1, 1, 0, 0]`, `gf9_case2_q3_mul_q4`); the inequalities with all six
tabulated vectors are proved in `gf9_case2_q2_mul_q3_ne_table`, `gf9_case2_q3_mul_q2_ne_table`,
`gf9_case2_q2_mul_q4_ne_table`, `gf9_case2_q4_mul_q2_ne_table`,
`gf9_case2_q3_mul_q4_ne_table`, and `gf9_case2_q4_mul_q3_ne_table`.
-/

public section

namespace Papers.arxiv_2102_07411

open Function Polynomial

/-! ### Explicit finite-image helper and $\mathbb F_9$ reduction lemmas -/

/-- Explicit finite-image formula for the $k$-th character fiber of a generator `γ` of `Fˣ`. -/
theorem charFiber_eq_image_range {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    charFiber γ hγ hn k =
      ↑((Finset.range ((Nat.card F - 1) / n)).image
        fun t : ℕ ↦ (γ : F) ^ (n * t + (k : ℕ))) := by
  let g : ℕ → F := fun t ↦ (γ : F) ^ (n * t + (k : ℕ))
  have hinj : Set.InjOn g (Finset.range ((Nat.card F - 1) / n)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have hns : n * ((Nat.card F - 1) / n) = Nat.card F - 1 := Nat.mul_div_cancel' hn
    have hk := k.isLt
    have hlt₁ : n * t₁ + (k : ℕ) < orderOf γ := by
      rw [orderOf_eq_natCard_sub_one hγ]; nlinarith
    have hlt₂ : n * t₂ + (k : ℕ) < orderOf γ := by
      rw [orderOf_eq_natCard_sub_one hγ]; nlinarith
    have hexp := pow_injOn_Iio_orderOf hlt₁ hlt₂ (Units.ext (by simpa [g] using heq))
    exact Nat.eq_of_mul_eq_mul_left (pos_of_dvd_natCard_sub_one hn) (Nat.add_right_cancel hexp)
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_).symm
  · intro β hβ
    rw [Finset.mem_coe, Finset.mem_image] at hβ
    obtain ⟨t, _, rfl⟩ := hβ
    have hu : (γ ^ n) ^ t ∈ Units.nthPowerSubgroup F n := by
      rw [nthPowerSubgroup_eq_zpowers_pow hγ]
      exact Subgroup.mem_zpowers_iff.mpr ⟨t, rfl⟩
    have hmem := mul_mem_charFiber_of_mem_nthPowerSubgroup' (pow_gen_mem_charFiber γ hγ hn k) hu
    rwa [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_add, add_comm]
      at hmem
  · rw [ncard_charFiber γ hγ hn k, Set.ncard_coe_finset,
      Finset.card_image_of_injOn hinj, Finset.card_range]

private lemma elemMonomial_three_two {F : Type*} [Field F] [Finite F] [Algebra (ZMod 3) F]
    (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hm : Module.finrank (ZMod 3) F = 2)
    {a₀ a₁ : ℕ} (h₀ : a₀ < 3) (h₁ : a₁ < 3) {β : F} (hβ : (a₀ : F) + (a₁ : F) * (γ : F) = β) :
    elemMonomial 3 γ hγ hm β = MvPolynomial.X 0 ^ a₀ * MvPolynomial.X 1 ^ a₁ := by
  let c : Fin 2 → ZMod 3 := ![(a₀ : ZMod 3), (a₁ : ZMod 3)]
  have hc₀ : (c 0).val = a₀ := ZMod.val_natCast_of_lt h₀
  have hc₁ : (c 1).val = a₁ := ZMod.val_natCast_of_lt h₁
  have hcoords : powerCoords 3 γ hγ hm β = c := by
    apply powerCoords_eq_of_sum_val_nsmul
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, hc₀, hc₁, nsmul_eq_mul, mul_one]
    exact hβ
  rw [elemMonomial_eq_prod, hcoords, Fin.prod_univ_two, hc₀, hc₁]

private lemma mk32_X_pow_three (i : Fin 2) :
    charPolyQuotientMk 3 2 (MvPolynomial.X i) ^ 3 = 1 :=
  charPolyQuotientMk_X_pow 3 i

private lemma mk32_X_pow_four (i : Fin 2) :
    charPolyQuotientMk 3 2 (MvPolynomial.X i) ^ 4 =
      charPolyQuotientMk 3 2 (MvPolynomial.X i) := by
  rw [show 4 = 3 + 1 by rfl, pow_add, mk32_X_pow_three, one_mul, pow_one]

/-! ### Example 1: $\mathbb F_9 = \mathbb F_3[z] / \langle z^2 + z + 2 \rangle$ -/

section GF9Setup

/-- The primitive quadratic polynomial $z^2 + z + 2 \in \mathbb F_3[z]$ defining $\mathbb F_9$. -/
noncomputable def gf9Poly : (ZMod 3)[X] := X ^ 2 + X + 2

/-- Defining polynomial expression for `gf9Poly`. -/
theorem gf9Poly_def : gf9Poly = X ^ 2 + X + 2 := by rw [gf9Poly]

/-- `gf9Poly` is monic over `ZMod 3`. -/
theorem monic_gf9Poly : gf9Poly.Monic := by
  rw [gf9Poly_def]; monicity!

/-- `gf9Poly` has degree `2`. -/
theorem natDegree_gf9Poly : gf9Poly.natDegree = 2 := by
  rw [gf9Poly_def]; compute_degree!

/-- `gf9Poly` is irreducible over `ZMod 3`. -/
theorem irreducible_gf9Poly : Irreducible gf9Poly := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_gf9Poly]; decide
  · intro x
    rw [IsRoot.def, gf9Poly_def]
    simp only [eval_add, eval_pow, eval_X, eval_ofNat]
    fin_cases x <;> decide

/-- `Fact` instance recording the irreducibility of `gf9Poly`. -/
scoped instance instFactIrreducibleGF9Poly : Fact (Irreducible gf9Poly) := ⟨irreducible_gf9Poly⟩

/-- The finite field $\mathbb F_9 = \mathbb F_3[z] / \langle z^2 + z + 2 \rangle$. -/
abbrev GF9 : Type := AdjoinRoot gf9Poly

/-- `Fintype` structure on `GF9` induced by its canonical power basis over `ZMod 3`. -/
noncomputable scoped instance instFintypeGF9 : Fintype GF9 :=
  Module.fintypeOfFintype (AdjoinRoot.powerBasis' monic_gf9Poly).basis

/-- `GF9` has characteristic `3`. -/
scoped instance instCharPGF9 : CharP GF9 3 :=
  (Algebra.charP_iff (ZMod 3) GF9 3).mp (ZMod.charP 3)

/-- `GF9` has cardinality $3^2 = 9$. -/
theorem natCard_gf9 : Nat.card GF9 = 3 ^ 2 := by
  rw [Nat.card_eq_fintype_card, Module.card_fintype (AdjoinRoot.powerBasis' monic_gf9Poly).basis,
    AdjoinRoot.powerBasis'_dim, ZMod.card, Fintype.card_fin, natDegree_gf9Poly]

/-- The extension degree of `GF9` over `ZMod 3` is `2`. -/
theorem gf9_finrank : Module.finrank (ZMod 3) GF9 = 2 :=
  finrank_zmod_eq_of_natCard 3 natCard_gf9

/-- The distinguished root $\alpha \in \mathbb F_9$ of $z^2 + z + 2$. -/
noncomputable def gf9Root : GF9 := AdjoinRoot.root gf9Poly

/-- Defining expression for `gf9Root`. -/
theorem gf9Root_def : gf9Root = AdjoinRoot.root gf9Poly := by rw [gf9Root]

/-- Defining relation $\alpha^2 + \alpha + 2 = 0$ in `GF9`. -/
theorem gf9Root_sq_add_add_two : gf9Root ^ 2 + gf9Root + 2 = 0 := by
  simpa [gf9Root_def, gf9Poly_def] using AdjoinRoot.eval₂_root gf9Poly

/-- Power-table identity $\alpha^2 = 1 + 2\alpha$ in `GF9`. -/
theorem gf9Root_pow_two : gf9Root ^ 2 = 1 + 2 * gf9Root := by
  have h3 : (3 : GF9) = 0 := CharP.cast_eq_zero GF9 3
  linear_combination gf9Root_sq_add_add_two - (1 + gf9Root) * h3

/-- Power-table identity $\alpha^3 = 2 + 2\alpha$ in `GF9`. -/
theorem gf9Root_pow_three : gf9Root ^ 3 = 2 + 2 * gf9Root := by
  have h3 : (3 : GF9) = 0 := CharP.cast_eq_zero GF9 3
  calc gf9Root ^ 3
      = gf9Root * gf9Root ^ 2 := by ring
    _ = gf9Root * (1 + 2 * gf9Root) := by rw [gf9Root_pow_two]
    _ = gf9Root + 2 * gf9Root ^ 2 := by ring
    _ = gf9Root + 2 * (1 + 2 * gf9Root) := by rw [gf9Root_pow_two]
    _ = 2 + 2 * gf9Root := by linear_combination gf9Root * h3

/-- Power-table identity $\alpha^4 = 2$ in `GF9`. -/
theorem gf9Root_pow_four : gf9Root ^ 4 = 2 := by
  have h3 : (3 : GF9) = 0 := CharP.cast_eq_zero GF9 3
  have hsq : gf9Root ^ 4 = (gf9Root ^ 2) ^ 2 := by ring
  rw [hsq, gf9Root_pow_two]
  have hsq2 : (1 + 2 * gf9Root) ^ 2 = 1 + 4 * gf9Root + 4 * gf9Root ^ 2 := by ring
  rw [hsq2, gf9Root_pow_two]
  linear_combination (1 + 4 * gf9Root) * h3

/-- Power-table identity $\alpha^5 = 2\alpha$ in `GF9`. -/
theorem gf9Root_pow_five : gf9Root ^ 5 = 2 * gf9Root := by
  rw [show 5 = 4 + 1 by rfl, pow_add, gf9Root_pow_four, pow_one]

/-- Power-table identity $\alpha^6 = 2 + \alpha$ in `GF9`. -/
theorem gf9Root_pow_six : gf9Root ^ 6 = 2 + gf9Root := by
  have h3 : (3 : GF9) = 0 := CharP.cast_eq_zero GF9 3
  rw [show 6 = 4 + 2 by rfl, pow_add, gf9Root_pow_four, gf9Root_pow_two]
  linear_combination gf9Root * h3

/-- Power-table identity $\alpha^7 = 1 + \alpha$ in `GF9`. -/
theorem gf9Root_pow_seven : gf9Root ^ 7 = 1 + gf9Root := by
  have h3 : (3 : GF9) = 0 := CharP.cast_eq_zero GF9 3
  rw [show 7 = 4 + 3 by rfl, pow_add, gf9Root_pow_four, gf9Root_pow_three]
  linear_combination (1 + gf9Root) * h3

/-- Power-table identity $\alpha^8 = 1$ in `GF9`. -/
theorem gf9Root_pow_eight : gf9Root ^ 8 = 1 := by
  have h3 : (3 : GF9) = 0 := CharP.cast_eq_zero GF9 3
  rw [show 8 = 4 + 4 by rfl, pow_add, gf9Root_pow_four]
  linear_combination h3

/-- The root `gf9Root` is nonzero in `GF9`. -/
theorem gf9Root_ne_zero : gf9Root ≠ 0 := by
  intro h
  have h8 := gf9Root_pow_eight
  rw [h, zero_pow (by decide)] at h8
  exact zero_ne_one h8

/-- The primitive generator $\alpha \in \mathbb F_9^\times$ as a unit of `GF9`. -/
noncomputable def gf9Gen : GF9ˣ := Units.mk0 gf9Root gf9Root_ne_zero

/-- Defining expression for `gf9Gen`. -/
theorem gf9Gen_def : gf9Gen = Units.mk0 gf9Root gf9Root_ne_zero := by rw [gf9Gen]

@[simp, grind =]
theorem val_gf9Gen : (gf9Gen : GF9) = gf9Root := by rw [gf9Gen_def]; rfl

/-- `gf9Gen` has multiplicative order `8` in `GF9ˣ`. -/
theorem orderOf_gf9Gen : orderOf gf9Gen = 8 := by
  have hpow8 : gf9Gen ^ 8 = 1 := Units.ext (by simp [gf9Root_pow_eight])
  have hne4 : gf9Gen ^ 4 ≠ 1 := by
    intro h4
    have hv : (gf9Gen : GF9) ^ 4 = 1 := by simpa using congrArg (Units.val : GF9ˣ → GF9) h4
    rw [val_gf9Gen, gf9Root_pow_four] at hv
    exact one_ne_zero (by linear_combination hv : (1 : GF9) = 0)
  rw [orderOf_eq_iff (by decide : 0 < 8)]
  refine ⟨hpow8, fun m hm8 hm0 hpowm ↦ ?_⟩
  set d := orderOf gf9Gen
  have hd_pos : 0 < d := orderOf_pos gf9Gen
  have hd_le : d ≤ m := orderOf_le_of_pow_eq_one hm0 hpowm
  have hd_dvd8 : d ∣ 8 := orderOf_dvd_of_pow_eq_one hpow8
  have hd_le7 : d ≤ 7 := by omega
  have hd_dvd4 : d ∣ 4 := by interval_cases d <;> simp_all
  obtain ⟨k, hk⟩ := hd_dvd4
  apply hne4
  rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]

/-- `gf9Gen` generates the entire multiplicative group `GF9ˣ`. -/
theorem gf9Gen_zpowers : Subgroup.zpowers gf9Gen = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, orderOf_gf9Gen, natCard_units, natCard_gf9]
  decide

/-- `2` divides `Nat.card GF9 - 1 = 8`. -/
theorem gf9_dvd_two : 2 ∣ Nat.card GF9 - 1 := by rw [natCard_gf9]; decide

/-- `4` divides `Nat.card GF9 - 1 = 8`. -/
theorem gf9_dvd_four : 4 ∣ Nat.card GF9 - 1 := by rw [natCard_gf9]; decide

private lemma gf9_elemMonomial_pow_zero :
    elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank ((gf9Gen : GF9) ^ 0) = MvPolynomial.X 0 := by
  simpa using elemMonomial_three_two gf9Gen gf9Gen_zpowers gf9_finrank (a₀ := 1) (a₁ := 0)
    (by decide) (by decide) (by simp)

private lemma gf9_elemMonomial_pow_one :
    elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank ((gf9Gen : GF9) ^ 1) = MvPolynomial.X 1 := by
  simpa using elemMonomial_three_two gf9Gen gf9Gen_zpowers gf9_finrank (a₀ := 0) (a₁ := 1)
    (by decide) (by decide) (by simp)

private lemma gf9_elemMonomial_pow_two :
    elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank ((gf9Gen : GF9) ^ 2) =
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  simpa using elemMonomial_three_two gf9Gen gf9Gen_zpowers gf9_finrank (a₀ := 1) (a₁ := 2)
    (by decide) (by decide) (by simp [gf9Root_pow_two])

private lemma gf9_elemMonomial_pow_three :
    elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank ((gf9Gen : GF9) ^ 3) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 :=
  elemMonomial_three_two gf9Gen gf9Gen_zpowers gf9_finrank (a₀ := 2) (a₁ := 2)
    (by decide) (by decide) (by simp [gf9Root_pow_three])

private lemma gf9_elemMonomial_pow_four :
    elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank ((gf9Gen : GF9) ^ 4) =
      MvPolynomial.X 0 ^ 2 := by
  simpa using elemMonomial_three_two gf9Gen gf9Gen_zpowers gf9_finrank (a₀ := 2) (a₁ := 0)
    (by decide) (by decide) (by simp [gf9Root_pow_four])

private lemma gf9_elemMonomial_pow_five :
    elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank ((gf9Gen : GF9) ^ 5) =
      MvPolynomial.X 1 ^ 2 := by
  simpa using elemMonomial_three_two gf9Gen gf9Gen_zpowers gf9_finrank (a₀ := 0) (a₁ := 2)
    (by decide) (by decide) (by simp [gf9Root_pow_five])

private lemma gf9_elemMonomial_pow_six :
    elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank ((gf9Gen : GF9) ^ 6) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
  simpa using elemMonomial_three_two gf9Gen gf9Gen_zpowers gf9_finrank (a₀ := 2) (a₁ := 1)
    (by decide) (by decide) (by simp [gf9Root_pow_six])

private lemma gf9_elemMonomial_pow_seven :
    elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank ((gf9Gen : GF9) ^ 7) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simpa using elemMonomial_three_two gf9Gen gf9Gen_zpowers gf9_finrank (a₀ := 1) (a₁ := 1)
    (by decide) (by decide) (by simp [gf9Root_pow_seven])

end GF9Setup

/-! ### Example 1, Case 1: $\mathbb F_9$ with $n = 2, s = 4$ -/

section GF9Case1

/-- In $\mathbb F_9$ with $n = 2$, the first fiber is
$\mathcal A_1 = \{1, 1 + 2\alpha, 2, 2 + \alpha\}$. -/
theorem gf9_case1_charFiber_zero :
    charFiber gf9Gen gf9Gen_zpowers gf9_dvd_two 0 =
      {1, 1 + 2 * gf9Root, 2, 2 + gf9Root} := by
  rw [charFiber_eq_image_range, natCard_gf9,
    show Finset.range ((3 ^ 2 - 1) / 2) = {0, 1, 2, 3} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
    Fin.val_zero, val_gf9Gen, mul_zero, mul_one, add_zero, pow_zero,
    show 2 * 2 = 4 by rfl, show 2 * 3 = 6 by rfl,
    gf9Root_pow_two, gf9Root_pow_four, gf9Root_pow_six]

/-- In $\mathbb F_9$ with $n = 2$, the second fiber is
$\mathcal A_2 = \{\alpha, 2 + 2\alpha, 2\alpha, 1 + \alpha\}$. -/
theorem gf9_case1_charFiber_one :
    charFiber gf9Gen gf9Gen_zpowers gf9_dvd_two 1 =
      {gf9Root, 2 + 2 * gf9Root, 2 * gf9Root, 1 + gf9Root} := by
  rw [charFiber_eq_image_range, natCard_gf9,
    show Finset.range ((3 ^ 2 - 1) / 2) = {0, 1, 2, 3} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
    Fin.val_one, val_gf9Gen, mul_zero, zero_add, pow_one,
    show 2 * 1 + 1 = 3 by rfl, show 2 * 2 + 1 = 5 by rfl, show 2 * 3 + 1 = 7 by rfl,
    gf9Root_pow_three, gf9Root_pow_five, gf9Root_pow_seven]

/-- Explicit polynomial formula $q_1(x_1, x_2) = x_1 + x_1 x_2^2 + x_1^2 + x_1^2 x_2$ for the
first order-$2$ fiber of $\mathbb F_9$ ($n = 2, s = 4$). -/
theorem gf9_case1_q1 :
    fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 0 =
      MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
  rw [fiberCharPoly_eq_sum_range, natCard_gf9]
  simp only [show (3 ^ 2 - 1) / 2 = 4 by rfl, Fin.val_zero, add_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, mul_zero, mul_one,
    show 2 * 2 = 4 by rfl, show 2 * 3 = 6 by rfl,
    gf9_elemMonomial_pow_zero, gf9_elemMonomial_pow_two,
    gf9_elemMonomial_pow_four, gf9_elemMonomial_pow_six]

/-- Explicit polynomial formula $q_2(x_1, x_2) = x_2 + x_1^2 x_2^2 + x_2^2 + x_1 x_2$ for the
second order-$2$ fiber of $\mathbb F_9$ ($n = 2, s = 4$). -/
theorem gf9_case1_q2 :
    fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1 =
      MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [fiberCharPoly_eq_sum_range, natCard_gf9]
  simp only [show (3 ^ 2 - 1) / 2 = 4 by rfl, Fin.val_one, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, mul_zero,
    show 2 * 1 + 1 = 3 by rfl, show 2 * 2 + 1 = 5 by rfl, show 2 * 3 + 1 = 7 by rfl,
    gf9_elemMonomial_pow_one, gf9_elemMonomial_pow_three,
    gf9_elemMonomial_pow_five, gf9_elemMonomial_pow_seven]

private lemma gf9_case1_basis_one :
    fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1 =
      charPolyQuotientMk 3 2 (MvPolynomial.X 0) +
        charPolyQuotientMk 3 2 (MvPolynomial.X 0) *
          charPolyQuotientMk 3 2 (MvPolynomial.X 1) ^ 2 +
        charPolyQuotientMk 3 2 (MvPolynomial.X 0) ^ 2 +
        charPolyQuotientMk 3 2 (MvPolynomial.X 0) ^ 2 *
          charPolyQuotientMk 3 2 (MvPolynomial.X 1) := by
  change fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two (0 : Fin 2).succ = _
  rw [fiberBasisQuot_succ, gf9_case1_q1]
  simp only [map_add, map_mul, map_pow]

private lemma gf9_case1_basis_two :
    fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 2 =
      charPolyQuotientMk 3 2 (MvPolynomial.X 1) +
        charPolyQuotientMk 3 2 (MvPolynomial.X 0) ^ 2 *
          charPolyQuotientMk 3 2 (MvPolynomial.X 1) ^ 2 +
        charPolyQuotientMk 3 2 (MvPolynomial.X 1) ^ 2 +
        charPolyQuotientMk 3 2 (MvPolynomial.X 0) *
          charPolyQuotientMk 3 2 (MvPolynomial.X 1) := by
  change fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two (1 : Fin 2).succ = _
  rw [fiberBasisQuot_succ, gf9_case1_q2]
  simp only [map_add, map_mul, map_pow]

/-- Multiplication identity $q_1^2 \equiv 4 + 1 \cdot q_1 + 2 \cdot q_2$ (`[4, 1, 2]`) in
`CharPolyQuotient 3 2` for $\mathbb F_9$ with $n = 2$. -/
theorem gf9_case1_q1_mul_q1 :
    let B := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two
    B 1 * B 1 = 4 + 1 * B 1 + 2 * B 2 := by
  dsimp only; rw [gf9_case1_basis_one, gf9_case1_basis_two]; ring_nf
  simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

/-- Multiplication identity $q_1 q_2 \equiv 0 + 2 \cdot q_1 + 2 \cdot q_2$ (`[0, 2, 2]`) in
`CharPolyQuotient 3 2` for $\mathbb F_9$ with $n = 2$. -/
theorem gf9_case1_q1_mul_q2 :
    let B := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two
    B 1 * B 2 = 0 + 2 * B 1 + 2 * B 2 := by
  dsimp only; rw [gf9_case1_basis_one, gf9_case1_basis_two]; ring_nf
  simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

/-- Multiplication identity $q_2^2 \equiv 4 + 2 \cdot q_1 + 1 \cdot q_2$ (`[4, 2, 1]`) in
`CharPolyQuotient 3 2` for $\mathbb F_9$ with $n = 2$. -/
theorem gf9_case1_q2_mul_q2 :
    let B := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two
    B 2 * B 2 = 4 + 2 * B 1 + 1 * B 2 := by
  dsimp only; rw [gf9_case1_basis_one, gf9_case1_basis_two]; ring_nf
  simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

end GF9Case1

/-! ### Example 1, Case 2: $\mathbb F_9$ with $n = 4, s = 2$, errata, and permutation example -/

section GF9Case2

/-- In $\mathbb F_9$ with $n = 4$, the first fiber is $\mathcal A_1 = \{1, 2\}$. -/
theorem gf9_case2_charFiber_zero :
    charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four 0 = {1, 2} := by
  rw [charFiber_eq_image_range, natCard_gf9,
    show Finset.range ((3 ^ 2 - 1) / 4) = {0, 1} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
    Fin.val_zero, val_gf9Gen, mul_zero, mul_one, add_zero, pow_zero, gf9Root_pow_four]

/-- In $\mathbb F_9$ with $n = 4$, the second fiber is $\mathcal A_2 = \{\alpha, 2\alpha\}$. -/
theorem gf9_case2_charFiber_one :
    charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four 1 = {gf9Root, 2 * gf9Root} := by
  rw [charFiber_eq_image_range, natCard_gf9,
    show Finset.range ((3 ^ 2 - 1) / 4) = {0, 1} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
    Fin.val_one, val_gf9Gen, mul_zero, zero_add, pow_one, show 4 * 1 + 1 = 5 by rfl,
    gf9Root_pow_five]

/-- In $\mathbb F_9$ with $n = 4$, the third fiber is
$\mathcal A_3 = \{1 + 2\alpha, 2 + \alpha\}$. -/
theorem gf9_case2_charFiber_two :
    charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four 2 = {1 + 2 * gf9Root, 2 + gf9Root} := by
  rw [charFiber_eq_image_range, natCard_gf9,
    show Finset.range ((3 ^ 2 - 1) / 4) = {0, 1} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
    Fin.val_two, val_gf9Gen, mul_zero, zero_add, show 4 * 1 + 2 = 6 by rfl,
    gf9Root_pow_two, gf9Root_pow_six]

/-- In $\mathbb F_9$ with $n = 4$, the fourth fiber is
$\mathcal A_4 = \{2 + 2\alpha, 1 + \alpha\}$. -/
theorem gf9_case2_charFiber_three :
    charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four 3 = {2 + 2 * gf9Root, 1 + gf9Root} := by
  rw [charFiber_eq_image_range, natCard_gf9,
    show Finset.range ((3 ^ 2 - 1) / 4) = {0, 1} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
    show ((3 : Fin 4) : ℕ) = 3 by rfl, val_gf9Gen, mul_zero, zero_add, show 4 * 1 + 3 = 7 by rfl,
    gf9Root_pow_three, gf9Root_pow_seven]

/-- Explicit polynomial formula $q_1(x_1, x_2) = x_1 + x_1^2$ for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q1 :
    fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four 0 =
      MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 := by
  rw [fiberCharPoly_eq_sum_range, natCard_gf9]
  simp only [show (3 ^ 2 - 1) / 4 = 2 by rfl, Fin.val_zero, add_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, mul_zero, mul_one,
    gf9_elemMonomial_pow_zero, gf9_elemMonomial_pow_four]

/-- Explicit polynomial formula $q_2(x_1, x_2) = x_2 + x_2^2$ for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q2 :
    fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four 1 =
      MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 := by
  rw [fiberCharPoly_eq_sum_range, natCard_gf9]
  simp only [show (3 ^ 2 - 1) / 4 = 2 by rfl, Fin.val_one, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, mul_zero, show 4 * 1 + 1 = 5 by rfl,
    gf9_elemMonomial_pow_one, gf9_elemMonomial_pow_five]

/-- Explicit polynomial formula $q_3(x_1, x_2) = x_1 x_2^2 + x_1^2 x_2$ for $\mathbb F_9$ with
$n = 4$. -/
theorem gf9_case2_q3 :
    fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four 2 =
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
  rw [fiberCharPoly_eq_sum_range, natCard_gf9]
  simp only [show (3 ^ 2 - 1) / 4 = 2 by rfl, Fin.val_two, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, mul_zero, show 4 * 1 + 2 = 6 by rfl,
    gf9_elemMonomial_pow_two, gf9_elemMonomial_pow_six]

/-- Explicit polynomial formula $q_4(x_1, x_2) = x_1^2 x_2^2 + x_1 x_2$ for $\mathbb F_9$ with
$n = 4$. -/
theorem gf9_case2_q4 :
    fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four 3 =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [fiberCharPoly_eq_sum_range, natCard_gf9]
  simp only [show (3 ^ 2 - 1) / 4 = 2 by rfl, show ((3 : Fin 4) : ℕ) = 3 by rfl,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, show 4 * 1 + 3 = 7 by rfl,
    gf9_elemMonomial_pow_three, gf9_elemMonomial_pow_seven]

private lemma gf9_case2_basis_one :
    fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four 1 =
      charPolyQuotientMk 3 2 (MvPolynomial.X 0) +
        charPolyQuotientMk 3 2 (MvPolynomial.X 0) ^ 2 := by
  change fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four (0 : Fin 4).succ = _
  rw [fiberBasisQuot_succ, gf9_case2_q1]
  simp only [map_add, map_pow]

private lemma gf9_case2_basis_two :
    fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four 2 =
      charPolyQuotientMk 3 2 (MvPolynomial.X 1) +
        charPolyQuotientMk 3 2 (MvPolynomial.X 1) ^ 2 := by
  change fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four (1 : Fin 4).succ = _
  rw [fiberBasisQuot_succ, gf9_case2_q2]
  simp only [map_add, map_pow]

private lemma gf9_case2_basis_three :
    fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four 3 =
      charPolyQuotientMk 3 2 (MvPolynomial.X 0) *
          charPolyQuotientMk 3 2 (MvPolynomial.X 1) ^ 2 +
        charPolyQuotientMk 3 2 (MvPolynomial.X 0) ^ 2 *
          charPolyQuotientMk 3 2 (MvPolynomial.X 1) := by
  change fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four (2 : Fin 4).succ = _
  rw [fiberBasisQuot_succ, gf9_case2_q3]
  simp only [map_add, map_mul, map_pow]

private lemma gf9_case2_basis_four :
    fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four 4 =
      charPolyQuotientMk 3 2 (MvPolynomial.X 0) ^ 2 *
          charPolyQuotientMk 3 2 (MvPolynomial.X 1) ^ 2 +
        charPolyQuotientMk 3 2 (MvPolynomial.X 0) *
          charPolyQuotientMk 3 2 (MvPolynomial.X 1) := by
  change fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four (3 : Fin 4).succ = _
  rw [fiberBasisQuot_succ, gf9_case2_q4]
  simp only [map_add, map_mul, map_pow]

/-- Multiplication identity $q_1^2 \equiv 2 + q_1$ (`[2, 1, 0, 0, 0]`) in `CharPolyQuotient 3 2`
for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q1_mul_q1 :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 1 * B' 1 = 2 + B' 1 := by
  dsimp only; rw [gf9_case2_basis_one]; ring_nf
  simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

/-- Multiplication identity $q_1 q_2 \equiv q_3 + q_4$ (`[0, 0, 0, 1, 1]`) in
`CharPolyQuotient 3 2` for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q1_mul_q2 :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 1 * B' 2 = B' 3 + B' 4 := by
  dsimp only
  rw [gf9_case2_basis_one, gf9_case2_basis_two, gf9_case2_basis_three, gf9_case2_basis_four]
  ring

/-- Multiplication identity $q_1 q_3 \equiv q_2 + q_4$ (`[0, 0, 1, 0, 1]`) in
`CharPolyQuotient 3 2` for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q1_mul_q3 :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 1 * B' 3 = B' 2 + B' 4 := by
  dsimp only
  rw [gf9_case2_basis_one, gf9_case2_basis_two, gf9_case2_basis_three, gf9_case2_basis_four]
  ring_nf; simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

/-- Multiplication identity $q_1 q_4 \equiv q_2 + q_3$ (`[0, 0, 1, 1, 0]`) in
`CharPolyQuotient 3 2` for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q1_mul_q4 :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 1 * B' 4 = B' 2 + B' 3 := by
  dsimp only
  rw [gf9_case2_basis_one, gf9_case2_basis_two, gf9_case2_basis_three, gf9_case2_basis_four]
  ring_nf; simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

/-- Multiplication identity $q_2^2 \equiv 2 + q_2$ (`[2, 0, 1, 0, 0]`) in `CharPolyQuotient 3 2`
for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q2_mul_q2 :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 2 * B' 2 = 2 + B' 2 := by
  dsimp only; rw [gf9_case2_basis_two]; ring_nf
  simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

/-- Multiplication identity $q_2 q_3 \equiv q_1 + q_4$ (`[0, 1, 0, 0, 1]`) in
`CharPolyQuotient 3 2` for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q2_mul_q3 :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 2 * B' 3 = B' 1 + B' 4 := by
  dsimp only
  rw [gf9_case2_basis_one, gf9_case2_basis_two, gf9_case2_basis_three, gf9_case2_basis_four]
  ring_nf; simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

/-- Multiplication identity $q_2 q_4 \equiv q_1 + q_3$ (`[0, 1, 0, 1, 0]`) in
`CharPolyQuotient 3 2` for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q2_mul_q4 :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 2 * B' 4 = B' 1 + B' 3 := by
  dsimp only
  rw [gf9_case2_basis_one, gf9_case2_basis_two, gf9_case2_basis_three, gf9_case2_basis_four]
  ring_nf; simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

/-- Multiplication identity $q_3^2 \equiv 2 + q_3$ (`[2, 0, 0, 1, 0]`) in `CharPolyQuotient 3 2`
for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q3_mul_q3 :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 3 * B' 3 = 2 + B' 3 := by
  dsimp only; rw [gf9_case2_basis_three]; ring_nf
  simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

/-- Multiplication identity $q_3 q_4 \equiv q_1 + q_2$ (`[0, 1, 1, 0, 0]`) in
`CharPolyQuotient 3 2` for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q3_mul_q4 :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 3 * B' 4 = B' 1 + B' 2 := by
  dsimp only
  rw [gf9_case2_basis_one, gf9_case2_basis_two, gf9_case2_basis_three, gf9_case2_basis_four]
  ring_nf; simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

/-- Multiplication identity $q_4^2 \equiv 2 + q_4$ (`[2, 0, 0, 0, 1]`) in `CharPolyQuotient 3 2`
for $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_q4_mul_q4 :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 4 * B' 4 = 2 + B' 4 := by
  dsimp only; rw [gf9_case2_basis_four]; ring_nf
  simp_rw [mk32_X_pow_four, mk32_X_pow_three]; ring

private lemma gf9_case2_basis_one_ne (j : Fin 5) (hj : (1 : Fin 5) ≠ j) :
    fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four 1 ≠
      fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four j :=
  fun h ↦ hj ((linearIndependent_fiberBasisQuot 3 gf9Gen gf9Gen_zpowers
    gf9_finrank gf9_dvd_four).injective h)

private lemma gf9_case2_linear_comb_ne (c : Fin 5 → ℚ) (hc1 : c 1 ≠ 0) :
    ∑ i : Fin 5, c i • fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four i ≠ 0 := by
  intro hsum
  have hzero := Fintype.linearIndependent_iff.mp
    (linearIndependent_fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four) c hsum 1
  exact hc1 hzero

/-- On $\mathbb F_9$ with $n = 4$, the quotient product $q_2 q_3$ in `CharPolyQuotient 3 2` is not
equal to $q_2 + q_4$ (`[0, 0, 1, 0, 1]`). -/
theorem gf9_case2_q2_mul_q3_ne_table :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 2 * B' 3 ≠ B' 2 + B' 4 := by
  dsimp only; rw [gf9_case2_q2_mul_q3]
  exact fun h ↦ gf9_case2_basis_one_ne 2 (by decide) (add_right_cancel h)

/-- On $\mathbb F_9$ with $n = 4$, the quotient product $q_3 q_2$ in `CharPolyQuotient 3 2` is not
equal to $q_2 + q_3$ (`[0, 0, 1, 1, 0]`). -/
theorem gf9_case2_q3_mul_q2_ne_table :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 3 * B' 2 ≠ B' 2 + B' 3 := by
  dsimp only; rw [mul_comm, gf9_case2_q2_mul_q3]; intro h
  refine gf9_case2_linear_comb_ne ![0, 1, -1, -1, 1] one_ne_zero ?_
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_smul, one_smul, neg_one_smul, zero_add]
  linear_combination h

/-- On $\mathbb F_9$ with $n = 4$, the quotient product $q_2 q_4$ in `CharPolyQuotient 3 2` is not
equal to $q_2 + q_3$ (`[0, 0, 1, 1, 0]`). -/
theorem gf9_case2_q2_mul_q4_ne_table :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 2 * B' 4 ≠ B' 2 + B' 3 := by
  dsimp only; rw [gf9_case2_q2_mul_q4]
  exact fun h ↦ gf9_case2_basis_one_ne 2 (by decide) (add_right_cancel h)

/-- On $\mathbb F_9$ with $n = 4$, the quotient product $q_4 q_2$ in `CharPolyQuotient 3 2` is not
equal to $q_2 + q_3$ (`[0, 0, 1, 1, 0]`). -/
theorem gf9_case2_q4_mul_q2_ne_table :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 4 * B' 2 ≠ B' 2 + B' 3 := by
  dsimp only; rw [mul_comm, gf9_case2_q2_mul_q4]
  exact fun h ↦ gf9_case2_basis_one_ne 2 (by decide) (add_right_cancel h)

/-- On $\mathbb F_9$ with $n = 4$, the quotient product $q_3 q_4$ in `CharPolyQuotient 3 2` is not
equal to $q_2 + q_3$ (`[0, 0, 1, 1, 0]`). -/
theorem gf9_case2_q3_mul_q4_ne_table :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 3 * B' 4 ≠ B' 2 + B' 3 := by
  dsimp only; rw [gf9_case2_q3_mul_q4, add_comm]
  exact fun h ↦ gf9_case2_basis_one_ne 3 (by decide) (add_left_cancel h)

/-- On $\mathbb F_9$ with $n = 4$, the quotient product $q_4 q_3$ in `CharPolyQuotient 3 2` is not
equal to $q_2 + q_4$ (`[0, 0, 1, 0, 1]`). -/
theorem gf9_case2_q4_mul_q3_ne_table :
    let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
    B' 4 * B' 3 ≠ B' 2 + B' 4 := by
  dsimp only; rw [mul_comm, gf9_case2_q3_mul_q4, add_comm]
  exact fun h ↦ gf9_case2_basis_one_ne 4 (by decide) (add_left_cancel h)

/-- Swapping the second and third fibers in $\mathbb F_9$ ($n = 4$) yields a pairwise disjoint
partition $\widetilde{\mathcal A}_0 \cup \widetilde{\mathcal A}_1 \cup \widetilde{\mathcal A}_2
\cup \widetilde{\mathcal A}_3 = \mathbb F_9^\times$ of four $2$-element sets whose characteristic
polynomials span the exact same $5$-dimensional subspace `fiberSubspace` and satisfy the exact
same structure-constant multiplication table in `CharPolyQuotient 3 2`, yet cannot be realized as
the ordered fibers $\{ \beta \in \mathbb F_9^\times \mid \chi(\beta) = \zeta_4^k \}$ of any
order-$4$ multiplicative character $\chi : \mathbb F_9 \to \mathbb C$. -/
theorem gf9_case2_permuted_partition_counterexample :
    let tildeA : Fin 4 → Set GF9 :=
      ![charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four 0,
        charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four 2,
        charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four 1,
        charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four 3]
    let tildeB : Fin 5 → CharPolyQuotient 3 2 :=
      Fin.cases 1 fun k : Fin 4 ↦
        charPolyQuotientMk 3 2
          (∑ β ∈ (tildeA k).toFinite.toFinset, elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank β)
    Pairwise (Disjoint on tildeA) ∧
      (⋃ k : Fin 4, tildeA k) = ({0} : Set GF9)ᶜ ∧
      (∀ k : Fin 4, (tildeA k).ncard = 2) ∧
      LinearIndependent ℚ tildeB ∧
      Submodule.span ℚ (Set.range tildeB) =
        fiberSubspace 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four ∧
      (tildeB 1 * tildeB 1 = 2 + tildeB 1 ∧
        tildeB 1 * tildeB 2 = tildeB 3 + tildeB 4 ∧
        tildeB 1 * tildeB 3 = tildeB 2 + tildeB 4 ∧
        tildeB 1 * tildeB 4 = tildeB 2 + tildeB 3 ∧
        tildeB 2 * tildeB 2 = 2 + tildeB 2 ∧
        tildeB 2 * tildeB 3 = tildeB 1 + tildeB 4 ∧
        tildeB 2 * tildeB 4 = tildeB 1 + tildeB 3 ∧
        tildeB 3 * tildeB 3 = 2 + tildeB 3 ∧
        tildeB 3 * tildeB 4 = tildeB 1 + tildeB 2 ∧
        tildeB 4 * tildeB 4 = 2 + tildeB 4) ∧
      ¬ ∃ χ : MulChar GF9 ℂ,
        orderOf χ = 4 ∧
        ∀ k : Fin 4, tildeA k = {β : GF9 | β ≠ 0 ∧ χ β = primitiveRootUnity 4 ^ (k : ℕ)} := by
  intro tildeA tildeB
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hA_eq : ∀ k : Fin 4, tildeA k = charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four (σ k) := by
    intro k; fin_cases k <;> rfl
  let B' := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
  let τ : Equiv.Perm (Fin 5) := Equiv.swap 2 3
  have hτ0 : τ 0 = 0 := by decide
  have hτ1 : τ 1 = 1 := by decide
  have hτ2 : τ 2 = 3 := by decide
  have hτ3 : τ 3 = 2 := by decide
  have hτ4 : τ 4 = 4 := by decide
  have hsucc (k : Fin 4) :
      charPolyQuotientMk 3 2 (∑ β ∈
        (charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four k).toFinite.toFinset,
        elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank β) = B' k.succ := by
    dsimp only [B']; rw [← fiberCharPoly_eq_sum_toFinset, fiberBasisQuot_succ]
  have hB0 : tildeB 0 = B' 0 := by dsimp only [B']; rw [fiberBasisQuot_zero]; rfl
  have hB1 : tildeB 1 = B' 1 := hsucc 0
  have hB2 : tildeB 2 = B' 3 := hsucc 2
  have hB3 : tildeB 3 = B' 2 := hsucc 1
  have hB4 : tildeB 4 = B' 4 := hsucc 3
  have hB_eq : ∀ j : Fin 5, tildeB j = B' (τ j) := by
    rintro ⟨j, hj⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl
    · exact hB0.trans (congrArg B' hτ0.symm)
    · exact hB1.trans (congrArg B' hτ1.symm)
    · exact hB2.trans (congrArg B' hτ2.symm)
    · exact hB3.trans (congrArg B' hτ3.symm)
    · exact hB4.trans (congrArg B' hτ4.symm)
  have hfun : tildeB = B' ∘ τ := funext hB_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, hA_eq i, hA_eq j]
    exact pairwise_disjoint_charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four (σ.injective.ne hij)
  · simp_rw [hA_eq, σ.surjective.iUnion_comp (charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four)]
    exact iUnion_charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four
  · intro k
    rw [hA_eq k, ncard_charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four (σ k), natCard_gf9]; decide
  · rw [hfun]
    exact (linearIndependent_fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four).comp
      τ τ.injective
  · rw [hfun, τ.surjective.range_comp B', fiberSubspace_def]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hB1]; exact gf9_case2_q1_mul_q1
    · rw [hB1, hB2, hB3, hB4]; exact gf9_case2_q1_mul_q3
    · rw [hB1, hB2, hB3, hB4]; exact gf9_case2_q1_mul_q2
    · rw [hB1, hB2, hB3, hB4, add_comm (B' 3) (B' 2)]; exact gf9_case2_q1_mul_q4
    · rw [hB2]; exact gf9_case2_q3_mul_q3
    · rw [hB2, hB3, hB1, hB4, mul_comm]; exact gf9_case2_q2_mul_q3
    · rw [hB2, hB4, hB1, hB3]; exact gf9_case2_q3_mul_q4
    · rw [hB3]; exact gf9_case2_q2_mul_q2
    · rw [hB3, hB4, hB1, hB2]; exact gf9_case2_q2_mul_q4
    · rw [hB4]; exact gf9_case2_q4_mul_q4
  · rintro ⟨χ, hord, hfib⟩
    have hmemA1 : (gf9Gen : GF9) ^ 2 ∈ tildeA 1 := by
      simpa [tildeA] using pow_gen_mem_charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four 2
    rw [hfib 1] at hmemA1
    have hχ2 : χ ((gf9Gen : GF9) ^ 2) = primitiveRootUnity 4 := by simpa using hmemA1.2
    have hpow4_lhs : (χ (gf9Gen : GF9)) ^ 4 = primitiveRootUnity 4 ^ 2 := by
      calc (χ (gf9Gen : GF9)) ^ 4 = (χ ((gf9Gen : GF9) ^ 2)) ^ 2 := by rw [map_pow]; ring
        _ = primitiveRootUnity 4 ^ 2 := by rw [hχ2]
    have hzeta_sq_sq : (primitiveRootUnity 4 ^ 2) ^ 2 = 1 := by
      calc (primitiveRootUnity 4 ^ 2) ^ 2 = primitiveRootUnity 4 ^ 4 := by ring
        _ = 1 := primitiveRootUnity_pow_self 4
    have hzeta_sq_ne : primitiveRootUnity 4 ^ 2 ≠ 1 :=
      (isPrimitiveRoot_primitiveRootUnity (by decide : 0 < 4)).pow_ne_one_of_pos_of_lt
        (by decide) (by decide)
    have hzeta_sq : primitiveRootUnity 4 ^ 2 = -1 :=
      (sq_eq_one_iff.mp hzeta_sq_sq).resolve_left hzeta_sq_ne
    have hpow4_rhs : (χ (gf9Gen : GF9)) ^ 4 = 1 := by
      have happ := congrArg (fun ψ : MulChar GF9 ℂ ↦ ψ (gf9Gen : GF9))
        (hord ▸ pow_orderOf_eq_one χ)
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at happ
      exact happ
    have hcontra : (1 : ℂ) = -1 := hpow4_rhs.symm.trans (hpow4_lhs.trans hzeta_sq)
    norm_num at hcontra

end GF9Case2

end Papers.arxiv_2102_07411

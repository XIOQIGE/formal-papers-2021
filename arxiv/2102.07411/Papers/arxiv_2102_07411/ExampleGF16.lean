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
# Worked Example 2: Fiber Characters and Polynomial Algebra of $\mathbb F_{16}$

This module formalizes Section 3.1, Example 2 (`main.tex`, lines 447–520) of Michele Elia,
*On the Fiber Characters of $\mathbb F^*_{p^m}$ and related Polynomial Algebras*
(`arXiv:2102.07411v1`), using standard Lean axioms: the construction of
$\mathbb F_{16} = \mathbb F_2[z] / \langle z^4 + z + 1 \rangle$, the complete $16$-element
multiplicative power table for the primitive root $\alpha$, the three $5$-element character fibers
for $n = 3, s = 5$, the fiber characteristic polynomials $q_1, q_2, q_3$, and the quotient-algebra
multiplication table in `CharPolyQuotient 2 4`.

## Main declarations

- **Field $\mathbb F_{16} = \mathbb F_2[z] / \langle z^4 + z + 1 \rangle$ and power table**:
  `Papers.arxiv_2102_07411.gf16Poly`, `Papers.arxiv_2102_07411.gf16Poly_def`,
  `Papers.arxiv_2102_07411.monic_gf16Poly`, `Papers.arxiv_2102_07411.natDegree_gf16Poly`,
  `Papers.arxiv_2102_07411.irreducible_gf16Poly`, `Papers.arxiv_2102_07411.GF16`,
  `Papers.arxiv_2102_07411.natCard_gf16`, `Papers.arxiv_2102_07411.gf16_finrank`,
  `Papers.arxiv_2102_07411.gf16Root`, `Papers.arxiv_2102_07411.gf16Root_def`,
  `Papers.arxiv_2102_07411.gf16Root_pow_four_add_add_one`,
  `Papers.arxiv_2102_07411.gf16Root_pow_four`–`Papers.arxiv_2102_07411.gf16Root_pow_fifteen`,
  `Papers.arxiv_2102_07411.gf16Root_ne_zero`, `Papers.arxiv_2102_07411.gf16Gen`,
  `Papers.arxiv_2102_07411.gf16Gen_def`, `Papers.arxiv_2102_07411.val_gf16Gen`,
  `Papers.arxiv_2102_07411.orderOf_gf16Gen`, `Papers.arxiv_2102_07411.gf16Gen_zpowers`.
- **Character fibers, characteristic polynomials, and multiplication table ($n = 3, s = 5$)**:
  `Papers.arxiv_2102_07411.gf16_dvd_three`, `Papers.arxiv_2102_07411.gf16_charFiber_zero`,
  `Papers.arxiv_2102_07411.gf16_charFiber_one`, `Papers.arxiv_2102_07411.gf16_charFiber_two`,
  `Papers.arxiv_2102_07411.gf16_q1`, `Papers.arxiv_2102_07411.gf16_q2`,
  `Papers.arxiv_2102_07411.gf16_q3`, `Papers.arxiv_2102_07411.gf16_q1_mul_q1`,
  `Papers.arxiv_2102_07411.gf16_q1_mul_q2`, `Papers.arxiv_2102_07411.gf16_q1_mul_q3`,
  `Papers.arxiv_2102_07411.gf16_q2_mul_q2`, `Papers.arxiv_2102_07411.gf16_q2_mul_q3`,
  `Papers.arxiv_2102_07411.gf16_q3_mul_q3`.

## Source correspondence

- Section 3.1, Example 2 (`main.tex`, lines 447–520): `gf16Poly` through `gf16_q3_mul_q3`.
-/

public section

namespace Papers.arxiv_2102_07411

open Polynomial

/-! ### Private helpers for fiber sets, monomials, and quotient reduction -/

private lemma gf16_charFiber_eq_image_range {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    charFiber γ hγ hn k =
      ↑((Finset.range ((Nat.card F - 1) / n)).image fun t : ℕ ↦ (γ : F) ^ (n * t + (k : ℕ))) := by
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

private lemma elemMonomial_two_four {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (hm : Module.finrank (ZMod 2) F = 4)
    {a₀ a₁ a₂ a₃ : ℕ} (h₀ : a₀ < 2) (h₁ : a₁ < 2) (h₂ : a₂ < 2) (h₃ : a₃ < 2) {β : F}
    (hβ : (a₀ : F) + (a₁ : F) * (γ : F) + (a₂ : F) * (γ : F) ^ 2 + (a₃ : F) * (γ : F) ^ 3 = β) :
    elemMonomial 2 γ hγ hm β =
      MvPolynomial.X 0 ^ a₀ * MvPolynomial.X 1 ^ a₁ *
        MvPolynomial.X 2 ^ a₂ * MvPolynomial.X 3 ^ a₃ := by
  let c : Fin 4 → ZMod 2 := ![(a₀ : ZMod 2), (a₁ : ZMod 2), (a₂ : ZMod 2), (a₃ : ZMod 2)]
  have hc₀ : (c 0).val = a₀ := ZMod.val_natCast_of_lt h₀
  have hc₁ : (c 1).val = a₁ := ZMod.val_natCast_of_lt h₁
  have hc₂ : (c 2).val = a₂ := ZMod.val_natCast_of_lt h₂
  have hc₃ : (c 3).val = a₃ := ZMod.val_natCast_of_lt h₃
  have hcoords : powerCoords 2 γ hγ hm β = c := by
    apply powerCoords_eq_of_sum_val_nsmul
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by rfl,
      pow_zero, pow_one, hc₀, hc₁, hc₂, hc₃, nsmul_eq_mul, mul_one]
    exact hβ
  rw [elemMonomial_eq_prod, hcoords, Fin.prod_univ_four, hc₀, hc₁, hc₂, hc₃]

private lemma mk24_X_sq (i : Fin 4) : charPolyQuotientMk 2 4 (MvPolynomial.X i) ^ 2 = 1 :=
  charPolyQuotientMk_X_pow 2 i

/-! ### Example 2: $\mathbb F_{16} = \mathbb F_2[z] / \langle z^4 + z + 1 \rangle$ -/

section GF16Example

/-- The primitive degree-$4$ polynomial $z^4 + z + 1 \in \mathbb F_2[z]$ defining
$\mathbb F_{16}$. -/
noncomputable def gf16Poly : (ZMod 2)[X] := X ^ 4 + X + 1

/-- Defining polynomial expression for `gf16Poly`. -/
theorem gf16Poly_def : gf16Poly = X ^ 4 + X + 1 := by rw [gf16Poly]

/-- `gf16Poly` is monic over `ZMod 2`. -/
theorem monic_gf16Poly : gf16Poly.Monic := by rw [gf16Poly_def]; monicity!

/-- `gf16Poly` has degree `4`. -/
theorem natDegree_gf16Poly : gf16Poly.natDegree = 4 := by rw [gf16Poly_def]; compute_degree!

private lemma eval_gf16Poly_ne_zero (x : ZMod 2) : gf16Poly.eval x ≠ 0 := by
  rw [gf16Poly_def]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  fin_cases x <;> decide

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- `gf16Poly` is irreducible over `ZMod 2`. -/
theorem irreducible_gf16Poly : Irreducible gf16Poly := by
  have hne1 : gf16Poly ≠ 1 := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    rw [natDegree_gf16Poly, natDegree_one] at hd
    omega
  rw [monic_gf16Poly.irreducible_iff_lt_natDegree_lt hne1, natDegree_gf16Poly]
  intro q hqm hqd hdiv
  simp only [Finset.mem_Ioc] at hqd
  have hdeg : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hdeg with h1 | h2
  · set a := q.coeff 0
    have hq : q = X + C a := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1.le]
      rw [← h1, hqm.coeff_natDegree, C_1, one_mul]
    have hroot : q.eval (-a) = 0 := by
      rw [hq, eval_add, eval_X, eval_C, neg_add_cancel]
    exact eval_gf16Poly_ne_zero (-a) (eval_eq_zero_of_dvd_of_eval_eq_zero hdiv hroot)
  · have hq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n
      rcases n with _ | _ | _ | n
      · simp
      · simp
      · have h2c : q.coeff 2 = 1 := by simpa [h2] using hqm.coeff_natDegree
        simp [h2c]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [coeff_X_pow]
    rcases zmod2_eq_zero_or_one (q.coeff 1) with hb | hb <;>
      rcases zmod2_eq_zero_or_one (q.coeff 0) with hc | hc
    · have hroot : q.eval 0 = 0 := by rw [hq, hc]; simp
      exact eval_gf16Poly_ne_zero 0 (eval_eq_zero_of_dvd_of_eval_eq_zero hdiv hroot)
    · have hroot : q.eval 1 = 0 := by
        rw [hq, hb, hc]
        simp only [map_zero, map_one, zero_mul, add_zero, eval_add, eval_pow, eval_X, eval_one]
        decide
      exact eval_gf16Poly_ne_zero 1 (eval_eq_zero_of_dvd_of_eval_eq_zero hdiv hroot)
    · have hroot : q.eval 0 = 0 := by rw [hq, hc]; simp
      exact eval_gf16Poly_ne_zero 0 (eval_eq_zero_of_dvd_of_eval_eq_zero hdiv hroot)
    · have hq1 : q = X ^ 2 + X + 1 := by
        rw [hq, hb, hc, map_one, one_mul]
      rw [hq1] at hdiv
      have hrem : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ 1 := by
        have h2z : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
        have hid : gf16Poly - (X ^ 2 + X) * (X ^ 2 + X + 1) = 1 := by
          rw [gf16Poly_def]
          linear_combination -(X ^ 3 + X ^ 2) * h2z
        have hdsub : X ^ 2 + X + 1 ∣ gf16Poly - (X ^ 2 + X) * (X ^ 2 + X + 1) :=
          dvd_sub hdiv (dvd_mul_left _ _)
        rwa [hid] at hdsub
      have hdeg_q : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      have hdeg_u := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hrem)
      omega

/-- `Fact` instance recording the irreducibility of `gf16Poly`. -/
scoped instance instFactIrreducibleGF16Poly : Fact (Irreducible gf16Poly) :=
  ⟨irreducible_gf16Poly⟩

/-- The finite field $\mathbb F_{16} = \mathbb F_2[z] / \langle z^4 + z + 1 \rangle$. -/
abbrev GF16 : Type := AdjoinRoot gf16Poly

/-- `Fintype` structure on `GF16` induced by its canonical power basis over `ZMod 2`. -/
noncomputable scoped instance instFintypeGF16 : Fintype GF16 :=
  Module.fintypeOfFintype (AdjoinRoot.powerBasis' monic_gf16Poly).basis

/-- `GF16` has characteristic `2`. -/
scoped instance instCharPGF16 : CharP GF16 2 :=
  (Algebra.charP_iff (ZMod 2) GF16 2).mp (ZMod.charP 2)

/-- `GF16` has cardinality $2^4 = 16$. -/
theorem natCard_gf16 : Nat.card GF16 = 2 ^ 4 := by
  rw [Nat.card_eq_fintype_card, Module.card_fintype (AdjoinRoot.powerBasis' monic_gf16Poly).basis,
    AdjoinRoot.powerBasis'_dim, ZMod.card, Fintype.card_fin, natDegree_gf16Poly]

/-- The extension degree of `GF16` over `ZMod 2` is `4`. -/
theorem gf16_finrank : Module.finrank (ZMod 2) GF16 = 4 :=
  finrank_zmod_eq_of_natCard 2 natCard_gf16

/-- The distinguished root $\alpha \in \mathbb F_{16}$ of $z^4 + z + 1$. -/
noncomputable def gf16Root : GF16 := AdjoinRoot.root gf16Poly

/-- Defining expression for `gf16Root`. -/
theorem gf16Root_def : gf16Root = AdjoinRoot.root gf16Poly := by rw [gf16Root]

/-- Defining relation $\alpha^4 + \alpha + 1 = 0$ in `GF16`. -/
theorem gf16Root_pow_four_add_add_one : gf16Root ^ 4 + gf16Root + 1 = 0 := by
  simpa [gf16Root_def, gf16Poly_def] using AdjoinRoot.eval₂_root gf16Poly

private lemma gf16_two_eq_zero : (2 : GF16) = 0 := CharP.cast_eq_zero GF16 2

/-- Power-table identity $\alpha^4 = 1 + \alpha$ in `GF16`. -/
theorem gf16Root_pow_four : gf16Root ^ 4 = 1 + gf16Root := by
  linear_combination gf16Root_pow_four_add_add_one - (1 + gf16Root) * gf16_two_eq_zero

/-- Power-table identity $\alpha^5 = \alpha + \alpha^2$ in `GF16`. -/
theorem gf16Root_pow_five : gf16Root ^ 5 = gf16Root + gf16Root ^ 2 := by
  rw [show gf16Root ^ 5 = gf16Root ^ 4 * gf16Root by ring, gf16Root_pow_four]; ring

/-- Power-table identity $\alpha^6 = \alpha^2 + \alpha^3$ in `GF16`. -/
theorem gf16Root_pow_six : gf16Root ^ 6 = gf16Root ^ 2 + gf16Root ^ 3 := by
  rw [show gf16Root ^ 6 = gf16Root ^ 5 * gf16Root by ring, gf16Root_pow_five]; ring

/-- Power-table identity $\alpha^7 = 1 + \alpha + \alpha^3$ in `GF16`. -/
theorem gf16Root_pow_seven : gf16Root ^ 7 = 1 + gf16Root + gf16Root ^ 3 := by
  rw [show gf16Root ^ 7 = gf16Root ^ 6 * gf16Root by ring, gf16Root_pow_six]
  linear_combination gf16Root_pow_four

/-- Power-table identity $\alpha^8 = 1 + \alpha^2$ in `GF16`. -/
theorem gf16Root_pow_eight : gf16Root ^ 8 = 1 + gf16Root ^ 2 := by
  rw [show gf16Root ^ 8 = gf16Root ^ 7 * gf16Root by ring, gf16Root_pow_seven]
  linear_combination gf16Root_pow_four + gf16Root * gf16_two_eq_zero

/-- Power-table identity $\alpha^9 = \alpha + \alpha^3$ in `GF16`. -/
theorem gf16Root_pow_nine : gf16Root ^ 9 = gf16Root + gf16Root ^ 3 := by
  rw [show gf16Root ^ 9 = gf16Root ^ 8 * gf16Root by ring, gf16Root_pow_eight]; ring

/-- Power-table identity $\alpha^{10} = 1 + \alpha + \alpha^2$ in `GF16`. -/
theorem gf16Root_pow_ten : gf16Root ^ 10 = 1 + gf16Root + gf16Root ^ 2 := by
  rw [show gf16Root ^ 10 = gf16Root ^ 9 * gf16Root by ring, gf16Root_pow_nine]
  linear_combination gf16Root_pow_four

/-- Power-table identity $\alpha^{11} = \alpha + \alpha^2 + \alpha^3$ in `GF16`. -/
theorem gf16Root_pow_eleven : gf16Root ^ 11 = gf16Root + gf16Root ^ 2 + gf16Root ^ 3 := by
  rw [show gf16Root ^ 11 = gf16Root ^ 10 * gf16Root by ring, gf16Root_pow_ten]; ring

/-- Power-table identity $\alpha^{12} = 1 + \alpha + \alpha^2 + \alpha^3$ in `GF16`. -/
theorem gf16Root_pow_twelve : gf16Root ^ 12 = 1 + gf16Root + gf16Root ^ 2 + gf16Root ^ 3 := by
  rw [show gf16Root ^ 12 = gf16Root ^ 11 * gf16Root by ring, gf16Root_pow_eleven]
  linear_combination gf16Root_pow_four

/-- Power-table identity $\alpha^{13} = 1 + \alpha^2 + \alpha^3$ in `GF16`. -/
theorem gf16Root_pow_thirteen : gf16Root ^ 13 = 1 + gf16Root ^ 2 + gf16Root ^ 3 := by
  rw [show gf16Root ^ 13 = gf16Root ^ 12 * gf16Root by ring, gf16Root_pow_twelve]
  linear_combination gf16Root_pow_four + gf16Root * gf16_two_eq_zero

/-- Power-table identity $\alpha^{14} = 1 + \alpha^3$ in `GF16`. -/
theorem gf16Root_pow_fourteen : gf16Root ^ 14 = 1 + gf16Root ^ 3 := by
  rw [show gf16Root ^ 14 = gf16Root ^ 13 * gf16Root by ring, gf16Root_pow_thirteen]
  linear_combination gf16Root_pow_four + gf16Root * gf16_two_eq_zero

/-- Power-table identity $\alpha^{15} = 1$ in `GF16`. -/
theorem gf16Root_pow_fifteen : gf16Root ^ 15 = 1 := by
  rw [show gf16Root ^ 15 = gf16Root ^ 14 * gf16Root by ring, gf16Root_pow_fourteen]
  linear_combination gf16Root_pow_four + gf16Root * gf16_two_eq_zero

/-- The root `gf16Root` is nonzero in `GF16`. -/
theorem gf16Root_ne_zero : gf16Root ≠ 0 := by
  intro h
  have h15 := gf16Root_pow_fifteen
  rw [h, zero_pow (by decide)] at h15
  exact zero_ne_one h15

/-- The primitive generator $\alpha \in \mathbb F_{16}^\times$ as a unit of `GF16`. -/
noncomputable def gf16Gen : GF16ˣ := Units.mk0 gf16Root gf16Root_ne_zero

/-- Defining expression for `gf16Gen`. -/
theorem gf16Gen_def : gf16Gen = Units.mk0 gf16Root gf16Root_ne_zero := by rw [gf16Gen]

@[simp, grind =]
theorem val_gf16Gen : (gf16Gen : GF16) = gf16Root := by rw [gf16Gen_def]; rfl

/-- `gf16Gen` has multiplicative order `15` in `GF16ˣ`. -/
theorem orderOf_gf16Gen : orderOf gf16Gen = 15 := by
  have hpow15 : gf16Gen ^ 15 = 1 := Units.ext (by simp [gf16Root_pow_fifteen])
  have hne3 : gf16Root ^ 3 ≠ 1 := by
    intro h3
    have h0 := gf16Root_pow_four_add_add_one
    rw [show gf16Root ^ 4 = gf16Root ^ 3 * gf16Root by ring, h3, one_mul] at h0
    have h1 : (1 : GF16) = 0 := by linear_combination h0 - gf16Root * gf16_two_eq_zero
    exact one_ne_zero h1
  have hne5 : gf16Root ^ 5 ≠ 1 := by
    intro h5
    rw [gf16Root_pow_five] at h5
    apply hne3
    linear_combination (gf16Root - 1) * h5 + (gf16Root - 1) * gf16_two_eq_zero
  rw [orderOf_eq_iff (by decide : 0 < 15)]
  refine ⟨hpow15, fun m hm15 hm0 hpowm ↦ ?_⟩
  set d := orderOf gf16Gen
  have hd_pos : 0 < d := orderOf_pos gf16Gen
  have hd_le : d ≤ m := orderOf_le_of_pow_eq_one hm0 hpowm
  have hd_dvd15 : d ∣ 15 := orderOf_dvd_of_pow_eq_one hpow15
  have hd_le14 : d ≤ 14 := by omega
  have h3_or_5 : d ∣ 3 ∨ d ∣ 5 := by
    interval_cases d <;> simp_all
  rcases h3_or_5 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hu : gf16Gen ^ 3 = 1 := by rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hne3 (by simpa using congrArg (Units.val : GF16ˣ → GF16) hu)
  · have hu : gf16Gen ^ 5 = 1 := by rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hne5 (by simpa using congrArg (Units.val : GF16ˣ → GF16) hu)

/-- `gf16Gen` generates the entire multiplicative group `GF16ˣ`. -/
theorem gf16Gen_zpowers : Subgroup.zpowers gf16Gen = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, orderOf_gf16Gen, natCard_units, natCard_gf16]
  decide

/-- `3` divides `Nat.card GF16 - 1 = 15`. -/
theorem gf16_dvd_three : 3 ∣ Nat.card GF16 - 1 := by
  rw [natCard_gf16]; decide

/-- In $\mathbb F_{16}$ with $n = 3$, the first fiber is
$\mathcal A_1 = \{1, \alpha^3, \alpha^2 + \alpha^3, \alpha + \alpha^3,
1 + \alpha + \alpha^2 + \alpha^3\}$. -/
theorem gf16_charFiber_zero :
    charFiber gf16Gen gf16Gen_zpowers gf16_dvd_three 0 =
      {1, gf16Root ^ 3, gf16Root ^ 2 + gf16Root ^ 3, gf16Root + gf16Root ^ 3,
        1 + gf16Root + gf16Root ^ 2 + gf16Root ^ 3} := by
  rw [gf16_charFiber_eq_image_range, natCard_gf16,
    show Finset.range ((2 ^ 4 - 1) / 3) = {0, 1, 2, 3, 4} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
    Fin.val_zero, val_gf16Gen, mul_zero, mul_one, add_zero, pow_zero,
    show 3 * 2 = 6 by rfl, show 3 * 3 = 9 by rfl, show 3 * 4 = 12 by rfl,
    gf16Root_pow_six, gf16Root_pow_nine, gf16Root_pow_twelve]

/-- In $\mathbb F_{16}$ with $n = 3$, the second fiber is
$\mathcal A_2 = \{\alpha, 1 + \alpha, 1 + \alpha + \alpha^3, 1 + \alpha + \alpha^2,
1 + \alpha^2 + \alpha^3\}$. -/
theorem gf16_charFiber_one :
    charFiber gf16Gen gf16Gen_zpowers gf16_dvd_three 1 =
      {gf16Root, 1 + gf16Root, 1 + gf16Root + gf16Root ^ 3, 1 + gf16Root + gf16Root ^ 2,
        1 + gf16Root ^ 2 + gf16Root ^ 3} := by
  rw [gf16_charFiber_eq_image_range, natCard_gf16,
    show Finset.range ((2 ^ 4 - 1) / 3) = {0, 1, 2, 3, 4} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
    Fin.val_one, val_gf16Gen, mul_zero, zero_add, pow_one,
    show 3 * 1 + 1 = 4 by rfl, show 3 * 2 + 1 = 7 by rfl,
    show 3 * 3 + 1 = 10 by rfl, show 3 * 4 + 1 = 13 by rfl,
    gf16Root_pow_four, gf16Root_pow_seven, gf16Root_pow_ten, gf16Root_pow_thirteen]

/-- In $\mathbb F_{16}$ with $n = 3$, the third fiber is
$\mathcal A_3 = \{\alpha^2, \alpha + \alpha^2, 1 + \alpha^2, \alpha + \alpha^2 + \alpha^3,
1 + \alpha^3\}$. -/
theorem gf16_charFiber_two :
    charFiber gf16Gen gf16Gen_zpowers gf16_dvd_three 2 =
      {gf16Root ^ 2, gf16Root + gf16Root ^ 2, 1 + gf16Root ^ 2,
        gf16Root + gf16Root ^ 2 + gf16Root ^ 3, 1 + gf16Root ^ 3} := by
  rw [gf16_charFiber_eq_image_range, natCard_gf16,
    show Finset.range ((2 ^ 4 - 1) / 3) = {0, 1, 2, 3, 4} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton,
    Fin.val_two, val_gf16Gen, mul_zero, zero_add,
    show 3 * 1 + 2 = 5 by rfl, show 3 * 2 + 2 = 8 by rfl,
    show 3 * 3 + 2 = 11 by rfl, show 3 * 4 + 2 = 14 by rfl,
    gf16Root_pow_five, gf16Root_pow_eight, gf16Root_pow_eleven, gf16Root_pow_fourteen]

/-- Explicit polynomial formula
$q_1 = x_1 + x_4 + x_3 x_4 + x_2 x_4 + x_1 x_2 x_3 x_4$ for $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_q1 :
    fiberCharPoly 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three 0 =
      MvPolynomial.X 0 + MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 3 +
        MvPolynomial.X 1 * MvPolynomial.X 3 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 := by
  rw [fiberCharPoly_eq_sum_range, natCard_gf16]
  simp only [show (2 ^ 4 - 1) / 3 = 5 by rfl, Fin.val_zero, add_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, mul_zero, mul_one]
  rw [elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 1) (a₁ := 0) (a₂ := 0)
        (a₃ := 0) (by decide) (by decide) (by decide) (by decide) (by simp),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 0) (a₁ := 0) (a₂ := 0)
        (a₃ := 1) (by decide) (by decide) (by decide) (by decide) (by simp),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 0) (a₁ := 0) (a₂ := 1)
        (a₃ := 1) (by decide) (by decide) (by decide) (by decide) (by simp [gf16Root_pow_six]),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 0) (a₁ := 1) (a₂ := 0)
        (a₃ := 1) (by decide) (by decide) (by decide) (by decide) (by simp [gf16Root_pow_nine]),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 1) (a₁ := 1) (a₂ := 1)
        (a₃ := 1) (by decide) (by decide) (by decide) (by decide)
        (by simp [gf16Root_pow_twelve, add_assoc])]
  simp only [pow_zero, pow_one, one_mul, mul_one]

/-- Explicit polynomial formula
$q_2 = x_2 + x_1 x_2 + x_1 x_2 x_4 + x_1 x_2 x_3 + x_1 x_3 x_4$ for $\mathbb F_{16}$ with
$n = 3$. -/
theorem gf16_q2 :
    fiberCharPoly 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three 1 =
      MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 := by
  rw [fiberCharPoly_eq_sum_range, natCard_gf16]
  simp only [show (2 ^ 4 - 1) / 3 = 5 by rfl, Fin.val_one, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, mul_zero, mul_one]
  rw [elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 0) (a₁ := 1) (a₂ := 0)
        (a₃ := 0) (by decide) (by decide) (by decide) (by decide) (by simp),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 1) (a₁ := 1) (a₂ := 0)
        (a₃ := 0) (by decide) (by decide) (by decide) (by decide) (by simp [gf16Root_pow_four]),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 1) (a₁ := 1) (a₂ := 0)
        (a₃ := 1) (by decide) (by decide) (by decide) (by decide) (by simp [gf16Root_pow_seven]),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 1) (a₁ := 1) (a₂ := 1)
        (a₃ := 0) (by decide) (by decide) (by decide) (by decide) (by simp [gf16Root_pow_ten]),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 1) (a₁ := 0) (a₂ := 1)
        (a₃ := 1) (by decide) (by decide) (by decide) (by decide)
        (by simp [gf16Root_pow_thirteen])]
  simp only [pow_zero, pow_one, one_mul, mul_one]

/-- Explicit polynomial formula
$q_3 = x_3 + x_2 x_3 + x_1 x_3 + x_2 x_3 x_4 + x_1 x_4$ for $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_q3 :
    fiberCharPoly 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three 2 =
      MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 +
        MvPolynomial.X 0 * MvPolynomial.X 3 := by
  rw [fiberCharPoly_eq_sum_range, natCard_gf16]
  simp only [show (2 ^ 4 - 1) / 3 = 5 by rfl, Fin.val_two, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, mul_zero, mul_one]
  rw [elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 0) (a₁ := 0) (a₂ := 1)
        (a₃ := 0) (by decide) (by decide) (by decide) (by decide) (by simp),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 0) (a₁ := 1) (a₂ := 1)
        (a₃ := 0) (by decide) (by decide) (by decide) (by decide) (by simp [gf16Root_pow_five]),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 1) (a₁ := 0) (a₂ := 1)
        (a₃ := 0) (by decide) (by decide) (by decide) (by decide) (by simp [gf16Root_pow_eight]),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 0) (a₁ := 1) (a₂ := 1)
        (a₃ := 1) (by decide) (by decide) (by decide) (by decide) (by simp [gf16Root_pow_eleven]),
      elemMonomial_two_four gf16Gen gf16Gen_zpowers gf16_finrank (a₀ := 1) (a₁ := 0) (a₂ := 0)
        (a₃ := 1) (by decide) (by decide) (by decide) (by decide)
        (by simp [gf16Root_pow_fourteen])]
  simp only [pow_zero, pow_one, one_mul, mul_one]

private lemma gf16_basis_one :
    fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three 1 =
      charPolyQuotientMk 2 4 (MvPolynomial.X 0) + charPolyQuotientMk 2 4 (MvPolynomial.X 3) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 2) * charPolyQuotientMk 2 4 (MvPolynomial.X 3) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 1) * charPolyQuotientMk 2 4 (MvPolynomial.X 3) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 0) * charPolyQuotientMk 2 4 (MvPolynomial.X 1) *
          charPolyQuotientMk 2 4 (MvPolynomial.X 2) *
          charPolyQuotientMk 2 4 (MvPolynomial.X 3) := by
  change fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three (0 : Fin 3).succ = _
  rw [fiberBasisQuot_succ, gf16_q1]
  simp only [map_add, map_mul]

private lemma gf16_basis_two :
    fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three 2 =
      charPolyQuotientMk 2 4 (MvPolynomial.X 1) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 0) * charPolyQuotientMk 2 4 (MvPolynomial.X 1) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 0) * charPolyQuotientMk 2 4 (MvPolynomial.X 1) *
          charPolyQuotientMk 2 4 (MvPolynomial.X 3) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 0) * charPolyQuotientMk 2 4 (MvPolynomial.X 1) *
          charPolyQuotientMk 2 4 (MvPolynomial.X 2) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 0) * charPolyQuotientMk 2 4 (MvPolynomial.X 2) *
          charPolyQuotientMk 2 4 (MvPolynomial.X 3) := by
  change fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three (1 : Fin 3).succ = _
  rw [fiberBasisQuot_succ, gf16_q2]
  simp only [map_add, map_mul]

private lemma gf16_basis_three :
    fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three 3 =
      charPolyQuotientMk 2 4 (MvPolynomial.X 2) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 1) * charPolyQuotientMk 2 4 (MvPolynomial.X 2) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 0) * charPolyQuotientMk 2 4 (MvPolynomial.X 2) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 1) * charPolyQuotientMk 2 4 (MvPolynomial.X 2) *
          charPolyQuotientMk 2 4 (MvPolynomial.X 3) +
        charPolyQuotientMk 2 4 (MvPolynomial.X 0) * charPolyQuotientMk 2 4 (MvPolynomial.X 3) := by
  change fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three (2 : Fin 3).succ = _
  rw [fiberBasisQuot_succ, gf16_q3]
  simp only [map_add, map_mul]

/-- Multiplication identity $q_1^2 \equiv 5 + 2 q_2 + 2 q_3$ (`[5, 0, 2, 2]`) in
`CharPolyQuotient 2 4` for $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_q1_mul_q1 :
    let C := fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three
    C 1 * C 1 = 5 + 2 * C 2 + 2 * C 3 := by
  dsimp only; rw [gf16_basis_one, gf16_basis_two, gf16_basis_three]
  ring_nf; simp_rw [mk24_X_sq]; ring

/-- Multiplication identity $q_1 q_2 \equiv 2 q_1 + 2 q_2 + q_3$ (`[0, 2, 2, 1]`) in
`CharPolyQuotient 2 4` for $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_q1_mul_q2 :
    let C := fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three
    C 1 * C 2 = 2 * C 1 + 2 * C 2 + C 3 := by
  dsimp only; rw [gf16_basis_one, gf16_basis_two, gf16_basis_three]
  ring_nf; simp_rw [mk24_X_sq]; ring

/-- Multiplication identity $q_1 q_3 \equiv 2 q_1 + q_2 + 2 q_3$ (`[0, 2, 1, 2]`) in
`CharPolyQuotient 2 4` for $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_q1_mul_q3 :
    let C := fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three
    C 1 * C 3 = 2 * C 1 + C 2 + 2 * C 3 := by
  dsimp only; rw [gf16_basis_one, gf16_basis_two, gf16_basis_three]
  ring_nf; simp_rw [mk24_X_sq]; ring

/-- Multiplication identity $q_2^2 \equiv 5 + 2 q_1 + 2 q_3$ (`[5, 2, 0, 2]`) in
`CharPolyQuotient 2 4` for $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_q2_mul_q2 :
    let C := fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three
    C 2 * C 2 = 5 + 2 * C 1 + 2 * C 3 := by
  dsimp only; rw [gf16_basis_one, gf16_basis_two, gf16_basis_three]
  ring_nf; simp_rw [mk24_X_sq]; ring

/-- Multiplication identity $q_2 q_3 \equiv q_1 + 2 q_2 + 2 q_3$ (`[0, 1, 2, 2]`) in
`CharPolyQuotient 2 4` for $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_q2_mul_q3 :
    let C := fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three
    C 2 * C 3 = C 1 + 2 * C 2 + 2 * C 3 := by
  dsimp only; rw [gf16_basis_one, gf16_basis_two, gf16_basis_three]
  ring_nf; simp_rw [mk24_X_sq]; ring

/-- Multiplication identity $q_3^2 \equiv 5 + 2 q_1 + 2 q_2$ (`[5, 2, 2, 0]`) in
`CharPolyQuotient 2 4` for $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_q3_mul_q3 :
    let C := fiberBasisQuot 2 gf16Gen gf16Gen_zpowers gf16_finrank gf16_dvd_three
    C 3 * C 3 = 5 + 2 * C 1 + 2 * C 2 := by
  dsimp only; rw [gf16_basis_one, gf16_basis_two, gf16_basis_three]
  ring_nf; simp_rw [mk24_X_sq]; ring

end GF16Example

end Papers.arxiv_2102_07411

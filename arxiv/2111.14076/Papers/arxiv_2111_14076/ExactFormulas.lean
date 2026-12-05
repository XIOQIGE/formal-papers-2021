module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, Minh Quy Pham, Thang Pham,
   "Structural theorems on the distance sets over finite fields", arXiv:2111.14076,
   https://arxiv.org/abs/2111.14076. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14076.ConeAndSphereFourier

/-!
# Exact Fourier Formulas for Square and Zero Quadratic Distances

Exact identities expressing $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$ and $\mathcal{ZR}(A)/2$ for
finite subsets $A \subseteq F^d$ in terms of $\Omega^+(A)$, $\Omega^-(A)$, and $\Omega^0(A)$ over
finite fields of odd characteristic, partitioned by dimension and field cardinality modulo $4$.

## Main declarations

- **Odd-dimensional $\mathcal{SQ} + \mathcal{ZR}/2$**:
  `sqDistCount_add_half_zeroDistCount_of_three_three`,
  `sqDistCount_add_half_zeroDistCount_of_odd_one_or_one`,
  `sqDistCount_add_half_zeroDistCount_odd_cases`.
- **Even-dimensional $\mathcal{SQ} + \mathcal{ZR}/2$**: `sqDistCount_add_half_zeroDistCount_even`,
  `sqDistCount_add_half_zeroDistCount_even_two_mod_four`,
  `sqDistCount_add_half_zeroDistCount_even_sign_dichotomy`,
  `sqDistCount_add_half_zeroDistCount_even_le_max`, `sqDistCount_add_half_zeroDistCount_even_cases`.
- **Odd-dimensional $\mathcal{ZR}/2$**: `half_zeroDistCount_of_three_three`,
  `half_zeroDistCount_of_odd_one_or_one`, `half_zeroDistCount_odd_cases`.
- **Even-dimensional $\mathcal{ZR}/2$**: `half_zeroDistCount_of_two_three`,
  `half_zeroDistCount_of_even_zero_or_one`, `half_zeroDistCount_even_cases`.
- **Witnesses**: `exactFormulas_odd_three_three_witness_zmod3`,
  `exactFormulas_odd_one_witness_zmod3`, `exactFormulas_even_two_three_witness_zmod3`,
  `exactFormulas_even_zero_or_one_witness`.

## Source correspondence

`main.tex`, Section 3 (``, ``,
``, ``).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2111_14076.FiniteFieldDistance

open FiniteFieldRestriction (quadGaussSum)

/-! ### Private Helpers -/

private lemma quadraticChar_pow_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : Odd k) (a : F) : (quadraticChar F a : ℂ) ^ k = (quadraticChar F a : ℂ) := by
  rcases hk with ⟨m, rfl⟩
  by_cases ha : a = 0
  · subst ha; simp
  · have hsq : (quadraticChar F a : ℂ) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one ha
    rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]

private lemma quadraticChar_pow_of_even {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : Even k) {a : F} (ha : a ≠ 0) : (quadraticChar F a : ℂ) ^ k = 1 := by
  rcases hk with ⟨m, rfl⟩
  have hsq : (quadraticChar F a : ℂ) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one ha
  rw [← two_mul, pow_mul, hsq, one_pow]

private lemma sum_erase_zero_even_pow_mul_normFourier_sq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d n : ℕ} (hn : Even n) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) :
    ∑ m : Fin d → F, (∑ u ∈ Finset.univ.erase (0 : F),
        (quadraticChar F u : ℂ) ^ n * e (u * sqNorm m)) *
        ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) * (omegaZero e A : ℂ) -
        (Fintype.card F : ℂ) ^ (-(d : ℤ)) * (A.card : ℂ) := by
  have hinner : ∀ a : F, ∑ u ∈ Finset.univ.erase (0 : F),
      (quadraticChar F u : ℂ) ^ n * e (u * a) =
      (if a = 0 then (Fintype.card F : ℂ) else 0) - 1 := fun a ↦ by
    rw [Finset.sum_congr rfl fun u hu ↦ by
        rw [quadraticChar_pow_of_even hn (Finset.mem_erase.mp hu).1, one_mul]]
    have hsplit := Finset.add_sum_erase Finset.univ (fun u : F ↦ e (u * a))
      (Finset.mem_univ (0 : F))
    simp only [zero_mul, AddChar.map_zero_eq_one] at hsplit
    have htot : ∑ u : F, e (u * a) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
      simpa [AddChar.mulShift_apply] using AddChar.sum_mulShift a he
    rw [htot] at hsplit; linear_combination hsplit
  have hpl : ∑ m : Fin d → F, ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ (-(d : ℤ)) * (A.card : ℂ) := by
    have hR := congrArg (fun r : ℝ ↦ (r : ℂ)) (plancherel_normFourier_setIndicator he A)
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      show (-(d : ℝ)) = ((-(d : ℤ) : ℤ) : ℝ) by simp, Real.rpow_intCast, Complex.ofReal_zpow,
      Complex.ofReal_natCast] at hR; exact hR
  simp_rw [hinner, sub_mul, one_mul, Finset.sum_sub_distrib]; congr 1
  rw [omegaZero_def, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp

private lemma sum_erase_zero_odd_pow_mul_normFourier_sq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {d n : ℕ} (hn : Odd n) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    ∑ m : Fin d → F, (∑ u ∈ Finset.univ.erase (0 : F),
        (quadraticChar F u : ℂ) ^ n * e (u * sqNorm m)) *
        ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) =
      quadGaussSum e 1 * ((omegaPos e A : ℂ) - (omegaNeg e A : ℂ)) := by
  have hinner : ∀ a : F, ∑ u ∈ Finset.univ.erase (0 : F),
      (quadraticChar F u : ℂ) ^ n * e (u * a) = (quadraticChar F a : ℂ) * quadGaussSum e 1 := by
    intro a; rw [Finset.sum_congr rfl fun u _ ↦ by rw [quadraticChar_pow_of_odd hn u]]
    by_cases ha : a = 0
    · subst ha; have hz : ∑ u : F, (quadraticChar F u : ℂ) = 0 := by
        exact_mod_cast quadraticChar_sum_zero hF
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), quadraticChar_zero, Int.cast_zero,
        zero_add] at hz
      simp_rw [mul_zero, AddChar.map_zero_eq_one, mul_one, hz, quadraticChar_zero, Int.cast_zero,
        zero_mul]
    · rw [show ∑ u ∈ Finset.univ.erase (0 : F), (quadraticChar F u : ℂ) * e (u * a) =
          ∑ u : F, (quadraticChar F u : ℂ) * e (u * a) from by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]; simp,
        ← FiniteFieldRestriction.quadGaussSum_eq_quadraticChar_mul hF he ha,
        FiniteFieldRestriction.quadGaussSum_eq_gaussSum hF he ha, gaussSum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [MulChar.ringHomComp_apply, eq_intCast, AddChar.mulShift_apply, mul_comm a u]
  have hχ : ∀ m : Fin d → F, (quadraticChar F (sqNorm m) : ℂ) =
      (if quadraticChar F (sqNorm m) = 1 then 1 else 0) -
        (if quadraticChar F (sqNorm m) = -1 then 1 else 0) := fun m ↦ by
    by_cases hm0 : sqNorm m = 0
    · simp [quadraticChar_eq_zero_iff.mpr hm0]
    · rcases quadraticChar_dichotomy hm0 with h1 | h1 <;> simp [h1]
  simp_rw [hinner, mul_right_comm _ (quadGaussSum e 1), ← Finset.sum_mul]
  rw [mul_comm _ (quadGaussSum e 1)]; congr 1
  simp_rw [hχ, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  rw [omegaPos_def, omegaNeg_def, Complex.ofReal_sum, Complex.ofReal_sum]

private lemma ofReal_sq_add_half_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (A : Finset (Fin d → F)) (x : ℝ)
    (h : (sqDistCount A : ℂ) + (zeroDistCount A : ℂ) / 2 = (A.card : ℂ) ^ 2 / 2 + (x : ℂ)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 = (A.card : ℝ) ^ 2 / 2 + x := by
  apply Complex.ofReal_inj.mp; push_cast; exact h

private lemma ofReal_half_eq_div {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (A : Finset (Fin d → F)) (x : ℝ)
    (h : (zeroDistCount A : ℂ) / 2 = (A.card : ℂ) ^ 2 / (2 * (Fintype.card F : ℂ)) + (x : ℂ)) :
    (zeroDistCount A : ℝ) / 2 = (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) + x := by
  apply Complex.ofReal_inj.mp; push_cast; exact h

private lemma eval_even_cone_term {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d n : ℕ} (hn : Even n) {e : AddChar F ℂ} (he : e.IsPrimitive) (A : Finset (Fin d → F))
    (c : ℂ) (s : ℝ) (a b : ℤ)
    (ha : (Fintype.card F : ℂ) ^ ((d : ℤ) - 1) * c * (Fintype.card F : ℂ) =
      (s : ℂ) * (Fintype.card F : ℂ) ^ a)
    (hb : (Fintype.card F : ℂ) ^ ((d : ℤ) - 1) * c * (Fintype.card F : ℂ) ^ (-(d : ℤ)) =
      (s : ℂ) * (Fintype.card F : ℂ) ^ b) :
    ((Fintype.card F : ℂ) ^ ((d : ℤ) - 1) * c / 2) * ∑ m : Fin d → F,
        (∑ u ∈ Finset.univ.erase (0 : F), (quadraticChar F u : ℂ) ^ n * e (u * sqNorm m)) *
          ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) =
      ((s * ((Fintype.card F : ℝ) ^ (a : ℝ) / 2 * omegaZero e A -
        (Fintype.card F : ℝ) ^ (b : ℝ) * (A.card : ℝ) / 2) : ℝ) : ℂ) := by
  rw [sum_erase_zero_even_pow_mul_normFourier_sq hn he A]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Real.rpow_intCast, Complex.ofReal_zpow]
  linear_combination (omegaZero e A : ℂ) / 2 * ha - (A.card : ℂ) / 2 * hb

private lemma eval_odd_cone_term {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d n : ℕ} (hn : Odd n) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) (c : ℂ) (s : ℝ) (a : ℤ)
    (ha : c * quadGaussSum e 1 = (s : ℂ) * (Fintype.card F : ℂ) ^ a) :
    (c / 2) * ∑ m : Fin d → F, (∑ u ∈ Finset.univ.erase (0 : F),
        (quadraticChar F u : ℂ) ^ n * e (u * sqNorm m)) *
        ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) =
      ((s * ((Fintype.card F : ℝ) ^ (a : ℝ) / 2 * omegaPos e A -
        (Fintype.card F : ℝ) ^ (a : ℝ) / 2 * omegaNeg e A) : ℝ) : ℂ) := by
  rw [sum_erase_zero_odd_pow_mul_normFourier_sq hF hn he A]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Real.rpow_intCast, Complex.ofReal_zpow]
  linear_combination ((omegaPos e A : ℂ) - (omegaNeg e A : ℂ)) / 2 * ha

private lemma sqDistCount_add_half_zeroDistCount_of_odd_sign {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {d : ℕ} (hd : Odd d) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) (s : ℝ)
    (hs : (quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ (d + 1) =
      (s : ℂ) * (Fintype.card F : ℂ) ^ ((d + 1) / 2)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 = (A.card : ℝ) ^ 2 / 2 +
      s * ((Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) / 2 * omegaZero e A -
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2) := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases hd with ⟨k, rfl⟩
  have hsum := sqDistCount_add_half_zeroDistCount_eq_sum hF he A
  rw [quadraticChar_pow_of_odd ⟨k, rfl⟩ (-1 : F), mul_assoc _ (quadraticChar F (-1) : ℂ),
    eval_even_cone_term ⟨k + 1, by omega⟩ he A _ s (3 * k + 2 : ℤ) (k : ℤ)
      (by rw [hs, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
          nth_rw 3 [← zpow_one (Fintype.card F : ℂ)]
          rw [← zpow_natCast _ (k + 1), mul_left_comm, ← zpow_add₀ hqC, mul_assoc (s : ℂ),
            ← zpow_add₀ hqC]; congr 2; omega)
      (by rw [hs, show (2 * k + 1 + 1) / 2 = k + 1 by omega, ← zpow_natCast _ (k + 1),
            mul_left_comm, ← zpow_add₀ hqC, mul_assoc (s : ℂ), ← zpow_add₀ hqC]
          congr 2; omega)] at hsum
  rw [show (3 * ((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = ((3 * k + 2 : ℤ) : ℝ) by push_cast; ring,
    show (((2 * k + 1 : ℕ) : ℝ) - 1) / 2 = ((k : ℤ) : ℝ) by push_cast; ring]
  exact ofReal_sq_add_half_eq A _ hsum

private lemma half_zeroDistCount_of_odd_sign {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d : ℕ} (hd : Odd d) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) (s : ℝ)
    (hs : (quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ (d + 1) =
      (s : ℂ) * (Fintype.card F : ℂ) ^ ((d + 1) / 2)) :
    (zeroDistCount A : ℝ) / 2 = (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
      s * ((Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaPos e A -
        (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaNeg e A) := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases hd with ⟨k, rfl⟩
  have hsum := half_zeroDistCount_eq_sum hF he A
  rw [quadraticChar_pow_of_odd ⟨k, rfl⟩ (-1 : F),
    eval_odd_cone_term hF ⟨k, rfl⟩ he A _ s (3 * k + 1 : ℤ) (by
      rw [mul_assoc (_ * _), ← pow_succ, mul_assoc _ (quadraticChar F (-1) : ℂ), hs,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega, ← zpow_natCast _ (k + 1), mul_left_comm,
        ← zpow_add₀ hqC]; congr 2; omega)] at hsum
  rw [show (3 * ((2 * k + 1 : ℕ) : ℝ) - 1) / 2 = ((3 * k + 1 : ℤ) : ℝ) by push_cast; ring]
  exact ofReal_half_eq_div A _ hsum

private lemma half_zeroDistCount_of_even_sign {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d : ℕ} (hd : Even d) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) (s : ℝ)
    (hs : quadGaussSum e 1 ^ d = (s : ℂ) * (Fintype.card F : ℂ) ^ (d / 2)) :
    (zeroDistCount A : ℝ) / 2 = (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
      s * ((Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaZero e A -
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2) := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases hd with ⟨k, rfl⟩
  have hsum := half_zeroDistCount_eq_sum hF he A
  rw [quadraticChar_pow_of_even ⟨k, rfl⟩ (neg_ne_zero.mpr one_ne_zero), mul_one,
    eval_even_cone_term ⟨k, rfl⟩ he A _ s (3 * k : ℤ) ((k : ℤ) - 1)
      (by rw [hs, show (k + k) / 2 = k by omega]; nth_rw 3 [← zpow_one (Fintype.card F : ℂ)]
          rw [← zpow_natCast _ k, mul_left_comm, ← zpow_add₀ hqC, mul_assoc (s : ℂ),
            ← zpow_add₀ hqC]; congr 2; omega)
      (by rw [hs, show (k + k) / 2 = k by omega, ← zpow_natCast _ k, mul_left_comm,
            ← zpow_add₀ hqC, mul_assoc (s : ℂ), ← zpow_add₀ hqC]; congr 2; omega)] at hsum
  rw [show 3 * ((k + k : ℕ) : ℝ) / 2 = ((3 * k : ℤ) : ℝ) by push_cast; ring,
    show (((k + k : ℕ) : ℝ) - 2) / 2 = (((k : ℤ) - 1 : ℤ) : ℝ) by push_cast; ring]
  exact ofReal_half_eq_div A _ hsum

private lemma sqDistCount_add_half_zeroDistCount_of_even_sign {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {d : ℕ} (hd : Even d) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) (s : ℝ)
    (hs : quadGaussSum e 1 ^ (d + 2) = (s : ℂ) * (Fintype.card F : ℂ) ^ ((d + 2) / 2)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 = (A.card : ℝ) ^ 2 / 2 +
      s * ((Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaPos e A -
        (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaNeg e A) := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases hd with ⟨k, rfl⟩
  have hsum := sqDistCount_add_half_zeroDistCount_eq_sum hF he A
  rw [quadraticChar_pow_of_even ⟨k, rfl⟩ (neg_ne_zero.mpr one_ne_zero), mul_one,
    show k + k + 1 = 2 * k + 1 by omega,
    eval_odd_cone_term hF ⟨k, rfl⟩ he A _ s (3 * k : ℤ) (by
      rw [mul_assoc, ← pow_succ, show 2 * k + 1 + 1 = k + k + 2 by omega, hs,
        show (k + k + 2) / 2 = k + 1 by omega, ← zpow_natCast _ (k + 1), mul_left_comm,
        ← zpow_add₀ hqC]; congr 2; omega)] at hsum
  rw [show 3 * ((k + k : ℕ) : ℝ) / 2 = ((3 * k : ℤ) : ℝ) by push_cast; ring]
  exact ofReal_sq_add_half_eq A _ hsum

/-! ### 1. Odd Dimensions: `SQ(A) + ZR(A)/2` -/

section OddSqAddHalfZero

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Exact formula for $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$ when $d \equiv 3 \pmod 4$ and
$|F| \equiv 3 \pmod 4$. -/
theorem sqDistCount_add_half_zeroDistCount_of_three_three {d : ℕ} (hd : d % 4 = 3)
    (hq : Fintype.card F % 4 = 3) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
      (A.card : ℝ) ^ 2 / 2 -
        (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) / 2 * omegaZero e A +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 := by
  have hF := ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inr hq)
  have hG := quadraticChar_neg_one_mul_quadGaussSum_pow_of_zero_three (F := F) he (n := d + 1)
    (by omega) hq
  linarith [sqDistCount_add_half_zeroDistCount_of_odd_sign hF (Nat.odd_iff.mpr (by omega)) he A (-1)
    (by simpa using hG)]

/-- Exact formula for $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$ over a finite field of odd
characteristic when $d \equiv 1 \pmod 4$, or $d \equiv 3 \pmod 4$ and $|F| \equiv 1 \pmod 4$. -/
theorem sqDistCount_add_half_zeroDistCount_of_odd_one_or_one (hF : ringChar F ≠ 2) {d : ℕ}
    (hcase : d % 4 = 1 ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 1)) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
      (A.card : ℝ) ^ 2 / 2 +
        (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) / 2 * omegaZero e A -
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 := by
  have hodd : Odd d := Nat.odd_iff.mpr (by rcases hcase with h1 | ⟨h3, _⟩ <;> omega)
  have hcase' : (d + 1) % 4 = 2 ∨ ((d + 1) % 4 = 0 ∧ Fintype.card F % 4 = 1) := by
    rcases hcase with h1 | ⟨h3, hq1⟩ <;> [left; right] <;> [omega; exact ⟨by omega, hq1⟩]
  have hG := quadraticChar_neg_one_mul_quadGaussSum_pow_of_two_or_one (F := F) hF he (n := d + 1)
    hcase'
  linarith [sqDistCount_add_half_zeroDistCount_of_odd_sign hF hodd he A 1 (by simpa using hG)]

/-- Combined odd-dimensional exact formulas for $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$ over a
finite field of odd characteristic. -/
theorem sqDistCount_add_half_zeroDistCount_odd_cases (hF : ringChar F ≠ 2) {d : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (d % 4 = 3 → Fintype.card F % 4 = 3 →
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / 2 -
          (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) / 2 * omegaZero e A +
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2) ∧
    ((d % 4 = 1 ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 1)) →
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / 2 +
          (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) / 2 * omegaZero e A -
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2) :=
  ⟨fun hd hq ↦ sqDistCount_add_half_zeroDistCount_of_three_three hd hq he A,
   fun hcase ↦ sqDistCount_add_half_zeroDistCount_of_odd_one_or_one hF hcase he A⟩

end OddSqAddHalfZero

/-! ### 2. Even Dimensions: `SQ(A) + ZR(A)/2` -/

section EvenSqAddHalfZero

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Complex spectral formula for $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$ in even dimension
$d \ge 2$ over a finite field of odd characteristic. -/
theorem sqDistCount_add_half_zeroDistCount_even (hF : ringChar F ≠ 2) {d : ℕ} (hd2 : 2 ≤ d)
    (hd : Even d) {e : AddChar F ℂ} (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (sqDistCount A : ℂ) + (zeroDistCount A : ℂ) / 2 =
      (A.card : ℂ) ^ 2 / 2 +
        ((Fintype.card F : ℂ) ^ (d - 1) * quadGaussSum e 1 ^ (d + 2) / 2) *
          (omegaPos e A : ℂ) -
        ((Fintype.card F : ℂ) ^ (d - 1) * quadGaussSum e 1 ^ (d + 2) / 2) *
          (omegaNeg e A : ℂ) := by
  have hd1 : 1 ≤ d := by omega
  have hsum := sqDistCount_add_half_zeroDistCount_eq_sum hF he A
  rw [sum_erase_zero_odd_pow_mul_normFourier_sq hF hd.add_one he A,
    quadraticChar_pow_of_even hd (neg_ne_zero.mpr one_ne_zero), mul_one,
    show (Fintype.card F : ℂ) ^ ((d : ℤ) - 1) = (Fintype.card F : ℂ) ^ (d - 1) by
      rw [← zpow_natCast, Nat.cast_sub hd1]; rfl] at hsum
  rw [hsum, show d + 2 = (d + 1) + 1 by omega, pow_succ]; ring

/-- Exact real formula for $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$ when $d \equiv 2 \pmod 4$
over a finite field of odd characteristic. -/
theorem sqDistCount_add_half_zeroDistCount_even_two_mod_four (hF : ringChar F ≠ 2) {d : ℕ}
    (hd : d % 4 = 2) {e : AddChar F ℂ} (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
      (A.card : ℝ) ^ 2 / 2 +
        (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaPos e A -
        (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaNeg e A := by
  have hG := quadGaussSum_pow_of_mod_four_eq_zero (F := F) hF he (n := d + 2) (by omega)
  linarith [sqDistCount_add_half_zeroDistCount_of_even_sign hF
    (Nat.even_iff.mpr (by omega)) he A 1 (by simpa using hG)]

/-- Sign dichotomy for $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$ in even dimension $d \ge 2$ over a
finite field of odd characteristic. -/
theorem sqDistCount_add_half_zeroDistCount_even_sign_dichotomy (hF : ringChar F ≠ 2) {d : ℕ}
    (hd2 : 2 ≤ d) (hd : Even d) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
      (A.card : ℝ) ^ 2 / 2 +
        (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaPos e A -
        (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaNeg e A ∨
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
      (A.card : ℝ) ^ 2 / 2 -
        (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaPos e A +
        (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaNeg e A := by
  have hd_mod : d % 4 = 2 ∨ d % 4 = 0 := by obtain ⟨k, rfl⟩ := hd; omega
  rcases hd_mod with hd2m | hd0m
  · exact Or.inl (sqDistCount_add_half_zeroDistCount_even_two_mod_four hF hd2m he A)
  · rcases card_mod_four_eq_one_or_three hF with hq1 | hq3
    · have hG := quadGaussSum_pow_of_zero_or_one (F := F) hF he (n := d + 2)
        (Or.inr ⟨by omega, hq1⟩)
      have h := sqDistCount_add_half_zeroDistCount_of_even_sign hF hd he A 1 (by simpa using hG)
      exact Or.inl (by linarith)
    · have hG := quadGaussSum_pow_of_two_three (F := F) he (n := d + 2) (by omega) hq3
      have h := sqDistCount_add_half_zeroDistCount_of_even_sign hF hd he A (-1) (by simpa using hG)
      exact Or.inr (by linarith)

/-- Spectral upper bound on $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$ in even dimension $d \ge 2$ over
a finite field of odd characteristic in terms of $\max(\Omega^+(A), \Omega^-(A))$. -/
theorem sqDistCount_add_half_zeroDistCount_even_le_max (hF : ringChar F ≠ 2) {d : ℕ}
    (hd2 : 2 ≤ d) (hd : Even d) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 ≤
      (A.card : ℝ) ^ 2 / 2 +
        (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * max (omegaPos e A) (omegaNeg e A) := by
  have hc : 0 ≤ (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  rcases sqDistCount_add_half_zeroDistCount_even_sign_dichotomy hF hd2 hd he A with h | h
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left (omegaPos e A) (omegaNeg e A)) hc
    linarith [mul_nonneg hc (omegaNeg_nonneg e A)]
  · have h1 := mul_le_mul_of_nonneg_left (le_max_right (omegaPos e A) (omegaNeg e A)) hc
    linarith [mul_nonneg hc (omegaPos_nonneg e A)]

/-- Combined even-dimensional formulas for $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$ over a finite
field of odd characteristic. -/
theorem sqDistCount_add_half_zeroDistCount_even_cases (hF : ringChar F ≠ 2) {d : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (2 ≤ d → Even d →
      (sqDistCount A : ℂ) + (zeroDistCount A : ℂ) / 2 =
        (A.card : ℂ) ^ 2 / 2 +
          ((Fintype.card F : ℂ) ^ (d - 1) * quadGaussSum e 1 ^ (d + 2) / 2) *
            (omegaPos e A : ℂ) -
          ((Fintype.card F : ℂ) ^ (d - 1) * quadGaussSum e 1 ^ (d + 2) / 2) *
            (omegaNeg e A : ℂ)) ∧
    (d % 4 = 2 →
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / 2 +
          (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaPos e A -
          (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaNeg e A) :=
  ⟨fun hd2 hd ↦ sqDistCount_add_half_zeroDistCount_even hF hd2 hd he A,
   fun hd ↦ sqDistCount_add_half_zeroDistCount_even_two_mod_four hF hd he A⟩

end EvenSqAddHalfZero

/-! ### 3. Odd Dimensions: `ZR(A)/2` -/

section OddHalfZero

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Exact formula for $\mathcal{ZR}(A)/2$ when $d \equiv 3 \pmod 4$ and
$|F| \equiv 3 \pmod 4$. -/
theorem half_zeroDistCount_of_three_three {d : ℕ} (hd : d % 4 = 3) (hq : Fintype.card F % 4 = 3)
    {e : AddChar F ℂ} (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (zeroDistCount A : ℝ) / 2 =
      (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
        (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaPos e A +
        (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaNeg e A := by
  have hF := ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inr hq)
  have hG := quadraticChar_neg_one_mul_quadGaussSum_pow_of_zero_three (F := F) he (n := d + 1)
    (by omega) hq
  linarith [half_zeroDistCount_of_odd_sign hF (Nat.odd_iff.mpr (by omega)) he A (-1)
    (by simpa using hG)]

/-- Exact formula for $\mathcal{ZR}(A)/2$ over a finite field of odd characteristic when
$d \equiv 1 \pmod 4$, or $d \equiv 3 \pmod 4$ and $|F| \equiv 1 \pmod 4$. -/
theorem half_zeroDistCount_of_odd_one_or_one (hF : ringChar F ≠ 2) {d : ℕ}
    (hcase : d % 4 = 1 ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 1)) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (zeroDistCount A : ℝ) / 2 =
      (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
        (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaPos e A -
        (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaNeg e A := by
  have hodd : Odd d := Nat.odd_iff.mpr (by rcases hcase with h1 | ⟨h3, _⟩ <;> omega)
  have hcase' : (d + 1) % 4 = 2 ∨ ((d + 1) % 4 = 0 ∧ Fintype.card F % 4 = 1) := by
    rcases hcase with h1 | ⟨h3, hq1⟩ <;> [left; right] <;> [omega; exact ⟨by omega, hq1⟩]
  have hG := quadraticChar_neg_one_mul_quadGaussSum_pow_of_two_or_one (F := F) hF he (n := d + 1)
    hcase'
  linarith [half_zeroDistCount_of_odd_sign hF hodd he A 1 (by simpa using hG)]

/-- Combined odd-dimensional exact formulas for $\mathcal{ZR}(A)/2$ over a finite field of odd
characteristic. -/
theorem half_zeroDistCount_odd_cases (hF : ringChar F ≠ 2) {d : ℕ} {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (d % 4 = 3 → Fintype.card F % 4 = 3 →
      (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
          (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaPos e A +
          (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaNeg e A) ∧
    ((d % 4 = 1 ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 1)) →
      (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
          (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaPos e A -
          (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaNeg e A) :=
  ⟨fun hd hq ↦ half_zeroDistCount_of_three_three hd hq he A,
   fun hcase ↦ half_zeroDistCount_of_odd_one_or_one hF hcase he A⟩

end OddHalfZero

/-! ### 4. Even Dimensions: `ZR(A)/2` -/

section EvenHalfZero

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Exact formula for $\mathcal{ZR}(A)/2$ when $d \equiv 2 \pmod 4$ and
$|F| \equiv 3 \pmod 4$. -/
theorem half_zeroDistCount_of_two_three {d : ℕ} (hd : d % 4 = 2) (hq : Fintype.card F % 4 = 3)
    {e : AddChar F ℂ} (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (zeroDistCount A : ℝ) / 2 =
      (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
        (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaZero e A +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  have hF := ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inr hq)
  have hG := quadGaussSum_pow_of_two_three (F := F) he hd hq
  linarith [half_zeroDistCount_of_even_sign hF (Nat.even_iff.mpr (by omega)) he A (-1)
    (by simpa using hG)]

/-- Exact formula for $\mathcal{ZR}(A)/2$ over a finite field of odd characteristic when
$d \equiv 0 \pmod 4$, or $d \equiv 2 \pmod 4$ and $|F| \equiv 1 \pmod 4$ (holding down to $d = 0$).
-/
theorem half_zeroDistCount_of_even_zero_or_one (hF : ringChar F ≠ 2) {d : ℕ}
    (hcase : d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1)) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (zeroDistCount A : ℝ) / 2 =
      (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
        (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaZero e A -
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  have hev : Even d := Nat.even_iff.mpr (by rcases hcase with h0 | ⟨h2, _⟩ <;> omega)
  have hG := quadGaussSum_pow_of_zero_or_one (F := F) hF he hcase
  linarith [half_zeroDistCount_of_even_sign hF hev he A 1 (by simpa using hG)]

/-- Combined even-dimensional exact formulas for $\mathcal{ZR}(A)/2$ over a finite field of odd
characteristic. -/
theorem half_zeroDistCount_even_cases (hF : ringChar F ≠ 2) {d : ℕ} {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (d % 4 = 2 → Fintype.card F % 4 = 3 →
      (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
          (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaZero e A +
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2) ∧
    ((d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1)) →
      (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
          (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaZero e A -
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2) :=
  ⟨fun hd hq ↦ half_zeroDistCount_of_two_three hd hq he A,
   fun hcase ↦ half_zeroDistCount_of_even_zero_or_one hF hcase he A⟩

end EvenHalfZero

/-! ### 5. Concrete Witnesses over `ZMod 3` and `ZMod 5` -/

section Witnesses

local instance instFactPrimeFiveExactWitness : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma zmod3_ringChar_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

private lemma zmod5_ringChar_ne_two : ringChar (ZMod 5) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

/-- Active witness for `sqDistCount_add_half_zeroDistCount_of_three_three` and
`half_zeroDistCount_of_three_three` on `A = {![0, 0, 0], ![1, 0, 0], ![2, 0, 0]}` in
`Fin 3 → ZMod 3` (`Ω⁺ = 4/81`, `Ω⁻ = 4/81`, `Ω⁰ = 1/81`). -/
theorem exactFormulas_odd_three_three_witness_zmod3 :
    let e := ZMod.stdAddChar (N := 3)
    let A : Finset (Fin 3 → ZMod 3) := {![0, 0, 0], ![1, 0, 0], ![2, 0, 0]}
    sqDistCount A = 6 ∧ zeroDistCount A = 3 ∧
      omegaPos e A = 4 / 81 ∧ omegaNeg e A = 4 / 81 ∧ omegaZero e A = 1 / 81 ∧
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / 2 - (3 : ℝ) ^ ((3 * (3 : ℝ) + 1) / 2) / 2 * omegaZero e A +
          (3 : ℝ) ^ (((3 : ℝ) - 1) / 2) * (A.card : ℝ) / 2 ∧
      (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / (2 * 3) - (3 : ℝ) ^ ((3 * (3 : ℝ) - 1) / 2) / 2 * omegaPos e A +
          (3 : ℝ) ^ ((3 * (3 : ℝ) - 1) / 2) / 2 * omegaNeg e A := by
  intro e A
  have hnorm : ∀ m : Fin 3 → ZMod 3,
      ‖normFourier e (setIndicator A) m‖ ^ 2 = if m 0 = 0 then (1 : ℝ) / 81 else 0 := fun m ↦ by
    have hs : ∑ x : Fin 3 → ZMod 3, e (-(FiniteFieldRestriction.dotProd m x)) *
        setIndicator A x = ∑ t : ZMod 3, e (t * (-m 0)) := by
      simp_rw [setIndicator_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
        Finset.univ_inter]
      rw [show A = {![0, 0, 0], ![1, 0, 0], ![2, 0, 0]} from rfl, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp [FiniteFieldRestriction.dotProd_def, Fin.sum_univ_three, mul_comm]
    have hshift : ∑ t : ZMod 3, e (t * (-m 0)) = if m 0 = 0 then (3 : ℂ) else 0 := by
      simpa [AddChar.mulShift_apply, neg_eq_zero, ZMod.card] using
        AddChar.sum_mulShift (-m 0) (ZMod.isPrimitive_stdAddChar 3)
    rw [normFourier_def, ZMod.card, Nat.cast_ofNat, hs, hshift]; split_ifs <;> norm_num
  have hsq : sqDistCount A = 6 := by
    rw [sqDistCount_eq_card_filter_isSquare_ne_zero,
      show ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 ≠ 0 ∧ IsSquare (sqDist p.1 p.2)) =
        ((A ×ˢ A).filter fun p ↦
          ((p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2 + (p.1 2 - p.2 2) ^ 2 : ZMod 3) ≠ 0 ∧
            ∃ r : ZMod 3,
              (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2 + (p.1 2 - p.2 2) ^ 2 = r * r) by
        congr 1; ext p; simp [sqDist_def, sqNorm_eq_sum_sq, Fin.sum_univ_three, IsSquare, sq,
          add_assoc]]
    decide
  have hzr : zeroDistCount A = 3 := by
    rw [zeroDistCount_eq_card_filter_sqDist_eq_zero,
      show ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 = 0) =
        ((A ×ˢ A).filter fun p ↦
          ((p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2 + (p.1 2 - p.2 2) ^ 2 : ZMod 3) = 0) by
        congr 1; ext p; simp [sqDist_def, sqNorm_eq_sum_sq, Fin.sum_univ_three, add_assoc]]
    decide
  have hzero : omegaZero e A = 1 / 81 := by
    rw [omegaZero_def]; simp_rw [hnorm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero,
      add_zero, sqNorm_eq_sum_sq, Fin.sum_univ_three]
    rw [show ((Finset.univ.filter fun m : Fin 3 → ZMod 3 ↦
        (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 : ZMod 3) = 0).filter fun m ↦ m 0 = 0).card = 1 by decide]
    norm_num
  have hpos : omegaPos e A = 4 / 81 := by
    rw [omegaPos_def]; simp_rw [hnorm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero,
      add_zero, sqNorm_eq_sum_sq, Fin.sum_univ_three]
    rw [show ((Finset.univ.filter fun m : Fin 3 → ZMod 3 ↦
        quadraticChar (ZMod 3) (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) = 1).filter
        fun m ↦ m 0 = 0).card = 4 by decide]
    norm_num
  have hneg : omegaNeg e A = 4 / 81 := by
    have htot := omegaPos_add_omegaNeg_add_omegaZero (ZMod.isPrimitive_stdAddChar 3) A
    rw [ZMod.card, Nat.cast_ofNat, show A.card = 3 by decide] at htot; norm_num at htot; linarith
  have h1 := sqDistCount_add_half_zeroDistCount_of_three_three (d := 3) rfl
    (by simp [ZMod.card]) (ZMod.isPrimitive_stdAddChar 3) A
  have h2 := half_zeroDistCount_of_three_three (d := 3) rfl (by simp [ZMod.card])
    (ZMod.isPrimitive_stdAddChar 3) A
  rw [ZMod.card, Nat.cast_ofNat] at h1 h2
  exact ⟨hsq, hzr, hpos, hneg, hzero, by simpa using h1, by simpa using h2⟩

/-- Active witness for `sqDistCount_add_half_zeroDistCount_of_odd_one_or_one` and
`half_zeroDistCount_of_odd_one_or_one` on `A = {![0], ![1]}` in `Fin 1 → ZMod 3`. -/
theorem exactFormulas_odd_one_witness_zmod3 :
    let e := ZMod.stdAddChar (N := 3)
    let A : Finset (Fin 1 → ZMod 3) := {![0], ![1]}
    sqDistCount A = 2 ∧ zeroDistCount A = 2 ∧
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / 2 + (3 : ℝ) ^ ((3 * (1 : ℝ) + 1) / 2) / 2 * omegaZero e A -
          (3 : ℝ) ^ (((1 : ℝ) - 1) / 2) * (A.card : ℝ) / 2 ∧
      (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / (2 * 3) + (3 : ℝ) ^ ((3 * (1 : ℝ) - 1) / 2) / 2 * omegaPos e A -
          (3 : ℝ) ^ ((3 * (1 : ℝ) - 1) / 2) / 2 * omegaNeg e A := by
  intro e A
  have hsq : sqDistCount A = 2 := by
    rw [sqDistCount_eq_card_filter_isSquare_ne_zero,
      show ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 ≠ 0 ∧ IsSquare (sqDist p.1 p.2)) =
        ((A ×ˢ A).filter fun p ↦ (p.1 0 - p.2 0 : ZMod 3) ^ 2 ≠ 0 ∧
          ∃ r : ZMod 3, (p.1 0 - p.2 0) ^ 2 = r * r) by
        congr 1; ext p; simp [sqDist_def, sqNorm_eq_sum_sq, IsSquare, sq]]
    decide
  have hzr : zeroDistCount A = 2 := by
    rw [zeroDistCount_eq_card_filter_sqDist_eq_zero,
      show ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 = 0) =
        ((A ×ˢ A).filter fun p ↦ (p.1 0 - p.2 0 : ZMod 3) ^ 2 = 0) by
        congr 1; ext p; simp [sqDist_def, sqNorm_eq_sum_sq]]
    decide
  have h1 := sqDistCount_add_half_zeroDistCount_of_odd_one_or_one zmod3_ringChar_ne_two
    (d := 1) (Or.inl rfl) (ZMod.isPrimitive_stdAddChar 3) A
  have h2 := half_zeroDistCount_of_odd_one_or_one zmod3_ringChar_ne_two (d := 1)
    (Or.inl rfl) (ZMod.isPrimitive_stdAddChar 3) A
  rw [ZMod.card, Nat.cast_ofNat] at h1 h2
  exact ⟨hsq, hzr, by simpa using h1, by simpa using h2⟩

/-- Active witness for `sqDistCount_add_half_zeroDistCount_even`,
`sqDistCount_add_half_zeroDistCount_even_two_mod_four`,
`sqDistCount_add_half_zeroDistCount_even_le_max`, and `half_zeroDistCount_of_two_three` on
`Fin 2 → ZMod 3` with `A = {![0, 0], ![1, 0], ![2, 0]}`. -/
theorem exactFormulas_even_two_three_witness_zmod3 :
    let e := ZMod.stdAddChar (N := 3)
    let A : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![2, 0]}
    sqDistCount A = 6 ∧ zeroDistCount A = 3 ∧
      (sqDistCount A : ℂ) + (zeroDistCount A : ℂ) / 2 =
        (A.card : ℂ) ^ 2 / 2 +
          ((3 : ℂ) ^ (2 - 1) * quadGaussSum e 1 ^ (2 + 2) / 2) * (omegaPos e A : ℂ) -
          ((3 : ℂ) ^ (2 - 1) * quadGaussSum e 1 ^ (2 + 2) / 2) * (omegaNeg e A : ℂ) ∧
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / 2 + (3 : ℝ) ^ (3 * (2 : ℝ) / 2) / 2 * omegaPos e A -
          (3 : ℝ) ^ (3 * (2 : ℝ) / 2) / 2 * omegaNeg e A ∧
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 ≤
        (A.card : ℝ) ^ 2 / 2 +
          (3 : ℝ) ^ (3 * (2 : ℝ) / 2) / 2 * max (omegaPos e A) (omegaNeg e A) ∧
      (zeroDistCount A : ℝ) / 2 =
        (A.card : ℝ) ^ 2 / (2 * 3) - (3 : ℝ) ^ (3 * (2 : ℝ) / 2) / 2 * omegaZero e A +
          (3 : ℝ) ^ (((2 : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  intro e A
  have hsq : sqDistCount A = 6 := by
    rw [sqDistCount_eq_card_filter_isSquare_ne_zero,
      show ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 ≠ 0 ∧ IsSquare (sqDist p.1 p.2)) =
        ((A ×ˢ A).filter fun p ↦
          ((p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2 : ZMod 3) ≠ 0 ∧
            ∃ r : ZMod 3, (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2 = r * r) by
        congr 1; ext p; simp [sqDist_def, sqNorm_eq_sum_sq, Fin.sum_univ_two, IsSquare, sq]]
    decide
  have hzr : zeroDistCount A = 3 := by
    rw [zeroDistCount_eq_card_filter_sqDist_eq_zero,
      show ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 = 0) =
        ((A ×ˢ A).filter fun p ↦
          ((p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2 : ZMod 3) = 0) by
        congr 1; ext p; simp [sqDist_def, sqNorm_eq_sum_sq, Fin.sum_univ_two]]
    decide
  have hC := sqDistCount_add_half_zeroDistCount_even zmod3_ringChar_ne_two (d := 2) (by decide)
    (by decide) (ZMod.isPrimitive_stdAddChar 3) A
  have h1 := sqDistCount_add_half_zeroDistCount_even_two_mod_four zmod3_ringChar_ne_two (d := 2) rfl
    (ZMod.isPrimitive_stdAddChar 3) A
  have h2 := sqDistCount_add_half_zeroDistCount_even_le_max zmod3_ringChar_ne_two (d := 2)
    (by decide) (by decide) (ZMod.isPrimitive_stdAddChar 3) A
  have h3 := half_zeroDistCount_of_two_three (d := 2) rfl (by simp [ZMod.card])
    (ZMod.isPrimitive_stdAddChar 3) A
  rw [ZMod.card, Nat.cast_ofNat] at hC h1 h2 h3
  exact ⟨hsq, hzr, hC, by simpa using h1, by simpa using h2, by simpa using h3⟩

/-- Active witness for `half_zeroDistCount_of_even_zero_or_one` on `{![0, 0], ![1, 2]}` in
`Fin 2 → ZMod 5` (`Ω⁰ = 26/625`) and `{0}` in `Fin 0 → ZMod 3` (`d = 0`). -/
theorem exactFormulas_even_zero_or_one_witness :
    let e5 := ZMod.stdAddChar (N := 5)
    let A5 : Finset (Fin 2 → ZMod 5) := {![0, 0], ![1, 2]}
    let e0 := ZMod.stdAddChar (N := 3)
    let A0 : Finset (Fin 0 → ZMod 3) := {0}
    omegaZero e5 A5 = 26 / 625 ∧
      (zeroDistCount A5 : ℝ) / 2 =
        (A5.card : ℝ) ^ 2 / (2 * 5) + (5 : ℝ) ^ (3 * (2 : ℝ) / 2) / 2 * omegaZero e5 A5 -
          (5 : ℝ) ^ (((2 : ℝ) - 2) / 2) * (A5.card : ℝ) / 2 ∧
      omegaZero e0 A0 = 1 ∧
      (zeroDistCount A0 : ℝ) / 2 =
        (A0.card : ℝ) ^ 2 / (2 * 3) + (3 : ℝ) ^ (3 * (0 : ℝ) / 2) / 2 * omegaZero e0 A0 -
          (3 : ℝ) ^ (((0 : ℝ) - 2) / 2) * (A0.card : ℝ) / 2 := by
  intro e5 A5 e0 A0
  have hcard : A5.card = 2 := Finset.card_pair fun h ↦ by have h0 := congrFun h 0; simp at h0
  have h5 := half_zeroDistCount_of_even_zero_or_one zmod5_ringChar_ne_two (d := 2)
    (Or.inr ⟨rfl, by simp [ZMod.card]⟩) (ZMod.isPrimitive_stdAddChar 5) A5
  rw [ZMod.card, Nat.cast_ofNat] at h5
  have hω5 : omegaZero e5 A5 = 26 / 625 := by
    rw [isSquareDistSet_witness_zmod5.2.2, hcard] at h5; norm_num at h5; linarith
  have hω0 : omegaZero e0 A0 = 1 := by
    rw [omegaZero_def, show Finset.univ.filter (fun m : Fin 0 → ZMod 3 ↦ sqNorm m = 0) = {0} by
        ext m; simp [eq_iff_true_of_subsingleton],
      Finset.sum_singleton, normFourier_setIndicator_at_zero]
    simp [A0]
  have h0 := half_zeroDistCount_of_even_zero_or_one zmod3_ringChar_ne_two (d := 0)
    (Or.inl rfl) (ZMod.isPrimitive_stdAddChar 3) A0
  rw [ZMod.card, Nat.cast_ofNat] at h0
  exact ⟨hω5, by simpa using h5, hω0, by simpa using h0⟩

end Witnesses

end Papers.arxiv_2111_14076.FiniteFieldDistance

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucien Lapierre, Petr Lisonek,
   "Non-existence results for vectorial bent functions with Dillon exponent", arXiv:2110.15585
   (v1), https://arxiv.org/abs/2110.15585. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15585.Background
public import Papers.arxiv_2110_15585.PolynomialSystem

import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.Tactic.LinearCombination

/-!
# Example 2.4 (`m = 6, k = 2`) and Sharpness of `3 ≤ k` at `k = 1`

This module formalizes Example 2.4 (`main.tex:382-393`) and the
sharpness of `3 ≤ k` at `k = 1` (`m = 3`, `2m = 6`) for `arXiv:2110.15585v1` (*Non-existence
results for vectorial bent functions with Dillon exponent* by Lucien Lapierre and Petr Lisoněk).
All declarations reside in `namespace Papers.arxiv_2110_15585` and are proved under standard
Lean axioms.

## Main declarations

- `irreducible_X_pow_six_add_X_pow_three_add_one`: irreducibility of $X^6 + X^3 + 1$ over
  $\mathbb{F}_2$.
- `ne_zero_of_root_X_pow_six`, `pow_three_sq_add_self_add_one_of_root_X_pow_six`,
  `pow_nine_add_one_of_root_X_pow_six`, `pow_nine_of_root_X_pow_six`,
  `pow_three_ne_one_of_root_X_pow_six`, `orderOf_eq_nine_of_root_X_pow_six`,
  `isPrimitiveRoot_nine_of_root_X_pow_six`, `root_X_pow_six_of_isPrimitiveRoot_nine`,
  `isPrimitiveRoot_nine_iff_root_X_pow_six`, `exists_root_X_pow_six_add_X_pow_three_add_one`:
  primitive $9$-th root of unity characterization and existence of roots of $X^6 + X^3 + 1$ in
  every $\mathbb{F}_{64}$.
- `binaryKloostermanSum_eq_zero_of_root_X_pow_six`: Kloosterman vanishing
  $\mathcal{K}_{64}(a) = 0$ for every root $a \in \mathbb{F}_{64}$ of $X^6 + X^3 + 1 = 0$,
  established via a computable $\mathrm{Fin}\; 64$ model of $\mathbb{F}_2[X]/(X^6 + X^3 + 1)$.
- `pow_three_mem_range_of_root_X_pow_six`, `unitCoset_eq_triple_of_root_X_pow_six`,
  `isBent_dillonMonomial_example_six`, `isBent_dillonMonomial_example_six_of_isPrimitiveRoot`,
  `exists_isBent_dillonMonomial_example_six_galoisField`: Example 2.4 constructing vectorial bent
  Dillon monomials $\mathbb{F}_{2^{12}} \to \mathbb{F}_4$.
- `exists_isBent_dillonMonomial_three_mul_one_of_binaryDegree`,
  `exists_isBent_dillonMonomial_three_mul_one`: sharpness at $k = 1$ ($m = 3$) showing that
  vectorial Dillon monomials $\mathbb{F}_{2^6} \to \mathbb{F}_2$ can be bent.

## Source correspondence

- Example 2.4 (`main.tex:382-393`):
  `isPrimitiveRoot_nine_iff_root_X_pow_six`, `binaryKloostermanSum_eq_zero_of_root_X_pow_six`,
  `unitCoset_eq_triple_of_root_X_pow_six`, `isBent_dillonMonomial_example_six`,
  `isBent_dillonMonomial_example_six_of_isPrimitiveRoot`, and
  `exists_isBent_dillonMonomial_example_six_galoisField`.
- Sharpness of `3 ≤ k` in Theorem 2.2 (`thm-6k-k`, `main.tex:228-233`) at `k = 1`, `m = 3`:
  `exists_isBent_dillonMonomial_three_mul_one_of_binaryDegree` and
  `exists_isBent_dillonMonomial_three_mul_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_15585

open FiniteField

/-! ### 1. Irreducibility of `X^6 + X^3 + 1` and Primitive 9th Roots of Unity -/

section RootOfUnity

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma zmod_two_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  revert x
  decide

/-- The polynomial $X^6 + X^3 + 1 \in \mathbb{F}_2[X]$ is irreducible. -/
theorem irreducible_X_pow_six_add_X_pow_three_add_one :
    Irreducible (Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)) := by
  let P : Polynomial (ZMod 2) := Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  have hP_deg : P.natDegree = 6 := by
    have hlt : (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)).natDegree < 6 := by
      have hle : (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)).natDegree ≤ 3 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le 3) (by simp))
      omega
    dsimp only [P]
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 6
    · rwa [Polynomial.natDegree_X_pow 6]
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hP_deg; omega
  have hP_eval0 : P.eval 0 = 1 := by simp [P]
  have hP_eval1 : P.eval 1 = 1 := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, one_pow]
    decide
  have hno_div :
      ∀ d : Polynomial (ZMod 2), d ≠ 0 → 1 ≤ d.natDegree → d.natDegree ≤ 3 → ¬ d ∣ P := by
    intro d hd0 hd_lo hd_hi hd_dvd
    have hev0 : d.eval 0 ≠ 0 := fun h ↦ by
      rcases hd_dvd with ⟨q, hq⟩
      have h0 : P.eval 0 = 0 := by rw [hq, Polynomial.eval_mul, h, zero_mul]
      rw [hP_eval0] at h0
      exact one_ne_zero h0
    have hev1 : d.eval 1 ≠ 0 := fun h ↦ by
      rcases hd_dvd with ⟨q, hq⟩
      have h1 : P.eval 1 = 0 := by rw [hq, Polynomial.eval_mul, h, zero_mul]
      rw [hP_eval1] at h1
      exact one_ne_zero h1
    have hc0 : d.coeff 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero] at hev0
      exact zmod_two_ne_zero_iff.mp hev0
    have hlead : d.coeff d.natDegree = 1 := zmod_two_ne_zero_iff.mp
      (Polynomial.leadingCoeff_ne_zero.mpr hd0)
    rcases hdeg_cases : d.natDegree with _ | _ | _ | _ | k
    · omega
    · have hd_eq : d = Polynomial.X + 1 := by
        have hsum := Polynomial.as_sum_range_C_mul_X_pow d
        rw [hdeg_cases, Finset.sum_range_succ, Finset.sum_range_one] at hsum
        rw [hdeg_cases] at hlead
        norm_num at hlead
        rw [hc0, hlead] at hsum
        simpa [add_comm] using hsum
      rw [hd_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hev1
      exact hev1 (by decide)
    · have hd_eq : d = Polynomial.X ^ 2 + Polynomial.C (d.coeff 1) * Polynomial.X + 1 := by
        have hsum := Polynomial.as_sum_range_C_mul_X_pow d
        rw [hdeg_cases, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at hsum
        rw [hdeg_cases] at hlead
        norm_num at hlead
        rw [hc0, hlead] at hsum
        simpa [pow_zero, pow_one, mul_one, one_mul, map_one, add_assoc, add_comm,
          add_left_comm] using hsum
      have hc1 : d.coeff 1 = 1 := by
        have h1eq : d.eval 1 = 1 := zmod_two_ne_zero_iff.mp hev1
        rw [hd_eq] at h1eq
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, one_pow, mul_one] at h1eq
        rcases zmod_two_eq_zero_or_one (d.coeff 1) with h0 | h1
        · rw [h0] at h1eq; exfalso; revert h1eq; decide
        · exact h1
      rw [hc1, map_one, one_mul] at hd_eq
      have hfac : P = d * (Polynomial.X ^ 4 + Polynomial.X ^ 3) + 1 := by
        dsimp only [P]
        rw [hd_eq]
        linear_combination -(Polynomial.X ^ 5 + Polynomial.X ^ 4) * h2
      have hd_one : d ∣ 1 := by
        rcases hd_dvd with ⟨q, hq⟩
        refine ⟨q - (Polynomial.X ^ 4 + Polynomial.X ^ 3), ?_⟩
        calc
          (1 : Polynomial (ZMod 2)) = P - d * (Polynomial.X ^ 4 + Polynomial.X ^ 3) := by
            rw [hfac]; ring
          _ = d * (q - (Polynomial.X ^ 4 + Polynomial.X ^ 3)) := by rw [hq]; ring
      have hle0 := Polynomial.natDegree_le_of_dvd hd_one one_ne_zero
      rw [Polynomial.natDegree_one] at hle0
      omega
    · have hd_eq : d = Polynomial.X ^ 3 + Polynomial.C (d.coeff 2) * Polynomial.X ^ 2 +
          Polynomial.C (d.coeff 1) * Polynomial.X + 1 := by
        have hsum := Polynomial.as_sum_range_C_mul_X_pow d
        rw [hdeg_cases, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at hsum
        rw [hdeg_cases] at hlead
        norm_num at hlead
        rw [hc0, hlead] at hsum
        simpa [pow_zero, pow_one, mul_one, one_mul, map_one, add_assoc, add_comm,
          add_left_comm] using hsum
      have h1eq : d.eval 1 = 1 := zmod_two_ne_zero_iff.mp hev1
      rw [hd_eq] at h1eq
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_one, one_pow, mul_one] at h1eq
      rcases zmod_two_eq_zero_or_one (d.coeff 2) with h2z | h2o <;>
        rcases zmod_two_eq_zero_or_one (d.coeff 1) with h1z | h1o
      · rw [h2z, h1z] at h1eq; exfalso; revert h1eq; decide
      · rw [h2z, h1o, map_zero, zero_mul, add_zero, map_one, one_mul] at hd_eq
        have hfac : P = d * (Polynomial.X ^ 3 + Polynomial.X) +
            (Polynomial.X ^ 2 + Polynomial.X + 1) := by
          dsimp only [P]
          rw [hd_eq]
          linear_combination -(Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X) * h2
        have hd_rem : d ∣ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
          rcases hd_dvd with ⟨q, hq⟩
          refine ⟨q - (Polynomial.X ^ 3 + Polynomial.X), ?_⟩
          calc
            (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))
                = P - d * (Polynomial.X ^ 3 + Polynomial.X) := by rw [hfac]; ring
            _ = d * (q - (Polynomial.X ^ 3 + Polynomial.X)) := by rw [hq]; ring
        have hrem_ne : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
          intro h0
          have he := congrArg (Polynomial.eval 0) h0
          simp at he
        have hle2 : d.natDegree ≤
            (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree :=
          Polynomial.natDegree_le_of_dvd hd_rem hrem_ne
        have hdeg2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 2 :=
          (Polynomial.natDegree_add_le _ _).trans
            (max_le ((Polynomial.natDegree_add_le _ _).trans
              (max_le (Polynomial.natDegree_X_pow_le 2)
                (Polynomial.natDegree_X_le.trans (by decide)))) (by simp))
        omega
      · rw [h2o, h1z, map_one, one_mul, map_zero, zero_mul, add_zero] at hd_eq
        have hfac : P = d * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) +
            Polynomial.X := by
          dsimp only [P]
          rw [hd_eq]
          linear_combination -(Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
            Polynomial.X ^ 2 + Polynomial.X) * h2
        have hd_rem : d ∣ (Polynomial.X : Polynomial (ZMod 2)) := by
          rcases hd_dvd with ⟨q, hq⟩
          refine ⟨q - (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1), ?_⟩
          calc
            (Polynomial.X : Polynomial (ZMod 2))
                = P - d * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by
                  rw [hfac]; ring
            _ = d * (q - (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1)) := by
                  rw [hq]; ring
        have hle1 : d.natDegree ≤ (Polynomial.X : Polynomial (ZMod 2)).natDegree :=
          Polynomial.natDegree_le_of_dvd hd_rem Polynomial.X_ne_zero
        rw [Polynomial.natDegree_X] at hle1
        omega
      · rw [h2o, h1o] at h1eq; exfalso; revert h1eq; decide
    · rw [hdeg_cases] at hd_hi
      omega
  rw [irreducible_iff]
  refine ⟨fun hunit ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    change P.natDegree = 0 at hdeg0
    omega
  · by_contra hnot
    rw [not_or] at hnot
    change P = a * b at hab
    have ha0 : a ≠ 0 := fun ha ↦ by rw [ha, zero_mul] at hab; exact hP0 hab
    have hb0 : b ≠ 0 := fun hb ↦ by rw [hb, mul_zero] at hab; exact hP0 hab
    have ha_deg : 1 ≤ a.natDegree := by
      by_contra hlt
      have h0 : a.natDegree = 0 := by omega
      have ha_eq := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hcoeff0 : a.coeff 0 ≠ 0 := fun hc ↦ ha0 (by rw [ha_eq, hc, map_zero])
      exact hnot.1 (ha_eq ▸ Polynomial.isUnit_C.mpr (Ne.isUnit hcoeff0))
    have hb_deg : 1 ≤ b.natDegree := by
      by_contra hlt
      have h0 : b.natDegree = 0 := by omega
      have hb_eq := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hcoeff0 : b.coeff 0 ≠ 0 := fun hc ↦ hb0 (by rw [hb_eq, hc, map_zero])
      exact hnot.2 (hb_eq ▸ Polynomial.isUnit_C.mpr (Ne.isUnit hcoeff0))
    have hdeg_add : a.natDegree + b.natDegree = 6 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hP_deg]
    by_cases ha3 : a.natDegree ≤ 3
    · exact hno_div a ha0 ha_deg ha3 ⟨b, hab⟩
    · exact hno_div b hb0 hb_deg (by omega) ⟨a, by rw [hab, mul_comm]⟩

/-- Any root $a$ of $a^6 + a^3 + 1 = 0$ in a field is nonzero. -/
theorem ne_zero_of_root_X_pow_six {M : Type*} [Field M] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) : a ≠ 0 := by
  intro h0
  rw [h0] at ha
  simp at ha

/-- Any root $a$ of $a^6 + a^3 + 1 = 0$ satisfies $(a^3)^2 + a^3 + 1 = 0$. -/
theorem pow_three_sq_add_self_add_one_of_root_X_pow_six {M : Type*} [Field M] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) : (a ^ 3) ^ 2 + a ^ 3 + 1 = 0 := by
  rwa [← pow_mul]

/-- Any root $a$ of $a^6 + a^3 + 1 = 0$ in characteristic $2$ satisfies $a^9 + 1 = 0$. -/
theorem pow_nine_add_one_of_root_X_pow_six {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) : a ^ 9 + 1 = 0 := by
  have h2 : (2 : M) = 0 := CharP.cast_eq_zero M 2
  linear_combination (a ^ 3 + 1) * ha - (a ^ 6 + a ^ 3) * h2

/-- Any root $a$ of $a^6 + a^3 + 1 = 0$ in characteristic $2$ satisfies $a^9 = 1$. -/
theorem pow_nine_of_root_X_pow_six {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) : a ^ 9 = 1 := by
  have h2 : (2 : M) = 0 := CharP.cast_eq_zero M 2
  have h9 := pow_nine_add_one_of_root_X_pow_six ha
  linear_combination h9 - h2

/-- Any root $a$ of $a^6 + a^3 + 1 = 0$ in characteristic $2$ satisfies $a^3 \neq 1$. -/
theorem pow_three_ne_one_of_root_X_pow_six {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) : a ^ 3 ≠ 1 := by
  intro h1
  have h2 : (2 : M) = 0 := CharP.cast_eq_zero M 2
  have ha6 : a ^ 6 = 1 := by rw [show a ^ 6 = (a ^ 3) ^ 2 by ring, h1, one_pow]
  rw [ha6, h1] at ha
  exact one_ne_zero (by linear_combination ha - h2)

/-- Every root $a$ of $a^6 + a^3 + 1 = 0$ in a field of characteristic $2$ has multiplicative
order $9$. -/
theorem orderOf_eq_nine_of_root_X_pow_six {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) :
    orderOf (Units.mk0 a (ne_zero_of_root_X_pow_six ha)) = 9 := by
  let u : Mˣ := Units.mk0 a (ne_zero_of_root_X_pow_six ha)
  have hu9 : u ^ 9 = 1 := Units.ext (by
    simpa [u, Units.val_pow_eq_pow_val] using pow_nine_of_root_X_pow_six ha)
  have hu3 : u ^ 3 ≠ 1 := fun h ↦ pow_three_ne_one_of_root_X_pow_six ha (by
    simpa [u, Units.val_pow_eq_pow_val] using congrArg Units.val h)
  have hdvd : orderOf u ∣ 3 ^ 2 := by simpa using orderOf_dvd_of_pow_eq_one hu9
  obtain ⟨k, hk, hord⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd
  interval_cases k
  · have hu1 : u ^ 1 = 1 := by
      rw [← pow_orderOf_eq_one u, hord, pow_zero]
    exact absurd (by rw [show u ^ 3 = (u ^ 1) ^ 3 by group, hu1, one_pow]) hu3
  · have hu3' : u ^ 3 = 1 := by
      rw [← pow_orderOf_eq_one u, hord, pow_one]
    exact absurd hu3' hu3
  · simpa using hord

/-- Every root $a$ of $a^6 + a^3 + 1 = 0$ in a field of characteristic $2$ is a primitive $9$-th
root of unity. -/
theorem isPrimitiveRoot_nine_of_root_X_pow_six {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) : IsPrimitiveRoot a 9 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨pow_nine_of_root_X_pow_six ha, fun l hl ↦ ?_⟩
  let u : Mˣ := Units.mk0 a (ne_zero_of_root_X_pow_six ha)
  have hul : u ^ l = 1 := Units.ext (by simpa [u, Units.val_pow_eq_pow_val] using hl)
  have hdvd : orderOf u ∣ l := orderOf_dvd_of_pow_eq_one hul
  rwa [orderOf_eq_nine_of_root_X_pow_six ha] at hdvd

/-- Every primitive $9$-th root of unity $a$ in a field satisfies $a^6 + a^3 + 1 = 0$. -/
theorem root_X_pow_six_of_isPrimitiveRoot_nine {M : Type*} [Field M] {a : M}
    (ha : IsPrimitiveRoot a 9) : a ^ 6 + a ^ 3 + 1 = 0 := by
  have ha9 : a ^ 9 = 1 := ha.pow_eq_one
  have ha3 : a ^ 3 ≠ 1 := ha.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hsub : a ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr ha3
  have hmul : (a ^ 3 - 1) * (a ^ 6 + a ^ 3 + 1) = 0 := by
    linear_combination ha9
  exact (mul_eq_zero.mp hmul).resolve_left hsub

/-- In a field of characteristic $2$, $a$ is a primitive $9$-th root of unity if and only if
$a^6 + a^3 + 1 = 0$. -/
theorem isPrimitiveRoot_nine_iff_root_X_pow_six {M : Type*} [Field M] [CharP M 2] {a : M} :
    IsPrimitiveRoot a 9 ↔ a ^ 6 + a ^ 3 + 1 = 0 :=
  ⟨root_X_pow_six_of_isPrimitiveRoot_nine, isPrimitiveRoot_nine_of_root_X_pow_six⟩

/-- Every finite field $M$ of characteristic $2$ and binary degree $6$ contains a root of
$X^6 + X^3 + 1$. -/
theorem exists_root_X_pow_six_add_X_pow_three_add_one {M : Type*} [Field M] [Finite M]
    [CharP M 2] (hm : binaryDegree M = 6) :
    ∃ a : M, a ^ 6 + a ^ 3 + 1 = 0 := by
  classical
  let _ := Fintype.ofFinite M
  let P : Polynomial M := Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1
  let Q : Polynomial M := Polynomial.X ^ 64 - Polynomial.X
  let R : Polynomial M := ∏ c : M, (Polynomial.X - Polynomial.C c)
  have hcard : Fintype.card M = 64 := by
    rw [card_eq_two_pow_binaryDegree, hm]
    norm_num
  have hR_monic : R.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hR_deg : R.natDegree = 64 := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp [hcard]
  have hQ_monic : Q.Monic :=
    Polynomial.monic_X_pow_sub
      (lt_of_le_of_lt Polynomial.degree_X_le (by decide : (1 : WithBot ℕ) < 64))
  have hQ_deg : Q.natDegree = 64 := by
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 64
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      decide
  have hcop : Set.Pairwise ((Finset.univ : Finset M) : Set M) fun r₁ r₂ ↦
      IsCoprime (Polynomial.X - Polynomial.C r₁) (Polynomial.X - Polynomial.C r₂) := by
    intro r₁ _ r₂ _ hne
    refine ⟨Polynomial.C (r₂ - r₁)⁻¹, -Polynomial.C (r₂ - r₁)⁻¹, ?_⟩
    have hdiff : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    calc
      Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₁) +
          -Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₂)
          = Polynomial.C (r₂ - r₁)⁻¹ * Polynomial.C (r₂ - r₁) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
  have hRQ : R ∣ Q := by
    refine Finset.prod_dvd_of_coprime hcop fun c _ ↦ Polynomial.dvd_iff_isRoot.mpr ?_
    dsimp only [Q]
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← hcard, FiniteField.pow_card, sub_self]
  have hQR : Q = R := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hR_monic hQ_monic hRQ
    (by rw [hQ_deg, hR_deg])
  have hP_dvd_Q : P ∣ Q := by
    have h1 : P ∣ (Polynomial.X ^ 9 - 1 : Polynomial M) :=
      ⟨Polynomial.X ^ 3 - 1, by dsimp only [P]; ring⟩
    have h2 : (Polynomial.X ^ 9 - 1 : Polynomial M) ∣ Polynomial.X ^ 63 - 1 := by
      rw [show (63 : ℕ) = 9 * 7 by decide, pow_mul]
      simpa using sub_dvd_pow_sub_pow (Polynomial.X ^ 9 : Polynomial M) 1 7
    have h3 : (Polynomial.X ^ 63 - 1 : Polynomial M) ∣ Q :=
      ⟨Polynomial.X, by dsimp only [Q]; ring⟩
    exact h1.trans (h2.trans h3)
  have hP_dvd_R : P ∣ R := hQR ▸ hP_dvd_Q
  by_contra hno
  push Not at hno
  have hcopP : ∀ c : M, IsCoprime P (Polynomial.X - Polynomial.C c) := by
    intro c
    have hev : P.eval c ≠ 0 := by simpa [P] using hno c
    have hdvd_sub : Polynomial.X - Polynomial.C c ∣ P - Polynomial.C (P.eval c) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
        sub_self]
    rcases hdvd_sub with ⟨T, hT⟩
    refine ⟨Polynomial.C (P.eval c)⁻¹, -Polynomial.C (P.eval c)⁻¹ * T, ?_⟩
    have hT' : P - (Polynomial.X - Polynomial.C c) * T = Polynomial.C (P.eval c) := by
      rw [← hT]
      ring
    calc
      Polynomial.C (P.eval c)⁻¹ * P + (-Polynomial.C (P.eval c)⁻¹ * T) *
          (Polynomial.X - Polynomial.C c)
          = Polynomial.C (P.eval c)⁻¹ * (P - (Polynomial.X - Polynomial.C c) * T) := by ring
      _ = Polynomial.C (P.eval c)⁻¹ * Polynomial.C (P.eval c) := by rw [hT']
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hev, map_one]
  have hcopR : IsCoprime P R := IsCoprime.prod_right fun c _ ↦ hcopP c
  have hunitP : IsUnit P := by
    rcases hcopR with ⟨U, V, hUV⟩
    rcases hP_dvd_R with ⟨W, hW⟩
    refine isUnit_iff_exists_inv.mpr ⟨U + V * W, ?_⟩
    calc
      P * (U + V * W) = U * P + V * (P * W) := by ring
      _ = U * P + V * R := by rw [← hW]
      _ = 1 := hUV
  have hP_deg0 := Polynomial.natDegree_eq_zero_of_isUnit hunitP
  have hP_deg6 : P.natDegree = 6 := by
    have hlt : (Polynomial.X ^ 3 + 1 : Polynomial M).natDegree < 6 := by
      have hle : (Polynomial.X ^ 3 + 1 : Polynomial M).natDegree ≤ 3 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le 3) (by simp))
      omega
    dsimp only [P]
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 6
    · rwa [Polynomial.natDegree_X_pow 6]
  omega

end RootOfUnity

/-! ### 2. Computable `Fin 64` Model and Kloosterman Vanishing -/

section Fin64Kloosterman

private def bit6 (x i : ℕ) : Bool := decide ((x / 2 ^ i) % 2 = 1)

private def xor6 (u v : ℕ) : ℕ :=
  (if (u % 2 + v % 2) % 2 == 1 then 1 else 0) +
  (if ((u / 2) % 2 + (v / 2) % 2) % 2 == 1 then 2 else 0) +
  (if ((u / 4) % 2 + (v / 4) % 2) % 2 == 1 then 4 else 0) +
  (if ((u / 8) % 2 + (v / 8) % 2) % 2 == 1 then 8 else 0) +
  (if ((u / 16) % 2 + (v / 16) % 2) % 2 == 1 then 16 else 0) +
  (if ((u / 32) % 2 + (v / 32) % 2) % 2 == 1 then 32 else 0)

private def n64Add (u v : ℕ) : ℕ := xor6 u v

private def n64MulX (u : ℕ) : ℕ := xor6 ((2 * u) % 64) (if 32 ≤ u then 9 else 0)

private def n64Mul (u v : ℕ) : ℕ :=
  let x0 := u
  let x1 := n64MulX x0
  let x2 := n64MulX x1
  let x3 := n64MulX x2
  let x4 := n64MulX x3
  let x5 := n64MulX x4
  let a0 := if v % 2 == 1 then x0 else 0
  let a1 := if (v / 2) % 2 == 1 then n64Add a0 x1 else a0
  let a2 := if (v / 4) % 2 == 1 then n64Add a1 x2 else a1
  let a3 := if (v / 8) % 2 == 1 then n64Add a2 x3 else a2
  let a4 := if (v / 16) % 2 == 1 then n64Add a3 x4 else a3
  if (v / 32) % 2 == 1 then n64Add a4 x5 else a4

private def n64FindInv (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n64Mul u n == 1 then n else n64FindInv u n

private def n64Inv (u : ℕ) : ℕ := n64FindInv u 64

private lemma n64Inv_mul_eq_one : ∀ u : Fin 64, u.1 ≠ 0 → n64Mul u.1 (n64Inv u.1) = 1 := by
  decide

private lemma n64Inv_zero : n64Inv 0 = 0 := by decide

private lemma n64KlooSum_eq_zero :
    (∑ i : Fin 8, ∑ j : Fin 8,
      let u := 8 * i.1 + j.1
      if (n64Add (n64Inv u) (n64Mul 2 u) / 8) % 2 == 1 then (-1 : ℤ) else 1) = 0 := by
  decide

private def embedF64 {M : Type*} [Ring M] (a : M) (u : ℕ) : M :=
  ∑ i ∈ Finset.range 6, (if bit6 u i then (1 : M) else 0) * a ^ i

private lemma embedF64_zero {M : Type*} [Ring M] (a : M) : embedF64 a 0 = 0 := by
  simp [embedF64, bit6]

private lemma embedF64_one {M : Type*} [Ring M] (a : M) : embedF64 a 1 = 1 := by
  rw [embedF64, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [bit6]

private lemma embedF64_two {M : Type*} [Ring M] (a : M) : embedF64 a 2 = a := by
  rw [embedF64, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [bit6]

private lemma xor6_lt_64 (u v : ℕ) : xor6 u v < 64 := by
  dsimp only [xor6]
  split_ifs <;> omega

private lemma n64MulX_lt_64 (u : ℕ) : n64MulX u < 64 := xor6_lt_64 _ _

private lemma bit6_pack (c0 c1 c2 c3 c4 c5 : ℕ) (h0 : c0 ≤ 1) (h1 : c1 ≤ 1)
    (h2 : c2 ≤ 1) (h3 : c3 ≤ 1) (h4 : c4 ≤ 1) (h5 : c5 ≤ 1) :
    let s := c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5
    s % 2 = c0 ∧ (s / 2) % 2 = c1 ∧ (s / 4) % 2 = c2 ∧
      (s / 8) % 2 = c3 ∧ (s / 16) % 2 = c4 ∧ (s / 32) % 2 = c5 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma ite_add_mod_two (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    decide ((if (a + b) % 2 == 1 then 1 else 0) = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  interval_cases a <;> interval_cases b <;> decide

private lemma ite_add_mod_two_le (a b : ℕ) :
    (if (a % 2 + b % 2) % 2 == 1 then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

private lemma bit6_xor6 (u v : ℕ) {i : ℕ} (hi : i < 6) :
    bit6 (xor6 u v) i = xor (bit6 u i) (bit6 v i) := by
  let c0 := if (u % 2 + v % 2) % 2 == 1 then 1 else 0
  let c1 := if ((u / 2) % 2 + (v / 2) % 2) % 2 == 1 then 1 else 0
  let c2 := if ((u / 4) % 2 + (v / 4) % 2) % 2 == 1 then 1 else 0
  let c3 := if ((u / 8) % 2 + (v / 8) % 2) % 2 == 1 then 1 else 0
  let c4 := if ((u / 16) % 2 + (v / 16) % 2) % 2 == 1 then 1 else 0
  let c5 := if ((u / 32) % 2 + (v / 32) % 2) % 2 == 1 then 1 else 0
  have hp := bit6_pack c0 c1 c2 c3 c4 c5
    (ite_add_mod_two_le u v) (ite_add_mod_two_le (u / 2) (v / 2))
    (ite_add_mod_two_le (u / 4) (v / 4)) (ite_add_mod_two_le (u / 8) (v / 8))
    (ite_add_mod_two_le (u / 16) (v / 16)) (ite_add_mod_two_le (u / 32) (v / 32))
  have hxor : xor6 u v = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 := by
    dsimp only [xor6, c0, c1, c2, c3, c4, c5]
    split_ifs <;> ring
  dsimp only [bit6]
  rw [hxor]
  have hlt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [pow_zero, Nat.div_one, hp.1]
    exact ite_add_mod_two (u % 2) (v % 2) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  · simp only [pow_one, hp.2.1]
    exact ite_add_mod_two ((u / 2) % 2) ((v / 2) % 2)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  · simp only [show (2 ^ 2 : ℕ) = 4 by decide, hp.2.2.1]
    exact ite_add_mod_two ((u / 4) % 2) ((v / 4) % 2)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  · simp only [show (2 ^ 3 : ℕ) = 8 by decide, hp.2.2.2.1]
    exact ite_add_mod_two ((u / 8) % 2) ((v / 8) % 2)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  · simp only [show (2 ^ 4 : ℕ) = 16 by decide, hp.2.2.2.2.1]
    exact ite_add_mod_two ((u / 16) % 2) ((v / 16) % 2)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  · simp only [show (2 ^ 5 : ℕ) = 32 by decide, hp.2.2.2.2.2]
    exact ite_add_mod_two ((u / 32) % 2) ((v / 32) % 2)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private lemma embedF64_n64Add {M : Type*} [Ring M] [CharP M 2] (a : M) (u v : ℕ) :
    embedF64 a (n64Add u v) = embedF64 a u + embedF64 a v := by
  simp only [embedF64, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp only [n64Add]
  simp_rw [bit6_xor6 u v (Finset.mem_range.mp hi)]
  rw [← add_mul]
  congr 1
  have h11 : (1 : M) + 1 = 0 := CharTwo.add_self_eq_zero 1
  cases bit6 u i <;> cases bit6 v i <;> simp [h11]

private lemma unpack6 {x : ℕ} (hx : x < 64) :
    x = x % 2 + 2 * ((x / 2) % 2) + 4 * ((x / 4) % 2) +
      8 * ((x / 8) % 2) + 16 * ((x / 16) % 2) + 32 * ((x / 32) % 2) := by
  omega

private lemma eq_zero_of_forall_bit6_false {u : ℕ} (hu : u < 64)
    (h : ∀ i < 6, bit6 u i = false) : u = 0 := by
  have hb0 := h 0 (by decide)
  have hb1 := h 1 (by decide)
  have hb2 := h 2 (by decide)
  have hb3 := h 3 (by decide)
  have hb4 := h 4 (by decide)
  have hb5 := h 5 (by decide)
  simp only [bit6, pow_zero, Nat.div_one, pow_one, decide_eq_false_iff_not] at hb0 hb1 hb2
  simp only [bit6, decide_eq_false_iff_not] at hb3 hb4 hb5
  norm_num at hb2 hb3 hb4 hb5
  have hu0 : u % 2 = 0 := Nat.mod_two_ne_one.mp hb0
  have hu1 : (u / 2) % 2 = 0 := Nat.mod_two_ne_one.mp hb1
  rw [unpack6 hu, hu0, hu1, hb2, hb3, hb4, hb5]

private lemma eq_of_bit6_eq {u v : ℕ} (hu : u < 64) (hv : v < 64)
    (h : ∀ i < 6, bit6 u i = bit6 v i) : u = v := by
  have hb0 := h 0 (by decide)
  have hb1 := h 1 (by decide)
  have hb2 := h 2 (by decide)
  have hb3 := h 3 (by decide)
  have hb4 := h 4 (by decide)
  have hb5 := h 5 (by decide)
  simp only [bit6, pow_zero, Nat.div_one, pow_one] at hb0 hb1 hb2
  simp only [bit6] at hb3 hb4 hb5
  norm_num at hb2 hb3 hb4 hb5
  have h0 : u % 2 = v % 2 := by
    by_cases h1 : u % 2 = 1 <;> by_cases h2 : v % 2 = 1 <;> simp_all
  have h1 : (u / 2) % 2 = (v / 2) % 2 := by
    by_cases ha : (u / 2) % 2 = 1 <;> by_cases hb : (v / 2) % 2 = 1 <;> simp_all
  have h2 : (u / 4) % 2 = (v / 4) % 2 := by
    by_cases ha : (u / 4) % 2 = 1 <;> by_cases hb : (v / 4) % 2 = 1 <;> simp_all
  have h3 : (u / 8) % 2 = (v / 8) % 2 := by
    by_cases ha : (u / 8) % 2 = 1 <;> by_cases hb : (v / 8) % 2 = 1 <;> simp_all
  have h4 : (u / 16) % 2 = (v / 16) % 2 := by
    by_cases ha : (u / 16) % 2 = 1 <;> by_cases hb : (v / 16) % 2 = 1 <;> simp_all
  have h5 : (u / 32) % 2 = (v / 32) % 2 := by
    by_cases ha : (u / 32) % 2 = 1 <;> by_cases hb : (v / 32) % 2 = 1 <;> simp_all
  rw [unpack6 hu, unpack6 hv, h0, h1, h2, h3, h4, h5]

private lemma n64Add_eq_zero_iff {u v : ℕ} (hu : u < 64) (hv : v < 64) :
    n64Add u v = 0 ↔ u = v := by
  constructor
  · intro huv
    refine eq_of_bit6_eq hu hv fun i hi ↦ ?_
    have h0 := congrArg (fun x ↦ bit6 x i) huv
    dsimp only [n64Add] at h0
    rw [bit6_xor6 u v hi] at h0
    have hz : bit6 0 i = false := by simp [bit6]
    rw [hz] at h0
    cases hbu : bit6 u i <;> cases hbv : bit6 v i <;> simp_all
  · rintro rfl
    refine eq_zero_of_forall_bit6_false (xor6_lt_64 u u) fun i hi ↦ ?_
    dsimp only [n64Add]
    rw [bit6_xor6 u u hi]
    cases bit6 u i <;> rfl

private lemma bit6_shiftLeft_mod64 (u : ℕ) :
    bit6 ((2 * u) % 64) 0 = false ∧
      bit6 ((2 * u) % 64) 1 = bit6 u 0 ∧
      bit6 ((2 * u) % 64) 2 = bit6 u 1 ∧
      bit6 ((2 * u) % 64) 3 = bit6 u 2 ∧
      bit6 ((2 * u) % 64) 4 = bit6 u 3 ∧
      bit6 ((2 * u) % 64) 5 = bit6 u 4 := by
  have hm0 : (2 * u % 64) % 2 = 0 := by omega
  have hm1 : (2 * u % 64 / 2) % 2 = u % 2 := by omega
  have hm2 : (2 * u % 64 / 4) % 2 = (u / 2) % 2 := by omega
  have hm3 : (2 * u % 64 / 8) % 2 = (u / 4) % 2 := by omega
  have hm4 : (2 * u % 64 / 16) % 2 = (u / 8) % 2 := by omega
  have hm5 : (2 * u % 64 / 32) % 2 = (u / 16) % 2 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bit6, hm0]
  · simp [bit6, hm1]
  · dsimp only [bit6]; norm_num; rw [hm2]
  · dsimp only [bit6]; norm_num; rw [hm3]
  · dsimp only [bit6]; norm_num; rw [hm4]
  · dsimp only [bit6]; norm_num; rw [hm5]

private lemma bit6_n64MulX {u : ℕ} (hu : u < 64) {i : ℕ} (hi : i < 6) :
    bit6 (n64MulX u) i =
      if i = 0 then bit6 u 5
      else if i = 3 then xor (bit6 u 2) (bit6 u 5)
      else bit6 u (i - 1) := by
  dsimp only [n64MulX]
  rw [bit6_xor6 ((2 * u) % 64) (if 32 ≤ u then 9 else 0) hi]
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := bit6_shiftLeft_mod64 u
  have h5 : bit6 u 5 = decide (32 ≤ u) := by
    by_cases h32 : 32 ≤ u
    · have hdiv : u / 32 % 2 = 1 := by omega
      simp [bit6, h32, hdiv]
    · have hdiv : u / 32 % 2 = 0 := by omega
      simp [bit6, h32, hdiv]
  have h90 : bit6 9 0 = true := by decide
  have h91 : bit6 9 1 = false := by decide
  have h92 : bit6 9 2 = false := by decide
  have h93 : bit6 9 3 = true := by decide
  have h94 : bit6 9 4 = false := by decide
  have h95 : bit6 9 5 = false := by decide
  have hz : ∀ k : ℕ, bit6 0 k = false := fun k ↦ by simp [bit6]
  have hlt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hs0, h5]; by_cases h32 : 32 ≤ u <;> simp [h32, h90, hz]
  · rw [hs1]; by_cases h32 : 32 ≤ u <;> simp [h32, h91, hz]
  · rw [hs2]; by_cases h32 : 32 ≤ u <;> simp [h32, h92, hz]
  · rw [hs3, h5]; by_cases h32 : 32 ≤ u <;> simp [h32, h93, hz]
  · rw [hs4]; by_cases h32 : 32 ≤ u <;> simp [h32, h94, hz]
  · rw [hs5]; by_cases h32 : 32 ≤ u <;> simp [h32, h95, hz]

private lemma embedF64_n64MulX {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) {u : ℕ} (hu : u < 64) :
    embedF64 a (n64MulX u) = embedF64 a u * a := by
  have h2 : (2 : M) = 0 := CharP.cast_eq_zero M 2
  have h11 : (1 : M) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [embedF64, embedF64, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [bit6_n64MulX hu (by decide), bit6_n64MulX hu (by decide), bit6_n64MulX hu (by decide),
    bit6_n64MulX hu (by decide), bit6_n64MulX hu (by decide), bit6_n64MulX hu (by decide)]
  simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte]
  have hxor : (if xor (bit6 u 2) (bit6 u 5) then (1 : M) else 0) =
      (if bit6 u 2 then (1 : M) else 0) + (if bit6 u 5 then (1 : M) else 0) := by
    cases bit6 u 2 <;> cases bit6 u 5 <;> simp [h11]
  rw [hxor]
  cases hb5 : bit6 u 5
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
    ring
  · simp only [↓reduceIte, one_mul]
    linear_combination -ha + (a ^ 3 + 1) * h2

private lemma embedF64_if_n64Add {M : Type*} [Ring M] [CharP M 2] (a : M) (c : Bool)
    (acc t : ℕ) :
    embedF64 a (if c then n64Add acc t else acc) =
      embedF64 a acc + if c then embedF64 a t else 0 := by
  cases c <;> simp [embedF64_n64Add]

private lemma embedF64_n64Mul {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) {u : ℕ} (hu : u < 64) (v : ℕ) :
    embedF64 a (n64Mul u v) = embedF64 a u * embedF64 a v := by
  dsimp only [n64Mul]
  have hx1 : embedF64 a (n64MulX u) = embedF64 a u * a := embedF64_n64MulX ha hu
  have hx2 : embedF64 a (n64MulX (n64MulX u)) = embedF64 a u * a ^ 2 := by
    rw [embedF64_n64MulX ha (n64MulX_lt_64 u), hx1]; ring
  have hx3 : embedF64 a (n64MulX (n64MulX (n64MulX u))) = embedF64 a u * a ^ 3 := by
    rw [embedF64_n64MulX ha (n64MulX_lt_64 _), hx2]; ring
  have hx4 : embedF64 a (n64MulX (n64MulX (n64MulX (n64MulX u)))) = embedF64 a u * a ^ 4 := by
    rw [embedF64_n64MulX ha (n64MulX_lt_64 _), hx3]; ring
  have hx5 :
      embedF64 a (n64MulX (n64MulX (n64MulX (n64MulX (n64MulX u))))) = embedF64 a u * a ^ 5 := by
    rw [embedF64_n64MulX ha (n64MulX_lt_64 _), hx4]; ring
  rw [embedF64_if_n64Add, embedF64_if_n64Add, embedF64_if_n64Add, embedF64_if_n64Add,
    embedF64_if_n64Add]
  have h0 : embedF64 a (if (v % 2 == 1) = true then u else 0) =
      if bit6 v 0 then embedF64 a u * a ^ 0 else 0 := by
    simp only [bit6, pow_zero, Nat.div_one, decide_eq_true_eq, beq_iff_eq]
    split_ifs <;> simp [embedF64_zero]
  have hb1 : (v / 2 % 2 == 1) = bit6 v 1 := by
    by_cases h : v / 2 % 2 = 1 <;> simp [bit6, h]
  have hb2 : (v / 4 % 2 == 1) = bit6 v 2 := by
    by_cases h : v / 4 % 2 = 1 <;> simp [bit6, h]
  have hb3 : (v / 8 % 2 == 1) = bit6 v 3 := by
    by_cases h : v / 8 % 2 = 1 <;> simp [bit6, h]
  have hb4 : (v / 16 % 2 == 1) = bit6 v 4 := by
    by_cases h : v / 16 % 2 = 1 <;> simp [bit6, h]
  have hb5 : (v / 32 % 2 == 1) = bit6 v 5 := by
    by_cases h : v / 32 % 2 = 1 <;> simp [bit6, h]
  rw [h0, hb1, hb2, hb3, hb4, hb5, hx1, hx2, hx3, hx4, hx5]
  conv_rhs =>
    rhs
    rw [embedF64, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mul_add, mul_ite, mul_zero, ite_mul, zero_mul, one_mul, pow_one, add_assoc]

private lemma embedF64_eq_zero_iff {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) {u : ℕ} (hu_lt : u < 64) :
    embedF64 a u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun h0 ↦ h0 ▸ embedF64_zero a⟩
  by_contra hu0
  have hbit_ex : ∃ i ∈ Finset.range 6, bit6 u i = true := by
    by_contra hnone
    push Not at hnone
    apply hu0
    exact eq_zero_of_forall_bit6_false hu_lt fun i hi ↦
      Bool.eq_false_iff.mpr (hnone i (Finset.mem_range.mpr hi))
  let _ := ZMod.algebra M 2
  let P : Polynomial (ZMod 2) := Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1
  let Q : Polynomial (ZMod 2) :=
    ∑ i ∈ Finset.range 6, if bit6 u i then Polynomial.X ^ i else 0
  have hQ0 : Q ≠ 0 := by
    rcases hbit_ex with ⟨i, hi_mem, hi⟩
    intro h0
    have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff i) h0
    rw [Polynomial.coeff_zero] at hc
    dsimp only [Q] at hc
    have hsum_coeff : (∑ j ∈ Finset.range 6,
        if bit6 u j then (Polynomial.X : Polynomial (ZMod 2)) ^ j else 0).coeff i =
        ∑ j ∈ Finset.range 6,
          (if bit6 u j then (Polynomial.X : Polynomial (ZMod 2)) ^ j else 0).coeff i := by
      simpa only [Polynomial.lcoeff_apply] using
        map_sum (Polynomial.lcoeff (ZMod 2) i)
          (fun j ↦ if bit6 u j then (Polynomial.X : Polynomial (ZMod 2)) ^ j else 0)
          (Finset.range 6)
    rw [hsum_coeff] at hc
    have hsum : (∑ j ∈ Finset.range 6,
        (if bit6 u j then (Polynomial.X : Polynomial (ZMod 2)) ^ j else 0).coeff i) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        by_cases hj : bit6 u j
        · simp [hj, Polynomial.coeff_X_pow, hji.symm]
        · simp [hj]
      · intro hi_not
        exact absurd hi_mem hi_not
    rw [hsum] at hc
    exact one_ne_zero hc
  have hQ_deg : Q.natDegree ≤ 5 := by
    refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range 6) _ fun j hj ↦ ?_
    have hj6 : j < 6 := Finset.mem_range.mp hj
    by_cases hbj : bit6 u j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbj h]
      exact (Polynomial.natDegree_X_pow_le j).trans (by omega)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbj]
      simp
  have hP_deg : P.natDegree = 6 := by
    have hlt : (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)).natDegree < 6 := by
      have hle : (Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)).natDegree ≤ 3 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le 3) (by simp))
      omega
    dsimp only [P]
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 6
    · rwa [Polynomial.natDegree_X_pow 6]
  have hndvd : ¬ P ∣ Q := fun hdvd ↦ by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hQ0
    omega
  have hcop : IsCoprime P Q :=
    irreducible_X_pow_six_add_X_pow_three_add_one.coprime_iff_not_dvd.mpr hndvd
  rcases hcop with ⟨U, V, hUV⟩
  have haP : Polynomial.aeval a P = 0 := by
    simp [P, ha]
  have haQ : Polynomial.aeval a Q = 0 := by
    dsimp only [Q]
    rw [map_sum]
    have heq : (∑ i ∈ Finset.range 6,
        Polynomial.aeval a (if bit6 u i then (Polynomial.X : Polynomial (ZMod 2)) ^ i else 0)) =
        embedF64 a u := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : bit6 u i
      · simp [hi]
      · simp [hi]
    rw [heq, hu]
  have h1 := congrArg (Polynomial.aeval a) hUV
  rw [map_add, map_mul, map_mul, map_one, haP, haQ, mul_zero, mul_zero, add_zero] at h1
  exact zero_ne_one h1

private lemma embedF64_injective {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) : Function.Injective (fun u : Fin 64 ↦ embedF64 a u.1) := by
  intro u v huv
  dsimp only at huv
  have hadd0 : embedF64 a (n64Add u.1 v.1) = 0 := by
    rw [embedF64_n64Add, huv]
    exact CharTwo.add_self_eq_zero _
  exact Fin.ext ((n64Add_eq_zero_iff u.2 v.2).mp
    ((embedF64_eq_zero_iff ha (xor6_lt_64 u.1 v.1)).mp hadd0))

private lemma absTrace_six_pow_lt_six {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) :
    absTrace 6 (1 : M) = 0 ∧ absTrace 6 a = 0 ∧ absTrace 6 (a ^ 2) = 0 ∧
      absTrace 6 (a ^ 3) = 1 ∧ absTrace 6 (a ^ 4) = 0 ∧ absTrace 6 (a ^ 5) = 0 := by
  have h2 : (2 : M) = 0 := CharP.cast_eq_zero M 2
  have ha9 : a ^ 9 = 1 := pow_nine_of_root_X_pow_six ha
  have ht1 : absTrace 6 (1 : M) = 0 := by
    rw [absTrace_one]
    linear_combination 3 * h2
  have ht_a : absTrace 6 a = 0 := by
    have hpow : a ^ 16 = a ^ 7 := by
      calc
        a ^ 16 = a ^ 9 * a ^ 7 := by ring
        _ = a ^ 7 := by rw [ha9, one_mul]
    have hpow32 : a ^ 32 = a ^ 5 := by
      calc
        a ^ 32 = (a ^ 9) ^ 3 * a ^ 5 := by ring
        _ = a ^ 5 := by rw [ha9, one_pow, one_mul]
    rw [absTrace_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    rw [hpow, hpow32]
    linear_combination (a + a ^ 2) * ha
  have ht_a2 : absTrace 6 (a ^ 2) = 0 := by
    rw [absTrace_sq_arg, ht_a, zero_pow two_ne_zero]
  have ht_a4 : absTrace 6 (a ^ 4) = 0 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, absTrace_sq_arg, ht_a2, zero_pow two_ne_zero]
  have ht_a5 : absTrace 6 (a ^ 5) = 0 := by
    have hsq : absTrace 6 (a ^ 5) ^ 2 = 0 := by
      rw [← absTrace_sq_arg, show (a ^ 5) ^ 2 = a ^ 9 * a by ring, ha9, one_mul, ht_a]
    exact eq_zero_of_pow_eq_zero hsq
  have ht_a3 : absTrace 6 (a ^ 3) = 1 := by
    have hp2 : (a ^ 3) ^ 2 = a ^ 6 := by ring
    have hp4 : (a ^ 3) ^ 4 = a ^ 3 := by
      calc
        (a ^ 3) ^ 4 = a ^ 9 * a ^ 3 := by ring
        _ = a ^ 3 := by rw [ha9, one_mul]
    have hp8 : (a ^ 3) ^ 8 = a ^ 6 := by
      calc
        (a ^ 3) ^ 8 = (a ^ 9) ^ 2 * a ^ 6 := by ring
        _ = a ^ 6 := by rw [ha9, one_pow, one_mul]
    have hp16 : (a ^ 3) ^ 16 = a ^ 3 := by
      calc
        (a ^ 3) ^ 16 = (a ^ 9) ^ 5 * a ^ 3 := by ring
        _ = a ^ 3 := by rw [ha9, one_pow, one_mul]
    have hp32 : (a ^ 3) ^ 32 = a ^ 6 := by
      calc
        (a ^ 3) ^ 32 = (a ^ 9) ^ 10 * a ^ 6 := by ring
        _ = a ^ 6 := by rw [ha9, one_pow, one_mul]
    have h36 : a ^ 3 + a ^ 6 = 1 := by linear_combination ha - h2
    rw [absTrace_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    rw [hp2, hp4, hp8, hp16, hp32]
    calc
      a ^ 3 + a ^ 6 + a ^ 3 + a ^ 6 + a ^ 3 + a ^ 6
          = (a ^ 3 + a ^ 6) + (a ^ 3 + a ^ 6) + (a ^ 3 + a ^ 6) := by ring
      _ = 1 + 1 + 1 := by rw [h36]
      _ = 1 := by linear_combination h2
  exact ⟨ht1, ht_a, ht_a2, ht_a3, ht_a4, ht_a5⟩

private lemma absTrace_six_embedF64 {M : Type*} [Field M] [CharP M 2] {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) (u : ℕ) :
    absTrace 6 (embedF64 a u) = if bit6 u 3 then 1 else 0 := by
  obtain ⟨ht1, ht_a, ht_a2, ht_a3, ht_a4, ht_a5⟩ := absTrace_six_pow_lt_six ha
  rw [embedF64, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    absTrace_add, absTrace_add, absTrace_add, absTrace_add, absTrace_add]
  have hterm : ∀ k : ℕ, ∀ x : M, ∀ b : Bool,
      absTrace k ((if b then (1 : M) else 0) * x) = if b then absTrace k x else 0 := by
    intro k x b
    cases b <;> simp [absTrace_zero_arg]
  rw [hterm, hterm, hterm, hterm, hterm, hterm]
  simp only [pow_zero, pow_one, ht1, ht_a, ht_a2, ht_a3, ht_a4, ht_a5, ite_self, zero_add,
    add_zero]

private def fin8ProdEquivFin64 : Fin 8 × Fin 8 ≃ Fin 64 where
  toFun p := ⟨8 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
  invFun u := (⟨u.1 / 8, by have := u.2; omega⟩, ⟨u.1 % 8, by omega⟩)
  left_inv p := by
    have := p.1.2
    have := p.2.2
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv u := Fin.ext (by dsimp; omega)

/-- For every finite field $M$ of characteristic $2$ with $[M : \mathbb{F}_2] = 6$ and every
root $a \in M$ of $a^6 + a^3 + 1 = 0$, the binary Kloosterman sum vanishes:
$\mathcal{K}_{64}(a) = 0$. -/
theorem binaryKloostermanSum_eq_zero_of_root_X_pow_six {M : Type*} [Field M] [Fintype M]
    [CharP M 2] (hm : binaryDegree M = 6) {a : M} (ha : a ^ 6 + a ^ 3 + 1 = 0) :
    binaryKloostermanSum M a = 0 := by
  classical
  let φ : Fin 64 → M := fun u ↦ embedF64 a u.1
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨embedF64_injective ha, ?_⟩
    rw [Fintype.card_fin, card_eq_two_pow_binaryDegree, hm]
    norm_num
  let e : Fin 64 ≃ M := Equiv.ofBijective φ hbij
  have hinv_eq : ∀ u : Fin 64, (embedF64 a u.1)⁻¹ = embedF64 a (n64Inv u.1) := by
    intro u
    by_cases hu : u.1 = 0
    · rw [hu, embedF64_zero, inv_zero, n64Inv_zero, embedF64_zero]
    · apply inv_eq_of_mul_eq_one_right
      rw [← embedF64_n64Mul ha u.2, n64Inv_mul_eq_one u hu, embedF64_one]
  have hmul_a : ∀ u : ℕ, a * embedF64 a u = embedF64 a (n64Mul 2 u) := fun u ↦ by
    rw [embedF64_n64Mul ha (by decide : 2 < 64), embedF64_two]
  have hsum_all : binaryKloostermanSum M a =
      ∑ x : M, binaryAddChar M ℤ (x⁻¹ + a * x) := by
    rw [binaryKloostermanSum_eq_one_add_sum_units, Fintype.sum_eq_zero_add_sum_units
      (fun x : M ↦ binaryAddChar M ℤ (x⁻¹ + a * x))]
    simp [inv_zero, mul_zero, add_zero, AddChar.map_zero_eq_one]
  rw [hsum_all, ← e.sum_comp, ← fin8ProdEquivFin64.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ i j : Fin 8,
      binaryAddChar M ℤ ((e (fin8ProdEquivFin64 (i, j)))⁻¹ +
        a * e (fin8ProdEquivFin64 (i, j))) =
        let u := 8 * i.1 + j.1
        if (n64Add (n64Inv u) (n64Mul 2 u) / 8) % 2 == 1 then (-1 : ℤ) else 1 := by
    intro i j
    let u := fin8ProdEquivFin64 (i, j)
    change binaryAddChar M ℤ ((embedF64 a u.1)⁻¹ + a * embedF64 a u.1) = _
    rw [hinv_eq u, hmul_a u.1, ← embedF64_n64Add, binaryAddChar_def, hm]
    dsimp only
    rw [absTrace_six_embedF64 ha]
    have hval : u.1 = 8 * i.1 + j.1 := rfl
    rw [hval]
    have hb3 : bit6 (n64Add (n64Inv (8 * i.1 + j.1)) (n64Mul 2 (8 * i.1 + j.1))) 3 =
        ((n64Add (n64Inv (8 * i.1 + j.1)) (n64Mul 2 (8 * i.1 + j.1)) / 8) % 2 == 1) := by
      by_cases h : (n64Add (n64Inv (8 * i.1 + j.1)) (n64Mul 2 (8 * i.1 + j.1)) / 8) % 2 = 1
      · simp [bit6, h]
      · simp [bit6, h]
    rw [hb3]
    cases ((n64Add (n64Inv (8 * i.1 + j.1)) (n64Mul 2 (8 * i.1 + j.1)) / 8) % 2 == 1) <;> simp
  simp_rw [hterm]
  exact n64KlooSum_eq_zero

end Fin64Kloosterman

/-! ### 3. Example 2.4 (`m = 6, k = 2`) -/

section ExampleTwoFour

/-- If $[K : \mathbb{F}_2] = 2$ inside a finite field $M$ of characteristic $2$ and
$a \in M$ satisfies $a^6 + a^3 + 1 = 0$, then $a^3 \in K$. -/
theorem pow_three_mem_range_of_root_X_pow_six {K M : Type*} [Field K] [Finite K] [CharP K 2]
    [Field M] [Finite M] [CharP M 2] [Algebra K M] (hk : binaryDegree K = 2) {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) :
    a ^ 3 ∈ Set.range (algebraMap K M) := by
  have ha9 : a ^ 9 = 1 := pow_nine_of_root_X_pow_six ha
  have hfix : (a ^ 3) ^ 2 ^ binaryDegree K = a ^ 3 := by
    rw [hk]
    calc
      (a ^ 3) ^ 2 ^ 2 = a ^ 9 * a ^ 3 := by ring
      _ = a ^ 3 := by rw [ha9, one_mul]
  exact mem_range_algebraMap_iff_pow_two_pow_eq_self.mpr hfix

/-- If $[K : \mathbb{F}_2] = 2$ inside a finite field $M$ of characteristic $2$ and $a \in M$
satisfies $a^6 + a^3 + 1 = 0$, then the multiplicative unit coset $a K^\times$ equals
$\{a, a^4, a^{16}\}$. -/
theorem unitCoset_eq_triple_of_root_X_pow_six {K M : Type*} [Field K] [Finite K] [CharP K 2]
    [Field M] [Finite M] [CharP M 2] [Algebra K M] (hk : binaryDegree K = 2) {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) :
    unitCoset K a = {a, a ^ 4, a ^ 16} := by
  classical
  let _ := Fintype.ofFinite K
  have ha9 : a ^ 9 = 1 := pow_nine_of_root_X_pow_six ha
  obtain ⟨ω, hω⟩ := pow_three_mem_range_of_root_X_pow_six hk ha
  have hω0 : ω ≠ 0 := fun h0 ↦
    pow_ne_zero 3 (ne_zero_of_root_X_pow_six ha) (by rw [← hω, h0, map_zero])
  have hω1 : ω ≠ 1 := fun h1 ↦
    pow_three_ne_one_of_root_X_pow_six ha (by rw [← hω, h1, map_one])
  have hω3 : ω ^ 3 = 1 := (algebraMap K M).injective (by
    rw [map_pow, hω, map_one, show (a ^ 3) ^ 3 = a ^ 9 by ring, ha9])
  let uω : Kˣ := Units.mk0 ω hω0
  have huω1 : uω ≠ 1 := fun h ↦ hω1 (by simpa [uω] using congrArg Units.val h)
  have huω3 : uω ^ 3 = 1 := Units.ext (by simpa [uω, Units.val_pow_eq_pow_val] using hω3)
  have huω2_1 : uω ^ 2 ≠ 1 := fun h2 ↦ huω1 (by
    calc
      uω = uω ^ 3 * (uω ^ 2)⁻¹ := by group
      _ = 1 := by rw [huω3, h2, inv_one, mul_one])
  have huω2_uω : uω ^ 2 ≠ uω := fun h2 ↦ huω1 (mul_left_cancel (a := uω) (by simpa [sq] using h2))
  let T : Finset Kˣ := {1, uω, uω ^ 2}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [huω2_uω.symm]
    · simp [huω1.symm, huω2_1.symm]
  have hcard_u : Fintype.card Kˣ = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card,
      card_eq_two_pow_binaryDegree, hk]
    norm_num
  have hT_univ : T = Finset.univ := Finset.eq_univ_of_card T (hT_card.trans hcard_u.symm)
  have hpow4 : a * algebraMap K M ω = a ^ 4 := by rw [hω]; ring
  have hpow16 : a * algebraMap K M (ω ^ 2) = a ^ 16 := by
    rw [map_pow, hω]
    calc
      a * (a ^ 3) ^ 2 = a ^ 9 * a ^ 7 := by rw [ha9, one_mul]; ring
      _ = a ^ 16 := by ring
  ext u
  rw [mem_unitCoset_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzT : Units.mk0 z hz ∈ T := hT_univ ▸ Finset.mem_univ _
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Units.ext_iff, Units.val_mk0,
      Units.val_one, Units.val_pow_eq_pow_val] at hzT
    rcases hzT with rfl | rfl | rfl
    · left; simp
    · right; left; exact hpow4
    · right; right; exact hpow16
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, one_ne_zero, by simp⟩
    · exact ⟨ω, hω0, hpow4.symm⟩
    · exact ⟨ω ^ 2, pow_ne_zero 2 hω0, hpow16.symm⟩

/-- Over any tower $K \subseteq M \subseteq L$ of finite fields of characteristic $2$ with
$[K : \mathbb{F}_2] = 2$, $[M : \mathbb{F}_2] = 6$, and $[L : M] = 2$, if $a \in M$ is a root
of $a^6 + a^3 + 1 = 0$, then the vectorial Dillon monomial $x \mapsto \mathrm{Tr}_{L/K}(a x^{63})$
is bent. -/
theorem isBent_dillonMonomial_example_six {K M L : Type*} [Field K] [Finite K] [CharP K 2]
    [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2] [Algebra K M]
    [Algebra M L] [Algebra K L] [IsScalarTower K M L] (hk : binaryDegree K = 2)
    (hm : binaryDegree M = 6) (hML : Module.finrank M L = 2) {a : M}
    (ha : a ^ 6 + a ^ 3 + 1 = 0) :
    IsBent (dillonMonomial K 6 (algebraMap M L a)) := by
  let _ := Fintype.ofFinite M
  have ha0 : a ≠ 0 := ne_zero_of_root_X_pow_six ha
  have hK0 : binaryKloostermanSum M a = 0 := binaryKloostermanSum_eq_zero_of_root_X_pow_six hm ha
  have hcoset : ∀ u ∈ unitCoset K a, binaryKloostermanSum M u = 0 := by
    intro u hu
    rw [unitCoset_eq_triple_of_root_X_pow_six hk ha] at hu
    rcases hu with rfl | rfl | rfl
    · exact hK0
    · rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, binaryKloostermanSum_sq, binaryKloostermanSum_sq]
      exact hK0
    · rw [show a ^ 16 = (((a ^ 2) ^ 2) ^ 2) ^ 2 by ring, binaryKloostermanSum_sq,
        binaryKloostermanSum_sq, binaryKloostermanSum_sq, binaryKloostermanSum_sq]
      exact hK0
  have hiff := isBent_dillonMonomial_iff_forall_unitCoset (K := K) (M := M) (L := L) hML ha0
  rw [hm] at hiff
  exact hiff.mpr hcoset

/-- Over any tower $K \subseteq M \subseteq L$ of finite fields of characteristic $2$ with
$[K : \mathbb{F}_2] = 2$, $[M : \mathbb{F}_2] = 6$, and $[L : M] = 2$, if $a \in M$ is a
primitive $9$-th root of unity, then $x \mapsto \mathrm{Tr}_{L/K}(a x^{63})$ is bent. -/
theorem isBent_dillonMonomial_example_six_of_isPrimitiveRoot {K M L : Type*} [Field K] [Finite K]
    [CharP K 2] [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2] [Algebra K M]
    [Algebra M L] [Algebra K L] [IsScalarTower K M L] (hk : binaryDegree K = 2)
    (hm : binaryDegree M = 6) (hML : Module.finrank M L = 2) {a : M}
    (ha : IsPrimitiveRoot a 9) :
    IsBent (dillonMonomial K 6 (algebraMap M L a)) :=
  isBent_dillonMonomial_example_six hk hm hML (root_X_pow_six_of_isPrimitiveRoot_nine ha)

/-- Concrete vectorial bent Dillon monomial witness over the canonical tower
$\mathrm{GF}(2^2) \subset \mathrm{GF}(2^6) \subset \mathrm{GF}(2^{12})$. -/
theorem exists_isBent_dillonMonomial_example_six_galoisField :
    let _ : Fact (0 < 2) := ⟨by decide⟩
    let _ : Fact (0 < 6) := ⟨by decide⟩
    let _ : Fact (0 < 12) := ⟨by decide⟩
    let _ := galoisFieldAlgebra (show 2 ∣ 6 from by decide)
    let _ := galoisFieldAlgebra (show 6 ∣ 12 from by decide)
    let _ := galoisFieldTowerAlgebra (show 2 ∣ 6 from by decide) (show 6 ∣ 12 from by decide)
    let _ : Fintype (GaloisField 2 12) := Fintype.ofFinite _
    ∃ a : GaloisField 2 6, a ^ 6 + a ^ 3 + 1 = 0 ∧ a ≠ 0 ∧ a ^ 9 + 1 = 0 ∧
      IsBent (dillonMonomial (GaloisField 2 2) 6
        (algebraMap (GaloisField 2 6) (GaloisField 2 12) a)) := by
  let _ : Fact (0 < 2) := ⟨by decide⟩
  let _ : Fact (0 < 6) := ⟨by decide⟩
  let _ : Fact (0 < 12) := ⟨by decide⟩
  let _ := galoisFieldAlgebra (show 2 ∣ 6 from by decide)
  let _ := galoisFieldAlgebra (show 6 ∣ 12 from by decide)
  let _ := galoisFieldTowerAlgebra (show 2 ∣ 6 from by decide) (show 6 ∣ 12 from by decide)
  let _ : Fintype (GaloisField 2 12) := Fintype.ofFinite _
  have _ := galoisField_isScalarTower (show 2 ∣ 6 from by decide) (show 6 ∣ 12 from by decide)
  have hk : binaryDegree (GaloisField 2 2) = 2 := binaryDegree_galoisField
  have hm : binaryDegree (GaloisField 2 6) = 6 := binaryDegree_galoisField
  have hML : Module.finrank (GaloisField 2 6) (GaloisField 2 12) = 2 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 6) (GaloisField 2 12)
    rw [binaryDegree_galoisField, hm] at hmul
    omega
  obtain ⟨a, ha_root⟩ := exists_root_X_pow_six_add_X_pow_three_add_one hm
  exact ⟨a, ha_root, ne_zero_of_root_X_pow_six ha_root,
    pow_nine_add_one_of_root_X_pow_six ha_root,
    isBent_dillonMonomial_example_six hk hm hML ha_root⟩

end ExampleTwoFour

/-! ### 4. Sharpness of `3 ≤ k` at `k = 1` (`m = 3`, `2m = 6`) -/

section SharpnessAtKOne

/-- Sharpness of the odd-degree non-existence hypothesis `3 ≤ k` at `k = 1` (`m = 3`, `2m = 6`):
over any tower $K \subseteq M \subseteq L$ of finite fields of characteristic $2$ with
$[K : \mathbb{F}_2] = 1$, $[M : \mathbb{F}_2] = 3$, and $[L : M] = 2$, there exists
$a \in M^\times$ such that $x \mapsto \mathrm{Tr}_{L/K}(a x^7)$ is bent. -/
theorem exists_isBent_dillonMonomial_three_mul_one_of_binaryDegree {K M L : Type*} [Field K]
    [Finite K] [CharP K 2] [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] (hk : binaryDegree K = 1)
    (hm : binaryDegree M = 3) (hML : Module.finrank M L = 2) :
    ∃ a : M, a ≠ 0 ∧ IsBent (dillonMonomial K 3 (algebraMap M L a)) := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  obtain ⟨a, ha0, hKa, _⟩ :=
    exists_subtrace_ne_zero_of_dvd_binaryKloostermanSum_of_binaryDegree_eq_three hm
  have hcardK : Fintype.card K = 2 := by
    rw [card_eq_two_pow_binaryDegree, hk, pow_one]
  have hsubK : Subsingleton Kˣ := by
    rw [← Fintype.card_le_one_iff_subsingleton, ← Nat.card_eq_fintype_card, Nat.card_units,
      Nat.card_eq_fintype_card, hcardK]
  refine ⟨a, ha0, ?_⟩
  have hiff := isBent_dillonMonomial_iff_forall_unitCoset (K := K) (M := M) (L := L) hML ha0
  rw [hm] at hiff
  refine hiff.mpr fun u hu ↦ ?_
  rcases (mem_unitCoset_iff K).mp hu with ⟨z, hz, rfl⟩
  have hz1 : z = 1 := congrArg Units.val (Subsingleton.elim (Units.mk0 z hz) 1)
  rw [hz1, map_one, mul_one]
  exact hKa

/-- Concrete sharpness witness at $k = 1$ ($m = 3$, $2m = 6$) over
$\mathbb{F}_2 \subset \mathrm{GF}(2^3) \subset \mathrm{GF}(2^6)$. -/
theorem exists_isBent_dillonMonomial_three_mul_one :
    let _ : Fact (0 < 3) := ⟨by decide⟩
    let _ : Fact (0 < 6) := ⟨by decide⟩
    let _ := galoisFieldAlgebra (show 3 ∣ 6 from by decide)
    let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite _
    ∃ a : GaloisField 2 3, a ≠ 0 ∧
      IsBent (dillonMonomial (ZMod 2) 3 (algebraMap (GaloisField 2 3) (GaloisField 2 6) a)) := by
  let _ : Fact (0 < 3) := ⟨by decide⟩
  let _ : Fact (0 < 6) := ⟨by decide⟩
  let _ := galoisFieldAlgebra (show 3 ∣ 6 from by decide)
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite _
  have _ : IsScalarTower (ZMod 2) (GaloisField 2 3) (GaloisField 2 6) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      rcases ZMod.intCast_surjective c with ⟨n, rfl⟩
      simp
  have hk : binaryDegree (ZMod 2) = 1 := binaryDegree_zmod_two
  have hm : binaryDegree (GaloisField 2 3) = 3 := binaryDegree_galoisField
  have hML : Module.finrank (GaloisField 2 3) (GaloisField 2 6) = 2 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 3) (GaloisField 2 6)
    rw [binaryDegree_galoisField, hm] at hmul
    omega
  exact exists_isBent_dillonMonomial_three_mul_one_of_binaryDegree hk hm hML

end SharpnessAtKOne

end Papers.arxiv_2110_15585

end

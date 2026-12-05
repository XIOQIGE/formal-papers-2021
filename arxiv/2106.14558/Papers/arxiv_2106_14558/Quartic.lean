module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szabolcs Tengely, Maciej Ulas, "Diophantine
   problems related to cyclic cubic and quartic fields", arXiv:2106.14558,
   https://arxiv.org/abs/2106.14558v1, DOI: https://doi.org/10.1016/j.jnt.2022.01.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Defs
public import Papers.arxiv_2106_14558.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Polynomial Solutions to the Quartic Congruence

Formalization of Section 3 of Szabolcs Tengely and Maciej Ulas, *Diophantine problems related to
cyclic cubic and quartic fields* (`arXiv:2106.14558`), under standard Lean axioms:

1. **Degree $\deg f = 1$ (Section 3.1)**: Explicit non-trivial solutions `quarticSol11` and
   `quarticSol12`, quotient polynomials `quarticL`, and the complete affine classification
   `quartic_deg_one_classification` up to sign changes $(\pm f, \pm g)$.
2. **Degree $\deg f = 2$ (Sections 3.2–3.9)**:
   - Odd degrees `deg g ∈ {1, 3, 5, 7}` ruled out by `quartic_odd_right_impossible`.
   - Even degrees `deg g ∈ {2, 6}` ruled out via the unified depressed-quadratic divisibility
     analysis (`quartic_deg_two_two_impossible`, `quartic_deg_two_six_impossible`).
   - Degree `deg g = 4` classified completely as imprimitive compositions `±(f^2 ± 2f + 2)/2`
     (`quartic_deg_two_four_classification`, `quartic_deg_two_four_not_primitive`).
   - Degree `deg g = 8` classified completely as imprimitive compositions `±(f^4 + 4)/4`
     (`quartic_deg_two_eight_classification`, `quartic_deg_two_eight_not_primitive`).
   - Combined non-existence of non-trivial solutions of degree `(2, ≥ 1)`
     (`quartic_deg_two_no_nontrivial`).
3. **Degree `(3, 2)` (Section 3.10)**: Primitive solution `quarticSol32`, its quotient
   polynomial `quarticL_quarticSol32`, full affine classification
   `quartic_deg_three_two_classification` up to sign changes, and
   `quartic_32_positive_leading_two_classes` exhibiting the two positive-leading-coefficient
   affine equivalence classes.

## Main declarations

- `quarticSol11`, `quarticSol12`, `isNonTrivialQuarticSol_quarticSol11`,
  `isNonTrivialQuarticSol_quarticSol12`, `quarticL_quarticSol11`, `quarticL_quarticSol12`,
  `quartic_deg_one_classification`
- `quartic_odd_right_impossible`, `quartic_deg_two_one_impossible`,
  `quartic_deg_two_two_impossible`, `quartic_deg_two_three_impossible`,
  `quartic_deg_two_four_classification`, `quartic_deg_two_four_not_primitive`,
  `quartic_deg_two_five_impossible`, `quartic_deg_two_six_impossible`,
  `quartic_deg_two_seven_impossible`, `quartic_deg_two_eight_classification`,
  `quartic_deg_two_eight_not_primitive`, `quartic_deg_two_no_nontrivial`
- `quartic_24_S1_counterexample`, `quartic_28_formula_counterexample`
- `quarticSol32`, `isQuarticCongSol_quarticSol32`, `isPrimitivePair_quarticSol32`,
  `quarticL_quarticSol32`, `quartic_deg_three_two_classification`,
  `quartic_32_positive_leading_two_classes`

## Source correspondence

- Section 3.1 (`deg f = 1`): `quarticSol11`, `quarticSol12`, `quarticL_quarticSol11`,
  `quarticL_quarticSol12`, `quartic_deg_one_classification`.
- Sections 3.2–3.9 (`deg f = 2`, `1 ≤ deg g ≤ 8`): `quartic_odd_right_impossible`,
  `quartic_deg_two_two_impossible`, `quartic_deg_two_four_classification`,
  `quartic_deg_two_six_impossible`, `quartic_deg_two_eight_classification`,
  `quartic_deg_two_no_nontrivial`.
- Section 3.10 (Theorem 3.1): `quarticSol32`, `isQuarticCongSol_quarticSol32`,
  `isPrimitivePair_quarticSol32`, `quarticL_quarticSol32`,
  `quartic_deg_three_two_classification`, `quartic_32_positive_leading_two_classes`.

## Formalization notes

- Section 3.5 (`S₁(2,4)` Gröbner-basis elimination claim): `quartic_24_S1_counterexample` shows
  that `(X^2, (X^4 + 2X^2 + 2)/2)` solves `S₁(2,4)` with `b₄ = 1/2 ≠ 0`, yet `H₁₅ = 1/64 ≠ 0`
  and `H₃₉₅ = 9/8 ≠ 0`.
- Section 3.9 (degree `(2, 8)` formula): `quartic_28_formula_counterexample` shows that
  `±(f^2 + f + 2)/2` has degree `4 ≠ 8` and fails to divide `f^4 + 4`; the actual degree-`8`
  solutions are `±(f^4 + 4)/4`.
-/

public section

open Polynomial

namespace Papers.arxiv_2106_14558

/-! ## Private Algebraic Helpers -/

private lemma natDegree_C_mul_X_pow_eq {a : ℚ} (ha : a ≠ 0) (n : ℕ) :
    (C a * X ^ n).natDegree = n := by rw [natDegree_C_mul ha, natDegree_X_pow]

private lemma natDegree_C_mul_X_le (a : ℚ) : (C a * X).natDegree ≤ 1 :=
  (natDegree_C_mul_le a X).trans natDegree_X.le

private lemma natDegree_lin_le (a b : ℚ) : (C a * X + C b).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans ?_
  have := natDegree_C_mul_X_le a; rw [natDegree_C]; omega

private lemma natDegree_quad_le (a b c : ℚ) :
    (C a * X ^ 2 + C b * X + C c).natDegree ≤ 2 := by
  refine (natDegree_add_le _ _).trans ?_
  have h12 : (C a * X ^ 2 + C b * X).natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans ?_
    have h2 := (natDegree_C_mul_le a (X ^ 2)).trans (by rw [natDegree_X_pow])
    have h1 := natDegree_C_mul_X_le b; omega
  rw [natDegree_C]; omega

private lemma leadingCoeff_add_of_natDegree_lt {p q : ℚ[X]} (h : q.natDegree < p.natDegree) :
    (p + q).leadingCoeff = p.leadingCoeff := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt h
  by_cases hq : q = 0
  · simp [hq]
  · refine leadingCoeff_add_of_degree_lt' ?_
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq]; exact WithBot.coe_lt_coe.mpr h

private lemma natDegree_quad_eq {a b c : ℚ} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).natDegree = 2 := by
  have hlt : (C b * X + C c).natDegree < (C a * X ^ 2).natDegree := by
    rw [natDegree_C_mul_X_pow_eq ha 2]; exact (natDegree_lin_le b c).trans_lt (by decide)
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_C_mul_X_pow_eq ha 2]

private lemma leadingCoeff_quad_eq {a b c : ℚ} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).leadingCoeff = a := by
  have hlt : (C b * X + C c).natDegree < (C a * X ^ 2).natDegree := by
    rw [natDegree_C_mul_X_pow_eq ha 2]; exact (natDegree_lin_le b c).trans_lt (by decide)
  rw [add_assoc, leadingCoeff_add_of_natDegree_lt hlt, leadingCoeff_C_mul_X_pow]

private lemma natDegree_cubic_eq {a b c d : ℚ} (ha : a ≠ 0) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).natDegree = 3 := by
  have hlt : (C b * X ^ 2 + (C c * X + C d)).natDegree < (C a * X ^ 3).natDegree := by
    have := (add_assoc (C b * X ^ 2) (C c * X) (C d)).symm ▸ natDegree_quad_le b c d
    rw [natDegree_C_mul_X_pow_eq ha 3]; omega
  rw [add_assoc, add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt,
    natDegree_C_mul_X_pow_eq ha 3]

private lemma leadingCoeff_cubic_eq {a b c d : ℚ} (ha : a ≠ 0) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).leadingCoeff = a := by
  have hlt : (C b * X ^ 2 + (C c * X + C d)).natDegree < (C a * X ^ 3).natDegree := by
    have := (add_assoc (C b * X ^ 2) (C c * X) (C d)).symm ▸ natDegree_quad_le b c d
    rw [natDegree_C_mul_X_pow_eq ha 3]; omega
  rw [add_assoc, add_assoc, leadingCoeff_add_of_natDegree_lt hlt, leadingCoeff_C_mul_X_pow]

private lemma poly_deg_one_eq {f : ℚ[X]} (hf : f.natDegree = 1) :
    f = C (f.coeff 1) * X + C (f.coeff 0) := by
  ext k; rcases k with _ | _ | k
  · simp
  · simp
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 2)]

private lemma poly_deg_two_eq {f : ℚ[X]} (hf : f.natDegree = 2) :
    f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext k; rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 3)]

private lemma poly_depressed_deg_two_eq {f : ℚ[X]} (hf : f.natDegree = 2)
    (hd : IsDepressed f) : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 0) := by
  have h1 : f.coeff 1 = 0 := by simpa [hf] using (isDepressed_iff f).mp hd (by omega)
  nth_rw 1 [poly_deg_two_eq hf]; rw [h1, C_0, zero_mul, add_zero]

private lemma poly_depressed_deg_three_eq {f : ℚ[X]} (hf : f.natDegree = 3)
    (hd : IsDepressed f) :
    f = C (f.coeff 3) * X ^ 3 + C (f.coeff 1) * X + C (f.coeff 0) := by
  have h2 : f.coeff 2 = 0 := by simpa [hf] using (isDepressed_iff f).mp hd (by omega)
  ext k; rcases k with _ | _ | _ | _ | k
  · simp
  · simp
  · simp [h2]
  · simp
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 4)]

private lemma coeff_lin_zero {a b : ℚ} (h : C a * X + C b = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h1 h0
  norm_num at h1 h0; exact ⟨h1, h0⟩

private lemma coeff_natDegree_ne_zero {f : ℚ[X]} (hf : 1 ≤ f.natDegree) :
    f.coeff f.natDegree ≠ 0 := by
  rw [← leadingCoeff]; exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf)

private lemma affineSub_one_neg_cancel (v : ℚ) (p : ℚ[X]) :
    affineSub 1 (-v) (affineSub 1 v p) = p := by
  simpa using affineSub_inv_cancel one_ne_zero v p

private lemma sign_mul_eq_inv_of_mul_sq_eq_one {c a : ℚ} (ha : a ≠ 0) (h : (c * a) ^ 2 = 1) :
    ∃ s : ℚ, s ∈ ({1, -1} : Set ℚ) ∧ s * c = a⁻¹ := by
  rcases mul_eq_zero.mp (by linarith only [h] : (c * a - 1) * (c * a + 1) = 0) with h1 | h1
  · exact ⟨1, by simp, by field_simp [ha]; linarith only [h1]⟩
  · exact ⟨-1, by simp, by field_simp [ha]; linarith only [h1]⟩

private lemma natDegree_eq_zero_of_dvd_of_natDegree_eq {g P : ℚ[X]} (hP : P ≠ 0)
    (hdvd : g ∣ P) (hdeg : g.natDegree = P.natDegree) :
    ∃ c : ℚ, c ≠ 0 ∧ g = C c * P := by
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := fun h0 => hP (by simpa [h0] using hq)
  have hg_ne : g ≠ 0 := fun h0 => hP (by simpa [h0] using hq)
  have hdeg_mul : P.natDegree = g.natDegree + q.natDegree := by
    rw [hq, natDegree_mul hg_ne hq_ne]
  obtain ⟨d, hd⟩ := natDegree_eq_zero.mp (by omega : q.natDegree = 0)
  have hd_ne : d ≠ 0 := fun h0 => hq_ne (by rw [← hd, h0, C_0])
  refine ⟨d⁻¹, inv_ne_zero hd_ne, ?_⟩
  rw [hq, ← hd, mul_comm g (C d), ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd_ne, C_1, one_mul]

private lemma irreducible_of_natDegree_two_of_no_root {p : ℚ[X]} (hp : p.natDegree = 2)
    (hno : ∀ r : ℚ, p.eval r ≠ 0) : Irreducible p := by
  refine ⟨fun hu => ?_, fun {u v} huv => ?_⟩
  · obtain ⟨u₀, _, hu₀⟩ := Polynomial.isUnit_iff.mp hu
    have h0 : p.natDegree = 0 := by rw [← hu₀, natDegree_C]
    omega
  · have hp_ne : p ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
    have hu_ne : u ≠ 0 := fun h0 => hp_ne (by simpa [h0] using huv)
    have hv_ne : v ≠ 0 := fun h0 => hp_ne (by simpa [h0] using huv)
    have hdeg : u.natDegree + v.natDegree = 2 := by
      rw [← natDegree_mul hu_ne hv_ne, ← huv, hp]
    by_cases hu0 : u.natDegree = 0
    · left; obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hu0
      have hc_ne : c ≠ 0 := fun h0 => hu_ne (by rw [← hc, h0, C_0])
      rw [← hc]; exact isUnit_C.mpr hc_ne.isUnit
    · by_cases hv0 : v.natDegree = 0
      · right; obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hv0
        have hc_ne : c ≠ 0 := fun h0 => hv_ne (by rw [← hc, h0, C_0])
        rw [← hc]; exact isUnit_C.mpr hc_ne.isUnit
      · have hu1 : u.natDegree = 1 := by omega
        have hu_lead : u.coeff 1 ≠ 0 := by
          simpa [hu1] using coeff_natDegree_ne_zero (by omega : 1 ≤ u.natDegree)
        set r : ℚ := -u.coeff 0 / u.coeff 1
        have hur : u.eval r = 0 := by
          nth_rw 1 [poly_deg_one_eq hu1]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]; field_simp [hu_lead]; ring
        exact absurd (by rw [huv, eval_mul, hur, zero_mul]) (hno r)

private lemma dvd_mul_factor_monic {g A B : ℚ[X]} (hg : g ≠ 0) (hA : A ≠ 0) (hdvd : g ∣ A * B) :
    ∃ (K : ℚ) (pA pB : ℚ[X]), K ≠ 0 ∧ pA.Monic ∧ pB.Monic ∧ pA ∣ A ∧ pB ∣ B ∧
      g = C K * pA * pB := by
  set dA : ℚ[X] := EuclideanDomain.gcd g A
  obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left g A
  obtain ⟨A', hA'⟩ := EuclideanDomain.gcd_dvd_right g A
  have hdA_ne : dA ≠ 0 :=
    fun h0 => hA (by rw [hA', show EuclideanDomain.gcd g A = 0 from h0, zero_mul])
  have hq_ne : q ≠ 0 := fun h0 => hg (by rw [hq, h0, mul_zero])
  have hbez := EuclideanDomain.gcd_eq_gcd_ab g A
  change dA = g * EuclideanDomain.gcdA g A + A * EuclideanDomain.gcdB g A at hbez
  have hbez' : dA * 1 = dA * (q * EuclideanDomain.gcdA g A + A' * EuclideanDomain.gcdB g A) := by
    calc dA * 1 = dA := mul_one dA
      _ = (dA * q) * EuclideanDomain.gcdA g A + (dA * A') * EuclideanDomain.gcdB g A := by
          rw [← hq, ← hA']; exact hbez
      _ = dA * (q * EuclideanDomain.gcdA g A + A' * EuclideanDomain.gcdB g A) := by ring
  have hcop : IsCoprime q A' :=
    ⟨EuclideanDomain.gcdA g A, EuclideanDomain.gcdB g A,
      by linear_combination -(mul_left_cancel₀ hdA_ne hbez')⟩
  have hqdvd : q ∣ A' * B := (mul_dvd_mul_iff_left hdA_ne).mp
    (by rw [← hq, ← mul_assoc, ← hA']; exact hdvd)
  obtain ⟨r, hr⟩ := hcop.dvd_of_dvd_mul_left hqdvd
  set cA : ℚ := dA.leadingCoeff; set cB : ℚ := q.leadingCoeff
  have hcA_ne : cA ≠ 0 := leadingCoeff_ne_zero.mpr hdA_ne
  have hcB_ne : cB ≠ 0 := leadingCoeff_ne_zero.mpr hq_ne
  refine ⟨cA * cB, C cA⁻¹ * dA, C cB⁻¹ * q, mul_ne_zero hcA_ne hcB_ne, ?_, ?_,
    ⟨C cA * A', ?_⟩, ⟨C cB * r, ?_⟩, ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hcA_ne]
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hcB_ne]
  · calc A = dA * A' := hA'
      _ = (C cA * C cA⁻¹) * dA * A' := by rw [← C_mul, mul_inv_cancel₀ hcA_ne, C_1, one_mul]
      _ = (C cA⁻¹ * dA) * (C cA * A') := by ring
  · calc B = q * r := hr
      _ = (C cB * C cB⁻¹) * q * r := by rw [← C_mul, mul_inv_cancel₀ hcB_ne, C_1, one_mul]
      _ = (C cB⁻¹ * q) * (C cB * r) := by ring
  · calc g = dA * q := hq
      _ = (C cA * C cA⁻¹) * dA * ((C cB * C cB⁻¹) * q) := by
          rw [← C_mul, mul_inv_cancel₀ hcA_ne, C_1, one_mul,
            ← C_mul, mul_inv_cancel₀ hcB_ne, C_1, one_mul]
      _ = C (cA * cB) * (C cA⁻¹ * dA) * (C cB⁻¹ * q) := by rw [C_mul]; ring

private noncomputable def quarticA (f : ℚ[X]) : ℚ[X] := f ^ 2 - 2 * f + 2
private noncomputable def quarticB (f : ℚ[X]) : ℚ[X] := f ^ 2 + 2 * f + 2

private lemma quarticA_mul_quarticB (f : ℚ[X]) : quarticA f * quarticB f = f ^ 4 + 4 := by
  dsimp [quarticA, quarticB]; ring

private lemma quarticB_neg (f : ℚ[X]) : quarticB (-f) = quarticA f := by
  dsimp [quarticA, quarticB]; ring

private lemma quarticA_eval_ge_one (f : ℚ[X]) (x : ℚ) : 1 ≤ (quarticA f).eval x := by
  dsimp [quarticA]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat]
  nlinarith [sq_nonneg (f.eval x - 1)]

private lemma quarticB_eval_ge_one (f : ℚ[X]) (x : ℚ) : 1 ≤ (quarticB f).eval x := by
  dsimp [quarticB]; simp only [eval_add, eval_mul, eval_pow, eval_ofNat]
  nlinarith [sq_nonneg (f.eval x + 1)]

private lemma quarticA_ne_zero (f : ℚ[X]) : quarticA f ≠ 0 := fun h0 => by
  have h1 := quarticA_eval_ge_one f 0; have hev := congrArg (eval 0) h0
  rw [eval_zero] at hev; linarith

private lemma quarticB_ne_zero (f : ℚ[X]) : quarticB f ≠ 0 := fun h0 => by
  have h1 := quarticB_eval_ge_one f 0; have hev := congrArg (eval 0) h0
  rw [eval_zero] at hev; linarith

private lemma natDegree_quarticA {f : ℚ[X]} (hf : 1 ≤ f.natDegree) :
    (quarticA f).natDegree = 2 * f.natDegree := by
  dsimp [quarticA]
  have hf2 : (f ^ 2).natDegree = 2 * f.natDegree := natDegree_pow f 2
  have h2_deg : (2 : ℚ[X]).natDegree = 0 := by rw [← C_ofNat 2, natDegree_C]
  have h2f_le : (-2 * f + 2).natDegree ≤ f.natDegree := by
    refine (natDegree_add_le _ _).trans ?_
    have h2 : (-2 * f).natDegree ≤ f.natDegree := by
      rw [show (-2 * f : ℚ[X]) = C (-2) * f by rw [C_neg, C_ofNat]]; exact natDegree_C_mul_le (-2) f
    omega
  rw [show f ^ 2 - 2 * f + 2 = f ^ 2 + (-2 * f + 2) by ring,
    natDegree_add_eq_left_of_natDegree_lt (by omega), hf2]

private lemma leadingCoeff_quarticA {f : ℚ[X]} (hf : 1 ≤ f.natDegree) :
    (quarticA f).leadingCoeff = f.leadingCoeff ^ 2 := by
  dsimp [quarticA]
  have hf2 : (f ^ 2).natDegree = 2 * f.natDegree := natDegree_pow f 2
  have h2_deg : (2 : ℚ[X]).natDegree = 0 := by rw [← C_ofNat 2, natDegree_C]
  have h2f_le : (-2 * f + 2).natDegree ≤ f.natDegree := by
    refine (natDegree_add_le _ _).trans ?_
    have h2 : (-2 * f).natDegree ≤ f.natDegree := by
      rw [show (-2 * f : ℚ[X]) = C (-2) * f by rw [C_neg, C_ofNat]]; exact natDegree_C_mul_le (-2) f
    omega
  rw [show f ^ 2 - 2 * f + 2 = f ^ 2 + (-2 * f + 2) by ring,
    leadingCoeff_add_of_natDegree_lt (by omega), leadingCoeff_pow]

private lemma natDegree_quarticB {f : ℚ[X]} (hf : 1 ≤ f.natDegree) :
    (quarticB f).natDegree = 2 * f.natDegree := by
  have h := natDegree_quarticA (f := -f) (by simpa [natDegree_neg] using hf)
  rwa [← quarticB_neg, neg_neg, natDegree_neg] at h

private lemma leadingCoeff_quarticB {f : ℚ[X]} (hf : 1 ≤ f.natDegree) :
    (quarticB f).leadingCoeff = f.leadingCoeff ^ 2 := by
  have h := leadingCoeff_quarticA (f := -f) (by simpa [natDegree_neg] using hf)
  rwa [← quarticB_neg, neg_neg, leadingCoeff_neg, neg_sq] at h

private lemma dvd_one_sub_sq_of_quartic {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    f ∣ 1 - g ^ 2 := by
  rcases h.dvd_four_sub_four_sq with ⟨q, hq⟩; refine ⟨C (1 / 4 : ℚ) * q, ?_⟩
  have hq' := congrArg (fun p : ℚ[X] => C (1 / 4 : ℚ) * p) hq
  have hquarter : C (1 / 4 : ℚ) * (4 : ℚ[X]) = 1 := by
    rw [← C_ofNat 4, ← C_mul, show (1 / 4 : ℚ) * 4 = 1 by norm_num, C_1]
  calc 1 - g ^ 2 = C (1 / 4 : ℚ) * 4 - (C (1 / 4 : ℚ) * 4) * g ^ 2 := by rw [hquarter]; ring
    _ = C (1 / 4 : ℚ) * (4 - 4 * g ^ 2) := by ring
    _ = f * (C (1 / 4 : ℚ) * q) := by rw [hq']; ring

private lemma isQuarticCongSol_quarter_quarticAddFour {f : ℚ[X]} (hf : f ≠ 0) :
    IsQuarticCongSol f (C (1 / 4 : ℚ) * (f ^ 4 + 4)) := by
  refine (isQuarticCongSol_iff _ _).mpr ⟨hf, ?_, ⟨-f ^ 3, ?_⟩⟩
  · intro h0
    have h4 : f ^ 4 + 4 = 0 :=
      mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (1 / 4 : ℚ) ≠ 0)) (h0.trans (mul_zero _).symm)
    have hev := congrArg (eval 0) h4
    simp only [eval_add, eval_pow, eval_ofNat, eval_zero] at hev
    nlinarith [sq_nonneg (f.eval 0 ^ 2)]
  · have h1 : (4 : ℚ[X]) * (C (1 / 4 : ℚ)) ^ 2 = C (1 / 4 : ℚ) := by
      rw [← C_ofNat 4, ← C_pow, ← C_mul, show (4 : ℚ) * (1 / 4) ^ 2 = 1 / 4 by norm_num]
    have h4c : C (1 / 4 : ℚ) * (4 : ℚ[X]) = 1 := by
      rw [← C_ofNat 4, ← C_mul, show (1 / 4 : ℚ) * 4 = 1 by norm_num, C_1]
    have h8 : C (1 / 4 : ℚ) * (8 : ℚ[X]) = 2 := by
      rw [← C_ofNat 8, ← C_mul, show (1 / 4 : ℚ) * 8 = 2 by norm_num, C_ofNat]
    have h16 : C (1 / 4 : ℚ) * (16 : ℚ[X]) = 4 := by
      rw [← C_ofNat 16, ← C_mul, show (1 / 4 : ℚ) * 16 = 4 by norm_num, C_ofNat]
    have hpoly :
        C (1 / 4 : ℚ) * (f ^ 8 + 8 * f ^ 4 + 16) = C (1 / 4 : ℚ) * f ^ 8 + 2 * f ^ 4 + 4 := by
      rw [mul_add, mul_add, ← mul_assoc (C (1 / 4 : ℚ)), h8, h16]
    calc f ^ 4 - 4 * (C (1 / 4 : ℚ) * (f ^ 4 + 4)) ^ 2 + 4
        = f ^ 4 - (4 * (C (1 / 4 : ℚ)) ^ 2) * (f ^ 8 + 8 * f ^ 4 + 16) + 4 := by ring
      _ = -(C (1 / 4 : ℚ) * f ^ 8 + f ^ 4) := by rw [h1, hpoly]; ring
      _ = -(C (1 / 4 : ℚ) * f ^ 8 + (C (1 / 4 : ℚ) * 4) * f ^ 4) := by rw [h4c, one_mul]
      _ = f * (C (1 / 4 : ℚ) * (f ^ 4 + 4)) * (-f ^ 3) := by ring

private lemma quarticL_eq_of_mul {f g L : ℚ[X]} (h : IsQuarticCongSol f g)
    (heq : 4 * f * g * L = f ^ 4 - 4 * g ^ 2 + 4) : quarticL f g = L := by
  have h4_ne : (4 : ℚ[X]) ≠ 0 := by rw [← C_ofNat 4]; exact C_ne_zero.mpr (by norm_num)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h4_ne h.ne_zero_left) h.ne_zero_right)
  rw [four_mul_mul_quarticL_eq h, heq]

/-! ## Section 3.1: The Case $\deg f = 1$ -/

/-- First parametric solution of the quartic congruence in degree `1`:
`(X, (X ^ 2 + 2 * X + 2) / 2)`. -/
@[expose] noncomputable def quarticSol11 : ℚ[X] × ℚ[X] :=
  (X, C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2))

lemma quarticSol11_def : quarticSol11 = (X, C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2)) := rfl

/-- Second parametric solution of the quartic congruence in degree `1`:
`(X, (X ^ 2 + 2 * X + 2) * (X ^ 2 - 2 * X + 2) / 4)`. -/
@[expose] noncomputable def quarticSol12 : ℚ[X] × ℚ[X] :=
  (X, C (1 / 4 : ℚ) * (X ^ 2 + 2 * X + 2) * (X ^ 2 - 2 * X + 2))

lemma quarticSol12_def :
    quarticSol12 = (X, C (1 / 4 : ℚ) * (X ^ 2 + 2 * X + 2) * (X ^ 2 - 2 * X + 2)) := rfl

theorem isNonTrivialQuarticSol_quarticSol11 :
    IsNonTrivialQuarticSol quarticSol11.1 quarticSol11.2 := isNonTrivialQuarticSol_X_half_quad

theorem quarticL_quarticSol11 :
    quarticL quarticSol11.1 quarticSol11.2 = -2 := by
  refine quarticL_eq_of_mul isNonTrivialQuarticSol_quarticSol11.isQuarticCongSol ?_
  dsimp [quarticSol11]
  have h1 : (4 : ℚ[X]) * (C (1 / 2 : ℚ)) ^ 2 = 1 := by
    rw [← C_ofNat 4, ← C_pow, ← C_mul, show (4 : ℚ) * (1 / 2) ^ 2 = 1 by norm_num, C_1]
  have h2 : (4 : ℚ[X]) * C (1 / 2 : ℚ) = 2 := by
    rw [← C_ofNat 4, ← C_mul, show (4 : ℚ) * (1 / 2) = 2 by norm_num, C_ofNat]
  calc 4 * X * (C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2)) * (-2)
      = -(2 * (4 * C (1 / 2 : ℚ)) * X * (X ^ 2 + 2 * X + 2)) := by ring
    _ = X ^ 4 - 1 * (X ^ 2 + 2 * X + 2) ^ 2 + 4 := by rw [h2]; ring
    _ = X ^ 4 - (4 * (C (1 / 2 : ℚ)) ^ 2) * (X ^ 2 + 2 * X + 2) ^ 2 + 4 := by rw [h1]
    _ = X ^ 4 - 4 * (C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2)) ^ 2 + 4 := by ring

theorem isQuarticCongSol_quarticSol12 :
    IsQuarticCongSol quarticSol12.1 quarticSol12.2 := by
  have heq : quarticSol12.2 = C (1 / 4 : ℚ) * (quarticSol12.1 ^ 4 + 4) := by
    dsimp [quarticSol12]; ring
  rw [heq]; exact isQuarticCongSol_quarter_quarticAddFour (by dsimp [quarticSol12]; exact X_ne_zero)

theorem isNonTrivialQuarticSol_quarticSol12 :
    IsNonTrivialQuarticSol quarticSol12.1 quarticSol12.2 :=
  (isNonTrivialQuarticSol_iff _ _).mpr ⟨isQuarticCongSol_quarticSol12, isDepressed_X,
    isPrimitivePair_of_natDegree_eq_one_left natDegree_X,
    hasPowerFreeLeadingCoeff_of_leadingCoeff_eq_one (by dsimp [quarticSol12]; simp) leadingCoeff_X⟩

theorem quarticL_quarticSol12_eq :
    quarticL quarticSol12.1 quarticSol12.2 = C (-1 / 4 : ℚ) * X ^ 3 := by
  refine quarticL_eq_of_mul isQuarticCongSol_quarticSol12 ?_
  dsimp [quarticSol12]
  have h0 : (4 : ℚ[X]) * C (1 / 4 : ℚ) = 1 := by
    rw [← C_ofNat 4, ← C_mul, show (4 : ℚ) * (1 / 4) = 1 by norm_num, C_1]
  have h1 : (4 : ℚ[X]) * (C (1 / 4 : ℚ)) ^ 2 = C (1 / 4 : ℚ) := by
    rw [← C_ofNat 4, ← C_pow, ← C_mul, show (4 : ℚ) * (1 / 4) ^ 2 = 1 / 4 by norm_num]
  have h4' : C (-1 / 4 : ℚ) * (4 : ℚ[X]) = -1 := by
    rw [← C_ofNat 4, ← C_mul, show (-1 / 4 : ℚ) * 4 = -1 by norm_num, C_neg, C_1]
  have h8 : C (1 / 4 : ℚ) * (8 : ℚ[X]) = 2 := by
    rw [← C_ofNat 8, ← C_mul, show (1 / 4 : ℚ) * 8 = 2 by norm_num, C_ofNat]
  have h16 : C (1 / 4 : ℚ) * (16 : ℚ[X]) = 4 := by
    rw [← C_ofNat 16, ← C_mul, show (1 / 4 : ℚ) * 16 = 4 by norm_num, C_ofNat]
  have h2 : (X ^ 2 + 2 * X + 2) * (X ^ 2 - 2 * X + 2) = (X ^ 4 + 4 : ℚ[X]) := by ring
  have hpoly :
      C (1 / 4 : ℚ) * (X ^ 8 + 8 * X ^ 4 + 16) = C (1 / 4 : ℚ) * X ^ 8 + 2 * X ^ 4 + 4 := by
    rw [mul_add, mul_add, ← mul_assoc (C (1 / 4 : ℚ)), h8, h16]
  calc 4 * X * (C (1 / 4 : ℚ) * (X ^ 2 + 2 * X + 2) * (X ^ 2 - 2 * X + 2)) *
          (C (-1 / 4 : ℚ) * X ^ 3)
      = (4 * C (1 / 4 : ℚ)) * (C (-1 / 4 : ℚ) * X ^ 8 + (C (-1 / 4 : ℚ) * 4) * X ^ 4) := by
          rw [mul_assoc (C (1 / 4 : ℚ)), h2]; ring
    _ = -C (1 / 4 : ℚ) * X ^ 8 - X ^ 4 := by
          rw [h0, h4', ← C_neg, show -(1 / 4 : ℚ) = -1 / 4 by norm_num]; ring
    _ = X ^ 4 - (4 * (C (1 / 4 : ℚ)) ^ 2) * (X ^ 8 + 8 * X ^ 4 + 16) + 4 := by
          rw [h1, hpoly]; ring
    _ = X ^ 4 - 4 * (C (1 / 4 : ℚ) * (X ^ 2 + 2 * X + 2) * (X ^ 2 - 2 * X + 2)) ^ 2 + 4 := by
          rw [mul_assoc (C (1 / 4 : ℚ)), h2]; ring

theorem quarticL_quarticSol12 :
    quarticL quarticSol12.1 quarticSol12.2 = -(X ^ 3) / 4 := by
  rw [quarticL_quarticSol12_eq]
  have h4_ne : (4 : ℚ[X]) ≠ 0 := by rw [← C_ofNat 4]; exact C_ne_zero.mpr (by norm_num)
  have hmul : (4 : ℚ[X]) * (C (-1 / 4 : ℚ) * X ^ 3) = -(X ^ 3) := by
    rw [← mul_assoc, ← C_ofNat 4, ← C_mul, show (4 : ℚ) * (-1 / 4) = -1 by norm_num,
      C_neg, C_1, neg_one_mul]
  rw [← hmul, mul_div_cancel_left₀ _ h4_ne]

/-- Classification of quartic congruence solutions with `deg f = 1` and `1 ≤ deg g`:
up to signs `(±f, ±g)`, every solution is affine equivalent to `quarticSol11` or
`quarticSol12`. -/
theorem quartic_deg_one_classification {f g : ℚ[X]}
    (hsol : IsQuarticCongSol f g) (hf : f.natDegree = 1) (hg : 1 ≤ g.natDegree) :
    ∃ sf sg : ℚ, sf ∈ ({1, -1} : Set ℚ) ∧ sg ∈ ({1, -1} : Set ℚ) ∧
      (AffineEquivSol (C sf * f) (C sg * g) quarticSol11.1 quarticSol11.2 ∨
       AffineEquivSol (C sf * f) (C sg * g) quarticSol12.1 quarticSol12.2) := by
  set a₁ : ℚ := f.coeff 1; set a₀ : ℚ := f.coeff 0
  have ha₁_ne : a₁ ≠ 0 := by
    simpa [a₁, hf] using coeff_natDegree_ne_zero (by omega : 1 ≤ f.natDegree)
  set u : ℚ := a₁⁻¹; set v : ℚ := -a₀ / a₁
  have hu : u ≠ 0 := inv_ne_zero ha₁_ne
  have hf_sub : affineSub u v f = X := by
    nth_rw 1 [poly_deg_one_eq hf]
    rw [affineSub_add, affineSub_mul, affineSub_C, affineSub_C, affineSub_X]
    have hmul : C a₁ * (C u * X + C v) + C a₀ = C (a₁ * u) * X + C (a₁ * v + a₀) := by
      simp only [C_mul, C_add]; ring
    rw [hmul, show a₁ * u = 1 by dsimp [u]; field_simp [ha₁_ne],
      show a₁ * v + a₀ = 0 by dsimp [v]; field_simp [ha₁_ne]; ring, C_1, C_0, one_mul, add_zero]
  set g₁ : ℚ[X] := affineSub u v g
  have hsol₁ : IsQuarticCongSol X g₁ := by simpa [hf_sub] using hsol.affineSub u v hu
  have hg₁_deg : 1 ≤ g₁.natDegree := by simpa [g₁, affineSub_natDegree hu] using hg
  have haff_inv : ∀ s : ℚ, ∀ p q : ℚ[X], affineSub u v p = q →
      C s * p = affineSub u⁻¹ (-v / u) (C s * q) := fun s p q hpq => by
    have hs : affineSub u v (C s * p) = C s * q := by rw [affineSub_mul, affineSub_C, hpq]
    rw [← hs, affineSub_inv_cancel hu v]
  have h1f : C (1 : ℚ) * f = affineSub u⁻¹ (-v / u) X :=
    (haff_inv 1 f X hf_sub).trans (by rw [C_1, one_mul])
  have hg₀_sq : g₁.eval 0 ^ 2 = 1 := by
    rcases hsol₁.dvd_four_sub_four_sq with ⟨q, hq⟩; have hev := congrArg (eval 0) hq
    simp only [eval_sub, eval_ofNat, eval_mul, eval_pow, eval_X, zero_mul] at hev; linarith
  have hirrA : Irreducible (quarticA X) :=
    irreducible_of_natDegree_two_of_no_root (by simpa using natDegree_quarticA (f := X) (by simp))
      fun r => by have := quarticA_eval_ge_one X r; linarith
  have hirrB : Irreducible (quarticB X) :=
    irreducible_of_natDegree_two_of_no_root (by simpa using natDegree_quarticB (f := X) (by simp))
      fun r => by have := quarticB_eval_ge_one X r; linarith
  obtain ⟨K, pA, pB, _, hpA_m, hpB_m, hpA_dvd, hpB_dvd, hg₁_fac⟩ :=
    dvd_mul_factor_monic hsol₁.ne_zero_right (quarticA_ne_zero X)
      (by rw [quarticA_mul_quarticB]; exact hsol₁.dvd_quartic_add_four)
  have hA_cases : pA = 1 ∨ pA = quarticA X := by
    rcases hirrA.dvd_iff.mp hpA_dvd with huA | hassocA
    · left; exact eq_one_of_monic_natDegree_zero hpA_m (natDegree_eq_zero_of_isUnit huA)
    · right; exact eq_of_monic_of_associated hpA_m
        (by rw [Monic, leadingCoeff_quarticA (by simp), leadingCoeff_X, one_pow]) hassocA.symm
  have hB_cases : pB = 1 ∨ pB = quarticB X := by
    rcases hirrB.dvd_iff.mp hpB_dvd with huB | hassocB
    · left; exact eq_one_of_monic_natDegree_zero hpB_m (natDegree_eq_zero_of_isUnit huB)
    · right; exact eq_of_monic_of_associated hpB_m
        (by rw [Monic, leadingCoeff_quarticB (by simp), leadingCoeff_X, one_pow]) hassocB.symm
  rcases hA_cases with rfl | rfl <;> rcases hB_cases with rfl | rfl
  · exfalso; have h0 : g₁.natDegree = 0 := by rw [hg₁_fac, mul_one, mul_one, natDegree_C]
    omega
  · have hg₁_eq : g₁ = C K * quarticB X := by rw [hg₁_fac, mul_one]
    obtain ⟨s, hs_mem, hsK⟩ := sign_mul_eq_inv_of_mul_sq_eq_one (by norm_num : (2 : ℚ) ≠ 0)
      (by simpa [hg₁_eq, quarticB] using hg₀_sq)
    refine ⟨1, s, by simp, hs_mem, Or.inl <| (affineEquivSol_iff _ _ _ _).mpr
      ⟨u⁻¹, -v / u, inv_ne_zero hu, h1f, ?_⟩⟩
    have h11 : C s * g₁ = quarticSol11.2 := by
      rw [hg₁_eq, ← mul_assoc, ← C_mul, hsK, show (2 : ℚ)⁻¹ = 1 / 2 by norm_num]; rfl
    exact (haff_inv s g g₁ rfl).trans (by rw [h11])
  · have hg₁_eq : g₁ = C K * quarticA X := by rw [hg₁_fac, mul_one]
    obtain ⟨s, hs_mem, hsK⟩ := sign_mul_eq_inv_of_mul_sq_eq_one (by norm_num : (2 : ℚ) ≠ 0)
      (by simpa [hg₁_eq, quarticA] using hg₀_sq)
    have hflip_f : C (-1 : ℚ) * X = affineSub (-1) 0 quarticSol11.1 := by
      rw [quarticSol11_def, affineSub_X, C_neg, C_1, C_0, add_zero]
    have hflip_B : affineSub (-1) 0 (quarticB X) = quarticA X := by
      dsimp [quarticA, quarticB]
      simp only [affineSub_add, affineSub_pow, affineSub_mul,
        affineSub_ofNat, affineSub_X, C_neg, C_1, C_0]; ring
    refine ⟨-1, s, by simp, hs_mem, Or.inl ?_⟩
    have h1 : AffineEquivSol (C (-1 : ℚ) * f) (C s * g) (C (-1 : ℚ) * X) (C s * g₁) :=
      (affineEquivSol_iff _ _ _ _).mpr ⟨u⁻¹, -v / u, inv_ne_zero hu,
        haff_inv (-1) f X hf_sub, haff_inv s g g₁ rfl⟩
    have h2 : AffineEquivSol (C (-1 : ℚ) * X) (C s * g₁) quarticSol11.1 quarticSol11.2 :=
      (affineEquivSol_iff _ _ _ _).mpr ⟨-1, 0, by norm_num, hflip_f, by
        rw [show quarticSol11.2 = C (1 / 2 : ℚ) * quarticB X from rfl, affineSub_mul,
          affineSub_C, hflip_B, ← show (2 : ℚ)⁻¹ = 1 / 2 by norm_num, ← hsK,
          C_mul, mul_assoc, hg₁_eq]⟩
    exact h1.trans h2
  · have hg₁_eq : g₁ = C K * quarticA X * quarticB X := hg₁_fac
    obtain ⟨s, hs_mem, hsK⟩ := sign_mul_eq_inv_of_mul_sq_eq_one (by norm_num : (4 : ℚ) ≠ 0) (by
      have h : (K * 2 * 2) ^ 2 = 1 := by simpa [hg₁_eq, quarticA, quarticB] using hg₀_sq
      linear_combination h)
    refine ⟨1, s, by simp, hs_mem, Or.inr <| (affineEquivSol_iff _ _ _ _).mpr
      ⟨u⁻¹, -v / u, inv_ne_zero hu, h1f, ?_⟩⟩
    have h12 : C s * g₁ = quarticSol12.2 := by
      rw [hg₁_eq, quarticSol12_def, quarticA, quarticB,
        ← mul_assoc (C s), ← mul_assoc (C s), ← C_mul, hsK, show (4 : ℚ)⁻¹ = 1 / 4 by norm_num]
      ring
    exact (haff_inv s g g₁ rfl).trans (by rw [h12])

/-! ## Sections 3.2–3.9: The Case $\deg f = 2$ -/

/-- No quartic congruence solution has odd degree on the right component, since every rational
divisor of `f ^ 4 + 4` has even degree. -/
theorem quartic_odd_right_impossible : ¬ ∃ f g : ℚ[X], IsQuarticCongSol f g ∧ Odd g.natDegree := by
  rintro ⟨_, _, hsol, hodd⟩; exact Nat.not_even_iff_odd.mpr hodd hsol.even_natDegree_right

theorem quartic_deg_two_one_impossible :
    ¬ ∃ f g : ℚ[X], IsQuarticCongSol f g ∧ f.natDegree = 2 ∧ g.natDegree = 1 := by
  rintro ⟨f, g, hsol, _, hg⟩; exact quartic_odd_right_impossible ⟨f, g, hsol, by rw [hg]; decide⟩

theorem quartic_deg_two_three_impossible :
    ¬ ∃ f g : ℚ[X], IsQuarticCongSol f g ∧ f.natDegree = 2 ∧ g.natDegree = 3 := by
  rintro ⟨f, g, hsol, _, hg⟩; exact quartic_odd_right_impossible ⟨f, g, hsol, by rw [hg]; decide⟩

theorem quartic_deg_two_five_impossible :
    ¬ ∃ f g : ℚ[X], IsQuarticCongSol f g ∧ f.natDegree = 2 ∧ g.natDegree = 5 := by
  rintro ⟨f, g, hsol, _, hg⟩; exact quartic_odd_right_impossible ⟨f, g, hsol, by rw [hg]; decide⟩

theorem quartic_deg_two_seven_impossible :
    ¬ ∃ f g : ℚ[X], IsQuarticCongSol f g ∧ f.natDegree = 2 ∧ g.natDegree = 7 := by
  rintro ⟨f, g, hsol, _, hg⟩; exact quartic_odd_right_impossible ⟨f, g, hsol, by rw [hg]; decide⟩

private lemma monic_deg_two_dvd_quarticB_eqs {a₂ a₀ : ℚ} (ha₂ : a₂ ≠ 0) {pB : ℚ[X]}
    (hpB_m : pB.Monic) (hpB_deg : pB.natDegree = 2)
    (hpB_dvd : pB ∣ quarticB (C a₂ * X ^ 2 + C a₀)) :
    let w := a₀ / a₂; let u := a₂⁻¹; let cB := pB.coeff 1; let dB := pB.coeff 0
    pB = X ^ 2 + C cB * X + C dB ∧ cB ≠ 0 ∧ dB ^ 2 = (w + u) ^ 2 + u ^ 2 ∧
      cB ^ 2 = 2 * dB - 2 * w - 2 * u ∧ (dB - w) ^ 2 + cB ^ 2 * w = 2 * u ^ 2 := by
  set f : ℚ[X] := C a₂ * X ^ 2 + C a₀
  set w : ℚ := a₀ / a₂; set u : ℚ := a₂⁻¹
  set cB : ℚ := pB.coeff 1; set dB : ℚ := pB.coeff 0
  have hu_ne : u ≠ 0 := inv_ne_zero ha₂
  have hpB_lead : pB.coeff 2 = 1 := by have := hpB_m.coeff_natDegree; rwa [hpB_deg] at this
  have hpB_eq : pB = X ^ 2 + C cB * X + C dB := by
    have h := poly_deg_two_eq hpB_deg; rwa [hpB_lead, C_1, one_mul] at h
  have hf_lt : (C a₀).natDegree < (C a₂ * X ^ 2).natDegree := by
    rw [natDegree_C, natDegree_C_mul_X_pow_eq ha₂ 2]; decide
  have hf_deg : f.natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt hf_lt, natDegree_C_mul_X_pow_eq ha₂ 2]
  have hf_lead : f.leadingCoeff = a₂ := by
    rw [leadingCoeff_add_of_natDegree_lt hf_lt, leadingCoeff_C_mul_X_pow]
  have hB_eq :
      quarticB f = C (a₂ ^ 2) *
        (X ^ 4 + C (2 * w + 2 * u) * X ^ 2 + C ((w + u) ^ 2 + u ^ 2)) := by
    have hf_w : f = C a₂ * (X ^ 2 + C w) := by
      dsimp [f, w]; rw [mul_add, ← C_mul, mul_div_cancel₀ _ ha₂]
    dsimp [quarticB]; rw [hf_w]
    have hau : a₂ * u = 1 := mul_inv_cancel₀ ha₂
    have ha2u : a₂ ^ 2 * u = a₂ := by linear_combination a₂ * hau
    have ha2u2 : a₂ ^ 2 * u ^ 2 = 1 := by linear_combination (a₂ * u + 1) * hau
    have h2c : (2 : ℚ[X]) = C (2 * a₂ ^ 2 * u ^ 2) := by rw [mul_assoc, ha2u2, mul_one, C_ofNat]
    have h2f : (2 : ℚ[X]) * (C a₂ * (X ^ 2 + C w)) = C (2 * a₂ ^ 2 * u) * (X ^ 2 + C w) := by
      rw [← mul_assoc, ← C_ofNat 2, ← C_mul, show (2 : ℚ) * a₂ = 2 * a₂ ^ 2 * u by
        linear_combination -2 * ha2u]
    rw [h2f, h2c]; simp only [C_add, C_mul, C_pow, C_ofNat]; ring
  have hcB_ne : cB ≠ 0 := by
    intro hc0
    have hpB0 : pB = X ^ 2 + C dB := by rw [hpB_eq, hc0, C_0, zero_mul, add_zero]
    have hdiv : X ^ 4 + C (2 * w + 2 * u) * X ^ 2 + C ((w + u) ^ 2 + u ^ 2) =
        (X ^ 2 + C dB) * (X ^ 2 + C (2 * w + 2 * u - dB)) + C ((dB - (w + u)) ^ 2 + u ^ 2) := by
      simp only [C_add, C_sub, C_mul, C_pow, C_ofNat]; ring
    have hdvd_rem : pB ∣ C ((dB - (w + u)) ^ 2 + u ^ 2) := by
      have hpB_dvd' : pB ∣ X ^ 4 + C (2 * w + 2 * u) * X ^ 2 + C ((w + u) ^ 2 + u ^ 2) := by
        rcases hpB_dvd with ⟨Q, hQ⟩; refine ⟨C (a₂⁻¹ ^ 2) * Q, ?_⟩
        have h1 : C (a₂⁻¹ ^ 2) * quarticB f =
            X ^ 4 + C (2 * w + 2 * u) * X ^ 2 + C ((w + u) ^ 2 + u ^ 2) := by
          rw [hB_eq, ← mul_assoc, ← C_mul, show a₂⁻¹ ^ 2 * a₂ ^ 2 = 1 by field_simp [ha₂],
            C_1, one_mul]
        rw [← h1, hQ]; ring
      rw [hdiv, ← hpB0] at hpB_dvd'; exact (dvd_add_right (dvd_mul_right pB _)).mp hpB_dvd'
    have hrem_zero := eq_zero_of_dvd_of_natDegree_lt hdvd_rem (by rw [natDegree_C, hpB_deg]; decide)
    have hev := congrArg (eval 0) hrem_zero; simp only [eval_C, eval_zero] at hev
    nlinarith [sq_nonneg (dB - (w + u)), sq_pos_of_ne_zero hu_ne]
  have hdB_ne : dB ≠ 0 := by
    intro hd0; rcases hpB_dvd with ⟨Q, hQ⟩
    have hB0 : (quarticB f).eval 0 = 0 := by
      rw [hQ, eval_mul, show pB.eval 0 = 0 by simp [hpB_eq, hd0], zero_mul]
    linarith [quarticB_eval_ge_one f 0]
  set qB : ℚ[X] := pB.comp (-X)
  have hqB_eq : qB = X ^ 2 - C cB * X + C dB := by
    dsimp [qB]; rw [hpB_eq]; simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]; ring
  have hB_even : (quarticB f).comp (-X) = quarticB f := by
    have hf_even : f.comp (-X) = f := by
      dsimp [f]; simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]; ring
    dsimp [quarticB]; rw [← C_ofNat 2]; simp only [add_comp, mul_comp, pow_comp, C_comp]
    rw [hf_even]
  have hqB_dvd : qB ∣ quarticB f := by
    rcases hpB_dvd with ⟨Q, hQ⟩; refine ⟨Q.comp (-X), ?_⟩
    have hcomp := congrArg (fun p : ℚ[X] => p.comp (-X)) hQ; rwa [hB_even, mul_comp] at hcomp
  have hcop : IsCoprime pB qB := by
    have hden : 2 * cB * dB ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hcB_ne) hdB_ne
    refine ⟨C (2 * cB * dB)⁻¹ * (C cB - X), C (2 * cB * dB)⁻¹ * (C cB + X), ?_⟩
    rw [hpB_eq, hqB_eq]
    have hsum : (C cB - X) * (X ^ 2 + C cB * X + C dB) +
        (C cB + X) * (X ^ 2 - C cB * X + C dB) = C (2 * cB * dB) := by
      simp only [C_mul, C_ofNat]; ring
    calc C (2 * cB * dB)⁻¹ * (C cB - X) * (X ^ 2 + C cB * X + C dB) +
            C (2 * cB * dB)⁻¹ * (C cB + X) * (X ^ 2 - C cB * X + C dB)
        = C (2 * cB * dB)⁻¹ * ((C cB - X) * (X ^ 2 + C cB * X + C dB) +
            (C cB + X) * (X ^ 2 - C cB * X + C dB)) := by ring
      _ = 1 := by rw [hsum, ← C_mul, inv_mul_cancel₀ hden, C_1]
  have hqB_eq' : qB = C 1 * X ^ 2 + C (-cB) * X + C dB := by rw [hqB_eq, C_1, one_mul, C_neg]; ring
  have hqB_deg : qB.natDegree = 2 := by rw [hqB_eq']; exact natDegree_quad_eq one_ne_zero
  have hqB_m : qB.Monic := by rw [Monic, hqB_eq']; exact leadingCoeff_quad_eq one_ne_zero
  obtain ⟨c, hc_ne, hpq_eq⟩ := natDegree_eq_zero_of_dvd_of_natDegree_eq (quarticB_ne_zero f)
    (hcop.mul_dvd hpB_dvd hqB_dvd) (by rw [natDegree_mul hpB_m.ne_zero hqB_m.ne_zero,
      hpB_deg, hqB_deg, natDegree_quarticB (by omega), hf_deg])
  have hc_val : c = (a₂ ^ 2)⁻¹ := by
    have hlc := congrArg leadingCoeff hpq_eq
    rw [(hpB_m.mul hqB_m).leadingCoeff, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_quarticB (by omega), hf_lead] at hlc
    field_simp [ha₂] at hlc ⊢; linear_combination -hlc
  have hpoly_eq :
      X ^ 4 + C (2 * w + 2 * u) * X ^ 2 + C ((w + u) ^ 2 + u ^ 2) =
        X ^ 4 + C (2 * dB - cB ^ 2) * X ^ 2 + C (dB ^ 2) := by
    have h1 : pB * qB = X ^ 4 + C (2 * dB - cB ^ 2) * X ^ 2 + C (dB ^ 2) := by
      rw [hpB_eq, hqB_eq]; simp only [C_sub, C_mul, C_pow, C_ofNat]; ring
    have h2 : C (a₂ ^ 2) * (pB * qB) = quarticB f := by
      rw [hpq_eq, hc_val, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (pow_ne_zero 2 ha₂), C_1, one_mul]
    rw [hB_eq] at h2; rw [← mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 ha₂)) h2, h1]
  have hc0 : dB ^ 2 = (w + u) ^ 2 + u ^ 2 := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 0) hpoly_eq
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C] at h; norm_num at h; linarith only [h]
  have hc2 : 2 * dB - cB ^ 2 = 2 * w + 2 * u := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 2) hpoly_eq
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C] at h; norm_num at h; linarith only [h]
  have hcB2 : cB ^ 2 = 2 * dB - 2 * w - 2 * u := by linarith only [hc2]
  exact ⟨hpB_eq, hcB_ne, hc0, hcB2, by rw [hcB2]; linear_combination hc0⟩

private lemma no_sol_of_dvd_B_and_sq_congr {a₂ a₀ K : ℚ} (ha₂ : a₂ ≠ 0) (hK : K ≠ 0)
    {pB : ℚ[X]} (hpB_m : pB.Monic) (hpB_deg : pB.natDegree = 2)
    (hpB_dvd : pB ∣ quarticB (C a₂ * X ^ 2 + C a₀))
    (hcong : C a₂ * X ^ 2 + C a₀ ∣ 1 - (C K * pB) ^ 2) : False := by
  obtain ⟨hpB_eq, hcB_ne, _, _, hrel⟩ :=
    monic_deg_two_dvd_quarticB_eqs ha₂ hpB_m hpB_deg hpB_dvd
  set w : ℚ := a₀ / a₂; set u : ℚ := a₂⁻¹
  set cB : ℚ := pB.coeff 1; set dB : ℚ := pB.coeff 0
  have hu_ne : u ≠ 0 := inv_ne_zero ha₂
  have hdvd_w : X ^ 2 + C w ∣ 1 - (C K * pB) ^ 2 := by
    have hfw : C a₂ * X ^ 2 + C a₀ = C a₂ * (X ^ 2 + C w) := by
      dsimp [w]; rw [mul_add, ← C_mul, mul_div_cancel₀ _ ha₂]
    rw [hfw] at hcong; exact dvd_trans (dvd_mul_left _ _) hcong
  have hrem : 1 - (C K * pB) ^ 2 =
      (X ^ 2 + C w) * (-C (K ^ 2) * (X ^ 2 + C w + 2 * (C cB * X + C (dB - w))) -
        C (K ^ 2 * cB ^ 2)) +
      (C (-2 * K ^ 2 * cB * (dB - w)) * X + C (1 - K ^ 2 * ((dB - w) ^ 2 - cB ^ 2 * w))) := by
    rw [hpB_eq]; simp only [C_sub, C_mul, C_pow, C_neg, C_ofNat, C_1]; ring
  have hdvd_lin : X ^ 2 + C w ∣
      C (-2 * K ^ 2 * cB * (dB - w)) * X + C (1 - K ^ 2 * ((dB - w) ^ 2 - cB ^ 2 * w)) := by
    rw [hrem] at hdvd_w; exact (dvd_add_right (dvd_mul_right _ _)).mp hdvd_w
  have ⟨hc1, hc0⟩ := coeff_lin_zero <| eq_zero_of_dvd_of_natDegree_lt hdvd_lin (by
    have h1 := natDegree_lin_le (-2 * K ^ 2 * cB * (dB - w))
      (1 - K ^ 2 * ((dB - w) ^ 2 - cB ^ 2 * w))
    have h2 : (X ^ 2 + C w).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; decide),
        natDegree_X_pow]
    omega)
  have hdw : dB = w := by
    have hmul_ne : -2 * K ^ 2 * cB ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hK)) hcB_ne
    linarith only [(mul_eq_zero.mp hc1).resolve_left hmul_ne]
  have hcBw : cB ^ 2 * w = 2 * u ^ 2 := by
    rw [hdw, sub_self, sq, mul_zero, zero_add] at hrel; exact hrel
  have hpos : K ^ 2 * (2 * u ^ 2) = -1 := by
    rw [hdw, sub_self] at hc0; linear_combination hc0 - K ^ 2 * hcBw
  have hnonneg : 0 ≤ K ^ 2 * (2 * u ^ 2) := by positivity
  linarith only [hpos, hnonneg]

private lemma deg_two_factor_quarticCongSol {f g : ℚ[X]}
    (hsol : IsQuarticCongSol f g) (hf : f.natDegree = 2) :
    ∃ (v a₂ a₀ K : ℚ) (f₁ g₁ pA pB : ℚ[X]),
      f₁ = affineSub 1 v f ∧ g₁ = affineSub 1 v g ∧
      a₂ ≠ 0 ∧ f₁ = C a₂ * X ^ 2 + C a₀ ∧ f₁.natDegree = 2 ∧
      IsQuarticCongSol f₁ g₁ ∧ f₁ ∣ 1 - g₁ ^ 2 ∧
      K ≠ 0 ∧ pA.Monic ∧ pB.Monic ∧ pA ∣ quarticA f₁ ∧ pB ∣ quarticB f₁ ∧
      g₁ = C K * pA * pB ∧ Even pA.natDegree ∧ Even pB.natDegree ∧
      pA.natDegree ≤ 4 ∧ pB.natDegree ≤ 4 ∧ pA.natDegree + pB.natDegree = g.natDegree := by
  obtain ⟨v, hv⟩ := exists_affine_shift_isDepressed f
  set f₁ : ℚ[X] := affineSub 1 v f; set g₁ : ℚ[X] := affineSub 1 v g
  have hf₁_deg : f₁.natDegree = 2 := by simp [f₁, affineSub_natDegree one_ne_zero, hf]
  have hg₁_deg : g₁.natDegree = g.natDegree := by simp [g₁, affineSub_natDegree one_ne_zero]
  have ha₂_ne : f₁.coeff 2 ≠ 0 := by
    simpa [hf₁_deg] using coeff_natDegree_ne_zero (by omega : 1 ≤ f₁.natDegree)
  have hsol₁ : IsQuarticCongSol f₁ g₁ := hsol.affineSub 1 v one_ne_zero
  obtain ⟨K, pA, pB, hK_ne, hpA_m, hpB_m, hpA_dvd, hpB_dvd, hg₁_fac⟩ :=
    dvd_mul_factor_monic hsol₁.ne_zero_right (quarticA_ne_zero f₁)
      (by rw [quarticA_mul_quarticB]; exact hsol₁.dvd_quartic_add_four)
  have hdeg_sum : pA.natDegree + pB.natDegree = g.natDegree := by
    have h1 : (C K * pA * pB).natDegree = pA.natDegree + pB.natDegree := by
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hK_ne) hpA_m.ne_zero) hpB_m.ne_zero,
        natDegree_C_mul hK_ne]
    rw [← hg₁_fac, hg₁_deg] at h1; exact h1.symm
  have hpA_even := even_natDegree_of_dvd_quarticAddFour f₁ pA
    (dvd_trans hpA_dvd (by rw [← quarticA_mul_quarticB]; exact dvd_mul_right _ _))
  have hpB_even := even_natDegree_of_dvd_quarticAddFour f₁ pB
    (dvd_trans hpB_dvd (by rw [← quarticA_mul_quarticB]; exact dvd_mul_left _ _))
  have hpA_le : pA.natDegree ≤ 4 := by
    rw [← show (quarticA f₁).natDegree = 4 by rw [natDegree_quarticA (by omega), hf₁_deg]]
    exact natDegree_le_of_dvd hpA_dvd (quarticA_ne_zero f₁)
  have hpB_le : pB.natDegree ≤ 4 := by
    rw [← show (quarticB f₁).natDegree = 4 by rw [natDegree_quarticB (by omega), hf₁_deg]]
    exact natDegree_le_of_dvd hpB_dvd (quarticB_ne_zero f₁)
  exact ⟨v, f₁.coeff 2, f₁.coeff 0, K, f₁, g₁, pA, pB, rfl, rfl, ha₂_ne,
    poly_depressed_deg_two_eq hf₁_deg hv, hf₁_deg, hsol₁, dvd_one_sub_sq_of_quartic hsol₁,
    hK_ne, hpA_m, hpB_m, hpA_dvd, hpB_dvd, hg₁_fac, hpA_even, hpB_even, hpA_le, hpB_le,
    hdeg_sum⟩

theorem quartic_deg_two_two_impossible :
    ¬ ∃ f g : ℚ[X], IsQuarticCongSol f g ∧ f.natDegree = 2 ∧ g.natDegree = 2 := by
  rintro ⟨f, g, hsol, hf, hg⟩
  obtain ⟨_, a₂, a₀, K, f₁, g₁, pA, pB, _, _, ha₂, hf₁, _, _, h1_dvd,
    hK_ne, hpA_m, hpB_m, hpA_dvd, hpB_dvd, hg₁_fac, ⟨ka, hka⟩, ⟨kb, hkb⟩, _, _, hdeg_sum⟩ :=
    deg_two_factor_quarticCongSol hsol hf
  rcases show (ka = 1 ∧ kb = 0) ∨ (ka = 0 ∧ kb = 1) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hpB1 : pB = 1 := eq_one_of_monic_natDegree_zero hpB_m (by omega)
    have hg₁' : g₁ = C K * pA := by rw [hg₁_fac, hpB1, mul_one]
    have hf_neg : C (-a₂) * X ^ 2 + C (-a₀) = -f₁ := by rw [hf₁]; simp only [C_neg]; ring
    exact no_sol_of_dvd_B_and_sq_congr (neg_ne_zero.mpr ha₂) hK_ne hpA_m (by omega)
      (by rwa [hf_neg, quarticB_neg]) (by rwa [hf_neg, neg_dvd, ← hg₁'])
  · have hpA1 : pA = 1 := eq_one_of_monic_natDegree_zero hpA_m (by omega)
    have hg₁' : g₁ = C K * pB := by rw [hg₁_fac, hpA1, mul_one]
    rw [hf₁] at hpB_dvd h1_dvd; rw [hg₁'] at h1_dvd
    exact no_sol_of_dvd_B_and_sq_congr ha₂ hK_ne hpB_m (by omega) hpB_dvd h1_dvd

theorem quartic_deg_two_six_impossible :
    ¬ ∃ f g : ℚ[X], IsQuarticCongSol f g ∧ f.natDegree = 2 ∧ g.natDegree = 6 := by
  rintro ⟨f, g, hsol, hf, hg⟩
  obtain ⟨_, a₂, a₀, K, f₁, g₁, pA, pB, _, _, ha₂, hf₁, hf₁_deg, _, h1_dvd,
    hK_ne, hpA_m, hpB_m, hpA_dvd, hpB_dvd, hg₁_fac, ⟨ka, hka⟩, ⟨kb, hkb⟩,
    hpA_le, hpB_le, hdeg_sum⟩ := deg_two_factor_quarticCongSol hsol hf
  have hA_deg : (quarticA f₁).natDegree = 4 := by rw [natDegree_quarticA (by omega), hf₁_deg]
  have hB_deg : (quarticB f₁).natDegree = 4 := by rw [natDegree_quarticB (by omega), hf₁_deg]
  rcases show (ka = 2 ∧ kb = 1) ∨ (ka = 1 ∧ kb = 2) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨cA, hcA_ne, hpA_eq⟩ :=
      natDegree_eq_zero_of_dvd_of_natDegree_eq (quarticA_ne_zero f₁) hpA_dvd (by rw [hA_deg]; omega)
    have hA_mod : quarticA f₁ = f₁ * (f₁ - 2) + 2 := by dsimp [quarticA]; ring
    have hq : g₁ = f₁ * (C (K * cA) * (f₁ - 2) * pB) + C (2 * K * cA) * pB := by
      rw [hg₁_fac, hpA_eq, hA_mod, ← C_ofNat 2]; simp only [C_mul]; ring
    have h1_mod : f₁ ∣ 1 - (C (2 * K * cA) * pB) ^ 2 := by
      have hdiff : 1 - (C (2 * K * cA) * pB) ^ 2 =
          (1 - g₁ ^ 2) + f₁ * ((C (K * cA) * (f₁ - 2) * pB) *
            (f₁ * (C (K * cA) * (f₁ - 2) * pB) + 2 * (C (2 * K * cA) * pB))) := by rw [hq]; ring
      rw [hdiff]; exact dvd_add h1_dvd (dvd_mul_right _ _)
    rw [hf₁] at hpB_dvd h1_mod
    exact no_sol_of_dvd_B_and_sq_congr ha₂
      (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hK_ne) hcA_ne)
      hpB_m (by omega) hpB_dvd h1_mod
  · obtain ⟨cB, hcB_ne, hpB_eq⟩ :=
      natDegree_eq_zero_of_dvd_of_natDegree_eq (quarticB_ne_zero f₁) hpB_dvd (by rw [hB_deg]; omega)
    have hB_mod : quarticB f₁ = f₁ * (f₁ + 2) + 2 := by dsimp [quarticB]; ring
    have hq : g₁ = f₁ * (C (K * cB) * (f₁ + 2) * pA) + C (2 * K * cB) * pA := by
      rw [hg₁_fac, hpB_eq, hB_mod, ← C_ofNat 2]; simp only [C_mul]; ring
    have h1_mod : f₁ ∣ 1 - (C (2 * K * cB) * pA) ^ 2 := by
      have hdiff : 1 - (C (2 * K * cB) * pA) ^ 2 =
          (1 - g₁ ^ 2) + f₁ * ((C (K * cB) * (f₁ + 2) * pA) *
            (f₁ * (C (K * cB) * (f₁ + 2) * pA) + 2 * (C (2 * K * cB) * pA))) := by rw [hq]; ring
      rw [hdiff]; exact dvd_add h1_dvd (dvd_mul_right _ _)
    have hf_neg : C (-a₂) * X ^ 2 + C (-a₀) = -f₁ := by rw [hf₁]; simp only [C_neg]; ring
    exact no_sol_of_dvd_B_and_sq_congr (neg_ne_zero.mpr ha₂)
      (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hK_ne) hcB_ne) hpA_m (by omega)
      (by rwa [hf_neg, quarticB_neg]) (by rwa [hf_neg, neg_dvd])

private lemma quartic_deg_two_four_case_A {f g : ℚ[X]} {c : ℚ}
    (hsol : IsQuarticCongSol f g) (hf : f.natDegree = 2) (hg_A : g = C c * quarticA f) :
    g = C (1 / 2 : ℚ) * (f ^ 2 - 2 * f + 2) ∨
      g = C (-1 / 2 : ℚ) * (f ^ 2 - 2 * f + 2) := by
  have h1_dvd := dvd_one_sub_sq_of_quartic hsol
  have hA_mod : quarticA f = f * (f - 2) + 2 := by dsimp [quarticA]; ring
  have hdvd_c : f ∣ C (1 - 4 * c ^ 2) := by
    have hdiff : C (1 - 4 * c ^ 2) =
        (1 - g ^ 2) + f * (C c * (f - 2) * (C c * f * (f - 2) + 4 * C c)) := by
      rw [hg_A, hA_mod]; simp only [C_sub, C_mul, C_pow, C_ofNat, C_1]; ring
    rw [hdiff]; exact dvd_add h1_dvd (dvd_mul_right _ _)
  have hc_zero := eq_zero_of_dvd_of_natDegree_lt hdvd_c (by rw [natDegree_C, hf]; decide)
  have hev : 1 - 4 * c ^ 2 = 0 := by simpa using congrArg (eval 0) hc_zero
  rcases mul_eq_zero.mp (by linarith only [hev] : (2 * c - 1) * (2 * c + 1) = 0) with h | h
  · left; rw [hg_A, show c = 1 / 2 by linarith]; rfl
  · right; rw [hg_A, show c = -1 / 2 by linarith]; rfl

private lemma deg_two_four_two_two_impossible {w u K cA dA cB dB : ℚ}
    (hu : u ≠ 0) (hK : K ≠ 0)
    (hdA_sq : dA ^ 2 = (w - u) ^ 2 + u ^ 2) (hcA_sq : cA ^ 2 = 2 * dA - 2 * w + 2 * u)
    (hrelA : (dA - w) ^ 2 + cA ^ 2 * w = 2 * u ^ 2)
    (hcB_sq : cB ^ 2 = 2 * dB - 2 * w - 2 * u) (hrelB : (dB - w) ^ 2 + cB ^ 2 * w = 2 * u ^ 2)
    (hUV : -2 * K ^ 2 * ((dA - w) * (dB - w) - cA * cB * w) *
        (cA * (dB - w) + cB * (dA - w)) = 0)
    (hUV_eq : 1 - K ^ 2 * (((dA - w) * (dB - w) - cA * cB * w) ^ 2 -
        (cA * (dB - w) + cB * (dA - w)) ^ 2 * w) = 0) : False := by
  set U : ℚ := (dA - w) * (dB - w) - cA * cB * w
  set V : ℚ := cA * (dB - w) + cB * (dA - w)
  have hUV0 : U = 0 ∨ V = 0 := mul_eq_zero.mp
    ((mul_eq_zero.mp (by linarith only [hUV] : (-2 * K ^ 2) * (U * V) = 0)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hK)))
  have hdA' : (dA - w) ^ 2 = 2 * u ^ 2 - cA ^ 2 * w := by linarith only [hrelA]
  have hdB' : (dB - w) ^ 2 = 2 * u ^ 2 - cB ^ 2 * w := by linarith only [hrelB]
  have h2u2 : 2 * u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  rcases hUV0 with hU0 | hV0
  · have hw_neg_lt : w < 0 := by
      have hK2V2w : -(K ^ 2 * V ^ 2 * w) = 1 := by rw [hU0] at hUV_eq; linarith only [hUV_eq]
      have hnonneg : 0 ≤ K ^ 2 * V ^ 2 := by positivity
      nlinarith only [hK2V2w, hnonneg]
    have hprod : (dA - w) * (dB - w) = cA * cB * w := by dsimp [U] at hU0; linarith only [hU0]
    have hprod_sq : (dA - w) ^ 2 * (dB - w) ^ 2 = cA ^ 2 * cB ^ 2 * w ^ 2 := by
      linear_combination ((dA - w) * (dB - w) + cA * cB * w) * hprod
    rw [hdA', hdB'] at hprod_sq
    have hkey : 2 * u ^ 2 * (2 * u ^ 2 - w * (cA ^ 2 + cB ^ 2)) = 0 := by
      linear_combination hprod_sq
    have hw_sum : w * (cA ^ 2 + cB ^ 2) = 2 * u ^ 2 := by
      linarith only [(mul_eq_zero.mp hkey).resolve_left h2u2]
    have hle : w * (cA ^ 2 + cB ^ 2) ≤ 0 := by
      have hnonneg : 0 ≤ cA ^ 2 + cB ^ 2 := by positivity
      nlinarith only [hw_neg_lt, hnonneg]
    have hpos : 0 < 2 * u ^ 2 := by positivity
    linarith only [hw_sum, hle, hpos]
  · have hV_eq : cA * (dB - w) = -(cB * (dA - w)) := by dsimp [V] at hV0; linarith only [hV0]
    have hV_sq : cA ^ 2 * (dB - w) ^ 2 = cB ^ 2 * (dA - w) ^ 2 := by
      linear_combination (cA * (dB - w) - cB * (dA - w)) * hV_eq
    rw [hdA', hdB'] at hV_sq
    have hcA_cB : cA ^ 2 = cB ^ 2 := by
      linarith only [(mul_eq_zero.mp (by linear_combination hV_sq :
        2 * u ^ 2 * (cA ^ 2 - cB ^ 2) = 0)).resolve_left h2u2]
    have hd_diff : dB - dA = 2 * u := by linarith only [hcA_sq, hcB_sq, hcA_cB]
    have hd_sum : (dB - dA) * (dA + dB - 2 * w) = 0 := by
      linear_combination hdB' - hdA' + w * hcA_cB
    have hd_add : dA + dB = 2 * w := by
      have hne : dB - dA ≠ 0 := by rw [hd_diff]; exact mul_ne_zero (by norm_num) hu
      linarith only [(mul_eq_zero.mp hd_sum).resolve_left hne]
    have hdA_val : dA = w - u := by linarith only [hd_diff, hd_add]
    have hu2 : u ^ 2 = 0 := by rw [hdA_val] at hdA_sq; linarith only [hdA_sq]
    exact hu (sq_eq_zero_iff.mp hu2)

/-- Section 3.5 (`deg f = 2, deg g = 4`): every solution has `g = ±(f^2 ± 2f + 2)/2`,
which comes from `quarticSol11` composed with `f`. -/
theorem quartic_deg_two_four_classification {f g : ℚ[X]}
    (hsol : IsQuarticCongSol f g) (hf : f.natDegree = 2) (hg : g.natDegree = 4) :
    g = C (1 / 2 : ℚ) * (f ^ 2 + 2 * f + 2) ∨
      g = C (-1 / 2 : ℚ) * (f ^ 2 + 2 * f + 2) ∨
      g = C (1 / 2 : ℚ) * (f ^ 2 - 2 * f + 2) ∨
      g = C (-1 / 2 : ℚ) * (f ^ 2 - 2 * f + 2) := by
  obtain ⟨v, a₂, a₀, K, f₁, g₁, pA, pB, rfl, rfl, ha₂_ne, hf₁_eq, hf₁_deg, _, h1_dvd,
    hK_ne, hpA_m, hpB_m, hpA_dvd, hpB_dvd, hg₁_fac, ⟨ka, hka⟩, ⟨kb, hkb⟩, _, _, hdeg_sum⟩ :=
    deg_two_factor_quarticCongSol hsol hf
  rcases show (ka = 2 ∧ kb = 0) ∨ (ka = 0 ∧ kb = 2) ∨ (ka = 1 ∧ kb = 1) by omega with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hpB1 : pB = 1 := eq_one_of_monic_natDegree_zero hpB_m (by omega)
    have hA_deg : (quarticA (affineSub 1 v f)).natDegree = 4 := by
      rw [natDegree_quarticA (by omega), hf₁_deg]
    obtain ⟨cA, _, hpA_eq⟩ :=
      natDegree_eq_zero_of_dvd_of_natDegree_eq (quarticA_ne_zero _) hpA_dvd (by rw [hA_deg]; omega)
    have hg₁_A : affineSub 1 v g = C (K * cA) * quarticA (affineSub 1 v f) := by
      rw [hg₁_fac, hpB1, mul_one, hpA_eq, ← mul_assoc, ← C_mul]
    have hg_A : g = C (K * cA) * quarticA f := by
      have hback := congrArg (affineSub 1 (-v)) hg₁_A
      rw [affineSub_one_neg_cancel v g] at hback; rw [hback]; dsimp [quarticA]
      simp only [affineSub_mul, affineSub_C, affineSub_add, affineSub_sub, affineSub_pow,
        affineSub_ofNat, affineSub_one_neg_cancel v f]
    rcases quartic_deg_two_four_case_A hsol hf hg_A with h | h
    · right; right; left; exact h
    · right; right; right; exact h
  · have hpA1 : pA = 1 := eq_one_of_monic_natDegree_zero hpA_m (by omega)
    have hB_deg : (quarticB (affineSub 1 v f)).natDegree = 4 := by
      rw [natDegree_quarticB (by omega), hf₁_deg]
    obtain ⟨cB, _, hpB_eq⟩ :=
      natDegree_eq_zero_of_dvd_of_natDegree_eq (quarticB_ne_zero _) hpB_dvd (by rw [hB_deg]; omega)
    have hg₁_B : affineSub 1 v g = C (K * cB) * quarticB (affineSub 1 v f) := by
      rw [hg₁_fac, hpA1, mul_one, hpB_eq, ← mul_assoc, ← C_mul]
    have hg_A : g = C (K * cB) * quarticA (-f) := by
      have hback := congrArg (affineSub 1 (-v)) hg₁_B
      rw [affineSub_one_neg_cancel v g] at hback; rw [hback, ← quarticB_neg]; dsimp [quarticB]
      simp only [affineSub_mul, affineSub_C, affineSub_add, affineSub_pow,
        affineSub_ofNat, affineSub_one_neg_cancel v f]; ring
    rcases quartic_deg_two_four_case_A hsol.neg_left (by simpa using hf) hg_A with h | h
    · left; simpa [show (-f) ^ 2 - 2 * (-f) + 2 = f ^ 2 + 2 * f + 2 by ring] using h
    · right; left; simpa [show (-f) ^ 2 - 2 * (-f) + 2 = f ^ 2 + 2 * f + 2 by ring] using h
  · exfalso
    set f₁ := affineSub 1 v f; set g₁ := affineSub 1 v g
    have hpB_dvd' : pB ∣ quarticB (C a₂ * X ^ 2 + C a₀) := by rwa [← hf₁_eq]
    have hpA_dvd' : pA ∣ quarticB (C (-a₂) * X ^ 2 + C (-a₀)) := by
      have hf_neg : C (-a₂) * X ^ 2 + C (-a₀) = -f₁ := by rw [hf₁_eq]; simp only [C_neg]; ring
      rwa [hf_neg, quarticB_neg]
    set cA : ℚ := pA.coeff 1; set dA : ℚ := pA.coeff 0
    set cB : ℚ := pB.coeff 1; set dB : ℚ := pB.coeff 0
    obtain ⟨hpB_eq, _, _, hcB_sq, hrelB⟩ :=
      monic_deg_two_dvd_quarticB_eqs ha₂_ne hpB_m (by omega) hpB_dvd'
    obtain ⟨hpA_eq, _, hdA_sq, hcA_sq, hrelA⟩ :=
      monic_deg_two_dvd_quarticB_eqs (neg_ne_zero.mpr ha₂_ne) hpA_m (by omega) hpA_dvd'
    change pA = X ^ 2 + C cA * X + C dA at hpA_eq
    change pB = X ^ 2 + C cB * X + C dB at hpB_eq
    rw [show (-a₀) / (-a₂) = a₀ / a₂ by field_simp [ha₂_ne],
      show (-a₂)⁻¹ = -a₂⁻¹ by field_simp [ha₂_ne]] at hdA_sq hcA_sq hrelA
    have hdvd_w : X ^ 2 + C (a₀ / a₂) ∣ 1 - g₁ ^ 2 := by
      have hfw : f₁ = C a₂ * (X ^ 2 + C (a₀ / a₂)) := by
        rw [hf₁_eq, mul_add, ← C_mul, mul_div_cancel₀ _ ha₂_ne]
      rw [hfw] at h1_dvd; exact dvd_trans (dvd_mul_left _ _) h1_dvd
    set w : ℚ := a₀ / a₂
    set U : ℚ := (dA - w) * (dB - w) - cA * cB * w
    set V : ℚ := cA * (dB - w) + cB * (dA - w)
    have hQ : pA * pB = (X ^ 2 + C w) *
        (X ^ 2 + C (cA + cB) * X + C (dA + dB - w + cA * cB)) + (C V * X + C U) := by
      rw [hpA_eq, hpB_eq]; dsimp [U, V]; simp only [C_add, C_sub, C_mul]; ring
    set Q₁ : ℚ[X] := C K * (X ^ 2 + C (cA + cB) * X + C (dA + dB - w + cA * cB))
    have hQ₁ : g₁ = (X ^ 2 + C w) * Q₁ + (C (K * V) * X + C (K * U)) := by
      rw [hg₁_fac, mul_assoc, hQ]; dsimp [Q₁]; simp only [C_mul]; ring
    have hlin_dvd :
        X ^ 2 + C w ∣ C (-2 * K ^ 2 * U * V) * X + C (1 - K ^ 2 * (U ^ 2 - V ^ 2 * w)) := by
      have hid : C (-2 * K ^ 2 * U * V) * X + C (1 - K ^ 2 * (U ^ 2 - V ^ 2 * w)) =
            (1 - g₁ ^ 2) + (X ^ 2 + C w) * (Q₁ * ((X ^ 2 + C w) * Q₁ +
              2 * (C (K * V) * X + C (K * U))) + C (K ^ 2 * V ^ 2)) := by
        rw [hQ₁]; simp only [C_sub, C_mul, C_pow, C_neg, C_ofNat, C_1]; ring
      rw [hid]; exact dvd_add hdvd_w (dvd_mul_right _ _)
    have ⟨hUV, hUV_eq⟩ := coeff_lin_zero <| eq_zero_of_dvd_of_natDegree_lt hlin_dvd (by
      have h1 := natDegree_lin_le (-2 * K ^ 2 * U * V) (1 - K ^ 2 * (U ^ 2 - V ^ 2 * w))
      have h2 : (X ^ 2 + C w).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; decide),
          natDegree_X_pow]
      omega)
    exact deg_two_four_two_two_impossible (inv_ne_zero ha₂_ne) hK_ne
      (by linear_combination hdA_sq) (by linear_combination hcA_sq)
      (by linear_combination hrelA) hcB_sq hrelB hUV hUV_eq

theorem quartic_deg_two_four_not_primitive {f g : ℚ[X]}
    (hsol : IsQuarticCongSol f g) (hf : f.natDegree = 2) (hg : g.natDegree = 4) :
    ¬ IsPrimitivePair f g := by
  intro hprim; have hnp := (isPrimitivePair_iff f g).mp hprim
  rcases quartic_deg_two_four_classification hsol hf hg with rfl | rfl | rfl | rfl
  · exact hnp ⟨X, C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2), f, by omega, by simp, by simp⟩
  · exact hnp ⟨X, C (-1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2), f, by omega, by simp, by simp⟩
  · exact hnp ⟨X, C (1 / 2 : ℚ) * (X ^ 2 - 2 * X + 2), f, by omega, by simp, by simp⟩
  · exact hnp ⟨X, C (-1 / 2 : ℚ) * (X ^ 2 - 2 * X + 2), f, by omega, by simp, by simp⟩

/-- Section 3.9 (`deg f = 2, deg g = 8`): every solution satisfies `g = ±(f^4 + 4)/4`,
which comes from `quarticSol12` composed with `f`. -/
theorem quartic_deg_two_eight_classification {f g : ℚ[X]}
    (hsol : IsQuarticCongSol f g) (hf : f.natDegree = 2) (hg : g.natDegree = 8) :
    g = C (1 / 4 : ℚ) * (f ^ 4 + 4) ∨ g = C (-1 / 4 : ℚ) * (f ^ 4 + 4) := by
  have hne : f ^ 4 + 4 ≠ 0 := by
    intro h0; have hev := congrArg (eval 0) h0
    simp only [eval_add, eval_pow, eval_ofNat, eval_zero] at hev
    nlinarith [sq_nonneg (f.eval 0 ^ 2)]
  have h4_deg : (f ^ 4 + 4 : ℚ[X]).natDegree = 8 := by
    have hlt : (4 : ℚ[X]).natDegree < (f ^ 4).natDegree := by
      rw [← C_ofNat 4, natDegree_C, natDegree_pow f 4, hf]; decide
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow f 4, hf]
  obtain ⟨c, _, hg_eq⟩ :=
    natDegree_eq_zero_of_dvd_of_natDegree_eq hne hsol.dvd_quartic_add_four (by omega)
  have hdvd_c : f ∣ C (4 - 64 * c ^ 2) := by
    have hdiff : C (4 - 64 * c ^ 2) =
        (4 - 4 * g ^ 2) + f * (4 * C c ^ 2 * f ^ 3 * (f ^ 4 + 8)) := by
      rw [hg_eq]; simp only [C_sub, C_mul, C_pow, C_ofNat]; ring
    rw [hdiff]; exact dvd_add hsol.dvd_four_sub_four_sq (dvd_mul_right _ _)
  have hc_zero := eq_zero_of_dvd_of_natDegree_lt hdvd_c (by rw [natDegree_C, hf]; decide)
  have hev : 4 - 64 * c ^ 2 = 0 := by simpa using congrArg (eval 0) hc_zero
  rcases mul_eq_zero.mp (by linarith only [hev] : (4 * c - 1) * (4 * c + 1) = 0) with h | h
  · left; exact hg_eq.trans (by rw [show c = 1 / 4 by linarith])
  · right; exact hg_eq.trans (by rw [show c = -1 / 4 by linarith])

theorem quartic_deg_two_eight_not_primitive {f g : ℚ[X]}
    (hsol : IsQuarticCongSol f g) (hf : f.natDegree = 2) (hg : g.natDegree = 8) :
    ¬ IsPrimitivePair f g := by
  intro hprim; have hnp := (isPrimitivePair_iff f g).mp hprim
  rcases quartic_deg_two_eight_classification hsol hf hg with rfl | rfl
  · exact hnp ⟨X, C (1 / 4 : ℚ) * (X ^ 4 + 4), f, by omega, by simp, by simp⟩
  · exact hnp ⟨X, C (-1 / 4 : ℚ) * (X ^ 4 + 4), f, by omega, by simp, by simp⟩

/-- Complete non-existence of non-trivial quartic congruence solutions with `deg f = 2` and
`1 ≤ deg g`. -/
theorem quartic_deg_two_no_nontrivial {f g : ℚ[X]}
    (h : IsNonTrivialQuarticSol f g) (hf : f.natDegree = 2) (hg : 1 ≤ g.natDegree) : False := by
  have hle : g.natDegree ≤ 8 := by have := h.isQuarticCongSol.natDegree_le_four_mul; omega
  interval_cases hdeg : g.natDegree
  · exact quartic_deg_two_one_impossible ⟨f, g, h.isQuarticCongSol, hf, hdeg⟩
  · exact quartic_deg_two_two_impossible ⟨f, g, h.isQuarticCongSol, hf, hdeg⟩
  · exact quartic_deg_two_three_impossible ⟨f, g, h.isQuarticCongSol, hf, hdeg⟩
  · exact quartic_deg_two_four_not_primitive h.isQuarticCongSol hf hdeg h.isPrimitivePair
  · exact quartic_deg_two_five_impossible ⟨f, g, h.isQuarticCongSol, hf, hdeg⟩
  · exact quartic_deg_two_six_impossible ⟨f, g, h.isQuarticCongSol, hf, hdeg⟩
  · exact quartic_deg_two_seven_impossible ⟨f, g, h.isQuarticCongSol, hf, hdeg⟩
  · exact quartic_deg_two_eight_not_primitive h.isQuarticCongSol hf hdeg h.isPrimitivePair

/-! ## Source Discrepancy Counterexamples for Sections 3.5 and 3.9 -/

/-- Counterexample showing that the imprimitive degree-`(2, 4)` solution
`(X ^ 2, (X ^ 4 + 2 * X ^ 2 + 2) / 2)` satisfies the `S₁(2, 4)` equations with `b₄ = 1 / 2 ≠ 0`,
while the Gröbner-basis polynomials `H₁₅` and `H₃₉₅` take nonzero values `1 / 64` and `9 / 8`. -/
theorem quartic_24_S1_counterexample :
    let f : ℚ[X] := X ^ 2
    let g : ℚ[X] := C (1 / 2 : ℚ) * (X ^ 4 + 2 * X ^ 2 + 2)
    let a₂ : ℚ := f.coeff 2; let a₀ : ℚ := f.coeff 0
    let b₄ : ℚ := g.coeff 4; let b₃ : ℚ := g.coeff 3
    let b₂ : ℚ := g.coeff 2; let b₁ : ℚ := g.coeff 1; let b₀ : ℚ := g.coeff 0
    let h15 : ℚ :=
      b₄ ^ 6 * (b₂ ^ 4 - 8 * b₀ * b₄ * b₂ ^ 2 + 16 * b₀ ^ 2 * b₄ ^ 2 - 20 * b₄ ^ 2) *
        (b₂ ^ 4 - 8 * b₀ * b₄ * b₂ ^ 2 + 16 * b₀ ^ 2 * b₄ ^ 2 - 5 * b₄ ^ 2)
    let h395 : ℚ :=
      -b₄ ^ 2 * (25 * a₂ ^ 8 * b₃ ^ 2 - 25 * a₂ ^ 8 * b₂ * b₄ + 256 * b₂ * b₄ ^ 5)
    IsQuarticCongSol f g ∧ f.natDegree = 2 ∧ g.natDegree = 4 ∧
      b₄ ≠ 0 ∧ a₂ * b₁ - a₀ * b₃ = 0 ∧ h15 ≠ 0 ∧ h395 ≠ 0 := by
  intro f g a₂ a₀ b₄ b₃ b₂ b₁ b₀ h15 h395
  have hsol : IsQuarticCongSol f g := by
    refine (isQuarticCongSol_iff f g).mpr ⟨pow_ne_zero 2 X_ne_zero, ?_, ⟨-8, ?_⟩⟩
    · intro h0; have hev := congrArg (eval 0) h0; norm_num [g] at hev
    · dsimp [f, g]
      have h1 : (4 : ℚ[X]) * (C (1 / 2 : ℚ)) ^ 2 = 1 := by
        rw [← C_ofNat 4, ← C_pow, ← C_mul, show (4 : ℚ) * (1 / 2) ^ 2 = 1 by norm_num, C_1]
      have h2 : (-8 : ℚ[X]) * C (1 / 2 : ℚ) = -4 := by
        rw [show (-8 : ℚ[X]) = -(C (8 : ℚ)) by rw [C_ofNat], neg_mul, ← C_mul,
          show (8 : ℚ) * (1 / 2) = 4 by norm_num, C_ofNat]
      calc (X ^ 2) ^ 4 - 4 * (C (1 / 2 : ℚ) * (X ^ 4 + 2 * X ^ 2 + 2)) ^ 2 + 4
          = X ^ 8 - (4 * (C (1 / 2 : ℚ)) ^ 2) * (X ^ 4 + 2 * X ^ 2 + 2) ^ 2 + 4 := by ring
        _ = -4 * X ^ 2 * (X ^ 4 + 2 * X ^ 2 + 2) := by rw [h1]; ring
        _ = X ^ 2 * (C (1 / 2 : ℚ) * (X ^ 4 + 2 * X ^ 2 + 2)) * (-8) := by rw [← h2]; ring
  have hg_eq : g = C (1 / 2 : ℚ) * X ^ 4 + C 1 * X ^ 2 + C 1 := by
    dsimp [g]
    have h2 : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
      rw [← C_ofNat 2, ← C_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, C_1]
    calc C (1 / 2 : ℚ) * (X ^ 4 + 2 * X ^ 2 + 2)
        = C (1 / 2 : ℚ) * X ^ 4 + (C (1 / 2 : ℚ) * 2) * X ^ 2 + C (1 / 2 : ℚ) * 2 := by ring
      _ = C (1 / 2 : ℚ) * X ^ 4 + C 1 * X ^ 2 + C 1 := by rw [h2, C_1]
  have hf_deg : f.natDegree = 2 := by dsimp [f]; rw [natDegree_X_pow]
  have hg_deg : g.natDegree = 4 := by
    rw [hg_eq, add_assoc, natDegree_add_eq_left_of_natDegree_lt,
      natDegree_C_mul_X_pow_eq (by norm_num) 4]
    refine (natDegree_add_le _ _).trans_lt ?_
    rw [C_1, one_mul, natDegree_X_pow, natDegree_one, natDegree_C_mul_X_pow_eq (by norm_num) 4]
    omega
  have hcf : a₂ = 1 ∧ a₀ = 0 := by dsimp [a₂, a₀, f]; simp
  have hcg : b₄ = 1 / 2 ∧ b₃ = 0 ∧ b₂ = 1 ∧ b₁ = 0 ∧ b₀ = 1 := by
    dsimp [b₄, b₃, b₂, b₁, b₀]; rw [hg_eq]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num
  refine ⟨hsol, hf_deg, hg_deg, ?_, ?_, ?_, ?_⟩ <;>
    [rw [hcg.1]; rw [hcf.1, hcf.2, hcg.2.2.2.1, hcg.2.1];
      (dsimp [h15]; rw [hcg.1, hcg.2.2.1, hcg.2.2.2.2]);
      (dsimp [h395]; rw [hcf.1, hcg.1, hcg.2.1, hcg.2.2.1])] <;> norm_num

/-- Counterexample showing that for `f = X ^ 2`, `±(f ^ 2 + f + 2) / 2` has degree `4 ≠ 8` and
fails to divide `f ^ 4 + 4`, whereas `(f ^ 4 + 4) / 4` is a degree-`8` quartic congruence
solution. -/
theorem quartic_28_formula_counterexample :
    let f : ℚ[X] := X ^ 2
    let gClaim : ℚ[X] := C (1 / 2 : ℚ) * (f ^ 2 + f + 2)
    let gSol : ℚ[X] := C (1 / 4 : ℚ) * (f ^ 4 + 4)
    f.natDegree = 2 ∧ gClaim.natDegree = 4 ∧ ¬ gClaim ∣ f ^ 4 + 4 ∧
      ¬ (-gClaim) ∣ f ^ 4 + 4 ∧ ¬ IsQuarticCongSol f gClaim ∧
      IsQuarticCongSol f gSol ∧ gSol.natDegree = 8 := by
  intro f gClaim gSol
  have hf_deg : f.natDegree = 2 := by dsimp [f]; rw [natDegree_X_pow]
  have hgC_eq : gClaim = C (1 / 2 : ℚ) * (X ^ 4 + X ^ 2 + 2) := by dsimp [gClaim, f]; ring
  have hgC_deg : gClaim.natDegree = 4 := by
    rw [hgC_eq, natDegree_C_mul (by norm_num), add_assoc, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_X_pow]
    · refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_X_pow, ← C_ofNat 2, natDegree_C, natDegree_X_pow]; omega
  have hnot_dvd : ¬ gClaim ∣ f ^ 4 + 4 := by
    intro hdvd
    have hq_dvd : (X ^ 4 + X ^ 2 + 2 : ℚ[X]) ∣ X ^ 8 + 4 := by
      rcases hdvd with ⟨q, hq⟩; refine ⟨C (1 / 2 : ℚ) * q, ?_⟩
      calc X ^ 8 + 4 = f ^ 4 + 4 := by dsimp [f]; ring
        _ = gClaim * q := hq
        _ = (X ^ 4 + X ^ 2 + 2) * (C (1 / 2 : ℚ) * q) := by rw [hgC_eq]; ring
    have hdvd_rem : (X ^ 4 + X ^ 2 + 2 : ℚ[X]) ∣ 3 * X ^ 2 + 6 := by
      rw [show (X ^ 8 + 4 : ℚ[X]) = (X ^ 4 - X ^ 2 - 1) * (X ^ 4 + X ^ 2 + 2) + (3 * X ^ 2 + 6)
        by ring] at hq_dvd
      exact (dvd_add_right (dvd_mul_left _ _)).mp hq_dvd
    have hdeg_div : (X ^ 4 + X ^ 2 + 2 : ℚ[X]).natDegree = 4 := by
      rw [← natDegree_C_mul (by norm_num : (1 / 2 : ℚ) ≠ 0), ← hgC_eq, hgC_deg]
    have hdeg_rem : (3 * X ^ 2 + 6 : ℚ[X]).natDegree < 4 := by
      refine (natDegree_add_le _ _).trans_lt ?_
      rw [← C_ofNat 3, ← C_ofNat 6, natDegree_C_mul_X_pow_eq (by norm_num) 2, natDegree_C]; omega
    have hzero := eq_zero_of_dvd_of_natDegree_lt hdvd_rem (by rw [hdeg_div]; exact hdeg_rem)
    have hev := congrArg (eval 0) hzero; norm_num at hev
  have hnot_neg_dvd : ¬ (-gClaim) ∣ f ^ 4 + 4 := fun h => hnot_dvd (neg_dvd.mp h)
  have hnot_sol : ¬ IsQuarticCongSol f gClaim := fun h => hnot_dvd h.dvd_quartic_add_four
  have hgS_eq : gSol = C (1 / 4 : ℚ) * (X ^ 8 + 4) := by dsimp [gSol, f]; ring
  have hgS_deg : gSol.natDegree = 8 := by
    rw [hgS_eq, natDegree_C_mul (by norm_num), natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_X_pow]
    · rw [← C_ofNat 4, natDegree_C, natDegree_X_pow]; decide
  exact ⟨hf_deg, hgC_deg, hnot_dvd, hnot_neg_dvd, hnot_sol,
    isQuarticCongSol_quarter_quarticAddFour (pow_ne_zero 2 X_ne_zero), hgS_deg⟩

/-! ## Section 3.10: The Case $\deg f = 3, \deg g = 2$ -/

/-- The unique primitive quartic congruence solution with degrees `(3, 2)` up to sign changes
and affine substitution: `(4 * X * (X ^ 2 - X + 1), 2 * X ^ 2 - 2 * X + 1)`. -/
@[expose] noncomputable def quarticSol32 : ℚ[X] × ℚ[X] :=
  (4 * X * (X ^ 2 - X + 1), 2 * X ^ 2 - 2 * X + 1)

lemma quarticSol32_def : quarticSol32 = (4 * X * (X ^ 2 - X + 1), 2 * X ^ 2 - 2 * X + 1) := rfl

private lemma quarticSol32_1_eq :
    quarticSol32.1 = C 4 * X ^ 3 + C (-4) * X ^ 2 + C 4 * X + C 0 := by
  dsimp [quarticSol32]; simp only [C_neg, C_ofNat, C_0]; ring

private lemma quarticSol32_2_eq : quarticSol32.2 = C 2 * X ^ 2 + C (-2) * X + C 1 := by
  dsimp [quarticSol32]; simp only [C_neg, C_ofNat, C_1]; ring

private lemma affineSub_quarticSol32_1 (u v : ℚ) :
    affineSub u v quarticSol32.1 =
      C (4 * u ^ 3) * X ^ 3 + C (4 * u ^ 2 * (3 * v - 1)) * X ^ 2 +
        C (4 * u * (3 * v ^ 2 - 2 * v + 1)) * X + C (4 * (v ^ 3 - v ^ 2 + v)) := by
  dsimp [quarticSol32]
  simp only [affineSub_mul, affineSub_add, affineSub_sub, affineSub_pow,
    affineSub_one, affineSub_ofNat, affineSub_X, C_add, C_sub, C_mul, C_pow, C_ofNat, C_1]; ring

private lemma affineSub_quarticSol32_2 (u v : ℚ) :
    affineSub u v quarticSol32.2 =
      C (2 * u ^ 2) * X ^ 2 + C (4 * u * v - 2 * u) * X + C (2 * v ^ 2 - 2 * v + 1) := by
  dsimp [quarticSol32]
  simp only [affineSub_add, affineSub_sub, affineSub_mul, affineSub_pow,
    affineSub_one, affineSub_ofNat, affineSub_X, C_add, C_sub, C_mul, C_pow, C_ofNat, C_1]; ring

theorem isQuarticCongSol_quarticSol32 : IsQuarticCongSol quarticSol32.1 quarticSol32.2 := by
  refine (isQuarticCongSol_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · intro h0; have hev := congrArg (eval 1) h0; norm_num [quarticSol32] at hev
  · intro h0; have hev := congrArg (eval 0) h0; norm_num [quarticSol32] at hev
  · refine ⟨4 * (8 * X ^ 7 - 16 * X ^ 6 + 28 * X ^ 5 - 20 * X ^ 4 + 14 * X ^ 3 + X + 1), ?_⟩
    dsimp [quarticSol32]; ring

theorem isPrimitivePair_quarticSol32 : IsPrimitivePair quarticSol32.1 quarticSol32.2 :=
  isPrimitivePair_of_coprime_natDegree (by
    rw [quarticSol32_1_eq, quarticSol32_2_eq, natDegree_cubic_eq (by norm_num),
      natDegree_quad_eq (by norm_num)]; decide)

theorem quarticL_quarticSol32 :
    quarticL quarticSol32.1 quarticSol32.2 =
      8 * X ^ 7 - 16 * X ^ 6 + 28 * X ^ 5 - 20 * X ^ 4 + 14 * X ^ 3 + X + 1 := by
  refine quarticL_eq_of_mul isQuarticCongSol_quarticSol32 ?_; dsimp [quarticSol32]; ring

private lemma deg_three_two_G_system {a₃ a₁ a₀ b₂ b₁ b₀ : ℚ}
    (f₁ g₁ : ℚ[X]) (hf₁_deg : f₁.natDegree = 3)
    (hf₁_eq : f₁ = C a₃ * X ^ 3 + C a₁ * X + C a₀)
    (hg₁_eq : g₁ = C b₂ * X ^ 2 + C b₁ * X + C b₀)
    (h4_dvd : f₁ ∣ 4 - 4 * g₁ ^ 2) :
    a₃ * b₀ ^ 2 - 2 * a₀ * b₁ * b₂ - a₃ = 0 ∧
      -a₀ * b₂ ^ 2 - 2 * a₁ * b₁ * b₂ + 2 * a₃ * b₀ * b₁ = 0 ∧
      a₃ * b₁ ^ 2 - a₁ * b₂ ^ 2 + 2 * a₃ * b₀ * b₂ = 0 := by
  set G₀ : ℚ := a₃ * b₀ ^ 2 - 2 * a₀ * b₁ * b₂ - a₃
  set G₁ : ℚ := -a₀ * b₂ ^ 2 - 2 * a₁ * b₁ * b₂ + 2 * a₃ * b₀ * b₁
  set G₂ : ℚ := a₃ * b₁ ^ 2 - a₁ * b₂ ^ 2 + 2 * a₃ * b₀ * b₂
  have hid :
      C (-4 * G₂) * X ^ 2 + C (-4 * G₁) * X + C (-4 * G₀) =
        C a₃ * (4 - 4 * g₁ ^ 2) + 4 * (C (b₂ ^ 2) * X + C (2 * b₁ * b₂)) * f₁ := by
    rw [hf₁_eq, hg₁_eq]; dsimp [G₀, G₁, G₂]
    simp only [C_add, C_sub, C_mul, C_pow, C_neg, C_ofNat]; ring
  have hG_dvd : f₁ ∣ C (-4 * G₂) * X ^ 2 + C (-4 * G₁) * X + C (-4 * G₀) := by
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_right h4_dvd _) (dvd_mul_left _ _)
  have hG_zero := eq_zero_of_dvd_of_natDegree_lt hG_dvd
    ((natDegree_quad_le (-4 * G₂) (-4 * G₁) (-4 * G₀)).trans_lt (by omega))
  have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hG_zero
  have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) hG_zero
  have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) hG_zero
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2]⟩

private lemma deg_three_two_branch2_rem {a₃ a₁ a₀ c₂ c₁ c₀ : ℚ} (hc₂_ne : c₂ ≠ 0)
    (f₁ g₂ : ℚ[X]) (hf₁_eq : f₁ = C a₃ * X ^ 3 + C a₁ * X + C a₀)
    (hg₂_eq : g₂ = C c₂ * X ^ 2 + C c₁ * X + C c₀) (hg₂_deg : g₂.natDegree = 2)
    (hc₀_eq : c₀ * c₂ = c₂ - 2 * c₁ ^ 2)
    (ha₁_rel : a₁ * c₂ ^ 2 = a₃ * (2 * c₂ - 3 * c₁ ^ 2))
    (ha₀_rel : a₀ * c₂ ^ 3 = -2 * a₃ * c₁ * (c₂ - c₁ ^ 2))
    (hg₂_dvd_f₁ : g₂ ∣ f₁ ^ 4 + 4) :
    3 * a₃ ^ 4 * c₁ * c₂ * (2 * c₂ - 9 * c₁ ^ 2) = 0 ∧
      a₃ ^ 4 * (c₂ ^ 2 - 15 * c₁ ^ 2 * c₂ + 27 * c₁ ^ 4) + 4 * c₂ ^ 8 = 0 := by
  set L : ℚ[X] := C c₂ * X - C c₁; set A : ℚ[X] := C (a₃ * c₂) * X - C (a₃ * c₁)
  set r₂ : ℚ[X] := C (-3 * c₁ * c₂) * X + C (3 * c₁ ^ 2 - c₂)
  set F₁₀ : ℚ := 3 * c₁ * c₂ * (2 * c₂ - 9 * c₁ ^ 2)
  set F₀₀ : ℚ := c₂ ^ 2 - 15 * c₁ ^ 2 * c₂ + 27 * c₁ ^ 4
  set F₁' : ℚ := a₃ ^ 4 * F₁₀; set F₀' : ℚ := a₃ ^ 4 * F₀₀ + 4 * c₂ ^ 8
  have hcg₂ : C c₂ * g₂ = C (c₂ ^ 2) * X ^ 2 + C (c₁ * c₂) * X + C (c₂ - 2 * c₁ ^ 2) := by
    rw [hg₂_eq, mul_add, mul_add, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul, ← C_mul,
      ← sq, mul_comm c₂ c₁, mul_comm c₂ c₀, hc₀_eq]
  have hf₁_red : C (c₂ ^ 2) * f₁ = g₂ * A + C a₃ * L := by
    have hmul : C c₂ * (C (c₂ ^ 2) * f₁) = C c₂ * (g₂ * A + C a₃ * L) := by
      rw [← mul_assoc, ← C_mul, show c₂ * c₂ ^ 2 = c₂ ^ 3 by ring,
        show C c₂ * (g₂ * A + C a₃ * L) = (C c₂ * g₂) * A + C c₂ * (C a₃ * L) by ring,
        hcg₂, hf₁_eq]
      have ha₁' : C (c₂ ^ 2 * a₁) = C (a₃ * (2 * c₂ - 3 * c₁ ^ 2)) := by rw [mul_comm, ha₁_rel]
      have ha₀' : C (c₂ ^ 3 * a₀) = C (-2 * a₃ * c₁ * (c₂ - c₁ ^ 2)) := by rw [mul_comm, ha₀_rel]
      calc C (c₂ ^ 3) * (C a₃ * X ^ 3 + C a₁ * X + C a₀)
          = C c₂ ^ 3 * C a₃ * X ^ 3 + C c₂ * C (c₂ ^ 2 * a₁) * X + C (c₂ ^ 3 * a₀) := by
            simp only [C_pow, C_mul]; ring
        _ = C c₂ ^ 3 * C a₃ * X ^ 3 + C c₂ * C (a₃ * (2 * c₂ - 3 * c₁ ^ 2)) * X +
              C (-2 * a₃ * c₁ * (c₂ - c₁ ^ 2)) := by rw [ha₁', ha₀']
        _ = (C (c₂ ^ 2) * X ^ 2 + C (c₁ * c₂) * X + C (c₂ - 2 * c₁ ^ 2)) * A +
              C c₂ * (C a₃ * L) := by
            dsimp [A, L]; simp only [C_sub, C_mul, C_pow, C_neg, C_ofNat]; ring
    exact mul_left_cancel₀ (C_ne_zero.mpr hc₂_ne) hmul
  have hr₂_sq1 : L ^ 2 = C c₂ * g₂ + r₂ := by
    rw [hcg₂]; dsimp [L, r₂]; simp only [C_sub, C_mul, C_pow, C_neg, C_ofNat]; ring
  have hr₂_sq2 : r₂ ^ 2 = C (9 * c₁ ^ 2 * c₂) * g₂ + (C F₁₀ * X + C F₀₀) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hc₂_ne)
    rw [mul_add, ← mul_assoc (C c₂), mul_comm (C c₂) (C (9 * c₁ ^ 2 * c₂)), mul_assoc, hcg₂]
    dsimp [r₂, F₁₀, F₀₀]; simp only [C_add, C_sub, C_mul, C_pow, C_neg, C_ofNat]; ring
  set Q₂ : ℚ[X] := C (c₂ ^ 2) * g₂ + 2 * C c₂ * r₂ + C (9 * c₁ ^ 2 * c₂)
  have hL4 : L ^ 4 = g₂ * Q₂ + (C F₁₀ * X + C F₀₀) := by
    calc L ^ 4 = (C c₂ * g₂ + r₂) ^ 2 := by rw [← hr₂_sq1]; ring
      _ = g₂ * (C (c₂ ^ 2) * g₂ + 2 * C c₂ * r₂) + r₂ ^ 2 := by rw [C_pow]; ring
      _ = g₂ * Q₂ + (C F₁₀ * X + C F₀₀) := by rw [hr₂_sq2]; dsimp [Q₂]; ring
  set Q₁ : ℚ[X] := A * (g₂ ^ 3 * A ^ 3 + 4 * g₂ ^ 2 * A ^ 2 * (C a₃ * L) +
      6 * g₂ * A * (C a₃ * L) ^ 2 + 4 * (C a₃ * L) ^ 3)
  set Q : ℚ[X] := Q₁ + C (a₃ ^ 4) * Q₂
  have hrem8 : C (c₂ ^ 8) * (f₁ ^ 4 + 4) = g₂ * Q + (C F₁' * X + C F₀') := by
    have hbin : (g₂ * A + C a₃ * L) ^ 4 = g₂ * Q₁ + C (a₃ ^ 4) * L ^ 4 := by
      dsimp [Q₁]; rw [C_pow]; ring
    have hrem_c : C (a₃ ^ 4) * (C F₁₀ * X + C F₀₀) + 4 * C (c₂ ^ 8) = C F₁' * X + C F₀' := by
      dsimp [F₁', F₀']; simp only [C_add, C_mul, C_ofNat]; ring
    calc C (c₂ ^ 8) * (f₁ ^ 4 + 4)
        = (C (c₂ ^ 2) * f₁) ^ 4 + 4 * C (c₂ ^ 8) := by
          rw [mul_pow, ← C_pow, show (c₂ ^ 2) ^ 4 = c₂ ^ 8 by ring]; ring
      _ = g₂ * Q₁ + C (a₃ ^ 4) * L ^ 4 + 4 * C (c₂ ^ 8) := by rw [hf₁_red, hbin]
      _ = g₂ * (Q₁ + C (a₃ ^ 4) * Q₂) + (C (a₃ ^ 4) * (C F₁₀ * X + C F₀₀) + 4 * C (c₂ ^ 8)) := by
          rw [hL4]; ring
      _ = g₂ * Q + (C F₁' * X + C F₀') := by rw [hrem_c]
  have hF_dvd : g₂ ∣ C F₁' * X + C F₀' := by
    have hdvd8 : g₂ ∣ C (c₂ ^ 8) * (f₁ ^ 4 + 4) := dvd_mul_of_dvd_right hg₂_dvd_f₁ _
    rw [hrem8] at hdvd8; exact (dvd_add_right (dvd_mul_right g₂ Q)).mp hdvd8
  have hzero := coeff_lin_zero <| eq_zero_of_dvd_of_natDegree_lt hF_dvd
    ((natDegree_lin_le F₁' F₀').trans_lt (by rw [hg₂_deg]; decide))
  refine ⟨?_, ?_⟩ <;> [linear_combination hzero.1; linear_combination hzero.2]

/-- Complete classification of quartic congruence solutions with `deg f = 3` and `deg g = 2`:
up to signs `(±f, ±g)`, every solution is affine equivalent to `quarticSol32`. -/
theorem quartic_deg_three_two_classification {f g : ℚ[X]}
    (hsol : IsQuarticCongSol f g) (hf : f.natDegree = 3) (hg : g.natDegree = 2) :
    ∃ sf sg : ℚ, sf ∈ ({1, -1} : Set ℚ) ∧ sg ∈ ({1, -1} : Set ℚ) ∧
      AffineEquivSol (C sf * f) (C sg * g) quarticSol32.1 quarticSol32.2 := by
  obtain ⟨v, hv⟩ := exists_affine_shift_isDepressed f
  set f₁ : ℚ[X] := affineSub 1 v f; set g₁ : ℚ[X] := affineSub 1 v g
  have hsol₁ : IsQuarticCongSol f₁ g₁ := hsol.affineSub 1 v one_ne_zero
  have hf₁_deg : f₁.natDegree = 3 := by simp [f₁, affineSub_natDegree one_ne_zero, hf]
  have hg₁_deg : g₁.natDegree = 2 := by simp [g₁, affineSub_natDegree one_ne_zero, hg]
  set a₃ : ℚ := f₁.coeff 3; set a₁ : ℚ := f₁.coeff 1; set a₀ : ℚ := f₁.coeff 0
  set b₂ : ℚ := g₁.coeff 2; set b₁ : ℚ := g₁.coeff 1; set b₀ : ℚ := g₁.coeff 0
  have ha₃_ne : a₃ ≠ 0 := by
    simpa [a₃, hf₁_deg] using coeff_natDegree_ne_zero (by omega : 1 ≤ f₁.natDegree)
  have hb₂_ne : b₂ ≠ 0 := by
    simpa [b₂, hg₁_deg] using coeff_natDegree_ne_zero (by omega : 1 ≤ g₁.natDegree)
  have hf₁_eq : f₁ = C a₃ * X ^ 3 + C a₁ * X + C a₀ := poly_depressed_deg_three_eq hf₁_deg hv
  have hg₁_eq : g₁ = C b₂ * X ^ 2 + C b₁ * X + C b₀ := poly_deg_two_eq hg₁_deg
  obtain ⟨hG₀, hG₁, hG₂⟩ :=
    deg_three_two_G_system f₁ g₁ hf₁_deg hf₁_eq hg₁_eq hsol₁.dvd_four_sub_four_sq
  have hb₀_sq : (b₀ * b₂ + 2 * b₁ ^ 2) ^ 2 - b₂ ^ 2 = 0 := by
    have h_elim : a₃ * b₂ * ((b₀ * b₂ + 2 * b₁ ^ 2) ^ 2 - b₂ ^ 2) =
        b₂ ^ 3 * (a₃ * b₀ ^ 2 - 2 * a₀ * b₁ * b₂ - a₃) -
          2 * b₁ * b₂ ^ 2 * (-a₀ * b₂ ^ 2 - 2 * a₁ * b₁ * b₂ + 2 * a₃ * b₀ * b₁) +
          4 * b₁ ^ 2 * b₂ * (a₃ * b₁ ^ 2 - a₁ * b₂ ^ 2 + 2 * a₃ * b₀ * b₂) := by ring
    rw [hG₀, hG₁, hG₂] at h_elim
    exact (mul_eq_zero.mp (by linarith only [h_elim] :
      a₃ * b₂ * ((b₀ * b₂ + 2 * b₁ ^ 2) ^ 2 - b₂ ^ 2) = 0)).resolve_left (mul_ne_zero ha₃_ne hb₂_ne)
  have hsg_exists : ∃ sg : ℚ, sg ∈ ({1, -1} : Set ℚ) ∧
      (sg * b₀) * (sg * b₂) + 2 * (sg * b₁) ^ 2 - (sg * b₂) = 0 := by
    rcases mul_eq_zero.mp (by linarith only [hb₀_sq] :
        (b₀ * b₂ + 2 * b₁ ^ 2 - b₂) * (b₀ * b₂ + 2 * b₁ ^ 2 + b₂) = 0) with h2 | h1
    · exact ⟨1, by simp, by linarith only [h2]⟩
    · exact ⟨-1, by simp, by linarith only [h1]⟩
  rcases hsg_exists with ⟨sg, hsg_mem, hbr2⟩
  set g₂ : ℚ[X] := C sg * g₁
  set c₂ : ℚ := sg * b₂; set c₁ : ℚ := sg * b₁; set c₀ : ℚ := sg * b₀
  have hsg_ne : sg ≠ 0 := by rcases hsg_mem with rfl | rfl <;> norm_num
  have hsg_sq : sg ^ 2 = 1 := by rcases hsg_mem with rfl | rfl <;> norm_num
  have hc₂_ne : c₂ ≠ 0 := mul_ne_zero hsg_ne hb₂_ne
  have hg₂_eq : g₂ = C c₂ * X ^ 2 + C c₁ * X + C c₀ := by
    dsimp [g₂, c₂, c₁, c₀]; rw [hg₁_eq]; simp only [C_mul]; ring
  have hc₀_eq : c₀ * c₂ = c₂ - 2 * c₁ ^ 2 := by linarith only [hbr2]
  have ha₁_rel : a₁ * c₂ ^ 2 = a₃ * (2 * c₂ - 3 * c₁ ^ 2) := by
    have h1 : sg ^ 2 * (a₃ * b₁ ^ 2 - a₁ * b₂ ^ 2 + 2 * a₃ * b₀ * b₂) = 0 := by rw [hG₂, mul_zero]
    have h2 : sg ^ 2 * (a₃ * b₁ ^ 2 - a₁ * b₂ ^ 2 + 2 * a₃ * b₀ * b₂) =
        a₃ * c₁ ^ 2 - a₁ * c₂ ^ 2 + 2 * a₃ * (c₀ * c₂) := by dsimp [c₂, c₁, c₀]; ring
    rw [h2, hc₀_eq] at h1; linarith only [h1]
  have ha₀_rel : a₀ * c₂ ^ 3 = -2 * a₃ * c₁ * (c₂ - c₁ ^ 2) := by
    have h3 : sg * (-a₀ * b₂ ^ 2 - 2 * a₁ * b₁ * b₂ + 2 * a₃ * b₀ * b₁) * b₂ +
        (-2 * sg * b₁) * (a₃ * b₁ ^ 2 - a₁ * b₂ ^ 2 + 2 * a₃ * b₀ * b₂) = 0 := by
      rw [hG₁, hG₂]; ring
    have h4 : sg * (-a₀ * b₂ ^ 2 - 2 * a₁ * b₁ * b₂ + 2 * a₃ * b₀ * b₁) * b₂ +
        (-2 * sg * b₁) * (a₃ * b₁ ^ 2 - a₁ * b₂ ^ 2 + 2 * a₃ * b₀ * b₂) =
        sg * (-a₀ * b₂ ^ 3 - 2 * a₃ * b₀ * b₁ * b₂ - 2 * a₃ * b₁ ^ 3) := by ring
    have h6 : sg ^ 2 * (-a₀ * c₂ ^ 3 - 2 * a₃ * c₁ * (c₀ * c₂) - 2 * a₃ * c₁ ^ 3) = 0 := by
      have h7 : -a₀ * c₂ ^ 3 - 2 * a₃ * c₁ * (c₀ * c₂) - 2 * a₃ * c₁ ^ 3 =
          sg ^ 3 * (-a₀ * b₂ ^ 3 - 2 * a₃ * b₀ * b₁ * b₂ - 2 * a₃ * b₁ ^ 3) := by
        dsimp [c₂, c₁, c₀]; ring
      rw [h7]; calc sg ^ 2 * (sg ^ 3 * (-a₀ * b₂ ^ 3 - 2 * a₃ * b₀ * b₁ * b₂ - 2 * a₃ * b₁ ^ 3))
          = sg ^ 4 * (sg * (-a₀ * b₂ ^ 3 - 2 * a₃ * b₀ * b₁ * b₂ - 2 * a₃ * b₁ ^ 3)) := by ring
        _ = 0 := by rw [← h4, h3, mul_zero]
    rw [hsg_sq, one_mul, hc₀_eq] at h6; linarith only [h6]
  have hg₂_dvd_f₁ : g₂ ∣ f₁ ^ 4 + 4 :=
    dvd_trans ⟨C sg⁻¹, by dsimp [g₂]; rw [mul_right_comm, ← C_mul,
      mul_inv_cancel₀ hsg_ne, C_1, one_mul]⟩ hsol₁.dvd_quartic_add_four
  have hg₂_deg : g₂.natDegree = 2 := by dsimp [g₂]; rw [natDegree_C_mul hsg_ne, hg₁_deg]
  obtain ⟨hF₁', hF₀'⟩ := deg_three_two_branch2_rem hc₂_ne f₁ g₂ hf₁_eq hg₂_eq hg₂_deg
    hc₀_eq ha₁_rel ha₀_rel hg₂_dvd_f₁
  have hc₁_ne : c₁ ≠ 0 := by
    intro hc10
    have hF0_pos : a₃ ^ 4 * c₂ ^ 2 + 4 * c₂ ^ 8 = 0 := by rw [hc10] at hF₀'; linarith only [hF₀']
    have ha4 : 0 < a₃ ^ 4 := by have := sq_pos_of_ne_zero (pow_ne_zero 2 ha₃_ne); linarith
    have hc2 : 0 < c₂ ^ 2 := sq_pos_of_ne_zero hc₂_ne; have hc8 : 0 ≤ c₂ ^ 8 := by positivity
    nlinarith only [hF0_pos, ha4, hc2, hc8]
  have hc₂_val : c₂ = (9 / 2 : ℚ) * c₁ ^ 2 := by
    have hne : 3 * a₃ ^ 4 * c₁ * c₂ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 4 ha₃_ne)) hc₁_ne) hc₂_ne
    linarith only [(mul_eq_zero.mp hF₁').resolve_left hne]
  have ha₃_pow4 : a₃ ^ 4 = ((27 / 2 : ℚ) * c₁ ^ 3) ^ 4 := by
    rw [hc₂_val] at hF₀'
    have h1 : c₁ ^ 4 * (a₃ ^ 4 - ((27 / 2 : ℚ) * c₁ ^ 3) ^ 4) = 0 := by linarith only [hF₀']
    linarith only [(mul_eq_zero.mp h1).resolve_left (pow_ne_zero 4 hc₁_ne)]
  have ha₃_val : a₃ = -(27 / 2 : ℚ) * c₁ ^ 3 ∨ a₃ = (27 / 2 : ℚ) * c₁ ^ 3 := by
    have hpos : a₃ ^ 2 + ((27 / 2 : ℚ) * c₁ ^ 3) ^ 2 ≠ 0 := by
      have := sq_pos_of_ne_zero ha₃_ne; have : 0 ≤ ((27 / 2 : ℚ) * c₁ ^ 3) ^ 2 := sq_nonneg _
      linarith
    have hsq0 : a₃ ^ 2 - ((27 / 2 : ℚ) * c₁ ^ 3) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith only [ha₃_pow4] : (a₃ ^ 2 - ((27 / 2 : ℚ) * c₁ ^ 3) ^ 2) *
        (a₃ ^ 2 + ((27 / 2 : ℚ) * c₁ ^ 3) ^ 2) = 0)).resolve_right hpos
    rcases mul_eq_zero.mp (by linarith only [hsq0] :
        (a₃ - -(27 / 2 : ℚ) * c₁ ^ 3) * (a₃ - (27 / 2 : ℚ) * c₁ ^ 3) = 0) with h | h <;>
      [left; right] <;> linarith only [h]
  have hsf_exists : ∃ sf : ℚ, sf ∈ ({1, -1} : Set ℚ) ∧ sf * a₃ = -(27 / 2 : ℚ) * c₁ ^ 3 := by
    rcases ha₃_val with h | h
    · exact ⟨1, by simp, by linarith only [h]⟩
    · exact ⟨-1, by simp, by linarith only [h]⟩
  rcases hsf_exists with ⟨sf, hsf_mem, hsfa₃⟩
  set u : ℚ := -(3 / 2 : ℚ) * c₁; set w₀ : ℚ := 1 / 3
  have hu_ne : u ≠ 0 := mul_ne_zero (by norm_num) hc₁_ne
  have hf_match : C sf * f₁ = affineSub u w₀ quarticSol32.1 := by
    have ha₁_val : sf * a₁ = -4 * c₁ := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hc₂_ne)
      calc c₂ ^ 2 * (sf * a₁) = (sf * a₃) * (2 * c₂ - 3 * c₁ ^ 2) := by
            linear_combination sf * ha₁_rel
        _ = ((9 / 2 : ℚ) * c₁ ^ 2) ^ 2 * (-4 * c₁) := by rw [hsfa₃, hc₂_val]; ring
        _ = c₂ ^ 2 * (-4 * c₁) := by rw [← hc₂_val]
    have ha₀_val : sf * a₀ = 28 / 27 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hc₂_ne)
      calc c₂ ^ 3 * (sf * a₀) = -2 * (sf * a₃) * c₁ * (c₂ - c₁ ^ 2) := by
            linear_combination sf * ha₀_rel
        _ = ((9 / 2 : ℚ) * c₁ ^ 2) ^ 3 * (28 / 27 : ℚ) := by rw [hsfa₃, hc₂_val]; ring
        _ = c₂ ^ 3 * (28 / 27 : ℚ) := by rw [← hc₂_val]
    rw [affineSub_quarticSol32_1 u w₀,
      show 4 * u ^ 3 = -(27 / 2 : ℚ) * c₁ ^ 3 by dsimp [u]; ring,
      show 4 * u ^ 2 * (3 * w₀ - 1) = 0 by dsimp [w₀]; ring,
      show 4 * u * (3 * w₀ ^ 2 - 2 * w₀ + 1) = -4 * c₁ by dsimp [u, w₀]; ring,
      show 4 * (w₀ ^ 3 - w₀ ^ 2 + w₀) = 28 / 27 by dsimp [w₀]; ring,
      C_0, zero_mul, add_zero, hf₁_eq, mul_add, mul_add,
      ← mul_assoc (C sf), ← mul_assoc (C sf), ← C_mul, ← C_mul, ← C_mul,
      hsfa₃, ha₁_val, ha₀_val]
  have hg_match : g₂ = affineSub u w₀ quarticSol32.2 := by
    have hc₀_val : c₀ = 5 / 9 := by
      apply mul_left_cancel₀ hc₂_ne
      calc c₂ * c₀ = c₂ - 2 * c₁ ^ 2 := by linear_combination hc₀_eq
        _ = ((9 / 2 : ℚ) * c₁ ^ 2) * (5 / 9 : ℚ) := by rw [hc₂_val]; ring
        _ = c₂ * (5 / 9 : ℚ) := by rw [← hc₂_val]
    rw [affineSub_quarticSol32_2 u w₀,
      show 2 * u ^ 2 = (9 / 2 : ℚ) * c₁ ^ 2 by dsimp [u]; ring,
      show 4 * u * w₀ - 2 * u = c₁ by dsimp [u, w₀]; ring,
      show 2 * w₀ ^ 2 - 2 * w₀ + 1 = 5 / 9 by dsimp [w₀]; ring, hg₂_eq, hc₂_val, hc₀_val]
  refine ⟨sf, sg, hsf_mem, hsg_mem, ?_⟩
  have h1 : AffineEquivSol (C sf * f) (C sg * g) (C sf * f₁) g₂ :=
    (affineEquivSol_iff _ _ _ _).mpr ⟨1, -v, one_ne_zero, by
      dsimp [f₁]; rw [affineSub_mul, affineSub_C, affineSub_one_neg_cancel v f], by
      dsimp [g₂, g₁]; rw [affineSub_mul, affineSub_C, affineSub_one_neg_cancel v g]⟩
  exact h1.trans ((affineEquivSol_iff _ _ _ _).mpr ⟨u, w₀, hu_ne, hf_match, hg_match⟩)

/-- Both `(4 * X * (X ^ 2 - X + 1), 2 * X ^ 2 - 2 * X + 1)` and
`(4 * X * (X ^ 2 + X + 1), 2 * X ^ 2 + 2 * X + 1)` solve the quartic congruence with positive
leading coefficients `(4, 2)` and degrees `(3, 2)`, yet they are not affine equivalent without
negating the first component. -/
theorem quartic_32_positive_leading_two_classes :
    let f₂ : ℚ[X] := 4 * X * (X ^ 2 + X + 1)
    let g₂ : ℚ[X] := 2 * X ^ 2 + 2 * X + 1
    IsQuarticCongSol f₂ g₂ ∧ f₂.natDegree = 3 ∧ g₂.natDegree = 2 ∧
      0 < quarticSol32.1.leadingCoeff ∧ 0 < quarticSol32.2.leadingCoeff ∧
      0 < f₂.leadingCoeff ∧ 0 < g₂.leadingCoeff ∧
      ¬ AffineEquivSol f₂ g₂ quarticSol32.1 quarticSol32.2 ∧
      AffineEquivSol (-f₂) g₂ quarticSol32.1 quarticSol32.2 := by
  intro f₂ g₂
  have heq_f : affineSub (-1) 0 quarticSol32.1 = -f₂ := by
    dsimp [quarticSol32, f₂]
    simp only [affineSub_mul, affineSub_add, affineSub_sub, affineSub_pow,
      affineSub_one, affineSub_ofNat, affineSub_X, C_neg, C_1, C_0]; ring
  have heq_g : affineSub (-1) 0 quarticSol32.2 = g₂ := by
    dsimp [quarticSol32, g₂]
    simp only [affineSub_add, affineSub_sub, affineSub_mul, affineSub_pow,
      affineSub_one, affineSub_ofNat, affineSub_X, C_neg, C_1, C_0]; ring
  have haff_neg : AffineEquivSol (-f₂) g₂ quarticSol32.1 quarticSol32.2 :=
    (affineEquivSol_iff _ _ _ _).mpr ⟨-1, 0, by norm_num, heq_f.symm, heq_g.symm⟩
  have hsol₂ : IsQuarticCongSol f₂ g₂ :=
    (isQuarticCongSol_neg_left_iff f₂ g₂).mp
      (haff_neg.isQuarticCongSol_iff.mpr isQuarticCongSol_quarticSol32)
  have hf₂_eq : f₂ = C 4 * X ^ 3 + C 4 * X ^ 2 + C 4 * X + C 0 := by
    dsimp [f₂]; simp only [C_ofNat, C_0]; ring
  have hg₂_eq : g₂ = C 2 * X ^ 2 + C 2 * X + C 1 := by
    dsimp [g₂]; simp only [C_ofNat, C_1]
  have hf32_deg : quarticSol32.1.natDegree = 3 := by
    rw [quarticSol32_1_eq]; exact natDegree_cubic_eq (by norm_num)
  have hf₂_deg : f₂.natDegree = 3 := by rw [hf₂_eq]; exact natDegree_cubic_eq (by norm_num)
  have hg₂_deg : g₂.natDegree = 2 := by rw [hg₂_eq]; exact natDegree_quad_eq (by norm_num)
  have hlc_f32 : quarticSol32.1.leadingCoeff = 4 := by
    rw [quarticSol32_1_eq]; exact leadingCoeff_cubic_eq (by norm_num)
  have hlc_g32 : quarticSol32.2.leadingCoeff = 2 := by
    rw [quarticSol32_2_eq]; exact leadingCoeff_quad_eq (by norm_num)
  have hlc_f₂ : f₂.leadingCoeff = 4 := by rw [hf₂_eq]; exact leadingCoeff_cubic_eq (by norm_num)
  have hlc_g₂ : g₂.leadingCoeff = 2 := by rw [hg₂_eq]; exact leadingCoeff_quad_eq (by norm_num)
  have hnot_aff : ¬ AffineEquivSol f₂ g₂ quarticSol32.1 quarticSol32.2 := by
    intro haff
    rcases (affineEquivSol_iff _ _ _ _).mp haff with ⟨u, v, hu, hfeq, hgeq⟩
    have hlc_eq := congrArg leadingCoeff hfeq
    rw [affineSub_leadingCoeff hu, hf32_deg, hlc_f₂, hlc_f32] at hlc_eq
    have hu3 : u ^ 3 = 1 := by linarith only [hlc_eq]
    have hu1 : u = 1 := by
      have hpos : u ^ 2 + u + 1 ≠ 0 := by nlinarith [sq_nonneg (2 * u + 1)]
      linarith only [(mul_eq_zero.mp (by linarith only [hu3] :
        (u - 1) * (u ^ 2 + u + 1) = 0)).resolve_right hpos]
    rw [hu1] at hgeq hfeq
    have hg_c1 := congrArg (fun p : ℚ[X] => p.coeff 1) hgeq
    rw [affineSub_quarticSol32_2 1 v, hg₂_eq] at hg_c1
    simp only [mul_one, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hg_c1
    norm_num at hg_c1
    have hv1 : v = 1 := by linarith only [hg_c1]
    rw [hv1] at hfeq
    have hf_c2 := congrArg (fun p : ℚ[X] => p.coeff 2) hfeq
    rw [affineSub_quarticSol32_1 1 1, hf₂_eq] at hf_c2
    simp only [one_pow, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hf_c2
    norm_num at hf_c2
  exact ⟨hsol₂, hf₂_deg, hg₂_deg, by rw [hlc_f32]; norm_num, by rw [hlc_g32]; norm_num,
    by rw [hlc_f₂]; norm_num, by rw [hlc_g₂]; norm_num, hnot_aff, haff_neg⟩

end Papers.arxiv_2106_14558

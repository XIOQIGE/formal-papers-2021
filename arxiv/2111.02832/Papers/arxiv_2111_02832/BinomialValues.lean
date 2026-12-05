module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Automating John P. D'Angelo's method to study Complete Polynomial Sequences",
   arXiv:2111.02832, https://arxiv.org/abs/2111.02832. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02832.BitmaskVerification

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Exceptional Values for Binomial-Coefficient Polynomials (`arXiv:2111.02832`)

Formalizes and proves all eight exact largest exceptional values `λ_{j₀, 1}(\binom{j+k}{k})`
(`k = 2, 3, 4, 5` and `j₀ = 0, 1`) stated in Shalosh B. Ekhad and Doron Zeilberger, *Automating
John P. D'Angelo's method to study Complete Polynomial Sequences*
(`main.tex`, `arXiv:2111.02832`, Introduction):

- `λ_{0, 1}(\binom{j+2}{2}) = 33` (`largestExceptionalValue_binomial_two_zero`)
- `λ_{1, 1}(\binom{j+2}{2}) = 50` (`largestExceptionalValue_binomial_two_one`)
- `λ_{0, 1}(\binom{j+3}{3}) = 558` (`largestExceptionalValue_binomial_three_zero`)
- `λ_{1, 1}(\binom{j+3}{3}) = 897` (`largestExceptionalValue_binomial_three_one`)
- `λ_{0, 1}(\binom{j+4}{4}) = 12659` (`largestExceptionalValue_binomial_four_zero`)
- `λ_{1, 1}(\binom{j+4}{4}) = 23319` (`largestExceptionalValue_binomial_four_one`)
- `λ_{0, 1}(\binom{j+5}{5}) = 120838` (`largestExceptionalValue_binomial_five_zero`)
- `λ_{1, 1}(\binom{j+5}{5}) = 291217` (`largestExceptionalValue_binomial_five_one`)

## Main declarations

- `Papers.arxiv_2111_02832.largestExceptionalValue_binomial_two_zero`
- `Papers.arxiv_2111_02832.largestExceptionalValue_binomial_two_one`
- `Papers.arxiv_2111_02832.largestExceptionalValue_binomial_three_zero`
- `Papers.arxiv_2111_02832.largestExceptionalValue_binomial_three_one`
- `Papers.arxiv_2111_02832.largestExceptionalValue_binomial_four_zero`
- `Papers.arxiv_2111_02832.largestExceptionalValue_binomial_four_one`
- `Papers.arxiv_2111_02832.largestExceptionalValue_binomial_five_zero`
- `Papers.arxiv_2111_02832.largestExceptionalValue_binomial_five_one`

## Source correspondence

- `main.tex` (Introduction, displayed equations for
  `λ_{0,1}(\binom{j+k}{k})` and `λ_{1,1}(\binom{j+k}{k})` for `k = 2, 3, 4, 5`):
  - `k = 2`: `largestExceptionalValue_binomial_two_zero`,
    `largestExceptionalValue_binomial_two_one`.
  - `k = 3`: `largestExceptionalValue_binomial_three_zero`,
    `largestExceptionalValue_binomial_three_one`.
  - `k = 4`: `largestExceptionalValue_binomial_four_zero`,
    `largestExceptionalValue_binomial_four_one`.
  - `k = 5`: `largestExceptionalValue_binomial_five_zero`,
    `largestExceptionalValue_binomial_five_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02832

open Polynomial PaperLib PaperLib.Polynomial

/-! ### 1. Positivity, Monotonicity, and Explicit Polynomial Identities for `Nat.choose` -/

private lemma pos_evalInt_binomialSeqPoly (k j : ℕ) :
    0 < evalInt (binomialSeqPoly k) (j : ℤ) := by
  rw [evalInt_binomialSeqPoly_natCast]
  exact_mod_cast Nat.choose_pos (Nat.le_add_left k j)

private lemma strictMono_nat_binomialSeqPoly {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (fun j : ℕ ↦ Nat.choose (j + k) k) := by
  cases k with
  | zero => omega
  | succ k =>
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    have h1 : j + 1 + (k + 1) = (j + (k + 1)) + 1 := by omega
    rw [h1, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    have hpos : 0 < Nat.choose (j + (k + 1)) k := Nat.choose_pos (by omega)
    omega

private lemma strictMonoOn_evalInt_binomialSeqPoly {k : ℕ} (hk : 1 ≤ k) (j₀ : ℕ) :
    StrictMonoOn (evalInt (binomialSeqPoly k)) (Set.Ici (j₀ : ℤ)) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := (Nat.cast_nonneg j₀).trans (Set.mem_Ici.mp ha)
  have hb0 : 0 ≤ b := (Nat.cast_nonneg j₀).trans (Set.mem_Ici.mp hb)
  lift a to ℕ using ha0
  lift b to ℕ using hb0
  rw [evalInt_binomialSeqPoly_natCast, evalInt_binomialSeqPoly_natCast]
  exact_mod_cast strictMono_nat_binomialSeqPoly hk (by exact_mod_cast hab)

private lemma polyNatSeq_binomialSeqPoly_eq (k j₀ m : ℕ) :
    polyNatSeq (binomialSeqPoly k) j₀ m = Nat.choose (j₀ + m + k) k := by
  rw [polyNatSeq_apply, ← Nat.cast_add, evalInt_binomialSeqPoly_natCast, Int.toNat_natCast]

private lemma choose_two_add_int (n : ℕ) :
    2 * (Nat.choose (n + 2) 2 : ℤ) = ((n : ℤ) + 2) * ((n : ℤ) + 1) := by
  have h : 2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := by
    rw [Nat.choose_two_right]
    simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 2)).two_dvd
  exact_mod_cast h

private lemma choose_three_add_int (n : ℕ) :
    6 * (Nat.choose (n + 3) 3 : ℤ) = ((n : ℤ) + 3) * ((n : ℤ) + 2) * ((n : ℤ) + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : Nat.choose (n + 1 + 3) 3 = Nat.choose (n + 3) 2 + Nat.choose (n + 3) 3 := by
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.choose_succ_succ]
    have h2 := choose_two_add_int (n + 1)
    push_cast [hstep] at ih h2 ⊢
    linear_combination ih + 3 * h2

private lemma choose_four_add_int (n : ℕ) :
    24 * (Nat.choose (n + 4) 4 : ℤ) =
      ((n : ℤ) + 4) * ((n : ℤ) + 3) * ((n : ℤ) + 2) * ((n : ℤ) + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : Nat.choose (n + 1 + 4) 4 = Nat.choose (n + 4) 3 + Nat.choose (n + 4) 4 := by
      rw [show n + 1 + 4 = (n + 4) + 1 by omega, Nat.choose_succ_succ]
    have h3 := choose_three_add_int (n + 1)
    push_cast [hstep] at ih h3 ⊢
    linear_combination ih + 4 * h3

private lemma choose_five_add_int (n : ℕ) :
    120 * (Nat.choose (n + 5) 5 : ℤ) =
      ((n : ℤ) + 5) * ((n : ℤ) + 4) * ((n : ℤ) + 3) * ((n : ℤ) + 2) * ((n : ℤ) + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : Nat.choose (n + 1 + 5) 5 = Nat.choose (n + 5) 4 + Nat.choose (n + 5) 5 := by
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, Nat.choose_succ_succ]
    have h4 := choose_four_add_int (n + 1)
    push_cast [hstep] at ih h4 ⊢
    linear_combination ih + 5 * h4

/-! ### 2. D'Angelo's Values for Triangular Numbers (`k = 2`) -/

/-- D'Angelo's value `λ_{0, 1}(\binom{j+2}{2}) = 33`. -/
theorem largestExceptionalValue_binomial_two_zero :
    largestExceptionalValue (binomialSeqPoly 2) 0 1 = 33 := by
  refine largestExceptionalValue_one_eq_of_cert (N₁ := 12) (M := 12) (B := 91)
    (seq := fun m ↦ Nat.choose (m + 2) 2)
    (fun m ↦ by rw [polyNatSeq_binomialSeqPoly_eq 2 0 m, Nat.zero_add])
    (fun j _ ↦ pos_evalInt_binomialSeqPoly 2 j)
    (strictMonoOn_evalInt_binomialSeqPoly (by omega) 0)
    (by omega)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
    (by rw [evalInt_binomialSeqPoly_natCast]; decide)
    (fun m hm ↦ lt_of_lt_of_le (by decide : 33 < Nat.choose (12 + 2) 2)
      ((strictMono_nat_binomialSeqPoly (by omega)).monotone hm))
    (by decide)
    (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 12 + t - 3 = 9 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_two_add_int (12 + t)
    have hb := choose_two_add_int (9 + t)
    push_cast at ha hb ⊢
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 12 + t - 3 = 9 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_two_add_int (9 + t)
    have hb := choose_two_add_int (12 + t + 1)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) < 2 * ((9 + (t : ℤ) + 2) * (9 + (t : ℤ) + 1)) -
        (12 + (t : ℤ) + 1 + 2) * (12 + (t : ℤ) + 1 + 1) := by
      ring_nf; positivity
    linarith

/-- D'Angelo's value `λ_{1, 1}(\binom{j+2}{2}) = 50`. -/
theorem largestExceptionalValue_binomial_two_one :
    largestExceptionalValue (binomialSeqPoly 2) 1 1 = 50 := by
  refine largestExceptionalValue_one_eq_of_cert (N₁ := 17) (M := 16) (B := 171)
    (seq := fun m ↦ Nat.choose (1 + m + 2) 2)
    (fun m ↦ polyNatSeq_binomialSeqPoly_eq 2 1 m)
    (fun j _ ↦ pos_evalInt_binomialSeqPoly 2 j)
    (strictMonoOn_evalInt_binomialSeqPoly (by omega) 1)
    (by omega)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
    (by rw [evalInt_binomialSeqPoly_natCast]; decide)
    (fun m hm ↦ lt_of_lt_of_le (by decide : 50 < Nat.choose (1 + 16 + 2) 2)
      ((strictMono_nat_binomialSeqPoly (by omega)).monotone (by omega : 17 ≤ 1 + m)))
    (by decide)
    (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 17 + t - 3 = 14 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_two_add_int (17 + t)
    have hb := choose_two_add_int (14 + t)
    push_cast at ha hb ⊢
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 17 + t - 3 = 14 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_two_add_int (14 + t)
    have hb := choose_two_add_int (17 + t + 1)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) < 2 * ((14 + (t : ℤ) + 2) * (14 + (t : ℤ) + 1)) -
        (17 + (t : ℤ) + 1 + 2) * (17 + (t : ℤ) + 1 + 1) := by
      ring_nf; positivity
    linarith

/-! ### 3. D'Angelo's Values for Tetrahedral Numbers (`k = 3`) -/

/-- D'Angelo's value `λ_{0, 1}(\binom{j+3}{3}) = 558`. -/
theorem largestExceptionalValue_binomial_three_zero :
    largestExceptionalValue (binomialSeqPoly 3) 0 1 = 558 := by
  refine largestExceptionalValue_one_eq_of_cert (N₁ := 19) (M := 19) (B := 1540)
    (seq := fun m ↦ Nat.choose (m + 3) 3)
    (fun m ↦ by rw [polyNatSeq_binomialSeqPoly_eq 3 0 m, Nat.zero_add])
    (fun j _ ↦ pos_evalInt_binomialSeqPoly 3 j)
    (strictMonoOn_evalInt_binomialSeqPoly (by omega) 0)
    (by omega)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
    (by rw [evalInt_binomialSeqPoly_natCast]; decide)
    (fun m hm ↦ lt_of_lt_of_le (by decide : 558 < Nat.choose (19 + 3) 3)
      ((strictMono_nat_binomialSeqPoly (by omega)).monotone hm))
    (by decide)
    (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 19 + t - 3 = 16 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_three_add_int (19 + t)
    have hb := choose_three_add_int (16 + t)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) ≤
        ((19 + (t : ℤ) + 3) * (19 + (t : ℤ) + 2) * (19 + (t : ℤ) + 1)) -
        ((16 + (t : ℤ) + 3) * (16 + (t : ℤ) + 2) * (16 + (t : ℤ) + 1)) - 6 * 558 := by
      ring_nf; positivity
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 19 + t - 3 = 16 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_three_add_int (16 + t)
    have hb := choose_three_add_int (19 + t + 1)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) <
        2 * ((16 + (t : ℤ) + 3) * (16 + (t : ℤ) + 2) * (16 + (t : ℤ) + 1)) -
        ((19 + (t : ℤ) + 1 + 3) * (19 + (t : ℤ) + 1 + 2) * (19 + (t : ℤ) + 1 + 1)) := by
      ring_nf; positivity
    linarith

/-- D'Angelo's value `λ_{1, 1}(\binom{j+3}{3}) = 897`. -/
theorem largestExceptionalValue_binomial_three_one :
    largestExceptionalValue (binomialSeqPoly 3) 1 1 = 897 := by
  refine largestExceptionalValue_one_eq_of_cert (N₁ := 24) (M := 23) (B := 2925)
    (seq := fun m ↦ Nat.choose (1 + m + 3) 3)
    (fun m ↦ polyNatSeq_binomialSeqPoly_eq 3 1 m)
    (fun j _ ↦ pos_evalInt_binomialSeqPoly 3 j)
    (strictMonoOn_evalInt_binomialSeqPoly (by omega) 1)
    (by omega)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
    (by rw [evalInt_binomialSeqPoly_natCast]; decide)
    (fun m hm ↦ lt_of_lt_of_le (by decide : 897 < Nat.choose (1 + 23 + 3) 3)
      ((strictMono_nat_binomialSeqPoly (by omega)).monotone (by omega : 24 ≤ 1 + m)))
    (by decide)
    (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 24 + t - 3 = 21 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_three_add_int (24 + t)
    have hb := choose_three_add_int (21 + t)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) ≤
        ((24 + (t : ℤ) + 3) * (24 + (t : ℤ) + 2) * (24 + (t : ℤ) + 1)) -
        ((21 + (t : ℤ) + 3) * (21 + (t : ℤ) + 2) * (21 + (t : ℤ) + 1)) - 6 * 897 := by
      ring_nf; positivity
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 24 + t - 3 = 21 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_three_add_int (21 + t)
    have hb := choose_three_add_int (24 + t + 1)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) <
        2 * ((21 + (t : ℤ) + 3) * (21 + (t : ℤ) + 2) * (21 + (t : ℤ) + 1)) -
        ((24 + (t : ℤ) + 1 + 3) * (24 + (t : ℤ) + 1 + 2) * (24 + (t : ℤ) + 1 + 1)) := by
      ring_nf; positivity
    linarith

/-! ### 4. Ekhad–Zeilberger Values for Pentatope and 5-Simplex Numbers (`k = 4, 5`) -/

/-- Ekhad–Zeilberger value `λ_{0, 1}(\binom{j+4}{4}) = 12659`. -/
theorem largestExceptionalValue_binomial_four_zero :
    largestExceptionalValue (binomialSeqPoly 4) 0 1 = 12659 := by
  refine largestExceptionalValue_one_eq_of_cert (N₁ := 29) (M := 29) (B := 40920)
    (seq := fun m ↦ Nat.choose (m + 4) 4)
    (fun m ↦ by rw [polyNatSeq_binomialSeqPoly_eq 4 0 m, Nat.zero_add])
    (fun j _ ↦ pos_evalInt_binomialSeqPoly 4 j)
    (strictMonoOn_evalInt_binomialSeqPoly (by omega) 0)
    (by omega)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
    (by rw [evalInt_binomialSeqPoly_natCast]; decide)
    (fun m hm ↦ lt_of_lt_of_le (by decide : 12659 < Nat.choose (29 + 4) 4)
      ((strictMono_nat_binomialSeqPoly (by omega)).monotone hm))
    (by decide)
    (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 29 + t - 3 = 26 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_four_add_int (29 + t)
    have hb := choose_four_add_int (26 + t)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) ≤
        ((29 + (t : ℤ) + 4) * (29 + (t : ℤ) + 3) * (29 + (t : ℤ) + 2) * (29 + (t : ℤ) + 1)) -
        ((26 + (t : ℤ) + 4) * (26 + (t : ℤ) + 3) * (26 + (t : ℤ) + 2) * (26 + (t : ℤ) + 1)) -
          24 * 12659 := by
      ring_nf; positivity
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 29 + t - 3 = 26 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_four_add_int (26 + t)
    have hb := choose_four_add_int (29 + t + 1)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) <
        2 * ((26 + (t : ℤ) + 4) * (26 + (t : ℤ) + 3) * (26 + (t : ℤ) + 2) *
          (26 + (t : ℤ) + 1)) -
        ((29 + (t : ℤ) + 1 + 4) * (29 + (t : ℤ) + 1 + 3) * (29 + (t : ℤ) + 1 + 2) *
          (29 + (t : ℤ) + 1 + 1)) := by
      ring_nf; positivity
    linarith

/-- Ekhad–Zeilberger value `λ_{1, 1}(\binom{j+4}{4}) = 23319`. -/
theorem largestExceptionalValue_binomial_four_one :
    largestExceptionalValue (binomialSeqPoly 4) 1 1 = 23319 := by
  refine largestExceptionalValue_one_eq_of_cert (N₁ := 35) (M := 34) (B := 82251)
    (seq := fun m ↦ Nat.choose (1 + m + 4) 4)
    (fun m ↦ polyNatSeq_binomialSeqPoly_eq 4 1 m)
    (fun j _ ↦ pos_evalInt_binomialSeqPoly 4 j)
    (strictMonoOn_evalInt_binomialSeqPoly (by omega) 1)
    (by omega)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
    (by rw [evalInt_binomialSeqPoly_natCast]; decide)
    (fun m hm ↦ lt_of_lt_of_le (by decide : 23319 < Nat.choose (1 + 34 + 4) 4)
      ((strictMono_nat_binomialSeqPoly (by omega)).monotone (by omega : 35 ≤ 1 + m)))
    (by decide)
    (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 35 + t - 3 = 32 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_four_add_int (35 + t)
    have hb := choose_four_add_int (32 + t)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) ≤
        ((35 + (t : ℤ) + 4) * (35 + (t : ℤ) + 3) * (35 + (t : ℤ) + 2) * (35 + (t : ℤ) + 1)) -
        ((32 + (t : ℤ) + 4) * (32 + (t : ℤ) + 3) * (32 + (t : ℤ) + 2) * (32 + (t : ℤ) + 1)) -
          24 * 23319 := by
      ring_nf; positivity
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 35 + t - 3 = 32 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_four_add_int (32 + t)
    have hb := choose_four_add_int (35 + t + 1)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) <
        2 * ((32 + (t : ℤ) + 4) * (32 + (t : ℤ) + 3) * (32 + (t : ℤ) + 2) *
          (32 + (t : ℤ) + 1)) -
        ((35 + (t : ℤ) + 1 + 4) * (35 + (t : ℤ) + 1 + 3) * (35 + (t : ℤ) + 1 + 2) *
          (35 + (t : ℤ) + 1 + 1)) := by
      ring_nf; positivity
    linarith

/-- Ekhad–Zeilberger value `λ_{0, 1}(\binom{j+5}{5}) = 120838`. -/
theorem largestExceptionalValue_binomial_five_zero :
    largestExceptionalValue (binomialSeqPoly 5) 0 1 = 120838 := by
  refine largestExceptionalValue_one_eq_of_cert (N₁ := 30) (M := 30) (B := 324632)
    (seq := fun m ↦ Nat.choose (m + 5) 5)
    (fun m ↦ by rw [polyNatSeq_binomialSeqPoly_eq 5 0 m, Nat.zero_add])
    (fun j _ ↦ pos_evalInt_binomialSeqPoly 5 j)
    (strictMonoOn_evalInt_binomialSeqPoly (by omega) 0)
    (by omega)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
    (by rw [evalInt_binomialSeqPoly_natCast]; decide)
    (fun m hm ↦ lt_of_lt_of_le (by decide : 120838 < Nat.choose (30 + 5) 5)
      ((strictMono_nat_binomialSeqPoly (by omega)).monotone hm))
    (by decide)
    (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 30 + t - 3 = 27 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_five_add_int (30 + t)
    have hb := choose_five_add_int (27 + t)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) ≤
        ((30 + (t : ℤ) + 5) * (30 + (t : ℤ) + 4) * (30 + (t : ℤ) + 3) * (30 + (t : ℤ) + 2) *
          (30 + (t : ℤ) + 1)) -
        ((27 + (t : ℤ) + 5) * (27 + (t : ℤ) + 4) * (27 + (t : ℤ) + 3) * (27 + (t : ℤ) + 2) *
          (27 + (t : ℤ) + 1)) - 120 * 120838 := by
      ring_nf; positivity
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 30 + t - 3 = 27 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_five_add_int (27 + t)
    have hb := choose_five_add_int (30 + t + 1)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) <
        2 * ((27 + (t : ℤ) + 5) * (27 + (t : ℤ) + 4) * (27 + (t : ℤ) + 3) * (27 + (t : ℤ) + 2) *
          (27 + (t : ℤ) + 1)) -
        ((30 + (t : ℤ) + 1 + 5) * (30 + (t : ℤ) + 1 + 4) * (30 + (t : ℤ) + 1 + 3) *
          (30 + (t : ℤ) + 1 + 2) * (30 + (t : ℤ) + 1 + 1)) := by
      ring_nf; positivity
    linarith

/-- Ekhad–Zeilberger value `λ_{1, 1}(\binom{j+5}{5}) = 291217`. -/
theorem largestExceptionalValue_binomial_five_one :
    largestExceptionalValue (binomialSeqPoly 5) 1 1 = 291217 := by
  refine largestExceptionalValue_one_eq_of_cert (N₁ := 38) (M := 37) (B := 962598)
    (seq := fun m ↦ Nat.choose (1 + m + 5) 5)
    (fun m ↦ polyNatSeq_binomialSeqPoly_eq 5 1 m)
    (fun j _ ↦ pos_evalInt_binomialSeqPoly 5 j)
    (strictMonoOn_evalInt_binomialSeqPoly (by omega) 1)
    (by omega)
    (fun N hN ↦ ?_)
    (fun N hN ↦ ?_)
    (by rw [evalInt_binomialSeqPoly_natCast]; decide)
    (fun m hm ↦ lt_of_lt_of_le (by decide : 291217 < Nat.choose (1 + 37 + 5) 5)
      ((strictMono_nat_binomialSeqPoly (by omega)).monotone (by omega : 38 ≤ 1 + m)))
    (by decide)
    (by decide)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 38 + t - 3 = 35 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_five_add_int (38 + t)
    have hb := choose_five_add_int (35 + t)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) ≤
        ((38 + (t : ℤ) + 5) * (38 + (t : ℤ) + 4) * (38 + (t : ℤ) + 3) * (38 + (t : ℤ) + 2) *
          (38 + (t : ℤ) + 1)) -
        ((35 + (t : ℤ) + 5) * (35 + (t : ℤ) + 4) * (35 + (t : ℤ) + 3) * (35 + (t : ℤ) + 2) *
          (35 + (t : ℤ) + 1)) - 120 * 291217 := by
      ring_nf; positivity
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsub : 38 + t - 3 = 35 + t := by omega
    rw [evalInt_binomialSeqPoly_natCast, hsub, evalInt_binomialSeqPoly_natCast]
    have ha := choose_five_add_int (35 + t)
    have hb := choose_five_add_int (38 + t + 1)
    push_cast at ha hb ⊢
    have hdiff : (0 : ℤ) <
        2 * ((35 + (t : ℤ) + 5) * (35 + (t : ℤ) + 4) * (35 + (t : ℤ) + 3) * (35 + (t : ℤ) + 2) *
          (35 + (t : ℤ) + 1)) -
        ((38 + (t : ℤ) + 1 + 5) * (38 + (t : ℤ) + 1 + 4) * (38 + (t : ℤ) + 1 + 3) *
          (38 + (t : ℤ) + 1 + 2) * (38 + (t : ℤ) + 1 + 1)) := by
      ring_nf; positivity
    linarith

end Papers.arxiv_2111_02832

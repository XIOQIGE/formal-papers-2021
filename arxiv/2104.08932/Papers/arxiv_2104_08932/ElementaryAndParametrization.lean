module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien Nam Le, Tung Tho Nguyen, "Integer
   solutions of $a^2+ab+b^2=7^n$", arXiv:2104.08932, https://arxiv.org/abs/2104.08932. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Set.BooleanAlgebra

import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
import PaperLib.NumberTheory.Zsqrtd.GaussDivision
import Mathlib.Tactic

/-!
# Section 2: Elementary Inductive Proof and Parametrization

This module formalizes the algebraic results of Section 2 of Tien Nam Le and Tung Tho Nguyen,
*Integer solutions of $a^2+ab+b^2=7^n$* (`arXiv:2104.08932`):

1. **Elementary inductive proof of $a^2 + b^2 + ab = 7^n$**: the three algebraic step
   identities (`step_identity_one`, `step_identity_two`, `step_identity_three`), the mod-$7$
   non-divisibility lemma (`not_seven_dvd_two_mul_sub_of_seven_dvd`), the inductive existence of
   positive solutions with $7 \nmid a$ (`claim_one`), and the deduction of relatively prime
   positive solutions (`proposition_one_elementary`).
2. **Generalization to $a^2 + b^2 + ab = r^n$**: disproof of the unamended statement at
   $(a_0, b_0) = (1, 1)$, $r = 3$, $n = 2$ (`proposition_two_counterexample`,
   `proposition_two_counterexample_no_pos`), the general $3 \mid r$ obstruction for $n \ge 2$
   (`not_coprime_of_three_dvd_of_two_le`), and the sharp repaired theorem for $3 \nmid r$ proved
   via unique factorization in the Eisenstein integer ring $\mathbb{Z}[\omega]$
   (`proposition_two_repaired`, `proposition_two_iff_not_three_dvd`).
3. **Parametrization of $x^2 + y^2 + xy = z^2$**: the paper's unamended sets `paperSetM` and
   `paperSetN`, explicit non-primitive and non-positive counterexamples
   (`proposition_three_counterexample_nonprimitive`,
   `proposition_three_counterexample_nonpositive`), the repaired primitive sets `primitiveSetM`
   and `primitiveSetN`, their disjointness (`primitiveSetM_disjoint_primitiveSetN`), coordinate
   swap symmetry (`swap_mem_primitiveSetN_iff`), and the complete classification of primitive
   and general positive integer solutions (`mem_primitiveSetM_union_primitiveSetN_iff`,
   `positive_solution_iff_exists_mul_primitive`).

## Main declarations

- `step_identity_one`, `step_identity_two`, `step_identity_three`,
  `not_seven_dvd_two_mul_sub_of_seven_dvd`, `claim_one`, `proposition_one_elementary`.
- `proposition_two_counterexample_no_pos`, `proposition_two_counterexample`,
  `proposition_two_not_forall`, `not_coprime_of_three_dvd_of_two_le`,
  `proposition_two_r21_no_coprime`, `proposition_two_repaired`, `proposition_two_iff_not_three_dvd`.
- `paperSetM`, `paperSetN`, `proposition_three_counterexample_nonprimitive`,
  `proposition_three_counterexample_nonpositive`, `proposition_three_nonprimitive_in_M`,
  `proposition_three_ne`, `primitiveSetM`, `primitiveSetN`,
  `primitiveSetM_disjoint_primitiveSetN`, `swap_mem_primitiveSetN_iff`,
  `mem_primitiveSetM_union_primitiveSetN_iff`, `positive_solution_iff_exists_mul_primitive`.

## Source correspondence

Cites `main.tex` (`arXiv:2104.08932`, Section 2, lines 166–222):
- Section 2, Claim 1 (`\begin{cl}`, lines 170–210): `step_identity_one`, `step_identity_two`,
  `step_identity_three`, `not_seven_dvd_two_mul_sub_of_seven_dvd`, `claim_one`,
  `proposition_one_elementary`.
- Section 2, Proposition 2 (`\begin{Pro}`, lines 211–214): `proposition_two_counterexample_no_pos`,
  `proposition_two_counterexample`, `proposition_two_not_forall`,
  `not_coprime_of_three_dvd_of_two_le`, `proposition_two_r21_no_coprime`,
  `proposition_two_repaired`, `proposition_two_iff_not_three_dvd`.
- Section 2, Proposition 3 (`\begin{Pro}`, lines 215–222): `paperSetM`, `paperSetN`,
  `proposition_three_counterexample_nonprimitive`, `proposition_three_counterexample_nonpositive`,
  `proposition_three_nonprimitive_in_M`, `proposition_three_ne`,
  `primitiveSetM`, `primitiveSetN`, `primitiveSetM_disjoint_primitiveSetN`,
  `swap_mem_primitiveSetN_iff`, `mem_primitiveSetM_union_primitiveSetN_iff`,
  `positive_solution_iff_exists_mul_primitive`.

## Formalization Notes

Two statements in Section 2 of `main.tex` (`arXiv:2104.08932`)
omit necessary hypotheses and are repaired above:
1. **Proposition 2 (lines 212–214)**: omits the hypothesis $3 \nmid r$. For $(a_0, b_0) = (1, 1)$,
   $r = 3$, and $n = 2$, $a^2 + b^2 + ab = 9$ has no positive integer solutions at all
   (`proposition_two_counterexample`, `proposition_two_counterexample_no_pos`). More generally,
   whenever $3 \mid r$ and $n \ge 2$, every integer solution satisfies $3 \mid a$ and $3 \mid b$
   (`not_coprime_of_three_dvd_of_two_le`), whereas for $3 \nmid r$ coprime positive solutions
   exist for all $n \ge 1$ (`proposition_two_repaired`, `proposition_two_iff_not_three_dvd`).
2. **Proposition 3 (lines 216–221)**: omits the ordering/positivity and congruence conditions
   $0 < a < b$ and $a \not\equiv b \pmod 3$ (in $M$), and omits scalar multiples of primitive
   triples. Consequently, $(0, 3, 3) \in M$ (from $a = b = 1$) fails positivity
   (`proposition_three_counterexample_nonpositive`), $(15, 9, 21) \in M$ (from $a = 1, b = 4$) is
   non-primitive, and $(6, 10, 14) = 2(3, 5, 7)$ is a positive solution outside $M \cup N$
   (`proposition_three_counterexample_nonprimitive`). Restricting to $0 < a < b$ with
   $a \not\equiv b \pmod 3$ in `primitiveSetM` and $a \equiv b \pmod 3$ in `primitiveSetN`
   characterizes all primitive positive solutions (`mem_primitiveSetM_union_primitiveSetN_iff`),
   and positive scalar multiples characterize all positive solutions
   (`positive_solution_iff_exists_mul_primitive`).
-/

public section

namespace Papers.arxiv_2104_08932

/-! ### Claim 1 and Elementary Proof of Proposition 1 -/

/-- First algebraic step identity for the quadratic form $a^2 + b^2 + ab$: replacing $(a, b)$ by
$(2b - a, 3a + b)$ multiplies the form by $7$. -/
theorem step_identity_one (a b : ℤ) :
    (2 * b - a) ^ 2 + (3 * a + b) ^ 2 + (2 * b - a) * (3 * a + b) =
      7 * (a ^ 2 + b ^ 2 + a * b) := by
  ring

/-- Second algebraic step identity for the quadratic form $a^2 + b^2 + ab$: replacing $(a, b)$ by
$(b - 2a, 3a + 2b)$ multiplies the form by $7$. -/
theorem step_identity_two (a b : ℤ) :
    (b - 2 * a) ^ 2 + (3 * a + 2 * b) ^ 2 + (b - 2 * a) * (3 * a + 2 * b) =
      7 * (a ^ 2 + b ^ 2 + a * b) := by
  ring

/-- Third algebraic step identity for the quadratic form $a^2 + b^2 + ab$: replacing $(a, b)$ by
$(2a - b, a + 3b)$ multiplies the form by $7$. -/
theorem step_identity_three (a b : ℤ) :
    (2 * a - b) ^ 2 + (a + 3 * b) ^ 2 + (2 * a - b) * (a + 3 * b) =
      7 * (a ^ 2 + b ^ 2 + a * b) := by
  ring

/-- If $\gcd(a, 7) = 1$ and $7 \mid 2b - a$, then $7 \nmid 2a - b$, because
$(2b - a) + 2(2a - b) = 3a$. -/
theorem not_seven_dvd_two_mul_sub_of_seven_dvd {a b : ℕ} (ha7 : Nat.Coprime a 7)
    (h : (7 : ℤ) ∣ 2 * (b : ℤ) - a) : ¬ ((7 : ℤ) ∣ 2 * (a : ℤ) - b) := by
  intro h2
  have ha : (7 : ℤ) ∣ (a : ℤ) := by
    have h3 : (7 : ℤ) ∣ 3 * (a : ℤ) := by
      convert dvd_add h (dvd_mul_of_dvd_right h2 2) using 1
      ring
    omega
  have hdvd1 : 7 ∣ Nat.gcd a 7 := Nat.dvd_gcd (Int.natCast_dvd.mp ha) (dvd_refl 7)
  rw [ha7.gcd_eq_one] at hdvd1
  omega

private lemma coprime_seven_of_not_seven_dvd {n : ℕ} (h : ¬ (7 ∣ n)) : Nat.Coprime n 7 :=
  ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h).symm

private lemma claim_one_step_ordered {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (ha7 : Nat.Coprime a 7) (heq : a ^ 2 + b ^ 2 + a * b = 7 ^ n) :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ Nat.Coprime c 7 ∧ c ^ 2 + d ^ 2 + c * d = 7 ^ (n + 1) := by
  have heqZ : (a : ℤ) ^ 2 + b ^ 2 + a * b = (7 : ℤ) ^ n := by exact_mod_cast heq
  by_cases hc1 : Nat.Coprime (2 * b - a) 7
  · refine ⟨2 * b - a, 3 * a + b, by omega, by omega, hc1, ?_⟩
    zify [show a ≤ 2 * b by omega]
    rw [step_identity_one, heqZ, pow_succ']
  · have hdvd1 : 7 ∣ 2 * b - a :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).not_left.mp (fun h ↦ hc1 h.symm)
    have hdvd1Z : (7 : ℤ) ∣ 2 * (b : ℤ) - a := by
      have : (7 : ℤ) ∣ ((2 * b - a : ℕ) : ℤ) := Int.natCast_dvd.mpr hdvd1
      rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at this
    have hndvdZ := not_seven_dvd_two_mul_sub_of_seven_dvd ha7 hdvd1Z
    have hne : 2 * a ≠ b := by
      intro h; apply hndvdZ; rw [show 2 * (a : ℤ) - b = 0 by omega]; exact dvd_zero 7
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨b - 2 * a, 3 * a + 2 * b, by omega, by omega, ?_, ?_⟩
      · refine coprime_seven_of_not_seven_dvd fun hdvd ↦ hndvdZ ?_
        have hdvdZ : (7 : ℤ) ∣ ((b - 2 * a : ℕ) : ℤ) := Int.natCast_dvd.mpr hdvd
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at hdvdZ
        simpa [neg_sub] using dvd_neg.mpr hdvdZ
      · zify [show 2 * a ≤ b by omega]
        rw [step_identity_two, heqZ, pow_succ']
    · refine ⟨2 * a - b, a + 3 * b, by omega, by omega, ?_, ?_⟩
      · refine coprime_seven_of_not_seven_dvd fun hdvd ↦ hndvdZ ?_
        have hdvdZ : (7 : ℤ) ∣ ((2 * a - b : ℕ) : ℤ) := Int.natCast_dvd.mpr hdvd
        rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at hdvdZ
      · zify [show b ≤ 2 * a by omega]
        rw [step_identity_three, heqZ, pow_succ']

private lemma ne_of_sq_add_sq_add_mul_eq_seven_pow {a b n : ℕ}
    (heq : a ^ 2 + b ^ 2 + a * b = 7 ^ n) : a ≠ b := by
  rintro rfl
  have h37 : 3 ∣ 7 := (by decide : Nat.Prime 3).dvd_of_dvd_pow ⟨a ^ 2, by linarith⟩
  revert h37; decide

private lemma coprime_seven_right_of_eq_seven_pow {a b n : ℕ} (hn : 1 ≤ n)
    (ha7 : Nat.Coprime a 7) (heq : a ^ 2 + b ^ 2 + a * b = 7 ^ n) : Nat.Coprime b 7 := by
  refine coprime_seven_of_not_seven_dvd fun hb7 ↦ ?_
  have ha2 : 7 ∣ a ^ 2 := by
    have hsum : 7 ∣ a ^ 2 + b ^ 2 + a * b := heq ▸ dvd_pow_self 7 (by omega)
    have hrest : 7 ∣ b ^ 2 + a * b :=
      dvd_add (dvd_pow hb7 two_ne_zero) (dvd_mul_of_dvd_right hb7 a)
    exact (Nat.dvd_add_iff_left hrest).mpr (by simpa [add_assoc] using hsum)
  have hdvd1 : 7 ∣ Nat.gcd a 7 :=
    Nat.dvd_gcd ((by decide : Nat.Prime 7).dvd_of_dvd_pow ha2) (dvd_refl 7)
  rw [ha7.gcd_eq_one] at hdvd1
  omega

/-- For every integer $n \ge 1$, there exist positive integers $a, b$ with $\gcd(a, 7) = 1$ and
$a^2 + b^2 + ab = 7^n$. -/
theorem claim_one :
    ∀ n : ℕ, 1 ≤ n →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a 7 ∧ a ^ 2 + b ^ 2 + a * b = 7 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
  | succ k hk ih =>
    obtain ⟨a, b, ha, hb, ha7, heq⟩ := ih
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact claim_one_step_ordered ha hab ha7 heq
    · exact absurd rfl (ne_of_sq_add_sq_add_mul_eq_seven_pow heq)
    · exact claim_one_step_ordered hb hba (coprime_seven_right_of_eq_seven_pow hk ha7 heq)
        (by linarith)

/-- For every integer $n \ge 1$, there exist relatively prime positive integers $a, b$ such that
$a^2 + b^2 + ab = 7^n$. -/
theorem proposition_one_elementary :
    ∀ n : ℕ, 1 ≤ n →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + b ^ 2 + a * b = 7 ^ n := by
  intro n hn
  obtain ⟨a, b, ha, hb, ha7, heq⟩ := claim_one n hn
  refine ⟨a, b, ha, hb, ?_, heq⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd7 : Nat.gcd a b ∣ 7 ^ n := by
    rw [← heq]
    exact dvd_add (dvd_add (dvd_pow (Nat.gcd_dvd_left a b) two_ne_zero)
      (dvd_pow (Nat.gcd_dvd_right a b) two_ne_zero))
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b)
  have h1 := Nat.dvd_gcd (Nat.gcd_dvd_left a b) hdvd7
  rw [(ha7.pow_right n).gcd_eq_one] at h1
  exact Nat.dvd_one.mp h1

/-! ### Proposition 2: Counterexample, Obstruction, and Sharp Repaired Theorem -/

/-- The equation $a^2 + b^2 + ab = 3^2$ has no solutions in positive integers $a, b$. -/
theorem proposition_two_counterexample_no_pos :
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 + a * b = 3 ^ 2 := by
  rintro ⟨a, b, ha, hb, heq⟩
  have ha3 : a < 3 := by nlinarith
  have hb3 : b < 3 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-- Counterexample for $(a_0, b_0) = (1, 1)$ and $r = 1^2 + 1^2 + 1 \cdot 1 = 3$ at $n = 2$:
$a_0, b_0$ are positive and coprime, yet $a^2 + b^2 + ab = r^2$ has no positive coprime
solution. -/
theorem proposition_two_counterexample :
    let r := 1 ^ 2 + 1 ^ 2 + 1 * 1
    0 < 1 ∧ 0 < 1 ∧ Nat.Coprime 1 1 ∧
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + b ^ 2 + a * b = r ^ 2 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨a, b, ha, hb, _, heq⟩
  exact proposition_two_counterexample_no_pos ⟨a, b, ha, hb, heq⟩

/-- Direct refutation of the unamended universal statement for $a^2 + b^2 + ab = r^n$. -/
theorem proposition_two_not_forall :
    ¬ (∀ r a₀ b₀ n : ℕ, 0 < a₀ → 0 < b₀ → Nat.Coprime a₀ b₀ →
      r = a₀ ^ 2 + b₀ ^ 2 + a₀ * b₀ → 1 ≤ n →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + b ^ 2 + a * b = r ^ n) := by
  intro h
  obtain ⟨a, b, ha, hb, hcop, heq⟩ :=
    h (1 ^ 2 + 1 ^ 2 + 1 * 1) 1 1 2 (by decide) (by decide) (by decide) rfl (by decide)
  exact proposition_two_counterexample.2.2.2 ⟨a, b, ha, hb, hcop, heq⟩

private lemma three_dvd_of_three_dvd_sq {x : ℤ} (h : (3 : ℤ) ∣ x ^ 2) : (3 : ℤ) ∣ x :=
  ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_or_dvd
    (by simpa [sq] using h)).elim id id

/-- Whenever $3 \mid r$ and $n \ge 2$, every integer solution $(a, b)$ of $a^2 + b^2 + ab = r^n$
satisfies $3 \mid a$ and $3 \mid b$. -/
theorem not_coprime_of_three_dvd_of_two_le {r n : ℕ} (hr : 3 ∣ r) (hn : 2 ≤ n) {a b : ℤ}
    (heq : a ^ 2 + b ^ 2 + a * b = (r : ℤ) ^ n) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have h9r : (9 : ℤ) ∣ (r : ℤ) ^ n := by
    have hpow : (3 : ℤ) ^ 2 ∣ (r : ℤ) ^ n :=
      dvd_trans (pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hr) 2) (pow_dvd_pow _ hn)
    simpa using hpow
  obtain ⟨m, hm⟩ := h9r
  have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 * (9 * m) := by linarith
  have h3_sq1 : (3 : ℤ) ∣ (2 * a + b) ^ 2 := ⟨12 * m - b ^ 2, by linarith⟩
  obtain ⟨k, hk⟩ := three_dvd_of_three_dvd_sq h3_sq1
  rw [hk] at h4
  have h3_sq2 : (3 : ℤ) ∣ b ^ 2 :=
    ⟨4 * m - k ^ 2, by linarith [show (3 * k) ^ 2 = 9 * k ^ 2 by ring]⟩
  have hb3 : (3 : ℤ) ∣ b := three_dvd_of_three_dvd_sq h3_sq2
  exact ⟨by omega, hb3⟩

/-- Concrete composite counterexample for $3 \mid r$: taking $(a_0, b_0) = (1, 4)$ gives
$r = 1^2 + 4^2 + 1 \cdot 4 = 21$ with $\gcd(1, 4) = 1$, and at $n = 2$ positive solutions exist
(such as $(9, 15)$), yet no positive coprime solution exists. -/
theorem proposition_two_r21_no_coprime :
    let r := 1 ^ 2 + 4 ^ 2 + 1 * 4
    0 < 1 ∧ 0 < 4 ∧ Nat.Coprime 1 4 ∧
      (9 ^ 2 + 15 ^ 2 + 9 * 15 = r ^ 2) ∧
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + b ^ 2 + a * b = r ^ 2 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨a, b, _, _, hcop, heq⟩
  have heqZ : (a : ℤ) ^ 2 + b ^ 2 + a * b = ((21 : ℕ) : ℤ) ^ 2 := by exact_mod_cast heq
  obtain ⟨ha3, hb3⟩ := not_coprime_of_three_dvd_of_two_le (by decide) (le_refl 2) heqZ
  have hdvd1 : 3 ∣ Nat.gcd a b := Nat.dvd_gcd (Int.natCast_dvd.mp ha3) (Int.natCast_dvd.mp hb3)
  rw [hcop.gcd_eq_one] at hdvd1
  omega

private abbrev EisensteinOrder : Type := QuadraticAlgebra.OmegaOrder 1 (-3)

private lemma eisenstein_discr_neg :
    QuadraticAlgebra.discr (1 ^ 2 * (((-3 : ℤ) - 1) / 4)) 1 < 0 := by
  rw [QuadraticAlgebra.OmegaOrder.discr_eq (by decide)]; decide

private lemma eisenstein_norm_eq (z : EisensteinOrder) :
    z.norm = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by
  rw [QuadraticAlgebra.OmegaOrder.norm_eq (by decide : (-3 : ℤ) % 4 = 1)]
  rw [show ((1 - -3 : ℤ) / 4) = 1 by decide]
  ring

private lemma not_sq_eq_prime {p : ℕ} (hp : Nat.Prime p) (k : ℤ) : k ^ 2 ≠ (p : ℤ) := by
  intro hk
  have hp2 := hp.two_le
  have hZ : (k.natAbs : ℤ) * k.natAbs = (p : ℤ) := by rw [← sq, Int.natAbs_sq, hk]
  have hnat : k.natAbs * k.natAbs = p := by exact_mod_cast hZ
  rcases hp.eq_one_or_self_of_dvd k.natAbs ⟨k.natAbs, hnat.symm⟩ with h1 | hp'
  · rw [h1] at hnat; omega
  · rw [hp'] at hnat; nlinarith

private lemma not_three_mul_sq_eq_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℤ) :
    3 * k ^ 2 ≠ (p : ℤ) := by
  intro hk
  have hZ : 3 * (k.natAbs : ℤ) ^ 2 = (p : ℤ) := by rw [Int.natAbs_sq, hk]
  have hnat : 3 * k.natAbs ^ 2 = p := by exact_mod_cast hZ
  exact hp3 ((hp.eq_one_or_self_of_dvd 3 ⟨k.natAbs ^ 2, hnat.symm⟩).resolve_left (by decide)).symm

private lemma eq_prime_of_mul_eq_prime_sq {p : ℕ} (hp : Nat.Prime p) {x y : ℤ}
    (hx : 1 < x) (hy : 1 < y) (hxy : x * y = (p : ℤ) * p) : x = (p : ℤ) := by
  have hZ : (x.natAbs : ℤ) * y.natAbs = (p : ℤ) * p := by
    rw [Int.ofNat_natAbs_of_nonneg (by omega), Int.ofNat_natAbs_of_nonneg (by omega), hxy]
  have hnat : x.natAbs * y.natAbs = p * p := by exact_mod_cast hZ
  have hy_gt : 1 < y.natAbs := by omega
  rcases hp.dvd_mul.mp ⟨p, hnat⟩ with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmy : m * y.natAbs = p := by nlinarith [hp.pos]
    have hy_eq : y.natAbs = p :=
      (hp.eq_one_or_self_of_dvd y.natAbs ⟨m, by rw [← hmy, mul_comm]⟩).resolve_left (by omega)
    have hx_eq : x.natAbs = p := by nlinarith [hp.pos]
    omega
  · have hmx : x.natAbs * m = p := by nlinarith [hp.pos]
    have hx_eq : x.natAbs = p :=
      (hp.eq_one_or_self_of_dvd x.natAbs ⟨m, hmx.symm⟩).resolve_left (by omega)
    omega

private lemma not_associated_star_of_prime_norm {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    {π : EisensteinOrder} (hnorm : π.norm = (p : ℤ)) : ¬ Associated π (star π) := by
  rintro ⟨u, hu⟩
  have hu_norm : (u : EisensteinOrder).norm = 1 :=
    (QuadraticAlgebra.isUnit_iff_norm_eq_one_of_discr_nonpos eisenstein_discr_neg.le
      (u : EisensteinOrder)).mp u.isUnit
  have hu_eq : (u : EisensteinOrder).re ^ 2 + (u : EisensteinOrder).re * (u : EisensteinOrder).im +
      (u : EisensteinOrder).im ^ 2 = 1 := by rw [← eisenstein_norm_eq]; exact hu_norm
  have hπ_eq : π.re ^ 2 + π.re * π.im + π.im ^ 2 = (p : ℤ) := by
    rw [← eisenstein_norm_eq]; exact hnorm
  set u₁ := (u : EisensteinOrder).re
  set u₂ := (u : EisensteinOrder).im
  have hu_mk : (u : EisensteinOrder) = ⟨u₁, u₂⟩ := by ext <;> rfl
  have h4 : (2 * u₁ + u₂) ^ 2 + 3 * u₂ ^ 2 = 4 := by linear_combination 4 * hu_eq
  have hu₂_sq : u₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * u₁ + u₂)]
  have hu₂_lo : -1 ≤ u₂ := by nlinarith
  have hu₂_hi : u₂ ≤ 1 := by nlinarith
  have h2u_sq : (2 * u₁ + u₂) ^ 2 ≤ 4 := by nlinarith [sq_nonneg u₂]
  have hu₁_lo : -2 ≤ u₁ := by nlinarith
  have hu₁_hi : u₁ ≤ 2 := by nlinarith
  rw [hu_mk] at hu
  have hre := congrArg QuadraticAlgebra.re hu
  have him := congrArg QuadraticAlgebra.im hu
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star] at hre him
  norm_num at hre him
  interval_cases u₂ <;> interval_cases u₁ <;> try omega
  · have h0 : π.re = 0 := by linarith
    exact not_sq_eq_prime hp π.im (by rw [h0] at hπ_eq; linarith)
  · have h0 : π.re = π.im := by linarith
    exact not_three_mul_sq_eq_prime hp hp3 π.im (by rw [h0] at hπ_eq; linarith)
  · have h0 : π.im = -2 * π.re := by linarith
    exact not_three_mul_sq_eq_prime hp hp3 π.re (by rw [h0] at hπ_eq; linarith)
  · have h0 : π.im = 0 := by linarith
    exact not_sq_eq_prime hp π.re (by rw [h0] at hπ_eq; linarith)
  · have h0 : π.im = -π.re := by linarith
    exact not_sq_eq_prime hp π.re (by rw [h0] at hπ_eq; linarith)
  · have h0 : π.re = -2 * π.im := by linarith
    exact not_three_mul_sq_eq_prime hp hp3 π.im (by rw [h0] at hπ_eq; linarith)

private lemma eisenstein_pow_coprime {a₀ b₀ n : ℕ} (hcop₀ : Nat.Coprime a₀ b₀)
    (hr3 : ¬ (3 ∣ a₀ ^ 2 + b₀ ^ 2 + a₀ * b₀)) :
    let α : EisensteinOrder := ⟨(a₀ : ℤ), (b₀ : ℤ)⟩
    Nat.Coprime (α ^ n).re.natAbs (α ^ n).im.natAbs := by
  intro α
  let _ : EuclideanDomain EisensteinOrder :=
    QuadraticAlgebra.OmegaOrder.euclideanDomainOfGeNegEleven (by decide) (by decide) (by decide)
  by_contra hncop
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr hncop)
  have hp2 : 2 ≤ p := hp.two_le
  have hpre : (p : ℤ) ∣ (α ^ n).re := Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
  have hpim : (p : ℤ) ∣ (α ^ n).im := Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))
  have hp_dvd_pow : (p : EisensteinOrder) ∣ α ^ n := by
    obtain ⟨u, hu⟩ := hpre; obtain ⟨v, hv⟩ := hpim
    exact ⟨⟨u, v⟩, by ext <;> simp [hu, hv]⟩
  have hα_norm : α.norm = ((a₀ ^ 2 + b₀ ^ 2 + a₀ * b₀ : ℕ) : ℤ) := by
    rw [eisenstein_norm_eq]; push_cast; ring
  have hp_dvd_r : p ∣ a₀ ^ 2 + b₀ ^ 2 + a₀ * b₀ := by
    have hnorm_eq : (α ^ n).re ^ 2 + (α ^ n).re * (α ^ n).im + (α ^ n).im ^ 2 =
        ((a₀ ^ 2 + b₀ ^ 2 + a₀ * b₀ : ℕ) : ℤ) ^ n := by
      rw [← eisenstein_norm_eq, map_pow, hα_norm]
    obtain ⟨u, hu⟩ := hpre; obtain ⟨v, hv⟩ := hpim
    have hp2' : (p : ℤ) ^ 2 ∣ ((a₀ ^ 2 + b₀ ^ 2 + a₀ * b₀ : ℕ) : ℤ) ^ n := by
      refine ⟨u ^ 2 + u * v + v ^ 2, ?_⟩
      rw [← hnorm_eq, hu, hv]
      ring
    exact hp.dvd_of_dvd_pow (dvd_trans ⟨p, sq p⟩ (by exact_mod_cast hp2'))
  have hp3 : p ≠ 3 := fun h ↦ hr3 (h ▸ hp_dvd_r)
  have hp_not_unit : ¬ IsUnit (p : EisensteinOrder) :=
    QuadraticAlgebra.OmegaOrder.not_isUnit_intCast one_ne_zero (by decide) (by decide)
      (by omega) (by omega)
  have hp_dvd_α : (p : EisensteinOrder) ∣ α := by
    by_cases hirr : Irreducible (p : EisensteinOrder)
    · exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr).dvd_of_dvd_pow hp_dvd_pow
    · have hp_ne : (p : EisensteinOrder) ≠ 0 :=
        Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
      rw [irreducible_iff] at hirr; push Not at hirr
      obtain ⟨π, γ, hfac, hπ_nu, hγ_nu⟩ := hirr hp_not_unit
      have hπ0 : π ≠ 0 := fun h ↦ hp_ne (by rw [hfac, h, zero_mul])
      have hγ0 : γ ≠ 0 := fun h ↦ hp_ne (by rw [hfac, h, mul_zero])
      have hπ_norm : π.norm = (p : ℤ) := eq_prime_of_mul_eq_prime_sq hp
        ((QuadraticAlgebra.one_lt_norm_iff_of_discr_neg eisenstein_discr_neg hπ0).mpr hπ_nu)
        ((QuadraticAlgebra.one_lt_norm_iff_of_discr_neg eisenstein_discr_neg hγ0).mpr hγ_nu)
        (by rw [← map_mul, ← hfac, QuadraticAlgebra.norm_natCast, sq])
      have hγ_eq : γ = star π := mul_left_cancel₀ hπ0
        (by rw [← hfac, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hπ_norm]; rfl)
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (QuadraticAlgebra.irreducible_of_prime_norm (hπ_norm.symm ▸ hp_int))
      have hstar_prime : Prime (star π) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (QuadraticAlgebra.irreducible_of_prime_norm
          ((QuadraticAlgebra.norm_star π).trans hπ_norm ▸ hp_int))
      obtain ⟨β, hβ⟩ := hπ_prime.dvd_of_dvd_pow (dvd_trans ⟨γ, hfac⟩ hp_dvd_pow)
      have hstar_dvd : star π ∣ π * β :=
        hβ ▸ hstar_prime.dvd_of_dvd_pow (dvd_trans ⟨π, by rw [hfac, hγ_eq, mul_comm]⟩ hp_dvd_pow)
      rcases hstar_prime.dvd_or_dvd hstar_dvd with ⟨w, hw⟩ | ⟨δ, hδ⟩
      · rcases hπ_prime.irreducible.isUnit_or_isUnit hw with hsu | hwu
        · exact absurd hsu hstar_prime.not_isUnit
        · exact absurd (Associated.symm ⟨hwu.unit, hw.symm⟩)
            (not_associated_star_of_prime_norm hp hp3 hπ_norm)
      · exact ⟨δ, by rw [hfac, hγ_eq, hβ, hδ, mul_assoc]⟩
  obtain ⟨β, hβ⟩ := hp_dvd_α
  have ha₀ : p ∣ a₀ := Int.natCast_dvd.mp
    ⟨β.re, by simpa [α] using congrArg QuadraticAlgebra.re hβ⟩
  have hb₀ : p ∣ b₀ := Int.natCast_dvd.mp
    ⟨β.im, by simpa [α] using congrArg QuadraticAlgebra.im hβ⟩
  have hdvd1 : p ∣ Nat.gcd a₀ b₀ := Nat.dvd_gcd ha₀ hb₀
  rw [hcop₀.gcd_eq_one] at hdvd1
  exact hp.not_dvd_one hdvd1

private lemma coprime_neg_add_of_coprime {x y : ℤ} (h : Nat.Coprime x.natAbs y.natAbs) :
    Nat.Coprime (-y).natAbs (x + y).natAbs := by
  rw [Int.natAbs_neg, Nat.coprime_iff_gcd_eq_one]
  refine Nat.dvd_antisymm ?_ (Nat.one_dvd _)
  set d := Nat.gcd y.natAbs (x + y).natAbs
  have hdy : (d : ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdxy : (d : ℤ) ∣ x + y := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hdx : (d : ℤ) ∣ x := by simpa using dvd_sub hdxy hdy
  have hdvd : d ∣ Nat.gcd x.natAbs y.natAbs :=
    Nat.dvd_gcd (Int.natCast_dvd.mp hdx) (Nat.gcd_dvd_left _ _)
  rwa [h.gcd_eq_one] at hdvd

private lemma exists_pos_coprime_of_pos_neg_int_solution {x y : ℤ} {m : ℕ}
    (hx : 0 < x) (hy : y < 0) (hxy : x + y ≠ 0)
    (hcop : Nat.Coprime x.natAbs y.natAbs) (heq : x ^ 2 + x * y + y ^ 2 = (m : ℤ)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + b ^ 2 + a * b = m := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · refine ⟨(-(x + y)).natAbs, x.natAbs, by omega, by omega, ?_, ?_⟩
    · have h1 := coprime_neg_add_of_coprime hcop.symm
      rw [add_comm y x, Int.natAbs_neg] at h1
      rw [Int.natAbs_neg]; exact h1.symm
    · zify; rw [abs_of_pos (by omega), abs_of_pos hx]; linear_combination heq
  · refine ⟨(-y).natAbs, (x + y).natAbs, by omega, by omega, coprime_neg_add_of_coprime hcop, ?_⟩
    zify; rw [abs_of_pos (by omega), abs_of_pos hgt]; linear_combination heq

private lemma exists_pos_coprime_of_int_solution {x y : ℤ} {m : ℕ} (hm : 1 < m)
    (hcop : Nat.Coprime x.natAbs y.natAbs) (heq : x ^ 2 + x * y + y ^ 2 = (m : ℤ)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + b ^ 2 + a * b = m := by
  have hx0 : x ≠ 0 := by
    rintro rfl; simp only [Int.natAbs_zero, Nat.coprime_zero_left] at hcop
    have hy1 : y ^ 2 = 1 := by rw [← Int.natAbs_sq, hcop]; norm_num
    omega
  have hy0 : y ≠ 0 := by
    rintro rfl; simp only [Int.natAbs_zero, Nat.coprime_zero_right] at hcop
    have hx1 : x ^ 2 = 1 := by rw [← Int.natAbs_sq, hcop]; norm_num
    omega
  have hxy0 : x + y ≠ 0 := by
    intro hsum; have hy_eq : y = -x := by omega
    rw [hy_eq, Int.natAbs_neg, Nat.coprime_self] at hcop
    have hx1 : x ^ 2 = 1 := by rw [← Int.natAbs_sq, hcop]; norm_num
    have hxm : x ^ 2 = (m : ℤ) := by
      have hsub : x ^ 2 + x * (-x) + (-x) ^ 2 = (m : ℤ) := hy_eq ▸ heq
      linear_combination hsub
    omega
  rcases lt_or_gt_of_ne hx0 with hx | hx <;> rcases lt_or_gt_of_ne hy0 with hy | hy
  · refine ⟨(-x).natAbs, (-y).natAbs, by omega, by omega, by simpa using hcop, ?_⟩
    zify; rw [abs_of_pos (by omega), abs_of_pos (by omega)]; linear_combination heq
  · obtain ⟨a, b, ha, hb, hcop', heq'⟩ :=
      exists_pos_coprime_of_pos_neg_int_solution (by omega : 0 < -x) (by omega : -y < 0)
        (by omega : -x + -y ≠ 0) (by simpa using hcop) (by linear_combination heq)
    exact ⟨b, a, hb, ha, hcop'.symm, by linarith⟩
  · exact exists_pos_coprime_of_pos_neg_int_solution hx hy hxy0 hcop heq
  · refine ⟨x.natAbs, y.natAbs, by omega, by omega, hcop, ?_⟩
    zify; rw [abs_of_pos hx, abs_of_pos hy]; linarith

/-- Repaired general existence theorem for $a^2 + b^2 + ab = r^n$: if $r = a_0^2 + b_0^2 + a_0 b_0$
with $a_0, b_0 > 0$, $\gcd(a_0, b_0) = 1$, and $3 \nmid r$, then for every $n \ge 1$ there exist
positive coprime integers $a, b$ with $a^2 + b^2 + ab = r^n$. -/
theorem proposition_two_repaired (r a₀ b₀ n : ℕ) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hcop₀ : Nat.Coprime a₀ b₀) (hr : r = a₀ ^ 2 + b₀ ^ 2 + a₀ * b₀) (hr3 : ¬ (3 ∣ r))
    (hn : 1 ≤ n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + b ^ 2 + a * b = r ^ n := by
  subst hr
  set α : EisensteinOrder := ⟨(a₀ : ℤ), (b₀ : ℤ)⟩
  have hcop := eisenstein_pow_coprime (n := n) hcop₀ hr3
  have hα_norm : α.norm = ((a₀ ^ 2 + b₀ ^ 2 + a₀ * b₀ : ℕ) : ℤ) := by
    rw [eisenstein_norm_eq]; push_cast; ring
  have hnorm_eq : (α ^ n).re ^ 2 + (α ^ n).re * (α ^ n).im + (α ^ n).im ^ 2 =
      ((a₀ ^ 2 + b₀ ^ 2 + a₀ * b₀) ^ n : ℕ) := by
    rw [← eisenstein_norm_eq, map_pow, hα_norm, Nat.cast_pow]
  exact exists_pos_coprime_of_int_solution (one_lt_pow₀ (by nlinarith) (by omega)) hcop hnorm_eq

/-- Sharp criterion for $a^2 + b^2 + ab = r^n$: when $r = a_0^2 + b_0^2 + a_0 b_0$ with
$a_0, b_0 > 0$ and $\gcd(a_0, b_0) = 1$, positive coprime solutions exist for all $n \ge 1$ if and
only if $3 \nmid r$. -/
theorem proposition_two_iff_not_three_dvd {r a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hcop₀ : Nat.Coprime a₀ b₀) (hr : r = a₀ ^ 2 + b₀ ^ 2 + a₀ * b₀) :
    (∀ n : ℕ, 1 ≤ n →
        ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + b ^ 2 + a * b = r ^ n) ↔
      ¬ (3 ∣ r) := by
  refine ⟨fun hall hr3 ↦ ?_,
    fun hr3 n hn ↦ proposition_two_repaired r a₀ b₀ n ha₀ hb₀ hcop₀ hr hr3 hn⟩
  obtain ⟨a, b, _, _, hcop, heq⟩ := hall 2 (by decide)
  have heqZ : (a : ℤ) ^ 2 + b ^ 2 + a * b = (r : ℤ) ^ 2 := by exact_mod_cast heq
  obtain ⟨ha3, hb3⟩ := not_coprime_of_three_dvd_of_two_le hr3 (le_refl 2) heqZ
  have hdvd1 : 3 ∣ Nat.gcd a b := Nat.dvd_gcd (Int.natCast_dvd.mp ha3) (Int.natCast_dvd.mp hb3)
  rw [hcop.gcd_eq_one] at hdvd1
  omega

/-! ### Proposition 3: Disproof and Sharp Repaired Parametrization -/

/-- The unamended set $M = \{(b^2 - a^2, a^2 + 2ab, a^2 + b^2 + ab) \mid \gcd(a, b) = 1\}$ from
Section 2 of the paper. -/
@[expose] def paperSetM : Set (ℕ × ℕ × ℕ) :=
  {t | ∃ a b : ℕ, Nat.Coprime a b ∧ t = (b ^ 2 - a ^ 2, a ^ 2 + 2 * a * b, a ^ 2 + b ^ 2 + a * b)}

/-- Definitional formula for `paperSetM`. -/
lemma paperSetM_def :
    paperSetM =
      {t | ∃ a b : ℕ, Nat.Coprime a b ∧
        t = (b ^ 2 - a ^ 2, a ^ 2 + 2 * a * b, a ^ 2 + b ^ 2 + a * b)} := rfl

/-- Membership characterization for `paperSetM`. -/
@[simp, grind =]
lemma mem_paperSetM_iff (x y z : ℕ) :
    (x, y, z) ∈ paperSetM ↔
      ∃ a b : ℕ, Nat.Coprime a b ∧
        x = b ^ 2 - a ^ 2 ∧ y = a ^ 2 + 2 * a * b ∧ z = a ^ 2 + b ^ 2 + a * b := by
  rw [paperSetM_def]; simp only [Set.mem_ofPred_eq, Prod.mk.injEq]

/-- The unamended set $N = \{((b^2 - a^2)/3, (a^2 + 2ab)/3, (a^2 + b^2 + ab)/3) \mid
a \equiv b \pmod 3, \gcd(a, b) = 1\}$ from Section 2 of the paper. -/
@[expose] def paperSetN : Set (ℕ × ℕ × ℕ) :=
  {t | ∃ a b : ℕ, a % 3 = b % 3 ∧ Nat.Coprime a b ∧
    t = ((b ^ 2 - a ^ 2) / 3, (a ^ 2 + 2 * a * b) / 3, (a ^ 2 + b ^ 2 + a * b) / 3)}

/-- Definitional formula for `paperSetN`. -/
lemma paperSetN_def :
    paperSetN =
      {t | ∃ a b : ℕ, a % 3 = b % 3 ∧ Nat.Coprime a b ∧
        t = ((b ^ 2 - a ^ 2) / 3, (a ^ 2 + 2 * a * b) / 3, (a ^ 2 + b ^ 2 + a * b) / 3)} := rfl

/-- Membership characterization for `paperSetN`. -/
@[simp, grind =]
lemma mem_paperSetN_iff (x y z : ℕ) :
    (x, y, z) ∈ paperSetN ↔
      ∃ a b : ℕ, a % 3 = b % 3 ∧ Nat.Coprime a b ∧
        x = (b ^ 2 - a ^ 2) / 3 ∧ y = (a ^ 2 + 2 * a * b) / 3 ∧
        z = (a ^ 2 + b ^ 2 + a * b) / 3 := by
  rw [paperSetN_def]; simp only [Set.mem_ofPred_eq, Prod.mk.injEq]

/-- Non-primitive counterexample to the unamended parametrization: $(6, 10, 14) = 2(3, 5, 7)$
solves $x^2 + y^2 + xy = z^2$ in positive integers, yet lies outside $M \cup N$. -/
theorem proposition_three_counterexample_nonprimitive :
    0 < 6 ∧ 0 < 10 ∧ 0 < 14 ∧ 6 ^ 2 + 10 ^ 2 + 6 * 10 = 14 ^ 2 ∧
      (6, 10, 14) ∉ paperSetM ∪ paperSetN := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [Set.mem_union, mem_paperSetM_iff, mem_paperSetN_iff]
  rintro (⟨a, b, _, hx, hy, hz⟩ | ⟨a, b, _, _, hx, hy, hz⟩)
  · have ha : a ≤ 3 := by nlinarith
    have hb : b ≤ 3 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · have hlt : a ^ 2 + b ^ 2 + a * b < 45 := by omega
    have ha : a ≤ 6 := by nlinarith
    have hb : b ≤ 6 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega

/-- Non-positive counterexample to the unamended parametrization: $(0, 3, 3) \in M$ (from
$a = b = 1$), yet its first coordinate is not positive. -/
theorem proposition_three_counterexample_nonpositive :
    (0, 3, 3) ∈ paperSetM ∧ ¬ (0 < 0) :=
  ⟨mem_paperSetM_iff 0 3 3 |>.mpr ⟨1, 1, Nat.coprime_one_left 1, rfl, rfl, rfl⟩, Nat.lt_irrefl 0⟩

/-- Even with positive parameters $a = 1, b = 4$, $(15, 9, 21) \in M$ is non-primitive
($\gcd(15, 9) = 3$). -/
theorem proposition_three_nonprimitive_in_M :
    (15, 9, 21) ∈ paperSetM ∧ ¬ Nat.Coprime 15 9 :=
  ⟨mem_paperSetM_iff 15 9 21 |>.mpr ⟨1, 4, by decide, rfl, rfl, rfl⟩, by decide⟩

/-- The set of positive integer solutions of $x^2 + y^2 + xy = z^2$ is not equal to
`paperSetM ∪ paperSetN`. -/
theorem proposition_three_ne :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.1 * t.2.1 = t.2.2 ^ 2} ≠ paperSetM ∪ paperSetN := by
  intro h
  have hmem : (6, 10, 14) ∈ paperSetM ∪ paperSetN := by
    rw [← h]
    exact ⟨by decide, by decide, by decide, by decide⟩
  exact proposition_three_counterexample_nonprimitive.2.2.2.2 hmem

/-- The repaired primitive family $M_{>0} = \{(b^2 - a^2, a^2 + 2ab, a^2 + b^2 + ab) \mid
0 < a < b, a \not\equiv b \pmod 3, \gcd(a, b) = 1\}$. -/
@[expose] def primitiveSetM : Set (ℕ × ℕ × ℕ) :=
  {t | ∃ a b : ℕ, 0 < a ∧ a < b ∧ a % 3 ≠ b % 3 ∧ Nat.Coprime a b ∧
    t = (b ^ 2 - a ^ 2, a ^ 2 + 2 * a * b, a ^ 2 + b ^ 2 + a * b)}

/-- Definitional formula for `primitiveSetM`. -/
lemma primitiveSetM_def :
    primitiveSetM =
      {t | ∃ a b : ℕ, 0 < a ∧ a < b ∧ a % 3 ≠ b % 3 ∧ Nat.Coprime a b ∧
        t = (b ^ 2 - a ^ 2, a ^ 2 + 2 * a * b, a ^ 2 + b ^ 2 + a * b)} := rfl

/-- Membership characterization for `primitiveSetM`. -/
@[simp, grind =]
lemma mem_primitiveSetM_iff (x y z : ℕ) :
    (x, y, z) ∈ primitiveSetM ↔
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ a % 3 ≠ b % 3 ∧ Nat.Coprime a b ∧
        x = b ^ 2 - a ^ 2 ∧ y = a ^ 2 + 2 * a * b ∧ z = a ^ 2 + b ^ 2 + a * b := by
  rw [primitiveSetM_def]; simp only [Set.mem_ofPred_eq, Prod.mk.injEq]

/-- The repaired primitive family $N_{>0} = \{((b^2 - a^2)/3, (a^2 + 2ab)/3, (a^2 + b^2 + ab)/3)
\mid 0 < a < b, a \equiv b \pmod 3, \gcd(a, b) = 1\}$. -/
@[expose] def primitiveSetN : Set (ℕ × ℕ × ℕ) :=
  {t | ∃ a b : ℕ, 0 < a ∧ a < b ∧ a % 3 = b % 3 ∧ Nat.Coprime a b ∧
    t = ((b ^ 2 - a ^ 2) / 3, (a ^ 2 + 2 * a * b) / 3, (a ^ 2 + b ^ 2 + a * b) / 3)}

/-- Definitional formula for `primitiveSetN`. -/
lemma primitiveSetN_def :
    primitiveSetN =
      {t | ∃ a b : ℕ, 0 < a ∧ a < b ∧ a % 3 = b % 3 ∧ Nat.Coprime a b ∧
        t = ((b ^ 2 - a ^ 2) / 3, (a ^ 2 + 2 * a * b) / 3, (a ^ 2 + b ^ 2 + a * b) / 3)} := rfl

/-- Membership characterization for `primitiveSetN`. -/
@[simp, grind =]
lemma mem_primitiveSetN_iff (x y z : ℕ) :
    (x, y, z) ∈ primitiveSetN ↔
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ a % 3 = b % 3 ∧ Nat.Coprime a b ∧
        x = (b ^ 2 - a ^ 2) / 3 ∧ y = (a ^ 2 + 2 * a * b) / 3 ∧
        z = (a ^ 2 + b ^ 2 + a * b) / 3 := by
  rw [primitiveSetN_def]; simp only [Set.mem_ofPred_eq, Prod.mk.injEq]

/-- The two primitive families `primitiveSetM` and `primitiveSetN` are disjoint. -/
theorem primitiveSetM_disjoint_primitiveSetN : Disjoint primitiveSetM primitiveSetN := by
  rw [Set.disjoint_left]
  rintro ⟨x, y, z⟩ hM hN
  rw [mem_primitiveSetM_iff] at hM; rw [mem_primitiveSetN_iff] at hN
  obtain ⟨a, b, _, hab, _, _, hxM, hyM, _⟩ := hM
  obtain ⟨c, d, _, hcd, hmodN, hcopN, hxN, hyN, _⟩ := hN
  have h1 : ((x : ℤ) - y) % 3 ≠ 2 := by
    have hxy : (x : ℤ) - y = ((b : ℤ) - a) ^ 2 - 3 * (a : ℤ) ^ 2 := by
      zify [Nat.pow_le_pow_left hab.le 2] at hxM hyM ⊢; linear_combination hxM - hyM
    set u : ℤ := (b : ℤ) - a
    have hmod_le := Int.emod_lt_of_pos u (by decide : (0 : ℤ) < 3)
    have hmod_ge := Int.emod_nonneg u (by decide : (3 : ℤ) ≠ 0)
    rw [hxy, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod, sq, Int.mul_emod]
    have : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  have h2 : ((x : ℤ) - y) % 3 = 2 := by
    have hc3 : ¬ (3 ∣ c) := fun hc ↦ by
      have hdvd1 : 3 ∣ Nat.gcd c d := Nat.dvd_gcd hc (by omega)
      rw [hcopN.gcd_eq_one] at hdvd1; omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, d = c + 3 * k := ⟨(d - c) / 3, by omega⟩
    have hx_eq : x = 2 * c * k + 3 * k ^ 2 := by
      rw [hxN, hk]
      have : (c + 3 * k) ^ 2 - c ^ 2 = 3 * (2 * c * k + 3 * k ^ 2) := by
        zify [show c ^ 2 ≤ (c + 3 * k) ^ 2 by nlinarith]; ring
      rw [this, Nat.mul_div_right _ (by decide)]
    have hy_eq : y = c ^ 2 + 2 * c * k := by
      rw [hyN, hk, show c ^ 2 + 2 * c * (c + 3 * k) = 3 * (c ^ 2 + 2 * c * k) by ring,
        Nat.mul_div_right _ (by decide)]
    have hxy : (x : ℤ) - y = 3 * (k : ℤ) ^ 2 - (c : ℤ) ^ 2 := by
      zify at hx_eq hy_eq; linear_combination hx_eq - hy_eq
    have hc_mod : (c : ℤ) % 3 = 1 ∨ (c : ℤ) % 3 = 2 := by omega
    rw [hxy, Int.sub_emod, Int.mul_emod_right, zero_sub, sq, Int.mul_emod]
    rcases hc_mod with h | h <;> rw [h] <;> decide
  exact h1 h2

/-- Swapping the first two coordinates maps `primitiveSetM` bijectively onto `primitiveSetN`. -/
theorem swap_mem_primitiveSetN_iff (x y z : ℕ) :
    (y, x, z) ∈ primitiveSetN ↔ (x, y, z) ∈ primitiveSetM := by
  rw [mem_primitiveSetN_iff, mem_primitiveSetM_iff]
  have div3 {m q : ℕ} (h : (m : ℤ) = (q : ℤ) * 3) : m / 3 = q :=
    Nat.div_eq_of_eq_mul_left (by decide) (by exact_mod_cast h)
  constructor
  · rintro ⟨a', b', ha', hab', hmod', hcop', hy, hx, hz⟩
    set a := (b' - a') / 3; set b := (2 * a' + b') / 3
    have h3a : 3 * a = b' - a' := Nat.mul_div_cancel' (by omega)
    have h3b : 3 * b = 2 * a' + b' := Nat.mul_div_cancel' (by omega)
    have hba : b - a = a' := by omega
    have h2ab : 2 * a + b = b' := by omega
    have hab : a < b := by omega
    have hbaZ : (b : ℤ) - a = a' := by omega
    have h2abZ : 2 * (a : ℤ) + b = b' := by omega
    refine ⟨a, b, by omega, hab, ?_, ?_, ?_, ?_, ?_⟩
    · intro hmod
      have hdvd1 : 3 ∣ Nat.gcd a' b' := Nat.dvd_gcd (by omega) (by omega)
      rw [hcop'.gcd_eq_one] at hdvd1; omega
    · rw [Nat.coprime_iff_gcd_eq_one]
      refine Nat.dvd_antisymm ?_ (Nat.one_dvd _)
      have hd1 : Nat.gcd a b ∣ a' :=
        hba ▸ Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hd2 : Nat.gcd a b ∣ b' :=
        h2ab ▸ dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
      have hdvd1 := Nat.dvd_gcd hd1 hd2
      rwa [hcop'.gcd_eq_one] at hdvd1
    · rw [hx]; refine div3 ?_
      rw [Nat.cast_sub (Nat.pow_le_pow_left hab.le 2)]; push_cast; rw [← hbaZ, ← h2abZ]; ring
    · rw [hy]; refine div3 ?_
      rw [Nat.cast_sub (Nat.pow_le_pow_left hab'.le 2)]; push_cast; rw [← hbaZ, ← h2abZ]; ring
    · rw [hz]; refine div3 ?_; push_cast; rw [← hbaZ, ← h2abZ]; ring
  · rintro ⟨a, b, ha, hab, hmod, hcop, hx, hy, hz⟩
    set a' := b - a; set b' := 2 * a + b
    have ha'b' : a' < b' := by omega
    have ha'Z : (a' : ℤ) = (b : ℤ) - a := by omega
    have hb'Z : (b' : ℤ) = 2 * (a : ℤ) + b := by omega
    refine ⟨a', b', by omega, ha'b', by omega, ?_, ?_, ?_, ?_⟩
    · rw [Nat.coprime_iff_gcd_eq_one]
      refine Nat.dvd_antisymm ?_ (Nat.one_dvd _)
      set d := Nat.gcd a' b'
      have hd1 : d ∣ 3 * a :=
        (show 3 * a = b' - a' by omega) ▸ Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hd2 : d ∣ 3 * b := (show 3 * b = 2 * a' + b' by omega) ▸
        dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
      have hd3 : d ∣ 3 := by
        have hgcd := Nat.dvd_gcd hd1 hd2
        rwa [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hgcd
      rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd d hd3 with hd1' | hd3'
      · rw [hd1']
      · exfalso; have : 3 ∣ b - a := hd3' ▸ Nat.gcd_dvd_left _ _; omega
    · rw [hy]; refine (div3 ?_).symm
      rw [Nat.cast_sub (Nat.pow_le_pow_left ha'b'.le 2)]; push_cast; rw [ha'Z, hb'Z]; ring
    · rw [hx]; refine (div3 ?_).symm
      rw [Nat.cast_sub (Nat.pow_le_pow_left hab.le 2)]; push_cast; rw [ha'Z, hb'Z]; ring
    · rw [hz]; refine (div3 ?_).symm
      push_cast; rw [ha'Z, hb'Z]; ring

private lemma prime_dvd_quad_gcd_eq_three {a b p : ℕ} (ha : a ≤ b) (hcop : Nat.Coprime a b)
    (hp : Nat.Prime p) (h1 : p ∣ b ^ 2 - a ^ 2) (h2 : p ∣ a ^ 2 + 2 * a * b) : p = 3 := by
  have hna : ¬ (p ∣ a) := fun hpa ↦ by
    have hpb2 : p ∣ b ^ 2 := by
      have : b ^ 2 = (b ^ 2 - a ^ 2) + a ^ 2 := (Nat.sub_add_cancel (by nlinarith)).symm
      rw [this]; exact dvd_add h1 (dvd_pow hpa two_ne_zero)
    have hdvd1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa (hp.dvd_of_dvd_pow hpb2)
    rw [hcop.gcd_eq_one] at hdvd1; exact hp.not_dvd_one hdvd1
  have hnb : ¬ (p ∣ b) := fun hpb ↦ by
    have hpa2 : p ∣ a ^ 2 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpb (2 * a))).mpr
      (by simpa [mul_assoc, mul_comm b (2 * a), ← mul_assoc] using h2)
    exact hna (hp.dvd_of_dvd_pow hpa2)
  have h2' : p ∣ a * (a + 2 * b) := by convert h2 using 1; ring
  have h_a2b : p ∣ a + 2 * b := (hp.dvd_mul.mp h2').resolve_left hna
  have h3b2 : p ∣ 3 * b ^ 2 := by
    have hid : (a + 2 * b) * (2 * b - a) = (b ^ 2 - a ^ 2) + 3 * b ^ 2 := by
      zify [show a ≤ 2 * b by omega, Nat.pow_le_pow_left ha 2]; ring
    exact (Nat.dvd_add_iff_right h1).mpr (hid ▸ dvd_mul_of_dvd_left h_a2b (2 * b - a))
  have hp3 : p ∣ 3 := (hp.dvd_mul.mp h3b2).resolve_right (fun hpb2 ↦ hnb (hp.dvd_of_dvd_pow hpb2))
  exact ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p hp3).resolve_left hp.ne_one

private lemma gcd_quad_eq_one_of_mod_three_ne {a b : ℕ} (ha : a ≤ b) (hcop : Nat.Coprime a b)
    (hmod : a % 3 ≠ b % 3) : Nat.gcd (b ^ 2 - a ^ 2) (a ^ 2 + 2 * a * b) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have h1 := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have h2 := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hp3 := prime_dvd_quad_gcd_eq_three ha hcop hp h1 h2; subst hp3
  have hna : ¬ (3 ∣ a) := fun h3a ↦ by
    have h3b2 : 3 ∣ b ^ 2 := by
      have : b ^ 2 = (b ^ 2 - a ^ 2) + a ^ 2 := (Nat.sub_add_cancel (by nlinarith)).symm
      rw [this]; exact dvd_add h1 (dvd_pow h3a two_ne_zero)
    have hdvd1 : 3 ∣ Nat.gcd a b := Nat.dvd_gcd h3a ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3b2)
    rw [hcop.gcd_eq_one] at hdvd1; omega
  have h_a2b : 3 ∣ a + 2 * b :=
    ((by decide : Nat.Prime 3).dvd_mul.mp (by convert h2 using 1; ring)).resolve_left hna
  omega

private lemma gcd_quad_eq_three_of_mod_three_eq {a b : ℕ} (ha : a ≤ b) (hcop : Nat.Coprime a b)
    (hmod : a % 3 = b % 3) : Nat.gcd (b ^ 2 - a ^ 2) (a ^ 2 + 2 * a * b) = 3 := by
  set D := Nat.gcd (b ^ 2 - a ^ 2) (a ^ 2 + 2 * a * b)
  have h3D : 3 ∣ D := Nat.dvd_gcd
    ((show b ^ 2 - a ^ 2 = (b - a) * (b + a) by
        zify [Nat.pow_le_pow_left ha 2, ha]; ring) ▸
      dvd_mul_of_dvd_left (by omega : 3 ∣ b - a) (b + a))
    ((show a ^ 2 + 2 * a * b = a * (a + 2 * b) by ring) ▸
      dvd_mul_of_dvd_right (by omega : 3 ∣ a + 2 * b) a)
  obtain ⟨m, hm⟩ := h3D
  suffices hm1 : m = 1 by rw [hm, hm1, mul_one]
  by_contra hm_ne
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm_ne
  have hpD : p ∣ D := dvd_trans hpm ⟨3, by rw [hm, mul_comm]⟩
  have hp3 := prime_dvd_quad_gcd_eq_three ha hcop hp
    (dvd_trans hpD (Nat.gcd_dvd_left _ _)) (dvd_trans hpD (Nat.gcd_dvd_right _ _))
  subst hp3
  have h9D : 9 ∣ D := by obtain ⟨k, hk⟩ := hpm; exact ⟨k, by rw [hm, hk]; ring⟩
  have hna : ¬ (3 ∣ a) := fun h3a ↦ by
    have hdvd1 : 3 ∣ Nat.gcd a b := Nat.dvd_gcd h3a (by omega)
    rw [hcop.gcd_eq_one] at hdvd1; omega
  have hcop9a : Nat.Coprime 9 a :=
    (show 9 = 3 ^ 2 by decide) ▸
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hna).pow_left 2
  have h9_a2b : 9 ∣ a + 2 * b := hcop9a.dvd_of_dvd_mul_left
    (by convert dvd_trans h9D (Nat.gcd_dvd_right _ _) using 1; ring)
  have hnbpa : ¬ (3 ∣ b + a) := fun h3bpa ↦ hna (by
    have h3_a2b : 3 ∣ a + 2 * b := dvd_trans (by decide : 3 ∣ 9) h9_a2b
    omega)
  have hcop9bpa : Nat.Coprime 9 (b + a) :=
    (show 9 = 3 ^ 2 by decide) ▸
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnbpa).pow_left 2
  have h9_bma : 9 ∣ b - a := hcop9bpa.dvd_of_dvd_mul_right ((show (b - a) * (b + a) = b ^ 2 - a ^ 2
    by zify [ha, Nat.pow_le_pow_left ha 2]; ring) ▸
    dvd_trans h9D (Nat.gcd_dvd_left _ _))
  exact hna (by omega)

private lemma mem_primitiveSetM_spec {x y z : ℕ} (h : (x, y, z) ∈ primitiveSetM) :
    0 < x ∧ 0 < y ∧ 0 < z ∧ Nat.Coprime x y ∧ x ^ 2 + y ^ 2 + x * y = z ^ 2 := by
  rw [mem_primitiveSetM_iff] at h
  obtain ⟨a, b, ha, hab, hmod, hcop, rfl, rfl, rfl⟩ := h
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  refine ⟨by omega, by nlinarith, by nlinarith, ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    exact gcd_quad_eq_one_of_mod_three_ne hab.le hcop hmod
  · zify [hsq.le]; ring

private lemma div_of_sq_mul_eq {g m q k c : ℕ} (hg : 0 < g) (hc : 0 < c)
    (hk : k = g ^ 2 * c) (hq : g ^ 2 * m = k * q) : m / c = q := by
  refine Nat.div_eq_of_eq_mul_left hc ?_
  apply Nat.mul_left_cancel (sq_pos_of_pos hg)
  calc g ^ 2 * m = k * q := hq
    _ = (g ^ 2 * c) * q := by rw [hk]
    _ = g ^ 2 * (q * c) := by ring

private lemma mem_primitiveSet_of_pos_coprime_sq {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (_hz : 0 < z)
    (hcop : Nat.Coprime x y) (heq : x ^ 2 + y ^ 2 + x * y = z ^ 2) :
    (x, y, z) ∈ primitiveSetM ∪ primitiveSetN := by
  have hyz : y < z := by nlinarith
  have hzxy : z < x + y := by nlinarith
  have hx2y : x + 2 * y < 2 * z := by nlinarith
  set u := x + y - z; set v := z - y; set k := 2 * z - x - 2 * y
  have hu : 0 < u := by omega
  have huv : u < v := by omega
  have huZ : (u : ℤ) = (x : ℤ) + y - z := by omega
  have hvZ : (v : ℤ) = (z : ℤ) - y := by omega
  have hkZ : (k : ℤ) = 2 * (z : ℤ) - x - 2 * y := by omega
  have heqZ : (x : ℤ) ^ 2 + y ^ 2 + x * y = z ^ 2 := by exact_mod_cast heq
  have hid1 : v ^ 2 - u ^ 2 = k * x := by
    zify [Nat.pow_le_pow_left huv.le 2]
    rw [huZ, hvZ, hkZ]; ring
  have hid2 : u ^ 2 + 2 * u * v = k * y := by
    zify; rw [huZ, hvZ, hkZ]; linear_combination heqZ
  have hid3 : u ^ 2 + v ^ 2 + u * v = k * z := by
    zify; rw [huZ, hvZ, hkZ]; linear_combination heqZ
  set g := Nat.gcd u v; set a := u / g; set b := v / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have hga : g * a = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hgb : g * b = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | ha
    · rw [h0, mul_zero] at hga; omega
    · exact ha
  have hab : a < b := by
    by_contra hba
    have hle : b ≤ a := Nat.le_of_not_lt hba
    have : v ≤ u := by rw [← hga, ← hgb]; exact Nat.mul_le_mul_left g hle
    omega
  have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have h1 : g ^ 2 * (b ^ 2 - a ^ 2) = k * x := by
    rw [Nat.mul_sub_left_distrib, show g ^ 2 * b ^ 2 = (g * b) ^ 2 by ring,
      show g ^ 2 * a ^ 2 = (g * a) ^ 2 by ring, hga, hgb, hid1]
  have h2 : g ^ 2 * (a ^ 2 + 2 * a * b) = k * y := by
    calc g ^ 2 * (a ^ 2 + 2 * a * b)
        = (g * a) ^ 2 + 2 * (g * a) * (g * b) := by ring
      _ = u ^ 2 + 2 * u * v := by rw [hga, hgb]
      _ = k * y := hid2
  have h3 : g ^ 2 * (a ^ 2 + b ^ 2 + a * b) = k * z := by
    calc g ^ 2 * (a ^ 2 + b ^ 2 + a * b)
        = (g * a) ^ 2 + (g * b) ^ 2 + (g * a) * (g * b) := by ring
      _ = u ^ 2 + v ^ 2 + u * v := by rw [hga, hgb]
      _ = k * z := hid3
  have hgcd : g ^ 2 * Nat.gcd (b ^ 2 - a ^ 2) (a ^ 2 + 2 * a * b) = k := by
    calc g ^ 2 * Nat.gcd (b ^ 2 - a ^ 2) (a ^ 2 + 2 * a * b)
        = Nat.gcd (g ^ 2 * (b ^ 2 - a ^ 2)) (g ^ 2 * (a ^ 2 + 2 * a * b)) :=
          (Nat.gcd_mul_left (g ^ 2) _ _).symm
      _ = Nat.gcd (k * x) (k * y) := by rw [h1, h2]
      _ = k * Nat.gcd x y := Nat.gcd_mul_left k x y
      _ = k := by rw [hcop.gcd_eq_one, mul_one]
  by_cases hmod : a % 3 = b % 3
  · right; rw [mem_primitiveSetN_iff]
    have hk_eq : k = g ^ 2 * 3 := by
      rw [← hgcd, gcd_quad_eq_three_of_mod_three_eq hab.le hcop_ab hmod]
    refine ⟨a, b, ha, hab, hmod, hcop_ab,
      (div_of_sq_mul_eq hg (by decide) hk_eq h1).symm,
      (div_of_sq_mul_eq hg (by decide) hk_eq h2).symm,
      (div_of_sq_mul_eq hg (by decide) hk_eq h3).symm⟩
  · left; rw [mem_primitiveSetM_iff]
    have hk_eq : k = g ^ 2 * 1 := by
      rw [← hgcd, gcd_quad_eq_one_of_mod_three_ne hab.le hcop_ab hmod]
    have hx_eq : b ^ 2 - a ^ 2 = x := by simpa using div_of_sq_mul_eq hg one_pos hk_eq h1
    have hy_eq : a ^ 2 + 2 * a * b = y := by simpa using div_of_sq_mul_eq hg one_pos hk_eq h2
    have hz_eq : a ^ 2 + b ^ 2 + a * b = z := by simpa using div_of_sq_mul_eq hg one_pos hk_eq h3
    exact ⟨a, b, ha, hab, hmod, hcop_ab, hx_eq.symm, hy_eq.symm, hz_eq.symm⟩

/-- Repaired parametrization of primitive positive solutions of $x^2 + y^2 + xy = z^2$:
a triple $(x, y, z)$ of positive integers with $\gcd(x, y) = 1$ satisfies $x^2 + y^2 + xy = z^2$
if and only if $(x, y, z) \in M_{>0} \cup N_{>0}$. -/
theorem mem_primitiveSetM_union_primitiveSetN_iff (x y z : ℕ) :
    0 < x ∧ 0 < y ∧ 0 < z ∧ Nat.Coprime x y ∧ x ^ 2 + y ^ 2 + x * y = z ^ 2 ↔
      (x, y, z) ∈ primitiveSetM ∪ primitiveSetN := by
  constructor
  · rintro ⟨hx, hy, hz, hcop, heq⟩
    exact mem_primitiveSet_of_pos_coprime_sq hx hy hz hcop heq
  · rintro (hM | hN)
    · exact mem_primitiveSetM_spec hM
    · obtain ⟨hy, hx, hz, hcop, heq⟩ :=
        mem_primitiveSetM_spec ((swap_mem_primitiveSetN_iff y x z).mp hN)
      exact ⟨hx, hy, hz, hcop.symm, by linarith⟩

/-- Complete parametrization of all positive integer solutions of $x^2 + y^2 + xy = z^2$:
a triple $(x, y, z)$ of positive integers satisfies $x^2 + y^2 + xy = z^2$ if and only if
$(x, y, z) = k (x_0, y_0, z_0)$ for some $k \ge 1$ and $(x_0, y_0, z_0) \in M_{>0} \cup N_{>0}$. -/
theorem positive_solution_iff_exists_mul_primitive (x y z : ℕ) :
    0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + x * y = z ^ 2 ↔
      ∃ k x₀ y₀ z₀ : ℕ, 0 < k ∧ (x₀, y₀, z₀) ∈ primitiveSetM ∪ primitiveSetN ∧
        x = k * x₀ ∧ y = k * y₀ ∧ z = k * z₀ := by
  constructor
  · rintro ⟨hx, hy, hz, heq⟩
    set k := Nat.gcd x y
    have hk : 0 < k := Nat.gcd_pos_of_pos_left y hx
    have hkx : k ∣ x := Nat.gcd_dvd_left x y
    have hky : k ∣ y := Nat.gcd_dvd_right x y
    have hkz2 : k ^ 2 ∣ z ^ 2 := by
      rw [← heq]
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hkx 2) (pow_dvd_pow_of_dvd hky 2))
        (sq k ▸ Nat.mul_dvd_mul hkx hky)
    have hkz : k ∣ z := (Nat.pow_dvd_pow_iff two_ne_zero).mp hkz2
    set x₀ := x / k; set y₀ := y / k; set z₀ := z / k
    have hx_eq : k * x₀ = x := Nat.mul_div_cancel' hkx
    have hy_eq : k * y₀ = y := Nat.mul_div_cancel' hky
    have hz_eq : k * z₀ = z := Nat.mul_div_cancel' hkz
    have div_pos {m : ℕ} (hm : 0 < m) (hd : k ∣ m) : 0 < m / k :=
      Nat.div_pos (Nat.le_of_dvd hm hd) hk
    have hcop₀ : Nat.Coprime x₀ y₀ := Nat.coprime_div_gcd_div_gcd hk
    have heq₀ : x₀ ^ 2 + y₀ ^ 2 + x₀ * y₀ = z₀ ^ 2 := by
      apply Nat.mul_left_cancel (sq_pos_of_pos hk)
      calc k ^ 2 * (x₀ ^ 2 + y₀ ^ 2 + x₀ * y₀)
          = (k * x₀) ^ 2 + (k * y₀) ^ 2 + (k * x₀) * (k * y₀) := by ring
        _ = x ^ 2 + y ^ 2 + x * y := by rw [hx_eq, hy_eq]
        _ = z ^ 2 := heq
        _ = (k * z₀) ^ 2 := by rw [hz_eq]
        _ = k ^ 2 * z₀ ^ 2 := by ring
    exact ⟨k, x₀, y₀, z₀, hk,
      (mem_primitiveSetM_union_primitiveSetN_iff x₀ y₀ z₀).mp
        ⟨div_pos hx hkx, div_pos hy hky, div_pos hz hkz, hcop₀, heq₀⟩,
      hx_eq.symm, hy_eq.symm, hz_eq.symm⟩
  · rintro ⟨k, x₀, y₀, z₀, hk, hprim, rfl, rfl, rfl⟩
    obtain ⟨hx₀, hy₀, hz₀, _, heq₀⟩ :=
      (mem_primitiveSetM_union_primitiveSetN_iff x₀ y₀ z₀).mpr hprim
    refine ⟨Nat.mul_pos hk hx₀, Nat.mul_pos hk hy₀, Nat.mul_pos hk hz₀, ?_⟩
    calc (k * x₀) ^ 2 + (k * y₀) ^ 2 + (k * x₀) * (k * y₀)
        = k ^ 2 * (x₀ ^ 2 + y₀ ^ 2 + x₀ * y₀) := by ring
      _ = k ^ 2 * z₀ ^ 2 := by rw [heq₀]
      _ = (k * z₀) ^ 2 := by ring

end Papers.arxiv_2104_08932

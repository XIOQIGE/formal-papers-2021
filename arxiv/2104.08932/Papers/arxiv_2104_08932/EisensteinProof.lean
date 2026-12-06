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

public import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
public import PaperLib.NumberTheory.Zsqrtd.GaussDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-!
# Section 1: Eisenstein Integer Proof of $a^2 + ab + b^2 = 7^n$

Formalization of Section 1 of Tien Nam Le and Tung Tho Nguyen,
*Integer solutions of $a^2 + ab + b^2 = 7^n$* (`arXiv:2104.08932`), proved under standard Lean
axioms:

1. **Eisenstein integers $\mathbb{Z}[\omega]$**: modeled via the canonical norm-Euclidean maximal
   order `QuadraticAlgebra.OmegaOrder 1 (-3)`, where $\omega^2 = \omega - 1$ and
   $N(a + b\omega) = a^2 + ab + b^2$, together with its explicit complex embedding into $\mathbb{C}$
   sending $\omega \mapsto (1 + i\sqrt{3})/2$ and intertwining conjugation with `starRingEnd ℂ`.
2. **Power sequence $(a_n, b_n)$ from $(2 + \omega)^n$**: first-order coupled recurrences
   $a_{n+1} = 2a_n - b_n$, $b_{n+1} = a_n + 3b_n$, second-order recurrences
   $a_{n+2} = 5a_{n+1} - 7a_n$, $b_{n+2} = 5b_{n+1} - 7b_n$, norm identity
   $a_n^2 + a_n b_n + b_n^2 = 7^n$, modulo-$7$ recurrence $a_{n+1} \equiv 5a_n \pmod 7$ ($n \ge 1$),
   non-divisibility $7 \nmid a_n$, and coprimality $\gcd(a_n, b_n) = 1$.
3. **Positive solution extraction and main results**: unit/sign normalization
   `positivePairOfCoprime`, existence of coprime positive solutions for $7^n$ ($n \ge 1$),
   numerical verification for $0 \le n \le 6$, construction of $n$ distinct (and order-distinct)
   positive solutions to $a^2 + ab + b^2 = 7^{2n}$, and the prime generalization to $p^n$ for all
   primes $p \equiv 1 \pmod 6$.

## Main declarations

- `Papers.arxiv_2104_08932.EisensteinInt`,
  `Papers.arxiv_2104_08932.eisenstein_omega_sq`,
  `Papers.arxiv_2104_08932.eisenstein_norm_eq`,
  `Papers.arxiv_2104_08932.eisensteinToComplex`,
  `Papers.arxiv_2104_08932.eisensteinToComplex_omega_sq`,
  `Papers.arxiv_2104_08932.eisensteinToComplex_star`,
  `Papers.arxiv_2104_08932.eisensteinToComplex_mul_conj`,
  `Papers.arxiv_2104_08932.complex_normSq_eisensteinToComplex`.
- `Papers.arxiv_2104_08932.eisensteinPowSeq`,
  `Papers.arxiv_2104_08932.seqA`, `Papers.arxiv_2104_08932.seqB`,
  `Papers.arxiv_2104_08932.seqA_succ`, `Papers.arxiv_2104_08932.seqB_succ`,
  `Papers.arxiv_2104_08932.seqA_succ_succ`, `Papers.arxiv_2104_08932.seqB_succ_succ`,
  `Papers.arxiv_2104_08932.seqA_sq_add_mul_add_seqB_sq`,
  `Papers.arxiv_2104_08932.seqA_succ_mod_seven`,
  `Papers.arxiv_2104_08932.not_seven_dvd_seqA`,
  `Papers.arxiv_2104_08932.gcd_seqA_seqB`.
- `Papers.arxiv_2104_08932.positivePairOfCoprime`,
  `Papers.arxiv_2104_08932.positivePairOfCoprime_spec`,
  `Papers.arxiv_2104_08932.posSeqPair`,
  `Papers.arxiv_2104_08932.proposition_one`,
  `Papers.arxiv_2104_08932.proposition_one_int`,
  `Papers.arxiv_2104_08932.numerical_table_n0_to_n6`,
  `Papers.arxiv_2104_08932.corollary_one`,
  `Papers.arxiv_2104_08932.corollary_one_lt`,
  `Papers.arxiv_2104_08932.remark_one`,
  `Papers.arxiv_2104_08932.remark_one_corollary`.

## Source correspondence

Corresponds to Section 1 ("The first proof-by Nguyen Tho Tung") of
`main.tex` (lines 39–165):
- Eisenstein integer ring $\mathbb{Z}[\omega]$, norm $N(a + b\omega) = a^2 + ab + b^2$, and complex
  embedding $\omega = (1 + \sqrt{-3})/2$ (lines 66–68): `EisensteinInt`, `eisenstein_omega_sq`,
  `eisenstein_norm_eq`, `eisensteinToComplex`, `eisensteinToComplex_omega_sq`,
  `eisensteinToComplex_star`, `eisensteinToComplex_mul_conj`,
  `complex_normSq_eisensteinToComplex`.
- Power sequence $a_n + b_n\omega = (2 + \omega)^n$, recurrences, norm $7^n$, and $7 \nmid a_n$
  (lines 69–97): `eisensteinPowSeq`, `seqA`, `seqB`, `seqA_zero`, `seqB_zero`, `seqA_one`,
  `seqB_one`, `seqA_succ`, `seqB_succ`, `seqA_succ_succ`, `seqB_succ_succ`,
  `seqA_sq_add_mul_add_seqB_sq`, `seqA_succ_mod_seven`, `not_seven_dvd_seqA`, `gcd_seqA_seqB`.
- Positive solution extraction and existence for $7^n$ (lines 42–47, 99–102):
  `positivePairOfCoprime`, `positivePairOfCoprime_spec`, `posSeqPair`, `proposition_one`,
  `proposition_one_int`.
- Numerical table for $n = 0, \dots, 6$ (lines 136–151): `numerical_table_n0_to_n6`.
- Distinct positive solutions for $7^{2n}$ (lines 152–162): `corollary_one`, `corollary_one_lt`.
- Generalization to primes $p \equiv 1 \pmod 6$ (lines 163–165): `remark_one`,
  `remark_one_corollary`.

## Formalization Notes

None for Section 1 (`arXiv:2104.08932`).
-/

public section

namespace Papers.arxiv_2104_08932

/-! ### Eisenstein integers $\mathbb{Z}[\omega]$ and complex embedding -/

/-- The ring of Eisenstein integers $\mathbb{Z}[\omega]$, where $\omega = (1 + \sqrt{-3})/2$
satisfies $\omega^2 = \omega - 1$. -/
abbrev EisensteinInt : Type := QuadraticAlgebra.OmegaOrder 1 (-3)

/-- The Eisenstein generator $\omega$ satisfies $\omega^2 = \omega - 1$. -/
theorem eisenstein_omega_sq :
    (QuadraticAlgebra.omega : EisensteinInt) ^ 2 = QuadraticAlgebra.omega - 1 := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  ext <;> rfl

/-- The algebraic norm of $z = a + b\omega \in \mathbb{Z}[\omega]$ equals $a^2 + ab + b^2$. -/
theorem eisenstein_norm_eq (z : EisensteinInt) :
    z.norm = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by
  rw [QuadraticAlgebra.OmegaOrder.norm_eq (by decide)]
  ring

/-- Canonical $\mathbb{Z}$-algebra embedding $\mathbb{Z}[\omega] \to \mathbb{C}$ mapping
$\omega \mapsto (1 + i\sqrt{3})/2$. -/
@[expose] noncomputable def eisensteinToComplex : EisensteinInt →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨(1 + Complex.I * Real.sqrt 3) / 2, by
    have hsqrt : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc
      ((1 + Complex.I * Real.sqrt 3) / 2 : ℂ) * ((1 + Complex.I * Real.sqrt 3) / 2)
          = (1 + 2 * Complex.I * Real.sqrt 3 +
              Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4 := by ring
      _ = (1 + 2 * Complex.I * Real.sqrt 3 + (-1) * 3) / 4 := by rw [Complex.I_sq, hsqrt]
      _ = (1 ^ 2 * ((-3 - 1) / 4) : ℤ) • (1 : ℂ) +
            (1 : ℤ) • ((1 + Complex.I * Real.sqrt 3) / 2) := by
          simp only [Int.reduceNeg, Int.reduceSub, Int.reduceDiv, one_pow, one_mul, neg_smul,
            one_smul]
          ring⟩

/-- Image of $\omega$ under `eisensteinToComplex`. -/
lemma eisensteinToComplex_omega :
    eisensteinToComplex QuadraticAlgebra.omega = (1 + Complex.I * Real.sqrt 3) / 2 := by
  simp [eisensteinToComplex]

/-- Coordinate evaluation of `eisensteinToComplex`. -/
@[simp]
lemma eisensteinToComplex_apply (z : EisensteinInt) :
    eisensteinToComplex z =
      (z.re : ℂ) + (z.im : ℂ) * ((1 + Complex.I * Real.sqrt 3) / 2) := by
  simp [eisensteinToComplex, QuadraticAlgebra.lift_apply_apply, zsmul_eq_mul]

/-- The image of $\omega$ in $\mathbb{C}$ satisfies
$\omega_{\mathbb{C}}^2 = \omega_{\mathbb{C}} - 1$. -/
theorem eisensteinToComplex_omega_sq :
    eisensteinToComplex QuadraticAlgebra.omega ^ 2 =
      eisensteinToComplex QuadraticAlgebra.omega - 1 := by
  rw [← map_pow, eisenstein_omega_sq, map_sub, map_one]

/-- Complex conjugation intertwines `eisensteinToComplex` with quadratic conjugation `star`. -/
theorem eisensteinToComplex_star (z : EisensteinInt) :
    starRingEnd ℂ (eisensteinToComplex z) = eisensteinToComplex (star z) := by
  apply Complex.ext
  · simp only [eisensteinToComplex_apply, Complex.conj_re, Complex.add_re, Complex.intCast_re,
      Complex.mul_re, Complex.intCast_im, zero_mul, sub_zero, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]
    have hre : ((1 + Complex.I * Real.sqrt 3) / 2 : ℂ).re = 1 / 2 := by
      simp [Complex.add_re, Complex.mul_re]
    rw [hre]
    push_cast
    ring
  · simp only [eisensteinToComplex_apply, Complex.conj_im, Complex.add_im, Complex.intCast_im,
      zero_add, Complex.mul_im, Complex.intCast_re, zero_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]
    have him : ((1 + Complex.I * Real.sqrt 3) / 2 : ℂ).im = Real.sqrt 3 / 2 := by
      simp [Complex.add_im, Complex.mul_im]
    rw [him]
    push_cast
    ring

/-- The product of $a + b\omega_{\mathbb{C}}$ with its complex conjugate has real part
$a^2 + ab + b^2$. -/
theorem eisensteinToComplex_mul_conj (a b : ℤ) :
    ((eisensteinToComplex ⟨a, b⟩) * starRingEnd ℂ (eisensteinToComplex ⟨a, b⟩)).re =
      (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  rw [eisensteinToComplex_star, ← map_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    Algebra.algebraMap_eq_smul_one, map_smul, map_one, zsmul_eq_mul, mul_one,
    Complex.intCast_re, eisenstein_norm_eq]
  push_cast
  ring

/-- The squared complex modulus of `eisensteinToComplex z` agrees with `z.norm`. -/
theorem complex_normSq_eisensteinToComplex (z : EisensteinInt) :
    Complex.normSq (eisensteinToComplex z) = (z.norm : ℝ) := by
  have hmul : (eisensteinToComplex z * starRingEnd ℂ (eisensteinToComplex z)).re =
      Complex.normSq (eisensteinToComplex z) := by
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [← hmul]
  rcases z with ⟨a, b⟩
  rw [eisensteinToComplex_mul_conj, eisenstein_norm_eq]
  push_cast
  ring

/-! ### Power sequence $(a_n, b_n)$ from $(2 + \omega)^n$ -/

/-- The Eisenstein integer power $(2 + \omega)^n \in \mathbb{Z}[\omega]$. -/
@[expose] def eisensteinPowSeq (n : ℕ) : EisensteinInt := (2 + QuadraticAlgebra.omega) ^ n

/-- Definitional formula for `eisensteinPowSeq`. -/
lemma eisensteinPowSeq_def (n : ℕ) :
    eisensteinPowSeq n = (2 + QuadraticAlgebra.omega) ^ n := rfl

/-- At $n = 0$, $(2 + \omega)^0 = 1$. -/
@[simp]
lemma eisensteinPowSeq_zero : eisensteinPowSeq 0 = 1 := rfl

/-- Step relation $(2 + \omega)^{n+1} = (2 + \omega)^n (2 + \omega)$. -/
@[simp]
lemma eisensteinPowSeq_succ (n : ℕ) :
    eisensteinPowSeq (n + 1) = eisensteinPowSeq n * (2 + QuadraticAlgebra.omega) :=
  pow_succ _ n

/-- The integer sequence $a_n = \mathrm{Re}((2 + \omega)^n)$. -/
@[expose] def seqA (n : ℕ) : ℤ := (eisensteinPowSeq n).re

/-- Definitional formula for `seqA`. -/
lemma seqA_def (n : ℕ) : seqA n = (eisensteinPowSeq n).re := rfl

/-- The integer sequence $b_n = \mathrm{Im}((2 + \omega)^n)$. -/
@[expose] def seqB (n : ℕ) : ℤ := (eisensteinPowSeq n).im

/-- Definitional formula for `seqB`. -/
lemma seqB_def (n : ℕ) : seqB n = (eisensteinPowSeq n).im := rfl

/-- Initial value $a_0 = 1$. -/
@[simp]
theorem seqA_zero : seqA 0 = 1 := rfl

/-- Initial value $b_0 = 0$. -/
@[simp]
theorem seqB_zero : seqB 0 = 0 := rfl

/-- Initial value $a_1 = 2$. -/
@[simp]
theorem seqA_one : seqA 1 = 2 := rfl

/-- Initial value $b_1 = 1$. -/
@[simp]
theorem seqB_one : seqB 1 = 1 := rfl

/-- Coupled first-order recurrence $a_{n+1} = 2a_n - b_n$. -/
theorem seqA_succ (n : ℕ) : seqA (n + 1) = 2 * seqA n - seqB n := by
  have hre : (2 + QuadraticAlgebra.omega : EisensteinInt).re = 2 := rfl
  have him : (2 + QuadraticAlgebra.omega : EisensteinInt).im = 1 := rfl
  rw [seqA_def, eisensteinPowSeq_succ, QuadraticAlgebra.re_mul, hre, him, ← seqA_def, ← seqB_def]
  ring

/-- Coupled first-order recurrence $b_{n+1} = a_n + 3b_n$. -/
theorem seqB_succ (n : ℕ) : seqB (n + 1) = seqA n + 3 * seqB n := by
  have hre : (2 + QuadraticAlgebra.omega : EisensteinInt).re = 2 := rfl
  have him : (2 + QuadraticAlgebra.omega : EisensteinInt).im = 1 := rfl
  rw [seqB_def, eisensteinPowSeq_succ, QuadraticAlgebra.im_mul, hre, him, ← seqA_def, ← seqB_def]
  ring

/-- Second-order linear recurrence $a_{n+2} = 5a_{n+1} - 7a_n$. -/
theorem seqA_succ_succ (n : ℕ) : seqA (n + 2) = 5 * seqA (n + 1) - 7 * seqA n := by
  have h1 := seqA_succ (n + 1)
  have h2 := seqA_succ n
  have h3 := seqB_succ n
  linarith

/-- Second-order linear recurrence $b_{n+2} = 5b_{n+1} - 7b_n$. -/
theorem seqB_succ_succ (n : ℕ) : seqB (n + 2) = 5 * seqB (n + 1) - 7 * seqB n := by
  have h1 := seqB_succ (n + 1)
  have h2 := seqA_succ n
  have h3 := seqB_succ n
  linarith

/-- Norm identity $a_n^2 + a_n b_n + b_n^2 = 7^n$. -/
theorem seqA_sq_add_mul_add_seqB_sq (n : ℕ) :
    seqA n ^ 2 + seqA n * seqB n + seqB n ^ 2 = 7 ^ n := by
  have hbase : (2 + QuadraticAlgebra.omega : EisensteinInt).norm = 7 := by
    rw [eisenstein_norm_eq]
    rfl
  have hpow : (eisensteinPowSeq n).norm = 7 ^ n := by
    rw [eisensteinPowSeq_def, map_pow, hbase]
  rw [← hpow, eisenstein_norm_eq, seqA_def, seqB_def]

/-- Modulo-$7$ recurrence $a_{n+1} \equiv 5a_n \pmod 7$ for all $n \ge 1$. -/
theorem seqA_succ_mod_seven {n : ℕ} (hn : 1 ≤ n) :
    seqA (n + 1) % 7 = (5 * seqA n) % 7 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [seqA_succ_succ]
  omega

/-- $7$ never divides $a_n$. -/
theorem not_seven_dvd_seqA (n : ℕ) : ¬ (7 ∣ seqA n) := by
  induction n with
  | zero =>
    rw [seqA_zero]
    omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [seqA_one]
      omega
    · intro hdvd
      have hmod0 : seqA (n + 1) % 7 = 0 := Int.emod_eq_zero_of_dvd hdvd
      rw [seqA_succ_mod_seven hn] at hmod0
      have hdvd5 : (7 : ℤ) ∣ 5 * seqA n := Int.dvd_of_emod_eq_zero hmod0
      have hdvd_n : (7 : ℤ) ∣ seqA n := by
        have hlin : seqA n = 3 * (5 * seqA n) - 7 * (2 * seqA n) := by ring
        rw [hlin]
        exact dvd_sub (dvd_mul_of_dvd_right hdvd5 3) (dvd_mul_right 7 _)
      exact ih hdvd_n

/-- The integers $a_n$ and $b_n$ are coprime for every $n \in \mathbb{N}$. -/
theorem gcd_seqA_seqB (n : ℕ) : Int.gcd (seqA n) (seqB n) = 1 := by
  set d := Int.gcd (seqA n) (seqB n)
  have hd_dvd_pow : d ∣ 7 ^ n := by
    have hd_a : (d : ℤ) ∣ seqA n := Int.gcd_dvd_left (seqA n) (seqB n)
    have hd_b : (d : ℤ) ∣ seqB n := Int.gcd_dvd_right (seqA n) (seqB n)
    have hd_sum : (d : ℤ) ∣ seqA n ^ 2 + seqA n * seqB n + seqB n ^ 2 :=
      dvd_add (dvd_add (dvd_pow hd_a (by decide)) (dvd_mul_of_dvd_left hd_a _))
        (dvd_pow hd_b (by decide))
    rw [seqA_sq_add_mul_add_seqB_sq n] at hd_sum
    exact_mod_cast hd_sum
  by_contra hd1
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  have hp7 : p = 7 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp
      (hp.dvd_of_dvd_pow (dvd_trans hpd hd_dvd_pow))
  subst hp7
  exact not_seven_dvd_seqA n (dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (Int.gcd_dvd_left ..))

/-! ### Positive solution extraction and Proposition 1 -/

/-- Sign-and-difference normalization extracting a pair of positive integers $(A, B)$ with the
same norm $A^2 + AB + B^2 = a^2 + ab + b^2$ from a coprime integer solution $(a, b)$. -/
@[expose] def positivePairOfCoprime (a b : ℤ) : ℕ × ℕ :=
  if 0 < a ∧ 0 < b then (a.toNat, b.toNat)
  else if a < 0 ∧ b < 0 then ((-a).toNat, (-b).toNat)
  else if a < 0 ∧ 0 < b then
    if -a < b then ((b + a).toNat, (-a).toNat)
    else ((-a - b).toNat, b.toNat)
  else
    if -b < a then ((-b).toNat, (a + b).toNat)
    else (a.toNat, (-b - a).toNat)

/-- Definitional formula for `positivePairOfCoprime`. -/
lemma positivePairOfCoprime_def (a b : ℤ) :
    positivePairOfCoprime a b =
      if 0 < a ∧ 0 < b then (a.toNat, b.toNat)
      else if a < 0 ∧ b < 0 then ((-a).toNat, (-b).toNat)
      else if a < 0 ∧ 0 < b then
        if -a < b then ((b + a).toNat, (-a).toNat)
        else ((-a - b).toNat, b.toNat)
      else
        if -b < a then ((-b).toNat, (a + b).toNat)
        else (a.toNat, (-b - a).toNat) := rfl

private lemma gcd_eq_one_of_linear {a b x y : ℤ} (h : Int.gcd a b = 1)
    (ha : ∀ d : ℤ, d ∣ x → d ∣ y → d ∣ a) (hb : ∀ d : ℤ, d ∣ x → d ∣ y → d ∣ b) :
    Int.gcd x y = 1 := by
  have hdvd : (Int.gcd x y : ℤ) ∣ (Int.gcd a b : ℤ) :=
    Int.dvd_coe_gcd (ha _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..))
      (hb _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..))
  exact Nat.dvd_one.mp (h ▸ Int.natCast_dvd_natCast.mp hdvd)

private lemma nat_spec_of_int_witness {x y : ℤ} {r : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hgcd : Int.gcd x y = 1)
    (heq : x ^ 2 + x * y + y ^ 2 = (r : ℤ)) :
    0 < x.toNat ∧ 0 < y.toNat ∧ Nat.Coprime x.toNat y.toNat ∧
      x.toNat ^ 2 + x.toNat * y.toNat + y.toNat ^ 2 = r := by
  have hxc : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hyc : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy.le
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, hxc, hyc, hgcd]
  · have hcast : ((x.toNat ^ 2 + x.toNat * y.toNat + y.toNat ^ 2 : ℕ) : ℤ) = (r : ℤ) := by
      push_cast
      rw [hxc, hyc, heq]
    exact Int.ofNat_inj.mp hcast

/-- For any coprime integer solution $(a, b)$ of $a^2 + ab + b^2 = r$ with $r > 1$,
`positivePairOfCoprime a b` produces a coprime positive integer solution $(A, B)$. -/
theorem positivePairOfCoprime_spec {a b : ℤ} {r : ℕ} (hr : 1 < r)
    (hgcd : Int.gcd a b = 1) (heq : a ^ 2 + a * b + b ^ 2 = (r : ℤ)) :
    let p := positivePairOfCoprime a b
    0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = r := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hb1 : b.natAbs = 1 := by simpa using hgcd
    have hsq : b ^ 2 = 1 := by
      rw [← Int.natAbs_sq, hb1]
      norm_num
    have : (r : ℤ) = 1 := by linarith
    omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    have ha1 : a.natAbs = 1 := by simpa using hgcd
    have hsq : a ^ 2 = 1 := by
      rw [← Int.natAbs_sq, ha1]
      norm_num
    have : (r : ℤ) = 1 := by linarith
    omega
  have hab_ne : a + b ≠ 0 := by
    intro hsum
    have hb_eq : b = -a := eq_neg_of_add_eq_zero_right hsum
    have ha1 : a.natAbs = 1 := by
      have : Int.gcd a (-a) = 1 := hb_eq ▸ hgcd
      simpa using this
    have hsq : a ^ 2 = 1 := by
      rw [← Int.natAbs_sq, ha1]
      norm_num
    have : (r : ℤ) = 1 := by
      rw [hb_eq] at heq
      linear_combination -heq + hsq
    omega
  rw [positivePairOfCoprime_def]
  split_ifs with h1 h2 h3 h4 h5
  · exact nat_spec_of_int_witness h1.1 h1.2 hgcd heq
  · refine nat_spec_of_int_witness (by omega) (by omega) ?_ (by linear_combination heq)
    exact gcd_eq_one_of_linear hgcd (fun d hd _ ↦ dvd_neg.mp hd) (fun d _ hd ↦ dvd_neg.mp hd)
  · refine nat_spec_of_int_witness (by omega) (by omega) ?_ (by linear_combination heq)
    refine gcd_eq_one_of_linear hgcd (fun d _ hd ↦ dvd_neg.mp hd) (fun d hd1 hd2 ↦ ?_)
    have : b = (b + a) + -a := by ring
    rw [this]
    exact dvd_add hd1 hd2
  · refine nat_spec_of_int_witness (by omega) h3.2 ?_ (by linear_combination heq)
    refine gcd_eq_one_of_linear hgcd (fun d hd1 hd2 ↦ ?_) (fun d _ hd ↦ hd)
    have : a = -((-a - b) + b) := by ring
    rw [this]
    exact dvd_neg.mpr (dvd_add hd1 hd2)
  · have hpos : 0 < a ∧ b < 0 := by omega
    refine nat_spec_of_int_witness (by omega) (by omega) ?_ (by linear_combination heq)
    refine gcd_eq_one_of_linear hgcd (fun d hd1 hd2 ↦ ?_) (fun d hd _ ↦ dvd_neg.mp hd)
    have : a = (a + b) + -b := by ring
    rw [this]
    exact dvd_add hd2 hd1
  · have hpos : 0 < a ∧ b < 0 := by omega
    refine nat_spec_of_int_witness hpos.1 (by omega) ?_ (by linear_combination heq)
    refine gcd_eq_one_of_linear hgcd (fun d hd _ ↦ hd) (fun d hd1 hd2 ↦ ?_)
    have : b = -(a + (-b - a)) := by ring
    rw [this]
    exact dvd_neg.mpr (dvd_add hd1 hd2)

/-- The normalized positive pair $(A_n, B_n)$ associated to $(a_n, b_n)$
(with $(A_0, B_0) = (1, 0)$). -/
@[expose] def posSeqPair (n : ℕ) : ℕ × ℕ :=
  if n = 0 then (1, 0) else positivePairOfCoprime (seqA n) (seqB n)

/-- Definitional formula for `posSeqPair`. -/
lemma posSeqPair_def (n : ℕ) :
    posSeqPair n = if n = 0 then (1, 0) else positivePairOfCoprime (seqA n) (seqB n) := rfl

/-- For every integer $n \ge 1$, there exist coprime positive integers $a, b$ satisfying
$a^2 + ab + b^2 = 7^n$. -/
theorem proposition_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + a * b + b ^ 2 = 7 ^ n := by
  have hr : 1 < 7 ^ n := one_lt_pow₀ (by decide) (by omega)
  have hcast : seqA n ^ 2 + seqA n * seqB n + seqB n ^ 2 = ((7 ^ n : ℕ) : ℤ) := by
    exact_mod_cast seqA_sq_add_mul_add_seqB_sq n
  have hspec := positivePairOfCoprime_spec hr (gcd_seqA_seqB n) hcast
  exact ⟨(positivePairOfCoprime (seqA n) (seqB n)).1,
    (positivePairOfCoprime (seqA n) (seqB n)).2, hspec⟩

/-- Integer formulation of the existence of coprime positive solutions to $a^2 + ab + b^2 = 7^n$
for $n \ge 1$. -/
theorem proposition_one_int (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ Int.gcd a b = 1 ∧ a ^ 2 + a * b + b ^ 2 = 7 ^ n := by
  obtain ⟨a, b, ha, hb, hcop, heq⟩ := proposition_one n hn
  refine ⟨a, b, Nat.cast_pos.mpr ha, Nat.cast_pos.mpr hb, ?_, ?_⟩
  · simpa [Int.gcd_natCast_natCast] using Nat.coprime_iff_gcd_eq_one.mp hcop
  · exact_mod_cast heq

/-! ### Numerical table ($0 \le n \le 6$), Corollary 1, and Remark 1 -/

/-- Verification of the numerical values $(a_n, b_n)$ and $(A_n, B_n)$ for $n = 0, \dots, 6$. -/
theorem numerical_table_n0_to_n6 :
    ((seqA 0, seqB 0) = (1, 0) ∧ posSeqPair 0 = (1, 0)) ∧
    ((seqA 1, seqB 1) = (2, 1) ∧ posSeqPair 1 = (2, 1)) ∧
    ((seqA 2, seqB 2) = (3, 5) ∧ posSeqPair 2 = (3, 5)) ∧
    ((seqA 3, seqB 3) = (1, 18) ∧ posSeqPair 3 = (1, 18)) ∧
    ((seqA 4, seqB 4) = (-16, 55) ∧ posSeqPair 4 = (39, 16)) ∧
    ((seqA 5, seqB 5) = (-87, 149) ∧ posSeqPair 5 = (62, 87)) ∧
    ((seqA 6, seqB 6) = (-323, 360) ∧ posSeqPair 6 = (37, 323)) := by
  have ha2 : seqA 2 = 3 := by rw [seqA_succ 1, seqA_one, seqB_one]; norm_num
  have hb2 : seqB 2 = 5 := by rw [seqB_succ 1, seqA_one, seqB_one]; norm_num
  have ha3 : seqA 3 = 1 := by rw [seqA_succ 2, ha2, hb2]; norm_num
  have hb3 : seqB 3 = 18 := by rw [seqB_succ 2, ha2, hb2]; norm_num
  have ha4 : seqA 4 = -16 := by rw [seqA_succ 3, ha3, hb3]; norm_num
  have hb4 : seqB 4 = 55 := by rw [seqB_succ 3, ha3, hb3]; norm_num
  have ha5 : seqA 5 = -87 := by rw [seqA_succ 4, ha4, hb4]; norm_num
  have hb5 : seqB 5 = 149 := by rw [seqB_succ 4, ha4, hb4]; norm_num
  have ha6 : seqA 6 = -323 := by rw [seqA_succ 5, ha5, hb5]; norm_num
  have hb6 : seqB 6 = 360 := by rw [seqB_succ 5, ha5, hb5]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [posSeqPair_def]
  · simp [posSeqPair_def, positivePairOfCoprime_def]
  · simp [posSeqPair_def, positivePairOfCoprime_def, ha2, hb2]
  · simp [posSeqPair_def, positivePairOfCoprime_def, ha3, hb3]
  · simp [posSeqPair_def, positivePairOfCoprime_def, ha4, hb4]
  · simp [posSeqPair_def, positivePairOfCoprime_def, ha5, hb5]
  · simp [posSeqPair_def, positivePairOfCoprime_def, ha6, hb6]

/-- For every $n \in \mathbb{N}$, there exist $n$ distinct ordered pairs $(a, b)$ of positive
integers with $a < b$ and $a^2 + ab + b^2 = 7^{2n}$. -/
theorem corollary_one_lt :
    ∀ n : ℕ, ∃ S : Finset (ℕ × ℕ), S.card = n ∧
      ∀ p ∈ S, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 7 ^ (2 * n) := by
  intro n
  induction n with
  | zero =>
    exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨S, hcard, hS⟩ := ih
    let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (7 * p.1, 7 * p.2)
    have hf_inj : Function.Injective f := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [f, Prod.mk.injEq, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at h
      exact Prod.ext h.1 h.2
    let S' := S.image f
    have hS'_card : S'.card = n := by rw [Finset.card_image_of_injective S hf_inj, hcard]
    obtain ⟨a, b, ha, hb, hcop, heq⟩ := proposition_one (2 * (n + 1)) (by omega)
    have hab_ne : a ≠ b := by
      rintro rfl
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop
      subst hcop
      have hpow : (7 : ℕ) ^ (2 * (n + 1)) = 3 := by linarith
      have hdvd : 7 ∣ 3 := hpow ▸ dvd_pow_self 7 (by omega)
      omega
    obtain ⟨a', b', ha', hlt', hcop', heq'⟩ :
        ∃ a' b' : ℕ, 0 < a' ∧ a' < b' ∧ Nat.Coprime a' b' ∧
          a' ^ 2 + a' * b' + b' ^ 2 = 7 ^ (2 * (n + 1)) := by
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · exact ⟨a, b, ha, hlt, hcop, heq⟩
      · exact ⟨b, a, hb, hgt, hcop.symm, by linarith⟩
    have hnotMem : (a', b') ∉ S' := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨q, _, hq⟩ := hmem
      simp only [f, Prod.mk.injEq] at hq
      have h7a : 7 ∣ a' := ⟨q.1, hq.1.symm⟩
      have h7b : 7 ∣ b' := ⟨q.2, hq.2.symm⟩
      have h7gcd : 7 ∣ Nat.gcd a' b' := Nat.dvd_gcd h7a h7b
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop'] at h7gcd
      omega
    refine ⟨insert (a', b') S', ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnotMem, hS'_card]
    · intro p hp
      rw [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · exact ⟨ha', hlt', heq'⟩
      · rw [Finset.mem_image] at hp
        obtain ⟨q, hqS, rfl⟩ := hp
        obtain ⟨hq1, hq2, hqeq⟩ := hS q hqS
        dsimp only [f]
        refine ⟨by omega, by omega, ?_⟩
        calc
          (7 * q.1) ^ 2 + (7 * q.1) * (7 * q.2) + (7 * q.2) ^ 2
              = 7 ^ 2 * (q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2) := by ring
          _ = 7 ^ 2 * 7 ^ (2 * n) := by rw [hqeq]
          _ = 7 ^ (2 * (n + 1)) := by rw [← pow_add]; congr 1; omega

/-- For every $n \in \mathbb{N}$, the equation $a^2 + ab + b^2 = 7^{2n}$ has at least $n$ distinct
positive integer solutions $(a, b)$. -/
theorem corollary_one :
    ∀ n : ℕ, ∃ S : Finset (ℕ × ℕ), S.card = n ∧
      ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 7 ^ (2 * n) := by
  intro n
  obtain ⟨S, hcard, hS⟩ := corollary_one_lt n
  exact ⟨S, hcard, fun p hp ↦
    let ⟨h1, h2, h3⟩ := hS p hp
    ⟨h1, lt_trans h1 h2, h3⟩⟩

private lemma eisenstein_unit_cases {u : EisensteinInt} (hu : u.norm = 1) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨-1, 1⟩ ∨ u = ⟨1, -1⟩ := by
  rcases u with ⟨x, y⟩
  have h4 : (2 * x + y) ^ 2 + 3 * y ^ 2 = 4 := by
    have := QuadraticAlgebra.OmegaOrder.four_mul_norm (by decide : (-3 : ℤ) % 4 = 1)
      (⟨x, y⟩ : EisensteinInt)
    dsimp only at this
    linarith
  have hy_sq : y ^ 2 ≤ 1 := by linarith [sq_nonneg (2 * x + y)]
  have him_range : y = -1 ∨ y = 0 ∨ y = 1 := by
    by_contra h
    have hy_abs : 2 ≤ y ∨ y ≤ -2 := by omega
    rcases hy_abs with hy2 | hy2 <;> nlinarith
  rcases him_range with rfl | rfl | rfl
  · have hx : x = 0 ∨ x = 1 := by
      have hsq : (2 * x - 1) ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with h | h <;> omega
    rcases hx with rfl | rfl <;> simp
  · have hx : x = -1 ∨ x = 1 := by
      have hsq : x ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with h | h <;> omega
    rcases hx with rfl | rfl <;> simp
  · have hx : x = -1 ∨ x = 0 := by
      have hsq : (2 * x + 1) ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with h | h <;> omega
    rcases hx with rfl | rfl <;> simp

private lemma not_dvd_star_of_prime_norm {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    {π : EisensteinInt} (hnorm : π.norm = p) : ¬ (π ∣ star π) := by
  rintro ⟨u, hu⟩
  have hunorm : u.norm = 1 := by
    have hmul : π.norm * u.norm = π.norm := by
      rw [← map_mul, ← hu, QuadraticAlgebra.norm_star]
    have hp0 : (π.norm : ℤ) ≠ 0 := by rw [hnorm]; exact Nat.cast_ne_zero.mpr hp.ne_zero
    exact mul_left_cancel₀ hp0 (by linarith)
  have hnot_sq : ∀ k : ℤ, (p : ℤ) ≠ k ^ 2 := by
    intro k hk
    have hnat : p = k.natAbs ^ 2 := by
      have : (p : ℤ) = (k.natAbs : ℤ) ^ 2 := by rw [hk, Int.natAbs_sq]
      exact_mod_cast this
    exact hp.not_isSquare ⟨k.natAbs, by rw [hnat, sq]⟩
  have hnot_three_sq : ∀ k : ℤ, (p : ℤ) ≠ 3 * k ^ 2 := by
    intro k hk
    have hdvd : 3 ∣ p := by
      have : (3 : ℤ) ∣ (p : ℤ) := ⟨k ^ 2, hk⟩
      exact_mod_cast this
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd).symm
  rcases π with ⟨a, b⟩
  rw [eisenstein_norm_eq] at hnorm
  rcases eisenstein_unit_cases hunorm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hre := congrArg QuadraticAlgebra.re hu
    have him := congrArg QuadraticAlgebra.im hu
    simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul, mul_one, mul_zero,
      add_zero, zero_add, mul_neg] at hre him
  · have hb : b = 0 := by linarith
    rw [hb] at hnorm
    exact hnot_sq a (by linarith)
  · have hb : b = -2 * a := by linarith
    rw [hb] at hnorm
    exact hnot_three_sq a (by linear_combination -hnorm)
  · have ha : a = -2 * b := by linarith
    rw [ha] at hnorm
    exact hnot_three_sq b (by linear_combination -hnorm)
  · have ha : a = 0 := by linarith
    rw [ha] at hnorm
    exact hnot_sq b (by linarith)
  · have ha : a = -b := by linarith
    rw [ha] at hnorm
    exact hnot_sq b (by linear_combination -hnorm)
  · have ha : a = b := by linarith
    rw [ha] at hnorm
    exact hnot_three_sq b (by linear_combination -hnorm)

private lemma exists_eisenstein_prime_factor {p : ℕ} (hp : Nat.Prime p) (hp6 : p % 6 = 1) :
    ∃ π : EisensteinInt, π.norm = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [Fintype.card_units, ZMod.card]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
  let w : ZMod p := (u : ZMod p)
  have hw3 : w ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hw1 : w ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    rw [hu1, orderOf_one] at hu
    omega
  have hw_quad : w ^ 2 + w + 1 = 0 := by
    have hprod : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hw1)
  let x : ℤ := (w.val : ℤ)
  have hx_dvd : (p : ℤ) ∣ x ^ 2 + x + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [x, ZMod.natCast_zmod_val] using hw_quad
  let _ : EuclideanDomain EisensteinInt :=
    QuadraticAlgebra.OmegaOrder.euclideanDomainOfGeNegEleven (by decide) (by decide) (by decide)
  let _ : IsDomain EisensteinInt :=
    QuadraticAlgebra.OmegaOrder.isDomain (by decide) (by decide) (by decide)
  let z0 : EisensteinInt := ⟨x, 1⟩
  have hz0_norm : z0.norm = x ^ 2 + x + 1 := by
    rw [eisenstein_norm_eq]
    simp [z0]
  have hp_dvd_prod : (p : EisensteinInt) ∣ z0 * star z0 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz0_norm]
    obtain ⟨k, hk⟩ := hx_dvd
    refine ⟨(k : EisensteinInt), ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one, ← Int.cast_natCast,
      ← Int.cast_mul, hk]
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    omega
  have hnot_irr : ¬ Irreducible (p : EisensteinInt) := by
    intro hirr
    have hprime : Prime (p : EisensteinInt) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    rcases hprime.dvd_or_dvd hp_dvd_prod with ⟨q, hq⟩ | ⟨q, hq⟩
    · have him := congrArg QuadraticAlgebra.im hq
      simp only [z0, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_natCast,
        QuadraticAlgebra.re_natCast, zero_mul, mul_zero, add_zero] at him
      have := Int.le_of_dvd zero_lt_one ⟨q.im, him⟩
      omega
    · have him := congrArg QuadraticAlgebra.im hq
      simp only [z0, QuadraticAlgebra.im_star, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_natCast, zero_mul, mul_zero,
        add_zero] at him
      have := Int.le_of_dvd zero_lt_one (dvd_neg.mp ⟨q.im, him⟩)
      omega
  have hnot_unit : ¬ IsUnit (p : EisensteinInt) := by
    simpa using QuadraticAlgebra.OmegaOrder.not_isUnit_intCast
      (by decide) (by decide) (by decide) (m := (p : ℤ)) (by omega) (by omega)
  obtain ⟨π, β, hp_eq, hπ_nu, hβ_nu⟩ :
      ∃ π β : EisensteinInt, (p : EisensteinInt) = π * β ∧ ¬ IsUnit π ∧ ¬ IsUnit β := by
    rw [irreducible_iff] at hnot_irr
    push Not at hnot_irr
    exact hnot_irr hnot_unit
  have hp0 : (p : EisensteinInt) ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.re h
    simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero, Nat.cast_eq_zero] at this
    omega
  have hdiscr : QuadraticAlgebra.discr (1 ^ 2 * ((-3 - 1) / 4)) 1 < 0 := by
    rw [QuadraticAlgebra.OmegaOrder.discr_eq (by decide)]
    norm_num
  have hπ_gt : 1 < π.norm := (QuadraticAlgebra.one_lt_norm_iff_of_discr_neg hdiscr
    (left_ne_zero_of_mul (hp_eq ▸ hp0))).mpr hπ_nu
  have hβ_gt : 1 < β.norm := (QuadraticAlgebra.one_lt_norm_iff_of_discr_neg hdiscr
    (right_ne_zero_of_mul (hp_eq ▸ hp0))).mpr hβ_nu
  have hnorm_mul : π.norm * β.norm = (p : ℤ) * (p : ℤ) := by
    rw [← map_mul, ← hp_eq, QuadraticAlgebra.norm_natCast, sq]
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have aux : ∀ a b : ℤ, 1 < b → a * b = (p : ℤ) * (p : ℤ) → (p : ℤ) ∣ a → a = p := by
    rintro a b hb hmul ⟨k, rfl⟩
    rcases hp_int.irreducible.isUnit_or_isUnit (by nlinarith : (p : ℤ) = k * b) with hk | hbu
    · rcases Int.isUnit_iff.mp hk with rfl | rfl <;> nlinarith
    · rcases Int.isUnit_iff.mp hbu with rfl | rfl <;> omega
  refine ⟨π, ?_⟩
  rcases hp_int.dvd_or_dvd ⟨(p : ℤ), hnorm_mul⟩ with h | h
  · exact aux π.norm β.norm hβ_gt hnorm_mul h
  · have hβ_eq : β.norm = p := aux β.norm π.norm hπ_gt (mul_comm π.norm β.norm ▸ hnorm_mul) h
    have hmul' : π.norm * (p : ℤ) = (p : ℤ) * (p : ℤ) := hβ_eq ▸ hnorm_mul
    exact mul_right_cancel₀ (by positivity) hmul'

/-- Generalization to arbitrary primes $p \equiv 1 \pmod 6$: for every integer $n \ge 1$, there
exist coprime positive integers $a, b$ satisfying $a^2 + ab + b^2 = p^n$. -/
theorem remark_one (p : ℕ) (hp : Nat.Prime p) (hp6 : p % 6 = 1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + a * b + b ^ 2 = p ^ n := by
  let _ : EuclideanDomain EisensteinInt :=
    QuadraticAlgebra.OmegaOrder.euclideanDomainOfGeNegEleven (by decide) (by decide) (by decide)
  let _ : IsDomain EisensteinInt :=
    QuadraticAlgebra.OmegaOrder.isDomain (by decide) (by decide) (by decide)
  obtain ⟨π, hπ_norm⟩ := exists_eisenstein_prime_factor hp hp6
  have hstar_prime : Prime (star π) := by
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    apply QuadraticAlgebra.irreducible_of_prime_norm
    rw [QuadraticAlgebra.norm_star, hπ_norm]
    exact Nat.prime_iff_prime_int.mp hp
  have hnot_dvd : ¬ (star π ∣ π) := by
    rintro ⟨u, hu⟩
    apply not_dvd_star_of_prime_norm hp (by omega) hπ_norm
    exact ⟨star u, by simpa [star_mul, mul_comm] using congrArg star hu⟩
  let z := π ^ n
  have hz_eq : z.re ^ 2 + z.re * z.im + z.im ^ 2 = ((p ^ n : ℕ) : ℤ) := by
    rw [← eisenstein_norm_eq z]
    simp only [z, map_pow, hπ_norm, Nat.cast_pow]
  have hgcd : Int.gcd z.re z.im = 1 := by
    set d := Int.gcd z.re z.im
    have hd_a : (d : ℤ) ∣ z.re := Int.gcd_dvd_left z.re z.im
    have hd_b : (d : ℤ) ∣ z.im := Int.gcd_dvd_right z.re z.im
    have hd_pow : d ∣ p ^ n := by
      have hd_sum : (d : ℤ) ∣ z.re ^ 2 + z.re * z.im + z.im ^ 2 :=
        dvd_add (dvd_add (dvd_pow hd_a (by decide)) (dvd_mul_of_dvd_left hd_a _))
          (dvd_pow hd_b (by decide))
      rw [hz_eq] at hd_sum
      exact Int.natCast_dvd_natCast.mp hd_sum
    have hd_z : (d : EisensteinInt) ∣ z := by
      have hz_decomp :
          z = (z.re : EisensteinInt) + (z.im : EisensteinInt) * QuadraticAlgebra.omega := by
        ext <;> simp
      rw [hz_decomp]
      exact dvd_add (map_dvd (Int.castRingHom EisensteinInt) hd_a)
        (dvd_mul_of_dvd_left (map_dvd (Int.castRingHom EisensteinInt) hd_b) _)
    by_contra hd1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (dvd_trans hqd hd_pow))
    subst q
    have hp_dvd_z : (p : EisensteinInt) ∣ z :=
      dvd_trans (map_dvd (Nat.castRingHom EisensteinInt) hqd) hd_z
    have hp_factor : (p : EisensteinInt) = π * star π := by
      have := QuadraticAlgebra.algebraMap_norm_eq_mul_star π
      rw [hπ_norm] at this
      simpa using this
    exact hnot_dvd (hstar_prime.dvd_of_dvd_pow
      (dvd_trans (hp_factor ▸ dvd_mul_left (star π) π) hp_dvd_z))
  have hspec := positivePairOfCoprime_spec (one_lt_pow₀ hp.one_lt (by omega)) hgcd hz_eq
  exact ⟨(positivePairOfCoprime z.re z.im).1, (positivePairOfCoprime z.re z.im).2, hspec⟩

/-- Generalization of `corollary_one_lt` to any prime $p \equiv 1 \pmod 6$: for every $n \in
\mathbb{N}$, there exist $n$ distinct ordered pairs $(a, b)$ of positive integers with $a < b$ and
$a^2 + ab + b^2 = p^{2n}$. -/
theorem remark_one_corollary (p : ℕ) (hp : Nat.Prime p) (hp6 : p % 6 = 1) (n : ℕ) :
    ∃ S : Finset (ℕ × ℕ), S.card = n ∧
      ∀ q ∈ S, 0 < q.1 ∧ q.1 < q.2 ∧ q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2 = p ^ (2 * n) := by
  have hp7 : 7 ≤ p := by have := hp.two_le; omega
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨S, hcard, hS⟩ := ih
    let f : ℕ × ℕ → ℕ × ℕ := fun q ↦ (p * q.1, p * q.2)
    have hf_inj : Function.Injective f := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [f, Prod.mk.injEq, mul_eq_mul_left_iff, hp.ne_zero, or_false] at h
      exact Prod.ext h.1 h.2
    let S' := S.image f
    have hS'_card : S'.card = n := by rw [Finset.card_image_of_injective S hf_inj, hcard]
    obtain ⟨a, b, ha, hb, hcop, heq⟩ := remark_one p hp hp6 (2 * (n + 1)) (by omega)
    have hab_ne : a ≠ b := by
      rintro rfl
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop
      subst hcop
      have hpow : p ^ (2 * (n + 1)) = 3 := by linarith
      have hdvd : p ∣ 3 := hpow ▸ dvd_pow_self p (by omega)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    obtain ⟨a', b', ha', hlt', hcop', heq'⟩ :
        ∃ a' b' : ℕ, 0 < a' ∧ a' < b' ∧ Nat.Coprime a' b' ∧
          a' ^ 2 + a' * b' + b' ^ 2 = p ^ (2 * (n + 1)) := by
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · exact ⟨a, b, ha, hlt, hcop, heq⟩
      · exact ⟨b, a, hb, hgt, hcop.symm, by linarith⟩
    have hnotMem : (a', b') ∉ S' := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨q, _, hq⟩ := hmem
      simp only [f, Prod.mk.injEq] at hq
      have hpa : p ∣ a' := ⟨q.1, hq.1.symm⟩
      have hpb : p ∣ b' := ⟨q.2, hq.2.symm⟩
      have hpgcd : p ∣ Nat.gcd a' b' := Nat.dvd_gcd hpa hpb
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop'] at hpgcd
      exact hp.not_dvd_one hpgcd
    refine ⟨insert (a', b') S', ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnotMem, hS'_card]
    · intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact ⟨ha', hlt', heq'⟩
      · rw [Finset.mem_image] at hq
        obtain ⟨u, huS, rfl⟩ := hq
        obtain ⟨hu1, hu2, hueq⟩ := hS u huS
        dsimp only [f]
        refine ⟨Nat.mul_pos hp.pos hu1, Nat.mul_lt_mul_of_pos_left hu2 hp.pos, ?_⟩
        calc
          (p * u.1) ^ 2 + (p * u.1) * (p * u.2) + (p * u.2) ^ 2
              = p ^ 2 * (u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2) := by ring
          _ = p ^ 2 * p ^ (2 * n) := by rw [hueq]
          _ = p ^ (2 * (n + 1)) := by rw [← pow_add]; congr 1; omega

end Papers.arxiv_2104_08932

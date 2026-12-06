module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Bouzalmat, Ahmed Sani, "A new
   characterization of prime Fermat's numbers", arXiv:2104.04875 (v1),
   https://arxiv.org/abs/2104.04875. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.LucasLehmer.TwoPowIterates
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Fermat
public import Mathlib.NumberTheory.Zsqrtd.Basic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for the Fermat-Number Sequence in $\mathbb{Z}[\sqrt{2}]$

Formalizes Section 1 (`main.tex`, lines 154–204) of Ahmed Bouzalmat and Ahmed Sani,
*A new characterization of prime Fermat's numbers* (`arXiv:2104.04875v1`).

## Main declarations

- `Papers.arxiv_2104_04875.seqA`: the integer sequence $A_1 = 6$, $A_{n+1} = A_n^2 - 2$ for
  $n \ge 1$, together with monotonicity (`seqA_strictMonoOn`), parity (`even_seqA`), and canonical
  companion Lucas bridge `seqA_succ_eq_lucasV` ($A_{n+1} = V_{2^n}(6, 1)$).
- `Papers.arxiv_2104_04875.unitU`, `Papers.arxiv_2104_04875.unitV`: the conjugate units
  $u = 3 + 2\sqrt{2}$ and $v = 3 - 2\sqrt{2}$ in `ℤ√2`.
- `Papers.arxiv_2104_04875.seqA_succ_eq_pow_add_pow`: closed form $A_{n+1} = u^{2^n} + v^{2^n}$
  for all $n \ge 0$ (Proposition 1.1).
- `Papers.arxiv_2104_04875.ZsqrtdModEq`: congruence modulo an integer in `ℤ√2`, with its
  coordinatewise characterization `zsqrtdModEq_iff_re_im`.
- `Papers.arxiv_2104_04875.two_pow_half_pred_fermat_modEq_one`: modular power identity
  $2^{(F_n - 1)/2} \equiv 1 \pmod{F_n}$ for all $n \ge 2$.
- `Papers.arxiv_2104_04875.unitU_pow_fermat_modEq`,
  `Papers.arxiv_2104_04875.unitV_pow_fermat_modEq`: Frobenius congruences
  $u^{F_n} \equiv u \pmod{F_n}$ and $v^{F_n} \equiv v \pmod{F_n}$ for prime $F_n$ with $n \ge 2$
  (Lemma 1.2, repaired with $n \ge 2$).

## Source correspondence

- `main.tex:160–170`: `seqA`, `seqA_strictMonoOn`, `even_seqA`, `seqA_succ_eq_lucasV`, `unitU`,
  `unitV`, `unitU_add_unitV`, `unitU_mul_unitV`.
- `main.tex:171–176` (Proposition 1.1): `seqA_succ_eq_pow_add_pow`.
- `main.tex:177–188`: `ZsqrtdModEq`, `zsqrtdModEq_iff_re_im`.
- `main.tex:189–204` (Lemma 1.2): `two_pow_half_pred_fermat_modEq_one`,
  `zsqrtd_pow_prime_modEq`, `zsqrtd_pow_fermat_modEq`, `unitU_pow_fermat_modEq`,
  `unitV_pow_fermat_modEq`.

## Formalization notes

- On `main.tex:180`, the congruence relation $x \equiv y \pmod p$ in $\mathbb{Z}[\sqrt{2}]$ is
  written with $k \in \mathbb{Z}$ instead of $k \in \mathbb{Z}[\sqrt{2}]$, whereas lines 183–187
  give the intended coordinatewise equivalence $a \equiv a' \pmod p \land b \equiv b' \pmod p$.
- The congruence $u^{F_n} \equiv u \pmod{F_n}$ (Lemma 1.2, `main.tex:189–204`) fails for
  $n = 0$ ($F_0 = 3$) and $n = 1$ ($F_1 = 5$) because the exponent inequality $n + 1 \le 2^n - 1$
  relating $2^{2^{n+1}}$ to $2^{(F_n - 1)/2} = 2^{2^{2^n - 1}}$ holds iff $n \ge 2$. Counterexamples
  are proved in `Papers.arxiv_2104_04875.Examples`.
-/

public section

open PaperLib

namespace Papers.arxiv_2104_04875

/-! ### The Integer Sequence $(A_n)_{n \ge 1}$ -/

/-- The integer sequence $(A_n)_{n \ge 1}$ defined by $A_1 = 6$ and $A_{n+1} = A_n^2 - 2$ for
$n \ge 1$ (with the unused index $0$ set to $0$). -/
def seqA : ℕ → ℤ
  | 0 => 0
  | 1 => 6
  | n + 2 => (seqA (n + 1)) ^ 2 - 2

/-- Definitional equation for `seqA`. -/
theorem seqA_def (n : ℕ) :
    seqA n = match n with
      | 0 => 0
      | 1 => 6
      | n + 2 => (seqA (n + 1)) ^ 2 - 2 := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp]
theorem seqA_zero : seqA 0 = 0 := by rfl

@[simp]
theorem seqA_one : seqA 1 = 6 := by rfl

@[simp]
theorem seqA_succ_succ (n : ℕ) : seqA (n + 2) = (seqA (n + 1)) ^ 2 - 2 := by rfl

/-- Recurrence $A_{n+1} = A_n^2 - 2$ for all $n \ge 1$. -/
theorem seqA_succ {n : ℕ} (hn : 1 ≤ n) : seqA (n + 1) = (seqA n) ^ 2 - 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Identification of $A_{n+1}$ ($n \ge 0$) with the dyadic companion Lucas sequence
$V_{2^n}(6, 1)$. -/
theorem seqA_succ_eq_lucasV (n : ℕ) :
    seqA (n + 1) = LinearRecurrence.lucasV (6 : ℤ) 1 (2 ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [seqA_succ_succ, ih, LucasSequence.lucasV_one_two_pow_succ]

/-- Identification of $A_n$ ($n \ge 1$) with the dyadic companion Lucas sequence
$V_{2^{n-1}}(6, 1)$. -/
theorem seqA_eq_lucasV {n : ℕ} (hn : 1 ≤ n) :
    seqA n = LinearRecurrence.lucasV (6 : ℤ) 1 (2 ^ (n - 1)) := by
  have h := seqA_succ_eq_lucasV (n - 1)
  rwa [Nat.sub_add_cancel hn] at h

/-- Explicit value $A_2 = 34$. -/
theorem seqA_two : seqA 2 = 34 := by
  rw [seqA_succ_succ, seqA_one]
  norm_num

/-- Explicit value $A_3 = 1154$. -/
theorem seqA_three : seqA 3 = 1154 := by
  rw [seqA_succ_succ, seqA_two]
  norm_num

/-- Lower bound $A_n \ge 6$ for all $n \ge 1$. -/
theorem six_le_seqA {n : ℕ} (hn : 1 ≤ n) : 6 ≤ seqA n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [seqA_succ hk]
    nlinarith

/-- Positivity $A_n > 0$ for all $n \ge 1$. -/
theorem seqA_pos {n : ℕ} (hn : 1 ≤ n) : 0 < seqA n :=
  lt_of_lt_of_le (by norm_num) (six_le_seqA hn)

/-- Stepwise strict increase $A_n < A_{n+1}$ for all $n \ge 1$. -/
theorem seqA_lt_succ {n : ℕ} (hn : 1 ≤ n) : seqA n < seqA (n + 1) := by
  have h6 : 6 ≤ seqA n := six_le_seqA hn
  rw [seqA_succ hn]
  nlinarith

/-- Strict monotonicity of $(A_n)_{n \ge 1}$ on $\{n \in \mathbb{N} \mid n \ge 1\}$. -/
theorem seqA_strictMonoOn : StrictMonoOn seqA {n : ℕ | 1 ≤ n} := by
  intro m hm n _ hmn
  induction hmn with
  | refl => exact seqA_lt_succ hm
  | @step k hmk ih =>
    exact lt_trans (ih (le_trans hm (Nat.le_of_lt hmk)))
      (seqA_lt_succ (le_trans hm (Nat.le_of_lt hmk)))

/-- Every term $A_n$ ($n \ge 1$) is even. -/
theorem even_seqA {n : ℕ} (hn : 1 ≤ n) : Even (seqA n) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨3, by simp⟩
  | succ k hk ih =>
    rw [seqA_succ hk]
    rcases ih with ⟨t, ht⟩
    refine ⟨2 * t ^ 2 - 1, ?_⟩
    rw [ht]
    ring

/-! ### Conjugate Units $u, v \in \mathbb{Z}[\sqrt{2}]$ and Closed Form -/

/-- The fundamental unit square $u = 3 + 2\sqrt{2} \in \mathbb{Z}[\sqrt{2}]$. -/
def unitU : ℤ√2 := ⟨3, 2⟩

/-- The conjugate unit $v = 3 - 2\sqrt{2} \in \mathbb{Z}[\sqrt{2}]$. -/
def unitV : ℤ√2 := ⟨3, -2⟩

/-- Definitional equation for `unitU`. -/
theorem unitU_def : unitU = ⟨3, 2⟩ := by rfl

/-- Definitional equation for `unitV`. -/
theorem unitV_def : unitV = ⟨3, -2⟩ := by rfl

@[simp]
theorem unitU_re : unitU.re = 3 := by rfl

@[simp]
theorem unitU_im : unitU.im = 2 := by rfl

@[simp]
theorem unitV_re : unitV.re = 3 := by rfl

@[simp]
theorem unitV_im : unitV.im = -2 := by rfl

/-- $v = \overline{u}$ under conjugation in $\mathbb{Z}[\sqrt{2}]$. -/
theorem unitV_eq_star_unitU : unitV = star unitU := by
  ext <;> simp

/-- $u + v = 6$ in $\mathbb{Z}[\sqrt{2}]$. -/
theorem unitU_add_unitV : unitU + unitV = 6 := by
  ext <;> simp

/-- $u v = 1$ in $\mathbb{Z}[\sqrt{2}]$. -/
theorem unitU_mul_unitV : unitU * unitV = 1 := by
  ext <;> simp

/-- $v u = 1$ in $\mathbb{Z}[\sqrt{2}]$. -/
theorem unitV_mul_unitU : unitV * unitU = 1 := by
  rw [mul_comm, unitU_mul_unitV]

/-- Norm $N(u) = 3^2 - 2 \cdot 2^2 = 1$ in $\mathbb{Z}[\sqrt{2}]$. -/
theorem unitU_norm : unitU.norm = 1 := by
  rw [Zsqrtd.norm_def, unitU_re, unitU_im]
  norm_num

/-- Norm $N(v) = 3^2 - 2 \cdot (-2)^2 = 1$ in $\mathbb{Z}[\sqrt{2}]$. -/
theorem unitV_norm : unitV.norm = 1 := by
  rw [Zsqrtd.norm_def, unitV_re, unitV_im]
  norm_num

/-- $u$ is a unit in $\mathbb{Z}[\sqrt{2}]$. -/
theorem isUnit_unitU : IsUnit unitU :=
  ⟨⟨unitU, unitV, unitU_mul_unitV, unitV_mul_unitU⟩, rfl⟩

/-- $v$ is a unit in $\mathbb{Z}[\sqrt{2}]$. -/
theorem isUnit_unitV : IsUnit unitV :=
  ⟨⟨unitV, unitU, unitV_mul_unitU, unitU_mul_unitV⟩, rfl⟩

/-- Closed-form expression $A_{n+1} = u^{2^n} + v^{2^n}$ in $\mathbb{Z}[\sqrt{2}]$ for all
$n \ge 0$. -/
theorem seqA_succ_eq_pow_add_pow (n : ℕ) :
    (seqA (n + 1) : ℤ√2) = unitU ^ (2 ^ n) + unitV ^ (2 ^ n) := by
  induction n with
  | zero =>
    simp [unitU_add_unitV]
  | succ k ih =>
    rw [seqA_succ_succ]
    push_cast
    rw [ih]
    have hpow : (unitU * unitV) ^ (2 ^ k) = 1 := by
      rw [unitU_mul_unitV, one_pow]
    have hsq :
        (unitU ^ (2 ^ k) + unitV ^ (2 ^ k)) ^ 2 - 2 =
          (unitU ^ (2 ^ k)) ^ 2 + (unitV ^ (2 ^ k)) ^ 2 +
            2 * (unitU * unitV) ^ (2 ^ k) - 2 := by
      rw [mul_pow]
      ring
    rw [hsq, hpow]
    have hexp : ∀ z : ℤ√2, (z ^ (2 ^ k)) ^ 2 = z ^ (2 ^ (k + 1)) := fun z ↦ by
      rw [← pow_mul, pow_succ]
    rw [hexp unitU, hexp unitV]
    ring

/-- Closed-form expression $A_n = u^{2^{n-1}} + v^{2^{n-1}}$ in $\mathbb{Z}[\sqrt{2}]$ for all
$n \ge 1$. -/
theorem seqA_eq_pow_add_pow {n : ℕ} (hn : 1 ≤ n) :
    (seqA n : ℤ√2) = unitU ^ (2 ^ (n - 1)) + unitV ^ (2 ^ (n - 1)) := by
  have h := seqA_succ_eq_pow_add_pow (n - 1)
  rwa [Nat.sub_add_cancel hn] at h

/-! ### Congruence Modulo an Integer in $\mathbb{Z}[\sqrt{2}]$ -/

/-- Congruence $x \equiv y \pmod m$ in $\mathbb{Z}[\sqrt{2}]$, defined by divisibility
$(m : \mathbb{Z}[\sqrt{2}]) \mid (x - y)$. -/
def ZsqrtdModEq (m : ℤ) (x y : ℤ√2) : Prop :=
  (m : ℤ√2) ∣ (x - y)

/-- Definitional characterization of `ZsqrtdModEq`. -/
theorem zsqrtdModEq_def (m : ℤ) (x y : ℤ√2) :
    ZsqrtdModEq m x y ↔ (m : ℤ√2) ∣ (x - y) :=
  Iff.rfl

/-- Coordinatewise characterization of congruence modulo $m$ in $\mathbb{Z}[\sqrt{2}]$:
$a + b\sqrt{2} \equiv a' + b'\sqrt{2} \pmod m$ iff $a \equiv a' \pmod m$ and
$b \equiv b' \pmod m$. -/
@[simp]
theorem zsqrtdModEq_iff_re_im (m : ℤ) (x y : ℤ√2) :
    ZsqrtdModEq m x y ↔ x.re ≡ y.re [ZMOD m] ∧ x.im ≡ y.im [ZMOD m] := by
  rw [zsqrtdModEq_def, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    have hre := congrArg Zsqrtd.re hk
    have him := congrArg Zsqrtd.im hk
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_smul, Zsqrtd.im_smul] at hre him
    exact ⟨⟨-k.re, by linarith⟩, ⟨-k.im, by linarith⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨-a, -b⟩, ?_⟩
    ext
    · simp only [Zsqrtd.re_sub, Zsqrtd.re_smul]
      linarith
    · simp only [Zsqrtd.im_sub, Zsqrtd.im_smul]
      linarith

/-- Reflexivity of `ZsqrtdModEq`. -/
theorem zsqrtdModEq_refl (m : ℤ) (x : ℤ√2) : ZsqrtdModEq m x x := by
  rw [zsqrtdModEq_def, sub_self]
  exact dvd_zero _

/-- Symmetry of `ZsqrtdModEq`. -/
theorem zsqrtdModEq_symm {m : ℤ} {x y : ℤ√2} (h : ZsqrtdModEq m x y) :
    ZsqrtdModEq m y x := by
  rw [zsqrtdModEq_def] at h ⊢
  simpa using dvd_neg.mpr h

/-- Transitivity of `ZsqrtdModEq`. -/
theorem zsqrtdModEq_trans {m : ℤ} {x y z : ℤ√2}
    (hxy : ZsqrtdModEq m x y) (hyz : ZsqrtdModEq m y z) :
    ZsqrtdModEq m x z := by
  rw [zsqrtdModEq_def] at hxy hyz ⊢
  have hsum := dvd_add hxy hyz
  simpa [sub_add_sub_cancel] using hsum

/-- Addition preserves `ZsqrtdModEq`. -/
theorem zsqrtdModEq_add {m : ℤ} {x₁ y₁ x₂ y₂ : ℤ√2}
    (h₁ : ZsqrtdModEq m x₁ y₁) (h₂ : ZsqrtdModEq m x₂ y₂) :
    ZsqrtdModEq m (x₁ + x₂) (y₁ + y₂) := by
  rw [zsqrtdModEq_def] at h₁ h₂ ⊢
  have hsum := dvd_add h₁ h₂
  have heq : (x₁ - y₁) + (x₂ - y₂) = (x₁ + x₂) - (y₁ + y₂) := by ring
  rwa [heq] at hsum

/-- Subtraction preserves `ZsqrtdModEq`. -/
theorem zsqrtdModEq_sub {m : ℤ} {x₁ y₁ x₂ y₂ : ℤ√2}
    (h₁ : ZsqrtdModEq m x₁ y₁) (h₂ : ZsqrtdModEq m x₂ y₂) :
    ZsqrtdModEq m (x₁ - x₂) (y₁ - y₂) := by
  rw [zsqrtdModEq_def] at h₁ h₂ ⊢
  have hdiff := dvd_sub h₁ h₂
  have heq : (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) - (y₁ - y₂) := by ring
  rwa [heq] at hdiff

/-- Multiplication preserves `ZsqrtdModEq`. -/
theorem zsqrtdModEq_mul {m : ℤ} {x₁ y₁ x₂ y₂ : ℤ√2}
    (h₁ : ZsqrtdModEq m x₁ y₁) (h₂ : ZsqrtdModEq m x₂ y₂) :
    ZsqrtdModEq m (x₁ * x₂) (y₁ * y₂) := by
  rw [zsqrtdModEq_def] at h₁ h₂ ⊢
  have h := dvd_add (dvd_mul_of_dvd_left h₁ x₂) (dvd_mul_of_dvd_right h₂ y₁)
  have heq : (x₁ - y₁) * x₂ + y₁ * (x₂ - y₂) = x₁ * x₂ - y₁ * y₂ := by ring
  rwa [heq] at h

/-- Powers preserve `ZsqrtdModEq`. -/
theorem zsqrtdModEq_pow {m : ℤ} {x y : ℤ√2} (k : ℕ) (h : ZsqrtdModEq m x y) :
    ZsqrtdModEq m (x ^ k) (y ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa [pow_succ] using zsqrtdModEq_mul ih h

/-- Congruence of integer casts in $\mathbb{Z}[\sqrt{2}]$ coincides with integer congruence. -/
theorem zsqrtdModEq_intCast_iff (m a b : ℤ) :
    ZsqrtdModEq m (a : ℤ√2) (b : ℤ√2) ↔ a ≡ b [ZMOD m] := by
  simp

/-! ### Frobenius Congruence for Fermat Primes ($n \ge 2$) -/

private lemma add_one_le_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ 2 ^ n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 4 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
      simpa using this
    rw [pow_succ]
    omega

private lemma zsqrtd_add_pow_prime_modEq {p : ℕ} (hp : p.Prime) (x y : ℤ√2) :
    ZsqrtdModEq (p : ℤ) ((x + y) ^ p) (x ^ p + y ^ p) := by
  rw [zsqrtdModEq_def, add_pow]
  have hsplit :
      (∑ k ∈ Finset.range (p + 1), x ^ k * y ^ (p - k) * (p.choose k : ℤ√2)) -
        (x ^ p + y ^ p) =
      ∑ k ∈ Finset.Ico 1 p, x ^ k * y ^ (p - k) * (p.choose k : ℤ√2) := by
    have h0 : 0 < p := hp.pos
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      mul_one, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h0, pow_zero, one_mul,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  rw [hsplit]
  refine Finset.dvd_sum fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hk.2
  rcases hdvd with ⟨c, hc⟩
  refine ⟨x ^ k * y ^ (p - k) * (c : ℤ√2), ?_⟩
  have hcast : (p.choose k : ℤ√2) = ((p : ℤ) : ℤ√2) * (c : ℤ√2) := by
    rw [hc]
    push_cast
    rfl
  rw [hcast]
  ring

private lemma sqrtd_pow_odd {p : ℕ} (hodd : Odd p) :
    (Zsqrtd.sqrtd : ℤ√2) ^ p = (((2 : ℤ) ^ ((p - 1) / 2) : ℤ) : ℤ√2) * Zsqrtd.sqrtd := by
  obtain ⟨k, hk⟩ := hodd
  have hdiv : (p - 1) / 2 = k := by omega
  rw [hdiv, hk, pow_add, pow_one, pow_mul]
  have hsq : (Zsqrtd.sqrtd : ℤ√2) ^ 2 = ((2 : ℤ) : ℤ√2) := by
    ext <;> simp [pow_two]
  rw [hsq]
  push_cast
  rfl

/-- For every $n \ge 2$, the midpoint exponent $m = (F_n - 1)/2 = 2^{2^n - 1}$ satisfies
$2^m \equiv 1 \pmod{F_n}$. -/
theorem two_pow_half_pred_fermat_modEq_one {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 ^ (2 ^ n - 1)) ≡ 1 [MOD Nat.fermatNumber n] := by
  have hF : (Nat.fermatNumber n : ℤ) = (2 : ℤ) ^ (2 ^ n) + 1 := by
    simp [Nat.fermatNumber]
  have hneg : (2 : ℤ) ^ (2 ^ n) ≡ -1 [ZMOD (Nat.fermatNumber n : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    linarith
  have hsq : (2 : ℤ) ^ (2 ^ (n + 1)) ≡ 1 [ZMOD (Nat.fermatNumber n : ℤ)] := by
    have h1 := hneg.pow 2
    have hexp : ((2 : ℤ) ^ (2 ^ n)) ^ 2 = (2 : ℤ) ^ (2 ^ (n + 1)) := by
      rw [← pow_mul, pow_succ]
    simpa [hexp] using h1
  have hle : n + 1 ≤ 2 ^ n - 1 := add_one_le_two_pow_sub_one hn
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  have hpow : (2 : ℤ) ^ (2 ^ (2 ^ n - 1)) ≡ 1 [ZMOD (Nat.fermatNumber n : ℤ)] := by
    have hmul : 2 ^ (2 ^ n - 1) = 2 ^ (n + 1) * 2 ^ r := by
      rw [hr, pow_add]
    rw [hmul, pow_mul]
    simpa using hsq.pow (2 ^ r)
  exact Int.natCast_modEq_iff.mp (by simpa using hpow)

/-- For any odd prime $p$ and any $x = a + b\sqrt{2} \in \mathbb{Z}[\sqrt{2}]$,
$x^p \equiv a + b \cdot 2^{(p-1)/2}\sqrt{2} \pmod p$. -/
theorem zsqrtd_pow_prime_modEq {p : ℕ} (hp : p.Prime) (hodd : Odd p) (x : ℤ√2) :
    ZsqrtdModEq (p : ℤ) (x ^ p) ⟨x.re, x.im * (2 : ℤ) ^ ((p - 1) / 2)⟩ := by
  have hx : x = (x.re : ℤ√2) + (x.im : ℤ√2) * Zsqrtd.sqrtd := by
    ext <;> simp
  have h1 : ZsqrtdModEq (p : ℤ) (x ^ p)
      ((x.re : ℤ√2) ^ p + ((x.im : ℤ√2) * Zsqrtd.sqrtd) ^ p) := by
    conv_lhs => rw [hx]
    exact zsqrtd_add_pow_prime_modEq hp _ _
  have h2 : ((x.re : ℤ√2) ^ p + ((x.im : ℤ√2) * Zsqrtd.sqrtd) ^ p) =
      ⟨x.re ^ p, x.im ^ p * (2 : ℤ) ^ ((p - 1) / 2)⟩ := by
    rw [mul_pow, sqrtd_pow_odd hodd]
    have hre_pow : (x.re : ℤ√2) ^ p = ((x.re ^ p : ℤ) : ℤ√2) := by norm_cast
    have him_pow : (x.im : ℤ√2) ^ p = ((x.im ^ p : ℤ) : ℤ√2) := by norm_cast
    rw [hre_pow, him_pow]
    change (⟨x.re ^ p, 0⟩ : ℤ√2) + ⟨x.im ^ p, 0⟩ * (⟨(2 : ℤ) ^ ((p - 1) / 2), 0⟩ * ⟨0, 1⟩) =
      ⟨x.re ^ p, x.im ^ p * (2 : ℤ) ^ ((p - 1) / 2)⟩
    ext <;> simp
  rw [h2] at h1
  refine zsqrtdModEq_trans h1 ?_
  rw [zsqrtdModEq_iff_re_im]
  refine ⟨Int.ModEq.pow_prime_eq_self hp x.re, ?_⟩
  exact (Int.ModEq.pow_prime_eq_self hp x.im).mul_right _

/-- For every $n \ge 2$ such that $F_n$ is prime, every $x \in \mathbb{Z}[\sqrt{2}]$ satisfies
$x^{F_n} \equiv x \pmod{F_n}$. -/
theorem zsqrtd_pow_fermat_modEq {n : ℕ} (hn : 2 ≤ n) (hp : (Nat.fermatNumber n).Prime)
    (x : ℤ√2) :
    ZsqrtdModEq (Nat.fermatNumber n : ℤ) (x ^ Nat.fermatNumber n) x := by
  have hodd : Odd (Nat.fermatNumber n) := Nat.odd_fermatNumber n
  have h1 := zsqrtd_pow_prime_modEq hp hodd x
  have hhalf : (Nat.fermatNumber n - 1) / 2 = 2 ^ (2 ^ n - 1) := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hF : Nat.fermatNumber n - 1 = 2 ^ (2 ^ n) := by
      simp [Nat.fermatNumber]
    rw [hF]
    have hpow : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
      calc
        2 ^ (2 ^ n) = 2 ^ (2 ^ n - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
        _ = 2 ^ (2 ^ n - 1) * 2 := pow_succ 2 _
        _ = 2 * 2 ^ (2 ^ n - 1) := mul_comm _ _
    rw [hpow, Nat.mul_div_right _ (by norm_num)]
  have htwo : (2 : ℤ) ^ ((Nat.fermatNumber n - 1) / 2) ≡ 1 [ZMOD (Nat.fermatNumber n : ℤ)] := by
    rw [hhalf]
    exact_mod_cast two_pow_half_pred_fermat_modEq_one hn
  refine zsqrtdModEq_trans h1 ?_
  rw [zsqrtdModEq_iff_re_im]
  refine ⟨Int.ModEq.refl _, ?_⟩
  simpa using htwo.mul_left x.im

/-- For every $n \ge 2$ such that $p = F_n$ is prime, $u^p \equiv u \pmod p$ in
$\mathbb{Z}[\sqrt{2}]$. -/
theorem unitU_pow_fermat_modEq {n : ℕ} (hn : 2 ≤ n) (hp : (Nat.fermatNumber n).Prime) :
    ZsqrtdModEq (Nat.fermatNumber n : ℤ) (unitU ^ Nat.fermatNumber n) unitU :=
  zsqrtd_pow_fermat_modEq hn hp unitU

/-- For every $n \ge 2$ such that $p = F_n$ is prime, $v^p \equiv v \pmod p$ in
$\mathbb{Z}[\sqrt{2}]$. -/
theorem unitV_pow_fermat_modEq {n : ℕ} (hn : 2 ≤ n) (hp : (Nat.fermatNumber n).Prime) :
    ZsqrtdModEq (Nat.fermatNumber n : ℤ) (unitV ^ Nat.fermatNumber n) unitV :=
  zsqrtd_pow_fermat_modEq hn hp unitV

end Papers.arxiv_2104_04875

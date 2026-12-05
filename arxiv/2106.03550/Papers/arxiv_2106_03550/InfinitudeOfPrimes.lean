module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Labib Haddad,
"A combinatorial theorem of Schur implies infinitude of primes",
arXiv:2106.03550 (2021-06-04), https://arxiv.org/abs/2106.03550.
Original paper copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Defs

import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2106_03550.Schur

/-!
# Mantissa Decomposition, Infinite Descent, and Infinitude of Primes (`arXiv:2106.03550`, Section 2)

This module formalizes the second section (*If the primes were finite in number*) and concluding
remark of Labib Haddad, *A combinatorial theorem of Schur implies infinitude of primes*
(`arXiv:2106.03550`):

1. **Prime-power products without uniqueness (`Papers.arxiv_2106_03550.prodPow`,
   `Papers.arxiv_2106_03550.exists_prodPow_eq_of_prime_dvd_mem`,
   `Papers.arxiv_2106_03550.exists_prodPow_eq_of_forall_prime_mem`)**: given any finite list
   `p : Fin k → ℕ`, every positive integer $m \ge 1$ whose prime divisors all appear in `p` admits
   an exponent representation $m = \prod_{i=1}^k p_i^{e_i}$, proved by strong induction and
   `Nat.exists_prime_and_dvd` without invoking uniqueness of prime factorization.
2. **Quartic root and mantissa decomposition (`Papers.arxiv_2106_03550.quarticPart`,
   `Papers.arxiv_2106_03550.mantissaPart`,
   `Papers.arxiv_2106_03550.quarticPart_pow_four_mul_mantissaPart`,
   `Papers.arxiv_2106_03550.exists_quartic_mantissa_decomp_of_prime_dvd_mem`,
   `Papers.arxiv_2106_03550.mantissaFinset`)**: setting $q_i = \lfloor e_i / 4 \rfloor$ and
   $r_i = e_i \bmod 4 \in \{0, 1, 2, 3\}$ gives $m = u(m)^4 M(m)$ where the mantissa $M(m)$
   takes at most $4^k$ values (`Papers.arxiv_2106_03550.card_mantissaFinset_le`).
3. **Fermat's infinite descent (`Papers.arxiv_2106_03550.not_pow_four_sub_pow_four_eq_sq_int`,
   `Papers.arxiv_2106_03550.not_pow_four_sub_pow_four_eq_sq_nat`)**: there are no positive
   integers $x, y, z$ with $z^4 - y^4 = x^2$, derived from `Int.not_pow_four_sub_pow_four_eq_sq`.
4. **Infinitude of primes (`Papers.arxiv_2106_03550.false_of_finite_prime_family`,
   `Papers.arxiv_2106_03550.false_of_finite_primes`, `Papers.arxiv_2106_03550.primes_infinite`,
   `Papers.arxiv_2106_03550.exists_prime_gt`)**: assuming only finitely many primes, applying
   `Papers.arxiv_2106_03550.schurLemma` to the mantissa pigeonholes yields $a < b < c$ with
   $a + b = c$ and common mantissa $d$, whence $u(c)^4 - u(b)^4 = (u(a)^2)^2$, contradicting
   infinite descent. Also formalizes the concluding ex-falso observation
   (`Papers.arxiv_2106_03550.finite_primes_equiv_not`) and concrete positive-domain witnesses.

## Main declarations

- `Papers.arxiv_2106_03550.prodPow`,
  `Papers.arxiv_2106_03550.exists_prodPow_eq_of_prime_dvd_mem`,
  `Papers.arxiv_2106_03550.exists_prodPow_eq_of_forall_prime_mem`: existence of prime-power
  representations without unique factorization.
- `Papers.arxiv_2106_03550.quarticPart`, `Papers.arxiv_2106_03550.mantissaPart`,
  `Papers.arxiv_2106_03550.quarticPart_pow_four_mul_mantissaPart`,
  `Papers.arxiv_2106_03550.exists_quartic_mantissa_decomp_of_prime_dvd_mem`:
  $m = u(m)^4 M(m)$ identity.
- `Papers.arxiv_2106_03550.mantissaFinset`,
  `Papers.arxiv_2106_03550.card_mantissaFinset_le`,
  `Papers.arxiv_2106_03550.mantissaPart_mem_mantissaFinset`: the at-most-$4^k$ mantissa
  pigeonholes.
- `Papers.arxiv_2106_03550.not_pow_four_sub_pow_four_eq_sq_int`,
  `Papers.arxiv_2106_03550.not_pow_four_sub_pow_four_eq_sq_nat`,
  `Papers.arxiv_2106_03550.pow_four_add_pow_four_ne_pow_four_pnat`: Fermat's quartic descent
  theorem.
- `Papers.arxiv_2106_03550.false_of_finite_prime_family`,
  `Papers.arxiv_2106_03550.false_of_finite_primes`, `Papers.arxiv_2106_03550.primes_infinite`,
  `Papers.arxiv_2106_03550.exists_prime_gt`: infinitude of primes via Schur's lemma and Fermat's
  infinite descent.
- `Papers.arxiv_2106_03550.finite_primes_equiv_not`: concluding observation on arithmetic
  inconsistency under a finite-primes assumption.
- `Papers.arxiv_2106_03550.prodPow_two_three_48`,
  `Papers.arxiv_2106_03550.prodPow_two_four_32_alt₁`,
  `Papers.arxiv_2106_03550.prodPow_two_four_32_alt₂`,
  `Papers.arxiv_2106_03550.card_mantissaFinset_two_three_le`: concrete non-vacuity and
  non-uniqueness sanity witnesses.

## Source correspondence

Corresponds to `main.tex`, Section
*If the primes were finite in number* and concluding remark (lines 120–153):
- Prime-power and mantissa decomposition $m = u(m)^4 M(m)$ (lines 124–134):
  `Papers.arxiv_2106_03550.prodPow`,
  `Papers.arxiv_2106_03550.exists_prodPow_eq_of_prime_dvd_mem`,
  `Papers.arxiv_2106_03550.exists_prodPow_eq_of_forall_prime_mem`,
  `Papers.arxiv_2106_03550.quarticPart`, `Papers.arxiv_2106_03550.mantissaPart`,
  `Papers.arxiv_2106_03550.quarticPart_pow_four_mul_mantissaPart`,
  `Papers.arxiv_2106_03550.exists_quartic_mantissa_decomp_of_prime_dvd_mem`,
  `Papers.arxiv_2106_03550.mantissaFinset`,
  `Papers.arxiv_2106_03550.card_mantissaFinset_le`.
- Fermat's infinite descent on $z^4 - y^4 = x^2$ (line 145):
  `Papers.arxiv_2106_03550.not_pow_four_sub_pow_four_eq_sq_int`,
  `Papers.arxiv_2106_03550.not_pow_four_sub_pow_four_eq_sq_nat`.
- Infinitude of primes (lines 139–145): `Papers.arxiv_2106_03550.false_of_finite_prime_family`,
  `Papers.arxiv_2106_03550.false_of_finite_primes`, `Papers.arxiv_2106_03550.primes_infinite`,
  `Papers.arxiv_2106_03550.exists_prime_gt`.
- Concluding `\lopar` remark (lines 151–153):
  `Papers.arxiv_2106_03550.finite_primes_equiv_not`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03550

open scoped BigOperators

/-! ### 1. Prime-Power Products, Quartic Part, and Mantissa -/

section Mantissa

/-- Product of powers `∏ i : Fin k, p i ^ e i` for a base family `p : Fin k → ℕ` and exponent
tuple `e : Fin k → ℕ`. -/
def prodPow {k : ℕ} (p e : Fin k → ℕ) : ℕ :=
  ∏ i : Fin k, p i ^ e i

/-- Definitional formula for `Papers.arxiv_2106_03550.prodPow`. -/
theorem prodPow_def {k : ℕ} (p e : Fin k → ℕ) :
    prodPow p e = ∏ i : Fin k, p i ^ e i := by rfl

/-- Zero exponents produce `1`. -/
@[simp] theorem prodPow_zero {k : ℕ} (p : Fin k → ℕ) : prodPow p 0 = 1 := by
  simp [prodPow_def]

/-- If every base `p i` is positive, then `prodPow p e` is positive. -/
theorem prodPow_pos {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, 0 < p i) (e : Fin k → ℕ) :
    0 < prodPow p e := by
  rw [prodPow_def]
  exact Finset.prod_pos fun i _ ↦ pow_pos (hp i) (e i)

/-- Incrementing exponent `i` multiplies `prodPow p e` by `p i`. -/
theorem prodPow_update_succ {k : ℕ} (p e : Fin k → ℕ) (i : Fin k) :
    prodPow p (Function.update e i (e i + 1)) = p i * prodPow p e := by
  classical
  have h1 : ∏ j ∈ Finset.univ.erase i, p j ^ (Function.update e i (e i + 1)) j =
      ∏ j ∈ Finset.univ.erase i, p j ^ e j := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [prodPow_def, prodPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, h1,
    pow_succ', mul_assoc]

/-- Non-vacuous `P`-smooth prime-power representation: every positive integer `m > 0` whose prime
divisors all occur among `p : Fin k → ℕ` admits an exponent tuple `e : Fin k → ℕ` with
`prodPow p e = m`. Proved elementarily by strong induction on `m` without uniqueness of prime
factorization. -/
theorem exists_prodPow_eq_of_prime_dvd_mem {k : ℕ} (p : Fin k → ℕ) {m : ℕ} (hm : 0 < m)
    (hdvd : ∀ q : ℕ, q.Prime → q ∣ m → ∃ i : Fin k, p i = q) :
    ∃ e : Fin k → ℕ, prodPow p e = m := by
  revert hm hdvd
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hdvd
    rcases Nat.eq_or_lt_of_le hm with rfl | hm1
    · exact ⟨0, prodPow_zero p⟩
    · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hm1)
      obtain ⟨i, hpi⟩ := hdvd q hq hqm
      have hm_div_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hqm) hq.pos
      have hm_div_lt : m / q < m := Nat.div_lt_self hm hq.one_lt
      have hdvd_div : ∀ r : ℕ, r.Prime → r ∣ m / q → ∃ j : Fin k, p j = r :=
        fun r hr hrm ↦ hdvd r hr (dvd_trans hrm (Nat.div_dvd_of_dvd hqm))
      obtain ⟨e', he'⟩ := ih (m / q) hm_div_lt hm_div_pos hdvd_div
      refine ⟨Function.update e' i (e' i + 1), ?_⟩
      rw [prodPow_update_succ, hpi, he', Nat.mul_div_cancel' hqm]

/-- Existence of a prime-power representation `m = ∏ i, p i ^ e i` for every positive integer
`m > 0`, whenever every prime occurs among `p : Fin k → ℕ`. Deduced directly from
`Papers.arxiv_2106_03550.exists_prodPow_eq_of_prime_dvd_mem`. -/
theorem exists_prodPow_eq_of_forall_prime_mem {k : ℕ} (p : Fin k → ℕ)
    (hall : ∀ q : ℕ, q.Prime → ∃ i : Fin k, p i = q) :
    ∀ m : ℕ, 0 < m → ∃ e : Fin k → ℕ, prodPow p e = m :=
  fun _ hm ↦ exists_prodPow_eq_of_prime_dvd_mem p hm fun q hq _ ↦ hall q hq

/-- The quartic factor `u(m) = ∏ i, p i ^ (e i / 4)` associated to an exponent tuple `e`. -/
def quarticPart {k : ℕ} (p e : Fin k → ℕ) : ℕ :=
  prodPow p (fun i ↦ e i / 4)

/-- Definitional formula for `Papers.arxiv_2106_03550.quarticPart`. -/
theorem quarticPart_def {k : ℕ} (p e : Fin k → ℕ) :
    quarticPart p e = prodPow p (fun i ↦ e i / 4) := by rfl

/-- Positivity of `Papers.arxiv_2106_03550.quarticPart` when all bases `p i` are positive. -/
theorem quarticPart_pos {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, 0 < p i) (e : Fin k → ℕ) :
    0 < quarticPart p e := by
  rw [quarticPart_def]
  exact prodPow_pos hp _

/-- The mantissa `M(m) = ∏ i, p i ^ (e i % 4)` associated to an exponent tuple `e`. -/
def mantissaPart {k : ℕ} (p e : Fin k → ℕ) : ℕ :=
  prodPow p (fun i ↦ e i % 4)

/-- Definitional formula for `Papers.arxiv_2106_03550.mantissaPart`. -/
theorem mantissaPart_def {k : ℕ} (p e : Fin k → ℕ) :
    mantissaPart p e = prodPow p (fun i ↦ e i % 4) := by rfl

/-- Positivity of `Papers.arxiv_2106_03550.mantissaPart` when all bases `p i` are positive. -/
theorem mantissaPart_pos {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, 0 < p i) (e : Fin k → ℕ) :
    0 < mantissaPart p e := by
  rw [mantissaPart_def]
  exact prodPow_pos hp _

/-- Fundamental identity `u(m)^4 * M(m) = m` for any prime-power product `prodPow p e`. -/
theorem quarticPart_pow_four_mul_mantissaPart {k : ℕ} (p e : Fin k → ℕ) :
    (quarticPart p e) ^ 4 * mantissaPart p e = prodPow p e := by
  rw [quarticPart_def, mantissaPart_def, prodPow_def, prodPow_def, prodPow_def,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← pow_add, mul_comm (e i / 4) 4, Nat.div_add_mod]

/-- Non-vacuous quartic-mantissa decomposition for `P`-smooth positive integers: if every prime
divisor of `m > 0` occurs among `p : Fin k → ℕ`, then `m` admits quotient and remainder exponent
tuples `q, r : Fin k → ℕ` with `r i < 4`, `prodPow p (fun i ↦ 4 * q i + r i) = m`, and
`(prodPow p q) ^ 4 * prodPow p r = m`. -/
theorem exists_quartic_mantissa_decomp_of_prime_dvd_mem {k : ℕ} (p : Fin k → ℕ)
    {m : ℕ} (hm : 0 < m) (hdvd : ∀ q : ℕ, q.Prime → q ∣ m → ∃ i : Fin k, p i = q) :
    ∃ q r : Fin k → ℕ, (∀ i, r i < 4) ∧
      prodPow p (fun i ↦ 4 * q i + r i) = m ∧
      (prodPow p q) ^ 4 * prodPow p r = m := by
  obtain ⟨e, he⟩ := exists_prodPow_eq_of_prime_dvd_mem p hm hdvd
  refine ⟨fun i ↦ e i / 4, fun i ↦ e i % 4, fun i ↦ Nat.mod_lt (e i) (by decide), ?_, ?_⟩
  · have hfun : (fun i ↦ 4 * (e i / 4) + e i % 4) = e :=
      funext fun i ↦ Nat.div_add_mod (e i) 4
    rw [hfun, he]
  · rw [← quarticPart_def p e, ← mantissaPart_def p e,
      quarticPart_pow_four_mul_mantissaPart p e, he]

/-- The finite set of all mantissas realizable from remainder tuples `Fin k → Fin 4`. -/
def mantissaFinset {k : ℕ} (p : Fin k → ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin k → Fin 4)).image (fun r ↦ prodPow p (fun i ↦ (r i).1))

/-- Definitional formula for `Papers.arxiv_2106_03550.mantissaFinset`. -/
theorem mantissaFinset_def {k : ℕ} (p : Fin k → ℕ) :
    mantissaFinset p =
      (Finset.univ : Finset (Fin k → Fin 4)).image (fun r ↦ prodPow p (fun i ↦ (r i).1)) := by rfl

/-- There are at most `4 ^ k` distinct mantissas over `k` bases. -/
theorem card_mantissaFinset_le {k : ℕ} (p : Fin k → ℕ) :
    (mantissaFinset p).card ≤ 4 ^ k := by
  calc
    (mantissaFinset p).card ≤ (Finset.univ : Finset (Fin k → Fin 4)).card :=
      Finset.card_image_le
    _ = Fintype.card (Fin k → Fin 4) := Finset.card_univ
    _ = 4 ^ k := by simp

/-- Every `mantissaPart p e` belongs to `mantissaFinset p`. -/
theorem mantissaPart_mem_mantissaFinset {k : ℕ} (p e : Fin k → ℕ) :
    mantissaPart p e ∈ mantissaFinset p := by
  rw [mantissaFinset_def, mantissaPart_def, Finset.mem_image]
  exact ⟨fun i ↦ ⟨e i % 4, Nat.mod_lt (e i) (by decide)⟩, Finset.mem_univ _, rfl⟩

end Mantissa

/-! ### 2. Fermat's Infinite Descent for `z^4 - y^4 = x^2` -/

section InfiniteDescent

/-- **Fermat's infinite descent** (`main.tex`, line 145): there are
no positive integers `x, y, z : ℕ+` satisfying `(z : ℤ)^4 - (y : ℤ)^4 = (x : ℤ)^2`. -/
theorem not_pow_four_sub_pow_four_eq_sq_int (x y z : ℕ+) :
    (z : ℤ) ^ 4 - (y : ℤ) ^ 4 ≠ (x : ℤ) ^ 2 :=
  Int.not_pow_four_sub_pow_four_eq_sq (by exact_mod_cast z.pos.ne')
    (by exact_mod_cast y.pos.ne') (by exact_mod_cast x.pos.ne')

/-- Natural-number version of Fermat's infinite descent: there are no positive integers
`x, y, z : ℕ+` satisfying `(z : ℕ)^4 - (y : ℕ)^4 = (x : ℕ)^2`. -/
theorem not_pow_four_sub_pow_four_eq_sq_nat (x y z : ℕ+) :
    (z : ℕ) ^ 4 - (y : ℕ) ^ 4 ≠ (x : ℕ) ^ 2 := by
  intro h
  have hx_pos : 0 < (x : ℕ) ^ 2 := pow_pos x.pos 2
  have hle : (y : ℕ) ^ 4 ≤ (z : ℕ) ^ 4 := by
    by_contra hlt
    have hzero : (z : ℕ) ^ 4 - (y : ℕ) ^ 4 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hlt)
    omega
  have hint : (z : ℤ) ^ 4 - (y : ℤ) ^ 4 = (x : ℤ) ^ 2 := by
    have hcast : (((z : ℕ) ^ 4 - (y : ℕ) ^ 4 : ℕ) : ℤ) = (((x : ℕ) ^ 2 : ℕ) : ℤ) :=
      congrArg Nat.cast h
    rwa [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at hcast
  exact not_pow_four_sub_pow_four_eq_sq_int x y z hint

/-- Quartic Fermat obstruction on `ℕ+`: `a^4 + b^4 ≠ c^4` for all positive integers `a, b, c`,
derived via `(c : ℤ)^4 - (b : ℤ)^4 = ((a^2 : ℕ+) : ℤ)^2`. -/
theorem pow_four_add_pow_four_ne_pow_four_pnat (a b c : ℕ+) :
    (a : ℕ) ^ 4 + (b : ℕ) ^ 4 ≠ (c : ℕ) ^ 4 := by
  intro h
  have hsub : (c : ℤ) ^ 4 - (b : ℤ) ^ 4 = ((a * a : ℕ+) : ℤ) ^ 2 := by
    have hcast : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (c : ℤ) ^ 4 := by exact_mod_cast h
    push_cast
    linear_combination -hcast
  exact not_pow_four_sub_pow_four_eq_sq_int (a * a) b c hsub

end InfiniteDescent

/-! ### 3. Infinitude of Primes via Schur's Lemma -/

section MainTheorem

/-- Contradiction from a finite list `p : Fin k → ℕ` of positive integers containing every prime,
following Haddad's mantissa pigeonhole + Schur's lemma + Fermat descent proof. -/
theorem false_of_finite_prime_family {k : ℕ} (p : Fin k → ℕ) (hpos : ∀ i, 0 < p i)
    (hall : ∀ q : ℕ, q.Prime → ∃ i : Fin k, p i = q) : False := by
  classical
  have hex : ∀ m : ℕ+, ∃ e : Fin k → ℕ, prodPow p e = m :=
    fun m ↦ exists_prodPow_eq_of_forall_prime_mem p hall m.1 m.pos
  let exps : ℕ+ → Fin k → ℕ := fun m ↦ Classical.choose (hex m)
  have hexps : ∀ m : ℕ+, prodPow p (exps m) = m := fun m ↦ Classical.choose_spec (hex m)
  let u : ℕ+ → ℕ+ := fun m ↦ ⟨quarticPart p (exps m), quarticPart_pos hpos (exps m)⟩
  let M : ℕ+ → ℕ+ := fun m ↦ ⟨mantissaPart p (exps m), mantissaPart_pos hpos (exps m)⟩
  have hdecomp : ∀ m : ℕ+, (u m : ℕ) ^ 4 * (M m : ℕ) = (m : ℕ) := fun m ↦
    (quarticPart_pow_four_mul_mantissaPart p (exps m)).trans (hexps m)
  let pigeonhole : ℕ+ → {d : ℕ // d ∈ mantissaFinset p} := fun m ↦
    ⟨(M m : ℕ), mantissaPart_mem_mantissaFinset p (exps m)⟩
  obtain ⟨_, a, b, c, _, _, habc, hpa, hpb, hpc⟩ := schurLemma pigeonhole
  let d : ℕ+ := M a
  have hMa : (M a : ℕ) = (d : ℕ) := rfl
  have hMb : (M b : ℕ) = (d : ℕ) :=
    congrArg (fun x : {x : ℕ // x ∈ mantissaFinset p} ↦ x.1) (hpb.trans hpa.symm)
  have hMc : (M c : ℕ) = (d : ℕ) :=
    congrArg (fun x : {x : ℕ // x ∈ mantissaFinset p} ↦ x.1) (hpc.trans hpa.symm)
  have hsum_nat : (a : ℕ) + (b : ℕ) = (c : ℕ) := congrArg PNat.val habc
  have hmul_d : ((u a : ℕ) ^ 4 + (u b : ℕ) ^ 4) * (d : ℕ) = (u c : ℕ) ^ 4 * (d : ℕ) := by
    calc
      ((u a : ℕ) ^ 4 + (u b : ℕ) ^ 4) * (d : ℕ)
          = (u a : ℕ) ^ 4 * (M a : ℕ) + (u b : ℕ) ^ 4 * (M b : ℕ) := by
            rw [add_mul, hMa, hMb]
      _ = (a : ℕ) + (b : ℕ) := by rw [hdecomp a, hdecomp b]
      _ = (c : ℕ) := hsum_nat
      _ = (u c : ℕ) ^ 4 * (M c : ℕ) := (hdecomp c).symm
      _ = (u c : ℕ) ^ 4 * (d : ℕ) := by rw [hMc]
  have hu_eq : (u a : ℕ) ^ 4 + (u b : ℕ) ^ 4 = (u c : ℕ) ^ 4 :=
    Nat.eq_of_mul_eq_mul_right d.pos hmul_d
  exact pow_four_add_pow_four_ne_pow_four_pnat (u a) (u b) (u c) hu_eq

/-- Assuming there are only finitely many prime numbers yields a contradiction via
`Papers.arxiv_2106_03550.false_of_finite_prime_family`. -/
theorem false_of_finite_primes (hfin : {p : ℕ | p.Prime}.Finite) : False := by
  let P : Finset ℕ := hfin.toFinset
  let iso := P.orderIsoOfFin rfl
  let p : Fin P.card → ℕ := fun i ↦ (iso i).1
  have hp_pos : ∀ i, 0 < p i := fun i ↦ by
    have hp_prime : (p i).Prime := by
      have hmem : p i ∈ P := (iso i).2
      simpa [P] using hmem
    exact hp_prime.pos
  have hall : ∀ q : ℕ, q.Prime → ∃ i : Fin P.card, p i = q := fun q hq ↦ by
    have hq_mem : q ∈ P := by simpa [P] using hq
    refine ⟨iso.symm ⟨q, hq_mem⟩, ?_⟩
    simp [p]
  exact false_of_finite_prime_family p hp_pos hall

/-- **Infinitude of primes** (`main.tex`, lines 139–145): the set
of prime natural numbers is infinite, proved by Schur's lemma, the quartic mantissa
decomposition, and Fermat's infinite descent for `z^4 - y^4 = x^2`. -/
theorem primes_infinite : {p : ℕ | p.Prime}.Infinite :=
  false_of_finite_primes

/-- For every natural number `n`, there exists a prime `p > n`, deduced from
`Papers.arxiv_2106_03550.primes_infinite`. -/
theorem exists_prime_gt (n : ℕ) : ∃ p : ℕ, n < p ∧ p.Prime := by
  by_contra hnone
  push Not at hnone
  have hsub : {p : ℕ | p.Prime} ⊆ (Finset.range (n + 1) : Set ℕ) := by
    intro p hp
    have hle : p ≤ n := by
      by_contra hlt
      exact absurd hp (hnone p (Nat.lt_of_not_ge hlt))
    simp [Nat.lt_succ_of_le hle]
  exact primes_infinite ((Finset.finite_toSet _).subset hsub)

/-- Concluding remark (`main.tex`, lines 151–153): assuming only
finitely many primes makes arithmetic inconsistent, so every proposition is equivalent to its
negation. -/
theorem finite_primes_equiv_not (hfin : {p : ℕ | p.Prime}.Finite) (P : Prop) : P ↔ ¬ P :=
  False.elim (false_of_finite_primes hfin)

end MainTheorem

/-! ### 4. Concrete Positive-Domain Sanity Witnesses -/

section Witnesses

/-- Concrete mantissa decomposition of `48 = 2^4 * 3^1` over bases `![2, 3]`:
`u(48) = 2` and `M(48) = 3`. -/
theorem prodPow_two_three_48 :
    prodPow ![2, 3] ![4, 1] = 48 ∧
      quarticPart ![2, 3] ![4, 1] = 2 ∧
      mantissaPart ![2, 3] ![4, 1] = 3 ∧
      (quarticPart ![2, 3] ![4, 1]) ^ 4 * mantissaPart ![2, 3] ![4, 1] = 48 := by
  rw [quarticPart_def, mantissaPart_def]
  simp [prodPow_def, Fin.prod_univ_two]

/-- First non-unique representation witness for `32` over redundant bases `![2, 4]`:
`2^5 * 4^0 = 32` gives `u = 2`, `M = 2`. -/
theorem prodPow_two_four_32_alt₁ :
    prodPow ![2, 4] ![5, 0] = 32 ∧
      quarticPart ![2, 4] ![5, 0] = 2 ∧
      mantissaPart ![2, 4] ![5, 0] = 2 := by
  rw [quarticPart_def, mantissaPart_def]
  simp [prodPow_def, Fin.prod_univ_two]

/-- Second non-unique representation witness for `32` over redundant bases `![2, 4]`:
`2^1 * 4^2 = 32` gives `u = 1`, `M = 32`, illustrating why fixing one exponent choice per `m`
requires no uniqueness of factorization. -/
theorem prodPow_two_four_32_alt₂ :
    prodPow ![2, 4] ![1, 2] = 32 ∧
      quarticPart ![2, 4] ![1, 2] = 1 ∧
      mantissaPart ![2, 4] ![1, 2] = 32 := by
  rw [quarticPart_def, mantissaPart_def]
  simp [prodPow_def, Fin.prod_univ_two]

/-- Concrete pigeonhole cardinality bound on two primes `![2, 3]`: at most `4^2 = 16`
mantissas. -/
theorem card_mantissaFinset_two_three_le :
    (mantissaFinset ![2, 3]).card ≤ 16 := by
  rw [mantissaFinset_def]
  calc
    ((Finset.univ : Finset (Fin 2 → Fin 4)).image
        (fun r ↦ prodPow ![2, 3] (fun i ↦ (r i).1))).card
        ≤ (Finset.univ : Finset (Fin 2 → Fin 4)).card := Finset.card_image_le
    _ = Fintype.card (Fin 2 → Fin 4) := Finset.card_univ
    _ = 16 := by decide

end Witnesses

end Papers.arxiv_2106_03550

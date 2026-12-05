module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Pérez Maletzki, "Ley de Reciprocidad
   Cuadr\'atica y aplicaciones", arXiv:2110.15389 (v1), https://arxiv.org/abs/2110.15389.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Papers.arxiv_2110_15389.QuadraticResidues

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Wilson's Theorem, Euler's Criterion, Gauss's Lemma, and Quadratic Reciprocity

Formalization of Section 2 (second part) of Mario Pérez Maletzki,
*Ley de Reciprocidad Cuadrática y aplicaciones* (`arXiv:2110.15389v1`):
the Legendre symbol, Wilson's theorem, Euler's criterion, the first supplementary law
for $(-1/p)$, Gauss's lemma, the second supplementary law for $(2/p)$, the Law of
Quadratic Reciprocity (both in Legendre-symbol product form and in Gauss's original
two-case congruence formulation), and the worked numerical examples from Section 2.

## Main declarations

* `Papers.«arxiv-2110.15389».legendreSym_eq_ite`: two-branch characterization of `legendreSym p n`
  for an odd prime $p$ and $n$ coprime to $p$.
* `Papers.«arxiv-2110.15389».wilson_theorem`: Wilson's primality criterion
  $p.\mathrm{Prime} \leftrightarrow (p - 1)! \equiv -1 \pmod p$ for $1 < p$.
* `Papers.«arxiv-2110.15389».euler_criterion`: Euler's congruence
  $a^{(p - 1)/2} \equiv \left(\frac{a}{p}\right) \pmod p$.
* `Papers.«arxiv-2110.15389».legendreSym_neg_one`: first supplementary law (`\label{-1 res}`).
* `Papers.«arxiv-2110.15389».gauss_lemma`: Gauss's lemma (`\label{lema-gauss}`).
* `Papers.«arxiv-2110.15389».legendreSym_two`: second supplementary law
  $\left(\frac{2}{p}\right) = (-1)^{(p^2 - 1)/8}$.
* `Papers.«arxiv-2110.15389».quadratic_reciprocity`: Law of Quadratic Reciprocity
  $\left(\frac{p}{q}\right)\left(\frac{q}{p}\right) = (-1)^{(p - 1)(q - 1)/4}$.
* `Papers.«arxiv-2110.15389».gauss_reciprocity_mod_four_eq_one` and
  `Papers.«arxiv-2110.15389».gauss_reciprocity_mod_four_eq_three`: Gauss's original
  formulation of quadratic reciprocity.

## Source correspondence

* Definition (Símbolo de Legendre), `main.tex:137-144`: `legendreSym_eq_ite`,
  `legendreSym_eq_one_iff`, `legendreSym_eq_neg_one_iff`
* Theorem (Teorema de Wilson), `main.tex:145-154`: `wilson_theorem`
* Theorem (Criterio de Euler), `main.tex:155-176`: `euler_criterion`,
  `euler_criterion_eq_one_iff`, `euler_criterion_eq_neg_one_iff`
* Remark on multiplicativity via Euler's criterion, `main.tex:178`: `euler_criterion_mul_remark`
* Corollary (`\label{-1 res}`), `main.tex:183-195`: `legendreSym_neg_one_of_mod_four_eq_one`,
  `legendreSym_neg_one_of_mod_four_eq_three`, `legendreSym_neg_one`
* Lemma (`\label{lema-gauss}`), `main.tex:196-212`: `gaussCount`, `gauss_lemma`
* Corollary, `main.tex:213-231`: `legendreSym_two`, `legendreSym_two_mod_eight`
* Examples, `main.tex:234-262`: `not_isSquare_two_mod_101`, `isSquare_two_mod_41`
* Examples, `main.tex:267-329`: `quadRes_911_919_example`,
  `quadRes_911_929_example`, `quadRes_919_929_example`
* Theorem (Ley de Reciprocidad Cuadrática), `main.tex:333-366`: `eisenstein_sum_formula`,
  `reciprocity_floor_sum_identity`, `quadratic_reciprocity`,
  `gauss_reciprocity_mod_four_eq_one`, `gauss_reciprocity_mod_four_eq_three`
* Examples, `main.tex:369-407`: `not_isSquare_19_mod_859`, `quadRes_877_881_example`
-/

public section

namespace Papers.arxiv_2110_15389

open Finset
open scoped Nat

private lemma odd_pred_div_two_eq {p : ℕ} (hp : Odd p) : (p - 1) / 2 = p / 2 := by
  obtain ⟨k, rfl⟩ := hp
  omega

private lemma odd_Icc_eq_Ico {p : ℕ} (hp : Odd p) :
    Icc 1 ((p - 1) / 2) = Ico 1 (p / 2).succ := by
  rw [odd_pred_div_two_eq hp]
  ext x
  simp only [mem_Icc, mem_Ico]
  omega

/-! ### Definition of the Legendre symbol -/

/-- Two-branch characterization of `legendreSym p n` for a prime $p$ and integer $n$
coprime to $p$: `legendreSym p n = 1` if $n$ is a quadratic residue modulo $p$ and `-1`
otherwise. -/
theorem legendreSym_eq_ite {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : (n : ZMod p) ≠ 0) :
    legendreSym p n = if IsSquare (n : ZMod p) then 1 else -1 := by
  split_ifs with h
  · exact (legendreSym.eq_one_iff p hn).mpr h
  · exact (legendreSym.eq_neg_one_iff p).mpr h

/-- For a prime $p$ and $n$ coprime to $p$, `legendreSym p n = 1` if and only if $n$ is
a square modulo $p$. -/
theorem legendreSym_eq_one_iff {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : (n : ZMod p) ≠ 0) :
    legendreSym p n = 1 ↔ IsSquare (n : ZMod p) :=
  legendreSym.eq_one_iff p hn

/-- For a prime $p$ and $n$ coprime to $p$, `legendreSym p n = -1` if and only if $n$ is
not a square modulo $p$. -/
theorem legendreSym_eq_neg_one_iff {p : ℕ} [Fact p.Prime] {n : ℤ} :
    legendreSym p n = -1 ↔ ¬IsSquare (n : ZMod p) :=
  legendreSym.eq_neg_one_iff p

/-! ### Wilson's theorem and Euler's criterion -/

/-- **Wilson's theorem**: an integer $p > 1$ is prime if and only if
$(p - 1)! \equiv -1 \pmod p$. -/
theorem wilson_theorem {p : ℕ} (hp : 1 < p) :
    p.Prime ↔ ((p - 1)! : ZMod p) = -1 :=
  Nat.prime_iff_fac_equiv_neg_one hp.ne'

/-- **Euler's criterion** (congruence form): for an odd prime $p$ and an integer $a$,
$a^{(p - 1)/2} \equiv \left(\frac{a}{p}\right) \pmod p$. -/
theorem euler_criterion {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ℤ) :
    ((a : ZMod p) ^ ((p - 1) / 2)) = (legendreSym p a : ZMod p) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  rw [odd_pred_div_two_eq hp_odd, legendreSym.eq_pow]

/-- **Euler's criterion** (residue branch): for an odd prime $p$ and $a$ coprime to $p$,
$a^{(p - 1)/2} \equiv 1 \pmod p$ if and only if $a$ is a quadratic residue modulo $p$. -/
theorem euler_criterion_eq_one_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    ((a : ZMod p) ^ ((p - 1) / 2)) = 1 ↔ IsSquare (a : ZMod p) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  rw [odd_pred_div_two_eq hp_odd, ← ZMod.euler_criterion p ha]

/-- **Euler's criterion** (nonresidue branch): for an odd prime $p$ and $a$ coprime to $p$,
$a^{(p - 1)/2} \equiv -1 \pmod p$ if and only if $a$ is not a quadratic residue
modulo $p$. -/
theorem euler_criterion_eq_neg_one_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    ((a : ZMod p) ^ ((p - 1) / 2)) = -1 ↔ ¬IsSquare (a : ZMod p) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  rw [euler_criterion hp a, legendreSym_eq_ite ha]
  split_ifs with h
  · simp [h, ZMod.ne_neg_self hp_odd one_ne_zero]
  · simp [h]

/-- Remark following Euler's criterion (`main.tex:178`): re-deriving multiplicativity of
quadratic residuosity from $(ab)^{(p-1)/2} = a^{(p-1)/2} b^{(p-1)/2}$. -/
theorem euler_criterion_mul_remark {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b : ℤ}
    (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) :
    IsSquare ((a * b : ℤ) : ZMod p) ↔
      ((((a : ZMod p) ^ ((p - 1) / 2)) = 1 ∧ ((b : ZMod p) ^ ((p - 1) / 2)) = 1) ∨
       (((a : ZMod p) ^ ((p - 1) / 2)) = -1 ∧ ((b : ZMod p) ^ ((p - 1) / 2)) = -1)) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hne1 : (1 : ZMod p) ≠ -1 := ZMod.ne_neg_self hp_odd one_ne_zero
  rw [isSquare_mul_iff_of_prime ha hb, ← euler_criterion_eq_one_iff hp ha,
    ← euler_criterion_eq_one_iff hp hb, odd_pred_div_two_eq hp_odd]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p ha with ha1 | ham1 <;>
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hb with hb1 | hbm1
  · simp [ha1, hb1]
  · simp [ha1, hbm1, hne1]
  · simp [ham1, hb1, hne1]
  · simp [ham1, hbm1, hne1.symm]

/-! ### First supplementary law: $\left(\frac{-1}{p}\right)$ -/

/-- First supplementary law (`\label{-1 res}`), case $p \equiv 1 \pmod 4$:
$\left(\frac{-1}{p}\right) = 1$. -/
theorem legendreSym_neg_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (h1 : p % 4 = 1) :
    legendreSym p (-1) = 1 := by
  have hp2 : p ≠ 2 := by omega
  have h_even : Even ((p - 1) / 2) := Nat.even_iff.mpr (by omega)
  have h_pow : ((-1 : ZMod p) ^ ((p - 1) / 2)) = 1 := h_even.neg_one_pow
  have heul := euler_criterion hp2 (-1)
  rw [Int.cast_neg, Int.cast_one] at heul
  rw [heul] at h_pow
  rcases legendreSym.eq_one_or_neg_one p (by simp : ((-1 : ℤ) : ZMod p) ≠ 0) with h | h
  · exact h
  · exfalso
    rw [h, Int.cast_neg, Int.cast_one] at h_pow
    exact ZMod.ne_neg_self ((Fact.out : p.Prime).odd_of_ne_two hp2) one_ne_zero h_pow.symm

/-- First supplementary law (`\label{-1 res}`), case $p \equiv 3 \pmod 4$:
$\left(\frac{-1}{p}\right) = -1$. -/
theorem legendreSym_neg_one_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (h3 : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h_odd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have h_pow : ((-1 : ZMod p) ^ ((p - 1) / 2)) = -1 := h_odd.neg_one_pow
  have heul := euler_criterion hp2 (-1)
  rw [Int.cast_neg, Int.cast_one] at heul
  rw [heul] at h_pow
  rcases legendreSym.eq_one_or_neg_one p (by simp : ((-1 : ℤ) : ZMod p) ≠ 0) with h | h
  · exfalso
    rw [h, Int.cast_one] at h_pow
    exact ZMod.ne_neg_self ((Fact.out : p.Prime).odd_of_ne_two hp2) one_ne_zero h_pow
  · exact h

/-- Combined first supplementary law (`\label{-1 res}`) for any odd prime $p$. -/
theorem legendreSym_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = if p % 4 = 1 then 1 else -1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, rfl⟩ := hp_odd; omega
  split_ifs with h1
  · exact legendreSym_neg_one_of_mod_four_eq_one h1
  · rcases hmod with h | h3
    · exact absurd h h1
    · exact legendreSym_neg_one_of_mod_four_eq_three h3

/-! ### Gauss's lemma and second supplementary law: $\left(\frac{2}{p}\right)$ -/

/-- The count $k$ in Gauss's lemma (`\label{lema-gauss}`): the number of elements $j \in
\{1, \dots, (p - 1)/2\}$ whose least nonnegative residue $(j \cdot n) \bmod p$ exceeds
$p / 2$. -/
def gaussCount (p : ℕ) (n : ℤ) : ℕ :=
  ((Icc 1 ((p - 1) / 2)).filter (fun j : ℕ ↦ p / 2 < ((n : ZMod p) * (j : ZMod p)).val)).card

/-- **Gauss's lemma** (`\label{lema-gauss}`): for an odd prime $p$ and an integer $n$
coprime to $p$, $\left(\frac{n}{p}\right) = (-1)^k$ where $k = \mathrm{gaussCount}\ p\ n$. -/
theorem gauss_lemma {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {n : ℤ} (hn : (n : ZMod p) ≠ 0) :
    legendreSym p n = (-1 : ℤ) ^ gaussCount p n := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  rw [ZMod.gauss_lemma hp hn, gaussCount, odd_Icc_eq_Ico hp_odd]

/-- **Second supplementary law** (case split modulo $8$): for an odd prime $p$,
$\left(\frac{2}{p}\right) = 1$ if $p \equiv 1, 7 \pmod 8$ and $-1$ if
$p \equiv 3, 5 \pmod 8$. -/
theorem legendreSym_two_mod_eight {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_ofNat]
    exact ZMod.prime_ne_zero p 2 hp
  rw [legendreSym_eq_ite h2]
  have h2cast : ((2 : ℤ) : ZMod p) = (2 : ZMod p) := Int.cast_ofNat 2
  rw [h2cast]
  have h2_iff := ZMod.exists_sq_eq_two_iff (p := p) hp
  by_cases hmod : p % 8 = 1 ∨ p % 8 = 7
  · simp [hmod, h2_iff.mpr hmod]
  · simp [hmod, mt h2_iff.mp hmod]

/-- **Second supplementary law**: for an odd prime $p$,
$\left(\frac{2}{p}\right) = (-1)^{(p^2 - 1)/8}$. -/
theorem legendreSym_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  obtain ⟨m, rfl⟩ := hp_odd
  have h_id : ((2 * m + 1) ^ 2 - 1) / 8 = m * (m + 1) / 2 := by
    have hsq : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  rw [legendreSym_two_mod_eight hp, h_id]
  have hm_mod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm_mod with h0 | h1 | h2 | h3
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    have hev : Even (4 * k * (4 * k + 1) / 2) := ⟨k * (4 * k + 1), by
      have hmul : 4 * k * (4 * k + 1) = 2 * (2 * (k * (4 * k + 1))) := by ring
      omega⟩
    split_ifs with hcond
    · exact hev.neg_one_pow.symm
    · exfalso; apply hcond; left; omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
    have hodd' : Odd ((4 * k + 1) * (4 * k + 1 + 1) / 2) := ⟨k * (4 * k + 3), by
      have hmul : (4 * k + 1) * (4 * k + 1 + 1) = 2 * (2 * (k * (4 * k + 3)) + 1) := by ring
      omega⟩
    split_ifs with hcond
    · exfalso; omega
    · exact hodd'.neg_one_pow.symm
  · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
    have hodd' : Odd ((4 * k + 2) * (4 * k + 2 + 1) / 2) := ⟨k * (4 * k + 5) + 1, by
      have hmul : (4 * k + 2) * (4 * k + 2 + 1) = 2 * (2 * (k * (4 * k + 5) + 1) + 1) := by ring
      omega⟩
    split_ifs with hcond
    · exfalso; omega
    · exact hodd'.neg_one_pow.symm
  · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 3 := ⟨m / 4, by omega⟩
    have hev : Even ((4 * k + 3) * (4 * k + 3 + 1) / 2) := ⟨(k + 1) * (4 * k + 3), by
      have hmul : (4 * k + 3) * (4 * k + 3 + 1) = 2 * (2 * ((k + 1) * (4 * k + 3))) := by ring
      omega⟩
    split_ifs with hcond
    · exact hev.neg_one_pow.symm
    · exfalso; apply hcond; right; omega

/-! ### Law of Quadratic Reciprocity and Gauss's original formulation -/

/-- Eisenstein's floor-sum formula used in the proof of Quadratic Reciprocity
(`main.tex:339`): for an odd prime $p$ and an odd natural number $n$ coprime to $p$,
$\left(\frac{n}{p}\right) = (-1)^{\sum_{j=1}^{(p-1)/2} \lfloor j n / p \rfloor}$. -/
theorem eisenstein_sum_formula {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {n : ℕ}
    (hn_odd : Odd n) (hn0 : (n : ZMod p) ≠ 0) :
    legendreSym p n = (-1 : ℤ) ^ (∑ j ∈ Icc 1 ((p - 1) / 2), j * n / p) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  rw [odd_Icc_eq_Ico hp_odd]
  exact ZMod.eisenstein_lemma hp (Nat.odd_iff.mp hn_odd) hn0

/-- Lattice-sum identity used in the proof of Quadratic Reciprocity (`main.tex:347`):
for distinct odd primes $p$ and $q$,
$\sum_{j=1}^{(p-1)/2} \lfloor jq / p \rfloor + \sum_{j=1}^{(q-1)/2} \lfloor jp / q \rfloor
= \frac{(p - 1)(q - 1)}{4}$. -/
theorem reciprocity_floor_sum_identity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    (∑ j ∈ Icc 1 ((p - 1) / 2), j * q / p) + (∑ j ∈ Icc 1 ((q - 1) / 2), j * p / q) =
      (p - 1) * (q - 1) / 4 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hq_odd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq
  rw [odd_Icc_eq_Ico hp_odd, odd_Icc_eq_Ico hq_odd,
    ZMod.sum_mul_div_add_sum_mul_div_eq_mul p q (ZMod.prime_ne_zero p q hpq),
    ← odd_pred_div_two_eq hp_odd, ← odd_pred_div_two_eq hq_odd]
  obtain ⟨a, rfl⟩ := hp_odd
  obtain ⟨b, rfl⟩ := hq_odd
  have ha0 : 2 * a + 1 - 1 = 2 * a := by omega
  have hb0 : 2 * b + 1 - 1 = 2 * b := by omega
  rw [ha0, hb0]
  have ha2 : 2 * a / 2 = a := by omega
  have hb2 : 2 * b / 2 = b := by omega
  have hab4 : 2 * a * (2 * b) / 4 = a * b := by
    have hmul : 2 * a * (2 * b) = (a * b) * 4 := by ring
    omega
  rw [ha2, hb2, hab4]

/-- **Law of Quadratic Reciprocity**: if $p$ and $q$ are distinct odd primes, then
$\left(\frac{p}{q}\right)\left(\frac{q}{p}\right) = (-1)^{(p - 1)(q - 1)/4}$. -/
theorem quadratic_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hq_odd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq
  rw [legendreSym.quadratic_reciprocity hp hq hpq,
    ← odd_pred_div_two_eq hp_odd, ← odd_pred_div_two_eq hq_odd]
  obtain ⟨a, rfl⟩ := hp_odd
  obtain ⟨b, rfl⟩ := hq_odd
  have ha0 : 2 * a + 1 - 1 = 2 * a := by omega
  have hb0 : 2 * b + 1 - 1 = 2 * b := by omega
  rw [ha0, hb0]
  have ha2 : 2 * a / 2 = a := by omega
  have hb2 : 2 * b / 2 = b := by omega
  have hab4 : 2 * a * (2 * b) / 4 = a * b := by
    have hmul : 2 * a * (2 * b) = (a * b) * 4 := by ring
    omega
  rw [ha2, hb2, hab4]

/-- Gauss's original formulation of Quadratic Reciprocity, Case 1 (`main.tex:363`):
if $p$ and $q$ are distinct odd primes with $p \equiv 1 \pmod 4$, then $q$ is a quadratic
residue modulo $p$ if and only if $p$ is a quadratic residue modulo $q$. -/
theorem gauss_reciprocity_mod_four_eq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp1 : p % 4 = 1) (hq : q ≠ 2) (_hpq : p ≠ q) :
    IsSquare (q : ZMod p) ↔ IsSquare (p : ZMod q) :=
  ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp1 hq

/-- Gauss's original formulation of Quadratic Reciprocity, Case 2 (`main.tex:364`):
if $p$ and $q$ are distinct odd primes with $p \equiv 3 \pmod 4$, then $q$ is a quadratic
residue modulo $p$ if and only if $-p$ is a quadratic residue modulo $q$. -/
theorem gauss_reciprocity_mod_four_eq_three {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : p % 4 = 3) (hq : q ≠ 2) (hpq : p ≠ q) :
    IsSquare (q : ZMod p) ↔ IsSquare ((-p : ℤ) : ZMod q) := by
  have hp2 : p ≠ 2 := by omega
  have hpq0 : ((p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast]
    exact ZMod.prime_ne_zero q p hpq.symm
  have hnegpq0 : ((-p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_neg]
    exact neg_ne_zero.mpr hpq0
  rw [← legendreSym.eq_one_iff' p (ZMod.prime_ne_zero p q hpq),
    ← legendreSym.eq_one_iff q hnegpq0]
  have h_sym : legendreSym p (q : ℤ) = legendreSym q (-p) := by
    have hqr := quadratic_reciprocity hp2 hq hpq
    have hq_odd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq
    have h_exp : (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) = (-1 : ℤ) ^ ((q - 1) / 2) := by
      obtain ⟨b, rfl⟩ := hq_odd
      have h_div : (p - 1) * (2 * b + 1 - 1) / 4 = ((p - 1) / 2) * b := by
        obtain ⟨a, ha⟩ : ∃ a, p = 4 * a + 3 := ⟨p / 4, by omega⟩
        have hp2' : (p - 1) / 2 = 2 * a + 1 := by omega
        have hp1' : p - 1 = 2 * (2 * a + 1) := by omega
        have hb1' : 2 * b + 1 - 1 = 2 * b := by omega
        rw [hp2', hp1', hb1']
        have hmul : 2 * (2 * a + 1) * (2 * b) = ((2 * a + 1) * b) * 4 := by ring
        omega
      have h_b : (2 * b + 1 - 1) / 2 = b := by omega
      rw [h_div, h_b, pow_mul, (Nat.odd_iff.mpr (by omega : (p - 1) / 2 % 2 = 1)).neg_one_pow]
    have h_neg1 : legendreSym q (-1) = (-1 : ℤ) ^ ((q - 1) / 2) := by
      obtain ⟨b, rfl⟩ := hq_odd
      have h_b : (2 * b + 1 - 1) / 2 = b := by omega
      rw [h_b, legendreSym_neg_one hq]
      split_ifs with hq1
      · have hev : Even b := Nat.even_iff.mpr (by omega)
        exact hev.neg_one_pow.symm
      · have hodd' : Odd b := Nat.odd_iff.mpr (by omega)
        exact hodd'.neg_one_pow.symm
    have h_mul : legendreSym q (-p) = legendreSym q (-1) * legendreSym q p := by
      rw [neg_eq_neg_one_mul, legendreSym.mul]
    have hsq1 : legendreSym q p ^ 2 = 1 := legendreSym.sq_one q hpq0
    calc
      legendreSym p (q : ℤ) = (legendreSym q p * legendreSym q p) * legendreSym p q := by
        rw [← sq, hsq1, one_mul]
      _ = legendreSym q p * (legendreSym q p * legendreSym p q) := by ring
      _ = legendreSym q p * (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) := by rw [hqr]
      _ = legendreSym q (-1) * legendreSym q p := by rw [h_exp, h_neg1, mul_comm]
      _ = legendreSym q (-p) := h_mul.symm
  rw [h_sym]

/-! ### Worked numerical examples from Section 2 -/

/-- Example (`main.tex:241-246`): $2$ is not a quadratic residue modulo the prime $101$. -/
theorem not_isSquare_two_mod_101 : ¬IsSquare (2 : ZMod 101) := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have h2 : ((2 : ℤ) : ZMod 101) = (2 : ZMod 101) := rfl
  rw [← h2, ← legendreSym.eq_neg_one_iff 101, legendreSym_two (by decide)]
  norm_num

/-- Example (`main.tex:253-258`): $2$ is a quadratic residue modulo the prime $41$. -/
theorem isSquare_two_mod_41 : IsSquare (2 : ZMod 41) := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have h2 : ((2 : ℤ) : ZMod 41) = (2 : ZMod 41) := rfl
  have h2_ne : ((2 : ℤ) : ZMod 41) ≠ 0 := by
    rw [Int.cast_ofNat]
    exact ZMod.prime_ne_zero 41 2 (by decide)
  rw [← h2, ← legendreSym.eq_one_iff 41 h2_ne, legendreSym_two (by decide)]
  norm_num

/-- Example (`main.tex:291-299`): $911$ is not a quadratic residue modulo $919$, while
$919$ is a quadratic residue modulo $911$. -/
theorem quadRes_911_919_example :
    ¬IsSquare (911 : ZMod 919) ∧ IsSquare (919 : ZMod 911) := by
  have : Fact (Nat.Prime 911) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 919) := ⟨by norm_num⟩
  have h2_ne : ((2 : ℤ) : ZMod 911) ≠ 0 := by
    rw [Int.cast_ofNat]
    exact ZMod.prime_ne_zero 911 2 (by decide)
  have h_mod : legendreSym 911 919 = 1 := by
    rw [legendreSym.mod 911 919]
    have h8 : (919 : ℤ) % (911 : ℕ) = 2 ^ 2 * 2 := by norm_num
    rw [h8, legendreSym.mul, legendreSym.sq_one' 911 h2_ne, one_mul, legendreSym_two (by decide)]
    norm_num
  have h_qr := quadratic_reciprocity (p := 911) (q := 919) (by decide) (by decide) (by decide)
  have h911 : ((911 : ℕ) : ℤ) = 911 := rfl
  have h919 : ((919 : ℕ) : ℤ) = 919 := rfl
  rw [h911, h919, h_mod, mul_one] at h_qr
  norm_num at h_qr
  have h911_cast : ((911 : ℕ) : ZMod 919) = (911 : ZMod 919) := rfl
  have h919_cast : ((919 : ℕ) : ZMod 911) = (919 : ZMod 911) := rfl
  rw [← h911_cast, ← h919_cast]
  exact ⟨(legendreSym.eq_neg_one_iff' 919).mp h_qr,
    (legendreSym.eq_one_iff' 911 (ZMod.prime_ne_zero 911 919 (by decide))).mp h_mod⟩

/-- Example (`main.tex:304-313`): $929$ is a quadratic residue modulo $911$, and $911$ is
a quadratic residue modulo $929$. -/
theorem quadRes_911_929_example :
    IsSquare (929 : ZMod 911) ∧ IsSquare (911 : ZMod 929) := by
  have : Fact (Nat.Prime 911) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 929) := ⟨by norm_num⟩
  have h3_ne : ((3 : ℤ) : ZMod 911) ≠ 0 := by
    rw [Int.cast_ofNat]
    exact ZMod.prime_ne_zero 911 3 (by decide)
  have h1 : legendreSym 911 929 = 1 := by
    rw [legendreSym.mod 911 929]
    have h18 : (929 : ℤ) % (911 : ℕ) = 3 ^ 2 * 2 := by norm_num
    rw [h18, legendreSym.mul, legendreSym.sq_one' 911 h3_ne, one_mul, legendreSym_two (by decide)]
    norm_num
  have h_qr := quadratic_reciprocity (p := 911) (q := 929) (by decide) (by decide) (by decide)
  have h911 : ((911 : ℕ) : ℤ) = 911 := rfl
  have h929 : ((929 : ℕ) : ℤ) = 929 := rfl
  rw [h911, h929, h1] at h_qr
  norm_num at h_qr
  have h929_cast : ((929 : ℕ) : ZMod 911) = (929 : ZMod 911) := rfl
  have h911_cast : ((911 : ℕ) : ZMod 929) = (911 : ZMod 929) := rfl
  rw [← h929_cast, ← h911_cast]
  exact ⟨(legendreSym.eq_one_iff' 911 (ZMod.prime_ne_zero 911 929 (by decide))).mp h1,
    (legendreSym.eq_one_iff' 929 (ZMod.prime_ne_zero 929 911 (by decide))).mp h_qr⟩

/-- Example (`main.tex:317-327`): $929$ is a quadratic residue modulo $919$, and $919$ is
a quadratic residue modulo $929$. -/
theorem quadRes_919_929_example :
    IsSquare (929 : ZMod 919) ∧ IsSquare (919 : ZMod 929) := by
  have : Fact (Nat.Prime 919) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 929) := ⟨by norm_num⟩
  have h1 : legendreSym 919 929 = 1 := by
    rw [legendreSym.mod 919 929]
    have h10 : (929 : ℤ) % (919 : ℕ) = 2 * 5 := by norm_num
    have h2 : legendreSym 919 2 = 1 := by
      rw [legendreSym_two (by decide)]
      norm_num
    have h5 : legendreSym 919 5 = 1 := by
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      have hqr5 := quadratic_reciprocity (p := 5) (q := 919) (by decide) (by decide) (by decide)
      have h919_5 : legendreSym 5 919 = 1 := by
        rw [legendreSym.mod 5 919]
        have h4 : (919 : ℤ) % (5 : ℕ) = 2 ^ 2 := by norm_num
        have h2_5 : ((2 : ℤ) : ZMod 5) ≠ 0 := by
          rw [Int.cast_ofNat]
          exact ZMod.prime_ne_zero 5 2 (by decide)
        rw [h4]
        exact legendreSym.sq_one' 5 h2_5
      have h5' : ((5 : ℕ) : ℤ) = 5 := rfl
      have h919' : ((919 : ℕ) : ℤ) = 919 := rfl
      have h_even_exp : Even ((5 - 1) * (919 - 1) / 4) := ⟨459, by norm_num⟩
      rw [h5', h919', h919_5, h_even_exp.neg_one_pow, mul_one] at hqr5
      exact hqr5
    rw [h10, legendreSym.mul, h2, h5, mul_one]
  have h_qr := quadratic_reciprocity (p := 919) (q := 929) (by decide) (by decide) (by decide)
  have h919 : ((919 : ℕ) : ℤ) = 919 := rfl
  have h929 : ((929 : ℕ) : ℤ) = 929 := rfl
  rw [h919, h929, h1] at h_qr
  norm_num at h_qr
  have h929_cast : ((929 : ℕ) : ZMod 919) = (929 : ZMod 919) := rfl
  have h919_cast : ((919 : ℕ) : ZMod 929) = (919 : ZMod 929) := rfl
  rw [← h929_cast, ← h919_cast]
  exact ⟨(legendreSym.eq_one_iff' 919 (ZMod.prime_ne_zero 919 929 (by decide))).mp h1,
    (legendreSym.eq_one_iff' 929 (ZMod.prime_ne_zero 929 919 (by decide))).mp h_qr⟩

/-- Example (`main.tex:369-373`): $19$ is not a quadratic residue modulo $859$, proved via
Quadratic Reciprocity as in the paper. -/
theorem not_isSquare_19_mod_859 : ¬IsSquare (19 : ZMod 859) := by
  have : Fact (Nat.Prime 859) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h2_ne : ((2 : ℤ) : ZMod 19) ≠ 0 := by
    rw [Int.cast_ofNat]
    exact ZMod.prime_ne_zero 19 2 (by decide)
  have hqr := quadratic_reciprocity (p := 19) (q := 859) (by decide) (by decide) (by decide)
  have h19 : legendreSym 19 859 = 1 := by
    rw [legendreSym.mod 19 859]
    have h4 : (859 : ℤ) % (19 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4]
    exact legendreSym.sq_one' 19 h2_ne
  have h19' : ((19 : ℕ) : ℤ) = 19 := rfl
  have h859' : ((859 : ℕ) : ℤ) = 859 := rfl
  rw [h19', h859', h19] at hqr
  norm_num at hqr
  have h19_cast : ((19 : ℕ) : ZMod 859) = (19 : ZMod 859) := rfl
  rw [← h19_cast]
  exact (legendreSym.eq_neg_one_iff' 859).mp hqr

/-- Example (`main.tex:383-405`): $877$ is a quadratic residue modulo $881$ and $881$ is
a quadratic residue modulo $877$. -/
theorem quadRes_877_881_example :
    IsSquare (877 : ZMod 881) ∧ IsSquare (881 : ZMod 877) := by
  have : Fact (Nat.Prime 881) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 877) := ⟨by norm_num⟩
  have h2_ne : ((2 : ℤ) : ZMod 877) ≠ 0 := by
    rw [Int.cast_ofNat]
    exact ZMod.prime_ne_zero 877 2 (by decide)
  have h1 : legendreSym 877 881 = 1 := by
    rw [legendreSym.mod 877 881]
    have h4 : (881 : ℤ) % (877 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4]
    exact legendreSym.sq_one' 877 h2_ne
  have h_qr := quadratic_reciprocity (p := 877) (q := 881) (by decide) (by decide) (by decide)
  have h877 : ((877 : ℕ) : ℤ) = 877 := rfl
  have h881 : ((881 : ℕ) : ℤ) = 881 := rfl
  rw [h877, h881, h1, mul_one] at h_qr
  norm_num at h_qr
  have h877_cast : ((877 : ℕ) : ZMod 881) = (877 : ZMod 881) := rfl
  have h881_cast : ((881 : ℕ) : ZMod 877) = (881 : ZMod 877) := rfl
  rw [← h877_cast, ← h881_cast]
  exact ⟨(legendreSym.eq_one_iff' 881 (ZMod.prime_ne_zero 881 877 (by decide))).mp h_qr,
    (legendreSym.eq_one_iff' 877 (ZMod.prime_ne_zero 877 881 (by decide))).mp h1⟩

end Papers.arxiv_2110_15389

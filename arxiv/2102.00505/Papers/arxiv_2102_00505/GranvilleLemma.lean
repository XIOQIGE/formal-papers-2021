module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Racicot, Giovanni Rosso, "Domination
   in Kn\"odel Graphs", arXiv:2102.00505, https://arxiv.org/abs/2102.00505, DOI:
   https://doi.org/10.46298/dmtcs.7158. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Granville's Totient Prime-Reciprocal Lemma

Formalization under standard Lean axioms of Granville's totient prime-reciprocal lemma from
Section 1 of Jesse Racicot and Giovanni Rosso, *Domination in Knödel graphs*
(`arXiv:2102.00505`, `Discrete Math. Theor. Comput. Sci.` 24(1), 2022).

## Main declarations

- `Papers.«arxiv-2102.00505».div_totient_eq_sum_divisors_moebius_sq`: exact squarefree Möbius
  divisor identity $n / \varphi(n) = \sum_{d \mid n} \mu(d)^2 / \varphi(d)$ for $n \ge 1$.
- `Papers.«arxiv-2102.00505».div_totient_le_two_mul_sqrt`: elementary upper bound
  $n / \varphi(n) \le 2 \sqrt{n}$ for $n \ge 1$.
- `Papers.«arxiv-2102.00505».div_totient_le_six_mul_rpow`: elementary power upper bound
  $d / \varphi(d) \le 6 d^{1/4}$ for $d \ge 1$.
- `Papers.«arxiv-2102.00505».exists_sum_primesLE_sub_one_div_totient_le`: average prime-totient
  reciprocal bound $\sum_{p \le N} (p - 1) / \varphi(p - 1) \le K \pi(N)$ via Brun–Titchmarsh
  and Chebyshev's lower bound.
- `Papers.«arxiv-2102.00505».granville_prime_totient_lemma`: Granville's density and reciprocal
  sum estimate for $\varphi(p - 1) / (p(p - 1))$ over primes $p < X$.

## Source correspondence

- `Knodel_graph.tex`, Section 1 (Introduction), Granville's
  prime-totient lemma and its proof via Möbius expansion and Brun–Titchmarsh.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_00505

open Finset

/-! ### Squarefree Möbius divisor identity for `n / n.totient` -/

private noncomputable def moebiusSqDivTotient : ArithmeticFunction ℝ where
  toFun d := (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)
  map_zero' := by simp

private lemma moebiusSqDivTotient_isMultiplicative : moebiusSqDivTotient.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [moebiusSqDivTotient], fun {a b} _ _ hab ↦ ?_⟩
  simp only [moebiusSqDivTotient, ArithmeticFunction.coe_mk]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab, Nat.totient_mul hab]
  push_cast; ring

private lemma div_totient_eq_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hprod_sub_ne : (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p hp
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hmul : (n.totient : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have hnat := congr_arg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors n)
    push_cast at hnat
    refine hnat.trans (congrArg ((n : ℝ) * ·) (Finset.prod_congr rfl fun p hp ↦ ?_))
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [Finset.prod_div_distrib, div_eq_div_iff htot_pos.ne' hprod_sub_ne]; linarith

/-- For every positive integer $n \ge 1$,
$\frac{n}{\varphi(n)} = \sum_{d \mid n} \frac{\mu(d)^2}{\varphi(d)}$. -/
theorem div_totient_eq_sum_divisors_moebius_sq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (n.totient : ℝ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ) := by
  let P : ℕ := ∏ p ∈ n.primeFactors, p
  have hP_sq : Squarefree P := n.squarefree_prod_primeFactors
  have hmult := moebiusSqDivTotient_isMultiplicative.prodPrimeFactors_one_add_of_squarefree hP_sq
  rw [Nat.primeFactors_prod_primeFactors] at hmult
  have hprod : (∏ p ∈ n.primeFactors, (1 + moebiusSqDivTotient p)) =
      (n : ℝ) / (n.totient : ℝ) := by
    rw [div_totient_eq_prod_primeFactors hn]; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    simp only [moebiusSqDivTotient, ArithmeticFunction.coe_mk,
      ArithmeticFunction.moebius_apply_prime hp_prime, Nat.totient_prime hp_prime,
      Nat.cast_sub hp_prime.one_le, Nat.cast_one]
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  have hsum : (∑ d ∈ P.divisors, moebiusSqDivTotient d) =
      ∑ d ∈ n.divisors, moebiusSqDivTotient d := by
    refine Finset.sum_subset (Nat.divisors_subset_of_dvd (by omega)
      (Nat.prod_primeFactors_dvd n)) fun d hd hdP ↦ ?_
    have hnot_sq : ¬ Squarefree d := fun hsq ↦ hdP (Nat.mem_divisors.mpr ⟨by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact Finset.prod_dvd_prod_of_subset _ _ id
        (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (by omega)), hP_sq.ne_zero⟩)
    simp [moebiusSqDivTotient, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]
  simpa [moebiusSqDivTotient] using (hprod.symm.trans (hmult.trans hsum))

/-! ### Totient power lower bounds -/

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) : (∏ x ∈ s, f x) ^ r = ∏ x ∈ s, (f x) ^ r := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow
      (hf a (Finset.mem_insert_self a t))
      (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]

private lemma div_totient_le_prod_mul_rpow {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r)
    {c : ℕ → ℝ} (hc_nonneg : ∀ p ∈ n.primeFactors, 0 ≤ c p)
    (hc_bound : ∀ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤ c p * (p : ℝ) ^ r) :
    (n : ℝ) / (n.totient : ℝ) ≤ (∏ p ∈ n.primeFactors, c p) * (n : ℝ) ^ r := by
  rw [div_totient_eq_prod_primeFactors hn]
  have hstep : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ n.primeFactors, c p * ((p ^ (n.factorization p) : ℕ) : ℝ) ^ r := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by positivity) (by linarith)
    · have hp_prime := Nat.prime_of_mem_primeFactors hp
      have he_pos := hp_prime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have hp_le_pow : (p : ℝ) ≤ ((p ^ (n.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp_prime.pos he_pos)
      exact (hc_bound p hp).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hp_le_pow hr) (hc_nonneg p hp))
  refine hstep.trans_eq ?_
  rw [Finset.prod_mul_distrib, ← prod_rpow_of_nonneg _ _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
  congr 2; have : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
    rw [← n.support_factorization]; exact Nat.prod_factorization_pow_eq_self (by omega)
  exact_mod_cast this

private lemma prime_div_sub_one_le_sqrt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℝ) / ((p : ℝ) - 1) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hp.two_le; omega : 3 ≤ p)
  have hnn : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (by positivity) (by linarith)
  have hsq : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ (p : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos (by linarith : 0 < (p : ℝ) - 1) 2)]
    nlinarith [show (p : ℝ) * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2 =
      (p : ℝ) * ((p : ℝ) * ((p : ℝ) - 3) + 1) by ring]
  have hrpow := Real.rpow_le_rpow (pow_nonneg hnn 2) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn, Nat.cast_ofNat,
    mul_one_div_cancel (by norm_num), Real.rpow_one] at hrpow

private lemma prime_div_sub_one_le_rpow_quarter {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) : (p : ℝ) / ((p : ℝ) - 1) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (by
      have := hp.two_le; by_contra! hlt
      interval_cases p <;> first | exact absurd hp (by decide) | contradiction : 5 ≤ p)
  have hnn : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (by positivity) (by linarith)
  have hpow4 : ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 ≤ (p : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos (by linarith : 0 < (p : ℝ) - 1) 4)]
    have h1 : 0 ≤ (p : ℝ) - 5 := sub_nonneg.mpr hp5
    have h2 : 0 ≤ 6 * (p : ℝ) - 4 := by linarith
    have hpos : 0 ≤ (p : ℝ) * (((p : ℝ) - 5) * (p : ℝ) ^ 3 + (p : ℝ) * (6 * (p : ℝ) - 4) + 1) :=
      by positivity
    nlinarith [show (p : ℝ) * ((p : ℝ) - 1) ^ 4 - (p : ℝ) ^ 4 =
      (p : ℝ) * (((p : ℝ) - 5) * (p : ℝ) ^ 3 + (p : ℝ) * (6 * (p : ℝ) - 4) + 1) by ring]
  have hrpow := Real.rpow_le_rpow (pow_nonneg hnn 4) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rwa [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn, Nat.cast_ofNat,
    mul_one_div_cancel (by norm_num), Real.rpow_one] at hrpow

/-- For every positive integer $n \ge 1$, $n / \varphi(n) \le 2 \sqrt{n}$. -/
theorem div_totient_le_two_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (n.totient : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  let c : ℕ → ℝ := fun p ↦ if p = 2 then 2 else 1
  have hbound : ∀ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤ c p * (p : ℝ) ^ (1 / 2 : ℝ) := by
    intro p hp; have hp_prime := Nat.prime_of_mem_primeFactors hp
    by_cases hp2 : p = 2
    · subst hp2; simp only [c, ↓reduceIte, Nat.cast_ofNat]
      linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · simp only [c, hp2, ↓reduceIte, one_mul]; exact prime_div_sub_one_le_sqrt hp_prime hp2
  have hprod_le : (∏ p ∈ n.primeFactors, c p) ≤ 2 := by
    rw [Finset.prod_ite_eq' n.primeFactors 2 (fun _ ↦ (2 : ℝ))]; split_ifs <;> norm_num
  rw [Real.sqrt_eq_rpow]
  exact (div_totient_le_prod_mul_rpow hn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun _ _ ↦ by dsimp [c]; split_ifs <;> positivity) hbound).trans
    (mul_le_mul_of_nonneg_right hprod_le (by positivity))

/-- For every positive integer $d \ge 1$, $d / \varphi(d) \le 6 d^{1/4}$. -/
theorem div_totient_le_six_mul_rpow {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) / (d.totient : ℝ) ≤ 6 * (d : ℝ) ^ (1 / 4 : ℝ) := by
  let c : ℕ → ℝ := fun p ↦ if p = 2 then 2 else if p = 3 then 3 / 2 else 1
  have hc_nonneg : ∀ p ∈ d.primeFactors, 0 ≤ c p := fun p _ ↦ by
    dsimp [c]; split_ifs <;> positivity
  have hbound : ∀ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤ c p * (p : ℝ) ^ (1 / 4 : ℝ) := by
    intro p hp; have hp_prime := Nat.prime_of_mem_primeFactors hp
    by_cases hp2 : p = 2
    · subst hp2; simp only [c, ↓reduceIte, Nat.cast_ofNat]
      linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    · by_cases hp3 : p = 3
      · subst hp3; simp only [c, hp2, ↓reduceIte, Nat.cast_ofNat]
        linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      · simp only [c, hp2, ↓reduceIte, hp3, one_mul]
        exact prime_div_sub_one_le_rpow_quarter hp_prime hp2 hp3
  have hprod_le : (∏ p ∈ d.primeFactors, c p) ≤ 6 := calc
    (∏ p ∈ d.primeFactors, c p) ≤ ∏ p ∈ d.primeFactors,
        (if p = 2 then (2 : ℝ) else 1) * (if p = 3 then (3 / 2 : ℝ) else 1) :=
      Finset.prod_le_prod₀ hc_nonneg (fun p _ ↦ by dsimp [c]; split_ifs <;> norm_num)
    _ ≤ 2 * (3 / 2 : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' d.primeFactors 2 (fun _ ↦ (2 : ℝ)),
          Finset.prod_ite_eq' d.primeFactors 3 (fun _ ↦ (3 / 2 : ℝ))]; split_ifs <;> norm_num
    _ ≤ 6 := by norm_num
  exact (div_totient_le_prod_mul_rpow hd (by norm_num : (0 : ℝ) ≤ 1 / 4) hc_nonneg hbound).trans
    (mul_le_mul_of_nonneg_right hprod_le (by positivity))

/-! ### Average prime-totient reciprocal upper bound via Brun–Titchmarsh and Chebyshev -/

private lemma inv_totient_le_six_mul_rpow_neg {d : ℕ} (hd : 1 ≤ d) :
    1 / (d.totient : ℝ) ≤ 6 * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc
    1 / (d.totient : ℝ) = ((d : ℝ) / (d.totient : ℝ)) / (d : ℝ) := by field_simp [hdp.ne']
    _ ≤ (6 * (d : ℝ) ^ (1 / 4 : ℝ)) / (d : ℝ) :=
        div_le_div_of_nonneg_right (div_totient_le_six_mul_rpow hd) hdp.le
    _ = 6 * ((d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ)⁻¹) := by ring
    _ = 6 * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hdp]; norm_num

private lemma sum_Icc_inv_totient_sq_le (M : ℕ) :
    (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d.totient : ℝ) ^ 2) ≤
      36 * ∑' d : ℕ, (1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ) := by
  have hle : (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d.totient : ℝ) ^ 2) ≤
      36 * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hsq := pow_le_pow_left₀ (by positivity) (inv_totient_le_six_mul_rpow_neg hd1) 2
    rw [div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (-(3 / 4 : ℝ))) 2,
      ← Real.rpow_mul hdp.le, Nat.cast_ofNat,
      show -(3 / 4 : ℝ) * 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hdp.le] at hsq
    exact hsq.trans_eq (by ring)
  exact hle.trans (mul_le_mul_of_nonneg_left
    ((Real.summable_one_div_nat_rpow.mpr (by norm_num)).sum_le_tsum (Finset.Icc 1 M)
      (fun _ _ ↦ by positivity)) (by norm_num))

private lemma moebius_sq_le_one (d : ℕ) : (ArithmeticFunction.moebius d : ℝ) ^ 2 ≤ 1 := by
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _)
    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d))

private lemma card_filter_primesLE_dvd_sub_one_eq (N d : ℕ) :
    (((Nat.primesLE N).filter (fun p ↦ d ∣ p - 1)).card : ℝ) =
      (Nat.primeCountingMod (N : ℝ) d 1 : ℝ) := by
  rw [Nat.primeCountingMod_def, Nat.floor_natCast]; congr 2; ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hpN, hp⟩, hdvd⟩ ↦ ⟨⟨hp.one_le, hpN⟩, hp, Int.natCast_modEq_iff.mpr
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp, hdvd⟩).modEq⟩,
    fun ⟨⟨_, hpN⟩, hp, hmod⟩ ↦ ⟨⟨hpN, hp⟩, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
      (Nat.isPrimeCongrOne_iff.mpr ⟨hp, Int.natCast_modEq_iff.mp hmod⟩)).2⟩⟩

private lemma sum_small_divisors_le {N : ℕ} (hN : 4 ≤ N) :
    (∑ p ∈ Nat.primesLE N,
      ∑ d ∈ (p - 1).divisors.filter (fun d ↦ d ≤ Nat.sqrt N),
        (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)) ≤
      (648 / Real.log 2 * ∑' d : ℕ, (1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ)) *
        (Nat.primeCounting N : ℝ) := by
  let M : ℕ := Nat.sqrt N
  have hM_lt_N : (M : ℝ) < (N : ℝ) := by
    have := Nat.sqrt_le N; exact_mod_cast (by nlinarith : M < N)
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le N : M ^ 2 ≤ N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN_div_log_le : (N : ℝ) / Real.log (N : ℝ) ≤ (Nat.primeCounting N : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (by rw [div_mul_eq_mul_div]; exact Chebyshev.pi_ge_of_four_le hN)
  have hrewrite :
      (∑ p ∈ Nat.primesLE N, ∑ d ∈ (p - 1).divisors.filter (fun d ↦ d ≤ M),
        (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)) =
      ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)) *
        (((Nat.primesLE N).filter (fun p ↦ d ∣ p - 1)).card : ℝ) := by
    have hinner : ∀ p ∈ Nat.primesLE N,
        (∑ d ∈ (p - 1).divisors.filter (fun d ↦ d ≤ M),
          (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)) =
        ∑ d ∈ Finset.Icc 1 M,
          if d ∣ p - 1 then (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ) else 0 := by
      intro p hp; have hp1 := Nat.sub_pos_of_lt (Nat.mem_primesLE.mp hp).2.one_lt
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hdvd, _⟩, hdM⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd hp1, hdM⟩, hdvd⟩,
        fun ⟨⟨_, hdM⟩, hdvd⟩ ↦ ⟨⟨hdvd, by omega⟩, hdM⟩⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hrewrite]
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)) *
        (((Nat.primesLE N).filter (fun p ↦ d ∣ p - 1)).card : ℝ) ≤
      (18 / Real.log 2 * (Nat.primeCounting N : ℝ)) * (1 / (d.totient : ℝ) ^ 2) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1; have hdM : d ≤ M := (Finset.mem_Icc.mp hd).2
    have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have htotp : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    rw [card_filter_primesLE_dvd_sub_one_eq N d]
    have hbt := Nat.primeCountingMod_le_nine_mul_div hd1 1
      ((by exact_mod_cast hdM : (d : ℝ) ≤ M).trans_lt hM_lt_N)
    have hlog_ge : Real.log (N : ℝ) / 2 ≤ Real.log ((N : ℝ) / (d : ℝ)) := by
      rw [← Real.log_sqrt hN_pos.le]; exact Real.log_le_log hsqrtN_pos ((le_div_iff₀ hdp).mpr
        ((mul_le_mul_of_nonneg_left ((by exact_mod_cast hdM : (d : ℝ) ≤ M).trans hM_le_sqrt)
          hsqrtN_pos.le).trans_eq (Real.mul_self_sqrt hN_pos.le)))
    have hlog_nd_pos : 0 < Real.log ((N : ℝ) / (d : ℝ)) := by linarith
    have hbt' : (Nat.primeCountingMod (N : ℝ) d 1 : ℝ) ≤
        (18 / Real.log 2 * (Nat.primeCounting N : ℝ)) * (1 / (d.totient : ℝ)) := calc
      (Nat.primeCountingMod (N : ℝ) d 1 : ℝ)
          ≤ 9 * ((N : ℝ) / ((d.totient : ℝ) * Real.log ((N : ℝ) / (d : ℝ)))) := hbt
      _ ≤ 9 * ((N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ) / 2))) := by gcongr
      _ ≤ 18 * ((Nat.primeCounting N : ℝ) / Real.log 2) * (1 / (d.totient : ℝ)) := by
          rw [show 9 * ((N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ) / 2))) =
            18 * ((N : ℝ) / Real.log (N : ℝ)) * (1 / (d.totient : ℝ)) by
            field_simp [htotp.ne', hlogN_pos.ne']; ring]; gcongr
      _ = (18 / Real.log 2 * (Nat.primeCounting N : ℝ)) * (1 / (d.totient : ℝ)) := by ring
    exact (mul_le_mul (div_le_div_of_nonneg_right (moebius_sq_le_one d) htotp.le)
      hbt' (by positivity) (by positivity)).trans_eq (by ring)
  calc
    (∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)) *
        (((Nat.primesLE N).filter (fun p ↦ d ∣ p - 1)).card : ℝ))
        ≤ (18 / Real.log 2 * (Nat.primeCounting N : ℝ)) *
            (36 * ∑' d : ℕ, (1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ)) := by
          refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_Icc_inv_totient_sq_le M) (by positivity)
    _ = (648 / Real.log 2 * ∑' d : ℕ, (1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ)) *
          (Nat.primeCounting N : ℝ) := by ring

private lemma card_filter_primesLE_dvd_sub_one_le_div (N q : ℕ) (hq : 1 ≤ q) :
    (((Nat.primesLE N).filter (fun p ↦ q ∣ p - 1)).card : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
  have hcard : ((Nat.primesLE N).filter (fun p ↦ q ∣ p - 1)).card ≤ N / q := by
    refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 (N / q)) (fun p ↦ (p - 1) / q)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)).trans (by simp)
    · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc] at hp ⊢
      have hp1 := Nat.sub_pos_of_lt hp.1.2.one_lt; have hmul := Nat.mul_div_cancel' hp.2
      refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.div_le_div_right (by omega)⟩
      rw [h0, mul_zero] at hmul; omega
    · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE] at hp₁ hp₂
      dsimp only at heq; have h1 : p₁ - 1 = p₂ - 1 := by
        rw [← Nat.mul_div_cancel' hp₁.2, heq, Nat.mul_div_cancel' hp₂.2]
      have := hp₁.1.2.one_le; have := hp₂.1.2.one_le; omega
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact (by exact_mod_cast hcard :
    (((Nat.primesLE N).filter (fun p ↦ q ∣ p - 1)).card : ℝ) ≤ ((N / q : ℕ) : ℝ)).trans
    Nat.cast_div_le

private lemma sum_large_divisors_for_prime_le {N p : ℕ} (hN : 4 ≤ N) (hp : p ∈ Nat.primesLE N) :
    (∑ d ∈ (p - 1).divisors.filter (fun d ↦ ¬ d ≤ Nat.sqrt N),
      (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)) ≤
    (6 / (N : ℝ) ^ (3 / 8 : ℝ)) *
      ∑ q ∈ Finset.Icc 1 (Nat.sqrt N), (if q ∣ p - 1 then (1 : ℝ) else 0) := by
  let M : ℕ := Nat.sqrt N
  rcases Nat.mem_primesLE.mp hp with ⟨hpN, hp_prime⟩
  have hp1 := Nat.sub_pos_of_lt hp_prime.one_lt
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrt_lt_M1 : Real.sqrt (N : ℝ) < (M : ℝ) + 1 :=
    (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast (by rw [sq]; exact Nat.lt_succ_sqrt N))
  have hcard_le : ((p - 1).divisors.filter (fun d ↦ ¬ d ≤ M)).card ≤
      ((Finset.Icc 1 M).filter (fun q ↦ q ∣ p - 1)).card := by
    refine Finset.card_le_card_of_injOn (fun d ↦ (p - 1) / d) (fun d hd ↦ ?_)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
      have hmul := Nat.mul_div_cancel' hd.1.1
      have hq_pos : 1 ≤ (p - 1) / d :=
        Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
      have hd_gt : M + 1 ≤ d := Nat.lt_of_not_ge hd.2
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hcast : (d : ℝ) * (((p - 1) / d : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
      have hq_lt_sqrt : (((p - 1) / d : ℕ) : ℝ) < Real.sqrt (N : ℝ) := calc
        (((p - 1) / d : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) / (d : ℝ) := by
          rw [← hcast, mul_div_cancel_left₀ _ hd_pos.ne']
        _ ≤ (N : ℝ) / (d : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : p - 1 ≤ N)) hd_pos.le
        _ < (N : ℝ) / Real.sqrt (N : ℝ) :=
            div_lt_div_of_pos_left hN_pos hsqrtN_pos
              (hsqrt_lt_M1.trans_le (by exact_mod_cast hd_gt))
        _ = Real.sqrt (N : ℝ) := by
            rw [div_eq_iff hsqrtN_pos.ne', Real.mul_self_sqrt hN_pos.le]
      have hq_lt_nat : (p - 1) / d < M + 1 := by exact_mod_cast hq_lt_sqrt.trans hsqrt_lt_M1
      exact ⟨⟨hq_pos, by omega⟩, ⟨d, hmul.symm.trans (mul_comm _ _)⟩⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      dsimp only at heq
      have hmul₁ := Nat.mul_div_cancel' hd₁.1.1; have hmul₂ := Nat.mul_div_cancel' hd₂.1.1
      have hpos : 0 < (p - 1) / d₁ :=
        Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul₁; omega
      exact Nat.eq_of_mul_eq_mul_right hpos (hmul₁.trans (by rw [heq, hmul₂]))
  have hval_le : ∀ d ∈ (p - 1).divisors.filter (fun d ↦ ¬ d ≤ M),
      (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ) ≤
        6 / (N : ℝ) ^ (3 / 8 : ℝ) := by
    intro d hd; rcases Finset.mem_filter.mp hd with ⟨hd_div, hdM⟩
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
    have htotp : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hd_ge_r : (M : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hdM : M + 1 ≤ d)
    have hrpow_ge : (N : ℝ) ^ (3 / 8 : ℝ) ≤ (d : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow hsqrtN_pos.le (hsqrt_lt_M1.le.trans hd_ge_r)
        (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le] at h1; norm_num at h1; exact h1
    have htot_inv := inv_totient_le_six_mul_rpow_neg hd1
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ d), ← div_eq_mul_inv] at htot_inv
    exact ((div_le_div_of_nonneg_right (moebius_sq_le_one d) htotp.le).trans htot_inv).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hrpow_ge)
  calc
    (∑ d ∈ (p - 1).divisors.filter (fun d ↦ ¬ d ≤ M),
        (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ))
        ≤ (((Finset.Icc 1 M).filter (fun q ↦ q ∣ p - 1)).card : ℝ) *
            (6 / (N : ℝ) ^ (3 / 8 : ℝ)) := by
          refine (Finset.sum_le_sum hval_le).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ = (6 / (N : ℝ) ^ (3 / 8 : ℝ)) *
          ∑ q ∈ Finset.Icc 1 M, (if q ∣ p - 1 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma sum_large_divisors_le {N : ℕ} (hN : 4 ≤ N) :
    (∑ p ∈ Nat.primesLE N,
      ∑ d ∈ (p - 1).divisors.filter (fun d ↦ ¬ d ≤ Nat.sqrt N),
        (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)) ≤
      1536 * (Nat.primeCounting N : ℝ) := by
  let M : ℕ := Nat.sqrt N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hdouble :
      (∑ p ∈ Nat.primesLE N, ∑ q ∈ Finset.Icc 1 M, (if q ∣ p - 1 then (1 : ℝ) else 0)) ≤
      (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    rw [Finset.sum_comm]
    have hq_le : ∀ q ∈ Finset.Icc 1 M,
        (∑ p ∈ Nat.primesLE N, (if q ∣ p - 1 then (1 : ℝ) else 0)) ≤ (N : ℝ) * (q : ℝ)⁻¹ := by
      intro q hq
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← div_eq_mul_inv]
      exact card_filter_primesLE_dvd_sub_one_le_div N q (Finset.mem_Icc.mp hq).1
    have hharm : (∑ q ∈ Finset.Icc 1 M, (q : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
      have : (harmonic M : ℝ) = ∑ q ∈ Finset.Icc 1 M, (q : ℝ)⁻¹ := by simp [harmonic_eq_sum_Icc]
      have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le_self N
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)
      linarith [harmonic_le_one_add_log M, Real.log_le_log hMp hMN]
    exact (Finset.sum_le_sum hq_le).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hharm hN_pos.le))
  have hexp1 : Real.exp 1 ≤ 4 := by
    have : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [exp_half_le_two, Real.exp_pos (1 / 2 : ℝ)]
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (hexp1.trans (by exact_mod_cast hN : (4 : ℝ) ≤ N))
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) exp_half_le_two
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ 64 * (N : ℝ) ^ (3 / 8 : ℝ) := by
    have hlog_le : Real.log (N : ℝ) ≤ 8 * (N : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 8 : ℝ))
      rw [Real.log_rpow hN_pos] at h1; linarith
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ 64 * (N : ℝ) ^ (1 / 4 : ℝ) := calc
      (Real.log (N : ℝ)) ^ 2 ≤ (8 * (N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg hN1) hlog_le 2
      _ = 64 * (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
          norm_num
    exact hsq.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by norm_num))
  have hpi_ge := Chebyshev.pi_ge_of_four_le hN
  calc
    (∑ p ∈ Nat.primesLE N, ∑ d ∈ (p - 1).divisors.filter (fun d ↦ ¬ d ≤ M),
        (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ))
        ≤ (6 / (N : ℝ) ^ (3 / 8 : ℝ)) * ((N : ℝ) * (2 * Real.log (N : ℝ))) := by
          refine (Finset.sum_le_sum fun p hp ↦ sum_large_divisors_for_prime_le hN hp).trans ?_
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
            (hdouble.trans (mul_le_mul_of_nonneg_left (by linarith) hN_pos.le)) (by positivity)
    _ ≤ 12 * (N : ℝ) * (64 * (N : ℝ) ^ (3 / 8 : ℝ)) /
          ((N : ℝ) ^ (3 / 8 : ℝ) * Real.log (N : ℝ)) := by
        rw [show (6 / (N : ℝ) ^ (3 / 8 : ℝ)) * ((N : ℝ) * (2 * Real.log (N : ℝ))) =
          12 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / ((N : ℝ) ^ (3 / 8 : ℝ) * Real.log (N : ℝ)) by
          field_simp [hlog_pos.ne', (by positivity : (N : ℝ) ^ (3 / 8 : ℝ) ≠ 0)]; ring]; gcongr
    _ ≤ (1536 * Real.log 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
        rw [show 12 * (N : ℝ) * (64 * (N : ℝ) ^ (3 / 8 : ℝ)) /
            ((N : ℝ) ^ (3 / 8 : ℝ) * Real.log (N : ℝ)) = 768 * ((N : ℝ) / Real.log (N : ℝ)) by
          field_simp [hlog_pos.ne', (by positivity : (N : ℝ) ^ (3 / 8 : ℝ) ≠ 0)]; ring]
        gcongr; linarith
    _ ≤ 1536 * (Nat.primeCounting N : ℝ) := by
        rw [show (1536 * Real.log 2) * ((N : ℝ) / Real.log (N : ℝ)) =
          1536 * ((N : ℝ) * Real.log 2 / Real.log (N : ℝ)) by ring]; gcongr

/-- Average prime-totient reciprocal upper bound: there exists an absolute constant $K > 0$ such
that for every $N \in \mathbb{N}$,
$\sum_{p \le N} \frac{p - 1}{\varphi(p - 1)} \le K \pi(N)$. -/
theorem exists_sum_primesLE_sub_one_div_totient_le :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
      (∑ p ∈ Nat.primesLE N, ((p - 1 : ℕ) : ℝ) / (((p - 1).totient : ℕ) : ℝ)) ≤
        K * (Nat.primeCounting N : ℝ) := by
  let C_small : ℝ := 648 / Real.log 2 * ∑' d : ℕ, (1 : ℝ) / (d : ℝ) ^ (3 / 2 : ℝ)
  let K : ℝ := max 4 (C_small + 1536)
  refine ⟨K, by positivity, fun N ↦ ?_⟩; by_cases hN4 : 4 ≤ N
  · have hsplit :
        (∑ p ∈ Nat.primesLE N, ((p - 1 : ℕ) : ℝ) / (((p - 1).totient : ℕ) : ℝ)) =
        (∑ p ∈ Nat.primesLE N, ∑ d ∈ (p - 1).divisors.filter (fun d ↦ d ≤ Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)) +
        (∑ p ∈ Nat.primesLE N, ∑ d ∈ (p - 1).divisors.filter (fun d ↦ ¬ d ≤ Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) ^ 2 / (d.totient : ℝ)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [div_totient_eq_sum_divisors_moebius_sq
          (Nat.sub_pos_of_lt (Nat.mem_primesLE.mp hp).2.one_lt),
        ← Finset.sum_filter_add_sum_filter_not (p - 1).divisors (fun d ↦ d ≤ Nat.sqrt N)]
    rw [hsplit]
    refine (add_le_add (sum_small_divisors_le hN4) (sum_large_divisors_le hN4)).trans ?_
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hN_lt : N < 4 := not_le.mp hN4
    have hterm : ∀ p ∈ Nat.primesLE N,
        ((p - 1 : ℕ) : ℝ) / (((p - 1).totient : ℕ) : ℝ) ≤ 4 := fun p hp ↦ by
      rcases Nat.mem_primesLE.mp hp with ⟨hpN, hp_prime⟩
      have hsqrt : Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast (by omega : p - 1 ≤ 4)⟩
      linarith [div_totient_le_two_mul_sqrt (Nat.sub_pos_of_lt hp_prime.one_lt)]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.primesLE_card_eq_primeCounting]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ### Granville's prime-totient lemma -/

private noncomputable def badTotientPrimes (c : ℝ) (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter (fun p ↦ (((p - 1).totient : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) < c)

private lemma card_badTotientPrimes_le {K c : ℝ} (hc : 0 < c)
    (havg : ∀ N : ℕ,
      (∑ p ∈ Nat.primesLE N, ((p - 1 : ℕ) : ℝ) / (((p - 1).totient : ℕ) : ℝ)) ≤
        K * (Nat.primeCounting N : ℝ))
    (N : ℕ) :
    ((badTotientPrimes c N).card : ℝ) ≤ (c * K) * (Nat.primeCounting N : ℝ) := by
  have hinv_le : ∀ p ∈ badTotientPrimes c N,
      1 / c ≤ ((p - 1 : ℕ) : ℝ) / (((p - 1).totient : ℕ) : ℝ) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hp_le, hlt⟩
    have hp1 := Nat.sub_pos_of_lt (Nat.mem_primesLE.mp hp_le).2.one_lt
    have hsub_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp1
    have htot_pos : (0 : ℝ) < (((p - 1).totient : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hp1
    have hlt' := (div_lt_iff₀ hsub_pos).mp hlt; rw [div_le_div_iff₀ hc htot_pos]; linarith
  have hsum_le : ((badTotientPrimes c N).card : ℝ) * (1 / c) ≤
      K * (Nat.primeCounting N : ℝ) := calc
    ((badTotientPrimes c N).card : ℝ) * (1 / c) = ∑ _p ∈ badTotientPrimes c N, (1 / c) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ badTotientPrimes c N, ((p - 1 : ℕ) : ℝ) / (((p - 1).totient : ℕ) : ℝ) :=
        Finset.sum_le_sum hinv_le
    _ ≤ ∑ p ∈ Nat.primesLE N, ((p - 1 : ℕ) : ℝ) / (((p - 1).totient : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ by positivity)
    _ ≤ K * (Nat.primeCounting N : ℝ) := havg N
  calc
    ((badTotientPrimes c N).card : ℝ)
        = (((badTotientPrimes c N).card : ℝ) * (1 / c)) * c := by field_simp [hc.ne']
    _ ≤ (K * (Nat.primeCounting N : ℝ)) * c := mul_le_mul_of_nonneg_right hsum_le hc.le
    _ = (c * K) * (Nat.primeCounting N : ℝ) := by ring

private lemma sum_Icc_abel_inv {h : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, h n * (1 / (n : ℝ))) =
      (∑ n ∈ Finset.Icc 1 N, h n) * (1 / (N : ℝ)) +
        ∑ n ∈ Finset.Ico 1 N,
          (∑ k ∈ Finset.Icc 1 n, h k) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Ico_succ_top hm]; ring

private lemma sum_Icc_mul_inv_le_of_partial_le {f g : ℕ → ℝ} {η : ℝ}
    (hpartial : ∀ t : ℕ, (∑ n ∈ Finset.Icc 1 t, f n) ≤ η * ∑ n ∈ Finset.Icc 1 t, g n)
    (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n * (1 / (n : ℝ))) ≤
      η * ∑ n ∈ Finset.Icc 1 N, g n * (1 / (n : ℝ)) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  rw [sum_Icc_abel_inv hN1, sum_Icc_abel_inv hN1, mul_add, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun n hn ↦ ?_)
  · linarith [mul_le_mul_of_nonneg_right (hpartial N) (by positivity : 0 ≤ 1 / (N : ℝ))]
  · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    linarith [mul_le_mul_of_nonneg_right (hpartial n)
      (sub_nonneg.mpr (one_div_le_one_div_of_le hnp (Nat.cast_le.mpr (Nat.le_succ n))))]

private lemma sum_Icc_ite_mul_inv (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ Finset.Icc 1 N, (if P n then (1 : ℝ) else 0) * (1 / (n : ℝ))) =
      ∑ n ∈ (Finset.Icc 1 N).filter P, (1 : ℝ) / (n : ℝ) := by
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]

private lemma sum_inv_badTotientPrimes_le {K c : ℝ} (hc : 0 < c)
    (havg : ∀ N : ℕ,
      (∑ p ∈ Nat.primesLE N, ((p - 1 : ℕ) : ℝ) / (((p - 1).totient : ℕ) : ℝ)) ≤
        K * (Nat.primeCounting N : ℝ))
    (N : ℕ) :
    (∑ p ∈ badTotientPrimes c N, (1 : ℝ) / (p : ℝ)) ≤
      (c * K) * ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) := by
  classical
  let P : ℕ → Prop := fun n ↦ n.Prime ∧ (((n - 1).totient : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) < c
  have hff : ∀ t, (Finset.Icc 1 t).filter P = badTotientPrimes c t := fun t ↦ by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, badTotientPrimes, Nat.mem_primesLE, P]
    exact ⟨fun ⟨⟨_, h⟩, hp, hlt⟩ ↦ ⟨⟨h, hp⟩, hlt⟩, fun ⟨⟨h, hp⟩, hlt⟩ ↦ ⟨⟨hp.one_le, h⟩, hp, hlt⟩⟩
  have hfg : ∀ t, (Finset.Icc 1 t).filter Nat.Prime = Nat.primesLE t := fun t ↦ by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨h, hp⟩, fun ⟨h, hp⟩ ↦ ⟨⟨hp.one_le, h⟩, hp⟩⟩
  have hpartial : ∀ t : ℕ, (∑ n ∈ Finset.Icc 1 t, if P n then (1 : ℝ) else 0) ≤
      (c * K) * ∑ n ∈ Finset.Icc 1 t, if n.Prime then (1 : ℝ) else 0 := fun t ↦ by
    rw [← Finset.sum_filter, hff t, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
      hfg t, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]
    exact card_badTotientPrimes_le hc havg t
  have habel := sum_Icc_mul_inv_le_of_partial_le hpartial N
  rwa [sum_Icc_ite_mul_inv N P, hff N, sum_Icc_ite_mul_inv N Nat.Prime, hfg N] at habel

private lemma sum_inv_primesBelow_sub_log_log_isBigO :
    (fun X : ℝ ↦ (∑ p ∈ Nat.primesBelow ⌈X⌉₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X))
      =O[Filter.atTop] (1 : ℝ → ℝ) := by
  obtain ⟨C, _, hSW⟩ := Nat.exists_abs_sum_inv_primesCongrOne_sub_le 1 zero_lt_one
  refine Asymptotics.IsBigO.of_bound (C + 1) ?_
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with X hX
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hlogX_ge : Real.exp 1 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp 1)) hX
  have hsw_X := hSW 1 le_rfl X hX (by simpa using hexp1.trans hlogX_ge)
  rw [Nat.primesCongrOne_one, Nat.totient_one, Nat.cast_one, div_one, Real.log_one,
    add_zero, mul_one] at hsw_X
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hsub : Nat.primesBelow ⌈X⌉₊ ⊆ Nat.primesLE ⌊X⌋₊ := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hX_pos.le).mpr
      (Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hp).1).le, (Nat.mem_primesBelow.mp hp).2⟩
  have hsdiff_sub : Nat.primesLE ⌊X⌋₊ \ Nat.primesBelow ⌈X⌉₊ ⊆ {⌊X⌋₊} := fun p hp ↦ by
    rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
    have hp_le := Nat.mem_primesLE.mp hp1
    have hp_ge : ⌈X⌉₊ ≤ p := by
      by_contra! h; exact hp2 (Nat.mem_primesBelow.mpr ⟨h, hp_le.2⟩)
    have hfl : ⌊X⌋₊ ≤ ⌈X⌉₊ := Nat.floor_le_ceil X; exact Finset.mem_singleton.mpr (by omega)
  have hdiff_nonneg : 0 ≤ (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) -
      (∑ p ∈ Nat.primesBelow ⌈X⌉₊, (1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.sum_sdiff hsub]
    linarith [Finset.sum_nonneg (f := fun p : ℕ ↦ (1 : ℝ) / (p : ℝ))
      (s := Nat.primesLE ⌊X⌋₊ \ Nat.primesBelow ⌈X⌉₊) (fun _ _ ↦ by positivity)]
  have hdiff_le_one : (∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) -
      (∑ p ∈ Nat.primesBelow ⌈X⌉₊, (1 : ℝ) / (p : ℝ)) ≤ 1 := by
    rw [← Finset.sum_sdiff hsub]
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub
      (f := fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) (fun _ _ _ ↦ by positivity)).trans_eq
      (Finset.sum_singleton (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) ⌊X⌋₊)
    have hfl1 : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by
      rw [Nat.cast_one]; exact hexp1.trans ((Real.exp_le_exp.mpr hexp1).trans hX))
    linarith [div_le_one_of_le₀ hfl1 (by positivity)]
  rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one]
  have htri : |(∑ p ∈ Nat.primesBelow ⌈X⌉₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X)| ≤
      |(∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X)| +
      |(∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ Nat.primesBelow ⌈X⌉₊, (1 : ℝ) / (p : ℝ))| :=
    (congrArg abs (by ring)).trans_le (abs_sub _ _)
  rw [abs_of_nonneg hdiff_nonneg] at htri; linarith

/-- **Granville's prime-totient lemma**: for every $\delta > 0$, there exists $c > 0$ such that:
(a) for all $X > 0$, the number of primes $p < X$ with $\varphi(p - 1)/(p - 1) < c$ is at most
$\delta \pi(X)$;
(b) for all $X > 2$,
$\sum_{p < X} \frac{\varphi(p - 1)}{p(p - 1)} > c(1 - \delta) \sum_{p < X} \frac{1}{p}$;
(c) with $c' = c(1 - \delta)$,
$c(1 - \delta) \sum_{p < X} \frac{1}{p} - c' \log(\log X) = O(1)$ as $X \to \infty$. -/
theorem granville_prime_totient_lemma (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      (∀ X : ℝ, 0 < X →
        (((Nat.primesBelow ⌈X⌉₊).filter
          (fun p ↦ (((p - 1).totient : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) < c)).card : ℝ) ≤
          δ * ((Nat.primesBelow ⌈X⌉₊).card : ℝ)) ∧
      (∀ X : ℝ, 2 < X →
        ∑ p ∈ Nat.primesBelow ⌈X⌉₊,
          (((p - 1).totient : ℕ) : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) >
          c * (1 - δ) * ∑ p ∈ Nat.primesBelow ⌈X⌉₊, (1 : ℝ) / (p : ℝ)) ∧
      (let c' := c * (1 - δ);
        (fun X : ℝ ↦
          c * (1 - δ) * (∑ p ∈ Nat.primesBelow ⌈X⌉₊, (1 : ℝ) / (p : ℝ)) -
            c' * Real.log (Real.log X)) =O[Filter.atTop] (1 : ℝ → ℝ)) := by
  obtain ⟨K, hK, havg⟩ := exists_sum_primesLE_sub_one_div_totient_le
  let c : ℝ := min (1 / 2) (δ / K)
  have hc : 0 < c := lt_min (by norm_num) (div_pos hδ hK)
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  have hcK_le : c * K ≤ δ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le).trans_eq (div_mul_cancel₀ δ hK.ne')
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · intro X hX; let N : ℕ := ⌈X⌉₊ - 1
    rw [show ⌈X⌉₊ = N + 1 from (Nat.sub_add_cancel (Nat.ceil_pos.mpr hX)).symm]
    change ((badTotientPrimes c N).card : ℝ) ≤ δ * ((Nat.primesLE N).card : ℝ)
    rw [Nat.primesLE_card_eq_primeCounting]
    exact (card_badTotientPrimes_le hc havg N).trans
      (mul_le_mul_of_nonneg_right hcK_le (by positivity))
  · intro X hX
    have hceil_ge : 3 ≤ ⌈X⌉₊ := by
      by_contra! hlt; have : (⌈X⌉₊ : ℝ) ≤ 2 := by exact_mod_cast (by omega : ⌈X⌉₊ ≤ 2)
      linarith [Nat.le_ceil X]
    let N : ℕ := ⌈X⌉₊ - 1; have hN2 : 2 ≤ N := by omega
    rw [show ⌈X⌉₊ = N + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ ⌈X⌉₊)).symm]
    change c * (1 - δ) * ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) <
      ∑ p ∈ Nat.primesLE N, (((p - 1).totient : ℕ) : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))
    let pred : ℕ → Prop := fun p ↦ (((p - 1).totient : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) < c
    have hgood_lt : c * ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ pred p), (1 : ℝ) / (p : ℝ) <
        ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ pred p),
          (((p - 1).totient : ℕ) : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_lt_sum ?_ ⟨2, ?_, ?_⟩
      · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hp_le, hp_ge⟩
        have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp_le).2.pos
        exact (mul_le_mul_of_nonneg_right (not_lt.mp hp_ge) (by positivity)).trans_eq (by ring)
      · rw [Finset.mem_filter, Nat.mem_primesLE]
        refine ⟨⟨hN2, Nat.prime_two⟩, ?_⟩; dsimp [pred]; norm_num; linarith
      · dsimp; norm_num; linarith
    have hsplit_main := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun p ↦ ¬ pred p) (Nat.primesLE N))
      (f := fun p : ℕ ↦ (((p - 1).totient : ℕ) : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))
      (fun _ _ _ ↦ by positivity)
    have hsplit_inv := (Finset.sum_filter_add_sum_filter_not (Nat.primesLE N) pred
      (fun p ↦ (1 : ℝ) / (p : ℝ))).symm
    have hbad_inv : (∑ p ∈ (Nat.primesLE N).filter pred, (1 : ℝ) / (p : ℝ)) ≤
        δ * ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) :=
      (sum_inv_badTotientPrimes_le hc havg N).trans
        (mul_le_mul_of_nonneg_right hcK_le (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hmul_good : c * (1 - δ) * ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) ≤
        c * ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ pred p), (1 : ℝ) / (p : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hc.le
    exact (hmul_good.trans_lt hgood_lt).trans_le hsplit_main
  · dsimp only
    rw [show (fun X : ℝ ↦ c * (1 - δ) * (∑ p ∈ Nat.primesBelow ⌈X⌉₊, (1 : ℝ) / (p : ℝ)) -
        c * (1 - δ) * Real.log (Real.log X)) = (fun X : ℝ ↦ (c * (1 - δ)) *
        ((∑ p ∈ Nat.primesBelow ⌈X⌉₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X))) from by
      ext X; ring]
    exact sum_inv_primesBelow_sub_log_log_isBigO.const_mul_left (c * (1 - δ))

end Papers.arxiv_2102_00505

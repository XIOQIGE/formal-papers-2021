module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On the $p$-adic valuation of a
   hyperfactorial", arXiv:2109.05616, https://arxiv.org/abs/2109.05616. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Hyperfactorial
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Instances.Nat

import Mathlib.Tactic.Ring

/-!
# Exact Formula for the $p$-adic Valuation of a Hyperfactorial

This module formalizes Sections 1, 2, and 3 (together with the concrete numerical evaluations) of
Luca Onnis's paper *"On the $p$-adic valuation of a hyperfactorial"* (`arXiv:2109.05616`).

For a prime $p$ and $n \in \mathbb{N}$, let $H_f(n) = \prod_{k=1}^n k^k$ denote the hyperfactorial
`Nat.hyperfactorial n`. Starting from the weighted sum
$v_p(H_f(n)) = \sum_{k=1}^n k \, v_p(k)$, we prove the exact closed-form identity
$$v_p(H_f(n)) = p \lfloor n / p \rfloor v_p(n!)
  - p \sum_{i=1}^{\lfloor n / p \rfloor - 1} v_p((p i)!)$$
(both in truncated natural subtraction, in additive form, and over $\mathbb{Z}$), expand it via
de Polignac's / Legendre's formula into infinite series over $\mathbb{N}^+$ and $\mathbb{N}$,
and verify all numerical evaluations from the paper: $v_2(H_f(10)) = 50$, $v_5(H_f(60)) = 465$,
and $v_7(H_f(1000)) = 82390$.

## Main declarations

* `pow_dvd_hyperfactorial_iff`, `pow_padicValNat_hyperfactorial_dvd`,
  `not_pow_succ_padicValNat_hyperfactorial_dvd`: prime-power divisibility characterization and
  maximality of `padicValNat p (Nat.hyperfactorial n)`.
* `padicValNat_hyperfactorial_eq_sum_pow`, `padicValNat_hyperfactorial_eq_sum`: additive expansions
  of `padicValNat p (Nat.hyperfactorial n)` as $\sum_{k=1}^n v_p(k^k)$ and
  $\sum_{k=1}^n k \, v_p(k)$.
* `padicValNat_factorial_step_mul`, `padicValNat_hyperfactorial_add_prime`: single-step prime
  block identity $(n + g) v_p(n + g) = (n + g) v_p((n + g)!) - (n + g) v_p((n + g - p)!)$
  (for $g = p - (n \bmod p)$) and step recurrence $v_p(H_f(n + p)) = v_p(H_f(n)) + (n + g)
  v_p(n + g)$.
* `sum_padicValNat_factorial_mul_le`, `padicValNat_hyperfactorial_add_eq`,
  `padicValNat_hyperfactorial_eq`, `intCast_padicValNat_hyperfactorial_eq`: the main exact
  formula for $v_p(H_f(n))$ in inequality, additive `ℕ`, truncated `ℕ`, and `ℤ` forms.
* `summable_div_pow_pnat`, `summable_div_pow_sub_one_pnat`, `padicValNat_factorial_eq_tsum_pnat`:
  summability of de Polignac's series and `padicValNat p n ! = ∑' k : ℕ+, n / p ^ (k : ℕ)`.
* `padicValNat_hyperfactorial_eq_tsum_mul`, `padicValNat_hyperfactorial_eq_tsum`,
  `padicValNat_hyperfactorial_add_tsum_eq`, `padicValNat_hyperfactorial_eq_tsum_nat`: infinite-sum
  de Polignac expansions of $v_p(H_f(n))$ indexed by `ℕ+` and `ℕ`.
* `padicValNat_two_hyperfactorial_10`, `padicValNat_five_hyperfactorial_60`,
  `five_pow_465_dvd_hyperfactorial_60`, `padicValNat_seven_hyperfactorial_1000`: exact numerical
  valuations and divisibility checks at $(p, n) \in \{(2, 10), (5, 60), (7, 1000)\}$.

## Source correspondence

* Abstract & Section 1 (Introduction): `pow_dvd_hyperfactorial_iff`,
  `pow_padicValNat_hyperfactorial_dvd`, `not_pow_succ_padicValNat_hyperfactorial_dvd`,
  `padicValNat_hyperfactorial_eq_sum_pow`, `padicValNat_hyperfactorial_eq_sum`,
  `padicValNat_two_hyperfactorial_10`, `padicValNat_five_hyperfactorial_60`,
  `five_pow_465_dvd_hyperfactorial_60`.
* Section 2 (Theorem 1): `padicValNat_factorial_step_mul`, `padicValNat_hyperfactorial_add_prime`,
  `sum_padicValNat_factorial_mul_le`, `padicValNat_hyperfactorial_add_eq`,
  `padicValNat_hyperfactorial_eq`, `intCast_padicValNat_hyperfactorial_eq`.
* Section 3 (Expansion of De-Polignac formula): `summable_div_pow_pnat`,
  `summable_div_pow_sub_one_pnat`, `padicValNat_factorial_eq_tsum_pnat`,
  `padicValNat_hyperfactorial_eq_tsum_mul`, `padicValNat_hyperfactorial_eq_tsum`,
  `padicValNat_hyperfactorial_add_tsum_eq`, `padicValNat_hyperfactorial_eq_tsum_nat`.
* Section 4 (Numerical example): `padicValNat_seven_hyperfactorial_1000`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_05616

open scoped Nat

/-! ### Abstract and Section 1: Divisibility and weighted sum expansions -/

/-- A prime power `p ^ k` divides `Nat.hyperfactorial n` if and only if
`k ≤ padicValNat p (Nat.hyperfactorial n)`. -/
theorem pow_dvd_hyperfactorial_iff {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    p ^ k ∣ Nat.hyperfactorial n ↔ k ≤ padicValNat p (Nat.hyperfactorial n) := by
  rw [Nat.padicValNat_def,
    Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.hyperfactorial_ne_zero n)]

/-- For any prime `p` and `n : ℕ`, `p ^ padicValNat p (Nat.hyperfactorial n)` divides
`Nat.hyperfactorial n`. -/
theorem pow_padicValNat_hyperfactorial_dvd {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p ^ padicValNat p (Nat.hyperfactorial n) ∣ Nat.hyperfactorial n :=
  (pow_dvd_hyperfactorial_iff hp n (padicValNat p (Nat.hyperfactorial n))).mpr le_rfl

/-- For any prime `p` and `n : ℕ`, `p ^ (padicValNat p (Nat.hyperfactorial n) + 1)` does not divide
`Nat.hyperfactorial n`. -/
theorem not_pow_succ_padicValNat_hyperfactorial_dvd {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ p ^ (padicValNat p (Nat.hyperfactorial n) + 1) ∣ Nat.hyperfactorial n := by
  rw [pow_dvd_hyperfactorial_iff hp]
  exact Nat.not_succ_le_self _

/-- Additive expansion of `padicValNat p (Nat.hyperfactorial n)` over prime-power valuations of
`k ^ k` for `1 ≤ k ≤ n`. -/
theorem padicValNat_hyperfactorial_eq_sum_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (Nat.hyperfactorial n) = ∑ k ∈ Finset.Icc 1 n, padicValNat p (k ^ k) := by
  have hne : ∀ k ∈ Finset.Icc 1 n, k ^ k ≠ 0 := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact pow_ne_zero k (by omega)
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, ← Nat.prod_Icc_pow_self n,
    Nat.factorization_prod_apply hne]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.factorization_def (k ^ k) hp, ← Nat.padicValNat_def]

/-- Weighted sum formula expressing `padicValNat p (Nat.hyperfactorial n)` as
`∑ k ∈ Finset.Icc 1 n, k * padicValNat p k`. -/
theorem padicValNat_hyperfactorial_eq_sum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (Nat.hyperfactorial n) = ∑ k ∈ Finset.Icc 1 n, k * padicValNat p k := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, Nat.factorization_hyperfactorial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.factorization_def k hp, ← Nat.padicValNat_def]

/-! ### Section 2: Exact factorial-sum formula for `padicValNat p (Nat.hyperfactorial n)` -/

private lemma padicValNat_factorial_step {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (n + (p - n % p))! =
      padicValNat p (n + (p - n % p)) + padicValNat p (n + (p - n % p) - p)! := by
  have hmod : n % p < p := Nat.mod_lt n hp.pos
  set m := n + (p - n % p)
  have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
  have hm_eq : m = p * (n / p) + p := by omega
  have hm_sub : m - p = p * (n / p) := by omega
  have hm_pos : 0 < m := by omega
  have hm_pred : m - 1 = p * (n / p) + (p - 1) := by omega
  have hfact : m ! = m * (m - 1)! := (Nat.mul_factorial_pred hm_pos.ne').symm
  have hfact_val : padicValNat p m ! = padicValNat p m + padicValNat p (m - 1)! := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
      ← Nat.factorization_def m ! hp, ← Nat.factorization_def m hp,
      ← Nat.factorization_def (m - 1)! hp, hfact,
      Nat.factorization_mul hm_pos.ne' (Nat.factorial_ne_zero (m - 1)), Finsupp.add_apply]
  have hpred_val : padicValNat p (m - 1)! = padicValNat p (m - p)! := by
    rw [hm_pred, hm_sub, Nat.padicValNat_def, Nat.padicValNat_def]
    exact @multiplicity_factorial_mul_add p (p - 1) (n / p) ⟨hp⟩
      (Nat.sub_lt hp.pos Nat.zero_lt_one)
  rw [hfact_val, hpred_val]

/-- Factorial difference identity for the unique multiple `n + (p - n % p)` of `p` in
`{n + 1, ..., n + p}`. -/
theorem padicValNat_factorial_step_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n + (p - n % p)) * padicValNat p (n + (p - n % p)) =
      (n + (p - n % p)) * padicValNat p (n + (p - n % p))! -
        (n + (p - n % p)) * padicValNat p (n + (p - n % p) - p)! := by
  have hstep := padicValNat_factorial_step hp n
  set m := n + (p - n % p)
  have hmul : m * padicValNat p m ! = m * padicValNat p m + m * padicValNat p (m - p)! := by
    rw [hstep, mul_add]
  rw [hmul, Nat.add_sub_cancel]

/-- Step recurrence advancing the hyperfactorial valuation from `n` to `n + p`. -/
theorem padicValNat_hyperfactorial_add_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (Nat.hyperfactorial (n + p)) =
      padicValNat p (Nat.hyperfactorial n) +
        (n + (p - n % p)) * padicValNat p (n + (p - n % p)) := by
  rw [padicValNat_hyperfactorial_eq_sum hp (n + p), padicValNat_hyperfactorial_eq_sum hp n]
  simp_rw [← Finset.Ico_add_one_right_eq_Icc]
  have h1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have h2 : n + 1 ≤ n + p + 1 := by omega
  rw [← Finset.sum_Ico_consecutive (fun k ↦ k * padicValNat p k) h1 h2]
  congr 1
  set m := n + (p - n % p)
  have hmod : n % p < p := Nat.mod_lt n hp.pos
  have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
  have hm_eq : m = p * (n / p + 1) := by
    have hmul : p * (n / p + 1) = p * (n / p) + p := Nat.mul_succ p (n / p)
    omega
  have hm_mem : m ∈ Finset.Ico (n + 1) (n + p + 1) := by
    rw [Finset.mem_Ico]
    omega
  refine Finset.sum_eq_single_of_mem m hm_mem fun k hk hkm ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hndvd : ¬ p ∣ k := by
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · have hlo : p * (n / p) < k := by omega
      exact Nat.not_dvd_of_lt_of_lt_mul_succ hlo (by omega)
    · have hlo : p * (n / p + 1) < k := by omega
      have hmul2 : p * (n / p + 1 + 1) = p * (n / p + 1) + p := Nat.mul_succ p (n / p + 1)
      exact Nat.not_dvd_of_lt_of_lt_mul_succ hlo (by omega)
  have hval : padicValNat p k = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hndvd
  rw [hval, mul_zero]

/-- Additive form of the exact formula for `padicValNat p (Nat.hyperfactorial n)`. -/
theorem padicValNat_hyperfactorial_add_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (Nat.hyperfactorial n) +
        p * ∑ i ∈ Finset.Icc 1 (n / p - 1), padicValNat p (p * i)! =
      p * (n / p) * padicValNat p n ! := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n p with hlt | hle
    · have hdiv0 : n / p = 0 := Nat.div_eq_of_lt hlt
      have hhf0 : padicValNat p (Nat.hyperfactorial n) = 0 := by
        rw [padicValNat_hyperfactorial_eq_sum hp n]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hndvd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk.1 (lt_of_le_of_lt hk.2 hlt)
        have hval : padicValNat p k = 0 := by
          rw [Nat.padicValNat_def]
          exact multiplicity_eq_zero_of_not_dvd hndvd
        rw [hval, mul_zero]
      rw [hhf0, hdiv0]
      simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hle
      have hk_lt : k < k + p := Nat.lt_add_of_pos_right hp.pos
      have hih := ih k hk_lt
      have hadd_prime := padicValNat_hyperfactorial_add_prime hp k
      have hstep := padicValNat_factorial_step hp k
      set q := k / p
      have hmod : k % p < p := Nat.mod_lt k hp.pos
      have hdiv : p * q + k % p = k := Nat.div_add_mod k p
      have hm_eq : k + (p - k % p) = p * (q + 1) := by
        have hmul : p * (q + 1) = p * q + p := Nat.mul_succ p q
        omega
      have hm_sub : k + (p - k % p) - p = p * q := by omega
      have hkp_div : (k + p) / p = q + 1 := Nat.add_div_right k hp.pos
      have hfact_k : padicValNat p (p * q)! = padicValNat p k ! := by
        rw [Nat.padicValNat_def, Nat.padicValNat_def]
        exact @multiplicity_mul_div_factorial p k ⟨hp⟩
      have hfact_kp : padicValNat p (p * (q + 1))! = padicValNat p (k + p)! := by
        have h1 := @multiplicity_mul_div_factorial p (k + p) ⟨hp⟩
        rw [hkp_div, ← Nat.padicValNat_def, ← Nat.padicValNat_def] at h1
        exact h1
      rw [hm_sub, hm_eq, hfact_k, hfact_kp] at hstep
      have hsum_split :
          ∑ i ∈ Finset.Icc 1 ((k + p) / p - 1), padicValNat p (p * i)! =
            (∑ i ∈ Finset.Icc 1 (q - 1), padicValNat p (p * i)!) + padicValNat p k ! := by
        rw [hkp_div, Nat.add_sub_cancel]
        rcases eq_or_ne q 0 with hq0 | hq0
        · have hk0 : padicValNat p k ! = 0 := by
            rw [← hfact_k, hq0, mul_zero, Nat.factorial_zero, Nat.padicValNat_def]
            exact multiplicity_one_right
          rw [hq0, hk0]
          simp
        · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
          have hsub_add : q - 1 + 1 = q := Nat.sub_add_cancel hq1
          rw [← Finset.Ico_add_one_right_eq_Icc 1 q, ← Finset.Ico_add_one_right_eq_Icc 1 (q - 1),
            hsub_add, Finset.sum_Ico_succ_top hq1, hfact_k]
      rw [hadd_prime, hm_eq, hsum_split, hkp_div]
      calc
        padicValNat p (Nat.hyperfactorial k) +
            p * (q + 1) * padicValNat p (p * (q + 1)) +
            p * ((∑ i ∈ Finset.Icc 1 (q - 1), padicValNat p (p * i)!) + padicValNat p k !)
          = (padicValNat p (Nat.hyperfactorial k) +
              p * ∑ i ∈ Finset.Icc 1 (q - 1), padicValNat p (p * i)!) +
              p * (q + 1) * padicValNat p (p * (q + 1)) + p * padicValNat p k ! := by ring
        _ = p * q * padicValNat p k ! + p * (q + 1) * padicValNat p (p * (q + 1)) +
              p * padicValNat p k ! := by rw [hih]
        _ = p * (q + 1) * (padicValNat p (p * (q + 1)) + padicValNat p k !) := by ring
        _ = p * (q + 1) * padicValNat p (k + p)! := by rw [← hstep]

/-- Inequality ensuring no underflow in the truncated natural-number subtraction of the exact
hyperfactorial valuation formula. -/
theorem sum_padicValNat_factorial_mul_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p * ∑ i ∈ Finset.Icc 1 (n / p - 1), padicValNat p (p * i)! ≤
      p * (n / p) * padicValNat p n ! := by
  have h := padicValNat_hyperfactorial_add_eq hp n
  omega

/-- Exact formula for `padicValNat p (Nat.hyperfactorial n)` in terms of `padicValNat p n !`
and `∑ i ∈ Finset.Icc 1 (n / p - 1), padicValNat p (p * i)!`. -/
theorem padicValNat_hyperfactorial_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (Nat.hyperfactorial n) =
      p * (n / p) * padicValNat p n ! -
        p * ∑ i ∈ Finset.Icc 1 (n / p - 1), padicValNat p (p * i)! :=
  eq_tsub_of_add_eq (padicValNat_hyperfactorial_add_eq hp n)

/-- Integer-cast form of the exact formula for `padicValNat p (Nat.hyperfactorial n)`. -/
theorem intCast_padicValNat_hyperfactorial_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (padicValNat p (Nat.hyperfactorial n) : ℤ) =
      (p : ℤ) * (n / p : ℕ) * padicValNat p n ! -
        (p : ℤ) * ∑ i ∈ Finset.Icc 1 (n / p - 1), (padicValNat p (p * i)! : ℤ) := by
  have hz := congrArg (Nat.cast : ℕ → ℤ) (padicValNat_hyperfactorial_add_eq hp n)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at hz
  exact eq_sub_of_add_eq hz

/-! ### Section 3: Expansion of de Polignac's formula -/

private def pnatRangeFinset (b : ℕ) : Finset ℕ+ :=
  (Finset.range b).map ⟨Nat.succPNat, Nat.succPNat_injective⟩

private lemma lt_of_notMem_pnatRangeFinset {b : ℕ} {k : ℕ+} (hk : k ∉ pnatRangeFinset b) :
    b < (k : ℕ) := by
  rw [pnatRangeFinset, Finset.mem_map] at hk
  push Not at hk
  have hmem := hk k.natPred
  rw [Finset.mem_range] at hmem
  have hk_eq : k.natPred.succPNat = k := PNat.succPNat_natPred k
  have hnot : ¬ k.natPred < b := fun h ↦ hmem h hk_eq
  have hpred : k.natPred = (k : ℕ) - 1 := rfl
  have hk_pos : 0 < (k : ℕ) := k.pos
  omega

/-- Summability of `k ↦ n / p ^ (k : ℕ)` over `ℕ+`. -/
theorem summable_div_pow_pnat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Summable (fun k : ℕ+ ↦ n / p ^ (k : ℕ)) := by
  refine summable_of_ne_finset_zero (s := pnatRangeFinset (Nat.log p n)) fun k hk ↦ ?_
  have hlog : Nat.log p n < (k : ℕ) := lt_of_notMem_pnatRangeFinset hk
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt hlog)

/-- Summability of `k ↦ i / p ^ ((k : ℕ) - 1)` over `ℕ+`. -/
theorem summable_div_pow_sub_one_pnat {p : ℕ} (hp : p.Prime) (i : ℕ) :
    Summable (fun k : ℕ+ ↦ i / p ^ ((k : ℕ) - 1)) := by
  refine summable_of_ne_finset_zero (s := pnatRangeFinset (Nat.log p i + 1)) fun k hk ↦ ?_
  have hlog : Nat.log p i + 1 < (k : ℕ) := lt_of_notMem_pnatRangeFinset hk
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt (by omega))

/-- De Polignac's (Legendre's) infinite series formula
`padicValNat p n ! = ∑' k : ℕ+, n / p ^ k`. -/
theorem padicValNat_factorial_eq_tsum_pnat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n ! = ∑' k : ℕ+, n / p ^ (k : ℕ) := by
  have hzero : ∀ k ∉ pnatRangeFinset (Nat.log p n), n / p ^ (k : ℕ) = 0 := fun k hk ↦
    Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt (lt_of_notMem_pnatRangeFinset hk))
  rw [tsum_eq_sum hzero, pnatRangeFinset, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succPNat_coe]
  have hsum : (∑ x ∈ Finset.range (Nat.log p n), n / p ^ x.succ) =
      ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ k := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, Nat.succ_eq_add_one]
  rw [hsum, Nat.padicValNat_def]
  exact @multiplicity_factorial p n (Nat.log p n + 1) ⟨hp⟩ (Nat.lt_add_one (Nat.log p n))

private lemma mul_div_pow_pnat {p : ℕ} (hp : p.Prime) (i : ℕ) (k : ℕ+) :
    (p * i) / p ^ (k : ℕ) = i / p ^ ((k : ℕ) - 1) := by
  have hk : (k : ℕ) = ((k : ℕ) - 1) + 1 := (Nat.sub_add_cancel k.pos).symm
  have hp_eq : p ^ (k : ℕ) = p * p ^ ((k : ℕ) - 1) := by
    nth_rw 1 [hk]
    rw [pow_succ']
  rw [hp_eq, Nat.mul_div_mul_left i _ hp.pos]

/-- Intermediate de Polignac expansion of `padicValNat p (Nat.hyperfactorial n)` with
`(p * i) / p ^ k` terms inside the inner infinite sum. -/
theorem padicValNat_hyperfactorial_eq_tsum_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (Nat.hyperfactorial n) =
      p * (n / p) * (∑' k : ℕ+, n / p ^ (k : ℕ)) -
        p * ∑ i ∈ Finset.Icc 1 (n / p - 1), ∑' k : ℕ+, (p * i) / p ^ (k : ℕ) := by
  rw [padicValNat_hyperfactorial_eq hp n, padicValNat_factorial_eq_tsum_pnat hp n]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact padicValNat_factorial_eq_tsum_pnat hp (p * i)

/-- De Polignac infinite-sum formula for `padicValNat p (Nat.hyperfactorial n)` over `ℕ+`. -/
theorem padicValNat_hyperfactorial_eq_tsum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (Nat.hyperfactorial n) =
      p * (n / p) * (∑' k : ℕ+, n / p ^ (k : ℕ)) -
        p * ∑ i ∈ Finset.Icc 1 (n / p - 1), ∑' k : ℕ+, i / p ^ ((k : ℕ) - 1) := by
  rw [padicValNat_hyperfactorial_eq_tsum_mul hp n]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine tsum_congr fun k ↦ ?_
  exact mul_div_pow_pnat hp i k

/-- Additive form of the de Polignac infinite-sum formula for `padicValNat p (Nat.hyperfactorial n)`
over `ℕ+`. -/
theorem padicValNat_hyperfactorial_add_tsum_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (Nat.hyperfactorial n) +
        p * ∑ i ∈ Finset.Icc 1 (n / p - 1), ∑' k : ℕ+, i / p ^ ((k : ℕ) - 1) =
      p * (n / p) * (∑' k : ℕ+, n / p ^ (k : ℕ)) := by
  have h := padicValNat_hyperfactorial_add_eq hp n
  rw [padicValNat_factorial_eq_tsum_pnat hp n] at h
  have hsum :
      ∑ i ∈ Finset.Icc 1 (n / p - 1), padicValNat p (p * i)! =
        ∑ i ∈ Finset.Icc 1 (n / p - 1), ∑' k : ℕ+, i / p ^ ((k : ℕ) - 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [padicValNat_factorial_eq_tsum_pnat hp (p * i)]
    exact tsum_congr fun k ↦ mul_div_pow_pnat hp i k
  rwa [hsum] at h

/-- De Polignac infinite-sum formula for `padicValNat p (Nat.hyperfactorial n)` re-indexed over
`ℕ`. -/
theorem padicValNat_hyperfactorial_eq_tsum_nat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (Nat.hyperfactorial n) =
      p * (n / p) * (∑' k : ℕ, n / p ^ (k + 1)) -
        p * ∑ i ∈ Finset.Icc 1 (n / p - 1), ∑' k : ℕ, i / p ^ k := by
  rw [padicValNat_hyperfactorial_eq_tsum hp n]
  have hn_eq : ∑' k : ℕ, n / p ^ (k + 1) = ∑' k : ℕ+, n / p ^ (k : ℕ) := by
    simpa [Equiv.pnatEquivNat] using
      Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun k : ℕ+ ↦ n / p ^ (k : ℕ))
  rw [hn_eq]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [Equiv.pnatEquivNat] using
    (Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun k : ℕ+ ↦ i / p ^ ((k : ℕ) - 1))).symm

/-! ### Numerical evaluations from the paper -/

private lemma padicValNat_hyperfactorial_mul_add {p : ℕ} (hp : p.Prime) (q r : ℕ) (hr : r < p) :
    padicValNat p (Nat.hyperfactorial (p * q + r)) =
      padicValNat p (Nat.hyperfactorial (p * q)) := by
  rw [padicValNat_hyperfactorial_eq_sum hp (p * q + r),
    padicValNat_hyperfactorial_eq_sum hp (p * q)]
  simp_rw [← Finset.Ico_add_one_right_eq_Icc]
  have h1 : 1 ≤ p * q + 1 := Nat.le_add_left 1 (p * q)
  have h2 : p * q + 1 ≤ p * q + r + 1 := by omega
  rw [← Finset.sum_Ico_consecutive (fun k ↦ k * padicValNat p k) h1 h2, add_eq_left]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hmul : p * (q + 1) = p * q + p := Nat.mul_succ p q
  have hlo : p * q < k := by omega
  have hndvd : ¬ p ∣ k := Nat.not_dvd_of_lt_of_lt_mul_succ hlo (by omega)
  have hval : padicValNat p k = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hndvd
  rw [hval, mul_zero]

private lemma padicValNat_hyperfactorial_mul {p : ℕ} (hp : p.Prime) (q : ℕ) :
    padicValNat p (Nat.hyperfactorial (p * q)) =
      p * (q * (q + 1) / 2) + p * padicValNat p (Nat.hyperfactorial q) := by
  rw [padicValNat_hyperfactorial_eq_sum hp (p * q), padicValNat_hyperfactorial_eq_sum hp q]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p * q)) (fun k ↦ p ∣ k)
    (fun k ↦ k * padicValNat p k)]
  have hnot :
      ∑ k ∈ (Finset.Icc 1 (p * q)).filter (fun k ↦ ¬ p ∣ k), k * padicValNat p k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hndvd : ¬ p ∣ k := (Finset.mem_filter.mp hk).2
    have hval : padicValNat p k = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hndvd
    rw [hval, mul_zero]
  rw [hnot, add_zero]
  have hfilt : (Finset.Icc 1 (p * q)).filter (fun k ↦ p ∣ k) =
      (Finset.Icc 1 q).image (fun i ↦ p * i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkpq⟩, ⟨i, rfl⟩⟩
      refine ⟨i, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le Nat.zero_lt_one hk1)
      · exact Nat.le_of_mul_le_mul_left hkpq hp.pos
    · rintro ⟨i, ⟨hi1, hiq⟩, rfl⟩
      refine ⟨⟨?_, Nat.mul_le_mul_left p hiq⟩, dvd_mul_right p i⟩
      exact Nat.mul_pos hp.pos hi1
  rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ hp.ne_zero hab)]
  have hterm : ∀ i ∈ Finset.Icc 1 q,
      (p * i) * padicValNat p (p * i) = p * i + p * (i * padicValNat p i) := by
    intro i hi
    have hi0 : i ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hi).1
    have hval : padicValNat p (p * i) = padicValNat p i + 1 := by
      rw [Nat.padicValNat_def, Nat.padicValNat_def]
      exact @multiplicity_base_mul p i hp.one_lt hi0
    rw [hval]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [← Finset.Ico_add_one_right_eq_Icc 1 q]
  have hrange : (∑ i ∈ Finset.range (q + 1), i) = 0 + ∑ i ∈ Finset.Ico 1 (q + 1), i := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ q) (fun i ↦ i)
  rw [Finset.sum_range_id (q + 1), Nat.add_sub_cancel, zero_add] at hrange
  rw [← hrange, mul_comm q (q + 1)]

private lemma padicValNat_hyperfactorial_of_lt {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    padicValNat p (Nat.hyperfactorial n) = 0 := by
  have ha := padicValNat_hyperfactorial_mul_add hp 0 n hn
  simp only [mul_zero, zero_add] at ha
  rw [ha, Nat.hyperfactorial_zero, Nat.padicValNat_def]
  exact multiplicity_one_right

/-- Exact `2`-adic valuation of `Nat.hyperfactorial 10`:
`padicValNat 2 (Nat.hyperfactorial 10) = 50`. -/
theorem padicValNat_two_hyperfactorial_10 : padicValNat 2 (Nat.hyperfactorial 10) = 50 := by
  have hp : Nat.Prime 2 := by decide
  have h1 : padicValNat 2 (Nat.hyperfactorial 1) = 0 :=
    padicValNat_hyperfactorial_of_lt hp (by decide)
  have h2 : padicValNat 2 (Nat.hyperfactorial 2) = 2 := by
    have hm := padicValNat_hyperfactorial_mul hp 1
    rw [mul_one, h1] at hm
    exact hm
  have h5 : padicValNat 2 (Nat.hyperfactorial 5) = 10 := by
    have ha :
        padicValNat 2 (Nat.hyperfactorial 5) = padicValNat 2 (Nat.hyperfactorial (2 * 2)) :=
      padicValNat_hyperfactorial_mul_add hp 2 1 (by decide)
    have hm := padicValNat_hyperfactorial_mul hp 2
    rw [ha, hm, h2]
  have hm := padicValNat_hyperfactorial_mul hp 5
  rw [show 2 * 5 = 10 by decide, h5] at hm
  exact hm

/-- Exact `5`-adic valuation of `Nat.hyperfactorial 60`:
`padicValNat 5 (Nat.hyperfactorial 60) = 465`. -/
theorem padicValNat_five_hyperfactorial_60 : padicValNat 5 (Nat.hyperfactorial 60) = 465 := by
  have hp : Nat.Prime 5 := by decide
  have h2 : padicValNat 5 (Nat.hyperfactorial 2) = 0 :=
    padicValNat_hyperfactorial_of_lt hp (by decide)
  have h12 : padicValNat 5 (Nat.hyperfactorial 12) = 15 := by
    have ha :
        padicValNat 5 (Nat.hyperfactorial 12) = padicValNat 5 (Nat.hyperfactorial (5 * 2)) :=
      padicValNat_hyperfactorial_mul_add hp 2 2 (by decide)
    have hm := padicValNat_hyperfactorial_mul hp 2
    rw [ha, hm, h2]
  have hm := padicValNat_hyperfactorial_mul hp 12
  rw [show 5 * 12 = 60 by decide, h12] at hm
  exact hm

/-- Exact `5`-power divisibility bounds for `Nat.hyperfactorial 60`:
`5 ^ 465 ∣ Nat.hyperfactorial 60 ∧ ¬ 5 ^ 466 ∣ Nat.hyperfactorial 60`. -/
theorem five_pow_465_dvd_hyperfactorial_60 :
    5 ^ 465 ∣ Nat.hyperfactorial 60 ∧ ¬ 5 ^ 466 ∣ Nat.hyperfactorial 60 := by
  have hp : Nat.Prime 5 := by decide
  refine ⟨?_, ?_⟩
  · rw [pow_dvd_hyperfactorial_iff hp, padicValNat_five_hyperfactorial_60]
  · rw [pow_dvd_hyperfactorial_iff hp, padicValNat_five_hyperfactorial_60]
    decide

/-- Exact `7`-adic valuation of `Nat.hyperfactorial 1000`:
`padicValNat 7 (Nat.hyperfactorial 1000) = 82390`. -/
theorem padicValNat_seven_hyperfactorial_1000 :
    padicValNat 7 (Nat.hyperfactorial 1000) = 82390 := by
  have hp : Nat.Prime 7 := by decide
  have h2 : padicValNat 7 (Nat.hyperfactorial 2) = 0 :=
    padicValNat_hyperfactorial_of_lt hp (by decide)
  have h20 : padicValNat 7 (Nat.hyperfactorial 20) = 21 := by
    have ha :
        padicValNat 7 (Nat.hyperfactorial 20) = padicValNat 7 (Nat.hyperfactorial (7 * 2)) :=
      padicValNat_hyperfactorial_mul_add hp 2 6 (by decide)
    have hm := padicValNat_hyperfactorial_mul hp 2
    rw [ha, hm, h2]
  have h142 : padicValNat 7 (Nat.hyperfactorial 142) = 1617 := by
    have ha :
        padicValNat 7 (Nat.hyperfactorial 142) = padicValNat 7 (Nat.hyperfactorial (7 * 20)) :=
      padicValNat_hyperfactorial_mul_add hp 20 2 (by decide)
    have hm := padicValNat_hyperfactorial_mul hp 20
    rw [ha, hm, h20]
  have ha :
      padicValNat 7 (Nat.hyperfactorial 1000) = padicValNat 7 (Nat.hyperfactorial (7 * 142)) :=
    padicValNat_hyperfactorial_mul_add hp 142 6 (by decide)
  have hm := padicValNat_hyperfactorial_mul hp 142
  rw [ha, hm, h142]

end Papers.arxiv_2109_05616

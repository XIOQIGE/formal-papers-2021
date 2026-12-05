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
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import Papers.arxiv_2109_05616.ExactFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Analysis of the $p$-adic Valuation of a Hyperfactorial

This module formalizes Section 4 of Luca Onnis's paper *"On the $p$-adic valuation of a
hyperfactorial"* (`arXiv:2109.05616`).

Starting from Legendre's base-$p$ digit-sum identity $(p - 1) v_p(n!) + s_p(n) = n$, we establish
the logarithmic remainder bound $v_p(n!) = \frac{n}{p - 1} + O(\log_p n)$ and the asymptotic
equivalence $v_p(n!) \sim \frac{n}{p - 1}$ as $n \to \infty$ (Lemma 1). Combining this bound with
the exact factorial-sum formula from Section 2 yields an explicit quantitative error estimate
$$
  \left|v_p(H_f(n)) - \frac{n^2}{2(p - 1)}\right| \le (4p + 2)(n + 1)(\lfloor \log_p n \rfloor + 1)
$$
valid for all $n \in \mathbb{N}$, from which Theorem 2 follows:
$$
  v_p(H_f(n)) \sim \frac{n^2}{2(p - 1)} \sim \frac{n(n + p)}{2(p - 1)} \qquad (n \to \infty).
$$
We then deduce the positivity $v_p(H_f(n)) > 0$ for $n \ge p$, the ratio limits
$\lim_{n \to \infty} \frac{v_p(n!)}{v_p(H_f(n))} = 0$ and
$\lim_{n \to \infty} \frac{v_p(n!)^2}{v_p(H_f(n))} = \frac{2}{p - 1}$, and the asymptotic
equivalences $v_p(n!) \sim \sqrt{\frac{2}{p - 1} v_p(H_f(n))}$ and
$v_p(H_f(n)) \sim \frac{(p - 1) v_p(n!)^2}{2}$.

## Main declarations

* `padicValNat_factorial_sub_isBigO_logb`, `padicValNat_factorial_isEquivalent`,
  `padicValNat_factorial_isEquivalent_add_isBigO`: Lemma 1, giving the $O(\log_p n)$ remainder
  bound and asymptotic equivalence $v_p(n!) \sim \frac{n}{p - 1}$ as $n \to \infty$.
* `abs_padicValNat_hyperfactorial_sub_sq_div_le`, `padicValNat_hyperfactorial_isEquivalent_sq`,
  `padicValNat_hyperfactorial_isEquivalent`: explicit quantitative error bound for $v_p(H_f(n))$
  and Theorem 2, $v_p(H_f(n)) \sim \frac{n^2}{2(p - 1)} \sim \frac{n(n + p)}{2(p - 1)}$.
* `pos_padicValNat_hyperfactorial_of_le`: positivity of `padicValNat p (Nat.hyperfactorial n)`
  whenever $p \le n$.
* `tendsto_padicValNat_factorial_div_hyperfactorial`,
  `tendsto_padicValNat_factorial_sq_div_hyperfactorial`: asymptotic ratio limits comparing
  $v_p(n!)$ and $v_p(n!)^2$ against $v_p(H_f(n))$.
* `padicValNat_factorial_isEquivalent_sqrt_hyperfactorial`,
  `padicValNat_hyperfactorial_isEquivalent_factorial_sq`: square-root and quadratic asymptotic
  equivalences relating $v_p(n!)$ and $v_p(H_f(n))$.

## Source correspondence

* Section 4.1 (Lemma 1): `padicValNat_factorial_sub_isBigO_logb`,
  `padicValNat_factorial_isEquivalent`, `padicValNat_factorial_isEquivalent_add_isBigO`.
* Section 4.2 (Theorem 2): `abs_padicValNat_hyperfactorial_sub_sq_div_le`,
  `padicValNat_hyperfactorial_isEquivalent_sq`, `padicValNat_hyperfactorial_isEquivalent`.
* Section 4 (Ratio limits and square-root / quadratic equivalences):
  `pos_padicValNat_hyperfactorial_of_le`, `tendsto_padicValNat_factorial_div_hyperfactorial`,
  `tendsto_padicValNat_factorial_sq_div_hyperfactorial`,
  `padicValNat_factorial_isEquivalent_sqrt_hyperfactorial`,
  `padicValNat_hyperfactorial_isEquivalent_factorial_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_05616

open Filter Asymptotics Topology
open scoped Nat

/-! ### Section 4.1: Lemma 1 (Asymptotic behavior of `v_p(n!)`) -/

private lemma list_sum_le_mul_length (l : List ℕ) (b : ℕ) (hb : ∀ d ∈ l, d ≤ b) :
    l.sum ≤ b * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.length_cons, Nat.mul_succ, add_comm (b * t.length)]
    exact add_le_add (hb a List.mem_cons_self) (ih fun d hd ↦ hb d (List.mem_cons_of_mem a hd))

private lemma abs_padicValNat_factorial_sub_div_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    |(padicValNat p m ! : ℝ) - (m : ℝ) / ((p : ℝ) - 1)| ≤ (Nat.log p m : ℝ) + 1 := by
  have hp1_nat : 1 ≤ p := hp.one_lt.le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hleg :
      (((p - 1) * padicValNat p m ! + (p.digits m).sum : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.sub_one_mul_padicValNat_factorial_add_sum_digits hp m
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1_nat, Nat.cast_one] at hleg
  have hdiff :
      (padicValNat p m ! : ℝ) - (m : ℝ) / ((p : ℝ) - 1) =
        -(((p.digits m).sum : ℝ) / ((p : ℝ) - 1)) := by
    field_simp
    linarith
  rw [hdiff, abs_neg, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hp1_pos]
  have hdig_lt : ∀ d ∈ p.digits m, d ≤ p - 1 := fun d hd ↦
    Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hd)
  have hsum_le : (p.digits m).sum ≤ (p - 1) * (p.digits m).length :=
    list_sum_le_mul_length (p.digits m) (p - 1) hdig_lt
  have hlen_le : (p.digits m).length ≤ Nat.log p m + 1 := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [Nat.length_digits p m hp.one_lt hm0]
  have hsum_bound : (p.digits m).sum ≤ (p - 1) * (Nat.log p m + 1) :=
    hsum_le.trans (Nat.mul_le_mul_left (p - 1) hlen_le)
  have hsum_real : ((p.digits m).sum : ℝ) ≤ ((p : ℝ) - 1) * ((Nat.log p m : ℝ) + 1) := by
    have hcast : (((p.digits m).sum : ℕ) : ℝ) ≤ (((p - 1) * (Nat.log p m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_bound
    rw [Nat.cast_mul, Nat.cast_sub hp1_nat, Nat.cast_one, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  rw [div_le_iff₀ hp1_pos]
  linarith

private lemma natLog_add_one_le_two_mul_logb {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (Nat.log p n : ℝ) + 1 ≤ 2 * Real.logb p n := by
  have hn_pos : 0 < n := lt_of_lt_of_le hp.pos hpn
  have hlog_ge : 1 ≤ Nat.log p n :=
    Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
  have hpow_le : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p hn_pos.ne'
  have hrpow_le : (p : ℝ) ^ (Nat.log p n : ℝ) ≤ (n : ℝ) := by
    have hcast : ((p ^ Nat.log p n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpow_le
    rwa [Nat.cast_pow, ← Real.rpow_natCast] at hcast
  have hp_gt_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hle_logb : (Nat.log p n : ℝ) ≤ Real.logb p n :=
    (Real.le_logb_iff_rpow_le hp_gt_real hn_pos_real).mpr hrpow_le
  have hlog_real : (1 : ℝ) ≤ (Nat.log p n : ℝ) := by exact_mod_cast hlog_ge
  linarith

/-- Logarithmic remainder bound for factorial valuations: for any prime `p`,
`(padicValNat p n ! : ℝ) - n / (p - 1) = O(Real.logb p n)` as `n → ∞`. -/
theorem padicValNat_factorial_sub_isBigO_logb {p : ℕ} (hp : p.Prime) :
    (fun n : ℕ ↦ (padicValNat p n ! : ℝ) - (n : ℝ) / ((p : ℝ) - 1)) =O[atTop]
      (fun n : ℕ ↦ Real.logb p n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop p] with n hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by
    have h1n : 1 ≤ n := le_trans hp.one_lt.le hn
    exact_mod_cast h1n
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogb_nonneg : 0 ≤ Real.logb p n := Real.logb_nonneg hp_gt h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogb_nonneg]
  exact (abs_padicValNat_factorial_sub_div_le hp n).trans (natLog_add_one_le_two_mul_logb hp hn)

/-- Asymptotic equivalence for factorial valuations: for any prime `p`,
`padicValNat p n ! ~[atTop] n / (p - 1)`. -/
theorem padicValNat_factorial_isEquivalent {p : ℕ} (hp : p.Prime) :
    (fun n : ℕ ↦ (padicValNat p n ! : ℝ)) ~[atTop] (fun n : ℕ ↦ (n : ℝ) / ((p : ℝ) - 1)) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hlogb_o : (fun n : ℕ ↦ Real.logb p n) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    (Real.isLittleO_logb_id_atTop (b := (p : ℝ))).comp_tendsto tendsto_natCast_atTop_atTop
  have hn_O : (fun n : ℕ ↦ (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) / ((p : ℝ) - 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(p : ℝ) - 1, Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hp1_pos,
      mul_div_cancel₀ _ hp1_pos.ne']
  exact (padicValNat_factorial_sub_isBigO_logb hp).trans_isLittleO (hlogb_o.trans_isBigO hn_O)

/-- Combined remainder-asymptotic form for factorial valuations: there exists
`err = O(Real.logb p n)` such that `padicValNat p n ! ~[atTop] n / (p - 1) + err n`. -/
theorem padicValNat_factorial_isEquivalent_add_isBigO {p : ℕ} (hp : p.Prime) :
    ∃ err : ℕ → ℝ, err =O[atTop] (fun n : ℕ ↦ Real.logb p n) ∧
      (fun n : ℕ ↦ (padicValNat p n ! : ℝ)) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) / ((p : ℝ) - 1) + err n) := by
  refine ⟨fun n : ℕ ↦ (padicValNat p n ! : ℝ) - (n : ℝ) / ((p : ℝ) - 1),
    padicValNat_factorial_sub_isBigO_logb hp, ?_⟩
  simp only [add_sub_cancel]
  exact IsEquivalent.refl

/-! ### Section 4.2: Theorem 2 (Asymptotic behavior of `v_p(H_f(n))`) -/

private lemma two_mul_sum_Icc_real (q : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 (q - 1), (i : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
  rcases q with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    have hnat : 2 * ∑ i ∈ Finset.Icc 1 k, i = k * (k + 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      have hrange : (∑ i ∈ Finset.range (k + 1), i) =
          0 + ∑ i ∈ Finset.Ico 1 (k + 1), i := by
        rw [Finset.range_eq_Ico]
        exact Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k) (fun i ↦ i)
      rw [Finset.sum_range_id (k + 1), Nat.add_sub_cancel, zero_add] at hrange
      rw [← hrange, mul_comm (k + 1) k, Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd]
    have hcast : ((2 * ∑ i ∈ Finset.Icc 1 k, i : ℕ) : ℝ) = ((k * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith

private lemma mul_sum_padicValNat_mul_eq (p q : ℕ) {d : ℝ} (hd : d ≠ 0) :
    (p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), (padicValNat p (p * i)! : ℝ) =
      (p : ℝ) ^ 2 * ((q : ℝ) * ((q : ℝ) - 1)) / (2 * d) +
        (p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1),
          ((padicValNat p (p * i)! : ℝ) - ((p * i : ℕ) : ℝ) / d) := by
  have hval_pi : ∀ i : ℕ,
      (padicValNat p (p * i)! : ℝ) =
        (p : ℝ) * (i : ℝ) / d + ((padicValNat p (p * i)! : ℝ) - ((p * i : ℕ) : ℝ) / d) := by
    intro i
    rw [Nat.cast_mul]
    ring
  have hcongr :
      (∑ i ∈ Finset.Icc 1 (q - 1), (padicValNat p (p * i)! : ℝ)) =
        ∑ i ∈ Finset.Icc 1 (q - 1),
          ((p : ℝ) * (i : ℝ) / d +
            ((padicValNat p (p * i)! : ℝ) - ((p * i : ℕ) : ℝ) / d)) :=
    Finset.sum_congr rfl fun i _ ↦ hval_pi i
  rw [hcongr, Finset.sum_add_distrib, mul_add]
  congr 1
  have hfactor :
      (∑ i ∈ Finset.Icc 1 (q - 1), (p : ℝ) * (i : ℝ) / d) =
        ((p : ℝ) / d) * ∑ i ∈ Finset.Icc 1 (q - 1), (i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfactor]
  have h2sum := two_mul_sum_Icc_real q
  field_simp
  linear_combination (p : ℝ) ^ 2 * h2sum

private lemma abs_rem_le (p q n : ℕ) {d L N : ℝ} (hd_ge : 1 ≤ d) (hL_ge : 1 ≤ L)
    (hn_N : (n : ℝ) ≤ N) (hpq_le : (p : ℝ) * (q : ℝ) ≤ (n : ℝ))
    (hn_lt : (n : ℝ) < (p : ℝ) * (q : ℝ) + (p : ℝ)) :
    |((p : ℝ) * ((p : ℝ) * (q : ℝ)) - ((n : ℝ) - (p : ℝ) * (q : ℝ)) ^ 2) / (2 * d)| ≤
      (p : ℝ) * N * L := by
  have h2d_pos : 0 < 2 * d := by linarith
  have h2d_ge : 1 ≤ 2 * d := by linarith
  rw [abs_div, abs_of_pos h2d_pos]
  have hpq_nn : 0 ≤ (p : ℝ) * (q : ℝ) := by positivity
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have h1 : (p : ℝ) * ((p : ℝ) * (q : ℝ)) ≤ (p : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hpq_le hp_nn
  have hdiff_nn : 0 ≤ (n : ℝ) - (p : ℝ) * (q : ℝ) := by linarith
  have hdiff_le_p : (n : ℝ) - (p : ℝ) * (q : ℝ) ≤ (p : ℝ) := by linarith
  have hdiff_le_n : (n : ℝ) - (p : ℝ) * (q : ℝ) ≤ (n : ℝ) := by linarith
  have hsq_le : ((n : ℝ) - (p : ℝ) * (q : ℝ)) ^ 2 ≤ (p : ℝ) * (n : ℝ) := by
    rw [sq]
    exact mul_le_mul hdiff_le_p hdiff_le_n hdiff_nn hp_nn
  have hnum_abs :
      |(p : ℝ) * ((p : ℝ) * (q : ℝ)) - ((n : ℝ) - (p : ℝ) * (q : ℝ)) ^ 2| ≤
        (p : ℝ) * (n : ℝ) := by
    have h1_nn : 0 ≤ (p : ℝ) * ((p : ℝ) * (q : ℝ)) := by positivity
    have hsq_nn : 0 ≤ ((n : ℝ) - (p : ℝ) * (q : ℝ)) ^ 2 := sq_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv_le :
      |(p : ℝ) * ((p : ℝ) * (q : ℝ)) - ((n : ℝ) - (p : ℝ) * (q : ℝ)) ^ 2| / (2 * d) ≤
        (p : ℝ) * (n : ℝ) :=
    (div_le_self (abs_nonneg _) h2d_ge).trans hnum_abs
  have hN_nn : 0 ≤ N := le_trans (Nat.cast_nonneg n) hn_N
  have hpn_le : (p : ℝ) * (n : ℝ) ≤ (p : ℝ) * N * L := by
    have h1' : (p : ℝ) * (n : ℝ) ≤ (p : ℝ) * N :=
      mul_le_mul_of_nonneg_left hn_N hp_nn
    have h2' : (p : ℝ) * N ≤ (p : ℝ) * N * L :=
      le_mul_of_one_le_right (mul_nonneg hp_nn hN_nn) hL_ge
    exact h1'.trans h2'
  exact hdiv_le.trans hpn_le

/-- Explicit quantitative error bound for the hyperfactorial valuation: for any prime `p` and
every `n : ℕ`,
`|(padicValNat p (Nat.hyperfactorial n) : ℝ) - n ^ 2 / (2 * (p - 1))| ≤`
`(4 * p + 2) * (n + 1) * (Nat.log p n + 1)`. -/
theorem abs_padicValNat_hyperfactorial_sub_sq_div_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    |(padicValNat p (Nat.hyperfactorial n) : ℝ) -
        (n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1))| ≤
      ((4 * p + 2 : ℕ) : ℝ) * ((n : ℝ) + 1) * ((Nat.log p n : ℝ) + 1) := by
  set q := n / p
  set d : ℝ := (p : ℝ) - 1
  set L : ℝ := (Nat.log p n : ℝ) + 1
  set N : ℝ := (n : ℝ) + 1
  have hd_ge : 1 ≤ d := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hd_pos : 0 < d := by linarith
  have hL_ge : 1 ≤ L := by
    have hlog_nn : (0 : ℝ) ≤ (Nat.log p n : ℝ) := Nat.cast_nonneg _
    linarith
  have hN_ge : 1 ≤ N := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith
  have hpq_le : p * q ≤ n := Nat.mul_div_le n p
  have hn_lt : n < p * q + p := by
    have h := Nat.lt_mul_div_succ n hp.pos
    rw [Nat.mul_add, mul_one] at h
    exact h
  have hpq_real_le : (p : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpq_le
  have hn_real_lt : (n : ℝ) < (p : ℝ) * (q : ℝ) + (p : ℝ) := by
    have h : ((n : ℕ) : ℝ) < ((p * q + p : ℕ) : ℝ) := by exact_mod_cast hn_lt
    rw [Nat.cast_add, Nat.cast_mul] at h
    exact h
  have hint := congrArg (Int.cast : ℤ → ℝ) (intCast_padicValNat_hyperfactorial_eq hp n)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum] at hint
  set E₁ : ℝ := (padicValNat p n ! : ℝ) - (n : ℝ) / d
  set E₂ : ℕ → ℝ := fun i ↦ (padicValNat p (p * i)! : ℝ) - ((p * i : ℕ) : ℝ) / d
  have hval_n : (padicValNat p n ! : ℝ) = (n : ℝ) / d + E₁ := by
    simp only [E₁]
    ring
  have hsum_pi :
      (p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), (padicValNat p (p * i)! : ℝ) =
        (p : ℝ) ^ 2 * ((q : ℝ) * ((q : ℝ) - 1)) / (2 * d) +
          (p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), E₂ i :=
    mul_sum_padicValNat_mul_eq p q hd_pos.ne'
  set rem : ℝ := ((p : ℝ) * ((p : ℝ) * (q : ℝ)) - ((n : ℝ) - (p : ℝ) * (q : ℝ)) ^ 2) / (2 * d)
  have hdecomp :
      (padicValNat p (Nat.hyperfactorial n) : ℝ) - (n : ℝ) ^ 2 / (2 * d) =
        (p : ℝ) * (q : ℝ) * E₁ - (p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), E₂ i + rem := by
    rw [hint, hval_n, hsum_pi]
    simp only [rem]
    field_simp
    ring
  have hT1 : |(p : ℝ) * (q : ℝ) * E₁| ≤ N * L := by
    have hpq_nn : 0 ≤ (p : ℝ) * (q : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hpq_nn]
    have hE1 : |E₁| ≤ L := abs_padicValNat_factorial_sub_div_le hp n
    have hpq_N : (p : ℝ) * (q : ℝ) ≤ N := by linarith
    exact mul_le_mul hpq_N hE1 (abs_nonneg E₁) (by positivity)
  have hT2 : |(p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), E₂ i| ≤ N * L := by
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [abs_mul, abs_of_nonneg hp_nn]
    have hsum_abs :
        |∑ i ∈ Finset.Icc 1 (q - 1), E₂ i| ≤ ∑ i ∈ Finset.Icc 1 (q - 1), |E₂ i| :=
      Finset.abs_sum_le_sum_abs E₂ (Finset.Icc 1 (q - 1))
    have hterm_le : ∀ i ∈ Finset.Icc 1 (q - 1), |E₂ i| ≤ L := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hpi_le : p * i ≤ n := by
        have hiq : i ≤ q := Nat.le_trans hi.2 (Nat.sub_le q 1)
        exact Nat.le_trans (Nat.mul_le_mul_left p hiq) hpq_le
      have hlog_mono : (Nat.log p (p * i) : ℝ) ≤ (Nat.log p n : ℝ) := by
        exact_mod_cast Nat.log_mono_right hpi_le
      exact (abs_padicValNat_factorial_sub_div_le hp (p * i)).trans (by linarith)
    have hsum_le :
        ∑ i ∈ Finset.Icc 1 (q - 1), |E₂ i| ≤ ((q - 1 : ℕ) : ℝ) * L := by
      have h1 : ∑ i ∈ Finset.Icc 1 (q - 1), |E₂ i| ≤ ∑ _i ∈ Finset.Icc 1 (q - 1), L :=
        Finset.sum_le_sum hterm_le
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
      exact h1
    have hp_sub_le : (p : ℝ) * ((q - 1 : ℕ) : ℝ) ≤ N := by
      have hnat : p * (q - 1) ≤ n := Nat.le_trans (Nat.mul_le_mul_left p (Nat.sub_le q 1)) hpq_le
      have hreal : ((p * (q - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul] at hreal
      linarith
    calc
      (p : ℝ) * |∑ i ∈ Finset.Icc 1 (q - 1), E₂ i|
        ≤ (p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), |E₂ i| := mul_le_mul_of_nonneg_left hsum_abs hp_nn
      _ ≤ (p : ℝ) * (((q - 1 : ℕ) : ℝ) * L) := mul_le_mul_of_nonneg_left hsum_le hp_nn
      _ = ((p : ℝ) * ((q - 1 : ℕ) : ℝ)) * L := by ring
      _ ≤ N * L := mul_le_mul_of_nonneg_right hp_sub_le (by positivity)
  have hT3 : |rem| ≤ (p : ℝ) * N * L :=
    abs_rem_le p q n hd_ge hL_ge (by linarith) hpq_real_le hn_real_lt
  have hsub_le :
      |(p : ℝ) * (q : ℝ) * E₁ - (p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), E₂ i| ≤
        |(p : ℝ) * (q : ℝ) * E₁| + |(p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), E₂ i| :=
    abs_sub _ _
  have htri :
      |(p : ℝ) * (q : ℝ) * E₁ - (p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), E₂ i + rem| ≤
        |(p : ℝ) * (q : ℝ) * E₁| + |(p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), E₂ i| + |rem| :=
    (abs_add_le _ _).trans (add_le_add hsub_le le_rfl)
  rw [hdecomp]
  have hcoeff : ((p : ℝ) + 2) * N * L ≤ ((4 * p + 2 : ℕ) : ℝ) * N * L := by
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hNL_nn : 0 ≤ N * L := by positivity
    push_cast
    rw [mul_assoc ((p : ℝ) + 2), mul_assoc (4 * (p : ℝ) + 2)]
    exact mul_le_mul_of_nonneg_right (by linarith) hNL_nn
  calc
    |(p : ℝ) * (q : ℝ) * E₁ - (p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), E₂ i + rem|
      ≤ |(p : ℝ) * (q : ℝ) * E₁| + |(p : ℝ) * ∑ i ∈ Finset.Icc 1 (q - 1), E₂ i| + |rem| := htri
    _ ≤ N * L + N * L + (p : ℝ) * N * L := add_le_add (add_le_add hT1 hT2) hT3
    _ = ((p : ℝ) + 2) * N * L := by ring
    _ ≤ ((4 * p + 2 : ℕ) : ℝ) * N * L := hcoeff

/-- Quadratic asymptotic equivalence for the hyperfactorial valuation: for any prime `p`,
`padicValNat p (Nat.hyperfactorial n) ~[atTop] n ^ 2 / (2 * (p - 1))`. -/
theorem padicValNat_hyperfactorial_isEquivalent_sq {p : ℕ} (hp : p.Prime) :
    (fun n : ℕ ↦ (padicValNat p (Nat.hyperfactorial n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1))) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have herr_O :
      (fun n : ℕ ↦ (padicValNat p (Nat.hyperfactorial n) : ℝ) -
          (n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.logb p n) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * ((4 * p + 2 : ℕ) : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop p] with n hn
    have h1n : 1 ≤ n := le_trans hp.one_lt.le hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by linarith
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlogb_nn : 0 ≤ Real.logb p n := Real.logb_nonneg hp_gt hn_ge1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn_nn hlogb_nn)]
    have hbound := abs_padicValNat_hyperfactorial_sub_sq_div_le hp n
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hlog1 : (Nat.log p n : ℝ) + 1 ≤ 2 * Real.logb p n := natLog_add_one_le_two_mul_logb hp hn
    have hc_nn : (0 : ℝ) ≤ ((4 * p + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul1 : ((4 * p + 2 : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ ((4 * p + 2 : ℕ) : ℝ) * (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hn1 hc_nn
    have hmul2 :
        ((4 * p + 2 : ℕ) : ℝ) * ((n : ℝ) + 1) * ((Nat.log p n : ℝ) + 1) ≤
          ((4 * p + 2 : ℕ) : ℝ) * (2 * (n : ℝ)) * (2 * Real.logb p n) :=
      mul_le_mul hmul1 hlog1 (by positivity) (by positivity)
    refine hbound.trans (hmul2.trans_eq ?_)
    ring
  have hlogb_o : (fun n : ℕ ↦ Real.logb p n) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    (Real.isLittleO_logb_id_atTop (b := (p : ℝ))).comp_tendsto tendsto_natCast_atTop_atTop
  have hnlogb_o :
      (fun n : ℕ ↦ (n : ℝ) * Real.logb p n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) * (n : ℝ)) :=
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO hlogb_o
  have hsq_O :
      (fun n : ℕ ↦ (n : ℝ) * (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * ((p : ℝ) - 1), Eventually.of_forall fun n ↦ ?_⟩
    have h2p_pos : 0 < 2 * ((p : ℝ) - 1) := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos h2p_pos,
      mul_div_cancel₀ _ h2p_pos.ne', sq]
  exact herr_O.trans_isLittleO (hnlogb_o.trans_isBigO hsq_O)

/-- Asymptotic equivalence for the hyperfactorial valuation: for any prime `p`,
`padicValNat p (Nat.hyperfactorial n) ~[atTop] n * (n + p) / (2 * (p - 1))`. -/
theorem padicValNat_hyperfactorial_isEquivalent {p : ℕ} (hp : p.Prime) :
    (fun n : ℕ ↦ (padicValNat p (Nat.hyperfactorial n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) + (p : ℝ)) / (2 * ((p : ℝ) - 1))) := by
  have hnorm_top : Tendsto (norm ∘ (Nat.cast : ℕ → ℝ)) atTop atTop := by
    have hfun : (norm ∘ (Nat.cast : ℕ → ℝ)) = (Nat.cast : ℕ → ℝ) := by
      ext n
      simp
    rw [hfun]
    exact tendsto_natCast_atTop_atTop
  have hlin : (fun n : ℕ ↦ (n : ℝ)) ~[atTop] (fun n : ℕ ↦ (n : ℝ) + (p : ℝ)) :=
    ((IsEquivalent.refl (l := atTop) (u := (Nat.cast : ℕ → ℝ))).add_const_of_norm_tendsto_atTop
      hnorm_top (c := (p : ℝ))).symm
  have hmul :
      (fun n : ℕ ↦ (n : ℝ) * (n : ℝ)) ~[atTop] (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) + (p : ℝ))) :=
    (IsEquivalent.refl (l := atTop) (u := (Nat.cast : ℕ → ℝ))).mul hlin
  have hprod :
      (fun n : ℕ ↦ (n : ℝ) ^ 2) ~[atTop] (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) + (p : ℝ))) := by
    simpa only [sq] using hmul
  have hdiv :
      (fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1))) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) + (p : ℝ)) / (2 * ((p : ℝ) - 1))) :=
    hprod.div IsEquivalent.refl
  exact (padicValNat_hyperfactorial_isEquivalent_sq hp).trans hdiv

/-! ### Section 4: Positivity, Ratio Limits, and Square-Root / Quadratic Equivalences -/

/-- Positivity of `padicValNat p (Nat.hyperfactorial n)` whenever `p` is prime and `p ≤ n`. -/
theorem pos_padicValNat_hyperfactorial_of_le {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    0 < padicValNat p (Nat.hyperfactorial n) := by
  rw [padicValNat_hyperfactorial_eq_sum hp n]
  have hp_mem : p ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hp.pos, hpn⟩
  have hle : p * padicValNat p p ≤ ∑ k ∈ Finset.Icc 1 n, k * padicValNat p k :=
    Finset.single_le_sum (f := fun k ↦ k * padicValNat p k) (fun _ _ ↦ Nat.zero_le _) hp_mem
  rw [Nat.padicValNat_def, Nat.multiplicity_self hp.one_lt, mul_one] at hle
  exact lt_of_lt_of_le hp.pos hle

/-- First asymptotic ratio limit: for any prime `p`,
`(padicValNat p n ! : ℝ) / (padicValNat p (Nat.hyperfactorial n) : ℝ) → 0` as `n → ∞`. -/
theorem tendsto_padicValNat_factorial_div_hyperfactorial {p : ℕ} (hp : p.Prime) :
    Tendsto (fun n : ℕ ↦ (padicValNat p n ! : ℝ) / (padicValNat p (Nat.hyperfactorial n) : ℝ))
      atTop (𝓝 0) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hdiv :
      (fun n : ℕ ↦ (padicValNat p n ! : ℝ) / (padicValNat p (Nat.hyperfactorial n) : ℝ)) ~[atTop]
        (fun n : ℕ ↦ ((n : ℝ) / ((p : ℝ) - 1)) / ((n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1)))) :=
    (padicValNat_factorial_isEquivalent hp).div (padicValNat_hyperfactorial_isEquivalent_sq hp)
  have heq :
      (fun n : ℕ ↦ ((n : ℝ) / ((p : ℝ) - 1)) / ((n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1)))) =ᶠ[atTop]
        (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact (hdiv.trans_eventuallyEq heq).tendsto_nhds_iff.mpr hlim

/-- Second asymptotic ratio limit: for any prime `p`,
`(padicValNat p n ! : ℝ) ^ 2 / (padicValNat p (Nat.hyperfactorial n) : ℝ) → 2 / (p - 1)`
as `n → ∞`. -/
theorem tendsto_padicValNat_factorial_sq_div_hyperfactorial {p : ℕ} (hp : p.Prime) :
    Tendsto
      (fun n : ℕ ↦ (padicValNat p n ! : ℝ) ^ 2 / (padicValNat p (Nat.hyperfactorial n) : ℝ))
      atTop (𝓝 (2 / ((p : ℝ) - 1))) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hdiv :
      (fun n : ℕ ↦
          (padicValNat p n ! : ℝ) ^ 2 / (padicValNat p (Nat.hyperfactorial n) : ℝ)) ~[atTop]
        (fun n : ℕ ↦ ((n : ℝ) / ((p : ℝ) - 1)) ^ 2 / ((n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1)))) :=
    ((padicValNat_factorial_isEquivalent hp).pow 2).div
      (padicValNat_hyperfactorial_isEquivalent_sq hp)
  have heq :
      (fun n : ℕ ↦ ((n : ℝ) / ((p : ℝ) - 1)) ^ 2 / ((n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1)))) =ᶠ[atTop]
        (fun _ : ℕ ↦ (2 : ℝ) / ((p : ℝ) - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  exact (hdiv.trans_eventuallyEq heq).tendsto_nhds_iff.mpr tendsto_const_nhds

/-- Square-root asymptotic equivalence: for any prime `p`,
`padicValNat p n ! ~[atTop] Real.sqrt (2 / (p - 1) * padicValNat p (Nat.hyperfactorial n))`. -/
theorem padicValNat_factorial_isEquivalent_sqrt_hyperfactorial {p : ℕ} (hp : p.Prime) :
    (fun n : ℕ ↦ (padicValNat p n ! : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        Real.sqrt (2 / ((p : ℝ) - 1) * (padicValNat p (Nat.hyperfactorial n) : ℝ))) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hc_pos : 0 < 2 / ((p : ℝ) - 1) := div_pos zero_lt_two hp1_pos
  have hlim_div :
      Tendsto
        (fun n : ℕ ↦
          ((padicValNat p n ! : ℝ) ^ 2 / (padicValNat p (Nat.hyperfactorial n) : ℝ)) /
            (2 / ((p : ℝ) - 1)))
        atTop (𝓝 1) := by
    have h := (tendsto_padicValNat_factorial_sq_div_hyperfactorial hp).div_const
      (2 / ((p : ℝ) - 1))
    rwa [div_self hc_pos.ne'] at h
  have hlim_sqrt :
      Tendsto
        (fun n : ℕ ↦
          Real.sqrt
            (((padicValNat p n ! : ℝ) ^ 2 / (padicValNat p (Nat.hyperfactorial n) : ℝ)) /
              (2 / ((p : ℝ) - 1))))
        atTop (𝓝 1) := by
    simpa only [Real.sqrt_one] using hlim_div.sqrt
  have hratio_eq :
      (fun n : ℕ ↦
        Real.sqrt
          (((padicValNat p n ! : ℝ) ^ 2 / (padicValNat p (Nat.hyperfactorial n) : ℝ)) /
            (2 / ((p : ℝ) - 1)))) =ᶠ[atTop]
        (fun n : ℕ ↦
          (padicValNat p n ! : ℝ) /
            Real.sqrt (2 / ((p : ℝ) - 1) * (padicValNat p (Nat.hyperfactorial n) : ℝ))) := by
    filter_upwards [eventually_ge_atTop p] with n hn
    have hhf_pos : (0 : ℝ) < (padicValNat p (Nat.hyperfactorial n) : ℝ) := by
      exact_mod_cast pos_padicValNat_hyperfactorial_of_le hp hn
    rw [div_div, mul_comm (padicValNat p (Nat.hyperfactorial n) : ℝ) (2 / ((p : ℝ) - 1)),
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  exact Asymptotics.isEquivalent_of_tendsto_one (hlim_sqrt.congr' hratio_eq)

/-- Quadratic asymptotic equivalence: for any prime `p`,
`padicValNat p (Nat.hyperfactorial n) ~[atTop] (p - 1) * (padicValNat p n !) ^ 2 / 2`. -/
theorem padicValNat_hyperfactorial_isEquivalent_factorial_sq {p : ℕ} (hp : p.Prime) :
    (fun n : ℕ ↦ (padicValNat p (Nat.hyperfactorial n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((p : ℝ) - 1) * (padicValNat p n ! : ℝ) ^ 2 / 2) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hsq :
      (fun n : ℕ ↦ ((p : ℝ) - 1) * (padicValNat p n ! : ℝ) ^ 2 / 2) ~[atTop]
        (fun n : ℕ ↦ ((p : ℝ) - 1) * ((n : ℝ) / ((p : ℝ) - 1)) ^ 2 / 2) :=
    (IsEquivalent.refl.mul ((padicValNat_factorial_isEquivalent hp).pow 2)).div IsEquivalent.refl
  have heq :
      (fun n : ℕ ↦ ((p : ℝ) - 1) * ((n : ℝ) / ((p : ℝ) - 1)) ^ 2 / 2) =
        (fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1))) := by
    ext n
    field_simp
  rw [heq] at hsq
  exact (padicValNat_hyperfactorial_isEquivalent_sq hp).trans hsq.symm

end Papers.arxiv_2109_05616

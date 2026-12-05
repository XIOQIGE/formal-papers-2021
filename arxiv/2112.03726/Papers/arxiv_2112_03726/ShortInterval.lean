module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom (with an appendix co-written
   by Bhavik Mehta), "On a density conjecture about unit fractions", arXiv:2112.03726 (v2),
   https://arxiv.org/abs/2112.03726. Original paper copyright (c) 2021 Thomas F. Bloom, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03726.Defs
public import Papers.arxiv_2112_03726.MultiplierLemma
public import Papers.arxiv_2112_03726.TechnicalLemmas

import PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Short-Interval Divisibility Dichotomy

This module formalizes the short-interval divisibility dichotomy under standard Lean axioms for
`arXiv:2112.03726v2`.

## Main declarations

- `Papers.arxiv_2112_03726.ShortIntervalDivAt`, `shortIntervalDivAt_def`,
  `shortIntervalDivAt_iff`: the short-interval divisibility alternative on intervals $[a, b]$ of
  length at most $M N^{-\alpha / \log\log N}$.
- `Papers.arxiv_2112_03726.eventually_rpow_log_div_rpow_le`: asymptotic bound
  $C (\log N)^a \le N^{b / \log\log N}$.
- `Papers.arxiv_2112_03726.eventually_short_interval_div_prop_tech_param`: parameterized
  short-interval divisibility dichotomy for any exponent $\alpha > 2 \log 2$.
- `Papers.arxiv_2112_03726.eventually_short_interval_div_of_sum_primePowersIn_le`: deterministic
  short-interval divisibility guarantee when $\sum_{q \in \mathcal{Q}_A} 1/q \le \frac{2}{3}
  \log\log N$.
- `Papers.arxiv_2112_03726.eventually_exists_pruned_or_short_interval_div`: short-interval
  divisibility dichotomy.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.03726v2`):
- Lines 467–527: `eventually_short_interval_div_of_sum_primePowersIn_le` and
  `eventually_exists_pruned_or_short_interval_div`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped ArithmeticFunction Topology

namespace Papers.arxiv_2112_03726

/-! ### Part 1: Asymptotic, Combinatorial, Arithmetic, and Divisor-Order Helpers -/

section AuxiliaryBounds

/-- Short-interval divisibility alternative at scale $M N^{-\alpha / \log\log N}$ for a finite set
$A \subseteq [M, N]$. -/
def ShortIntervalDivAt (N : ℕ) (M α : ℝ) (A : Finset ℕ) : Prop :=
  ∀ a b : ℝ, a ≤ b →
    b - a ≤ M * (N : ℝ) ^ (-α / Real.log (Real.log (N : ℝ))) →
    (M / Real.log (N : ℝ) ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
        ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x)
          (Classical.decPred _) A).card : ℝ)) ∨
    (∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧
      ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
        ((@Finset.filter ℕ (fun n : ℕ ↦
          ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
            (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
          M / (2 * (q : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)))
        (Classical.decPred _) (primePowersIn A),
        (q : ℤ) ∣ x)

/-- Defining equation for `ShortIntervalDivAt`. -/
lemma shortIntervalDivAt_def (N : ℕ) (M α : ℝ) (A : Finset ℕ) :
    ShortIntervalDivAt N M α A =
      (∀ a b : ℝ, a ≤ b →
        b - a ≤ M * (N : ℝ) ^ (-α / Real.log (Real.log (N : ℝ))) →
        (M / Real.log (N : ℝ) ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
            ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x)
              (Classical.decPred _) A).card : ℝ)) ∨
        (∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧
          ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
            ((@Finset.filter ℕ (fun n : ℕ ↦
              ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
                (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
              M / (2 * (q : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)))
            (Classical.decPred _) (primePowersIn A),
            (q : ℤ) ∣ x)) := by rfl

/-- Logical characterization of `ShortIntervalDivAt`. -/
@[simp, grind =] lemma shortIntervalDivAt_iff (N : ℕ) (M α : ℝ) (A : Finset ℕ) :
    ShortIntervalDivAt N M α A ↔
      ∀ a b : ℝ, a ≤ b →
        b - a ≤ M * (N : ℝ) ^ (-α / Real.log (Real.log (N : ℝ))) →
        (M / Real.log (N : ℝ) ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
            ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x)
              (Classical.decPred _) A).card : ℝ)) ∨
        (∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧
          ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
            ((@Finset.filter ℕ (fun n : ℕ ↦
              ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
                (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
              M / (2 * (q : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)))
            (Classical.decPred _) (primePowersIn A),
            (q : ℤ) ∣ x) := by rfl

/-- Asymptotic growth dominance: for any $a, C \in \mathbb{R}$ and $b > 0$,
$C (\log N)^a \le N^{b / \log\log N}$ for all sufficiently large $N$. -/
theorem eventually_rpow_log_div_rpow_le {a b C : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C * (Real.log (N : ℝ)) ^ a ≤ (N : ℝ) ^ (b / Real.log (Real.log (N : ℝ))) := by
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := by positivity
  have htend_L : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hcomb : Tendsto (fun x : ℝ ↦ Real.log C' * (Real.log x / x) +
      |a| * (Real.log x / x ^ ((1 : ℝ) / 2)) ^ 2) atTop (𝓝 0) := by
    simpa using (h2.const_mul (Real.log C')).add ((h1.pow 2).const_mul |a|)
  filter_upwards [eventually_ge_atTop 16,
    (hcomb.comp htend_L).eventually (eventually_le_nhds hb)] with N hN herr
  dsimp only [Function.comp_apply] at herr
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_gt1 : 1 < L :=
    lt_trans (by linarith [Real.exp_one_gt_d9]) (exp_one_lt_log_of_sixteen_le hN)
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := Real.log_pos hL_gt1
  have hsq : (L ^ ((1 : ℝ) / 2)) ^ 2 = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hdiv_eq : Real.log C' * (LL / L) + |a| * (LL / L ^ ((1 : ℝ) / 2)) ^ 2 =
      (Real.log C' + |a| * LL) * LL / L := by
    rw [div_pow, hsq]; field_simp [hL_pos.ne']
  have hmul_le : (Real.log C' + |a| * LL) * LL ≤ b * L :=
    (div_le_iff₀ hL_pos).mp (hdiv_eq ▸ herr)
  have hexp_le : Real.log C' + a * LL ≤ b * L / LL := by
    rw [le_div_iff₀ hLL_pos]
    have ha_le : a * LL ≤ |a| * LL := mul_le_mul_of_nonneg_right (le_abs_self a) hLL_pos.le
    nlinarith
  calc C * L ^ a
      ≤ C' * L ^ a := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL_pos.le _)
    _ = Real.exp (Real.log C' + a * LL) := by
        rw [Real.exp_add, Real.exp_log hC'_pos, Real.rpow_def_of_pos hL_pos, mul_comm LL a]
    _ ≤ Real.exp (b * L / LL) := Real.exp_le_exp.mpr hexp_le
    _ = (N : ℝ) ^ (b / LL) := by
        rw [Real.rpow_def_of_pos hN_pos]; congr 1; dsimp [L]; ring

private lemma ninety_five_div_ninety_nine_mul_exp_neg_one_gt :
    (0.352 : ℝ) < (95 / 99 : ℝ) * Real.exp (-1) := by
  rw [Real.exp_neg]
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [show (95 / 99 : ℝ) * (Real.exp 1)⁻¹ = 95 / (99 * Real.exp 1) by ring,
    lt_div_iff₀ (by positivity)]
  linarith

private lemma natAbs_cast_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> simp

private lemma eventually_log_log_pow_le_log_rpow (k : ℕ) {δ C : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C * (Real.log (Real.log (N : ℝ))) ^ k ≤ (Real.log (N : ℝ)) ^ δ := by
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := by positivity
  have htend_L : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hε : 0 < δ / ((k : ℝ) + 1) := div_pos hδ (by positivity)
  have hsmall : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (δ / ((k : ℝ) + 1))) ^ k *
      (1 / x ^ (δ / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.pow k
    have h2 : Tendsto (fun x : ℝ ↦ 1 / x ^ (δ / ((k : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hε)
    simpa using h1.mul h2
  filter_upwards [eventually_ge_atTop 16,
    (hsmall.comp htend_L).eventually (eventually_le_nhds (inv_pos.mpr hC'_pos))] with N hN herr
  dsimp only [Function.comp_apply] at herr
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  have hL_pos : 0 < L := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hN)
  have hrpow_eq : (L ^ (δ / ((k : ℝ) + 1))) ^ k * L ^ (δ / ((k : ℝ) + 1)) = L ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]
    congr 1; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  have hdiv : LL ^ k / L ^ δ ≤ C'⁻¹ := by
    rwa [div_pow, div_mul_div_comm, mul_one, hrpow_eq] at herr
  have hmul : C' * LL ^ k ≤ L ^ δ := by
    have := (div_le_iff₀ (Real.rpow_pos_of_pos hL_pos δ)).mp hdiv
    have hmul2 := mul_le_mul_of_nonneg_left this hC'_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC'_pos.ne', one_mul] at hmul2
  have hLL_nn : 0 ≤ LL ^ k := pow_nonneg (Real.log_nonneg
    (lt_trans (by linarith [Real.exp_one_gt_d9]) (exp_one_lt_log_of_sixteen_le hN)).le) k
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hLL_nn).trans hmul

private lemma eventually_div_log_two_mul_ge (B : ℝ) :
    ∀ᶠ u : ℝ in Filter.atTop, B ≤ u / Real.log (2 * u) := by
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := by positivity
  have hdiv0 : Tendsto (fun u : ℝ ↦ Real.log (2 * u) / u) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.log 2 / u + Real.log u / u) atTop (𝓝 (0 + 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add
        (by simpa [Real.rpow_one] using
          (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.log_mul two_ne_zero hu.ne', add_div]
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hdiv0.eventually (eventually_le_nhds (inv_pos.mpr hB'_pos))] with u hu hle
  have hlog_pos : 0 < Real.log (2 * u) := Real.log_pos (by linarith)
  have hu_pos : 0 < u := zero_lt_one.trans hu
  have h1 : Real.log (2 * u) ≤ B'⁻¹ * u := (div_le_iff₀ hu_pos).mp hle
  have h2 : B' * Real.log (2 * u) ≤ u := by
    have := mul_le_mul_of_nonneg_left h1 hB'_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hB'_pos.ne', one_mul] at this
  exact (le_max_left B 1).trans ((le_div_iff₀ hlog_pos).mpr h2)

private lemma nat_gcd_mul_dvd_mul_gcd (a b c : ℕ) :
    Nat.gcd a (b * c) ∣ Nat.gcd a b * Nat.gcd a c := by
  set d := Nat.gcd a (b * c)
  have hda : d ∣ a := Nat.gcd_dvd_left a (b * c)
  have hdbc : d ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hd1 : d ∣ Nat.gcd a b * c := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (hda.trans (dvd_mul_right a c)) hdbc
  have hd2 : d ∣ Nat.gcd a b * a := hda.trans (dvd_mul_left a (Nat.gcd a b))
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd hd2 hd1

private lemma cardDistinctFactors_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) :
    ArithmeticFunction.cardDistinctFactors (a * b) =
      ArithmeticFunction.cardDistinctFactors a + ArithmeticFunction.cardDistinctFactors b := by
  simp only [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]

private lemma cardDistinctFactors_primePow {q : ℕ} (hq : IsPrimePow q) :
    ArithmeticFunction.cardDistinctFactors q = 1 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.card_singleton]

private lemma bonferroni_two {α : Type*} [DecidableEq α] (Q S₁ S₂ : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ Q, 0 ≤ f x) (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∑ x ∈ S₁, f x + ∑ x ∈ S₂, f x - ∑ x ∈ S₁ ∩ S₂, f x ≤ ∑ x ∈ Q, f x := by
  have hunion := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := f)
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset h₁ h₂)
    fun x hx _ ↦ hf x hx
  linarith

private lemma bonferroni_three {α : Type*} [DecidableEq α] (Q S₁ S₂ S₃ : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ Q, 0 ≤ f x) (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) (h₃ : S₃ ⊆ Q) :
    ∑ x ∈ S₁, f x + ∑ x ∈ S₂, f x + ∑ x ∈ S₃, f x -
      ∑ x ∈ S₁ ∩ S₂, f x - ∑ x ∈ S₁ ∩ S₃, f x - ∑ x ∈ S₂ ∩ S₃, f x ≤ ∑ x ∈ Q, f x := by
  have hind : ∀ T : Finset α, T ⊆ Q → ∑ x ∈ T, f x = ∑ x ∈ Q, if x ∈ T then f x else 0 :=
    fun T hT ↦ by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]
  rw [hind S₁ h₁, hind S₂ h₂, hind S₃ h₃,
    hind (S₁ ∩ S₂) (Finset.inter_subset_left.trans h₁),
    hind (S₁ ∩ S₃) (Finset.inter_subset_left.trans h₁),
    hind (S₂ ∩ S₃) (Finset.inter_subset_left.trans h₂)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  by_cases hx1 : x ∈ S₁ <;> by_cases hx2 : x ∈ S₂ <;> by_cases hx3 : x ∈ S₃ <;>
    simp only [Finset.mem_inter, hx1, hx2, hx3, and_self, and_false, false_and, ↓reduceIte] <;>
    linarith [hf x hx]

private lemma log_div_log_log_mono_of_sixteen {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) :
    Real.log x / Real.log (Real.log x) ≤ Real.log y / Real.log (Real.log y) := by
  have hx_pos : 0 < x := by linarith
  have hux : Real.exp 1 ≤ Real.log x := by
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    have he16 : Real.exp 1 < Real.log 16 := by linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
    exact he16.le.trans (Real.log_le_log (by norm_num) hx)
  set u := Real.log x
  set v := Real.log y
  have huv : u ≤ v := Real.log_le_log hx_pos hxy
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hux
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hlog_u_ge1 : 1 ≤ Real.log u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hux
  have hlog_u_pos : 0 < Real.log u := zero_lt_one.trans_le hlog_u_ge1
  have hlog_v_pos : 0 < Real.log v := hlog_u_pos.trans_le (Real.log_le_log hu_pos huv)
  have hsub : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hsub
  have hu_mul : u * (Real.log v - Real.log u) ≤ v - u :=
    (mul_le_mul_of_nonneg_left hsub hu_pos.le).trans_eq (by field_simp [hu_pos.ne'])
  have hv_sub_nn : 0 ≤ v - u := sub_nonneg.mpr huv
  have hcross : u * Real.log v ≤ v * Real.log u := by
    have := le_mul_of_one_le_right hv_sub_nn hlog_u_ge1
    nlinarith
  exact (div_le_div_iff₀ hlog_u_pos hlog_v_pos).mpr hcross

private lemma eventually_card_divisors_le_of_le_sq {β : ℝ} (hβ : 2 * Real.log 2 < β) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ g : ℕ, 1 ≤ g → g ≤ N ^ 2 →
      (g.divisors.card : ℝ) ≤ (N : ℝ) ^ (β / Real.log (Real.log (N : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hβ_pos : 0 < β := by linarith
  let ε : ℝ := (β - 2 * Real.log 2) / (2 * Real.log 2)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (Nat.eventually_card_divisors_le_two_rpow_log_div_log_log hε)
  let M₀ : ℕ := max m₀ 16
  filter_upwards [eventually_ge_atTop 16,
    eventually_rpow_log_div_rpow_le (a := 0) (C := (M₀ : ℝ)) hβ_pos] with N hN hM₀_le
  rw [Real.rpow_zero, mul_one] at hM₀_le
  intro g hg1 hgN2
  rcases lt_or_ge g M₀ with hsmall | hlarge
  · have hsub : g.divisors ⊆ Finset.Icc 1 g := fun d hd ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega)
        (Nat.dvd_of_mem_divisors hd)⟩
    have hcard : (g.divisors.card : ℝ) ≤ (M₀ : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp; omega)
    exact hcard.trans hM₀_le
  · have hg16 : (16 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (le_max_right m₀ 16).trans hlarge
    have hwig := hm₀ g ((le_max_left m₀ 16).trans hlarge)
    have hgN2R : (g : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) := by exact_mod_cast hgN2
    have hmono := log_div_log_log_mono_of_sixteen hg16 hgN2R
    set L : ℝ := Real.log (N : ℝ)
    set LL : ℝ := Real.log L
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL_gt1 : 1 < L :=
      lt_trans (by linarith [Real.exp_one_gt_d9]) (exp_one_lt_log_of_sixteen_le hN)
    have hL_pos : 0 < L := by linarith
    have hLL_pos : 0 < LL := Real.log_pos hL_gt1
    have hlog_N2 : Real.log ((N ^ 2 : ℕ) : ℝ) = 2 * L := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have hll_N2 : LL ≤ Real.log (2 * L) := by
      rw [Real.log_mul two_ne_zero hL_pos.ne']; linarith [Real.log_pos one_lt_two]
    have hquot : Real.log ((N ^ 2 : ℕ) : ℝ) / Real.log (Real.log ((N ^ 2 : ℕ) : ℝ)) ≤
        2 * L / LL := by
      rw [hlog_N2]
      exact div_le_div_of_nonneg_left (by positivity) hLL_pos hll_N2
    have hexp_le : (1 + ε) * Real.log (g : ℝ) / Real.log (Real.log (g : ℝ)) ≤
        (1 + ε) * (2 * L / LL) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hmono.trans hquot) (by positivity)
    have h1ε_eq : (1 + ε) * (2 * Real.log 2) = β := by
      dsimp only [ε]; field_simp [hlog2_pos.ne']; ring
    calc (g.divisors.card : ℝ)
        ≤ (2 : ℝ) ^ ((1 + ε) * Real.log (g : ℝ) / Real.log (Real.log (g : ℝ))) := hwig
      _ ≤ (2 : ℝ) ^ ((1 + ε) * (2 * L / LL)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = (N : ℝ) ^ (β / LL) := by
          rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hN_pos]
          congr 1
          calc Real.log 2 * ((1 + ε) * (2 * L / LL))
              = ((1 + ε) * (2 * Real.log 2)) * L / LL := by ring
            _ = L * (β / LL) := by rw [h1ε_eq]; ring

end AuxiliaryBounds

/-! ### Part 2: Parameterized Short-Interval Divisibility Dichotomy -/

section ShortIntervalDivisibility

private lemma mem_Icc_ceil_floor_iff {a b : ℝ} {x : ℤ} :
    x ∈ Finset.Icc ⌈a⌉ ⌊b⌋ ↔ a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b := by
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]

private lemma heavy_point_of_large_recSumAt
    {c_mult C_mult : ℝ} {N : ℕ} (hN16 : 16 ≤ N)
    {M α : ℝ} (hα_half : 1 / 2 < α) (hM_lo : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M) (hM_hi : M ≤ (N : ℝ))
    (hLL_big : 200 ≤ Real.log (Real.log (N : ℝ)))
    (hk_hi : Real.log (Real.log (N : ℝ)) /
        Real.log (2 * Real.log (Real.log (N : ℝ))) ≤
      c_mult * Real.log (Real.log (N : ℝ)))
    (hk_omega : 5 / Real.log (Real.log (Real.log (N : ℝ)) /
        Real.log (2 * Real.log (Real.log (N : ℝ)))) ≤ 1 / 200)
    (hL_half : (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) ≤
      1 / (2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)))
    (hBq_thr : (8 / C_mult) * (Real.log (Real.log (N : ℝ))) ^ 2 ≤
      (Real.log (N : ℝ)) ^ ((1 : ℝ) / 9900))
    (hC_mult_pos : 0 < C_mult)
    (hmult : ∀ (M' k : ℝ) (A' : Finset ℕ) (q : ℕ),
      (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M' → M' ≤ (N : ℝ) →
      1 < k → k ≤ c_mult * Real.log (Real.log (N : ℝ)) →
      (∀ n ∈ A', M' ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
      (∀ n ∈ A', (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
        (Real.log (N : ℝ)) ^ ((1 : ℝ) / k)) →
      (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) ≤ (recSumAt A' q : ℝ) →
      ∃ d : ℕ, 0 < d ∧
        M' * Real.exp (-((Real.log (N : ℝ)) ^ (1 - (1 : ℝ) / k))) < (q : ℝ) * (d : ℝ) ∧
        (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤
          5 / Real.log k * Real.log (Real.log (N : ℝ)) ∧
        C_mult * (recSumAt A' q : ℝ) / (Real.log (N : ℝ)) ^ ((2 : ℝ) / k) ≤
          ∑ n ∈ (exactDivSub A' q).filter
              (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d))),
            ((q * d : ℝ) / (n : ℝ)))
    (hrtop : ∀ B : Finset ℕ,
      (Real.log (N : ℝ)) ^ (-(2 / 99 : ℝ) / 2) ≤ (recSum B : ℝ) →
      (∀ m ∈ B, (1 - 2 / 99 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
        (ArithmeticFunction.cardDistinctFactors m : ℝ)) →
      (∀ m ∈ B, (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤
        2 * Real.log (Real.log (N : ℝ))) →
      (1 - 2 * (2 / 99 : ℝ)) * Real.exp (-1) * Real.log (Real.log (N : ℝ)) ≤
        ∑ r ∈ primePowersIn B, (1 / (r : ℝ)))
    {A A_I : Finset ℕ} (hAI_sub : A_I ⊆ A)
    (hA_mem : ∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ))
    (hA_ω : ∀ n ∈ A, (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
      (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)))
    {a b : ℝ} (hba : b - a ≤ M * (N : ℝ) ^ (-α / Real.log (Real.log (N : ℝ))))
    (hAI_dvd : ∀ n ∈ A_I, ∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧ (n : ℤ) ∣ x)
    {q : ℕ} (hqA : q ∈ primePowersIn A)
    (hq_large : 1 / (2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)) < (recSumAt A_I q : ℝ)) :
    ∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧ (q : ℤ) ∣ x ∧
      (0.352 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
        ∑ r ∈ (primePowersIn A).filter (fun r : ℕ ↦ (r : ℤ) ∣ x), (1 / (r : ℝ)) := by
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hL_pos : 0 < L := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hN16)
  have hLL_pos : 0 < LL := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hM_lo
  set k : ℝ := LL / Real.log (2 * LL)
  have hlog2LL_pos : 0 < Real.log (2 * LL) := Real.log_pos (by linarith)
  have hk_gt1 : 1 < k := by
    dsimp only [k]; rw [one_lt_div hlog2LL_pos]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (2 * LL) ^ ((1 : ℝ) / 2))
    have hsq : ((2 * LL) ^ ((1 : ℝ) / 2)) ^ 2 = 2 * LL := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hlog_eq : Real.log (2 * LL) = 2 * Real.log ((2 * LL) ^ ((1 : ℝ) / 2)) := by
      conv_lhs => rw [← hsq, Real.log_pow, Nat.cast_ofNat]
    have hrt_lt : 2 * (2 * LL) ^ ((1 : ℝ) / 2) < LL := by
      have : (2 * (2 * LL) ^ ((1 : ℝ) / 2)) ^ 2 < LL ^ 2 := by rw [mul_pow, hsq]; nlinarith
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * LL) ((1 : ℝ) / 2)]
    linarith
  have hL_1k : L ^ ((1 : ℝ) / k) = 2 * LL := by
    have h1k : (1 : ℝ) / k = Real.log (2 * LL) / LL := by dsimp [k]; rw [one_div_div]
    rw [h1k, Real.rpow_def_of_pos hL_pos]
    change Real.exp (LL * (Real.log (2 * LL) / LL)) = 2 * LL
    rw [mul_div_cancel₀ _ hLL_pos.ne', Real.exp_log (by positivity)]
  obtain ⟨d, hd_pos, hqd_gt, hd_ω, hd_sum⟩ := hmult M k A_I q hM_lo hM_hi hk_gt1 hk_hi
    (fun n hn ↦ hA_mem n (hAI_sub hn))
    (fun n hn ↦ hL_1k ▸ (hA_ω n (hAI_sub hn)).2)
    (hL_half.trans hq_large.le)
  have hqd_gt_len : b - a < (q : ℝ) * (d : ℝ) := by
    have hL_1_sub : L ^ (1 - (1 : ℝ) / k) = L / (2 * LL) := by
      rw [Real.rpow_sub hL_pos, Real.rpow_one, hL_1k]
    have hexp_eq : Real.exp (-(L ^ (1 - (1 : ℝ) / k))) = (N : ℝ) ^ (-(1 : ℝ) / (2 * LL)) := by
      rw [hL_1_sub, Real.rpow_def_of_pos hN_pos]; congr 1; dsimp [L]; ring
    have hexp_lt : -α / LL < -(1 : ℝ) / (2 * LL) := by
      rw [show -(1 : ℝ) / (2 * LL) = (-(1 / 2 : ℝ)) / LL by ring]
      exact div_lt_div_of_pos_right (by linarith) hLL_pos
    have hrpow_lt : (N : ℝ) ^ (-α / LL) < Real.exp (-(L ^ (1 - (1 : ℝ) / k))) := by
      rw [hexp_eq]; exact Real.rpow_lt_rpow_of_exponent_lt hN_gt1 hexp_lt
    exact (hba.trans_lt (mul_lt_mul_of_pos_left hrpow_lt hM_pos)).trans hqd_gt
  let F_qd := (exactDivSub A_I q).filter (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d)))
  have hL_2k : L ^ ((2 : ℝ) / k) = 4 * LL ^ 2 := by
    rw [show (2 : ℝ) / k = ((1 : ℝ) / k) * 2 by ring, Real.rpow_mul hL_pos.le,
      Real.rpow_ofNat, hL_1k]; ring
  have hsum_pos : 0 < ∑ n ∈ F_qd, ((q * d : ℝ) / (n : ℝ)) :=
    lt_of_lt_of_le (div_pos (mul_pos hC_mult_pos (lt_of_lt_of_le (by positivity) hq_large.le))
      (by rw [hL_2k]; positivity)) hd_sum
  have hF_ne : F_qd.Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
    rw [hemp, Finset.sum_empty] at hsum_pos; exact hsum_pos.false
  obtain ⟨n₀, hn₀⟩ := hF_ne
  have hn₀_AI : n₀ ∈ A_I := exactDivSub_subset A_I q (Finset.mem_filter.mp hn₀).1
  obtain ⟨x_q, hx_lo, hx_hi, hn₀_dvd⟩ := hAI_dvd n₀ hn₀_AI
  have hqd_dvd_xq : ((q * d : ℕ) : ℤ) ∣ x_q :=
    (Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hn₀).2.1).trans hn₀_dvd
  have hq_dvd_xq : (q : ℤ) ∣ x_q :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_right q d)).trans hqd_dvd_xq
  have hq_pos : 0 < q := pos_of_mem_primePowersIn hqA
  have hqd_pos : 0 < q * d := Nat.mul_pos hq_pos hd_pos
  have hall_dvd_xq : ∀ n ∈ F_qd, (n : ℤ) ∣ x_q := fun n hn ↦ by
    obtain ⟨y, hy_lo, hy_hi, hn_dvd_y⟩ := hAI_dvd n (exactDivSub_subset A_I q
      (Finset.mem_filter.mp hn).1)
    have hqd_y : ((q * d : ℕ) : ℤ) ∣ y :=
      (Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hn).2.1).trans hn_dvd_y
    have hy_eq : y = x_q := by
      by_contra hne
      have hdvd_sub : q * d ∣ (y - x_q).natAbs := Int.natCast_dvd.mp (dvd_sub hqd_y hqd_dvd_xq)
      have hpos_sub : 0 < (y - x_q).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
      have hle_abs : ((q * d : ℕ) : ℝ) ≤ |((y - x_q : ℤ) : ℝ)| := by
        rw [← natAbs_cast_real]
        exact_mod_cast Nat.le_of_dvd hpos_sub hdvd_sub
      rw [Int.cast_sub] at hle_abs
      have habs_le : |(y : ℝ) - (x_q : ℝ)| ≤ b - a := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Nat.cast_mul] at hle_abs
      linarith
    exact hy_eq ▸ hn_dvd_y
  let B_q := F_qd.image (fun n ↦ n / (q * d))
  have hinj_Bq : Set.InjOn (fun n ↦ n / (q * d)) (F_qd : Set ℕ) := fun n₁ h₁ n₂ h₂ heq ↦ by
    dsimp only at heq
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2.1,
      ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2.1, heq]
  have hrec_Bq : (recSum B_q : ℝ) = ∑ n ∈ F_qd, ((q * d : ℝ) / (n : ℝ)) := by
    rw [cast_recSum, Finset.sum_image hinj_Bq]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hmul : (q * d) * (n / (q * d)) = n := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.1
    have hn_pos : 0 < n := by
      have := (hA_mem n (hAI_sub (exactDivSub_subset A_I q (Finset.mem_filter.mp hn).1))).1
      exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
    have hm_pos : 0 < n / (q * d) := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
    have hmulR : ((q : ℝ) * (d : ℝ)) * ((n / (q * d) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hmR : ((n / (q * d) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hnR, hmR]; linarith
  have hBq_rec_ge : L ^ (-(2 / 99 : ℝ) / 2) ≤ (recSum B_q : ℝ) := by
    rw [hrec_Bq, show -(2 / 99 : ℝ) / 2 = -(1 : ℝ) / 99 by ring]
    have h1 : (C_mult / (8 * LL ^ 2)) * L ^ (-(1 : ℝ) / 100) ≤
        C_mult * (recSumAt A_I q : ℝ) / L ^ ((2 : ℝ) / k) := by
      rw [hL_2k, neg_div, Real.rpow_neg hL_pos.le, ← one_div]
      have hle := mul_le_mul_of_nonneg_left hq_large.le hC_mult_pos.le
      have hdiv := div_le_div_of_nonneg_right hle (by positivity : 0 ≤ 4 * LL ^ 2)
      refine (le_of_eq ?_).trans hdiv; ring
    have h2 : L ^ (-(1 : ℝ) / 99) ≤ (C_mult / (8 * LL ^ 2)) * L ^ (-(1 : ℝ) / 100) := by
      have hsplit : L ^ (-(1 : ℝ) / 100) = L ^ (-(1 : ℝ) / 99) * L ^ ((1 : ℝ) / 9900) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hge1 : 1 ≤ (C_mult / (8 * LL ^ 2)) * L ^ ((1 : ℝ) / 9900) := by
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]
        have := mul_le_mul_of_nonneg_left hBq_thr hC_mult_pos.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hC_mult_pos.ne'] at this
      rw [hsplit, ← mul_assoc, mul_right_comm]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hL_pos.le _) hge1
    exact (h2.trans h1).trans hd_sum
  have hBq_ω : ∀ m ∈ B_q,
      (1 - 2 / 99 : ℝ) * LL ≤ (ArithmeticFunction.cardDistinctFactors m : ℝ) ∧
        (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤ 2 * LL := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hnF, rfl⟩
    rcases Finset.mem_filter.mp hnF with ⟨hn_ex, hqd_dvd, hqd_cop⟩
    rcases mem_exactDivSub.mp hn_ex with ⟨hnAI, hq_dvd, hq_cop⟩
    set m' := n / (q * d)
    have hmul : (q * d) * m' = n := Nat.mul_div_cancel' hqd_dvd
    have hn_pos : 0 < n := by
      exact_mod_cast (by linarith [(hA_mem n (hAI_sub hnAI)).1] : (0 : ℝ) < (n : ℝ))
    have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
    have hdm_eq : n / q = d * m' := by
      rw [show n = q * (d * m') by rw [← hmul]; ring, Nat.mul_div_cancel_left _ hq_pos]
    have hq_cop_d : q.Coprime d := hq_cop.coprime_dvd_right ⟨m', hdm_eq⟩
    have hω_n : ArithmeticFunction.cardDistinctFactors n =
        1 + ArithmeticFunction.cardDistinctFactors d +
          ArithmeticFunction.cardDistinctFactors m' := by
      rw [← hmul, cardDistinctFactors_mul_of_coprime hqd_pos.ne' hm'_pos.ne' hqd_cop,
        cardDistinctFactors_mul_of_coprime hq_pos.ne' hd_pos.ne' hq_cop_d,
        cardDistinctFactors_primePow (isPrimePow_of_mem_primePowersIn hqA)]
    have hω_nR : (ArithmeticFunction.cardDistinctFactors n : ℝ) =
        1 + (ArithmeticFunction.cardDistinctFactors d : ℝ) +
          (ArithmeticFunction.cardDistinctFactors m' : ℝ) := by exact_mod_cast hω_n
    obtain ⟨hω_lo, hω_hi⟩ := hA_ω n (hAI_sub hnAI)
    have hd_ω' : (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤ (1 / 200 : ℝ) * LL :=
      hd_ω.trans (mul_le_mul_of_nonneg_right hk_omega hLL_pos.le)
    refine ⟨?_, ?_⟩
    · have h1_le : (1 : ℝ) ≤ (1 / 200 : ℝ) * LL := by linarith
      linarith
    · have : (0 : ℝ) ≤ (ArithmeticFunction.cardDistinctFactors d : ℝ) := Nat.cast_nonneg _
      linarith
  have hsum_Bq := hrtop B_q hBq_rec_ge (fun m hm ↦ (hBq_ω m hm).1) (fun m hm ↦ (hBq_ω m hm).2)
  rw [show (1 - 2 * (2 / 99 : ℝ)) = 95 / 99 by ring] at hsum_Bq
  have hBq_pp_sub : primePowersIn B_q ⊆ (primePowersIn A).filter (fun r : ℕ ↦ (r : ℤ) ∣ x_q) := by
    intro r hr
    rcases mem_primePowersIn.mp hr with ⟨hr_pp, m, hm_ex⟩
    rcases mem_exactDivSub.mp hm_ex with ⟨hm_Bq, hr_dvd_m, hr_cop_m⟩
    rcases Finset.mem_image.mp hm_Bq with ⟨n, hnF, rfl⟩
    rcases Finset.mem_filter.mp hnF with ⟨hn_ex, hqd_dvd, hqd_cop⟩
    set m' := n / (q * d)
    have hmul : (q * d) * m' = n := Nat.mul_div_cancel' hqd_dvd
    have hr_dvd_n : r ∣ n := hr_dvd_m.trans ⟨q * d, by rw [← hmul]; ring⟩
    have hr_pos : 0 < r := hr_pp.pos
    have hdiv_eq : n / r = (q * d) * (m' / r) := by
      have hm_eq : r * (m' / r) = m' := Nat.mul_div_cancel' hr_dvd_m
      have hmul2 : r * ((q * d) * (m' / r)) = n := by
        calc r * ((q * d) * (m' / r))
            = (q * d) * (r * (m' / r)) := by ring
          _ = q * d * m' := by rw [hm_eq]
          _ = n := hmul
      rw [← hmul2, Nat.mul_div_cancel_left _ hr_pos]
    have hr_cop_qd : r.Coprime (q * d) := (hqd_cop.coprime_dvd_right hr_dvd_m).symm
    have hnA : n ∈ A := hAI_sub (exactDivSub_subset A_I q hn_ex)
    have hn_ex_r : n ∈ exactDivSub A r :=
      mem_exactDivSub.mpr ⟨hnA, hr_dvd_n, hdiv_eq ▸ hr_cop_qd.mul_right hr_cop_m⟩
    exact Finset.mem_filter.mpr ⟨mem_primePowersIn.mpr ⟨hr_pp, n, hn_ex_r⟩,
      (Int.natCast_dvd_natCast.mpr hr_dvd_n).trans (hall_dvd_xq n hnF)⟩
  refine ⟨x_q, hx_lo, hx_hi, hq_dvd_xq, ?_⟩
  have h0352 : (0.352 : ℝ) * LL ≤ (95 / 99 : ℝ) * Real.exp (-1) * LL :=
    mul_le_mul_of_nonneg_right ninety_five_div_ninety_nine_mul_exp_neg_one_gt.le hLL_pos.le
  exact (h0352.trans hsum_Bq).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ ↦ 1 / (r : ℝ))
      hBq_pp_sub fun _ _ _ ↦ by positivity)

private lemma prop_tech_interval_core
    {c_mult C_mult C_gcd : ℝ} {N : ℕ} (hN16 : 16 ≤ N) (hL16 : 16 ≤ Real.log (N : ℝ))
    {M α β : ℝ} (hα_half : 1 / 2 < α) (hM_lo : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M) (hM_hi : M ≤ (N : ℝ))
    (hLL200 : 200 ≤ Real.log (Real.log (N : ℝ)))
    (hLL_4α : 4 * α ≤ Real.log (Real.log (N : ℝ)))
    (hc_mult_pos : 0 < c_mult) (hC_mult_pos : 0 < C_mult)
    (hLL_cmult : Real.exp (1 / c_mult) ≤ Real.log (Real.log (N : ℝ)))
    (hk_exp : Real.exp 1000 ≤
      Real.log (Real.log (N : ℝ)) / Real.log (2 * Real.log (Real.log (N : ℝ))))
    (hBq_thr : (8 / C_mult) * (Real.log (Real.log (N : ℝ))) ^ 2 ≤
      (Real.log (N : ℝ)) ^ ((1 : ℝ) / 9900))
    (hloss_thr : 14 * (Real.log (Real.log (N : ℝ))) ^ 1 ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 10100))
    (hA2_thr : 13 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 101) ≤
      (N : ℝ) ^ ((α - β) / Real.log (Real.log (N : ℝ))))
    (hgcd_small : C_gcd * Real.log (Real.log (Real.log (N : ℝ))) ≤
      (0.005 : ℝ) * Real.log (Real.log (N : ℝ)))
    (hmert : ∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ)) ≤
      (1 + 1 / 200 : ℝ) * Real.log (Real.log (N : ℝ)))
    (hwig : ∀ g : ℕ, 1 ≤ g → g ≤ N ^ 2 →
      (g.divisors.card : ℝ) ≤ (N : ℝ) ^ (β / Real.log (Real.log (N : ℝ))))
    (hmult : ∀ (M' k : ℝ) (A' : Finset ℕ) (q : ℕ),
      (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M' → M' ≤ (N : ℝ) →
      1 < k → k ≤ c_mult * Real.log (Real.log (N : ℝ)) →
      (∀ n ∈ A', M' ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
      (∀ n ∈ A', (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
        (Real.log (N : ℝ)) ^ ((1 : ℝ) / k)) →
      (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) ≤ (recSumAt A' q : ℝ) →
      ∃ d : ℕ, 0 < d ∧
        M' * Real.exp (-((Real.log (N : ℝ)) ^ (1 - (1 : ℝ) / k))) < (q : ℝ) * (d : ℝ) ∧
        (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤
          5 / Real.log k * Real.log (Real.log (N : ℝ)) ∧
        C_mult * (recSumAt A' q : ℝ) / (Real.log (N : ℝ)) ^ ((2 : ℝ) / k) ≤
          ∑ n ∈ (exactDivSub A' q).filter
              (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d))),
            ((q * d : ℝ) / (n : ℝ)))
    (hgcd : ∀ n₁ n₂ : ℤ, 0 < (n₁ - n₂).natAbs → (n₁ - n₂).natAbs ≤ N →
      ∑ q ∈ (Finset.Icc 1 N).filter (fun q : ℕ ↦ IsPrimePow q ∧ (q : ℤ) ∣ n₁ ∧ (q : ℤ) ∣ n₂),
        (1 / (q : ℝ)) ≤ C_gcd * Real.log (Real.log (Real.log (N : ℝ))))
    (hrtop : ∀ B : Finset ℕ,
      (Real.log (N : ℝ)) ^ (-(2 / 99 : ℝ) / 2) ≤ (recSum B : ℝ) →
      (∀ m ∈ B, (1 - 2 / 99 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
        (ArithmeticFunction.cardDistinctFactors m : ℝ)) →
      (∀ m ∈ B, (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤
        2 * Real.log (Real.log (N : ℝ))) →
      (1 - 2 * (2 / 99 : ℝ)) * Real.exp (-1) * Real.log (Real.log (N : ℝ)) ≤
        ∑ r ∈ primePowersIn B, (1 / (r : ℝ)))
    {A : Finset ℕ} (hA_mem : ∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ))
    (hA_ω : ∀ n ∈ A, (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
      (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)))
    (hRA_ge : (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 101) ≤ (recSum A : ℝ))
    (hRAt_ge : ∀ q ∈ primePowersIn A, (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 100) ≤ (recSumAt A q : ℝ))
    {a b : ℝ} (hba : b - a ≤ M * (N : ℝ) ^ (-α / Real.log (Real.log (N : ℝ))))
    (hn2a : ¬ (M / Real.log (N : ℝ) ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
      ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x) (Classical.decPred _) A).card : ℝ)))
    (hn2b : ¬ (∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧
      ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
        ((@Finset.filter ℕ (fun n : ℕ ↦
          ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
            (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
          M / (2 * (q : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)))
        (Classical.decPred _) (primePowersIn A), (q : ℤ) ∣ x)) :
    (¬ (∑ q ∈ primePowersIn A, (1 / (q : ℝ)) ≤ (2 / 3 : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      (∃ B ⊆ A, (1 / 3 : ℝ) * (recSum A : ℝ) ≤ (recSum B : ℝ) ∧
        ∑ q ∈ primePowersIn B, (1 / (q : ℝ)) ≤ (2 / 3 : ℝ) * Real.log (Real.log (N : ℝ))) := by
  classical
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hM_lo
  have hk_hi : LL / Real.log (2 * LL) ≤ c_mult * LL := by
    have h2LL : Real.exp (1 / c_mult) ≤ 2 * LL := by linarith
    have hlog_ge : 1 / c_mult ≤ Real.log (2 * LL) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2LL
    have hlog_pos : 0 < Real.log (2 * LL) := lt_of_lt_of_le (div_pos one_pos hc_mult_pos) hlog_ge
    rw [div_le_iff₀ hlog_pos]
    have h1 : 1 ≤ c_mult * Real.log (2 * LL) := by
      have := mul_le_mul_of_nonneg_left hlog_ge hc_mult_pos.le
      rwa [mul_one_div_cancel hc_mult_pos.ne'] at this
    calc LL = 1 * LL := (one_mul LL).symm
      _ ≤ (c_mult * Real.log (2 * LL)) * LL := mul_le_mul_of_nonneg_right h1 hLL_pos.le
      _ = c_mult * LL * Real.log (2 * LL) := by ring
  have hk_omega : 5 / Real.log (LL / Real.log (2 * LL)) ≤ 1 / 200 := by
    have hlog_k : 1000 ≤ Real.log (LL / Real.log (2 * LL)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1000) hk_exp
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hL_half : L ^ (-(1 : ℝ) / 2) ≤ 1 / (2 * L ^ ((1 : ℝ) / 100)) := by
    rw [one_div, mul_inv_rev, ← Real.rpow_neg hL_pos.le, ← neg_div]
    have hsplit : L ^ (-(1 : ℝ) / 2) = L ^ (-(49 : ℝ) / 100) * L ^ (-(1 : ℝ) / 100) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    rw [hsplit]
    have h16_pow : L ^ (-(49 : ℝ) / 100) ≤ (2 : ℝ)⁻¹ := by
      have hge : (2 : ℝ) ≤ L ^ ((49 : ℝ) / 100) := by
        have h4 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two]; norm_num
        exact h4 ▸ (Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      rw [neg_div, Real.rpow_neg hL_pos.le]
      exact inv_anti₀ two_pos hge
    exact (mul_le_mul_of_nonneg_right h16_pow
      (Real.rpow_nonneg hL_pos.le _)).trans_eq (mul_comm _ _)
  have hcard_lt : (((@Finset.filter ℕ (fun n : ℕ ↦
      ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x)
        (Classical.decPred _) A).card : ℝ)) < M / L := lt_of_not_ge hn2a
  have h0_not : ¬ (a ≤ 0 ∧ 0 ≤ b) := fun ⟨ha0, h0b⟩ ↦
    hn2b ⟨0, by simpa using ha0, by simpa using h0b, fun _ _ ↦ dvd_zero _⟩
  let I_Z : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋
  have hIZ_ne_zero : ∀ x ∈ I_Z, x ≠ 0 := fun x hx h0 ↦ by
    subst h0; exact h0_not (by simpa using mem_Icc_ceil_floor_iff.mp hx)
  have hIZ_nonempty : I_Z.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hfilt_eq : @Finset.filter ℕ (fun n : ℕ ↦
        ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x) (Classical.decPred _) A = A := by
      ext n; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _ x hx1 hx2
      have hxI : x ∈ I_Z := mem_Icc_ceil_floor_iff.mpr ⟨hx1, hx2⟩
      rw [hemp] at hxI; exact absurd hxI (Finset.notMem_empty x)
    have hRA_ub : (recSum A : ℝ) ≤ (A.card : ℝ) / M := by
      rw [cast_recSum]
      exact (Finset.sum_le_sum fun n hn ↦ one_div_le_one_div_of_le hM_pos (hA_mem n hn).1).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])
    have hcardA : M / L ≤ (A.card : ℝ) := by
      have h1 : L ^ (-1 : ℝ) ≤ L ^ (-(1 : ℝ) / 101) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_neg hL_pos.le, Real.rpow_one, inv_eq_one_div] at h1
      have hmul := mul_le_mul_of_nonneg_left ((h1.trans hRA_ge).trans hRA_ub) hM_pos.le
      field_simp [hM_pos.ne', hL_pos.ne'] at hmul ⊢; linarith
    rw [hfilt_eq] at hcard_lt; linarith
  let Bad : Finset ℕ := @Finset.filter ℕ (fun n : ℕ ↦
    ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x) (Classical.decPred _) A
  let A_I : Finset ℕ := A \ Bad
  have hAI_sub : A_I ⊆ A := Finset.sdiff_subset
  have hAI_dvd : ∀ n ∈ A_I, ∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧ (n : ℤ) ∣ x := fun n hn ↦ by
    rcases Finset.mem_sdiff.mp hn with ⟨hnA, hnBad⟩
    have hnot : ¬ (∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x) := fun hall ↦
      hnBad (Finset.mem_filter.mpr ⟨hnA, hall⟩)
    push Not at hnot; exact hnot
  let D_I : Finset ℕ := @Finset.filter ℕ (fun q : ℕ ↦
    ((@Finset.filter ℕ (fun n : ℕ ↦
      ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
        (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
      M / (2 * (q : ℝ) * L ^ ((1 : ℝ) / 100))) (Classical.decPred _) (primePowersIn A)
  let E_I : Finset ℕ := (primePowersIn A).filter (fun q ↦
    1 / (2 * L ^ ((1 : ℝ) / 100)) < (recSumAt A_I q : ℝ))
  have hDI_sub_EI : D_I ⊆ E_I := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hq_pp, hq_bad_lt⟩
    refine Finset.mem_filter.mpr ⟨hq_pp, ?_⟩
    let Bad_q := @Finset.filter ℕ (fun n : ℕ ↦
      ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
        (Classical.decPred _) (exactDivSub A q)
    have hex_sdiff : exactDivSub A_I q = exactDivSub A q \ Bad_q := by
      ext n; simp only [A_I, Bad, Bad_q, mem_exactDivSub, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    have hdiff_sum : (recSumAt A q : ℝ) - (recSumAt A_I q : ℝ) =
        ∑ n ∈ Bad_q, ((q : ℝ) / (n : ℝ)) := by
      rw [cast_recSumAt, cast_recSumAt, hex_sdiff,
        Finset.sum_sdiff_eq_sub (Finset.filter_subset _ _), sub_sub_cancel]
    have hq_posR : (0 : ℝ) < q := Nat.cast_pos.mpr (pos_of_mem_primePowersIn hq_pp)
    have hbad_sum : ∑ n ∈ Bad_q, ((q : ℝ) / (n : ℝ)) <
        1 / (2 * L ^ ((1 : ℝ) / 100)) := by
      have hle : ∑ n ∈ Bad_q, ((q : ℝ) / (n : ℝ)) ≤ (Bad_q.card : ℝ) * ((q : ℝ) / M) := by
        calc ∑ n ∈ Bad_q, ((q : ℝ) / (n : ℝ))
            ≤ ∑ _n ∈ Bad_q, ((q : ℝ) / M) := Finset.sum_le_sum fun n hn ↦
              div_le_div_of_nonneg_left hq_posR.le hM_pos
                (hA_mem n (exactDivSub_subset A q (Finset.mem_filter.mp hn).1)).1
          _ = (Bad_q.card : ℝ) * ((q : ℝ) / M) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hlt := mul_lt_mul_of_pos_right hq_bad_lt (div_pos hq_posR hM_pos)
      have heq : (M / (2 * (q : ℝ) * L ^ ((1 : ℝ) / 100))) * ((q : ℝ) / M) =
          1 / (2 * L ^ ((1 : ℝ) / 100)) := by field_simp [hq_posR.ne', hM_pos.ne']
      exact hle.trans_lt (hlt.trans_eq heq)
    have hRAt : 1 / L ^ ((1 : ℝ) / 100) ≤ (recSumAt A q : ℝ) := by
      have h := hRAt_ge q hq_pp
      rwa [neg_div, Real.rpow_neg hL_pos.le, inv_eq_one_div] at h
    have hsum_add : 1 / (2 * L ^ ((1 : ℝ) / 100)) + 1 / (2 * L ^ ((1 : ℝ) / 100)) =
        1 / L ^ ((1 : ℝ) / 100) := by ring
    linarith
  let S_x : ℤ → Finset ℕ := fun x ↦ (primePowersIn A).filter (fun r : ℕ ↦ (r : ℤ) ∣ x)
  let H : Finset ℤ := I_Z.filter (fun x ↦ (0.352 : ℝ) * LL ≤ ∑ r ∈ S_x x, (1 / (r : ℝ)))
  have hEI_heavy : ∀ q ∈ E_I, ∃ x ∈ H, (q : ℤ) ∣ x := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hq_pp, hq_gt⟩
    obtain ⟨x, hx1, hx2, hqx, hsum_x⟩ := heavy_point_of_large_recSumAt hN16 hα_half hM_lo hM_hi
      hLL200 hk_hi hk_omega hL_half hBq_thr hC_mult_pos hmult hrtop hAI_sub hA_mem hA_ω hba
      hAI_dvd hq_pp hq_gt
    exact ⟨x, Finset.mem_filter.mpr ⟨mem_Icc_ceil_floor_iff.mpr ⟨hx1, hx2⟩, hsum_x⟩, hqx⟩
  have hpair_gcd : ∀ x₁ ∈ I_Z, ∀ x₂ ∈ I_Z, x₁ ≠ x₂ →
      ∑ r ∈ S_x x₁ ∩ S_x x₂, (1 / (r : ℝ)) ≤ (0.005 : ℝ) * LL := by
    intro x₁ hx₁ x₂ hx₂ hne
    obtain ⟨hx₁a, hx₁b⟩ := mem_Icc_ceil_floor_iff.mp hx₁
    obtain ⟨hx₂a, hx₂b⟩ := mem_Icc_ceil_floor_iff.mp hx₂
    have hpos_diff : 0 < (x₁ - x₂).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hle_diff : (x₁ - x₂).natAbs ≤ N := by
      have habs : |((x₁ - x₂ : ℤ) : ℝ)| ≤ (N : ℝ) := by
        rw [Int.cast_sub]
        have h1 : |(x₁ : ℝ) - (x₂ : ℝ)| ≤ b - a := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : (N : ℝ) ^ (-α / LL) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hLL_pos.le)
        exact h1.trans ((hba.trans (mul_le_of_le_one_right hM_pos.le h2)).trans hM_hi)
      rw [← natAbs_cast_real] at habs
      exact_mod_cast habs
    have hsub_inter : S_x x₁ ∩ S_x x₂ ⊆
        (Finset.Icc 1 N).filter (fun r : ℕ ↦ IsPrimePow r ∧ (r : ℤ) ∣ x₁ ∧ (r : ℤ) ∣ x₂) := by
      intro r hr
      rcases Finset.mem_inter.mp hr with ⟨hr1, hr2⟩
      rcases Finset.mem_filter.mp hr1 with ⟨hrA, hd1⟩
      have hQA_le : r ≤ N := (Nat.mem_primePowersLE.mp
        (primePowersIn_subset_primePowersLE
          (fun n hn ↦ by exact_mod_cast (hA_mem n hn).2) hrA)).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos_of_mem_primePowersIn hrA, hQA_le⟩,
        isPrimePow_of_mem_primePowersIn hrA, hd1, (Finset.mem_filter.mp hr2).2⟩
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub_inter fun _ _ _ ↦ by positivity).trans
      (hgcd x₁ x₂ hpos_diff hle_diff)).trans hgcd_small
  have hQA_sum_le : ∑ r ∈ primePowersIn A, (1 / (r : ℝ)) ≤ (1 + 1 / 200 : ℝ) * LL :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (primePowersIn_subset_primePowersLE fun n hn ↦ by exact_mod_cast (hA_mem n hn).2)
      fun _ _ _ ↦ by positivity).trans hmert
  have hH_le2 : H.card ≤ 2 := by
    by_contra hgt2
    obtain ⟨T, hTH, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ H.card)
    obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, rfl⟩ := Finset.card_eq_three.mp hT3
    have hw₁H : w₁ ∈ H := hTH (by simp)
    have hw₂H : w₂ ∈ H := hTH (by simp)
    have hw₃H : w₃ ∈ H := hTH (by simp)
    have hbonf := bonferroni_three (primePowersIn A) (S_x w₁) (S_x w₂) (S_x w₃)
      (fun r : ℕ ↦ 1 / (r : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hs1 := (Finset.mem_filter.mp hw₁H).2
    have hs2 := (Finset.mem_filter.mp hw₂H).2
    have hs3 := (Finset.mem_filter.mp hw₃H).2
    have hp12 := hpair_gcd w₁ (Finset.mem_filter.mp hw₁H).1 w₂ (Finset.mem_filter.mp hw₂H).1 hw12
    have hp13 := hpair_gcd w₁ (Finset.mem_filter.mp hw₁H).1 w₃ (Finset.mem_filter.mp hw₃H).1 hw13
    have hp23 := hpair_gcd w₂ (Finset.mem_filter.mp hw₂H).1 w₃ (Finset.mem_filter.mp hw₃H).1 hw23
    linarith
  have hH_ne0 : H.card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero] at h0
    obtain ⟨x₀, hx₀⟩ := hIZ_nonempty
    rcases mem_Icc_ceil_floor_iff.mp hx₀ with ⟨hx₀a, hx₀b⟩
    refine hn2b ⟨x₀, hx₀a, hx₀b, fun q hqD ↦ ?_⟩
    obtain ⟨x, hxH, _⟩ := hEI_heavy q (hDI_sub_EI hqD)
    rw [h0] at hxH; exact absurd hxH (Finset.notMem_empty x)
  have hH_ne1 : H.card ≠ 1 := fun h1 ↦ by
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
    have hwH : w ∈ H := hw_eq ▸ Finset.mem_singleton_self w
    rcases mem_Icc_ceil_floor_iff.mp (Finset.mem_filter.mp hwH).1 with ⟨hwa, hwb⟩
    refine hn2b ⟨w, hwa, hwb, fun q hqD ↦ ?_⟩
    obtain ⟨x, hxH, hqx⟩ := hEI_heavy q (hDI_sub_EI hqD)
    rw [hw_eq, Finset.mem_singleton] at hxH; exact hxH ▸ hqx
  have hH_eq2 : H.card = 2 := by omega
  obtain ⟨w₁, w₂, hw_ne, hH_pair⟩ := Finset.card_eq_two.mp hH_eq2
  have hw₁H : w₁ ∈ H := hH_pair ▸ Finset.mem_insert_self w₁ {w₂}
  have hw₂H : w₂ ∈ H := hH_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
  have hw₁I : w₁ ∈ I_Z := (Finset.mem_filter.mp hw₁H).1
  have hw₂I : w₂ ∈ I_Z := (Finset.mem_filter.mp hw₂H).1
  have hs_w1 : (0.352 : ℝ) * LL ≤ ∑ r ∈ S_x w₁, (1 / (r : ℝ)) := (Finset.mem_filter.mp hw₁H).2
  have hs_w2 : (0.352 : ℝ) * LL ≤ ∑ r ∈ S_x w₂, (1 / (r : ℝ)) := (Finset.mem_filter.mp hw₂H).2
  have hp_w12 := hpair_gcd w₁ hw₁I w₂ hw₂I hw_ne
  have hbonf2 := bonferroni_two (primePowersIn A) (S_x w₁) (S_x w₂)
    (fun r : ℕ ↦ 1 / (r : ℝ)) (fun _ _ ↦ by positivity)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_gt_23 : ¬ (∑ q ∈ primePowersIn A, (1 / (q : ℝ)) ≤ (2 / 3 : ℝ) * LL) := by linarith
  refine ⟨hsum_gt_23, ?_⟩
  let A₁ : Finset ℕ := A.filter (fun n ↦ (n : ℤ) ∣ w₁)
  let A₂ : Finset ℕ := A.filter (fun n ↦ (n : ℤ) ∣ w₂)
  let A₀ : Finset ℕ := A \ (A₁ ∪ A₂)
  have hA1_sum : ∑ q ∈ primePowersIn A₁, (1 / (q : ℝ)) ≤ (2 / 3 : ℝ) * LL := by
    have hsub1 : primePowersIn A₁ ⊆ S_x w₁ := fun q hq ↦ by
      obtain ⟨n, hn⟩ := nonempty_exactDivSub_of_mem_primePowersIn hq
      rcases mem_exactDivSub.mp hn with ⟨hnA1, hqn, _⟩
      exact Finset.mem_filter.mpr ⟨primePowersIn_mono (Finset.filter_subset _ _) hq,
        (Int.natCast_dvd_natCast.mpr hqn).trans (Finset.mem_filter.mp hnA1).2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub1 (f := fun q : ℕ ↦ 1 / (q : ℝ))
      fun _ _ _ ↦ by positivity
    linarith
  have hA2_sum : ∑ q ∈ primePowersIn A₂, (1 / (q : ℝ)) ≤ (2 / 3 : ℝ) * LL := by
    have hsub2 : primePowersIn A₂ ⊆ S_x w₂ := fun q hq ↦ by
      obtain ⟨n, hn⟩ := nonempty_exactDivSub_of_mem_primePowersIn hq
      rcases mem_exactDivSub.mp hn with ⟨hnA2, hqn, _⟩
      exact Finset.mem_filter.mpr ⟨primePowersIn_mono (Finset.filter_subset _ _) hq,
        (Int.natCast_dvd_natCast.mpr hqn).trans (Finset.mem_filter.mp hnA2).2⟩
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (f := fun q : ℕ ↦ 1 / (q : ℝ))
      fun _ _ _ ↦ by positivity
    linarith
  by_cases hA1_big : (1 / 3 : ℝ) * (recSum A : ℝ) ≤ (recSum A₁ : ℝ)
  · exact ⟨A₁, Finset.filter_subset _ _, hA1_big, hA1_sum⟩
  · by_cases hA2_big : (1 / 3 : ℝ) * (recSum A : ℝ) ≤ (recSum A₂ : ℝ)
    · exact ⟨A₂, Finset.filter_subset _ _, hA2_big, hA2_sum⟩
    · exfalso
      have hRA_cover : (recSum A : ℝ) ≤ (recSum A₀ : ℝ) + (recSum A₁ : ℝ) + (recSum A₂ : ℝ) := by
        have h1 := (Rat.cast_le (K := ℝ)).mpr (recSum_le_recSum_sdiff_add A (A₁ ∪ A₂))
        have h2 := (Rat.cast_le (K := ℝ)).mpr (recSum_union_le A₁ A₂)
        push_cast at h1 h2; linarith
      have hRA0_ge : (1 / 3 : ℝ) * L ^ (-(1 : ℝ) / 101) ≤ (recSum A₀ : ℝ) := by linarith
      let A' : Finset ℕ := (A_I ∩ A₀).filter
        (fun n ↦ ∀ q ∈ primePowersIn A, n ∈ exactDivSub A q → q ∈ E_I)
      have hA0_sdiff_sub : A₀ \ A' ⊆
          Bad ∪ (primePowersIn A \ E_I).biUnion (fun q ↦ exactDivSub A_I q) := by
        intro n hn
        rcases Finset.mem_sdiff.mp hn with ⟨hnA0, hnNotA'⟩
        have hnA : n ∈ A := Finset.sdiff_subset hnA0
        by_cases hnBad : n ∈ Bad
        · exact Finset.mem_union_left _ hnBad
        · have hnAI : n ∈ A_I := Finset.mem_sdiff.mpr ⟨hnA, hnBad⟩
          have hnot_all : ¬ (∀ q ∈ primePowersIn A, n ∈ exactDivSub A q → q ∈ E_I) := fun hall ↦
            hnNotA' (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hnAI, hnA0⟩, hall⟩)
          push Not at hnot_all
          obtain ⟨q, hqA, hn_ex, hq_notE⟩ := hnot_all
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨q, Finset.mem_sdiff.mpr ⟨hqA, hq_notE⟩,
              mem_exactDivSub.mpr ⟨hnAI, (mem_exactDivSub.mp hn_ex).2⟩⟩)
      have hBad_rec : (recSum Bad : ℝ) ≤ 1 / L := by
        have h1 : (recSum Bad : ℝ) ≤ (Bad.card : ℝ) / M := by
          rw [cast_recSum]
          exact (Finset.sum_le_sum fun n hn ↦ one_div_le_one_div_of_le hM_pos
            (hA_mem n (Finset.filter_subset _ _ hn)).1).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])
        exact h1.trans ((div_le_div_of_nonneg_right hcard_lt.le hM_pos.le).trans_eq
          (by field_simp [hM_pos.ne']))
      have hbiU_rec : (recSum ((primePowersIn A \ E_I).biUnion (exactDivSub A_I)) : ℝ) ≤
          L ^ (-(1 : ℝ) / 100) * LL := by
        have hsum_biU : (recSum ((primePowersIn A \ E_I).biUnion (exactDivSub A_I)) : ℝ) ≤
            ∑ q ∈ primePowersIn A \ E_I, (recSum (exactDivSub A_I q) : ℝ) := by
          induction (primePowersIn A \ E_I) using Finset.induction_on with
          | empty => simp
          | insert q s hq ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hq]
            have h1 := (Rat.cast_le (K := ℝ)).mpr
              (recSum_union_le (exactDivSub A_I q) (s.biUnion (exactDivSub A_I)))
            push_cast at h1; linarith
        have hterm : ∀ q ∈ primePowersIn A \ E_I,
            (recSum (exactDivSub A_I q) : ℝ) ≤
              (1 / (2 * L ^ ((1 : ℝ) / 100))) * (1 / (q : ℝ)) := fun q hq ↦ by
          rcases Finset.mem_sdiff.mp hq with ⟨hqA, hqNotE⟩
          have hle : (recSumAt A_I q : ℝ) ≤ 1 / (2 * L ^ ((1 : ℝ) / 100)) :=
            le_of_not_gt fun hgt ↦ hqNotE (Finset.mem_filter.mpr ⟨hqA, hgt⟩)
          have hq0 : q ≠ 0 := (pos_of_mem_primePowersIn hqA).ne'
          have heq := congrArg (Rat.cast (K := ℝ)) (recSum_exactDivSub_eq (A := A_I) hq0)
          simp only [Rat.cast_div, Rat.cast_natCast] at heq
          rw [heq, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right hle (by positivity)
        have hsum_pp : (1 / (2 * L ^ ((1 : ℝ) / 100))) * ((1 + 1 / 200 : ℝ) * LL) ≤
            L ^ (-(1 : ℝ) / 100) * LL := by
          rw [neg_div, Real.rpow_neg hL_pos.le, ← one_div]
          have heq : (1 / (2 * L ^ ((1 : ℝ) / 100))) * ((1 + 1 / 200 : ℝ) * LL) =
              ((1 + 1 / 200 : ℝ) / 2) * ((1 / L ^ ((1 : ℝ) / 100)) * LL) := by ring
          rw [heq]
          exact mul_le_of_le_one_left (by positivity) (by norm_num)
        calc (recSum ((primePowersIn A \ E_I).biUnion (exactDivSub A_I)) : ℝ)
            ≤ ∑ q ∈ primePowersIn A \ E_I,
                (1 / (2 * L ^ ((1 : ℝ) / 100))) * (1 / (q : ℝ)) :=
              hsum_biU.trans (Finset.sum_le_sum hterm)
          _ = (1 / (2 * L ^ ((1 : ℝ) / 100))) *
                ∑ q ∈ primePowersIn A \ E_I, (1 / (q : ℝ)) := (Finset.mul_sum _ _ _).symm
          _ ≤ (1 / (2 * L ^ ((1 : ℝ) / 100))) * ((1 + 1 / 200 : ℝ) * LL) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
                Finset.sdiff_subset fun _ _ _ ↦ by positivity).trans hQA_sum_le) (by positivity)
          _ ≤ L ^ (-(1 : ℝ) / 100) * LL := hsum_pp
      have hloss_le : (recSum (A₀ \ A') : ℝ) ≤ (1 / 6 : ℝ) * L ^ (-(1 : ℝ) / 101) := by
        have h1 : (recSum (A₀ \ A') : ℝ) ≤ (recSum Bad : ℝ) +
            (recSum ((primePowersIn A \ E_I).biUnion (exactDivSub A_I)) : ℝ) := by
          have hle := (Rat.cast_le (K := ℝ)).mpr
            ((recSum_mono hA0_sdiff_sub).trans (recSum_union_le _ _))
          simpa only [Rat.cast_add] using hle
        have h1L : 1 / L ≤ L ^ (-(1 : ℝ) / 100) * LL := by
          rw [one_div, ← Real.rpow_neg_one]
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans
            (le_mul_of_one_le_right (Real.rpow_nonneg hL_pos.le _) (by linarith))
        have h14 : 2 * (L ^ (-(1 : ℝ) / 100) * LL) ≤ (1 / 6 : ℝ) * L ^ (-(1 : ℝ) / 101) := by
          have hsplit : L ^ (-(1 : ℝ) / 101) =
              L ^ (-(1 : ℝ) / 100) * L ^ ((1 : ℝ) / 10100) := by
            rw [← Real.rpow_add hL_pos]; norm_num
          rw [pow_one] at hloss_thr
          rw [hsplit]
          have hmul := mul_le_mul_of_nonneg_left hloss_thr
            (Real.rpow_nonneg hL_pos.le (-(1 : ℝ) / 100))
          have hpos100 : 0 ≤ L ^ (-(1 : ℝ) / 100) := Real.rpow_nonneg hL_pos.le _
          have h3 : (2 : ℝ) * (L ^ (-(1 : ℝ) / 100) * LL) ≤
              (1 / 6 : ℝ) * (L ^ (-(1 : ℝ) / 100) * (14 * LL)) := by
            have : (0 : ℝ) ≤ L ^ (-(1 : ℝ) / 100) * LL := by positivity
            linarith
          exact h3.trans (mul_le_mul_of_nonneg_left hmul (by norm_num))
        linarith
      have hRA'_ge : (1 / 6 : ℝ) * L ^ (-(1 : ℝ) / 101) ≤ (recSum A' : ℝ) := by
        have hcov := (Rat.cast_le (K := ℝ)).mpr (recSum_le_recSum_sdiff_add A₀ A')
        push_cast at hcov; linarith
      have hcardA'_ge : (1 / 6 : ℝ) * M * L ^ (-(1 : ℝ) / 101) ≤ (A'.card : ℝ) := by
        have hRA'_ub : (recSum A' : ℝ) ≤ (A'.card : ℝ) / M := by
          rw [cast_recSum]
          exact (Finset.sum_le_sum fun n hn ↦ one_div_le_one_div_of_le hM_pos
            (hA_mem n (hAI_sub (Finset.mem_inter.mp (Finset.mem_filter.mp hn).1).1)).1).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])
        have hmul := mul_le_mul_of_nonneg_left (hRA'_ge.trans hRA'_ub) hM_pos.le
        rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul; linarith
      have hIZ_card_le : (I_Z.card : ℝ) ≤ 2 * M * (N : ℝ) ^ (-α / LL) := by
        obtain ⟨z₀, hz₀⟩ := hIZ_nonempty
        rcases Finset.mem_Icc.mp hz₀ with ⟨hz1, hz2⟩
        have hle_ab : ⌈a⌉ ≤ ⌊b⌋ + 1 := by omega
        have hcard_eq : (I_Z.card : ℝ) = (⌊b⌋ : ℝ) - (⌈a⌉ : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
          have htoNat : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          rw [htoNat]; push_cast; ring
        have hdiff_le : (⌊b⌋ : ℝ) - (⌈a⌉ : ℝ) ≤ b - a := by linarith [Int.floor_le b, Int.le_ceil a]
        have h1_le_scale : 1 ≤ M * (N : ℝ) ^ (-α / LL) := by
          have hpow : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ (N : ℝ) ^ (-α / LL) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by
              rw [div_le_div_iff₀ (by norm_num) hLL_pos]; linarith)
          calc (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN_ge1 (by norm_num)
            _ = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
                rw [← Real.rpow_add hN_pos]; norm_num
            _ ≤ M * (N : ℝ) ^ (-α / LL) := mul_le_mul hM_lo hpow (by positivity) (by positivity)
        linarith
      have hA'_cover : A' ⊆ I_Z.biUnion (fun x ↦ A'.filter (fun n : ℕ ↦ (n : ℤ) ∣ x)) := by
        intro n hn
        obtain ⟨x, hx1, hx2, hnx⟩ := hAI_dvd n (Finset.mem_inter.mp (Finset.mem_filter.mp hn).1).1
        exact Finset.mem_biUnion.mpr
          ⟨x, mem_Icc_ceil_floor_iff.mpr ⟨hx1, hx2⟩, Finset.mem_filter.mpr ⟨hn, hnx⟩⟩
      have hsum_fib : (A'.card : ℝ) ≤
          ∑ x ∈ I_Z, ((A'.filter (fun n : ℕ ↦ (n : ℤ) ∣ x)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hA'_cover).trans (Finset.card_biUnion_le)
      obtain ⟨x, hxI, hx_card⟩ : ∃ x ∈ I_Z,
          (A'.card : ℝ) ≤ (I_Z.card : ℝ) * ((A'.filter (fun n : ℕ ↦ (n : ℤ) ∣ x)).card : ℝ) := by
        by_contra hall_lt; push Not at hall_lt
        have hlt : ∑ x ∈ I_Z, ((A'.filter (fun n : ℕ ↦ (n : ℤ) ∣ x)).card : ℝ) <
            ∑ _x ∈ I_Z, (A'.card : ℝ) / (I_Z.card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hIZ_nonempty fun x hx ↦
            (lt_div_iff₀' (Nat.cast_pos.mpr hIZ_nonempty.card_pos)).mpr (hall_lt x hx)
        rw [Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hIZ_nonempty.card_pos.ne')] at hlt
        linarith
      let A'' : Finset ℕ := A'.filter (fun n : ℕ ↦ (n : ℤ) ∣ x)
      have hA''_gt : (N : ℝ) ^ (β / LL) < (A''.card : ℝ) := by
        have h1 : (1 / 6 : ℝ) * M * L ^ (-(1 : ℝ) / 101) ≤
            (2 * M * (N : ℝ) ^ (-α / LL)) * (A''.card : ℝ) :=
          (hcardA'_ge.trans hx_card).trans
            (mul_le_mul_of_nonneg_right hIZ_card_le (Nat.cast_nonneg _))
        have hmul_N : (N : ℝ) ^ (α / LL) * (N : ℝ) ^ (-α / LL) = 1 := by
          rw [← Real.rpow_add hN_pos, neg_div, add_neg_cancel, Real.rpow_zero]
        have h2 : (1 / 12 : ℝ) * (N : ℝ) ^ (α / LL) * L ^ (-(1 : ℝ) / 101) ≤
            (A''.card : ℝ) := by
          have hpos_rpow : 0 < (N : ℝ) ^ (α / LL) := Real.rpow_pos_of_pos hN_pos _
          have hmul := mul_le_mul_of_nonneg_left h1
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * M)) hpos_rpow.le)
          have hM_inv : (1 / (2 * M)) * (2 * M) = 1 :=
            one_div_mul_cancel (mul_ne_zero two_ne_zero hM_pos.ne')
          have hlhs : (1 / (2 * M) * (N : ℝ) ^ (α / LL)) *
              ((1 / 6 : ℝ) * M * L ^ (-(1 : ℝ) / 101)) =
              (1 / 12 : ℝ) * (N : ℝ) ^ (α / LL) * L ^ (-(1 : ℝ) / 101) := by
            calc (1 / (2 * M) * (N : ℝ) ^ (α / LL)) * ((1 / 6 : ℝ) * M * L ^ (-(1 : ℝ) / 101))
                = ((1 / 12 : ℝ) * ((1 / (2 * M)) * (2 * M))) *
                    ((N : ℝ) ^ (α / LL) * L ^ (-(1 : ℝ) / 101)) := by ring
              _ = (1 / 12 : ℝ) * (N : ℝ) ^ (α / LL) * L ^ (-(1 : ℝ) / 101) := by
                  rw [hM_inv, mul_one]; ring
          have hrhs : (1 / (2 * M) * (N : ℝ) ^ (α / LL)) *
              ((2 * M * (N : ℝ) ^ (-α / LL)) * (A''.card : ℝ)) = (A''.card : ℝ) := by
            calc (1 / (2 * M) * (N : ℝ) ^ (α / LL)) *
                  ((2 * M * (N : ℝ) ^ (-α / LL)) * (A''.card : ℝ))
                = (((1 / (2 * M)) * (2 * M)) *
                    ((N : ℝ) ^ (α / LL) * (N : ℝ) ^ (-α / LL))) * (A''.card : ℝ) := by ring
              _ = (A''.card : ℝ) := by rw [hM_inv, hmul_N, one_mul, one_mul]
          exact hlhs ▸ hrhs ▸ hmul
        have hsplit_N : (N : ℝ) ^ (α / LL) =
            (N : ℝ) ^ (β / LL) * (N : ℝ) ^ ((α - β) / LL) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
        have h13 : (13 : ℝ) / 12 ≤
            (1 / 12 : ℝ) * (N : ℝ) ^ ((α - β) / LL) * L ^ (-(1 : ℝ) / 101) := by
          have hmul := mul_le_mul_of_nonneg_right hA2_thr
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)
              (Real.rpow_nonneg hL_pos.le (-(1 : ℝ) / 101)))
          have hp : L ^ ((1 : ℝ) / 101) * L ^ (-(1 : ℝ) / 101) = 1 := by
            rw [← Real.rpow_add hL_pos, neg_div, add_neg_cancel, Real.rpow_zero]
          have hlhs : 13 * L ^ ((1 : ℝ) / 101) * (1 / 12 * L ^ (-(1 : ℝ) / 101)) = 13 / 12 := by
            calc 13 * L ^ ((1 : ℝ) / 101) * (1 / 12 * L ^ (-(1 : ℝ) / 101))
                = (13 / 12) * (L ^ ((1 : ℝ) / 101) * L ^ (-(1 : ℝ) / 101)) := by ring
              _ = 13 / 12 := by rw [hp, mul_one]
          rw [hlhs] at hmul; exact hmul.trans_eq (by ring)
        have hgt1 : (N : ℝ) ^ (β / LL) <
            (1 / 12 : ℝ) * (N : ℝ) ^ (α / LL) * L ^ (-(1 : ℝ) / 101) := by
          rw [hsplit_N]
          have hposB : 0 < (N : ℝ) ^ (β / LL) := Real.rpow_pos_of_pos hN_pos _
          have hmul := mul_le_mul_of_nonneg_left h13 hposB.le
          have hltB : (N : ℝ) ^ (β / LL) < (N : ℝ) ^ (β / LL) * (13 / 12) := by linarith
          exact hltB.trans_le (hmul.trans_eq (by ring))
        exact hgt1.trans_le h2
      have hA''_card_pos : 0 < A''.card := by
        by_contra h0
        have hcard0 : A''.card = 0 := Nat.eq_zero_of_not_pos h0
        rw [hcard0, Nat.cast_zero] at hA''_gt
        exact (Real.rpow_pos_of_pos hN_pos (β / LL)).not_gt hA''_gt
      have hA''_ne : A''.Nonempty := Finset.card_pos.mp hA''_card_pos
      obtain ⟨n_wit, hn_wit⟩ := hA''_ne
      have hn_wit_A0 : n_wit ∈ A₀ :=
        (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn_wit).1).1).2
      have hx_ne_w1 : x ≠ w₁ := fun heq ↦
        (Finset.mem_sdiff.mp hn_wit_A0).2 (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hn_wit_A0,
            heq ▸ (Finset.mem_filter.mp hn_wit).2⟩))
      have hx_ne_w2 : x ≠ w₂ := fun heq ↦
        (Finset.mem_sdiff.mp hn_wit_A0).2 (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hn_wit_A0,
            heq ▸ (Finset.mem_filter.mp hn_wit).2⟩))
      let X : ℕ := x.natAbs
      let W₁ : ℕ := w₁.natAbs
      let W₂ : ℕ := w₂.natAbs
      have hX_pos : 0 < X := Int.natAbs_pos.mpr (hIZ_ne_zero x hxI)
      let g : ℕ := Nat.gcd X (W₁ * W₂)
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hX_pos
      have hg_le_N2 : g ≤ N ^ 2 := by
        have hdvd_prod := nat_gcd_mul_dvd_mul_gcd X W₁ W₂
        have hg1_pos : 0 < Nat.gcd X W₁ := Nat.gcd_pos_of_pos_left _ hX_pos
        have hg2_pos : 0 < Nat.gcd X W₂ := Nat.gcd_pos_of_pos_left _ hX_pos
        have hbound_pair : ∀ w ∈ I_Z, x ≠ w → Nat.gcd X w.natAbs ≤ N := fun w hw hxw ↦ by
          have hd1 : (Nat.gcd X w.natAbs : ℤ) ∣ x :=
            Int.natCast_dvd.mpr (Nat.gcd_dvd_left X w.natAbs)
          have hd2 : (Nat.gcd X w.natAbs : ℤ) ∣ w :=
            Int.natCast_dvd.mpr (Nat.gcd_dvd_right X w.natAbs)
          have hle1 : Nat.gcd X w.natAbs ≤ (x - w).natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hxw))
              (Int.natCast_dvd.mp (dvd_sub hd1 hd2))
          obtain ⟨hxa, hxb⟩ := mem_Icc_ceil_floor_iff.mp hxI
          obtain ⟨hwa, hwb⟩ := mem_Icc_ceil_floor_iff.mp hw
          have h1 : |(x : ℝ) - (w : ℝ)| ≤ b - a :=
            abs_le.mpr ⟨by linarith only [hxa, hwb], by linarith only [hxb, hwa]⟩
          have h2 : (N : ℝ) ^ (-α / LL) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1
            (div_nonpos_of_nonpos_of_nonneg (by linarith only [hα_half]) hLL_pos.le)
          have habs : |((x - w : ℤ) : ℝ)| ≤ (N : ℝ) := by
            rw [Int.cast_sub]
            exact h1.trans ((hba.trans (mul_le_of_le_one_right hM_pos.le h2)).trans hM_hi)
          rw [← natAbs_cast_real] at habs
          exact hle1.trans (by exact_mod_cast habs)
        calc g ≤ Nat.gcd X W₁ * Nat.gcd X W₂ :=
              Nat.le_of_dvd (Nat.mul_pos hg1_pos hg2_pos) hdvd_prod
          _ ≤ N * N := Nat.mul_le_mul (hbound_pair w₁ hw₁I hx_ne_w1)
              (hbound_pair w₂ hw₂I hx_ne_w2)
          _ = N ^ 2 := (sq N).symm
      have hA''_sub_div : A'' ⊆ g.divisors := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnA', hn_dvd_x⟩
        rcases Finset.mem_filter.mp hnA' with ⟨hn_inter, hn_allE⟩
        have hnA : n ∈ A := hAI_sub (Finset.mem_inter.mp hn_inter).1
        have hn_pos : 0 < n := by
          exact_mod_cast lt_of_lt_of_le hM_pos (hA_mem n hnA).1
        have hn_dvd_X : n ∣ X := Int.natCast_dvd.mp hn_dvd_x
        let S_n := (primePowersIn A).filter (fun q ↦ n ∈ exactDivSub A q)
        have hcop_Sn : (S_n : Set ℕ).Pairwise Nat.Coprime := by
          intro q₁ hq₁ q₂ hq₂ hne
          have hq₁' : q₁ ∈ n.primeFactors.image (fun p ↦ p ^ n.factorization p) := by
            rwa [image_primeFactors_ordProj_eq_filter_primePowersIn hnA hn_pos.ne']
          have hq₂' : q₂ ∈ n.primeFactors.image (fun p ↦ p ^ n.factorization p) := by
            rwa [image_primeFactors_ordProj_eq_filter_primePowersIn hnA hn_pos.ne']
          rcases Finset.mem_image.mp hq₁' with ⟨p₁, hp₁, rfl⟩
          rcases Finset.mem_image.mp hq₂' with ⟨p₂, hp₂, rfl⟩
          have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (congrArg (fun p ↦ p ^ n.factorization p) h)
          exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
            (Nat.prime_of_mem_primeFactors hp₂)).mpr hp_ne).pow _ _
        have hprod_dvd : ∀ {T : Finset ℕ}, (T : Set ℕ).Pairwise Nat.Coprime →
            (∀ q ∈ T, q ∣ W₁ * W₂) → (∏ q ∈ T, q) ∣ W₁ * W₂ := by
          intro T hpair hdvd
          induction T using Finset.induction_on with
          | empty => simp
          | insert q s hq ih =>
            rw [Finset.coe_insert] at hpair
            rcases Set.pairwise_insert.mp hpair with ⟨hpair_s, hq_cop⟩
            rw [Finset.prod_insert hq]
            have hcop_prod : q.Coprime (∏ r ∈ s, r) :=
              Nat.Coprime.prod_right fun r hr ↦ (hq_cop r hr (fun h ↦ hq (h ▸ hr))).1
            exact hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q s))
              (ih hpair_s fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr))
        have hn_dvd_W : n ∣ W₁ * W₂ := by
          rw [← prod_filter_mem_exactDivSub_eq hnA hn_pos.ne']
          refine hprod_dvd hcop_Sn fun q hq ↦ ?_
          rcases Finset.mem_filter.mp hq with ⟨hqA, hnq⟩
          obtain ⟨z, hzH, hqz⟩ := hEI_heavy q (hn_allE q hqA hnq)
          rw [hH_pair, Finset.mem_insert, Finset.mem_singleton] at hzH
          rcases hzH with rfl | rfl
          · exact (Int.natCast_dvd.mp hqz).trans (dvd_mul_right W₁ W₂)
          · exact (Int.natCast_dvd.mp hqz).trans (dvd_mul_left W₂ W₁)
        exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hn_dvd_X hn_dvd_W, by omega⟩
      have hcard_le_div : (A''.card : ℝ) ≤ (g.divisors.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hA''_sub_div)
      exact hA''_gt.not_ge (hcard_le_div.trans (hwig g hg_pos hg_le_N2))

/-- Parameterized short-interval divisibility dichotomy for any $\alpha > 2\log 2$. -/
theorem eventually_short_interval_div_prop_tech_param {α : ℝ} (hα : 2 * Real.log 2 < α) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (M : ℝ) (A : Finset ℕ),
      (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M → M ≤ (N : ℝ) →
      (∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
      (∀ n ∈ A, (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          2 * Real.log (Real.log (N : ℝ))) →
      (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 101) ≤ (recSum A : ℝ) →
      (∀ q ∈ primePowersIn A, (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 100) ≤ (recSumAt A q : ℝ)) →
      (∑ q ∈ primePowersIn A, (1 / (q : ℝ)) ≤
          (2 / 3 : ℝ) * Real.log (Real.log (N : ℝ)) →
        ShortIntervalDivAt N M α A) ∧
      ((∃ B ⊆ A, (1 / 3 : ℝ) * (recSum A : ℝ) ≤ (recSum B : ℝ) ∧
          ∑ q ∈ primePowersIn B, (1 / (q : ℝ)) ≤
            (2 / 3 : ℝ) * Real.log (Real.log (N : ℝ))) ∨
        ShortIntervalDivAt N M α A) := by
  have hα_half : 1 / 2 < α := by linarith [Real.log_two_gt_d9]
  let β : ℝ := (2 * Real.log 2 + α) / 2
  have hβ_gt : 2 * Real.log 2 < β := by dsimp [β]; linarith
  have hα_sub_β : 0 < α - β := by dsimp [β]; linarith
  obtain ⟨c_mult, C_mult, hc_mult, hC_mult, hev_mult⟩ := exists_coprime_multiplier_of_recSumAt_ge
  obtain ⟨C_gcd, hC_gcd, hev_gcd⟩ := exists_sum_primePow_inv_gcd_le
  have hev_rtop := eventually_sum_primePowersIn_inv_ge
    (by norm_num : (0 : ℝ) < 2 / 99) (by norm_num : (2 / 99 : ℝ) < 1 / 2)
  have hev_mert := eventually_sum_primePow_inv_le (by norm_num : (0 : ℝ) < 1 / 200)
  have hev_wig := eventually_card_divisors_le_of_le_sq hβ_gt
  have htend_L : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_LL : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_L
  have hev_gcd_small : ∀ᶠ N : ℕ in atTop,
      C_gcd * Real.log (Real.log (Real.log (N : ℝ))) ≤
        (0.005 : ℝ) * Real.log (Real.log (N : ℝ)) := by
    have hdiv : Tendsto (fun u : ℝ ↦ C_gcd * (Real.log u / u)) atTop (𝓝 (C_gcd * 0)) :=
      tendsto_const_nhds.mul (by simpa [Real.rpow_one] using
        (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero)
    rw [mul_zero] at hdiv
    filter_upwards [htend_LL.eventually_gt_atTop 1,
      (hdiv.comp htend_LL).eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 0.005))]
      with N hLL1 hle
    dsimp only [Function.comp_apply] at hle
    have hLL_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    rw [mul_div_assoc'] at hle
    exact (div_le_iff₀ hLL_pos).mp hle
  filter_upwards [eventually_ge_atTop 16,
    htend_L.eventually_ge_atTop 16,
    htend_LL.eventually_ge_atTop (max 200 (max (4 * α) (Real.exp (1 / c_mult)))),
    htend_LL.eventually (eventually_div_log_two_mul_ge (Real.exp 1000)),
    hev_mult, hev_gcd, hev_rtop, hev_mert, hev_wig, hev_gcd_small,
    eventually_log_log_pow_le_log_rpow 2 (C := 8 / C_mult) (by norm_num : (0 : ℝ) < 1 / 9900),
    eventually_log_log_pow_le_log_rpow 1 (C := 14) (by norm_num : (0 : ℝ) < 1 / 10100),
    eventually_rpow_log_div_rpow_le (a := 1 / 101) (C := 13) hα_sub_β]
    with N hN16 hL16 hLL_max hk_exp hmult hgcd hrtop hmert hwig hgcd_small
      hBq_thr hloss_thr hA2_thr
  have hLL200 : 200 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hLL_max
  have hLL_4α : 4 * α ≤ Real.log (Real.log (N : ℝ)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hLL_max
  have hLL_cmult : Real.exp (1 / c_mult) ≤ Real.log (Real.log (N : ℝ)) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hLL_max
  intro M A hM_lo hM_hi hA_mem hA_ω hRA_ge hRAt_ge
  classical
  have hcore : ∀ a b : ℝ, a ≤ b →
      b - a ≤ M * (N : ℝ) ^ (-α / Real.log (Real.log (N : ℝ))) →
      ¬ (M / Real.log (N : ℝ) ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
        ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x) (Classical.decPred _) A).card : ℝ)) →
      ¬ (∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧
        ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
          ((@Finset.filter ℕ (fun n : ℕ ↦
            ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
              (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
            M / (2 * (q : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)))
          (Classical.decPred _) (primePowersIn A), (q : ℤ) ∣ x) →
      (¬ (∑ q ∈ primePowersIn A, (1 / (q : ℝ)) ≤ (2 / 3 : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
        (∃ B ⊆ A, (1 / 3 : ℝ) * (recSum A : ℝ) ≤ (recSum B : ℝ) ∧
          ∑ q ∈ primePowersIn B, (1 / (q : ℝ)) ≤ (2 / 3 : ℝ) * Real.log (Real.log (N : ℝ))) :=
    fun a b _ hba hn2a hn2b ↦ prop_tech_interval_core hN16 hL16 hα_half hM_lo hM_hi hLL200 hLL_4α
      hc_mult hC_mult hLL_cmult hk_exp hBq_thr hloss_thr hA2_thr hgcd_small hmert hwig hmult
      hgcd hrtop hA_mem hA_ω hRA_ge hRAt_ge hba hn2a hn2b
  refine ⟨fun hsum a b hab hba ↦ ?_, ?_⟩
  · by_cases h2a : M / Real.log (N : ℝ) ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
        ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x) (Classical.decPred _) A).card : ℝ)
    · exact Or.inl h2a
    · by_cases h2b : ∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧
          ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
            ((@Finset.filter ℕ (fun n : ℕ ↦
              ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
                (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
              M / (2 * (q : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)))
            (Classical.decPred _) (primePowersIn A), (q : ℤ) ∣ x
      · exact Or.inr h2b
      · exact False.elim ((hcore a b hab hba h2a h2b).1 hsum)
  · by_cases hP1 : ∃ B ⊆ A, (1 / 3 : ℝ) * (recSum A : ℝ) ≤ (recSum B : ℝ) ∧
        ∑ q ∈ primePowersIn B, (1 / (q : ℝ)) ≤ (2 / 3 : ℝ) * Real.log (Real.log (N : ℝ))
    · exact Or.inl hP1
    · refine Or.inr fun a b hab hba ↦ ?_
      by_cases h2a : M / Real.log (N : ℝ) ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
          ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x) (Classical.decPred _) A).card : ℝ)
      · exact Or.inl h2a
      · by_cases h2b : ∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧
            ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
              ((@Finset.filter ℕ (fun n : ℕ ↦
                ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
                  (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
                M / (2 * (q : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)))
              (Classical.decPred _) (primePowersIn A), (q : ℤ) ∣ x
        · exact Or.inr h2b
        · exact False.elim (hP1 (hcore a b hab hba h2a h2b).2)

/-- Deterministic short-interval divisibility guarantee: for sufficiently large $N$, any
$M \in [N^{1/2}, N]$ and $A \subseteq [M, N]$ with $\frac{99}{100}\log\log N \le \omega(n) \le
2\log\log N$, $R(A) \ge (\log N)^{-1/101}$, $R(A; q) \ge (\log N)^{-1/100}$ for all
$q \in \mathcal{Q}_A$, and $\sum_{q \in \mathcal{Q}_A} \frac{1}{q} \le \frac{2}{3}\log\log N$
satisfies the short-interval divisibility alternative on every interval $[a, b]$ of length at most
$M N^{-2 / \log\log N}$. -/
theorem eventually_short_interval_div_of_sum_primePowersIn_le :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (M : ℝ) (A : Finset ℕ),
      (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M → M ≤ (N : ℝ) →
      (∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
      (∀ n ∈ A, (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          2 * Real.log (Real.log (N : ℝ))) →
      (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 101) ≤ (recSum A : ℝ) →
      (∀ q ∈ primePowersIn A, (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 100) ≤ (recSumAt A q : ℝ)) →
      ∑ q ∈ primePowersIn A, (1 / (q : ℝ)) ≤ (2 / 3 : ℝ) * Real.log (Real.log (N : ℝ)) →
      ∀ a b : ℝ, a ≤ b →
        b - a ≤ M * (N : ℝ) ^ (-(2 : ℝ) / Real.log (Real.log (N : ℝ))) →
        (M / Real.log (N : ℝ) ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
            ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x)
              (Classical.decPred _) A).card : ℝ)) ∨
        (∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧
          ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
            ((@Finset.filter ℕ (fun n : ℕ ↦
              ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
                (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
              M / (2 * (q : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)))
            (Classical.decPred _) (primePowersIn A),
            (q : ℤ) ∣ x) := by
  have h2 : 2 * Real.log 2 < (2 : ℝ) := by linarith [Real.log_two_lt_d9]
  exact (eventually_short_interval_div_prop_tech_param h2).mono
    fun N hN M A hM1 hM2 hA hω hRA hRAt hsum ↦ (hN M A hM1 hM2 hA hω hRA hRAt).1 hsum

/-- Short-interval divisibility dichotomy: for sufficiently large $N$, any $M \in [N^{1/2}, N]$
and $A \subseteq [M, N]$ with $\frac{99}{100}\log\log N \le \omega(n) \le 2\log\log N$,
$R(A) \ge (\log N)^{-1/101}$, and $R(A; q) \ge (\log N)^{-1/100}$ for all $q \in \mathcal{Q}_A$,
either there exists $B \subseteq A$ with $R(B) \ge \frac{1}{3} R(A)$ and
$\sum_{q \in \mathcal{Q}_B} \frac{1}{q} \le \frac{2}{3}\log\log N$, or every interval $[a, b]$ of
length at most $M N^{-2 / \log\log N}$ satisfies the short-interval divisibility alternative. -/
theorem eventually_exists_pruned_or_short_interval_div :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (M : ℝ) (A : Finset ℕ),
      (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M → M ≤ (N : ℝ) →
      (∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
      (∀ n ∈ A, (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
        (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          2 * Real.log (Real.log (N : ℝ))) →
      (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 101) ≤ (recSum A : ℝ) →
      (∀ q ∈ primePowersIn A, (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 100) ≤ (recSumAt A q : ℝ)) →
      (∃ B ⊆ A, (1 / 3 : ℝ) * (recSum A : ℝ) ≤ (recSum B : ℝ) ∧
          ∑ q ∈ primePowersIn B, (1 / (q : ℝ)) ≤
            (2 / 3 : ℝ) * Real.log (Real.log (N : ℝ))) ∨
      (∀ a b : ℝ, a ≤ b →
        b - a ≤ M * (N : ℝ) ^ (-(2 : ℝ) / Real.log (Real.log (N : ℝ))) →
        (M / Real.log (N : ℝ) ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
            ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ b → ¬ (n : ℤ) ∣ x)
              (Classical.decPred _) A).card : ℝ)) ∨
        (∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b ∧
          ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
            ((@Finset.filter ℕ (fun n : ℕ ↦
              ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ b → ¬ (n : ℤ) ∣ y)
                (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
              M / (2 * (q : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)))
            (Classical.decPred _) (primePowersIn A),
            (q : ℤ) ∣ x)) := by
  have h2 : 2 * Real.log 2 < (2 : ℝ) := by linarith [Real.log_two_lt_d9]
  exact (eventually_short_interval_div_prop_tech_param h2).mono
    fun N hN M A hM1 hM2 hA hω hRA hRAt ↦ (hN M A hM1 hM2 hA hω hRA hRAt).2

end ShortIntervalDivisibility

end Papers.arxiv_2112_03726

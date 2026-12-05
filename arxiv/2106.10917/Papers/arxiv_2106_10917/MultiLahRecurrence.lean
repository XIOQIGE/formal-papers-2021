module

/- Source paper attribution (adapted work):
Dae San Kim, Hye Kyung Kim, Taekyun Kim, Hyunseok Lee, and Seongho Park,
"Multi-Lah numbers and multi-Stirling numbers of the first kind", arXiv:2106.10917 (2021-06-21),
https://arxiv.org/abs/2106.10917. Copyright (c) 2021 the authors.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2106_10917.MultiLah

/-!
# Multi-Lah Recurrence for Negative Final Weight

This module establishes the binomial splitting identity for multiple logarithm Taylor coefficients
and formal power series when the final weight is nonpositive (Equations `(20)`–`(21)` of
`arXiv:2106.10917`), derives the formal exponential generating-series recurrence for multi-Lah
numbers $L^{(k_1, \dots, k_{r-1}, -k_r)}(n, r)$, and proves the resulting combinatorial recurrence
for $L^{(k \mathbin{+\!+} [a, -b])}(n, |k| + 2)$ (Theorem `3`) as well as its depth-$1$ companion
for $L^{[-b]}(n, 1)$ and concrete rational witnesses, scoped inside `Papers.arxiv_2106_10917`
and built on canonical `PaperLib` carriers (`MultiLogarithm.multiLogCoeff`,
`PowerSeries.multiLog`).

## Main declarations

- `multiLogCoeff_append_neg`: binomial splitting identity for the Taylor coefficients of
  $\mathrm{Li}_{k \mathbin{+\!+} [a, -b]}(X)$.
- `multiLog_append_neg`: formal power-series binomial splitting identity for
  $\mathrm{Li}_{k \mathbin{+\!+} [a, -b]}(X)$ over any commutative $\mathbb{Q}$-algebra $R$.
- `coeff_subst_oneSubExpNeg_singleton_neg`: explicit Taylor coefficients of
  $\mathrm{Li}_{[-c]}(1 - e^{-X})$ in terms of Stirling numbers of the second kind.
- `multiLahSeries_append_neg`: formal generating-series recurrence for
  `multiLahSeries R (k ++ [a, -(b : ℤ)])`.
- `multiLah_append_neg`: explicit recurrence for multi-Lah numbers
  $L^{(k \mathbin{+\!+} [a, -b])}(n, |k| + 2)$ for all $k : \mathrm{List}\,\mathbb{Z}$,
  $a : \mathbb{Z}$, and $b, n : \mathbb{N}$.
- `multiLah_singleton_neg`: depth-$1$ closed formula for $L^{[-b]}(n, 1)$.
- `exists_multiLahRecurrence_witness`: concrete numerical witnesses on $\mathbb{Q}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.10917` (2021-06-21),
Section 2):
- Equations `(20)` and `(21)` (`lines 224–245`): `multiLogCoeff_append_neg`, `multiLog_append_neg`,
  `coeff_subst_oneSubExpNeg_singleton_neg`, `multiLahSeries_append_neg`.
- Theorem `3` (`lines 247–253`): `multiLah_append_neg`.
  Writing the weight list as `k ++ [a, -(b : ℤ)]` makes the index condition $r \ge 2$ explicit
  (so that the penultimate weight $a$ exists) while matching the vanishing of out-of-range
  Stirling and multi-Lah terms over all $k : \mathrm{List}\,\mathbb{Z}$, $a : \mathbb{Z}$, and
  $b, n : \mathbb{N}$.
- Depth-$1$ companion: `multiLah_singleton_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10917

open Finset PaperLib
open scoped PowerSeries

/-! ### Binomial splitting of the multiple logarithm for nonpositive final weight -/

private lemma pow_natCast_mul_multiLogCoeff_concat (k : List ℤ) (a : ℤ) (j s : ℕ) :
    (s : ℚ) ^ j * MultiLogarithm.multiLogCoeff (k ++ [a]) s =
      MultiLogarithm.multiLogCoeff (k ++ [a - (j : ℤ)]) s := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsub : a - (j : ℤ) - 1 = a - ((j + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [pow_succ', mul_assoc, ih, natCast_mul_multiLogCoeff_concat, hsub]

/-- Binomial splitting identity for the rational Taylor coefficients of the multiple logarithm when
the final weight is nonpositive:
$\mathrm{multiLogCoeff}\,(k \mathbin{+\!+} [a, -b])\,n =
\sum_{j=0}^b \binom{b}{j} \sum_{s=0}^n \mathrm{multiLogCoeff}\,(k \mathbin{+\!+} [a - j])\,s \cdot
\mathrm{multiLogCoeff}\,[-(b - j)]\,(n - s)$. -/
theorem multiLogCoeff_append_neg (k : List ℤ) (a : ℤ) (b n : ℕ) :
    MultiLogarithm.multiLogCoeff (k ++ [a, -(b : ℤ)]) n =
      ∑ j ∈ Finset.range (b + 1), (b.choose j : ℚ) *
        ∑ s ∈ Finset.range (n + 1),
          MultiLogarithm.multiLogCoeff (k ++ [a - (j : ℤ)]) s *
            MultiLogarithm.multiLogCoeff [-((b - j : ℕ) : ℤ)] (n - s) := by
  cases n with
  | zero =>
    rw [multiLogCoeff_zero_of_ne_nil (by simp)]
    simp [multiLogCoeff_zero_of_ne_nil]
  | succ m =>
    have hk : k ++ [a, -(b : ℤ)] = (k ++ [a]) ++ [-(b : ℤ)] := by simp
    rw [hk, multiLogCoeff_concat_succ_eq_sum, neg_neg, zpow_natCast,
      show ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) by push_cast; rfl, Finset.mul_sum]
    have hrhs :
        (∑ j ∈ Finset.range (b + 1), (b.choose j : ℚ) *
            ∑ s ∈ Finset.range (m + 1 + 1),
              MultiLogarithm.multiLogCoeff (k ++ [a - (j : ℤ)]) s *
                MultiLogarithm.multiLogCoeff [-((b - j : ℕ) : ℤ)] (m + 1 - s)) =
          ∑ s ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (b + 1),
            (b.choose j : ℚ) * (MultiLogarithm.multiLogCoeff (k ++ [a - (j : ℤ)]) s *
              MultiLogarithm.multiLogCoeff [-((b - j : ℕ) : ℤ)] (m + 1 - s)) := by
      have hdrop :
          (∑ j ∈ Finset.range (b + 1), (b.choose j : ℚ) *
              ∑ s ∈ Finset.range (m + 1 + 1),
                MultiLogarithm.multiLogCoeff (k ++ [a - (j : ℤ)]) s *
                  MultiLogarithm.multiLogCoeff [-((b - j : ℕ) : ℤ)] (m + 1 - s)) =
            ∑ j ∈ Finset.range (b + 1), ∑ s ∈ Finset.range (m + 1),
              (b.choose j : ℚ) * (MultiLogarithm.multiLogCoeff (k ++ [a - (j : ℤ)]) s *
                MultiLogarithm.multiLogCoeff [-((b - j : ℕ) : ℤ)] (m + 1 - s)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_range_succ, Nat.sub_self, multiLogCoeff_zero_of_ne_nil (by simp),
          mul_zero, add_zero, Finset.mul_sum]
      rw [hdrop]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < m + 1 := Finset.mem_range.mp hs
    have hne : m + 1 - s ≠ 0 := Nat.sub_ne_zero_of_lt hs_lt
    have hadd : ((m + 1 : ℕ) : ℚ) = (s : ℚ) + ((m + 1 - s : ℕ) : ℚ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hs_lt.le]
    rw [hadd, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MultiLogarithm.multiLogCoeff_singleton, ite_eq_right hne, zpow_neg, inv_inv, zpow_natCast,
      ← pow_natCast_mul_multiLogCoeff_concat]
    ring

/-- Formal power-series binomial splitting identity for the multiple logarithm with nonpositive
final weight over any commutative $\mathbb{Q}$-algebra $R$:
$\mathrm{Li}_{k \mathbin{+\!+} [a, -b]}(X) =
\sum_{j=0}^b \binom{b}{j}\, \mathrm{Li}_{k \mathbin{+\!+} [a - j]}(X)\,
\mathrm{Li}_{-(b - j)}(X)$. -/
theorem multiLog_append_neg (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : List ℤ) (a : ℤ) (b : ℕ) :
    PowerSeries.multiLog R (k ++ [a, -(b : ℤ)]) =
      ∑ j ∈ Finset.range (b + 1),
        algebraMap ℚ R (b.choose j : ℚ) •
          (PowerSeries.multiLog R (k ++ [a - (j : ℤ)]) *
            PowerSeries.multiLog R [-((b - j : ℕ) : ℤ)]) := by
  ext n
  rw [PowerSeries.coeff_multiLog, multiLogCoeff_append_neg, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [PowerSeries.coeff_multiLog, PowerSeries.coeff_multiLog, map_mul]

/-! ### Formal multi-Lah generating-series recurrence -/

/-- Explicit Taylor coefficients of $\mathrm{Li}_{-c}(1 - e^{-X})$ over any commutative
$\mathbb{Q}$-algebra $R$: $[X^0]\,\mathrm{Li}_{-c}(1 - e^{-X}) = 0$, and for $l \ne 0$,
$[X^l]\,\mathrm{Li}_{-c}(1 - e^{-X}) =
\frac{1}{l!} \sum_{m=1}^l (-1)^{m+l} m!\, m^c \genfrac{\{}{\}}{0pt}{}{l}{m}$. -/
theorem coeff_subst_oneSubExpNeg_singleton_neg {R : Type*} [CommRing R] [Algebra ℚ R]
    (c l : ℕ) :
    PowerSeries.coeff l ((PowerSeries.multiLog R [-(c : ℤ)]).subst (oneSubExpNeg R)) =
      if l = 0 then 0
      else algebraMap ℚ R
        ((∑ m ∈ Finset.Icc 1 l,
            (-1 : ℚ) ^ (m + l) * (m.factorial : ℚ) * (m : ℚ) ^ c *
              (Nat.stirlingSecond l m : ℚ)) /
          (l.factorial : ℚ)) := by
  rw [PowerSeries.coeff_subst' hasSubst_oneSubExpNeg]
  have hzero : ∀ m ∉ Finset.Icc 1 l,
      PowerSeries.coeff m (PowerSeries.multiLog R [-(c : ℤ)]) •
        PowerSeries.coeff l ((oneSubExpNeg R) ^ m) = 0 := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hlt : l < m := by
        rw [Finset.mem_Icc] at hm
        omega
      rw [coeff_oneSubExpNeg_pow_eq_zero_of_lt hlt, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ fun m hm ↦ by
    by_contra hnot
    exact (Function.mem_support.mp hm) (hzero m hnot)]
  cases l with
  | zero => simp
  | succ l =>
    rw [ite_eq_right (Nat.succ_ne_zero l), Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by
      rw [Finset.mem_Icc] at hm
      omega
    rw [smul_eq_mul, PowerSeries.coeff_multiLog, MultiLogarithm.multiLogCoeff_singleton,
      ite_eq_right hm0, zpow_neg, inv_inv, zpow_natCast, coeff_oneSubExpNeg_pow, ← map_mul]
    congr 1
    have hzpow : (-1 : ℚ) ^ ((m : ℤ) - ((l + 1 : ℕ) : ℤ)) = (-1 : ℚ) ^ (m + (l + 1)) := by
      have hsplit : (m : ℤ) - ((l + 1 : ℕ) : ℤ) =
          ((m + (l + 1) : ℕ) : ℤ) - 2 * ((l + 1 : ℕ) : ℤ) := by omega
      rw [hsplit, zpow_sub₀ (by norm_num), zpow_mul, zpow_ofNat,
        show (-1 : ℚ) ^ 2 = 1 by norm_num, one_zpow, div_one, zpow_natCast]
    rw [hzpow]
    ring

/-- Formal generating-series recurrence for the multi-Lah series with nonpositive final weight over
any commutative $\mathbb{Q}$-algebra $R$:
$\mathrm{multiLahSeries}\,R\,(k \mathbin{+\!+} [a, -b]) =
(1 - X)^{-1} \sum_{j=0}^b \binom{b}{j}\,
\mathrm{Li}_{-(b - j)}(1 - e^{-X})\, \mathrm{multiLahSeries}\,R\,(k \mathbin{+\!+} [a - j])$. -/
theorem multiLahSeries_append_neg (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : List ℤ) (a : ℤ) (b : ℕ) :
    multiLahSeries R (k ++ [a, -(b : ℤ)]) =
      (PowerSeries.invOneSubPow R 1).val *
        ∑ j ∈ Finset.range (b + 1),
          algebraMap ℚ R (b.choose j : ℚ) •
            ((PowerSeries.multiLog R [-((b - j : ℕ) : ℤ)]).subst (oneSubExpNeg R) *
              multiLahSeries R (k ++ [a - (j : ℤ)])) := by
  have hlen : (k ++ [a, -(b : ℤ)]).length = 1 + (k.length + 1) := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [multiLahSeries_def, hlen, PowerSeries.invOneSubPow_add, Units.val_mul, multiLog_append_neg,
    ← PowerSeries.coe_substAlgHom hasSubst_oneSubExpNeg, map_sum, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_mul, Algebra.mul_smul_comm]
  congr 1
  have hlenj : (k ++ [a - (j : ℤ)]).length = k.length + 1 := by simp
  rw [PowerSeries.coe_substAlgHom hasSubst_oneSubExpNeg, multiLahSeries_def, hlenj]
  ring

/-! ### Multi-Lah recurrence and depth-1 companion -/

private lemma coeff_invOneSubPow_one_mul (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.invOneSubPow ℚ 1).val * f) =
      ∑ p ∈ Finset.range (n + 1), PowerSeries.coeff p f := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, zero_add,
    Nat.choose_zero_right, Nat.cast_one, mul_one]

/-- Explicit recurrence for multi-Lah numbers when the final weight is nonpositive:
for any $k : \mathrm{List}\,\mathbb{Z}$, $a : \mathbb{Z}$, and $b, n \in \mathbb{N}$,
$L^{(k \mathbin{+\!+} [a, -b])}(n, |k| + 2) =
\sum_{p = |k|+2}^n \sum_{l=1}^p \sum_{m=1}^p \sum_{j=0}^b
(-1)^{m+l} m!\, m^{b - j} \binom{p}{l} \binom{b}{j} \genfrac{\{}{\}}{0pt}{}{l}{m}
L^{(k \mathbin{+\!+} [a - j])}(p - l, |k| + 1) \frac{n!}{p!}$. -/
theorem multiLah_append_neg (k : List ℤ) (a : ℤ) (b n : ℕ) :
    multiLah (k ++ [a, -(b : ℤ)]) n =
      ∑ p ∈ Finset.Icc (k.length + 2) n,
        ∑ l ∈ Finset.Icc 1 p,
          ∑ m ∈ Finset.Icc 1 p,
            ∑ j ∈ Finset.range (b + 1),
              (-1 : ℚ) ^ (m + l) * (m.factorial : ℚ) * (m : ℚ) ^ (b - j) *
                (p.choose l : ℚ) * (b.choose j : ℚ) * (Nat.stirlingSecond l m : ℚ) *
                multiLah (k ++ [a - (j : ℤ)]) (p - l) *
                ((n.factorial : ℚ) / (p.factorial : ℚ)) := by
  rw [multiLah_def, multiLahSeries_append_neg]
  set S : ℚ⟦X⟧ :=
    ∑ j ∈ Finset.range (b + 1),
      algebraMap ℚ ℚ (b.choose j : ℚ) •
        ((PowerSeries.multiLog ℚ [-((b - j : ℕ) : ℤ)]).subst (oneSubExpNeg ℚ) *
          multiLahSeries ℚ (k ++ [a - (j : ℤ)]))
  have hcoeff_S (p : ℕ) :
      PowerSeries.coeff p S =
        ∑ l ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range (b + 1),
          (b.choose j : ℚ) *
            (PowerSeries.coeff l ((PowerSeries.multiLog ℚ [-((b - j : ℕ) : ℤ)]).subst
                (oneSubExpNeg ℚ)) *
              PowerSeries.coeff (p - l) (multiLahSeries ℚ (k ++ [a - (j : ℤ)]))) := by
    dsimp only [S]
    rw [map_sum]
    have hswap :
        (∑ j ∈ Finset.range (b + 1),
          PowerSeries.coeff p
            (algebraMap ℚ ℚ (b.choose j : ℚ) •
              ((PowerSeries.multiLog ℚ [-((b - j : ℕ) : ℤ)]).subst (oneSubExpNeg ℚ) *
                multiLahSeries ℚ (k ++ [a - (j : ℤ)])))) =
          ∑ j ∈ Finset.range (b + 1), ∑ l ∈ Finset.Icc 1 p,
            (b.choose j : ℚ) *
              (PowerSeries.coeff l ((PowerSeries.multiLog ℚ [-((b - j : ℕ) : ℤ)]).subst
                  (oneSubExpNeg ℚ)) *
                PowerSeries.coeff (p - l) (multiLahSeries ℚ (k ++ [a - (j : ℤ)]))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.coeff_smul, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      refine (Finset.sum_subset (s₁ := Finset.Icc 1 p) (s₂ := Finset.range (p + 1))
        (fun l hl ↦ ?_) (fun l hl hnot ↦ ?_)).symm
      · rw [Finset.mem_Icc] at hl
        exact Finset.mem_range.mpr (by omega)
      · have hl0 : l = 0 := by
          rw [Finset.mem_range] at hl
          rw [Finset.mem_Icc] at hnot
          omega
        subst hl0
        simp [coeff_subst_oneSubExpNeg_singleton_neg]
    rw [hswap]
    exact Finset.sum_comm
  have hS_lt : ∀ p < k.length + 2, PowerSeries.coeff p S = 0 := by
    intro p hp
    rw [hcoeff_S]
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlt : p - l < (k ++ [a - (j : ℤ)]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [coeff_multiLahSeries, multiLah_eq_zero_of_lt hlt, zero_div, map_zero,
      mul_zero, mul_zero]
  rw [coeff_invOneSubPow_one_mul]
  have hsub :
      (∑ p ∈ Finset.range (n + 1), PowerSeries.coeff p S) =
        ∑ p ∈ Finset.Icc (k.length + 2) n, PowerSeries.coeff p S := by
    refine (Finset.sum_subset (s₁ := Finset.Icc (k.length + 2) n) (s₂ := Finset.range (n + 1))
      (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)).symm
    · rw [Finset.mem_Icc] at hp
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hp
      rw [Finset.mem_Icc] at hnot
      exact hS_lt p (by omega)
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpk : k.length + 2 ≤ p := (Finset.mem_Icc.mp hp).1
  rw [hcoeff_S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hlp : l ≤ p := (Finset.mem_Icc.mp hl).2
  have hl0 : l ≠ 0 := by omega
  have hinner :
      (∑ j ∈ Finset.range (b + 1),
          (b.choose j : ℚ) *
            (PowerSeries.coeff l ((PowerSeries.multiLog ℚ [-((b - j : ℕ) : ℤ)]).subst
                (oneSubExpNeg ℚ)) *
              PowerSeries.coeff (p - l) (multiLahSeries ℚ (k ++ [a - (j : ℤ)])))) =
        ∑ m ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range (b + 1),
          (b.choose j : ℚ) *
            (((-1 : ℚ) ^ (m + l) * (m.factorial : ℚ) * (m : ℚ) ^ (b - j) *
                (Nat.stirlingSecond l m : ℚ)) / (l.factorial : ℚ) *
              (multiLah (k ++ [a - (j : ℤ)]) (p - l) / ((p - l).factorial : ℚ))) := by
    have hstep :
        (∑ j ∈ Finset.range (b + 1),
          (b.choose j : ℚ) *
            (PowerSeries.coeff l ((PowerSeries.multiLog ℚ [-((b - j : ℕ) : ℤ)]).subst
                (oneSubExpNeg ℚ)) *
              PowerSeries.coeff (p - l) (multiLahSeries ℚ (k ++ [a - (j : ℤ)])))) =
          ∑ j ∈ Finset.range (b + 1), ∑ m ∈ Finset.Icc 1 p,
            (b.choose j : ℚ) *
              (((-1 : ℚ) ^ (m + l) * (m.factorial : ℚ) * (m : ℚ) ^ (b - j) *
                  (Nat.stirlingSecond l m : ℚ)) / (l.factorial : ℚ) *
                (multiLah (k ++ [a - (j : ℤ)]) (p - l) / ((p - l).factorial : ℚ))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_subst_oneSubExpNeg_singleton_neg, ite_eq_right hl0, coeff_multiLahSeries]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      have hm_sub :
          (∑ m ∈ Finset.Icc 1 l,
              (-1 : ℚ) ^ (m + l) * (m.factorial : ℚ) * (m : ℚ) ^ (b - j) *
                (Nat.stirlingSecond l m : ℚ)) =
            ∑ m ∈ Finset.Icc 1 p,
              (-1 : ℚ) ^ (m + l) * (m.factorial : ℚ) * (m : ℚ) ^ (b - j) *
                (Nat.stirlingSecond l m : ℚ) := by
        refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
        · rw [Finset.mem_Icc] at hm ⊢
          exact ⟨hm.1, hm.2.trans hlp⟩
        · have hlm : l < m := by
            rw [Finset.mem_Icc] at hm hnot
            omega
          simp [Nat.stirlingSecond_eq_zero_of_lt hlm]
      rw [hm_sub, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [hstep]
    exact Finset.sum_comm
  rw [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hch : (p.factorial : ℚ) =
      (p.choose l : ℚ) * (l.factorial : ℚ) * ((p - l).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hlp).symm
  have hl_fac0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hpl_fac0 : ((p - l).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - l))
  have hch0 : (p.choose l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hlp).ne'
  rw [hch]
  field_simp [hl_fac0, hpl_fac0, hch0]

/-- Depth-$1$ companion to the negative-weight multi-Lah recurrence: for all $b, n \in \mathbb{N}$,
$L^{[-b]}(n, 1) =
\sum_{p=1}^n \sum_{m=1}^p (-1)^{m+p} m!\, m^b \genfrac{\{}{\}}{0pt}{}{p}{m} \frac{n!}{p!}$. -/
theorem multiLah_singleton_neg (b n : ℕ) :
    multiLah [-(b : ℤ)] n =
      ∑ p ∈ Finset.Icc 1 n,
        ∑ m ∈ Finset.Icc 1 p,
          (-1 : ℚ) ^ (m + p) * (m.factorial : ℚ) * (m : ℚ) ^ b *
            (Nat.stirlingSecond p m : ℚ) * ((n.factorial : ℚ) / (p.factorial : ℚ)) := by
  rw [multiLah_def, multiLahSeries_def, List.length_singleton, coeff_invOneSubPow_one_mul]
  have hsub :
      (∑ p ∈ Finset.range (n + 1),
        PowerSeries.coeff p
          ((PowerSeries.multiLog ℚ [-(b : ℤ)]).subst (oneSubExpNeg ℚ))) =
        ∑ p ∈ Finset.Icc 1 n,
          PowerSeries.coeff p
            ((PowerSeries.multiLog ℚ [-(b : ℤ)]).subst (oneSubExpNeg ℚ)) := by
    refine (Finset.sum_subset (s₁ := Finset.Icc 1 n) (s₂ := Finset.range (n + 1))
      (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)).symm
    · rw [Finset.mem_Icc] at hp
      exact Finset.mem_range.mpr (by omega)
    · have hp0 : p = 0 := by
        rw [Finset.mem_range] at hp
        rw [Finset.mem_Icc] at hnot
        omega
      subst hp0
      simp [coeff_subst_oneSubExpNeg_singleton_neg]
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp0 : p ≠ 0 := by
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    omega
  rw [coeff_subst_oneSubExpNeg_singleton_neg, ite_eq_right hp0,
    Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Concrete witness on $\mathbb{Q}$ verifying nontriviality of `PowerSeries ℚ` and exact
multi-Lah values $L^{(1, -1)}(2, 2) = 4$, $L^{(1, -1)}(3, 2) = 39$, $L^{(-1)}(2, 1) = 5$, and
$L^{(1, 1, -1)}(3, 3) = 9$. -/
theorem exists_multiLahRecurrence_witness :
    Nontrivial (PowerSeries ℚ) ∧
      multiLah [1, -1] 2 = 4 ∧
      multiLah [1, -1] 3 = 39 ∧
      multiLah [-1] 2 = 5 ∧
      multiLah [1, 1, -1] 3 = 9 := by
  have hIcc12 (f : ℕ → ℚ) : ∑ x ∈ Finset.Icc 1 2, f x = f 1 + f 2 := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  have hIcc13 (f : ℕ → ℚ) : ∑ x ∈ Finset.Icc 1 3, f x = f 1 + f 2 + f 3 := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), hIcc12]
  have hIcc23 (f : ℕ → ℚ) : ∑ x ∈ Finset.Icc 2 3, f x = f 2 + f 3 := by
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 3), Finset.Icc_self, Finset.sum_singleton]
  have hrange1 (f : ℕ → ℚ) : ∑ j ∈ Finset.range (0 + 1), f j = f 0 :=
    Finset.sum_range_one f
  have hrange2 (f : ℕ → ℚ) : ∑ j ∈ Finset.range 2, f j = f 0 + f 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hs11 : Nat.stirlingSecond 1 1 = 1 := rfl
  have hs12 : Nat.stirlingSecond 1 2 = 0 := rfl
  have hs13 : Nat.stirlingSecond 1 3 = 0 := rfl
  have hs21 : Nat.stirlingSecond 2 1 = 1 := rfl
  have hs22 : Nat.stirlingSecond 2 2 = 1 := rfl
  have hs23 : Nat.stirlingSecond 2 3 = 0 := rfl
  have hs31 : Nat.stirlingSecond 3 1 = 1 := rfl
  have hs32 : Nat.stirlingSecond 3 2 = 3 := rfl
  have hs33 : Nat.stirlingSecond 3 3 = 1 := rfl
  have hf1 : Nat.factorial 1 = 1 := rfl
  have hf2 : Nat.factorial 2 = 2 := rfl
  have hf3 : Nat.factorial 3 = 6 := rfl
  have hc00 : Nat.choose 0 0 = 1 := rfl
  have hc10 : Nat.choose 1 0 = 1 := rfl
  have hc11 : Nat.choose 1 1 = 1 := rfl
  have hc21 : Nat.choose 2 1 = 2 := rfl
  have hc22 : Nat.choose 2 2 = 1 := rfl
  have hc31 : Nat.choose 3 1 = 3 := rfl
  have hc32 : Nat.choose 3 2 = 3 := rfl
  have hc33 : Nat.choose 3 3 = 1 := rfl
  have hsub21 : 2 - 1 = 1 := rfl
  have hsub31 : 3 - 1 = 2 := rfl
  have hsub32 : 3 - 2 = 1 := rfl
  have hml1_0 : multiLah [1] 0 = 0 := multiLah_eq_zero_of_lt (by simp)
  have hml0_0 : multiLah [0] 0 = 0 := multiLah_eq_zero_of_lt (by simp)
  have hml11_0 : multiLah [1, 1] 0 = 0 := multiLah_eq_zero_of_lt (by simp)
  have hml11_1 : multiLah [1, 1] 1 = 0 := multiLah_eq_zero_of_lt (by simp)
  have hml10_0 : multiLah [1, 0] 0 = 0 := multiLah_eq_zero_of_lt (by simp)
  have hml10_1 : multiLah [1, 0] 1 = 0 := multiLah_eq_zero_of_lt (by simp)
  have hm1_2 : multiLah [-1] 2 = 5 := by
    rw [show ([-1] : List ℤ) = [-((1 : ℕ) : ℤ)] from rfl, multiLah_singleton_neg]
    simp_rw [hIcc12, Finset.Icc_self, Finset.sum_singleton]
    rw [hs11, hs21, hs22, hf1, hf2]
    norm_num
  have h0_1 : multiLah [0] 1 = 1 := by
    rw [show ([0] : List ℤ) = [-((0 : ℕ) : ℤ)] from rfl, multiLah_singleton_neg,
      Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton, hs11, hf1]
    norm_num
  have h0_2 : multiLah [0] 2 = 3 := by
    rw [show ([0] : List ℤ) = [-((0 : ℕ) : ℤ)] from rfl, multiLah_singleton_neg]
    simp_rw [hIcc12, Finset.Icc_self, Finset.sum_singleton]
    rw [hs11, hs21, hs22, hf1, hf2]
    norm_num
  have h1_1 : multiLah [1] 1 = 1 := by
    rw [show ([1] : List ℤ) = List.replicate 1 1 from rfl, multiLah_replicate_one]
    rw [show Nat.lahNumber 1 1 = 1 by decide]; norm_num
  have h1_2 : multiLah [1] 2 = 2 := by
    rw [show ([1] : List ℤ) = List.replicate 1 1 from rfl, multiLah_replicate_one]
    rw [show Nat.lahNumber 2 1 = 2 by decide]; norm_num
  have h11_2 : multiLah [1, 1] 2 = 1 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, multiLah_replicate_one]
    rw [show Nat.lahNumber 2 2 = 1 by decide]; norm_num
  have h10_2 : multiLah [1, 0] 2 = 2 := by
    rw [show ([1, 0] : List ℤ) = [] ++ [1, -((0 : ℕ) : ℤ)] from rfl, multiLah_append_neg,
      show ([] : List ℤ).length + 2 = 2 from rfl, Finset.Icc_self, Finset.sum_singleton]
    simp_rw [hIcc12, hrange1]
    rw [hs11, hs12, hs21, hs22, hf1, hf2, hc21, hc22, hc00, hsub21, Nat.sub_self]
    simp only [List.nil_append, Nat.cast_zero, sub_zero, hml1_0, h1_1]
    norm_num
  have h1m1_2 : multiLah [1, -1] 2 = 4 := by
    rw [show ([1, -1] : List ℤ) = [] ++ [1, -((1 : ℕ) : ℤ)] from rfl, multiLah_append_neg,
      show ([] : List ℤ).length + 2 = 2 from rfl, Finset.Icc_self, Finset.sum_singleton]
    simp_rw [hIcc12, hrange2]
    rw [hs11, hs12, hs21, hs22, hf1, hf2, hc21, hc22, hc10, hc11, hsub21, Nat.sub_self]
    simp only [List.nil_append, Nat.cast_zero, Nat.cast_one, sub_zero, sub_self,
      hml1_0, hml0_0, h1_1, h0_1]
    norm_num
  have h1m1_3 : multiLah [1, -1] 3 = 39 := by
    rw [show ([1, -1] : List ℤ) = [] ++ [1, -((1 : ℕ) : ℤ)] from rfl, multiLah_append_neg,
      show ([] : List ℤ).length + 2 = 2 from rfl]
    simp_rw [hIcc23, hIcc12, hIcc13, hrange2]
    rw [hs11, hs12, hs13, hs21, hs22, hs23, hs31, hs32, hs33,
      hf1, hf2, hf3, hc21, hc22, hc31, hc32, hc33, hc10, hc11,
      hsub21, hsub31, Nat.sub_self]
    simp only [List.nil_append, Nat.cast_zero, Nat.cast_one, sub_zero, sub_self,
      hml1_0, hml0_0, h1_1, h1_2, h0_1, h0_2]
    norm_num
  have h11m1_3 : multiLah [1, 1, -1] 3 = 9 := by
    rw [show ([1, 1, -1] : List ℤ) = [1] ++ [1, -((1 : ℕ) : ℤ)] from rfl, multiLah_append_neg,
      show ([1] : List ℤ).length + 2 = 3 from rfl, Finset.Icc_self, Finset.sum_singleton]
    simp_rw [hIcc13, hrange2]
    rw [hs11, hs12, hs13, hs21, hs22, hs23, hs31, hs32, hs33,
      hf1, hf2, hf3, hc31, hc32, hc33, hc10, hc11, hsub31, hsub32, Nat.sub_self]
    simp only [List.cons_append, List.nil_append, Nat.cast_zero, Nat.cast_one, sub_zero, sub_self,
      hml11_0, hml11_1, hml10_0, hml10_1, h11_2, h10_2]
    norm_num
  exact ⟨inferInstance, h1m1_2, h1m1_3, hm1_2, h11m1_3⟩

end Papers.arxiv_2106_10917

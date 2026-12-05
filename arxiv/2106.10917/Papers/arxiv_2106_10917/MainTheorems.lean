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

public import Papers.arxiv_2106_10917.MultiBernoulli
public import Papers.arxiv_2106_10917.MultiLah

/-!
# Main Identities Relating Multi-Bernoulli, Multi-Stirling, and Multi-Lah Numbers

This module formalizes the main generating-function and closed-sum identities connecting the
multi-Bernoulli numbers $B_n^{(k)}$, the multi-Stirling numbers of the first kind
$S_1^{(k)}(n, |k|)$, and the multi-Lah numbers $L^{(k)}(n, |k|)$ over arbitrary integer weight
lists $k : \mathrm{List}\,\mathbb{Z}$, scoped inside `Papers.arxiv_2106_10917` and built on
canonical `PaperLib` carriers (`MultiLogarithm.multiLogCoeff`,
`MultiLogarithm.multiStirlingFirst`, `PowerSeries.multiLog`, `higherOrderBernoulli`,
`PowerSeries.higherOrderBernoulli`).

## Main declarations

- `coeff_subst_oneSubExpNeg_multiLog`: coefficient expansion of $\mathrm{Li}_k(1 - e^{-X})$ in
  terms of $S_1^{(k)}(m, |k|)$ and Stirling numbers of the second kind
  $\genfrac{\{}{\}}{0pt}{}{l}{m}$.
- `multiBernoulliSeries_eq_rescale_higherOrderBernoulli_mul`: formal generating-series
  factorization of `multiBernoulliSeries R k` as $(-1)^{|k|} \mathcal{B}^{(|k|)}(-X)$ times the
  shifted substitution series.
- `multiBernoulli_eq_sum_higherOrderBernoulli_stirlingSecond_multiStirlingFirst`: closed-form
  expression for $B_n^{(k)}$ in terms of higher-order Bernoulli numbers $B_{n-l}^{(|k|)}$,
  Stirling numbers of the second kind, and multi-Stirling numbers of the first kind.
- `oneSubExpNeg_subst_neg_rescale_log`: formal compositional inverse identity
  $(1 - e^{-X}) \circ (-\log(1 - X)) = X$.
- `multiLogDivXPow_eq_subst_multiBernoulliSeries`: compositional inversion recovering
  $X^{-|k|} \mathrm{Li}_k(X)$ from `multiBernoulliSeries R k` evaluated at $-\log(1 - X)$.
- `coeff_subst_neg_rescale_log_multiBernoulliSeries`: coefficient formula for substituting
  $-\log(1 - X)$ into `multiBernoulliSeries R k`.
- `multiStirlingFirst_add_eq_sum_multiBernoulli_stirlingFirst`: closed-form expression for
  $S_1^{(k)}(n + |k|, |k|)$ in terms of multi-Bernoulli numbers $B_m^{(k)}$ and unsigned Stirling
  numbers of the first kind $\genfrac{[}{]}{0pt}{}{n}{m}$.
- `multiLah_eq_sum_multiStirlingFirst_stirlingSecond`: closed-form expression for
  $L^{(k)}(n, |k|)$ in terms of multi-Stirling numbers of the first kind and Stirling numbers of
  the second kind.
- `exists_mainTheorems_witness`: non-vacuity and concrete rational evaluation witnesses on
  `ℚ⟦X⟧` for nontrivial weight lists.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.10917 (2021-06-21)`,
Section 2):
- Equation `(17)` (`lines 195–202`): `coeff_subst_oneSubExpNeg_multiLog`,
  `multiBernoulliSeries_eq_rescale_higherOrderBernoulli_mul`.
- Theorem `2` (`lines 204–209`):
  `multiBernoulli_eq_sum_higherOrderBernoulli_stirlingSecond_multiStirlingFirst`.
- Equations `(22)–(23)` (`lines 254–265`): `oneSubExpNeg_subst_neg_rescale_log`,
  `multiLogDivXPow_eq_subst_multiBernoulliSeries`,
  `coeff_subst_neg_rescale_log_multiBernoulliSeries`.
- Theorem `4` (`lines 267–272`):
  `multiStirlingFirst_add_eq_sum_multiBernoulli_stirlingFirst`.
- Equation `(24)` and Theorem `5` (`lines 273–287`):
  `multiLah_eq_sum_multiStirlingFirst_stirlingSecond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10917

open Finset PaperLib
open scoped PowerSeries

private lemma neg_one_zpow_eq_of_even_sub {a b c : ℤ} (h : a - b = 2 * c) :
    (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  have ha : a = b + 2 * c := by omega
  rw [ha, zpow_add₀ (by norm_num), zpow_mul, zpow_ofNat, show (-1 : ℚ) ^ 2 = 1 by norm_num,
    one_zpow, mul_one]

/-! ### Formal Eq. (17) and substitution coefficient identity -/

section Eq17

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Coefficient formula for substituting $1 - e^{-X}$ into the formal multiple logarithm
$\mathrm{Li}_k(X)$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem coeff_subst_oneSubExpNeg_multiLog (k : List ℤ) (l : ℕ) :
    PowerSeries.coeff l ((PowerSeries.multiLog R k).subst (oneSubExpNeg R)) =
      algebraMap ℚ R
        (∑ m ∈ Finset.Icc k.length l,
          MultiLogarithm.multiStirlingFirst k m * (-1 : ℚ) ^ ((m : ℤ) - (l : ℤ)) *
            (Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ)) := by
  rw [multiLog_eq_mk_multiStirlingFirst, PowerSeries.coeff_subst' hasSubst_oneSubExpNeg]
  have hsupp :
      (Function.support fun m : ℕ ↦
          PowerSeries.coeff m (PowerSeries.mk fun n ↦
            algebraMap ℚ R (MultiLogarithm.multiStirlingFirst k n / (n.factorial : ℚ))) •
            PowerSeries.coeff l ((oneSubExpNeg R) ^ m)) ⊆
        Finset.Icc k.length l := by
    intro m hm
    rw [Function.mem_support, ne_eq] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      exact hm (by
        rw [PowerSeries.coeff_mk,
          MultiLogarithm.multiStirlingFirst_eq_zero_of_lt (Nat.lt_of_not_le hlt),
          zero_div, map_zero, zero_smul])
    · by_contra hlt
      exact hm (by rw [coeff_oneSubExpNeg_pow_eq_zero_of_lt (Nat.lt_of_not_le hlt), smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [smul_eq_mul, PowerSeries.coeff_mk, coeff_oneSubExpNeg_pow, ← map_mul]
  congr 1
  field_simp [hm0]

/-- Formal generating-series factorization relating `multiBernoulliSeries R k` to
$(-1)^{|k|} \mathrm{rescale}(-1)(\mathcal{B}^{(|k|)})$ and the shifted Stirling substitution
series. -/
theorem multiBernoulliSeries_eq_rescale_higherOrderBernoulli_mul (k : List ℤ) :
    multiBernoulliSeries R k =
      ((-1 : R) ^ k.length •
          PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R k.length)) *
        PowerSeries.mk fun l ↦
          algebraMap ℚ R
            (∑ m ∈ Finset.Icc k.length (l + k.length),
              (-1 : ℚ) ^ ((m : ℤ) - (l : ℤ)) * (Nat.stirlingSecond (l + k.length) m : ℚ) *
                MultiLogarithm.multiStirlingFirst k m / ((l + k.length).factorial : ℚ)) := by
  let S : R⟦X⟧ := PowerSeries.mk fun l ↦
    algebraMap ℚ R
      (∑ m ∈ Finset.Icc k.length (l + k.length),
        (-1 : ℚ) ^ ((m : ℤ) - (l : ℤ)) * (Nat.stirlingSecond (l + k.length) m : ℚ) *
          MultiLogarithm.multiStirlingFirst k m / ((l + k.length).factorial : ℚ))
  have hsubst :
      (PowerSeries.multiLog R k).subst (oneSubExpNeg R) =
        (-1 : R) ^ k.length • ((PowerSeries.X : R⟦X⟧) ^ k.length * S) := by
    ext n
    rw [coeff_subst_oneSubExpNeg_multiLog, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_X_pow_mul']
    split_ifs with hkn
    · have hadd : n - k.length + k.length = n := Nat.sub_add_cancel hkn
      have hneg : (-1 : R) ^ k.length = algebraMap ℚ R ((-1 : ℚ) ^ k.length) := by simp
      dsimp only [S]
      rw [PowerSeries.coeff_mk, hneg, ← map_mul, Finset.mul_sum]
      congr 1
      rw [hadd]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsign : (-1 : ℚ) ^ ((m : ℤ) - (n : ℤ)) =
          (-1 : ℚ) ^ k.length * (-1 : ℚ) ^ ((m : ℤ) - ((n - k.length : ℕ) : ℤ)) := by
        rw [← zpow_natCast (-1 : ℚ) k.length, ← zpow_add₀ (by norm_num)]
        exact neg_one_zpow_eq_of_even_sub (c := -(k.length : ℤ)) (by omega)
      rw [hsign]
      ring
    · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_le hkn), Finset.sum_empty, map_zero, mul_zero]
  have hpow := oneSubExpNeg_pow_mul_multiBernoulliSeries (R := R) k
  rw [hsubst] at hpow
  have hmul := congrArg
    (PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R k.length) * ·) hpow
  have hinv := oneSubExpNeg_pow_mul_rescale_higherOrderBernoulli (R := R) k.length
  have hlhs :
      PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R k.length) *
          ((oneSubExpNeg R) ^ k.length * multiBernoulliSeries R k) =
        multiBernoulliSeries R k * (PowerSeries.X : R⟦X⟧) ^ k.length := by
    calc
      PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R k.length) *
          ((oneSubExpNeg R) ^ k.length * multiBernoulliSeries R k)
          = ((oneSubExpNeg R) ^ k.length *
              PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R k.length)) *
              multiBernoulliSeries R k := by ring
      _ = multiBernoulliSeries R k * (PowerSeries.X : R⟦X⟧) ^ k.length := by rw [hinv, mul_comm]
  have hrhs :
      PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R k.length) *
          ((-1 : R) ^ k.length • ((PowerSeries.X : R⟦X⟧) ^ k.length * S)) =
        (((-1 : R) ^ k.length •
            PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R k.length)) * S) *
          (PowerSeries.X : R⟦X⟧) ^ k.length := by
    rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    ring
  rw [hlhs, hrhs] at hmul
  exact PowerSeries.mul_X_pow_cancel hmul

end Eq17

/-! ### Multi-Bernoulli numbers via higher-order Bernoulli and multi-Stirling numbers -/

/-- Closed-form expression for the $n$-th multi-Bernoulli number $B_n^{(k)}$ in terms of
higher-order Bernoulli numbers $B_{n-l}^{(|k|)}$, Stirling numbers of the second kind, and
multi-Stirling numbers of the first kind. -/
theorem multiBernoulli_eq_sum_higherOrderBernoulli_stirlingSecond_multiStirlingFirst
    (k : List ℤ) (n : ℕ) :
    multiBernoulli k n =
      ∑ l ∈ Finset.range (n + 1),
        ∑ m ∈ Finset.Icc k.length (l + k.length),
          ((n.choose l : ℚ) * _root_.higherOrderBernoulli k.length (n - l) *
            (-1 : ℚ) ^ ((n : ℤ) - (k.length : ℤ) - (m : ℤ)) /
              ((k.length.factorial : ℚ) * ((l + k.length).choose k.length : ℚ))) *
            (Nat.stirlingSecond (l + k.length) m : ℚ) *
            MultiLogarithm.multiStirlingFirst k m := by
  have h := congrArg (PowerSeries.coeff n)
    (multiBernoulliSeries_eq_rescale_higherOrderBernoulli_mul (R := ℚ) k)
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [multiBernoulli_def, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_higherOrderBernoulli, Algebra.algebraMap_self, RingHom.id_apply,
    smul_eq_mul]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hch1 : ((n.choose l : ℚ) * (l.factorial : ℚ) * ((n - l).factorial : ℚ)) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
  have hch2 : (((l + k.length).choose k.length : ℚ) * (k.length.factorial : ℚ) *
      (l.factorial : ℚ)) = ((l + k.length).factorial : ℚ) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k.length l)
    rw [Nat.add_sub_cancel_right] at hch
    exact_mod_cast hch
  have hsign : (-1 : ℚ) ^ ((m : ℤ) - (l : ℤ)) *
      ((-1 : ℚ) ^ k.length * (-1 : ℚ) ^ (n - l)) =
      (-1 : ℚ) ^ ((n : ℤ) - (k.length : ℤ) - (m : ℤ)) := by
    rw [← zpow_natCast (-1 : ℚ) k.length, ← zpow_natCast (-1 : ℚ) (n - l),
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    exact neg_one_zpow_eq_of_even_sub (c := (m : ℤ) - (l : ℤ) + (k.length : ℤ)) (by omega)
  have hfac_n : ((n - l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_l : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_r : (k.length.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_r : (((l + k.length).choose k.length : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left k.length l)).ne'
  have hrearr :
      (n.factorial : ℚ) *
          (((-1 : ℚ) ^ ((m : ℤ) - (l : ℤ)) * (Nat.stirlingSecond (l + k.length) m : ℚ) *
              MultiLogarithm.multiStirlingFirst k m / ((l + k.length).factorial : ℚ)) *
            ((-1 : ℚ) ^ k.length *
              ((-1 : ℚ) ^ (n - l) * (_root_.higherOrderBernoulli k.length (n - l) /
                ((n - l).factorial : ℚ))))) =
        ((n.factorial : ℚ) / (((l + k.length).factorial : ℚ) * ((n - l).factorial : ℚ))) *
          _root_.higherOrderBernoulli k.length (n - l) *
          ((-1 : ℚ) ^ ((m : ℤ) - (l : ℤ)) * ((-1 : ℚ) ^ k.length * (-1 : ℚ) ^ (n - l))) *
          (Nat.stirlingSecond (l + k.length) m : ℚ) *
          MultiLogarithm.multiStirlingFirst k m := by
    ring
  rw [hrearr, hsign, ← hch1, ← hch2]
  field_simp [hfac_n, hfac_l, hfac_r, hch_r]

/-! ### Compositional inversion Eq. (22)–(23) and multi-Stirling inversion -/

section Eq22To23

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma hasSubst_neg_rescale_log :
    PowerSeries.HasSubst (-PowerSeries.rescale (-1 : R) (PowerSeries.log R)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [map_neg, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_log, mul_zero,
      neg_zero])

private lemma exp_subst_rescale_neg_one_log :
    (PowerSeries.exp R).subst (PowerSeries.rescale (-1 : R) (PowerSeries.log R)) =
      1 - PowerSeries.X := by
  rw [PowerSeries.rescale_eq_subst (-1 : R) (PowerSeries.log R),
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log
      (PowerSeries.HasSubst.smul_X' (-1 : R)),
    PowerSeries.subst_exp_log R, ← PowerSeries.rescale_eq_subst (-1 : R) (1 + PowerSeries.X)]
  ext (_ | n) <;> simp

/-- Compositional right-inverse identity $(1 - e^{-X}) \circ (-\log(1 - X)) = X$ in
$R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem oneSubExpNeg_subst_neg_rescale_log :
    (oneSubExpNeg R).subst (-PowerSeries.rescale (-1 : R) (PowerSeries.log R)) =
      (PowerSeries.X : R⟦X⟧) := by
  have hu : PowerSeries.HasSubst (-PowerSeries.rescale (-1 : R) (PowerSeries.log R)) :=
    hasSubst_neg_rescale_log
  have hres :
      (PowerSeries.rescale (-1 : R) (PowerSeries.exp R)).subst
          (-PowerSeries.rescale (-1 : R) (PowerSeries.log R)) =
        1 - PowerSeries.X := by
    rw [PowerSeries.rescale_eq_subst (-1 : R) (PowerSeries.exp R),
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' (-1 : R)) hu,
      PowerSeries.subst_smul hu, PowerSeries.subst_X hu, neg_one_smul, neg_neg,
      exp_subst_rescale_neg_one_log]
  rw [oneSubExpNeg_def, PowerSeries.subst_sub hu, ← map_one (PowerSeries.C (R := R)),
    PowerSeries.subst_C, hres]
  change 1 - (1 - (PowerSeries.X : R⟦X⟧)) = PowerSeries.X
  ring

/-- Compositional inversion recovering $X^{-|k|} \mathrm{Li}_k(X)$ from
`multiBernoulliSeries R k` evaluated at $-\log(1 - X)$. -/
theorem multiLogDivXPow_eq_subst_multiBernoulliSeries (k : List ℤ) :
    multiLogDivXPow R k =
      (multiBernoulliSeries R k).subst (-PowerSeries.rescale (-1 : R) (PowerSeries.log R)) := by
  rw [multiBernoulliSeries_def,
    PowerSeries.subst_comp_subst_apply hasSubst_oneSubExpNeg hasSubst_neg_rescale_log,
    oneSubExpNeg_subst_neg_rescale_log, PowerSeries.X_subst]

private lemma coeff_neg_rescale_log_pow (m n : ℕ) :
    PowerSeries.coeff n ((-PowerSeries.rescale (-1 : R) (PowerSeries.log R)) ^ m) =
      algebraMap ℚ R ((m.factorial : ℚ) * (Nat.stirlingFirst n m : ℚ) / (n.factorial : ℚ)) := by
  rw [PowerSeries.neg_rescale_log_pow_eq_factorial_smul_multiLog, PowerSeries.coeff_smul,
    smul_eq_mul, PowerSeries.coeff_multiLog, multiLogCoeff_replicate_one,
    ← map_natCast (algebraMap ℚ R), ← map_mul, mul_div_assoc]

/-- Coefficient formula for substituting $-\log(1 - X)$ into `multiBernoulliSeries R k` over any
commutative $\mathbb{Q}$-algebra $R$:
$[X^n]\bigl(\mathrm{multiBernoulliSeries}\,R\,k\,(-\log(1 - X))\bigr) =
  \frac{1}{n!} \sum_{m=0}^n B_m^{(k)} \genfrac{[}{]}{0pt}{}{n}{m}$. -/
theorem coeff_subst_neg_rescale_log_multiBernoulliSeries (k : List ℤ) (n : ℕ) :
    PowerSeries.coeff n
        ((multiBernoulliSeries R k).subst (-PowerSeries.rescale (-1 : R) (PowerSeries.log R))) =
      algebraMap ℚ R
        ((∑ m ∈ Finset.range (n + 1),
          multiBernoulli k m * (Nat.stirlingFirst n m : ℚ)) / (n.factorial : ℚ)) := by
  rw [PowerSeries.coeff_subst' hasSubst_neg_rescale_log]
  have hsupp :
      (Function.support fun m : ℕ ↦
          PowerSeries.coeff m (multiBernoulliSeries R k) •
            PowerSeries.coeff n ((-PowerSeries.rescale (-1 : R) (PowerSeries.log R)) ^ m)) ⊆
        Finset.range (n + 1) := by
    intro m hm
    rw [Function.mem_support, ne_eq] at hm
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    have hnm : n < m := Nat.lt_of_not_le hlt
    exact hm (by simp [coeff_neg_rescale_log_pow, Nat.stirlingFirst_eq_zero_of_lt hnm])
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [smul_eq_mul, coeff_multiBernoulliSeries, coeff_neg_rescale_log_pow, ← map_mul]
  congr 1
  field_simp [hm0]

end Eq22To23

/-- Closed-form expression for the shifted multi-Stirling number of the first kind
$S_1^{(k)}(n + |k|, |k|)$ in terms of multi-Bernoulli numbers $B_m^{(k)}$ and unsigned Stirling
numbers of the first kind $\genfrac{[}{]}{0pt}{}{n}{m}$. -/
theorem multiStirlingFirst_add_eq_sum_multiBernoulli_stirlingFirst
    (k : List ℤ) (n : ℕ) :
    MultiLogarithm.multiStirlingFirst k (n + k.length) =
      (k.length.factorial : ℚ) * ((n + k.length).choose n : ℚ) *
        ∑ m ∈ Finset.range (n + 1),
          multiBernoulli k m * (Nat.stirlingFirst n m : ℚ) := by
  have h := congrArg (PowerSeries.coeff n)
    (multiLogDivXPow_eq_subst_multiBernoulliSeries (R := ℚ) k)
  simp only [coeff_multiLogDivXPow, coeff_subst_neg_rescale_log_multiBernoulliSeries,
    Algebra.algebraMap_self, RingHom.id_apply] at h
  have hch : ((n + k.length).choose n : ℚ) * (n.factorial : ℚ) * (k.length.factorial : ℚ) =
      ((n + k.length).factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k.length)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [MultiLogarithm.multiStirlingFirst_def, h, ← hch]
  field_simp [hn0]

/-! ### Multi-Lah numbers via multi-Stirling and Stirling numbers -/

private lemma coeff_invOneSubPow_val {S : Type*} [CommRing S] (d j : ℕ) :
    PowerSeries.coeff j (PowerSeries.invOneSubPow S d).val = ((d + j - 1).choose j : S) := by
  cases d with
  | zero =>
    rw [PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.coeff_one]
    cases j with
    | zero => simp
    | succ j => simp
  | succ d =>
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show d + 1 + j - 1 = d + j by omega, Nat.choose_symm_add]

/-- Closed-form expression for the $n$-th multi-Lah number $L^{(k)}(n, |k|)$ in terms of
multi-Stirling numbers of the first kind $S_1^{(k)}(m, |k|)$ and Stirling numbers of the second
kind $\genfrac{\{}{\}}{0pt}{}{l}{m}$, holding unconditionally for all
$k : \mathrm{List}\,\mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem multiLah_eq_sum_multiStirlingFirst_stirlingSecond (k : List ℤ) (n : ℕ) :
    multiLah k n =
      ∑ l ∈ Finset.Icc k.length n,
        ∑ m ∈ Finset.Icc k.length l,
          MultiLogarithm.multiStirlingFirst k m * (-1 : ℚ) ^ ((m : ℤ) - (l : ℤ)) *
            (Nat.stirlingSecond l m : ℚ) *
            ((k.length + n - l - 1).choose (n - l) : ℚ) *
            ((n.factorial : ℚ) / (l.factorial : ℚ)) := by
  rw [multiLah_def, multiLahSeries_def,
    mul_comm (PowerSeries.invOneSubPow ℚ k.length).val, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  have hsub : Finset.Icc k.length n ⊆ Finset.range (n + 1) := by
    intro l hl
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
  have hzero : ∀ l ∈ Finset.range (n + 1), l ∉ Finset.Icc k.length n →
      (n.factorial : ℚ) *
        (PowerSeries.coeff l ((PowerSeries.multiLog ℚ k).subst (oneSubExpNeg ℚ)) *
          PowerSeries.coeff (n - l) (PowerSeries.invOneSubPow ℚ k.length).val) = 0 := by
    intro l hl hnot
    have hlt : l < k.length := by
      have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [Finset.mem_Icc, not_and_or] at hnot
      rcases hnot with h1 | h2
      · exact Nat.lt_of_not_le h1
      · exact absurd hln h2
    rw [coeff_subst_oneSubExpNeg_multiLog, Finset.Icc_eq_empty_of_lt hlt,
      Finset.sum_empty, map_zero, zero_mul, mul_zero]
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
  rw [coeff_subst_oneSubExpNeg_multiLog, Algebra.algebraMap_self, RingHom.id_apply,
    coeff_invOneSubPow_val, show k.length + (n - l) - 1 = k.length + n - l - 1 by omega,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-! ### Concrete witnesses and non-vacuity -/

private lemma sum_Icc_two_two (f : ℕ → ℚ) : ∑ m ∈ Finset.Icc 2 2, f m = f 2 := by
  simp

private lemma sum_Icc_two_three (f : ℕ → ℚ) : ∑ m ∈ Finset.Icc 2 3, f m = f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_two_two]

private lemma sum_Icc_two_four (f : ℕ → ℚ) : ∑ m ∈ Finset.Icc 2 4, f m = f 2 + f 3 + f 4 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_two_three]

/-- Non-vacuity and concrete rational evaluation witnesses on `ℚ⟦X⟧`, verifying exact values on
nontrivial multi-indices `[1, 2]`, `[1, -1]`, and `[1, 1]` via Theorems 2, 4, and 5. -/
theorem exists_mainTheorems_witness :
    Nontrivial (PowerSeries ℚ) ∧
      MultiLogarithm.multiStirlingFirst [1, 2] 2 = 1 / 2 ∧
      MultiLogarithm.multiStirlingFirst [1, 2] 3 = 1 ∧
      MultiLogarithm.multiStirlingFirst [1, 2] 4 = 11 / 4 ∧
      MultiLogarithm.multiStirlingFirst [1, -1] 2 = 4 ∧
      MultiLogarithm.multiStirlingFirst [1, -1] 3 = 27 ∧
      multiBernoulli [1, 2] 1 = 1 / 6 ∧
      multiBernoulli [1, 2] 2 = 1 / 16 ∧
      multiLah [1, 2] 3 = 5 / 2 ∧
      multiLah [1, -1] 3 = 39 ∧
      multiBernoulli [1, 1] 1 = 1 / 2 ∧
      MultiLogarithm.multiStirlingFirst [1, 1] 3 = 3 ∧
      multiLah [1, 1] 3 = 6 := by
  have hw := exists_preliminaries_witness
  have hs12_2 : MultiLogarithm.multiStirlingFirst [1, 2] 2 = 1 / 2 := by
    rw [show ([1, 2] : List ℤ) = [1] ++ [2] from rfl,
      MultiLogarithm.multiStirlingFirst_concat_succ_eq_factorial_mul,
      MultiLogarithm.multiHarmonicSum_singleton]
    simp
    norm_num
  have hs12_3 : MultiLogarithm.multiStirlingFirst [1, 2] 3 = 1 :=
    MultiLogarithm.multiStirlingFirst_one_two_three
  have hs1m1_2 : MultiLogarithm.multiStirlingFirst [1, -1] 2 = 4 := by
    rw [show ([1, -1] : List ℤ) = [1] ++ [-1] from rfl,
      MultiLogarithm.multiStirlingFirst_concat_succ_eq_factorial_mul,
      MultiLogarithm.multiHarmonicSum_singleton]
    simp
    norm_num
  have hs1m1_3 : MultiLogarithm.multiStirlingFirst [1, -1] 3 = 27 := by
    rw [show ([1, -1] : List ℤ) = [1] ++ [-1] from rfl,
      MultiLogarithm.multiStirlingFirst_concat_succ_eq_factorial_mul,
      MultiLogarithm.multiHarmonicSum_singleton]
    simp [Finset.sum_Icc_succ_top]
    norm_num
  have hs11_2 : MultiLogarithm.multiStirlingFirst [1, 1] 2 = 1 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, multiStirlingFirst_replicate_one]
    norm_num [Nat.stirlingFirst]
  have hs11_3 : MultiLogarithm.multiStirlingFirst [1, 1] 3 = 3 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, multiStirlingFirst_replicate_one]
    norm_num [Nat.stirlingFirst]
  have hb12_0 : multiBernoulli [1, 2] 0 = 1 / 4 := by
    rw [multiBernoulli_zero_right, show ([1, 2] : List ℤ).length = 2 from rfl,
      show ([1, 2] : List ℤ) = [1] ++ [2] from rfl,
      MultiLogarithm.multiLogCoeff_concat_succ, MultiLogarithm.multiHarmonicSum_singleton]
    simp
    norm_num
  have hb12_1 : multiBernoulli [1, 2] 1 = 1 / 6 := by
    rw [multiBernoulli_eq_sum_higherOrderBernoulli_stirlingSecond_multiStirlingFirst,
      show ([1, 2] : List ℤ).length = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      sum_Icc_two_two, sum_Icc_two_three, hs12_2, hs12_3, hw.2.2.2.1,
      _root_.higherOrderBernoulli_zero_right]
    norm_num [Nat.factorial, Nat.choose, Nat.stirlingSecond]
  have hb12_2 : multiBernoulli [1, 2] 2 = 1 / 16 := by
    rw [multiBernoulli_eq_sum_higherOrderBernoulli_stirlingSecond_multiStirlingFirst]
    have hs12_4_def : MultiLogarithm.multiStirlingFirst [1, 2] 4 = 11 / 4 := by
      rw [show ([1, 2] : List ℤ) = [1] ++ [2] from rfl,
        MultiLogarithm.multiStirlingFirst_concat_succ_eq_factorial_mul,
        MultiLogarithm.multiHarmonicSum_singleton]
      simp [Finset.sum_Icc_succ_top]
      norm_num
    rw [show ([1, 2] : List ℤ).length = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, sum_Icc_two_two, sum_Icc_two_three, sum_Icc_two_four, hs12_2, hs12_3,
      hs12_4_def, hw.2.2.2.1, hw.2.2.2.2.1, _root_.higherOrderBernoulli_zero_right]
    norm_num [Nat.factorial, Nat.choose, Nat.stirlingSecond]
  have hs12_4 : MultiLogarithm.multiStirlingFirst [1, 2] 4 = 11 / 4 := by
    have h4 := multiStirlingFirst_add_eq_sum_multiBernoulli_stirlingFirst [1, 2] 2
    rw [show ([1, 2] : List ℤ).length = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hb12_0, hb12_1, hb12_2] at h4
    norm_num [Nat.factorial, Nat.choose, Nat.stirlingFirst] at h4
    exact h4
  have hl12_3 : multiLah [1, 2] 3 = 5 / 2 := by
    rw [multiLah_eq_sum_multiStirlingFirst_stirlingSecond,
      show ([1, 2] : List ℤ).length = 2 from rfl, sum_Icc_two_three, sum_Icc_two_two,
      sum_Icc_two_three, hs12_2, hs12_3]
    norm_num [Nat.factorial, Nat.choose, Nat.stirlingSecond]
  have hl1m1_3 : multiLah [1, -1] 3 = 39 := by
    rw [multiLah_eq_sum_multiStirlingFirst_stirlingSecond,
      show ([1, -1] : List ℤ).length = 2 from rfl, sum_Icc_two_three, sum_Icc_two_two,
      sum_Icc_two_three, hs1m1_2, hs1m1_3]
    norm_num [Nat.factorial, Nat.choose, Nat.stirlingSecond]
  have hb11_1 : multiBernoulli [1, 1] 1 = 1 / 2 := by
    rw [multiBernoulli_eq_sum_higherOrderBernoulli_stirlingSecond_multiStirlingFirst,
      show ([1, 1] : List ℤ).length = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      sum_Icc_two_two, sum_Icc_two_three, hs11_2, hs11_3, hw.2.2.2.1,
      _root_.higherOrderBernoulli_zero_right]
    norm_num [Nat.factorial, Nat.choose, Nat.stirlingSecond]
  have hl11_3 : multiLah [1, 1] 3 = 6 := by
    rw [multiLah_eq_sum_multiStirlingFirst_stirlingSecond,
      show ([1, 1] : List ℤ).length = 2 from rfl, sum_Icc_two_three, sum_Icc_two_two,
      sum_Icc_two_three, hs11_2, hs11_3]
    norm_num [Nat.factorial, Nat.choose, Nat.stirlingSecond]
  exact ⟨hw.1, hs12_2, hs12_3, hs12_4, hs1m1_2, hs1m1_3, hb12_1, hb12_2, hl12_3, hl1m1_3,
    hb11_1, hs11_3, hl11_3⟩

end Papers.arxiv_2106_10917

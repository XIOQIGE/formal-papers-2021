module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import Papers.arxiv_2110_10796.CircleDefs

import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Arithmetic Bounds, Wigert's Estimate, Gauss Circle Error, and Second Moment for $r_2$

Establishes the core arithmetic bounds on the sum-of-two-squares function `sumTwoSquares` ($r_2$)
used throughout `arXiv:2110.10796v1`:

1. Pointwise positivity on squares, divisor bound $r_2(m) \le 4\tau(m)$,
   $O_\varepsilon(m^\varepsilon)$ growth, coprime multiplicativity, and the square-factor inequality
   $4 r_2(mk^2) \le r_2(m) r_2(k^2)$.
2. Wigert's divisor bound (``): $r_2(m) \le m^{c / \log\log m}$ for $m \ge 3$.
3. Circle lattice-point sum $\sum_{0 \le m \le X} r_2(m) \le 9 X$, the Gauss circle error
   $\sum_{0 \le m \le X} r_2(m) = \pi X + O(\sqrt{X} + 1)$, and convergence of
   $\sum_{m=1}^\infty r_2(m) m^{-\sigma} \ll (\sigma - 1)^{-1}$ for $1 < \sigma \le 2$.
4. The logarithmic first moment (``) $\sum_{1 \le m \le M} r_2(m)/m \ll 1 + \log M$
   and the second-moment upper bound (``)
   $\sum_{1 \le m \le N} r_2(m)^2 \ll N (1 + \log N)$.

## Main declarations

* `Papers.arxiv_2110_10796.sumTwoSquares_pos_sq`,
  `Papers.arxiv_2110_10796.sumTwoSquares_le_four_mul_divisors`,
  `Papers.arxiv_2110_10796.exists_sumTwoSquares_le_rpow`,
  `Papers.arxiv_2110_10796.four_mul_sumTwoSquares_mul_sq_le`: pointwise and multiplicative
  estimates on `sumTwoSquares`.
* `Papers.arxiv_2110_10796.exists_sumTwoSquares_le_rpow_div_log_log`: Wigert's divisor bound
  (``).
* `Papers.arxiv_2110_10796.sum_sumTwoSquares_le`,
  `Papers.arxiv_2110_10796.exists_abs_sum_sumTwoSquares_sub_pi_mul_le`,
  `Papers.arxiv_2110_10796.summable_sumTwoSquares_div_rpow`,
  `Papers.arxiv_2110_10796.exists_sum_sumTwoSquares_div_rpow_le_inv_sub`: circle lattice sums,
  Gauss circle error, and Dirichlet series convergence.
* `Papers.arxiv_2110_10796.exists_sum_sumTwoSquares_div_le_log`,
  `Papers.arxiv_2110_10796.exists_sum_sumTwoSquares_sq_le`: first-moment logarithmic bound
  (``) and second-moment upper bound (``).

## Source correspondence

Formalizes the arithmetic bounds for $r_2(m)$ used in Section 2 (``), Section 3
(``), Section 4 (``, ``, ``), and Section 5
(``) of `main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ArithmeticFunction.zeta ENNReal

namespace Papers.arxiv_2110_10796

/-! ### 1. Pointwise, Divisor, and Multiplicative Bounds on `sumTwoSquares` -/

/-- For every $k \ge 1$, the square $k^2$ has at least the four axis representations
$(\pm k, 0)$ and $(0, \pm k)$, so $r_2(k^2) \ge 4$. -/
theorem sumTwoSquares_pos_sq {k : ℕ} (hk : 1 ≤ k) : 4 ≤ sumTwoSquares (k ^ 2) := by
  rw [sumTwoSquares_eq_card_sq_add_sq]
  let S : Finset (ℤ × ℤ) := {((k : ℤ), 0), (-(k : ℤ), 0), (0, (k : ℤ)), (0, -(k : ℤ))}
  have hhk : (k : ℤ) ≤ (k ^ 2 : ℕ) := by
    rw [Nat.cast_pow]
    exact_mod_cast Nat.le_self_pow two_ne_zero k
  have hsub : S ⊆ (Finset.Icc (-((k ^ 2 : ℕ) : ℤ)) (k ^ 2 : ℕ) ×ˢ
      Finset.Icc (-((k ^ 2 : ℕ) : ℤ)) (k ^ 2 : ℕ)).filter
      (fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = ((k ^ 2 : ℕ) : ℤ)) := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    rcases hp with rfl | rfl | rfl | rfl <;>
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩ <;>
      simp [Nat.cast_pow]
  have hcard : S.card = 4 := by
    have h1 : ((k : ℤ), (0 : ℤ)) ∉ ({(-(k : ℤ), 0), (0, (k : ℤ)), (0, -(k : ℤ))} :
        Finset (ℤ × ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have h2 : (-(k : ℤ), (0 : ℤ)) ∉ ({(0, (k : ℤ)), (0, -(k : ℤ))} : Finset (ℤ × ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have h3 : ((0 : ℤ), (k : ℤ)) ∉ ({((0 : ℤ), -(k : ℤ))} : Finset (ℤ × ℤ)) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

private lemma sumTwoSquares_eq_card_normShellFinset (m : ℕ) :
    sumTwoSquares m = (GaussianInt.normShellFinset m).card := by
  rw [sumTwoSquares_eq_card_sq_add_sq]
  refine Finset.card_nbij' (fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt))
    (fun z : GaussianInt ↦ (z.re, z.im)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    rw [Finset.mem_coe, GaussianInt.mem_normShellFinset, Zsqrtd.norm_def]
    simpa [sq] using hp.2
  · intro z hz
    rw [Finset.mem_coe, GaussianInt.mem_normShellFinset, Zsqrtd.norm_def] at hz
    have hsq : z.re ^ 2 + z.im ^ 2 = (m : ℤ) := by simpa [sq] using hz
    have hm_le : (m : ℤ) ≤ (m : ℤ) ^ 2 := by
      have h : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
      exact_mod_cast h
    have h1 : -(m : ℤ) ≤ z.re ∧ z.re ≤ m :=
      abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg z.im]) (Int.natCast_nonneg m)
    have h2 : -(m : ℤ) ≤ z.im ∧ z.im ≤ m :=
      abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg z.re]) (Int.natCast_nonneg m)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1, Finset.mem_Icc.mpr h2⟩, hsq⟩)
  · intro p _
    rfl
  · intro z _
    ext <;> rfl

/-- Divisor bound $r_2(m) \le 4\,\tau(m)$ for every $m \ge 1$. -/
theorem sumTwoSquares_le_four_mul_divisors {m : ℕ} (hm : 1 ≤ m) :
    sumTwoSquares m ≤ 4 * m.divisors.card := by
  rw [sumTwoSquares_eq_card_normShellFinset]
  exact GaussianInt.card_normShellFinset_le_four_mul_divisors (by omega)

/-- Subpolynomial bound: for every $\varepsilon > 0$, there exists $C > 0$ such that
$r_2(m) \le C\,m^\varepsilon$ for all $m \ge 1$. -/
theorem exists_sumTwoSquares_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → (sumTwoSquares m : ℝ) ≤ C * (m : ℝ) ^ ε := by
  obtain ⟨C₁, hC₁, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  refine ⟨4 * C₁, by positivity, fun m hm ↦ ?_⟩
  have hr : (sumTwoSquares m : ℝ) ≤ 4 * (m.divisors.card : ℝ) := by
    exact_mod_cast sumTwoSquares_le_four_mul_divisors hm
  calc (sumTwoSquares m : ℝ)
      ≤ 4 * (m.divisors.card : ℝ) := hr
    _ ≤ 4 * (C₁ * (m : ℝ) ^ ε) := mul_le_mul_of_nonneg_left (hdiv m) (by norm_num)
    _ = 4 * C₁ * (m : ℝ) ^ ε := by ring

private lemma kroneckerSym_neg_four_natCast (n : ℕ) :
    TauCeti.kroneckerSym (-4) n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  have hmod : TauCeti.kroneckerSym (-4) (n : ℤ) =
      TauCeti.kroneckerSym (-4) (((n % 4 : ℕ) : ℤ)) := by
    refine TauCeti.kroneckerSym_mod_right' (Or.inl (by decide)) ?_
    rw [Int.emod_neg, Int.emod_neg]
    omega
  rw [hmod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  have h2 : n % 2 = (n % 4) % 2 := by omega
  rw [h2]
  interval_cases h : n % 4
  · rw [Nat.cast_zero, TauCeti.kroneckerSym_zero_right]; norm_num
  · rw [Nat.cast_one, TauCeti.kroneckerSym_one_right]; norm_num
  · rw [TauCeti.kroneckerSym_eq_zero_iff.mpr (by decide)]; norm_num
  · have heq : TauCeti.kroneckerSym (-4) ((3 : ℕ) : ℤ) = TauCeti.kroneckerSym (-4) (-1) :=
      TauCeti.kroneckerSym_mod_right' (Or.inl (by decide)) (by decide)
    rw [heq, TauCeti.kroneckerSym_neg_one_right]
    norm_num

private def chiFourArith : ArithmeticFunction ℤ where
  toFun n := TauCeti.kroneckerSym (-4) n
  map_zero' := by simp

private lemma chiFourArith_isMultiplicative : chiFourArith.IsMultiplicative :=
  ⟨by simp [chiFourArith], fun {_ _} _ ↦ by
    simp [chiFourArith, Nat.cast_mul, TauCeti.kroneckerSym_mul_right_of_ne_neg_one
      (by decide : (-4 : ℤ) ≠ -1)]⟩

private def sumTwoSquaresReduced : ArithmeticFunction ℤ :=
  chiFourArith * (ζ : ArithmeticFunction ℤ)

private lemma sumTwoSquaresReduced_isMultiplicative :
    sumTwoSquaresReduced.IsMultiplicative :=
  chiFourArith_isMultiplicative.mul ArithmeticFunction.isMultiplicative_zeta.natCast

private lemma sumTwoSquaresReduced_apply (n : ℕ) :
    sumTwoSquaresReduced n = ∑ d ∈ n.divisors, TauCeti.kroneckerSym (-4) d := by
  rw [sumTwoSquaresReduced, ArithmeticFunction.coe_mul_zeta_apply]
  rfl

private lemma four_mul_sumTwoSquaresReduced_eq {n : ℕ} (hn : 1 ≤ n) :
    4 * sumTwoSquaresReduced n = (sumTwoSquares n : ℤ) := by
  rw [sumTwoSquaresReduced_apply, sumTwoSquares_eq_four_mul_sum_kronecker hn]

private lemma sumTwoSquaresReduced_nonneg (n : ℕ) : 0 ≤ sumTwoSquaresReduced n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sumTwoSquaresReduced]
  · have h4 := four_mul_sumTwoSquaresReduced_eq (Nat.pos_of_ne_zero hn)
    omega

private lemma sumTwoSquaresReduced_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sumTwoSquaresReduced (p ^ e) =
      if p = 2 then 1 else if p % 4 = 1 then (e : ℤ) + 1 else if Even e then 1 else 0 := by
  rw [sumTwoSquaresReduced_apply, Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ i ∈ Finset.range (e + 1),
      TauCeti.kroneckerSym (-4) ((p ^ i : ℕ) : ℤ) =
        (TauCeti.kroneckerSym (-4) (p : ℤ)) ^ i := fun i _ ↦ by
    rw [Nat.cast_pow, TauCeti.kroneckerSym_pow_right]
  rw [Finset.sum_congr rfl hterm, kroneckerSym_neg_four_natCast]
  rcases hp.eq_two_or_odd with rfl | hodd
  · simp only [↓reduceIte, Nat.mod_self]
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ zero_pow hi)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos e)) h)]
    simp
  · have hp2 : p ≠ 2 := by omega
    have h2 : p % 2 ≠ 0 := by omega
    simp only [hp2, ↓reduceIte, h2]
    by_cases h1 : p % 4 = 1
    · simp [h1, Finset.sum_const, Finset.card_range]
    · simp only [h1, ↓reduceIte]
      have hsum_even : ∀ j : ℕ, ∑ i ∈ Finset.range (2 * j + 1), (-1 : ℤ) ^ i = 1 := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Odd.neg_one_pow ⟨j, rfl⟩,
            Even.neg_one_pow ⟨j + 1, by omega⟩]
          norm_num
      rcases Nat.even_or_odd' e with ⟨j, rfl | rfl⟩
      · have hev : Even (2 * j) := ⟨j, by omega⟩
        simp only [hev, ↓reduceIte, hsum_even j]
      · have hne : ¬ Even (2 * j + 1) := by rintro ⟨k, hk⟩; omega
        simp only [hne, ↓reduceIte]
        rw [Finset.sum_range_succ, hsum_even j, Odd.neg_one_pow ⟨j, rfl⟩]
        ring

/-- Coprime multiplicativity of `sumTwoSquares`:
for coprime $m, n \ge 1$, $4 r_2(mn) = r_2(m) r_2(n)$. -/
theorem sumTwoSquares_mul_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : m.Coprime n) :
    4 * sumTwoSquares (m * n) = sumTwoSquares m * sumTwoSquares n := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  zify
  rw [← four_mul_sumTwoSquaresReduced_eq hmn, ← four_mul_sumTwoSquaresReduced_eq hm,
    ← four_mul_sumTwoSquaresReduced_eq hn,
    sumTwoSquaresReduced_isMultiplicative.map_mul_of_coprime hcop]
  ring

private lemma sumTwoSquaresReduced_mul_sq_le (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    sumTwoSquaresReduced (m * k ^ 2) ≤ sumTwoSquaresReduced m * sumTwoSquaresReduced (k ^ 2) := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [sumTwoSquaresReduced_isMultiplicative.map_one]
    · set p := k.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hk0 : k ≠ 0 := by omega
      set f := k.factorization p
      set k' := ordCompl[p] k
      have hf : 0 < f := hp.factorization_pos_of_dvd hk0 (Nat.minFac_dvd k)
      have hndvd_k' : ¬ p ∣ k' := Nat.not_dvd_ordCompl hp hk0
      have hk'_pos : 1 ≤ k' := Nat.ordCompl_pos p hk0
      have hk_eq : k = p ^ f * k' := (Nat.ordProj_mul_ordCompl_eq_self k p).symm
      have hk'_lt : k' < k := by
        rw [hk_eq]
        exact lt_mul_of_one_lt_left hk'_pos (Nat.one_lt_pow hf.ne' hp.one_lt)
      have hm0 : m ≠ 0 := by omega
      set e := m.factorization p
      set m' := ordCompl[p] m
      have hm_eq : m = p ^ e * m' := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
      have hndvd_m' : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp hm0
      have hm'_pos : 1 ≤ m' := Nat.ordCompl_pos p hm0
      have hcop_pm : (p ^ e).Coprime m' := (hp.coprime_iff_not_dvd.mpr hndvd_m').pow_left e
      have hcop_pk : (p ^ (2 * f)).Coprime (k' ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr hndvd_k').pow_left (2 * f)).pow_right 2
      have hcop_pmk : (p ^ (e + 2 * f)).Coprime (m' * k' ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr hndvd_m').mul_right
          ((hp.coprime_iff_not_dvd.mpr hndvd_k').pow_right 2)).pow_left (e + 2 * f)
      have hdecomp_mk : m * k ^ 2 = p ^ (e + 2 * f) * (m' * k' ^ 2) := by
        calc m * k ^ 2 = (p ^ e * m') * (p ^ f * k') ^ 2 := by rw [← hm_eq, ← hk_eq]
          _ = p ^ (e + 2 * f) * (m' * k' ^ 2) := by rw [mul_pow, ← pow_mul, pow_add]; ring
      have hdecomp_k2 : k ^ 2 = p ^ (2 * f) * k' ^ 2 := by
        calc k ^ 2 = (p ^ f * k') ^ 2 := by rw [← hk_eq]
          _ = p ^ (2 * f) * k' ^ 2 := by rw [mul_pow, ← pow_mul]; ring
      have hpp : sumTwoSquaresReduced (p ^ (e + 2 * f)) ≤
          sumTwoSquaresReduced (p ^ e) * sumTwoSquaresReduced (p ^ (2 * f)) := by
        rw [sumTwoSquaresReduced_prime_pow hp, sumTwoSquaresReduced_prime_pow hp,
          sumTwoSquaresReduced_prime_pow hp]
        by_cases hp2 : p = 2
        · simp [hp2]
        · by_cases hp1 : p % 4 = 1
          · simp only [hp2, ↓reduceIte, hp1]
            push_cast
            nlinarith
          · have hev2f : Even (2 * f) := ⟨f, by omega⟩
            simp only [hp2, ↓reduceIte, hp1, hev2f, Nat.even_add, iff_true]
            by_cases he : Even e <;> simp [he]
      have hrec : sumTwoSquaresReduced (m' * k' ^ 2) ≤
          sumTwoSquaresReduced m' * sumTwoSquaresReduced (k' ^ 2) :=
        ih k' hk'_lt m' hm'_pos hk'_pos
      rw [hdecomp_mk, sumTwoSquaresReduced_isMultiplicative.map_mul_of_coprime hcop_pmk,
        hm_eq, sumTwoSquaresReduced_isMultiplicative.map_mul_of_coprime hcop_pm,
        hdecomp_k2, sumTwoSquaresReduced_isMultiplicative.map_mul_of_coprime hcop_pk]
      have hmul :
          sumTwoSquaresReduced (p ^ (e + 2 * f)) * sumTwoSquaresReduced (m' * k' ^ 2) ≤
            (sumTwoSquaresReduced (p ^ e) * sumTwoSquaresReduced (p ^ (2 * f))) *
              (sumTwoSquaresReduced m' * sumTwoSquaresReduced (k' ^ 2)) :=
        mul_le_mul hpp hrec (sumTwoSquaresReduced_nonneg _)
          (mul_nonneg (sumTwoSquaresReduced_nonneg _) (sumTwoSquaresReduced_nonneg _))
      exact hmul.trans_eq (by ring)

/-- Submultiplicativity for square multipliers:
for all $m \ge 1$ and $k \ge 1$, $4 r_2(m k^2) \le r_2(m) r_2(k^2)$. -/
theorem four_mul_sumTwoSquares_mul_sq_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    4 * sumTwoSquares (m * k ^ 2) ≤ sumTwoSquares m * sumTwoSquares (k ^ 2) := by
  have hmk : 1 ≤ m * k ^ 2 := Nat.mul_pos hm (pow_pos hk 2)
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  zify
  rw [← four_mul_sumTwoSquaresReduced_eq hmk, ← four_mul_sumTwoSquaresReduced_eq hm,
    ← four_mul_sumTwoSquaresReduced_eq hk2]
  have h := sumTwoSquaresReduced_mul_sq_le m k hm hk
  linarith

/-! ### 2. Wigert's Divisor Bound (``) -/

private lemma card_divisors_le_rpow_div_log_log :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m →
      (m.divisors.card : ℝ) ≤ (m : ℝ) ^ (c / Real.log (Real.log (m : ℝ))) := by
  let C₂ : ℝ := Real.log (2 / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hC₂_pos : 0 < C₂ := Real.log_pos (by
    rw [one_lt_div hlog2_pos]; linarith)
  let c : ℝ := 4 * C₂ + 16 + 2 * Real.log 2
  refine ⟨c, by positivity, fun m hm ↦ ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set L : ℝ := Real.log (m : ℝ)
  have hL_gt1 : 1 < L := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hm_ge3)
  set LL : ℝ := Real.log L
  have hLL_pos : 0 < LL := Real.log_pos hL_gt1
  set δ : ℝ := 2 * Real.log 2 / LL
  have hδ_pos : 0 < δ := by positivity
  set P : ℝ := Real.sqrt L
  have hP_pos : 0 < P := Real.sqrt_pos.mpr (by linarith)
  let S_small : Finset ℕ := m.primeFactors.filter fun p ↦ (p : ℝ) < P
  let S_large : Finset ℕ := m.primeFactors.filter fun p ↦ P ≤ (p : ℝ)
  have hdisj : Disjoint S_small S_large :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h2 h1
  have hunion : S_small ∪ S_large = m.primeFactors := by
    ext p
    simp only [S_small, S_large, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (lt_or_ge (p : ℝ) P).elim (fun hlt ↦ Or.inl ⟨h, hlt⟩) (fun hge ↦ Or.inr ⟨h, hge⟩)⟩
  have hsplit : (m.divisors.card : ℝ) =
      (∏ p ∈ S_small, (m.factorization p + 1 : ℝ)) *
        (∏ p ∈ S_large, (m.factorization p + 1 : ℝ)) := by
    rw [Nat.card_divisors hm0, Nat.cast_prod, ← hunion, Finset.prod_union hdisj]
    simp
  have hlarge : ∏ p ∈ S_large, (m.factorization p + 1 : ℝ) ≤ (m : ℝ) ^ δ := by
    have hpow_ge2 : ∀ p ∈ S_large, (2 : ℝ) ≤ (p : ℝ) ^ δ := fun p hp ↦ by
      have hpP : P ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2
      have hp_log : Real.log P ≤ Real.log (p : ℝ) := Real.log_le_log hP_pos hpP
      have hlogP : Real.log P = LL / 2 := by
        rw [show P = L ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow L,
          Real.log_rpow (by linarith : 0 < L), show Real.log L = LL from rfl]
        ring
      have hmul : Real.log 2 ≤ Real.log (p : ℝ) * δ := by
        calc Real.log 2 = δ * (LL / 2) := by
              dsimp [δ]; field_simp [hLL_pos.ne']
          _ = δ * Real.log P := by rw [hlogP]
          _ ≤ δ * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left hp_log hδ_pos.le
          _ = Real.log (p : ℝ) * δ := mul_comm _ _
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp hp).1).pos), ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr hmul
    have hfac_le : ∀ p ∈ S_large, (m.factorization p + 1 : ℝ) ≤
        ((p : ℝ) ^ m.factorization p) ^ δ := fun p hp ↦ by
      have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      have he : (m.factorization p + 1 : ℝ) ≤ (2 : ℝ) ^ m.factorization p := by
        exact_mod_cast Nat.lt_two_pow_self
      calc (m.factorization p + 1 : ℝ)
          ≤ (2 : ℝ) ^ m.factorization p := he
        _ ≤ ((p : ℝ) ^ δ) ^ m.factorization p :=
            pow_le_pow_left₀ (by norm_num) (hpow_ge2 p hp) _
        _ = ((p : ℝ) ^ m.factorization p) ^ δ := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ δ), ← Real.rpow_natCast (p : ℝ),
              ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le, mul_comm δ]
    calc ∏ p ∈ S_large, (m.factorization p + 1 : ℝ)
        ≤ ∏ p ∈ S_large, ((p : ℝ) ^ m.factorization p) ^ δ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac_le
      _ ≤ ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p) ^ δ :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
            (fun _ _ ↦ by positivity) fun p hp _ ↦ by
              have hp1 : (1 : ℝ) ≤ p := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
              exact Real.one_le_rpow (one_le_pow₀ hp1) hδ_pos.le
      _ = (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) ^ δ := by
          rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
      _ = (m : ℝ) ^ δ := by
          congr 1
          norm_cast
          exact (Nat.prod_primeFactors_pow_factorization hm0).symm
  have hsmall_card : (S_small.card : ℝ) ≤ P := by
    have hsub : S_small ⊆ Finset.Icc 1 ⌊P⌋₊ := fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      refine ⟨(Nat.prime_of_mem_primeFactors hp.1).one_lt.le, ?_⟩
      have hlt : (p : ℝ) < (⌊P⌋₊ : ℝ) + 1 := hp.2.trans (Nat.lt_floor_add_one P)
      have hnat : p < ⌊P⌋₊ + 1 := by exact_mod_cast hlt
      omega
    have hle : S_small.card ≤ ⌊P⌋₊ := (Finset.card_le_card hsub).trans (by simp)
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hP_pos.le)
  have hsmall_term : ∀ p ∈ S_small, (m.factorization p + 1 : ℝ) ≤ 2 * L / Real.log 2 := by
    intro p hp
    have hpm := Finset.mem_filter.mp hp
    have hp_prime := Nat.prime_of_mem_primeFactors hpm.1
    have hpow_le : 2 ^ m.factorization p ≤ m := by
      have h1 : 2 ^ m.factorization p ≤ p ^ m.factorization p :=
        Nat.pow_le_pow_left hp_prime.two_le _
      exact h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd m p))
    have hlog_pow : (m.factorization p : ℝ) * Real.log 2 ≤ L := by
      have h1 : Real.log ((2 ^ m.factorization p : ℕ) : ℝ) ≤ L :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpow_le)
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have h1_le : 1 ≤ L / Real.log 2 := (one_le_div hlog2_pos).mpr (by linarith)
    have he_le : (m.factorization p : ℝ) ≤ L / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlog_pow
    linarith [show 2 * L / Real.log 2 = L / Real.log 2 + L / Real.log 2 by ring]
  have hsmall_prod : ∏ p ∈ S_small, (m.factorization p + 1 : ℝ) ≤
      (2 * L / Real.log 2) ^ P := by
    have hbase : 1 ≤ 2 * L / Real.log 2 := by
      rw [one_le_div hlog2_pos]; linarith
    calc ∏ p ∈ S_small, (m.factorization p + 1 : ℝ)
        ≤ ∏ _p ∈ S_small, (2 * L / Real.log 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hsmall_term
      _ = (2 * L / Real.log 2) ^ S_small.card := Finset.prod_const _
      _ = (2 * L / Real.log 2) ^ (S_small.card : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 * L / Real.log 2) ^ P := Real.rpow_le_rpow_of_exponent_le hbase hsmall_card
  have hLL_le : LL ≤ 4 * L ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < L) (1 / 4 : ℝ))
    rw [Real.log_rpow (by linarith : 0 < L)] at h1
    linarith
  have hL14_le : L ^ (1 / 4 : ℝ) ≤ P := by
    rw [show P = L ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow L]
    exact Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by norm_num)
  have hL14_sq : (L ^ (1 / 4 : ℝ)) ^ 2 = P := by
    rw [← Real.rpow_natCast (L ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith : 0 ≤ L),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hLL_sq : LL ^ 2 ≤ 16 * P := by
    calc LL ^ 2 ≤ (4 * L ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hLL_pos.le hLL_le 2
      _ = 16 * (L ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 16 * P := by rw [hL14_sq]
  have hexp_small : P * (C₂ + LL) ≤ (4 * C₂ + 16) * L / LL := by
    have hmul : P * (C₂ + LL) * LL = P * (C₂ * LL + LL ^ 2) := by ring
    have hrhs : P * (C₂ * LL + LL ^ 2) ≤ (4 * C₂ + 16) * L := by
      have h1 : C₂ * LL ≤ 4 * C₂ * P := by
        calc C₂ * LL ≤ C₂ * (4 * L ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hLL_le hC₂_pos.le
          _ ≤ C₂ * (4 * P) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL14_le (by norm_num)) hC₂_pos.le
          _ = 4 * C₂ * P := by ring
      calc P * (C₂ * LL + LL ^ 2)
          ≤ P * (4 * C₂ * P + 16 * P) := by gcongr
        _ = (4 * C₂ + 16) * (P * P) := by ring
        _ = (4 * C₂ + 16) * L := by rw [Real.mul_self_sqrt (by linarith)]
    exact (le_div_iff₀ hLL_pos).mpr (hmul.trans_le hrhs)
  have hsmall_rpow : (2 * L / Real.log 2) ^ P ≤ (m : ℝ) ^ ((4 * C₂ + 16) / LL) := by
    have h2L_pos : 0 < 2 * L / Real.log 2 := by positivity
    have hlog_eq : Real.log (2 * L / Real.log 2) = C₂ + LL := by
      rw [show 2 * L / Real.log 2 = (2 / Real.log 2) * L by ring,
        Real.log_mul (by positivity) (by linarith : L ≠ 0)]
    rw [Real.rpow_def_of_pos h2L_pos, Real.rpow_def_of_pos hm_pos, hlog_eq, mul_comm (C₂ + LL) P,
      mul_comm (Real.log (m : ℝ)) ((4 * C₂ + 16) / LL),
      show (4 * C₂ + 16) / LL * Real.log (m : ℝ) = (4 * C₂ + 16) * L / LL by ring]
    exact Real.exp_le_exp.mpr hexp_small
  calc (m.divisors.card : ℝ)
      = (∏ p ∈ S_small, (m.factorization p + 1 : ℝ)) *
          (∏ p ∈ S_large, (m.factorization p + 1 : ℝ)) := hsplit
    _ ≤ (m : ℝ) ^ ((4 * C₂ + 16) / LL) * (m : ℝ) ^ δ :=
        mul_le_mul (hsmall_prod.trans hsmall_rpow) hlarge (by positivity) (by positivity)
    _ = (m : ℝ) ^ (c / LL) := by
        rw [← Real.rpow_add hm_pos, show (4 * C₂ + 16) / LL + δ = c / LL by dsimp [c, δ]; ring]

/-- **Wigert's divisor bound** (``): there exists an absolute constant $c > 0$ such
that $r_2(m) \le m^{c / \log\log m}$ for all $m \ge 3$. -/
theorem exists_sumTwoSquares_le_rpow_div_log_log :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m →
      (sumTwoSquares m : ℝ) ≤ (m : ℝ) ^ (c / Real.log (Real.log (m : ℝ))) := by
  obtain ⟨c₀, hc₀, hdiv⟩ := card_divisors_le_rpow_div_log_log
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨c₀ + Real.log 4, by positivity, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hL_gt1 : 1 < Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hm_ge3)
  have hLL_pos : 0 < Real.log (Real.log (m : ℝ)) := Real.log_pos hL_gt1
  have hLL_le_L : Real.log (Real.log (m : ℝ)) ≤ Real.log (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (m : ℝ))]
  have h4_le : (4 : ℝ) ≤ (m : ℝ) ^ (Real.log 4 / Real.log (Real.log (m : ℝ))) := by
    rw [Real.rpow_def_of_pos hm_pos]
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm, div_mul_eq_mul_div, le_div_iff₀ hLL_pos]
    exact mul_le_mul_of_nonneg_left hLL_le_L hlog4_pos.le
  have hr : (sumTwoSquares m : ℝ) ≤ 4 * (m.divisors.card : ℝ) := by
    exact_mod_cast sumTwoSquares_le_four_mul_divisors (by omega)
  calc (sumTwoSquares m : ℝ)
      ≤ 4 * (m.divisors.card : ℝ) := hr
    _ ≤ (m : ℝ) ^ (Real.log 4 / Real.log (Real.log (m : ℝ))) *
          (m : ℝ) ^ (c₀ / Real.log (Real.log (m : ℝ))) :=
        mul_le_mul h4_le (hdiv m hm) (by positivity) (by positivity)
    _ = (m : ℝ) ^ ((c₀ + Real.log 4) / Real.log (Real.log (m : ℝ))) := by
        rw [← Real.rpow_add hm_pos, add_div, add_comm]

/-! ### 3. Circle Lattice Sums, Gauss Circle Error, and Dirichlet Series -/

private lemma sum_sumTwoSquares_eq_card_normBallFinset {x : ℝ} (hx : 0 ≤ x) :
    ∑ m ∈ Finset.Icc 0 ⌊x⌋₊, sumTwoSquares m = (GaussianInt.normBallFinset x).card := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (s := GaussianInt.normBallFinset x)
    (t := Finset.Icc 0 ⌊x⌋₊) (f := fun z : GaussianInt ↦ z.norm.natAbs) (fun z hz ↦ by
      simp only [Finset.mem_coe, GaussianInt.mem_normBallFinset] at hz
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Nat.zero_le _, Nat.le_floor ?_⟩
      rwa [← Int.cast_natCast, Int.natAbs_of_nonneg z.norm_nonneg])]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (m : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hm).2
  rw [sumTwoSquares_eq_card_normShellFinset]
  congr 1
  ext z
  simp only [Finset.mem_filter, GaussianInt.mem_normBallFinset, GaussianInt.mem_normShellFinset]
  constructor
  · rintro ⟨_, hnat⟩
    rw [← hnat, Int.natAbs_of_nonneg z.norm_nonneg]
  · intro hnorm
    refine ⟨by rw [hnorm]; exact_mod_cast hm_le, ?_⟩
    rw [hnorm]
    simp

/-- Linear upper bound on the circle lattice-point count:
$\sum_{0 \le m \le x} r_2(m) \le 9 x$ for all $x \ge 1$. -/
theorem sum_sumTwoSquares_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ m ∈ Finset.Icc 0 ⌊x⌋₊, (sumTwoSquares m : ℝ) ≤ 9 * x := by
  have hx0 : 0 ≤ x := by linarith
  have hcard : ∑ m ∈ Finset.Icc 0 ⌊x⌋₊, (sumTwoSquares m : ℝ) =
      ((GaussianInt.normBallFinset x).card : ℝ) := by
    exact_mod_cast sum_sumTwoSquares_eq_card_normBallFinset hx0
  rw [hcard]
  exact GaussianInt.card_normBallFinset_le_nine_mul hx

private def gaussianUnitSquare (z : GaussianInt) : Set ℂ :=
  Set.Ico (z.re : ℝ) ((z.re : ℝ) + 1) ×ℂ Set.Ico (z.im : ℝ) ((z.im : ℝ) + 1)

private lemma mem_gaussianUnitSquare_iff {z : GaussianInt} {w : ℂ} :
    w ∈ gaussianUnitSquare z ↔
      (z.re : ℝ) ≤ w.re ∧ w.re < (z.re : ℝ) + 1 ∧
      (z.im : ℝ) ≤ w.im ∧ w.im < (z.im : ℝ) + 1 := by
  simp [gaussianUnitSquare, Complex.mem_reProdIm, Set.mem_Ico, and_assoc]

private lemma preimage_gaussianUnitSquare (z : GaussianInt) :
    gaussianUnitSquare z =
      Complex.measurableEquivRealProd ⁻¹'
        (Set.Ico (z.re : ℝ) ((z.re : ℝ) + 1) ×ˢ Set.Ico (z.im : ℝ) ((z.im : ℝ) + 1)) := by
  ext w
  simp [gaussianUnitSquare, Complex.mem_reProdIm, Complex.measurableEquivRealProd_apply]

private lemma measurableSet_gaussianUnitSquare (z : GaussianInt) :
    MeasurableSet (gaussianUnitSquare z) := by
  rw [preimage_gaussianUnitSquare]
  exact Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

private lemma volume_gaussianUnitSquare (z : GaussianInt) :
    volume (gaussianUnitSquare z) = 1 := by
  rw [preimage_gaussianUnitSquare,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  norm_num

private lemma gaussianUnitSquare_pairwiseDisjoint :
    Pairwise (fun z₁ z₂ : GaussianInt ↦
      Disjoint (gaussianUnitSquare z₁) (gaussianUnitSquare z₂)) := by
  intro z₁ z₂ hne
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_gaussianUnitSquare_iff] at hw₁ hw₂
  have hre : z₁.re = z₂.re := by
    rw [← Int.floor_eq_iff.mpr ⟨hw₁.1, hw₁.2.1⟩, ← Int.floor_eq_iff.mpr ⟨hw₂.1, hw₂.2.1⟩]
  have him : z₁.im = z₂.im := by
    rw [← Int.floor_eq_iff.mpr ⟨hw₁.2.2.1, hw₁.2.2.2⟩,
      ← Int.floor_eq_iff.mpr ⟨hw₂.2.2.1, hw₂.2.2.2⟩]
  exact hne (by ext <;> assumption)

private lemma norm_sub_le_sqrt_two_of_mem_gaussianUnitSquare {z : GaussianInt} {w : ℂ}
    (hw : w ∈ gaussianUnitSquare z) : ‖w - (z : ℂ)‖ ≤ Real.sqrt 2 := by
  rw [mem_gaussianUnitSquare_iff] at hw
  have hre_sq : (w.re - (z.re : ℝ)) ^ 2 ≤ 1 := by
    have : 0 ≤ w.re - (z.re : ℝ) := by linarith
    have : w.re - (z.re : ℝ) ≤ 1 := by linarith
    nlinarith
  have him_sq : (w.im - (z.im : ℝ)) ^ 2 ≤ 1 := by
    have : 0 ≤ w.im - (z.im : ℝ) := by linarith
    have : w.im - (z.im : ℝ) ≤ 1 := by linarith
    nlinarith
  have hsq : ‖w - (z : ℂ)‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.sq_sqrt zero_le_two]
    simp only [Complex.sub_re, Complex.sub_im, ← GaussianInt.intCast_re,
      ← GaussianInt.intCast_im]
    linarith [sq (w.re - (z.re : ℝ)), sq (w.im - (z.im : ℝ))]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)

/-- **Gauss circle theorem**:
$\sum_{0 \le m \le X} r_2(m) = \pi X + O(\sqrt{X} + 1)$ uniformly for $X \ge 0$. -/
theorem exists_abs_sum_sumTwoSquares_sub_pi_mul_le :
    ∃ C > 0, ∀ X : ℝ, 0 ≤ X →
      |∑ m ∈ Finset.Icc 0 ⌊X⌋₊, (sumTwoSquares m : ℝ) - Real.pi * X| ≤
        C * (Real.sqrt X + 1) := by
  refine ⟨16, by norm_num, fun X hX ↦ ?_⟩
  have hcard_eq : ∑ m ∈ Finset.Icc 0 ⌊X⌋₊, (sumTwoSquares m : ℝ) =
      ((GaussianInt.normBallFinset X).card : ℝ) := by
    exact_mod_cast sum_sumTwoSquares_eq_card_normBallFinset hX
  rw [hcard_eq]
  set B := GaussianInt.normBallFinset X
  set R := Real.sqrt X
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg X
  have hR_sq : R ^ 2 = X := Real.sq_sqrt hX
  have hvol_union : volume (⋃ z ∈ B, gaussianUnitSquare z) = (B.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset (fun _ _ _ _ h ↦ gaussianUnitSquare_pairwiseDisjoint h)
      (fun z _ ↦ measurableSet_gaussianUnitSquare z)]
    simp [volume_gaussianUnitSquare]
  have hsub_upper : (⋃ z ∈ B, gaussianUnitSquare z) ⊆
      Metric.closedBall (0 : ℂ) (R + Real.sqrt 2) := by
    intro w hw
    rw [Set.mem_iUnion₂] at hw
    obtain ⟨z, hz, hwz⟩ := hw
    have hz_norm : ‖(z : ℂ)‖ ≤ R := by
      have hz' : (z.norm : ℝ) ≤ X := GaussianInt.mem_normBallFinset.mp hz
      rw [GaussianInt.norm_eq_norm_sq] at hz'
      exact le_of_sq_le_sq (hz'.trans_eq hR_sq.symm) hR_nn
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ = ‖(z : ℂ) + (w - (z : ℂ))‖ := by ring_nf
      _ ≤ ‖(z : ℂ)‖ + ‖w - (z : ℂ)‖ := norm_add_le _ _
      _ ≤ R + Real.sqrt 2 := add_le_add hz_norm (norm_sub_le_sqrt_two_of_mem_gaussianUnitSquare hwz)
  have hvol_upper : (B.card : ℝ) ≤ Real.pi * (R + Real.sqrt 2) ^ 2 := by
    have hv := measure_mono (μ := volume) hsub_upper
    rw [hvol_union, Complex.volume_closedBall] at hv
    have hnn : 0 ≤ R + Real.sqrt 2 := by positivity
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_pow hnn, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv
    linarith
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hupper : (B.card : ℝ) - Real.pi * X ≤ 16 * (R + 1) := by
    rw [← hR_sq]
    calc (B.card : ℝ) - Real.pi * R ^ 2
        ≤ Real.pi * (R + Real.sqrt 2) ^ 2 - Real.pi * R ^ 2 := by linarith [hvol_upper]
      _ = Real.pi * (2 * Real.sqrt 2 * R + 2) := by
          rw [add_sq, Real.sq_sqrt zero_le_two]; ring
      _ ≤ 4 * (2 * 2 * R + 2) := by gcongr
      _ ≤ 16 * (R + 1) := by linarith
  have hlower : Real.pi * X - (B.card : ℝ) ≤ 16 * (R + 1) := by
    by_cases hR2 : R ≤ Real.sqrt 2
    · have hX2 : X ≤ 2 := by
        rw [← hR_sq]
        exact (pow_le_pow_left₀ hR_nn hR2 2).trans_eq (Real.sq_sqrt zero_le_two)
      have hcard_nn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
      nlinarith
    · push Not at hR2
      have hsub_lower : Metric.closedBall (0 : ℂ) (R - Real.sqrt 2) ⊆
          ⋃ z ∈ B, gaussianUnitSquare z := by
        intro w hw
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        let z : GaussianInt := ⟨⌊w.re⌋, ⌊w.im⌋⟩
        have hwz : w ∈ gaussianUnitSquare z := by
          rw [mem_gaussianUnitSquare_iff]
          exact ⟨Int.floor_le w.re, Int.lt_floor_add_one w.re,
            Int.floor_le w.im, Int.lt_floor_add_one w.im⟩
        have hz_norm : ‖(z : ℂ)‖ ≤ R := by
          calc ‖(z : ℂ)‖ = ‖w - (w - (z : ℂ))‖ := by ring_nf
            _ ≤ ‖w‖ + ‖w - (z : ℂ)‖ := norm_sub_le _ _
            _ ≤ (R - Real.sqrt 2) + Real.sqrt 2 :=
                add_le_add hw (norm_sub_le_sqrt_two_of_mem_gaussianUnitSquare hwz)
            _ = R := by ring
        have hzB : z ∈ B := by
          rw [GaussianInt.mem_normBallFinset, GaussianInt.norm_eq_norm_sq, ← hR_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) hz_norm 2
        exact Set.mem_iUnion₂.mpr ⟨z, hzB, hwz⟩
      have hv := measure_mono (μ := volume) hsub_lower
      rw [hvol_union, Complex.volume_closedBall] at hv
      have hnn : 0 ≤ R - Real.sqrt 2 := by linarith
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_pow hnn, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hv
      rw [← hR_sq]
      calc Real.pi * R ^ 2 - (B.card : ℝ)
          ≤ Real.pi * R ^ 2 - Real.pi * (R - Real.sqrt 2) ^ 2 := by linarith [hv]
        _ = Real.pi * (2 * Real.sqrt 2 * R - 2) := by
            rw [sub_sq, Real.sq_sqrt zero_le_two]; ring
        _ ≤ Real.pi * (2 * Real.sqrt 2 * R) := by linarith [Real.pi_pos]
        _ ≤ 4 * (2 * 2 * R) := by gcongr
        _ ≤ 16 * (R + 1) := by linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma dyadic_sum_sumTwoSquares_div_rpow_le {σ : ℝ} (hσ : 1 < σ) (j : ℕ) :
    ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (sumTwoSquares m : ℝ) / (m : ℝ) ^ σ ≤ 18 * ((2 : ℝ) ^ (1 - σ)) ^ j := by
  have h2j_pos : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
  have h2j1_ge1 : (1 : ℝ) ≤ (2 ^ (j + 1) : ℕ) := by
    exact_mod_cast Nat.one_le_pow (j + 1) 2 (by norm_num)
  calc ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares m : ℝ) / (m : ℝ) ^ σ
      ≤ ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          (sumTwoSquares m : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ σ := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos h2j_pos σ) ?_
        exact Real.rpow_le_rpow h2j_pos.le (Nat.cast_le.mpr hm.1) (by linarith)
    _ = (∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares m : ℝ)) /
          ((2 ^ j : ℕ) : ℝ) ^ σ := (Finset.sum_div _ _ _).symm
    _ ≤ (∑ m ∈ Finset.Icc 0 ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊, (sumTwoSquares m : ℝ)) /
          ((2 ^ j : ℕ) : ℝ) ^ σ := by
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg h2j_pos.le σ)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
        intro m hm
        rw [Finset.mem_Ico] at hm
        rw [Finset.mem_Icc, Nat.floor_natCast]
        exact ⟨Nat.zero_le _, hm.2.le⟩
    _ ≤ (9 * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ σ := by
        gcongr
        exact sum_sumTwoSquares_le h2j1_ge1
    _ = 18 * ((2 : ℝ) ^ (1 - σ)) ^ j := by
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        rw [show (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) from (Real.rpow_natCast 2 j).symm,
          ← Real.rpow_mul zero_le_two,
          show ((2 : ℝ) ^ (1 - σ)) ^ j = (2 : ℝ) ^ ((1 - σ) * (j : ℝ)) by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - σ)) j, ← Real.rpow_mul zero_le_two],
          div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
          show (9 : ℝ) * ((2 : ℝ) ^ (j : ℝ) * 2) * (2 : ℝ) ^ (-((j : ℝ) * σ)) =
            18 * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-((j : ℝ) * σ))) by ring,
          ← Real.rpow_add zero_lt_two]
        congr 2
        ring

private lemma sum_Ico_one_two_pow_eq_sum_dyadic (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Ico 1 (2 ^ N), f m =
      ∑ j ∈ Finset.range N, ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f m := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hdisj : Disjoint (Finset.Ico 1 (2 ^ N)) (Finset.Ico (2 ^ N) (2 ^ (N + 1))) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        rw [Finset.mem_Ico] at h1 h2; omega
    have hunion : Finset.Ico 1 (2 ^ N) ∪ Finset.Ico (2 ^ N) (2 ^ (N + 1)) =
        Finset.Ico 1 (2 ^ (N + 1)) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_Ico]
      have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
      have h2 : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
      omega
    rw [Finset.sum_range_succ, ← ih, ← Finset.sum_union hdisj, hunion]

private lemma sum_range_sumTwoSquares_div_rpow_le {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    ∑ m ∈ Finset.range N, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ σ ≤
      18 / (1 - (2 : ℝ) ^ (1 - σ)) := by
  have hr_lt : (2 : ℝ) ^ (1 - σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr_nn : 0 ≤ (2 : ℝ) ^ (1 - σ) := by positivity
  have hgeom := summable_geometric_of_lt_one hr_nn hr_lt
  have hshift : ∑ m ∈ Finset.range N, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ σ =
      ∑ k ∈ Finset.Ico 1 (N + 1), (sumTwoSquares k : ℝ) / (k : ℝ) ^ σ := by
    refine Finset.sum_nbij' (fun m ↦ m + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro m _; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro _ _; rfl
  have hsub : Finset.Ico 1 (N + 1) ⊆ Finset.Ico 1 (2 ^ (N + 1)) := by
    intro k hk; rw [Finset.mem_Ico] at hk ⊢
    exact ⟨hk.1, hk.2.trans_le (Nat.lt_two_pow_self.le)⟩
  calc ∑ m ∈ Finset.range N, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ σ
      = ∑ k ∈ Finset.Ico 1 (N + 1), (sumTwoSquares k : ℝ) / (k : ℝ) ^ σ := hshift
    _ ≤ ∑ k ∈ Finset.Ico 1 (2 ^ (N + 1)), (sumTwoSquares k : ℝ) / (k : ℝ) ^ σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ∑ j ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares k : ℝ) / (k : ℝ) ^ σ :=
        sum_Ico_one_two_pow_eq_sum_dyadic _ (N + 1)
    _ ≤ ∑ j ∈ Finset.range (N + 1), 18 * ((2 : ℝ) ^ (1 - σ)) ^ j :=
        Finset.sum_le_sum fun j _ ↦ dyadic_sum_sumTwoSquares_div_rpow_le hσ j
    _ ≤ ∑' j : ℕ, 18 * ((2 : ℝ) ^ (1 - σ)) ^ j :=
        (hgeom.mul_left 18).sum_le_tsum _ (fun _ _ ↦ by positivity)
    _ = 18 / (1 - (2 : ℝ) ^ (1 - σ)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, div_eq_mul_inv]

/-- Summability of the Dirichlet series $\sum_{m=1}^\infty r_2(m) m^{-\sigma}$ for $\sigma > 1$. -/
theorem summable_sumTwoSquares_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun m : ℕ ↦ (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ σ :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_sumTwoSquares_div_rpow_le hσ)

/-- Uniform bound $\sum_{m=1}^\infty r_2(m) m^{-\sigma} \le C (\sigma - 1)^{-1}$ for
$1 < \sigma \le 2$. -/
theorem exists_sum_sumTwoSquares_div_rpow_le_inv_sub :
    ∃ C > 0, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Summable (fun m : ℕ ↦ (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ σ) ∧
      ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ σ ≤ C / (σ - 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨36 / Real.log 2, by positivity, fun σ hσ1 hσ2 ↦ ?_⟩
  refine ⟨summable_sumTwoSquares_div_rpow hσ1, ?_⟩
  have htsum_le : ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ σ ≤
      18 / (1 - (2 : ℝ) ^ (1 - σ)) :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
      (sum_range_sumTwoSquares_div_rpow_le hσ1)
  let u : ℝ := (σ - 1) * Real.log 2
  have hu_pos : 0 < u := mul_pos (sub_pos.mpr hσ1) hlog2_pos
  have hu_le1 : u ≤ 1 := by
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hexp_ge : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2pow_eq : (2 : ℝ) ^ (1 - σ) = (Real.exp u)⁻¹ := by
    rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]
    congr 1
    dsimp [u]
    ring
  have hden_ge : u / 2 ≤ 1 - (2 : ℝ) ^ (1 - σ) := by
    rw [h2pow_eq]
    have h1u : 0 < 1 + u := by linarith
    have hinv : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := by
      rw [inv_le_inv₀ (Real.exp_pos u) h1u]
      exact hexp_ge
    have hsub_eq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [h1u.ne']; ring
    have hfrac : u / 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [hsub_eq]
      exact div_le_div_of_nonneg_left hu_pos.le h1u (by linarith)
    linarith
  have hden_pos : 0 < u / 2 := by positivity
  calc ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ σ
      ≤ 18 / (1 - (2 : ℝ) ^ (1 - σ)) := htsum_le
    _ ≤ 18 / (u / 2) := div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge
    _ = (36 / Real.log 2) / (σ - 1) := by
        dsimp [u]
        field_simp [hlog2_pos.ne', (sub_pos.mpr hσ1).ne']
        ring

/-! ### 4. Logarithmic First Moment (``) and Second Moment (``) -/

/-- Logarithmic bound on the harmonic first moment (``):
$\sum_{1 \le m \le M} r_2(m) / m \le C (1 + \log M)$ for all $M \ge 1$. -/
theorem exists_sum_sumTwoSquares_div_le_log :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Finset.Icc 1 M, (sumTwoSquares m : ℝ) / (m : ℝ) ≤ C * (1 + Real.log (M : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨18 / Real.log 2, by positivity, fun M hM ↦ ?_⟩
  let K : ℕ := Nat.log 2 M
  have hpow_le : 2 ^ K ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : M < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hsub : Finset.Icc 1 M ⊆ Finset.Ico 1 (2 ^ (K + 1)) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_Ico]
    exact ⟨hm.1, hm.2.trans_lt hlt_pow⟩
  have hblock : ∀ j : ℕ, ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (sumTwoSquares m : ℝ) / (m : ℝ) ≤ 18 := fun j ↦ by
    have h2j_pos : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
    have h2j1_ge1 : (1 : ℝ) ≤ (2 ^ (j + 1) : ℕ) := by
      exact_mod_cast Nat.one_le_pow (j + 1) 2 (by norm_num)
    calc ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares m : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            (sumTwoSquares m : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2j_pos (Nat.cast_le.mpr hm.1)
      _ = (∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares m : ℝ)) /
            ((2 ^ j : ℕ) : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ m ∈ Finset.Icc 0 ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊, (sumTwoSquares m : ℝ)) /
            ((2 ^ j : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ h2j_pos.le
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
          intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc, Nat.floor_natCast]
          exact ⟨Nat.zero_le _, hm.2.le⟩
      _ ≤ (9 * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) := by
          gcongr; exact sum_sumTwoSquares_le h2j1_ge1
      _ = 18 := by
          rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          field_simp
          ring
  have hK_log : (K : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ K : ℕ))
      (by exact_mod_cast hpow_le : ((2 ^ K : ℕ) : ℝ) ≤ (M : ℝ))
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hK1_le : (K : ℝ) + 1 ≤ (1 + Real.log (M : ℝ)) / Real.log 2 := by
    have h1 : 1 ≤ 1 / Real.log 2 := (one_le_div hlog2_pos).mpr (by linarith [Real.log_two_lt_d9])
    calc (K : ℝ) + 1 ≤ Real.log (M : ℝ) / Real.log 2 + 1 / Real.log 2 := add_le_add hK_log h1
      _ = (1 + Real.log (M : ℝ)) / Real.log 2 := by ring
  calc ∑ m ∈ Finset.Icc 1 M, (sumTwoSquares m : ℝ) / (m : ℝ)
      ≤ ∑ m ∈ Finset.Ico 1 (2 ^ (K + 1)), (sumTwoSquares m : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ∑ j ∈ Finset.range (K + 1),
          ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (sumTwoSquares m : ℝ) / (m : ℝ) :=
        sum_Ico_one_two_pow_eq_sum_dyadic _ (K + 1)
    _ ≤ ∑ _j ∈ Finset.range (K + 1), (18 : ℝ) := Finset.sum_le_sum fun j _ ↦ hblock j
    _ = 18 * ((K : ℝ) + 1) := by simp [Nat.cast_add, Nat.cast_one, mul_comm]
    _ ≤ 18 * ((1 + Real.log (M : ℝ)) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hK1_le (by norm_num)
    _ = (18 / Real.log 2) * (1 + Real.log (M : ℝ)) := by ring

private lemma sum_range_succ_mul_sub_eq (e : ℕ) :
    6 * ∑ i ∈ Finset.range (e + 1), (i + 1) * (e - i + 1) = (e + 1) * (e + 2) * (e + 3) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hshift : ∑ i ∈ Finset.range (e + 1), (i + 1) * (e + 1 - i + 1) =
        ∑ i ∈ Finset.range (e + 1), ((i + 1) * (e - i + 1) + (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [show e + 1 - i + 1 = (e - i + 1) + 1 by omega]
      ring
    have htri : 2 * ∑ i ∈ Finset.range (e + 1), (i + 1) = (e + 1) * (e + 2) := by
      clear ih hshift
      induction e with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, mul_add, ihk]
        ring
    rw [hshift, Finset.sum_add_distrib]
    linarith

private lemma sum_divisorsAntidiagonal_mul_eq (n : ℕ) (f g : ℕ → ℤ) :
    ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 = ∑ d ∈ n.divisors, f d * g (n / d) := by
  symm
  refine Finset.sum_nbij' (fun d ↦ (d, n / d)) (fun x ↦ x.1) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨Nat.mul_div_cancel' hd.1, hd.2⟩
  · intro x hx
    exact Nat.fst_mem_divisors_of_mem_antidiagonal hx
  · intro _ _
    rfl
  · intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx1 : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦ hx.2 (by rw [← hx.1, h0, zero_mul])
    exact Prod.ext rfl (Nat.div_eq_of_eq_mul_right hx1 hx.1.symm)
  · intro _ _
    rfl

private lemma sumTwoSquaresReduced_sq_le_conv (n : ℕ) :
    sumTwoSquaresReduced n ^ 2 ≤ (sumTwoSquaresReduced * sumTwoSquaresReduced) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [sumTwoSquaresReduced]
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn0) with rfl | hn2
    · simp [sumTwoSquaresReduced_isMultiplicative.map_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      set e := n.factorization p
      set m := ordCompl[p] n
      have he : 0 < e := hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
      have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
      have hm_pos : 1 ≤ m := Nat.ordCompl_pos p hn0
      have hn_eq : n = p ^ e * m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      have hm_lt : m < n := by
        rw [hn_eq]; exact lt_mul_of_one_lt_left hm_pos (Nat.one_lt_pow he.ne' hp.one_lt)
      have hcop : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hconv_mult :=
        sumTwoSquaresReduced_isMultiplicative.mul sumTwoSquaresReduced_isMultiplicative
      have hpp : sumTwoSquaresReduced (p ^ e) ^ 2 ≤
          (sumTwoSquaresReduced * sumTwoSquaresReduced) (p ^ e) := by
        rw [ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal_mul_eq]
        have hterm : ∑ i ∈ (p ^ e).divisors,
            sumTwoSquaresReduced i * sumTwoSquaresReduced (p ^ e / i) =
            ∑ i ∈ Finset.range (e + 1),
              sumTwoSquaresReduced (p ^ i) * sumTwoSquaresReduced (p ^ (e - i)) := by
          rw [Nat.sum_divisors_prime_pow hp]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          congr 2
          exact Nat.pow_div (by omega) hp.pos
        rw [hterm, sumTwoSquaresReduced_prime_pow hp e]
        split_ifs with h2 h1 hev
        · simp_rw [sumTwoSquaresReduced_prime_pow hp]
          simp only [h2, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          omega
        · have hterm1 : ∑ i ∈ Finset.range (e + 1),
              sumTwoSquaresReduced (p ^ i) * sumTwoSquaresReduced (p ^ (e - i)) =
              ((∑ i ∈ Finset.range (e + 1), (i + 1) * (e - i + 1) : ℕ) : ℤ) := by
            push_cast
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sumTwoSquaresReduced_prime_pow hp i, sumTwoSquaresReduced_prime_pow hp (e - i)]
            simp only [h2, ↓reduceIte, h1]
          rw [hterm1]
          have h6 := sum_range_succ_mul_sub_eq e
          have h6_ineq : 6 * (e + 1) ^ 2 ≤ (e + 1) * (e + 2) * (e + 3) := by
            have hsq : e ≤ e * e := Nat.le_mul_self e
            nlinarith
          have hle : (e + 1) ^ 2 ≤ ∑ i ∈ Finset.range (e + 1), (i + 1) * (e - i + 1) := by
            omega
          exact_mod_cast hle
        · have h0_mem : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (Nat.succ_pos e)
          have hterm0 : sumTwoSquaresReduced (p ^ 0) * sumTwoSquaresReduced (p ^ (e - 0)) = 1 := by
            simp only [pow_zero, Nat.sub_zero, sumTwoSquaresReduced_isMultiplicative.map_one,
              one_mul, sumTwoSquaresReduced_prime_pow hp e, h2, ↓reduceIte, h1, hev]
          have hle := Finset.single_le_sum (f := fun i ↦
              sumTwoSquaresReduced (p ^ i) * sumTwoSquaresReduced (p ^ (e - i)))
            (fun _ _ ↦ mul_nonneg (sumTwoSquaresReduced_nonneg _) (sumTwoSquaresReduced_nonneg _))
            h0_mem
          linarith
        · rw [sq, zero_mul]
          exact Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (sumTwoSquaresReduced_nonneg _) (sumTwoSquaresReduced_nonneg _)
      rw [hn_eq, sumTwoSquaresReduced_isMultiplicative.map_mul_of_coprime hcop,
        hconv_mult.map_mul_of_coprime hcop, mul_pow]
      exact mul_le_mul hpp (ih m hm_lt) (sq_nonneg _) ((sq_nonneg _).trans hpp)

private lemma sum_Icc_divisors_eq (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d (n / d) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), g a b := by
  rw [← Finset.sum_sigma (f := fun p : Σ _n : ℕ, ℕ ↦ g p.2 (p.1 / p.2)),
    ← Finset.sum_sigma (f := fun q : Σ _a : ℕ, ℕ ↦ g q.1 q.2)]
  refine Finset.sum_nbij' (fun p : Σ _n : ℕ, ℕ ↦ (⟨p.2, p.1 / p.2⟩ : Σ _a : ℕ, ℕ))
    (fun q : Σ _a : ℕ, ℕ ↦ (⟨q.1 * q.2, q.1⟩ : Σ _n : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    rcases Nat.mem_divisors.mp hd with ⟨hdn, _⟩
    have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hd_le : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdn
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le.trans hnN⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hnN⟩⟩
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨ha, hb⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbN⟩
    have hmul_pos : 1 ≤ q.1 * q.2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmul_le : q.1 * q.2 ≤ N :=
      (Nat.mul_le_mul_left q.1 hbN).trans (Nat.mul_div_le N q.1)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, Nat.ne_of_gt hmul_pos⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hd⟩
    exact Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1) (heq_of_eq rfl)
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨ha, _⟩
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 (Finset.mem_Icc.mp ha).1))
  · intro _ _; rfl

/-- Second moment upper bound (``):
$\sum_{1 \le m \le N} r_2(m)^2 \le C\,N\,(1 + \log N)$ for all $N \ge 1$. -/
theorem exists_sum_sumTwoSquares_sq_le :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) ^ 2 ≤ C * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  obtain ⟨C₁, hC₁, hlog⟩ := exists_sum_sumTwoSquares_div_le_log
  refine ⟨9 * C₁, by positivity, fun N hN ↦ ?_⟩
  have ha_sq : ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) ^ 2 ≤
      16 * ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors,
        (sumTwoSquaresReduced d : ℝ) * (sumTwoSquaresReduced (m / d) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_eq : (sumTwoSquares m : ℝ) ^ 2 = 16 * (sumTwoSquaresReduced m : ℝ) ^ 2 := by
      have h4 : (sumTwoSquares m : ℝ) = 4 * (sumTwoSquaresReduced m : ℝ) := by
        exact_mod_cast (four_mul_sumTwoSquaresReduced_eq hm1).symm
      rw [h4]; ring
    have hconvZ := sumTwoSquaresReduced_sq_le_conv m
    rw [ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal_mul_eq] at hconvZ
    have hconv : (sumTwoSquaresReduced m : ℝ) ^ 2 ≤
        ∑ d ∈ m.divisors, (sumTwoSquaresReduced d : ℝ) * (sumTwoSquaresReduced (m / d) : ℝ) := by
      exact_mod_cast hconvZ
    rw [hm_eq]
    exact mul_le_mul_of_nonneg_left hconv (by norm_num)
  rw [sum_Icc_divisors_eq N (fun a b ↦ (sumTwoSquaresReduced a : ℝ) *
    (sumTwoSquaresReduced b : ℝ))] at ha_sq
  have hinner : ∀ a ∈ Finset.Icc 1 N,
      ∑ b ∈ Finset.Icc 1 (N / a), (sumTwoSquaresReduced b : ℝ) ≤
        (9 / 4 : ℝ) * ((N : ℝ) / (a : ℝ)) := fun a ha ↦ by
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
    rcases eq_or_lt_of_le (Nat.zero_le (N / a)) with hq0 | hq1
    · rw [← hq0, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]
      positivity
    · have hsub : Finset.Icc 1 (N / a) ⊆ Finset.Icc 0 ⌊((N / a : ℕ) : ℝ)⌋₊ := fun b hb ↦ by
        rw [Finset.mem_Icc] at hb ⊢
        rw [Nat.floor_natCast]
        exact ⟨Nat.zero_le _, hb.2⟩
      have hle : ∑ b ∈ Finset.Icc 1 (N / a), (sumTwoSquares b : ℝ) ≤
          ∑ b ∈ Finset.Icc 0 ⌊((N / a : ℕ) : ℝ)⌋₊, (sumTwoSquares b : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)
      have hsum_r2 : ∑ b ∈ Finset.Icc 1 (N / a), (sumTwoSquares b : ℝ) ≤
          9 * ((N / a : ℕ) : ℝ) :=
        hle.trans (sum_sumTwoSquares_le (by exact_mod_cast hq1))
      have hdiv_le : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self N a
      have hrewrite : ∑ b ∈ Finset.Icc 1 (N / a), (sumTwoSquaresReduced b : ℝ) =
          (1 / 4 : ℝ) * ∑ b ∈ Finset.Icc 1 (N / a), (sumTwoSquares b : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have h4 : (sumTwoSquares b : ℝ) = 4 * (sumTwoSquaresReduced b : ℝ) := by
          exact_mod_cast (four_mul_sumTwoSquaresReduced_eq hb1).symm
        linarith
      rw [hrewrite]
      have h9 : (9 : ℝ) * ((N / a : ℕ) : ℝ) ≤ 9 * ((N : ℝ) / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
      linarith [hsum_r2, h9]
  calc ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) ^ 2
      ≤ 16 * ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
          (sumTwoSquaresReduced a : ℝ) * (sumTwoSquaresReduced b : ℝ) := ha_sq
    _ = 16 * ∑ a ∈ Finset.Icc 1 N, (sumTwoSquaresReduced a : ℝ) *
          ∑ b ∈ Finset.Icc 1 (N / a), (sumTwoSquaresReduced b : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ 16 * ∑ a ∈ Finset.Icc 1 N, (sumTwoSquaresReduced a : ℝ) *
          ((9 / 4 : ℝ) * ((N : ℝ) / (a : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha ↦ ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hinner a ha)
          (by exact_mod_cast sumTwoSquaresReduced_nonneg a)
    _ = 9 * (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (sumTwoSquares a : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have h4 : (sumTwoSquares a : ℝ) = 4 * (sumTwoSquaresReduced a : ℝ) := by
          exact_mod_cast (four_mul_sumTwoSquaresReduced_eq ha1).symm
        rw [h4]; ring
    _ ≤ 9 * (N : ℝ) * (C₁ * (1 + Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hlog N hN) (by positivity)
    _ = (9 * C₁) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring

end Papers.arxiv_2110_10796

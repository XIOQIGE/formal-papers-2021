module

/- Source paper attribution (adapted work):
Title: $L^p$ maximal estimates for quadratic Weyl sums
Authors: Roger Baker
Source: arXiv:2103.05555 (v1), https://arxiv.org/abs/2103.05555
Copyright: Copyright (c) 2021 Roger Baker
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Asymptotic Partial Sums of Euler's Totient Function Over Odd Integers

This module formalizes the odd-modulus totient and Möbius summation estimates used in the
lower-bound construction for $L^p$ maximal moments of quadratic Weyl sums (`arXiv:2103.05555v1`):

1. **Odd-integer Möbius reciprocal-square series**: proves
   `Papers.arxiv_2103_05555.hasSum_odd_moebius_div_sq` and
   `Papers.arxiv_2103_05555.tsum_odd_moebius_div_sq`,
   $\sum_{k=0}^\infty \mu(2k+1) / (2k+1)^2 = 8 / \pi^2$.
2. **Unweighted odd-totient partial sums**: proves
`Papers.arxiv_2103_05555.sum_odd_totient_sub_le`
   (and the existential wrapper `Papers.arxiv_2103_05555.exists_sum_odd_totient_sub_le`), showing
   $\left|\sum_{y \le Y,\ y\ \text{odd}} \varphi(y) - \frac{2}{\pi^2} Y^2\right| \le 4 Y \log Y$
   for all real $Y \ge 2$.
3. **Dyadic weighted odd-totient lower bounds**: proves
   `Papers.arxiv_2103_05555.sum_odd_totient_div_rpow_ge_of_le` (for $Y \ge 4096$) and
   `Papers.arxiv_2103_05555.sum_odd_totient_div_rpow_ge`, giving
   $\sum_{Y/2 < y \le Y,\ y\ \text{odd}} \varphi(y) / y^\alpha \gg_\alpha Y^{2 - \alpha}$
   for every $\alpha \in \mathbb{R}$.
4. **Logarithmic reciprocal-square odd-totient lower bound**: proves
   `Papers.arxiv_2103_05555.sum_odd_totient_div_sq_ge_of_le` (for $Y \ge 2^{26}$) and
   `Papers.arxiv_2103_05555.sum_odd_totient_div_sq_ge`, giving
   $\sum_{y \le Y,\ y\ \text{odd}} \varphi(y) / y^2 \gg \log Y$.

## Main declarations

- `Papers.arxiv_2103_05555.hasSum_odd_moebius_div_sq`,
  `Papers.arxiv_2103_05555.tsum_odd_moebius_div_sq`
- `Papers.arxiv_2103_05555.sum_odd_totient_sub_le`,
  `Papers.arxiv_2103_05555.exists_sum_odd_totient_sub_le`
- `Papers.arxiv_2103_05555.sum_odd_totient_div_rpow_ge_of_le`,
  `Papers.arxiv_2103_05555.sum_odd_totient_div_rpow_ge`
- `Papers.arxiv_2103_05555.sum_odd_totient_div_sq_ge_of_le`,
  `Papers.arxiv_2103_05555.sum_odd_totient_div_sq_ge`

## Source correspondence

- `main.tex` (`arXiv:2103.05555v1`, Section 2):
  - Lemma 6 (`main.tex:295-302`, odd Möbius identity):
    `Papers.arxiv_2103_05555.hasSum_odd_moebius_div_sq`,
    `Papers.arxiv_2103_05555.tsum_odd_moebius_div_sq`.
  - Lemma 6(i) (`main.tex:261-265`): `Papers.arxiv_2103_05555.sum_odd_totient_sub_le`,
    `Papers.arxiv_2103_05555.exists_sum_odd_totient_sub_le`.
  - Lemma 6(ii) (`main.tex:266-271`): `Papers.arxiv_2103_05555.sum_odd_totient_div_rpow_ge_of_le`,
    `Papers.arxiv_2103_05555.sum_odd_totient_div_rpow_ge`.
  - Lemma 6(iii) (`main.tex:272-276`): `Papers.arxiv_2103_05555.sum_odd_totient_div_sq_ge_of_le`,
    `Papers.arxiv_2103_05555.sum_odd_totient_div_sq_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_05555

open scoped ArithmeticFunction.Moebius

/-! ### Odd-index Möbius reciprocal-square series -/

private lemma summable_odd_moebius_div_sq :
    Summable (fun k : ℕ ↦ (μ (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
  ArithmeticFunction.summable_moebius_div_sq.comp_injective fun _ _ h ↦ by omega

private lemma summable_norm_odd_moebius_div_sq :
    Summable (fun k : ℕ ↦ ‖(μ (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2‖) :=
  ArithmeticFunction.summable_norm_moebius_div_sq.comp_injective fun _ _ h ↦ by omega

/-- The odd-index subseries of the Möbius Dirichlet series at $s = 2$ evaluates to
$\sum_{k=0}^\infty \mu(2k + 1) / (2k + 1)^2 = 8 / \pi^2$. -/
theorem tsum_odd_moebius_div_sq :
    ∑' k : ℕ, (ArithmeticFunction.moebius (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
      8 / Real.pi ^ 2 := by
  let f : ℕ → ℝ := fun n ↦ (μ n : ℝ) / (n : ℝ) ^ 2
  have heven_sum : Summable (fun k : ℕ ↦ f (2 * k)) :=
    ArithmeticFunction.summable_moebius_div_sq.comp_injective fun _ _ h ↦ by omega
  have hodd_sum : Summable (fun k : ℕ ↦ f (2 * k + 1)) := summable_odd_moebius_div_sq
  have heven_zero : ∀ j : ℕ, f (2 * (2 * j)) = 0 := by
    intro j
    have hnsq : ¬ Squarefree (2 * (2 * j)) := by
      intro hsq
      have hunit : IsUnit (2 : ℕ) := hsq 2 ⟨j, by ring⟩
      exact absurd (Nat.isUnit_iff.mp hunit) (by decide)
    simp [f, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  have htwo_mul_odd : ∀ j : ℕ, f (2 * (2 * j + 1)) = -(1 / 4 : ℝ) * f (2 * j + 1) := by
    intro j
    have hcop : Nat.Coprime 2 (2 * j + 1) := Nat.coprime_two_left.mpr ⟨j, rfl⟩
    have hmu : μ (2 * (2 * j + 1)) = -μ (2 * j + 1) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      ring
    dsimp [f]
    have hcast : ((2 * (2 * j + 1) : ℕ) : ℝ) ^ 2 = 4 * ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      ring
    rw [hmu, Int.cast_neg, hcast]
    ring
  have hsum_even_even : Summable (fun j : ℕ ↦ f (2 * (2 * j))) :=
    heven_sum.comp_injective fun _ _ h ↦ by omega
  have hsum_even_odd : Summable (fun j : ℕ ↦ f (2 * (2 * j + 1))) :=
    heven_sum.comp_injective fun _ _ h ↦ by omega
  have heven_split : ∑' k : ℕ, f (2 * k) =
      (∑' j : ℕ, f (2 * (2 * j))) + ∑' j : ℕ, f (2 * (2 * j + 1)) :=
    (tsum_even_add_odd hsum_even_even hsum_even_odd).symm
  have heven_val : ∑' k : ℕ, f (2 * k) = -(1 / 4 : ℝ) * ∑' k : ℕ, f (2 * k + 1) := by
    rw [heven_split, tsum_congr heven_zero, tsum_zero, zero_add, tsum_congr htwo_mul_odd,
      tsum_mul_left]
  have hfull_split : (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) = ∑' n : ℕ, f n :=
    tsum_even_add_odd heven_sum hodd_sum
  rw [heven_val, ArithmeticFunction.tsum_moebius_div_sq] at hfull_split
  have hdiv : (8 : ℝ) / Real.pi ^ 2 = (4 / 3 : ℝ) * (6 / Real.pi ^ 2) := by ring
  rw [hdiv]
  linarith

/-- The odd-index subseries $\sum_{k=0}^\infty \mu(2k + 1) / (2k + 1)^2$ converges to
$8 / \pi^2$. -/
theorem hasSum_odd_moebius_div_sq :
    HasSum
      (fun k : ℕ ↦ (ArithmeticFunction.moebius (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
      (8 / Real.pi ^ 2) := by
  simpa only [tsum_odd_moebius_div_sq] using summable_odd_moebius_div_sq.hasSum

/-! ### Unweighted odd-totient partial sums -/

private lemma sum_filter_odd_Icc (M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 M).filter Odd, n = ((M + 1) / 2) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hset : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotin : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hset, Finset.filter_insert]
    split_ifs with hodd
    · rw [Finset.sum_insert (by simp [hnotin]), ih]
      obtain ⟨k, hk⟩ := hodd
      have hM : M = 2 * k := by omega
      subst hM
      have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2]
      ring
    · rw [ih]
      have hev : Even (M + 1) := Nat.not_odd_iff_even.mp hodd
      obtain ⟨k, hk⟩ := hev
      have h1 : (M + 1) / 2 = k := by omega
      have h2 : (M + 1 + 1) / 2 = k := by omega
      rw [h1, h2]

private lemma sum_filter_odd_eq_sum_range (N : ℕ) {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∑ d ∈ (Finset.Icc 1 N).filter Odd, g d =
      ∑ k ∈ Finset.range ((N + 1) / 2), g (2 * k + 1) := by
  refine (Finset.sum_bij (fun k _ ↦ 2 * k + 1) ?_ ?_ ?_ ?_).symm
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  · intro _ _ _ _ h
    omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨k, rfl⟩ := hd.2
    exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  · intro _ _
    rfl

private lemma cast_sum_odd_totient_eq (N : ℕ) :
    (∑ y ∈ (Finset.Icc 1 N).filter Odd, (y.totient : ℝ)) =
      ∑ d ∈ (Finset.Icc 1 N).filter Odd,
        (μ d : ℝ) * (((N / d + 1) / 2 : ℕ) : ℝ) ^ 2 := by
  let S := (Finset.Icc 1 N).filter Odd
  have h1 : (∑ y ∈ S, (y.totient : ℤ)) =
      ∑ y ∈ S, ∑ x ∈ y.divisorsAntidiagonal, μ x.1 * (x.2 : ℤ) :=
    Finset.sum_congr rfl fun y _ ↦ Nat.cast_totient_eq_sum_moebius y
  have h2 : (∑ y ∈ S, ∑ x ∈ y.divisorsAntidiagonal, μ x.1 * (x.2 : ℤ)) =
      ∑ d ∈ S, μ d * ∑ n ∈ (Finset.Icc 1 (N / d)).filter Odd, (n : ℤ) := by
    have hlhs : (∑ y ∈ S, ∑ x ∈ y.divisorsAntidiagonal, μ x.1 * (x.2 : ℤ)) =
        ∑ p ∈ S.sigma fun y ↦ y.divisorsAntidiagonal, μ p.2.1 * (p.2.2 : ℤ) :=
      Finset.sum_sigma' S (fun y ↦ y.divisorsAntidiagonal) (fun _ x ↦ μ x.1 * (x.2 : ℤ))
    have hrhs : (∑ d ∈ S, μ d * ∑ n ∈ (Finset.Icc 1 (N / d)).filter Odd, (n : ℤ)) =
        ∑ p ∈ S.sigma fun d ↦ (Finset.Icc 1 (N / d)).filter Odd, μ p.1 * (p.2 : ℤ) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_sigma' S (fun d ↦ (Finset.Icc 1 (N / d)).filter Odd)
        (fun d n ↦ μ d * (n : ℤ))
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2.1, p.2.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
        Nat.mem_divisorsAntidiagonal, S] at hp ⊢
      rcases hp with ⟨⟨⟨_, hnN⟩, hyodd⟩, ⟨hprod, hne⟩⟩
      have hdpos : 0 < p.2.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [← hprod, h0])
      have hmpos : 0 < p.2.2 := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [← hprod, h0])
      have hodd_mul : Odd (p.2.1 * p.2.2) := hprod ▸ hyodd
      rcases Nat.odd_mul.mp hodd_mul with ⟨hdodd, hnodd⟩
      refine ⟨⟨⟨hdpos, ?_⟩, hdodd⟩, ⟨hmpos, ?_⟩, hnodd⟩
      · calc p.2.1 ≤ p.2.1 * p.2.2 := Nat.le_mul_of_pos_right p.2.1 hmpos
          _ = p.1 := hprod
          _ ≤ N := hnN
      · exact (Nat.le_div_iff_mul_le hdpos).mpr (by simpa [mul_comm, hprod] using hnN)
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, S] at hp₁ hp₂
      have hd : p₁.2.1 = p₂.2.1 := congrArg Sigma.fst h
      have hm : p₁.2.2 = p₂.2.2 := by simpa [hd] using (Sigma.ext_iff.mp h).2
      have hy : p₁.1 = p₂.1 := by rw [← hp₁.2.1, ← hp₂.2.1, hd, hm]
      exact Sigma.ext hy (heq_of_eq (Prod.ext hd hm))
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, S] at hq
      rcases hq with ⟨⟨⟨hd1, _⟩, hdodd⟩, ⟨hn1, hndiv⟩, hnodd⟩
      have hmulN : q.1 * q.2 ≤ N :=
        ((Nat.le_div_iff_mul_le hd1).mp hndiv).trans' (by rw [mul_comm])
      exact ⟨⟨q.1 * q.2, (q.1, q.2)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hn1, hmulN⟩, hdodd.mul hnodd⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hd1 hn1).ne'⟩⟩, rfl⟩
  have h12 : (∑ y ∈ S, (y.totient : ℝ)) =
      ∑ d ∈ S, (μ d : ℝ) * ∑ n ∈ (Finset.Icc 1 (N / d)).filter Odd, (n : ℝ) := by
    have hr := congrArg (Int.cast : ℤ → ℝ) (h1.trans h2)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hr
  rw [h12]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (sum_filter_odd_Icc (N / d))
  simpa only [Nat.cast_sum, Nat.cast_pow] using hnat

private lemma abs_odd_sq_sub_le {X : ℝ} (hX : 1 ≤ X) :
    |(((⌊X⌋₊ + 1) / 2 : ℕ) : ℝ) ^ 2 - X ^ 2 / 4| ≤ 3 / 4 * X := by
  have hX0 : 0 ≤ X := by linarith
  have hM_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  have hX_lt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  rcases Nat.even_or_odd' ⌊X⌋₊ with ⟨r, hr | hr⟩ <;> rw [hr] at hM_le hX_lt ⊢
  · have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    push_cast at hM_le hX_lt ⊢
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  · have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    rw [hdiv]
    push_cast at hM_le hX_lt ⊢
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith

private lemma abs_sum_odd_moebius_div_sq_tail_le {Y : ℝ} (hY : 2 ≤ Y) :
    |∑ d ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Odd, (μ d : ℝ) / (d : ℝ) ^ 2 - 8 / Real.pi ^ 2| ≤
      3 / (4 * Y) := by
  set N := ⌊Y⌋₊
  set R := (N + 1) / 2
  have hY0 : 0 ≤ Y := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hY)
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hsplit := summable_odd_moebius_div_sq.sum_add_tsum_nat_add R
  rw [tsum_odd_moebius_div_sq] at hsplit
  have hrange : (∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) / (d : ℝ) ^ 2) =
      ∑ k ∈ Finset.range R, (μ (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
    sum_filter_odd_eq_sum_range N fun d ↦ (μ d : ℝ) / (d : ℝ) ^ 2
  have hdiff : ∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) / (d : ℝ) ^ 2 - 8 / Real.pi ^ 2 =
      -∑' m : ℕ, (μ (2 * (m + R) + 1) : ℝ) / ((2 * (m + R) + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hrange]
    linarith
  rw [hdiff, abs_neg]
  have hnorm_sum : Summable fun m : ℕ ↦
      ‖(μ (2 * (m + R) + 1) : ℝ) / ((2 * (m + R) + 1 : ℕ) : ℝ) ^ 2‖ :=
    (summable_nat_add_iff R).mpr summable_norm_odd_moebius_div_sq
  have hbound : ‖∑' m : ℕ, (μ (2 * (m + R) + 1) : ℝ) / ((2 * (m + R) + 1 : ℕ) : ℝ) ^ 2‖ ≤
      ∑' m : ℕ, ‖(μ (2 * (m + R) + 1) : ℝ) / ((2 * (m + R) + 1 : ℕ) : ℝ) ^ 2‖ :=
    norm_tsum_le_tsum_norm hnorm_sum
  rw [Real.norm_eq_abs] at hbound
  have htel : HasSum
      (fun m : ℕ ↦ (1 / 4 : ℝ) * (((R + m : ℕ) : ℝ)⁻¹ - ((R + m + 1 : ℕ) : ℝ)⁻¹))
      (1 / (4 * (R : ℝ))) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ ?_) _).mpr ?_
    · have hm1 : (0 : ℝ) < ((R + m : ℕ) : ℝ) := by positivity
      have hm2 : ((R + m : ℕ) : ℝ) ≤ ((R + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (inv_anti₀ hm1 hm2))
    · have hpart : ∀ n : ℕ,
          (∑ m ∈ Finset.range n,
            (1 / 4 : ℝ) * (((R + m : ℕ) : ℝ)⁻¹ - ((R + m + 1 : ℕ) : ℝ)⁻¹)) =
            (1 / 4 : ℝ) * ((R : ℝ)⁻¹ - ((R + n : ℕ) : ℝ)⁻¹) := by
        intro n
        rw [← Finset.mul_sum]
        congr 1
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          simp [Nat.cast_add]
          ring
      simp_rw [hpart]
      have ht : Filter.Tendsto (fun n : ℕ ↦ ((R + n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa only [Nat.cast_add] using
          Filter.tendsto_atTop_add_const_left Filter.atTop (R : ℝ) tendsto_natCast_atTop_atTop
      have htend : Filter.Tendsto (fun n : ℕ ↦ ((R + n : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ht
      have hlim := ((tendsto_const_nhds (x := (R : ℝ)⁻¹)).sub htend).const_mul (1 / 4 : ℝ)
      simpa only [sub_zero, one_div, mul_inv_rev, mul_comm] using hlim
  have htsum_bound :
      ∑' m : ℕ, ‖(μ (2 * (m + R) + 1) : ℝ) / ((2 * (m + R) + 1 : ℕ) : ℝ) ^ 2‖ ≤
        1 / (4 * (R : ℝ)) := by
    rw [← htel.tsum_eq]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hnorm_sum htel.summable
    have hk_nonneg : (0 : ℝ) ≤ ((2 * (m + R) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hk_nonneg]
    have hmu : |(μ (2 * (m + R) + 1) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := 2 * (m + R) + 1)
    have hpos1 : (0 : ℝ) < ((R + m : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((R + m + 1 : ℕ) : ℝ) := by positivity
    have hden : 4 * ((R + m : ℕ) : ℝ) * ((R + m + 1 : ℕ) : ℝ) ≤
        ((2 * (m + R) + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    calc |(μ (2 * (m + R) + 1) : ℝ)| / ((2 * (m + R) + 1 : ℕ) : ℝ) ^ 2
        ≤ 1 / ((2 * (m + R) + 1 : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hmu (by positivity)
      _ ≤ 1 / (4 * ((R + m : ℕ) : ℝ) * ((R + m + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hden
      _ = (1 / 4 : ℝ) * (((R + m : ℕ) : ℝ)⁻¹ - ((R + m + 1 : ℕ) : ℝ)⁻¹) := by
          have ha : ((R + m : ℕ) : ℝ) ≠ 0 := hpos1.ne'
          have hb : ((R + m + 1 : ℕ) : ℝ) ≠ 0 := hpos2.ne'
          field_simp [ha, hb]
          push_cast
          ring
  have hYR : Y < 3 * (R : ℝ) := by
    have h1 : Y < (N : ℝ) + 1 := Nat.lt_floor_add_one Y
    have h2 : N + 1 ≤ 3 * R := by dsimp [R]; omega
    exact h1.trans_le (by exact_mod_cast h2)
  have hinv_le : 1 / (4 * (R : ℝ)) ≤ 3 / (4 * Y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hbound.trans (htsum_bound.trans hinv_le)

private lemma sum_filter_odd_inv_le {Y : ℝ} (hY : 2 ≤ Y) :
    ∑ d ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Odd, (d : ℝ)⁻¹ ≤ 3 / 2 + 1 / 2 * Real.log Y := by
  set N := ⌊Y⌋₊
  set R := (N + 1) / 2
  have hY0 : 0 ≤ Y := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hY)
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  rw [sum_filter_odd_eq_sum_range N fun d ↦ (d : ℝ)⁻¹]
  have hsplit : ∑ k ∈ Finset.range R, ((2 * k + 1 : ℕ) : ℝ)⁻¹ =
      1 + ∑ k ∈ Finset.range (R - 1), ((2 * (k + 1) + 1 : ℕ) : ℝ)⁻¹ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
    rw [hm, Nat.succ_sub_one, Finset.sum_range_succ', Nat.mul_zero, zero_add, Nat.cast_one,
      inv_one, add_comm]
  have hcomp : ∑ k ∈ Finset.range (R - 1), ((2 * (k + 1) + 1 : ℕ) : ℝ)⁻¹ ≤
      (1 / 2 : ℝ) * (harmonic (R - 1) : ℝ) := by
    rw [harmonic, Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hle : ((2 * (k + 1) : ℕ) : ℝ) ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ _
    have hden : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    calc ((2 * (k + 1) + 1 : ℕ) : ℝ)⁻¹
        ≤ ((2 * (k + 1) : ℕ) : ℝ)⁻¹ := inv_anti₀ (by positivity) hle
      _ = (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ := by
          rw [hden, mul_inv]
          ring
      _ = (1 / 2 : ℝ) * ((((k + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by push_cast; rfl
  have hharm : (harmonic (R - 1) : ℝ) ≤ 1 + Real.log Y := by
    refine (harmonic_le_one_add_log (R - 1)).trans ?_
    refine add_le_add_right ?_ 1
    by_cases hR0 : R - 1 = 0
    · simp only [hR0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by linarith)
    · have hRN : R - 1 ≤ N := by dsimp [R]; omega
      have hpos : (0 : ℝ) < ((R - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
      have hleY : ((R - 1 : ℕ) : ℝ) ≤ Y :=
        le_trans (Nat.cast_le.mpr hRN) (Nat.floor_le hY0)
      exact Real.log_le_log hpos hleY
  linarith [hsplit, hcomp, hharm]

/-- Explicit asymptotic formula for the partial sum of Euler's totient function over odd
integers: for all real $Y \ge 2$,
$\left|\sum_{y \le Y,\ y\ \text{odd}} \varphi(y) - \frac{2}{\pi^2} Y^2\right| \le 4 Y \log Y$. -/
theorem sum_odd_totient_sub_le {Y : ℝ} (hY : 2 ≤ Y) :
    |(∑ y ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Odd, (y.totient : ℝ)) - 2 / Real.pi ^ 2 * Y ^ 2| ≤
      4 * Y * Real.log Y := by
  set N := ⌊Y⌋₊
  have hY0 : 0 ≤ Y := by linarith
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlogY : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hfloor_div : ∀ d : ℕ, 1 ≤ d → N / d = ⌊Y / (d : ℝ)⌋₊ := fun d _ ↦
    (Nat.floor_div_natCast Y d).symm
  have hdecomp :
      (∑ y ∈ (Finset.Icc 1 N).filter Odd, (y.totient : ℝ)) - 2 / Real.pi ^ 2 * Y ^ 2 =
        (Y ^ 2 / 4) *
          (∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) / (d : ℝ) ^ 2 - 8 / Real.pi ^ 2) +
        ∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) *
          ((((N / d + 1) / 2 : ℕ) : ℝ) ^ 2 - (Y / (d : ℝ)) ^ 2 / 4) := by
    rw [cast_sum_odd_totient_eq N]
    have hsum1 : (Y ^ 2 / 4) *
          ∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) / (d : ℝ) ^ 2 =
        ∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) * ((Y / (d : ℝ)) ^ 2 / 4) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    rw [mul_sub, hsum1, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    have hsplit : ∑ d ∈ (Finset.Icc 1 N).filter Odd,
        ((μ d : ℝ) * ((Y / (d : ℝ)) ^ 2 / 4) +
          (μ d : ℝ) * ((((N / d + 1) / 2 : ℕ) : ℝ) ^ 2 - (Y / (d : ℝ)) ^ 2 / 4)) =
        ∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) * (((N / d + 1) / 2 : ℕ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    ring
  rw [hdecomp]
  have hterm1 : |(Y ^ 2 / 4) *
      (∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) / (d : ℝ) ^ 2 - 8 / Real.pi ^ 2)| ≤
      3 / 16 * Y := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (Y ^ 2 / 4) *
          |∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) / (d : ℝ) ^ 2 - 8 / Real.pi ^ 2|
        ≤ (Y ^ 2 / 4) * (3 / (4 * Y)) :=
          mul_le_mul_of_nonneg_left (abs_sum_odd_moebius_div_sq_tail_le hY) (by positivity)
      _ = 3 / 16 * Y := by
          have hYne : Y ≠ 0 := by linarith
          field_simp [hYne]
          norm_num
  have hterm2 : |∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) *
      ((((N / d + 1) / 2 : ℕ) : ℝ) ^ 2 - (Y / (d : ℝ)) ^ 2 / 4)| ≤
      3 / 4 * Y * (3 / 2 + 1 / 2 * Real.log Y) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ (Finset.Icc 1 N).filter Odd,
          |(μ d : ℝ) * ((((N / d + 1) / 2 : ℕ) : ℝ) ^ 2 - (Y / (d : ℝ)) ^ 2 / 4)|
        ≤ ∑ d ∈ (Finset.Icc 1 N).filter Odd, 3 / 4 * Y * (d : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [abs_mul]
          have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hXd : 1 ≤ Y / (d : ℝ) := by
            rw [one_le_div (by exact_mod_cast hd_mem.1)]
            exact le_trans (Nat.cast_le.mpr hd_mem.2) (Nat.floor_le hY0)
          have hsq := abs_odd_sq_sub_le hXd
          rw [← hfloor_div d hd_mem.1] at hsq
          calc |(μ d : ℝ)| * |(((N / d + 1) / 2 : ℕ) : ℝ) ^ 2 - (Y / (d : ℝ)) ^ 2 / 4|
              ≤ 1 * (3 / 4 * (Y / (d : ℝ))) := mul_le_mul hmu hsq (abs_nonneg _) zero_le_one
            _ = 3 / 4 * Y * (d : ℝ)⁻¹ := by ring
      _ = 3 / 4 * Y * ∑ d ∈ (Finset.Icc 1 N).filter Odd, (d : ℝ)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 / 4 * Y * (3 / 2 + 1 / 2 * Real.log Y) :=
          mul_le_mul_of_nonneg_left (sum_filter_odd_inv_le hY) (by positivity)
  have hconst : (21 / 16 : ℝ) ≤ 2 * Real.log Y := by linarith
  calc |(Y ^ 2 / 4) *
        (∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) / (d : ℝ) ^ 2 - 8 / Real.pi ^ 2) +
        ∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) *
          ((((N / d + 1) / 2 : ℕ) : ℝ) ^ 2 - (Y / (d : ℝ)) ^ 2 / 4)|
      ≤ |(Y ^ 2 / 4) *
          (∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) / (d : ℝ) ^ 2 - 8 / Real.pi ^ 2)| +
        |∑ d ∈ (Finset.Icc 1 N).filter Odd, (μ d : ℝ) *
          ((((N / d + 1) / 2 : ℕ) : ℝ) ^ 2 - (Y / (d : ℝ)) ^ 2 / 4)| := abs_add_le _ _
    _ ≤ 3 / 16 * Y + 3 / 4 * Y * (3 / 2 + 1 / 2 * Real.log Y) := add_le_add hterm1 hterm2
    _ = (21 / 16 : ℝ) * Y + (3 / 8 : ℝ) * Y * Real.log Y := by ring
    _ ≤ (2 * Real.log Y) * Y + (3 / 8 : ℝ) * Y * Real.log Y := by
        gcongr
    _ = (19 / 8 : ℝ) * Y * Real.log Y := by ring
    _ ≤ 4 * Y * Real.log Y := by
        have hYlog : 0 ≤ Y * Real.log Y := mul_nonneg hY0 (by linarith)
        nlinarith

/-- Existential $O(Y \log Y)$ asymptotic form for the partial sum of Euler's totient function
over odd integers: there exists $C > 0$ such that for all $Y \ge 2$,
$\left|\sum_{y \le Y,\ y\ \text{odd}} \varphi(y) - \frac{2}{\pi^2} Y^2\right| \le C Y \log Y$. -/
theorem exists_sum_odd_totient_sub_le :
    ∃ C > 0, ∀ {Y : ℝ}, 2 ≤ Y →
      |(∑ y ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Odd, (y.totient : ℝ)) - 2 / Real.pi ^ 2 * Y ^ 2| ≤
        C * Y * Real.log Y :=
  ⟨4, by norm_num, fun hY ↦ sum_odd_totient_sub_le hY⟩

/-! ### Weighted odd-totient lower bounds on dyadic and full intervals -/

private lemma log_le_four_fourth_root {Y : ℝ} (hY : 0 < Y) :
    Real.log Y ≤ 4 * Real.sqrt (Real.sqrt Y) := by
  set s := Real.sqrt (Real.sqrt Y)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hY)
  have hs_sq : s ^ 2 = Real.sqrt Y := Real.sq_sqrt (Real.sqrt_nonneg Y)
  have hs_four : s ^ 4 = Y := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt Y) ^ 2 := by rw [hs_sq]
      _ = Y := Real.sq_sqrt hY.le
  have hlog : Real.log Y = 4 * Real.log s := by
    rw [← hs_four, Real.log_pow]
    norm_num
  have h1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
  linarith

private lemma sum_odd_totient_Ioc_ge {Y : ℝ} (hY : 4096 ≤ Y) :
    (1 / 16 : ℝ) * Y ^ 2 ≤
      ∑ y ∈ (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd, (y.totient : ℝ) := by
  have hY2 : 2 ≤ Y := by linarith
  have hYhalf2 : 2 ≤ Y / 2 := by linarith
  have hfloor_mono : ⌊Y / 2⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_mono (by linarith)
  have hsplit_set : (Finset.Icc 1 ⌊Y⌋₊).filter Odd =
      (Finset.Icc 1 ⌊Y / 2⌋₊).filter Odd ∪ (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hy : Odd y
    · simp [hy]; omega
    · simp [hy]
  have hdisj : Disjoint ((Finset.Icc 1 ⌊Y / 2⌋₊).filter Odd)
      ((Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hy1 hy2
    omega
  have hsplit_sum :
      ∑ y ∈ (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd, (y.totient : ℝ) =
        (∑ y ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Odd, (y.totient : ℝ)) -
          ∑ y ∈ (Finset.Icc 1 ⌊Y / 2⌋₊).filter Odd, (y.totient : ℝ) := by
    have hu := Finset.sum_union hdisj (f := fun y : ℕ ↦ (y.totient : ℝ))
    rw [← hsplit_set] at hu
    linarith
  have hfull := (abs_le.mp (sum_odd_totient_sub_le hY2)).1
  have hhalf := (abs_le.mp (sum_odd_totient_sub_le hYhalf2)).2
  have hlog_half : Real.log (Y / 2) ≤ Real.log Y :=
    Real.log_le_log (by linarith) (by linarith)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_lt : Real.pi ^ 2 < 10 := by nlinarith
  have hmain_coeff : (3 / 20 : ℝ) * Y ^ 2 ≤ 3 / (2 * Real.pi ^ 2) * Y ^ 2 := by
    have hinv : (3 / 20 : ℝ) ≤ 3 / (2 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  set s := Real.sqrt (Real.sqrt Y)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hs_sq : s ^ 2 = Real.sqrt Y := Real.sq_sqrt (Real.sqrt_nonneg Y)
  have hs_four : s ^ 4 = Y := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt Y) ^ 2 := by rw [hs_sq]
      _ = Y := Real.sq_sqrt (by linarith)
  have hsqrtY : 64 ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hs8 : 8 ≤ s := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hs_cube : 512 * s ≤ Y := by
    calc 512 * s = 8 ^ 3 * s := by norm_num
      _ ≤ s ^ 3 * s := by gcongr
      _ = s ^ 4 := by ring
      _ = Y := hs_four
  have hlogY_bound : 6 * Y * Real.log Y ≤ (3 / 64 : ℝ) * Y ^ 2 := by
    have hlog := log_le_four_fourth_root (by linarith : 0 < Y)
    calc 6 * Y * Real.log Y ≤ 6 * Y * (4 * s) :=
          mul_le_mul_of_nonneg_left hlog (by linarith)
      _ = (3 / 64 : ℝ) * Y * (512 * s) := by ring
      _ ≤ (3 / 64 : ℝ) * Y * Y := by gcongr
      _ = (3 / 64 : ℝ) * Y ^ 2 := by ring
  have herr_sum : 4 * Y * Real.log Y + 4 * (Y / 2) * Real.log (Y / 2) ≤
      6 * Y * Real.log Y := by
    nlinarith [show 0 ≤ 4 * (Y / 2) by linarith]
  have hquad_diff : 2 / Real.pi ^ 2 * Y ^ 2 - 2 / Real.pi ^ 2 * (Y / 2) ^ 2 =
      3 / (2 * Real.pi ^ 2) * Y ^ 2 := by ring
  calc (1 / 16 : ℝ) * Y ^ 2
      ≤ (3 / 20 : ℝ) * Y ^ 2 - (3 / 64 : ℝ) * Y ^ 2 := by nlinarith
    _ ≤ 3 / (2 * Real.pi ^ 2) * Y ^ 2 - 6 * Y * Real.log Y := by linarith
    _ ≤ (2 / Real.pi ^ 2 * Y ^ 2 - 4 * Y * Real.log Y) -
          (2 / Real.pi ^ 2 * (Y / 2) ^ 2 + 4 * (Y / 2) * Real.log (Y / 2)) := by linarith
    _ ≤ (∑ y ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Odd, (y.totient : ℝ)) -
          ∑ y ∈ (Finset.Icc 1 ⌊Y / 2⌋₊).filter Odd, (y.totient : ℝ) := by linarith
    _ = ∑ y ∈ (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd, (y.totient : ℝ) := hsplit_sum.symm

/-- Explicit dyadic weighted lower bound for odd totients: for every $\alpha \in \mathbb{R}$ and
$Y \ge 4096$,
$\frac{\min(1, 2^\alpha)}{16} Y^{2 - \alpha} \le
\sum_{Y/2 < y \le Y,\ y\ \text{odd}} \frac{\varphi(y)}{y^\alpha}$. -/
theorem sum_odd_totient_div_rpow_ge_of_le (α : ℝ) {Y : ℝ} (hY : 4096 ≤ Y) :
    min 1 ((2 : ℝ) ^ α) / 16 * Y ^ (2 - α) ≤
      ∑ y ∈ (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd, (y.totient : ℝ) / (y : ℝ) ^ α := by
  have hYpos : 0 < Y := by linarith
  have hbase := sum_odd_totient_Ioc_ge hY
  have hpow_id : (min 1 ((2 : ℝ) ^ α) / 16) * Y ^ (2 - α) =
      (min 1 ((2 : ℝ) ^ α) * Y ^ (-α)) * ((1 / 16 : ℝ) * Y ^ 2) := by
    rw [show (2 : ℝ) - α = 2 + (-α) by ring, Real.rpow_add hYpos, Real.rpow_two]
    ring
  have hterm : ∀ y ∈ (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd,
      (min 1 ((2 : ℝ) ^ α) * Y ^ (-α)) * (y.totient : ℝ) ≤ (y.totient : ℝ) / (y : ℝ) ^ α := by
    intro y hy
    have hyIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
    have hy_gt : Y / 2 < (y : ℝ) := (Nat.floor_lt (by linarith)).mp hyIoc.1
    have hy_le : (y : ℝ) ≤ Y := (Nat.le_floor_iff hYpos.le).mp hyIoc.2
    have hy_pos : 0 < (y : ℝ) := by linarith
    have hcoeff : min 1 ((2 : ℝ) ^ α) * Y ^ (-α) ≤ (y : ℝ) ^ (-α) := by
      rcases le_or_gt 0 α with hα | hα
      · have h1 : (y : ℝ) ^ α ≤ Y ^ α := Real.rpow_le_rpow hy_pos.le hy_le hα
        have h2 : Y ^ (-α) ≤ (y : ℝ) ^ (-α) := by
          rw [Real.rpow_neg hYpos.le, Real.rpow_neg hy_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos α) h1
        have hmin : min 1 ((2 : ℝ) ^ α) ≤ 1 := min_le_left _ _
        calc min 1 ((2 : ℝ) ^ α) * Y ^ (-α) ≤ 1 * Y ^ (-α) :=
              mul_le_mul_of_nonneg_right hmin (by positivity)
          _ = Y ^ (-α) := one_mul _
          _ ≤ (y : ℝ) ^ (-α) := h2
      · have hneg : 0 ≤ -α := by linarith
        have h1 : (Y / 2) ^ (-α) ≤ (y : ℝ) ^ (-α) :=
          Real.rpow_le_rpow (by linarith) hy_gt.le hneg
        have h2 : (Y / 2) ^ (-α) = (2 : ℝ) ^ α * Y ^ (-α) := by
          rw [Real.div_rpow hYpos.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
            mul_comm]
        have hmin : min 1 ((2 : ℝ) ^ α) ≤ (2 : ℝ) ^ α := min_le_right _ _
        calc min 1 ((2 : ℝ) ^ α) * Y ^ (-α) ≤ (2 : ℝ) ^ α * Y ^ (-α) :=
              mul_le_mul_of_nonneg_right hmin (by positivity)
          _ = (Y / 2) ^ (-α) := h2.symm
          _ ≤ (y : ℝ) ^ (-α) := h1
    rw [div_eq_mul_inv, ← Real.rpow_neg hy_pos.le, mul_comm (y.totient : ℝ)]
    exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
  calc min 1 ((2 : ℝ) ^ α) / 16 * Y ^ (2 - α)
      = (min 1 ((2 : ℝ) ^ α) * Y ^ (-α)) * ((1 / 16 : ℝ) * Y ^ 2) := hpow_id
    _ ≤ (min 1 ((2 : ℝ) ^ α) * Y ^ (-α)) *
          ∑ y ∈ (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd, (y.totient : ℝ) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = ∑ y ∈ (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd,
          (min 1 ((2 : ℝ) ^ α) * Y ^ (-α)) * (y.totient : ℝ) := Finset.mul_sum _ _ _
    _ ≤ ∑ y ∈ (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd, (y.totient : ℝ) / (y : ℝ) ^ α :=
        Finset.sum_le_sum hterm

/-- Dyadic weighted lower bound for odd totients: for every $\alpha \in \mathbb{R}$, there exist
$C > 0$ and $Y_0 \ge 2$ such that for all $Y \ge Y_0$,
$C Y^{2 - \alpha} \le \sum_{Y/2 < y \le Y,\ y\ \text{odd}} \frac{\varphi(y)}{y^\alpha}$. -/
theorem sum_odd_totient_div_rpow_ge (α : ℝ) :
    ∃ C > 0, ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ {Y : ℝ}, Y₀ ≤ Y →
      C * Y ^ (2 - α) ≤
        ∑ y ∈ (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Odd, (y.totient : ℝ) / (y : ℝ) ^ α :=
  ⟨min 1 ((2 : ℝ) ^ α) / 16, by positivity [Real.rpow_pos_of_pos zero_lt_two α],
    4096, by norm_num, fun hY ↦ sum_odd_totient_div_rpow_ge_of_le α hY⟩

/-- Explicit logarithmic lower bound for reciprocal-square odd totients: for all $Y \ge 2^{26}$,
$\frac{1}{32} \log Y \le \sum_{y \le Y,\ y\ \text{odd}} \frac{\varphi(y)}{y^2}$. -/
theorem sum_odd_totient_div_sq_ge_of_le {Y : ℝ} (hY : (2 ^ 26 : ℝ) ≤ Y) :
    (1 / 32 : ℝ) * Real.log Y ≤
      ∑ y ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Odd, (y.totient : ℝ) / (y : ℝ) ^ 2 := by
  set N := ⌊Y⌋₊
  set K := Nat.log 2 N
  have hY0 : 0 ≤ Y := by linarith [show (0 : ℝ) ≤ 2 ^ 26 by positivity]
  have hYpos : 0 < Y := by linarith [show (0 : ℝ) < 2 ^ 26 by positivity]
  have hN_ge : 2 ^ 26 ≤ N := Nat.le_floor (by exact_mod_cast hY)
  have hK26 : 26 ≤ K := Nat.le_log_of_pow_le (by norm_num) hN_ge
  have hpowK : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hNlt : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  let B : ℕ → Finset ℕ := fun j ↦ (Finset.Ioc ⌊(2 : ℝ) ^ j / 2⌋₊ ⌊(2 : ℝ) ^ j⌋₊).filter Odd
  have hfloor_pow : ∀ j : ℕ, 1 ≤ j →
      ⌊(2 : ℝ) ^ j / 2⌋₊ = 2 ^ (j - 1) ∧ ⌊(2 : ℝ) ^ j⌋₊ = 2 ^ j := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hdiv : (2 : ℝ) ^ (m + 1) / 2 = ((2 ^ m : ℕ) : ℝ) := by
      rw [pow_succ, mul_div_cancel_right₀ _ two_ne_zero]
      push_cast
      rfl
    have hpow : (2 : ℝ) ^ (m + 1) = ((2 ^ (m + 1) : ℕ) : ℝ) := by push_cast; rfl
    refine ⟨?_, ?_⟩
    · rw [hdiv, Nat.floor_natCast]
      simp
    · rw [hpow, Nat.floor_natCast]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 13 K : Set ℕ) B := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (B j₁) (B j₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hj₁_mem := Finset.mem_Icc.mp hj₁
    have hj₂_mem := Finset.mem_Icc.mp hj₂
    have hf₁ := hfloor_pow j₁ (by omega)
    have hf₂ := hfloor_pow j₂ (by omega)
    have hy₁' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy₁).1
    have hy₂' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy₂).1
    rw [hf₁.1, hf₁.2] at hy₁'
    rw [hf₂.1, hf₂.2] at hy₂'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hle : 2 ^ j₁ ≤ 2 ^ (j₂ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hle : 2 ^ j₂ ≤ 2 ^ (j₁ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsub : (Finset.Icc 13 K).biUnion B ⊆ (Finset.Icc 1 N).filter Odd := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨j, hj, hyj⟩
    have hj_mem := Finset.mem_Icc.mp hj
    have hf := hfloor_pow j (by omega)
    have hy_filt := Finset.mem_filter.mp hyj
    have hy_ioc := Finset.mem_Ioc.mp hy_filt.1
    rw [hf.1, hf.2] at hy_ioc
    have hpow1 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpowK_le : 2 ^ j ≤ N := (Nat.pow_le_pow_right (by norm_num) hj_mem.2).trans hpowK
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hy_ioc.2.trans hpowK_le⟩,
      hy_filt.2⟩
  have hblock : ∀ j ∈ Finset.Icc 13 K,
      (1 / 16 : ℝ) ≤ ∑ y ∈ B j, (y.totient : ℝ) / (y : ℝ) ^ 2 := by
    intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    have hpow_ge : (4096 : ℝ) ≤ (2 : ℝ) ^ j := by
      have h12 : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
      rw [h12]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ j)
    have hdyad := sum_odd_totient_div_rpow_ge_of_le (2 : ℝ) hpow_ge
    have hcoeff : min 1 ((2 : ℝ) ^ (2 : ℝ)) / 16 * ((2 : ℝ) ^ j) ^ (2 - (2 : ℝ)) = 1 / 16 := by
      have h2sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by
        rw [Real.rpow_two]
        norm_num
      rw [h2sq, sub_self, Real.rpow_zero]
      norm_num
    rw [hcoeff] at hdyad
    refine hdyad.trans (Finset.sum_le_sum fun y _ ↦ ?_)
    rw [Real.rpow_two]
  have hsum_blocks : ((K - 12 : ℕ) : ℝ) * (1 / 16 : ℝ) ≤
      ∑ y ∈ (Finset.Icc 1 N).filter Odd, (y.totient : ℝ) / (y : ℝ) ^ 2 := by
    have hcard : (Finset.Icc 13 K).card = K - 12 := by
      rw [Nat.card_Icc]
      omega
    calc ((K - 12 : ℕ) : ℝ) * (1 / 16 : ℝ)
        = ∑ _j ∈ Finset.Icc 13 K, (1 / 16 : ℝ) := by
          simp [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc 13 K, ∑ y ∈ B j, (y.totient : ℝ) / (y : ℝ) ^ 2 :=
          Finset.sum_le_sum hblock
      _ = ∑ y ∈ (Finset.Icc 13 K).biUnion B, (y.totient : ℝ) / (y : ℝ) ^ 2 :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ y ∈ (Finset.Icc 1 N).filter Odd, (y.totient : ℝ) / (y : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hlog_le : Real.log Y ≤ ((K + 1 : ℕ) : ℝ) := by
    have hY_lt : Y < (2 : ℝ) ^ (K + 1) := by
      have h1 : Y < (N : ℝ) + 1 := Nat.lt_floor_add_one Y
      have h2 : N + 1 ≤ 2 ^ (K + 1) := hNlt
      exact h1.trans_le (by exact_mod_cast h2)
    have hlog1 : Real.log Y ≤ Real.log ((2 : ℝ) ^ (K + 1)) :=
      Real.log_le_log hYpos hY_lt.le
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    calc Real.log Y ≤ Real.log ((2 : ℝ) ^ (K + 1)) := hlog1
      _ = ((K + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((K + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_lt.le (by positivity)
      _ = ((K + 1 : ℕ) : ℝ) := mul_one _
  have hK_ineq : ((K + 1 : ℕ) : ℝ) ≤ 2 * ((K - 12 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : K + 1 ≤ 2 * (K - 12))
  calc (1 / 32 : ℝ) * Real.log Y
      ≤ (1 / 32 : ℝ) * ((K + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ ≤ (1 / 32 : ℝ) * (2 * ((K - 12 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hK_ineq (by positivity)
    _ = ((K - 12 : ℕ) : ℝ) * (1 / 16 : ℝ) := by ring
    _ ≤ ∑ y ∈ (Finset.Icc 1 N).filter Odd, (y.totient : ℝ) / (y : ℝ) ^ 2 := hsum_blocks

/-- Logarithmic lower bound for reciprocal-square odd totients: there exist $C > 0$ and
$Y_0 \ge 2$ such that for all $Y \ge Y_0$,
$C \log Y \le \sum_{y \le Y,\ y\ \text{odd}} \frac{\varphi(y)}{y^2}$. -/
theorem sum_odd_totient_div_sq_ge :
    ∃ C > 0, ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ {Y : ℝ}, Y₀ ≤ Y →
      C * Real.log Y ≤
        ∑ y ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Odd, (y.totient : ℝ) / (y : ℝ) ^ 2 :=
  ⟨1 / 32, by norm_num, (2 ^ 26 : ℝ), by norm_num,
    fun hY ↦ sum_odd_totient_div_sq_ge_of_le hY⟩

end Papers.arxiv_2103_05555

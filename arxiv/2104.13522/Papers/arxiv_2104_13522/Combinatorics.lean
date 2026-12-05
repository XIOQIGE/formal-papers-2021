module

/- Source paper attribution (adapted work):
   Adapted from: Taekyun Kim, Dae San Kim, Si-Hyeon Lee, Seong-Ho Park, and Lee-Chae Jang,
   "Some results on r-truncated degenerate Poisson Random Variables", arXiv:2104.13522 (v1),
   https://arxiv.org/abs/2104.13522, DOI: 10.1142/S0218348X22401922.
   Copyright (c) 2021 Taekyun Kim, Dae San Kim, Si-Hyeon Lee, Seong-Ho Park, and Lee-Chae Jang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.TruncatedDegenerateStirling
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Combinatorics.Enumerative.RBell
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Bell Polynomials, Degenerate Bell Polynomials, and Truncated Degenerate Stirling Numbers

Combinatorial, formal power-series, and real-analytic foundations for the $r$-truncated degenerate
Poisson distribution in `Papers.arxiv_2104_13522`, reusing canonical `PaperLib` carriers
(Section 1, Eqs. (3)–(5) of `arXiv:2104.13522v1`).
-/

public section

namespace Papers.arxiv_2104_13522

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal PowerSeries Topology

/-! ### Classical Bell polynomials and Poisson moments -/

section BellPoly
variable {A : Type*} [CommSemiring A]

/-- Classical Bell polynomial $\mathrm{Bel}_n(x)$, reusing `Combinatorics.touchardBellPoly`. -/
abbrev bellPoly (n : ℕ) (x : A) : A := Combinatorics.touchardBellPoly n x

theorem bellPoly_def (n : ℕ) (x : A) :
    bellPoly n x = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : A) * x ^ k :=
  Combinatorics.touchardBellPoly_def n x
@[grind =] theorem bellPoly_zero (x : A) : bellPoly 0 x = 1 :=
  Combinatorics.touchardBellPoly_zero x
@[grind =] theorem bellPoly_one (x : A) : bellPoly 1 x = x := by
  simp [bellPoly_def, Finset.sum_range_succ, Nat.stirlingSecond]
theorem bellPoly_two (x : A) : bellPoly 2 x = x + x ^ 2 := by
  simp [bellPoly_def, Finset.sum_range_succ, Nat.stirlingSecond]
@[grind =] theorem bellPoly_zero_arg (n : ℕ) :
    bellPoly n (0 : A) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, bellPoly_def]
    exact Finset.sum_eq_zero fun k _ ↦ by cases k <;> simp [zero_pow]
@[grind =] theorem bellPoly_one_arg (n : ℕ) : bellPoly n (1 : A) = (n.bell : A) :=
  Combinatorics.touchardBellPoly_one n
end BellPoly

/-- Exponential generating function $\sum_{n=0}^{\infty} \mathrm{Bel}_n(x) \frac{t^n}{n!}
= \exp(x (e^t - 1))$. -/
theorem hasSum_bellPoly (x t : ℝ) :
    HasSum (fun n : ℕ ↦ bellPoly n x * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (Real.exp t - 1))) :=
  (Real.hasSum_touchardBellPoly_div_factorial x t).congr_fun fun n ↦ by simp only [bellPoly]; ring

/-- The $n$-th raw moment of `ProbabilityTheory.poissonMeasure α` is $\mathrm{Bel}_n(\alpha)$. -/
theorem integral_pow_poissonMeasure (α : ℝ≥0) (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ n ∂ProbabilityTheory.poissonMeasure α = bellPoly n (α : ℝ) := by
  rw [ProbabilityTheory.integral_poissonMeasure]; simp only [smul_eq_mul]
  have hfin : HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) *
      (Real.exp (-(α : ℝ)) * (α : ℝ) ^ k / (k.factorial : ℝ) * (k.descFactorial j : ℝ)))
      (bellPoly n (α : ℝ)) :=
    hasSum_sum fun j _ ↦ (TauCeti.Probability.hasSum_descFactorial_poissonMeasure α j).mul_left
      (Nat.stirlingSecond n j : ℝ)
  exact (hfin.congr_fun fun k ↦ by
    have hpow : (k : ℝ) ^ n = ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : ℝ) * (k.descFactorial j : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n
    rw [hpow, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring).tsum_eq

/-- The $n$-th raw moment of a random variable with law `ProbabilityTheory.poissonMeasure α` is
$\mathrm{Bel}_n(\alpha)$. -/
theorem moment_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} (α : ℝ≥0) (hX : HasLaw X (ProbabilityTheory.poissonMeasure α) μ) (n : ℕ) :
    ∫ ω, (X ω : ℝ) ^ n ∂μ = bellPoly n (α : ℝ) := by
  have hmeas : AEStronglyMeasurable (fun k : ℕ ↦ (k : ℝ) ^ n) (Measure.map X μ) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  rw [← integral_map hX.aemeasurable hmeas, hX.map_eq, integral_pow_poissonMeasure]

/-! ### Degenerate Bell polynomials and degenerate Bell numbers -/

section DegenerateBell

/-- The $n$-th degenerate Bell polynomial $\mathrm{Bel}_{n, \lambda}(x)$ (Eq. (4)). -/
@[expose] noncomputable def degenerateBellPoly (lam x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.stirlingSecond n k : ℝ) * degenerateDescFactorial lam 1 k * (x / (1 + lam * x)) ^ k

/-- The $n$-th degenerate Bell number $\mathrm{Bel}_{n, \lambda} = \mathrm{Bel}_{n, \lambda}(1)$. -/
@[expose] noncomputable def degenerateBellNumber (lam : ℝ) (n : ℕ) : ℝ :=
  degenerateBellPoly lam 1 n

theorem degenerateBellPoly_def (lam x : ℝ) (n : ℕ) :
    degenerateBellPoly lam x n = ∑ k ∈ Finset.range (n + 1),
      (Nat.stirlingSecond n k : ℝ) * degenerateDescFactorial lam 1 k *
        (x / (1 + lam * x)) ^ k := rfl
theorem degenerateBellNumber_def (lam : ℝ) (n : ℕ) :
    degenerateBellNumber lam n = degenerateBellPoly lam 1 n := rfl
@[simp, grind =] theorem degenerateBellPoly_zero (lam x : ℝ) :
    degenerateBellPoly lam x 0 = 1 := by simp [degenerateBellPoly_def]
@[simp, grind =] theorem degenerateBellPoly_one (lam x : ℝ) :
    degenerateBellPoly lam x 1 = x / (1 + lam * x) := by
  simp [degenerateBellPoly_def, Finset.sum_range_succ, Nat.stirlingSecond]
@[simp, grind =] theorem degenerateBellPoly_zero_left (x : ℝ) (n : ℕ) :
    degenerateBellPoly 0 x n = bellPoly n x := by simp [degenerateBellPoly_def, bellPoly_def]
@[simp, grind =] theorem degenerateBellPoly_zero_arg (lam : ℝ) (n : ℕ) :
    degenerateBellPoly lam 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, degenerateBellPoly_def,
      zero_div]
    exact Finset.sum_eq_zero fun k _ ↦ by cases k <;> simp [zero_pow]
private lemma stirlingSecond_eq_zero_of_not_mem_range {n k : ℕ}
    (hk : k ∉ Finset.range (n + 1)) : Nat.stirlingSecond n k = 0 :=
  Nat.stirlingSecond_eq_zero_of_lt (by simp only [Finset.mem_range, not_lt] at hk; omega)
private lemma hasSum_stirling_weighted {c : ℕ → ℝ} {t L : ℝ} (habs : Summable fun p : ℕ × ℕ ↦
      |c p.2 * ((Nat.stirlingSecond p.1 p.2 : ℝ) * t ^ p.1 / (p.1.factorial : ℝ))|)
    (houter : HasSum (fun k ↦ c k * ((Real.exp t - 1) ^ k / (k.factorial : ℝ))) L) :
    HasSum (fun n ↦ (∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * c k) *
      (t ^ n / (n.factorial : ℝ))) L := by
  let f : ℕ × ℕ → ℝ := fun p ↦
    c p.2 * ((Nat.stirlingSecond p.1 p.2 : ℝ) * t ^ p.1 / (p.1.factorial : ℝ))
  have hrow : ∀ k, HasSum (fun n ↦ f (n, k)) (c k * ((Real.exp t - 1) ^ k / (k.factorial : ℝ))) :=
    fun k ↦ (Real.hasSum_stirlingSecond_div_factorial k t).mul_left (c k)
  have hcol : ∀ n, HasSum (fun k ↦ f (n, k)) ((∑ k ∈ Finset.range (n + 1),
      (Nat.stirlingSecond n k : ℝ) * c k) * (t ^ n / (n.factorial : ℝ))) := fun n ↦ by
    have hfin : HasSum (fun k ↦ f (n, k)) (∑ k ∈ Finset.range (n + 1), f (n, k)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        dsimp only [f]; rw [stirlingSecond_eq_zero_of_not_mem_range hk]; simp
    have hval : ∑ k ∈ Finset.range (n + 1), f (n, k) = (∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * c k) * (t ^ n / (n.factorial : ℝ)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [f]; ring
    exact hval ▸ hfin
  have hsum_eq : ∑' n, (∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * c k) *
      (t ^ n / (n.factorial : ℝ)) = L := by
    rw [tsum_congr fun n ↦ (hcol n).tsum_eq.symm,
      (habs.of_abs.tsum_comm' (fun n ↦ (hcol n).summable) (fun k ↦ (hrow k).summable)).symm,
      tsum_congr fun k ↦ (hrow k).tsum_eq, houter.tsum_eq]
  exact hsum_eq ▸ (habs.of_abs.prod.congr fun n ↦ (hcol n).tsum_eq).hasSum
private lemma summable_stirling_prod_of_nonneg {a : ℕ → ℝ} {r L : ℝ} (ha : ∀ k, 0 ≤ a k)
    (hr : 0 ≤ r) (houter : HasSum (fun k ↦ a k * ((Real.exp r - 1) ^ k / (k.factorial : ℝ))) L) :
    Summable fun p : ℕ × ℕ ↦
      a p.2 * ((Nat.stirlingSecond p.1 p.2 : ℝ) * r ^ p.1 / (p.1.factorial : ℝ)) := by
  let g : ℕ × ℕ → ℝ := fun p ↦
    a p.2 * ((Nat.stirlingSecond p.1 p.2 : ℝ) * r ^ p.1 / (p.1.factorial : ℝ))
  have hg_row : ∀ k, HasSum (fun n ↦ g (n, k)) (a k * ((Real.exp r - 1) ^ k / (k.factorial : ℝ))) :=
    fun k ↦ (Real.hasSum_stirlingSecond_div_factorial k r).mul_left (a k)
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp <| (summable_prod_of_nonneg fun p ↦ mul_nonneg
    (ha p.1) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _))
      (Nat.cast_nonneg _))).mpr
      ⟨fun k ↦ by simpa only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
          using (hg_row k).summable,
        by simpa only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] using
          houter.summable.congr fun k ↦ ((hg_row k).tsum_eq).symm⟩
private lemma eval_descPochhammer_natCast (m k : ℕ) :
    (descPochhammer ℝ k).eval (m : ℝ) = (m.descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.descFactorial_succ]
    by_cases hkm : k ≤ m
    · rw [Nat.cast_mul, Nat.cast_sub hkm]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hkm)]; simp
private lemma degenerateDescFactorial_inv_nat_eq_zero_of_lt {N k : ℕ} (hN : 0 < N) (hk : N < k) :
    degenerateDescFactorial ((N : ℝ)⁻¹) 1 k = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [degenerateDescFactorial_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp [mul_inv_cancel₀ hN0])
private lemma degenerateDescFactorial_inv_nat_eq_choose {N m k : ℕ} (hN : 0 < N) :
    degenerateDescFactorial ((N : ℝ)⁻¹) ((m : ℝ) * (N : ℝ)⁻¹) k =
      (m.choose k : ℝ) * (k.factorial : ℝ) * ((N : ℝ)⁻¹) ^ k := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hscale : (N : ℝ) ^ k * degenerateDescFactorial ((N : ℝ)⁻¹) ((m : ℝ) * (N : ℝ)⁻¹) k =
      (k.factorial : ℝ) * (m.choose k : ℝ) := by
    rw [pow_mul_degenerateDescFactorial, mul_inv_cancel₀ hN0, mul_left_comm, mul_inv_cancel₀ hN0,
      mul_one, degenerateDescFactorial_one_left, eval_descPochhammer_natCast]
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m k
  rw [← inv_mul_cancel_left₀ (pow_ne_zero k hN0)
    (degenerateDescFactorial ((N : ℝ)⁻¹) ((m : ℝ) * (N : ℝ)⁻¹) k), hscale, inv_pow]; ring
private lemma hasSum_degenerateExp_inv_nat {N : ℕ} (hN : 0 < N) (y : ℝ) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial ((N : ℝ)⁻¹) 1 k * (y ^ k / (k.factorial : ℝ)))
      (Real.degenerateExp ((N : ℝ)⁻¹) 1 y) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hfin : HasSum (fun k : ℕ ↦ degenerateDescFactorial ((N : ℝ)⁻¹) 1 k *
      (y ^ k / (k.factorial : ℝ))) (∑ k ∈ Finset.range (N + 1),
      degenerateDescFactorial ((N : ℝ)⁻¹) 1 k * (y ^ k / (k.factorial : ℝ))) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hlt : N < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [degenerateDescFactorial_inv_nat_eq_zero_of_lt hN hlt]
  have hval : ∑ k ∈ Finset.range (N + 1), degenerateDescFactorial ((N : ℝ)⁻¹) 1 k *
      (y ^ k / (k.factorial : ℝ)) = Real.degenerateExp ((N : ℝ)⁻¹) 1 y := by
    rw [Real.degenerateExp_of_ne_zero (inv_ne_zero hN0), one_div, inv_inv, Real.rpow_natCast,
      add_comm 1, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch := degenerateDescFactorial_inv_nat_eq_choose (N := N) (m := N) (k := k) hN
    rw [mul_inv_cancel₀ hN0] at hch
    rw [hch, one_pow, mul_one, mul_pow]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  exact hval ▸ hfin
private lemma one_add_lam_mul_ratio_exp_sub_one {lam x t : ℝ} (hpos : 0 < 1 + lam * x) :
    1 + lam * (x / (1 + lam * x) * (Real.exp t - 1)) =
      (1 + lam * (x * Real.exp t)) / (1 + lam * x) := by
  have hne : 1 + lam * x ≠ 0 := hpos.ne'
  rw [eq_div_iff hne]
  calc (1 + lam * (x / (1 + lam * x) * (Real.exp t - 1))) * (1 + lam * x)
      = (1 + lam * x) + lam * (Real.exp t - 1) * (x / (1 + lam * x) * (1 + lam * x)) := by ring
    _ = (1 + lam * x) + lam * (Real.exp t - 1) * x := by rw [div_mul_cancel₀ _ hne]
    _ = 1 + lam * (x * Real.exp t) := by ring
private lemma degenerateExp_inv_mul_exp_eq_of_pos {lam x t : ℝ} (hpos : 0 < 1 + lam * x)
    (hpost : 0 < 1 + lam * (x * Real.exp t)) :
    (Real.degenerateExp lam 1 x)⁻¹ * Real.degenerateExp lam 1 (x * Real.exp t) =
      Real.degenerateExp lam 1 (x / (1 + lam * x) * (Real.exp t - 1)) := by
  by_cases hlam : lam = 0
  · subst hlam; simp [← Real.exp_neg, ← Real.exp_add]; ring
  · rw [Real.degenerateExp_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam,
      Real.degenerateExp_of_ne_zero hlam, one_add_lam_mul_ratio_exp_sub_one hpos,
      Real.div_rpow hpost.le hpos.le, div_eq_inv_mul]; ring
private lemma degenerateExp_inv_mul_exp_eq_of_inv_nat {N : ℕ} (hN : 0 < N) {x t : ℝ}
    (hpos : 0 < 1 + (N : ℝ)⁻¹ * x) :
    (Real.degenerateExp ((N : ℝ)⁻¹) 1 x)⁻¹ * Real.degenerateExp ((N : ℝ)⁻¹) 1 (x * Real.exp t) =
      Real.degenerateExp ((N : ℝ)⁻¹) 1 (x / (1 + (N : ℝ)⁻¹ * x) * (Real.exp t - 1)) := by
  have hinv0 : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [Real.degenerateExp_of_ne_zero hinv0, Real.degenerateExp_of_ne_zero hinv0,
    Real.degenerateExp_of_ne_zero hinv0, one_div, inv_inv, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_natCast, one_add_lam_mul_ratio_exp_sub_one hpos, div_pow, div_eq_inv_mul]
private lemma degenerateDescFactorial_neg_abs_nonneg (lam : ℝ) (k : ℕ) :
    0 ≤ degenerateDescFactorial (-|lam|) 1 k := by
  rw [degenerateDescFactorial_def]
  exact Finset.prod_nonneg fun j _ ↦ by
    rw [show 1 - (j : ℝ) * (-|lam|) = 1 + (j : ℝ) * |lam| by ring]; positivity
private lemma abs_degenerateDescFactorial_one_le (lam : ℝ) (k : ℕ) :
    |degenerateDescFactorial lam 1 k| ≤ degenerateDescFactorial (-|lam|) 1 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    have hstep : |1 - (k : ℝ) * lam| ≤ 1 - (k : ℝ) * (-|lam|) := by
      calc |1 - (k : ℝ) * lam| ≤ |1| + |(k : ℝ) * lam| := abs_sub _ _
        _ = 1 - (k : ℝ) * (-|lam|) := by rw [abs_one, abs_mul, Nat.abs_cast]; ring
    exact mul_le_mul ih hstep (abs_nonneg _) (degenerateDescFactorial_neg_abs_nonneg lam k)
private lemma summable_neg_abs_stirling_prod {lam u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hconv : |lam| * u * (Real.exp r - 1) < 1) :
    Summable fun p : ℕ × ℕ ↦ degenerateDescFactorial (-|lam|) 1 p.2 * u ^ p.2 *
      ((Nat.stirlingSecond p.1 p.2 : ℝ) * r ^ p.1 / (p.1.factorial : ℝ)) := by
  have hexp0 : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp hr)
  have hrad : |(-|lam|) * (u * (Real.exp r - 1))| < 1 := by
    rw [← mul_assoc, abs_mul, abs_mul, abs_neg, abs_abs, abs_of_nonneg hu, abs_of_nonneg hexp0]
    exact hconv
  exact summable_stirling_prod_of_nonneg
    (fun k ↦ mul_nonneg (degenerateDescFactorial_neg_abs_nonneg lam k) (pow_nonneg hu k)) hr
    ((Real.hasSum_degenerateExp (x := (1 : ℝ)) hrad).congr_fun fun k ↦ by rw [mul_pow]; ring)

/-- Exponential generating function $\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}(x) \frac{t^n}{n!}
= e_\lambda(x)^{-1} e_\lambda(x e^t)$ in the region $1 + \lambda x > 0$ and
$\left|\frac{\lambda x}{1 + \lambda x}\right| (e^{|t|} - 1) < 1$. -/
theorem hasSum_degenerateBellPoly {lam x t : ℝ} (hpos : 0 < 1 + lam * x)
    (hconv : |lam * x / (1 + lam * x)| * (Real.exp |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ degenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam 1 x)⁻¹ * Real.degenerateExp lam 1 (x * Real.exp t)) := by
  set u : ℝ := x / (1 + lam * x)
  have hlamu : |lam| * |u| * (Real.exp |t| - 1) < 1 := by
    rw [← abs_mul]; simpa only [u, mul_div_assoc] using hconv
  have hsub_le : |Real.exp t - 1| ≤ Real.exp |t| - 1 := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
    · rw [abs_of_nonpos ht, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)),
        show -(Real.exp t - 1) = Real.exp t * (Real.exp (-t) - 1) by
          rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; ring]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr ht)))
        (Real.exp_le_one_iff.mpr ht)
  have hrad_t : |lam * (u * (Real.exp t - 1))| < 1 := by
    rw [← mul_assoc, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left hsub_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_lt
      hlamu
  have hpost : 0 < 1 + lam * (x * Real.exp t) := by
    have h1 : 0 < 1 + lam * (u * (Real.exp t - 1)) := by linarith [(abs_lt.mp hrad_t).1]
    rwa [one_add_lam_mul_ratio_exp_sub_one hpos, div_pos_iff_of_pos_right hpos] at h1
  rw [degenerateExp_inv_mul_exp_eq_of_pos hpos hpost]
  have habs : Summable fun p : ℕ × ℕ ↦ |degenerateDescFactorial lam 1 p.2 * u ^ p.2 *
      ((Nat.stirlingSecond p.1 p.2 : ℝ) * t ^ p.1 / (p.1.factorial : ℝ))| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_)
      (summable_neg_abs_stirling_prod (abs_nonneg u) (abs_nonneg t) hlamu)
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast,
      mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_degenerateDescFactorial_one_le lam p.2) (by positivity)
  have houter : HasSum (fun k : ℕ ↦ degenerateDescFactorial lam 1 k * u ^ k *
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)))
      (Real.degenerateExp lam 1 (u * (Real.exp t - 1))) :=
    (Real.hasSum_degenerateExp (x := (1 : ℝ)) hrad_t).congr_fun fun k ↦ by rw [mul_pow]; ring
  refine (hasSum_stirling_weighted habs houter).congr_fun fun n ↦ ?_
  rw [degenerateBellPoly_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [u]; ring

/-- Global exponential generating function of `degenerateBellPoly` for $\lambda = N^{-1}$
($N > 0$), valid for all $t \in \mathbb{R}$ whenever $1 + N^{-1} x > 0$. -/
theorem hasSum_degenerateBellPoly_of_inv_nat {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hpos : 0 < 1 + (N : ℝ)⁻¹ * x) (t : ℝ) :
    HasSum (fun n : ℕ ↦ degenerateBellPoly ((N : ℝ)⁻¹) x n * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp ((N : ℝ)⁻¹) 1 x)⁻¹ *
        Real.degenerateExp ((N : ℝ)⁻¹) 1 (x * Real.exp t)) := by
  set lam : ℝ := (N : ℝ)⁻¹; set u : ℝ := x / (1 + lam * x)
  rw [degenerateExp_inv_mul_exp_eq_of_inv_nat hN hpos]
  have hfin := hasSum_sum (s := Finset.range (N + 1)) fun k _ ↦
    (Real.hasSum_stirlingSecond_div_factorial k t).mul_left
      (degenerateDescFactorial lam 1 k * u ^ k)
  have hval : ∑ k ∈ Finset.range (N + 1), (degenerateDescFactorial lam 1 k * u ^ k) *
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) =
      Real.degenerateExp lam 1 (u * (Real.exp t - 1)) := by
    rw [← (hasSum_degenerateExp_inv_nat hN (u * (Real.exp t - 1))).tsum_eq,
      tsum_eq_sum (s := Finset.range (N + 1))]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
    · intro k hk
      have hlt : N < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [degenerateDescFactorial_inv_nat_eq_zero_of_lt hN hlt]
  rw [hval] at hfin; refine hfin.congr_fun fun n ↦ ?_; rw [degenerateBellPoly_def, Finset.sum_mul]
  let g : ℕ → ℝ := fun k ↦ degenerateDescFactorial lam 1 k * u ^ k *
    ((Nat.stirlingSecond n k : ℝ) * t ^ n / (n.factorial : ℝ))
  have h1 : ∑ k ∈ Finset.range (n + 1), g k = ∑ k ∈ Finset.range (max (n + 1) (N + 1)), g k :=
    Finset.sum_subset (Finset.range_mono (le_max_left (n + 1) (N + 1))) fun k _ hk ↦ by
      dsimp only [g]; rw [stirlingSecond_eq_zero_of_not_mem_range hk]; simp
  have h2 : ∑ k ∈ Finset.range (N + 1), g k = ∑ k ∈ Finset.range (max (n + 1) (N + 1)), g k :=
    Finset.sum_subset (Finset.range_mono (le_max_right (n + 1) (N + 1))) fun k _ hk ↦ by
      have hlt : N < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      dsimp only [g]; rw [degenerateDescFactorial_inv_nat_eq_zero_of_lt hN hlt]; simp
  rw [h2, ← h1]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [g, u]; ring

/-- Real-analytic power-series expansion of $t \mapsto e_\lambda(x)^{-1} e_\lambda(x e^t)$ around
$t = 0$ whenever $1 + \lambda x > 0$. -/
theorem hasFPowerSeriesAt_degenerateExp_exp {lam x : ℝ} (hpos : 0 < 1 + lam * x) :
    ∃ R > 0, HasFPowerSeriesOnBall
      (fun t : ℝ ↦ (Real.degenerateExp lam 1 x)⁻¹ * Real.degenerateExp lam 1 (x * Real.exp t))
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ degenerateBellPoly lam x n / (n.factorial : ℝ))
      0 R := by
  set c : ℝ := |lam * x / (1 + lam * x)|
  have htend : Filter.Tendsto (fun r : ℝ ↦ c * (Real.exp r - 1)) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ ↦ c * (Real.exp r - 1)) by fun_prop).tendsto 0
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδpos, ?_,
    ENNReal.ofReal_pos.mpr hδpos, fun {y} hy ↦ ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < δ := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hδpos] at hr
    have hr_conv : |lam| * |x / (1 + lam * x)| * (Real.exp (r : ℝ) - 1) < 1 := by
      rw [← abs_mul, ← mul_div_assoc]; exact hδ (by simpa [Real.dist_eq] using hr_lt)
    have hbound_summ : Summable fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) *
          degenerateDescFactorial (-|lam|) 1 k * |x / (1 + lam * x)| ^ k) *
            ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
      refine (summable_neg_abs_stirling_prod
        (abs_nonneg (x / (1 + lam * x))) (NNReal.coe_nonneg r) hr_conv).prod.congr fun n ↦ ?_
      rw [tsum_eq_sum (s := Finset.range (n + 1)), Finset.sum_mul]
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · intro k hk; simp [stirlingSecond_eq_zero_of_not_mem_range hk]
    refine FormalMultilinearSeries.le_radius_of_summable_norm _
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hbound_summ)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    have hle : |degenerateBellPoly lam x n| ≤ ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * degenerateDescFactorial (-|lam|) 1 k *
          |x / (1 + lam * x)| ^ k := by
      rw [degenerateBellPoly_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow]
      have hdf := abs_degenerateDescFactorial_one_le lam k; gcongr
    calc |degenerateBellPoly lam x n| / (n.factorial : ℝ) * (r : ℝ) ^ n
        = |degenerateBellPoly lam x n| * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (div_nonneg (pow_nonneg r.2 _) (Nat.cast_nonneg _))
  · rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff hδpos] at hy
    have hconv_y : c * (Real.exp |y| - 1) < 1 := hδ (by simpa [Real.dist_eq] using hy)
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      (hasSum_degenerateBellPoly hpos hconv_y).congr_fun fun n ↦ by ring

/-- The $n$-th iterated derivative at $0$ of $t \mapsto e_\lambda(x)^{-1} e_\lambda(x e^t)$ is
$\mathrm{Bel}_{n, \lambda}(x)$ whenever $1 + \lambda x > 0$. -/
theorem iteratedDeriv_degenerateExp_exp_zero {lam x : ℝ} (hpos : 0 < 1 + lam * x) (n : ℕ) :
    iteratedDeriv n
        (fun t : ℝ ↦ (Real.degenerateExp lam 1 x)⁻¹ * Real.degenerateExp lam 1 (x * Real.exp t)) 0 =
      degenerateBellPoly lam x n := by
  obtain ⟨R, hRpos, hfps⟩ := hasFPowerSeriesAt_degenerateExp_exp hpos
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := 0) (by simpa using hRpos) n,
    tsum_eq_single n]
  · simp [Nat.descFactorial_self, mul_div_cancel₀ _ hn0]
  · intro k hk
    rcases hk.lt_or_gt with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]
private lemma degenerateDescFactorial_add_mul (lam x : ℝ) (k j : ℕ) :
    degenerateDescFactorial lam x (j + k) =
      degenerateDescFactorial lam x k * degenerateDescFactorial lam (x - (k : ℝ) * lam) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, degenerateDescFactorial_succ, degenerateDescFactorial_succ,
      ih]; push_cast; ring
private lemma descFactorial_term_shift (lam x : ℝ) (k j : ℕ) : (Real.degenerateExp lam 1 x)⁻¹ *
        (degenerateDescFactorial lam 1 (j + k) * (x ^ (j + k) / ((j + k).factorial : ℝ))) *
          ((j + k).descFactorial k : ℝ) =
      (Real.degenerateExp lam 1 x)⁻¹ * (degenerateDescFactorial lam 1 k * x ^ k) *
        (degenerateDescFactorial lam (1 - (k : ℝ) * lam) j * (x ^ j / (j.factorial : ℝ))) := by
  have hfac : ((j + k).factorial : ℝ) = (j.factorial : ℝ) * ((j + k).descFactorial k : ℝ) := by
    rw [← Nat.factorial_mul_descFactorial (Nat.le_add_left k j),
      Nat.add_sub_cancel]; push_cast; ring
  have hd0 : ((j + k).descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega))
  rw [degenerateDescFactorial_add_mul, pow_add, hfac]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j), hd0]
private lemma hasSum_descFactorial_shift {lam x L : ℝ} (k : ℕ)
    (h : HasSum (fun j : ℕ ↦ (Real.degenerateExp lam 1 x)⁻¹ *
      (degenerateDescFactorial lam 1 k * x ^ k) *
      (degenerateDescFactorial lam (1 - (k : ℝ) * lam) j * (x ^ j / (j.factorial : ℝ)))) L) :
    HasSum (fun m : ℕ ↦ (Real.degenerateExp lam 1 x)⁻¹ *
      (degenerateDescFactorial lam 1 m * (x ^ m / (m.factorial : ℝ))) *
      (m.descFactorial k : ℝ)) L := by
  rw [← hasSum_nat_add_iff' k]
  have hlow : ∑ m ∈ Finset.range k, (Real.degenerateExp lam 1 x)⁻¹ *
      (degenerateDescFactorial lam 1 m * (x ^ m / (m.factorial : ℝ))) *
        (m.descFactorial k : ℝ) = 0 := Finset.sum_eq_zero fun m hm ↦ by
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm)]; simp
  rw [hlow, sub_zero]; exact h.congr_fun fun j ↦ descFactorial_term_shift lam x k j
private lemma hasSum_descFactorial_degenerateExp_of_abs_lt {lam x : ℝ} (hpos : 0 < 1 + lam * x)
    (hlt : |lam * x| < 1) (k : ℕ) : HasSum (fun m : ℕ ↦ (Real.degenerateExp lam 1 x)⁻¹ *
        (degenerateDescFactorial lam 1 m * (x ^ m / (m.factorial : ℝ))) * (m.descFactorial k : ℝ))
      (degenerateDescFactorial lam 1 k * (x / (1 + lam * x)) ^ k) := by
  refine hasSum_descFactorial_shift k ?_
  have hbase := (Real.hasSum_degenerateExp (lam := lam) (x := 1 - (k : ℝ) * lam) hlt).mul_left
    ((Real.degenerateExp lam 1 x)⁻¹ * (degenerateDescFactorial lam 1 k * x ^ k))
  have hval : (Real.degenerateExp lam 1 x)⁻¹ * (degenerateDescFactorial lam 1 k * x ^ k) *
      Real.degenerateExp lam (1 - (k : ℝ) * lam) x =
      degenerateDescFactorial lam 1 k * (x / (1 + lam * x)) ^ k := by
    have hsplit : Real.degenerateExp lam 1 x =
        Real.degenerateExp lam (1 -
          (k : ℝ) * lam) x * Real.degenerateExp lam ((k : ℝ) * lam) x := by
      rw [← Real.degenerateExp_add _ _ _ hpos, sub_add_cancel]
    have hpow : Real.degenerateExp lam ((k : ℝ) * lam) x = (1 + lam * x) ^ k := by
      by_cases hlam : lam = 0
      · subst hlam; simp
      · rw [Real.degenerateExp_of_ne_zero hlam, mul_div_cancel_right₀ _ hlam, Real.rpow_natCast]
    have hne : (1 + lam * x) ^ k ≠ 0 := pow_ne_zero k hpos.ne'
    have hexp_ne : Real.degenerateExp lam 1 x ≠ 0 := by
      by_cases hlam : lam = 0
      · subst hlam; simp [Real.exp_ne_zero]
      · rw [Real.degenerateExp_of_ne_zero hlam]; exact (Real.rpow_pos_of_pos hpos _).ne'
    rw [show Real.degenerateExp lam (1 - (k : ℝ) * lam) x =
        Real.degenerateExp lam 1 x / (1 + lam * x) ^ k by
      rw [hsplit, hpow, mul_div_cancel_right₀ _ hne], div_pow]
    field_simp [hne, hexp_ne]
  rwa [hval] at hbase
private lemma hasSum_descFactorial_degenerateExp_of_inv_nat {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hpos : 0 < 1 + (N : ℝ)⁻¹ * x) (k : ℕ) :
    HasSum (fun m : ℕ ↦ (Real.degenerateExp ((N : ℝ)⁻¹) 1 x)⁻¹ *
        (degenerateDescFactorial ((N : ℝ)⁻¹) 1 m * (x ^ m / (m.factorial : ℝ))) *
          (m.descFactorial k : ℝ))
      (degenerateDescFactorial ((N : ℝ)⁻¹) 1 k * (x / (1 + (N : ℝ)⁻¹ * x)) ^ k) := by
  set lam : ℝ := (N : ℝ)⁻¹; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let f : ℕ → ℝ := fun m ↦ (Real.degenerateExp lam 1 x)⁻¹ *
    (degenerateDescFactorial lam 1 m * (x ^ m / (m.factorial : ℝ))) * (m.descFactorial k : ℝ)
  change HasSum f _
  have hfin : HasSum f (∑ m ∈ Finset.range (N + 1), f m) :=
    hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      have hlt : N < m := by simp only [Finset.mem_range, not_lt] at hm; omega
      simp [f, lam, degenerateDescFactorial_inv_nat_eq_zero_of_lt hN hlt]
  by_cases hk : k ≤ N
  · have hsub : 1 - (k : ℝ) * lam = ((N - k : ℕ) : ℝ) * lam := by
      rw [Nat.cast_sub hk, sub_mul, show (N : ℝ) * lam = 1 from mul_inv_cancel₀ hN0]
    have hsplit : ∑ m ∈ Finset.range (N + 1), f m =
        ∑ j ∈ Finset.range (N - k + 1), f (k + j) := by
      rw [show N + 1 = k + (N - k + 1) by omega, Finset.sum_range_add]
      have hlow : ∑ m ∈ Finset.range k, f m = 0 := Finset.sum_eq_zero fun m hm ↦ by
        simp [f, Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm)]
      rw [hlow, zero_add]
    have hterm : ∀ j ∈ Finset.range (N - k + 1), f (k + j) =
        (Real.degenerateExp lam 1 x)⁻¹ * (degenerateDescFactorial lam 1 k * x ^ k) *
          (((N - k).choose j : ℝ) * (lam * x) ^ j) := fun j _ ↦ by
      have hsh := descFactorial_term_shift lam x k j
      rw [add_comm j k] at hsh
      change (Real.degenerateExp lam 1 x)⁻¹ * (degenerateDescFactorial lam 1 (k + j) *
        (x ^ (k + j) / ((k + j).factorial : ℝ))) * ((k + j).descFactorial k : ℝ) = _
      rw [hsh, hsub, degenerateDescFactorial_inv_nat_eq_choose hN, mul_pow]
      change _ = (Real.degenerateExp lam 1 x)⁻¹ * (degenerateDescFactorial lam 1 k * x ^ k) *
        (((N - k).choose j : ℝ) * (((N : ℝ)⁻¹) ^ j * x ^ j))
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
    have hbin : ∑ j ∈ Finset.range (N - k + 1), ((N - k).choose j : ℝ) * (lam * x) ^ j =
        (1 + lam * x) ^ (N - k) := by
      rw [add_comm 1, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one,
        mul_comm]
    have hval : ∑ m ∈ Finset.range (N + 1), f m =
        degenerateDescFactorial lam 1 k * (x / (1 + lam * x)) ^ k := by
      rw [hsplit, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbin,
        Real.degenerateExp_of_ne_zero (inv_ne_zero hN0), show (1 : ℝ) / lam = (N : ℝ) by simp [lam],
        Real.rpow_natCast, show (1 + lam * x) ^ N = (1 + lam * x) ^ (N - k) * (1 + lam * x) ^ k by
          rw [← pow_add, Nat.sub_add_cancel hk], div_pow]
      field_simp [pow_ne_zero k hpos.ne', pow_ne_zero (N - k) hpos.ne']
    exact hval ▸ hfin
  · have hlt : N < k := not_le.mp hk
    have hzero : f = 0 := funext fun m ↦ by
      by_cases hm : m ≤ N
      · simp [f, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m < k)]
      · simp [f, lam, degenerateDescFactorial_inv_nat_eq_zero_of_lt hN (by omega : N < m)]
    rw [hzero, degenerateDescFactorial_inv_nat_eq_zero_of_lt hN hlt, zero_mul]; exact hasSum_zero

/-- Dobiński-type series representation
$\sum_{m=0}^{\infty} e_\lambda(x)^{-1} (1)_{m, \lambda} \frac{x^m}{m!} m^n
= \mathrm{Bel}_{n, \lambda}(x)$ whenever $1 + \lambda x > 0$ and either $|\lambda x| < 1$ or
$\lambda = N^{-1}$ ($N > 0$). -/
theorem hasSum_degenerateBellPoly_series {lam x : ℝ} (hpos : 0 < 1 + lam * x)
    (hdom : |lam * x| < 1 ∨ ∃ N : ℕ, 0 < N ∧ lam = (N : ℝ)⁻¹) (n : ℕ) :
    HasSum (fun m : ℕ ↦ (Real.degenerateExp lam 1 x)⁻¹ *
        (degenerateDescFactorial lam 1 m * (x ^ m / (m.factorial : ℝ))) * (m : ℝ) ^ n)
      (degenerateBellPoly lam x n) := by
  have hfact : ∀ k, HasSum (fun m ↦ (Real.degenerateExp lam 1 x)⁻¹ *
        (degenerateDescFactorial lam 1 m * (x ^ m / (m.factorial : ℝ))) * (m.descFactorial k : ℝ))
      (degenerateDescFactorial lam 1 k * (x / (1 + lam * x)) ^ k) := by
    rcases hdom with hlt | ⟨N, hN, rfl⟩
    · exact hasSum_descFactorial_degenerateExp_of_abs_lt hpos hlt
    · exact hasSum_descFactorial_degenerateExp_of_inv_nat hN hpos
  have hfin := hasSum_sum (s := Finset.range (n + 1)) fun k _ ↦
    (hfact k).mul_left (Nat.stirlingSecond n k : ℝ)
  have hval : ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) *
      (degenerateDescFactorial lam 1 k * (x / (1 + lam * x)) ^ k) =
      degenerateBellPoly lam x n := by
    rw [degenerateBellPoly_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hval] at hfin; refine hfin.congr_fun fun m ↦ ?_
  have hpow : (m : ℝ) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * (m.descFactorial k : ℝ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m n
  rw [hpow, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Classical limit $\lim_{\lambda \to 0} \mathrm{Bel}_{n, \lambda}(x) = \mathrm{Bel}_n(x)$. -/
theorem tendsto_degenerateBellPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateBellPoly lam x n) (𝓝 0) (𝓝 (bellPoly n x)) := by
  have hterm (k : ℕ) : ContinuousAt (fun lam : ℝ ↦
      (Nat.stirlingSecond n k : ℝ) * degenerateDescFactorial lam 1 k *
        (x / (1 + lam * x)) ^ k) 0 := by
    have h1 : ContinuousAt (fun lam : ℝ ↦ degenerateDescFactorial lam 1 k) 0 := by
      induction k with
      | zero => simpa using continuousAt_const
      | succ k ih =>
        rw [show (fun lam : ℝ ↦ degenerateDescFactorial lam 1 (k + 1)) =
            fun lam ↦ degenerateDescFactorial lam 1 k * (1 - (k : ℝ) * lam) from
          funext fun lam ↦ degenerateDescFactorial_succ lam 1 k]
        exact ih.mul (by fun_prop)
    exact (continuousAt_const.mul h1).mul
      ((continuousAt_const.div (by fun_prop) (by norm_num)).pow k)
  have hcont : ContinuousAt (fun lam : ℝ ↦ degenerateBellPoly lam x n) 0 := by
    have hsub : ∀ s : Finset ℕ, ContinuousAt (fun lam : ℝ ↦ ∑ k ∈ s,
        (Nat.stirlingSecond n k : ℝ) * degenerateDescFactorial lam 1 k *
          (x / (1 + lam * x)) ^ k) 0 := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert a s ha ih =>
        rw [show (fun lam : ℝ ↦ ∑ k ∈ insert a s, (Nat.stirlingSecond n k : ℝ) *
            degenerateDescFactorial lam 1 k * (x / (1 + lam * x)) ^ k) =
            fun lam ↦ (Nat.stirlingSecond n a : ℝ) * degenerateDescFactorial lam 1 a *
                (x / (1 + lam * x)) ^ a +
              ∑ k ∈ s, (Nat.stirlingSecond n k : ℝ) * degenerateDescFactorial lam 1 k *
                (x / (1 + lam * x)) ^ k from funext fun lam ↦ Finset.sum_insert ha]
        exact (hterm a).add ih
    exact hsub (Finset.range (n + 1))
  simpa only [degenerateBellPoly_zero_left] using hcont.tendsto

/-- At $n = 1$ and $x = 1$, $\lim_{\lambda \to 1} \mathrm{Bel}_{1, \lambda}(1) = 1 / 2$. -/
theorem tendsto_degenerateBellPoly_one_eq_half :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateBellPoly lam 1 1) (𝓝 1) (𝓝 (1 / 2)) := by
  rw [show (fun lam : ℝ ↦ degenerateBellPoly lam 1 1) = fun lam : ℝ ↦ 1 / (1 + lam) from
    funext fun lam ↦ by simp [degenerateBellPoly_one]]
  have hcont : ContinuousAt (fun lam : ℝ ↦ (1 : ℝ) / (1 + lam)) 1 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hcont.tendsto

/-- Disproof of $\lim_{\lambda \to 1} \mathrm{Bel}_{n, \lambda}(x) = \mathrm{Bel}_n(x)$ at
$n = 1$ and $x = 1$. -/
theorem not_tendsto_degenerateBellPoly_one :
    ¬ Filter.Tendsto (fun lam : ℝ ↦ degenerateBellPoly lam 1 1) (𝓝 1) (𝓝 (bellPoly 1 1)) := by
  intro h
  have huniq : (1 / 2 : ℝ) = bellPoly 1 1 :=
    tendsto_nhds_unique tendsto_degenerateBellPoly_one_eq_half h
  rw [bellPoly_one] at huniq; norm_num at huniq

/-- Refutation of $\forall n, x,\; \lim_{\lambda \to 1} \mathrm{Bel}_{n, \lambda}(x)
= \mathrm{Bel}_n(x)$ (Section 1). -/
theorem not_forall_tendsto_degenerateBellPoly_one : ¬ ∀ (n : ℕ) (x : ℝ),
      Filter.Tendsto (fun lam : ℝ ↦ degenerateBellPoly lam x n) (𝓝 1) (𝓝 (bellPoly n x)) :=
  fun h ↦ not_tendsto_degenerateBellPoly_one (h 1 1)

end DegenerateBell

/-! ### Degenerate and $r$-truncated degenerate Stirling numbers of the second kind -/

section TruncatedDegStirling

variable {A : Type*} [CommRing A] {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Degenerate Stirling numbers of the second kind, reusing `_root_.degenerateStirlingSecond`. -/
abbrev degenerateStirlingSecond (lam : A) (n k : ℕ) : A := _root_.degenerateStirlingSecond lam n k
/-- The $r$-truncated formal degenerate exponential series, reusing
`PowerSeries.truncatedDegExp`. -/
abbrev truncatedDegExp (lam : R) (r : ℕ) : R⟦X⟧ := PowerSeries.truncatedDegExp lam r
/-- The $k$-th formal exponential generating series of $r$-truncated degenerate Stirling numbers,
reusing `PowerSeries.truncatedDegStirlingSecondSeries`. -/
noncomputable abbrev truncatedDegStirlingSecondSeries (lam : R) (r k : ℕ) : R⟦X⟧ :=
  PowerSeries.truncatedDegStirlingSecondSeries lam r k
/-- The $r$-truncated degenerate Stirling numbers of the second kind, reusing
`_root_.truncatedDegStirlingSecond`. -/
noncomputable abbrev truncatedDegStirlingSecond (lam : R) (r n k : ℕ) : R :=
  _root_.truncatedDegStirlingSecond lam r n k

theorem degenerateStirlingSecond_def (lam : A) (n k : ℕ) : degenerateStirlingSecond lam n k =
      ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * (m.stirlingSecond k : A) :=
  _root_.degenerateStirlingSecond_def lam n k
@[grind =] theorem degenerateStirlingSecond_zero_left (n k : ℕ) :
    degenerateStirlingSecond (0 : A) n k = (n.stirlingSecond k : A) :=
  _root_.degenerateStirlingSecond_zero_left n k
@[grind =] theorem degenerateStirlingSecond_zero_zero (lam : A) :
    degenerateStirlingSecond lam 0 0 = 1 := _root_.degenerateStirlingSecond_zero_zero lam
@[grind =] theorem degenerateStirlingSecond_succ_zero (lam : A) (n : ℕ) :
    degenerateStirlingSecond lam (n + 1) 0 = 0 := _root_.degenerateStirlingSecond_succ_zero lam n
@[grind =] theorem degenerateStirlingSecond_zero_succ (lam : A) (k : ℕ) :
    degenerateStirlingSecond lam 0 (k + 1) = 0 := _root_.degenerateStirlingSecond_zero_succ lam k
theorem degenerateStirlingSecond_succ_succ (lam : A) (n k : ℕ) :
    degenerateStirlingSecond lam (n + 1) (k + 1) = degenerateStirlingSecond lam n k +
      ((k + 1 : A) - (n : A) * lam) * degenerateStirlingSecond lam n (k + 1) :=
  _root_.degenerateStirlingSecond_succ_succ lam n k
theorem degenerateDescFactorial_eq_sum_degenerateStirlingSecond (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x n = ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (descPochhammer A k).eval x :=
  _root_.degenerateDescFactorial_eq_sum_degenerateStirlingSecond lam x n
theorem truncatedDegExp_def (lam : R) (r : ℕ) : truncatedDegExp lam r = PowerSeries.mk fun k ↦
      if k ≤ r then (k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 k else 0 :=
  PowerSeries.truncatedDegExp_def lam r
@[grind =] theorem coeff_truncatedDegExp (lam : R) (r k : ℕ) :
    PowerSeries.coeff k (truncatedDegExp lam r) =
      if k ≤ r then (k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 k else 0 :=
  PowerSeries.coeff_truncatedDegExp lam r k
theorem truncatedDegExp_zero (lam : R) :
    truncatedDegExp lam 0 = 1 := PowerSeries.truncatedDegExp_zero lam
theorem map_truncatedDegExp {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (r : ℕ) :
    PowerSeries.map f (truncatedDegExp lam r) = truncatedDegExp (f lam) r :=
  PowerSeries.map_truncatedDegExp f lam r
theorem truncatedDegStirlingSecondSeries_def (lam : R) (r k : ℕ) :
    truncatedDegStirlingSecondSeries lam r k =
      (k.factorial : ℚ)⁻¹ • (PowerSeries.degExp lam 1 - truncatedDegExp lam r) ^ k :=
  PowerSeries.truncatedDegStirlingSecondSeries_def lam r k
theorem truncatedDegStirlingSecondSeries_zero (lam : R) (r : ℕ) :
    truncatedDegStirlingSecondSeries lam r 0 = 1 :=
  PowerSeries.truncatedDegStirlingSecondSeries_zero lam r
theorem map_truncatedDegStirlingSecondSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (r k : ℕ) :
    PowerSeries.map f (truncatedDegStirlingSecondSeries lam r k) =
      truncatedDegStirlingSecondSeries (f lam) r k :=
  PowerSeries.map_truncatedDegStirlingSecondSeries f lam r k
theorem truncatedDegStirlingSecond_def (lam : R) (r n k : ℕ) :
    truncatedDegStirlingSecond lam r n k =
      (n.factorial : R) * PowerSeries.coeff n (truncatedDegStirlingSecondSeries lam r k) :=
  _root_.truncatedDegStirlingSecond_def lam r n k
@[grind =] theorem truncatedDegStirlingSecond_zero_eq (lam : R) (n k : ℕ) :
    truncatedDegStirlingSecond lam 0 n k = degenerateStirlingSecond lam n k :=
  _root_.truncatedDegStirlingSecond_zero_eq lam n k
theorem coeff_truncatedDegStirlingSecondSeries (lam : R) (r k n : ℕ) :
    PowerSeries.coeff n (truncatedDegStirlingSecondSeries lam r k) =
      (n.factorial : ℚ)⁻¹ • truncatedDegStirlingSecond lam r n k :=
  PowerSeries.coeff_truncatedDegStirlingSecondSeries lam r k n
theorem truncatedDegStirlingSecondSeries_eq_mk (lam : R) (r k : ℕ) :
    truncatedDegStirlingSecondSeries lam r k =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • truncatedDegStirlingSecond lam r n k :=
  PowerSeries.truncatedDegStirlingSecondSeries_eq_mk lam r k
theorem truncatedDegStirlingSecond_eq_zero_of_lt (lam : R) (r : ℕ) {n k : ℕ}
    (h : n < k * (r + 1)) : truncatedDegStirlingSecond lam r n k = 0 :=
  _root_.truncatedDegStirlingSecond_eq_zero_of_lt lam r h
theorem hasFPowerSeriesOnBall_truncatedDegStirlingSecond {lam α : ℝ} {r k : ℕ} {R : ℝ≥0∞}
    {f : ℝ → ℝ} (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        if n ≤ r then 0 else degenerateDescFactorial lam 1 n * (α ^ n / (n.factorial : ℝ))) 0 R) :
    HasFPowerSeriesOnBall (fun t ↦ (k.factorial : ℝ)⁻¹ * (f t) ^ k)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        truncatedDegStirlingSecond lam r n k * (α ^ n / (n.factorial : ℝ))) 0 R :=
  Real.hasFPowerSeriesOnBall_truncatedDegStirlingSecond hf
theorem hasSum_truncatedDegStirlingSecond_of_hasFPowerSeriesOnBall {lam α : ℝ} {r k : ℕ}
    {R : ℝ≥0∞} {f : ℝ → ℝ} (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        if n ≤ r then 0 else degenerateDescFactorial lam 1 n * (α ^ n / (n.factorial : ℝ))) 0 R)
    {t : ℝ} (ht : ‖t‖ₑ < R) : HasSum (fun n : ℕ ↦
        truncatedDegStirlingSecond lam r n k * ((α * t) ^ n / (n.factorial : ℝ)))
      ((k.factorial : ℝ)⁻¹ * (f t) ^ k) :=
  Real.hasSum_truncatedDegStirlingSecond_of_hasFPowerSeriesOnBall hf ht

end TruncatedDegStirling

/-! ### Non-vacuity and concrete evaluation witnesses -/

/-- Non-vacuity witness exhibiting concrete nontrivial evaluations of `bellPoly`,
`degenerateBellPoly`, `degenerateBellNumber`, `degenerateStirlingSecond`, and
`truncatedDegStirlingSecond`. -/
theorem exists_combinatorics_witness : Nontrivial ℝ ∧ Nontrivial ℚ ∧ bellPoly 2 (3 : ℚ) = 12 ∧
      degenerateBellNumber (1 / 2) 2 = 8 / 9 ∧ degenerateBellNumber 0 2 = 2 ∧
      degenerateStirlingSecond (2 : ℚ) 2 1 = -1 ∧ degenerateStirlingSecond (0 : ℚ) 2 1 = 1 ∧
      truncatedDegStirlingSecond (1 / 2 : ℚ) 1 4 2 = 3 / 4 := by
  have hb2 : bellPoly 2 (3 : ℚ) = 12 := by rw [bellPoly_two]; norm_num
  have hdb2 : degenerateBellNumber (1 / 2) 2 = 8 / 9 := by
    rw [degenerateBellNumber_def, degenerateBellPoly_def]
    simp [Finset.sum_range_succ, Nat.stirlingSecond, degenerateDescFactorial_succ]; norm_num
  have hdb0 : degenerateBellNumber 0 2 = 2 := by
    rw [degenerateBellNumber_def, degenerateBellPoly_zero_left, bellPoly_two]; norm_num
  have hds2 : degenerateStirlingSecond (2 : ℚ) 2 1 = -1 := by
    have h1 : degenerateStirlingSecond (2 : ℚ) 1 1 = 1 := by simp
    have h2 := degenerateStirlingSecond_succ_succ (2 : ℚ) 1 0
    rw [h1] at h2; norm_num at h2; exact h2
  have hts : truncatedDegStirlingSecond (1 / 2 : ℚ) 1 4 2 = 3 / 4 := by
    rw [truncatedDegStirlingSecond_def, truncatedDegStirlingSecondSeries_def,
      PowerSeries.coeff_smul, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, degenerateDescFactorial_succ]; norm_num
  exact ⟨inferInstance, inferInstance, hb2, hdb2, hdb0, hds2, by simp [Nat.stirlingSecond], hts⟩

end Papers.arxiv_2104_13522

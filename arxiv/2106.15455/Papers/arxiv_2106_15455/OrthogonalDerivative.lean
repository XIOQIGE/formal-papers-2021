module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Diekema, "The orthogonal Shmaliy
   polynomials are Hahn polynomials", arXiv:2106.15455 (v1), https://arxiv.org/abs/2106.15455.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonal Polynomial Derivative Approximation

This module formalizes Theorem 4.1 of Enno Diekema, *"The orthogonal Shmaliy polynomials are Hahn
polynomials"* (`arXiv:2106.15455v1`), establishing the limit formula
$$\lim_{\delta \to 0^+} D_\delta^n[f](x) = f^{(n)}(x)$$
for the orthogonal polynomial derivative operator
$$D_\delta^n[f](x) = \frac{k_n n!}{h_n \delta^n} \int_{\mathbb{R}} f(x + \delta \xi) p_n(\xi)\,
d\mu(\xi)$$
via Peano Taylor expansion and Lebesgue dominated convergence.

## Main declarations

* `Papers.«arxiv-2106.15455».orthogonalDerivApprox`: orthogonal derivative operator
  $D_\delta^n[f](x)$.
* `Papers.«arxiv-2106.15455».orthogonalDerivApprox_def`: definitional expansion of
  `orthogonalDerivApprox`.
* `Papers.«arxiv-2106.15455».integrable_f_shift_mul_poly`: absolute $\mu$-integrability of
  $\xi \mapsto f(x + \delta \xi) p_n(\xi)$ for $0 \le \delta \le \varepsilon$.
* `Papers.«arxiv-2106.15455».orthogonal_derivative_limit`: Theorem 4.1 convergence
  $\lim_{\delta \to 0^+} D_\delta^n[f](x) = f^{(n)}(x)$.

## Source correspondence

Source file: `Ufir.tex` (`arXiv:2106.15455v1`, Section 4):
* Theorem 4.1 (lines 370–382): `Papers.«arxiv-2106.15455».orthogonalDerivApprox`,
  `Papers.«arxiv-2106.15455».orthogonal_derivative_limit`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_15455

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

section Definitions

/-- The orthogonal derivative operator
$D_\delta^n[f](x) = \frac{k_n n!}{h_n \delta^n} \int_{\mathbb{R}} f(x + \delta \xi) p_n(\xi)\,
d\mu(\xi)$ from Theorem 4.1, where $k_n = p_n.\mathrm{leadingCoeff}$ and
$h_n = \int_{\mathbb{R}} (p_n(\xi))^2\,d\mu(\xi)$. -/
@[expose] def orthogonalDerivApprox (μ : Measure ℝ) (p : ℝ[X]) (n : ℕ) (f : ℝ → ℝ)
    (x δ : ℝ) : ℝ :=
  (p.leadingCoeff * (n.factorial : ℝ) / (∫ ξ, (p.eval ξ) ^ 2 ∂μ)) *
    (1 / δ ^ n) * ∫ ξ, f (x + δ * ξ) * p.eval ξ ∂μ

/-- Definitional expansion of `orthogonalDerivApprox`. -/
theorem orthogonalDerivApprox_def (μ : Measure ℝ) (p : ℝ[X]) (n : ℕ) (f : ℝ → ℝ) (x δ : ℝ) :
    orthogonalDerivApprox μ p n f x δ =
      (p.leadingCoeff * (n.factorial : ℝ) / (∫ ξ, (p.eval ξ) ^ 2 ∂μ)) *
        (1 / δ ^ n) * ∫ ξ, f (x + δ * ξ) * p.eval ξ ∂μ := rfl

end Definitions

section TaylorAndMomentHelpers

private lemma integrable_finsetSum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ξ ↦ ∑ i ∈ s, f i ξ) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma taylorPoly_hasDerivAt (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∑ j ∈ range (n + 1),
        (iteratedDeriv j f x / (j.factorial : ℝ)) * (s - x) ^ j)
      (∑ j ∈ range n,
        (iteratedDeriv (j + 1) f x / (j.factorial : ℝ)) * (t - x) ^ j) t := by
  have hterm : ∀ j ∈ range (n + 1),
      HasDerivAt
        (fun s : ℝ ↦ (iteratedDeriv j f x / (j.factorial : ℝ)) * (s - x) ^ j)
        (if j = 0 then 0
          else (iteratedDeriv j f x / ((j - 1).factorial : ℝ)) * (t - x) ^ (j - 1)) t := by
    intro j _
    cases j with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, ↓reduceIte]
      exact hasDerivAt_const t (iteratedDeriv 0 f x)
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : HasDerivAt (fun s : ℝ ↦ (s - x) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (t - x) ^ k * 1) t :=
        ((hasDerivAt_id t).sub_const x).pow (k + 1)
      refine (hpow.const_mul
        (iteratedDeriv (k + 1) f x / (((k + 1).factorial : ℕ) : ℝ))).congr_deriv ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hk1, hfk]
  refine (HasDerivAt.fun_sum fun j hj ↦ hterm j hj).congr_deriv ?_
  rw [sum_range_succ']; simp

private lemma peano_taylor_remainder {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {n : ℕ}
    (hcont : ContinuousWithinAt f I x)
    (hf_diff : ∀ k < n, DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hf_nhd : ∀ k, k + 1 < n → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (iteratedDeriv k f) y)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ h : ℝ, x + h ∈ I → |h| ≤ r →
      |f (x + h) - ∑ j ∈ range (n + 1),
        (iteratedDeriv j f x / (j.factorial : ℝ)) * h ^ j| ≤ η * |h| ^ n := by
  induction n generalizing f I with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, mul_one]
    obtain ⟨r, hr0, hr⟩ := Metric.continuousWithinAt_iff.mp hcont η hη
    refine ⟨r / 2, half_pos hr0, fun h hxI hh ↦ le_of_lt (hr hxI ?_)⟩
    rw [Real.dist_eq, add_sub_cancel_left]; exact lt_of_le_of_lt hh (half_lt_self hr0)
  | succ m ih =>
    have hf0 : DifferentiableAt ℝ f x := by simpa using hf_diff 0 (Nat.zero_lt_succ m)
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, sum_range_succ, range_one, sum_singleton, iteratedDeriv_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, iteratedDeriv_one,
        Nat.factorial_one, pow_one]
      have hev := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hf0.hasDerivAt) η hη
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr0, hr⟩ := hev
      refine ⟨r / 2, half_pos hr0, fun h _ hh ↦ ?_⟩
      by_cases hh0 : h = 0
      · subst hh0; simp
      · have hdist : dist (x + h) x < r := by
          rw [Real.dist_eq, add_sub_cancel_left]; exact lt_of_le_of_lt hh (half_lt_self hr0)
        have hlt := hr hdist (by simp [hh0])
        rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at hlt
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hlt) (abs_nonneg h)
        have habs_eq : |h| * |(f (x + h) - f x) / h - deriv f x| =
            |f (x + h) - (f x + deriv f x * h)| := by
          rw [← abs_mul]; congr 1; field_simp [hh0]; ring
        linarith
    | succ m' =>
      have hg_cont : ContinuousWithinAt (deriv f) Set.univ x := by
        have hd1 : DifferentiableAt ℝ (iteratedDeriv 1 f) x := hf_diff 1 (by omega)
        rw [iteratedDeriv_one] at hd1; exact hd1.continuousAt.continuousWithinAt
      have hg_diff : ∀ k < m' + 1, DifferentiableAt ℝ (iteratedDeriv k (deriv f)) x := fun k hk ↦ by
        rw [← iteratedDeriv_succ']; exact hf_diff (k + 1) (Nat.succ_lt_succ hk)
      have hg_nhd : ∀ k, k + 1 < m' + 1 →
          ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (iteratedDeriv k (deriv f)) y := fun k hk ↦ by
        simp_rw [← iteratedDeriv_succ']; exact hf_nhd (k + 1) (Nat.succ_lt_succ hk)
      obtain ⟨r₁, hr₁0, hr₁⟩ := ih hg_cont hg_diff hg_nhd
      obtain ⟨r₀, hr₀0, hr₀⟩ := Metric.eventually_nhds_iff.mp (by simpa using hf_nhd 0 (by omega))
      let r := min (r₀ / 2) r₁
      refine ⟨r, lt_min (half_pos hr₀0) hr₁0, fun h _ hh ↦ ?_⟩
      let psi : ℝ → ℝ := fun t ↦ f t - ∑ j ∈ range (m' + 1 + 1 + 1),
        (iteratedDeriv j f x / (j.factorial : ℝ)) * (t - x) ^ j
      let psi' : ℝ → ℝ := fun t ↦ deriv f t - ∑ j ∈ range (m' + 1 + 1),
        (iteratedDeriv j (deriv f) x / (j.factorial : ℝ)) * (t - x) ^ j
      have htx_of : ∀ t ∈ Set.uIcc x (x + h), |t - x| ≤ |h| := fun t ht ↦ by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_le]; constructor <;> linarith [abs_nonneg h, le_abs_self h]
        · rw [abs_le]; constructor <;> linarith [neg_abs_le h, abs_nonneg h]
      have hpsi_deriv : ∀ t ∈ Set.uIcc x (x + h),
          HasDerivWithinAt psi (psi' t) (Set.uIcc x (x + h)) t := by
        intro t ht
        have hft : DifferentiableAt ℝ f t := hr₀ (by
          rw [Real.dist_eq]
          exact lt_of_le_of_lt ((htx_of t ht).trans (hh.trans (min_le_left _ _)))
            (half_lt_self hr₀0))
        have hpoly' : HasDerivAt
            (fun s : ℝ ↦ ∑ j ∈ range (m' + 1 + 1 + 1),
              (iteratedDeriv j f x / (j.factorial : ℝ)) * (s - x) ^ j)
            (∑ j ∈ range (m' + 1 + 1),
              (iteratedDeriv j (deriv f) x / (j.factorial : ℝ)) * (t - x) ^ j) t :=
          (taylorPoly_hasDerivAt f x (m' + 1 + 1) t).congr_deriv
            (sum_congr rfl fun j _ ↦ by rw [iteratedDeriv_succ'])
        exact (hft.hasDerivAt.sub hpoly').hasDerivWithinAt
      have hpsi_bound : ∀ t ∈ Set.uIcc x (x + h), ‖psi' t‖ ≤ η * |h| ^ (m' + 1) := by
        intro t ht
        have hstep := hr₁ (t - x) (Set.mem_univ _)
          ((htx_of t ht).trans (hh.trans (min_le_right _ _)))
        rw [add_sub_cancel x t] at hstep; rw [Real.norm_eq_abs]
        exact hstep.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (htx_of t ht) _) (le_of_lt hη))
      have hmvt := (convex_uIcc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hpsi_deriv hpsi_bound Set.left_mem_uIcc Set.right_mem_uIcc
      have hpsix : psi x = 0 := by simp only [psi, sub_self]; rw [sum_range_succ']; simp
      rw [hpsix, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      dsimp only [psi] at hmvt
      simp only [add_sub_cancel_left] at hmvt
      calc |f (x + h) - ∑ j ∈ range (m' + 1 + 1 + 1),
              (iteratedDeriv j f x / (j.factorial : ℝ)) * h ^ j|
          ≤ η * |h| ^ (m' + 1) * |h| := hmvt
        _ = η * |h| ^ (m' + 1 + 1) := by rw [pow_succ]; ring

private lemma integrable_poly_mul_abs_pow {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun ξ : ℝ ↦ |ξ| ^ k) μ) (p : ℝ[X]) (m : ℕ) :
    Integrable (fun ξ : ℝ ↦ |p.eval ξ| * |ξ| ^ m) μ := by
  refine (integrable_finsetSum' (range (p.natDegree + 1)) fun k _ ↦
    (hmom (k + m)).const_mul |p.coeff k|).mono'
    ((p.continuous.aestronglyMeasurable.norm).mul
      ((continuous_abs.pow m).aestronglyMeasurable))
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_pow, abs_abs, Polynomial.eval_eq_sum_range,
    ← abs_pow, ← abs_mul, sum_mul]
  refine (abs_sum_le_sum_abs (fun k ↦ p.coeff k * ξ ^ k * ξ ^ m)
    (range (p.natDegree + 1))).trans (sum_le_sum fun k _ ↦ ?_)
  exact le_of_eq (by simp only [abs_mul, abs_pow, pow_add]; ring)

private lemma integrable_pow_mul_poly {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun ξ : ℝ ↦ |ξ| ^ k) μ) (p : ℝ[X]) (m : ℕ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ m * p.eval ξ) μ :=
  (integrable_poly_mul_abs_pow hmom p m).mono'
    ((continuous_pow m).aestronglyMeasurable.mul p.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm])

private lemma integral_pow_natDegree_mul_eq_div {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun ξ : ℝ ↦ |ξ| ^ k) μ)
    {p : ℝ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (horth : ∀ j < n, ∫ ξ, ξ ^ j * p.eval ξ ∂μ = 0)
    (hh : ∫ ξ, (p.eval ξ) ^ 2 ∂μ ≠ 0) :
    p.leadingCoeff ≠ 0 ∧
      ∫ ξ, ξ ^ n * p.eval ξ ∂μ = (∫ ξ, (p.eval ξ) ^ 2 ∂μ) / p.leadingCoeff := by
  have hsq : ∫ ξ, (p.eval ξ) ^ 2 ∂μ = p.leadingCoeff * ∫ ξ, ξ ^ n * p.eval ξ ∂μ := by
    have hsplit : ∀ ξ : ℝ, (p.eval ξ) ^ 2 =
        p.leadingCoeff * (ξ ^ n * p.eval ξ) +
          ∑ j ∈ range n, p.coeff j * (ξ ^ j * p.eval ξ) := by
      intro ξ
      rw [sq, Polynomial.eval_eq_sum_range, hp_deg, sum_range_succ,
        ← Polynomial.coeff_natDegree, hp_deg, add_mul, add_comm, sum_mul]
      exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hsplit]
    rw [integral_add ((integrable_pow_mul_poly hmom p n).const_mul _)
        (integrable_finsetSum' _ fun j _ ↦ (integrable_pow_mul_poly hmom p j).const_mul _),
      integral_const_mul, integral_finsetSum _ fun j _ ↦
        (integrable_pow_mul_poly hmom p j).const_mul _]
    have hzero : ∑ j ∈ range n, ∫ ξ, p.coeff j * (ξ ^ j * p.eval ξ) ∂μ = 0 :=
      sum_eq_zero fun j hj ↦ by rw [integral_const_mul, horth j (mem_range.mp hj), mul_zero]
    rw [hzero, add_zero]
  have hk : p.leadingCoeff ≠ 0 := fun hk0 ↦ hh (by rw [hsq, hk0, zero_mul])
  exact ⟨hk, by rw [hsq, mul_div_cancel_left₀ _ hk]⟩

private lemma exists_poly_growth_on_closed_interval {f : ℝ → ℝ} {I : Set ℝ}
    (hI_closed : IsClosed I) (hf_cont : ContinuousOn f I)
    (hf_growth : ¬ Bornology.IsBounded I →
      ∃ (C : ℝ) (d : ℕ), ∀ y ∈ I, |f y| ≤ C * (1 + |y| ^ d)) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ y ∈ I, |f y| ≤ C * (1 + |y| ^ d) := by
  by_cases hbdd : Bornology.IsBounded I
  · have hcomp : IsCompact I := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hI_closed, hbdd⟩
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 0, zero_lt_one, fun _ h ↦ False.elim h⟩
    · obtain ⟨y₀, _, hy₀⟩ := hcomp.exists_isMaxOn hne hf_cont.abs
      refine ⟨|f y₀| + 1, 0, by positivity, fun y hy ↦ ?_⟩
      have hle : |f y| ≤ |f y₀| := hy₀ hy
      have hpow : (1 : ℝ) ≤ 1 + |y| ^ 0 := by simp
      nlinarith [abs_nonneg (f y₀)]
  · obtain ⟨C, d, hCd⟩ := hf_growth hbdd
    refine ⟨max C 1, d, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun y hy ↦ ?_⟩
    exact (hCd y hy).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))

private lemma abs_add_mul_pow_le {x ε δ ξ : ℝ} (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (d : ℕ) :
    |x + δ * ξ| ^ d ≤ ∑ j ∈ range (d + 1),
      (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j * |ξ| ^ j := by
  have hxy : |x + δ * ξ| ≤ |x| + ε * |ξ| := by
    calc |x + δ * ξ| ≤ |x| + |δ * ξ| := abs_add_le x (δ * ξ)
      _ = |x| + δ * |ξ| := by rw [abs_mul, abs_of_nonneg hδ0]
      _ ≤ |x| + ε * |ξ| := by gcongr
  calc |x + δ * ξ| ^ d ≤ (|x| + ε * |ξ|) ^ d := pow_le_pow_left₀ (abs_nonneg _) hxy d
    _ = ∑ j ∈ range (d + 1), (ε * |ξ|) ^ j * |x| ^ (d - j) * (d.choose j : ℝ) := by
        rw [add_comm |x|, add_pow]
    _ = ∑ j ∈ range (d + 1), (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j * |ξ| ^ j :=
        sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring

end TaylorAndMomentHelpers

section MainResults

/-- Absolute integrability of $\xi \mapsto f(x + \delta \xi) p_n(\xi)$ with respect to $\mu$
in Theorem 4.1 for $0 \le \delta \le \varepsilon$. -/
theorem integrable_f_shift_mul_poly {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun ξ : ℝ ↦ |ξ| ^ k) μ)
    {p : ℝ[X]} {f : ℝ → ℝ} {I : Set ℝ} {x ε δ : ℝ}
    (hI_closed : IsClosed I)
    (hI_sub : ∀ δ' ∈ Set.Icc (0 : ℝ) ε, ∀ ξ ∈ μ.support, x + δ' * ξ ∈ I)
    (hf_cont : ContinuousOn f I)
    (hf_growth : ¬ Bornology.IsBounded I →
      ∃ (C : ℝ) (d : ℕ), ∀ y ∈ I, |f y| ≤ C * (1 + |y| ^ d))
    (hδ : δ ∈ Set.Icc (0 : ℝ) ε) :
    Integrable (fun ξ : ℝ ↦ f (x + δ * ξ) * p.eval ξ) μ := by
  obtain ⟨C, d, _, hCd⟩ := exists_poly_growth_on_closed_interval hI_closed hf_cont hf_growth
  let B : ℝ → ℝ := fun ξ ↦
    C * |p.eval ξ| + ∑ j ∈ range (d + 1),
      C * (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j * (|p.eval ξ| * |ξ| ^ j)
  have hB_int : Integrable B μ :=
    ((integrable_poly_mul_abs_pow hmom p 0).const_mul C).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp) |>.add
      (integrable_finsetSum' _ fun j _ ↦ (integrable_poly_mul_abs_pow hmom p j).const_mul _)
  refine hB_int.mono' ?_ ?_
  · have hmeas_supp : MeasurableSet μ.support := μ.isClosed_support.measurableSet
    have hcont_supp : ContinuousOn (fun ξ : ℝ ↦ f (x + δ * ξ) * p.eval ξ) μ.support :=
      (hf_cont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun ξ hξ ↦ hI_sub δ hδ ξ hξ).mul p.continuous.continuousOn
    have hae : (fun ξ : ℝ ↦ f (x + δ * ξ) * p.eval ξ) =ᵐ[μ]
        μ.support.indicator (fun ξ : ℝ ↦ f (x + δ * ξ) * p.eval ξ) := by
      filter_upwards [μ.support_mem_ae] with ξ hξ
      simp [Set.indicator_of_mem hξ]
    exact ((aestronglyMeasurable_indicator_iff hmeas_supp).mpr
      (hcont_supp.aestronglyMeasurable hmeas_supp)).congr hae.symm
  · filter_upwards [μ.support_mem_ae] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul]
    have hfy : |f (x + δ * ξ)| ≤ C * (1 + |x + δ * ξ| ^ d) := hCd _ (hI_sub δ hδ ξ hξ)
    have hpow := abs_add_mul_pow_le (x := x) hδ.1 hδ.2 d (ξ := ξ)
    calc |f (x + δ * ξ)| * |p.eval ξ|
        ≤ C * (1 + |x + δ * ξ| ^ d) * |p.eval ξ| := mul_le_mul_of_nonneg_right hfy (abs_nonneg _)
      _ ≤ C * (1 + ∑ j ∈ range (d + 1),
            (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j * |ξ| ^ j) * |p.eval ξ| := by gcongr
      _ = B ξ := by
          simp only [B, mul_add, add_mul, sum_mul, mul_sum]
          exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun _ _ ↦ by ring)

/-- **Theorem 4.1 (`Ufir.tex`, lines 370–382)**:
If $p_n \in \mathbb{R}[X]$ has degree $n$ and is orthogonal to all polynomials of degree $< n$
with respect to a moment measure $\mu$ on $\mathbb{R}$ with
$h_n = \int p_n(\xi)^2\,d\mu(\xi) \ne 0$, and $f : \mathbb{R} \to \mathbb{R}$ is continuous on a
closed interval $I$ containing $x + \delta\,\mathrm{supp}(\mu)$ for $0 \le \delta \le \varepsilon$,
$n$-times differentiable at $x$, and of at most polynomial growth when $I$ is unbounded, then
$\lim_{\delta \to 0^+} D_\delta^n[f](x) = f^{(n)}(x)$. -/
theorem orthogonal_derivative_limit {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun ξ : ℝ ↦ |ξ| ^ k) μ)
    {p : ℝ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (horth : ∀ j < n, ∫ ξ, ξ ^ j * p.eval ξ ∂μ = 0)
    (hh : ∫ ξ, (p.eval ξ) ^ 2 ∂μ ≠ 0)
    {f : ℝ → ℝ} {I : Set ℝ} {x ε : ℝ} (hε : 0 < ε)
    (hI_closed : IsClosed I)
    (hI_sub : ∀ δ ∈ Set.Icc (0 : ℝ) ε, ∀ ξ ∈ μ.support, x + δ * ξ ∈ I)
    (hf_cont : ContinuousOn f I)
    (hf_diff : ∀ k < n, DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hf_nhd : ∀ k, k + 1 < n → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (iteratedDeriv k f) y)
    (hf_growth : ¬ Bornology.IsBounded I →
      ∃ (C : ℝ) (d : ℕ), ∀ y ∈ I, |f y| ≤ C * (1 + |y| ^ d)) :
    Tendsto (orthogonalDerivApprox μ p n f x) (𝓝[>] 0) (𝓝 (iteratedDeriv n f x)) := by
  have hxI : x ∈ I := by
    obtain ⟨ξ₀, hξ₀⟩ := μ.nonempty_support (fun h0 ↦ hh (by rw [h0]; simp))
    simpa using hI_sub 0 ⟨le_rfl, le_of_lt hε⟩ ξ₀ hξ₀
  have hcont_x : ContinuousWithinAt f I x := hf_cont x hxI
  obtain ⟨hk_ne, htop_mom⟩ := integral_pow_natDegree_mul_eq_div hmom hp_deg horth hh
  let rem : ℝ → ℝ := fun h ↦
    f (x + h) - ∑ j ∈ range (n + 1), (iteratedDeriv j f x / (j.factorial : ℝ)) * h ^ j
  let F : ℝ → ℝ → ℝ := fun δ ξ ↦ (rem (δ * ξ) / δ ^ n) * p.eval ξ
  have hrem_int : ∀ δ ∈ Set.Ioc (0 : ℝ) ε, Integrable (F δ) μ := by
    intro δ hδ
    have hf_int := integrable_f_shift_mul_poly (p := p) hmom hI_closed hI_sub hf_cont hf_growth
      ⟨le_of_lt hδ.1, hδ.2⟩
    have hpoly_int : Integrable (fun ξ : ℝ ↦
        (∑ j ∈ range (n + 1), (iteratedDeriv j f x / (j.factorial : ℝ)) * (δ * ξ) ^ j) *
          p.eval ξ) μ := by
      simp_rw [sum_mul]
      refine integrable_finsetSum' _ fun j _ ↦ ?_
      have heq : (fun ξ : ℝ ↦
          (iteratedDeriv j f x / (j.factorial : ℝ)) * (δ * ξ) ^ j * p.eval ξ) =
          (fun ξ : ℝ ↦ ((iteratedDeriv j f x / (j.factorial : ℝ)) * δ ^ j) *
            (ξ ^ j * p.eval ξ)) := by ext ξ; rw [mul_pow]; ring
      rw [heq]; exact (integrable_pow_mul_poly hmom p j).const_mul _
    have hF_eq : F δ = fun ξ : ℝ ↦ (δ ^ n)⁻¹ *
        (f (x + δ * ξ) * p.eval ξ -
          (∑ j ∈ range (n + 1), (iteratedDeriv j f x / (j.factorial : ℝ)) * (δ * ξ) ^ j) *
            p.eval ξ) := by ext ξ; simp only [F, rem, sub_mul, div_eq_mul_inv]; ring
    rw [hF_eq]; exact (hf_int.sub hpoly_int).const_mul _
  obtain ⟨r₁, hr₁0, hr₁⟩ := peano_taylor_remainder hcont_x hf_diff hf_nhd zero_lt_one
  obtain ⟨C, d, _, hCd⟩ := exists_poly_growth_on_closed_interval hI_closed hf_cont hf_growth
  let G : ℝ → ℝ := fun ξ ↦
    |ξ| ^ n * |p.eval ξ| + C * (|ξ| ^ n * |p.eval ξ| / r₁ ^ n) +
      (∑ j ∈ range (n + 1), (|iteratedDeriv j f x| / (j.factorial : ℝ)) * ε ^ j *
        (|ξ| ^ (n + j) * |p.eval ξ| / r₁ ^ n)) +
      (∑ j ∈ range (d + 1), C * (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j *
        (|ξ| ^ (n + j) * |p.eval ξ| / r₁ ^ n))
  have hG_int : Integrable G μ := by
    refine Integrable.add (Integrable.add (Integrable.add
      ((integrable_poly_mul_abs_pow hmom p n).congr (Filter.Eventually.of_forall fun _ ↦ by ring))
      (((integrable_poly_mul_abs_pow hmom p n).const_mul (C / r₁ ^ n)).congr
        (Filter.Eventually.of_forall fun _ ↦ by ring)))
      (integrable_finsetSum' _ fun j _ ↦
        (((integrable_poly_mul_abs_pow hmom p (n + j)).const_mul
          ((|iteratedDeriv j f x| / (j.factorial : ℝ)) * ε ^ j / r₁ ^ n)).congr
          (Filter.Eventually.of_forall fun _ ↦ by ring))))
      (integrable_finsetSum' _ fun j _ ↦
        (((integrable_poly_mul_abs_pow hmom p (n + j)).const_mul
          (C * (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j / r₁ ^ n)).congr
          (Filter.Eventually.of_forall fun _ ↦ by ring)))
  have hF_tendsto_zero : Tendsto (fun δ : ℝ ↦ ∫ ξ, F δ ξ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    convert MeasureTheory.tendsto_integral_filter_of_dominated_convergence G
      (Filter.mem_of_superset (Ioc_mem_nhdsGT hε) fun δ hδ ↦
        (hrem_int δ hδ).aestronglyMeasurable) ?_ hG_int ?_
    · exact (integral_zero ℝ ℝ).symm
    · filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
      filter_upwards [μ.support_mem_ae] with ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hδ.1]
      by_cases hsmall : |δ * ξ| ≤ r₁
      · have h1 := hr₁ (δ * ξ) (hI_sub δ ⟨le_of_lt hδ.1, hδ.2⟩ ξ hξ) hsmall
        rw [one_mul, abs_mul, abs_of_pos hδ.1, mul_pow] at h1
        have hdiv : |rem (δ * ξ)| / δ ^ n ≤ |ξ| ^ n := by
          rw [div_le_iff₀ (pow_pos hδ.1 n)]; linarith
        have hmul1 : |rem (δ * ξ)| / δ ^ n * |p.eval ξ| ≤ |ξ| ^ n * |p.eval ξ| :=
          mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
        have h2 : 0 ≤ C * (|ξ| ^ n * |p.eval ξ| / r₁ ^ n) := by positivity
        have h3 : 0 ≤ ∑ j ∈ range (n + 1), (|iteratedDeriv j f x| / (j.factorial : ℝ)) * ε ^ j *
            (|ξ| ^ (n + j) * |p.eval ξ| / r₁ ^ n) := sum_nonneg fun _ _ ↦ by positivity
        have h4 : 0 ≤ ∑ j ∈ range (d + 1), C * (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j *
            (|ξ| ^ (n + j) * |p.eval ξ| / r₁ ^ n) := sum_nonneg fun _ _ ↦ by positivity
        linarith
      · push Not at hsmall
        have hr1_lt : r₁ < δ * |ξ| := by rwa [abs_mul, abs_of_pos hδ.1] at hsmall
        have hξ_pos : 0 < |ξ| := by
          by_contra hle; push Not at hle
          rw [le_antisymm hle (abs_nonneg _), mul_zero] at hr1_lt; linarith
        have hinv : 1 / δ ≤ |ξ| / r₁ := by rw [div_le_div_iff₀ hδ.1 hr₁0]; linarith
        have hinv_pow : (δ ^ n)⁻¹ ≤ |ξ| ^ n / r₁ ^ n := by
          have hpow := pow_le_pow_left₀ (div_nonneg zero_le_one (le_of_lt hδ.1)) hinv n
          rwa [one_div, inv_pow, div_pow] at hpow
        have hfy : |f (x + δ * ξ)| ≤ C * (1 + |x + δ * ξ| ^ d) :=
          hCd _ (hI_sub δ ⟨le_of_lt hδ.1, hδ.2⟩ ξ hξ)
        have hpow_d := abs_add_mul_pow_le (x := x) (le_of_lt hδ.1) hδ.2 d (ξ := ξ)
        have hrem_le : |rem (δ * ξ)| ≤
            C + (∑ j ∈ range (n + 1),
                (|iteratedDeriv j f x| / (j.factorial : ℝ)) * ε ^ j * |ξ| ^ j) +
              (∑ j ∈ range (d + 1),
                C * (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j * |ξ| ^ j) := by
          have htri : |rem (δ * ξ)| ≤ |f (x + δ * ξ)| +
              ∑ j ∈ range (n + 1), |(iteratedDeriv j f x / (j.factorial : ℝ)) * (δ * ξ) ^ j| :=
            (abs_sub _ _).trans
              (add_le_add_right (abs_sum_le_sum_abs _ (range (n + 1))) _)
          have htail : ∑ j ∈ range (n + 1),
              |(iteratedDeriv j f x / (j.factorial : ℝ)) * (δ * ξ) ^ j| ≤
              ∑ j ∈ range (n + 1),
                (|iteratedDeriv j f x| / (j.factorial : ℝ)) * ε ^ j * |ξ| ^ j :=
            sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_div, Nat.abs_cast, abs_pow, abs_mul,
                abs_of_pos hδ.1, mul_pow, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hδ.1) hδ.2 j)
                  (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))
                (pow_nonneg (abs_nonneg _) j)
          have hf_step : |f (x + δ * ξ)| ≤ C +
              ∑ j ∈ range (d + 1), C * (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j * |ξ| ^ j := by
            calc |f (x + δ * ξ)| ≤ C * (1 + |x + δ * ξ| ^ d) := hfy
              _ ≤ C * (1 + ∑ j ∈ range (d + 1),
                    (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j * |ξ| ^ j) := by gcongr
              _ = C + ∑ j ∈ range (d + 1),
                    C * (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j * |ξ| ^ j := by
                  rw [mul_add, mul_one, mul_sum]
                  exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ ↦ by ring)
          linarith
        have hnonneg0 : 0 ≤ |ξ| ^ n * |p.eval ξ| := by positivity
        calc |rem (δ * ξ)| / δ ^ n * |p.eval ξ|
            = (δ ^ n)⁻¹ * |rem (δ * ξ)| * |p.eval ξ| := by rw [div_eq_mul_inv]; ring
          _ ≤ (|ξ| ^ n / r₁ ^ n) *
                (C + (∑ j ∈ range (n + 1),
                    (|iteratedDeriv j f x| / (j.factorial : ℝ)) * ε ^ j * |ξ| ^ j) +
                  (∑ j ∈ range (d + 1),
                    C * (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j * |ξ| ^ j)) *
                |p.eval ξ| := by gcongr
          _ = C * (|ξ| ^ n * |p.eval ξ| / r₁ ^ n) +
                (∑ j ∈ range (n + 1), (|iteratedDeriv j f x| / (j.factorial : ℝ)) * ε ^ j *
                  (|ξ| ^ (n + j) * |p.eval ξ| / r₁ ^ n)) +
                (∑ j ∈ range (d + 1), C * (d.choose j : ℝ) * |x| ^ (d - j) * ε ^ j *
                  (|ξ| ^ (n + j) * |p.eval ξ| / r₁ ^ n)) := by
              simp only [add_mul, mul_add, sum_mul, mul_sum]
              exact congrArg₂ (· + ·)
                (congrArg₂ (· + ·) (by ring) (sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring))
                (sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring)
          _ ≤ G ξ := by dsimp only [G]; linarith
    · filter_upwards [μ.support_mem_ae] with ξ hξ
      by_cases hξ0 : ξ = 0
      · subst hξ0
        have hF0 : ∀ δ : ℝ, F δ 0 = 0 := fun δ ↦ by
          simp only [F, rem, mul_zero, add_zero]; rw [sum_range_succ']; simp
        simp_rw [hF0]; exact tendsto_const_nhds
      · have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ0
        rw [Metric.tendsto_nhds]; intro η hη
        have hp_bound : 0 < |p.eval ξ| + 1 := by positivity
        obtain ⟨r, hr0, hr⟩ := peano_taylor_remainder hcont_x hf_diff hf_nhd
          (show 0 < η / ((|p.eval ξ| + 1) * |ξ| ^ n) by positivity)
        have hmin_pos : (0 : ℝ) < min ε (r / |ξ|) := lt_min hε (div_pos hr0 hξ_pos)
        filter_upwards [Ioc_mem_nhdsGT hmin_pos] with δ hδ
        rw [Real.dist_eq, sub_zero, abs_mul, abs_div, abs_pow, abs_of_pos hδ.1]
        have hsmall : |δ * ξ| ≤ r := by
          rw [abs_mul, abs_of_pos hδ.1]
          exact (mul_le_mul_of_nonneg_right (hδ.2.trans (min_le_right _ _))
            (le_of_lt hξ_pos)).trans (le_of_eq (div_mul_cancel₀ r (ne_of_gt hξ_pos)))
        have h1 := hr (δ * ξ) (hI_sub δ ⟨le_of_lt hδ.1, hδ.2.trans (min_le_left _ _)⟩ ξ hξ) hsmall
        rw [abs_mul, abs_of_pos hδ.1, mul_pow] at h1
        have hdiv : |rem (δ * ξ)| / δ ^ n ≤ (η / ((|p.eval ξ| + 1) * |ξ| ^ n)) * |ξ| ^ n := by
          rw [div_le_iff₀ (pow_pos hδ.1 n)]; linarith
        have hdiv' : |rem (δ * ξ)| / δ ^ n ≤ η / (|p.eval ξ| + 1) := by
          calc |rem (δ * ξ)| / δ ^ n
              ≤ (η / ((|p.eval ξ| + 1) * |ξ| ^ n)) * |ξ| ^ n := hdiv
            _ = η / (|p.eval ξ| + 1) := by field_simp [pow_ne_zero n (ne_of_gt hξ_pos)]
        calc |rem (δ * ξ)| / δ ^ n * |p.eval ξ|
            ≤ (η / (|p.eval ξ| + 1)) * |p.eval ξ| := mul_le_mul_of_nonneg_right hdiv' (abs_nonneg _)
          _ < (η / (|p.eval ξ| + 1)) * (|p.eval ξ| + 1) :=
              mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
          _ = η := div_mul_cancel₀ η (ne_of_gt hp_bound)
  have hdecomp : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      orthogonalDerivApprox μ p n f x δ =
        iteratedDeriv n f x +
          (p.leadingCoeff * (n.factorial : ℝ) / (∫ ξ, (p.eval ξ) ^ 2 ∂μ)) * ∫ ξ, F δ ξ ∂μ := by
    filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
    have hf_int := integrable_f_shift_mul_poly (p := p) hmom hI_closed hI_sub hf_cont hf_growth
      ⟨le_of_lt hδ.1, hδ.2⟩
    have hpoly_int : ∀ j ∈ range (n + 1),
        Integrable (fun ξ : ℝ ↦
          (iteratedDeriv j f x / (j.factorial : ℝ)) * δ ^ j * (ξ ^ j * p.eval ξ)) μ := fun j _ ↦
      (integrable_pow_mul_poly hmom p j).const_mul _
    have hpoint : ∀ ξ : ℝ, f (x + δ * ξ) * p.eval ξ =
        (∑ j ∈ range (n + 1),
          (iteratedDeriv j f x / (j.factorial : ℝ)) * δ ^ j * (ξ ^ j * p.eval ξ)) +
          δ ^ n * F δ ξ := fun ξ ↦ by
      have hterm_eq : (∑ j ∈ range (n + 1),
          (iteratedDeriv j f x / (j.factorial : ℝ)) * δ ^ j * (ξ ^ j * p.eval ξ)) =
          (∑ j ∈ range (n + 1),
            (iteratedDeriv j f x / (j.factorial : ℝ)) * (δ * ξ) ^ j) * p.eval ξ := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
      rw [hterm_eq]
      simp only [F, rem, ← mul_assoc,
        mul_div_cancel₀ _ (pow_ne_zero n (ne_of_gt hδ.1)), sub_mul, add_sub_cancel]
    have hint_eq : ∫ ξ, f (x + δ * ξ) * p.eval ξ ∂μ =
        (∑ j ∈ range (n + 1),
          (iteratedDeriv j f x / (j.factorial : ℝ)) * δ ^ j * ∫ ξ, ξ ^ j * p.eval ξ ∂μ) +
          δ ^ n * ∫ ξ, F δ ξ ∂μ := by
      simp_rw [hpoint]
      rw [integral_add (integrable_finsetSum' _ hpoly_int) ((hrem_int δ hδ).const_mul (δ ^ n)),
        integral_finsetSum _ hpoly_int, integral_const_mul]
      exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ by rw [integral_const_mul]) rfl
    have hsum_orth : ∑ j ∈ range (n + 1),
        (iteratedDeriv j f x / (j.factorial : ℝ)) * δ ^ j * ∫ ξ, ξ ^ j * p.eval ξ ∂μ =
        (iteratedDeriv n f x / (n.factorial : ℝ)) * δ ^ n *
          ((∫ ξ, (p.eval ξ) ^ 2 ∂μ) / p.leadingCoeff) := by
      rw [sum_range_succ, htop_mom]
      have hlt : ∑ j ∈ range n,
          (iteratedDeriv j f x / (j.factorial : ℝ)) * δ ^ j * ∫ ξ, ξ ^ j * p.eval ξ ∂μ = 0 :=
        sum_eq_zero fun j hj ↦ by rw [horth j (mem_range.mp hj), mul_zero]
      rw [hlt, zero_add]
    rw [orthogonalDerivApprox_def, hint_eq, hsum_orth]
    have hfn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hh, hk_ne, hfn_ne, pow_ne_zero n (ne_of_gt hδ.1)]
  have hlim : Tendsto
      (fun δ : ℝ ↦ iteratedDeriv n f x +
        (p.leadingCoeff * (n.factorial : ℝ) / (∫ ξ, (p.eval ξ) ^ 2 ∂μ)) * ∫ ξ, F δ ξ ∂μ)
      (𝓝[>] 0) (𝓝 (iteratedDeriv n f x)) := by
    simpa using tendsto_const_nhds.add (hF_tendsto_zero.const_mul _)
  exact hlim.congr' (hdecomp.mono fun _ h ↦ h.symm)

end MainResults

end Papers.arxiv_2106_15455

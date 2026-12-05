module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Second Order Transfer
   Equations; and Generalizations to Arbitrary Orders", arXiv:2103.09292,
   https://arxiv.org/abs/2103.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2103_09292.Example3Asymptotics
public import Papers.arxiv_2103_09292.Examples

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Schwartz-Space Regularity of Example 3

This module completes the Schwartz-space analysis of the Gaussian-factor transfer equation from
the unnumbered `Some Examples` section of James David Nixon's preprint *Second Order Transfer
Equations; and Generalizations to Arbitrary Orders* (`arXiv:2103.09292v1`), under standard Lean
axioms.

Building on the real-axis positivity, global real upper bound, and two-sided Gaussian asymptotics
from `Papers.arxiv_2103_09292.Example3Asymptotics`, for any entire left-bounded solution
$y : \mathbb{C} \to \mathbb{C}$ of
$$y(s + k) = \exp\!\bigl(y(s) y(s + 1) \cdots y(s + k - 1) - s^2\bigr)$$
we establish:

1. **Iterated Cauchy estimates on left half-strips** (`example3_cauchy_strip_bound`,
   `example3_left_deriv_bound`): uniform bounds on every derivative $y^{(n)}$ on shrinking left
   half-strips $\{|\mathrm{Im}(s)| < 2^{-n},\, \mathrm{Re}(s) < -J - (1 - 2^{-n})\}$.
2. **Inductive rapid decay of all derivatives** (`RapidDecay`, `example3_rapidDecay_succ`):
   Leibniz differentiation of $y'(x) = y(x) \bigl(P'(x) - 2(x - k)\bigr)$ combined with left-tail
   Cauchy bounds and step-$1$ rightward induction proves $(1 + |x|)^m |y^{(n)}(x)| \le C_{m,n}$ on
   $\mathbb{R}$ for all $m, n \in \mathbb{N}$.
3. **Schwartz-space membership** (`example3_schwartz`, `exists_example3_schwartz_solution`): the
   real restriction $y|_{\mathbb{R}}$ defines an element of `SchwartzMap ℝ ℂ`.

## Main declarations

* `Papers.arxiv_2103_09292.RapidDecay`, `Papers.arxiv_2103_09292.rapidDecay_def`, and
  `Papers.arxiv_2103_09292.rapidDecay_iff`: polynomial-weight rapid decay predicate on
  `ℝ → ℂ`.
* `Papers.arxiv_2103_09292.example3_schwartz`: any left-bounded entire solution of the
  Gaussian-factor transfer equation restricts on `ℝ` to a `SchwartzMap ℝ ℂ`.
* `Papers.arxiv_2103_09292.exists_example3_schwartz_solution`: existence of an entire solution
  whose restriction to `ℝ` is strictly positive, belongs to `SchwartzMap ℝ ℂ`, and satisfies the
  two-sided Gaussian asymptotic on `ℝ` and on an open horizontal strip around `ℝ` (for `1 ≤ k`).

## Source correspondence

* `Some Examples` (`arXiv:2103.09292v1`, lines 394–403): membership of the Gaussian-factor
  transfer solution in the Schwartz space together with its two-sided Gaussian asymptotic.

## Formalization Notes

* In `Some Examples` (`arXiv:2103.09292v1`, line 403), the asymptotic as $\mathrm{Re}(s) \to \pm
  \infty$ is written $e^{(s - k)^2}$ rather than $e^{-(s - k)^2}$ (which is also necessary for the
  claimed Schwartz decay); `exists_example3_schwartz_solution` pairs `SchwartzMap ℝ ℂ` membership
  with the repaired $e^{-(s - k)^2}$ asymptotic on $\mathbb{R}$ and on an open horizontal strip.
-/

public section

open Complex Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2103_09292

/-! ### Rapid decay predicate -/

/-- A function `g : ℝ → ℂ` has **rapid decay** if `(1 + |x|) ^ m * ‖g x‖` is globally bounded on
`ℝ` for every `m : ℕ`. -/
def RapidDecay (g : ℝ → ℂ) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, (1 + |x|) ^ m * ‖g x‖ ≤ C

/-- Definitional equality for `RapidDecay`. -/
theorem rapidDecay_def :
    RapidDecay = fun g : ℝ → ℂ ↦ ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, (1 + |x|) ^ m * ‖g x‖ ≤ C := by
  unfold RapidDecay; rfl

/-- Characterization of `RapidDecay`. -/
@[simp, grind =]
theorem rapidDecay_iff (g : ℝ → ℂ) :
    RapidDecay g ↔ ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, (1 + |x|) ^ m * ‖g x‖ ≤ C := by
  unfold RapidDecay; rfl

/-! ### Iterated Cauchy bounds, rapid decay of derivatives, and Schwartz space -/

private theorem iteratedDeriv_comp_ofReal {y : ℂ → ℂ} (hy : Differentiable ℂ y) (n : ℕ)
    (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ y t) x = iteratedDeriv n y x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv n (fun t : ℝ ↦ y t) =
      fun t : ℝ ↦ iteratedDeriv n y t from funext ih]
    have hdiff_n : Differentiable ℂ (iteratedDeriv n y) :=
      hy.contDiff.differentiable_iteratedDeriv n (WithTop.coe_lt_top _)
    exact ((hdiff_n (x : ℂ)).hasDerivAt.comp_ofReal).deriv

private theorem example3_cauchy_strip_bound {y : ℂ → ℂ} (hy_diff : Differentiable ℂ y)
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) :
    ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, |s.im| < 1 / 2 ^ n →
      s.re < -J - (1 - 1 / 2 ^ n) → ‖iteratedDeriv n y s‖ ≤ M := by
  intro n
  induction n with
  | zero =>
    refine ⟨max δ 0, le_max_right δ 0, fun s hsim hsre ↦ ?_⟩
    rw [iteratedDeriv_zero]
    have him' := abs_lt.mp (by simpa using hsim)
    exact (hy_bd s him'.1 him'.2 (by simpa using hsre)).trans (le_max_left δ 0)
  | succ n ih =>
    obtain ⟨M, hM, hbd⟩ := ih
    let r : ℝ := 1 / 2 ^ (n + 1)
    have hr : 0 < r := by positivity
    refine ⟨2 * M * 2 ^ (n + 1), by positivity, fun c hcim hcre ↦ ?_⟩
    have hdiff_n : Differentiable ℂ (iteratedDeriv n y) :=
      hy_diff.contDiff.differentiable_iteratedDeriv n (WithTop.coe_lt_top _)
    have hball_mem : ∀ w ∈ Metric.ball c r,
        |w.im| < 1 / 2 ^ n ∧ w.re < -J - (1 - 1 / 2 ^ n) := by
      intro w hw
      have hdist : ‖w - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have him_d : |w.im - c.im| < r :=
        lt_of_le_of_lt (by simpa [sub_im] using Complex.abs_im_le_norm (w - c)) hdist
      have hre_d : |w.re - c.re| < r :=
        lt_of_le_of_lt (by simpa [sub_re] using Complex.abs_re_le_norm (w - c)) hdist
      have h2r : 2 * r = 1 / 2 ^ n := by dsimp [r]; rw [pow_succ]; ring
      constructor
      · have htri : |w.im| ≤ |c.im| + |w.im - c.im| := by
          calc
            |w.im| = |c.im + (w.im - c.im)| := by ring_nf
            _ ≤ |c.im| + |w.im - c.im| := abs_add_le _ _
        linarith
      · have hwre : w.re < c.re + r := by linarith [(abs_lt.mp hre_d).2]
        linarith
    have hc_in := hball_mem c (Metric.mem_ball_self hr)
    have hmaps : MapsTo (iteratedDeriv n y) (Metric.ball c r)
        (Metric.closedBall (iteratedDeriv n y c) (2 * M)) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hw_in := hball_mem w hw
      calc
        ‖iteratedDeriv n y w - iteratedDeriv n y c‖
          ≤ ‖iteratedDeriv n y w‖ + ‖iteratedDeriv n y c‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hbd w hw_in.1 hw_in.2) (hbd c hc_in.1 hc_in.2)
        _ = 2 * M := by ring
    have hderiv_le := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff_n.differentiableOn hmaps hr
    rw [iteratedDeriv_succ]
    refine hderiv_le.trans_eq ?_
    dsimp [r]; rw [div_div_eq_mul_div, div_one]

private theorem example3_left_deriv_bound {y : ℂ → ℂ} (hy_diff : Differentiable ℂ y)
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, x < -J - 1 → ‖iteratedDeriv n (fun t : ℝ ↦ y t) x‖ ≤ M := by
  obtain ⟨M, hM, hbd⟩ := example3_cauchy_strip_bound hy_diff hy_bd n
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  rw [iteratedDeriv_comp_ofReal hy_diff n x]
  have him0 : |(x : ℂ).im| = 0 := by simp
  refine hbd (x : ℂ) (by rw [him0]; positivity) ?_
  have hle : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
  simp only [Complex.ofReal_re]
  linarith

private theorem rapidDecay_of_le {g h : ℝ → ℂ} (hh : RapidDecay h) {C₀ : ℝ}
    (hle : ∀ x : ℝ, ‖g x‖ ≤ C₀ * ‖h x‖) : RapidDecay g := by
  rw [rapidDecay_iff] at hh ⊢
  intro m
  obtain ⟨C, hC⟩ := hh m
  refine ⟨max C₀ 0 * max C 0, fun x ↦ ?_⟩
  have h1 : (1 + |x|) ^ m * ‖g x‖ ≤ (1 + |x|) ^ m * (C₀ * ‖h x‖) :=
    mul_le_mul_of_nonneg_left (hle x) (by positivity)
  have h2 : (1 + |x|) ^ m * (C₀ * ‖h x‖) ≤ max C₀ 0 * ((1 + |x|) ^ m * ‖h x‖) := by
    have hp : 0 ≤ (1 + |x|) ^ m * ‖h x‖ := mul_nonneg (by positivity) (norm_nonneg _)
    calc
      (1 + |x|) ^ m * (C₀ * ‖h x‖) = C₀ * ((1 + |x|) ^ m * ‖h x‖) := by ring
      _ ≤ max C₀ 0 * ((1 + |x|) ^ m * ‖h x‖) := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _))
    (le_max_right _ _)))

private theorem rapidDecay_add {g h : ℝ → ℂ} (hg : RapidDecay g) (hh : RapidDecay h) :
    RapidDecay (fun x ↦ g x + h x) := by
  rw [rapidDecay_iff] at hg hh ⊢
  intro m
  obtain ⟨Cg, hCg⟩ := hg m; obtain ⟨Ch, hCh⟩ := hh m
  refine ⟨Cg + Ch, fun x ↦ ?_⟩
  calc
    (1 + |x|) ^ m * ‖g x + h x‖ ≤ (1 + |x|) ^ m * (‖g x‖ + ‖h x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1 + |x|) ^ m * ‖g x‖ + (1 + |x|) ^ m * ‖h x‖ := mul_add _ _ _
    _ ≤ Cg + Ch := add_le_add (hCg x) (hCh x)

private theorem rapidDecay_sub {g h : ℝ → ℂ} (hg : RapidDecay g) (hh : RapidDecay h) :
    RapidDecay (fun x ↦ g x - h x) := by
  rw [rapidDecay_iff] at hg hh ⊢
  intro m
  obtain ⟨Cg, hCg⟩ := hg m; obtain ⟨Ch, hCh⟩ := hh m
  refine ⟨Cg + Ch, fun x ↦ ?_⟩
  calc
    (1 + |x|) ^ m * ‖g x - h x‖ ≤ (1 + |x|) ^ m * (‖g x‖ + ‖h x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ = (1 + |x|) ^ m * ‖g x‖ + (1 + |x|) ^ m * ‖h x‖ := mul_add _ _ _
    _ ≤ Cg + Ch := add_le_add (hCg x) (hCh x)

private theorem rapidDecay_sum {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ I, RapidDecay (f i)) :
    RapidDecay (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction with
  | empty =>
    rw [rapidDecay_iff]; intro m; refine ⟨0, fun x ↦ by simp⟩
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact rapidDecay_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem rapidDecay_mul_polyBound {g h : ℝ → ℂ} (hg : RapidDecay g)
    {p : ℕ} {B : ℝ} (hB : 0 ≤ B) (hh : ∀ x : ℝ, ‖h x‖ ≤ B * (1 + |x|) ^ p) :
    RapidDecay (fun x ↦ g x * h x) := by
  rw [rapidDecay_iff] at hg ⊢
  intro m
  obtain ⟨C, hC⟩ := hg (m + p)
  refine ⟨B * max C 0, fun x ↦ ?_⟩
  have h1 : (1 + |x|) ^ m * ‖g x * h x‖ ≤ (1 + |x|) ^ m * (‖g x‖ * (B * (1 + |x|) ^ p)) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh x) (norm_nonneg _))
      (by positivity)
  have h2 : (1 + |x|) ^ m * (‖g x‖ * (B * (1 + |x|) ^ p)) =
      B * ((1 + |x|) ^ (m + p) * ‖g x‖) := by rw [pow_add]; ring
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) hB)

private theorem rapidDecay_gaussian (k : ℕ) :
    RapidDecay (fun x : ℝ ↦ (Real.exp (-((x - k) ^ 2)) : ℂ)) := by
  rw [rapidDecay_iff]
  intro m
  refine ⟨(2 * (1 + (k : ℝ))) ^ m * (m.factorial * Real.exp 1), fun x ↦ ?_⟩
  have hnorm : ‖(Real.exp (-((x - k) ^ 2)) : ℂ)‖ = Real.exp (-((x - k) ^ 2)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hnorm]
  have hk_abs : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
  have h1 : 1 + |x| ≤ (1 + (k : ℝ)) * (1 + |x - k|) := by
    have htri : |x| ≤ |x - (k : ℝ)| + (k : ℝ) := by
      calc
        |x| = |(x - (k : ℝ)) + (k : ℝ)| := by ring_nf
        _ ≤ |x - (k : ℝ)| + |(k : ℝ)| := abs_add_le _ _
        _ = |x - (k : ℝ)| + (k : ℝ) := by rw [hk_abs]
    have hmul : 0 ≤ (k : ℝ) * |x - (k : ℝ)| := mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)
    nlinarith
  have h2 : 1 + |x - k| ≤ 2 * (1 + (x - k) ^ 2) := by
    have hsq : |x - k| ≤ 1 + (x - k) ^ 2 := by
      nlinarith [sq_nonneg (|x - k| - 1 / 2), sq_abs (x - k)]
    linarith [sq_nonneg (x - k)]
  have hpow : (1 + |x|) ^ m ≤ (2 * (1 + (k : ℝ))) ^ m * (1 + (x - k) ^ 2) ^ m := by
    have hcomb : 1 + |x| ≤ (2 * (1 + (k : ℝ))) * (1 + (x - k) ^ 2) :=
      h1.trans (by nlinarith [show (0 : ℝ) ≤ 1 + (k : ℝ) by positivity])
    calc
      (1 + |x|) ^ m ≤ ((2 * (1 + (k : ℝ))) * (1 + (x - k) ^ 2)) ^ m :=
        pow_le_pow_left₀ (by positivity) hcomb m
      _ = (2 * (1 + (k : ℝ))) ^ m * (1 + (x - k) ^ 2) ^ m := mul_pow _ _ _
  have hfact : (1 + (x - k) ^ 2) ^ m * Real.exp (-((x - k) ^ 2)) ≤ m.factorial * Real.exp 1 := by
    have hp := Real.pow_div_factorial_le_exp (1 + (x - k) ^ 2) (by positivity) m
    have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hpow_le : (1 + (x - k) ^ 2) ^ m ≤ m.factorial * Real.exp (1 + (x - k) ^ 2) := by
      rwa [div_le_iff₀ hm_pos, mul_comm] at hp
    calc
      (1 + (x - k) ^ 2) ^ m * Real.exp (-((x - k) ^ 2))
        ≤ (m.factorial * Real.exp (1 + (x - k) ^ 2)) * Real.exp (-((x - k) ^ 2)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = m.factorial * (Real.exp (1 + (x - k) ^ 2) * Real.exp (-((x - k) ^ 2))) := by ring
      _ = m.factorial * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  calc
    (1 + |x|) ^ m * Real.exp (-((x - k) ^ 2))
      ≤ ((2 * (1 + (k : ℝ))) ^ m * (1 + (x - k) ^ 2) ^ m) * Real.exp (-((x - k) ^ 2)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (2 * (1 + (k : ℝ))) ^ m * ((1 + (x - k) ^ 2) ^ m * Real.exp (-((x - k) ^ 2))) := by ring
    _ ≤ (2 * (1 + (k : ℝ))) ^ m * (m.factorial * Real.exp 1) :=
      mul_le_mul_of_nonneg_left hfact (by positivity)

private theorem contDiff_finset_prod {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ∏ i ∈ I, f i t) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a).mul ih

private theorem bdd_finset_prod_iteratedDeriv {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℂ}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i))
    {n : ℕ} (hf_bdd : ∀ i, ∀ d ≤ n, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖iteratedDeriv d (f i) x‖ ≤ B) :
    ∀ d ≤ n, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : ℝ, ‖iteratedDeriv d (fun t : ℝ ↦ ∏ i ∈ I, f i t) x‖ ≤ B := by
  classical
  induction I using Finset.induction with
  | empty =>
    intro d _
    refine ⟨1, zero_le_one, fun x ↦ ?_⟩
    cases d <;> simp [iteratedDeriv_const]
  | insert a s ha ih =>
    intro d hd
    have hprod_eq : (fun t : ℝ ↦ ∏ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t * ∏ i ∈ s, f i t := by ext t; exact Finset.prod_insert ha
    have hs_smooth := contDiff_finset_prod s hf_smooth
    have hterm : ∀ m ∈ Finset.range (d + 1), ∃ Bm : ℝ, 0 ≤ Bm ∧ ∀ x : ℝ,
        ‖(d.choose m : ℂ) * iteratedDeriv m (f a) x *
          iteratedDeriv (d - m) (fun t : ℝ ↦ ∏ i ∈ s, f i t) x‖ ≤ Bm := by
      intro m hm
      obtain ⟨B₁, hB₁, hbd₁⟩ := hf_bdd a m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hd)
      obtain ⟨B₂, hB₂, hbd₂⟩ := ih (d - m) ((Nat.sub_le d m).trans hd)
      refine ⟨(d.choose m : ℝ) * B₁ * B₂, by positivity, fun x ↦ ?_⟩
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h12 := mul_le_mul (hbd₁ x) (hbd₂ x) (norm_nonneg _) hB₁
      have := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg (α := ℝ) (d.choose m))
      linarith
    choose Bm hBm_nn hBm_bd using hterm
    refine ⟨∑ m ∈ Finset.range (d + 1), (if hm : m ∈ Finset.range (d + 1) then Bm m hm else 0),
      Finset.sum_nonneg (fun m hm ↦ by simp [hm, hBm_nn m hm]), fun x ↦ ?_⟩
    rw [hprod_eq, iteratedDeriv_fun_mul ((hf_smooth a).contDiffAt.of_le (mod_cast le_top))
      (hs_smooth.contDiffAt.of_le (mod_cast le_top))]
    calc
      ‖∑ m ∈ Finset.range (d + 1), (d.choose m : ℂ) * iteratedDeriv m (f a) x *
          iteratedDeriv (d - m) (fun t : ℝ ↦ ∏ i ∈ s, f i t) x‖
        ≤ ∑ m ∈ Finset.range (d + 1), ‖(d.choose m : ℂ) * iteratedDeriv m (f a) x *
            iteratedDeriv (d - m) (fun t : ℝ ↦ ∏ i ∈ s, f i t) x‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (d + 1),
            (if hm : m ∈ Finset.range (d + 1) then Bm m hm else 0) :=
          Finset.sum_le_sum fun m hm ↦ by simpa [hm] using hBm_bd m hm x

private theorem iteratedDeriv_finset_prod_succ {ι : Type*}
    (I : Finset ι) {f : ι → ℝ → ℂ} (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i))
    {n : ℕ} (hf_bdd : ∀ i, ∀ d ≤ n, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖iteratedDeriv d (f i) x‖ ≤ B) :
    ∃ R : ℝ → ℂ, (∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖R x‖ ≤ B) ∧
      ∀ x : ℝ, ∀ [DecidableEq ι], iteratedDeriv (n + 1) (fun t : ℝ ↦ ∏ i ∈ I, f i t) x =
        (∑ i ∈ I, (∏ j ∈ I.erase i, f j x) * iteratedDeriv (n + 1) (f i) x) + R x := by
  classical
  induction I using Finset.induction with
  | empty =>
    refine ⟨0, ⟨0, le_rfl, fun x ↦ by simp⟩, fun x _ ↦ ?_⟩
    simp [iteratedDeriv_const]
  | insert a s ha ih =>
    obtain ⟨R_s, ⟨B_s, hBs_nn, hRs_bd⟩, hRs_eq⟩ := ih
    obtain ⟨B_a, hBa_nn, hfa_bd⟩ := hf_bdd a 0 (Nat.zero_le n)
    have hfa_bd' : ∀ x : ℝ, ‖f a x‖ ≤ B_a := fun x ↦ by
      simpa [iteratedDeriv_zero] using hfa_bd x
    have hs_smooth := contDiff_finset_prod s hf_smooth
    have hmid_bdd : ∀ m ∈ Finset.range n, ∃ Bm : ℝ, 0 ≤ Bm ∧ ∀ x : ℝ,
        ‖((n + 1).choose (m + 1) : ℂ) * iteratedDeriv (m + 1) (f a) x *
          iteratedDeriv (n - m) (fun t : ℝ ↦ ∏ i ∈ s, f i t) x‖ ≤ Bm := by
      intro m hm
      have hm_lt : m < n := Finset.mem_range.mp hm
      obtain ⟨B₁, hB₁, hbd₁⟩ := hf_bdd a (m + 1) (Nat.succ_le_of_lt hm_lt)
      obtain ⟨B₂, hB₂, hbd₂⟩ :=
        bdd_finset_prod_iteratedDeriv s hf_smooth hf_bdd (n - m) (Nat.sub_le n m)
      refine ⟨((n + 1).choose (m + 1) : ℝ) * B₁ * B₂, by positivity, fun x ↦ ?_⟩
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h12 := mul_le_mul (hbd₁ x) (hbd₂ x) (norm_nonneg _) hB₁
      have := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg (α := ℝ) ((n + 1).choose (m + 1)))
      linarith
    choose Bm hBm_nn hBm_bd using hmid_bdd
    let R_new : ℝ → ℂ := fun x ↦
      f a x * R_s x + ∑ m ∈ Finset.range n,
        ((n + 1).choose (m + 1) : ℂ) * iteratedDeriv (m + 1) (f a) x *
          iteratedDeriv (n - m) (fun t : ℝ ↦ ∏ i ∈ s, f i t) x
    refine ⟨R_new, ⟨B_a * B_s + ∑ m ∈ Finset.range n,
      (if hm : m ∈ Finset.range n then Bm m hm else 0), ?_, fun x ↦ ?_⟩, fun x instDec ↦ ?_⟩
    · exact add_nonneg (mul_nonneg hBa_nn hBs_nn)
        (Finset.sum_nonneg fun m hm ↦ by simp [hm, hBm_nn m hm])
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul (hfa_bd' x) (hRs_bd x) (norm_nonneg _) hBa_nn
      · exact (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun m hm ↦ by simpa [hm] using hBm_bd m hm x)
    · have hdec : instDec = Classical.decEq ι := Subsingleton.elim _ _
      subst hdec
      have hprod_eq : (fun t : ℝ ↦ ∏ i ∈ insert a s, f i t) =
          fun t : ℝ ↦ f a t * ∏ i ∈ s, f i t := by ext t; exact Finset.prod_insert ha
      rw [hprod_eq, iteratedDeriv_fun_mul ((hf_smooth a).contDiffAt.of_le (mod_cast le_top))
        (hs_smooth.contDiffAt.of_le (mod_cast le_top))]
      have hsum_split :
          ∑ m ∈ Finset.range (n + 2), ((n + 1).choose m : ℂ) * iteratedDeriv m (f a) x *
            iteratedDeriv (n + 1 - m) (fun t : ℝ ↦ ∏ i ∈ s, f i t) x =
          (∏ j ∈ s, f j x) * iteratedDeriv (n + 1) (f a) x +
            f a x * iteratedDeriv (n + 1) (fun t : ℝ ↦ ∏ i ∈ s, f i t) x +
            ∑ m ∈ Finset.range n, ((n + 1).choose (m + 1) : ℂ) * iteratedDeriv (m + 1) (f a) x *
              iteratedDeriv (n - m) (fun t : ℝ ↦ ∏ i ∈ s, f i t) x := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self,
          Nat.sub_zero, iteratedDeriv_zero, Nat.succ_sub_succ_eq_sub]
        ring
      rw [hsum_split, hRs_eq x, Finset.sum_insert ha, Finset.erase_insert ha, mul_add,
        Finset.mul_sum]
      have hcongr : ∑ i ∈ s, f a x * ((∏ j ∈ s.erase i, f j x) * iteratedDeriv (n + 1) (f i) x) =
          ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, f j x) * iteratedDeriv (n + 1) (f i) x := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
        have hnot_er : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hai, Finset.prod_insert hnot_er, mul_assoc]
      rw [hcongr]
      dsimp only [R_new]; ring

private theorem linear_iteratedDeriv_polyBound (k d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : ℝ, ‖iteratedDeriv d (fun t : ℝ ↦ (2 : ℂ) * ((t : ℂ) - k)) x‖ ≤ B * (1 + |x|) := by
  let lin : ℝ → ℂ := fun t ↦ (2 : ℂ) * ((t : ℂ) - k)
  have hk_abs : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
  rcases d with _ | _ | d
  · refine ⟨2 * (1 + (k : ℝ)), by positivity, fun x ↦ ?_⟩
    rw [iteratedDeriv_zero]
    calc
      ‖(2 : ℂ) * ((x : ℂ) - k)‖ = 2 * ‖((x - (k : ℝ) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_ofNat]; congr 1; push_cast; ring_nf
      _ = 2 * |x - (k : ℝ)| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * (|x| + (k : ℝ)) := by
        have htri : |x - (k : ℝ)| ≤ |x| + (k : ℝ) := by
          calc
            |x - (k : ℝ)| ≤ |x| + |-(k : ℝ)| := abs_add_le _ _
            _ = |x| + (k : ℝ) := by rw [abs_neg, hk_abs]
        linarith
      _ ≤ 2 * (1 + (k : ℝ)) * (1 + |x|) := by
        nlinarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) k]
  · refine ⟨2, by norm_num, fun x ↦ ?_⟩
    have hderiv : deriv lin x = 2 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - k) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (k : ℂ)
      exact (hd1.const_mul (2 : ℂ)).deriv.trans (mul_one 2)
    rw [iteratedDeriv_one, hderiv, Complex.norm_ofNat]
    linarith [abs_nonneg x]
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hderiv : deriv lin = fun _ ↦ (2 : ℂ) := by
      ext t
      have hd1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) - k) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (k : ℂ)
      exact (hd1.const_mul (2 : ℂ)).deriv.trans (mul_one 2)
    have hderiv2 : deriv (deriv lin) = 0 := by rw [hderiv]; ext t; simp
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv2]
    have hzero : iteratedDeriv d (0 : ℝ → ℂ) x = 0 := by cases d <;> simp
    rw [hzero, norm_zero]
    exact mul_nonneg le_rfl (by positivity)

private theorem example3_rapidDecay_succ {k n : ℕ} {y : ℂ → ℂ}
    (hy_diff : Differentiable ℂ y)
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ)
    (ih : ∀ d ≤ n, RapidDecay (iteratedDeriv d (fun t : ℝ ↦ y t))) :
    RapidDecay (iteratedDeriv (n + 1) (fun t : ℝ ↦ y t)) := by
  let u : ℝ → ℂ := fun t ↦ y t
  have hu_smooth : ContDiff ℝ ∞ u :=
    ((hy_diff.contDiff (n := ∞)).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  let P : ℝ → ℂ := fun t ↦ ∏ i : Fin k, u (t - k + i)
  let lin : ℝ → ℂ := fun t ↦ (2 : ℂ) * ((t : ℂ) - k)
  let Q : ℝ → ℂ := fun t ↦ deriv P t - lin t
  have hP_smooth : ContDiff ℝ ∞ P := contDiff_finset_prod Finset.univ
    (fun i ↦ hu_smooth.comp ((contDiff_id.sub contDiff_const).add contDiff_const))
  have hlin_smooth : ContDiff ℝ ∞ lin :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff).sub contDiff_const)
  have hQ_smooth : ContDiff ℝ ∞ Q :=
    ((hP_smooth.iterate_deriv 1).of_le (by simp)).sub hlin_smooth
  have hu_deriv : deriv u = fun t ↦ u t * Q t := by
    ext x
    have hu_back : ∀ t : ℝ, u t = Complex.exp (P t - ((t : ℂ) - k) ^ 2) := by
      intro t
      have hb := hy_eq ((t : ℂ) - k)
      simp only [sub_add_cancel] at hb
      dsimp only [u, P]; rw [hb]; congr 2
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast; ring_nf
    have hP_diff : DifferentiableAt ℝ P x :=
      (hP_smooth.differentiable (by simp)).differentiableAt
    have hsq_deriv : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - k) ^ 2) (lin x) x := by
      simpa [lin, mul_comm, mul_assoc] using
        (((hasDerivAt_id (x : ℂ)).sub_const (k : ℂ)).pow 2).comp_ofReal
    have hexp_deriv := (hP_diff.hasDerivAt.fun_sub hsq_deriv).cexp
    simpa only [← hu_back] using hexp_deriv.deriv
  have hf_bdd_i : ∀ i : Fin k, ∀ d ≤ n, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : ℝ, ‖iteratedDeriv d (fun t : ℝ ↦ u (t - k + i)) x‖ ≤ B := by
    intro i d hd
    have hshift_eq : (fun t : ℝ ↦ u (t - k + i)) = fun t : ℝ ↦ u (t + ((i : ℝ) - k)) := by
      ext t; ring_nf
    obtain ⟨C, hC⟩ := (rapidDecay_iff _).mp (ih d hd) 0
    refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
    rw [hshift_eq, iteratedDeriv_comp_add_const]
    simpa using (hC (x + ((i : ℝ) - k))).trans (le_max_left C 0)
  have hf_sm_i : ∀ i : Fin k, ContDiff ℝ ∞ (fun t : ℝ ↦ u (t - k + i)) :=
    fun i ↦ hu_smooth.comp ((contDiff_id.sub contDiff_const).add contDiff_const)
  have hP_bdd_le := bdd_finset_prod_iteratedDeriv Finset.univ hf_sm_i hf_bdd_i
  obtain ⟨R_P, ⟨B_RP, hBRP_nn, hRP_bd⟩, hRP_eq⟩ :=
    iteratedDeriv_finset_prod_succ Finset.univ hf_sm_i hf_bdd_i
  have hu0_rapid : RapidDecay u := by
    simpa only [iteratedDeriv_zero] using ih 0 (Nat.zero_le n)
  have hR_P_rapid : RapidDecay (fun x ↦ u x * R_P x) :=
    rapidDecay_mul_polyBound (p := 0) hu0_rapid hBRP_nn
      (fun x ↦ by simpa [pow_zero, mul_one] using hRP_bd x)
  have hdp_smooth : ContDiff ℝ ∞ (deriv P) := by
    simpa only [Function.iterate_one] using (hP_smooth.iterate_deriv 1).of_le (by simp)
  have hmid_rapid : ∀ j ∈ Finset.Ico 1 (n + 1),
      RapidDecay (fun x ↦ (n.choose j : ℂ) * iteratedDeriv j u x * iteratedDeriv (n - j) Q x) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hQ_sub : iteratedDeriv (n - j) Q =
        fun x ↦ iteratedDeriv (n - j + 1) P x - iteratedDeriv (n - j) lin x := by
      ext x; dsimp only [Q]
      rw [iteratedDeriv_fun_sub ((hdp_smooth.of_le (by simp)).contDiffAt)
        ((hlin_smooth.of_le (by simp)).contDiffAt), ← iteratedDeriv_succ']
    obtain ⟨BP, hBP_nn, hBP_bd⟩ := hP_bdd_le (n - j + 1) (by omega)
    obtain ⟨BL, hBL_nn, hBL_bd⟩ := linear_iteratedDeriv_polyBound k (n - j)
    have hQ_poly : ∀ x : ℝ, ‖iteratedDeriv (n - j) Q x‖ ≤ (BP + BL) * (1 + |x|) ^ 1 := by
      intro x
      rw [hQ_sub, pow_one]
      have hge1 : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
      calc
        ‖iteratedDeriv (n - j + 1) P x - iteratedDeriv (n - j) lin x‖
          ≤ ‖iteratedDeriv (n - j + 1) P x‖ + ‖iteratedDeriv (n - j) lin x‖ := norm_sub_le _ _
        _ ≤ BP + BL * (1 + |x|) := add_le_add (hBP_bd x) (hBL_bd x)
        _ ≤ (BP + BL) * (1 + |x|) := by nlinarith
    have hterm := rapidDecay_mul_polyBound (ih j hjn) (add_nonneg hBP_nn hBL_nn) hQ_poly
    exact rapidDecay_of_le hterm (C₀ := (n.choose j : ℝ)) fun x ↦ by
      rw [mul_assoc, norm_mul, norm_mul, Complex.norm_natCast]
  obtain ⟨BLn, hBLn_nn, hBLn_bd⟩ := linear_iteratedDeriv_polyBound k n
  have hu_lin_rapid : RapidDecay (fun x ↦ u x * iteratedDeriv n lin x) :=
    rapidDecay_mul_polyBound (p := 1) hu0_rapid hBLn_nn
      (fun x ↦ by rw [pow_one]; exact hBLn_bd x)
  let R_full : ℝ → ℂ := fun x ↦
    (u x * R_P x - u x * iteratedDeriv n lin x) +
      ∑ j ∈ Finset.Ico 1 (n + 1),
        (n.choose j : ℂ) * iteratedDeriv j u x * iteratedDeriv (n - j) Q x
  have hR_full_rapid : RapidDecay R_full :=
    rapidDecay_add (rapidDecay_sub hR_P_rapid hu_lin_rapid) (rapidDecay_sum _ hmid_rapid)
  let w : Fin k → ℝ → ℂ := fun i x ↦ u x * ∏ j ∈ Finset.univ.erase i, u (x - k + j)
  have hdecomp : ∀ x : ℝ, iteratedDeriv (n + 1) u x =
      (∑ i : Fin k, w i x * iteratedDeriv (n + 1) u (x - k + i)) + R_full x := by
    intro x
    conv_lhs =>
      rw [iteratedDeriv_succ', hu_deriv, iteratedDeriv_fun_mul
        ((hu_smooth.of_le (by simp)).contDiffAt) ((hQ_smooth.of_le (by simp)).contDiffAt)]
    have hsum_split :
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * iteratedDeriv j u x *
          iteratedDeriv (n - j) Q x =
        u x * iteratedDeriv n Q x + ∑ j ∈ Finset.Ico 1 (n + 1),
          (n.choose j : ℂ) * iteratedDeriv j u x * iteratedDeriv (n - j) Q x := by
      rw [Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one, one_mul,
        iteratedDeriv_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_comm 1 j]
    have hQn : iteratedDeriv n Q x = iteratedDeriv (n + 1) P x - iteratedDeriv n lin x := by
      dsimp only [Q]
      rw [iteratedDeriv_fun_sub ((hdp_smooth.of_le (by simp)).contDiffAt)
        ((hlin_smooth.of_le (by simp)).contDiffAt), ← iteratedDeriv_succ']
    have hderiv_shift : ∀ i : Fin k,
        iteratedDeriv (n + 1) (fun t : ℝ ↦ u (t - k + i)) x =
          iteratedDeriv (n + 1) u (x - k + i) := fun i ↦ by
      have hshift_eq : (fun t : ℝ ↦ u (t - k + i)) = fun t : ℝ ↦ u (t + ((i : ℝ) - k)) := by
        ext t; congr 1; ring
      rw [hshift_eq, iteratedDeriv_comp_add_const]
      dsimp only; congr 1; ring
    rw [hsum_split, hQn, hRP_eq x, mul_sub, mul_add, Finset.mul_sum]
    have hcongr : ∑ i : Fin k, u x * ((∏ j ∈ Finset.univ.erase i, u (x - k + j)) *
        iteratedDeriv (n + 1) (fun t : ℝ ↦ u (t - k + i)) x) =
        ∑ i : Fin k, w i x * iteratedDeriv (n + 1) u (x - k + i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hderiv_shift i]; dsimp only [w]; ring
    rw [hcongr]; dsimp only [R_full]; ring
  rw [rapidDecay_iff]
  intro m
  obtain ⟨C₀, hC₀⟩ := (rapidDecay_iff _).mp hu0_rapid 0
  let M₀ : ℝ := max C₀ 1
  have hu_bd : ∀ t : ℝ, ‖u t‖ ≤ M₀ := fun t ↦ by
    have := hC₀ t; simp only [pow_zero, one_mul] at this
    exact this.trans (le_max_left C₀ 1)
  obtain ⟨C₁, hC₁⟩ := (rapidDecay_iff _).mp hu0_rapid 1
  let C₁' : ℝ := max C₁ 0
  have hu_dec1 : ∀ t : ℝ, (1 + |t|) * ‖u t‖ ≤ C₁' := fun t ↦ by
    have h1 := hC₁ t; rw [pow_one] at h1
    exact h1.trans (le_max_left C₁ 0)
  have hprod_erase_bd : ∀ i : Fin k, ∀ x : ℝ,
      ‖∏ j ∈ Finset.univ.erase i, u (x - k + j)‖ ≤ M₀ ^ k := fun i x ↦ by
    calc
      ‖∏ j ∈ Finset.univ.erase i, u (x - k + j)‖ = ∏ j ∈ Finset.univ.erase i, ‖u (x - k + j)‖ :=
        norm_prod _ _
      _ ≤ ∏ _j ∈ Finset.univ.erase i, M₀ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hu_bd _)
      _ = M₀ ^ (Finset.univ.erase i).card := by simp
      _ ≤ M₀ ^ k := pow_le_pow_right₀ (le_max_right C₀ 1)
        ((Finset.card_erase_le).trans (by simp))
  have hw_rapid : ∀ i : Fin k, RapidDecay (w i) := fun i ↦
    rapidDecay_mul_polyBound (p := 0) hu0_rapid
      (by positivity : 0 ≤ M₀ ^ k) (fun x ↦ by simpa [pow_zero, mul_one] using hprod_erase_bd i x)
  have hCw : ∀ i : Fin k, ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ x : ℝ, (1 + |x|) ^ m * ‖w i x‖ ≤ Cw := fun i ↦ by
    obtain ⟨Cw, hCw⟩ := (rapidDecay_iff _).mp (hw_rapid i) m
    exact ⟨max Cw 0, le_max_right Cw 0, fun x ↦ (hCw x).trans (le_max_left Cw 0)⟩
  choose Cw hCw_nn hCw_bd using hCw
  obtain ⟨CR', hCR'⟩ := (rapidDecay_iff _).mp hR_full_rapid m
  let CR : ℝ := max CR' 0
  have hCR_nn : 0 ≤ CR := le_max_right CR' 0
  have hCR_bd : ∀ x : ℝ, (1 + |x|) ^ m * ‖R_full x‖ ≤ CR :=
    fun x ↦ (hCR' x).trans (le_max_left CR' 0)
  obtain ⟨Mc, hMc_nn, hMc_bd⟩ := example3_left_deriv_bound hy_diff hy_bd (n + 1)
  let C_left : ℝ := (∑ i : Fin k, Cw i * Mc) + CR
  have hleft_bd : ∀ x : ℝ, x < -J - 1 →
      (1 + |x|) ^ m * ‖iteratedDeriv (n + 1) u x‖ ≤ C_left := by
    intro x hx
    rw [hdecomp x]
    have htri : ‖(∑ i : Fin k, w i x * iteratedDeriv (n + 1) u (x - k + i)) + R_full x‖ ≤
        (∑ i : Fin k, ‖w i x‖ * ‖iteratedDeriv (n + 1) u (x - k + i)‖) + ‖R_full x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      calc
        ‖∑ i : Fin k, w i x * iteratedDeriv (n + 1) u (x - k + i)‖
          ≤ ∑ i : Fin k, ‖w i x * iteratedDeriv (n + 1) u (x - k + i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin k, ‖w i x‖ * ‖iteratedDeriv (n + 1) u (x - k + i)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ norm_mul _ _
    calc
      (1 + |x|) ^ m * ‖(∑ i : Fin k, w i x * iteratedDeriv (n + 1) u (x - k + i)) + R_full x‖
        ≤ (1 + |x|) ^ m * ((∑ i : Fin k, ‖w i x‖ *
            ‖iteratedDeriv (n + 1) u (x - k + i)‖) + ‖R_full x‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (∑ i : Fin k, ((1 + |x|) ^ m * ‖w i x‖) *
            ‖iteratedDeriv (n + 1) u (x - k + i)‖) + (1 + |x|) ^ m * ‖R_full x‖ := by
          rw [mul_add, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ (∑ i : Fin k, Cw i * Mc) + CR := by
          refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (hCR_bd x)
          have hxi : x - k + i < -J - 1 := by
            have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
            linarith
          exact mul_le_mul (hCw_bd i x) (hMc_bd (x - k + i) hxi) (norm_nonneg _) (hCw_nn i)
  let K_w : ℝ := (k : ℝ) * C₁' * M₀ ^ k
  let X₁ : ℝ := max (2 * (k : ℝ)) (max 1 (2 * (2 : ℝ) ^ m * K_w))
  have hcomp_cont : Continuous (fun x : ℝ ↦ (1 + |x|) ^ m * ‖iteratedDeriv (n + 1) u x‖) :=
    ((continuous_const.add continuous_abs).pow m).mul
      (hu_smooth.continuous_iteratedDeriv (n + 1) (by simp)).norm
  let b_hi : ℝ := max (-J - 1) X₁
  obtain ⟨x_mid, _, hx_mid⟩ := isCompact_Icc.exists_isMaxOn
    (⟨-J - 1, le_rfl, le_max_left _ _⟩ : (Set.Icc (-J - 1) b_hi).Nonempty) hcomp_cont.continuousOn
  let C_mid : ℝ := (1 + |x_mid|) ^ m * ‖iteratedDeriv (n + 1) u x_mid‖
  let B : ℝ := max C_left (max C_mid (2 * CR))
  have hle_X1 : ∀ x : ℝ, x ≤ X₁ → (1 + |x|) ^ m * ‖iteratedDeriv (n + 1) u x‖ ≤ B := by
    intro x hx
    by_cases hlt : x < -J - 1
    · exact (hleft_bd x hlt).trans (le_max_left _ _)
    · exact (hx_mid ⟨by linarith, hx.trans (le_max_right _ _)⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  have hw_sum_le : ∀ x : ℝ, X₁ < x → ∑ i : Fin k, ‖w i x‖ ≤ 1 / (2 * (2 : ℝ) ^ m) := by
    intro x hx
    have hx_pos : 0 < 1 + |x| := by positivity
    have hwi : ∀ i : Fin k, (1 + |x|) * ‖w i x‖ ≤ C₁' * M₀ ^ k := fun i ↦ by
      have h1 : ‖w i x‖ ≤ ‖u x‖ * M₀ ^ k := by
        dsimp only [w]; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hprod_erase_bd i x) (norm_nonneg _)
      calc
        (1 + |x|) * ‖w i x‖ ≤ (1 + |x|) * (‖u x‖ * M₀ ^ k) :=
          mul_le_mul_of_nonneg_left h1 hx_pos.le
        _ = ((1 + |x|) * ‖u x‖) * M₀ ^ k := by ring
        _ ≤ C₁' * M₀ ^ k := mul_le_mul_of_nonneg_right (hu_dec1 x) (by positivity)
    have hsum_mul : (1 + |x|) * (∑ i : Fin k, ‖w i x‖) ≤ K_w := by
      rw [Finset.mul_sum]
      calc
        ∑ i : Fin k, (1 + |x|) * ‖w i x‖ ≤ ∑ _i : Fin k, C₁' * M₀ ^ k :=
          Finset.sum_le_sum fun i _ ↦ hwi i
        _ = K_w := by simp [K_w]; ring
    have hX1_ge_w : 2 * (2 : ℝ) ^ m * K_w ≤ X₁ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hX1_ge1 : 1 ≤ X₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hx_ge : 2 * (2 : ℝ) ^ m * K_w ≤ 1 + |x| := by
      rw [abs_of_pos (lt_of_le_of_lt (by linarith) hx)]; linarith
    have hden_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ m := by positivity
    have hdiv1 : ∑ i : Fin k, ‖w i x‖ ≤ K_w / (1 + |x|) := (le_div_iff₀ hx_pos).mpr (by linarith)
    have hprod_le : (∑ i : Fin k, ‖w i x‖) * (2 * (2 : ℝ) ^ m) ≤ 1 := by
      calc
        (∑ i : Fin k, ‖w i x‖) * (2 * (2 : ℝ) ^ m)
          ≤ (K_w / (1 + |x|)) * (2 * (2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right hdiv1 hden_pos.le
        _ = (2 * (2 : ℝ) ^ m * K_w) / (1 + |x|) := by ring
        _ ≤ (1 + |x|) / (1 + |x|) := div_le_div_of_nonneg_right hx_ge hx_pos.le
        _ = 1 := div_self hx_pos.ne'
    exact (le_div_iff₀ hden_pos).mpr hprod_le
  have hstep : ∀ p : ℕ, ∀ x : ℝ, x ≤ X₁ + p →
      (1 + |x|) ^ m * ‖iteratedDeriv (n + 1) u x‖ ≤ B := by
    intro p
    induction p with
    | zero => intro x hx; exact hle_X1 x (by simpa using hx)
    | succ p ihp =>
      intro x hxp
      by_cases hx_le : x ≤ X₁
      · exact hle_X1 x hx_le
      · have hx_gt : X₁ < x := lt_of_not_ge hx_le
        have hX1_ge2k : 2 * (k : ℝ) ≤ X₁ := le_max_left _ _
        have hX1_ge1 : 1 ≤ X₁ := le_trans (le_max_left _ _) (le_max_right _ _)
        have hx_pos : 0 < x := lt_of_le_of_lt (by linarith) hx_gt
        have hterm_bd : ∀ i : Fin k,
            (1 + |x|) ^ m * ‖iteratedDeriv (n + 1) u (x - k + i)‖ ≤ (2 : ℝ) ^ m * B := by
          intro i
          have hxi_nn : 0 ≤ x - k + i := by linarith [Nat.cast_nonneg (α := ℝ) i]
          have h12 : 1 + |x| ≤ 2 * (1 + |x - k + i|) := by
            rw [abs_of_pos hx_pos, abs_of_nonneg hxi_nn]; linarith [Nat.cast_nonneg (α := ℝ) i]
          have hpow_shift : (1 + |x|) ^ m ≤ (2 : ℝ) ^ m * (1 + |x - k + i|) ^ m :=
            (pow_le_pow_left₀ (by positivity) h12 m).trans_eq (mul_pow _ _ _)
          have hxi_le : x - k + i ≤ X₁ + p := by
            have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
            push_cast at hxp; linarith
          calc
            (1 + |x|) ^ m * ‖iteratedDeriv (n + 1) u (x - k + i)‖
              ≤ ((2 : ℝ) ^ m * (1 + |x - k + i|) ^ m) * ‖iteratedDeriv (n + 1) u (x - k + i)‖ :=
                mul_le_mul_of_nonneg_right hpow_shift (norm_nonneg _)
            _ = (2 : ℝ) ^ m * ((1 + |x - k + i|) ^ m * ‖iteratedDeriv (n + 1) u (x - k + i)‖) := by
              ring
            _ ≤ (2 : ℝ) ^ m * B := mul_le_mul_of_nonneg_left (ihp _ hxi_le) (by positivity)
        rw [hdecomp x]
        have htri : ‖(∑ i : Fin k, w i x * iteratedDeriv (n + 1) u (x - k + i)) + R_full x‖ ≤
            (∑ i : Fin k, ‖w i x‖ * ‖iteratedDeriv (n + 1) u (x - k + i)‖) + ‖R_full x‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          calc
            ‖∑ i : Fin k, w i x * iteratedDeriv (n + 1) u (x - k + i)‖
              ≤ ∑ i : Fin k, ‖w i x * iteratedDeriv (n + 1) u (x - k + i)‖ := norm_sum_le _ _
            _ = ∑ i : Fin k, ‖w i x‖ * ‖iteratedDeriv (n + 1) u (x - k + i)‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ norm_mul _ _
        have hsum_bd : ∑ i : Fin k, ‖w i x‖ *
            ((1 + |x|) ^ m * ‖iteratedDeriv (n + 1) u (x - k + i)‖) ≤ B / 2 := by
          calc
            ∑ i : Fin k, ‖w i x‖ * ((1 + |x|) ^ m * ‖iteratedDeriv (n + 1) u (x - k + i)‖)
              ≤ ∑ i : Fin k, ‖w i x‖ * ((2 : ℝ) ^ m * B) :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm_bd i) (norm_nonneg _)
            _ = (∑ i : Fin k, ‖w i x‖) * ((2 : ℝ) ^ m * B) := by rw [← Finset.sum_mul]
            _ ≤ (1 / (2 * (2 : ℝ) ^ m)) * ((2 : ℝ) ^ m * B) := by
                have hB_nn : 0 ≤ B :=
                  (by positivity : 0 ≤ 2 * CR).trans ((le_max_right _ _).trans (le_max_right _ _))
                exact mul_le_mul_of_nonneg_right (hw_sum_le x hx_gt) (by positivity)
            _ = B / 2 := by
                have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
                field_simp
        have hCR_half : CR ≤ B / 2 := by
          have : 2 * CR ≤ B := (le_max_right _ _).trans (le_max_right _ _)
          linarith
        calc
          (1 + |x|) ^ m * ‖(∑ i : Fin k, w i x * iteratedDeriv (n + 1) u (x - k + i)) + R_full x‖
            ≤ (1 + |x|) ^ m * ((∑ i : Fin k, ‖w i x‖ *
                ‖iteratedDeriv (n + 1) u (x - k + i)‖) + ‖R_full x‖) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = (∑ i : Fin k, ‖w i x‖ *
                ((1 + |x|) ^ m * ‖iteratedDeriv (n + 1) u (x - k + i)‖)) +
                (1 + |x|) ^ m * ‖R_full x‖ := by
              rw [mul_add, Finset.mul_sum]; congr 1
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ B / 2 + CR := add_le_add hsum_bd (hCR_bd x)
          _ ≤ B / 2 + B / 2 := add_le_add le_rfl hCR_half
          _ = B := by ring
  refine ⟨B, fun x ↦ ?_⟩
  let p : ℕ := Nat.ceil (max 0 (x - X₁))
  have hxp : x ≤ X₁ + p := by
    have hle : x - X₁ ≤ (p : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
    linarith
  exact hstep p x hxp

/-- Every left-bounded entire solution of the Gaussian-factor transfer equation belongs to the
Schwartz space `𝓢(ℝ, ℂ)` upon restriction to `ℝ`. -/
theorem example3_schwartz {k : ℕ} {y : ℂ → ℂ}
    (hy_diff : Differentiable ℂ y)
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) :
    ∃ yS : SchwartzMap ℝ ℂ, ∀ x : ℝ, yS x = y x := by
  let u : ℝ → ℂ := fun t ↦ y t
  have hu_smooth : ContDiff ℝ ∞ u :=
    ((hy_diff.contDiff (n := ∞)).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have hu_rapid : ∀ n : ℕ, RapidDecay (iteratedDeriv n u) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | n
      · rw [iteratedDeriv_zero]
        obtain ⟨C, _, hgauss⟩ := example3_real_gaussian_bound hy_eq hy_bd
        refine rapidDecay_of_le (rapidDecay_gaussian k) (C₀ := Real.exp (C ^ k)) fun x ↦ ?_
        have hnr : ‖(Real.exp (-((x - k) ^ 2)) : ℂ)‖ = Real.exp (-((x - k) ^ 2)) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [hnr]
        exact hgauss x
      · exact example3_rapidDecay_succ hy_diff hy_eq hy_bd
          (fun d hd ↦ ih d (Nat.lt_succ_of_le hd))
  refine ⟨⟨u, hu_smooth, fun m n' ↦ ?_⟩, fun _ ↦ rfl⟩
  obtain ⟨C, hC⟩ := (rapidDecay_iff _).mp (hu_rapid n') m
  refine ⟨C, fun x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hpow : ‖x‖ ^ m ≤ (1 + |x|) ^ m :=
    pow_le_pow_left₀ (norm_nonneg x) (by simp [Real.norm_eq_abs]) m
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hC x)

/-- Existence of a left-bounded entire solution of the Gaussian-factor transfer equation whose
restriction to `ℝ` is strictly positive, lies in the Schwartz space `𝓢(ℝ, ℂ)`, and satisfies the
two-sided Gaussian asymptotic both along `ℝ` and on an open horizontal strip around `ℝ`. -/
theorem exists_example3_schwartz_solution (k : ℕ) :
    ∃ y : ℂ → ℂ, Differentiable ℂ y ∧
      (∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2)) ∧
      (∃ yS : SchwartzMap ℝ ℂ, ∀ x : ℝ, yS x = y x) ∧
      (∀ x : ℝ, (y x).im = 0 ∧ 0 < (y x).re) ∧
      Tendsto (fun x : ℝ ↦ y x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ y x) atBot (𝓝 0) ∧
      (1 ≤ k →
        Tendsto (fun x : ℝ ↦ y x / Complex.exp (-(((x : ℂ) - k) ^ 2))) atTop (𝓝 1) ∧
        Tendsto (fun x : ℝ ↦ y x / Complex.exp (-(((x : ℂ) - k) ^ 2))) atBot (𝓝 1) ∧
        ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
          Tendsto y (comap Complex.re atTop ⊓ 𝓟 {s : ℂ | |s.im| < η}) (𝓝 0) ∧
          Tendsto y (comap Complex.re atBot ⊓ 𝓟 {s : ℂ | |s.im| < η}) (𝓝 0) ∧
          Tendsto (fun s : ℂ ↦ y s / Complex.exp (-((s - k) ^ 2)))
            (comap Complex.re atTop ⊓ 𝓟 {s : ℂ | |s.im| < η}) (𝓝 1) ∧
          Tendsto (fun s : ℂ ↦ y s / Complex.exp (-((s - k) ^ 2)))
            (comap Complex.re atBot ⊓ 𝓟 {s : ℂ | |s.im| < η}) (𝓝 1)) := by
  obtain ⟨y, hy_diff, hy_eq, δ, _, hy_bd⟩ := exists_example3_solution_leftBounded k
  obtain ⟨J, hJ⟩ := hy_bd (-1) 1 (by norm_num)
  have hpos := example3_real_pos hy_eq hJ
  obtain ⟨htop, hbot⟩ := example3_real_tendsto_zero hy_eq hJ
  refine ⟨y, hy_diff, hy_eq, example3_schwartz hy_diff hy_eq hJ,
    fun x ↦ ⟨(hpos x).1, (hpos x).2.1⟩, htop, hbot, fun hk ↦ ?_⟩
  have hreal_asymp := example3_twoSided_asymptotic hk hy_eq hJ
  exact ⟨hreal_asymp.2.2.1, hreal_asymp.2.2.2,
    example3_strip_twoSided_asymptotic hk hy_diff hy_eq hJ⟩

end Papers.arxiv_2103_09292

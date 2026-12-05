module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song-Liang Qiu, Qi Bao, Xiao-Yan Ma,
   Hong-Biao Jiang, "On a Conjecture Concerning the Approximates of Complete Elliptic Integral
   of the First Kind by Inverse Hyperbolic Tangent", arXiv:2103.04072,
   https://arxiv.org/abs/2103.04072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04072.Background

import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative

/-!
# Section 2 Preliminaries (Part A1): Series Monotonicity and Lemma 2.1(1)–(6)

This module formalizes strict absolute monotonicity of convergent positive even power series on
$(0, 1)$ together with Lemma 2.1(1)–(6) of Qiu, Bao, Ma, and Jiang (`arXiv:2103.04072`) for
$f_1,\dots,f_6$.

## Main declarations

* `Papers.«arxiv-2103.04072».iteratedDeriv_pos_of_hasSum_even`: strict absolute monotonicity on
  $(0, 1)$ for convergent even power series with strictly positive bounded coefficients.
* `Papers.«arxiv-2103.04072».strictMonoOn_funf1`–`image_funf6_Ioo`: Lemma 2.1(1)–(6).

## Source correspondence

* `main.tex` (`arXiv:2103.04072`):
  - Lemma `\ref{Lem1}`(1)–(6) (`\label{f1}`, `\label{f3}`, `\label{f4}`, `\label{G2'G3'}`),
    lines 262–337.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_04072

open Filter Finset Set TauCeti.Real
open scoped Nat Topology

/-! ### Strict Absolute Monotonicity of Positive Even Power Series -/

private lemma summable_nat_pow_mul_geometric {m : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m * ρ ^ n) := by
  by_cases hρz : ρ = 0
  · subst hρz
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp at hn
    simp [hn]
  · have hρp : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    refine summable_of_ratio_norm_eventually_le (r := (ρ + 1) / 2) (by linarith) ?_
    have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ m * ρ) atTop
        (𝓝 (1 ^ m * ρ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have heq : (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) =
            fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹ := by
          ext n
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1]; ring
        rw [heq]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
      exact (h1.pow m).mul_const ρ
    rw [one_pow, one_mul] at ht
    filter_upwards [(tendsto_order.mp ht).2 ((ρ + 1) / 2) (by linarith),
      eventually_ge_atTop 1] with n hn _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hpos : 0 < ((n : ℝ) + 1) ^ m * ρ ^ n := by positivity
    calc
      ((↑(n + 1) + 1) ^ m * ρ ^ (n + 1))
        = ((((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ m * ρ) * (((n : ℝ) + 1) ^ m * ρ ^ n) := by
          push_cast; rw [pow_succ, div_pow]
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1]; ring
      _ ≤ (ρ + 1) / 2 * (((n : ℝ) + 1) ^ m * ρ ^ n) :=
          mul_le_mul_of_nonneg_right hn.le hpos.le

private lemma iteratedDeriv_hasSum_of_even_aux {f : ℝ → ℝ} {c : ℕ → ℝ} {B R : ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_le : ∀ n, c n ≤ B) (hR0 : 0 < R) (hR1 : R < 1)
    (hf : ∀ x ∈ Ioo (-R) R, x ≠ 0 → HasSum (fun n : ℕ ↦ c n * x ^ (2 * n)) (f x)) (k : ℕ) :
    ∃ d : ℕ → ℝ, (∀ n, 0 ≤ d n) ∧ (∀ n, d n ≤ B * ((n : ℝ) + (k : ℝ) + 1) ^ k) ∧
      (∀ m ≥ k, 0 < d (2 * m - k)) ∧
      ∀ x ∈ Ioo (-R) R, x ≠ 0 → HasSum (fun n : ℕ ↦ d n * x ^ n) (iteratedDeriv k f x) := by
  have hB : 0 < B := lt_of_lt_of_le (hc_pos 0) (hc_le 0)
  induction k with
  | zero =>
    refine ⟨fun n ↦ if Even n then c (n / 2) else 0, ?_, ?_, ?_, ?_⟩
    · intro n; dsimp only; split_ifs with h
      · exact (hc_pos _).le
      · exact le_rfl
    · intro n; dsimp only; simp only [pow_zero, mul_one]; split_ifs with h
      · exact hc_le _
      · exact hB.le
    · intro m _
      simp only [Nat.sub_zero, even_two, Even.mul_right, ↓reduceIte,
        Nat.mul_div_right _ zero_lt_two]
      exact hc_pos m
    · intro x hx hx0
      rw [iteratedDeriv_zero]
      have hsub : (fun n : ℕ ↦ c n * x ^ (2 * n)) =
          (fun n : ℕ ↦ (if Even n then c (n / 2) else 0) * x ^ n) ∘ (fun n : ℕ ↦ 2 * n) := by
        ext n; simp [even_two, Even.mul_right]
      have hfx := hf x hx hx0
      rw [hsub] at hfx
      refine (Function.Injective.hasSum_iff (fun a b h ↦ by omega) ?_).mp hfx
      intro n hn
      have hne : ¬ Even n := by
        intro he; rcases he with ⟨m, rfl⟩; exact hn ⟨m, two_mul m⟩
      simp [hne]
  | succ k ih =>
    rcases ih with ⟨d, hd_nn, hd_le, hd_pos, hsum⟩
    refine ⟨fun n ↦ ((n : ℝ) + 1) * d (n + 1), ?_, ?_, ?_, ?_⟩
    · intro n; exact mul_nonneg (by positivity) (hd_nn (n + 1))
    · intro n
      have h1 : d (n + 1) ≤ B * ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) ^ k := by
        convert hd_le (n + 1) using 2
        push_cast; ring
      calc
        ((n : ℝ) + 1) * d (n + 1)
          ≤ ((n : ℝ) + 1) * (B * ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) ^ k) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) *
              (B * ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) ^ k) := by
            gcongr; linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
        _ = B * ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) ^ (k + 1) := by
            rw [pow_succ']; ring
    · intro m hm
      have heq : 2 * m - (k + 1) + 1 = 2 * m - k := by omega
      dsimp only
      rw [heq]
      exact mul_pos (by positivity) (hd_pos m (by omega))
    · intro x hx hx0
      let u : ℕ → ℝ := fun n ↦
        if n = 0 then 0 else B * ((n : ℝ) + (k : ℝ) + 1) ^ k * (n : ℝ) * R ^ (n - 1)
      have hu : Summable u := by
        rw [← summable_nat_add_iff 1]
        have hdom : Summable (fun m : ℕ ↦
            (B * ((k : ℝ) + 2) ^ k) * (((m : ℝ) + 1) ^ (k + 1) * R ^ m)) :=
          (summable_nat_pow_mul_geometric hR0.le hR1).mul_left _
        refine Summable.of_nonneg_of_le
          (fun m ↦ by dsimp only [u]; split_ifs <;> positivity) (fun m ↦ ?_) hdom
        simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hbase : ((m + 1 : ℕ) : ℝ) + (k : ℝ) + 1 ≤ ((k : ℝ) + 2) * ((m : ℝ) + 1) := by
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          push_cast; nlinarith
        have hpow_le : (((m + 1 : ℕ) : ℝ) + (k : ℝ) + 1) ^ k ≤
            ((k : ℝ) + 2) ^ k * ((m : ℝ) + 1) ^ k := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hbase k
        push_cast at hpow_le ⊢
        calc
          B * ((m : ℝ) + 1 + (k : ℝ) + 1) ^ k * ((m : ℝ) + 1) * R ^ m
            ≤ B * (((k : ℝ) + 2) ^ k * ((m : ℝ) + 1) ^ k) * ((m : ℝ) + 1) * R ^ m := by
              gcongr
          _ = B * ((k : ℝ) + 2) ^ k * (((m : ℝ) + 1) ^ (k + 1) * R ^ m) := by
              rw [pow_succ]; ring
      have hd_term : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-R) R →
          HasDerivAt (fun t : ℝ ↦ d n * t ^ n)
            (if n = 0 then 0 else d n * (n : ℝ) * y ^ (n - 1)) y := by
        intro n y _
        cases n with
        | zero => simp [hasDerivAt_const]
        | succ m =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          convert ((hasDerivAt_id' y).pow (m + 1)).const_mul (d (m + 1)) using 1
          push_cast; ring
      have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-R) R →
          ‖if n = 0 then 0 else d n * (n : ℝ) * y ^ (n - 1)‖ ≤ u n := by
        intro n y hy
        cases n with
        | zero => simp [u]
        | succ m =>
          simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_pow,
            abs_of_nonneg (hd_nn (m + 1)), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1))]
          have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
          have hd_m := hd_le (m + 1)
          gcongr
      have hhalf : R / 2 ∈ Ioo (-R) R := ⟨by linarith, by linarith⟩
      have hder := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
        (convex_Ioo (-R) R).isPreconnected hd_term hbound
        hhalf (hsum (R / 2) hhalf (by linarith)).summable hx
      have heq_fn : (fun y ↦ ∑' n : ℕ, d n * y ^ n) =ᶠ[𝓝 x] iteratedDeriv k f := by
        filter_upwards [isOpen_Ioo.mem_nhds hx, isOpen_ne.mem_nhds hx0] with y hy hy0
        exact (hsum y hy hy0).tsum_eq
      have hder' := hder.congr_of_eventuallyEq heq_fn.symm
      rw [iteratedDeriv_succ, hder'.deriv]
      have hhas : HasSum (fun n : ℕ ↦ if n = 0 then 0 else d n * (n : ℝ) * x ^ (n - 1))
          (∑' n : ℕ, if n = 0 then 0 else d n * (n : ℝ) * x ^ (n - 1)) :=
        (Summable.of_norm_bounded hu fun n ↦ hbound n x hx).hasSum
      rw [← hasSum_nat_add_iff' 1] at hhas
      rw [Finset.sum_range_one] at hhas
      simp only [↓reduceIte, sub_zero] at hhas
      refine hhas.congr_fun fun m : ℕ ↦ ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; ring

/-- Any convergent even power series on `(-1, 1) \ {0}` with strictly positive bounded coefficients
is strictly absolutely monotone on `(0, 1)`. -/
theorem iteratedDeriv_pos_of_hasSum_even {f : ℝ → ℝ} {c : ℕ → ℝ} {B : ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_le : ∀ n, c n ≤ B)
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 → HasSum (fun n : ℕ ↦ c n * x ^ (2 * n)) (f x))
    (k : ℕ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < iteratedDeriv k f r := by
  let R : ℝ := (r + 1) / 2
  have hrR : r < R := by simp [R]; linarith [hr.2]
  have hR0 : 0 < R := by simp [R]; linarith [hr.1]
  have hR1 : R < 1 := by simp [R]; linarith [hr.2]
  rcases iteratedDeriv_hasSum_of_even_aux hc_pos hc_le hR0 hR1
    (fun x hx hx0 ↦ hf x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx0) k with
    ⟨d, hd_nn, _, hd_pos, hsum⟩
  have hrx : r ∈ Ioo (-R) R := ⟨by linarith [hr.1, hR0], hrR⟩
  have hs := hsum r hrx hr.1.ne'
  rw [← hs.tsum_eq]
  refine hs.summable.tsum_pos (fun n ↦ mul_nonneg (hd_nn n) (pow_nonneg hr.1.le n))
    (2 * k - k) (mul_pos (hd_pos k le_rfl) (pow_pos hr.1 _))

/-! ### Lemma 2.1(1)–(6) -/

/-- Series expansion `\eqref{f1}` for $f_1(r) = (r - (1-r^2)\mathrm{arth}\,r)/r^3$. -/
theorem hasSum_funf1 {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0) :
    HasSum (fun n : ℕ ↦ 2 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) * r ^ (2 * n)) (funf1 r) := by
  have hs := hasSum_artanh_div hr hr0
  have hshift := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one] at hshift
  simp only [Nat.cast_zero, mul_zero, pow_zero, zero_add, div_one] at hshift
  have hsub : HasSum (fun n : ℕ ↦ (r ^ (2 * (n + 1)) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) -
      r ^ 2 * (r ^ (2 * n) / (2 * (n : ℝ) + 1)))
      ((Real.artanh r / r - 1) - r ^ 2 * (Real.artanh r / r)) :=
    hshift.sub (hs.mul_left (r ^ 2))
  have hval : (Real.artanh r / r - 1) - r ^ 2 * (Real.artanh r / r) = -r ^ 2 * funf1 r := by
    rw [funf1_def]; field_simp [hr0]; ring
  rw [hval] at hsub
  have hdiv := hsub.div_const (-r ^ 2)
  have hmr2 : -r ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hr0)
  have heq_rhs : -r ^ 2 * funf1 r / -r ^ 2 = funf1 r := by field_simp [hmr2]
  rw [heq_rhs] at hdiv
  refine hdiv.congr_fun fun n : ℕ ↦ ?_
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have h2n3' : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  push_cast
  field_simp [hr0, h2n1, h2n3, h2n3']; ring

lemma funf1_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < funf1 r := by
  rw [funf1_def]
  exact div_pos (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)) (pow_pos hr.1 3)

/-- Lemma 2.1(1): $f_1$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funf1 : StrictMonoOn funf1 (Ioo 0 1) := by
  intro r hr s hs hrs
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hsr := hasSum_funf1 hr' hr.1.ne'
  have hss := hasSum_funf1 hs' hs.1.ne'
  rw [← hsr.tsum_eq, ← hss.tsum_eq]
  refine hsr.summable.tsum_lt_tsum (fun n ↦ ?_) (i := 1) ?_ hss.summable
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.1.le hrs.le (2 * n)) (by positivity)
  · have hpow : r ^ 2 < s ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
    simp only [Nat.cast_one, mul_one]
    exact mul_lt_mul_of_pos_left hpow (by positivity)

/-- Lemma 2.1(1): $f_1$ is convex on $(0, 1)$. -/
theorem convexOn_funf1 : ConvexOn ℝ (Ioo 0 1) funf1 := by
  have h2 : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv funf1 t = ((3 - t ^ 2) * Real.artanh t - 3 * t) / t ^ 4 := by
    intro t ht
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd_num : HasDerivAt (fun u : ℝ ↦ u - (1 - u ^ 2) * Real.artanh u)
        (2 * t * Real.artanh t) t := by
      have hd := (hasDerivAt_id' t).sub
        (((hasDerivAt_const t 1).sub ((hasDerivAt_id' t).pow 2)).mul (Real.hasDerivAt_artanh ht'))
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.pow_apply]
      field_simp [h1t]; ring
    have hd_f1 : HasDerivAt funf1 _ t :=
      hd_num.div ((hasDerivAt_id' t).pow 3) (pow_ne_zero 3 ht.1.ne')
    rw [hd_f1.deriv]
    field_simp [ht.1.ne']; ring
  refine convexOn_of_deriv2_nonneg (convex_Ioo 0 1) ?_ ?_ ?_ ?_
  · intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    exact ((continuousAt_id.sub (((continuousAt_const (y := (1 : ℝ))).sub
      (continuousAt_id.pow 2)).mul (Real.hasDerivAt_artanh hr').continuousAt)).div
      (continuousAt_id.pow 3) (pow_ne_zero 3 hr.1.ne')).continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hnum : DifferentiableAt ℝ (fun t : ℝ ↦ t - (1 - t ^ 2) * Real.artanh t) r :=
      differentiableAt_id.sub (((differentiableAt_const 1).sub (differentiableAt_id.pow 2)).mul
        (Real.hasDerivAt_artanh hr').differentiableAt)
    exact (hnum.div (differentiableAt_id.pow 3) (pow_ne_zero 3 hr.1.ne')).differentiableWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have heq_on : (deriv funf1) =ᶠ[𝓝 r]
        fun t : ℝ ↦ ((3 - t ^ 2) * Real.artanh t - 3 * t) / t ^ 4 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using h2 t ht
    have hnum : DifferentiableAt ℝ (fun t : ℝ ↦ (3 - t ^ 2) * Real.artanh t - 3 * t) r :=
      (((differentiableAt_const (3 : ℝ)).sub (differentiableAt_id.pow 2)).mul
        (Real.hasDerivAt_artanh hr').differentiableAt).sub (differentiableAt_id.const_mul 3)
    exact ((hnum.div (differentiableAt_id.pow 4)
      (pow_ne_zero 4 hr.1.ne')).congr_of_eventuallyEq heq_on).differentiableWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    have hpos := iteratedDeriv_pos_of_hasSum_even (f := funf1)
      (c := fun n : ℕ ↦ 2 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) (B := 2 / 3)
      (fun n ↦ by positivity)
      (fun n ↦ by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith)
      (fun x hx hx0 ↦ hasSum_funf1 hx hx0) 2 hr
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hpos.le

private lemma hasSum_even_zero {c : ℕ → ℝ} {v : ℝ} (hc0 : c 0 = v) :
    HasSum (fun n : ℕ ↦ c n * (0 : ℝ) ^ (2 * n)) v := by
  have h := hasSum_single 0 (f := fun n : ℕ ↦ c n * (0 : ℝ) ^ (2 * n))
    (fun n hn ↦ by
      have h2 : 2 * n ≠ 0 := by omega
      rw [zero_pow h2, mul_zero])
  simpa [hc0] using h

private lemma continuousAt_even_tsum {c : ℕ → ℝ} (hc_nonneg : ∀ n, 0 ≤ c n)
    (hu : Summable (fun n : ℕ ↦ c n * (1 / 2 : ℝ) ^ (2 * n))) :
    ContinuousAt (fun x : ℝ ↦ ∑' n : ℕ, c n * x ^ (2 * n)) 0 := by
  refine (continuousOn_tsum (fun n : ℕ ↦ by fun_prop) hu fun n x hx ↦ ?_).continuousAt
    (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hc_nonneg n)]
  have hx_le : |x| ≤ 1 / 2 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_le _) (hc_nonneg n)

private lemma tendsto_even_tsum_nhdsGT_zero {f : ℝ → ℝ} {c : ℕ → ℝ} {v : ℝ}
    (hc0 : c 0 = v) (hc_nonneg : ∀ n, 0 ≤ c n)
    (hu : Summable (fun n : ℕ ↦ c n * (1 / 2 : ℝ) ^ (2 * n)))
    (hf : ∀ r ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ ↦ c n * r ^ (2 * n)) (f r)) :
    Tendsto f (𝓝[>] 0) (𝓝 v) := by
  have ht0 := (continuousAt_even_tsum hc_nonneg hu).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [(hasSum_even_zero hc0).tsum_eq] at ht0
  refine ht0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact (hf r hr).tsum_eq

theorem tendsto_funf1_nhdsGT_zero : Tendsto funf1 (𝓝[>] 0) (𝓝 (2 / 3)) := by
  have hu : Summable (fun n : ℕ ↦
      2 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) * (1 / 2 : ℝ) ^ (2 * n)) := by
    have hs := (hasSum_funf1 (r := 1 / 2) (by norm_num) (by norm_num)).summable
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hs
  exact tendsto_even_tsum_nhdsGT_zero (by norm_num) (fun _ ↦ by positivity) hu fun r hr ↦
    hasSum_funf1 ⟨by linarith [hr.1], hr.2⟩ hr.1.ne'

theorem tendsto_funf1_nhdsLT_one : Tendsto funf1 (𝓝[<] 1) (𝓝 1) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hart := tendsto_one_sub_sq_mul_artanh_div_nhdsLT_one
  have h1 : Tendsto (fun r : ℝ ↦ (1 - (1 - r ^ 2) * Real.artanh r / r) / r ^ 2)
      (𝓝[<] 1) (𝓝 1) := by
    have hnum : Tendsto (fun r : ℝ ↦ 1 - (1 - r ^ 2) * Real.artanh r / r) (𝓝[<] 1) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hart
    have hden : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝 1) := by
      simpa using ((tendsto_id : Tendsto (fun r : ℝ ↦ r) (𝓝 1) (𝓝 1)).mono_left
        nhdsWithin_le_nhds).pow 2
    have hdiv : Tendsto (fun r : ℝ ↦ (1 - (1 - r ^ 2) * Real.artanh r / r) / r ^ 2)
        (𝓝[<] 1) (𝓝 (1 / 1)) := hnum.div hden one_ne_zero
    simpa using hdiv
  refine h1.congr' ?_
  filter_upwards [hmem] with r hr
  rw [funf1_def]; field_simp [hr.1.ne']

theorem image_funf1_Ioo : funf1 '' Ioo 0 1 = Set.Ioo (2 / 3) 1 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funf1 ?_
    tendsto_funf1_nhdsGT_zero tendsto_funf1_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  exact ((continuousAt_id.sub (((continuousAt_const (y := (1 : ℝ))).sub
    (continuousAt_id.pow 2)).mul (Real.hasDerivAt_artanh hr').continuousAt)).div
    (continuousAt_id.pow 3) (pow_ne_zero 3 hr.1.ne')).continuousWithinAt

/-- Lemma 2.1(2): $f_2(r) = (r - (1-r^2)\mathrm{arth}\,r)/(r^2(1-r^2)\mathrm{arth}\,r)$ is
strictly increasing from $(0, 1)$ onto $(2/3, \infty)$. -/
theorem strictMonoOn_funf2 : StrictMonoOn funf2 (Ioo 0 1) := by
  intro r hr s hs hrs
  have h1 := strictMonoOn_funf1 hr hs hrs
  have h2 := strictAntiOn_one_sub_sq_mul_artanh_div hr hs hrs
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hp_r : 0 < (1 - r ^ 2) * Real.artanh r / r :=
    div_pos (mul_pos h1r (Real.artanh_pos hr)) hr.1
  have hp_s : 0 < (1 - s ^ 2) * Real.artanh s / s :=
    div_pos (mul_pos h1s (Real.artanh_pos hs)) hs.1
  have hrec : r / ((1 - r ^ 2) * Real.artanh r) < s / ((1 - s ^ 2) * Real.artanh s) := by
    have hinv := (one_div_lt_one_div hp_r hp_s).mpr h2
    simpa [one_div_div] using hinv
  have hmul := mul_lt_mul'' h1 hrec (funf1_pos hr).le
    (div_pos hr.1 (mul_pos h1r (Real.artanh_pos hr))).le
  have heq : ∀ t ∈ Ioo (0 : ℝ) 1,
      funf1 t * (t / ((1 - t ^ 2) * Real.artanh t)) = funf2 t := by
    intro t ht
    have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    rw [funf1_def, funf2_def]
    field_simp [ht.1.ne', h1t, (Real.artanh_pos ht).ne']
  rwa [heq r hr, heq s hs] at hmul

theorem tendsto_funf2_nhdsGT_zero : Tendsto funf2 (𝓝[>] 0) (𝓝 (2 / 3)) := by
  have h1 := tendsto_funf1_nhdsGT_zero
  have h2 := tendsto_one_sub_sq_mul_artanh_div_nhdsGT_zero
  have hprod : Tendsto (fun r : ℝ ↦ funf1 r / ((1 - r ^ 2) * Real.artanh r / r))
      (𝓝[>] 0) (𝓝 ((2 / 3) / 1)) := h1.div h2 one_ne_zero
  rw [div_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  rw [funf1_def, funf2_def]
  field_simp [hr.1.ne', h1r, (Real.artanh_pos hr).ne']

theorem tendsto_funf2_nhdsLT_one : Tendsto funf2 (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have h1 := tendsto_funf1_nhdsLT_one
  have h2 := tendsto_one_sub_sq_mul_artanh_div_nhdsLT_one
  have hinv : Tendsto (fun r : ℝ ↦ ((1 - r ^ 2) * Real.artanh r / r)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h2, ?_⟩)
    filter_upwards [hmem] with r hr
    exact div_pos (mul_pos (by nlinarith [hr.1, hr.2]) (Real.artanh_pos hr)) hr.1
  have hprod := h1.pos_mul_atTop zero_lt_one hinv
  refine hprod.congr' ?_
  filter_upwards [hmem] with r hr
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  rw [funf1_def, funf2_def]
  field_simp [hr.1.ne', h1r, (Real.artanh_pos hr).ne']

theorem image_funf2_Ioo : funf2 '' Ioo 0 1 = Set.Ioi (2 / 3) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop zero_lt_one strictMonoOn_funf2 ?_
    tendsto_funf2_nhdsGT_zero tendsto_funf2_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  exact ((continuousAt_id.sub (((continuousAt_const (y := (1 : ℝ))).sub
    (continuousAt_id.pow 2)).mul (Real.hasDerivAt_artanh hr').continuousAt)).div
    (((continuousAt_id.pow 2).mul ((continuousAt_const (y := (1 : ℝ))).sub
      (continuousAt_id.pow 2))).mul (Real.hasDerivAt_artanh hr').continuousAt)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr.1.ne') h1r)
      (Real.artanh_pos hr).ne')).continuousWithinAt

/-! ### Lemma 2.1(3)–(6) -/

private lemma hasSum_one_add_sq_mul_artanh_sub_div_cube {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0) :
    HasSum (fun n : ℕ ↦ 4 * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) * r ^ (2 * n))
      (((1 + r ^ 2) * Real.artanh r - r) / r ^ 3) := by
  have hs := hasSum_artanh_div hr hr0
  have hshift := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one] at hshift
  simp only [Nat.cast_zero, mul_zero, pow_zero, zero_add, div_one] at hshift
  have hadd := hshift.add (hs.mul_left (r ^ 2))
  have hval : (Real.artanh r / r - 1) + r ^ 2 * (Real.artanh r / r) =
      r ^ 2 * (((1 + r ^ 2) * Real.artanh r - r) / r ^ 3) := by
    field_simp [hr0]; ring
  rw [hval] at hadd
  have hdiv := hadd.div_const (r ^ 2)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have heq_rhs : r ^ 2 * (((1 + r ^ 2) * Real.artanh r - r) / r ^ 3) / r ^ 2 =
      ((1 + r ^ 2) * Real.artanh r - r) / r ^ 3 := by field_simp [hr2]
  rw [heq_rhs] at hdiv
  refine hdiv.congr_fun fun n : ℕ ↦ ?_
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have h2n3' : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  push_cast
  field_simp [hr0, h2n1, h2n3, h2n3']; ring

private lemma tendsto_one_add_sq_mul_artanh_sub_div_cube_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ ((1 + r ^ 2) * Real.artanh r - r) / r ^ 3) (𝓝[>] 0) (𝓝 (4 / 3)) := by
  have hu : Summable (fun n : ℕ ↦
      4 * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) * (1 / 2 : ℝ) ^ (2 * n)) := by
    have hs := (hasSum_one_add_sq_mul_artanh_sub_div_cube (r := 1 / 2)
      (by norm_num) (by norm_num)).summable
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hs
  exact tendsto_even_tsum_nhdsGT_zero (by norm_num) (fun _ ↦ by positivity) hu fun r hr ↦
    hasSum_one_add_sq_mul_artanh_sub_div_cube ⟨by linarith [hr.1], hr.2⟩ hr.1.ne'

private lemma lt_artanh_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : r < Real.artanh r :=
  (one_lt_div hr.1).mp (artanh_div_gt_one hr)

lemma one_add_sq_mul_artanh_sub_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < (1 + r ^ 2) * Real.artanh r - r := by
  have h1 := lt_artanh_of_mem_Ioo hr
  have hpos := Real.artanh_pos hr
  nlinarith [sq_pos_of_pos hr.1]

/-- Series quotient representation `\eqref{f3}` for $f_3$. -/
theorem funf3_eq_tsum_div {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funf3 r = (1 / 2) *
      ((∑' n : ℕ, (1 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * (r ^ 2) ^ n) /
       (∑' n : ℕ, (((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * (r ^ 2) ^ n)) := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hnum := (hasSum_funf1 hr' hr.1.ne').div_const 2
  have hden := (hasSum_one_add_sq_mul_artanh_sub_div_cube hr' hr.1.ne').div_const 4
  have hnum_eq : (∑' n : ℕ, (1 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * (r ^ 2) ^ n) =
      funf1 r / 2 := by
    rw [← hnum.tsum_eq]
    refine tsum_congr fun n : ℕ ↦ ?_
    rw [← pow_mul]; ring
  have hden_eq :
      (∑' n : ℕ, (((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * (r ^ 2) ^ n) =
        (((1 + r ^ 2) * Real.artanh r - r) / r ^ 3) / 4 := by
    rw [← hden.tsum_eq]
    refine tsum_congr fun n : ℕ ↦ ?_
    rw [← pow_mul]; ring
  rw [hnum_eq, hden_eq, funf1_def, funf3_def]
  have hden_ne : ((1 + r ^ 2) * Real.artanh r - r) ≠ 0 := (one_add_sq_mul_artanh_sub_pos hr).ne'
  field_simp [hr.1.ne', hden_ne]; ring

/-- Lemma 2.1(3): $f_3(r) = (r - (1-r^2)\mathrm{arth}\,r)/[(1+r^2)\mathrm{arth}\,r - r]$ is
strictly decreasing from $(0, 1)$ onto $(0, 1/2)$. -/
theorem strictAntiOn_funf3 : StrictAntiOn funf3 (Ioo 0 1) := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))
  let b : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))
  have ha : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a n * x ^ n) := by
    intro x hx
    have hdom : Summable (fun n : ℕ ↦ a n * (√|x|) ^ (2 * n)) := by
      by_cases hx0 : x = 0
      · subst hx0
        refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        rw [Finset.mem_singleton] at hn
        have : 2 * n ≠ 0 := by omega
        simp [zero_pow this]
      · have hsq1 : √|x| < 1 := by simpa using Real.sqrt_lt_sqrt (abs_nonneg x) hx
        have hs := ((hasSum_funf1 (r := √|x|)
            ⟨by linarith [Real.sqrt_nonneg |x|], hsq1⟩
            (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hx0))).div_const 2).summable
        refine hs.congr fun n : ℕ ↦ ?_
        dsimp only [a]; ring
    refine Summable.of_norm_bounded hdom fun n : ℕ ↦ ?_
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity), pow_mul,
      Real.sq_sqrt (abs_nonneg x)]
  have hb : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ b n * x ^ n) := by
    intro x hx
    have hdom : Summable (fun n : ℕ ↦ b n * (√|x|) ^ (2 * n)) := by
      by_cases hx0 : x = 0
      · subst hx0
        refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        rw [Finset.mem_singleton] at hn
        have : 2 * n ≠ 0 := by omega
        simp [zero_pow this]
      · have hsq1 : √|x| < 1 := by simpa using Real.sqrt_lt_sqrt (abs_nonneg x) hx
        have hs := ((hasSum_one_add_sq_mul_artanh_sub_div_cube (r := √|x|)
            ⟨by linarith [Real.sqrt_nonneg |x|], hsq1⟩
            (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hx0))).div_const 4).summable
        refine hs.congr fun n : ℕ ↦ ?_
        dsimp only [b]; ring
    refine Summable.of_norm_bounded hdom fun n : ℕ ↦ ?_
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity), pow_mul,
      Real.sq_sqrt (abs_nonneg x)]
  have hratio : StrictAnti (fun n : ℕ ↦ a n / b n) := by
    have heq : (fun n : ℕ ↦ a n / b n) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      ext n; dsimp only [a, b]
      have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h2n1, h2n3, hn1]
    rw [heq]
    intro m n hmn
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
  have hbk :=
    PaperLib.Real.strictAntiOn_tsum_pow_div_of_strictAnti ha hb
      (fun n ↦ by dsimp only [b]; positivity) hratio
  intro r hr s hs hrs
  rw [funf3_eq_tsum_div hr, funf3_eq_tsum_div hs]
  have hr2 : r ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos hr.1 2, by nlinarith [hr.1, hr.2]⟩
  have hs2 : s ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos hs.1 2, by nlinarith [hs.1, hs.2]⟩
  have hrs2 : r ^ 2 < s ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
  exact mul_lt_mul_of_pos_left (hbk hr2 hs2 hrs2) (by norm_num)

theorem tendsto_funf3_nhdsGT_zero : Tendsto funf3 (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hnum := tendsto_funf1_nhdsGT_zero
  have hden := tendsto_one_add_sq_mul_artanh_sub_div_cube_nhdsGT_zero
  have hdiv : Tendsto (fun r : ℝ ↦ funf1 r / (((1 + r ^ 2) * Real.artanh r - r) / r ^ 3))
      (𝓝[>] 0) (𝓝 ((2 / 3) / (4 / 3))) := hnum.div hden (by norm_num)
  rw [show (2 / 3 : ℝ) / (4 / 3) = 1 / 2 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hden_ne : ((1 + r ^ 2) * Real.artanh r - r) ≠ 0 := (one_add_sq_mul_artanh_sub_pos hr).ne'
  rw [funf1_def, funf3_def]
  field_simp [hr.1.ne', hden_ne]

private lemma tendsto_artanh_nhdsLT_one : Tendsto Real.artanh (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hquot : Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
    have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
      have ht : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝 1) (𝓝 (1 + 1)) :=
        tendsto_const_nhds.add tendsto_id
      simpa [one_add_one_eq_two] using ht.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have ht : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub tendsto_id
        simpa using ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [hmem] with r hr
        exact sub_pos.mpr hr.2
    simpa [div_eq_mul_inv] using hnum.pos_mul_atTop zero_lt_two hden
  have hlog' : Tendsto (fun r : ℝ ↦ 1 / 2 * Real.log ((1 + r) / (1 - r))) (𝓝[<] 1) atTop := by
    simpa using (Real.tendsto_log_atTop.comp hquot).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  refine hlog'.congr' ?_
  filter_upwards [hmem] with r hr
  exact (Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩).symm

theorem tendsto_funf3_nhdsLT_one : Tendsto funf3 (𝓝[<] 1) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hart := tendsto_one_sub_sq_mul_artanh_div_nhdsLT_one
  have hart_top : Tendsto (fun r : ℝ ↦ (1 + r ^ 2) * (Real.artanh r / r) + -1) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ (1 + r ^ 2) * (Real.artanh r / r)) (𝓝[<] 1) atTop := by
      have h1r : Tendsto (fun r : ℝ ↦ 1 + r ^ 2) (𝓝[<] 1) (𝓝 2) := by
        have ht : Tendsto (fun r : ℝ ↦ 1 + r ^ 2) (𝓝 1) (𝓝 (1 + 1 ^ 2)) :=
          tendsto_const_nhds.add (tendsto_id.pow 2)
        have ht' : Tendsto (fun r : ℝ ↦ 1 + r ^ 2) (𝓝 1) (𝓝 2) := by norm_num at ht; exact ht
        exact ht'.mono_left nhdsWithin_le_nhds
      have har : Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[<] 1) atTop := by
        have h1' : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[<] 1) (𝓝 1) := by
          have ht : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝 1) (𝓝 (1 : ℝ)⁻¹) :=
            tendsto_id.inv₀ one_ne_zero
          rw [inv_one] at ht
          exact ht.mono_left nhdsWithin_le_nhds
        simpa [div_eq_mul_inv, mul_comm] using
          h1'.pos_mul_atTop zero_lt_one tendsto_artanh_nhdsLT_one
      exact h1r.pos_mul_atTop zero_lt_two har
    exact h1.atTop_add tendsto_const_nhds
  have hdiv : Tendsto (fun r : ℝ ↦ (1 - (1 - r ^ 2) * Real.artanh r / r) /
      ((1 + r ^ 2) * (Real.artanh r / r) + -1)) (𝓝[<] 1) (𝓝 0) :=
    (tendsto_const_nhds.sub hart).div_atTop hart_top
  refine hdiv.congr' ?_
  filter_upwards [hmem] with r hr
  have hden_ne : ((1 + r ^ 2) * Real.artanh r - r) ≠ 0 := (one_add_sq_mul_artanh_sub_pos hr).ne'
  rw [funf3_def]
  field_simp [hr.1.ne', hden_ne]; ring

theorem image_funf3_Ioo : funf3 '' Ioo 0 1 = Set.Ioo 0 (1 / 2) := by
  refine image_Ioo_of_strictAntiOn_of_tendsto zero_lt_one strictAntiOn_funf3 ?_
    tendsto_funf3_nhdsGT_zero tendsto_funf3_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hden_ne : ((1 + r ^ 2) * Real.artanh r - r) ≠ 0 := (one_add_sq_mul_artanh_sub_pos hr).ne'
  exact ((continuousAt_id.sub (((continuousAt_const (y := (1 : ℝ))).sub
    (continuousAt_id.pow 2)).mul (Real.hasDerivAt_artanh hr').continuousAt)).div
    ((((continuousAt_const (y := (1 : ℝ))).add (continuousAt_id.pow 2)).mul
      (Real.hasDerivAt_artanh hr').continuousAt).sub continuousAt_id)
    hden_ne).continuousWithinAt

/-- Series quotient representation `\eqref{f4}` for $f_4$. -/
theorem funf4_eq_tsum_div {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funf4 r = (8 / Real.pi) *
      ((∑' n : ℕ, (((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * (r ^ 2) ^ n) /
       (∑' n : ℕ, seqA n * (r ^ 2) ^ n)) := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hnum := (hasSum_one_add_sq_mul_artanh_sub_div_cube hr' hr.1.ne').div_const 4
  have hden := hasSum_two_div_pi_mul_legendreK (r := r) (by nlinarith [hr.1, hr.2])
  have hnum_eq :
      (∑' n : ℕ, (((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * (r ^ 2) ^ n) =
        (((1 + r ^ 2) * Real.artanh r - r) / r ^ 3) / 4 := by
    rw [← hnum.tsum_eq]
    refine tsum_congr fun n : ℕ ↦ ?_
    rw [← pow_mul]; ring
  have hden_eq : (∑' n : ℕ, seqA n * (r ^ 2) ^ n) = 2 / Real.pi * legendreK r := by
    rw [← hden.tsum_eq]
    refine tsum_congr fun n : ℕ ↦ ?_
    rw [← pow_mul]
  rw [hnum_eq, hden_eq, funf4_def]
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos (by nlinarith [hr.1, hr.2])).ne'
  field_simp [hr.1.ne', Real.pi_ne_zero, hk_ne]; ring

/-- Lemma 2.1(4): $f_4(r) = [(1+r^2)\mathrm{arth}\,r - r]/[r^3\mathscr{K}(r)]$ is strictly
increasing from $(0, 1)$ onto $(8/(3\pi), 2)$. -/
theorem strictMonoOn_funf4 : StrictMonoOn funf4 (Ioo 0 1) := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))
  have ha : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a n * x ^ n) := by
    intro x hx
    have hdom : Summable (fun n : ℕ ↦ a n * (√|x|) ^ (2 * n)) := by
      by_cases hx0 : x = 0
      · subst hx0
        refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        rw [Finset.mem_singleton] at hn
        have : 2 * n ≠ 0 := by omega
        simp [zero_pow this]
      · have hsq1 : √|x| < 1 := by simpa using Real.sqrt_lt_sqrt (abs_nonneg x) hx
        have hs := ((hasSum_one_add_sq_mul_artanh_sub_div_cube (r := √|x|)
            ⟨by linarith [Real.sqrt_nonneg |x|], hsq1⟩
            (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hx0))).div_const 4).summable
        refine hs.congr fun n : ℕ ↦ ?_
        dsimp only [a]; ring
    refine Summable.of_norm_bounded hdom fun n : ℕ ↦ ?_
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity), pow_mul,
      Real.sq_sqrt (abs_nonneg x)]
  have hb : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ seqA n * x ^ n) := by
    intro x hx
    have hdom : Summable (fun n : ℕ ↦ seqA n * (√|x|) ^ (2 * n)) :=
      (hasSum_two_div_pi_mul_legendreK (r := √|x|) (by
        rw [Real.sq_sqrt (abs_nonneg x)]
        exact hx)).summable
    refine Summable.of_norm_bounded hdom fun n : ℕ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (seqA_pos n), pow_mul,
      Real.sq_sqrt (abs_nonneg x)]
  have hratio : StrictMono (fun n : ℕ ↦ a n / seqA n) := by
    refine strictMono_nat_of_lt_succ fun n : ℕ ↦ ?_
    dsimp only [a]
    rw [seqA_succ]
    have ha_pos : 0 < seqA n := seqA_pos n
    have h2n1 : 0 < 2 * (n : ℝ) + 1 := by positivity
    have h2n3 : 0 < 2 * (n : ℝ) + 3 := by positivity
    have h2n1' : 0 < 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have h2n3' : 0 < 2 * ((n + 1 : ℕ) : ℝ) + 3 := by positivity
    rw [div_div, div_div, div_lt_div_iff₀ (mul_pos (mul_pos h2n1 h2n3) ha_pos)
      (mul_pos (mul_pos h2n1' h2n3') (mul_pos (by positivity) ha_pos))]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hstep : (((n : ℝ) + 1) * ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 3) *
        ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2)) <
        (((n + 1 : ℕ) : ℝ) + 1) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) := by
      push_cast
      rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    calc
      ((n : ℝ) + 1) * ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 3) *
          (((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * seqA n))
        = (((n : ℝ) + 1) * ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 3) *
            ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2)) * seqA n := by ring
      _ < ((((n + 1 : ℕ) : ℝ) + 1) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) * seqA n :=
          mul_lt_mul_of_pos_right hstep ha_pos
      _ = (((n + 1 : ℕ) : ℝ) + 1) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * seqA n) := by ring
  have hbk := PaperLib.Real.strictMonoOn_tsum_pow_div_of_strictMono ha hb seqA_pos hratio
  intro r hr s hs hrs
  rw [funf4_eq_tsum_div hr, funf4_eq_tsum_div hs]
  have hr2 : r ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos hr.1 2, by nlinarith [hr.1, hr.2]⟩
  have hs2 : s ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos hs.1 2, by nlinarith [hs.1, hs.2]⟩
  have hrs2 : r ^ 2 < s ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
  exact mul_lt_mul_of_pos_left (hbk hr2 hs2 hrs2) (by positivity)

theorem tendsto_funf4_nhdsGT_zero : Tendsto funf4 (𝓝[>] 0) (𝓝 (8 / (3 * Real.pi))) := by
  have hnum := tendsto_one_add_sq_mul_artanh_sub_div_cube_nhdsGT_zero
  have hden : Tendsto legendreK (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have hcontK : ContinuousAt legendreK 0 := hasDerivAt_legendreK_zero.continuousAt
    have hlim : Tendsto legendreK (𝓝 0) (𝓝 (Real.pi / 2)) := by
      simpa [legendreK_zero] using hcontK.tendsto
    exact hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hdiv : Tendsto (fun r : ℝ ↦ (((1 + r ^ 2) * Real.artanh r - r) / r ^ 3) / legendreK r)
      (𝓝[>] 0) (𝓝 ((4 / 3) / (Real.pi / 2))) :=
    hnum.div hden (by positivity)
  rw [show (4 / 3 : ℝ) / (Real.pi / 2) = 8 / (3 * Real.pi) by field_simp [Real.pi_ne_zero]; ring]
    at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos (by nlinarith [hr.1, hr.2])).ne'
  rw [funf4_def]
  field_simp [hr.1.ne', hk_ne]

theorem tendsto_funf4_nhdsLT_one : Tendsto funf4 (𝓝[<] 1) (𝓝 2) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hh1 : Tendsto (fun r : ℝ ↦ (1 + r ^ 2) / funH1 r) (𝓝[<] 1) (𝓝 ((1 + 1 ^ 2) / 1)) := by
    have hnum : Tendsto (fun r : ℝ ↦ 1 + r ^ 2) (𝓝 1) (𝓝 (1 + 1 ^ 2)) :=
      tendsto_const_nhds.add (tendsto_id.pow 2)
    exact (hnum.mono_left nhdsWithin_le_nhds).div tendsto_funH1_nhdsLT_one one_ne_zero
  have hkinv : Tendsto (fun r : ℝ ↦ (legendreK r)⁻¹) (𝓝[<] 1) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_legendreK_nhdsLT_one
  have hden : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((tendsto_id : Tendsto (fun r : ℝ ↦ r) (𝓝 1) (𝓝 1)).mono_left
      nhdsWithin_le_nhds).pow 2
  have hdiv : Tendsto (fun r : ℝ ↦ ((1 + r ^ 2) / funH1 r - (legendreK r)⁻¹) / r ^ 2)
      (𝓝[<] 1) (𝓝 (((1 + 1 ^ 2) / 1 - 0) / 1)) := (hh1.sub hkinv).div hden one_ne_zero
  rw [show (((1 + 1 ^ 2) / 1 - 0) / 1 : ℝ) = 2 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hmem] with r hr
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos (by nlinarith [hr.1, hr.2])).ne'
  rw [funf4_def, funH1_def]
  field_simp [hr.1.ne', hk_ne, (Real.artanh_pos hr).ne']

theorem image_funf4_Ioo : funf4 '' Ioo 0 1 = Set.Ioo (8 / (3 * Real.pi)) 2 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funf4 ?_
    tendsto_funf4_nhdsGT_zero tendsto_funf4_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hk_cont : ContinuousAt legendreK r :=
    (hasDerivAt_legendreK (by nlinarith [hr.1, hr.2])).continuousAt
  have hne : r ^ 3 * legendreK r ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hr.1.ne') (legendreK_pos (by nlinarith [hr.1, hr.2])).ne'
  exact ((((continuousAt_const (y := (1 : ℝ))).add (continuousAt_id.pow 2)).mul
    (Real.hasDerivAt_artanh hr').continuousAt).sub continuousAt_id).div
    ((continuousAt_id.pow 3).mul hk_cont) hne |>.continuousWithinAt

/-- Derivative formula $f_5'(r) = r f_1(r) / (1 - r^2)^{3/2}$ from the proof of Lemma 2.1(5). -/
theorem hasDerivAt_funf5 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funf5 (r * funf1 r / (√(1 - r ^ 2)) ^ 3) r := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hsq : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-r / √(1 - r ^ 2)) r := by
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r := by
      convert (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2) using 1
      push_cast; ring
    have houter : HasDerivAt (fun x : ℝ ↦ √x) (1 / (2 * √(1 - r ^ 2))) (1 - r ^ 2) :=
      Real.hasDerivAt_sqrt h1r.ne'
    refine (houter.comp r hinner).congr_deriv ?_
    have hsq_ne : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
    field_simp [hsq_ne]
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 + (1 - t ^ 2) * Real.artanh t / t)
      ((r - (1 + r ^ 2) * Real.artanh r) / r ^ 2) r := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * Real.artanh t)
        (-2 * r * Real.artanh r + 1) r := by
      have hd := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2)).mul
        (Real.hasDerivAt_artanh hr')
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.pow_apply]
      field_simp [h1r.ne']; ring
    have hd2 := (hasDerivAt_const r (1 : ℝ)).add (hd1.div (hasDerivAt_id' r) hr.1.ne')
    refine hd2.congr_deriv ?_
    field_simp [hr.1.ne']; ring
  have hd_f5 : HasDerivAt funf5 _ r := hnum.div hsq (Real.sqrt_pos.mpr h1r).ne'
  refine hd_f5.congr_deriv ?_
  have hsq_ne : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
  rw [funf1_def]
  have hsq2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
  calc
    ((r - (1 + r ^ 2) * Real.artanh r) / r ^ 2 * √(1 - r ^ 2) -
        (1 + (1 - r ^ 2) * Real.artanh r / r) * (-r / √(1 - r ^ 2))) / √(1 - r ^ 2) ^ 2
      = ((r - (1 + r ^ 2) * Real.artanh r) * √(1 - r ^ 2) ^ 2 +
          r ^ 2 * (r + (1 - r ^ 2) * Real.artanh r)) / (r ^ 2 * √(1 - r ^ 2) ^ 3) := by
        field_simp [hr.1.ne', hsq_ne]; ring
    _ = ((r - (1 + r ^ 2) * Real.artanh r) * (1 - r ^ 2) +
          r ^ 2 * (r + (1 - r ^ 2) * Real.artanh r)) / (r ^ 2 * √(1 - r ^ 2) ^ 3) := by
        rw [hsq2]
    _ = r * ((r - (1 - r ^ 2) * Real.artanh r) / r ^ 3) / √(1 - r ^ 2) ^ 3 := by
        field_simp [hr.1.ne', hsq_ne]; ring

private lemma continuousWithinAt_funf5 {s : Set ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousWithinAt funf5 s r := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  exact (((continuousAt_const (y := (1 : ℝ))).add ((((continuousAt_const (y := (1 : ℝ))).sub
    (continuousAt_id.pow 2)).mul (Real.hasDerivAt_artanh hr').continuousAt).div
    continuousAt_id hr.1.ne')).div
    (Real.continuous_sqrt.continuousAt.comp ((continuousAt_const (y := (1 : ℝ))).sub
      (continuousAt_id.pow 2))) (Real.sqrt_pos.mpr h1r).ne').continuousWithinAt

/-- Lemma 2.1(5): $f_5(r) = [1 + (1-r^2)(\mathrm{arth}\,r)/r]/\sqrt{1-r^2}$ is strictly
increasing on $(0, 1)$. -/
theorem strictMonoOn_funf5 : StrictMonoOn funf5 (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro r hr
    exact continuousWithinAt_funf5 hr
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(hasDerivAt_funf5 hr).deriv]
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact div_pos (mul_pos hr.1 (funf1_pos hr)) (pow_pos (Real.sqrt_pos.mpr h1r) 3)

/-- Lemma 2.1(5): $f_5$ is convex on $(0, 1)$. -/
theorem convexOn_funf5 : ConvexOn ℝ (Ioo 0 1) funf5 := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioo 0 1) ?_ ?_ ?_
  · intro r hr
    exact continuousWithinAt_funf5 hr
  · intro r hr
    rw [interior_Ioo] at hr
    exact (hasDerivAt_funf5 hr).differentiableAt.differentiableWithinAt
  · intro r hr s hs hrs
    rw [interior_Ioo] at hr hs
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · exact le_rfl
    · rw [(hasDerivAt_funf5 hr).deriv, (hasDerivAt_funf5 hs).deriv]
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hnum_lt : r * funf1 r < s * funf1 s :=
        mul_lt_mul'' hlt (strictMonoOn_funf1 hr hs hlt) hr.1.le (funf1_pos hr).le
      have hden_lt : √(1 - s ^ 2) ^ 3 < √(1 - r ^ 2) ^ 3 :=
        pow_lt_pow_left₀ (Real.sqrt_lt_sqrt h1s.le (by nlinarith [hr.1, hs.2, hlt]))
          (Real.sqrt_nonneg _) (by omega)
      rw [div_le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr h1r) 3) (pow_pos (Real.sqrt_pos.mpr h1s) 3)]
      exact mul_le_mul hnum_lt.le hden_lt.le
        (pow_nonneg (Real.sqrt_nonneg _) 3) (mul_pos hs.1 (funf1_pos hs)).le

theorem tendsto_funf5_nhdsGT_zero : Tendsto funf5 (𝓝[>] 0) (𝓝 2) := by
  have hnum : Tendsto (fun r : ℝ ↦ 1 + (1 - r ^ 2) * Real.artanh r / r) (𝓝[>] 0) (𝓝 (1 + 1)) :=
    tendsto_const_nhds.add tendsto_one_sub_sq_mul_artanh_div_nhdsGT_zero
  have hden : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 0) (𝓝 √(1 - 0 ^ 2)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (tendsto_id.pow 2))
    simpa using ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hdiv : Tendsto funf5 (𝓝[>] 0) (𝓝 ((1 + 1) / 1)) := hnum.div hden one_ne_zero
  rw [show ((1 + 1) / 1 : ℝ) = 2 by norm_num] at hdiv
  exact hdiv

theorem tendsto_funf5_nhdsLT_one : Tendsto funf5 (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hnum : Tendsto (fun r : ℝ ↦ 1 + (1 - r ^ 2) * Real.artanh r / r) (𝓝[<] 1) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_sub_sq_mul_artanh_div_nhdsLT_one
  rw [add_zero] at hnum
  have hden : Tendsto (fun r : ℝ ↦ (√(1 - r ^ 2))⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have ht : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 1) (𝓝 √(1 - 1 ^ 2)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (tendsto_id.pow 2))
      simpa using ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with r hr
      exact Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])
  have hprod := hnum.pos_mul_atTop zero_lt_one hden
  refine hprod.congr' ?_
  filter_upwards [hmem] with r hr
  rw [funf5_def]; ring

theorem image_funf5_Ioo : funf5 '' Ioo 0 1 = Set.Ioi 2 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop zero_lt_one strictMonoOn_funf5 ?_
    tendsto_funf5_nhdsGT_zero tendsto_funf5_nhdsLT_one
  intro r hr
  exact continuousWithinAt_funf5 hr

/-- Lemma 2.1(6): $f_6(r) = (r/\sqrt{1-r^2} - \sqrt{1-r^2}\mathrm{arth}\,r)/(\mathrm{arth}\,r - r)$
is strictly increasing from $(0, 1)$ onto $(2, \infty)$. -/
theorem strictMonoOn_funf6 : StrictMonoOn funf6 (Ioo 0 1) := by
  let g2 : ℝ → ℝ := fun r ↦ r / √(1 - r ^ 2) - √(1 - r ^ 2) * Real.artanh r
  let g3 : ℝ → ℝ := fun r ↦ Real.artanh r - r
  have hg2_der : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g2 ((r ^ 2 / (1 - r ^ 2)) * funf5 r) r := by
    intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsq_ne : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
    have hsq : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-r / √(1 - r ^ 2)) r := by
      have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r := by
        convert (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).pow 2) using 1
        push_cast; ring
      refine ((Real.hasDerivAt_sqrt h1r.ne').comp r hinner).congr_deriv ?_
      field_simp [hsq_ne]
    have hd := ((hasDerivAt_id' r).div hsq hsq_ne).sub (hsq.mul (Real.hasDerivAt_artanh hr'))
    refine hd.congr_deriv ?_
    rw [funf5_def]
    have hsq2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
    calc
      (1 * √(1 - r ^ 2) - r * (-r / √(1 - r ^ 2))) / √(1 - r ^ 2) ^ 2 -
          (-r / √(1 - r ^ 2) * Real.artanh r + √(1 - r ^ 2) * (1 - r ^ 2)⁻¹)
        = (√(1 - r ^ 2) ^ 2 + r ^ 2 + r * √(1 - r ^ 2) ^ 2 * Real.artanh r -
            √(1 - r ^ 2) ^ 4 * (1 - r ^ 2)⁻¹) / √(1 - r ^ 2) ^ 3 := by
          field_simp [h1r.ne', hsq_ne]; ring
      _ = ((1 - r ^ 2) + r ^ 2 + r * (1 - r ^ 2) * Real.artanh r -
            (1 - r ^ 2) ^ 2 * (1 - r ^ 2)⁻¹) / ((1 - r ^ 2) * √(1 - r ^ 2)) := by
          rw [show √(1 - r ^ 2) ^ 4 = (√(1 - r ^ 2) ^ 2) ^ 2 by ring,
            show √(1 - r ^ 2) ^ 3 = √(1 - r ^ 2) ^ 2 * √(1 - r ^ 2) by ring, hsq2]
      _ = r ^ 2 / (1 - r ^ 2) * ((1 + (1 - r ^ 2) * Real.artanh r / r) / √(1 - r ^ 2)) := by
          field_simp [hr.1.ne', h1r.ne', hsq_ne]; ring
  have hg3_der : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g3 (r ^ 2 / (1 - r ^ 2)) r := by
    intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    refine ((Real.hasDerivAt_artanh hr').sub (hasDerivAt_id' r)).congr_deriv ?_
    field_simp [h1r]; ring
  have hquot := strictMonoOn_div_of_tendsto_zero_left (f := g2) (g := g3)
    (fun r hr ↦ (hg2_der r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hg3_der r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hg3_der r hr).deriv]
      exact (div_pos (pow_pos hr.1 2) (by nlinarith [hr.1, hr.2])).ne')
    ?_ ?_ ?_
  · exact hquot
  · have ht : Tendsto g2 (𝓝 0) (𝓝 (g2 0)) :=
      (((continuousAt_id.div (Real.continuous_sqrt.continuousAt.comp
        ((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2))) (by norm_num)).sub
        ((Real.continuous_sqrt.continuousAt.comp ((continuousAt_const (y := (1 : ℝ))).sub
          (continuousAt_id.pow 2))).mul
            (Real.hasDerivAt_artanh (by norm_num)).continuousAt))).tendsto
    simpa [g2] using ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · have ht : Tendsto g3 (𝓝 0) (𝓝 (g3 0)) :=
      ((Real.hasDerivAt_artanh (by norm_num)).continuousAt.sub continuousAt_id).tendsto
    simpa [g3] using ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · intro r hr s hs hrs
    dsimp only
    rw [(hg2_der r hr).deriv, (hg3_der r hr).deriv, (hg2_der s hs).deriv, (hg3_der s hs).deriv]
    have hr_ne : r ^ 2 / (1 - r ^ 2) ≠ 0 :=
      (div_pos (pow_pos hr.1 2) (by nlinarith [hr.1, hr.2])).ne'
    have hs_ne : s ^ 2 / (1 - s ^ 2) ≠ 0 :=
      (div_pos (pow_pos hs.1 2) (by nlinarith [hs.1, hs.2])).ne'
    rw [mul_div_cancel_left₀ _ hr_ne, mul_div_cancel_left₀ _ hs_ne]
    exact strictMonoOn_funf5 hr hs hrs

theorem tendsto_funf6_nhdsGT_zero : Tendsto funf6 (𝓝[>] 0) (𝓝 2) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have h1 := tendsto_funf1_nhdsGT_zero
  have hsq : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 0) (𝓝 √(1 - 0 ^ 2)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub (tendsto_id.pow 2))
    simpa using ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h0 : HasSum (fun n : ℕ ↦ (1 / (2 * (n : ℝ) + 3)) * (0 : ℝ) ^ (2 * n)) (1 / 3) :=
    hasSum_even_zero (by norm_num)
  have hcont : ContinuousAt (fun x : ℝ ↦
      ∑' n : ℕ, (1 / (2 * (n : ℝ) + 3)) * x ^ (2 * n)) 0 := by
    have hu : Summable (fun n : ℕ ↦ (1 / (2 * (n : ℝ) + 3)) * (1 / 2 : ℝ) ^ (2 * n)) := by
      have hgeom : Summable (fun n : ℕ ↦ ((1 / 4 : ℝ)) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
      have hpow : (1 / 2 : ℝ) ^ (2 * n) = (1 / 4 : ℝ) ^ n := by
        rw [pow_mul]; norm_num
      rw [hpow]
      exact mul_le_of_le_one_left (by positivity)
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
    exact continuousAt_even_tsum (fun _ ↦ by positivity) hu
  have hart_sub : Tendsto (fun r : ℝ ↦ (Real.artanh r - r) / r ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have ht0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [h0.tsum_eq] at ht0
    refine ht0.congr' ?_
    filter_upwards [hmem] with r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_artanh_div hr' hr.1.ne')
    rw [Finset.sum_range_one] at hs
    simp only [Nat.cast_zero, mul_zero, pow_zero, zero_add, div_one] at hs
    have hdiv := hs.div_const (r ^ 2)
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
    have heq_rhs : (Real.artanh r / r - 1) / r ^ 2 = (Real.artanh r - r) / r ^ 3 := by
      field_simp [hr.1.ne', hr2]
    rw [heq_rhs] at hdiv
    rw [← hdiv.tsum_eq]
    refine tsum_congr fun n : ℕ ↦ ?_
    have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have h2n3' : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    push_cast
    field_simp [hr.1.ne', hr2, h2n3, h2n3']; ring
  have hdiv := h1.div (hsq.mul hart_sub) (by norm_num)
  rw [show (2 / 3 : ℝ) / (1 * (1 / 3)) = 2 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hmem] with r hr
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hsq_ne : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
  have hart_ne : Real.artanh r - r ≠ 0 := (sub_pos.mpr (lt_artanh_of_mem_Ioo hr)).ne'
  simp only [Pi.div_apply]
  rw [funf1_def, funf6_def]
  have hsq2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
  calc
    (r - (1 - r ^ 2) * Real.artanh r) / r ^ 3 / (√(1 - r ^ 2) * ((Real.artanh r - r) / r ^ 3))
      = (r - √(1 - r ^ 2) ^ 2 * Real.artanh r) / (√(1 - r ^ 2) * (Real.artanh r - r)) := by
        rw [hsq2]; field_simp [hr.1.ne', hsq_ne, hart_ne]
    _ = (r / √(1 - r ^ 2) - √(1 - r ^ 2) * Real.artanh r) / (Real.artanh r - r) := by
        field_simp [hsq_ne, hart_ne]

theorem tendsto_funf6_nhdsLT_one : Tendsto funf6 (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hsqrt1 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 1) (𝓝 √(1 - 1 ^ 2)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (tendsto_id.pow 2))
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hprod0 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2) * √(√((1 + r) / (1 - r)))) (𝓝[<] 1) (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ ↦ √((1 + r) * √(1 - r ^ 2))) (𝓝[<] 1) (𝓝 0) := by
      have hinner : Tendsto (fun r : ℝ ↦ (1 + r) * √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 ((1 + 1) * 0)) :=
        ((tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds).mul hsqrt1
      rw [mul_zero] at hinner
      have hcomp : Tendsto (fun r : ℝ ↦ √((1 + r) * √(1 - r ^ 2))) (𝓝[<] 1) (𝓝 √0) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hinner
      rwa [Real.sqrt_zero] at hcomp
    refine hlim.congr' ?_
    filter_upwards [hmem] with r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1mr : 0 < 1 - r := by linarith [hr.2]
    have h1pr : 0 < 1 + r := by linarith [hr.1]
    have hsq_eq : (1 - r ^ 2) ^ 2 * ((1 + r) / (1 - r)) = ((1 + r) * √(1 - r ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1r.le]
      field_simp [h1mr.ne']; ring
    have hinner_eq : (1 - r ^ 2) * √((1 + r) / (1 - r)) = (1 + r) * √(1 - r ^ 2) := by
      refine (sq_eq_sq₀ (mul_nonneg h1r.le (Real.sqrt_nonneg _))
        (mul_nonneg h1pr.le (Real.sqrt_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt (div_pos h1pr h1mr).le]
      exact hsq_eq
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt h1r.le, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg h1pr.le (Real.sqrt_nonneg _))]
    exact hinner_eq.symm
  have hart_bound : ∀ r ∈ Ioo (0 : ℝ) 1,
      Real.artanh r < 2 * √(√((1 + r) / (1 - r))) := by
    intro r hr
    have h1mr : 0 < 1 - r := by linarith [hr.2]
    have h1pr : 0 < 1 + r := by linarith [hr.1]
    set v : ℝ := √(√((1 + r) / (1 - r)))
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos h1pr h1mr))
    have hv4 : v ^ 4 = (1 + r) / (1 - r) := by
      have hv2 : v ^ 2 = √((1 + r) / (1 - r)) := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc
        v ^ 4 = (v ^ 2) ^ 2 := by ring
        _ = (√((1 + r) / (1 - r))) ^ 2 := by rw [hv2]
        _ = (1 + r) / (1 - r) := Real.sq_sqrt (div_pos h1pr h1mr).le
    rw [Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩, ← hv4, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hv_pos]
  have hterm1 : Tendsto (fun r : ℝ ↦ (r / √(1 - r ^ 2)) / (Real.artanh r - r)) (𝓝[<] 1) atTop := by
    have hlow : Tendsto (fun r : ℝ ↦ r / (2 * (√(1 - r ^ 2) * √(√((1 + r) / (1 - r))))))
        (𝓝[<] 1) atTop := by
      have hden_inv : Tendsto (fun r : ℝ ↦ (2 * (√(1 - r ^ 2) * √(√((1 + r) / (1 - r)))))⁻¹)
          (𝓝[<] 1) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · simpa using hprod0.const_mul (2 : ℝ)
        · filter_upwards [hmem] with r hr
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have h1mr : 0 < 1 - r := by linarith [hr.2]
          have h1pr : 0 < 1 + r := by linarith [hr.1]
          exact mul_pos two_pos (mul_pos (Real.sqrt_pos.mpr h1r)
            (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos h1pr h1mr))))
      have hr1 : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [div_eq_mul_inv] using hr1.pos_mul_atTop zero_lt_one hden_inv
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hlow
    filter_upwards [hmem] with r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1mr : 0 < 1 - r := by linarith [hr.2]
    have h1pr : 0 < 1 + r := by linarith [hr.1]
    have hsq_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
    have hv_pos : 0 < √(√((1 + r) / (1 - r))) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos h1pr h1mr))
    have hart_sub_pos : 0 < Real.artanh r - r := sub_pos.mpr (lt_artanh_of_mem_Ioo hr)
    have hsub_lt : Real.artanh r - r < 2 * √(√((1 + r) / (1 - r))) := by
      linarith [hart_bound r hr, hr.1]
    calc
      r / (2 * (√(1 - r ^ 2) * √(√((1 + r) / (1 - r)))))
        = (r / √(1 - r ^ 2)) / (2 * √(√((1 + r) / (1 - r)))) := by
            field_simp [hsq_pos.ne', hv_pos.ne']
      _ ≤ (r / √(1 - r ^ 2)) / (Real.artanh r - r) :=
            div_le_div_of_nonneg_left (div_pos hr.1 hsq_pos).le hart_sub_pos hsub_lt.le
  have hterm2 : Tendsto (fun r : ℝ ↦ -(√(1 - r ^ 2) * Real.artanh r / (Real.artanh r - r)))
      (𝓝[<] 1) (𝓝 0) := by
    have hart_top : Tendsto Real.artanh (𝓝[<] 1) atTop := tendsto_artanh_nhdsLT_one
    have hden_top : Tendsto (fun r : ℝ ↦ Real.artanh r + -1) (𝓝[<] 1) atTop :=
      hart_top.atTop_add tendsto_const_nhds
    have hlim0 : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2) * Real.artanh r / (Real.artanh r - r))
        (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((hprod0.const_mul (2 : ℝ)).div_atTop hden_top) ?_ ?_
      · filter_upwards [hmem] with r hr
        exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.artanh_nonneg hr.1.le))
          (sub_pos.mpr (lt_artanh_of_mem_Ioo hr)).le
      · filter_upwards [hmem, hart_top.eventually (eventually_gt_atTop (1 : ℝ))] with r hr hart1
        have hnum_le : √(1 - r ^ 2) * Real.artanh r ≤
            2 * (√(1 - r ^ 2) * √(√((1 + r) / (1 - r)))) := by
          have hb := hart_bound r hr
          nlinarith [Real.sqrt_nonneg (1 - r ^ 2)]
        have hden_ge : Real.artanh r + -1 ≤ Real.artanh r - r := by linarith [hr.2]
        have hden_pos : 0 < Real.artanh r + -1 := by linarith
        exact div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    simpa using hlim0.neg
  have hsum := hterm1.atTop_add hterm2
  refine hsum.congr' ?_
  filter_upwards [hmem] with r hr
  have hart_ne : Real.artanh r - r ≠ 0 := (sub_pos.mpr (lt_artanh_of_mem_Ioo hr)).ne'
  rw [funf6_def]; ring

theorem image_funf6_Ioo : funf6 '' Ioo 0 1 = Set.Ioi 2 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop zero_lt_one strictMonoOn_funf6 ?_
    tendsto_funf6_nhdsGT_zero tendsto_funf6_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hart_ne : Real.artanh r - r ≠ 0 := (sub_pos.mpr (lt_artanh_of_mem_Ioo hr)).ne'
  exact (((continuousAt_id.div (Real.continuous_sqrt.continuousAt.comp
    ((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2)))
    (Real.sqrt_pos.mpr h1r).ne').sub
    ((Real.continuous_sqrt.continuousAt.comp ((continuousAt_const (y := (1 : ℝ))).sub
      (continuousAt_id.pow 2))).mul (Real.hasDerivAt_artanh hr').continuousAt)).div
    ((Real.hasDerivAt_artanh hr').continuousAt.sub continuousAt_id) hart_ne).continuousWithinAt

end Papers.arxiv_2103_04072

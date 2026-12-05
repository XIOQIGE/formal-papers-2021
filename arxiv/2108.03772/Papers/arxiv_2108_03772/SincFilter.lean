module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pui Ho Lam, Hing Cheung So, Cheung Fat
   Chan, "Arbitrary order of convergence for Riesz fractional derivative via central difference
   method", arXiv:2108.03772v1, https://arxiv.org/abs/2108.03772. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Fractional Sinc Maclaurin Expansion and Flat Cosine Pre-Filter Design

Formalizes Section 2 (Part 1) of Lam, So, and Chan (`arXiv:2108.03772`):

1. **Sinc Maclaurin coefficients**: `sincHalfMaclaurin k = (-1)^k / ((2k + 1)! * 2^{2k})` of
   $\mathrm{sinc}(x / 2)$, proved equal to $\frac{1}{(2k)!} \frac{d^{2k}}{dx^{2k}}
   \mathrm{sinc}(x/2)\big|_{x=0}$ via `sincHalfMaclaurin_eq_iteratedDeriv`.
2. **Fractional-power sinc Maclaurin coefficients and remainder bound**: `sincPowMaclaurin α`
   defined by the recursive power-series binomial identity
   $(n+1) a_{n+1} = \sum_{k=1}^{n+1} (\alpha k - (n + 1 - k)) c_k a_{n+1-k}$, with closed-form
   evaluations `sincPowMaclaurin_zero`, `sincPowMaclaurin_one` ($-\alpha / 24$), and
   `sincPowMaclaurin_two` ($\alpha(5\alpha - 2)/5760$), together with the remainder bound
   `norm_sinc_rpow_sub_poly_le` on $[-\pi, \pi]$.
3. **Cosine pre-filter frequency response and linear system**: symmetric cosine filter response
   `cosineFilterResponse`, cosine Taylor matrix `cosineTaylorMatrix`, diagonal weight vector
   `diagOneTwo`, and lower-triangular Toeplitz matrix `sincToeplitzMatrix`.
4. **Pre-filter flatness theorem**: `sinc_rpow_mul_cosineFilterResponse_sub_one_le`, proving
   that any solution $g$ to the pre-filter linear system satisfies
   $\bigl|\mathrm{sinc}(x / 2)^\alpha \tilde{G}_\alpha(x) - 1\bigr| \le C |x|^{2 N_h + 2}$
   for all $x \in [-\pi, \pi]$.

## Main declarations

* `sincHalfMaclaurin`, `sincHalfMaclaurin_zero`, `sincHalfMaclaurin_one`,
  `sincHalfMaclaurin_two`, `sincHalfMaclaurin_eq_iteratedDeriv`.
* `sincPowMaclaurin`, `sincPowMaclaurin_succ_mul`, `sincPowMaclaurin_zero`,
  `sincPowMaclaurin_one`, `sincPowMaclaurin_two`, `norm_sinc_rpow_sub_poly_le`.
* `cosineFilterResponse`, `cosineTaylorMatrix`, `diagOneTwo`, `sincToeplitzMatrix`,
  `cosineFilterResponse_eq_sum_diagOneTwo`.
* `sinc_rpow_mul_cosineFilterResponse_sub_one_le`.

## Source correspondence

`RCDpdflatex.tex` (Section 2 of `arXiv:2108.03772v1`):
* Sinc Maclaurin coefficients (Eq. (43)): `sincHalfMaclaurin`,
  `sincHalfMaclaurin_eq_iteratedDeriv`.
* Fractional power sinc Maclaurin series & remainder (Eq. (21)):
  `sincPowMaclaurin`, `sincPowMaclaurin_one`, `sincPowMaclaurin_two`,
  `norm_sinc_rpow_sub_poly_le`.
* Cosine pre-filter frequency response (Eq. (22)):
  `cosineFilterResponse`.
* Cosine Taylor matrix & diagonal weights (Eq. (24)):
  `cosineTaylorMatrix`, `diagOneTwo`.
* Lower-triangular Toeplitz system (Eq. (25)):
  `sincToeplitzMatrix`, `sinc_rpow_mul_cosineFilterResponse_sub_one_le`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Nat Topology Real

namespace Papers.arxiv_2108_03772

/-! ### 1. Maclaurin Coefficients of `Real.sinc (x / 2)` -/

/-- The $2k$-th Maclaurin coefficient of $\mathrm{sinc}(x / 2)$:
$c_k = \frac{(-1)^k}{(2k + 1)!\,2^{2k}}$. -/
noncomputable def sincHalfMaclaurin (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((Nat.factorial (2 * k + 1) : ℝ) * (2 : ℝ) ^ (2 * k))

/-- Definitional unfolding of `sincHalfMaclaurin`. -/
theorem sincHalfMaclaurin_def (k : ℕ) :
    sincHalfMaclaurin k =
      (-1 : ℝ) ^ k / ((Nat.factorial (2 * k + 1) : ℝ) * (2 : ℝ) ^ (2 * k)) :=
  rfl

/-- Leading Maclaurin coefficient $c_0 = 1$. -/
@[simp]
theorem sincHalfMaclaurin_zero : sincHalfMaclaurin 0 = 1 := by
  simp [sincHalfMaclaurin_def]

/-- First nontrivial Maclaurin coefficient $c_1 = -1 / 24$. -/
theorem sincHalfMaclaurin_one : sincHalfMaclaurin 1 = -1 / 24 := by
  rw [sincHalfMaclaurin_def]; norm_num [Nat.factorial]

/-- Second nontrivial Maclaurin coefficient $c_2 = 1 / 1920$. -/
theorem sincHalfMaclaurin_two : sincHalfMaclaurin 2 = 1 / 1920 := by
  rw [sincHalfMaclaurin_def]; norm_num [Nat.factorial]

private lemma iteratedDeriv_comp_half (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) :
    ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun t : ℝ ↦ f (t / 2)) x = (2 : ℝ)⁻¹ ^ n * iteratedDeriv n f (x / 2)
  | 0, x => by simp
  | n + 1, x => by
    have heq : (iteratedDeriv n fun t : ℝ ↦ f (t / 2)) =
        fun t : ℝ ↦ (2 : ℝ)⁻¹ ^ n * iteratedDeriv n f (t / 2) :=
      funext fun t ↦ iteratedDeriv_comp_half f hf n t
    rw [iteratedDeriv_succ, iteratedDeriv_succ, heq]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) (x / 2) :=
      (hf.differentiable_iteratedDeriv n (WithTop.coe_lt_top (n : ℕ∞))).differentiableAt
    have hd : HasDerivAt (fun t : ℝ ↦ (2 : ℝ)⁻¹ ^ n * iteratedDeriv n f (t / 2))
        ((2 : ℝ)⁻¹ ^ n * (deriv (iteratedDeriv n f) (x / 2) * (2 : ℝ)⁻¹)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t / 2) (2 : ℝ)⁻¹ x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (2 : ℝ)⁻¹
      exact (hdiff.hasDerivAt.comp x hlin).const_mul ((2 : ℝ)⁻¹ ^ n)
    rw [hd.deriv, pow_succ]; ring

/-- Identification of `sincHalfMaclaurin k` with the normalized $(2k)$-th derivative of
$x \mapsto \mathrm{sinc}(x / 2)$ at $0$:
$c_k = \frac{1}{(2k)!} \frac{d^{2k}}{dx^{2k}} \mathrm{sinc}(x / 2)\big|_{x=0}$. -/
theorem sincHalfMaclaurin_eq_iteratedDeriv (k : ℕ) :
    sincHalfMaclaurin k =
      (iteratedDeriv (2 * k) (fun x : ℝ ↦ Real.sinc (x / 2)) 0) /
        (Nat.factorial (2 * k) : ℝ) := by
  rw [iteratedDeriv_comp_half Real.sinc PaperLib.Real.contDiff_sinc, zero_div,
    PaperLib.Real.iteratedDeriv_even_sinc_zero k, sincHalfMaclaurin_def, Nat.factorial_succ]
  have hfac : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hfac, h2k1]; rw [← mul_pow]; norm_num

/-! ### 2. Fractional-Power Sinc Maclaurin Coefficients and Taylor Remainder Bound -/

/-- Maclaurin coefficients $a_n(\alpha)$ of $\mathrm{sinc}(x / 2)^\alpha =
\sum_{n=0}^\infty a_n(\alpha) x^{2n}$, defined by $a_0(\alpha) = 1$ and the recursive
power-series binomial formula
$(n + 1)\,a_{n+1}(\alpha) = \sum_{k=1}^{n+1} (\alpha k - (n + 1 - k))\,c_k\,a_{n+1-k}(\alpha)$. -/
noncomputable def sincPowMaclaurin (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      ((n + 1 : ℝ))⁻¹ *
        ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
          (α * (k.1 : ℝ) - ((n + 1 - k.1 : ℕ) : ℝ)) *
            sincHalfMaclaurin k.1 * sincPowMaclaurin α (n + 1 - k.1)
termination_by n => n
decreasing_by
  have hk := Finset.mem_Icc.mp k.2
  omega

/-- Base coefficient $a_0(\alpha) = 1$. -/
@[simp]
theorem sincPowMaclaurin_zero (α : ℝ) : sincPowMaclaurin α 0 = 1 := by
  rw [sincPowMaclaurin.eq_1]

/-- Defining recurrence $(n + 1)\,a_{n+1}(\alpha) =
\sum_{k=1}^{n+1} (\alpha k - (n + 1 - k))\,c_k\,a_{n+1-k}(\alpha)$. -/
theorem sincPowMaclaurin_succ_mul (α : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * sincPowMaclaurin α (n + 1) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (α * (k : ℝ) - ((n + 1 - k : ℕ) : ℝ)) *
          sincHalfMaclaurin k * sincPowMaclaurin α (n + 1 - k) := by
  rw [sincPowMaclaurin.eq_2, Finset.sum_attach (Finset.Icc 1 (n + 1)) fun k ↦
    (α * (k : ℝ) - ((n + 1 - k : ℕ) : ℝ)) * sincHalfMaclaurin k * sincPowMaclaurin α (n + 1 - k)]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hn]

/-- First nontrivial coefficient $a_1(\alpha) = -\alpha / 24$. -/
theorem sincPowMaclaurin_one (α : ℝ) : sincPowMaclaurin α 1 = -α / 24 := by
  have h := sincPowMaclaurin_succ_mul α 0
  simp only [Nat.reduceAdd, Nat.cast_one, one_mul, Finset.Icc_self, Finset.sum_singleton,
    tsub_self, Nat.cast_zero, sub_zero, sincPowMaclaurin_zero, mul_one,
    sincHalfMaclaurin_one] at h
  linarith

/-- Second nontrivial coefficient $a_2(\alpha) = \alpha(5\alpha - 2) / 5760$. -/
theorem sincPowMaclaurin_two (α : ℝ) :
    sincPowMaclaurin α 2 = α * (5 * α - 2) / 5760 := by
  have h := sincPowMaclaurin_succ_mul α 1
  rw [show (1 + 1 : ℕ) = 2 by norm_num, show Finset.Icc 1 2 = insert 1 {2} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceSubDiff, tsub_self, Nat.cast_zero,
    sub_zero, sincPowMaclaurin_zero, sincPowMaclaurin_one, sincHalfMaclaurin_one,
    sincHalfMaclaurin_two] at h
  linarith

private lemma alternating_partial_sum_bounds {b : ℕ → ℝ}
    (hb0 : ∀ k, 0 ≤ b k) (hant : Antitone b) (N : ℕ) :
    b 0 - b 1 ≤ ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * b k ∧
      ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * b k ≤ b 0 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | k
    · simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
      exact ⟨by linarith [hb0 1], le_rfl⟩
    · simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
        one_mul, pow_one, neg_one_mul]
      exact ⟨by linarith, by linarith [hb0 1]⟩
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hsp1 : ∑ i ∈ Finset.range (k + 2), (-1 : ℝ) ^ i * b i =
          (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * b i) + (-1 : ℝ) ^ (k + 1) * b (k + 1) :=
        Finset.sum_range_succ _ _
      have hsp2 : ∑ i ∈ Finset.range (k + 3), (-1 : ℝ) ^ i * b i =
          (∑ i ∈ Finset.range (k + 2), (-1 : ℝ) ^ i * b i) + (-1 : ℝ) ^ (k + 2) * b (k + 2) :=
        Finset.sum_range_succ _ _
      have hle : b (k + 2) ≤ b (k + 1) := hant (by omega)
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hp1 : (-1 : ℝ) ^ (m + m + 1) = -1 := by
          rw [pow_succ, ← two_mul, pow_mul]; norm_num
        have hp2 : (-1 : ℝ) ^ (m + m + 2) = 1 := by
          rw [show m + m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
        rw [hp1] at hsp1; rw [hp2] at hsp2
        exact ⟨by linarith [ih1.1, hb0 (m + m + 2), hsp2], by linarith [ih0.2, hsp1, hsp2]⟩
      · have hp1 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
        have hp2 : (-1 : ℝ) ^ (2 * m + 1 + 2) = -1 := by
          rw [show 2 * m + 1 + 2 = (2 * (m + 1)) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hp1] at hsp1; rw [hp2] at hsp2
        exact ⟨by linarith [ih0.1, hsp1, hsp2], by linarith [ih1.2, hb0 (2 * m + 1 + 2), hsp2]⟩

private lemma abs_tsum_alternating_sub_sum_le {b : ℕ → ℝ} {S : ℝ}
    (hb0 : ∀ k, 0 ≤ b k) {M : ℕ} (hant : ∀ k, M ≤ k → b (k + 1) ≤ b k)
    (hsum : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * b k) S) :
    |S - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * b k| ≤ b M := by
  have hsum' : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * b k)
      ((S - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * b k) +
        ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * b k) := by rwa [sub_add_cancel]
  have htail : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * b (M + k))
      ((-1 : ℝ) ^ M * (S - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * b k)) := by
    refine (((hasSum_nat_add_iff M).mpr hsum').mul_left ((-1 : ℝ) ^ M)).congr_fun fun k ↦ ?_
    rw [add_comm k M, pow_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hantM : Antitone fun k : ℕ ↦ b (M + k) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [show M + (k + 1) = (M + k) + 1 by omega]; exact hant (M + k) (by omega)
  have hpart : ∀ N : ℕ,
      0 ≤ ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * b (M + k) ∧
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * b (M + k) ≤ b M := fun N ↦ by
    have hbM := alternating_partial_sum_bounds (fun k ↦ hb0 (M + k)) hantM N
    simp only [add_zero] at hbM
    have h0 : b (M + 1) ≤ b M := by simpa using hantM (Nat.zero_le 1)
    exact ⟨by linarith [hbM.1], hbM.2⟩
  have hlim_nn : 0 ≤ (-1 : ℝ) ^ M * (S - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * b k) :=
    ge_of_tendsto' (htail.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) fun N ↦ (hpart N).1
  have hlim_le : (-1 : ℝ) ^ M * (S - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * b k) ≤ b M :=
    le_of_tendsto' (htail.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) fun N ↦ (hpart N).2
  have habs : |(-1 : ℝ) ^ M * (S - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * b k)| =
      |S - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * b k| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonneg hlim_nn]; exact hlim_le

private lemma poly_vanish_tail_bound {ι : Type*} (s : Finset ι) (c : ι → ℝ) (d : ι → ℕ)
    (M : ℕ) (hvan : ∀ n < M, (∑ i ∈ s, if d i = n then c i else 0) = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht16 : t ≤ 16) :
    |∑ i ∈ s, c i * t ^ d i| ≤
      (∑ i ∈ s, if M ≤ d i then |c i| * (16 : ℝ) ^ (d i - M) else 0) * t ^ M := by
  have hsplit : ∑ i ∈ s, c i * t ^ d i =
      (∑ i ∈ s, if M ≤ d i then c i * t ^ d i else 0) +
      ∑ n ∈ Finset.range M, (∑ i ∈ s, if d i = n then c i else 0) * t ^ n := by
    simp_rw [Finset.sum_mul, Finset.sum_comm (s := Finset.range M) (t := s),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hM : M ≤ d i
    · simp only [hM, ↓reduceIte]
      rw [Finset.sum_eq_zero fun n hn ↦ by
        simp [show d i ≠ n by have := Finset.mem_range.mp hn; omega], add_zero]
    · simp only [hM, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single (d i)]
      · simp
      · intro n _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hzero : ∑ n ∈ Finset.range M, (∑ i ∈ s, if d i = n then c i else 0) * t ^ n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by rw [hvan n (Finset.mem_range.mp hn), zero_mul]
  rw [hsplit, hzero, add_zero, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs with hM
  · have hpow_le : t ^ (d i - M) ≤ (16 : ℝ) ^ (d i - M) := pow_le_pow_left₀ ht0 ht16 _
    conv_lhs => rw [show d i = (d i - M) + M by omega, pow_add]
    rw [← mul_assoc, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0 _),
      abs_of_nonneg (pow_nonneg ht0 _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)) (pow_nonneg ht0 _)
  · simp

private lemma sq_bounds_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    0 ≤ x ^ 2 ∧ x ^ 2 ≤ 16 ∧ |x| ≤ 4 := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  exact ⟨sq_nonneg x, by nlinarith [hx.1, hx.2, Real.pi_pos],
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

private lemma rpow_le_max_on_Icc (p : ℝ) {s : ℝ} (hs1 : 1 / 3 ≤ s) (hs2 : s ≤ 1) :
    s ^ p ≤ max ((1 / 3 : ℝ) ^ p) 1 := by
  rcases le_or_gt 0 p with hexp | hexp
  · exact (Real.rpow_le_one (by linarith) hs2 hexp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hs1 hexp.le).trans (le_max_left _ _)

private noncomputable def sincHalfPoly (N_h : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N_h + 1), sincHalfMaclaurin k * u ^ k

private noncomputable def sincPowPoly (α : ℝ) (N_h : ℕ) (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N_h + 1), sincPowMaclaurin α n * u ^ n

private lemma hasSum_sinc_half (x : ℝ) :
    HasSum (fun k : ℕ ↦ sincHalfMaclaurin k * x ^ (2 * k)) (Real.sinc (x / 2)) := by
  have hC := (PaperLib.Complex.hasSum_sinc ((x / 2 : ℝ) : ℂ)).map
    Complex.reCLM Complex.reCLM.continuous
  simp only [Function.comp_def, Complex.reCLM_apply, PaperLib.Complex.sinc_ofReal,
    Complex.ofReal_re] at hC
  refine hC.congr_fun fun k ↦ ?_
  simp only [sincHalfMaclaurin_def, Complex.ofReal_div, Complex.ofReal_ofNat, div_pow]
  have hre : ((-1 : ℂ) ^ k * ((x : ℂ) ^ (2 * k) / (2 : ℂ) ^ (2 * k)) /
      (Nat.factorial (2 * k + 1) : ℂ)).re =
      (-1 : ℝ) ^ k * (x ^ (2 * k) / (2 : ℝ) ^ (2 * k)) / (Nat.factorial (2 * k + 1) : ℝ) := by
    norm_cast
  rw [hre]; ring

private lemma sincHalfTerm_antitone {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 16) :
    Antitone fun k : ℕ ↦ u ^ k / ((Nat.factorial (2 * k + 1) : ℝ) * (2 : ℝ) ^ (2 * k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hden : 0 < (Nat.factorial (2 * k + 1) : ℝ) * (2 : ℝ) ^ (2 * k) := by positivity
  have hfac : (Nat.factorial (2 * (k + 1) + 1) : ℝ) * (2 : ℝ) ^ (2 * (k + 1)) =
      (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * 4 *
        ((Nat.factorial (2 * k + 1) : ℝ) * (2 : ℝ) ^ (2 * k)) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; push_cast; ring
  rw [hfac, pow_succ, div_le_div_iff₀ (by positivity) hden]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : u ^ k * u ≤ u ^ k * ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * 4) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hu0 k)
  nlinarith

private lemma sincHalfPoly_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 16) (N_h : ℕ) :
    1 / 3 ≤ sincHalfPoly N_h u ∧ sincHalfPoly N_h u ≤ 1 := by
  let b : ℕ → ℝ := fun k ↦ u ^ k / ((Nat.factorial (2 * k + 1) : ℝ) * (2 : ℝ) ^ (2 * k))
  have hsum_eq : sincHalfPoly N_h u = ∑ k ∈ Finset.range (N_h + 1), (-1 : ℝ) ^ k * b k :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [sincHalfMaclaurin_def, b]; ring
  have hbounds := alternating_partial_sum_bounds (fun k ↦ by positivity)
    (sincHalfTerm_antitone hu0 hu1) N_h
  have hb0 : b 0 = 1 := by simp [b]
  have hb1 : b 1 = u / 24 := by simp only [b, pow_one]; norm_num [Nat.factorial]
  rw [hsum_eq]; exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩

private lemma sinc_half_bounds_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    1 / 3 ≤ Real.sinc (x / 2) ∧ Real.sinc (x / 2) ≤ 1 := by
  obtain ⟨hu0, hu1, _⟩ := sq_bounds_on_Icc hx
  have ht := (hasSum_sinc_half x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hcomp : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1), sincHalfMaclaurin k * x ^ (2 * k)) =
        sincHalfPoly N (x ^ 2) := fun N ↦ by simp only [sincHalfPoly, ← pow_mul]
  refine ⟨ge_of_tendsto' ht fun N ↦ ?_, le_of_tendsto' ht fun N ↦ ?_⟩
  · dsimp only [Function.comp_def]; rw [hcomp N]; exact (sincHalfPoly_bounds hu0 hu1 N).1
  · dsimp only [Function.comp_def]; rw [hcomp N]; exact (sincHalfPoly_bounds hu0 hu1 N).2

private lemma abs_sinc_half_sub_poly_le {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi)
    (N_h : ℕ) :
    |Real.sinc (x / 2) - sincHalfPoly N_h (x ^ 2)| ≤ |x| ^ (2 * N_h + 2) := by
  obtain ⟨hu0, hu1, _⟩ := sq_bounds_on_Icc hx
  let b : ℕ → ℝ := fun k ↦
    (x ^ 2) ^ k / ((Nat.factorial (2 * k + 1) : ℝ) * (2 : ℝ) ^ (2 * k))
  have hsum : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * b k) (Real.sinc (x / 2)) :=
    (hasSum_sinc_half x).congr_fun fun k ↦ by simp only [sincHalfMaclaurin_def, b, ← pow_mul]; ring
  have hpoly : sincHalfPoly N_h (x ^ 2) = ∑ k ∈ Finset.range (N_h + 1), (-1 : ℝ) ^ k * b k :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [sincHalfMaclaurin_def, b]; ring
  rw [hpoly]
  have hrem := abs_tsum_alternating_sub_sum_le (M := N_h + 1) (fun k ↦ by positivity)
    (fun k _ ↦ sincHalfTerm_antitone hu0 hu1 (Nat.le_succ k)) hsum
  have hxpow : (x ^ 2) ^ (N_h + 1) = |x| ^ (2 * N_h + 2) := by rw [← sq_abs, ← pow_mul]; ring_nf
  have hden : (1 : ℝ) ≤
      (Nat.factorial (2 * (N_h + 1) + 1) : ℝ) * (2 : ℝ) ^ (2 * (N_h + 1)) := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial (2 * (N_h + 1) + 1) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (N_h + 1)) := one_le_pow₀ (by norm_num)
    nlinarith
  have hbound : b (N_h + 1) ≤ |x| ^ (2 * N_h + 2) := by
    dsimp only [b]; rw [hxpow]; exact div_le_self (pow_nonneg (abs_nonneg x) _) hden
  exact hrem.trans hbound

private lemma icc_one_eq_image_range (M : ℕ) :
    Finset.Icc 1 M = (Finset.range M).image (· + 1) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, hmk⟩ ↦ ⟨by omega, by omega⟩⟩

private lemma sincPowPoly_ode_coeff_vanish (α : ℝ) (N_h : ℕ) {n : ℕ} (hn : n < N_h) :
    (∑ p ∈ Finset.range (N_h + 1) ×ˢ Finset.range N_h,
      if p.1 + p.2 = n then
        sincHalfMaclaurin p.1 * (((p.2 + 1 : ℕ) : ℝ) * sincPowMaclaurin α (p.2 + 1))
      else 0) -
    α * (∑ p ∈ Finset.Icc 1 N_h ×ˢ Finset.range (N_h + 1),
      if (p.1 - 1) + p.2 = n then
        ((p.1 : ℝ) * sincHalfMaclaurin p.1) * sincPowMaclaurin α p.2
      else 0) = 0 := by
  simp_rw [Finset.sum_product]
  have hsum1 :
      (∑ k ∈ Finset.range (N_h + 1), ∑ j ∈ Finset.range N_h,
        if k + j = n then
          sincHalfMaclaurin k * (((j + 1 : ℕ) : ℝ) * sincPowMaclaurin α (j + 1))
        else 0) =
      ((n + 1 : ℕ) : ℝ) * sincPowMaclaurin α (n + 1) +
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1 - k : ℕ) : ℝ) * sincHalfMaclaurin k * sincPowMaclaurin α (n + 1 - k) := by
    have hinner : ∀ k ∈ Finset.range (N_h + 1),
        (∑ j ∈ Finset.range N_h,
          if k + j = n then
            sincHalfMaclaurin k * (((j + 1 : ℕ) : ℝ) * sincPowMaclaurin α (j + 1))
          else 0) =
        if k ≤ n then
          sincHalfMaclaurin k * (((n - k + 1 : ℕ) : ℝ) * sincPowMaclaurin α (n - k + 1))
        else 0 := fun k _ ↦ by
      by_cases hk : k ≤ n
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single (n - k)]
        · simp [show k + (n - k) = n by omega]
        · intro j _ hne; simp [show k + j ≠ n by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hk, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [show k + j ≠ n by omega]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
      show (Finset.range (N_h + 1)).filter (fun k ↦ k ≤ n) = Finset.range (n + 1) by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.sum_range_succ']
    simp only [Nat.sub_zero, sincHalfMaclaurin_zero, one_mul, add_comm]
    congr 1
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul,
      zero_add, icc_one_eq_image_range n, Finset.sum_image (fun _ _ _ _ hab ↦ by omega)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [show n + 1 - (k + 1) = n - k by omega, show 1 + (n - (k + 1)) = n - k by omega]; ring
  have hsum2 :
      (∑ k ∈ Finset.Icc 1 N_h, ∑ j ∈ Finset.range (N_h + 1),
        if (k - 1) + j = n then
          ((k : ℝ) * sincHalfMaclaurin k) * sincPowMaclaurin α j
        else 0) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (k : ℝ) * sincHalfMaclaurin k * sincPowMaclaurin α (n + 1 - k) := by
    have hinner : ∀ k ∈ Finset.Icc 1 N_h,
        (∑ j ∈ Finset.range (N_h + 1),
          if (k - 1) + j = n then
            ((k : ℝ) * sincHalfMaclaurin k) * sincPowMaclaurin α j
          else 0) =
        if k ≤ n + 1 then
          ((k : ℝ) * sincHalfMaclaurin k) * sincPowMaclaurin α (n + 1 - k)
        else 0 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      by_cases hkn : k ≤ n + 1
      · simp only [hkn, ↓reduceIte]
        rw [Finset.sum_eq_single (n + 1 - k)]
        · simp [show (k - 1) + (n + 1 - k) = n by omega]
        · intro j _ hne; simp [show k - 1 + j ≠ n by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hkn, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [show k - 1 + j ≠ n by omega]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
      show (Finset.Icc 1 N_h).filter (fun k ↦ k ≤ n + 1) = Finset.Icc 1 (n + 1) by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
  rw [hsum1, hsum2, sincPowMaclaurin_succ_mul, Finset.mul_sum, add_sub_assoc,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ ↦ by ring

private lemma abs_sincPowPoly_sub_rpow_le (α : ℝ) (N_h : ℕ) :
    ∃ C > 0, ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi ^ 2),
      |sincPowPoly α N_h u - (sincHalfPoly N_h u) ^ α| ≤ C * u ^ (N_h + 1) := by
  let Q : ℝ → ℝ := sincHalfPoly N_h
  let Q' : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 N_h, (k : ℝ) * sincHalfMaclaurin k * t ^ (k - 1)
  let R : ℝ → ℝ := sincPowPoly α N_h
  let R' : ℝ → ℝ := fun t ↦
    ∑ j ∈ Finset.range N_h, ((j + 1 : ℕ) : ℝ) * sincPowMaclaurin α (j + 1) * t ^ j
  let D : ℝ → ℝ := fun t ↦ Q t * R' t - α * Q' t * R t
  have hQ_deriv : ∀ t : ℝ, HasDerivAt Q (Q' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.range (N_h + 1), sincHalfMaclaurin k * s ^ k)
        (∑ k ∈ Finset.range (N_h + 1), sincHalfMaclaurin k * ((k : ℝ) * t ^ (k - 1))) t := by
      convert HasDerivAt.sum (u := Finset.range (N_h + 1))
        fun k _ ↦ (HasDerivAt.pow (hasDerivAt_id t) k).const_mul (sincHalfMaclaurin k) using 1
      · ext s; simp
      · simp
    refine h1.congr_deriv ?_
    dsimp only [Q']
    rw [Finset.sum_range_succ', icc_one_eq_image_range N_h,
      Finset.sum_image (fun _ _ _ _ hab ↦ by omega)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by simp; ring
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (R' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ∑ n ∈ Finset.range (N_h + 1), sincPowMaclaurin α n * s ^ n)
        (∑ n ∈ Finset.range (N_h + 1), sincPowMaclaurin α n * ((n : ℝ) * t ^ (n - 1))) t := by
      convert HasDerivAt.sum (u := Finset.range (N_h + 1))
        fun n _ ↦ (HasDerivAt.pow (hasDerivAt_id t) n).const_mul (sincPowMaclaurin α n) using 1
      · ext s; simp
      · simp
    refine h1.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
  let s1 := Finset.range (N_h + 1) ×ˢ Finset.range N_h
  let s2 := Finset.Icc 1 N_h ×ˢ Finset.range (N_h + 1)
  let c : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ
    | .inl p => sincHalfMaclaurin p.1 * (((p.2 + 1 : ℕ) : ℝ) * sincPowMaclaurin α (p.2 + 1))
    | .inr p => -α * (((p.1 : ℝ) * sincHalfMaclaurin p.1) * sincPowMaclaurin α p.2)
  let d : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ
    | .inl p => p.1 + p.2
    | .inr p => (p.1 - 1) + p.2
  have hD_sum : ∀ t : ℝ, D t = ∑ x ∈ s1.disjSum s2, c x * t ^ d x := fun t ↦ by
    rw [Finset.sum_disjSum, Finset.sum_product, Finset.sum_product]
    have h1 : Q t * R' t = ∑ x ∈ Finset.range (N_h + 1), ∑ y ∈ Finset.range N_h,
        c (.inl (x, y)) * t ^ d (.inl (x, y)) := by
      dsimp only [Q, sincHalfPoly, R', c, d]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
    have h2 : -(α * Q' t * R t) = ∑ x ∈ Finset.Icc 1 N_h, ∑ y ∈ Finset.range (N_h + 1),
        c (.inr (x, y)) * t ^ d (.inr (x, y)) := by
      have hneg : -(α * Q' t * R t) =
          (∑ k ∈ Finset.Icc 1 N_h, (-α * ((k : ℝ) * sincHalfMaclaurin k)) * t ^ (k - 1)) * R t := by
        dsimp only [Q']
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hneg]; dsimp only [R, sincPowPoly, c, d]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
    dsimp only [D]; rw [sub_eq_add_neg, h1, h2]
  let M_D : ℝ := (∑ x ∈ s1.disjSum s2, if N_h ≤ d x then |c x| * (16 : ℝ) ^ (d x - N_h) else 0) + 1
  have hMD_pos : 0 < M_D := by positivity
  have hQ_range : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi ^ 2), Q t ∈ Set.Icc (1 / 3 : ℝ) 1 := fun t ht ↦ by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    exact sincHalfPoly_bounds ht.1 (by nlinarith [ht.1, ht.2, Real.pi_pos]) N_h
  have hD : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi ^ 2), |D t| ≤ M_D * t ^ N_h := fun t ht ↦ by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    rw [hD_sum]
    have hb := poly_vanish_tail_bound (s1.disjSum s2) c d N_h (fun n hn ↦ by
      rw [Finset.sum_disjSum]
      have h1 : (∑ p ∈ s2, if d (.inr p) = n then c (.inr p) else 0) =
          -α * ∑ p ∈ s2, if (p.1 - 1) + p.2 = n then
            ((p.1 : ℝ) * sincHalfMaclaurin p.1) * sincPowMaclaurin α p.2 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp [c, d]; split_ifs <;> ring
      rw [h1]; linarith [sincPowPoly_ode_coeff_vanish α N_h hn])
      ht.1 (by nlinarith [ht.1, ht.2, Real.pi_pos])
    have hnonneg : 0 ≤ t ^ N_h := pow_nonneg ht.1 N_h
    nlinarith
  let H : ℝ → ℝ := fun t ↦ R t * (Q t) ^ (-α)
  let H' : ℝ → ℝ := fun t ↦ D t * (Q t) ^ (-α - 1)
  have hH_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi ^ 2), HasDerivAt H (H' t) t := fun t ht ↦ by
    have hQt_pos : 0 < Q t := by linarith [(hQ_range t ht).1]
    refine ((hR_deriv t).mul ((hQ_deriv t).rpow_const (Or.inl hQt_pos.ne'))).congr_deriv ?_
    have hsplit : (Q t) ^ (-α) = Q t * (Q t) ^ (-α - 1) := by
      conv_lhs => rw [show -α = 1 + (-α - 1) by ring, Real.rpow_add hQt_pos, Real.rpow_one]
    dsimp only [H', D]; rw [hsplit]; ring
  let M_Qneg : ℝ := max ((1 / 3 : ℝ) ^ (-α - 1)) 1
  let M_Qpos : ℝ := max ((1 / 3 : ℝ) ^ α) 1
  have hMQn : 0 < M_Qneg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMQp : 0 < M_Qpos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M_Qpos * (M_D * M_Qneg), mul_pos hMQp (mul_pos hMD_pos hMQn), fun u hu ↦ ?_⟩
  have hH0 : H 0 = 1 := by
    simp only [H, Q, R, sincHalfPoly, sincPowPoly, Finset.sum_range_succ',
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, zero_add, pow_zero,
      mul_one, sincPowMaclaurin_zero, sincHalfMaclaurin_zero, Real.one_rpow]
  have hmvt := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦
      (hH_deriv t ⟨(Set.mem_Icc.mp ht).1, (Set.mem_Icc.mp ht).2.trans hu.2⟩).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht' := Set.mem_Icc.mp ht
      have ht_pi : t ∈ Set.Icc (0 : ℝ) (Real.pi ^ 2) := ⟨ht'.1, ht'.2.trans hu.2⟩
      have hQt := hQ_range t ht_pi
      rw [Real.norm_eq_abs, show H' t = D t * (Q t) ^ (-α - 1) from rfl, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (by linarith [hQt.1]) _)]
      have h1 := mul_le_mul (hD t ht_pi) (rpow_le_max_on_Icc (-α - 1) hQt.1 hQt.2)
        (Real.rpow_nonneg (by linarith [hQt.1]) _) (mul_nonneg hMD_pos.le (pow_nonneg ht'.1 _))
      have h2 : M_D * t ^ N_h * M_Qneg ≤ M_D * M_Qneg * u ^ N_h := by
        rw [mul_right_comm]
        gcongr
        · exact ht'.1
        · exact ht'.2
      exact h1.trans h2)
    (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
  rw [hH0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1,
    mul_assoc, ← pow_succ] at hmvt
  have hQu := hQ_range u hu
  have hQu_pos : 0 < Q u := by linarith [hQu.1]
  have hRu_eq : R u - (Q u) ^ α = (H u - 1) * (Q u) ^ α := by
    dsimp only [H]; rw [sub_mul, one_mul, mul_assoc, ← Real.rpow_add hQu_pos,
      neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hRu_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hQu_pos _)]
  have hfin := mul_le_mul hmvt (rpow_le_max_on_Icc α hQu.1 hQu.2)
    (Real.rpow_nonneg hQu_pos.le _)
    (mul_nonneg (mul_nonneg hMD_pos.le hMQn.le) (pow_nonneg hu.1 _))
  linarith [show (M_D * M_Qneg * u ^ (N_h + 1)) * M_Qpos =
    M_Qpos * (M_D * M_Qneg) * u ^ (N_h + 1) by ring]

private lemma norm_sinc_rpow_sub_poly_le_any (α : ℝ) (N_h : ℕ) :
    ∃ C > 0, ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.sinc (x / 2) ^ α -
        ∑ n ∈ Finset.range (N_h + 1), sincPowMaclaurin α n * x ^ (2 * n)| ≤
        C * |x| ^ (2 * N_h + 2) := by
  obtain ⟨C_poly, hC_poly, hpoly⟩ := abs_sincPowPoly_sub_rpow_le α N_h
  let L : ℝ := |α| * max ((1 / 3 : ℝ) ^ (α - 1)) 1 + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨L + C_poly, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨hu0, hu16, _⟩ := sq_bounds_on_Icc hx
  have hu : x ^ 2 ∈ Set.Icc (0 : ℝ) (Real.pi ^ 2) :=
    ⟨hu0, by nlinarith [hx.1, hx.2, Real.pi_pos]⟩
  have hrpow_lip : |Real.sinc (x / 2) ^ α - (sincHalfPoly N_h (x ^ 2)) ^ α| ≤
      L * |Real.sinc (x / 2) - sincHalfPoly N_h (x ^ 2)| := by
    have hmvt := (convex_Icc (1 / 3 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := L) (f := fun s : ℝ ↦ s ^ α) (f' := fun s : ℝ ↦ α * s ^ (α - 1))
      (fun s hs ↦ by
        have hs_pos : 0 < s := by linarith [hs.1]
        simpa using ((hasDerivAt_id s).rpow_const (Or.inl hs_pos.ne')).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs_pos : 0 < s := by linarith [hs.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
        have hbd := mul_le_mul_of_nonneg_left (rpow_le_max_on_Icc (α - 1) hs.1 hs.2) (abs_nonneg α)
        have hL_eq : L = |α| * max ((1 / 3 : ℝ) ^ (α - 1)) 1 + 1 := rfl
        linarith)
      (sincHalfPoly_bounds hu0 hu16 N_h) (sinc_half_bounds_on_Icc hx)
    simpa [Real.norm_eq_abs] using hmvt
  have hsum_eq :
      (∑ n ∈ Finset.range (N_h + 1), sincPowMaclaurin α n * x ^ (2 * n)) =
        sincPowPoly α N_h (x ^ 2) := by simp only [sincPowPoly, ← pow_mul]
  have hpow_eq : (x ^ 2) ^ (N_h + 1) = |x| ^ (2 * N_h + 2) := by rw [← sq_abs, ← pow_mul]; ring_nf
  rw [hsum_eq]
  have h1 :=
    hrpow_lip.trans (mul_le_mul_of_nonneg_left (abs_sinc_half_sub_poly_le hx N_h) hL_pos.le)
  have h2 := hpoly (x ^ 2) hu
  rw [hpow_eq] at h2
  have htri := abs_sub_le (Real.sinc (x / 2) ^ α) ((sincHalfPoly N_h (x ^ 2)) ^ α)
    (sincPowPoly α N_h (x ^ 2))
  rw [abs_sub_comm ((sincHalfPoly N_h (x ^ 2)) ^ α)] at htri
  linarith [show L * |x| ^ (2 * N_h + 2) + C_poly * |x| ^ (2 * N_h + 2) =
    (L + C_poly) * |x| ^ (2 * N_h + 2) by ring]

/-- Taylor remainder bound for the fractional power of $\mathrm{sinc}(x / 2)$: for any exponent
$\alpha \in \mathbb{R}$ and truncation order $N_h \in \mathbb{N}$, there exists $C > 0$ such that
$\bigl|\mathrm{sinc}(x / 2)^\alpha - \sum_{n=0}^{N_h} a_n(\alpha) x^{2n}\bigr| \le
C |x|^{2 N_h + 2}$ for all $x \in [-\pi, \pi]$. -/
theorem norm_sinc_rpow_sub_poly_le (α : ℝ) (N_h : ℕ) :
    ∃ C > 0, ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.sinc (x / 2) ^ α -
        ∑ n ∈ Finset.range (N_h + 1), sincPowMaclaurin α n * x ^ (2 * n)| ≤
        C * |x| ^ (2 * N_h + 2) :=
  norm_sinc_rpow_sub_poly_le_any α N_h

/-! ### 3. Cosine Pre-Filter Frequency Response and Linear System -/

/-- Symmetric cosine pre-filter frequency response
$$\tilde{G}_\alpha(x) = g_0 + 2 \sum_{m=1}^{N_h} g_m \cos(m x).$$ -/
noncomputable def cosineFilterResponse (N_h : ℕ) (g : Fin (N_h + 1) → ℝ) (x : ℝ) : ℝ :=
  g 0 + 2 * ∑ m ∈ (Finset.Icc 1 N_h).attach,
    g ⟨m.1, by have := m.2; rw [Finset.mem_Icc] at this; omega⟩ * Real.cos ((m.1 : ℝ) * x)

/-- Definitional unfolding of `cosineFilterResponse`. -/
theorem cosineFilterResponse_def (N_h : ℕ) (g : Fin (N_h + 1) → ℝ) (x : ℝ) :
    cosineFilterResponse N_h g x =
      g 0 + 2 * ∑ m ∈ (Finset.Icc 1 N_h).attach,
        g ⟨m.1, by have := m.2; rw [Finset.mem_Icc] at this; omega⟩ * Real.cos ((m.1 : ℝ) * x) :=
  rfl

/-- Cosine Taylor matrix $C \in \mathbb{R}^{(N_h + 1) \times (N_h + 1)}$ whose $(n, m)$ entry is
the $x^{2n}$ Maclaurin coefficient $(-1)^n m^{2n} / (2n)!$ of $\cos(m x)$. -/
noncomputable def cosineTaylorMatrix (N_h : ℕ) :
    Matrix (Fin (N_h + 1)) (Fin (N_h + 1)) ℝ :=
  Matrix.of fun n m : Fin (N_h + 1) ↦
    (-1 : ℝ) ^ n.val * (m.val : ℝ) ^ (2 * n.val) / (Nat.factorial (2 * n.val) : ℝ)

/-- Entry formula for `cosineTaylorMatrix`. -/
theorem cosineTaylorMatrix_apply (N_h : ℕ) (n m : Fin (N_h + 1)) :
    cosineTaylorMatrix N_h n m =
      (-1 : ℝ) ^ n.val * (m.val : ℝ) ^ (2 * n.val) / (Nat.factorial (2 * n.val) : ℝ) :=
  rfl

/-- Diagonal multiplicity weights $(1, 2, 2, \ldots, 2)$ on $\mathrm{Fin}(N_h + 1)$. -/
def diagOneTwo (N_h : ℕ) (m : Fin (N_h + 1)) : ℝ :=
  if m = 0 then 1 else 2

/-- Entry formula for `diagOneTwo`. -/
theorem diagOneTwo_apply (N_h : ℕ) (m : Fin (N_h + 1)) :
    diagOneTwo N_h m = if m = 0 then 1 else 2 :=
  rfl

/-- Lower-triangular Toeplitz matrix $A \in \mathbb{R}^{(N_h + 1) \times (N_h + 1)}$ with
$A_{i, j} = a_{i - j}(\alpha)$ for $j \le i$ and $0$ otherwise. -/
noncomputable def sincToeplitzMatrix (α : ℝ) (N_h : ℕ) :
    Matrix (Fin (N_h + 1)) (Fin (N_h + 1)) ℝ :=
  Matrix.of fun i j : Fin (N_h + 1) ↦
    if j.val ≤ i.val then sincPowMaclaurin α (i.val - j.val) else 0

/-- Weighted-sum form of `cosineFilterResponse`:
$\tilde{G}_\alpha(x) = \sum_{m=0}^{N_h} (\mathrm{diag}(1, 2, \ldots, 2)\,g)_m \cos(m x)$. -/
theorem cosineFilterResponse_eq_sum_diagOneTwo (N_h : ℕ) (g : Fin (N_h + 1) → ℝ) (x : ℝ) :
    cosineFilterResponse N_h g x =
      ∑ m : Fin (N_h + 1),
        (Matrix.diagonal (diagOneTwo N_h) *ᵥ g) m * Real.cos ((m.val : ℝ) * x) := by
  rw [Fin.sum_univ_succ, cosineFilterResponse_def, Finset.mul_sum]
  simp only [Matrix.mulVec_diagonal, diagOneTwo, Fin.val_zero, Nat.cast_zero, zero_mul,
    Real.cos_zero, mul_one, ↓reduceIte, Fin.succ_ne_zero, Fin.val_succ]
  congr 1
  · ring
  · refine Finset.sum_bij
      (fun (m : {x // x ∈ Finset.Icc 1 N_h}) _ ↦
        (⟨m.1 - 1, by have := m.2; rw [Finset.mem_Icc] at this; omega⟩ : Fin N_h))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Subtype.ext (by
        have ha := a.2; have hb := b.2; rw [Finset.mem_Icc] at ha hb
        have hval := congrArg Fin.val hab; dsimp at hval; omega))
      (fun i _ ↦ ⟨⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        Finset.mem_univ _, Fin.ext (by dsimp)⟩)
      (fun m _ ↦ ?_)
    have hm := m.2; rw [Finset.mem_Icc] at hm
    have hfin : (⟨m.1, by omega⟩ : Fin (N_h + 1)) =
        (⟨m.1 - 1, by omega⟩ : Fin N_h).succ := Fin.ext (by dsimp; omega)
    have hm_cast : (m.1 : ℝ) = ((m.1 - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : m.1 = (m.1 - 1) + 1)
    dsimp only; rw [hfin, hm_cast]; push_cast; ring

/-! ### 4. Pre-Filter Flatness Theorem -/

private lemma cos_maclaurin_remainder_le (m N_h : ℕ) :
    ∃ C > 0, ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.cos ((m : ℝ) * x) -
        ∑ n ∈ Finset.range (N_h + 1),
          (-1 : ℝ) ^ n * (m : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) * x ^ (2 * n)| ≤
        C * |x| ^ (2 * N_h + 2) := by
  let K : ℕ := max (N_h + 1) (4 * m + 1)
  have hK_ge : N_h + 1 ≤ K := le_max_left _ _
  let C_mid : ℝ := ∑ n ∈ Finset.Ico (N_h + 1) K,
    (m : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) * (4 : ℝ) ^ (2 * (n - (N_h + 1)))
  let C_tail : ℝ := ((m : ℝ) ^ (2 * K) / (Nat.factorial (2 * K) : ℝ)) *
    (4 : ℝ) ^ (2 * (K - (N_h + 1)))
  refine ⟨C_mid + C_tail + 1, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨_, _, hx4⟩ := sq_bounds_on_Icc hx
  let b : ℕ → ℝ := fun n ↦ ((m : ℝ) * |x|) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)
  have hsum_cos : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * b n) (Real.cos ((m : ℝ) * x)) :=
    (Real.hasSum_cos ((m : ℝ) * x)).congr_fun fun n ↦ by
      simp only [b, mul_pow, pow_mul]; rw [sq_abs]; ring
  have htail_ant : ∀ k, K ≤ k → b (k + 1) ≤ b k := fun k hk ↦ by
    have hden : 0 < (Nat.factorial (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac : (Nat.factorial (2 * (k + 1)) : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hk4m : (4 : ℝ) * (m : ℝ) ≤ (k : ℝ) := by
      have h1 : 4 * m + 1 ≤ K := le_max_right _ _
      exact_mod_cast (by omega : 4 * m ≤ k)
    have hmx_nn : 0 ≤ (m : ℝ) * |x| := by positivity
    have hmx_4m : (m : ℝ) * |x| ≤ 4 * (m : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hmx_le : ((m : ℝ) * |x|) ^ 2 ≤ (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) := by nlinarith
    simp only [b]
    rw [hfac, div_le_div_iff₀ (by positivity) hden, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    have hp_nn : 0 ≤ ((m : ℝ) * |x|) ^ (2 * k) := by positivity
    calc
      ((m : ℝ) * |x|) ^ (2 * k) * ((m : ℝ) * |x|) ^ 2 * (Nat.factorial (2 * k) : ℝ)
        ≤ ((m : ℝ) * |x|) ^ (2 * k) * ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) *
            (Nat.factorial (2 * k) : ℝ) := by gcongr
      _ = ((m : ℝ) * |x|) ^ (2 * k) *
            ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ)) := by ring
  have hremK := abs_tsum_alternating_sub_sum_le (fun n ↦ by positivity) htail_ant hsum_cos
  have hsplitK : (∑ n ∈ Finset.range K, (-1 : ℝ) ^ n * b n) =
      (∑ n ∈ Finset.range (N_h + 1),
        (-1 : ℝ) ^ n * (m : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) * x ^ (2 * n)) +
      ∑ n ∈ Finset.Ico (N_h + 1) K, (-1 : ℝ) ^ n * b n := by
    rw [← Finset.sum_range_add_sum_Ico _ hK_ge]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [b, mul_pow, pow_mul]; rw [sq_abs]; ring
  have hterm_le : ∀ n : ℕ, N_h + 1 ≤ n →
      b n ≤ ((m : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) *
        (4 : ℝ) ^ (2 * (n - (N_h + 1))) * |x| ^ (2 * N_h + 2) := fun n hn_ge ↦ by
    simp only [b, mul_pow]
    rw [show |x| ^ (2 * n) = |x| ^ (2 * (n - (N_h + 1))) * |x| ^ (2 * N_h + 2) by
      rw [← pow_add]; congr 1; omega]
    have hle4 : |x| ^ (2 * (n - (N_h + 1))) ≤ (4 : ℝ) ^ (2 * (n - (N_h + 1))) :=
      pow_le_pow_left₀ (abs_nonneg x) hx4 _
    calc
      (m : ℝ) ^ (2 * n) * (|x| ^ (2 * (n - (N_h + 1))) * |x| ^ (2 * N_h + 2)) /
          (Nat.factorial (2 * n) : ℝ)
        = ((m : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) * |x| ^ (2 * (n - (N_h + 1))) *
            |x| ^ (2 * N_h + 2) := by ring
      _ ≤ ((m : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) * (4 : ℝ) ^ (2 * (n - (N_h + 1))) *
            |x| ^ (2 * N_h + 2) := by gcongr
  have hmid_le : |∑ n ∈ Finset.Ico (N_h + 1) K, (-1 : ℝ) ^ n * b n| ≤
      C_mid * |x| ^ (2 * N_h + 2) := by
    simp only [C_mid, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    exact hterm_le n (Finset.mem_Ico.mp hn).1
  rw [hsplitK, ← sub_sub] at hremK
  have hsub_tri := abs_add_le
    (Real.cos ((m : ℝ) * x) -
      (∑ n ∈ Finset.range (N_h + 1),
        (-1 : ℝ) ^ n * (m : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) * x ^ (2 * n)) -
      ∑ n ∈ Finset.Ico (N_h + 1) K, (-1 : ℝ) ^ n * b n)
    (∑ n ∈ Finset.Ico (N_h + 1) K, (-1 : ℝ) ^ n * b n)
  rw [sub_add_cancel] at hsub_tri
  have hnonneg : 0 ≤ |x| ^ (2 * N_h + 2) := pow_nonneg (abs_nonneg x) _
  linarith [hremK.trans (hterm_le K hK_ge)]

/-- Pre-filter flatness theorem: whenever $g \in \mathbb{R}^{N_h + 1}$ and
$b \in \mathbb{R}^{N_h + 1}$ satisfy the cosine Taylor system
$C\,\mathrm{diag}(1, 2, \ldots, 2)\,g = b$ and the lower-triangular Toeplitz system
$A_\alpha b = e_0$, there exists $C_0 > 0$ such that
$$\bigl|\mathrm{sinc}(x / 2)^\alpha \tilde{G}_\alpha(x) - 1\bigr| \le C_0 |x|^{2 N_h + 2}$$
for all $x \in [-\pi, \pi]$. -/
theorem sinc_rpow_mul_cosineFilterResponse_sub_one_le (α : ℝ) (N_h : ℕ)
    (g b : Fin (N_h + 1) → ℝ)
    (hb : cosineTaylorMatrix N_h *ᵥ (Matrix.diagonal (diagOneTwo N_h) *ᵥ g) = b)
    (hAb : sincToeplitzMatrix α N_h *ᵥ b = Pi.single 0 1) :
    ∃ C > 0, ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.sinc (x / 2) ^ α * cosineFilterResponse N_h g x - 1| ≤
        C * |x| ^ (2 * N_h + 2) := by
  obtain ⟨C_A, hCA_pos, hA_rem⟩ := norm_sinc_rpow_sub_poly_le_any α N_h
  choose C_cos hC_cos hcos_rem using fun m : Fin (N_h + 1) ↦ cos_maclaurin_remainder_le m.val N_h
  let w : Fin (N_h + 1) → ℝ := Matrix.diagonal (diagOneTwo N_h) *ᵥ g
  let A_poly : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range (N_h + 1), sincPowMaclaurin α i * x ^ (2 * i)
  let B_poly : ℝ → ℝ := fun x ↦ ∑ j : Fin (N_h + 1), b j * x ^ (2 * j.val)
  let C_B : ℝ := ∑ m : Fin (N_h + 1), |w m| * C_cos m
  have hB_rem : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      |cosineFilterResponse N_h g x - B_poly x| ≤ C_B * |x| ^ (2 * N_h + 2) := fun x hx ↦ by
    have hB_swap : B_poly x = ∑ m : Fin (N_h + 1), w m *
        ∑ n ∈ Finset.range (N_h + 1),
          (-1 : ℝ) ^ n * (m.val : ℝ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) * x ^ (2 * n) := by
      simp only [B_poly, ← hb, Matrix.mulVec, dotProduct, cosineTaylorMatrix, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [w, Matrix.mulVec, dotProduct]
      simp [Matrix.diagonal_apply]; ring
    rw [cosineFilterResponse_eq_sum_diagOneTwo, hB_swap, ← Finset.sum_sub_distrib]
    simp only [C_B, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcos_rem m x hx) (abs_nonneg _)
  let s_prod := (Finset.univ : Finset (Fin (N_h + 1))) ×ˢ (Finset.univ : Finset (Fin (N_h + 1)))
  let C_AB : ℝ := ∑ p ∈ s_prod,
    if N_h + 1 ≤ p.1.val + p.2.val then
      |sincPowMaclaurin α p.1.val * b p.2| * (16 : ℝ) ^ (p.1.val + p.2.val - (N_h + 1))
    else 0
  have hAB_rem : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      |A_poly x * B_poly x - 1| ≤ C_AB * |x| ^ (2 * N_h + 2) := fun x hx ↦ by
    obtain ⟨hu0, hu16, _⟩ := sq_bounds_on_Icc hx
    have hA_fin : A_poly x = ∑ i : Fin (N_h + 1), sincPowMaclaurin α i.val * (x ^ 2) ^ i.val := by
      simp only [A_poly, ← pow_mul]; exact (Fin.sum_univ_eq_sum_range _ _).symm
    have hB_fin : B_poly x = ∑ j : Fin (N_h + 1), b j * (x ^ 2) ^ j.val := by
      simp only [B_poly, ← pow_mul]
    have hconv : ∀ (n : ℕ) (hn : n < N_h + 1),
        (∑ p ∈ s_prod, if p.1.val + p.2.val = n then
          sincPowMaclaurin α p.1.val * b p.2 else 0) =
        (sincToeplitzMatrix α N_h *ᵥ b) ⟨n, hn⟩ := fun n hn ↦ by
      dsimp only [s_prod]
      rw [Finset.sum_product]
      simp only [Matrix.mulVec, dotProduct, sincToeplitzMatrix, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j.val ≤ n
      · simp only [hjk, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨n - j.val, by omega⟩]
        · simp [show n - j.val + j.val = n by omega]
        · intro i _ hne
          have hne_val : i.val + j.val ≠ n := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [hne_val]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hne_val : ∀ i : Fin (N_h + 1), i.val + j.val ≠ n := fun _ ↦ by omega
        simp [hjk, hne_val]
    have hvan : ∀ (n : ℕ) (hn : n < N_h + 1), n ≠ 0 →
        (∑ p ∈ s_prod, if p.1.val + p.2.val = n then
          sincPowMaclaurin α p.1.val * b p.2 else 0) = 0 := fun n hn hn0 ↦ by
      rw [hconv n hn, hAb, Pi.single_eq_of_ne (Fin.ne_of_val_ne hn0)]
    have h1_eq : (1 : ℝ) = ∑ p ∈ s_prod,
        if p.1.val + p.2.val = 0 then sincPowMaclaurin α p.1.val * b p.2 else 0 := by
      rw [hconv 0 (Nat.succ_pos _), hAb]; simp
    have hdiff : A_poly x * B_poly x - 1 = ∑ p ∈ s_prod,
        (if p.1.val + p.2.val = 0 then 0 else sincPowMaclaurin α p.1.val * b p.2) *
          (x ^ 2) ^ (p.1.val + p.2.val) := by
      rw [hA_fin, hB_fin, Finset.sum_mul, Finset.sum_product]
      simp_rw [Finset.mul_sum]
      rw [h1_eq, Finset.sum_product, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h0 : i.val + j.val = 0
      · have hi0 : i = 0 := Fin.ext (show i.val = 0 by have := i.2; omega)
        have hj0 : j = 0 := Fin.ext (show j.val = 0 by have := j.2; omega)
        subst hi0; subst hj0; simp
      · simp only [h0, ↓reduceIte, sub_zero, pow_add]; ring
    rw [hdiff]
    have htail := poly_vanish_tail_bound s_prod
      (fun p ↦ if p.1.val + p.2.val = 0 then 0 else sincPowMaclaurin α p.1.val * b p.2)
      (fun p ↦ p.1.val + p.2.val) (N_h + 1)
      (fun n hn ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · exact Finset.sum_eq_zero fun p _ ↦ by split_ifs <;> rfl
        · have hterm_eq : ∀ p ∈ s_prod,
              (if p.1.val + p.2.val = n then
                (if p.1.val + p.2.val = 0 then (0 : ℝ) else sincPowMaclaurin α p.1.val * b p.2)
              else 0) =
              (if p.1.val + p.2.val = n then sincPowMaclaurin α p.1.val * b p.2 else 0) :=
            fun p _ ↦ by by_cases h1 : p.1.val + p.2.val = 0 <;>
              by_cases h2 : p.1.val + p.2.val = n <;> simp [h1, h2, hn0, hn0.symm]
          rw [Finset.sum_congr rfl hterm_eq, hvan n hn hn0]) hu0 hu16
    have hpow_x : (x ^ 2) ^ (N_h + 1) = |x| ^ (2 * N_h + 2) := by rw [← sq_abs, ← pow_mul]; ring_nf
    rw [hpow_x] at htail
    refine htail.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun p _ ↦ ?_)
      (pow_nonneg (abs_nonneg x) _))
    split_ifs with hM h0
    · omega
    · rfl
    · rfl
  let M_G : ℝ := ∑ m : Fin (N_h + 1), |w m|
  let M_A : ℝ := ∑ i ∈ Finset.range (N_h + 1), |sincPowMaclaurin α i| * (4 : ℝ) ^ (2 * i)
  have hMG_nn : 0 ≤ M_G := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMA_nn : 0 ≤ M_A := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCB_nn : 0 ≤ C_B := Finset.sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (hC_cos m).le
  have hCAB_nn : 0 ≤ C_AB := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  let C_tot : ℝ := C_A * M_G + M_A * C_B + C_AB + 1
  refine ⟨C_tot, by dsimp [C_tot]; nlinarith, fun x hx ↦ ?_⟩
  obtain ⟨_, _, hx4⟩ := sq_bounds_on_Icc hx
  have hG_bound : |cosineFilterResponse N_h g x| ≤ M_G := by
    rw [cosineFilterResponse_eq_sum_diagOneTwo]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hA_bound : |A_poly x| ≤ M_A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_pow]; gcongr
  have h1 : |(Real.sinc (x / 2) ^ α - A_poly x) * cosineFilterResponse N_h g x| ≤
      (C_A * M_G) * |x| ^ (2 * N_h + 2) := by
    rw [abs_mul, mul_right_comm]
    exact mul_le_mul (hA_rem x hx) hG_bound (abs_nonneg _)
      (mul_nonneg hCA_pos.le (pow_nonneg (abs_nonneg x) _))
  have h2 : |A_poly x * (cosineFilterResponse N_h g x - B_poly x)| ≤
      (M_A * C_B) * |x| ^ (2 * N_h + 2) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hA_bound (hB_rem x hx) (abs_nonneg _) hMA_nn
  have h3 := hAB_rem x hx
  have hdecomp : Real.sinc (x / 2) ^ α * cosineFilterResponse N_h g x - 1 =
      (Real.sinc (x / 2) ^ α - A_poly x) * cosineFilterResponse N_h g x +
      A_poly x * (cosineFilterResponse N_h g x - B_poly x) +
      (A_poly x * B_poly x - 1) := by ring
  rw [hdecomp]
  have htri1 := abs_add_le
    ((Real.sinc (x / 2) ^ α - A_poly x) * cosineFilterResponse N_h g x +
      A_poly x * (cosineFilterResponse N_h g x - B_poly x))
    (A_poly x * B_poly x - 1)
  have htri2 := abs_add_le
    ((Real.sinc (x / 2) ^ α - A_poly x) * cosineFilterResponse N_h g x)
    (A_poly x * (cosineFilterResponse N_h g x - B_poly x))
  have hnonneg : 0 ≤ |x| ^ (2 * N_h + 2) := pow_nonneg (abs_nonneg x) _
  dsimp [C_tot]; linarith

end Papers.arxiv_2108_03772

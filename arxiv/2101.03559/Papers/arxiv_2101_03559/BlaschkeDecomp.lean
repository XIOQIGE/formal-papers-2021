/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abate, "Multipoint Julia theorems",
   arXiv:2101.03559, https://arxiv.org/abs/2101.03559, DOI: https://doi.org/10.4171/rlm/950.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03559.BlaschkePolynomial

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Cayley-Sum Degree Decomposition for Finite Blaschke Products

Formalizes the Cayley-sum rational inner construction on `Metric.ball (0 : ℂ) 1`, proving the
exact degree formula `d + S.card = n + d - T.card` accounting for boundary-pole cancellation, the
non-cancelling `n + d` specialization, and the explicit `n = d = 1` cancellation witness, proved
under standard Lean axioms.

## Main declarations

* `cayleySumBlaschke`, `cayleySumBlaschke_spec`:
  explicit Cayley-sum expression `(Z - 1) / (Z + 1)` and its positive-real-part and unit-disc
  mapping properties.
* `isBlaschkeOfDegree_cayley_sum`,
  `isBlaschkeOfDegree_cayley_sum_sub`,
  `blaschkeOfDegree_add_of_cayley_sum`,
  `cayley_sum_blaschke_counterexample`:
  sharp Cayley-sum degree theorem accounting for boundary-pole cancellation, the non-cancelling
  `n + d` specialization, and the `B(1) = 1` cancellation witness.

## Source correspondence

Corresponds to Section 2 of Marco Abate, *Multipoint Julia theorems* (`arXiv:2101.03559`):

* `\label{th:1.Bz}`: `cayleySumBlaschke`,
  `isBlaschkeOfDegree_cayley_sum`,
  `isBlaschkeOfDegree_cayley_sum_sub`,
  `blaschkeOfDegree_add_of_cayley_sum`,
  `cayley_sum_blaschke_counterexample`.

## Formalization notes

* `\label{th:1.Bz}` (`arXiv:2101.03559`): the text asserts `h ∈ B_{n + d}` whenever `B ≢ 1`.
  When `B` has nontangential limit `1` at `k` of the boundary poles `σ j`, the factor `(σ j - z)`
  cancels between numerator and denominator and the exact degree of `h` is `n + d - k` (see
  `isBlaschkeOfDegree_cayley_sum`, `isBlaschkeOfDegree_cayley_sum_sub`, and
  `cayley_sum_blaschke_counterexample`); the stated degree `n + d` holds when `B` does not take
  boundary value `1` at any `σ j` (`blaschkeOfDegree_add_of_cayley_sum`).
-/

public section

namespace Papers.arxiv_2101_03559

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Cayley-Sum Rational Inner Functions and Degree Formula -/

section CayleySumDecomposition

private lemma one_sub_ne_zero_of_isBlaschkeOfDegree {B : ℂ → ℂ} {d : ℕ}
    (hB : IsBlaschkeOfDegree B d)
    (hB_ne : ¬ EqOn B (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - B z ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨c, _, hBc⟩ := isBlaschkeOfDegree_zero_iff.mp hB
    have hc1 : c ≠ 1 := fun h1 ↦ hB_ne fun w hw ↦ (hBc hw).trans h1
    rw [hBc hz]
    exact sub_ne_zero.mpr hc1.symm
  · have hlt : ‖B z‖ < 1 := mem_ball_zero_iff.mp (hB.mapsTo_ball hd hz)
    exact sub_ne_zero.mpr (fun h1 ↦ by rw [← h1, norm_one] at hlt; exact lt_irrefl 1 hlt)

private lemma re_add_div_sub_eq {w₁ w₂ : ℂ} (hne : w₁ - w₂ ≠ 0) :
    ((w₁ + w₂) / (w₁ - w₂)).re = (‖w₁‖ ^ 2 - ‖w₂‖ ^ 2) / ‖w₁ - w₂‖ ^ 2 := by
  have hmul : (w₁ + w₂) * starRingEnd ℂ (w₁ - w₂) =
      (w₁ * starRingEnd ℂ w₁ - w₂ * starRingEnd ℂ w₂) +
        (w₂ * starRingEnd ℂ w₁ - starRingEnd ℂ (w₂ * starRingEnd ℂ w₁)) := by
    simp only [map_sub, map_mul, starRingEnd_self_apply]
    ring
  have hre : ((w₁ + w₂) * starRingEnd ℂ (w₁ - w₂)).re = ‖w₁‖ ^ 2 - ‖w₂‖ ^ 2 := by
    rw [hmul, Complex.add_re, Complex.sub_re, Complex.mul_conj', Complex.mul_conj',
      Complex.sub_re, Complex.conj_re, sub_self, add_zero]
    norm_cast
  have hconj_ne : starRingEnd ℂ (w₁ - w₂) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hne
  have hdiv : (w₁ + w₂) / (w₁ - w₂) =
      ((w₁ + w₂) * starRingEnd ℂ (w₁ - w₂)) / ((‖w₁ - w₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_div_mul_right _ _ hconj_ne, Complex.mul_conj']
    norm_cast
  rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, hre, div_eq_mul_inv]

private lemma norm_sub_one_div_add_one_lt_one {Z : ℂ} (hZ : 0 < Z.re) :
    ‖(Z - 1) / (Z + 1)‖ < 1 := by
  have hZ1 : Z + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hsq : ‖Z - 1‖ ^ 2 < ‖Z + 1‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre1 : (Z - 1).re = Z.re - 1 := by simp
    have him1 : (Z - 1).im = Z.im := by simp
    have hre2 : (Z + 1).re = Z.re + 1 := by simp
    have him2 : (Z + 1).im = Z.im := by simp
    rw [hre1, him1, hre2, him2]
    nlinarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hZ1)]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The explicit Cayley-sum expression `(Z - 1) / (Z + 1)` associated with
`Z(z) = ∑ j, a j * ((σ j + z) / (σ j - z)) + (1 + B z) / (1 - B z)`. -/
noncomputable def cayleySumBlaschke {n : ℕ} (σ : Fin n → ℂ) (a : Fin n → ℝ)
    (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  let Z : ℂ := (∑ j : Fin n, (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + B z) / (1 - B z)
  (Z - 1) / (Z + 1)

/-- Defining formula for `cayleySumBlaschke`. -/
theorem cayleySumBlaschke_def {n : ℕ} (σ : Fin n → ℂ) (a : Fin n → ℝ)
    (B : ℂ → ℂ) (z : ℂ) :
    cayleySumBlaschke σ a B z =
      let Z : ℂ := (∑ j : Fin n, (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + B z) / (1 - B z)
      (Z - 1) / (Z + 1) := by
  rfl

/-- Analytic and Cayley-equation properties of `cayleySumBlaschke` on `Metric.ball (0 : ℂ) 1`. -/
theorem cayleySumBlaschke_spec {n d : ℕ} (hn : 1 ≤ n)
    {σ : Fin n → ℂ} (hσ : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    {B : ℂ → ℂ} (hB : IsBlaschkeOfDegree B d)
    (hB_ne : ¬ EqOn B (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1)) :
    ∀ z ∈ ball (0 : ℂ) 1,
      0 < ((∑ j : Fin n, (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + B z) / (1 - B z)).re ∧
        1 - cayleySumBlaschke σ a B z ≠ 0 ∧
        (1 + cayleySumBlaschke σ a B z) / (1 - cayleySumBlaschke σ a B z) =
          (∑ j : Fin n, (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + B z) / (1 - B z) ∧
        cayleySumBlaschke σ a B z ∈ ball (0 : ℂ) 1 := by
  intro z hz
  set Z : ℂ := (∑ j : Fin n, (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + B z) / (1 - B z)
  have h1Bz : 1 - B z ≠ 0 := one_sub_ne_zero_of_isBlaschkeOfDegree hB hB_ne hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hterm_pos : ∀ j : Fin n, 0 < ((a j : ℂ) * ((σ j + z) / (σ j - z))).re := by
    intro j
    have hσ_norm : ‖σ j‖ = 1 := mem_sphere_zero_iff_norm.mp (hσ j)
    have hsub_ne : σ j - z ≠ 0 := fun h0 ↦ by
      have : σ j = z := sub_eq_zero.mp h0
      linarith [this ▸ hσ_norm]
    rw [Complex.re_ofReal_mul, re_add_div_sub_eq hsub_ne, hσ_norm, one_pow]
    exact mul_pos (ha j) (div_pos (by nlinarith [norm_nonneg z])
      (sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)))
  have hsum_pos : 0 < (∑ j : Fin n, (a j : ℂ) * ((σ j + z) / (σ j - z))).re := by
    rw [Complex.re_sum]
    have j₀ : Fin n := ⟨0, by omega⟩
    exact Finset.sum_pos' (fun j _ ↦ (hterm_pos j).le) ⟨j₀, Finset.mem_univ j₀, hterm_pos j₀⟩
  have hB_re : 0 ≤ ((1 + B z) / (1 - B z)).re := by
    rw [re_add_div_sub_eq h1Bz, norm_one, one_pow]
    have hBz_le : ‖B z‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · obtain ⟨c, hc, hBc⟩ := isBlaschkeOfDegree_zero_iff.mp hB
        rw [hBc hz, hc]
      · exact (mem_ball_zero_iff.mp (hB.mapsTo_ball hd hz)).le
    exact div_nonneg (by nlinarith [norm_nonneg (B z)]) (sq_nonneg _)
  have hZ_re : 0 < Z.re := by
    dsimp only [Z]
    rw [Complex.add_re]
    linarith
  have hZ1 : Z + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have h1_sub : 1 - cayleySumBlaschke σ a B z = 2 / (Z + 1) := by
    rw [cayleySumBlaschke_def]
    change 1 - (Z - 1) / (Z + 1) = 2 / (Z + 1)
    field_simp [hZ1]
    ring
  have h1_sub_ne : 1 - cayleySumBlaschke σ a B z ≠ 0 := by
    rw [h1_sub]
    exact div_ne_zero (by norm_num) hZ1
  have hcayley_eq : (1 + cayleySumBlaschke σ a B z) / (1 - cayleySumBlaschke σ a B z) = Z := by
    rw [cayleySumBlaschke_def]
    change (1 + (Z - 1) / (Z + 1)) / (1 - (Z - 1) / (Z + 1)) = Z
    field_simp [hZ1]
    ring
  refine ⟨hZ_re, h1_sub_ne, hcayley_eq, ?_⟩
  rw [cayleySumBlaschke_def, mem_ball_zero_iff]
  exact norm_sub_one_div_add_one_lt_one hZ_re

private noncomputable def logDerivSum (A : Multiset ℂ) (σ : ℂ) : ℝ :=
  (A.map fun c ↦ (1 - ‖c‖ ^ 2) / ‖σ - c‖ ^ 2).sum

private lemma logDerivSum_nonneg {A : Multiset ℂ} (hA : Complex.IsUnitDiscBlaschkeZeros A)
    (σ : ℂ) : 0 ≤ logDerivSum A σ := by
  refine Multiset.sum_nonneg fun x hx ↦ ?_
  rw [Multiset.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  have hc_lt : ‖c‖ < 1 := hA c hc
  exact div_nonneg (by nlinarith [norm_nonneg c]) (sq_nonneg _)

private lemma logDerivSum_single_identity {σ c : ℂ} (hσ : ‖σ‖ = 1) (hc : ‖c‖ < 1) :
    σ * ((σ - c)⁻¹ + starRingEnd ℂ c / (1 - starRingEnd ℂ c * σ)) =
      (((1 - ‖c‖ ^ 2) / ‖σ - c‖ ^ 2 : ℝ) : ℂ) := by
  have hσc_ne : σ - c ≠ 0 := fun h0 ↦ by
    have : σ = c := sub_eq_zero.mp h0
    linarith [this ▸ hσ]
  have hden_ne : 1 - starRingEnd ℂ c * σ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hσ.le hc
  have hnorm_pos : 0 < ‖σ - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hσc_ne)
  have hconj_sig : starRingEnd ℂ σ * σ = 1 := by
    rw [Complex.conj_mul', hσ]
    norm_num
  have hrel : starRingEnd ℂ σ * (1 - starRingEnd ℂ c * σ) = starRingEnd ℂ (σ - c) := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (starRingEnd ℂ σ) (starRingEnd ℂ c),
      mul_assoc, hconj_sig, mul_one, map_sub]
  have hnum : σ * ((1 - starRingEnd ℂ c * σ) + starRingEnd ℂ c * (σ - c)) =
      σ * (1 - (c * starRingEnd ℂ c : ℂ)) := by
    ring_nf
  have hbot : (σ - c) * (1 - starRingEnd ℂ c * σ) =
      σ * ((σ - c) * starRingEnd ℂ (σ - c)) := by
    calc (σ - c) * (1 - starRingEnd ℂ c * σ)
        = (σ - c) * ((starRingEnd ℂ σ * σ) * (1 - starRingEnd ℂ c * σ)) := by
            rw [hconj_sig, one_mul]
      _ = σ * ((σ - c) * (starRingEnd ℂ σ * (1 - starRingEnd ℂ c * σ))) := by ring
      _ = σ * ((σ - c) * starRingEnd ℂ (σ - c)) := by rw [hrel]
  have hσ_ne : σ ≠ 0 := norm_ne_zero_iff.mp (by rw [hσ]; exact one_ne_zero)
  have hleft : σ * ((σ - c)⁻¹ + starRingEnd ℂ c / (1 - starRingEnd ℂ c * σ)) =
      (σ * ((1 - starRingEnd ℂ c * σ) + starRingEnd ℂ c * (σ - c))) /
        ((σ - c) * (1 - starRingEnd ℂ c * σ)) := by
    rw [inv_eq_one_div, div_add_div _ _ hσc_ne hden_ne]
    ring
  rw [hleft, hnum, hbot, mul_div_mul_left _ _ hσ_ne, Complex.mul_conj', Complex.mul_conj']
  push_cast
  rfl

private lemma logDeriv_blaschke_eq {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    (blaschkeNum u A).eval σ ≠ 0 ∧ (blaschkeDen A).eval σ ≠ 0 ∧
      σ * ((blaschkeNum u A).derivative.eval σ / (blaschkeNum u A).eval σ -
        (blaschkeDen A).derivative.eval σ / (blaschkeDen A).eval σ) =
        (logDerivSum A σ : ℂ) := by
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  have hQ_ne : (blaschkeDen A).eval σ ≠ 0 :=
    blaschkeDen_eval_ne_zero hA (sphere_subset_closedBall hσ)
  have hP_ne : (blaschkeNum u A).eval σ ≠ 0 := by
    intro h0
    have hnorm := Complex.norm_blaschkeProduct_eq_one u hA hσ
    rw [blaschkeProduct_eq_div, h0, zero_div, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨hP_ne, hQ_ne, ?_⟩
  suffices hbase : ∀ (M : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros M →
      (blaschkeNumBase M).eval σ ≠ 0 ∧ (blaschkeDen M).eval σ ≠ 0 ∧
        σ * ((blaschkeNumBase M).derivative.eval σ / (blaschkeNumBase M).eval σ -
          (blaschkeDen M).derivative.eval σ / (blaschkeDen M).eval σ) =
          (logDerivSum M σ : ℂ) by
    obtain ⟨hbP, _, hval⟩ := hbase A hA
    have hP_def : blaschkeNum u A = Polynomial.C (u : ℂ) * blaschkeNumBase A :=
      blaschkeNum_def u A
    have hPd : (blaschkeNum u A).derivative =
        Polynomial.C (u : ℂ) * (blaschkeNumBase A).derivative := by
      simp [hP_def]
    rw [hPd, hP_def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      mul_div_mul_left _ _ (Circle.coe_ne_zero u)]
    exact hval
  intro M hM
  induction M using Multiset.induction_on with
  | empty =>
    simp [logDerivSum]
  | cons a s ih =>
    have hcons := Complex.isUnitDiscBlaschkeZeros_cons.mp hM
    have ha : ‖a‖ < 1 := hcons.1
    have hs : Complex.IsUnitDiscBlaschkeZeros s := hcons.2
    obtain ⟨hsP, hsQ, hs_eq⟩ := ih hs
    have hσa_ne : σ - a ≠ 0 := fun h0 ↦ by
      have : σ = a := sub_eq_zero.mp h0
      linarith [this ▸ hσ_norm]
    have hden_ne : 1 - starRingEnd ℂ a * σ ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hσ_norm.le ha
    have hP_cons : blaschkeNumBase (a ::ₘ s) =
        (Polynomial.X - Polynomial.C a) * blaschkeNumBase s :=
      blaschkeNumBase_cons a s
    have hQ_cons : blaschkeDen (a ::ₘ s) =
        (1 - Polynomial.C (starRingEnd ℂ a) * Polynomial.X) * blaschkeDen s :=
      blaschkeDen_cons a s
    have hP_eval : (blaschkeNumBase (a ::ₘ s)).eval σ =
        (σ - a) * (blaschkeNumBase s).eval σ := by
      simp [hP_cons]
    have hQ_eval : (blaschkeDen (a ::ₘ s)).eval σ =
        (1 - starRingEnd ℂ a * σ) * (blaschkeDen s).eval σ := by
      simp [hQ_cons]
    have hP_ne' : (blaschkeNumBase (a ::ₘ s)).eval σ ≠ 0 := by
      rw [hP_eval]
      exact mul_ne_zero hσa_ne hsP
    have hQ_ne' : (blaschkeDen (a ::ₘ s)).eval σ ≠ 0 :=
      blaschkeDen_eval_ne_zero hM (sphere_subset_closedBall hσ)
    refine ⟨hP_ne', hQ_ne', ?_⟩
    have hPd_eval : (blaschkeNumBase (a ::ₘ s)).derivative.eval σ /
        (blaschkeNumBase (a ::ₘ s)).eval σ =
        (σ - a)⁻¹ + (blaschkeNumBase s).derivative.eval σ / (blaschkeNumBase s).eval σ := by
      rw [hP_eval, hP_cons, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hσa_ne, hsP]
    have hQd_eval : (blaschkeDen (a ::ₘ s)).derivative.eval σ /
        (blaschkeDen (a ::ₘ s)).eval σ =
        -starRingEnd ℂ a / (1 - starRingEnd ℂ a * σ) +
          (blaschkeDen s).derivative.eval σ / (blaschkeDen s).eval σ := by
      rw [hQ_eval, hQ_cons, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_C_mul_X, zero_sub]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      field_simp [hden_ne, hsQ]
    rw [hPd_eval, hQd_eval]
    have hring : σ * (((σ - a)⁻¹ +
          (blaschkeNumBase s).derivative.eval σ / (blaschkeNumBase s).eval σ) -
        (-starRingEnd ℂ a / (1 - starRingEnd ℂ a * σ) +
          (blaschkeDen s).derivative.eval σ / (blaschkeDen s).eval σ)) =
        σ * ((σ - a)⁻¹ + starRingEnd ℂ a / (1 - starRingEnd ℂ a * σ)) +
          σ * ((blaschkeNumBase s).derivative.eval σ / (blaschkeNumBase s).eval σ -
            (blaschkeDen s).derivative.eval σ / (blaschkeDen s).eval σ) := by
      ring
    rw [hring, logDerivSum_single_identity hσ_norm ha, hs_eq]
    simp [logDerivSum, Multiset.map_cons, Multiset.sum_cons]

private noncomputable def cayleyStepNum (u : Circle) (A : Multiset ℂ) (σ : ℂ) (a : ℝ) :
    Polynomial ℂ :=
  Polynomial.C (a : ℂ) * (Polynomial.C σ + Polynomial.X) * (blaschkeDen A - blaschkeNum u A) +
    2 * (Polynomial.C σ - Polynomial.X) * blaschkeNum u A

private noncomputable def cayleyStepDen (u : Circle) (A : Multiset ℂ) (σ : ℂ) (a : ℝ) :
    Polynomial ℂ :=
  Polynomial.C (a : ℂ) * (Polynomial.C σ + Polynomial.X) * (blaschkeDen A - blaschkeNum u A) +
    2 * (Polynomial.C σ - Polynomial.X) * blaschkeDen A

private lemma cayleyStep_conjReflect {u : Circle} {A : Multiset ℂ}
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (a : ℝ) :
    conjReflect (A.card + 1) (cayleyStepDen u A σ a) =
      Polynomial.C (-starRingEnd ℂ σ * starRingEnd ℂ (u : ℂ)) * cayleyStepNum u A σ a := by
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  have hconj_sig : starRingEnd ℂ σ * σ = 1 := by
    rw [Complex.conj_mul', hσ_norm]
    norm_num
  have hconj_u : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]
    norm_num
  have hcs : Polynomial.C (starRingEnd ℂ σ) * Polynomial.C σ = (1 : Polynomial ℂ) := by
    rw [← Polynomial.C_mul, hconj_sig, Polynomial.C_1]
  have h1 : conjReflect 1 (Polynomial.C (a : ℂ) * (Polynomial.C σ + Polynomial.X)) =
      Polynomial.C (starRingEnd ℂ σ) *
        (Polynomial.C (a : ℂ) * (Polynomial.C σ + Polynomial.X)) := by
    rw [show Polynomial.C (a : ℂ) * (Polynomial.C σ + Polynomial.X) =
        Polynomial.C ((a : ℂ) * σ) + Polynomial.C (a : ℂ) * Polynomial.X by
      simp only [Polynomial.C_mul]; ring, conjReflect_one_linear]
    simp only [map_mul, Complex.conj_ofReal]
    linear_combination -Polynomial.C (a : ℂ) * hcs
  have h2 : conjReflect 1 (2 * (Polynomial.C σ - Polynomial.X)) =
      -Polynomial.C (starRingEnd ℂ σ) * (2 * (Polynomial.C σ - Polynomial.X)) := by
    rw [show (2 : Polynomial ℂ) * (Polynomial.C σ - Polynomial.X) =
        Polynomial.C (2 * σ) + Polynomial.C (-2 : ℂ) * Polynomial.X by
      simp only [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat]; ring,
      conjReflect_one_linear]
    simp only [map_neg, map_mul, map_ofNat]
    linear_combination 2 * hcs
  have hQ_refl : conjReflect A.card (blaschkeDen A) =
      Polynomial.C (starRingEnd ℂ (u : ℂ)) * blaschkeNum u A := by
    have h := congrArg (fun p ↦ Polynomial.C (starRingEnd ℂ (u : ℂ)) * p)
      (conjReflect_blaschkeDen u A)
    rw [← mul_assoc, ← Polynomial.C_mul, hconj_u, Polynomial.C_1, one_mul] at h
    exact h
  have hQP_refl : conjReflect A.card (blaschkeDen A - blaschkeNum u A) =
      -Polynomial.C (starRingEnd ℂ (u : ℂ)) * (blaschkeDen A - blaschkeNum u A) := by
    rw [conjReflect_sub, hQ_refl, conjReflect_blaschkeNum u A]
    ring
  have hQ_deg := Polynomial.natDegree_le_iff_degree_le.mpr (degree_blaschkeDen_le A)
  have hP_deg := Polynomial.natDegree_le_iff_degree_le.mpr (degree_blaschkeNum_le u A)
  have hQP_deg : (blaschkeDen A - blaschkeNum u A).degree ≤ A.card :=
    Polynomial.natDegree_le_iff_degree_le.mp
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hQ_deg hP_deg))
  have hd1 :
      (Polynomial.C (a : ℂ) * (Polynomial.C σ + Polynomial.X)).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
    Polynomial.natDegree_le_iff_degree_le.mp (by compute_degree!)
  have hd2 : (2 * (Polynomial.C σ - Polynomial.X)).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
    Polynomial.natDegree_le_iff_degree_le.mp (by compute_degree!)
  rw [cayleyStepDen, conjReflect_add, add_comm A.card 1, conjReflect_mul hd1 hQP_deg,
    conjReflect_mul hd2 (degree_blaschkeDen_le A), h1, h2, hQP_refl, hQ_refl]
  simp only [cayleyStepNum, Polynomial.C_mul, Polynomial.C_neg]
  ring

private lemma cayleyStep_eq_div_ball {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    {a : ℝ} (ha : 0 < a) {B h : ℂ → ℂ} (hBeq : EqOn B (Complex.blaschkeProduct u A) (ball 0 1))
    (hB_ne : ¬ EqOn B (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1))
    (hh : ∀ z ∈ ball (0 : ℂ) 1,
      1 - h z ≠ 0 ∧ (1 + h z) / (1 - h z) =
        (a : ℂ) * ((σ + z) / (σ - z)) + (1 + B z) / (1 - B z)) :
    ∀ z ∈ ball (0 : ℂ) 1,
      (cayleyStepDen u A σ a).eval z ≠ 0 ∧
        h z = (cayleyStepNum u A σ a).eval z / (cayleyStepDen u A σ a).eval z := by
  intro z hz
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  have h1Bz : 1 - B z ≠ 0 :=
    one_sub_ne_zero_of_isBlaschkeOfDegree
      ((isBlaschkeOfDegree_blaschkeProduct u hA).congr hBeq.symm) hB_ne hz
  have hQz : (blaschkeDen A).eval z ≠ 0 := blaschkeDen_eval_ne_zero hA (ball_subset_closedBall hz)
  have hσz : σ - z ≠ 0 := fun h0 ↦ by
    have : σ = z := sub_eq_zero.mp h0
    linarith [this ▸ hσ_norm, mem_ball_zero_iff.mp hz]
  have hBP : B z = (blaschkeNum u A).eval z / (blaschkeDen A).eval z := by
    rw [hBeq hz, blaschkeProduct_eq_div]
  obtain ⟨h1hz, hZ⟩ := hh z hz
  set Z : ℂ := (a : ℂ) * ((σ + z) / (σ - z)) + (1 + B z) / (1 - B z)
  have hZ_re : 0 < Z.re := by
    have h1 : 0 < ((a : ℂ) * ((σ + z) / (σ - z))).re := by
      rw [Complex.re_ofReal_mul, re_add_div_sub_eq hσz, hσ_norm, one_pow]
      exact mul_pos ha (div_pos (by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz])
        (sq_pos_of_pos (norm_pos_iff.mpr hσz)))
    have h2 : 0 ≤ ((1 + B z) / (1 - B z)).re := by
      rw [re_add_div_sub_eq h1Bz, norm_one, one_pow]
      have hBz_le : ‖B z‖ ≤ 1 := by
        rw [hBeq hz]
        exact Complex.norm_blaschkeProduct_le_one u hA hz
      exact div_nonneg (by nlinarith [norm_nonneg (B z)]) (sq_nonneg _)
    dsimp only [Z]
    rw [Complex.add_re]
    linarith
  have hZ1 : Z + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hQPz : (blaschkeDen A).eval z - (blaschkeNum u A).eval z ≠ 0 := by
    intro h0
    apply h1Bz
    rw [hBP]
    exact sub_eq_zero.mpr ((div_eq_one_iff_eq hQz).mpr (sub_eq_zero.mp h0).symm).symm
  have hDz_fac : (cayleyStepDen u A σ a).eval z =
      (σ - z) * ((blaschkeDen A).eval z - (blaschkeNum u A).eval z) * (Z + 1) := by
    dsimp only [cayleyStepDen, Z]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    rw [hBP]
    field_simp [hσz, hQz, h1Bz]
    ring
  have hNz_fac : (cayleyStepNum u A σ a).eval z =
      (σ - z) * ((blaschkeDen A).eval z - (blaschkeNum u A).eval z) * (Z - 1) := by
    dsimp only [cayleyStepNum, Z]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    rw [hBP]
    field_simp [hσz, hQz, h1Bz]
    ring
  have hh_z : h z = (Z - 1) / (Z + 1) := by
    have hmul : 1 + h z = Z * (1 - h z) := (div_eq_iff h1hz).mp hZ
    have hlin : h z * (Z + 1) = Z - 1 := by linear_combination hmul
    exact eq_div_of_mul_eq hZ1 hlin
  refine ⟨by rw [hDz_fac]; exact mul_ne_zero (mul_ne_zero hσz hQPz) hZ1, ?_⟩
  rw [hh_z, hNz_fac, hDz_fac, mul_div_mul_left _ _ (mul_ne_zero hσz hQPz)]

private lemma cayleyStep_eval_ne_zero_sphere_ne {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (a : ℝ)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (hζσ : ζ ≠ σ) :
    (cayleyStepDen u A σ a).eval ζ ≠ 0 := by
  intro hD0
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  have hQζ : (blaschkeDen A).eval ζ ≠ 0 :=
    blaschkeDen_eval_ne_zero hA (sphere_subset_closedBall hζ)
  have hσζ : σ - ζ ≠ 0 := sub_ne_zero.mpr hζσ.symm
  let Bζ : ℂ := Complex.blaschkeProduct u A ζ
  have hBζ_norm : ‖Bζ‖ = 1 := Complex.norm_blaschkeProduct_eq_one u hA hζ
  have hBζ_eq : (blaschkeNum u A).eval ζ / (blaschkeDen A).eval ζ = Bζ :=
    (blaschkeProduct_eq_div u A ζ).symm
  have hdiv0 : (a : ℂ) * ((σ + ζ) / (σ - ζ)) * (1 - Bζ) + 2 = 0 := by
    have h := congrArg (· / ((σ - ζ) * (blaschkeDen A).eval ζ)) hD0
    rw [zero_div] at h
    simp only [cayleyStepDen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat] at h
    rw [← hBζ_eq]
    field_simp [hσζ, hQζ] at h ⊢
    exact h
  have hre0 : ((a : ℂ) * ((σ + ζ) / (σ - ζ))).re = 0 := by
    rw [Complex.re_ofReal_mul, re_add_div_sub_eq hσζ, hσ_norm, mem_sphere_zero_iff_norm.mp hζ]
    simp
  set y : ℝ := ((a : ℂ) * ((σ + ζ) / (σ - ζ))).im
  have hy_eq : (a : ℂ) * ((σ + ζ) / (σ - ζ)) = (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre0, y]
  rw [hy_eq] at hdiv0
  have hre_div : y * Bζ.im + 2 = 0 := by
    have h := congrArg Complex.re hdiv0
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, zero_sub, mul_neg, Complex.zero_re] at h
    norm_num at h
    linarith
  have him_div : y = 0 ∨ 1 - Bζ.re = 0 := by
    have h := congrArg Complex.im hdiv0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, add_zero, Complex.mul_re, sub_zero, mul_one,
      Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.zero_im] at h
    norm_num at h
    exact h
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, zero_mul, zero_add] at hre_div
    norm_num at hre_div
  have hBζ_re : Bζ.re = 1 := by
    have h1 : 1 - Bζ.re = 0 := him_div.resolve_left hy_ne
    linarith
  have hsq : Bζ.re ^ 2 + Bζ.im ^ 2 = 1 := by
    have hns := Complex.normSq_apply Bζ
    rw [Complex.normSq_eq_norm_sq, hBζ_norm, one_pow, ← sq, ← sq] at hns
    exact hns.symm
  have hBζ_im : Bζ.im = 0 := by
    rw [hBζ_re, one_pow] at hsq
    nlinarith [sq_nonneg Bζ.im]
  rw [hBζ_im, mul_zero, zero_add] at hre_div
  norm_num at hre_div

private lemma natDegree_cayleyStep_le (u : Circle) (A : Multiset ℂ) (σ : ℂ) (a : ℝ) :
    (cayleyStepNum u A σ a).natDegree ≤ A.card + 1 ∧
      (cayleyStepDen u A σ a).natDegree ≤ A.card + 1 := by
  have hQ : (blaschkeDen A).natDegree ≤ A.card :=
    Polynomial.natDegree_le_iff_degree_le.mpr (degree_blaschkeDen_le A)
  have hP : (blaschkeNum u A).natDegree ≤ A.card :=
    Polynomial.natDegree_le_iff_degree_le.mpr (degree_blaschkeNum_le u A)
  have hQP : (blaschkeDen A - blaschkeNum u A).natDegree ≤ A.card :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hQ hP)
  have hd1 : (Polynomial.C (a : ℂ) * (Polynomial.C σ + Polynomial.X)).natDegree ≤ 1 := by
    compute_degree!
  have hd2 : (2 * (Polynomial.C σ - Polynomial.X)).natDegree ≤ 1 := by compute_degree!
  have h1 : (Polynomial.C (a : ℂ) * (Polynomial.C σ + Polynomial.X) *
      (blaschkeDen A - blaschkeNum u A)).natDegree ≤ A.card + 1 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have h2N : (2 * (Polynomial.C σ - Polynomial.X) * blaschkeNum u A).natDegree ≤ A.card + 1 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have h2D : (2 * (Polynomial.C σ - Polynomial.X) * blaschkeDen A).natDegree ≤ A.card + 1 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le h1 h2N),
    (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2D)⟩

private lemma cayleyStep_quot_eval_sigma_ne_zero {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    {a : ℝ} (ha : 0 < a) {D₁ : Polynomial ℂ}
    (hD₁ : cayleyStepDen u A σ a = (Polynomial.C σ - Polynomial.X) * D₁)
    (hPQ_σ : (blaschkeNum u A).eval σ = (blaschkeDen A).eval σ) :
    D₁.eval σ ≠ 0 := by
  have hD_deriv1 : (cayleyStepDen u A σ a).derivative.eval σ = -D₁.eval σ := by
    rw [hD₁, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_sub]
    simp
  have hD_deriv2 : (cayleyStepDen u A σ a).derivative.eval σ =
      (a : ℂ) * (2 * σ) *
        ((blaschkeDen A).derivative.eval σ - (blaschkeNum u A).derivative.eval σ) -
        2 * (blaschkeDen A).eval σ := by
    dsimp only [cayleyStepDen]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_ofNat, zero_mul,
      zero_add, zero_sub, mul_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    rw [show (blaschkeDen A).eval σ - (blaschkeNum u A).eval σ = 0 from
      sub_eq_zero.mpr hPQ_σ.symm]
    ring
  have hD₁_val : D₁.eval σ =
      2 * (blaschkeDen A).eval σ +
        2 * (a : ℂ) *
          (σ * ((blaschkeNum u A).derivative.eval σ - (blaschkeDen A).derivative.eval σ)) := by
    linear_combination hD_deriv1 - hD_deriv2
  obtain ⟨_, hQz, hlog⟩ := logDeriv_blaschke_eq (u := u) hA hσ
  have hdiff_eq : σ * ((blaschkeNum u A).derivative.eval σ - (blaschkeDen A).derivative.eval σ) =
      (blaschkeDen A).eval σ * (logDerivSum A σ : ℂ) := by
    have h1 := congrArg (· * (blaschkeDen A).eval σ) hlog
    have hdiv1 : (blaschkeDen A).eval σ *
        ((blaschkeNum u A).derivative.eval σ / (blaschkeNum u A).eval σ) =
        (blaschkeNum u A).derivative.eval σ := by
      rw [hPQ_σ]; exact mul_div_cancel₀ _ hQz
    have hdiv2 : (blaschkeDen A).eval σ *
        ((blaschkeDen A).derivative.eval σ / (blaschkeDen A).eval σ) =
        (blaschkeDen A).derivative.eval σ :=
      mul_div_cancel₀ _ hQz
    have h2 : σ * ((blaschkeDen A).eval σ *
          ((blaschkeNum u A).derivative.eval σ / (blaschkeNum u A).eval σ) -
          (blaschkeDen A).eval σ *
          ((blaschkeDen A).derivative.eval σ / (blaschkeDen A).eval σ)) =
        (logDerivSum A σ : ℂ) * (blaschkeDen A).eval σ := by
      linear_combination h1
    rw [hdiv1, hdiv2] at h2
    exact h2.trans (mul_comm _ _)
  have hfac_eq : 2 * (blaschkeDen A).eval σ +
      2 * (a : ℂ) * ((blaschkeDen A).eval σ * (logDerivSum A σ : ℂ)) =
      2 * (blaschkeDen A).eval σ * ((1 + a * logDerivSum A σ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hD₁_val, hdiff_eq, hfac_eq]
  have hpos_real : (0 : ℝ) < 1 + a * logDerivSum A σ := by
    have hnn := logDerivSum_nonneg hA σ
    nlinarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) hQz)
    (Complex.ofReal_ne_zero.mpr hpos_real.ne')

private lemma cayleyStep_cancel_branch {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    {a : ℝ} (ha : 0 < a) {B h : ℂ → ℂ}
    (hB₀_lim_iff : ∀ ζ ∈ sphere (0 : ℂ) 1,
      Complex.HasNontangentialLimit B ζ 1 ↔ (blaschkeNum u A).eval ζ = (blaschkeDen A).eval ζ)
    (hh_eq_ball : ∀ z ∈ ball (0 : ℂ) 1,
      (cayleyStepDen u A σ a).eval z ≠ 0 ∧
        h z = (cayleyStepNum u A σ a).eval z / (cayleyStepDen u A σ a).eval z)
    (hlim_σ : Complex.HasNontangentialLimit B σ 1) :
    IsBlaschkeOfDegree h A.card ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1,
        Complex.HasNontangentialLimit h ζ 1 ↔
          ζ = σ ∨ Complex.HasNontangentialLimit B ζ 1 := by
  let P : Polynomial ℂ := blaschkeNum u A
  let Q : Polynomial ℂ := blaschkeDen A
  let N : Polynomial ℂ := cayleyStepNum u A σ a
  let D : Polynomial ℂ := cayleyStepDen u A σ a
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  have hσ_ne : σ ≠ 0 := norm_ne_zero_iff.mp (by rw [hσ_norm]; exact one_ne_zero)
  have hconj_sig : starRingEnd ℂ σ * σ = 1 := by
    rw [Complex.conj_mul', hσ_norm]
    norm_num
  have hconj_u : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]
    norm_num
  have hND_conj : conjReflect (A.card + 1) D =
      Polynomial.C (-starRingEnd ℂ σ * starRingEnd ℂ (u : ℂ)) * N :=
    cayleyStep_conjReflect hσ a
  have hPQ_σ : P.eval σ = Q.eval σ := (hB₀_lim_iff σ hσ).mp hlim_σ
  have hN_root : N.IsRoot σ := by
    simp [Polynomial.IsRoot, N, cayleyStepNum, P, Q, hPQ_σ]
  have hD_root : D.IsRoot σ := by
    simp [Polynomial.IsRoot, D, cayleyStepDen, P, Q, hPQ_σ]
  obtain ⟨N₁', hN₁'⟩ := Polynomial.dvd_iff_isRoot.mpr hN_root
  obtain ⟨D₁', hD₁'⟩ := Polynomial.dvd_iff_isRoot.mpr hD_root
  let N₁ : Polynomial ℂ := -N₁'
  let D₁ : Polynomial ℂ := -D₁'
  have hN₁ : N = (Polynomial.C σ - Polynomial.X) * N₁ := by rw [hN₁']; ring
  have hD₁ : D = (Polynomial.C σ - Polynomial.X) * D₁ := by rw [hD₁']; ring
  have hlin_ne : Polynomial.C σ - Polynomial.X ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (σ + 1)) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
      sub_add_cancel_left, neg_eq_zero, one_ne_zero] at hev
  have hlin_deg : (Polynomial.C σ - Polynomial.X).natDegree = 1 := by compute_degree!
  have hD_ne0 : D ≠ 0 := fun h0 ↦
    (hh_eq_ball 0 (mem_ball_self one_pos)).1 (by
      change D.eval 0 = 0
      rw [h0, Polynomial.eval_zero])
  have hD₁_ne0 : D₁ ≠ 0 := fun h0 ↦ hD_ne0 (by rw [hD₁, h0, mul_zero])
  obtain ⟨hN_deg, hD_deg⟩ := natDegree_cayleyStep_le u A σ a
  have hD₁_deg : D₁.natDegree ≤ A.card := by
    have hmul := Polynomial.natDegree_mul hlin_ne hD₁_ne0
    rw [← hD₁, hlin_deg] at hmul
    change (cayleyStepDen u A σ a).natDegree = 1 + D₁.natDegree at hmul
    omega
  have hN₁_deg : N₁.natDegree ≤ A.card := by
    by_cases hN₁_0 : N₁ = 0
    · simp [hN₁_0]
    · have hmul := Polynomial.natDegree_mul hlin_ne hN₁_0
      rw [← hN₁, hlin_deg] at hmul
      change (cayleyStepNum u A σ a).natDegree = 1 + N₁.natDegree at hmul
      omega
  have hND₁_eq : N₁ = Polynomial.C (u : ℂ) * conjReflect A.card D₁ := by
    have hlin_refl : conjReflect 1 (Polynomial.C σ - Polynomial.X) =
        -Polynomial.C (starRingEnd ℂ σ) * (Polynomial.C σ - Polynomial.X) := by
      rw [show Polynomial.C σ - Polynomial.X =
          Polynomial.C σ + Polynomial.C (-1 : ℂ) * Polynomial.X by
            rw [Polynomial.C_neg, Polynomial.C_1]; ring,
        conjReflect_one_linear]
      simp only [map_neg, map_one]
      have hcs : Polynomial.C (starRingEnd ℂ σ) * Polynomial.C σ = (1 : Polynomial ℂ) := by
        rw [← Polynomial.C_mul, hconj_sig, Polynomial.C_1]
      linear_combination hcs
    have hL : conjReflect (A.card + 1) D =
        (-Polynomial.C (starRingEnd ℂ σ) * (Polynomial.C σ - Polynomial.X)) *
          conjReflect A.card D₁ := by
      rw [hD₁, add_comm A.card 1, conjReflect_mul
        (Polynomial.natDegree_le_iff_degree_le.mp hlin_deg.le)
        (Polynomial.natDegree_le_iff_degree_le.mp hD₁_deg), hlin_refl]
    rw [hL, hN₁] at hND_conj
    simp only [Polynomial.C_neg, Polynomial.C_mul] at hND_conj
    have hfac_ne : Polynomial.C (starRingEnd ℂ σ) * (Polynomial.C σ - Polynomial.X) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr hσ_ne)) hlin_ne
    have heq_mul : (Polynomial.C (starRingEnd ℂ σ) * (Polynomial.C σ - Polynomial.X)) *
        (-conjReflect A.card D₁) =
        (Polynomial.C (starRingEnd ℂ σ) * (Polynomial.C σ - Polynomial.X)) *
          (-Polynomial.C (starRingEnd ℂ (u : ℂ)) * N₁) := by
      linear_combination hND_conj
    have hcancel := mul_left_cancel₀ hfac_ne heq_mul
    have hneg : conjReflect A.card D₁ = Polynomial.C (starRingEnd ℂ (u : ℂ)) * N₁ := by
      linear_combination -hcancel
    have hCu := congrArg (fun p ↦ Polynomial.C (u : ℂ) * p) hneg
    rw [← mul_assoc, ← Polynomial.C_mul, show (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 by
      rw [mul_comm, hconj_u], Polynomial.C_1, one_mul] at hCu
    exact hCu.symm
  have hD₁_ne_closed : ∀ z ∈ closedBall (0 : ℂ) 1, D₁.eval z ≠ 0 := by
    intro z hz
    by_cases hzσ : z = σ
    · subst hzσ
      exact cayleyStep_quot_eval_sigma_ne_zero hA hσ ha hD₁ hPQ_σ
    · have hDz_ne : D.eval z ≠ 0 := by
        rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hlt | heq
        · exact (hh_eq_ball z (mem_ball_zero_iff.mpr hlt)).1
        · exact cayleyStep_eval_ne_zero_sphere_ne hA hσ a
            (mem_sphere_zero_iff_norm.mpr heq) hzσ
      intro h0
      exact hDz_ne (by rw [hD₁, Polynomial.eval_mul, h0, mul_zero])
  have hh_div₁ : EqOn h (fun z ↦ N₁.eval z / D₁.eval z) (ball (0 : ℂ) 1) := by
    intro z hz
    have heq := (hh_eq_ball z hz).2
    change h z = N.eval z / D.eval z at heq
    rw [heq, hN₁, hD₁, Polynomial.eval_mul, Polynomial.eval_mul]
    have hlin_z : (Polynomial.C σ - Polynomial.X).eval z ≠ 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      intro h0
      have : σ = z := sub_eq_zero.mp h0
      linarith [this ▸ hσ_norm, mem_ball_zero_iff.mp hz]
    exact mul_div_mul_left _ _ hlin_z
  obtain ⟨hdeg, hlim_iff⟩ :=
    isBlaschkeOfDegree_of_conjReflect_div
      (Polynomial.natDegree_le_iff_degree_le.mp hN₁_deg)
      (Polynomial.natDegree_le_iff_degree_le.mp hD₁_deg) hND₁_eq hD₁_ne_closed hh_div₁
  refine ⟨hdeg, fun ζ hζ ↦ ?_⟩
  rw [hlim_iff ζ hζ, hB₀_lim_iff ζ hζ]
  have hsub_eq : N₁ - D₁ = 2 * (P - Q) := by
    have hND_sub : N - D = 2 * (Polynomial.C σ - Polynomial.X) * (P - Q) := by
      dsimp only [N, D, cayleyStepNum, cayleyStepDen]
      ring
    rw [hN₁, hD₁, ← mul_sub] at hND_sub
    exact mul_left_cancel₀ hlin_ne (by linear_combination hND_sub)
  have hev_sub : N₁.eval ζ = D₁.eval ζ ↔ P.eval ζ = Q.eval ζ := by
    have h := congrArg (Polynomial.eval ζ) hsub_eq
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat] at h
    constructor
    · intro h1
      have h2 : (2 : ℂ) * (P.eval ζ - Q.eval ζ) = 0 := by rw [← h, h1, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    · intro h1
      exact sub_eq_zero.mp (by rw [h, h1, sub_self, mul_zero])
  rw [hev_sub]
  exact ⟨fun hP ↦ Or.inr hP, fun hOr ↦ hOr.elim (fun h_eq ↦ h_eq ▸ hPQ_σ) id⟩

private lemma isBlaschkeOfDegree_cayley_sum_step {d : ℕ}
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) {a : ℝ} (ha : 0 < a)
    {B h : ℂ → ℂ} (hB : IsBlaschkeOfDegree B d)
    (hB_ne : ¬ EqOn B (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1))
    (hh : ∀ z ∈ ball (0 : ℂ) 1,
      1 - h z ≠ 0 ∧ (1 + h z) / (1 - h z) =
        (a : ℂ) * ((σ + z) / (σ - z)) + (1 + B z) / (1 - B z)) :
    ((Complex.HasNontangentialLimit B σ 1 → IsBlaschkeOfDegree h d) ∧
      (¬ Complex.HasNontangentialLimit B σ 1 → IsBlaschkeOfDegree h (d + 1))) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1,
        Complex.HasNontangentialLimit h ζ 1 ↔
          ζ = σ ∨ Complex.HasNontangentialLimit B ζ 1) := by
  classical
  obtain ⟨u, A, hA, rfl, hBeq⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp hB
  let P : Polynomial ℂ := blaschkeNum u A
  let Q : Polynomial ℂ := blaschkeDen A
  let N : Polynomial ℂ := cayleyStepNum u A σ a
  let D : Polynomial ℂ := cayleyStepDen u A σ a
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  have hσ_ne : σ ≠ 0 := norm_ne_zero_iff.mp (by rw [hσ_norm]; exact one_ne_zero)
  obtain ⟨hN_deg, hD_deg⟩ := natDegree_cayleyStep_le u A σ a
  have hconj_sig : starRingEnd ℂ σ * σ = 1 := by
    rw [Complex.conj_mul', hσ_norm]
    norm_num
  have hconj_u : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]
    norm_num
  have hND_conj : conjReflect (A.card + 1) D =
      Polynomial.C (-starRingEnd ℂ σ * starRingEnd ℂ (u : ℂ)) * N :=
    cayleyStep_conjReflect hσ a
  let sσ : Circle := ⟨σ, show σ ∈ Submonoid.unitSphere ℂ from mem_sphere_zero_iff_norm.mpr hσ_norm⟩
  let w : Circle := -sσ * u
  have hND_eq : N = Polynomial.C (w : ℂ) * conjReflect (A.card + 1) D := by
    rw [hND_conj, ← mul_assoc, ← Polynomial.C_mul]
    have hcoeff : (w : ℂ) * (-starRingEnd ℂ σ * starRingEnd ℂ (u : ℂ)) = 1 := by
      have hw : (w : ℂ) = -σ * (u : ℂ) := rfl
      rw [hw]
      calc (-σ * (u : ℂ)) * (-starRingEnd ℂ σ * starRingEnd ℂ (u : ℂ))
          = (starRingEnd ℂ σ * σ) * (starRingEnd ℂ (u : ℂ) * (u : ℂ)) := by ring
        _ = 1 := by rw [hconj_sig, hconj_u, mul_one]
    rw [hcoeff, Polynomial.C_1, one_mul]
  have hh_eq_ball : ∀ z ∈ ball (0 : ℂ) 1, D.eval z ≠ 0 ∧ h z = N.eval z / D.eval z :=
    cayleyStep_eq_div_ball hA hσ ha hBeq hB_ne hh
  have hB₀_lim_iff : ∀ ζ ∈ sphere (0 : ℂ) 1,
      Complex.HasNontangentialLimit B ζ 1 ↔ P.eval ζ = Q.eval ζ := by
    intro ζ hζ
    have hlim := (hasNontangentialLimit_of_isClosedDiscBlaschke
      (isClosedDiscBlaschke_blaschkeProduct u hA) hBeq.symm hζ).1
    have hQζ : Q.eval ζ ≠ 0 := blaschkeDen_eval_ne_zero hA (sphere_subset_closedBall hζ)
    constructor
    · intro h1
      have heq := hlim.unique (mem_sphere_zero_iff_norm.mp hζ) h1
      rw [blaschkeProduct_eq_div] at heq
      exact (div_eq_one_iff_eq hQζ).mp heq
    · intro hPQ
      have heq : Complex.blaschkeProduct u A ζ = 1 := by
        rw [blaschkeProduct_eq_div]
        exact (div_eq_one_iff_eq hQζ).mpr hPQ
      rwa [heq] at hlim
  by_cases hlim_σ : Complex.HasNontangentialLimit B σ 1
  · obtain ⟨hdeg, hlim_all⟩ := cayleyStep_cancel_branch hA hσ ha hB₀_lim_iff hh_eq_ball hlim_σ
    exact ⟨⟨fun _ ↦ hdeg, fun hnot ↦ absurd hlim_σ hnot⟩, hlim_all⟩
  · have hPQ_σ : P.eval σ ≠ Q.eval σ := fun h ↦ hlim_σ ((hB₀_lim_iff σ hσ).mpr h)
    have hD_ne_closed : ∀ z ∈ closedBall (0 : ℂ) 1, D.eval z ≠ 0 := by
      intro z hz
      rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hlt | heq
      · exact (hh_eq_ball z (mem_ball_zero_iff.mpr hlt)).1
      · by_cases hzσ : z = σ
        · subst hzσ
          have hDσ : D.eval z = 2 * (a : ℂ) * z * (Q.eval z - P.eval z) := by
            dsimp only [D, cayleyStepDen]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_ofNat]
            ring
          rw [hDσ]
          have h2a : (2 : ℂ) * (a : ℂ) ≠ 0 :=
            mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne')
          exact mul_ne_zero (mul_ne_zero h2a hσ_ne) (sub_ne_zero.mpr hPQ_σ.symm)
        · exact cayleyStep_eval_ne_zero_sphere_ne hA hσ a
            (mem_sphere_zero_iff_norm.mpr heq) hzσ
    have hh_div : EqOn h (fun z ↦ N.eval z / D.eval z) (ball (0 : ℂ) 1) :=
      fun z hz ↦ (hh_eq_ball z hz).2
    obtain ⟨hdeg, hlim_iff⟩ :=
      isBlaschkeOfDegree_of_conjReflect_div
        (Polynomial.natDegree_le_iff_degree_le.mp hN_deg)
        (Polynomial.natDegree_le_iff_degree_le.mp hD_deg) hND_eq hD_ne_closed hh_div
    refine ⟨⟨fun hpos ↦ absurd hpos hlim_σ, fun _ ↦ hdeg⟩, fun ζ hζ ↦ ?_⟩
    rw [hlim_iff ζ hζ, hB₀_lim_iff ζ hζ]
    have hsub : N.eval ζ - D.eval ζ = 2 * (σ - ζ) * (P.eval ζ - Q.eval ζ) := by
      dsimp only [N, D, cayleyStepNum, cayleyStepDen]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      ring
    constructor
    · intro hNDζ
      have hmul0 : 2 * (σ - ζ) * (P.eval ζ - Q.eval ζ) = 0 := by rw [← hsub, hNDζ, sub_self]
      rcases mul_eq_zero.mp hmul0 with h2 | hPQ
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))).symm
      · exact Or.inr (sub_eq_zero.mp hPQ)
    · rintro (rfl | hPQ)
      · exact sub_eq_zero.mp (by rw [hsub, sub_self, mul_zero, zero_mul])
      · exact sub_eq_zero.mp (by rw [hsub, hPQ, sub_self, mul_zero])

private lemma isBlaschkeOfDegree_cayley_sum_aux :
    ∀ (m d : ℕ) (σ : Fin (m + 1) → ℂ) (a : Fin (m + 1) → ℝ) (B h : ℂ → ℂ),
      (∀ j, σ j ∈ sphere (0 : ℂ) 1) →
      Function.Injective σ →
      (∀ j, 0 < a j) →
      IsBlaschkeOfDegree B d →
      ¬ EqOn B (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1,
        1 - h z ≠ 0 ∧
          (1 + h z) / (1 - h z) =
            (∑ j : Fin (m + 1), (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + B z) / (1 - B z)) →
      ∀ S : Finset (Fin (m + 1)),
        (∀ j, j ∈ S ↔ ¬ Complex.HasNontangentialLimit B (σ j) 1) →
        IsBlaschkeOfDegree h (d + S.card) ∧
          (∀ ζ ∈ sphere (0 : ℂ) 1,
            Complex.HasNontangentialLimit h ζ 1 ↔
              (∃ j, ζ = σ j) ∨ Complex.HasNontangentialLimit B ζ 1)
  | 0, d, σ, a, B, h, hσ, _, ha, hB, hB_ne, hh, S, hS => by
    classical
    have hh1 : ∀ z ∈ ball (0 : ℂ) 1, 1 - h z ≠ 0 ∧
        (1 + h z) / (1 - h z) = (a 0 : ℂ) * ((σ 0 + z) / (σ 0 - z)) + (1 + B z) / (1 - B z) := by
      intro z hz
      simpa using hh z hz
    obtain ⟨⟨hdeg_lim, hdeg_nlim⟩, hlim⟩ :=
      isBlaschkeOfDegree_cayley_sum_step (hσ 0) (ha 0) hB hB_ne hh1
    have hdeg : IsBlaschkeOfDegree h (d + S.card) := by
      by_cases h0 : Complex.HasNontangentialLimit B (σ 0) 1
      · have h_empty : S = ∅ :=
          Finset.eq_empty_of_forall_notMem fun j hj ↦ by
            fin_cases j
            exact ((hS 0).mp hj) h0
        rw [h_empty, Finset.card_empty, add_zero]
        exact hdeg_lim h0
      · have h_univ : S = {0} :=
          Finset.ext fun j ↦ by
            fin_cases j
            exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ (hS 0).mpr h0⟩
        rw [h_univ, Finset.card_singleton]
        exact hdeg_nlim h0
    refine ⟨hdeg, fun ζ hζ ↦ ?_⟩
    rw [hlim ζ hζ]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hBζ)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr hBζ
    · rintro (⟨j, rfl⟩ | hBζ)
      · fin_cases j
        exact Or.inl rfl
      · exact Or.inr hBζ
  | m + 1, d, σ, a, B, h, hσ, hinj, ha, hB, hB_ne, hh, S, hS => by
    classical
    let σ' : Fin (m + 1) → ℂ := σ ∘ Fin.castSucc
    let a' : Fin (m + 1) → ℝ := a ∘ Fin.castSucc
    let h' : ℂ → ℂ := cayleySumBlaschke σ' a' B
    let S' : Finset (Fin (m + 1)) :=
      S.preimage Fin.castSucc (Fin.castSucc_injective (m + 1)).injOn
    have hS' : ∀ j, j ∈ S' ↔ ¬ Complex.HasNontangentialLimit B (σ' j) 1 := by
      intro j
      simp [S', hS, σ']
    have hh' : ∀ z ∈ ball (0 : ℂ) 1, 1 - h' z ≠ 0 ∧
        (1 + h' z) / (1 - h' z) =
          (∑ j : Fin (m + 1), (a' j : ℂ) * ((σ' j + z) / (σ' j - z))) + (1 + B z) / (1 - B z) :=
      fun z hz ↦ by
        have hs := cayleySumBlaschke_spec (by omega : 1 ≤ m + 1) (fun j ↦ hσ (Fin.castSucc j))
          (fun j ↦ ha (Fin.castSucc j)) hB hB_ne z hz
        exact ⟨hs.2.1, hs.2.2.1⟩
    obtain ⟨hh'_deg, hh'_lim⟩ :=
      isBlaschkeOfDegree_cayley_sum_aux m d σ' a' B h' (fun j ↦ hσ (Fin.castSucc j))
        (hinj.comp (Fin.castSucc_injective (m + 1))) (fun j ↦ ha (Fin.castSucc j)) hB hB_ne hh'
        S' hS'
    have hh'_ne : ¬ EqOn h' (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) := by
      intro h1
      have h0 := cayleySumBlaschke_spec (by omega : 1 ≤ m + 1) (fun j ↦ hσ (Fin.castSucc j))
        (fun j ↦ ha (Fin.castSucc j)) hB hB_ne 0 (mem_ball_self one_pos)
      have h0_mem : h' 0 ∈ ball (0 : ℂ) 1 := h0.2.2.2
      rw [h1 (mem_ball_self one_pos), mem_ball_zero_iff, norm_one] at h0_mem
      exact lt_irrefl 1 h0_mem
    have hh_step : ∀ z ∈ ball (0 : ℂ) 1, 1 - h z ≠ 0 ∧
        (1 + h z) / (1 - h z) =
          (a (Fin.last (m + 1)) : ℂ) * ((σ (Fin.last (m + 1)) + z) / (σ (Fin.last (m + 1)) - z)) +
            (1 + h' z) / (1 - h' z) := by
      intro z hz
      obtain ⟨h1hz, hZ⟩ := hh z hz
      refine ⟨h1hz, ?_⟩
      rw [hZ, (hh' z hz).2, Fin.sum_univ_castSucc]
      dsimp only [σ', a', Function.comp_apply]
      ring
    obtain ⟨⟨hh_deg_lim, hh_deg_nlim⟩, hh_lim⟩ :=
      isBlaschkeOfDegree_cayley_sum_step (hσ (Fin.last (m + 1))) (ha (Fin.last (m + 1)))
        hh'_deg hh'_ne hh_step
    have hlim_last : Complex.HasNontangentialLimit h' (σ (Fin.last (m + 1))) 1 ↔
        Complex.HasNontangentialLimit B (σ (Fin.last (m + 1))) 1 := by
      rw [hh'_lim (σ (Fin.last (m + 1))) (hσ (Fin.last (m + 1)))]
      constructor
      · rintro (⟨j, hj⟩ | hB_last)
        · exfalso
          exact Fin.castSucc_ne_last j (hinj hj.symm)
        · exact hB_last
      · exact Or.inr
    have himg : S'.image Fin.castSucc = S.erase (Fin.last (m + 1)) := by
      ext j
      rw [Finset.mem_image, Finset.mem_erase]
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · constructor
        · rintro ⟨k, _, hk⟩
          exact absurd hk (Fin.castSucc_ne_last k)
        · rintro ⟨hne, _⟩
          exact absurd rfl hne
      · constructor
        · rintro ⟨k, hkS', hk_eq⟩
          rw [Fin.castSucc_inj] at hk_eq
          subst hk_eq
          exact ⟨Fin.castSucc_ne_last k, (hS _).mpr ((hS' _).mp hkS')⟩
        · rintro ⟨_, hkS⟩
          exact ⟨k, (hS' k).mpr ((hS _).mp hkS), rfl⟩
    have hcard_img : S'.card = (S.erase (Fin.last (m + 1))).card := by
      rw [← himg, Finset.card_image_of_injective S' (Fin.castSucc_injective (m + 1))]
    have hh_deg : IsBlaschkeOfDegree h (d + S.card) := by
      by_cases hlast : Complex.HasNontangentialLimit B (σ (Fin.last (m + 1))) 1
      · have hnot : Fin.last (m + 1) ∉ S := by
          rw [hS]
          exact not_not.mpr hlast
        have hS_eq : S.card = S'.card := by
          rw [hcard_img, Finset.erase_eq_of_notMem hnot]
        rw [hS_eq]
        exact hh_deg_lim (hlim_last.mpr hlast)
      · have hmem : Fin.last (m + 1) ∈ S := (hS _).mpr hlast
        have hS_eq : S.card = S'.card + 1 := by
          rw [hcard_img, Finset.card_erase_add_one hmem]
        rw [hS_eq, ← add_assoc]
        exact hh_deg_nlim (fun hlim ↦ hlast (hlim_last.mp hlim))
    refine ⟨hh_deg, fun ζ hζ ↦ ?_⟩
    rw [hh_lim ζ hζ, hh'_lim ζ hζ]
    constructor
    · rintro (rfl | ⟨j, rfl⟩ | hBζ)
      · exact Or.inl ⟨Fin.last (m + 1), rfl⟩
      · exact Or.inl ⟨Fin.castSucc j, rfl⟩
      · exact Or.inr hBζ
    · rintro (⟨j, rfl⟩ | hBζ)
      · refine Fin.lastCases (Or.inl rfl) (fun k ↦ Or.inr (Or.inl ⟨k, rfl⟩)) j
      · exact Or.inr (Or.inr hBζ)

/-- **Sharp Cayley-sum degree theorem**: if `σ : Fin n → ℂ` are distinct points on
`Metric.sphere (0 : ℂ) 1` (`1 ≤ n`), `0 < a j`, `B` is a Blaschke product of degree `d` not
identically `1` on `Metric.ball (0 : ℂ) 1`, and `h` satisfies
`(1 + h z) / (1 - h z) = ∑ j, a j * ((σ j + z) / (σ j - z)) + (1 + B z) / (1 - B z)`
on `Metric.ball (0 : ℂ) 1`, then `h` is a Blaschke product of exact degree `d + S.card`, where
`S` is the set of indices `j` at which `B` does not have nontangential limit `1` at `σ j`.
Furthermore `h` maps `Metric.ball (0 : ℂ) 1` into itself and has boundary `1`-fiber
`{σ j} ∪ {ζ | HasNontangentialLimit B ζ 1}`. -/
theorem isBlaschkeOfDegree_cayley_sum {n d : ℕ} (hn : 1 ≤ n)
    {σ : Fin n → ℂ} (hσ : ∀ j, σ j ∈ sphere (0 : ℂ) 1) (hinj : Function.Injective σ)
    {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    {B h : ℂ → ℂ} (hB : IsBlaschkeOfDegree B d)
    (hB_ne : ¬ EqOn B (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1))
    (hh : ∀ z ∈ ball (0 : ℂ) 1,
      1 - h z ≠ 0 ∧
        (1 + h z) / (1 - h z) =
          (∑ j : Fin n, (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + B z) / (1 - B z))
    (S : Finset (Fin n)) (hS : ∀ j, j ∈ S ↔ ¬ Complex.HasNontangentialLimit B (σ j) 1) :
    IsBlaschkeOfDegree h (d + S.card) ∧
      MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1,
        Complex.HasNontangentialLimit h ζ 1 ↔
          (∃ j, ζ = σ j) ∨ Complex.HasNontangentialLimit B ζ 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hdeg, hlim⟩ :=
    isBlaschkeOfDegree_cayley_sum_aux m d σ a B h hσ hinj ha hB hB_ne hh S hS
  have hpos : 1 ≤ d + S.card := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨c, hc, hBc⟩ := isBlaschkeOfDegree_zero_iff.mp hB
      have hc1 : c ≠ 1 := fun h1 ↦ hB_ne fun w hw ↦ (hBc hw).trans h1
      have h0_mem : (0 : Fin (m + 1)) ∈ S := by
        rw [hS]
        intro hlim0
        have hconst : Complex.HasNontangentialLimit B (σ 0) c := by
          rw [Complex.hasNontangentialLimit_iff]
          intro M _
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact (hBc (Complex.stolzRegion_subset_ball (σ 0) M hz)).symm
        exact hc1 (hconst.unique (mem_sphere_zero_iff_norm.mp (hσ 0)) hlim0)
      have hSc : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
      omega
    · omega
  exact ⟨hdeg, hdeg.mapsTo_ball hpos, hlim⟩

/-- Equivalent `n + d - T.card` form of the Cayley-sum degree theorem, where `T` is the
finset of boundary poles `σ j` at which `B` has nontangential limit `1`. -/
theorem isBlaschkeOfDegree_cayley_sum_sub {n d : ℕ} (hn : 1 ≤ n)
    {σ : Fin n → ℂ} (hσ : ∀ j, σ j ∈ sphere (0 : ℂ) 1) (hinj : Function.Injective σ)
    {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    {B h : ℂ → ℂ} (hB : IsBlaschkeOfDegree B d)
    (hB_ne : ¬ EqOn B (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1))
    (hh : ∀ z ∈ ball (0 : ℂ) 1,
      1 - h z ≠ 0 ∧
        (1 + h z) / (1 - h z) =
          (∑ j : Fin n, (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + B z) / (1 - B z))
    (T : Finset (Fin n)) (hT : ∀ j, j ∈ T ↔ Complex.HasNontangentialLimit B (σ j) 1) :
    T.card ≤ n ∧ IsBlaschkeOfDegree h (n + d - T.card) := by
  classical
  let S : Finset (Fin n) := Finset.univ \ T
  have hS : ∀ j, j ∈ S ↔ ¬ Complex.HasNontangentialLimit B (σ j) 1 := by
    intro j
    simp [S, hT j]
  have hT_le : T.card ≤ n := by
    simpa using Finset.card_le_univ T
  have hS_card : S.card = n - T.card := by
    have hsub : T ⊆ Finset.univ := Finset.subset_univ T
    rw [show S = Finset.univ \ T from rfl, Finset.card_sdiff_of_subset hsub, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨hdeg, _, _⟩ :=
    isBlaschkeOfDegree_cayley_sum hn hσ hinj ha hB hB_ne hh S hS
  rw [hS_card, show d + (n - T.card) = n + d - T.card by omega] at hdeg
  exact ⟨hT_le, hdeg⟩

/-- **Non-cancellation Cayley-sum degree formula**: when `B` does not take nontangential boundary
limit `1` at any of the boundary poles `σ j`, the Cayley sum `h` is a Blaschke product of exact
degree `n + d` mapping `Metric.ball (0 : ℂ) 1` into itself. -/
theorem blaschkeOfDegree_add_of_cayley_sum {n d : ℕ} (hn : 1 ≤ n)
    {σ : Fin n → ℂ} (hσ : ∀ j, σ j ∈ sphere (0 : ℂ) 1) (hinj : Function.Injective σ)
    {a : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    {B h : ℂ → ℂ} (hB : IsBlaschkeOfDegree B d)
    (hB_ne : ¬ EqOn B (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1))
    (hB_poles : ∀ j : Fin n, ¬ Complex.HasNontangentialLimit B (σ j) 1)
    (hh : ∀ z ∈ ball (0 : ℂ) 1,
      1 - h z ≠ 0 ∧
        (1 + h z) / (1 - h z) =
          (∑ j : Fin n, (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + B z) / (1 - B z)) :
    IsBlaschkeOfDegree h (n + d) ∧ MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hS : ∀ j : Fin n, j ∈ (Finset.univ : Finset (Fin n)) ↔
      ¬ Complex.HasNontangentialLimit B (σ j) 1 :=
    fun j ↦ iff_of_true (Finset.mem_univ j) (hB_poles j)
  obtain ⟨hdeg, hmaps, _⟩ :=
    isBlaschkeOfDegree_cayley_sum hn hσ hinj ha hB hB_ne hh Finset.univ hS
  rw [Finset.card_univ, Fintype.card_fin, add_comm] at hdeg
  exact ⟨hdeg, hmaps⟩

/-- **Boundary-pole cancellation counterexample**: for `n = 1`, `d = 1`, `σ = ![1]`, `a = ![1]`,
and `B = id` (which satisfies `B(1) = 1`), the Cayley sum `h z := (1 + 3 * z) / (3 + z)`
satisfies the defining Cayley relation on `Metric.ball (0 : ℂ) 1`, yet has degree `1` rather
than `1 + 1 = 2`. -/
theorem cayley_sum_blaschke_counterexample :
    let σ : Fin 1 → ℂ := ![1]
    let a : Fin 1 → ℝ := ![1]
    let h : ℂ → ℂ := fun z ↦ (1 + 3 * z) / (3 + z)
    IsBlaschkeOfDegree id 1 ∧
      ¬ EqOn id (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) ∧
      (∀ j, σ j ∈ sphere (0 : ℂ) 1) ∧
      Function.Injective σ ∧
      (∀ j, 0 < a j) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        1 - h z ≠ 0 ∧
          (1 + h z) / (1 - h z) =
            (∑ j : Fin 1, (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + id z) / (1 - id z)) ∧
      IsBlaschkeOfDegree h 1 ∧
      ¬ IsBlaschkeOfDegree h (1 + 1) := by
  let σ : Fin 1 → ℂ := ![1]
  let a : Fin 1 → ℝ := ![1]
  let h : ℂ → ℂ := fun z ↦ (1 + 3 * z) / (3 + z)
  have hid_deg : IsBlaschkeOfDegree id 1 :=
    isBlaschkeOfDegree_one_iff_isDiscAut.mpr isDiscAut_id
  have hid_ne : ¬ EqOn id (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) := by
    intro hid
    have h0 := hid (mem_ball_self one_pos)
    simp at h0
  have hσ : ∀ j : Fin 1, σ j ∈ sphere (0 : ℂ) 1 := fun j ↦ by
    fin_cases j
    simp [σ]
  have hinj : Function.Injective σ := fun j₁ j₂ _ ↦ Subsingleton.elim j₁ j₂
  have ha : ∀ j : Fin 1, 0 < a j := fun j ↦ by
    fin_cases j
    norm_num [a]
  have hh_rel : ∀ z ∈ ball (0 : ℂ) 1,
      1 - h z ≠ 0 ∧
        (1 + h z) / (1 - h z) =
          (∑ j : Fin 1, (a j : ℂ) * ((σ j + z) / (σ j - z))) + (1 + id z) / (1 - id z) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h3z : 3 + z ≠ 0 := fun h0 ↦ by
      have : z = -3 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg] at hz1
      norm_num at hz1
    have h1z : 1 - z ≠ 0 := fun h0 ↦ by
      have : z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hz1
      exact lt_irrefl 1 hz1
    have h1h : 1 - h z ≠ 0 := by
      dsimp only [h]
      rw [one_sub_div h3z, show 3 + z - (1 + 3 * z) = 2 * (1 - z) by ring]
      exact div_ne_zero (mul_ne_zero (by norm_num) h1z) h3z
    refine ⟨h1h, ?_⟩
    dsimp only [h, σ, a]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Matrix.cons_val_zero, Complex.ofReal_one, one_mul, id_eq]
    have hnum : 1 + (1 + 3 * z) / (3 + z) = 2 * (2 + 2 * z) / (3 + z) := by
      rw [one_add_div h3z]; ring
    have hden : 1 - (1 + 3 * z) / (3 + z) = 2 * (1 - z) / (3 + z) := by
      rw [one_sub_div h3z]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ h3z]
    field_simp [h1z]
    ring
  have hh_deg1 : IsBlaschkeOfDegree h 1 := by
    rw [isBlaschkeOfDegree_iff_exists_blaschkeProduct]
    have hc_lt : ‖(-1 / 3 : ℂ)‖ < 1 := by norm_num
    refine ⟨1, {(-1 / 3 : ℂ)}, Complex.isUnitDiscBlaschkeZeros_singleton.mpr hc_lt,
      Multiset.card_singleton _, fun z hz ↦ ?_⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h3z : 3 + z ≠ 0 := fun h0 ↦ by
      have : z = -3 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg] at hz1
      norm_num at hz1
    have hden : 1 - starRingEnd ℂ (-1 / 3 : ℂ) * z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le hc_lt
    rw [Complex.blaschkeProduct_singleton, Circle.coe_one, one_mul, Complex.blaschkeFactor_def]
    dsimp only [h]
    have hconj : starRingEnd ℂ (-1 / 3 : ℂ) = (-1 / 3 : ℂ) := by
      simp only [map_div₀, map_neg, map_one, map_ofNat]
    rw [hconj]
    field_simp [h3z, hden]
    ring
  have hh_not2 : ¬ IsBlaschkeOfDegree h (1 + 1) := by
    intro h2
    have heq := hh_deg1.eq_of_isBlaschkeOfDegree h2
    omega
  exact ⟨hid_deg, hid_ne, hσ, hinj, ha, hh_rel, hh_deg1, hh_not2⟩

end CayleySumDecomposition

end Papers.arxiv_2101_03559

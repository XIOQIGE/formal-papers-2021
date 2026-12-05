module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Razumikhin
public import Papers.arxiv_2101_03451.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pairwise and Dini Derivative Estimates for Close-to-Stuart–Landau Ensembles

This module formalizes the pairwise differential, delay-increment inner-product, upper right Dini
derivative, and Lipschitz delay-increment estimates from Section 3.2 of `arXiv:2101.03451v1` for
homogeneous Lohe Hermitian sphere (LHS) ensembles on complete graphs with zero free flow under a
close-to-Stuart–Landau coupling gain pair `(κ₀, κ₁)` parametrized by `κ̃ = κ₀ / 2 + κ₁`.

## Main declarations

* `hasDerivAt_closeSL_pair_diff_norm_sq`: exact time derivative of `‖z_i(r) - z_j(r - s)‖^2` along
  a global solution to `\eqref{C-8}`.
* `closeSL_pair_diff_norm_sq_deriv_le`: pairwise differential inequality `\eqref{C-9}`.
* `closeSL_pair_diff_norm_sq_sub_re_inner_le`: delay-increment inner-product approximation bound
  `\eqref{C-10}`.
* `closeSL_delayedEnsembleDiam_upperRightDini_le`: repaired upper right Dini derivative estimate
  `\eqref{C-11}` for the delayed ensemble diameter (`Lemma L3.5`).
* `closeSL_norm_sub_delayed_le`, `closeSL_norm_sub_delayed_le_of_tilde`: repaired Lipschitz
  delay-increment bounds (`Lemma L3.6`).

## Source correspondence

* `arXiv:2101.03451v1`, Section 3.2 (`\eqref{C-9}`, `\eqref{C-10}`, Lemma `L3.5`, Lemma `L3.6`):
  `closeSL_pair_diff_norm_sq_deriv_le`, `closeSL_pair_diff_norm_sq_sub_re_inner_le`,
  `closeSL_delayedEnsembleDiam_upperRightDini_le`, `closeSL_norm_sub_delayed_le`,
  `closeSL_norm_sub_delayed_le_of_tilde`.

## Formalization notes

* In `arXiv:2101.03451v1`, Lemma `L3.6` states `‖z_i(t) - z_i(t - τ)‖ ≤ 𝒞₁ τ` for all `t ≥ 0`
  without restricting to `t ≥ τ`; for `0 ≤ t < τ`, `t - τ < 0` lies in the initial history strip
  where `φ` is only continuous and need not satisfy the ODE. Restricting to `τ ≤ t` restores the
  exact bound.
* In `arXiv:2101.03451v1`, Lemma `L3.5` writes `d/dt D^{0,τ}(t)` for the piecewise-smooth maximum
  `D^{0,τ}(t)`; `closeSL_delayedEnsembleDiam_upperRightDini_le` formalizes this derivative via the
  upper right Dini derivative `Real.upperRightDini` for all `t ≥ 2 * τ`.
-/

public section

open Filter Finset MeasureTheory Metric Real Set Topology
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2101_03451

/-! ### 1. Unit-Sphere Geometry, Projection Operators, and Calculus Helpers -/

/-- Every trajectory component of a global close-to-Stuart–Landau LHS solution with unit-norm
initial history stays on the unit sphere for all times `t ≥ -τ`. -/
lemma norm_eq_one_of_ge_closeSL {κ₀ κtilde : ℝ} {d N : ℕ}
    {φ : ℝ → Ensemble d N} {τ : ℝ} (hτ : 0 ≤ τ)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    (j : Fin N) {t : ℝ} (ht : -τ ≤ t) : ‖z t j‖ = 1 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [(isGlobalCloseSLLHSSol_iff κ₀ κtilde φ τ z).mp hz |>.1 t ⟨ht, ht0⟩]; exact hφ j t ⟨ht, ht0⟩
  · exact norm_eq_one_of_isGlobalCloseSLLHSSol κ₀ κtilde φ τ hτ hφ hz j t ht0.le

/-- Nonnegativity of the close-to-Stuart–Landau delay Lipschitz constant `slDelayConst` for
`0 < N` and `0 ≤ κ₀`. -/
lemma slDelayConst_nonneg {κ₀ κ₁ : ℝ} {N : ℕ} (hN : 0 < N) (hκ₀ : 0 ≤ κ₀) :
    0 ≤ slDelayConst κ₀ κ₁ N := by
  rw [slDelayConst_def]
  have h1 : (0 : ℝ) ≤ ((N : ℝ) - 1) / (N : ℝ) :=
    div_nonneg (by linarith [(Nat.one_le_cast.mpr hN : (1 : ℝ) ≤ N)]) (by positivity)
  have h2 := le_min (by positivity : 0 ≤ κ₀ + |κ₁|) (by positivity : 0 ≤ κ₀ + |κ₀ / 2 + κ₁|)
  positivity

private lemma norm_ensembleCenter_le_one {d N : ℕ} (hN : 0 < N) (w : Ensemble d N)
    (hw : ∀ j : Fin N, ‖w j‖ = 1) : ‖ensembleCenter w‖ ≤ 1 := by
  rw [ensembleCenter_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)).trans_eq
    (by simp [hw, inv_mul_cancel₀ hNpos.ne'])

/-- Lower bound on the real inner product of the ensemble center `ensembleCenter w` with a unit
vector `x` whose distance to every particle of `w` is at most `R`. -/
lemma re_inner_ensembleCenter_ge {d N : ℕ} (hN : 0 < N) (w : Ensemble d N)
    (hw : ∀ k : Fin N, ‖w k‖ = 1) (x : HS d) (hx : ‖x‖ = 1) (R : ℝ)
    (hR : ∀ k : Fin N, ‖x - w k‖ ≤ R) : 1 - R ^ 2 / 2 ≤ (inner ℂ (ensembleCenter w) x).re := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : (inner ℂ (ensembleCenter w) x).re =
      1 - (N : ℝ)⁻¹ * ∑ k : Fin N, ‖x - w k‖ ^ 2 / 2 := by
    rw [ensembleCenter_def, inner_smul_left, Complex.conj_ofReal, sum_inner]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    have hterm : ∀ k : Fin N, (inner ℂ (w k) x).re = 1 - ‖x - w k‖ ^ 2 / 2 := fun k ↦ by
      have hsq := norm_sub_sq_of_norm_eq_one hx (hw k)
      rw [← inner_conj_symm (𝕜 := ℂ) x (w k), Complex.conj_re] at hsq
      linarith
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hNpos.ne']
  have hsum_le : (N : ℝ)⁻¹ * ∑ k : Fin N, ‖x - w k‖ ^ 2 / 2 ≤ R ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hR k) 2) zero_le_two)
      (inv_nonneg.mpr hNpos.le)).trans_eq (by simp [inv_mul_cancel_left₀ hNpos.ne'])
  linarith

private lemma norm_ensembleCenter_sub_le_delayedEnsembleDiam {d N : ℕ} (hN : 0 < N)
    (z : ℝ → Ensemble d N) (τ t : ℝ) :
    ‖ensembleCenter (z t) - ensembleCenter (z (t - τ))‖ ≤ delayedEnsembleDiam hN z τ t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show ensembleCenter (z t) - ensembleCenter (z (t - τ)) =
      (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin N, (z t k - z (t - τ) k) by
      simp only [ensembleCenter_def, Finset.sum_sub_distrib, smul_sub],
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
  exact ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
      norm_sub_delayed_le_delayedEnsembleDiam hN z τ t k k)
      (inv_nonneg.mpr hNpos.le))).trans_eq (by simp [inv_mul_cancel_left₀ hNpos.ne'])

private noncomputable def slProj {d : ℕ} (u x : HS d) : HS d :=
  u - ((Complex.re (inner ℂ u x) : ℝ) : ℂ) • x

private noncomputable def skewProj {d : ℕ} (u x : HS d) : HS d :=
  (inner ℂ x u - inner ℂ u x) • x

private lemma closeSLRHS_eq_proj {κ₀ κtilde : ℝ} {d N : ℕ} (hN : 0 < N)
    (z zτ : Ensemble d N) (j : Fin N) (hzj : ‖z j‖ = 1) : closeSLRHS κ₀ κtilde z zτ j =
      (κ₀ : ℂ) • slProj (ensembleCenter zτ) (z j) -
        ((κ₀ / (N : ℝ) : ℝ) : ℂ) • slProj (zτ j) (z j) +
      (κtilde : ℂ) • skewProj (ensembleCenter zτ) (z j) -
        ((κtilde / (N : ℝ) : ℝ) : ℂ) • skewProj (zτ j) (z j) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNneC : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNne
  have hjj : inner ℂ (z j) (z j) = 1 := by rw [inner_self_eq_norm_sq_to_K, hzj]; norm_num
  have hsum_zτ : ∑ k : Fin N, zτ k = ((N : ℝ) : ℂ) • ensembleCenter zτ := by
    rw [ensembleCenter_def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hNne,
      Complex.ofReal_one, one_smul]
  have hsum_re : (∑ k : Fin N, ((Complex.re (inner ℂ (zτ k) (z j)) : ℝ) : ℂ) • z j) =
      ((N : ℝ) : ℂ) • ((Complex.re (inner ℂ (ensembleCenter zτ) (z j)) : ℝ) : ℂ) • z j := by
    have hre_c : (inner ℂ (ensembleCenter zτ) (z j)).re =
        (N : ℝ)⁻¹ * ∑ k : Fin N, (inner ℂ (zτ k) (z j)).re := by
      rw [ensembleCenter_def, inner_smul_left, Complex.conj_ofReal, sum_inner, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    rw [← Finset.sum_smul, smul_smul, ← Complex.ofReal_mul, hre_c, mul_inv_cancel_left₀ hNne,
      Complex.ofReal_sum, Finset.sum_smul]
  have hsum_skew : (∑ k : Fin N, (inner ℂ (z j) (zτ k) - inner ℂ (zτ k) (z j)) • z j) =
      ((N : ℝ) : ℂ) • skewProj (ensembleCenter zτ) (z j) := by
    rw [skewProj, ← Finset.sum_smul, smul_smul]
    congr 1
    rw [ensembleCenter_def, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
      Complex.ofReal_inv, inner_sum, sum_inner, Finset.sum_sub_distrib]
    field_simp [hNneC]
  rw [closeSLRHS_apply]
  have h1 : ∑ k ∈ Finset.univ.erase j,
      (inner ℂ (z j) (z j) • zτ k - ((Complex.re (inner ℂ (zτ k) (z j)) : ℝ) : ℂ) • z j) =
      ((N : ℝ) : ℂ) • slProj (ensembleCenter zτ) (z j) - slProj (zτ j) (z j) := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun k ↦ zτ k - ((Complex.re (inner ℂ (zτ k) (z j)) : ℝ) : ℂ) • z j) (Finset.mem_univ j)
    have hrhs : ∑ k : Fin N, (zτ k - ((Complex.re (inner ℂ (zτ k) (z j)) : ℝ) : ℂ) • z j) =
        ((N : ℝ) : ℂ) • slProj (ensembleCenter zτ) (z j) := by
      rw [Finset.sum_sub_distrib, hsum_zτ, hsum_re, ← smul_sub, ← slProj]
    rw [hrhs, ← slProj] at hadd
    simp only [hjj, one_smul]
    exact eq_sub_of_add_eq' hadd
  have h2 : ∑ k ∈ Finset.univ.erase j, (inner ℂ (z j) (zτ k) - inner ℂ (zτ k) (z j)) • z j =
      ((N : ℝ) : ℂ) • skewProj (ensembleCenter zτ) (z j) - skewProj (zτ j) (z j) := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun k ↦ (inner ℂ (z j) (zτ k) - inner ℂ (zτ k) (z j)) • z j) (Finset.mem_univ j)
    rw [hsum_skew] at hadd
    exact eq_sub_of_add_eq' hadd
  rw [h1, h2, smul_sub, smul_sub, smul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, div_mul_cancel₀ _ hNne, div_mul_cancel₀ _ hNne]
  abel

private lemma re_inner_sub_slProj {d : ℕ} {u v x y : HS d}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : 2 * (inner ℂ (x - y) (slProj u x - slProj v y)).re =
      2 * (inner ℂ (u - v) (x - y)).re - ‖x - y‖ ^ 2 * ((inner ℂ u x).re + (inner ℂ v y).re) := by
  have hxx : inner ℂ x x = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
  have hyy : inner ℂ y y = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; norm_num
  have hxy : (inner ℂ x y).re = 1 - ‖x - y‖ ^ 2 / 2 := by
    linarith [norm_sub_sq_of_norm_eq_one hx hy]
  have hyx : (inner ℂ y x).re = 1 - ‖x - y‖ ^ 2 / 2 := by
    rw [← inner_conj_symm (𝕜 := ℂ) y x, Complex.conj_re, hxy]
  have h1 : (inner ℂ (x - y) (slProj u x)).re =
      -(inner ℂ y u).re + (inner ℂ u x).re * (1 - ‖x - y‖ ^ 2 / 2) := by
    rw [slProj, inner_sub_right, inner_sub_left, inner_sub_left, inner_smul_right,
      inner_smul_right, hxx, mul_one]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rw [← inner_conj_symm (𝕜 := ℂ) u x, Complex.conj_re, hyx]
    ring
  have h2 : (inner ℂ (x - y) (slProj v y)).re =
      (inner ℂ x v).re - (inner ℂ v y).re * (1 - ‖x - y‖ ^ 2 / 2) := by
    rw [slProj, inner_sub_right, inner_sub_left, inner_sub_left, inner_smul_right,
      inner_smul_right, hyy, mul_one]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rw [← inner_conj_symm (𝕜 := ℂ) v y, Complex.conj_re, hxy]
    ring
  have huv : (inner ℂ (u - v) (x - y)).re =
      (inner ℂ u x).re - (inner ℂ y u).re - (inner ℂ x v).re + (inner ℂ v y).re := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [Complex.sub_re]
    rw [← inner_conj_symm (𝕜 := ℂ) y u, ← inner_conj_symm (𝕜 := ℂ) x v, Complex.conj_re,
      Complex.conj_re]
    ring
  rw [inner_sub_right, Complex.sub_re, h1, h2, huv]
  ring

private lemma re_inner_sub_skewProj {d : ℕ} {u v x y : HS d}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : 2 * (inner ℂ (x - y) (skewProj u x - skewProj v y)).re =
      4 * (inner ℂ x y).im * ((inner ℂ u x).im - (inner ℂ v y).im) := by
  have hxx : inner ℂ x x = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
  have hyy : inner ℂ y y = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; norm_num
  have hdiff_c : ∀ w : ℂ, starRingEnd ℂ w - w = Complex.ofReal (-2 * w.im) * Complex.I :=
    fun w ↦ by apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
  rw [skewProj, skewProj, inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_left,
    inner_sub_left, hxx, hyy, ← inner_conj_symm (𝕜 := ℂ) x u, ← inner_conj_symm (𝕜 := ℂ) y v,
    hdiff_c (inner ℂ u x), hdiff_c (inner ℂ v y), ← inner_conj_symm (𝕜 := ℂ) y x]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Compatibility between the real inner product and the real part of the complex inner product on
`HS d`. -/
lemma real_inner_hs_eq_re' {d : ℕ} (z w : HS d) : inner ℝ z w = (inner ℂ z w).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]

private lemma norm_slProj_sub_le {d : ℕ} {u v x y : HS d}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖slProj u x - slProj v y‖ ≤ ‖x - y‖ + ‖u - v‖ := by
  set w := u - v
  have hpart1 : ‖w - (inner ℂ w x).re • x‖ ≤ ‖w‖ := by
    have hsq : ‖w - (inner ℂ w x).re • x‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_hs_eq_re', norm_smul,
        Real.norm_eq_abs, hx, mul_one, sq_abs]
      nlinarith [sq_nonneg (inner ℂ w x).re]
    nlinarith [norm_nonneg (w - (inner ℂ w x).re • x), norm_nonneg w]
  have hpart2 : ‖(inner ℂ v y).re • y - (inner ℂ v x).re • x‖ ≤ ‖x - y‖ := by
    set α := (inner ℂ v x).re
    set β := (inner ℂ v y).re
    set c := (inner ℂ x y).re
    have hcyx : (inner ℂ y x).re = c := by rw [← inner_conj_symm (𝕜 := ℂ) y x, Complex.conj_re]
    have hnorm_ab : ‖β • y - α • x‖ ^ 2 = α ^ 2 + β ^ 2 - 2 * c * α * β := by
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_hs_eq_re',
        hcyx, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx, hy, mul_one, mul_one,
        sq_abs, sq_abs]
      ring
    have hc_sq : c ^ 2 ≤ 1 := by
      have := (Complex.abs_re_le_norm (inner ℂ x y)).trans
        ((norm_inner_le_norm (𝕜 := ℂ) x y).trans (by rw [hx, hy, mul_one]))
      nlinarith [abs_nonneg c, sq_abs c]
    have hxy_sq := norm_sub_sq_of_norm_eq_one hx hy
    have hsq_le : α ^ 2 + β ^ 2 - 2 * c * α * β ≤ ‖x - y‖ ^ 2 := by
      rcases eq_or_lt_of_le hc_sq with hceq | hclt
      · rcases sq_eq_one_iff.mp hceq with hc1 | hc1
        · obtain rfl : x = y := sub_eq_zero.mp (norm_eq_zero.mp
            (by have : ‖x - y‖ ^ 2 = 0 := by dsimp [c] at hc1; rw [hxy_sq, hc1]; ring
                nlinarith [norm_nonneg (x - y)]))
          have hab : α = β := rfl
          dsimp [c] at hc1 ⊢
          rw [hab, hxy_sq, hc1]
          linarith
        · have hre_bd : ∀ z : HS d, ‖z‖ = 1 → (inner ℂ v z).re ^ 2 ≤ 1 := fun z hz ↦ by
            have := (Complex.abs_re_le_norm (inner ℂ v z)).trans
              (((norm_inner_le_norm (𝕜 := ℂ) v z).trans_eq (by rw [hz, mul_one])).trans hv)
            nlinarith [abs_nonneg (inner ℂ v z).re, sq_abs (inner ℂ v z).re]
          have h1 := hre_bd x hx
          have h2 := hre_bd y hy
          dsimp [c] at hc1 ⊢
          rw [hxy_sq, hc1]
          dsimp [α, β]
          nlinarith
      · set p := α - c * β
        set q := β - c * α
        set gramVec : HS d := (1 - c ^ 2) • v - p • x - q • y
        have hin1 : inner ℝ ((1 - c ^ 2) • v) (p • x) = (1 - c ^ 2) * p * α := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_hs_eq_re']
          dsimp [α]
          ring
        have hin2 : inner ℝ ((1 - c ^ 2) • v - p • x) (q • y) =
            (1 - c ^ 2) * q * β - p * q * c := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_right, real_inner_hs_eq_re', real_inner_hs_eq_re']
          dsimp [β, c]
          ring
        have hgram_eq : ‖gramVec‖ ^ 2 =
            (1 - c ^ 2) ^ 2 * ‖v‖ ^ 2 - (1 - c ^ 2) * (α ^ 2 + β ^ 2 - 2 * c * α * β) := by
          dsimp [gramVec]
          rw [norm_sub_sq_real, norm_sub_sq_real, hin1, hin2, norm_smul, norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow,
            sq_abs, sq_abs, sq_abs, hx, hy]
          dsimp [p, q]
          ring
        have h1c2 : α ^ 2 + β ^ 2 - 2 * c * α * β ≤ 1 - c ^ 2 := le_of_mul_le_mul_left
          (by nlinarith [sq_nonneg ‖gramVec‖, sq_nonneg (1 - c ^ 2),
            (by nlinarith [norm_nonneg v] : ‖v‖ ^ 2 ≤ 1)]) (sub_pos.mpr hclt)
        change ‖x - y‖ ^ 2 = 2 * (1 - c) at hxy_sq
        rw [hxy_sq]
        nlinarith [sq_nonneg (1 - c)]
    nlinarith [norm_nonneg ((inner ℂ v y).re • y - (inner ℂ v x).re • x), norm_nonneg (x - y)]
  rw [show slProj u x - slProj v y =
      (w - (inner ℂ w x).re • x) + ((inner ℂ v y).re • y - (inner ℂ v x).re • x) by
    simp only [slProj, w, inner_sub_left, Complex.sub_re, Complex.coe_smul, sub_smul]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (add_comm _ _))

private lemma norm_skewProj_sub_le {d : ℕ} {u v x y : HS d}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖skewProj u x - skewProj v y‖ ≤ 2 * (2 * ‖x - y‖ + ‖u - v‖) := by
  have hcoeff1 : ‖(inner ℂ x u - inner ℂ u x) - (inner ℂ y v - inner ℂ v y)‖ ≤
      2 * ‖u - v‖ + 2 * ‖x - y‖ := by
    rw [show (inner ℂ x u - inner ℂ u x) - (inner ℂ y v - inner ℂ v y) =
      (inner ℂ x (u - v) - inner ℂ (u - v) x) + (inner ℂ (x - y) v - inner ℂ v (x - y)) by
      rw [inner_sub_right, inner_sub_left, inner_sub_left, inner_sub_right]; ring]
    have h1 := norm_inner_le_norm (𝕜 := ℂ) x (u - v)
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (u - v) x
    have h3 := norm_inner_le_norm (𝕜 := ℂ) (x - y) v
    have h4 := norm_inner_le_norm (𝕜 := ℂ) v (x - y)
    rw [hx, one_mul] at h1
    rw [hx, mul_one] at h2
    have h5 : ‖inner ℂ (x - y) v - inner ℂ v (x - y)‖ ≤ 2 * ‖x - y‖ := by
      have := mul_le_mul_of_nonneg_left hv (norm_nonneg (x - y))
      exact (norm_sub_le _ _).trans (by linarith)
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by linarith)) h5)
  have hcoeff2 : ‖inner ℂ y v - inner ℂ v y‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _)
      (norm_inner_le_norm (𝕜 := ℂ) _ _)).trans (by rw [hy]; linarith))
  rw [show skewProj u x - skewProj v y =
      ((inner ℂ x u - inner ℂ u x) - (inner ℂ y v - inner ℂ v y)) • x +
        (inner ℂ y v - inner ℂ v y) • (x - y) by simp only [skewProj, sub_smul, smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hx, mul_one]
  have := mul_le_mul_of_nonneg_right hcoeff2 (norm_nonneg (x - y))
  linarith

private lemma norm_closeSLRHS_diff_le {κ₀ κtilde : ℝ} {d N : ℕ} (hN : 0 < N)
    (hκ₀ : 0 ≤ κ₀) (z₁ z₁τ z₂ z₂τ : Ensemble d N) (i j : Fin N)
    (hx : ‖z₁ i‖ = 1) (hy : ‖z₂ j‖ = 1) (hyτ : ‖z₂τ j‖ = 1) (hyc : ‖ensembleCenter z₂τ‖ ≤ 1) :
    ‖closeSLRHS κ₀ κtilde z₁ z₁τ i - closeSLRHS κ₀ κtilde z₂ z₂τ j‖ ≤
      2 * κ₀ * (‖z₁ i - z₂ j‖ + ‖ensembleCenter z₁τ - ensembleCenter z₂τ‖) +
      (2 * κ₀ / (N : ℝ)) * (‖z₁ i - z₂ j‖ + ‖z₁τ i - z₂τ j‖) +
      2 * |κtilde| * (2 * ‖z₁ i - z₂ j‖ + ‖ensembleCenter z₁τ - ensembleCenter z₂τ‖) +
      (2 * |κtilde| / (N : ℝ)) * (2 * ‖z₁ i - z₂ j‖ + ‖z₁τ i - z₂τ j‖) := by
  set xc1 := ensembleCenter z₁τ
  set xc2 := ensembleCenter z₂τ
  have hsm : ∀ (a : ℝ) (vec : HS d), ‖(a : ℂ) • vec‖ = |a| * ‖vec‖ :=
    fun a vec ↦ by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖closeSLRHS κ₀ κtilde z₁ z₁τ i - closeSLRHS κ₀ κtilde z₂ z₂τ j‖ ≤
      κ₀ * ‖slProj xc1 (z₁ i) - slProj xc2 (z₂ j)‖ +
      (κ₀ / (N : ℝ)) * ‖slProj (z₁τ i) (z₁ i) - slProj (z₂τ j) (z₂ j)‖ +
      |κtilde| * ‖skewProj xc1 (z₁ i) - skewProj xc2 (z₂ j)‖ +
      (|κtilde| / (N : ℝ)) * ‖skewProj (z₁τ i) (z₁ i) - skewProj (z₂τ j) (z₂ j)‖ := by
    rw [show closeSLRHS κ₀ κtilde z₁ z₁τ i - closeSLRHS κ₀ κtilde z₂ z₂τ j =
        ((κ₀ : ℂ) • (slProj xc1 (z₁ i) - slProj xc2 (z₂ j)) -
         ((κ₀ / (N : ℝ) : ℝ) : ℂ) • (slProj (z₁τ i) (z₁ i) - slProj (z₂τ j) (z₂ j))) +
        ((κtilde : ℂ) • (skewProj xc1 (z₁ i) - skewProj xc2 (z₂ j)) -
         ((κtilde / (N : ℝ) : ℝ) : ℂ) • (skewProj (z₁τ i) (z₁ i) - skewProj (z₂τ j) (z₂ j))) by
      rw [closeSLRHS_eq_proj hN z₁ z₁τ i hx, closeSLRHS_eq_proj hN z₂ z₂τ j hy]
      simp only [smul_sub]; abel]
    refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))).trans ?_
    rw [hsm, hsm, hsm, hsm, abs_of_nonneg hκ₀,
      abs_of_nonneg (div_nonneg hκ₀ (Nat.cast_nonneg N)), abs_div, Nat.abs_cast]
    linarith
  have p1 := mul_le_mul_of_nonneg_left (norm_slProj_sub_le (u := xc1) (v := xc2) hx hy hyc) hκ₀
  have p2 := mul_le_mul_of_nonneg_left
    (norm_slProj_sub_le (u := z₁τ i) (v := z₂τ j) hx hy hyτ.le) (div_nonneg hκ₀ (Nat.cast_nonneg N))
  have p3 := (mul_le_mul_of_nonneg_left (norm_skewProj_sub_le (u := xc1) (v := xc2) hx hy hyc)
    (abs_nonneg κtilde)).trans_eq (by ring :
    |κtilde| * (2 * (2 * ‖z₁ i - z₂ j‖ + ‖xc1 - xc2‖)) =
    2 * |κtilde| * (2 * ‖z₁ i - z₂ j‖ + ‖xc1 - xc2‖))
  have p4 := (mul_le_mul_of_nonneg_left
    (norm_skewProj_sub_le (u := z₁τ i) (v := z₂τ j) hx hy hyτ.le)
    (div_nonneg (abs_nonneg κtilde) (Nat.cast_nonneg N))).trans_eq (by ring :
    (|κtilde| / (N : ℝ)) * (2 * (2 * ‖z₁ i - z₂ j‖ + ‖z₁τ i - z₂τ j‖)) =
    (2 * |κtilde| / (N : ℝ)) * (2 * ‖z₁ i - z₂ j‖ + ‖z₁τ i - z₂τ j‖))
  have h1 : κ₀ * (‖z₁ i - z₂ j‖ + ‖xc1 - xc2‖) ≤ 2 * κ₀ * (‖z₁ i - z₂ j‖ + ‖xc1 - xc2‖) := by
    nlinarith [add_nonneg (norm_nonneg (z₁ i - z₂ j)) (norm_nonneg (xc1 - xc2))]
  have h2 : (κ₀ / (N : ℝ)) * (‖z₁ i - z₂ j‖ + ‖z₁τ i - z₂τ j‖) ≤
      (2 * κ₀ / (N : ℝ)) * (‖z₁ i - z₂ j‖ + ‖z₁τ i - z₂τ j‖) := by
    have hnn : 0 ≤ (κ₀ / (N : ℝ)) * (‖z₁ i - z₂ j‖ + ‖z₁τ i - z₂τ j‖) := by positivity
    have heq : (2 * κ₀ / (N : ℝ)) * (‖z₁ i - z₂ j‖ + ‖z₁τ i - z₂τ j‖) =
        2 * ((κ₀ / (N : ℝ)) * (‖z₁ i - z₂ j‖ + ‖z₁τ i - z₂τ j‖)) := by ring
    linarith
  linarith

private lemma continuousOn_finset_sum' {ι α E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → α → E) (t : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `t ↦ closeSLRHS κ₀ κtilde (f t) (g t) k` along ensembles continuous on `s`. -/
lemma continuousOn_closeSLRHS_comp (κ₀ κtilde : ℝ) {d N : ℕ} {f g : ℝ → Ensemble d N}
    {s : Set ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (k : Fin N) :
    ContinuousOn (fun t ↦ closeSLRHS κ₀ κtilde (f t) (g t) k) s := by
  simp only [closeSLRHS_apply]
  have hk1 : ContinuousOn (fun t ↦ f t k) s := (continuous_apply k).comp_continuousOn hf
  refine ContinuousOn.add ((continuousOn_const (c := ((κ₀ / (N : ℝ) : ℝ) : ℂ))).smul
      (continuousOn_finset_sum' (Finset.univ.erase k) (fun m t ↦
        inner ℂ (f t k) (f t k) • g t m -
          ((Complex.re (inner ℂ (g t m) (f t k)) : ℝ) : ℂ) • f t k) s fun m _ ↦
        ((hk1.inner (𝕜 := ℂ) hk1).smul ((continuous_apply m).comp_continuousOn hg)).sub
          ((Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn
            (((continuous_apply m).comp_continuousOn hg).inner (𝕜 := ℂ) hk1))).smul hk1)))
    ((continuousOn_const (c := ((κtilde / (N : ℝ) : ℝ) : ℂ))).smul
      (continuousOn_finset_sum' (Finset.univ.erase k) (fun m t ↦
        (inner ℂ (f t k) (g t m) - inner ℂ (g t m) (f t k)) • f t k) s fun m _ ↦
        ((hk1.inner (𝕜 := ℂ) ((continuous_apply m).comp_continuousOn hg)).sub
          (((continuous_apply m).comp_continuousOn hg).inner (𝕜 := ℂ) hk1)).smul hk1))

/-- Right-hand continuity of the delayed pairwise distance `u ↦ ‖z u p.1 - z (u - τ) p.2‖` at
`t ≥ 0` when each component of `z` is continuous on `[-τ, ∞)`. -/
lemma continuousWithinAt_delayedPairNorm {d N : ℕ} (z : ℝ → Ensemble d N)
    (τ : ℝ) (hτ : 0 ≤ τ) (hz : ∀ j : Fin N, ContinuousOn (fun u ↦ z u j) (Set.Ici (-τ)))
    (t : ℝ) (ht : 0 ≤ t) (p : Fin N × Fin N) :
    ContinuousWithinAt (fun u ↦ ‖z u p.1 - z (u - τ) p.2‖) (Set.Ici t) t :=
  (((hz p.1).mono fun u hu ↦ by simp only [Set.mem_Ici] at hu ⊢; linarith).sub
    ((hz p.2).comp (continuous_sub_right τ).continuousOn
      fun u hu ↦ by simp only [Set.mem_Ici] at hu ⊢; linarith)).norm t self_mem_Ici

private lemma hasDerivAt_delayedPairNorm_of_sq {d N : ℕ} (z : ℝ → Ensemble d N)
    (i j : Fin N) {τ t dval : ℝ} (hd : HasDerivAt (fun u ↦ ‖z u i - z (u - τ) j‖ ^ 2) dval t)
    (hpos : 0 < ‖z t i - z (t - τ) j‖) :
    HasDerivAt (fun u ↦ ‖z u i - z (u - τ) j‖) (dval / (2 * ‖z t i - z (t - τ) j‖)) t := by
  have hsqrt := hd.sqrt (sq_pos_of_pos hpos).ne'
  have hfn : (fun u ↦ Real.sqrt (‖z u i - z (u - τ) j‖ ^ 2)) =
      fun u ↦ ‖z u i - z (u - τ) j‖ := by ext u; exact Real.sqrt_sq (norm_nonneg _)
  rw [hfn, Real.sqrt_sq (norm_nonneg _)] at hsqrt; exact hsqrt

private lemma hasDerivAt_shift_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t c : ℝ} (hf : HasDerivAt f f' (t + c)) :
    HasDerivAt (fun u ↦ f (u + c)) f' t := by
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).add_const c)

private lemma sSup_image_Ioo_eq_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) : sSup (f '' Set.Ioo a b) = sSup (f '' Set.Icc a b) := by
  have hbdd_cc := isCompact_Icc.bddAbove_image hf
  have hbdd_oo := hbdd_cc.mono (Set.image_mono Set.Ioo_subset_Icc_self)
  have hne_oo : (f '' Set.Ioo a b).Nonempty :=
    ⟨f ((a + b) / 2), ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  refine le_antisymm (csSup_le_csSup hbdd_cc hne_oo (Set.image_mono Set.Ioo_subset_Icc_self))
    (csSup_le ((Set.nonempty_Icc.mpr hab.le).image f) ?_)
  rintro y ⟨x, hx, rfl⟩
  let u : ℕ → ℝ := fun n ↦ x + ((a + b) / 2 - x) / ((n : ℝ) + 2)
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo a b := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hθ_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn_pos
    have hθ_lt : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one hn_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [show u n = (1 - 1 / ((n : ℝ) + 2)) * x + (1 / ((n : ℝ) + 2)) * ((a + b) / 2) by
      dsimp [u]; ring]
    constructor <;> nlinarith [hx.1, hx.2]
  exact le_of_tendsto ((hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
      Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hu_mem n)⟩))
    (Eventually.of_forall fun n ↦ le_csSup hbdd_oo ⟨u n, hu_mem n, rfl⟩)

/-! ### 2. Close-to-SL Pairwise Estimates and Delayed Diameter Bounds -/

/-- Exact time derivative of `r ↦ ‖z r i - z (r - s) j‖ ^ 2` along a global solution `z` to the
close-to-Stuart–Landau delayed LHS system whenever `0 < t` and `s < t`. -/
theorem hasDerivAt_closeSL_pair_diff_norm_sq (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    (i j : Fin N) (s t : ℝ) (ht0 : 0 < t) (hts : s < t) :
    HasDerivAt (fun r ↦ ‖z r i - z (r - s) j‖ ^ 2) (2 * (inner ℂ (z t i - z (t - s) j)
        (closeSLRHS κ₀ κtilde (z t) (z (t - τ)) i -
          closeSLRHS κ₀ κtilde (z (t - s)) (z (t - s - τ)) j)).re) t := by
  have hderiv := (isGlobalCloseSLLHSSol_iff κ₀ κtilde φ τ z).mp hz |>.2.2
  exact hasDerivAt_norm_sq ((hderiv i t ht0).sub
    (by simpa [sub_eq_add_neg] using hasDerivAt_shift_add (c := -s) (by
      simpa [sub_eq_add_neg] using hderiv j (t - s) (sub_pos.mpr hts))))

private lemma abs_im_inner_sub_le {d : ℕ} {a b x y : HS d}
    (hx : ‖x‖ = 1) (hb : ‖b‖ ≤ 1) :
    |(inner ℂ a x).im - (inner ℂ b y).im| ≤ ‖a - b‖ + ‖x - y‖ := by
  rw [show (inner ℂ a x).im - (inner ℂ b y).im =
    (inner ℂ (a - b) x + inner ℂ b (x - y)).im by
    rw [inner_sub_left, inner_sub_right]
    simp only [Complex.add_im, Complex.sub_im]
    ring]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (a - b) x
  have h2 := norm_inner_le_norm (𝕜 := ℂ) b (x - y)
  have h3 :=
    (Complex.abs_im_le_norm (inner ℂ (a - b) x + inner ℂ b (x - y))).trans (norm_add_le _ _)
  rw [hx, mul_one] at h1
  have h4 := mul_le_mul_of_nonneg_right hb (norm_nonneg (x - y))
  rw [one_mul] at h4
  linarith

/-- Upper bound on the time derivative of `r ↦ ‖z r i - z (r - s) j‖ ^ 2` along a global
close-to-Stuart–Landau LHS solution for `0 ≤ κ₀`, `0 ≤ s`, and `s < t`. -/
lemma closeSL_pair_diff_norm_sq_deriv_le_of_lt (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    (i j : Fin N) (s t : ℝ) (hs : 0 ≤ s) (hts : s < t) : ∃ dval : ℝ,
      HasDerivAt (fun r ↦ ‖z r i - z (r - s) j‖ ^ 2) dval t ∧ dval ≤ 2 * κ₀ *
          (inner ℂ (ensembleCenter (z (t - τ)) - ensembleCenter (z (t - (s + τ))))
            (z t i - z (t - s) j)).re -
        κ₀ * ‖z t i - z (t - s) j‖ ^ 2 * ((inner ℂ (ensembleCenter (z (t - τ))) (z t i)).re +
           (inner ℂ (ensembleCenter (z (t - (s + τ)))) (z (t - s) j)).re) -
        (2 * κ₀ / (N : ℝ)) * ((inner ℂ (z t i - z (t - s) j)
            (z (t - τ) i - z (t - (s + τ)) j)).re -
           ‖z t i - z (t - s) j‖ ^ 2) +
        4 * |κtilde| * ‖z t i - z (t - s) j‖ *
          (‖ensembleCenter (z (t - τ)) - ensembleCenter (z (t - (s + τ)))‖ +
           ‖z t i - z (t - s) j‖) +
        (4 / (N : ℝ)) * |κtilde| * ‖z t i - z (t - s) j‖ *
          (‖z t i - z (t - s) j‖ + ‖z (t - τ) i - z (t - (s + τ)) j‖) := by
  refine ⟨_, hasDerivAt_closeSL_pair_diff_norm_sq κ₀ κtilde φ τ hz i j s t
    (hs.trans_lt hts) hts, ?_⟩; have hN : 0 < N := i.pos
  set x := z t i; set y := z (t - s) j; set xτ := z (t - τ) i; set yτ := z (t - s - τ) j
  set xc := ensembleCenter (z (t - τ)); set yc := ensembleCenter (z (t - s - τ))
  have hx := norm_eq_one_of_ge_closeSL hτ hφ hz i (by linarith : -τ ≤ t)
  have hy := norm_eq_one_of_ge_closeSL hτ hφ hz j (by linarith : -τ ≤ t - s)
  have hxτ := norm_eq_one_of_ge_closeSL hτ hφ hz i (by linarith : -τ ≤ t - τ)
  have hyτ := norm_eq_one_of_ge_closeSL hτ hφ hz j (by linarith : -τ ≤ t - s - τ)
  have hyc : ‖yc‖ ≤ 1 := norm_ensembleCenter_le_one hN _
    fun k ↦ norm_eq_one_of_ge_closeSL hτ hφ hz k (by linarith)
  have hre_smul : ∀ (c : ℝ) (w : HS d),
      2 * (inner ℂ (x - y) ((c : ℂ) • w)).re = c * (2 * (inner ℂ (x - y) w).re) := fun c w ↦ by
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hexpand : 2 * (inner ℂ (x - y) (closeSLRHS κ₀ κtilde (z t) (z (t - τ)) i -
          closeSLRHS κ₀ κtilde (z (t - s)) (z (t - s - τ)) j)).re =
      κ₀ * (2 * (inner ℂ (xc - yc) (x - y)).re -
        ‖x - y‖ ^ 2 * ((inner ℂ xc x).re + (inner ℂ yc y).re)) -
      (κ₀ / (N : ℝ)) * (2 * (inner ℂ (xτ - yτ) (x - y)).re -
        ‖x - y‖ ^ 2 * ((inner ℂ xτ x).re + (inner ℂ yτ y).re)) +
      κtilde * (4 * (inner ℂ x y).im * ((inner ℂ xc x).im - (inner ℂ yc y).im)) -
      (κtilde / (N : ℝ)) * (4 * (inner ℂ x y).im * ((inner ℂ xτ x).im - (inner ℂ yτ y).im)) := by
    rw [show closeSLRHS κ₀ κtilde (z t) (z (t - τ)) i -
        closeSLRHS κ₀ κtilde (z (t - s)) (z (t - s - τ)) j =
        (κ₀ : ℂ) • (slProj xc x - slProj yc y) -
          ((κ₀ / (N : ℝ) : ℝ) : ℂ) • (slProj xτ x - slProj yτ y) +
        (κtilde : ℂ) • (skewProj xc x - skewProj yc y) -
          ((κtilde / (N : ℝ) : ℝ) : ℂ) • (skewProj xτ x - skewProj yτ y) by
      rw [closeSLRHS_eq_proj hN (z t) (z (t - τ)) i hx,
        closeSLRHS_eq_proj hN (z (t - s)) (z (t - s - τ)) j hy]; simp only [smul_sub]; abel]
    rw [inner_sub_right, inner_add_right, inner_sub_right]
    simp only [Complex.sub_re, Complex.add_re]
    rw [mul_sub, mul_add, mul_sub, hre_smul, hre_smul, hre_smul, hre_smul,
      re_inner_sub_slProj hx hy, re_inner_sub_slProj hx hy,
      re_inner_sub_skewProj hx hy, re_inner_sub_skewProj hx hy]
  have hre_xτx : (inner ℂ xτ x).re ≤ 1 := (le_trans (le_abs_self _)
    (Complex.abs_re_le_norm _)).trans
    ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans (by rw [hxτ, hx, mul_one]))
  have hre_yτy : (inner ℂ yτ y).re ≤ 1 := (le_trans (le_abs_self _)
    (Complex.abs_re_le_norm _)).trans
    ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans (by rw [hyτ, hy, mul_one]))
  have hterm_n : -(κ₀ / (N : ℝ)) * (2 * (inner ℂ (xτ - yτ) (x - y)).re -
        ‖x - y‖ ^ 2 * ((inner ℂ xτ x).re + (inner ℂ yτ y).re)) ≤
      -(2 * κ₀ / (N : ℝ)) * ((inner ℂ (x - y) (xτ - yτ)).re - ‖x - y‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖x - y‖] :
      ‖x - y‖ ^ 2 * ((inner ℂ xτ x).re + (inner ℂ yτ y).re) ≤ 2 * ‖x - y‖ ^ 2)
      (div_nonneg hκ₀ (Nat.cast_nonneg N))
    rw [show (inner ℂ (xτ - yτ) (x - y)).re = (inner ℂ (x - y) (xτ - yτ)).re by
      rw [← inner_conj_symm (𝕜 := ℂ) (x - y) (xτ - yτ), Complex.conj_re]]
    have hring : -(2 * κ₀ / (N : ℝ)) * ((inner ℂ (x - y) (xτ - yτ)).re - ‖x - y‖ ^ 2) =
        -(κ₀ / (N : ℝ)) * (2 * (inner ℂ (x - y) (xτ - yτ)).re - 2 * ‖x - y‖ ^ 2) := by ring
    linarith
  have him_xy : |(inner ℂ x y).im| ≤ ‖x - y‖ := by
    rw [show (inner ℂ x y).im = (inner ℂ (x - y) y).im by
      rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hy]; simp]
    exact (Complex.abs_im_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans (by rw [hy, mul_one]))
  have hkt : ∀ (c : ℝ) (a b : HS d), ‖b‖ ≤ 1 →
      c * (4 * (inner ℂ x y).im * ((inner ℂ a x).im - (inner ℂ b y).im)) ≤
      4 * |c| * ‖x - y‖ * (‖a - b‖ + ‖x - y‖) := fun c a b hb ↦ by
    rw [show c * (4 * (inner ℂ x y).im * ((inner ℂ a x).im - (inner ℂ b y).im)) =
      4 * c * (inner ℂ x y).im * ((inner ℂ a x).im - (inner ℂ b y).im) by ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left him_xy (by positivity))
      (abs_im_inner_sub_le hx hb) (abs_nonneg _) (by positivity)
  have hkt1 := hkt κtilde xc yc hyc
  have hkt2 : -(κtilde / (N : ℝ)) *
      (4 * (inner ℂ x y).im * ((inner ℂ xτ x).im - (inner ℂ yτ y).im)) ≤
      (4 / (N : ℝ)) * |κtilde| * ‖x - y‖ * (‖x - y‖ + ‖xτ - yτ‖) := by
    have h := hkt (-κtilde / (N : ℝ)) xτ yτ hyτ.le
    rw [neg_div, abs_neg, abs_div, Nat.abs_cast] at h
    convert h using 1
    ring
  rw [hexpand, show t - (s + τ) = t - s - τ by ring]; linarith

/-- Derivative bound on the delayed squared pairwise distance `‖z_i(t) - z_j(t - s)‖^2` along a
global solution to the close-to-Stuart–Landau delayed LHS system for `0 ≤ s` and `s < t` (in
particular for all `t ≥ s + τ` when `0 < τ`). -/
theorem closeSL_pair_diff_norm_sq_deriv_le (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    (i j : Fin N) (s t : ℝ) (hs : 0 ≤ s) (hts : s < t) : ∃ dval : ℝ,
      HasDerivAt (fun r ↦ ‖z r i - z (r - s) j‖ ^ 2) dval t ∧ dval ≤ 2 * κ₀ *
          (inner ℂ (ensembleCenter (z (t - τ)) - ensembleCenter (z (t - (s + τ))))
            (z t i - z (t - s) j)).re -
        κ₀ * ‖z t i - z (t - s) j‖ ^ 2 * ((inner ℂ (ensembleCenter (z (t - τ))) (z t i)).re +
           (inner ℂ (ensembleCenter (z (t - (s + τ)))) (z (t - s) j)).re) -
        (2 * κ₀ / (N : ℝ)) * ((inner ℂ (z t i - z (t - s) j)
            (z (t - τ) i - z (t - (s + τ)) j)).re -
           ‖z t i - z (t - s) j‖ ^ 2) +
        4 * |κtilde| * ‖z t i - z (t - s) j‖ *
          (‖ensembleCenter (z (t - τ)) - ensembleCenter (z (t - (s + τ)))‖ +
           ‖z t i - z (t - s) j‖) +
        (4 / (N : ℝ)) * |κtilde| * ‖z t i - z (t - s) j‖ *
          (‖z t i - z (t - s) j‖ + ‖z (t - τ) i - z (t - (s + τ)) j‖) :=
  closeSL_pair_diff_norm_sq_deriv_le_of_lt κ₀ κtilde φ τ hτ hκ₀ hφ hz i j s t hs hts

/-- Delay-increment inner-product approximation bound along a global solution to the
close-to-Stuart–Landau delayed LHS system for `0 ≤ s`, `0 < u`, and `u + s ≤ t`. -/
theorem closeSL_pair_diff_norm_sq_sub_re_inner_le (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 < κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    (i j : Fin N) (s u t : ℝ) (hs : 0 ≤ s) (hu : 0 < u) (ht : u + s ≤ t) :
    |‖z t i - z (t - s) j‖ ^ 2 -
      (inner ℂ (z (t - u) i - z (t - (u + s)) j) (z t i - z (t - s) j)).re| ≤ 2 * u * κ₀ *
        sSup ((fun v ↦ ‖z v i - z (v - s) j‖ +
          ‖ensembleCenter (z (v - τ)) - ensembleCenter (z (v - (s + τ)))‖) '' Set.Ioo (t - u) t) *
        ‖z t i - z (t - s) j‖ +
      (2 * u * κ₀ / (N : ℝ)) * sSup ((fun v ↦ ‖z v i - z (v - s) j‖ +
          ‖z (v - τ) i - z (v - (s + τ)) j‖) '' Set.Ioo (t - u) t) *
        ‖z t i - z (t - s) j‖ +
      2 * u * |κtilde| * sSup ((fun v ↦ 2 * ‖z v i - z (v - s) j‖ +
          ‖ensembleCenter (z (v - τ)) - ensembleCenter (z (v - (s + τ)))‖) '' Set.Ioo (t - u) t) *
        ‖z t i - z (t - s) j‖ +
      (2 * u * |κtilde| / (N : ℝ)) * sSup ((fun v ↦ 2 * ‖z v i - z (v - s) j‖ +
          ‖z (v - τ) i - z (v - (s + τ)) j‖) '' Set.Ioo (t - u) t) *
        ‖z t i - z (t - s) j‖ := by
  have hN : 0 < N := i.pos; let w : ℝ → HS d := fun v ↦ z v i - z (v - s) j
  let w' : ℝ → HS d := fun v ↦
    closeSLRHS κ₀ κtilde (z v) (z (v - τ)) i - closeSLRHS κ₀ κtilde (z (v - s)) (z (v - s - τ)) j
  have hsol := (isGlobalCloseSLLHSSol_iff κ₀ κtilde φ τ z).mp hz
  have hz_cont := continuousOn_pi.mpr hsol.2.1
  have hsh : ∀ r : ℝ, r ≤ s + τ → ContinuousOn (fun v ↦ z (v - r)) (Set.Icc (t - u) t) :=
    fun r hr ↦ hz_cont.comp (continuous_sub_right r).continuousOn
      fun v hv ↦ by simp only [Set.mem_Ici]; linarith [hv.1]
  have hftc : ∫ v in (t - u)..t, w' v = w t - w (t - u) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by linarith)
      (((hsol.2.1 i).mono fun v hv ↦ by simp only [Set.mem_Ici]; linarith [hv.1]).sub
        ((hsol.2.1 j).comp (continuous_sub_right s).continuousOn
          fun v hv ↦ by simp only [Set.mem_Ici]; linarith [hv.1]))
      (fun v ⟨hv1, _⟩ ↦ ((hsol.2.2 i v (Set.mem_Ioi.mpr (by linarith))).sub
        (by simpa [sub_eq_add_neg] using hasDerivAt_shift_add (c := -s) (by
          simpa [sub_eq_add_neg] using hsol.2.2 j (v - s)
            (Set.mem_Ioi.mpr (by linarith))))).hasDerivWithinAt)
      ((((continuousOn_closeSLRHS_comp κ₀ κtilde
        (hz_cont.mono fun v hv ↦ by simp only [Set.mem_Ici]; linarith [hv.1])
        (hsh τ (by linarith)) i).sub
        (continuousOn_closeSLRHS_comp κ₀ κtilde (hsh s (by linarith))
          ((hsh (s + τ) le_rfl).congr fun v _ ↦ by ring_nf) j)).mono
        (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable)
  let g₁ : ℝ → ℝ := fun v ↦
    ‖z v i - z (v - s) j‖ + ‖ensembleCenter (z (v - τ)) - ensembleCenter (z (v - (s + τ)))‖
  let g₂ : ℝ → ℝ := fun v ↦ ‖z v i - z (v - s) j‖ + ‖z (v - τ) i - z (v - (s + τ)) j‖
  let g₃ : ℝ → ℝ := fun v ↦
    2 * ‖z v i - z (v - s) j‖ + ‖ensembleCenter (z (v - τ)) - ensembleCenter (z (v - (s + τ)))‖
  let g₄ : ℝ → ℝ := fun v ↦ 2 * ‖z v i - z (v - s) j‖ + ‖z (v - τ) i - z (v - (s + τ)) j‖
  have hunit : ∀ v ∈ Set.Ioo (t - u) t,
      ‖z v i‖ = 1 ∧ ‖z (v - s) j‖ = 1 ∧ ‖z (v - τ) i‖ = 1 ∧ ‖z (v - (s + τ)) j‖ = 1 ∧
        ‖ensembleCenter (z (v - τ))‖ ≤ 1 ∧ ‖ensembleCenter (z (v - (s + τ)))‖ ≤ 1 := fun v hv ↦
    ⟨norm_eq_one_of_ge_closeSL hτ hφ hz i (by linarith [hv.1]),
      norm_eq_one_of_ge_closeSL hτ hφ hz j (by linarith [hv.1]),
      norm_eq_one_of_ge_closeSL hτ hφ hz i (by linarith [hv.1]),
      norm_eq_one_of_ge_closeSL hτ hφ hz j (by linarith [hv.1]), norm_ensembleCenter_le_one hN _
        (fun k ↦ norm_eq_one_of_ge_closeSL hτ hφ hz k (by linarith [hv.1])),
      norm_ensembleCenter_le_one hN _
        (fun k ↦ norm_eq_one_of_ge_closeSL hτ hφ hz k (by linarith [hv.1]))⟩
  have hsub2 : ∀ a b : HS d, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a - b‖ ≤ 2 :=
    fun a b ha hb ↦ (norm_sub_le a b).trans (by linarith)
  have hbdd_lin : ∀ c : ℝ, 0 ≤ c → ∀ f : ℝ → ℝ, (∀ v ∈ Set.Ioo (t - u) t, f v ≤ 2) →
      BddAbove ((fun v ↦ c * ‖z v i - z (v - s) j‖ + f v) '' Set.Ioo (t - u) t) :=
    fun c hc f hf ↦ ⟨c * 2 + 2, by
      rintro _ ⟨v, hv, rfl⟩; obtain ⟨h1, h2, _⟩ := hunit v hv
      have := mul_le_mul_of_nonneg_left (hsub2 _ _ h1.le h2.le) hc; linarith [hf v hv]⟩
  have hbdd1 : BddAbove (g₁ '' Set.Ioo (t - u) t) := by
    simpa [g₁] using hbdd_lin 1 zero_le_one _ fun v hv ↦
      hsub2 _ _ (hunit v hv).2.2.2.2.1 (hunit v hv).2.2.2.2.2
  have hbdd2 : BddAbove (g₂ '' Set.Ioo (t - u) t) := by
    simpa [g₂] using hbdd_lin 1 zero_le_one _ fun v hv ↦
      hsub2 _ _ (hunit v hv).2.2.1.le (hunit v hv).2.2.2.1.le
  have hbdd3 : BddAbove (g₃ '' Set.Ioo (t - u) t) :=
    hbdd_lin 2 zero_le_two _ fun v hv ↦ hsub2 _ _ (hunit v hv).2.2.2.2.1 (hunit v hv).2.2.2.2.2
  have hbdd4 : BddAbove (g₄ '' Set.Ioo (t - u) t) :=
    hbdd_lin 2 zero_le_two _ fun v hv ↦ hsub2 _ _ (hunit v hv).2.2.1.le (hunit v hv).2.2.2.1.le
  set S₁ := sSup (g₁ '' Set.Ioo (t - u) t)
  set S₂ := sSup (g₂ '' Set.Ioo (t - u) t)
  set S₃ := sSup (g₃ '' Set.Ioo (t - u) t)
  set S₄ := sSup (g₄ '' Set.Ioo (t - u) t)
  set C := 2 * κ₀ * S₁ + (2 * κ₀ / (N : ℝ)) * S₂ + 2 * |κtilde| * S₃ +
    (2 * |κtilde| / (N : ℝ)) * S₄
  have hw'_bound : ∀ v ∈ Set.Ioo (t - u) t, ‖w' v‖ ≤ C := fun v hv ↦ by
    obtain ⟨hx, hy, _, hyτ, _, hyc⟩ := hunit v hv
    have hsub_eq : v - (s + τ) = v - s - τ := by ring
    rw [hsub_eq] at hyτ hyc
    refine (norm_closeSLRHS_diff_le hN hκ₀.le (z v) (z (v - τ)) (z (v - s)) (z (v - s - τ))
      i j hx hy hyτ hyc).trans ?_
    rw [← hsub_eq]
    have hle1 : g₁ v ≤ S₁ := le_csSup hbdd1 ⟨v, hv, rfl⟩
    have hle2 : g₂ v ≤ S₂ := le_csSup hbdd2 ⟨v, hv, rfl⟩
    have hle3 : g₃ v ≤ S₃ := le_csSup hbdd3 ⟨v, hv, rfl⟩
    have hle4 : g₄ v ≤ S₄ := le_csSup hbdd4 ⟨v, hv, rfl⟩
    dsimp only [C, g₁, g₂, g₃, g₄] at hle1 hle2 hle3 hle4 ⊢
    gcongr
  have hw_sub_norm : ‖w t - w (t - u)‖ ≤ u * C := by
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const_ae (by
      rw [Set.uIoc_of_le (by linarith : t - u ≤ t)]
      filter_upwards [ae_iff.mpr (by simp : volume {v : ℝ | ¬ v ≠ t} = 0)] with v hvt hv_ioc
      exact hw'_bound v ⟨hv_ioc.1, lt_of_le_of_ne hv_ioc.2 hvt⟩)
    rw [hftc, abs_of_pos (by linarith : 0 < t - (t - u))] at hint_le
    linarith
  have hre_self : (inner ℂ (w t) (w t)).re = ‖w t‖ ^ 2 :=
    (real_inner_hs_eq_re' (w t) (w t)).symm.trans (real_inner_self_eq_norm_sq (w t))
  rw [show t - (u + s) = t - u - s by ring]
  change |‖w t‖ ^ 2 - (inner ℂ (w (t - u)) (w t)).re| ≤ _
  rw [← hre_self, ← Complex.sub_re, ← inner_sub_left]
  exact ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_right hw_sub_norm (norm_nonneg _)))).trans_eq (by dsimp [C, w]; ring)

/-- Pointwise upper right Dini derivative bound on an active maximizing pair `(i, j)` realizing
`delayedEnsembleDiam hN z τ t > 0` for `2 * τ ≤ t`. -/
lemma closeSL_delayedPair_norm_deriv_le (κ₀ κtilde : ℝ) {d N : ℕ}
    (hN : 0 < N) (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 < τ) (hκ₀ : 0 < κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    {t : ℝ} (ht : 2 * τ ≤ t) (hDpos : 0 < delayedEnsembleDiam hN z τ t)
    (i j : Fin N) (hact : ‖z t i - z (t - τ) j‖ = delayedEnsembleDiam hN z τ t)
    (C_c R_t R_τ C_τ B₃ : ℝ)
    (hCc : ‖ensembleCenter (z (t - τ)) - ensembleCenter (z (t - 2 * τ))‖ ≤ C_c)
    (hRt : delayedEnsembleDiam hN z τ t ≤ R_t) (hRτ : delayedEnsembleDiam hN z τ (t - τ) ≤ R_τ)
    (hCτ : ‖z (t - τ) i - z (t - 2 * τ) j‖ ≤ C_τ)
    (hB₃ : -((inner ℂ (z t i - z (t - τ) j) (z (t - τ) i - z (t - 2 * τ) j)).re -
      delayedEnsembleDiam hN z τ t ^ 2) ≤ delayedEnsembleDiam hN z τ t * B₃) :
    Real.upperRightDini (fun r ↦ ‖z r i - z (r - τ) j‖) t ≤
      ((κ₀ * C_c - (κ₀ / 2) * delayedEnsembleDiam hN z τ t * (2 - R_t ^ 2 / 2 - R_τ ^ 2 / 2) +
        (κ₀ / (N : ℝ)) * B₃ + 2 * |κtilde| * (C_c + R_t) +
        (2 / (N : ℝ)) * |κtilde| * (R_t + C_τ) : ℝ) : EReal) := by
  obtain ⟨dval, hd_sq, hd_le⟩ :=
    closeSL_pair_diff_norm_sq_deriv_le_of_lt κ₀ κtilde φ τ hτ.le hκ₀.le hφ hz i j τ t hτ.le
      (by linarith)
  rw [show t - (τ + τ) = t - 2 * τ by ring, hact] at hd_le
  set D := delayedEnsembleDiam hN z τ t
  have hD_nn := hDpos.le
  rw [Real.upperRightDini_eq_of_hasDerivAt (hasDerivAt_delayedPairNorm_of_sq z i j hd_sq
    (hact ▸ hDpos)), EReal.coe_le_coe_iff, div_le_iff₀ (by linarith [hact ▸ hDpos]), hact]
  have hre1 : (inner ℂ (ensembleCenter (z (t - τ)) - ensembleCenter (z (t - 2 * τ)))
      (z t i - z (t - τ) j)).re ≤ C_c * D :=
    ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) _ _))).trans
      (by rw [hact]; exact mul_le_mul_of_nonneg_right hCc hD_nn)
  have hre_ci : 1 - R_t ^ 2 / 2 ≤ (inner ℂ (ensembleCenter (z (t - τ))) (z t i)).re := by
    have h1 := re_inner_ensembleCenter_ge hN (z (t - τ))
      (fun k ↦ norm_eq_one_of_ge_closeSL hτ.le hφ hz k (by linarith))
      (z t i) (norm_eq_one_of_ge_closeSL hτ.le hφ hz i (by linarith))
      D (fun k ↦ norm_sub_delayed_le_delayedEnsembleDiam hN z τ t i k)
    have hsq : D ^ 2 ≤ R_t ^ 2 := pow_le_pow_left₀ hD_nn hRt 2
    linarith
  have hre_cj : 1 - R_τ ^ 2 / 2 ≤ (inner ℂ (ensembleCenter (z (t - 2 * τ))) (z (t - τ) j)).re := by
    have hsub : t - τ - τ = t - 2 * τ := by ring
    have h1 := re_inner_ensembleCenter_ge hN (z (t - 2 * τ))
      (fun k ↦ norm_eq_one_of_ge_closeSL hτ.le hφ hz k (by linarith))
      (z (t - τ) j) (norm_eq_one_of_ge_closeSL hτ.le hφ hz j (by linarith))
      (delayedEnsembleDiam hN z τ (t - τ))
      (fun k ↦ by rw [← hsub]; exact norm_sub_delayed_le_delayedEnsembleDiam hN z τ (t - τ) j k)
    have hsq : delayedEnsembleDiam hN z τ (t - τ) ^ 2 ≤ R_τ ^ 2 :=
      pow_le_pow_left₀ (delayedEnsembleDiam_nonneg hN z τ (t - τ)) hRτ 2
    linarith
  have ht1 : 2 * κ₀ * (inner ℂ (ensembleCenter (z (t - τ)) - ensembleCenter (z (t - 2 * τ)))
      (z t i - z (t - τ) j)).re ≤ κ₀ * C_c * (2 * D) :=
    (mul_le_mul_of_nonneg_left hre1 (by positivity : 0 ≤ 2 * κ₀)).trans_eq (by ring)
  have ht2 : (κ₀ / 2) * D * (2 - R_t ^ 2 / 2 - R_τ ^ 2 / 2) * (2 * D) ≤
      κ₀ * D ^ 2 * ((inner ℂ (ensembleCenter (z (t - τ))) (z t i)).re +
        (inner ℂ (ensembleCenter (z (t - 2 * τ))) (z (t - τ) j)).re) :=
    (mul_le_mul_of_nonneg_left (add_le_add hre_ci hre_cj)
      (by positivity : 0 ≤ κ₀ * D ^ 2)).trans_eq' (by ring)
  have ht3 : -(2 * κ₀ / (N : ℝ)) *
      ((inner ℂ (z t i - z (t - τ) j) (z (t - τ) i - z (t - 2 * τ) j)).re - D ^ 2) ≤
      (κ₀ / (N : ℝ)) * B₃ * (2 * D) := by
    rw [neg_mul, ← mul_neg]
    refine (mul_le_mul_of_nonneg_left hB₃ (by positivity : 0 ≤ 2 * κ₀ / (N : ℝ))).trans_eq ?_
    ring
  have ht4 : 4 * |κtilde| * D * (‖ensembleCenter (z (t - τ)) - ensembleCenter (z (t - 2 * τ))‖ +
      D) ≤ 2 * |κtilde| * (C_c + R_t) * (2 * D) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hCc hRt)
      (by positivity : 0 ≤ 4 * |κtilde| * D)).trans_eq ?_
    ring
  have ht5 : (4 / (N : ℝ)) * |κtilde| * D * (D + ‖z (t - τ) i - z (t - 2 * τ) j‖) ≤
      (2 / (N : ℝ)) * |κtilde| * (R_t + C_τ) * (2 * D) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hRt hCτ)
      (by positivity : 0 ≤ (4 / (N : ℝ)) * |κtilde| * D)).trans_eq ?_
    ring
  linarith

private lemma upperRightDini_le_of_pos_closeSL {V R : ℝ → ℝ} {t : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici t))
    (hV_nonneg : ∀ s ≥ t, 0 ≤ V s)
    (hR_cont : ContinuousWithinAt R (Set.Ici t) t)
    (hR_zero : V t = 0 → 0 ≤ R t)
    (hpos : ∀ s ≥ t, 0 < V s → Real.upperRightDini V s ≤ ((R s : ℝ) : EReal)) :
    Real.upperRightDini V t ≤ ((R t : ℝ) : EReal) := by
  rcases (hV_nonneg t le_rfl).eq_or_lt with hVt_eq | hVt_pos
  · have hVt : V t = 0 := hVt_eq.symm
    have hRt : 0 ≤ R t := hR_zero hVt
    have hall : ∀ ε : ℝ, 0 < ε → Real.upperRightDini V t ≤ ((R t + ε : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hR_cont ε hε
      set δ₁ : ℝ := δ / 2
      have hδ₁_pos : 0 < δ₁ := half_pos hδ_pos
      set M : ℝ := R t + ε
      have hM_pos : 0 < M := by linarith
      have hRs_lt : ∀ s ∈ Set.Icc t (t + δ₁), R s < M := fun s hs ↦ by
        have hdist : dist s t < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          dsimp [δ₁] at hs; linarith [hs.2, hδ_pos]
        have hd := hδ hs.1 hdist
        rw [Real.dist_eq] at hd
        dsimp [M]; linarith [(abs_lt.mp hd).2]
      have hVu_le : ∀ u ∈ Set.Ioc t (t + δ₁), V u ≤ M * (u - t) := by
        intro u hu
        rcases le_or_gt (V u) 0 with hVu_le | hVu_pos
        · exact hVu_le.trans (mul_nonneg hM_pos.le (sub_nonneg.mpr hu.1.le))
        · have hZ_comp : IsCompact {s ∈ Set.Icc t u | V s = 0} :=
            isCompact_Icc.of_isClosed_subset
              ((hV_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
                isClosed_singleton) fun _ hs ↦ hs.1
          obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
            hZ_comp.exists_isMaxOn ⟨t, ⟨le_rfl, hu.1.le⟩, hVt⟩ continuousOn_id
          have hs₀_lt_u : s₀ < u :=
            lt_of_le_of_ne hs₀_mem.1.2 (by rintro rfl; linarith [hs₀_mem.2])
          have hVs_pos : ∀ s ∈ Set.Ioc s₀ u, 0 < V s := fun s hs ↦
            lt_of_le_of_ne (hV_nonneg s (hs₀_mem.1.1.trans hs.1.le)) fun h0 ↦
              hs.1.not_ge (hs₀_max ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, h0.symm⟩)
          let f : ℝ → ℝ := fun s ↦ V s - M * (s - s₀)
          have hf_cont_cc : ContinuousOn f (Set.Icc s₀ u) :=
            (hV_cont.mono fun s (hs : s ∈ Set.Icc s₀ u) ↦ hs₀_mem.1.1.trans hs.1).sub
              (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
          have hanti : StrictAntiOn f (Set.Ioc s₀ u) :=
            Real.strictAntiOn_of_upperRightDini_neg (convex_Ioc s₀ u)
              (hf_cont_cc.mono Set.Ioc_subset_Icc_self) fun s hs ⟨y, hy, hsy⟩ ↦ by
                have hsu : s < u := hsy.trans_le hy.2
                have hg_deriv : HasDerivWithinAt (fun r ↦ M * (r - s₀)) M (Set.Ici s) s := by
                  simpa using (((hasDerivAt_id s).sub_const s₀).const_mul M).hasDerivWithinAt
                rw [Real.upperRightDini_sub_of_hasDerivWithinAt hg_deriv]
                have hv := hpos s (hs₀_mem.1.1.trans hs.1.le) (hVs_pos s hs)
                have hRs := hRs_lt s ⟨hs₀_mem.1.1.trans hs.1.le, hsu.le.trans hu.2⟩
                induction hd : Real.upperRightDini V s using EReal.rec with
                | bot => simp
                | coe r =>
                  rw [hd, EReal.coe_le_coe_iff] at hv
                  rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
                  linarith
                | top =>
                  rw [hd] at hv
                  exact absurd hv (not_le_of_gt (EReal.coe_lt_top _))
          let seq : ℕ → ℝ := fun n ↦ s₀ + (u - s₀) / ((n : ℝ) + 2)
          have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo s₀ u := fun n ↦ by
            have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hdiv_pos : 0 < (u - s₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hs₀_lt_u) hn
            have hdiv_lt : (u - s₀) / ((n : ℝ) + 2) < u - s₀ :=
              div_lt_self (sub_pos.mpr hs₀_lt_u) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
          have htend_seq : Tendsto seq atTop (𝓝[Set.Icc s₀ u] s₀) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨by simpa [seq] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                  ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
                Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hseq_mem n)⟩
          have htend_f : Tendsto (f ∘ seq) atTop (𝓝 0) := by
            simpa [f, hs₀_mem.2] using
              (hf_cont_cc s₀ ⟨le_rfl, hs₀_lt_u.le⟩).tendsto.comp htend_seq
          have hfu_le : f u ≤ 0 := ge_of_tendsto htend_f (Eventually.of_forall fun n ↦
            (hanti ⟨(hseq_mem n).1, (hseq_mem n).2.le⟩ ⟨hs₀_lt_u, le_rfl⟩ (hseq_mem n).2).le)
          have h1 : V u ≤ M * (u - s₀) := by dsimp [f] at hfu_le; linarith
          exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hs₀_mem.1.1]) hM_pos.le)
      rw [Real.upperRightDini_eq_limsup_Ioi_zero]
      refine Filter.limsup_le_of_le
        (Filter.isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ))
          (Eventually.of_forall fun _ ↦ (bot_le : (⊥ : EReal) ≤ _))) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with h hh
      rw [EReal.coe_le_coe_iff, hVt, sub_zero, div_le_iff₀ hh.1]
      simpa using hVu_le (t + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩
    induction hx : Real.upperRightDini V t using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra! hgt
      have h := hall ((r - R t) / 2) (half_pos (sub_pos.mpr hgt))
      rw [hx, EReal.coe_le_coe_iff] at h
      linarith
    | top =>
      have h := hall 1 zero_lt_one
      rw [hx] at h
      exact absurd h (not_le_of_gt (EReal.coe_lt_top _))
  · exact hpos t le_rfl hVt_pos

private lemma closeSL_delayedEnsembleDiam_upperRightDini_le_of_pos (κ₀ κtilde : ℝ) {d N : ℕ}
    (hN : 0 < N) (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 < τ) (hκ₀ : 0 < κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    {t : ℝ} (ht : 2 * τ ≤ t) (hDpos : 0 < delayedEnsembleDiam hN z τ t) :
    Real.upperRightDini (delayedEnsembleDiam hN z τ) t ≤
      ((κ₀ * ‖ensembleCenter (z (t - τ)) - ensembleCenter (z (t - 2 * τ))‖ -
        (κ₀ / 2) * delayedEnsembleDiam hN z τ t * (2 - delayedEnsembleDiam hN z τ t ^ 2 / 2 -
            delayedEnsembleDiam hN z τ (t - τ) ^ 2 / 2) +
        (2 * κ₀ * τ / (N : ℝ)) * sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (t - 2 * τ) t) *
          (2 * κ₀ * (((N : ℝ) + 1) / (N : ℝ)) + 3 * |κtilde| * (((N : ℝ) + 1) / (N : ℝ))) +
        4 * |κtilde| * (((N : ℝ) + 1) / (N : ℝ)) *
          sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (t - 2 * τ) t) : ℝ) : EReal) := by
  have hsol := (isGlobalCloseSLLHSSol_iff κ₀ κtilde φ τ z).mp hz
  set p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  have hD_cont : ContinuousOn (delayedEnsembleDiam hN z τ) (Set.Icc (t - 2 * τ) t) :=
    (continuousOn_delayedEnsembleDiam hN hτ.le (continuousOn_pi.mpr hsol.2.1)).mono
      fun v hv ↦ by simp only [Set.mem_Ici]; linarith [hv.1]
  have hsup_eq := sSup_image_Ioo_eq_Icc (by linarith : t - 2 * τ < t) hD_cont
  have hbdd_cc := isCompact_Icc.bddAbove_image hD_cont
  set M₂ := sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (t - 2 * τ) t)
  have hle_M₂ : ∀ v ∈ Set.Icc (t - 2 * τ) t, delayedEnsembleDiam hN z τ v ≤ M₂ :=
    fun v hv ↦ by rw [hsup_eq]; exact le_csSup hbdd_cc ⟨v, hv, rfl⟩
  have hD_t_le := hle_M₂ t ⟨by linarith, le_rfl⟩
  have hD_tτ_le := hle_M₂ (t - τ) ⟨by linarith, by linarith⟩
  refine Real.upperRightDini_finset_sup'_le ⟨p₀, Finset.mem_univ p₀⟩
    (fun p _ ↦ continuousWithinAt_delayedPairNorm z τ hτ.le hsol.2.1 t (by linarith) p) ?_
  rintro ⟨i, j⟩ _ hact
  change ‖z t i - z (t - τ) j‖ = delayedEnsembleDiam hN z τ t at hact
  have hv_τ : ∀ v ∈ Set.Icc (t - τ) t, ‖z (v - τ) i - z (v - 2 * τ) j‖ ≤ M₂ := fun v hv ↦ by
    simpa [show v - τ - τ = v - 2 * τ by ring] using
      (norm_sub_delayed_le_delayedEnsembleDiam hN z τ (v - τ) i j).trans
        (hle_M₂ (v - τ) ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  set C_c := ‖ensembleCenter (z (t - τ)) - ensembleCenter (z (t - 2 * τ))‖
  set D := delayedEnsembleDiam hN z τ t
  have hc10 := closeSL_pair_diff_norm_sq_sub_re_inner_le κ₀ κtilde φ τ hτ.le hκ₀ hφ hz i j τ τ t
    hτ.le hτ (by linarith)
  rw [show t - (τ + τ) = t - 2 * τ by ring, hact] at hc10
  have hne_oo : (Set.Ioo (t - τ) t).Nonempty := ⟨t - τ / 2, by linarith, by linarith⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsup_bd : ∀ c : ℝ, 0 ≤ c → ∀ f g : ℝ → ℝ, (∀ v ∈ Set.Ioo (t - τ) t, f v ≤ M₂) →
      (∀ v ∈ Set.Ioo (t - τ) t, g v ≤ M₂) →
      sSup ((fun v ↦ c * f v + g v) '' Set.Ioo (t - τ) t) ≤ (c + 1) * M₂ :=
    fun c hc f g hf hg ↦ csSup_le (hne_oo.image _) (by
      rintro _ ⟨v, hv, rfl⟩
      have := mul_le_mul_of_nonneg_left (hf v hv) hc
      linarith [hg v hv])
  have hv_p : ∀ v ∈ Set.Ioo (t - τ) t, ‖z v i - z (v - τ) j‖ ≤ M₂ := fun v hv ↦
    (norm_sub_delayed_le_delayedEnsembleDiam hN z τ v i j).trans
      (hle_M₂ v ⟨by linarith [hv.1], hv.2.le⟩)
  have hv_c : ∀ v ∈ Set.Ioo (t - τ) t,
      ‖ensembleCenter (z (v - τ)) - ensembleCenter (z (v - (τ + τ)))‖ ≤ M₂ := fun v hv ↦ by
    simpa [show v - τ - τ = v - 2 * τ by ring, show v - (τ + τ) = v - 2 * τ by ring] using
      (norm_ensembleCenter_sub_le_delayedEnsembleDiam hN z τ (v - τ)).trans
        (hle_M₂ (v - τ) ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hv_τ' : ∀ v ∈ Set.Ioo (t - τ) t, ‖z (v - τ) i - z (v - (τ + τ)) j‖ ≤ M₂ := fun v hv ↦ by
    rw [show v - (τ + τ) = v - 2 * τ by ring]
    exact hv_τ v (Set.Ioo_subset_Icc_self hv)
  have hB₃ : -((inner ℂ (z t i - z (t - τ) j) (z (t - τ) i - z (t - 2 * τ) j)).re - D ^ 2) ≤
      D * (M₂ * (((N : ℝ) + 1) / (N : ℝ)) * (4 * κ₀ * τ + 6 * |κtilde| * τ)) := by
    rw [show (inner ℂ (z t i - z (t - τ) j) (z (t - τ) i - z (t - 2 * τ) j)).re =
      (inner ℂ (z (t - τ) i - z (t - 2 * τ) j) (z t i - z (t - τ) j)).re by
      rw [← inner_conj_symm (𝕜 := ℂ) (z (t - τ) i - z (t - 2 * τ) j) (z t i - z (t - τ) j),
        Complex.conj_re]]
    have hs1 : sSup ((fun v ↦ ‖z v i - z (v - τ) j‖ +
        ‖ensembleCenter (z (v - τ)) - ensembleCenter (z (v - (τ + τ)))‖) '' Set.Ioo (t - τ) t) ≤
        2 * M₂ := by
      simpa only [one_mul] using
        (hsup_bd 1 zero_le_one _ _ hv_p hv_c).trans_eq (by ring : ((1 : ℝ) + 1) * M₂ = 2 * M₂)
    have hs2 : sSup ((fun v ↦ ‖z v i - z (v - τ) j‖ +
        ‖z (v - τ) i - z (v - (τ + τ)) j‖) '' Set.Ioo (t - τ) t) ≤ 2 * M₂ := by
      simpa only [one_mul] using
        (hsup_bd 1 zero_le_one _ _ hv_p hv_τ').trans_eq (by ring : ((1 : ℝ) + 1) * M₂ = 2 * M₂)
    have hs3 := hsup_bd 2 zero_le_two _ _ hv_p hv_c
    have hs4 := hsup_bd 2 zero_le_two _ _ hv_p hv_τ'
    have habs : -((inner ℂ (z (t - τ) i - z (t - 2 * τ) j) (z t i - z (t - τ) j)).re - D ^ 2) ≤
        |D ^ 2 - (inner ℂ (z (t - τ) i - z (t - 2 * τ) j) (z t i - z (t - τ) j)).re| := by
      rw [abs_sub_comm]
      exact neg_le_abs _
    refine (habs.trans hc10).trans ?_
    have hmul : 2 * τ * κ₀ * sSup ((fun v ↦ ‖z v i - z (v - τ) j‖ +
          ‖ensembleCenter (z (v - τ)) - ensembleCenter (z (v - (τ + τ)))‖) '' Set.Ioo (t - τ) t) *
          D +
        (2 * τ * κ₀ / (N : ℝ)) * sSup ((fun v ↦ ‖z v i - z (v - τ) j‖ +
          ‖z (v - τ) i - z (v - (τ + τ)) j‖) '' Set.Ioo (t - τ) t) * D +
        2 * τ * |κtilde| * sSup ((fun v ↦ 2 * ‖z v i - z (v - τ) j‖ +
          ‖ensembleCenter (z (v - τ)) - ensembleCenter (z (v - (τ + τ)))‖) '' Set.Ioo (t - τ) t) *
          D +
        (2 * τ * |κtilde| / (N : ℝ)) * sSup ((fun v ↦ 2 * ‖z v i - z (v - τ) j‖ +
          ‖z (v - τ) i - z (v - (τ + τ)) j‖) '' Set.Ioo (t - τ) t) * D ≤
        2 * τ * κ₀ * (2 * M₂) * D + (2 * τ * κ₀ / (N : ℝ)) * (2 * M₂) * D +
          2 * τ * |κtilde| * ((2 + 1) * M₂) * D +
          (2 * τ * |κtilde| / (N : ℝ)) * ((2 + 1) * M₂) * D := by
      gcongr
    exact hmul.trans_eq (by field_simp [hNne]; ring)
  have hD_le : D ≤ M₂ := hD_t_le
  have hc_le : C_c ≤ M₂ := by
    simpa [C_c, show t - τ - τ = t - 2 * τ by ring] using
      (norm_ensembleCenter_sub_le_delayedEnsembleDiam hN z τ (t - τ)).trans hD_tτ_le
  have hbase := closeSL_delayedPair_norm_deriv_le κ₀ κtilde hN φ τ hτ hκ₀ hφ hz ht hDpos i j
    hact C_c D (delayedEnsembleDiam hN z τ (t - τ)) M₂
    (M₂ * (((N : ℝ) + 1) / (N : ℝ)) * (4 * κ₀ * τ + 6 * |κtilde| * τ))
    le_rfl le_rfl le_rfl (hv_τ t ⟨by linarith, le_rfl⟩) hB₃
  have h1 : 2 * |κtilde| * (C_c + D) + (2 / (N : ℝ)) * |κtilde| * (D + M₂) ≤
      4 * |κtilde| * (((N : ℝ) + 1) / (N : ℝ)) * M₂ :=
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hc_le hD_le) (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add hD_le le_rfl) (by positivity))).trans_eq
      (by field_simp [hNne]; ring)
  have h2 : (κ₀ / (N : ℝ)) * (M₂ * (((N : ℝ) + 1) / (N : ℝ)) * (4 * κ₀ * τ + 6 * |κtilde| * τ)) =
      (2 * κ₀ * τ / (N : ℝ)) * M₂ *
        (2 * κ₀ * (((N : ℝ) + 1) / (N : ℝ)) + 3 * |κtilde| * (((N : ℝ) + 1) / (N : ℝ))) := by
    field_simp [hNne]
    ring
  exact hbase.trans (EReal.coe_le_coe_iff.mpr (by linarith))

/-- Upper right Dini derivative bound for the delayed ensemble diameter `delayedEnsembleDiam hN z τ`
along a global solution to the close-to-Stuart–Landau delayed LHS system for all `2 * τ ≤ t`. -/
theorem closeSL_delayedEnsembleDiam_upperRightDini_le (κ₀ κtilde : ℝ) {d N : ℕ}
    (hN : 0 < N) (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 < τ) (hκ₀ : 0 < κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    {t : ℝ} (ht : 2 * τ ≤ t) :
    Real.upperRightDini (delayedEnsembleDiam hN z τ) t ≤
      ((κ₀ * ‖ensembleCenter (z (t - τ)) - ensembleCenter (z (t - 2 * τ))‖ -
        (κ₀ / 2) * delayedEnsembleDiam hN z τ t * (2 - delayedEnsembleDiam hN z τ t ^ 2 / 2 -
            delayedEnsembleDiam hN z τ (t - τ) ^ 2 / 2) +
        (2 * κ₀ * τ / (N : ℝ)) * sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (t - 2 * τ) t) *
          (2 * κ₀ * (((N : ℝ) + 1) / (N : ℝ)) + 3 * |κtilde| * (((N : ℝ) + 1) / (N : ℝ))) +
        4 * |κtilde| * (((N : ℝ) + 1) / (N : ℝ)) *
          sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (t - 2 * τ) t) : ℝ) : EReal) := by
  have hsol := (isGlobalCloseSLLHSSol_iff κ₀ κtilde φ τ z).mp hz
  have hz_cont : ContinuousOn z (Set.Ici (-τ)) := continuousOn_pi.mpr hsol.2.1
  have hD_cont0 : ContinuousOn (delayedEnsembleDiam hN z τ) (Set.Ici 0) :=
    continuousOn_delayedEnsembleDiam hN hτ.le hz_cont
  have hD_cont_t : ContinuousOn (delayedEnsembleDiam hN z τ) (Set.Ici t) :=
    hD_cont0.mono fun s (hs : t ≤ s) ↦ show 0 ≤ s by linarith
  have hD_shift_cont : ContinuousOn (fun s ↦ delayedEnsembleDiam hN z τ (s - τ)) (Set.Ici t) :=
    hD_cont0.comp (continuous_sub_right τ).continuousOn
      fun s (hs : t ≤ s) ↦ show 0 ≤ s - τ by linarith
  have hcenter_cont : ContinuousOn (fun u ↦ ensembleCenter (z u)) (Set.Ici (-τ)) := by
    have hfn : (fun u ↦ ensembleCenter (z u)) =
        fun u ↦ (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin N, z u k :=
      funext fun u ↦ ensembleCenter_def (z u)
    rw [hfn]
    exact (continuousOn_const (c := (((N : ℝ)⁻¹ : ℝ) : ℂ))).smul
      (continuousOn_finset_sum' Finset.univ (fun k u ↦ z u k) (Set.Ici (-τ)) fun k _ ↦ hsol.2.1 k)
  have hCc1_cont : ContinuousOn (fun s ↦ ensembleCenter (z (s - τ))) (Set.Ici t) :=
    hcenter_cont.comp (continuous_sub_right τ).continuousOn
      fun s (hs : s ∈ Set.Ici t) ↦ show -τ ≤ s - τ by
        have hts : t ≤ s := hs
        linarith
  have hCc2_cont : ContinuousOn (fun s ↦ ensembleCenter (z (s - 2 * τ))) (Set.Ici t) :=
    hcenter_cont.comp (continuous_sub_right (2 * τ)).continuousOn
      fun s (hs : s ∈ Set.Ici t) ↦ show -τ ≤ s - 2 * τ by
        have hts : t ≤ s := hs
        linarith
  have hCc_cont : ContinuousOn
      (fun s ↦ ‖ensembleCenter (z (s - τ)) - ensembleCenter (z (s - 2 * τ))‖) (Set.Ici t) :=
    (hCc1_cont.sub hCc2_cont).norm
  let v : ℝ → ℝ := fun u ↦ delayedEnsembleDiam hN z τ (u + 2 * τ)
  have hv_cont : ContinuousOn v (Set.Ici (-(2 * τ))) :=
    hD_cont0.comp (continuous_id.add continuous_const).continuousOn
      fun u (hu : u ∈ Set.Ici (-(2 * τ))) ↦ show 0 ≤ u + 2 * τ by
        have hu' : -(2 * τ) ≤ u := hu
        linarith
  have hwin_cont : ContinuousOn (fun s ↦ ODE.delayWindowSup v (2 * τ) (s - 2 * τ)) (Set.Ici t) :=
    (ODE.continuousOn_delayWindowSup (by positivity : 0 ≤ 2 * τ) hv_cont).comp
      (continuous_sub_right (2 * τ)).continuousOn
      fun s (hs : s ∈ Set.Ici t) ↦ show 0 ≤ s - 2 * τ by
        have hts : t ≤ s := hs
        linarith
  have hsup_eq_win : ∀ s ≥ t,
      sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (s - 2 * τ) s) =
        ODE.delayWindowSup v (2 * τ) (s - 2 * τ) := fun s hs ↦ by
    have hs_cont : ContinuousOn (delayedEnsembleDiam hN z τ) (Set.Icc (s - 2 * τ) s) :=
      hD_cont0.mono fun u hu ↦ show 0 ≤ u by linarith [hu.1]
    rw [sSup_image_Ioo_eq_Icc (by linarith : s - 2 * τ < s) hs_cont,
      ODE.delayWindowSup_eq_sSup_Icc]
    congr 1
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u - 2 * τ, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by dsimp [v]; ring_nf⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u + 2 * τ, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩
  have hM₂_cont : ContinuousOn
      (fun s ↦ sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (s - 2 * τ) s)) (Set.Ici t) :=
    hwin_cont.congr fun s hs ↦ hsup_eq_win s hs
  have hR_cont : ContinuousOn
      (fun s ↦ κ₀ * ‖ensembleCenter (z (s - τ)) - ensembleCenter (z (s - 2 * τ))‖ -
        (κ₀ / 2) * delayedEnsembleDiam hN z τ s * (2 - delayedEnsembleDiam hN z τ s ^ 2 / 2 -
            delayedEnsembleDiam hN z τ (s - τ) ^ 2 / 2) +
        (2 * κ₀ * τ / (N : ℝ)) * sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (s - 2 * τ) s) *
          (2 * κ₀ * (((N : ℝ) + 1) / (N : ℝ)) + 3 * |κtilde| * (((N : ℝ) + 1) / (N : ℝ))) +
        4 * |κtilde| * (((N : ℝ) + 1) / (N : ℝ)) *
          sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (s - 2 * τ) s)) (Set.Ici t) :=
    (((continuousOn_const.mul hCc_cont).sub
        ((continuousOn_const.mul hD_cont_t).mul
          ((continuousOn_const.sub ((hD_cont_t.pow 2).div_const 2)).sub
            ((hD_shift_cont.pow 2).div_const 2)))).add
      ((continuousOn_const.mul hM₂_cont).mul continuousOn_const)).add
      (continuousOn_const.mul hM₂_cont)
  refine upperRightDini_le_of_pos_closeSL hD_cont_t
    (fun s _ ↦ delayedEnsembleDiam_nonneg hN z τ s) (hR_cont t self_mem_Ici) (fun h0 ↦ ?_)
    (fun s hs hpos ↦ closeSL_delayedEnsembleDiam_upperRightDini_le_of_pos κ₀ κtilde hN φ τ hτ hκ₀
      hφ hz (ht.trans hs) hpos)
  have ht_cont : ContinuousOn (delayedEnsembleDiam hN z τ) (Set.Icc (t - 2 * τ) t) :=
    hD_cont0.mono fun u hu ↦ show 0 ≤ u by linarith [hu.1]
  have hM₂_nn : 0 ≤ sSup (delayedEnsembleDiam hN z τ '' Set.Ioo (t - 2 * τ) t) := by
    rw [sSup_image_Ioo_eq_Icc (by linarith : t - 2 * τ < t) ht_cont]
    exact (delayedEnsembleDiam_nonneg hN z τ t).trans
      (le_csSup (isCompact_Icc.bddAbove_image ht_cont) ⟨t, ⟨by linarith, le_rfl⟩, rfl⟩)
  rw [h0, mul_zero, zero_mul, sub_zero]
  positivity

/-- Uniform norm bound on the close-to-Stuart–Landau vector field `closeSLRHS` on unit-sphere
ensembles in terms of `slDelayConst`. -/
lemma norm_closeSLRHS_le {κ₀ κ₁ : ℝ} {d N : ℕ}
    (hκ₀ : 0 ≤ κ₀) (z zτ : Ensemble d N) (i : Fin N)
    (hz : ∀ k : Fin N, ‖z k‖ = 1) (hzτ : ∀ k : Fin N, ‖zτ k‖ = 1) :
    ‖closeSLRHS κ₀ (κ₀ / 2 + κ₁) z zτ i‖ ≤ slDelayConst κ₀ κ₁ N := by
  have hN : 0 < N := i.pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcard : ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_pred hN]
  have hnorm_smul : ∀ (a : ℝ) (vec : HS d), ‖(a : ℂ) • vec‖ = |a| * ‖vec‖ :=
    fun a vec ↦ by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hsum_bound : ∀ f : Fin N → HS d, (∀ k ∈ Finset.univ.erase i, ‖f k‖ ≤ 2) →
      ‖∑ k ∈ Finset.univ.erase i, f k‖ ≤ 2 * ((N : ℝ) - 1) := fun f hf ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum hf).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]))
  have hcomb : ∀ (c : ℝ) (u v : HS d), ‖u‖ ≤ 2 * ((N : ℝ) - 1) → ‖v‖ ≤ 2 * ((N : ℝ) - 1) →
      ‖((κ₀ / (N : ℝ) : ℝ) : ℂ) • u + ((c / (N : ℝ) : ℝ) : ℂ) • v‖ ≤
        2 * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |c|) := fun c u v hu hv ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [hnorm_smul, hnorm_smul, abs_of_nonneg (div_nonneg hκ₀ hNpos.le), abs_div, Nat.abs_cast]
    have hmul : (κ₀ / (N : ℝ)) * ‖u‖ + (|c| / (N : ℝ)) * ‖v‖ ≤
        (κ₀ / (N : ℝ)) * (2 * ((N : ℝ) - 1)) + (|c| / (N : ℝ)) * (2 * ((N : ℝ) - 1)) := by
      gcongr
    exact hmul.trans_eq (by ring)
  have hsum_skew :
      ‖∑ k ∈ Finset.univ.erase i, (inner ℂ (z i) (zτ k) - inner ℂ (zτ k) (z i)) • z i‖ ≤
        2 * ((N : ℝ) - 1) := hsum_bound _ fun k _ ↦ by
    rw [norm_smul, hz i, mul_one]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _)
      (norm_inner_le_norm (𝕜 := ℂ) _ _)).trans (by rw [hz i, hzτ k]; norm_num))
  have hbound_tilde : ‖closeSLRHS κ₀ (κ₀ / 2 + κ₁) z zτ i‖ ≤
        2 * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |κ₀ / 2 + κ₁|) := by
    rw [closeSLRHS_apply]
    refine hcomb (κ₀ / 2 + κ₁) _ _ (hsum_bound _ fun k _ ↦ ?_) hsum_skew
    have hinner1 : inner ℂ (z i) (z i) = 1 := by rw [inner_self_eq_norm_sq_to_K, hz i]; norm_num
    rw [hinner1, one_smul]
    have hre : |(inner ℂ (zτ k) (z i)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans (by rw [hzτ k, hz i, mul_one]))
    exact (norm_sub_le _ _).trans (by rw [hzτ k, hnorm_smul, hz i]; linarith)
  have hbound_k1 :
      ‖closeSLRHS κ₀ (κ₀ / 2 + κ₁) z zτ i‖ ≤ 2 * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |κ₁|) := by
    rw [← lhsRHS_complete_eq_closeSLRHS, lhsRHS_apply, map_zero, LinearMap.zero_apply, zero_add]
    simp only [Complex.ofReal_one, one_smul]
    refine hcomb κ₁ _ _ (hsum_bound _ fun k _ ↦ (norm_sub_le _ _).trans (by
      have h1 := norm_inner_le_norm (𝕜 := ℂ) (z i) (z i)
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (zτ k) (z i)
      rw [hz i, mul_one] at h1
      rw [hzτ k, hz i, mul_one] at h2
      rw [norm_smul, norm_smul, hzτ k, hz i, mul_one, mul_one]
      linarith)) hsum_skew
  have hfac_nn : 0 ≤ 2 * (((N : ℝ) - 1) / (N : ℝ)) := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    positivity
  rw [slDelayConst_def, mul_min_of_nonneg _ _ hfac_nn]
  exact le_min hbound_k1 hbound_tilde

/-- Lipschitz increment bound `‖z b i - z a i‖ ≤ slDelayConst κ₀ κ₁ N * (b - a)` on `[0, ∞)` along
a global close-to-Stuart–Landau LHS solution. -/
lemma norm_sub_le_slDelayConst_mul {κ₀ κ₁ : ℝ} {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ (κ₀ / 2 + κ₁) φ τ z)
    (i : Fin N) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖z b i - z a i‖ ≤ slDelayConst κ₀ κ₁ N * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hsol := (isGlobalCloseSLLHSSol_iff κ₀ (κ₀ / 2 + κ₁) φ τ z).mp hz
  have hz_cont := continuousOn_pi.mpr hsol.2.1
  have hftc : ∫ s in a..b, closeSLRHS κ₀ (κ₀ / 2 + κ₁) (z s) (z (s - τ)) i = z b i - z a i :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      ((hsol.2.1 i).mono fun s hs ↦ by simp only [Set.mem_Ici]; linarith [hs.1])
      (fun s ⟨hs1, _⟩ ↦ (hsol.2.2 i s (Set.mem_Ioi.mpr (by linarith))).hasDerivWithinAt)
      (((continuousOn_closeSLRHS_comp κ₀ (κ₀ / 2 + κ₁)
        (hz_cont.mono fun s (hs : s ∈ Set.Icc a b) ↦ by simp only [Set.mem_Ici]; linarith [hs.1])
        (hz_cont.comp (continuous_sub_right τ).continuousOn
          fun s (hs : s ∈ Set.Icc a b) ↦ by simp only [Set.mem_Ici]; linarith [hs.1]) i).mono
        (by rw [Set.uIcc_of_le hab])).intervalIntegrable)
  have hle : ‖∫ s in a..b, closeSLRHS κ₀ (κ₀ / 2 + κ₁) (z s) (z (s - τ)) i‖ ≤
      slDelayConst κ₀ κ₁ N * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [Set.uIoc_of_le hab] at hs
      exact norm_closeSLRHS_le hκ₀ (z s) (z (s - τ)) i
        (fun k ↦ norm_eq_one_of_ge_closeSL hτ hφ hz k (by linarith [hs.1]))
        (fun k ↦ norm_eq_one_of_ge_closeSL hτ hφ hz k (by linarith [hs.1]))
  rw [hftc, abs_of_pos (sub_pos.mpr hlt)] at hle
  exact hle

/-- Delay-increment bound `‖z t i - z (t - τ) i‖ ≤ slDelayConst κ₀ κ₁ N * τ` along a global
solution to the close-to-Stuart–Landau delayed LHS system with `κ̃ = κ₀ / 2 + κ₁` for all
`τ ≤ t`. -/
theorem closeSL_norm_sub_delayed_le (κ₀ κ₁ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ (κ₀ / 2 + κ₁) φ τ z)
    (i : Fin N) (t : ℝ) (ht : τ ≤ t) : ‖z t i - z (t - τ) i‖ ≤ slDelayConst κ₀ κ₁ N * τ := by
  have h := norm_sub_le_slDelayConst_mul φ τ hτ hκ₀ hφ hz i (t - τ) t (by linarith) (by linarith)
  rwa [sub_sub_cancel] at h

/-- Delay-increment bound along a global close-to-Stuart–Landau LHS solution parametrized directly
by `(κ₀, κtilde)` for all `τ ≤ t`. -/
theorem closeSL_norm_sub_delayed_le_of_tilde (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ) (hκ₀ : 0 ≤ κ₀)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    (i : Fin N) (t : ℝ) (ht : τ ≤ t) :
    ‖z t i - z (t - τ) i‖ ≤ slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ := by
  have hz' : IsGlobalCloseSLLHSSol κ₀ (κ₀ / 2 + (κtilde - κ₀ / 2)) φ τ z := by
    rw [show κ₀ / 2 + (κtilde - κ₀ / 2) = κtilde by ring]; exact hz
  exact closeSL_norm_sub_delayed_le κ₀ (κtilde - κ₀ / 2) φ τ hτ hκ₀ hφ hz' i t ht

end Papers.arxiv_2101_03451

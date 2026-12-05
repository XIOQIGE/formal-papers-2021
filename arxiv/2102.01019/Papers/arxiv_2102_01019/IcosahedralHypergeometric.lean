module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Leonardo Solanilla, Erick S. Barreto, and
Viviana Morales, "A Brief Account of Klein's Icosahedral Extensions", arXiv:2102.01019 (v1),
https://arxiv.org/abs/2102.01019. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2102_01019.HypergeometricSolution

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Icosahedral Hypergeometric Inversion and Boundary Errata

This module completes Section 2 of Leonardo Solanilla, Erick S. Barreto, and Viviana Morales,
*"A Brief Account of Klein's Icosahedral Extensions"*, `arXiv:2102.01019v1`
(`https://arxiv.org/abs/2102.01019`), proving:

* The Wronskian identity `icosahedralHypergeom_wronskian` on the open unit disk `‖w‖ < 1` and
  linear independence `icosahedralKummerZ_icosahedralKummerW_linearIndependent` of Kummer's
  solutions `icosahedralKummerZ` and `icosahedralKummerW` for `1 < ‖J‖`.
* Nonvanishing of the denominator hypergeometric function
  `ordinaryHypergeometric_icosahedral_denom_ne_zero` on `‖w‖ < 1` via Vidunas's pullback and
  analytic continuation.
* The main Section 2 inversion theorem `icosahedralQ_icosahedralHypergeomY`:
  `icosahedralQ (icosahedralHypergeomY J) = J` for all `J : ℂ` with `1 < ‖J‖`.
* Refutations of two Table 1 boundary claims (`erratum_table1_infinity_tendsto` and
  `erratum_table1_schwarzRatio_one_ne`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2102_01019

open Complex Filter Topology

private lemma add_nat_ne_zero_of_re_pos {c : ℂ} (hc : 0 < c.re) (n : ℕ) : c + n ≠ 0 := by
  intro h0; have hre := congrArg Complex.re h0; simp at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  left; have hre : w.re ≤ ‖w‖ := Complex.re_le_norm w
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma cpow_pow_nat {z a : ℂ} (hz : z ≠ 0) (n : ℕ) : (z ^ a) ^ n = z ^ (a * n) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma kummerZ_eq (J : ℂ) :
    icosahedralKummerZ J =
      J ^ (-(11 : ℂ) / 60) *
        ordinaryHypergeometric ((11 : ℂ) / 60) ((31 : ℂ) / 60) ((6 : ℂ) / 5) J⁻¹ := rfl

private lemma kummerW_eq (J : ℂ) :
    icosahedralKummerW J =
      J ^ ((1 : ℂ) / 60) *
        ordinaryHypergeometric (-(1 : ℂ) / 60) ((19 : ℂ) / 60) ((4 : ℂ) / 5) J⁻¹ := rfl

private lemma schwarzRatio_eq (J : ℂ) :
    schwarzRatio J =
      ordinaryHypergeometric ((11 : ℂ) / 60) ((31 : ℂ) / 60) ((6 : ℂ) / 5) J⁻¹ /
        (J ^ ((1 : ℂ) / 5) *
          ordinaryHypergeometric (-(1 : ℂ) / 60) ((19 : ℂ) / 60) ((4 : ℂ) / 5) J⁻¹) := rfl

private lemma vidunasQ_eq (x : ℂ) :
    vidunasQ x = 1 - 228 * x + 494 * x ^ 2 + 228 * x ^ 3 + x ^ 4 := rfl

private lemma vidunasR_eq (x : ℂ) :
    vidunasR x = 1 + 11 * x - x ^ 2 := rfl

private lemma vidunasPhi1_eq (x : ℂ) :
    vidunasPhi1 x = 1728 * x * (x ^ 2 - 11 * x - 1) ^ 5 / vidunasQ x ^ 3 := rfl

/-! ### 1. Wronskian Identity and Linear Independence of Kummer Solutions -/

/-- Wronskian identity on the open unit disk `‖w‖ < 1` for the two icosahedral hypergeometric
functions $A(w) = {}_2F_1(11/60, 31/60; 6/5; w)$ and
$B(w) = {}_2F_1(-1/60, 19/60; 4/5; w)$. -/
theorem icosahedralHypergeom_wronskian {w : ℂ} (hw : ‖w‖ < 1) :
    w * (ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5) w *
        deriv (ordinaryHypergeometric (-(1 : ℂ) / 60) (19 / 60) (4 / 5)) w -
      deriv (ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5)) w *
        ordinaryHypergeometric (-(1 : ℂ) / 60) (19 / 60) (4 / 5) w) -
    (1 / 5 : ℂ) * ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5) w *
      ordinaryHypergeometric (-(1 : ℂ) / 60) (19 / 60) (4 / 5) w =
    -(1 / 5 : ℂ) * (1 - w) ^ (-(1 : ℂ) / 2) := by
  let A : ℂ → ℂ := ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5)
  let B : ℂ → ℂ := ordinaryHypergeometric (-(1 : ℂ) / 60) (19 / 60) (4 / 5)
  let W : ℂ → ℂ := fun z ↦
    z * (A z * deriv B z - deriv A z * B z) - (1 / 5 : ℂ) * A z * B z
  let h : ℂ → ℂ := fun z ↦ (1 - z) ^ ((1 : ℂ) / 2) * W z
  have hcA : ∀ n : ℕ, ((6 : ℂ) / 5) + n ≠ 0 := add_nat_ne_zero_of_re_pos (by norm_num)
  have hcB : ∀ n : ℕ, ((4 : ℂ) / 5) + n ≠ 0 := add_nat_ne_zero_of_re_pos (by norm_num)
  have hh_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt h 0 z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane hz1
    have h1z : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hA1 := (hasDerivAt_ordinaryHypergeometric (a := (11 : ℂ) / 60) (b := 31 / 60)
      hcA hz1).differentiableAt.hasDerivAt
    have hB1 := (hasDerivAt_ordinaryHypergeometric (a := -(1 : ℂ) / 60) (b := 19 / 60)
      hcB hz1).differentiableAt.hasDerivAt
    have hA2 := (hasDerivAt_deriv_ordinaryHypergeometric (a := (11 : ℂ) / 60) (b := 31 / 60)
      hcA hz1).differentiableAt.hasDerivAt
    have hB2 := (hasDerivAt_deriv_ordinaryHypergeometric (a := -(1 : ℂ) / 60) (b := 19 / 60)
      hcB hz1).differentiableAt.hasDerivAt
    have hW : HasDerivAt W
        ((4 / 5 : ℂ) * A z * deriv B z - (6 / 5 : ℂ) * deriv A z * B z +
          z * (A z * deriv (deriv B) z - deriv (deriv A) z * B z)) z := by
      have h1 := (hasDerivAt_id z).mul ((hA1.mul hB2).sub (hA2.mul hB1))
      have h2 := (hA1.const_mul (1 / 5 : ℂ)).mul hB1
      refine (h1.sub h2).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring
    have hpow : HasDerivAt (fun t : ℂ ↦ (1 - t) ^ ((1 : ℂ) / 2))
        (-(1 / 2 : ℂ) * (1 - z) ^ (-(1 : ℂ) / 2)) z := by
      have hsub : HasDerivAt (fun t : ℂ ↦ (1 : ℂ) - t) (-1) z :=
        ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
      refine (hsub.cpow_const (c := (1 : ℂ) / 2) hslit).congr_deriv ?_
      rw [show ((1 : ℂ) / 2) - 1 = -(1 : ℂ) / 2 by ring]; ring
    refine (hpow.mul hW).congr_deriv ?_
    have hsplit : (1 - z) ^ ((1 : ℂ) / 2) = (1 - z) * (1 - z) ^ (-(1 : ℂ) / 2) := by
      conv_lhs =>
        rw [show ((1 : ℂ) / 2) = 1 + (-(1 : ℂ) / 2) by ring,
          Complex.cpow_add _ _ h1z, Complex.cpow_one]
    have hodeA := ordinaryHypergeometric_ode (a := (11 : ℂ) / 60) (b := 31 / 60) hcA hz1
    have hodeB := ordinaryHypergeometric_ode (a := -(1 : ℂ) / 60) (b := 19 / 60) hcB hz1
    rw [hsplit]; dsimp only [W, A, B] at hodeA hodeB ⊢
    linear_combination (1 - z) ^ (-(1 : ℂ) / 2) * (A z * hodeB - B z * hodeA)
  have hh_const : h w = h 0 := by
    refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball (0 : ℂ) 1)
      (fun z hz ↦ (hh_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ ?_) (mem_ball_zero_iff.mpr hw) (Metric.mem_ball_self zero_lt_one)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, (hh_deriv z hz).hasFDerivAt.fderiv]
    simp
  have hh0 : h 0 = -(1 / 5 : ℂ) := by simp [h, W, A, B]
  have h1w : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw)
  calc W w = ((1 - w) ^ (-(1 : ℂ) / 2) * (1 - w) ^ ((1 : ℂ) / 2)) * W w := by
        rw [← Complex.cpow_add _ _ h1w, show -(1 : ℂ) / 2 + 1 / 2 = 0 by ring,
          Complex.cpow_zero, one_mul]
    _ = (1 - w) ^ (-(1 : ℂ) / 2) * h w := by dsimp only [h]; ring
    _ = -(1 / 5 : ℂ) * (1 - w) ^ (-(1 : ℂ) / 2) := by rw [hh_const, hh0]; ring

/-- Linear independence of the two Kummer solutions `icosahedralKummerZ` and `icosahedralKummerW`
on the slit exterior domain `{J : ℂ | 1 < ‖J‖} ∩ Complex.slitPlane`. -/
theorem icosahedralKummerZ_icosahedralKummerW_linearIndependent :
    ∀ (c₁ c₂ : ℂ),
      (∀ J : ℂ, 1 < ‖J‖ → J ∈ Complex.slitPlane →
        c₁ * icosahedralKummerZ J + c₂ * icosahedralKummerW J = 0) →
      c₁ = 0 ∧ c₂ = 0 := by
  intro c₁ c₂ hlin
  let A : ℂ → ℂ := ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5)
  let B : ℂ → ℂ := ordinaryHypergeometric (-(1 : ℂ) / 60) (19 / 60) (4 / 5)
  have hcA : ∀ n : ℕ, ((6 : ℂ) / 5) + n ≠ 0 := add_nat_ne_zero_of_re_pos (by norm_num)
  have hcB : ∀ n : ℕ, ((4 : ℂ) / 5) + n ≠ 0 := add_nat_ne_zero_of_re_pos (by norm_num)
  have h2_norm : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
  have h2_slit : (2 : ℂ) ∈ Complex.slitPlane := by left; norm_num
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2inv_lt : ‖(2 : ℂ)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h2_norm
  have hZ_deriv : HasDerivAt icosahedralKummerZ
      ((-(11 : ℂ) / 60) * (2 : ℂ) ^ (-(11 : ℂ) / 60 - 1) * A (2 : ℂ)⁻¹ +
        (2 : ℂ) ^ (-(11 : ℂ) / 60) * (deriv A (2 : ℂ)⁻¹ * -((2 : ℂ) ^ 2)⁻¹)) 2 :=
    ((Complex.hasStrictDerivAt_cpow_const (c := -(11 : ℂ) / 60) h2_slit).hasDerivAt).mul
      ((hasDerivAt_ordinaryHypergeometric (a := (11 : ℂ) / 60) (b := 31 / 60)
        hcA h2inv_lt).differentiableAt.hasDerivAt.comp (2 : ℂ) (hasDerivAt_inv h2_ne))
  have hW_deriv : HasDerivAt icosahedralKummerW
      (((1 : ℂ) / 60) * (2 : ℂ) ^ ((1 : ℂ) / 60 - 1) * B (2 : ℂ)⁻¹ +
        (2 : ℂ) ^ ((1 : ℂ) / 60) * (deriv B (2 : ℂ)⁻¹ * -((2 : ℂ) ^ 2)⁻¹)) 2 :=
    ((Complex.hasStrictDerivAt_cpow_const (c := (1 : ℂ) / 60) h2_slit).hasDerivAt).mul
      ((hasDerivAt_ordinaryHypergeometric (a := -(1 : ℂ) / 60) (b := 19 / 60)
        hcB h2inv_lt).differentiableAt.hasDerivAt.comp (2 : ℂ) (hasDerivAt_inv h2_ne))
  have hval0 : c₁ * icosahedralKummerZ 2 + c₂ * icosahedralKummerW 2 = 0 := hlin 2 h2_norm h2_slit
  have hU_nhds : {J : ℂ | 1 < ‖J‖} ∩ Complex.slitPlane ∈ 𝓝 (2 : ℂ) :=
    ((isOpen_lt continuous_const continuous_norm).inter Complex.isOpen_slitPlane).mem_nhds
      ⟨h2_norm, h2_slit⟩
  have hcomb_ev : (fun J ↦ c₁ * icosahedralKummerZ J + c₂ * icosahedralKummerW J) =ᶠ[𝓝 2] 0 := by
    filter_upwards [hU_nhds] with J hJ; exact hlin J hJ.1 hJ.2
  have hderiv0 : c₁ * deriv icosahedralKummerZ 2 + c₂ * deriv icosahedralKummerW 2 = 0 := by
    have hd := (hZ_deriv.const_mul c₁).add (hW_deriv.const_mul c₂)
    have h0 : deriv ((fun J ↦ c₁ * icosahedralKummerZ J) +
        fun J ↦ c₂ * icosahedralKummerW J) 2 = 0 := by
      rw [show ((fun J ↦ c₁ * icosahedralKummerZ J) + fun J ↦ c₂ * icosahedralKummerW J) =
        fun J ↦ c₁ * icosahedralKummerZ J + c₂ * icosahedralKummerW J from rfl,
        hcomb_ev.deriv_eq]; simp
    rwa [hd.deriv, ← hZ_deriv.deriv, ← hW_deriv.deriv] at h0
  have hwr_ne : icosahedralKummerZ 2 * deriv icosahedralKummerW 2 -
      deriv icosahedralKummerZ 2 * icosahedralKummerW 2 ≠ 0 := by
    rw [hZ_deriv.deriv, hW_deriv.deriv]
    have hp1 : (2 : ℂ) ^ (-(11 : ℂ) / 60) * (2 : ℂ) ^ ((1 : ℂ) / 60 - 1) =
        (2 : ℂ) ^ (-(7 : ℂ) / 6) := by rw [← Complex.cpow_add _ _ h2_ne]; congr 1; norm_num
    have hp2 : (2 : ℂ) ^ (-(11 : ℂ) / 60 - 1) * (2 : ℂ) ^ ((1 : ℂ) / 60) =
        (2 : ℂ) ^ (-(7 : ℂ) / 6) := by rw [← Complex.cpow_add _ _ h2_ne]; congr 1; norm_num
    have hp3 : (2 : ℂ) ^ (-(11 : ℂ) / 60) * (2 : ℂ) ^ ((1 : ℂ) / 60) * ((2 : ℂ) ^ 2)⁻¹ =
        (2 : ℂ) ^ (-(7 : ℂ) / 6) * (2 : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ h2_ne,
        show -(7 : ℂ) / 6 = (-(11 : ℂ) / 60 + (1 : ℂ) / 60) - 1 by norm_num,
        Complex.cpow_sub _ _ h2_ne, Complex.cpow_one]; ring
    have halg : icosahedralKummerZ 2 *
          (((1 : ℂ) / 60) * (2 : ℂ) ^ ((1 : ℂ) / 60 - 1) * B (2 : ℂ)⁻¹ +
            (2 : ℂ) ^ ((1 : ℂ) / 60) * (deriv B (2 : ℂ)⁻¹ * -((2 : ℂ) ^ 2)⁻¹)) -
        ((-(11 : ℂ) / 60) * (2 : ℂ) ^ (-(11 : ℂ) / 60 - 1) * A (2 : ℂ)⁻¹ +
          (2 : ℂ) ^ (-(11 : ℂ) / 60) * (deriv A (2 : ℂ)⁻¹ * -((2 : ℂ) ^ 2)⁻¹)) *
          icosahedralKummerW 2 =
        -(2 : ℂ) ^ (-(7 : ℂ) / 6) *
          ((2 : ℂ)⁻¹ * (A (2 : ℂ)⁻¹ * deriv B (2 : ℂ)⁻¹ - deriv A (2 : ℂ)⁻¹ * B (2 : ℂ)⁻¹) -
            (1 / 5 : ℂ) * A (2 : ℂ)⁻¹ * B (2 : ℂ)⁻¹) := by
      rw [kummerZ_eq, kummerW_eq]
      dsimp only [A, B]
      linear_combination ((1 / 60 : ℂ) * A (2 : ℂ)⁻¹ * B (2 : ℂ)⁻¹) * hp1 +
        ((11 / 60 : ℂ) * A (2 : ℂ)⁻¹ * B (2 : ℂ)⁻¹) * hp2 -
        (A (2 : ℂ)⁻¹ * deriv B (2 : ℂ)⁻¹ - deriv A (2 : ℂ)⁻¹ * B (2 : ℂ)⁻¹) * hp3
    rw [halg, icosahedralHypergeom_wronskian h2inv_lt]
    have hpow_ne1 : (2 : ℂ) ^ (-(7 : ℂ) / 6) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2_ne]; exact Complex.exp_ne_zero _
    have hpow_ne2 : ((1 : ℂ) - (2 : ℂ)⁻¹) ^ (-(1 : ℂ) / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (neg_ne_zero.mpr hpow_ne1) (mul_ne_zero (by norm_num) hpow_ne2)
  exact ⟨(mul_eq_zero.mp (by
      linear_combination deriv icosahedralKummerW 2 * hval0 - icosahedralKummerW 2 * hderiv0 :
      c₁ * (icosahedralKummerZ 2 * deriv icosahedralKummerW 2 -
        deriv icosahedralKummerZ 2 * icosahedralKummerW 2) = 0)).resolve_right hwr_ne,
    (mul_eq_zero.mp (by
      linear_combination icosahedralKummerZ 2 * hderiv0 - deriv icosahedralKummerZ 2 * hval0 :
      c₂ * (icosahedralKummerZ 2 * deriv icosahedralKummerW 2 -
        deriv icosahedralKummerZ 2 * icosahedralKummerW 2) = 0)).resolve_right hwr_ne⟩

/-! ### 2. Cleared-Denominator Icosahedral Identity and Nonvanishing Denominator -/

private lemma hasStrictDerivAt_vidunasPhi1_zero : HasStrictDerivAt vidunasPhi1 (-1728) 0 := by
  have hQ0 : vidunasQ 0 = 1 := by rw [vidunasQ_eq]; norm_num
  have hA : HasStrictDerivAt (fun x : ℂ ↦ x ^ 2 - 11 * x - 1) (-11) 0 := by
    have h := ((hasStrictDerivAt_pow 2 (0 : ℂ)).sub
      ((hasStrictDerivAt_id (0 : ℂ)).const_mul 11)).sub (hasStrictDerivAt_const (0 : ℂ) (1 : ℂ))
    exact h.congr_deriv (by ring)
  have hnum : HasStrictDerivAt (fun x : ℂ ↦ 1728 * x * (x ^ 2 - 11 * x - 1) ^ 5) (-1728) 0 := by
    have h := ((hasStrictDerivAt_id (0 : ℂ)).const_mul 1728).mul (hA.pow 5)
    exact h.congr_deriv (by norm_num)
  have hQ_sd : HasStrictDerivAt vidunasQ (-228) 0 := by
    have h := ((((hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).sub
      ((hasStrictDerivAt_id (0 : ℂ)).const_mul 228)).add
      ((hasStrictDerivAt_pow 2 (0 : ℂ)).const_mul 494)).add
      ((hasStrictDerivAt_pow 3 (0 : ℂ)).const_mul 228)).add (hasStrictDerivAt_pow 4 (0 : ℂ))
    exact h.congr_deriv (by norm_num)
  have hden : HasStrictDerivAt (fun x : ℂ ↦ vidunasQ x ^ 3) (-684) 0 :=
    (hQ_sd.pow 3).congr_deriv (by rw [hQ0]; norm_num)
  have hdiv := hnum.div hden (by rw [hQ0]; norm_num)
  exact hdiv.congr_deriv (by rw [hQ0]; norm_num)

private lemma icosahedralHypergeom_cleared_identity {w : ℂ} (hw : ‖w‖ < 1) :
    let u := w * ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5) w ^ 5
    let v := 1728 * ordinaryHypergeometric (-(1 : ℂ) / 60) (19 / 60) (4 / 5) w ^ 5
    w * (-(u ^ 4 + v ^ 4) + 228 * (u ^ 3 * v - u * v ^ 3) - 494 * u ^ 2 * v ^ 2) ^ 3 =
      1728 * u * v * (u ^ 2 + 11 * u * v - v ^ 2) ^ 5 := by
  let A : ℂ → ℂ := ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5)
  let B : ℂ → ℂ := ordinaryHypergeometric (-(1 : ℂ) / 60) (19 / 60) (4 / 5)
  let u : ℂ → ℂ := fun z ↦ z * A z ^ 5
  let v : ℂ → ℂ := fun z ↦ 1728 * B z ^ 5
  let Φ : ℂ → ℂ := fun z ↦
    z * (-(u z ^ 4 + v z ^ 4) + 228 * (u z ^ 3 * v z - u z * v z ^ 3) -
      494 * u z ^ 2 * v z ^ 2) ^ 3 -
    1728 * u z * v z * (u z ^ 2 + 11 * u z * v z - v z ^ 2) ^ 5
  have hcA : ∀ n : ℕ, ((6 : ℂ) / 5) + n ≠ 0 := add_nat_ne_zero_of_re_pos (by norm_num)
  have hcB : ∀ n : ℕ, ((4 : ℂ) / 5) + n ≠ 0 := add_nat_ne_zero_of_re_pos (by norm_num)
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) 1) := by
    have hu : DifferentiableOn ℂ u (Metric.ball (0 : ℂ) 1) :=
      differentiableOn_id.mul ((differentiableOn_ordinaryHypergeometric hcA).pow 5)
    have hv : DifferentiableOn ℂ v (Metric.ball (0 : ℂ) 1) :=
      ((differentiableOn_ordinaryHypergeometric hcB).pow 5).const_mul 1728
    have h1 : DifferentiableOn ℂ (fun z ↦ -(u z ^ 4 + v z ^ 4) +
        228 * (u z ^ 3 * v z - u z * v z ^ 3) - 494 * u z ^ 2 * v z ^ 2) (Metric.ball (0 : ℂ) 1) :=
      ((((hu.pow 4).add (hv.pow 4)).neg).add
        ((((hu.pow 3).mul hv).sub (hu.mul (hv.pow 3))).const_mul 228)).sub
        (((hu.pow 2).const_mul 494).mul (hv.pow 2))
    have h2 : DifferentiableOn ℂ (fun z ↦ u z ^ 2 + 11 * u z * v z - v z ^ 2)
        (Metric.ball (0 : ℂ) 1) :=
      ((hu.pow 2).add ((hu.const_mul 11).mul hv)).sub (hv.pow 2)
    exact (differentiableOn_id.mul (h1.pow 3)).sub
      (((hu.const_mul 1728).mul hv).mul (h2.pow 5))
  obtain ⟨r1, hr1, hid7⟩ := vidunas_identity_seven
  obtain ⟨r2, hr2, hid8⟩ := vidunas_identity_eight
  have hQ_cont : Continuous vidunasQ := by
    have : vidunasQ = fun x : ℂ ↦ 1 - 228 * x + 494 * x ^ 2 + 228 * x ^ 3 + x ^ 4 :=
      funext vidunasQ_eq
    rw [this]; fun_prop
  have hR_cont : Continuous vidunasR := by
    have : vidunasR = fun x : ℂ ↦ 1 + 11 * x - x ^ 2 := funext vidunasR_eq
    rw [this]; fun_prop
  have hQR_nhds : {x : ℂ | vidunasQ x ≠ 0 ∧ vidunasR x ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    (hQ_cont.continuousAt.eventually_ne (by rw [vidunasQ_eq]; norm_num)).and
      (hR_cont.continuousAt.eventually_ne (by rw [vidunasR_eq]; norm_num))
  obtain ⟨r0, hr0, hr0_sub⟩ := Metric.mem_nhds_iff.mp hQR_nhds
  let r : ℝ := min r0 (min r1 r2)
  have hr : 0 < r := lt_min hr0 (lt_min hr1 hr2)
  have hΦ_pull : ∀ x ∈ Metric.ball (0 : ℂ) r, Φ (vidunasPhi1 x) = 0 := by
    intro x hx
    obtain ⟨hQx, hRx⟩ := hr0_sub (Metric.ball_subset_ball (min_le_left _ _) hx)
    have hA_eq := hid7 x (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx)
    have hB_eq := hid8 x (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)
    have hA5 : A (vidunasPhi1 x) ^ 5 = vidunasQ x ^ ((11 : ℂ) / 4) / vidunasR x ^ 5 := by
      dsimp only [A]; rw [hA_eq, div_pow, cpow_pow_nat hQx 5]; congr 2; norm_num
    have hB5 : B (vidunasPhi1 x) ^ 5 = vidunasQ x ^ (-(1 : ℂ) / 4) := by
      dsimp only [B]; rw [hB_eq, cpow_pow_nat hQx 5]; congr 1; norm_num
    have hQpow : vidunasQ x ^ ((11 : ℂ) / 4) = vidunasQ x ^ 3 * vidunasQ x ^ (-(1 : ℂ) / 4) := by
      conv_lhs =>
        rw [show ((11 : ℂ) / 4) = ((3 : ℕ) : ℂ) + (-(1 : ℂ) / 4) by norm_num,
          Complex.cpow_add _ _ hQx, Complex.cpow_natCast]
    have hRneg : (x ^ 2 - 11 * x - 1) ^ 5 = -(vidunasR x ^ 5) := by
      rw [show x ^ 2 - 11 * x - 1 = -vidunasR x by rw [vidunasR_eq]; ring]; ring
    have huv : u (vidunasPhi1 x) = -x * v (vidunasPhi1 x) := by
      dsimp only [u, v]; rw [hA5, hB5, hQpow, vidunasPhi1_eq, hRneg]
      field_simp [pow_ne_zero 3 hQx, pow_ne_zero 5 hRx]
    dsimp only [Φ]; rw [huv]
    set V := v (vidunasPhi1 x)
    have hQ_fac : -((-x * V) ^ 4 + V ^ 4) + 228 * ((-x * V) ^ 3 * V - (-x * V) * V ^ 3) -
        494 * (-x * V) ^ 2 * V ^ 2 = -V ^ 4 * vidunasQ x := by rw [vidunasQ_eq]; ring
    rw [hQ_fac, vidunasPhi1_eq]; field_simp [pow_ne_zero 3 hQx]; ring
  have hmap : Filter.map vidunasPhi1 (𝓝 (0 : ℂ)) = 𝓝 (0 : ℂ) := by
    simpa [vidunasPhi1_zero] using hasStrictDerivAt_vidunasPhi1_zero.map_nhds_eq (by norm_num)
  have himg : vidunasPhi1 '' Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := by
    rw [← hmap]; exact Filter.image_mem_map (Metric.ball_mem_nhds (0 : ℂ) hr)
  have hΦ_ev0 : Φ =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [himg] with z hz; obtain ⟨x, hx, rfl⟩ := hz; exact hΦ_pull x hx
  have hΦ_zero : Set.EqOn Φ 0 (Metric.ball (0 : ℂ) 1) :=
    (hΦ_diff.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hΦ_ev0
  exact sub_eq_zero.mp (hΦ_zero (mem_ball_zero_iff.mpr hw))

/-- Nonvanishing of the denominator hypergeometric function
$F(-1/60, 19/60; 4/5; w)$ on the open unit disk `‖w‖ < 1`. -/
theorem ordinaryHypergeometric_icosahedral_denom_ne_zero {w : ℂ} (hw : ‖w‖ < 1) :
    ordinaryHypergeometric (-(1 : ℂ) / 60) (19 / 60) (4 / 5) w ≠ 0 := by
  intro hB
  have hw0 : w ≠ 0 := fun h0 ↦ one_ne_zero (by rwa [h0, ordinaryHypergeometric_zero] at hB)
  have hid := icosahedralHypergeom_cleared_identity hw
  dsimp only at hid; rw [hB] at hid
  have hA0 : ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5) w = 0 := by
    have hmul : w ^ 13 * ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5) w ^ 60 = 0 :=
      neg_eq_zero.mp (by linear_combination hid)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 13 hw0))
  have hwr := icosahedralHypergeom_wronskian hw
  rw [hA0, hB] at hwr; simp only [zero_mul, mul_zero, sub_self] at hwr
  have h1w : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw)
  have hrhs_ne : -(1 / 5 : ℂ) * (1 - w) ^ (-(1 : ℂ) / 2) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Complex.cpow_def_of_ne_zero h1w]; exact Complex.exp_ne_zero _
  exact hrhs_ne hwr.symm

/-! ### 3. Main Section 2 Inversion Theorem -/

private lemma icosahedralH₁_ne_zero_of_icosahedralF₁_eq_zero {Y : ℂ}
    (hF : icosahedralF₁ Y = 0) : icosahedralH₁ Y ≠ 0 := by
  intro hH
  rw [icosahedralF₁_eq, mul_eq_zero] at hF
  rcases hF with rfl | hfac
  · rw [icosahedralH₁_zero] at hH; exact neg_ne_zero.mpr one_ne_zero hH
  · set t : ℂ := Y ^ 5
    have ht : t ^ 2 + 11 * t - 1 = 0 := by dsimp only [t]; linear_combination hfac
    have hH_eq : icosahedralH₁ Y = 3125 * (11 * t - 1) := by
      rw [icosahedralH₁_eq]; dsimp only [t] at ht ⊢
      linear_combination -(Y ^ 10 - 239 * Y ^ 5 + 3124) * ht
    have h11 : 11 * t - 1 = 0 := (mul_eq_zero.mp (hH_eq ▸ hH)).resolve_left (by norm_num)
    have ht0 : t = 0 := eq_zero_of_pow_eq_zero (by linear_combination ht - h11 : t ^ 2 = 0)
    rw [ht0] at h11; norm_num at h11

/-- Hypergeometric inversion of the icosahedral equation: for every `J : ℂ` with `1 < ‖J‖`,
the Möbius-normalized hypergeometric ratio `icosahedralHypergeomY J` satisfies
`icosahedralQ (icosahedralHypergeomY J) = J`. -/
theorem icosahedralQ_icosahedralHypergeomY {J : ℂ} (hJ : 1 < ‖J‖) :
    icosahedralQ (icosahedralHypergeomY J) = J := by
  have hJ0 : J ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hJ)
  set w : ℂ := J⁻¹
  have hw : ‖w‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hJ
  have hw0 : w ≠ 0 := inv_ne_zero hJ0
  let A := ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5) w
  let B := ordinaryHypergeometric (-(1 : ℂ) / 60) (19 / 60) (4 / 5) w
  have hB : B ≠ 0 := ordinaryHypergeometric_icosahedral_denom_ne_zero hw
  let u := w * A ^ 5
  let v := 1728 * B ^ 5
  have hv : v ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hB)
  set Y : ℂ := icosahedralHypergeomY J
  have hY5 : Y ^ 5 = u / v := by
    have h1728 : ((1728 : ℂ) ^ (-(1 : ℂ) / 5)) ^ 5 = (1728 : ℂ)⁻¹ := by
      rw [cpow_pow_nat (by norm_num) 5, show -(1 : ℂ) / 5 * (5 : ℕ) = -1 by norm_num,
        Complex.cpow_neg_one]
    have hJpow : (J ^ ((1 : ℂ) / 5)) ^ 5 = J := by
      rw [cpow_pow_nat hJ0 5, show (1 : ℂ) / 5 * (5 : ℕ) = 1 by norm_num, Complex.cpow_one]
    have hY_def : Y = (1728 : ℂ) ^ (-(1 : ℂ) / 5) * (A / (J ^ ((1 : ℂ) / 5) * B)) := rfl
    rw [hY_def, mul_pow, div_pow, mul_pow, h1728, hJpow]
    dsimp only [u, v, w]; field_simp [hJ0, hB]
  have hH_rel : icosahedralH₁ Y * v ^ 4 =
      -(u ^ 4 + v ^ 4) + 228 * (u ^ 3 * v - u * v ^ 3) - 494 * u ^ 2 * v ^ 2 := by
    rw [icosahedralH₁_eq, show Y ^ 20 = (Y ^ 5) ^ 4 by ring, show Y ^ 15 = (Y ^ 5) ^ 3 by ring,
      show Y ^ 10 = (Y ^ 5) ^ 2 by ring, hY5]
    field_simp [hv]
  have hF_rel : 1728 * icosahedralF₁ Y ^ 5 * v ^ 12 =
      1728 * u * v * (u ^ 2 + 11 * u * v - v ^ 2) ^ 5 := by
    rw [icosahedralF₁_eq, mul_pow, show Y ^ 10 = (Y ^ 5) ^ 2 by ring, hY5]; field_simp [hv]
  have hcleared : w * icosahedralH₁ Y ^ 3 = 1728 * icosahedralF₁ Y ^ 5 := by
    apply mul_right_cancel₀ (pow_ne_zero 12 hv)
    calc w * icosahedralH₁ Y ^ 3 * v ^ 12 = w * (icosahedralH₁ Y * v ^ 4) ^ 3 := by ring
      _ = 1728 * u * v * (u ^ 2 + 11 * u * v - v ^ 2) ^ 5 := by
          rw [hH_rel]; exact icosahedralHypergeom_cleared_identity hw
      _ = 1728 * icosahedralF₁ Y ^ 5 * v ^ 12 := hF_rel.symm
  have hF_ne : icosahedralF₁ Y ≠ 0 := by
    intro hF0
    have hH_ne := icosahedralH₁_ne_zero_of_icosahedralF₁_eq_zero hF0
    rw [hF0] at hcleared
    exact pow_ne_zero 3 hH_ne ((mul_eq_zero.mp (by simpa using hcleared)).resolve_left hw0)
  rw [icosahedralQ_eq, div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 5 hF_ne))]
  calc icosahedralH₁ Y ^ 3 = J * (w * icosahedralH₁ Y ^ 3) := by
        dsimp only [w]; rw [← mul_assoc, mul_inv_cancel₀ hJ0, one_mul]
    _ = J * (1728 * icosahedralF₁ Y ^ 5) := by rw [hcleared]

/-! ### 4. Refutations of Table 1 Boundary Claims -/

/-- Boundary behavior of the icosahedral rational function at infinity: as `‖Y‖ → ∞`,
`‖icosahedralQ Y‖ → ∞`, refuting the claim that `Y = ∞` maps to `J = 0`. -/
theorem erratum_table1_infinity_tendsto :
    Tendsto (fun Y : ℂ ↦ ‖icosahedralQ Y‖) (Bornology.cobounded ℂ) atTop := by
  have hnorm_top : Tendsto (fun Y : ℂ ↦ ‖Y‖) (Bornology.cobounded ℂ) atTop :=
    tendsto_norm_cobounded_atTop
  refine tendsto_atTop_mono' _ ?_ (hnorm_top.atTop_div_const (by norm_num : (0 : ℝ) < 442368))
  filter_upwards [hnorm_top.eventually (Filter.eventually_ge_atTop (10 : ℝ))] with Y hY
  have hYpos : (0 : ℝ) < ‖Y‖ := by linarith
  have hY1 : (1 : ℝ) ≤ ‖Y‖ := by linarith
  have hY5 : (100000 : ℝ) ≤ ‖Y‖ ^ 5 := by
    calc (100000 : ℝ) = 10 ^ 5 := by norm_num
      _ ≤ ‖Y‖ ^ 5 := pow_le_pow_left₀ (by norm_num) hY 5
  have hH_lb : (1 / 2 : ℝ) * ‖Y‖ ^ 20 ≤ ‖icosahedralH₁ Y‖ := by
    have hsplit : icosahedralH₁ Y =
        -(Y ^ 20) - (-(228 * Y ^ 15) + 494 * Y ^ 10 + 228 * Y ^ 5 + 1) := by
      rw [icosahedralH₁_eq]; ring
    have h10 : ‖Y‖ ^ 10 ≤ ‖Y‖ ^ 15 := pow_le_pow_right₀ hY1 (by norm_num)
    have h5 : ‖Y‖ ^ 5 ≤ ‖Y‖ ^ 15 := pow_le_pow_right₀ hY1 (by norm_num)
    have h0 : (1 : ℝ) ≤ ‖Y‖ ^ 15 := one_le_pow₀ hY1
    have hrem : ‖-(228 * Y ^ 15) + 494 * Y ^ 10 + 228 * Y ^ 5 + 1‖ ≤ 951 * ‖Y‖ ^ 15 := by
      calc ‖-(228 * Y ^ 15) + 494 * Y ^ 10 + 228 * Y ^ 5 + 1‖
          ≤ ‖-(228 * Y ^ 15) + 494 * Y ^ 10 + 228 * Y ^ 5‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖-(228 * Y ^ 15) + 494 * Y ^ 10‖ + ‖(228 : ℂ) * Y ^ 5‖ + 1 := by
            simp only [norm_one]; gcongr; exact norm_add_le _ _
        _ ≤ ‖-(228 * Y ^ 15)‖ + ‖(494 : ℂ) * Y ^ 10‖ + ‖(228 : ℂ) * Y ^ 5‖ + 1 := by
            gcongr; exact norm_add_le _ _
        _ = 228 * ‖Y‖ ^ 15 + 494 * ‖Y‖ ^ 10 + 228 * ‖Y‖ ^ 5 + 1 := by simp
        _ ≤ 951 * ‖Y‖ ^ 15 := by linarith
    have hrev := norm_sub_norm_le (-(Y ^ 20)) (-(228 * Y ^ 15) + 494 * Y ^ 10 + 228 * Y ^ 5 + 1)
    rw [← hsplit, norm_neg, norm_pow] at hrev
    have h951 : 951 * ‖Y‖ ^ 15 ≤ (1 / 2 : ℝ) * ‖Y‖ ^ 20 := by
      have : (951 : ℝ) ≤ (1 / 2 : ℝ) * ‖Y‖ ^ 5 := by linarith
      calc 951 * ‖Y‖ ^ 15 ≤ ((1 / 2 : ℝ) * ‖Y‖ ^ 5) * ‖Y‖ ^ 15 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = (1 / 2 : ℝ) * ‖Y‖ ^ 20 := by ring
    linarith
  have h1_6 : ‖Y‖ ≤ ‖Y‖ ^ 6 := le_self_pow₀ hY1 (by norm_num)
  have h12 : 12 * ‖Y‖ ^ 6 < ‖Y‖ ^ 11 := by
    have : (12 : ℝ) < ‖Y‖ ^ 5 := by linarith
    calc 12 * ‖Y‖ ^ 6 < ‖Y‖ ^ 5 * ‖Y‖ ^ 6 := mul_lt_mul_of_pos_right this (by positivity)
      _ = ‖Y‖ ^ 11 := by ring
  have hF_ub : ‖icosahedralF₁ Y‖ ≤ 2 * ‖Y‖ ^ 11 := by
    have hsplit : icosahedralF₁ Y = Y ^ 11 + 11 * Y ^ 6 + (-Y) := by rw [icosahedralF₁_eq]; ring
    calc ‖icosahedralF₁ Y‖ = ‖Y ^ 11 + 11 * Y ^ 6 + (-Y)‖ := by rw [hsplit]
      _ ≤ ‖Y ^ 11 + 11 * Y ^ 6‖ + ‖-Y‖ := norm_add_le _ _
      _ ≤ ‖Y ^ 11‖ + ‖(11 : ℂ) * Y ^ 6‖ + ‖Y‖ := by rw [norm_neg]; gcongr; exact norm_add_le _ _
      _ = ‖Y‖ ^ 11 + 11 * ‖Y‖ ^ 6 + ‖Y‖ := by simp
      _ ≤ 2 * ‖Y‖ ^ 11 := by linarith
  have hF_pos : 0 < ‖icosahedralF₁ Y‖ := by
    have hsplit : icosahedralF₁ Y = Y ^ 11 - (-(11 * Y ^ 6) + Y) := by rw [icosahedralF₁_eq]; ring
    have hrem : ‖-(11 * Y ^ 6) + Y‖ ≤ 12 * ‖Y‖ ^ 6 := by
      calc ‖-(11 * Y ^ 6) + Y‖ ≤ ‖-(11 * Y ^ 6)‖ + ‖Y‖ := norm_add_le _ _
        _ = 11 * ‖Y‖ ^ 6 + ‖Y‖ := by simp
        _ ≤ 12 * ‖Y‖ ^ 6 := by linarith
    have hrev := norm_sub_norm_le (Y ^ 11) (-(11 * Y ^ 6) + Y)
    rw [← hsplit, norm_pow] at hrev; linarith
  have hQ_norm : ‖icosahedralQ Y‖ = ‖icosahedralH₁ Y‖ ^ 3 / (1728 * ‖icosahedralF₁ Y‖ ^ 5) := by
    rw [icosahedralQ_eq, norm_div, norm_mul, norm_pow, norm_pow]; norm_num
  rw [hQ_norm]
  calc ‖Y‖ / 442368 ≤ ‖Y‖ ^ 5 / 442368 := by gcongr; exact le_self_pow₀ hY1 (by norm_num)
    _ = ((1 / 2 : ℝ) * ‖Y‖ ^ 20) ^ 3 / (1728 * (2 * ‖Y‖ ^ 11) ^ 5) := by
        field_simp [hYpos.ne']; ring
    _ ≤ ‖icosahedralH₁ Y‖ ^ 3 / (1728 * ‖icosahedralF₁ Y‖ ^ 5) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; rw [ih]

private lemma ofReal_hypergeomCoeff (a b c : ℝ) (n : ℕ) :
    ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ) =
      ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n := by
  simp only [ordinaryHypergeometricCoefficient]; push_cast
  rw [ofReal_ascPochhammer_eval, ofReal_ascPochhammer_eval, ofReal_ascPochhammer_eval]

private lemma real_hypergeomCoeff_succ (a b c : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) =
      ordinaryHypergeometricCoefficient a b c n *
        (((a + n) * (b + n)) / (((n : ℝ) + 1) * (c + n))) := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast; field_simp

private lemma summable_and_tsum_le_three :
    Summable (fun k : ℕ ↦ (((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹) ∧
      ∑' k : ℕ, (((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹ ≤ 3 := by
  have htel_step : ∀ k : ℕ, (((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹ ≤
      3 * ((((k : ℝ) + 1) ^ ((1 : ℝ) / 3))⁻¹ - (((k : ℝ) + 2) ^ ((1 : ℝ) / 3))⁻¹) := by
    intro k
    set s : ℝ := ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)
    set t : ℝ := ((k : ℝ) + 2) ^ ((1 : ℝ) / 3)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (by positivity) _
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have hs3 : s ^ 3 = (k : ℝ) + 1 := by
      dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have ht3 : t ^ 3 = (k : ℝ) + 2 := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have ht4 : t ^ 4 = ((k : ℝ) + 2) ^ ((4 : ℝ) / 3) := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hst : s < t := by nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg (t - s)]
    have h1 : 1 ≤ 3 * t ^ 2 * (t - s) := by
      have hfac : t ^ 3 - s ^ 3 = (t ^ 2 + t * s + s ^ 2) * (t - s) := by ring
      nlinarith [sq_nonneg (t - s)]
    rw [← ht4, show 3 * (s⁻¹ - t⁻¹) = 3 * (t - s) / (s * t) by field_simp [hs_pos.ne', ht_pos.ne'],
      inv_eq_one_div, div_le_div_iff₀ (pow_pos ht_pos 4) (mul_pos hs_pos ht_pos)]
    nlinarith
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N, (((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹ ≤ 3 := by
    intro N
    let g : ℕ → ℝ := fun m ↦ (((m : ℝ) + 1) ^ ((1 : ℝ) / 3))⁻¹
    have hstep : ∀ k : ℕ, g k - g (k + 1) =
        (((k : ℝ) + 1) ^ ((1 : ℝ) / 3))⁻¹ - (((k : ℝ) + 2) ^ ((1 : ℝ) / 3))⁻¹ := by
      intro k; dsimp only [g]; push_cast; ring_nf
    have hg0 : g 0 = 1 := by dsimp only [g]; norm_num
    have hgn : 0 ≤ g N := by dsimp only [g]; positivity
    calc ∑ k ∈ Finset.range N, (((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹
        ≤ ∑ k ∈ Finset.range N, 3 * (g k - g (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ by rw [hstep]; exact htel_step k
      _ = 3 * (g 0 - g N) := by rw [← Finset.mul_sum, Finset.sum_range_sub' g N]
      _ ≤ 3 := by linarith
  have hnn : ∀ k : ℕ, 0 ≤ (((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹ := fun _ ↦ by positivity
  exact ⟨summable_of_sum_range_le hnn hbound, Real.tsum_le_of_sum_range_le hnn hbound⟩

private lemma poly_step_A (x : ℝ) (hx : 0 ≤ x) :
    (x + 11 / 60) ^ 3 * (x + 31 / 60) ^ 3 * (x + 2) ^ 4 ≤ (x + 1) ^ 7 * (x + 6 / 5) ^ 3 := by
  have hdiff : (x + 1) ^ 7 * (x + 6 / 5) ^ 3 -
      (x + 11 / 60) ^ 3 * (x + 31 / 60) ^ 3 * (x + 2) ^ 4 =
      (1 / 2 : ℝ) * x ^ 9 + (9559 / 1200 : ℝ) * x ^ 8 + (272363 / 6000 : ℝ) * x ^ 7 +
      (114413623 / 864000 : ℝ) * x ^ 6 + (3249022411 / 14400000 : ℝ) * x ^ 5 +
      (11121263657299 / 46656000000 : ℝ) * x ^ 4 + (931782079099 / 5832000000 : ℝ) * x ^ 3 +
      (129948871699 / 1944000000 : ℝ) * x ^ 2 + (23455333999 / 1458000000 : ℝ) * x +
      (4999196179 / 2916000000 : ℝ) := by ring
  linarith [show (0 : ℝ) ≤ (x + 1) ^ 7 * (x + 6 / 5) ^ 3 -
      (x + 11 / 60) ^ 3 * (x + 31 / 60) ^ 3 * (x + 2) ^ 4 by rw [hdiff]; positivity]

private lemma poly_step_B (x : ℝ) (hx : 0 ≤ x) :
    (x - 1 / 60) ^ 3 * (x + 19 / 60) ^ 3 * (x + 2) ^ 4 ≤ (x + 1) ^ 7 * (x + 4 / 5) ^ 3 := by
  have hdiff : (x + 1) ^ 7 * (x + 4 / 5) ^ 3 -
      (x - 1 / 60) ^ 3 * (x + 19 / 60) ^ 3 * (x + 2) ^ 4 =
      (1 / 2 : ℝ) * x ^ 9 + (9919 / 1200 : ℝ) * x ^ 8 + (262207 / 6000 : ℝ) * x ^ 7 +
      (19330331 / 172800 : ℝ) * x ^ 6 + (6912404917 / 43200000 : ℝ) * x ^ 5 +
      (6435044073739 / 46656000000 : ℝ) * x ^ 4 + (442079161939 / 5832000000 : ℝ) * x ^ 3 +
      (51735019339 / 1944000000 : ℝ) * x ^ 2 + (8024254039 / 1458000000 : ℝ) * x +
      (1492998859 / 2916000000 : ℝ) := by ring
  linarith [show (0 : ℝ) ≤ (x + 1) ^ 7 * (x + 4 / 5) ^ 3 -
      (x - 1 / 60) ^ 3 * (x + 19 / 60) ^ 3 * (x + 2) ^ 4 by rw [hdiff]; positivity]

private lemma le_of_pow_three_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 3 ≤ y ^ 3) : x ≤ y := by
  by_contra hlt; push Not at hlt
  exact (pow_lt_pow_left₀ hlt hy (by norm_num : 3 ≠ 0)).not_ge h

/-- Convergence and positivity of the Schwarz ratio at unity: at $J = 1$ both hypergeometric series
converge, `schwarzRatio 1` is a strictly positive real number, and hence cannot equal
$-\zeta_{10} \cdot 1728^{1/5}$ for any tenth root $\zeta_{10}$ of $-1$. -/
theorem erratum_table1_schwarzRatio_one_ne :
    Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient ((11 : ℂ) / 60) (31 / 60) (6 / 5) n) ∧
    Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (-(1 : ℂ) / 60) (19 / 60) (4 / 5) n) ∧
    (schwarzRatio 1).im = 0 ∧
    0 < (schwarzRatio 1).re ∧
    ∀ ζ₁₀ : ℂ, ζ₁₀ ^ 10 = -1 →
      schwarzRatio 1 ≠ -ζ₁₀ * (1728 : ℂ) ^ ((1 : ℂ) / 5) := by
  let u : ℕ → ℝ := ordinaryHypergeometricCoefficient (11 / 60 : ℝ) (31 / 60) (6 / 5)
  let v : ℕ → ℝ := ordinaryHypergeometricCoefficient (-1 / 60 : ℝ) (19 / 60) (4 / 5)
  obtain ⟨hsum_dom, htsum_dom⟩ := summable_and_tsum_le_three
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by
    induction n with
    | zero => simp [u, ordinaryHypergeometricCoefficient]
    | succ n ih =>
      rw [show u (n + 1) = u n *
          (((11 / 60 + (n : ℝ)) * (31 / 60 + n)) / (((n : ℝ) + 1) * (6 / 5 + n))) from
        real_hypergeomCoeff_succ _ _ _ n]; positivity
  have hu_cub : ∀ n : ℕ, u n ^ 3 * ((n : ℝ) + 1) ^ 4 ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp [u, ordinaryHypergeometricCoefficient]
    | succ n ih =>
      have hrec : u (n + 1) = u n *
          (((11 / 60 + (n : ℝ)) * (31 / 60 + n)) / (((n : ℝ) + 1) * (6 / 5 + n))) :=
        real_hypergeomCoeff_succ _ _ _ n
      have hratio : (((11 / 60 + (n : ℝ)) * (31 / 60 + n)) / (((n : ℝ) + 1) * (6 / 5 + n))) ^ 3 *
          (((n : ℝ) + 2) ^ 4) ≤ ((n : ℝ) + 1) ^ 4 := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hstep := poly_step_A (n : ℝ) (Nat.cast_nonneg n)
        linarith [show ((11 / 60 + (n : ℝ)) * (31 / 60 + n)) ^ 3 * ((n : ℝ) + 2) ^ 4 =
            ((n : ℝ) + 11 / 60) ^ 3 * ((n : ℝ) + 31 / 60) ^ 3 * ((n : ℝ) + 2) ^ 4 by ring,
          show ((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) * (6 / 5 + (n : ℝ))) ^ 3 =
            ((n : ℝ) + 1) ^ 7 * ((n : ℝ) + 6 / 5) ^ 3 by ring]
      calc u (n + 1) ^ 3 * (((n + 1 : ℕ) : ℝ) + 1) ^ 4
          = u n ^ 3 * ((((11 / 60 + (n : ℝ)) * (31 / 60 + n)) /
              (((n : ℝ) + 1) * (6 / 5 + n))) ^ 3 * ((n : ℝ) + 2) ^ 4) := by
            rw [hrec, mul_pow]; push_cast; ring
        _ ≤ u n ^ 3 * ((n : ℝ) + 1) ^ 4 :=
            mul_le_mul_of_nonneg_left hratio (pow_nonneg (hu_pos n).le 3)
        _ ≤ 1 := ih
  have hu_le : ∀ k : ℕ, u (k + 1) ≤ (((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹ := fun k ↦ by
    refine le_of_pow_three_le (by positivity) ?_
    have hpow : ((((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹) ^ 3 = (((k : ℝ) + 2) ^ 4)⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hpow, inv_eq_one_div, le_div_iff₀ (by positivity)]
    have h := hu_cub (k + 1); push_cast at h; linarith
  have hu_sum : Summable u := (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le (fun k ↦ (hu_pos (k + 1)).le) hu_le hsum_dom
  have hv1 : v 1 = -(19 / 2880 : ℝ) := by
    have h := real_hypergeomCoeff_succ (-1 / 60 : ℝ) (19 / 60) (4 / 5) 0
    simp [v, ordinaryHypergeometricCoefficient] at h ⊢; linarith
  have hv_neg : ∀ k : ℕ, 0 < -v (k + 1) := fun k ↦ by
    induction k with
    | zero => rw [hv1]; norm_num
    | succ k ih =>
      have hrec : v (k + 2) = v (k + 1) *
          (((-1 / 60 + ((k + 1 : ℕ) : ℝ)) * (19 / 60 + (k + 1 : ℕ))) /
            ((((k + 1 : ℕ) : ℝ) + 1) * (4 / 5 + (k + 1 : ℕ)))) :=
        real_hypergeomCoeff_succ _ _ _ (k + 1)
      have hneg : -v (k + 2) = (-v (k + 1)) *
          (((-1 / 60 + ((k + 1 : ℕ) : ℝ)) * (19 / 60 + (k + 1 : ℕ))) /
            ((((k + 1 : ℕ) : ℝ) + 1) * (4 / 5 + (k + 1 : ℕ)))) := by linarith
      rw [hneg]
      have h1 : (0 : ℝ) < -1 / 60 + ((k + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      positivity
  have hv_cub : ∀ k : ℕ, (-v (k + 1)) ^ 3 * ((k : ℝ) + 2) ^ 4 ≤ (1 / 50 : ℝ) ^ 3 := fun k ↦ by
    induction k with
    | zero => rw [hv1]; norm_num
    | succ k ih =>
      set x : ℝ := (k : ℝ) + 1
      have hrec : v (k + 2) = v (k + 1) *
          (((-1 / 60 + x) * (19 / 60 + x)) / ((x + 1) * (4 / 5 + x))) := by
        simpa [x] using real_hypergeomCoeff_succ (-1 / 60 : ℝ) (19 / 60) (4 / 5) (k + 1)
      have hneg : -v (k + 2) = (-v (k + 1)) *
          (((-1 / 60 + x) * (19 / 60 + x)) / ((x + 1) * (4 / 5 + x))) := by linarith
      have hratio : (((-1 / 60 + x) * (19 / 60 + x)) / ((x + 1) * (4 / 5 + x))) ^ 3 *
          ((x + 2) ^ 4) ≤ (x + 1) ^ 4 := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hstep := poly_step_B x (by positivity)
        linarith [show ((-1 / 60 + x) * (19 / 60 + x)) ^ 3 * (x + 2) ^ 4 =
            (x - 1 / 60) ^ 3 * (x + 19 / 60) ^ 3 * (x + 2) ^ 4 by ring,
          show (x + 1) ^ 4 * ((x + 1) * (4 / 5 + x)) ^ 3 =
            (x + 1) ^ 7 * (x + 4 / 5) ^ 3 by ring]
      calc (-v (k + 2)) ^ 3 * (((k + 1 : ℕ) : ℝ) + 2) ^ 4
          = (-v (k + 1)) ^ 3 * ((((-1 / 60 + x) * (19 / 60 + x)) /
              ((x + 1) * (4 / 5 + x))) ^ 3 * (x + 2) ^ 4) := by
            rw [hneg, mul_pow]; dsimp only [x]; push_cast; ring
        _ ≤ (-v (k + 1)) ^ 3 * (x + 1) ^ 4 :=
            mul_le_mul_of_nonneg_left hratio (pow_nonneg (hv_neg k).le 3)
        _ ≤ (1 / 50 : ℝ) ^ 3 := by
            rw [show x + 1 = (k : ℝ) + 2 by dsimp only [x]; ring]; exact ih
  have hv_le : ∀ k : ℕ, -v (k + 1) ≤ (1 / 50 : ℝ) * (((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹ := fun k ↦ by
    refine le_of_pow_three_le (by positivity) ?_
    have hpow : ((((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹) ^ 3 = (((k : ℝ) + 2) ^ 4)⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [mul_pow, hpow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hv_cub k
  have hv_neg_sum : Summable (fun k : ℕ ↦ -v (k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ (hv_neg k).le) hv_le (hsum_dom.mul_left _)
  have hv_sum : Summable v := (summable_nat_add_iff 1).mp (by simpa using hv_neg_sum.neg)
  have hu_cast : ∀ n : ℕ, (u n : ℂ) =
      ordinaryHypergeometricCoefficient ((11 : ℂ) / 60) (31 / 60) (6 / 5) n := fun n ↦ by
    dsimp only [u]; simpa using ofReal_hypergeomCoeff (11 / 60 : ℝ) (31 / 60) (6 / 5) n
  have hv_cast : ∀ n : ℕ, (v n : ℂ) =
      ordinaryHypergeometricCoefficient (-(1 : ℂ) / 60) (19 / 60) (4 / 5) n := fun n ↦ by
    dsimp only [v]; simpa using ofReal_hypergeomCoeff (-1 / 60 : ℝ) (19 / 60) (4 / 5) n
  have hsumA_C : Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient ((11 : ℂ) / 60) (31 / 60) (6 / 5) n) :=
    (Complex.ofRealCLM.summable hu_sum).congr hu_cast
  have hsumB_C : Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (-(1 : ℂ) / 60) (19 / 60) (4 / 5) n) :=
    (Complex.ofRealCLM.summable hv_sum).congr hv_cast
  have hSA_pos : 0 < ∑' n : ℕ, u n := by
    have hu0 : u 0 = 1 := by simp [u, ordinaryHypergeometricCoefficient]
    linarith [hu_sum.le_tsum 0 fun n _ ↦ (hu_pos n).le]
  have hSB_pos : 0 < ∑' n : ℕ, v n := by
    have hv0 : v 0 = 1 := by simp [v, ordinaryHypergeometricCoefficient]
    have htail_le : ∑' k : ℕ, (-v (k + 1)) ≤ 3 / 50 := by
      calc ∑' k : ℕ, (-v (k + 1))
          ≤ ∑' k : ℕ, (1 / 50 : ℝ) * (((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹ :=
            hv_neg_sum.tsum_le_tsum hv_le (hsum_dom.mul_left _)
        _ = (1 / 50 : ℝ) * ∑' k : ℕ, (((k : ℝ) + 2) ^ ((4 : ℝ) / 3))⁻¹ := tsum_mul_left
        _ ≤ (1 / 50 : ℝ) * 3 := by gcongr
        _ = 3 / 50 := by norm_num
    rw [hv_sum.tsum_eq_zero_add, hv0]
    have hneg_tsum : ∑' k : ℕ, v (k + 1) = -(∑' k : ℕ, (-v (k + 1))) := by rw [tsum_neg, neg_neg]
    linarith
  have hA1 : ordinaryHypergeometric ((11 : ℂ) / 60) (31 / 60) (6 / 5) 1 =
      ((∑' n : ℕ, u n : ℝ) : ℂ) := by
    rw [ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by simpa [ordinaryHypergeometricCoefficient] using (hu_cast n).symm
  have hB1 : ordinaryHypergeometric (-(1 : ℂ) / 60) (19 / 60) (4 / 5) 1 =
      ((∑' n : ℕ, v n : ℝ) : ℂ) := by
    rw [ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by simpa [ordinaryHypergeometricCoefficient] using (hv_cast n).symm
  have hs1 : schwarzRatio 1 = (((∑' n : ℕ, u n) / (∑' n : ℕ, v n) : ℝ) : ℂ) := by
    rw [schwarzRatio_eq, inv_one, Complex.one_cpow, one_mul, hA1, hB1, Complex.ofReal_div]
  refine ⟨hsumA_C, hsumB_C, by rw [hs1, Complex.ofReal_im],
    by rw [hs1, Complex.ofReal_re]; exact div_pos hSA_pos hSB_pos, ?_⟩
  intro ζ₁₀ hζ heq
  have hpow5 : (schwarzRatio 1) ^ 5 = -1728 * ζ₁₀ ^ 5 := by
    rw [heq, mul_pow, cpow_pow_nat (by norm_num) 5,
      show (1 : ℂ) / 5 * (5 : ℕ) = 1 by norm_num, Complex.cpow_one]; ring
  have him0 : (-1728 * ζ₁₀ ^ 5).im = 0 := by
    rw [← hpow5, hs1, ← Complex.ofReal_pow, Complex.ofReal_im]
  have hz_im : (ζ₁₀ ^ 5).im = 0 := by
    have : (-1728 * ζ₁₀ ^ 5).im = -1728 * (ζ₁₀ ^ 5).im := by simp
    linarith
  have hre_sq : (ζ₁₀ ^ 5).re ^ 2 = -1 := by
    have hre := congrArg Complex.re (show (ζ₁₀ ^ 5) ^ 2 = -1 by rw [← pow_mul]; exact hζ)
    simp [sq, hz_im] at hre; linarith
  nlinarith [sq_nonneg (ζ₁₀ ^ 5).re]

end Papers.arxiv_2102_01019

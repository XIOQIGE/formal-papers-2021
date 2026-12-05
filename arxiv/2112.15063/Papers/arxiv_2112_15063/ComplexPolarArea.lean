module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2112_15063.PoissonLieSeries
public import Papers.arxiv_2112_15063.PolarSeriesAnalyticity
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.NormalFamilies
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Complex Polar Implicit Inversion and Action-Area Series

Complexification of the radial level-curve equation `H(√2 R cos θ, √2 R sin θ) = 2π ρ ^ 2`,
uniform holomorphic implicit function `Rc ρ w` on a neighborhood of `{0} × S¹`, formal Laurent
residue computation of Taylor coefficients, and the explicit power-series expansion of
`polarActionArea H ρ`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_15063.coeff_even_of_subst_X_sq`
- `Papers.arxiv_2112_15063.taylorSeries_comp_zero`
- `Papers.arxiv_2112_15063.polarPsiSeries`, `Papers.arxiv_2112_15063.polarComplexCoord`
- `Papers.arxiv_2112_15063.analyticOnNhd_polarPsiSeries`
- `Papers.arxiv_2112_15063.exists_complex_polar_radius_lift`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §1.2 (`\label{H2=zz}`–`\label{eq_conj}`, lines 181–231): polar level-curve radius `R(ρ, θ)`,
  analyticity of `polarActionArea H ρ`, and exact Taylor series in terms of `isochronicityCoeff`
  and `sigmaSum`.
-/

public section

namespace Papers.arxiv_2112_15063

open Complex Filter Finset MeasureTheory Set
open scoped ContDiff Nat NNReal Topology

/-! ### 1. Formal Laurent Residue and Composition of Taylor Series -/

private lemma laurent_coeff_neg_one_of_subst_X_sq {U F : PowerSeries ℂ}
    (hU0 : PowerSeries.constantCoeff U = 0) (hU1 : PowerSeries.coeff 1 U = 1)
    (hcomp : F.subst U = PowerSeries.X ^ 2) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℂ) * PowerSeries.coeff n F =
      2 * ((HahnSeries.single (1 : ℤ) (1 : ℂ) *
        ((U : LaurentSeries ℂ) ^ (-(n : ℤ))))).coeff (-1) := by
  have hU_ord : U.order = 1 := PowerSeries.order_eq_nat.mpr ⟨by simp [hU1], fun m hm ↦ by
    cases m with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hU0
    | succ => lia⟩
  have hU_ne : U ≠ 0 := fun h ↦ by simp [h] at hU1
  have hsubst_d : PowerSeries.derivative (F.subst U) =
      (PowerSeries.derivative F).subst U * PowerSeries.derivative U :=
    PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hU0)
  rw [hcomp, PowerSeries.derivative_pow, Nat.cast_ofNat, pow_one, PowerSeries.derivative_X,
    mul_one] at hsubst_d
  have hL_eq : ((PowerSeries.derivative F).subst U : LaurentSeries ℂ) *
      LaurentSeries.derivative ℂ (U : LaurentSeries ℂ) =
      2 * HahnSeries.single (1 : ℤ) (1 : ℂ) := by
    have hc := congrArg (HahnSeries.ofPowerSeries ℤ ℂ) hsubst_d.symm
    change (((PowerSeries.derivative F).subst U *
        PowerSeries.derivative U : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((2 * PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) at hc
    rw [PowerSeries.coe_mul, PowerSeries.coe_derivative] at hc
    simpa only [map_mul, HahnSeries.ofPowerSeries_X, map_ofNat, mul_assoc] using hc
  have hU_unit : (U : LaurentSeries ℂ) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hU_ne
  let L_inv : LaurentSeries ℂ := (U : LaurentSeries ℂ) ^ (-(n : ℤ))
  have hres_rhs : (2 * HahnSeries.single (1 : ℤ) (1 : ℂ) * L_inv).coeff (-1) =
      2 * (HahnSeries.single (1 : ℤ) (1 : ℂ) * L_inv).coeff (-1) := by
    rw [show (2 : LaurentSeries ℂ) = HahnSeries.C (2 : ℂ) from rfl, mul_assoc,
      HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
  have htrunc : (PowerSeries.derivative F).subst U =
      (PowerSeries.trunc (n + 1) (PowerSeries.derivative F) : PowerSeries ℂ).subst U +
      ((PowerSeries.derivative F -
        (PowerSeries.trunc (n + 1) (PowerSeries.derivative F) : PowerSeries ℂ)).subst U) := by
    rw [← PowerSeries.subst_add (PowerSeries.HasSubst.of_constantCoeff_zero' hU0),
      add_sub_cancel]
  let Rtail : PowerSeries ℂ :=
    (PowerSeries.derivative F -
      (PowerSeries.trunc (n + 1) (PowerSeries.derivative F) : PowerSeries ℂ)).subst U
  have hRtail_ord : (n + 1 : ℕ∞) ≤ Rtail.order := by
    have hdiv : PowerSeries.X ^ (n + 1) ∣
        (PowerSeries.derivative F -
          (PowerSeries.trunc (n + 1) (PowerSeries.derivative F) : PowerSeries ℂ)) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      simp [PowerSeries.coeff_trunc, hm]
    have hdivU := PowerSeries.X_pow_dvd_subst hU0 hdiv
    rw [PowerSeries.X_pow_dvd_iff] at hdivU
    exact PowerSeries.le_order_iff.mpr fun i hi ↦ hdivU i (by exact_mod_cast hi)
  have hRtail_coeff0 : ((Rtail : LaurentSeries ℂ) * L_inv *
      LaurentSeries.derivative ℂ (U : LaurentSeries ℂ)).coeff (-1) = 0 := by
    have hpow : (PowerSeries.X ^ (n + 1) : PowerSeries ℂ) ∣ Rtail :=
      PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ PowerSeries.coeff_of_lt_order m
        ((Nat.cast_lt.mpr hm).trans_le hRtail_ord)
    obtain ⟨Q, hQ⟩ := hpow
    have hUX : (PowerSeries.X : PowerSeries ℂ) ∣ U := PowerSeries.X_dvd_iff.mpr hU0
    obtain ⟨W, hW⟩ := hUX
    have hW0 : PowerSeries.constantCoeff W = 1 := by
      have := congrArg (PowerSeries.coeff 1) hW
      simpa [hU1] using this.symm
    have hXQ : (Rtail : LaurentSeries ℂ) * L_inv =
        ((PowerSeries.X * (Q * W⁻¹ ^ n) : PowerSeries ℂ) : LaurentSeries ℂ) := by
      have hU_L : (U : LaurentSeries ℂ) =
          ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) * (W : LaurentSeries ℂ) := by
        rw [hW, PowerSeries.coe_mul]
      have hW_inv_L : (W : LaurentSeries ℂ)⁻¹ = ((W⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← PowerSeries.coe_mul, PowerSeries.mul_inv_cancel W (by simp [hW0]),
          PowerSeries.coe_one]
      have hX_ne : ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ≠ 0 := fun h ↦
        PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective
          (h.trans (map_zero (HahnSeries.ofPowerSeries ℤ ℂ)).symm))
      calc
        (Rtail : LaurentSeries ℂ) * (U : LaurentSeries ℂ) ^ (-(n : ℤ))
          = ((PowerSeries.X ^ (n + 1) : PowerSeries ℂ) : LaurentSeries ℂ) *
              (Q : LaurentSeries ℂ) *
              (((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) *
                (W : LaurentSeries ℂ)) ^ (-(n : ℤ)) := by
            rw [hQ, PowerSeries.coe_mul, hU_L]
        _ = ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ (n + 1 : ℤ) *
              (Q : LaurentSeries ℂ) *
              (((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ (-(n : ℤ)) *
                (W : LaurentSeries ℂ) ^ (-(n : ℤ))) := by
            rw [mul_zpow, PowerSeries.coe_pow]; norm_cast
        _ = (((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ (n + 1 : ℤ) *
              ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ (-(n : ℤ))) *
              ((Q : LaurentSeries ℂ) * ((W : LaurentSeries ℂ)⁻¹) ^ n) := by
            rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, inv_pow, ← mul_assoc]; ring
        _ = ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) *
              ((Q : LaurentSeries ℂ) * ((W⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) ^ n) := by
            rw [← zpow_add₀ hX_ne, show (n + 1 : ℤ) + -(n : ℤ) = 1 by ring, zpow_one, hW_inv_L]
        _ = ((PowerSeries.X * (Q * W⁻¹ ^ n) : PowerSeries ℂ) : LaurentSeries ℂ) := by
            simp only [PowerSeries.coe_mul, PowerSeries.coe_pow]
    rw [hXQ, ← PowerSeries.coe_derivative, ← PowerSeries.coe_mul, PowerSeries.coeff_coe]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (-1 : ℤ) < 0) h
  have hpoly : ((PowerSeries.trunc (n + 1) (PowerSeries.derivative F) : PowerSeries ℂ).subst U :
      LaurentSeries ℂ) * L_inv * LaurentSeries.derivative ℂ (U : LaurentSeries ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        HahnSeries.C (((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) F) *
          ((U : LaurentSeries ℂ) ^ ((k : ℤ) - (n : ℤ)) *
            LaurentSeries.derivative ℂ (U : LaurentSeries ℂ)) := by
    have hp_eq : (PowerSeries.trunc (n + 1) (PowerSeries.derivative F) : PowerSeries ℂ) =
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) F) *
            PowerSeries.X ^ k := by
      ext m
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp only [map_sum, PowerSeries.coeff_C_mul_X_pow]
      split_ifs with hm
      · rw [PowerSeries.coeff_derivative, Finset.sum_eq_single m
          (fun b _ hbm ↦ ite_eq_right_iff.mpr fun hmb ↦ absurd hmb.symm hbm)
          (fun hm' ↦ absurd (Finset.mem_range.mpr hm) hm'),
          ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, Nat.cast_add, Nat.cast_one, mul_comm]
      · refine (Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun (hmb : m = b) ↦ ?_).symm
        exact absurd (hmb ▸ Finset.mem_range.mp hb) hm
    rw [hp_eq, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hU0),
      map_sum]
    simp only [map_sum, Finset.sum_mul, PowerSeries.coe_substAlgHom]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero' hU0),
      PowerSeries.subst_C,
      PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero' hU0),
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hU0),
      PowerSeries.coe_mul, PowerSeries.coe_pow]
    change (HahnSeries.ofPowerSeries ℤ ℂ)
        (PowerSeries.C (((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) F)) *
        (U : LaurentSeries ℂ) ^ k * L_inv * LaurentSeries.derivative ℂ (U : LaurentSeries ℂ) = _
    rw [HahnSeries.ofPowerSeries_C]
    have hpow : (U : LaurentSeries ℂ) ^ k * L_inv =
        (U : LaurentSeries ℂ) ^ ((k : ℤ) - (n : ℤ)) := by
      dsimp only [L_inv]
      rw [← zpow_natCast, ← zpow_add₀ hU_unit, sub_eq_add_neg]
    calc
      HahnSeries.C (((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) F) *
          (U : LaurentSeries ℂ) ^ k * L_inv * LaurentSeries.derivative ℂ (U : LaurentSeries ℂ)
        = HahnSeries.C (((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) F) *
            (((U : LaurentSeries ℂ) ^ k * L_inv) *
              LaurentSeries.derivative ℂ (U : LaurentSeries ℂ)) := by ring
      _ = HahnSeries.C (((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) F) *
            ((U : LaurentSeries ℂ) ^ ((k : ℤ) - (n : ℤ)) *
              LaurentSeries.derivative ℂ (U : LaurentSeries ℂ)) := by rw [hpow]
  have hres_lhs : (((PowerSeries.derivative F).subst U : LaurentSeries ℂ) * L_inv *
      LaurentSeries.derivative ℂ (U : LaurentSeries ℂ)).coeff (-1) =
      (n : ℂ) * PowerSeries.coeff n F := by
    have hsplit := congrArg (fun x : PowerSeries ℂ ↦
      (x : LaurentSeries ℂ) * L_inv * LaurentSeries.derivative ℂ (U : LaurentSeries ℂ)) htrunc
    rw [PowerSeries.coe_add, add_mul, add_mul] at hsplit
    rw [hsplit, HahnSeries.coeff_add, hRtail_coeff0, add_zero, hpoly, HahnSeries.coeff_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (HahnSeries.C (((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) F) *
          ((U : LaurentSeries ℂ) ^ ((k : ℤ) - (n : ℤ)) *
            LaurentSeries.derivative ℂ (U : LaurentSeries ℂ))).coeff (-1) =
          if k = n - 1 then (n : ℂ) * PowerSeries.coeff n F else 0 := fun k _ ↦ by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
        PowerSeries.coeff_neg_one_coe_zpow_mul_derivative hU_ord]
      by_cases hk : k = n - 1
      · subst hk
        have hkn : (((n - 1 : ℕ) : ℤ) - (n : ℤ)) = -1 := by omega
        have hn1 : n - 1 + 1 = n := by omega
        simp [hkn, hn1]
      · have hne : (((k : ℤ) - (n : ℤ))) ≠ -1 := by omega
        simp [hk, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [show n - 1 < n + 1 by omega]
  have hmul_eq : ((PowerSeries.derivative F).subst U : LaurentSeries ℂ) * L_inv *
      LaurentSeries.derivative ℂ (U : LaurentSeries ℂ) =
      2 * HahnSeries.single (1 : ℤ) (1 : ℂ) * L_inv := by
    calc
      ((PowerSeries.derivative F).subst U : LaurentSeries ℂ) * L_inv *
          LaurentSeries.derivative ℂ (U : LaurentSeries ℂ)
        = (((PowerSeries.derivative F).subst U : LaurentSeries ℂ) *
            LaurentSeries.derivative ℂ (U : LaurentSeries ℂ)) * L_inv := by ring
      _ = 2 * HahnSeries.single (1 : ℤ) (1 : ℂ) * L_inv := by rw [hL_eq]
  rw [← hres_lhs, hmul_eq, hres_rhs]

private lemma laurent_even_coeff_of_subst_X_sq {U F : PowerSeries ℂ}
    (hU0 : PowerSeries.constantCoeff U = 0) (hU1 : PowerSeries.coeff 1 U = 1)
    (hcomp : F.subst U = PowerSeries.X ^ 2)
    (V : PowerSeries ℂ) (hV0 : PowerSeries.constantCoeff V = 1)
    (hUV : U ^ 2 = PowerSeries.X ^ 2 * V) (d : ℕ) :
    ((d + 1 : ℕ) : ℂ) * PowerSeries.coeff (2 * (d + 1)) F =
      PowerSeries.coeff (2 * d) (V⁻¹ ^ (d + 1)) := by
  have hres := laurent_coeff_neg_one_of_subst_X_sq hU0 hU1 hcomp (2 * (d + 1)) (by omega)
  have hV_inv : (V : LaurentSeries ℂ)⁻¹ = ((V⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← PowerSeries.coe_mul, PowerSeries.mul_inv_cancel V (by simp [hV0]), PowerSeries.coe_one]
  have hX_ne : ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ≠ 0 := fun h ↦
    PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective
      (h.trans (map_zero (HahnSeries.ofPowerSeries ℤ ℂ)).symm))
  have hU_L2 : (U : LaurentSeries ℂ) ^ 2 =
      ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ 2 * (V : LaurentSeries ℂ) := by
    rw [← PowerSeries.coe_pow, hUV, PowerSeries.coe_mul, PowerSeries.coe_pow]
  have hU_neg : (U : LaurentSeries ℂ) ^ (-((2 * (d + 1) : ℕ) : ℤ)) =
      ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ (-((2 * (d + 1) : ℕ) : ℤ)) *
        ((V⁻¹ ^ (d + 1) : PowerSeries ℂ) : LaurentSeries ℂ) := by
    calc
      (U : LaurentSeries ℂ) ^ (-((2 * (d + 1) : ℕ) : ℤ))
        = (((U : LaurentSeries ℂ) ^ 2) ^ (d + 1))⁻¹ := by
          rw [zpow_neg, zpow_natCast, mul_comm 2 (d + 1), pow_mul, pow_right_comm]
      _ = ((((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ 2) ^ (d + 1) *
            (V : LaurentSeries ℂ) ^ (d + 1))⁻¹ := by
          rw [hU_L2, mul_pow]
      _ = (((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ (2 * (d + 1)))⁻¹ *
            ((V : LaurentSeries ℂ)⁻¹) ^ (d + 1) := by
          rw [mul_inv, ← pow_mul, inv_pow]
      _ = ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ (-((2 * (d + 1) : ℕ) : ℤ)) *
            ((V⁻¹ ^ (d + 1) : PowerSeries ℂ) : LaurentSeries ℂ) := by
          rw [← zpow_natCast, ← zpow_neg, hV_inv, PowerSeries.coe_pow]
  have hX_sing : HahnSeries.single (1 : ℤ) (1 : ℂ) =
      ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) :=
    (HahnSeries.ofPowerSeries_X (Γ := ℤ) (R := ℂ)).symm
  have hprod : HahnSeries.single (1 : ℤ) (1 : ℂ) *
      (U : LaurentSeries ℂ) ^ (-((2 * (d + 1) : ℕ) : ℤ)) =
      HahnSeries.single (-1 - (2 * d : ℤ)) (1 : ℂ) *
        ((V⁻¹ ^ (d + 1) : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [hX_sing, hU_neg, ← mul_assoc]
    congr 1
    rw [← zpow_one_add₀ hX_ne,
      show (1 : ℤ) + -((2 * (d + 1) : ℕ) : ℤ) = -1 - (2 * d : ℤ) by push_cast; ring,
      ← hX_sing, ← RatFunc.single_zpow]
  rw [hprod, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
    ite_eq_right_iff.mpr (by omega), show Int.natAbs (-1 - (-1 - (2 * d : ℤ))) = 2 * d by omega]
    at hres
  have hcast : ((2 * (d + 1) : ℕ) : ℂ) = 2 * ((d + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast, mul_assoc] at hres
  exact mul_left_cancel₀ two_ne_zero hres

private lemma taylorSeries_comp_eq_subst {g f : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) :
    TauCeti.taylorSeries (g ∘ f) 0 =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries f 0) := by
  have htf0 : PowerSeries.constantCoeff (TauCeti.taylorSeries f 0) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.coeff_taylorSeries]
    simpa using hf0
  ext n
  obtain ⟨R, hR_an, hR_eq⟩ := hg.exists_eq_sum_add_pow_mul (n + 1)
  let P : ℂ → ℂ := fun z ↦ ∑ i ∈ Finset.range (n + 1),
    ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) * z ^ i
  have hP_an : AnalyticAt ℂ P 0 :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.pow i)
  have hR_ord : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ z ^ (n + 1) * R z) 0 := by
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (n + 1) * R z) 0 :=
      (analyticAt_id.pow (n + 1)).mul hR_an
    rw [natCast_le_analyticOrderAt ha]
    refine ⟨R, hR_an, Eventually.of_forall fun z ↦ ?_⟩
    simp [sub_zero, smul_eq_mul]
  have hRf_ord : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ f z ^ (n + 1) * R (f z)) 0 := by
    have hf1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 :=
      natCast_le_analyticOrderAt hf |>.mpr ⟨dslope f 0, hf.dslope 0,
        Eventually.of_forall fun z ↦ by simpa [hf0, sub_zero, smul_eq_mul] using
          (sub_smul_dslope f 0 z).symm⟩
    have hpow_an : AnalyticAt ℂ (fun z ↦ f z ^ (n + 1)) 0 := hf.pow (n + 1)
    have hRf_an : AnalyticAt ℂ (fun z ↦ R (f z)) 0 := hR_an.comp_of_eq hf hf0
    change ((n + 1 : ℕ) : ℕ∞) ≤
      analyticOrderAt ((fun z ↦ f z ^ (n + 1)) * fun z ↦ R (f z)) 0
    rw [analyticOrderAt_mul hpow_an hRf_an,
      show (fun z ↦ f z ^ (n + 1)) = f ^ (n + 1) from rfl, analyticOrderAt_pow hf]
    have hmul_le : ((n + 1 : ℕ) : ℕ∞) ≤ (n + 1) • analyticOrderAt f 0 := by
      have := nsmul_le_nsmul_right hf1 (n + 1)
      simpa using this
    exact hmul_le.trans le_self_add
  have hg_split : g = P + fun z ↦ z ^ (n + 1) * R z := funext fun z ↦ by
    simpa [P, div_eq_mul_inv, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hR_eq z
  have hgf_split : g ∘ f = (fun z ↦ P (f z)) + fun z ↦ f z ^ (n + 1) * R (f z) :=
    funext fun z ↦ by simp [hg_split]
  have hP_comp_an : AnalyticAt ℂ (fun z ↦ P (f z)) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul ((hf.pow i).congr (by rfl))
  have hrem_an : AnalyticAt ℂ (fun z ↦ f z ^ (n + 1) * R (f z)) 0 :=
    (hf.pow (n + 1)).mul (hR_an.comp_of_eq hf hf0)
  have hR_tcoeff : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (TauCeti.taylorSeries (fun z ↦ z ^ (n + 1) * R z) 0) = 0 := by
    intro k hk
    rw [TauCeti.coeff_taylorSeries]
    exact TauCeti.iterate_dslope_apply_eq_zero_of_lt hR_ord (Finset.mem_range.mp hk)
  have hRf_tcoeff : PowerSeries.coeff n
      (TauCeti.taylorSeries (fun z ↦ f z ^ (n + 1) * R (f z)) 0) = 0 := by
    rw [TauCeti.coeff_taylorSeries]
    exact TauCeti.iterate_dslope_apply_eq_zero_of_lt hRf_ord (Nat.lt_succ_self n)
  have hP_ts : TauCeti.taylorSeries P 0 = ∑ i ∈ Finset.range (n + 1),
      PowerSeries.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) * PowerSeries.X ^ i := by
    dsimp only [P]
    clear hg_split hgf_split hR_tcoeff hRf_tcoeff hR_ord hRf_ord hP_an hP_comp_an hrem_an
    induction Finset.range (n + 1) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      ext m; simp [TauCeti.taylorSeries_const]
    | @insert a s ha ih =>
      have hfun : (fun z : ℂ ↦ ∑ i ∈ insert a s, ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) *
          z ^ i) =
          (fun z ↦ ((a.factorial : ℂ)⁻¹ * iteratedDeriv a g 0) * z ^ a) +
            fun z ↦ ∑ i ∈ s, ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) * z ^ i := by
        ext z; exact Finset.sum_insert ha
      have hterm_an : AnalyticAt ℂ
          (fun z : ℂ ↦ ((a.factorial : ℂ)⁻¹ * iteratedDeriv a g 0) * z ^ a) 0 :=
        analyticAt_const.mul (analyticAt_id.pow a)
      have hsum_an : AnalyticAt ℂ (fun z : ℂ ↦ ∑ i ∈ s,
          ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) * z ^ i) 0 :=
        Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.pow i)
      rw [hfun, Finset.sum_insert ha, TauCeti.taylorSeries_add hterm_an hsum_an, ih,
        show (fun z : ℂ ↦ ((a.factorial : ℂ)⁻¹ * iteratedDeriv a g 0) * z ^ a) =
            (fun _ : ℂ ↦ (a.factorial : ℂ)⁻¹ * iteratedDeriv a g 0) *
              (fun z : ℂ ↦ z) ^ a from rfl,
        TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.pow a),
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow analyticAt_id a,
        show (fun z : ℂ ↦ z) = fun z : ℂ ↦ z - 0 by ext z; simp, TauCeti.taylorSeries_sub_const]
  have hPf_ts : TauCeti.taylorSeries (fun z ↦ P (f z)) 0 = ∑ i ∈ Finset.range (n + 1),
      PowerSeries.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) *
        TauCeti.taylorSeries f 0 ^ i := by
    dsimp only [P]
    clear hg_split hgf_split hR_tcoeff hRf_tcoeff hR_ord hRf_ord hP_an hP_comp_an hrem_an hP_ts
    induction Finset.range (n + 1) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      ext m; simp [TauCeti.taylorSeries_const]
    | @insert a s ha ih =>
      have hfun : (fun z : ℂ ↦ ∑ i ∈ insert a s, ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) *
          f z ^ i) =
          (fun z ↦ ((a.factorial : ℂ)⁻¹ * iteratedDeriv a g 0) * f z ^ a) +
            fun z ↦ ∑ i ∈ s, ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) * f z ^ i := by
        ext z; exact Finset.sum_insert ha
      have hterm_an : AnalyticAt ℂ (fun z : ℂ ↦
          ((a.factorial : ℂ)⁻¹ * iteratedDeriv a g 0) * f z ^ a) 0 :=
        analyticAt_const.mul (hf.pow a)
      have hsum_an : AnalyticAt ℂ (fun z : ℂ ↦ ∑ i ∈ s,
          ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) * f z ^ i) 0 :=
        Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (hf.pow i)
      rw [hfun, Finset.sum_insert ha, TauCeti.taylorSeries_add hterm_an hsum_an, ih,
        show (fun z : ℂ ↦ ((a.factorial : ℂ)⁻¹ * iteratedDeriv a g 0) * f z ^ a) =
            (fun _ : ℂ ↦ (a.factorial : ℂ)⁻¹ * iteratedDeriv a g 0) * f ^ a from rfl,
        TauCeti.taylorSeries_mul analyticAt_const (hf.pow a),
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hf a]
  rw [hgf_split, TauCeti.taylorSeries_add hP_comp_an hrem_an, map_add, hRf_tcoeff, add_zero]
  rw [PowerSeries.coeff_subst_eq_sum_range (TauCeti.taylorSeries g 0) htf0 n]
  rw [hPf_ts, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hgk : PowerSeries.coeff k (TauCeti.taylorSeries g 0) =
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0 := by
    have hP_an_rem : AnalyticAt ℂ (fun z ↦ z ^ (n + 1) * R z) 0 :=
      (analyticAt_id.pow (n + 1)).mul hR_an
    have hg_ts := congrArg (PowerSeries.coeff k)
      (by rw [hg_split, TauCeti.taylorSeries_add hP_an hP_an_rem] :
        TauCeti.taylorSeries g 0 = TauCeti.taylorSeries P 0 +
          TauCeti.taylorSeries (fun z ↦ z ^ (n + 1) * R z) 0)
    rw [map_add, hR_tcoeff k hk, add_zero, hP_ts, map_sum] at hg_ts
    have hterm_c : ∀ i ∈ Finset.range (n + 1),
        PowerSeries.coeff k (PowerSeries.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) *
          PowerSeries.X ^ i) =
          if k = i then (i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0 else 0 := fun i _ ↦ by
      rw [PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hterm_c, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun hc ↦ absurd hk hc] at hg_ts
    exact hg_ts
  rw [hgk, smul_eq_mul, PowerSeries.coeff_C_mul]

/-! ### 2. Complex Radial Function `S`, Polar Implicit Function `Rc`, and Area Expansion -/

private noncomputable def hPsiSeries (c : ℕ × ℕ → ℂ) (ζ w : ℂ) : ℂ :=
  ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
      ζ ^ (β.1.1 + β.1.2 - 3)

private noncomputable def hWSeries (c : ℕ × ℕ → ℂ) (ζ w : ℂ) : ℂ :=
  (1 + ζ * hPsiSeries c ζ w) ^ (2⁻¹ : ℂ)

private noncomputable def hSSeries (c : ℕ × ℕ → ℂ) (ζ w : ℂ) : ℂ :=
  ζ * hWSeries c ζ w

private lemma hPsiSeries_term_norm_le {c : ℕ × ℕ → ℂ} {r δ : ℝ} (hδ : 0 < δ)
    (hδr : 2 * δ ≤ r) {ζ w : ℂ} (hζ : ‖ζ‖ ≤ δ) (hw1 : (2 : ℝ)⁻¹ ≤ ‖w‖) (hw2 : ‖w‖ ≤ 2)
    (β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
        ζ ^ (β.1.1 + β.1.2 - 3)‖ ≤
      (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * δ⁻¹ ^ 3 := by
  have hw_inv : ‖w⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by positivity) hw1).trans_eq (by norm_num)
  have h3 : 3 ≤ β.1.1 + β.1.2 := β.2
  have hpow : ‖w‖ ^ β.1.1 * ‖w⁻¹‖ ^ β.1.2 ≤ 2 ^ (β.1.1 + β.1.2) := by
    rw [pow_add]; exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw2 _)
      (pow_le_pow_left₀ (norm_nonneg w⁻¹) hw_inv _) (by positivity) (by positivity)
  have hζ_pow : ‖ζ‖ ^ (β.1.1 + β.1.2 - 3) ≤ δ ^ (β.1.1 + β.1.2 - 3) :=
    pow_le_pow_left₀ (norm_nonneg ζ) hζ _
  have hδ_eq : δ ^ (β.1.1 + β.1.2 - 3) = δ ^ (β.1.1 + β.1.2) * δ⁻¹ ^ 3 := by
    have hadd : δ ^ (β.1.1 + β.1.2 - 3) * δ ^ 3 = δ ^ (β.1.1 + β.1.2) := by
      rw [← pow_add, Nat.sub_add_cancel h3]
    calc
      δ ^ (β.1.1 + β.1.2 - 3) = (δ ^ (β.1.1 + β.1.2 - 3) * δ ^ 3) * (δ⁻¹ ^ 3) := by
        rw [inv_pow]; field_simp [hδ.ne']
      _ = δ ^ (β.1.1 + β.1.2) * δ⁻¹ ^ 3 := by rw [hadd]
  have h2δ : (2 : ℝ) ^ (β.1.1 + β.1.2) * δ ^ (β.1.1 + β.1.2) ≤ r ^ (β.1.1 + β.1.2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hδr _
  have hnorm_pi : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  simp only [norm_mul, norm_pow, hnorm_pi]
  calc
    (2 * Real.pi)⁻¹ * ‖c β.1‖ * ‖w‖ ^ β.1.1 * ‖w⁻¹‖ ^ β.1.2 * ‖ζ‖ ^ (β.1.1 + β.1.2 - 3)
      ≤ (2 * Real.pi)⁻¹ * ‖c β.1‖ * 2 ^ (β.1.1 + β.1.2) * δ ^ (β.1.1 + β.1.2 - 3) := by
        rw [mul_assoc ((2 * Real.pi)⁻¹ * ‖c β.1‖)]; gcongr
    _ = (2 * Real.pi)⁻¹ * ‖c β.1‖ * (2 ^ (β.1.1 + β.1.2) * δ ^ (β.1.1 + β.1.2)) * δ⁻¹ ^ 3 := by
        rw [hδ_eq]; ring
    _ ≤ (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * δ⁻¹ ^ 3 := by
        rw [mul_assoc (2 * Real.pi)⁻¹]; gcongr

private lemma summable_hPsiSeries {c : ℕ × ℕ → ℂ} {r δ : ℝ} (hδ : 0 < δ) (hδr : 2 * δ ≤ r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    {ζ w : ℂ} (hζ : ‖ζ‖ ≤ δ) (hw1 : (2 : ℝ)⁻¹ ≤ ‖w‖) (hw2 : ‖w‖ ≤ 2) :
    Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
        ζ ^ (β.1.1 + β.1.2 - 3) := by
  have hC : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * δ⁻¹ ^ 3 :=
    (hconv.mul_left _).mul_right _
  exact .of_norm_bounded hC fun β ↦ hPsiSeries_term_norm_le hδ hδr hζ hw1 hw2 β

private lemma exists_norm_hPsiSeries_le {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ Metric.closedBall (0 : ℂ) (r / 4),
      ∀ w ∈ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}, ‖hPsiSeries c ζ w‖ ≤ M := by
  let δ₀ : ℝ := r / 4
  have hδ₀ : 0 < δ₀ := by positivity
  have hδ₀r : 2 * δ₀ ≤ r := by dsimp [δ₀]; linarith
  let M : ℝ := (2 * Real.pi)⁻¹ *
    (∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * δ₀⁻¹ ^ 3
  refine ⟨M, mul_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
    (by positivity), fun ζ hζ w hw ↦ ?_⟩
  have hζ_le : ‖ζ‖ ≤ δ₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
  have hw1 : (2 : ℝ)⁻¹ ≤ ‖w‖ := le_trans (by norm_num) hw.1.le
  have hw2 : ‖w‖ ≤ 2 := hw.2.le
  have hsum := summable_hPsiSeries hδ₀ hδ₀r hconv hζ_le hw1 hw2
  have hB : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * δ₀⁻¹ ^ 3 :=
    (hconv.mul_left _).mul_right _
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  calc
    ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
          ζ ^ (β.1.1 + β.1.2 - 3)‖
      ≤ ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * δ₀⁻¹ ^ 3 :=
        hsum.norm.tsum_le_tsum (fun β ↦ hPsiSeries_term_norm_le hδ₀ hδ₀r hζ_le hw1 hw2 β) hB
    _ = M := by
      dsimp [M]
      rw [tsum_mul_right, tsum_mul_left]

private lemma hComplexSeries_polar_eq {c : ℕ × ℕ → ℂ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hδr : 2 * δ ≤ r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    {ζ w : ℂ} (hζ : ‖ζ‖ ≤ δ) (hw1 : (2 : ℝ)⁻¹ ≤ ‖w‖) (hw2 : ‖w‖ ≤ 2) :
    (((2 * Real.pi : ℝ) : ℂ) * (ζ * w) * (ζ * w⁻¹) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (ζ * w) ^ β.1.1 * (ζ * w⁻¹) ^ β.1.2) / ((2 * Real.pi : ℝ) : ℂ) =
      ζ ^ 2 * (1 + ζ * hPsiSeries c ζ w) := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hw1)
  have hzw1 : ‖ζ * w‖ ≤ r := by
    rw [norm_mul]; exact (mul_le_mul hζ hw2 (norm_nonneg w) hδ.le).trans (by linarith)
  have hzw2 : ‖ζ * w⁻¹‖ ≤ r := by
    rw [norm_mul, norm_inv]
    have hw_inv : ‖w‖⁻¹ ≤ 2 := (inv_anti₀ (by positivity) hw1).trans_eq (by norm_num)
    exact (mul_le_mul hζ hw_inv (by positivity) hδ.le).trans (by linarith)
  have hsumH : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      c β.1 * (ζ * w) ^ β.1.1 * (ζ * w⁻¹) ^ β.1.2 := by
    refine .of_norm_bounded hconv fun β ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc, pow_add]
    gcongr
  have hsumP := summable_hPsiSeries hδ hδr hconv hζ hw1 hw2
  rw [add_div, mul_assoc ((2 * Real.pi : ℝ) : ℂ), mul_div_cancel_left₀ _ hpi,
    show (ζ * w) * (ζ * w⁻¹) = ζ ^ 2 by rw [mul_mul_mul_comm, mul_inv_cancel₀ hw0, mul_one, sq]]
  rw [hPsiSeries]
  have htsum_mul1 :
      (∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (ζ * w) ^ β.1.1 * (ζ * w⁻¹) ^ β.1.2) / ((2 * Real.pi : ℝ) : ℂ) =
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (c β.1 * (ζ * w) ^ β.1.1 * (ζ * w⁻¹) ^ β.1.2) := by
    rw [div_eq_inv_mul, ← hsumH.tsum_mul_left]
  have htsum_mul2 :
      ζ ^ 2 * (ζ * ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
            ζ ^ (β.1.1 + β.1.2 - 3)) =
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          ζ ^ 2 * (ζ * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
            ζ ^ (β.1.1 + β.1.2 - 3))) := by
    rw [← hsumP.tsum_mul_left, ← (hsumP.mul_left ζ).tsum_mul_left]
  rw [htsum_mul1, mul_add, mul_one, htsum_mul2]
  congr 1
  refine tsum_congr fun β ↦ ?_
  have h3 : 3 ≤ β.1.1 + β.1.2 := β.2
  have hζ_pow : ζ ^ 2 * (ζ * ζ ^ (β.1.1 + β.1.2 - 3)) = ζ ^ (β.1.1 + β.1.2) := by
    rw [← pow_succ', ← pow_add, show 2 + (β.1.1 + β.1.2 - 3 + 1) = β.1.1 + β.1.2 by omega]
  calc
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (c β.1 * (ζ * w) ^ β.1.1 * (ζ * w⁻¹) ^ β.1.2)
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
          (ζ ^ β.1.1 * ζ ^ β.1.2) := by rw [mul_pow, mul_pow]; ring
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
          ζ ^ (β.1.1 + β.1.2) := by rw [pow_add]
    _ = ζ ^ 2 * (ζ * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
          ζ ^ (β.1.1 + β.1.2 - 3))) := by rw [← hζ_pow]; ring

private lemma hPsiSeries_neg_neg (c : ℕ × ℕ → ℂ) (ζ w : ℂ) :
    hPsiSeries c (-ζ) (-w) = -hPsiSeries c ζ w := by
  dsimp only [hPsiSeries]
  rw [← tsum_neg]
  refine tsum_congr fun β ↦ ?_
  have h3 : 3 ≤ β.1.1 + β.1.2 := β.2
  have hinv : (-w)⁻¹ = -(w⁻¹) := inv_neg
  have hneg : (-1 : ℂ) ^ β.1.1 * (-1 : ℂ) ^ β.1.2 * (-1 : ℂ) ^ (β.1.1 + β.1.2 - 3) = -1 := by
    rw [← pow_add, ← pow_add,
      show β.1.1 + β.1.2 + (β.1.1 + β.1.2 - 3) = 2 * (β.1.1 + β.1.2 - 2) + 1 by omega,
      pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  calc
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * (-w) ^ β.1.1 * (-w)⁻¹ ^ β.1.2 *
        (-ζ) ^ (β.1.1 + β.1.2 - 3)
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * ((-1) ^ β.1.1 * w ^ β.1.1) *
          ((-1) ^ β.1.2 * w⁻¹ ^ β.1.2) *
          ((-1) ^ (β.1.1 + β.1.2 - 3) * ζ ^ (β.1.1 + β.1.2 - 3)) := by
        rw [hinv, neg_eq_neg_one_mul w, neg_eq_neg_one_mul w⁻¹, neg_eq_neg_one_mul ζ,
          mul_pow, mul_pow, mul_pow]
    _ = (((-1 : ℂ) ^ β.1.1 * (-1 : ℂ) ^ β.1.2 * (-1 : ℂ) ^ (β.1.1 + β.1.2 - 3)) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
            ζ ^ (β.1.1 + β.1.2 - 3))) := by ring
    _ = -(((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
          ζ ^ (β.1.1 + β.1.2 - 3)) := by rw [hneg, neg_one_mul]

private lemma hSSeries_neg_neg (c : ℕ × ℕ → ℂ) (ζ w : ℂ) :
    hSSeries c (-ζ) (-w) = -hSSeries c ζ w := by
  simp only [hSSeries, hWSeries, hPsiSeries_neg_neg, neg_mul, mul_neg, neg_neg]

private lemma analyticOnNhd_hPsiSeries {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ ↦ hPsiSeries c q.1 q.2)
      (Metric.ball (0 : ℂ) (r / 4) ×ˢ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}) := by
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : 2 * δ ≤ r := by dsimp [δ]; linarith
  let W : Set ℂ := {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let F : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} → ℂ × ℂ → ℂ := fun β q ↦
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * q.2 ^ β.1.1 * q.2⁻¹ ^ β.1.2 * q.1 ^ (β.1.1 + β.1.2 - 3)
  let B : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} → ℝ := fun β ↦
    (2 * Real.pi)⁻¹ * (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * δ⁻¹ ^ 3
  have hB : Summable B := (hconv.mul_left _).mul_right _
  have hF_le : ∀ β (q : ℂ × ℂ), q ∈ Metric.ball (0 : ℂ) δ ×ˢ W → ‖F β q‖ ≤ B β := fun β q hq ↦ by
    have hq1 : ‖q.1‖ ≤ δ :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hq.1 : ‖q.1‖ < δ).le
    have hq21 : (2 : ℝ)⁻¹ ≤ ‖q.2‖ := le_trans (by norm_num) hq.2.1.le
    exact hPsiSeries_term_norm_le hδ hδr hq1 hq21 hq.2.2.le β
  have hF_diff : ∀ β, DifferentiableOn ℂ (F β) (Metric.ball (0 : ℂ) δ ×ˢ W) := fun β q hq ↦ by
    have hq2_ne : q.2 ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hq.2.1)
    exact ((((differentiableAt_const _).mul (differentiableAt_snd.pow β.1.1)).mul
      ((differentiableAt_snd.inv hq2_ne).pow β.1.2)).mul
      (differentiableAt_fst.pow _)).differentiableWithinAt
  have hΨ_cont : ContinuousOn (fun q : ℂ × ℂ ↦ hPsiSeries c q.1 q.2)
      (Metric.ball (0 : ℂ) δ ×ˢ W) :=
    continuousOn_tsum (fun β ↦ (hF_diff β).continuousOn) hB hF_le
  refine analyticOnNhd_prod_of_differentiableAt_slices hΨ_cont Metric.isOpen_ball hW_open ?_ ?_
  · intro z hz w hw
    have hzd : DifferentiableOn ℂ (fun ζ : ℂ ↦ ∑' β, F β (ζ, w)) (Metric.ball 0 δ) := by
      refine differentiableOn_tsum_of_summable_norm hB (fun β ζ _ ↦ ?_) Metric.isOpen_ball
        fun β ζ hζ ↦ hF_le β (ζ, w) ⟨hζ, hw⟩
      have hd : DifferentiableAt ℂ (fun x : ℂ ↦
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2) *
            x ^ (β.1.1 + β.1.2 - 3)) ζ :=
        (differentiableAt_const _).mul (differentiableAt_id.pow _)
      exact hd.differentiableWithinAt
    exact hzd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  · intro z hz w hw
    have hwd : DifferentiableOn ℂ (fun w' : ℂ ↦ ∑' β, F β (z, w')) W := by
      refine differentiableOn_tsum_of_summable_norm hB (fun β w' hw' ↦ ?_) hW_open
        fun β w' hw' ↦ hF_le β (z, w') ⟨hz, hw'⟩
      have hw'_ne : w' ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hw'.1)
      have hd : DifferentiableAt ℂ (fun x : ℂ ↦
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * x ^ β.1.1 * x⁻¹ ^ β.1.2 *
            z ^ (β.1.1 + β.1.2 - 3)) w' :=
        ((((differentiableAt_const _).mul (differentiableAt_id.pow _)).mul
          ((differentiableAt_id.inv hw'_ne).pow _)).mul (differentiableAt_const _))
      exact hd.differentiableWithinAt
    exact hwd.differentiableAt (hW_open.mem_nhds hw)

private lemma real_of_hSSeries_real_unit {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδr : 2 * δ ≤ r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2)
    {R θ : ℝ} (hR : |R| ≤ δ) (hR_lt : |R| * Real.sqrt 2 < r)
    (hPsi_lt : ‖(R : ℂ) * hPsiSeries c R (Complex.exp (θ * Complex.I))‖ < 1 / 2) :
    (hSSeries c R (Complex.exp (θ * Complex.I))).im = 0 ∧
    ((hSSeries c R (Complex.exp (θ * Complex.I))).re ^ 2 =
      H (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ) / (2 * Real.pi)) := by
  let w : ℂ := Complex.exp (θ * Complex.I)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hw_inv : w⁻¹ = Complex.exp (-θ * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; ring
  let p : ℝ × ℝ := (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ)
  have hp_ball : p ∈ Metric.ball (0 : ℝ × ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    have hp1 : ‖p.1‖ ≤ Real.sqrt 2 * |R| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ)
    have hp2 : ‖p.2‖ ≤ Real.sqrt 2 * |R| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one θ)
    rw [mul_comm] at hR_lt
    exact ⟨hp1.trans_lt hR_lt, hp2.trans_lt hR_lt⟩
  have htc : toComplexCoords p = ((R : ℂ) * w, (R : ℂ) * w⁻¹) := by
    rw [toComplexCoords_def, hw_inv]
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
    refine Prod.ext ?_ ?_
    · dsimp only [p, w]
      rw [Complex.exp_mul_I]
      push_cast; field_simp [hs2]
    · dsimp only [p]
      rw [show (-θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; field_simp [hs2]; ring
  have hC_eq : (((2 * Real.pi : ℝ) : ℂ) * ((R : ℂ) * w) * ((R : ℂ) * w⁻¹) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * ((R : ℂ) * w) ^ β.1.1 * ((R : ℂ) * w⁻¹) ^ β.1.2) /
      ((2 * Real.pi : ℝ) : ℂ) = ((H p / (2 * Real.pi) : ℝ) : ℂ) := by
    have hHp := hH p hp_ball
    rw [H2_real_eq p, htc] at hHp
    rw [← hHp]
    push_cast; rfl
  have hpolar := hComplexSeries_polar_eq hr hδ hδr hconv
    (show ‖(R : ℂ)‖ ≤ δ by simpa [Complex.norm_real] using hR)
    (by rw [hw_norm]; norm_num) (by rw [hw_norm]; norm_num)
  rw [hC_eq] at hpolar
  let Z : ℂ := 1 + (R : ℂ) * hPsiSeries c R w
  have hZ_norm : ‖Z - 1‖ < 1 / 2 := by simpa [Z] using hPsi_lt
  have hZ_im : Z.im = 0 ∨ R = 0 := by
    by_cases hR0 : R = 0
    · exact Or.inr hR0
    · left
      have hsq : ((R : ℂ) ^ 2 * Z).im = 0 := by
        rw [← hpolar, Complex.ofReal_im]
      have hR2 : ((R : ℂ) ^ 2 * Z).im = R ^ 2 * Z.im := by
        rw [show (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
      have hR2_pos : R ^ 2 ≠ 0 := pow_ne_zero 2 hR0
      rw [hR2] at hsq
      exact (mul_eq_zero.mp hsq).resolve_left hR2_pos
  have hW_im : (hWSeries c R w).im = 0 ∨ R = 0 := by
    rcases hZ_im with hZ0 | hR0
    · left
      have hZ_re : 0 ≤ Z.re := by
        have h1 : |Z.re - 1| ≤ ‖Z - 1‖ := Complex.abs_re_le_norm (Z - 1)
        have h1' : -(1 / 2 : ℝ) < Z.re - 1 := (abs_lt.mp (h1.trans_lt hZ_norm)).1
        linarith
      have hZ_eq : Z = (Z.re : ℂ) := Complex.ext rfl (by simp [hZ0])
      change (Z ^ (2⁻¹ : ℂ)).im = 0
      rw [hZ_eq, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hZ_re (2⁻¹ : ℝ), Complex.ofReal_im]
    · exact Or.inr hR0
  have hS_im : (hSSeries c R w).im = 0 := by
    rcases hW_im with hW0 | hR0
    · simp [hSSeries, Complex.mul_im, hW0]
    · simp [hSSeries, hR0]
  have hS_sq : hSSeries c R w ^ 2 = ((H p / (2 * Real.pi) : ℝ) : ℂ) := by
    calc
      hSSeries c R w ^ 2 = (R : ℂ) ^ 2 * (Z ^ (2⁻¹ : ℂ)) ^ 2 := by
        dsimp only [hSSeries, hWSeries, Z]; ring
      _ = (R : ℂ) ^ 2 * Z := by
        rw [show (2⁻¹ : ℂ) = (((2 : ℕ) : ℂ)⁻¹) by norm_num,
          Complex.cpow_nat_inv_pow Z two_ne_zero]
      _ = ((H p / (2 * Real.pi) : ℝ) : ℂ) := hpolar.symm
  have hS_re_sq : (((hSSeries c R w).re ^ 2 : ℝ) : ℂ) = ((H p / (2 * Real.pi) : ℝ) : ℂ) := by
    have hS_eq : ((hSSeries c R w).re : ℂ) = hSSeries c R w := Complex.ext rfl (by simp [hS_im])
    rw [Complex.ofReal_pow, hS_eq, hS_sq]
  exact ⟨hS_im, Complex.ofReal_injective hS_re_sq⟩

private lemma hSSeries_analyticOnNhd {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ 4 * δ₁ ≤ r ∧ δ₁ * Real.sqrt 2 < r ∧
      (∀ ζ ∈ Metric.closedBall (0 : ℂ) δ₁, ∀ w ∈ {w : ℂ | 5 / 6 ≤ ‖w‖ ∧ ‖w‖ ≤ 6 / 5},
        ‖ζ * hPsiSeries c ζ w‖ ≤ 1 / 4) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × ℂ ↦ hSSeries c q.1 q.2)
        (Metric.ball (0 : ℂ) δ₁ ×ˢ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}) ∧
      (∀ w ∈ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2},
        hSSeries c 0 w = 0 ∧ deriv (fun ζ ↦ hSSeries c ζ w) 0 = 1) := by
  let W : Set ℂ := {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}
  let δ₀ : ℝ := r / 4
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  obtain ⟨M_Psi, hM_nn, hPsi_bound⟩ := exists_norm_hPsiSeries_le hr hconv
  let δ₁ : ℝ := min (δ₀ / 2) ((4 * (M_Psi + 1))⁻¹)
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ₀) (inv_pos.mpr (by linarith))
  have hδ₁_le : δ₁ ≤ δ₀ := (min_le_left _ _).trans (half_le_self hδ₀.le)
  have h4δ₁ : 4 * δ₁ ≤ r := by dsimp [δ₀] at hδ₁_le; linarith
  have hs2 : δ₁ * Real.sqrt 2 < r := by
    have hs2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
    nlinarith
  have hM_mul : δ₁ * M_Psi ≤ 1 / 4 := by
    have h1 : δ₁ ≤ (4 * (M_Psi + 1))⁻¹ := min_le_right _ _
    have h2 : δ₁ * (M_Psi + 1) ≤ 1 / 4 := by
      have hne : M_Psi + 1 ≠ 0 := by linarith
      calc
        δ₁ * (M_Psi + 1) ≤ (4 * (M_Psi + 1))⁻¹ * (M_Psi + 1) := by gcongr
        _ = 1 / 4 := by field_simp [hne]
    exact (mul_le_mul_of_nonneg_left (by linarith) hδ₁.le).trans h2
  have hPsi_an := analyticOnNhd_hPsiSeries hr hconv
  refine ⟨δ₁, hδ₁, h4δ₁, hs2, fun ζ hζ w hw ↦ ?_, fun q hq ↦ ?_, fun w hw ↦ ?_⟩
  · have hζ_ball : ζ ∈ Metric.closedBall (0 : ℂ) δ₀ :=
      Metric.closedBall_subset_closedBall hδ₁_le hζ
    have hwW : w ∈ W := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hζ_le : ‖ζ‖ ≤ δ₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    rw [norm_mul]
    exact (mul_le_mul hζ_le (hPsi_bound ζ hζ_ball w hwW) (norm_nonneg _) hδ₁.le).trans hM_mul
  · have hq1 : q.1 ∈ Metric.ball (0 : ℂ) δ₀ := Metric.ball_subset_ball hδ₁_le hq.1
    have hZ_an : AnalyticAt ℂ (fun q' : ℂ × ℂ ↦ 1 + q'.1 * hPsiSeries c q'.1 q'.2) q :=
      analyticAt_const.add (analyticAt_fst.mul (hPsi_an q ⟨hq1, hq.2⟩))
    have hZ_slit : 1 + q.1 * hPsiSeries c q.1 q.2 ∈ Complex.slitPlane := by
      have hq1_le : ‖q.1‖ ≤ δ₁ :=
        (by simpa [Metric.mem_ball, dist_zero_right] using hq.1 : ‖q.1‖ < δ₁).le
      have hq1_bound : ‖q.1 * hPsiSeries c q.1 q.2‖ ≤ 1 / 4 := by
        rw [norm_mul]
        exact (mul_le_mul hq1_le (hPsi_bound q.1 (Metric.ball_subset_closedBall hq1) q.2 hq.2)
          (norm_nonneg _) hδ₁.le).trans hM_mul
      have hre : 0 < (1 + q.1 * hPsiSeries c q.1 q.2).re := by
        have := (abs_le.mp ((Complex.abs_re_le_norm _).trans hq1_bound)).1
        simp only [Complex.add_re, Complex.one_re]; linarith
      exact Or.inl hre
    exact analyticAt_fst.mul (hZ_an.cpow analyticAt_const hZ_slit)
  · have hW_val : hWSeries c 0 w = 1 := by simp [hWSeries]
    have hS_eq : hSSeries c 0 w = 0 := by simp [hSSeries]
    have hW_an : AnalyticAt ℂ (fun ζ ↦ hWSeries c ζ w) 0 := by
      have hPsi_0 : AnalyticAt ℂ (fun ζ ↦ hPsiSeries c ζ w) 0 :=
        AnalyticAt.comp_of_eq (g := fun q : ℂ × ℂ ↦ hPsiSeries c q.1 q.2)
          (hPsi_an (0, w) ⟨Metric.mem_ball_self hδ₀, hw⟩)
          ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).prod (analyticAt_const (v := w))) rfl
      have hZ0 : AnalyticAt ℂ (fun ζ ↦ 1 + ζ * hPsiSeries c ζ w) 0 :=
        analyticAt_const.add (analyticAt_id.mul hPsi_0)
      exact hZ0.cpow analyticAt_const (by simp)
    have hd : HasDerivAt (fun ζ ↦ ζ * hWSeries c ζ w) (1 * hWSeries c 0 w + 0 * _) 0 :=
      (hasDerivAt_id 0).mul hW_an.differentiableAt.hasDerivAt
    refine ⟨hS_eq, ?_⟩
    simpa [hSSeries, hW_val] using hd.deriv

private lemma exists_complex_polar_inverse {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) :
    ∃ (Rc : ℂ → ℂ → ℂ) (ρ₀ δ₂ : ℝ),
      0 < ρ₀ ∧ 0 < δ₂ ∧ 4 * δ₂ ≤ r ∧ δ₂ * Real.sqrt 2 < r ∧
      (∀ ζ ∈ Metric.closedBall (0 : ℂ) δ₂, ∀ w ∈ {w : ℂ | 5 / 6 ≤ ‖w‖ ∧ ‖w‖ ≤ 6 / 5},
        ‖ζ * hPsiSeries c ζ w‖ ≤ 1 / 4) ∧
      (∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
        Rc ρ w ∈ Metric.ball (0 : ℂ) δ₂ ∧ hSSeries c (Rc ρ w) w = ρ ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ρ, w) ∧
        Rc (-ρ) (-w) = -Rc ρ w) ∧
      (∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
        Rc 0 w = 0 ∧ deriv (fun ρ ↦ Rc ρ w) 0 = 1) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) δ₂, ∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀,
        ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
        hSSeries c ζ w = ρ → ζ = Rc ρ w) := by
  classical
  obtain ⟨δ₁, hδ₁, h4δ₁, hs2_1, hPsi_14, hS_an, hS0⟩ := hSSeries_analyticOnNhd hr hconv
  let W : Set ℂ := {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}
  let W₁ : Set ℂ := {w : ℂ | 5 / 6 ≤ ‖w‖ ∧ ‖w‖ ≤ 6 / 5}
  let W₀ : Set ℂ := {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5}
  have hS_bound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (δ₁ / 2), ∀ w ∈ W₁,
      ‖hSSeries c ζ w - ζ‖ ≤ (δ₁ / 2) * (1 / 4) := fun ζ hζ w hw ↦ by
    have hζ_mem : ζ ∈ Metric.closedBall (0 : ℂ) δ₁ :=
      Metric.closedBall_subset_closedBall (half_le_self hδ₁.le) hζ
    have hζ_le : ‖ζ‖ ≤ δ₁ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hZ_norm : ‖1 + ζ * hPsiSeries c ζ w - 1‖ ≤ 1 / 4 := by
      simpa using hPsi_14 ζ hζ_mem w hw
    have hW_sub : ‖hWSeries c ζ w - 1‖ ≤ 1 / 4 := by
      let Z : ℂ := 1 + ζ * hPsiSeries c ζ w
      have h1Z : ‖Z - 1‖ ≤ 1 / 4 := hZ_norm
      have hW_ne : hWSeries c ζ w + 1 ≠ 0 := by
        intro h0
        have hW_eq : hWSeries c ζ w = -1 := eq_neg_of_add_eq_zero_left h0
        have hZ1 : Z = 1 := by
          have hpow := congrArg (· ^ 2) hW_eq
          dsimp only [hWSeries] at hpow
          rw [show (2⁻¹ : ℂ) = (((2 : ℕ) : ℂ)⁻¹) by norm_num,
            Complex.cpow_nat_inv_pow Z two_ne_zero] at hpow
          simpa using hpow
        have hW_one : hWSeries c ζ w = 1 := by
          simp [hWSeries, show 1 + ζ * hPsiSeries c ζ w = Z from rfl, hZ1]
        rw [hW_one] at hW_eq; norm_num at hW_eq
      have hre : 0 ≤ (hWSeries c ζ w).re := by
        have hZ_re : 0 < Z.re := by
          have := (abs_le.mp ((Complex.abs_re_le_norm (Z - 1)).trans h1Z)).1
          simp only [Complex.sub_re, Complex.one_re] at this; linarith
        have harg : |Z.arg| < Real.pi / 2 :=
          Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZ_re)
        have hZ_ne : Z ≠ 0 := by
          intro h0; rw [h0, Complex.zero_re] at hZ_re; exact lt_irrefl 0 hZ_re
        dsimp only [hWSeries]
        rw [Complex.cpow_def_of_ne_zero hZ_ne, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
          Complex.exp_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
        have hcos : 0 ≤ Real.cos (Complex.log Z * ((2⁻¹ : ℝ) : ℂ)).im := by
          have him : (Complex.log Z * ((2⁻¹ : ℝ) : ℂ)).im = Z.arg / 2 := by
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
              Complex.log_im]
            ring
          rw [him]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_lt.mp harg).1, Real.pi_pos],
            by linarith [(abs_lt.mp harg).2, Real.pi_pos]⟩
        exact mul_nonneg (Real.exp_pos _).le hcos
      have hW_ge : 1 ≤ ‖hWSeries c ζ w + 1‖ := by
        have hre1 : 1 ≤ (hWSeries c ζ w + 1).re := by simp [hre]
        exact hre1.trans (Complex.re_le_norm _)
      have hsq : (hWSeries c ζ w - 1) * (hWSeries c ζ w + 1) = Z - 1 := by
        have hW2 : hWSeries c ζ w ^ 2 = Z := by
          dsimp only [hWSeries]
          rw [show (2⁻¹ : ℂ) = (((2 : ℕ) : ℂ)⁻¹) by norm_num,
            Complex.cpow_nat_inv_pow Z two_ne_zero]
        linear_combination hW2
      have hdiv : hWSeries c ζ w - 1 = (Z - 1) / (hWSeries c ζ w + 1) :=
        eq_div_of_mul_eq hW_ne hsq
      rw [hdiv, norm_div]
      exact (div_le_self (norm_nonneg _) hW_ge).trans h1Z
    calc
      ‖hSSeries c ζ w - ζ‖ = ‖ζ‖ * ‖hWSeries c ζ w - 1‖ := by
        rw [← norm_mul]; congr 1; simp [hSSeries, mul_sub]
      _ ≤ (δ₁ / 2) * (1 / 4) := by gcongr
  let F : ℂ → ℂ → ℂ → ℂ := fun ρ w ζ ↦ ρ + (ζ - hSSeries c ζ w)
  have hF_diff : ∀ w ∈ W₁, DifferentiableOn ℂ (fun ζ ↦ ζ - hSSeries c ζ w)
      (Metric.ball (0 : ℂ) δ₁) := fun w hw ζ hζ ↦ by
    have hwW : w ∈ W := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hcomp : AnalyticAt ℂ (fun z : ℂ ↦ hSSeries c z w) ζ :=
      AnalyticAt.comp_of_eq (g := fun q : ℂ × ℂ ↦ hSSeries c q.1 q.2) (hS_an (ζ, w) ⟨hζ, hwW⟩)
        ((analyticAt_id (𝕜 := ℂ) (z := ζ)).prod (analyticAt_const (v := w))) rfl
    exact (differentiableAt_id.sub hcomp.differentiableAt).differentiableWithinAt
  have hsub_ball : Metric.closedBall (0 : ℂ) (2 * (δ₁ / 4)) ⊆ Metric.ball (0 : ℂ) δ₁ := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  have hF_deriv : ∀ w ∈ W₁, ∀ ζ ∈ Metric.ball (0 : ℂ) (δ₁ / 4),
      ‖deriv (fun z ↦ z - hSSeries c z w) ζ‖ ≤ (1 / 2 : ℝ) := fun w hw ζ hζ ↦ by
    have hM : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * (δ₁ / 4)),
        ‖z - hSSeries c z w‖ ≤ (δ₁ / 2) * (1 / 4) := fun z hz ↦ by
      rw [norm_sub_rev]
      exact hS_bound z (by simpa [show 2 * (δ₁ / 4) = δ₁ / 2 by ring] using hz) w hw
    have hle := TauCeti.norm_deriv_le_of_forall_mem_closedBall_two_mul_norm_le (hF_diff w hw)
      (by positivity : 0 < δ₁ / 4) hsub_ball hM hζ
    have heq : ((δ₁ / 2) * (1 / 4)) / (δ₁ / 4) = (1 / 2 : ℝ) := by field_simp [hδ₁.ne']
    exact hle.trans_eq heq
  let δ₂ : ℝ := δ₁ / 8
  let ρ₀ : ℝ := δ₂ / 4
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hδ₂_sub : Metric.closedBall (0 : ℂ) δ₂ ⊆ Metric.ball (0 : ℂ) (δ₁ / 4) := fun z hz ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Metric.mem_ball, dist_zero_right]; dsimp [δ₂] at hz; linarith
  have hF_lip : ∀ ρ w, w ∈ W₁ →
      LipschitzOnWith (1 / 2 : ℝ≥0) (F ρ w) (Metric.closedBall (0 : ℂ) δ₂) := fun ρ w hw ↦ by
    have hM : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * (δ₁ / 4)),
        ‖z - hSSeries c z w‖ ≤ (δ₁ / 2) * (1 / 4) := fun z hz ↦ by
      rw [norm_sub_rev]
      exact hS_bound z (by simpa [show 2 * (δ₁ / 4) = δ₁ / 2 by ring] using hz) w hw
    have hlip_g := TauCeti.lipschitzOnWith_of_forall_mem_closedBall_two_mul_norm_le
      Metric.isOpen_ball (hF_diff w hw) (by positivity : 0 < δ₁ / 4) hsub_ball hM
    have hnn : Real.toNNReal (((δ₁ / 2) * (1 / 4)) / (δ₁ / 4)) = (1 / 2 : ℝ≥0) := by
      rw [show ((δ₁ / 2) * (1 / 4)) / (δ₁ / 4) = (1 / 2 : ℝ) by field_simp [hδ₁.ne']]
      ext; norm_num
    rw [hnn] at hlip_g
    have hsub_lip := hlip_g.mono hδ₂_sub
    intro x hx y hy
    simpa [F, edist_add_left] using hsub_lip hx hy
  have hF_maps : ∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ W₁,
      MapsTo (F ρ w) (Metric.closedBall (0 : ℂ) δ₂) (Metric.ball (0 : ℂ) δ₂) :=
    fun ρ hρ w hw ζ hζ ↦ by
    have hρ_lt : ‖ρ‖ < ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hρ
    have hζ_le : ‖ζ‖ ≤ δ₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hF0 : F ρ w 0 = ρ := by simp [F, hS0 w ⟨by linarith [hw.1], by linarith [hw.2]⟩]
    have hdist : dist (F ρ w ζ) (F ρ w 0) ≤ (1 / 2 : ℝ) * dist ζ 0 := by
      simpa using (hF_lip ρ w hw).dist_le_mul ζ hζ 0 (Metric.mem_closedBall_self hδ₂.le)
    rw [hF0, dist_zero_right] at hdist
    simp only [Metric.mem_ball, dist_zero_right]
    have htri : ‖F ρ w ζ‖ ≤ ‖F ρ w ζ - ρ‖ + ‖ρ‖ := by
      simpa using norm_add_le (F ρ w ζ - ρ) ρ
    have htri' : ‖F ρ w ζ - ρ‖ ≤ (1 / 2 : ℝ) * ‖ζ‖ := by
      simpa [dist_eq_norm] using hdist
    dsimp [ρ₀] at hρ_lt
    linarith
  have hContr : ∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ W₁,
      ∃! ζ ∈ Metric.closedBall (0 : ℂ) δ₂, hSSeries c ζ w = ρ := fun ρ hρ w hw ↦ by
    have hmaps : MapsTo (F ρ w) (Metric.closedBall (0 : ℂ) δ₂) (Metric.closedBall (0 : ℂ) δ₂) :=
      (hF_maps ρ hρ w hw).mono_right Metric.ball_subset_closedBall
    have hcw : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict (F ρ w) _ _) :=
      ⟨by norm_num, (lipschitzOnWith_iff_restrict.mp (hF_lip ρ w hw))⟩
    obtain ⟨ζ, hζ_mem, hζ_fp, _⟩ := hcw.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete hmaps (Metric.mem_closedBall_self hδ₂.le)
      (by simp)
    have hfix_iff : ∀ z, F ρ w z = z ↔ hSSeries c z w = ρ := fun z ↦ by
      simp only [F]
      constructor <;> intro h
      · linear_combination -h
      · linear_combination -h
    refine ⟨ζ, ⟨hζ_mem, (hfix_iff ζ).mp hζ_fp⟩, fun z ⟨hz_mem, hz_eq⟩ ↦ ?_⟩
    have hfp_z : Function.IsFixedPt (hmaps.restrict (F ρ w) _ _) ⟨z, hz_mem⟩ :=
      Subtype.ext ((hfix_iff z).mpr hz_eq)
    have hfp_ζ : Function.IsFixedPt (hmaps.restrict (F ρ w) _ _) ⟨ζ, hζ_mem⟩ :=
      Subtype.ext hζ_fp
    exact congrArg Subtype.val (hcw.fixedPoint_unique' hfp_z hfp_ζ)
  let Rc : ℂ → ℂ → ℂ := fun ρ w ↦
    if h : ρ ∈ Metric.ball (0 : ℂ) ρ₀ ∧ w ∈ W₁ then Classical.choose (hContr ρ h.1 w h.2).exists
    else 0
  have hRc_spec : ∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ W₁,
      Rc ρ w ∈ Metric.ball (0 : ℂ) δ₂ ∧ hSSeries c (Rc ρ w) w = ρ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) δ₂, hSSeries c z w = ρ → z = Rc ρ w) := by
    intro ρ hρ w hw
    have huniq := hContr ρ hρ w hw
    have hc : Rc ρ w ∈ Metric.closedBall (0 : ℂ) δ₂ ∧ hSSeries c (Rc ρ w) w = ρ := by
      dsimp only [Rc]
      split_ifs with h
      · exact Classical.choose_spec (hContr ρ h.1 w h.2).exists
      · exact absurd ⟨hρ, hw⟩ h
    have hball : Rc ρ w ∈ Metric.ball (0 : ℂ) δ₂ := by
      have hfix : F ρ w (Rc ρ w) = Rc ρ w := by simp [F, hc.2]
      rw [← hfix]
      exact hF_maps ρ hρ w hw hc.1
    exact ⟨hball, hc.2, fun z hz hzeq ↦ huniq.unique ⟨hz, hzeq⟩ ⟨hc.1, hc.2⟩⟩
  refine ⟨Rc, ρ₀, δ₂, hρ₀, hδ₂, by dsimp [δ₂]; linarith, by
    have : δ₂ ≤ δ₁ := by dsimp [δ₂]; linarith
    nlinarith [Real.sqrt_pos.mpr zero_lt_two],
    fun ζ hζ w hw ↦ hPsi_14 ζ (Metric.closedBall_subset_closedBall (by dsimp [δ₂]; linarith) hζ)
      w hw,
    fun ρ hρ w hw ↦ ?_, fun w hw ↦ ?_, fun ζ hζ ρ hρ w hw heq ↦ ?_⟩
  · have hw1 : w ∈ W₁ := ⟨hw.1.le, hw.2.le⟩
    have hwW : w ∈ W := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    obtain ⟨hmem, heq, huniq⟩ := hRc_spec ρ hρ w hw1
    have hneg_ρ : -ρ ∈ Metric.ball (0 : ℂ) ρ₀ := by simpa using hρ
    have hneg_w : -w ∈ W₁ := by simpa [W₁, norm_neg] using hw1
    have hneg_mem : -Rc ρ w ∈ Metric.closedBall (0 : ℂ) δ₂ := by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using
        (by simpa [Metric.mem_ball, dist_zero_right] using hmem : ‖Rc ρ w‖ < δ₂).le
    have hneg_eq : hSSeries c (-Rc ρ w) (-w) = -ρ := by
      rw [hSSeries_neg_neg, heq]
    have hodd : Rc (-ρ) (-w) = -Rc ρ w :=
      (hRc_spec (-ρ) hneg_ρ (-w) hneg_w).2.2 (-Rc ρ w) hneg_mem hneg_eq |>.symm
    let G : (ℂ × ℂ) × ℂ → ℂ := fun ((ρ', w'), ζ) ↦ hSSeries c ζ w' - ρ'
    have hG_an : AnalyticAt ℂ G ((ρ, w), Rc ρ w) := by
      have hmem_1 : Rc ρ w ∈ Metric.ball (0 : ℂ) δ₁ :=
        Metric.ball_subset_ball (by dsimp [δ₂]; linarith) hmem
      have hS_at : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ hSSeries c q.1 q.2) (Rc ρ w, w) :=
        hS_an (Rc ρ w, w) ⟨hmem_1, hwW⟩
      have hmap : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ ↦ (p.2, p.1.2)) ((ρ, w), Rc ρ w) :=
        analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst)
      exact (hS_at.comp_of_eq hmap rfl).sub (analyticAt_fst.comp analyticAt_fst)
    have hG_deriv : deriv (fun ζ ↦ G ((ρ, w), ζ)) (Rc ρ w) ≠ 0 := by
      have hderiv_sub : deriv (fun z ↦ z - hSSeries c z w) (Rc ρ w) =
          1 - deriv (fun ζ ↦ hSSeries c ζ w) (Rc ρ w) := by
        have hdiff : DifferentiableAt ℂ (fun ζ ↦ hSSeries c ζ w) (Rc ρ w) :=
          (AnalyticAt.comp_of_eq (g := fun q : ℂ × ℂ ↦ hSSeries c q.1 q.2)
            (hS_an (Rc ρ w, w) ⟨Metric.ball_subset_ball (by dsimp [δ₂]; linarith) hmem, hwW⟩)
            ((analyticAt_id (𝕜 := ℂ) (z := Rc ρ w)).prod (analyticAt_const (v := w)))
            rfl).differentiableAt
        exact (hasDerivAt_id (Rc ρ w) |>.sub hdiff.hasDerivAt).deriv
      have hbd := hF_deriv w hw1 (Rc ρ w) (hδ₂_sub (Metric.ball_subset_closedBall hmem))
      rw [hderiv_sub] at hbd
      intro h0
      have h0' : deriv (fun ζ ↦ hSSeries c ζ w) (Rc ρ w) = 0 := by
        simpa [G, deriv_sub_const] using h0
      rw [h0', sub_zero, norm_one] at hbd
      norm_num at hbd
    obtain ⟨g, hg_an, hg0, hgev, _⟩ :=
      hG_an.exists_analyticAt_eventually_eq_zero_iff (by simp [G, heq]) hG_deriv
    have hW₀_open : IsOpen W₀ :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hball_nhds : (Metric.ball (0 : ℂ) ρ₀ ×ˢ W₀) ∈ 𝓝 (ρ, w) :=
      (Metric.isOpen_ball.prod hW₀_open).mem_nhds ⟨hρ, hw⟩
    have hg_ball : ∀ᶠ q in 𝓝 (ρ, w), g q ∈ Metric.ball (0 : ℂ) δ₂ :=
      hg_an.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hg0 ▸ hmem))
    have hcongr : Rc.uncurry =ᶠ[𝓝 (ρ, w)] g := by
      filter_upwards [hball_nhds, hgev, hg_ball] with q hq1 hq2 hq3
      exact (hRc_spec q.1 hq1.1 q.2 ⟨hq1.2.1.le, hq1.2.2.le⟩).2.2 (g q)
        (Metric.ball_subset_closedBall hq3) (sub_eq_zero.mp hq2) |>.symm
    exact ⟨hmem, heq, hg_an.congr hcongr.symm, hodd⟩
  · have hw1 : w ∈ W₁ := ⟨hw.1.le, hw.2.le⟩
    have hwW : w ∈ W := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hRc0 : Rc 0 w = 0 :=
      (hRc_spec 0 (Metric.mem_ball_self hρ₀) w hw1).2.2 0 (Metric.mem_closedBall_self hδ₂.le)
        (hS0 w hwW).1 |>.symm
    refine ⟨hRc0, ?_⟩
    have hRc_an : AnalyticAt ℂ (fun ρ ↦ Rc ρ w) 0 := by
      have h0 := hRc_spec 0 (Metric.mem_ball_self hρ₀) w hw1
      have hW₀_open : IsOpen W₀ :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have han_joint : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (0, w) := by
        let G : (ℂ × ℂ) × ℂ → ℂ := fun ((ρ', w'), ζ) ↦ hSSeries c ζ w' - ρ'
        have hG_an : AnalyticAt ℂ G ((0, w), (0 : ℂ)) :=
          ((hS_an (0, w) ⟨Metric.mem_ball_self hδ₁, hwW⟩).comp_of_eq
            (analyticAt_snd.prod
              (analyticAt_snd.comp (analyticAt_fst (𝕜 := ℂ) (E := ℂ × ℂ) (F := ℂ)))) rfl).sub
            (analyticAt_fst.comp analyticAt_fst)
        have hG_deriv : deriv (fun ζ ↦ G ((0, w), ζ)) 0 ≠ 0 := by
          simp [G, (hS0 w hwW).2]
        obtain ⟨g, hg_an, hg0, hgev, _⟩ :=
          hG_an.exists_analyticAt_eventually_eq_zero_iff (by simp [G, (hS0 w hwW).1]) hG_deriv
        have hball_nhds : (Metric.ball (0 : ℂ) ρ₀ ×ˢ W₀) ∈ 𝓝 (0, w) :=
          (Metric.isOpen_ball.prod hW₀_open).mem_nhds ⟨Metric.mem_ball_self hρ₀, hw⟩
        have hg_ball : ∀ᶠ q in 𝓝 (0, w), g q ∈ Metric.ball (0 : ℂ) δ₂ :=
          hg_an.continuousAt.eventually
            (Metric.isOpen_ball.mem_nhds (hg0 ▸ Metric.mem_ball_self hδ₂))
        refine hg_an.congr ?_
        filter_upwards [hball_nhds, hgev, hg_ball] with q hq1 hq2 hq3
        exact (hRc_spec q.1 hq1.1 q.2 ⟨hq1.2.1.le, hq1.2.2.le⟩).2.2 (g q)
          (Metric.ball_subset_closedBall hq3) (sub_eq_zero.mp hq2)
      exact AnalyticAt.comp_of_eq (g := fun p : ℂ × ℂ ↦ Rc p.1 p.2) han_joint
        ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).prod (analyticAt_const (v := w))) rfl
    have hid : (fun ρ ↦ hSSeries c (Rc ρ w) w) =ᶠ[𝓝 0] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ₀] with ρ hρ
      exact (hRc_spec ρ hρ w hw1).2.1
    have hS_at0 : DifferentiableAt ℂ (fun ζ ↦ hSSeries c ζ w) (Rc 0 w) := by
      rw [hRc0]
      exact (AnalyticAt.comp_of_eq (g := fun q : ℂ × ℂ ↦ hSSeries c q.1 q.2)
        (hS_an (0, w) ⟨Metric.mem_ball_self hδ₁, hwW⟩)
        ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).prod (analyticAt_const (v := w)))
        rfl).differentiableAt
    have hd_comp := hS_at0.hasDerivAt.comp 0 hRc_an.differentiableAt.hasDerivAt
    have hd_id : HasDerivAt (fun ρ ↦ hSSeries c (Rc ρ w) w) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hid
    have h1 := hd_id.unique hd_comp
    rw [hRc0, (hS0 w hwW).2, one_mul] at h1
    exact h1.symm
  · exact (hRc_spec ρ hρ w ⟨hw.1.le, hw.2.le⟩).2.2 ζ (Metric.ball_subset_closedBall hζ) heq

private lemma Rc_real_and_polarRadius_eq {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r ρ₀ δ₂ : ℝ}
    {Rc : ℂ → ℂ → ℂ} (hr : 0 < r) (hρ₀ : 0 < ρ₀) (hδ₂ : 0 < δ₂) (h2δ₂ : 2 * δ₂ ≤ r)
    (hs2_2 : δ₂ * Real.sqrt 2 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2)
    (hPsi_14 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) δ₂,
      ∀ w ∈ {w : ℂ | 5 / 6 ≤ ‖w‖ ∧ ‖w‖ ≤ 6 / 5}, ‖ζ * hPsiSeries c ζ w‖ ≤ 1 / 4)
    (hRc_uniq : ∀ ζ ∈ Metric.ball (0 : ℂ) δ₂, ∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀,
      ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5}, hSSeries c ζ w = ρ → ζ = Rc ρ w)
    (hS_re_cont : ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      ContinuousOn (fun R : ℝ ↦ (hSSeries c R w).re) (Icc (-(δ₂ / 2)) (δ₂ / 2)))
    (hρ_bound : 4 * ρ₀ ≤ δ₂) :
    (∀ ρ : ℝ, |ρ| < ρ₀ → ∀ θ : ℝ,
      (Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).im = 0 ∧
      Rc (ρ : ℂ) (Complex.exp (θ * Complex.I)) =
        ((Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re : ℂ) ∧
      ((0 ≤ ρ → 0 ≤ (Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re) ∧
       (ρ ≤ 0 → (Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re ≤ 0)) ∧
      |(Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re| < δ₂ ∧
      polarRadius H ρ θ = (Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re) := by
  have hs_real_sol : ∀ R : ℝ, |R| ≤ δ₂ → ∀ θ : ℝ,
      let w := Complex.exp (θ * Complex.I)
      (hSSeries c R w).im = 0 ∧
      (hSSeries c R w).re ^ 2 =
        H (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ) / (2 * Real.pi) ∧
      |(hSSeries c R w).re - R| ≤ |R| / 4 ∧
      (0 < R → 0 < (hSSeries c R w).re) ∧
      (R < 0 → (hSSeries c R w).re < 0) := by
    intro R hR θ
    let w : ℂ := Complex.exp (θ * Complex.I)
    have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hw_mem : w ∈ {w : ℂ | 5 / 6 ≤ ‖w‖ ∧ ‖w‖ ≤ 6 / 5} := by
      rw [Set.mem_ofPred_eq, hw_norm]; constructor <;> norm_num
    have hPsi_le : ‖(R : ℂ) * hPsiSeries c R w‖ ≤ 1 / 4 :=
      hPsi_14 (R : ℂ)
        (by simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real] using hR)
        w hw_mem
    have hR_lt_r : |R| * Real.sqrt 2 < r := by
      have := mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg 2)
      exact this.trans_lt hs2_2
    obtain ⟨hS_im, hS_sq⟩ := real_of_hSSeries_real_unit hr hδ₂ h2δ₂ hconv hH hR hR_lt_r
      (hPsi_le.trans_lt (by norm_num))
    let Z : ℂ := 1 + (R : ℂ) * hPsiSeries c R w
    have hW_sub : ‖hWSeries c R w - 1‖ ≤ 1 / 4 := by
      have h1Z : ‖Z - 1‖ ≤ 1 / 4 := by simpa [Z] using hPsi_le
      have hW_ne : hWSeries c R w + 1 ≠ 0 := by
        intro h0
        have hW_eq : hWSeries c R w = -1 := eq_neg_of_add_eq_zero_left h0
        have hZ1 : Z = 1 := by
          have hpow := congrArg (· ^ 2) hW_eq
          dsimp only [hWSeries] at hpow
          rw [show (2⁻¹ : ℂ) = (((2 : ℕ) : ℂ)⁻¹) by norm_num,
            Complex.cpow_nat_inv_pow Z two_ne_zero] at hpow
          simpa using hpow
        have hW_one : hWSeries c R w = 1 := by
          simp [hWSeries, show 1 + (R : ℂ) * hPsiSeries c R w = Z from rfl, hZ1]
        rw [hW_one] at hW_eq; norm_num at hW_eq
      have hre : 0 ≤ (hWSeries c R w).re := by
        have hZ_re : 0 < Z.re := by
          have := (abs_le.mp ((Complex.abs_re_le_norm (Z - 1)).trans h1Z)).1
          simp only [Complex.sub_re, Complex.one_re] at this; linarith
        have harg : |Z.arg| < Real.pi / 2 :=
          Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZ_re)
        have hZ_ne : Z ≠ 0 := by
          intro h0; rw [h0, Complex.zero_re] at hZ_re; exact lt_irrefl 0 hZ_re
        dsimp only [hWSeries]
        rw [Complex.cpow_def_of_ne_zero hZ_ne, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
          Complex.exp_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
        have hcos : 0 ≤ Real.cos (Complex.log Z * ((2⁻¹ : ℝ) : ℂ)).im := by
          have him : (Complex.log Z * ((2⁻¹ : ℝ) : ℂ)).im = Z.arg / 2 := by
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
              Complex.log_im]
            ring
          rw [him]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_lt.mp harg).1, Real.pi_pos],
            by linarith [(abs_lt.mp harg).2, Real.pi_pos]⟩
        exact mul_nonneg (Real.exp_pos _).le hcos
      have hW_ge : 1 ≤ ‖hWSeries c R w + 1‖ := by
        have hre1 : 1 ≤ (hWSeries c R w + 1).re := by simp [hre]
        exact hre1.trans (Complex.re_le_norm _)
      have hsq : (hWSeries c R w - 1) * (hWSeries c R w + 1) = Z - 1 := by
        have hW2 : hWSeries c R w ^ 2 = Z := by
          dsimp only [hWSeries]
          rw [show (2⁻¹ : ℂ) = (((2 : ℕ) : ℂ)⁻¹) by norm_num,
            Complex.cpow_nat_inv_pow Z two_ne_zero]
        linear_combination hW2
      have hdiv : hWSeries c R w - 1 = (Z - 1) / (hWSeries c R w + 1) :=
        eq_div_of_mul_eq hW_ne hsq
      rw [hdiv, norm_div]
      exact (div_le_self (norm_nonneg _) hW_ge).trans h1Z
    have hdiff_le : |(hSSeries c R w).re - R| ≤ |R| / 4 := by
      have h1 : |(hSSeries c R w).re - R| = |(hSSeries c R w - (R : ℂ)).re| := by simp
      rw [h1]
      refine (Complex.abs_re_le_norm _).trans ?_
      have heq : hSSeries c R w - (R : ℂ) = (R : ℂ) * (hWSeries c R w - 1) := by
        simp [hSSeries, mul_sub]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |R| * ‖hWSeries c R w - 1‖ ≤ |R| * (1 / 4) := by gcongr
        _ = |R| / 4 := by ring
    refine ⟨hS_im, hS_sq, hdiff_le, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · have := (abs_le.mp hdiff_le).1
      rw [abs_of_pos hpos] at this; linarith
    · have := (abs_le.mp hdiff_le).2
      rw [abs_of_neg hneg] at this; linarith
  intro ρ hρ θ
  let w : ℂ := Complex.exp (θ * Complex.I)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hwW₀ : w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5} := by
    rw [Set.mem_ofPred_eq, hw_norm]; constructor <;> norm_num
  have hcont : ContinuousOn (fun R : ℝ ↦ (hSSeries c R w).re) (Icc (-(δ₂ / 2)) (δ₂ / 2)) :=
    hS_re_cont w hwW₀
  have hS_pos : ρ < (hSSeries c ((δ₂ / 2 : ℝ) : ℂ) w).re := by
    have hs := (hs_real_sol (δ₂ / 2) (by rw [abs_of_pos (half_pos hδ₂)]; linarith) θ).2.2.1
    have h1 := (abs_le.mp hs).1
    rw [abs_of_pos (half_pos hδ₂)] at h1
    have hρ_lt : ρ < δ₂ / 4 := (abs_lt.mp hρ).2.trans_le (by linarith)
    change -((δ₂ / 2) / 4) ≤ (hSSeries c ((δ₂ / 2 : ℝ) : ℂ) w).re - δ₂ / 2 at h1
    linarith
  have hS_neg : (hSSeries c ((-(δ₂ / 2) : ℝ) : ℂ) w).re < ρ := by
    have hs := (hs_real_sol (-(δ₂ / 2))
      (by rw [abs_neg, abs_of_pos (half_pos hδ₂)]; linarith) θ).2.2.1
    have h2 := (abs_le.mp hs).2
    rw [abs_neg, abs_of_pos (half_pos hδ₂)] at h2
    have hρ_gt : -(δ₂ / 4) < ρ := by linarith [(abs_lt.mp hρ).1]
    change (hSSeries c ((-(δ₂ / 2) : ℝ) : ℂ) w).re - -(δ₂ / 2) ≤ (δ₂ / 2) / 4 at h2
    linarith
  obtain ⟨R, hR_mem, hR_eq⟩ :=
    intermediate_value_Icc (by linarith : -(δ₂ / 2) ≤ δ₂ / 2) hcont ⟨hS_neg.le, hS_pos.le⟩
  have hR_abs : |R| ≤ δ₂ / 2 := abs_le.mpr hR_mem
  have hR_lt : |R| < δ₂ := hR_abs.trans_lt (half_lt_self hδ₂)
  have hRs := hs_real_sol R (hR_abs.trans (half_le_self hδ₂.le)) θ
  have hS_c_eq : hSSeries c (R : ℂ) w = (ρ : ℂ) := by
    apply Complex.ext
    · simpa using hR_eq
    · simpa using hRs.1
  have hR_ball : (R : ℂ) ∈ Metric.ball (0 : ℂ) δ₂ := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hR_lt
  have hρ_ball : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) ρ₀ := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hρ
  have hRc_eq : Rc (ρ : ℂ) w = (R : ℂ) :=
    (hRc_uniq (R : ℂ) hR_ball (ρ : ℂ) hρ_ball w hwW₀ hS_c_eq).symm
  have hR_re : (Rc (ρ : ℂ) w).re = R := by rw [hRc_eq]; simp
  have hRc_im : (Rc (ρ : ℂ) w).im = 0 := by rw [hRc_eq]; simp
  have hRc_ofReal : Rc (ρ : ℂ) w = ((Rc (ρ : ℂ) w).re : ℂ) := by rw [hRc_eq]; simp
  have hsign1 : 0 ≤ ρ → 0 ≤ R := fun hρ0 ↦ by
    by_contra! hR_neg
    linarith [hRs.2.2.2.2 hR_neg, hR_eq]
  have hsign2 : ρ ≤ 0 → R ≤ 0 := fun hρ0 ↦ by
    by_contra! hR_pos
    linarith [hRs.2.2.2.1 hR_pos, hR_eq]
  have hH_eq : H (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ) =
      2 * Real.pi * ρ ^ 2 := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hsq := hRs.2.1
    have hR_eq' : (hSSeries c (R : ℂ) (Complex.exp (θ * Complex.I))).re = ρ := hR_eq
    rw [hR_eq'] at hsq
    exact (div_eq_iff h2pi).mp hsq.symm |>.trans (by ring)
  have huniq_H : ∀ R' : ℝ, |R'| ≤ δ₂ / 2 →
      H (Real.sqrt 2 * R' * Real.cos θ, Real.sqrt 2 * R' * Real.sin θ) = 2 * Real.pi * ρ ^ 2 →
      ((0 ≤ ρ ∧ 0 ≤ R') ∨ (ρ < 0 ∧ R' ≤ 0)) → R' = R := by
    intro R' hR' hH' hsign'
    have hRs' := hs_real_sol R' (hR'.trans (half_le_self hδ₂.le)) θ
    have hsq' : (hSSeries c (R' : ℂ) w).re ^ 2 = ρ ^ 2 := by
      rw [hRs'.2.1, hH']; field_simp [Real.two_pi_pos.ne']
    have hS'_eq : (hSSeries c (R' : ℂ) w).re = ρ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h1
      · exact h1
      · rcases hsign' with ⟨hρ0, hR'0⟩ | ⟨hρ0, hR'0⟩
        · by_cases hR'zero : R' = 0
          · subst hR'zero; simp [hSSeries] at h1 ⊢; linarith
          · have hpos' := hRs'.2.2.2.1 (lt_of_le_of_ne hR'0 (Ne.symm hR'zero))
            linarith
        · by_cases hR'zero : R' = 0
          · subst hR'zero; simp [hSSeries] at h1 ⊢; linarith
          · have hneg' := hRs'.2.2.2.2 (lt_of_le_of_ne hR'0 hR'zero)
            linarith
    have hS'_c : hSSeries c (R' : ℂ) w = (ρ : ℂ) := Complex.ext (by simpa using hS'_eq)
      (by simpa using hRs'.1)
    have hR'_ball : (R' : ℂ) ∈ Metric.ball (0 : ℂ) δ₂ := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using
        hR'.trans_lt (half_lt_self hδ₂)
    have hR'c := hRc_uniq (R' : ℂ) hR'_ball (ρ : ℂ) hρ_ball w hwW₀ hS'_c
    exact Complex.ofReal_injective (hR'c.trans hRc_eq)
  have hpol_eq : polarRadius H ρ θ = R := by
    rw [polarRadius_apply]
    split_ifs with hρ0
    · let S_pos : Set ℝ := {R' : ℝ | 0 ≤ R' ∧
          H (Real.sqrt 2 * R' * Real.cos θ, Real.sqrt 2 * R' * Real.sin θ) = 2 * Real.pi * ρ ^ 2}
      have hR_in : R ∈ S_pos := ⟨hsign1 hρ0, hH_eq⟩
      refine le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ hR_in)
        (le_csInf ⟨R, hR_in⟩ fun R' hR' ↦ ?_)
      by_cases hR'_le : R' ≤ δ₂ / 2
      · rw [huniq_H R' (abs_le.mpr ⟨by linarith [hR'.1], hR'_le⟩) hR'.2 (Or.inl ⟨hρ0, hR'.1⟩)]
      · exact (abs_le.mp hR_abs).2.trans (le_of_not_ge hR'_le)
    · have hρ_neg : ρ < 0 := lt_of_not_ge hρ0
      let S_neg : Set ℝ := {R' : ℝ | R' ≤ 0 ∧
          H (Real.sqrt 2 * R' * Real.cos θ, Real.sqrt 2 * R' * Real.sin θ) = 2 * Real.pi * ρ ^ 2}
      have hR_in : R ∈ S_neg := ⟨hsign2 hρ_neg.le, hH_eq⟩
      refine le_antisymm (csSup_le ⟨R, hR_in⟩ fun R' hR' ↦ ?_)
        (le_csSup ⟨0, fun _ hx ↦ hx.1⟩ hR_in)
      by_cases hR'_ge : -(δ₂ / 2) ≤ R'
      · rw [huniq_H R' (abs_le.mpr ⟨hR'_ge, by linarith [hR'.1]⟩) hR'.2 (Or.inr ⟨hρ_neg, hR'.1⟩)]
      · exact (le_of_not_ge hR'_ge).trans (abs_le.mp hR_abs).1
  refine ⟨hRc_im, hRc_ofReal, ⟨fun h ↦ hR_re ▸ hsign1 h, fun h ↦ hR_re ▸ hsign2 h⟩,
    hR_re ▸ hR_lt, hpol_eq.trans hR_re.symm⟩

/-- Formal Lagrange–Bürmann even coefficient identity: if `U` and `F` satisfy
`F.subst U = PowerSeries.X ^ 2` with `U(0) = 0`, `U'(0) = 1`, and `U ^ 2 = X ^ 2 * V`
for a unit power series `V` (`V(0) = 1`), then
`(d + 1) * F_{2(d+1)} = coeff (2d) (V⁻¹ ^ (d + 1))`. -/
theorem coeff_even_of_subst_X_sq {U F : PowerSeries ℂ}
    (hU0 : PowerSeries.constantCoeff U = 0) (hU1 : PowerSeries.coeff 1 U = 1)
    (hcomp : F.subst U = PowerSeries.X ^ 2)
    (V : PowerSeries ℂ) (hV0 : PowerSeries.constantCoeff V = 1)
    (hUV : U ^ 2 = PowerSeries.X ^ 2 * V) (d : ℕ) :
    ((d + 1 : ℕ) : ℂ) * PowerSeries.coeff (2 * (d + 1)) F =
      PowerSeries.coeff (2 * d) (V⁻¹ ^ (d + 1)) :=
  laurent_even_coeff_of_subst_X_sq hU0 hU1 hcomp V hV0 hUV d

/-- Composition of one-variable Taylor series at `0`: for analytic `g, f : ℂ → ℂ` with `f 0 = 0`,
`TauCeti.taylorSeries (g ∘ f) 0 = (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries f 0)`. -/
theorem taylorSeries_comp_zero {g f : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) :
    TauCeti.taylorSeries (g ∘ f) 0 =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries f 0) :=
  taylorSeries_comp_eq_subst hg hf hf0

/-- Higher-order complex polar perturbation series
`Ψ(ζ, w) = ∑' β, (2π)⁻¹ c_β w^{β₁} w⁻¹^{β₂} ζ^{|β| - 3}`. -/
@[expose] noncomputable def polarPsiSeries (c : ℕ × ℕ → ℂ) (ζ w : ℂ) : ℂ :=
  ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
      ζ ^ (β.1.1 + β.1.2 - 3)

/-- Definitional equation for `polarPsiSeries`. -/
theorem polarPsiSeries_def (c : ℕ × ℕ → ℂ) :
    polarPsiSeries c = fun ζ w ↦
      ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
          ζ ^ (β.1.1 + β.1.2 - 3) :=
  rfl

/-- Evaluation formula for `polarPsiSeries`. -/
@[simp, grind =]
theorem polarPsiSeries_apply (c : ℕ × ℕ → ℂ) (ζ w : ℂ) :
    polarPsiSeries c ζ w =
      ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * c β.1 * w ^ β.1.1 * w⁻¹ ^ β.1.2 *
          ζ ^ (β.1.1 + β.1.2 - 3) :=
  rfl

/-- Normalized complex polar coordinate function `S(ζ, w) = ζ * (1 + ζ * Ψ(ζ, w)) ^ (1/2)`. -/
@[expose] noncomputable def polarComplexCoord (c : ℕ × ℕ → ℂ) (ζ w : ℂ) : ℂ :=
  ζ * (1 + ζ * polarPsiSeries c ζ w) ^ (2⁻¹ : ℂ)

/-- Definitional equation for `polarComplexCoord`. -/
theorem polarComplexCoord_def (c : ℕ × ℕ → ℂ) :
    polarComplexCoord c = fun ζ w ↦
      ζ * (1 + ζ * polarPsiSeries c ζ w) ^ (2⁻¹ : ℂ) :=
  rfl

/-- Evaluation formula for `polarComplexCoord`. -/
@[simp, grind =]
theorem polarComplexCoord_apply (c : ℕ × ℕ → ℂ) (ζ w : ℂ) :
    polarComplexCoord c ζ w = ζ * (1 + ζ * polarPsiSeries c ζ w) ^ (2⁻¹ : ℂ) :=
  rfl

/-- Analyticity of `polarPsiSeries` on `Metric.ball 0 (r / 4) ×ˢ {w | 1/2 < ‖w‖ ∧ ‖w‖ < 2}`. -/
theorem analyticOnNhd_polarPsiSeries {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ ↦ polarPsiSeries c q.1 q.2)
      (Metric.ball (0 : ℂ) (r / 4) ×ˢ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}) :=
  analyticOnNhd_hPsiSeries hr hconv

/-- Existence and real-slice properties of the holomorphic polar level-curve radius `Rc ρ w`
inverting `polarComplexCoord c (Rc ρ w) w = ρ` and matching `polarRadius H ρ θ` on real
arguments `(ρ, exp (θ * I))`. -/
theorem exists_complex_polar_radius_lift {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    ∃ (Rc : ℂ → ℂ → ℂ) (ρ₀ δ₂ : ℝ),
      0 < ρ₀ ∧ 0 < δ₂ ∧ 4 * ρ₀ ≤ δ₂ ∧ 4 * δ₂ ≤ r ∧ δ₂ * Real.sqrt 2 < r ∧
      (∀ ρ ∈ Metric.ball (0 : ℂ) ρ₀, ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
        Rc ρ w ∈ Metric.ball (0 : ℂ) δ₂ ∧ polarComplexCoord c (Rc ρ w) w = ρ ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Rc p.1 p.2) (ρ, w) ∧ Rc (-ρ) (-w) = -Rc ρ w) ∧
      (∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
        Rc 0 w = 0 ∧ deriv (fun ρ ↦ Rc ρ w) 0 = 1) ∧
      (∀ ρ : ℝ, |ρ| < ρ₀ → ∀ θ : ℝ,
        (Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).im = 0 ∧
        Rc (ρ : ℂ) (Complex.exp (θ * Complex.I)) =
          ((Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re : ℂ) ∧
        ((0 ≤ ρ → 0 ≤ (Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re) ∧
         (ρ ≤ 0 → (Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re ≤ 0)) ∧
        |(Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re| < δ₂ ∧
        polarRadius H ρ θ = (Rc (ρ : ℂ) (Complex.exp (θ * Complex.I))).re) := by
  obtain ⟨Rc, ρ₀, δ₂, hρ₀, hδ₂, h4δ₂, hs2_2, hPsi_14, hRc_prop, hRc0, hRc_uniq⟩ :=
    exists_complex_polar_inverse hr hconv
  let ρ₁ : ℝ := min ρ₀ (δ₂ / 4)
  have hρ₁ : 0 < ρ₁ := lt_min hρ₀ (by positivity)
  have hρ₁_le_ρ₀ : ρ₁ ≤ ρ₀ := min_le_left _ _
  have h4ρ₁ : 4 * ρ₁ ≤ δ₂ := by have := min_le_right ρ₀ (δ₂ / 4); dsimp [ρ₁] at *; linarith
  have hS_an_cont : ∀ w ∈ {w : ℂ | 5 / 6 < ‖w‖ ∧ ‖w‖ < 6 / 5},
      ContinuousOn (fun R : ℝ ↦ (hSSeries c R w).re) (Icc (-(δ₂ / 2)) (δ₂ / 2)) := by
    intro w hw R hR
    have hwW : w ∈ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} :=
      ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hR_lt : |(R : ℝ)| ≤ δ₂ / 2 := abs_le.mpr hR
    have hR_ball : (R : ℂ) ∈ Metric.ball (0 : ℂ) (r / 4) := by
      simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hPsi_at : AnalyticAt ℂ (fun ζ ↦ hPsiSeries c ζ w) (R : ℂ) :=
      AnalyticAt.comp_of_eq (g := fun q : ℂ × ℂ ↦ hPsiSeries c q.1 q.2)
        (analyticOnNhd_hPsiSeries hr hconv ((R : ℂ), w) ⟨hR_ball, hwW⟩)
        ((analyticAt_id (𝕜 := ℂ) (z := (R : ℂ))).prod (analyticAt_const (v := w))) rfl
    have hZ_at : AnalyticAt ℂ (fun ζ ↦ 1 + ζ * hPsiSeries c ζ w) (R : ℂ) :=
      analyticAt_const.add (analyticAt_id.mul hPsi_at)
    have hZ_slit : 1 + (R : ℂ) * hPsiSeries c (R : ℂ) w ∈ Complex.slitPlane := by
      have hR_cb : (R : ℂ) ∈ Metric.closedBall (0 : ℂ) δ₂ := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact hR_lt.trans (half_le_self hδ₂.le)
      have hb := hPsi_14 (R : ℂ) hR_cb w ⟨hw.1.le, hw.2.le⟩
      have hre : 0 < (1 + (R : ℂ) * hPsiSeries c (R : ℂ) w).re := by
        have hre_abs : |(1 + (R : ℂ) * hPsiSeries c (R : ℂ) w - 1).re| ≤ 1 / 4 := by
          simpa using (Complex.abs_re_le_norm _).trans hb
        have h1 := (abs_le.mp hre_abs).1
        rw [Complex.sub_re, Complex.one_re] at h1
        linarith
      exact Or.inl hre
    have hS_at : AnalyticAt ℂ (fun ζ ↦ hSSeries c ζ w) (R : ℂ) :=
      analyticAt_id.mul (hZ_at.cpow analyticAt_const hZ_slit)
    exact (Complex.continuous_re.continuousAt.comp
      (hS_at.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hreal := Rc_real_and_polarRadius_eq hr hρ₁ hδ₂ (by linarith) hs2_2 hconv hH hPsi_14
    (fun ζ hζ ρ hρ w hw ↦ hRc_uniq ζ hζ ρ (Metric.ball_subset_ball hρ₁_le_ρ₀ hρ) w hw)
    hS_an_cont h4ρ₁
  exact ⟨Rc, ρ₁, δ₂, hρ₁, hδ₂, h4ρ₁, h4δ₂, hs2_2,
    fun ρ hρ w hw ↦ hRc_prop ρ (Metric.ball_subset_ball hρ₁_le_ρ₀ hρ) w hw,
    hRc0, hreal⟩

end Papers.arxiv_2112_15063

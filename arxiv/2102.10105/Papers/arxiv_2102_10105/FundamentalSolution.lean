module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Diaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ScaledWrightMoments
public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2102_10105.DiscreteHeatEquation
public import Papers.arxiv_2102_10105.DiscreteScaledWrightSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Fractional Discrete-in-Time Fundamental Solution and Subordination

This module formalizes Definitions `(5.2)`–`(5.3)`, Proposition 5.2
(`\label{GaussianSemigroup-FS}`), and Proposition 5.4(i)–(ii) (`\label{HeatProperties}`) of
Abadias, Alvarez, and Díaz (`arXiv:2102.10105`, `main.tex`,
lines 877–996 and 1072–1128) on a finite-dimensional real inner product space `E`, proved under
standard Lean axioms. Theorem 5.1 and Remark 5.5 are formalized in `FracHeatEquation.lean`.

## Main Definitions

* `Papers.«arxiv-2102.10105».fundamentalSol`: discrete-in-time fractional fundamental solution
  `\mathcal{G}^α_{n,h}(x) = ∑' j, φ^h_{α,1-α}(n - 1, j) \mathcal{G}_{j+1,h}(x)`.
* `Papers.«arxiv-2102.10105».fracHeatSol`: candidate `L^p(E)` solution `u(n h, ·)` given by
  `f` at `n = 0` and `\mathcal{G}^α_{n,h} ⋆ f` for `n ≥ 1`.
* `Papers.«arxiv-2102.10105».IsDistributionalFracHeatSol`: distributional Caputo-Laplacian
  solution predicate on `L^p(E)`.

## Main Results

* `Papers.«arxiv-2102.10105».integrable_fundamentalSol`, `integral_fundamentalSol`,
  `fundamentalSol_pos`, `ae_nonneg_fundamentalSol`, and `eLpNorm_one_fundamentalSol`: `L^1(E)`
  integrability, unit total mass, positivity away from `0`, a.e. nonnegativity, and unit `L^1`
  norm for `0 < α < 1`, `0 < h < 2 ^ ((1 - α)⁻¹)`, and `1 ≤ n`.
* `Papers.«arxiv-2102.10105».fundamentalSol_eq_integral_scaledWright_mul_heatKernel` and
  `Papers.«arxiv-2102.10105».fundamentalSol_eq_integral_scaledWright_mul_heatKernel_symm`:
  Proposition 5.2 subordination integral representation via `Real.scaledWright` and `heatKernel`.
-/

public section

namespace Papers.arxiv_2102_10105

open Filter InnerProductSpace Laplacian MeasureTheory Real Set Topology
open scoped RealInnerProductSpace Convolution ContDiff ENNReal NNReal

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fractional discrete-in-time fundamental solution
`\mathcal{G}^α_{n,h}(x) = ∑_{j=0}^∞ φ^h_{α,1-α}(n - 1, j) \mathcal{G}_{j+1,h}(x)`
(`\label{subordination1}`, `main.tex:893`). -/
noncomputable def fundamentalSol (h α : ℝ) (n : ℕ) (x : E) : ℝ :=
  ∑' j : ℕ, discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x

/-- Unapplied definitional equality for `fundamentalSol`. -/
theorem fundamentalSol_def (h α : ℝ) (n : ℕ) :
    (fundamentalSol h α n : E → ℝ) = fun x =>
      ∑' j : ℕ, discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x := by
  rfl

/-- Pointwise evaluation formula for `fundamentalSol`. -/
@[simp]
theorem fundamentalSol_apply (h α : ℝ) (n : ℕ) (x : E) :
    fundamentalSol h α n x =
      ∑' j : ℕ, discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x := by
  rfl

/-- Spatial evenness `\mathcal{G}^α_{n,h}(-x) = \mathcal{G}^α_{n,h}(x)`. -/
theorem fundamentalSol_neg (h α : ℝ) (n : ℕ) (x : E) :
    fundamentalSol h α n (-x) = fundamentalSol h α n x := by
  simp only [fundamentalSol_apply, discreteGaussian_neg]

section FracHeatSolDef

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Candidate solution `u(n h, x)` of the fractional discrete-in-time diffusion problem (`(5.3)`,
`main.tex:905`): `u(0, ·) = f` and `u(n h, ·) = \mathcal{G}^α_{n,h} ⋆ f` for `n ≥ 1`. -/
noncomputable def fracHeatSol (h α : ℝ) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | n + 1 => fundamentalSol h α (n + 1) ⋆ f

/-- Unapplied definitional equality for `fracHeatSol`. -/
theorem fracHeatSol_def (h α : ℝ) (f : E → ℝ) :
    fracHeatSol h α f = fun n => match n with
      | 0 => f
      | m + 1 => fundamentalSol h α (m + 1) ⋆ f := by
  ext (_ | m) x <;> rfl

/-- Initial condition `u(0, ·) = f` for `fracHeatSol`. -/
@[simp]
theorem fracHeatSol_zero (h α : ℝ) (f : E → ℝ) : fracHeatSol h α f 0 = f := by rfl

/-- Positive-step convolution formula `u((n + 1)h, ·) = \mathcal{G}^α_{n+1,h} ⋆ f`. -/
@[simp]
theorem fracHeatSol_succ (h α : ℝ) (f : E → ℝ) (n : ℕ) :
    fracHeatSol h α f (n + 1) = fundamentalSol h α (n + 1) ⋆ f := by rfl

/-- Convolution formula `u(n h, ·) = \mathcal{G}^α_{n,h} ⋆ f` for `1 ≤ n`. -/
theorem fracHeatSol_of_one_le (h α : ℝ) (f : E → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fracHeatSol h α f n = fundamentalSol h α n ⋆ f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  rfl

/-- Distributional solution predicate for the fractional discrete-in-time diffusion problem
`_{C}δ^α u(n h, ·) = Δ u(n h, ·)`, `u(0, ·) = f` (`\label{Main}`, `main.tex:881–888`). -/
def IsDistributionalFracHeatSol (h α : ℝ) (f : E → ℝ) (u : ℕ → E → ℝ) : Prop :=
  (u 0 =ᵐ[volume] f) ∧
    ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x : E, caputoFracDiff h α u n x * φ x = ∫ x : E, u n x * Δ φ x

/-- Unapplied definitional equality for `IsDistributionalFracHeatSol`. -/
theorem isDistributionalFracHeatSol_def (h α : ℝ) (f : E → ℝ) :
    IsDistributionalFracHeatSol h α f = fun (u : ℕ → E → ℝ) =>
      (u 0 =ᵐ[volume] f) ∧
        ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          ∫ x : E, caputoFracDiff h α u n x * φ x = ∫ x : E, u n x * Δ φ x := by rfl

/-- Pointwise characterization of `IsDistributionalFracHeatSol`. -/
@[simp]
theorem isDistributionalFracHeatSol_iff (h α : ℝ) (f : E → ℝ) (u : ℕ → E → ℝ) :
    IsDistributionalFracHeatSol h α f u ↔
      (u 0 =ᵐ[volume] f) ∧
        ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          ∫ x : E, caputoFracDiff h α u n x * φ x = ∫ x : E, u n x * Δ φ x := by
  exact Iff.rfl

end FracHeatSolDef

end Definitions

section ConvergenceAndMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_exp_div_mul_pow_Ioi (j : ℕ) {h : ℝ} (hh : 0 < h) :
    (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ j = 1 := by
  have hg := integral_gammaMeasure_nat_inv (Nat.succ_pos j) hh (fun _ : ℝ => (1 : ℝ))
  let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (Nat.cast_pos.mpr (Nat.succ_pos j)) (inv_pos.mpr hh)
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hg
  simp_rw [smul_eq_mul, mul_one, Nat.succ_sub_one] at hg
  exact hg.symm

omit [MeasurableSpace E] [BorelSpace E] in
private lemma discreteGaussian_of_finrank_eq_zero {j : ℕ} {h : ℝ} (hh : 0 < h)
    (hdim : Module.finrank ℝ E = 0) (x : E) : discreteGaussian (j + 1) h x = 1 := by
  rw [discreteGaussian_apply]
  have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim
  have hx0 : x = 0 := hsub.elim x 0
  have hint : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ j * TauCeti.heatKernel t x =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ j :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp [TauCeti.heatKernel_apply, hdim, hx0]
  rw [show j + 1 - 1 = j by omega, hint, integral_exp_div_mul_pow_Ioi j hh]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma discreteGaussian_le_of_finrank_le_one {j : ℕ} {h : ℝ} (hh : 0 < h)
    (hdim : Module.finrank ℝ E ≤ 1) (x : E) :
    discreteGaussian (j + 1) h x ≤ max 1 ((4 * h) ^ (-(1 / 2 : ℝ))) := by
  have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
  by_cases hN : Module.finrank ℝ E = 0
  · rw [discreteGaussian_of_finrank_eq_zero hh hN x]
    exact le_max_left _ _
  · have hN1 : Module.finrank ℝ E = 1 := by omega
    have hces_le : ∀ k : ℕ, cesaroNumberReal (1 / 2 : ℝ) k ≤ 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [cesaroNumberReal_succ]
        have hle : ((1 / 2 : ℝ) + k) / (k + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        exact (mul_le_of_le_one_left (cesaroNumberReal_pos (by norm_num) k).le hle).trans ih
    rw [discreteGaussian_apply, show j + 1 - 1 = j by omega]
    have hbound : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ j * TauCeti.heatKernel t x ≤
        (4 * Real.pi) ^ (-(1 / 2 : ℝ)) *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (j - 1 / 2 : ℝ) := by
      have hintL : IntegrableOn (fun t : ℝ =>
          Real.exp (-t / h) * t ^ j * TauCeti.heatKernel t x) (Set.Ioi (0 : ℝ)) volume :=
        by simpa only [Nat.add_sub_cancel] using
          integrableOn_discreteGaussian_integrand_of_finrank_le_one hj1 hh hdim x
      have hintR : IntegrableOn (fun t : ℝ =>
          (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (Real.exp (-t / h) * t ^ (j - 1 / 2 : ℝ)))
          (Set.Ioi (0 : ℝ)) volume := by
        have hgm : Integrable (fun t : ℝ =>
            (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)))
            (ProbabilityTheory.gammaMeasure ((j + 1 : ℕ) : ℝ) h⁻¹) :=
          ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff
            (by positivity) (inv_pos.mpr hh) (-(1 / 2 : ℝ))).mpr
              (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).const_mul _
        rw [integrable_gammaMeasure_nat_inv_iff hj1 hh
          (fun t : ℝ => (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)))] at hgm
        refine hgm.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have ht0 : 0 < t := ht
        dsimp only
        calc Real.exp (-t / h) * t ^ (j + 1 - 1) *
              ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)))
            = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) *
                (Real.exp (-t / h) * (t ^ (j : ℝ) * t ^ (-(1 / 2 : ℝ)))) := by
              rw [show j + 1 - 1 = j by omega, ← Real.rpow_natCast t j]; ring
          _ = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (Real.exp (-t / h) * t ^ ((j : ℝ) - 1 / 2)) := by
              rw [← Real.rpow_add ht0, show (j : ℝ) + -(1 / 2 : ℝ) = (j : ℝ) - 1 / 2 by ring]
      rw [← integral_const_mul]
      refine setIntegral_mono_on hintL hintR measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      have hhk := TauCeti.heatKernel_le ht0 x
      rw [hN1, Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
        show 4 * Real.pi * t = (4 * Real.pi) * t by ring,
        Real.mul_rpow (by positivity) ht0.le] at hhk
      calc Real.exp (-t / h) * t ^ j * TauCeti.heatKernel t x
          ≤ Real.exp (-t / h) * t ^ j *
              ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hhk (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht0.le _))
        _ = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (Real.exp (-t / h) * t ^ ((j : ℝ) - 1 / 2)) := by
            rw [← Real.rpow_natCast t j]
            conv_lhs => rw [mul_assoc, mul_left_comm (t ^ (j : ℝ)), ← mul_assoc,
              mul_assoc (Real.exp (-t / h)), ← Real.rpow_add ht0]
            simp only [show (j : ℝ) + -(1 / 2 : ℝ) = (j : ℝ) - 1 / 2 by ring]
            ring
    have hint_gamma : (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ ((j : ℝ) - 1 / 2) =
        h ^ (-(1 / 2 : ℝ)) * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j + 1 : ℕ) : ℝ)) := by
      have ha : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
      have hr : 0 < h⁻¹ := inv_pos.mpr hh
      have hmom := TauCeti.Probability.integral_rpow_gammaMeasure ha hr (q := -(1 / 2 : ℝ))
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      rw [integral_gammaMeasure_nat_inv hj1 hh, smul_eq_mul,
        show j + 1 - 1 = j by omega] at hmom
      simp_rw [smul_eq_mul] at hmom
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ j * t ^ (-(1 / 2 : ℝ)) =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ ((j : ℝ) - 1 / 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        rw [mul_assoc, ← Real.rpow_natCast t j, ← Real.rpow_add ht0]
        simp only [show (j : ℝ) + -(1 / 2 : ℝ) = (j : ℝ) - 1 / 2 by ring]
      rw [hcongr] at hmom
      rw [hmom, inv_rpow hh.le, ← Real.rpow_neg hh.le, neg_neg, mul_div_assoc]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show (j : ℝ) + 1 + -(1 / 2 : ℝ) = (j : ℝ) + 1 / 2 by ring]
    have hcalc : (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ j * TauCeti.heatKernel t x ≤
        (4 * h) ^ (-(1 / 2 : ℝ)) := by
      calc (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ *
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ j * TauCeti.heatKernel t x
          ≤ (4 * Real.pi) ^ (-(1 / 2 : ℝ)) *
              ((h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ *
                ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ ((j : ℝ) - 1 / 2)) := by
            have hhG : 0 ≤ (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ :=
              inv_nonneg.mpr
                (mul_nonneg (pow_nonneg hh.le _) (Real.Gamma_pos_of_pos (by positivity)).le)
            calc (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ *
                  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ j * TauCeti.heatKernel t x
                ≤ (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ * ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) *
                    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ ((j : ℝ) - 1 / 2)) :=
                  mul_le_mul_of_nonneg_left hbound hhG
              _ = _ := by ring
        _ = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * h ^ (-(1 / 2 : ℝ)) *
              (Real.Gamma (1 / 2) * cesaroNumberReal (1 / 2) j) := by
            rw [hint_gamma, cesaroNumberReal_eq_gamma_div (by norm_num) j,
              Nat.cast_add, Nat.cast_one, add_comm (j : ℝ) (1 / 2)]
            have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
            field_simp
        _ ≤ (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * h ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi * 1) := by
            rw [Real.Gamma_one_half_eq]
            gcongr
            exact hces_le j
        _ = (4 * h) ^ (-(1 / 2 : ℝ)) := by
            have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            rw [mul_one, show (4 : ℝ) * Real.pi = Real.pi * 4 by ring,
              Real.mul_rpow Real.pi_pos.le (by norm_num), Real.rpow_neg Real.pi_pos.le,
              ← Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hh.le]
            field_simp [hpi]
    exact hcalc.trans (le_max_right _ _)

omit [FiniteDimensional ℝ E] in
/-- Borel measurability of `fundamentalSol h α n` on `E` for `0 < h`. -/
theorem measurable_fundamentalSol {h : ℝ} (hh : 0 < h) (α : ℝ) (n : ℕ) :
    Measurable (fundamentalSol h α n : E → ℝ) := by
  simp_rw [fundamentalSol_def]
  exact Measurable.tsum fun j =>
    measurable_const.mul (measurable_discreteGaussian (Nat.succ_pos j) hh)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise absolute summability of the subordination series defining `fundamentalSol` away
from the origin (`x ≠ 0`) for `0 < α < 1` and `0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem summable_abs_discreteScaledWright_mul_discreteGaussian {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) {x : E}
    (hx : x ≠ 0) :
    Summable fun j : ℕ =>
      |discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x| := by
  set M : ℝ := ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.sqrt (Module.finrank ℝ E).factorial) / ‖x‖ ^ Module.finrank ℝ E
  refine ((summable_abs_discreteScaledWright_right hh hα0 hα1 hh2 (1 - α) (n - 1)).mul_right
    M).of_nonneg_of_le (fun _ => abs_nonneg _) fun j => ?_
  rw [abs_mul, abs_of_nonneg (discreteGaussian_nonneg (j + 1) hh.le x)]
  exact mul_le_mul_of_nonneg_left
    (discreteGaussian_le_const_div_norm_pow (Nat.succ_pos j) hh hx) (abs_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Global pointwise absolute summability of the `fundamentalSol` series when
`Module.finrank ℝ E ≤ 1` for `0 < α < 1` and `0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem summable_abs_discreteScaledWright_mul_discreteGaussian_of_finrank_le_one {h α : ℝ}
    (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ)
    (hdim : Module.finrank ℝ E ≤ 1) (x : E) :
    Summable fun j : ℕ =>
      |discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x| := by
  set M : ℝ := max 1 ((4 * h) ^ (-(1 / 2 : ℝ)))
  refine ((summable_abs_discreteScaledWright_right hh hα0 hα1 hh2 (1 - α) (n - 1)).mul_right
    M).of_nonneg_of_le (fun _ => abs_nonneg _) fun j => ?_
  rw [abs_mul, abs_of_nonneg (discreteGaussian_nonneg (j + 1) hh.le x)]
  exact mul_le_mul_of_nonneg_left (discreteGaussian_le_of_finrank_le_one hh hdim x) (abs_nonneg _)

/-- Global `L^1(E)` integrability of `fundamentalSol h α n` for `0 < α < 1`,
`0 < h < 2 ^ ((1 - α)⁻¹)`, and `1 ≤ n`. -/
theorem integrable_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    Integrable (fundamentalSol h α n : E → ℝ) volume := by
  refine ⟨(measurable_fundamentalSol hh α n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : (fun x : E => ‖fundamentalSol h α n x‖ₑ) ≤
      fun x : E => ∑' j : ℕ,
        ‖discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x‖ₑ := fun x => by
    dsimp only
    rw [fundamentalSol_apply]
    exact eNorm_tsum_le_tsum_eNorm
  have hterm_meas : ∀ j : ℕ, Measurable fun x : E =>
      ‖discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x‖ₑ := fun j =>
    (measurable_const.mul (measurable_discreteGaussian (Nat.succ_pos j) hh)).eNorm
  have hterm_int : ∀ j : ℕ,
      ∫⁻ x : E, ‖discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x‖ₑ =
        ENNReal.ofReal |discreteScaledWright h α (1 - α) (n - 1) j| := fun j => by
    have hsm : Integrable (fun x : E =>
        discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x) volume :=
      (integrable_discreteGaussian (Nat.succ_pos j) hh).const_mul _
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hsm]
    congr 1
    simp_rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (discreteGaussian_nonneg (j + 1) hh.le _)]
    rw [integral_const_mul, integral_discreteGaussian (Nat.succ_pos j) hh, mul_one]
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_tsum (fun j => (hterm_meas j).aemeasurable)]
  simp_rw [hterm_int]
  have hs := summable_abs_discreteScaledWright_right hh hα0 hα1 hh2 (1 - α) (n - 1)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

/-- Term-by-term `HasSum` for `∫_E \mathcal{G}^α_{n,h}(x) dx = 1`. -/
theorem hasSum_integral_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    HasSum (fun j : ℕ => discreteScaledWright h α (1 - α) (n - 1) j)
      (∫ x : E, fundamentalSol h α n x) := by
  have hF_int : ∀ j : ℕ, Integrable (fun x : E =>
      discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x) volume := fun j =>
    (integrable_discreteGaussian (Nat.succ_pos j) hh).const_mul _
  have hF_sum : Summable fun j : ℕ => ∫ x : E,
      ‖discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x‖ := by
    refine (summable_abs_discreteScaledWright_right hh hα0 hα1 hh2 (1 - α) (n - 1)).congr
      fun j => ?_
    simp_rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (discreteGaussian_nonneg (j + 1) hh.le _)]
    rw [integral_const_mul, integral_discreteGaussian (Nat.succ_pos j) hh, mul_one]
  have hhs := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  refine hhs.congr_fun fun j => ?_
  rw [integral_const_mul, integral_discreteGaussian (Nat.succ_pos j) hh, mul_one]

/-- **Proposition 5.4(ii)** (`\label{HeatProperties}`, `\label{Eq5.4}`, `main.tex:915, 1082`):
unit total mass `∫_E \mathcal{G}^α_{n,h}(x) dx = 1` for `0 < α < 1` and
`0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem integral_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    ∫ x : E, fundamentalSol h α n x = 1 :=
  (hasSum_integral_fundamentalSol hh hα0 hα1 hh2 n).unique
    (hasSum_discreteScaledWright_one_sub hh hα0 hα1 hh2 n)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Constant value `1` of `fundamentalSol h α n` when `Module.finrank ℝ E = 0`. -/
theorem fundamentalSol_of_finrank_eq_zero {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) (hdim : Module.finrank ℝ E = 0) (x : E) :
    fundamentalSol h α n x = 1 := by
  rw [fundamentalSol_apply]
  have hterm : ∀ j : ℕ, discreteScaledWright h α (1 - α) (n - 1) j * discreteGaussian (j + 1) h x =
      discreteScaledWright h α (1 - α) (n - 1) j := fun j => by
    rw [discreteGaussian_of_finrank_eq_zero hh hdim x, mul_one]
  simp_rw [hterm]
  exact tsum_discreteScaledWright_one_sub hh hα0 hα1 hh2 n

/-! ### Proposition 5.2: Continuous Subordination Integral Representation -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Joint Borel measurability on `ℝ × ℝ` of
`(s, t) ↦ if 0 < s then Real.scaledWright α β s t else 0` for `α < 1`. -/
theorem measurable_ite_scaledWright {α : ℝ} (hα1 : α < 1) (β : ℝ) :
    Measurable (fun p : ℝ × ℝ => if 0 < p.1 then Real.scaledWright α β p.1 p.2 else 0) := by
  let S : ℕ → ℝ × ℝ → ℝ := fun N p =>
    if 0 < p.1 then
      ∑ k ∈ Finset.range N, p.1 ^ (β - 1) *
        ((-p.2 * p.1 ^ (-α)) ^ k * ((k.factorial : ℝ) * Real.Gamma (-α * (k : ℝ) + β))⁻¹)
    else 0
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N => by
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
    refine Finset.measurable_sum _ fun k _ => ?_
    refine (measurable_fst.pow_const (β - 1)).mul ?_
    exact ((measurable_snd.neg.mul (measurable_fst.pow_const (-α))).pow_const k).mul
      measurable_const
  refine measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr fun p => ?_)
  by_cases hp : 0 < p.1
  · simp only [S, hp, ↓reduceIte]
    simpa [div_eq_mul_inv] using (Real.hasSum_scaledWright hα1 β p.1 p.2).tendsto_sum_nat
  · simp only [S, hp, ↓reduceIte, tendsto_const_nhds_iff]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Borel measurability of `t ↦ TauCeti.heatKernel t x` on `ℝ` for fixed `x : E`. -/
theorem measurable_heatKernel_fst (x : E) :
    Measurable (fun t : ℝ => TauCeti.heatKernel t x) := by
  simp_rw [TauCeti.heatKernel_apply]
  exact ((measurable_const.mul measurable_id).pow_const _).mul
    (Real.measurable_exp.comp (measurable_const.div (measurable_const.mul measurable_id)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Joint `L^1` integrability on `(0, ∞) × (0, ∞)` of the Proposition 5.2 subordination integrand
`(s, t) ↦ e^{-s/h} s^{n-1} ψ_{α,1-α}(s, t) G_t(x)` away from `0` (`x ≠ 0`). -/
theorem integrable_scaledWright_prod_heatKernel {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) {x : E} (hx : x ≠ 0) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
        Real.scaledWright α (1 - α) p.1 p.2 * TauCeti.heatKernel p.2 x)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  set μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let Φ : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
      Real.scaledWright α (1 - α) p.1 p.2 * TauCeti.heatKernel p.2 x
  let Φ₀ : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-p.1 / h) * p.1 ^ (n - 1) *
      (if 0 < p.1 then Real.scaledWright α (1 - α) p.1 p.2 else 0) *
      TauCeti.heatKernel p.2 x
  have hΦ₀_meas : Measurable Φ₀ :=
    (((Real.measurable_exp.comp (measurable_fst.neg.div_const h)).mul
      (measurable_fst.pow_const (n - 1))).mul (measurable_ite_scaledWright hα1 (1 - α))).mul
      ((measurable_heatKernel_fst x).comp measurable_snd)
  have hae_s : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), 0 < p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae
      (ae_restrict_mem measurableSet_Ioi)
  have hΦ_meas : AEStronglyMeasurable Φ (μ₀.prod μ₀) := by
    refine hΦ₀_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hae_s] with p hp
    simp [Φ, Φ₀, hp]
  refine ⟨hΦ_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  set M : ℝ := ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.sqrt (Module.finrank ℝ E).factorial) / ‖x‖ ^ Module.finrank ℝ E
  have hM_nn : 0 ≤ M := by positivity
  have hlin : ∫⁻ p : ℝ × ℝ, ‖Φ p‖ₑ ∂(μ₀.prod μ₀) =
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖Φ (s, t)‖ₑ ∂μ₀ ∂μ₀ :=
    lintegral_prod (fun p => ‖Φ p‖ₑ) hΦ_meas.eNorm
  have hs_le : ∀ᵐ s : ℝ ∂μ₀,
      (∫⁻ t : ℝ, ‖Φ (s, t)‖ₑ ∂μ₀) ≤ ENNReal.ofReal (M * (Real.exp (-s / h) * s ^ (n - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hpt : ∀ᵐ t : ℝ ∂μ₀, ‖Φ (s, t)‖ₑ ≤
        ENNReal.ofReal (M * (Real.exp (-s / h) * s ^ (n - 1))) *
          ENNReal.ofReal (Real.scaledWright α (1 - α) s t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hsw_nn : 0 ≤ Real.scaledWright α (1 - α) s t :=
        Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le
      have hhk_le := heatKernel_le_const_div_norm_pow ht0 hx
      have hhk_nn : 0 ≤ TauCeti.heatKernel t x := (TauCeti.heatKernel_pos ht0 x).le
      have hΦ_nn : 0 ≤ Φ (s, t) := by
        dsimp [Φ]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (pow_nonneg hs0.le _)) hsw_nn) hhk_nn
      rw [Real.eNorm_eq_ofReal hΦ_nn, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Φ (s, t)
          ≤ Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t * M := by
            dsimp [Φ]; gcongr
        _ = M * (Real.exp (-s / h) * s ^ (n - 1)) * Real.scaledWright α (1 - α) s t := by ring
    have hint_sw : IntegrableOn (fun t : ℝ => Real.scaledWright α (1 - α) s t) (Set.Ioi 0) := by
      simpa using Real.integrableOn_rpow_mul_scaledWright_one_sub hα0 hα1 hs0
        (γ := 0) neg_one_lt_zero
    calc ∫⁻ t : ℝ, ‖Φ (s, t)‖ₑ ∂μ₀
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal (M * (Real.exp (-s / h) * s ^ (n - 1))) *
            ENNReal.ofReal (Real.scaledWright α (1 - α) s t) ∂μ₀ := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (M * (Real.exp (-s / h) * s ^ (n - 1))) *
            ∫⁻ t : ℝ, ENNReal.ofReal (Real.scaledWright α (1 - α) s t) ∂μ₀ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (M * (Real.exp (-s / h) * s ^ (n - 1))) *
            ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), Real.scaledWright α (1 - α) s t) := by
          congr 1
          rw [← ofReal_integral_eq_lintegral_ofReal hint_sw]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 (mem_Ioi.mp ht).le
      _ = ENNReal.ofReal (M * (Real.exp (-s / h) * s ^ (n - 1))) := by
          rw [Real.integral_scaledWright_one_sub hα0 hα1 hs0, ENNReal.ofReal_one, mul_one]
  have hint_s : IntegrableOn (fun s : ℝ => M * (Real.exp (-s / h) * s ^ (n - 1)))
      (Set.Ioi (0 : ℝ)) volume := by
    have hgm := (integrable_gammaMeasure_nat_inv_iff hn hh (fun _ : ℝ => M)).mp
      (by
        let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
          (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) (inv_pos.mpr hh)
        exact integrable_const M)
    refine hgm.congr_fun (fun s _ => by ring) measurableSet_Ioi
  rw [hlin]
  refine (lintegral_mono_ae hs_le).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_s
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact mul_nonneg hM_nn (mul_nonneg (Real.exp_pos _).le
          (pow_nonneg (mem_Ioi.mp hs).le _)))]
  exact ENNReal.ofReal_lt_top

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Proposition 5.2** (`\label{GaussianSemigroup-FS}`, `\label{psi-1-alfha}`,
`main.tex:978–996`): away from the origin (`x ≠ 0`), for `0 < α < 1`,
`0 < h < 2 ^ ((1 - α)⁻¹)`, and `1 ≤ n`,
`\mathcal{G}^α_{n,h}(x) =
(h^n Γ(n))⁻¹ ∫_0^∞ ∫_0^∞ e^{-s/h} s^{n-1} ψ_{α,1-α}(s, t) G_t(x) ds dt`.
Here we expose both iterated integral orders (proved equivalent by Fubini/Tonelli). -/
theorem fundamentalSol_eq_integral_scaledWright_mul_heatKernel {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n)
    {x : E} (hx : x ≠ 0) :
    fundamentalSol h α n x = (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t) *
        TauCeti.heatKernel t x := by
  let F : ℕ → ℝ → ℝ := fun j t =>
    discreteScaledWright h α (1 - α) (n - 1) j *
      (Real.exp (-t / h) * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ)))) * TauCeti.heatKernel t x
  have hF_eq : ∀ j : ℕ, ∀ t : ℝ,
      F j t = (discreteScaledWright h α (1 - α) (n - 1) j *
          (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹) *
        (Real.exp (-t / h) * t ^ ((j + 1) - 1) * TauCeti.heatKernel t x) := fun j t => by
    dsimp [F]
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial j]
    ring
  have hF_int : ∀ j : ℕ, IntegrableOn (F j) (Set.Ioi (0 : ℝ)) volume := fun j => by
    rw [show F j = fun t => (discreteScaledWright h α (1 - α) (n - 1) j *
        (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹) *
        (Real.exp (-t / h) * t ^ ((j + 1) - 1) * TauCeti.heatKernel t x) from funext (hF_eq j)]
    exact (integrableOn_discreteGaussian_integrand (Nat.succ_pos j) hh hx).const_mul _
  set M : ℝ := ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.sqrt (Module.finrank ℝ E).factorial) / ‖x‖ ^ Module.finrank ℝ E
  have hF_sum : Summable fun j : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖F j t‖ := by
    have hbd : ∀ j : ℕ, (∫ t in Set.Ioi (0 : ℝ), ‖F j t‖) ≤
        |discreteScaledWright h α (1 - α) (n - 1) j| * M := fun j => by
      have hint_w : IntegrableOn (fun t : ℝ =>
          |discreteScaledWright h α (1 - α) (n - 1) j| * M *
            (Real.exp (-t / h) * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ)))))
          (Set.Ioi (0 : ℝ)) volume := by
        have hgm := (integrable_gammaMeasure_nat_inv_iff (Nat.succ_pos j) hh
          (fun _ : ℝ => |discreteScaledWright h α (1 - α) (n - 1) j| * M)).mp
          (by
            let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
              (Nat.cast_pos.mpr (Nat.succ_pos j)) (inv_pos.mpr hh)
            exact integrable_const _)
        exact IntegrableOn.congr_fun (hgm.div_const (h ^ (j + 1) * (j.factorial : ℝ)))
          (fun t _ => by rw [Nat.succ_sub_one]; ring) measurableSet_Ioi
      have hmono := setIntegral_mono_on (hF_int j).norm hint_w measurableSet_Ioi fun t ht => by
        have ht0 : 0 < t := ht
        dsimp [F]
        rw [abs_mul, abs_mul,
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht0.le j)
            (mul_nonneg (pow_nonneg hh.le _) (Nat.cast_nonneg _)))),
          abs_of_nonneg (TauCeti.heatKernel_pos ht0 x).le]
        calc |discreteScaledWright h α (1 - α) (n - 1) j| *
              (Real.exp (-t / h) * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ)))) *
              TauCeti.heatKernel t x
            ≤ |discreteScaledWright h α (1 - α) (n - 1) j| *
                (Real.exp (-t / h) * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ)))) * M := by
              gcongr; exact heatKernel_le_const_div_norm_pow ht0 hx
          _ = |discreteScaledWright h α (1 - α) (n - 1) j| * M *
                (Real.exp (-t / h) * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ)))) := by ring
      refine hmono.trans_eq ?_
      rw [integral_const_mul]
      have h1 : (∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t / h) * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ)))) =
          (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹ *
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / h) * t ^ j := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial j]; ring
      rw [h1, integral_exp_div_mul_pow_Ioi j hh, mul_one]
    exact ((summable_abs_discreteScaledWright_right hh hα0 hα1 hh2 (1 - α) (n - 1)).mul_right M
      ).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbd
  have hhs := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hlhs : (∑' j : ℕ, ∫ t in Set.Ioi (0 : ℝ), F j t) = fundamentalSol h α n x := by
    rw [fundamentalSol_apply]
    refine tsum_congr fun j => ?_
    rw [show (fun t : ℝ => F j t) = fun t =>
        (discreteScaledWright h α (1 - α) (n - 1) j *
          (h ^ (j + 1) * Real.Gamma ((j + 1 : ℕ) : ℝ))⁻¹) *
        (Real.exp (-t / h) * t ^ ((j + 1) - 1) * TauCeti.heatKernel t x) from funext (hF_eq j),
      integral_const_mul, mul_assoc, discreteGaussian_apply]
  have hrhs : (∫ t in Set.Ioi (0 : ℝ), ∑' j : ℕ, F j t) =
      (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t) *
          TauCeti.heatKernel t x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have hsub := integral_exp_div_mul_pow_scaledWright_eq_tsum hh hα0 hα1 (sub_nonneg.mpr hα1.le)
      hn ht0
    have htsum_eq : ∑' j : ℕ, F j t =
        (∑' j : ℕ, discreteScaledWright h α (1 - α) (n - 1) j *
          (Real.exp (-t / h) * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ))))) *
          TauCeti.heatKernel t x := by
      dsimp [F]
      rw [← tsum_mul_right]
    rw [htsum_eq]
    have hpull : (∑' j : ℕ, discreteScaledWright h α (1 - α) (n - 1) j *
        (Real.exp (-t / h) * (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ))))) =
        Real.exp (-t / h) * ∑' j : ℕ, discreteScaledWright h α (1 - α) (n - 1) j *
          (t ^ j / (h ^ (j + 1) * (j.factorial : ℝ))) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by ring
    rw [hpull, ← hsub]
    ring
  rw [← hlhs, hhs.tsum_eq, hrhs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Swapped-order (`∫ s ∫ t`) form of Proposition 5.2 (`\label{psi-1-alfha}`, `main.tex:980`). -/
theorem fundamentalSol_eq_integral_scaledWright_mul_heatKernel_symm {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n)
    {x : E} (hx : x ≠ 0) :
    fundamentalSol h α n x = (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
      ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
          TauCeti.heatKernel t x := by
  rw [fundamentalSol_eq_integral_scaledWright_mul_heatKernel hh hα0 hα1 hh2 hn hx]
  congr 1
  have hswap := integral_integral_swap
    (f := fun s t => Real.exp (-s / h) * s ^ (n - 1) *
      Real.scaledWright α (1 - α) s t * TauCeti.heatKernel t x)
    (integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hx)
  have hpull : (∫ t in Set.Ioi (0 : ℝ), (∫ s in Set.Ioi (0 : ℝ),
      Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t) *
        TauCeti.heatKernel t x) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
          TauCeti.heatKernel t x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← integral_mul_const]
  rw [hpull, ← hswap]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Strict positivity `0 < \mathcal{G}^α_{n,h}(x)` away from `0` (`x ≠ 0`) for `0 < α < 1`,
`0 < h < 2 ^ ((1 - α)⁻¹)`, and `1 ≤ n` (Proposition 5.4(i)). -/
theorem fundamentalSol_pos {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n) {x : E} (hx : x ≠ 0) :
    0 < fundamentalSol h α n x := by
  rw [fundamentalSol_eq_integral_scaledWright_mul_heatKernel_symm hh hα0 hα1 hh2 hn hx]
  refine mul_pos (inv_pos.mpr (mul_pos (pow_pos hh n)
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))))) ?_
  let g : ℝ → ℝ := fun s => ∫ t in Set.Ioi (0 : ℝ),
    Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t * TauCeti.heatKernel t x
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume :=
    (integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hx).integral_prod_left
  have hg_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < g s := fun s hs => by
    have hs0 : 0 < s := hs
    set M : ℝ := ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.sqrt (Module.finrank ℝ E).factorial) / ‖x‖ ^ Module.finrank ℝ E
    have hsw_int : IntegrableOn (fun t : ℝ => Real.scaledWright α (1 - α) s t)
        (Set.Ioi (0 : ℝ)) volume := by
      simpa using Real.integrableOn_rpow_mul_scaledWright_one_sub hα0 hα1 hs0
        (γ := 0) neg_one_lt_zero
    have hf_meas : AEStronglyMeasurable (fun t : ℝ =>
        Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
          TauCeti.heatKernel t x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ((((measurable_ite_scaledWright hα1 (1 - α)).comp
        ((measurable_const (a := s)).prodMk measurable_id)).const_mul
          (Real.exp (-s / h) * s ^ (n - 1))).mul
          (measurable_heatKernel_fst x)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simp [hs0, mul_assoc]
    have hf_int : IntegrableOn (fun t : ℝ =>
        Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
          TauCeti.heatKernel t x) (Set.Ioi (0 : ℝ)) volume := by
      refine (hsw_int.const_mul (Real.exp (-s / h) * s ^ (n - 1) * M)).mono' hf_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hnn : 0 ≤ Real.exp (-s / h) * s ^ (n - 1) *
          Real.scaledWright α (1 - α) s t * TauCeti.heatKernel t x :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
          (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le))
          (TauCeti.heatKernel_pos ht0 x).le
      rw [Real.norm_of_nonneg hnn]
      have hbd : Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
          TauCeti.heatKernel t x ≤
          Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t * M :=
        mul_le_mul_of_nonneg_left (heatKernel_le_const_div_norm_pow ht0 hx)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
            (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 ht0.le))
      exact hbd.trans_eq (by ring)
    have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ =>
        Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t *
          TauCeti.heatKernel t x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
        (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 (mem_Ioi.mp ht).le))
        (TauCeti.heatKernel_pos ht x).le
    by_contra hle
    have hge : 0 ≤ g s := setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
        (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hs0 (mem_Ioi.mp ht).le))
        (TauCeti.heatKernel_pos ht x).le
    have hzero : g s = 0 := le_antisymm (not_lt.mp hle) hge
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hzero
    have hsw_ae : (fun t : ℝ => Real.scaledWright α (1 - α) s t) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
      filter_upwards [hae_zero, ae_restrict_mem measurableSet_Ioi] with t ht_eq ht_mem
      have ht0 : 0 < t := ht_mem
      have h1 : Real.exp (-s / h) * s ^ (n - 1) ≠ 0 :=
        mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ hs0.ne')
      have h2 : TauCeti.heatKernel t x ≠ 0 := (TauCeti.heatKernel_pos ht0 x).ne'
      simp only [Pi.zero_apply] at ht_eq ⊢
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ht_eq).resolve_right h2)).resolve_left h1
    have hint1 := Real.integral_scaledWright_one_sub hα0 hα1 hs0
    rw [integral_congr_ae hsw_ae] at hint1
    simp at hint1
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hg_int]
  · rw [show Function.support g ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) by
      ext s; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi,
        and_iff_right_iff_imp]
      exact fun hs => (hg_pos s hs).ne', Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hg_pos s hs).le

/-- Almost-everywhere nonnegativity of `fundamentalSol h α n` on `E` for `0 < α < 1`,
`0 < h < 2 ^ ((1 - α)⁻¹)`, and `1 ≤ n`. -/
theorem ae_nonneg_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : E ∂volume, 0 ≤ fundamentalSol h α n x := by
  by_cases hN : Module.finrank ℝ E = 0
  · exact Filter.Eventually.of_forall fun x =>
      (fundamentalSol_of_finrank_eq_zero hh hα0 hα1 hh2 n hN x).symm ▸ zero_le_one
  · have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hN)
    have hae : ∀ᵐ x : E ∂volume, x ≠ 0 := by
      rw [ae_iff, show {x : E | ¬ x ≠ 0} = {(0 : E)} by ext x; simp]
      exact measure_singleton (0 : E)
    filter_upwards [hae] with x hx
    exact (fundamentalSol_pos hh hα0 hα1 hh2 hn hx).le

/-- Unit `L^1(E)` norm `‖\mathcal{G}^α_{n,h}‖_{L^1} = 1` for `0 < α < 1`,
`0 < h < 2 ^ ((1 - α)⁻¹)`, and `1 ≤ n`. -/
theorem eLpNorm_one_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {n : ℕ} (hn : 1 ≤ n) :
    eLpNorm (fundamentalSol h α n : E → ℝ) 1 volume = 1 := by
  have hint := integrable_fundamentalSol (E := E) hh hα0 hα1 hh2 n
  have hae := ae_nonneg_fundamentalSol (E := E) hh hα0 hα1 hh2 hn
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  have hcongr : ∫ x : E, ‖fundamentalSol h α n x‖ = ∫ x : E, fundamentalSol h α n x :=
    integral_congr_ae (hae.mono fun x hx => Real.norm_of_nonneg hx)
  rw [hcongr, integral_fundamentalSol hh hα0 hα1 hh2 n, ENNReal.ofReal_one]

end ConvergenceAndMass

end Papers.arxiv_2102_10105

end

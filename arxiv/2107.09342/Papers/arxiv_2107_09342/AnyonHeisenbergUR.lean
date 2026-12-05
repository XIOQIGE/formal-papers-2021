module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2107_09342.AnyonDispersions

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Relativistic Jackiw-Nair Anyon Heisenberg Uncertainty Relations

This module formalizes the Heisenberg uncertainty relation (HUR) analysis for the relativistic
Jackiw-Nair anyon in 2+1 dimensions (`arXiv:2107.09342v2`, `EPL_clean.tex:286-367`, Figs. 3–4,
and Table 1), under standard Lean axioms:

1. Momentum-space dispersion `anyonMomDispersionSq`, HUR product `anyonHURProduct`, polar-coordinate
   radial reduction `anyonMomDispersionSq_radial`, and the Berry cross-term identity
   `crossCoeff_eq_berryFactor`.
2. Plancherel/Schwartz bridge linking `Formalism.lean` (`normalizedPosMomentSq`,
   `normalizedPosDispersionSq`, `normalizedMomDispersionSq`, `physFourierInv`) to
   `anyonDispersionX/Y/R` and `anyonMomDispersionSq`, plus an explicit `λ = 0` Schwartz witness.
3. Unconditional covariant non-radial HUR lower bound `1 ≤ anyonHURProduct lam m v` for all
   `0 ≤ λ`, `0 < m`, and nonzero compactly supported `C^1` momentum envelopes `v`.
4. Dimensionless variational potentials `paperHurPotentialTwo` and `trueHurPotentialTwo`, exact
   rescaling identities, ODE equivalences, Rayleigh quotient `hurRayleigh`, and AM-GM scaling bound.

The Darboux factorization, `d → 0` and `d → ∞` limits, and Table 1 bounds are formalized in
`Papers.arxiv_2107_09342.AnyonHeisenbergURLimits`, and the angular-mode counterexample is
formalized in `Papers.arxiv_2107_09342.AnyonHeisenbergURAngular`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff LineDeriv SchwartzMap

/-! ## 1. Momentum Dispersion, HUR Product, and Berry Cross-Term Identity -/

/-- Exact normalized 2D momentum dispersion `Δp²(v) = (∫ (px² + py²) ‖v(p)‖² dp) / N²(v)`. -/
def anyonMomDispersionSq (v : ℝ × ℝ → ℂ) : ℝ :=
  (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) * ‖v p‖ ^ 2) / anyonNormSq v

theorem anyonMomDispersionSq_def : anyonMomDispersionSq = fun v ↦
    (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) * ‖v p‖ ^ 2) / anyonNormSq v := by
  funext _; rw [anyonMomDispersionSq]

@[simp] theorem anyonMomDispersionSq_apply (v : ℝ × ℝ → ℂ) :
    anyonMomDispersionSq v = (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) * ‖v p‖ ^ 2) / anyonNormSq v := by
  rw [anyonMomDispersionSq]

/-- Dimensionless Heisenberg uncertainty product `γ(v) = √(Δr²(v) * Δp²(v))`. -/
def anyonHURProduct (lam m : ℝ) (v : ℝ × ℝ → ℂ) : ℝ :=
  √(anyonDispersionR lam m v * anyonMomDispersionSq v)

theorem anyonHURProduct_def : anyonHURProduct = fun lam m v ↦
    √(anyonDispersionR lam m v * anyonMomDispersionSq v) := by
  funext _ _ _; rw [anyonHURProduct]

@[simp] theorem anyonHURProduct_apply (lam m : ℝ) (v : ℝ × ℝ → ℂ) :
    anyonHURProduct lam m v = √(anyonDispersionR lam m v * anyonMomDispersionSq v) := by
  rw [anyonHURProduct]

private lemma polar_pt_ne_zero' {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (r * Real.cos θ, r * Real.sin θ) ≠ (0, 0) := fun h ↦ by
  have := congrArg (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) h
  exact hr.ne' (sq_eq_zero_iff.mp (by linear_combination this - r ^ 2 * Real.cos_sq_add_sin_sq θ))

private lemma setIntegral_Ioo_one' : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]; ring

/-- Polar-coordinate radial reduction of `anyonMomDispersionSq` (`EPL_clean.tex:292`). -/
theorem anyonMomDispersionSq_radial {v : ℝ × ℝ → ℂ} {v_rad : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2)) :
    anyonMomDispersionSq v =
      (∫ r in Ioi (0 : ℝ), r ^ 3 * ‖v_rad r‖ ^ 2) /
        (∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2) := by
  have hnum : ∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) * ‖v p‖ ^ 2 =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 3 * ‖v_rad r‖ ^ 2 := by
    rw [← integral_comp_polarCoord_symm]
    simp_rw [smul_eq_mul]
    have hcongr : ∫ p in polarCoord.target,
          p.1 * (((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) *
            ‖v (polarCoord.symm p)‖ ^ 2) =
        ∫ p in polarCoord.target, (p.1 ^ 3 * ‖v_rad p.1‖ ^ 2) * 1 := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
      rw [polarCoord_target] at hp
      rw [polarCoord_symm_apply, hv_eq _ _ (polar_pt_ne_zero' hp.1 p.2)]
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        nlinarith [Real.cos_sq_add_sin_sq p.2]
      rw [hsq, Real.sqrt_sq hp.1.le]; ring
    rw [hcongr, polarCoord_target, Measure.volume_eq_prod ℝ ℝ,
      setIntegral_prod_mul (fun r ↦ r ^ 3 * ‖v_rad r‖ ^ 2) (fun _ : ℝ ↦ (1 : ℝ)),
      setIntegral_Ioo_one']
    ring
  rw [anyonMomDispersionSq_apply, anyonNormSq_apply, hnum, integral_norm_sq_radial hv_eq,
    mul_div_mul_left _ _ (by positivity)]

/-- Algebraic identity equating the printed cross-term coefficient
(`EPL_clean.tex:233, 300`) to the Berry connection factor `(E λ + m) / (E m (E + m))`. -/
theorem crossCoeff_eq_berryFactor {lam m px py : ℝ} (hm : 0 < m) (hp : px ^ 2 + py ^ 2 ≠ 0) :
    (m * (lam - 1) * (m - energy2D m px py) + lam * (px ^ 2 + py ^ 2)) /
        (m * energy2D m px py * (px ^ 2 + py ^ 2)) =
      (energy2D m px py * lam + m) / (energy2D m px py * m * (energy2D m px py + m)) := by
  have hE : energy2D m px py ≠ 0 := (energy2D_pos hm px py).ne'
  have hEadd : energy2D m px py + m ≠ 0 := (energy2D_add_pos hm px py).ne'
  have hsq : px ^ 2 + py ^ 2 = energy2D m px py ^ 2 - m ^ 2 := by
    linarith [energy2D_sq m px py]
  rw [hsq]
  have hdiff : energy2D m px py ^ 2 - m ^ 2 ≠ 0 := hsq ▸ hp
  field_simp
  ring

/-! ## 2. Plancherel / Schwartz Bridge to `Formalism.lean` -/

private noncomputable def euclideanFin2EquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma euclideanFin2EquivProd_apply (p : EuclideanSpace ℝ (Fin 2)) :
    euclideanFin2EquivProd p = (p 0, p 1) := rfl

private lemma volume_preserving_euclideanFin2EquivProd :
    MeasurePreserving euclideanFin2EquivProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma integral_euclideanFin2 (g : ℝ × ℝ → ℝ) :
    (∫ p : EuclideanSpace ℝ (Fin 2), g (p 0, p 1)) = ∫ p : ℝ × ℝ, g p := by
  simpa only [euclideanFin2EquivProd_apply] using
    volume_preserving_euclideanFin2EquivProd.integral_comp' g

private lemma posMomentSq_eq_normSqTotal_smulLeftCLM' {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    posMomentSq ψ j =
      normSqTotal (SchwartzMap.smulLeftCLM H (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ψ) := by
  rw [posMomentSq_def, normSqTotal_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have htemp : (fun y : EuclideanSpace ℝ (Fin d) ↦ y j).HasTemperateGrowth := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply htemp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Dual position-moment identity for `physFourierInv`:
`∫ x_j² ‖(ℱ_phys⁻¹ φ)(x)‖² dx = ∫ ‖∂_{e_j} φ(p)‖² dp`. -/
theorem posMomentSq_physFourierInv_eq_momGradDispersionSq {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    posMomentSq (physFourierInv φ) j = momGradDispersionSq φ j := by
  rw [posMomentSq_eq_normSqTotal_smulLeftCLM', ← physFourierInv_I_smul_lineDerivOp φ j,
    normSqTotal_physFourierInv, normSqTotal_def, momGradDispersionSq_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [norm_smul]

private def anyonCoordEvalCLM (n : ℕ) (a : Fin 3) :
    lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u n a
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
    1 fun u ↦ by
      rw [one_mul]
      exact (PiLp.norm_apply_le (u n) a).trans (lp.norm_apply_le_norm (by norm_num) u n)

private lemma anyonWavefunction_zero_one_ne_zero {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) : anyonWavefunction lam m px py 0 1 ≠ 0 := by
  rw [anyonWavefunction_apply]
  refine mul_ne_zero ?_ ?_
  · rcases eq_or_lt_of_le hlam with rfl | hpos
    · rw [anyonScalarCoeff_of_nonpos le_rfl]; simp
    · rw [anyonScalarCoeff_of_pos hpos]
      have hE := energy2D_pos hm px py
      have hEadd := energy2D_add_pos hm px py
      have hratio : 0 < 2 * m / (energy2D m px py + m) := by positivity
      have hG : Real.Gamma (2 * lam + ((0 : ℕ) : ℝ)) /
          ((Nat.factorial 0 : ℝ) * Real.Gamma (2 * lam)) = 1 := by
        simp [Real.Gamma_pos_of_pos (by positivity : 0 < 2 * lam) |>.ne']
      rw [hG]
      simp only [pow_zero, mul_one, Real.sqrt_one, Complex.ofReal_one]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hratio lam).ne'
  · intro h0
    have hre : (spinOneVector m px py 1).re =
        (m + px ^ 2 / (energy2D m px py + m)) / (√2 * energy2D m px py) := by
      rw [spinOneVector_apply_one hm]
      have hEadd : (energy2D m px py : ℂ) + m = ((energy2D m px py + m : ℝ) : ℂ) := by
        push_cast; rfl
      have hden : (√2 : ℂ) * (energy2D m px py : ℂ) = ((√2 * energy2D m px py : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hEadd, hden, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
        Complex.div_ofReal_re]
      simp [Complex.mul_re]; ring
    have hE := energy2D_pos hm px py
    have hEadd := energy2D_add_pos hm px py
    have hpos : 0 < (m + px ^ 2 / (energy2D m px py + m)) / (√2 * energy2D m px py) := by
      positivity
    rw [h0, Complex.zero_re] at hre
    linarith

private lemma hasDerivAt_line_x (px py x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![t, py])
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
  have h : (fun t : ℝ ↦ WithLp.toLp 2 ![t, py]) = fun t ↦
      WithLp.toLp 2 ![px, py] + (t - px) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    funext fun t ↦ by ext i; fin_cases i <;> simp
  rw [h]
  simpa using (((hasDerivAt_id x).sub_const px).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (WithLp.toLp 2 ![px, py])

private lemma hasDerivAt_line_y (px py y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![px, t])
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y := by
  have h : (fun t : ℝ ↦ WithLp.toLp 2 ![px, t]) = fun t ↦
      WithLp.toLp 2 ![px, py] + (t - py) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun t ↦ by ext i; fin_cases i <;> simp
  rw [h]
  simpa using (((hasDerivAt_id y).sub_const py).smul_const
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (WithLp.toLp 2 ![px, py])

private lemma anyonCoordEval_smul_spinor {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2)}
    {v : ℝ × ℝ → ℂ}
    (hφ : ∀ p : EuclideanSpace ℝ (Fin 2), φ p = v (p 0, p 1) • anyonSpinor lam m p)
    (px py : ℝ) (n : ℕ) (a : Fin 3) :
    anyonCoordEvalCLM n a (φ (WithLp.toLp 2 ![px, py])) =
      v (px, py) * anyonWavefunction lam m px py n a := by
  change (φ (WithLp.toLp 2 ![px, py]) n a) = _
  rw [hφ (WithLp.toLp 2 ![px, py])]
  simp only [PiLp.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [anyonSpinor_apply hlam hm]; rfl

private lemma differentiableAt_of_schwartz_mul_anyonSpinor
    {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2)}
    {v : ℝ × ℝ → ℂ}
    (hφ : ∀ p : EuclideanSpace ℝ (Fin 2), φ p = v (p 0, p 1) • anyonSpinor lam m p)
    (px py : ℝ) :
    DifferentiableAt ℝ (fun x : ℝ ↦ v (x, py)) px ∧
      DifferentiableAt ℝ (fun y : ℝ ↦ v (px, y)) py := by
  have hx_num : DifferentiableAt ℝ (fun x : ℝ ↦
      anyonCoordEvalCLM 0 1 (φ (WithLp.toLp 2 ![x, py]))) px :=
    ((anyonCoordEvalCLM 0 1).hasFDerivAt.comp_hasDerivAt px
      ((φ.hasFDerivAt (WithLp.toLp 2 ![px, py])).comp_hasDerivAt px
        (hasDerivAt_line_x px py px))).differentiableAt
  have hy_num : DifferentiableAt ℝ (fun y : ℝ ↦
      anyonCoordEvalCLM 0 1 (φ (WithLp.toLp 2 ![px, y]))) py :=
    ((anyonCoordEvalCLM 0 1).hasFDerivAt.comp_hasDerivAt py
      ((φ.hasFDerivAt (WithLp.toLp 2 ![px, py])).comp_hasDerivAt py
        (hasDerivAt_line_y px py py))).differentiableAt
  have hvx : (fun x : ℝ ↦ v (x, py)) = fun x ↦
      anyonCoordEvalCLM 0 1 (φ (WithLp.toLp 2 ![x, py])) / anyonWavefunction lam m x py 0 1 :=
    funext fun x ↦ by rw [anyonCoordEval_smul_spinor hlam hm hφ x py 0 1,
      mul_div_cancel_right₀ _ (anyonWavefunction_zero_one_ne_zero hlam hm x py)]
  have hvy : (fun y : ℝ ↦ v (px, y)) = fun y ↦
      anyonCoordEvalCLM 0 1 (φ (WithLp.toLp 2 ![px, y])) / anyonWavefunction lam m px y 0 1 :=
    funext fun y ↦ by rw [anyonCoordEval_smul_spinor hlam hm hφ px y 0 1,
      mul_div_cancel_right₀ _ (anyonWavefunction_zero_one_ne_zero hlam hm px y)]
  exact ⟨hvx ▸ hx_num.div (hasDerivAt_anyonWavefunction_x hlam hm px py 0 1).differentiableAt
      (anyonWavefunction_zero_one_ne_zero hlam hm px py),
    hvy ▸ hy_num.div (hasDerivAt_anyonWavefunction_y hlam hm px py 0 1).differentiableAt
      (anyonWavefunction_zero_one_ne_zero hlam hm px py)⟩

private lemma norm_sq_lineDerivOp_eq_tsum {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2)}
    {v : ℝ × ℝ → ℂ}
    (hφ : ∀ p : EuclideanSpace ℝ (Fin 2), φ p = v (p 0, p 1) • anyonSpinor lam m p)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ p‖ ^ 2 =
        ∑' n : ℕ, ∑ a : Fin 3,
          ‖deriv (fun x : ℝ ↦ v (x, p 1) * anyonWavefunction lam m x (p 1) n a) (p 0)‖ ^ 2 ∧
      ‖∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ p‖ ^ 2 =
        ∑' n : ℕ, ∑ a : Fin 3,
          ‖deriv (fun y : ℝ ↦ v (p 0, y) * anyonWavefunction lam m (p 0) y n a) (p 1)‖ ^ 2 := by
  have hp_eq : WithLp.toLp 2 ![p 0, p 1] = p := by ext i; fin_cases i <;> simp
  have hnorm_sq (u : lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2) :
      ‖u‖ ^ 2 = ∑' n : ℕ, ∑ a : Fin 3, ‖u n a‖ ^ 2 := by
    have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) u
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
    rw [hr]; exact tsum_congr fun n ↦ EuclideanSpace.norm_sq_eq _
  refine ⟨?_, ?_⟩ <;>
    (rw [hnorm_sq]; refine tsum_congr fun n ↦ Finset.sum_congr rfl fun a _ ↦ ?_)
  · have hfd := (anyonCoordEvalCLM n a).hasFDerivAt.comp_hasDerivAt (p 0)
      ((φ.hasFDerivAt (WithLp.toLp 2 ![p 0, p 1])).comp_hasDerivAt (p 0)
        (hasDerivAt_line_x (p 0) (p 1) (p 0)))
    have heval : (fun x : ℝ ↦ anyonCoordEvalCLM n a (φ (WithLp.toLp 2 ![x, p 1]))) =
        fun x ↦ v (x, p 1) * anyonWavefunction lam m x (p 1) n a :=
      funext fun x ↦ anyonCoordEval_smul_spinor hlam hm hφ x (p 1) n a
    have hfd' := hfd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (congrFun heval x).symm)
    have hd := hfd'.deriv; rw [hp_eq, ← SchwartzMap.lineDerivOp_apply_eq_fderiv] at hd
    exact congrArg (‖·‖ ^ 2) hd.symm
  · have hfd := (anyonCoordEvalCLM n a).hasFDerivAt.comp_hasDerivAt (p 1)
      ((φ.hasFDerivAt (WithLp.toLp 2 ![p 0, p 1])).comp_hasDerivAt (p 1)
        (hasDerivAt_line_y (p 0) (p 1) (p 1)))
    have heval : (fun y : ℝ ↦ anyonCoordEvalCLM n a (φ (WithLp.toLp 2 ![p 0, y]))) =
        fun y ↦ v (p 0, y) * anyonWavefunction lam m (p 0) y n a :=
      funext fun y ↦ anyonCoordEval_smul_spinor hlam hm hφ (p 0) y n a
    have hfd' := hfd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (congrFun heval y).symm)
    have hd := hfd'.deriv; rw [hp_eq, ← SchwartzMap.lineDerivOp_apply_eq_fderiv] at hd
    exact congrArg (‖·‖ ^ 2) hd.symm

private lemma normSqTotal_eq_anyonNormSq {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2)}
    {v : ℝ × ℝ → ℂ}
    (hφ : ∀ p : EuclideanSpace ℝ (Fin 2), φ p = v (p 0, p 1) • anyonSpinor lam m p) :
    normSqTotal φ = anyonNormSq v := by
  rw [normSqTotal_def φ, anyonNormSq_apply, ← integral_euclideanFin2 (fun p ↦ ‖v p‖ ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  exact (congrArg (‖·‖ ^ 2) (hφ p)).trans
    (by rw [norm_smul, anyonSpinor_norm hlam hm p, mul_one])

/-- Plancherel bridge for `Δx²`: `normalizedPosMomentSq (physFourierInv φ) 0 = anyonDispersionX`. -/
theorem normalizedPosMomentSq_physFourierInv_eq_anyonDispersionX {lam m : ℝ} (hlam : 0 ≤ lam)
    (hm : 0 < m)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2))
    (v : ℝ × ℝ → ℂ)
    (hφ : ∀ p : EuclideanSpace ℝ (Fin 2), φ p = v (p 0, p 1) • anyonSpinor lam m p) :
    normalizedPosMomentSq (physFourierInv φ) 0 = anyonDispersionX lam m v := by
  have hdx : ∀ px py : ℝ, DifferentiableAt ℝ (fun x ↦ v (x, py)) px := fun px py ↦
    (differentiableAt_of_schwartz_mul_anyonSpinor hlam hm hφ px py).1
  rw [normalizedPosMomentSq_def (physFourierInv φ) 0, normSqTotal_physFourierInv φ,
    posMomentSq_physFourierInv_eq_momGradDispersionSq φ 0, momGradDispersionSq_def φ 0,
    anyonDispersionX_eq_tsum hlam hm hdx, normSqTotal_eq_anyonNormSq hlam hm hφ]
  congr 1
  rw [← integral_euclideanFin2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact (norm_sq_lineDerivOp_eq_tsum hlam hm hφ p).1

/-- Plancherel bridge for `Δy²`: `normalizedPosMomentSq (physFourierInv φ) 1 = anyonDispersionY`. -/
theorem normalizedPosMomentSq_physFourierInv_eq_anyonDispersionY {lam m : ℝ} (hlam : 0 ≤ lam)
    (hm : 0 < m)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2))
    (v : ℝ × ℝ → ℂ)
    (hφ : ∀ p : EuclideanSpace ℝ (Fin 2), φ p = v (p 0, p 1) • anyonSpinor lam m p) :
    normalizedPosMomentSq (physFourierInv φ) 1 = anyonDispersionY lam m v := by
  have hdy : ∀ px py : ℝ, DifferentiableAt ℝ (fun y ↦ v (px, y)) py := fun px py ↦
    (differentiableAt_of_schwartz_mul_anyonSpinor hlam hm hφ px py).2
  rw [normalizedPosMomentSq_def (physFourierInv φ) 1, normSqTotal_physFourierInv φ,
    posMomentSq_physFourierInv_eq_momGradDispersionSq φ 1, momGradDispersionSq_def φ 1,
    anyonDispersionY_eq_tsum hlam hm hdy, normSqTotal_eq_anyonNormSq hlam hm hφ]
  congr 1
  rw [← integral_euclideanFin2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact (norm_sq_lineDerivOp_eq_tsum hlam hm hφ p).2

/-- Plancherel bridge for `Δr²`:
`normalizedPosDispersionSq (physFourierInv φ) = anyonDispersionR`. -/
theorem normalizedPosDispersionSq_physFourierInv_eq_anyonDispersionR {lam m : ℝ} (hlam : 0 ≤ lam)
    (hm : 0 < m)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2))
    (v : ℝ × ℝ → ℂ)
    (hφ : ∀ p : EuclideanSpace ℝ (Fin 2), φ p = v (p 0, p 1) • anyonSpinor lam m p) :
    normalizedPosDispersionSq (physFourierInv φ) = anyonDispersionR lam m v := by
  rw [normalizedPosDispersionSq_fin2 (physFourierInv φ), anyonDispersionR_apply,
    normalizedPosMomentSq_physFourierInv_eq_anyonDispersionX hlam hm φ v hφ,
    normalizedPosMomentSq_physFourierInv_eq_anyonDispersionY hlam hm φ v hφ]

/-- Bridge equating `normalizedMomDispersionSq φ` and `anyonMomDispersionSq v`. -/
theorem normalizedMomDispersionSq_eq_anyonMomDispersionSq {lam m : ℝ} (hlam : 0 ≤ lam)
    (hm : 0 < m)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2))
    (v : ℝ × ℝ → ℂ)
    (hφ : ∀ p : EuclideanSpace ℝ (Fin 2), φ p = v (p 0, p 1) • anyonSpinor lam m p) :
    normalizedMomDispersionSq φ = anyonMomDispersionSq v := by
  rw [normalizedMomDispersionSq_def φ, momDispersionSq_def φ, anyonMomDispersionSq_apply,
    normSqTotal_eq_anyonNormSq hlam hm hφ]
  congr 1
  rw [← integral_euclideanFin2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  exact (congrArg (fun z ↦ (p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2) * ‖z‖ ^ 2) (hφ p)).trans
    (by rw [norm_smul, anyonSpinor_norm hlam hm p, mul_one])

private def embedModeZeroCLM :
    (Fin 3 → ℂ) →L[ℝ] lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2 :=
  (LinearMap.mkContinuous
    { toFun := fun x ↦ lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2 0 x
      map_add' := fun x y ↦ by
        ext n a; by_cases hn : n = 0 <;> simp [hn, lp.coeFn_single]
      map_smul' := fun r x ↦ by
        ext n a; by_cases hn : n = 0 <;> simp [hn, lp.coeFn_single] }
    1 fun x ↦ by
      change ‖lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2 0 x‖ ≤ 1 * ‖x‖
      rw [one_mul, lp.norm_single (by norm_num)]).comp
    ((PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Fin 3 ↦ ℂ)).symm.toContinuousLinearMap.restrictScalars ℝ)

private lemma anyonSpinor_zero_eq_embedModeZero {m : ℝ} (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    anyonSpinor 0 m p = embedModeZeroCLM (spinOneVector m (p 0) (p 1)) := by
  ext n a
  by_cases hn : n = 0
  · subst hn
    simp [embedModeZeroCLM, anyonSpinor_apply le_rfl hm,
      anyonWavefunction_apply, anyonScalarCoeff_of_nonpos le_rfl]
  · simp [embedModeZeroCLM, hn, anyonSpinor_apply le_rfl hm,
      anyonWavefunction_apply, anyonScalarCoeff_of_nonpos le_rfl]

private lemma contDiff_eucCoord (j : Fin 2) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) := by
  have h : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) =
      ⇑(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := rfl
  rw [h]
  exact ContinuousLinearMap.contDiff _

private lemma contDiff_energy2D_euclidean {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ energy2D m (p 0) (p 1)) := by
  have hsq : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      m ^ 2 + (p 0) ^ 2 + (p 1) ^ 2) :=
    (contDiff_const.add ((contDiff_eucCoord 0).pow 2)).add ((contDiff_eucCoord 1).pow 2)
  have hne : ∀ p : EuclideanSpace ℝ (Fin 2), m ^ 2 + (p 0) ^ 2 + (p 1) ^ 2 ≠ 0 :=
    fun p ↦ by positivity
  simpa only [energy2D_def] using hsq.sqrt hne

private lemma contDiff_spinOneVector_euclidean {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ spinOneVector m (p 0) (p 1)) := by
  rw [contDiff_pi]
  intro a
  have h0 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_eucCoord 0)
  have h1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_eucCoord 1)
  have hE : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (energy2D m (p 0) (p 1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_energy2D_euclidean hm)
  have hE0 : ∀ p : EuclideanSpace ℝ (Fin 2), (energy2D m (p 0) (p 1) : ℂ) ≠ 0 :=
    fun p ↦ Complex.ofReal_ne_zero.mpr (energy2D_pos hm (p 0) (p 1)).ne'
  have hEadd : ∀ p : EuclideanSpace ℝ (Fin 2), (energy2D m (p 0) (p 1) : ℂ) + m ≠ 0 :=
    fun p ↦ by exact_mod_cast (energy2D_add_pos hm (p 0) (p 1)).ne'
  have hinvE : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((√2 : ℂ) * (energy2D m (p 0) (p 1) : ℂ))⁻¹) :=
    (contDiff_const.mul hE).inv fun p ↦
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (hE0 p)
  have hinvAdd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((energy2D m (p 0) (p 1) : ℂ) + m)⁻¹) :=
    (hE.add contDiff_const).inv hEadd
  fin_cases a
  · change ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ spinOneVector m (p 0) (p 1) 0)
    simp_rw [spinOneVector_apply_zero hm, div_eq_mul_inv]
    exact (h0.add (contDiff_const.mul h1)).mul hinvE
  · change ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ spinOneVector m (p 0) (p 1) 1)
    simp_rw [spinOneVector_apply_one hm, div_eq_mul_inv]
    exact (contDiff_const.add (((h0.add (contDiff_const.mul h1)).mul h0).mul hinvAdd)).mul hinvE
  · change ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ spinOneVector m (p 0) (p 1) 2)
    simp_rw [spinOneVector_apply_two hm, div_eq_mul_inv]
    exact (contDiff_const.add (((h0.add (contDiff_const.mul h1)).mul h1).mul hinvAdd)).mul hinvE

/-- Concrete non-vacuity witness at `λ = 0` inhabiting the Schwartz Plancherel bridge. -/
theorem exists_schwartz_anyonSpinor_zero {m : ℝ} (hm : 0 < m) :
    ∃ (φ : 𝓢(EuclideanSpace ℝ (Fin 2), lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2))
      (v : ℝ × ℝ → ℂ),
      0 < normSqTotal φ ∧ 0 < anyonNormSq v ∧ ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
        (∀ p : EuclideanSpace ℝ (Fin 2), φ p = v (p 0, p 1) • anyonSpinor 0 m p) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let v : ℝ × ℝ → ℂ := fun p ↦ ((b p.1 * b p.2 : ℝ) : ℂ)
  have hv_smooth : ContDiff ℝ ∞ v :=
    Complex.ofRealCLM.contDiff.comp ((b.contDiff.comp contDiff_fst).mul
      (b.contDiff.comp contDiff_snd))
  have hv_supp_box : ∀ p : ℝ × ℝ, p ∉ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 → v p = 0 := fun p hp ↦ by
    have hb0 {x : ℝ} (hx : 2 ≤ |x|) : b x = 0 :=
      b.zero_of_le_dist (by simpa [Real.dist_eq, sub_zero] using hx)
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hp
    rcases hp with (h | h) | (h | h)
    · simp [v, hb0 (show 2 ≤ |p.1| by rw [abs_of_neg (by linarith)]; linarith)]
    · simp [v, hb0 (show 2 ≤ |p.1| by rw [abs_of_pos (by linarith)]; linarith)]
    · simp [v, hb0 (show 2 ≤ |p.2| by rw [abs_of_neg (by linarith)]; linarith)]
    · simp [v, hb0 (show 2 ≤ |p.2| by rw [abs_of_pos (by linarith)]; linarith)]
  have hv_cs : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod isCompact_Icc)
    fun p hp ↦ by by_contra hnot; exact hp (hv_supp_box p hnot)
  let f : EuclideanSpace ℝ (Fin 2) → lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2 :=
    fun p ↦ v (p 0, p 1) • anyonSpinor 0 m p
  have hf_eq : f = fun p ↦ v (p 0, p 1) • embedModeZeroCLM (spinOneVector m (p 0) (p 1)) := by
    ext p n a; simp [f, anyonSpinor_zero_eq_embedModeZero hm]
  have hf_smooth : ContDiff ℝ ∞ f := hf_eq ▸
    (hv_smooth.comp ((contDiff_eucCoord 0).prodMk (contDiff_eucCoord 1))).smul
      (embedModeZeroCLM.contDiff.comp (contDiff_spinOneVector_euclidean hm))
  have hf_cs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) fun p hp ↦ by
      by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hbox : (p 0, p 1) ∉ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := fun hmem ↦ by
        have hnsq : ‖p‖ ^ 2 ≤ 8 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
          have ha0 : |p.ofLp 0| ≤ 2 := abs_le.mpr hmem.1
          have ha1 : |p.ofLp 1| ≤ 2 := abs_le.mpr hmem.2
          have h0 : |p.ofLp 0| ^ 2 ≤ 4 := by
            have := sq_le_sq' (by linarith [abs_nonneg (p.ofLp 0)]) ha0; linarith
          have h1 : |p.ofLp 1| ^ 2 ≤ 4 := by
            have := sq_le_sq' (by linarith [abs_nonneg (p.ofLp 1)]) ha1; linarith
          linarith
        nlinarith [norm_nonneg p]
      exact hp (by simp [f, hv_supp_box (p 0, p 1) hbox])
  let φ := hf_cs.toSchwartzMap hf_smooth
  have hφ_apply : ∀ p, φ p = v (p 0, p 1) • anyonSpinor 0 m p := hf_cs.toSchwartzMap_toFun hf_smooth
  have hnorm_pos : 0 < normSqTotal φ := (normSqTotal_pos_iff φ).2 fun hz ↦ by
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    have hn : ‖φ 0‖ = 1 := (congrArg norm (hφ_apply 0)).trans (by
      rw [norm_smul, anyonSpinor_norm le_rfl hm 0, mul_one]; simp [v, hb0])
    have hφ0 : φ 0 = 0 := congrArg (fun ψ ↦ ψ 0) hz
    rw [hφ0, norm_zero] at hn; norm_num at hn
  exact ⟨φ, v, hnorm_pos, (normSqTotal_eq_anyonNormSq le_rfl hm hφ_apply).symm ▸ hnorm_pos,
    hv_smooth, hv_cs, hφ_apply⟩

/-! ## 3. Unconditional Covariant Non-Radial HUR Lower Bound -/

private lemma continuous_energy2D_prod (m : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ energy2D m p.1 p.2) := by
  simp_rw [energy2D_def]; fun_prop

private lemma continuous_berryConnX_prod {lam m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ berryConnX lam m p.1 p.2) := by
  simp_rw [berryConnX_def]
  have hE := continuous_energy2D_prod m
  refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
  have h1 := energy2D_pos hm p.1 p.2; have h2 := energy2D_add_pos hm p.1 p.2; positivity

private lemma continuous_berryConnY_prod {lam m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ berryConnY lam m p.1 p.2) := by
  simp_rw [berryConnY_def]
  have hE := continuous_energy2D_prod m
  refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
  have h1 := energy2D_pos hm p.1 p.2; have h2 := energy2D_add_pos hm p.1 p.2; positivity

private lemma continuous_quantumMetricXX_prod {lam m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ quantumMetricXX lam m p.1 p.2) := by
  simp_rw [quantumMetricXX_def]; have hE := continuous_energy2D_prod m
  exact Continuous.div (by fun_prop) (by fun_prop) fun p ↦
    by have h1 := energy2D_pos hm p.1 p.2; positivity

private lemma continuous_quantumMetricYY_prod {lam m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ quantumMetricYY lam m p.1 p.2) := by
  simp_rw [quantumMetricYY_def]; have hE := continuous_energy2D_prod m
  exact Continuous.div (by fun_prop) (by fun_prop) fun p ↦
    by have h1 := energy2D_pos hm p.1 p.2; positivity

private lemma ibp_1d_heisenberg {g : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg_c1 : ContDiff ℝ 1 g) (hg_supp : ∀ x, x ∉ Icc (-R) R → g x = 0) :
    ∫ x : ℝ, 2 * (x * (star (deriv g x) * g x).re) = -(∫ x : ℝ, ‖g x‖ ^ 2) := by
  have hg_diff : Differentiable ℝ g := hg_c1.differentiable (by norm_num)
  have hg'_cont : Continuous (deriv g) := by
    have heq : deriv g = fun x ↦ fderiv ℝ g x 1 := by
      ext x; exact (hg_diff x).hasFDerivAt.hasDerivAt.deriv
    rw [heq]; exact (hg_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hg'_supp : ∀ x, x ∉ Icc (-R) R → deriv g x = 0 := fun x hx ↦
    ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isClosed_Icc.isOpen_compl.mem_nhds hx) fun y hy ↦ hg_supp y hy)).deriv
  have hint1 : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ ‖g x‖ ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun x hx ↦ by by_contra hn; exact hx (by simp [hg_supp x hn]))
  have hint2 : Integrable (fun x : ℝ ↦ 2 * (x * (star (deriv g x) * g x).re)) :=
    (by fun_prop : Continuous fun x : ℝ ↦
      2 * (x * (star (deriv g x) * g x).re)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun x hx ↦ by by_contra hn; exact hx (by simp [hg_supp x hn, hg'_supp x hn]))
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ u * ‖g u‖ ^ 2)
      (‖g x‖ ^ 2 + 2 * (x * (star (deriv g x) * g x).re)) x := fun x ↦ by
    have hgx := (hg_diff x).hasDerivAt
    have hre : HasDerivAt (fun u ↦ (g u).re) (deriv g x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hgx
    have him : HasDerivAt (fun u ↦ (g u).im) (deriv g x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hgx
    have hnsq : HasDerivAt (fun u ↦ ‖g u‖ ^ 2) (2 * (star (deriv g x) * g x).re) x := by
      rw [show (fun u ↦ ‖g u‖ ^ 2) = fun u ↦ (g u).re ^ 2 + (g u).im ^ 2 by
        ext u; rw [Complex.sq_norm, Complex.normSq_apply]; ring]
      convert (hre.pow 2).add (him.pow 2) using 1
      simp [Complex.mul_re]; ring
    exact ((hasDerivAt_id x).mul hnsq).congr_deriv (by dsimp only [id_eq]; ring)
  have hInt : ∫ x in (-(R + 1))..(R + 1),
      (‖g x‖ ^ 2 + 2 * (x * (star (deriv g x) * g x).re)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hint1.add hint2).intervalIntegrable,
      hg_supp _ (fun h ↦ by linarith [h.2]), hg_supp _ (fun h ↦ by linarith [h.1])]; simp
  have hfull : ∫ x : ℝ, (‖g x‖ ^ 2 + 2 * (x * (star (deriv g x) * g x).re)) =
      ∫ x in (-(R + 1))..(R + 1), (‖g x‖ ^ 2 + 2 * (x * (star (deriv g x) * g x).re)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]; symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hn : x ∉ Icc (-R) R := fun hm ↦ hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
    simp [hg_supp x hn, hg'_supp x hn]
  have hadd : ∫ x : ℝ, (‖g x‖ ^ 2 + 2 * (x * (star (deriv g x) * g x).re)) =
      (∫ x : ℝ, ‖g x‖ ^ 2) + ∫ x : ℝ, 2 * (x * (star (deriv g x) * g x).re) :=
    integral_add hint1 hint2
  linarith

private lemma heisenberg_quad_disc {N P D : ℝ} (hN : 0 < N) (hP : 0 ≤ P)
    (hquad : ∀ t : ℝ, 0 ≤ D + t ^ 2 * P - t * N) : N ^ 2 ≤ 4 * P * D := by
  by_cases hP0 : P = 0
  · subst hP0
    have := hquad ((D + 1) / N); rw [mul_zero, add_zero, div_mul_cancel₀ _ hN.ne'] at this
    linarith
  · have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
    have hmin := hquad (N / (2 * P))
    have hid : D + (N / (2 * P)) ^ 2 * P - N / (2 * P) * N = (4 * P * D - N ^ 2) / (4 * P) := by
      field_simp; ring
    rw [hid, div_nonneg_iff] at hmin; rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma heisenberg_coord_quarter {v : ℝ × ℝ → ℂ} (hv_norm : 0 < anyonNormSq v)
    {coord A g : ℝ × ℝ → ℝ} {dv : ℝ × ℝ → ℂ} {covar : ℝ × ℝ → ℝ}
    (hg_nn : ∀ p, 0 ≤ g p)
    (hcovar : ∀ p, covar p = ‖dv p + I * (A p : ℂ) * v p‖ ^ 2 + g p * ‖v p‖ ^ 2)
    (hiP : Integrable (fun p ↦ coord p ^ 2 * ‖v p‖ ^ 2))
    (hiD : Integrable (fun p ↦ ‖dv p + I * (A p : ℂ) * v p‖ ^ 2))
    (hiC : Integrable (fun p ↦ 2 * (coord p * (star (dv p) * v p).re)))
    (hi_cov : Integrable covar)
    (hibp : ∫ p : ℝ × ℝ, 2 * (coord p * (star (dv p) * v p).re) = -(anyonNormSq v)) :
    1 / 4 ≤ ((∫ p : ℝ × ℝ, covar p) / anyonNormSq v) *
        ((∫ p : ℝ × ℝ, coord p ^ 2 * ‖v p‖ ^ 2) / anyonNormSq v) ∧
      0 ≤ (∫ p : ℝ × ℝ, covar p) / anyonNormSq v ∧
      0 ≤ (∫ p : ℝ × ℝ, coord p ^ 2 * ‖v p‖ ^ 2) / anyonNormSq v := by
  have hsq_id (a q : ℝ) (u v₀ : ℂ) (t : ℝ) :
      ‖u + I * (a : ℂ) * v₀ + (t : ℂ) * (q : ℂ) * v₀‖ ^ 2 =
        ‖u + I * (a : ℂ) * v₀‖ ^ 2 + t ^ 2 * (q ^ 2 * ‖v₀‖ ^ 2) +
          t * (2 * (q * (star u * v₀).re)) := by
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have hdisc : anyonNormSq v ^ 2 ≤ 4 * (∫ p : ℝ × ℝ, coord p ^ 2 * ‖v p‖ ^ 2) *
      (∫ p : ℝ × ℝ, ‖dv p + I * (A p : ℂ) * v p‖ ^ 2) := by
    refine heisenberg_quad_disc hv_norm (integral_nonneg fun _ ↦ by positivity) fun t ↦ ?_
    have h0 : 0 ≤ ∫ p : ℝ × ℝ, ‖dv p + I * (A p : ℂ) * v p +
        (t : ℂ) * (coord p : ℂ) * v p‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    simp_rw [hsq_id] at h0
    have h2 : Integrable (fun p ↦ t ^ 2 * (coord p ^ 2 * ‖v p‖ ^ 2)) := hiP.const_mul (t ^ 2)
    have h12 : Integrable (fun p ↦ ‖dv p + I * (A p : ℂ) * v p‖ ^ 2 +
        t ^ 2 * (coord p ^ 2 * ‖v p‖ ^ 2)) := hiD.add h2
    rw [integral_add h12 (hiC.const_mul t), integral_add hiD h2,
      integral_const_mul, integral_const_mul, hibp] at h0
    linarith
  have hle : ∫ p : ℝ × ℝ, ‖dv p + I * (A p : ℂ) * v p‖ ^ 2 ≤ ∫ p : ℝ × ℝ, covar p :=
    integral_mono hiD hi_cov fun p ↦ by
      rw [hcovar p]; linarith [mul_nonneg (hg_nn p) (sq_nonneg ‖v p‖)]
  have hnum : anyonNormSq v ^ 2 ≤
      4 * (∫ p : ℝ × ℝ, coord p ^ 2 * ‖v p‖ ^ 2) * ∫ p : ℝ × ℝ, covar p :=
    hdisc.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  refine ⟨?_, div_nonneg (integral_nonneg fun p ↦ by rw [hcovar p]; have := hg_nn p; positivity)
    hv_norm.le, div_nonneg (integral_nonneg fun _ ↦ by positivity) hv_norm.le⟩
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma cauchy_schwarz_2d_hur {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hAC : 1 / 4 ≤ A * C) (hBD : 1 / 4 ≤ B * D) :
    1 ≤ (A + B) * (C + D) := by
  have hprod : 1 / 16 ≤ (A * D) * (B * C) := by
    calc (1 / 16 : ℝ) = (1 / 4) * (1 / 4) := by norm_num
      _ ≤ (A * C) * (B * D) := mul_le_mul hAC hBD (by norm_num) (mul_nonneg hA hC)
      _ = (A * D) * (B * C) := by ring
  have hsq : 1 / 4 ≤ (A * D + B * C) ^ 2 := by nlinarith [sq_nonneg (A * D - B * C)]
  have hsum : 1 / 2 ≤ A * D + B * C := by nlinarith [mul_nonneg hA hD, mul_nonneg hB hC]
  linarith [show (A + B) * (C + D) = A * C + B * D + (A * D + B * C) by ring]

/-- Unconditional covariant non-radial Heisenberg uncertainty relation: `1 ≤ anyonHURProduct` for
all `0 ≤ λ`, `0 < m`, and nonzero `C^1` compactly supported momentum envelopes `v : ℝ × ℝ → ℂ`. -/
theorem anyonHURProduct_ge_one_nonradial {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} (hv_c1 : ContDiff ℝ 1 v) (hv_cs : HasCompactSupport v)
    (hv_norm : 0 < anyonNormSq v) :
    1 ≤ anyonHURProduct lam m v := by
  obtain ⟨R₀, hR₀⟩ := hv_cs.isBounded.subset_ball (0 : ℝ × ℝ)
  let R := max R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRsub : tsupport v ⊆ Metric.ball (0 : ℝ × ℝ) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hv_box : ∀ p : ℝ × ℝ, p ∉ Icc (-R) R ×ˢ Icc (-R) R → v p = 0 := fun p hp ↦ by
    by_contra hne
    have hmem : p ∈ Metric.ball (0 : ℝ × ℝ) R := hRsub (subset_closure hne)
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hmem
    exact hp ⟨abs_le.mp ((le_max_left _ _).trans hmem.le),
      abs_le.mp ((le_max_right _ _).trans hmem.le)⟩
  let vx : ℝ × ℝ → ℂ := fun p ↦ deriv (fun x ↦ v (x, p.2)) p.1
  let vy : ℝ × ℝ → ℂ := fun p ↦ deriv (fun y ↦ v (p.1, y)) p.2
  have hv_diff : Differentiable ℝ v := hv_c1.differentiable (by norm_num)
  have hfd_cont : Continuous (fderiv ℝ v) := hv_c1.continuous_fderiv (by norm_num)
  have hvx_cont : Continuous vx := by
    rw [show vx = fun p ↦ fderiv ℝ v p (1, 0) from funext fun p ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hv_diff p).hasFDerivAt.comp_hasDerivAt p.1 hd).deriv]
    exact hfd_cont.clm_apply continuous_const
  have hvy_cont : Continuous vy := by
    rw [show vy = fun p ↦ fderiv ℝ v p (0, 1) from funext fun p ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((hv_diff p).hasFDerivAt.comp_hasDerivAt p.2 hd).deriv]
    exact hfd_cont.clm_apply continuous_const
  have hopen : IsOpen (Icc (-R) R ×ˢ Icc (-R) R)ᶜ := (isClosed_Icc.prod isClosed_Icc).isOpen_compl
  have hvx_box : ∀ p : ℝ × ℝ, p ∉ Icc (-R) R ×ˢ Icc (-R) R → vx p = 0 := fun p hp ↦
    ((hasDerivAt_const p.1 (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      ((by fun_prop : ContinuousAt (fun x : ℝ ↦ (x, p.2)) p.1) (hopen.mem_nhds hp))
      fun x hx ↦ hv_box (x, p.2) hx)).deriv
  have hvy_box : ∀ p : ℝ × ℝ, p ∉ Icc (-R) R ×ˢ Icc (-R) R → vy p = 0 := fun p hp ↦
    ((hasDerivAt_const p.2 (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      ((by fun_prop : ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2) (hopen.mem_nhds hp))
      fun y hy ↦ hv_box (p.1, y) hy)).deriv
  have hcs_prod (f : ℝ × ℝ → ℝ) (hf_cont : Continuous f)
      (hf_box : ∀ p, p ∉ Icc (-R) R ×ˢ Icc (-R) R → f p = 0) : Integrable f :=
    hf_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
        fun p hp ↦ by by_contra hn; exact hp (hf_box p hn))
  have hAx := continuous_berryConnX_prod (lam := lam) hm
  have hAy := continuous_berryConnY_prod (lam := lam) hm
  have hgxx := continuous_quantumMetricXX_prod (lam := lam) hm
  have hgyy := continuous_quantumMetricYY_prod (lam := lam) hm
  have hi_N : Integrable (fun p : ℝ × ℝ ↦ ‖v p‖ ^ 2) :=
    hcs_prod _ (by fun_prop) fun p hp ↦ by simp [hv_box p hp]
  have hi_Px : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * ‖v p‖ ^ 2) :=
    hcs_prod _ (by fun_prop) fun p hp ↦ by simp [hv_box p hp]
  have hi_Py : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * ‖v p‖ ^ 2) :=
    hcs_prod _ (by fun_prop) fun p hp ↦ by simp [hv_box p hp]
  have hi_Dx : Integrable (fun p : ℝ × ℝ ↦
      ‖vx p + I * (berryConnX lam m p.1 p.2 : ℂ) * v p‖ ^ 2) :=
    hcs_prod _ (by fun_prop) fun p hp ↦ by simp [hv_box p hp, hvx_box p hp]
  have hi_Dy : Integrable (fun p : ℝ × ℝ ↦
      ‖vy p + I * (berryConnY lam m p.1 p.2 : ℂ) * v p‖ ^ 2) :=
    hcs_prod _ (by fun_prop) fun p hp ↦ by simp [hv_box p hp, hvy_box p hp]
  have hi_Cx : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * (star (vx p) * v p).re)) :=
    hcs_prod _ (by fun_prop) fun p hp ↦ by simp [hv_box p hp, hvx_box p hp]
  have hi_Cy : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.2 * (star (vy p) * v p).re)) :=
    hcs_prod _ (by fun_prop) fun p hp ↦ by simp [hv_box p hp, hvy_box p hp]
  have hi_dispX : Integrable (fun p : ℝ × ℝ ↦ covarDispersionX lam m p.1 p.2 (v p) (vx p)) := by
    simp_rw [covarDispersionX_eq_metric]
    exact hi_Dx.add (hcs_prod _ (by fun_prop) fun p hp ↦ by simp [hv_box p hp])
  have hi_dispY : Integrable (fun p : ℝ × ℝ ↦ covarDispersionY lam m p.1 p.2 (v p) (vy p)) := by
    simp_rw [covarDispersionY_eq_metric]
    exact hi_Dy.add (hcs_prod _ (by fun_prop) fun p hp ↦ by simp [hv_box p hp])
  have hibp_x : ∫ p : ℝ × ℝ, 2 * (p.1 * (star (vx p) * v p).re) = -(anyonNormSq v) := by
    rw [anyonNormSq_apply, Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hi_Cx,
      integral_prod_symm _ hi_N, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun py ↦ ibp_1d_heisenberg hRpos
      (hv_c1.comp (contDiff_id.prodMk contDiff_const)) fun x hx ↦ hv_box (x, py) fun hm ↦ hx hm.1)
  have hibp_y : ∫ p : ℝ × ℝ, 2 * (p.2 * (star (vy p) * v p).re) = -(anyonNormSq v) := by
    rw [anyonNormSq_apply, Measure.volume_eq_prod ℝ ℝ, integral_prod _ hi_Cy,
      integral_prod _ hi_N, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun px ↦ ibp_1d_heisenberg hRpos
      (hv_c1.comp (contDiff_const.prodMk contDiff_id)) fun y hy ↦ hv_box (px, y) fun hm ↦ hy hm.2)
  rcases heisenberg_coord_quarter hv_norm (fun p ↦ (quantumMetricXX_pos hlam hm p.1 p.2).le)
    (fun p ↦ covarDispersionX_eq_metric lam m p.1 p.2 (v p) (vx p)) hi_Px hi_Dx hi_Cx hi_dispX
    hibp_x with ⟨hAC, hAX_nn, hCX_nn⟩
  rcases heisenberg_coord_quarter hv_norm (fun p ↦ (quantumMetricYY_pos hlam hm p.1 p.2).le)
    (fun p ↦ covarDispersionY_eq_metric lam m p.1 p.2 (v p) (vy p)) hi_Py hi_Dy hi_Cy hi_dispY
    hibp_y with ⟨hBD, hBY_nn, hDY_nn⟩
  have hCD : (∫ p : ℝ × ℝ, p.1 ^ 2 * ‖v p‖ ^ 2) / anyonNormSq v +
      (∫ p : ℝ × ℝ, p.2 ^ 2 * ‖v p‖ ^ 2) / anyonNormSq v = anyonMomDispersionSq v := by
    rw [anyonMomDispersionSq_apply, ← add_div, ← integral_add hi_Px hi_Py]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring)
  rw [anyonHURProduct_apply, anyonDispersionR_apply, anyonDispersionX_apply, anyonDispersionY_apply,
    ← hCD]
  exact Real.one_le_sqrt.mpr (cauchy_schwarz_2d_hur hAX_nn hBY_nn hCX_nn hDY_nn hAC hBD)

/-! ## 4. Dimensionless Variational Potentials, ODE Rescalings, and AM-GM Scaling Bound -/

/-- Printed dimensionless radial HUR potential `2 U_{(d, λ)}^{(r,p)}(q)`
(`EPL_clean.tex:316-317`). -/
def paperHurPotentialTwo (d lam q : ℝ) : ℝ :=
  -q ^ 2 * d ^ 4 / (1 + q ^ 2 * d ^ 2) ^ 2 +
    lam * d ^ 2 * (1 / (q ^ 2 * d ^ 2 + 1) + 2 * lam + 1) -
    4 * (lam - 1) * (√(q ^ 2 * d ^ 2 + 1) - 1) * (lam * √(q ^ 2 * d ^ 2 + 1) + 1) /
      (q ^ 2 * √(q ^ 2 * d ^ 2 + 1)) + q ^ 2

theorem paperHurPotentialTwo_def : paperHurPotentialTwo = fun d lam q ↦
    -q ^ 2 * d ^ 4 / (1 + q ^ 2 * d ^ 2) ^ 2 +
      lam * d ^ 2 * (1 / (q ^ 2 * d ^ 2 + 1) + 2 * lam + 1) -
      4 * (lam - 1) * (√(q ^ 2 * d ^ 2 + 1) - 1) * (lam * √(q ^ 2 * d ^ 2 + 1) + 1) /
        (q ^ 2 * √(q ^ 2 * d ^ 2 + 1)) + q ^ 2 := by
  funext _ _ _; rw [paperHurPotentialTwo]

@[simp] theorem paperHurPotentialTwo_apply (d lam q : ℝ) :
    paperHurPotentialTwo d lam q =
      -q ^ 2 * d ^ 4 / (1 + q ^ 2 * d ^ 2) ^ 2 +
        lam * d ^ 2 * (1 / (q ^ 2 * d ^ 2 + 1) + 2 * lam + 1) -
        4 * (lam - 1) * (√(q ^ 2 * d ^ 2 + 1) - 1) * (lam * √(q ^ 2 * d ^ 2 + 1) + 1) /
          (q ^ 2 * √(q ^ 2 * d ^ 2 + 1)) + q ^ 2 := by
  rw [paperHurPotentialTwo]

/-- Corrected dimensionless radial HUR potential `q² + d² truePotentialRP lam 1 (d * q)`. -/
def trueHurPotentialTwo (d lam q : ℝ) : ℝ :=
  q ^ 2 + d ^ 2 * truePotentialRP lam 1 (d * q)

theorem trueHurPotentialTwo_def : trueHurPotentialTwo = fun d lam q ↦
    q ^ 2 + d ^ 2 * truePotentialRP lam 1 (d * q) := by
  funext _ _ _; rw [trueHurPotentialTwo]

@[simp] theorem trueHurPotentialTwo_apply (d lam q : ℝ) :
    trueHurPotentialTwo d lam q = q ^ 2 + d ^ 2 * truePotentialRP lam 1 (d * q) := by
  rw [trueHurPotentialTwo]

private lemma energy2D_mul_rescaling {m : ℝ} (hm : 0 < m) (d q : ℝ) :
    energy2D m (m * d * q) 0 = m * √(q ^ 2 * d ^ 2 + 1) := by
  rw [energy2D_apply, show m ^ 2 + (m * d * q) ^ 2 + 0 ^ 2 = m ^ 2 * (q ^ 2 * d ^ 2 + 1) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hm.le]

/-- Exact rescaling identity for `trueHurPotentialTwo` under `p = m * d * q`. -/
theorem trueHurPotentialTwo_eq_rescaled {lam m : ℝ} (hm : 0 < m) (d q : ℝ) :
    (m * d) ^ 2 * truePotentialRP lam m (m * d * q) + q ^ 2 = trueHurPotentialTwo d lam q := by
  rw [trueHurPotentialTwo_apply, truePotentialRP_apply, truePotentialRP_apply,
    energy2D_mul_rescaling hm, energy2D_apply,
    show (1 : ℝ) ^ 2 + (d * q) ^ 2 + 0 ^ 2 = q ^ 2 * d ^ 2 + 1 by ring]
  have hs : 0 < √(q ^ 2 * d ^ 2 + 1) := by positivity
  have h1 : √(q ^ 2 * d ^ 2 + 1) + 1 ≠ 0 := by positivity
  field_simp [hm.ne', hs.ne', h1]
  ring

/-- Exact rescaling identity for `paperHurPotentialTwo` under `p = m * d * q`. -/
theorem paperHurPotentialTwo_eq_rescaled {lam m d q : ℝ} (hm : 0 < m) (hd : d ≠ 0)
    (hq : q ≠ 0) :
    (m * d) ^ 2 * paperPotentialRP lam m (m * d * q) + q ^ 2 = paperHurPotentialTwo d lam q := by
  have hp2 := paperPotentialRP_eq_two_mul_true (lam := lam) hm
    (mul_ne_zero (mul_ne_zero hm.ne' hd) hq)
  have ht := trueHurPotentialTwo_eq_rescaled (lam := lam) hm d q
  rw [trueHurPotentialTwo_apply] at ht
  have htd : (m * d) ^ 2 * truePotentialRP lam m (m * d * q) =
      d ^ 2 * truePotentialRP lam 1 (d * q) := by linarith
  rw [hp2, mul_left_comm, htd]
  rw [truePotentialRP_apply, paperHurPotentialTwo_apply, energy2D_apply,
    show (1 : ℝ) ^ 2 + (d * q) ^ 2 + 0 ^ 2 = q ^ 2 * d ^ 2 + 1 by ring]
  set s := √(q ^ 2 * d ^ 2 + 1)
  have hs : 0 < s := by positivity
  have hs1 : s + 1 ≠ 0 := by positivity
  have hs2 : s ^ 2 = q ^ 2 * d ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hq2d2 : q ^ 2 * d ^ 2 = s ^ 2 - 1 := by linarith
  have hdiv : (s - 1) / q ^ 2 = d ^ 2 / (s + 1) := by
    rw [div_eq_div_iff (pow_ne_zero 2 hq) hs1]; linear_combination hs2
  have h1s : 1 + q ^ 2 * d ^ 2 = s ^ 2 := by linarith
  have hs1' : q ^ 2 * d ^ 2 + 1 = s ^ 2 := by linarith
  have hqd4 : -q ^ 2 * d ^ 4 = -(s ^ 2 - 1) * d ^ 2 := by
    calc -q ^ 2 * d ^ 4 = -(q ^ 2 * d ^ 2) * d ^ 2 := by ring
      _ = -(s ^ 2 - 1) * d ^ 2 := by rw [hq2d2]
  have hterm3 : 4 * (lam - 1) * (s - 1) * (lam * s + 1) / (q ^ 2 * s) =
      4 * d ^ 2 * (lam - 1) * (lam * s + 1) / (s * (s + 1)) := by
    calc 4 * (lam - 1) * (s - 1) * (lam * s + 1) / (q ^ 2 * s)
        = 4 * (lam - 1) * ((s - 1) / q ^ 2) * (lam * s + 1) / s := by ring
      _ = 4 * (lam - 1) * (d ^ 2 / (s + 1)) * (lam * s + 1) / s := by rw [hdiv]
      _ = 4 * d ^ 2 * (lam - 1) * (lam * s + 1) / (s * (s + 1)) := by
          field_simp [hs.ne', hs1]
  rw [hqd4, h1s, hs1', hterm3]
  field_simp [hs.ne', hs1]
  ring

/-- Factor-of-2 discrepancy in the spin-geometry potential relative to `q²`. -/
theorem paperHurPotentialTwo_sub_q_sq_eq_two_mul {d lam q : ℝ} (hd : d ≠ 0) (hq : q ≠ 0) :
    paperHurPotentialTwo d lam q - q ^ 2 = 2 * (trueHurPotentialTwo d lam q - q ^ 2) := by
  have hp := paperHurPotentialTwo_eq_rescaled (lam := lam) zero_lt_one hd hq
  have ht := trueHurPotentialTwo_eq_rescaled (lam := lam) zero_lt_one d q
  have h2 := paperPotentialRP_eq_two_mul_true (lam := lam) zero_lt_one
    (mul_ne_zero (mul_ne_zero one_ne_zero hd) hq)
  rw [← hp, ← ht, h2]; ring

/-- 2D radial differential operator `-∂_q² - q⁻¹ ∂_q`. -/
def radLaplacianOp (f : ℝ → ℂ) (q : ℝ) : ℂ :=
  -(deriv (deriv f) q) - (q⁻¹ : ℂ) * deriv f q

theorem radLaplacianOp_def : radLaplacianOp = fun (f : ℝ → ℂ) (q : ℝ) ↦
    -(deriv (deriv f) q) - (q⁻¹ : ℂ) * deriv f q := by
  funext _ _; rw [radLaplacianOp]

@[simp] theorem radLaplacianOp_apply (f : ℝ → ℂ) (q : ℝ) :
    radLaplacianOp f q = -(deriv (deriv f) q) - (q⁻¹ : ℂ) * deriv f q := by
  rw [radLaplacianOp]

private lemma hur_ode_rescaling_gen {V U : ℝ → ℝ} {v w : ℝ → ℂ} {m d dR dP gam q : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hq : 0 < q) (hdR : 0 < dR) (hdP : 0 < dP)
    (hscale : (m * d) ^ 4 = dP / dR) (hgam : gam = √(dR * dP))
    (hVU : (m * d) ^ 2 * V (m * d * q) + q ^ 2 = U q)
    (hv : ∀ r ∈ Ioi (0 : ℝ), DifferentiableAt ℝ v r)
    (hdv : DifferentiableAt ℝ (deriv v) (m * d * q))
    (hw : ∀ t ∈ Ioi (0 : ℝ), w t = v (m * d * t)) :
    (dP : ℂ) * (radLaplacianOp v (m * d * q) + (V (m * d * q) : ℂ) * v (m * d * q)) +
        (((m * d * q) ^ 2 * dR - 2 * gam ^ 2 : ℝ) : ℂ) * v (m * d * q) = 0 ↔
      (1 / 2 : ℂ) * (radLaplacianOp w q + (U q : ℂ) * w q) = (gam : ℂ) * w q := by
  set c : ℝ := m * d
  have hc : 0 < c := mul_pos hm hd
  have hdw_eq : ∀ t ∈ Ioi (0 : ℝ), deriv w t = (c : ℂ) * deriv v (c * t) := by
    intro t ht
    have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hcomp := (hv (c * t) (mul_pos hc ht)).hasDerivAt.scomp t hmul
    have heq : ∀ᶠ s in 𝓝 t, w s = v (c * s) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hw s hs
    rw [(hcomp.congr_of_eventuallyEq heq).deriv, Complex.real_smul]
  have hd2w : deriv (deriv w) q = (c : ℂ) ^ 2 * deriv (deriv v) (c * q) := by
    have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c q := by simpa using (hasDerivAt_id q).const_mul c
    have hcomp := hdv.hasDerivAt.scomp q hmul
    have hsm : HasDerivAt (fun s : ℝ ↦ (c : ℂ) * deriv v (c * s))
        ((c : ℂ) * ((c : ℝ) • deriv (deriv v) (c * q))) q := hcomp.const_mul (c : ℂ)
    have heq : ∀ᶠ s in 𝓝 q, deriv w s = (c : ℂ) * deriv v (c * s) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hq) fun s hs ↦ hdw_eq s hs
    rw [(hsm.congr_of_eventuallyEq heq).deriv, Complex.real_smul]; ring
  have hlap : radLaplacianOp w q = (c : ℂ) ^ 2 * radLaplacianOp v (c * q) := by
    rw [radLaplacianOp_apply, radLaplacianOp_apply, hd2w, hdw_eq q hq]
    have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    push_cast; field_simp
  have hgam_pos : 0 < gam := hgam ▸ Real.sqrt_pos.mpr (mul_pos hdR hdP)
  have hgam_sq : gam ^ 2 = dR * dP := hgam ▸ Real.sq_sqrt (mul_pos hdR hdP).le
  have hgam_c2 : gam * c ^ 2 = dP := by
    have hsq : (gam * c ^ 2) ^ 2 = dP ^ 2 := by
      calc (gam * c ^ 2) ^ 2 = gam ^ 2 * c ^ 4 := by ring
        _ = (dR * dP) * (dP / dR) := by rw [hgam_sq, hscale]
        _ = dP ^ 2 := by field_simp [hdR.ne']
    nlinarith [mul_pos hgam_pos (sq_pos_of_pos hc)]
  have hgam_dR : gam = dR * c ^ 2 := by
    have hsq : gam ^ 2 = (dR * c ^ 2) ^ 2 := by
      calc gam ^ 2 = dR * dP := hgam_sq
        _ = dR * (dR * (dP / dR)) := by field_simp [hdR.ne']
        _ = (dR * c ^ 2) ^ 2 := by rw [← hscale]; ring
    nlinarith [hgam_pos, mul_pos hdR (sq_pos_of_pos hc)]
  have h2gam : (2 * (gam : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hgam_pos.ne')
  rw [← sub_eq_zero]
  have hid : (2 * (gam : ℂ)) *
      ((1 / 2 : ℂ) * (radLaplacianOp w q + (U q : ℂ) * w q) - (gam : ℂ) * w q) =
      (dP : ℂ) * (radLaplacianOp v (c * q) + (V (c * q) : ℂ) * v (c * q)) +
        (((c * q) ^ 2 * dR - 2 * gam ^ 2 : ℝ) : ℂ) * v (c * q) := by
    rw [hlap, hw q hq, ← hVU]
    have hc2_dP : (gam : ℂ) * (c : ℂ) ^ 2 = (dP : ℂ) := by exact_mod_cast hgam_c2
    have hq_dR : (gam : ℂ) * (q : ℂ) ^ 2 = ((c * q) ^ 2 * dR : ℂ) := by
      calc (gam : ℂ) * (q : ℂ) ^ 2 = ((dR * c ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ 2 := by rw [hgam_dR]
        _ = ((c * q) ^ 2 * dR : ℂ) := by push_cast; ring
    calc (2 * (gam : ℂ)) * ((1 / 2 : ℂ) * ((c : ℂ) ^ 2 * radLaplacianOp v (c * q) +
          ((c ^ 2 * V (c * q) + q ^ 2 : ℝ) : ℂ) * v (c * q)) - (gam : ℂ) * v (c * q))
        = (gam : ℂ) * (c : ℂ) ^ 2 * radLaplacianOp v (c * q) +
          ((gam : ℂ) * (c : ℂ) ^ 2) * (V (c * q) : ℂ) * v (c * q) +
          ((gam : ℂ) * (q : ℂ) ^ 2) * v (c * q) - 2 * (gam : ℂ) ^ 2 * v (c * q) := by
          push_cast; ring
      _ = (dP : ℂ) * (radLaplacianOp v (c * q) + (V (c * q) : ℂ) * v (c * q)) +
          (((c * q) ^ 2 * dR - 2 * gam ^ 2 : ℝ) : ℂ) * v (c * q) := by
          rw [hc2_dP, hq_dR]; push_cast; ring
  rw [sub_zero, ← hid, mul_eq_zero, or_iff_right h2gam, sub_eq_zero]

/-- Exact ODE rescaling equivalence between `EPL_clean.tex:305-306` and
`EPL_clean.tex:310-311` for the printed potential. -/
theorem paperHur_ode_rescaling {lam m d dR dP gam q : ℝ} {v w : ℝ → ℂ}
    (hm : 0 < m) (hd : 0 < d) (hq : 0 < q) (hdR : 0 < dR) (hdP : 0 < dP)
    (hscale : (m * d) ^ 4 = dP / dR) (hgam : gam = √(dR * dP))
    (hv : ∀ r ∈ Ioi (0 : ℝ), DifferentiableAt ℝ v r)
    (hdv : DifferentiableAt ℝ (deriv v) (m * d * q))
    (hw : ∀ t ∈ Ioi (0 : ℝ), w t = v (m * d * t)) :
    (dP : ℂ) * (radLaplacianOp v (m * d * q) +
        (paperPotentialRP lam m (m * d * q) : ℂ) * v (m * d * q)) +
        (((m * d * q) ^ 2 * dR - 2 * gam ^ 2 : ℝ) : ℂ) * v (m * d * q) = 0 ↔
      (1 / 2 : ℂ) * (radLaplacianOp w q + (paperHurPotentialTwo d lam q : ℂ) * w q) =
        (gam : ℂ) * w q :=
  hur_ode_rescaling_gen hm hd hq hdR hdP hscale hgam
    (paperHurPotentialTwo_eq_rescaled hm hd.ne' hq.ne') hv hdv hw

/-- Exact ODE rescaling equivalence for the corrected radial potential `truePotentialRP`. -/
theorem trueHur_ode_rescaling {lam m d dR dP gam q : ℝ} {v w : ℝ → ℂ}
    (hm : 0 < m) (hd : 0 < d) (hq : 0 < q) (hdR : 0 < dR) (hdP : 0 < dP)
    (hscale : (m * d) ^ 4 = dP / dR) (hgam : gam = √(dR * dP))
    (hv : ∀ r ∈ Ioi (0 : ℝ), DifferentiableAt ℝ v r)
    (hdv : DifferentiableAt ℝ (deriv v) (m * d * q))
    (hw : ∀ t ∈ Ioi (0 : ℝ), w t = v (m * d * t)) :
    (dP : ℂ) * (radLaplacianOp v (m * d * q) +
        (truePotentialRP lam m (m * d * q) : ℂ) * v (m * d * q)) +
        (((m * d * q) ^ 2 * dR - 2 * gam ^ 2 : ℝ) : ℂ) * v (m * d * q) = 0 ↔
      (1 / 2 : ℂ) * (radLaplacianOp w q + (trueHurPotentialTwo d lam q : ℂ) * w q) =
        (gam : ℂ) * w q :=
  hur_ode_rescaling_gen hm hd hq hdR hdP hscale hgam
    (trueHurPotentialTwo_eq_rescaled hm d q) hv hdv hw

/-- Dimensionless 2D radial variational Rayleigh quotient for potential `V`. -/
def hurRayleigh (V : ℝ → ℝ) (w : ℝ → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (∫ q in Ioi (0 : ℝ), q * (‖deriv w q‖ ^ 2 + V q * ‖w q‖ ^ 2)) /
    (∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2)

theorem hurRayleigh_def : hurRayleigh = fun V w ↦
    (1 / 2 : ℝ) * (∫ q in Ioi (0 : ℝ), q * (‖deriv w q‖ ^ 2 + V q * ‖w q‖ ^ 2)) /
      (∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2) := by
  funext _ _; rw [hurRayleigh]

@[simp] theorem hurRayleigh_apply (V : ℝ → ℝ) (w : ℝ → ℂ) :
    hurRayleigh V w = (1 / 2 : ℝ) *
      (∫ q in Ioi (0 : ℝ), q * (‖deriv w q‖ ^ 2 + V q * ‖w q‖ ^ 2)) /
      (∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2) := by
  rw [hurRayleigh]

private lemma integrableOn_Ioi_comp_mul {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun q : ℝ ↦ g (c * q)) (Ioi 0) := by
  have h1 : Integrable ((Ioi (0 : ℝ)).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hg
  have h2 : Integrable (fun q : ℝ ↦ (Ioi (0 : ℝ)).indicator g (c * q)) :=
    (integrable_comp_mul_left_iff ((Ioi (0 : ℝ)).indicator g) hc.ne').2 h1
  have heq : (fun q : ℝ ↦ (Ioi (0 : ℝ)).indicator g (c * q)) =
      (Ioi (0 : ℝ)).indicator (fun q : ℝ ↦ g (c * q)) := by
    ext q; by_cases hq : 0 < q <;> simp [Set.indicator, hq, mul_pos_iff_of_pos_left hc]
  rwa [heq, integrable_indicator_iff measurableSet_Ioi] at h2

private lemma truePotentialRP_pos {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (r : ℝ) :
    0 < truePotentialRP lam m r := by
  rw [truePotentialRP_apply]
  have hE := energy2D_pos hm r 0; have hEadd := energy2D_add_pos hm r 0
  have hEm : 0 ≤ energy2D m r 0 - m := sub_nonneg.mpr (le_energy2D hm.le r 0)
  have h1 : 0 < (lam * energy2D m r 0 ^ 2 + m ^ 2) * (energy2D m r 0 ^ 2 + m ^ 2) /
      (2 * m ^ 2 * energy2D m r 0 ^ 4) := by positivity
  have h2 : 0 ≤ (energy2D m r 0 * lam + m) ^ 2 * (energy2D m r 0 - m) /
      (energy2D m r 0 ^ 2 * m ^ 2 * (energy2D m r 0 + m)) := by positivity
  linarith

private lemma hurRayleigh_trueHurPotentialTwo_eq {lam m d : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (hd : 0 < d) {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ} {w : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0))
    (hv3 : IntegrableOn (fun r ↦ r ^ 3 * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv_pos : 0 < ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2)
    (hw : ∀ q ∈ Ioi (0 : ℝ), w q = v_rad (m * d * q)) :
    hurRayleigh (trueHurPotentialTwo d lam) w =
      (1 / 2 : ℝ) * ((m * d) ^ 2 * anyonDispersionR lam m v +
        (m * d)⁻¹ ^ 2 * anyonMomDispersionSq v) ∧
      0 < anyonDispersionR lam m v ∧ 0 ≤ anyonMomDispersionSq v := by
  set c : ℝ := m * d
  have hc : 0 < c := mul_pos hm hd
  have hcont_pot : Continuous (truePotentialRP lam m) := by
    change Continuous fun r ↦ _; simp_rw [truePotentialRP_def, energy2D_def]
    refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity)
      (Continuous.div (by fun_prop) (by fun_prop) fun r ↦ ?_)
    have hE := energy2D_pos hm r 0; have hEa := energy2D_add_pos hm r 0
    rw [energy2D_apply] at hE hEa; positivity
  have hi2 : IntegrableOn (fun r ↦ r * (truePotentialRP lam m r * ‖v_rad r‖ ^ 2)) (Ioi 0) := by
    refine (hv0.const_mul ((lam + 1) * (lam + 2) / m ^ 2)).mono'
      (continuous_id.aestronglyMeasurable.mul (hcont_pot.aestronglyMeasurable.mul
        ((Continuous.pow continuous_norm 2).comp_aestronglyMeasurable
          ((HasDerivAt.continuousOn hv).aestronglyMeasurable measurableSet_Ioi)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [Real.norm_of_nonneg (mul_nonneg hr.le (mul_nonneg (truePotentialRP_nonneg hlam hm r)
      (sq_nonneg _)))]
    calc r * (truePotentialRP lam m r * ‖v_rad r‖ ^ 2)
        = truePotentialRP lam m r * (r * ‖v_rad r‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (truePotentialRP_le hlam hm r) (by positivity)
  have hdw : ∀ q ∈ Ioi (0 : ℝ), deriv w q = (c : ℂ) * v_rad' (c * q) := fun q hq ↦ by
    have heq : ∀ᶠ s in 𝓝 q, w s = v_rad (c * s) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hq) fun s hs ↦ hw s hs
    rw [(((hv (c * q) (mul_pos hc hq)).scomp q (by simpa using (hasDerivAt_id q).const_mul c)
      ).congr_of_eventuallyEq heq).deriv, Complex.real_smul]
  have hw_norm : ∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2 =
      c⁻¹ ^ 2 * ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2 := by
    rw [show ∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2 =
        c⁻¹ * ∫ q in Ioi (0 : ℝ), (c * q) * ‖v_rad (c * q)‖ ^ 2 by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
      rw [hw q hq]; field_simp [hc.ne'],
      integral_comp_mul_left_Ioi (fun r ↦ r * ‖v_rad r‖ ^ 2) 0 hc, mul_zero, smul_eq_mul, sq]; ring
  have hnum_eq :
      ∫ q in Ioi (0 : ℝ), q * (‖deriv w q‖ ^ 2 + trueHurPotentialTwo d lam q * ‖w q‖ ^ 2) =
      (∫ r in Ioi (0 : ℝ), r * ‖v_rad' r‖ ^ 2) +
        c⁻¹ ^ 4 * (∫ r in Ioi (0 : ℝ), r ^ 3 * ‖v_rad r‖ ^ 2) +
        (∫ r in Ioi (0 : ℝ), r * (truePotentialRP lam m r * ‖v_rad r‖ ^ 2)) := by
    have hA := (integrableOn_Ioi_comp_mul hc hv1).const_mul c
    have hB := (integrableOn_Ioi_comp_mul hc hv3).const_mul (c⁻¹ ^ 3)
    have hC := (integrableOn_Ioi_comp_mul hc hi2).const_mul c
    have hcongr : ∫ q in Ioi (0 : ℝ),
          q * (‖deriv w q‖ ^ 2 + trueHurPotentialTwo d lam q * ‖w q‖ ^ 2) =
        ∫ q in Ioi (0 : ℝ), (c * ((c * q) * ‖v_rad' (c * q)‖ ^ 2) +
          c⁻¹ ^ 3 * ((c * q) ^ 3 * ‖v_rad (c * q)‖ ^ 2) +
          c * ((c * q) * (truePotentialRP lam m (c * q) * ‖v_rad (c * q)‖ ^ 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
      rw [hdw q hq, hw q hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow,
        ← trueHurPotentialTwo_eq_rescaled hm d q]
      dsimp only [c]; field_simp [hc.ne']; ring
    have hAB := integral_add hA hB
    have hABC := integral_add (hA.add hB) hC
    simp only [Pi.add_apply] at hAB hABC
    rw [hcongr, hABC, hAB, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_comp_mul_left_Ioi (fun r ↦ r * ‖v_rad' r‖ ^ 2) 0 hc,
      integral_comp_mul_left_Ioi (fun r ↦ r ^ 3 * ‖v_rad r‖ ^ 2) 0 hc,
      integral_comp_mul_left_Ioi (fun r ↦ r * (truePotentialRP lam m r * ‖v_rad r‖ ^ 2)) 0 hc,
      mul_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hc.ne']
  have hsplit : ∫ r in Ioi (0 : ℝ), r * (‖v_rad' r‖ ^ 2 + truePotentialRP lam m r * ‖v_rad r‖ ^ 2) =
      (∫ r in Ioi (0 : ℝ), r * ‖v_rad' r‖ ^ 2) +
        (∫ r in Ioi (0 : ℝ), r * (truePotentialRP lam m r * ‖v_rad r‖ ^ 2)) := by
    rw [show ∫ r in Ioi (0 : ℝ), r * (‖v_rad' r‖ ^ 2 + truePotentialRP lam m r * ‖v_rad r‖ ^ 2) =
        ∫ r in Ioi (0 : ℝ), (r * ‖v_rad' r‖ ^ 2 + r * (truePotentialRP lam m r * ‖v_rad r‖ ^ 2))
      from setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring, integral_add hv1 hi2]
  have hdR_eq := (anyonDispersion_radial hlam hm hv_eq hv hv0 hv1).2.2
  have hdP_eq := anyonMomDispersionSq_radial hv_eq
  have hI2_pos : 0 < ∫ r in Ioi (0 : ℝ), r * (truePotentialRP lam m r * ‖v_rad r‖ ^ 2) := by
    by_contra hle
    have hnn : 0 ≤ ∫ r in Ioi (0 : ℝ), r * (truePotentialRP lam m r * ‖v_rad r‖ ^ 2) :=
      setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        mul_nonneg hr.le (mul_nonneg (truePotentialRP_nonneg hlam hm r) (sq_nonneg _))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      exact mul_nonneg hr.le (mul_nonneg (truePotentialRP_nonneg hlam hm r) (sq_nonneg _))) hi2).mp
      (le_antisymm (not_lt.mp hle) hnn)
    have hae_v0 : (fun r ↦ r * ‖v_rad r‖ ^ 2) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
      filter_upwards [hae0] with r hr
      rcases mul_eq_zero.mp hr with h | h
      · simp [h]
      · rcases mul_eq_zero.mp h with h1 | h2
        · exact absurd h1 (truePotentialRP_pos hlam hm r).ne'
        · simp [h2]
    have h0' : ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2 = 0 := by
      rw [integral_congr_ae hae_v0]; simp
    linarith
  have hdR_pos : 0 < anyonDispersionR lam m v := by
    rw [hdR_eq, hsplit]
    have hkin_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), r * ‖v_rad' r‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun r hr ↦ mul_nonneg hr.le (sq_nonneg _)
    exact div_pos (by linarith) hv_pos
  have hdP_nn : 0 ≤ anyonMomDispersionSq v := by
    rw [hdP_eq]
    exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (pow_nonneg hr.le 3) (sq_nonneg _)) hv_pos.le
  refine ⟨?_, hdR_pos, hdP_nn⟩
  rw [hurRayleigh_apply, hnum_eq, hw_norm, hdR_eq, hdP_eq, hsplit]
  field_simp [hc.ne', hv_pos.ne']
  ring

private lemma hur_am_gm_diff {c dR dP : ℝ} (hc : 0 < c) (hdR : 0 ≤ dR) (hdP : 0 ≤ dP) :
    (1 / 2 : ℝ) * (c ^ 2 * dR + c⁻¹ ^ 2 * dP) - √(dR * dP) =
      (1 / 2 : ℝ) * (c * √dR - c⁻¹ * √dP) ^ 2 := by
  simp only [sub_sq, mul_pow, Real.sqrt_mul hdR, Real.sq_sqrt hdR, Real.sq_sqrt hdP]
  field_simp [hc.ne']; ring

/-- AM-GM scaling upper bound relating `anyonHURProduct` to the dimensionless radial Rayleigh
quotient `hurRayleigh (trueHurPotentialTwo d lam) w` under `w(q) = v_rad(m * d * q)`. -/
theorem anyonHURProduct_le_hurRayleigh {lam m d : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (hd : 0 < d)
    {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ} {w : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0))
    (hv3 : IntegrableOn (fun r ↦ r ^ 3 * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv_pos : 0 < ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2)
    (hw : ∀ q ∈ Ioi (0 : ℝ), w q = v_rad (m * d * q)) :
    anyonHURProduct lam m v ≤ hurRayleigh (trueHurPotentialTwo d lam) w := by
  rcases hurRayleigh_trueHurPotentialTwo_eq hlam hm hd hv_eq hv hv0 hv1 hv3 hv_pos hw with
    ⟨hray, hdR_pos, hdP_nn⟩
  rw [anyonHURProduct_apply, hray, ← sub_nonneg,
    hur_am_gm_diff (mul_pos hm hd) hdR_pos.le hdP_nn]
  positivity

/-- Equality characterization in `anyonHURProduct_le_hurRayleigh`: equality holds iff
`(m * d)^4 = Δp² / Δr²`. -/
theorem anyonHURProduct_eq_hurRayleigh_iff {lam m d : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (hd : 0 < d) {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ} {w : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0))
    (hv3 : IntegrableOn (fun r ↦ r ^ 3 * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv_pos : 0 < ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2)
    (hw : ∀ q ∈ Ioi (0 : ℝ), w q = v_rad (m * d * q)) :
    anyonHURProduct lam m v = hurRayleigh (trueHurPotentialTwo d lam) w ↔
      (m * d) ^ 4 = anyonMomDispersionSq v / anyonDispersionR lam m v := by
  rcases hurRayleigh_trueHurPotentialTwo_eq hlam hm hd hv_eq hv hv0 hv1 hv3 hv_pos hw with
    ⟨hray, hdR_pos, hdP_nn⟩
  have hc : 0 < m * d := mul_pos hm hd
  rw [anyonHURProduct_apply, hray, eq_comm, ← sub_eq_zero,
    hur_am_gm_diff hc hdR_pos.le hdP_nn, mul_eq_zero, or_iff_right (by norm_num),
    sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro heq
    have hsq : ((m * d) * √(anyonDispersionR lam m v)) ^ 2 =
        ((m * d)⁻¹ * √(anyonMomDispersionSq v)) ^ 2 := congrArg (· ^ 2) heq
    simp only [mul_pow, Real.sq_sqrt hdR_pos.le, Real.sq_sqrt hdP_nn] at hsq
    rw [eq_div_iff hdR_pos.ne']
    calc (m * d) ^ 4 * anyonDispersionR lam m v
        = (m * d) ^ 2 * ((m * d) ^ 2 * anyonDispersionR lam m v) := by ring
      _ = (m * d) ^ 2 * ((m * d)⁻¹ ^ 2 * anyonMomDispersionSq v) := by
          linear_combination (m * d) ^ 2 * hsq
      _ = anyonMomDispersionSq v := by field_simp [hc.ne']
  · intro h4
    have hsq : ((m * d) * √(anyonDispersionR lam m v)) ^ 2 =
        ((m * d)⁻¹ * √(anyonMomDispersionSq v)) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt hdR_pos.le, Real.sq_sqrt hdP_nn]
      calc m ^ 2 * d ^ 2 * anyonDispersionR lam m v
          = (m * d)⁻¹ ^ 2 * ((m * d) ^ 4 * anyonDispersionR lam m v) := by
            field_simp [hc.ne']
        _ = (m * d)⁻¹ ^ 2 * anyonMomDispersionSq v := by rw [h4, div_mul_cancel₀ _ hdR_pos.ne']
    have hnonneg1 : 0 ≤ (m * d) * √(anyonDispersionR lam m v) := by positivity
    have hnonneg2 : 0 ≤ (m * d)⁻¹ * √(anyonMomDispersionSq v) := by positivity
    nlinarith [sq_nonneg ((m * d) * √(anyonDispersionR lam m v) -
      (m * d)⁻¹ * √(anyonMomDispersionSq v))]

end Papers.arxiv_2107_09342

end

end


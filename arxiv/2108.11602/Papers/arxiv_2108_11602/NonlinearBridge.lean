module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.StripEnergyBridge
public import Papers.arxiv_2108_11602.StripSobolev

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Advection Operators, Classical-to-$L^2$ Bridges, and Pure-Shear Heat Witness

Pointwise $L^\infty \cdot L^2 \to L^2$ product and nonlinear advection operators on `StripL2`,
sharp Cauchy–Schwarz and triangle norm estimates matching `(531)`, `(548)`, and `(558)`,
classical-to-`StripL2` bridges for the non-shear forcing `(468)`, shear vorticity relation
$\partial_y u_s = -\omega_s$, and FTC enstrophy integration `(615)`, together with an explicit
nonzero global smooth pure-shear Gaussian heat solution of `\eqref{IVP Poiseuille}` under
standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- $L^\infty \cdot L^2$ products and nonlinear forcing on `StripL2`:
  `stripMulLinftyL2`, `memLp_mul_of_eLpNorm_top_ne_top`, `coeFn_stripMulLinftyL2`,
  `norm_stripMulLinftyL2_le`, `stripMulLinftyL2_zero_left`, `stripMulLinftyL2_zero_right`,
  `stripAdvectNonzero`, `eLpNorm_fst_le_stripPairLinfty`, `eLpNorm_snd_le_stripPairLinfty`,
  `coeFn_stripAdvectNonzero`, `norm_stripAdvectNonzero_le`,
  `stripAdvectNonzero_of_projNonzeroL2_eq_zero`, `stripNonlinearForcing`,
  `projNonzeroL2_stripNonlinearForcing`, `stripNonlinearForcing_of_projNonzeroL2_eq_zero`,
  `norm_stripNonlinearForcing_le`
- Classical-to-`StripL2` bridges and FTC enstrophy integration:
  `memLp_nonlinearForcing_classical`, `toLp_nonlinearForcing_eq_stripNonlinearForcing`,
  `toLp_shearVorticity_eq_neg_stripPartialY`,
  `norm_sq_add_two_nu_integral_grad_eq_of_enstrophy_deriv`,
  `norm_sq_add_half_nu_integral_grad_le_of_enstrophy_deriv`, `norm_le_of_enstrophy_deriv`
- Explicit global smooth pure-shear Gaussian heat solution witness:
  `heatScale`, `heatScale_of_nonneg`, `heatScale_pos`, `hasDerivAt_heatScale_of_nonneg`,
  `contDiff_heatScale`, `shearHeatVel1`, `shearHeatVort`, `shearHeatStream`, `shearHeatVel`,
  `shearHeatVort_eq`, `isPoiseuillePerturbationSolution_shearHeat`, `memLp_shearHeatVel1`,
  `memLp_shearHeatVort`, `shearHeatVel1L2`, `shearHeatVortL2`, `projNonzeroL2_shearHeatVel1L2`,
  `projNonzeroL2_shearHeatVortL2`, `memStripH1_shearHeatVel1L2`, `memStripH1_shearHeatVortL2`,
  `stripPartialY_shearHeatVel1L2_eq_neg_vort`, `norm_shearHeatVel1L2_sq`,
  `norm_shearHeatVortL2_sq`, `stripGradNormSq_shearHeatVortL2`,
  `norm_shearHeatVel1L2_zero_pos`, `norm_shearHeatVortL2_zero_pos`,
  `hasDerivWithinAt_shearHeatVortL2_enstrophy`, `integrableOn_stripGradNormSq_shearHeatVortL2`,
  `norm_shearHeatVortL2_sq_add_two_nu_integral_grad_eq`, `norm_shearHeatVel1L2_sq_le`

## Source correspondence

- Shear/non-shear nonlinear forcing `(468)` and `(521)` (ll. 460–471, 520–526):
  `stripMulLinftyL2`, `stripAdvectNonzero`, `stripNonlinearForcing`,
  `toLp_nonlinearForcing_eq_stripNonlinearForcing`
- Nonlinear product and advection bounds `(531)`, `(548)`, `(558)` (ll. 528–564):
  `norm_stripMulLinftyL2_le`, `norm_stripAdvectNonzero_le`, `norm_stripNonlinearForcing_le`
- Shear vorticity identity and enstrophy dissipation `(608)`–`(616)` (ll. 608–616):
  `toLp_shearVorticity_eq_neg_stripPartialY`,
  `norm_sq_add_two_nu_integral_grad_eq_of_enstrophy_deriv`,
  `norm_sq_add_half_nu_integral_grad_le_of_enstrophy_deriv`

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Pointwise $L^\infty \cdot L^2 \to L^2$ Products and Nonlinear Advection on `StripL2` -/

private lemma integral_sq_eq_norm_sq (f : StripL2) :
    ∫ z : PeriodicStrip, f z ^ 2 = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    change f z ^ 2 = f z * f z; exact sq (f z))

private lemma ae_norm_le_eLpNorm_top_toReal {a : StripL2}
    (ha : eLpNorm a ⊤ (volume : Measure PeriodicStrip) ≠ ⊤) :
    ∀ᵐ z : PeriodicStrip ∂volume, ‖a z‖ ≤ (eLpNorm a ⊤ volume).toReal := by
  have htop : eLpNorm a ⊤ (volume : Measure PeriodicStrip) = eLpNormEssSup a volume :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable a)
  filter_upwards [ae_le_eLpNormEssSup (f := (a : PeriodicStrip → ℝ)) (μ := volume)] with z hz
  rw [← htop] at hz
  have h1 : ENNReal.ofReal ‖a z‖ ≤ ENNReal.ofReal (eLpNorm a ⊤ volume).toReal := by
    rwa [ofReal_norm, ENNReal.ofReal_toReal ha]
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1

/-- Pointwise product $a \cdot f$ in `StripL2` (defaulting to `0` when $a \cdot f \notin L^2$). -/
def stripMulLinftyL2 (a f : StripL2) : StripL2 :=
  @dite StripL2 (MemLp (fun z : PeriodicStrip ↦ a z * f z) 2 (volume : Measure PeriodicStrip))
    (Classical.propDecidable _) (fun h ↦ h.toLp (fun z ↦ a z * f z)) (fun _ ↦ 0)

/-- Definitional formula for `stripMulLinftyL2`. -/
lemma stripMulLinftyL2_def (a f : StripL2) :
    stripMulLinftyL2 a f =
      @dite StripL2 (MemLp (fun z : PeriodicStrip ↦ a z * f z) 2 (volume : Measure PeriodicStrip))
        (Classical.propDecidable _) (fun h ↦ h.toLp (fun z ↦ a z * f z)) (fun _ ↦ 0) := by rfl

/-- If $a \in L^\infty$ and $f \in L^2$, then $z \mapsto a(z) f(z)$ belongs to $L^2$. -/
theorem memLp_mul_of_eLpNorm_top_ne_top {a f : StripL2}
    (ha : eLpNorm a ⊤ (volume : Measure PeriodicStrip) ≠ ⊤) :
    MemLp (fun z : PeriodicStrip ↦ a z * f z) 2 (volume : Measure PeriodicStrip) := by
  set C : ℝ := (eLpNorm a ⊤ volume).toReal
  have hmeas : AEStronglyMeasurable (fun z : PeriodicStrip ↦ a z * f z) volume :=
    (Lp.aestronglyMeasurable a).mul (Lp.aestronglyMeasurable f)
  refine ((Lp.memLp f).norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_norm_le_eLpNorm_top_toReal ha] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- Almost-everywhere pointwise formula for `stripMulLinftyL2 a f` when $a \in L^\infty$. -/
theorem coeFn_stripMulLinftyL2 {a f : StripL2}
    (ha : eLpNorm a ⊤ (volume : Measure PeriodicStrip) ≠ ⊤) :
    (stripMulLinftyL2 a f : PeriodicStrip → ℝ) =ᵐ[volume] fun z ↦ a z * f z := by
  rw [stripMulLinftyL2_def]
  split_ifs with h
  · exact h.coeFn_toLp
  · exact absurd (memLp_mul_of_eLpNorm_top_ne_top ha) h

/-- $L^\infty \cdot L^2 \to L^2$ product norm bound
$\|a f\|_{L^2} \le \|a\|_{L^\infty} \|f\|_{L^2}$. -/
theorem norm_stripMulLinftyL2_le {a f : StripL2}
    (ha : eLpNorm a ⊤ (volume : Measure PeriodicStrip) ≠ ⊤) :
    ‖stripMulLinftyL2 a f‖ ≤ (eLpNorm a ⊤ volume).toReal * ‖f‖ := by
  set C : ℝ := (eLpNorm a ⊤ volume).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hsq : ‖stripMulLinftyL2 a f‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    rw [← integral_sq_eq_norm_sq, mul_pow, ← integral_sq_eq_norm_sq, ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).integrable_sq ((Lp.memLp f).integrable_sq.const_mul _) ?_
    filter_upwards [coeFn_stripMulLinftyL2 ha, ae_norm_le_eLpNorm_top_toReal ha] with z hmul hz
    rw [hmul, mul_pow]
    have hsq_a : a z ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs (a z), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    exact mul_le_mul_of_nonneg_right hsq_a (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg f))).mp hsq

/-- `stripMulLinftyL2` vanishes when its left factor is `0`. -/
@[simp, grind =] theorem stripMulLinftyL2_zero_left (f : StripL2) :
    stripMulLinftyL2 0 f = 0 := by
  have hae : (fun z : PeriodicStrip ↦ (0 : StripL2) z * f z) =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure PeriodicStrip)] with z hz
    change (0 : StripL2) z * f z = 0; rw [hz, Pi.zero_apply, zero_mul]
  have hmem : MemLp (fun z : PeriodicStrip ↦ (0 : StripL2) z * f z) 2 volume :=
    (MemLp.zero (p := 2) (μ := volume)).ae_eq hae.symm
  rw [stripMulLinftyL2_def]; split_ifs
  exact Lp.ext_iff.mpr (hmem.coeFn_toLp.trans (hae.trans (Lp.coeFn_zero ℝ 2 volume).symm))

/-- `stripMulLinftyL2` vanishes when its right factor is `0`. -/
@[simp, grind =] theorem stripMulLinftyL2_zero_right (a : StripL2) :
    stripMulLinftyL2 a 0 = 0 := by
  have hae : (fun z : PeriodicStrip ↦ a z * (0 : StripL2) z) =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure PeriodicStrip)] with z hz
    change a z * (0 : StripL2) z = 0; rw [hz, Pi.zero_apply, mul_zero]
  have hmem : MemLp (fun z : PeriodicStrip ↦ a z * (0 : StripL2) z) 2 volume :=
    (MemLp.zero (p := 2) (μ := volume)).ae_eq hae.symm
  rw [stripMulLinftyL2_def]; split_ifs
  exact Lp.ext_iff.mpr (hmem.coeFn_toLp.trans (hae.trans (Lp.coeFn_zero ℝ 2 volume).symm))

/-- Non-shear Biot–Savart advection $\tilde{u} \cdot \nabla \omega$ on `StripL2`. -/
def stripAdvectNonzero (ω : StripL2) : StripL2 :=
  stripMulLinftyL2 (stripVelNonzeroX ω) (stripPartialX ω) +
    stripMulLinftyL2 (stripVelNonzeroY ω) (stripPartialY ω)

/-- Definitional formula for `stripAdvectNonzero`. -/
lemma stripAdvectNonzero_def (ω : StripL2) :
    stripAdvectNonzero ω =
      stripMulLinftyL2 (stripVelNonzeroX ω) (stripPartialX ω) +
        stripMulLinftyL2 (stripVelNonzeroY ω) (stripPartialY ω) := by rfl

/-- First-component $L^\infty$ bound $\|u_1\|_{L^\infty} \le \|(u_1, u_2)\|_{L^\infty}$. -/
theorem eLpNorm_fst_le_stripPairLinfty (u₁ u₂ : StripL2) :
    eLpNorm u₁ ⊤ (volume : Measure PeriodicStrip) ≤ stripPairLinfty u₁ u₂ := by
  rw [stripPairLinfty_def]
  refine eLpNorm_mono_real (Lp.aestronglyMeasurable u₁) fun z ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Second-component $L^\infty$ bound $\|u_2\|_{L^\infty} \le \|(u_1, u_2)\|_{L^\infty}$. -/
theorem eLpNorm_snd_le_stripPairLinfty (u₁ u₂ : StripL2) :
    eLpNorm u₂ ⊤ (volume : Measure PeriodicStrip) ≤ stripPairLinfty u₁ u₂ :=
  stripPairLinfty_comm u₁ u₂ ▸ eLpNorm_fst_le_stripPairLinfty u₂ u₁

/-- Almost-everywhere pointwise formula for `stripAdvectNonzero ω` when $\tilde{u} \in L^\infty$. -/
theorem coeFn_stripAdvectNonzero {ω : StripL2}
    (hinf : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤) :
    (stripAdvectNonzero ω : PeriodicStrip → ℝ) =ᵐ[volume]
      fun z ↦ stripVelNonzeroX ω z * stripPartialX ω z +
        stripVelNonzeroY ω z * stripPartialY ω z := by
  have hx : eLpNorm (stripVelNonzeroX ω) ⊤ volume ≠ ⊤ :=
    ne_top_of_le_ne_top hinf (eLpNorm_fst_le_stripPairLinfty _ _)
  have hy : eLpNorm (stripVelNonzeroY ω) ⊤ volume ≠ ⊤ :=
    ne_top_of_le_ne_top hinf (eLpNorm_snd_le_stripPairLinfty _ _)
  rw [stripAdvectNonzero_def]
  filter_upwards [Lp.coeFn_add (stripMulLinftyL2 (stripVelNonzeroX ω) (stripPartialX ω))
      (stripMulLinftyL2 (stripVelNonzeroY ω) (stripPartialY ω)),
    coeFn_stripMulLinftyL2 hx, coeFn_stripMulLinftyL2 hy] with z hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]

/-- Sharp Euclidean Cauchy–Schwarz advection bound `(558)`:
$\|\tilde{u} \cdot \nabla \omega\|_{L^2} \le \|\tilde{u}\|_{L^\infty} \|\nabla \omega\|_{L^2}$. -/
theorem norm_stripAdvectNonzero_le {ω : StripL2}
    (hinf : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤) :
    ‖stripAdvectNonzero ω‖ ≤
      (stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω)).toReal *
        Real.sqrt (stripGradNormSq ω) := by
  set M : ℝ := (stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hmeas_u : AEStronglyMeasurable
      (fun z : PeriodicStrip ↦
        Real.sqrt (stripVelNonzeroX ω z ^ 2 + stripVelNonzeroY ω z ^ 2)) volume :=
    Continuous.comp_aestronglyMeasurable
      (g := fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
      ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _))
  have hae_u : ∀ᵐ z : PeriodicStrip ∂volume,
      stripVelNonzeroX ω z ^ 2 + stripVelNonzeroY ω z ^ 2 ≤ M ^ 2 := by
    have htop : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) =
        eLpNormEssSup (fun z : PeriodicStrip ↦
          Real.sqrt (stripVelNonzeroX ω z ^ 2 + stripVelNonzeroY ω z ^ 2)) volume := by
      rw [stripPairLinfty_def, eLpNorm_exponent_top hmeas_u]
    filter_upwards [ae_le_eLpNormEssSup (f := fun z : PeriodicStrip ↦
      Real.sqrt (stripVelNonzeroX ω z ^ 2 + stripVelNonzeroY ω z ^ 2)) (μ := volume)] with z hz
    rw [← htop] at hz
    have hle : Real.sqrt (stripVelNonzeroX ω z ^ 2 + stripVelNonzeroY ω z ^ 2) ≤ M := by
      have h1 : ENNReal.ofReal (Real.sqrt (stripVelNonzeroX ω z ^ 2 + stripVelNonzeroY ω z ^ 2)) ≤
          ENNReal.ofReal M := by
        rwa [← Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.ofReal_toReal hinf]
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp h1
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hsq_bound : ‖stripAdvectNonzero ω‖ ^ 2 ≤ (M * Real.sqrt (stripGradNormSq ω)) ^ 2 := by
    rw [← integral_sq_eq_norm_sq, mul_pow, Real.sq_sqrt (stripGradNormSq_nonneg ω),
      stripGradNormSq_def, ← integral_sq_eq_norm_sq, ← integral_sq_eq_norm_sq,
      ← integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq, ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp _).integrable_sq
      (((Lp.memLp _).integrable_sq.add (Lp.memLp _).integrable_sq).const_mul _) ?_
    filter_upwards [coeFn_stripAdvectNonzero hinf, hae_u] with z hadv hu
    rw [hadv]
    have hcs : (stripVelNonzeroX ω z * stripPartialX ω z +
        stripVelNonzeroY ω z * stripPartialY ω z) ^ 2 ≤
        (stripVelNonzeroX ω z ^ 2 + stripVelNonzeroY ω z ^ 2) *
          (stripPartialX ω z ^ 2 + stripPartialY ω z ^ 2) := by
      nlinarith [sq_nonneg (stripVelNonzeroX ω z * stripPartialY ω z -
        stripVelNonzeroY ω z * stripPartialX ω z)]
    exact hcs.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (Real.sqrt_nonneg _))).mp hsq_bound

/-- `stripAdvectNonzero ω` vanishes whenever $\mathbb{P}_{\neq} \omega = 0$. -/
theorem stripAdvectNonzero_of_projNonzeroL2_eq_zero {ω : StripL2} (h : projNonzeroL2 ω = 0) :
    stripAdvectNonzero ω = 0 := by
  have hx : stripVelNonzeroX ω = 0 := by
    rw [stripVelNonzeroX_apply, ← stripStreamDy_projNonzeroL2, h, map_zero, neg_zero]
  have hy : stripVelNonzeroY ω = 0 := by
    rw [stripVelNonzeroY_apply, ← stripStreamDx_projNonzeroL2, h, map_zero]
  rw [stripAdvectNonzero_def, hx, hy, stripMulLinftyL2_zero_left, stripMulLinftyL2_zero_left,
    add_zero]

/-- `stripAdvectNonzero` vanishes at `0`. -/
@[simp, grind =] theorem stripAdvectNonzero_zero : stripAdvectNonzero 0 = 0 :=
  stripAdvectNonzero_of_projNonzeroL2_eq_zero (map_zero _)

/-- Non-shear nonlinear forcing $-\mathbb{P}_{\neq}(u_s \partial_x \tilde{\omega} +
\tilde{u} \cdot \nabla \omega)$ from `(468)` and `(521)` on `StripL2`. -/
def stripNonlinearForcing (u_s ω : StripL2) : StripL2 :=
  -projNonzeroL2
    (stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω)) + stripAdvectNonzero ω)

/-- Definitional formula for `stripNonlinearForcing`. -/
lemma stripNonlinearForcing_def (u_s ω : StripL2) :
    stripNonlinearForcing u_s ω =
      -projNonzeroL2
        (stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω)) + stripAdvectNonzero ω) := by rfl

/-- `stripNonlinearForcing` takes values in the non-shear subspace $\mathbb{P}_{\neq} L^2$. -/
@[simp, grind =] theorem projNonzeroL2_stripNonlinearForcing (u_s ω : StripL2) :
    projNonzeroL2 (stripNonlinearForcing u_s ω) = stripNonlinearForcing u_s ω := by
  rw [stripNonlinearForcing_def, map_neg, projNonzeroL2_projNonzeroL2]

/-- `stripNonlinearForcing u_s ω` vanishes whenever $\mathbb{P}_{\neq} \omega = 0$. -/
theorem stripNonlinearForcing_of_projNonzeroL2_eq_zero {u_s ω : StripL2}
    (h : projNonzeroL2 ω = 0) : stripNonlinearForcing u_s ω = 0 := by
  rw [stripNonlinearForcing_def, h, stripPartialX_zero, stripMulLinftyL2_zero_right,
    stripAdvectNonzero_of_projNonzeroL2_eq_zero h, add_zero, map_zero, neg_zero]

/-- Triangle + product + Cauchy–Schwarz bound for `stripNonlinearForcing` matching `(531)`, `(548)`,
and `(558)`. -/
theorem norm_stripNonlinearForcing_le {u_s ω : StripL2}
    (hu : eLpNorm u_s ⊤ (volume : Measure PeriodicStrip) ≠ ⊤)
    (hinf : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤) :
    ‖stripNonlinearForcing u_s ω‖ ≤
      (eLpNorm u_s ⊤ volume).toReal * ‖stripPartialX (projNonzeroL2 ω)‖ +
        (stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω)).toReal *
          Real.sqrt (stripGradNormSq ω) := by
  rw [stripNonlinearForcing_def, norm_neg]
  calc ‖projNonzeroL2
          (stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω)) + stripAdvectNonzero ω)‖
      ≤ ‖stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω)) + stripAdvectNonzero ω‖ :=
        norm_projNonzeroL2_apply_le _
    _ ≤ ‖stripMulLinftyL2 u_s (stripPartialX (projNonzeroL2 ω))‖ + ‖stripAdvectNonzero ω‖ :=
        norm_add_le _ _
    _ ≤ _ := add_le_add (norm_stripMulLinftyL2_le hu) (norm_stripAdvectNonzero_le hinf)

/-! ### 2. Classical-to-`StripL2` Bridges for Nonlinear Forcing, Shear Vorticity, and Enstrophy -/

private lemma ae_forcing_inner_eq {ω ψ : PeriodicStrip → ℝ} {u : PeriodicStrip → ℝ × ℝ}
    (hω_cd : ContDiff ℝ 1 (liftStrip ω)) (hψ_cd : ContDiff ℝ 2 (liftStrip ψ))
    (hlap : ∀ z : PeriodicStrip, ω z = laplacian2D ψ z)
    (hu_eq : ∀ z : PeriodicStrip, u z = perpGrad2D ψ z)
    (hω : MemLp ω 2 (volume : Measure PeriodicStrip))
    (hωx : MemLp (partialX ω) 2 (volume : Measure PeriodicStrip))
    (hωy : MemLp (partialY ω) 2 (volume : Measure PeriodicStrip))
    (hψ : MemLp ψ 2 (volume : Measure PeriodicStrip))
    (hψx : MemLp (partialX ψ) 2 (volume : Measure PeriodicStrip))
    (hψy : MemLp (partialY ψ) 2 (volume : Measure PeriodicStrip))
    (hψxx : MemLp (partialX (partialX ψ)) 2 (volume : Measure PeriodicStrip))
    (hψyy : MemLp (partialY (partialY ψ)) 2 (volume : Measure PeriodicStrip))
    (hu1 : MemLp (fun z : PeriodicStrip ↦ (u z).1) 2 (volume : Measure PeriodicStrip))
    (hu_s_inf : eLpNorm (projZeroL2 (hu1.toLp (fun z ↦ (u z).1))) ⊤ volume ≠ ⊤)
    (hinf : stripPairLinfty (stripVelNonzeroX (hω.toLp ω))
      (stripVelNonzeroY (hω.toLp ω)) ≠ ⊤) :
    (fun p : PeriodicStrip ↦
      (vecProjZero u p).1 * partialX (projNonzero ω) p + advect2D (vecProjNonzero u) ω p) =ᵐ[volume]
      ((stripMulLinftyL2 (projZeroL2 (hu1.toLp (fun z ↦ (u z).1)))
        (stripPartialX (projNonzeroL2 (hω.toLp ω))) +
          stripAdvectNonzero (hω.toLp ω)) : StripL2) := by
  have hu1_eq : (fun z : PeriodicStrip ↦ (u z).1) = fun z ↦ (perpGrad2D ψ z).1 :=
    funext fun z ↦ congrArg Prod.fst (hu_eq z)
  have hu2_eq : (fun z : PeriodicStrip ↦ (u z).2) = fun z ↦ (perpGrad2D ψ z).2 :=
    funext fun z ↦ congrArg Prod.snd (hu_eq z)
  have hu2 : MemLp (fun z : PeriodicStrip ↦ (u z).2) 2 volume := by
    simpa only [hu2_eq, perpGrad2D_snd] using hψx
  have hvelX : projNonzeroL2 (hu1.toLp (fun z ↦ (u z).1)) = stripVelNonzeroX (hω.toLp ω) := by
    have h1 : hu1.toLp (fun z ↦ (u z).1) =
        (hu1_eq ▸ hu1).toLp (fun z ↦ (perpGrad2D ψ z).1) :=
      (MemLp.toLp_eq_toLp_iff hu1 (hu1_eq ▸ hu1)).mpr
        (Eventually.of_forall fun z ↦ congrFun hu1_eq z)
    rw [h1]
    exact projNonzeroL2_toLp_perpGrad2D_fst_eq_stripVelNonzeroX hψ_cd
      (fun z ↦ (hlap z).symm) hψ hψx hψy hψxx hψyy hω (hu1_eq ▸ hu1)
  have hvelY : projNonzeroL2 (hu2.toLp (fun z ↦ (u z).2)) = stripVelNonzeroY (hω.toLp ω) := by
    have h2 : hu2.toLp (fun z ↦ (u z).2) =
        (hu2_eq ▸ hu2).toLp (fun z ↦ (perpGrad2D ψ z).2) :=
      (MemLp.toLp_eq_toLp_iff hu2 (hu2_eq ▸ hu2)).mpr
        (Eventually.of_forall fun z ↦ congrFun hu2_eq z)
    rw [h2]
    exact projNonzeroL2_toLp_perpGrad2D_snd_eq_stripVelNonzeroY hψ_cd
      (fun z ↦ (hlap z).symm) hψ hψx hψy hψxx hψyy hω (hu2_eq ▸ hu2)
  have hwx : (stripPartialX (hω.toLp ω) : PeriodicStrip → ℝ) =ᵐ[volume] partialX ω := by
    rw [stripPartialX_toLp hω_cd hω hωx]; exact hωx.coeFn_toLp
  have hwy : (stripPartialY (hω.toLp ω) : PeriodicStrip → ℝ) =ᵐ[volume] partialY ω := by
    rw [stripPartialY_toLp hω_cd hω hωx hωy]; exact hωy.coeFn_toLp
  have hus : (projZeroL2 (hu1.toLp (fun z ↦ (u z).1)) : PeriodicStrip → ℝ) =ᵐ[volume]
      fun p ↦ (vecProjZero u p).1 := coeFn_projZeroL2_toLp hu1
  have hun1 : (stripVelNonzeroX (hω.toLp ω) : PeriodicStrip → ℝ) =ᵐ[volume]
      fun p ↦ (vecProjNonzero u p).1 := by
    rw [← hvelX]; exact coeFn_projNonzeroL2_toLp hu1
  have hun2 : (stripVelNonzeroY (hω.toLp ω) : PeriodicStrip → ℝ) =ᵐ[volume]
      fun p ↦ (vecProjNonzero u p).2 := by
    rw [← hvelY]; exact coeFn_projNonzeroL2_toLp hu2
  filter_upwards [Lp.coeFn_add
      (stripMulLinftyL2 (projZeroL2 (hu1.toLp (fun z ↦ (u z).1)))
        (stripPartialX (projNonzeroL2 (hω.toLp ω))))
      (stripAdvectNonzero (hω.toLp ω)),
    coeFn_stripMulLinftyL2 hu_s_inf, coeFn_stripAdvectNonzero hinf,
    hus, hun1, hun2, hwx, hwy] with p hadd hmul hadv hs hn1 hn2 hx hy
  rw [hadd, Pi.add_apply, hmul, hadv, stripPartialX_projNonzeroL2, hs, hn1, hn2, hx, hy,
    partialX_projNonzero, advect2D_def]

/-- Automatic $L^2$ membership of the classical non-shear nonlinear forcing in `(468)`. -/
theorem memLp_nonlinearForcing_classical {ω ψ : PeriodicStrip → ℝ} {u : PeriodicStrip → ℝ × ℝ}
    (hω_cd : ContDiff ℝ 1 (liftStrip ω)) (hψ_cd : ContDiff ℝ 2 (liftStrip ψ))
    (hlap : ∀ z : PeriodicStrip, ω z = laplacian2D ψ z)
    (hu_eq : ∀ z : PeriodicStrip, u z = perpGrad2D ψ z)
    (hω : MemLp ω 2 (volume : Measure PeriodicStrip))
    (hωx : MemLp (partialX ω) 2 (volume : Measure PeriodicStrip))
    (hωy : MemLp (partialY ω) 2 (volume : Measure PeriodicStrip))
    (hψ : MemLp ψ 2 (volume : Measure PeriodicStrip))
    (hψx : MemLp (partialX ψ) 2 (volume : Measure PeriodicStrip))
    (hψy : MemLp (partialY ψ) 2 (volume : Measure PeriodicStrip))
    (hψxx : MemLp (partialX (partialX ψ)) 2 (volume : Measure PeriodicStrip))
    (hψyy : MemLp (partialY (partialY ψ)) 2 (volume : Measure PeriodicStrip))
    (hu1 : MemLp (fun z : PeriodicStrip ↦ (u z).1) 2 (volume : Measure PeriodicStrip))
    (hu_s_inf : eLpNorm (projZeroL2 (hu1.toLp (fun z ↦ (u z).1))) ⊤ volume ≠ ⊤)
    (hinf : stripPairLinfty (stripVelNonzeroX (hω.toLp ω))
      (stripVelNonzeroY (hω.toLp ω)) ≠ ⊤) :
    MemLp (fun p : PeriodicStrip ↦ -projNonzero (fun q ↦
      (vecProjZero u q).1 * partialX (projNonzero ω) q +
        advect2D (vecProjNonzero u) ω q) p) 2 (volume : Measure PeriodicStrip) := by
  have hae := ae_forcing_inner_eq hω_cd hψ_cd hlap hu_eq hω hωx hωy hψ hψx hψy hψxx hψyy
    hu1 hu_s_inf hinf
  have hF : MemLp (fun p : PeriodicStrip ↦ (vecProjZero u p).1 * partialX (projNonzero ω) p +
      advect2D (vecProjNonzero u) ω p) 2 volume := (Lp.memLp _).ae_eq hae.symm
  let g : StripL2 := -(projNonzeroL2 (hF.toLp _))
  have hneg : (g : PeriodicStrip → ℝ) =ᵐ[volume]
      fun p ↦ -projNonzero (fun q ↦ (vecProjZero u q).1 * partialX (projNonzero ω) q +
        advect2D (vecProjNonzero u) ω q) p := by
    filter_upwards [Lp.coeFn_neg (projNonzeroL2 (hF.toLp _)), coeFn_projNonzeroL2_toLp hF] with
      p h1 h2
    change (-(projNonzeroL2 (hF.toLp _)) : StripL2) p = _
    rw [h1, Pi.neg_apply, h2]
  exact (Lp.memLp g).ae_eq hneg

/-- Classical-to-`StripL2` bridge identifying the $L^2$ lift of the non-shear nonlinear forcing
$-\mathbb{P}_{\neq}(u_s \partial_x \tilde{\omega} + \tilde{u} \cdot \nabla \omega)$ in `(468)`
with `stripNonlinearForcing`. -/
theorem toLp_nonlinearForcing_eq_stripNonlinearForcing {ω ψ : PeriodicStrip → ℝ}
    {u : PeriodicStrip → ℝ × ℝ}
    (hω_cd : ContDiff ℝ 1 (liftStrip ω)) (hψ_cd : ContDiff ℝ 2 (liftStrip ψ))
    (hlap : ∀ z : PeriodicStrip, ω z = laplacian2D ψ z)
    (hu_eq : ∀ z : PeriodicStrip, u z = perpGrad2D ψ z)
    (hω : MemLp ω 2 (volume : Measure PeriodicStrip))
    (hωx : MemLp (partialX ω) 2 (volume : Measure PeriodicStrip))
    (hωy : MemLp (partialY ω) 2 (volume : Measure PeriodicStrip))
    (hψ : MemLp ψ 2 (volume : Measure PeriodicStrip))
    (hψx : MemLp (partialX ψ) 2 (volume : Measure PeriodicStrip))
    (hψy : MemLp (partialY ψ) 2 (volume : Measure PeriodicStrip))
    (hψxx : MemLp (partialX (partialX ψ)) 2 (volume : Measure PeriodicStrip))
    (hψyy : MemLp (partialY (partialY ψ)) 2 (volume : Measure PeriodicStrip))
    (hu1 : MemLp (fun z : PeriodicStrip ↦ (u z).1) 2 (volume : Measure PeriodicStrip))
    (hu_s_inf : eLpNorm (projZeroL2 (hu1.toLp (fun z ↦ (u z).1))) ⊤ volume ≠ ⊤)
    (hinf : stripPairLinfty (stripVelNonzeroX (hω.toLp ω))
      (stripVelNonzeroY (hω.toLp ω)) ≠ ⊤)
    (hrhs : MemLp (fun p : PeriodicStrip ↦ -projNonzero (fun q ↦
      (vecProjZero u q).1 * partialX (projNonzero ω) q +
        advect2D (vecProjNonzero u) ω q) p) 2 (volume : Measure PeriodicStrip)) :
    hrhs.toLp (fun p ↦ -projNonzero (fun q ↦
        (vecProjZero u q).1 * partialX (projNonzero ω) q +
          advect2D (vecProjNonzero u) ω q) p) =
      stripNonlinearForcing (projZeroL2 (hu1.toLp (fun z ↦ (u z).1))) (hω.toLp ω) := by
  have hae := ae_forcing_inner_eq hω_cd hψ_cd hlap hu_eq hω hωx hωy hψ hψx hψy hψxx hψyy
    hu1 hu_s_inf hinf
  have hF : MemLp (fun p : PeriodicStrip ↦ (vecProjZero u p).1 * partialX (projNonzero ω) p +
      advect2D (vecProjNonzero u) ω p) 2 volume := (Lp.memLp _).ae_eq hae.symm
  have hF_eq : hF.toLp _ = stripMulLinftyL2 (projZeroL2 (hu1.toLp (fun z ↦ (u z).1)))
      (stripPartialX (projNonzeroL2 (hω.toLp ω))) + stripAdvectNonzero (hω.toLp ω) :=
    Lp.ext_iff.mpr (hF.coeFn_toLp.trans hae)
  rw [stripNonlinearForcing_def, ← hF_eq]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [hrhs.coeFn_toLp, Lp.coeFn_neg (projNonzeroL2 (hF.toLp _)),
    coeFn_projNonzeroL2_toLp hF] with p h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3]

/-- Classical-to-`StripL2` shear vorticity bridge: for $\omega = \Delta \psi$ and
$u = \nabla^\perp \psi$, the shear velocity $u_s = \mathbb{P}_0 u_1$ satisfies
$\mathbb{P}_{\neq} u_s = 0$, $u_s \in H^1$, and $\partial_y u_s = -\mathbb{P}_0 \omega$. -/
theorem toLp_shearVorticity_eq_neg_stripPartialY {ω ψ : PeriodicStrip → ℝ}
    {u : PeriodicStrip → ℝ × ℝ} (hψ_cd : ContDiff ℝ 2 (liftStrip ψ))
    (hlap : ∀ z : PeriodicStrip, ω z = laplacian2D ψ z)
    (hu_eq : ∀ z : PeriodicStrip, u z = perpGrad2D ψ z)
    (hω : MemLp ω 2 (volume : Measure PeriodicStrip))
    (hu1 : MemLp (fun z : PeriodicStrip ↦ (u z).1) 2 (volume : Measure PeriodicStrip)) :
    projNonzeroL2 (projZeroL2 (hu1.toLp (fun z ↦ (u z).1))) = 0 ∧
      MemStripH1 (projZeroL2 (hu1.toLp (fun z ↦ (u z).1))) ∧
      stripPartialY (projZeroL2 (hu1.toLp (fun z ↦ (u z).1))) = -projZeroL2 (hω.toLp ω) := by
  let u1 : PeriodicStrip → ℝ := fun z ↦ (u z).1
  let us : PeriodicStrip → ℝ := projZero u1
  have hu1_eq : u1 = fun z ↦ -partialY ψ z := funext fun z ↦ by
    dsimp only [u1]; rw [hu_eq z, perpGrad2D_fst]
  have hu1_cd : ContDiff ℝ 1 (liftStrip u1) := by
    rw [hu1_eq]; exact (contDiff_liftStrip_partialY (m := 1) hψ_cd).neg
  have hus_cd : ContDiff ℝ 1 (liftStrip us) :=
    (contDiff_shearProfile (n := (1 : ℕ)) hu1_cd).comp contDiff_snd
  have hus_ae : (projZeroL2 (hu1.toLp u1) : PeriodicStrip → ℝ) =ᵐ[volume] us :=
    coeFn_projZeroL2_toLp hu1
  have hus_mem : MemLp us 2 volume := (Lp.memLp _).ae_eq hus_ae
  have hus_toLp : hus_mem.toLp us = projZeroL2 (hu1.toLp u1) :=
    Lp.ext_iff.mpr (hus_mem.coeFn_toLp.trans hus_ae.symm)
  have hus_x : partialX us = 0 := funext (partialX_projZero_eq_zero u1)
  have hus_x_mem : MemLp (partialX us) 2 volume := hus_x ▸ MemLp.zero
  have hus_y_eq : partialY us = fun z ↦ -projZero ω z := funext fun z ↦ by
    dsimp only [us]
    rw [partialY_projZero hu1_cd z, hu1_eq]
    have hpy : partialY (fun p ↦ -partialY ψ p) = fun p ↦ -partialY (partialY ψ) p :=
      funext (partialY_neg (partialY ψ))
    rw [hpy, projZero_neg]
    congr 1
    have hxx_c : Continuous (liftStrip (partialX (partialX ψ))) :=
      (contDiff_liftStrip_partialX (m := 0) (contDiff_liftStrip_partialX (m := 1) hψ_cd)).continuous
    have hyy_c : Continuous (liftStrip (partialY (partialY ψ))) :=
      (contDiff_liftStrip_partialY (m := 0) (contDiff_liftStrip_partialY (m := 1) hψ_cd)).continuous
    have hixx : Integrable (fun x : Torus2Pi ↦ partialX (partialX ψ) (x, z.2)) :=
      integrable_torus2Pi_of_continuous
        (continuous_of_continuous_coe (hxx_c.comp (continuous_id.prodMk continuous_const)))
    have hiyy : Integrable (fun x : Torus2Pi ↦ partialY (partialY ψ) (x, z.2)) :=
      integrable_torus2Pi_of_continuous
        (continuous_of_continuous_coe (hyy_c.comp (continuous_id.prodMk continuous_const)))
    have hω_proj : projZero ω z =
        projZero (partialX (partialX ψ)) z + projZero (partialY (partialY ψ)) z := by
      rw [projZero_def, projZero_def, projZero_def, ← mul_add, ← integral_add hixx hiyy]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hlap (x, z.2), laplacian2D_def])
    rw [hω_proj, projZero_partialX_eq_zero_of_contDiff
      (contDiff_liftStrip_partialX (m := 1) hψ_cd) z, zero_add]
  let nw0 : StripL2 := -(projZeroL2 (hω.toLp ω))
  have hus_y_ae : (nw0 : PeriodicStrip → ℝ) =ᵐ[volume] partialY us := by
    filter_upwards [Lp.coeFn_neg (projZeroL2 (hω.toLp ω)), coeFn_projZeroL2_toLp hω] with z h1 h2
    change (-(projZeroL2 (hω.toLp ω)) : StripL2) z = _
    rw [h1, Pi.neg_apply, h2, hus_y_eq]
  have hus_y_mem : MemLp (partialY us) 2 volume := (Lp.memLp nw0).ae_eq hus_y_ae
  refine ⟨projNonzeroL2_projZeroL2 _, ?_, ?_⟩
  · rw [← hus_toLp]; exact memStripH1_toLp hus_cd hus_mem hus_x_mem hus_y_mem
  · rw [← hus_toLp, stripPartialY_toLp hus_cd hus_mem hus_x_mem hus_y_mem]
    exact Lp.ext_iff.mpr (hus_y_mem.coeFn_toLp.trans hus_y_ae.symm)

/-- FTC integration of the differential enstrophy identity
$\frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{1}{2}\|\omega(t)\|^2\right) = -\nu\|\nabla\omega(t)\|^2$
on $[s, s + t]$. -/
theorem norm_sq_add_two_nu_integral_grad_eq_of_enstrophy_deriv {ν : ℝ} {ω : ℝ → StripL2}
    (hderiv : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivWithinAt (fun r : ℝ ↦ (1 / 2 : ℝ) * ‖ω r‖ ^ 2)
        (-ν * stripGradNormSq (ω τ)) (Set.Ici 0) τ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hint : IntervalIntegrable (fun τ : ℝ ↦ stripGradNormSq (ω τ)) volume s (s + t)) :
    ‖ω (s + t)‖ ^ 2 + 2 * ν * ∫ τ in s..(s + t), stripGradNormSq (ω τ) = ‖ω s‖ ^ 2 := by
  have hcont0 : ContinuousOn (fun r : ℝ ↦ (1 / 2 : ℝ) * ‖ω r‖ ^ 2) (Set.Ici 0) :=
    fun r hr ↦ (hderiv r hr).continuousWithinAt
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 / 2 : ℝ) * ‖ω r‖ ^ 2) (Set.Icc s (s + t)) :=
    hcont0.mono fun r hr ↦ hs.trans hr.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : s ≤ s + t)
    hcont (fun τ hτ ↦
      (hderiv τ (by linarith [hτ.1])).hasDerivAt (Ici_mem_nhds (by linarith [hτ.1])))
    (hint.const_mul (-ν))
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Enstrophy dissipation inequality `(615)` with factor $\nu / 2$ from FTC integration. -/
theorem norm_sq_add_half_nu_integral_grad_le_of_enstrophy_deriv {ν : ℝ} (hν : 0 ≤ ν)
    {ω : ℝ → StripL2}
    (hderiv : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivWithinAt (fun r : ℝ ↦ (1 / 2 : ℝ) * ‖ω r‖ ^ 2)
        (-ν * stripGradNormSq (ω τ)) (Set.Ici 0) τ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hint : IntervalIntegrable (fun τ : ℝ ↦ stripGradNormSq (ω τ)) volume s (s + t)) :
    ‖ω (s + t)‖ ^ 2 + (ν / 2) * ∫ τ in s..(s + t), stripGradNormSq (ω τ) ≤ ‖ω s‖ ^ 2 := by
  have heq := norm_sq_add_two_nu_integral_grad_eq_of_enstrophy_deriv hderiv hs ht hint
  have hnn : 0 ≤ ∫ τ in s..(s + t), stripGradNormSq (ω τ) :=
    intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ stripGradNormSq_nonneg (ω τ)
  nlinarith

/-- Monotonicity $\|\omega(s + t)\|_{L^2} \le \|\omega(s)\|_{L^2}$ from the enstrophy identity. -/
theorem norm_le_of_enstrophy_deriv {ν : ℝ} (hν : 0 ≤ ν) {ω : ℝ → StripL2}
    (hderiv : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivWithinAt (fun r : ℝ ↦ (1 / 2 : ℝ) * ‖ω r‖ ^ 2)
        (-ν * stripGradNormSq (ω τ)) (Set.Ici 0) τ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hint : IntervalIntegrable (fun τ : ℝ ↦ stripGradNormSq (ω τ)) volume s (s + t)) :
    ‖ω (s + t)‖ ≤ ‖ω s‖ := by
  have hle := norm_sq_add_half_nu_integral_grad_le_of_enstrophy_deriv hν hderiv hs ht hint
  have hnn : 0 ≤ ∫ τ in s..(s + t), stripGradNormSq (ω τ) :=
    intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ stripGradNormSq_nonneg (ω τ)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)

/-! ### 3. Explicit Nonzero Classical Global Pure-Shear Gaussian Heat Solution Witness -/

/-- Globally $C^2$, strictly positive heat-kernel time scale equal to $1 + 4\nu t$ for $t \ge 0$. -/
def heatScale (ν t : ℝ) : ℝ :=
  if 0 ≤ t then 1 + 4 * ν * t else (1 - 4 * ν * t + 16 * ν ^ 2 * t ^ 2)⁻¹

/-- Definitional formula for `heatScale`. -/
lemma heatScale_def (ν t : ℝ) :
    heatScale ν t =
      if 0 ≤ t then 1 + 4 * ν * t else (1 - 4 * ν * t + 16 * ν ^ 2 * t ^ 2)⁻¹ := by rfl

/-- On $t \ge 0$, `heatScale ν t` equals $1 + 4 \nu t$. -/
@[simp, grind =] theorem heatScale_of_nonneg (ν : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    heatScale ν t = 1 + 4 * ν * t := by
  rw [heatScale_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

private lemma heatScale_denom_pos (ν t : ℝ) : 0 < 1 - 4 * ν * t + 16 * ν ^ 2 * t ^ 2 := by
  nlinarith [sq_nonneg (1 / 2 - 4 * ν * t)]

/-- Strict positivity of `heatScale ν t` for all $t \in \mathbb{R}$ when $\nu > 0$. -/
theorem heatScale_pos {ν : ℝ} (hν : 0 < ν) (t : ℝ) : 0 < heatScale ν t := by
  rw [heatScale_def]
  split_ifs with ht
  · nlinarith
  · exact inv_pos.mpr (heatScale_denom_pos ν t)

private lemma hasDerivAt_ite_zero {h₁ h₂ h₁' h₂' : ℝ → ℝ}
    (hd1 : ∀ t, HasDerivAt h₁ (h₁' t) t) (hd2 : ∀ t, HasDerivAt h₂ (h₂' t) t)
    (heq0 : h₁ 0 = h₂ 0) (hd0 : h₁' 0 = h₂' 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if 0 ≤ s then h₁ s else h₂ s)
      (if 0 ≤ t then h₁' t else h₂' t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ht (not_lt.mpr h))]
    refine (hd2 t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact ite_eq_right_iff.mpr (fun h ↦ absurd hs (not_lt.mpr h))
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    have hR : HasDerivWithinAt (fun s : ℝ ↦ if 0 ≤ s then h₁ s else h₂ s)
        (h₁' 0) (Set.Ici 0) 0 :=
      (hd1 0).hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hs h))
        (ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h))
    have hL : HasDerivWithinAt (fun s : ℝ ↦ if 0 ≤ s then h₁ s else h₂ s)
        (h₁' 0) (Set.Iic 0) 0 := by
      rw [hd0]
      refine (hd2 0).hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · rcases eq_or_lt_of_le hs with rfl | hlt
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), heq0]
        · exact ite_eq_right_iff.mpr (fun h ↦ absurd hlt (not_lt.mpr h))
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), heq0]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hL.union hR
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht.le h)]
    refine (hd1 t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hs) h)

private lemma hasDerivAt_heatScale_all (ν s : ℝ) :
    HasDerivAt (heatScale ν)
      (if 0 ≤ s then 4 * ν
        else -(-4 * ν + 32 * ν ^ 2 * s) / (1 - 4 * ν * s + 16 * ν ^ 2 * s ^ 2) ^ 2) s := by
  have hq_d : ∀ r, HasDerivAt (fun x : ℝ ↦ 1 - 4 * ν * x + 16 * ν ^ 2 * x ^ 2)
      (-4 * ν + 32 * ν ^ 2 * r) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 4 * ν * x) (-4 * ν) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_id' r).const_mul (4 * ν))
    have h2 : HasDerivAt (fun x : ℝ ↦ 16 * ν ^ 2 * x ^ 2) (32 * ν ^ 2 * r) r := by
      convert ((hasDerivAt_pow 2 r).const_mul (16 * ν ^ 2)) using 1; ring
    exact h1.fun_add h2
  have hd1 : ∀ r, HasDerivAt (fun x : ℝ ↦ 1 + 4 * ν * x) (4 * ν) r := fun r ↦ by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_add ((hasDerivAt_id' r).const_mul (4 * ν))
  have hd2 : ∀ r, HasDerivAt (fun x : ℝ ↦ (1 - 4 * ν * x + 16 * ν ^ 2 * x ^ 2)⁻¹)
      (-(-4 * ν + 32 * ν ^ 2 * r) / (1 - 4 * ν * r + 16 * ν ^ 2 * r ^ 2) ^ 2) r :=
    fun r ↦ (hq_d r).inv (heatScale_denom_pos ν r).ne'
  exact hasDerivAt_ite_zero hd1 hd2 (by simp) (by simp) s

/-- Derivative of `heatScale ν` equals $4\nu$ for every $t \ge 0$ (including $t = 0$). -/
theorem hasDerivAt_heatScale_of_nonneg (ν : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (heatScale ν) (4 * ν) t := by
  have h := hasDerivAt_heatScale_all ν t
  rwa [ite_eq_left_iff.mpr (fun h' ↦ absurd ht h')] at h

/-- Global $C^2$ regularity of `heatScale ν` on $\mathbb{R}$. -/
theorem contDiff_heatScale (ν : ℝ) : ContDiff ℝ 2 (heatScale ν) := by
  let q : ℝ → ℝ := fun s ↦ 1 - 4 * ν * s + 16 * ν ^ 2 * s ^ 2
  let q' : ℝ → ℝ := fun s ↦ -4 * ν + 32 * ν ^ 2 * s
  let f2' : ℝ → ℝ := fun s ↦ -q' s / q s ^ 2
  let f2'' : ℝ → ℝ := fun s ↦ (-32 * ν ^ 2 * q s + 2 * q' s ^ 2) / q s ^ 3
  have hq_ne : ∀ s, q s ≠ 0 := fun s ↦ (heatScale_denom_pos ν s).ne'
  have hq_d : ∀ s, HasDerivAt q (q' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - 4 * ν * r) (-4 * ν) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul (4 * ν))
    have h2 : HasDerivAt (fun r : ℝ ↦ 16 * ν ^ 2 * r ^ 2) (32 * ν ^ 2 * s) s := by
      convert ((hasDerivAt_pow 2 s).const_mul (16 * ν ^ 2)) using 1; ring
    exact h1.fun_add h2
  have hq'_d : ∀ s, HasDerivAt q' (32 * ν ^ 2) s := fun s ↦ by
    simpa [q'] using (hasDerivAt_const s (-4 * ν)).fun_add
      ((hasDerivAt_id' s).const_mul (32 * ν ^ 2))
  have hd2' : ∀ s, HasDerivAt f2' (f2'' s) s := fun s ↦ by
    have hnum : HasDerivAt (fun r ↦ -q' r) (-(32 * ν ^ 2)) s := (hq'_d s).neg
    have hden : HasDerivAt (fun r ↦ q r ^ 2) (2 * q s * q' s) s := by
      convert ((hq_d s).pow 2) using 1; ring
    convert (hnum.fun_div hden (pow_ne_zero 2 (hq_ne s))) using 1
    dsimp only [f2'']
    have hqs : q s ≠ 0 := hq_ne s
    field_simp [hqs]; ring
  have hderiv2 : ∀ s, HasDerivAt (fun r ↦ if 0 ≤ r then 4 * ν else f2' r)
      (if 0 ≤ s then 0 else f2'' s) s :=
    hasDerivAt_ite_zero (fun s ↦ hasDerivAt_const s (4 * ν)) hd2'
      (by simp [q, q', f2']) (by simp [q, q', f2'']; ring)
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_heatScale_all ν s).differentiableAt, by simp, ?_⟩
  rw [show deriv (heatScale ν) = fun s ↦ if 0 ≤ s then 4 * ν else f2' s from
    funext fun s ↦ (hasDerivAt_heatScale_all ν s).deriv,
    show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hderiv2 s).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun s ↦ if 0 ≤ s then 4 * ν else f2' s) = fun s ↦ if 0 ≤ s then 0 else f2'' s
    from funext fun s ↦ (hderiv2 s).deriv,
    show ((0 : ℕ) : WithTop ℕ∞) = 0 by norm_num, contDiff_zero]
  refine Continuous.if_le continuous_const ?_ continuous_const continuous_id fun t ht ↦ by
    subst ht; simp [q, q', f2'']; ring
  have hqc : Continuous q := by dsimp only [q]; fun_prop
  have hq'c : Continuous q' := by dsimp only [q']; fun_prop
  exact ((continuous_const.mul hqc).add (continuous_const.mul (hq'c.pow 2))).div
    (hqc.pow 3) (fun s ↦ pow_ne_zero 3 (hq_ne s))

/-- Explicit pure-shear Gaussian heat velocity $u_s(t, x, y) = \delta s(t)^{-1/2} e^{-y^2/s(t)}$. -/
def shearHeatVel1 (ν δ : ℝ) (t : ℝ) (z : PeriodicStrip) : ℝ :=
  δ * (heatScale ν t) ^ (-(1 : ℝ) / 2) * Real.exp (-(z.2 ^ 2) / heatScale ν t)

/-- Definitional formula for `shearHeatVel1`. -/
lemma shearHeatVel1_def (ν δ : ℝ) (t : ℝ) (z : PeriodicStrip) :
    shearHeatVel1 ν δ t z =
      δ * (heatScale ν t) ^ (-(1 : ℝ) / 2) * Real.exp (-(z.2 ^ 2) / heatScale ν t) := by rfl

/-- Explicit pure-shear Gaussian heat vorticity $\omega_s = -\partial_y u_s$. -/
def shearHeatVort (ν δ : ℝ) (t : ℝ) (z : PeriodicStrip) : ℝ :=
  -partialY (shearHeatVel1 ν δ t) z

/-- Definitional formula for `shearHeatVort`. -/
lemma shearHeatVort_def (ν δ : ℝ) (t : ℝ) (z : PeriodicStrip) :
    shearHeatVort ν δ t z = -partialY (shearHeatVel1 ν δ t) z := by rfl

/-- Explicit pure-shear Gaussian heat stream function
$\psi_s(t, x, y) = -\int_0^y u_s(t, \eta)\,\mathrm{d}\eta$. -/
def shearHeatStream (ν δ : ℝ) (t : ℝ) (z : PeriodicStrip) : ℝ :=
  -∫ y in (0 : ℝ)..z.2, shearHeatVel1 ν δ t (z.1, y)

/-- Definitional formula for `shearHeatStream`. -/
lemma shearHeatStream_def (ν δ : ℝ) (t : ℝ) (z : PeriodicStrip) :
    shearHeatStream ν δ t z = -∫ y in (0 : ℝ)..z.2, shearHeatVel1 ν δ t (z.1, y) := by rfl

/-- Explicit pure-shear Gaussian heat velocity vector field $(u_s, 0)$. -/
def shearHeatVel (ν δ : ℝ) (t : ℝ) (z : PeriodicStrip) : ℝ × ℝ :=
  (shearHeatVel1 ν δ t z, 0)

/-- Definitional formula for `shearHeatVel`. -/
lemma shearHeatVel_def (ν δ : ℝ) (t : ℝ) (z : PeriodicStrip) :
    shearHeatVel ν δ t z = (shearHeatVel1 ν δ t z, 0) := by rfl

/-- Closed-form formula for `shearHeatVort`:
$\omega_s(t, x, y) = 2 \delta y \, s(t)^{-3/2} e^{-y^2/s(t)}$. -/
theorem shearHeatVort_eq {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) (z : PeriodicStrip) :
    shearHeatVort ν δ t z =
      2 * δ * z.2 * (heatScale ν t) ^ (-(3 : ℝ) / 2) * Real.exp (-(z.2 ^ 2) / heatScale ν t) := by
  set s := heatScale ν t
  have hs : 0 < s := heatScale_pos hν t
  have hd : HasDerivAt (fun y : ℝ ↦ shearHeatVel1 ν δ t (z.1, y))
      (δ * s ^ (-(1 : ℝ) / 2) * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s))) z.2 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / s) (-2 * z.2 / s) z.2 := by
      convert (((hasDerivAt_pow 2 z.2).neg).div_const s) using 1; ring
    exact (h1.exp).const_mul (δ * s ^ (-(1 : ℝ) / 2))
  rw [shearHeatVort_def, partialY_def, hd.deriv]
  have hpow : s ^ (-(1 : ℝ) / 2) / s = s ^ (-(3 : ℝ) / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs]; norm_num
  rw [← hpow]; ring

private lemma partialY_shearHeatVort_eq {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) (z : PeriodicStrip) :
    partialY (shearHeatVort ν δ t) z =
      2 * δ * (heatScale ν t) ^ (-(3 : ℝ) / 2) *
        (1 - 2 * z.2 ^ 2 / heatScale ν t) * Real.exp (-(z.2 ^ 2) / heatScale ν t) := by
  set s := heatScale ν t
  have hfun : (fun y : ℝ ↦ shearHeatVort ν δ t (z.1, y)) =
      fun y : ℝ ↦ 2 * δ * s ^ (-(3 : ℝ) / 2) * (y * Real.exp (-(y ^ 2) / s)) :=
    funext fun y ↦ by rw [shearHeatVort_eq hν δ t (z.1, y)]; ring
  have harg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / s) (-2 * z.2 / s) z.2 := by
    convert (((hasDerivAt_pow 2 z.2).neg).div_const s) using 1; ring
  have hd := ((hasDerivAt_id' z.2).fun_mul harg.exp).const_mul (2 * δ * s ^ (-(3 : ℝ) / 2))
  rw [partialY_def, hfun, hd.deriv]; ring

private lemma partialX_shearHeatVel1 {ν : ℝ} (δ t : ℝ) :
    partialX (shearHeatVel1 ν δ t) = 0 :=
  funext fun z ↦ partialX_of_indep_x
    (fun y ↦ δ * (heatScale ν t) ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / heatScale ν t)) z

private lemma partialX_shearHeatVort {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    partialX (shearHeatVort ν δ t) = 0 := by
  rw [show shearHeatVort ν δ t = fun p : PeriodicStrip ↦
      2 * δ * p.2 * (heatScale ν t) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(p.2 ^ 2) / heatScale ν t) from funext (shearHeatVort_eq hν δ t)]
  exact funext fun z ↦ partialX_of_indep_x
    (fun y ↦ 2 * δ * y * (heatScale ν t) ^ (-(3 : ℝ) / 2) * Real.exp (-(y ^ 2) / heatScale ν t)) z

private lemma contDiff_shearHeatVel1 {ν : ℝ} (hν : 0 < ν) (δ : ℝ) :
    ContDiff ℝ 2 (liftTimeStrip (shearHeatVel1 ν δ)) := by
  have hs_cd : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ heatScale ν q.1) :=
    (contDiff_heatScale ν).comp contDiff_fst
  have hs_ne : ∀ q : ℝ × (ℝ × ℝ), heatScale ν q.1 ≠ 0 := fun q ↦ (heatScale_pos hν q.1).ne'
  have h1 := hs_cd.rpow_const_of_ne (p := -(1 : ℝ) / 2) hs_ne
  have h2 := Real.contDiff_exp.comp
    (((contDiff_snd.comp contDiff_snd).pow 2).neg.div hs_cd hs_ne)
  exact (contDiff_const.mul h1).mul h2

private lemma contDiff_shearHeatVort {ν : ℝ} (hν : 0 < ν) (δ : ℝ) :
    ContDiff ℝ 2 (liftTimeStrip (shearHeatVort ν δ)) := by
  rw [show liftTimeStrip (shearHeatVort ν δ) = fun q : ℝ × (ℝ × ℝ) ↦
      2 * δ * q.2.2 * (heatScale ν q.1) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(q.2.2 ^ 2) / heatScale ν q.1) from
    funext fun q ↦ shearHeatVort_eq hν δ q.1 ((q.2.1 : Torus2Pi), q.2.2)]
  have hs_cd : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ heatScale ν q.1) :=
    (contDiff_heatScale ν).comp contDiff_fst
  have hs_ne : ∀ q : ℝ × (ℝ × ℝ), heatScale ν q.1 ≠ 0 := fun q ↦ (heatScale_pos hν q.1).ne'
  have h1 := hs_cd.rpow_const_of_ne (p := -(3 : ℝ) / 2) hs_ne
  have h2 := Real.contDiff_exp.comp
    (((contDiff_snd.comp contDiff_snd).pow 2).neg.div hs_cd hs_ne)
  exact ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul h1).mul h2

private lemma contDiff_shearHeatStream {ν : ℝ} (hν : 0 < ν) (δ : ℝ) :
    ContDiff ℝ 2 (liftTimeStrip (shearHeatStream ν δ)) := by
  let F : ℝ × (ℝ × ℝ) → ℝ → ℝ := fun q u ↦
    δ * (heatScale ν q.1) ^ (-(1 : ℝ) / 2) * Real.exp (-((q.2.2 * u) ^ 2) / heatScale ν q.1)
  have hF_eq : liftTimeStrip (shearHeatStream ν δ) =
      fun q : ℝ × (ℝ × ℝ) ↦ -(q.2.2 * ∫ u in (0 : ℝ)..1, F q u) := funext fun q ↦ by
    change -(∫ y in (0 : ℝ)..q.2.2,
        δ * (heatScale ν q.1) ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / heatScale ν q.1)) = _
    congr 1
    by_cases hy : q.2.2 = 0
    · simp [hy]
    · have hcomp := intervalIntegral.integral_comp_mul_left
        (fun y : ℝ ↦ δ * (heatScale ν q.1) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(y ^ 2) / heatScale ν q.1))
        (a := (0 : ℝ)) (b := 1) hy
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      dsimp only [F]; rw [hcomp, mul_inv_cancel_left₀ hy]
  have hs_cd : ContDiff ℝ 2 (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦ heatScale ν p.1.1) :=
    (contDiff_heatScale ν).comp (contDiff_fst.comp contDiff_fst)
  have hs_ne : ∀ p : (ℝ × (ℝ × ℝ)) × ℝ, heatScale ν p.1.1 ≠ 0 :=
    fun p ↦ (heatScale_pos hν p.1.1).ne'
  have hF_cd : ContDiff ℝ 2 (Function.uncurry F) :=
    (contDiff_const.mul (hs_cd.rpow_const_of_ne hs_ne)).mul
      (Real.contDiff_exp.comp
        ((((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).mul contDiff_snd).pow 2).neg.div
          hs_cd hs_ne))
  rw [hF_eq]
  exact ((contDiff_snd.comp contDiff_snd).mul
    (hF_cd.parametric_intervalIntegral (n := (2 : ℕ)) (a := (0 : ℝ)) (b := 1) (μ := volume))).neg

/-- The explicit pure-shear Gaussian heat solution solves `\eqref{IVP Poiseuille}` globally for
all $\nu > 0$ and $\delta \in \mathbb{R}$. -/
theorem isPoiseuillePerturbationSolution_shearHeat {ν : ℝ} (hν : 0 < ν) (δ : ℝ) :
    IsPoiseuillePerturbationSolution ν (shearHeatVort ν δ) (shearHeatStream ν δ)
      (shearHeatVel ν δ) := by
  have hdy_stream : ∀ t z, partialY (shearHeatStream ν δ t) z = -shearHeatVel1 ν δ t z :=
    fun t z ↦ by
      have hcont : Continuous (fun y : ℝ ↦ shearHeatVel1 ν δ t (z.1, y)) := by
        dsimp only [shearHeatVel1]; fun_prop
      exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 z.2)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 z.2)) hcont.continuousAt).neg.deriv
  have hdx_stream : ∀ t z, partialX (shearHeatStream ν δ t) z = 0 := fun t z ↦
    partialX_of_indep_x (fun y ↦ -∫ η in (0 : ℝ)..y,
      δ * (heatScale ν t) ^ (-(1 : ℝ) / 2) * Real.exp (-(η ^ 2) / heatScale ν t)) z
  refine ⟨contDiff_shearHeatVort hν δ, contDiff_shearHeatStream hν δ, ?_, ?_, ?_⟩
  · intro t ht z
    set s := heatScale ν t
    have hs : 0 < s := heatScale_pos hν t
    have hpow2 : s ^ (-(3 : ℝ) / 2) / s ^ 2 = s ^ (-(7 : ℝ) / 2) := by
      rw [div_eq_mul_inv, show (s ^ 2)⁻¹ = s ^ (-(2 : ℝ)) by
        rw [Real.rpow_neg hs.le, Real.rpow_two], ← Real.rpow_add hs]; norm_num
    have hdt : partialT (shearHeatVort ν δ) t z =
        4 * ν * δ * z.2 * (2 * z.2 ^ 2 - 3 * s) * s ^ (-(7 : ℝ) / 2) *
          Real.exp (-(z.2 ^ 2) / s) := by
      have hfun : (fun r : ℝ ↦ shearHeatVort ν δ r z) =
          fun r : ℝ ↦ 2 * δ * z.2 * ((heatScale ν r) ^ (-(3 : ℝ) / 2) *
            Real.exp (-(z.2 ^ 2) / heatScale ν r)) := funext fun r ↦ by
        rw [shearHeatVort_eq hν δ r z]; ring
      have hsd := hasDerivAt_heatScale_of_nonneg ν ht
      have hp_d : HasDerivAt (fun r : ℝ ↦ (heatScale ν r) ^ (-(3 : ℝ) / 2))
          (4 * ν * (-(3 : ℝ) / 2) * s ^ (-(3 : ℝ) / 2 - 1)) t :=
        hsd.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hs.ne')
      have he_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-(z.2 ^ 2) / heatScale ν r))
          (Real.exp (-(z.2 ^ 2) / s) * (z.2 ^ 2 / s ^ 2 * (4 * ν))) t := by
        have harg : HasDerivAt (fun r : ℝ ↦ -(z.2 ^ 2) / heatScale ν r)
            (z.2 ^ 2 / s ^ 2 * (4 * ν)) t := by
          convert ((hasDerivAt_const t (-(z.2 ^ 2))).fun_div hsd hs.ne') using 1
          dsimp only [s]; ring
        exact harg.exp
      have hprod := (hp_d.fun_mul he_d).const_mul (2 * δ * z.2)
      rw [partialT_def, hfun, hprod.deriv]
      have hpow1 : s ^ (-(3 : ℝ) / 2 - 1) = s * s ^ (-(7 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' hs.le (by norm_num)]; norm_num
      have hterm : s ^ (-(3 : ℝ) / 2) * (Real.exp (-(z.2 ^ 2) / s) * (z.2 ^ 2 / s ^ 2 * (4 * ν))) =
          4 * ν * z.2 ^ 2 * s ^ (-(7 : ℝ) / 2) * Real.exp (-(z.2 ^ 2) / s) := by
        rw [← hpow2]; ring
      rw [hterm, hpow1]; ring
    have hdy2 : partialY (partialY (shearHeatVort ν δ t)) z =
        4 * δ * z.2 * (2 * z.2 ^ 2 - 3 * s) * s ^ (-(7 : ℝ) / 2) *
          Real.exp (-(z.2 ^ 2) / s) := by
      have harg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / s) (-2 * z.2 / s) z.2 := by
        convert (((hasDerivAt_pow 2 z.2).neg).div_const s) using 1; ring
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y ^ 2 / s) (-4 * z.2 / s) z.2 := by
        convert ((hasDerivAt_const z.2 (1 : ℝ)).fun_sub
          (((hasDerivAt_pow 2 z.2).const_mul 2).div_const s)) using 1; ring
      have hd := (hlin.fun_mul harg.exp).const_mul (2 * δ * s ^ (-(3 : ℝ) / 2))
      rw [show partialY (shearHeatVort ν δ t) = fun p ↦ 2 * δ * s ^ (-(3 : ℝ) / 2) *
          ((1 - 2 * p.2 ^ 2 / s) * Real.exp (-(p.2 ^ 2) / s)) from funext fun p ↦ by
            rw [partialY_shearHeatVort_eq hν δ t p]; ring,
        partialY_def, hd.deriv, ← hpow2]
      have hsne : s ≠ 0 := hs.ne'
      field_simp [hsne]; ring
    rw [hdt, hdx_stream t z, laplacian2D_def, partialX_shearHeatVort hν δ t, partialX_zero,
      zero_add, hdy2, advect2D_def, shearHeatVel_def, partialX_shearHeatVort hν δ t]
    simp; ring
  · intro t _ z
    rw [laplacian2D_def, show partialX (shearHeatStream ν δ t) = 0 from funext (hdx_stream t),
      partialX_zero, zero_add, show partialY (shearHeatStream ν δ t) =
        fun p ↦ -shearHeatVel1 ν δ t p from funext (hdy_stream t),
      partialY_neg, shearHeatVort_def]
  · intro t _ z
    ext
    · rw [shearHeatVel_def, perpGrad2D_fst, hdy_stream t z, neg_neg]
    · rw [shearHeatVel_def, perpGrad2D_snd, hdx_stream t z]

private lemma rpow_sq_eq {s : ℝ} (hs : 0 < s) (a : ℝ) : (s ^ a) ^ 2 = s ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; push_cast; ring_nf

private lemma integrable_y_pow_exp {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ k * Real.exp (-b * y ^ 2)) (volume : Measure ℝ) := by
  have hbase : Integrable (fun y : ℝ ↦ Real.exp (-(b / 2) * y ^ 2)) (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq (by positivity)
  have htend : Tendsto (fun r : ℝ ↦ r ^ k * Real.exp (-(b / 2) * r ^ 2)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop (show 0 < b / 2 by positivity))
    have h2 : Tendsto (fun r : ℝ ↦ (b / 2)⁻¹ ^ k * ((b / 2 * r) ^ k * Real.exp (-(b / 2 * r))))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def, id_eq] using h1.const_mul ((b / 2)⁻¹ ^ k)
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : r ≤ r ^ 2 := by nlinarith
    have hexp : Real.exp (-(b / 2) * r ^ 2) ≤ Real.exp (-(b / 2) * r) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc r ^ k * Real.exp (-(b / 2) * r ^ 2)
        ≤ r ^ k * Real.exp (-(b / 2) * r) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (b / 2)⁻¹ ^ k * ((b / 2 * r) ^ k * Real.exp (-(b / 2 * r))) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ (by positivity), neg_mul]
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 1 zero_lt_one)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn
    (f := fun r : ℝ ↦ r ^ k * Real.exp (-(b / 2) * r ^ 2)) (by fun_prop)
  have hC : ∀ y : ℝ, |y| ^ k * Real.exp (-(b / 2) * y ^ 2) ≤ max M 1 := fun y ↦ by
    by_cases hy : |y| ≤ max R 0
    · have h := hM |y| ⟨abs_nonneg y, hy⟩
      rw [Real.norm_of_nonneg (by positivity), sq_abs] at h
      exact h.trans (le_max_left _ _)
    · have h := (hR |y| (le_trans (le_max_left R 0) (le_of_not_ge hy))).le
      rw [sq_abs] at h
      exact h.trans (le_max_right _ _)
  refine (hbase.const_mul (max (max M 1) 0)).mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    show -b * y ^ 2 = -(b / 2) * y ^ 2 + -(b / 2) * y ^ 2 by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hC y).trans (le_max_left _ _)) (Real.exp_pos _).le

private lemma hasDerivAt_neg_gauss {b : ℝ} (hb : 0 < b) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(2 * b)⁻¹ * Real.exp (-b * x ^ 2)) (y * Real.exp (-b * y ^ 2)) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -b * x ^ 2) (-2 * b * y) y := by
    convert ((hasDerivAt_pow 2 y).const_mul (-b)) using 1; ring
  convert (h1.exp.const_mul (-(2 * b)⁻¹)) using 1
  field_simp [hb.ne']

private lemma integral_y2_exp {b : ℝ} (hb : 0 < b) :
    ∫ y : ℝ, y ^ 2 * Real.exp (-b * y ^ 2) = (2 * b)⁻¹ * Real.sqrt (Real.pi / b) := by
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ ↦ hasDerivAt_id' y) (fun y _ ↦ hasDerivAt_neg_gauss hb y)
    (by convert integrable_y_pow_exp hb 2 using 1; ext y; simp only [Pi.mul_apply]; ring)
    (by convert (integrable_exp_neg_mul_sq hb).const_mul (-(2 * b)⁻¹) using 1
        ext y; simp only [Pi.mul_apply]; ring)
    (by convert (integrable_y_pow_exp hb 1).const_mul (-(2 * b)⁻¹) using 1
        ext y; simp only [Pi.mul_apply]; ring)
  rw [show (∫ y : ℝ, y * (y * Real.exp (-b * y ^ 2))) = ∫ y : ℝ, y ^ 2 * Real.exp (-b * y ^ 2) from
    integral_congr_ae (Eventually.of_forall fun y ↦ by ring)] at hibp
  rw [hibp]; simp only [one_mul, integral_const_mul, integral_gaussian b]; ring

private lemma integral_y4_exp {b : ℝ} (hb : 0 < b) :
    ∫ y : ℝ, y ^ 4 * Real.exp (-b * y ^ 2) = 3 * (4 * b ^ 2)⁻¹ * Real.sqrt (Real.pi / b) := by
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ ↦ by simpa using hasDerivAt_pow 3 y) (fun y _ ↦ hasDerivAt_neg_gauss hb y)
    (by convert integrable_y_pow_exp hb 4 using 1; ext y; simp only [Pi.mul_apply]; ring)
    (by convert (integrable_y_pow_exp hb 2).const_mul (-(3 * (2 * b)⁻¹)) using 1
        ext y; simp only [Pi.mul_apply]; ring)
    (by convert (integrable_y_pow_exp hb 3).const_mul (-(2 * b)⁻¹) using 1
        ext y; simp only [Pi.mul_apply]; ring)
  have hlhs : (∫ y : ℝ, y ^ 3 * (y * Real.exp (-b * y ^ 2))) =
      ∫ y : ℝ, y ^ 4 * Real.exp (-b * y ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  have hrhs : (∫ y : ℝ, (3 * y ^ 2) * (-(2 * b)⁻¹ * Real.exp (-b * y ^ 2))) =
      (-(3 * (2 * b)⁻¹)) * ∫ y : ℝ, y ^ 2 * Real.exp (-b * y ^ 2) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [hlhs, hrhs, integral_y2_exp hb] at hibp
  rw [hibp]; field_simp [hb.ne']; ring

private lemma memLp_of_indep_x {f : PeriodicStrip → ℝ} (g : ℝ → ℝ)
    (hfg : ∀ z : PeriodicStrip, f z = g z.2) (hg : MemLp g 2 (volume : Measure ℝ)) :
    MemLp f 2 (volume : Measure PeriodicStrip) := by
  rw [show f = fun z : PeriodicStrip ↦ g z.2 from funext hfg, Measure.volume_eq_prod]
  exact hg.comp_snd (volume : Measure Torus2Pi)

private lemma norm_sq_toLp_indep_x {f : PeriodicStrip → ℝ} (g : ℝ → ℝ)
    (hfg : ∀ z : PeriodicStrip, f z = g z.2)
    (hf : MemLp f 2 (volume : Measure PeriodicStrip)) :
    ‖hf.toLp f‖ ^ 2 = 2 * Real.pi * ∫ y : ℝ, g y ^ 2 := by
  rw [← integral_sq_eq_norm_sq]
  have hcongr : (∫ z : PeriodicStrip, (hf.toLp f z) ^ 2) =
      ∫ z : PeriodicStrip, (1 : ℝ) * g z.2 ^ 2 :=
    integral_congr_ae (hf.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz, hfg z, one_mul])
  rw [hcongr, Measure.volume_eq_prod,
    integral_prod_mul (f := fun _ : Torus2Pi ↦ (1 : ℝ)) (g := fun y : ℝ ↦ g y ^ 2),
    integral_torus2Pi_const, smul_eq_mul, mul_one]

private lemma projNonzeroL2_toLp_indep_x {f : PeriodicStrip → ℝ} (g : ℝ → ℝ)
    (hfg : ∀ z : PeriodicStrip, f z = g z.2)
    (hf : MemLp f 2 (volume : Measure PeriodicStrip)) :
    projNonzeroL2 (hf.toLp f) = 0 := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_projNonzeroL2_toLp hf, Lp.coeFn_zero ℝ 2 volume] with z h1 h2
  rw [h1, h2, Pi.zero_apply, projNonzero_def, projZero_def, hfg z]
  simp_rw [hfg]
  rw [integral_torus2Pi_const, smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne', sub_self]

/-- $L^2(\mathbb{T} \times \mathbb{R})$ membership of `shearHeatVel1 ν δ t`. -/
theorem memLp_shearHeatVel1 {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    MemLp (shearHeatVel1 ν δ t) 2 (volume : Measure PeriodicStrip) := by
  set s := heatScale ν t
  have hs : 0 < s := heatScale_pos hν t
  refine memLp_of_indep_x
    (fun y : ℝ ↦ δ * s ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / s))
    (fun z ↦ shearHeatVel1_def ν δ t z)
    ((memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).mpr ?_)
  have heq : (fun y : ℝ ↦ (δ * s ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / s)) ^ 2) =
      fun y ↦ (δ ^ 2 * s⁻¹) * Real.exp (-(2 / s) * y ^ 2) := funext fun y ↦ by
    rw [mul_pow, mul_pow, rpow_sq_eq hs, ← Real.exp_nat_mul]
    have h1 : (2 : ℝ) * (-(1 : ℝ) / 2) = -1 := by norm_num
    have h2 : (2 : ℕ) * (-(y ^ 2) / s) = -(2 / s) * y ^ 2 := by push_cast; ring
    rw [h1, Real.rpow_neg_one, h2]
  rw [heq]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

/-- $L^2(\mathbb{T} \times \mathbb{R})$ membership of `shearHeatVort ν δ t`. -/
theorem memLp_shearHeatVort {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    MemLp (shearHeatVort ν δ t) 2 (volume : Measure PeriodicStrip) := by
  set s := heatScale ν t
  have hs : 0 < s := heatScale_pos hν t
  refine memLp_of_indep_x
    (fun y : ℝ ↦ 2 * δ * y * s ^ (-(3 : ℝ) / 2) * Real.exp (-(y ^ 2) / s))
    (fun z ↦ shearHeatVort_eq hν δ t z)
    ((memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).mpr ?_)
  have heq : (fun y : ℝ ↦ (2 * δ * y * s ^ (-(3 : ℝ) / 2) * Real.exp (-(y ^ 2) / s)) ^ 2) =
      fun y ↦ (4 * δ ^ 2 * s ^ (-(3 : ℝ))) * (y ^ 2 * Real.exp (-(2 / s) * y ^ 2)) :=
    funext fun y ↦ by
      rw [mul_pow, mul_pow, rpow_sq_eq hs, ← Real.exp_nat_mul]
      have h1 : (2 : ℝ) * (-(3 : ℝ) / 2) = -3 := by norm_num
      have h2 : (2 : ℕ) * (-(y ^ 2) / s) = -(2 / s) * y ^ 2 := by push_cast; ring
      rw [h1, h2]; ring
  rw [heq]; exact (integrable_y_pow_exp (by positivity) 2).const_mul _

/-- `StripL2` lift of the pure-shear Gaussian heat velocity `shearHeatVel1`. -/
def shearHeatVel1L2 {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) : StripL2 :=
  (memLp_shearHeatVel1 hν δ t).toLp (shearHeatVel1 ν δ t)

/-- `StripL2` lift of the pure-shear Gaussian heat vorticity `shearHeatVort`. -/
def shearHeatVortL2 {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) : StripL2 :=
  (memLp_shearHeatVort hν δ t).toLp (shearHeatVort ν δ t)

/-- Definitional formula for `shearHeatVel1L2`. -/
lemma shearHeatVel1L2_def {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    shearHeatVel1L2 hν δ t = (memLp_shearHeatVel1 hν δ t).toLp (shearHeatVel1 ν δ t) := by rfl

/-- Definitional formula for `shearHeatVortL2`. -/
lemma shearHeatVortL2_def {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    shearHeatVortL2 hν δ t = (memLp_shearHeatVort hν δ t).toLp (shearHeatVort ν δ t) := by rfl

/-- `shearHeatVel1L2` is purely shear ($\mathbb{P}_{\neq} u_s = 0$). -/
@[simp, grind =] theorem projNonzeroL2_shearHeatVel1L2 {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    projNonzeroL2 (shearHeatVel1L2 hν δ t) = 0 := by
  rw [shearHeatVel1L2_def]
  exact projNonzeroL2_toLp_indep_x
    (fun y : ℝ ↦ δ * (heatScale ν t) ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / heatScale ν t))
    (fun z ↦ shearHeatVel1_def ν δ t z) (memLp_shearHeatVel1 hν δ t)

/-- `shearHeatVortL2` is purely shear ($\mathbb{P}_{\neq} \omega_s = 0$). -/
@[simp, grind =] theorem projNonzeroL2_shearHeatVortL2 {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    projNonzeroL2 (shearHeatVortL2 hν δ t) = 0 := by
  rw [shearHeatVortL2_def]
  exact projNonzeroL2_toLp_indep_x
    (fun y : ℝ ↦ 2 * δ * y * (heatScale ν t) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(y ^ 2) / heatScale ν t))
    (fun z ↦ shearHeatVort_eq hν δ t z) (memLp_shearHeatVort hν δ t)

/-- `shearHeatVel1L2` lies in `MemStripH1`. -/
theorem memStripH1_shearHeatVel1L2 {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    MemStripH1 (shearHeatVel1L2 hν δ t) := by
  have hcd : ContDiff ℝ 1 (liftStrip (shearHeatVel1 ν δ t)) :=
    ((contDiff_shearHeatVel1 hν δ).comp (contDiff_const.prodMk contDiff_id)).of_le one_le_two
  have hfx : MemLp (partialX (shearHeatVel1 ν δ t)) 2 volume :=
    partialX_shearHeatVel1 δ t ▸ MemLp.zero
  have hfy : MemLp (partialY (shearHeatVel1 ν δ t)) 2 volume := by
    rw [show partialY (shearHeatVel1 ν δ t) = fun z ↦ -shearHeatVort ν δ t z from
      funext fun z ↦ by rw [shearHeatVort_def, neg_neg]]
    exact (memLp_shearHeatVort hν δ t).neg
  rw [shearHeatVel1L2_def]
  exact memStripH1_toLp hcd (memLp_shearHeatVel1 hν δ t) hfx hfy

/-- Exact vertical derivative identity $\partial_y u_s = -\omega_s$ on `StripL2`. -/
theorem stripPartialY_shearHeatVel1L2_eq_neg_vort {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    stripPartialY (shearHeatVel1L2 hν δ t) = -shearHeatVortL2 hν δ t := by
  have hcd : ContDiff ℝ 1 (liftStrip (shearHeatVel1 ν δ t)) :=
    ((contDiff_shearHeatVel1 hν δ).comp (contDiff_const.prodMk contDiff_id)).of_le one_le_two
  have hfx : MemLp (partialX (shearHeatVel1 ν δ t)) 2 volume :=
    partialX_shearHeatVel1 δ t ▸ MemLp.zero
  have hfy : MemLp (partialY (shearHeatVel1 ν δ t)) 2 volume := by
    rw [show partialY (shearHeatVel1 ν δ t) = fun z ↦ -shearHeatVort ν δ t z from
      funext fun z ↦ by rw [shearHeatVort_def, neg_neg]]
    exact (memLp_shearHeatVort hν δ t).neg
  rw [shearHeatVel1L2_def, stripPartialY_toLp hcd (memLp_shearHeatVel1 hν δ t) hfx hfy,
    shearHeatVortL2_def]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [hfy.coeFn_toLp, Lp.coeFn_neg ((memLp_shearHeatVort hν δ t).toLp _),
    (memLp_shearHeatVort hν δ t).coeFn_toLp] with z h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, shearHeatVort_def, neg_neg]

private lemma memLp_partialY_shearHeatVort {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    MemLp (partialY (shearHeatVort ν δ t)) 2 (volume : Measure PeriodicStrip) := by
  set s := heatScale ν t
  have hs : 0 < s := heatScale_pos hν t
  refine memLp_of_indep_x
    (fun y : ℝ ↦ 2 * δ * s ^ (-(3 : ℝ) / 2) * (1 - 2 * y ^ 2 / s) * Real.exp (-(y ^ 2) / s))
    (fun z ↦ partialY_shearHeatVort_eq hν δ t z)
    ((memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).mpr ?_)
  have heq : (fun y : ℝ ↦
      (2 * δ * s ^ (-(3 : ℝ) / 2) * (1 - 2 * y ^ 2 / s) * Real.exp (-(y ^ 2) / s)) ^ 2) =
      fun y ↦ (4 * δ ^ 2 * s ^ (-(3 : ℝ))) *
        (Real.exp (-(2 / s) * y ^ 2) - (4 / s) * (y ^ 2 * Real.exp (-(2 / s) * y ^ 2)) +
          (4 / s ^ 2) * (y ^ 4 * Real.exp (-(2 / s) * y ^ 2))) := funext fun y ↦ by
    rw [mul_pow, mul_pow, mul_pow, rpow_sq_eq hs, ← Real.exp_nat_mul]
    have h1 : (2 : ℝ) * (-(3 : ℝ) / 2) = -3 := by norm_num
    have h2 : (2 : ℕ) * (-(y ^ 2) / s) = -(2 / s) * y ^ 2 := by push_cast; ring
    rw [h1, h2]; ring
  rw [heq]
  exact (((integrable_exp_neg_mul_sq (by positivity)).sub
    ((integrable_y_pow_exp (by positivity) 2).const_mul (4 / s))).add
    ((integrable_y_pow_exp (by positivity) 4).const_mul (4 / s ^ 2))).const_mul _

/-- `shearHeatVortL2` lies in `MemStripH1`. -/
theorem memStripH1_shearHeatVortL2 {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    MemStripH1 (shearHeatVortL2 hν δ t) := by
  have hcd : ContDiff ℝ 1 (liftStrip (shearHeatVort ν δ t)) :=
    ((contDiff_shearHeatVort hν δ).comp (contDiff_const.prodMk contDiff_id)).of_le one_le_two
  have hfx : MemLp (partialX (shearHeatVort ν δ t)) 2 volume :=
    partialX_shearHeatVort hν δ t ▸ MemLp.zero
  rw [shearHeatVortL2_def]
  exact memStripH1_toLp hcd (memLp_shearHeatVort hν δ t) hfx (memLp_partialY_shearHeatVort hν δ t)

/-- Exact squared $L^2$ norm of `shearHeatVel1L2`. -/
theorem norm_shearHeatVel1L2_sq {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    ‖shearHeatVel1L2 hν δ t‖ ^ 2 =
      2 * Real.pi * δ ^ 2 * Real.sqrt (Real.pi / 2) * (heatScale ν t) ^ (-(1 : ℝ) / 2) := by
  set s := heatScale ν t
  have hs : 0 < s := heatScale_pos hν t
  rw [shearHeatVel1L2_def, norm_sq_toLp_indep_x
    (fun y : ℝ ↦ δ * s ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / s))
    (fun z ↦ shearHeatVel1_def ν δ t z)]
  have hcongr : (∫ y : ℝ, (δ * s ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / s)) ^ 2) =
      (δ ^ 2 * s⁻¹) * ∫ y : ℝ, Real.exp (-(2 / s) * y ^ 2) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only
      rw [mul_pow, mul_pow, rpow_sq_eq hs, ← Real.exp_nat_mul]
      have h1 : (2 : ℝ) * (-(1 : ℝ) / 2) = -1 := by norm_num
      have h2 : (2 : ℕ) * (-(y ^ 2) / s) = -(2 / s) * y ^ 2 := by push_cast; ring
      rw [h1, Real.rpow_neg_one, h2])
  rw [hcongr, integral_gaussian (2 / s),
    show Real.pi / (2 / s) = (Real.pi / 2) * s by field_simp [hs.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow s]
  have hpow : s⁻¹ * s ^ ((1 : ℝ) / 2) = s ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one s, ← Real.rpow_add hs]; norm_num
  calc 2 * Real.pi * (δ ^ 2 * s⁻¹ * (Real.sqrt (Real.pi / 2) * s ^ ((1 : ℝ) / 2)))
      = 2 * Real.pi * δ ^ 2 * Real.sqrt (Real.pi / 2) * (s⁻¹ * s ^ ((1 : ℝ) / 2)) := by ring
    _ = _ := by rw [hpow]

/-- Exact squared $L^2$ norm of `shearHeatVortL2`. -/
theorem norm_shearHeatVortL2_sq {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    ‖shearHeatVortL2 hν δ t‖ ^ 2 =
      2 * Real.pi * δ ^ 2 * Real.sqrt (Real.pi / 2) * (heatScale ν t) ^ (-(3 : ℝ) / 2) := by
  set s := heatScale ν t
  have hs : 0 < s := heatScale_pos hν t
  rw [shearHeatVortL2_def, norm_sq_toLp_indep_x
    (fun y : ℝ ↦ 2 * δ * y * s ^ (-(3 : ℝ) / 2) * Real.exp (-(y ^ 2) / s))
    (fun z ↦ shearHeatVort_eq hν δ t z)]
  have hcongr : (∫ y : ℝ, (2 * δ * y * s ^ (-(3 : ℝ) / 2) * Real.exp (-(y ^ 2) / s)) ^ 2) =
      (4 * δ ^ 2 * s ^ (-(3 : ℝ))) * ∫ y : ℝ, y ^ 2 * Real.exp (-(2 / s) * y ^ 2) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only
      rw [mul_pow, mul_pow, rpow_sq_eq hs, ← Real.exp_nat_mul]
      have h1 : (2 : ℝ) * (-(3 : ℝ) / 2) = -3 := by norm_num
      have h2 : (2 : ℕ) * (-(y ^ 2) / s) = -(2 / s) * y ^ 2 := by push_cast; ring
      rw [h1, h2]; ring)
  rw [hcongr, integral_y2_exp (by positivity),
    show Real.pi / (2 / s) = (Real.pi / 2) * s by field_simp [hs.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow s]
  have hpow : s ^ (-(3 : ℝ)) * s * s ^ ((1 : ℝ) / 2) = s ^ (-(3 : ℝ) / 2) := by
    rw [mul_assoc, ← Real.rpow_one_add' hs.le (by norm_num), ← Real.rpow_add hs]; norm_num
  have hcoeff : 4 * (2 * (2 / s))⁻¹ = s := by field_simp [hs.ne']; ring
  calc 2 * Real.pi * (4 * δ ^ 2 * s ^ (-(3 : ℝ)) *
          ((2 * (2 / s))⁻¹ * (Real.sqrt (Real.pi / 2) * s ^ ((1 : ℝ) / 2))))
      = 2 * Real.pi * δ ^ 2 * Real.sqrt (Real.pi / 2) *
          (s ^ (-(3 : ℝ)) * (4 * (2 * (2 / s))⁻¹) * s ^ ((1 : ℝ) / 2)) := by ring
    _ = _ := by rw [hcoeff, hpow]

/-- Exact squared $H^1$ gradient norm of `shearHeatVortL2`. -/
theorem stripGradNormSq_shearHeatVortL2 {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) :
    stripGradNormSq (shearHeatVortL2 hν δ t) =
      6 * Real.pi * δ ^ 2 * Real.sqrt (Real.pi / 2) * (heatScale ν t) ^ (-(5 : ℝ) / 2) := by
  set s := heatScale ν t
  have hs : 0 < s := heatScale_pos hν t
  have hcd : ContDiff ℝ 1 (liftStrip (shearHeatVort ν δ t)) :=
    ((contDiff_shearHeatVort hν δ).comp (contDiff_const.prodMk contDiff_id)).of_le one_le_two
  have hpx0 : stripPartialX (shearHeatVortL2 hν δ t) = 0 := by
    rw [← stripPartialX_projNonzeroL2, projNonzeroL2_shearHeatVortL2, stripPartialX_zero]
  have hfx : MemLp (partialX (shearHeatVort ν δ t)) 2 volume :=
    partialX_shearHeatVort hν δ t ▸ MemLp.zero
  have hfy := memLp_partialY_shearHeatVort hν δ t
  rw [stripGradNormSq_def, hpx0, norm_zero, zero_pow two_ne_zero, zero_add,
    shearHeatVortL2_def, stripPartialY_toLp hcd (memLp_shearHeatVort hν δ t) hfx hfy,
    norm_sq_toLp_indep_x
      (fun y : ℝ ↦ 2 * δ * s ^ (-(3 : ℝ) / 2) * (1 - 2 * y ^ 2 / s) * Real.exp (-(y ^ 2) / s))
      (fun z ↦ partialY_shearHeatVort_eq hν δ t z) hfy]
  have hI0 := integrable_exp_neg_mul_sq (show 0 < 2 / s by positivity)
  have hI2 := integrable_y_pow_exp (show 0 < 2 / s by positivity) 2
  have hI4 := integrable_y_pow_exp (show 0 < 2 / s by positivity) 4
  have hsub : Integrable (fun y : ℝ ↦ Real.exp (-(2 / s) * y ^ 2) -
      (4 / s) * (y ^ 2 * Real.exp (-(2 / s) * y ^ 2))) volume := hI0.sub (hI2.const_mul _)
  have hint_eq : (∫ y : ℝ, (2 * δ * s ^ (-(3 : ℝ) / 2) * (1 - 2 * y ^ 2 / s) *
      Real.exp (-(y ^ 2) / s)) ^ 2) =
      (4 * δ ^ 2 * s ^ (-(3 : ℝ))) *
        ((∫ y : ℝ, Real.exp (-(2 / s) * y ^ 2)) -
          (4 / s) * (∫ y : ℝ, y ^ 2 * Real.exp (-(2 / s) * y ^ 2)) +
          (4 / s ^ 2) * (∫ y : ℝ, y ^ 4 * Real.exp (-(2 / s) * y ^ 2))) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hI0 (hI2.const_mul _),
      ← integral_add hsub (hI4.const_mul _), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only
      rw [mul_pow, mul_pow, mul_pow, rpow_sq_eq hs, ← Real.exp_nat_mul]
      have h1 : (2 : ℝ) * (-(3 : ℝ) / 2) = -3 := by norm_num
      have h2 : (2 : ℕ) * (-(y ^ 2) / s) = -(2 / s) * y ^ 2 := by push_cast; ring
      rw [h1, h2]; ring)
  rw [hint_eq, integral_gaussian (2 / s), integral_y2_exp (by positivity),
    integral_y4_exp (by positivity),
    show Real.pi / (2 / s) = (Real.pi / 2) * s by field_simp [hs.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow s]
  have hcomb : 1 - (4 / s) * (2 * (2 / s))⁻¹ + (4 / s ^ 2) * (3 * (4 * (2 / s) ^ 2)⁻¹) =
      (3 : ℝ) / 4 := by field_simp [hs.ne']; ring
  have hpow : s ^ (-(3 : ℝ)) * s ^ ((1 : ℝ) / 2) = s ^ (-(5 : ℝ) / 2) := by
    rw [← Real.rpow_add hs]; norm_num
  calc 2 * Real.pi * (4 * δ ^ 2 * s ^ (-(3 : ℝ)) *
          (Real.sqrt (Real.pi / 2) * s ^ ((1 : ℝ) / 2) -
            4 / s * ((2 * (2 / s))⁻¹ * (Real.sqrt (Real.pi / 2) * s ^ ((1 : ℝ) / 2))) +
            4 / s ^ 2 * (3 * (4 * (2 / s) ^ 2)⁻¹ *
              (Real.sqrt (Real.pi / 2) * s ^ ((1 : ℝ) / 2)))))
      = 8 * Real.pi * δ ^ 2 * Real.sqrt (Real.pi / 2) *
          (1 - (4 / s) * (2 * (2 / s))⁻¹ + (4 / s ^ 2) * (3 * (4 * (2 / s) ^ 2)⁻¹)) *
          (s ^ (-(3 : ℝ)) * s ^ ((1 : ℝ) / 2)) := by ring
    _ = _ := by rw [hcomb, hpow]; ring

/-- Nonzero initial velocity norm for `shearHeatVel1L2` when $\delta \neq 0$. -/
theorem norm_shearHeatVel1L2_zero_pos {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : δ ≠ 0) :
    0 < ‖shearHeatVel1L2 hν δ 0‖ := by
  have hsq : 0 < ‖shearHeatVel1L2 hν δ 0‖ ^ 2 := by
    rw [norm_shearHeatVel1L2_sq, heatScale_of_nonneg ν le_rfl]
    simp only [mul_zero, add_zero, Real.one_rpow, mul_one]
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
    have hsq_pi : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg (shearHeatVel1L2 hν δ 0)]

/-- Nonzero initial vorticity norm for `shearHeatVortL2` when $\delta \neq 0$. -/
theorem norm_shearHeatVortL2_zero_pos {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : δ ≠ 0) :
    0 < ‖shearHeatVortL2 hν δ 0‖ := by
  have hsq : 0 < ‖shearHeatVortL2 hν δ 0‖ ^ 2 := by
    rw [norm_shearHeatVortL2_sq, heatScale_of_nonneg ν le_rfl]
    simp only [mul_zero, add_zero, Real.one_rpow, mul_one]
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
    have hsq_pi : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg (shearHeatVortL2 hν δ 0)]

/-- Exact differential enstrophy identity for `shearHeatVortL2` on $[0, \infty)$. -/
theorem hasDerivWithinAt_shearHeatVortL2_enstrophy {ν : ℝ} (hν : 0 < ν) (δ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * ‖shearHeatVortL2 hν δ τ‖ ^ 2)
      (-ν * stripGradNormSq (shearHeatVortL2 hν δ t)) (Set.Ici 0) t := by
  have hfun : (fun τ : ℝ ↦ (1 / 2 : ℝ) * ‖shearHeatVortL2 hν δ τ‖ ^ 2) =
      fun τ ↦ (Real.pi * δ ^ 2 * Real.sqrt (Real.pi / 2)) *
        (heatScale ν τ) ^ (-(3 : ℝ) / 2) := funext fun τ ↦ by
    rw [norm_shearHeatVortL2_sq]; ring
  rw [hfun, stripGradNormSq_shearHeatVortL2]
  have hs := heatScale_pos hν t
  have hd := ((hasDerivAt_heatScale_of_nonneg ν ht).rpow_const
    (p := -(3 : ℝ) / 2) (Or.inl hs.ne')).const_mul (Real.pi * δ ^ 2 * Real.sqrt (Real.pi / 2))
  convert hd.hasDerivWithinAt using 1
  have hexp : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
  rw [hexp]; ring

private lemma continuous_stripGradNormSq_shearHeatVortL2 {ν : ℝ} (hν : 0 < ν) (δ : ℝ) :
    Continuous (fun τ : ℝ ↦ stripGradNormSq (shearHeatVortL2 hν δ τ)) := by
  rw [show (fun τ : ℝ ↦ stripGradNormSq (shearHeatVortL2 hν δ τ)) =
      fun τ ↦ 6 * Real.pi * δ ^ 2 * Real.sqrt (Real.pi / 2) *
        (heatScale ν τ) ^ (-(5 : ℝ) / 2) from funext (stripGradNormSq_shearHeatVortL2 hν δ)]
  exact continuous_const.mul
    (((contDiff_heatScale ν).continuous).rpow_const fun τ ↦ Or.inl (heatScale_pos hν τ).ne')

/-- Integrability of `stripGradNormSq (shearHeatVortL2 hν δ τ)` on any compact interval. -/
theorem integrableOn_stripGradNormSq_shearHeatVortL2 {ν : ℝ} (hν : 0 < ν) (δ s t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ stripGradNormSq (shearHeatVortL2 hν δ τ)) (Set.Icc s t) volume :=
  (continuous_stripGradNormSq_shearHeatVortL2 hν δ).integrableOn_Icc

/-- Exact enstrophy identity for `shearHeatVortL2` on every interval $[s, t]$ with
$0 \le s \le t$. -/
theorem norm_shearHeatVortL2_sq_add_two_nu_integral_grad_eq {ν : ℝ} (hν : 0 < ν) (δ : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖shearHeatVortL2 hν δ t‖ ^ 2 +
        2 * ν * ∫ τ in s..t, stripGradNormSq (shearHeatVortL2 hν δ τ) =
      ‖shearHeatVortL2 hν δ s‖ ^ 2 := by
  have heq := norm_sq_add_two_nu_integral_grad_eq_of_enstrophy_deriv
    (fun τ hτ ↦ hasDerivWithinAt_shearHeatVortL2_enstrophy hν δ hτ) hs (sub_nonneg.mpr hst)
    ((continuous_stripGradNormSq_shearHeatVortL2 hν δ).intervalIntegrable s (s + (t - s)))
  simpa only [add_sub_cancel] using heq

/-- Shear velocity energy decay $\|u_s(t)\|_{L^2}^2 \le \|u_s(0)\|_{L^2}^2$ for $t \ge 0$. -/
theorem norm_shearHeatVel1L2_sq_le {ν : ℝ} (hν : 0 < ν) (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖shearHeatVel1L2 hν δ t‖ ^ 2 ≤ ‖shearHeatVel1L2 hν δ 0‖ ^ 2 := by
  rw [norm_shearHeatVel1L2_sq, norm_shearHeatVel1L2_sq, heatScale_of_nonneg ν ht,
    heatScale_of_nonneg ν le_rfl]
  simp only [mul_zero, add_zero, Real.one_rpow, mul_one]
  have hle : (1 + 4 * ν * t) ^ (-(1 : ℝ) / 2) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 1 + 4 * ν * t := by nlinarith
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (mul_one _)

end Papers.arxiv_2108_11602

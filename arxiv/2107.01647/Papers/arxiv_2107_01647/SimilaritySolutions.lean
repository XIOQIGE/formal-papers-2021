module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, P. G. L. Leach,
   "Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation",
   arXiv:2107.01647 (v1), https://arxiv.org/abs/2107.01647, DOI:
   https://doi.org/10.1088/1402-4896/ac0dff. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.PlanarHamiltonian.Quadrature
public import Papers.arxiv_2107_01647.Generators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.DerivativeTest

/-! # Similarity Reductions, Exact Rational Solution, and Periodic Travelling Waves

Similarity reductions, exact rational similarity solution, Hamiltonian quadrature periodic waves,
and stationary-point stability for Paliathanasis and Leach (`arXiv:2107.01647v1`).

## Main declarations
- `scalingZeta`, `scalingAnsatz`, `qzkRationalSol`, `qzkPde_scalingAnsatz`,
  `scalingOde_eq_mul_iff`, `isClassicalQzkSolOn_qzkRationalSol`: `{X₄, X₅}` scaling reduction and
  exact solution `u(t, x, z) = (z + x) / t`.
- `travWaveCoord`, `travWaveCoordPrinted`, `travWaveAnsatz`, `genQzkPde_travWaveAnsatz`,
  `travWave_thirdOrder_iff_exists_secondOrder`, `qzkEnergy`, `qzkEnergy_const_of_eq1`:
  `{X₁ + β X₂, X₁ + γ X₃}` travelling-wave reduction, first integration, and energy integral.
- `qzkWaveField`, `qzkEq1_iff_qzkWaveField`, `genQzkEq04_iff_genQzkWaveField`,
  `printed_eq2_unscaled_refutation`, `qzkEqPlus`, `qzkEqMinus`, `qzkWaveJac_trace_and_dets`,
  `not_isLyapunovStable_qzkEqMinus`, `genQzk_periodic_travWave_of_center`,
  `qzkEqPlus_center_and_periodic_travWave`, `genQzk_exists_equilibrium_of_periodic`,
  `genQzk_exists_strict_equilibrium_of_periodic`, `degenerate_center_periodic_counterexample`:
  equilibria, saddle instability of `U_-`, nonlinear center/stability of `U_+`, and periodic waves.

## Source correspondence
- `main.tex`, Section 3.1 (lines 356–405: `\label{eq1}`,
  `\label{eq2}`) and Section 6 (lines 783–806: `\label{eq.03}`, `\label{eq.04}`, `\label{eq.05}`).

## Formalization notes
Repaired statements and compiling counterexamples are proved for the joint invariant
`y = z - γ t + (γ / β) x`, the integrated general-`f` ODE without the extra `U` factor, the `-U₁ U`
energy term, the `+ 2 U₁ / β²` equilibrium discriminant, trace-zero saddle instability of `U_-`,
and degenerate-center equality `f(U_P) = γ`; see `README.md#formalization-notes`. -/

public section
namespace Papers.arxiv_2107_01647
open Filter Manifold ODE Set Topology
open scoped ContDiff

private lemma comp_hd (f g : ℝ → ℝ) {f' g' t : ℝ} (hf : HasDerivAt f f' (g t))
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s ↦ f (g s)) (f' * g') t := by
  have h := hf.comp t hg; rwa [Function.comp_def] at h

/-! ### 1. Section 3.1.1: `{X₄, X₅}` Scaling Reduction and Exact Rational Solution -/

/-- Similarity coordinate `ζ = x t^{-1/3}` for `{X₄, X₅}`. -/
noncomputable def scalingZeta (w : Fin 3 → ℝ) : ℝ := w 1 * (w 0) ^ (-(1 / 3 : ℝ))
theorem scalingZeta_def (w : Fin 3 → ℝ) : scalingZeta w = w 1 * (w 0) ^ (-(1 / 3 : ℝ)) := by rfl

/-- Similarity ansatz `u(t, x, z) = z / t + U(ζ) t^{-2/3}` for `{X₄, X₅}`. -/
noncomputable def scalingAnsatz (U : ℝ → ℝ) (w : Fin 3 → ℝ) : ℝ :=
  w 2 / w 0 + U (scalingZeta w) * (w 0) ^ (-(2 / 3 : ℝ))
theorem scalingAnsatz_def (U : ℝ → ℝ) (w : Fin 3 → ℝ) :
    scalingAnsatz U w = w 2 / w 0 + U (scalingZeta w) * (w 0) ^ (-(2 / 3 : ℝ)) := by rfl

/-- Exact rational similarity solution `u(t, x, z) = (z + x) / t`. -/
noncomputable def qzkRationalSol (w : Fin 3 → ℝ) : ℝ := (w 2 + w 1) / w 0
theorem qzkRationalSol_def (w : Fin 3 → ℝ) : qzkRationalSol w = (w 2 + w 1) / w 0 := by rfl

private lemma partial_scaling_two (U : ℝ → ℝ) (w : Fin 3 → ℝ) :
    spatialPartial 2 (scalingAnsatz U) w = 1 / w 0 := by
  rw [spatialPartial_def, show (fun τ : ℝ ↦ scalingAnsatz U (w + τ • Pi.single 2 (1 : ℝ))) =
    fun τ ↦ (w 2 + τ) / w 0 + U (scalingZeta w) * (w 0) ^ (-(2 / 3 : ℝ)) by
      funext τ; simp [scalingAnsatz, scalingZeta]]
  exact (HasDerivAt.add_const _ (((hasDerivAt_id (0 : ℝ)).const_add _).div_const _)
    |>.congr_deriv (by ring)).deriv

private lemma partial_scaling_one {U : ℝ → ℝ} {w : Fin 3 → ℝ} (hw : 0 < w 0)
    (hU : DifferentiableAt ℝ U (scalingZeta w)) :
    spatialPartial 1 (scalingAnsatz U) w = deriv U (scalingZeta w) / w 0 := by
  rw [spatialPartial_def, show (fun τ : ℝ ↦ scalingAnsatz U (w + τ • Pi.single 1 (1 : ℝ))) =
    fun τ ↦ w 2 / w 0 + U ((w 1 + τ) * (w 0) ^ (-(1 / 3 : ℝ))) * (w 0) ^ (-(2 / 3 : ℝ)) by
      funext τ; simp [scalingAnsatz, scalingZeta]]
  have hζ : HasDerivAt (fun τ ↦ (w 1 + τ) * (w 0) ^ (-(1 / 3 : ℝ))) ((w 0) ^ (-(1 / 3 : ℝ))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (w 1)).mul_const ((w 0) ^ (-(1 / 3 : ℝ)))
  have hU' : HasDerivAt U (deriv U (scalingZeta w)) ((w 1 + 0) * (w 0) ^ (-(1 / 3 : ℝ))) := by
    simpa [scalingZeta] using hU.hasDerivAt
  rw [((hasDerivAt_const (0 : ℝ) (w 2 / w 0)).fun_add ((comp_hd U
    (fun τ ↦ (w 1 + τ) * (w 0) ^ (-(1 / 3 : ℝ))) hU' hζ).mul_const _)).deriv,
    zero_add, mul_assoc, ← Real.rpow_add hw]; norm_num [Real.rpow_neg_one, div_eq_mul_inv]

private lemma partial_scaling_zero {U : ℝ → ℝ} {w : Fin 3 → ℝ} (hw : 0 < w 0)
    (hU : DifferentiableAt ℝ U (scalingZeta w)) :
    spatialPartial 0 (scalingAnsatz U) w = -w 2 / (w 0) ^ 2 - (1 / 3 : ℝ) * (w 0) ^ (-(5 / 3 : ℝ)) *
      (scalingZeta w * deriv U (scalingZeta w) + 2 * U (scalingZeta w)) := by
  rw [spatialPartial_def, show (fun τ : ℝ ↦ scalingAnsatz U (w + τ • Pi.single 0 (1 : ℝ))) =
    fun τ ↦ w 2 * (w 0 + τ)⁻¹ + U (w 1 * (w 0 + τ) ^ (-(1 / 3 : ℝ))) * (w 0 + τ) ^ (-(2 / 3 : ℝ)) by
      funext τ; simp [scalingAnsatz, scalingZeta, div_eq_mul_inv]]
  have ht : HasDerivAt (fun τ : ℝ ↦ w 0 + τ) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (w 0)
  have h1 := ((comp_hd Inv.inv (fun τ ↦ w 0 + τ) (hasDerivAt_inv (by simpa using hw.ne'))
    ht).const_mul (w 2)).congr_deriv (show w 2 * (-((w 0 + 0) ^ 2)⁻¹ * 1) = -w 2 / w 0 ^ 2 by ring)
  have hp1 : HasDerivAt (fun τ ↦ (w 0 + τ) ^ (-(1 / 3 : ℝ)))
      (-(1 / 3 : ℝ) * (w 0) ^ (-(4 / 3 : ℝ))) 0 := by
    convert ht.rpow_const (p := -(1 / 3 : ℝ)) (Or.inl (by simpa using hw.ne')) using 1; norm_num
  have hp2 : HasDerivAt (fun τ ↦ (w 0 + τ) ^ (-(2 / 3 : ℝ)))
      (-(2 / 3 : ℝ) * (w 0) ^ (-(5 / 3 : ℝ))) 0 := by
    convert ht.rpow_const (p := -(2 / 3 : ℝ)) (Or.inl (by simpa using hw.ne')) using 1; norm_num
  have hU' : HasDerivAt U (deriv U (scalingZeta w)) (w 1 * (w 0 + 0) ^ (-(1 / 3 : ℝ))) := by
    simpa [scalingZeta] using hU.hasDerivAt
  rw [(h1.fun_add ((comp_hd U (fun τ ↦ w 1 * (w 0 + τ) ^ (-(1 / 3 : ℝ))) hU'
    (hp1.const_mul (w 1))).fun_mul hp2)).deriv, add_zero, scalingZeta_def]
  have hpow : (w 0) ^ (-(4 / 3 : ℝ)) * (w 0) ^ (-(2 / 3 : ℝ)) =
      (w 0) ^ (-(1 / 3 : ℝ)) * (w 0) ^ (-(5 / 3 : ℝ)) := by
    rw [← Real.rpow_add hw, ← Real.rpow_add hw]; norm_num
  linear_combination -(1 / 3 : ℝ) * w 1 * deriv U (w 1 * (w 0) ^ (-(1 / 3 : ℝ))) * hpow

/-- Infinitesimal invariance of `u = scalingAnsatz U w` on `{w | 0 < w 0}` under `symX4`. -/
theorem invariant_symX4_scalingAnsatz (U : ℝ → ℝ) {w : Fin 3 → ℝ} (hw : 0 < w 0) :
    symX4.eta w (scalingAnsatz U w) -
      ∑ i : Fin 3, symX4.xi w (scalingAnsatz U w) i * spatialPartial i (scalingAnsatz U) w = 0 := by
  rw [Fin.sum_univ_three, symX4_def]; simp only [affineGen_eta, affineGen_xi_zero,
    affineGen_xi_one, affineGen_xi_two, partial_scaling_two]; field_simp [hw.ne']; ring

/-- Infinitesimal invariance of `u = scalingAnsatz U w` on `{w | 0 < w 0}` under `symX5`. -/
theorem invariant_symX5_scalingAnsatz {U : ℝ → ℝ} {w : Fin 3 → ℝ} (hw : 0 < w 0)
    (hU : DifferentiableAt ℝ U (scalingZeta w)) :
    symX5.eta w (scalingAnsatz U w) -
      ∑ i : Fin 3, symX5.xi w (scalingAnsatz U w) i * spatialPartial i (scalingAnsatz U) w = 0 := by
  rw [Fin.sum_univ_three, symX5_def]
  simp only [affineGen_eta, affineGen_xi_zero, affineGen_xi_one, affineGen_xi_two]
  rw [partial_scaling_zero hw hU, partial_scaling_one hw hU, partial_scaling_two, scalingAnsatz_def]
  have h53 : (w 0) ^ (-(5 / 3 : ℝ)) = (w 0) ^ (-(2 / 3 : ℝ)) / w 0 := by
    rw [div_eq_mul_inv (w 0 ^ (-(2 / 3 : ℝ))), ← Real.rpow_neg_one (w 0), ← Real.rpow_add hw]
    norm_num
  have h12 : scalingZeta w * (w 0) ^ (-(2 / 3 : ℝ)) * w 0 = w 1 := by
    rw [scalingZeta_def, mul_assoc (w 1), ← Real.rpow_add hw, show (-(1 / 3 : ℝ)) + -(2 / 3 : ℝ) =
      -1 by norm_num, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
  rw [h53]; field_simp [hw.ne']; linear_combination 3 * w 0 * deriv U (scalingZeta w) * h12

/-- Reduction of `qzkPde` under `scalingAnsatz U` to `ζ U'(ζ) - U(ζ) = 0` on `{w | 0 < w 0}`. -/
theorem qzkPde_scalingAnsatz {U : ℝ → ℝ} {w : Fin 3 → ℝ} (hw : 0 < w 0)
    (hU : DifferentiableAt ℝ U (scalingZeta w)) :
    qzkPde (jet3Ext (scalingAnsatz U) w) = (w 0) ^ (-(5 / 3 : ℝ)) * (-(1 / 3 : ℝ)) *
      (scalingZeta w * deriv U (scalingZeta w) - U (scalingZeta w)) := by
  have hz : spatialPartial 2 (scalingAnsatz U) = fun v ↦ 1 / v 0 := funext (partial_scaling_two U)
  have h22 : spatialPartial 2 (spatialPartial 2 (scalingAnsatz U)) = 0 := by
    funext v; rw [hz, spatialPartial_def]; simp
  have h12 : spatialPartial 1 (spatialPartial 2 (scalingAnsatz U)) = 0 := by
    funext v; rw [hz, spatialPartial_def]; simp
  rw [jet3Ext_def, qzkPde_apply, h22, h12, partial_scaling_zero hw hU, partial_scaling_two,
    spatialPartial_zero, spatialPartial_zero, scalingAnsatz_def]
  have hpow : (w 0) ^ (-(2 / 3 : ℝ)) / w 0 = (w 0) ^ (-(5 / 3 : ℝ)) := by
    rw [div_eq_mul_inv (w 0 ^ (-(2 / 3 : ℝ))), ← Real.rpow_neg_one (w 0), ← Real.rpow_add hw]
    norm_num
  have h0 : -w 2 / (w 0) ^ 2 + w 2 / w 0 * (1 / w 0) = 0 := by field_simp [hw.ne']; ring
  linear_combination h0 + U (scalingZeta w) * hpow

theorem qzkPde_scalingAnsatz_eq_zero_iff {U : ℝ → ℝ} {w : Fin 3 → ℝ} (hw : 0 < w 0)
    (hU : DifferentiableAt ℝ U (scalingZeta w)) :
    qzkPde (jet3Ext (scalingAnsatz U) w) = 0 ↔
      scalingZeta w * deriv U (scalingZeta w) - U (scalingZeta w) = 0 := by
  rw [qzkPde_scalingAnsatz hw hU, mul_eq_zero, mul_eq_zero]
  simp only [(Real.rpow_pos_of_pos hw _).ne', show (-(1 / 3 : ℝ)) ≠ 0 by norm_num, false_or]

private lemma scalingOde_Ioi {V : ℝ → ℝ} (hV : Differentiable ℝ V) (h0 : V 0 = 0)
    (hode : ∀ x > 0, x * deriv V x - V x = 0) {ζ : ℝ} (hζ : 0 < ζ) : V ζ = deriv V 0 * ζ := by
  have hq (x : ℝ) (hx : 0 < x) : V x / x = V ζ / ζ :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z (hz : 0 < z) ↦ (hV z).differentiableWithinAt.div differentiableWithinAt_id hz.ne')
      (fun z (hz : 0 < z) ↦ by
        rw [((hV z).hasDerivAt.div (hasDerivAt_id z) hz.ne').deriv]; simp [mul_comm, hode z hz])
      hx hζ
  have hsl := (hasDerivAt_iff_tendsto_slope.mp (hV 0).hasDerivAt).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ hx ↦ hx.ne'))
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), slope V 0 x = V ζ / ζ :=
    eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
      rw [slope_def_field, h0, sub_zero, sub_zero, hq x hx]
  exact (div_eq_iff hζ.ne').mp
    (tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hsl)

/-- Global differentiable solutions of `ζ U'(ζ) - U(ζ) = 0` are exactly `U(ζ) = c ζ`. -/
theorem scalingOde_eq_mul_iff {U : ℝ → ℝ} (hU : Differentiable ℝ U) :
    (∀ ζ : ℝ, ζ * deriv U ζ - U ζ = 0) ↔ ∃ c : ℝ, ∀ ζ : ℝ, U ζ = c * ζ := by
  refine ⟨fun hode ↦ ⟨deriv U 0, fun ζ ↦ ?_⟩, fun ⟨c, hc⟩ ζ ↦ ?_⟩
  · have h0 : U 0 = 0 := by simpa using hode 0
    rcases lt_trichotomy ζ 0 with hlt | rfl | hgt
    · let W (x : ℝ) : ℝ := U (-x)
      have hdW (x : ℝ) : HasDerivAt W (-deriv U (-x)) x :=
        (comp_hd U Neg.neg (hU (-x)).hasDerivAt (hasDerivAt_neg x)).congr_deriv (by ring)
      have hW := scalingOde_Ioi (fun x ↦ (hdW x).differentiableAt) (by simp [W, h0])
        (fun x _ ↦ by rw [(hdW x).deriv]; dsimp only [W]; linear_combination hode (-x))
        (neg_pos.mpr hlt)
      rw [(hdW 0).deriv, neg_zero] at hW; dsimp only [W] at hW; rw [neg_neg] at hW; linarith
    · simp [h0]
    · exact scalingOde_Ioi hU h0 (fun x _ ↦ hode x) hgt
  · have hd : HasDerivAt U c ζ := by rw [funext hc]; simpa using (hasDerivAt_id ζ).const_mul c
    rw [hd.deriv, hc ζ]; ring

/-- Choosing `c = 1` (`U = id`) in `scalingAnsatz` recovers `qzkRationalSol` on `{w | 0 < w 0}`. -/
theorem scalingAnsatz_id_eq_qzkRationalSol {w : Fin 3 → ℝ} (hw : 0 < w 0) :
    scalingAnsatz id w = qzkRationalSol w := by
  rw [scalingAnsatz_def, scalingZeta_def, qzkRationalSol_def, id_eq, mul_assoc, ← Real.rpow_add hw]
  norm_num [Real.rpow_neg_one]; ring

/-- `qzkRationalSol` is a classical `C³` solution of `qzkPde` on `{w | w 0 ≠ 0}`. -/
theorem isClassicalQzkSolOn_qzkRationalSol :
    IsClassicalQzkSolOn {w : Fin 3 → ℝ | w 0 ≠ 0} qzkRationalSol := by
  rw [isClassicalQzkSolOn_def]
  have hp (i : Fin 3) : ContDiff ℝ 3 (fun w : Fin 3 → ℝ ↦ w i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  refine ⟨((hp 2).add (hp 1)).contDiffOn.div (hp 0).contDiffOn fun _ hw ↦ hw, fun w hw ↦ ?_⟩
  have hz : spatialPartial 2 qzkRationalSol = fun v ↦ 1 / v 0 := funext fun v ↦ by
    rw [spatialPartial_def, show (fun τ : ℝ ↦ qzkRationalSol (v + τ • Pi.single 2 (1 : ℝ))) =
      fun τ ↦ (v 2 + τ + v 1) / v 0 by funext τ; simp [qzkRationalSol]]
    exact ((((hasDerivAt_id (0 : ℝ)).const_add (v 2)).add_const (v 1)).div_const (v 0)).deriv
  have ht : spatialPartial 0 qzkRationalSol w = -(w 2 + w 1) / (w 0) ^ 2 := by
    rw [spatialPartial_def, show (fun τ : ℝ ↦ qzkRationalSol (w + τ • Pi.single 0 (1 : ℝ))) =
      fun τ ↦ (w 2 + w 1) * (w 0 + τ)⁻¹ by funext τ; simp [qzkRationalSol, div_eq_mul_inv]]
    have h0 : HasDerivAt (fun τ : ℝ ↦ w 0 + τ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (w 0)
    rw [((comp_hd Inv.inv (fun τ ↦ w 0 + τ)
      (hasDerivAt_inv (by simpa using hw)) h0).const_mul (w 2 + w 1)).deriv]; ring
  have h22 : spatialPartial 2 (spatialPartial 2 qzkRationalSol) = 0 := by
    funext v; rw [hz, spatialPartial_def]; simp
  have h12 : spatialPartial 1 (spatialPartial 2 qzkRationalSol) = 0 := by
    funext v; rw [hz, spatialPartial_def]; simp
  rw [jet3Ext_def, qzkPde_apply, h22, h12, ht, hz, spatialPartial_zero, spatialPartial_zero,
    qzkRationalSol_def]; field_simp [hw]; ring

/-! ### 2. Sections 3.1.2 & 6: `{X₁ + β X₂, X₁ + γ X₃}` Travelling-Wave Reduction -/

/-- Repaired joint invariant `y = z - γ t + (γ / β) x` of `{X₁ + β X₂, X₁ + γ X₃}` (`β ≠ 0`). -/
noncomputable def travWaveCoord (β γ : ℝ) (w : Fin 3 → ℝ) : ℝ := w 2 - γ * w 0 + (γ / β) * w 1
theorem travWaveCoord_def (β γ : ℝ) (w : Fin 3 → ℝ) :
    travWaveCoord β γ w = w 2 - γ * w 0 + (γ / β) * w 1 := by rfl

/-- Verbatim source-printed coordinate `y = β z - γ t + γ x`. -/
def travWaveCoordPrinted (β γ : ℝ) (w : Fin 3 → ℝ) : ℝ := β * w 2 - γ * w 0 + γ * w 1
theorem travWaveCoordPrinted_def (β γ : ℝ) (w : Fin 3 → ℝ) :
    travWaveCoordPrinted β γ w = β * w 2 - γ * w 0 + γ * w 1 := by rfl

/-- Travelling-wave ansatz `u(t, x, z) = U(z - γ t + (γ / β) x)`. -/
noncomputable def travWaveAnsatz (β γ : ℝ) (U : ℝ → ℝ) (w : Fin 3 → ℝ) : ℝ :=
  U (travWaveCoord β γ w)
theorem travWaveAnsatz_def (β γ : ℝ) (U : ℝ → ℝ) (w : Fin 3 → ℝ) :
    travWaveAnsatz β γ U w = U (travWaveCoord β γ w) := by rfl

private lemma contDiff_travWaveCoord (β γ : ℝ) : ContDiff ℝ 3 (travWaveCoord β γ) := by
  have hp (i : Fin 3) : ContDiff ℝ 3 (fun w : Fin 3 → ℝ ↦ w i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  exact ((hp 2).sub (contDiff_const.mul (hp 0))).add (contDiff_const.mul (hp 1))

private lemma actionBase_linear3 (X : ScalarPdeVectorField 3) (a₀ a₁ a₂ : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) :
    X.actionBase (fun q : (Fin 3 → ℝ) × ℝ ↦ a₀ * q.1 0 + a₁ * q.1 1 + a₂ * q.1 2) w u =
      a₀ * X.xi w u 0 + a₁ * X.xi w u 1 + a₂ * X.xi w u 2 := by
  let P (i : Fin 3) : (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.proj
    (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)
  let L : (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ := a₀ • P 0 + a₁ • P 1 + a₂ • P 2
  rw [ScalarPdeVectorField.actionBase_def, show (fun q : (Fin 3 → ℝ) × ℝ ↦
    a₀ * q.1 0 + a₁ * q.1 1 + a₂ * q.1 2) = L by funext q; simp [L, P], L.hasFDerivAt.fderiv]
  simp [L, P]

/-- `travWaveCoord β γ` is annihilated by `X₁ + β X₂` for `β ≠ 0`. -/
theorem actionBase_travWaveCoord_X1_add_beta_X2 {β : ℝ} (hβ : β ≠ 0) (γ : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) :
    (symX1 + β • symX2).actionBase (fun q ↦ travWaveCoord β γ q.1) w u = 0 := by
  rw [show (fun q : (Fin 3 → ℝ) × ℝ ↦ travWaveCoord β γ q.1) =
    fun q ↦ (-γ) * q.1 0 + (γ / β) * q.1 1 + 1 * q.1 2 by funext q; simp [travWaveCoord]; ring,
    actionBase_linear3, symX1_def, symX2_def]
  simp [ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi]; field_simp [hβ]; ring

/-- `travWaveCoord β γ` is annihilated by `X₁ + γ X₃`. -/
theorem actionBase_travWaveCoord_X1_add_gamma_X3 (β γ : ℝ) (w : Fin 3 → ℝ) (u : ℝ) :
    (symX1 + γ • symX3).actionBase (fun q ↦ travWaveCoord β γ q.1) w u = 0 := by
  rw [show (fun q : (Fin 3 → ℝ) × ℝ ↦ travWaveCoord β γ q.1) =
    fun q ↦ (-γ) * q.1 0 + (γ / β) * q.1 1 + 1 * q.1 2 by funext q; simp [travWaveCoord]; ring,
    actionBase_linear3, symX1_def, symX3_def]
  simp [ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi]

/-- Action of `X₁ + γ X₃` on the source-printed coordinate `β z - γ t + γ x` equals `γ (β - 1)`. -/
theorem actionBase_travWaveCoordPrinted_X1_add_gamma_X3 (β γ : ℝ) (w : Fin 3 → ℝ) (u : ℝ) :
    (symX1 + γ • symX3).actionBase (fun q ↦ travWaveCoordPrinted β γ q.1) w u = γ * (β - 1) := by
  rw [show (fun q : (Fin 3 → ℝ) × ℝ ↦ travWaveCoordPrinted β γ q.1) =
    fun q ↦ (-γ) * q.1 0 + γ * q.1 1 + β * q.1 2 by funext q; simp [travWaveCoordPrinted]; ring,
    actionBase_linear3, symX1_def, symX3_def]
  simp [ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi]; ring

/-- Counterexample showing `travWaveCoordPrinted β γ` is not invariant when `β ≠ 1` and `γ ≠ 0`. -/
theorem not_invariant_travWaveCoordPrinted {β γ : ℝ} (hβ1 : β ≠ 1) (hγ : γ ≠ 0) :
    (symX1 + γ • symX3).actionBase (fun q ↦ travWaveCoordPrinted β γ q.1) 0 0 ≠ 0 := by
  rw [actionBase_travWaveCoordPrinted_X1_add_gamma_X3]; exact mul_ne_zero hγ (sub_ne_zero.mpr hβ1)

private lemma spatialPartial_comp_linear3 (a₀ a₁ a₂ : ℝ) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (i : Fin 3) : spatialPartial i (fun v : Fin 3 → ℝ ↦ g (a₀ * v 0 + a₁ * v 1 + a₂ * v 2)) =
      fun v ↦ ![a₀, a₁, a₂] i * deriv g (a₀ * v 0 + a₁ * v 1 + a₂ * v 2) := by
  funext v; rw [spatialPartial_def]
  let e : Fin 3 → ℝ := Pi.single i 1; let c : ℝ := a₀ * v 0 + a₁ * v 1 + a₂ * v 2
  let φ : ℝ → ℝ := fun τ ↦ a₀ * (v + τ • e) 0 + a₁ * (v + τ • e) 1 + a₂ * (v + τ • e) 2
  have hlin : HasDerivAt φ (![a₀, a₁, a₂] i) 0 := by
    rw [show φ = fun τ ↦ c + (![a₀, a₁, a₂] i) * τ by
      funext τ; fin_cases i <;> (simp [φ, e, c]; ring)]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (![a₀, a₁, a₂] i)).const_add c
  have hg' : HasDerivAt g (deriv g c) (φ 0) := by simpa [φ, c] using (hg c).hasDerivAt
  simpa [φ, e, c, mul_comm] using (comp_hd g φ hg' hlin).deriv

private lemma genQzkPde_comp_linear3 (f : ℝ → ℝ) (a₀ a₁ a₂ : ℝ) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (w : Fin 3 → ℝ) :
    let y := a₀ * w 0 + a₁ * w 1 + a₂ * w 2
    genQzkPde f (jet3Ext (fun v : Fin 3 → ℝ ↦ U (a₀ * v 0 + a₁ * v 1 + a₂ * v 2)) w) =
      a₂ * (a₂ ^ 2 + a₁ ^ 2) * iteratedDeriv 3 U y + (a₀ + a₂ * f (U y)) * deriv U y := by
  have hc2 := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) U from hU)).2.2
  have hc1 := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) (deriv U) from hc2)).2.2
  have h1 := spatialPartial_comp_linear3 a₀ a₁ a₂ (hU.differentiable (by norm_num))
  have h2 := spatialPartial_comp_linear3 a₀ a₁ a₂ (hc2.differentiable (by norm_num))
  have h3 := spatialPartial_comp_linear3 a₀ a₁ a₂ (hc1.differentiable (by norm_num))
  have hsmul (i : Fin 3) (c : ℝ) (u : (Fin 3 → ℝ) → ℝ) :
      spatialPartial i (fun v ↦ c * u v) = fun v ↦ c * spatialPartial i u v :=
    funext (spatialPartial_smul i c u)
  have hiter3 : deriv (deriv (deriv U)) = iteratedDeriv 3 U := by simp [iteratedDeriv_succ]
  rw [jet3Ext_def, genQzkPde_apply]; simp only [h1, hsmul, h2, h3, hiter3]; simp; ring

/-- Third-order ODE reduction of `genQzkPde f` along `travWaveAnsatz β γ U` (`β ≠ 0`). -/
theorem genQzkPde_travWaveAnsatz (f : ℝ → ℝ) {β : ℝ} (hβ : β ≠ 0) (γ : ℝ) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (w : Fin 3 → ℝ) :
    genQzkPde f (jet3Ext (travWaveAnsatz β γ U) w) =
      ((β ^ 2 + γ ^ 2) / β ^ 2) * iteratedDeriv 3 U (travWaveCoord β γ w) -
        (γ - f (U (travWaveCoord β γ w))) * deriv U (travWaveCoord β γ w) := by
  rw [show travWaveAnsatz β γ U = fun v : Fin 3 → ℝ ↦ U ((-γ) * v 0 + (γ / β) * v 1 + 1 * v 2) by
      funext v; rw [travWaveAnsatz_def, travWaveCoord_def]; congr 1; ring,
    genQzkPde_comp_linear3 f (-γ) (γ / β) 1 hU w,
    show (-γ) * w 0 + (γ / β) * w 1 + 1 * w 2 = travWaveCoord β γ w by rw [travWaveCoord_def]; ring]
  field_simp [hβ]; ring

/-- Specialization of `genQzkPde_travWaveAnsatz` to `qzkPde` (`f = id`). -/
theorem qzkPde_travWaveAnsatz {β : ℝ} (hβ : β ≠ 0) (γ : ℝ) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (w : Fin 3 → ℝ) :
    qzkPde (jet3Ext (travWaveAnsatz β γ U) w) =
      ((β ^ 2 + γ ^ 2) / β ^ 2) * iteratedDeriv 3 U (travWaveCoord β γ w) -
        (γ - U (travWaveCoord β γ w)) * deriv U (travWaveCoord β γ w) := by
  rw [← genQzkPde_id, genQzkPde_travWaveAnsatz id hβ γ hU w]; rfl

/-- Counterexample showing `U(travWaveCoordPrinted 2 1 w)` fails the reduced third-order ODE. -/
theorem travWaveCoordPrinted_fails_genQzkPde_reduction :
    (∀ y : ℝ, ((2 ^ 2 + 1 ^ 2) / 2 ^ 2) * iteratedDeriv 3 id y - (1 - (1 : ℝ)) * deriv id y = 0) ∧
      ∀ w : Fin 3 → ℝ,
        genQzkPde (fun _ ↦ 1) (jet3Ext (fun v ↦ id (travWaveCoordPrinted 2 1 v)) w) = 1 := by
  refine ⟨fun y ↦ by simp [iteratedDeriv_succ], fun w ↦ ?_⟩
  rw [show (fun v : Fin 3 → ℝ ↦ id (travWaveCoordPrinted 2 1 v)) =
    fun v ↦ id ((-1) * v 0 + 1 * v 1 + 2 * v 2) by funext v; simp [travWaveCoordPrinted]; ring,
    genQzkPde_comp_linear3 (fun _ ↦ 1) (-1) 1 2 contDiff_id w]; simp [iteratedDeriv_succ]; norm_num

/-- Derivative identity linking the repaired second-order ODE to the third-order reduction. -/
theorem hasDerivAt_travWaveSecondOrder {f F U : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0) (γ U₁ : ℝ)
    (hF : ∀ u, HasDerivAt F (f u) u) (hU : ContDiff ℝ 3 U) (y : ℝ) :
    HasDerivAt (fun s ↦ (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U s - β ^ 2 * (γ * U s - F (U s)) - U₁)
      (β ^ 2 * (((β ^ 2 + γ ^ 2) / β ^ 2) * iteratedDeriv 3 U y -
        (γ - f (U y)) * deriv U y)) y := by
  have hd0 : HasDerivAt U (deriv U y) y := (hU.differentiable (by norm_num) y).hasDerivAt
  have hc1 := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) U from hU)).2.2
  have hc2 : ContDiff ℝ 1 (iteratedDeriv 2 U) := by
    simpa [iteratedDeriv_succ] using
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) (deriv U) from hc1)).2.2
  have hd2 : HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U y) y := by
    simpa [iteratedDeriv_succ] using (hc2.differentiable (by norm_num) y).hasDerivAt
  refine (((hd2.const_mul (β ^ 2 + γ ^ 2)).fun_sub
    (((hd0.const_mul γ).fun_sub (comp_hd F U (hF (U y)) hd0)).const_mul
      (β ^ 2))).sub_const U₁).congr_deriv ?_; field_simp [hβ]

/-- Equivalence between the third-order travelling-wave ODE and its repaired first integral. -/
theorem travWave_thirdOrder_iff_exists_secondOrder {f F U : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0) (γ : ℝ)
    (hF : ∀ u, HasDerivAt F (f u) u) (hU : ContDiff ℝ 3 U) :
    (∀ y : ℝ, ((β ^ 2 + γ ^ 2) / β ^ 2) * iteratedDeriv 3 U y - (γ - f (U y)) * deriv U y = 0) ↔
      ∃ U₁ : ℝ, ∀ y : ℝ,
        (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U y - β ^ 2 * (γ * U y - F (U y)) - U₁ = 0 := by
  refine ⟨fun hode ↦ ?_, fun ⟨U₁, h2⟩ y ↦ ?_⟩
  · let G (s : ℝ) : ℝ := (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U s - β ^ 2 * (γ * U s - F (U s))
    have hG (y : ℝ) : HasDerivAt G 0 y := by
      simpa [G, hode y] using hasDerivAt_travWaveSecondOrder hβ γ 0 hF hU y
    exact ⟨G 0, fun y ↦ sub_eq_zero.mpr <|
      is_const_of_deriv_eq_zero (fun s ↦ (hG s).differentiableAt) (fun s ↦ (hG s).deriv) y 0⟩
  · have h0 : HasDerivAt (fun s ↦ (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U s -
        β ^ 2 * (γ * U s - F (U s)) - U₁) 0 y := by
      rw [show _ = fun _ : ℝ ↦ (0 : ℝ) from funext h2]; exact hasDerivAt_const y 0
    exact (mul_eq_zero.mp ((hasDerivAt_travWaveSecondOrder hβ γ U₁ hF hU y).unique h0)).resolve_left
      (pow_ne_zero 2 hβ)

/-- Specialization of `travWave_thirdOrder_iff_exists_secondOrder` to `qzkPde` (`F(u) = u² / 2`). -/
theorem qzk_travWave_thirdOrder_iff_eq1 {β : ℝ} (hβ : β ≠ 0) (γ : ℝ) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) :
    (∀ y : ℝ, ((β ^ 2 + γ ^ 2) / β ^ 2) * iteratedDeriv 3 U y - (γ - U y) * deriv U y = 0) ↔
      ∃ U₁ : ℝ, ∀ y : ℝ, (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U y - γ * β ^ 2 * U y +
        (β ^ 2 / 2) * (U y) ^ 2 - U₁ = 0 := by
  have hF (u : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (id u) u := by
    convert (hasDerivAt_pow 2 u).div_const 2 using 1; norm_num
  have h := travWave_thirdOrder_iff_exists_secondOrder (f := id) hβ γ hF hU
  simp only [id_eq] at h; rw [h]; exact exists_congr fun _ ↦ forall_congr' fun _ ↦ by ring_nf

/-- Counterexample refuting the extra `* U(y)` factor in the printed general-`f` first integral. -/
theorem printed_eq04_refutation :
    (∀ y : ℝ, ((1 ^ 2 + 1 ^ 2) / 1 ^ 2) * iteratedDeriv 3 id y - (1 - (1 : ℝ)) * deriv id y = 0) ∧
    (¬ ∃ U₁ : ℝ, ∀ y : ℝ,
      (1 ^ 2 + 1 ^ 2) * iteratedDeriv 2 id y - 1 ^ 2 * (1 * id y - (id y + 1)) * id y - U₁ = 0) ∧
    deriv (fun y : ℝ ↦ (1 ^ 2 + 1 ^ 2) * iteratedDeriv 2 id y -
        1 ^ 2 * (1 * id y - (id y) ^ 2 / 2) * id y) 0 ≠
      ((1 ^ 2 + 1 ^ 2) / 1 ^ 2) * iteratedDeriv 3 id 0 - (1 - id 0) * deriv id 0 := by
  refine ⟨fun y ↦ by simp [iteratedDeriv_succ], ?_, ?_⟩
  · rintro ⟨U₁, h⟩; have h0 := h 0; have h1 := h 1; simp [iteratedDeriv_succ] at h0 h1; linarith
  · rw [show (fun y : ℝ ↦ (1 ^ 2 + 1 ^ 2) * iteratedDeriv 2 id y -
      1 ^ 2 * (1 * id y - (id y) ^ 2 / 2) * id y) = fun y ↦ -(y ^ 2) + y ^ 3 / 2 by
      funext y; simp [iteratedDeriv_succ]; ring]
    rw [((show HasDerivAt (fun y : ℝ ↦ -(y ^ 2) + y ^ 3 / 2) 0 0 by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).neg.fun_add
        ((hasDerivAt_pow 3 (0 : ℝ)).div_const 2))).deriv]; simp [iteratedDeriv_succ]

/-- Repaired Hamiltonian energy first integral with `- U₁ * u` for the qZK travelling-wave ODE. -/
noncomputable def qzkEnergy (β γ U₁ u v : ℝ) : ℝ :=
  ((β ^ 2 + γ ^ 2) / 2) * v ^ 2 - (γ * β ^ 2 / 2) * u ^ 2 + (β ^ 2 / 6) * u ^ 3 - U₁ * u
theorem qzkEnergy_def (β γ U₁ u v : ℝ) : qzkEnergy β γ U₁ u v =
    ((β ^ 2 + γ ^ 2) / 2) * v ^ 2 - (γ * β ^ 2 / 2) * u ^ 2 + (β ^ 2 / 6) * u ^ 3 - U₁ * u := by rfl

/-- Conservation of `qzkEnergy` along every `C²` solution of the qZK travelling-wave ODE. -/
theorem qzkEnergy_const_of_eq1 {β γ U₁ : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U)
    (heq : ∀ y : ℝ, (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U y - γ * β ^ 2 * U y +
      (β ^ 2 / 2) * (U y) ^ 2 - U₁ = 0) :
    ∃ U₀ : ℝ, ∀ y : ℝ, qzkEnergy β γ U₁ (U y) (deriv U y) = U₀ := by
  have hd0 (y : ℝ) : HasDerivAt U (deriv U y) y := (hU.differentiable (by norm_num) y).hasDerivAt
  have hc1 := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) U from hU)).2.2
  have hd1 (y : ℝ) : HasDerivAt (deriv U) (iteratedDeriv 2 U y) y := by
    simpa [iteratedDeriv_succ] using (hc1.differentiable (by norm_num) y).hasDerivAt
  have hzero (y : ℝ) : HasDerivAt (fun s ↦ qzkEnergy β γ U₁ (U s) (deriv U s)) 0 y :=
    ((((((hd1 y).fun_pow 2).const_mul ((β ^ 2 + γ ^ 2) / 2)).fun_sub
      (((hd0 y).fun_pow 2).const_mul (γ * β ^ 2 / 2))).fun_add
      (((hd0 y).fun_pow 3).const_mul (β ^ 2 / 6))).fun_sub ((hd0 y).const_mul U₁)).congr_deriv
      (by linear_combination deriv U y * heq y)
  exact ⟨qzkEnergy β γ U₁ (U 0) (deriv U 0), fun y ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hzero s).differentiableAt) (fun s ↦ (hzero s).deriv) y 0⟩

/-- Counterexample refuting the source-printed `- U₁ y` energy term on the equilibrium `U ≡ 2`. -/
theorem printed_qzkEnergy_refutation :
    (∀ y : ℝ, (1 ^ 2 + 0 ^ 2) * iteratedDeriv 2 (fun _ : ℝ ↦ (2 : ℝ)) y -
        0 * 1 ^ 2 * 2 + (1 ^ 2 / 2) * (2 : ℝ) ^ 2 - 2 = 0) ∧
    ¬ ∃ U₀ : ℝ, ∀ y : ℝ,
      ((1 ^ 2 + 0 ^ 2) / 2) * (deriv (fun _ : ℝ ↦ (2 : ℝ)) y) ^ 2 -
        (0 * 1 ^ 2 / 2) * (2 : ℝ) ^ 2 + (1 ^ 2 / 6) * (2 : ℝ) ^ 3 - 2 * y - U₀ = 0 := by
  refine ⟨fun y ↦ by simp [iteratedDeriv_succ]; norm_num, ?_⟩
  rintro ⟨U₀, h⟩; have h0 := h 0; have h1 := h 1; simp at h0 h1; linarith

/-! ### 3. Private Conservative Potential-Well Engine -/

private lemma contDiff_three_of_newton_ode {Q : ℝ → ℝ} (w w' : ℝ → ℝ) (hQ : ContDiff ℝ 1 Q)
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : ∀ t, HasDerivAt w' (Q (w t)) t) :
    ContDiff ℝ 3 w ∧ ∀ t, iteratedDeriv 2 w t = Q (w t) := by
  have hdw : deriv w = w' := funext fun t ↦ (hw t).deriv
  have hdw' : deriv w' = Q ∘ w := funext fun t ↦ (hw' t).deriv
  have hdiffw : Differentiable ℝ w := fun t ↦ (hw t).differentiableAt
  have hdiffw' : Differentiable ℝ w' := fun t ↦ (hw' t).differentiableAt
  have hw1 : ContDiff ℝ 1 w := contDiff_one_iff_deriv.mpr ⟨hdiffw, hdw ▸ hdiffw'.continuous⟩
  have hw'2 : ContDiff ℝ 2 w' := (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨hdiffw', fun h ↦ by simp at h, hdw' ▸ hQ.comp hw1⟩
  exact ⟨(contDiff_succ_iff_deriv (n := 2)).mpr ⟨hdiffw, fun h ↦ by simp at h, hdw ▸ hw'2⟩,
    fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, hdw, (hw' t).deriv]⟩

private lemma potential_well_setup {Q V : ℝ → ℝ} {x₀ q' ε : ℝ}
    (hV : ∀ x, HasDerivAt V (-2 * Q x) x) (hVx₀ : V x₀ = 0)
    (hQx₀ : Q x₀ = 0) (hQ' : HasDerivAt Q q' x₀) (hq' : q' < 0) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ (∀ x ∈ Ioo (x₀ - r) x₀, 0 < Q x) ∧ (∀ x ∈ Ioo x₀ (x₀ + r), Q x < 0) ∧
      StrictAntiOn V (Icc (x₀ - r) x₀) ∧ StrictMonoOn V (Icc x₀ (x₀ + r)) ∧
      (∀ x ∈ Icc (x₀ - r) (x₀ + r), 0 ≤ V x) ∧ 0 < min (V (x₀ - r)) (V (x₀ + r)) := by
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_order.mp (hasDerivAt_iff_tendsto_slope.mp hQ')).2 0 hq')) with ⟨ρ, hρ, hclose⟩
  let r : ℝ := min (ρ / 2) ε; have hr : 0 < r := lt_min (half_pos hρ) hε
  have hqneg (x : ℝ) (hne : x ≠ x₀) (hd : |x - x₀| < r) : Q x / (x - x₀) < 0 := by
    simpa [slope_def_field, hQx₀] using
      hclose (by rw [Real.dist_eq]; linarith [min_le_left (ρ / 2) ε]) hne
  have hQp (x : ℝ) (hx : x ∈ Ioo (x₀ - r) x₀) : 0 < Q x := by
    simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hx.2.ne)] using mul_pos_of_neg_of_neg
      (hqneg x hx.2.ne (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)) (sub_neg.mpr hx.2)
  have hQn (x : ℝ) (hx : x ∈ Ioo x₀ (x₀ + r)) : Q x < 0 := by
    simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hx.1.ne')] using mul_neg_of_neg_of_pos
      (hqneg x hx.1.ne' (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)) (sub_pos.mpr hx.1)
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV x).continuousAt
  have hanti : StrictAntiOn V (Icc (x₀ - r) x₀) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hVc.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hV x).deriv]; linarith [hQp x hx]
  have hmono : StrictMonoOn V (Icc x₀ (x₀ + r)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hVc.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hV x).deriv]; linarith [hQn x hx]
  refine ⟨r, hr, min_le_right _ _, hQp, hQn, hanti, hmono,
    fun x hx ↦ (le_total x x₀).elim
      (fun hle ↦ hVx₀ ▸ hanti.antitoneOn ⟨hx.1, hle⟩ ⟨by linarith, le_rfl⟩ hle)
      (fun hge ↦ hVx₀ ▸ hmono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hge, hx.2⟩ hge),
    lt_min (hVx₀ ▸ hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
      (hVx₀ ▸ hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))⟩

private lemma conservative_center_and_stable {Q V : ℝ → ℝ} {x₀ q' : ℝ}
    (hQ : Continuous Q) (hV : ∀ x, HasDerivAt V (-2 * Q x) x) (hVx₀ : V x₀ = 0)
    (hQx₀ : Q x₀ = 0) (hQ' : HasDerivAt Q q' x₀) (hq' : q' < 0) :
    IsPhaseCenter (0 : ℝ → ℝ) (fun z ↦ -Q (x₀ + z)) ∧
      IsLyapunovStable (fun p : ℝ × ℝ ↦ (p.2, Q p.1)) (x₀, 0) := by
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV x).continuousAt
  let H (p : ℝ × ℝ) : ℝ := p.2 ^ 2 + V p.1
  have hHc : Continuous H := (continuous_snd.pow 2).add (hVc.comp continuous_fst)
  refine ⟨fun ε hε ↦ ?_, ⟨Prod.ext rfl hQx₀, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨r, hr, hrε, hQp, hQn, hanti, hmono, hnn, hEmax⟩ :=
      potential_well_setup hV hVx₀ hQx₀ hQ' hq' hε
    let H₀ (p : ℝ × ℝ) : ℝ := H (x₀ + p.1, p.2)
    have hH₀c : Continuous H₀ :=
      hHc.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
    obtain ⟨ρ, hρ, hHsmall⟩ := Metric.continuousAt_iff.mp (hH₀c.continuousAt (x := (0, 0)))
      (min (min (V (x₀ - r)) (V (x₀ + r))) (ε ^ 2)) (lt_min hEmax (sq_pos_of_pos hε))
    refine ⟨min r ρ, lt_min hr hρ, fun y₀ v₀ hne hnorm ↦ ?_⟩
    have hy0_r : |y₀| < r :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnorm (min_le_left _ _))
    let x₁ := x₀ + y₀; let E := v₀ ^ 2 + V x₁
    have hx₁_Ioo : x₁ ∈ Ioo (x₀ - r) (x₀ + r) :=
      ⟨by linarith [(abs_lt.mp hy0_r).1], by linarith [(abs_lt.mp hy0_r).2]⟩
    have hE_lt : E < min (min (V (x₀ - r)) (V (x₀ + r))) (ε ^ 2) := by
      have hlt := hHsmall (by
        simp only [dist_eq_norm, Prod.mk_zero_zero, sub_zero]
        exact lt_of_lt_of_le hnorm (min_le_right r ρ))
      rw [show H₀ (0, 0) = 0 by simp [H₀, H, hVx₀], Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans_lt hlt
    have hE_pos : 0 < E := by
      by_cases hv : v₀ = 0
      · have hVx₁ : 0 < V x₁ := (lt_or_gt_of_ne (fun h ↦ hne (Prod.ext h hv))).elim
          (fun _ ↦ hVx₀ ▸ hanti ⟨hx₁_Ioo.1.le, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
          (fun _ ↦ hVx₀ ▸ hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, hx₁_Ioo.2.le⟩ (by linarith))
        dsimp only [E]; rw [hv]; linarith
      · dsimp only [E]; nlinarith [sq_pos_of_ne_zero hv, hnn x₁ (Ioo_subset_Icc_self hx₁_Ioo)]
    have hE_Em : E < min (V (x₀ - r)) (V (x₀ + r)) := lt_of_lt_of_le hE_lt (min_le_left _ _)
    rcases intermediate_value_Icc' (by linarith : x₀ - r ≤ x₀) hVc.continuousOn
        ⟨by linarith [hVx₀], (hE_Em.trans_le (min_le_left _ _)).le⟩ with ⟨uL, huL_Icc, huL_eq⟩
    rcases intermediate_value_Icc (by linarith : x₀ ≤ x₀ + r) hVc.continuousOn
        ⟨by linarith [hVx₀], (hE_Em.trans_le (min_le_right _ _)).le⟩ with ⟨uR, huR_Icc, huR_eq⟩
    have huL_Ioo : uL ∈ Ioo (x₀ - r) x₀ := ⟨lt_of_le_of_ne huL_Icc.1 fun h ↦ by
        linarith [h ▸ huL_eq, min_le_left (V (x₀ - r)) (V (x₀ + r))],
      lt_of_le_of_ne huL_Icc.2 fun h ↦ by linarith [h ▸ huL_eq, hVx₀]⟩
    have huR_Ioo : uR ∈ Ioo x₀ (x₀ + r) :=
      ⟨lt_of_le_of_ne huR_Icc.1 fun h ↦ by linarith [h ▸ huR_eq, hVx₀],
        lt_of_le_of_ne huR_Icc.2 fun h ↦ by
          linarith [h ▸ huR_eq, min_le_right (V (x₀ - r)) (V (x₀ + r))]⟩
    have huLR : uL < uR := huL_Ioo.2.trans huR_Ioo.1
    have hlt_w : ∀ x ∈ Ioo uL uR, V x < E := fun x hx ↦ (lt_trichotomy x x₀).elim
      (fun h1 ↦ huL_eq ▸ hanti huL_Icc ⟨huL_Icc.1.trans hx.1.le, h1.le⟩ hx.1)
      (·.elim (fun h2 ↦ h2 ▸ hVx₀ ▸ hE_pos)
        (fun h3 ↦ huR_eq ▸ hmono ⟨h3.le, hx.2.le.trans huR_Icc.2⟩ huR_Icc hx.2))
    have hint := intervalIntegrable_inv_sqrt_two_turning huLR hV hlt_w huL_eq huR_eq
      (hQp uL huL_Ioo) (hQn uR huR_Ioo)
    have hTh : 0 < quadratureTime V E uL uR := quadratureTime_pos huLR hVc hint hlt_w
    have hx₁_mem : x₁ ∈ Icc uL uR := ⟨by
      by_contra hlt; push Not at hlt
      have hgt := hanti ⟨hx₁_Ioo.1.le, (hlt.trans huL_Ioo.2).le⟩ huL_Icc hlt
      rw [huL_eq] at hgt; dsimp only [E] at hgt; nlinarith [sq_nonneg v₀], by
      by_contra hgt; push Not at hgt
      have hlt := hmono huR_Icc ⟨(huR_Ioo.1.trans hgt).le, hx₁_Ioo.2.le⟩ hgt
      rw [huR_eq] at hlt; dsimp only [E] at hlt; nlinarith [sq_nonneg v₀]⟩
    let τ₀ := quadratureTime V E uL x₁
    have hsm := strictMonoOn_quadratureTime huLR.le hVc hint hlt_w
    have hτ₀_Icc : τ₀ ∈ Icc 0 (quadratureTime V E uL uR) :=
      ⟨by simpa [τ₀] using hsm.monotoneOn ⟨le_rfl, huLR.le⟩ hx₁_mem hx₁_mem.1,
        hsm.monotoneOn hx₁_mem ⟨huLR.le, le_rfl⟩ hx₁_mem.2⟩
    have hwτ₀ : asymmPeriodicSol V E uL uR τ₀ = x₁ := by
      rw [asymmPeriodicSol_eq_inv_of_mem_Icc hTh hτ₀_Icc,
        quadratureInv_quadratureTime huLR.le hVc hint hlt_w hx₁_mem]
    have hw'τ₀_nn : 0 ≤ asymmPeriodicSolDeriv V E uL uR τ₀ := (eq_or_lt_of_le hτ₀_Icc.1).elim
      (fun h0 ↦ by rw [← h0, asymmPeriodicSolDeriv_zero huLR hVc hint hlt_w huL_eq huR_eq])
      (fun h0 ↦ (eq_or_lt_of_le hτ₀_Icc.2).elim
        (fun h1 ↦ by rw [h1, asymmPeriodicSolDeriv_half huLR hVc hint hlt_w huL_eq huR_eq])
        (fun h1 ↦ (asymmPeriodicSolDeriv_pos_of_mem_Ioo huLR hVc hint hlt_w ⟨h0, h1⟩).le))
    have hw'τ₀_sq : (asymmPeriodicSolDeriv V E uL uR τ₀) ^ 2 = v₀ ^ 2 := by
      have h := asymmPeriodicSol_energy huLR hVc hint hlt_w huL_eq huR_eq τ₀
      rw [hwτ₀] at h; dsimp only [E] at h; linarith
    let τ := if 0 ≤ v₀ then τ₀ else -τ₀
    have hwτ : asymmPeriodicSol V E uL uR τ = x₁ := by
      dsimp only [τ]; split_ifs with hv
      · exact hwτ₀
      · rw [asymmPeriodicSol_neg hTh, hwτ₀]
    have hw'τ : asymmPeriodicSolDeriv V E uL uR τ = v₀ := by
      dsimp only [τ]; split_ifs with hv
      · exact (sq_eq_sq₀ hw'τ₀_nn hv).mp hw'τ₀_sq
      · rw [asymmPeriodicSolDeriv_neg huLR hVc hint hlt_w huL_eq huR_eq]
        linarith [(sq_eq_sq₀ hw'τ₀_nn (show 0 ≤ -v₀ by linarith)).mp (by linarith)]
    let y (t : ℝ) := asymmPeriodicSol V E uL uR (t + τ) - x₀
    let y' (t : ℝ) := asymmPeriodicSolDeriv V E uL uR (t + τ)
    have hsol (t : ℝ) :
        HasDerivAt y (y' t) t ∧ HasDerivAt y' (Q (asymmPeriodicSol V E uL uR (t + τ))) t := by
      obtain ⟨hd1, hd2⟩ := asymmPeriodicSol_hasDerivAt huLR hV hlt_w huL_eq huR_eq
        (hQp uL huL_Ioo) (hQn uR huR_Ioo) hQ (t + τ)
      exact ⟨((comp_hd (asymmPeriodicSol V E uL uR) (fun s ↦ s + τ) hd1
          ((hasDerivAt_id t).add_const τ)).sub_const x₀).congr_deriv (mul_one _),
        (comp_hd (asymmPeriodicSolDeriv V E uL uR) (fun s ↦ s + τ) hd2
          ((hasDerivAt_id t).add_const τ)).congr_deriv (mul_one _)⟩
    refine ⟨y, 2 * quadratureTime V E uL uR, by linarith,
      ⟨y', fun t ↦ (hsol t).1, fun t ↦ by simpa [y] using (hsol t).2⟩, by simp [y, hwτ, x₁],
      by rw [(hsol 0).1.deriv]; simp [y', hw'τ], fun t ↦ ?_, fun T' hT' hper ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [y]; rw [add_right_comm]; exact congrArg (· - x₀) (asymmPeriodicSol_periodic hTh _)
    · have hper_w : Function.Periodic (asymmPeriodicSol V E uL uR) T' := fun s ↦ by
        have := hper (s - τ); dsimp only [y] at this
        rw [show s - τ + T' + τ = s + T' by ring, show s - τ + τ = s by ring] at this; linarith
      linarith [(asymmPeriodicSol_least_period huLR hVc hint hlt_w hT'.1 hper_w).1, hT'.2]
    · have hmem := asymmPeriodicSol_mem_Icc huLR hVc hint hlt_w (t + τ)
      have hVnn_t : 0 ≤ V (asymmPeriodicSol V E uL uR (t + τ)) :=
        hnn _ ⟨huL_Icc.1.trans hmem.1, hmem.2.trans huR_Icc.2⟩
      have hEn := asymmPeriodicSol_energy huLR hVc hint hlt_w huL_eq huR_eq (t + τ)
      have hdy_lt : |deriv y t| < ε := by
        rw [(hsol t).1.deriv, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hε.le,
          Real.sqrt_lt_sqrt_iff (sq_nonneg _)]
        dsimp only [y']; linarith [lt_of_lt_of_le hE_lt (min_le_right _ _)]
      change max |y t| |deriv y t| < ε
      exact max_lt (abs_lt.mpr ⟨by dsimp only [y]; linarith [hmem.1, huL_Ioo.1, hrε],
        by dsimp only [y]; linarith [hmem.2, huR_Ioo.2, hrε]⟩) hdy_lt
  · obtain ⟨r, hr, hrε, -, -, -, -, hnn, hEmax⟩ := potential_well_setup hV hVx₀ hQx₀ hQ' hq' hε
    obtain ⟨ρ, hρ, hHsmall⟩ := Metric.continuousAt_iff.mp (hHc.continuousAt (x := (x₀, 0)))
      (min (min (V (x₀ - r)) (V (x₀ + r))) (ε ^ 2)) (lt_min hEmax (sq_pos_of_pos hε))
    refine ⟨min r ρ, lt_min hr hρ, fun T _ x hx hinit t ht ↦ ?_⟩
    have hH_const (s : ℝ) (hs : s ∈ Icc 0 T) : H (x s) = H (x 0) :=
      (eq_or_lt_of_le hs.1).elim (fun h0 ↦ h0 ▸ rfl) fun hspos ↦ by
        have hds : ∀ τ ∈ Ioo 0 s, HasDerivAt (fun u ↦ H (x u)) 0 τ := fun τ hτ ↦ by
          have hxτ := hx.hasDerivAt ⟨hτ.1, hτ.2.trans_le hs.2⟩
          have h1 : HasDerivAt (fun u ↦ (x u).1) (x τ).2 τ :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hxτ
          have h2 : HasDerivAt (fun u ↦ (x u).2) (Q (x τ).1) τ :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hxτ
          exact ((h2.fun_pow 2).fun_add
            (comp_hd V (fun u ↦ (x u).1) (hV (x τ).1) h1)).congr_deriv (by ring)
        rcases exists_hasDerivAt_eq_slope (fun τ ↦ H (x τ)) (fun _ ↦ 0) hspos
          (hHc.continuousOn.comp (hx.continuousOn.mono (Icc_subset_Icc_right hs.2))
            (fun _ _ ↦ mem_univ _)) hds with ⟨_, _, hξ⟩
        linarith [(div_eq_iff (sub_ne_zero.mpr hspos.ne')).mp hξ.symm]
    have hHinit : H (x 0) < min (min (V (x₀ - r)) (V (x₀ + r))) (ε ^ 2) := by
      have hlt := hHsmall (by rw [dist_eq_norm]; exact lt_of_lt_of_le hinit (min_le_right r ρ))
      rw [show H (x₀, 0) = 0 by simp [H, hVx₀], Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans_lt hlt
    have h1_lt : |(x t).1 - x₀| < r := by
      by_contra hge; push Not at hge
      have h0_lt : |(x 0).1 - x₀| < r :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hinit (min_le_left r ρ))
      have hc : ContinuousOn (fun s ↦ |(x s).1 - x₀|) (Icc 0 t) :=
        ((continuous_fst.comp_continuousOn (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))).sub
          continuousOn_const).abs
      rcases intermediate_value_Icc ht.1 hc ⟨h0_lt.le, hge⟩ with ⟨s, hs, hseq⟩
      have hVs : min (V (x₀ - r)) (V (x₀ + r)) ≤ V (x s).1 := (eq_or_eq_neg_of_abs_eq hseq).elim
        (fun hp ↦ by rw [show (x s).1 = x₀ + r by linarith]; exact min_le_right _ _)
        (fun hn ↦ by rw [show (x s).1 = x₀ - r by linarith]; exact min_le_left _ _)
      have hHs := hH_const s ⟨hs.1, hs.2.trans ht.2⟩
      dsimp only [H] at hHs; nlinarith [sq_nonneg (x s).2, lt_of_lt_of_le hHinit (min_le_left _ _)]
    have hVnn : 0 ≤ V (x t).1 := hnn (x t).1
      ⟨by linarith [(abs_lt.mp h1_lt).1], by linarith [(abs_lt.mp h1_lt).2]⟩
    have hHt := hH_const t ht; dsimp only [H] at hHt
    have h2_lt : |(x t).2| < ε := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hε.le, Real.sqrt_lt_sqrt_iff (sq_nonneg _)]
      linarith [lt_of_lt_of_le hHinit (min_le_right _ _)]
    change max |(x t).1 - x₀| |(x t).2 - 0| < ε; rw [sub_zero]
    exact max_lt (h1_lt.trans_le hrε) h2_lt

/-! ### 4. Stationary Points, Saddle vs. Phase Center, and Periodic Waves -/

/-- Planar vector field of the qZK travelling-wave ODE normalized by `β² + γ²`. -/
noncomputable def qzkWaveField (β γ U₁ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, (γ * β ^ 2 * p.1 - (β ^ 2 / 2) * p.1 ^ 2 + U₁) / (β ^ 2 + γ ^ 2))
theorem qzkWaveField_def (β γ U₁ : ℝ) (p : ℝ × ℝ) : qzkWaveField β γ U₁ p =
    (p.2, (γ * β ^ 2 * p.1 - (β ^ 2 / 2) * p.1 ^ 2 + U₁) / (β ^ 2 + γ ^ 2)) := by rfl

/-- Unscaled planar right-hand side `(V, γ β² U - (β² / 2) U² + U₁)` sharing the same equilibria. -/
noncomputable def qzkWaveFieldUnscaled (β γ U₁ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, γ * β ^ 2 * p.1 - (β ^ 2 / 2) * p.1 ^ 2 + U₁)
theorem qzkWaveFieldUnscaled_def (β γ U₁ : ℝ) (p : ℝ × ℝ) : qzkWaveFieldUnscaled β γ U₁ p =
    (p.2, γ * β ^ 2 * p.1 - (β ^ 2 / 2) * p.1 ^ 2 + U₁) := by rfl

/-- Planar vector field of the repaired general-`f` travelling-wave ODE. -/
noncomputable def genQzkWaveField (β γ U₁ : ℝ) (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, (γ * β ^ 2 * p.1 - β ^ 2 * F p.1 + U₁) / (β ^ 2 + γ ^ 2))
theorem genQzkWaveField_def (β γ U₁ : ℝ) (F : ℝ → ℝ) (p : ℝ × ℝ) : genQzkWaveField β γ U₁ F p =
    (p.2, (γ * β ^ 2 * p.1 - β ^ 2 * F p.1 + U₁) / (β ^ 2 + γ ^ 2)) := by rfl

/-- Repaired upper equilibrium `U_+ = γ + √(γ² + 2 U₁ / β²)`. -/
noncomputable def qzkEqPlus (β γ U₁ : ℝ) : ℝ := γ + Real.sqrt (γ ^ 2 + 2 * U₁ / β ^ 2)
theorem qzkEqPlus_def (β γ U₁ : ℝ) :
    qzkEqPlus β γ U₁ = γ + Real.sqrt (γ ^ 2 + 2 * U₁ / β ^ 2) := by rfl

/-- Repaired lower equilibrium `U_- = γ - √(γ² + 2 U₁ / β²)`. -/
noncomputable def qzkEqMinus (β γ U₁ : ℝ) : ℝ := γ - Real.sqrt (γ ^ 2 + 2 * U₁ / β ^ 2)
theorem qzkEqMinus_def (β γ U₁ : ℝ) :
    qzkEqMinus β γ U₁ = γ - Real.sqrt (γ ^ 2 + 2 * U₁ / β ^ 2) := by rfl

/-- Jacobian matrix of `qzkWaveField β γ U₁` at `(u, v)`. -/
noncomputable def qzkWaveJac (β γ u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 1
    | 1, 0 => (γ * β ^ 2 - β ^ 2 * u) / (β ^ 2 + γ ^ 2) | 1, 1 => 0
theorem qzkWaveJac_def (β γ u : ℝ) : qzkWaveJac β γ u =
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1
      | 1, 0 => (γ * β ^ 2 - β ^ 2 * u) / (β ^ 2 + γ ^ 2) | 1, 1 => 0 := by rfl

private lemma den_pos {β : ℝ} (hβ : β ≠ 0) (γ : ℝ) : 0 < β ^ 2 + γ ^ 2 := by
  nlinarith [sq_pos_of_ne_zero hβ, sq_nonneg γ]

theorem qzkWaveField_eq_zero_iff {β : ℝ} (hβ : β ≠ 0) (γ U₁ : ℝ) (p : ℝ × ℝ) :
    qzkWaveField β γ U₁ p = 0 ↔ p.2 = 0 ∧ γ * β ^ 2 * p.1 - (β ^ 2 / 2) * p.1 ^ 2 + U₁ = 0 := by
  simp [qzkWaveField, Prod.ext_iff, div_eq_zero_iff, (den_pos hβ γ).ne']

theorem qzkWaveFieldUnscaled_eq_zero_iff {β : ℝ} (hβ : β ≠ 0) (γ U₁ : ℝ) (p : ℝ × ℝ) :
    qzkWaveFieldUnscaled β γ U₁ p = 0 ↔ qzkWaveField β γ U₁ p = 0 := by
  rw [qzkWaveField_eq_zero_iff hβ]; simp [qzkWaveFieldUnscaled, Prod.ext_iff]

/-- First-order planar system equivalence (`\label{eq1}` ↔ normalized `\label{eq2}`): for `β ≠ 0`,
`U` satisfies `(β² + γ²) U''(y) - γ β² U(y) + (β² / 2) U(y)² - U₁ = 0` at `y` iff
`(deriv U y, deriv (deriv U) y) = qzkWaveField β γ U₁ (U y, deriv U y)`. -/
theorem qzkEq1_iff_qzkWaveField {β : ℝ} (hβ : β ≠ 0) (γ U₁ : ℝ) (U : ℝ → ℝ) (y : ℝ) :
    (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U y - γ * β ^ 2 * U y + (β ^ 2 / 2) * (U y) ^ 2 - U₁ = 0 ↔
      (deriv U y, deriv (deriv U) y) = qzkWaveField β γ U₁ (U y, deriv U y) := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, qzkWaveField_def, Prod.mk.injEq, true_and,
    eq_div_iff (den_pos hβ γ).ne']
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- First-order planar system equivalence (repaired `\label{eq.04}` ↔ normalized `\label{eq.05}`):
for `β ≠ 0`, `U` satisfies `(β² + γ²) U''(y) - β² (γ U(y) - F(U(y))) - U₁ = 0` at `y` iff
`(deriv U y, deriv (deriv U) y) = genQzkWaveField β γ U₁ F (U y, deriv U y)`. -/
theorem genQzkEq04_iff_genQzkWaveField {β : ℝ} (hβ : β ≠ 0) (γ U₁ : ℝ) (F U : ℝ → ℝ) (y : ℝ) :
    (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U y - β ^ 2 * (γ * U y - F (U y)) - U₁ = 0 ↔
      (deriv U y, deriv (deriv U) y) = genQzkWaveField β γ U₁ F (U y, deriv U y) := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, genQzkWaveField_def, Prod.mk.injEq, true_and,
    eq_div_iff (den_pos hβ γ).ne']
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Real equilibria of `qzkWaveField β γ U₁` (`β ≠ 0`) exist iff `0 ≤ γ² + 2 U₁ / β²`. -/
theorem exists_qzkWaveField_eq_zero_iff {β : ℝ} (hβ : β ≠ 0) (γ U₁ : ℝ) :
    (∃ p : ℝ × ℝ, qzkWaveField β γ U₁ p = 0) ↔ 0 ≤ γ ^ 2 + 2 * U₁ / β ^ 2 := by
  have hquad (u : ℝ) : γ * β ^ 2 * u - (β ^ 2 / 2) * u ^ 2 + U₁ =
      -(β ^ 2 / 2) * ((u - γ) ^ 2 - (γ ^ 2 + 2 * U₁ / β ^ 2)) := by field_simp [hβ]; ring
  have hneg : -(β ^ 2 / 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hdisc ↦ ⟨(qzkEqPlus β γ U₁, 0), ?_⟩⟩
  · rw [qzkWaveField_eq_zero_iff hβ, hquad] at hp
    linarith [(mul_eq_zero.mp hp.2).resolve_left hneg, sq_nonneg (p.1 - γ)]
  · rw [qzkWaveField_eq_zero_iff hβ, hquad, qzkEqPlus_def, add_sub_cancel_left,
      Real.sq_sqrt hdisc, sub_self, mul_zero]; exact ⟨rfl, rfl⟩

/-- Stationary points of `qzkWaveField β γ U₁` are `(qzkEqPlus, 0)` and `(qzkEqMinus, 0)`. -/
theorem qzkWaveField_eq_zero_iff_roots {β : ℝ} (hβ : β ≠ 0) {γ U₁ : ℝ}
    (hdisc : 0 ≤ γ ^ 2 + 2 * U₁ / β ^ 2) (p : ℝ × ℝ) :
    qzkWaveField β γ U₁ p = 0 ↔ p = (qzkEqPlus β γ U₁, 0) ∨ p = (qzkEqMinus β γ U₁, 0) := by
  let Δ := Real.sqrt (γ ^ 2 + 2 * U₁ / β ^ 2)
  have hquad : γ * β ^ 2 * p.1 - (β ^ 2 / 2) * p.1 ^ 2 + U₁ =
      -(β ^ 2 / 2) * ((p.1 - γ) ^ 2 - Δ ^ 2) := by
    dsimp only [Δ]; rw [Real.sq_sqrt hdisc]; field_simp [hβ]; ring
  rw [qzkWaveField_eq_zero_iff hβ, hquad, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (by positivity) : -(β ^ 2 / 2) ≠ 0), sub_eq_zero,
    sq_eq_sq_iff_eq_or_eq_neg]
  rcases p with ⟨u, v⟩; rw [Prod.mk.injEq, Prod.mk.injEq, qzkEqPlus_def, qzkEqMinus_def]
  change (v = 0 ∧ (u - γ = Δ ∨ u - γ = -Δ)) ↔ (u = γ + Δ ∧ v = 0) ∨ (u = γ - Δ ∧ v = 0)
  exact ⟨fun ⟨rfl, h⟩ ↦ h.elim (fun _ ↦ Or.inl ⟨by linarith, rfl⟩)
    (fun _ ↦ Or.inr ⟨by linarith, rfl⟩),
    fun h ↦ h.elim (fun ⟨_, rfl⟩ ↦ ⟨rfl, Or.inl (by linarith)⟩)
      (fun ⟨_, rfl⟩ ↦ ⟨rfl, Or.inr (by linarith)⟩)⟩

/-- Counterexample refuting the source-printed `- 2 U₁ / β²` equilibrium formula and condition. -/
theorem printed_qzkEquilibria_refutation :
    qzkWaveField 1 1 (1 / 2) (1 + Real.sqrt (1 ^ 2 - 2 * (1 / 2) / 1 ^ 2), 0) ≠ 0 ∧
    (0 : ℝ) ^ 2 < 2 * (1 / 2) / 1 ^ 2 ∧ qzkWaveField 1 0 (1 / 2) (1, 0) = 0 := by
  refine ⟨fun h ↦ ?_, by norm_num, by ext <;> norm_num [qzkWaveField]⟩
  have h2 := congrArg Prod.snd h; norm_num [qzkWaveField] at h2

/-- Fréchet derivative of `qzkWaveField β γ U₁` at `(u, v)`. -/
theorem hasFDerivAt_qzkWaveField (β γ U₁ u v : ℝ) :
    HasFDerivAt (qzkWaveField β γ U₁) (prodMatrixCLM (qzkWaveJac β γ u)) (u, v) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hpoly := ((((hfst.const_mul (γ * β ^ 2)).fun_sub
    ((hfst.fun_mul hfst).const_mul (β ^ 2 / 2))).add_const U₁).const_mul (β ^ 2 + γ ^ 2)⁻¹)
  rw [show (fun p : ℝ × ℝ ↦ (β ^ 2 + γ ^ 2)⁻¹ * (γ * β ^ 2 * p.1 - β ^ 2 / 2 * (p.1 * p.1) + U₁)) =
      fun p ↦ (γ * β ^ 2 * p.1 - (β ^ 2 / 2) * p.1 ^ 2 + U₁) / (β ^ 2 + γ ^ 2) by funext p; ring,
    show (β ^ 2 + γ ^ 2)⁻¹ • ((γ * β ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (β ^ 2 / 2) • (u • ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
      ((γ * β ^ 2 - β ^ 2 * u) / (β ^ 2 + γ ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ from
      ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp; ring] at hpoly
  rw [show qzkWaveField β γ U₁ = _ from funext (qzkWaveField_def β γ U₁),
    show prodMatrixCLM (qzkWaveJac β γ u) = (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (((γ * β ^ 2 - β ^ 2 * u) / (β ^ 2 + γ ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) from
      ContinuousLinearMap.ext fun p ↦ by rw [prodMatrixCLM_apply]; simp [qzkWaveJac]]
  exact h1.prodMk hpoly

/-- Zero Jacobian trace everywhere and opposite-sign determinants at `qzkEqMinus` / `qzkEqPlus`. -/
theorem qzkWaveJac_trace_and_dets {β : ℝ} (hβ : β ≠ 0) {γ U₁ : ℝ}
    (hdisc : 0 < γ ^ 2 + 2 * U₁ / β ^ 2) :
    (∀ u : ℝ, (qzkWaveJac β γ u).trace = 0) ∧
    (qzkWaveJac β γ (qzkEqMinus β γ U₁)).det =
      -(β ^ 2 * Real.sqrt (γ ^ 2 + 2 * U₁ / β ^ 2)) / (β ^ 2 + γ ^ 2) ∧
    (qzkWaveJac β γ (qzkEqMinus β γ U₁)).det < 0 ∧
    (qzkWaveJac β γ (qzkEqPlus β γ U₁)).det =
      (β ^ 2 * Real.sqrt (γ ^ 2 + 2 * U₁ / β ^ 2)) / (β ^ 2 + γ ^ 2) ∧
    0 < (qzkWaveJac β γ (qzkEqPlus β γ U₁)).det := by
  have hΔ : 0 < Real.sqrt (γ ^ 2 + 2 * U₁ / β ^ 2) := Real.sqrt_pos.mpr hdisc
  have hden : 0 < β ^ 2 + γ ^ 2 := den_pos hβ γ
  have hdm : (qzkWaveJac β γ (qzkEqMinus β γ U₁)).det =
      -(β ^ 2 * Real.sqrt (γ ^ 2 + 2 * U₁ / β ^ 2)) / (β ^ 2 + γ ^ 2) := by
    simp [qzkWaveJac, Matrix.det_fin_two, qzkEqMinus]; ring
  have hdp : (qzkWaveJac β γ (qzkEqPlus β γ U₁)).det =
      (β ^ 2 * Real.sqrt (γ ^ 2 + 2 * U₁ / β ^ 2)) / (β ^ 2 + γ ^ 2) := by
    simp [qzkWaveJac, Matrix.det_fin_two, qzkEqPlus]; ring
  exact ⟨fun u ↦ by simp [qzkWaveJac, Matrix.trace, Matrix.diag], hdm,
    hdm ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hβ) hΔ)) hden,
    hdp, hdp ▸ div_pos (mul_pos (sq_pos_of_ne_zero hβ) hΔ) hden⟩

/-- Nonlinear Lyapunov instability of the hyperbolic saddle `(qzkEqMinus β γ U₁, 0)`. -/
theorem not_isLyapunovStable_qzkEqMinus {β : ℝ} (hβ : β ≠ 0) {γ U₁ : ℝ}
    (hdisc : 0 < γ ^ 2 + 2 * U₁ / β ^ 2) :
    ¬ IsLyapunovStable (qzkWaveField β γ U₁) (qzkEqMinus β γ U₁, 0) :=
  not_isLyapunovStable_of_contDiffAt_det_neg
    ((qzkWaveField_eq_zero_iff_roots hβ hdisc.le _).mpr (Or.inr rfl))
    (contDiff_snd.prodMk ((((contDiff_const.mul contDiff_fst).sub
      (contDiff_const.mul (contDiff_fst.pow 2))).add contDiff_const).div_const _)).contDiffAt
    (hasFDerivAt_qzkWaveField β γ U₁ _ 0) (qzkWaveJac_trace_and_dets hβ hdisc).2.2.1

/-- Nonlinear phase center, Lyapunov stability, and periodic travelling waves for `genQzkPde`. -/
theorem genQzk_periodic_travWave_of_center {f F : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0) {γ U₁ U_P : ℝ}
    (hf : Continuous f) (hF : ∀ u, HasDerivAt F (f u) u)
    (heq : γ * β ^ 2 * U_P - β ^ 2 * F U_P + U₁ = 0) (hgt : γ < f U_P) :
    IsPhaseCenter (0 : ℝ → ℝ)
      (fun z ↦ -((γ * β ^ 2 * (U_P + z) - β ^ 2 * F (U_P + z) + U₁) / (β ^ 2 + γ ^ 2))) ∧
    IsLyapunovStable (genQzkWaveField β γ U₁ F) (U_P, 0) ∧
    ∃ (U : ℝ → ℝ) (T : ℝ), 0 < T ∧ Function.Periodic U T ∧ (∃ y₁ y₂, U y₁ ≠ U y₂) ∧
      ContDiff ℝ 3 U ∧
      (∀ y, (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U y - β ^ 2 * (γ * U y - F (U y)) - U₁ = 0) ∧
      IsClassicalGenQzkSolOn f Set.univ (travWaveAnsatz β γ U) := by
  have hden : 0 < β ^ 2 + γ ^ 2 := den_pos hβ γ
  let Q (u : ℝ) : ℝ := (γ * β ^ 2 * u - β ^ 2 * F u + U₁) / (β ^ 2 + γ ^ 2)
  have hQ' (u : ℝ) : HasDerivAt Q (β ^ 2 * (γ - f u) / (β ^ 2 + γ ^ 2)) u :=
    (((((hasDerivAt_id u).const_mul (γ * β ^ 2)).fun_sub
      ((hF u).const_mul (β ^ 2))).add_const U₁).div_const (β ^ 2 + γ ^ 2)).congr_deriv (by ring)
  have hQc1 : ContDiff ℝ 1 Q := contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hQ' u).differentiableAt, by
    rw [show deriv Q = fun u ↦ β ^ 2 * (γ - f u) / (β ^ 2 + γ ^ 2)
      from funext fun u ↦ (hQ' u).deriv]
    exact ((continuous_const.sub hf).const_mul _).div_const _⟩
  let V (u : ℝ) : ℝ := ∫ s in U_P..u, (-2 * Q s)
  have hV (u : ℝ) : HasDerivAt V (-2 * Q u) u := intervalIntegral.integral_hasDerivAt_right
    ((continuous_const.mul hQc1.continuous).intervalIntegrable U_P u)
    ((continuous_const.mul hQc1.continuous).stronglyMeasurableAtFilter _ _)
    (continuous_const.mul hQc1.continuous).continuousAt
  have hqn : β ^ 2 * (γ - f U_P) / (β ^ 2 + γ ^ 2) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hβ) (by linarith)) hden
  obtain ⟨hpc, hstab⟩ := conservative_center_and_stable hQc1.continuous hV (by simp [V])
    (by dsimp only [Q]; rw [heq, zero_div]) (hQ' U_P) hqn
  obtain ⟨δ, hδ, hcenter⟩ := hpc 1 zero_lt_one
  obtain ⟨y, T, hT, ⟨y', hy, hy'⟩, _, _, hper, hminper, _⟩ :=
    hcenter (δ / 2) 0 (by simp [show δ / 2 ≠ 0 by linarith])
      (by change max |δ / 2| |(0 : ℝ)| < δ; rw [abs_of_pos (half_pos hδ), abs_zero];
          exact max_lt (half_lt_self hδ) hδ)
  let U (s : ℝ) : ℝ := U_P + y s
  obtain ⟨hUc3, hUdd⟩ := contDiff_three_of_newton_ode U y' hQc1
    (fun s ↦ ((hasDerivAt_const s U_P).fun_add (hy s)).congr_deriv (zero_add _))
    (fun s ↦ (hy' s).congr_deriv (by dsimp only [U, Q]; simp))
  have hnonconst : ∃ y₁ y₂, U y₁ ≠ U y₂ := by
    by_contra hconst; push Not at hconst
    exact hminper (T / 2) ⟨half_pos hT, half_lt_self hT⟩ fun s ↦ by
      have := hconst (s + T / 2) s; dsimp only [U] at this; linarith
  have heq_ode (s : ℝ) :
      (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U s - β ^ 2 * (γ * U s - F (U s)) - U₁ = 0 := by
    rw [hUdd s]; dsimp only [Q]; field_simp [hden.ne']; ring
  have h3ode := (travWave_thirdOrder_iff_exists_secondOrder hβ γ hF hUc3).mpr ⟨U₁, heq_ode⟩
  exact ⟨hpc, hstab, U, T, hT, fun s ↦ by simp [U, hper s], hnonconst, hUc3, heq_ode,
    (isClassicalGenQzkSolOn_def _ _ _).mpr ⟨(hUc3.comp (contDiff_travWaveCoord β γ)).contDiffOn,
      fun w _ ↦ by rw [genQzkPde_travWaveAnsatz f hβ γ hUc3 w]; exact h3ode _⟩⟩

/-- Nonlinear phase center, Lyapunov stability, and periodic travelling waves at `qzkEqPlus`. -/
theorem qzkEqPlus_center_and_periodic_travWave {β : ℝ} (hβ : β ≠ 0) {γ U₁ : ℝ}
    (hdisc : 0 < γ ^ 2 + 2 * U₁ / β ^ 2) :
    IsPhaseCenter (0 : ℝ → ℝ)
      (fun z ↦ -((γ * β ^ 2 * (qzkEqPlus β γ U₁ + z) -
        (β ^ 2 / 2) * (qzkEqPlus β γ U₁ + z) ^ 2 + U₁) / (β ^ 2 + γ ^ 2))) ∧
    IsLyapunovStable (qzkWaveField β γ U₁) (qzkEqPlus β γ U₁, 0) ∧
    ∃ (U : ℝ → ℝ) (T : ℝ), 0 < T ∧ Function.Periodic U T ∧ (∃ y₁ y₂, U y₁ ≠ U y₂) ∧
      ContDiff ℝ 3 U ∧
      (∀ y, (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U y - γ * β ^ 2 * U y +
        (β ^ 2 / 2) * (U y) ^ 2 - U₁ = 0) ∧
      IsClassicalQzkSolOn Set.univ (travWaveAnsatz β γ U) := by
  have hF (u : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (id u) u := by
    convert (hasDerivAt_pow 2 u).div_const 2 using 1; norm_num
  have heq : γ * β ^ 2 * qzkEqPlus β γ U₁ - β ^ 2 * ((qzkEqPlus β γ U₁) ^ 2 / 2) + U₁ = 0 := by
    linarith [((qzkWaveField_eq_zero_iff hβ γ U₁ _).mp
      ((qzkWaveField_eq_zero_iff_roots hβ hdisc.le _).mpr (Or.inl rfl))).2]
  have hgt : γ < id (qzkEqPlus β γ U₁) := by
    rw [id_eq, qzkEqPlus_def]; linarith [Real.sqrt_pos.mpr hdisc]
  obtain ⟨hpc, hstab, U, T, hT, hper, hnc, hUc3, hode, hsol⟩ :=
    genQzk_periodic_travWave_of_center hβ continuous_id hF heq hgt
  rw [show (fun z ↦ -((γ * β ^ 2 * (qzkEqPlus β γ U₁ + z) -
      β ^ 2 * ((qzkEqPlus β γ U₁ + z) ^ 2 / 2) + U₁) / (β ^ 2 + γ ^ 2))) =
      fun z ↦ -((γ * β ^ 2 * (qzkEqPlus β γ U₁ + z) -
        (β ^ 2 / 2) * (qzkEqPlus β γ U₁ + z) ^ 2 + U₁) / (β ^ 2 + γ ^ 2)) by funext z; ring] at hpc
  rw [show genQzkWaveField β γ U₁ (fun x : ℝ ↦ x ^ 2 / 2) = qzkWaveField β γ U₁ by
    funext p; simp only [genQzkWaveField, qzkWaveField]; congr 1; ring] at hstab
  exact ⟨hpc, hstab, U, T, hT, hper, hnc, hUc3, fun y ↦ by linarith [hode y],
    (isClassicalGenQzkSolOn_id_iff _ _).mp hsol⟩

/-- Counterexample refuting the missing `(β² + γ²)⁻¹` divisor in the literal unscaled planar
system `qzkWaveFieldUnscaled` (`\label{eq2}`): at `β = 1, γ = 1, U₁ = 0` (`β² + γ² = 2 ≠ 1`),
there exists a non-constant `C³` periodic travelling-wave solution of `qzkPde` satisfying
`\label{eq1}` and `qzkWaveField` everywhere while failing `qzkWaveFieldUnscaled`. -/
theorem printed_eq2_unscaled_refutation :
    ∃ (U : ℝ → ℝ) (T : ℝ), 0 < T ∧ Function.Periodic U T ∧ (∃ y₁ y₂, U y₁ ≠ U y₂) ∧
      ContDiff ℝ 3 U ∧ IsClassicalQzkSolOn Set.univ (travWaveAnsatz 1 1 U) ∧
      (∀ y, (deriv U y, deriv (deriv U) y) = qzkWaveField 1 1 0 (U y, deriv U y)) ∧
      ¬ (∀ y, (deriv U y, deriv (deriv U) y) = qzkWaveFieldUnscaled 1 1 0 (U y, deriv U y)) := by
  obtain ⟨_, _, U, T, hT, hper, hnc, hU3, hode, hsol⟩ :=
    qzkEqPlus_center_and_periodic_travWave (β := 1) (γ := 1) (U₁ := 0) one_ne_zero (by norm_num)
  have hwf : ∀ y, (deriv U y, deriv (deriv U) y) = qzkWaveField 1 1 0 (U y, deriv U y) :=
    fun y ↦ (qzkEq1_iff_qzkWaveField one_ne_zero 1 0 U y).mp (hode y)
  refine ⟨U, T, hT, hper, hnc, hU3, hsol, hwf, fun hunscaled ↦ ?_⟩
  have hdd0 : ∀ y, deriv (deriv U) y = 0 := fun y ↦ by
    have h1 := (Prod.mk.inj (hwf y)).2
    have h2 := (Prod.mk.inj (hunscaled y)).2
    dsimp only [qzkWaveField, qzkWaveFieldUnscaled] at h1 h2
    linarith
  have hc1 : ContDiff ℝ 2 (deriv U) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) U from hU3)).2.2
  have hdU : Differentiable ℝ U := hU3.differentiable (by norm_num)
  obtain ⟨c, _, hc0⟩ := exists_hasDerivAt_eq_slope U (deriv U) hT hU3.continuous.continuousOn
    fun s _ ↦ (hdU s).hasDerivAt
  have hhc0 : deriv U c = 0 := by
    have hT0 : U T = U 0 := by simpa using hper 0
    rw [hc0, hT0, sub_self, zero_div]
  have hdU0 : ∀ y, deriv U y = 0 := fun y ↦ by
    have hconst := is_const_of_deriv_eq_zero (hc1.differentiable (by norm_num)) hdd0 y c
    linarith
  rcases hnc with ⟨y₁, y₂, hne⟩
  exact hne (is_const_of_deriv_eq_zero hdU hdU0 y₁ y₂)

/-- Any non-constant `C²` periodic wave encloses an equilibrium `U_P` with `γ ≤ f(U_P)`. -/
theorem genQzk_exists_equilibrium_of_periodic {f F U : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0) {γ U₁ T : ℝ}
    (hF : ∀ u, HasDerivAt F (f u) u) (hU : ContDiff ℝ 2 U) (hT : 0 < T)
    (hper : Function.Periodic U T) (hnc : ∃ y₁ y₂, U y₁ ≠ U y₂)
    (heq : ∀ y : ℝ, (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U y - β ^ 2 * (γ * U y - F (U y)) - U₁ = 0) :
    ∃ U_P : ℝ, (γ * β ^ 2 * U_P - β ^ 2 * F U_P + U₁ = 0) ∧ γ ≤ f U_P := by
  have hden : 0 < β ^ 2 + γ ^ 2 := den_pos hβ γ
  have hUc : Continuous U := hU.continuous
  obtain ⟨yMin, _, hyMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hUc.continuousOn
  obtain ⟨yMax, _, hyMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hUc.continuousOn
  have hfold (y : ℝ) : ∃ r ∈ Icc 0 T, U y = U r :=
    ⟨y - (⌊y / T⌋ : ℝ) * T, ⟨by nlinarith [(le_div_iff₀ hT).mp (Int.floor_le (y / T))],
      by nlinarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (y / T))]⟩,
      by simpa [sub_add_cancel] using hper.int_mul ⌊y / T⌋ (y - (⌊y / T⌋ : ℝ) * T)⟩
  have hglobMin : IsMinOn U Set.univ yMin := fun y _ ↦ by
    obtain ⟨r, hr, hUr⟩ := hfold y; change U yMin ≤ U y; rw [hUr]; exact hyMin hr
  have hglobMax : IsMaxOn U Set.univ yMax := fun y _ ↦ by
    obtain ⟨r, hr, hUr⟩ := hfold y; change U y ≤ U yMax; rw [hUr]; exact hyMax hr
  have hlt : U yMin < U yMax := lt_of_le_of_ne (hglobMin (mem_univ yMax)) fun he ↦ by
    rcases hnc with ⟨y₁, y₂, hne⟩
    exact hne ((le_antisymm (he ▸ hglobMax (mem_univ y₁)) (hglobMin (mem_univ y₁))).trans
      (le_antisymm (he ▸ hglobMax (mem_univ y₂)) (hglobMin (mem_univ y₂))).symm)
  have hddMin : 0 ≤ iteratedDeriv 2 U yMin := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact TauCeti.deriv_deriv_nonneg_of_isLocalMin hUc.continuousAt (hglobMin.isLocalMin univ_mem)
  have hddMax : iteratedDeriv 2 U yMax ≤ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact TauCeti.deriv_deriv_nonpos_of_isLocalMax hUc.continuousAt (hglobMax.isLocalMax univ_mem)
  let g (u : ℝ) : ℝ := γ * β ^ 2 * u - β ^ 2 * F u + U₁
  have hg (u : ℝ) : HasDerivAt g (β ^ 2 * (γ - f u)) u :=
    ((((hasDerivAt_id u).const_mul (γ * β ^ 2)).fun_sub ((hF u).const_mul (β ^ 2))).add_const
      U₁).congr_deriv (by ring)
  have hga : 0 ≤ g (U yMin) := by have := heq yMin; dsimp only [g]; nlinarith
  have hgb : g (U yMax) ≤ 0 := by have := heq yMax; dsimp only [g]; nlinarith
  by_cases ha_easy : g (U yMin) = 0 ∧ β ^ 2 * (γ - f (U yMin)) ≤ 0
  · exact ⟨U yMin, ha_easy.1, by nlinarith [sq_pos_of_ne_zero hβ]⟩
  have hex : ∃ c ∈ Icc (U yMin) (U yMax), 0 < g c := (eq_or_lt_of_le hga).elim (fun ha0 ↦ by
    have hga' : 0 < β ^ 2 * (γ - f (U yMin)) := by push Not at ha_easy; linarith [ha_easy ha0.symm]
    rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ((tendsto_order.mp
      (hasDerivAt_iff_tendsto_slope.mp (hg (U yMin)))).1 0 hga')) with ⟨δ, hδ, hcl⟩
    let d := min (δ / 2) ((U yMax - U yMin) / 2)
    have hd : 0 < d := lt_min (half_pos hδ) (by linarith)
    have hsl : 0 < (g (U yMin + d) - g (U yMin)) / ((U yMin + d) - U yMin) := by
      simpa [slope_def_field] using hcl (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ))
        (ne_of_gt (by linarith : U yMin < U yMin + d))
    rw [add_sub_cancel_left, ← ha0, sub_zero] at hsl
    have hmul := mul_pos hsl hd; rw [div_mul_cancel₀ _ hd.ne'] at hmul
    exact ⟨U yMin + d, ⟨by linarith,
      by linarith [min_le_right (δ / 2) ((U yMax - U yMin) / 2)]⟩, hmul⟩)
    fun hp ↦ ⟨U yMin, ⟨le_rfl, hlt.le⟩, hp⟩
  rcases hex with ⟨c, hc, hgc⟩
  have hgc_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt
  let S : Set ℝ := {u ∈ Icc c (U yMax) | g u ≤ 0}
  have hu₀_mem : sInf S ∈ S := (hgc_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic).csInf_mem ⟨U yMax, ⟨hc.2, le_rfl⟩, hgb⟩ ⟨c, fun _ hx ↦ hx.1.1⟩
  set u₀ := sInf S
  have hcu₀ : c < u₀ := lt_of_le_of_ne hu₀_mem.1.1 fun h ↦ by linarith [h.symm ▸ hu₀_mem.2]
  have hgt (x : ℝ) (hx : x ∈ Ico c u₀) : 0 < g x := by
    by_contra hle; push Not at hle
    exact not_le_of_gt hx.2
      (csInf_le ⟨c, fun _ hy ↦ hy.1.1⟩ ⟨⟨hx.1, hx.2.le.trans hu₀_mem.1.2⟩, hle⟩)
  have hgu₀ : g u₀ = 0 := le_antisymm hu₀_mem.2 <| ge_of_tendsto
    ((hg u₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT hcu₀) fun x hx ↦ (hgt x ⟨hx.1.le, hx.2⟩).le)
  have hdle : β ^ 2 * (γ - f u₀) ≤ 0 := le_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp (hg u₀)).mono_left
      (nhdsWithin_mono u₀ (show Iio u₀ ⊆ ({u₀} : Set ℝ)ᶜ from fun _ hx ↦ hx.ne))) <|
    eventually_of_mem (Ioo_mem_nhdsLT hcu₀) fun x hx ↦ by
      rw [slope_def_field, hgu₀, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hgt x ⟨hx.1.le, hx.2⟩).le (sub_nonpos.mpr hx.2.le)
  exact ⟨u₀, hgu₀, by nlinarith [sq_pos_of_ne_zero hβ]⟩

/-- Strict equilibrium inequality `γ < f(U_P)` for periodic waves when all equilibria are simple. -/
theorem genQzk_exists_strict_equilibrium_of_periodic {f F U : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0)
    {γ U₁ T : ℝ} (hF : ∀ u, HasDerivAt F (f u) u) (hU : ContDiff ℝ 2 U) (hT : 0 < T)
    (hper : Function.Periodic U T) (hnc : ∃ y₁ y₂, U y₁ ≠ U y₂)
    (heq : ∀ y : ℝ, (β ^ 2 + γ ^ 2) * iteratedDeriv 2 U y - β ^ 2 * (γ * U y - F (U y)) - U₁ = 0)
    (hsimple : ∀ u, γ * β ^ 2 * u - β ^ 2 * F u + U₁ = 0 → f u ≠ γ) :
    ∃ U_P : ℝ, (γ * β ^ 2 * U_P - β ^ 2 * F U_P + U₁ = 0) ∧ γ < f U_P := by
  obtain ⟨U_P, hroot, hle⟩ := genQzk_exists_equilibrium_of_periodic hβ hF hU hT hper hnc heq
  exact ⟨U_P, hroot, lt_of_le_of_ne hle (hsimple U_P hroot).symm⟩

/-- Degenerate-center counterexample (`U'' = -U³`, `f(0) = 0 = γ`) refuting strict `f(U_P) > γ`. -/
theorem degenerate_center_periodic_counterexample :
    (∀ u : ℝ, (0 * 1 ^ 2 * u - 1 ^ 2 * u ^ 3 + 0 = 0) → ¬ (0 < 3 * u ^ 2)) ∧
    ∃ (U : ℝ → ℝ) (T : ℝ), 0 < T ∧ Function.Periodic U T ∧ (∃ y₁ y₂, U y₁ ≠ U y₂) ∧
      ContDiff ℝ 3 U ∧
      (∀ y, (1 ^ 2 + 0 ^ 2) * iteratedDeriv 2 U y - 1 ^ 2 * (0 * U y - (U y) ^ 3) - 0 = 0) ∧
      IsClassicalGenQzkSolOn (fun u : ℝ ↦ 3 * u ^ 2) Set.univ (travWaveAnsatz 1 0 U) := by
  refine ⟨fun u hu hpos ↦ ?_, ?_⟩
  · have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hpos
    rcases lt_or_gt_of_ne hu0 with h | h <;> nlinarith
  · let V (u : ℝ) : ℝ := u ^ 4 / 2; let Q (u : ℝ) : ℝ := -(u ^ 3)
    have hVc : Continuous V := (continuous_pow 4).div_const 2
    have hV (x : ℝ) : HasDerivAt V (-2 * Q x) x := by
      convert (hasDerivAt_pow 4 x).div_const 2 using 1; dsimp only [Q]; ring
    have hVe (x : ℝ) : V (-x) = V x := by dsimp only [V]; ring
    have hlt : ∀ x ∈ Ico (0 : ℝ) 1, V x < 1 / 2 := fun x hx ↦ by
      have h1 : x ^ 4 < 1 := by simpa using pow_lt_pow_left₀ hx.2 hx.1 (by norm_num : 4 ≠ 0)
      dsimp only [V]; linarith
    have hint := intervalIntegrable_inv_sqrt_right_turning (E := 1 / 2)
      (by norm_num : (0 : ℝ) < 1) hV hlt (by dsimp [V]; norm_num) (by dsimp [Q]; norm_num)
    let U : ℝ → ℝ := symmPeriodicSol V (1 / 2) 1
    have hT0 : 0 < quadratureTime V (1 / 2) 0 1 :=
      quadratureTime_pos (by norm_num) hVc hint (fun x hx ↦ hlt x ⟨hx.1.le, hx.2⟩)
    have hder := symmPeriodicSol_hasDerivAt (E := 1 / 2) (by norm_num) hV hVe hlt
      (by dsimp [V]; norm_num) (by dsimp [Q]; norm_num) (continuous_pow 3).neg
    obtain ⟨hUc3, hUdd⟩ := contDiff_three_of_newton_ode U (symmPeriodicSolDeriv V (1 / 2) 1)
      (contDiff_id.pow 3).neg (fun t ↦ (hder t).1) (fun t ↦ (hder t).2)
    have hnc : ∃ y₁ y₂, U y₁ ≠ U y₂ := ⟨0, quadratureTime V (1 / 2) 0 1, by
      dsimp only [U]; rw [symmPeriodicSol_zero (by norm_num) hVc hVe hlt hint,
        symmPeriodicSol_quarter (by norm_num) hVc hVe hlt hint]; norm_num⟩
    have hode (y : ℝ) :
        (1 ^ 2 + 0 ^ 2) * iteratedDeriv 2 U y - 1 ^ 2 * (0 * U y - (U y) ^ 3) - 0 = 0 := by
      rw [hUdd y]; simp [id_eq]
    have h3ode := (travWave_thirdOrder_iff_exists_secondOrder (by norm_num : (1 : ℝ) ≠ 0) 0
      (fun u ↦ by simpa using hasDerivAt_pow 3 u) hUc3).mpr ⟨0, hode⟩
    exact ⟨U, 4 * quadratureTime V (1 / 2) 0 1, by linarith,
      symmPeriodicSol_periodic (by norm_num) hVc hVe hlt hint, hnc, hUc3, hode,
      (isClassicalGenQzkSolOn_def _ _ _).mpr ⟨(hUc3.comp (contDiff_travWaveCoord 1 0)).contDiffOn,
        fun w _ ↦ by
          rw [genQzkPde_travWaveAnsatz _ (by norm_num : (1 : ℝ) ≠ 0) 0 hUc3 w]; exact h3ode _⟩⟩

end Papers.arxiv_2107_01647

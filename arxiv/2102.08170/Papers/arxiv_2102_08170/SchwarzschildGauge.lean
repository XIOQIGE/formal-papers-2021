module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2102_08170.GlobalExistence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Schwarzschild Exterior Solution, Gauge Shift Rescaling, and Smooth Cutoff Helpers

Formalizes the exact Schwarzschild vacuum exterior potentials `(schwarzschildMu, schwarzschildLam)`
on `(2 M, ∞)`, constant-shift gauge invariance of the Einstein–Vlasov equations and rescaling of the
`k = 0` polytropic ansatz (`Remark 3.6`), and `C¹` Hermite step cutoffs and adjoint-operator
linearity lemmas used to glue multi-shell Vlasov distributions across vacuum gaps.

## Main declarations

- **Schwarzschild exterior**: `schwarzschildMu`, `schwarzschildLam`,
  `contDiffOn_schwarzschildMu`, `contDiffOn_schwarzschildLam`,
  `isAsymptoticallyFlat_schwarzschild`, `exp_neg_two_mul_schwarzschildLam`,
  `exp_two_mul_schwarzschildMu`, `einsteinEq12_schwarzschild`, `einsteinEq22_schwarzschild`,
  `einsteinEq4_schwarzschild`.
- **Constant-shift gauge & rescaling**: `einsteinEq22_sub_const`, `einsteinEq4_sub_const`,
  `vlasovResidual_sub_const`, `polytropicAnsatz_rescale_const`.
- **Distributional Vlasov gluing helpers**: `vlasovAdjointOp_add`, `hermiteStep`,
  `contDiff_hermiteStep`, `integrable_mul_of_integrableOn_compact_support`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Sections 1–3, Remark 3.6).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2102_08170

section SchwarzschildAndGauge

/-- Schwarzschild exterior temporal metric potential `μ(r) = (1 / 2) log (1 - 2 M / r)`. -/
noncomputable def schwarzschildMu (M r : ℝ) : ℝ := (1 / 2) * Real.log (1 - 2 * M / r)

theorem schwarzschildMu_def (M r : ℝ) :
    schwarzschildMu M r = (1 / 2) * Real.log (1 - 2 * M / r) := by rfl

/-- Schwarzschild exterior radial metric potential `λ(r) = -(1 / 2) log (1 - 2 M / r)`. -/
noncomputable def schwarzschildLam (M r : ℝ) : ℝ := -(1 / 2) * Real.log (1 - 2 * M / r)

theorem schwarzschildLam_def (M r : ℝ) :
    schwarzschildLam M r = -(1 / 2) * Real.log (1 - 2 * M / r) := by rfl

@[simp, grind =]
theorem schwarzschildMu_add_schwarzschildLam (M r : ℝ) :
    schwarzschildMu M r + schwarzschildLam M r = 0 := by
  rw [schwarzschildMu_def, schwarzschildLam_def]
  ring

theorem one_sub_two_mul_div_pos {M r : ℝ} (hr : 2 * M < r) (hM : 0 ≤ M) :
    0 < 1 - 2 * M / r :=
  sub_pos.mpr ((div_lt_one (by linarith)).mpr hr)

theorem hasDerivAt_schwarzschildMu {M r : ℝ} (hM : 0 ≤ M) (hr : 2 * M < r) :
    HasDerivAt (schwarzschildMu M) (M / (r * (r - 2 * M))) r := by
  have hr_pos : 0 < r := by linarith
  have hdiv := ((hasDerivAt_inv hr_pos.ne').const_mul (2 * M)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (div_eq_mul_inv (2 * M) s).symm)
  have hlog := (((hasDerivAt_const r (1 : ℝ)).fun_sub hdiv).log
    (one_sub_two_mul_div_pos hr hM).ne').const_mul (1 / 2 : ℝ)
  refine (hlog.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (schwarzschildMu_def M s).symm)).congr_deriv ?_
  field_simp [hr_pos.ne', (sub_pos.mpr hr).ne']
  ring

theorem hasDerivAt_schwarzschildLam {M r : ℝ} (hM : 0 ≤ M) (hr : 2 * M < r) :
    HasDerivAt (schwarzschildLam M) (-(M / (r * (r - 2 * M)))) r :=
  (hasDerivAt_schwarzschildMu hM hr).neg.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    change schwarzschildLam M s = -schwarzschildMu M s
    rw [schwarzschildLam_def, schwarzschildMu_def]
    ring)

/-- `C^n` smoothness (in particular `C²` and `C^∞`) of `schwarzschildMu M` on `(2 M, ∞)`. -/
theorem contDiffOn_schwarzschildMu {M : ℝ} (hM : 0 ≤ M) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (schwarzschildMu M) (Set.Ioi (2 * M)) :=
  ((contDiffOn_const (c := (1 / 2 : ℝ))).mul ((contDiffOn_const.sub (contDiffOn_const.div
    contDiffOn_id fun _ hr ↦ (lt_of_le_of_lt (by positivity) hr.out).ne')).log fun _ hr ↦
      (one_sub_two_mul_div_pos hr.out hM).ne')).congr fun _ _ ↦ (schwarzschildMu_def M _).symm

/-- `C^n` smoothness (in particular `C²` and `C^∞`) of `schwarzschildLam M` on `(2 M, ∞)`. -/
theorem contDiffOn_schwarzschildLam {M : ℝ} (hM : 0 ≤ M) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (schwarzschildLam M) (Set.Ioi (2 * M)) := by
  rw [show schwarzschildLam M = fun r ↦ -(schwarzschildMu M r) by
    ext r
    rw [schwarzschildLam_def, schwarzschildMu_def]
    ring]
  exact (contDiffOn_schwarzschildMu hM).neg

/-- Asymptotic flatness of `(schwarzschildMu M, schwarzschildLam M)`. -/
theorem isAsymptoticallyFlat_schwarzschild (M : ℝ) :
    IsAsymptoticallyFlat (schwarzschildMu M) (schwarzschildLam M) := by
  have hdiv : Tendsto (fun r : ℝ ↦ 1 - 2 * M / r) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at hdiv
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (1 - 2 * M / r)) atTop (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
  rw [isAsymptoticallyFlat_iff]
  exact ⟨(by simpa using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul hlog :
      Tendsto (fun r : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 - 2 * M / r)) atTop (𝓝 0)).congr
      fun r ↦ (schwarzschildLam_def M r).symm,
    (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlog :
      Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - 2 * M / r)) atTop (𝓝 0)).congr
      fun r ↦ (schwarzschildMu_def M r).symm⟩

/-- Canonical Schwarzschild metric coefficient `e^{-2 λ(r)} = 1 - 2 M / r` on `(2 M, ∞)`. -/
theorem exp_neg_two_mul_schwarzschildLam {M r : ℝ} (hM : 0 ≤ M) (hr : r ∈ Set.Ioi (2 * M)) :
    Real.exp (-2 * schwarzschildLam M r) = 1 - 2 * M / r := by
  rw [schwarzschildLam_def,
    show -2 * (-(1 / 2) * Real.log (1 - 2 * M / r)) = Real.log (1 - 2 * M / r) by ring,
    Real.exp_log (one_sub_two_mul_div_pos hr.out hM)]

/-- Canonical Schwarzschild metric coefficient `e^{2 μ(r)} = 1 - 2 M / r` on `(2 M, ∞)`. -/
theorem exp_two_mul_schwarzschildMu {M r : ℝ} (hM : 0 ≤ M) (hr : r ∈ Set.Ioi (2 * M)) :
    Real.exp (2 * schwarzschildMu M r) = 1 - 2 * M / r := by
  rw [schwarzschildMu_def,
    show 2 * ((1 / 2) * Real.log (1 - 2 * M / r)) = Real.log (1 - 2 * M / r) by ring,
    Real.exp_log (one_sub_two_mul_div_pos hr.out hM)]

/-- Exact vacuum `einsteinEq12` for `schwarzschildLam M` on `(2 M, ∞)`. -/
theorem einsteinEq12_schwarzschild {M r : ℝ} (hM : 0 ≤ M) (hr : r ∈ Set.Ioi (2 * M)) :
    einsteinEq12 (schwarzschildLam M) (fun _ ↦ 0) r := by
  have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) hr.out
  have hexp : Real.exp (-2 * schwarzschildLam M r) = 1 - 2 * M / r :=
    exp_neg_two_mul_schwarzschildLam hM hr
  rw [einsteinEq12_iff, (hasDerivAt_schwarzschildLam hM hr.out).deriv, hexp]
  field_simp [hr_pos.ne', (sub_pos.mpr hr.out).ne']
  ring

/-- Constant-shift invariance of `einsteinEq22` under `μ ↦ μ - c`. -/
theorem einsteinEq22_sub_const (μ lam p : ℝ → ℝ) (c r : ℝ) :
    einsteinEq22 (fun s ↦ μ s - c) lam p r ↔ einsteinEq22 μ lam p r := by
  simp only [einsteinEq22_iff, deriv_sub_const]

/-- Constant-shift invariance of `einsteinEq4` under `μ ↦ μ - c`. -/
theorem einsteinEq4_sub_const (μ lam pT : ℝ → ℝ) (c r : ℝ) :
    einsteinEq4 (fun s ↦ μ s - c) lam pT r ↔ einsteinEq4 μ lam pT r := by
  simp only [einsteinEq4_iff, deriv_sub_const_fun, deriv_sub_const]

/-- Constant-shift invariance of the Vlasov residual under `μ ↦ μ - c`. -/
theorem vlasovResidual_sub_const (f : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (c r w L : ℝ) :
    vlasovResidual f (fun s ↦ μ s - c) r w L = vlasovResidual f μ r w L := by
  simp only [vlasovResidual_def, deriv_sub_const]

/-- Constant-shift rescaling of the `k = 0` polytropic ansatz (`Remark 3.6`):
`Φ_{e^{-c} E₀, L₀, 0, l}(E_{μ - c}, L) = Φ_{E₀, L₀, 0, l}(E_μ, L)`. -/
theorem polytropicAnsatz_rescale_const (E₀ L₀ l c : ℝ) (μ : ℝ → ℝ) (r w L : ℝ) :
    polytropicAnsatz (Real.exp (-c) * E₀) L₀ 0 l (conservedEnergy (fun s ↦ μ s - c) r w L) L =
      polytropicAnsatz E₀ L₀ 0 l (conservedEnergy μ r w L) L := by
  have hE : conservedEnergy (fun s ↦ μ s - c) r w L =
      Real.exp (-c) * conservedEnergy μ r w L := by
    rw [conservedEnergy_def, conservedEnergy_def, sub_eq_add_neg, Real.exp_add]
    ring
  have hle : Real.exp (-c) * conservedEnergy μ r w L ≤ Real.exp (-c) * E₀ ↔
      conservedEnergy μ r w L ≤ E₀ := mul_le_mul_iff_right₀ (Real.exp_pos (-c))
  rw [hE, polytropicAnsatz_def, polytropicAnsatz_def]
  by_cases h2 : conservedEnergy μ r w L ≤ E₀
  · rw [ite_eq_left (hle.mpr h2), ite_eq_left h2, Real.rpow_zero, Real.rpow_zero]
  · rw [ite_eq_right (fun h ↦ h2 (hle.mp h)), ite_eq_right h2]

/-- Exact vacuum `einsteinEq22` for any shifted Schwarzschild potential `schwarzschildMu M - c` on
`(2 M, ∞)`. -/
theorem einsteinEq22_schwarzschild {M c r : ℝ} (hM : 0 ≤ M) (hr : r ∈ Set.Ioi (2 * M)) :
    einsteinEq22 (fun s ↦ schwarzschildMu M s - c) (schwarzschildLam M) (fun _ ↦ 0) r := by
  rw [einsteinEq22_sub_const]
  have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) hr.out
  have hexp : Real.exp (-2 * schwarzschildLam M r) = 1 - 2 * M / r :=
    exp_neg_two_mul_schwarzschildLam hM hr
  rw [einsteinEq22_iff, (hasDerivAt_schwarzschildMu hM hr.out).deriv, hexp]
  field_simp [hr_pos.ne', (sub_pos.mpr hr.out).ne']
  ring

/-- Exact vacuum `einsteinEq4` for any shifted Schwarzschild potential `schwarzschildMu M - c` on
`(2 M, ∞)`. -/
theorem einsteinEq4_schwarzschild {M c r : ℝ} (hM : 0 ≤ M) (hr : r ∈ Set.Ioi (2 * M)) :
    einsteinEq4 (fun s ↦ schwarzschildMu M s - c) (schwarzschildLam M) (fun _ ↦ 0) r := by
  rw [einsteinEq4_sub_const]
  have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) hr.out
  have hsub_ne : r - 2 * M ≠ 0 := (sub_pos.mpr hr.out).ne'
  have hderiv_ev : deriv (schwarzschildMu M) =ᶠ[𝓝 r] fun s ↦ M / (s * (s - 2 * M)) := by
    filter_upwards [Ioi_mem_nhds hr.out] with s hs using (hasDerivAt_schwarzschildMu hM hs).deriv
  have hden : HasDerivAt (fun s : ℝ ↦ s * (s - 2 * M)) (2 * r - 2 * M) r :=
    ((hasDerivAt_id r).mul ((hasDerivAt_id r).sub_const (2 * M))).congr_deriv (by
      simp
      ring)
  have hderiv2 : deriv (deriv (schwarzschildMu M)) r =
      -M * (2 * r - 2 * M) / (r * (r - 2 * M)) ^ 2 :=
    ((((hden.inv (mul_ne_zero hr_pos.ne' hsub_ne)).const_mul M).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (div_eq_mul_inv M _).symm)).congr_deriv
      (by ring)).congr_of_eventuallyEq hderiv_ev |>.deriv
  rw [einsteinEq4_iff, hderiv2, (hasDerivAt_schwarzschildMu hM hr.out).deriv,
    (hasDerivAt_schwarzschildLam hM hr.out).deriv, sub_neg_eq_add, mul_zero, zero_mul]
  set d := r * (r - 2 * M)
  have hd : d ≠ 0 := mul_ne_zero hr_pos.ne' hsub_ne
  rw [show M / d + 1 / r = (r - M) / d by
    rw [div_add_div _ _ hd hr_pos.ne', div_eq_div_iff (mul_ne_zero hd hr_pos.ne') hd]
    dsimp only [d]
    ring]
  have hz : -M * (2 * r - 2 * M) + 2 * M * (r - M) = 0 := by ring
  calc -M * (2 * r - 2 * M) / d ^ 2 + (M / d + M / d) * ((r - M) / d)
      = -M * (2 * r - 2 * M) / d ^ 2 + (2 * M * (r - M)) / d ^ 2 := by
        rw [show M / d + M / d = (2 * M) / d by ring, div_mul_div_comm, ← sq]
    _ = (-M * (2 * r - 2 * M) + 2 * M * (r - M)) / d ^ 2 := (add_div _ _ _).symm
    _ = 0 := by rw [hz, zero_div]

@[simp] theorem energyDensity_zero (r : ℝ) : energyDensity (fun _ _ _ ↦ 0) r = 0 := by
  simp [energyDensity_def]

@[simp] theorem radialPressure_zero (r : ℝ) : radialPressure (fun _ _ _ ↦ 0) r = 0 := by
  simp [radialPressure_def]

@[simp] theorem tangentialPressure_zero (r : ℝ) : tangentialPressure (fun _ _ _ ↦ 0) r = 0 := by
  simp [tangentialPressure_def]

end SchwarzschildAndGauge

section CutoffAndAdjointHelpers

/-- Affine-shifted `C¹` Hermite spline step cutoff equal to `1` on `(-∞, c₁]` and `0` on
`[c₂, ∞)` (`c₁ < c₂`). -/
noncomputable def hermiteStep (c₁ c₂ r : ℝ) : ℝ :=
  hermiteCutoff ((r - c₁) / (c₂ - c₁))

theorem contDiff_hermiteStep (c₁ c₂ : ℝ) : ContDiff ℝ 1 (hermiteStep c₁ c₂) :=
  contDiff_hermiteCutoff.comp ((contDiff_id.sub contDiff_const).div_const (c₂ - c₁))

theorem hermiteStep_of_le {c₁ c₂ r : ℝ} (hc : c₁ < c₂) (hr : r ≤ c₁) :
    hermiteStep c₁ c₂ r = 1 :=
  hermiteCutoff_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_pos.mpr hc).le)

theorem hermiteStep_of_ge {c₁ c₂ r : ℝ} (hc : c₁ < c₂) (hr : c₂ ≤ r) :
    hermiteStep c₁ c₂ r = 0 :=
  hermiteCutoff_of_one_le ((one_le_div (sub_pos.mpr hc)).mpr (by linarith))

/-- Pointwise additivity of `vlasovAdjointOp` on `C¹` test functions at `r ≠ 0`, `L > 0`. -/
theorem vlasovAdjointOp_add (μ : ℝ → ℝ) {φ₁ φ₂ : ℝ × ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) {r : ℝ} (hr : r ≠ 0) (w : ℝ) {L : ℝ} (hL : 0 < L) :
    vlasovAdjointOp μ (fun p ↦ φ₁ p + φ₂ p) r w L =
      vlasovAdjointOp μ φ₁ r w L + vlasovAdjointOp μ φ₂ r w L := by
  have hε : 0 < particleEnergy r w L := particleEnergy_pos hr hL
  have hcoeff_r : DifferentiableAt ℝ (fun s ↦ w / particleEnergy s w L) r :=
    (differentiableAt_const w).div (hasDerivAt_particleEnergy_r hr w hL).differentiableAt hε.ne'
  have hcoeff_w : DifferentiableAt ℝ
      (fun u ↦ deriv μ r * particleEnergy r u L - L / (r ^ 3 * particleEnergy r u L)) w :=
    ((hasDerivAt_particleEnergy_w hr w hL).differentiableAt.const_mul (deriv μ r)).sub
      ((differentiableAt_const L).div
        ((hasDerivAt_particleEnergy_w hr w hL).differentiableAt.const_mul (r ^ 3))
        (mul_ne_zero (pow_ne_zero 3 hr) hε.ne'))
  have hd_r : ∀ {ψ : ℝ × ℝ → ℝ}, ContDiff ℝ 1 ψ →
      DifferentiableAt ℝ (fun s ↦ (w / particleEnergy s w L) * ψ (s, w)) r :=
    fun {ψ} hψ ↦ hcoeff_r.mul
      (((hψ.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const w))) r)
  have hd_w : ∀ {ψ : ℝ × ℝ → ℝ}, ContDiff ℝ 1 ψ →
      DifferentiableAt ℝ (fun u ↦ (deriv μ r * particleEnergy r u L -
        L / (r ^ 3 * particleEnergy r u L)) * ψ (r, u)) w :=
    fun {ψ} hψ ↦ hcoeff_w.mul
      (((hψ.differentiable one_ne_zero).comp ((differentiable_const r).prodMk differentiable_id)) w)
  have heq_r : (fun s ↦ (w / particleEnergy s w L) * (φ₁ (s, w) + φ₂ (s, w))) =
      (fun s ↦ (w / particleEnergy s w L) * φ₁ (s, w)) +
        fun s ↦ (w / particleEnergy s w L) * φ₂ (s, w) := by
    ext s
    exact mul_add _ _ _
  have heq_w : (fun u ↦ (deriv μ r * particleEnergy r u L -
        L / (r ^ 3 * particleEnergy r u L)) * (φ₁ (r, u) + φ₂ (r, u))) =
      (fun u ↦ (deriv μ r * particleEnergy r u L -
          L / (r ^ 3 * particleEnergy r u L)) * φ₁ (r, u)) +
        fun u ↦ (deriv μ r * particleEnergy r u L -
          L / (r ^ 3 * particleEnergy r u L)) * φ₂ (r, u) := by
    ext u
    exact mul_add _ _ _
  rw [vlasovAdjointOp_def, vlasovAdjointOp_def, vlasovAdjointOp_def, heq_r, heq_w,
    deriv_add (hd_r hφ₁) (hd_r hφ₂), deriv_add (hd_w hφ₁) (hd_w hφ₂)]
  ring

/-- Global integrability of `p ↦ g p * h p` when `g` is integrable on a compact set `K`, `h` is
continuous, and `h` vanishes outside `K`. -/
theorem integrable_mul_of_integrableOn_compact_support {g h : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hg : IntegrableOn g K volume) (hh_cont : Continuous h)
    (hh_zero : ∀ p : ℝ × ℝ, p ∉ K → h p = 0) :
    Integrable (fun p ↦ g p * h p) volume := by
  have hint_K : IntegrableOn (fun p ↦ g p * h p) K volume :=
    hg.mul_continuousOn hh_cont.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hint_K
  intro p hp
  by_contra hpK
  exact hp (by simp [hh_zero p hpK])

end CutoffAndAdjointHelpers

section AddShellDefs

/-- Constant asymptotic rescaling shift `μ_shell(R₁) - μ_Schw(M_out, R₁)` ensuring continuity
of `μ` at `R₁` and asymptotic flatness `μ(r) → 0` as `r → ∞`. -/
noncomputable def shellAsymptoticShift (M_in L₀ R₁ : ℝ) : ℝ :=
  shellMuSol M_in L₀ R₁ - schwarzschildMu (shellMassSol M_in L₀ R₁) R₁

theorem shellAsymptoticShift_def (M_in L₀ R₁ : ℝ) : shellAsymptoticShift M_in L₀ R₁ =
    shellMuSol M_in L₀ R₁ - schwarzschildMu (shellMassSol M_in L₀ R₁) R₁ := by rfl

/-- Temporal metric potential `μ` obtained by gluing a new `(k = 0, l = 1 / 2)` shell supported on
`[innerShellRadius M_in L₀, R₁]` to an existing configuration `μ_in` and attaching a
Schwarzschild exterior of mass `shellMassSol M_in L₀ R₁` beyond `R₁`, shifted to vanish at
infinity. -/
noncomputable def addShellMu (M_in L₀ R₁ : ℝ) (μ_in : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ innerShellRadius M_in L₀ then μ_in r - shellAsymptoticShift M_in L₀ R₁
  else if r ≤ R₁ then shellMuSol M_in L₀ r - shellAsymptoticShift M_in L₀ R₁
  else schwarzschildMu (shellMassSol M_in L₀ R₁) r

theorem addShellMu_def (M_in L₀ R₁ : ℝ) (μ_in : ℝ → ℝ) (r : ℝ) : addShellMu M_in L₀ R₁ μ_in r =
    if r ≤ innerShellRadius M_in L₀ then μ_in r - shellAsymptoticShift M_in L₀ R₁
    else if r ≤ R₁ then shellMuSol M_in L₀ r - shellAsymptoticShift M_in L₀ R₁
    else schwarzschildMu (shellMassSol M_in L₀ R₁) r := by rfl

/-- Radial metric potential `λ` obtained by gluing a new `(k = 0, l = 1 / 2)` shell supported on
`[innerShellRadius M_in L₀, R₁]` to an existing configuration `lam_in` and attaching a
Schwarzschild exterior of mass `shellMassSol M_in L₀ R₁` beyond `R₁`. -/
noncomputable def addShellLam (M_in L₀ R₁ : ℝ) (lam_in : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ innerShellRadius M_in L₀ then lam_in r
  else if r ≤ R₁ then shellLamSol M_in L₀ r
  else schwarzschildLam (shellMassSol M_in L₀ R₁) r

theorem addShellLam_def (M_in L₀ R₁ : ℝ) (lam_in : ℝ → ℝ) (r : ℝ) :
    addShellLam M_in L₀ R₁ lam_in r =
      if r ≤ innerShellRadius M_in L₀ then lam_in r
      else if r ≤ R₁ then shellLamSol M_in L₀ r
      else schwarzschildLam (shellMassSol M_in L₀ R₁) r := by rfl

/-- Phase-space Vlasov distribution `f` obtained by adding a compactly supported
`(k = 0, l = 1 / 2)` shell on `[innerShellRadius M_in L₀, R₁]` with rescaled energy cutoff
`E₀ = e^{-shellAsymptoticShift M_in L₀ R₁}` to an existing distribution `f_in`. -/
noncomputable def addShellDist (M_in L₀ R₁ : ℝ) (μ_in : ℝ → ℝ) (f_in : ℝ → ℝ → ℝ → ℝ)
    (r w L : ℝ) : ℝ :=
  f_in r w L + if r ∈ Set.Icc (innerShellRadius M_in L₀) R₁ then
      polytropicAnsatz (Real.exp (-shellAsymptoticShift M_in L₀ R₁)) L₀ 0 (1 / 2 : ℝ)
        (conservedEnergy (addShellMu M_in L₀ R₁ μ_in) r w L) L
    else 0

theorem addShellDist_def (M_in L₀ R₁ : ℝ) (μ_in : ℝ → ℝ) (f_in : ℝ → ℝ → ℝ → ℝ) (r w L : ℝ) :
    addShellDist M_in L₀ R₁ μ_in f_in r w L = f_in r w L +
      if r ∈ Set.Icc (innerShellRadius M_in L₀) R₁ then
        polytropicAnsatz (Real.exp (-shellAsymptoticShift M_in L₀ R₁)) L₀ 0 (1 / 2 : ℝ)
          (conservedEnergy (addShellMu M_in L₀ R₁ μ_in) r w L) L
      else 0 := by rfl

theorem addShellMu_eq_left {M_in L₀ R₁ : ℝ} {μ_in : ℝ → ℝ} {r : ℝ}
    (hr : r ≤ innerShellRadius M_in L₀) :
    addShellMu M_in L₀ R₁ μ_in r = μ_in r - shellAsymptoticShift M_in L₀ R₁ := by
  rw [addShellMu_def, ite_eq_left hr]

theorem addShellMu_eq_shell {M_in L₀ R₁ : ℝ} {μ_in : ℝ → ℝ} {r : ℝ}
    (h1 : innerShellRadius M_in L₀ < r) (h2 : r ≤ R₁) :
    addShellMu M_in L₀ R₁ μ_in r = shellMuSol M_in L₀ r - shellAsymptoticShift M_in L₀ R₁ := by
  rw [addShellMu_def, ite_eq_right (not_le.mpr h1), ite_eq_left h2]

theorem addShellMu_eq_right {M_in L₀ R₁ : ℝ} {μ_in : ℝ → ℝ} {r : ℝ}
    (h1 : innerShellRadius M_in L₀ < R₁) (hr : R₁ ≤ r) :
    addShellMu M_in L₀ R₁ μ_in r = schwarzschildMu (shellMassSol M_in L₀ R₁) r := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · rw [addShellMu_eq_shell h1 le_rfl, shellAsymptoticShift_def]
    ring
  · rw [addShellMu_def, ite_eq_right (not_le.mpr (lt_trans h1 hgt)), ite_eq_right (not_le.mpr hgt)]

theorem addShellLam_eq_left {M_in L₀ R₁ : ℝ} {lam_in : ℝ → ℝ} {r : ℝ}
    (hr : r ≤ innerShellRadius M_in L₀) : addShellLam M_in L₀ R₁ lam_in r = lam_in r := by
  rw [addShellLam_def, ite_eq_left hr]

theorem addShellLam_eq_shell {M_in L₀ R₁ : ℝ} {lam_in : ℝ → ℝ} {r : ℝ}
    (h1 : innerShellRadius M_in L₀ < r) (h2 : r ≤ R₁) :
    addShellLam M_in L₀ R₁ lam_in r = shellLamSol M_in L₀ r := by
  rw [addShellLam_def, ite_eq_right (not_le.mpr h1), ite_eq_left h2]

theorem addShellLam_eq_right {M_in L₀ R₁ : ℝ} {lam_in : ℝ → ℝ} {r : ℝ}
    (h1 : innerShellRadius M_in L₀ < R₁) (hr : R₁ ≤ r) :
    addShellLam M_in L₀ R₁ lam_in r = schwarzschildLam (shellMassSol M_in L₀ R₁) r := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · rw [addShellLam_eq_shell h1 le_rfl, shellLamSol_def, schwarzschildLam_def]
  · rw [addShellLam_def, ite_eq_right (not_le.mpr (lt_trans h1 hgt)),
      ite_eq_right (not_le.mpr hgt)]

theorem addShellDist_eq_left {M_in L₀ R₁ : ℝ} {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    {r : ℝ} (hr : r < innerShellRadius M_in L₀) (w L : ℝ) :
    addShellDist M_in L₀ R₁ μ_in f_in r w L = f_in r w L := by
  rw [addShellDist_def, ite_eq_right (fun h ↦ not_le.mpr hr h.1), add_zero]

theorem addShellDist_nonneg {M_in L₀ R₁ : ℝ} {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    {r w L : ℝ} (hf : 0 ≤ f_in r w L) : 0 ≤ addShellDist M_in L₀ R₁ μ_in f_in r w L := by
  rw [addShellDist_def]
  split_ifs
  · exact add_nonneg hf (polytropicAnsatz_nonneg _ _ _ _ _ _)
  · linarith

end AddShellDefs

end Papers.arxiv_2102_08170

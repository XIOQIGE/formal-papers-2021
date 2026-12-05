module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_00073.DiracEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Cylinder Reparameterization and `L²` Bound-State Criteria

This module formalizes Section 2.5 and the `L²` characterization of separated bound states from
Kiessling, Ling, and Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

1. **Cylinder time reparameterizations**: `thetaOfTau τ = 2 * arctan (exp τ)` (with inverse
   `tauOfTheta`) and `xiOfTau τ = arctan τ`, establishing exact ODE equivalences
   `pruferTheta_iff_dynsysTh` (`(2.25) ↔ (2.27)`) and `pruferOm_iff_dynsysOm` (`(2.23) ↔ (2.29)`).
2. **`L²` bound states**: `IsSeparatedBoundState`, equivalence between `(u, v) ∈ L²(ℝ)` /
   `(S₁, S₂) ∈ L²((0, π))` and `R ∈ L²(ℝ)` / `S ∈ L²((0, π))`, and exponential `L²(ℝ)` decay
   (`memLp_of_tendsto_rad_saddles`) when `Ω(r)` approaches the saddles `s⁻_E` at `-∞` and `s⁺_E`
   at `+∞` for `E ∈ (0, 1)`.

## Main declarations

* `thetaOfTau`, `tauOfTheta`, `pruferTheta_iff_dynsysTh`.
* `xiOfTau`, `pruferOm_iff_dynsysOm`.
* `IsSeparatedBoundState`, `memLp_two_rad_uv_iff`, `memLp_two_ang_S12_iff`,
  `memLp_of_tendsto_rad_saddles`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 2.3–2.5:
  eqs. `(2.22)`, `(2.27)` (`\label{dynsysTh}`), `(2.29)` (`\label{dynsysOm}`).

## Formalization notes

* At `Draft3.tex:647`, the angular Hilbert space is described as
  `(L^2((0,\pi), \sin\theta d\theta))^2`; after absorbing the spinor weight factor in
  `\hat{\Psi} = \mathfrak{D}^{-1}\Psi`, `T_ang` is formally symmetric in unweighted
  `(L^2((0,\pi), d\theta))^2`, which is the measure matching `S(\theta) \asymp \theta^{|\kappa|}`
  vs. `\theta^{-|\kappa|}` for all half-integers `|\kappa| \ge 1/2`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Reparameterization onto `Θ` and `Ω` Cylinder Flows -/

/-- Exact base flow `θ(τ) = 2 arctan(e^τ)` solving `dθ/dτ = sin θ` on `ℝ` with `θ(0) = π / 2`,
`θ(-∞) = 0`, and `θ(+∞) = π`. -/
def thetaOfTau (τ : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp τ)

lemma thetaOfTau_def (τ : ℝ) : thetaOfTau τ = 2 * Real.arctan (Real.exp τ) := rfl

lemma thetaOfTau_zero : thetaOfTau 0 = Real.pi / 2 := by
  simp [thetaOfTau, Real.arctan_one]
  ring

lemma thetaOfTau_pos (τ : ℝ) : 0 < thetaOfTau τ := by
  rw [thetaOfTau]
  exact mul_pos two_pos (Real.arctan_pos.mpr (Real.exp_pos τ))

lemma thetaOfTau_lt_pi (τ : ℝ) : thetaOfTau τ < Real.pi := by
  rw [thetaOfTau]
  linarith [Real.arctan_lt_pi_div_two (Real.exp τ)]

lemma thetaOfTau_mem_Ioo (τ : ℝ) : thetaOfTau τ ∈ Set.Ioo 0 Real.pi :=
  ⟨thetaOfTau_pos τ, thetaOfTau_lt_pi τ⟩

lemma sin_thetaOfTau (τ : ℝ) : Real.sin (thetaOfTau τ) = 2 * Real.exp τ / (1 + Real.exp τ ^ 2) := by
  rw [thetaOfTau, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hsq : Real.sqrt (1 + Real.exp τ ^ 2) ^ 2 = 1 + Real.exp τ ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : Real.sqrt (1 + Real.exp τ ^ 2) ≠ 0 := by positivity
  field_simp [h1]
  rw [hsq]

lemma cos_thetaOfTau (τ : ℝ) :
    Real.cos (thetaOfTau τ) = (1 - Real.exp τ ^ 2) / (1 + Real.exp τ ^ 2) := by
  rw [thetaOfTau, Real.cos_two_mul, Real.cos_arctan]
  have hsq : Real.sqrt (1 + Real.exp τ ^ 2) ^ 2 = 1 + Real.exp τ ^ 2 := Real.sq_sqrt (by positivity)
  have hne : 1 + Real.exp τ ^ 2 ≠ 0 := by positivity
  rw [div_pow, one_pow, hsq]
  field_simp [hne]
  ring

lemma hasDerivAt_thetaOfTau (τ : ℝ) : HasDerivAt thetaOfTau (Real.sin (thetaOfTau τ)) τ := by
  have h1 : HasDerivAt (fun t ↦ Real.arctan (Real.exp t))
      (1 / (1 + Real.exp τ ^ 2) * Real.exp τ) τ :=
    (Real.hasDerivAt_arctan _).comp τ (Real.hasDerivAt_exp τ)
  have h2 := h1.const_mul 2
  refine h2.congr_deriv ?_
  rw [sin_thetaOfTau]
  ring

lemma strictMono_thetaOfTau : StrictMono thetaOfTau := by
  intro t₁ t₂ ht
  rw [thetaOfTau, thetaOfTau]
  exact mul_lt_mul_of_pos_left (Real.arctan_strictMono (Real.exp_lt_exp.mpr ht)) two_pos

lemma tendsto_thetaOfTau_atBot : Tendsto thetaOfTau atBot (𝓝 0) := by
  have h0 : (0 : ℝ) = 2 * Real.arctan 0 := by simp
  rw [h0]
  exact ((Real.continuous_arctan.continuousAt.tendsto).comp Real.tendsto_exp_atBot).const_mul 2

lemma tendsto_thetaOfTau_atTop : Tendsto thetaOfTau atTop (𝓝 Real.pi) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
  have h2 : Tendsto (fun x ↦ 2 * Real.arctan (Real.exp x)) atTop (𝓝 Real.pi) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using h.const_mul 2
  exact h2

/-- Inverse of `thetaOfTau` on `(0, π)`: `τ(θ) = ln(tan(θ/2))`. -/
def tauOfTheta (θ : ℝ) : ℝ :=
  Real.log (Real.tan (θ / 2))

lemma tauOfTheta_def (θ : ℝ) : tauOfTheta θ = Real.log (Real.tan (θ / 2)) := rfl

lemma thetaOfTau_tauOfTheta {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    thetaOfTau (tauOfTheta θ) = θ := by
  have hhalf : θ / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have htan : 0 < Real.tan (θ / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two hhalf.1 hhalf.2
  rw [thetaOfTau, tauOfTheta, Real.exp_log htan, Real.arctan_tan] <;> linarith [hhalf.1, hhalf.2]

lemma tauOfTheta_thetaOfTau (τ : ℝ) : tauOfTheta (thetaOfTau τ) = τ := by
  have hhalf : Real.arctan (Real.exp τ) ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (Real.exp_pos τ), Real.arctan_lt_pi_div_two (Real.exp τ)⟩
  rw [tauOfTheta, thetaOfTau, show 2 * Real.arctan (Real.exp τ) / 2 = Real.arctan (Real.exp τ) by
    ring, Real.tan_arctan, Real.log_exp]

lemma hasDerivAt_tauOfTheta {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt tauOfTheta (1 / Real.sin θ) θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : θ / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hhalf.1], hhalf.2⟩).ne'
  have hsin_h : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hhalf.1 (by linarith [hhalf.2])).ne'
  have htan_ne : Real.tan (θ / 2) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two hhalf.1 hhalf.2).ne'
  have hd_half : HasDerivAt (fun x ↦ x / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have hd_tan : HasDerivAt (fun x ↦ Real.tan (x / 2)) (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) θ :=
    HasDerivAt.comp θ (Real.hasDerivAt_tan hcos) hd_half
  have hd_log := hd_tan.log htan_ne
  refine hd_log.congr_deriv ?_
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  rw [Real.tan_eq_sin_div_cos, hsin2]
  field_simp [hcos, hsin_h]

/-- Differential equation equivalence between `(2.25)` (`pruferThetaRHS`) on `(0, π)` and the
`Θ`-cylinder system `dynsysTh` (`thetaFieldRHS`) along `θ(τ) = thetaOfTau τ`. -/
theorem pruferTheta_iff_dynsysTh {E κ a lam : ℝ} {Θ : ℝ → ℝ} :
    (∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivAt Θ (pruferThetaRHS E κ a 1 lam θ (Θ θ)) θ) ↔
      (∀ τ : ℝ, HasDerivAt (fun t ↦ Θ (thetaOfTau t))
        (thetaFieldRHS a E κ lam (thetaOfTau τ) (Θ (thetaOfTau τ))) τ) := by
  constructor
  · intro hΘ τ
    have hmem := thetaOfTau_mem_Ioo τ
    have hsin : Real.sin (thetaOfTau τ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2).ne'
    have hc := (hΘ (thetaOfTau τ) hmem).comp τ (hasDerivAt_thetaOfTau τ)
    refine hc.congr_deriv ?_
    rw [pruferThetaRHS_eq_thetaFieldRHS_div hsin, div_mul_cancel₀ _ hsin]
  · intro hτ θ hθ
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have hc := (hτ (tauOfTheta θ)).comp θ (hasDerivAt_tauOfTheta hθ)
    have heq : (fun x ↦ Θ (thetaOfTau (tauOfTheta x))) =ᶠ[𝓝 θ] Θ := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx
      rw [thetaOfTau_tauOfTheta hx]
    have hc' := hc.congr_of_eventuallyEq heq.symm
    refine hc'.congr_deriv ?_
    rw [thetaOfTau_tauOfTheta hθ, pruferThetaRHS_eq_thetaFieldRHS_div hsin]
    ring

/-- Exact base flow `ξ(τ) = arctan τ` solving `dξ/dτ = cos² ξ` on `ℝ` with `ξ(0) = 0`,
`ξ(-∞) = -π/2`, and `ξ(+∞) = π/2`. -/
def xiOfTau (τ : ℝ) : ℝ :=
  Real.arctan τ

lemma xiOfTau_def (τ : ℝ) : xiOfTau τ = Real.arctan τ := rfl

lemma xiOfTau_zero : xiOfTau 0 = 0 := Real.arctan_zero

lemma xiOfTau_mem_Ioo (τ : ℝ) : xiOfTau τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨Real.neg_pi_div_two_lt_arctan τ, Real.arctan_lt_pi_div_two τ⟩

lemma hasDerivAt_xiOfTau (τ : ℝ) : HasDerivAt xiOfTau (Real.cos (xiOfTau τ) ^ 2) τ := by
  have hcos := Real.cos_arctan τ
  have hsq : Real.cos (xiOfTau τ) ^ 2 = (1 + τ ^ 2)⁻¹ := by
    rw [xiOfTau, hcos, div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]
  rw [hsq]
  change HasDerivAt Real.arctan (1 + τ ^ 2)⁻¹ τ
  exact Real.hasDerivAt_arctan' τ

lemma strictMono_xiOfTau : StrictMono xiOfTau :=
  fun _ _ h ↦ Real.arctan_strictMono h

lemma tendsto_xiOfTau_atBot : Tendsto xiOfTau atBot (𝓝 (-(Real.pi / 2))) :=
  Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds

lemma tendsto_xiOfTau_atTop : Tendsto xiOfTau atTop (𝓝 (Real.pi / 2)) :=
  Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds

/-- Differential equation equivalence between `(2.23)` (`pruferOmRHS`) for `r = a * τ` (`a > 0`)
and the `Ω`-cylinder system `dynsysOm` (`omegaFieldRHS`) along `ξ(τ) = arctan τ`. -/
theorem pruferOm_iff_dynsysOm {E κ γ a lam : ℝ} (ha : 0 < a) {Ω : ℝ → ℝ} :
    (∀ r : ℝ, HasDerivAt Ω (pruferOmRHS E κ γ a 1 lam r (Ω r)) r) ↔
      (∀ τ : ℝ, HasDerivAt (fun t ↦ Ω (a * t))
        (omegaFieldRHS a γ κ lam E (xiOfTau τ) (Ω (a * τ))) τ) := by
  constructor
  · intro hΩ τ
    have hd_mul : HasDerivAt (fun t ↦ a * t) a τ := by
      simpa using (hasDerivAt_id τ).const_mul a
    have hc := (hΩ (a * τ)).comp τ hd_mul
    refine hc.congr_deriv ?_
    rw [mul_comm _ a, pruferOmRHS_eq_omegaFieldRHS_div ha]
    dsimp only [xiOfTau]
  · intro hτ r
    have hd_div : HasDerivAt (fun x ↦ x / a) (1 / a) r := (hasDerivAt_id r).div_const a
    have hc := (hτ (r / a)).comp r hd_div
    have heq : Ω =ᶠ[𝓝 r] (fun t ↦ Ω (a * t)) ∘ (fun x ↦ x / a) :=
      Eventually.of_forall fun x ↦ by dsimp; rw [mul_div_cancel₀ _ ha.ne']
    have hc' := hc.congr_of_eventuallyEq heq
    refine hc'.congr_deriv ?_
    have hlink := pruferOmRHS_eq_omegaFieldRHS_div ha E κ γ lam (r / a) (Ω r)
    rw [mul_div_cancel₀ _ ha.ne'] at hlink
    dsimp only [xiOfTau]
    rw [mul_div_cancel₀ _ ha.ne', ← hlink]
    field_simp [ha.ne']

/-! ### 2. `L²` Bound States and Exponential Decay from Radial Saddles -/

/-- A separated bound state `(R, Ω, S, Θ)` of Chandrasekhar form `(2.22)` (`ontology`) constructed
from `C¹` solutions of `(2.23)`–`(2.26)` (`eq:Om`–`eq:S`) with `R > 0`, `S > 0`, and square
integrable amplitudes `u, v ∈ L²(ℝ, dr)` and `S₁, S₂ ∈ L²((0, π), dθ)`. -/
structure IsSeparatedBoundState (E κ γ a lam : ℝ) (R Ω S Θ : ℝ → ℝ) : Prop where
  /-- `R` is strictly positive on `ℝ`. -/
  R_pos : ∀ r : ℝ, 0 < R r
  /-- `S` is strictly positive on `(0, π)`. -/
  S_pos : ∀ θ ∈ Set.Ioo 0 Real.pi, 0 < S θ
  /-- `Ω` solves the Prüfer radial angle ODE `(2.23)`. -/
  om_deriv : ∀ r : ℝ, HasDerivAt Ω (pruferOmRHS E κ γ a 1 lam r (Ω r)) r
  /-- `R` solves the Prüfer radial amplitude ODE `(2.24)`. -/
  R_deriv : ∀ r : ℝ, HasDerivAt (fun x ↦ Real.log (R x)) (pruferRRHS a 1 lam r (Ω r)) r
  /-- `Θ` solves the Prüfer angular angle ODE `(2.25)`. -/
  th_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi, HasDerivAt Θ (pruferThetaRHS E κ a 1 lam θ (Θ θ)) θ
  /-- `S` solves the Prüfer angular amplitude ODE `(2.26)`. -/
  S_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
    HasDerivAt (fun x ↦ Real.log (S x)) (pruferSRHS E κ a 1 θ (Θ θ)) θ
  /-- Radial amplitude `R` belongs to `L²(ℝ, dr)` (equivalently `u, v ∈ L²(ℝ, dr)`). -/
  R_memLp : MemLp R 2 volume
  /-- Angular amplitude `S` belongs to `L²((0, π), dθ)` (equivalently `S₁, S₂ ∈ L²((0, π), dθ)`). -/
  S_memLp : MemLp S 2 (volume.restrict (Set.Ioo 0 Real.pi))

lemma memLp_two_rad_uv_iff {R Ω : ℝ → ℝ} (hR : AEStronglyMeasurable R volume)
    (hΩ : Measurable Ω) :
    (MemLp (fun r ↦ Real.sqrt 2 * R r * Real.cos (Ω r / 2)) 2 volume ∧
      MemLp (fun r ↦ Real.sqrt 2 * R r * Real.sin (Ω r / 2)) 2 volume) ↔
      MemLp R 2 volume := by
  have hcos : Measurable (fun r ↦ Real.cos (Ω r / 2)) :=
    Real.continuous_cos.measurable.comp (hΩ.div_const 2)
  have hsin : Measurable (fun r ↦ Real.sin (Ω r / 2)) :=
    Real.continuous_sin.measurable.comp (hΩ.div_const 2)
  constructor
  · rintro ⟨hu, hv⟩
    refine (hu.norm.add hv.norm).mono hR (ae_of_all _ fun r ↦ ?_)
    have hcs : Real.cos (Ω r / 2) ^ 2 + Real.sin (Ω r / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hle : 1 ≤ |Real.cos (Ω r / 2)| + |Real.sin (Ω r / 2)| := by
      nlinarith [sq_abs (Real.cos (Ω r / 2)), sq_abs (Real.sin (Ω r / 2)),
        abs_nonneg (Real.cos (Ω r / 2)), abs_nonneg (Real.sin (Ω r / 2))]
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hpt : ‖R r‖ ≤
        ‖Real.sqrt 2 * R r * Real.cos (Ω r / 2)‖ + ‖Real.sqrt 2 * R r * Real.sin (Ω r / 2)‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg 2)]
      nlinarith [abs_nonneg (R r), mul_nonneg (abs_nonneg (R r)) (Real.sqrt_nonneg 2)]
    have hnn : 0 ≤
        ‖Real.sqrt 2 * R r * Real.cos (Ω r / 2)‖ + ‖Real.sqrt 2 * R r * Real.sin (Ω r / 2)‖ :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg hnn]
    exact hpt
  · intro hR_lp
    refine ⟨?_, ?_⟩
    · refine ((hR_lp.const_mul (Real.sqrt 2)).mono
        ((hR.const_mul _).mul hcos.aestronglyMeasurable) (ae_of_all _ fun r ↦ ?_))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    · refine ((hR_lp.const_mul (Real.sqrt 2)).mono
        ((hR.const_mul _).mul hsin.aestronglyMeasurable) (ae_of_all _ fun r ↦ ?_))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

lemma memLp_two_ang_S12_iff {S Θ : ℝ → ℝ}
    (hS : AEStronglyMeasurable S (volume.restrict (Set.Ioo 0 Real.pi)))
    (hΘ : Measurable Θ) :
    (MemLp (fun θ ↦ S θ * Real.cos (Θ θ / 2)) 2 (volume.restrict (Set.Ioo 0 Real.pi)) ∧
      MemLp (fun θ ↦ S θ * Real.sin (Θ θ / 2)) 2 (volume.restrict (Set.Ioo 0 Real.pi))) ↔
      MemLp S 2 (volume.restrict (Set.Ioo 0 Real.pi)) := by
  have hcos : Measurable (fun θ ↦ Real.cos (Θ θ / 2)) :=
    Real.continuous_cos.measurable.comp (hΘ.div_const 2)
  have hsin : Measurable (fun θ ↦ Real.sin (Θ θ / 2)) :=
    Real.continuous_sin.measurable.comp (hΘ.div_const 2)
  constructor
  · rintro ⟨h1, h2⟩
    refine (h1.norm.add h2.norm).mono hS (ae_of_all _ fun θ ↦ ?_)
    have hcs : Real.cos (Θ θ / 2) ^ 2 + Real.sin (Θ θ / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hle : 1 ≤ |Real.cos (Θ θ / 2)| + |Real.sin (Θ θ / 2)| := by
      nlinarith [sq_abs (Real.cos (Θ θ / 2)), sq_abs (Real.sin (Θ θ / 2)),
        abs_nonneg (Real.cos (Θ θ / 2)), abs_nonneg (Real.sin (Θ θ / 2))]
    have hpt : ‖S θ‖ ≤ ‖S θ * Real.cos (Θ θ / 2)‖ + ‖S θ * Real.sin (Θ θ / 2)‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      nlinarith [abs_nonneg (S θ)]
    have hnn : 0 ≤ ‖S θ * Real.cos (Θ θ / 2)‖ + ‖S θ * Real.sin (Θ θ / 2)‖ :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg hnn]
    exact hpt
  · intro hS_lp
    refine ⟨?_, ?_⟩
    · refine (hS_lp.mono (hS.mul hcos.aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · refine (hS_lp.mono (hS.mul hsin.aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma tendsto_r_div_varpi_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r ↦ r / varpi a r) atTop (𝓝 1) := by
  have h1 : (fun r : ℝ ↦ (1 + (a / r) ^ 2)⁻¹) =ᶠ[atTop] (fun r ↦ (r / varpi a r) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hw : varpi a r ≠ 0 := varpi_ne_zero ha.ne' r
    rw [div_pow, div_pow, sq_varpi]
    field_simp [hr.ne', hw]
  have hsq : Tendsto (fun r : ℝ ↦ (r / varpi a r) ^ 2) atTop (𝓝 1) := by
    refine Tendsto.congr' h1 ?_
    have hinv : Tendsto (fun r : ℝ ↦ 1 + (a / r) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop tendsto_id).pow 2)
    simpa using hinv.inv₀ (by norm_num)
  have hpos : ∀ᶠ r in atTop, 0 ≤ r / varpi a r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg hr.le (varpi_pos ha.ne' r).le
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  simp only [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hpos] with r hr
  exact Real.sqrt_sq hr

private lemma tendsto_r_div_varpi_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r ↦ r / varpi a r) atBot (𝓝 (-1)) := by
  have hodd : (fun r ↦ r / varpi a r) = fun r ↦ -((-r) / varpi a (-r)) := by
    ext r
    simp only [varpi_def, neg_sq]
    ring
  rw [hodd]
  exact ((tendsto_r_div_varpi_atTop ha).comp tendsto_neg_atBot_atTop).neg

private lemma tendsto_const_div_varpi_atTop {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun r ↦ c / varpi a r) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0, fun r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := (le_max_right b 0).trans hr
  calc
    b ≤ r := (le_max_left b 0).trans hr
    _ = |r| := (abs_of_nonneg hr0).symm
    _ ≤ varpi a r := (abs_r_lt_varpi ha.ne' r).le

private lemma tendsto_const_div_varpi_atBot {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun r ↦ c / varpi a r) atBot (𝓝 0) := by
  have heq : (fun r ↦ c / varpi a r) = fun r ↦ c / varpi a (-r) := by
    ext r; simp [varpi_def]
  rw [heq]
  exact (tendsto_const_div_varpi_atTop ha c).comp tendsto_neg_atBot_atTop

/-- If a positive solution `R` of `(2.24)` approaches the saddle equilibria `s⁻_E` (`-π + arccos E`
mod `2π`) at `-∞` and `s⁺_E` (`-arccos E` mod `2π`) at `+∞` for `E ∈ (0, 1)`, then `R` decays
exponentially at both ends and belongs to `L²(ℝ, dr)`. -/
theorem memLp_of_tendsto_rad_saddles {E a lam : ℝ} (ha : 0 < a) (hE0 : 0 < E) (hE1 : E < 1)
    {R Ω : ℝ → ℝ} (hRpos : ∀ r, 0 < R r)
    (hR : ∀ r, HasDerivAt (fun x ↦ Real.log (R x)) (pruferRRHS a 1 lam r (Ω r)) r)
    {kMinus kPlus : ℤ}
    (hBot : Tendsto Ω atBot (𝓝 (-Real.pi + Real.arccos E + 2 * Real.pi * kMinus)))
    (hTop : Tendsto Ω atTop (𝓝 (-Real.arccos E + 2 * Real.pi * kPlus))) :
    MemLp R 2 volume := by
  have hRcont : Continuous R := by
    have hlog : Continuous (fun r ↦ Real.log (R r)) :=
      continuous_iff_continuousAt.mpr fun r ↦ (hR r).continuousAt
    refine Real.continuous_exp.comp hlog |>.congr fun r ↦ ?_
    exact Real.exp_log (hRpos r)
  have hsq_pos : 0 < Real.sqrt (1 - E ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsin_top : Real.sin (-Real.arccos E + 2 * Real.pi * kPlus) = -Real.sqrt (1 - E ^ 2) := by
    rw [show -Real.arccos E + 2 * Real.pi * kPlus = -Real.arccos E + kPlus * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_arccos]
  have hsin_bot : Real.sin (-Real.pi + Real.arccos E + 2 * Real.pi * kMinus) =
      -Real.sqrt (1 - E ^ 2) := by
    rw [show -Real.pi + Real.arccos E + 2 * Real.pi * kMinus =
        (-Real.pi + Real.arccos E) + kMinus * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, show -Real.pi + Real.arccos E = -(Real.pi - Real.arccos E) by
        ring, Real.sin_neg, Real.sin_pi_sub, Real.sin_arccos]
  have htend_top : Tendsto (fun r ↦ pruferRRHS a 1 lam r (Ω r)) atTop
      (𝓝 (-Real.sqrt (1 - E ^ 2))) := by
    have hsin_lim : Tendsto (fun r ↦ Real.sin (Ω r)) atTop (𝓝 (-Real.sqrt (1 - E ^ 2))) := by
      rw [← hsin_top]
      exact Real.continuous_sin.continuousAt.tendsto.comp hTop
    have hcos_lim : Tendsto (fun r ↦ Real.cos (Ω r)) atTop
        (𝓝 (Real.cos (-Real.arccos E + 2 * Real.pi * kPlus))) :=
      Real.continuous_cos.continuousAt.tendsto.comp hTop
    have h1 := ((tendsto_r_div_varpi_atTop ha).mul hsin_lim).sub
      ((tendsto_const_div_varpi_atTop ha lam).mul hcos_lim)
    simp only [pruferRRHS_def, one_mul]
    simpa using h1
  have htend_bot : Tendsto (fun r ↦ pruferRRHS a 1 lam r (Ω r)) atBot
      (𝓝 (Real.sqrt (1 - E ^ 2))) := by
    have hsin_lim : Tendsto (fun r ↦ Real.sin (Ω r)) atBot (𝓝 (-Real.sqrt (1 - E ^ 2))) := by
      rw [← hsin_bot]
      exact Real.continuous_sin.continuousAt.tendsto.comp hBot
    have hcos_lim : Tendsto (fun r ↦ Real.cos (Ω r)) atBot
        (𝓝 (Real.cos (-Real.pi + Real.arccos E + 2 * Real.pi * kMinus))) :=
      Real.continuous_cos.continuousAt.tendsto.comp hBot
    have h1 := ((tendsto_r_div_varpi_atBot ha).mul hsin_lim).sub
      ((tendsto_const_div_varpi_atBot ha lam).mul hcos_lim)
    simp only [pruferRRHS_def, one_mul]
    simpa using h1
  set c : ℝ := Real.sqrt (1 - E ^ 2) / 2 with hc_def
  have hc : 0 < c := half_pos hsq_pos
  have hlt_top : -Real.sqrt (1 - E ^ 2) < -c := by rw [hc_def]; linarith
  have hlt_bot : c < Real.sqrt (1 - E ^ 2) := by rw [hc_def]; linarith
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp (htend_top.eventually (Iic_mem_nhds hlt_top))
  obtain ⟨r₀, hr₀⟩ := eventually_atBot.mp (htend_bot.eventually (Ici_mem_nhds hlt_bot))
  let B : ℝ := max r₀ r₁
  let A : ℝ := min r₀ r₁
  have hlog_bd_top : ∀ r ≥ B, Real.log (R r) ≤ Real.log (R B) - c * (r - B) := by
    intro r hr
    have hint : ∀ x ∈ Set.Icc B r, HasDerivAt (fun t ↦ Real.log (R t) + c * t)
        (pruferRRHS a 1 lam x (Ω x) + c) x := fun x _ ↦
      (hR x).add (by simpa using (hasDerivAt_id x).const_mul c)
    have hanti : AntitoneOn (fun t ↦ Real.log (R t) + c * t) (Set.Icc B r) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc B r)
        (fun x hx ↦ (hint x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hint x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx ↦ ?_)
      have hx' : x ∈ Set.Icc B r := interior_subset hx
      have hxB : r₁ ≤ x := (le_max_right r₀ r₁).trans hx'.1
      linarith [hr₁ x hxB]
    have hle := hanti ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
    linarith
  have hlog_bd_bot : ∀ r ≤ A, Real.log (R r) ≤ Real.log (R A) - c * (A - r) := by
    intro r hr
    have hint : ∀ x ∈ Set.Icc r A, HasDerivAt (fun t ↦ Real.log (R t) - c * t)
        (pruferRRHS a 1 lam x (Ω x) - c) x := fun x _ ↦
      (hR x).sub (by simpa using (hasDerivAt_id x).const_mul c)
    have hmono : MonotoneOn (fun t ↦ Real.log (R t) - c * t) (Set.Icc r A) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r A)
        (fun x hx ↦ (hint x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hint x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx ↦ ?_)
      have hx' : x ∈ Set.Icc r A := interior_subset hx
      have hxA : x ≤ r₀ := hx'.2.trans (min_le_left r₀ r₁)
      linarith [hr₀ x hxA]
    have hle := hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
    linarith
  have htop_lp : MemLp (Set.indicator (Set.Ioi B) R) 2 volume := by
    have hdom : MemLp (fun r ↦ R B * Real.exp (-c * (r - B))) 2 (volume.restrict (Set.Ioi B)) := by
      have h_int : IntegrableOn (fun r ↦ (R B * Real.exp (-c * (r - B))) ^ 2) (Set.Ioi B) := by
        have heq : (fun r ↦ (R B * Real.exp (-c * (r - B))) ^ 2) =
            fun r ↦ (R B ^ 2 * Real.exp (2 * c * B)) * Real.exp (-(2 * c) * r) := by
          ext r
          rw [mul_pow, pow_two (Real.exp (-c * (r - B))), ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [heq]
        exact (integrableOn_exp_mul_Ioi (by linarith) B).const_mul _
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      exact h_int
    have hm : MemLp R 2 (volume.restrict (Set.Ioi B)) := by
      refine hdom.mono (hRcont.aestronglyMeasurable.restrict) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun r hr ↦ ?_
      have hle : R r ≤ R B * Real.exp (-c * (r - B)) := by
        rw [← Real.exp_log (hRpos r), ← Real.exp_log (hRpos B), ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hlog_bd_top r hr.le])
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hRpos r),
        abs_of_nonneg (mul_nonneg (hRpos B).le (Real.exp_pos _).le)]
      exact hle
    exact (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hm
  have hbot_lp : MemLp (Set.indicator (Set.Iio A) R) 2 volume := by
    have hdom : MemLp (fun r ↦ R A * Real.exp (-c * (A - r))) 2 (volume.restrict (Set.Iio A)) := by
      have h_int : IntegrableOn (fun r ↦ (R A * Real.exp (-c * (A - r))) ^ 2) (Set.Iio A) := by
        have heq : (fun r ↦ (R A * Real.exp (-c * (A - r))) ^ 2) =
            fun r ↦ (R A ^ 2 * Real.exp (-(2 * c * A))) * Real.exp (2 * c * r) := by
          ext r
          rw [mul_pow, pow_two (Real.exp (-c * (A - r))), ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [heq]
        exact ((integrableOn_exp_mul_Iic (by linarith) A).mono_set Iio_subset_Iic_self).const_mul _
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      exact h_int
    have hm : MemLp R 2 (volume.restrict (Set.Iio A)) := by
      refine hdom.mono (hRcont.aestronglyMeasurable.restrict) ?_
      rw [ae_restrict_iff' measurableSet_Iio]
      refine Eventually.of_forall fun r hr ↦ ?_
      have hle : R r ≤ R A * Real.exp (-c * (A - r)) := by
        rw [← Real.exp_log (hRpos r), ← Real.exp_log (hRpos A), ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hlog_bd_bot r hr.le])
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hRpos r),
        abs_of_nonneg (mul_nonneg (hRpos A).le (Real.exp_pos _).le)]
      exact hle
    exact (memLp_indicator_iff_restrict measurableSet_Iio.nullMeasurableSet).mpr hm
  have hmid_lp : MemLp (Set.indicator (Set.Icc A B) R) 2 volume := by
    refine (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr ?_
    exact (memLp_two_iff_integrable_sq hRcont.aestronglyMeasurable.restrict).mpr
      (hRcont.pow 2).continuousOn.integrableOn_Icc
  have hsum : R = fun r ↦ Set.indicator (Set.Iio A) R r + Set.indicator (Set.Icc A B) R r +
      Set.indicator (Set.Ioi B) R r := by
    ext r
    have hAB : A ≤ B := min_le_max
    by_cases hrA : r < A
    · have h0 : r ∈ Set.Iio A := hrA
      have h1 : r ∉ Set.Icc A B := fun h ↦ not_le_of_gt hrA h.1
      have h2 : r ∉ Set.Ioi B := fun h ↦ not_le_of_gt (hrA.trans_le hAB) h.le
      simp [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · by_cases hrB : B < r
      · have h1 : r ∉ Set.Iio A := hrA
        have h2 : r ∉ Set.Icc A B := fun h ↦ not_le_of_gt hrB h.2
        have h3 : r ∈ Set.Ioi B := hrB
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3]
      · have h1 : r ∉ Set.Iio A := hrA
        have h2 : r ∈ Set.Icc A B := ⟨not_lt.mp hrA, not_lt.mp hrB⟩
        have h3 : r ∉ Set.Ioi B := hrB
        simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3]
  rw [hsum]
  exact (hbot_lp.add hmid_lp).add htop_lp

end

end Papers.arxiv_2112_00073

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.BesselKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4 (Part 1): Arctic Sea Ice Thermodynamic Plant, Gains, Observer, and Error System

This module formalizes the thermodynamic modeling, simplifying assumptions, observer gain design,
state observer equations, and plant-minus-observer error reduction from Sections 4.1–4.4 of Koga
and Krstic (`arXiv:2111.11617v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_11617.seaIceDiffusivity`, `Papers.arxiv_2111_11617.seaIceLatentCoeff`,
  `Papers.arxiv_2111_11617.seaIceAtmosphericFlux`,
  `Papers.arxiv_2111_11617.seaIceSalinityHeatCapacity`,
  `Papers.arxiv_2111_11617.seaIceSalinityConductivity`: physical coefficients and
  salinity-dependent heat capacity and thermal conductivity laws.
* `Papers.arxiv_2111_11617.IsSeaIceFullModel`: full coupled snow and saline sea-ice MU71
  free-boundary Stefan system, with concrete positive-parameter witness
  `Papers.arxiv_2111_11617.exists_nontrivial_seaIceFullModel`.
* `Papers.arxiv_2111_11617.IsSeaIceSimplifiedPlant`,
  `Papers.arxiv_2111_11617.isSeaIceSimplifiedPlant_of_fullModel`: zero-salinity simplified
  sea-ice Stefan plant and its derivation from the full MU71 model.
* `Papers.arxiv_2111_11617.IsBoundedIceThickness`,
  `Papers.arxiv_2111_11617.IsBoundedIceVelocity`: Assumptions 2 and 3 on `H(t)` and `H'(t)`.
* `Papers.arxiv_2111_11617.seaIceGainP1`–`Papers.arxiv_2111_11617.seaIceGainP4`,
  `Papers.arxiv_2111_11617.seaIceGainP4Exact`,
  `Papers.arxiv_2111_11617.seaIceGainP4_sub_exact`: observer gains (literal printed and
  exact-cancellation `p₄`).
* `Papers.arxiv_2111_11617.IsSeaIceObserver`, `Papers.arxiv_2111_11617.IsSeaIceErrorSystem`,
  `Papers.arxiv_2111_11617.isSeaIceErrorSystem_sub`: sea-ice backstepping observer driven by
  `Y₁(t) = H(t)` and `Y₂(t) = Tᵢ(0, t)`, estimation-error system, and subtraction reduction.

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`), Section 4:
  `\eqref{Ch7:scsys1}`–`\eqref{Ch7:saltcapa}`, `\eqref{Ch7:simpsys4}`,
  Assumptions `\label{Ch7:ass:Ht}`–`\label{Ch7:ass:dotH}`,
  `\eqref{Ch7:meas1}`–`\eqref{Ch7:errorsys6}`, and `\eqref{Ch7:p1gain}`–`\eqref{Ch7:p4gain}`.

## Formalization Notes

* `root.tex:849` vs `961`: printed `p₄(t)` uses `1 - λ H(t)² / (8 Dᵢ)` instead of
  `1 - λ H(t)² / (4 Dᵢ)`, differing by `-(λ² H(t)²) / (16 Dᵢ)` (`seaIceGainP4_sub_exact`).
-/

public section

noncomputable section

open Set PDE.Backstepping

namespace Papers.arxiv_2111_11617

/-! ### 1. Thermodynamic Sea-Ice Parameters and Salinity Laws -/

/-- Effective thermal diffusivity `Dᵢ = k₀ / (ρ c₀)` of pure sea ice. -/
def seaIceDiffusivity (k₀ rho c₀ : ℝ) : ℝ :=
  k₀ / (rho * c₀)

/-- Definitional unfolding of `seaIceDiffusivity`. -/
theorem seaIceDiffusivity_def (k₀ rho c₀ : ℝ) :
    seaIceDiffusivity k₀ rho c₀ = k₀ / (rho * c₀) := by rfl

/-- Latent-heat interface coupling coefficient `β = kᵢ / q`. -/
def seaIceLatentCoeff (ki q : ℝ) : ℝ :=
  ki / q

/-- Definitional unfolding of `seaIceLatentCoeff`. -/
theorem seaIceLatentCoeff_def (ki q : ℝ) :
    seaIceLatentCoeff ki q = ki / q := by rfl

/-- Total incoming atmospheric heat flux `Fₐ = (1 - α) Fᵣ + F_L + F_s + F_l`. -/
def seaIceAtmosphericFlux (alpha Fr FL Fs Fl : ℝ) : ℝ :=
  (1 - alpha) * Fr + FL + Fs + Fl

/-- Definitional unfolding of `seaIceAtmosphericFlux`. -/
theorem seaIceAtmosphericFlux_def (alpha Fr FL Fs Fl : ℝ) :
    seaIceAtmosphericFlux alpha Fr FL Fs Fl = (1 - alpha) * Fr + FL + Fs + Fl := by rfl

/-- Salinity-dependent heat capacity of sea ice `cᵢ(T, S(x)) = c₀ + γ₁ S(x) / T²`. -/
def seaIceSalinityHeatCapacity (c₀ γ₁ Sx T : ℝ) : ℝ :=
  c₀ + γ₁ * Sx / T ^ 2

/-- Definitional unfolding of `seaIceSalinityHeatCapacity`. -/
theorem seaIceSalinityHeatCapacity_def (c₀ γ₁ Sx T : ℝ) :
    seaIceSalinityHeatCapacity c₀ γ₁ Sx T = c₀ + γ₁ * Sx / T ^ 2 := by rfl

/-- Salinity-dependent thermal conductivity of sea ice `kᵢ(T, S(x)) = k₀ + γ₂ S(x) / T`. -/
def seaIceSalinityConductivity (k₀ γ₂ Sx T : ℝ) : ℝ :=
  k₀ + γ₂ * Sx / T

/-- Definitional unfolding of `seaIceSalinityConductivity`. -/
theorem seaIceSalinityConductivity_def (k₀ γ₂ Sx T : ℝ) :
    seaIceSalinityConductivity k₀ γ₂ Sx T = k₀ + γ₂ * Sx / T := by rfl

/-! ### 2. Full Coupled Snow and Saline Sea-Ice Model -/

/-- Classical solution predicate for the full coupled snow and saline sea-ice thermodynamic
Stefan model with snow thickness `h(t)`, sea-ice thickness `H(t)`, snow temperature `T_s(x, t)`,
saline sea-ice temperature `Tᵢ(x, t)`, salinity profile `S(x)`, atmospheric flux `Fₐ(t)`, and
oceanic flux `F_w(t)`. -/
structure IsSeaIceFullModel
    (rhos ks rho c₀ k₀ γ₁ γ₂ I₀ σ κi q Tm1 Tm2 kiBot : ℝ)
    (Fa Fw S h H : ℝ → ℝ)
    (Ts Ts_x Ts_xx Ts_t Ti Ti_x Ti_xx Ti_t : ℝ → ℝ → ℝ) : Prop where
  /-- Nonzero latent heat of fusion `q ≠ 0`. -/
  q_ne_zero : q ≠ 0
  /-- Strict positivity of snow thickness `h(t) > 0` for `t ≥ 0`. -/
  h_pos : ∀ t ≥ 0, 0 < h t
  /-- Strict positivity of sea-ice thickness `H(t) > 0` for `t ≥ 0`. -/
  H_pos : ∀ t ≥ 0, 0 < H t
  /-- Continuity of snow thickness `h` on `[0, ∞)`. -/
  h_cont : ContinuousOn h (Set.Ici 0)
  /-- Continuity of sea-ice thickness `H` on `[0, ∞)`. -/
  H_cont : ContinuousOn H (Set.Ici 0)
  /-- Differentiability of snow thickness `h` on `(0, ∞)`. -/
  h_diff : ∀ t > 0, DifferentiableAt ℝ h t
  /-- Differentiability of sea-ice thickness `H` on `(0, ∞)`. -/
  H_diff : ∀ t > 0, DifferentiableAt ℝ H t
  /-- Nonvanishing sea-ice temperature `Tᵢ(x, t) ≠ 0` (in Celsius) on `[0, H(t)]`. -/
  Ti_ne_zero : ∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (H t), Ti x t ≠ 0
  /-- Continuity of snow temperature `T_s` on `{(x, t) | 0 ≤ t, -h(t) ≤ x ≤ 0}`. -/
  Ts_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ts p.1 p.2)
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ -h p.2 ≤ p.1 ∧ p.1 ≤ 0}
  /-- Continuity of `T_{s,x}` on `{(x, t) | 0 < t, -h(t) ≤ x ≤ 0}`. -/
  Ts_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ts_x p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ -h p.2 ≤ p.1 ∧ p.1 ≤ 0}
  /-- Continuity of `T_{s,xx}` on `{(x, t) | 0 < t, -h(t) ≤ x ≤ 0}`. -/
  Ts_xx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ts_xx p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ -h p.2 ≤ p.1 ∧ p.1 ≤ 0}
  /-- Continuity of `T_{s,t}` on `{(x, t) | 0 < t, -h(t) ≤ x ≤ 0}`. -/
  Ts_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ts_t p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ -h p.2 ≤ p.1 ∧ p.1 ≤ 0}
  /-- Continuity of sea-ice temperature `Tᵢ` on `{(x, t) | 0 ≤ t, 0 ≤ x ≤ H(t)}`. -/
  Ti_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ti p.1 p.2)
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T_{i,x}` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  Ti_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ti_x p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T_{i,xx}` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  Ti_xx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ti_xx p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T_{i,t}` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  Ti_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ti_t p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- First spatial derivative `∂_x T_s = Ts_x` on `(-h(t), 0)` for `t > 0`. -/
  has_Ts_x : ∀ t > 0, ∀ x ∈ Set.Ioo (-h t) 0,
    HasDerivAt (fun ξ ↦ Ts ξ t) (Ts_x x t) x
  /-- Second spatial derivative `∂_x Ts_x = Ts_xx` on `(-h(t), 0)` for `t > 0`. -/
  has_Ts_xx : ∀ t > 0, ∀ x ∈ Set.Ioo (-h t) 0,
    HasDerivAt (fun ξ ↦ Ts_x ξ t) (Ts_xx x t) x
  /-- Time derivative `∂_t T_s = Ts_t` on `(-h(t), 0)` for `t > 0`. -/
  has_Ts_t : ∀ t > 0, ∀ x ∈ Set.Ioo (-h t) 0,
    HasDerivAt (fun τ ↦ Ts x τ) (Ts_t x t) t
  /-- First spatial derivative `∂_x Tᵢ = Ti_x` on `(0, H(t))` for `t > 0`. -/
  has_Ti_x : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun ξ ↦ Ti ξ t) (Ti_x x t) x
  /-- Second spatial derivative `∂_x Ti_x = Ti_xx` on `(0, H(t))` for `t > 0`. -/
  has_Ti_xx : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun ξ ↦ Ti_x ξ t) (Ti_xx x t) x
  /-- Time derivative `∂_t Tᵢ = Ti_t` on `(0, H(t))` for `t > 0`. -/
  has_Ti_t : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun τ ↦ Ti x τ) (Ti_t x t) t
  /-- Snow surface temperature does not exceed its melting point `T_m1`. -/
  snow_surface_le_melting : ∀ t > 0, Ts (-h t) t ≤ Tm1
  /-- Snow surface radiation balance in the non-melting regime `T_s(-h(t), t) < T_m1`. -/
  snow_surface_nonmelting : ∀ t > 0, Ts (-h t) t < Tm1 →
    Fa t - I₀ - σ * (Ts (-h t) t + 273) ^ 4 + ks * Ts_x (-h t) t = 0
  /-- Snow surface Stefan melting condition when `T_s(-h(t), t) = T_m1`. -/
  snow_surface_melting : ∀ t > 0, Ts (-h t) t = Tm1 →
    Fa t - I₀ - σ * (Ts (-h t) t + 273) ^ 4 + ks * Ts_x (-h t) t = -q * deriv h t
  /-- Snow heat diffusion equation on `(-h(t), 0)`. -/
  snow_pde : ∀ t > 0, ∀ x ∈ Set.Ioo (-h t) 0,
    rhos * c₀ * Ts_t x t = ks * Ts_xx x t
  /-- Snow/sea-ice interface temperature continuity `T_s(0, t) = Tᵢ(0, t)`. -/
  interface_temp_cont : ∀ t > 0, Ts 0 t = Ti 0 t
  /-- Snow/sea-ice interface heat flux continuity `k_s T_{s,x}(0, t) = k₀ T_{i,x}(0, t)`. -/
  interface_flux_cont : ∀ t > 0, ks * Ts_x 0 t = k₀ * Ti_x 0 t
  /-- Salinity-dependent sea-ice heat equation with penetrating solar radiation on `(0, H(t))`. -/
  ice_pde : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    rho * seaIceSalinityHeatCapacity c₀ γ₁ (S x) (Ti x t) * Ti_t x t =
      seaIceSalinityConductivity k₀ γ₂ (S x) (Ti x t) * Ti_xx x t +
        I₀ * κi * Real.exp (-κi * x)
  /-- Bottom sea-ice melting temperature Dirichlet boundary condition `Tᵢ(H(t), t) = T_m2`. -/
  ice_bottom_bc : ∀ t > 0, Ti (H t) t = Tm2
  /-- Ice-ocean Stefan free-boundary ODE `q H'(t) = k_i T_{i,x}(H(t), t) - F_w(t)`. -/
  ice_stefan_ode : ∀ t > 0, q * deriv H t = kiBot * Ti_x (H t) t - Fw t

/-- Physical non-vacuity witness: there exist strictly positive thermal, salinity, and radiation
parameters, a strictly positive salinity profile `S`, snow and sea-ice thickness curves
`h, H > 0`, positive atmospheric and oceanic fluxes `Fₐ, F_w`, and non-constant classical snow and
sea-ice temperature profiles solving `IsSeaIceFullModel`. -/
theorem exists_nontrivial_seaIceFullModel :
    ∃ (rhos ks rho c₀ k₀ γ₁ γ₂ I₀ σ κi q Tm1 Tm2 kiBot : ℝ)
      (Fa Fw S h H : ℝ → ℝ)
      (Ts Ts_x Ts_xx Ts_t Ti Ti_x Ti_xx Ti_t : ℝ → ℝ → ℝ),
      0 < rhos ∧ 0 < ks ∧ 0 < rho ∧ 0 < c₀ ∧ 0 < k₀ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      0 < I₀ ∧ 0 < σ ∧ 0 < κi ∧ 0 < q ∧ 0 < kiBot ∧
      (∀ t ≥ 0, 0 < Fa t ∧ 0 < Fw t) ∧
      (∀ x, 0 < S x) ∧
      (∀ t > 0, Ts_x (-h t) t ≠ 0 ∧ Ti_x (H t) t ≠ 0) ∧
      IsSeaIceFullModel rhos ks rho c₀ k₀ γ₁ γ₂ I₀ σ κi q Tm1 Tm2 kiBot
        Fa Fw S h H Ts Ts_x Ts_xx Ts_t Ti Ti_x Ti_xx Ti_t := by
  let S : ℝ → ℝ := fun x ↦ 9 / 5 - Real.exp (-1) + Real.exp (-x)
  let Ts : ℝ → ℝ → ℝ := fun x _ ↦ -(14 / 5 - Real.exp (-1)) + 2 * x
  let Ts_x : ℝ → ℝ → ℝ := fun _ _ ↦ 2
  let Ti : ℝ → ℝ → ℝ := fun x _ ↦ -(9 / 5 - Real.exp (-1) + Real.exp (-x))
  let Ti_x : ℝ → ℝ → ℝ := fun x _ ↦ Real.exp (-x)
  let Ti_xx : ℝ → ℝ → ℝ := fun x _ ↦ -Real.exp (-x)
  let Fa : ℝ → ℝ := fun _ ↦ 1 + (Ts (-1) 0 + 273) ^ 4 - 2
  let Fw : ℝ → ℝ := fun _ ↦ Real.exp (-1)
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hS_pos : ∀ x : ℝ, 0 < S x := fun x ↦ by
    have hx := Real.exp_pos (-x)
    simp only [S]
    linarith
  have hFa_pos : 0 < Fa 0 := by
    have hbase : 2 < Ts (-1) 0 + 273 := by simp only [Ts]; linarith
    have hsq : (4 : ℝ) < (Ts (-1) 0 + 273) ^ 2 := by nlinarith
    have hpow : (16 : ℝ) < (Ts (-1) 0 + 273) ^ 4 := by nlinarith
    simp only [Fa]
    linarith
  refine ⟨1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, -(1 / 10), -(9 / 5), 1,
    Fa, Fw, S, fun _ ↦ 1, fun _ ↦ 1,
    Ts, Ts_x, fun _ _ ↦ 0, fun _ _ ↦ 0, Ti, Ti_x, Ti_xx, fun _ _ ↦ 0,
    one_pos, one_pos, one_pos, one_pos, two_pos, one_pos, one_pos,
    one_pos, one_pos, one_pos, one_pos, one_pos,
    fun _ _ ↦ ⟨hFa_pos, hexp_pos⟩, hS_pos,
    fun _ _ ↦ ⟨by norm_num [Ts_x], by simp only [Ti_x]; exact hexp_pos.ne'⟩, ?_⟩
  refine
    { q_ne_zero := one_ne_zero
      h_pos := fun _ _ ↦ one_pos
      H_pos := fun _ _ ↦ one_pos
      h_cont := continuousOn_const
      H_cont := continuousOn_const
      h_diff := fun _ _ ↦ differentiableAt_const 1
      H_diff := fun _ _ ↦ differentiableAt_const 1
      Ti_ne_zero := fun _ _ x hx ↦ ?_
      Ts_cont := ?_
      Ts_x_cont := continuousOn_const
      Ts_xx_cont := continuousOn_const
      Ts_t_cont := continuousOn_const
      Ti_cont := ?_
      Ti_x_cont := ?_
      Ti_xx_cont := ?_
      Ti_t_cont := continuousOn_const
      has_Ts_x := fun t _ x _ ↦ ?_
      has_Ts_xx := fun t _ x _ ↦ by simpa only [Ts_x] using hasDerivAt_const x (2 : ℝ)
      has_Ts_t := fun t _ x _ ↦ by simpa only [Ts] using hasDerivAt_const t (Ts x 0)
      has_Ti_x := fun t _ x _ ↦ ?_
      has_Ti_xx := fun t _ x _ ↦ ?_
      has_Ti_t := fun t _ x _ ↦ by simpa only [Ti] using hasDerivAt_const t (Ti x 0)
      snow_surface_le_melting := fun _ _ ↦ by simp only [Ts]; linarith
      snow_surface_nonmelting := fun _ _ _ ↦ by simp only [Fa, Ts_x]; ring
      snow_surface_melting := fun _ _ hmelt ↦ by
        exfalso
        simp only [Ts] at hmelt
        linarith
      snow_pde := fun _ _ _ _ ↦ by ring
      interface_temp_cont := fun _ _ ↦ by simp only [Ts, Ti, neg_zero, Real.exp_zero]; ring
      interface_flux_cont := fun _ _ ↦ by simp only [Ts_x, Ti_x, neg_zero, Real.exp_zero]; ring
      ice_pde := fun _ _ x _ ↦ ?_
      ice_bottom_bc := fun _ _ ↦ by simp only [Ti]; ring
      ice_stefan_ode := fun t _ ↦ by simp only [deriv_const', Ti_x, Fw]; ring }
  · have hle : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith [hx.2])
    have hlt : Ti x 0 < 0 := by simp only [Ti]; linarith
    exact hlt.ne
  · exact (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn
  · exact (continuous_const.add (Real.continuous_exp.comp continuous_fst.neg)).neg.continuousOn
  · exact (Real.continuous_exp.comp continuous_fst.neg).continuousOn
  · exact (Real.continuous_exp.comp continuous_fst.neg).neg.continuousOn
  · have hd := ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add (-(14 / 5 - Real.exp (-1)))
    simpa only [Ts, Ts_x, id_eq, mul_one] using hd
  · have hd : HasDerivAt (fun ξ : ℝ ↦ -(9 / 5 - Real.exp (-1) + Real.exp (-ξ)))
        (Real.exp (-x)) x :=
      ((((hasDerivAt_neg x).exp).const_add (9 / 5 - Real.exp (-1))).neg).congr_deriv (by ring)
    simpa only [Ti, Ti_x] using hd
  · have hd : HasDerivAt (fun ξ : ℝ ↦ Real.exp (-ξ)) (-Real.exp (-x)) x :=
      ((hasDerivAt_neg x).exp).congr_deriv (by ring)
    simpa only [Ti_x, Ti_xx] using hd
  · have hSx : S x = -Ti x 0 := by simp only [S, Ti]; ring
    have hTi_ne : Ti x 0 ≠ 0 := by
      have hpos : 0 < S x := hS_pos x
      linarith
    have hcond : seaIceSalinityConductivity 2 1 (S x) (Ti x 0) = 1 := by
      rw [seaIceSalinityConductivity_def, hSx, one_mul, neg_div, div_self hTi_ne]
      ring
    simp only [Ti, Ti_xx, hcond]
    ring_nf

/-! ### 3. Simplified Sea-Ice Plant and Boundedness Assumptions 2 and 3 -/

/-- Classical solution predicate for the zero-salinity simplified sea-ice Stefan plant with
diffusivity `Dᵢ`, latent-heat coefficient `β`, scaled solar intensity `Ī₀`, penetration rate
`κᵢ`, bottom melting temperature `T_m2`, latent heat `q`, oceanic flux `F_w`, and sea-ice
thickness `H(t)`. -/
structure IsSeaIceSimplifiedPlant
    (Di β Ibar₀ κi Tm2 q : ℝ) (Fw H : ℝ → ℝ)
    (Ti Ti_x Ti_xx Ti_t : ℝ → ℝ → ℝ) : Prop where
  /-- Strict positivity of sea-ice thickness `H(t) > 0` for `t ≥ 0`. -/
  H_pos : ∀ t ≥ 0, 0 < H t
  /-- Continuity of sea-ice thickness `H` on `[0, ∞)`. -/
  H_cont : ContinuousOn H (Set.Ici 0)
  /-- Differentiability of sea-ice thickness `H` on `(0, ∞)`. -/
  H_diff : ∀ t > 0, DifferentiableAt ℝ H t
  /-- Continuity of `Tᵢ` on `{(x, t) | 0 ≤ t, 0 ≤ x ≤ H(t)}`. -/
  Ti_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ti p.1 p.2)
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T_{i,x}` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  Ti_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ti_x p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T_{i,xx}` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  Ti_xx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ti_xx p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T_{i,t}` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  Ti_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ti_t p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- First spatial derivative `∂_x Tᵢ = Ti_x` on `(0, H(t))` for `t > 0`. -/
  has_Ti_x : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun ξ ↦ Ti ξ t) (Ti_x x t) x
  /-- Second spatial derivative `∂_x Ti_x = Ti_xx` on `(0, H(t))` for `t > 0`. -/
  has_Ti_xx : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun ξ ↦ Ti_x ξ t) (Ti_xx x t) x
  /-- Time derivative `∂_t Tᵢ = Ti_t` on `(0, H(t))` for `t > 0`. -/
  has_Ti_t : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun τ ↦ Ti x τ) (Ti_t x t) t
  /-- Simplified sea-ice heat PDE with solar heating on `(0, H(t))`. -/
  ice_pde : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    Ti_t x t = Di * Ti_xx x t + Ibar₀ * κi * Real.exp (-κi * x)
  /-- Bottom melting temperature Dirichlet boundary condition `Tᵢ(H(t), t) = T_m2`. -/
  bottom_bc : ∀ t > 0, Ti (H t) t = Tm2
  /-- Ice-ocean Stefan ODE `H'(t) = β T_{i,x}(H(t), t) - F_w(t) / q`. -/
  ice_ode : ∀ t > 0, HasDerivAt H (β * Ti_x (H t) t - Fw t / q) t

/-- Setting salinity `S ≡ 0` in `IsSeaIceFullModel` produces a classical solution of
`IsSeaIceSimplifiedPlant` with `Dᵢ = k₀ / (ρ c₀)`, `β = kᵢ / q`, and `Ī₀ = I₀ / (ρ c₀)`. -/
theorem isSeaIceSimplifiedPlant_of_fullModel
    {rhos ks rho c₀ k₀ γ₁ γ₂ I₀ σ κi q Tm1 Tm2 kiBot : ℝ}
    {Fa Fw h H : ℝ → ℝ}
    {Ts Ts_x Ts_xx Ts_t Ti Ti_x Ti_xx Ti_t : ℝ → ℝ → ℝ}
    (hrho : rho ≠ 0) (hc₀ : c₀ ≠ 0)
    (hfull : IsSeaIceFullModel rhos ks rho c₀ k₀ γ₁ γ₂ I₀ σ κi q Tm1 Tm2 kiBot
      Fa Fw (fun _ ↦ 0) h H Ts Ts_x Ts_xx Ts_t Ti Ti_x Ti_xx Ti_t) :
    IsSeaIceSimplifiedPlant
      (seaIceDiffusivity k₀ rho c₀) (seaIceLatentCoeff kiBot q) (I₀ / (rho * c₀))
      κi Tm2 q Fw H Ti Ti_x Ti_xx Ti_t where
  H_pos := hfull.H_pos
  H_cont := hfull.H_cont
  H_diff := hfull.H_diff
  Ti_cont := hfull.Ti_cont
  Ti_x_cont := hfull.Ti_x_cont
  Ti_xx_cont := hfull.Ti_xx_cont
  Ti_t_cont := hfull.Ti_t_cont
  has_Ti_x := hfull.has_Ti_x
  has_Ti_xx := hfull.has_Ti_xx
  has_Ti_t := hfull.has_Ti_t
  ice_pde t ht x hx := by
    have hpde := hfull.ice_pde t ht x hx
    rw [seaIceSalinityHeatCapacity_def, seaIceSalinityConductivity_def] at hpde
    simp only [mul_zero, zero_div, add_zero, neg_mul] at hpde ⊢
    rw [seaIceDiffusivity_def]
    have hrc : rho * c₀ ≠ 0 := mul_ne_zero hrho hc₀
    field_simp [hrc]
    linarith [hpde]
  bottom_bc := hfull.ice_bottom_bc
  ice_ode t ht := by
    refine (hfull.H_diff t ht).hasDerivAt.congr_deriv ?_
    have hode := hfull.ice_stefan_ode t ht
    rw [seaIceLatentCoeff_def]
    have hq : q ≠ 0 := hfull.q_ne_zero
    field_simp [hq]
    linarith [hode]

/-- Bounded positive sea-ice thickness assumption (`0 < H(t) < Hbar` for all `t ≥ 0`). -/
def IsBoundedIceThickness (Hbar : ℝ) (H : ℝ → ℝ) : Prop :=
  0 < Hbar ∧ ∀ t ≥ 0, 0 < H t ∧ H t < Hbar

/-- Definitional unfolding of `IsBoundedIceThickness`. -/
theorem isBoundedIceThickness_def (Hbar : ℝ) (H : ℝ → ℝ) :
    IsBoundedIceThickness Hbar H = (0 < Hbar ∧ ∀ t ≥ 0, 0 < H t ∧ H t < Hbar) := by rfl

/-- Characterization of `IsBoundedIceThickness`. -/
@[simp]
theorem isBoundedIceThickness_iff {Hbar : ℝ} {H : ℝ → ℝ} :
    IsBoundedIceThickness Hbar H ↔ 0 < Hbar ∧ ∀ t ≥ 0, 0 < H t ∧ H t < Hbar := by rfl

/-- Bounded sea-ice interface velocity assumption: `H ∈ C([0, ∞)) ∩ C¹((0, ∞))` with
`|H'(t)| < M` for all `t > 0`. -/
def IsBoundedIceVelocity (M : ℝ) (H : ℝ → ℝ) : Prop :=
  0 < M ∧ ContinuousOn H (Set.Ici 0) ∧ ContinuousOn (deriv H) (Set.Ioi 0) ∧
    ∀ t > 0, DifferentiableAt ℝ H t ∧ |deriv H t| < M

/-- Definitional unfolding of `IsBoundedIceVelocity`. -/
theorem isBoundedIceVelocity_def (M : ℝ) (H : ℝ → ℝ) :
    IsBoundedIceVelocity M H =
      (0 < M ∧ ContinuousOn H (Set.Ici 0) ∧ ContinuousOn (deriv H) (Set.Ioi 0) ∧
        ∀ t > 0, DifferentiableAt ℝ H t ∧ |deriv H t| < M) := by rfl

/-- Characterization of `IsBoundedIceVelocity`. -/
@[simp]
theorem isBoundedIceVelocity_iff {M : ℝ} {H : ℝ → ℝ} :
    IsBoundedIceVelocity M H ↔
      0 < M ∧ ContinuousOn H (Set.Ici 0) ∧ ContinuousOn (deriv H) (Set.Ioi 0) ∧
        ∀ t > 0, DifferentiableAt ℝ H t ∧ |deriv H t| < M := by rfl

/-! ### 4. Observer Injection Gains -/

/-- Distributed observer gain `p₁(x, H)` expressed smoothly via `normalizedBesselI`. -/
def seaIceGainP1 (Di β lam c ε x Ht : ℝ) : ℝ :=
  (c * lam * x / β) * normalizedBesselI 1 ((lam / Di) * (Ht ^ 2 - x ^ 2)) +
    (ε * Ht / Di - 3 / β) * lam ^ 2 * x *
      normalizedBesselI 2 ((lam / Di) * (Ht ^ 2 - x ^ 2)) +
    (lam ^ 3 * x ^ 3 / (Di * β)) * normalizedBesselI 3 ((lam / Di) * (Ht ^ 2 - x ^ 2))

/-- Definitional unfolding of `seaIceGainP1`. -/
theorem seaIceGainP1_def (Di β lam c ε x Ht : ℝ) :
    seaIceGainP1 Di β lam c ε x Ht =
      (c * lam * x / β) * normalizedBesselI 1 ((lam / Di) * (Ht ^ 2 - x ^ 2)) +
        (ε * Ht / Di - 3 / β) * lam ^ 2 * x *
          normalizedBesselI 2 ((lam / Di) * (Ht ^ 2 - x ^ 2)) +
        (lam ^ 3 * x ^ 3 / (Di * β)) *
          normalizedBesselI 3 ((lam / Di) * (Ht ^ 2 - x ^ 2)) := by rfl

/-- The distributed observer gain `p₁(x, H)` vanishes at `x = 0`. -/
@[simp]
theorem seaIceGainP1_zero_left (Di β lam c ε Ht : ℝ) :
    seaIceGainP1 Di β lam c ε 0 Ht = 0 := by
  rw [seaIceGainP1_def]
  ring

/-- Modified Bessel representation of `p₁(x, H)` on `0 < (lam / Di) * (Ht ^ 2 - x ^ 2)`. -/
theorem seaIceGainP1_eq_besselI {Di β lam c ε x Ht : ℝ}
    (hz : 0 < (lam / Di) * (Ht ^ 2 - x ^ 2)) :
    seaIceGainP1 Di β lam c ε x Ht =
      (c * lam * x / β) *
        (Real.besselI 1 (Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2))) /
          Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2))) +
      (ε * Ht / Di - 3 / β) * lam ^ 2 * x *
        (Real.besselI 2 (Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2))) /
          Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2)) ^ 2) +
      (lam ^ 3 * x ^ 3 / (Di * β)) *
        (Real.besselI 3 (Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2))) /
          Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2)) ^ 3) := by
  set z : ℝ := Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2))
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hz
  have hz_sq : z ^ 2 = (lam / Di) * (Ht ^ 2 - x ^ 2) := Real.sq_sqrt hz.le
  rw [seaIceGainP1_def, ← hz_sq,
    normalizedBesselI_sq_eq_besselI_div 1 hz_pos,
    normalizedBesselI_sq_eq_besselI_div 2 hz_pos,
    normalizedBesselI_sq_eq_besselI_div 3 hz_pos, pow_one]
  norm_num

/-- Top-boundary observer gain `p₂ = 0`. -/
def seaIceGainP2 : ℝ := 0

/-- Definitional unfolding of `seaIceGainP2`. -/
theorem seaIceGainP2_def : seaIceGainP2 = 0 := by rfl

/-- Bottom-boundary observer gain `p₃(H) = -(λ / (2 β)) H - ε`. -/
def seaIceGainP3 (β lam ε Ht : ℝ) : ℝ := -(lam / (2 * β)) * Ht - ε

/-- Definitional unfolding of `seaIceGainP3`. -/
theorem seaIceGainP3_def (β lam ε Ht : ℝ) :
    seaIceGainP3 β lam ε Ht = -(lam / (2 * β)) * Ht - ε := by rfl

/-- Literal printed scalar observer gain `p₄(H)`. -/
def seaIceGainP4 (Di β lam c ε Ht : ℝ) : ℝ :=
  c - (lam / 2) * (1 - lam * Ht ^ 2 / (8 * Di)) + (β * lam / (2 * Di)) * ε * Ht

/-- Definitional unfolding of `seaIceGainP4`. -/
theorem seaIceGainP4_def (Di β lam c ε Ht : ℝ) :
    seaIceGainP4 Di β lam c ε Ht =
      c - (lam / 2) * (1 - lam * Ht ^ 2 / (8 * Di)) + (β * lam / (2 * Di)) * ε * Ht := by rfl

/-- Exact scalar observer gain `p₄(H)` canceling the boundary residual in the backstepping
target ODE. -/
def seaIceGainP4Exact (Di β lam c ε Ht : ℝ) : ℝ :=
  c - (lam / 2) * (1 - lam * Ht ^ 2 / (4 * Di)) + (β * lam / (2 * Di)) * ε * Ht

/-- Definitional unfolding of `seaIceGainP4Exact`. -/
theorem seaIceGainP4Exact_def (Di β lam c ε Ht : ℝ) :
    seaIceGainP4Exact Di β lam c ε Ht =
      c - (lam / 2) * (1 - lam * Ht ^ 2 / (4 * Di)) + (β * lam / (2 * Di)) * ε * Ht := by rfl

/-- Exact algebraic residual between the literal printed `p₄` gain and `seaIceGainP4Exact`. -/
theorem seaIceGainP4_sub_exact (Di β lam c ε Ht : ℝ) :
    seaIceGainP4 Di β lam c ε Ht - seaIceGainP4Exact Di β lam c ε Ht =
      -(lam ^ 2 * Ht ^ 2) / (16 * Di) := by
  rw [seaIceGainP4_def, seaIceGainP4Exact_def]
  ring

/-! ### 5. Sea-Ice Observer, Estimation Error System, and Subtraction Reduction -/

/-- Classical solution predicate for the sea-ice state observer driven by thickness measurement
`Y₁(t) = H(t)` and surface temperature measurement `Y₂(t) = Ts_surf(t)`, with distributed gain
`p₁`, boundary gains `p₂ = 0` and `p₃`, and scalar thickness-estimator gain `p₄ : ℝ → ℝ`. -/
structure IsSeaIceObserver
    (Di β lam c ε Ibar₀ κi Tm2 q : ℝ)
    (p₄ Fw H Ts_surf Hhat : ℝ → ℝ)
    (That That_x That_xx That_t : ℝ → ℝ → ℝ) : Prop where
  /-- Continuity of `T̂ᵢ` on `{(x, t) | 0 ≤ t, 0 ≤ x ≤ H(t)}`. -/
  That_cont : ContinuousOn (fun p : ℝ × ℝ ↦ That p.1 p.2)
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T̂_{i,x}` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  That_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ That_x p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T̂_{i,xx}` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  That_xx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ That_xx p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T̂_{i,t}` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  That_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ That_t p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of thickness estimate `Ĥ` on `[0, ∞)`. -/
  Hhat_cont : ContinuousOn Hhat (Set.Ici 0)
  /-- First spatial derivative `∂_x T̂ᵢ = That_x` on `(0, H(t))` for `t > 0`. -/
  has_That_x : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun ξ ↦ That ξ t) (That_x x t) x
  /-- Second spatial derivative `∂_x That_x = That_xx` on `(0, H(t))` for `t > 0`. -/
  has_That_xx : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun ξ ↦ That_x ξ t) (That_xx x t) x
  /-- Time derivative `∂_t T̂ᵢ = That_t` on `(0, H(t))` for `t > 0`. -/
  has_That_t : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun τ ↦ That x τ) (That_t x t) t
  /-- Observer interior heat PDE with output injection `-p₁(x, H(t)) (H(t) - Ĥ(t))`. -/
  obs_pde : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    That_t x t = Di * That_xx x t + Ibar₀ * κi * Real.exp (-κi * x) -
      seaIceGainP1 Di β lam c ε x (H t) * (H t - Hhat t)
  /-- Observer top Dirichlet boundary condition with gain `p₂ = 0`. -/
  obs_bc_top : ∀ t > 0,
    That 0 t = Ts_surf t - seaIceGainP2 * (H t - Hhat t)
  /-- Observer bottom Dirichlet boundary condition with gain `p₃`. -/
  obs_bc_bottom : ∀ t > 0,
    That (H t) t = Tm2 - seaIceGainP3 β lam ε (H t) * (H t - Hhat t)
  /-- Observer thickness-estimate ODE with gain `p₄`. -/
  obs_ode : ∀ t > 0,
    HasDerivAt Hhat (p₄ t * (H t - Hhat t) + β * That_x (H t) t - Fw t / q) t

/-- Classical solution predicate for the sea-ice estimation error system with distributed gain
`p₁`, boundary gains `p₂ = 0` and `p₃`, and scalar gain `p₄ : ℝ → ℝ`. -/
structure IsSeaIceErrorSystem
    (Di β lam c ε : ℝ) (p₄ H : ℝ → ℝ)
    (Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ) : Prop where
  /-- Continuity of `T̃` on `{(x, t) | 0 ≤ t, 0 ≤ x ≤ H(t)}`. -/
  Ttilde_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ttilde p.1 p.2)
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T̃_x` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  Ttilde_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ttilde_x p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T̃_{xx}` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  Ttilde_xx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ttilde_xx p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `T̃_t` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
  Ttilde_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ttilde_t p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  /-- Continuity of `H̃` on `[0, ∞)`. -/
  Htilde_cont : ContinuousOn Htilde (Set.Ici 0)
  /-- First spatial derivative `∂_x T̃ = Ttilde_x` on `(0, H(t))` for `t > 0`. -/
  has_Ttilde_x : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun ξ ↦ Ttilde ξ t) (Ttilde_x x t) x
  /-- Second spatial derivative `∂_x Ttilde_x = Ttilde_xx` on `(0, H(t))` for `t > 0`. -/
  has_Ttilde_xx : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun ξ ↦ Ttilde_x ξ t) (Ttilde_xx x t) x
  /-- Time derivative `∂_t T̃ = Ttilde_t` on `(0, H(t))` for `t > 0`. -/
  has_Ttilde_t : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    HasDerivAt (fun τ ↦ Ttilde x τ) (Ttilde_t x t) t
  /-- Estimation-error PDE `T̃_t = Dᵢ T̃_{xx} - p₁(x, H(t)) H̃(t)`. -/
  error_pde : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
    Ttilde_t x t = Di * Ttilde_xx x t - seaIceGainP1 Di β lam c ε x (H t) * Htilde t
  /-- Top Dirichlet error boundary condition `T̃(0, t) = 0`. -/
  error_bc_top : ∀ t > 0, Ttilde 0 t = 0
  /-- Bottom error boundary condition `T̃(H(t), t) = -p₃(H(t)) H̃(t)`. -/
  error_bc_bottom : ∀ t > 0, Ttilde (H t) t = -seaIceGainP3 β lam ε (H t) * Htilde t
  /-- Thickness estimation-error ODE `H̃'(t) = -p₄(t) H̃(t) - β T̃_x(H(t), t)`. -/
  error_ode : ∀ t > 0, HasDerivAt Htilde (-p₄ t * Htilde t - β * Ttilde_x (H t) t) t

/-- Characterization of `IsSeaIceErrorSystem`. -/
@[simp]
theorem isSeaIceErrorSystem_iff
    {Di β lam c ε : ℝ} {p₄ H : ℝ → ℝ}
    {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ} :
    IsSeaIceErrorSystem Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde ↔
      ContinuousOn (fun p : ℝ × ℝ ↦ Ttilde p.1 p.2)
          {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2} ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ Ttilde_x p.1 p.2)
          {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2} ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ Ttilde_xx p.1 p.2)
          {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2} ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ Ttilde_t p.1 p.2)
          {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2} ∧
        ContinuousOn Htilde (Set.Ici 0) ∧
        (∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t), HasDerivAt (fun ξ ↦ Ttilde ξ t) (Ttilde_x x t) x) ∧
        (∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t), HasDerivAt (fun ξ ↦ Ttilde_x ξ t) (Ttilde_xx x t) x) ∧
        (∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t), HasDerivAt (fun τ ↦ Ttilde x τ) (Ttilde_t x t) t) ∧
        (∀ t > 0, ∀ x ∈ Set.Ioo 0 (H t),
          Ttilde_t x t = Di * Ttilde_xx x t - seaIceGainP1 Di β lam c ε x (H t) * Htilde t) ∧
        (∀ t > 0, Ttilde 0 t = 0) ∧
        (∀ t > 0, Ttilde (H t) t = -seaIceGainP3 β lam ε (H t) * Htilde t) ∧
        (∀ t > 0, HasDerivAt Htilde (-p₄ t * Htilde t - β * Ttilde_x (H t) t) t) := by
  refine ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Plant-minus-observer reduction: for any simplified sea-ice plant `(Tᵢ, H)` and observer
`(T̂ᵢ, Ĥ)` receiving exact surface temperature measurement `Ts_surf(t) = Tᵢ(0, t)`, the
sign-reversed temperature error `T̃(x, t) := -(Tᵢ(x, t) - T̂ᵢ(x, t))` and thickness error
`H̃(t) := H(t) - Ĥ(t)` solve `IsSeaIceErrorSystem`. -/
theorem isSeaIceErrorSystem_sub
    {Di β lam c ε Ibar₀ κi Tm2 q : ℝ}
    {p₄ Fw H Ts_surf Hhat : ℝ → ℝ}
    {Ti Ti_x Ti_xx Ti_t That That_x That_xx That_t : ℝ → ℝ → ℝ}
    (hplant : IsSeaIceSimplifiedPlant Di β Ibar₀ κi Tm2 q Fw H Ti Ti_x Ti_xx Ti_t)
    (hobs : IsSeaIceObserver Di β lam c ε Ibar₀ κi Tm2 q
      p₄ Fw H Ts_surf Hhat That That_x That_xx That_t)
    (hmeas : ∀ t > 0, Ts_surf t = Ti 0 t) :
    IsSeaIceErrorSystem Di β lam c ε p₄ H
      (fun x t ↦ -(Ti x t - That x t))
      (fun x t ↦ -(Ti_x x t - That_x x t))
      (fun x t ↦ -(Ti_xx x t - That_xx x t))
      (fun x t ↦ -(Ti_t x t - That_t x t))
      (fun t ↦ H t - Hhat t) where
  Ttilde_cont := (hplant.Ti_cont.sub hobs.That_cont).neg
  Ttilde_x_cont := (hplant.Ti_x_cont.sub hobs.That_x_cont).neg
  Ttilde_xx_cont := (hplant.Ti_xx_cont.sub hobs.That_xx_cont).neg
  Ttilde_t_cont := (hplant.Ti_t_cont.sub hobs.That_t_cont).neg
  Htilde_cont := hplant.H_cont.sub hobs.Hhat_cont
  has_Ttilde_x t ht x hx := ((hplant.has_Ti_x t ht x hx).sub (hobs.has_That_x t ht x hx)).neg
  has_Ttilde_xx t ht x hx := ((hplant.has_Ti_xx t ht x hx).sub (hobs.has_That_xx t ht x hx)).neg
  has_Ttilde_t t ht x hx := ((hplant.has_Ti_t t ht x hx).sub (hobs.has_That_t t ht x hx)).neg
  error_pde t ht x hx := by
    have hp := hplant.ice_pde t ht x hx
    have ho := hobs.obs_pde t ht x hx
    linarith [hp, ho]
  error_bc_top t ht := by
    rw [hobs.obs_bc_top t ht, hmeas t ht, seaIceGainP2_def]
    ring
  error_bc_bottom t ht := by
    rw [hplant.bottom_bc t ht, hobs.obs_bc_bottom t ht]
    ring
  error_ode t ht := by
    refine ((hplant.ice_ode t ht).sub (hobs.obs_ode t ht)).congr_deriv ?_
    ring

end Papers.arxiv_2111_11617

end

end

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2105_12675.BetweenHostDefs

import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Between-Host Cholera Characteristic PDE Verification and Solution Uniqueness

This module establishes the characteristic PDE verification, mild-solution regularity, and
uniqueness theory for the size-structured between-host cholera system from Section 3.1 of Beryl
Musundi's immuno-epidemiological cholera paper (`arXiv:2105.12675v1`):

1. **Mild solution accessors and FTC differentiability**: Convenience accessors for
   `Cholera.IsBetweenHostMildSol`, continuity of `t ↦ betweenHostForce q (I t) (B t)`, boundary
   compatibility `q.g 0 * φ 0 = S₀ * betweenHostForce q φ B₀`, and differentiability of
   `(S, V, B)` within `[0, ∞)` (`Cholera.IsBetweenHostMildSol.hasDerivWithinAt_S`, `.V`, `.B`).
2. **Characteristic PDE verification and uniqueness (Proposition `\label{prop 3.1}`)**:
   `Cholera.charDensity` satisfies the transport PDE
   $\partial_t I + \partial_\omega(g(\omega) I) = -\mu_2(\omega) I$ on the initial-data region
   $t < G(\omega)$ (`Cholera.hasDerivWithinAt_charDensity_of_lt`), on the boundary-inflow region
   $G(\omega) < t$ (`Cholera.hasDerivWithinAt_charDensity_of_gt`), and globally on
   $[0, \infty) \times [0, \omega_0]$ under $C^1$ regularity and zeroth- and first-order boundary
   compatibility (`Cholera.hasDerivWithinAt_charDensity_global`). Conversely, any transport-PDE
   solution with continuous partial derivatives coincides with `Cholera.charDensity`
   (`Cholera.eq_charDensity_of_transport_pde`).
3. **Uniqueness of mild and classical solutions**: Any two mild solutions with identical admissible
   parameters and initial data coincide on `[0, ∞)` and `[0, ∞) × [0, q.ω₀]`
   (`Cholera.betweenHostMildSol_eqOn`), proved via change of variables to transit age
   $\tau = G(\omega)$ and the integral Grönwall inequality. Every classical solution with continuous
   partial derivatives is a mild solution (`Cholera.IsBetweenHostClassicalSol.isBetweenHostMildSol`)
   and hence unique (`Cholera.betweenHostClassicalSol_eqOn`).

## Main declarations

- `Cholera.IsBetweenHostMildSol.hasDerivWithinAt_S`,
  `Cholera.IsBetweenHostMildSol.hasDerivWithinAt_V`,
  `Cholera.IsBetweenHostMildSol.hasDerivWithinAt_B`,
  `Cholera.IsBetweenHostMildSol.boundary`, `Cholera.IsBetweenHostMildSol.compat`,
  `Cholera.IsBetweenHostMildSol.continuousOn_betweenHostForce`
- `Cholera.hasDerivWithinAt_charDensity_of_lt`, `Cholera.hasDerivWithinAt_charDensity_of_gt`,
  `Cholera.hasDerivWithinAt_charDensity_global`, `Cholera.eq_charDensity_of_transport_pde`
- `Cholera.betweenHostMildSol_eqOn`, `Cholera.IsBetweenHostClassicalSol.isBetweenHostMildSol`,
  `Cholera.betweenHostClassicalSol_eqOn`

## Source correspondence

- Source paper: Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and
  Within-host Dynamics of Cholera*, `arXiv:2105.12675v1`, Section 3.1.
- Characteristic PDE formula (Proposition `\label{prop 3.1}`):
  `Cholera.hasDerivWithinAt_charDensity_of_lt`, `Cholera.hasDerivWithinAt_charDensity_of_gt`,
  `Cholera.hasDerivWithinAt_charDensity_global`, `Cholera.eq_charDensity_of_transport_pde`.
- Mild and classical solution uniqueness: `Cholera.betweenHostMildSol_eqOn`,
  `Cholera.IsBetweenHostClassicalSol.isBetweenHostMildSol`, `Cholera.betweenHostClassicalSol_eqOn`.

## Formalization Notes

- Proposition `\label{prop 3.1}` of `arXiv:2105.12675v1` states the piecewise characteristic formula
  for `I(t, ω)` without explicitly listing the $C^1$ regularity hypotheses on $(\varphi, g, H)$ or
  the zeroth- and first-order boundary compatibility conditions $g(0)\varphi(0) = H(0)$ and
  $H'(0) = -g(0)(\varphi'(0)g(0) + \varphi(0)g'(0) + \mu_2(0)\varphi(0))$ required for global
  differentiability across the characteristic $t = G(\omega)$.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

/-! ## 1. Mild Solution Accessors and FTC Differentiability -/

private lemma continuousOn_Ici_of_Icc {f : ℝ → ℝ}
    (h : ∀ T ≥ (0 : ℝ), ContinuousOn f (Icc 0 T)) : ContinuousOn f (Ici 0) := by
  intro t (ht : (0 : ℝ) ≤ t)
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one t)))
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  exact (h (t + 1) (by linarith) t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin hmem

private lemma hasDerivWithinAt_integral_Ici {f F : ℝ → ℝ} {F₀ : ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hF : ∀ t ∈ Ici 0, F t = F₀ + ∫ s in (0 : ℝ)..t, f s)
    {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt F (f t) (Ici 0) t := by
  have ht0 : (0 : ℝ) ≤ t := ht
  have hsub : Icc 0 (t + 1) ⊆ Ici 0 := Icc_subset_Ici_self
  have hf_cc : ContinuousOn f (Icc 0 (t + 1)) := hf.mono hsub
  have hint : IntervalIntegrable f volume 0 t :=
    (hf_cc.mono (uIcc_of_le ht0 ▸ Icc_subset_Icc_right (lt_add_one t).le)).intervalIntegrable
  have ht_mem : t ∈ Icc 0 (t + 1) := ⟨ht0, (lt_add_one t).le⟩
  have : Fact (t ∈ Icc 0 (t + 1)) := ⟨ht_mem⟩
  have hmeas : StronglyMeasurableAtFilter f (𝓝[Icc 0 (t + 1)] t) :=
    hf_cc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hd_cc : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) (Icc 0 (t + 1)) t :=
    integral_hasDerivWithinAt_right hint hmeas (hf_cc t ht_mem)
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one t)))
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hd_ci : HasDerivWithinAt (fun u ↦ F₀ + ∫ s in (0 : ℝ)..u, f s) (f t) (Ici 0) t :=
    (hd_cc.mono_of_mem_nhdsWithin hmem).const_add F₀
  exact hd_ci.congr (fun u hu ↦ hF u hu) (hF t ht)

section MildSolAPI

variable {q : BetweenHostParams} {S₀ : ℝ} {φ : ℝ → ℝ} {V₀ B₀ : ℝ}
  {S : ℝ → ℝ} {I : ℝ → ℝ → ℝ} {V B : ℝ → ℝ}

/-- Continuity of `S` on `[0, ∞)` for a mild solution. -/
theorem IsBetweenHostMildSol.S_cont (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) :
    ContinuousOn S (Ici 0) :=
  (isBetweenHostMildSol_iff.mp h).1

/-- Continuity of `V` on `[0, ∞)` for a mild solution. -/
theorem IsBetweenHostMildSol.V_cont (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) :
    ContinuousOn V (Ici 0) :=
  (isBetweenHostMildSol_iff.mp h).2.1

/-- Continuity of `B` on `[0, ∞)` for a mild solution. -/
theorem IsBetweenHostMildSol.B_cont (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) :
    ContinuousOn B (Ici 0) :=
  (isBetweenHostMildSol_iff.mp h).2.2.1

/-- Joint continuity of `I` on `[0, ∞) × [0, q.ω₀]` for a mild solution. -/
theorem IsBetweenHostMildSol.I_cont (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) :
    ContinuousOn (Function.uncurry I) (Ici 0 ×ˢ Icc 0 q.ω₀) :=
  (isBetweenHostMildSol_iff.mp h).2.2.2.1

/-- Initial condition `S 0 = S₀` for a mild solution. -/
theorem IsBetweenHostMildSol.S_zero (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) :
    S 0 = S₀ :=
  (isBetweenHostMildSol_iff.mp h).2.2.2.2.1

/-- Initial condition `V 0 = V₀` for a mild solution. -/
theorem IsBetweenHostMildSol.V_zero (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) :
    V 0 = V₀ :=
  (isBetweenHostMildSol_iff.mp h).2.2.2.2.2.1

/-- Initial condition `B 0 = B₀` for a mild solution. -/
theorem IsBetweenHostMildSol.B_zero (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) :
    B 0 = B₀ :=
  (isBetweenHostMildSol_iff.mp h).2.2.2.2.2.2.1

/-- Initial condition `I 0 ω = φ ω` on `[0, q.ω₀]` for a mild solution. -/
theorem IsBetweenHostMildSol.I_zero (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : I 0 ω = φ ω :=
  (isBetweenHostMildSol_iff.mp h).2.2.2.2.2.2.2.1 ω hω

/-- Characteristic representation of `I` for a mild solution. -/
theorem IsBetweenHostMildSol.I_eq_charDensity (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B)
    {t ω : ℝ} (ht : t ∈ Ici 0) (hω : ω ∈ Icc 0 q.ω₀) :
    I t ω = charDensity q φ (fun s ↦ S s * betweenHostForce q (I s) (B s)) t ω :=
  (isBetweenHostMildSol_iff.mp h).2.2.2.2.2.2.2.2.1 t ht ω hω

/-- Integral equation for `S` along a mild solution. -/
theorem IsBetweenHostMildSol.S_eq_integral (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B)
    {t : ℝ} (ht : t ∈ Ici 0) :
    S t = S₀ + ∫ s in (0 : ℝ)..t,
      (q.r - q.μ₁ * S s - S s * betweenHostForce q (I s) (B s) + q.ρ * V s) :=
  (isBetweenHostMildSol_iff.mp h).2.2.2.2.2.2.2.2.2.1 t ht

/-- Integral equation for `V` along a mild solution. -/
theorem IsBetweenHostMildSol.V_eq_integral (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B)
    {t : ℝ} (ht : t ∈ Ici 0) :
    V t = V₀ + ∫ s in (0 : ℝ)..t, (q.g q.ω₀ * I s q.ω₀ - (q.ρ + q.μ₃) * V s) :=
  (isBetweenHostMildSol_iff.mp h).2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Integral equation for `B` along a mild solution. -/
theorem IsBetweenHostMildSol.B_eq_integral (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B)
    {t : ℝ} (ht : t ∈ Ici 0) :
    B t = B₀ + ∫ s in (0 : ℝ)..t,
      ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I s ω) - q.σ * B s) :=
  (isBetweenHostMildSol_iff.mp h).2.2.2.2.2.2.2.2.2.2.2 t ht

/-- Continuity of the initial profile `φ` on `[0, q.ω₀]` induced by a mild solution. -/
theorem IsBetweenHostMildSol.phi_cont (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) :
    ContinuousOn φ (Icc 0 q.ω₀) := by
  have hI0 : ContinuousOn (fun ω ↦ I 0 ω) (Icc 0 q.ω₀) :=
    h.I_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
      fun _ hω ↦ ⟨le_rfl, hω⟩
  exact hI0.congr fun ω hω ↦ (h.I_zero hω).symm

/-- Inflow boundary condition `q.g 0 * I t 0 = S t * betweenHostForce q (I t) (B t)` for `t ≥ 0`
along a mild solution. -/
theorem IsBetweenHostMildSol.boundary (hq : q.IsAdmissible)
    (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) {t : ℝ} (ht : t ∈ Ici 0) :
    q.g 0 * I t 0 = S t * betweenHostForce q (I t) (B t) := by
  rw [h.I_eq_charDensity ht ⟨le_rfl, hq.ω₀_pos.le⟩, charDensity_zero_omega hq ht]

/-- Boundary compatibility `q.g 0 * φ 0 = S₀ * betweenHostForce q φ B₀` induced by any mild
solution. -/
theorem IsBetweenHostMildSol.compat (hq : q.IsAdmissible)
    (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) :
    q.g 0 * φ 0 = S₀ * betweenHostForce q φ B₀ := by
  have hb := h.boundary hq (le_rfl : (0 : ℝ) ∈ Ici 0)
  rw [h.I_zero ⟨le_rfl, hq.ω₀_pos.le⟩, h.S_zero, h.B_zero] at hb
  have hint : (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I 0 ω) = ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * φ ω :=
    intervalIntegral.integral_congr fun ω hω ↦ by
      rw [uIcc_of_le hq.ω₀_pos.le] at hω
      rw [h.I_zero hω]
  rw [betweenHostForce_def] at hb
  rw [betweenHostForce_def, ← hint]
  exact hb

/-- Continuity of `t ↦ betweenHostForce q (I t) (B t)` on `[0, ∞)` along a mild solution. -/
theorem IsBetweenHostMildSol.continuousOn_betweenHostForce (hq : q.IsAdmissible)
    (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) :
    ContinuousOn (fun t ↦ betweenHostForce q (I t) (B t)) (Ici 0) := by
  have hPI_cont : ContinuousOn (fun t ↦ ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I t ω) (Ici 0) := by
    refine continuousOn_Ici_of_Icc fun T hT ↦ ?_
    have hF : ContinuousOn (Function.uncurry fun ω t ↦ q.P ω * I t ω)
        (Icc 0 q.ω₀ ×ˢ Icc 0 T) :=
      (hq.P_cont.comp (continuous_fst.continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc 0 T))
          fun _ hp ↦ hp.1).mul
        (h.I_cont.comp ((continuous_snd.prodMk continuous_fst).continuousOn
          (s := Icc 0 q.ω₀ ×ˢ Icc 0 T)) fun _ hp ↦ ⟨hp.2.1, hp.1⟩)
    exact intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
      ⟨le_rfl, hq.ω₀_pos.le⟩ continuousOn_const fun _ _ ↦ ⟨hq.ω₀_pos.le, le_rfl⟩
  have hfull : ContinuousOn
      (fun t ↦ q.βh * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I t ω) + q.βe * B t) (Ici 0) :=
    (continuousOn_const.mul hPI_cont).add (continuousOn_const.mul h.B_cont)
  exact hfull.congr fun t _ ↦ betweenHostForce_def q (I t) (B t)

/-- Time differentiability of `S` within `[0, ∞)` via the Fundamental Theorem of Calculus. -/
theorem IsBetweenHostMildSol.hasDerivWithinAt_S (hq : q.IsAdmissible)
    (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt S
      (q.r - q.μ₁ * S t - S t * betweenHostForce q (I t) (B t) + q.ρ * V t) (Ici 0) t := by
  have hc : ContinuousOn
      (fun s ↦ q.r - q.μ₁ * S s - S s * betweenHostForce q (I s) (B s) + q.ρ * V s) (Ici 0) :=
    (((continuousOn_const.sub (continuousOn_const.mul h.S_cont)).sub
      (h.S_cont.mul (h.continuousOn_betweenHostForce hq))).add
      (continuousOn_const.mul h.V_cont))
  exact hasDerivWithinAt_integral_Ici hc (fun s hs ↦ h.S_eq_integral hs) ht

/-- Time differentiability of `V` within `[0, ∞)` via the Fundamental Theorem of Calculus. -/
theorem IsBetweenHostMildSol.hasDerivWithinAt_V (hq : q.IsAdmissible)
    (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt V (q.g q.ω₀ * I t q.ω₀ - (q.ρ + q.μ₃) * V t) (Ici 0) t := by
  have hI_end : ContinuousOn (fun s ↦ I s q.ω₀) (Ici 0) :=
    h.I_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hs ↦ ⟨hs, hq.ω₀_pos.le, le_rfl⟩
  have hc : ContinuousOn (fun s ↦ q.g q.ω₀ * I s q.ω₀ - (q.ρ + q.μ₃) * V s) (Ici 0) :=
    (continuousOn_const.mul hI_end).sub (continuousOn_const.mul h.V_cont)
  exact hasDerivWithinAt_integral_Ici hc (fun s hs ↦ h.V_eq_integral hs) ht

/-- Time differentiability of `B` within `[0, ∞)` via the Fundamental Theorem of Calculus. -/
theorem IsBetweenHostMildSol.hasDerivWithinAt_B (hq : q.IsAdmissible)
    (h : IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt B
      ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I t ω) - q.σ * B t) (Ici 0) t := by
  have hξPI_cont : ContinuousOn (fun s ↦ ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I s ω) (Ici 0) :=
    continuousOn_Ici_of_Icc fun T hT ↦ by
      have hF : ContinuousOn (Function.uncurry fun ω s ↦ q.ξ ω * q.P ω * I s ω)
          (Icc 0 q.ω₀ ×ˢ Icc 0 T) :=
        ((hq.ξ_cont.comp (continuous_fst.continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc 0 T))
            fun _ hp ↦ hp.1).mul
          (hq.P_cont.comp (continuous_fst.continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc 0 T))
            fun _ hp ↦ hp.1)).mul
          (h.I_cont.comp ((continuous_snd.prodMk continuous_fst).continuousOn
            (s := Icc 0 q.ω₀ ×ˢ Icc 0 T)) fun _ hp ↦ ⟨hp.2.1, hp.1⟩)
      exact intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
        ⟨le_rfl, hq.ω₀_pos.le⟩ continuousOn_const fun _ _ ↦ ⟨hq.ω₀_pos.le, le_rfl⟩
  have hc : ContinuousOn
      (fun s ↦ (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I s ω) - q.σ * B s) (Ici 0) :=
    hξPI_cont.sub (continuousOn_const.mul h.B_cont)
  exact hasDerivWithinAt_integral_Ici hc (fun s hs ↦ h.B_eq_integral hs) ht

end MildSolAPI

/-! ## 2. Characteristic PDE Verification and Uniqueness (Proposition `\label{prop 3.1}`) -/

private noncomputable def muInt (q : BetweenHostParams) (ω : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ

private lemma hasDerivWithinAt_muInt {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    HasDerivWithinAt (muInt q) (q.μ₂ ω / q.g ω) (Icc 0 q.ω₀) ω := by
  have hcont : ContinuousOn (fun τ ↦ q.μ₂ τ / q.g τ) (Icc 0 q.ω₀) :=
    hq.μ₂_cont.div hq.g_cont fun _ hτ ↦ (hq.g_pos hτ).ne'
  have hint : IntervalIntegrable (fun τ ↦ q.μ₂ τ / q.g τ) volume 0 ω :=
    (hcont.mono (uIcc_subset_Icc ⟨le_rfl, hq.ω₀_pos.le⟩ hω)).intervalIntegrable
  have : Fact (ω ∈ Icc 0 q.ω₀) := ⟨hω⟩
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ q.μ₂ τ / q.g τ) (𝓝[Icc 0 q.ω₀] ω) :=
    hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ω
  exact integral_hasDerivWithinAt_right hint hmeas (hcont ω hω)

private noncomputable def charBack (q : BetweenHostParams) (t ω : ℝ) : ℝ :=
  charAgeInv q (charAge q ω - t)

private noncomputable def charInitBranch (q : BetweenHostParams) (φ : ℝ → ℝ)
    (t ω : ℝ) : ℝ :=
  φ (charBack q t ω) * (q.g (charBack q t ω) / q.g ω) *
    Real.exp (-∫ τ in (charBack q t ω)..ω, q.μ₂ τ / q.g τ)

private noncomputable def charInflowBranch (q : BetweenHostParams) (H : ℝ → ℝ)
    (t ω : ℝ) : ℝ :=
  H (t - charAge q ω) * survivalKernel q ω

private lemma charInitBranch_eq_muInt {q : BetweenHostParams} (hq : q.IsAdmissible)
    {φ : ℝ → ℝ} {t ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) (hback : charBack q t ω ∈ Icc 0 q.ω₀) :
    charInitBranch q φ t ω =
      (q.g ω)⁻¹ * (φ (charBack q t ω) * q.g (charBack q t ω) *
        Real.exp (muInt q (charBack q t ω) - muInt q ω)) := by
  have hcont : ContinuousOn (fun τ ↦ q.μ₂ τ / q.g τ) (Icc 0 q.ω₀) :=
    hq.μ₂_cont.div hq.g_cont fun _ hτ ↦ (hq.g_pos hτ).ne'
  have h0 : (0 : ℝ) ∈ Icc 0 q.ω₀ := ⟨le_rfl, hq.ω₀_pos.le⟩
  have hi1 : IntervalIntegrable (fun τ ↦ q.μ₂ τ / q.g τ) volume 0 (charBack q t ω) :=
    (hcont.mono (uIcc_subset_Icc h0 hback)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun τ ↦ q.μ₂ τ / q.g τ) volume (charBack q t ω) ω :=
    (hcont.mono (uIcc_subset_Icc hback hω)).intervalIntegrable
  have hadj := integral_add_adjacent_intervals hi1 hi2
  have hexp : -∫ τ in (charBack q t ω)..ω, q.μ₂ τ / q.g τ =
      muInt q (charBack q t ω) - muInt q ω := by
    dsimp only [muInt]; linarith
  dsimp only [charInitBranch]
  rw [hexp]
  ring

private lemma charInitBranch_eq_charInflowBranch {q : BetweenHostParams} (hq : q.IsAdmissible)
    {φ H : ℝ → ℝ} (hcompat : q.g 0 * φ 0 = H 0) {t ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀)
    (heq : t = charAge q ω) :
    charInitBranch q φ t ω = charInflowBranch q H t ω := by
  have hback0 : charBack q t ω = 0 := by
    dsimp only [charBack]; rw [heq, sub_self, charAgeInv_zero hq]
  dsimp only [charInitBranch, charInflowBranch]
  rw [hback0, heq, sub_self, ← hcompat, survivalKernel_def]
  have hg0 : q.g 0 ≠ 0 := (hq.g_pos ⟨le_rfl, hq.ω₀_pos.le⟩).ne'
  have hgω : q.g ω ≠ 0 := (hq.g_pos hω).ne'
  field_simp [hg0, hgω]

private lemma hasDerivWithinAt_charInitBranch_time {q : BetweenHostParams} (hq : q.IsAdmissible)
    {φ φ' g' : ℝ → ℝ}
    (hφ : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt φ (φ' y) (Icc 0 q.ω₀) y)
    (hg : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt q.g (g' y) (Icc 0 q.ω₀) y)
    {ω t : ℝ} (hω : ω ∈ Icc 0 q.ω₀) (ht : t ∈ Icc 0 (charAge q ω)) :
    HasDerivWithinAt (fun s ↦ charInitBranch q φ s ω)
      (charInitBranch q (fun y ↦ -(φ' y * q.g y + φ y * g' y + q.μ₂ y * φ y)) t ω)
      (Icc 0 (charAge q ω)) t := by
  let S : Set ℝ := Icc 0 (charAge q ω)
  have hGω : charAge q ω ∈ Icc 0 (maxTransitAge q) := mapsTo_charAge hq hω
  have hτ_maps : MapsTo (fun s ↦ charAge q ω - s) S (Icc 0 (maxTransitAge q)) := fun s hs ↦
    ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1).trans hGω.2⟩
  have hτ_deriv : HasDerivWithinAt (fun s ↦ charAge q ω - s) (-1) S t :=
    ((hasDerivWithinAt_id t S).const_sub (charAge q ω)).congr_deriv (by ring)
  have hback_maps : MapsTo (fun s ↦ charBack q s ω) S (Icc 0 q.ω₀) := fun s hs ↦
    charAgeInv_mem_Icc hq (hτ_maps hs)
  have hz : charBack q t ω ∈ Icc 0 q.ω₀ := hback_maps ht
  have hinv_d : HasDerivWithinAt (charAgeInv q) (q.g (charBack q t ω))
      (Icc 0 (maxTransitAge q)) (charAge q ω - t) :=
    hasDerivWithinAt_charAgeInv hq (hτ_maps ht)
  have hback_d : HasDerivWithinAt (fun s ↦ charBack q s ω) (-q.g (charBack q t ω)) S t := by
    simpa [charBack, Function.comp_def, mul_neg_one] using hinv_d.comp t hτ_deriv hτ_maps
  have hφ_d : HasDerivWithinAt (fun s ↦ φ (charBack q s ω))
      (φ' (charBack q t ω) * (-q.g (charBack q t ω))) S t :=
    (hφ _ hz).comp t hback_d hback_maps
  have hg_d : HasDerivWithinAt (fun s ↦ q.g (charBack q s ω))
      (g' (charBack q t ω) * (-q.g (charBack q t ω))) S t :=
    (hg _ hz).comp t hback_d hback_maps
  have hmu_d : HasDerivWithinAt (fun s ↦ muInt q (charBack q s ω) - muInt q ω)
      ((q.μ₂ (charBack q t ω) / q.g (charBack q t ω)) * (-q.g (charBack q t ω))) S t := by
    simpa using ((hasDerivWithinAt_muInt hq hz).comp t hback_d hback_maps).sub_const (muInt q ω)
  have hE_d : HasDerivWithinAt (fun s ↦ Real.exp (muInt q (charBack q s ω) - muInt q ω))
      ((-q.μ₂ (charBack q t ω)) * Real.exp (muInt q (charBack q t ω) - muInt q ω)) S t := by
    refine hmu_d.exp.congr_deriv ?_
    have hgz : q.g (charBack q t ω) ≠ 0 := (hq.g_pos hz).ne'
    field_simp [hgz]
  have hprod_d := ((hφ_d.mul hg_d).mul hE_d).const_mul (q.g ω)⁻¹
  have hcongr : ∀ s ∈ S, charInitBranch q φ s ω =
      (q.g ω)⁻¹ * (φ (charBack q s ω) * q.g (charBack q s ω) *
        Real.exp (muInt q (charBack q s ω) - muInt q ω)) :=
    fun s hs ↦ charInitBranch_eq_muInt hq hω (hback_maps hs)
  refine (hprod_d.congr hcongr (hcongr t ht)).congr_deriv ?_
  rw [charInitBranch_eq_muInt hq hω hz]
  simp only [Pi.mul_apply]
  ring

private lemma hasDerivWithinAt_g_mul_charInitBranch_omega {q : BetweenHostParams}
    (hq : q.IsAdmissible) {φ φ' g' : ℝ → ℝ}
    (hφ : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt φ (φ' y) (Icc 0 q.ω₀) y)
    (hg : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt q.g (g' y) (Icc 0 q.ω₀) y)
    {t ω : ℝ} (ht : 0 ≤ t) (hω : ω ∈ Icc 0 q.ω₀) (hle : t ≤ charAge q ω) :
    HasDerivWithinAt (fun y ↦ q.g y * charInitBranch q φ t y)
      (-charInitBranch q (fun y ↦ -(φ' y * q.g y + φ y * g' y + q.μ₂ y * φ y)) t ω -
        q.μ₂ ω * charInitBranch q φ t ω)
      (Icc (charAgeInv q t) q.ω₀) ω := by
  have ht_mem : t ∈ Icc 0 (maxTransitAge q) := ⟨ht, hle.trans (mapsTo_charAge hq hω).2⟩
  let ω₁ : ℝ := charAgeInv q t
  let S : Set ℝ := Icc ω₁ q.ω₀
  have hω₁_mem : ω₁ ∈ Icc 0 q.ω₀ := charAgeInv_mem_Icc hq ht_mem
  have hS_sub : S ⊆ Icc 0 q.ω₀ := Icc_subset_Icc_left hω₁_mem.1
  have hω_mem : ω ∈ S := by
    refine ⟨?_, hω.2⟩
    have := charAgeInv_charAge hq hω
    have hmono := (strictMonoOn_charAgeInv hq).monotoneOn
    simpa only [ω₁, this] using hmono ht_mem (mapsTo_charAge hq hω) hle
  have hτ_maps : MapsTo (fun y ↦ charAge q y - t) S (Icc 0 (maxTransitAge q)) := fun y hy ↦ by
    have hy0 : y ∈ Icc 0 q.ω₀ := hS_sub hy
    have hGt : t ≤ charAge q y := by
      have := (strictMonoOn_charAge hq).monotoneOn hω₁_mem hy0 hy.1
      simpa only [ω₁, charAge_charAgeInv hq ht_mem] using this
    exact ⟨sub_nonneg.mpr hGt, (sub_le_self _ ht).trans (mapsTo_charAge hq hy0).2⟩
  have hτ_deriv : HasDerivWithinAt (fun y ↦ charAge q y - t) (q.g ω)⁻¹ S ω :=
    ((hasDerivWithinAt_charAge hq hω).mono hS_sub).sub_const t
  have hback_maps : MapsTo (charBack q t) S (Icc 0 q.ω₀) := fun y hy ↦
    charAgeInv_mem_Icc hq (hτ_maps hy)
  have hz : charBack q t ω ∈ Icc 0 q.ω₀ := hback_maps hω_mem
  have hback_d : HasDerivWithinAt (charBack q t) (q.g (charBack q t ω) * (q.g ω)⁻¹) S ω :=
    (hasDerivWithinAt_charAgeInv hq (hτ_maps hω_mem)).comp ω hτ_deriv hτ_maps
  have hφ_d : HasDerivWithinAt (fun y ↦ φ (charBack q t y))
      (φ' (charBack q t ω) * (q.g (charBack q t ω) * (q.g ω)⁻¹)) S ω :=
    (hφ _ hz).comp ω hback_d hback_maps
  have hg_d : HasDerivWithinAt (fun y ↦ q.g (charBack q t y))
      (g' (charBack q t ω) * (q.g (charBack q t ω) * (q.g ω)⁻¹)) S ω :=
    (hg _ hz).comp ω hback_d hback_maps
  have hmu1_d : HasDerivWithinAt (fun y ↦ muInt q (charBack q t y))
      ((q.μ₂ (charBack q t ω) / q.g (charBack q t ω)) *
        (q.g (charBack q t ω) * (q.g ω)⁻¹)) S ω :=
    (hasDerivWithinAt_muInt hq hz).comp ω hback_d hback_maps
  have hmu2_d : HasDerivWithinAt (muInt q) (q.μ₂ ω / q.g ω) S ω :=
    (hasDerivWithinAt_muInt hq hω).mono hS_sub
  have hE_d : HasDerivWithinAt (fun y ↦ Real.exp (muInt q (charBack q t y) - muInt q y))
      ((q.μ₂ (charBack q t ω) / q.g ω - q.μ₂ ω / q.g ω) *
        Real.exp (muInt q (charBack q t ω) - muInt q ω)) S ω := by
    refine (hmu1_d.sub hmu2_d).exp.congr_deriv ?_
    have hgz : q.g (charBack q t ω) ≠ 0 := (hq.g_pos hz).ne'
    simp only [Pi.sub_apply]
    field_simp [hgz]
  have hprod_d := (hφ_d.mul hg_d).mul hE_d
  have hcongr : ∀ y ∈ S, q.g y * charInitBranch q φ t y =
      φ (charBack q t y) * q.g (charBack q t y) *
        Real.exp (muInt q (charBack q t y) - muInt q y) := fun y hy ↦ by
    have hy0 := hS_sub hy
    rw [charInitBranch_eq_muInt hq hy0 (hback_maps hy), ← mul_assoc,
      mul_inv_cancel₀ (hq.g_pos hy0).ne', one_mul]
  refine (hprod_d.congr hcongr (hcongr ω hω_mem)).congr_deriv ?_
  simp_rw [charInitBranch_eq_muInt hq hω hz]
  have hgω : q.g ω ≠ 0 := (hq.g_pos hω).ne'
  simp only [Pi.mul_apply]
  field_simp [hgω]
  ring

private lemma hasDerivWithinAt_charInflowBranch_time {q : BetweenHostParams}
    {H H' : ℝ → ℝ} (hH : ∀ u ∈ Ici 0, HasDerivWithinAt H (H' u) (Ici 0) u)
    {ω t : ℝ} (hle : charAge q ω ≤ t) :
    HasDerivWithinAt (fun s ↦ charInflowBranch q H s ω)
      (charInflowBranch q H' t ω) (Ici (charAge q ω)) t := by
  let S : Set ℝ := Ici (charAge q ω)
  have hmaps : MapsTo (fun s ↦ s - charAge q ω) S (Ici 0) := fun _ hs ↦ sub_nonneg.mpr hs
  have hsub : HasDerivWithinAt (fun s ↦ s - charAge q ω) 1 S t := by
    simpa using (hasDerivWithinAt_id t S).sub_const (charAge q ω)
  have hd := (hH _ (sub_nonneg.mpr hle)).comp t hsub hmaps
  simpa only [Function.comp_def, mul_one, charInflowBranch] using hd.mul_const (survivalKernel q ω)

private lemma hasDerivWithinAt_g_mul_charInflowBranch_omega {q : BetweenHostParams}
    (hq : q.IsAdmissible) {H H' : ℝ → ℝ} (hH : ∀ u ∈ Ici 0, HasDerivWithinAt H (H' u) (Ici 0) u)
    {t ω : ℝ} (ht : 0 ≤ t) (hω : ω ∈ Icc 0 q.ω₀) (hle : charAge q ω ≤ t) :
    let ω₂ : ℝ := if t ≤ maxTransitAge q then charAgeInv q t else q.ω₀
    HasDerivWithinAt (fun y ↦ q.g y * charInflowBranch q H t y)
      (-charInflowBranch q H' t ω - q.μ₂ ω * charInflowBranch q H t ω) (Icc 0 ω₂) ω := by
  intro ω₂
  have hω₂_mem : ω₂ ∈ Icc 0 q.ω₀ := by
    dsimp only [ω₂]
    split_ifs with htm
    · exact charAgeInv_mem_Icc hq ⟨ht, htm⟩
    · exact ⟨hq.ω₀_pos.le, le_rfl⟩
  let S : Set ℝ := Icc 0 ω₂
  have hS_sub : S ⊆ Icc 0 q.ω₀ := Icc_subset_Icc_right hω₂_mem.2
  have hmaps : MapsTo (fun y ↦ t - charAge q y) S (Ici 0) := fun y hy ↦ by
    have hy0 := hS_sub hy
    have hGy : charAge q y ≤ charAge q ω₂ :=
      (strictMonoOn_charAge hq).monotoneOn hy0 hω₂_mem hy.2
    have hω₂_le : charAge q ω₂ ≤ t := by
      dsimp only [ω₂]
      split_ifs with htm
      · rw [charAge_charAgeInv hq ⟨ht, htm⟩]
      · exact (not_le.mp htm).le
    exact sub_nonneg.mpr (hGy.trans hω₂_le)
  have hsub : HasDerivWithinAt (fun y ↦ t - charAge q y) (-(q.g ω)⁻¹) S ω :=
    ((hasDerivWithinAt_charAge hq hω).mono hS_sub).const_sub t
  have hH_d : HasDerivWithinAt (fun y ↦ H (t - charAge q y))
      (H' (t - charAge q ω) * (-(q.g ω)⁻¹)) S ω :=
    (hH _ (sub_nonneg.mpr hle)).comp ω hsub hmaps
  have hπ_d : HasDerivWithinAt (fun y ↦ q.g y * survivalKernel q y)
      (-q.μ₂ ω * survivalKernel q ω) S ω :=
    (hasDerivWithinAt_g_mul_survivalKernel hq hω).mono hS_sub
  have hprod := hH_d.mul hπ_d
  have hcongr : ∀ y ∈ S, q.g y * charInflowBranch q H t y =
      H (t - charAge q y) * (q.g y * survivalKernel q y) := fun y _ ↦ by
    dsimp only [charInflowBranch]; ring
  refine (hprod.congr hcongr (hcongr ω ⟨hω.1, ?_⟩)).congr_deriv ?_
  · dsimp only [ω₂]
    split_ifs with htm
    · have hmono := (strictMonoOn_charAgeInv hq).monotoneOn
      have hle' := hmono (mapsTo_charAge hq hω) ⟨ht, htm⟩ hle
      rwa [charAgeInv_charAge hq hω] at hle'
    · exact hω.2
  · have hgω : q.g ω ≠ 0 := (hq.g_pos hω).ne'
    dsimp only [charInflowBranch]
    field_simp [hgω]
    ring

private lemma hasDerivWithinAt_charDensity_of_lt_with {q : BetweenHostParams} (hq : q.IsAdmissible)
    {φ H φ' g' : ℝ → ℝ}
    (hφ : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt φ (φ' y) (Icc 0 q.ω₀) y)
    (hg : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt q.g (g' y) (Icc 0 q.ω₀) y)
    {t ω : ℝ} (ht : t ∈ Ici 0) (hω : ω ∈ Icc 0 q.ω₀) (hlt : t < charAge q ω) :
    let φ₁ : ℝ → ℝ := fun y ↦ -(φ' y * q.g y + φ y * g' y + q.μ₂ y * φ y)
    HasDerivWithinAt (fun s ↦ charDensity q φ H s ω)
        (charInitBranch q φ₁ t ω) (Ici 0) t ∧
      HasDerivWithinAt (fun y ↦ q.g y * charDensity q φ H t y)
        (-charInitBranch q φ₁ t ω - q.μ₂ ω * charDensity q φ H t ω) (Icc 0 q.ω₀) ω := by
  intro φ₁
  constructor
  · have hdt := hasDerivWithinAt_charInitBranch_time hq hφ hg hω ⟨ht, hlt.le⟩
    have hmem_cc : Icc 0 (charAge q ω) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    have hev : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] t, charDensity q φ H s ω = charInitBranch q φ s ω :=
      mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds hlt))
        fun _ hs ↦ charDensity_of_lt hs
    exact (hdt.mono_of_mem_nhdsWithin hmem_cc).congr_of_eventuallyEq hev
      (charDensity_of_lt hlt)
  · have ht_mem : t ∈ Icc 0 (maxTransitAge q) := ⟨ht, hlt.le.trans (mapsTo_charAge hq hω).2⟩
    let ω₁ : ℝ := charAgeInv q t
    have hω₁_mem : ω₁ ∈ Icc 0 q.ω₀ := charAgeInv_mem_Icc hq ht_mem
    have hω₁_lt : ω₁ < ω := by
      have := strictMonoOn_charAgeInv hq ht_mem (mapsTo_charAge hq hω) hlt
      rwa [charAgeInv_charAge hq hω] at this
    have hdω := hasDerivWithinAt_g_mul_charInitBranch_omega hq hφ hg ht hω hlt.le
    have hmem_cc : Icc ω₁ q.ω₀ ∈ 𝓝[Icc 0 q.ω₀] ω :=
      mem_of_superset (inter_mem_nhdsWithin (Icc 0 q.ω₀) (Ioi_mem_nhds hω₁_lt))
        fun _ hy ↦ ⟨hy.2.le, hy.1.2⟩
    have hev : ∀ᶠ y in 𝓝[Icc 0 q.ω₀] ω,
        q.g y * charDensity q φ H t y = q.g y * charInitBranch q φ t y := by
      filter_upwards [inter_mem_nhdsWithin (Icc 0 q.ω₀) (Ioi_mem_nhds hω₁_lt)] with y hy
      have hGt : t < charAge q y := by
        have := strictMonoOn_charAge hq hω₁_mem hy.1 hy.2
        rwa [charAge_charAgeInv hq ht_mem] at this
      dsimp only [charInitBranch, charBack]
      rw [charDensity_of_lt hGt]
    refine ((hdω.mono_of_mem_nhdsWithin hmem_cc).congr_of_eventuallyEq hev ?_).congr_deriv ?_
    · dsimp only [charInitBranch, charBack]; rw [charDensity_of_lt hlt]
    · dsimp only [charInitBranch, charBack]; rw [charDensity_of_lt hlt]

private lemma hasDerivWithinAt_charDensity_of_gt_with {q : BetweenHostParams} (hq : q.IsAdmissible)
    {φ H H' : ℝ → ℝ} (hH : ∀ u ∈ Ici 0, HasDerivWithinAt H (H' u) (Ici 0) u)
    {t ω : ℝ} (ht : t ∈ Ici 0) (hω : ω ∈ Icc 0 q.ω₀) (hgt : charAge q ω < t) :
    HasDerivWithinAt (fun s ↦ charDensity q φ H s ω)
        (charInflowBranch q H' t ω) (Ici 0) t ∧
      HasDerivWithinAt (fun y ↦ q.g y * charDensity q φ H t y)
        (-charInflowBranch q H' t ω - q.μ₂ ω * charDensity q φ H t ω) (Icc 0 q.ω₀) ω := by
  constructor
  · have hdt := hasDerivWithinAt_charInflowBranch_time hH hgt.le
    have hmem : Ici (charAge q ω) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_of_superset (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun _ hs ↦ hs.le
    have hev : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] t, charDensity q φ H s ω = charInflowBranch q H s ω :=
      mem_of_superset hmem fun _ hs ↦ charDensity_of_le hs
    exact (hdt.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev
      (charDensity_of_le hgt.le)
  · let ω₂ : ℝ := if t ≤ maxTransitAge q then charAgeInv q t else q.ω₀
    have hdω := hasDerivWithinAt_g_mul_charInflowBranch_omega hq hH ht hω hgt.le
    have hω₂_mem : ω₂ ∈ Icc 0 q.ω₀ := by
      dsimp only [ω₂]
      split_ifs with htm
      · exact charAgeInv_mem_Icc hq ⟨ht, htm⟩
      · exact ⟨hq.ω₀_pos.le, le_rfl⟩
    have hω_lt : ω < ω₂ ∨ ω₂ = q.ω₀ ∧ maxTransitAge q < t := by
      dsimp only [ω₂]
      split_ifs with htm
      · left
        have := strictMonoOn_charAgeInv hq (mapsTo_charAge hq hω) ⟨ht, htm⟩ hgt
        rwa [charAgeInv_charAge hq hω] at this
      · right; exact ⟨rfl, not_le.mp htm⟩
    have hmem_cc : Icc 0 ω₂ ∈ 𝓝[Icc 0 q.ω₀] ω := by
      rcases hω_lt with hlt | ⟨hω₂_eq, _⟩
      · exact mem_of_superset (inter_mem_nhdsWithin (Icc 0 q.ω₀) (Iio_mem_nhds hlt))
          fun _ hy ↦ ⟨hy.1.1, hy.2.le⟩
      · rw [hω₂_eq]; exact self_mem_nhdsWithin
    have hle_ω₂ : ∀ y ∈ Icc 0 ω₂, charAge q y ≤ t := fun y hy ↦ by
      have hy0 : y ∈ Icc 0 q.ω₀ := ⟨hy.1, hy.2.trans hω₂_mem.2⟩
      have hGy := (strictMonoOn_charAge hq).monotoneOn hy0 hω₂_mem hy.2
      dsimp only [ω₂] at hGy
      split_ifs at hGy with htm
      · rwa [charAge_charAgeInv hq ⟨ht, htm⟩] at hGy
      · exact hGy.trans (not_le.mp htm).le
    have hev : ∀ᶠ y in 𝓝[Icc 0 q.ω₀] ω,
        q.g y * charDensity q φ H t y = q.g y * charInflowBranch q H t y := by
      filter_upwards [hmem_cc] with y hy
      dsimp only [charInflowBranch]
      rw [charDensity_of_le (hle_ω₂ y hy)]
    refine ((hdω.mono_of_mem_nhdsWithin hmem_cc).congr_of_eventuallyEq hev ?_).congr_deriv ?_
    · dsimp only [charInflowBranch]; rw [charDensity_of_le hgt.le]
    · dsimp only [charInflowBranch]; rw [charDensity_of_le hgt.le]

/-- **Characteristic PDE on the initial-data region `t < charAge q ω`**: when `φ` and `q.g` are
differentiable on `[0, q.ω₀]`, `charDensity q φ H` satisfies
`∂_t I + ∂_ω(q.g(ω) I) = -q.μ₂(ω) I` at every `(t, ω) ∈ [0, ∞) × [0, q.ω₀]` with
`t < charAge q ω`. -/
theorem hasDerivWithinAt_charDensity_of_lt {q : BetweenHostParams} (hq : q.IsAdmissible)
    {φ H : ℝ → ℝ} (hφ : DifferentiableOn ℝ φ (Icc 0 q.ω₀))
    (hg : DifferentiableOn ℝ q.g (Icc 0 q.ω₀)) {t ω : ℝ}
    (ht : t ∈ Ici 0) (hω : ω ∈ Icc 0 q.ω₀) (hlt : t < charAge q ω) :
    ∃ It gIω : ℝ,
      HasDerivWithinAt (fun s ↦ charDensity q φ H s ω) It (Ici 0) t ∧
      HasDerivWithinAt (fun y ↦ q.g y * charDensity q φ H t y) gIω (Icc 0 q.ω₀) ω ∧
      It + gIω = -q.μ₂ ω * charDensity q φ H t ω := by
  let φ₁ : ℝ → ℝ := fun y ↦
    -(derivWithin φ (Icc 0 q.ω₀) y * q.g y +
      φ y * derivWithin q.g (Icc 0 q.ω₀) y + q.μ₂ y * φ y)
  have hd := hasDerivWithinAt_charDensity_of_lt_with hq (H := H)
    (fun y hy ↦ (hφ y hy).hasDerivWithinAt) (fun y hy ↦ (hg y hy).hasDerivWithinAt) ht hω hlt
  exact ⟨charInitBranch q φ₁ t ω,
    -charInitBranch q φ₁ t ω - q.μ₂ ω * charDensity q φ H t ω, hd.1, hd.2, by ring⟩

/-- **Characteristic PDE on the boundary-inflow region `charAge q ω < t`**: when `H` is
differentiable on `[0, ∞)`, `charDensity q φ H` satisfies `∂_t I + ∂_ω(q.g(ω) I) = -q.μ₂(ω) I`
at every `(t, ω) ∈ [0, ∞) × [0, q.ω₀]` with `charAge q ω < t`. -/
theorem hasDerivWithinAt_charDensity_of_gt {q : BetweenHostParams} (hq : q.IsAdmissible)
    {φ H : ℝ → ℝ} (hH : DifferentiableOn ℝ H (Ici 0)) {t ω : ℝ}
    (ht : t ∈ Ici 0) (hω : ω ∈ Icc 0 q.ω₀) (hgt : charAge q ω < t) :
    ∃ It gIω : ℝ,
      HasDerivWithinAt (fun s ↦ charDensity q φ H s ω) It (Ici 0) t ∧
      HasDerivWithinAt (fun y ↦ q.g y * charDensity q φ H t y) gIω (Icc 0 q.ω₀) ω ∧
      It + gIω = -q.μ₂ ω * charDensity q φ H t ω := by
  have hd := hasDerivWithinAt_charDensity_of_gt_with hq (φ := φ)
    (fun u hu ↦ (hH u hu).hasDerivWithinAt) ht hω hgt
  exact ⟨charInflowBranch q (derivWithin H (Ici 0)) t ω,
    -charInflowBranch q (derivWithin H (Ici 0)) t ω - q.μ₂ ω * charDensity q φ H t ω,
    hd.1, hd.2, by ring⟩

/-- **Global characteristic PDE verification (Proposition `\label{prop 3.1}`)**: under `C¹`
regularity of `(φ, q.g)` on `[0, q.ω₀]` and `H` on `[0, ∞)` together with zeroth-order boundary
compatibility `q.g 0 * φ 0 = H 0` and first-order compatibility
`derivWithin H (Ici 0) 0 = -q.g 0 * (derivWithin φ (Icc 0 q.ω₀) 0 * q.g 0 + φ 0 * derivWithin q.g`
`(Icc 0 q.ω₀) 0 + q.μ₂ 0 * φ 0)`, `charDensity q φ H` satisfies `∂_t I + ∂_ω(q.g(ω) I) = -q.μ₂(ω) I`
everywhere on `[0, ∞) × [0, q.ω₀]` with jointly continuous derivatives `It` and `gIω`. -/
theorem hasDerivWithinAt_charDensity_global {q : BetweenHostParams} (hq : q.IsAdmissible)
    {φ H : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 q.ω₀))
    (hg : ContDiffOn ℝ 1 q.g (Icc 0 q.ω₀)) (hH : ContDiffOn ℝ 1 H (Ici 0))
    (hcompat0 : q.g 0 * φ 0 = H 0)
    (hcompat1 : derivWithin H (Ici 0) 0 =
      -q.g 0 * (derivWithin φ (Icc 0 q.ω₀) 0 * q.g 0 +
        φ 0 * derivWithin q.g (Icc 0 q.ω₀) 0 + q.μ₂ 0 * φ 0)) :
    ∃ It gIω : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry It) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
      ContinuousOn (Function.uncurry gIω) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
      ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
        HasDerivWithinAt (fun s ↦ charDensity q φ H s ω) (It t ω) (Ici 0) t ∧
        HasDerivWithinAt (fun y ↦ q.g y * charDensity q φ H t y) (gIω t ω) (Icc 0 q.ω₀) ω ∧
        It t ω + gIω t ω = -q.μ₂ ω * charDensity q φ H t ω := by
  let φ' : ℝ → ℝ := derivWithin φ (Icc 0 q.ω₀)
  let g' : ℝ → ℝ := derivWithin q.g (Icc 0 q.ω₀)
  let H' : ℝ → ℝ := derivWithin H (Ici 0)
  have hφ_c1 := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hq.ω₀_pos)).mp hφ
  have hg_c1 := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hq.ω₀_pos)).mp hg
  have hH_c1 := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hH
  have hφ_d : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt φ (φ' y) (Icc 0 q.ω₀) y :=
    fun y hy ↦ (hφ_c1.1 y hy).hasDerivWithinAt
  have hg_d : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt q.g (g' y) (Icc 0 q.ω₀) y :=
    fun y hy ↦ (hg_c1.1 y hy).hasDerivWithinAt
  have hH_d : ∀ u ∈ Ici 0, HasDerivWithinAt H (H' u) (Ici 0) u :=
    fun u hu ↦ (hH_c1.1 u hu).hasDerivWithinAt
  let φ₁ : ℝ → ℝ := fun y ↦ -(φ' y * q.g y + φ y * g' y + q.μ₂ y * φ y)
  let It : ℝ → ℝ → ℝ := charDensity q φ₁ H'
  let gIω : ℝ → ℝ → ℝ := fun t ω ↦ -It t ω - q.μ₂ ω * charDensity q φ H t ω
  have hφ₁_cont : ContinuousOn φ₁ (Icc 0 q.ω₀) :=
    (((hφ_c1.2.mul hq.g_cont).add (hφ.continuousOn.mul hg_c1.2)).add
      (hq.μ₂_cont.mul hφ.continuousOn)).neg
  have hcompat_It : q.g 0 * φ₁ 0 = H' 0 := by
    dsimp only [φ₁, φ', g', H']; rw [hcompat1]; ring
  have hIt_cont : ContinuousOn (Function.uncurry It) (Ici 0 ×ˢ Icc 0 q.ω₀) :=
    continuousOn_charDensity_of_compatible hq hφ₁_cont hH_c1.2 hcompat_It
  have hI_cont : ContinuousOn (Function.uncurry (charDensity q φ H)) (Ici 0 ×ˢ Icc 0 q.ω₀) :=
    continuousOn_charDensity_of_compatible hq hφ.continuousOn hH.continuousOn hcompat0
  have hgIω_cont : ContinuousOn (Function.uncurry gIω) (Ici 0 ×ˢ Icc 0 q.ω₀) :=
    hIt_cont.neg.sub ((hq.μ₂_cont.comp (continuous_snd.continuousOn (s := Ici 0 ×ˢ Icc 0 q.ω₀))
      fun _ hp ↦ hp.2).mul hI_cont)
  refine ⟨It, gIω, hIt_cont, hgIω_cont, fun t ht ω hω ↦ ?_⟩
  rcases lt_trichotomy t (charAge q ω) with hlt | heq | hgt
  · have hd := hasDerivWithinAt_charDensity_of_lt_with hq (H := H) hφ_d hg_d ht hω hlt
    dsimp only at hd
    have hIt_eq : charInitBranch q φ₁ t ω = It t ω := (charDensity_of_lt hlt).symm
    rw [hIt_eq] at hd
    exact ⟨hd.1, hd.2, by dsimp only [gIω]; ring⟩
  · have hIt_eq : It t ω = charInflowBranch q H' t ω := charDensity_of_le heq.symm.le
    have hIt_eq_init : It t ω = charInitBranch q φ₁ t ω := by
      rw [hIt_eq, ← charInitBranch_eq_charInflowBranch hq hcompat_It hω heq]
    have hI_eq_inflow : charDensity q φ H t ω = charInflowBranch q H t ω :=
      charDensity_of_le heq.symm.le
    have hI_eq_init : charDensity q φ H t ω = charInitBranch q φ t ω := by
      rw [hI_eq_inflow, ← charInitBranch_eq_charInflowBranch hq hcompat0 hω heq]
    refine ⟨?_, ?_, by dsimp only [gIω]; ring⟩
    · have hdt_R : HasDerivWithinAt (fun s ↦ charDensity q φ H s ω) (It t ω) (Ici t) t := by
        rw [hIt_eq]
        have hd := hasDerivWithinAt_charInflowBranch_time hH_d heq.symm.le
        rw [← heq] at hd
        exact hd.congr (fun s hs ↦ by
          dsimp only [charInflowBranch]; exact charDensity_of_le (heq ▸ hs)) hI_eq_inflow
      rcases eq_or_lt_of_le ht with rfl | _
      · exact hdt_R
      · have hdt_L : HasDerivWithinAt (fun s ↦ charDensity q φ H s ω) (It t ω) (Icc 0 t) t := by
          rw [hIt_eq_init]
          have hd := hasDerivWithinAt_charInitBranch_time hq hφ_d hg_d hω ⟨ht, heq.le⟩
          rw [← heq] at hd
          refine hd.congr (fun s hs ↦ ?_) hI_eq_init
          rcases eq_or_lt_of_le hs.2 with rfl | hslt
          · exact hI_eq_init
          · dsimp only [charInitBranch]; exact charDensity_of_lt (heq ▸ hslt)
        have hunion : Icc 0 t ∪ Ici t = Ici 0 := by
          ext s; simp only [mem_union, mem_Icc, mem_Ici]
          exact ⟨fun h ↦ h.elim And.left ht.trans, fun hs ↦ (le_total s t).imp (⟨hs, ·⟩) id⟩
        rw [← hunion]
        exact hdt_L.union hdt_R
    · have hinv_t : charAgeInv q t = ω := by rw [heq, charAgeInv_charAge hq hω]
      have hdω_L : HasDerivWithinAt (fun y ↦ q.g y * charDensity q φ H t y)
          (gIω t ω) (Icc 0 ω) ω := by
        have htm : t ≤ maxTransitAge q := heq.le.trans (mapsTo_charAge hq hω).2
        have hd := hasDerivWithinAt_g_mul_charInflowBranch_omega hq hH_d ht hω heq.symm.le
        have hω₂ : (if t ≤ maxTransitAge q then charAgeInv q t else q.ω₀) = ω := by
          simp only [htm, ↓reduceIte, hinv_t]
        dsimp only at hd
        rw [hω₂] at hd
        have hcongr : ∀ y ∈ Icc 0 ω, q.g y * charDensity q φ H t y =
            q.g y * charInflowBranch q H t y := fun y hy ↦ by
          have hy0 : y ∈ Icc 0 q.ω₀ := ⟨hy.1, hy.2.trans hω.2⟩
          have hGy : charAge q y ≤ t := by
            rw [heq]; exact (strictMonoOn_charAge hq).monotoneOn hy0 hω hy.2
          dsimp only [charInflowBranch]
          rw [charDensity_of_le hGy]
        refine (hd.congr hcongr (hcongr ω ⟨hω.1, le_rfl⟩)).congr_deriv ?_
        dsimp only [gIω]; rw [hIt_eq, hI_eq_inflow]
      have hdω_R : HasDerivWithinAt (fun y ↦ q.g y * charDensity q φ H t y)
          (gIω t ω) (Icc ω q.ω₀) ω := by
        have hd := hasDerivWithinAt_g_mul_charInitBranch_omega hq hφ_d hg_d ht hω heq.le
        rw [hinv_t] at hd
        have hcongr : ∀ y ∈ Icc ω q.ω₀, q.g y * charDensity q φ H t y =
            q.g y * charInitBranch q φ t y := fun y hy ↦ by
          rcases eq_or_lt_of_le hy.1 with rfl | hlt_y
          · rw [hI_eq_init]
          · have hGt : t < charAge q y := by
              rw [heq]; exact strictMonoOn_charAge hq hω ⟨hω.1.trans hy.1, hy.2⟩ hlt_y
            dsimp only [charInitBranch, charBack]
            rw [charDensity_of_lt hGt]
        refine (hd.congr hcongr (hcongr ω ⟨le_rfl, hω.2⟩)).congr_deriv ?_
        dsimp only [gIω]; rw [hIt_eq_init, hI_eq_init]
      have hunion : Icc 0 ω ∪ Icc ω q.ω₀ = Icc 0 q.ω₀ := by
        ext y; simp only [mem_union, mem_Icc]
        exact ⟨fun h ↦ h.elim (fun hy ↦ ⟨hy.1, hy.2.trans hω.2⟩)
            (fun hy ↦ ⟨hω.1.trans hy.1, hy.2⟩),
          fun hy ↦ (le_total y ω).imp (⟨hy.1, ·⟩) (⟨·, hy.2⟩)⟩
      rw [← hunion]
      exact hdω_L.union hdω_R
  · have hd := hasDerivWithinAt_charDensity_of_gt_with hq (φ := φ) hH_d ht hω hgt
    have hIt_eq : charInflowBranch q H' t ω = It t ω := (charDensity_of_le hgt.le).symm
    rw [hIt_eq] at hd
    exact ⟨hd.1, hd.2, by dsimp only [gIω]; ring⟩

private lemma g_mul_sol_along_char {q : BetweenHostParams} (hq : q.IsAdmissible)
    {I It gIω : ℝ → ℝ → ℝ}
    (hIt : ContinuousOn (Function.uncurry It) (Ici 0 ×ˢ Icc 0 q.ω₀))
    (hgIω : ContinuousOn (Function.uncurry gIω) (Ici 0 ×ˢ Icc 0 q.ω₀))
    (hdt : ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀, HasDerivWithinAt (fun s ↦ I s ω) (It t ω) (Ici 0) t)
    (hdω : ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
      HasDerivWithinAt (fun y ↦ q.g y * I t y) (gIω t ω) (Icc 0 q.ω₀) ω)
    (hpde : ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀, It t ω + gIω t ω = -q.μ₂ ω * I t ω)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : ∀ τ ∈ Icc a b, τ + c ∈ Icc 0 (maxTransitAge q)) :
    q.g (charAgeInv q (b + c)) * I b (charAgeInv q (b + c)) =
      q.g (charAgeInv q (a + c)) * I a (charAgeInv q (a + c)) *
        Real.exp (-∫ σ in (charAgeInv q (a + c))..(charAgeInv q (b + c)), q.μ₂ σ / q.g σ) := by
  let s : ℝ → ℝ := fun τ ↦ charAgeInv q (τ + c)
  have hs_mem : MapsTo s (Icc a b) (Icc 0 q.ω₀) := fun τ hτ ↦ charAgeInv_mem_Icc hq (hc τ hτ)
  have hs_deriv : ∀ τ ∈ Icc a b, HasDerivWithinAt s (q.g (s τ)) (Icc a b) τ := fun τ hτ ↦ by
    have hshift : HasDerivWithinAt (fun u ↦ u + c) 1 (Icc a b) τ := by
      simpa using (hasDerivWithinAt_id τ (Icc a b)).add_const c
    have hmaps : MapsTo (fun u ↦ u + c) (Icc a b) (Icc 0 (maxTransitAge q)) := fun u hu ↦ hc u hu
    simpa [s, Function.comp_def] using
      (hasDerivWithinAt_charAgeInv hq (hc τ hτ)).comp τ hshift hmaps
  have hs_cont : ContinuousOn s (Icc a b) := fun τ hτ ↦ (hs_deriv τ hτ).continuousWithinAt
  let w : ℝ → ℝ → ℝ := fun x t ↦ q.g x * I t x
  let wx : ℝ → ℝ → ℝ := fun x t ↦ gIω t x
  let wt : ℝ → ℝ → ℝ := fun x t ↦ q.g x * It t x
  have hwx : ContinuousOn (Function.uncurry wx) (Icc 0 q.ω₀ ×ˢ Icc a b) :=
    hgIω.comp
      ((continuous_snd.prodMk continuous_fst).continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc a b))
      fun _ hp ↦ ⟨ha.trans hp.2.1, hp.1⟩
  have hwt : ContinuousOn (Function.uncurry wt) (Icc 0 q.ω₀ ×ˢ Icc a b) :=
    (hq.g_cont.comp (continuous_fst.continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc a b))
        fun _ hp ↦ hp.1).mul
      (hIt.comp ((continuous_snd.prodMk continuous_fst).continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc a b))
        fun _ hp ↦ ⟨ha.trans hp.2.1, hp.1⟩)
  have hz_deriv : ∀ τ ∈ Icc a b,
      HasDerivWithinAt (fun u ↦ q.g (s u) * I u (s u))
        (-q.μ₂ (s τ) * (q.g (s τ) * I τ (s τ))) (Icc a b) τ := fun τ hτ ↦ by
    have hcomp := hasDerivWithinAt_comp_moving_interface_Icc (w := w) (wx := wx) (wt := wt)
      hwx hwt (fun x hx t ht ↦ hdω t (ha.trans ht.1) x hx)
      (fun x hx t ht ↦ ((hdt t (ha.trans ht.1) x hx).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).const_mul (q.g x))
      hs_mem hτ (hs_deriv τ hτ)
    refine hcomp.congr_deriv ?_
    dsimp only [wt, wx]
    have hEq := hpde τ (ha.trans hτ.1) (s τ) (hs_mem hτ)
    calc q.g (s τ) * It τ (s τ) + q.g (s τ) * gIω τ (s τ)
        = q.g (s τ) * (It τ (s τ) + gIω τ (s τ)) := by ring
      _ = q.g (s τ) * (-q.μ₂ (s τ) * I τ (s τ)) := by rw [hEq]
      _ = -q.μ₂ (s τ) * (q.g (s τ) * I τ (s τ)) := by ring
  let k : ℝ → ℝ := fun τ ↦ q.μ₂ (s τ)
  have hk_cont : ContinuousOn k (Icc a b) := hq.μ₂_cont.comp hs_cont hs_mem
  let K : ℝ → ℝ := fun τ ↦ ∫ u in a..τ, k u
  have hK_deriv : ∀ τ ∈ Icc a b, HasDerivWithinAt K (k τ) (Icc a b) τ := fun τ hτ ↦ by
    have hint : IntervalIntegrable k volume a τ :=
      (hk_cont.mono (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ hτ)).intervalIntegrable
    have : Fact (τ ∈ Icc a b) := ⟨hτ⟩
    have hmeas : StronglyMeasurableAtFilter k (𝓝[Icc a b] τ) :=
      hk_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ
    exact integral_hasDerivWithinAt_right hint hmeas (hk_cont τ hτ)
  let Φ : ℝ → ℝ := fun τ ↦ Real.exp (K τ) * (q.g (s τ) * I τ (s τ))
  have hΦ_deriv : ∀ τ ∈ Icc a b, HasDerivWithinAt Φ 0 (Icc a b) τ := fun τ hτ ↦ by
    have hd := ((hK_deriv τ hτ).exp).mul (hz_deriv τ hτ)
    exact hd.congr_deriv (by dsimp only [k]; ring)
  have hΦ_const : Φ b = Φ a := constant_of_has_deriv_right_zero
    (fun τ hτ ↦ (hΦ_deriv τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hΦ_deriv τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ)) b ⟨hab.le, le_rfl⟩
  have hKa : K a = 0 := by dsimp only [K]; simp
  have hcov : ∫ u in a..b, k u = ∫ σ in (s a)..(s b), q.μ₂ σ / q.g σ := by
    have hgs_cont : ContinuousOn (fun τ ↦ q.g (s τ)) (Icc a b) := hq.g_cont.comp hs_cont hs_mem
    have hdiv_cont : ContinuousOn (fun σ ↦ q.μ₂ σ / q.g σ) (s '' Icc a b) :=
      (hq.μ₂_cont.div hq.g_cont fun _ hσ ↦ (hq.g_pos hσ).ne').mono hs_mem.image_subset
    have hs_d_Ioi : ∀ τ ∈ Ioo (min a b) (max a b),
        HasDerivWithinAt s (q.g (s τ)) (Ioi τ) τ := fun τ hτ ↦ by
      rw [min_eq_left hab.le, max_eq_right hab.le] at hτ
      exact ((hs_deriv τ (Ioo_subset_Icc_self hτ)).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2)).hasDerivWithinAt
    have hsub := intervalIntegral.integral_comp_mul_deriv'' (uIcc_of_le hab.le ▸ hs_cont)
      hs_d_Ioi (uIcc_of_le hab.le ▸ hgs_cont) (uIcc_of_le hab.le ▸ hdiv_cont)
    rw [← hsub]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hab.le] at hτ
    have hg_ne : q.g (s τ) ≠ 0 := (hq.g_pos (hs_mem hτ)).ne'
    dsimp only [Function.comp_apply, k]
    field_simp [hg_ne]
  dsimp only [Φ] at hΦ_const
  rw [hKa, Real.exp_zero, one_mul] at hΦ_const
  have hKb : K b = ∫ σ in (s a)..(s b), q.μ₂ σ / q.g σ := hcov
  calc q.g (s b) * I b (s b)
      = Real.exp (-K b) * (Real.exp (K b) * (q.g (s b) * I b (s b))) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = (q.g (s a) * I a (s a)) * Real.exp (-K b) := by rw [hΦ_const]; ring
    _ = q.g (s a) * I a (s a) * Real.exp (-∫ σ in (s a)..(s b), q.μ₂ σ / q.g σ) := by rw [hKb]

/-- **Uniqueness along characteristics (Proposition `\label{prop 3.1}`)**: any `I` with jointly
continuous partial derivatives `It` and `gIω` on `[0, ∞) × [0, q.ω₀]` satisfying the transport PDE
`It t ω + gIω t ω = -q.μ₂ ω * I t ω`, initial profile `I 0 ω = φ ω`, and inflow boundary condition
`q.g 0 * I t 0 = H t` coincides with `charDensity q φ H` everywhere on `[0, ∞) × [0, q.ω₀]`. -/
theorem eq_charDensity_of_transport_pde {q : BetweenHostParams} (hq : q.IsAdmissible)
    {I It gIω : ℝ → ℝ → ℝ} {φ H : ℝ → ℝ}
    (hIt : ContinuousOn (Function.uncurry It) (Ici 0 ×ˢ Icc 0 q.ω₀))
    (hgIω : ContinuousOn (Function.uncurry gIω) (Ici 0 ×ˢ Icc 0 q.ω₀))
    (hdt : ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀, HasDerivWithinAt (fun s ↦ I s ω) (It t ω) (Ici 0) t)
    (hdω : ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
      HasDerivWithinAt (fun y ↦ q.g y * I t y) (gIω t ω) (Icc 0 q.ω₀) ω)
    (hpde : ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀, It t ω + gIω t ω = -q.μ₂ ω * I t ω)
    (hinit : ∀ ω ∈ Icc 0 q.ω₀, I 0 ω = φ ω)
    (hbdy : ∀ t ∈ Ici 0, q.g 0 * I t 0 = H t)
    {t ω : ℝ} (ht : t ∈ Ici 0) (hω : ω ∈ Icc 0 q.ω₀) :
    I t ω = charDensity q φ H t ω := by
  have hgω_ne : q.g ω ≠ 0 := (hq.g_pos hω).ne'
  by_cases hlt : t < charAge q ω
  · rw [charDensity_of_lt hlt]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [sub_zero, charAgeInv_charAge hq hω, div_self hgω_ne, intervalIntegral.integral_same,
        neg_zero, Real.exp_zero, mul_one, mul_one]
      exact hinit ω hω
    · have hchar := g_mul_sol_along_char hq hIt hgIω hdt hdω hpde le_rfl ht_pos
        (c := charAge q ω - t) fun τ hτ ↦
          ⟨by linarith [hτ.1, hlt.le], by linarith [hτ.2, (mapsTo_charAge hq hω).2]⟩
      have hsb : charAgeInv q (t + (charAge q ω - t)) = ω := by
        rw [add_sub_cancel, charAgeInv_charAge hq hω]
      have hsa_mem : charAgeInv q (charAge q ω - t) ∈ Icc 0 q.ω₀ :=
        charAgeInv_mem_Icc hq ⟨by linarith [hlt.le],
          by linarith [(ht : 0 ≤ t), (mapsTo_charAge hq hω).2]⟩
      rw [hsb, zero_add, hinit _ hsa_mem] at hchar
      have heq := congrArg ((q.g ω)⁻¹ * ·) hchar
      rw [← mul_assoc, inv_mul_cancel₀ hgω_ne, one_mul] at heq
      rw [heq]
      ring
  · have hle : charAge q ω ≤ t := le_of_not_gt hlt
    rw [charDensity_of_le hle]
    rcases eq_or_lt_of_le hω.1 with rfl | hω_pos
    · rw [charAge_zero, sub_zero, survivalKernel_zero]
      have hb := hbdy t ht
      have heq := congrArg ((q.g 0)⁻¹ * ·) hb
      rw [← mul_assoc, inv_mul_cancel₀ hgω_ne, one_mul] at heq
      rw [heq, mul_comm]
    · have hG_pos : 0 < charAge q ω := by
        rw [← charAge_zero q]
        exact strictMonoOn_charAge hq ⟨le_rfl, hq.ω₀_pos.le⟩ hω hω_pos
      let a : ℝ := t - charAge q ω
      have ha : 0 ≤ a := sub_nonneg.mpr hle
      have hab : a < t := sub_lt_self t hG_pos
      have hchar := g_mul_sol_along_char hq hIt hgIω hdt hdω hpde ha hab (c := -a) fun τ hτ ↦
        ⟨by linarith [hτ.1], by linarith [hτ.2, (mapsTo_charAge hq hω).2]⟩
      have hsa : charAgeInv q (a + -a) = 0 := by rw [add_neg_cancel, charAgeInv_zero hq]
      have hsb : charAgeInv q (t + -a) = ω := by
        dsimp only [a]; rw [← sub_eq_add_neg, sub_sub_cancel, charAgeInv_charAge hq hω]
      rw [hsa, hsb, hbdy a ha] at hchar
      have heq := congrArg ((q.g ω)⁻¹ * ·) hchar
      rw [← mul_assoc, inv_mul_cancel₀ hgω_ne, one_mul] at heq
      rw [heq, survivalKernel_def]
      ring


end

end Papers.arxiv_2105_12675.Cholera

end

module

public import Papers.arxiv_2106_11224.DwellTimeLemma1

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dashkovskiy, Vitalii Slynko,
   "Dwell-time stability conditions for infinite dimensional impulsive systems",
   arXiv:2106.11224v1, https://arxiv.org/abs/2106.11224. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Overshoot Bound (`lemma3`), Hitting Lemmas (`lemma2`), and Dwell-Time ISS (`th1`)

Section 4 results for Dashkovskiy and Slynko (`arXiv:2106.11224v1`):
`boundR`, `lemma3_from_time`, `lemma3`, `lemma2_continuous_entry`, `lemma2_zero_disturbance`,
`theorem1`, `theorem1_all_Gminus`, and `theorem1_all_Gplus`.
Source-errata counterexamples (`isClassKInf2_empty`, `boundR_axis_counterexample`,
`lemma2_counterexample`, `literalWdot_counterexample`, and
`hasLieDerivAt_insufficient_counterexample`) are formalized in
`Papers/arxiv_2106_11224/DwellTimeErrata.lean`.

## Source correspondence

* `ISS-2.tex` (`arXiv:2106.11224v1`, Section 4):
  * Lemma: `lemma2_continuous_entry`, `lemma2_zero_disturbance`.
  * Lemma: `boundR`, `lemma3_from_time`, `lemma3`.
  * Theorem: `theorem1`; Remark: `theorem1_all_Gminus`,
    `theorem1_all_Gplus`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_11224

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Overshoot Bound (`boundR`, `lemma3`) -/

section Lemma3

private lemma isClassKInf_max' {f g : ℝ → ℝ} (hf : ODE.IsClassKInf f) (hg : ODE.IsClassKInf g) :
    ODE.IsClassKInf (fun r ↦ max (f r) (g r)) :=
  ⟨⟨fun x hx ↦ (hf.isClassK.continuousOn x hx).max (hg.isClassK.continuousOn x hx),
    by simp [hf.isClassK.map_zero, hg.isClassK.map_zero], fun _ ha _ hb hab ↦
      max_lt_max (hf.isClassK.strictMonoOn ha hb hab) (hg.isClassK.strictMonoOn ha hb hab)⟩,
    tendsto_atTop_mono (fun r ↦ le_max_left (f r) (g r)) hf.tendsto_atTop⟩

/-- Explicit overshoot comparison function `R(s, q)` (`ISS-2.tex:694--704`). -/
@[expose] def boundR (ξ₂ η₂ ξ η α₁ : ℝ → ℝ) (hα₁ : ODE.IsClassKInf α₁) (α₂ : ℝ → ℝ)
    (s q : ℝ) : ℝ :=
  let r₁ := ξ₂ s + η₂ q; let r₂ := ξ s + η q; let r₃ := max (ξ r₁ + η q) r₂
  let r₄ := ξ₂ r₃ + η₂ q; let r₅ := Dynamics.invClassKInf α₁ hα₁ (α₂ r₃); let r₆ := ξ₂ r₅ + η₂ q
  max r₁ (max r₄ (max r₆ s))

theorem boundR_def (ξ₂ η₂ ξ η α₁ : ℝ → ℝ) (hα₁ : ODE.IsClassKInf α₁) (α₂ : ℝ → ℝ) (s q : ℝ) :
    boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ s q =
      max (ξ₂ s + η₂ q) (max (ξ₂ (max (ξ (ξ₂ s + η₂ q) + η q) (ξ s + η q)) + η₂ q)
        (max (ξ₂ (Dynamics.invClassKInf α₁ hα₁
          (α₂ (max (ξ (ξ₂ s + η₂ q) + η q) (ξ s + η q)))) + η₂ q) s)) := rfl

lemma le_boundR (ξ₂ η₂ ξ η α₁ : ℝ → ℝ) (hα₁ : ODE.IsClassKInf α₁) (α₂ : ℝ → ℝ)
    (s q : ℝ) : s ≤ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ s q :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma boundR_zero_zero {ξ₂ η₂ ξ η α₁ α₂ : ℝ → ℝ}
    (hξ₂ : ODE.IsClassKInf ξ₂) (hη₂ : ODE.IsClassKInf η₂) (hξ : ODE.IsClassKInf ξ)
    (hη : ODE.IsClassKInf η) (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂) :
    boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ 0 0 = 0 := by
  simp [boundR, hξ₂.isClassK.map_zero, hη₂.isClassK.map_zero, hξ.isClassK.map_zero,
    hη.isClassK.map_zero, hα₂.isClassK.map_zero, Dynamics.invClassKInf_zero]

lemma boundR_comp_isClassKInf {ξ₂ η₂ ξ η α₁ α₂ σ : ℝ → ℝ}
    (hξ₂ : ODE.IsClassKInf ξ₂) (hη₂ : ODE.IsClassKInf η₂) (hξ : ODE.IsClassKInf ξ)
    (hη : ODE.IsClassKInf η) (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hσ : ODE.IsClassKInf σ) :
    ODE.IsClassKInf (fun d ↦ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ (σ d) d) := by
  have h1 := (hξ₂.comp hσ).add hη₂
  have h3 := isClassKInf_max' ((hξ.comp h1).add hη) ((hξ.comp hσ).add hη)
  have h6 := (hξ₂.comp ((Dynamics.isClassKInf_invClassKInf hα₁).comp (hα₂.comp h3))).add hη₂
  exact isClassKInf_max' h1 (isClassKInf_max' ((hξ₂.comp h3).add hη₂) (isClassKInf_max' h6 hσ))

private abbrev PosMono (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ StrictMonoOn f (Ici 0) ∧ ∀ x ≥ 0, 0 ≤ f x

private lemma posMono_comp {f g : ℝ → ℝ} (hf : PosMono f) (hg : PosMono g) :
    PosMono (fun q ↦ f (g q)) :=
  ⟨hf.1.comp hg.1 hg.2.2,
    fun _ ha _ hb hab ↦ hf.2.1 (hg.2.2 _ ha) (hg.2.2 _ hb) (hg.2.1 ha hb hab),
    fun x hx ↦ hf.2.2 _ (hg.2.2 x hx)⟩

private lemma posMono_add {f g : ℝ → ℝ} (hf : PosMono f) (hg : PosMono g) :
    PosMono (fun q ↦ f q + g q) :=
  ⟨hf.1.add hg.1, fun _ ha _ hb hab ↦ add_lt_add (hf.2.1 ha hb hab) (hg.2.1 ha hb hab),
    fun x hx ↦ add_nonneg (hf.2.2 x hx) (hg.2.2 x hx)⟩

private lemma posMono_add_const {f : ℝ → ℝ} (hf : PosMono f) {c : ℝ} (hc : 0 ≤ c) :
    PosMono (fun q ↦ f q + c) :=
  ⟨hf.1.add continuousOn_const, fun _ ha _ hb hab ↦ add_lt_add_left (hf.2.1 ha hb hab) c,
    fun x hx ↦ add_nonneg (hf.2.2 x hx) hc⟩

private lemma posMono_max {f g : ℝ → ℝ} (hf : PosMono f) (hg : PosMono g) :
    PosMono (fun q ↦ max (f q) (g q)) :=
  ⟨fun x hx ↦ (hf.1 x hx).max (hg.1 x hx),
    fun _ ha _ hb hab ↦ max_lt_max (hf.2.1 ha hb hab) (hg.2.1 ha hb hab),
    fun x hx ↦ le_max_of_le_left (hf.2.2 x hx)⟩

private lemma posMono_kInf {f : ℝ → ℝ} (hf : ODE.IsClassKInf f) : PosMono f :=
  ⟨hf.isClassK.continuousOn, hf.isClassK.strictMonoOn, fun _ hx ↦ hf.isClassK.nonneg hx⟩

lemma boundR_left_props {ξ₂ η₂ ξ η α₁ α₂ : ℝ → ℝ}
    (hξ₂ : ODE.IsClassKInf ξ₂) (hη₂ : ODE.IsClassKInf η₂) (hξ : ODE.IsClassKInf ξ)
    (hη : ODE.IsClassKInf η) (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    {q : ℝ} (hq : 0 ≤ q) :
    ContinuousOn (fun s ↦ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ s q) (Ici 0) ∧
      StrictMonoOn (fun s ↦ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ s q) (Ici 0) ∧
      Tendsto (fun s ↦ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ s q) atTop atTop := by
  have pξ₂ := posMono_kInf hξ₂; have pξ := posMono_kInf hξ
  have h1 := posMono_add_const pξ₂ (hη₂.isClassK.nonneg hq)
  have h3 := posMono_max (posMono_add_const (posMono_comp pξ h1) (hη.isClassK.nonneg hq))
    (posMono_add_const pξ (hη.isClassK.nonneg hq))
  have h6 := posMono_add_const (posMono_comp pξ₂ (posMono_comp
    (posMono_kInf (Dynamics.isClassKInf_invClassKInf hα₁)) (posMono_comp (posMono_kInf hα₂) h3)))
    (hη₂.isClassK.nonneg hq)
  have pall := posMono_max h1 (posMono_max (posMono_add_const (posMono_comp pξ₂ h3)
    (hη₂.isClassK.nonneg hq)) (posMono_max h6 (posMono_kInf ODE.isClassKInf_id)))
  exact ⟨pall.1, pall.2.1,
    tendsto_atTop_mono (fun s ↦ le_boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ s q) tendsto_id⟩

lemma boundR_mono_left {ξ₂ η₂ ξ η α₁ α₂ : ℝ → ℝ}
    (hξ₂ : ODE.IsClassKInf ξ₂) (hη₂ : ODE.IsClassKInf η₂) (hξ : ODE.IsClassKInf ξ)
    (hη : ODE.IsClassKInf η) (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    {s₁ s₂ q : ℝ} (hs₁ : 0 ≤ s₁) (hss : s₁ ≤ s₂) (hq : 0 ≤ q) :
    boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ s₁ q ≤ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ s₂ q :=
  (boundR_left_props hξ₂ hη₂ hξ hη hα₁ hα₂ hq).2.1.monotoneOn hs₁ (hs₁.trans hss) hss

private lemma exists_impulse_interval_of_gt_tau0 {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ)
    {t : ℝ} (ht : τ 0 < t) : ∃ m : ℕ, τ m < t ∧ t ≤ τ (m + 1) := by
  have hne0 : firstImpulseIdx τ t ≠ 0 := fun h0 ↦ by
    have := le_tau_firstImpulseIdx hτ t; rw [h0] at this; linarith
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  refine ⟨m, tau_lt_of_lt_firstImpulseIdx hτ (by rw [hm_eq]; simp), ?_⟩
  have := le_tau_firstImpulseIdx hτ t; rwa [hm_eq] at this

private lemma lyapPrimitiveInv_le_self {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q τ : ℝ} (hq : 0 ≤ q) (hτ : 0 ≤ τ) : lyapPrimitiveInv φ₁ φ₂ q τ ≤ q := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos; · simp
  · exact (lyapPrimitiveInv_mem h₁ h₂ hq_pos hτ).2

private lemma continuousWithinAt_traj_Iic {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [TopologicalSpace X]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ} {g : X → U₂ → X} {τ : ℕ → ℝ}
    {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X} (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ u : ℝ} (hu : τ (firstImpulseIdx τ t₀) < u) (x₀ : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    ContinuousWithinAt (fun s ↦ φ s t₀ x₀ d₁ d₂) (Iic u) u := by
  obtain ⟨m, hτm_lt, hu_le⟩ := exists_impulse_interval_of_gt_tau0 hsys.schedule
    ((hsys.schedule.1.monotone (Nat.zero_le (firstImpulseIdx τ t₀))).trans_lt hu)
  have hm_ge : firstImpulseIdx τ t₀ ≤ m := by
    by_contra hlt; have := hsys.schedule.1.monotone (Nat.succ_le_of_lt (not_le.mp hlt)); linarith
  refine ((hsys.continuousOn_step hm_ge x₀ d₁ d₂).continuousWithinAt ⟨hτm_lt, hu_le⟩).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset
      (mem_nhdsWithin.mpr ⟨Ioi (τ m), isOpen_Ioi, hτm_lt, fun _ hs ↦ hs⟩)
      fun _ hs ↦ ⟨hs.1, hs.2.trans hu_le⟩))

variable {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup 𝒰₁]
  [NormedAddCommGroup 𝒰₂] {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {constSig : U₁ → 𝒰₁}
  {eval₂ : 𝒰₂ → ℕ → U₂} {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ} {g : X → U₂ → X}
  {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X} {V W : X → ℝ}
  {α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ ξ₂ η₂ ξ η : ℝ → ℝ} {θ₁ θ₂ δ : ℝ}

private lemma flow_bound_before_impulse {ξ₂ η₂ : ℝ → ℝ} {θ₂ : ℝ}
    (hin₁ : ∀ (d : 𝒰₁) (s : ℝ), ‖shift s d‖ ≤ ‖d‖)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ) (hη₂ : ODE.IsClassKInf η₂)
    (hflow₂ : ∀ s ∈ Icc 0 θ₂, ∀ (x : X) (d₁ : 𝒰₁), ‖φc s 0 x d₁‖ ≤ ξ₂ ‖x‖ + η₂ ‖d₁‖)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (h2first : t₂ ≤ τ (firstImpulseIdx τ t₁))
    (hdt : t₂ - t₁ ≤ θ₂) (x₀ : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    ‖φ t₂ t₀ x₀ d₁ d₂‖ ≤ ξ₂ ‖φ t₁ t₀ x₀ d₁ d₂‖ + η₂ (max ‖d₁‖ ‖d₂‖) := by
  rw [hsys.traj_trans ht₀ h12 x₀ d₁ d₂, hsys.eq_flow_first h12 h2first (φ t₁ t₀ x₀ d₁ d₂) d₁ d₂,
    hsys.cts.flow_eq_shift h12 (hsys.lt_horizon_first h2first (φ t₁ t₀ x₀ d₁ d₂) d₁)]
  exact (hflow₂ (t₂ - t₁) ⟨sub_nonneg.mpr h12, hdt⟩ (φ t₁ t₀ x₀ d₁ d₂) (shift t₁ d₁)).trans
    (add_le_add le_rfl (hη₂.isClassK.monotoneOn (norm_nonneg _)
      (le_max_of_le_left (norm_nonneg d₁)) ((hin₁ d₁ t₁).trans (le_max_left _ _))))

private lemma step_flow_bound {ξ₂ η₂ : ℝ → ℝ} {θ₁ θ₂ : ℝ}
    (hin₁ : ∀ (d : 𝒰₁) (s : ℝ), ‖shift s d‖ ≤ ‖d‖)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ) (hη₂ : ODE.IsClassKInf η₂)
    (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hflow₂ : ∀ s ∈ Icc 0 θ₂, ∀ (x : X) (d₁ : 𝒰₁), ‖φc s 0 x d₁‖ ≤ ξ₂ ‖x‖ + η₂ ‖d₁‖)
    {t₀ t : ℝ} {k : ℕ} (hk : firstImpulseIdx τ t₀ ≤ k)
    (h1 : τ k < t) (h2 : t ≤ τ (k + 1)) (x₀ : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    ‖φ t t₀ x₀ d₁ d₂‖ ≤ ξ₂ ‖trajRight eval₂ g τ φ k t₀ x₀ d₁ d₂‖ + η₂ (max ‖d₁‖ ‖d₂‖) := by
  rw [hsys.eq_flow_step hk h1 h2 x₀ d₁ d₂,
    hsys.cts.flow_eq_shift h1.le (hsys.lt_horizon_step h2 (trajRight eval₂ g τ φ k t₀ x₀ d₁ d₂) d₁)]
  exact (hflow₂ (t - τ k) ⟨sub_nonneg.mpr h1.le, (sub_le_sub_right h2 (τ k)).trans (hdwell k).2⟩
    (trajRight eval₂ g τ φ k t₀ x₀ d₁ d₂) (shift (τ k) d₁)).trans
    (add_le_add le_rfl (hη₂.isClassK.monotoneOn (norm_nonneg _)
      (le_max_of_le_left (norm_nonneg d₁)) ((hin₁ d₁ (τ k)).trans (le_max_left _ _))))

variable [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]

/-- Post-entry overshoot bound (`\label{lem3}`, continuous-entry form): if `r > χ d`,
`t_e ≥ τ (firstImpulseIdx τ t₀)`, `‖φ t_e‖ ≤ r`, and `t > t_e`, then
`‖φ t‖ ≤ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ r d`. -/
theorem lemma3_from_time
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig) (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (hlyap : IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂)
    (hδ : 0 < δ) (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ)
    (hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹)
    (hξ₂ : ODE.IsClassKInf ξ₂) (hη₂ : ODE.IsClassKInf η₂)
    (hflow₂ : ∀ s ∈ Icc 0 θ₂, ∀ (x : X) (d₁ : 𝒰₁), ‖φc s 0 x d₁‖ ≤ ξ₂ ‖x‖ + η₂ ‖d₁‖)
    (hξ : ODE.IsClassKInf ξ) (hη : ODE.IsClassKInf η)
    (hg_jump : ∀ (x : X) (μ : U₂), ‖g x μ‖ ≤ ξ ‖x‖ + η ‖μ‖)
    {t₀ t_e t : ℝ} {x₀ : X} {d₁ : 𝒰₁} {d₂ : 𝒰₂} {r : ℝ}
    (hr : χ (max ‖d₁‖ ‖d₂‖) < r) (hte_ge : τ (firstImpulseIdx τ t₀) ≤ t_e)
    (hte_le : ‖φ t_e t₀ x₀ d₁ d₂‖ ≤ r) (ht : t_e < t) :
    ‖φ t t₀ x₀ d₁ d₂‖ ≤ boundR ξ₂ η₂ ξ η α₁ hlyap.2.2.2.2.2.1 α₂ r (max ‖d₁‖ ‖d₂‖) := by
  have hα₁ := hlyap.2.2.2.2.2.1; have hα₂ := hlyap.2.2.2.2.2.2.1
  have hφ₁ := hlyap.2.2.2.2.2.2.2.2.1; have hφ₂ := hlyap.2.2.2.2.2.2.2.2.2.1
  have hsand := hlyap.2.2.2.2.2.2.2.2.2.2.2.2.1
  let d := max ‖d₁‖ ‖d₂‖; have hd0 : 0 ≤ d := le_max_of_le_left (norm_nonneg d₁)
  have hr0 : 0 ≤ r := (hlyap.2.2.2.2.2.2.2.1.isClassK.nonneg hd0).trans hr.le
  rcases le_or_gt ‖φ t t₀ x₀ d₁ d₂‖ r with hle_r | hgt_r
  · exact hle_r.trans (le_boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ r d)
  · let Esub := {s ∈ Icc t_e t | ‖φ s t₀ x₀ d₁ d₂‖ ≤ r}
    have hE_ne : Esub.Nonempty := ⟨t_e, ⟨le_rfl, ht.le⟩, hte_le⟩
    have hE_bdd : BddAbove Esub := ⟨t, fun _ hs ↦ hs.1.2⟩
    let tHat := sSup Esub
    have htHat_ge : t_e ≤ tHat := le_csSup hE_bdd ⟨⟨le_rfl, ht.le⟩, hte_le⟩
    have htHat_le : tHat ≤ t := csSup_le hE_ne fun _ hs ↦ hs.1.2
    have htHat_norm : ‖φ tHat t₀ x₀ d₁ d₂‖ ≤ r := by
      rcases eq_or_lt_of_le htHat_ge with heq | hgt
      · exact heq ▸ hte_le
      · have hcl : tHat ∈ closure Esub := Metric.mem_closure_iff.mpr fun ε hε ↦ by
          obtain ⟨s, hsE, _⟩ := exists_lt_of_lt_csSup hE_ne (sub_lt_self tHat hε)
          exact ⟨s, hsE, by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_csSup hE_bdd hsE]⟩
        have : (𝓝[Esub] tHat).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
        exact le_of_tendsto ((continuousWithinAt_traj_Iic hsys (hte_ge.trans_lt hgt)
          x₀ d₁ d₂).norm.mono_left (nhdsWithin_mono tHat fun _ hs ↦ le_csSup hE_bdd hs))
          (eventually_nhdsWithin_of_forall fun _ hs ↦ hs.2)
    have htHat_lt : tHat < t := lt_of_le_of_ne htHat_le fun heq ↦ by linarith [heq ▸ htHat_norm]
    have hgt_on : ∀ s ∈ Ioc tHat t, r ≤ ‖φ s t₀ x₀ d₁ d₂‖ := fun s hs ↦ by
      by_contra hnot
      exact absurd (le_csSup hE_bdd ⟨⟨htHat_ge.trans hs.1.le, hs.2⟩, (lt_of_not_ge hnot).le⟩)
        (not_le_of_gt hs.1)
    let p := firstImpulseIdx τ t₀
    have ht₀_le : t₀ ≤ tHat :=
      (le_tau_firstImpulseIdx hsys.schedule t₀).trans (hte_ge.trans htHat_ge)
    obtain ⟨m, hτm_lt_t, ht_le_m1⟩ := exists_impulse_interval_of_gt_tau0 hsys.schedule
      ((hsys.schedule.1.monotone (Nat.zero_le p)).trans_lt
        ((hte_ge.trans htHat_ge).trans_lt htHat_lt))
    let q := firstImpulseIdx τ tHat
    have hq_le_m1 : q ≤ m + 1 := firstImpulseIdx_min hsys.schedule (htHat_lt.le.trans ht_le_m1)
    have hp_le_q : p ≤ q := firstImpulseIdx_mono hsys.schedule ht₀_le
    have hR3_q : ‖trajRight eval₂ g τ φ q t₀ x₀ d₁ d₂‖ ≤
        max (ξ (ξ₂ r + η₂ d) + η d) (ξ r + η d) := by
      have hηm := hη.isClassK.monotoneOn (norm_nonneg _) hd0 ((hin₂ d₂ q).trans (le_max_right _ _))
      rcases eq_or_lt_of_le (le_tau_firstImpulseIdx hsys.schedule tHat) with heq | hlt_q
      · exact ((hg_jump _ _).trans (add_le_add
          (hξ.isClassK.monotoneOn (norm_nonneg _) hr0 (heq ▸ htHat_norm)) hηm)).trans
          (le_max_right _ _)
      · have hq_ne0 : q ≠ 0 := fun hq0 ↦ by
          have := (hsys.schedule.1.monotone (Nat.zero_le p)).trans (hte_ge.trans htHat_ge)
          have hlt0 : tHat < τ 0 := by simpa [q, hq0] using hlt_q
          linarith
        obtain ⟨q', hq'_eq⟩ := Nat.exists_eq_succ_of_ne_zero hq_ne0
        have hτq'_lt : τ q' < tHat := tau_lt_of_lt_firstImpulseIdx hsys.schedule
          (show q' < q by rw [hq'_eq]; exact Nat.lt_succ_self q')
        have hdt_q : τ q - tHat ≤ θ₂ := by have := (hdwell q').2; rw [hq'_eq]; linarith
        have hpre_r : ‖φ (τ q) t₀ x₀ d₁ d₂‖ ≤ ξ₂ r + η₂ d :=
          (flow_bound_before_impulse hin₁.2.1 hsys hη₂ hflow₂ ht₀_le hlt_q.le le_rfl hdt_q
            x₀ d₁ d₂).trans (add_le_add (hξ₂.isClassK.monotoneOn (norm_nonneg _) hr0 htHat_norm)
            le_rfl)
        exact ((hg_jump _ _).trans (add_le_add (hξ.isClassK.monotoneOn (norm_nonneg _)
          (add_nonneg (hξ₂.isClassK.nonneg hr0) (hη₂.isClassK.nonneg hd0)) hpre_r) hηm)).trans
          (le_max_left _ _)
    have hr3_nn : 0 ≤ max (ξ (ξ₂ r + η₂ d) + η d) (ξ r + η d) :=
      le_max_of_le_right (add_nonneg (hξ.isClassK.nonneg hr0) (hη.isClassK.nonneg hd0))
    by_cases hq_eq_m1 : q = m + 1
    · have hτm_lt_tHat : τ m < tHat := tau_lt_of_lt_firstImpulseIdx hsys.schedule
        (show m < q by rw [hq_eq_m1]; exact Nat.lt_succ_self m)
      exact ((flow_bound_before_impulse hin₁.2.1 hsys hη₂ hflow₂ ht₀_le htHat_lt.le
        (by change τ m < t at hτm_lt_t; rw [← hq_eq_m1] at ht_le_m1; exact ht_le_m1)
        (by have := (hdwell m).2; linarith) x₀ d₁ d₂).trans (add_le_add
        (hξ₂.isClassK.monotoneOn (norm_nonneg _) hr0 htHat_norm) le_rfl)).trans (le_max_left _ _)
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (lt_of_le_of_ne hq_le_m1 hq_eq_m1)) with hqm | hqm
      · exact ((step_flow_bound hin₁.2.1 hsys hη₂ hdwell hflow₂ (hqm ▸ hp_le_q) hτm_lt_t ht_le_m1
          x₀ d₁ d₂).trans (add_le_add (hξ₂.isClassK.monotoneOn (norm_nonneg _) hr3_nn
          (hqm ▸ hR3_q)) le_rfl)).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hlem1 := lemma1_inv hin₁ hin₂ hsys hlyap hδ hdwell hA3 hA4 hr hp_le_q hqm
          (fun s hs ↦ hgt_on s ⟨(le_tau_firstImpulseIdx hsys.schedule tHat).trans_lt hs.1,
            hs.2.trans hτm_lt_t.le⟩) hqm.le le_rfl
        have hVq_nn : 0 ≤ V (trajRight eval₂ g τ φ q t₀ x₀ d₁ d₂) :=
          (hα₁.isClassK.nonneg (norm_nonneg _)).trans (hsand _).1
        have hxm_le := Dynamics.le_invClassKInf_of_le hα₁ (norm_nonneg _)
          (hα₂.isClassK.nonneg hr3_nn) ((hsand _).1.trans ((hlem1.trans
            (lyapPrimitiveInv_le_self hφ₁ hφ₂ hVq_nn (by positivity))).trans
            ((hsand _).2.trans (hα₂.isClassK.monotoneOn (norm_nonneg _) hr3_nn hR3_q))))
        have hr5_nn := (Dynamics.isClassKInf_invClassKInf hα₁).isClassK.nonneg
          (hα₂.isClassK.nonneg hr3_nn)
        exact ((step_flow_bound hin₁.2.1 hsys hη₂ hdwell hflow₂ (hp_le_q.trans hqm.le) hτm_lt_t
          ht_le_m1 x₀ d₁ d₂).trans (add_le_add (hξ₂.isClassK.monotoneOn (norm_nonneg _) hr5_nn
          hxm_le) le_rfl)).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Post-jump overshoot bound (`\label{lem3}` verbatim): if `k₀ ≥ firstImpulseIdx τ t₀`,
`r > χ d`, and `‖trajRight eval₂ g τ φ k₀ t₀ x₀ d₁ d₂‖ < r`, then for all `t > τ k₀`,
`‖φ t‖ ≤ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ r d`. -/
theorem lemma3
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig) (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (hlyap : IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂)
    (hδ : 0 < δ) (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ)
    (hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹)
    (hξ₂ : ODE.IsClassKInf ξ₂) (hη₂ : ODE.IsClassKInf η₂)
    (hflow₂ : ∀ s ∈ Icc 0 θ₂, ∀ (x : X) (d₁ : 𝒰₁), ‖φc s 0 x d₁‖ ≤ ξ₂ ‖x‖ + η₂ ‖d₁‖)
    (hξ : ODE.IsClassKInf ξ) (hη : ODE.IsClassKInf η)
    (hg_jump : ∀ (x : X) (μ : U₂), ‖g x μ‖ ≤ ξ ‖x‖ + η ‖μ‖)
    {t₀ t : ℝ} {x₀ : X} {d₁ : 𝒰₁} {d₂ : 𝒰₂} {k₀ : ℕ} {r : ℝ}
    (hr : χ (max ‖d₁‖ ‖d₂‖) < r) (hk₀ : firstImpulseIdx τ t₀ ≤ k₀)
    (hpost_r : ‖trajRight eval₂ g τ φ k₀ t₀ x₀ d₁ d₂‖ < r) (ht : τ k₀ < t) :
    ‖φ t t₀ x₀ d₁ d₂‖ ≤ boundR ξ₂ η₂ ξ η α₁ hlyap.2.2.2.2.2.1 α₂ r (max ‖d₁‖ ‖d₂‖) := by
  obtain ⟨t_e, hlt_r, ht_e_Ioo⟩ :=
    (((hsys.tendsto_traj_nhdsGT hk₀ x₀ d₁ d₂).norm.eventually (Iio_mem_nhds hpost_r)).and
      (Ioo_mem_nhdsGT ht)).exists
  exact lemma3_from_time hin₁ hin₂ hsys hlyap hδ hdwell hA3 hA4 hξ₂ hη₂ hflow₂ hξ hη hg_jump
    hr ((hsys.schedule.1.monotone hk₀).trans ht_e_Ioo.1.le) hlt_r.le ht_e_Ioo.2

end Lemma3

/-! ### 2. Continuous and Zero-Disturbance Entry (`lemma2`) and Erratum Counterexample -/

section Lemma2

private lemma norm_trajRight_ge_of_Ioc' {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [NormedAddCommGroup X]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ} {g : X → U₂ → X} {τ : ℕ → ℝ}
    {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X} (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ t₁ r : ℝ} {k : ℕ} (hk : firstImpulseIdx τ t₀ ≤ k) (ht₁ : τ k < t₁)
    (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) (hr : ∀ t ∈ Ioc (τ k) t₁, r ≤ ‖φ t t₀ x d₁ d₂‖) :
    r ≤ ‖trajRight eval₂ g τ φ k t₀ x d₁ d₂‖ :=
  ge_of_tendsto (hsys.tendsto_traj_nhdsGT hk x d₁ d₂).norm
    (by filter_upwards [Ioo_mem_nhdsGT ht₁] with t ht; exact hr t ⟨ht.1, ht.2.le⟩)

variable {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [NormedAddCommGroup X]
  [NormedAddCommGroup U₁] [NormedAddCommGroup 𝒰₁] [NormedAddCommGroup U₂] [NormedAddCommGroup 𝒰₂]
  {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {constSig : U₁ → 𝒰₁} {eval₂ : 𝒰₂ → ℕ → U₂}
  {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ} {g : X → U₂ → X} {τ : ℕ → ℝ}
  {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X} {V W : X → ℝ} {α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {θ₁ θ₂ δ : ℝ}

/-- Continuous-time entry lemma (`\label{lem2}`, valid for all `d ≥ 0`): under the hypotheses
of Theorem 1 and `r > χ d`, there exists `t_e > τ (firstImpulseIdx τ t₀)` such that
`‖φ t_e‖ ≤ r`. -/
theorem lemma2_continuous_entry
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig) (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (hlyap : IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂)
    (hδ : 0 < δ) (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ)
    (hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹)
    {t₀ : ℝ} {x₀ : X} {d₁ : 𝒰₁} {d₂ : 𝒰₂} {r : ℝ} (hr : χ (max ‖d₁‖ ‖d₂‖) < r) :
    ∃ t_e > τ (firstImpulseIdx τ t₀), ‖φ t_e t₀ x₀ d₁ d₂‖ ≤ r := by
  by_contra hno; push Not at hno
  have hα₁ := hlyap.2.2.2.2.2.1; have hχ := hlyap.2.2.2.2.2.2.2.1
  have hφ₁ := hlyap.2.2.2.2.2.2.2.2.1; have hφ₂ := hlyap.2.2.2.2.2.2.2.2.2.1
  have hsand := hlyap.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr_pos : 0 < r := lt_of_le_of_lt (hχ.isClassK.nonneg (le_max_of_le_left (norm_nonneg d₁))) hr
  let p := firstImpulseIdx τ t₀
  have hVp_nn : 0 ≤ V (trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂) :=
    (hα₁.isClassK.nonneg (norm_nonneg _)).trans (hsand _).1
  obtain ⟨m, hm_lt⟩ := (((tendsto_lyapPrimitiveInv_atTop_right hφ₁ hφ₂ hVp_nn).comp
    (Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop)).eventually
    (Iio_mem_nhds (hα₁.isClassK.pos hr_pos))).exists
  dsimp only [Function.comp] at hm_lt
  have hm_pos : 0 < m := by
    by_contra hm0; have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0; subst hm_eq
    simp only [Nat.cast_zero, mul_zero, lyapPrimitiveInv_zero hφ₁ hφ₂ hVp_nn] at hm_lt
    have hge_p := norm_trajRight_ge_of_Ioc' hsys le_rfl (hsys.schedule.1 (Nat.lt_succ_self p))
      x₀ d₁ d₂ fun t ht ↦ (hno t ht.1).le
    have := (hα₁.isClassK.monotoneOn hr_pos.le (norm_nonneg _) hge_p).trans (hsand _).1; linarith
  have hlem1 := lemma1_inv hin₁ hin₂ hsys hlyap hδ hdwell hA3 hA4 hr le_rfl
    (Nat.lt_add_of_pos_right hm_pos) (fun t ht ↦ (hno t ht.1).le) (Nat.le_add_right p m) le_rfl
  rw [Nat.add_sub_cancel_left] at hlem1
  have hge_pm := norm_trajRight_ge_of_Ioc' hsys (Nat.le_add_right p m)
    (hsys.schedule.1 (Nat.lt_succ_self (p + m))) x₀ d₁ d₂ fun t ht ↦
      (hno t ((hsys.schedule.1.monotone (Nat.le_add_right p m)).trans_lt ht.1)).le
  have := (hα₁.isClassK.monotoneOn hr_pos.le (norm_nonneg _) hge_pm).trans (hsand _).1; linarith

/-- Post-jump hitting lemma (`\label{lem2}` in the disturbance-free case `d₁ = 0, d₂ = 0`):
when `d = 0` and `r > 0`, there exists `k₀ ≥ firstImpulseIdx τ t₀` such that
`‖trajRight eval₂ g τ φ k₀ t₀ x₀ d₁ d₂‖ < r`. -/
theorem lemma2_zero_disturbance
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig) (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ) (hg : SatisfiesGrowthAssumption φc g)
    (hlyap : IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂)
    (hδ : 0 < δ) (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ)
    (hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹)
    {t₀ : ℝ} {x₀ : X} {d₁ : 𝒰₁} {d₂ : 𝒰₂} {r : ℝ} (hd₁ : d₁ = 0) (hd₂ : d₂ = 0) (hr : 0 < r) :
    ∃ k₀ : ℕ, firstImpulseIdx τ t₀ ≤ k₀ ∧ ‖trajRight eval₂ g τ φ k₀ t₀ x₀ d₁ d₂‖ < r := by
  have hα₁ := hlyap.2.2.2.2.2.1; have hχ := hlyap.2.2.2.2.2.2.2.1
  obtain ⟨ξ₂, η₂, hξ₂, hη₂, hflow₂⟩ :=
    hg.1 θ₂ ((sub_pos.mpr (hsys.schedule.1 zero_lt_one)).le.trans (hdwell 0).2)
  obtain ⟨ξ, η, hξ, hη, hg_jump⟩ := hg.2
  have htend : Tendsto (fun s ↦ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ s 0) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((boundR_left_props hξ₂ hη₂ hξ hη hα₁ hlyap.2.2.2.2.2.2.1 le_rfl).1 0
      le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    rwa [boundR_zero_zero hξ₂ hη₂ hξ hη hα₁ hlyap.2.2.2.2.2.2.1] at h0
  obtain ⟨r₁, hr₁_lt, _⟩ := ((htend.eventually (Iio_mem_nhds hr)).and self_mem_nhdsWithin).exists
  have hd0 : max ‖d₁‖ ‖d₂‖ = 0 := by simp [hd₁, hd₂]
  have hr₁_gt_χ : χ (max ‖d₁‖ ‖d₂‖) < r₁ := by rwa [hd0, hχ.isClassK.map_zero]
  obtain ⟨t_e, hte_gt, hte_le⟩ :=
    lemma2_continuous_entry hin₁ hin₂ hsys hlyap hδ hdwell hA3 hA4 hr₁_gt_χ
  obtain ⟨k₀, hk₀_gt⟩ := (hsys.schedule.2.eventually_gt_atTop t_e).exists
  have hp_le_k₀ : firstImpulseIdx τ t₀ ≤ k₀ := firstImpulseIdx_min hsys.schedule
    ((le_tau_firstImpulseIdx hsys.schedule t₀).trans (hte_gt.le.trans hk₀_gt.le))
  refine ⟨k₀, hp_le_k₀,
    (le_of_tendsto (hsys.tendsto_traj_nhdsGT hp_le_k₀ x₀ d₁ d₂).norm ?_).trans_lt hr₁_lt⟩
  filter_upwards [Ioo_mem_nhdsGT (hsys.schedule.1 (Nat.lt_succ_self k₀))] with t ht
  have hlem3 := lemma3_from_time hin₁ hin₂ hsys hlyap hδ hdwell hA3 hA4 hξ₂ hη₂ hflow₂
    hξ hη hg_jump hr₁_gt_χ hte_gt.le hte_le (hk₀_gt.trans ht.1)
  rwa [hd0] at hlem3

end Lemma2

/-! ### 3. Main Dwell-Time ISS Theorem (`th1`) and Single-Region Corollaries (`rem3`) -/

section Theorem1

private lemma isClassK_convex_comb {f g : ℝ → ℝ} (hf : ODE.IsClassK f) (hg : ODE.IsClassK g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : ODE.IsClassK (fun r ↦ a * f r + b * g r) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa only [zero_mul, zero_add] using hg.const_mul hb
  · exact (hf.const_mul ha_pos).add (hg.const_mul hb)

private def dwellTimeKL (B : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (s dt : ℝ) : ℝ :=
  if dt ≤ a 0 then B 0 s else let k := firstImpulseIdx a dt - 1
    let θ := (dt - a k) / (a (k + 1) - a k); (1 - θ) * B k s + θ * B (k + 1) s

private lemma dwellTimeKL_eq_on_Icc {B : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (ha_sched : IsImpulsiveSchedule a) (s : ℝ) {k : ℕ} {dt : ℝ}
    (hdt : dt ∈ Icc (a k) (a (k + 1))) :
    dwellTimeKL B a s dt = (1 - (dt - a k) / (a (k + 1) - a k)) * B k s +
      ((dt - a k) / (a (k + 1) - a k)) * B (k + 1) s := by
  rcases eq_or_lt_of_le hdt.1 with rfl | hgt
  · simp only [sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero]
    cases k with
    | zero => simp [dwellTimeKL]
    | succ m =>
      have hnot : ¬ (a (m + 1) ≤ a 0) := not_le_of_gt (ha_sched.1 (Nat.succ_pos m))
      have hidx : firstImpulseIdx a (a (m + 1)) - 1 = m := by
        rw [firstImpulseIdx_tau ha_sched (m + 1)]; simp
      have hm_pos : 0 < a (m + 1) - a m := sub_pos.mpr (ha_sched.1 (Nat.lt_succ_self m))
      simp only [dwellTimeKL, hnot, hidx, ↓reduceIte, div_self hm_pos.ne']; ring
  · have hnot : ¬ (dt ≤ a 0) := not_le_of_gt ((ha_sched.1.monotone (Nat.zero_le k)).trans_lt hgt)
    have hidx : firstImpulseIdx a dt - 1 = k := by
      rw [firstImpulseIdx_eq_succ_of_Ioc ha_sched hgt hdt.2]; simp
    simp [dwellTimeKL, hnot, hidx]

private lemma dwellTimeKL_antitone {B : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (hB_anti : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → B (k + 1) s ≤ B k s)
    (ha_sched : IsImpulsiveSchedule a) {s : ℝ} (hs : 0 ≤ s) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) :
    dwellTimeKL B a s t₂ ≤ dwellTimeKL B a s t₁ := by
  have h_ind : ∀ (n : ℕ) {u₁ u₂ : ℝ}, u₁ ≤ u₂ → u₂ ≤ a n →
      dwellTimeKL B a s u₂ ≤ dwellTimeKL B a s u₁ := by
    intro n; induction n with
    | zero => intro u₁ u₂ h12' h2; simp [dwellTimeKL, h12'.trans h2, h2]
    | succ k ih =>
      intro u₁ u₂ h12' h2
      rcases le_or_gt u₂ (a k) with h2k | h2k
      · exact ih h12' h2k
      · have hstep : 0 < a (k + 1) - a k := sub_pos.mpr (ha_sched.1 (Nat.lt_succ_self k))
        have hB_diff : B (k + 1) s - B k s ≤ 0 := sub_nonpos.mpr (hB_anti k s hs)
        have h_on_Icc : ∀ {v₁ v₂ : ℝ}, a k ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ a (k + 1) →
            dwellTimeKL B a s v₂ ≤ dwellTimeKL B a s v₁ := fun hv₁ hv12 hv₂ ↦ by
          rw [dwellTimeKL_eq_on_Icc ha_sched s ⟨hv₁, hv12.trans hv₂⟩,
            dwellTimeKL_eq_on_Icc ha_sched s ⟨hv₁.trans hv12, hv₂⟩]
          have := div_le_div_of_nonneg_right (sub_le_sub_right hv12 (a k)) hstep.le; nlinarith
        rcases le_or_gt u₁ (a k) with h1k | h1k
        · exact (h_on_Icc le_rfl h2k.le h2).trans (ih h1k le_rfl)
        · exact h_on_Icc h1k.le h12' h2
  obtain ⟨n, hn⟩ := (ha_sched.2.eventually_ge_atTop t₂).exists; exact h_ind n h12 hn

private lemma dwellTimeKL_continuous (B : ℕ → ℝ → ℝ) {a : ℕ → ℝ}
    (ha_sched : IsImpulsiveSchedule a) (s : ℝ) :
    Continuous (dwellTimeKL B a s) := by
  have h0 : ContinuousOn (dwellTimeKL B a s) (Iic (a 0)) :=
    (continuousOn_const : ContinuousOn (fun _ ↦ B 0 s) _).congr fun dt hdt ↦ by
      simp [dwellTimeKL, mem_Iic.mp hdt]
  have hIcc : ∀ k : ℕ, ContinuousOn (dwellTimeKL B a s) (Icc (a k) (a (k + 1))) := fun k ↦ by
    have hθ : Continuous fun dt : ℝ ↦ (dt - a k) / (a (k + 1) - a k) :=
      (continuous_id.sub continuous_const).div_const _
    have hcont : Continuous fun dt : ℝ ↦
        (1 - (dt - a k) / (a (k + 1) - a k)) * B k s +
          ((dt - a k) / (a (k + 1) - a k)) * B (k + 1) s :=
      ((continuous_const.sub hθ).mul continuous_const).add (hθ.mul continuous_const)
    exact hcont.continuousOn.congr fun dt hdt ↦ dwellTimeKL_eq_on_Icc ha_sched s hdt
  have hIic : ∀ N : ℕ, ContinuousOn (dwellTimeKL B a s) (Iic (a N)) := fun N ↦ by
    induction N with
    | zero => exact h0
    | succ k ih =>
      have hk : a k ≤ a (k + 1) := (ha_sched.1 (Nat.lt_succ_self k)).le
      have hunion : Iic (a (k + 1)) = Iic (a k) ∪ Icc (a k) (a (k + 1)) := by
        ext x; simp only [mem_union, mem_Iic, mem_Icc]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun h ↦ h.trans hk) (fun h ↦ h.2)⟩
        rcases le_total x (a k) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hx⟩
      rw [hunion]
      exact ih.union_of_isClosed (hIcc k) isClosed_Iic isClosed_Icc
  rw [continuous_iff_continuousAt]
  intro dt
  obtain ⟨N, hN⟩ := (ha_sched.2.eventually_gt_atTop dt).exists
  exact (hIic N).continuousAt (mem_of_superset (Iio_mem_nhds hN) Iio_subset_Iic_self)

private lemma dwellTimeKL_isClassKL {B : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (hB_K : ∀ k : ℕ, ODE.IsClassK (B k))
    (hB_anti : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → B (k + 1) s ≤ B k s)
    (hB_tendsto : ∀ s : ℝ, 0 ≤ s → Tendsto (fun k : ℕ ↦ B k s) atTop (𝓝 0))
    (ha_sched : IsImpulsiveSchedule a) : IsClassKL (dwellTimeKL B a) := by
  have hθ_bounds : ∀ {dt : ℝ}, ¬ (dt ≤ a 0) → ∃ k : ℕ, a k < dt ∧ dt ≤ a (k + 1) ∧
      0 < (dt - a k) / (a (k + 1) - a k) ∧ (dt - a k) / (a (k + 1) - a k) ≤ 1 := fun hnot ↦ by
    obtain ⟨k, h1, h2⟩ := exists_impulse_interval_of_gt_tau0 ha_sched (lt_of_not_ge hnot)
    have hstep : 0 < a (k + 1) - a k := sub_pos.mpr (ha_sched.1 (Nat.lt_succ_self k))
    exact ⟨k, h1, h2, div_pos (sub_pos.mpr h1) hstep,
      (div_le_one hstep).mpr (sub_le_sub_right h2 _)⟩
  have hK_all : ∀ dt : ℝ, ODE.IsClassK (fun s ↦ dwellTimeKL B a s dt) := fun dt ↦ by
    by_cases hle0 : dt ≤ a 0
    · convert hB_K 0 using 1; ext s; simp [dwellTimeKL, hle0]
    · obtain ⟨k, h1, h2, hθ_pos, hθ_le⟩ := hθ_bounds hle0
      convert isClassK_convex_comb (hB_K k) (hB_K (k + 1)) (sub_nonneg.mpr hθ_le) hθ_pos using 1
      ext s; exact dwellTimeKL_eq_on_Icc ha_sched s ⟨h1.le, h2⟩
  refine ⟨fun dt _ ↦ hK_all dt, fun s hs ↦ ?_⟩
  refine ⟨(dwellTimeKL_continuous B ha_sched s).continuousOn,
    fun dt _ ↦ (hK_all dt).nonneg hs,
    fun _ _ _ _ h12 ↦ dwellTimeKL_antitone hB_anti ha_sched hs h12,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := ((hB_tendsto s hs).eventually (Iio_mem_nhds hε)).exists
  refine ⟨a N, fun dt hdt ↦ ?_⟩
  have haN : dwellTimeKL B a s (a N) = B N s := by
    simpa using dwellTimeKL_eq_on_Icc (B := B) ha_sched s (k := N)
      ⟨le_rfl, (ha_sched.1 (Nat.lt_succ_self N)).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hK_all dt).nonneg hs)]
  exact ((dwellTimeKL_antitone hB_anti ha_sched hs hdt).trans_eq haN).trans_lt hN

private lemma le_dwellTimeKL_of_Ioc {B : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (hB_anti : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → B (k + 1) s ≤ B k s)
    (ha_sched : IsImpulsiveSchedule a) {s : ℝ} (hs : 0 ≤ s) {k : ℕ} {dt : ℝ}
    (hdt : dt ∈ Ioc (a k) (a (k + 1))) : B (k + 1) s ≤ dwellTimeKL B a s dt := by
  rw [dwellTimeKL_eq_on_Icc ha_sched s ⟨hdt.1.le, hdt.2⟩]
  have hstep : 0 < a (k + 1) - a k := sub_pos.mpr (ha_sched.1 (Nat.lt_succ_self k))
  have hθ_pos : 0 < (dt - a k) / (a (k + 1) - a k) := div_pos (sub_pos.mpr hdt.1) hstep
  have hθ_le : (dt - a k) / (a (k + 1) - a k) ≤ 1 :=
    (div_le_one hstep).mpr (sub_le_sub_right hdt.2 _)
  have := hB_anti k s hs; nlinarith

private lemma lyap_zero_of_sand {X : Type*} [NormedAddCommGroup X] {V : X → ℝ} {α₁ α₂ : ℝ → ℝ}
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hsand : ∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) : V 0 = 0 :=
  le_antisymm (by simpa [hα₂.isClassK.map_zero] using (hsand 0).2)
    (by simpa [hα₁.isClassK.map_zero] using (hsand 0).1)

private lemma lyap_origin_jump_zero {X U₂ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U₂]
    {V : X → ℝ} {g : X → U₂ → X} {α₁ α₂ χ ψ₁ ψ₂ : ℝ → ℝ}
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂) (hχ : ODE.IsClassKInf χ)
    (hψ₁ : IsClassP ψ₁) (hψ₂ : IsClassP ψ₂) (hsand : ∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)
    {x : X} {μ : U₂} (hx0 : x = 0) (hχμ : χ ‖μ‖ ≤ ‖x‖) (hg_base : V (g x μ) ≤ ψ₁ (V x)) :
    V (g x μ) ≤ ψ₂ (V x) := by
  have hV0 := lyap_zero_of_sand hα₁ hα₂ hsand
  have hμ0 : μ = 0 := norm_eq_zero.mp (le_antisymm (hχ.isClassK.le_of_apply_le (norm_nonneg _)
    le_rfl (by simpa [hx0, hχ.isClassK.map_zero] using hχμ)) (norm_nonneg _))
  rw [hx0, hμ0, hV0, hψ₁.map_zero] at hg_base; rwa [hx0, hμ0, hV0, hψ₂.map_zero]

private lemma norm_eq_zero_of_lyap_nonpos {X : Type*} [NormedAddCommGroup X] {V : X → ℝ}
    {α₁ α₂ : ℝ → ℝ} (hα₁ : ODE.IsClassKInf α₁)
    (hsand : ∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) {x : X} (hVx : V x ≤ 0) : x = 0 := by
  by_contra hne
  have := (hα₁.isClassK.pos (norm_pos_iff.mpr hne)).trans_le ((hsand x).1.trans hVx); linarith

variable {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [NormedAddCommGroup X]
  [NormedAddCommGroup U₁] [NormedAddCommGroup 𝒰₁] [NormedAddCommGroup U₂] [NormedAddCommGroup 𝒰₂]
  {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {constSig : U₁ → 𝒰₁} {eval₂ : 𝒰₂ → ℕ → U₂}
  {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ} {g : X → U₂ → X}
  {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}
  {V W : X → ℝ} {α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {θ₁ θ₂ δ : ℝ}

/-- Main dwell-time ISS theorem (`\label{th1}`, `ISS-2.tex:362-376`): an impulsive system `Σ`
satisfying Assumption 1 and admitting an ISS-Lyapunov and Chetaev pair `(V, W)` subject to the
minimum and maximum dwell-time conditions `\eqref{A3}`--`\eqref{A4}` is input-to-state stable
(`IsImpulsiveISS φ`). -/
theorem theorem1
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig) (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (hg : SatisfiesGrowthAssumption φc g)
    (hlyap : IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂)
    (hδ : 0 < δ) (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ)
    (hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹) : IsImpulsiveISS φ := by
  have hα₁ := hlyap.2.2.2.2.2.1; have hα₂ := hlyap.2.2.2.2.2.2.1
  have hχ := hlyap.2.2.2.2.2.2.2.1
  have hφ₁ := hlyap.2.2.2.2.2.2.2.2.1; have hφ₂ := hlyap.2.2.2.2.2.2.2.2.2.1
  have hsand := hlyap.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ξ₂, η₂, hξ₂, hη₂, hflow₂⟩ :=
    hg.1 θ₂ ((sub_pos.mpr (hsys.schedule.1 zero_lt_one)).le.trans (hdwell 0).2)
  obtain ⟨ξ, η, hξ, hη, hg_jump⟩ := hg.2
  refine proposition1 hin₁ hin₂ hsys hg fun t₀ ↦ ?_
  let p := firstImpulseIdx τ t₀
  let bHat : ℕ → ℝ → ℝ := fun k s ↦
    ξ₂ (Dynamics.invClassKInf α₁ hα₁ (lyapPrimitiveInv φ₁ φ₂ (α₂ s) (δ * (k : ℝ))))
  let B : ℕ → ℝ → ℝ | 0 => bHat 0 | k + 1 => bHat k
  have hbHat_K : ∀ k : ℕ, ODE.IsClassK (bHat k) := fun k ↦
    hξ₂.isClassK.comp ((Dynamics.isClassKInf_invClassKInf hα₁).isClassK.comp
      ((isClassK_lyapPrimitiveInv hφ₁ hφ₂ (by positivity)).comp hα₂.isClassK))
  have hbHat_anti : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → bHat (k + 1) s ≤ bHat k s := fun k s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [(hbHat_K (k + 1)).map_zero, (hbHat_K k).map_zero]
    · have hinv_le :=
        (lyapPrimitiveInv_strictAnti_right hφ₁ hφ₂ (hα₂.isClassK.pos hs_pos)).antitoneOn
        (mul_nonneg hδ.le (Nat.cast_nonneg k)) (mul_nonneg hδ.le (Nat.cast_nonneg (k + 1)))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) hδ.le)
      have hnn1 := lyapPrimitiveInv_nonneg hφ₁ hφ₂ (hα₂.isClassK.nonneg hs)
        (mul_nonneg hδ.le (Nat.cast_nonneg (k + 1)))
      have hnn2 := lyapPrimitiveInv_nonneg hφ₁ hφ₂ (hα₂.isClassK.nonneg hs)
        (mul_nonneg hδ.le (Nat.cast_nonneg k))
      exact hξ₂.isClassK.monotoneOn ((Dynamics.isClassKInf_invClassKInf hα₁).isClassK.nonneg hnn1)
        ((Dynamics.isClassKInf_invClassKInf hα₁).isClassK.nonneg hnn2)
        ((Dynamics.invClassKInf_strictMonoOn hα₁).monotoneOn hnn1 hnn2 hinv_le)
  have hB_K : ∀ k : ℕ, ODE.IsClassK (B k) := fun k ↦ by cases k <;> exact hbHat_K _
  have hB_anti : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → B (k + 1) s ≤ B k s := fun k s hs ↦ by
    cases k with | zero => exact le_rfl | succ m => exact hbHat_anti m s hs
  have hB_tendsto : ∀ s : ℝ, 0 ≤ s → Tendsto (fun k : ℕ ↦ B k s) atTop (𝓝 0) := fun s hs ↦ by
    have hcomp := hξ₂.isClassK.comp (Dynamics.isClassKInf_invClassKInf hα₁).isClassK
    have hc0 := (hcomp.continuousOn 0 le_rfl).tendsto; rw [hcomp.map_zero] at hc0
    exact (tendsto_add_atTop_iff_nat 1).mp (hc0.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_lyapPrimitiveInv_atTop_right hφ₁ hφ₂ (hα₂.isClassK.nonneg hs)).comp
          (Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop))
        (Eventually.of_forall fun k ↦ lyapPrimitiveInv_nonneg hφ₁ hφ₂ (hα₂.isClassK.nonneg hs)
          (mul_nonneg hδ.le (Nat.cast_nonneg k)))))
  let a : ℕ → ℝ := fun k ↦ τ (p + k) - t₀
  have ha_sched : IsImpulsiveSchedule a :=
    ⟨fun i j hij ↦ sub_lt_sub_right (hsys.schedule.1 (Nat.add_lt_add_left hij p)) t₀,
      tendsto_atTop_add_const_right atTop (-t₀)
        (hsys.schedule.2.comp ((tendsto_add_atTop_nat p).congr fun k ↦ Nat.add_comm k p))⟩
  let βp := dwellTimeKL B a
  let γp : ℝ → ℝ := fun d ↦ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ (2 * χ d) d + η₂ d
  refine ⟨βp, γp, dwellTimeKL_isClassKL hB_K hB_anti hB_tendsto ha_sched,
    (boundR_comp_isClassKInf hξ₂ hη₂ hξ hη hα₁ hα₂
      ((ODE.isClassKInf_mul_left two_pos).comp hχ)).add hη₂, fun x₀ d₁ d₂ t hpt ↦ ?_⟩
  let d := max ‖d₁‖ ‖d₂‖; have hd0 : 0 ≤ d := le_max_of_le_left (norm_nonneg d₁)
  have h_for_r : ∀ {r : ℝ}, χ d < r → ‖φ t t₀ x₀ d₁ d₂‖ ≤
      βp ‖trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂‖ (t - t₀) +
        (boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ r d + η₂ d) := by
    intro r hr
    by_cases hall : ∀ s ∈ Ioc (τ p) t, r ≤ ‖φ s t₀ x₀ d₁ d₂‖
    · obtain ⟨m, hτm_lt_t, ht_le_m1⟩ := exists_impulse_interval_of_gt_tau0 hsys.schedule
        ((hsys.schedule.1.monotone (Nat.zero_le p)).trans_lt hpt)
      have hp_le_m : p ≤ m := by
        by_contra hlt
        have := hsys.schedule.1.monotone (Nat.succ_le_of_lt (not_le.mp hlt)); linarith
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp_le_m
      have hV_pk : V (trajRight eval₂ g τ φ (p + k) t₀ x₀ d₁ d₂) ≤
          lyapPrimitiveInv φ₁ φ₂ (V (trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂)) (δ * (k : ℝ)) := by
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · simp [lyapPrimitiveInv_zero hφ₁ hφ₂
            ((hα₁.isClassK.nonneg (norm_nonneg _)).trans (hsand _).1)]
        · have h1 := lemma1_inv hin₁ hin₂ hsys hlyap hδ hdwell hA3 hA4 hr le_rfl
            (Nat.lt_add_of_pos_right hk_pos)
            (fun s hs ↦ hall s ⟨hs.1, hs.2.trans hτm_lt_t.le⟩) (Nat.le_add_right p k) le_rfl
          rwa [Nat.add_sub_cancel_left] at h1
      have hxp_nn := norm_nonneg (trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂)
      have hdk_nn : 0 ≤ δ * (k : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg k)
      have hx_pk_le := Dynamics.le_invClassKInf_of_le hα₁ (norm_nonneg _)
        (lyapPrimitiveInv_nonneg hφ₁ hφ₂ (hα₂.isClassK.nonneg hxp_nn) hdk_nn)
        ((hsand _).1.trans (hV_pk.trans ((isClassK_lyapPrimitiveInv hφ₁ hφ₂ hdk_nn).monotoneOn
          ((hα₁.isClassK.nonneg hxp_nn).trans (hsand _).1)
          (hα₂.isClassK.nonneg hxp_nn) (hsand _).2)))
      have hrhs_nn := (Dynamics.isClassKInf_invClassKInf hα₁).isClassK.nonneg
        (lyapPrimitiveInv_nonneg hφ₁ hφ₂ (hα₂.isClassK.nonneg hxp_nn) hdk_nn)
      have hbHat_bnd := (step_flow_bound hin₁.2.1 hsys hη₂ hdwell hflow₂ (Nat.le_add_right p k)
        hτm_lt_t ht_le_m1 x₀ d₁ d₂).trans
        (add_le_add (hξ₂.isClassK.monotoneOn (norm_nonneg _) hrhs_nn hx_pk_le) le_rfl)
      have hb_le_βp : bHat k ‖trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂‖ ≤
          βp ‖trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂‖ (t - t₀) := by
        simpa [B] using le_dwellTimeKL_of_Ioc hB_anti ha_sched (norm_nonneg _)
          ⟨sub_lt_sub_right hτm_lt_t t₀, sub_le_sub_right ht_le_m1 t₀⟩
      have hR_nn :=
        ((hχ.isClassK.nonneg hd0).trans hr.le).trans (le_boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ r d)
      linarith
    · push Not at hall; obtain ⟨t_e, hte_Ioc, hte_lt⟩ := hall
      have hβ_nn : 0 ≤ βp ‖trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂‖ (t - t₀) :=
        (dwellTimeKL_isClassKL hB_K hB_anti hB_tendsto ha_sched).nonneg (norm_nonneg _)
          (sub_nonneg.mpr ((le_tau_firstImpulseIdx hsys.schedule t₀).trans hpt.le))
      rcases eq_or_lt_of_le hte_Ioc.2 with rfl | hte_lt_t
      · have := hte_lt.le.trans (le_boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ r d)
        linarith [hη₂.isClassK.nonneg hd0]
      · have := lemma3_from_time hin₁ hin₂ hsys hlyap hδ hdwell hA3 hA4 hξ₂ hη₂ hflow₂
          hξ hη hg_jump hr hte_Ioc.1.le hte_lt.le hte_lt_t; linarith [hη₂.isClassK.nonneg hd0]
  rcases eq_or_lt_of_le hd0 with hd_eq0 | hd_pos
  · have hχ0 : χ d = 0 := by rw [← hd_eq0, hχ.isClassK.map_zero]
    have hR0 : Tendsto (fun r ↦ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ r d) (𝓝[>] 0) (𝓝 0) := by
      have h0 := ((boundR_left_props hξ₂ hη₂ hξ hη hα₁ hα₂ hd0).1 0 le_rfl).tendsto.mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      rw [← hd_eq0] at h0 ⊢; rwa [boundR_zero_zero hξ₂ hη₂ hξ hη hα₁ hα₂] at h0
    have hlim := ge_of_tendsto (tendsto_const_nhds.add (hR0.add tendsto_const_nhds))
      (eventually_nhdsWithin_of_forall fun r hr ↦ h_for_r (by rw [hχ0]; exact hr))
    have hγ0 : γp d = 0 + η₂ d := by
      dsimp only [γp]; rw [← hd_eq0, hχ.isClassK.map_zero, mul_zero,
        boundR_zero_zero hξ₂ hη₂ hξ hη hα₁ hα₂]
    linarith
  · exact h_for_r (lt_two_mul_self (hχ.isClassK.pos hd_pos))

/-- Single-region corollary of Theorem 1 (`ISS-2.tex:899`) when `G⁺ = ∅` (`G⁻ = X`, `W ≤ 0`
everywhere): takes only the `G⁻` Lyapunov data `(V, α₁, α₂, χ, φ₁, ψ₁)` and `\eqref{A3}`. -/
theorem theorem1_all_Gminus
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig) (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ) (hg : SatisfiesGrowthAssumption φc g)
    (hV_cont : Continuous V)
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂) (hχ : ODE.IsClassKInf χ)
    (hφ₁ : IsClassP φ₁) (hψ₁ : IsClassP ψ₁)
    (hsand : ∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)
    (hflow : ∀ (x₀ : X) (d₁ : 𝒰₁) (T : ℝ), 0 < T → (T : WithTop ℝ) < ε 0 x₀ d₁ →
      ContinuousOn (fun t ↦ V (φc t 0 x₀ d₁)) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, ∃ v' : ℝ, HasDerivWithinAt (fun s ↦ V (φc s 0 x₀ d₁)) v' (Ioi t) t ∧
        (χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ → v' ≤ -φ₁ (V (φc t 0 x₀ d₁))))
    (hg₁ : ∀ (x : X) (μ : U₂), χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₁ (V x))
    (hδ : 0 < δ) (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ) : IsImpulsiveISS φ := by
  have hV0 := lyap_zero_of_sand hα₁ hα₂ hsand
  have hθ₂_pos : 0 < θ₂ := (sub_pos.mpr (hsys.schedule.1 zero_lt_one)).trans_le (hdwell 0).2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let φ₂ : ℝ → ℝ := fun s ↦ (Real.log 2 / (θ₂ + δ)) * s
  let ψ₂ : ℝ → ℝ := fun s ↦ (1 / 2) * s
  have hφ₂ : IsClassP φ₂ := isClassP_mul_left (div_pos hlog2 (add_pos hθ₂_pos hδ))
  have hψ₂ : IsClassP ψ₂ := isClassP_mul_left (by positivity)
  have hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹ := by
    intro a ha
    have hinv : (fun s : ℝ ↦ (φ₂ s)⁻¹) = fun s ↦ (Real.log 2 / (θ₂ + δ))⁻¹ * s⁻¹ := by
      ext s; simp [φ₂, mul_comm]
    rw [hinv, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (mul_pos (by positivity) ha) ha,
      show a / ψ₂ a = 2 by dsimp [ψ₂]; field_simp, inv_div, div_mul_cancel₀ _ hlog2.ne']
  have hlyap : IsISSLyapunovFunction eval₁ φc ε g V (fun x ↦ -V x) α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ := by
    refine ⟨hV_cont, hV_cont.neg, by simp [hV0], ⟨0, by simp [hV0]⟩, ⟨0, by simp [hV0]⟩,
      hα₁, hα₂, hχ, hφ₁, hφ₂, hψ₁, hψ₂, hsand, fun x₀ d₁ T hT hε ↦ ?_,
      fun x μ _ hχμ ↦ hg₁ x μ hχμ, fun x μ hnx hχμ ↦ lyap_origin_jump_zero hα₁ hα₂
        hχ hψ₁ hψ₂ hsand (norm_eq_zero_of_lyap_nonpos hα₁ hsand (by dsimp at hnx; linarith)) hχμ
        (hg₁ x μ hχμ)⟩
    obtain ⟨hv_cont, hderiv⟩ := hflow x₀ d₁ T hT hε
    refine ⟨hv_cont, hv_cont.neg, fun t ht ↦ ?_⟩
    obtain ⟨v', hdv, hv'⟩ := hderiv t ht
    refine ⟨v', -v', hdv, hdv.neg, fun _ hχt ↦ hv' hχt, fun hnx hχt ↦ ?_,
      fun hnx hne _ ↦
        absurd (norm_eq_zero_of_lyap_nonpos hα₁ hsand (by dsimp at hnx; linarith)) hne⟩
    have hx0 := norm_eq_zero_of_lyap_nonpos hα₁ hsand (by dsimp at hnx; linarith)
    have hv_le := hv' hχt
    rw [hx0, hV0, hφ₁.map_zero, neg_zero] at hv_le
    rwa [hx0, hV0, hφ₂.map_zero]
  exact theorem1 hin₁ hin₂ hsys hg hlyap hδ hdwell hA3 hA4

/-- Single-region corollary of Theorem 1 (`ISS-2.tex:899`) when `G⁻ = ∅` (`G⁺ = X`, `0 ≤ W`
everywhere): takes only the `G⁺` Lyapunov data `(V, α₁, α₂, χ, φ₂, ψ₂)` and `\eqref{A4}`. -/
theorem theorem1_all_Gplus
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig) (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ) (hg : SatisfiesGrowthAssumption φc g)
    (hV_cont : Continuous V)
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂) (hχ : ODE.IsClassKInf χ)
    (hφ₂ : IsClassP φ₂) (hψ₂ : IsClassP ψ₂)
    (hsand : ∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)
    (hflow : ∀ (x₀ : X) (d₁ : 𝒰₁) (T : ℝ), 0 < T → (T : WithTop ℝ) < ε 0 x₀ d₁ →
      ContinuousOn (fun t ↦ V (φc t 0 x₀ d₁)) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, ∃ v' : ℝ, HasDerivWithinAt (fun s ↦ V (φc s 0 x₀ d₁)) v' (Ioi t) t ∧
        (χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ → v' ≤ φ₂ (V (φc t 0 x₀ d₁))))
    (hg₂ : ∀ (x : X) (μ : U₂), χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₂ (V x))
    (hδ : 0 < δ) (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹) : IsImpulsiveISS φ := by
  have hV0 := lyap_zero_of_sand hα₁ hα₂ hsand
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := max (δ - θ₁ + 1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let φ₁ : ℝ → ℝ := fun s ↦ (Real.log 2 / M) * s
  let ψ₁ : ℝ → ℝ := fun s ↦ (1 / 2) * s
  have hφ₁ : IsClassP φ₁ := isClassP_mul_left (div_pos hlog2 hM_pos)
  have hψ₁ : IsClassP ψ₁ := isClassP_mul_left (by positivity)
  have hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ := by
    intro a ha
    have hinv : (fun s : ℝ ↦ (φ₁ s)⁻¹) = fun s ↦ (Real.log 2 / M)⁻¹ * s⁻¹ := by
      ext s; simp [φ₁, mul_comm]
    rw [hinv, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha (mul_pos (by positivity) ha),
      show ψ₁ a / a = 2⁻¹ by dsimp [ψ₁]; field_simp, Real.log_inv,
      inv_div, mul_neg, div_mul_cancel₀ _ hlog2.ne']
    linarith [le_max_left (δ - θ₁ + 1) 1]
  have hlyap : IsISSLyapunovFunction eval₁ φc ε g V V α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ := by
    refine ⟨hV_cont, hV_cont, hV0, ⟨0, hV0.ge⟩, ⟨0, hV0.le⟩,
      hα₁, hα₂, hχ, hφ₁, hφ₂, hψ₁, hψ₂, hsand, fun x₀ d₁ T hT hε ↦ ?_,
      fun x μ hnx hχμ ↦ lyap_origin_jump_zero hα₁ hα₂ hχ hψ₂ hψ₁ hsand
        (norm_eq_zero_of_lyap_nonpos hα₁ hsand hnx) hχμ (hg₂ x μ hχμ),
      fun x μ _ hχμ ↦ hg₂ x μ hχμ⟩
    obtain ⟨hv_cont, hderiv⟩ := hflow x₀ d₁ T hT hε
    refine ⟨hv_cont, hv_cont, fun t ht ↦ ?_⟩
    obtain ⟨v', hdv, hv'⟩ := hderiv t ht
    refine ⟨v', v', hdv, hdv, fun hnx hχt ↦ ?_, fun _ hχt ↦ hv' hχt,
      fun hnx hne _ ↦ absurd (norm_eq_zero_of_lyap_nonpos hα₁ hsand hnx.le) hne⟩
    have hx0 := norm_eq_zero_of_lyap_nonpos hα₁ hsand hnx
    have hv_le := hv' hχt
    rw [hx0, hV0, hφ₂.map_zero] at hv_le
    rwa [hx0, hV0, hφ₁.map_zero, neg_zero]
  exact theorem1 hin₁ hin₂ hsys hg hlyap hδ hdwell hA3 hA4

end Theorem1

end Papers.arxiv_2106_11224

end

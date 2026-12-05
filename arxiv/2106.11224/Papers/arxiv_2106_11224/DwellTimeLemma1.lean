module

public import Papers.arxiv_2106_11224.ImpulsiveSystem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Real.ExtremaDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
# Initial-Interval Reduction, Comparison Integral, and Dwell-Time Decrease (`lemma1`)

Foundational comparison-integral and step-wise Lyapunov decrease lemmas for Section 4 of
Dashkovskiy and Slynko (`arXiv:2106.11224v1`):

1. **Initial-interval reduction (`proposition1`)**: reduces global `IsImpulsiveISS` over `[t₀, ∞)`
   to an ISS estimate on `(τ (firstImpulseIdx τ t₀), ∞)` in terms of the post-jump state
   `trajRight eval₂ g τ φ (firstImpulseIdx τ t₀) t₀ x d₁ d₂`.
2. **Comparison integral and inverse (`lyapMinRate`, `lyapPrimitive`, `lyapPrimitiveInv`)**:
   minimum decay rate $\widehat{\varphi}(s) = \min\{\varphi_1(s), \varphi_2(s), s\}$, reciprocal
   primitive $F(s, q) = \int_s^q \widehat{\varphi}(r)^{-1}\,dr$, blow-up as $s \to 0^+$, and the
   right inverse $F^{-1}(q, \tau)$ with its class-$\mathcal{K}$ and vanishing properties.
3. **Chetaev invariance and step-wise Lyapunov decrease (`lemma1`, `lemma1_lt`, `lemma1_inv`)**:
   along intervals where `‖φ t‖ ≥ r > χ d`, establishes forward invariance of $G^+$ and the
   quantitative dwell-time bound $F(v(\tau_l^+), v(\tau_p^+)) \ge \delta(l - p)$ as well as the
   unconditional inverse bound $v(\tau_l^+) \le F^{-1}(v(\tau_p^+), \delta(l - p))$.

## Source correspondence

* `ISS-2.tex` (`arXiv:2106.11224v1`, Section 4):
  * Proposition: `proposition1`.
  * Remark: `lyapMinRate`, `lyapPrimitive`, `lyapPrimitiveInv` and API.
  * Lemma: `lemma1_lt`, `lemma1`, `lemma1_inv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_11224

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Comparison Function Helpers and Proposition 1 (`prop1`) -/

section ComparisonHelpers

private lemma continuousOn_max {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun x ↦ max (f x) (g x)) s :=
  fun x hx ↦ (hf x hx).max (hg x hx)

private lemma continuousOn_min {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun x ↦ min (f x) (g x)) s :=
  fun x hx ↦ (hf x hx).min (hg x hx)

private lemma isClassK_add_isClassKInf {f g : ℝ → ℝ} (hf : ODE.IsClassK f)
    (hg : ODE.IsClassKInf g) : ODE.IsClassKInf (fun r ↦ f r + g r) := by
  refine ⟨hf.add hg.isClassK, Filter.tendsto_atTop.mpr fun b ↦ ?_⟩
  filter_upwards [hg.tendsto_atTop.eventually_ge_atTop b,
    Filter.eventually_ge_atTop (0 : ℝ)] with r hgb hr0
  linarith [hf.nonneg hr0]

private lemma isClassK_max {f g : ℝ → ℝ} (hf : ODE.IsClassK f) (hg : ODE.IsClassK g) :
    ODE.IsClassK (fun r ↦ max (f r) (g r)) := by
  refine ⟨continuousOn_max hf.continuousOn hg.continuousOn,
    by simp [hf.map_zero, hg.map_zero], ?_⟩
  intro a ha b hb hab
  exact max_lt_max (hf.strictMonoOn ha hb hab) (hg.strictMonoOn ha hb hab)

private lemma isClassKInf_max {f g : ℝ → ℝ} (hf : ODE.IsClassKInf f) (hg : ODE.IsClassKInf g) :
    ODE.IsClassKInf (fun r ↦ max (f r) (g r)) :=
  ⟨isClassK_max hf.isClassK hg.isClassK,
    tendsto_atTop_mono (fun r ↦ le_max_left (f r) (g r)) hf.tendsto_atTop⟩

private lemma isClassKL_max {β₁ β₂ : ℝ → ℝ → ℝ} (h₁ : IsClassKL β₁)
    (h₂ : IsClassKL β₂) : IsClassKL (fun r t ↦ max (β₁ r t) (β₂ r t)) := by
  refine ⟨fun t ht ↦ isClassK_max (h₁.isClassK_left ht) (h₂.isClassK_left ht),
    fun r hr ↦ ⟨continuousOn_max (h₁.continuousOn_right hr) (h₂.continuousOn_right hr),
      fun t ht ↦ le_max_of_le_left (h₁.nonneg hr ht), fun t₁ ht₁ t₂ ht₂ hle ↦ ?_, ?_⟩⟩
  · exact max_le_max (h₁.antitoneOn_right hr ht₁ ht₂ hle) (h₂.antitoneOn_right hr ht₁ ht₂ hle)
  · simpa only [max_self] using (h₁.tendsto_right hr).max (h₂.tendsto_right hr)

private lemma isClassKL_damped_shift {ξ : ℝ → ℝ} (hξ : ODE.IsClassK ξ) (Δ : ℝ) :
    IsClassKL (fun s dt ↦ ξ s * Real.exp (-max (dt - Δ) 0)) := by
  refine ⟨fun dt _ ↦ ?_, fun s hs ↦ ⟨?_, fun dt _ ↦ ?_, ?_, ?_⟩⟩
  · simpa only [mul_comm] using hξ.const_mul (Real.exp_pos (-max (dt - Δ) 0))
  · exact continuousOn_const.mul
      (Real.continuous_exp.comp
        ((continuous_id.sub continuous_const).max continuous_const).neg).continuousOn
  · exact mul_nonneg (hξ.nonneg hs) (Real.exp_nonneg _)
  · intro t₁ _ t₂ _ hle
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hξ.nonneg hs)
    linarith [max_le_max_right (0 : ℝ) (sub_le_sub_right hle Δ)]
  · have hlim : Tendsto (fun dt : ℝ ↦ -(dt - Δ)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B + Δ, fun dt hdt ↦ by linarith⟩)
    have hlim_exp : Tendsto (fun dt : ℝ ↦ Real.exp (-max (dt - Δ) 0)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp hlim).congr' ?_
      filter_upwards [eventually_ge_atTop Δ] with dt hdt
      simp [sub_nonneg.mpr hdt]
    simpa only [mul_zero] using hlim_exp.const_mul (ξ s)

end ComparisonHelpers

section Proposition1

/-- Reduction of global `IsImpulsiveISS` on `[t₀, ∞)` to a post-`τ (firstImpulseIdx τ t₀)` ISS
estimate in terms of `trajRight eval₂ g τ φ (firstImpulseIdx τ t₀) t₀ x d₁ d₂`. -/
theorem proposition1
    {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup U₁] [NormedAddCommGroup 𝒰₁]
    [NormedAddCommGroup U₂] [NormedAddCommGroup 𝒰₂]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {constSig : U₁ → 𝒰₁}
    {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ}
    {g : X → U₂ → X} {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig)
    (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (hg : SatisfiesGrowthAssumption φc g)
    (hpost : ∀ t₀ : ℝ, ∃ (βp : ℝ → ℝ → ℝ) (γp : ℝ → ℝ),
      IsClassKL βp ∧ ODE.IsClassKInf γp ∧
        ∀ (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) (t : ℝ), τ (firstImpulseIdx τ t₀) < t →
          ‖φ t t₀ x d₁ d₂‖ ≤
            βp ‖trajRight eval₂ g τ φ (firstImpulseIdx τ t₀) t₀ x d₁ d₂‖ (t - t₀) +
              γp (max ‖d₁‖ ‖d₂‖)) :
    IsImpulsiveISS φ := by
  intro t₀
  let p := firstImpulseIdx τ t₀
  have hΔ : 0 ≤ τ p - t₀ := sub_nonneg.mpr (le_tau_firstImpulseIdx hsys.schedule t₀)
  obtain ⟨ξτ, ητ, hξτ, hητ, hflow_bnd⟩ := hg.1 (τ p - t₀) hΔ
  obtain ⟨ξ, η, hξ, hη, hg_bnd⟩ := hg.2
  obtain ⟨βp, γp, hβp, hγp, hpost_bnd⟩ := hpost t₀
  let ξHat : ℝ → ℝ := fun s ↦ ξ (2 * ξτ s)
  let ηHat : ℝ → ℝ := fun s ↦ ξ (2 * ητ s) + η s
  have hξHat : ODE.IsClassKInf ξHat := hξ.comp ((ODE.isClassKInf_mul_left two_pos).comp hξτ)
  have hηHat : ODE.IsClassKInf ηHat :=
    (hξ.comp ((ODE.isClassKInf_mul_left two_pos).comp hητ)).add hη
  let b : ℝ → ℝ → ℝ := fun s dt ↦ ξτ s * Real.exp (-max (dt - (τ p - t₀)) 0)
  let βHat : ℝ → ℝ → ℝ := fun s dt ↦ βp (2 * ξHat s) dt
  let γHat : ℝ → ℝ := fun s ↦ βp (2 * ηHat s) 0 + γp s
  have hb := isClassKL_damped_shift hξτ.isClassK (τ p - t₀)
  have hβHat := hβp.comp_left ((ODE.isClassK_mul_left two_pos).comp hξHat.isClassK)
  have hγHat := isClassK_add_isClassKInf
    ((hβp.isClassK_left le_rfl).comp ((ODE.isClassK_mul_left two_pos).comp hηHat.isClassK)) hγp
  refine ⟨fun s dt ↦ max (b s dt) (βHat s dt), fun s ↦ max (γHat s) (ητ s),
    isClassKL_max hb hβHat, isClassKInf_max hγHat hητ, fun x d₁ d₂ t ht₀ ↦ ?_⟩
  let d := max ‖d₁‖ ‖d₂‖
  have hd0 : 0 ≤ d := le_max_of_le_left (norm_nonneg d₁)
  have hfirst_bnd : ∀ {s : ℝ}, t₀ ≤ s → s ≤ τ p → ‖φ s t₀ x d₁ d₂‖ ≤ ξτ ‖x‖ + ητ d := by
    intro s hs₀ hsp
    rw [hsys.eq_flow_first hs₀ hsp, hsys.cts.flow_eq_shift hs₀ (hsys.lt_horizon_first hsp x d₁)]
    exact (hflow_bnd (s - t₀) ⟨sub_nonneg.mpr hs₀, sub_le_sub_right hsp t₀⟩ x (shift t₀ d₁)).trans
      (add_le_add le_rfl (hητ.isClassK.monotoneOn (norm_nonneg _) hd0
        ((hin₁.2.1 d₁ t₀).trans (le_max_left _ _))))
  rcases le_or_gt t (τ p) with htp | hpt
  · have hb_eq : b ‖x‖ (t - t₀) = ξτ ‖x‖ := by
      dsimp only [b]; rw [show t - t₀ - (τ p - t₀) = t - τ p by ring,
        max_eq_right (sub_nonpos.mpr htp), neg_zero, Real.exp_zero, mul_one]
    calc ‖φ t t₀ x d₁ d₂‖ ≤ ξτ ‖x‖ + ητ d := hfirst_bnd ht₀ htp
      _ = b ‖x‖ (t - t₀) + ητ d := by rw [hb_eq]
      _ ≤ max (b ‖x‖ (t - t₀)) (βHat ‖x‖ (t - t₀)) + max (γHat d) (ητ d) :=
        add_le_add (le_max_left _ _) (le_max_right _ _)
  · have hτp_bnd := hfirst_bnd (le_tau_firstImpulseIdx hsys.schedule t₀) le_rfl
    have hr_bnd : ‖trajRight eval₂ g τ φ p t₀ x d₁ d₂‖ ≤ ξHat ‖x‖ + ηHat d := by
      have hg1 := hg_bnd (φ (τ p) t₀ x d₁ d₂) (eval₂ d₂ p)
      have hξm := hξ.isClassK.monotoneOn (norm_nonneg _)
        (add_nonneg (hξτ.isClassK.nonneg (norm_nonneg x)) (hητ.isClassK.nonneg hd0)) hτp_bnd
      have hadd := classK_add_le hξ.isClassK (hξτ.isClassK.nonneg (norm_nonneg x))
        (hητ.isClassK.nonneg hd0)
      have hηm := hη.isClassK.monotoneOn (norm_nonneg _) hd0 ((hin₂ d₂ p).trans (le_max_right _ _))
      change ‖g (φ (τ p) t₀ x d₁ d₂) (eval₂ d₂ p)‖ ≤ ξ (2 * ξτ ‖x‖) + (ξ (2 * ητ d) + η d)
      linarith
    have hdt : 0 ≤ t - t₀ := sub_nonneg.mpr ht₀
    have hpost_t := hpost_bnd x d₁ d₂ t hpt
    have hβ_mono := (hβp.isClassK_left hdt).monotoneOn (norm_nonneg _)
      (add_nonneg (hξHat.isClassK.nonneg (norm_nonneg x)) (hηHat.isClassK.nonneg hd0)) hr_bnd
    have hβ_add := classK_add_le (hβp.isClassK_left hdt)
      (hξHat.isClassK.nonneg (norm_nonneg x)) (hηHat.isClassK.nonneg hd0)
    have hβ_anti := hβp.antitoneOn_right (mul_nonneg two_pos.le (hηHat.isClassK.nonneg hd0))
      le_rfl hdt hdt
    calc ‖φ t t₀ x d₁ d₂‖ ≤ βp ‖trajRight eval₂ g τ φ p t₀ x d₁ d₂‖ (t - t₀) + γp d := hpost_t
      _ ≤ βHat ‖x‖ (t - t₀) + γHat d := by dsimp [βHat, γHat]; linarith
      _ ≤ max (b ‖x‖ (t - t₀)) (βHat ‖x‖ (t - t₀)) + max (γHat d) (ητ d) :=
        add_le_add (le_max_right _ _) (le_max_left _ _)

end Proposition1

/-! ### 2. Comparison Rate `lyapMinRate`, Primitive `lyapPrimitive`, and Inverse
`lyapPrimitiveInv` -/

section ComparisonIntegral

/-- Minimum positive-definite decay rate
$\widehat{\varphi}(s) = \min\{\varphi_1(s), \varphi_2(s), s\}$. -/
def lyapMinRate (φ₁ φ₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  min (φ₁ s) (min (φ₂ s) s)

theorem lyapMinRate_def (φ₁ φ₂ : ℝ → ℝ) (s : ℝ) :
    lyapMinRate φ₁ φ₂ s = min (φ₁ s) (min (φ₂ s) s) :=
  rfl

lemma lyapMinRate_le_left (φ₁ φ₂ : ℝ → ℝ) (s : ℝ) : lyapMinRate φ₁ φ₂ s ≤ φ₁ s :=
  min_le_left _ _

lemma lyapMinRate_le_mid (φ₁ φ₂ : ℝ → ℝ) (s : ℝ) : lyapMinRate φ₁ φ₂ s ≤ φ₂ s :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma lyapMinRate_le_id (φ₁ φ₂ : ℝ → ℝ) (s : ℝ) : lyapMinRate φ₁ φ₂ s ≤ s :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma lyapMinRate_pos {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂) {s : ℝ}
    (hs : 0 < s) : 0 < lyapMinRate φ₁ φ₂ s :=
  lt_min (h₁.pos hs) (lt_min (h₂.pos hs) hs)

lemma lyapMinRate_continuousOn {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂) :
    ContinuousOn (lyapMinRate φ₁ φ₂) (Ici 0) :=
  continuousOn_min h₁.continuousOn (continuousOn_min h₂.continuousOn continuousOn_id)

lemma isClassP_lyapMinRate {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂) :
    IsClassP (lyapMinRate φ₁ φ₂) := by
  refine ⟨lyapMinRate_continuousOn h₁ h₂, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact le_min (h₁.nonneg hr) (le_min (h₂.nonneg hr) hr)
  · refine ⟨fun heq ↦ ?_, fun heq ↦ by simp [lyapMinRate, heq, h₁.map_zero, h₂.map_zero]⟩
    by_contra hne
    have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hne)
    exact (lyapMinRate_pos h₁ h₂ hr_pos).ne' heq

private lemma continuousOn_inv_isClassP {φ : ℝ → ℝ} (hφ : IsClassP φ) :
    ContinuousOn (fun r ↦ (φ r)⁻¹) (Ioi 0) :=
  (hφ.continuousOn.mono Ioi_subset_Ici_self).inv₀ fun _ hr ↦ (hφ.pos hr).ne'

private lemma intervalIntegrable_inv_isClassP {φ : ℝ → ℝ} (hφ : IsClassP φ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun r ↦ (φ r)⁻¹) volume a b := by
  have hsub : uIcc a b ⊆ Ioi 0 := fun r hr ↦
    lt_of_lt_of_le (lt_min ha hb) ((Set.mem_uIcc.mp hr).elim (fun h ↦ (min_le_left _ _).trans h.1)
      (fun h ↦ (min_le_right _ _).trans h.1))
  exact ((continuousOn_inv_isClassP hφ).mono hsub).intervalIntegrable

private lemma integrableOn_inv_isClassP {φ : ℝ → ℝ} (hφ : IsClassP φ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntegrableOn (fun r ↦ (φ r)⁻¹) (uIcc a b) volume := by
  have hsub : uIcc a b ⊆ Ioi 0 := fun r hr ↦
    lt_of_lt_of_le (lt_min ha hb) ((Set.mem_uIcc.mp hr).elim (fun h ↦ (min_le_left _ _).trans h.1)
      (fun h ↦ (min_le_right _ _).trans h.1))
  exact ((continuousOn_inv_isClassP hφ).mono hsub).integrableOn_Icc

private lemma integral_inv_isClassP_pos {φ : ℝ → ℝ} (hφ : IsClassP φ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : 0 < ∫ r in a..b, (φ r)⁻¹ := by
  have hcont : ContinuousOn (fun r ↦ (φ r)⁻¹) (Icc a b) :=
    (continuousOn_inv_isClassP hφ).mono fun r hr ↦ ha.trans_le hr.1
  obtain ⟨r₀, hr₀, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab.le⟩ hcont
  have hm_pos : 0 < (φ r₀)⁻¹ := inv_pos.mpr (hφ.pos (ha.trans_le hr₀.1))
  have hle : (φ r₀)⁻¹ * (b - a) ≤ ∫ r in a..b, (φ r)⁻¹ := by
    have hconst : (φ r₀)⁻¹ * (b - a) = ∫ _ in a..b, (φ r₀)⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (intervalIntegrable_inv_isClassP hφ ha (ha.trans hab)) fun r hr ↦ hr₀_min hr
  exact lt_of_lt_of_le (mul_pos hm_pos (sub_pos.mpr hab)) hle

/-- Reciprocal primitive $F(s, q) = \int_s^q \widehat{\varphi}(r)^{-1}\,dr$ associated with
`lyapMinRate φ₁ φ₂`. -/
def lyapPrimitive (φ₁ φ₂ : ℝ → ℝ) (s q : ℝ) : ℝ :=
  ∫ r in s..q, (lyapMinRate φ₁ φ₂ r)⁻¹

theorem lyapPrimitive_def (φ₁ φ₂ : ℝ → ℝ) (s q : ℝ) :
    lyapPrimitive φ₁ φ₂ s q = ∫ r in s..q, (lyapMinRate φ₁ φ₂ r)⁻¹ :=
  rfl

@[simp]
theorem lyapPrimitive_self (φ₁ φ₂ : ℝ → ℝ) (q : ℝ) : lyapPrimitive φ₁ φ₂ q q = 0 :=
  intervalIntegral.integral_same

theorem lyapPrimitive_add {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {s z q : ℝ} (hs : 0 < s) (hz : 0 < z) (hq : 0 < q) :
    lyapPrimitive φ₁ φ₂ s z + lyapPrimitive φ₁ φ₂ z q = lyapPrimitive φ₁ φ₂ s q := by
  have hm := isClassP_lyapMinRate h₁ h₂
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_isClassP hm hs hz) (intervalIntegrable_inv_isClassP hm hz hq)

theorem lyapPrimitive_pos {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {s q : ℝ} (hs : 0 < s) (hsq : s < q) : 0 < lyapPrimitive φ₁ φ₂ s q :=
  integral_inv_isClassP_pos (isClassP_lyapMinRate h₁ h₂) hs hsq

theorem lyapPrimitive_nonneg_iff {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {s q : ℝ} (hs : 0 < s) (hq : 0 < q) : 0 ≤ lyapPrimitive φ₁ φ₂ s q ↔ s ≤ q := by
  refine ⟨fun hnonneg ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt
    have hqs : q < s := not_le.mp hlt
    have hpos := lyapPrimitive_pos h₁ h₂ hq hqs
    have hadd := lyapPrimitive_add h₁ h₂ hq hs hq
    rw [lyapPrimitive_self] at hadd
    linarith
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · exact (lyapPrimitive_pos h₁ h₂ hs hlt).le

theorem lyapPrimitive_strictAnti_left {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q : ℝ} (hq : 0 < q) : StrictAntiOn (fun s ↦ lyapPrimitive φ₁ φ₂ s q) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hadd := lyapPrimitive_add h₁ h₂ hs₁ hs₂ hq
  have hpos := lyapPrimitive_pos h₁ h₂ hs₁ hlt
  linarith

theorem lyapPrimitive_strictMono_right {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {s : ℝ} (hs : 0 < s) : StrictMonoOn (fun q ↦ lyapPrimitive φ₁ φ₂ s q) (Ioi 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hadd := lyapPrimitive_add h₁ h₂ hs hq₁ hq₂
  have hpos := lyapPrimitive_pos h₁ h₂ hq₁ hlt
  linarith

private lemma continuousOn_lyapMinRate_prim {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun s ↦ ∫ r in a..s, (lyapMinRate φ₁ φ₂ r)⁻¹) (Icc a b) := by
  have hint := integrableOn_inv_isClassP (isClassP_lyapMinRate h₁ h₂) ha (ha.trans_le hab)
  simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint

theorem lyapPrimitive_continuousOn_left {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q : ℝ} (hq : 0 < q) : ContinuousOn (fun s ↦ lyapPrimitive φ₁ φ₂ s q) (Ioi 0) := by
  intro s₀ hs₀
  have ha_pos : 0 < s₀ / 2 := half_pos hs₀
  have hle : s₀ / 2 ≤ max q (s₀ + 1) := by linarith [le_max_right q (s₀ + 1)]
  have hmem : Icc (s₀ / 2) (max q (s₀ + 1)) ∈ 𝓝[Ioi 0] s₀ :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith [Set.mem_Ioi.mp hs₀])
      (lt_of_lt_of_le (by linarith) (le_max_right q (s₀ + 1))))
  have hsub :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ lyapPrimitive φ₁ φ₂ (s₀ / 2) q) _).sub
      (continuousOn_lyapMinRate_prim h₁ h₂ ha_pos hle)
  have hcongr : EqOn (fun s ↦ lyapPrimitive φ₁ φ₂ s q)
      (fun s ↦ lyapPrimitive φ₁ φ₂ (s₀ / 2) q - ∫ r in (s₀ / 2)..s, (lyapMinRate φ₁ φ₂ r)⁻¹)
      (Icc (s₀ / 2) (max q (s₀ + 1))) := fun s hs ↦ by
    have hadd := lyapPrimitive_add h₁ h₂ ha_pos (ha_pos.trans_le hs.1) hq
    rw [lyapPrimitive_def (s := s₀ / 2) (q := s)] at hadd; linarith
  exact ((hsub.congr hcongr) s₀
    ⟨by linarith, le_max_of_le_right (by linarith)⟩).mono_of_mem_nhdsWithin hmem

theorem lyapPrimitive_continuousOn_right {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {s : ℝ} (hs : 0 < s) : ContinuousOn (fun q ↦ lyapPrimitive φ₁ φ₂ s q) (Ioi 0) := by
  intro q₀ hq₀
  have ha_pos : 0 < q₀ / 2 := half_pos hq₀
  have hle : q₀ / 2 ≤ max s (q₀ + 1) := by linarith [le_max_right s (q₀ + 1)]
  have hmem : Icc (q₀ / 2) (max s (q₀ + 1)) ∈ 𝓝[Ioi 0] q₀ :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith [Set.mem_Ioi.mp hq₀])
      (lt_of_lt_of_le (by linarith) (le_max_right s (q₀ + 1))))
  have hadd :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ lyapPrimitive φ₁ φ₂ s (q₀ / 2)) _).add
      (continuousOn_lyapMinRate_prim h₁ h₂ ha_pos hle)
  have hcongr : EqOn (fun q ↦ lyapPrimitive φ₁ φ₂ s q)
      (fun q ↦ lyapPrimitive φ₁ φ₂ s (q₀ / 2) + ∫ r in (q₀ / 2)..q, (lyapMinRate φ₁ φ₂ r)⁻¹)
      (Icc (q₀ / 2) (max s (q₀ + 1))) := fun q hq ↦
    (lyapPrimitive_add h₁ h₂ hs ha_pos (ha_pos.trans_le hq.1)).symm
  exact ((hadd.congr hcongr) q₀
    ⟨by linarith, le_max_of_le_right (by linarith)⟩).mono_of_mem_nhdsWithin hmem

/-- Divergence `F(s, q) → +∞` as `s → 0⁺` for any fixed `q > 0`. -/
theorem tendsto_lyapPrimitive_nhdsGT_zero {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q : ℝ} (hq : 0 < q) : Tendsto (fun s ↦ lyapPrimitive φ₁ φ₂ s q) (𝓝[>] 0) atTop := by
  have hm := isClassP_lyapMinRate h₁ h₂
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (q / s)) (𝓝[>] 0) atTop := by
    have hdiv : Tendsto (fun s : ℝ ↦ q / s) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hq tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp hdiv
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsGT hq] with s hs
  have hinv_id : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume s q := by
    have hsub : uIcc s q ⊆ {0}ᶜ := fun r hr h0 ↦ by
      rw [uIcc_of_le hs.2.le] at hr
      simp only [mem_singleton_iff] at h0
      linarith [hs.1, hr.1]
    exact ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono hsub)
  have hle_int : ∫ r in s..q, r⁻¹ ≤ lyapPrimitive φ₁ φ₂ s q := by
    refine intervalIntegral.integral_mono_on hs.2.le hinv_id
      (intervalIntegrable_inv_isClassP hm hs.1 hq) fun r hr ↦ ?_
    have hr_pos : 0 < r := hs.1.trans_le hr.1
    exact inv_anti₀ (lyapMinRate_pos h₁ h₂ hr_pos) (lyapMinRate_le_id φ₁ φ₂ r)
  have hlog_eq : ∫ r in s..q, r⁻¹ = Real.log (q / s) := integral_inv_of_pos hs.1 hq
  linarith

theorem exists_lyapPrimitive_eq {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q τ : ℝ} (hq : 0 < q) (hτ : 0 ≤ τ) :
    ∃ s ∈ Ioc 0 q, lyapPrimitive φ₁ φ₂ s q = τ := by
  obtain ⟨s₀, hs₀_ge, hs₀_mem⟩ :=
    (((tendsto_lyapPrimitive_nhdsGT_zero h₁ h₂ hq).eventually_ge_atTop τ).and
      (Ioo_mem_nhdsGT hq)).exists
  have hcont : ContinuousOn (fun s ↦ lyapPrimitive φ₁ φ₂ s q) (Icc s₀ q) :=
    (lyapPrimitive_continuousOn_left h₁ h₂ hq).mono fun s hs ↦ hs₀_mem.1.trans_le hs.1
  have hmem : τ ∈ Icc (lyapPrimitive φ₁ φ₂ q q) (lyapPrimitive φ₁ φ₂ s₀ q) := by
    simpa [lyapPrimitive_self] using ⟨hτ, hs₀_ge⟩
  obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' hs₀_mem.2.le hcont hmem
  exact ⟨s, ⟨hs₀_mem.1.trans_le hs.1, hs.2⟩, hseq⟩

/-- Right inverse `F⁻¹(q, τ)` solving `lyapPrimitive φ₁ φ₂ s q = τ` for `s ∈ (0, q]` when `q > 0`
and `τ ≥ 0`, extended by `0` outside that domain. -/
def lyapPrimitiveInv (φ₁ φ₂ : ℝ → ℝ) (q τ : ℝ) : ℝ :=
  if 0 < q ∧ 0 ≤ τ then
    Function.invFunOn (fun s ↦ lyapPrimitive φ₁ φ₂ s q) (Ioc 0 q) τ
  else 0

theorem lyapPrimitiveInv_def (φ₁ φ₂ : ℝ → ℝ) (q τ : ℝ) :
    lyapPrimitiveInv φ₁ φ₂ q τ =
      if 0 < q ∧ 0 ≤ τ then
        Function.invFunOn (fun s ↦ lyapPrimitive φ₁ φ₂ s q) (Ioc 0 q) τ
      else 0 :=
  rfl

@[simp]
theorem lyapPrimitiveInv_map_zero_left (φ₁ φ₂ : ℝ → ℝ) (τ : ℝ) :
    lyapPrimitiveInv φ₁ φ₂ 0 τ = 0 := by
  simp [lyapPrimitiveInv]

lemma lyapPrimitiveInv_mem {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q τ : ℝ} (hq : 0 < q) (hτ : 0 ≤ τ) :
    lyapPrimitiveInv φ₁ φ₂ q τ ∈ Ioc 0 q := by
  have hex := exists_lyapPrimitive_eq h₁ h₂ hq hτ
  simp only [lyapPrimitiveInv, hq, hτ, and_self, ↓reduceIte]
  exact Function.invFunOn_mem hex

lemma lyapPrimitiveInv_nonneg {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q τ : ℝ} (hq : 0 ≤ q) (hτ : 0 ≤ τ) : 0 ≤ lyapPrimitiveInv φ₁ φ₂ q τ := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp
  · exact (lyapPrimitiveInv_mem h₁ h₂ hq_pos hτ).1.le

theorem lyapPrimitive_lyapPrimitiveInv {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q τ : ℝ} (hq : 0 < q) (hτ : 0 ≤ τ) :
    lyapPrimitive φ₁ φ₂ (lyapPrimitiveInv φ₁ φ₂ q τ) q = τ := by
  have hex := exists_lyapPrimitive_eq h₁ h₂ hq hτ
  simp only [lyapPrimitiveInv, hq, hτ, and_self, ↓reduceIte]
  exact Function.invFunOn_eq hex

theorem lyapPrimitiveInv_lyapPrimitive {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {s q : ℝ} (hs : 0 < s) (hsq : s ≤ q) :
    lyapPrimitiveInv φ₁ φ₂ q (lyapPrimitive φ₁ φ₂ s q) = s := by
  have hq : 0 < q := hs.trans_le hsq
  have hτ : 0 ≤ lyapPrimitive φ₁ φ₂ s q :=
    (lyapPrimitive_nonneg_iff h₁ h₂ hs hq).mpr hsq
  have hmem := lyapPrimitiveInv_mem h₁ h₂ hq hτ
  have heq := lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq hτ
  exact (lyapPrimitive_strictAnti_left h₁ h₂ hq).injOn hmem.1 hs heq

theorem lyapPrimitiveInv_zero {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q : ℝ} (hq : 0 ≤ q) : lyapPrimitiveInv φ₁ φ₂ q 0 = q := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp
  · simpa [lyapPrimitive_self] using lyapPrimitiveInv_lyapPrimitive h₁ h₂ hq_pos le_rfl

/-- Inverse monotonicity: if `τ ≤ F(s, q)` (`s, q > 0`, `τ ≥ 0`), then `s ≤ F⁻¹(q, τ)`. -/
theorem le_lyapPrimitiveInv_of_le {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {s q τ : ℝ} (hs : 0 < s) (hq : 0 < q) (hτ : 0 ≤ τ) (hle : τ ≤ lyapPrimitive φ₁ φ₂ s q) :
    s ≤ lyapPrimitiveInv φ₁ φ₂ q τ := by
  by_contra hlt
  have hgt : lyapPrimitiveInv φ₁ φ₂ q τ < s := not_le.mp hlt
  have hinv_pos : 0 < lyapPrimitiveInv φ₁ φ₂ q τ := (lyapPrimitiveInv_mem h₁ h₂ hq hτ).1
  have hltF := lyapPrimitive_strictAnti_left h₁ h₂ hq hinv_pos hs hgt
  dsimp only at hltF
  rw [lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq hτ] at hltF
  linarith

/-- Strict antitonicity in the second argument: `τ ↦ F⁻¹(q, τ)` is strictly decreasing on `[0, ∞)`
for fixed `q > 0`. -/
theorem lyapPrimitiveInv_strictAnti_right {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q : ℝ} (hq : 0 < q) : StrictAntiOn (fun τ ↦ lyapPrimitiveInv φ₁ φ₂ q τ) (Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hm₁ := lyapPrimitiveInv_mem h₁ h₂ hq hτ₁
  have hm₂ := lyapPrimitiveInv_mem h₁ h₂ hq hτ₂
  by_contra hle
  have h12 : lyapPrimitiveInv φ₁ φ₂ q τ₁ ≤ lyapPrimitiveInv φ₁ φ₂ q τ₂ := not_lt.mp hle
  have hanti := (lyapPrimitive_strictAnti_left h₁ h₂ hq).antitoneOn hm₁.1 hm₂.1 h12
  rw [lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq hτ₁,
    lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq hτ₂] at hanti
  linarith

/-- Strict monotonicity in the first argument: `q ↦ F⁻¹(q, τ)` is strictly increasing on `[0, ∞)`
for fixed `τ ≥ 0`. -/
theorem lyapPrimitiveInv_strictMono_left {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {τ : ℝ} (hτ : 0 ≤ τ) : StrictMonoOn (fun q ↦ lyapPrimitiveInv φ₁ φ₂ q τ) (Ici 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  rcases eq_or_lt_of_le hq₁ with rfl | hq₁_pos
  · simp only [lyapPrimitiveInv_map_zero_left]
    exact (lyapPrimitiveInv_mem h₁ h₂ hlt hτ).1
  · have hq₂_pos : 0 < q₂ := hq₁_pos.trans hlt
    have hm₁ := lyapPrimitiveInv_mem h₁ h₂ hq₁_pos hτ
    have hm₂ := lyapPrimitiveInv_mem h₁ h₂ hq₂_pos hτ
    have hltR := lyapPrimitive_strictMono_right h₁ h₂ hm₁.1 hq₁_pos hq₂_pos hlt
    have heq1 := lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq₁_pos hτ
    have heq2 := lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq₂_pos hτ
    by_contra hle
    have h21 : lyapPrimitiveInv φ₁ φ₂ q₂ τ ≤ lyapPrimitiveInv φ₁ φ₂ q₁ τ := not_lt.mp hle
    have hanti := (lyapPrimitive_strictAnti_left h₁ h₂ hq₂_pos).antitoneOn hm₂.1 hm₁.1 h21
    dsimp only at hltR hanti
    linarith

theorem lyapPrimitiveInv_continuousOn_left {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {τ : ℝ} (hτ : 0 ≤ τ) : ContinuousOn (fun q ↦ lyapPrimitiveInv φ₁ φ₂ q τ) (Ici 0) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact continuousOn_id.congr fun q hq ↦ lyapPrimitiveInv_zero h₁ h₂ hq
  · intro q₀ hq₀
    rcases eq_or_lt_of_le hq₀ with rfl | hq₀_pos
    · have hid : Tendsto (fun q : ℝ ↦ q) (𝓝[Ici 0] 0) (𝓝 0) :=
        continuousWithinAt_id (x := (0 : ℝ)) |>.tendsto
      have hzero : Tendsto (fun q ↦ lyapPrimitiveInv φ₁ φ₂ q τ) (𝓝[Ici 0] 0) (𝓝 0) :=
        squeeze_zero'
          (eventually_nhdsWithin_of_forall fun q hq ↦ lyapPrimitiveInv_nonneg h₁ h₂ hq hτ)
          (eventually_nhdsWithin_of_forall fun q hq ↦ by
            rcases eq_or_lt_of_le hq with rfl | hq_pos
            · simp
            · exact (lyapPrimitiveInv_mem h₁ h₂ hq_pos hτ).2) hid
      simpa only [ContinuousWithinAt, lyapPrimitiveInv_map_zero_left] using hzero
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      let s₀ := lyapPrimitiveInv φ₁ φ₂ q₀ τ
      have hs₀_mem := lyapPrimitiveInv_mem h₁ h₂ hq₀_pos hτ
      have hs₀_lt : s₀ < q₀ := by
        rcases eq_or_lt_of_le hs₀_mem.2 with heq | hlt
        · have h0 := lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq₀_pos hτ
          change lyapPrimitive φ₁ φ₂ s₀ q₀ = τ at h0; dsimp only [s₀] at h0
          rw [heq, lyapPrimitive_self] at h0; linarith
        · exact hlt
      let a := max (s₀ / 2) (s₀ - ε / 2); let b := min ((s₀ + q₀) / 2) (s₀ + ε / 2)
      have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hs₀_mem.1) (le_max_left _ _)
      have ha_lt : a < s₀ := max_lt (half_lt_self hs₀_mem.1) (by linarith)
      have hs₀_lt_b : s₀ < b := lt_min (by linarith) (by linarith)
      have hb_pos : 0 < b := ha_pos.trans (ha_lt.trans hs₀_lt_b)
      have hb_lt_q₀ : b < q₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hFa : τ < lyapPrimitive φ₁ φ₂ a q₀ := by
        rw [← lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq₀_pos hτ]
        exact lyapPrimitive_strictAnti_left h₁ h₂ hq₀_pos ha_pos hs₀_mem.1 ha_lt
      have hFb : lyapPrimitive φ₁ φ₂ b q₀ < τ := by
        rw [← lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq₀_pos hτ]
        exact lyapPrimitive_strictAnti_left h₁ h₂ hq₀_pos hs₀_mem.1 hb_pos hs₀_lt_b
      have hev_a := ((lyapPrimitive_continuousOn_right h₁ h₂ ha_pos).continuousAt
        (isOpen_Ioi.mem_nhds hq₀_pos)).tendsto.eventually (Ioi_mem_nhds hFa)
      have hev_b := ((lyapPrimitive_continuousOn_right h₁ h₂ hb_pos).continuousAt
        (isOpen_Ioi.mem_nhds hq₀_pos)).tendsto.eventually (Iio_mem_nhds hFb)
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.mem_nhds_iff.mp (hev_a.and (hev_b.and (Ioi_mem_nhds hb_lt_q₀)))
      refine ⟨δ, hδ, fun q _ hdist ↦ ?_⟩
      obtain ⟨hqa, hqb, hbq⟩ := hball hdist
      have hq_pos : 0 < q := hb_pos.trans hbq
      have hsq := lyapPrimitiveInv_mem h₁ h₂ hq_pos hτ
      have ha_lt_s : a < lyapPrimitiveInv φ₁ φ₂ q τ := by
        by_contra hle
        have h1 := (lyapPrimitive_strictAnti_left h₁ h₂ hq_pos).antitoneOn
          hsq.1 ha_pos (not_lt.mp hle)
        rw [lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq_pos hτ] at h1; linarith
      have hs_lt_b : lyapPrimitiveInv φ₁ φ₂ q τ < b := by
        by_contra hle
        have h1 := (lyapPrimitive_strictAnti_left h₁ h₂ hq_pos).antitoneOn
          hb_pos hsq.1 (not_lt.mp hle)
        rw [lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq_pos hτ] at h1; linarith
      have ha_lo : s₀ - ε / 2 ≤ a := le_max_right _ _
      have hb_hi : b ≤ s₀ + ε / 2 := min_le_right _ _
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

theorem isClassK_lyapPrimitiveInv {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {τ : ℝ} (hτ : 0 ≤ τ) : ODE.IsClassK (fun q ↦ lyapPrimitiveInv φ₁ φ₂ q τ) :=
  ⟨lyapPrimitiveInv_continuousOn_left h₁ h₂ hτ, lyapPrimitiveInv_map_zero_left φ₁ φ₂ τ,
    lyapPrimitiveInv_strictMono_left h₁ h₂ hτ⟩

/-- Convergence `F⁻¹(q, τ) → 0` as `τ → +∞` for any fixed `q ≥ 0`. -/
theorem tendsto_lyapPrimitiveInv_atTop_right {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {q : ℝ} (hq : 0 ≤ q) : Tendsto (fun τ ↦ lyapPrimitiveInv φ₁ φ₂ q τ) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let s₁ := min (ε / 2) q
    have hs₁_pos : 0 < s₁ := lt_min (half_pos hε) hq_pos
    let T := max 0 (lyapPrimitive φ₁ φ₂ s₁ q)
    refine ⟨T, fun τ hτ ↦ ?_⟩
    have hτ0 : 0 ≤ τ := (le_max_left _ _).trans hτ
    have hmem := lyapPrimitiveInv_mem h₁ h₂ hq_pos hτ0
    have hlt : lyapPrimitiveInv φ₁ φ₂ q τ ≤ s₁ := by
      by_contra hnot
      have hgt : s₁ < lyapPrimitiveInv φ₁ φ₂ q τ := not_le.mp hnot
      have hF := lyapPrimitive_strictAnti_left h₁ h₂ hq_pos hs₁_pos hmem.1 hgt
      dsimp only at hF
      rw [lyapPrimitive_lyapPrimitiveInv h₁ h₂ hq_pos hτ0] at hF
      linarith [le_max_right 0 (lyapPrimitive φ₁ φ₂ s₁ q)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hmem.1.le]
    exact lt_of_le_of_lt (hlt.trans (min_le_left _ _)) (half_lt_self hε)

end ComparisonIntegral

/-! ### 3. Chetaev Forward Invariance and Stepwise Decrease (`lemma1`) -/

section Lemma1

private lemma antitoneOn_of_hasDerivWithinAt_Ioi_nonpos {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn u (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∃ u', HasDerivWithinAt u u' (Ioi t) t ∧ u' ≤ 0) :
    AntitoneOn u (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · intro x hx y hy _
    rw [Icc_self] at hx hy
    rw [hx, hy]
  · have hIco : ∀ s ∈ Ioo a b, AntitoneOn u (Ico s b) := fun s hs ↦
      Real.antitoneOn_Ico_of_hasDerivWithinAt_Ioi_nonpos
        (hcont.mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_left hs.1.le)))
        fun t ht ↦ let ⟨u', hdu, hu'⟩ := hderiv t ⟨hs.1.trans_le ht.1, ht.2⟩; ⟨u', hu', hdu⟩
    have hIoo : AntitoneOn u (Ioo a b) := fun x hx y hy hxy ↦
      hIco x hx ⟨le_rfl, hx.2⟩ ⟨hxy, hy.2⟩ hxy
    have hIco_a : ∀ y ∈ Ioo a b, u y ≤ u a := fun y hy ↦ by
      have htend : Tendsto u (𝓝[>] a) (𝓝 (u a)) :=
        (hcont a ⟨le_rfl, hlt.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
          (mem_of_superset (Ioo_mem_nhdsGT hlt) fun z hz ↦ ⟨hz.1.le, hz.2.le⟩))
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hy.1] with s hs
      exact hIoo ⟨hs.1, hs.2.trans hy.2⟩ hy hs.2.le
    have hIoc_b : ∀ x ∈ Ico a b, u b ≤ u x := fun x hx ↦ by
      have htend : Tendsto u (𝓝[<] b) (𝓝 (u b)) :=
        (hcont b ⟨hlt.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
          (mem_of_superset (Ioo_mem_nhdsLT hlt) fun z hz ↦ ⟨hz.1.le, hz.2.le⟩))
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
      rcases hx.1.eq_or_lt with rfl | hax
      · exact hIco_a y hy
      · exact hIoo ⟨hax, hx.2⟩ ⟨hax.trans hy.1, hy.2⟩ hy.1.le
    intro x hx y hy hxy
    rcases hy.2.eq_or_lt with rfl | hyb
    · rcases hx.2.eq_or_lt with rfl | hxb
      · exact le_rfl
      · exact hIoc_b x ⟨hx.1, hxb⟩
    · rcases hx.1.eq_or_lt with rfl | hax
      · rcases hxy.eq_or_lt with rfl | hay
        · exact le_rfl
        · exact hIco_a y ⟨hay, hyb⟩
      · exact hIoo ⟨hax, hxy.trans_lt hyb⟩ ⟨hax.trans_le hxy, hyb⟩ hxy

private lemma integral_inv_bound_of_hasDerivWithinAt_Ioi {u φ : ℝ → ℝ} (hφ : IsClassP φ)
    {a b σ : ℝ} (hab : a ≤ b) (hcont : ContinuousOn u (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < u t)
    (hderiv : ∀ t ∈ Ioo a b, ∃ u', HasDerivWithinAt u u' (Ioi t) t ∧ u' ≤ -σ * φ (u t)) :
    (∫ r in (u a)..(u b), (φ r)⁻¹) + σ * (b - a) ≤ 0 := by
  let c := u a; have hc_pos : 0 < c := hpos a ⟨le_rfl, hab⟩
  obtain ⟨rmin, hrmin_mem, hrmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hcont
  obtain ⟨rmax, hrmax_mem, hrmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hcont
  have hrmin_pos : 0 < u rmin := hpos rmin hrmin_mem
  have hint_uIcc := integrableOn_inv_isClassP hφ hrmin_pos (hpos rmax hrmax_mem)
  have hprim :
      ContinuousOn (fun s ↦ ∫ r in (u rmin)..s, (φ r)⁻¹) (Icc (u rmin) (u rmax)) := by
    simpa [uIcc_of_le (hrmin hrmax_mem)] using
      intervalIntegral.continuousOn_primitive_interval hint_uIcc
  let F : ℝ → ℝ := fun s ↦ ∫ r in c..s, (φ r)⁻¹
  have hF_cont : ContinuousOn F (Icc (u rmin) (u rmax)) :=
    (hprim.sub (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ ∫ r in u rmin..c, (φ r)⁻¹) _)).congr
      fun s hs ↦ by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_inv_isClassP hφ hrmin_pos hc_pos)
          (intervalIntegrable_inv_isClassP hφ hc_pos (hrmin_pos.trans_le hs.1))
        dsimp only [F]; simp only [Pi.sub_apply]; linarith
  let h : ℝ → ℝ := fun t ↦ F (u t) + σ * t
  have hh_cont : ContinuousOn h (Icc a b) :=
    (hF_cont.comp hcont fun t ht ↦ ⟨hrmin ht, hrmax ht⟩).add
      (continuousOn_const.mul continuousOn_id)
  have hh_deriv : ∀ t ∈ Ioo a b, ∃ h', HasDerivWithinAt h h' (Ioi t) t ∧ h' ≤ 0 := fun t ht ↦ by
    obtain ⟨u', hdu, hu'⟩ := hderiv t ht
    have hut_pos : 0 < u t := hpos t ⟨ht.1.le, ht.2.le⟩
    have hcont_at := (continuousOn_inv_isClassP hφ).continuousAt (isOpen_Ioi.mem_nhds hut_pos)
    have hF_deriv : HasDerivAt F (φ (u t))⁻¹ (u t) :=
      intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_inv_isClassP hφ hc_pos hut_pos)
        ((continuousOn_inv_isClassP hφ).stronglyMeasurableAtFilter isOpen_Ioi (u t) hut_pos)
        hcont_at
    have hlin : HasDerivWithinAt (fun y : ℝ ↦ σ * y) σ (Ioi t) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul σ).hasDerivWithinAt
    refine ⟨(φ (u t))⁻¹ * u' + σ, (hF_deriv.comp_hasDerivWithinAt t hdu).add hlin, ?_⟩
    have hφ_pos := hφ.pos hut_pos
    have hmul := mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr hφ_pos.le)
    rw [show (φ (u t))⁻¹ * (-σ * φ (u t)) = -σ * ((φ (u t))⁻¹ * φ (u t)) by ring,
      inv_mul_cancel₀ hφ_pos.ne'] at hmul; linarith
  have hba :=
    antitoneOn_of_hasDerivWithinAt_Ioi_nonpos hab hh_cont hh_deriv ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [h, F] at hba; rw [intervalIntegral.integral_same] at hba; linarith

private lemma integral_inv_le_of_hasDerivWithinAt_Ioi_le_pos {u φ : ℝ → ℝ} (hφ : IsClassP φ)
    {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn u (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < u t)
    (hderiv : ∀ t ∈ Ioo a b, ∃ u', HasDerivWithinAt u u' (Ioi t) t ∧ u' ≤ φ (u t)) :
    ∫ r in (u a)..(u b), (φ r)⁻¹ ≤ b - a := by
  have h := integral_inv_bound_of_hasDerivWithinAt_Ioi hφ (σ := -1) hab hcont hpos fun t ht ↦
    let ⟨u', hdu, hu'⟩ := hderiv t ht; ⟨u', hdu, by linarith⟩
  linarith

private lemma integral_inv_ge_of_hasDerivWithinAt_Ioi_le_neg {u φ : ℝ → ℝ} (hφ : IsClassP φ)
    {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn u (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < u t)
    (hderiv : ∀ t ∈ Ioo a b, ∃ u', HasDerivWithinAt u u' (Ioi t) t ∧ u' ≤ -φ (u t)) :
    b - a ≤ ∫ r in (u b)..(u a), (φ r)⁻¹ := by
  have h := integral_inv_bound_of_hasDerivWithinAt_Ioi hφ (σ := 1) hab hcont hpos fun t ht ↦
    let ⟨u', hdu, hu'⟩ := hderiv t ht; ⟨u', hdu, by linarith⟩
  have hsymm := intervalIntegral.integral_symm (μ := volume) (u a) (u b) (f := fun r ↦ (φ r)⁻¹)
  linarith

private lemma chetaev_forward_invariant {w : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn w (Icc a b))
    (hchetaev : ∀ t ∈ Ioo a b, w t = 0 → ∃ w', HasDerivWithinAt w w' (Ioi t) t ∧ 0 < w')
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc a b) (hw₀ : 0 ≤ w t₀) :
    ∀ t ∈ Icc t₀ b, 0 ≤ w t := by
  intro t ht; by_contra hlt
  have hwt_neg : w t < 0 := not_le.mp hlt
  have ht₀_lt_t : t₀ < t := lt_of_le_of_ne ht.1 fun heq ↦ by linarith [heq ▸ hw₀]
  let K := {s ∈ Icc t₀ t | 0 ≤ w s}
  have hK_ne : K.Nonempty := ⟨t₀, ⟨le_rfl, ht₀_lt_t.le⟩, hw₀⟩
  have hK_bdd : BddAbove K := ⟨t, fun _ hs ↦ hs.1.2⟩
  let tTilde := sSup K
  have htTilde_ge : t₀ ≤ tTilde := le_csSup hK_bdd ⟨⟨le_rfl, ht₀_lt_t.le⟩, hw₀⟩
  have htTilde_le : tTilde ≤ t := csSup_le hK_ne fun _ hs ↦ hs.1.2
  have htTilde_mem : tTilde ∈ Icc a b := ⟨ht₀.1.le.trans htTilde_ge, htTilde_le.trans ht.2⟩
  have hw_nonneg : 0 ≤ w tTilde := by
    by_contra hneg; have hlt0 : w tTilde < 0 := not_le.mp hneg
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hcont tTilde htTilde_mem).tendsto (-w tTilde) (neg_pos.mpr hlt0)
    rcases eq_or_lt_of_le htTilde_ge with heq | hgt
    · linarith [heq ▸ hw₀]
    · obtain ⟨s, hsK, hs_gt⟩ :=
        exists_lt_of_lt_csSup hK_ne (sub_lt_self tTilde (lt_min hδ (sub_pos.mpr hgt)))
      have hs_lt_δ : dist s tTilde < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left δ (tTilde - t₀)], by linarith [le_csSup hK_bdd hsK]⟩
      have hws := hball ⟨ht₀.1.le.trans hsK.1.1, hsK.1.2.trans ht.2⟩ hs_lt_δ
      rw [Real.dist_eq, abs_lt] at hws; linarith [hsK.2]
  have htTilde_lt : tTilde < t := lt_of_le_of_ne htTilde_le fun heq ↦ by linarith [heq ▸ hw_nonneg]
  have hgt_neg : ∀ s ∈ Ioc tTilde t, w s < 0 := fun s hs ↦ by
    by_contra hnot
    exact absurd (le_csSup hK_bdd ⟨⟨htTilde_ge.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
      (not_le_of_gt hs.1)
  have hw_nonpos : w tTilde ≤ 0 := by
    have hlim := (hcont tTilde htTilde_mem).tendsto.mono_left
      (nhdsWithin_mono tTilde fun s (hs : s ∈ Ioc tTilde t) ↦
        ⟨htTilde_mem.1.trans hs.1.le, hs.2.trans ht.2⟩)
    have : (𝓝[Ioc tTilde t] tTilde).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc htTilde_lt.ne]
      exact ⟨le_rfl, htTilde_lt.le⟩
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_neg s hs).le)
  have hw_zero : w tTilde = 0 := le_antisymm hw_nonpos hw_nonneg
  obtain ⟨w', hdw, hw'⟩ :=
    hchetaev tTilde ⟨ht₀.1.trans_le htTilde_ge, htTilde_lt.trans_le ht.2⟩ hw_zero
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl tTilde)).mp hdw
  have hev_s := (hslope.eventually (Ioi_mem_nhds hw')).and
    (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htTilde_lt))
  obtain ⟨s, ⟨hs_pos, hs_lt⟩, hs_gt⟩ := (hev_s.and self_mem_nhdsWithin).exists
  have hws_neg := hgt_neg s ⟨hs_gt, hs_lt.le⟩
  simp only [slope_def_field, hw_zero, sub_zero] at hs_pos
  have hsmul : 0 < (s - tTilde) * (w s / (s - tTilde)) := mul_pos (sub_pos.mpr hs_gt) hs_pos
  rw [mul_div_cancel₀ _ (sub_pos.mpr hs_gt).ne'] at hsmul; linarith

private lemma lyapPrimitive_ge_of_inv_isClassP {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in a..b, (φ₁ r)⁻¹ ≤ lyapPrimitive φ₁ φ₂ a b ∧
      ∫ r in a..b, (φ₂ r)⁻¹ ≤ lyapPrimitive φ₁ φ₂ a b := by
  have hm := isClassP_lyapMinRate h₁ h₂; have hb : 0 < b := ha.trans_le hab
  refine ⟨intervalIntegral.integral_mono_on hab (intervalIntegrable_inv_isClassP h₁ ha hb)
      (intervalIntegrable_inv_isClassP hm ha hb) fun r hr ↦
        inv_anti₀ (lyapMinRate_pos h₁ h₂ (ha.trans_le hr.1)) (lyapMinRate_le_left φ₁ φ₂ r),
    intervalIntegral.integral_mono_on hab (intervalIntegrable_inv_isClassP h₂ ha hb)
      (intervalIntegrable_inv_isClassP hm ha hb) fun r hr ↦
        inv_anti₀ (lyapMinRate_pos h₁ h₂ (ha.trans_le hr.1)) (lyapMinRate_le_mid φ₁ φ₂ r)⟩

private lemma traj_eq_shift_step {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [TopologicalSpace X]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ}
    {g : X → U₂ → X} {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ t : ℝ} {k : ℕ} (hk : firstImpulseIdx τ t₀ ≤ k)
    (h1 : τ k < t) (h2 : t ≤ τ (k + 1)) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    φ t t₀ x d₁ d₂ =
      φc (t - τ k) 0 (trajRight eval₂ g τ φ k t₀ x d₁ d₂) (shift (τ k) d₁) := by
  rw [hsys.eq_flow_step hk h1 h2 x d₁ d₂]
  exact hsys.cts.flow_eq_shift h1.le
    (hsys.lt_horizon_step h2 (trajRight eval₂ g τ φ k t₀ x d₁ d₂) d₁)

private lemma norm_trajRight_ge_of_Ioc {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [NormedAddCommGroup X]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ}
    {g : X → U₂ → X} {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ t₁ r : ℝ} {k : ℕ} (hk : firstImpulseIdx τ t₀ ≤ k) (ht₁ : τ k < t₁)
    (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) (hr : ∀ t ∈ Ioc (τ k) t₁, r ≤ ‖φ t t₀ x d₁ d₂‖) :
    r ≤ ‖trajRight eval₂ g τ φ k t₀ x d₁ d₂‖ :=
  ge_of_tendsto (hsys.tendsto_traj_nhdsGT hk x d₁ d₂).norm
    (by filter_upwards [Ioo_mem_nhdsGT ht₁] with t ht; exact hr t ⟨ht.1, ht.2.le⟩)

private lemma vp_pos_of_Ioc {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup U₁] [NormedAddCommGroup 𝒰₁]
    [NormedAddCommGroup U₂] [NormedAddCommGroup 𝒰₂]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ}
    {g : X → U₂ → X} {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}
    {V W : X → ℝ} {α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {r : ℝ}
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (hlyap : IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂)
    {t₀ : ℝ} {x₀ : X} {d₁ : 𝒰₁} {d₂ : 𝒰₂} {l : ℕ}
    (hr : χ (max ‖d₁‖ ‖d₂‖) < r) (hl : firstImpulseIdx τ t₀ ≤ l)
    (hnorm : ∀ t ∈ Ioc (τ l) (τ (l + 1)), r ≤ ‖φ t t₀ x₀ d₁ d₂‖) :
    0 < V (trajRight eval₂ g τ φ l t₀ x₀ d₁ d₂) := by
  have hα₁ := hlyap.2.2.2.2.2.1; have hχ := hlyap.2.2.2.2.2.2.2.1
  have hsand := hlyap.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr_pos : 0 < r :=
    lt_of_le_of_lt (hχ.isClassK.nonneg (le_max_of_le_left (norm_nonneg d₁))) hr
  have hge := norm_trajRight_ge_of_Ioc hsys hl (hsys.schedule.1 (Nat.lt_succ_self l))
    x₀ d₁ d₂ hnorm
  exact lt_of_lt_of_le (hα₁.isClassK.pos hr_pos)
    ((hα₁.isClassK.monotoneOn hr_pos.le (norm_nonneg _) hge).trans (hsand _).1)

private lemma lemma1_finalize {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassP φ₁) (h₂ : IsClassP φ₂)
    {vxk vxnext u_psi δ : ℝ} (hVk_pos : 0 < vxk) (hδ : 0 < δ)
    (hu_nn : 0 ≤ u_psi) (hle : vxnext ≤ u_psi) (hprim : δ ≤ lyapPrimitive φ₁ φ₂ u_psi vxk) :
    vxnext ≤ lyapPrimitiveInv φ₁ φ₂ vxk δ ∧
      (0 < vxnext → δ ≤ lyapPrimitive φ₁ φ₂ vxnext vxk) := by
  have hu_pos : 0 < u_psi := by
    by_contra hlt
    have hu0 : u_psi = 0 := le_antisymm (not_lt.mp hlt) hu_nn
    have hV0 : ∫ r in (0 : ℝ)..vxk, (lyapMinRate φ₁ φ₂ r)⁻¹ = 0 := by
      rw [intervalIntegral.integral_undef]
      intro hint
      obtain ⟨s, hs_ge, hs_Ioo⟩ :=
        (((tendsto_lyapPrimitive_nhdsGT_zero h₁ h₂ hVk_pos).eventually_ge_atTop
          ((∫ r in (0 : ℝ)..vxk, (lyapMinRate φ₁ φ₂ r)⁻¹) + 1)).and
            (Ioo_mem_nhdsGT hVk_pos)).exists
      have hs_mem : s ∈ uIcc 0 vxk := by
        rw [uIcc_of_le hVk_pos.le]; exact ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_subset_uIcc_left hs_mem))
        (intervalIntegrable_inv_isClassP (isClassP_lyapMinRate h₁ h₂) hs_Ioo.1 hVk_pos)
      have hnn0 : 0 ≤ ∫ r in (0 : ℝ)..s, (lyapMinRate φ₁ φ₂ r)⁻¹ :=
        intervalIntegral.integral_nonneg hs_Ioo.1.le fun r hr ↦ by
          rcases eq_or_lt_of_le hr.1 with rfl | hr0
          · simp [lyapMinRate, h₁.map_zero, h₂.map_zero]
          · exact (inv_pos.mpr (lyapMinRate_pos h₁ h₂ hr0)).le
      rw [lyapPrimitive_def] at hs_ge; linarith
    rw [lyapPrimitive_def, hu0, hV0] at hprim; linarith
  refine ⟨hle.trans (le_lyapPrimitiveInv_of_le h₁ h₂ hu_pos hVk_pos hδ.le hprim), fun hpos ↦ ?_⟩
  exact hprim.trans ((lyapPrimitive_strictAnti_left h₁ h₂ hVk_pos).antitoneOn hpos
    (hpos.trans_le hle) hle)

private lemma lemma1_step {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup U₁] [NormedAddCommGroup 𝒰₁]
    [NormedAddCommGroup U₂] [NormedAddCommGroup 𝒰₂]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {constSig : U₁ → 𝒰₁}
    {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ}
    {g : X → U₂ → X} {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}
    {V W : X → ℝ} {α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {θ₁ θ₂ δ r : ℝ}
    {t₀ : ℝ} {x₀ : X} {d₁ : 𝒰₁} {d₂ : 𝒰₂} {k : ℕ}
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig)
    (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (hlyap : IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂)
    (hδ : 0 < δ) (hdwell : θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ)
    (hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹)
    (hr : χ (max ‖d₁‖ ‖d₂‖) < r) (hk : firstImpulseIdx τ t₀ ≤ k)
    (hnorm : ∀ t ∈ Ioc (τ k) (τ (k + 1)), r ≤ ‖φ t t₀ x₀ d₁ d₂‖) :
    0 < V (trajRight eval₂ g τ φ k t₀ x₀ d₁ d₂) ∧
      V (trajRight eval₂ g τ φ (k + 1) t₀ x₀ d₁ d₂) ≤
        lyapPrimitiveInv φ₁ φ₂ (V (trajRight eval₂ g τ φ k t₀ x₀ d₁ d₂)) δ ∧
      (0 < V (trajRight eval₂ g τ φ (k + 1) t₀ x₀ d₁ d₂) →
        δ ≤ lyapPrimitive φ₁ φ₂ (V (trajRight eval₂ g τ φ (k + 1) t₀ x₀ d₁ d₂))
          (V (trajRight eval₂ g τ φ k t₀ x₀ d₁ d₂))) := by
  obtain ⟨_, _, _, _, _, hα₁, _, hχ, hφ₁, hφ₂, hψ₁, hψ₂, hsand, hflow, hg₁, hg₂⟩ := hlyap
  let xk := trajRight eval₂ g τ φ k t₀ x₀ d₁ d₂
  let xnext := trajRight eval₂ g τ φ (k + 1) t₀ x₀ d₁ d₂
  let d := max ‖d₁‖ ‖d₂‖
  have hr_pos : 0 < r :=
    lt_of_le_of_lt (hχ.isClassK.nonneg (le_max_of_le_left (norm_nonneg d₁))) hr
  have hT_pos : 0 < τ (k + 1) - τ k := sub_pos.mpr (hsys.schedule.1 (Nat.lt_succ_self k))
  have hτ_le : τ k ≤ τ (k + 1) := (hsys.schedule.1 (Nat.lt_succ_self k)).le
  have hxk_ge : r ≤ ‖xk‖ :=
    norm_trajRight_ge_of_Ioc hsys hk (hsys.schedule.1 (Nat.lt_succ_self k)) x₀ d₁ d₂ hnorm
  have hV_xk_pos : 0 < V xk :=
    lt_of_lt_of_le (hα₁.isClassK.pos hr_pos)
      ((hα₁.isClassK.monotoneOn hr_pos.le (norm_nonneg _) hxk_ge).trans (hsand _).1)
  let z : ℝ → X := fun t ↦ φc (t - τ k) 0 xk (shift (τ k) d₁)
  let v : ℝ → ℝ := fun t ↦ V (z t); let w : ℝ → ℝ := fun t ↦ W (z t)
  have hz_init : z (τ k) = xk := by simp [z, hsys.cts.init]
  have hv_init : v (τ k) = V xk := by simp [v, hz_init]
  have hv_vk_pos : 0 < v (τ k) := hv_init ▸ hV_xk_pos
  have hz_eq : ∀ t ∈ Ioc (τ k) (τ (k + 1)), z t = φ t t₀ x₀ d₁ d₂ := fun t ht ↦
    (traj_eq_shift_step hsys hk ht.1 ht.2 x₀ d₁ d₂).symm
  have hz_end : z (τ (k + 1)) = φ (τ (k + 1)) t₀ x₀ d₁ d₂ :=
    hz_eq (τ (k + 1)) ⟨hsys.schedule.1 (Nat.lt_succ_self k), le_rfl⟩
  have hhor : ((τ (k + 1) - τ k : ℝ) : WithTop ℝ) < ε 0 xk (shift (τ k) d₁) := by
    have h1 := hsys.horizon_step k xk d₁
    rwa [← zero_add (τ k), hsys.cts.shift_horizon 0 (τ k), zero_add] at h1
  obtain ⟨hv0_cont, hw0_cont, hderiv0⟩ := hflow xk (shift (τ k) d₁) (τ (k + 1) - τ k) hT_pos hhor
  have hmaps : ∀ t ∈ Icc (τ k) (τ (k + 1)), t - τ k ∈ Icc 0 (τ (k + 1) - τ k) := fun t ht ↦
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 (τ k)⟩
  have hv_cont : ContinuousOn v (Icc (τ k) (τ (k + 1))) :=
    (hv0_cont.comp (continuous_id.sub continuous_const).continuousOn hmaps).congr
      fun t _ ↦ by simp [v, z]
  have hw_cont : ContinuousOn w (Icc (τ k) (τ (k + 1))) :=
    (hw0_cont.comp (continuous_id.sub continuous_const).continuousOn hmaps).congr
      fun t _ ↦ by simp [w, z]
  have hz_norm : ∀ t ∈ Icc (τ k) (τ (k + 1)), r ≤ ‖z t‖ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [hz_init]; exact hxk_ge
    · rw [hz_eq t ⟨hgt, ht.2⟩]; exact hnorm t ⟨hgt, ht.2⟩
  have hv_pos : ∀ t ∈ Icc (τ k) (τ (k + 1)), 0 < v t := fun t ht ↦
    lt_of_lt_of_le (hα₁.isClassK.pos hr_pos)
      ((hα₁.isClassK.monotoneOn hr_pos.le (norm_nonneg (z t)) (hz_norm t ht)).trans
        (hsand (z t)).1)
  have hderiv : ∀ t ∈ Ioo (τ k) (τ (k + 1)), ∃ v' w' : ℝ,
      HasDerivWithinAt v v' (Ioi t) t ∧ HasDerivWithinAt w w' (Ioi t) t ∧
      (w t ≤ 0 → v' ≤ -φ₁ (v t)) ∧ (0 ≤ w t → v' ≤ φ₂ (v t)) ∧ (w t = 0 → 0 < w') := by
    intro t ht
    obtain ⟨v', w', hdv, hdw, h1, h2, h3⟩ := hderiv0 (t - τ k)
      ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 _⟩
    have hd_sub : HasDerivWithinAt (fun s : ℝ ↦ s - τ k) 1 (Ioi t) t :=
      ((hasDerivAt_id t).sub_const (τ k)).hasDerivWithinAt
    have hmaps_Ioi : MapsTo (fun s : ℝ ↦ s - τ k) (Ioi t) (Ioi (t - τ k)) := fun s hs ↦
      sub_lt_sub_right hs (τ k)
    have hχ_le :
        χ ‖eval₁ (shift (τ k) d₁) (t - τ k)‖ ≤ ‖φc (t - τ k) 0 xk (shift (τ k) d₁)‖ := by
      have heval_le : ‖eval₁ (shift (τ k) d₁) (t - τ k)‖ ≤ d := by
        rw [hin₁.1 d₁ (τ k) (t - τ k), sub_add_cancel]
        exact (hin₁.2.2.1 d₁ t).trans (le_max_left _ _)
      exact (hχ.isClassK.monotoneOn (norm_nonneg _) (le_max_of_le_left (norm_nonneg d₁))
        heval_le).trans (hr.le.trans (hz_norm t ⟨ht.1.le, ht.2.le⟩))
    have hzne : φc (t - τ k) 0 xk (shift (τ k) d₁) ≠ 0 := fun h0 ↦ by
      have hzn := hz_norm t ⟨ht.1.le, ht.2.le⟩
      change r ≤ ‖φc (t - τ k) 0 xk (shift (τ k) d₁)‖ at hzn; rw [h0, norm_zero] at hzn; linarith
    exact ⟨v', w', by simpa [v, z, Function.comp_def] using hdv.comp t hd_sub hmaps_Ioi,
      by simpa [w, z, Function.comp_def] using hdw.comp t hd_sub hmaps_Ioi,
      fun hwle ↦ h1 hwle hχ_le, fun hwge ↦ h2 hwge hχ_le, fun hweq ↦ h3 hweq hzne hχ_le⟩
  have hχ_end : χ ‖eval₂ d₂ (k + 1)‖ ≤ ‖z (τ (k + 1))‖ :=
    (hχ.isClassK.monotoneOn (norm_nonneg _) (le_max_of_le_right (norm_nonneg d₂))
      ((hin₂ d₂ (k + 1)).trans (le_max_right _ _))).trans
        (hr.le.trans (hz_norm (τ (k + 1)) ⟨hτ_le, le_rfl⟩))
  have hv_end_pos : 0 < v (τ (k + 1)) := hv_pos (τ (k + 1)) ⟨hτ_le, le_rfl⟩
  let S := {t ∈ Ioc (τ k) (τ (k + 1)) | 0 ≤ w t}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hw_neg : ∀ t ∈ Ioc (τ k) (τ (k + 1)), w t < 0 := fun t ht ↦ by
      by_contra hnot
      have hmem : t ∈ S := ⟨ht, not_lt.mp hnot⟩
      rw [hS_empty] at hmem; exact hmem
    have hv_dec := integral_inv_ge_of_hasDerivWithinAt_Ioi_le_neg hφ₁ hτ_le hv_cont hv_pos
      fun t ht ↦ by
        obtain ⟨v', _, hdv, _, h1, _, _⟩ := hderiv t ht
        exact ⟨v', hdv, h1 (hw_neg t ⟨ht.1, ht.2.le⟩).le⟩
    have hψ_pos := hψ₁.pos hv_end_pos; have hA3_v := hA3 (v (τ (k + 1))) hv_end_pos
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_isClassP hφ₁ hψ_pos hv_end_pos)
      (intervalIntegrable_inv_isClassP hφ₁ hv_end_pos hv_vk_pos)
    have hsymm := intervalIntegral.integral_symm (μ := volume)
      (v (τ (k + 1))) (ψ₁ (v (τ (k + 1)))) (f := fun s ↦ (φ₁ s)⁻¹)
    have h_int_ge : δ ≤ ∫ s in (ψ₁ (v (τ (k + 1))))..(v (τ k)), (φ₁ s)⁻¹ := by
      linarith [hdwell.1]
    have hψ_lt_vk : ψ₁ (v (τ (k + 1))) ≤ v (τ k) := by
      by_contra hlt
      have hneg := integral_inv_isClassP_pos hφ₁ hv_vk_pos (not_le.mp hlt)
      rw [intervalIntegral.integral_symm] at hneg; linarith
    have hprim_ge : δ ≤ lyapPrimitive φ₁ φ₂ (ψ₁ (v (τ (k + 1)))) (V xk) := by
      rw [← hv_init]
      exact h_int_ge.trans (lyapPrimitive_ge_of_inv_isClassP hφ₁ hφ₂ hψ_pos hψ_lt_vk).1
    have hxnext_le : V xnext ≤ ψ₁ (v (τ (k + 1))) := by
      have hw_end : W (z (τ (k + 1))) ≤ 0 :=
        (hw_neg (τ (k + 1)) ⟨hsys.schedule.1 (Nat.lt_succ_self k), le_rfl⟩).le
      simpa [xnext, trajRight_def, hz_end, v] using
        hg₁ (z (τ (k + 1))) (eval₂ d₂ (k + 1)) hw_end hχ_end
    exact ⟨hV_xk_pos,
      lemma1_finalize hφ₁ hφ₂ hV_xk_pos hδ hψ_pos.le hxnext_le hprim_ge⟩
  · let tHat := sInf S
    have hbdd : BddBelow S := ⟨τ k, fun (_ : ℝ) hs ↦ hs.1.1.le⟩
    have htHat_ge : τ k ≤ tHat := le_csInf hS_ne fun t ht ↦ ht.1.1.le
    have htHat_le : tHat ≤ τ (k + 1) := by
      obtain ⟨t₁, ht₁⟩ := hS_ne; exact (csInf_le hbdd ht₁).trans ht₁.1.2
    have hchetaev_w : ∀ t ∈ Ioo (τ k) (τ (k + 1)), w t = 0 →
        ∃ w', HasDerivWithinAt w w' (Ioi t) t ∧ 0 < w' :=
      fun t ht hw0 ↦ let ⟨_, w', _, hdw, _, _, h3⟩ := hderiv t ht; ⟨w', hdw, h3 hw0⟩
    have hw_ge_on : ∀ t ∈ Icc tHat (τ (k + 1)), 0 ≤ w t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · by_contra hneg
        have hlt0 : w tHat < 0 := not_le.mp hneg
        rcases eq_or_lt_of_le htHat_le with heq | hlt_end
        · obtain ⟨s, hsS⟩ := hS_ne
          have hse : s = tHat := le_antisymm (heq ▸ hsS.1.2) (csInf_le hbdd hsS)
          linarith [hse ▸ hsS.2]
        · obtain ⟨δ₀, hδ₀, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
            (hw_cont tHat ⟨htHat_ge, htHat_le⟩).tendsto (-w tHat) (neg_pos.mpr hlt0)
          obtain ⟨s, hsS, hs_lt⟩ :=
            exists_lt_of_csInf_lt hS_ne (lt_min (lt_add_of_pos_right tHat hδ₀) hlt_end)
          have hs_ge : tHat ≤ s := csInf_le hbdd hsS
          have hdist : dist s tHat < δ₀ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith, by linarith [(lt_min_iff.mp hs_lt).1]⟩
          have hws := hball ⟨hsS.1.1.le, hsS.1.2⟩ hdist
          rw [Real.dist_eq, abs_lt] at hws; linarith [hsS.2]
      · obtain ⟨t₀', ht₀'S, ht₀'_lt⟩ := exists_lt_of_csInf_lt hS_ne hgt
        exact chetaev_forward_invariant hw_cont hchetaev_w ht₀'S.1 ht₀'S.2 t ⟨ht₀'_lt.le, ht.2⟩
    have hv_tHat_le : v tHat ≤ v (τ k) := by
      rcases eq_or_lt_of_le htHat_ge with heq | htHat_gt
      · exact heq ▸ le_rfl
      · have hw_neg_left : ∀ t ∈ Ioo (τ k) tHat, w t < 0 := fun t ht ↦ by
          by_contra hnot
          exact absurd (csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans htHat_le⟩, not_lt.mp hnot⟩)
            (not_le_of_gt ht.2)
        have hv_dec := antitoneOn_of_hasDerivWithinAt_Ioi_nonpos htHat_gt.le
          (hv_cont.mono (Icc_subset_Icc_right htHat_le)) fun t ht ↦ by
            obtain ⟨v', _, hdv, _, h1, _, _⟩ := hderiv t ⟨ht.1, ht.2.trans_le htHat_le⟩
            have hvt_pos : 0 < v t := hv_pos t ⟨ht.1.le, ht.2.le.trans htHat_le⟩
            exact ⟨v', hdv,
              (h1 (hw_neg_left t ht).le).trans (neg_nonpos.mpr (hφ₁.pos hvt_pos).le)⟩
        exact hv_dec ⟨le_rfl, htHat_gt.le⟩ ⟨htHat_gt.le, le_rfl⟩ htHat_gt.le
    have hint_phi2_vk : ∫ s in (v (τ k))..(v (τ (k + 1))), (φ₂ s)⁻¹ ≤ θ₂ := by
      have hv_tHat_pos : 0 < v tHat := hv_pos tHat ⟨htHat_ge, htHat_le⟩
      have h_from_tHat : ∫ s in (v tHat)..(v (τ (k + 1))), (φ₂ s)⁻¹ ≤ τ (k + 1) - tHat :=
        integral_inv_le_of_hasDerivWithinAt_Ioi_le_pos hφ₂ htHat_le
          (hv_cont.mono (Icc_subset_Icc_left htHat_ge))
          (fun t ht ↦ hv_pos t ⟨htHat_ge.trans ht.1, ht.2⟩) fun t ht ↦ by
            obtain ⟨v', _, hdv, _, _, h2, _⟩ :=
              hderiv t ⟨htHat_ge.trans_lt ht.1, ht.2⟩
            exact ⟨v', hdv, h2 (hw_ge_on t ⟨ht.1.le, ht.2.le⟩)⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv_isClassP hφ₂ hv_tHat_pos hv_vk_pos)
        (intervalIntegrable_inv_isClassP hφ₂ hv_vk_pos hv_end_pos)
      have hnn : 0 ≤ ∫ s in (v tHat)..(v (τ k)), (φ₂ s)⁻¹ :=
        intervalIntegral.integral_nonneg hv_tHat_le fun s hs ↦
          (inv_pos.mpr (hφ₂.pos (hv_tHat_pos.trans_le hs.1))).le
      linarith [hdwell.2]
    have hψ_pos := hψ₂.pos hv_end_pos; have hA4_v := hA4 (v (τ (k + 1))) hv_end_pos
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_isClassP hφ₂ hψ_pos hv_vk_pos)
      (intervalIntegrable_inv_isClassP hφ₂ hv_vk_pos hv_end_pos)
    have h_int_ge : δ ≤ ∫ s in (ψ₂ (v (τ (k + 1))))..(v (τ k)), (φ₂ s)⁻¹ := by linarith
    have hψ_lt_vk : ψ₂ (v (τ (k + 1))) ≤ v (τ k) := by
      by_contra hlt
      have hneg := integral_inv_isClassP_pos hφ₂ hv_vk_pos (not_le.mp hlt)
      rw [intervalIntegral.integral_symm] at hneg; linarith
    have hprim_ge : δ ≤ lyapPrimitive φ₁ φ₂ (ψ₂ (v (τ (k + 1)))) (V xk) := by
      rw [← hv_init]
      exact h_int_ge.trans (lyapPrimitive_ge_of_inv_isClassP hφ₁ hφ₂ hψ_pos hψ_lt_vk).2
    have hxnext_le : V xnext ≤ ψ₂ (v (τ (k + 1))) := by
      have hw_end : 0 ≤ W (z (τ (k + 1))) := hw_ge_on (τ (k + 1)) ⟨htHat_le, le_rfl⟩
      simpa [xnext, trajRight_def, hz_end, v] using
        hg₂ (z (τ (k + 1))) (eval₂ d₂ (k + 1)) hw_end hχ_end
    exact ⟨hV_xk_pos,
      lemma1_finalize hφ₁ hφ₂ hV_xk_pos hδ hψ_pos.le hxnext_le hprim_ge⟩

/-- Inductive dwell-time decrease (inverse form): under `‖φ t‖ ≥ r > χ d` on
`(τ p, τ m]`, `v(τ_l^+) ≤ F⁻¹(v(τ_p^+), δ(l - p))` unconditionally for all `p ≤ l ≤ m`. -/
theorem lemma1_inv {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup U₁] [NormedAddCommGroup 𝒰₁]
    [NormedAddCommGroup U₂] [NormedAddCommGroup 𝒰₂]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {constSig : U₁ → 𝒰₁}
    {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ}
    {g : X → U₂ → X} {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}
    {V W : X → ℝ} {α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {θ₁ θ₂ δ r : ℝ}
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig)
    (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (hlyap : IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂)
    (hδ : 0 < δ) (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ)
    (hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹)
    {t₀ : ℝ} {x₀ : X} {d₁ : 𝒰₁} {d₂ : 𝒰₂} {p m l : ℕ}
    (hr : χ (max ‖d₁‖ ‖d₂‖) < r) (hp : firstImpulseIdx τ t₀ ≤ p) (hpm : p < m)
    (hnorm : ∀ t ∈ Ioc (τ p) (τ m), r ≤ ‖φ t t₀ x₀ d₁ d₂‖)
    (hpl : p ≤ l) (hlm : l ≤ m) :
    V (trajRight eval₂ g τ φ l t₀ x₀ d₁ d₂) ≤
      lyapPrimitiveInv φ₁ φ₂ (V (trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂))
        (δ * ((l - p : ℕ) : ℝ)) := by
  have h₁ := hlyap.2.2.2.2.2.2.2.2.1; have h₂ := hlyap.2.2.2.2.2.2.2.2.2.1
  have hα₁ := hlyap.2.2.2.2.2.1; have hsand := hlyap.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVp_pos : 0 < V (trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂) :=
    vp_pos_of_Ioc hsys hlyap hr hp fun t ht ↦
      hnorm t ⟨ht.1, ht.2.trans (hsys.schedule.1.monotone hpm)⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpl
  induction d with
  | zero => simp [lyapPrimitiveInv_zero h₁ h₂ hVp_pos.le]
  | succ k ih =>
    have hpk_lt : p + k < m := by omega
    have hnorm_k : ∀ t ∈ Ioc (τ (p + k)) (τ (p + k + 1)), r ≤ ‖φ t t₀ x₀ d₁ d₂‖ := fun t ht ↦
      hnorm t ⟨(hsys.schedule.1.monotone (Nat.le_add_right p k)).trans_lt ht.1,
        ht.2.trans (hsys.schedule.1.monotone hpk_lt)⟩
    obtain ⟨hVk_pos, _, hstep_prim⟩ :=
      lemma1_step hin₁ hin₂ hsys hlyap hδ (hdwell (p + k))
        hA3 hA4 hr (hp.trans (Nat.le_add_right p k)) hnorm_k
    have ih_k := ih (by omega) hpk_lt.le
    rw [show p + (k + 1) - p = k + 1 by omega]
    rw [show p + k - p = k by omega] at ih_k
    rcases eq_or_lt_of_le ((hα₁.isClassK.nonneg (norm_nonneg _)).trans
        (hsand (trajRight eval₂ g τ φ (p + (k + 1)) t₀ x₀ d₁ d₂)).1) with h0 | hpos
    · rw [← h0]; exact lyapPrimitiveInv_nonneg h₁ h₂ hVp_pos.le (by positivity)
    · have hF_inv :=
        lyapPrimitive_lyapPrimitiveInv h₁ h₂ hVp_pos (mul_nonneg hδ.le (Nat.cast_nonneg k))
      have hanti :=
        (lyapPrimitive_strictAnti_left h₁ h₂ hVp_pos).antitoneOn hVk_pos
          (lyapPrimitiveInv_mem h₁ h₂ hVp_pos (mul_nonneg hδ.le (Nat.cast_nonneg k))).1 ih_k
      have hV_next_eq : p + (k + 1) = p + k + 1 := by omega
      rw [hV_next_eq] at hpos ⊢
      have hprim_step := hstep_prim hpos
      have hadd := lyapPrimitive_add h₁ h₂ hpos hVk_pos hVp_pos
      have hsum : δ * ((k + 1 : ℕ) : ℝ) ≤
          lyapPrimitive φ₁ φ₂ (V (trajRight eval₂ g τ φ (p + k + 1) t₀ x₀ d₁ d₂))
            (V (trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂)) := by push_cast; linarith
      exact le_lyapPrimitiveInv_of_le h₁ h₂ hpos hVp_pos (by positivity) hsum

/-- Quantitative dwell-time Lyapunov decrease: for `p ≤ l ≤ m` with `0 < v(τ_l^+)`,
`δ(l - p) ≤ F(v(τ_l^+), v(τ_p^+))`. -/
theorem lemma1 {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup U₁] [NormedAddCommGroup 𝒰₁]
    [NormedAddCommGroup U₂] [NormedAddCommGroup 𝒰₂]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {constSig : U₁ → 𝒰₁}
    {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ}
    {g : X → U₂ → X} {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}
    {V W : X → ℝ} {α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {θ₁ θ₂ δ r : ℝ}
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig)
    (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (hlyap : IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂)
    (hδ : 0 < δ) (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ)
    (hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹)
    {t₀ : ℝ} {x₀ : X} {d₁ : 𝒰₁} {d₂ : 𝒰₂} {p m l : ℕ}
    (hr : χ (max ‖d₁‖ ‖d₂‖) < r) (hp : firstImpulseIdx τ t₀ ≤ p) (hpm : p < m)
    (hnorm : ∀ t ∈ Ioc (τ p) (τ m), r ≤ ‖φ t t₀ x₀ d₁ d₂‖)
    (hpl : p ≤ l) (hlm : l ≤ m) (hVl_pos : 0 < V (trajRight eval₂ g τ φ l t₀ x₀ d₁ d₂)) :
    δ * ((l - p : ℕ) : ℝ) ≤
      lyapPrimitive φ₁ φ₂ (V (trajRight eval₂ g τ φ l t₀ x₀ d₁ d₂))
        (V (trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂)) := by
  have h₁ := hlyap.2.2.2.2.2.2.2.2.1; have h₂ := hlyap.2.2.2.2.2.2.2.2.2.1
  have hVp_pos : 0 < V (trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂) :=
    vp_pos_of_Ioc hsys hlyap hr hp fun t ht ↦
      hnorm t ⟨ht.1, ht.2.trans (hsys.schedule.1.monotone hpm)⟩
  have hinv := lemma1_inv hin₁ hin₂ hsys hlyap hδ hdwell hA3 hA4 hr hp hpm hnorm hpl hlm
  have hτ : 0 ≤ δ * ((l - p : ℕ) : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
  have hanti := (lyapPrimitive_strictAnti_left h₁ h₂ hVp_pos).antitoneOn hVl_pos
    (lyapPrimitiveInv_mem h₁ h₂ hVp_pos hτ).1 hinv
  rwa [lyapPrimitive_lyapPrimitiveInv h₁ h₂ hVp_pos hτ] at hanti

/-- Strict-interior form of `lemma1`: for `p ≤ l < m`, `0 < v(τ_l^+)`) holds automatically,
yielding `δ(l - p) ≤ F(v(τ_l^+), v(τ_p^+))` without an extra positivity hypothesis. -/
theorem lemma1_lt {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup U₁] [NormedAddCommGroup 𝒰₁]
    [NormedAddCommGroup U₂] [NormedAddCommGroup 𝒰₂]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {constSig : U₁ → 𝒰₁}
    {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ}
    {g : X → U₂ → X} {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}
    {V W : X → ℝ} {α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {θ₁ θ₂ δ r : ℝ}
    (hin₁ : IsContinuousInputSpace eval₁ shift constSig)
    (hin₂ : IsDiscreteInputSpace eval₂)
    (hsys : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (hlyap : IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂)
    (hδ : 0 < δ) (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hA3 : ∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ)
    (hA4 : ∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹)
    {t₀ : ℝ} {x₀ : X} {d₁ : 𝒰₁} {d₂ : 𝒰₂} {p m l : ℕ}
    (hr : χ (max ‖d₁‖ ‖d₂‖) < r) (hp : firstImpulseIdx τ t₀ ≤ p) (hpm : p < m)
    (hnorm : ∀ t ∈ Ioc (τ p) (τ m), r ≤ ‖φ t t₀ x₀ d₁ d₂‖)
    (hpl : p ≤ l) (hlm : l < m) :
    0 < V (trajRight eval₂ g τ φ l t₀ x₀ d₁ d₂) ∧
      δ * ((l - p : ℕ) : ℝ) ≤
        lyapPrimitive φ₁ φ₂ (V (trajRight eval₂ g τ φ l t₀ x₀ d₁ d₂))
          (V (trajRight eval₂ g τ φ p t₀ x₀ d₁ d₂)) := by
  have hVl_pos : 0 < V (trajRight eval₂ g τ φ l t₀ x₀ d₁ d₂) :=
    vp_pos_of_Ioc hsys hlyap hr (hp.trans hpl) fun t ht ↦
      hnorm t ⟨(hsys.schedule.1.monotone hpl).trans_lt ht.1,
        ht.2.trans (hsys.schedule.1.monotone hlm)⟩
  exact ⟨hVl_pos,
    lemma1 hin₁ hin₂ hsys hlyap hδ hdwell hA3 hA4 hr hp hpm hnorm hpl hlm.le hVl_pos⟩

end Lemma1

end Papers.arxiv_2106_11224

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.RadialElectricEstimate

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Characteristic Representations and Poynting Cone Estimates

This module formalizes the first half of Section 2.2 of Jang, Strain, and Wong
(`arXiv:2111.04583`) under standard Lean axioms: the outgoing and incoming cylindrical wave
variables $P_\pm = r E_\theta \pm r B$, backward characteristic boundary hit times $t_1(t, r)$ and
$t_2(t, r)$, characteristic integral formulas for $P_\pm$, $r E_\theta$, and $r B$, the local
Poynting energy-momentum continuity law $\partial_t e + \frac{1}{r}\partial_r(r m) = 0$, the
truncated light-cone bounds on integrated angular current, and the radial energy balance identity.

## Main declarations

- `Papers.«arxiv-2111.04583».charPlus`, `Papers.«arxiv-2111.04583».charMinus`,
  `Papers.«arxiv-2111.04583».charHitTimeLeft`, `Papers.«arxiv-2111.04583».charHitTimeRight`,
  `Papers.«arxiv-2111.04583».localEnergyDensity`, `Papers.«arxiv-2111.04583».localPoyntingFlux`:
  characteristic wave combinations, cone hit times, local energy density $e$, and radial Poynting
  momentum flux $m$.
- `Papers.«arxiv-2111.04583».maxwell_sum_eq_one`, `Papers.«arxiv-2111.04583».maxwell_sum_eq_two`,
  `Papers.«arxiv-2111.04583».charPlus_transport_eq`,
  `Papers.«arxiv-2111.04583».charMinus_transport_eq`,
  `Papers.«arxiv-2111.04583».charPlus_eq_charFormula`,
  `Papers.«arxiv-2111.04583».charMinus_eq_charFormula`,
  `Papers.«arxiv-2111.04583».r_mul_Eθ_eq_charFormula`,
  `Papers.«arxiv-2111.04583».r_mul_B_eq_charFormula`:
  1D transport equations and characteristic representations of $P_\pm$, $r E_\theta$, and $r B$.
- `Papers.«arxiv-2111.04583».localEnergy_continuity_eq`:
  local Poynting conservation law $\partial_t e + \frac{1}{r}\partial_r(r m) = 0$.
- `Papers.«arxiv-2111.04583».angularCurrent_cone_bound_lt`,
  `Papers.«arxiv-2111.04583».angularCurrent_cone_bound_ge`,
  `Papers.«arxiv-2111.04583».radial_energy_identity`:
  characteristic cone bounds for $|j_\theta|$ and radial energy dissipation identity.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`),
  Section 2.2.
- `\label{sum1}`, `\label{sum2}`, `\label{transport}`, `\label{P+}`, `\label{P-}`,
  `\label{e:Char_Formula_for_E_theta}`, `\label{e:Char_Formula_for_B}`:
  `maxwell_sum_eq_one`, `maxwell_sum_eq_two`, `charPlus_transport_eq`, `charMinus_transport_eq`,
  `charPlus_eq_charFormula`, `charMinus_eq_charFormula`, `r_mul_Eθ_eq_charFormula`,
  `r_mul_B_eq_charFormula`.
- `\label{dtedrm}` (`\label{dtedrmeq}`): `localEnergy_continuity_eq`.
- `\label{jtheta}` (`\label{2.10}`, `\label{2.11}`): `angularCurrent_cone_bound_lt`,
  `angularCurrent_cone_bound_ge`.
- `\label{energydissipation}`: `radial_energy_identity`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Characteristic wave variables, hit times, and energy-Poynting densities -/

/-- Outgoing cylindrical wave variable $P_+(t, r) = r E_\theta(t, r) + r B(t, r)$. -/
def charPlus (Eθ B : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  r * Eθ t r + r * B t r

theorem charPlus_def (Eθ B : ℝ → ℝ → ℝ) :
    charPlus Eθ B = fun t r ↦ r * Eθ t r + r * B t r := rfl

@[simp, grind =]
theorem charPlus_apply (Eθ B : ℝ → ℝ → ℝ) (t r : ℝ) :
    charPlus Eθ B t r = r * Eθ t r + r * B t r := rfl

/-- Incoming cylindrical wave variable $P_-(t, r) = r E_\theta(t, r) - r B(t, r)$. -/
def charMinus (Eθ B : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  r * Eθ t r - r * B t r

theorem charMinus_def (Eθ B : ℝ → ℝ → ℝ) :
    charMinus Eθ B = fun t r ↦ r * Eθ t r - r * B t r := rfl

@[simp, grind =]
theorem charMinus_apply (Eθ B : ℝ → ℝ → ℝ) (t r : ℝ) :
    charMinus Eθ B t r = r * Eθ t r - r * B t r := rfl

/-- Backward characteristic hit time $t_1(t, r) = \max(0, t - r + r_1)$ against the inner
boundary $r = r_1$. -/
def charHitTimeLeft (r₁ t r : ℝ) : ℝ :=
  max 0 (t - r + r₁)

theorem charHitTimeLeft_def (r₁ : ℝ) :
    charHitTimeLeft r₁ = fun t r ↦ max 0 (t - r + r₁) := rfl

@[simp, grind =]
theorem charHitTimeLeft_apply (r₁ t r : ℝ) :
    charHitTimeLeft r₁ t r = max 0 (t - r + r₁) := rfl

/-- Backward characteristic hit time $t_2(t, r) = \max(0, t - r_2 + r)$ against the outer
boundary $r = r_2$. -/
def charHitTimeRight (r₂ t r : ℝ) : ℝ :=
  max 0 (t - r₂ + r)

theorem charHitTimeRight_def (r₂ : ℝ) :
    charHitTimeRight r₂ = fun t r ↦ max 0 (t - r₂ + r) := rfl

@[simp, grind =]
theorem charHitTimeRight_apply (r₂ t r : ℝ) :
    charHitTimeRight r₂ t r = max 0 (t - r₂ + r) := rfl

/-- Local electromagnetic and relativistic kinetic energy density
$e(t, r) = \frac{1}{2}(E_r^2 + E_\theta^2 + B^2) + \int_{\mathbb{R}^2} p^0 f(t, r, p)\,dp$. -/
def localEnergyDensity (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  (1 / 2) * (Er t r ^ 2 + Eθ t r ^ 2 + B t r ^ 2) +
    ∫ p : Vec2, MeasureTheory.lorentzFactor p * f t r p

theorem localEnergyDensity_def (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ) :
    localEnergyDensity f Er Eθ B = fun t r ↦
      (1 / 2) * (Er t r ^ 2 + Eθ t r ^ 2 + B t r ^ 2) +
        ∫ p : Vec2, MeasureTheory.lorentzFactor p * f t r p := rfl

@[simp, grind =]
theorem localEnergyDensity_apply (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ) (t r : ℝ) :
    localEnergyDensity f Er Eθ B t r =
      (1 / 2) * (Er t r ^ 2 + Eθ t r ^ 2 + B t r ^ 2) +
        ∫ p : Vec2, MeasureTheory.lorentzFactor p * f t r p := rfl

/-- Local radial momentum and Poynting flux density
$m(t, r) = \int_{\mathbb{R}^2} p_r f(t, r, p)\,dp + E_\theta(t, r) B(t, r)$. -/
def localPoyntingFlux (f : ℝ → ℝ → Vec2 → ℝ) (Eθ B : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  (∫ p : Vec2, p 0 * f t r p) + Eθ t r * B t r

theorem localPoyntingFlux_def (f : ℝ → ℝ → Vec2 → ℝ) (Eθ B : ℝ → ℝ → ℝ) :
    localPoyntingFlux f Eθ B = fun t r ↦ (∫ p : Vec2, p 0 * f t r p) + Eθ t r * B t r := rfl

@[simp, grind =]
theorem localPoyntingFlux_apply (f : ℝ → ℝ → Vec2 → ℝ) (Eθ B : ℝ → ℝ → ℝ) (t r : ℝ) :
    localPoyntingFlux f Eθ B t r = (∫ p : Vec2, p 0 * f t r p) + Eθ t r * B t r := rfl

/-- Sum recovery $P_+(t, r) + P_-(t, r) = 2 r E_\theta(t, r)$. -/
theorem charPlus_add_charMinus (Eθ B : ℝ → ℝ → ℝ) (t r : ℝ) :
    charPlus Eθ B t r + charMinus Eθ B t r = 2 * (r * Eθ t r) := by
  rw [charPlus_apply, charMinus_apply]; ring

/-- Difference recovery $P_+(t, r) - P_-(t, r) = 2 r B(t, r)$. -/
theorem charPlus_sub_charMinus (Eθ B : ℝ → ℝ → ℝ) (t r : ℝ) :
    charPlus Eθ B t r - charMinus Eθ B t r = 2 * (r * B t r) := by
  rw [charPlus_apply, charMinus_apply]; ring

/-- Nonnegativity of `charHitTimeLeft`. -/
theorem charHitTimeLeft_nonneg (r₁ t r : ℝ) : 0 ≤ charHitTimeLeft r₁ t r :=
  le_max_left 0 _

/-- Nonnegativity of `charHitTimeRight`. -/
theorem charHitTimeRight_nonneg (r₂ t r : ℝ) : 0 ≤ charHitTimeRight r₂ t r :=
  le_max_left 0 _

/-- Inclusion $t_1(t, r) \in [0, t]$ whenever $t \ge 0$ and $r_1 \le r$. -/
theorem charHitTimeLeft_mem_Icc {r₁ t r : ℝ} (ht : 0 ≤ t) (hr : r₁ ≤ r) :
    charHitTimeLeft r₁ t r ∈ Icc 0 t :=
  ⟨le_max_left 0 _, max_le ht (by linarith)⟩

/-- Inclusion $t_2(t, r) \in [0, t]$ whenever $t \ge 0$ and $r \le r_2$. -/
theorem charHitTimeRight_mem_Icc {r₂ t r : ℝ} (ht : 0 ≤ t) (hr : r ≤ r₂) :
    charHitTimeRight r₂ t r ∈ Icc 0 t :=
  ⟨le_max_left 0 _, max_le ht (by linarith)⟩

/-- Radial confinement $r - t + \tau \in [r_1, r_2]$ along the backward $+1$ characteristic on
$[t_1(t, r), t]$. -/
theorem radius_along_left_mem_Icc {r₁ r₂ t r τ : ℝ} (hr : r ∈ Icc r₁ r₂)
    (hτ : τ ∈ Icc (charHitTimeLeft r₁ t r) t) :
    r - t + τ ∈ Icc r₁ r₂ := by
  have h1 := hτ.1; rw [charHitTimeLeft_apply] at h1
  exact ⟨by linarith [le_max_right 0 (t - r + r₁)], by linarith [hr.2, hτ.2]⟩

/-- Radial confinement $r + t - \tau \in [r_1, r_2]$ along the backward $-1$ characteristic on
$[t_2(t, r), t]$. -/
theorem radius_along_right_mem_Icc {r₁ r₂ t r τ : ℝ} (hr : r ∈ Icc r₁ r₂)
    (hτ : τ ∈ Icc (charHitTimeRight r₂ t r) t) :
    r + t - τ ∈ Icc r₁ r₂ := by
  have h1 := hτ.1; rw [charHitTimeRight_apply] at h1
  exact ⟨by linarith [hr.1, hτ.2], by linarith [le_max_right 0 (t - r₂ + r)]⟩

/-- Ordering $t_2(t, r) \le t_1(t, r)$ when $r \le r_m = (r_1 + r_2) / 2$. -/
theorem charHitTimeRight_le_charHitTimeLeft {r₁ r₂ t r : ℝ} (hr_med : r ≤ medianRadius r₁ r₂) :
    charHitTimeRight r₂ t r ≤ charHitTimeLeft r₁ t r := by
  rw [medianRadius_apply] at hr_med
  exact max_le_max_left 0 (by linarith)

/-- Ordering $t_1(t, r) \le t_2(t, r)$ when $r_m = (r_1 + r_2) / 2 \le r$. -/
theorem charHitTimeLeft_le_charHitTimeRight {r₁ r₂ t r : ℝ} (hr_med : medianRadius r₁ r₂ ≤ r) :
    charHitTimeLeft r₁ t r ≤ charHitTimeRight r₂ t r := by
  rw [medianRadius_apply] at hr_med
  exact max_le_max_left 0 (by linarith)

/-! ### 2. Transport equations and characteristic integral representations -/

/-- Oriented Fundamental Theorem of Calculus between any two points $u, v \in [A, B]$. -/
theorem integral_eq_sub_of_hasDerivWithinAt_of_mem_Icc {A B u v : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc A B, HasDerivWithinAt g (g' x) (Icc A B) x)
    (hg' : ContinuousOn g' (Icc A B)) (hu : u ∈ Icc A B) (hv : v ∈ Icc A B) :
    ∫ x in u..v, g' x = g v - g u := by
  rcases le_total u v with huv | hvu
  · exact integral_eq_sub_of_hasDerivWithinAt_Icc huv
      (fun x hx ↦ (hd x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).mono (Icc_subset_Icc hu.1 hv.2))
      (hg'.mono (Icc_subset_Icc hu.1 hv.2))
  · rw [intervalIntegral.integral_symm,
      integral_eq_sub_of_hasDerivWithinAt_Icc hvu
        (fun x hx ↦ (hd x ⟨hv.1.trans hx.1, hx.2.trans hu.2⟩).mono (Icc_subset_Icc hv.1 hu.2))
        (hg'.mono (Icc_subset_Icc hv.1 hu.2))]
    ring

private theorem hasDerivWithinAt_prod_curve {γ₁ γ₂ : ℝ → ℝ} {J : Set ℝ} {τ₀ v₁ v₂ : ℝ}
    (h₁ : HasDerivWithinAt γ₁ v₁ J τ₀) (h₂ : HasDerivWithinAt γ₂ v₂ J τ₀) :
    HasDerivWithinAt (fun τ ↦ (γ₁ τ, γ₂ τ)) (v₁, v₂) J τ₀ := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at h₁ h₂ ⊢
  refine (h₁.prodMk h₂).congr_fderiv ?_
  ext <;> simp [ContinuousLinearMap.prod_apply]

/-- Chain rule along a curve $(\gamma_1, \gamma_2)$ in $[a, b] \times [c, d]$ for a $C^1$
function. -/
theorem hasDerivWithinAt_comp_of_contDiffOn_prod {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc a b ×ˢ Icc c d))
    {J : Set ℝ} {γ₁ γ₂ : ℝ → ℝ} {τ₀ v₁ v₂ : ℝ}
    (hmem : MapsTo (fun τ ↦ (γ₁ τ, γ₂ τ)) J (Icc a b ×ˢ Icc c d)) (hτ₀ : τ₀ ∈ J)
    (hγ₁ : HasDerivWithinAt γ₁ v₁ J τ₀) (hγ₂ : HasDerivWithinAt γ₂ v₂ J τ₀) :
    HasDerivWithinAt (fun τ ↦ u (γ₁ τ) (γ₂ τ))
      (v₁ * derivWithin (fun τ ↦ u τ (γ₂ τ₀)) (Icc a b) (γ₁ τ₀) +
        v₂ * derivWithin (fun s ↦ u (γ₁ τ₀) s) (Icc c d) (γ₂ τ₀)) J τ₀ := by
  have hq₀ : (γ₁ τ₀, γ₂ τ₀) ∈ Icc a b ×ˢ Icc c d := hmem hτ₀
  have hdf := (hu.differentiableOn one_ne_zero (γ₁ τ₀, γ₂ τ₀) hq₀).hasFDerivWithinAt
  have hraw := HasFDerivWithinAt.comp_hasDerivWithinAt τ₀ hdf
    (hasDerivWithinAt_prod_curve hγ₁ hγ₂) hmem
  have hraw₁ := HasFDerivWithinAt.comp_hasDerivWithinAt (γ₁ τ₀) hdf
    (hasDerivWithinAt_prod_curve (hasDerivWithinAt_id (γ₁ τ₀) (Icc a b))
      (hasDerivWithinAt_const (γ₁ τ₀) (Icc a b) (γ₂ τ₀)))
    (fun τ (hτ : τ ∈ Icc a b) ↦ (⟨hτ, hq₀.2⟩ : (τ, γ₂ τ₀) ∈ Icc a b ×ˢ Icc c d))
  have hraw₂ := HasFDerivWithinAt.comp_hasDerivWithinAt (γ₂ τ₀) hdf
    (hasDerivWithinAt_prod_curve (hasDerivWithinAt_const (γ₂ τ₀) (Icc c d) (γ₁ τ₀))
      (hasDerivWithinAt_id (γ₂ τ₀) (Icc c d)))
    (fun s (hs : s ∈ Icc c d) ↦ (⟨hq₀.1, hs⟩ : (γ₁ τ₀, s) ∈ Icc a b ×ˢ Icc c d))
  have hd₁ := (hraw₁.congr (f₁ := fun τ ↦ u τ (γ₂ τ₀)) (fun _ _ ↦ rfl) rfl).derivWithin
    (uniqueDiffOn_Icc hab _ hq₀.1)
  have hd₂ := (hraw₂.congr (f₁ := fun s ↦ u (γ₁ τ₀) s) (fun _ _ ↦ rfl) rfl).derivWithin
    (uniqueDiffOn_Icc hcd _ hq₀.2)
  refine (hraw.congr (f₁ := fun τ ↦ u (γ₁ τ) (γ₂ τ)) (fun _ _ ↦ rfl) rfl).congr_deriv ?_
  have hsplit : ((v₁, v₂) : ℝ × ℝ) = v₁ • (1, (0 : ℝ)) + v₂ • ((0 : ℝ), 1) := by ext <;> simp
  rw [hd₁, hd₂, hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Radially weighted Ampère–Maxwell identity
$\partial_t(r E_\theta) + \partial_r(r B) = B - r j_\theta$. -/
theorem maxwell_sum_eq_one {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr : r₁ < r₂) (hT : 0 < T) (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ r * Eθ τ r) (Icc 0 T) t +
        derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r =
      B t r - r * angularCurrent f t r := by
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨_, hEθ_c1, hB_c1, _, _, hamp_θ, _⟩ := hmaxwell
  intro t ht r hr_mem
  have hd_t : derivWithin (fun τ ↦ r * Eθ τ r) (Icc 0 T) t =
      r * derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t :=
    ((hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hEθ_c1 ht hr_mem).const_mul r).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  have hd_r : derivWithin (fun s ↦ s * B t s) (Icc r₁ r₂) r =
      1 * B t r + r * derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r :=
    ((hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hB_c1 ht hr_mem)).derivWithin
      (uniqueDiffOn_Icc hr r hr_mem)
  rw [hd_t, hd_r, hamp_θ t ht r hr_mem]; ring

/-- Radially weighted Faraday identity $\partial_t(r B) + \partial_r(r E_\theta) = 0$. -/
theorem maxwell_sum_eq_two {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ r * B τ r) (Icc 0 T) t +
        derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r = 0 := by
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨_, _, hB_c1, _, _, _, hfar⟩ := hmaxwell
  intro t ht r hr_mem
  have hr_ne : r ≠ 0 := (hr₁.trans_le hr_mem.1).ne'
  have hd_t : derivWithin (fun τ ↦ r * B τ r) (Icc 0 T) t =
      r * derivWithin (fun τ ↦ B τ r) (Icc 0 T) t :=
    ((hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hB_c1 ht hr_mem).const_mul r).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  rw [hd_t, hfar t ht r hr_mem]; field_simp [hr_ne]; ring

/-- Outgoing 1D transport equation $\partial_t P_+ + \partial_r P_+ = B - r j_\theta$. -/
theorem charPlus_transport_eq {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ charPlus Eθ B τ r) (Icc 0 T) t +
        derivWithin (fun s ↦ charPlus Eθ B t s) (Icc r₁ r₂) r =
      B t r - r * angularCurrent f t r := by
  have h1 := maxwell_sum_eq_one hr hT hmaxwell
  have h2 := maxwell_sum_eq_two hr₁ hr hT hmaxwell
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, _⟩ := hmaxwell
  have hrEθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * Eθ t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hEθ_c1
  have hrB_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * B t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hB_c1
  intro t ht r hr_mem
  have hdt := (((hasDerivWithinAt_fst_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
      hT hr hrEθ_c1 ht hr_mem).add
    (hasDerivWithinAt_fst_of_contDiffOn_prod (u := fun t r ↦ r * B t r)
      hT hr hrB_c1 ht hr_mem)).congr (f₁ := fun τ ↦ r * Eθ τ r + r * B τ r)
      (fun _ _ ↦ rfl) rfl).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hdr := (((hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
      hT hr hrEθ_c1 ht hr_mem).add
    (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * B t r)
      hT hr hrB_c1 ht hr_mem)).congr (f₁ := fun s ↦ s * Eθ t s + s * B t s)
      (fun _ _ ↦ rfl) rfl).derivWithin (uniqueDiffOn_Icc hr r hr_mem)
  change derivWithin (fun τ ↦ r * Eθ τ r + r * B τ r) (Icc 0 T) t +
      derivWithin (fun s ↦ s * Eθ t s + s * B t s) (Icc r₁ r₂) r = _
  rw [hdt, hdr]; linarith [h1 t ht r hr_mem, h2 t ht r hr_mem]

/-- Incoming 1D transport equation $\partial_t P_- - \partial_r P_- = B - r j_\theta$. -/
theorem charMinus_transport_eq {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ charMinus Eθ B τ r) (Icc 0 T) t -
        derivWithin (fun s ↦ charMinus Eθ B t s) (Icc r₁ r₂) r =
      B t r - r * angularCurrent f t r := by
  have h1 := maxwell_sum_eq_one hr hT hmaxwell
  have h2 := maxwell_sum_eq_two hr₁ hr hT hmaxwell
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, _⟩ := hmaxwell
  have hrEθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * Eθ t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hEθ_c1
  have hrB_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * B t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hB_c1
  intro t ht r hr_mem
  have hdt := (((hasDerivWithinAt_fst_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
      hT hr hrEθ_c1 ht hr_mem).sub
    (hasDerivWithinAt_fst_of_contDiffOn_prod (u := fun t r ↦ r * B t r)
      hT hr hrB_c1 ht hr_mem)).congr (f₁ := fun τ ↦ r * Eθ τ r - r * B τ r)
      (fun _ _ ↦ rfl) rfl).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hdr := (((hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
      hT hr hrEθ_c1 ht hr_mem).sub
    (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * B t r)
      hT hr hrB_c1 ht hr_mem)).congr (f₁ := fun s ↦ s * Eθ t s - s * B t s)
      (fun _ _ ↦ rfl) rfl).derivWithin (uniqueDiffOn_Icc hr r hr_mem)
  change derivWithin (fun τ ↦ r * Eθ τ r - r * B τ r) (Icc 0 T) t -
      derivWithin (fun s ↦ s * Eθ t s - s * B t s) (Icc r₁ r₂) r = _
  rw [hdt, hdr]; linarith [h1 t ht r hr_mem, h2 t ht r hr_mem]

private theorem continuousOn_angularCurrent_of_maxwell {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Er Eθ B : ℝ → ℝ → ℝ} (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    ContinuousOn (fun q : ℝ × ℝ ↦ angularCurrent f q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) := by
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨_, hEθ_c1, hB_c1, _, _, hamp_θ, _⟩ := hmaxwell
  refine ((continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hEθ_c1).neg.sub
    (continuousOn_derivWithin_snd_of_contDiffOn_prod hT hr hB_c1)).congr ?_
  rintro ⟨t, r⟩ ⟨ht, hr_m⟩
  simp only [Pi.sub_apply, Pi.neg_apply]
  linarith [hamp_θ t ht r hr_m]

private theorem continuousOn_source_of_maxwell {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Er Eθ B : ℝ → ℝ → ℝ} (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    ContinuousOn (fun q : ℝ × ℝ ↦ B q.1 q.2 - q.2 * angularCurrent f q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
  have hjθ := continuousOn_angularCurrent_of_maxwell hr hT hmaxwell
  rw [isMaxwellSolutionOn_def] at hmaxwell
  exact hmaxwell.2.2.1.continuousOn.sub (continuousOn_snd.fun_mul hjθ)

/-- Characteristic integral representation of $P_+(t, r)$ along
$\tau \mapsto (\tau, r - t + \tau)$ from $t_1(t, r)$ to $t$. -/
theorem charPlus_eq_charFormula {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      charPlus Eθ B t r =
        charPlus Eθ B (charHitTimeLeft r₁ t r) (r - t + charHitTimeLeft r₁ t r) +
          ∫ τ in charHitTimeLeft r₁ t r..t,
            (B τ (r - t + τ) - (r - t + τ) * angularCurrent f τ (r - t + τ)) := by
  have htr := charPlus_transport_eq hr₁ hr hT hmaxwell
  have hsrc_cont := continuousOn_source_of_maxwell hr hT hmaxwell
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, _⟩ := hmaxwell
  have hP_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charPlus Eθ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hEθ_c1).add (contDiffOn_snd.mul hB_c1)
  intro t ht r hr_mem
  set t₁ : ℝ := charHitTimeLeft r₁ t r
  have ht₁_mem : t₁ ∈ Icc 0 t := charHitTimeLeft_mem_Icc ht.1 hr_mem.1
  have hcurve : MapsTo (fun τ ↦ (τ, r - t + τ)) (Icc t₁ t) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun τ hτ ↦ ⟨⟨ht₁_mem.1.trans hτ.1, hτ.2.trans ht.2⟩, radius_along_left_mem_Icc hr_mem hτ⟩
  have hd : ∀ τ ∈ Icc t₁ t,
      HasDerivWithinAt (fun σ ↦ charPlus Eθ B σ (r - t + σ))
        (B τ (r - t + τ) - (r - t + τ) * angularCurrent f τ (r - t + τ)) (Icc t₁ t) τ := by
    intro τ hτ
    have hγ₂ : HasDerivWithinAt (fun σ ↦ r - t + σ) 1 (Icc t₁ t) τ :=
      (hasDerivWithinAt_id τ (Icc t₁ t)).const_add (r - t)
    exact (hasDerivWithinAt_comp_of_contDiffOn_prod hT hr hP_c1 hcurve hτ
      (hasDerivWithinAt_id τ (Icc t₁ t)) hγ₂).congr_deriv (by
        have h := htr τ ⟨ht₁_mem.1.trans hτ.1, hτ.2.trans ht.2⟩ (r - t + τ)
          (radius_along_left_mem_Icc hr_mem hτ)
        linarith)
  have hint_cont : ContinuousOn
      (fun τ ↦ B τ (r - t + τ) - (r - t + τ) * angularCurrent f τ (r - t + τ)) (Icc t₁ t) :=
    hsrc_cont.comp (continuousOn_id.prodMk (continuousOn_const.add continuousOn_id)) hcurve
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc ht₁_mem.2 hd hint_cont
  have htop : r - t + t = r := by ring
  rw [htop] at hftc; linarith

/-- Characteristic integral representation of $P_-(t, r)$ along
$\tau \mapsto (\tau, r + t - \tau)$ from $t_2(t, r)$ to $t$. -/
theorem charMinus_eq_charFormula {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      charMinus Eθ B t r =
        charMinus Eθ B (charHitTimeRight r₂ t r) (r + t - charHitTimeRight r₂ t r) +
          ∫ τ in charHitTimeRight r₂ t r..t,
            (B τ (r + t - τ) - (r + t - τ) * angularCurrent f τ (r + t - τ)) := by
  have htr := charMinus_transport_eq hr₁ hr hT hmaxwell
  have hsrc_cont := continuousOn_source_of_maxwell hr hT hmaxwell
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, _⟩ := hmaxwell
  have hP_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charMinus Eθ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hEθ_c1).sub (contDiffOn_snd.mul hB_c1)
  intro t ht r hr_mem
  set t₂ : ℝ := charHitTimeRight r₂ t r
  have ht₂_mem : t₂ ∈ Icc 0 t := charHitTimeRight_mem_Icc ht.1 hr_mem.2
  have hcurve : MapsTo (fun τ ↦ (τ, r + t - τ)) (Icc t₂ t) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun τ hτ ↦ ⟨⟨ht₂_mem.1.trans hτ.1, hτ.2.trans ht.2⟩, radius_along_right_mem_Icc hr_mem hτ⟩
  have hd : ∀ τ ∈ Icc t₂ t,
      HasDerivWithinAt (fun σ ↦ charMinus Eθ B σ (r + t - σ))
        (B τ (r + t - τ) - (r + t - τ) * angularCurrent f τ (r + t - τ)) (Icc t₂ t) τ := by
    intro τ hτ
    have hγ₂ : HasDerivWithinAt (fun σ ↦ r + t - σ) (-1) (Icc t₂ t) τ :=
      ((hasDerivWithinAt_const τ (Icc t₂ t) (r + t)).sub
        (hasDerivWithinAt_id τ (Icc t₂ t))).congr_deriv (by ring)
    exact (hasDerivWithinAt_comp_of_contDiffOn_prod hT hr hP_c1 hcurve hτ
      (hasDerivWithinAt_id τ (Icc t₂ t)) hγ₂).congr_deriv (by
        have h := htr τ ⟨ht₂_mem.1.trans hτ.1, hτ.2.trans ht.2⟩ (r + t - τ)
          (radius_along_right_mem_Icc hr_mem hτ)
        linarith)
  have hint_cont : ContinuousOn
      (fun τ ↦ B τ (r + t - τ) - (r + t - τ) * angularCurrent f τ (r + t - τ)) (Icc t₂ t) :=
    hsrc_cont.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id)) hcurve
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc ht₂_mem.2 hd hint_cont
  have htop : r + t - t = r := by ring
  rw [htop] at hftc; linarith

/-- Characteristic representation of $r E_\theta(t, r)$ via $\frac{1}{2}(P_+ + P_-)$. -/
theorem r_mul_Eθ_eq_charFormula {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      r * Eθ t r =
        (1 / 2) * (charPlus Eθ B (charHitTimeLeft r₁ t r) (r - t + charHitTimeLeft r₁ t r) +
            charMinus Eθ B (charHitTimeRight r₂ t r) (r + t - charHitTimeRight r₂ t r)) +
          (1 / 2) * (∫ τ in charHitTimeLeft r₁ t r..t,
            (B τ (r - t + τ) - (r - t + τ) * angularCurrent f τ (r - t + τ))) +
          (1 / 2) * ∫ τ in charHitTimeRight r₂ t r..t,
            (B τ (r + t - τ) - (r + t - τ) * angularCurrent f τ (r + t - τ)) := by
  intro t ht r hr_mem
  linarith [charPlus_add_charMinus Eθ B t r, charPlus_eq_charFormula hr₁ hr hT hmaxwell t ht r
    hr_mem, charMinus_eq_charFormula hr₁ hr hT hmaxwell t ht r hr_mem]

/-- Characteristic representation of $r B(t, r)$ via $\frac{1}{2}(P_+ - P_-)$. -/
theorem r_mul_B_eq_charFormula {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      r * B t r =
        (1 / 2) * (charPlus Eθ B (charHitTimeLeft r₁ t r) (r - t + charHitTimeLeft r₁ t r) -
            charMinus Eθ B (charHitTimeRight r₂ t r) (r + t - charHitTimeRight r₂ t r)) +
          (1 / 2) * (∫ τ in charHitTimeLeft r₁ t r..t,
            (B τ (r - t + τ) - (r - t + τ) * angularCurrent f τ (r - t + τ))) -
          (1 / 2) * ∫ τ in charHitTimeRight r₂ t r..t,
            (B τ (r + t - τ) - (r + t - τ) * angularCurrent f τ (r + t - τ)) := by
  intro t ht r hr_mem
  linarith [charPlus_sub_charMinus Eθ B t r, charPlus_eq_charFormula hr₁ hr hT hmaxwell t ht r
    hr_mem, charMinus_eq_charFormula hr₁ hr hT hmaxwell t ht r hr_mem]

/-! ### 3. Local Poynting energy-momentum conservation law and moving-slice derivative -/

private theorem hasDerivWithinAt_localEnergyDensity {r₁ r₂ T Rp : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} (hr : r₁ < r₂) (hT : 0 < T)
    (hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) (hRp : 0 ≤ Rp)
    (hsupp : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    HasDerivWithinAt (fun τ ↦ localEnergyDensity f Er Eθ B τ r)
      (Er t r * derivWithin (fun τ ↦ Er τ r) (Icc 0 T) t +
        Eθ t r * derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t +
        B t r * derivWithin (fun τ ↦ B τ r) (Icc 0 T) t +
        ∫ p : Vec2, MeasureTheory.lorentzFactor p * derivWithin (fun τ ↦ f τ r p) (Icc 0 T) t)
      (Icc 0 T) t := by
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨hEr_c1, hEθ_c1, hB_c1, _, _, _, _⟩ := hmaxwell
  have hsq : ∀ {u : ℝ → ℝ → ℝ},
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      HasDerivWithinAt (fun τ ↦ u τ r ^ 2)
        (2 * u t r * derivWithin (fun τ ↦ u τ r) (Icc 0 T) t) (Icc 0 T) t := fun {u} hu ↦ by
    have hd := hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hu ht hr_mem
    exact (hd.fun_mul hd).congr (fun τ _ ↦ sq (u τ r)) (sq (u t r)) |>.congr_deriv (by ring)
  have hfield := (((hsq hEr_c1).add (hsq hEθ_c1)).add (hsq hB_c1)).const_mul (1 / 2 : ℝ)
  have hkin := hasDerivWithinAt_time_moment hT contDiff_lorentzFactor_vec2.continuous hf_c1 hRp
    hsupp ht hr_mem
  exact ((hfield.add hkin).congr (fun τ _ ↦ localEnergyDensity_apply f Er Eθ B τ r)
    (localEnergyDensity_apply f Er Eθ B t r)).congr_deriv (by ring)

private theorem hasDerivWithinAt_radius_mul_localPoyntingFlux {r₁ r₂ T Rp : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} (hr : r₁ < r₂) (hT : 0 < T)
    (hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) (hRp : 0 ≤ Rp)
    (hsupp : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    HasDerivWithinAt (fun s ↦ s * localPoyntingFlux f Eθ B t s)
      (derivWithin (fun s ↦ s * ∫ p : Vec2, p 0 * f t s p) (Icc r₁ r₂) r +
        derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r * B t r +
        r * Eθ t r * derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r)
      (Icc r₁ r₂) r := by
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, _⟩ := hmaxwell
  have hrEθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * Eθ t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hEθ_c1
  have hkin_s := (hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul
    (hasDerivWithinAt_radius_moment hr contDiff_coord_zero.continuous hf_c1 hRp hsupp ht hr_mem)
  have hkin : HasDerivWithinAt (fun s ↦ s * ∫ p : Vec2, p 0 * f t s p)
      (derivWithin (fun s ↦ s * ∫ p : Vec2, p 0 * f t s p) (Icc r₁ r₂) r) (Icc r₁ r₂) r :=
    hkin_s.congr_deriv (hkin_s.derivWithin (uniqueDiffOn_Icc hr r hr_mem)).symm
  have hfield := (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * Eθ t r)
    hT hr hrEθ_c1 ht hr_mem).fun_mul
    (hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hB_c1 ht hr_mem)
  have hcongr : EqOn (fun s ↦ s * localPoyntingFlux f Eθ B t s)
      (fun s ↦ s * (∫ p : Vec2, p 0 * f t s p) + (s * Eθ t s) * B t s) (Icc r₁ r₂) :=
    fun s _ ↦ by dsimp only; rw [localPoyntingFlux_apply]; ring
  exact ((hkin.add hfield).congr hcongr (hcongr hr_mem)).congr_deriv (by ring)

/-- Local Poynting energy-momentum conservation law
$\partial_t e + \frac{1}{r}\partial_r(r m) = 0$. -/
theorem localEnergy_continuity_eq {r₁ r₂ T : ℝ} {Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ localEnergyDensity f Er Eθ B τ r) (Icc 0 T) t +
        (1 / r) * derivWithin (fun s ↦ s * localPoyntingFlux f Eθ B t s) (Icc r₁ r₂) r = 0 := by
  have hw_eq := vlasov_weighted_continuity_eq hr₁ hr hT
    (contDiff_lorentzFactor_vec2.of_le (by simp)) hvlasov hsupp
  have hvl := hvlasov; rw [isVlasovSolutionOn_def] at hvl; obtain ⟨hf_c1, _⟩ := hvl
  obtain ⟨Rp, hRp, hRp_supp⟩ := hsupp
  intro t ht r hr_mem
  have hr_ne : r ≠ 0 := (hr₁.trans_le hr_mem.1).ne'
  have hde := (hasDerivWithinAt_localEnergyDensity hr hT hf_c1 hmaxwell hRp hRp_supp ht
    hr_mem).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hdrm := (hasDerivWithinAt_radius_mul_localPoyntingFlux hr hT hf_c1 hmaxwell hRp hRp_supp ht
    hr_mem).derivWithin (uniqueDiffOn_Icc hr r hr_mem)
  have hdt_kin := (hasDerivWithinAt_time_moment hT contDiff_lorentzFactor_vec2.continuous hf_c1
    hRp hRp_supp ht hr_mem).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hp0_eq : ∀ s, (∫ p : Vec2, MeasureTheory.lorentzFactor p * relVelR p * f t s p) =
      ∫ p : Vec2, p 0 * f t s p := fun s ↦ by
    congr 1; ext p
    rw [relVelR_apply, mul_div_cancel₀ _ (MeasureTheory.lorentzFactor_pos p).ne']
  have hw_t := hw_eq t ht r hr_mem
  simp_rw [hp0_eq] at hw_t
  rw [hdt_kin] at hw_t
  have hforce_pt : (fun p : Vec2 ↦
        (fderiv ℝ (MeasureTheory.lorentzFactor (E := Vec2)) p (vec2 1 0) *
            radialForce (Er t r) (B t r + Bext t r) r p +
          fderiv ℝ (MeasureTheory.lorentzFactor (E := Vec2)) p (vec2 0 1) *
            angularForce (Eθ t r) (B t r + Bext t r) r p) * f t r p) =
      fun p : Vec2 ↦ Er t r * (relVelR p * f t r p) + Eθ t r * (relVelTheta p * f t r p) := by
    ext p
    rw [fderiv_lorentzFactor_vec2_coord_zero, fderiv_lorentzFactor_vec2_coord_one,
      radialForce_apply, angularForce_apply]
    ring
  have hf_cont : Continuous (fun p : Vec2 ↦ f t r p) :=
    (contDiff_momentum_slice hf_c1 ht hr_mem).continuous
  have hint_jr : Integrable (fun p : Vec2 ↦ Er t r * (relVelR p * f t r p)) volume :=
    integrable_vec2_of_norm_gt
      (continuous_const.fun_mul (contDiff_relVelR.continuous.fun_mul hf_cont)) hRp
      fun p hp ↦ by rw [hRp_supp t ht r hr_mem p hp, mul_zero, mul_zero]
  have hint_jθ : Integrable (fun p : Vec2 ↦ Eθ t r * (relVelTheta p * f t r p)) volume :=
    integrable_vec2_of_norm_gt
      (continuous_const.fun_mul (contDiff_relVelTheta.continuous.fun_mul hf_cont)) hRp
      fun p hp ↦ by rw [hRp_supp t ht r hr_mem p hp, mul_zero, mul_zero]
  rw [hforce_pt, MeasureTheory.integral_add hint_jr hint_jθ, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, ← radialCurrent_apply, ← angularCurrent_apply] at hw_t
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨_, _, _, _, hamp_r, hamp_θ, hfar⟩ := hmaxwell
  rw [hde, hdrm, hamp_r t ht r hr_mem, hamp_θ t ht r hr_mem, hfar t ht r hr_mem]
  field_simp [hr_ne] at hw_t ⊢
  linarith

/-- Moving-boundary derivative of
$\tau \mapsto \int_{\alpha(\tau)}^{\beta(\tau)} r u(\tau, r)\,dr$ for a cylindrical conservation
pair $\partial_t u + \frac{1}{r}\partial_r(r v) = 0$. -/
theorem hasDerivWithinAt_radial_slice_of_continuity_eq {r₁ r₂ T a b : ℝ}
    {u v : ℝ → ℝ → ℝ} {α β : ℝ → ℝ} {τ₀ α' β' : ℝ}
    (hr₁ : 0 < r₁)
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hdu_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ u τ q.2) (Icc 0 T) q.1) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hu_deriv : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ u τ r) (derivWithin (fun τ ↦ u τ r) (Icc 0 T) t) (Icc 0 T) t)
    (hrv_deriv : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ s * v t s)
        (derivWithin (fun s ↦ s * v t s) (Icc r₁ r₂) r) (Icc r₁ r₂) r)
    (hcont_eq : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ u τ r) (Icc 0 T) t +
        (1 / r) * derivWithin (fun s ↦ s * v t s) (Icc r₁ r₂) r = 0)
    (hab : Icc a b ⊆ Icc 0 T) (hτ₀ : τ₀ ∈ Icc a b)
    (hα_mem : ∀ τ ∈ Icc a b, α τ ∈ Icc r₁ r₂) (hβ_mem : ∀ τ ∈ Icc a b, β τ ∈ Icc r₁ r₂)
    (hα : HasDerivWithinAt α α' (Icc a b) τ₀) (hβ : HasDerivWithinAt β β' (Icc a b) τ₀) :
    HasDerivWithinAt (fun τ ↦ ∫ s in α τ..β τ, s * u τ s)
      (β τ₀ * (β' * u τ₀ (β τ₀) - v τ₀ (β τ₀)) -
        α τ₀ * (α' * u τ₀ (α τ₀) - v τ₀ (α τ₀))) (Icc a b) τ₀ := by
  have hτ₀_T : τ₀ ∈ Icc 0 T := hab hτ₀
  have hF : ContinuousOn (Function.uncurry fun s τ ↦ s * u τ s) (Icc r₁ r₂ ×ˢ Icc a b) :=
    continuousOn_fst.fun_mul
      (hu_cont.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hab hq.2, hq.1⟩)
  have hFt : ContinuousOn
      (Function.uncurry fun s τ ↦ s * derivWithin (fun σ ↦ u σ s) (Icc 0 T) τ)
      (Icc r₁ r₂ ×ˢ Icc a b) :=
    continuousOn_fst.fun_mul
      (hdu_cont.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hab hq.2, hq.1⟩)
  have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF hFt
    (fun s hs τ hτ ↦ ((hu_deriv τ (hab hτ) s hs).mono hab).const_mul s) hτ₀
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hα_mem))
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hβ_mem)) hα hβ
  refine hleib.congr_deriv ?_
  have hrewrite : EqOn
      (fun s ↦ s * derivWithin (fun σ ↦ u σ s) (Icc 0 T) τ₀)
      (fun s ↦ -derivWithin (fun r' ↦ r' * v τ₀ r') (Icc r₁ r₂) s) (Icc r₁ r₂) := fun s hs ↦ by
    have hm := congrArg (s * ·) (hcont_eq τ₀ hτ₀_T s hs)
    field_simp [(hr₁.trans_le hs.1).ne'] at hm; linarith
  have huIcc_sub : uIcc (α τ₀) (β τ₀) ⊆ Icc r₁ r₂ := fun s hs ↦ by
    rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(hα_mem τ₀ hτ₀).1.trans h1, h2.trans (hβ_mem τ₀ hτ₀).2⟩
    · exact ⟨(hβ_mem τ₀ hτ₀).1.trans h1, h2.trans (hα_mem τ₀ hτ₀).2⟩
  have hdrv_cont : ContinuousOn
      (fun s ↦ -derivWithin (fun r' ↦ r' * v τ₀ r') (Icc r₁ r₂) s) (Icc r₁ r₂) :=
    (continuousOn_id.fun_mul (hdu_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨hτ₀_T, hs⟩)).congr hrewrite.symm
  rw [intervalIntegral.integral_congr (hrewrite.mono huIcc_sub),
    integral_eq_sub_of_hasDerivWithinAt_of_mem_Icc
      (g := fun s ↦ -(s * v τ₀ s)) (fun s hs ↦ (hrv_deriv τ₀ hτ₀_T s hs).neg)
      hdrv_cont (hα_mem τ₀ hτ₀) (hβ_mem τ₀ hτ₀)]
  ring

/-! ### 4. Pointwise relativistic flux domination, cone estimates, and energy identity -/

/-- Relativistic velocity-energy inequality $|\hat{p}_\theta| \le p^0 - |p_r|$ on `Vec2`. -/
theorem abs_relVelTheta_le_lorentzFactor_sub_abs_coord_zero (p : Vec2) :
    |relVelTheta p| ≤ MeasureTheory.lorentzFactor p - |p 0| := by
  set γ : ℝ := MeasureTheory.lorentzFactor p
  set a : ℝ := (p 0) ^ 2
  set b : ℝ := |p 1|
  have hγ_pos : 0 < γ := MeasureTheory.lorentzFactor_pos p
  have hγ_sq : γ ^ 2 = 1 + a + b ^ 2 := by
    dsimp only [γ, a, b]
    rw [MeasureTheory.sq_lorentzFactor, norm_sq_eq_coords, sq_abs]
    ring
  have hsos : 0 ≤ (γ ^ 2 - b) ^ 2 - (γ * |p 0|) ^ 2 := by
    have ha : |p 0| ^ 2 = a := sq_abs (p 0)
    have hid : (γ ^ 2 - b) ^ 2 - (γ * |p 0|) ^ 2 = (b ^ 2 - b + 1) ^ 2 + a * (b - 1) ^ 2 := by
      rw [mul_pow, ha, hγ_sq]; ring
    rw [hid]; positivity
  have hpos_lhs : 0 ≤ γ ^ 2 - b := by
    have hq : γ ^ 2 - b = a + (b - 1 / 2) ^ 2 + 3 / 4 := by rw [hγ_sq]; ring
    rw [hq]; positivity
  have hprod_nn : 0 ≤ γ * |p 0| := mul_nonneg hγ_pos.le (abs_nonneg _)
  have hmul_le : γ * |p 0| ≤ γ ^ 2 - b := by nlinarith
  rw [relVelTheta_apply, abs_div, abs_of_pos hγ_pos, div_le_iff₀ hγ_pos]
  dsimp only [γ, b] at hmul_le ⊢
  linarith

/-- Nonnegativity of `localEnergyDensity` for nonnegative phase-space distributions. -/
theorem localEnergyDensity_nonneg {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} {t r : ℝ}
    (hf : ∀ p : Vec2, 0 ≤ f t r p) :
    0 ≤ localEnergyDensity f Er Eθ B t r := by
  rw [localEnergyDensity_apply]
  refine add_nonneg (by positivity) (MeasureTheory.integral_nonneg fun p ↦ ?_)
  exact mul_nonneg (MeasureTheory.lorentzFactor_pos p).le (hf p)

private theorem abs_angularCurrent_le_energy_pm {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    {t r Rp : ℝ} (hf_cont : Continuous (fun p : Vec2 ↦ f t r p))
    (hf_nn : ∀ p : Vec2, 0 ≤ f t r p) (hRp : 0 ≤ Rp)
    (hsupp : ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0) :
    |angularCurrent f t r| ≤ localEnergyDensity f Er Eθ B t r - localPoyntingFlux f Eθ B t r ∧
    |angularCurrent f t r| ≤ localEnergyDensity f Er Eθ B t r + localPoyntingFlux f Eθ B t r := by
  have hint_abs : Integrable (fun p : Vec2 ↦ |relVelTheta p| * f t r p) volume :=
    integrable_vec2_of_norm_gt (contDiff_relVelTheta.continuous.abs.fun_mul hf_cont) hRp
      fun p hp ↦ by rw [hsupp p hp, mul_zero]
  have hint_γ : Integrable (fun p : Vec2 ↦ MeasureTheory.lorentzFactor p * f t r p) volume :=
    integrable_vec2_of_norm_gt (contDiff_lorentzFactor_vec2.continuous.fun_mul hf_cont) hRp
      fun p hp ↦ by rw [hsupp p hp, mul_zero]
  have hint_p0 : Integrable (fun p : Vec2 ↦ p 0 * f t r p) volume :=
    integrable_vec2_of_norm_gt (contDiff_coord_zero.continuous.fun_mul hf_cont) hRp
      fun p hp ↦ by rw [hsupp p hp, mul_zero]
  have habs_j : |angularCurrent f t r| ≤ ∫ p : Vec2, |relVelTheta p| * f t r p := by
    rw [angularCurrent_apply, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    congr 1; ext p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn p)]
  have hpt_sub : ∀ p : Vec2, |relVelTheta p| * f t r p ≤
      (MeasureTheory.lorentzFactor p - p 0) * f t r p := fun p ↦
    mul_le_mul_of_nonneg_right
      ((abs_relVelTheta_le_lorentzFactor_sub_abs_coord_zero p).trans
        (by linarith [le_abs_self (p 0)])) (hf_nn p)
  have hpt_add : ∀ p : Vec2, |relVelTheta p| * f t r p ≤
      (MeasureTheory.lorentzFactor p + p 0) * f t r p := fun p ↦
    mul_le_mul_of_nonneg_right
      ((abs_relVelTheta_le_lorentzFactor_sub_abs_coord_zero p).trans
        (by linarith [neg_le_abs (p 0)])) (hf_nn p)
  have hint_sub : Integrable (fun p : Vec2 ↦ (MeasureTheory.lorentzFactor p - p 0) * f t r p)
      volume :=
    integrable_vec2_of_norm_gt
      ((contDiff_lorentzFactor_vec2.continuous.sub
        contDiff_coord_zero.continuous).fun_mul hf_cont)
      hRp fun p hp ↦ by rw [hsupp p hp, mul_zero]
  have hint_add : Integrable (fun p : Vec2 ↦ (MeasureTheory.lorentzFactor p + p 0) * f t r p)
      volume :=
    integrable_vec2_of_norm_gt
      ((contDiff_lorentzFactor_vec2.continuous.add
        contDiff_coord_zero.continuous).fun_mul hf_cont)
      hRp fun p hp ↦ by rw [hsupp p hp, mul_zero]
  have hsub_int : (∫ p : Vec2, (MeasureTheory.lorentzFactor p - p 0) * f t r p) =
      (∫ p : Vec2, MeasureTheory.lorentzFactor p * f t r p) - ∫ p : Vec2, p 0 * f t r p := by
    simp_rw [sub_mul]; exact MeasureTheory.integral_sub hint_γ hint_p0
  have hadd_int : (∫ p : Vec2, (MeasureTheory.lorentzFactor p + p 0) * f t r p) =
      (∫ p : Vec2, MeasureTheory.lorentzFactor p * f t r p) + ∫ p : Vec2, p 0 * f t r p := by
    simp_rw [add_mul]; exact MeasureTheory.integral_add hint_γ hint_p0
  have h1 := habs_j.trans (MeasureTheory.integral_mono hint_abs hint_sub hpt_sub)
  have h2 := habs_j.trans (MeasureTheory.integral_mono hint_abs hint_add hpt_add)
  rw [hsub_int] at h1; rw [hadd_int] at h2
  rw [localEnergyDensity_apply, localPoyntingFlux_apply]
  have hsq_sub : 0 ≤ (1 / 2) * (Er t r ^ 2 + (Eθ t r - B t r) ^ 2) := by positivity
  have hsq_add : 0 ≤ (1 / 2) * (Er t r ^ 2 + (Eθ t r + B t r) ^ 2) := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

private theorem intervalIntegral_mono_subinterval {A B c d : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc A B)) (hg_nn : ∀ x ∈ Icc A B, 0 ≤ g x)
    (hAc : A ≤ c) (hcd : c ≤ d) (hdB : d ≤ B) :
    (∫ x in c..d, g x) ≤ ∫ x in A..B, g x := by
  have hint_Ac : IntervalIntegrable g volume A c :=
    (hg_cont.mono (Icc_subset_Icc_right (hcd.trans hdB))).intervalIntegrable_of_Icc hAc
  have hint_cd : IntervalIntegrable g volume c d :=
    (hg_cont.mono (Icc_subset_Icc hAc hdB)).intervalIntegrable_of_Icc hcd
  have hint_dB : IntervalIntegrable g volume d B :=
    (hg_cont.mono (Icc_subset_Icc_left (hAc.trans hcd))).intervalIntegrable_of_Icc hdB
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals hint_Ac hint_cd
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (hint_Ac.trans hint_cd) hint_dB
  have hnn1 : 0 ≤ ∫ x in A..c, g x :=
    intervalIntegral.integral_nonneg hAc fun x hx ↦ hg_nn x ⟨hx.1, hx.2.trans (hcd.trans hdB)⟩
  have hnn2 : 0 ≤ ∫ x in d..B, g x :=
    intervalIntegral.integral_nonneg hdB fun x hx ↦ hg_nn x ⟨(hAc.trans hcd).trans hx.1, hx.2⟩
  linarith only [hadj1, hadj2, hnn1, hnn2]

private theorem poynting_regularity_pack {r₁ r₂ T Rp : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} (hr : r₁ < r₂) (hT : 0 < T)
    (hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) (hRp : 0 ≤ Rp)
    (hsupp : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0) :
    ContinuousOn (fun q : ℝ × ℝ ↦ localEnergyDensity f Er Eθ B q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ localPoyntingFlux f Eθ B q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) ∧
    ContinuousOn
      (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ localEnergyDensity f Er Eθ B τ q.2) (Icc 0 T) q.1)
      (Icc 0 T ×ˢ Icc r₁ r₂) ∧
    (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ localEnergyDensity f Er Eθ B τ r)
        (derivWithin (fun τ ↦ localEnergyDensity f Er Eθ B τ r) (Icc 0 T) t) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ s * localPoyntingFlux f Eθ B t s)
        (derivWithin (fun s ↦ s * localPoyntingFlux f Eθ B t s) (Icc r₁ r₂) r)
        (Icc r₁ r₂) r) := by
  have hd_e := fun (t : ℝ) (ht : t ∈ Icc 0 T) (r : ℝ) (hr_m : r ∈ Icc r₁ r₂) ↦
    hasDerivWithinAt_localEnergyDensity hr hT hf_c1 hmaxwell hRp hsupp ht hr_m
  have hd_rm := fun (t : ℝ) (ht : t ∈ Icc 0 T) (r : ℝ) (hr_m : r ∈ Icc r₁ r₂) ↦
    hasDerivWithinAt_radius_mul_localPoyntingFlux hr hT hf_c1 hmaxwell hRp hsupp ht hr_m
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨hEr_c1, hEθ_c1, hB_c1, _, _, _, _⟩ := hmaxwell
  have hkin_e : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ p : Vec2, MeasureTheory.lorentzFactor p * f q.1 q.2 p)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
    refine continuousOn_integral_vec2_param
      (H := fun t r p ↦ MeasureTheory.lorentzFactor p * f t r p) ?_ hRp
      fun t ht r hr_m p hp ↦ by rw [hsupp t ht r hr_m p hp, mul_zero]
    exact (contDiff_lorentzFactor_vec2.continuous.comp
      continuous_snd.snd).continuousOn.fun_mul hf_c1.continuousOn
  have hkin_m : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ p : Vec2, p 0 * f q.1 q.2 p)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
    refine continuousOn_integral_vec2_param (H := fun t r p ↦ p 0 * f t r p) ?_ hRp
      fun t ht r hr_m p hp ↦ by rw [hsupp t ht r hr_m p hp, mul_zero]
    exact (contDiff_coord_zero.continuous.comp
      continuous_snd.snd).continuousOn.fun_mul hf_c1.continuousOn
  have he_cont : ContinuousOn (fun q : ℝ × ℝ ↦ localEnergyDensity f Er Eθ B q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (((continuousOn_const (c := (1 / 2 : ℝ))).fun_mul
      (((hEr_c1.continuousOn.pow 2).add (hEθ_c1.continuousOn.pow 2)).add
        (hB_c1.continuousOn.pow 2))).add hkin_e).congr
      fun q _ ↦ (localEnergyDensity_apply f Er Eθ B q.1 q.2).symm
  have hm_cont : ContinuousOn (fun q : ℝ × ℝ ↦ localPoyntingFlux f Eθ B q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (hkin_m.add (hEθ_c1.continuousOn.fun_mul hB_c1.continuousOn)).congr
      fun q _ ↦ (localPoyntingFlux_apply f Eθ B q.1 q.2).symm
  have hdt_kin_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦
        ∫ p : Vec2, MeasureTheory.lorentzFactor p * derivWithin (fun τ ↦ f τ q.2 p) (Icc 0 T) q.1)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
    refine continuousOn_integral_vec2_param
      (H := fun t r p ↦ MeasureTheory.lorentzFactor p *
        derivWithin (fun τ ↦ f τ r p) (Icc 0 T) t) ?_ hRp
      fun t ht r hr_m p hp ↦ by
        rw [((hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr
          (fun τ hτ ↦ hsupp τ hτ r hr_m p hp) (hsupp t ht r hr_m p hp)).derivWithin
          (uniqueDiffOn_Icc hT t ht), mul_zero]
    exact (contDiff_lorentzFactor_vec2.continuous.comp
      continuous_snd.snd).continuousOn.fun_mul
      (continuousOn_derivWithin_time_phase hr hT hf_c1)
  have hde_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ localEnergyDensity f Er Eθ B τ q.2) (Icc 0 T) q.1)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    ((((hEr_c1.continuousOn.fun_mul
          (continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hEr_c1)).add
        (hEθ_c1.continuousOn.fun_mul
          (continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hEθ_c1))).add
      (hB_c1.continuousOn.fun_mul
        (continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hB_c1))).add
      hdt_kin_cont).congr fun ⟨t, r⟩ ⟨ht, hr_m⟩ ↦
        (hd_e t ht r hr_m).derivWithin (uniqueDiffOn_Icc hT t ht)
  exact ⟨he_cont, hm_cont, hde_cont,
    fun t ht r hr_m ↦ (hd_e t ht r hr_m).congr_deriv
      ((hd_e t ht r hr_m).derivWithin (uniqueDiffOn_Icc hT t ht)).symm,
    fun t ht r hr_m ↦ (hd_rm t ht r hr_m).congr_deriv
      ((hd_rm t ht r hr_m).derivWithin (uniqueDiffOn_Icc hr r hr_m)).symm⟩

private theorem continuousOn_weighted_along_left {r₁ r₂ T t r : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    ContinuousOn (fun τ ↦ (r - t + τ) * u τ (r - t + τ)) (Icc (charHitTimeLeft r₁ t r) t) := by
  have ht₁_mem := charHitTimeLeft_mem_Icc ht.1 hr_mem.1
  have hcurve : MapsTo (fun τ : ℝ ↦ (τ, r - t + τ))
      (Icc (charHitTimeLeft r₁ t r) t) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun τ hτ ↦ ⟨⟨ht₁_mem.1.trans hτ.1, hτ.2.trans ht.2⟩, radius_along_left_mem_Icc hr_mem hτ⟩
  have hc : ContinuousOn (fun τ : ℝ ↦ r - t + τ) (Icc (charHitTimeLeft r₁ t r) t) :=
    (continuousOn_const (c := r - t)).add continuousOn_id
  exact hc.fun_mul (hu.comp (continuousOn_id.prodMk hc) hcurve)

private theorem continuousOn_weighted_along_right {r₁ r₂ T t r : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    ContinuousOn (fun τ ↦ (r + t - τ) * u τ (r + t - τ)) (Icc (charHitTimeRight r₂ t r) t) := by
  have ht₂_mem := charHitTimeRight_mem_Icc ht.1 hr_mem.2
  have hcurve : MapsTo (fun τ : ℝ ↦ (τ, r + t - τ))
      (Icc (charHitTimeRight r₂ t r) t) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun τ hτ ↦ ⟨⟨ht₂_mem.1.trans hτ.1, hτ.2.trans ht.2⟩, radius_along_right_mem_Icc hr_mem hτ⟩
  have hc : ContinuousOn (fun τ : ℝ ↦ r + t - τ) (Icc (charHitTimeRight r₂ t r) t) :=
    (continuousOn_const (c := r + t)).sub continuousOn_id
  exact hc.fun_mul (hu.comp (continuousOn_id.prodMk hc) hcurve)

private theorem continuousOn_boundary_product {r₁ r₂ T rb : ℝ} {Eb Eθ B : ℝ → ℝ → ℝ}
    (hEθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hB_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hrb : rb ∈ Icc r₁ r₂) (hbdry : ∀ τ ∈ Icc 0 T, Eθ τ rb = Eb τ rb) :
    ContinuousOn (fun τ ↦ Eb τ rb * B τ rb) (Icc 0 T) := by
  have hcurve : MapsTo (fun τ : ℝ ↦ (τ, rb)) (Icc 0 T) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun τ hτ ↦ ⟨hτ, hrb⟩
  exact ((hEθ_c1.continuousOn.fun_mul hB_c1.continuousOn).comp
    (continuousOn_id.prodMk (continuousOn_const (c := rb))) hcurve).congr fun τ hτ ↦ by
      dsimp only [Function.comp_apply, id]; rw [hbdry τ hτ]

private theorem cone_weighted_integral_mono {r₁ r₂ T t r : ℝ} {w u v : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁)
    (hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hpt : ∀ τ ∈ Icc 0 T, ∀ s ∈ Icc r₁ r₂,
      |w τ s| ≤ u τ s - v τ s ∧ |w τ s| ≤ u τ s + v τ s)
    (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    (∫ τ in charHitTimeLeft r₁ t r..t, (r - t + τ) * |w τ (r - t + τ)|) +
      (∫ τ in charHitTimeRight r₂ t r..t, (r + t - τ) * |w τ (r + t - τ)|) ≤
    (∫ τ in charHitTimeLeft r₁ t r..t,
        (r - t + τ) * (u τ (r - t + τ) - v τ (r - t + τ))) +
      ∫ τ in charHitTimeRight r₂ t r..t,
        (r + t - τ) * (u τ (r + t - τ) + v τ (r + t - τ)) := by
  have hw_abs : ContinuousOn (fun q : ℝ × ℝ ↦ |w q.1 q.2|) (Icc 0 T ×ˢ Icc r₁ r₂) := hw_cont.abs
  have hu_sub : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - v q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    hu_cont.sub hv_cont
  have hu_add : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 + v q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    hu_cont.add hv_cont
  have hjL_cont := continuousOn_weighted_along_left (u := fun τ s ↦ |w τ s|) hw_abs ht hr_mem
  have hgL_cont := continuousOn_weighted_along_left
    (u := fun τ s ↦ u τ s - v τ s) hu_sub ht hr_mem
  have hjR_cont := continuousOn_weighted_along_right (u := fun τ s ↦ |w τ s|) hw_abs ht hr_mem
  have hgR_cont := continuousOn_weighted_along_right
    (u := fun τ s ↦ u τ s + v τ s) hu_add ht hr_mem
  have ht₁_mem := charHitTimeLeft_mem_Icc ht.1 hr_mem.1
  have ht₂_mem := charHitTimeRight_mem_Icc ht.1 hr_mem.2
  exact add_le_add
    (intervalIntegral.integral_mono_on ht₁_mem.2
      (hjL_cont.intervalIntegrable_of_Icc (μ := volume) ht₁_mem.2)
      (hgL_cont.intervalIntegrable_of_Icc (μ := volume) ht₁_mem.2) fun τ hτ ↦ by
        have hs := radius_along_left_mem_Icc hr_mem hτ
        exact mul_le_mul_of_nonneg_left
          (hpt τ ⟨ht₁_mem.1.trans hτ.1, hτ.2.trans ht.2⟩ _ hs).1 (hr₁.le.trans hs.1))
    (intervalIntegral.integral_mono_on ht₂_mem.2
      (hjR_cont.intervalIntegrable_of_Icc (μ := volume) ht₂_mem.2)
      (hgR_cont.intervalIntegrable_of_Icc (μ := volume) ht₂_mem.2) fun τ hτ ↦ by
        have hs := radius_along_right_mem_Icc hr_mem hτ
        exact mul_le_mul_of_nonneg_left
          (hpt τ ⟨ht₂_mem.1.trans hτ.1, hτ.2.trans ht.2⟩ _ hs).2 (hr₁.le.trans hs.1))

private theorem cone_apex_triangle_eq {r₁ r₂ T t r a : ℝ} {u v : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁)
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hdu_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ u τ q.2) (Icc 0 T) q.1) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hu_deriv : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ u τ r) (derivWithin (fun τ ↦ u τ r) (Icc 0 T) t) (Icc 0 T) t)
    (hrv_deriv : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ s * v t s)
        (derivWithin (fun s ↦ s * v t s) (Icc r₁ r₂) r) (Icc r₁ r₂) r)
    (hcont_eq : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ u τ r) (Icc 0 T) t +
        (1 / r) * derivWithin (fun s ↦ s * v t s) (Icc r₁ r₂) r = 0)
    (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂)
    (ha_T : Icc a t ⊆ Icc 0 T) (ha_le : a ≤ t)
    (ht₁_a : charHitTimeLeft r₁ t r ≤ a) (ht₂_a : charHitTimeRight r₂ t r ≤ a) :
    (∫ r' in (r - t + a)..(r + t - a), r' * u a r') =
      (∫ τ in a..t, (r - t + τ) * (u τ (r - t + τ) - v τ (r - t + τ))) +
      ∫ τ in a..t, (r + t - τ) * (u τ (r + t - τ) + v τ (r + t - τ)) := by
  have hu_sub : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - v q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    hu_cont.sub hv_cont
  have hu_add : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 + v q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    hu_cont.add hv_cont
  have hgL_cont : ContinuousOn (fun τ ↦ (r - t + τ) * (u τ (r - t + τ) - v τ (r - t + τ)))
      (Icc a t) :=
    (continuousOn_weighted_along_left
      (u := fun τ s ↦ u τ s - v τ s) hu_sub ht hr_mem).mono (Icc_subset_Icc_left ht₁_a)
  have hgR_cont : ContinuousOn (fun τ ↦ (r + t - τ) * (u τ (r + t - τ) + v τ (r + t - τ)))
      (Icc a t) :=
    (continuousOn_weighted_along_right
      (u := fun τ s ↦ u τ s + v τ s) hu_add ht hr_mem).mono (Icc_subset_Icc_left ht₂_a)
  have hα_mem : ∀ τ ∈ Icc a t, r - t + τ ∈ Icc r₁ r₂ :=
    fun _ hτ ↦ radius_along_left_mem_Icc hr_mem ⟨ht₁_a.trans hτ.1, hτ.2⟩
  have hβ_mem : ∀ τ ∈ Icc a t, r + t - τ ∈ Icc r₁ r₂ :=
    fun _ hτ ↦ radius_along_right_mem_Icc hr_mem ⟨ht₂_a.trans hτ.1, hτ.2⟩
  have hd_Φ₁ : ∀ τ ∈ Icc a t,
      HasDerivWithinAt (fun σ ↦ ∫ r' in (r - t + σ)..(r + t - σ), r' * u σ r')
        (-((r + t - τ) * (u τ (r + t - τ) + v τ (r + t - τ)) +
          (r - t + τ) * (u τ (r - t + τ) - v τ (r - t + τ)))) (Icc a t) τ := fun τ hτ ↦ by
    have hγ₂ : HasDerivWithinAt (fun σ ↦ r + t - σ) (-1) (Icc a t) τ :=
      ((hasDerivWithinAt_const τ (Icc a t) (r + t)).sub
        (hasDerivWithinAt_id τ (Icc a t))).congr_deriv (by ring)
    exact (hasDerivWithinAt_radial_slice_of_continuity_eq hr₁ hu_cont hdu_cont hu_deriv hrv_deriv
      hcont_eq ha_T hτ hα_mem hβ_mem
      ((hasDerivWithinAt_id τ (Icc a t)).const_add (r - t)) hγ₂).congr_deriv (by ring)
  have hftc₁ := integral_eq_sub_of_hasDerivWithinAt_Icc ha_le hd_Φ₁ (hgR_cont.add hgL_cont).neg
  have hΦ₁_top : (∫ r' in (r - t + t)..(r + t - t), r' * u t r') = 0 := by
    have h1 : r - t + t = r := by ring
    have h2 : r + t - t = r := by ring
    rw [h1, h2, intervalIntegral.integral_same]
  rw [hΦ₁_top, intervalIntegral.integral_neg,
    intervalIntegral.integral_add
      (hgR_cont.intervalIntegrable_of_Icc (μ := volume) ha_le)
      (hgL_cont.intervalIntegrable_of_Icc (μ := volume) ha_le)] at hftc₁
  linarith only [hftc₁]

private theorem cone_flux_bound_le_of_continuity_eq {r₁ r₂ T t r : ℝ}
    {u v : ℝ → ℝ → ℝ} {vb : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hdu_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ u τ q.2) (Icc 0 T) q.1) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hu_deriv : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ u τ r) (derivWithin (fun τ ↦ u τ r) (Icc 0 T) t) (Icc 0 T) t)
    (hrv_deriv : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ s * v t s)
        (derivWithin (fun s ↦ s * v t s) (Icc r₁ r₂) r) (Icc r₁ r₂) r)
    (hcont_eq : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ u τ r) (Icc 0 T) t +
        (1 / r) * derivWithin (fun s ↦ s * v t s) (Icc r₁ r₂) r = 0)
    (hu_nn : ∀ τ ∈ Icc 0 T, ∀ r' ∈ Icc r₁ r₂, 0 ≤ u τ r')
    (hvb_cont : ContinuousOn vb (Icc 0 T))
    (hvb_eq : ∀ τ ∈ Icc 0 T, v τ r₁ = vb τ)
    (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) (hr_med : r ≤ medianRadius r₁ r₂) :
    (∫ τ in charHitTimeLeft r₁ t r..t, (r - t + τ) * (u τ (r - t + τ) - v τ (r - t + τ))) +
      (∫ τ in charHitTimeRight r₂ t r..t, (r + t - τ) * (u τ (r + t - τ) + v τ (r + t - τ))) ≤
    (∫ r' in r₁..r₂, r' * u (charHitTimeRight r₂ t r) r') +
      ∫ τ in charHitTimeRight r₂ t r..charHitTimeLeft r₁ t r, r₁ * vb τ := by
  set t₁ : ℝ := charHitTimeLeft r₁ t r
  set t₂ : ℝ := charHitTimeRight r₂ t r
  have ht₁_mem : t₁ ∈ Icc 0 t := charHitTimeLeft_mem_Icc ht.1 hr_mem.1
  have ht₂_mem : t₂ ∈ Icc 0 t := charHitTimeRight_mem_Icc ht.1 hr_mem.2
  have ht₂₁ : t₂ ≤ t₁ := charHitTimeRight_le_charHitTimeLeft hr_med
  have ht₁_T : Icc t₁ t ⊆ Icc 0 T := fun _ hτ ↦ ⟨ht₁_mem.1.trans hτ.1, hτ.2.trans ht.2⟩
  have ht₂_T : Icc t₂ t ⊆ Icc 0 T := fun _ hτ ↦ ⟨ht₂_mem.1.trans hτ.1, hτ.2.trans ht.2⟩
  have hα_t₁ : ∀ τ ∈ Icc t₁ t, r - t + τ ∈ Icc r₁ r₂ :=
    fun _ hτ ↦ radius_along_left_mem_Icc hr_mem hτ
  have hβ_t₂ : ∀ τ ∈ Icc t₂ t, r + t - τ ∈ Icc r₁ r₂ :=
    fun _ hτ ↦ radius_along_right_mem_Icc hr_mem hτ
  have hftc₁ := cone_apex_triangle_eq hr₁ hu_cont hv_cont hdu_cont hu_deriv hrv_deriv hcont_eq
    ht hr_mem ht₁_T ht₁_mem.2 le_rfl ht₂₁
  have hu_t₂_cont : ContinuousOn (fun r' ↦ r' * u t₂ r') (Icc r₁ r₂) :=
    continuousOn_id.fun_mul (hu_cont.comp ((continuousOn_const (c := t₂)).prodMk continuousOn_id)
      fun r' hr' ↦ ⟨ht₂_T ⟨le_rfl, ht₂_mem.2⟩, hr'⟩)
  have hu_t₂_nn : ∀ r' ∈ Icc r₁ r₂, 0 ≤ r' * u t₂ r' := fun r' hr' ↦
    mul_nonneg (hr₁.le.trans hr'.1) (hu_nn t₂ (ht₂_T ⟨le_rfl, ht₂_mem.2⟩) r' hr')
  rcases eq_or_lt_of_le ht₂₁ with heq | hlt
  · rw [← heq] at hftc₁ ⊢
    rw [intervalIntegral.integral_same, add_zero]
    have hle_sub := intervalIntegral_mono_subinterval hu_t₂_cont hu_t₂_nn
      (hα_t₁ t₂ ⟨heq.symm.le, ht₂_mem.2⟩).1 (by linarith [ht₂_mem.2])
      (hβ_t₂ t₂ ⟨le_rfl, ht₂_mem.2⟩).2
    linarith only [hftc₁, hle_sub]
  · have ht₁_pos : 0 < t₁ := ht₂_mem.1.trans_lt hlt
    have ht₁_eq : r - t + t₁ = r₁ := by
      have hm : t₁ = t - r + r₁ := by
        dsimp only [t₁] at ht₁_pos ⊢
        rw [charHitTimeLeft_apply, max_eq_right_iff]
        by_contra hle; push Not at hle
        rw [charHitTimeLeft_apply, max_eq_left hle.le] at ht₁_pos
        exact lt_irrefl 0 ht₁_pos
      linarith
    have ht₂₁_T : Icc t₂ t₁ ⊆ Icc 0 T := fun _ hτ ↦ ht₂_T ⟨hτ.1, hτ.2.trans ht₁_mem.2⟩
    have hβ_21 : ∀ τ ∈ Icc t₂ t₁, r + t - τ ∈ Icc r₁ r₂ :=
      fun τ hτ ↦ hβ_t₂ τ ⟨hτ.1, hτ.2.trans ht₁_mem.2⟩
    have hgR_cont : ContinuousOn (fun τ ↦ (r + t - τ) * (u τ (r + t - τ) + v τ (r + t - τ)))
        (Icc t₂ t) :=
      continuousOn_weighted_along_right
        (u := fun τ s ↦ u τ s + v τ s) (hu_cont.add hv_cont) ht hr_mem
    have hd_Φ₂ : ∀ τ ∈ Icc t₂ t₁,
        HasDerivWithinAt (fun σ ↦ ∫ r' in r₁..(r + t - σ), r' * u σ r')
          (r₁ * vb τ - (r + t - τ) * (u τ (r + t - τ) + v τ (r + t - τ))) (Icc t₂ t₁) τ :=
      fun τ hτ ↦ by
        have hγ₂ : HasDerivWithinAt (fun σ ↦ r + t - σ) (-1) (Icc t₂ t₁) τ :=
          ((hasDerivWithinAt_const τ (Icc t₂ t₁) (r + t)).sub
            (hasDerivWithinAt_id τ (Icc t₂ t₁))).congr_deriv (by ring)
        exact (hasDerivWithinAt_radial_slice_of_continuity_eq hr₁ hu_cont hdu_cont hu_deriv
          hrv_deriv hcont_eq ht₂₁_T hτ (fun _ _ ↦ ⟨le_rfl, hr.le⟩) hβ_21
          (hasDerivWithinAt_const τ (Icc t₂ t₁) r₁) hγ₂).congr_deriv
          (by rw [hvb_eq τ (ht₂₁_T hτ)]; ring)
    have hbdry_cont : ContinuousOn (fun τ ↦ r₁ * vb τ) (Icc t₂ t₁) :=
      (continuousOn_const (c := r₁)).fun_mul (hvb_cont.mono ht₂₁_T)
    have hftc₂ := integral_eq_sub_of_hasDerivWithinAt_Icc ht₂₁ hd_Φ₂
      (hbdry_cont.sub (hgR_cont.mono (Icc_subset_Icc_right ht₁_mem.2)))
    rw [ht₁_eq] at hftc₁
    rw [intervalIntegral.integral_sub
        (hbdry_cont.intervalIntegrable_of_Icc (μ := volume) ht₂₁)
        ((hgR_cont.mono (Icc_subset_Icc_right ht₁_mem.2)).intervalIntegrable_of_Icc
          (μ := volume) ht₂₁)] at hftc₂
    have hadj_gR := intervalIntegral.integral_add_adjacent_intervals
      ((hgR_cont.mono (Icc_subset_Icc_right ht₁_mem.2)).intervalIntegrable_of_Icc
        (μ := volume) ht₂₁)
      ((hgR_cont.mono (Icc_subset_Icc_left ht₂₁)).intervalIntegrable_of_Icc
        (μ := volume) ht₁_mem.2)
    have hΦ₂_le := intervalIntegral_mono_subinterval hu_t₂_cont hu_t₂_nn le_rfl
      (hβ_t₂ t₂ ⟨le_rfl, ht₂_mem.2⟩).1 (hβ_t₂ t₂ ⟨le_rfl, ht₂_mem.2⟩).2
    linarith only [hftc₁, hftc₂, hadj_gR, hΦ₂_le]

private theorem cone_flux_bound_ge_of_continuity_eq {r₁ r₂ T t r : ℝ}
    {u v : ℝ → ℝ → ℝ} {vb : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hdu_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ u τ q.2) (Icc 0 T) q.1) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hu_deriv : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ u τ r) (derivWithin (fun τ ↦ u τ r) (Icc 0 T) t) (Icc 0 T) t)
    (hrv_deriv : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ s * v t s)
        (derivWithin (fun s ↦ s * v t s) (Icc r₁ r₂) r) (Icc r₁ r₂) r)
    (hcont_eq : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ u τ r) (Icc 0 T) t +
        (1 / r) * derivWithin (fun s ↦ s * v t s) (Icc r₁ r₂) r = 0)
    (hu_nn : ∀ τ ∈ Icc 0 T, ∀ r' ∈ Icc r₁ r₂, 0 ≤ u τ r')
    (hvb_cont : ContinuousOn vb (Icc 0 T))
    (hvb_eq : ∀ τ ∈ Icc 0 T, v τ r₂ = vb τ)
    (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) (hr_med : medianRadius r₁ r₂ ≤ r) :
    (∫ τ in charHitTimeLeft r₁ t r..t, (r - t + τ) * (u τ (r - t + τ) - v τ (r - t + τ))) +
      (∫ τ in charHitTimeRight r₂ t r..t, (r + t - τ) * (u τ (r + t - τ) + v τ (r + t - τ))) ≤
    (∫ r' in r₁..r₂, r' * u (charHitTimeLeft r₁ t r) r') +
      ∫ τ in charHitTimeRight r₂ t r..charHitTimeLeft r₁ t r, r₂ * vb τ := by
  set t₁ : ℝ := charHitTimeLeft r₁ t r
  set t₂ : ℝ := charHitTimeRight r₂ t r
  have ht₁_mem : t₁ ∈ Icc 0 t := charHitTimeLeft_mem_Icc ht.1 hr_mem.1
  have ht₂_mem : t₂ ∈ Icc 0 t := charHitTimeRight_mem_Icc ht.1 hr_mem.2
  have ht₁₂ : t₁ ≤ t₂ := charHitTimeLeft_le_charHitTimeRight hr_med
  have ht₁_T : Icc t₁ t ⊆ Icc 0 T := fun _ hτ ↦ ⟨ht₁_mem.1.trans hτ.1, hτ.2.trans ht.2⟩
  have ht₂_T : Icc t₂ t ⊆ Icc 0 T := fun _ hτ ↦ ⟨ht₂_mem.1.trans hτ.1, hτ.2.trans ht.2⟩
  have hα_t₁ : ∀ τ ∈ Icc t₁ t, r - t + τ ∈ Icc r₁ r₂ :=
    fun _ hτ ↦ radius_along_left_mem_Icc hr_mem hτ
  have hβ_t₂ : ∀ τ ∈ Icc t₂ t, r + t - τ ∈ Icc r₁ r₂ :=
    fun _ hτ ↦ radius_along_right_mem_Icc hr_mem hτ
  have hftc₁ := cone_apex_triangle_eq hr₁ hu_cont hv_cont hdu_cont hu_deriv hrv_deriv hcont_eq
    ht hr_mem ht₂_T ht₂_mem.2 ht₁₂ le_rfl
  have hu_t₁_cont : ContinuousOn (fun r' ↦ r' * u t₁ r') (Icc r₁ r₂) :=
    continuousOn_id.fun_mul (hu_cont.comp ((continuousOn_const (c := t₁)).prodMk continuousOn_id)
      fun r' hr' ↦ ⟨ht₁_T ⟨le_rfl, ht₁_mem.2⟩, hr'⟩)
  have hu_t₁_nn : ∀ r' ∈ Icc r₁ r₂, 0 ≤ r' * u t₁ r' := fun r' hr' ↦
    mul_nonneg (hr₁.le.trans hr'.1) (hu_nn t₁ (ht₁_T ⟨le_rfl, ht₁_mem.2⟩) r' hr')
  rcases eq_or_lt_of_le ht₁₂ with heq | hlt
  · rw [← heq] at hftc₁ ⊢
    rw [intervalIntegral.integral_same, add_zero]
    have hle_sub := intervalIntegral_mono_subinterval hu_t₁_cont hu_t₁_nn
      (hα_t₁ t₁ ⟨le_rfl, ht₁_mem.2⟩).1 (by linarith [ht₁_mem.2])
      (hβ_t₂ t₁ ⟨heq.symm.le, ht₁_mem.2⟩).2
    linarith only [hftc₁, hle_sub]
  · have ht₂_pos : 0 < t₂ := ht₁_mem.1.trans_lt hlt
    have ht₂_eq : r + t - t₂ = r₂ := by
      have hm : t₂ = t - r₂ + r := by
        dsimp only [t₂] at ht₂_pos ⊢
        rw [charHitTimeRight_apply, max_eq_right_iff]
        by_contra hle; push Not at hle
        rw [charHitTimeRight_apply, max_eq_left hle.le] at ht₂_pos
        exact lt_irrefl 0 ht₂_pos
      linarith
    have ht₁₂_T : Icc t₁ t₂ ⊆ Icc 0 T := fun _ hτ ↦ ht₁_T ⟨hτ.1, hτ.2.trans ht₂_mem.2⟩
    have hα_12 : ∀ τ ∈ Icc t₁ t₂, r - t + τ ∈ Icc r₁ r₂ :=
      fun τ hτ ↦ hα_t₁ τ ⟨hτ.1, hτ.2.trans ht₂_mem.2⟩
    have hgL_cont : ContinuousOn (fun τ ↦ (r - t + τ) * (u τ (r - t + τ) - v τ (r - t + τ)))
        (Icc t₁ t) :=
      continuousOn_weighted_along_left
        (u := fun τ s ↦ u τ s - v τ s) (hu_cont.sub hv_cont) ht hr_mem
    have hd_Φ₂ : ∀ τ ∈ Icc t₁ t₂,
        HasDerivWithinAt (fun σ ↦ ∫ r' in (r - t + σ)..r₂, r' * u σ r')
          (-(r₂ * vb τ) - (r - t + τ) * (u τ (r - t + τ) - v τ (r - t + τ))) (Icc t₁ t₂) τ :=
      fun τ hτ ↦
        (hasDerivWithinAt_radial_slice_of_continuity_eq hr₁ hu_cont hdu_cont hu_deriv hrv_deriv
          hcont_eq ht₁₂_T hτ hα_12 (fun _ _ ↦ ⟨hr.le, le_rfl⟩)
          ((hasDerivWithinAt_id τ (Icc t₁ t₂)).const_add (r - t))
          (hasDerivWithinAt_const τ (Icc t₁ t₂) r₂)).congr_deriv
          (by rw [hvb_eq τ (ht₁₂_T hτ)]; ring)
    have hbdry_neg_cont : ContinuousOn (fun τ ↦ -(r₂ * vb τ)) (Icc t₁ t₂) :=
      ((continuousOn_const (c := r₂)).fun_mul (hvb_cont.mono ht₁₂_T)).neg
    have hftc₂ := integral_eq_sub_of_hasDerivWithinAt_Icc ht₁₂ hd_Φ₂
      (hbdry_neg_cont.sub (hgL_cont.mono (Icc_subset_Icc_right ht₂_mem.2)))
    rw [ht₂_eq] at hftc₁
    rw [intervalIntegral.integral_sub
        (hbdry_neg_cont.intervalIntegrable_of_Icc (μ := volume) ht₁₂)
        ((hgL_cont.mono (Icc_subset_Icc_right ht₂_mem.2)).intervalIntegrable_of_Icc
          (μ := volume) ht₁₂),
      intervalIntegral.integral_neg,
      intervalIntegral.integral_symm t₂ t₁] at hftc₂
    have hadj_gL := intervalIntegral.integral_add_adjacent_intervals
      ((hgL_cont.mono (Icc_subset_Icc_right ht₂_mem.2)).intervalIntegrable_of_Icc
        (μ := volume) ht₁₂)
      ((hgL_cont.mono (Icc_subset_Icc_left ht₁₂)).intervalIntegrable_of_Icc
        (μ := volume) ht₂_mem.2)
    have hΦ₂_le := intervalIntegral_mono_subinterval hu_t₁_cont hu_t₁_nn
      (hα_t₁ t₁ ⟨le_rfl, ht₁_mem.2⟩).1 (hα_t₁ t₁ ⟨le_rfl, ht₁_mem.2⟩).2 le_rfl
    linarith only [hftc₁, hftc₂, hadj_gL, hΦ₂_le]

/-- Truncated characteristic cone bound on integrated $|j_\theta|$ when $r \le r_m$: bounded by
the spatial energy at $t_2(t, r)$ plus the inner-boundary Poynting flux over
$[t_2(t, r), t_1(t, r)]$. -/
theorem angularCurrent_cone_bound_le {r₁ r₂ T : ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry_f : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, r ≤ medianRadius r₁ r₂ →
      (∫ τ in charHitTimeLeft r₁ t r..t,
          (r - t + τ) * |angularCurrent f τ (r - t + τ)|) +
        (∫ τ in charHitTimeRight r₂ t r..t,
          (r + t - τ) * |angularCurrent f τ (r + t - τ)|) ≤
      (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B (charHitTimeRight r₂ t r) r') +
        ∫ τ in charHitTimeRight r₂ t r..charHitTimeLeft r₁ t r, r₁ * (Eb τ r₁ * B τ r₁) := by
  have hcont_eq := localEnergy_continuity_eq hr₁ hr hT hvlasov hmaxwell hsupp
  have hjθ_cont := continuousOn_angularCurrent_of_maxwell hr hT hmaxwell
  have hvl := hvlasov; rw [isVlasovSolutionOn_def] at hvl; obtain ⟨hf_c1, _⟩ := hvl
  obtain ⟨Rp, hRp, hRp_supp⟩ := hsupp
  obtain ⟨he_cont, hm_cont, hde_cont, he_deriv, hrm_deriv⟩ :=
    poynting_regularity_pack hr hT hf_c1 hmaxwell hRp hRp_supp
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, _⟩ := hmw
  have hvb_cont := continuousOn_boundary_product hEθ_c1 hB_c1 ⟨le_rfl, hr.le⟩
    fun τ hτ ↦ (hbdry_Eθ τ hτ).1
  have hvb_eq : ∀ τ ∈ Icc 0 T, localPoyntingFlux f Eθ B τ r₁ = Eb τ r₁ * B τ r₁ := fun τ hτ ↦ by
    rw [localPoyntingFlux_apply, (hbdry_Eθ τ hτ).1]; simp [(hbdry_f τ hτ · |>.1)]
  intro t ht r hr_mem hr_med
  exact (cone_weighted_integral_mono hr₁ hjθ_cont he_cont hm_cont
    (fun τ hτ s hs ↦ abs_angularCurrent_le_energy_pm
      (contDiff_momentum_slice hf_c1 hτ hs).continuous (hnonneg τ hτ s hs) hRp
      (hRp_supp τ hτ s hs)) ht hr_mem).trans
    (cone_flux_bound_le_of_continuity_eq hr₁ hr he_cont hm_cont hde_cont he_deriv hrm_deriv
      hcont_eq (fun τ hτ r' hr' ↦ localEnergyDensity_nonneg (hnonneg τ hτ r' hr'))
      hvb_cont hvb_eq ht hr_mem hr_med)

/-- Truncated characteristic cone bound on integrated $|j_\theta|$ when $r < r_m$. -/
theorem angularCurrent_cone_bound_lt {r₁ r₂ T : ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry_f : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, r < medianRadius r₁ r₂ →
      (∫ τ in charHitTimeLeft r₁ t r..t,
          (r - t + τ) * |angularCurrent f τ (r - t + τ)|) +
        (∫ τ in charHitTimeRight r₂ t r..t,
          (r + t - τ) * |angularCurrent f τ (r + t - τ)|) ≤
      (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B (charHitTimeRight r₂ t r) r') +
        ∫ τ in charHitTimeRight r₂ t r..charHitTimeLeft r₁ t r, r₁ * (Eb τ r₁ * B τ r₁) :=
  fun t ht r hr_mem hlt ↦ angularCurrent_cone_bound_le hr₁ hr hT hvlasov hmaxwell hnonneg hsupp
    hbdry_f hbdry_Eθ t ht r hr_mem hlt.le

/-- Truncated characteristic cone bound on integrated $|j_\theta|$ when $r \ge r_m$: bounded by
the spatial energy at $t_1(t, r)$ plus the oriented outer-boundary Poynting flux over
$[t_2(t, r), t_1(t, r)]$. -/
theorem angularCurrent_cone_bound_ge {r₁ r₂ T : ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry_f : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, medianRadius r₁ r₂ ≤ r →
      (∫ τ in charHitTimeLeft r₁ t r..t,
          (r - t + τ) * |angularCurrent f τ (r - t + τ)|) +
        (∫ τ in charHitTimeRight r₂ t r..t,
          (r + t - τ) * |angularCurrent f τ (r + t - τ)|) ≤
      (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B (charHitTimeLeft r₁ t r) r') +
        ∫ τ in charHitTimeRight r₂ t r..charHitTimeLeft r₁ t r, r₂ * (Eb τ r₂ * B τ r₂) := by
  have hcont_eq := localEnergy_continuity_eq hr₁ hr hT hvlasov hmaxwell hsupp
  have hjθ_cont := continuousOn_angularCurrent_of_maxwell hr hT hmaxwell
  have hvl := hvlasov; rw [isVlasovSolutionOn_def] at hvl; obtain ⟨hf_c1, _⟩ := hvl
  obtain ⟨Rp, hRp, hRp_supp⟩ := hsupp
  obtain ⟨he_cont, hm_cont, hde_cont, he_deriv, hrm_deriv⟩ :=
    poynting_regularity_pack hr hT hf_c1 hmaxwell hRp hRp_supp
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, _⟩ := hmw
  have hvb_cont := continuousOn_boundary_product hEθ_c1 hB_c1 ⟨hr.le, le_rfl⟩
    fun τ hτ ↦ (hbdry_Eθ τ hτ).2
  have hvb_eq : ∀ τ ∈ Icc 0 T, localPoyntingFlux f Eθ B τ r₂ = Eb τ r₂ * B τ r₂ := fun τ hτ ↦ by
    rw [localPoyntingFlux_apply, (hbdry_Eθ τ hτ).2]; simp [(hbdry_f τ hτ · |>.2)]
  intro t ht r hr_mem hr_med
  exact (cone_weighted_integral_mono hr₁ hjθ_cont he_cont hm_cont
    (fun τ hτ s hs ↦ abs_angularCurrent_le_energy_pm
      (contDiff_momentum_slice hf_c1 hτ hs).continuous (hnonneg τ hτ s hs) hRp
      (hRp_supp τ hτ s hs)) ht hr_mem).trans
    (cone_flux_bound_ge_of_continuity_eq hr₁ hr he_cont hm_cont hde_cont he_deriv hrm_deriv
      hcont_eq (fun τ hτ r' hr' ↦ localEnergyDensity_nonneg (hnonneg τ hτ r' hr'))
      hvb_cont hvb_eq ht hr_mem hr_med)

/-- Radial energy dissipation identity
$\int_{r_1}^{r_2} r' e(t, r')\,dr' = \int_{r_1}^{r_2} r' e(0, r')\,dr' -
\int_0^t \left(r_2 E_\theta^b(\tau, r_2) B(\tau, r_2) -
r_1 E_\theta^b(\tau, r_1) B(\tau, r_1)\right)\,d\tau$. -/
theorem radial_energy_identity {r₁ r₂ T : ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry_f : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂) :
    ∀ t ∈ Icc 0 T,
      ∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B t r' =
        (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r') -
          ∫ τ in (0 : ℝ)..t, (r₂ * Eb τ r₂ * B τ r₂ - r₁ * Eb τ r₁ * B τ r₁) := by
  have hcont_eq := localEnergy_continuity_eq hr₁ hr hT hvlasov hmaxwell hsupp
  have hvl := hvlasov; rw [isVlasovSolutionOn_def] at hvl; obtain ⟨hf_c1, _⟩ := hvl
  obtain ⟨Rp, hRp, hRp_supp⟩ := hsupp
  obtain ⟨he_cont, _, hde_cont, he_deriv, hrm_deriv⟩ :=
    poynting_regularity_pack hr hT hf_c1 hmaxwell hRp hRp_supp
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, _⟩ := hmw
  have hd_E : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun σ ↦ ∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B σ r')
        (-(r₂ * Eb τ r₂ * B τ r₂ - r₁ * Eb τ r₁ * B τ r₁)) (Icc 0 T) τ := fun τ hτ ↦ by
    have hm1 : localPoyntingFlux f Eθ B τ r₁ = Eb τ r₁ * B τ r₁ := by
      rw [localPoyntingFlux_apply, (hbdry_Eθ τ hτ).1]; simp [(hbdry_f τ hτ · |>.1)]
    have hm2 : localPoyntingFlux f Eθ B τ r₂ = Eb τ r₂ * B τ r₂ := by
      rw [localPoyntingFlux_apply, (hbdry_Eθ τ hτ).2]; simp [(hbdry_f τ hτ · |>.2)]
    exact (hasDerivWithinAt_radial_slice_of_continuity_eq hr₁ he_cont hde_cont he_deriv hrm_deriv
      hcont_eq Subset.rfl hτ (fun _ _ ↦ ⟨le_rfl, hr.le⟩) (fun _ _ ↦ ⟨hr.le, le_rfl⟩)
      (hasDerivWithinAt_const τ (Icc 0 T) r₁)
      (hasDerivWithinAt_const τ (Icc 0 T) r₂)).congr_deriv (by rw [hm1, hm2]; ring)
  have hc1 := (continuousOn_const (c := r₁)).fun_mul
    (continuousOn_boundary_product hEθ_c1 hB_c1 ⟨le_rfl, hr.le⟩ fun τ hτ ↦ (hbdry_Eθ τ hτ).1)
  have hc2 := (continuousOn_const (c := r₂)).fun_mul
    (continuousOn_boundary_product hEθ_c1 hB_c1 ⟨hr.le, le_rfl⟩ fun τ hτ ↦ (hbdry_Eθ τ hτ).2)
  have hflux_cont : ContinuousOn (fun τ ↦ r₂ * Eb τ r₂ * B τ r₂ - r₁ * Eb τ r₁ * B τ r₁)
      (Icc 0 T) :=
    (hc2.sub hc1).congr fun τ _ ↦ by dsimp only [Pi.sub_apply]; ring
  intro t ht
  have hftc := integral_eq_sub_of_hasDerivWithinAt_of_mem_Icc hd_E hflux_cont.neg
    ⟨le_rfl, hT.le⟩ ht
  rw [intervalIntegral.integral_neg] at hftc
  linarith only [hftc]

end Papers.arxiv_2111_04583

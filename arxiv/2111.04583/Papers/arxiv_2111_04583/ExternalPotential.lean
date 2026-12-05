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

public import Papers.arxiv_2111_04583.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Prototype and Truncated External Magnetic Potentials on the Annulus

This module formalizes Section 1.4 of Jang, Strain, and Wong (`arXiv:2111.04583`), establishing
compactness and strict boundary separation of sublevel sets $S_L$ and $U_{\delta_0}(t)$, the
moving-bar upper bound for $L_{\mathrm{bar}}(t)$, finiteness of $\psi_{\mathrm{ext}}$ on compact
time intervals, the explicit cosecant prototype potentials $\psi_{\mathrm{base}}$ and
$\psi_{\mathrm{base},\delta}$, and existence of smooth $C^2$ truncated external potentials
$\psi_{\mathrm{ext}}$ for every prototype satisfying `IsBasePotential`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».isCompact_potentialSublevel`,
  `Papers.«arxiv-2111.04583».potentialSublevel_ssubset_annulus`,
  `Papers.«arxiv-2111.04583».infDist_potentialSublevel_gt`:
  compactness, proper inclusion in $\Omega$, and strict boundary margin $> \delta$ of $S_L$.
- `Papers.«arxiv-2111.04583».movingBar_le`,
  `Papers.«arxiv-2111.04583».exists_bound_of_isExternalPotential`:
  upper bound on $L_{\mathrm{bar}}(t)$ and finiteness of $\psi_{\mathrm{ext}}$ on
  $[0, T] \times [r_1, r_2]$.
- `Papers.«arxiv-2111.04583».cscBasePotential`,
  `Papers.«arxiv-2111.04583».shiftedCscBasePotential`,
  `Papers.«arxiv-2111.04583».cscExplicitBar_eq`,
  `Papers.«arxiv-2111.04583».isBasePotential_shiftedCscBasePotential`:
  explicit cosecant prototype potentials and inversion identity.
- `Papers.«arxiv-2111.04583».exists_smooth_externalPotential`:
  existence of a $C^2([0, \infty) \times [r_1, r_2])$ truncated external magnetic potential
  satisfying `IsExternalPotential` for any `IsBasePotential`.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- `\label{UL}`, `\label{remark1.4}`, `\label{psibasedef}`:
  `isCompact_potentialSublevel`, `potentialSublevel_ssubset_annulus`,
  `infDist_potentialSublevel_gt`, `cscBasePotential`, `shiftedCscBasePotential`,
  `isBasePotential_shiftedCscBasePotential`.
- `\label{extmagassumption}`, `\label{finitepsiext}`, `\label{psiext remark}`,
  `\label{remark.explicit}`, `\label{rem:ConfinementDistance}`:
  `movingBar_le`, `exists_bound_of_isExternalPotential`, `cscExplicitBar_eq`,
  `exists_smooth_externalPotential`.

## Formalization notes

- In Remark 1.9 (`mainNoColors.tex:611`), inverting
  $\csc(\frac{\pi}{r_2 - r_1}(r - r_1)) - 1 = C_t - 1$ for $C_t \ge 1$ evaluates at
  $r_1 + \frac{r_2 - r_1}{\pi} \arcsin(C_t^{-1})$ rather than $\arcsin(C_t)$ (`cscExplicitBar_eq`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ContDiff

/-! ### 1. Compactness and boundary separation of potential sublevel sets -/

/-- Uniform radial collar margin away from $r_1 + \delta$ and $r_2 - \delta$ on any sublevel set
$|\psi_{\mathrm{base}}(r)| \le L$. -/
theorem exists_radial_margin_of_isBasePotential {r₁ r₂ δ : ℝ}
    (hδ_lt : δ < (r₂ - r₁) / 2) {ψbase : ℝ → ℝ} (hψ : IsBasePotential r₁ r₂ δ ψbase) (L : ℝ) :
    ∃ η > 0, r₁ + δ + η < r₂ - δ - η ∧
      ∀ r ∈ Ioo (r₁ + δ) (r₂ - δ), |ψbase r| ≤ L → r ∈ Icc (r₁ + δ + η) (r₂ - δ - η) := by
  obtain ⟨_, hleft, hright⟩ := hψ
  have h1 : ∀ᶠ r in 𝓝[>] (r₁ + δ), L < |ψbase r| := hleft.eventually (eventually_gt_atTop L)
  have h2 : ∀ᶠ r in 𝓝[<] (r₂ - δ), L < |ψbase r| := hright.eventually (eventually_gt_atTop L)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1 h2
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := h1
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := h2
  let η : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) ((r₂ - r₁ - 2 * δ) / 4)
  have hgap : 0 < r₂ - r₁ - 2 * δ := by linarith
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hε₁_pos) (half_pos hε₂_pos)) (by positivity)
  refine ⟨η, hη_pos, by linarith [min_le_right (min (ε₁ / 2) (ε₂ / 2)) ((r₂ - r₁ - 2 * δ) / 4)],
    fun r hr hle ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    have hd : dist r (r₁ + δ) < ε₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
      have hle1 : η ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    exact not_lt_of_ge hle (hε₁ hd hr.1)
  · by_contra hgt
    push Not at hgt
    have hd : dist r (r₂ - δ) < ε₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
      have hle2 : η ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    exact not_lt_of_ge hle (hε₂ hd hr.2)

/-- Every sublevel set $S_L$ of a prototype potential satisfying `IsBasePotential` is compact in
$\mathbb{R}^2$. -/
theorem isCompact_potentialSublevel {r₁ r₂ δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ < (r₂ - r₁) / 2)
    {ψbase : ℝ → ℝ} (hψ : IsBasePotential r₁ r₂ δ ψbase) (L : ℝ) :
    IsCompact (potentialSublevel r₁ r₂ δ ψbase L) := by
  obtain ⟨η, _, _, hmargin⟩ := exists_radial_margin_of_isBasePotential hδ_lt hψ L
  let K : Set Vec2 := {x : Vec2 | ‖x‖ ∈ Icc (r₁ + δ + η) (r₂ - δ - η)}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hK_bdd : Bornology.IsBounded K :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨max (r₂ - δ - η) 0, fun _ hx ↦ by
      simp only [mem_closedBall, dist_zero_right]
      exact hx.2.trans (le_max_left _ _)⟩
  have hK_sub : K ⊆ {x : Vec2 | ‖x‖ ∈ Ioo (r₁ + δ) (r₂ - δ)} :=
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have heq : potentialSublevel r₁ r₂ δ ψbase L = {x ∈ K | |ψbase ‖x‖| ≤ L} := by
    ext x
    simp only [mem_potentialSublevel_iff, mem_annulus_iff, mem_Ioo, Set.mem_ofPred_eq, K, mem_Icc]
    constructor
    · rintro ⟨_, hr, hL⟩
      exact ⟨hmargin ‖x‖ hr hL, hL⟩
    · rintro ⟨hxK, hL⟩
      exact ⟨⟨by linarith [hxK.1], by linarith [hxK.2]⟩,
        ⟨by linarith [hxK.1], by linarith [hxK.2]⟩, hL⟩
  rw [heq]
  have hcont : ContinuousOn (fun x : Vec2 ↦ |ψbase ‖x‖|) K :=
    (hψ.1.continuousOn.abs).comp continuous_norm.continuousOn hK_sub
  refine (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).of_isClosed_subset ?_
    fun _ hx ↦ hx.1
  exact hcont.preimage_isClosed_of_isClosed hK_closed isClosed_Iic

/-- Every sublevel set $S_L$ is a proper subset of the open annulus $\Omega$. -/
theorem potentialSublevel_ssubset_annulus {r₁ r₂ δ : ℝ} (hr₁ : 0 < r₁) (hδ : 0 < δ)
    (hδ_lt : δ < (r₂ - r₁) / 2) (ψbase : ℝ → ℝ) (L : ℝ) :
    potentialSublevel r₁ r₂ δ ψbase L ⊂ annulus r₁ r₂ := by
  refine ⟨fun _ hx ↦ hx.1, fun hsub ↦ ?_⟩
  let x : Vec2 := (r₁ + δ / 2) • radialUnit 0
  have hx_norm : ‖x‖ = r₁ + δ / 2 := by
    rw [norm_smul, norm_radialUnit, mul_one, Real.norm_of_nonneg (by positivity)]
  have hx_ann : x ∈ annulus r₁ r₂ := by
    rw [mem_annulus_iff, hx_norm]; constructor <;> linarith
  have hx_sub := hsub hx_ann
  rw [mem_potentialSublevel_iff, hx_norm] at hx_sub
  linarith [hx_sub.2.1.1]

/-- Every point of $S_L$ lies at distance at least $\delta + \eta > \delta > 0$ from
$\partial\Omega$. -/
theorem infDist_potentialSublevel_gt {r₁ r₂ δ : ℝ} (hr₁ : 0 < r₁) (hδ : 0 < δ)
    (hδ_lt : δ < (r₂ - r₁) / 2) {ψbase : ℝ → ℝ} (hψ : IsBasePotential r₁ r₂ δ ψbase) (L : ℝ) :
    ∃ η > 0, ∀ x ∈ potentialSublevel r₁ r₂ δ ψbase L,
      δ + η ≤ Metric.infDist x (frontier (annulus r₁ r₂)) := by
  have hr : r₁ < r₂ := by linarith
  obtain ⟨η, hη_pos, _, hmargin⟩ := exists_radial_margin_of_isBasePotential hδ_lt hψ L
  refine ⟨η, hη_pos, fun x hx ↦ ?_⟩
  have hIcc := hmargin ‖x‖ hx.2.1 hx.2.2
  rw [infDist_frontier_annulus hr₁ hr hx.1, le_min_iff]
  exact ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩

/-- Upper bound $L_{\mathrm{bar}}(t) \le \frac{r_2}{r_1}
\sup_{r \in [r_1 + \delta_0, r_2 - \delta_0]} |\psi_{\mathrm{base}}(r)| + \frac{K}{r_1} e^{C t}$
when $\delta_0 \in (\delta, (r_2 - r_1)/2)$, $C > 0$, $\tilde{C} \ge 0$, and $M_0 \ge 0$. -/
theorem movingBar_le {r₁ r₂ δ δ₀ M₀ : ℝ} (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hδ₀_lt : δ₀ < (r₂ - r₁) / 2) {ψbase : ℝ → ℝ} (hψ : IsBasePotential r₁ r₂ δ ψbase)
    {C Ctilde t : ℝ} (hC : 0 < C) (hCt : 0 ≤ Ctilde) (hM₀ : 0 ≤ M₀) :
    movingBar r₁ r₂ δ δ₀ M₀ ψbase C Ctilde t ≤
      confinementThreshold r₁ r₂ δ₀ M₀ ψbase C Ctilde t := by
  have hr₂ : 0 < r₂ := by linarith
  have hI₀_sub : Icc (r₁ + δ₀) (r₂ - δ₀) ⊆ Ioo (r₁ + δ) (r₂ - δ) :=
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrm : medianRadius r₁ r₂ = (r₁ + r₂) / 2 := rfl
  have hK_nn : 0 ≤ confinementConstK r₁ r₂ M₀ C Ctilde := by
    rw [confinementConstK_apply, hrm]
    have h1 : 0 ≤ r₂ - r₁ := by linarith
    have h2 : 0 ≤ 2 * r₂ - r₁ := by linarith
    positivity
  let xm : Vec2 := medianRadius r₁ r₂ • radialUnit 0
  have hxm_norm : ‖xm‖ = medianRadius r₁ r₂ := by
    rw [norm_smul, norm_radialUnit, mul_one, Real.norm_of_nonneg (by rw [hrm]; linarith)]
  have hxm_I₀ : ‖xm‖ ∈ Icc (r₁ + δ₀) (r₂ - δ₀) := by
    rw [hxm_norm, hrm]; constructor <;> linarith
  have hxm_mem : xm ∈ confinementRegion r₁ r₂ δ δ₀ M₀ ψbase C Ctilde t := by
    refine ⟨?_, hI₀_sub hxm_I₀, ?_⟩
    · rw [mem_annulus_iff, hxm_norm, hrm]; constructor <;> linarith
    · have hle_sup : |ψbase ‖xm‖| ≤ supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) :=
        le_supNormIcc_of_continuousOn (hψ.1.continuousOn.mono hI₀_sub) hxm_I₀
      have hsup_nn : 0 ≤ supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) := (abs_nonneg _).trans hle_sup
      have hone : 1 ≤ r₂ / r₁ := (one_le_div hr₁).mpr (by linarith)
      rw [confinementThreshold_apply]
      calc |ψbase ‖xm‖| ≤ 1 * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) := by linarith
        _ ≤ (r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) :=
            mul_le_mul_of_nonneg_right hone hsup_nn
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  exact csSup_le ⟨|ψbase ‖xm‖|, xm, hxm_mem, rfl⟩ fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hx.2.2

/-- Finiteness of $\psi_{\mathrm{ext}}$ on every compact time-space cylinder
$[0, T] \times [r_1, r_2]$. -/
theorem exists_bound_of_isExternalPotential {r₁ r₂ δ δ₀ M₀ lam : ℝ} {f₀ : ℝ → Vec2 → ℝ}
    {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ} {ψext : ℝ → ℝ → ℝ}
    (hψ : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext) (T : ℝ) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |ψext t r| ≤ M := by
  have hsub : Icc 0 T ×ˢ Icc r₁ r₂ ⊆ Ici 0 ×ˢ Icc r₁ r₂ :=
    fun _ hq ↦ ⟨hq.1.1, hq.2⟩
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ |ψext q.1 q.2|) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (hψ.2.1.continuousOn.mono hsub).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t ht r hr ↦ ?_⟩
  have h1 := hM (t, r) ⟨ht, hr⟩
  simp only [Real.norm_eq_abs, abs_abs] at h1
  exact h1.trans (le_max_left _ _)

/-! ### 2. Explicit cosecant base potential and smooth truncated external potential -/

/-- Explicit prototype magnetic potential $\psi_{\mathrm{base}}(r) =
\csc\left(\frac{\pi}{r_2 - r_1}(r - r_1)\right) - 1$ on $(r_1, r_2)$. -/
def cscBasePotential (r₁ r₂ r : ℝ) : ℝ :=
  (Real.sin (Real.pi / (r₂ - r₁) * (r - r₁)))⁻¹ - 1

theorem cscBasePotential_apply (r₁ r₂ r : ℝ) :
    cscBasePotential r₁ r₂ r = (Real.sin (Real.pi / (r₂ - r₁) * (r - r₁)))⁻¹ - 1 := rfl

/-- Shifted cosecant prototype potential $\psi_{\mathrm{base},\delta}(r) =
\csc\left(\frac{\pi}{r_2 - r_1 - 2\delta}(r - r_1 - \delta)\right) - 1$ blowing up at
$r = r_1 + \delta$ and $r = r_2 - \delta$. -/
def shiftedCscBasePotential (r₁ r₂ δ r : ℝ) : ℝ :=
  (Real.sin (Real.pi / (r₂ - r₁ - 2 * δ) * (r - r₁ - δ)))⁻¹ - 1

theorem shiftedCscBasePotential_apply (r₁ r₂ δ r : ℝ) :
    shiftedCscBasePotential r₁ r₂ δ r =
      (Real.sin (Real.pi / (r₂ - r₁ - 2 * δ) * (r - r₁ - δ)))⁻¹ - 1 := rfl

/-- Evaluation identity
$\psi_{\mathrm{base}}\left(r_1 + \frac{r_2 - r_1}{\pi} \arcsin(C_t^{-1})\right) = C_t - 1$ for
$C_t \ge 1$. -/
theorem cscExplicitBar_eq {r₁ r₂ Ct : ℝ} (hr : r₁ < r₂) (hCt : 1 ≤ Ct) :
    cscBasePotential r₁ r₂ (r₁ + ((r₂ - r₁) / Real.pi) * Real.arcsin Ct⁻¹) = Ct - 1 := by
  have hL : r₂ - r₁ ≠ 0 := (sub_pos.mpr hr).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hCt_pos : 0 < Ct := zero_lt_one.trans_le hCt
  have harg : Real.pi / (r₂ - r₁) * (r₁ + ((r₂ - r₁) / Real.pi) * Real.arcsin Ct⁻¹ - r₁) =
      Real.arcsin Ct⁻¹ := by
    field_simp [hL, hpi]
    ring
  rw [cscBasePotential, harg, Real.sin_arcsin (by linarith [inv_nonneg.mpr hCt_pos.le])
    (inv_le_one_of_one_le₀ hCt), inv_inv]

/-- Smooth $C^2$ symmetric clamping function equal to $z$ on $[-L, L]$, $L + 1$ on
$[L + 1, \infty)$, and $-(L + 1)$ on $(-\infty, -(L + 1)]$. -/
private def smoothSymClamp (L z : ℝ) : ℝ :=
  Real.smoothTransition (L + 1 - z) *
      (Real.smoothTransition (z + L + 1) * z +
        (1 - Real.smoothTransition (z + L + 1)) * (-(L + 1))) +
    (1 - Real.smoothTransition (L + 1 - z)) * (L + 1)

private lemma contDiff_smoothSymClamp :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ smoothSymClamp q.1 q.2) := by
  unfold smoothSymClamp
  have h1 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.1 + 1 - q.2) :=
    (contDiff_fst.add contDiff_const).sub contDiff_snd
  have h2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.2 + q.1 + 1) :=
    (contDiff_snd.add contDiff_fst).add contDiff_const
  have hs1 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Real.smoothTransition (q.1 + 1 - q.2)) :=
    (Real.smoothTransition.contDiff (n := 2)).comp h1
  have hs2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Real.smoothTransition (q.2 + q.1 + 1)) :=
    (Real.smoothTransition.contDiff (n := 2)).comp h2
  exact (hs1.mul ((hs2.mul contDiff_snd).add
    ((contDiff_const.sub hs2).mul (contDiff_fst.add contDiff_const).neg))).add
    ((contDiff_const.sub hs1).mul (contDiff_fst.add contDiff_const))

private lemma smoothSymClamp_of_abs_le {L z : ℝ} (h : |z| ≤ L) :
    smoothSymClamp L z = z := by
  rw [abs_le] at h
  unfold smoothSymClamp
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private lemma smoothSymClamp_of_ge {L z : ℝ} (h : L + 1 ≤ z) :
    smoothSymClamp L z = L + 1 := by
  unfold smoothSymClamp
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private lemma smoothSymClamp_of_le {L z : ℝ} (hL : 0 ≤ L) (h : z ≤ -(L + 1)) :
    smoothSymClamp L z = -(L + 1) := by
  unfold smoothSymClamp
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The shifted cosecant prototype potential satisfies `IsBasePotential r₁ r₂ δ` for every
$0 < \delta < (r_2 - r_1) / 2$. -/
theorem isBasePotential_shiftedCscBasePotential {r₁ r₂ δ : ℝ} (hδ_lt : δ < (r₂ - r₁) / 2) :
    IsBasePotential r₁ r₂ δ (shiftedCscBasePotential r₁ r₂ δ) := by
  set w : ℝ := r₂ - r₁ - 2 * δ
  have hw : 0 < w := by dsimp [w]; linarith
  let θ : ℝ → ℝ := fun r ↦ Real.pi / w * (r - r₁ - δ)
  have hθ_smooth : ContDiff ℝ 2 θ :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).sub contDiff_const)
  have hsin_pos : ∀ r ∈ Ioo (r₁ + δ) (r₂ - δ), 0 < Real.sin (θ r) := fun r hr ↦ by
    apply Real.sin_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · have hsub : 0 < r - r₁ - δ := by linarith [hr.1]
      dsimp [θ]; positivity
    · have hlt : r - r₁ - δ < w := by dsimp [w]; linarith [hr.2]
      calc Real.pi / w * (r - r₁ - δ) < Real.pi / w * w := by gcongr
        _ = Real.pi := div_mul_cancel₀ _ hw.ne'
  refine ⟨?_, ?_, ?_⟩
  · refine ((ContDiffOn.inv (Real.contDiff_sin.comp hθ_smooth).contDiffOn ?_).sub
      contDiffOn_const)
    exact fun r hr ↦ (hsin_pos r hr).ne'
  · have hθ_lim : Tendsto θ (𝓝[>] (r₁ + δ)) (𝓝 0) := by
      have hc : Tendsto θ (𝓝 (r₁ + δ)) (𝓝 (θ (r₁ + δ))) := hθ_smooth.continuous.continuousAt
      have h0 : θ (r₁ + δ) = 0 := by dsimp [θ]; ring
      exact (h0 ▸ hc).mono_left nhdsWithin_le_nhds
    have hsin_nhds : Tendsto (fun r ↦ Real.sin (θ r)) (𝓝[>] (r₁ + δ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Real.continuous_sin.tendsto 0).comp hθ_lim |>.trans (by simp), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show r₁ + δ < r₂ - δ by linarith)] with r hr
      exact hsin_pos r hr
    have hinv_top : Tendsto (fun r ↦ (Real.sin (θ r))⁻¹) (𝓝[>] (r₁ + δ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsin_nhds
    have hsub_top : Tendsto (fun r ↦ (Real.sin (θ r))⁻¹ - 1) (𝓝[>] (r₁ + δ)) atTop :=
      Filter.Tendsto.atTop_add hinv_top tendsto_const_nhds
    exact tendsto_abs_atTop_atTop.comp hsub_top
  · have hθ_lim : Tendsto θ (𝓝[<] (r₂ - δ)) (𝓝 Real.pi) := by
      have hc : Tendsto θ (𝓝 (r₂ - δ)) (𝓝 (θ (r₂ - δ))) := hθ_smooth.continuous.continuousAt
      have hpi : θ (r₂ - δ) = Real.pi := by
        dsimp [θ, w]
        have heq : r₂ - δ - r₁ - δ = r₂ - r₁ - 2 * δ := by ring
        rw [heq, div_mul_cancel₀ _ hw.ne']
      exact (hpi ▸ hc).mono_left nhdsWithin_le_nhds
    have hsin_nhds : Tendsto (fun r ↦ Real.sin (θ r)) (𝓝[<] (r₂ - δ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Real.continuous_sin.tendsto Real.pi).comp hθ_lim |>.trans (by simp), ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (show r₁ + δ < r₂ - δ by linarith)] with r hr
      exact hsin_pos r hr
    have hinv_top : Tendsto (fun r ↦ (Real.sin (θ r))⁻¹) (𝓝[<] (r₂ - δ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsin_nhds
    have hsub_top : Tendsto (fun r ↦ (Real.sin (θ r))⁻¹ - 1) (𝓝[<] (r₂ - δ)) atTop :=
      Filter.Tendsto.atTop_add hinv_top tendsto_const_nhds
    exact tendsto_abs_atTop_atTop.comp hsub_top

private lemma tendsto_atTop_or_atBot_of_abs_tendsto_atTop {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b))
    (hlim : Tendsto (fun r ↦ |f r|) (𝓝[>] a) atTop) :
    Tendsto f (𝓝[>] a) atTop ∨ Tendsto f (𝓝[>] a) atBot := by
  have hev : ∀ᶠ r in 𝓝[>] a, 0 < |f r| := hlim.eventually (eventually_gt_atTop 0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let c : ℝ := a + min (ε / 2) ((b - a) / 2)
  have hac : a < c := by
    dsimp [c]; linarith [lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hab))]
  have hcb : c < b := by dsimp [c]; linarith [min_le_right (ε / 2) ((b - a) / 2)]
  have hne0 : ∀ r ∈ Ioc a c, f r ≠ 0 := fun r hr ↦ by
    have hd : dist r a < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
      have : c - a ≤ ε / 2 := by dsimp [c]; linarith [min_le_left (ε / 2) ((b - a) / 2)]
      linarith [hr.2]
    exact abs_pos.mp (hε hd hr.1)
  rcases lt_or_gt_of_ne (hne0 c ⟨hac, le_rfl⟩) with hfc | hfc
  · right
    have hneg : ∀ r ∈ Ioc a c, f r < 0 := fun r hr ↦ by
      by_contra hge
      push Not at hge
      have hgt : 0 < f r := lt_of_le_of_ne hge (hne0 r hr).symm
      have hivt := intermediate_value_Icc' hr.2 (hcont.mono fun x hx ↦
        ⟨hr.1.trans_le hx.1, hx.2.trans_lt hcb⟩)
      obtain ⟨z, hz, hfz⟩ := hivt ⟨hfc.le, hgt.le⟩
      exact hne0 z ⟨hr.1.trans_le hz.1, hz.2⟩ hfz
    rw [Filter.tendsto_atBot]
    intro B
    filter_upwards [Ioc_mem_nhdsGT hac, hlim.eventually (eventually_ge_atTop (-B))] with r hr hB
    rw [abs_of_neg (hneg r hr)] at hB
    linarith
  · left
    have hpos : ∀ r ∈ Ioc a c, 0 < f r := fun r hr ↦ by
      by_contra hle
      push Not at hle
      have hlt : f r < 0 := lt_of_le_of_ne hle (hne0 r hr)
      have hivt := intermediate_value_Icc hr.2 (hcont.mono fun x hx ↦
        ⟨hr.1.trans_le hx.1, hx.2.trans_lt hcb⟩)
      obtain ⟨z, hz, hfz⟩ := hivt ⟨hlt.le, hfc.le⟩
      exact hne0 z ⟨hr.1.trans_le hz.1, hz.2⟩ hfz
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [Ioc_mem_nhdsGT hac, hlim.eventually (eventually_ge_atTop B)] with r hr hB
    rw [abs_of_pos (hpos r hr)] at hB
    exact hB

private lemma tendsto_atTop_or_atBot_of_abs_tendsto_atTop_left {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b))
    (hlim : Tendsto (fun r ↦ |f r|) (𝓝[<] b) atTop) :
    Tendsto f (𝓝[<] b) atTop ∨ Tendsto f (𝓝[<] b) atBot := by
  have hev : ∀ᶠ r in 𝓝[<] b, 0 < |f r| := hlim.eventually (eventually_gt_atTop 0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let d : ℝ := b - min (ε / 2) ((b - a) / 2)
  have hdb : d < b := by
    dsimp [d]; linarith [lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hab))]
  have had : a < d := by dsimp [d]; linarith [min_le_right (ε / 2) ((b - a) / 2)]
  have hne0 : ∀ r ∈ Ico d b, f r ≠ 0 := fun r hr ↦ by
    have hd : dist r b < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
      have : b - d ≤ ε / 2 := by dsimp [d]; linarith [min_le_left (ε / 2) ((b - a) / 2)]
      linarith [hr.1]
    exact abs_pos.mp (hε hd hr.2)
  rcases lt_or_gt_of_ne (hne0 d ⟨le_rfl, hdb⟩) with hfd | hfd
  · right
    have hneg : ∀ r ∈ Ico d b, f r < 0 := fun r hr ↦ by
      by_contra hge
      push Not at hge
      have hgt : 0 < f r := lt_of_le_of_ne hge (hne0 r hr).symm
      have hivt := intermediate_value_Icc hr.1 (hcont.mono fun x hx ↦
        ⟨had.trans_le hx.1, hx.2.trans_lt hr.2⟩)
      obtain ⟨z, hz, hfz⟩ := hivt ⟨hfd.le, hgt.le⟩
      exact hne0 z ⟨hz.1, hz.2.trans_lt hr.2⟩ hfz
    rw [Filter.tendsto_atBot]
    intro B
    filter_upwards [Ico_mem_nhdsLT hdb, hlim.eventually (eventually_ge_atTop (-B))] with r hr hB
    rw [abs_of_neg (hneg r hr)] at hB
    linarith
  · left
    have hpos : ∀ r ∈ Ico d b, 0 < f r := fun r hr ↦ by
      by_contra hle
      push Not at hle
      have hlt : f r < 0 := lt_of_le_of_ne hle (hne0 r hr)
      have hivt := intermediate_value_Icc' hr.1 (hcont.mono fun x hx ↦
        ⟨had.trans_le hx.1, hx.2.trans_lt hr.2⟩)
      obtain ⟨z, hz, hfz⟩ := hivt ⟨hlt.le, hfd.le⟩
      exact hne0 z ⟨hz.1, hz.2.trans_lt hr.2⟩ hfz
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [Ico_mem_nhdsLT hdb, hlim.eventually (eventually_ge_atTop B)] with r hr hB
    rw [abs_of_pos (hpos r hr)] at hB
    exact hB

/-- Every prototype base potential satisfying `IsBasePotential r₁ r₂ δ ψbase` admits a finite,
smooth ($C^2$ on $[0, \infty) \times [r_1, r_2]$) truncated external magnetic potential
$\psi_{\mathrm{ext}}$ satisfying `IsExternalPotential`. -/
theorem exists_smooth_externalPotential {r₁ r₂ δ δ₀ M₀ lam : ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hM₀ : 0 ≤ M₀) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb : ℝ → ℝ → ℝ)
    (hEb_cont : ContinuousOn (fun t ↦ Eb t r₁) (Ici 0) ∧ ContinuousOn (fun t ↦ Eb t r₂) (Ici 0))
    {ψbase : ℝ → ℝ} (hψ : IsBasePotential r₁ r₂ δ ψbase) :
    ∃ ψext : ℝ → ℝ → ℝ,
      IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext := by
  classical
  have hr : r₁ < r₂ := by linarith
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hab : r₁ + δ < r₂ - δ := by linarith
  let thresh : ℝ → ℝ := fun t ↦
    confinementThreshold r₁ r₂ δ₀ M₀ ψbase (fieldGrowthRate r₁ r₂ Eb t)
      (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) t
  have hthresh_bdd : ∀ B : ℝ, 0 ≤ B → BddAbove ((fun τ ↦ thresh τ + 1) '' Icc 0 B) := by
    intro B hB
    have hEb1_bdd := isCompact_Icc.bddAbove_image
      ((hEb_cont.1.mono (fun _ hτ ↦ hτ.1 : Icc 0 B ⊆ Ici 0)).abs)
    have hEb2_bdd := isCompact_Icc.bddAbove_image
      ((hEb_cont.2.mono (fun _ hτ ↦ hτ.1 : Icc 0 B ⊆ Ici 0)).abs)
    let M_eb : ℝ := boundarySupNorm r₁ r₂ Eb B
    let N_B : ℝ := (⌈B / (r₂ - r₁)⌉₊ : ℝ)
    let C_max : ℝ := (1 / r₁) * (1 + 4 * r₂ * N_B * M_eb)
    let Ct_max : ℝ := |radialFieldBound r₁ r₂ lam f₀| +
      (r₂ / r₁) * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ + (4 * N_B + 2) * M_eb) +
      (1 / (2 * r₁)) * (2 * r₂ ^ 2 * N_B *
          (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
            supNormIcc B₀ r₁ r₂ ^ 2) +
        2 * N_B * |radialEnergyL1 r₁ r₂ f₀|)
    let K_max : ℝ := (Ct_max / 2) * (r₂ + medianRadius r₁ r₂) * (r₂ - r₁) +
      (2 * r₂ - r₁) * (2 * Ct_max * r₁ + M₀) + r₂ * M₀ + Ct_max * medianRadius r₁ r₂ * r₁
    refine ⟨(r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) +
      (K_max / r₁) * Real.exp (C_max * B) + 1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hN_le : (⌈t / (r₂ - r₁)⌉₊ : ℝ) ≤ N_B := by
      dsimp only [N_B]
      exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right ht.2 (sub_pos.mpr hr).le)
    have hN_B_nn : 0 ≤ N_B := by dsimp only [N_B]; positivity
    have hM_eb_le : boundarySupNorm r₁ r₂ Eb t ≤ M_eb := by
      refine max_le ?_ ?_
      · exact (csSup_le_csSup hEb1_bdd ((nonempty_Icc.mpr ht.1).image _)
          (image_mono (Icc_subset_Icc_right ht.2))).trans (le_max_left _ _)
      · exact (csSup_le_csSup hEb2_bdd ((nonempty_Icc.mpr ht.1).image _)
          (image_mono (Icc_subset_Icc_right ht.2))).trans (le_max_right _ _)
    have hbn_t : 0 ≤ boundarySupNorm r₁ r₂ Eb t := boundarySupNorm_nonneg r₁ r₂ Eb ht.1
    have hM_eb_nn : 0 ≤ M_eb := hbn_t.trans hM_eb_le
    have hC_pos : 0 < fieldGrowthRate r₁ r₂ Eb t := fieldGrowthRate_pos hr₁ hr Eb ht.1
    have hC_ge : 1 / r₁ ≤ fieldGrowthRate r₁ r₂ Eb t := by
      rw [fieldGrowthRate_apply]
      have hnn : 0 ≤ 4 * r₂ * (⌈t / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb t :=
        mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hbn_t
      linarith [mul_nonneg (one_div_nonneg.mpr hr₁.le) hnn]
    have hinvC_le : (fieldGrowthRate r₁ r₂ Eb t)⁻¹ ≤ r₁ := by
      have h := inv_anti₀ (one_div_pos.mpr hr₁) hC_ge
      rwa [one_div, inv_inv] at h
    have hC_le : fieldGrowthRate r₁ r₂ Eb t ≤ C_max := by
      rw [fieldGrowthRate_apply]
      dsimp only [C_max]
      gcongr
    have hEθ_nn : 0 ≤ supNormIcc Eθ₀ r₁ r₂ := supNormIcc_nonneg hr.le
    have hB₀_nn : 0 ≤ supNormIcc B₀ r₁ r₂ := supNormIcc_nonneg hr.le
    have hCt_le : totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t ≤ Ct_max := by
      have hpart1 : (r₂ / r₁) * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
          (4 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb t) ≤
          (r₂ / r₁) * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
            (4 * N_B + 2) * M_eb) := by
        gcongr
      have hpart2 : (1 / (2 * r₁)) * (2 * r₂ ^ 2 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) *
            (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
              supNormIcc B₀ r₁ r₂ ^ 2) +
          2 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) * radialEnergyL1 r₁ r₂ f₀) ≤
          (1 / (2 * r₁)) * (2 * r₂ ^ 2 * N_B *
            (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
              supNormIcc B₀ r₁ r₂ ^ 2) +
          2 * N_B * |radialEnergyL1 r₁ r₂ f₀|) := by
        have h2 : radialEnergyL1 r₁ r₂ f₀ ≤ |radialEnergyL1 r₁ r₂ f₀| := le_abs_self _
        have hmul2 : 2 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) * radialEnergyL1 r₁ r₂ f₀ ≤
            2 * N_B * |radialEnergyL1 r₁ r₂ f₀| := by
          calc 2 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) * radialEnergyL1 r₁ r₂ f₀
              ≤ 2 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) * |radialEnergyL1 r₁ r₂ f₀| :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ 2 * N_B * |radialEnergyL1 r₁ r₂ f₀| := by gcongr
        have hmul1 : 2 * r₂ ^ 2 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) *
            (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
              supNormIcc B₀ r₁ r₂ ^ 2) ≤
            2 * r₂ ^ 2 * N_B *
            (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
              supNormIcc B₀ r₁ r₂ ^ 2) := by gcongr
        exact mul_le_mul_of_nonneg_left (add_le_add hmul1 hmul2) (by positivity)
      rw [totalFieldAmp_apply, fieldGrowthAmp_apply]
      dsimp only [Ct_max]
      linarith [le_abs_self (radialFieldBound r₁ r₂ lam f₀)]
    have hCt_max_nn : 0 ≤ Ct_max := by dsimp only [Ct_max]; positivity
    have hrm_pos : 0 < medianRadius r₁ r₂ := by rw [medianRadius_apply]; linarith
    have hK_le : confinementConstK r₁ r₂ M₀ (fieldGrowthRate r₁ r₂ Eb t)
        (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) ≤ K_max := by
      have hdiv1 : 2 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t / fieldGrowthRate r₁ r₂ Eb t ≤
          2 * Ct_max * r₁ := by
        rw [div_eq_mul_inv]
        rcases le_or_gt 0 (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) with hnn | hneg
        · exact mul_le_mul (by linarith) hinvC_le (inv_nonneg.mpr hC_pos.le) (by positivity)
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr hC_pos.le))
            (by positivity)
      have hdiv2 : totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t * medianRadius r₁ r₂ /
          fieldGrowthRate r₁ r₂ Eb t ≤ Ct_max * medianRadius r₁ r₂ * r₁ := by
        rw [div_eq_mul_inv]
        rcases le_or_gt 0 (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) with hnn | hneg
        · exact mul_le_mul (mul_le_mul_of_nonneg_right hCt_le hrm_pos.le) hinvC_le
            (inv_nonneg.mpr hC_pos.le) (by positivity)
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hneg.le hrm_pos.le) (inv_nonneg.mpr hC_pos.le))
            (by positivity)
      have hterm1 : (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t / 2) *
          (r₂ + medianRadius r₁ r₂) * (r₂ - r₁) ≤
          (Ct_max / 2) * (r₂ + medianRadius r₁ r₂) * (r₂ - r₁) := by
        have hpos_f : 0 ≤ (r₂ + medianRadius r₁ r₂) * (r₂ - r₁) :=
          mul_nonneg (by linarith) (sub_pos.mpr hr).le
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right (by linarith) hpos_f
      have h2r : 0 ≤ 2 * r₂ - r₁ := by linarith
      have hterm2 := mul_le_mul_of_nonneg_left (add_le_add_right hdiv1 M₀) h2r
      rw [confinementConstK_apply]
      dsimp only [K_max]
      linarith
    have hK_max_nn : 0 ≤ K_max := by
      dsimp only [K_max]
      have h1 : 0 ≤ r₂ - r₁ := (sub_pos.mpr hr).le
      have h2 : 0 ≤ 2 * r₂ - r₁ := by linarith
      positivity
    have hexp_le : Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) ≤ Real.exp (C_max * B) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul hC_le ht.2 ht.1 (hC_pos.le.trans hC_le)
    have hprod_le : (confinementConstK r₁ r₂ M₀ (fieldGrowthRate r₁ r₂ Eb t)
        (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) / r₁) *
        Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) ≤
        (K_max / r₁) * Real.exp (C_max * B) := by
      rcases le_or_gt 0 (confinementConstK r₁ r₂ M₀ (fieldGrowthRate r₁ r₂ Eb t)
          (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t)) with hKnn | hKneg
      · exact mul_le_mul (div_le_div_of_nonneg_right hK_le hr₁.le) hexp_le
          (Real.exp_pos _).le (div_nonneg hK_max_nn hr₁.le)
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg hKneg.le hr₁.le) (Real.exp_pos _).le)
          (by positivity)
    dsimp only [thresh]
    rw [confinementThreshold_apply]
    linarith
  let stepVal : ℕ → ℝ := fun k ↦
    max 1 (sSup ((fun τ ↦ thresh τ + 1) '' Icc 0 ((k : ℝ) + 1)))
  let Lenv : ℝ → ℝ := fun t ↦
    stepVal 0 + ∑' k : ℕ, Real.smoothTransition (t - (k : ℝ)) * stepVal (k + 1)
  have hloc : ∀ t₀ : ℝ, ∃ U ∈ 𝓝 t₀,
      EqOn Lenv (fun t ↦ stepVal 0 +
        ∑ k ∈ Finset.range (⌈max t₀ 0⌉₊ + 2),
          Real.smoothTransition (t - (k : ℝ)) * stepVal (k + 1)) U := fun t₀ ↦ by
    let M : ℕ := ⌈max t₀ 0⌉₊ + 2
    refine ⟨Iio ((M : ℝ) - 1 / 2), Iio_mem_nhds ?_, fun t ht ↦ ?_⟩
    · have h1 : t₀ ≤ max t₀ 0 := le_max_left _ _
      have h2 : max t₀ 0 ≤ (⌈max t₀ 0⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [M]; push_cast; linarith
    · dsimp [Lenv]
      congr 1
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      have hle : t - (k : ℝ) ≤ 0 := by
        have hk' : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith [mem_Iio.mp ht]
      rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]
  have hLenv_smooth : ContDiff ℝ 2 Lenv := by
    rw [contDiff_iff_contDiffAt]
    intro t₀
    obtain ⟨U, hU, heq⟩ := hloc t₀
    have hfin : ContDiff ℝ 2 (fun t ↦ stepVal 0 +
        ∑ k ∈ Finset.range (⌈max t₀ 0⌉₊ + 2),
          Real.smoothTransition (t - (k : ℝ)) * stepVal (k + 1)) :=
      contDiff_const.add (ContDiff.sum fun k _ ↦
        ((Real.smoothTransition.contDiff (n := 2)).comp
          (contDiff_id.sub contDiff_const)).mul contDiff_const)
    exact hfin.contDiffAt.congr_of_eventuallyEq (Eventually.mono hU heq)
  have hLenv_ge_one : ∀ t : ℝ, 1 ≤ Lenv t := fun t ↦ by
    obtain ⟨U, hU, heq⟩ := hloc t
    rw [heq (mem_of_mem_nhds hU)]
    have h0 : 1 ≤ stepVal 0 := le_max_left _ _
    have hsum : 0 ≤ ∑ k ∈ Finset.range (⌈max t 0⌉₊ + 2),
        Real.smoothTransition (t - (k : ℝ)) * stepVal (k + 1) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.smoothTransition.nonneg _)
        (zero_le_one.trans (le_max_left _ _))
    linarith
  have hLenv_dom : ∀ t ≥ 0, thresh t + 1 ≤ Lenv t := fun t ht ↦ by
    let k : ℕ := ⌊t⌋₊
    have hkt : (k : ℝ) ≤ t := Nat.floor_le ht
    have htk1 : t ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one t).le
    have hstep_le : stepVal k ≤ Lenv t := by
      obtain ⟨U, hU, heq⟩ := hloc t
      rw [heq (mem_of_mem_nhds hU)]
      by_cases hk0 : k = 0
      · rw [hk0]
        have hsum : 0 ≤ ∑ j ∈ Finset.range (⌈max t 0⌉₊ + 2),
            Real.smoothTransition (t - (j : ℝ)) * stepVal (j + 1) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.smoothTransition.nonneg _)
            (zero_le_one.trans (le_max_left _ _))
        linarith
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [hm] at hkt ⊢
        have hm_mem : m ∈ Finset.range (⌈max t 0⌉₊ + 2) := by
          rw [Finset.mem_range]
          have hm_ceil : ((m + 1 : ℕ) : ℝ) ≤ (⌈max t 0⌉₊ : ℝ) :=
            (hkt.trans (le_max_left _ _)).trans (Nat.le_ceil _)
          have hm_nat : m + 1 ≤ ⌈max t 0⌉₊ := by exact_mod_cast hm_ceil
          omega
        have hterm : stepVal (m + 1) ≤ Real.smoothTransition (t - (m : ℝ)) * stepVal (m + 1) := by
          have h1 : 1 ≤ t - (m : ℝ) := by push_cast at hkt; linarith
          rw [Real.smoothTransition.one_of_one_le h1, one_mul]
        have hsingle := Finset.single_le_sum (f := fun j : ℕ ↦
          Real.smoothTransition (t - (j : ℝ)) * stepVal (j + 1))
          (fun j _ ↦ mul_nonneg (Real.smoothTransition.nonneg _)
            (zero_le_one.trans (le_max_left _ _))) hm_mem
        have h0 : 0 ≤ stepVal 0 := zero_le_one.trans (le_max_left _ _)
        linarith
    have hcs : thresh t + 1 ≤ stepVal k :=
      (le_csSup (hthresh_bdd ((k : ℝ) + 1) (by positivity))
        ⟨t, ⟨ht, htk1⟩, rfl⟩).trans (le_max_right _ _)
    exact hcs.trans hstep_le
  have hleft_dich := tendsto_atTop_or_atBot_of_abs_tendsto_atTop hab hψ.1.continuousOn hψ.2.1
  have hright_dich :=
    tendsto_atTop_or_atBot_of_abs_tendsto_atTop_left hab hψ.1.continuousOn hψ.2.2
  let s₁ : ℝ := if Tendsto ψbase (𝓝[>] (r₁ + δ)) atTop then 1 else -1
  let s₂ : ℝ := if Tendsto ψbase (𝓝[<] (r₂ - δ)) atTop then 1 else -1
  let ψext : ℝ → ℝ → ℝ := fun t r ↦
    if r ≤ r₁ + δ then s₁ * (Lenv t + 1)
    else if r₂ - δ ≤ r then s₂ * (Lenv t + 1)
    else smoothSymClamp (Lenv t) (ψbase r)
  refine ⟨ψext, hψ, ?_, ?_⟩
  · suffices hglobal : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) from hglobal.contDiffOn
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t₀, r₀⟩
    rcases lt_or_ge (r₁ + δ) r₀ with hr₀_gt | hr₀_le
    · rcases lt_or_ge r₀ (r₂ - δ) with hr₀_lt | hr₀_ge
      · have hU : univ ×ˢ Ioo (r₁ + δ) (r₂ - δ) ∈ 𝓝 (t₀, r₀) :=
          prod_mem_nhds univ_mem (Ioo_mem_nhds hr₀_gt hr₀_lt)
        have hcomp : ContDiffAt ℝ 2
            (fun q : ℝ × ℝ ↦ smoothSymClamp (Lenv q.1) (ψbase q.2)) (t₀, r₀) := by
          have hpair : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (Lenv q.1, ψbase q.2)) (t₀, r₀) :=
            (hLenv_smooth.comp contDiff_fst).contDiffAt.prodMk
              ((hψ.1.contDiffAt (Ioo_mem_nhds hr₀_gt hr₀_lt)).comp (t₀, r₀)
                contDiff_snd.contDiffAt)
          exact contDiff_smoothSymClamp.contDiffAt.comp (t₀, r₀) hpair
        refine hcomp.congr_of_eventuallyEq (Eventually.mono hU fun q hq ↦ ?_)
        dsimp [ψext]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq.2.1),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq.2.2)]
      · have hUt : {t : ℝ | Lenv t < Lenv t₀ + 1} ∈ 𝓝 t₀ :=
          (isOpen_lt hLenv_smooth.continuous continuous_const).mem_nhds
            (show Lenv t₀ < Lenv t₀ + 1 by linarith)
        by_cases htop : Tendsto ψbase (𝓝[<] (r₂ - δ)) atTop
        · have hev := htop.eventually (eventually_ge_atTop (Lenv t₀ + 2))
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨ε, hε_pos, hε⟩ := hev
          let a : ℝ := max (r₁ + δ) (r₂ - δ - ε)
          have ha_lt : a < r₀ := max_lt (hab.trans_le hr₀_ge) (by linarith)
          have hV : {t : ℝ | Lenv t < Lenv t₀ + 1} ×ˢ Ioi a ∈ 𝓝 (t₀, r₀) :=
            prod_mem_nhds hUt (Ioi_mem_nhds ha_lt)
          have hlin : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ s₂ * (Lenv q.1 + 1)) :=
            contDiff_const.mul ((hLenv_smooth.comp contDiff_fst).add contDiff_const)
          refine hlin.contDiffAt.congr_of_eventuallyEq (Eventually.mono hV fun q hq ↦ ?_)
          have hs₂ : s₂ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd htop h
          dsimp [ψext]
          have hnot_le1 : ¬ q.2 ≤ r₁ + δ := not_le.mpr ((le_max_left _ _).trans_lt hq.2)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le1]
          split_ifs with hge2
          · rfl
          · push Not at hge2
            have hd : dist q.2 (r₂ - δ) < ε := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hge2)]
              have : r₂ - δ - ε < q.2 := (le_max_right _ _).trans_lt hq.2
              linarith
            have hψ_ge := hε hd hge2
            have hlt_t : Lenv q.1 < Lenv t₀ + 1 := hq.1
            have hclamp : smoothSymClamp (Lenv q.1) (ψbase q.2) = Lenv q.1 + 1 :=
              smoothSymClamp_of_ge (by linarith)
            rw [hclamp, hs₂, one_mul]
        · have hbot : Tendsto ψbase (𝓝[<] (r₂ - δ)) atBot :=
            hright_dich.resolve_left htop
          have hev := hbot.eventually (eventually_le_atBot (-(Lenv t₀ + 2)))
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨ε, hε_pos, hε⟩ := hev
          let a : ℝ := max (r₁ + δ) (r₂ - δ - ε)
          have ha_lt : a < r₀ := max_lt (hab.trans_le hr₀_ge) (by linarith)
          have hV : {t : ℝ | Lenv t < Lenv t₀ + 1} ×ˢ Ioi a ∈ 𝓝 (t₀, r₀) :=
            prod_mem_nhds hUt (Ioi_mem_nhds ha_lt)
          have hlin : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ s₂ * (Lenv q.1 + 1)) :=
            contDiff_const.mul ((hLenv_smooth.comp contDiff_fst).add contDiff_const)
          refine hlin.contDiffAt.congr_of_eventuallyEq (Eventually.mono hV fun q hq ↦ ?_)
          have hs₂ : s₂ = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h htop
          dsimp [ψext]
          have hnot_le1 : ¬ q.2 ≤ r₁ + δ := not_le.mpr ((le_max_left _ _).trans_lt hq.2)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le1]
          split_ifs with hge2
          · rfl
          · push Not at hge2
            have hd : dist q.2 (r₂ - δ) < ε := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hge2)]
              have : r₂ - δ - ε < q.2 := (le_max_right _ _).trans_lt hq.2
              linarith
            have hψ_le := hε hd hge2
            have hlt_t : Lenv q.1 < Lenv t₀ + 1 := hq.1
            have hclamp : smoothSymClamp (Lenv q.1) (ψbase q.2) = -(Lenv q.1 + 1) :=
              smoothSymClamp_of_le (zero_le_one.trans (hLenv_ge_one q.1)) (by linarith)
            rw [hclamp, hs₂, neg_one_mul]
    · have hUt : {t : ℝ | Lenv t < Lenv t₀ + 1} ∈ 𝓝 t₀ :=
        (isOpen_lt hLenv_smooth.continuous continuous_const).mem_nhds
          (show Lenv t₀ < Lenv t₀ + 1 by linarith)
      by_cases htop : Tendsto ψbase (𝓝[>] (r₁ + δ)) atTop
      · have hev := htop.eventually (eventually_ge_atTop (Lenv t₀ + 2))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨ε, hε_pos, hε⟩ := hev
        let b : ℝ := min (r₂ - δ) (r₁ + δ + ε)
        have hb_gt : r₀ < b := lt_min (hr₀_le.trans_lt hab) (by linarith)
        have hV : {t : ℝ | Lenv t < Lenv t₀ + 1} ×ˢ Iio b ∈ 𝓝 (t₀, r₀) :=
          prod_mem_nhds hUt (Iio_mem_nhds hb_gt)
        have hlin : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ s₁ * (Lenv q.1 + 1)) :=
          contDiff_const.mul ((hLenv_smooth.comp contDiff_fst).add contDiff_const)
        refine hlin.contDiffAt.congr_of_eventuallyEq (Eventually.mono hV fun q hq ↦ ?_)
        have hs₁ : s₁ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd htop h
        dsimp [ψext]
        split_ifs with hle1 hge2
        · rfl
        · exfalso; linarith [hq.2.trans_le (min_le_left _ _)]
        · push Not at hle1
          have hd : dist q.2 (r₁ + δ) < ε := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hle1)]
            have : q.2 < r₁ + δ + ε := hq.2.trans_le (min_le_right _ _)
            linarith
          have hψ_ge := hε hd hle1
          have hlt_t : Lenv q.1 < Lenv t₀ + 1 := hq.1
          have hclamp : smoothSymClamp (Lenv q.1) (ψbase q.2) = Lenv q.1 + 1 :=
            smoothSymClamp_of_ge (by linarith)
          rw [hclamp, hs₁, one_mul]
      · have hbot : Tendsto ψbase (𝓝[>] (r₁ + δ)) atBot :=
          hleft_dich.resolve_left htop
        have hev := hbot.eventually (eventually_le_atBot (-(Lenv t₀ + 2)))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨ε, hε_pos, hε⟩ := hev
        let b : ℝ := min (r₂ - δ) (r₁ + δ + ε)
        have hb_gt : r₀ < b := lt_min (hr₀_le.trans_lt hab) (by linarith)
        have hV : {t : ℝ | Lenv t < Lenv t₀ + 1} ×ˢ Iio b ∈ 𝓝 (t₀, r₀) :=
          prod_mem_nhds hUt (Iio_mem_nhds hb_gt)
        have hlin : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ s₁ * (Lenv q.1 + 1)) :=
          contDiff_const.mul ((hLenv_smooth.comp contDiff_fst).add contDiff_const)
        refine hlin.contDiffAt.congr_of_eventuallyEq (Eventually.mono hV fun q hq ↦ ?_)
        have hs₁ : s₁ = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h htop
        dsimp [ψext]
        split_ifs with hle1 hge2
        · rfl
        · exfalso; linarith [hq.2.trans_le (min_le_left _ _)]
        · push Not at hle1
          have hd : dist q.2 (r₁ + δ) < ε := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hle1)]
            have : q.2 < r₁ + δ + ε := hq.2.trans_le (min_le_right _ _)
            linarith
          have hψ_le := hε hd hle1
          have hlt_t : Lenv q.1 < Lenv t₀ + 1 := hq.1
          have hclamp : smoothSymClamp (Lenv q.1) (ψbase q.2) = -(Lenv q.1 + 1) :=
            smoothSymClamp_of_le (zero_le_one.trans (hLenv_ge_one q.1)) (by linarith)
          rw [hclamp, hs₁, neg_one_mul]
  · intro t ht r hr hle
    have hlt_env : |ψbase r| < Lenv t := by linarith [hLenv_dom t ht]
    have heval : ψext t r = ψbase r := by
      dsimp [ψext]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr.1),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr.2)]
      exact smoothSymClamp_of_abs_le hlt_env.le
    refine ⟨heval, ?_⟩
    have hopen : {τ : ℝ | |ψbase r| < Lenv τ} ∈ 𝓝 t :=
      (isOpen_lt continuous_const hLenv_smooth.continuous).mem_nhds hlt_env
    have hev_const : (fun τ ↦ ψext τ r) =ᶠ[𝓝[Ici 0] t] fun _ ↦ ψbase r := by
      filter_upwards [nhdsWithin_le_nhds hopen] with τ hτ
      have hlt_τ : |ψbase r| < Lenv τ := hτ
      dsimp [ψext]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr.1),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr.2)]
      exact smoothSymClamp_of_abs_le hlt_τ.le
    exact ((hasDerivWithinAt_const t (Ici 0) (ψbase r)).congr_of_eventuallyEq hev_const
      heval).derivWithin (uniqueDiffOn_Ici 0 t ht)

end Papers.arxiv_2111_04583

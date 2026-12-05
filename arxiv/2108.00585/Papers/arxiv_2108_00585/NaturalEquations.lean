module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00585.WeierstrassCurvatureBridge

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fundamental Existence and Uniqueness Theorem for the System of Natural PDEs

This module establishes the full fundamental theorem of minimal Lorentz surfaces of general type in
$\mathbb{R}^4_2$ (Theorem 4.2 of `arXiv:2108.00585v1`) under standard Lean axioms:

1. **Local `SO(2,2,ℝ)` congruence from equal curvatures**:
   `exists_isSO22_r42Affine_of_eq_curvatures` proves that two smooth minimal Lorentz surfaces `x`
   and `xhat` in canonical isothermal coordinates sharing the same `MinimalSurfaceType` at `p₀` and
   having identical `(gaussCurvature, normalCurvature)` on an open neighborhood of `p₀` are locally
   related by a proper affine motion `r42Affine A b` with `A ∈ SO(2,2,ℝ)`.
2. **Theorem 4.2 converse (i) and (ii)**: `exists_typeI_and_typeII_of_naturalSystem` (when
   `K² - κ² > 0`) and `exists_typeIII_of_naturalSystem` (when `K² - κ² < 0`) construct local
   canonical minimal Lorentz surfaces realizing a given solution `(K, κ)` of
   `IsNaturalSystemSolutionOn K κ δ D` together with `SO(2,2,ℝ)` uniqueness in each type.
3. **Combined Theorem 4.2**: `theorem4_2_naturalEquations` packages the forward direction, proper
   `SO(2,2,ℝ)` invariance, and both converse existence-and-uniqueness branches.

## Source correspondence

- `main.tex` (`arXiv:2108.00585v1`), §4 lines 470–484:
  - Theorem 4.2 (``):
    `exists_isSO22_r42Affine_of_eq_curvatures`, `exists_typeI_and_typeII_of_naturalSystem`,
    `exists_typeIII_of_naturalSystem`, `theorem4_2_naturalEquations`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Matrix Topology
open Filter Set

namespace Papers.arxiv_2108_00585

/-! ### 1. Local `SO(2,2,ℝ)` Rigidity from Curvature Invariants -/

section LocalCongruence

private lemma isPreconnected_isotropDiamond {I₁ I₂ : Set ℝ} (hI₁ : IsPreconnected I₁)
    (hI₂ : IsPreconnected I₂) : IsPreconnected (isotropDiamond I₁ I₂) := by
  have himg : isotropDiamond I₁ I₂ = isotropToUv '' (I₁ ×ˢ I₂) := by
    ext p
    exact ⟨fun hp ↦ ⟨uvToIsotrop p, hp, isotropToUv_uvToIsotrop p⟩,
      fun ⟨t, ht, hp⟩ ↦ by rw [← hp]; exact isotropToUv_mem_isotropDiamond_iff.mpr ht⟩
  rw [himg]
  exact (hI₁.prod hI₂).image _ isotropToUv.continuous.continuousOn

private lemma isCanWeierstrassQuad_mono {g₁ h₁ g₂ h₂ : ℝ → ℝ} {I₁ I₂ J₁ J₂ : Set ℝ}
    (h : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂) (h1 : J₁ ⊆ I₁) (h2 : J₂ ⊆ I₂) :
    IsCanWeierstrassQuad g₁ h₁ g₂ h₂ J₁ J₂ :=
  ⟨h.1.mono h1, h.2.1.mono h1, h.2.2.1.mono h2, h.2.2.2.1.mono h2,
    fun t₁ ht₁ ↦ h.2.2.2.2.1 t₁ (h1 ht₁), fun t₂ ht₂ ↦ h.2.2.2.2.2.1 t₂ (h2 ht₂),
    fun t₁ ht₁ t₂ ht₂ ↦ h.2.2.2.2.2.2 t₁ (h1 ht₁) t₂ (h2 ht₂)⟩

private lemma isMinimalSurfaceOn_mono {x : ℝ × ℝ → Fin 4 → ℝ} {D U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUD : U ⊆ D) (hmin : IsMinimalSurfaceOn x D) :
    IsMinimalSurfaceOn x U :=
  ⟨⟨hU, hmin.1.2.1.mono hUD, fun p hp ↦ hmin.1.2.2 p (hUD hp)⟩, fun p hp ↦ hmin.2 p (hUD hp)⟩

private lemma const_sign_on_preconnected {I : Set ℝ} (hIc : IsPreconnected I) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ I) (hne : ∀ t ∈ I, φ t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    (0 < φ t₀ → ∀ t ∈ I, 0 < φ t) ∧ (φ t₀ < 0 → ∀ t ∈ I, φ t < 0) := by
  have hno : ∀ a ∈ I, ∀ b ∈ I, ¬ (φ a < 0 ∧ 0 < φ b) := fun a ha b hb ⟨han, hbp⟩ ↦ by
    obtain ⟨t, ht, h0⟩ := (hIc.image φ hcont).ordConnected.uIcc_subset
      (Set.mem_image_of_mem φ ha) (Set.mem_image_of_mem φ hb)
      (Set.Icc_subset_uIcc ⟨han.le, hbp.le⟩)
    exact hne t ht h0
  refine ⟨fun h0 t ht ↦ ?_, fun h0 t ht ↦ ?_⟩
  · rcases lt_or_gt_of_ne (hne t ht) with hlt | hgt
    · exact False.elim (hno t ht t₀ ht₀ ⟨hlt, h0⟩)
    · exact hgt
  · rcases lt_or_gt_of_ne (hne t ht) with hlt | hgt
    · exact hlt
    · exact False.elim (hno t₀ ht₀ t ht ⟨h0, hgt⟩)

private lemma weierstrassNullDeriv_smul (c f g h : ℝ) :
    weierstrassNullDeriv (c * f) g h = c • weierstrassNullDeriv f g h := by
  rw [weierstrassNullDeriv_def, weierstrassNullDeriv_def, mul_smul]

private lemma mobius_rescaled {a b c d x s : ℝ} (hs : s ≠ 0) :
    mobius (a / s) (b / s) (c / s) (d / s) x = mobius a b c d x ∧
      (c / s) * x + d / s = (c * x + d) / s := by
  rw [mobius_def, mobius_def]
  constructor
  · field_simp [hs]
  · ring

private lemma mobius_det_rescaled {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    ∃ s : ℝ, 0 < s ∧
      ((a / s) * (d / s) - (b / s) * (c / s) = 1 ∨
        (a / s) * (d / s) - (b / s) * (c / s) = -1) := by
  let s := Real.sqrt |a * d - b * c|
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr hdet)
  have hsq : s ^ 2 = |a * d - b * c| := Real.sq_sqrt (abs_nonneg _)
  have hsub : (a / s) * (d / s) - (b / s) * (c / s) = (a * d - b * c) / |a * d - b * c| := by
    rw [← hsq]
    field_simp [hs_pos.ne']
  refine ⟨s, hs_pos, ?_⟩
  rw [hsub]
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  · right; rw [abs_of_neg hlt, div_neg, div_self hdet]
  · left; rw [abs_of_pos hgt, div_self hdet]

private lemma weierstrassNatNullDeriv_mobius_curve {J : Set ℝ} (hJ : IsOpen J)
    (hJc : IsPreconnected J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {α αhat : ℝ → Fin 4 → ℝ}
    {g h ghat hhat : ℝ → ℝ} {ω₀ ωhat₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (hg : ContDiffOn ℝ ∞ g J) (hh : ContDiffOn ℝ ∞ h J)
    (hgh' : ∀ t ∈ J, deriv g t * deriv h t ≠ 0)
    (hω : ω₀ = 1 ∨ ω₀ = -1) (hωhat : ωhat₀ = 1 ∨ ωhat₀ = -1)
    (hrep : ∀ t ∈ J, deriv α t = weierstrassNatNullDeriv ω₀ g h t)
    (hrephat : ∀ t ∈ J, deriv αhat t = weierstrassNatNullDeriv ωhat₀ ghat hhat t)
    (hdet_eq : (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) = 1)
    (hmob_g : ∀ t ∈ J, c₁ * g t + d₁ ≠ 0 ∧ ghat t = mobius a₁ b₁ c₁ d₁ (g t))
    (hmob_h : ∀ t ∈ J, c₂ * h t + d₂ ≠ 0 ∧ hhat t = mobius a₂ b₂ c₂ d₂ (h t)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ J,
        deriv αhat t =
          ε • (spinorActionMatrix (mobiusLeftMat a₁ b₁ c₁ d₁) (mobiusRightMat a₂ b₂ c₂ d₂) *ᵥ
            deriv α t) := by
  let ψ : ℝ → ℝ := fun t ↦ (c₁ * g t + d₁) * (c₂ * h t + d₂)
  have hψ_cont : ContinuousOn ψ J :=
    ((continuousOn_const.mul hg.continuousOn).add continuousOn_const).mul
      ((continuousOn_const.mul hh.continuousOn).add continuousOn_const)
  have hψ_ne : ∀ t ∈ J, ψ t ≠ 0 := fun t ht ↦ mul_ne_zero (hmob_g t ht).1 (hmob_h t ht).1
  let s₀ : ℝ := if 0 < ψ t₀ then 1 else -1
  have hs₀ : s₀ = 1 ∨ s₀ = -1 := by dsimp only [s₀]; split_ifs <;> simp
  have hψ_abs : ∀ t ∈ J, |ψ t| = s₀ * ψ t := by
    have hsgn := const_sign_on_preconnected hJc hψ_cont hψ_ne ht₀
    intro t ht
    dsimp only [s₀]
    split_ifs with hp
    · rw [one_mul, abs_of_pos (hsgn.1 hp t ht)]
    · have hlt := lt_of_le_of_ne (not_lt.mp hp) (hψ_ne t₀ ht₀)
      rw [abs_of_neg (hsgn.2 hlt t ht)]
      ring
  let ε : ℝ := ωhat₀ * ω₀ * s₀
  have hε : ε = 1 ∨ ε = -1 := by
    dsimp only [ε]
    rcases hωhat with rfl | rfl <;> rcases hω with rfl | rfl <;>
      rcases hs₀ with h | h <;> simp [h]
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have hg_ev : ghat =ᶠ[𝓝 t] fun s ↦ mobius a₁ b₁ c₁ d₁ (g s) :=
    Filter.Eventually.mono (hJ.mem_nhds ht) fun s hs ↦ (hmob_g s hs).2
  have hh_ev : hhat =ᶠ[𝓝 t] fun s ↦ mobius a₂ b₂ c₂ d₂ (h s) :=
    Filter.Eventually.mono (hJ.mem_nhds ht) fun s hs ↦ (hmob_h s hs).2
  have hdg : deriv ghat t = (a₁ * d₁ - b₁ * c₁) * deriv g t / (c₁ * g t + d₁) ^ 2 := by
    rw [hg_ev.deriv_eq]
    exact deriv_mobius ((hg.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds ht))
      (hmob_g t ht).1
  have hdh : deriv hhat t = (a₂ * d₂ - b₂ * c₂) * deriv h t / (c₂ * h t + d₂) ^ 2 := by
    rw [hh_ev.deriv_eq]
    exact deriv_mobius ((hh.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds ht))
      (hmob_h t ht).1
  have hprod : deriv ghat t * deriv hhat t = (deriv g t * deriv h t) / ψ t ^ 2 := by
    rw [hdg, hdh, div_mul_div_comm, ← mul_pow]
    dsimp only [ψ]
    rw [show ((a₁ * d₁ - b₁ * c₁) * deriv g t) * ((a₂ * d₂ - b₂ * c₂) * deriv h t) =
        ((a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂)) * (deriv g t * deriv h t) by ring,
      hdet_eq, one_mul]
  have hsqrt_hat : Real.sqrt |deriv ghat t * deriv hhat t| =
      Real.sqrt |deriv g t * deriv h t| / |ψ t| := by
    rw [hprod, abs_div, Real.sqrt_div (abs_nonneg _), abs_sq, Real.sqrt_sq_eq_abs]
  have hω_sq : ω₀ ^ 2 = 1 := by rcases hω with rfl | rfl <;> norm_num
  have hf_eq : weierstrassNatF ωhat₀ (deriv ghat t) (deriv hhat t) =
      ε * (weierstrassNatF ω₀ (deriv g t) (deriv h t) * (c₁ * g t + d₁) * (c₂ * h t + d₂)) := by
    rw [weierstrassNatF_def, weierstrassNatF_def, hsqrt_hat, hψ_abs t ht]
    have hψt_ne : ψ t ≠ 0 := hψ_ne t ht
    have hs_ne : Real.sqrt |deriv g t * deriv h t| ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hgh' t ht))
    have hs₀_ne : s₀ ≠ 0 := by rcases hs₀ with h | h <;> norm_num [h]
    dsimp only [ε, ψ] at hψt_ne ⊢
    field_simp [hψt_ne, hs_ne, hs₀_ne]
    rw [hω_sq, mul_one]
  rw [hrephat t ht, weierstrassNatNullDeriv_def, hf_eq, (hmob_g t ht).2, (hmob_h t ht).2,
    weierstrassNullDeriv_smul, ← spinorActionMatrix_mulVec_weierstrassNullDeriv a₁ b₁ c₁ d₁
      a₂ b₂ c₂ d₂ _ _ _ (hmob_g t ht).1 (hmob_h t ht).1, ← weierstrassNatNullDeriv_def,
    ← hrep t ht]

private lemma exists_affine_motion_of_deriv_eq_on {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {A : Matrix (Fin 4) (Fin 4) ℝ} {α αhat : ℝ → Fin 4 → ℝ}
    (hα : DifferentiableOn ℝ α I) (hαhat : DifferentiableOn ℝ αhat I)
    (hderiv : ∀ t ∈ I, deriv αhat t = A *ᵥ deriv α t) :
    ∃ v : Fin 4 → ℝ, ∀ t ∈ I, αhat t = A *ᵥ α t + v := by
  have hcomp : DifferentiableOn ℝ (fun t ↦ A *ᵥ α t) I := fun t ht ↦
    (hasDerivAt_mulVec A (hα.differentiableAt (hI_open.mem_nhds ht)).hasDerivAt).differentiableAt
      |>.differentiableWithinAt
  have heqOn : I.EqOn (deriv αhat) (deriv (fun t ↦ A *ᵥ α t)) := fun t ht ↦ by
    rw [deriv_mulVec A (hα.differentiableAt (hI_open.mem_nhds ht)), hderiv t ht]
  exact hI_open.exists_eq_add_of_deriv_eq hI_conn hαhat hcomp heqOn

private lemma isLorentzianAt_mulVec_local {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A)
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ ∞ x D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hlor : IsLorentzianAt x p) :
    IsLorentzianAt (fun q ↦ A *ᵥ x q) p := by
  have du : partialU (fun q ↦ A *ᵥ x q) p = A *ᵥ partialU x p := by
    simpa [r42Affine_def] using partialU_r42Affine (A := A) (b := 0)
      (((hx.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).comp p.1
        (differentiableAt_id.prodMk (differentiableAt_const p.2)))
  have dv : partialV (fun q ↦ A *ᵥ x q) p = A *ᵥ partialV x p := by
    simpa [r42Affine_def] using partialV_r42Affine (A := A) (b := 0)
      (((hx.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).comp p.2
        ((differentiableAt_const p.1).prodMk differentiableAt_id))
  simpa only [isLorentzianAt_def, coeffE_def, coeffF_def, coeffG_def, du, dv, hA _ _] using hlor

/-- Local `SO(2,2,ℝ)` congruence from equal curvatures and equal surface type: if two smooth
minimal Lorentz surfaces `x` and `xhat` in canonical isothermal coordinates on open sets `D` and
`Dhat` share a point `p₀ ∈ D ∩ Dhat` of the same `MinimalSurfaceType` and have equal
`gaussCurvature` and `normalCurvature` on `D ∩ Dhat`, then on an open preconnected neighborhood
`U ⊆ D ∩ Dhat` of `p₀` there exist `A ∈ SO(2,2,ℝ)` and `b : Fin 4 → ℝ` such that
`xhat p = r42Affine A b (x p)`. -/
theorem exists_isSO22_r42Affine_of_eq_curvatures {x xhat : ℝ × ℝ → Fin 4 → ℝ}
    {D Dhat : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {t : MinimalSurfaceType}
    (hD : IsOpen D) (hDhat : IsOpen Dhat) (hp₀ : p₀ ∈ D) (hp₀_hat : p₀ ∈ Dhat)
    (hx : ContDiffOn ℝ ∞ x D) (hxhat : ContDiffOn ℝ ∞ xhat Dhat)
    (hmin : IsMinimalSurfaceOn x D) (hminhat : IsMinimalSurfaceOn xhat Dhat)
    (hcan : ∀ p ∈ D, IsCanonicalIsothermalAt x p)
    (hcanhat : ∀ p ∈ Dhat, IsCanonicalIsothermalAt xhat p)
    (ht : HasTypeAt x p₀ t) (ht_hat : HasTypeAt xhat p₀ t)
    (heqK : ∀ p ∈ D ∩ Dhat, gaussCurvature x p = gaussCurvature xhat p)
    (heqκ : ∀ p ∈ D ∩ Dhat, normalCurvature x p = normalCurvature xhat p) :
    ∃ U ⊆ D ∩ Dhat, IsOpen U ∧ IsPreconnected U ∧ p₀ ∈ U ∧
      ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ),
        IsSO22 A ∧ ∀ p ∈ U, xhat p = r42Affine A b (x p) := by
  obtain ⟨A₀, I₁, I₂, α₁, α₂, g₁, h₁, g₂, h₂, ω₁, ω₂, hA₀, hI₁, _, hI₂, _, hp₀_diam,
    hdiam_sub, hα₁, hα₂, _, heq_on, hω₁, hω₂, hquad, hrep₁, hrep₂, htypes⟩ :=
    exists_isSO22Plus_canWeierstrass_of_minimalSurface_local hD hp₀ hx hmin hcan
  obtain ⟨Ahat₀, Ihat₁, Ihat₂, αhat₁, αhat₂, ghat₁, hhat₁, ghat₂, hhat₂, ωhat₁, ωhat₂, hAhat₀,
    hIhat₁, _, hIhat₂, _, hp₀_diam_hat, hdiam_sub_hat, hαhat₁, hαhat₂, _, heq_on_hat, hωhat₁,
    hωhat₂, hquad_hat, hrep_hat₁, hrep_hat₂, htypes_hat⟩ :=
    exists_isSO22Plus_canWeierstrass_of_minimalSurface_local hDhat hp₀_hat hxhat hminhat hcanhat
  let t₁₀ : ℝ := p₀.1 + p₀.2
  let t₂₀ : ℝ := p₀.1 - p₀.2
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (hI₁.inter hIhat₁) t₁₀
    ⟨hp₀_diam.1, hp₀_diam_hat.1⟩
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp (hI₂.inter hIhat₂) t₂₀
    ⟨hp₀_diam.2, hp₀_diam_hat.2⟩
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let J₁ : Set ℝ := Set.Ioo (t₁₀ - r) (t₁₀ + r)
  let J₂ : Set ℝ := Set.Ioo (t₂₀ - r) (t₂₀ + r)
  have ht₁₀_J₁ : t₁₀ ∈ J₁ := ⟨by linarith, by linarith⟩
  have ht₂₀_J₂ : t₂₀ ∈ J₂ := ⟨by linarith, by linarith⟩
  have hJ₁_sub : J₁ ⊆ I₁ ∩ Ihat₁ := fun s hs ↦ hball₁ <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [J₁, r] at hs
    constructor <;> linarith [hs.1, hs.2, min_le_left r₁ r₂]
  have hJ₂_sub : J₂ ⊆ I₂ ∩ Ihat₂ := fun s hs ↦ hball₂ <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [J₂, r] at hs
    constructor <;> linarith [hs.1, hs.2, min_le_right r₁ r₂]
  have hJ₁_I₁ : J₁ ⊆ I₁ := fun s hs ↦ (hJ₁_sub hs).1
  have hJ₁_Ihat₁ : J₁ ⊆ Ihat₁ := fun s hs ↦ (hJ₁_sub hs).2
  have hJ₂_I₂ : J₂ ⊆ I₂ := fun s hs ↦ (hJ₂_sub hs).1
  have hJ₂_Ihat₂ : J₂ ⊆ Ihat₂ := fun s hs ↦ (hJ₂_sub hs).2
  let U : Set (ℝ × ℝ) := isotropDiamond J₁ J₂
  have hU_open : IsOpen U := isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo
  have hU_conn : IsPreconnected U :=
    isPreconnected_isotropDiamond isPreconnected_Ioo isPreconnected_Ioo
  have hp₀_U : p₀ ∈ U := ⟨ht₁₀_J₁, ht₂₀_J₂⟩
  have hU_I : U ⊆ isotropDiamond I₁ I₂ := fun p hp ↦ ⟨hJ₁_I₁ hp.1, hJ₂_I₂ hp.2⟩
  have hU_Ihat : U ⊆ isotropDiamond Ihat₁ Ihat₂ := fun p hp ↦ ⟨hJ₁_Ihat₁ hp.1, hJ₂_Ihat₂ hp.2⟩
  have hU_D : U ⊆ D := fun p hp ↦ hdiam_sub (hU_I hp)
  have hU_Dhat : U ⊆ Dhat := fun p hp ↦ hdiam_sub_hat (hU_Ihat hp)
  have hU_sub : U ⊆ D ∩ Dhat := fun p hp ↦ ⟨hU_D hp, hU_Dhat hp⟩
  obtain ⟨δ, hδ, hsign_x, hsol_x⟩ := exists_delta_naturalSystem_of_canonicalMinimalSurface hU_open
    hU_conn ⟨p₀, hp₀_U⟩ (hx.mono hU_D) (isMinimalSurfaceOn_mono hU_open hU_D hmin)
    (fun p hp ↦ hcan p (hU_D hp))
  obtain ⟨δhat, _, hsign_xhat, hsol_xhat⟩ := exists_delta_naturalSystem_of_canonicalMinimalSurface
    hU_open hU_conn ⟨p₀, hp₀_U⟩ (hxhat.mono hU_Dhat)
    (isMinimalSurfaceOn_mono hU_open hU_Dhat hminhat) (fun p hp ↦ hcanhat p (hU_Dhat hp))
  have hδ_eq : δ = δhat := isNaturalSystemSolutionOn_delta_unique ⟨p₀, hp₀_U⟩
    (hsol_x.congr (fun p hp ↦ heqK p (hU_sub hp)) (fun p hp ↦ heqκ p (hU_sub hp))) hsol_xhat
  subst hδ_eq
  have hquad_J := isCanWeierstrassQuad_mono hquad hJ₁_I₁ hJ₂_I₂
  have hquad_hat_J := isCanWeierstrassQuad_mono hquad_hat hJ₁_Ihat₁ hJ₂_Ihat₂
  have hsign_split : ∀ p ∈ U, 0 < δ * coeffE (isoSplitting α₁ α₂) p := fun p hp ↦ by
    have hE_aff : coeffE (fun q ↦ A₀ *ᵥ x q) p = coeffE x p := by
      simpa [r42Affine_def] using coeffE_r42Affine hA₀.1.1 0
        ((hx.contDiffAt (hD.mem_nhds (hU_D hp))).differentiableAt (by simp))
    rw [← coeffE_congr hU_open (heq_on.mono hU_I) hp, hE_aff]
    exact hsign_x p hp
  have hsign_split_hat : ∀ p ∈ U, 0 < δ * coeffE (isoSplitting αhat₁ αhat₂) p := fun p hp ↦ by
    have hE_aff : coeffE (fun q ↦ Ahat₀ *ᵥ xhat q) p = coeffE xhat p := by
      simpa [r42Affine_def] using coeffE_r42Affine hAhat₀.1.1 0
        ((hxhat.contDiffAt (hDhat.mem_nhds (hU_Dhat hp))).differentiableAt (by simp))
    rw [← coeffE_congr hU_open (heq_on_hat.mono hU_Ihat) hp, hE_aff]
    exact hsign_xhat p hp
  have hAx_cd : ContDiffOn ℝ ∞ (fun q ↦ A₀ *ᵥ x q) D := by
    rw [contDiffOn_pi]; intro i
    dsimp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ((contDiffOn_pi.mp hx) j)
  have hAxhat_cd : ContDiffOn ℝ ∞ (fun q ↦ Ahat₀ *ᵥ xhat q) Dhat := by
    rw [contDiffOn_pi]; intro i
    dsimp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ((contDiffOn_pi.mp hxhat) j)
  have hcurv_eq : ∀ p ∈ U,
      liouvilleToNatK δ (liouvilleFrac ghat₁ ghat₂ (p.1 + p.2) (p.1 - p.2))
          (liouvilleFrac hhat₁ hhat₂ (p.1 + p.2) (p.1 - p.2)) =
        liouvilleToNatK δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
          (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2)) ∧
      liouvilleToNatKappa δ (liouvilleFrac ghat₁ ghat₂ (p.1 + p.2) (p.1 - p.2))
          (liouvilleFrac hhat₁ hhat₂ (p.1 + p.2) (p.1 - p.2)) =
        liouvilleToNatKappa δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
          (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2)) := by
    intro p hp
    have hlor := isLorentzianAt_of_isIsothermalAt (hmin.1.2.2 p (hU_D hp))
    have hlor_hat := isLorentzianAt_of_isIsothermalAt (hminhat.1.2.2 p (hU_Dhat hp))
    have hlor_Ax := isLorentzianAt_mulVec_local hA₀.1.1 hD hx (hU_D hp) hlor
    have hlor_Axhat := isLorentzianAt_mulVec_local hAhat₀.1.1 hDhat hxhat (hU_Dhat hp) hlor_hat
    have hK_x : gaussCurvature (isoSplitting α₁ α₂) p = gaussCurvature x p := by
      rw [← gaussCurvature_congr hU_open (heq_on.mono hU_I) ((hAx_cd.mono hU_D).of_le (by simp))
        hp hlor_Ax]
      simpa [r42Affine_def] using gaussCurvature_r42Affine hA₀.1.1 0 hD (hx.of_le (by simp))
        (hU_D hp) hlor
    have hκ_x : normalCurvature (isoSplitting α₁ α₂) p = normalCurvature x p := by
      rw [← normalCurvature_congr hU_open (heq_on.mono hU_I) ((hAx_cd.mono hU_D).of_le (by simp))
        hp hlor_Ax]
      have h := normalCurvature_r42Affine hA₀.1.1 0 hD (hx.of_le (by simp)) (hU_D hp) hlor
      rw [hA₀.1.2, one_mul] at h
      simpa [r42Affine_def] using h
    have hK_xhat : gaussCurvature (isoSplitting αhat₁ αhat₂) p = gaussCurvature xhat p := by
      rw [← gaussCurvature_congr hU_open (heq_on_hat.mono hU_Ihat)
        ((hAxhat_cd.mono hU_Dhat).of_le (by simp)) hp hlor_Axhat]
      simpa [r42Affine_def] using gaussCurvature_r42Affine hAhat₀.1.1 0 hDhat
        (hxhat.of_le (by simp)) (hU_Dhat hp) hlor_hat
    have hκ_xhat : normalCurvature (isoSplitting αhat₁ αhat₂) p = normalCurvature xhat p := by
      rw [← normalCurvature_congr hU_open (heq_on_hat.mono hU_Ihat)
        ((hAxhat_cd.mono hU_Dhat).of_le (by simp)) hp hlor_Axhat]
      have h := normalCurvature_r42Affine hAhat₀.1.1 0 hDhat (hxhat.of_le (by simp)) (hU_Dhat hp)
        hlor_hat
      rw [hAhat₀.1.2, one_mul] at h
      simpa [r42Affine_def] using h
    rw [← gaussCurvature_isoSplitting_eq_liouvilleToNatK isOpen_Ioo isPreconnected_Ioo
        isOpen_Ioo isPreconnected_Ioo (hα₁.mono hJ₁_I₁) (hα₂.mono hJ₂_I₂) hquad_J hω₁ hω₂ hδ
        (fun s hs ↦ hrep₁ s (hJ₁_I₁ hs)) (fun s hs ↦ hrep₂ s (hJ₂_I₂ hs)) hp.1 hp.2
        (hsign_split p hp),
      ← gaussCurvature_isoSplitting_eq_liouvilleToNatK isOpen_Ioo isPreconnected_Ioo
        isOpen_Ioo isPreconnected_Ioo (hαhat₁.mono hJ₁_Ihat₁) (hαhat₂.mono hJ₂_Ihat₂)
        hquad_hat_J hωhat₁ hωhat₂ hδ (fun s hs ↦ hrep_hat₁ s (hJ₁_Ihat₁ hs))
        (fun s hs ↦ hrep_hat₂ s (hJ₂_Ihat₂ hs)) hp.1 hp.2 (hsign_split_hat p hp),
      ← normalCurvature_isoSplitting_eq_liouvilleToNatKappa isOpen_Ioo isPreconnected_Ioo
        isOpen_Ioo isPreconnected_Ioo (hα₁.mono hJ₁_I₁) (hα₂.mono hJ₂_I₂) hquad_J hω₁ hω₂ hδ
        (fun s hs ↦ hrep₁ s (hJ₁_I₁ hs)) (fun s hs ↦ hrep₂ s (hJ₂_I₂ hs)) hp.1 hp.2
        (hsign_split p hp),
      ← normalCurvature_isoSplitting_eq_liouvilleToNatKappa isOpen_Ioo isPreconnected_Ioo
        isOpen_Ioo isPreconnected_Ioo (hαhat₁.mono hJ₁_Ihat₁) (hαhat₂.mono hJ₂_Ihat₂)
        hquad_hat_J hωhat₁ hωhat₂ hδ (fun s hs ↦ hrep_hat₁ s (hJ₁_Ihat₁ hs))
        (fun s hs ↦ hrep_hat₂ s (hJ₂_Ihat₂ hs)) hp.1 hp.2 (hsign_split_hat p hp),
      hK_x, hK_xhat, hκ_x, hκ_xhat]
    exact ⟨(heqK p (hU_sub hp)).symm, (heqκ p (hU_sub hp)).symm⟩
  obtain ⟨⟨a₁₀, b₁₀, c₁₀, d₁₀, hdet₁₀, hmobG₁₀, hmobG₂₀⟩,
      ⟨a₂₀, b₂₀, c₂₀, d₂₀, hdet₂₀, hmobH₁₀, hmobH₂₀⟩⟩ :=
    (liouvilleToNat_quadruple_eq_iff_mobius isOpen_Ioo isPreconnected_Ioo ⟨t₁₀, ht₁₀_J₁⟩
      isOpen_Ioo isPreconnected_Ioo ⟨t₂₀, ht₂₀_J₂⟩ hδ
      (hquad_J.1.differentiableOn (by simp)) (hquad_J.2.1.differentiableOn (by simp))
      (hquad_J.2.2.1.differentiableOn (by simp)) (hquad_J.2.2.2.1.differentiableOn (by simp))
      (hquad_hat_J.1.differentiableOn (by simp)) (hquad_hat_J.2.1.differentiableOn (by simp))
      (hquad_hat_J.2.2.1.differentiableOn (by simp))
      (hquad_hat_J.2.2.2.1.differentiableOn (by simp))
      (fun s hs ↦ left_ne_zero_of_mul (hquad_J.2.2.2.2.1 s hs))
      (fun s hs ↦ right_ne_zero_of_mul (hquad_J.2.2.2.2.1 s hs))
      (fun s hs ↦ left_ne_zero_of_mul (hquad_J.2.2.2.2.2.1 s hs))
      (fun s hs ↦ right_ne_zero_of_mul (hquad_J.2.2.2.2.2.1 s hs))
      (fun s hs ↦ left_ne_zero_of_mul (hquad_hat_J.2.2.2.2.1 s hs))
      (fun s hs ↦ right_ne_zero_of_mul (hquad_hat_J.2.2.2.2.1 s hs))
      (fun s hs ↦ left_ne_zero_of_mul (hquad_hat_J.2.2.2.2.2.1 s hs))
      (fun s hs ↦ right_ne_zero_of_mul (hquad_hat_J.2.2.2.2.2.1 s hs))
      (fun s₁ hs₁ s₂ hs₂ ↦ (hquad_J.2.2.2.2.2.2 s₁ hs₁ s₂ hs₂).1)
      (fun s₁ hs₁ s₂ hs₂ ↦ (hquad_J.2.2.2.2.2.2 s₁ hs₁ s₂ hs₂).2)
      (fun s₁ hs₁ s₂ hs₂ ↦ (hquad_hat_J.2.2.2.2.2.2 s₁ hs₁ s₂ hs₂).1)
      (fun s₁ hs₁ s₂ hs₂ ↦ (hquad_hat_J.2.2.2.2.2.2 s₁ hs₁ s₂ hs₂).2)).mp hcurv_eq
  obtain ⟨s₁, hs₁_pos, hdet₁⟩ := mobius_det_rescaled hdet₁₀
  obtain ⟨s₂, hs₂_pos, hdet₂⟩ := mobius_det_rescaled hdet₂₀
  let a₁ := a₁₀ / s₁; let b₁ := b₁₀ / s₁; let c₁ := c₁₀ / s₁; let d₁ := d₁₀ / s₁
  let a₂ := a₂₀ / s₂; let b₂ := b₂₀ / s₂; let c₂ := c₂₀ / s₂; let d₂ := d₂₀ / s₂
  have hmobG₁ : ∀ t₁ ∈ J₁, c₁ * g₁ t₁ + d₁ ≠ 0 ∧ ghat₁ t₁ = mobius a₁ b₁ c₁ d₁ (g₁ t₁) :=
    fun t₁ ht₁ ↦ by
      have hm := mobius_rescaled (a := a₁₀) (b := b₁₀) (c := c₁₀) (d := d₁₀) (x := g₁ t₁)
        hs₁_pos.ne'
      exact ⟨by rw [hm.2]; exact div_ne_zero (hmobG₁₀ t₁ ht₁).1 hs₁_pos.ne',
        (hmobG₁₀ t₁ ht₁).2.trans hm.1.symm⟩
  have hmobG₂ : ∀ t₂ ∈ J₂, c₁ * g₂ t₂ + d₁ ≠ 0 ∧ ghat₂ t₂ = mobius a₁ b₁ c₁ d₁ (g₂ t₂) :=
    fun t₂ ht₂ ↦ by
      have hm := mobius_rescaled (a := a₁₀) (b := b₁₀) (c := c₁₀) (d := d₁₀) (x := g₂ t₂)
        hs₁_pos.ne'
      exact ⟨by rw [hm.2]; exact div_ne_zero (hmobG₂₀ t₂ ht₂).1 hs₁_pos.ne',
        (hmobG₂₀ t₂ ht₂).2.trans hm.1.symm⟩
  have hmobH₁ : ∀ t₁ ∈ J₁, c₂ * h₁ t₁ + d₂ ≠ 0 ∧ hhat₁ t₁ = mobius a₂ b₂ c₂ d₂ (h₁ t₁) :=
    fun t₁ ht₁ ↦ by
      have hm := mobius_rescaled (a := a₂₀) (b := b₂₀) (c := c₂₀) (d := d₂₀) (x := h₁ t₁)
        hs₂_pos.ne'
      exact ⟨by rw [hm.2]; exact div_ne_zero (hmobH₁₀ t₁ ht₁).1 hs₂_pos.ne',
        (hmobH₁₀ t₁ ht₁).2.trans hm.1.symm⟩
  have hmobH₂ : ∀ t₂ ∈ J₂, c₂ * h₂ t₂ + d₂ ≠ 0 ∧ hhat₂ t₂ = mobius a₂ b₂ c₂ d₂ (h₂ t₂) :=
    fun t₂ ht₂ ↦ by
      have hm := mobius_rescaled (a := a₂₀) (b := b₂₀) (c := c₂₀) (d := d₂₀) (x := h₂ t₂)
        hs₂_pos.ne'
      exact ⟨by rw [hm.2]; exact div_ne_zero (hmobH₂₀ t₂ ht₂).1 hs₂_pos.ne',
        (hmobH₂₀ t₂ ht₂).2.trans hm.1.symm⟩
  have htyp_split : HasTypeAt (isoSplitting α₁ α₂) p₀ t := by
    have h1 : HasTypeAt (fun q ↦ A₀ *ᵥ x q) p₀ t := by
      simpa [r42Affine_def] using (hasTypeAt_r42Affine hA₀.1.1 0 hD (hx.of_le (by simp))
        hp₀ t).mpr ht
    exact (hasTypeAt_congr hU_open (heq_on.mono hU_I) hp₀_U t).mp h1
  have htyp_split_hat : HasTypeAt (isoSplitting αhat₁ αhat₂) p₀ t := by
    have h1 : HasTypeAt (fun q ↦ Ahat₀ *ᵥ xhat q) p₀ t := by
      simpa [r42Affine_def] using (hasTypeAt_r42Affine hAhat₀.1.1 0 hDhat
        (hxhat.of_le (by simp)) hp₀_hat t).mpr ht_hat
    exact (hasTypeAt_congr hU_open (heq_on_hat.mono hU_Ihat) hp₀_U t).mp h1
  have hsame_sign :
      (0 < deriv g₁ t₁₀ * deriv h₁ t₁₀ ∧ 0 < deriv ghat₁ t₁₀ * deriv hhat₁ t₁₀) ∨
        (deriv g₁ t₁₀ * deriv h₁ t₁₀ < 0 ∧ deriv ghat₁ t₁₀ * deriv hhat₁ t₁₀ < 0) := by
    have ht1 := htypes p₀ (hU_I hp₀_U)
    have ht2 := htypes_hat p₀ (hU_Ihat hp₀_U)
    cases t
    · exact Or.inl ⟨(ht1.1.mp htyp_split).1, (ht2.1.mp htyp_split_hat).1⟩
    · exact Or.inr ⟨(ht1.2.1.mp htyp_split).1, (ht2.2.1.mp htyp_split_hat).1⟩
    · exact Or.inl ⟨(ht1.2.2.mp htyp_split).1, (ht2.2.2.mp htyp_split_hat).1⟩
  have hdet_prod : (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) = 1 := by
    have hg_ev : ghat₁ =ᶠ[𝓝 t₁₀] fun s ↦ mobius a₁ b₁ c₁ d₁ (g₁ s) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₁₀_J₁) fun s hs ↦ (hmobG₁ s hs).2
    have hh_ev : hhat₁ =ᶠ[𝓝 t₁₀] fun s ↦ mobius a₂ b₂ c₂ d₂ (h₁ s) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₁₀_J₁) fun s hs ↦ (hmobH₁ s hs).2
    have hdg : deriv ghat₁ t₁₀ =
        (a₁ * d₁ - b₁ * c₁) * deriv g₁ t₁₀ / (c₁ * g₁ t₁₀ + d₁) ^ 2 := by
      rw [hg_ev.deriv_eq]
      exact deriv_mobius ((hquad_J.1.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds ht₁₀_J₁)) (hmobG₁ t₁₀ ht₁₀_J₁).1
    have hdh : deriv hhat₁ t₁₀ =
        (a₂ * d₂ - b₂ * c₂) * deriv h₁ t₁₀ / (c₂ * h₁ t₁₀ + d₂) ^ 2 := by
      rw [hh_ev.deriv_eq]
      exact deriv_mobius ((hquad_J.2.1.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds ht₁₀_J₁)) (hmobH₁ t₁₀ ht₁₀_J₁).1
    have hprod_eq : deriv ghat₁ t₁₀ * deriv hhat₁ t₁₀ =
        ((a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂)) * (deriv g₁ t₁₀ * deriv h₁ t₁₀) /
          ((c₁ * g₁ t₁₀ + d₁) * (c₂ * h₁ t₁₀ + d₂)) ^ 2 := by
      rw [hdg, hdh, div_mul_div_comm, ← mul_pow]
      ring
    have hden_pos : 0 < ((c₁ * g₁ t₁₀ + d₁) * (c₂ * h₁ t₁₀ + d₂)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (hmobG₁ t₁₀ ht₁₀_J₁).1 (hmobH₁ t₁₀ ht₁₀_J₁).1)
    rcases hdet₁ with h1 | h1 <;> rcases hdet₂ with h2 | h2
    · rw [h1, h2, mul_one]
    · exfalso
      rw [h1, h2] at hprod_eq
      rcases hsame_sign with ⟨hp1, hp2⟩ | ⟨hn1, hn2⟩
      · have hneg : deriv ghat₁ t₁₀ * deriv hhat₁ t₁₀ < 0 := by
          rw [hprod_eq]
          exact div_neg_of_neg_of_pos (by linarith) hden_pos
        linarith
      · have hpos : 0 < deriv ghat₁ t₁₀ * deriv hhat₁ t₁₀ := by
          rw [hprod_eq]
          exact div_pos (by linarith) hden_pos
        linarith
    · exfalso
      rw [h1, h2] at hprod_eq
      rcases hsame_sign with ⟨hp1, hp2⟩ | ⟨hn1, hn2⟩
      · have hneg : deriv ghat₁ t₁₀ * deriv hhat₁ t₁₀ < 0 := by
          rw [hprod_eq]
          exact div_neg_of_neg_of_pos (by linarith) hden_pos
        linarith
      · have hpos : 0 < deriv ghat₁ t₁₀ * deriv hhat₁ t₁₀ := by
          rw [hprod_eq]
          exact div_pos (by linarith) hden_pos
        linarith
    · rw [h1, h2]; norm_num
  let A_mob : Matrix (Fin 4) (Fin 4) ℝ :=
    spinorActionMatrix (mobiusLeftMat a₁ b₁ c₁ d₁) (mobiusRightMat a₂ b₂ c₂ d₂)
  have hA_mob : IsSO22 A_mob := isSO22_spinorActionMatrix <| by
    simp only [det_mobiusLeftMat, det_mobiusRightMat]
    exact hdet_prod
  obtain ⟨ε₁, hε₁, hder₁⟩ := weierstrassNatNullDeriv_mobius_curve isOpen_Ioo isPreconnected_Ioo
    ht₁₀_J₁ hquad_J.1 hquad_J.2.1 hquad_J.2.2.2.2.1 hω₁ hωhat₁
    (fun s hs ↦ hrep₁ s (hJ₁_I₁ hs)) (fun s hs ↦ hrep_hat₁ s (hJ₁_Ihat₁ hs)) hdet_prod hmobG₁
    hmobH₁
  obtain ⟨ε₂, hε₂, hder₂⟩ := weierstrassNatNullDeriv_mobius_curve isOpen_Ioo isPreconnected_Ioo
    ht₂₀_J₂ hquad_J.2.2.1 hquad_J.2.2.2.1 hquad_J.2.2.2.2.2.1 hω₂ hωhat₂
    (fun s hs ↦ hrep₂ s (hJ₂_I₂ hs)) (fun s hs ↦ hrep_hat₂ s (hJ₂_Ihat₂ hs)) hdet_prod hmobG₂
    hmobH₂
  have hε_eq : ε₁ = ε₂ := by
    have hd₁ : DifferentiableAt ℝ α₁ (p₀.1 + p₀.2) :=
      ((hα₁.mono hJ₁_I₁).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds ht₁₀_J₁)
    have hd₂ : DifferentiableAt ℝ α₂ (p₀.1 - p₀.2) :=
      ((hα₂.mono hJ₂_I₂).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds ht₂₀_J₂)
    have hdhat₁ : DifferentiableAt ℝ αhat₁ (p₀.1 + p₀.2) :=
      ((hαhat₁.mono hJ₁_Ihat₁).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds ht₁₀_J₁)
    have hdhat₂ : DifferentiableAt ℝ αhat₂ (p₀.1 - p₀.2) :=
      ((hαhat₂.mono hJ₂_Ihat₂).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds ht₂₀_J₂)
    have hn₁ : r42Quad (deriv α₁ (p₀.1 + p₀.2)) = 0 := by
      rw [hrep₁ _ (hJ₁_I₁ ht₁₀_J₁), weierstrassNatNullDeriv_def, r42Quad_weierstrassNullDeriv]
    have hn₂ : r42Quad (deriv α₂ (p₀.1 - p₀.2)) = 0 := by
      rw [hrep₂ _ (hJ₂_I₂ ht₂₀_J₂), weierstrassNatNullDeriv_def, r42Quad_weierstrassNullDeriv]
    have hnhat₁ : r42Quad (deriv αhat₁ (p₀.1 + p₀.2)) = 0 := by
      rw [hrep_hat₁ _ (hJ₁_Ihat₁ ht₁₀_J₁), weierstrassNatNullDeriv_def,
        r42Quad_weierstrassNullDeriv]
    have hnhat₂ : r42Quad (deriv αhat₂ (p₀.1 - p₀.2)) = 0 := by
      rw [hrep_hat₂ _ (hJ₂_Ihat₂ ht₂₀_J₂), weierstrassNatNullDeriv_def,
        r42Quad_weierstrassNullDeriv]
    have hE_rel : coeffE (isoSplitting αhat₁ αhat₂) p₀ =
        (ε₁ * ε₂) * coeffE (isoSplitting α₁ α₂) p₀ := by
      rcases p₀ with ⟨u₀, v₀⟩
      rw [coeffE_isoSplitting_of_null hdhat₁ hdhat₂ hnhat₁ hnhat₂,
        coeffE_isoSplitting_of_null hd₁ hd₂ hn₁ hn₂,
        hder₁ (u₀ + v₀) ht₁₀_J₁, hder₂ (u₀ - v₀) ht₂₀_J₂,
        r42Inner_smul_left, r42Inner_smul_right, hA_mob.1 _ _]
      ring
    have hprod_pos : 0 < (ε₁ * ε₂) * (δ * coeffE (isoSplitting α₁ α₂) p₀) := by
      have h1 := hsign_split_hat p₀ hp₀_U
      rw [hE_rel] at h1
      linarith
    have hε_prod_pos : 0 < ε₁ * ε₂ :=
      pos_of_mul_pos_left hprod_pos (hsign_split p₀ hp₀_U).le
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · rfl
    · norm_num at hε_prod_pos
    · norm_num at hε_prod_pos
    · rfl
  subst hε_eq
  let A₁ : Matrix (Fin 4) (Fin 4) ℝ := if ε₁ = 1 then A_mob else (-1) * A_mob
  have hA₁ : IsSO22 A₁ := by
    dsimp only [A₁]
    split_ifs
    · exact hA_mob
    · exact isSO22_neg_one.mul hA_mob
  have hder₁' : ∀ t₁ ∈ J₁, deriv αhat₁ t₁ = A₁ *ᵥ deriv α₁ t₁ := fun t₁ ht₁ ↦ by
    have h := hder₁ t₁ ht₁
    rcases hε₁ with rfl | rfl
    · have hA1 : A₁ = A_mob := by simp [A₁]
      rw [hA1]
      simpa using h
    · have hA1 : A₁ = (-1) * A_mob := by
        dsimp only [A₁]
        split_ifs with h1
        · exact absurd h1 (by norm_num)
        · rfl
      rw [hA1, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
      simpa using h
  have hder₂' : ∀ t₂ ∈ J₂, deriv αhat₂ t₂ = A₁ *ᵥ deriv α₂ t₂ := fun t₂ ht₂ ↦ by
    have h := hder₂ t₂ ht₂
    rcases hε₁ with rfl | rfl
    · have hA1 : A₁ = A_mob := by simp [A₁]
      rw [hA1]
      simpa using h
    · have hA1 : A₁ = (-1) * A_mob := by
        dsimp only [A₁]
        split_ifs with h1
        · exact absurd h1 (by norm_num)
        · rfl
      rw [hA1, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
      simpa using h
  obtain ⟨v₁, hv₁⟩ := exists_affine_motion_of_deriv_eq_on isOpen_Ioo isPreconnected_Ioo
    ((hα₁.mono hJ₁_I₁).differentiableOn (by simp))
    ((hαhat₁.mono hJ₁_Ihat₁).differentiableOn (by simp)) hder₁'
  obtain ⟨v₂, hv₂⟩ := exists_affine_motion_of_deriv_eq_on isOpen_Ioo isPreconnected_Ioo
    ((hα₂.mono hJ₂_I₂).differentiableOn (by simp))
    ((hαhat₂.mono hJ₂_Ihat₂).differentiableOn (by simp)) hder₂'
  refine ⟨U, hU_sub, hU_open, hU_conn, hp₀_U, Ahat₀⁻¹ * A₁ * A₀,
    Ahat₀⁻¹ *ᵥ ((2⁻¹ : ℝ) • (v₁ + v₂)), (hAhat₀.1.inv.mul hA₁).mul hA₀.1, fun p hp ↦ ?_⟩
  have hsplit_eq : isoSplitting αhat₁ αhat₂ p =
      A₁ *ᵥ isoSplitting α₁ α₂ p + (2⁻¹ : ℝ) • (v₁ + v₂) := by
    rw [isoSplitting_def, isoSplitting_def, hv₁ (p.1 + p.2) hp.1, hv₂ (p.1 - p.2) hp.2,
      Matrix.mulVec_smul, Matrix.mulVec_add]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have heq₁ : A₀ *ᵥ x p = isoSplitting α₁ α₂ p := heq_on (hU_I hp)
  have heq₂ : Ahat₀ *ᵥ xhat p = isoSplitting αhat₁ αhat₂ p := heq_on_hat (hU_Ihat hp)
  have hlinv : Ahat₀⁻¹ *ᵥ (Ahat₀ *ᵥ xhat p) = xhat p := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAhat₀.1.1.isUnit_det, Matrix.one_mulVec]
  rw [r42Affine_def, ← hlinv, heq₂, hsplit_eq, ← heq₁, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end LocalCongruence

/-! ### 2. Theorem 4.2 Converse and Full Combined Statement -/

section Theorem42

private lemma r42Quad_second_deriv_nat {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {α : ℝ → Fin 4 → ℝ} {g h : ℝ → ℝ} {ω₀ : ℝ}
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hgh' : ∀ t ∈ I, deriv g t * deriv h t ≠ 0) (hω : ω₀ = 1 ∨ ω₀ = -1)
    (hrep : ∀ t ∈ I, deriv α t = weierstrassNatNullDeriv ω₀ g h t) {t : ℝ} (ht : t ∈ I) :
    r42Quad (deriv (deriv α) t) = if 0 < deriv g t * deriv h t then 1 else -1 := by
  let f : ℝ → ℝ := fun s ↦ weierstrassNatF ω₀ (deriv g s) (deriv h s)
  have hf : ContDiffOn ℝ ∞ f I := contDiffOn_weierstrassNatF hI hIc hg hh hgh' ω₀
  have hq := r42Quad_second_deriv_weierstrassNullDeriv
    (Filter.Eventually.mono (hI.mem_nhds ht) hrep)
    ((hf.differentiableOn (by simp)).differentiableAt (hI.mem_nhds ht))
    ((hg.differentiableOn (by simp)).differentiableAt (hI.mem_nhds ht))
    ((hh.differentiableOn (by simp)).differentiableAt (hI.mem_nhds ht))
  rw [hq, four_mul_weierstrassNatF_sq hω (hgh' t ht)]

private lemma curvatures_of_canWeierstrass_local {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : IsPreconnected I₁) (hI₂ : IsOpen I₂) (hI₂c : IsPreconnected I₂)
    {α₁ α₂ : ℝ → Fin 4 → ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {ω₁ ω₂ δ : ℝ}
    (hα₁ : ContDiffOn ℝ ∞ α₁ I₁) (hα₂ : ContDiffOn ℝ ∞ α₂ I₂)
    (hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂)
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1) (hδ : δ = 1 ∨ δ = -1)
    (hrep₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁)
    (hrep₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂)
    (hsign : ∀ p ∈ isotropDiamond I₁ I₂, 0 < δ * coeffE (isoSplitting α₁ α₂) p) :
    (∀ p ∈ isotropDiamond I₁ I₂,
      gaussCurvature (isoSplitting α₁ α₂) p =
        liouvilleToNatK δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
          (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2)) ∧
      normalCurvature (isoSplitting α₁ α₂) p =
        liouvilleToNatKappa δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
          (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2))) := by
  intro p hp
  exact ⟨gaussCurvature_isoSplitting_eq_liouvilleToNatK hI₁ hI₁c hI₂ hI₂c hα₁ hα₂ hquad hω₁ hω₂
      hδ hrep₁ hrep₂ hp.1 hp.2 (hsign p hp),
    normalCurvature_isoSplitting_eq_liouvilleToNatKappa hI₁ hI₁c hI₂ hI₂c hα₁ hα₂ hquad hω₁ hω₂
      hδ hrep₁ hrep₂ hp.1 hp.2 (hsign p hp)⟩

/-- Local converse existence and uniqueness when `K² - κ² > 0`: around any point `p₀ ∈ D` of a
solution `(K, κ)` to `IsNaturalSystemSolutionOn K κ δ D` with `0 < K p₀ ^ 2 - κ p₀ ^ 2`, there
exist an open preconnected neighborhood `U ⊆ D` of `p₀` and minimal Lorentz surfaces `x₁` (Type I)
and `x₂` (Type II) in canonical isothermal coordinates realizing `(K, κ)` on `U`, each unique up to
proper `SO(2,2,ℝ)` affine motions. -/
theorem exists_typeI_and_typeII_of_naturalSystem {K κ : ℝ × ℝ → ℝ} {δ : ℝ} {D : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} (hsol : IsNaturalSystemSolutionOn K κ δ D) (hp₀ : p₀ ∈ D)
    (hdisc : 0 < K p₀ ^ 2 - κ p₀ ^ 2) :
    ∃ U ⊆ D, IsOpen U ∧ IsPreconnected U ∧ p₀ ∈ U ∧
      ∃ x₁ x₂ : ℝ × ℝ → Fin 4 → ℝ,
        (ContDiffOn ℝ ∞ x₁ U ∧ IsMinimalSurfaceOn x₁ U ∧
          (∀ p ∈ U, IsCanonicalIsothermalAt x₁ p ∧ IsFirstTypeAt x₁ p ∧
            0 < δ * coeffE x₁ p ∧ gaussCurvature x₁ p = K p ∧ normalCurvature x₁ p = κ p) ∧
          (∀ (y : ℝ × ℝ → Fin 4 → ℝ) (V : Set (ℝ × ℝ)), IsOpen V → p₀ ∈ V →
            ContDiffOn ℝ ∞ y V → IsMinimalSurfaceOn y V →
            (∀ p ∈ V, IsCanonicalIsothermalAt y p) → IsFirstTypeAt y p₀ →
            (∀ p ∈ U ∩ V, gaussCurvature y p = K p ∧ normalCurvature y p = κ p) →
            ∃ W ⊆ U ∩ V, IsOpen W ∧ IsPreconnected W ∧ p₀ ∈ W ∧
              ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ),
                IsSO22 A ∧ ∀ p ∈ W, y p = r42Affine A b (x₁ p))) ∧
        (ContDiffOn ℝ ∞ x₂ U ∧ IsMinimalSurfaceOn x₂ U ∧
          (∀ p ∈ U, IsCanonicalIsothermalAt x₂ p ∧ IsSecondTypeAt x₂ p ∧
            0 < δ * coeffE x₂ p ∧ gaussCurvature x₂ p = K p ∧ normalCurvature x₂ p = κ p) ∧
          (∀ (y : ℝ × ℝ → Fin 4 → ℝ) (V : Set (ℝ × ℝ)), IsOpen V → p₀ ∈ V →
            ContDiffOn ℝ ∞ y V → IsMinimalSurfaceOn y V →
            (∀ p ∈ V, IsCanonicalIsothermalAt y p) → IsSecondTypeAt y p₀ →
            (∀ p ∈ U ∩ V, gaussCurvature y p = K p ∧ normalCurvature y p = κ p) →
            ∃ W ⊆ U ∩ V, IsOpen W ∧ IsPreconnected W ∧ p₀ ∈ W ∧
              ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ),
                IsSO22 A ∧ ∀ p ∈ W, y p = r42Affine A b (x₂ p))) := by
  have hδ : δ = 1 ∨ δ = -1 := hsol.2.2.2.1
  obtain ⟨r, hr, hdiam_sub, g₁, h₁, g₂, h₂, hg₁, hh₁, hg₂, hh₂, hgh₁_pos, hgh₂_ne, hsep, _, hKκ⟩ :=
    exists_local_quadruple_of_naturalSystem hsol hp₀
  let J₁ : Set ℝ := Set.Ioo (p₀.1 + p₀.2 - r) (p₀.1 + p₀.2 + r)
  let J₂ : Set ℝ := Set.Ioo (p₀.1 - p₀.2 - r) (p₀.1 - p₀.2 + r)
  let U : Set (ℝ × ℝ) := isotropDiamond J₁ J₂
  have ht₁₀ : p₀.1 + p₀.2 ∈ J₁ := ⟨by linarith, by linarith⟩
  have ht₂₀ : p₀.1 - p₀.2 ∈ J₂ := ⟨by linarith, by linarith⟩
  have hp₀_U : p₀ ∈ U := ⟨ht₁₀, ht₂₀⟩
  have hU_open : IsOpen U := isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo
  have hU_conn : IsPreconnected U :=
    isPreconnected_isotropDiamond isPreconnected_Ioo isPreconnected_Ioo
  have hgh₂_pos : ∀ t₂ ∈ J₂, 0 < deriv g₂ t₂ * deriv h₂ t₂ := by
    have hprod₀_pos : 0 < liouvilleFrac g₁ g₂ (p₀.1 + p₀.2) (p₀.1 - p₀.2) *
        liouvilleFrac h₁ h₂ (p₀.1 + p₀.2) (p₀.1 - p₀.2) := by
      rw [← (liouvilleToNat_sq_sub hδ _ _).2.2.1, ← (hKκ p₀ hp₀_U).1, ← (hKκ p₀ hp₀_U).2]
      exact hdisc
    have hfrac_id : liouvilleFrac g₁ g₂ (p₀.1 + p₀.2) (p₀.1 - p₀.2) *
          liouvilleFrac h₁ h₂ (p₀.1 + p₀.2) (p₀.1 - p₀.2) =
        ((deriv g₁ (p₀.1 + p₀.2) * deriv h₁ (p₀.1 + p₀.2)) *
          (deriv g₂ (p₀.1 - p₀.2) * deriv h₂ (p₀.1 - p₀.2))) /
          ((g₁ (p₀.1 + p₀.2) - g₂ (p₀.1 - p₀.2)) * (h₁ (p₀.1 + p₀.2) - h₂ (p₀.1 - p₀.2))) ^ 2 := by
      rw [liouvilleFrac_def, liouvilleFrac_def, div_mul_div_comm, ← mul_pow]
      ring
    have hden_pos : 0 < ((g₁ (p₀.1 + p₀.2) - g₂ (p₀.1 - p₀.2)) *
        (h₁ (p₀.1 + p₀.2) - h₂ (p₀.1 - p₀.2))) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hsep _ ht₁₀ _ ht₂₀).1)
        (sub_ne_zero.mpr (hsep _ ht₁₀ _ ht₂₀).2))
    rw [hfrac_id, div_pos_iff_of_pos_right hden_pos] at hprod₀_pos
    have h10_pos : 0 < deriv g₁ (p₀.1 + p₀.2) * deriv h₁ (p₀.1 + p₀.2) :=
      mul_pos (hgh₁_pos _ ht₁₀).1 (hgh₁_pos _ ht₁₀).2
    have h20_pos : 0 < deriv g₂ (p₀.1 - p₀.2) * deriv h₂ (p₀.1 - p₀.2) :=
      pos_of_mul_pos_right hprod₀_pos h10_pos.le
    have hcont2 : ContinuousOn (fun t₂ ↦ deriv g₂ t₂ * deriv h₂ t₂) J₂ :=
      (hg₂.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mul
        (hh₂.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp))
    have hne2 : ∀ t₂ ∈ J₂, deriv g₂ t₂ * deriv h₂ t₂ ≠ 0 :=
      fun t₂ ht₂ ↦ mul_ne_zero (hgh₂_ne t₂ ht₂).1 (hgh₂_ne t₂ ht₂).2
    exact (const_sign_on_preconnected isPreconnected_Ioo hcont2 hne2 ht₂₀).1 h20_pos
  have hquad₁ : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ J₁ J₂ :=
    ⟨hg₁, hh₁, hg₂, hh₂, fun t₁ ht₁ ↦ (mul_pos (hgh₁_pos t₁ ht₁).1 (hgh₁_pos t₁ ht₁).2).ne',
      fun t₂ ht₂ ↦ (hgh₂_pos t₂ ht₂).ne', hsep⟩
  have hord₁ : ∀ t₁ ∈ J₁, ∀ t₂ ∈ J₂,
      deriv g₁ t₁ * deriv h₁ t₁ < 0 → deriv g₂ t₂ * deriv h₂ t₂ < 0 := fun t₁ ht₁ _ _ hneg ↦
    absurd (mul_pos (hgh₁_pos t₁ ht₁).1 (hgh₁_pos t₁ ht₁).2) hneg.not_gt
  obtain ⟨ω₁₁, ω₂₁, α₁₁, α₂₁, hω₁₁, hω₂₁, hα₁₁, hα₂₁, _, hmin₁, hprop₁, hrep₁₁, hrep₂₁⟩ :=
    exists_minimalSurface_of_canWeierstrass isOpen_Ioo isPreconnected_Ioo ⟨_, ht₁₀⟩
      isOpen_Ioo isPreconnected_Ioo ⟨_, ht₂₀⟩ hquad₁ hord₁ hδ
  let x₁ := isoSplitting α₁₁ α₂₁
  have hcurv₁ := curvatures_of_canWeierstrass_local isOpen_Ioo isPreconnected_Ioo isOpen_Ioo
    isPreconnected_Ioo hα₁₁ hα₂₁ hquad₁ hω₁₁ hω₂₁ hδ hrep₁₁ hrep₂₁ fun p hp ↦ (hprop₁ p hp).2.2
  have htype₁ : ∀ p ∈ U, IsFirstTypeAt x₁ p := fun p hp ↦ by
    rcases p with ⟨u, v⟩
    have hc₁ : ContDiffAt ℝ 2 α₁₁ (u + v) :=
      (hα₁₁.of_le (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hp.1)
    have hc₂ : ContDiffAt ℝ 2 α₂₁ (u - v) :=
      (hα₂₁.of_le (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hp.2)
    have ht₁ : u + v ∈ J₁ := hp.1
    have ht₂ : u - v ∈ J₂ := hp.2
    dsimp only [x₁]
    rw [isFirstTypeAt_isoSplitting_iff hc₁ hc₂,
      r42Quad_second_deriv_nat isOpen_Ioo isPreconnected_Ioo hg₁ hh₁ hquad₁.2.2.2.2.1 hω₁₁ hrep₁₁
        ht₁,
      r42Quad_second_deriv_nat isOpen_Ioo isPreconnected_Ioo hg₂ hh₂ hquad₁.2.2.2.2.2.1 hω₂₁ hrep₂₁
        ht₂,
      ite_eq_left_iff.mpr fun hn ↦ absurd (mul_pos (hgh₁_pos _ ht₁).1 (hgh₁_pos _ ht₁).2) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd (hgh₂_pos _ ht₂) hn]
    norm_num
  let nh₁ : ℝ → ℝ := fun t ↦ -h₁ t
  let nh₂ : ℝ → ℝ := fun t ↦ -h₂ t
  have hdn1 : ∀ t₁ ∈ J₁, deriv nh₁ t₁ = -deriv h₁ t₁ := fun t₁ _ ↦ deriv.neg
  have hdn2 : ∀ t₂ ∈ J₂, deriv nh₂ t₂ = -deriv h₂ t₂ := fun t₂ _ ↦ deriv.neg
  have hquad₂ : IsCanWeierstrassQuad g₁ nh₁ g₂ nh₂ J₁ J₂ := by
    refine ⟨hg₁, hh₁.neg, hg₂, hh₂.neg, fun t₁ ht₁ ↦ ?_, fun t₂ ht₂ ↦ ?_,
      fun t₁ ht₁ t₂ ht₂ ↦ ⟨(hsep t₁ ht₁ t₂ ht₂).1, fun h0 ↦ (hsep t₁ ht₁ t₂ ht₂).2 (by linarith)⟩⟩
    · rw [hdn1 t₁ ht₁, mul_neg]
      exact neg_ne_zero.mpr (mul_pos (hgh₁_pos t₁ ht₁).1 (hgh₁_pos t₁ ht₁).2).ne'
    · rw [hdn2 t₂ ht₂, mul_neg]
      exact neg_ne_zero.mpr (hgh₂_pos t₂ ht₂).ne'
  have hord₂ : ∀ t₁ ∈ J₁, ∀ t₂ ∈ J₂,
      deriv g₁ t₁ * deriv nh₁ t₁ < 0 → deriv g₂ t₂ * deriv nh₂ t₂ < 0 := fun _ _ t₂ ht₂ _ ↦ by
    rw [hdn2 t₂ ht₂, mul_neg]
    exact neg_lt_zero.mpr (hgh₂_pos t₂ ht₂)
  obtain ⟨ω₁₂, ω₂₂, α₁₂, α₂₂, hω₁₂, hω₂₂, hα₁₂, hα₂₂, _, hmin₂, hprop₂, hrep₁₂, hrep₂₂⟩ :=
    exists_minimalSurface_of_canWeierstrass isOpen_Ioo isPreconnected_Ioo ⟨_, ht₁₀⟩
      isOpen_Ioo isPreconnected_Ioo ⟨_, ht₂₀⟩ hquad₂ hord₂ hδ
  let x₂ := isoSplitting α₁₂ α₂₂
  have hcurv₂ := curvatures_of_canWeierstrass_local isOpen_Ioo isPreconnected_Ioo isOpen_Ioo
    isPreconnected_Ioo hα₁₂ hα₂₂ hquad₂ hω₁₂ hω₂₂ hδ hrep₁₂ hrep₂₂ fun p hp ↦ (hprop₂ p hp).2.2
  have htype₂ : ∀ p ∈ U, IsSecondTypeAt x₂ p := fun p hp ↦ by
    rcases p with ⟨u, v⟩
    have hc₁ : ContDiffAt ℝ 2 α₁₂ (u + v) :=
      (hα₁₂.of_le (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hp.1)
    have hc₂ : ContDiffAt ℝ 2 α₂₂ (u - v) :=
      (hα₂₂.of_le (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hp.2)
    have ht₁ : u + v ∈ J₁ := hp.1
    have ht₂ : u - v ∈ J₂ := hp.2
    dsimp only [x₂]
    rw [isSecondTypeAt_isoSplitting_iff hc₁ hc₂,
      r42Quad_second_deriv_nat isOpen_Ioo isPreconnected_Ioo hg₁ hh₁.neg hquad₂.2.2.2.2.1 hω₁₂
        hrep₁₂ ht₁,
      r42Quad_second_deriv_nat isOpen_Ioo isPreconnected_Ioo hg₂ hh₂.neg hquad₂.2.2.2.2.2.1 hω₂₂
        hrep₂₂ ht₂,
      hdn1 _ ht₁, hdn2 _ ht₂, mul_neg, mul_neg,
      ite_eq_right_iff.mpr fun hp1 ↦
        absurd (neg_lt_zero.mpr (mul_pos (hgh₁_pos _ ht₁).1 (hgh₁_pos _ ht₁).2)) hp1.not_gt,
      ite_eq_right_iff.mpr fun hp2 ↦ absurd (neg_lt_zero.mpr (hgh₂_pos _ ht₂)) hp2.not_gt]
    norm_num
  have hfrac_neg : ∀ t₁ t₂ : ℝ, liouvilleFrac nh₁ nh₂ t₁ t₂ = liouvilleFrac h₁ h₂ t₁ t₂ :=
    fun t₁ t₂ ↦ by
      rw [liouvilleFrac_def, liouvilleFrac_def]
      dsimp only [nh₁, nh₂]
      rw [show deriv (fun t ↦ -h₁ t) t₁ = -deriv h₁ t₁ from deriv.neg,
        show deriv (fun t ↦ -h₂ t) t₂ = -deriv h₂ t₂ from deriv.neg]
      congr 1 <;> ring
  have hx₁_cd : ContDiffOn ℝ ∞ x₁ U := contDiffOn_isoSplitting hα₁₁ hα₂₁
  have hx₂_cd : ContDiffOn ℝ ∞ x₂ U := contDiffOn_isoSplitting hα₁₂ hα₂₂
  refine ⟨U, hdiam_sub, hU_open, hU_conn, hp₀_U, x₁, x₂, ⟨hx₁_cd, hmin₁, fun p hp ↦ ?_, ?_⟩,
    ⟨hx₂_cd, hmin₂, fun p hp ↦ ?_, ?_⟩⟩
  · exact ⟨(hprop₁ p hp).2.1, htype₁ p hp, (hprop₁ p hp).2.2,
      (hcurv₁ p hp).1.trans (hKκ p hp).1.symm, (hcurv₁ p hp).2.trans (hKκ p hp).2.symm⟩
  · intro y V hV hp₀_V hy hminy hcany htypy heq_y
    exact exists_isSO22_r42Affine_of_eq_curvatures hU_open hV hp₀_U hp₀_V hx₁_cd hy hmin₁
      hminy (fun p hp ↦ (hprop₁ p hp).2.1) hcany (t := .first) (htype₁ p₀ hp₀_U) htypy
      (fun p hp ↦ by
        rw [(hcurv₁ p hp.1).1, ← (hKκ p hp.1).1, (heq_y p hp).1])
      (fun p hp ↦ by
        rw [(hcurv₁ p hp.1).2, ← (hKκ p hp.1).2, (heq_y p hp).2])
  · exact ⟨(hprop₂ p hp).2.1, htype₂ p hp, (hprop₂ p hp).2.2,
      (hcurv₂ p hp).1.trans (by rw [hfrac_neg]; exact (hKκ p hp).1.symm),
      (hcurv₂ p hp).2.trans (by rw [hfrac_neg]; exact (hKκ p hp).2.symm)⟩
  · intro y V hV hp₀_V hy hminy hcany htypy heq_y
    exact exists_isSO22_r42Affine_of_eq_curvatures hU_open hV hp₀_U hp₀_V hx₂_cd hy hmin₂
      hminy (fun p hp ↦ (hprop₂ p hp).2.1) hcany (t := .second) (htype₂ p₀ hp₀_U) htypy
      (fun p hp ↦ by
        rw [(hcurv₂ p hp.1).1, hfrac_neg, ← (hKκ p hp.1).1, (heq_y p hp).1])
      (fun p hp ↦ by
        rw [(hcurv₂ p hp.1).2, hfrac_neg, ← (hKκ p hp.1).2, (heq_y p hp).2])

/-- Local converse existence and uniqueness when `K² - κ² < 0`: around any point `p₀ ∈ D` of a
solution `(K, κ)` to `IsNaturalSystemSolutionOn K κ δ D` with `K p₀ ^ 2 - κ p₀ ^ 2 < 0`, there
exist an open preconnected neighborhood `U ⊆ D` of `p₀` and a minimal Lorentz surface `x₃` of third
type in canonical isothermal coordinates realizing `(K, κ)` on `U`, unique up to proper `SO(2,2,ℝ)`
affine motions. -/
theorem exists_typeIII_of_naturalSystem {K κ : ℝ × ℝ → ℝ} {δ : ℝ} {D : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} (hsol : IsNaturalSystemSolutionOn K κ δ D) (hp₀ : p₀ ∈ D)
    (hdisc : K p₀ ^ 2 - κ p₀ ^ 2 < 0) :
    ∃ U ⊆ D, IsOpen U ∧ IsPreconnected U ∧ p₀ ∈ U ∧
      ∃ x₃ : ℝ × ℝ → Fin 4 → ℝ,
        ContDiffOn ℝ ∞ x₃ U ∧ IsMinimalSurfaceOn x₃ U ∧
        (∀ p ∈ U, IsCanonicalIsothermalAt x₃ p ∧ IsThirdTypeAt x₃ p ∧
          0 < δ * coeffE x₃ p ∧ gaussCurvature x₃ p = K p ∧ normalCurvature x₃ p = κ p) ∧
        (∀ (y : ℝ × ℝ → Fin 4 → ℝ) (V : Set (ℝ × ℝ)), IsOpen V → p₀ ∈ V →
          ContDiffOn ℝ ∞ y V → IsMinimalSurfaceOn y V →
          (∀ p ∈ V, IsCanonicalIsothermalAt y p) → IsThirdTypeAt y p₀ →
          (∀ p ∈ U ∩ V, gaussCurvature y p = K p ∧ normalCurvature y p = κ p) →
          ∃ W ⊆ U ∩ V, IsOpen W ∧ IsPreconnected W ∧ p₀ ∈ W ∧
            ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ),
              IsSO22 A ∧ ∀ p ∈ W, y p = r42Affine A b (x₃ p)) := by
  have hδ : δ = 1 ∨ δ = -1 := hsol.2.2.2.1
  obtain ⟨r, hr, hdiam_sub, g₁, h₁, g₂, h₂, hg₁, hh₁, hg₂, hh₂, hgh₁_pos, hgh₂_ne, hsep, _, hKκ⟩ :=
    exists_local_quadruple_of_naturalSystem hsol hp₀
  let J₁ : Set ℝ := Set.Ioo (p₀.1 + p₀.2 - r) (p₀.1 + p₀.2 + r)
  let J₂ : Set ℝ := Set.Ioo (p₀.1 - p₀.2 - r) (p₀.1 - p₀.2 + r)
  let U : Set (ℝ × ℝ) := isotropDiamond J₁ J₂
  have ht₁₀ : p₀.1 + p₀.2 ∈ J₁ := ⟨by linarith, by linarith⟩
  have ht₂₀ : p₀.1 - p₀.2 ∈ J₂ := ⟨by linarith, by linarith⟩
  have hp₀_U : p₀ ∈ U := ⟨ht₁₀, ht₂₀⟩
  have hU_open : IsOpen U := isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo
  have hU_conn : IsPreconnected U :=
    isPreconnected_isotropDiamond isPreconnected_Ioo isPreconnected_Ioo
  have hgh₂_neg : ∀ t₂ ∈ J₂, deriv g₂ t₂ * deriv h₂ t₂ < 0 := by
    have hprod₀_neg : liouvilleFrac g₁ g₂ (p₀.1 + p₀.2) (p₀.1 - p₀.2) *
        liouvilleFrac h₁ h₂ (p₀.1 + p₀.2) (p₀.1 - p₀.2) < 0 := by
      rw [← (liouvilleToNat_sq_sub hδ _ _).2.2.2.1, ← (hKκ p₀ hp₀_U).1, ← (hKκ p₀ hp₀_U).2]
      exact hdisc
    have hfrac_id : liouvilleFrac g₁ g₂ (p₀.1 + p₀.2) (p₀.1 - p₀.2) *
          liouvilleFrac h₁ h₂ (p₀.1 + p₀.2) (p₀.1 - p₀.2) =
        ((deriv g₁ (p₀.1 + p₀.2) * deriv h₁ (p₀.1 + p₀.2)) *
          (deriv g₂ (p₀.1 - p₀.2) * deriv h₂ (p₀.1 - p₀.2))) /
          ((g₁ (p₀.1 + p₀.2) - g₂ (p₀.1 - p₀.2)) * (h₁ (p₀.1 + p₀.2) - h₂ (p₀.1 - p₀.2))) ^ 2 := by
      rw [liouvilleFrac_def, liouvilleFrac_def, div_mul_div_comm, ← mul_pow]
      ring
    have hden_pos : 0 < ((g₁ (p₀.1 + p₀.2) - g₂ (p₀.1 - p₀.2)) *
        (h₁ (p₀.1 + p₀.2) - h₂ (p₀.1 - p₀.2))) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hsep _ ht₁₀ _ ht₂₀).1)
        (sub_ne_zero.mpr (hsep _ ht₁₀ _ ht₂₀).2))
    rw [hfrac_id, div_neg_iff] at hprod₀_neg
    have hnum_neg : (deriv g₁ (p₀.1 + p₀.2) * deriv h₁ (p₀.1 + p₀.2)) *
        (deriv g₂ (p₀.1 - p₀.2) * deriv h₂ (p₀.1 - p₀.2)) < 0 := by
      rcases hprod₀_neg with ⟨_, h⟩ | ⟨h, _⟩
      · exfalso; exact hden_pos.not_gt h
      · exact h
    have h10_pos : 0 < deriv g₁ (p₀.1 + p₀.2) * deriv h₁ (p₀.1 + p₀.2) :=
      mul_pos (hgh₁_pos _ ht₁₀).1 (hgh₁_pos _ ht₁₀).2
    have h20_neg : deriv g₂ (p₀.1 - p₀.2) * deriv h₂ (p₀.1 - p₀.2) < 0 :=
      neg_of_mul_neg_right hnum_neg h10_pos.le
    have hcont2 : ContinuousOn (fun t₂ ↦ deriv g₂ t₂ * deriv h₂ t₂) J₂ :=
      (hg₂.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mul
        (hh₂.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp))
    have hne2 : ∀ t₂ ∈ J₂, deriv g₂ t₂ * deriv h₂ t₂ ≠ 0 :=
      fun t₂ ht₂ ↦ mul_ne_zero (hgh₂_ne t₂ ht₂).1 (hgh₂_ne t₂ ht₂).2
    exact (const_sign_on_preconnected isPreconnected_Ioo hcont2 hne2 ht₂₀).2 h20_neg
  have hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ J₁ J₂ :=
    ⟨hg₁, hh₁, hg₂, hh₂, fun t₁ ht₁ ↦ (mul_pos (hgh₁_pos t₁ ht₁).1 (hgh₁_pos t₁ ht₁).2).ne',
      fun t₂ ht₂ ↦ (hgh₂_neg t₂ ht₂).ne, hsep⟩
  have hord : ∀ t₁ ∈ J₁, ∀ t₂ ∈ J₂,
      deriv g₁ t₁ * deriv h₁ t₁ < 0 → deriv g₂ t₂ * deriv h₂ t₂ < 0 := fun _ _ t₂ ht₂ _ ↦
    hgh₂_neg t₂ ht₂
  obtain ⟨ω₁, ω₂, α₁, α₂, hω₁, hω₂, hα₁, hα₂, _, hmin, hprop, hrep₁, hrep₂⟩ :=
    exists_minimalSurface_of_canWeierstrass isOpen_Ioo isPreconnected_Ioo ⟨_, ht₁₀⟩
      isOpen_Ioo isPreconnected_Ioo ⟨_, ht₂₀⟩ hquad hord hδ
  let x₃ := isoSplitting α₁ α₂
  have hcurv := curvatures_of_canWeierstrass_local isOpen_Ioo isPreconnected_Ioo isOpen_Ioo
    isPreconnected_Ioo hα₁ hα₂ hquad hω₁ hω₂ hδ hrep₁ hrep₂ fun p hp ↦ (hprop p hp).2.2
  have htype : ∀ p ∈ U, IsThirdTypeAt x₃ p := fun p hp ↦ by
    rcases p with ⟨u, v⟩
    have hc₁ : ContDiffAt ℝ 2 α₁ (u + v) :=
      (hα₁.of_le (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hp.1)
    have hc₂ : ContDiffAt ℝ 2 α₂ (u - v) :=
      (hα₂.of_le (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hp.2)
    have ht₁ : u + v ∈ J₁ := hp.1
    have ht₂ : u - v ∈ J₂ := hp.2
    dsimp only [x₃]
    rw [isThirdTypeAt_isoSplitting_iff hc₁ hc₂,
      r42Quad_second_deriv_nat isOpen_Ioo isPreconnected_Ioo hg₁ hh₁ hquad.2.2.2.2.1 hω₁ hrep₁
        ht₁,
      r42Quad_second_deriv_nat isOpen_Ioo isPreconnected_Ioo hg₂ hh₂ hquad.2.2.2.2.2.1 hω₂ hrep₂
        ht₂,
      ite_eq_left_iff.mpr fun hn ↦ absurd (mul_pos (hgh₁_pos _ ht₁).1 (hgh₁_pos _ ht₁).2) hn,
      ite_eq_right_iff.mpr fun hp2 ↦ absurd (hgh₂_neg _ ht₂) hp2.not_gt]
    norm_num
  have hx₃_cd : ContDiffOn ℝ ∞ x₃ U := contDiffOn_isoSplitting hα₁ hα₂
  refine ⟨U, hdiam_sub, hU_open, hU_conn, hp₀_U, x₃, hx₃_cd, hmin, fun p hp ↦ ?_, ?_⟩
  · exact ⟨(hprop p hp).2.1, htype p hp, (hprop p hp).2.2,
      (hcurv p hp).1.trans (hKκ p hp).1.symm, (hcurv p hp).2.trans (hKκ p hp).2.symm⟩
  · intro y V hV hp₀_V hy hminy hcany htypy heq_y
    exact exists_isSO22_r42Affine_of_eq_curvatures hU_open hV hp₀_U hp₀_V hx₃_cd hy hmin
      hminy (fun p hp ↦ (hprop p hp).2.1) hcany (t := .third) (htype p₀ hp₀_U) htypy
      (fun p hp ↦ by
        rw [(hcurv p hp.1).1, ← (hKκ p hp.1).1, (heq_y p hp).1])
      (fun p hp ↦ by
        rw [(hcurv p hp.1).2, ← (hKκ p hp.1).2, (heq_y p hp).2])

/-- Complete forward, proper-motion invariance, and converse existence-and-uniqueness theorem
characterizing minimal Lorentz surfaces of general type in `ℝ⁴₂` by solutions of
`IsNaturalSystemSolutionOn`. -/
theorem theorem4_2_naturalEquations :
    (∀ {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)},
      IsOpen D → IsPreconnected D → D.Nonempty → ContDiffOn ℝ ∞ x D →
      IsMinimalSurfaceOn x D → (∀ p ∈ D, IsCanonicalIsothermalAt x p) →
      ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ (∀ p ∈ D, 0 < δ * coeffE x p) ∧
        IsNaturalSystemSolutionOn (gaussCurvature x) (normalCurvature x) δ D) ∧
    (∀ {A : Matrix (Fin 4) (Fin 4) ℝ} (b : Fin 4 → ℝ) {x : ℝ × ℝ → Fin 4 → ℝ}
      {D : Set (ℝ × ℝ)} {δ : ℝ},
      IsSO22 A → IsOpen D → ContDiffOn ℝ ∞ x D → IsMinimalSurfaceOn x D →
      (∀ p ∈ D, IsCanonicalIsothermalAt x p) → (δ = 1 ∨ δ = -1) →
      (∀ p ∈ D, 0 < δ * coeffE x p) →
      ContDiffOn ℝ ∞ (fun q ↦ r42Affine A b (x q)) D ∧
      IsMinimalSurfaceOn (fun q ↦ r42Affine A b (x q)) D ∧
      (∀ p ∈ D, IsCanonicalIsothermalAt (fun q ↦ r42Affine A b (x q)) p) ∧
      (∀ p ∈ D, gaussCurvature (fun q ↦ r42Affine A b (x q)) p = gaussCurvature x p ∧
        normalCurvature (fun q ↦ r42Affine A b (x q)) p = normalCurvature x p) ∧
      IsNaturalSystemSolutionOn (gaussCurvature (fun q ↦ r42Affine A b (x q)))
        (normalCurvature (fun q ↦ r42Affine A b (x q))) δ D) ∧
    (∀ {K κ : ℝ × ℝ → ℝ} {δ : ℝ} {D : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ},
      IsNaturalSystemSolutionOn K κ δ D → p₀ ∈ D → 0 < K p₀ ^ 2 - κ p₀ ^ 2 →
      ∃ U ⊆ D, IsOpen U ∧ IsPreconnected U ∧ p₀ ∈ U ∧
        ∃ x₁ x₂ : ℝ × ℝ → Fin 4 → ℝ,
          (ContDiffOn ℝ ∞ x₁ U ∧ IsMinimalSurfaceOn x₁ U ∧
            (∀ p ∈ U, IsCanonicalIsothermalAt x₁ p ∧ IsFirstTypeAt x₁ p ∧
              0 < δ * coeffE x₁ p ∧ gaussCurvature x₁ p = K p ∧ normalCurvature x₁ p = κ p) ∧
            (∀ (y : ℝ × ℝ → Fin 4 → ℝ) (V : Set (ℝ × ℝ)), IsOpen V → p₀ ∈ V →
              ContDiffOn ℝ ∞ y V → IsMinimalSurfaceOn y V →
              (∀ p ∈ V, IsCanonicalIsothermalAt y p) → IsFirstTypeAt y p₀ →
              (∀ p ∈ U ∩ V, gaussCurvature y p = K p ∧ normalCurvature y p = κ p) →
              ∃ W ⊆ U ∩ V, IsOpen W ∧ IsPreconnected W ∧ p₀ ∈ W ∧
                ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ),
                  IsSO22 A ∧ ∀ p ∈ W, y p = r42Affine A b (x₁ p))) ∧
          (ContDiffOn ℝ ∞ x₂ U ∧ IsMinimalSurfaceOn x₂ U ∧
            (∀ p ∈ U, IsCanonicalIsothermalAt x₂ p ∧ IsSecondTypeAt x₂ p ∧
              0 < δ * coeffE x₂ p ∧ gaussCurvature x₂ p = K p ∧ normalCurvature x₂ p = κ p) ∧
            (∀ (y : ℝ × ℝ → Fin 4 → ℝ) (V : Set (ℝ × ℝ)), IsOpen V → p₀ ∈ V →
              ContDiffOn ℝ ∞ y V → IsMinimalSurfaceOn y V →
              (∀ p ∈ V, IsCanonicalIsothermalAt y p) → IsSecondTypeAt y p₀ →
              (∀ p ∈ U ∩ V, gaussCurvature y p = K p ∧ normalCurvature y p = κ p) →
              ∃ W ⊆ U ∩ V, IsOpen W ∧ IsPreconnected W ∧ p₀ ∈ W ∧
                ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ),
                  IsSO22 A ∧ ∀ p ∈ W, y p = r42Affine A b (x₂ p)))) ∧
    (∀ {K κ : ℝ × ℝ → ℝ} {δ : ℝ} {D : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ},
      IsNaturalSystemSolutionOn K κ δ D → p₀ ∈ D → K p₀ ^ 2 - κ p₀ ^ 2 < 0 →
      ∃ U ⊆ D, IsOpen U ∧ IsPreconnected U ∧ p₀ ∈ U ∧
        ∃ x₃ : ℝ × ℝ → Fin 4 → ℝ,
          ContDiffOn ℝ ∞ x₃ U ∧ IsMinimalSurfaceOn x₃ U ∧
          (∀ p ∈ U, IsCanonicalIsothermalAt x₃ p ∧ IsThirdTypeAt x₃ p ∧
            0 < δ * coeffE x₃ p ∧ gaussCurvature x₃ p = K p ∧ normalCurvature x₃ p = κ p) ∧
          (∀ (y : ℝ × ℝ → Fin 4 → ℝ) (V : Set (ℝ × ℝ)), IsOpen V → p₀ ∈ V →
            ContDiffOn ℝ ∞ y V → IsMinimalSurfaceOn y V →
            (∀ p ∈ V, IsCanonicalIsothermalAt y p) → IsThirdTypeAt y p₀ →
            (∀ p ∈ U ∩ V, gaussCurvature y p = K p ∧ normalCurvature y p = κ p) →
            ∃ W ⊆ U ∩ V, IsOpen W ∧ IsPreconnected W ∧ p₀ ∈ W ∧
              ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ),
                IsSO22 A ∧ ∀ p ∈ W, y p = r42Affine A b (x₃ p))) :=
  ⟨fun hD hDc hDne hx hmin hcan ↦
      exists_delta_naturalSystem_of_canonicalMinimalSurface hD hDc hDne hx hmin hcan,
    fun {_A} b {_x} {_D} {_δ} hA hD hx hmin hcan hδ hsign ↦
      naturalSystem_r42Affine_of_isSO22 hA b hD hx hmin hcan hδ hsign,
    fun hsol hp₀ hdisc ↦ exists_typeI_and_typeII_of_naturalSystem hsol hp₀ hdisc,
    fun hsol hp₀ hdisc ↦ exists_typeIII_of_naturalSystem hsol hp₀ hdisc⟩

end Theorem42

end Papers.arxiv_2108_00585

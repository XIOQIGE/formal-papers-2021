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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.CylinderMonotonicity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Nullcline Criteria for Assumption `(e)` on Finite Cylinders

This module formalizes Section 3.3 of Kiessling, Ling, and Tahvildar-Zadeh (2022),
`arXiv:2112.00073`:

1. **Nullcline sets on `[x_-, x_+] × S¹`**: `nullclineSet` (`Γ`), `nullclineHorizSet` (`𝒜`, where
   `∂_x g_μ = 0`), and `nullclineVertSet` (`ℬ`, where `∂_y g_μ = 0`).
2. **Verification criterion for assumption `(e)`**: `thm_verification_of_e` (Theorem 3.5,
   `\label{verification of (e) thm}`), showing that if the boundary equilibria do not lie in `ℬ`
   (already encoded in `HasCylinderEquilibria`) and `𝒜 ∪ ℬ` is finite for each `μ ∈ I`, then
   every non-boundary trajectory along `xFlow` has single equilibrium `α`- and `ω`-limits.

## Main declarations

* `nullclineSet`, `nullclineHorizSet`, `nullclineVertSet`.
* `mem_nullclineSet_iff_of_coe`, `mem_nullclineHorizSet_iff_of_coe`,
  `mem_nullclineVertSet_iff_of_coe`, `not_mem_nullclineVertSet_of_deriv_ne_zero`.
* `thm_verification_of_e`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.3:
  Theorem `\label{verification of (e) thm}` (Thm. 3.5).
-/

@[expose] public section

open Filter Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Nullcline Sets on the Finite Cylinder -/

/-- Nullcline set `Γ = {(x, y) ∈ [x_-, x_+] × S¹ | g_μ(x, y) = 0}` for parameter `μ`. -/
def nullclineSet (V : CylinderVectorField) (μ : ℝ) : Set (ℝ × Real.Angle) :=
  { p | p.1 ∈ Set.Icc V.xMinus V.xPlus ∧ V.g μ p.1 p.2.toReal = 0 }

/-- Horizontal-tangent nullcline subset `𝒜 = {(x, y) ∈ Γ | ∂_x g_μ(x, y) = 0}`. -/
def nullclineHorizSet (V : CylinderVectorField) (μ : ℝ) : Set (ℝ × Real.Angle) :=
  { p | p ∈ nullclineSet V μ ∧ deriv (fun x ↦ V.g μ x p.2.toReal) p.1 = 0 }

/-- Vertical-tangent nullcline subset `ℬ = {(x, y) ∈ Γ | ∂_y g_μ(x, y) = 0}`. -/
def nullclineVertSet (V : CylinderVectorField) (μ : ℝ) : Set (ℝ × Real.Angle) :=
  { p | p ∈ nullclineSet V μ ∧ deriv (V.g μ p.1) p.2.toReal = 0 }

private lemma g_eq_of_angle_eq {V : CylinderVectorField} (hreg : IsCylinderReg V) {μ : ℝ}
    (hμ : μ ∈ V.I) (x : ℝ) {y₁ y₂ : ℝ} (h : (y₁ : Real.Angle) = (y₂ : Real.Angle)) :
    V.g μ x y₁ = V.g μ x y₂ := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have hshift : y₁ = y₂ + (k : ℝ) * (2 * Real.pi) := by linarith
  rw [hshift]
  exact (hreg.g_periodic μ hμ x).int_mul k y₂

private lemma deriv_x_eq_of_angle_eq {V : CylinderVectorField} (hreg : IsCylinderReg V) {μ : ℝ}
    (hμ : μ ∈ V.I) (x : ℝ) {y₁ y₂ : ℝ} (h : (y₁ : Real.Angle) = (y₂ : Real.Angle)) :
    deriv (fun x' ↦ V.g μ x' y₁) x = deriv (fun x' ↦ V.g μ x' y₂) x := by
  have heq : (fun x' ↦ V.g μ x' y₁) = fun x' ↦ V.g μ x' y₂ := by
    ext x'
    exact g_eq_of_angle_eq hreg hμ x' h
  rw [heq]

private lemma g_diff_y {V : CylinderVectorField} (hreg : IsCylinderReg V) {μ : ℝ}
    (hμ : μ ∈ V.I) (x y : ℝ) : DifferentiableAt ℝ (V.g μ x) y :=
  ((hreg.g_smooth μ hμ).differentiable (by decide) (x, y)).comp y
    ((differentiableAt_const x).prodMk differentiableAt_id)

lemma mem_nullclineSet_iff_of_coe {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {μ : ℝ} (hμ : μ ∈ V.I) {x y : ℝ} {a : Real.Angle} (ha : (y : Real.Angle) = a) :
    (x, a) ∈ nullclineSet V μ ↔ x ∈ Set.Icc V.xMinus V.xPlus ∧ V.g μ x y = 0 := by
  have hcoe : (a.toReal : Real.Angle) = (y : Real.Angle) := by simp [ha]
  simp only [nullclineSet, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨hx, hg⟩ <;> refine ⟨hx, ?_⟩
  · rwa [g_eq_of_angle_eq hreg hμ x hcoe] at hg
  · rwa [g_eq_of_angle_eq hreg hμ x hcoe]

lemma mem_nullclineHorizSet_iff_of_coe {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {μ : ℝ} (hμ : μ ∈ V.I) {x y : ℝ} {a : Real.Angle} (ha : (y : Real.Angle) = a) :
    (x, a) ∈ nullclineHorizSet V μ ↔
      x ∈ Set.Icc V.xMinus V.xPlus ∧ V.g μ x y = 0 ∧ deriv (fun x' ↦ V.g μ x' y) x = 0 := by
  have hcoe : (a.toReal : Real.Angle) = (y : Real.Angle) := by simp [ha]
  rw [nullclineHorizSet, Set.mem_ofPred_eq, mem_nullclineSet_iff_of_coe hreg hμ ha]
  constructor
  · rintro ⟨⟨hx, hg⟩, hd⟩
    exact ⟨hx, hg, (deriv_x_eq_of_angle_eq hreg hμ x hcoe).symm.trans hd⟩
  · rintro ⟨hx, hg, hd⟩
    exact ⟨⟨hx, hg⟩, (deriv_x_eq_of_angle_eq hreg hμ x hcoe).trans hd⟩

lemma mem_nullclineVertSet_iff_of_coe {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {μ : ℝ} (hμ : μ ∈ V.I) {x y : ℝ} {a : Real.Angle} (ha : (y : Real.Angle) = a) :
    (x, a) ∈ nullclineVertSet V μ ↔
      x ∈ Set.Icc V.xMinus V.xPlus ∧ V.g μ x y = 0 ∧ deriv (V.g μ x) y = 0 := by
  have hcoe : (a.toReal : Real.Angle) = (y : Real.Angle) := by simp [ha]
  rw [nullclineVertSet, Set.mem_ofPred_eq, mem_nullclineSet_iff_of_coe hreg hμ ha]
  have hdeq : deriv (V.g μ x) a.toReal = deriv (V.g μ x) y :=
    deriv_eq_of_periodic (hreg.g_periodic μ hμ x) (g_diff_y hreg hμ x) hcoe
  constructor
  · rintro ⟨⟨hx, hg⟩, hd⟩
    exact ⟨hx, hg, hdeq.symm.trans hd⟩
  · rintro ⟨hx, hg, hd⟩
    exact ⟨⟨hx, hg⟩, hdeq.trans hd⟩

lemma not_mem_nullclineVertSet_of_deriv_ne_zero {V : CylinderVectorField} (hreg : IsCylinderReg V)
    {μ : ℝ} (hμ : μ ∈ V.I) {x y : ℝ} (hderiv : deriv (V.g μ x) y ≠ 0) :
    (x, (y : Real.Angle)) ∉ nullclineVertSet V μ := by
  intro hmem
  exact hderiv ((mem_nullclineVertSet_iff_of_coe hreg hμ rfl).mp hmem).2.2

/-! ### 2. Boundary Signs and Local IFT Nullcline Graphs -/

private lemma eq_of_angle_eq_of_abs_lt {y c : ℝ}
    (hang : (y : Real.Angle) = (c : Real.Angle)) (hlt : |y - c| < 2 * Real.pi) :
    y = c := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  have hk_abs : 2 * Real.pi * |(k : ℝ)| < 2 * Real.pi := by
    have h1 : |y - c| = 2 * Real.pi * |(k : ℝ)| := by
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos]
    linarith
  have hk_lt_one : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have h2 := abs_lt.mp hk_lt_one
  have hk_int : k = 0 := by
    have h3 : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    omega
  simp only [hk_int, Int.cast_zero, mul_zero] at hk
  linarith

private lemma not_angle_eq_Ioo {a b y : ℝ}
    (hgap : b < a + 2 * Real.pi) (hy : y ∈ Set.Ioo a b) :
    (y : Real.Angle) ≠ (a : Real.Angle) ∧ (y : Real.Angle) ≠ (b : Real.Angle) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : |y - a| < 2 * Real.pi :=
      abs_lt.mpr ⟨by linarith [hy.1, Real.two_pi_pos], by linarith [hy.2, hgap]⟩
    linarith [hy.1, eq_of_angle_eq_of_abs_lt h hlt]
  · have hlt : |y - b| < 2 * Real.pi :=
      abs_lt.mpr ⟨by linarith [hy.1, hgap], by linarith [hy.2, Real.two_pi_pos]⟩
    linarith [hy.2, eq_of_angle_eq_of_abs_lt h hlt]

private lemma pos_on_Ioo_roots {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hdiff : ∀ y : ℝ, DifferentiableAt ℝ φ y)
    {a b : ℝ} (hab : a < b) (hfa : φ a = 0) (hd : 0 < deriv φ a)
    (hroots : ∀ y ∈ Set.Ioo a b, φ y ≠ 0) :
    ∀ y ∈ Set.Ioo a b, 0 < φ y := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hdiff a).hasDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (deriv φ a / 2) (half_pos hd)
  let c : ℝ := a + min (δ / 2) ((b - a) / 2)
  have hca : a < c := by dsimp [c]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]
  have hcb : c < b := by dsimp [c]; linarith [min_le_right (δ / 2) ((b - a) / 2)]
  have hc_dist : dist c a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hca)]
    dsimp [c]
    linarith [min_le_left (δ / 2) ((b - a) / 2)]
  have hslope_c := hball hca.ne' hc_dist
  rw [Real.dist_eq, abs_lt] at hslope_c
  have hslope_pos : 0 < slope φ a c := by linarith
  have hfc_pos : 0 < φ c := by
    rw [slope_def_field, hfa, sub_zero] at hslope_pos
    have := mul_pos hslope_pos (sub_pos.mpr hca)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hca.ne')] at this
  intro y hy
  by_contra hle
  have hfy_le : φ y ≤ 0 := not_lt.mp hle
  rcases le_total c y with hcy | hyc
  · obtain ⟨z, hz_mem, hz⟩ := intermediate_value_Icc' hcy hcont.continuousOn ⟨hfy_le, hfc_pos.le⟩
    exact hroots z ⟨hca.trans_le hz_mem.1, hz_mem.2.trans_lt hy.2⟩ hz
  · obtain ⟨z, hz_mem, hz⟩ := intermediate_value_Icc hyc hcont.continuousOn ⟨hfy_le, hfc_pos.le⟩
    exact hroots z ⟨hy.1.trans_le hz_mem.1, hz_mem.2.trans_lt hcb⟩ hz

private lemma neg_on_Ioo_roots {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hdiff : ∀ y : ℝ, DifferentiableAt ℝ φ y)
    {a b : ℝ} (hab : a < b) (hfa : φ a = 0) (hd : deriv φ a < 0)
    (hroots : ∀ y ∈ Set.Ioo a b, φ y ≠ 0) :
    ∀ y ∈ Set.Ioo a b, φ y < 0 := by
  have hderiv_neg : deriv (fun y ↦ -φ y) a = -deriv φ a :=
    (hdiff a).hasDerivAt.neg.deriv
  have hpos := pos_on_Ioo_roots (φ := fun y ↦ -φ y) hcont.neg (fun y ↦ (hdiff y).neg) hab
    (by simp [hfa]) (by rw [hderiv_neg]; linarith) (fun y hy ↦ by simp [hroots y hy])
  intro y hy
  linarith [hpos y hy]

private lemma clm_real_isInvertible {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) : L.IsInvertible := by
  have hL_eq : ∀ x : ℝ, L x = x * L 1 := fun x ↦ by
    simpa [smul_eq_mul] using L.map_smul x (1 : ℝ)
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ L x
      invFun := fun y ↦ (L 1)⁻¹ * y
      left_inv := fun x ↦ by
        dsimp only
        rw [hL_eq x, mul_comm x (L 1), inv_mul_cancel_left₀ hL]
      right_inv := fun y ↦ by dsimp only; rw [hL_eq]; field_simp [hL]
      map_add' := fun x y ↦ L.map_add x y
      map_smul' := fun c x ↦ L.map_smul c x
      continuous_toFun := L.continuous
      continuous_invFun := continuous_const.mul continuous_id }
  exact ⟨e, by ext; rfl⟩

private lemma exists_implicit_nullcline_graph {g : ℝ → ℝ → ℝ}
    (hg_smooth : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ g p.1 p.2))
    {x₀ s₀ : ℝ} (hg0 : g x₀ s₀ = 0) (hds : deriv (g x₀) s₀ ≠ 0) :
    ∃ (φ : ℝ → ℝ) (δ ρ : ℝ), 0 < δ ∧ 0 < ρ ∧ φ x₀ = s₀ ∧
      ContDiffOn ℝ 2 φ (Metric.ball x₀ δ) ∧
      (∀ x ∈ Metric.ball x₀ δ, g x (φ x) = 0) ∧
      (∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Metric.ball s₀ ρ, g x y = 0 ↔ φ x = y) := by
  let G : ℝ × ℝ → ℝ := fun p ↦ g p.1 p.2
  have hG_at : ContDiffAt ℝ 2 G (x₀, s₀) := hg_smooth.contDiffAt
  have hG_diff : DifferentiableAt ℝ G (x₀, s₀) := hg_smooth.differentiable (by decide) (x₀, s₀)
  have h_inr : (fderiv ℝ G (x₀, s₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = deriv (g x₀) s₀ := by
    have hcomp : HasDerivAt (fun y ↦ G (x₀, y))
        ((fderiv ℝ G (x₀, s₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) s₀ := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (x₀, y)) (0, (1 : ℝ)) s₀ :=
        (hasDerivAt_const s₀ x₀).prodMk (hasDerivAt_id s₀)
      have hc := hG_diff.hasFDerivAt.comp_hasDerivAt s₀ h1
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using hc
    exact hcomp.deriv.symm
  have hinv : (fderiv ℝ G (x₀, s₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    clm_real_isInvertible (by rw [h_inr]; exact hds)
  have h2ne0 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  obtain ⟨U, hU_open, hx₀U, hU_smooth⟩ := ContDiffOn.exists_isOpen_contDiffOn_implicitFunction
    (hg_smooth.contDiffOn : ContDiffOn ℝ 2 G univ) isOpen_univ (mem_univ (x₀, s₀)) h2ne0 hinv
  let φ : ℝ → ℝ := hG_at.implicitFunction h2ne0 hinv
  have hφ_self : φ x₀ = s₀ := hG_at.implicitFunction_apply_self h2ne0 hinv
  have hφ_ev := hG_at.eventually_apply_implicitFunction h2ne0 hinv
  have hφ_iff := hG_at.eventually_apply_eq_iff_implicitFunction h2ne0 hinv
  rw [Metric.eventually_nhds_iff] at hφ_ev
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hφ_ev
  have hU_mem : U ∈ 𝓝 x₀ := hU_open.mem_nhds hx₀U
  rw [Metric.mem_nhds_iff] at hU_mem
  obtain ⟨δ₂, hδ₂, hball₂⟩ := hU_mem
  rw [Metric.eventually_nhds_iff] at hφ_iff
  obtain ⟨r, hr, hball₃⟩ := hφ_iff
  set δ : ℝ := min δ₁ (min δ₂ r)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hr)
  refine ⟨φ, δ, r, hδ, hr, hφ_self, hU_smooth.mono (fun x hx ↦ hball₂ ?_), ?_, ?_⟩
  · exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (min_le_right _ _ |>.trans
      (min_le_left _ _)))
  · intro x hx
    have h1 := hball₁ ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
    simpa [G, hg0] using h1
  · intro x hx y hy
    have hd_prod : dist (x, y) (x₀, s₀) < r := by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans
        (min_le_right _ _))) (Metric.mem_ball.mp hy)
    have h3 := hball₃ hd_prod
    simpa [G, hg0] using h3

private lemma eq_graph_of_nullcline_near {g : ℝ → ℝ → ℝ}
    (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    {xPlus s n : ℝ} (hsn : s < n) (hgap : n < s + 2 * Real.pi)
    {u : ℝ} (hnu : n < u) (hus : u < s + 2 * Real.pi)
    (heq_right : ∀ y : ℝ, g xPlus y = 0 ↔ (y : Real.Angle) = s ∨ (y : Real.Angle) = n)
    {fS fN : ℝ → ℝ} {δS δN ρS ρN : ℝ}
    (hδS : 0 < δS) (hδN : 0 < δN) (hρS : 0 < ρS) (hρN : 0 < ρN)
    (hfS_iff : ∀ x ∈ Metric.ball xPlus δS, ∀ y ∈ Metric.ball s ρS, g x y = 0 ↔ fS x = y)
    (hfN_iff : ∀ x ∈ Metric.ball xPlus δN, ∀ y ∈ Metric.ball n ρN, g x y = 0 ↔ fN x = y) :
    ∃ ε > 0, ε ≤ δS ∧ ε ≤ δN ∧
      ∀ x ∈ Set.Icc (xPlus - ε) xPlus, ∀ y ∈ Set.Icc (u - 2 * Real.pi) u,
        g x y = 0 → y = fS x ∨ y = fN x := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ x ∈ Set.Icc (xPlus - min (δS / 2) (δN / 2) / ((k : ℝ) + 1)) xPlus,
      ∃ y ∈ Set.Icc (u - 2 * Real.pi) u, g x y = 0 ∧ y ≠ fS x ∧ y ≠ fN x := by
    intro k
    set εk : ℝ := min (δS / 2) (δN / 2) / ((k : ℝ) + 1)
    have hεk_pos : 0 < εk := div_pos (lt_min (half_pos hδS) (half_pos hδN)) (by positivity)
    have hεk_S : εk ≤ δS := by
      have h1 : εk ≤ min (δS / 2) (δN / 2) :=
        div_le_self (lt_min (half_pos hδS) (half_pos hδN)).le (by linarith)
      exact h1.trans ((min_le_left _ _).trans (by linarith))
    have hεk_N : εk ≤ δN := by
      have h1 : εk ≤ min (δS / 2) (δN / 2) :=
        div_le_self (lt_min (half_pos hδS) (half_pos hδN)).le (by linarith)
      exact h1.trans ((min_le_right _ _).trans (by linarith))
    exact hnot εk hεk_pos hεk_S hεk_N
  choose x hx y hy hg0 hneS hneN using hseq
  obtain ⟨yStar, hyStar_mem, φ, hφ_mono, hy_lim⟩ :=
    isCompact_Icc.tendsto_subseq hy
  have hx_lim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xPlus) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C : ℝ := min (δS / 2) (δN / 2)
    have hC : 0 < C := lt_min (half_pos hδS) (half_pos hδN)
    obtain ⟨K, hK⟩ := exists_nat_gt (C / ε)
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hle_k : k ≤ φ k := hφ_mono.id_le k
    have h_mem := hx (φ k)
    have hC_lt : C / ((φ k : ℝ) + 1) < ε := by
      have h0 : (K : ℝ) < (φ k : ℝ) + 1 := by
        have : (K : ℝ) ≤ φ k := by exact_mod_cast hk.trans hle_k
        linarith
      have h1 : C / ((φ k : ℝ) + 1) < C / (C / ε) :=
        div_lt_div_of_pos_left hC (div_pos hC hε) (hK.trans h0)
      simpa [div_div_eq_mul_div, mul_div_cancel_left₀ _ hC.ne'] using h1
    rw [Real.dist_eq, abs_of_nonpos (by linarith [h_mem.2])]
    linarith [h_mem.1]
  have hg_zero_lim : g xPlus yStar = 0 := by
    have htend : Tendsto (fun k ↦ g (x (φ k)) (y (φ k))) atTop (𝓝 (g xPlus yStar)) := by
      simpa [Function.comp_def] using
        (hg_cont.continuousAt (x := (xPlus, yStar))).tendsto.comp (hx_lim.prodMk_nhds hy_lim)
    exact tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hg0 (φ k)).symm))
  have hyStar_eq : yStar = s ∨ yStar = n := by
    rcases (heq_right yStar).mp hg_zero_lim with hs_ang | hn_ang
    · left
      have habs : |yStar - s| < 2 * Real.pi :=
        abs_lt.mpr ⟨by linarith [hyStar_mem.1], by linarith [hyStar_mem.2]⟩
      exact eq_of_angle_eq_of_abs_lt hs_ang habs
    · right
      have habs : |yStar - n| < 2 * Real.pi :=
        abs_lt.mpr ⟨by linarith [hyStar_mem.1], by linarith [hyStar_mem.2]⟩
      exact eq_of_angle_eq_of_abs_lt hn_ang habs
  rcases hyStar_eq with hs_eq | hn_eq
  · subst hs_eq
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hx_lim.eventually (Metric.ball_mem_nhds xPlus hδS))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hy_lim.eventually (Metric.ball_mem_nhds yStar hρS))
    set k : ℕ := max K₁ K₂
    have hk_eq := (hfS_iff (x (φ k)) (hK₁ k (le_max_left _ _))
      (y (φ k)) (hK₂ k (le_max_right _ _))).mp (hg0 (φ k))
    exact hneS (φ k) hk_eq.symm
  · subst hn_eq
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hx_lim.eventually (Metric.ball_mem_nhds xPlus hδN))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hy_lim.eventually (Metric.ball_mem_nhds yStar hρN))
    set k : ℕ := max K₁ K₂
    have hk_eq := (hfN_iff (x (φ k)) (hK₁ k (le_max_left _ _))
      (y (φ k)) (hK₂ k (le_max_right _ _))).mp (hg0 (φ k))
    exact hneN (φ k) hk_eq.symm

private lemma deriv_implicit_comp_eq_zero {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hg_smooth : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hφ_smooth : ContDiffOn ℝ 2 φ U) (hzero : ∀ x ∈ U, g x (φ x) = 0)
    {x : ℝ} (hx : x ∈ U) (hdφ : deriv φ x = 0) :
    deriv (fun x' ↦ g x' (φ x)) x = 0 := by
  let G : ℝ × ℝ → ℝ := fun p ↦ g p.1 p.2
  have hG_diff : DifferentiableAt ℝ G (x, φ x) :=
    hg_smooth.differentiable (by decide) (x, φ x)
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (hφ_smooth.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hx)
  have hcomp_zero : HasDerivAt (fun x' ↦ G (x', φ x')) 0 x := by
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with x' hx'
    exact hzero x' hx'
  have hpair : HasDerivAt (fun x' ↦ (x', φ x')) (1, deriv φ x) x :=
    (hasDerivAt_id x).prodMk hφ_diff.hasDerivAt
  have hchain := hG_diff.hasFDerivAt.comp_hasDerivAt x hpair
  have hdir1 : fderiv ℝ G (x, φ x) (1, 0) = deriv (fun x' ↦ g x' (φ x)) x := by
    have h1 : HasDerivAt (fun x' ↦ (x', φ x)) (1, (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x (φ x))
    simpa [Function.comp_def] using (hG_diff.hasFDerivAt.comp_hasDerivAt x h1).deriv.symm
  have hval : fderiv ℝ G (x, φ x) (1, deriv φ x) = 0 := hchain.unique hcomp_zero
  rw [hdφ, hdir1] at hval
  exact hval

private lemma cross_at_most_once_pos {y y' ψ ψ' : ℝ → ℝ} {T : ℝ}
    (hy_cont : Continuous y) (hψ_cont : ContinuousOn ψ (Set.Ici T))
    (hy_deriv : ∀ τ ∈ Set.Ici T, HasDerivAt y (y' τ) τ)
    (hψ_deriv : ∀ τ ∈ Set.Ioi T, HasDerivAt ψ (ψ' τ) τ)
    (hzero : ∀ τ ∈ Set.Ioi T, y τ = ψ τ → y' τ = 0)
    (hψ_pos : ∀ τ ∈ Set.Ioi T, 0 < ψ' τ) :
    ∃ T' ≥ T, ∀ τ ≥ T', y τ ≠ ψ τ := by
  by_cases hex : ∃ τ₁ ∈ Set.Ioi T, y τ₁ = ψ τ₁
  · obtain ⟨τ₁, hτ₁, heq₁⟩ := hex
    have hdiff : HasDerivAt (fun τ ↦ ψ τ - y τ) (ψ' τ₁ - y' τ₁) τ₁ :=
      (hψ_deriv τ₁ hτ₁).sub (hy_deriv τ₁ hτ₁.le)
    have hpos_d : 0 < ψ' τ₁ - y' τ₁ := by linarith [hzero τ₁ hτ₁ heq₁, hψ_pos τ₁ hτ₁]
    have hslope := hasDerivAt_iff_tendsto_slope.mp hdiff
    have h_ev : ∀ᶠ τ in 𝓝[>] τ₁, 0 < slope (fun s ↦ ψ s - y s) τ₁ τ :=
      (hslope.mono_left (nhdsWithin_mono τ₁ fun _ h ↦ ne_of_gt h)).eventually
        (Ioi_mem_nhds hpos_d)
    obtain ⟨t, hst, ht_gt⟩ := (h_ev.and self_mem_nhdsWithin).exists
    rw [slope_def_field, heq₁, sub_self, sub_zero] at hst
    have hyt : y t < ψ t := by
      have hpos_den : 0 < t - τ₁ := sub_pos.mpr ht_gt
      have hnum : 0 < ψ t - y t := by
        have := mul_pos hst hpos_den
        rwa [div_mul_cancel₀ _ hpos_den.ne'] at this
      linarith
    refine ⟨t, (hτ₁.trans ht_gt).le, fun τ hτ ↦ ?_⟩
    have hlt_tau := barrier_gt_of_deriv_lt hτ
      hy_cont.continuousOn
      (hψ_cont.mono fun s hs ↦ (hτ₁.trans ht_gt).le.trans hs.1)
      (fun s hs ↦ hy_deriv s ((hτ₁.trans ht_gt).le.trans hs.1.le))
      (fun s hs ↦ hψ_deriv s ((hτ₁.trans ht_gt).trans hs.1))
      (fun s hs heq_s ↦ by
        have hs' : s ∈ Set.Ioi T := (hτ₁.trans ht_gt).trans hs.1
        rw [hzero s hs' heq_s]
        exact hψ_pos s hs')
      hyt
    exact hlt_tau.ne
  · refine ⟨T + 1, by linarith, fun τ hτ ↦ ?_⟩
    intro heq_tau
    exact hex ⟨τ, Set.mem_Ioi.mpr (by linarith), heq_tau⟩

private lemma cross_at_most_once_neg {y y' ψ ψ' : ℝ → ℝ} {T : ℝ}
    (hy_cont : Continuous y) (hψ_cont : ContinuousOn ψ (Set.Ici T))
    (hy_deriv : ∀ τ ∈ Set.Ici T, HasDerivAt y (y' τ) τ)
    (hψ_deriv : ∀ τ ∈ Set.Ioi T, HasDerivAt ψ (ψ' τ) τ)
    (hzero : ∀ τ ∈ Set.Ioi T, y τ = ψ τ → y' τ = 0)
    (hψ_neg : ∀ τ ∈ Set.Ioi T, ψ' τ < 0) :
    ∃ T' ≥ T, ∀ τ ≥ T', y τ ≠ ψ τ := by
  obtain ⟨T', hT', hne⟩ := cross_at_most_once_pos (y := fun τ ↦ -y τ)
    (y' := fun τ ↦ -y' τ) (ψ := fun τ ↦ -ψ τ) (ψ' := fun τ ↦ -ψ' τ)
    hy_cont.neg hψ_cont.neg (fun τ hτ ↦ (hy_deriv τ hτ).neg) (fun τ hτ ↦ (hψ_deriv τ hτ).neg)
    (fun τ hτ heq_neg ↦ by
      have heq : y τ = ψ τ := by linarith
      rw [hzero τ hτ heq, neg_zero])
    (fun τ hτ ↦ neg_pos.mpr (hψ_neg τ hτ))
  exact ⟨T', hT', fun τ hτ heq ↦ hne τ hτ (by rw [heq])⟩

private lemma cross_at_most_once_of_nonzero {y y' ψ ψ' : ℝ → ℝ} {T : ℝ}
    (hy_cont : Continuous y) (hψ_cont : ContinuousOn ψ (Set.Ici T))
    (hy_deriv : ∀ τ ∈ Set.Ici T, HasDerivAt y (y' τ) τ)
    (hψ_deriv : ∀ τ ∈ Set.Ioi T, HasDerivAt ψ (ψ' τ) τ)
    (hzero : ∀ τ ∈ Set.Ioi T, y τ = ψ τ → y' τ = 0)
    (hsign : (∀ τ ∈ Set.Ioi T, 0 < ψ' τ) ∨ (∀ τ ∈ Set.Ioi T, ψ' τ < 0)) :
    ∃ T' ≥ T, ∀ τ ≥ T', y τ ≠ ψ τ := by
  rcases hsign with hpos | hneg
  · exact cross_at_most_once_pos hy_cont hψ_cont hy_deriv hψ_deriv hzero hpos
  · exact cross_at_most_once_neg hy_cont hψ_cont hy_deriv hψ_deriv hzero hneg

private lemma limit_of_eventually_nonvanishing_deriv {xPlus : ℝ}
    {g : ℝ → ℝ → ℝ} (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    {xFlow y : ℝ → ℝ} (hx_cont : Continuous xFlow) (hx_top : Tendsto xFlow atTop (𝓝 xPlus))
    (hy_deriv : ∀ τ : ℝ, HasDerivAt y (g (xFlow τ) (y τ)) τ)
    {T L_lo L_hi : ℝ} (hbd : ∀ τ ≥ T, L_lo ≤ y τ ∧ y τ ≤ L_hi)
    (hnz : ∀ τ ≥ T, g (xFlow τ) (y τ) ≠ 0) :
    ∃ Lp : ℝ, g xPlus Lp = 0 ∧ Tendsto y atTop (𝓝 Lp) := by
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hy_deriv τ).continuousAt
  have hgτ_cont : Continuous (fun τ ↦ g (xFlow τ) (y τ)) :=
    hg_cont.comp (hx_cont.prodMk hy_cont)
  have hlim : ∃ Lp : ℝ, Tendsto y atTop (𝓝 Lp) := by
    have hT_ne : g (xFlow T) (y T) ≠ 0 := hnz T le_rfl
    rcases hT_ne.lt_or_gt with hneg | hpos
    · have hall_neg : ∀ τ ≥ T, g (xFlow τ) (y τ) ≤ 0 := by
        intro τ hτ
        by_contra hnot
        have hgt : 0 < g (xFlow τ) (y τ) := not_le.mp hnot
        obtain ⟨s, hs, h0⟩ := intermediate_value_Icc hτ hgτ_cont.continuousOn ⟨hneg.le, hgt.le⟩
        exact hnz s hs.1 h0
      have hy_anti : AntitoneOn y (Set.Ici T) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T) hy_cont.continuousOn
          (fun τ _ ↦ (hy_deriv τ).hasDerivWithinAt)
          (fun τ hτ ↦ hall_neg τ (interior_subset hτ))
      let yExt : ℝ → ℝ := fun t ↦ y (max t T)
      have hyExt_anti : Antitone yExt := fun t₁ t₂ hle ↦
        hy_anti (le_max_right t₁ T) (le_max_right t₂ T) (max_le_max hle le_rfl)
      have hyExt_bdd : BddBelow (Set.range yExt) := by
        refine ⟨L_lo, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact (hbd (max t T) (le_max_right t T)).1
      refine ⟨⨅ t : ℝ, yExt t, (tendsto_atTop_ciInf hyExt_anti hyExt_bdd).congr' ?_⟩
      filter_upwards [eventually_ge_atTop T] with t ht
      dsimp [yExt]
      rw [max_eq_left ht]
    · have hall_pos : ∀ τ ≥ T, 0 ≤ g (xFlow τ) (y τ) := by
        intro τ hτ
        by_contra hnot
        have hlt : g (xFlow τ) (y τ) < 0 := not_le.mp hnot
        obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' hτ hgτ_cont.continuousOn ⟨hlt.le, hpos.le⟩
        exact hnz s hs.1 h0
      have hy_mono : MonotoneOn y (Set.Ici T) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T) hy_cont.continuousOn
          (fun τ _ ↦ (hy_deriv τ).hasDerivWithinAt)
          (fun τ hτ ↦ hall_pos τ (interior_subset hτ))
      let yExt : ℝ → ℝ := fun t ↦ y (max t T)
      have hyExt_mono : Monotone yExt := fun t₁ t₂ hle ↦
        hy_mono (le_max_right t₁ T) (le_max_right t₂ T) (max_le_max hle le_rfl)
      have hyExt_bdd : BddAbove (Set.range yExt) := by
        refine ⟨L_hi, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact (hbd (max t T) (le_max_right t T)).2
      refine ⟨⨆ t : ℝ, yExt t, (tendsto_atTop_ciSup hyExt_mono hyExt_bdd).congr' ?_⟩
      filter_upwards [eventually_ge_atTop T] with t ht
      dsimp [yExt]
      rw [max_eq_left ht]
  obtain ⟨Lp, hLp⟩ := hlim
  refine ⟨Lp, ?_, hLp⟩
  by_contra hne0
  have hgt_lim : Tendsto (fun τ ↦ g (xFlow τ) (y τ)) atTop (𝓝 (g xPlus Lp)) := by
    simpa [Function.comp_def] using
      (hg_cont.continuousAt (x := (xPlus, Lp))).tendsto.comp (hx_top.prodMk_nhds hLp)
  rcases lt_trichotomy (g xPlus Lp) 0 with hneg | h0 | hpos
  · set c : ℝ := g xPlus Lp
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hgt_lim.eventually (Iio_mem_nhds (by linarith :
      c < c / 2)))
    set T₀ : ℝ := max T T₁
    set τ : ℝ := T₀ + 2 * (y T₀ - L_lo + 1) / (-c) + 1
    have hT₀_ge : T ≤ T₀ := le_max_left _ _
    have hT₀_ge1 : T₁ ≤ T₀ := le_max_right _ _
    have hbd_T₀ := hbd T₀ hT₀_ge
    have hlt_τ : T₀ < τ := by
      dsimp only [τ]
      have h1 : 0 ≤ y T₀ - L_lo := sub_nonneg.mpr hbd_T₀.1
      have h2 : 0 < -c := neg_pos.mpr hneg
      have h3 : 0 ≤ 2 * (y T₀ - L_lo + 1) / (-c) := by positivity
      linarith
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope y (fun s ↦ g (xFlow s) (y s)) hlt_τ
      hy_cont.continuousOn (fun s _ ↦ hy_deriv s)
    have hslope_lt : g (xFlow ξ) (y ξ) < c / 2 := hT₁ ξ (hT₀_ge1.trans hξ_mem.1.le)
    have hdiff_y : y τ - y T₀ = g (xFlow ξ) (y ξ) * (τ - T₀) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_τ.ne')]
    have hmul_lt : g (xFlow ξ) (y ξ) * (τ - T₀) < (c / 2) * (τ - T₀) :=
      mul_lt_mul_of_pos_right hslope_lt (sub_pos.mpr hlt_τ)
    have hc_prod : (c / 2) * (τ - T₀) < L_lo - y T₀ := by
      have hsub_τ : τ - T₀ = 2 * (y T₀ - L_lo + 1) / (-c) + 1 := by dsimp [τ]; ring
      rw [hsub_τ]
      have hc_ne : c ≠ 0 := hneg.ne
      have hsimp : (c / 2) * (2 * (y T₀ - L_lo + 1) / (-c) + 1) =
          L_lo - y T₀ - 1 + c / 2 := by
        field_simp [hc_ne]
        ring
      rw [hsimp]
      linarith
    have hbd_τ := hbd τ (hT₀_ge.trans hlt_τ.le)
    linarith [hbd_τ.1]
  · exact absurd h0 hne0
  · set c : ℝ := g xPlus Lp
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hgt_lim.eventually (Ioi_mem_nhds (by linarith :
      c / 2 < c)))
    set T₀ : ℝ := max T T₁
    set τ : ℝ := T₀ + 2 * (L_hi - y T₀ + 1) / c + 1
    have hT₀_ge : T ≤ T₀ := le_max_left _ _
    have hT₀_ge1 : T₁ ≤ T₀ := le_max_right _ _
    have hbd_T₀ := hbd T₀ hT₀_ge
    have hlt_τ : T₀ < τ := by
      dsimp only [τ]
      have h1 : 0 ≤ L_hi - y T₀ := sub_nonneg.mpr hbd_T₀.2
      have h2 : 0 ≤ 2 * (L_hi - y T₀ + 1) / c := by positivity
      linarith
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope y (fun s ↦ g (xFlow s) (y s)) hlt_τ
      hy_cont.continuousOn (fun s _ ↦ hy_deriv s)
    have hslope_gt : c / 2 < g (xFlow ξ) (y ξ) := hT₁ ξ (hT₀_ge1.trans hξ_mem.1.le)
    have hdiff_y : y τ - y T₀ = g (xFlow ξ) (y ξ) * (τ - T₀) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_τ.ne')]
    have hmul_gt : (c / 2) * (τ - T₀) < g (xFlow ξ) (y ξ) * (τ - T₀) :=
      mul_lt_mul_of_pos_right hslope_gt (sub_pos.mpr hlt_τ)
    have hc_prod : L_hi - y T₀ < (c / 2) * (τ - T₀) := by
      have hsub_τ : τ - T₀ = 2 * (L_hi - y T₀ + 1) / c + 1 := by dsimp [τ]; ring
      rw [hsub_τ]
      have hc_ne : c ≠ 0 := hpos.ne'
      have hsimp : (c / 2) * (2 * (L_hi - y T₀ + 1) / c + 1) =
          L_hi - y T₀ + 1 + c / 2 := by
        field_simp [hc_ne]
      rw [hsimp]
      linarith
    have hbd_τ := hbd τ (hT₀_ge.trans hlt_τ.le)
    linarith [hbd_τ.2]

private lemma exists_disjoint_Ioo_of_finite {S : Set ℝ} (hS : S.Finite) (xPlus : ℝ) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo (xPlus - δ) xPlus, x ∉ S := by
  let F : Finset ℝ := hS.toFinset.filter (fun r ↦ r < xPlus)
  by_cases hne : F.Nonempty
  · set m : ℝ := F.max' hne
    have hm_lt : m < xPlus := (Finset.mem_filter.mp (F.max'_mem hne)).2
    refine ⟨xPlus - m, sub_pos.mpr hm_lt, fun x hx hxS ↦ ?_⟩
    have hx_mem : x ∈ F := Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hxS, hx.2⟩
    have hx_le : x ≤ m := Finset.le_max' F x hx_mem
    linarith [hx.1]
  · refine ⟨1, one_pos, fun x hx hxS ↦ ?_⟩
    exact hne ⟨x, Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hxS, hx.2⟩⟩

private lemma sign_const_on_Ioo {ψ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn ψ (Set.Ioo a b)) (hnz : ∀ x ∈ Set.Ioo a b, ψ x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < ψ x) ∨ (∀ x ∈ Set.Ioo a b, ψ x < 0) := by
  set xm : ℝ := (a + b) / 2
  have hxm : xm ∈ Set.Ioo a b := Set.mem_Ioo.mpr ⟨by dsimp [xm]; linarith, by dsimp [xm]; linarith⟩
  rcases (hnz xm hxm).lt_or_gt with hneg | hpos
  · right
    intro x hx
    by_contra hnot
    have hge : 0 ≤ ψ x := not_lt.mp hnot
    rcases le_total x xm with hle | hle
    · have hsub : Set.Icc x xm ⊆ Set.Ioo a b := fun z hz ↦
        ⟨hx.1.trans_le hz.1, hz.2.trans_lt hxm.2⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle (hcont.mono hsub) ⟨hneg.le, hge⟩
      exact hnz z (hsub hz) hz0
    · have hsub : Set.Icc xm x ⊆ Set.Ioo a b := fun z hz ↦
        ⟨hxm.1.trans_le hz.1, hz.2.trans_lt hx.2⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle (hcont.mono hsub) ⟨hneg.le, hge⟩
      exact hnz z (hsub hz) hz0
  · left
    intro x hx
    by_contra hnot
    have hle0 : ψ x ≤ 0 := not_lt.mp hnot
    rcases le_total x xm with hle | hle
    · have hsub : Set.Icc x xm ⊆ Set.Ioo a b := fun z hz ↦
        ⟨hx.1.trans_le hz.1, hz.2.trans_lt hxm.2⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle (hcont.mono hsub) ⟨hle0, hpos.le⟩
      exact hnz z (hsub hz) hz0
    · have hsub : Set.Icc xm x ⊆ Set.Ioo a b := fun z hz ↦
        ⟨hxm.1.trans_le hz.1, hz.2.trans_lt hx.2⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle (hcont.mono hsub) ⟨hle0, hpos.le⟩
      exact hnz z (hsub hz) hz0

private lemma omega_limit_of_nullclines {x_lo xPlus s n : ℝ} {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg_smooth : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg_periodic : ∀ x : ℝ, Function.Periodic (g x) (2 * Real.pi))
    {xFlow y : ℝ → ℝ}
    (hx_deriv : ∀ τ : ℝ, HasDerivAt xFlow (f (xFlow τ)) τ)
    (hx_mem : ∀ τ : ℝ, xFlow τ ∈ Set.Ioo x_lo xPlus)
    (hx_top : Tendsto xFlow atTop (𝓝 xPlus))
    (hf_pos : ∀ τ : ℝ, 0 < f (xFlow τ))
    (hy_deriv : ∀ τ : ℝ, HasDerivAt y (g (xFlow τ) (y τ)) τ)
    (hsn : s < n) (hgap : n < s + 2 * Real.pi)
    (heq_right : ∀ y' : ℝ, g xPlus y' = 0 ↔ (y' : Real.Angle) = s ∨ (y' : Real.Angle) = n)
    (hds : 0 < deriv (g xPlus) s) (hdn : deriv (g xPlus) n < 0)
    {S_bad : Set ℝ} (hS_bad : S_bad.Finite)
    (hno_bad : ∀ x ∈ Set.Ioo x_lo xPlus, ∀ y' : ℝ, g x y' = 0 →
      deriv (fun x' ↦ g x' y') x = 0 ∨ deriv (g x) y' = 0 → x ∈ S_bad) :
    ∃ Lp : ℝ, g xPlus Lp = 0 ∧ Tendsto y atTop (𝓝 Lp) := by
  have hx_lt_end : x_lo < xPlus := (hx_mem 0).1.trans (hx_mem 0).2
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) := hg_smooth.continuous
  have hx_cont : Continuous xFlow :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hx_deriv τ).continuousAt
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hy_deriv τ).continuousAt
  have hg_diff_y : ∀ x y' : ℝ, DifferentiableAt ℝ (g x) y' := fun x y' ↦
    ((hg_smooth.differentiable (by decide) (x, y')).comp y'
      ((differentiableAt_const x).prodMk differentiableAt_id))
  have hg_cont_y : ∀ x : ℝ, Continuous (g x) := fun x ↦
    continuous_iff_continuousAt.mpr fun y' ↦ (hg_diff_y x y').continuousAt
  obtain ⟨fS, δS, ρS, hδS, hρS, hfS_val, hfS_smooth, hfS_zero, hfS_iff⟩ :=
    exists_implicit_nullcline_graph hg_smooth ((heq_right s).mpr (Or.inl rfl)) hds.ne'
  obtain ⟨fN, δN, ρN, hδN, hρN, hfN_val, hfN_smooth, hfN_zero, hfN_iff⟩ :=
    exists_implicit_nullcline_graph hg_smooth ((heq_right n).mpr (Or.inr rfl)) hdn.ne
  set l : ℝ := (s + n) / 2
  set u : ℝ := (n + (s + 2 * Real.pi)) / 2
  have hsl : s < l := by dsimp [l]; linarith
  have hln : l < n := by dsimp [l]; linarith
  have hnu : n < u := by dsimp [u]; linarith
  have hus : u < s + 2 * Real.pi := by dsimp [u]; linarith
  have hgl_pos : 0 < g xPlus l := by
    refine pos_on_Ioo_roots (hg_cont_y xPlus) (hg_diff_y xPlus) hsn
      ((heq_right s).mpr (Or.inl rfl)) hds (fun z hz h0 ↦ ?_) l ⟨hsl, hln⟩
    have hne := not_angle_eq_Ioo hgap hz
    rcases (heq_right z).mp h0 with h | h
    · exact hne.1 h
    · exact hne.2 h
  have hgu_neg : g xPlus u < 0 := by
    refine neg_on_Ioo_roots (hg_cont_y xPlus) (hg_diff_y xPlus) (by linarith)
      ((heq_right n).mpr (Or.inr rfl)) hdn (fun z hz h0 ↦ ?_) u ⟨hnu, hus⟩
    have hne := not_angle_eq_Ioo (by linarith : s + 2 * Real.pi < n + 2 * Real.pi) hz
    rcases (heq_right z).mp h0 with h | h
    · have hper : ((s + 2 * Real.pi : ℝ) : Real.Angle) = (s : Real.Angle) := by simp
      exact hne.2 (h.trans hper.symm)
    · exact hne.1 h
  have hgl_cont : Continuous (fun x ↦ g x l) :=
    hg_cont.comp (continuous_id.prodMk continuous_const)
  have hgu_cont : Continuous (fun x ↦ g x u) :=
    hg_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ_l, hδ_l, hball_l⟩ := Metric.continuousAt_iff.mp hgl_cont.continuousAt
    (g xPlus l / 2) (half_pos hgl_pos)
  obtain ⟨δ_u, hδ_u, hball_u⟩ := Metric.continuousAt_iff.mp hgu_cont.continuousAt
    (-g xPlus u / 2) (by linarith)
  obtain ⟨ε₀, hε₀, hε₀S, hε₀N, hnull_near⟩ := eq_graph_of_nullcline_near hg_cont hsn hgap hnu hus
    heq_right hδS hδN hρS hρN hfS_iff hfN_iff
  obtain ⟨δ_bad, hδ_bad, hbad⟩ := exists_disjoint_Ioo_of_finite hS_bad xPlus
  set ε : ℝ := min (min ε₀ δ_bad) (min (min δ_l δ_u) (xPlus - x_lo))
  have hε : 0 < ε :=
    lt_min (lt_min hε₀ hδ_bad) (lt_min (lt_min hδ_l hδ_u) (sub_pos.mpr hx_lt_end))
  have hε_le_ε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_bad : ε ≤ δ_bad := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_l : ε ≤ δ_l := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_le_u : ε ≤ δ_u := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_le_x : ε ≤ xPlus - x_lo := (min_le_right _ _).trans (min_le_right _ _)
  have hsub_S : Set.Ioo (xPlus - ε) xPlus ⊆ Metric.ball xPlus δS := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
    linarith [hx.1]
  have hsub_N : Set.Ioo (xPlus - ε) xPlus ⊆ Metric.ball xPlus δN := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
    linarith [hx.1]
  have hfS_deriv_nz : ∀ x ∈ Set.Ioo (xPlus - ε) xPlus, deriv fS x ≠ 0 := by
    intro x hx hd0
    have hx_ball : x ∈ Metric.ball xPlus δS := hsub_S hx
    have hdx0 := deriv_implicit_comp_eq_zero Metric.isOpen_ball hg_smooth hfS_smooth hfS_zero
      hx_ball hd0
    have hx_Ioo : x ∈ Set.Ioo x_lo xPlus := ⟨by linarith [hx.1], hx.2⟩
    have hx_bad := hno_bad x hx_Ioo (fS x) (hfS_zero x hx_ball) (Or.inl hdx0)
    exact hbad x ⟨by linarith [hx.1], hx.2⟩ hx_bad
  have hfN_deriv_nz : ∀ x ∈ Set.Ioo (xPlus - ε) xPlus, deriv fN x ≠ 0 := by
    intro x hx hd0
    have hx_ball : x ∈ Metric.ball xPlus δN := hsub_N hx
    have hdx0 := deriv_implicit_comp_eq_zero Metric.isOpen_ball hg_smooth hfN_smooth hfN_zero
      hx_ball hd0
    have hx_Ioo : x ∈ Set.Ioo x_lo xPlus := ⟨by linarith [hx.1], hx.2⟩
    have hx_bad := hno_bad x hx_Ioo (fN x) (hfN_zero x hx_ball) (Or.inl hdx0)
    exact hbad x ⟨by linarith [hx.1], hx.2⟩ hx_bad
  have hfS_d_cont : ContinuousOn (deriv fS) (Set.Ioo (xPlus - ε) xPlus) :=
    (hfS_smooth.continuousOn_deriv_of_isOpen Metric.isOpen_ball (by decide)).mono hsub_S
  have hfN_d_cont : ContinuousOn (deriv fN) (Set.Ioo (xPlus - ε) xPlus) :=
    (hfN_smooth.continuousOn_deriv_of_isOpen Metric.isOpen_ball (by decide)).mono hsub_N
  have hfS_sign := sign_const_on_Ioo (by linarith : xPlus - ε < xPlus) hfS_d_cont hfS_deriv_nz
  have hfN_sign := sign_const_on_Ioo (by linarith : xPlus - ε < xPlus) hfN_d_cont hfN_deriv_nz
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hx_top.eventually (Ioi_mem_nhds (by linarith :
    xPlus - ε < xPlus)))
  have hx_near : ∀ τ ≥ T₁, xFlow τ ∈ Set.Ioo (xPlus - ε) xPlus :=
    fun τ hτ ↦ ⟨hT₁ τ hτ, (hx_mem τ).2⟩
  have hgl_near : ∀ τ ≥ T₁, 0 < g (xFlow τ) l := by
    intro τ hτ
    have hx := hx_near τ hτ
    have hdist : dist (xFlow τ) xPlus < δ_l := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      linarith [hx.1]
    have h1 := hball_l hdist
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hgu_near : ∀ τ ≥ T₁, g (xFlow τ) u < 0 := by
    intro τ hτ
    have hx := hx_near τ hτ
    have hdist : dist (xFlow τ) xPlus < δ_u := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      linarith [hx.1]
    have h1 := hball_u hdist
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_int_lt ((y T₁ - l) / (2 * Real.pi))
  obtain ⟨k₂, hk₂⟩ := exists_int_gt ((y T₁ - u) / (2 * Real.pi))
  set L_lo : ℝ := l + 2 * Real.pi * k₁
  set L_hi : ℝ := u + 2 * Real.pi * k₂
  have hy_lo_T₁ : L_lo < y T₁ := by
    have hmul : (k₁ : ℝ) * (2 * Real.pi) < y T₁ - l := (lt_div_iff₀ Real.two_pi_pos).mp hk₁
    dsimp [L_lo]; linarith
  have hy_hi_T₁ : y T₁ < L_hi := by
    have hmul : y T₁ - u < (k₂ : ℝ) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp hk₂
    dsimp [L_hi]; linarith
  have hbd : ∀ τ ≥ T₁, L_lo ≤ y τ ∧ y τ ≤ L_hi := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · refine (barrier_lt_const_of_pos hτ hy_cont.continuousOn (fun t _ ↦ hy_deriv t)
        (fun t ht heq ↦ ?_) hy_lo_T₁).le
      rw [heq]
      have hper : g (xFlow t) (l + 2 * Real.pi * k₁) = g (xFlow t) l := by
        simpa [mul_comm (2 * Real.pi) (k₁ : ℝ)] using (hg_periodic (xFlow t)).int_mul k₁ l
      rw [show L_lo = l + 2 * Real.pi * k₁ from rfl, hper]
      exact hgl_near t ht.1.le
    · refine (barrier_gt_const_of_neg hτ hy_cont.continuousOn (fun t _ ↦ hy_deriv t)
        (fun t ht heq ↦ ?_) hy_hi_T₁).le
      rw [heq]
      have hper : g (xFlow t) (u + 2 * Real.pi * k₂) = g (xFlow t) u := by
        simpa [mul_comm (2 * Real.pi) (k₂ : ℝ)] using (hg_periodic (xFlow t)).int_mul k₂ u
      rw [show L_hi = u + 2 * Real.pi * k₂ from rfl, hper]
      exact hgu_near t ht.1.le
  have hcross_S : ∀ m : ℤ, ∃ T_m ≥ T₁, ∀ τ ≥ T_m, y τ ≠ fS (xFlow τ) + 2 * Real.pi * m := by
    intro m
    let ψ : ℝ → ℝ := fun τ ↦ fS (xFlow τ) + 2 * Real.pi * m
    let ψ' : ℝ → ℝ := fun τ ↦ deriv fS (xFlow τ) * f (xFlow τ)
    have hψ_cont : ContinuousOn ψ (Set.Ici T₁) :=
      (hfS_smooth.continuousOn.comp hx_cont.continuousOn (fun τ hτ ↦ hsub_S (hx_near τ hτ))).add
        continuousOn_const
    have hψ_deriv : ∀ τ ∈ Set.Ioi T₁, HasDerivAt ψ (ψ' τ) τ := fun τ hτ ↦ by
      have hx_ball : xFlow τ ∈ Metric.ball xPlus δS := hsub_S (hx_near τ hτ.le)
      have hfS_diff : DifferentiableAt ℝ fS (xFlow τ) :=
        (hfS_smooth.differentiableOn (by decide)).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx_ball)
      exact (hfS_diff.hasDerivAt.comp τ (hx_deriv τ)).add_const _
    have hψ_zero : ∀ τ ∈ Set.Ioi T₁, y τ = ψ τ → g (xFlow τ) (y τ) = 0 := by
      intro τ hτ heq
      rw [heq]
      have hper : g (xFlow τ) (fS (xFlow τ) + 2 * Real.pi * m) = g (xFlow τ) (fS (xFlow τ)) := by
        simpa [mul_comm (2 * Real.pi) (m : ℝ)] using
          (hg_periodic (xFlow τ)).int_mul m (fS (xFlow τ))
      rw [show ψ τ = fS (xFlow τ) + 2 * Real.pi * m from rfl, hper]
      exact hfS_zero (xFlow τ) (hsub_S (hx_near τ hτ.le))
    have hψ_sign : (∀ τ ∈ Set.Ioi T₁, 0 < ψ' τ) ∨ (∀ τ ∈ Set.Ioi T₁, ψ' τ < 0) := by
      rcases hfS_sign with hpos | hneg
      · left
        exact fun τ hτ ↦ mul_pos (hpos (xFlow τ) (hx_near τ hτ.le)) (hf_pos τ)
      · right
        exact fun τ hτ ↦ mul_neg_of_neg_of_pos (hneg (xFlow τ) (hx_near τ hτ.le)) (hf_pos τ)
    exact cross_at_most_once_of_nonzero hy_cont hψ_cont (fun τ _ ↦ hy_deriv τ) hψ_deriv
      hψ_zero hψ_sign
  have hcross_N : ∀ m : ℤ, ∃ T_m ≥ T₁, ∀ τ ≥ T_m, y τ ≠ fN (xFlow τ) + 2 * Real.pi * m := by
    intro m
    let ψ : ℝ → ℝ := fun τ ↦ fN (xFlow τ) + 2 * Real.pi * m
    let ψ' : ℝ → ℝ := fun τ ↦ deriv fN (xFlow τ) * f (xFlow τ)
    have hψ_cont : ContinuousOn ψ (Set.Ici T₁) :=
      (hfN_smooth.continuousOn.comp hx_cont.continuousOn (fun τ hτ ↦ hsub_N (hx_near τ hτ))).add
        continuousOn_const
    have hψ_deriv : ∀ τ ∈ Set.Ioi T₁, HasDerivAt ψ (ψ' τ) τ := fun τ hτ ↦ by
      have hx_ball : xFlow τ ∈ Metric.ball xPlus δN := hsub_N (hx_near τ hτ.le)
      have hfN_diff : DifferentiableAt ℝ fN (xFlow τ) :=
        (hfN_smooth.differentiableOn (by decide)).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx_ball)
      exact (hfN_diff.hasDerivAt.comp τ (hx_deriv τ)).add_const _
    have hψ_zero : ∀ τ ∈ Set.Ioi T₁, y τ = ψ τ → g (xFlow τ) (y τ) = 0 := by
      intro τ hτ heq
      rw [heq]
      have hper : g (xFlow τ) (fN (xFlow τ) + 2 * Real.pi * m) = g (xFlow τ) (fN (xFlow τ)) := by
        simpa [mul_comm (2 * Real.pi) (m : ℝ)] using
          (hg_periodic (xFlow τ)).int_mul m (fN (xFlow τ))
      rw [show ψ τ = fN (xFlow τ) + 2 * Real.pi * m from rfl, hper]
      exact hfN_zero (xFlow τ) (hsub_N (hx_near τ hτ.le))
    have hψ_sign : (∀ τ ∈ Set.Ioi T₁, 0 < ψ' τ) ∨ (∀ τ ∈ Set.Ioi T₁, ψ' τ < 0) := by
      rcases hfN_sign with hpos | hneg
      · left
        exact fun τ hτ ↦ mul_pos (hpos (xFlow τ) (hx_near τ hτ.le)) (hf_pos τ)
      · right
        exact fun τ hτ ↦ mul_neg_of_neg_of_pos (hneg (xFlow τ) (hx_near τ hτ.le)) (hf_pos τ)
    exact cross_at_most_once_of_nonzero hy_cont hψ_cont (fun τ _ ↦ hy_deriv τ) hψ_deriv
      hψ_zero hψ_sign
  choose TS hTS_ge hTS using hcross_S
  choose TN hTN_ge hTN using hcross_N
  obtain ⟨M_lo, hM_lo⟩ := exists_int_lt ((L_lo - u) / (2 * Real.pi))
  obtain ⟨M_hi_raw, hM_hi⟩ := exists_int_gt ((L_hi - (u - 2 * Real.pi)) / (2 * Real.pi))
  set M_hi : ℤ := max M_lo M_hi_raw
  have hM_ne : (Finset.Icc M_lo M_hi).Nonempty :=
    ⟨M_lo, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left M_lo M_hi_raw⟩⟩
  set T₂ : ℝ := (Finset.Icc M_lo M_hi).sup' hM_ne (fun m ↦ max (TS m) (TN m))
  have hT₂_ge_T₁ : T₁ ≤ T₂ :=
    (hTS_ge M_lo).trans ((le_max_left _ _).trans
      (Finset.le_sup' (fun m ↦ max (TS m) (TN m))
        (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left M_lo M_hi_raw⟩)))
  have hnz : ∀ τ ≥ T₂, g (xFlow τ) (y τ) ≠ 0 := by
    intro τ hτ h0
    have hτ₁ : T₁ ≤ τ := hT₂_ge_T₁.trans hτ
    have hx_Ioo := hx_near τ hτ₁
    have hx_Icc : xFlow τ ∈ Set.Icc (xPlus - ε₀) xPlus :=
      ⟨by linarith [hx_Ioo.1], hx_Ioo.2.le⟩
    set m : ℤ := toIcoDiv Real.two_pi_pos (u - 2 * Real.pi) (y τ)
    set y₀ : ℝ := toIcoMod Real.two_pi_pos (u - 2 * Real.pi) (y τ)
    have hy₀_mem : y₀ ∈ Set.Ico (u - 2 * Real.pi) u := by
      have hm := toIcoMod_mem_Ico Real.two_pi_pos (u - 2 * Real.pi) (y τ)
      rwa [show u - 2 * Real.pi + 2 * Real.pi = u by ring] at hm
    have hy_shift : y τ = y₀ + 2 * Real.pi * m := by
      have hs := toIcoMod_sub_self Real.two_pi_pos (u - 2 * Real.pi) (y τ)
      dsimp only [y₀, m]
      rw [neg_smul, zsmul_eq_mul] at hs
      linarith
    have hg_y₀ : g (xFlow τ) y₀ = 0 := by
      have hper : g (xFlow τ) (y₀ + 2 * Real.pi * m) = g (xFlow τ) y₀ := by
        simpa [mul_comm (2 * Real.pi) (m : ℝ)] using (hg_periodic (xFlow τ)).int_mul m y₀
      rw [hy_shift, hper] at h0
      exact h0
    have hy_cases := hnull_near (xFlow τ) hx_Icc y₀ ⟨hy₀_mem.1, hy₀_mem.2.le⟩ hg_y₀
    have hm_mem : m ∈ Finset.Icc M_lo M_hi := by
      have hy_bd := hbd τ hτ₁
      have hlo_pi : (M_lo : ℝ) * (2 * Real.pi) < L_lo - u :=
        (lt_div_iff₀ Real.two_pi_pos).mp hM_lo
      have hhi_pi : L_hi - (u - 2 * Real.pi) < (M_hi_raw : ℝ) * (2 * Real.pi) :=
        (div_lt_iff₀ Real.two_pi_pos).mp hM_hi
      have h2pi_lo : (M_lo : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by
        nlinarith [hy₀_mem.2]
      have h2pi_hi : (m : ℝ) * (2 * Real.pi) < (M_hi_raw : ℝ) * (2 * Real.pi) := by
        nlinarith [hy₀_mem.1]
      have hm_lo : M_lo ≤ m := by
        have : (M_lo : ℝ) < (m : ℝ) := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp h2pi_lo
        exact_mod_cast this.le
      have hm_hi : m ≤ M_hi := by
        have : (m : ℝ) < (M_hi_raw : ℝ) := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp h2pi_hi
        have hm_le_raw : m ≤ M_hi_raw := by exact_mod_cast this.le
        exact hm_le_raw.trans (le_max_right _ _)
      exact Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩
    have hτ_m : max (TS m) (TN m) ≤ τ :=
      (Finset.le_sup' (fun k ↦ max (TS k) (TN k)) hm_mem).trans hτ
    rcases hy_cases with hS | hN
    · exact hTS m τ ((le_max_left _ _).trans hτ_m) (by linarith)
    · exact hTN m τ ((le_max_right _ _).trans hτ_m) (by linarith)
  exact limit_of_eventually_nonvanishing_deriv hg_cont hx_cont hx_top hy_deriv
    (fun τ hτ ↦ hbd τ (hT₂_ge_T₁.trans hτ)) hnz

/-- Theorem 3.5 (`verification of (e) thm`): if `N^±_μ, S^±_μ ∉ ℬ` (encoded in
`HasCylinderEquilibria`) and `𝒜 ∪ ℬ` is finite for every `μ ∈ I`, then every non-boundary
trajectory along `xFlow` has single equilibrium `α`- and `ω`-limits. -/
theorem thm_verification_of_e {V : CylinderVectorField} (hreg : IsCylinderReg V)
    (hflow : HasRightwardFlow V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hfin : ∀ μ ∈ V.I, (nullclineHorizSet V μ ∪ nullclineVertSet V μ).Finite) :
    IsHeteroclinicCylinderFlow V xFlow := by
  intro μ hμ y hy_deriv
  set S_bad : Set ℝ := Prod.fst '' (nullclineHorizSet V μ ∪ nullclineVertSet V μ)
  have hS_bad : S_bad.Finite := (hfin μ hμ).image Prod.fst
  refine ⟨?_, ?_⟩
  · have h_rev := omega_limit_of_nullclines (x_lo := -V.xPlus) (xPlus := -V.xMinus)
      (s := sMinus μ) (n := nMinus μ + 2 * Real.pi)
      (f := fun u ↦ V.f (-u)) (g := fun u v ↦ -V.g μ (-u) v)
      (xFlow := fun τ ↦ -xFlow (-τ)) (y := fun τ ↦ y (-τ))
      (((hreg.g_smooth μ hμ).comp ((contDiff_fst.neg).prodMk contDiff_snd)).neg)
      (fun u v ↦ by simp [hreg.g_periodic μ hμ (-u) v])
      (fun τ ↦ by
        have hd := ((hxFlow.hasDeriv (-τ)).comp τ (hasDerivAt_neg τ)).neg
        refine hd.congr_deriv ?_
        simp only [neg_neg]; ring)
      (fun τ ↦ ⟨by linarith [(hxFlow.mem_Ioo (-τ)).2], by linarith [(hxFlow.mem_Ioo (-τ)).1]⟩)
      ((hxFlow.tendsto_bot.comp tendsto_neg_atTop_atBot).neg)
      (fun τ ↦ by simpa using hflow.f_pos (xFlow (-τ)) (hxFlow.mem_Ioo (-τ)))
      (fun τ ↦ by
        have hd := (hy_deriv (-τ)).comp τ (hasDerivAt_neg τ)
        refine hd.congr_deriv ?_
        simp only [neg_neg]; ring)
      (by linarith [(heq.fund_left μ hμ).1, (heq.fund_left μ hμ).2.2])
      (by linarith [(heq.fund_left μ hμ).2.1])
      (fun y' ↦ by
        simp only [neg_neg, neg_eq_zero, heq.eq_left_iff μ hμ y']
        have hper : ((nMinus μ + 2 * Real.pi : ℝ) : Real.Angle) = (nMinus μ : Real.Angle) := by
          simp
        rw [hper, or_comm])
      (by
        have heq_fn : (fun v ↦ -V.g μ (-(-V.xMinus)) v) = fun v ↦ -V.g μ V.xMinus v := by
          ext v; simp
        rw [heq_fn, deriv.fun_neg]
        linarith [heq.deriv_sMinus_neg μ hμ])
      (by
        have heq_fn : (fun v ↦ -V.g μ (-(-V.xMinus)) v) = fun v ↦ -V.g μ V.xMinus v := by
          ext v; simp
        rw [heq_fn, deriv.fun_neg, show nMinus μ + 2 * Real.pi = nMinus μ + 2 * Real.pi * (1 : ℤ)
          by simp, deriv_shift_periodic hreg hμ]
        linarith [heq.deriv_nMinus_pos μ hμ])
      (hS_bad.image Neg.neg)
      (fun u hu y' hg0 hderiv ↦ by
        have hu_orig : -u ∈ Set.Icc V.xMinus V.xPlus := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have hg0' : V.g μ (-u) y' = 0 := by simpa using hg0
        refine ⟨-u, ⟨(-u, (y' : Real.Angle)), ?_, rfl⟩, by simp⟩
        rcases hderiv with hdx | hdy
        · left
          rw [mem_nullclineHorizSet_iff_of_coe hreg hμ rfl]
          refine ⟨hu_orig, hg0', ?_⟩
          have hdiff_g : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ V.g μ p.1 p.2) (-u, y') :=
            (hreg.g_smooth μ hμ).differentiable (by decide) (-u, y')
          have hdiff_p : DifferentiableAt ℝ (fun x' : ℝ ↦ (x', y')) (-u) :=
            (differentiableAt_id : DifferentiableAt ℝ id (-u)).prodMk (differentiableAt_const y')
          have hdiff_x : DifferentiableAt ℝ (fun x' ↦ V.g μ x' y') (-u) := by
            simpa [Function.comp_def] using hdiff_g.comp (-u) hdiff_p
          have hd_chain : HasDerivAt (fun u' ↦ -V.g μ (-u') y')
              (deriv (fun x' ↦ V.g μ x' y') (-u)) u := by
            have h1 := (hdiff_x.hasDerivAt.comp u (hasDerivAt_neg u)).neg
            refine h1.congr_deriv ?_
            ring
          rw [← hd_chain.deriv]
          exact hdx
        · right
          rw [mem_nullclineVertSet_iff_of_coe hreg hμ rfl]
          refine ⟨hu_orig, hg0', ?_⟩
          rw [deriv.fun_neg] at hdy
          linarith)
    obtain ⟨Lm, hLm0, hLm_tend⟩ := h_rev
    refine ⟨Lm, by simpa using hLm0, ?_⟩
    simpa [Function.comp_def, neg_neg] using hLm_tend.comp tendsto_neg_atBot_atTop
  · refine omega_limit_of_nullclines (x_lo := V.xMinus) (xPlus := V.xPlus)
      (s := sPlus μ) (n := nPlus μ) (f := V.f) (g := V.g μ) (xFlow := xFlow) (y := y)
      (hreg.g_smooth μ hμ) (hreg.g_periodic μ hμ) hxFlow.hasDeriv hxFlow.mem_Ioo
      hxFlow.tendsto_top (fun τ ↦ hflow.f_pos (xFlow τ) (hxFlow.mem_Ioo τ)) hy_deriv
      (heq.fund_right μ hμ).2.1 (by linarith [(heq.fund_right μ hμ).1, (heq.fund_right μ hμ).2.2])
      (heq.eq_right_iff μ hμ) (heq.deriv_sPlus_pos μ hμ) (heq.deriv_nPlus_neg μ hμ) hS_bad
      (fun x hx y' hg0 hderiv ↦ by
        have hx_Icc : x ∈ Set.Icc V.xMinus V.xPlus := Ioo_subset_Icc_self hx
        refine ⟨(x, (y' : Real.Angle)), ?_, rfl⟩
        rcases hderiv with hdx | hdy
        · left
          exact (mem_nullclineHorizSet_iff_of_coe hreg hμ rfl).mpr ⟨hx_Icc, hg0, hdx⟩
        · right
          exact (mem_nullclineVertSet_iff_of_coe hreg hμ rfl).mpr ⟨hx_Icc, hg0, hdy⟩)

end

end Papers.arxiv_2112_00073


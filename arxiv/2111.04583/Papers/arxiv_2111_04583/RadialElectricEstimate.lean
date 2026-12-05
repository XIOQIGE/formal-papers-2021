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

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# A Priori Estimates for the Radial Electric Field

This module formalizes Section 2.1 of Jang, Strain, and Wong (`arXiv:2111.04583`) under standard
Lean axioms: reusable 2D momentum integration, Leibniz differentiation, integration by parts, and
weighted Vlasov moment balance on `Vec2`, the cylindrical continuity equation, total charge
conservation, the Gauss–Ampère formula for $E_r(t, R)$, the sharp uniform bound
$|E_r(t, R)| \le \frac{1}{r_1}\|f^0\|_{L^1} + |\lambda|$, and the vacuum counterexample for
$\lambda < 0$.

## Main declarations

- `Papers.«arxiv-2111.04583».integral_vec2_eq_iterated_intervalIntegral`,
  `Papers.«arxiv-2111.04583».integral_vec2_mul_fderiv_coord_zero`,
  `Papers.«arxiv-2111.04583».integral_vec2_mul_fderiv_coord_one`,
  `Papers.«arxiv-2111.04583».hasDerivWithinAt_integral_vec2_of_support`,
  `Papers.«arxiv-2111.04583».vlasov_weighted_continuity_eq`:
  2D momentum Fubini, integration by parts, Leibniz differentiation, and weighted moment balance.
- `Papers.«arxiv-2111.04583».chargeDensity_continuity_eq`,
  `Papers.«arxiv-2111.04583».radial_charge_conservation`,
  `Papers.«arxiv-2111.04583».radial_charge_eq_radialMassL1`:
  continuity equation $\partial_t \rho + \frac{1}{r}\partial_r(r j_r) = 0$ and charge
  conservation.
- `Papers.«arxiv-2111.04583».radialElectricField_inner_boundary`,
  `Papers.«arxiv-2111.04583».radialElectricField_eq`,
  `Papers.«arxiv-2111.04583».abs_radialElectricField_le`,
  `Papers.«arxiv-2111.04583».exists_counterexample_prop2_1_neg_lambda`:
  Gauss–Ampère formula, uniform $E_r$ estimate, and negative-$\lambda$ vacuum counterexample.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Calculus on compact rectangles and relativistic kinematics on `Vec2` -/

/-- Fundamental Theorem of Calculus on $[a, b]$ ($a \le b$) for continuous `derivWithin`. -/
theorem integral_eq_sub_of_hasDerivWithinAt_Icc {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hg' : ContinuousOn g' (Icc a b)) :
    ∫ x in a..b, g' x = g b - g a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx ↦ (hd x hx).continuousWithinAt)
    (fun x hx ↦ (hd x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (hg'.intervalIntegrable_of_Icc hab)

private theorem continuousOn_intervalIntegral_of_isCompact {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) {a b : ℝ} {g : X → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (K ×ˢ uIcc a b)) :
    ContinuousOn (fun x ↦ ∫ t in a..b, g x t) K := by
  have hunif := (hK.prod isCompact_uIcc).uniformContinuousOn_of_continuous hg
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  set L : ℝ := |b - a| + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / L) (div_pos hε hL)
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  have hint_y : IntervalIntegrable (fun t ↦ g y t) volume a b :=
    (hg.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hy, ht⟩).intervalIntegrable
  have hint_x : IntervalIntegrable (fun t ↦ g x t) volume a b :=
    (hg.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx, ht⟩).intervalIntegrable
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_y hint_x]
  calc ‖∫ t in a..b, (g y t - g x t)‖
      ≤ (ε / L) * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [← dist_eq_norm]
        exact (hδ (y, t) ⟨hy, uIoc_subset_uIcc ht⟩ (x, t) ⟨hx, uIoc_subset_uIcc ht⟩
          (by simpa [Prod.dist_eq] using hdist)).le
    _ < (ε / L) * L := mul_lt_mul_of_pos_left (by dsimp only [L]; linarith) (div_pos hε hL)
    _ = ε := div_mul_cancel₀ ε hL.ne'

private theorem integral_integral_swap_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    (∫ y in c..d, ∫ x in a..b, g x y) = ∫ x in a..b, ∫ y in c..d, g x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact (MeasureTheory.integral_integral_swap hint).symm

private theorem hasDerivWithinAt_prod_curve {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {γ₁ : ℝ → X} {γ₂ : ℝ → Y} {J : Set ℝ} {τ₀ : ℝ}
    {v₁ : X} {v₂ : Y} (h₁ : HasDerivWithinAt γ₁ v₁ J τ₀) (h₂ : HasDerivWithinAt γ₂ v₂ J τ₀) :
    HasDerivWithinAt (fun τ ↦ (γ₁ τ, γ₂ τ)) (v₁, v₂) J τ₀ := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at h₁ h₂ ⊢
  refine (h₁.prodMk h₂).congr_fderiv ?_
  ext <;> simp [ContinuousLinearMap.prod_apply]

private theorem contDiffOn_fst_derivWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {S : Set E} (hS : UniqueDiffOn ℝ S) {g : ℝ → E → ℝ}
    (hg : ContDiffOn ℝ 1 (fun z : ℝ × E ↦ g z.1 z.2) (Icc a b ×ˢ S)) :
    (∀ t ∈ Icc a b, ∀ y ∈ S,
      HasDerivWithinAt (fun τ ↦ g τ y) (derivWithin (fun τ ↦ g τ y) (Icc a b) t) (Icc a b) t) ∧
    ContinuousOn (fun z : ℝ × E ↦ derivWithin (fun τ ↦ g τ z.2) (Icc a b) z.1)
      (Icc a b ×ˢ S) := by
  have hdom : UniqueDiffOn ℝ (Icc a b ×ˢ S) := (uniqueDiffOn_Icc hab).prod hS
  have hdf : ∀ t ∈ Icc a b, ∀ y ∈ S,
      HasDerivWithinAt (fun τ ↦ g τ y)
        (fderivWithin ℝ (fun z : ℝ × E ↦ g z.1 z.2) (Icc a b ×ˢ S) (t, y) (1, 0)) (Icc a b) t :=
    fun t ht y hy ↦ (HasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hg.differentiableOn one_ne_zero (t, y) ⟨ht, hy⟩).hasFDerivWithinAt)
      (hasDerivWithinAt_prod_curve (hasDerivWithinAt_id t (Icc a b))
        (hasDerivWithinAt_const t (Icc a b) y))
      (fun τ (hτ : τ ∈ Icc a b) ↦ (⟨hτ, hy⟩ : (τ, y) ∈ Icc a b ×ˢ S))).congr
      (f₁ := fun τ ↦ g τ y) (fun _ _ ↦ rfl) rfl
  have heq : ∀ t ∈ Icc a b, ∀ y ∈ S,
      derivWithin (fun τ ↦ g τ y) (Icc a b) t =
        fderivWithin ℝ (fun z : ℝ × E ↦ g z.1 z.2) (Icc a b ×ˢ S) (t, y) (1, 0) :=
    fun t ht y hy ↦ (hdf t ht y hy).derivWithin (uniqueDiffOn_Icc hab t ht)
  exact ⟨fun t ht y hy ↦ heq t ht y hy ▸ hdf t ht y hy,
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).continuous.comp_continuousOn
      (hg.continuousOn_fderivWithin hdom le_rfl)).congr fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ heq t ht y hy⟩

/-- Joint continuity of the first partial `derivWithin` of a $C^1$ function on
$[a, b] \times [c, d]$. -/
theorem continuousOn_derivWithin_fst_of_contDiffOn_prod {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ u τ q.2) (Icc a b) q.1)
      (Icc a b ×ˢ Icc c d) :=
  (contDiffOn_fst_derivWithin hab (uniqueDiffOn_Icc hcd) hu).2

/-- Joint continuity of the second partial `derivWithin` of a $C^1$ function on
$[a, b] \times [c, d]$. -/
theorem continuousOn_derivWithin_snd_of_contDiffOn_prod {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ u q.1 s) (Icc c d) q.2)
      (Icc a b ×ˢ Icc c d) :=
  (continuousOn_derivWithin_fst_of_contDiffOn_prod hcd hab (u := fun s τ ↦ u τ s)
    (hu.comp (contDiffOn_snd.prodMk contDiffOn_fst) fun _ h ↦ ⟨h.2, h.1⟩)).comp
    continuous_swap.continuousOn fun _ h ↦ ⟨h.2, h.1⟩

/-- Partial derivative in the first variable of a $C^1$ function on $[a, b] \times [c, d]$. -/
theorem hasDerivWithinAt_fst_of_contDiffOn_prod {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc a b ×ˢ Icc c d))
    {t r : ℝ} (ht : t ∈ Icc a b) (hr : r ∈ Icc c d) :
    HasDerivWithinAt (fun τ ↦ u τ r) (derivWithin (fun τ ↦ u τ r) (Icc a b) t) (Icc a b) t :=
  (contDiffOn_fst_derivWithin hab (uniqueDiffOn_Icc hcd) hu).1 t ht r hr

/-- Partial derivative in the second variable of a $C^1$ function on $[a, b] \times [c, d]$. -/
theorem hasDerivWithinAt_snd_of_contDiffOn_prod {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc a b ×ˢ Icc c d))
    {t r : ℝ} (ht : t ∈ Icc a b) (hr : r ∈ Icc c d) :
    HasDerivWithinAt (fun s ↦ u t s) (derivWithin (fun s ↦ u t s) (Icc c d) r) (Icc c d) r :=
  (contDiffOn_fst_derivWithin hcd (uniqueDiffOn_Icc hab) (g := fun s τ ↦ u τ s)
    (hu.comp (contDiffOn_snd.prodMk contDiffOn_fst) fun _ h ↦ ⟨h.2, h.1⟩)).1 r hr t ht

/-- Basis decomposition `vec2 x y = x • vec2 1 0 + y • vec2 0 1` on `Vec2`. -/
theorem vec2_eq_smul_add_smul (x y : ℝ) : vec2 x y = x • vec2 1 0 + y • vec2 0 1 := by
  ext i; fin_cases i <;> simp [vec2_def]

/-- Continuity of `(x, y) ↦ vec2 x y`. -/
theorem continuous_vec2_uncurry : Continuous (fun q : ℝ × ℝ ↦ vec2 q.1 q.2) := by
  rw [show (fun q : ℝ × ℝ ↦ vec2 q.1 q.2) = fun q ↦ q.1 • vec2 1 0 + q.2 • vec2 0 1 from
    funext fun q ↦ vec2_eq_smul_add_smul q.1 q.2]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

/-- Derivative of `s ↦ vec2 s y` with respect to the first coordinate. -/
theorem hasDerivAt_vec2_fst (x y : ℝ) : HasDerivAt (fun s : ℝ ↦ vec2 s y) (vec2 1 0) x := by
  rw [show (fun s : ℝ ↦ vec2 s y) = fun s ↦ s • vec2 1 0 + y • vec2 0 1 from
    funext fun s ↦ vec2_eq_smul_add_smul s y]
  simpa [one_smul] using ((hasDerivAt_id x).smul_const (vec2 1 0)).add_const (y • vec2 0 1)

/-- Derivative of `s ↦ vec2 x s` with respect to the second coordinate. -/
theorem hasDerivAt_vec2_snd (x y : ℝ) : HasDerivAt (fun s : ℝ ↦ vec2 x s) (vec2 0 1) y := by
  rw [show (fun s : ℝ ↦ vec2 x s) = fun s ↦ x • vec2 1 0 + s • vec2 0 1 from
    funext fun s ↦ vec2_eq_smul_add_smul x s]
  simpa [one_smul] using ((hasDerivAt_id y).smul_const (vec2 0 1)).const_add (x • vec2 1 0)

private theorem hasDerivAt_comp_vec2_fst {g : Vec2 → ℝ} {x y : ℝ}
    (hg : DifferentiableAt ℝ g (vec2 x y)) :
    HasDerivAt (fun s ↦ g (vec2 s y)) (fderiv ℝ g (vec2 x y) (vec2 1 0)) x :=
  (HasFDerivAt.comp_hasDerivAt x hg.hasFDerivAt
    (hasDerivAt_vec2_fst x y)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private theorem hasDerivAt_comp_vec2_snd {g : Vec2 → ℝ} {x y : ℝ}
    (hg : DifferentiableAt ℝ g (vec2 x y)) :
    HasDerivAt (fun s ↦ g (vec2 x s)) (fderiv ℝ g (vec2 x y) (vec2 0 1)) y :=
  (HasFDerivAt.comp_hasDerivAt y hg.hasFDerivAt
    (hasDerivAt_vec2_snd x y)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Smoothness of the first coordinate projection `p ↦ p 0` on `Vec2`. -/
theorem contDiff_coord_zero : ContDiff ℝ ∞ (fun p : Vec2 ↦ p 0) := by
  rw [show (fun p : Vec2 ↦ p 0) = fun p ↦ innerSL ℝ (vec2 1 0) p from funext fun p ↦ by
    rw [innerSL_apply_apply, inner_vec2_eq, vec2_zero_apply, vec2_one_apply]; ring]
  exact (innerSL ℝ (vec2 1 0)).contDiff

/-- Smoothness of the second coordinate projection `p ↦ p 1` on `Vec2`. -/
theorem contDiff_coord_one : ContDiff ℝ ∞ (fun p : Vec2 ↦ p 1) := by
  rw [show (fun p : Vec2 ↦ p 1) = fun p ↦ innerSL ℝ (vec2 0 1) p from funext fun p ↦ by
    rw [innerSL_apply_apply, inner_vec2_eq, vec2_zero_apply, vec2_one_apply]; ring]
  exact (innerSL ℝ (vec2 0 1)).contDiff

/-- Smoothness of the relativistic Lorentz factor $p^0 = \sqrt{1 + \|p\|^2}$ on `Vec2`. -/
theorem contDiff_lorentzFactor_vec2 :
    ContDiff ℝ ∞ (MeasureTheory.lorentzFactor (E := Vec2)) := by
  rw [show (MeasureTheory.lorentzFactor (E := Vec2)) = fun p ↦ (1 + ‖p‖ ^ 2) ^ (1 / 2 : ℝ) from
    funext fun p ↦ by rw [MeasureTheory.lorentzFactor_def, Real.sqrt_eq_rpow]]
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun p ↦ by positivity

/-- Fréchet derivative $D p^0(p)[w] = (p^0)^{-1} \langle p, w \rangle$ on `Vec2`. -/
theorem hasFDerivAt_lorentzFactor_vec2 (p : Vec2) :
    HasFDerivAt (MeasureTheory.lorentzFactor (E := Vec2))
      ((MeasureTheory.lorentzFactor p)⁻¹ • innerSL ℝ p) p := by
  have hev : (MeasureTheory.lorentzFactor (E := Vec2)) =ᶠ[𝓝 p]
      fun q : Vec2 ↦ (1 + ‖q‖ ^ 2) ^ (1 / 2 : ℝ) :=
    Eventually.of_forall fun q ↦ by rw [MeasureTheory.lorentzFactor_def, Real.sqrt_eq_rpow]
  refine (((TauCeti.hasStrictFDerivAt_one_add_norm_sq_rpow (1 / 2 : ℝ) p).hasFDerivAt
    ).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext w; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hrpow : (1 + ‖p‖ ^ 2) ^ ((1 / 2 : ℝ) - 1) = (MeasureTheory.lorentzFactor p)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← MeasureTheory.lorentzFactor_def]
  rw [hrpow]; ring

/-- Directional derivative $\partial_{p_r} p^0 = \hat{p}_r$ on `Vec2`. -/
theorem fderiv_lorentzFactor_vec2_coord_zero (p : Vec2) :
    fderiv ℝ (MeasureTheory.lorentzFactor (E := Vec2)) p (vec2 1 0) = relVelR p := by
  rw [(hasFDerivAt_lorentzFactor_vec2 p).fderiv, smul_apply, innerSL_apply_apply,
    inner_vec2_eq, vec2_zero_apply, vec2_one_apply, smul_eq_mul, relVelR_apply]
  ring

/-- Directional derivative $\partial_{p_\theta} p^0 = \hat{p}_\theta$ on `Vec2`. -/
theorem fderiv_lorentzFactor_vec2_coord_one (p : Vec2) :
    fderiv ℝ (MeasureTheory.lorentzFactor (E := Vec2)) p (vec2 0 1) = relVelTheta p := by
  rw [(hasFDerivAt_lorentzFactor_vec2 p).fderiv, smul_apply, innerSL_apply_apply,
    inner_vec2_eq, vec2_zero_apply, vec2_one_apply, smul_eq_mul, relVelTheta_apply]
  ring

/-- Smoothness of the radial relativistic velocity $\hat{p}_r = p_r / p^0$ on `Vec2`. -/
theorem contDiff_relVelR : ContDiff ℝ ∞ relVelR := by
  rw [show relVelR = fun p : Vec2 ↦ p 0 / MeasureTheory.lorentzFactor p from funext relVelR_apply]
  exact contDiff_coord_zero.div contDiff_lorentzFactor_vec2
    fun p ↦ (MeasureTheory.lorentzFactor_pos p).ne'

/-- Smoothness of the angular relativistic velocity $\hat{p}_\theta$ on `Vec2`. -/
theorem contDiff_relVelTheta : ContDiff ℝ ∞ relVelTheta := by
  rw [show relVelTheta = fun p : Vec2 ↦ p 1 / MeasureTheory.lorentzFactor p from
    funext relVelTheta_apply]
  exact contDiff_coord_one.div contDiff_lorentzFactor_vec2
    fun p ↦ (MeasureTheory.lorentzFactor_pos p).ne'

/-! ### 2. Reusable 2D momentum integration, differentiation under the integral, and IBP -/

private theorem integral_real_eq_intervalIntegral_of_abs_ge {φ : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ t : ℝ, R ≤ |t| → φ t = 0) :
    ∫ t : ℝ, φ t = ∫ t in (-R)..R, φ t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hsupp t ?_
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
  exact ht.elim (fun h ↦ (by linarith : R ≤ -t).trans (neg_le_abs t))
    (fun h ↦ h.le.trans (le_abs_self t))

/-- Converts $\int_{\mathbb{R}^2} G(p)\,dp$ on `Vec2` to $\int_{-R}^R \int_{-R}^R G(x, y)\,dy\,dx$
for continuous $G$ vanishing outside $(-R, R)^2$. -/
theorem integral_vec2_eq_iterated_intervalIntegral {G : Vec2 → ℝ} {R : ℝ}
    (hG : Continuous G) (hR : 0 ≤ R)
    (hsupp : ∀ p : Vec2, R ≤ |p 0| ∨ R ≤ |p 1| → G p = 0) :
    ∫ p : Vec2, G p = ∫ x in (-R)..R, ∫ y in (-R)..R, G (vec2 x y) := by
  let e : Vec2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    ((MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 2))).symm e
  have he_symm : ∀ q : ℝ × ℝ, e.symm q = vec2 q.1 q.2 :=
    fun ⟨_, _⟩ ↦ by ext i; fin_cases i <;> rfl
  rw [← hmp_symm.integral_comp']
  simp_rw [he_symm]
  have hcs : HasCompactSupport (fun q : ℝ × ℝ ↦ G (vec2 q.1 q.2)) := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R ×ˢ Icc (-R) R)
      (isCompact_Icc.prod isCompact_Icc) fun ⟨x, y⟩ hne ↦ ?_
    have hnot : ¬ (R ≤ |(vec2 x y) 0| ∨ R ≤ |(vec2 x y) 1|) :=
      fun h ↦ Function.mem_support.mp hne (hsupp _ h)
    rw [vec2_zero_apply, vec2_one_apply, not_or, not_le, not_le, abs_lt, abs_lt] at hnot
    exact ⟨⟨hnot.1.1.le, hnot.1.2.le⟩, ⟨hnot.2.1.le, hnot.2.2.le⟩⟩
  have hint : Integrable (fun q : ℝ × ℝ ↦ G (vec2 q.1 q.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hG.comp continuous_vec2_uncurry).integrable_of_hasCompactSupport hcs
  change ∫ q : ℝ × ℝ, G (vec2 q.1 q.2) ∂volume = _
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint]
  simp_rw [fun x : ℝ ↦ integral_real_eq_intervalIntegral_of_abs_ge hR fun y hy ↦
    hsupp (vec2 x y) (Or.inr (by simpa [vec2_one_apply] using hy))]
  refine integral_real_eq_intervalIntegral_of_abs_ge hR fun x hx ↦ ?_
  simp [fun y : ℝ ↦ hsupp (vec2 x y) (Or.inl (by simpa [vec2_zero_apply] using hx))]

/-- Ball-support specialization of `integral_vec2_eq_iterated_intervalIntegral` over
$[-(R_p + 1), R_p + 1]^2$. -/
theorem integral_vec2_eq_iterated_intervalIntegral_of_norm_gt {G : Vec2 → ℝ} {Rp : ℝ}
    (hG : Continuous G) (hRp : 0 ≤ Rp) (hsupp : ∀ p : Vec2, Rp < ‖p‖ → G p = 0) :
    ∫ p : Vec2, G p =
      ∫ x in (-(Rp + 1))..(Rp + 1), ∫ y in (-(Rp + 1))..(Rp + 1), G (vec2 x y) :=
  integral_vec2_eq_iterated_intervalIntegral hG (by positivity) fun p hp ↦ hsupp p (hp.elim
    (fun h0 ↦ (by linarith : Rp < Rp + 1).trans_le (h0.trans (abs_coord_zero_le_norm p)))
    (fun h1 ↦ (by linarith : Rp < Rp + 1).trans_le (h1.trans (abs_coord_one_le_norm p))))

/-- Bochner integrability on `Vec2` of a continuous function supported in
$\overline{B}(0, R_p)$. -/
theorem integrable_vec2_of_norm_gt {G : Vec2 → ℝ} {Rp : ℝ}
    (hG : Continuous G) (hRp : 0 ≤ Rp) (hsupp : ∀ p : Vec2, Rp < ‖p‖ → G p = 0) :
    Integrable G volume := by
  have _ := hRp
  refine hG.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec2) Rp) ?_)
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact Function.mem_support.mp hp (hsupp p (not_le.mp hlt))

private theorem fderiv_eq_zero_of_eq_zero_norm_gt {ψ : Vec2 → ℝ} {Rp : ℝ}
    (hsupp : ∀ p : Vec2, Rp < ‖p‖ → ψ p = 0) {p : Vec2} (hp : Rp < ‖p‖) (v : Vec2) :
    fderiv ℝ ψ p v = 0 := by
  have hev : ψ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
    exact hsupp q hq
  rw [((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hev).fderiv, zero_apply]

/-- Vanishing of $\int_{\mathbb{R}^2} \partial_{p_r}\psi(p)\,dp = 0$ under compact support. -/
theorem integral_vec2_fderiv_coord_zero_eq_zero {ψ : Vec2 → ℝ} {Rp : ℝ}
    (hψ : Differentiable ℝ ψ) (hψ' : Continuous (fun p ↦ fderiv ℝ ψ p (vec2 1 0)))
    (hRp : 0 ≤ Rp) (hsupp : ∀ p : Vec2, Rp < ‖p‖ → ψ p = 0) :
    ∫ p : Vec2, fderiv ℝ ψ p (vec2 1 0) = 0 := by
  set R : ℝ := Rp + 1
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hRpR : Rp < R := by dsimp only [R]; linarith
  have hsupp' : ∀ p : Vec2, R ≤ |p 0| ∨ R ≤ |p 1| → fderiv ℝ ψ p (vec2 1 0) = 0 := fun p hp ↦
    fderiv_eq_zero_of_eq_zero_norm_gt hsupp (hp.elim
      (fun h0 ↦ hRpR.trans_le (h0.trans (abs_coord_zero_le_norm p)))
      (fun h1 ↦ hRpR.trans_le (h1.trans (abs_coord_one_le_norm p)))) _
  have hrect : ContinuousOn (Function.uncurry fun x y ↦ fderiv ℝ ψ (vec2 x y) (vec2 1 0))
      (Icc (-R) R ×ˢ Icc (-R) R) := (hψ'.comp continuous_vec2_uncurry).continuousOn
  rw [integral_vec2_eq_iterated_intervalIntegral hψ' hR hsupp',
    ← integral_integral_swap_Icc (by linarith) (by linarith) hrect]
  have hy_zero : ∀ y : ℝ, (∫ x in (-R)..R, fderiv ℝ ψ (vec2 x y) (vec2 1 0)) = 0 := fun y ↦ by
    have hint : IntervalIntegrable (fun x ↦ fderiv ℝ ψ (vec2 x y) (vec2 1 0)) volume (-R) R :=
      (hψ'.comp (continuous_vec2_uncurry.comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable (-R) R
    have h1 : ψ (vec2 R y) = 0 := hsupp _ (hRpR.trans_le
      (by simpa [vec2_zero_apply, abs_of_nonneg hR] using abs_coord_zero_le_norm (vec2 R y)))
    have h2 : ψ (vec2 (-R) y) = 0 := hsupp _ (hRpR.trans_le
      (by simpa [vec2_zero_apply, abs_neg, abs_of_nonneg hR] using
        abs_coord_zero_le_norm (vec2 (-R) y)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_comp_vec2_fst (hψ (vec2 x y))) hint, h1, h2, sub_self]
  simp [hy_zero]

/-- Vanishing of $\int_{\mathbb{R}^2} \partial_{p_\theta}\psi(p)\,dp = 0$ under compact
support. -/
theorem integral_vec2_fderiv_coord_one_eq_zero {ψ : Vec2 → ℝ} {Rp : ℝ}
    (hψ : Differentiable ℝ ψ) (hψ' : Continuous (fun p ↦ fderiv ℝ ψ p (vec2 0 1)))
    (hRp : 0 ≤ Rp) (hsupp : ∀ p : Vec2, Rp < ‖p‖ → ψ p = 0) :
    ∫ p : Vec2, fderiv ℝ ψ p (vec2 0 1) = 0 := by
  set R : ℝ := Rp + 1
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hRpR : Rp < R := by dsimp only [R]; linarith
  have hsupp' : ∀ p : Vec2, R ≤ |p 0| ∨ R ≤ |p 1| → fderiv ℝ ψ p (vec2 0 1) = 0 := fun p hp ↦
    fderiv_eq_zero_of_eq_zero_norm_gt hsupp (hp.elim
      (fun h0 ↦ hRpR.trans_le (h0.trans (abs_coord_zero_le_norm p)))
      (fun h1 ↦ hRpR.trans_le (h1.trans (abs_coord_one_le_norm p)))) _
  rw [integral_vec2_eq_iterated_intervalIntegral hψ' hR hsupp']
  have hx_zero : ∀ x : ℝ, (∫ y in (-R)..R, fderiv ℝ ψ (vec2 x y) (vec2 0 1)) = 0 := fun x ↦ by
    have hint : IntervalIntegrable (fun y ↦ fderiv ℝ ψ (vec2 x y) (vec2 0 1)) volume (-R) R :=
      (hψ'.comp (continuous_vec2_uncurry.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable (-R) R
    have h1 : ψ (vec2 x R) = 0 := hsupp _ (hRpR.trans_le
      (by simpa [vec2_one_apply, abs_of_nonneg hR] using abs_coord_one_le_norm (vec2 x R)))
    have h2 : ψ (vec2 x (-R)) = 0 := hsupp _ (hRpR.trans_le
      (by simpa [vec2_one_apply, abs_neg, abs_of_nonneg hR] using
        abs_coord_one_le_norm (vec2 x (-R))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_comp_vec2_snd (hψ (vec2 x y))) hint, h1, h2, sub_self]
  simp [hx_zero]

private theorem integral_vec2_mul_fderiv_of_zero {v : Vec2}
    (hvanish : ∀ (ψ : Vec2 → ℝ) (Rp : ℝ), Differentiable ℝ ψ →
      Continuous (fun p ↦ fderiv ℝ ψ p v) → 0 ≤ Rp →
      (∀ p : Vec2, Rp < ‖p‖ → ψ p = 0) → ∫ p : Vec2, fderiv ℝ ψ p v = 0)
    {Φ g : Vec2 → ℝ} {Rp : ℝ}
    (hΦ : Differentiable ℝ Φ) (hΦ' : Continuous (fun p ↦ fderiv ℝ Φ p v))
    (hg : Differentiable ℝ g) (hg' : Continuous (fun p ↦ fderiv ℝ g p v))
    (hRp : 0 ≤ Rp) (hsupp : ∀ p : Vec2, Rp < ‖p‖ → g p = 0) :
    ∫ p : Vec2, Φ p * fderiv ℝ g p v = -∫ p : Vec2, fderiv ℝ Φ p v * g p := by
  have hprod : ∀ p : Vec2, fderiv ℝ (fun q ↦ Φ q * g q) p v =
      Φ p * fderiv ℝ g p v + fderiv ℝ Φ p v * g p := fun p ↦ by
    rw [((hΦ p).hasFDerivAt.fun_mul (hg p).hasFDerivAt).fderiv, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have hzero := hvanish (fun q ↦ Φ q * g q) Rp (hΦ.fun_mul hg)
    (by simp_rw [hprod]; exact (hΦ.continuous.fun_mul hg').add (hΦ'.fun_mul hg.continuous))
    hRp (fun p hp ↦ by rw [hsupp p hp, mul_zero])
  simp_rw [hprod] at hzero
  have hint1 : Integrable (fun p ↦ Φ p * fderiv ℝ g p v) volume :=
    integrable_vec2_of_norm_gt (Rp := Rp + 1) (hΦ.continuous.fun_mul hg') (by positivity)
      fun p hp ↦ by
        rw [fderiv_eq_zero_of_eq_zero_norm_gt hsupp ((by linarith : Rp < Rp + 1).trans hp) v,
          mul_zero]
  have hint2 : Integrable (fun p ↦ fderiv ℝ Φ p v * g p) volume :=
    integrable_vec2_of_norm_gt (Rp := Rp) (hΦ'.fun_mul hg.continuous) hRp
      fun p hp ↦ by rw [hsupp p hp, mul_zero]
  rw [MeasureTheory.integral_add hint1 hint2] at hzero; linarith

/-- Momentum integration by parts in $p_r$. -/
theorem integral_vec2_mul_fderiv_coord_zero {Φ g : Vec2 → ℝ} {Rp : ℝ}
    (hΦ : Differentiable ℝ Φ) (hΦ' : Continuous (fun p ↦ fderiv ℝ Φ p (vec2 1 0)))
    (hg : Differentiable ℝ g) (hg' : Continuous (fun p ↦ fderiv ℝ g p (vec2 1 0)))
    (hRp : 0 ≤ Rp) (hsupp : ∀ p : Vec2, Rp < ‖p‖ → g p = 0) :
    ∫ p : Vec2, Φ p * fderiv ℝ g p (vec2 1 0) =
      -∫ p : Vec2, fderiv ℝ Φ p (vec2 1 0) * g p :=
  integral_vec2_mul_fderiv_of_zero
    (fun _ _ h1 h2 h3 h4 ↦ integral_vec2_fderiv_coord_zero_eq_zero h1 h2 h3 h4)
    hΦ hΦ' hg hg' hRp hsupp

/-- Momentum integration by parts in $p_\theta$. -/
theorem integral_vec2_mul_fderiv_coord_one {Φ g : Vec2 → ℝ} {Rp : ℝ}
    (hΦ : Differentiable ℝ Φ) (hΦ' : Continuous (fun p ↦ fderiv ℝ Φ p (vec2 0 1)))
    (hg : Differentiable ℝ g) (hg' : Continuous (fun p ↦ fderiv ℝ g p (vec2 0 1)))
    (hRp : 0 ≤ Rp) (hsupp : ∀ p : Vec2, Rp < ‖p‖ → g p = 0) :
    ∫ p : Vec2, Φ p * fderiv ℝ g p (vec2 0 1) =
      -∫ p : Vec2, fderiv ℝ Φ p (vec2 0 1) * g p :=
  integral_vec2_mul_fderiv_of_zero
    (fun _ _ h1 h2 h3 h4 ↦ integral_vec2_fderiv_coord_one_eq_zero h1 h2 h3 h4)
    hΦ hΦ' hg hg' hRp hsupp

/-- Continuity on $[0, T] \times [r_1, r_2]$ of
$(t, r) \mapsto \int_{\mathbb{R}^2} H(t, r, p)\,dp$ under uniform compact momentum support. -/
theorem continuousOn_integral_vec2_param {T r₁ r₂ Rp : ℝ} {H : ℝ → ℝ → Vec2 → ℝ}
    (hH : ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ H z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hRp : 0 ≤ Rp)
    (hsupp : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → H t r p = 0) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ p : Vec2, H q.1 q.2 p) (Icc 0 T ×ˢ Icc r₁ r₂) := by
  set K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc r₁ r₂
  set R : ℝ := Rp + 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hR_le : -R ≤ R := by dsimp only [R]; linarith
  have hcont_xy : ContinuousOn
      (Function.uncurry fun z : (ℝ × ℝ) × ℝ ↦ fun y : ℝ ↦ H z.1.1 z.1.2 (vec2 z.2 y))
      ((K ×ˢ Icc (-R) R) ×ˢ uIcc (-R) R) := by
    refine hH.comp (continuousOn_fst.fst.fst.prodMk (continuousOn_fst.fst.snd.prodMk
      (continuous_vec2_uncurry.continuousOn.comp
        (continuousOn_fst.snd.prodMk continuousOn_snd) (mapsTo_univ _ _)))) ?_
    rintro ⟨⟨⟨t, r⟩, _⟩, _⟩ ⟨⟨⟨ht, hr⟩, _⟩, _⟩; exact ⟨ht, hr, mem_univ _⟩
  have hcont_inner : ContinuousOn
      (Function.uncurry fun q : ℝ × ℝ ↦ fun x : ℝ ↦ ∫ y in (-R)..R, H q.1 q.2 (vec2 x y))
      (K ×ˢ uIcc (-R) R) := by
    rw [uIcc_of_le hR_le]
    exact continuousOn_intervalIntegral_of_isCompact (hK.prod isCompact_Icc) hcont_xy
  refine (continuousOn_intervalIntegral_of_isCompact hK hcont_inner).congr ?_
  rintro ⟨t, r⟩ ⟨ht, hr⟩
  have hHp : Continuous (fun p : Vec2 ↦ H t r p) :=
    continuousOn_univ.mp (hH.comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun p _ ↦ ⟨ht, hr, mem_univ p⟩)
  exact integral_vec2_eq_iterated_intervalIntegral_of_norm_gt hHp hRp (hsupp t ht r hr)

/-- Leibniz rule for differentiating $s \mapsto \int_{\mathbb{R}^2} w(p) g(s, p)\,dp$ within
$[a, b]$ ($a < b$) under uniform compact momentum support. -/
theorem hasDerivWithinAt_integral_vec2_of_support {a b Rp : ℝ} (hab : a < b)
    {w : Vec2 → ℝ} (hw : Continuous w) {g : ℝ → Vec2 → ℝ}
    (hg : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ g z.1 z.2) (Icc a b ×ˢ univ))
    (hRp : 0 ≤ Rp) (hsupp : ∀ s ∈ Icc a b, ∀ p : Vec2, Rp < ‖p‖ → g s p = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ ∫ p : Vec2, w p * g s p)
      (∫ p : Vec2, w p * derivWithin (fun s ↦ g s p) (Icc a b) s₀) (Icc a b) s₀ := by
  obtain ⟨hgs_deriv, hgs_cont⟩ := contDiffOn_fst_derivWithin hab uniqueDiffOn_univ hg
  have hgs_supp : ∀ s ∈ Icc a b, ∀ p : Vec2, Rp < ‖p‖ →
      derivWithin (fun τ ↦ g τ p) (Icc a b) s = 0 := fun s hs p hp ↦
    ((hasDerivWithinAt_const s (Icc a b) (0 : ℝ)).congr
      (fun τ hτ ↦ hsupp τ hτ p hp) (hsupp s hs p hp)).derivWithin (uniqueDiffOn_Icc hab s hs)
  set R : ℝ := Rp + 1
  have hR_le : -R ≤ R := by dsimp only [R]; linarith
  have hcont_outer : ∀ (h : ℝ → Vec2 → ℝ),
      ContinuousOn (fun z : ℝ × Vec2 ↦ h z.1 z.2) (Icc a b ×ˢ univ) →
      ContinuousOn (Function.uncurry fun x τ ↦ ∫ y in (-R)..R, w (vec2 x y) * h τ (vec2 x y))
        (Icc (-R) R ×ˢ Icc a b) := fun h hh ↦ by
    refine continuousOn_intervalIntegral_of_isCompact (isCompact_Icc.prod isCompact_Icc) ?_
    rw [uIcc_of_le hR_le]
    exact ((hw.comp (continuous_vec2_uncurry.comp
      (continuous_fst.fst.prodMk continuous_snd))).continuousOn).fun_mul
      (hh.comp (continuousOn_fst.snd.prodMk
        ((continuous_vec2_uncurry.comp (continuous_fst.fst.prodMk continuous_snd)).continuousOn))
        fun _ hz ↦ ⟨hz.1.2, mem_univ _⟩)
  have hinner_deriv : ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ ∫ y in (-R)..R, w (vec2 x y) * g τ (vec2 x y))
        (∫ y in (-R)..R, w (vec2 x y) * derivWithin (fun τ ↦ g τ (vec2 x y)) (Icc a b) s)
        (Icc a b) s := fun x _ s hs ↦ by
    have hw_y : ContinuousOn (fun q : ℝ × ℝ ↦ w (vec2 x q.1)) (Icc (-R) R ×ˢ Icc a b) :=
      (hw.comp (continuous_vec2_uncurry.comp
        (continuous_const.prodMk continuous_fst))).continuousOn
    have hmap_y : ContinuousOn (fun q : ℝ × ℝ ↦ (q.2, vec2 x q.1)) (Icc (-R) R ×ˢ Icc a b) :=
      continuousOn_snd.prodMk
        (continuous_vec2_uncurry.comp (continuous_const.prodMk continuous_fst)).continuousOn
    have hF : ContinuousOn (Function.uncurry fun y τ ↦ w (vec2 x y) * g τ (vec2 x y))
        (Icc (-R) R ×ˢ Icc a b) :=
      hw_y.fun_mul (hg.continuousOn.comp hmap_y fun _ hq ↦ ⟨hq.2, mem_univ _⟩)
    have hFt : ContinuousOn
        (Function.uncurry fun y τ ↦
          w (vec2 x y) * derivWithin (fun σ ↦ g σ (vec2 x y)) (Icc a b) τ)
        (Icc (-R) R ×ˢ Icc a b) :=
      hw_y.fun_mul (hgs_cont.comp hmap_y fun _ hq ↦ ⟨hq.2, mem_univ _⟩)
    exact (intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF hFt
      (fun y _ τ hτ ↦ (hgs_deriv τ hτ (vec2 x y) (mem_univ _)).const_mul (w (vec2 x y))) hs
      (Eventually.of_forall fun _ ↦ ⟨le_rfl, hR_le⟩)
      (Eventually.of_forall fun _ ↦ ⟨hR_le, le_rfl⟩)
      (hasDerivWithinAt_const s (Icc a b) (-R))
      (hasDerivWithinAt_const s (Icc a b) R)).congr_deriv (by ring)
  have houter := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
    (hcont_outer g hg.continuousOn)
    (hcont_outer (fun τ p ↦ derivWithin (fun σ ↦ g σ p) (Icc a b) τ) hgs_cont) hinner_deriv hs₀
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, hR_le⟩)
    (Eventually.of_forall fun _ ↦ ⟨hR_le, le_rfl⟩)
    (hasDerivWithinAt_const s₀ (Icc a b) (-R)) (hasDerivWithinAt_const s₀ (Icc a b) R)
  have heq_fun : EqOn (fun s ↦ ∫ p : Vec2, w p * g s p)
      (fun s ↦ ∫ x in (-R)..R, ∫ y in (-R)..R, w (vec2 x y) * g s (vec2 x y)) (Icc a b) :=
    fun s hs ↦ integral_vec2_eq_iterated_intervalIntegral_of_norm_gt
      (hw.fun_mul (continuousOn_univ.mp (hg.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun p _ ↦ ⟨hs, mem_univ p⟩)))
      hRp fun p hp ↦ by rw [hsupp s hs p hp, mul_zero]
  have heq_deriv : (∫ p : Vec2, w p * derivWithin (fun s ↦ g s p) (Icc a b) s₀) =
      ∫ x in (-R)..R, ∫ y in (-R)..R,
        w (vec2 x y) * derivWithin (fun σ ↦ g σ (vec2 x y)) (Icc a b) s₀ :=
    integral_vec2_eq_iterated_intervalIntegral_of_norm_gt
      (hw.fun_mul (continuousOn_univ.mp (hgs_cont.comp
        (continuousOn_const.prodMk continuousOn_id) fun p _ ↦ ⟨hs₀, mem_univ p⟩)))
      hRp fun p hp ↦ by rw [hgs_supp s₀ hs₀ p hp, mul_zero]
  exact (houter.congr heq_fun (heq_fun hs₀)).congr_deriv (by rw [heq_deriv]; ring)

/-- Joint continuity on $[0, T] \times [r_1, r_2] \times \mathbb{R}^2$ of $\partial_t f$. -/
theorem continuousOn_derivWithin_time_phase {r₁ r₂ T : ℝ} (hr : r₁ < r₂) (hT : 0 < T)
    {f : ℝ → ℝ → Vec2 → ℝ}
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ derivWithin (fun τ ↦ f τ z.2.1 z.2.2) (Icc 0 T) z.1)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ) :=
  (contDiffOn_fst_derivWithin hT ((uniqueDiffOn_Icc hr).prod uniqueDiffOn_univ)
    (g := fun (t : ℝ) (q : ℝ × Vec2) ↦ f t q.1 q.2) hf).2

/-- Joint continuity on $[0, T] \times [r_1, r_2] \times \mathbb{R}^2$ of $\partial_r f$. -/
theorem continuousOn_derivWithin_radius_phase {r₁ r₂ T : ℝ} (hr : r₁ < r₂) (hT : 0 < T)
    {f : ℝ → ℝ → Vec2 → ℝ}
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ derivWithin (fun s ↦ f z.1 s z.2.2) (Icc r₁ r₂) z.2.1)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ) := by
  have hsw : ContDiff ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ (z.2.1, z.1, z.2.2)) :=
    contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)
  exact (contDiffOn_fst_derivWithin hr ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
    (g := fun (r : ℝ) (q : ℝ × Vec2) ↦ f q.1 r q.2)
    (hf.comp (hsw.contDiffOn (s := Icc r₁ r₂ ×ˢ Icc 0 T ×ˢ univ))
      fun _ hz ↦ ⟨hz.2.1, hz.1, hz.2.2⟩)).2.comp
    (hsw.continuous.continuousOn (s := Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    fun _ hz ↦ ⟨hz.2.1, hz.1, hz.2.2⟩

/-- Momentum slice $q \mapsto f(t, r, q)$ is $C^1$ on `Vec2` for $(t, r) \in [0, T] \times
[r_1, r_2]$. -/
theorem contDiff_momentum_slice {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : r ∈ Icc r₁ r₂) :
    ContDiff ℝ 1 (fun q : Vec2 ↦ f t r q) :=
  contDiffOn_univ.mp (hf.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
    fun q _ ↦ ⟨ht, hr, mem_univ q⟩)

/-- Time differentiation under $\int_{\mathbb{R}^2} w(p) f(t, r, p)\,dp$. -/
theorem hasDerivWithinAt_time_moment {r₁ r₂ T Rp : ℝ} (hT : 0 < T)
    {w : Vec2 → ℝ} (hw : Continuous w) {f : ℝ → ℝ → Vec2 → ℝ}
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hRp : 0 ≤ Rp)
    (hsupp : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    HasDerivWithinAt (fun τ ↦ ∫ p : Vec2, w p * f τ r p)
      (∫ p : Vec2, w p * derivWithin (fun τ ↦ f τ r p) (Icc 0 T) t) (Icc 0 T) t :=
  hasDerivWithinAt_integral_vec2_of_support hT hw
    (hf.comp ((contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      (s := Icc 0 T ×ˢ univ)) fun _ hz ↦ ⟨hz.1, hr_mem, mem_univ _⟩)
    hRp (fun τ hτ p hp ↦ hsupp τ hτ r hr_mem p hp) ht

/-- Radial differentiation under $\int_{\mathbb{R}^2} w(p) f(t, r, p)\,dp$. -/
theorem hasDerivWithinAt_radius_moment {r₁ r₂ T Rp : ℝ} (hr : r₁ < r₂)
    {w : Vec2 → ℝ} (hw : Continuous w) {f : ℝ → ℝ → Vec2 → ℝ}
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hRp : 0 ≤ Rp)
    (hsupp : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    HasDerivWithinAt (fun s ↦ ∫ p : Vec2, w p * f t s p)
      (∫ p : Vec2, w p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r) (Icc r₁ r₂) r :=
  hasDerivWithinAt_integral_vec2_of_support hr hw
    (hf.comp ((contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
      (s := Icc r₁ r₂ ×ˢ univ)) fun _ hz ↦ ⟨ht, hz.1, mem_univ _⟩)
    hRp (fun s hs p hp ↦ hsupp t ht s hs p hp) hr_mem

/-! ### 3. Weighted Vlasov moment balance, continuity equation, and charge conservation -/

/-- Smoothness of `p ↦ radialForce Er Bbar r p` on `Vec2`. -/
theorem contDiff_radialForce (Er Bbar r : ℝ) : ContDiff ℝ ∞ (radialForce Er Bbar r) := by
  rw [show radialForce Er Bbar r = fun p : Vec2 ↦
      Er + relVelTheta p * Bbar + MeasureTheory.lorentzFactor p * relVelTheta p ^ 2 / r from
    funext (radialForce_apply Er Bbar r)]
  exact (contDiff_const.add (contDiff_relVelTheta.mul contDiff_const)).add
    ((contDiff_lorentzFactor_vec2.mul (contDiff_relVelTheta.pow 2)).div_const r)

/-- Smoothness of `p ↦ angularForce Eθ Bbar r p` on `Vec2`. -/
theorem contDiff_angularForce (Eθ Bbar r : ℝ) : ContDiff ℝ ∞ (angularForce Eθ Bbar r) := by
  rw [show angularForce Eθ Bbar r = fun p : Vec2 ↦
      Eθ - relVelR p * Bbar - MeasureTheory.lorentzFactor p * relVelR p * relVelTheta p / r from
    funext (angularForce_apply Eθ Bbar r)]
  exact (contDiff_const.sub (contDiff_relVelR.mul contDiff_const)).sub
    (((contDiff_lorentzFactor_vec2.mul contDiff_relVelR).mul contDiff_relVelTheta).div_const r)

/-- Exact momentum-space divergence $\partial_{p_r} F_r + \partial_{p_\theta} F_\theta =
-\hat{p}_r / r$ for $r \ne 0$. -/
theorem fderiv_radialForce_add_fderiv_angularForce (Er Eθ Bbar r : ℝ) (hr : r ≠ 0) (p : Vec2) :
    fderiv ℝ (radialForce Er Bbar r) p (vec2 1 0) +
      fderiv ℝ (angularForce Eθ Bbar r) p (vec2 0 1) = -(1 / r) * relVelR p := by
  set x₀ : ℝ := p 0
  set y₀ : ℝ := p 1
  have hp_eta : vec2 x₀ y₀ = p := vec2_eta p
  have hγ_ne : MeasureTheory.lorentzFactor p ≠ 0 := (MeasureTheory.lorentzFactor_pos p).ne'
  have hγ_ne' : MeasureTheory.lorentzFactor (vec2 x₀ y₀) ≠ 0 := hp_eta.symm ▸ hγ_ne
  have hd_γx : HasDerivAt (fun x ↦ MeasureTheory.lorentzFactor (vec2 x y₀))
      (x₀ / MeasureTheory.lorentzFactor p) x₀ :=
    (hasDerivAt_comp_vec2_fst (hasFDerivAt_lorentzFactor_vec2 (vec2 x₀ y₀)).differentiableAt)
      |>.congr_deriv (by rw [hp_eta, fderiv_lorentzFactor_vec2_coord_zero, relVelR_apply])
  have hd_γy : HasDerivAt (fun y ↦ MeasureTheory.lorentzFactor (vec2 x₀ y))
      (y₀ / MeasureTheory.lorentzFactor p) y₀ :=
    (hasDerivAt_comp_vec2_snd (hasFDerivAt_lorentzFactor_vec2 (vec2 x₀ y₀)).differentiableAt)
      |>.congr_deriv (by rw [hp_eta, fderiv_lorentzFactor_vec2_coord_one, relVelTheta_apply])
  have hd_rad_lhs : HasDerivAt (fun x ↦ radialForce Er Bbar r (vec2 x y₀))
      (fderiv ℝ (radialForce Er Bbar r) p (vec2 1 0)) x₀ :=
    (hasDerivAt_comp_vec2_fst ((contDiff_radialForce Er Bbar r).differentiable (by simp) _))
      |>.congr_deriv (by rw [hp_eta])
  have hd_rad_rhs : HasDerivAt (fun x ↦ radialForce Er Bbar r (vec2 x y₀))
      ((y₀ * Bbar + y₀ ^ 2 / r) *
        (-(x₀ / MeasureTheory.lorentzFactor p) / MeasureTheory.lorentzFactor p ^ 2)) x₀ := by
    have heq : (fun x ↦ radialForce Er Bbar r (vec2 x y₀)) = fun x ↦
        Er + (y₀ * Bbar + y₀ ^ 2 / r) * (MeasureTheory.lorentzFactor (vec2 x y₀))⁻¹ := by
      ext x; rw [radialForce_eq_div_lorentzFactor, relVelTheta_apply, vec2_one_apply]
      field_simp [hr, (MeasureTheory.lorentzFactor_pos (vec2 x y₀)).ne']; ring
    rw [heq]
    exact (((hd_γx.inv hγ_ne').const_mul (y₀ * Bbar + y₀ ^ 2 / r)).const_add Er).congr_deriv
      (by rw [hp_eta])
  have hd_ang_lhs : HasDerivAt (fun y ↦ angularForce Eθ Bbar r (vec2 x₀ y))
      (fderiv ℝ (angularForce Eθ Bbar r) p (vec2 0 1)) y₀ :=
    (hasDerivAt_comp_vec2_snd ((contDiff_angularForce Eθ Bbar r).differentiable (by simp) _))
      |>.congr_deriv (by rw [hp_eta])
  have hd_ang_rhs : HasDerivAt (fun y ↦ angularForce Eθ Bbar r (vec2 x₀ y))
      (-(x₀ * Bbar *
          (-(y₀ / MeasureTheory.lorentzFactor p) / MeasureTheory.lorentzFactor p ^ 2)) -
        (x₀ / r) * (1 * (MeasureTheory.lorentzFactor p)⁻¹ +
          y₀ * (-(y₀ / MeasureTheory.lorentzFactor p) / MeasureTheory.lorentzFactor p ^ 2)))
      y₀ := by
    have heq : (fun y ↦ angularForce Eθ Bbar r (vec2 x₀ y)) = fun y ↦
        Eθ - x₀ * Bbar * (MeasureTheory.lorentzFactor (vec2 x₀ y))⁻¹ -
          (x₀ / r) * (y * (MeasureTheory.lorentzFactor (vec2 x₀ y))⁻¹) := by
      ext y
      rw [angularForce_eq_div_lorentzFactor, relVelR_apply, vec2_zero_apply, vec2_one_apply]
      field_simp [hr, (MeasureTheory.lorentzFactor_pos (vec2 x₀ y)).ne']
    rw [heq]
    have hinv := hd_γy.inv hγ_ne'
    exact (((hasDerivAt_const y₀ Eθ).sub (hinv.const_mul (x₀ * Bbar))).sub
      (((hasDerivAt_id y₀).fun_mul hinv).const_mul (x₀ / r))).congr_deriv
      (by dsimp only [id_eq, Pi.inv_apply]; rw [hp_eta]; ring)
  rw [hd_rad_lhs.unique hd_rad_rhs, hd_ang_lhs.unique hd_ang_rhs, relVelR_apply]
  have hsq : MeasureTheory.lorentzFactor p ^ 2 = 1 + x₀ ^ 2 + y₀ ^ 2 := by
    rw [MeasureTheory.sq_lorentzFactor, norm_sq_eq_coords]; ring
  field_simp [hr, hγ_ne]; nlinarith

/-- Weighted cylindrical moment balance for any $C^1$ momentum weight $w$:
$\partial_t \int w f\,dp + \frac{1}{r}\partial_r\left(r \int w \hat{p}_r f\,dp\right) =
\int (\partial_{p_r} w \cdot F_r + \partial_{p_\theta} w \cdot F_\theta) f\,dp$. -/
theorem vlasov_weighted_continuity_eq {r₁ r₂ T : ℝ} {Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} {w : Vec2 → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hw : ContDiff ℝ 1 w)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ ∫ p : Vec2, w p * f τ r p) (Icc 0 T) t +
        (1 / r) * derivWithin (fun s ↦ s * ∫ p : Vec2, w p * relVelR p * f t s p)
          (Icc r₁ r₂) r =
        ∫ p : Vec2, (fderiv ℝ w p (vec2 1 0) * radialForce (Er t r) (B t r + Bext t r) r p +
          fderiv ℝ w p (vec2 0 1) * angularForce (Eθ t r) (B t r + Bext t r) r p) * f t r p := by
  obtain ⟨hf_c1, hvlasov_eq⟩ := isVlasovSolutionOn_def r₁ r₂ T Bext f Er Eθ B ▸ hvlasov
  obtain ⟨Rp, hRp, hRp_supp⟩ := hsupp
  intro t ht r hr_mem
  have hr_ne : r ≠ 0 := (hr₁.trans_le hr_mem.1).ne'
  have hd_t := (hasDerivWithinAt_time_moment hT hw.continuous hf_c1 hRp hRp_supp ht
    hr_mem).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hd_jr := hasDerivWithinAt_radius_moment hr
    (hw.continuous.fun_mul contDiff_relVelR.continuous) hf_c1 hRp hRp_supp ht hr_mem
  have hd_rjr : derivWithin (fun s ↦ s * ∫ p : Vec2, w p * relVelR p * f t s p) (Icc r₁ r₂) r =
      (∫ p : Vec2, w p * relVelR p * f t r p) +
        r * ∫ p : Vec2, w p * relVelR p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r := by
    simpa [one_mul] using ((hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul hd_jr).derivWithin
      (uniqueDiffOn_Icc hr r hr_mem)
  have hf_p : ContDiff ℝ 1 (fun q : Vec2 ↦ f t r q) := contDiff_momentum_slice hf_c1 ht hr_mem
  have hf_df := hf_p.continuous_fderiv one_ne_zero
  set Fr : Vec2 → ℝ := radialForce (Er t r) (B t r + Bext t r) r
  set Fθ : Vec2 → ℝ := angularForce (Eθ t r) (B t r + Bext t r) r
  have hFr : ContDiff ℝ 1 Fr := (contDiff_radialForce _ _ _).of_le (by simp)
  have hFθ : ContDiff ℝ 1 Fθ := (contDiff_angularForce _ _ _).of_le (by simp)
  have hΦr : ContDiff ℝ 1 (fun p ↦ w p * Fr p) := hw.mul hFr
  have hΦθ : ContDiff ℝ 1 (fun p ↦ w p * Fθ p) := hw.mul hFθ
  have hev0 : Continuous (ContinuousLinearMap.apply ℝ ℝ (vec2 1 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ (vec2 1 0)).continuous
  have hev1 : Continuous (ContinuousLinearMap.apply ℝ ℝ (vec2 0 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (vec2 0 1)).continuous
  have hibp_r := integral_vec2_mul_fderiv_coord_zero (hΦr.differentiable one_ne_zero)
    (hev0.comp (hΦr.continuous_fderiv one_ne_zero)) (hf_p.differentiable one_ne_zero)
    (hev0.comp hf_df) hRp (hRp_supp t ht r hr_mem)
  have hibp_θ := integral_vec2_mul_fderiv_coord_one (hΦθ.differentiable one_ne_zero)
    (hev1.comp (hΦθ.continuous_fderiv one_ne_zero)) (hf_p.differentiable one_ne_zero)
    (hev1.comp hf_df) hRp (hRp_supp t ht r hr_mem)
  have hdr_cont : Continuous (fun p : Vec2 ↦ derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r) :=
    continuousOn_univ.mp ((continuousOn_derivWithin_radius_phase hr hT hf_c1).comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun p _ ↦ ⟨ht, hr_mem, mem_univ p⟩)
  have hint_supp : ∀ {G : Vec2 → ℝ}, Continuous G → (∀ p : Vec2, Rp + 1 < ‖p‖ → G p = 0) →
      Integrable G volume := fun hG h0 ↦ integrable_vec2_of_norm_gt hG (by positivity) h0
  have hRp1 : ∀ {p : Vec2}, Rp + 1 < ‖p‖ → Rp < ‖p‖ :=
    fun hp ↦ (by linarith : Rp < Rp + 1).trans hp
  have hf_zero : ∀ {p : Vec2}, Rp + 1 < ‖p‖ → f t r p = 0 :=
    fun hp ↦ hRp_supp t ht r hr_mem _ (hRp1 hp)
  have hint_dr : Integrable
      (fun p : Vec2 ↦ w p * relVelR p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r) volume :=
    hint_supp ((hw.continuous.fun_mul contDiff_relVelR.continuous).fun_mul hdr_cont) fun p hp ↦ by
      have hz := ((hasDerivWithinAt_const r (Icc r₁ r₂) (0 : ℝ)).congr
        (fun s hs ↦ hRp_supp t ht s hs p (hRp1 hp)) (hf_zero hp)).derivWithin
        (uniqueDiffOn_Icc hr r hr_mem)
      rw [hz, mul_zero]
  have hint_Fr : Integrable
      (fun p : Vec2 ↦ (w p * Fr p) * fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 1 0)) volume :=
    hint_supp (hΦr.continuous.fun_mul (hev0.comp hf_df)) fun p hp ↦ by
      rw [fderiv_eq_zero_of_eq_zero_norm_gt (hRp_supp t ht r hr_mem) (hRp1 hp) _, mul_zero]
  have hint_Fθ : Integrable
      (fun p : Vec2 ↦ (w p * Fθ p) * fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 0 1)) volume :=
    hint_supp (hΦθ.continuous.fun_mul (hev1.comp hf_df)) fun p hp ↦ by
      rw [fderiv_eq_zero_of_eq_zero_norm_gt (hRp_supp t ht r hr_mem) (hRp1 hp) _, mul_zero]
  have hint_FrFθ : Integrable
      (fun p : Vec2 ↦ (w p * Fr p) * fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 1 0) +
        (w p * Fθ p) * fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 0 1)) volume :=
    hint_Fr.add hint_Fθ
  have hint_dΦr : Integrable
      (fun p : Vec2 ↦ fderiv ℝ (fun q ↦ w q * Fr q) p (vec2 1 0) * f t r p) volume :=
    hint_supp ((hev0.comp (hΦr.continuous_fderiv one_ne_zero)).fun_mul hf_p.continuous)
      fun _ hp ↦ by rw [hf_zero hp, mul_zero]
  have hint_dΦθ : Integrable
      (fun p : Vec2 ↦ fderiv ℝ (fun q ↦ w q * Fθ q) p (vec2 0 1) * f t r p) volume :=
    hint_supp ((hev1.comp (hΦθ.continuous_fderiv one_ne_zero)).fun_mul hf_p.continuous)
      fun _ hp ↦ by rw [hf_zero hp, mul_zero]
  have hint_rhs : Integrable
      (fun p : Vec2 ↦ (fderiv ℝ w p (vec2 1 0) * Fr p + fderiv ℝ w p (vec2 0 1) * Fθ p) *
        f t r p) volume :=
    hint_supp ((((hev0.comp (hw.continuous_fderiv one_ne_zero)).fun_mul hFr.continuous).add
      ((hev1.comp (hw.continuous_fderiv one_ne_zero)).fun_mul hFθ.continuous)).fun_mul
      hf_p.continuous) fun _ hp ↦ by rw [hf_zero hp, mul_zero]
  have hint_jr : Integrable (fun p : Vec2 ↦ (1 / r) * (w p * relVelR p * f t r p)) volume :=
    hint_supp (continuous_const.fun_mul
      ((hw.continuous.fun_mul contDiff_relVelR.continuous).fun_mul hf_p.continuous))
      fun _ hp ↦ by rw [hf_zero hp, mul_zero, mul_zero]
  have hpt : (fun p : Vec2 ↦ w p * derivWithin (fun τ ↦ f τ r p) (Icc 0 T) t) =
      fun p : Vec2 ↦ -(w p * relVelR p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r +
        ((w p * Fr p) * fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 1 0) +
          (w p * Fθ p) * fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 0 1))) := by
    ext p; linear_combination w p * hvlasov_eq t ht r hr_mem p
  have hd_mul : ∀ {g : Vec2 → ℝ} (hg : ContDiff ℝ 1 g) (p v : Vec2),
      fderiv ℝ (fun q ↦ w q * g q) p v = w p * fderiv ℝ g p v + fderiv ℝ w p v * g p :=
    fun hg p v ↦ by
      rw [(((hw.differentiable one_ne_zero p).hasFDerivAt).fun_mul
        ((hg.differentiable one_ne_zero p).hasFDerivAt)).fderiv, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have hd_sum : (fun p : Vec2 ↦
        fderiv ℝ (fun q ↦ w q * Fr q) p (vec2 1 0) * f t r p +
          fderiv ℝ (fun q ↦ w q * Fθ q) p (vec2 0 1) * f t r p) =
      fun p : Vec2 ↦ (fderiv ℝ w p (vec2 1 0) * Fr p + fderiv ℝ w p (vec2 0 1) * Fθ p) * f t r p -
        (1 / r) * (w p * relVelR p * f t r p) := by
    ext p
    have hdiv := fderiv_radialForce_add_fderiv_angularForce (Er t r) (Eθ t r)
      (B t r + Bext t r) r hr_ne p
    rw [hd_mul hFr p (vec2 1 0), hd_mul hFθ p (vec2 0 1)]
    dsimp only [Fr, Fθ]; linear_combination w p * f t r p * hdiv
  rw [hd_t, hpt, MeasureTheory.integral_neg, MeasureTheory.integral_add hint_dr hint_FrFθ,
    MeasureTheory.integral_add hint_Fr hint_Fθ, hibp_r, hibp_θ, hd_rjr]
  have hcomb : -((∫ p : Vec2, w p * relVelR p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r) +
        ((-∫ p : Vec2, fderiv ℝ (fun q ↦ w q * Fr q) p (vec2 1 0) * f t r p) +
          -∫ p : Vec2, fderiv ℝ (fun q ↦ w q * Fθ q) p (vec2 0 1) * f t r p)) +
      1 / r * ((∫ p : Vec2, w p * relVelR p * f t r p) +
        r * ∫ p : Vec2, w p * relVelR p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r) =
      ((∫ p : Vec2, fderiv ℝ (fun q ↦ w q * Fr q) p (vec2 1 0) * f t r p) +
        ∫ p : Vec2, fderiv ℝ (fun q ↦ w q * Fθ q) p (vec2 0 1) * f t r p) +
      (1 / r) * ∫ p : Vec2, w p * relVelR p * f t r p := by
    field_simp [hr_ne]; ring
  rw [hcomb, ← MeasureTheory.integral_add hint_dΦr hint_dΦθ, hd_sum,
    MeasureTheory.integral_sub hint_rhs hint_jr, MeasureTheory.integral_const_mul]
  ring

/-- Cylindrical continuity equation $\partial_t \rho + \frac{1}{r}\partial_r(r j_r) = 0$. -/
theorem chargeDensity_continuity_eq {r₁ r₂ T : ℝ} {Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ chargeDensity f τ r) (Icc 0 T) t +
        (1 / r) * derivWithin (fun s ↦ s * radialCurrent f t s) (Icc r₁ r₂) r = 0 := by
  intro t ht r hr_mem
  have hw := vlasov_weighted_continuity_eq hr₁ hr hT (contDiff_const (c := (1 : ℝ))) hvlasov
    hsupp t ht r hr_mem
  have hf0 : ∀ p : Vec2, fderiv ℝ (fun _ : Vec2 ↦ (1 : ℝ)) p = 0 := fun _ ↦ fderiv_const_apply 1
  simp only [one_mul, hf0, zero_apply, zero_mul, add_zero, MeasureTheory.integral_zero] at hw
  simpa [chargeDensity_apply, radialCurrent_apply] using hw

/-- Conservation of total radially weighted charge
$\int_{r_1}^{r_2} r \rho(t, r)\,dr = \int_{r_1}^{r_2} r \rho(0, r)\,dr$. -/
theorem radial_charge_conservation {r₁ r₂ T : ℝ} {Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0) :
    ∀ t ∈ Icc 0 T, ∫ r in r₁..r₂, r * chargeDensity f t r =
      ∫ r in r₁..r₂, r * chargeDensity f 0 r := by
  have hcont_eq := chargeDensity_continuity_eq hr₁ hr hT hvlasov hsupp
  obtain ⟨hf_c1, _⟩ := isVlasovSolutionOn_def r₁ r₂ T Bext f Er Eθ B ▸ hvlasov
  obtain ⟨Rp, hRp, hRp_supp⟩ := hsupp
  have hrho_cont : ContinuousOn (fun q : ℝ × ℝ ↦ chargeDensity f q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
    simpa [chargeDensity_apply] using continuousOn_integral_vec2_param hf_c1.continuousOn hRp
      hRp_supp
  have hcongr_t : ∀ r, EqOn (fun u ↦ chargeDensity f u r)
      (fun u ↦ ∫ p : Vec2, (1 : ℝ) * f u r p) (Icc 0 T) :=
    fun _ _ _ ↦ by simp [chargeDensity_apply]
  have hrho_deriv : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun u ↦ chargeDensity f u r)
        (derivWithin (fun u ↦ chargeDensity f u r) (Icc 0 T) t) (Icc 0 T) t :=
    fun t ht r hr_mem ↦ by
      have hd := (hasDerivWithinAt_time_moment hT continuous_const hf_c1 hRp hRp_supp ht
        hr_mem).congr (hcongr_t r) (hcongr_t r ht)
      exact hd.congr_deriv (hd.derivWithin (uniqueDiffOn_Icc hT t ht)).symm
  have hdrho_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ chargeDensity f τ q.2) (Icc 0 T) q.1)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
    refine (continuousOn_integral_vec2_param
      (continuousOn_derivWithin_time_phase hr hT hf_c1) hRp fun t ht r hr_mem p hp ↦
        ((hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr
          (fun τ hτ ↦ hRp_supp τ hτ r hr_mem p hp) (hRp_supp t ht r hr_mem p hp)).derivWithin
          (uniqueDiffOn_Icc hT t ht)).congr fun q hq ↦ ?_
    simpa [one_mul] using ((hasDerivWithinAt_time_moment hT continuous_const hf_c1 hRp hRp_supp
      hq.1 hq.2).congr (hcongr_t q.2) (hcongr_t q.2 hq.1)).derivWithin
      (uniqueDiffOn_Icc hT q.1 hq.1)
  have hd_zero : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun σ ↦ ∫ r in r₁..r₂, r * chargeDensity f σ r) 0 (Icc 0 T) τ := by
    intro τ hτ
    have hF : ContinuousOn (Function.uncurry fun r σ ↦ r * chargeDensity f σ r)
        (Icc r₁ r₂ ×ˢ Icc 0 T) :=
      continuousOn_fst.fun_mul
        (hrho_cont.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)
    have hFt : ContinuousOn
        (Function.uncurry fun r σ ↦ r * derivWithin (fun u ↦ chargeDensity f u r) (Icc 0 T) σ)
        (Icc r₁ r₂ ×ˢ Icc 0 T) :=
      continuousOn_fst.fun_mul
        (hdrho_cont.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)
    refine (intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF hFt
      (fun r hr_mem σ hσ ↦ (hrho_deriv σ hσ r hr_mem).const_mul r) hτ
      (Eventually.of_forall fun _ ↦ ⟨le_rfl, hr.le⟩)
      (Eventually.of_forall fun _ ↦ ⟨hr.le, le_rfl⟩)
      (hasDerivWithinAt_const τ (Icc 0 T) r₁)
      (hasDerivWithinAt_const τ (Icc 0 T) r₂)).congr_deriv ?_
    have hrew : EqOn (fun r ↦ r * derivWithin (fun u ↦ chargeDensity f u r) (Icc 0 T) τ)
        (fun r ↦ -derivWithin (fun s ↦ s * radialCurrent f τ s) (Icc r₁ r₂) r) (Icc r₁ r₂) :=
      fun r hr_mem ↦ by
        have hm := congrArg (r * ·) (hcont_eq τ hτ r hr_mem)
        field_simp [(hr₁.trans_le hr_mem.1).ne'] at hm; linarith
    have hd_rjr : ∀ r ∈ Icc r₁ r₂,
        HasDerivWithinAt (fun s ↦ -(s * radialCurrent f τ s))
          (-derivWithin (fun s ↦ s * radialCurrent f τ s) (Icc r₁ r₂) r) (Icc r₁ r₂) r :=
      fun r hr_mem ↦ by
        have hd_jr := (hasDerivWithinAt_radius_moment hr contDiff_relVelR.continuous hf_c1 hRp
          hRp_supp hτ hr_mem).congr
          (fun s _ ↦ radialCurrent_apply f τ s) (radialCurrent_apply f τ r)
        have hprod := (hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul hd_jr
        exact (hprod.congr_deriv (hprod.derivWithin (uniqueDiffOn_Icc hr r hr_mem)).symm).neg
    have hcont_rjr : ContinuousOn
        (fun r ↦ -derivWithin (fun s ↦ s * radialCurrent f τ s) (Icc r₁ r₂) r) (Icc r₁ r₂) :=
      (continuousOn_id.fun_mul (hdrho_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr_mem ↦ ⟨hτ, hr_mem⟩)).congr hrew.symm
    have hjr1 : radialCurrent f τ r₁ = 0 := by simp [radialCurrent_apply, (hbdry τ hτ · |>.1)]
    have hjr2 : radialCurrent f τ r₂ = 0 := by simp [radialCurrent_apply, (hbdry τ hτ · |>.2)]
    rw [intervalIntegral.integral_congr (fun r hr_u ↦ hrew (uIcc_of_le hr.le ▸ hr_u)),
      integral_eq_sub_of_hasDerivWithinAt_Icc hr.le hd_rjr hcont_rjr, hjr1, hjr2]
    ring
  intro t ht
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc ht.1
    (fun τ hτ ↦ (hd_zero τ ⟨hτ.1, hτ.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
    continuousOn_const
  rw [intervalIntegral.integral_zero] at hftc; linarith

/-- Identification of $\int_{r_1}^{r_2} r \rho(0, r)\,dr$ with `radialMassL1 r₁ r₂ f₀` when
$f(0, r, p) = f^0(r, p) \ge 0$. -/
theorem radial_charge_eq_radialMassL1 {r₁ r₂ : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {f₀ : ℝ → Vec2 → ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hf₀ : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f 0 r p = f₀ r p)
    (hnonneg : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p) :
    ∫ r in r₁..r₂, r * chargeDensity f 0 r = radialMassL1 r₁ r₂ f₀ := by
  have _ := hr₁
  rw [radialMassL1_apply]
  refine intervalIntegral.integral_congr (uIcc_of_le hr ▸ fun r hr_mem ↦ ?_)
  dsimp only
  rw [chargeDensity_apply, ← MeasureTheory.integral_const_mul]
  congr 1; ext p; rw [hf₀ r hr_mem p, abs_of_nonneg (hnonneg r hr_mem p)]

/-! ### 4. Gauss–Ampère formula, uniform $E_r$ bound, and negative-$\lambda$ counterexample -/

/-- Conservation of the inner boundary radial electric field $E_r(t, r_1) = \lambda$ when $f$
vanishes at $r = r_1$. -/
theorem radialElectricField_inner_boundary {r₁ r₂ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr : r₁ < r₂) (hT : 0 < T)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B)
    (hbdry₁ : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0) :
    ∀ t ∈ Icc 0 T, Er t r₁ = lam := by
  rw [isVlasovMaxwellIBVPOn_iff] at hibvp
  obtain ⟨_, hmaxwell, _, _, _, hEr0, _, _⟩ := hibvp
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨hEr_c1, _, _, _, hamp_r, _, _⟩ := hmaxwell
  have hr₁_mem : r₁ ∈ Icc r₁ r₂ := ⟨le_rfl, hr.le⟩
  have hd_zero : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun σ ↦ Er σ r₁) 0 (Icc 0 T) τ := fun τ hτ ↦ by
    have hjr : radialCurrent f τ r₁ = 0 := by simp [radialCurrent_apply, hbdry₁ τ hτ]
    exact (hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hEr_c1 hτ hr₁_mem).congr_deriv
      (by rw [hamp_r τ hτ r₁ hr₁_mem, hjr, neg_zero])
  intro t ht
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc ht.1
    (fun τ hτ ↦ (hd_zero τ ⟨hτ.1, hτ.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
    continuousOn_const
  rw [intervalIntegral.integral_zero, hEr0] at hftc; linarith

private theorem continuousOn_radius_mul_chargeDensity {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Er Eθ B : ℝ → ℝ → ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun r ↦ r * chargeDensity f t r) (Icc r₁ r₂) := by
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨hEr_c1, _, _, hgauss, _, _, _⟩ := hmaxwell
  have hrEr_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * Er t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hEr_c1
  refine ((continuousOn_derivWithin_snd_of_contDiffOn_prod
    (u := fun t r ↦ r * Er t r) hT hr hrEr_c1).comp
    (continuous_const.prodMk continuous_id).continuousOn
    fun r hr_mem ↦ ⟨ht, hr_mem⟩).congr fun r hr_mem ↦ ?_
  change r * chargeDensity f t r = derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r
  rw [← hgauss t ht r hr_mem]; field_simp [(hr₁.trans_le hr_mem.1).ne']

/-- Gauss–Ampère representation
$E_r(t, R) = \frac{1}{R}\int_{r_1}^R r\rho(t, r)\,dr + \frac{r_1}{R}\lambda$. -/
theorem radialElectricField_eq {r₁ r₂ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B)
    (hbdry₁ : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0) :
    ∀ t ∈ Icc 0 T, ∀ R ∈ Icc r₁ r₂,
      Er t R = (1 / R) * (∫ r in r₁..R, r * chargeDensity f t r) + (r₁ / R) * lam := by
  have hEr_r₁ := radialElectricField_inner_boundary hr hT hibvp hbdry₁
  rw [isVlasovMaxwellIBVPOn_iff] at hibvp
  obtain ⟨_, hmaxwell, _, _, _, _, _, _⟩ := hibvp
  intro t ht R hR_mem
  have hcont_rhs := continuousOn_radius_mul_chargeDensity hr₁ hr hT hmaxwell ht
  rw [isMaxwellSolutionOn_def] at hmaxwell
  obtain ⟨hEr_c1, _, _, hgauss, _, _, _⟩ := hmaxwell
  have hrEr_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun t r ↦ r * Er t r) q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hEr_c1
  have hR_ne : R ≠ 0 := (hr₁.trans_le hR_mem.1).ne'
  have hd_rEr : ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ s * Er t s) (r * chargeDensity f t r) (Icc r₁ r₂) r :=
    fun r hr_mem ↦ (hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun t r ↦ r * Er t r)
      hT hr hrEr_c1 ht hr_mem).congr_deriv (by
        rw [← hgauss t ht r hr_mem]; field_simp [(hr₁.trans_le hr_mem.1).ne'])
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hR_mem.1
    (fun r hr_sub ↦ (hd_rEr r ⟨hr_sub.1, hr_sub.2.trans hR_mem.2⟩).mono
      (Icc_subset_Icc_right hR_mem.2))
    (hcont_rhs.mono (Icc_subset_Icc_right hR_mem.2))
  rw [hEr_r₁ t ht] at hftc
  have hm := congrArg ((1 / R) * ·) hftc
  field_simp [hR_ne] at hm ⊢; linarith

/-- Uniform $L^\infty$ bound
$|E_r(t, R)| \le \frac{1}{r_1} \int_{r_1}^{r_2} \int_{\mathbb{R}^2} r |f^0(r, p)|\,dp\,dr +
|\lambda|$ for nonnegative confined solutions. -/
theorem abs_radialElectricField_le {r₁ r₂ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0) :
    ∀ t ∈ Icc 0 T, ∀ R ∈ Icc r₁ r₂, |Er t R| ≤ radialFieldBound r₁ r₂ lam f₀ := by
  have hEr_eq := radialElectricField_eq hr₁ hr hT hibvp fun t ht p ↦ (hbdry t ht p).1
  rw [isVlasovMaxwellIBVPOn_iff] at hibvp
  obtain ⟨hvlasov, hmaxwell, hf₀_eq, _, _, _, _, _⟩ := hibvp
  have hcons := radial_charge_conservation hr₁ hr hT hvlasov hsupp hbdry
  have hmass_eq := radial_charge_eq_radialMassL1 hr₁.le hr.le hf₀_eq fun r hr_mem p ↦
    hf₀_eq r hr_mem p ▸ hnonneg 0 ⟨le_rfl, hT.le⟩ r hr_mem p
  intro t ht R hR_mem
  have hR_pos : 0 < R := hr₁.trans_le hR_mem.1
  have hcont_rhs := continuousOn_radius_mul_chargeDensity hr₁ hr hT hmaxwell ht
  have hrrho_nn : ∀ r ∈ Icc r₁ r₂, 0 ≤ r * chargeDensity f t r := fun r hr_mem ↦
    mul_nonneg (hr₁.le.trans hr_mem.1)
      (chargeDensity_apply f t r ▸ MeasureTheory.integral_nonneg (hnonneg t ht r hr_mem))
  have hint_part_nn : 0 ≤ ∫ r in r₁..R, r * chargeDensity f t r :=
    intervalIntegral.integral_nonneg hR_mem.1 fun r hs ↦ hrrho_nn r ⟨hs.1, hs.2.trans hR_mem.2⟩
  have hint_rem_nn : 0 ≤ ∫ r in R..r₂, r * chargeDensity f t r :=
    intervalIntegral.integral_nonneg hR_mem.2 fun r hs ↦ hrrho_nn r ⟨hR_mem.1.trans hs.1, hs.2⟩
  have hint1 : IntervalIntegrable (fun r ↦ r * chargeDensity f t r) volume r₁ R :=
    (hcont_rhs.mono (uIcc_of_le hR_mem.1 ▸ Icc_subset_Icc_right hR_mem.2)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun r ↦ r * chargeDensity f t r) volume R r₂ :=
    (hcont_rhs.mono (uIcc_of_le hR_mem.2 ▸ Icc_subset_Icc_left hR_mem.1)).intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hterm1 : (1 / R) * (∫ r in r₁..R, r * chargeDensity f t r) ≤
      (1 / r₁) * radialMassL1 r₁ r₂ f₀ :=
    mul_le_mul (one_div_le_one_div_of_le hr₁ hR_mem.1)
      (by linarith [hadj, hcons t ht, hmass_eq, hint_rem_nn]) hint_part_nn (by positivity)
  have hterm2 : (r₁ / R) * |lam| ≤ |lam| := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one hR_pos).mpr hR_mem.1)
      (abs_nonneg lam)
  rw [hEr_eq t ht R hR_mem, radialFieldBound_apply]
  calc |(1 / R) * (∫ r in r₁..R, r * chargeDensity f t r) + (r₁ / R) * lam|
      ≤ |(1 / R) * (∫ r in r₁..R, r * chargeDensity f t r)| + |(r₁ / R) * lam| := abs_add_le _ _
    _ = (1 / R) * (∫ r in r₁..R, r * chargeDensity f t r) + (r₁ / R) * |lam| := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) hint_part_nn),
          abs_mul, abs_of_nonneg (div_nonneg hr₁.le hR_pos.le)]
    _ ≤ (1 / r₁) * radialMassL1 r₁ r₂ f₀ + |lam| := add_le_add hterm1 hterm2

/-- Explicit global classical vacuum solution on $[1, 2]$ with $\lambda = -1$ where
$|E_r(0, 1)| = 1 > \|f^0\|_{L^1([1, 2] \times \mathbb{R}^2)} + \lambda = -1$. -/
theorem exists_counterexample_prop2_1_neg_lambda (Bext : ℝ → ℝ → ℝ) :
    ∃ (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ),
      IsGlobalVlasovMaxwellSolution 1 2 (-1) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) Bext f Er Eθ B ∧
      HasInitialSupport 1 2 (1 / 4) 1 (fun _ _ ↦ 0) ∧
      HasCornerCompatibility 1 2 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) ∧
      radialMassL1 1 2 (fun _ _ ↦ 0) + (-1) < |Er 0 1| := by
  have hd_const : ∀ (s : Set ℝ) (x c : ℝ), UniqueDiffWithinAt ℝ s x →
      derivWithin (fun _ : ℝ ↦ c) s x = 0 :=
    fun s x c hu ↦ (hasDerivWithinAt_const x s c).derivWithin hu
  have hu12 : UniqueDiffOn ℝ (Icc (1 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  refine ⟨fun _ _ _ ↦ 0, fun _ r ↦ -r⁻¹, fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, ?_, ?_, ?_⟩
  · rw [isGlobalVlasovMaxwellSolution_iff]
    refine ⟨fun _ _ _ _ _ ↦ le_rfl, fun T hT ↦ ?_⟩
    rw [isVlasovMaxwellIBVPOn_iff]
    refine ⟨?_, ?_, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by norm_num,
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    · rw [isVlasovSolutionOn_def]
      refine ⟨contDiffOn_const, fun t ht r hr_mem _ ↦ ?_⟩
      simp [hd_const _ _ _ (uniqueDiffOn_Icc hT t ht), hd_const _ _ _ (hu12 r hr_mem)]
    · rw [isMaxwellSolutionOn_def]
      refine ⟨(contDiffOn_snd.inv fun q hq ↦ by linarith [hq.2.1]).neg, contDiffOn_const,
        contDiffOn_const, ?_, ?_, ?_, ?_⟩
      · intro _ _ r hr_mem
        have heq : EqOn (fun s : ℝ ↦ s * -s⁻¹) (fun _ ↦ (-1 : ℝ)) (Icc 1 2) := fun s hs ↦ by
          field_simp [show s ≠ 0 by linarith [hs.1]]
        rw [((hasDerivWithinAt_const r (Icc 1 2) (-1 : ℝ)).congr heq (heq hr_mem)).derivWithin
          (hu12 r hr_mem)]
        simp [chargeDensity_apply]
      · intro t ht _ _; rw [hd_const _ _ _ (uniqueDiffOn_Icc hT t ht)]; simp [radialCurrent_apply]
      · intro t ht r hr_mem
        rw [hd_const _ _ _ (uniqueDiffOn_Icc hT t ht), hd_const _ _ _ (hu12 r hr_mem)]
        simp [angularCurrent_apply]
      · intro t ht r hr_mem
        simp_rw [mul_zero]
        rw [hd_const _ _ _ (uniqueDiffOn_Icc hT t ht), hd_const _ _ _ (hu12 r hr_mem)]; ring
  · rw [hasInitialSupport_iff]; intro _ _ hne; exact False.elim (hne rfl)
  · rw [hasCornerCompatibility_iff]
    simp [hd_const _ _ _ (uniqueDiffOn_Ici 0 (0 : ℝ) (le_rfl : (0 : ℝ) ∈ Ici 0)),
      hd_const _ _ _ (hu12 1 ⟨le_rfl, by norm_num⟩),
      hd_const _ _ _ (hu12 2 ⟨by norm_num, le_rfl⟩)]
  · rw [radialMassL1_apply]; norm_num

end Papers.arxiv_2111_04583

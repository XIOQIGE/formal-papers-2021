module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, Blaise Bourdin, Kaushik
   Bhattacharya, "Optimal Design of Responsive Structures", arXiv:2107.08895 (v1),
   https://arxiv.org/abs/2107.08895. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08895.Objectives

import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Topology Optimization with Voids (Section 6)

Formalizes Section 6 (`sec:voids`, `responsive.tex:695-748`) of Akerson--Bourdin--Bhattacharya
under standard Lean axioms:

1. **Three-phase SIMP+filter weights and equilibrium (`eq:voidenergy`, `eq:compliancevoid`)**:
   `voidStructWeight` `(F * ρ)^p (1 - (F * φ)^p)` and `voidRespWeight` `(F * ρ)^p (F * φ)^p`,
   uniform coercivity under a positive filter lower bound `cF ≤ (F * 1)(x)` on `Ω` (plus
   renormalized counterparts `renormVoidStructWeight`/`renormVoidRespWeight` with lower bound
   `ρ_min^p`), `voidEquilibrium`, `norm_voidEquilibrium_le` (the explicit `O(ρ_min^{-p})` bound
   noted in footnote 1 of `responsive.tex:740`), and `voidCompliance`.
2. **Weak continuity**: uniform convergence of void weights and weak convergence of void equilibria
   and compliances under weak `L²(Ω)²` convergence `(φ_k, ρ_k) ⇀ (φBar, ρBar)`.
3. **Existence of optimal void designs (`thm:ext_void`)**: nonemptiness and existence theorems for
   general compliance-dependent objectives and the blocking-load compliance ratio over the
   weakly sequentially closed joint design sets `admissibleVoidRelaxedSet` (McCormick relaxation of
   `eq:RfDf`), `admissibleVoidFilteredSet` (filtered constraint), and `admissibleVoidLinearSet`
   (linear volume constraint).

## Main declarations

* `Papers.«arxiv-2107.08895».voidStructWeight`, `Papers.«arxiv-2107.08895».voidRespWeight`,
  `Papers.«arxiv-2107.08895».voidEnergy`, `Papers.«arxiv-2107.08895».voidWeakForm`,
  `Papers.«arxiv-2107.08895».voidEquilibrium`, `Papers.«arxiv-2107.08895».norm_voidEquilibrium_le`,
  `Papers.«arxiv-2107.08895».voidCompliance`.
* `Papers.«arxiv-2107.08895».renormVoidStructWeight`,
  `Papers.«arxiv-2107.08895».renormVoidRespWeight`,
  `Papers.«arxiv-2107.08895».renormVoidWeight_bounds`.
* `Papers.«arxiv-2107.08895».tendsto_toWeakSpace_voidEquilibrium_of_tendsto_toWeakSpace`,
  `Papers.«arxiv-2107.08895».tendsto_voidCompliance_of_tendsto_toWeakSpace`.
* `Papers.«arxiv-2107.08895».voidObjective`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_voidObjective_of_isWeakSeqClosed`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_voidObjective_relaxed`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_voidObjective_filtered`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_voidObjective_linear`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_voidBlockingRatio_relaxed`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_voidBlockingRatio_filtered`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_voidBlockingRatio_linear`.

## Source correspondence

* `responsive.tex`, Section 6 (`eq:voidenergy`,
  `eq:compliancevoid`, `eq:optimization_problem_filter_void`, `eq:RfDf`, `thm:ext_void`, lines
  695--748).
* Section 6 (`responsive.tex:697-738`): positive coercivity of `voidEnergy` requires a positive
  filter lower bound `cF ≤ (F * 1)(x)` on `Ω` (or filter renormalization), and `eq:RfDf` with
  `∫ ρ φ ≤ V̄_r` fails weak sequential closedness in `L²(Ω)²`; repaired formulations are proved
  using `admissibleVoidRelaxedSet`, `admissibleVoidFilteredSet`, and `admissibleVoidLinearSet`,
  and the original issues are refuted in `Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### 1. Void Weights, Uniform Bounds, and Equilibrium Well-Posedness -/

section VoidEquilibrium

variable {d : ℕ} (D : ElasticDomain d)

/-- Structural-material SIMP weight `(F * ρ)^p * (1 - (F * φ)^p)` in the three-phase void energy
(`eq:voidenergy`, `responsive.tex:700`). -/
def voidStructWeight (F : FilterKernel d) (p : ℝ) (φ ρ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (filterConv D F ρ x) ^ p * (1 - (filterConv D F φ x) ^ p)

/-- Responsive-material SIMP weight `(F * ρ)^p * (F * φ)^p` in the three-phase void energy
(`eq:voidenergy`, `responsive.tex:701`). -/
def voidRespWeight (F : FilterKernel d) (p : ℝ) (φ ρ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (filterConv D F ρ x) ^ p * (filterConv D F φ x) ^ p

theorem voidStructWeight_def (F : FilterKernel d) (p : ℝ) (φ ρ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) :
    voidStructWeight D F p φ ρ x =
      (filterConv D F ρ x) ^ p * (1 - (filterConv D F φ x) ^ p) := by rfl

theorem voidRespWeight_def (F : FilterKernel d) (p : ℝ) (φ ρ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) :
    voidRespWeight D F p φ ρ x = (filterConv D F ρ x) ^ p * (filterConv D F φ x) ^ p := by rfl

/-- Spatial continuity of `voidStructWeight` for `p ≥ 0`. -/
theorem continuous_voidStructWeight (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (φ ρ : DensityField D) : Continuous (voidStructWeight D F p φ ρ) := by
  have hpow : Continuous fun t : ℝ ↦ t ^ p := continuous_id.rpow_const fun _ ↦ Or.inr hp
  exact (hpow.comp (continuous_filterConv D F ρ)).mul
    (continuous_const.sub (hpow.comp (continuous_filterConv D F φ)))

/-- Spatial continuity of `voidRespWeight` for `p ≥ 0`. -/
theorem continuous_voidRespWeight (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (φ ρ : DensityField D) : Continuous (voidRespWeight D F p φ ρ) := by
  have hpow : Continuous fun t : ℝ ↦ t ^ p := continuous_id.rpow_const fun _ ↦ Or.inr hp
  exact (hpow.comp (continuous_filterConv D F ρ)).mul (hpow.comp (continuous_filterConv D F φ))

/-- Pointwise `[0, 1]` bounds on `voidStructWeight` and `voidRespWeight`, plus exact sum identity
`ws(x) + wr(x) = (F * ρ)(x)^p`. -/
theorem voidWeight_nonneg_le_one (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    {φ ρ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |voidStructWeight D F p φ ρ x| ≤ 1 ∧
      |voidRespWeight D F p φ ρ x| ≤ 1 ∧
      0 ≤ voidStructWeight D F p φ ρ x ∧
      0 ≤ voidRespWeight D F p φ ρ x ∧
      voidStructWeight D F p φ ρ x + voidRespWeight D F p φ ρ x =
        (filterConv D F ρ x) ^ p := by
  have hρp := filterConv_rpow_mem_Icc D F hp hρ x
  have hφp := filterConv_rpow_mem_Icc D F hp hφ x
  have h1φp := one_sub_filterConv_rpow_mem_Icc D F hp hφ x
  have hws_nn : 0 ≤ voidStructWeight D F p φ ρ x := mul_nonneg hρp.1 h1φp.1
  have hwr_nn : 0 ≤ voidRespWeight D F p φ ρ x := mul_nonneg hρp.1 hφp.1
  have hws_le : voidStructWeight D F p φ ρ x ≤ 1 := by
    calc voidStructWeight D F p φ ρ x
        = (filterConv D F ρ x) ^ p * (1 - (filterConv D F φ x) ^ p) := rfl
      _ ≤ 1 * 1 := mul_le_mul hρp.2 h1φp.2 h1φp.1 zero_le_one
      _ = 1 := one_mul 1
  have hwr_le : voidRespWeight D F p φ ρ x ≤ 1 := by
    calc voidRespWeight D F p φ ρ x
        = (filterConv D F ρ x) ^ p * (filterConv D F φ x) ^ p := rfl
      _ ≤ 1 * 1 := mul_le_mul hρp.2 hφp.2 hφp.1 zero_le_one
      _ = 1 := one_mul 1
  refine ⟨abs_le.mpr ⟨by linarith, hws_le⟩, abs_le.mpr ⟨by linarith, hwr_le⟩,
    hws_nn, hwr_nn, ?_⟩
  rw [voidStructWeight_def, voidRespWeight_def]
  ring

/-- Quantitative positive lower bound `(cF * ρ_min)^p ≤ (F * ρ)(x)^p = ws(x) + wr(x)` on `Ω`
when `cF ≤ (F * 1)(x)` on `Ω` and `ρ ∈ [ρ_min, 1]` a.e. -/
theorem voidWeight_sum_ge (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    {φ ρ : DensityField D}
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d)))) :
    (cF * ρMin) ^ p ≤ voidStructWeight D F p φ ρ x + voidRespWeight D F p φ ρ x := by
  have hsum : voidStructWeight D F p φ ρ x + voidRespWeight D F p φ ρ x =
      (filterConv D F ρ x) ^ p := by
    rw [voidStructWeight_def, voidRespWeight_def]; ring
  rw [hsum]
  have hge : ρMin * filterConv D F (DensityField.const D 1) x ≤ filterConv D F ρ x :=
    filterConv_ge_mul_one D F hρMin.le (hρ.mono fun _ hy ↦ hy.1) x
  have hcρ : cF * ρMin ≤ filterConv D F ρ x := by
    calc cF * ρMin = ρMin * cF := mul_comm cF ρMin
      _ ≤ ρMin * filterConv D F (DensityField.const D 1) x :=
          mul_le_mul_of_nonneg_left (hF_pos x hx) hρMin.le
      _ ≤ filterConv D F ρ x := hge
  exact Real.rpow_le_rpow (mul_pos hcF hρMin).le hcρ hp

private lemma mem_Icc_zero_one_of_mem_Icc_pos {ρMin : ℝ} (hρMin : 0 < ρMin)
    {ρ : DensityField D}
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1) :
    ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc 0 1 :=
  hρ.mono fun _ hy ↦ ⟨hρMin.le.trans hy.1, hy.2⟩

/-- Total potential energy `ℰ_v(φ, ρ, u, S)` for the three-phase void problem
(`eq:voidenergy`, `responsive.tex:698-704`). -/
def voidEnergy (F : FilterKernel d) (p : ℝ) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (φ ρ : DensityField D)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) : ℝ :=
  weightedElasticEnergy D C_s C_r (voidStructWeight D F p φ ρ) (voidRespWeight D F p φ ρ)
    epsStar f u

theorem voidEnergy_def (F : FilterKernel d) (p : ℝ) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (φ ρ : DensityField D)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) :
    voidEnergy D F p C_s C_r epsStar f φ ρ u =
      weightedElasticEnergy D C_s C_r (voidStructWeight D F p φ ρ) (voidRespWeight D F p φ ρ)
        epsStar f u := by rfl

/-- Weak form `Q_v(φ, ρ, u, v, S)` of equilibrium for the three-phase void energy. -/
def voidWeakForm (F : FilterKernel d) (p : ℝ) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (φ ρ : DensityField D)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) : ℝ :=
  weightedWeakForm D C_s C_r (voidStructWeight D F p φ ρ) (voidRespWeight D F p φ ρ)
    epsStar f u v

theorem voidWeakForm_def (F : FilterKernel d) (p : ℝ) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (φ ρ : DensityField D)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    voidWeakForm D F p C_s C_r epsStar f φ ρ u v =
      weightedWeakForm D C_s C_r (voidStructWeight D F p φ ρ) (voidRespWeight D F p φ ρ)
        epsStar f u v := by rfl

/-- Unique void equilibrium displacement `u ∈ U` minimizing `voidEnergy`
(`responsive.tex:709-712`). -/
def voidEquilibrium (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {φ ρ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1) :
    TauCeti.PDE.SobolevH1Vec D.dom :=
  have hρ01 := mem_Icc_zero_one_of_mem_Icc_pos D hρMin hρ
  have hb := voidWeight_nonneg_le_one D F hp hφ hρ01
  weightedEquilibrium D C_s C_r
    (continuous_voidStructWeight D F hp φ ρ).aestronglyMeasurable
    zero_le_one (Eventually.of_forall fun x ↦ (hb x).1)
    (continuous_voidRespWeight D F hp φ ρ).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (hb x).2.1)
    (Eventually.of_forall fun x ↦ (hb x).2.2.1)
    (Eventually.of_forall fun x ↦ (hb x).2.2.2.1)
    (Real.rpow_pos_of_pos (mul_pos hcF hρMin) p)
    ((ae_restrict_mem D.dom.isOpen.measurableSet).mono fun _ hx ↦
      voidWeight_sum_ge D F hp hρMin hcF hF_pos hρ hx)
    epsStar f u₀

theorem voidEquilibrium_spec (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {φ ρ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1) :
    let u := voidEquilibrium D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ hφ hρ
    D.InAdmissibleDisp u₀ u ∧
      ∀ v : D.TestSpace, voidWeakForm D F p C_s C_r epsStar f φ ρ u
        (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0 :=
  weightedEquilibrium_spec D C_s C_r _ _ _ _ _ _ _ _ _ epsStar f u₀

theorem voidEquilibrium_unique (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {φ ρ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1)
    {u : TauCeti.PDE.SobolevH1Vec D.dom} (hu_adm : D.InAdmissibleDisp u₀ u)
    (hu_weak : ∀ v : D.TestSpace,
      voidWeakForm D F p C_s C_r epsStar f φ ρ u (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    u = voidEquilibrium D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ hφ hρ :=
  weightedEquilibrium_unique D C_s C_r
    (ws := voidStructWeight D F p φ ρ) (wr := voidRespWeight D F p φ ρ)
    _ _ _ _ _ _ _ _ _ epsStar f u₀ hu_adm hu_weak

theorem isMinOn_voidEquilibrium (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {φ ρ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1) :
    IsMinOn (voidEnergy D F p C_s C_r epsStar f φ ρ) {w | D.InAdmissibleDisp u₀ w}
      (voidEquilibrium D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ hφ hρ) :=
  isMinOn_weightedEquilibrium D C_s C_r
    (ws := voidStructWeight D F p φ ρ) (wr := voidRespWeight D F p φ ρ)
    _ _ _ _ _ _ _ _ _ epsStar f u₀

/-- Quantitative `O((cF * ρ_min)^{-p})` stability bound for the void equilibrium displacement
(`responsive.tex:740`, footnote 1) with respect to the domain Korn constant `D.kornConst`. -/
theorem norm_voidEquilibrium_le (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {φ ρ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1) :
    let α := (cF * ρMin) ^ p * min C_s.lowerBound C_r.lowerBound * D.kornConst
    ‖voidEquilibrium D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ hφ hρ‖ ≤
      ‖u₀‖ + α⁻¹ * (‖D.tractionFunctional f‖ +
        1 * C_r.upperBound * ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖epsStar‖ +
        1 * (C_s.upperBound + C_r.upperBound) *
          ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u₀‖) :=
  norm_weightedEquilibrium_le D C_s C_r _ zero_le_one _ _ _ _ _
    (Real.rpow_pos_of_pos (mul_pos hcF hρMin) p) _ epsStar f u₀

/-- Compliance `𝒞(φ, ρ, S) = ∫_{∂_f Ω} f · u ds` for the void formulation
(`eq:compliancevoid`, `responsive.tex:706-708`). -/
def voidCompliance (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {φ ρ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1) :
    ℝ :=
  D.tractionFunctional f (voidEquilibrium D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ hφ hρ)

theorem voidCompliance_def (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {φ ρ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1) :
    voidCompliance D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ hφ hρ =
      D.tractionFunctional f
        (voidEquilibrium D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ hφ hρ) := by rfl

/-- Renormalized three-phase structural SIMP weight `(F *_R ρ)^p * (1 - (F *_R φ)^p)`. -/
def renormVoidStructWeight (F : FilterKernel d) (p : ℝ) (φ ρ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (renormFilterConv D F ρ x) ^ p * (1 - (renormFilterConv D F φ x) ^ p)

/-- Renormalized three-phase responsive SIMP weight `(F *_R ρ)^p * (F *_R φ)^p`. -/
def renormVoidRespWeight (F : FilterKernel d) (p : ℝ) (φ ρ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (renormFilterConv D F ρ x) ^ p * (renormFilterConv D F φ x) ^ p

/-- On `Ω`, whenever `cF ≤ (F * 1)(x)` (`cF > 0`), the renormalized void weights preserve `[0, 1]`
and satisfy the filter-independent coercivity lower bound `ρ_min^p ≤ ws + wr`. -/
theorem renormVoidWeight_bounds (F : FilterKernel d) {p ρMin : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 ≤ ρMin) {φ ρ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < filterConv D F (DensityField.const D 1) x) :
    |renormVoidStructWeight D F p φ ρ x| ≤ 1 ∧
      |renormVoidRespWeight D F p φ ρ x| ≤ 1 ∧
      0 ≤ renormVoidStructWeight D F p φ ρ x ∧
      0 ≤ renormVoidRespWeight D F p φ ρ x ∧
      ρMin ^ p ≤ renormVoidStructWeight D F p φ ρ x + renormVoidRespWeight D F p φ ρ x := by
  have hρ01 : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc 0 1 :=
    hρ.mono fun _ hy ↦ ⟨hρMin.trans hy.1, hy.2⟩
  have hRρ := renormFilterConv_mem_Icc D F hρ01 hx
  have hRφ := renormFilterConv_mem_Icc D F hφ hx
  have hRρp : (renormFilterConv D F ρ x) ^ p ∈ Icc 0 1 :=
    ⟨Real.rpow_nonneg hRρ.1 p, Real.rpow_le_one hRρ.1 hRρ.2 hp⟩
  have hRφp : (renormFilterConv D F φ x) ^ p ∈ Icc 0 1 :=
    ⟨Real.rpow_nonneg hRφ.1 p, Real.rpow_le_one hRφ.1 hRφ.2 hp⟩
  have h1φp : 1 - (renormFilterConv D F φ x) ^ p ∈ Icc 0 1 :=
    ⟨by linarith [hRφp.2], by linarith [hRφp.1]⟩
  have hws_nn : 0 ≤ renormVoidStructWeight D F p φ ρ x := mul_nonneg hRρp.1 h1φp.1
  have hwr_nn : 0 ≤ renormVoidRespWeight D F p φ ρ x := mul_nonneg hRρp.1 hRφp.1
  have hws_le : renormVoidStructWeight D F p φ ρ x ≤ 1 := by
    calc renormVoidStructWeight D F p φ ρ x
        = (renormFilterConv D F ρ x) ^ p * (1 - (renormFilterConv D F φ x) ^ p) := rfl
      _ ≤ 1 * 1 := mul_le_mul hRρp.2 h1φp.2 h1φp.1 zero_le_one
      _ = 1 := one_mul 1
  have hwr_le : renormVoidRespWeight D F p φ ρ x ≤ 1 := by
    calc renormVoidRespWeight D F p φ ρ x
        = (renormFilterConv D F ρ x) ^ p * (renormFilterConv D F φ x) ^ p := rfl
      _ ≤ 1 * 1 := mul_le_mul hRρp.2 hRφp.2 hRφp.1 zero_le_one
      _ = 1 := one_mul 1
  have hge : ρMin ≤ renormFilterConv D F ρ x := by
    rw [renormFilterConv_def, le_div_iff₀ hx]
    exact filterConv_ge_mul_one D F hρMin (hρ.mono fun _ hy ↦ hy.1) x
  have hsum : renormVoidStructWeight D F p φ ρ x + renormVoidRespWeight D F p φ ρ x =
      (renormFilterConv D F ρ x) ^ p := by
    rw [renormVoidStructWeight, renormVoidRespWeight]; ring
  refine ⟨abs_le.mpr ⟨by linarith, hws_le⟩, abs_le.mpr ⟨by linarith, hwr_le⟩,
    hws_nn, hwr_nn, ?_⟩
  rw [hsum]
  exact Real.rpow_le_rpow hρMin hge hp

end VoidEquilibrium

/-! ### 2. Weak Continuity of Void Weights, Equilibria, and Compliance -/

section VoidWeakContinuity

variable {d : ℕ} (D : ElasticDomain d)

private lemma abs_mul_sub_mul_le_of_Icc {a₁ b₁ a₂ b₂ : ℝ}
    (hb₁ : b₁ ∈ Icc 0 1) (ha₂ : a₂ ∈ Icc 0 1) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have hid : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [hid]
  have h1 : |(a₁ - a₂) * b₁| ≤ |a₁ - a₂| := by
    rw [abs_mul, abs_of_nonneg hb₁.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hb₁.2
  have h2 : |a₂ * (b₁ - b₂)| ≤ |b₁ - b₂| := by
    rw [abs_mul, abs_of_nonneg ha₂.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ha₂.2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Weak convergence `(φ_k, ρ_k) ⇀ (φBar, ρBar)` in `L²(Ω)²` implies uniform convergence of
`voidStructWeight` and `voidRespWeight` on `Ω`. -/
theorem tendstoUniformlyOn_voidWeights_of_tendsto_toWeakSpace (F : FilterKernel d)
    {p : ℝ} (hp : 0 ≤ p) {φ ρ : ℕ → DensityField D} {φBar ρBar : DensityField D}
    (hφk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ k y ∈ Icc 0 1)
    (hρk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ k y ∈ Icc 0 1)
    (hφBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φBar y ∈ Icc 0 1)
    (hρBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρBar y ∈ Icc 0 1)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D × DensityField D) (φ k, ρ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D × DensityField D) (φBar, ρBar)))) :
    TendstoUniformlyOn (fun k ↦ voidStructWeight D F p (φ k) (ρ k))
        (voidStructWeight D F p φBar ρBar) atTop (D.dom : Set (EuclideanSpace ℝ (Fin d))) ∧
      TendstoUniformlyOn (fun k ↦ voidRespWeight D F p (φ k) (ρ k))
        (voidRespWeight D F p φBar ρBar) atTop (D.dom : Set (EuclideanSpace ℝ (Fin d))) := by
  have hweak_φ : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (φ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) φBar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro L
    exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak
      (L.comp (ContinuousLinearMap.fst ℝ _ _))
  have hweak_ρ : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (ρ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) ρBar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro L
    exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak
      (L.comp (ContinuousLinearMap.snd ℝ _ _))
  have hφ_unif := tendstoUniformlyOn_filterConv_rpow_of_tendsto_toWeakSpace D F hp hφk hφBar hweak_φ
  have hρ_unif := tendstoUniformlyOn_filterConv_rpow_of_tendsto_toWeakSpace D F hp hρk hρBar hweak_ρ
  rw [Metric.tendstoUniformlyOn_iff] at hφ_unif hρ_unif
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  · filter_upwards [hρ_unif (ε / 2) (by positivity), hφ_unif (ε / 2) (by positivity)]
      with k hkρ hkφ x hx
    rw [Real.dist_eq, abs_sub_comm, voidStructWeight_def, voidStructWeight_def]
    have h1 : |(filterConv D F (ρ k) x) ^ p - (filterConv D F ρBar x) ^ p| < ε / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hkρ x hx
    have h2 : |(1 - (filterConv D F (φ k) x) ^ p) - (1 - (filterConv D F φBar x) ^ p)| <
        ε / 2 := by
      have hid : (1 - (filterConv D F (φ k) x) ^ p) - (1 - (filterConv D F φBar x) ^ p) =
          (filterConv D F φBar x) ^ p - (filterConv D F (φ k) x) ^ p := by ring
      rw [hid]
      simpa only [Real.dist_eq] using hkφ x hx
    exact (abs_mul_sub_mul_le_of_Icc (one_sub_filterConv_rpow_mem_Icc D F hp (hφk k) x)
      (filterConv_rpow_mem_Icc D F hp hρBar x)).trans_lt (by linarith)
  · filter_upwards [hρ_unif (ε / 2) (by positivity), hφ_unif (ε / 2) (by positivity)]
      with k hkρ hkφ x hx
    rw [Real.dist_eq, abs_sub_comm, voidRespWeight_def, voidRespWeight_def]
    have h1 : |(filterConv D F (ρ k) x) ^ p - (filterConv D F ρBar x) ^ p| < ε / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hkρ x hx
    have h2 : |(filterConv D F (φ k) x) ^ p - (filterConv D F φBar x) ^ p| < ε / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hkφ x hx
    exact (abs_mul_sub_mul_le_of_Icc (filterConv_rpow_mem_Icc D F hp (hφk k) x)
      (filterConv_rpow_mem_Icc D F hp hρBar x)).trans_lt (by linarith)

/-- Weak convergence `(φ_k, ρ_k) ⇀ (φBar, ρBar)` in `L²(Ω)²` implies weak `H¹(Ω; ℝ^d)`
convergence of the corresponding void equilibria `u_k ⇀ uBar`. -/
theorem tendsto_toWeakSpace_voidEquilibrium_of_tendsto_toWeakSpace
    (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p) (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ ρ : ℕ → DensityField D} {φBar ρBar : DensityField D}
    (hφk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ k y ∈ Icc 0 1)
    (hρk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      ρ k y ∈ Icc ρMin 1)
    (hφBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φBar y ∈ Icc 0 1)
    (hρBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      ρBar y ∈ Icc ρMin 1)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D × DensityField D) (φ k, ρ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D × DensityField D) (φBar, ρBar)))) :
    Tendsto
      (fun k ↦ toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (voidEquilibrium D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ (hφk k) (hρk k)))
      atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (voidEquilibrium D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ hφBar hρBar))) := by
  have hunif := tendstoUniformlyOn_voidWeights_of_tendsto_toWeakSpace D F hp hφk
    (fun k ↦ mem_Icc_zero_one_of_mem_Icc_pos D hρMin (hρk k)) hφBar
    (mem_Icc_zero_one_of_mem_Icc_pos D hρMin hρBar) hweak
  exact tendsto_toWeakSpace_weightedEquilibrium_of_tendstoUniformlyOn D C_s C_r _ _ _ _
    zero_le_one _ _ _ _ _ _ _ _ (Real.rpow_pos_of_pos (mul_pos hcF hρMin) p) _ _
    hunif.1 hunif.2 epsStar f u₀

/-- Weak convergence `(φ_k, ρ_k) ⇀ (φBar, ρBar)` in `L²(Ω)²` implies convergence of void
compliances `𝒞(φ_k, ρ_k, S) → 𝒞(φBar, ρBar, S)`. -/
theorem tendsto_voidCompliance_of_tendsto_toWeakSpace
    (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p) (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ ρ : ℕ → DensityField D} {φBar ρBar : DensityField D}
    (hφk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ k y ∈ Icc 0 1)
    (hρk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      ρ k y ∈ Icc ρMin 1)
    (hφBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φBar y ∈ Icc 0 1)
    (hρBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      ρBar y ∈ Icc ρMin 1)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D × DensityField D) (φ k, ρ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D × DensityField D) (φBar, ρBar)))) :
    Tendsto
      (fun k ↦ voidCompliance D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ (hφk k) (hρk k))
      atTop
      (𝓝 (voidCompliance D F hp hρMin hcF hF_pos C_s C_r epsStar f u₀ hφBar hρBar)) := by
  have hu := tendsto_toWeakSpace_voidEquilibrium_of_tendsto_toWeakSpace D F hp hρMin hcF hF_pos
    C_s C_r epsStar f u₀ hφk hρk hφBar hρBar hweak
  simpa only [voidCompliance_def] using
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (D.tractionFunctional f)

end VoidWeakContinuity

/-! ### 3. Unstimulated Compliance Positivity and Void Existence Theorems (`thm:ext_void`) -/

section VoidExistence

variable {d : ℕ} (D : ElasticDomain d)

/-- Uniform positive lower bound on unstimulated void compliance whenever `f|_{U₀} ≠ 0`,
depending only on `D, C_s, C_r, f` (not on `ρ_min`, `cF`, or `(φ, ρ)`). -/
theorem exists_pos_le_voidCompliance_of_traction_ne_zero (C_s C_r : HookeModulus d)
    (f : D.TractionSpace)
    (hf : ∃ w : D.TestSpace, D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom) ≠ 0) :
    ∃ cMin > 0, ∀ (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
      (hρMin : 0 < ρMin) (hcF : 0 < cF)
      (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        cF ≤ filterConv D F (DensityField.const D 1) x)
      {φ ρ : DensityField D}
      (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
      (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1),
      cMin ≤ voidCompliance D F hp hρMin hcF hF_pos C_s C_r 0 f 0 hφ hρ := by
  obtain ⟨cMin, hcMin_pos, hcMin⟩ :=
    exists_pos_le_weightedCompliance_of_traction_ne_zero D C_s C_r zero_le_one f hf
  refine ⟨cMin, hcMin_pos, fun F {p ρMin cF} hp hρMin hcF hF_pos {φ ρ} hφ hρ ↦ ?_⟩
  rw [voidCompliance_def]
  unfold voidEquilibrium
  rw [← weightedCompliance_def]
  exact hcMin _ _ _ _ _ _ (Real.rpow_pos_of_pos (mul_pos hcF hρMin) p) _

/-- Void two-stimulus objective `𝒪(φ, ρ) = Obar(𝒞(φ, ρ, S₁), 𝒞(φ, ρ, S₂))`
(`eq:optimization_problem_filter_void`). -/
def voidObjective (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f₁ f₂ : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    (Obar : ℝ × ℝ → ℝ) (q : DensityField D × DensityField D) : ℝ :=
  @dite ℝ
    ((∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), q.1 y ∈ Icc 0 1) ∧
      (∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), q.2 y ∈ Icc ρMin 1))
    (Classical.propDecidable _)
    (fun hq ↦ Obar
      (voidCompliance D F hp hρMin hcF hF_pos C_s C_r₁ epsStar₁ f₁ u₀₁ hq.1 hq.2,
       voidCompliance D F hp hρMin hcF hF_pos C_s C_r₂ epsStar₂ f₂ u₀₂ hq.1 hq.2))
    (fun _ ↦ 0)

theorem voidObjective_def (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f₁ f₂ : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    (Obar : ℝ × ℝ → ℝ) (q : DensityField D × DensityField D) :
    voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂
        Obar q =
      @dite ℝ
        ((∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), q.1 y ∈ Icc 0 1) ∧
          (∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), q.2 y ∈ Icc ρMin 1))
        (Classical.propDecidable _)
        (fun hq ↦ Obar
          (voidCompliance D F hp hρMin hcF hF_pos C_s C_r₁ epsStar₁ f₁ u₀₁ hq.1 hq.2,
           voidCompliance D F hp hρMin hcF hF_pos C_s C_r₂ epsStar₂ f₂ u₀₂ hq.1 hq.2))
        (fun _ ↦ 0) := by rfl

theorem voidObjective_eq (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f₁ f₂ : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    (Obar : ℝ × ℝ → ℝ) {φ ρ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hρ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ y ∈ Icc ρMin 1) :
    voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂
        Obar (φ, ρ) =
      Obar (voidCompliance D F hp hρMin hcF hF_pos C_s C_r₁ epsStar₁ f₁ u₀₁ hφ hρ,
        voidCompliance D F hp hρMin hcF hF_pos C_s C_r₂ epsStar₂ f₂ u₀₂ hφ hρ) := by
  rw [voidObjective_def, dite_eq_left]
  exact ⟨hφ, hρ⟩

/-- Nonemptiness of the original bilinear joint set `admissibleVoidPairSet` using `(0, ρ_min)`. -/
theorem nonempty_admissibleVoidPairSet {ρMin Vr V₀ : ℝ}
    (hρ₁ : ρMin ≤ 1) (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀) :
    (admissibleVoidPairSet D ρMin Vr V₀).Nonempty := by
  obtain ⟨ρ₀, hρ₀⟩ := nonempty_admissibleDensitySet D hρ₁ hV₀
  refine ⟨(0, ρ₀), ?_⟩
  rw [mem_admissibleVoidPairSet_iff]
  refine ⟨hρ₀, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))))] with x hx
    rw [hx, Pi.zero_apply]; exact ⟨le_rfl, zero_le_one⟩
  · have hzero : (fun x ↦ ρ₀ x * (0 : DensityField D) x) =ᵐ[
        volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))))] with x hx
      rw [hx]; simp only [Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hzero]
    simp only [Pi.zero_apply, integral_zero]
    exact hVr

/-- Nonemptiness of the McCormick relaxation `admissibleVoidRelaxedSet`. -/
theorem nonempty_admissibleVoidRelaxedSet {ρMin Vr V₀ : ℝ}
    (hρ₁ : ρMin ≤ 1) (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀) :
    (admissibleVoidRelaxedSet D ρMin Vr V₀).Nonempty :=
  (nonempty_admissibleVoidPairSet D hρ₁ hVr hV₀).mono (admissibleVoidPairSet_subset_relaxed D _ _ _)

/-- Nonemptiness of the filtered void set `admissibleVoidFilteredSet`. -/
theorem nonempty_admissibleVoidFilteredSet (F : FilterKernel d) {ρMin Vr V₀ : ℝ}
    (hρ₁ : ρMin ≤ 1) (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀) :
    (admissibleVoidFilteredSet D F ρMin Vr V₀).Nonempty := by
  obtain ⟨ρ₀, hρ₀⟩ := nonempty_admissibleDensitySet D hρ₁ hV₀
  refine ⟨(0, ρ₀), ?_⟩
  rw [mem_admissibleVoidFilteredSet_iff]
  refine ⟨hρ₀, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))))] with x hx
    rw [hx, Pi.zero_apply]; exact ⟨le_rfl, zero_le_one⟩
  · have hzero : (fun x ↦ filterConv D F ρ₀ x * (0 : DensityField D) x) =ᵐ[
        volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))))] with x hx
      rw [hx]; simp only [Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hzero]
    simp only [Pi.zero_apply, integral_zero]
    exact hVr

/-- Nonemptiness of the linear-constraint void set `admissibleVoidLinearSet`. -/
theorem nonempty_admissibleVoidLinearSet {ρMin Vr V₀ : ℝ}
    (hρ₁ : ρMin ≤ 1) (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀) :
    (admissibleVoidLinearSet D ρMin Vr V₀).Nonempty := by
  obtain ⟨ρ₀, hρ₀⟩ := nonempty_admissibleDensitySet D hρ₁ hV₀
  obtain ⟨φ₀, hφ₀⟩ := nonempty_admissibleDesignSet D hVr
  refine ⟨(φ₀, ρ₀), ?_⟩
  rw [mem_admissibleVoidLinearSet_iff]
  exact ⟨hρ₀, hφ₀⟩

private lemma exists_subseq_tendsto_toWeakSpace_prod {q : ℕ → DensityField D × DensityField D}
    {R : ℝ} (hq : ∀ k, ‖q k‖ ≤ R) :
    ∃ qBar : DensityField D × DensityField D, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D × DensityField D) (q (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (DensityField D × DensityField D) qBar)) := by
  have h1 : ∀ k, ‖(q k).1‖ ≤ R := fun k ↦ by
    have hbd := hq k
    rw [Prod.norm_def] at hbd
    exact (le_max_left _ _).trans hbd
  obtain ⟨φBar, -, σ₁, hσ₁, hw₁⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (u := fun k ↦ (q k).1) h1
  have h2 : ∀ k, ‖(q (σ₁ k)).2‖ ≤ R := fun k ↦ by
    have hbd := hq (σ₁ k)
    rw [Prod.norm_def] at hbd
    exact (le_max_right _ _).trans hbd
  obtain ⟨ρBar, -, σ₂, hσ₂, hw₂⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (u := fun k ↦ (q (σ₁ k)).2) h2
  refine ⟨(φBar, ρBar), σ₁ ∘ σ₂, hσ₁.comp hσ₂, ?_⟩
  exact tendsto_toWeakSpace_prod_of_components D (hw₁.comp hσ₂.tendsto_atTop) hw₂

private lemma exists_isMinOn_of_weakSeqContinuous_prod
    {S : Set (DensityField D × DensityField D)}
    (hS_ne : S.Nonempty) (hS_closed : TauCeti.IsWeakSeqClosed S)
    {R : ℝ} (hS_bdd : ∀ q ∈ S, ‖q‖ ≤ R)
    {g : DensityField D × DensityField D → ℝ}
    (hg_cont : ∀ (q : ℕ → DensityField D × DensityField D) (qBar : DensityField D × DensityField D),
      (∀ k, q k ∈ S) → qBar ∈ S →
      Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D × DensityField D) (q k)) atTop
        (𝓝 (toWeakSpace ℝ (DensityField D × DensityField D) qBar)) →
      Tendsto (fun k ↦ g (q k)) atTop (𝓝 (g qBar))) :
    BddBelow (g '' S) ∧ ∃ qBar ∈ S, IsMinOn g S qBar ∧ g qBar = sInf (g '' S) := by
  have hbdd : BddBelow (g '' S) := by
    by_contra hnb
    rw [bddBelow_def] at hnb
    push Not at hnb
    have hex : ∀ n : ℕ, ∃ q ∈ S, g q < -(n : ℝ) := fun n ↦ by
      obtain ⟨y, ⟨q, hqS, rfl⟩, hy⟩ := hnb (-(n : ℝ))
      exact ⟨q, hqS, hy⟩
    choose q hqS hqg using hex
    obtain ⟨qBar, σ, hσ, hweak⟩ := exists_subseq_tendsto_toWeakSpace_prod D fun n ↦ hS_bdd _ (hqS n)
    have hqBarS : qBar ∈ S :=
      (TauCeti.isWeakSeqClosed_iff.mp hS_closed) (fun k ↦ hqS (σ k)) hweak
    have hlim := hg_cont (fun k ↦ q (σ k)) qBar (fun k ↦ hqS (σ k)) hqBarS hweak
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (sub_one_lt (g qBar))))
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 - g qBar)
    let k := max N₁ N₂
    have hk1 : g qBar - 1 < g (q (σ k)) := mem_Ioi.mp (hN₁ k (le_max_left _ _))
    have hk2 : 1 - g qBar ≤ k := hN₂.trans (Nat.cast_le.mpr (le_max_right _ _))
    have hkσ : (k : ℝ) ≤ σ k := by exact_mod_cast hσ.id_le k
    have hlt := hqg (σ k)
    linarith
  refine ⟨hbdd, ?_⟩
  have himg_ne : (g '' S).Nonempty := hS_ne.image g
  let m : ℝ := sInf (g '' S)
  have hex : ∀ n : ℕ, ∃ q ∈ S, g q < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨q, hqS, rfl⟩, hy⟩ := exists_lt_of_csInf_lt himg_ne (lt_add_of_pos_right m hpos)
    exact ⟨q, hqS, hy⟩
  choose q hqS hqg using hex
  obtain ⟨qBar, σ, hσ, hweak⟩ := exists_subseq_tendsto_toWeakSpace_prod D fun n ↦ hS_bdd _ (hqS n)
  have hqBarS : qBar ∈ S :=
    (TauCeti.isWeakSeqClosed_iff.mp hS_closed) (fun k ↦ hqS (σ k)) hweak
  have hlim_g := hg_cont (fun k ↦ q (σ k)) qBar (fun k ↦ hqS (σ k)) hqBarS hweak
  have hlim_up : Tendsto (fun k ↦ m + 1 / ((σ k : ℝ) + 1)) atTop (𝓝 m) := by
    have h0 : Tendsto (fun k ↦ 1 / ((σ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hlim_m : Tendsto (fun k ↦ g (q (σ k))) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_up
      (fun k ↦ csInf_le hbdd (mem_image_of_mem g (hqS (σ k))))
      (fun k ↦ (hqg (σ k)).le)
  have hgqBar : g qBar = m := tendsto_nhds_unique hlim_g hlim_m
  refine ⟨qBar, hqBarS, isMinOn_iff.mpr fun y hy ↦ ?_, hgqBar⟩
  rw [hgqBar]
  exact csInf_le hbdd (mem_image_of_mem g hy)

/-- Generic direct-method existence of optimal void designs over any nonempty bounded weakly
sequentially closed subset `S ⊆ {(φ, ρ) | φ ∈ [0, 1], ρ ∈ [ρ_min, 1] a.e.}` in `L²(Ω)²`. -/
theorem exists_isMinOn_voidObjective_of_isWeakSeqClosed
    (F : FilterKernel d) {p ρMin cF : ℝ} (hp : 0 ≤ p) (hρMin : 0 < ρMin) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f₁ f₂ : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {S : Set (DensityField D × DensityField D)}
    (hS_ne : S.Nonempty) (hS_closed : TauCeti.IsWeakSeqClosed S)
    {R : ℝ} (hS_bdd : ∀ q ∈ S, ‖q‖ ≤ R)
    (hS_box : ∀ q ∈ S,
      (∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), q.1 y ∈ Icc 0 1) ∧
      (∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), q.2 y ∈ Icc ρMin 1))
    {Obar : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)}
    (hK : ∀ (q : DensityField D × DensityField D) (hq : q ∈ S),
      (voidCompliance D F hp hρMin hcF hF_pos C_s C_r₁ epsStar₁ f₁ u₀₁
          (hS_box q hq).1 (hS_box q hq).2,
       voidCompliance D F hp hρMin hcF hF_pos C_s C_r₂ epsStar₂ f₂ u₀₂
          (hS_box q hq).1 (hS_box q hq).2) ∈ K)
    (hObar : ContinuousOn Obar K) :
    ∃ qBar : DensityField D × DensityField D, ∃ hqBar : qBar ∈ S,
      IsMinOn (voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f₁ f₂ u₀₁ u₀₂ Obar) S qBar ∧
      Obar (voidCompliance D F hp hρMin hcF hF_pos C_s C_r₁ epsStar₁ f₁ u₀₁
            (hS_box qBar hqBar).1 (hS_box qBar hqBar).2,
          voidCompliance D F hp hρMin hcF hF_pos C_s C_r₂ epsStar₂ f₂ u₀₂
            (hS_box qBar hqBar).1 (hS_box qBar hqBar).2) =
        sInf ((voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
          f₁ f₂ u₀₁ u₀₂ Obar) '' S) := by
  let obj := voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂
    Obar
  have hcont : ∀ (q : ℕ → DensityField D × DensityField D) (qBar : DensityField D × DensityField D),
      (∀ k, q k ∈ S) → qBar ∈ S →
      Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D × DensityField D) (q k)) atTop
        (𝓝 (toWeakSpace ℝ (DensityField D × DensityField D) qBar)) →
      Tendsto (fun k ↦ obj (q k)) atTop (𝓝 (obj qBar)) := by
    intro q qBar hqk hqBar hweak
    have hc₁ := tendsto_voidCompliance_of_tendsto_toWeakSpace D F hp hρMin hcF hF_pos C_s C_r₁
      epsStar₁ f₁ u₀₁ (fun k ↦ (hS_box _ (hqk k)).1) (fun k ↦ (hS_box _ (hqk k)).2)
      (hS_box _ hqBar).1 (hS_box _ hqBar).2 hweak
    have hc₂ := tendsto_voidCompliance_of_tendsto_toWeakSpace D F hp hρMin hcF hF_pos C_s C_r₂
      epsStar₂ f₂ u₀₂ (fun k ↦ (hS_box _ (hqk k)).1) (fun k ↦ (hS_box _ (hqk k)).2)
      (hS_box _ hqBar).1 (hS_box _ hqBar).2 hweak
    have hwithin : Tendsto
        (fun k ↦ (voidCompliance D F hp hρMin hcF hF_pos C_s C_r₁ epsStar₁ f₁ u₀₁
            (hS_box _ (hqk k)).1 (hS_box _ (hqk k)).2,
          voidCompliance D F hp hρMin hcF hF_pos C_s C_r₂ epsStar₂ f₂ u₀₂
            (hS_box _ (hqk k)).1 (hS_box _ (hqk k)).2))
        atTop
        (𝓝[K] (voidCompliance D F hp hρMin hcF hF_pos C_s C_r₁ epsStar₁ f₁ u₀₁
            (hS_box _ hqBar).1 (hS_box _ hqBar).2,
          voidCompliance D F hp hρMin hcF hF_pos C_s C_r₂ epsStar₂ f₂ u₀₂
            (hS_box _ hqBar).1 (hS_box _ hqBar).2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc₁.prodMk_nhds hc₂)
        (Eventually.of_forall fun k ↦ hK _ (hqk k))
    have hO := (hObar _ (hK _ hqBar)).tendsto.comp hwithin
    refine hO.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
    · exact (voidObjective_eq D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f₁ f₂ u₀₁ u₀₂ Obar (hS_box _ (hqk k)).1 (hS_box _ (hqk k)).2).symm
    · exact (voidObjective_eq D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f₁ f₂ u₀₁ u₀₂ Obar (hS_box _ hqBar).1 (hS_box _ hqBar).2).symm
  obtain ⟨-, qBar, hqBar, hmin, hsInf⟩ :=
    exists_isMinOn_of_weakSeqContinuous_prod D hS_ne hS_closed hS_bdd hcont
  refine ⟨qBar, hqBar, hmin, ?_⟩
  rw [← voidObjective_eq D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂
    Obar (hS_box _ hqBar).1 (hS_box _ hqBar).2]
  exact hsInf

/-- **Theorem `thm:ext_void` (`ContinuousOn` on McCormick relaxation `admissibleVoidRelaxedSet`):**
existence of optimal void-material designs under `0 < ρ_min ≤ 1`, `0 ≤ V̄_r`, `ρ_min |Ω| ≤ V̄_0`,
and a positive filter lower bound `cF ≤ (F * 1)(x)` on `Ω`. -/
theorem exists_isMinOn_voidObjective_relaxed_of_continuousOn
    (F : FilterKernel d) {p ρMin cF Vr V₀ : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hρ₁ : ρMin ≤ 1) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f₁ f₂ : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Obar : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)}
    (hK : ∀ (q : DensityField D × DensityField D) (hq : q ∈ admissibleVoidRelaxedSet D ρMin Vr V₀),
      (voidCompliance D F hp hρMin hcF hF_pos C_s C_r₁ epsStar₁ f₁ u₀₁
          ((mem_admissibleVoidRelaxedSet_iff D).mp hq).2.1
          ((mem_admissibleDensitySet_iff D).mp
            ((mem_admissibleVoidRelaxedSet_iff D).mp hq).1).1,
       voidCompliance D F hp hρMin hcF hF_pos C_s C_r₂ epsStar₂ f₂ u₀₂
          ((mem_admissibleVoidRelaxedSet_iff D).mp hq).2.1
          ((mem_admissibleDensitySet_iff D).mp
            ((mem_admissibleVoidRelaxedSet_iff D).mp hq).1).1) ∈ K)
    (hObar : ContinuousOn Obar K) :
    ∃ qBar ∈ admissibleVoidRelaxedSet D ρMin Vr V₀,
      IsMinOn (voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f₁ f₂ u₀₁ u₀₂ Obar) (admissibleVoidRelaxedSet D ρMin Vr V₀) qBar := by
  obtain ⟨qBar, hqBar, hmin, _⟩ := exists_isMinOn_voidObjective_of_isWeakSeqClosed D F hp hρMin hcF
    hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂
    (nonempty_admissibleVoidRelaxedSet D hρ₁ hVr hV₀)
    (isWeakSeqClosed_admissibleVoidRelaxedSet D ρMin Vr V₀)
    (fun _ hq ↦ norm_le_of_mem_admissibleVoidRelaxedSet D hρMin.le hq)
    (fun _ hq ↦ ⟨((mem_admissibleVoidRelaxedSet_iff D).mp hq).2.1,
      ((mem_admissibleDensitySet_iff D).mp
        ((mem_admissibleVoidRelaxedSet_iff D).mp hq).1).1⟩) hK hObar
  exact ⟨qBar, hqBar, hmin⟩

/-- **Theorem `thm:ext_void` on `admissibleVoidRelaxedSet` for continuous `Obar`.** -/
theorem exists_isMinOn_voidObjective_relaxed
    (F : FilterKernel d) {p ρMin cF Vr V₀ : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hρ₁ : ρMin ≤ 1) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f₁ f₂ : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Obar : ℝ × ℝ → ℝ} (hObar : Continuous Obar) :
    ∃ qBar ∈ admissibleVoidRelaxedSet D ρMin Vr V₀,
      IsMinOn (voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f₁ f₂ u₀₁ u₀₂ Obar) (admissibleVoidRelaxedSet D ρMin Vr V₀) qBar :=
  exists_isMinOn_voidObjective_relaxed_of_continuousOn D F hp hρMin hρ₁ hcF hF_pos hVr hV₀
    C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ (K := univ) (fun _ _ ↦ mem_univ _)
    hObar.continuousOn

/-- Relaxed infimum lower bound: the infimum of `voidObjective` over `admissibleVoidRelaxedSet`
is at most its infimum over the original non-weakly-closed set `admissibleVoidPairSet`. -/
theorem sInf_voidObjective_relaxed_le_pair
    (F : FilterKernel d) {p ρMin cF Vr V₀ : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hρ₁ : ρMin ≤ 1) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f₁ f₂ : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Obar : ℝ × ℝ → ℝ} (hObar : Continuous Obar) :
    sInf ((voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f₁ f₂ u₀₁ u₀₂ Obar) '' admissibleVoidRelaxedSet D ρMin Vr V₀) ≤
      sInf ((voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f₁ f₂ u₀₁ u₀₂ Obar) '' admissibleVoidPairSet D ρMin Vr V₀) := by
  obtain ⟨qBar, hqBar, hmin⟩ := exists_isMinOn_voidObjective_relaxed D F hp hρMin hρ₁ hcF hF_pos
    hVr hV₀ C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ hObar
  have hbdd : BddBelow ((voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
      f₁ f₂ u₀₁ u₀₂ Obar) '' admissibleVoidRelaxedSet D ρMin Vr V₀) :=
    ⟨_, by rintro _ ⟨q, hq, rfl⟩; exact isMinOn_iff.mp hmin q hq⟩
  exact csInf_le_csInf hbdd
    ((nonempty_admissibleVoidPairSet D hρ₁ hVr hV₀).image _)
    (image_mono (admissibleVoidPairSet_subset_relaxed D ρMin Vr V₀))

/-- **Theorem `thm:ext_void` on `admissibleVoidFilteredSet` (filtered bilinear volume constraint
`∫ (F * ρ) φ ≤ V̄_r`).** -/
theorem exists_isMinOn_voidObjective_filtered
    (F : FilterKernel d) {p ρMin cF Vr V₀ : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hρ₁ : ρMin ≤ 1) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f₁ f₂ : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Obar : ℝ × ℝ → ℝ} (hObar : Continuous Obar) :
    ∃ qBar ∈ admissibleVoidFilteredSet D F ρMin Vr V₀,
      IsMinOn (voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f₁ f₂ u₀₁ u₀₂ Obar) (admissibleVoidFilteredSet D F ρMin Vr V₀) qBar := by
  obtain ⟨qBar, hqBar, hmin, _⟩ := exists_isMinOn_voidObjective_of_isWeakSeqClosed D F hp hρMin hcF
    hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂
    (nonempty_admissibleVoidFilteredSet D F hρ₁ hVr hV₀)
    (isWeakSeqClosed_admissibleVoidFilteredSet D F ρMin Vr V₀)
    (fun _ hq ↦ norm_le_of_mem_admissibleVoidFilteredSet D hρMin.le hq)
    (fun _ hq ↦ ⟨((mem_admissibleVoidFilteredSet_iff D).mp hq).2.1,
      ((mem_admissibleDensitySet_iff D).mp
        ((mem_admissibleVoidFilteredSet_iff D).mp hq).1).1⟩)
    (K := univ) (fun _ _ ↦ mem_univ _) hObar.continuousOn
  exact ⟨qBar, hqBar, hmin⟩

/-- **Theorem `thm:ext_void` on `admissibleVoidLinearSet` (decoupled linear volume constraints
`∫ φ ≤ V̄_r`, `∫ ρ ≤ V̄_0`, `responsive.tex:760`).** -/
theorem exists_isMinOn_voidObjective_linear
    (F : FilterKernel d) {p ρMin cF Vr V₀ : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hρ₁ : ρMin ≤ 1) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f₁ f₂ : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Obar : ℝ × ℝ → ℝ} (hObar : Continuous Obar) :
    ∃ qBar ∈ admissibleVoidLinearSet D ρMin Vr V₀,
      IsMinOn (voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f₁ f₂ u₀₁ u₀₂ Obar) (admissibleVoidLinearSet D ρMin Vr V₀) qBar := by
  obtain ⟨qBar, hqBar, hmin, _⟩ := exists_isMinOn_voidObjective_of_isWeakSeqClosed D F hp hρMin hcF
    hF_pos C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂
    (nonempty_admissibleVoidLinearSet D hρ₁ hVr hV₀)
    (isWeakSeqClosed_admissibleVoidLinearSet D ρMin Vr V₀)
    (fun _ hq ↦ norm_le_of_mem_admissibleVoidLinearSet D hρMin.le hq)
    (fun _ hq ↦ ⟨((mem_admissibleDesignSet_iff D).mp
        ((mem_admissibleVoidLinearSet_iff D).mp hq).2).1,
      ((mem_admissibleDensitySet_iff D).mp
        ((mem_admissibleVoidLinearSet_iff D).mp hq).1).1⟩)
    (K := univ) (fun _ _ ↦ mem_univ _) hObar.continuousOn
  exact ⟨qBar, hqBar, hmin⟩

/-- Existence of an optimal void design minimizing the blocking-load ratio `𝒞(φ, ρ, 1) / 𝒞(φ, ρ, 0)`
over `admissibleVoidRelaxedSet` when `f|_{U₀} ≠ 0` (`responsive.tex:742-745`). -/
theorem exists_isMinOn_voidBlockingRatio_relaxed
    (F : FilterKernel d) {p ρMin cF Vr V₀ : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hρ₁ : ρMin ≤ 1) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₂ : L2TensorField D.dom) (f : D.TractionSpace)
    (hf : ∃ w : D.TestSpace, D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom) ≠ 0) :
    ∃ qBar ∈ admissibleVoidRelaxedSet D ρMin Vr V₀,
      IsMinOn (voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ 0 epsStar₂
        f f 0 0 blockingObar) (admissibleVoidRelaxedSet D ρMin Vr V₀) qBar := by
  obtain ⟨cMin, hcMin_pos, hcMin⟩ :=
    exists_pos_le_voidCompliance_of_traction_ne_zero D C_s C_r₁ f hf
  exact exists_isMinOn_voidObjective_relaxed_of_continuousOn D F hp hρMin hρ₁ hcF hF_pos hVr hV₀
    C_s C_r₁ C_r₂ 0 epsStar₂ f f 0 0 (K := Ici cMin ×ˢ univ)
    (fun _ hq ↦ ⟨hcMin F hp hρMin hcF hF_pos
      ((mem_admissibleVoidRelaxedSet_iff D).mp hq).2.1
      ((mem_admissibleDensitySet_iff D).mp
        ((mem_admissibleVoidRelaxedSet_iff D).mp hq).1).1, mem_univ _⟩)
    (continuousOn_blockingObar hcMin_pos)

/-- Existence of an optimal void design minimizing the blocking-load ratio over
`admissibleVoidFilteredSet` when `f|_{U₀} ≠ 0`. -/
theorem exists_isMinOn_voidBlockingRatio_filtered
    (F : FilterKernel d) {p ρMin cF Vr V₀ : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hρ₁ : ρMin ≤ 1) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₂ : L2TensorField D.dom) (f : D.TractionSpace)
    (hf : ∃ w : D.TestSpace, D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom) ≠ 0) :
    ∃ qBar ∈ admissibleVoidFilteredSet D F ρMin Vr V₀,
      IsMinOn (voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ 0 epsStar₂
        f f 0 0 blockingObar) (admissibleVoidFilteredSet D F ρMin Vr V₀) qBar := by
  obtain ⟨cMin, hcMin_pos, hcMin⟩ :=
    exists_pos_le_voidCompliance_of_traction_ne_zero D C_s C_r₁ f hf
  obtain ⟨qBar, hqBar, hmin, _⟩ := exists_isMinOn_voidObjective_of_isWeakSeqClosed D F hp hρMin hcF
    hF_pos C_s C_r₁ C_r₂ 0 epsStar₂ f f 0 0
    (nonempty_admissibleVoidFilteredSet D F hρ₁ hVr hV₀)
    (isWeakSeqClosed_admissibleVoidFilteredSet D F ρMin Vr V₀)
    (fun _ hq ↦ norm_le_of_mem_admissibleVoidFilteredSet D hρMin.le hq)
    (fun _ hq ↦ ⟨((mem_admissibleVoidFilteredSet_iff D).mp hq).2.1,
      ((mem_admissibleDensitySet_iff D).mp
        ((mem_admissibleVoidFilteredSet_iff D).mp hq).1).1⟩)
    (K := Ici cMin ×ˢ univ)
    (fun _ hq ↦ ⟨hcMin F hp hρMin hcF hF_pos
      ((mem_admissibleVoidFilteredSet_iff D).mp hq).2.1
      ((mem_admissibleDensitySet_iff D).mp
        ((mem_admissibleVoidFilteredSet_iff D).mp hq).1).1, mem_univ _⟩)
    (continuousOn_blockingObar hcMin_pos)
  exact ⟨qBar, hqBar, hmin⟩

/-- Existence of an optimal void design minimizing the blocking-load ratio over
`admissibleVoidLinearSet` when `f|_{U₀} ≠ 0`. -/
theorem exists_isMinOn_voidBlockingRatio_linear
    (F : FilterKernel d) {p ρMin cF Vr V₀ : ℝ} (hp : 0 ≤ p)
    (hρMin : 0 < ρMin) (hρ₁ : ρMin ≤ 1) (hcF : 0 < cF)
    (hF_pos : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      cF ≤ filterConv D F (DensityField.const D 1) x)
    (hVr : 0 ≤ Vr) (hV₀ : ρMin * D.vol ≤ V₀)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₂ : L2TensorField D.dom) (f : D.TractionSpace)
    (hf : ∃ w : D.TestSpace, D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom) ≠ 0) :
    ∃ qBar ∈ admissibleVoidLinearSet D ρMin Vr V₀,
      IsMinOn (voidObjective D F hp hρMin hcF hF_pos C_s C_r₁ C_r₂ 0 epsStar₂
        f f 0 0 blockingObar) (admissibleVoidLinearSet D ρMin Vr V₀) qBar := by
  obtain ⟨cMin, hcMin_pos, hcMin⟩ :=
    exists_pos_le_voidCompliance_of_traction_ne_zero D C_s C_r₁ f hf
  obtain ⟨qBar, hqBar, hmin, _⟩ := exists_isMinOn_voidObjective_of_isWeakSeqClosed D F hp hρMin hcF
    hF_pos C_s C_r₁ C_r₂ 0 epsStar₂ f f 0 0
    (nonempty_admissibleVoidLinearSet D hρ₁ hVr hV₀)
    (isWeakSeqClosed_admissibleVoidLinearSet D ρMin Vr V₀)
    (fun _ hq ↦ norm_le_of_mem_admissibleVoidLinearSet D hρMin.le hq)
    (fun _ hq ↦ ⟨((mem_admissibleDesignSet_iff D).mp
        ((mem_admissibleVoidLinearSet_iff D).mp hq).2).1,
      ((mem_admissibleDensitySet_iff D).mp
        ((mem_admissibleVoidLinearSet_iff D).mp hq).1).1⟩)
    (K := Ici cMin ×ˢ univ)
    (fun _ hq ↦ ⟨hcMin F hp hρMin hcF hF_pos
      ((mem_admissibleDesignSet_iff D).mp
        ((mem_admissibleVoidLinearSet_iff D).mp hq).2).1
      ((mem_admissibleDensitySet_iff D).mp
        ((mem_admissibleVoidLinearSet_iff D).mp hq).1).1, mem_univ _⟩)
    (continuousOn_blockingObar hcMin_pos)
  exact ⟨qBar, hqBar, hmin⟩

end VoidExistence

end Papers.arxiv_2107_08895

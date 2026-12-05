module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huy Chieu, Nguyen Thi Quynh Trang,
   Ha Anh Tuan, "Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a
   Class of Non-prox-regular Functions", arXiv:2109.03399, https://arxiv.org/abs/2109.03399.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ExtendedTwiceDiff
public import PaperLib.Optimization.VariationalAnalysis.ParabolicSubderivative
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2109_03399.CompositeFirstOrder
public import Papers.arxiv_2109_03399.CompositeSecondOrder
public import Papers.arxiv_2109_03399.CompositeSecondOrderDefs
public import Papers.arxiv_2109_03399.QuadraticGrowth
public import Papers.arxiv_2109_03399.SubregularGrowth

import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
import TauCeti.Analysis.Convex.Conjugate

/-!
# Composite Quadratic Growth and Strong Metric Subregularity

This module formalizes the composite Lagrangian `compositeLagrangian`, its partial extended
Hessian `lagrangianXXHessian` (`isExtendedTwiceDiffAt_compositeLagrangian_fst`), and
Corollary 4.1 of Chieu, Trang, and Tuan (arXiv:2109.03399) for composite
optimization problems `f = φ + g ∘ F`: the six-way equivalence (`corollary_4_1_tfae` and
`corollary_4_1_i_iff_ii`..`vi`), the exact quadratic growth modulus formula
(`corollary_4_1_modulus`), and the combined result (`corollary_4_1`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2109_03399

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped InnerProductSpace

/-! ### Composite Lagrangian and Partial Extended Hessian -/

section CompositeLagrangian

section LagrangianDef

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The composite Lagrangian `L(x, y) = φ(x) + ⟪F(x), y⟫_ℝ - g⋆(y)`. -/
noncomputable def compositeLagrangian
    (φ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) (x : H₁) (y : H₂) : EReal :=
  φ x + ((⟪F x, y⟫_ℝ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ H₂) g y

/-- Definitional unfolding of `compositeLagrangian`. -/
theorem compositeLagrangian_def
    (φ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) :
    compositeLagrangian φ g F = fun x y ↦
      φ x + ((⟪F x, y⟫_ℝ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ H₂) g y := by
  rfl

/-- Pointwise evaluation formula for `compositeLagrangian`. -/
@[simp]
theorem compositeLagrangian_apply
    (φ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) (x : H₁) (y : H₂) :
    compositeLagrangian φ g F x y =
      φ x + ((⟪F x, y⟫_ℝ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ H₂) g y := by
  rfl

end LagrangianDef

section HessianDef

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The partial extended Hessian `∇²_{xx} L(x̄, y) = A + hessianComp H₂F y` of the composite
Lagrangian with respect to `x`. -/
noncomputable def lagrangianXXHessian
    (A : H₁ →L[ℝ] H₁) (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (y : H₂) : H₁ →L[ℝ] H₁ :=
  A + VariationalAnalysis.hessianComp H₂F y

/-- Definitional unfolding of `lagrangianXXHessian`. -/
theorem lagrangianXXHessian_def
    (A : H₁ →L[ℝ] H₁) (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (y : H₂) :
    lagrangianXXHessian A H₂F y = A + VariationalAnalysis.hessianComp H₂F y := by
  rfl

/-- Pointwise evaluation formula for `lagrangianXXHessian`. -/
@[simp]
theorem lagrangianXXHessian_apply
    (A : H₁ →L[ℝ] H₁) (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (y : H₂) (w : H₁) :
    lagrangianXXHessian A H₂F y w = A w + (H₂F w).adjoint y := by
  rw [lagrangianXXHessian_def, add_apply, VariationalAnalysis.hessianComp_apply]

/-- Quadratic form identity for `lagrangianXXHessian`:
`⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ = ⟪A w, w⟫_ℝ + ⟪y, H₂F w w⟫_ℝ`. -/
theorem inner_lagrangianXXHessian_left
    (A : H₁ →L[ℝ] H₁) (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (y : H₂) (w : H₁) :
    ⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ = ⟪A w, w⟫_ℝ + ⟪y, H₂F w w⟫_ℝ := by
  rw [lagrangianXXHessian_def, add_apply, inner_add_left,
    VariationalAnalysis.inner_hessianComp_left]

private lemma isExtendedTwiceDiffAt_const_coe [MeasureSpace H₁] (xBar : H₁) (c : ℝ) :
    VariationalAnalysis.IsExtendedTwiceDiffAt (fun _ : H₁ ↦ (c : EReal)) xBar 0 0 := by
  have hgrad : gradient (fun _ : H₁ ↦ c) = fun _ ↦ (0 : H₁) := by
    ext x; rw [gradient, fderiv_const_apply, map_zero]
  have h0 := VariationalAnalysis.IsExtendedTwiceDiffAt.of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall fun _ ↦ differentiableAt_const c)
    (by rw [hgrad]; exact hasFDerivAt_const (0 : H₁) xBar)
  rwa [hgrad] at h0

/-- For fixed `y` with `g⋆(y)` finite, `x ↦ compositeLagrangian φ g F x y` is extended twice
differentiable at `xBar` with gradient `gφ + DF.adjoint y` and extended Hessian
`lagrangianXXHessian A H₂F y`. -/
theorem isExtendedTwiceDiffAt_compositeLagrangian_fst [MeasureSpace H₁]
    {φ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar gφ : H₁}
    {A : H₁ →L[ℝ] H₁} {DF : H₁ →L[ℝ] H₂} {H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂} {y : H₂}
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar gφ A)
    (hF : VariationalAnalysis.IsExtendedTwiceDiffAtVec F xBar DF H₂F)
    (hgstar_bot : TauCeti.fenchelConjugate (innerₗ H₂) g y ≠ ⊥)
    (hgstar_top : TauCeti.fenchelConjugate (innerₗ H₂) g y ≠ ⊤) :
    VariationalAnalysis.IsExtendedTwiceDiffAt
      (fun x ↦ compositeLagrangian φ g F x y) xBar (gφ + DF.adjoint y)
      (lagrangianXXHessian A H₂F y) := by
  have hFy : VariationalAnalysis.IsExtendedTwiceDiffAt
      (fun x ↦ ((⟪F x, y⟫_ℝ : ℝ) : EReal)) xBar (DF.adjoint y)
      (VariationalAnalysis.hessianComp H₂F y) := by
    have h := (VariationalAnalysis.isExtendedTwiceDiffAtVec_iff.mp hF) y
    simpa only [real_inner_comm] using h
  set c : ℝ := (TauCeti.fenchelConjugate (innerₗ H₂) g y).toReal
  have hc_eq : TauCeti.fenchelConjugate (innerₗ H₂) g y = (c : EReal) :=
    (EReal.coe_toReal hgstar_top hgstar_bot).symm
  have hsum := (hφ.add hFy).add (isExtendedTwiceDiffAt_const_coe xBar (-c))
  have hfun : (fun x ↦ φ x + ((⟪F x, y⟫_ℝ : ℝ) : EReal) + ((-c : ℝ) : EReal)) =
      fun x ↦ compositeLagrangian φ g F x y := by
    ext x
    rw [compositeLagrangian_apply, hc_eq, sub_eq_add_neg, EReal.coe_neg]
  rw [hfun, add_zero, add_zero, ← lagrangianXXHessian_def] at hsum
  exact hsum

end HessianDef

end CompositeLagrangian

/-! ### Second-Order Lagrangian Representation -/

section SecondOrderRepresentation

private lemma ereal_neg_coe_add_coe_cancel (a : ℝ) (x : EReal) :
    ((-a : ℝ) : EReal) + ((a : EReal) + x) = x := by
  cases x with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma ereal_coe_add_iSup {ι : Sort*} (a : ℝ) (f : ι → EReal) :
    (a : EReal) + (⨆ i, f i) = ⨆ i, ((a : EReal) + f i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ add_le_add le_rfl (le_iSup f i))
  have h1 : (⨆ i, f i) ≤ ((-a : ℝ) : EReal) + ⨆ i, ((a : EReal) + f i) :=
    iSup_le fun i ↦ by
      rw [← ereal_neg_coe_add_coe_cancel a (f i)]
      exact add_le_add le_rfl (le_iSup (fun j ↦ (a : EReal) + f j) i)
  calc (a : EReal) + ⨆ i, f i
      ≤ (a : EReal) + (((-a : ℝ) : EReal) + ⨆ i, ((a : EReal) + f i)) := add_le_add le_rfl h1
    _ = ⨆ i, ((a : EReal) + f i) := by
        simpa [neg_neg] using ereal_neg_coe_add_coe_cancel (-a) (⨆ i, ((a : EReal) + f i))

private lemma ereal_coe_add_add_coe (a b : ℝ) (x : EReal) :
    (a : EReal) + ((b : EReal) + x) = ((a + b : ℝ) : EReal) + x := by
  cases x with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma isCompositeRep_eventually_lowerSemicontinuousAt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [MeasureSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁}
    {DF : H₁ →L[ℝ] H₂} {H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂} {ℓ : ℝ}
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) :
    ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt ψ x := by
  rcases isCompositeRep_iff.mp hrep with ⟨_, _, ⟨O, hO, hOF⟩, hF, _, _, hg_lsc, _, _⟩
  obtain ⟨K, U_F, hU_F, hF_lip⟩ := hF.exists_lipschitzOnWith
  rcases mem_nhds_iff.mp (Filter.inter_mem hO hU_F) with ⟨W, hW_sub, hW_open, hxW⟩
  refine Filter.mem_of_superset (hW_open.mem_nhds hxW) fun x hx ↦ ?_
  have hF_cont : ContinuousAt F x :=
    hF_lip.continuousOn.continuousAt
      (Filter.mem_of_superset (hW_open.mem_nhds hx) fun y hy ↦ (hW_sub hy).2)
  have hlsc_comp : LowerSemicontinuousAt (fun y ↦ g (F y)) x :=
    (hg_lsc.lowerSemicontinuousAt (F x)).comp hF_cont
  intro a ha
  have ha' : a < g (F x) := by rwa [← hOF x (hW_sub hx).1]
  filter_upwards [hlsc_comp a ha', hW_open.mem_nhds hx] with y hy_lt hyW
  rwa [hOF y (hW_sub hyW).1]

/-- For every direction `w : H₁`, adding `⟪A w, w⟫_ℝ` to `secondSubderiv ψ xBar vBar w` equals
the supremum over Lagrange multipliers `y ∈ Λ(xBar, vBar)` of
`⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ + secondSubderiv g (F xBar) y (DF w)`. -/
theorem coe_inner_add_secondSubderiv_eq_iSup_lagrangian {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [MeasureSpace H₁] [BorelSpace H₁]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H₁)]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar vBar : H₁}
    (A : H₁ →L[ℝ] H₁) {DF : H₁ →L[ℝ] H₂} {H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂} {ℓ κ : ℝ}
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF vBar κ) (w : H₁) :
    ((⟪A w, w⟫_ℝ : ℝ) : EReal) + VariationalAnalysis.secondSubderiv ψ xBar vBar w =
      ⨆ y ∈ lagrangeMultipliers g F xBar DF vBar,
        ((⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ : ℝ) : EReal) +
          VariationalAnalysis.secondSubderiv g (F xBar) y (DF w) := by
  rw [(proposition_3_2_ii hrep hvBar hbasic).2.1 w, dualSecondOrderVal_def,
    ereal_coe_add_iSup]
  refine iSup_congr fun y ↦ ?_
  rw [ereal_coe_add_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [dualSecondOrderObj_def, ereal_coe_add_add_coe, inner_lagrangianXXHessian_left]

end SecondOrderRepresentation

/-! ### Corollary 4.1: Composite Quadratic Growth Characterization -/

section Corollary41

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [MeasureSpace H₁] [BorelSpace H₁]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H₁)]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
  {φ ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar gφ : H₁}
  {A : H₁ →L[ℝ] H₁} {DF : H₁ →L[ℝ] H₂} {H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂} {ℓ κ : ℝ}

/-- Six-way equivalence characterizing the quadratic growth condition and strong metric
subregularity of the limiting subdifferential for a composite sum `f = φ + g ∘ F` under the
basic second-order assumptions (H1)–(H3) and prox-regularity of `ψ` at `(xBar, -gφ)`. -/
theorem corollary_4_1_tfae
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar gφ A)
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hstat : -gφ ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF (-gφ) κ)
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-gφ)) :
    List.TFAE [
      SatisfiesQGC (fun x ↦ φ x + ψ x) xBar,
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        ∀ w ∈ VariationalAnalysis.criticalCone ψ xBar (-gφ), (0 : EReal) ≤
          ⨆ y ∈ lagrangeMultipliers g F xBar DF (-gφ),
            ((⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ : ℝ) : EReal) +
              VariationalAnalysis.secondSubderiv g (F xBar) y (DF w),
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        IsLocalMin (fun x ↦ φ x + ψ x) xBar,
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-gφ) w,
        0 < ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ,
      ∃ c : ℝ, 0 < c ∧ ∀ w : H₁, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-gφ) w,
        c * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ,
      ∀ w ∈ VariationalAnalysis.criticalCone ψ xBar (-gφ), w ≠ 0 → (0 : EReal) <
        ⨆ y ∈ lagrangeMultipliers g F xBar DF (-gφ),
          ((⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ : ℝ) : EReal) +
            VariationalAnalysis.secondSubderiv g (F xBar) y (DF w)
    ] := by
  have hmsqc : SatisfiesMSQC ψ g F xBar :=
    satisfiesMSQC_iff.mpr ⟨κ, (satisfiesBasicAssumptions_iff.mp hbasic).1⟩
  have hstat_prox : -gφ ∈ VariationalAnalysis.proximalSubdiff ψ xBar :=
    (proposition_3_1_subdiff hrep hmsqc).1.symm ▸ hstat
  have htfae := theorem_4_1_tfae hφ_bot hψ_bot hφ
    (isCompositeRep_eventually_lowerSemicontinuousAt hrep) hstat
    (hrep.isSubdifferentiallyContinuousAtFor (-gφ)) hψ_prox
    (proposition_3_2_iii hrep hstat hbasic)
  have h2 : (∀ w : H₁, (0 : EReal) ≤
        ((⟪A w, w⟫_ℝ : ℝ) : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-gφ) w) ↔
      (∀ w ∈ VariationalAnalysis.criticalCone ψ xBar (-gφ), (0 : EReal) ≤
        ⨆ y ∈ lagrangeMultipliers g F xBar DF (-gφ),
          ((⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ : ℝ) : EReal) +
            VariationalAnalysis.secondSubderiv g (F xBar) y (DF w)) := by
    simp_rw [← coe_inner_add_secondSubderiv_eq_iSup_lagrangian A hrep hstat hbasic]
    refine ⟨fun h w _ ↦ h w, fun h w ↦ ?_⟩
    by_cases hw : w ∈ VariationalAnalysis.criticalCone ψ xBar (-gφ)
    · exact h w hw
    · rw [VariationalAnalysis.secondSubderiv_eq_top_of_notMem_criticalCone hstat_prox hw,
        EReal.coe_add_top]; exact le_top
  have h6 : (∀ w ≠ 0, (0 : EReal) <
        ((⟪A w, w⟫_ℝ : ℝ) : EReal) + VariationalAnalysis.secondSubderiv ψ xBar (-gφ) w) ↔
      (∀ w ∈ VariationalAnalysis.criticalCone ψ xBar (-gφ), w ≠ 0 → (0 : EReal) <
        ⨆ y ∈ lagrangeMultipliers g F xBar DF (-gφ),
          ((⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ : ℝ) : EReal) +
            VariationalAnalysis.secondSubderiv g (F xBar) y (DF w)) := by
    simp_rw [← coe_inner_add_secondSubderiv_eq_iSup_lagrangian A hrep hstat hbasic]
    refine ⟨fun h w _ hw0 ↦ h w hw0, fun h w hw0 ↦ ?_⟩
    by_cases hw : w ∈ VariationalAnalysis.criticalCone ψ xBar (-gφ)
    · exact h w hw hw0
    · rw [VariationalAnalysis.secondSubderiv_eq_top_of_notMem_criticalCone hstat_prox hw,
        EReal.coe_add_top]; exact EReal.coe_lt_top 0
  tfae_have 1 ↔ 2 := (htfae.out 1 2).trans (and_congr_right fun _ ↦ h2)
  tfae_have 1 ↔ 3 := htfae.out 1 3
  tfae_have 1 ↔ 4 := htfae.out 1 4
  tfae_have 1 ↔ 5 := htfae.out 1 5
  tfae_have 1 ↔ 6 := (htfae.out 1 6).trans h6
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of Corollary 4.1 for `φ + g ∘ F`. -/
theorem corollary_4_1_i_iff_ii
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar gφ A)
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hstat : -gφ ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF (-gφ) κ)
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-gφ)) :
    SatisfiesQGC (fun x ↦ φ x + ψ x) xBar ↔
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        ∀ w ∈ VariationalAnalysis.criticalCone ψ xBar (-gφ), (0 : EReal) ≤
          ⨆ y ∈ lagrangeMultipliers g F xBar DF (-gφ),
            ((⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ : ℝ) : EReal) +
              VariationalAnalysis.secondSubderiv g (F xBar) y (DF w) :=
  (corollary_4_1_tfae hφ_bot hψ_bot hφ hrep hstat hbasic hψ_prox).out 1 2

/-- Equivalence `(i) ↔ (iii)` of Corollary 4.1 for `φ + g ∘ F`. -/
theorem corollary_4_1_i_iff_iii
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar gφ A)
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hstat : -gφ ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF (-gφ) κ)
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-gφ)) :
    SatisfiesQGC (fun x ↦ φ x + ψ x) xBar ↔
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        IsLocalMin (fun x ↦ φ x + ψ x) xBar :=
  (corollary_4_1_tfae hφ_bot hψ_bot hφ hrep hstat hbasic hψ_prox).out 1 3

/-- Equivalence `(i) ↔ (iv)` of Corollary 4.1 for `φ + g ∘ F`. -/
theorem corollary_4_1_i_iff_iv
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar gφ A)
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hstat : -gφ ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF (-gφ) κ)
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-gφ)) :
    SatisfiesQGC (fun x ↦ φ x + ψ x) xBar ↔
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-gφ) w,
        0 < ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ :=
  (corollary_4_1_tfae hφ_bot hψ_bot hφ hrep hstat hbasic hψ_prox).out 1 4

/-- Equivalence `(i) ↔ (v)` of Corollary 4.1 for `φ + g ∘ F`. -/
theorem corollary_4_1_i_iff_v
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar gφ A)
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hstat : -gφ ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF (-gφ) κ)
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-gφ)) :
    SatisfiesQGC (fun x ↦ φ x + ψ x) xBar ↔
      ∃ c : ℝ, 0 < c ∧ ∀ w : H₁, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-gφ) w,
        c * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ :=
  (corollary_4_1_tfae hφ_bot hψ_bot hφ hrep hstat hbasic hψ_prox).out 1 5

/-- Equivalence `(i) ↔ (vi)` of Corollary 4.1 for `φ + g ∘ F`. -/
theorem corollary_4_1_i_iff_vi
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar gφ A)
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hstat : -gφ ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF (-gφ) κ)
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-gφ)) :
    SatisfiesQGC (fun x ↦ φ x + ψ x) xBar ↔
      ∀ w ∈ VariationalAnalysis.criticalCone ψ xBar (-gφ), w ≠ 0 → (0 : EReal) <
        ⨆ y ∈ lagrangeMultipliers g F xBar DF (-gφ),
          ((⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ : ℝ) : EReal) +
            VariationalAnalysis.secondSubderiv g (F xBar) y (DF w) :=
  (corollary_4_1_tfae hφ_bot hψ_bot hφ hrep hstat hbasic hψ_prox).out 1 6

/-- Under the standing composite hypotheses and quadratic growth at `xBar`, the exact quadratic
growth modulus of `φ + ψ` equals `theorem41ModulusInf ψ xBar gφ A`. -/
theorem corollary_4_1_modulus
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar gφ A)
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hstat : -gφ ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF (-gφ) κ)
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-gφ))
    (hqgc : SatisfiesQGC (fun x ↦ φ x + ψ x) xBar) :
    quadraticGrowthModulus (fun x ↦ φ x + ψ x) xBar = theorem41ModulusInf ψ xBar gφ A :=
  theorem_4_1_modulus hφ_bot hψ_bot hφ
    (isCompositeRep_eventually_lowerSemicontinuousAt hrep) hstat
    (hrep.isSubdifferentiallyContinuousAtFor (-gφ)) hψ_prox
    (proposition_3_2_iii hrep hstat hbasic) hqgc

/-- **Corollary 4.1**: combined second-order characterization of quadratic growth
and strong metric subregularity of the subdifferential together with the exact quadratic growth
modulus formula for composite optimization problems `φ + g ∘ F`. -/
theorem corollary_4_1
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hφ : VariationalAnalysis.IsExtendedTwiceDiffAt φ xBar gφ A)
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hstat : -gφ ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF (-gφ) κ)
    (hψ_prox : VariationalAnalysis.IsProxRegularAtFor ψ xBar (-gφ)) :
    List.TFAE [
      SatisfiesQGC (fun x ↦ φ x + ψ x) xBar,
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        ∀ w ∈ VariationalAnalysis.criticalCone ψ xBar (-gφ), (0 : EReal) ≤
          ⨆ y ∈ lagrangeMultipliers g F xBar DF (-gφ),
            ((⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ : ℝ) : EReal) +
              VariationalAnalysis.secondSubderiv g (F xBar) y (DF w),
      VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ φ x + ψ x)) xBar 0 ∧
        IsLocalMin (fun x ↦ φ x + ψ x) xBar,
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-gφ) w,
        0 < ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ,
      ∃ c : ℝ, 0 < c ∧ ∀ w : H₁, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff ψ) xBar (-gφ) w,
        c * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ + ⟪z, w⟫_ℝ,
      ∀ w ∈ VariationalAnalysis.criticalCone ψ xBar (-gφ), w ≠ 0 → (0 : EReal) <
        ⨆ y ∈ lagrangeMultipliers g F xBar DF (-gφ),
          ((⟪lagrangianXXHessian A H₂F y w, w⟫_ℝ : ℝ) : EReal) +
            VariationalAnalysis.secondSubderiv g (F xBar) y (DF w)
    ] ∧
    (SatisfiesQGC (fun x ↦ φ x + ψ x) xBar →
      quadraticGrowthModulus (fun x ↦ φ x + ψ x) xBar = theorem41ModulusInf ψ xBar gφ A) :=
  ⟨corollary_4_1_tfae hφ_bot hψ_bot hφ hrep hstat hbasic hψ_prox,
    corollary_4_1_modulus hφ_bot hψ_bot hφ hrep hstat hbasic hψ_prox⟩

end Corollary41

end Papers.arxiv_2109_03399

end

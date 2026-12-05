module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -F. Pommaret, "How Many Structure
   Constants Do Exist in Riemannian Geometry", arXiv:2105.15126 (v1),
   https://arxiv.org/abs/2105.15126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Schwarzian
public import PaperLib.Geometry.GeometricStructures.Pseudogroups
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One-Dimensional Lie Pseudogroups, Medolaghi Operators, and Vessiot Structure Equations

This module formalizes the one-dimensional Lie pseudogroup, Medolaghi operator, and Vessiot
structure equation theory from Section 1 and Section 2 (Example 2.1) of J.-F. Pommaret,
*How Many Structure Constants Do Exist in Riemannian Geometry* (`arXiv:2105.15126v1`):

1. **1D affine pseudogroup and pre-Schwarzian connection object**: the smooth one-dimensional
   affine pseudogroup `affinePseudogroup1D` cut out by $y_{xx} = 0$, global affine
   transformations $x \mapsto a x + b$ ($a \neq 0$), finite and linearized ODE integration on
   connected open domains, the real pre-Schwarzian invariant `preSchwarzianReal`
   ($\Phi = f'' / f'$) and its cocycle chain rule, and contravariant pullback actions
   `pullbackConn1D` and `pullbackForm1D` on $1$D affine connections $\gamma$
   and $1$-forms $\alpha$.
2. **Medolaghi operators, Lie-operator bracket closure, and Vessiot structure equation for
   $(\alpha, \gamma)$**: the Medolaghi operators `medolaghiForm1D` and
   `medolaghiConn1D`, their realization as infinitesimal Lie derivatives along flows
   $f_t(x) = x + t \xi(x)$, Lie-operator closure under the $1$D vector-field Lie bracket
   `VectorField.lieBracket ℝ`, the prolongation-elimination identity producing the zero-order
   integrability obstruction, equivalence with
   $\partial_x(\alpha' / \alpha^2 - \gamma / \alpha) = 0$, integration on connected open sets to
   the Vessiot structure equation $\alpha' - \gamma \alpha = c \alpha^2$ and its dual vector form
   $\beta' + \gamma \beta = c$ for $\beta = -1 / \alpha$, diffeomorphism invariance of $c$, the
   first-order linearized Vessiot compatibility relation, and explicit translation ($c = 0$) and
   dilatation ($c = -1$) subgroup specializations.
3. **1D isometry / Killing specialization**: the $1$D Killing operator `killing1D` for a
   metric coefficient $\omega = \alpha^2$, the identity
   $\mathcal{L}(\xi)(\alpha^2) = 2 \alpha \mathcal{L}(\xi)\alpha$, and the metric Vessiot equation
   $\omega' - 2 \omega \gamma = (2 c) \omega^{3/2}$ ($c' = 2 c$) for $\alpha > 0$.
4. **1D projective pseudogroup and parameter-free Schwarzian Vessiot equation**: the real
   Schwarzian differential invariant `Dynamics.schwarzian` (from
   `PaperLib.Dynamics.Interval.Schwarzian`), its expression in terms of `preSchwarzianReal`
   ($\Psi = f''' / f' - \frac{3}{2}(f'' / f')^2 = \Phi' - \frac{1}{2}\Phi^2$,
   `schwarzian_eq_deriv_preSchwarzianReal_sub`), the smooth $1$D projective pseudogroup
   `projectivePseudogroup1D`, projective pullback `pullbackProj1D` and Medolaghi operator
   `medolaghiProj1D`, differential elimination for $(\gamma, \nu)$, and formal integrability over
   arbitrary $1$-jets $(\xi_0, \xi_1) \in \mathbb{R} \times \mathbb{R}$ forcing the constant-free
   Vessiot equation $\gamma' - \frac{1}{2}\gamma^2 - \nu = 0$.

## Main declarations

- `affinePseudogroup1D`, `affineHomeomorph1D`, `preSchwarzianReal`,
  `pullbackConn1D`, `pullbackForm1D`
- `preSchwarzianReal_comp`, `pullbackConn1D_comp`, `pullbackForm1D_comp`
- `medolaghiForm1D`, `medolaghiConn1D` (commuting with `VectorField.lieBracket ℝ`)
- `hasDerivAt_pullbackForm1D_flow`, `hasDerivAt_pullbackConn1D_flow`,
  `medolaghiForm1D_lieBracket1D_eq_zero_on`,
  `medolaghiConn1D_lieBracket1D_eq_zero_on`
- `medolaghi_prolongation_elimination`, `deriv_vessiotQuotient1D`,
  `obstruction_eq_zero_iff_deriv_quotient_eq_zero`, `mul_obstruction_eq_zero_iff`,
  `deriv_quotient_eq_zero_iff_vessiot_form_conn`,
  `vessiot_form_conn_iff_dual_vector`, `vessiot_form_conn_pullback_iff`,
  `medolaghi_linearized_vessiot_compatibility`
- `vessiot_translation_witness`, `translation_subgroup_iff`,
  `vessiot_dilatation_witness`, `vessiot_dilatation_dual_witness`,
  `pullbackForm1D_affine_inv_iff`, `dilatation_subgroup_Ioi_iff`
- `killing1D`, `killing1D_sq`, `vessiot_killing1D_of_sq`,
  `vessiot_killing1D_iff_sqrt`
- `schwarzian_eq_deriv_preSchwarzianReal_sub` (for `Dynamics.schwarzian`),
  `projectivePseudogroup1D`, `pullbackProj1D`, `medolaghiProj1D`,
  `medolaghi_proj_elimination`, `formal_integrability_proj_iff_vessiot`

## Source correspondence

Read against `main.tex` (`arXiv:2105.15126v1`):
- Section 1 (`main.tex:53-54`): infinitesimal Lie derivative origin and Lie-operator bracket
  closure under `VectorField.lieBracket ℝ` (`hasDerivAt_pullbackForm1D_flow`,
  `hasDerivAt_pullbackConn1D_flow`, `medolaghiForm1D_lieBracket1D_eq_zero_on`,
  `medolaghiConn1D_lieBracket1D_eq_zero_on`).
- Section 1 (`main.tex:58-62`): Vessiot structure equations and first-order linearized
  compatibility relation (`medolaghi_linearized_vessiot_residual`,
  `medolaghi_linearized_vessiot_compatibility`).
- Section 2, Example 2.1 (`main.tex:71-73`): $1$D affine pseudogroup $y_{xx} = 0$, linearized
  system $\xi_{xx} = 0$, pre-Schwarzian invariant $\Phi = y_{xx}/y_x$, and affine connection
  transformation law (`affinePseudogroup1D`, `affineHomeomorph1D`,
  `iteratedDeriv_two_eq_zero_iff_exists_affine`,
  `hasDerivAt_iteratedDeriv_two_flow`, `preSchwarzianReal`,
  `preSchwarzianReal_comp`, `pullbackConn1D`, `pullbackConn1D_comp`,
  `pullbackForm1D`).
- Section 2, Example 2.1 (`main.tex:73-77`): Medolaghi equations for $(\alpha, \gamma)$,
  prolongation-elimination identity, Vessiot equation $\alpha' - \gamma \alpha = c \alpha^2$,
  dual vector form $\beta' + \gamma \beta = c$, and translation/dilatation specializations
  (`medolaghiForm1D`, `medolaghiConn1D`,
  `medolaghi_prolongation_elimination`,
  `obstruction_eq_zero_iff_deriv_quotient_eq_zero`,
  `mul_obstruction_eq_zero_iff`,
  `deriv_quotient_eq_zero_iff_vessiot_form_conn`,
  `vessiot_form_conn_iff_dual_vector`, `translation_subgroup_iff`,
  `dilatation_subgroup_Ioi_iff`, `pullbackForm1D_affine_inv_iff`,
  `pullbackForm1D_fun_affine_inv_iff`).
- Section 2, Example 2.1 (`main.tex:78-80`): $1$D Killing equation and metric Vessiot equation
  with $c' = 2 c$ (`killing1D`, `killing1D_sq`,
  `vessiot_killing1D_of_sq`, `vessiot_killing1D_iff_sqrt`).
- Section 2, Example 2.1 (`main.tex:81`): $1$D projective group, Schwarzian invariant
  $\Psi = d_x \Phi - \frac{1}{2}\Phi^2$, and parameter-free Vessiot equation
  $\gamma' - \frac{1}{2}\gamma^2 - \nu = 0$ (`Dynamics.schwarzian`,
  `schwarzian_eq_deriv_preSchwarzianReal_sub`, `Dynamics.schwarzian_moebius`,
  `Dynamics.schwarzian_comp`, `projectivePseudogroup1D`, `pullbackProj1D`,
  `medolaghiProj1D`, `medolaghi_proj_elimination`,
  `formal_integrability_proj_iff_vessiot`, `vessiot_proj_pullback`).

## Formalization Notes

None.
-/

public section

open Filter Manifold Set Topology

namespace Papers.arxiv_2105_15126

/-! ### Private analytic helpers -/

private lemma contDiffAt_differentiableAt_iteratedDeriv (m : ℕ) {n : WithTop ℕ∞} {f : ℝ → ℝ}
    {x : ℝ} (h : ContDiffAt ℝ n f x) (hmn : (m : WithTop ℕ∞) < n) :
    DifferentiableAt ℝ (iteratedDeriv m f) x := by
  have huniv : UniqueDiffOn ℝ (insert x univ) := by
    rw [Set.insert_eq_of_mem (mem_univ x)]
    exact uniqueDiffOn_univ
  simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using
    h.differentiableWithinAt_iteratedDerivWithin hmn huniv

private lemma contDiffAt_differentiableAt_deriv {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (h : ContDiffAt ℝ n f x) (hn : (1 : WithTop ℕ∞) < n) :
    DifferentiableAt ℝ (deriv f) x := by
  simpa only [iteratedDeriv_one] using contDiffAt_differentiableAt_iteratedDeriv 1 h hn

private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma iteratedDeriv_three_eq_deriv_iteratedDeriv_two (f : ℝ → ℝ) :
    iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) :=
  iteratedDeriv_succ

private lemma openPartialHomeo_deriv_ne_zero {g : OpenPartialHomeomorph ℝ ℝ}
    (hg : ContDiffOn ℝ ⊤ g g.source) (hgs : ContDiffOn ℝ ⊤ g.symm g.target)
    {x : ℝ} (hx : x ∈ g.source) :
    deriv g x ≠ 0 := by
  have hy : g x ∈ g.target := g.map_source hx
  have hgd : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (g.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hgsd : DifferentiableAt ℝ g.symm (g x) :=
    (hgs.contDiffAt (g.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hev : (g.symm ∘ g) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (g.open_source.mem_nhds hx) fun z hz ↦ g.left_inv hz
  have hd : deriv (g.symm ∘ g) x = 1 := by rw [hev.deriv_eq, deriv_id]
  rw [deriv_comp x hgsd hgd] at hd
  exact right_ne_zero_of_mul_eq_one hd

private lemma gluing_contDiffOn_top {g : OpenPartialHomeomorph ℝ ℝ}
    (hglue : ∀ x ∈ g.source, ∃ h : OpenPartialHomeomorph ℝ ℝ,
      (ContDiffOn ℝ ⊤ h h.source ∧ ContDiffOn ℝ ⊤ h.symm h.target) ∧
      ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ g.source ∧ U ⊆ h.source ∧
      EqOn g h U ∧ EqOn g.symm h.symm (g '' U)) :
    ContDiffOn ℝ ⊤ g g.source ∧ ContDiffOn ℝ ⊤ g.symm g.target := by
  constructor
  · intro x hx
    obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
    exact ((hh.1.contDiffAt (h.open_source.mem_nhds (hU_h hxU))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh)).contDiffWithinAt
  · intro y hy
    obtain ⟨h, hh, U, hU_open, hxU, hU_sub, hU_h, hgh, hsymm⟩ :=
      hglue (g.symm y) (g.map_target hy)
    have hy_img : y ∈ g '' U := ⟨g.symm y, hxU, g.right_inv hy⟩
    have hopen_img : IsOpen (g '' U) := g.isOpen_image_of_subset_source hU_open hU_sub
    have hy_htgt : y ∈ h.target := by
      rw [← g.right_inv hy, hgh hxU]
      exact h.map_source (hU_h hxU)
    exact ((hh.2.contDiffAt (h.open_target.mem_nhds hy_htgt)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen_img.mem_nhds hy_img) hsymm)).contDiffWithinAt

/-! ### 1. 1D affine pseudogroup and pre-Schwarzian Christoffel object -/

/-- The one-dimensional affine pseudogroup on `ℝ`, consisting of smooth (analytic) local
diffeomorphisms whose second derivative vanishes identically on their source. -/
def affinePseudogroup1D : Pseudogroup ℝ where
  elems := {g : OpenPartialHomeomorph ℝ ℝ |
    ContDiffOn ℝ ⊤ g g.source ∧ ContDiffOn ℝ ⊤ g.symm g.target ∧
      ∀ x ∈ g.source, iteratedDeriv 2 g x = 0}
  refl_mem := by
    refine ⟨contDiffOn_id, contDiffOn_id, fun x _ ↦ ?_⟩
    rw [iteratedDeriv_two_eq_deriv_deriv]
    simp
  symm_mem := fun {g} ⟨hg, hgs, hg2⟩ ↦ by
    refine ⟨hgs, hg, fun y hy ↦ ?_⟩
    have hx : g.symm y ∈ g.source := g.map_target hy
    have hgd : ContDiffAt ℝ 2 g (g.symm y) :=
      (hg.contDiffAt (g.open_source.mem_nhds hx)).of_le le_top
    have hgsd : ContDiffAt ℝ 2 g.symm y :=
      (hgs.contDiffAt (g.open_target.mem_nhds hy)).of_le le_top
    have hev : (g ∘ g.symm) =ᶠ[𝓝 y] id :=
      Filter.eventuallyEq_of_mem (g.open_target.mem_nhds hy) fun z hz ↦ g.right_inv hz
    have hcomp2 : iteratedDeriv 2 (g ∘ g.symm) y = 0 := by
      rw [hev.iteratedDeriv_eq, iteratedDeriv_two_eq_deriv_deriv]
      simp
    rw [iteratedDeriv_comp_two hgd hgsd, hg2 (g.symm y) hx, zero_mul, zero_add] at hcomp2
    exact (mul_eq_zero.mp hcomp2).resolve_left (openPartialHomeo_deriv_ne_zero hg hgs hx)
  trans_mem := fun {g₁ g₂} ⟨h₁, h₁s, h₁2⟩ ⟨h₂, h₂s, h₂2⟩ ↦ by
    refine ⟨h₂.comp (h₁.mono fun _ hx ↦ hx.1) fun _ hx ↦ hx.2,
      h₁s.comp (h₂s.mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2, fun x hx ↦ ?_⟩
    have hd1 : ContDiffAt ℝ 2 g₁ x :=
      (h₁.contDiffAt (g₁.open_source.mem_nhds hx.1)).of_le le_top
    have hd2 : ContDiffAt ℝ 2 g₂ (g₁ x) :=
      (h₂.contDiffAt (g₂.open_source.mem_nhds hx.2)).of_le le_top
    change iteratedDeriv 2 (g₂ ∘ g₁) x = 0
    rw [iteratedDeriv_comp_two hd2 hd1, h₂2 (g₁ x) hx.2, h₁2 x hx.1]
    ring
  restr_mem := fun {g} ⟨hg, hgs, hg2⟩ U _ ↦
    ⟨hg.mono inter_subset_left, hgs.mono fun _ hy ↦ hy.1, fun x hx ↦ hg2 x hx.1⟩
  gluing_mem := fun g hglue ↦ by
    have hcd := gluing_contDiffOn_top fun x hx ↦ by
      obtain ⟨h, hh, U, hU⟩ := hglue x hx
      exact ⟨h, ⟨hh.1, hh.2.1⟩, U, hU⟩
    refine ⟨hcd.1, hcd.2, fun x hx ↦ ?_⟩
    obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
    rw [(Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh).iteratedDeriv_eq]
    exact hh.2.2 x (hU_h hxU)

/-- Definitional unfolding of the element set of `affinePseudogroup1D`. -/
theorem affinePseudogroup1D_elems_def :
    affinePseudogroup1D.elems =
      {g : OpenPartialHomeomorph ℝ ℝ |
        ContDiffOn ℝ ⊤ g g.source ∧ ContDiffOn ℝ ⊤ g.symm g.target ∧
          ∀ x ∈ g.source, iteratedDeriv 2 g x = 0} := by
  rfl

@[simp, grind =]
theorem mem_affinePseudogroup1D_iff {g : OpenPartialHomeomorph ℝ ℝ} :
    g ∈ affinePseudogroup1D.elems ↔
      ContDiffOn ℝ ⊤ g g.source ∧ ContDiffOn ℝ ⊤ g.symm g.target ∧
        ∀ x ∈ g.source, iteratedDeriv 2 g x = 0 := Iff.rfl

/-- Global invertible affine transformation `x ↦ a * x + b` (`a ≠ 0`) packaged as an
`OpenPartialHomeomorph ℝ ℝ`. -/
noncomputable def affineHomeomorph1D (a : ℝ) (ha : a ≠ 0) (b : ℝ) :
    OpenPartialHomeomorph ℝ ℝ :=
  ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).toOpenPartialHomeomorph

/-- Definitional unfolding of `affineHomeomorph1D`. -/
theorem affineHomeomorph1D_def (a : ℝ) (ha : a ≠ 0) (b : ℝ) :
    affineHomeomorph1D a ha b =
      ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).toOpenPartialHomeomorph := by
  rfl

@[simp, grind =]
theorem affineHomeomorph1D_apply (a : ℝ) (ha : a ≠ 0) (b x : ℝ) :
    affineHomeomorph1D a ha b x = a * x + b := by
  rfl

@[simp, grind =]
theorem affineHomeomorph1D_source (a : ℝ) (ha : a ≠ 0) (b : ℝ) :
    (affineHomeomorph1D a ha b).source = univ := by
  rfl

@[simp, grind =]
theorem affineHomeomorph1D_target (a : ℝ) (ha : a ≠ 0) (b : ℝ) :
    (affineHomeomorph1D a ha b).target = univ := by
  rfl

@[simp, grind =]
theorem affineHomeomorph1D_symm_apply (a : ℝ) (ha : a ≠ 0) (b y : ℝ) :
    (affineHomeomorph1D a ha b).symm y = a⁻¹ * (y - b) := by
  have hinj : (affineHomeomorph1D a ha b) ((affineHomeomorph1D a ha b).symm y) = y :=
    (affineHomeomorph1D a ha b).right_inv (mem_univ y)
  rw [affineHomeomorph1D_apply] at hinj
  exact mul_left_cancel₀ ha (by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]; linarith)

-- The second derivative of an affine function `x ↦ a * x + b` vanishes identically.
private lemma iteratedDeriv_two_affine (a b x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ a * y + b) x = 0 := by
  have hd : deriv (fun y : ℝ ↦ a * y + b) = fun _ ↦ a := by ext y; simp
  rw [iteratedDeriv_two_eq_deriv_deriv, hd, deriv_const]

/-- Every global invertible affine transformation `x ↦ a * x + b` (`a ≠ 0`) belongs to
`affinePseudogroup1D`. -/
theorem affineHomeomorph1D_mem_affinePseudogroup1D (a : ℝ) (ha : a ≠ 0) (b : ℝ) :
    affineHomeomorph1D a ha b ∈ affinePseudogroup1D.elems := by
  rw [mem_affinePseudogroup1D_iff]
  have hf_eq : (affineHomeomorph1D a ha b : ℝ → ℝ) = fun x ↦ a * x + b := rfl
  have hs_eq : ((affineHomeomorph1D a ha b).symm : ℝ → ℝ) = fun y ↦ a⁻¹ * (y - b) :=
    funext (affineHomeomorph1D_symm_apply a ha b)
  refine ⟨?_, ?_, fun x _ ↦ ?_⟩
  · rw [hf_eq]; exact ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  · rw [hs_eq]; exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn
  · rw [hf_eq, iteratedDeriv_two_affine]

/-- On an open preconnected subset `U ⊆ ℝ`, a `C²` function `ξ` satisfies `iteratedDeriv 2 ξ x = 0`
for all `x ∈ U` iff `ξ` is affine on `U`, integrating both `y_{xx} = 0` and `ξ_{xx} = 0`. -/
theorem iteratedDeriv_two_eq_zero_iff_exists_affine {U : Set ℝ} (hU : IsOpen U)
    (hUconn : IsPreconnected U) {ξ : ℝ → ℝ} (hξ : ContDiffOn ℝ 2 ξ U) :
    (∀ x ∈ U, iteratedDeriv 2 ξ x = 0) ↔ ∃ a b : ℝ, ∀ x ∈ U, ξ x = a * x + b := by
  constructor
  · intro hξ2
    have hdξ : DifferentiableOn ℝ (deriv ξ) U := fun x hx ↦
      (contDiffAt_differentiableAt_deriv (hξ.contDiffAt (hU.mem_nhds hx))
        (by norm_num)).differentiableWithinAt
    have hd2 : U.EqOn (deriv (deriv ξ)) 0 := fun x hx ↦ by
      rw [← iteratedDeriv_two_eq_deriv_deriv]; exact hξ2 x hx
    obtain ⟨a, ha⟩ := hU.exists_is_const_of_deriv_eq_zero hUconn hdξ hd2
    have hdiff : DifferentiableOn ℝ (fun x ↦ ξ x - a * x) U :=
      (hξ.differentiableOn (by norm_num)).sub (differentiableOn_id.const_mul a)
    have hderiv_sub : U.EqOn (deriv fun x ↦ ξ x - a * x) 0 := fun x hx ↦ by
      have hdx : DifferentiableAt ℝ ξ x :=
        (hξ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      have hd_sub : deriv (fun y ↦ ξ y - a * y) x = deriv ξ x - a * 1 :=
        (hdx.hasDerivAt.sub ((hasDerivAt_id' x).const_mul a)).deriv
      change deriv (fun y ↦ ξ y - a * y) x = 0
      rw [hd_sub, ha x hx, mul_one, sub_self]
    obtain ⟨b, hb⟩ := hU.exists_is_const_of_deriv_eq_zero hUconn hdiff hderiv_sub
    exact ⟨a, b, fun x hx ↦ by linarith [hb x hx]⟩
  · rintro ⟨a, b, hab⟩ x hx
    rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hab).iteratedDeriv_eq,
      iteratedDeriv_two_affine]

/-- Linearization of the 1D affine defining equation `y_{xx} = 0` along `f_t(x) = x + t * ξ(x)`
yields `ξ_{xx}`. -/
theorem hasDerivAt_iteratedDeriv_two_flow {ξ : ℝ → ℝ} {x : ℝ} (hξ : ContDiffAt ℝ 2 ξ x) :
    HasDerivAt (fun t : ℝ ↦ iteratedDeriv 2 (fun y ↦ y + t * ξ y) x)
      (iteratedDeriv 2 ξ x) 0 := by
  have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ξ y := hξ.eventually (by decide)
  have hfun : (fun t : ℝ ↦ iteratedDeriv 2 (fun y ↦ y + t * ξ y) x) =
      fun t : ℝ ↦ t * iteratedDeriv 2 ξ x := by
    ext t
    have hd1 : deriv (fun y ↦ y + t * ξ y) =ᶠ[𝓝 x] fun y ↦ 1 + t * deriv ξ y := by
      filter_upwards [hev_cd] with y hy
      exact ((hasDerivAt_id y).add ((hy.differentiableAt (by norm_num)).hasDerivAt.const_mul
        t)).deriv
    have hd2 := (((contDiffAt_differentiableAt_deriv hξ (by norm_num)).hasDerivAt.const_mul
      t).const_add 1).deriv
    rw [iteratedDeriv_two_eq_deriv_deriv, hd1.deriv_eq, hd2, ← iteratedDeriv_two_eq_deriv_deriv]
  rw [hfun]
  simpa using (hasDerivAt_id (0 : ℝ)).mul_const (iteratedDeriv 2 ξ x)

/-- The real one-dimensional **pre-Schwarzian derivative** `Φ(f)(x) = f''(x) / f'(x)`, the
generating second-order differential invariant of the 1D affine pseudogroup. -/
noncomputable def preSchwarzianReal (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 f x / deriv f x

/-- Definitional unfolding of `preSchwarzianReal`. -/
theorem preSchwarzianReal_def (f : ℝ → ℝ) (x : ℝ) :
    preSchwarzianReal f x = iteratedDeriv 2 f x / deriv f x := by
  rfl

@[simp]
theorem preSchwarzianReal_affine (a b x : ℝ) :
    preSchwarzianReal (fun y : ℝ ↦ a * y + b) x = 0 := by
  rw [preSchwarzianReal_def, iteratedDeriv_two_affine, zero_div]

/-- Invariance of the real pre-Schwarzian derivative under postcomposition with an invertible
affine map `y ↦ a * y + b` (`a ≠ 0`). -/
theorem preSchwarzianReal_const_mul_add {a : ℝ} (ha : a ≠ 0) (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    preSchwarzianReal (fun y ↦ a * f y + b) x = preSchwarzianReal f x := by
  have hd : deriv (fun y ↦ a * f y + b) = fun y ↦ a * deriv f y := by
    ext y; rw [deriv_add_const, deriv_const_mul_field']
  have hd2 : iteratedDeriv 2 (fun y ↦ a * f y + b) x = a * iteratedDeriv 2 f x := by
    rw [iteratedDeriv_two_eq_deriv_deriv, hd, deriv_const_mul_field',
      ← iteratedDeriv_two_eq_deriv_deriv]
  rw [preSchwarzianReal_def, preSchwarzianReal_def, hd2, hd]
  exact mul_div_mul_left _ _ ha

/-- Exact chain / transformation rule for the real pre-Schwarzian differential invariant:
`Φ(g ∘ f)(x) = Φ(g)(f(x)) * f'(x) + Φ(f)(x)` for `C²` maps with nonvanishing first derivatives. -/
theorem preSchwarzianReal_comp {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x))
    (hfx : deriv f x ≠ 0) (hgx : deriv g (f x) ≠ 0) :
    preSchwarzianReal (g ∘ f) x =
      preSchwarzianReal g (f x) * deriv f x + preSchwarzianReal f x := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g (f x) := hg.differentiableAt (by norm_num)
  rw [preSchwarzianReal_def, preSchwarzianReal_def, preSchwarzianReal_def,
    iteratedDeriv_comp_two hg hf, deriv_comp x hgd hfd]
  field_simp

/-- Contravariant pullback action of a local transformation `f : ℝ → ℝ` on a 1D affine connection
(Christoffel) coefficient `γ : ℝ → ℝ`: `(f^* γ)(x) = γ(f(x)) * f'(x) + f''(x) / f'(x)`. -/
noncomputable def pullbackConn1D (f γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  γ (f x) * deriv f x + deriv (deriv f) x / deriv f x

/-- Definitional unfolding of `pullbackConn1D`. -/
theorem pullbackConn1D_def (f γ : ℝ → ℝ) (x : ℝ) :
    pullbackConn1D f γ x = γ (f x) * deriv f x + deriv (deriv f) x / deriv f x := by
  rfl

/-- Expression of `pullbackConn1D` in terms of `preSchwarzianReal`. -/
theorem pullbackConn1D_eq_add_preSchwarzianReal (f γ : ℝ → ℝ) (x : ℝ) :
    pullbackConn1D f γ x = γ (f x) * deriv f x + preSchwarzianReal f x := by
  rw [pullbackConn1D_def, preSchwarzianReal_def, iteratedDeriv_two_eq_deriv_deriv]

@[simp, grind =]
theorem pullbackConn1D_id (γ : ℝ → ℝ) (x : ℝ) :
    pullbackConn1D id γ x = γ x := by
  simp [pullbackConn1D]

/-- Contravariant functoriality of `pullbackConn1D` under composition of `C²` maps with
nonvanishing first derivatives. -/
theorem pullbackConn1D_comp {f g : ℝ → ℝ} (γ : ℝ → ℝ) {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x))
    (hfx : deriv f x ≠ 0) (hgx : deriv g (f x) ≠ 0) :
    pullbackConn1D f (pullbackConn1D g γ) x = pullbackConn1D (g ∘ f) γ x := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g (f x) := hg.differentiableAt (by norm_num)
  simp only [pullbackConn1D_eq_add_preSchwarzianReal]
  rw [preSchwarzianReal_comp hf hg hfx hgx, Function.comp_apply, deriv_comp x hgd hfd]
  ring

/-- Contravariant pullback of a 1D differential `1`-form coefficient `α : ℝ → ℝ` along `f`:
`(f^* α)(x) = α(f(x)) * f'(x)`. -/
noncomputable def pullbackForm1D (f α : ℝ → ℝ) (x : ℝ) : ℝ :=
  α (f x) * deriv f x

/-- Definitional unfolding of `pullbackForm1D`. -/
theorem pullbackForm1D_def (f α : ℝ → ℝ) (x : ℝ) :
    pullbackForm1D f α x = α (f x) * deriv f x := by
  rfl

@[simp, grind =]
theorem pullbackForm1D_id (α : ℝ → ℝ) (x : ℝ) :
    pullbackForm1D id α x = α x := by
  simp [pullbackForm1D]

/-- Contravariant functoriality of `pullbackForm1D` under composition of differentiable
maps. -/
theorem pullbackForm1D_comp {f g : ℝ → ℝ} (α : ℝ → ℝ) {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pullbackForm1D f (pullbackForm1D g α) x = pullbackForm1D (g ∘ f) α x := by
  simp only [pullbackForm1D_def, Function.comp_apply, deriv_comp x hg hf]
  ring

/-! ### 2. Medolaghi operators, Lie bracket closure, and Vessiot structure equation -/

/-- The 1D Medolaghi (formal Lie derivative) operator on a `1`-form coefficient `α` along a vector
field `ξ`: `(𝓛(ξ) α)(x) = α(x) * ξ'(x) + ξ(x) * α'(x)`. -/
noncomputable def medolaghiForm1D (α ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  α x * deriv ξ x + ξ x * deriv α x

/-- Definitional unfolding of `medolaghiForm1D`. -/
theorem medolaghiForm1D_def (α ξ : ℝ → ℝ) (x : ℝ) :
    medolaghiForm1D α ξ x = α x * deriv ξ x + ξ x * deriv α x := by
  rfl

@[simp, grind =]
theorem medolaghiForm1D_zero_right (α : ℝ → ℝ) (x : ℝ) :
    medolaghiForm1D α 0 x = 0 := by
  simp [medolaghiForm1D]

/-- Product-derivative representation `medolaghiForm1D α ξ x = deriv (fun y ↦ α y * ξ y) x` for
differentiable `α` and `ξ`. -/
theorem medolaghiForm1D_eq_deriv_mul {α ξ : ℝ → ℝ} {x : ℝ}
    (hα : DifferentiableAt ℝ α x) (hξ : DifferentiableAt ℝ ξ x) :
    medolaghiForm1D α ξ x = deriv (fun y ↦ α y * ξ y) x := by
  have hd : deriv (fun y ↦ α y * ξ y) x = deriv α x * ξ x + α x * deriv ξ x :=
    (hα.hasDerivAt.mul hξ.hasDerivAt).deriv
  rw [hd, medolaghiForm1D_def]
  ring

/-- The 1D Medolaghi (formal Lie derivative) operator on an affine connection coefficient `γ`
along a vector field `ξ`: `(𝓛(ξ) γ)(x) = ξ''(x) + γ(x) * ξ'(x) + ξ(x) * γ'(x)`. -/
noncomputable def medolaghiConn1D (γ ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 ξ x + γ x * deriv ξ x + ξ x * deriv γ x

/-- Definitional unfolding of `medolaghiConn1D`. -/
theorem medolaghiConn1D_def (γ ξ : ℝ → ℝ) (x : ℝ) :
    medolaghiConn1D γ ξ x = iteratedDeriv 2 ξ x + γ x * deriv ξ x + ξ x * deriv γ x := by
  rfl

@[simp, grind =]
theorem medolaghiConn1D_zero_right (γ : ℝ → ℝ) (x : ℝ) :
    medolaghiConn1D γ 0 x = 0 := by
  simp [medolaghiConn1D]

/-- `medolaghiForm1D` arises as the infinitesimal Lie derivative
`d/dt|_{t=0} (f_t^* α)(x)` along the variation `f_t(x) = x + t * ξ(x)`. -/
theorem hasDerivAt_pullbackForm1D_flow {α ξ : ℝ → ℝ} {x : ℝ}
    (hα : DifferentiableAt ℝ α x) (hξ : DifferentiableAt ℝ ξ x) :
    HasDerivAt (fun t : ℝ ↦ pullbackForm1D (fun y ↦ y + t * ξ y) α x)
      (medolaghiForm1D α ξ x) 0 := by
  have hfun : (fun t : ℝ ↦ pullbackForm1D (fun y ↦ y + t * ξ y) α x) =
      fun t : ℝ ↦ α (x + t * ξ x) * (1 + t * deriv ξ x) := by
    ext t
    have hd : deriv (fun y ↦ y + t * ξ y) x = 1 + t * deriv ξ x :=
      ((hasDerivAt_id' x).add (hξ.hasDerivAt.const_mul t)).deriv
    rw [pullbackForm1D_def, hd]
  rw [hfun]
  have hin : HasDerivAt (fun t : ℝ ↦ x + t * ξ x) (ξ x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ x)).const_add x
  have hα' : HasDerivAt α (deriv α x) (x + 0 * ξ x) := by simpa using hα.hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ α (x + t * ξ x)) (deriv α x * ξ x) 0 := hα'.comp 0 hin
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t * deriv ξ x) (deriv ξ x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv ξ x)).const_add 1
  convert h1.mul h2 using 1
  simp only [medolaghiForm1D_def, zero_mul, add_zero]
  ring

/-- Derivative form of `hasDerivAt_pullbackForm1D_flow` at `t = 0`. -/
theorem deriv_pullbackForm1D_flow {α ξ : ℝ → ℝ} {x : ℝ}
    (hα : DifferentiableAt ℝ α x) (hξ : DifferentiableAt ℝ ξ x) :
    deriv (fun t : ℝ ↦ pullbackForm1D (fun y ↦ y + t * ξ y) α x) 0 = medolaghiForm1D α ξ x :=
  (hasDerivAt_pullbackForm1D_flow hα hξ).deriv

/-- `medolaghiConn1D` arises as the infinitesimal Lie derivative
`d/dt|_{t=0} (f_t^* γ)(x)` along the variation `f_t(x) = x + t * ξ(x)`. -/
theorem hasDerivAt_pullbackConn1D_flow {γ ξ : ℝ → ℝ} {x : ℝ}
    (hγ : DifferentiableAt ℝ γ x) (hξ : ContDiffAt ℝ 2 ξ x) :
    HasDerivAt (fun t : ℝ ↦ pullbackConn1D (fun y ↦ y + t * ξ y) γ x)
      (medolaghiConn1D γ ξ x) 0 := by
  have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ξ y := hξ.eventually (by decide)
  have hξ1 : DifferentiableAt ℝ ξ x := hξ.differentiableAt (by norm_num)
  have hξ2 : DifferentiableAt ℝ (deriv ξ) x := contDiffAt_differentiableAt_deriv hξ (by norm_num)
  have hfun : (fun t : ℝ ↦ pullbackConn1D (fun y ↦ y + t * ξ y) γ x) =
      fun t : ℝ ↦ pullbackForm1D (fun y ↦ y + t * ξ y) γ x +
        (t * iteratedDeriv 2 ξ x) / (1 + t * deriv ξ x) := by
    ext t
    have hd1 : deriv (fun y ↦ y + t * ξ y) =ᶠ[𝓝 x] fun y ↦ 1 + t * deriv ξ y := by
      filter_upwards [hev_cd] with y hy
      exact ((hasDerivAt_id y).add ((hy.differentiableAt (by norm_num)).hasDerivAt.const_mul
        t)).deriv
    rw [pullbackConn1D_def, pullbackForm1D_def, hd1.deriv_eq,
      ((hξ2.hasDerivAt.const_mul t).const_add 1).deriv,
      ← iteratedDeriv_two_eq_deriv_deriv, hd1.eq_of_nhds]
  rw [hfun]
  have hpart1 := hasDerivAt_pullbackForm1D_flow hγ hξ1
  have hnum : HasDerivAt (fun t : ℝ ↦ t * iteratedDeriv 2 ξ x) (iteratedDeriv 2 ξ x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (iteratedDeriv 2 ξ x)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t * deriv ξ x) (deriv ξ x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv ξ x)).const_add 1
  have hpart2 : HasDerivAt (fun t : ℝ ↦ (t * iteratedDeriv 2 ξ x) / (1 + t * deriv ξ x))
      (iteratedDeriv 2 ξ x) 0 := by
    convert hnum.div hden (by norm_num) using 1
    ring
  convert hpart1.add hpart2 using 1
  rw [medolaghiForm1D_def, medolaghiConn1D_def]
  ring

/-- Derivative form of `hasDerivAt_pullbackConn1D_flow` at `t = 0`. -/
theorem deriv_pullbackConn1D_flow {γ ξ : ℝ → ℝ} {x : ℝ}
    (hγ : DifferentiableAt ℝ γ x) (hξ : ContDiffAt ℝ 2 ξ x) :
    deriv (fun t : ℝ ↦ pullbackConn1D (fun y ↦ y + t * ξ y) γ x) 0 = medolaghiConn1D γ ξ x :=
  (hasDerivAt_pullbackConn1D_flow hγ hξ).deriv

private lemma vectorField_lieBracket_real_apply (ξ η : ℝ → ℝ) (x : ℝ) :
    VectorField.lieBracket ℝ ξ η x = ξ x * deriv η x - η x * deriv ξ x := by
  simp only [VectorField.lieBracket_eq, fderiv_eq_smul_deriv, smul_eq_mul]

private lemma deriv_lieBracket1D {ξ η : ℝ → ℝ} {x : ℝ}
    (hξ : ContDiffAt ℝ 2 ξ x) (hη : ContDiffAt ℝ 2 η x) :
    deriv (VectorField.lieBracket ℝ ξ η) x =
      ξ x * iteratedDeriv 2 η x - η x * iteratedDeriv 2 ξ x := by
  have hξ1 := (hξ.differentiableAt (by norm_num)).hasDerivAt
  have hη1 := (hη.differentiableAt (by norm_num)).hasDerivAt
  have hξ2 := (contDiffAt_differentiableAt_deriv hξ (by norm_num)).hasDerivAt
  have hη2 := (contDiffAt_differentiableAt_deriv hη (by norm_num)).hasDerivAt
  have hlb : VectorField.lieBracket ℝ ξ η = fun y ↦ ξ y * deriv η y - η y * deriv ξ y :=
    funext (vectorField_lieBracket_real_apply ξ η)
  have hd : deriv (fun y ↦ ξ y * deriv η y - η y * deriv ξ y) x =
      (deriv ξ x * deriv η x + ξ x * deriv (deriv η) x) -
        (deriv η x * deriv ξ x + η x * deriv (deriv ξ) x) :=
    ((hξ1.mul hη2).sub (hη1.mul hξ2)).deriv
  rw [hlb, hd, ← iteratedDeriv_two_eq_deriv_deriv, ← iteratedDeriv_two_eq_deriv_deriv]
  ring

private lemma iteratedDeriv_two_lieBracket1D {ξ η : ℝ → ℝ} {x : ℝ}
    (hξ : ContDiffAt ℝ 3 ξ x) (hη : ContDiffAt ℝ 3 η x) :
    iteratedDeriv 2 (VectorField.lieBracket ℝ ξ η) x =
      deriv ξ x * iteratedDeriv 2 η x + ξ x * iteratedDeriv 3 η x -
        deriv η x * iteratedDeriv 2 ξ x - η x * iteratedDeriv 3 ξ x := by
  have hev : deriv (VectorField.lieBracket ℝ ξ η) =ᶠ[𝓝 x]
      fun y ↦ ξ y * iteratedDeriv 2 η y - η y * iteratedDeriv 2 ξ y := by
    filter_upwards [(hξ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by decide),
      (hη.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by decide)] with y hξy hηy
    exact deriv_lieBracket1D hξy hηy
  have hξ1 := (hξ.differentiableAt (by norm_num)).hasDerivAt
  have hη1 := (hη.differentiableAt (by norm_num)).hasDerivAt
  have hξ3 := (contDiffAt_differentiableAt_iteratedDeriv 2 hξ (by norm_num)).hasDerivAt
  have hη3 := (contDiffAt_differentiableAt_iteratedDeriv 2 hη (by norm_num)).hasDerivAt
  have hd : deriv (fun y ↦ ξ y * iteratedDeriv 2 η y - η y * iteratedDeriv 2 ξ y) x = _ :=
    ((hξ1.mul hη3).sub (hη1.mul hξ3)).deriv
  rw [iteratedDeriv_two_eq_deriv_deriv, hev.deriv_eq, hd,
    ← iteratedDeriv_three_eq_deriv_iteratedDeriv_two,
    ← iteratedDeriv_three_eq_deriv_iteratedDeriv_two]
  ring

private lemma deriv_medolaghiForm1D {α ξ : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hξ : ContDiffAt ℝ 2 ξ x) :
    deriv (medolaghiForm1D α ξ) x =
      α x * iteratedDeriv 2 ξ x + 2 * deriv α x * deriv ξ x + ξ x * iteratedDeriv 2 α x := by
  have hα1 := (hα.differentiableAt (by norm_num)).hasDerivAt
  have hξ1 := (hξ.differentiableAt (by norm_num)).hasDerivAt
  have hα2 := (contDiffAt_differentiableAt_deriv hα (by norm_num)).hasDerivAt
  have hξ2 := (contDiffAt_differentiableAt_deriv hξ (by norm_num)).hasDerivAt
  have hd : deriv (medolaghiForm1D α ξ) x = _ := ((hα1.mul hξ2).add (hξ1.mul hα2)).deriv
  rw [hd, ← iteratedDeriv_two_eq_deriv_deriv, ← iteratedDeriv_two_eq_deriv_deriv]
  ring

private lemma deriv_medolaghiConn1D {γ ξ : ℝ → ℝ} {x : ℝ}
    (hγ : ContDiffAt ℝ 2 γ x) (hξ : ContDiffAt ℝ 3 ξ x) :
    deriv (medolaghiConn1D γ ξ) x =
      iteratedDeriv 3 ξ x + γ x * iteratedDeriv 2 ξ x + 2 * deriv γ x * deriv ξ x +
        ξ x * iteratedDeriv 2 γ x := by
  have hγ1 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hξ1 := (hξ.differentiableAt (by norm_num)).hasDerivAt
  have hγ2 := (contDiffAt_differentiableAt_deriv hγ (by norm_num)).hasDerivAt
  have hξ2 := (contDiffAt_differentiableAt_deriv hξ (by norm_num)).hasDerivAt
  have hξ3 := (contDiffAt_differentiableAt_iteratedDeriv 2 hξ (by norm_num)).hasDerivAt
  have hd : deriv (medolaghiConn1D γ ξ) x = _ := ((hξ3.add (hγ1.mul hξ2)).add (hξ1.mul hγ2)).deriv
  rw [hd, ← iteratedDeriv_three_eq_deriv_iteratedDeriv_two,
    ← iteratedDeriv_two_eq_deriv_deriv, ← iteratedDeriv_two_eq_deriv_deriv]
  ring

/-- Exact Lie-operator commutator identity for `medolaghiForm1D`:
`𝓛([ξ, η]) α = 𝓛(ξ)(𝓛(η) α) - 𝓛(η)(𝓛(ξ) α)`. -/
theorem medolaghiForm1D_lieBracket1D {α ξ η : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hξ : ContDiffAt ℝ 2 ξ x) (hη : ContDiffAt ℝ 2 η x) :
    medolaghiForm1D α (VectorField.lieBracket ℝ ξ η) x =
      ξ x * deriv (medolaghiForm1D α η) x - η x * deriv (medolaghiForm1D α ξ) x +
        deriv ξ x * medolaghiForm1D α η x - deriv η x * medolaghiForm1D α ξ x := by
  rw [medolaghiForm1D_def, deriv_lieBracket1D hξ hη, vectorField_lieBracket_real_apply,
    deriv_medolaghiForm1D hα hη, deriv_medolaghiForm1D hα hξ,
    medolaghiForm1D_def, medolaghiForm1D_def]
  ring

/-- Lie-operator bracket closure for `medolaghiForm1D` on an open set `U ⊆ ℝ`:
if `𝓛(ξ) α = 0` and `𝓛(η) α = 0` on `U`, then `𝓛([ξ, η]) α = 0` on `U`. -/
theorem medolaghiForm1D_lieBracket1D_eq_zero_on {U : Set ℝ} (hU : IsOpen U) {α ξ η : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α U) (hξ : ContDiffOn ℝ 2 ξ U) (hη : ContDiffOn ℝ 2 η U)
    (hξ0 : EqOn (medolaghiForm1D α ξ) 0 U) (hη0 : EqOn (medolaghiForm1D α η) 0 U) :
    EqOn (medolaghiForm1D α (VectorField.lieBracket ℝ ξ η)) 0 U := by
  intro x hx
  have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hx
  change medolaghiForm1D α (VectorField.lieBracket ℝ ξ η) x = 0
  rw [medolaghiForm1D_lieBracket1D (hα.contDiffAt hU_nhds) (hξ.contDiffAt hU_nhds)
    (hη.contDiffAt hU_nhds)]
  have hdξ : deriv (medolaghiForm1D α ξ) x = 0 := by
    rw [(Filter.eventuallyEq_of_mem hU_nhds hξ0).deriv_eq]; simp
  have hdη : deriv (medolaghiForm1D α η) x = 0 := by
    rw [(Filter.eventuallyEq_of_mem hU_nhds hη0).deriv_eq]; simp
  have hvξ : medolaghiForm1D α ξ x = 0 := hξ0 hx
  have hvη : medolaghiForm1D α η x = 0 := hη0 hx
  rw [hdξ, hdη, hvξ, hvη]
  ring

/-- Exact Lie-operator commutator identity for `medolaghiConn1D`:
`𝓛([ξ, η]) γ = 𝓛(ξ)(𝓛(η) γ) - 𝓛(η)(𝓛(ξ) γ)`. -/
theorem medolaghiConn1D_lieBracket1D {γ ξ η : ℝ → ℝ} {x : ℝ}
    (hγ : ContDiffAt ℝ 2 γ x) (hξ : ContDiffAt ℝ 3 ξ x) (hη : ContDiffAt ℝ 3 η x) :
    medolaghiConn1D γ (VectorField.lieBracket ℝ ξ η) x =
      ξ x * deriv (medolaghiConn1D γ η) x - η x * deriv (medolaghiConn1D γ ξ) x +
        deriv ξ x * medolaghiConn1D γ η x - deriv η x * medolaghiConn1D γ ξ x := by
  rw [medolaghiConn1D_def, iteratedDeriv_two_lieBracket1D hξ hη,
    deriv_lieBracket1D (hξ.of_le (by norm_num)) (hη.of_le (by norm_num)),
    vectorField_lieBracket_real_apply,
    deriv_medolaghiConn1D hγ hη, deriv_medolaghiConn1D hγ hξ,
    medolaghiConn1D_def, medolaghiConn1D_def]
  ring

/-- Lie-operator bracket closure for `medolaghiConn1D` on an open set `U ⊆ ℝ`:
if `𝓛(ξ) γ = 0` and `𝓛(η) γ = 0` on `U`, then `𝓛([ξ, η]) γ = 0` on `U`. -/
theorem medolaghiConn1D_lieBracket1D_eq_zero_on {U : Set ℝ} (hU : IsOpen U) {γ ξ η : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 2 γ U) (hξ : ContDiffOn ℝ 3 ξ U) (hη : ContDiffOn ℝ 3 η U)
    (hξ0 : EqOn (medolaghiConn1D γ ξ) 0 U) (hη0 : EqOn (medolaghiConn1D γ η) 0 U) :
    EqOn (medolaghiConn1D γ (VectorField.lieBracket ℝ ξ η)) 0 U := by
  intro x hx
  have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hx
  change medolaghiConn1D γ (VectorField.lieBracket ℝ ξ η) x = 0
  rw [medolaghiConn1D_lieBracket1D (hγ.contDiffAt hU_nhds) (hξ.contDiffAt hU_nhds)
    (hη.contDiffAt hU_nhds)]
  have hdξ : deriv (medolaghiConn1D γ ξ) x = 0 := by
    rw [(Filter.eventuallyEq_of_mem hU_nhds hξ0).deriv_eq]; simp
  have hdη : deriv (medolaghiConn1D γ η) x = 0 := by
    rw [(Filter.eventuallyEq_of_mem hU_nhds hη0).deriv_eq]; simp
  have hvξ : medolaghiConn1D γ ξ x = 0 := hξ0 hx
  have hvη : medolaghiConn1D γ η x = 0 := hη0 hx
  rw [hdξ, hdη, hvξ, hvη]
  ring

/-- Exact prolongation-elimination identity eliminating `ξ''(x)` and `ξ'(x)` between the prolonged
first-order Medolaghi operator `deriv (medolaghiForm1D α ξ)` and the second-order Medolaghi
operator `medolaghiConn1D γ ξ`. -/
theorem medolaghi_prolongation_elimination {α γ ξ : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hξ : ContDiffAt ℝ 2 ξ x) :
    α x * deriv (medolaghiForm1D α ξ) x - α x ^ 2 * medolaghiConn1D γ ξ x +
        (α x * γ x - 2 * deriv α x) * medolaghiForm1D α ξ x =
      ξ x * (α x * iteratedDeriv 2 α x - 2 * deriv α x ^ 2 +
        α x * γ x * deriv α x - α x ^ 2 * deriv γ x) := by
  rw [deriv_medolaghiForm1D hα hξ, medolaghiConn1D_def, medolaghiForm1D_def]
  ring

/-- Zero-order integrability consequence: if `medolaghiForm1D α ξ` vanishes near `x` and
`medolaghiConn1D γ ξ x = 0`, then `ξ(x)` annihilates the second-order Vessiot obstruction of
`(α, γ)` at `x`. -/
theorem zero_order_obstruction_of_medolaghi_eq_zero {α γ ξ : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hξ : ContDiffAt ℝ 2 ξ x)
    (hform : medolaghiForm1D α ξ =ᶠ[𝓝 x] 0) (hconn : medolaghiConn1D γ ξ x = 0) :
    ξ x * (α x * iteratedDeriv 2 α x - 2 * deriv α x ^ 2 +
      α x * γ x * deriv α x - α x ^ 2 * deriv γ x) = 0 := by
  rw [← medolaghi_prolongation_elimination hα hξ]
  have hd : deriv (medolaghiForm1D α ξ) x = 0 := by rw [hform.deriv_eq]; simp
  have hv : medolaghiForm1D α ξ x = 0 := hform.eq_of_nhds
  rw [hd, hv, hconn]
  ring

/-- Derivative of the rational Vessiot invariant `y ↦ α'(y) / α(y)^2 - γ(y) / α(y)` at a point
where `α` is `C²`, `γ` is `C¹`, and `α(x) ≠ 0`. -/
theorem deriv_vessiotQuotient1D {α γ : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hγ : ContDiffAt ℝ 1 γ x) (hα0 : α x ≠ 0) :
    deriv (fun y ↦ deriv α y / α y ^ 2 - γ y / α y) x =
      (α x * iteratedDeriv 2 α x - 2 * deriv α x ^ 2 +
        α x * γ x * deriv α x - α x ^ 2 * deriv γ x) / α x ^ 3 := by
  have hα1 := (hα.differentiableAt (by norm_num)).hasDerivAt
  have hα2 := (contDiffAt_differentiableAt_deriv hα (by norm_num)).hasDerivAt
  have hγ1 := (hγ.differentiableAt one_ne_zero).hasDerivAt
  have hq : deriv (fun y ↦ deriv α y / α y ^ 2 - γ y / α y) x = _ :=
    ((hα2.div (hα1.pow 2) (pow_ne_zero 2 hα0)).sub (hγ1.div hα1 hα0)).deriv
  rw [hq, Pi.pow_apply, ← iteratedDeriv_two_eq_deriv_deriv]
  field_simp
  ring

/-- Equivalence between vanishing of the polynomial prolongation obstruction and vanishing of
`deriv (fun y ↦ deriv α y / α y ^ 2 - γ y / α y) x` when `α(x) ≠ 0`. -/
theorem obstruction_eq_zero_iff_deriv_quotient_eq_zero {α γ : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hγ : ContDiffAt ℝ 1 γ x) (hα0 : α x ≠ 0) :
    α x * iteratedDeriv 2 α x - 2 * deriv α x ^ 2 +
        α x * γ x * deriv α x - α x ^ 2 * deriv γ x = 0 ↔
      deriv (fun y ↦ deriv α y / α y ^ 2 - γ y / α y) x = 0 := by
  rw [deriv_vessiotQuotient1D hα hγ hα0, div_eq_zero_iff]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right (pow_ne_zero 3 hα0)⟩

/-- Zero-order Medolaghi obstruction equivalence multiplied by `ξ(x)` when `α(x) ≠ 0`. -/
theorem mul_obstruction_eq_zero_iff {α γ : ℝ → ℝ} (ξ : ℝ → ℝ) {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hγ : ContDiffAt ℝ 1 γ x) (hα0 : α x ≠ 0) :
    ξ x * (α x * iteratedDeriv 2 α x - 2 * deriv α x ^ 2 +
        α x * γ x * deriv α x - α x ^ 2 * deriv γ x) = 0 ↔
      ξ x * deriv (fun y ↦ deriv α y / α y ^ 2 - γ y / α y) x = 0 := by
  simp only [mul_eq_zero, obstruction_eq_zero_iff_deriv_quotient_eq_zero hα hγ hα0]

/-- Vessiot structure equation characterization on a connected open set `U ⊆ ℝ`: where `α` is `C²`,
`γ` is `C¹`, and `α` is nowhere zero on `U`, `deriv (fun y ↦ α' y / α y ^ 2 - γ y / α y) x = 0`
holds throughout `U` iff `∃ c : ℝ, ∀ x ∈ U, α'(x) - γ(x) * α(x) = c * α(x)^2`. -/
theorem deriv_quotient_eq_zero_iff_vessiot_form_conn {U : Set ℝ} (hU : IsOpen U)
    (hUconn : IsConnected U) {α γ : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α U) (hγ : ContDiffOn ℝ 1 γ U) (hα0 : ∀ x ∈ U, α x ≠ 0) :
    (∀ x ∈ U, deriv (fun y ↦ deriv α y / α y ^ 2 - γ y / α y) x = 0) ↔
      ∃ c : ℝ, ∀ x ∈ U, deriv α x - γ x * α x = c * α x ^ 2 := by
  constructor
  · intro hderiv
    have hdiff : DifferentiableOn ℝ (fun y ↦ deriv α y / α y ^ 2 - γ y / α y) U := by
      intro x hx
      have hαx := hα.contDiffAt (hU.mem_nhds hx)
      have hγx := hγ.contDiffAt (hU.mem_nhds hx)
      have hα1 : DifferentiableAt ℝ α x := hαx.differentiableAt (by norm_num)
      have hα2 : DifferentiableAt ℝ (deriv α) x :=
        contDiffAt_differentiableAt_deriv hαx (by norm_num)
      have hγ1 : DifferentiableAt ℝ γ x := hγx.differentiableAt one_ne_zero
      exact ((hα2.div (hα1.pow 2) (pow_ne_zero 2 (hα0 x hx))).sub
        (hγ1.div hα1 (hα0 x hx))).differentiableWithinAt
    obtain ⟨c, hc⟩ :=
      hU.exists_is_const_of_deriv_eq_zero hUconn.isPreconnected hdiff fun x hx ↦ hderiv x hx
    refine ⟨c, fun x hx ↦ ?_⟩
    have hcx := hc x hx
    have hx0 := hα0 x hx
    field_simp at hcx
    linarith
  · rintro ⟨c, hc⟩ x hx
    have hev : (fun y ↦ deriv α y / α y ^ 2 - γ y / α y) =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hy0 := hα0 y hy
      have hcy := hc y hy
      field_simp
      linarith
    rw [hev.deriv_eq, deriv_const]

/-- Equivalence between `α'(x) - γ(x) * α(x) = c * α(x)^2` and the dual vector-field Vessiot
equation `β'(x) + γ(x) * β(x) = c` for `β(x) = -1 / α(x)` on an open set `U`. -/
theorem vessiot_form_conn_iff_dual_vector {U : Set ℝ} (hU : IsOpen U) {α γ : ℝ → ℝ}
    (hα : DifferentiableOn ℝ α U) (hα0 : ∀ x ∈ U, α x ≠ 0) (c : ℝ) :
    (∀ x ∈ U, deriv α x - γ x * α x = c * α x ^ 2) ↔
      ∀ x ∈ U, deriv (fun y ↦ -1 / α y) x + γ x * (-1 / α x) = c := by
  have hpt : ∀ x ∈ U, deriv (fun y ↦ -1 / α y) x + γ x * (-1 / α x) =
      (deriv α x - γ x * α x) / α x ^ 2 := by
    intro x hx
    have hαx : DifferentiableAt ℝ α x := hα.differentiableAt (hU.mem_nhds hx)
    have hx0 : α x ≠ 0 := hα0 x hx
    have hd : deriv (fun y ↦ -1 / α y) x = _ :=
      ((hasDerivAt_const x (-1 : ℝ)).div hαx.hasDerivAt hx0).deriv
    rw [hd]
    field_simp
    ring
  constructor
  · intro h x hx
    rw [hpt x hx, h x hx]
    have hx0 := hα0 x hx
    field_simp
  · intro h x hx
    have h1 := (hpt x hx).symm.trans (h x hx)
    have hx0 := hα0 x hx
    field_simp at h1
    linarith

/-- Diffeomorphism invariance of the Vessiot structure constant `c` under joint contravariant
pullback `(pullbackForm1D f α, pullbackConn1D f γ)` by any `C²` map `f` with `f'(x) ≠ 0`. -/
theorem vessiot_form_conn_pullback_iff {f α γ : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hα : DifferentiableAt ℝ α (f x)) (hfx : deriv f x ≠ 0) (c : ℝ) :
    deriv (pullbackForm1D f α) x - pullbackConn1D f γ x * pullbackForm1D f α x =
        c * pullbackForm1D f α x ^ 2 ↔
      deriv α (f x) - γ (f x) * α (f x) = c * α (f x) ^ 2 := by
  have hf1 := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hf2 := (contDiffAt_differentiableAt_deriv hf (by norm_num)).hasDerivAt
  have hd_pull : deriv (pullbackForm1D f α) x =
      deriv α (f x) * deriv f x ^ 2 + α (f x) * deriv (deriv f) x := by
    have hd : deriv (pullbackForm1D f α) x = _ := ((hα.hasDerivAt.comp x hf1).mul hf2).deriv
    rw [hd]; simp only [Function.comp_apply]; ring
  have hrel : deriv (pullbackForm1D f α) x - pullbackConn1D f γ x * pullbackForm1D f α x -
      c * pullbackForm1D f α x ^ 2 =
      (deriv α (f x) - γ (f x) * α (f x) - c * α (f x) ^ 2) * deriv f x ^ 2 := by
    rw [hd_pull, pullbackConn1D_def, pullbackForm1D_def]
    field_simp
    ring
  rw [← sub_eq_zero, hrel, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
    or_iff_left hfx, sub_eq_zero]

/-- Universal residual identity for the first-order linearized Vessiot compatibility operator on
`Ω = (medolaghiForm1D α ξ, medolaghiConn1D γ ξ)` relative to `α' - γ α - c α²`. -/
theorem medolaghi_linearized_vessiot_residual {α γ ξ : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hγ : DifferentiableAt ℝ γ x) (hξ : ContDiffAt ℝ 2 ξ x) (c : ℝ) :
    deriv (medolaghiForm1D α ξ) x - γ x * medolaghiForm1D α ξ x -
        α x * medolaghiConn1D γ ξ x - 2 * c * α x * medolaghiForm1D α ξ x =
      2 * (deriv α x - γ x * α x - c * α x ^ 2) * deriv ξ x +
        deriv (fun y ↦ deriv α y - γ y * α y - c * α y ^ 2) x * ξ x := by
  have hα1 := (hα.differentiableAt (by norm_num)).hasDerivAt
  have hα2 := (contDiffAt_differentiableAt_deriv hα (by norm_num)).hasDerivAt
  have hd_res : deriv (fun y ↦ deriv α y - γ y * α y - c * α y ^ 2) x =
      iteratedDeriv 2 α x - deriv γ x * α x - γ x * deriv α x - 2 * c * α x * deriv α x := by
    have hd : deriv (fun y ↦ deriv α y - γ y * α y - c * α y ^ 2) x = _ :=
      ((hα2.sub (hγ.hasDerivAt.mul hα1)).sub ((hα1.pow 2).const_mul c)).deriv
    rw [hd, ← iteratedDeriv_two_eq_deriv_deriv]
    ring
  rw [deriv_medolaghiForm1D hα hξ, medolaghiForm1D_def, medolaghiConn1D_def, hd_res]
  ring

/-- First-order linearized Vessiot compatibility relation `(∂I / ∂j₁ω) j₁(Ω) = (∂c / ∂ω) Ω`:
when `(α, γ)` satisfies `α' - γ α = c α²` on an open set `U`, `Ω_α = medolaghiForm1D α ξ` and
`Ω_γ = medolaghiConn1D γ ξ` satisfy `Ω_α'(x) - γ(x) Ω_α(x) - α(x) Ω_γ(x) = 2 c α(x) Ω_α(x)`. -/
theorem medolaghi_linearized_vessiot_compatibility {U : Set ℝ} (hU : IsOpen U) {α γ ξ : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α U) (hγ : DifferentiableOn ℝ γ U) (hξ : ContDiffOn ℝ 2 ξ U)
    {c : ℝ} (hvess : ∀ y ∈ U, deriv α y - γ y * α y = c * α y ^ 2) {x : ℝ} (hx : x ∈ U) :
    deriv (medolaghiForm1D α ξ) x - γ x * medolaghiForm1D α ξ x - α x * medolaghiConn1D γ ξ x =
      2 * c * α x * medolaghiForm1D α ξ x := by
  have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hx
  have hres := medolaghi_linearized_vessiot_residual (hα.contDiffAt hU_nhds)
    (hγ.differentiableAt hU_nhds) (hξ.contDiffAt hU_nhds) c
  have hev0 : (fun y ↦ deriv α y - γ y * α y - c * α y ^ 2) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU_nhds] with y hy
    exact sub_eq_zero.mpr (hvess y hy)
  have hd0 : deriv (fun y ↦ deriv α y - γ y * α y - c * α y ^ 2) x = 0 := by
    rw [hev0.deriv_eq]; simp
  rw [sub_eq_zero.mpr (hvess x hx), hd0] at hres
  linarith

/-! ### Explicit subgroup specializations: translations (`c = 0`) and dilatations (`c = -1`) -/

/-- Translation witness: for `α ≡ 1`, `β = -1 / α ≡ -1`, and `γ ≡ 0`, the Vessiot structure
equation holds if and only if `c = 0`. -/
theorem vessiot_translation_witness {c : ℝ} (x : ℝ) :
    (deriv (fun _ : ℝ ↦ (1 : ℝ)) x - 0 * 1 = c * (1 : ℝ) ^ 2 ∧
      deriv (fun _ : ℝ ↦ (-1 : ℝ)) x + 0 * (-1) = c) ↔ c = 0 := by
  simp only [deriv_const, zero_mul, sub_zero, add_zero, one_pow, mul_one]
  exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h.symm⟩⟩

/-- An affine map `y ↦ a * y + b` preserves `α ≡ 1` at `x` if and only if `a = 1`. -/
@[simp]
theorem pullbackForm1D_affine_const_one_iff (a b x : ℝ) :
    pullbackForm1D (fun y ↦ a * y + b) (fun _ ↦ 1) x = 1 ↔ a = 1 := by
  simp [pullbackForm1D]

/-- On an open preconnected set `U ⊆ ℝ`, a `C²` map `f` satisfies `f'' = 0` and preserves `α ≡ 1`
if and only if `f` is a translation `x ↦ x + b` on `U`. -/
theorem translation_subgroup_iff {U : Set ℝ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ((∀ x ∈ U, iteratedDeriv 2 f x = 0) ∧
      EqOn (pullbackForm1D f (fun _ ↦ 1)) (fun _ ↦ 1) U) ↔
      ∃ b : ℝ, ∀ x ∈ U, f x = x + b := by
  constructor
  · rintro ⟨_, hpull⟩
    have hdf : U.EqOn (deriv fun x ↦ f x - x) 0 := fun x hx ↦ by
      have hfx : DifferentiableAt ℝ f x :=
        (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
      have hp : deriv f x = 1 := by simpa [pullbackForm1D] using hpull hx
      have hd : deriv (fun y ↦ f y - y) x = deriv f x - 1 :=
        (hfx.hasDerivAt.sub (hasDerivAt_id' x)).deriv
      change deriv (fun y ↦ f y - y) x = 0
      rw [hd, hp, sub_self]
    have hdiff : DifferentiableOn ℝ (fun x ↦ f x - x) U :=
      (hf.differentiableOn (by norm_num)).sub differentiableOn_id
    obtain ⟨b, hb⟩ := hU.exists_is_const_of_deriv_eq_zero hUconn hdiff hdf
    exact ⟨b, fun x hx ↦ by linarith [hb x hx]⟩
  · rintro ⟨b, hb⟩
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [iteratedDeriv_two_eq_zero_iff_exists_affine hU hUconn hf]
      exact ⟨1, b, fun x hx ↦ by simpa using hb x hx⟩
    · rw [pullbackForm1D_def, (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hb).deriv_eq]
      simp

/-- Dilatation witness: for `α(x) = 1 / x` and `γ ≡ 0` at `x ≠ 0`, the Vessiot structure equation
holds if and only if `c = -1`. -/
theorem vessiot_dilatation_witness {x c : ℝ} (hx : x ≠ 0) :
    deriv (fun y : ℝ ↦ 1 / y) x - 0 * (1 / x) = c * (1 / x) ^ 2 ↔ c = -1 := by
  have hd : deriv (fun y : ℝ ↦ 1 / y) x = -1 / x ^ 2 := by
    have h1 : deriv (fun y : ℝ ↦ 1 / y) x = _ :=
      ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hx).deriv
    rw [h1]; ring
  rw [hd]
  field_simp
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Dual dilatation witness: `β(x) = -1 / (1 / x) = -x` satisfies `β'(x) + 0 * β(x) = -1` for
`x ≠ 0`. -/
theorem vessiot_dilatation_dual_witness {x : ℝ} (hx : x ≠ 0) :
    -1 / (1 / x) = -x ∧ deriv (fun y : ℝ ↦ -y) x + 0 * (-x) = -1 := by
  refine ⟨by field_simp, ?_⟩
  simp

/-- An affine map `y ↦ a * y + b` preserves the dilatation `1`-form `1 / x` at `x ≠ 0`
(with `a * x + b ≠ 0`) if and only if `b = 0`. -/
theorem pullbackForm1D_fun_affine_inv_iff {a b x : ℝ} (hx : x ≠ 0) (haxb : a * x + b ≠ 0) :
    pullbackForm1D (fun y ↦ a * y + b) (fun y ↦ 1 / y) x = 1 / x ↔ b = 0 := by
  have hd : deriv (fun y ↦ a * y + b) x = a := by simp
  rw [pullbackForm1D_def, hd]
  field_simp
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- An affine transformation `affineHomeomorph1D a ha b` (`a ≠ 0`) preserves the dilatation
`1`-form `1 / x` at `x ≠ 0` (with `a * x + b ≠ 0`) if and only if `b = 0`. -/
theorem pullbackForm1D_affine_inv_iff {a b x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0)
    (haxb : a * x + b ≠ 0) :
    pullbackForm1D (affineHomeomorph1D a ha b) (fun y ↦ 1 / y) x = 1 / x ↔ b = 0 :=
  pullbackForm1D_fun_affine_inv_iff hx haxb

/-- On `(0, ∞)`, a `C²` map `f` satisfies `f'' = 0` and preserves `1 / x` if and only if
`f(x) = a * x` on `(0, ∞)` for some `a ≠ 0`. -/
theorem dilatation_affine_Ioi_iff {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    ((∀ x ∈ Ioi (0 : ℝ), iteratedDeriv 2 f x = 0) ∧
      EqOn (pullbackForm1D f (fun y ↦ 1 / y)) (fun y ↦ 1 / y) (Ioi 0)) ↔
      ∃ a ≠ 0, ∀ x ∈ Ioi (0 : ℝ), f x = a * x := by
  constructor
  · rintro ⟨hf2, hpull⟩
    obtain ⟨a, b, hab⟩ := (iteratedDeriv_two_eq_zero_iff_exists_affine isOpen_Ioi
      (convex_Ioi 0).isPreconnected hf).mp hf2
    have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
    have hd1 : deriv f 1 = a := by
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds h1) hab).deriv_eq]; simp
    have hp1 : (1 / (a * 1 + b)) * a = 1 / (1 : ℝ) := by
      have hp := hpull h1
      rwa [pullbackForm1D_def, hab 1 h1, hd1] at hp
    have ha : a ≠ 0 := fun ha0 ↦ by rw [ha0, mul_zero] at hp1; norm_num at hp1
    have hab_ne : a + b ≠ 0 := fun h0 ↦ by
      rw [mul_one, h0, div_zero, zero_mul] at hp1; norm_num at hp1
    have hb0 : b = 0 := by
      have hdiv : a / (a + b) = 1 := by linear_combination hp1
      have heq := (div_eq_one_iff_eq hab_ne).mp hdiv
      linarith
    exact ⟨a, ha, fun x hx ↦ by rw [hab x hx, hb0, add_zero]⟩
  · rintro ⟨a, ha, hfa⟩
    refine ⟨?_, fun x (hx : 0 < x) ↦ ?_⟩
    · rw [iteratedDeriv_two_eq_zero_iff_exists_affine isOpen_Ioi (convex_Ioi 0).isPreconnected hf]
      exact ⟨a, 0, fun x hx ↦ by simpa using hfa x hx⟩
    · have hd : deriv f x = a := by
        rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hfa).deriv_eq]; simp
      have hx0 : x ≠ 0 := hx.ne'
      rw [pullbackForm1D_def, hfa x hx, hd]
      field_simp

/-- Oriented dilatation subgroup on `(0, ∞)`: a `C²` self-map of `(0, ∞)` satisfies `f'' = 0` and
preserves `1 / x` if and only if `f(x) = a * x` on `(0, ∞)` for some `a > 0`. -/
theorem dilatation_subgroup_Ioi_iff {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    (MapsTo f (Ioi 0) (Ioi 0) ∧ (∀ x ∈ Ioi (0 : ℝ), iteratedDeriv 2 f x = 0) ∧
      EqOn (pullbackForm1D f (fun y ↦ 1 / y)) (fun y ↦ 1 / y) (Ioi 0)) ↔
      ∃ a > 0, ∀ x ∈ Ioi (0 : ℝ), f x = a * x := by
  constructor
  · rintro ⟨hmaps, hf2, hpull⟩
    obtain ⟨a, _, hfa⟩ := (dilatation_affine_Ioi_iff hf).mp ⟨hf2, hpull⟩
    have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
    exact ⟨a, by simpa [hfa 1 h1] using hmaps h1, hfa⟩
  · rintro ⟨a, ha, hfa⟩
    have haff := (dilatation_affine_Ioi_iff hf).mpr ⟨a, ha.ne', hfa⟩
    exact ⟨fun x hx ↦ by rw [hfa x hx]; exact mul_pos ha hx, haff.1, haff.2⟩

/-! ### 3. 1D isometry / Killing specialization -/

/-- The 1D Killing operator `(𝓛(ξ) ω)(x) = 2 * ω(x) * ξ'(x) + ξ(x) * ω'(x)` for a 1D Riemannian
metric coefficient `ω(x) dx²` along a vector field `ξ`. -/
noncomputable def killing1D (ω ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * ω x * deriv ξ x + ξ x * deriv ω x

/-- Definitional unfolding of `killing1D`. -/
theorem killing1D_def (ω ξ : ℝ → ℝ) (x : ℝ) :
    killing1D ω ξ x = 2 * ω x * deriv ξ x + ξ x * deriv ω x := by
  rfl

@[simp, grind =]
theorem killing1D_zero_right (ω : ℝ → ℝ) (x : ℝ) :
    killing1D ω 0 x = 0 := by
  simp [killing1D]

/-- For a squared `1`-form metric `ω = α ^ 2`, the 1D Killing operator factors as
`killing1D (α ^ 2) ξ x = 2 * α(x) * medolaghiForm1D α ξ x`. -/
theorem killing1D_sq {α : ℝ → ℝ} (ξ : ℝ → ℝ) {x : ℝ} (hα : DifferentiableAt ℝ α x) :
    killing1D (α ^ 2) ξ x = 2 * α x * medolaghiForm1D α ξ x := by
  have hd_sq : deriv (α ^ 2) x = 2 * α x * deriv α x := by
    rw [(hα.hasDerivAt.pow 2).deriv]; ring
  rw [killing1D_def, medolaghiForm1D_def, Pi.pow_apply, hd_sq]
  ring

/-- Metric Vessiot structure equation for `ω = α ^ 2` with `α(x) > 0`: if `(α, γ)` satisfies
`α'(x) - γ(x) * α(x) = c * α(x)^2`, then `ω` satisfies
`ω'(x) - 2 * ω(x) * γ(x) = (2 * c) * ω(x)^(3/2)` (`c' = 2 * c`). -/
theorem vessiot_killing1D_of_sq {α γ : ℝ → ℝ} {x c : ℝ}
    (hα : DifferentiableAt ℝ α x) (hα_pos : 0 < α x)
    (hvess : deriv α x - γ x * α x = c * α x ^ 2) :
    deriv (α ^ 2) x - 2 * (α ^ 2) x * γ x = (2 * c) * ((α ^ 2) x) ^ ((3 : ℝ) / 2) := by
  have hd_sq : deriv (α ^ 2) x = 2 * α x * deriv α x := by
    rw [(hα.hasDerivAt.pow 2).deriv]; ring
  have hexp : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
  have hrpow : (α x ^ 2) ^ ((3 : ℝ) / 2) = α x ^ 3 := by
    rw [← Real.rpow_natCast (α x) 2, ← Real.rpow_mul hα_pos.le, hexp, Real.rpow_natCast]
  rw [hd_sq, Pi.pow_apply, hrpow]
  linear_combination 2 * α x * hvess

/-- Equivalence between `ω'(x) - 2 * ω(x) * γ(x) = (2 * c) * ω(x)^(3/2)` and the `1`-form Vessiot
equation for `α = √ω` when `ω` is differentiable at `x` and `0 < ω(x)`. -/
theorem vessiot_killing1D_iff_sqrt {ω γ : ℝ → ℝ} {x c : ℝ}
    (hω : DifferentiableAt ℝ ω x) (hω_pos : 0 < ω x) :
    deriv ω x - 2 * ω x * γ x = (2 * c) * (ω x) ^ ((3 : ℝ) / 2) ↔
      deriv (fun y ↦ Real.sqrt (ω y)) x - γ x * Real.sqrt (ω x) = c * Real.sqrt (ω x) ^ 2 := by
  have hsqrt_ne : Real.sqrt (ω x) ≠ 0 := (Real.sqrt_pos.mpr hω_pos).ne'
  have hd_sqrt : deriv (fun y ↦ Real.sqrt (ω y)) x = deriv ω x / (2 * Real.sqrt (ω x)) :=
    (hω.hasDerivAt.sqrt hω_pos.ne').deriv
  have hrpow : (ω x) ^ ((3 : ℝ) / 2) = ω x * Real.sqrt (ω x) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hω_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hd_sqrt, Real.sq_sqrt hω_pos.le, hrpow]
  field_simp
  simp only [Real.sq_sqrt hω_pos.le]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 4. 1D projective transformations and real Schwarzian Vessiot equation -/

/-- Expression of the real Schwarzian derivative in terms of `preSchwarzianReal`:
`Ψ(f)(x) = Φ(f)'(x) - (1 / 2) * Φ(f)(x)^2` for `C³` functions with `f'(x) ≠ 0`. -/
theorem schwarzian_eq_deriv_preSchwarzianReal_sub {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hfx : deriv f x ≠ 0) :
    Dynamics.schwarzian f x =
      deriv (preSchwarzianReal f) x - (1 / 2 : ℝ) * preSchwarzianReal f x ^ 2 := by
  have hf2 := (contDiffAt_differentiableAt_deriv hf (by norm_num)).hasDerivAt
  have hf3 := (contDiffAt_differentiableAt_iteratedDeriv 2 hf (by norm_num)).hasDerivAt
  have hd : deriv (preSchwarzianReal f) x = _ := (hf3.div hf2 hfx).deriv
  rw [hd, ← iteratedDeriv_three_eq_deriv_iteratedDeriv_two,
    ← iteratedDeriv_two_eq_deriv_deriv, preSchwarzianReal_def, Dynamics.schwarzian_def]
  field_simp
  ring

/-- The one-dimensional projective pseudogroup on `ℝ`, consisting of smooth (analytic) local
diffeomorphisms whose real Schwarzian derivative vanishes identically on their source. -/
def projectivePseudogroup1D : Pseudogroup ℝ where
  elems := {g : OpenPartialHomeomorph ℝ ℝ |
    ContDiffOn ℝ ⊤ g g.source ∧ ContDiffOn ℝ ⊤ g.symm g.target ∧
      ∀ x ∈ g.source, Dynamics.schwarzian g x = 0}
  refl_mem := by
    refine ⟨contDiffOn_id, contDiffOn_id, fun x _ ↦ ?_⟩
    exact Dynamics.schwarzian_id x
  symm_mem := fun {g} ⟨hg, hgs, hgS⟩ ↦ by
    refine ⟨hgs, hg, fun y hy ↦ ?_⟩
    have hx : g.symm y ∈ g.source := g.map_target hy
    have hgd : ContDiffAt ℝ 3 g (g.symm y) :=
      (hg.contDiffAt (g.open_source.mem_nhds hx)).of_le le_top
    have hgsd : ContDiffAt ℝ 3 g.symm y :=
      (hgs.contDiffAt (g.open_target.mem_nhds hy)).of_le le_top
    have hgx_ne : deriv g (g.symm y) ≠ 0 := openPartialHomeo_deriv_ne_zero hg hgs hx
    have hev : (g ∘ g.symm) =ᶠ[𝓝 y] id :=
      Filter.eventuallyEq_of_mem (g.open_target.mem_nhds hy) fun z hz ↦ g.right_inv hz
    have hS0 : Dynamics.schwarzian (g ∘ g.symm) y = 0 := by
      rw [Dynamics.schwarzian_congr_nhds hev, Dynamics.schwarzian_id]
    rw [Dynamics.schwarzian_comp hgsd hgd hgx_ne, hgS (g.symm y) hx, zero_mul, zero_add] at hS0
    exact hS0
  trans_mem := fun {g₁ g₂} ⟨h₁, h₁s, h₁S⟩ ⟨h₂, h₂s, h₂S⟩ ↦ by
    refine ⟨h₂.comp (h₁.mono fun _ hx ↦ hx.1) fun _ hx ↦ hx.2,
      h₁s.comp (h₂s.mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2, fun x hx ↦ ?_⟩
    have hd1 : ContDiffAt ℝ 3 g₁ x :=
      (h₁.contDiffAt (g₁.open_source.mem_nhds hx.1)).of_le le_top
    have hd2 : ContDiffAt ℝ 3 g₂ (g₁ x) :=
      (h₂.contDiffAt (g₂.open_source.mem_nhds hx.2)).of_le le_top
    have h2_ne : deriv g₂ (g₁ x) ≠ 0 := openPartialHomeo_deriv_ne_zero h₂ h₂s hx.2
    change Dynamics.schwarzian (g₂ ∘ g₁) x = 0
    rw [Dynamics.schwarzian_comp hd1 hd2 h2_ne, h₂S (g₁ x) hx.2, h₁S x hx.1]
    ring
  restr_mem := fun {g} ⟨hg, hgs, hgS⟩ U _ ↦
    ⟨hg.mono inter_subset_left, hgs.mono fun _ hy ↦ hy.1, fun x hx ↦ hgS x hx.1⟩
  gluing_mem := fun g hglue ↦ by
    have hcd := gluing_contDiffOn_top fun x hx ↦ by
      obtain ⟨h, hh, U, hU⟩ := hglue x hx
      exact ⟨h, ⟨hh.1, hh.2.1⟩, U, hU⟩
    refine ⟨hcd.1, hcd.2, fun x hx ↦ ?_⟩
    obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
    have hev := Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh
    rw [Dynamics.schwarzian_congr_nhds hev]
    exact hh.2.2 x (hU_h hxU)

/-- Definitional unfolding of the element set of `projectivePseudogroup1D`. -/
theorem projectivePseudogroup1D_elems_def :
    projectivePseudogroup1D.elems =
      {g : OpenPartialHomeomorph ℝ ℝ |
        ContDiffOn ℝ ⊤ g g.source ∧ ContDiffOn ℝ ⊤ g.symm g.target ∧
          ∀ x ∈ g.source, Dynamics.schwarzian g x = 0} := by
  rfl

@[simp, grind =]
theorem mem_projectivePseudogroup1D_iff {g : OpenPartialHomeomorph ℝ ℝ} :
    g ∈ projectivePseudogroup1D.elems ↔
      ContDiffOn ℝ ⊤ g g.source ∧ ContDiffOn ℝ ⊤ g.symm g.target ∧
        ∀ x ∈ g.source, Dynamics.schwarzian g x = 0 := Iff.rfl

/-- Contravariant pullback of a 1D projective connection object `ν : ℝ → ℝ` along `f`:
`(f^* ν)(x) = ν(f(x)) * f'(x)^2 + Ψ(f)(x)`. -/
noncomputable def pullbackProj1D (f ν : ℝ → ℝ) (x : ℝ) : ℝ :=
  ν (f x) * deriv f x ^ 2 + Dynamics.schwarzian f x

/-- Definitional unfolding of `pullbackProj1D`. -/
theorem pullbackProj1D_def (f ν : ℝ → ℝ) (x : ℝ) :
    pullbackProj1D f ν x = ν (f x) * deriv f x ^ 2 + Dynamics.schwarzian f x := by
  rfl

@[simp, grind =]
theorem pullbackProj1D_id (ν : ℝ → ℝ) (x : ℝ) :
    pullbackProj1D id ν x = ν x := by
  simp [pullbackProj1D_def]

/-- Contravariant functoriality of `pullbackProj1D` under composition of `C³` maps when the outer
derivative `g'(f(x))` is nonvanishing. -/
theorem pullbackProj1D_comp {f g : ℝ → ℝ} (ν : ℝ → ℝ) {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g (f x)) (hgx : deriv g (f x) ≠ 0) :
    pullbackProj1D f (pullbackProj1D g ν) x = pullbackProj1D (g ∘ f) ν x := by
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g (f x) := hg.differentiableAt (by norm_num)
  simp only [pullbackProj1D_def, Function.comp_apply,
    Dynamics.schwarzian_comp hf hg hgx, deriv_comp x hg1 hf1]
  ring

/-- The third-order 1D projective Medolaghi operator on `ν` along a vector field `ξ`:
`(𝓛(ξ) ν)(x) = ξ'''(x) + 2 * ν(x) * ξ'(x) + ξ(x) * ν'(x)`. -/
noncomputable def medolaghiProj1D (ν ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 3 ξ x + 2 * ν x * deriv ξ x + ξ x * deriv ν x

/-- Definitional unfolding of `medolaghiProj1D`. -/
theorem medolaghiProj1D_def (ν ξ : ℝ → ℝ) (x : ℝ) :
    medolaghiProj1D ν ξ x = iteratedDeriv 3 ξ x + 2 * ν x * deriv ξ x + ξ x * deriv ν x := by
  rfl

@[simp, grind =]
theorem medolaghiProj1D_zero_right (ν : ℝ → ℝ) (x : ℝ) :
    medolaghiProj1D ν 0 x = 0 := by
  simp [medolaghiProj1D]

/-- Exact differential elimination identity between the prolonged affine Medolaghi operator
`deriv (medolaghiConn1D γ ξ)` and the projective Medolaghi operator `medolaghiProj1D ν ξ`,
eliminating both `ξ'''(x)` and `ξ''(x)` and leaving an independent `1`-jet linear form in
`(ξ(x), ξ'(x))`. -/
theorem medolaghi_proj_elimination {γ ν ξ : ℝ → ℝ} {x : ℝ}
    (hγ : ContDiffAt ℝ 2 γ x) (hν : DifferentiableAt ℝ ν x) (hξ : ContDiffAt ℝ 3 ξ x) :
    deriv (medolaghiConn1D γ ξ) x - γ x * medolaghiConn1D γ ξ x - medolaghiProj1D ν ξ x =
      2 * (deriv γ x - (1 / 2 : ℝ) * γ x ^ 2 - ν x) * deriv ξ x +
        deriv (fun y ↦ deriv γ y - (1 / 2 : ℝ) * γ y ^ 2 - ν y) x * ξ x := by
  have hγ1 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hγ2 := (contDiffAt_differentiableAt_deriv hγ (by norm_num)).hasDerivAt
  have hd_res : deriv (fun y ↦ deriv γ y - (1 / 2 : ℝ) * γ y ^ 2 - ν y) x =
      iteratedDeriv 2 γ x - γ x * deriv γ x - deriv ν x := by
    have hd : deriv (fun y ↦ deriv γ y - (1 / 2 : ℝ) * γ y ^ 2 - ν y) x = _ :=
      ((hγ2.sub ((hγ1.pow 2).const_mul (1 / 2 : ℝ))).sub hν.hasDerivAt).deriv
    rw [hd, ← iteratedDeriv_two_eq_deriv_deriv]
    ring
  rw [deriv_medolaghiConn1D hγ hξ, medolaghiConn1D_def, medolaghiProj1D_def, hd_res]
  ring

private noncomputable def cubicJet1D (x ξ₀ ξ₁ ξ₂ ξ₃ y : ℝ) : ℝ :=
  ξ₀ + ξ₁ * (y - x) + (ξ₂ / 2) * (y - x) ^ 2 + (ξ₃ / 6) * (y - x) ^ 3

private lemma cubicJet1D_eval_and_derivs (x ξ₀ ξ₁ ξ₂ ξ₃ : ℝ) :
    ContDiff ℝ ⊤ (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃) ∧
      cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃ x = ξ₀ ∧
      deriv (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃) x = ξ₁ ∧
      iteratedDeriv 2 (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃) x = ξ₂ ∧
      iteratedDeriv 3 (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃) x = ξ₃ := by
  have hcd : ContDiff ℝ ⊤ (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃) := by
    unfold cubicJet1D; fun_prop
  have hd1 : deriv (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃) =
      fun y ↦ ξ₁ + ξ₂ * (y - x) + (ξ₃ / 2) * (y - x) ^ 2 := by
    ext y
    have h1 : HasDerivAt (fun z : ℝ ↦ z - x) 1 y := (hasDerivAt_id' y).sub_const x
    have h : HasDerivAt (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃)
        (0 + ξ₁ * 1 + (ξ₂ / 2) * (2 * (y - x) ^ 1 * 1) +
          (ξ₃ / 6) * (3 * (y - x) ^ 2 * 1)) y :=
      (((hasDerivAt_const y ξ₀).add (h1.const_mul ξ₁)).add
        ((h1.pow 2).const_mul (ξ₂ / 2))).add ((h1.pow 3).const_mul (ξ₃ / 6))
    rw [h.deriv]; ring
  have hd2 : iteratedDeriv 2 (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃) = fun y ↦ ξ₂ + ξ₃ * (y - x) := by
    ext y
    rw [iteratedDeriv_two_eq_deriv_deriv, hd1]
    have h1 : HasDerivAt (fun z : ℝ ↦ z - x) 1 y := (hasDerivAt_id' y).sub_const x
    have h : deriv (fun z ↦ ξ₁ + ξ₂ * (z - x) + (ξ₃ / 2) * (z - x) ^ 2) y = _ :=
      (((hasDerivAt_const y ξ₁).add (h1.const_mul ξ₂)).add
        ((h1.pow 2).const_mul (ξ₃ / 2))).deriv
    rw [h]; ring
  have hd3 : iteratedDeriv 3 (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃) x = ξ₃ := by
    rw [iteratedDeriv_three_eq_deriv_iteratedDeriv_two, hd2]
    have h : deriv (fun z ↦ ξ₂ + ξ₃ * (z - x)) x = _ :=
      ((hasDerivAt_const x ξ₂).add (((hasDerivAt_id' x).sub_const x).const_mul ξ₃)).deriv
    rw [h]; ring
  refine ⟨hcd, ?_, ?_, ?_, hd3⟩
  · unfold cubicJet1D; ring
  · rw [hd1]; ring
  · rw [hd2]; ring

/-- Pointwise formal integrability at order `3` over all `1`-jets `(ξ₀, ξ₁) ∈ ℝ × ℝ`: every
`1`-jet at `x` lifts to a smooth `3`-jet solving `medolaghiConn1D γ ξ x = 0`,
`deriv (medolaghiConn1D γ ξ) x = 0`, and `medolaghiProj1D ν ξ x = 0` if and only if both
`γ'(x) - (1 / 2) * γ(x)^2 - ν(x) = 0` and its first derivative at `x` vanish. -/
theorem formal_integrability_proj_pointwise_iff {γ ν : ℝ → ℝ} {x : ℝ}
    (hγ : ContDiffAt ℝ 2 γ x) (hν : DifferentiableAt ℝ ν x) :
    (∀ ξ₀ ξ₁ : ℝ, ∃ ξ : ℝ → ℝ, ContDiff ℝ ⊤ ξ ∧ ξ x = ξ₀ ∧ deriv ξ x = ξ₁ ∧
      medolaghiConn1D γ ξ x = 0 ∧ deriv (medolaghiConn1D γ ξ) x = 0 ∧
      medolaghiProj1D ν ξ x = 0) ↔
      deriv γ x - (1 / 2 : ℝ) * γ x ^ 2 - ν x = 0 ∧
        deriv (fun y ↦ deriv γ y - (1 / 2 : ℝ) * γ y ^ 2 - ν y) x = 0 := by
  constructor
  · intro hjet
    obtain ⟨ξa, hξa_cd, hξa0, hξa1, hξa_c, hξa_dc, hξa_p⟩ := hjet 0 1
    have ha := medolaghi_proj_elimination hγ hν (hξa_cd.contDiffAt.of_le le_top)
    rw [hξa_dc, hξa_c, hξa_p, hξa0, hξa1] at ha
    obtain ⟨ξb, hξb_cd, hξb0, hξb1, hξb_c, hξb_dc, hξb_p⟩ := hjet 1 0
    have hb := medolaghi_proj_elimination hγ hν (hξb_cd.contDiffAt.of_le le_top)
    rw [hξb_dc, hξb_c, hξb_p, hξb0, hξb1] at hb
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hR, hdR⟩ ξ₀ ξ₁
    let ξ₂ : ℝ := -(γ x * ξ₁ + ξ₀ * deriv γ x)
    let ξ₃ : ℝ := -(2 * ν x * ξ₁ + ξ₀ * deriv ν x)
    obtain ⟨hcd, hv0, hv1, hv2, hv3⟩ := cubicJet1D_eval_and_derivs x ξ₀ ξ₁ ξ₂ ξ₃
    have hc0 : medolaghiConn1D γ (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃) x = 0 := by
      rw [medolaghiConn1D_def, hv2, hv1, hv0]; dsimp [ξ₂]; ring
    have hp0 : medolaghiProj1D ν (cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃) x = 0 := by
      rw [medolaghiProj1D_def, hv3, hv1, hv0]; dsimp [ξ₃]; ring
    refine ⟨cubicJet1D x ξ₀ ξ₁ ξ₂ ξ₃, hcd, hv0, hv1, hc0, ?_, hp0⟩
    have helim := medolaghi_proj_elimination hγ hν (hcd.contDiffAt.of_le le_top)
    rw [hc0, hp0, hR, hdR] at helim
    linarith

/-- Parameter-free projective Vessiot structure equation on an open set `U ⊆ ℝ`: formal
integrability at order `3` over all `1`-jets `(ξ₀, ξ₁) ∈ ℝ × ℝ` throughout `U` is equivalent to
`γ'(x) - (1 / 2) * γ(x)^2 - ν(x) = 0` for all `x ∈ U` (with zero free Vessiot structure
constant). -/
theorem formal_integrability_proj_iff_vessiot {U : Set ℝ} (hU : IsOpen U) {γ ν : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 2 γ U) (hν : DifferentiableOn ℝ ν U) :
    (∀ x ∈ U, ∀ ξ₀ ξ₁ : ℝ, ∃ ξ : ℝ → ℝ, ContDiff ℝ ⊤ ξ ∧ ξ x = ξ₀ ∧ deriv ξ x = ξ₁ ∧
      medolaghiConn1D γ ξ x = 0 ∧ deriv (medolaghiConn1D γ ξ) x = 0 ∧
      medolaghiProj1D ν ξ x = 0) ↔
      ∀ x ∈ U, deriv γ x - (1 / 2 : ℝ) * γ x ^ 2 - ν x = 0 := by
  constructor
  · intro hjet x hx
    have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hx
    exact ((formal_integrability_proj_pointwise_iff (hγ.contDiffAt hU_nhds)
      (hν.differentiableAt hU_nhds)).mp (hjet x hx)).1
  · intro hvess x hx
    have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hx
    rw [formal_integrability_proj_pointwise_iff (hγ.contDiffAt hU_nhds)
      (hν.differentiableAt hU_nhds)]
    refine ⟨hvess x hx, ?_⟩
    have hev : (fun y ↦ deriv γ y - (1 / 2 : ℝ) * γ y ^ 2 - ν y) =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_of_mem hU_nhds hvess
    rw [hev.deriv_eq]; simp

/-- Covariance of the parameter-free projective Vessiot expression `γ' - (1 / 2) γ² - ν` under
joint contravariant pullback `(pullbackConn1D f γ, pullbackProj1D f ν)` by any `C³` map `f` with
`f'(x) ≠ 0`. -/
theorem vessiot_proj_pullback {f γ ν : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hγ : DifferentiableAt ℝ γ (f x)) (hfx : deriv f x ≠ 0) :
    deriv (pullbackConn1D f γ) x - (1 / 2 : ℝ) * pullbackConn1D f γ x ^ 2 -
        pullbackProj1D f ν x =
      (deriv γ (f x) - (1 / 2 : ℝ) * γ (f x) ^ 2 - ν (f x)) * deriv f x ^ 2 := by
  have hf1 := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hf2 := (contDiffAt_differentiableAt_deriv hf (by norm_num)).hasDerivAt
  have hf3 := (contDiffAt_differentiableAt_iteratedDeriv 2 hf (by norm_num)).hasDerivAt
  have hd_pre : DifferentiableAt ℝ (preSchwarzianReal f) x :=
    hf3.differentiableAt.div hf2.differentiableAt hfx
  have hd_pull : deriv (pullbackConn1D f γ) x =
      deriv γ (f x) * deriv f x ^ 2 + γ (f x) * iteratedDeriv 2 f x +
        deriv (preSchwarzianReal f) x := by
    have heq : pullbackConn1D f γ = fun y ↦ γ (f y) * deriv f y + preSchwarzianReal f y :=
      funext (pullbackConn1D_eq_add_preSchwarzianReal f γ)
    have hd : deriv (fun y ↦ γ (f y) * deriv f y + preSchwarzianReal f y) x = _ :=
      (((hγ.hasDerivAt.comp x hf1).mul hf2).add hd_pre.hasDerivAt).deriv
    rw [heq, hd, ← iteratedDeriv_two_eq_deriv_deriv]
    simp only [Function.comp_apply]
    ring
  have hf2_eq : iteratedDeriv 2 f x = preSchwarzianReal f x * deriv f x := by
    rw [preSchwarzianReal_def, div_mul_cancel₀ _ hfx]
  rw [hd_pull, pullbackConn1D_eq_add_preSchwarzianReal, pullbackProj1D_def,
    schwarzian_eq_deriv_preSchwarzianReal_sub hf hfx, hf2_eq]
  ring

end Papers.arxiv_2105_15126

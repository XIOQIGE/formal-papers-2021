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

public import PaperLib.Geometry.GeometricStructures.Pseudogroups
public import TauCeti.Geometry.Contact.Basic
public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Three-Dimensional Contact Structure and Quadratic Vessiot Relation

This module formalizes Section 3, Remark 3.3 of J.-F. Pommaret,
*How Many Structure Constants Do Exist in Riemannian Geometry* (`arXiv:2105.15126v1`):

1. **General Vessiot contact-pair structure equations and the quadratic closure condition**:
   On any `C²` smooth manifold `M`, a pair of smooth forms `(α, β)` of degrees `1` and `2`
   satisfies the Vessiot contact-pair equations with constants `(c', c'')`
   (`HasContactVessiotEqs α β c' c''`) when $d\alpha = c' \beta$ and
   $d\beta = c'' \alpha \wedge \beta$. Exterior closure
   $0 = d(d\alpha) = c' c'' \alpha \wedge \beta$ forces the quadratic Jacobi relation
   $c' c'' = 0$ (equivalently $c' = 0 \lor c'' = 0$) whenever $\alpha \wedge \beta$ is nonzero at
   some point (`HasContactVessiotEqs.mul_eq_zero`, `HasContactVessiotEqs.eq_zero_or_eq_zero`).
2. **Model 3D contact form, volume form, and unimodularity of the contact pseudogroup**:
   On $\mathbb{R}^3 = \mathbb{R} \times \mathbb{R} \times \mathbb{R}$ with coordinates
   $(x^1, x^2, x^3)$, the model contact $1$-form $\alpha = dx^1 - x^3 dx^2$
   (`pommaretContactForm`) is realized as the pullback of `TauCeti.standardContactForm` along the
   coordinate swap $(x^1, x^2, x^3) \mapsto (x^3, x^2, x^1)$, so it is a contact form
   (`isContactForm_pommaretContactForm`). Its exterior derivative
   $\beta = d\alpha = dx^2 \wedge dx^3$ (`pommaretContactDeriv`) and volume $3$-form
   $\alpha \wedge \beta = dx^1 \wedge dx^2 \wedge dx^3$ (`pommaretContactVol`) are computed
   explicitly and shown to be nonvanishing everywhere (`pommaretContactVol_ne_zero`).
   Every strict contactomorphism (global diffeomorphism or local $C^2$ transformation in the
   $3$D contact pseudogroup `contactPseudogroup3D`) preserving $\alpha$ automatically preserves
   $\beta$ and $\alpha \wedge \beta$, and has Jacobian determinant identically $1$
   (`isStrictContactomorphism_det_mfderiv_eq_one`, `contactPseudogroup3D_det_fderiv_eq_one`).
3. **Exactness of the quadratic locus $c' c'' = 0$**:
   Both branches of $c' c'' = 0$ are realized by everywhere nondegenerate smooth pairs
   $(\alpha, \beta)$ on $\mathbb{R}^3$:
   - Branch $c'' = 0$, $c' \neq 0$: $(\alpha, (c')^{-1}\beta)$ with $\alpha = dx^1 - x^3 dx^2$ and
     $\beta = dx^2 \wedge dx^3$ (`hasContactVessiotEqs_branch_left`).
   - Branch $c' = 0$, $c'' \in \mathbb{R}$: $(dx^1, e^{c'' x^1}\, dx^2 \wedge dx^3)$
     (`hasContactVessiotEqs_branch_right`).
   Combining these with exterior closure gives an exact characterization
   `exists_nondegenerate_hasContactVessiotEqs_iff`.

## Main declarations

- `HasContactVessiotEqs`, `hasContactVessiotEqs_def`, `hasContactVessiotEqs_iff`
- `HasContactVessiotEqs.mextDeriv_mextDeriv_eq_smul`, `HasContactVessiotEqs.mul_eq_zero`,
  `HasContactVessiotEqs.eq_zero_or_eq_zero`
- `pommaretContactForm`, `pommaretContactDeriv`, `pommaretContactVol`
- `pommaretContactForm_apply`, `isContactForm_pommaretContactForm`,
  `pommaretContactDeriv_apply`, `pommaretContactVol_apply`, `pommaretContactVol_ne_zero`
- `isStrictContactomorphism_mpullback_deriv`, `isStrictContactomorphism_mpullback_vol`,
  `isStrictContactomorphism_det_mfderiv_eq_one`
- `contactPseudogroup3D`, `contactPseudogroup3D_mpullback_deriv`,
  `contactPseudogroup3D_mpullback_vol`, `contactPseudogroup3D_det_fderiv_eq_one`
- `hasContactVessiotEqs_branch_left`, `hasContactVessiotEqs_branch_right`,
  `exists_nondegenerate_hasContactVessiotEqs_iff`

## Source correspondence

Read against `main.tex` (`arXiv:2105.15126v1`):
- Section 3, Remark 3.3 (`main.tex:255-256`): 3D contact form $\alpha = dx^1 - x^3 dx^2$,
  $\beta = d\alpha = dx^2 \wedge dx^3$, volume form $\alpha \wedge \beta = dx^1 \wedge dx^2 \wedge
  dx^3$, and unimodularity of the contact Lie pseudogroup (`pommaretContactForm`,
  `pommaretContactDeriv`, `pommaretContactVol`, `isStrictContactomorphism_det_mfderiv_eq_one`,
  `contactPseudogroup3D`, `contactPseudogroup3D_det_fderiv_eq_one`).
- Section 3, Remark 3.3 (`main.tex:256-258`): Vessiot structure equations
  $d\alpha = c' \beta$, $d\beta = c'' \alpha \wedge \beta$ and quadratic closure condition
  $c' c'' = 0$ (`HasContactVessiotEqs`, `HasContactVessiotEqs.mul_eq_zero`,
  `HasContactVessiotEqs.eq_zero_or_eq_zero`, `exists_nondegenerate_hasContactVessiotEqs_iff`).

## Verification

All theorems in this module are proved under standard Lean axioms with zero `sorry`s.
-/

public section

noncomputable section

open Set Filter Topology TauCeti
open scoped Manifold ContDiff

namespace Papers.arxiv_2105_15126

/-! ### General Vessiot contact-pair structure equations and quadratic closure -/

section GeneralManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The Vessiot structure equations for a smooth contact-type pair `(α, β)` of a `1`-form and
`2`-form on a manifold `M` with structure constants `(c', c'')`:
`dα = c' • β` and `dβ = c'' • (α ∧ β)`. -/
def HasContactVessiotEqs (α : SmoothForm I M ℝ 1) (β : SmoothForm I M ℝ 2)
    (c' c'' : ℝ) : Prop :=
  mextDerivₗ I 1 α = c' • β ∧ mextDerivₗ I 2 β = c'' • SmoothForm.wedge α β

/-- Definitional unfolding of `HasContactVessiotEqs`. -/
theorem hasContactVessiotEqs_def (α : SmoothForm I M ℝ 1) (β : SmoothForm I M ℝ 2)
    (c' c'' : ℝ) :
    HasContactVessiotEqs α β c' c'' =
      (mextDerivₗ I 1 α = c' • β ∧ mextDerivₗ I 2 β = c'' • SmoothForm.wedge α β) := by
  rfl

/-- Characterization of `HasContactVessiotEqs` in terms of `mextDerivₗ`. -/
@[simp]
theorem hasContactVessiotEqs_iff (α : SmoothForm I M ℝ 1) (β : SmoothForm I M ℝ 2)
    (c' c'' : ℝ) :
    HasContactVessiotEqs α β c' c'' ↔
      mextDerivₗ I 1 α = c' • β ∧ mextDerivₗ I 2 β = c'' • SmoothForm.wedge α β :=
  Iff.rfl

/-- Rough-form characterization of `HasContactVessiotEqs`. -/
theorem hasContactVessiotEqs_iff_rough (α : SmoothForm I M ℝ 1) (β : SmoothForm I M ℝ 2)
    (c' c'' : ℝ) :
    HasContactVessiotEqs α β c' c'' ↔
      mextDeriv α.1 = c' • β.1 ∧ mextDeriv β.1 = c'' • (SmoothForm.wedge α β).1 := by
  simp only [hasContactVessiotEqs_iff, Subtype.ext_iff, mextDerivₗ_apply,
    Submodule.coe_smul_of_tower]

/-- Exterior closure of the Vessiot contact-pair equations:
`0 = d(dα) = c' • dβ = (c' * c'') • (α ∧ β)`. -/
theorem HasContactVessiotEqs.mextDeriv_mextDeriv_eq_smul {α : SmoothForm I M ℝ 1}
    {β : SmoothForm I M ℝ 2} {c' c'' : ℝ} (h : HasContactVessiotEqs α β c' c'') :
    (0 : SmoothForm I M ℝ 3) = (c' * c'') • SmoothForm.wedge α β := by
  have h0 : mextDerivₗ I 2 (mextDerivₗ I 1 α) = 0 := by
    have hcomp := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I (M := M) (F := ℝ) 1) α
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hcomp
  rw [← h0, h.1, map_smul, h.2, smul_smul]

/-- Pointwise exterior closure identity: `(c' * c'') • (α ∧ β)_x = 0` at every `x : M`. -/
theorem HasContactVessiotEqs.smul_wedge_eq_zero {α : SmoothForm I M ℝ 1}
    {β : SmoothForm I M ℝ 2} {c' c'' : ℝ} (h : HasContactVessiotEqs α β c' c'') (x : M) :
    (c' * c'') • (SmoothForm.wedge α β).1 x = 0 := by
  have h0 := congrArg (fun η : SmoothForm I M ℝ 3 ↦ η.1 x) h.mextDeriv_mextDeriv_eq_smul.symm
  simpa only [Submodule.coe_smul_of_tower, Pi.smul_apply, Submodule.coe_zero, Pi.zero_apply]
    using h0

/-- **Quadratic Jacobi relation for contact Vessiot structure constants**: if `(α, β)` satisfies
`dα = c' β` and `dβ = c'' (α ∧ β)` and `α ∧ β` does not vanish at some point `x : M`, then
`c' * c'' = 0`. -/
theorem HasContactVessiotEqs.mul_eq_zero {α : SmoothForm I M ℝ 1}
    {β : SmoothForm I M ℝ 2} {c' c'' : ℝ} (h : HasContactVessiotEqs α β c' c'')
    {x : M} (hvol : (SmoothForm.wedge α β).1 x ≠ 0) :
    c' * c'' = 0 :=
  (smul_eq_zero.mp (h.smul_wedge_eq_zero x)).resolve_right hvol

/-- Under the nondegeneracy condition `(α ∧ β)_x ≠ 0`, at least one of the two Vessiot structure
constants must vanish: `c' = 0 ∨ c'' = 0`. -/
theorem HasContactVessiotEqs.eq_zero_or_eq_zero {α : SmoothForm I M ℝ 1}
    {β : SmoothForm I M ℝ 2} {c' c'' : ℝ} (h : HasContactVessiotEqs α β c' c'')
    {x : M} (hvol : (SmoothForm.wedge α β).1 x ≠ 0) :
    c' = 0 ∨ c'' = 0 :=
  _root_.mul_eq_zero.mp (h.mul_eq_zero hvol)

end GeneralManifold

/-! ### Model 3D contact form, exterior derivative, volume form, and unimodularity -/

section ModelContact3D

/-- Coordinate-swap linear equivalence `(x¹, x², x³) ↦ (x³, x², x¹)` on `ℝ × ℝ × ℝ`. -/
private def swapCoordsCLE : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (p.2.2, p.2.1, p.1)
      invFun := fun p ↦ (p.2.2, p.2.1, p.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Smooth diffeomorphism `(x¹, x², x³) ↦ (x³, x², x¹)` relating Pommaret's contact form
`dx¹ - x³ dx²` to `TauCeti.standardContactForm` (`dz - x dy`). -/
def swapCoordsDiffeomorph : (ℝ × ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ × ℝ) where
  toEquiv := swapCoordsCLE.toEquiv
  contMDiff_toFun := swapCoordsCLE.contDiff.contMDiff
  contMDiff_invFun := swapCoordsCLE.symm.contDiff.contMDiff

private theorem swapCoordsDiffeomorph_apply (p : ℝ × ℝ × ℝ) :
    swapCoordsDiffeomorph p = (p.2.2, p.2.1, p.1) := rfl

private theorem mfderiv_swapCoordsDiffeomorph (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) swapCoordsDiffeomorph p v = (v.2.2, v.2.1, v.1) := by
  have h : (swapCoordsDiffeomorph : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) = swapCoordsCLE := rfl
  rw [mfderiv_eq_fderiv, h, swapCoordsCLE.fderiv]
  rfl

/-- The model 3D contact `1`-form `α = dx¹ - x³ dx²` on `ℝ³ = ℝ × ℝ × ℝ`, constructed as the
pullback of `TauCeti.standardContactForm` along `(x¹, x², x³) ↦ (x³, x², x¹)`. -/
def pommaretContactForm : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  SmoothForm.mpullback swapCoordsDiffeomorph swapCoordsDiffeomorph.contMDiff standardContactForm

/-- Definitional unfolding of `pommaretContactForm`. -/
theorem pommaretContactForm_def :
    pommaretContactForm =
      SmoothForm.mpullback swapCoordsDiffeomorph swapCoordsDiffeomorph.contMDiff
        standardContactForm := by
  rfl

/-- Evaluation formula for `pommaretContactForm`: `α_x(v) = v¹ - x³ v²`. -/
@[simp]
theorem pommaretContactForm_apply (x : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    pommaretContactForm.1 x ![v] = v.1 - x.2.2 * v.2.1 := by
  rw [pommaretContactForm_def, SmoothForm.mpullback_apply]
  have hv : (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) swapCoordsDiffeomorph x (![v] i)) =
      ![(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) swapCoordsDiffeomorph x v)] := by
    funext i; fin_cases i; rfl
  rw [hv, standardContactForm_apply, mfderiv_swapCoordsDiffeomorph, swapCoordsDiffeomorph_apply]

/-- The model form `α = dx¹ - x³ dx²` is a contact form on `ℝ³`. -/
theorem isContactForm_pommaretContactForm : pommaretContactForm.IsContactForm := by
  rw [pommaretContactForm_def, Diffeomorph.isContactForm_mpullback_iff]
  exact isContactForm_standardContactForm

/-- The exterior derivative `β = dα = dx² ∧ dx³` of the model 3D contact form. -/
def pommaretContactDeriv : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 2 :=
  mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 pommaretContactForm

/-- Definitional unfolding of `pommaretContactDeriv`. -/
theorem pommaretContactDeriv_def :
    pommaretContactDeriv = mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 pommaretContactForm := by
  rfl

/-- Evaluation formula for `β = dα = dx² ∧ dx³`: `β_x(v, w) = v² w³ - v³ w²`. -/
@[simp]
theorem pommaretContactDeriv_apply (x : ℝ × ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    pommaretContactDeriv.1 x ![v, w] = v.2.1 * w.2.2 - v.2.2 * w.2.1 := by
  rw [pommaretContactDeriv_def, pommaretContactForm_def, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.mpullback_apply, mextDerivₗ_apply]
  have hvw : (fun i : Fin 2 ↦
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) swapCoordsDiffeomorph x (![v, w] i)) =
      ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) swapCoordsDiffeomorph x v,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) swapCoordsDiffeomorph x w] := by
    funext i; fin_cases i <;> rfl
  rw [hvw, mextDeriv_standardContactForm_apply, mfderiv_swapCoordsDiffeomorph,
    mfderiv_swapCoordsDiffeomorph]
  ring

/-- The exterior derivative `β = dα` is closed (`dβ = 0`). -/
theorem mextDerivₗ_pommaretContactDeriv :
    mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 2 pommaretContactDeriv = 0 := by
  rw [pommaretContactDeriv_def]
  have hcomp := LinearMap.congr_fun
    (mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) (M := ℝ × ℝ × ℝ) (F := ℝ) 1) pommaretContactForm
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hcomp

/-- The canonical contact volume `3`-form `α ∧ β = dx¹ ∧ dx² ∧ dx³` on `ℝ³`. -/
def pommaretContactVol : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 3 :=
  SmoothForm.wedge pommaretContactForm pommaretContactDeriv

/-- Definitional unfolding of `pommaretContactVol`. -/
theorem pommaretContactVol_def :
    pommaretContactVol = SmoothForm.wedge pommaretContactForm pommaretContactDeriv := by
  rfl

/-- Standard coordinate basis of `ℝ × ℝ × ℝ`. -/
def stdBasis3 : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun v ↦ ![v.1, v.2.1, v.2.2]
      invFun := fun f ↦ (f 0, f 1, f 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun f ↦ by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> rfl }

private theorem stdBasis3_zero : stdBasis3 0 = (1, 0, 0) := by
  apply stdBasis3.equivFun.injective
  funext i; fin_cases i <;> simp [stdBasis3]

private theorem stdBasis3_one : stdBasis3 1 = (0, 1, 0) := by
  apply stdBasis3.equivFun.injective
  funext i; fin_cases i <;> simp [stdBasis3]

private theorem stdBasis3_two : stdBasis3 2 = (0, 0, 1) := by
  apply stdBasis3.equivFun.injective
  funext i; fin_cases i <;> simp [stdBasis3]

private theorem stdBasis3_eq_vec :
    (⇑stdBasis3 : Fin 3 → ℝ × ℝ × ℝ) = ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] := by
  funext i
  fin_cases i
  · exact stdBasis3_zero
  · exact stdBasis3_one
  · exact stdBasis3_two

/-- Explicit formula for the wedge of a `1`-form and a `2`-form evaluated on three tangent vectors:
`(α ∧ β)_x(v₀, v₁, v₂) = α(v₀) β(v₁, v₂) - α(v₁) β(v₀, v₂) + α(v₂) β(v₀, v₁)`. -/
theorem wedge_one_two_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (α : SmoothForm I M ℝ 1) (β : SmoothForm I M ℝ 2) (x : M)
    (v₀ v₁ v₂ : TangentSpace I x) :
    (SmoothForm.wedge α β).1 x ![v₀, v₁, v₂] =
      α.1 x ![v₀] * β.1 x ![v₁, v₂] - α.1 x ![v₁] * β.1 x ![v₀, v₂] +
        α.1 x ![v₂] * β.1 x ![v₀, v₁] := by
  rw [SmoothForm.wedge_apply]
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 2)))) =
      {1, Equiv.swap (1 : Fin (1 + 2)) 2, Equiv.swap (0 : Fin (1 + 2)) 1,
        Equiv.swap (0 : Fin (1 + 2)) 1 * Equiv.swap (1 : Fin (1 + 2)) 2,
        Equiv.swap (0 : Fin (1 + 2)) 2 * Equiv.swap (1 : Fin (1 + 2)) 2,
        Equiv.swap (0 : Fin (1 + 2)) 2} := by decide
  simp only [Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, one_mul,
    smul_eq_mul, Units.smul_def, zsmul_eq_mul]
  rw [hperm]
  have hsum : ∀ f : Equiv.Perm (Fin (1 + 2)) → ℝ,
      ∑ σ ∈ ({1, Equiv.swap (1 : Fin (1 + 2)) 2, Equiv.swap (0 : Fin (1 + 2)) 1,
        Equiv.swap (0 : Fin (1 + 2)) 1 * Equiv.swap (1 : Fin (1 + 2)) 2,
        Equiv.swap (0 : Fin (1 + 2)) 2 * Equiv.swap (1 : Fin (1 + 2)) 2,
        Equiv.swap (0 : Fin (1 + 2)) 2} : Finset (Equiv.Perm (Fin (1 + 2)))), f σ =
      f 1 + (f (Equiv.swap 1 2) + (f (Equiv.swap 0 1) +
        (f (Equiv.swap 0 1 * Equiv.swap 1 2) +
          (f (Equiv.swap 0 2 * Equiv.swap 1 2) + f (Equiv.swap 0 2))))) := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hsum]
  have hswap (a b : TangentSpace I x) : β.1 x ![b, a] = -β.1 x ![a, b] := by
    have h := (β.1 x).map_swap ![a, b] (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have harg : (![a, b] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![b, a] := by
      funext i; fin_cases i <;> rfl
    rw [harg] at h
    exact h
  have hs1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin (1 + 2))) : ℤ) = 1 := by decide
  have hs2 : (Equiv.Perm.sign (Equiv.swap (1 : Fin (1 + 2)) 2) : ℤ) = -1 := by decide
  have hs3 : (Equiv.Perm.sign (Equiv.swap (0 : Fin (1 + 2)) 1) : ℤ) = -1 := by decide
  have hs4 : (Equiv.Perm.sign (Equiv.swap (0 : Fin (1 + 2)) 1 *
      Equiv.swap (1 : Fin (1 + 2)) 2) : ℤ) = 1 := by decide
  have hs5 : (Equiv.Perm.sign (Equiv.swap (0 : Fin (1 + 2)) 2 *
      Equiv.swap (1 : Fin (1 + 2)) 2) : ℤ) = 1 := by decide
  have hs6 : (Equiv.Perm.sign (Equiv.swap (0 : Fin (1 + 2)) 2) : ℤ) = -1 := by decide
  have he1 : (fun i : Fin 1 ↦ ![v₀, v₁, v₂]
      ((1 : Equiv.Perm (Fin (1 + 2))) (Fin.castAdd 2 i))) = ![v₀] := by
    funext i; fin_cases i; rfl
  have hf1 : (fun j : Fin 2 ↦ ![v₀, v₁, v₂]
      ((1 : Equiv.Perm (Fin (1 + 2))) (Fin.natAdd 1 j))) = ![v₁, v₂] := by
    funext j; fin_cases j <;> rfl
  have he2 : (fun i : Fin 1 ↦ ![v₀, v₁, v₂]
      ((Equiv.swap (1 : Fin (1 + 2)) 2) (Fin.castAdd 2 i))) = ![v₀] := by
    funext i; fin_cases i; rfl
  have hf2 : (fun j : Fin 2 ↦ ![v₀, v₁, v₂]
      ((Equiv.swap (1 : Fin (1 + 2)) 2) (Fin.natAdd 1 j))) = ![v₂, v₁] := by
    funext j; fin_cases j <;> rfl
  have he3 : (fun i : Fin 1 ↦ ![v₀, v₁, v₂]
      ((Equiv.swap (0 : Fin (1 + 2)) 1) (Fin.castAdd 2 i))) = ![v₁] := by
    funext i; fin_cases i; rfl
  have hf3 : (fun j : Fin 2 ↦ ![v₀, v₁, v₂]
      ((Equiv.swap (0 : Fin (1 + 2)) 1) (Fin.natAdd 1 j))) = ![v₀, v₂] := by
    funext j; fin_cases j <;> rfl
  have he4 : (fun i : Fin 1 ↦ ![v₀, v₁, v₂]
      ((Equiv.swap (0 : Fin (1 + 2)) 1 * Equiv.swap (1 : Fin (1 + 2)) 2)
        (Fin.castAdd 2 i))) = ![v₁] := by
    funext i; fin_cases i; rfl
  have hf4 : (fun j : Fin 2 ↦ ![v₀, v₁, v₂]
      ((Equiv.swap (0 : Fin (1 + 2)) 1 * Equiv.swap (1 : Fin (1 + 2)) 2)
        (Fin.natAdd 1 j))) = ![v₂, v₀] := by
    funext j; fin_cases j <;> rfl
  have he5 : (fun i : Fin 1 ↦ ![v₀, v₁, v₂]
      ((Equiv.swap (0 : Fin (1 + 2)) 2 * Equiv.swap (1 : Fin (1 + 2)) 2)
        (Fin.castAdd 2 i))) = ![v₂] := by
    funext i; fin_cases i; rfl
  have hf5 : (fun j : Fin 2 ↦ ![v₀, v₁, v₂]
      ((Equiv.swap (0 : Fin (1 + 2)) 2 * Equiv.swap (1 : Fin (1 + 2)) 2)
        (Fin.natAdd 1 j))) = ![v₀, v₁] := by
    funext j; fin_cases j <;> rfl
  have he6 : (fun i : Fin 1 ↦ ![v₀, v₁, v₂]
      ((Equiv.swap (0 : Fin (1 + 2)) 2) (Fin.castAdd 2 i))) = ![v₂] := by
    funext i; fin_cases i; rfl
  have hf6 : (fun j : Fin 2 ↦ ![v₀, v₁, v₂]
      ((Equiv.swap (0 : Fin (1 + 2)) 2) (Fin.natAdd 1 j))) = ![v₁, v₀] := by
    funext j; fin_cases j <;> rfl
  rw [hs1, hs2, hs3, hs4, hs5, hs6, he1, hf1, he2, hf2, he3, hf3, he4, hf4, he5, hf5, he6, hf6,
    hswap v₁ v₂, hswap v₀ v₂, hswap v₀ v₁]
  push_cast
  ring

/-- On the standard coordinate basis, `α ∧ β` evaluates to `1`:
`(dx¹ ∧ dx² ∧ dx³)(e₁, e₂, e₃) = 1`. -/
@[simp]
theorem pommaretContactVol_apply_stdBasis (x : ℝ × ℝ × ℝ) :
    pommaretContactVol.1 x ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] = 1 := by
  let e₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := (1, 0, 0)
  let e₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := (0, 1, 0)
  let e₃ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := (0, 0, 1)
  change (SmoothForm.wedge pommaretContactForm pommaretContactDeriv).1 x ![e₁, e₂, e₃] = 1
  rw [wedge_one_two_apply, pommaretContactForm_apply, pommaretContactForm_apply,
    pommaretContactForm_apply, pommaretContactDeriv_apply, pommaretContactDeriv_apply,
    pommaretContactDeriv_apply]
  change (1 - x.2.2 * 0) * (1 * 1 - 0 * 0) - (0 - x.2.2 * 1) * (0 * 1 - 0 * 0) +
      (0 - x.2.2 * 0) * (0 * 0 - 0 * 1) = 1
  ring

/-- The contact volume form `α ∧ β` equals the standard determinant `dx¹ ∧ dx² ∧ dx³` on `ℝ³`:
`(α ∧ β)_x(v₀, v₁, v₂) = det[v₀, v₁, v₂]`. -/
theorem pommaretContactVol_apply (x : ℝ × ℝ × ℝ) (v : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    pommaretContactVol.1 x v = stdBasis3.det v := by
  let η : (ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℝ := pommaretContactVol.1 x
  have h := ContinuousAlternatingMap.apply_eq_det_mul η stdBasis3 v
  have h1 : η stdBasis3 = 1 := by
    rw [stdBasis3_eq_vec]
    exact pommaretContactVol_apply_stdBasis x
  change η v = stdBasis3.det v
  rw [h, h1, mul_one]

/-- The contact volume form `α ∧ β` is nonvanishing at every point `x ∈ ℝ³`. -/
theorem pommaretContactVol_ne_zero (x : ℝ × ℝ × ℝ) : pommaretContactVol.1 x ≠ 0 := by
  intro h
  have h1 := pommaretContactVol_apply_stdBasis x
  rw [h] at h1
  norm_num at h1

/-- Any smooth map preserving `α = dx¹ - x³ dx²` automatically preserves `β = dα = dx² ∧ dx³`. -/
theorem mpullback_pommaretContactDeriv_of_mpullback_eq {f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f)
    (hα : SmoothForm.mpullback f hf pommaretContactForm = pommaretContactForm) :
    SmoothForm.mpullback f hf pommaretContactDeriv = pommaretContactDeriv := by
  rw [pommaretContactDeriv_def, ← SmoothForm.mextDerivₗ_mpullback f hf 1 pommaretContactForm, hα]

/-- Any smooth map preserving `α = dx¹ - x³ dx²` automatically preserves the volume form
`α ∧ β = dx¹ ∧ dx² ∧ dx³`. -/
theorem mpullback_pommaretContactVol_of_mpullback_eq {f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f)
    (hα : SmoothForm.mpullback f hf pommaretContactForm = pommaretContactForm) :
    SmoothForm.mpullback f hf pommaretContactVol = pommaretContactVol := by
  rw [pommaretContactVol_def]
  rw [SmoothForm.mpullback_wedge (k := 1) (l := 2) f hf pommaretContactForm pommaretContactDeriv]
  rw [hα, mpullback_pommaretContactDeriv_of_mpullback_eq hf hα]

/-- **Unimodularity for smooth self-maps preserving `α`**: any smooth map `f : ℝ³ → ℝ³` pulling
back `pommaretContactForm` to itself has Jacobian determinant `det(Df(x)) = 1` at every point. -/
theorem det_mfderiv_eq_one_of_mpullback_pommaretContactForm {f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f)
    (hα : SmoothForm.mpullback f hf pommaretContactForm = pommaretContactForm)
    (x : ℝ × ℝ × ℝ) :
    LinearMap.det (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f x).toLinearMap = 1 := by
  let b : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := stdBasis3
  have hvol := congrArg (fun η : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 3 ↦ η.1 x b)
    (mpullback_pommaretContactVol_of_mpullback_eq hf hα)
  rw [SmoothForm.mpullback_apply] at hvol
  let η : (ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℝ := pommaretContactVol.1 (f x)
  let A : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f x
  have hcomp : (η.compContinuousLinearMap A) stdBasis3 = 1 := by
    have hrhs : pommaretContactVol.1 x b = 1 := by
      change pommaretContactVol.1 x stdBasis3 = 1
      rw [stdBasis3_eq_vec]
      exact pommaretContactVol_apply_stdBasis x
    exact hvol.trans hrhs
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply_basis η stdBasis3 A] at hcomp
  have hη : η stdBasis3 = 1 := by
    rw [stdBasis3_eq_vec]
    exact pommaretContactVol_apply_stdBasis (f x)
  rw [hη, mul_one] at hcomp
  exact hcomp

/-- Every strict contactomorphism `e` of `(ℝ³, pommaretContactForm)` preserves `β = dα`. -/
theorem isStrictContactomorphism_mpullback_deriv {e : (ℝ × ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ × ℝ)}
    (he : e.IsStrictContactomorphism pommaretContactForm pommaretContactForm) :
    SmoothForm.mpullback e e.contMDiff pommaretContactDeriv = pommaretContactDeriv :=
  mpullback_pommaretContactDeriv_of_mpullback_eq e.contMDiff
    (Diffeomorph.isStrictContactomorphism_def.mp he)

/-- Every strict contactomorphism `e` of `(ℝ³, pommaretContactForm)` preserves the volume form
`α ∧ β`. -/
theorem isStrictContactomorphism_mpullback_vol {e : (ℝ × ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ × ℝ)}
    (he : e.IsStrictContactomorphism pommaretContactForm pommaretContactForm) :
    SmoothForm.mpullback e e.contMDiff pommaretContactVol = pommaretContactVol :=
  mpullback_pommaretContactVol_of_mpullback_eq e.contMDiff
    (Diffeomorph.isStrictContactomorphism_def.mp he)

/-- Every strict contactomorphism `e` of `(ℝ³, pommaretContactForm)` is unimodular:
`det(De(x)) = 1` for every `x ∈ ℝ³`. -/
theorem isStrictContactomorphism_det_mfderiv_eq_one {e : (ℝ × ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ × ℝ)}
    (he : e.IsStrictContactomorphism pommaretContactForm pommaretContactForm) (x : ℝ × ℝ × ℝ) :
    LinearMap.det (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) e x).toLinearMap = 1 :=
  det_mfderiv_eq_one_of_mpullback_pommaretContactForm e.contMDiff
    (Diffeomorph.isStrictContactomorphism_def.mp he) x

/-! ### Local 3D contact pseudogroup and unimodularity -/

/-- Auxiliary lemma for local gluing on the target of an `OpenPartialHomeomorph`: if `g` agrees
locally on its source (and its inverse on `g '' U`) with elements of `S`, then near each point of
`g.target`, `g.symm` agrees with some `h.symm` for `h ∈ S`. -/
private theorem gluing_target_eventuallyEq_contact
    {S : Set (OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))}
    {g : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}
    (hglue : ∀ x ∈ g.source, ∃ h ∈ S, ∃ U : Set (ℝ × ℝ × ℝ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ g.source ∧ U ⊆ h.source ∧
      EqOn g h U ∧ EqOn g.symm h.symm (g '' U))
    {y : ℝ × ℝ × ℝ} (hy : y ∈ g.target) :
    ∃ h ∈ S, y ∈ h.target ∧ g.symm =ᶠ[𝓝 y] h.symm := by
  obtain ⟨h, hh, U, hU_open, hxU, hUg, hUh, hgh, hgh_inv⟩ := hglue (g.symm y) (g.map_target hy)
  have hV_open : IsOpen (g '' U) := by
    rw [g.image_eq_target_inter_inv_preimage hUg]
    exact g.continuousOn_invFun.isOpen_inter_preimage g.open_target hU_open
  have hyV : y ∈ g '' U := ⟨g.symm y, hxU, g.right_inv hy⟩
  have hy_htgt : y ∈ h.target := by
    have : g (g.symm y) = h (g.symm y) := hgh hxU
    rw [g.right_inv hy] at this
    rw [this]
    exact h.map_source (hUh hxU)
  exact ⟨h, hh, hy_htgt, Filter.eventuallyEq_of_mem (hV_open.mem_nhds hyV) hgh_inv⟩

private theorem mpullback_model_congr_of_eventuallyEq
    {f g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)} {x : ℝ × ℝ × ℝ}
    (hfg : f =ᶠ[𝓝 x] g) (η : RoughForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1) :
    TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f η x =
      TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g η x := by
  have hfx : f x = g x := hfg.self_of_nhds
  have hfd : fderiv ℝ f x = fderiv ℝ g x := hfg.fderiv_eq
  ext v
  simp only [TauCeti.mpullback_apply, mfderiv_eq_fderiv, hfd]
  rw [hfx]

/-- The Lie pseudogroup of `C²` local strict contactomorphisms preserving the model 3D contact
form `α = dx¹ - x³ dx²` on `ℝ³ = ℝ × ℝ × ℝ`. -/
def contactPseudogroup3D : Manifold.Pseudogroup (ℝ × ℝ × ℝ) where
  elems := {g | ContDiffOn ℝ 2 g g.source ∧ ContDiffOn ℝ 2 g.symm g.target ∧
    (∀ x ∈ g.source,
      TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g pommaretContactForm.1 x =
        pommaretContactForm.1 x) ∧
    (∀ y ∈ g.target,
      TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g.symm pommaretContactForm.1 y =
        pommaretContactForm.1 y)}
  refl_mem := by
    refine ⟨contDiffOn_id, contDiffOn_id, ?_, ?_⟩
    · intro x _; ext v; simp
    · intro y _; ext v; simp
  symm_mem := fun h ↦ ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  trans_mem := fun {g₁ g₂} h₁ h₂ ↦ by
    refine ⟨h₂.1.comp (h₁.1.mono inter_subset_left) fun _ hx ↦ hx.2,
      h₁.2.1.comp (h₂.2.1.mono inter_subset_left) fun _ hx ↦ hx.2, ?_, ?_⟩
    · intro x hx
      have hx1 : x ∈ g₁.source := hx.1
      have hx2 : g₁ x ∈ g₂.source := hx.2
      have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g₁ x :=
        ((h₁.1.contDiffAt (g₁.open_source.mem_nhds hx1)).differentiableAt
          (by norm_num)).mdifferentiableAt
      have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g₂ (g₁ x) :=
        ((h₂.1.contDiffAt (g₂.open_source.mem_nhds hx2)).differentiableAt
          (by norm_num)).mdifferentiableAt
      ext v
      rw [TauCeti.mpullback_apply]
      have hcoe : (⇑(g₁.trans g₂) : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) = g₂ ∘ g₁ := rfl
      rw [hcoe, Function.comp_apply, mfderiv_comp x hd2 hd1]
      have h2 := congrArg
        (fun η ↦ η (fun i ↦ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g₁ x (v i)))
        (h₂.2.2.1 (g₁ x) hx2)
      have h1 := congrArg (fun η ↦ η v) (h₁.2.2.1 x hx1)
      rw [TauCeti.mpullback_apply] at h2 h1
      simpa only [ContinuousLinearMap.comp_apply] using h2.trans h1
    · intro y hy
      have hy1 : y ∈ g₂.target := hy.1
      have hy2 : g₂.symm y ∈ g₁.target := hy.2
      have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g₂.symm y :=
        ((h₂.2.1.contDiffAt (g₂.open_target.mem_nhds hy1)).differentiableAt
          (by norm_num)).mdifferentiableAt
      have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g₁.symm (g₂.symm y) :=
        ((h₁.2.1.contDiffAt (g₁.open_target.mem_nhds hy2)).differentiableAt
          (by norm_num)).mdifferentiableAt
      ext v
      rw [TauCeti.mpullback_apply]
      have hcoe : (⇑(g₁.trans g₂).symm : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) = g₁.symm ∘ g₂.symm := rfl
      rw [hcoe, Function.comp_apply, mfderiv_comp y hd1 hd2]
      have h1 := congrArg
        (fun η ↦ η (fun i ↦ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g₂.symm y (v i)))
        (h₁.2.2.2 (g₂.symm y) hy2)
      have h2 := congrArg (fun η ↦ η v) (h₂.2.2.2 y hy1)
      rw [TauCeti.mpullback_apply] at h1 h2
      simpa only [ContinuousLinearMap.comp_apply] using h1.trans h2
  restr_mem := fun {g} hg U _ ↦
    ⟨hg.1.mono inter_subset_left, hg.2.1.mono fun _ hy ↦ hy.1,
     fun x hx ↦ hg.2.2.1 x hx.1, fun y hy ↦ hg.2.2.2 y hy.1⟩
  gluing_mem := fun g hglue ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
      exact ((hh.1.contDiffAt (h.open_source.mem_nhds (hU_h hxU))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh)).contDiffWithinAt
    · intro y hy
      obtain ⟨h, hh, hy_htgt, heq⟩ := gluing_target_eventuallyEq_contact hglue hy
      exact ((hh.2.1.contDiffAt (h.open_target.mem_nhds hy_htgt)).congr_of_eventuallyEq
        heq).contDiffWithinAt
    · intro x hx
      obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
      have hev : g =ᶠ[𝓝 x] h := Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh
      rw [mpullback_model_congr_of_eventuallyEq hev]
      exact hh.2.2.1 x (hU_h hxU)
    · intro y hy
      obtain ⟨h, hh, hy_htgt, heq⟩ := gluing_target_eventuallyEq_contact hglue hy
      rw [mpullback_model_congr_of_eventuallyEq heq]
      exact hh.2.2.2 y hy_htgt

/-- Every element `g ∈ contactPseudogroup3D` preserves `β = dα = dx² ∧ dx³` on its source. -/
theorem contactPseudogroup3D_mpullback_deriv {g : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}
    (hg : g ∈ contactPseudogroup3D.elems) {x : ℝ × ℝ × ℝ} (hx : x ∈ g.source) :
    TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g pommaretContactDeriv.1 x =
      pommaretContactDeriv.1 x := by
  have hgc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 2 g x :=
    (hg.1.contDiffAt (g.open_source.mem_nhds hx)).contMDiffAt
  have hαc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ)
      (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ Bundle.TotalSpace.mk' ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) y (pommaretContactForm.1 y))
      (g x) :=
    (pommaretContactForm.contMDiff.of_le (by simp)).contMDiffAt
  rw [pommaretContactDeriv_def, mextDerivₗ_apply, mpullback_mextDeriv_at hgc hαc]
  exact mextDeriv_congr_of_eventuallyEq
    (Filter.eventually_of_mem (g.open_source.mem_nhds hx) hg.2.2.1)

/-- Every element `g ∈ contactPseudogroup3D` preserves the volume form `α ∧ β` on its source. -/
theorem contactPseudogroup3D_mpullback_vol {g : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}
    (hg : g ∈ contactPseudogroup3D.elems) {x : ℝ × ℝ × ℝ} (hx : x ∈ g.source) :
    TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g pommaretContactVol.1 x =
      pommaretContactVol.1 x := by
  rw [pommaretContactVol_def, SmoothForm.coe_wedge, TauCeti.mpullback_wedge]
  ext v
  simp only [RoughForm.wedge_apply, hg.2.2.1 x hx, contactPseudogroup3D_mpullback_deriv hg hx]

/-- **Unimodularity of the 3D contact Lie pseudogroup**: every local transformation
`g ∈ contactPseudogroup3D` satisfies `det(Dg(x)) = 1` for all `x ∈ g.source`. -/
theorem contactPseudogroup3D_det_fderiv_eq_one {g : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}
    (hg : g ∈ contactPseudogroup3D.elems) {x : ℝ × ℝ × ℝ} (hx : x ∈ g.source) :
    LinearMap.det (fderiv ℝ g x).toLinearMap = 1 := by
  let b : Fin 3 → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := stdBasis3
  have hvol := congrArg (fun η ↦ η b) (contactPseudogroup3D_mpullback_vol hg hx)
  rw [TauCeti.mpullback_apply] at hvol
  let η : (ℝ × ℝ × ℝ) [⋀^Fin 3]→L[ℝ] ℝ := pommaretContactVol.1 (g x)
  let A : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g x
  have hcomp : (η.compContinuousLinearMap A) stdBasis3 = 1 := by
    have hrhs : pommaretContactVol.1 x b = 1 := by
      change pommaretContactVol.1 x stdBasis3 = 1
      rw [stdBasis3_eq_vec]
      exact pommaretContactVol_apply_stdBasis x
    exact hvol.trans hrhs
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply_basis η stdBasis3 A] at hcomp
  have hη : η stdBasis3 = 1 := by
    rw [stdBasis3_eq_vec]
    exact pommaretContactVol_apply_stdBasis (g x)
  rw [hη, mul_one] at hcomp
  have hA : A = fderiv ℝ g x := mfderiv_eq_fderiv
  rw [hA] at hcomp
  exact hcomp

end ModelContact3D

/-! ### Non-vacuity witnesses for both branches of `c' * c'' = 0` -/

section BranchWitnesses

/-- Branch 1 (`c' ≠ 0, c'' = 0`): rescaling `β` to `(c')⁻¹ • pommaretContactDeriv` realizes
`HasContactVessiotEqs pommaretContactForm (c'⁻¹ • pommaretContactDeriv) c' 0` with everywhere
nonvanishing volume form. -/
theorem hasContactVessiotEqs_branch_left {c' : ℝ} (hc' : c' ≠ 0) :
    HasContactVessiotEqs pommaretContactForm (c'⁻¹ • pommaretContactDeriv) c' 0 ∧
      ∀ x : ℝ × ℝ × ℝ,
        (SmoothForm.wedge pommaretContactForm (c'⁻¹ • pommaretContactDeriv)).1 x ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hc', one_smul, pommaretContactDeriv_def]
  · rw [map_smul, mextDerivₗ_pommaretContactDeriv, smul_zero, zero_smul]
  · intro x h0
    have h1 : c'⁻¹ • pommaretContactVol.1 x = 0 := by
      simpa only [map_smul, pommaretContactVol_def, Submodule.coe_smul_of_tower,
        Pi.smul_apply] using h0
    exact pommaretContactVol_ne_zero x ((smul_eq_zero.mp h1).resolve_left (inv_ne_zero hc'))

/-- The canonical contact pair `(pommaretContactForm, pommaretContactDeriv)` satisfies the
Vessiot structure equations with constants `(1, 0)`. -/
theorem hasContactVessiotEqs_pommaret :
    HasContactVessiotEqs pommaretContactForm pommaretContactDeriv 1 0 := by
  simpa only [inv_one, one_smul] using (hasContactVessiotEqs_branch_left one_ne_zero).1

/-- Constant coordinate `1`-form `dx¹` on `ℝ × ℝ × ℝ`. -/
private def coordDx1Alt : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))

private theorem coordDx1Alt_apply (u : Fin 1 → ℝ × ℝ × ℝ) : coordDx1Alt u = (u 0).1 :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ..

/-- The smooth coordinate `1`-form `dx¹` on `ℝ³ = ℝ × ℝ × ℝ`. -/
def coordDx1Form : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  SmoothForm.const coordDx1Alt

/-- Evaluation formula for `coordDx1Form`: `(dx¹)_x(v) = v¹`. -/
@[simp]
theorem coordDx1Form_apply (x : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    coordDx1Form.1 x ![v] = v.1 := by
  simp only [coordDx1Form, SmoothForm.const_apply]
  rw [coordDx1Alt_apply]
  simp only [Matrix.cons_val_zero, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ)]

/-- `dx¹` is closed: `d(dx¹) = 0`. -/
theorem mextDerivₗ_coordDx1Form : mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 coordDx1Form = 0 :=
  (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero coordDx1Form).mp
    (SmoothForm.isClosed_const coordDx1Alt)

/-- The smooth `2`-form `e^(c'' x¹) dx² ∧ dx³` on `ℝ³ = ℝ × ℝ × ℝ`, used to realize the second
branch `(c', c'') = (0, c'')` of the quadratic Vessiot relation. -/
def expCoordDerivForm (c'' : ℝ) : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 2 :=
  ⟨fun x ↦ Real.exp (c'' * x.1) • pommaretContactDeriv.1 x,
    (pommaretContactDeriv.isSmoothForm.fun_smul
      ((contDiff_const.mul contDiff_fst).exp.contMDiff)).mem_smoothBundleForms⟩

/-- Evaluation formula for `expCoordDerivForm c''`:
`(e^(c'' x¹) dx² ∧ dx³)_x(v, w) = e^(c'' x¹) (v² w³ - v³ w²)`. -/
@[simp]
theorem expCoordDerivForm_apply (c'' : ℝ) (x : ℝ × ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    (expCoordDerivForm c'').1 x ![v, w] =
      Real.exp (c'' * x.1) * (v.2.1 * w.2.2 - v.2.2 * w.2.1) := by
  change (Real.exp (c'' * x.1) • pommaretContactDeriv.1 x) ![v, w] = _
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, pommaretContactDeriv_apply]

/-- Derivative of `x ↦ e^(c'' x¹)` as a `1`-form: `d(e^(c'' x¹)) = c'' e^(c'' x¹) dx¹`. -/
private theorem mextDeriv_exp_fst_apply (c'' : ℝ) (x : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ × ℝ) fun y : ℝ × ℝ × ℝ ↦ Real.exp (c'' * y.1))
      x ![v] = c'' * Real.exp (c'' * x.1) * v.1 := by
  rw [mextDeriv_ofFunction_apply, mfderiv_eq_fderiv]
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ c'' * y.1)
      (c'' • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).const_mul c''
  have h2 := h1.exp
  rw [h2.fderiv]
  let w : ℝ × ℝ × ℝ := v
  change (Real.exp (c'' * x.1) • (c'' • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) w =
    c'' * Real.exp (c'' * x.1) * w.1
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul]
  ring

/-- The exterior derivative of `expCoordDerivForm c''` satisfies
`d(e^(c'' x¹) dx² ∧ dx³) = c'' • (dx¹ ∧ e^(c'' x¹) dx² ∧ dx³)`. -/
theorem mextDerivₗ_expCoordDerivForm (c'' : ℝ) :
    mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 2 (expCoordDerivForm c'') =
      c'' • SmoothForm.wedge coordDx1Form (expCoordDerivForm c'') := by
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [mextDerivₗ_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hv : v = ![v 0, v 1, v 2] := by
    funext i; fin_cases i <;> rfl
  rw [hv]
  change mextDeriv (fun y : ℝ × ℝ × ℝ ↦ Real.exp (c'' * y.1) • pommaretContactDeriv.1 y)
    x ![v 0, v 1, v 2] = _
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun y : ℝ × ℝ × ℝ ↦ Real.exp (c'' * y.1)) x :=
    ((contDiff_const.mul contDiff_fst).exp.contMDiff.contMDiffAt).mdifferentiableAt one_ne_zero
  rw [mextDeriv_fun_smul hf (pommaretContactDeriv.mdifferentiableAt x)]
  have hdβ : mextDeriv pommaretContactDeriv.1 = 0 := by
    have h0 := congrArg Subtype.val mextDerivₗ_pommaretContactDeriv
    simpa only [mextDerivₗ_apply, Submodule.coe_zero] using h0
  rw [hdβ, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero, add_zero]
  have hcast : (![v 0, v 1, v 2] ∘ Fin.cast (show 0 + 1 + 2 = 2 + 1 by omega) :
      Fin (0 + 1 + 2) → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) = ![v 0, v 1, v 2] := by
    funext i; fin_cases i <;> rfl
  rw [hcast]
  let f₀ : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y : ℝ × ℝ × ℝ ↦ Real.exp (c'' * y.1), (contDiff_const.mul contDiff_fst).exp.contMDiff⟩
  let df : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
    mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 0 (SmoothForm.ofFunction f₀)
  have hdf_coe : df.1 =
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ × ℝ)
        fun y : ℝ × ℝ × ℝ ↦ Real.exp (c'' * y.1)) := by
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
    rfl
  rw [← hdf_coe, ← SmoothForm.coe_wedge, wedge_one_two_apply, wedge_one_two_apply]
  simp only [hdf_coe, mextDeriv_exp_fst_apply, coordDx1Form_apply, expCoordDerivForm_apply,
    pommaretContactDeriv_apply]
  ring

/-- Branch 2 (`c' = 0`, arbitrary `c'' ∈ ℝ`): `(dx¹, e^(c'' x¹) dx² ∧ dx³)` realizes
`HasContactVessiotEqs coordDx1Form (expCoordDerivForm c'') 0 c''` with everywhere nonvanishing
volume form `e^(c'' x¹) dx¹ ∧ dx² ∧ dx³`. -/
theorem hasContactVessiotEqs_branch_right (c'' : ℝ) :
    HasContactVessiotEqs coordDx1Form (expCoordDerivForm c'') 0 c'' ∧
      ∀ x : ℝ × ℝ × ℝ,
        (SmoothForm.wedge coordDx1Form (expCoordDerivForm c'')).1 x ≠ 0 := by
  refine ⟨⟨?_, mextDerivₗ_expCoordDerivForm c''⟩, ?_⟩
  · rw [mextDerivₗ_coordDx1Form, zero_smul]
  · intro x h0
    let e₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := (1, 0, 0)
    let e₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := (0, 1, 0)
    let e₃ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := (0, 0, 1)
    have hval := congrArg (fun η ↦ η ![e₁, e₂, e₃]) h0
    rw [wedge_one_two_apply] at hval
    simp only [coordDx1Form_apply, expCoordDerivForm_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply] at hval
    have hval' : 1 * (Real.exp (c'' * x.1) * (1 * 1 - 0 * 0)) -
        0 * (Real.exp (c'' * x.1) * (0 * 1 - 0 * 0)) +
        0 * (Real.exp (c'' * x.1) * (0 * 0 - 0 * 1)) = 0 := hval
    have hexp : Real.exp (c'' * x.1) = 0 := by linarith
    exact Real.exp_ne_zero _ hexp

/-- **Exactness of the quadratic Jacobi locus $c' c'' = 0$**: a pair of real constants `(c', c'')`
is realized by a smooth pair `(α, β)` on `ℝ³` satisfying `HasContactVessiotEqs α β c' c''` with
nonvanishing `α ∧ β` at some point if and only if `c' * c'' = 0`. -/
theorem exists_nondegenerate_hasContactVessiotEqs_iff (c' c'' : ℝ) :
    (∃ (α : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1)
       (β : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 2),
        HasContactVessiotEqs α β c' c'' ∧ ∃ x, (SmoothForm.wedge α β).1 x ≠ 0) ↔
      c' * c'' = 0 := by
  constructor
  · rintro ⟨α, β, h, x, hx⟩
    exact h.mul_eq_zero hx
  · intro hmul
    rcases _root_.mul_eq_zero.mp hmul with rfl | rfl
    · obtain ⟨hEq, hvol⟩ := hasContactVessiotEqs_branch_right c''
      exact ⟨coordDx1Form, expCoordDerivForm c'', hEq, (0, 0, 0), hvol (0, 0, 0)⟩
    · by_cases hc' : c' = 0
      · subst hc'
        obtain ⟨hEq, hvol⟩ := hasContactVessiotEqs_branch_right 0
        exact ⟨coordDx1Form, expCoordDerivForm 0, hEq, (0, 0, 0), hvol (0, 0, 0)⟩
      · obtain ⟨hEq, hvol⟩ := hasContactVessiotEqs_branch_left hc'
        exact ⟨pommaretContactForm, c'⁻¹ • pommaretContactDeriv, hEq, (0, 0, 0), hvol (0, 0, 0)⟩

end BranchWitnesses

end Papers.arxiv_2105_15126

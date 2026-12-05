module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Papers.arxiv_2103_12172.CauchyKovalevskayaJets

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Segment

/-!
# Equation-Based Four-Sided Square Boundary Extension Operator

This module formalizes the four-sided square equation-based boundary extension operator
`extOp` ($\mathbf{Ex}$) for the two-dimensional Helmholtz equation $(\Delta + k^2) u = f$ under
standard Lean axioms:

1. **Four-sided square extension operator and affine decomposition**:
   square-side geometry (`extSideNormal`, `extSideTangent`, `extSideOrigin`, `extSideFootpoint`,
   `extSideSignedDist`, `extSideTangentParam`) on `Fin 4` (`0 = bottom, 1 = right, 2 = top,
   3 = left`), the discrete boundary extension operator `extOp` together with its homogeneous part
   `extOpHom` and inhomogeneous part `extOpInhom`, the affine splitting `extOp = extOpHom +
   extOpInhom`, `ℂ`-linearity and bundled `LinearMap`s (`extOpHomLinearMap`,
   `extOpInhomLinearMap`), and translation invariance of `extOpHom`.
2. **Fifth-order boundary extension accuracy**:
   pointwise `(M₅ / 120) * |ρ(q)| ^ 5` error bounds and $\mathcal{O}(h^5)$ convergence as
   $h \to 0^+$ when `extOp` is applied to the exact Cauchy trace `squareCauchyTrace` of any `C⁵`
   Helmholtz solution at grid boundary nodes within distance $C h$ of the continuous boundary.

## Main declarations

* `Papers.arxiv_2103_12172.extSideNormal`, `Papers.arxiv_2103_12172.extSideTangent`,
  `Papers.arxiv_2103_12172.extSideFootpoint`, `Papers.arxiv_2103_12172.extSideSignedDist`,
  `Papers.arxiv_2103_12172.extOp`, `Papers.arxiv_2103_12172.extOpHom`,
  `Papers.arxiv_2103_12172.extOpInhom`, `Papers.arxiv_2103_12172.extOpHomLinearMap`,
  `Papers.arxiv_2103_12172.extOpInhomLinearMap`,
  `Papers.arxiv_2103_12172.extOp_eq_extOpHom_add_extOpInhom`,
  `Papers.arxiv_2103_12172.extOpHom_translate`:
  four-sided square extension operators, affine decomposition, `ℂ`-linearity, and translation
  invariance of the homogeneous part.
* `Papers.arxiv_2103_12172.squareCauchyTrace`, `Papers.arxiv_2103_12172.extOp_error_bound`,
  `Papers.arxiv_2103_12172.extOp_error_bound_of_convex`,
  `Papers.arxiv_2103_12172.extOp_error_isBigO`:
  exact four-side Cauchy trace, `(M₅ / 120) * |ρ(q)| ^ 5` accuracy bound, and $\mathcal{O}(h^5)$
  asymptotic accuracy as $h \to 0^+$.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  * `` (lines 613--626):
    * `` (lines 613--623): discrete boundary sampling and affine
      splitting $\mathbf{Ex} = \mathbf{Ex}^{(H)} + \mathbf{Ex}^{(I)}$.
    * Line 625: fifth-order accuracy $\mathcal{O}(h^5)$ at grid boundary nodes $\gamma$ for exact
      Cauchy data of a Helmholtz solution.
  * `` (lines 653--662) and `` (lines 890--891):
    four-side boundary indexing and translation invariance of $Q^{(i,*,*)}$ across congruent square
    subdomains sharing wavenumber $k$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Asymptotics ContDiff InnerProductSpace Laplacian Topology

namespace Papers.arxiv_2103_12172

private lemma inner_e₁_e₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
  rw [e₁_def, EuclideanSpace.inner_single_left]
  simp

/-! ### 3. Four-Sided Square Extension Operator and Affine Splitting -/

/-- Outward unit normal vector of side `s : Fin 4` of an axis-aligned square (`0 = bottom`,
`1 = right`, `2 = top`, `3 = left`). -/
noncomputable def extSideNormal (s : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match s with
  | ⟨0, _⟩ => -e₂
  | ⟨1, _⟩ => e₁
  | ⟨2, _⟩ => e₂
  | ⟨3, _⟩ => -e₁

/-- Definitional unfolding of `extSideNormal`. -/
theorem extSideNormal_def (s : Fin 4) :
    extSideNormal s =
      match s with
      | ⟨0, _⟩ => -e₂
      | ⟨1, _⟩ => e₁
      | ⟨2, _⟩ => e₂
      | ⟨3, _⟩ => -e₁ :=
  rfl

/-- Positive coordinate unit tangent vector of side `s : Fin 4` of an axis-aligned square
(`e₁` on horizontal sides `0, 2`; `e₂` on vertical sides `1, 3`). -/
noncomputable def extSideTangent (s : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match s with
  | ⟨0, _⟩ => e₁
  | ⟨1, _⟩ => e₂
  | ⟨2, _⟩ => e₁
  | ⟨3, _⟩ => e₂

/-- Definitional unfolding of `extSideTangent`. -/
theorem extSideTangent_def (s : Fin 4) :
    extSideTangent s =
      match s with
      | ⟨0, _⟩ => e₁
      | ⟨1, _⟩ => e₂
      | ⟨2, _⟩ => e₁
      | ⟨3, _⟩ => e₂ :=
  rfl

/-- Unit Euclidean norm of `extSideNormal s` for every `s : Fin 4`. -/
@[simp, grind =]
theorem norm_extSideNormal (s : Fin 4) : ‖extSideNormal s‖ = 1 := by
  fin_cases s <;> simp [extSideNormal_def]

/-- Unit Euclidean norm of `extSideTangent s` for every `s : Fin 4`. -/
@[simp, grind =]
theorem norm_extSideTangent (s : Fin 4) : ‖extSideTangent s‖ = 1 := by
  fin_cases s <;> simp [extSideTangent_def]

/-- Orthogonality `⟪extSideNormal s, extSideTangent s⟫_ℝ = 0` on every square side `s : Fin 4`. -/
@[simp, grind =]
theorem inner_extSideNormal_extSideTangent (s : Fin 4) :
    ⟪extSideNormal s, extSideTangent s⟫_ℝ = 0 := by
  fin_cases s <;> simp [extSideNormal_def, extSideTangent_def, real_inner_comm, inner_e₁_e₂]

/-- Midpoint `center + halfSide • extSideNormal s` of side `s : Fin 4` of the square with center
`center` and half-side length `halfSide`. -/
noncomputable def extSideOrigin (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (s : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  center + halfSide • extSideNormal s

/-- Definitional unfolding of `extSideOrigin`. -/
theorem extSideOrigin_def (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ) (s : Fin 4) :
    extSideOrigin center halfSide s = center + halfSide • extSideNormal s :=
  rfl

/-- Tangential coordinate `⟪p - center, extSideTangent s⟫_ℝ` of a point `p` along side `s : Fin 4`
relative to the side midpoint. -/
noncomputable def extSideTangentParam (center : EuclideanSpace ℝ (Fin 2)) (s : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪p - center, extSideTangent s⟫_ℝ

/-- Definitional unfolding of `extSideTangentParam`. -/
theorem extSideTangentParam_def (center : EuclideanSpace ℝ (Fin 2)) (s : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    extSideTangentParam center s p = ⟪p - center, extSideTangent s⟫_ℝ :=
  rfl

/-- Signed outward normal distance `⟪p - extSideOrigin center halfSide s, extSideNormal s⟫_ℝ` from
`p` to the line of side `s : Fin 4`. -/
noncomputable def extSideSignedDist (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ) (s : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪p - center, extSideNormal s⟫_ℝ - halfSide

/-- Definitional unfolding of `extSideSignedDist`. -/
theorem extSideSignedDist_def (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ) (s : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    extSideSignedDist center halfSide s p = ⟪p - center, extSideNormal s⟫_ℝ - halfSide :=
  rfl

/-- Orthogonal projection footpoint `p_Γ` of `p` onto the line containing side `s : Fin 4`. -/
noncomputable def extSideFootpoint (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ) (s : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  extSideOrigin center halfSide s + (extSideTangentParam center s p) • extSideTangent s

/-- Definitional unfolding of `extSideFootpoint`. -/
theorem extSideFootpoint_def (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ) (s : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    extSideFootpoint center halfSide s p =
      extSideOrigin center halfSide s + (extSideTangentParam center s p) • extSideTangent s :=
  rfl

/-- Agreement between `⟪p - extSideOrigin center halfSide s, extSideTangent s⟫_ℝ` and
`extSideTangentParam center s p`. -/
@[simp, grind =]
theorem inner_sub_extSideOrigin_tangent (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (s : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p - extSideOrigin center halfSide s, extSideTangent s⟫_ℝ = extSideTangentParam center s p := by
  have hsub : p - extSideOrigin center halfSide s = (p - center) - halfSide • extSideNormal s := by
    rw [extSideOrigin_def]; abel
  rw [hsub, inner_sub_left, real_inner_smul_left, inner_extSideNormal_extSideTangent, mul_zero,
    sub_zero, extSideTangentParam_def]

/-- Agreement between `⟪p - extSideOrigin center halfSide s, extSideNormal s⟫_ℝ` and
`extSideSignedDist center halfSide s p`. -/
@[simp, grind =]
theorem inner_sub_extSideOrigin_normal (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (s : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p - extSideOrigin center halfSide s, extSideNormal s⟫_ℝ =
      extSideSignedDist center halfSide s p := by
  have hsub : p - extSideOrigin center halfSide s = (p - center) - halfSide • extSideNormal s := by
    rw [extSideOrigin_def]; abel
  rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_extSideNormal,
    one_pow, mul_one, extSideSignedDist_def]

/-- Orthogonal reconstruction `extSideFootpoint + ρ • extSideNormal = p` for every point `p` and
every square side `s : Fin 4`. -/
@[simp, grind =]
theorem extSideFootpoint_add_signedDist_smul (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (s : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    extSideFootpoint center halfSide s p +
        (extSideSignedDist center halfSide s p) • extSideNormal s = p := by
  rw [extSideFootpoint_def, ← inner_sub_extSideOrigin_tangent center halfSide s p,
    ← inner_sub_extSideOrigin_normal center halfSide s p]
  exact orthonormal_frame_decomp (norm_extSideNormal s) (norm_extSideTangent s)
    (inner_extSideNormal_extSideTangent s) (extSideOrigin center halfSide s) p

/-- Signed normal distance as the inner product `⟪p - p_Γ, extSideNormal s⟫_ℝ` against the
boundary footpoint `p_Γ`. -/
@[simp, grind =]
theorem inner_sub_extSideFootpoint_normal (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (s : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p - extSideFootpoint center halfSide s p, extSideNormal s⟫_ℝ =
      extSideSignedDist center halfSide s p := by
  have hdiff : p - extSideFootpoint center halfSide s p =
      (extSideSignedDist center halfSide s p) • extSideNormal s :=
    sub_eq_of_eq_add' (extSideFootpoint_add_signedDist_smul center halfSide s p).symm
  rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_extSideNormal, one_pow, mul_one]

/-- Euclidean distance from `p` to its footpoint on side `s` equals `|extSideSignedDist ...|`. -/
@[simp, grind =]
theorem norm_sub_extSideFootpoint (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (s : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p - extSideFootpoint center halfSide s p‖ = |extSideSignedDist center halfSide s p| := by
  have hdiff : p - extSideFootpoint center halfSide s p =
      (extSideSignedDist center halfSide s p) • extSideNormal s :=
    sub_eq_of_eq_add' (extSideFootpoint_add_signedDist_smul center halfSide s p).symm
  rw [hdiff, norm_smul, norm_extSideNormal, Real.norm_eq_abs, mul_one]

/-- Sign factor `(-1)` on bottom (`0`) and left (`3`) sides and `+1` on right (`1`) and top (`2`)
sides relating outward normal derivatives to positive coordinate (`y` or `x`) derivatives. -/
def extSideCoordSign (s : Fin 4) : ℝ :=
  match s with
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1

/-- Positive coordinate unit vector (`e₂` on horizontal sides `0, 2`; `e₁` on vertical sides `1, 3`)
parallel to `extSideNormal s`. -/
noncomputable def extSidePosAxis (s : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match s with
  | ⟨0, _⟩ => e₂
  | ⟨1, _⟩ => e₁
  | ⟨2, _⟩ => e₂
  | ⟨3, _⟩ => e₁

/-- On all four sides of any square, the `r`-th outward normal ray derivative equals
`(extSideCoordSign s) ^ r` times the `r`-th positive coordinate derivative (`(-1) ^ r` on the
bottom and left sides, `+1` on the right and top sides). -/
theorem extSide_iteratedDeriv_eq_coord_sign (v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : Fin 4) (r : ℕ) :
    iteratedDeriv r (fun ρ : ℝ ↦ v (q + ρ • extSideNormal s)) 0 =
      ((extSideCoordSign s) ^ r) •
        iteratedDeriv r (fun σ : ℝ ↦ v (q + σ • extSidePosAxis s)) 0 := by
  fin_cases s
  · change iteratedDeriv r (fun ρ : ℝ ↦ v (q + ρ • (-e₂))) 0 =
      ((-1 : ℝ) ^ r) • iteratedDeriv r (fun σ : ℝ ↦ v (q + σ • e₂)) 0
    have hfun : (fun ρ : ℝ ↦ v (q + ρ • (-e₂))) =
        fun ρ : ℝ ↦ (fun σ : ℝ ↦ v (q + σ • e₂)) (-ρ) := by
      funext ρ; simp only [smul_neg, neg_smul]
    rw [hfun]
    have h := iteratedDeriv_comp_neg r (fun σ : ℝ ↦ v (q + σ • e₂)) 0
    simpa using h
  · change iteratedDeriv r (fun ρ : ℝ ↦ v (q + ρ • e₁)) 0 =
      ((1 : ℝ) ^ r) • iteratedDeriv r (fun σ : ℝ ↦ v (q + σ • e₁)) 0
    simp
  · change iteratedDeriv r (fun ρ : ℝ ↦ v (q + ρ • e₂)) 0 =
      ((1 : ℝ) ^ r) • iteratedDeriv r (fun σ : ℝ ↦ v (q + σ • e₂)) 0
    simp
  · change iteratedDeriv r (fun ρ : ℝ ↦ v (q + ρ • (-e₁))) 0 =
      ((-1 : ℝ) ^ r) • iteratedDeriv r (fun σ : ℝ ↦ v (q + σ • e₁)) 0
    have hfun : (fun ρ : ℝ ↦ v (q + ρ • (-e₁))) =
        fun ρ : ℝ ↦ (fun σ : ℝ ↦ v (q + σ • e₁)) (-ρ) := by
      funext ρ; simp only [smul_neg, neg_smul]
    rw [hfun]
    have h := iteratedDeriv_comp_neg r (fun σ : ℝ ↦ v (q + σ • e₁)) 0
    simpa using h

/-- Discrete four-sided equation-based boundary extension operator $\mathbf{Ex}(\xi, f)$
sampling the fourth-degree normal Taylor polynomial from side `sideIdx q` at each node `q ∈ γ`. -/
noncomputable def extOp {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) (f : EuclideanSpace ℝ (Fin 2) → ℂ) : ↥γ → ℂ :=
  fun q ↦
    let s := sideIdx q.1
    edgeTaylorExt k f (extSideOrigin center halfSide s) (extSideNormal s) (extSideTangent s)
      (ξ s).1 (ξ s).2 (nodeCoord q.1)

/-- Definitional unfolding of `extOp`. -/
theorem extOp_def {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    extOp k center halfSide nodeCoord sideIdx γ ξ f = fun q ↦
      edgeTaylorExt k f (extSideOrigin center halfSide (sideIdx q.1))
        (extSideNormal (sideIdx q.1)) (extSideTangent (sideIdx q.1))
        (ξ (sideIdx q.1)).1 (ξ (sideIdx q.1)).2 (nodeCoord q.1) :=
  rfl

/-- Pointwise evaluation of `extOp` at a discrete boundary node `q : ↥γ`. -/
@[simp, grind =]
theorem extOp_apply {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : ↥γ) :
    extOp k center halfSide nodeCoord sideIdx γ ξ f q =
      edgeTaylorExt k f (extSideOrigin center halfSide (sideIdx q.1))
        (extSideNormal (sideIdx q.1)) (extSideTangent (sideIdx q.1))
        (ξ (sideIdx q.1)).1 (ξ (sideIdx q.1)).2 (nodeCoord q.1) :=
  rfl

/-- Homogeneous (source-free) linear part $\mathbf{Ex}^{(H)} \xi : ↥\gamma \to \mathbb{C}$ of the
four-sided equation-based extension operator. -/
noncomputable def extOpHom {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) : ↥γ → ℂ :=
  fun q ↦
    let s := sideIdx q.1
    let t := extSideTangentParam center s (nodeCoord q.1)
    let ρ := extSideSignedDist center halfSide s (nodeCoord q.1)
    let ξ₀ := (ξ s).1
    let ξ₁ := (ξ s).2
    normalTaylorPoly4
      (ξ₀ t)
      (ξ₁ t)
      (-iteratedDeriv 2 ξ₀ t - k ^ 2 * ξ₀ t)
      (-iteratedDeriv 2 ξ₁ t - k ^ 2 * ξ₁ t)
      (iteratedDeriv 4 ξ₀ t + 2 * k ^ 2 * iteratedDeriv 2 ξ₀ t + k ^ 4 * ξ₀ t)
      ρ

/-- Definitional unfolding of `extOpHom`. -/
theorem extOpHom_def {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) :
    extOpHom k center halfSide nodeCoord sideIdx γ ξ = fun q ↦
      let s := sideIdx q.1
      let t := extSideTangentParam center s (nodeCoord q.1)
      let ρ := extSideSignedDist center halfSide s (nodeCoord q.1)
      normalTaylorPoly4
        ((ξ s).1 t)
        ((ξ s).2 t)
        (-iteratedDeriv 2 (ξ s).1 t - k ^ 2 * (ξ s).1 t)
        (-iteratedDeriv 2 (ξ s).2 t - k ^ 2 * (ξ s).2 t)
        (iteratedDeriv 4 (ξ s).1 t + 2 * k ^ 2 * iteratedDeriv 2 (ξ s).1 t + k ^ 4 * (ξ s).1 t)
        ρ :=
  rfl

/-- Pointwise evaluation of `extOpHom` at `q : ↥γ`. -/
@[simp, grind =]
theorem extOpHom_apply {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) (q : ↥γ) :
    extOpHom k center halfSide nodeCoord sideIdx γ ξ q =
      normalTaylorPoly4
        ((ξ (sideIdx q.1)).1 (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)))
        ((ξ (sideIdx q.1)).2 (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)))
        (-iteratedDeriv 2 (ξ (sideIdx q.1)).1
            (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)) -
          k ^ 2 * (ξ (sideIdx q.1)).1 (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)))
        (-iteratedDeriv 2 (ξ (sideIdx q.1)).2
            (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)) -
          k ^ 2 * (ξ (sideIdx q.1)).2 (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)))
        (iteratedDeriv 4 (ξ (sideIdx q.1)).1
            (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)) +
          2 * k ^ 2 * iteratedDeriv 2 (ξ (sideIdx q.1)).1
            (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)) +
          k ^ 4 * (ξ (sideIdx q.1)).1 (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)))
        (extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1)) :=
  rfl

/-- Inhomogeneous source part $\mathbf{Ex}^{(I)} f : ↥\gamma \to \mathbb{C}$ of the four-sided
equation-based extension operator. -/
noncomputable def extOpInhom {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) : ↥γ → ℂ :=
  fun q ↦
    let s := sideIdx q.1
    let p₀ := extSideOrigin center halfSide s
    let n := extSideNormal s
    let τ := extSideTangent s
    let t := extSideTangentParam center s (nodeCoord q.1)
    let ρ := extSideSignedDist center halfSide s (nodeCoord q.1)
    normalTaylorPoly4
      0
      0
      (f (p₀ + t • τ))
      (deriv (fun σ : ℝ ↦ f (p₀ + t • τ + σ • n)) 0)
      (iteratedDeriv 2 (fun σ : ℝ ↦ f (p₀ + t • τ + σ • n)) 0 -
        iteratedDeriv 2 (fun σ : ℝ ↦ f (p₀ + σ • τ)) t -
        k ^ 2 * f (p₀ + t • τ))
      ρ

/-- Definitional unfolding of `extOpInhom`. -/
theorem extOpInhom_def {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    extOpInhom k center halfSide nodeCoord sideIdx γ f = fun q ↦
      let s := sideIdx q.1
      let p₀ := extSideOrigin center halfSide s
      let n := extSideNormal s
      let τ := extSideTangent s
      let t := extSideTangentParam center s (nodeCoord q.1)
      let ρ := extSideSignedDist center halfSide s (nodeCoord q.1)
      normalTaylorPoly4 0 0 (f (p₀ + t • τ))
        (deriv (fun σ : ℝ ↦ f (p₀ + t • τ + σ • n)) 0)
        (iteratedDeriv 2 (fun σ : ℝ ↦ f (p₀ + t • τ + σ • n)) 0 -
          iteratedDeriv 2 (fun σ : ℝ ↦ f (p₀ + σ • τ)) t -
          k ^ 2 * f (p₀ + t • τ))
        ρ :=
  rfl

/-- Pointwise evaluation of `extOpInhom` at `q : ↥γ`. -/
@[simp, grind =]
theorem extOpInhom_apply {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : ↥γ) :
    extOpInhom k center halfSide nodeCoord sideIdx γ f q =
      let s := sideIdx q.1
      let p₀ := extSideOrigin center halfSide s
      let n := extSideNormal s
      let τ := extSideTangent s
      let t := extSideTangentParam center s (nodeCoord q.1)
      let ρ := extSideSignedDist center halfSide s (nodeCoord q.1)
      normalTaylorPoly4 0 0 (f (p₀ + t • τ))
        (deriv (fun σ : ℝ ↦ f (p₀ + t • τ + σ • n)) 0)
        (iteratedDeriv 2 (fun σ : ℝ ↦ f (p₀ + t • τ + σ • n)) 0 -
          iteratedDeriv 2 (fun σ : ℝ ↦ f (p₀ + σ • τ)) t -
          k ^ 2 * f (p₀ + t • τ))
        ρ :=
  rfl

/-- **Affine Decomposition Theorem**: the equation-based extension operator splits identically into
its homogeneous Cauchy part `extOpHom` plus its inhomogeneous source part `extOpInhom`:
$\mathbf{Ex}(\xi, f) = \mathbf{Ex}^{(H)} \xi + \mathbf{Ex}^{(I)} f$. -/
theorem extOp_eq_extOpHom_add_extOpInhom {ι : Type*} (k : ℂ)
    (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    extOp k center halfSide nodeCoord sideIdx γ ξ f =
      extOpHom k center halfSide nodeCoord sideIdx γ ξ +
        extOpInhom k center halfSide nodeCoord sideIdx γ f := by
  ext q
  rw [Pi.add_apply, extOp_apply, extOpHom_apply, extOpInhom_apply, edgeTaylorExt_def,
    inner_sub_extSideOrigin_tangent, inner_sub_extSideOrigin_normal,
    edgeNormalJet0_def, edgeNormalJet1_def, edgeNormalJet2_def, edgeNormalJet3_def,
    edgeNormalJet4_def, ← normalTaylorPoly4_add]
  congr 1 <;> ring

/-- Vanishing of `extOpInhom` when the Helmholtz source `f` is identically zero. -/
@[simp, grind =]
theorem extOpInhom_zero {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι) :
    extOpInhom k center halfSide nodeCoord sideIdx γ 0 = 0 := by
  ext q
  simp only [extOpInhom_apply, Pi.zero_apply]
  have h0d : deriv (fun _ : ℝ ↦ (0 : ℂ)) 0 = 0 := deriv_const 0 (0 : ℂ)
  have h0i : ∀ t : ℝ, iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℂ)) t = 0 := fun t ↦ by
    rw [iteratedDeriv_const]; simp
  change normalTaylorPoly4 0 0 0 (deriv (fun _ : ℝ ↦ (0 : ℂ)) 0)
    (iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℂ)) 0 -
      iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℂ)) _ - k ^ 2 * 0) _ = 0
  rw [h0d, h0i, h0i]
  simp

/-- For a homogeneous Helmholtz equation (`f = 0`), `extOp` reduces to `extOpHom`. -/
@[simp, grind =]
theorem extOp_zero_source {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) :
    extOp k center halfSide nodeCoord sideIdx γ ξ 0 =
      extOpHom k center halfSide nodeCoord sideIdx γ ξ := by
  rw [extOp_eq_extOpHom_add_extOpInhom, extOpInhom_zero, add_zero]

/-- Vanishing of `extOpHom` on zero Cauchy boundary data. -/
@[simp, grind =]
theorem extOpHom_zero {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι) :
    extOpHom k center halfSide nodeCoord sideIdx γ 0 = 0 := by
  ext q
  simp [extOpHom_apply]

/-- On zero Cauchy boundary data (`ξ = 0`), `extOp` reduces to `extOpInhom`. -/
@[simp, grind =]
theorem extOp_zero_cauchy {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    extOp k center halfSide nodeCoord sideIdx γ 0 f =
      extOpInhom k center halfSide nodeCoord sideIdx γ f := by
  rw [extOp_eq_extOpHom_add_extOpInhom, extOpHom_zero, zero_add]

/-- Complex scalar homogeneity of `extOpHom`. -/
@[simp]
theorem extOpHom_smul {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (c : ℂ) (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) :
    extOpHom k center halfSide nodeCoord sideIdx γ (c • ξ) =
      c • extOpHom k center halfSide nodeCoord sideIdx γ ξ := by
  ext q
  simp only [extOpHom_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
    iteratedDeriv_const_smul_field, smul_eq_mul, ← normalTaylorPoly4_smul]
  congr 1 <;> ring

/-- Negation equivariance of `extOpHom`. -/
@[simp]
theorem extOpHom_neg {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) :
    extOpHom k center halfSide nodeCoord sideIdx γ (-ξ) =
      -extOpHom k center halfSide nodeCoord sideIdx γ ξ := by
  simpa using extOpHom_smul k center halfSide nodeCoord sideIdx γ (-1 : ℂ) ξ

/-- Additivity of `extOpHom` on smooth Cauchy boundary pairs `(ξ₀ ∈ C⁴, ξ₁ ∈ C²)`. -/
theorem extOpHom_add {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    {ξ η : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)}
    (hξ : ∀ s : Fin 4, ContDiff ℝ 4 (ξ s).1 ∧ ContDiff ℝ 2 (ξ s).2)
    (hη : ∀ s : Fin 4, ContDiff ℝ 4 (η s).1 ∧ ContDiff ℝ 2 (η s).2) :
    extOpHom k center halfSide nodeCoord sideIdx γ (ξ + η) =
      extOpHom k center halfSide nodeCoord sideIdx γ ξ +
        extOpHom k center halfSide nodeCoord sideIdx γ η := by
  ext q
  let s := sideIdx q.1
  let t := extSideTangentParam center s (nodeCoord q.1)
  have hξ0_2 : ContDiffAt ℝ 2 (ξ s).1 t := ((hξ s).1.of_le (by norm_num)).contDiffAt
  have hη0_2 : ContDiffAt ℝ 2 (η s).1 t := ((hη s).1.of_le (by norm_num)).contDiffAt
  have hξ0_4 : ContDiffAt ℝ 4 (ξ s).1 t := (hξ s).1.contDiffAt
  have hη0_4 : ContDiffAt ℝ 4 (η s).1 t := (hη s).1.contDiffAt
  have hξ1_2 : ContDiffAt ℝ 2 (ξ s).2 t := (hξ s).2.contDiffAt
  have hη1_2 : ContDiffAt ℝ 2 (η s).2 t := (hη s).2.contDiffAt
  simp only [extOpHom_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  change normalTaylorPoly4
      ((ξ s).1 t + (η s).1 t) ((ξ s).2 t + (η s).2 t)
      (-iteratedDeriv 2 ((ξ s).1 + (η s).1) t - k ^ 2 * ((ξ s).1 t + (η s).1 t))
      (-iteratedDeriv 2 ((ξ s).2 + (η s).2) t - k ^ 2 * ((ξ s).2 t + (η s).2 t))
      (iteratedDeriv 4 ((ξ s).1 + (η s).1) t +
        2 * k ^ 2 * iteratedDeriv 2 ((ξ s).1 + (η s).1) t + k ^ 4 * ((ξ s).1 t + (η s).1 t))
      (extSideSignedDist center halfSide s (nodeCoord q.1)) = _
  rw [iteratedDeriv_add hξ0_2 hη0_2, iteratedDeriv_add hξ1_2 hη1_2,
    iteratedDeriv_add hξ0_4 hη0_4, ← normalTaylorPoly4_add]
  congr 1 <;> ring

/-- Subtraction of `extOpHom` on smooth Cauchy boundary pairs `(ξ₀ ∈ C⁴, ξ₁ ∈ C²)`. -/
theorem extOpHom_sub {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    {ξ η : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)}
    (hξ : ∀ s : Fin 4, ContDiff ℝ 4 (ξ s).1 ∧ ContDiff ℝ 2 (ξ s).2)
    (hη : ∀ s : Fin 4, ContDiff ℝ 4 (η s).1 ∧ ContDiff ℝ 2 (η s).2) :
    extOpHom k center halfSide nodeCoord sideIdx γ (ξ - η) =
      extOpHom k center halfSide nodeCoord sideIdx γ ξ -
        extOpHom k center halfSide nodeCoord sideIdx γ η := by
  rw [sub_eq_add_neg, extOpHom_add k center halfSide nodeCoord sideIdx γ hξ
    (fun s ↦ ⟨(hη s).1.neg, (hη s).2.neg⟩), extOpHom_neg, sub_eq_add_neg]

/-- Finite linear-combination expansion of `extOpHom` over any `Finset` of smooth Cauchy basis
functions. -/
theorem extOpHom_sum {ι κ : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (J : Finset κ) (c : κ → ℂ) (Ψ : κ → Fin 4 → (ℝ → ℂ) × (ℝ → ℂ))
    (hΨ : ∀ j ∈ J, ∀ s : Fin 4, ContDiff ℝ 4 (Ψ j s).1 ∧ ContDiff ℝ 2 (Ψ j s).2) :
    extOpHom k center halfSide nodeCoord sideIdx γ (∑ j ∈ J, c j • Ψ j) =
      ∑ j ∈ J, c j • extOpHom k center halfSide nodeCoord sideIdx γ (Ψ j) := by
  classical
  have hsmul_reg : ∀ S : Finset κ, (∀ j ∈ S, ∀ s : Fin 4,
      ContDiff ℝ 4 (Ψ j s).1 ∧ ContDiff ℝ 2 (Ψ j s).2) →
      ∀ s : Fin 4, ContDiff ℝ 4 ((∑ j ∈ S, c j • Ψ j) s).1 ∧
        ContDiff ℝ 2 ((∑ j ∈ S, c j • Ψ j) s).2 := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      intro s
      simp only [Finset.sum_empty, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero]
      exact ⟨contDiff_const, contDiff_const⟩
    | insert a S ha ih =>
      intro s
      have ha_reg := hS a (Finset.mem_insert_self a S) s
      have hS_reg := ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)) s
      rw [Finset.sum_insert ha]
      exact ⟨(ha_reg.1.const_smul (c a)).add hS_reg.1,
        (ha_reg.2.const_smul (c a)).add hS_reg.2⟩
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have ha_reg : ∀ s : Fin 4, ContDiff ℝ 4 ((c a • Ψ a) s).1 ∧
        ContDiff ℝ 2 ((c a • Ψ a) s).2 := fun s ↦
      ⟨(hΨ a (Finset.mem_insert_self a J) s).1.const_smul (c a),
        (hΨ a (Finset.mem_insert_self a J) s).2.const_smul (c a)⟩
    have hJ_sub : ∀ j ∈ J, ∀ s : Fin 4, ContDiff ℝ 4 (Ψ j s).1 ∧ ContDiff ℝ 2 (Ψ j s).2 :=
      fun j hj ↦ hΨ j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, extOpHom_add k center halfSide nodeCoord sideIdx γ ha_reg
      (hsmul_reg J hJ_sub), extOpHom_smul, ih hJ_sub, Finset.sum_insert ha]

/-- `ℂ`-submodule of four-side Cauchy boundary pairs `(ξ₀, ξ₁)` with `ξ₀ ∈ C⁴(ℝ, ℂ)` and
`ξ₁ ∈ C²(ℝ, ℂ)` on every square side. -/
def smoothCauchySubmodule : Submodule ℂ (Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) where
  carrier := {ξ | ∀ s : Fin 4, ContDiff ℝ 4 (ξ s).1 ∧ ContDiff ℝ 2 (ξ s).2}
  add_mem' hξ hη s := ⟨(hξ s).1.add (hη s).1, (hξ s).2.add (hη s).2⟩
  zero_mem' _ := ⟨contDiff_const, contDiff_const⟩
  smul_mem' c _ hξ s := ⟨(hξ s).1.const_smul c, (hξ s).2.const_smul c⟩

/-- Membership characterization for `smoothCauchySubmodule`. -/
@[simp, grind =]
theorem mem_smoothCauchySubmodule {ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)} :
    ξ ∈ smoothCauchySubmodule ↔ ∀ s : Fin 4, ContDiff ℝ 4 (ξ s).1 ∧ ContDiff ℝ 2 (ξ s).2 :=
  Iff.rfl

/-- Homogeneous boundary extension operator `extOpHom` bundled as a `ℂ`-linear map on
`smoothCauchySubmodule`. -/
noncomputable def extOpHomLinearMap {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2))
    (halfSide : ℝ) (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4)
    (γ : Finset ι) : smoothCauchySubmodule →ₗ[ℂ] (↥γ → ℂ) where
  toFun ξ := extOpHom k center halfSide nodeCoord sideIdx γ ξ.1
  map_add' ξ η := extOpHom_add k center halfSide nodeCoord sideIdx γ ξ.2 η.2
  map_smul' c ξ := extOpHom_smul k center halfSide nodeCoord sideIdx γ c ξ.1

/-- Evaluation of `extOpHomLinearMap` on a smooth Cauchy datum `ξ`. -/
@[simp, grind =]
theorem extOpHomLinearMap_apply {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2))
    (halfSide : ℝ) (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4)
    (γ : Finset ι) (ξ : smoothCauchySubmodule) :
    extOpHomLinearMap k center halfSide nodeCoord sideIdx γ ξ =
      extOpHom k center halfSide nodeCoord sideIdx γ ξ.1 :=
  rfl

/-- Complex scalar homogeneity of `extOpInhom`. -/
@[simp]
theorem extOpInhom_smul {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (c : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    extOpInhom k center halfSide nodeCoord sideIdx γ (c • f) =
      c • extOpInhom k center halfSide nodeCoord sideIdx γ f := by
  ext q
  simp only [extOpInhom_apply, Pi.smul_apply, smul_eq_mul, ← normalTaylorPoly4_smul]
  have h1 : deriv (fun σ : ℝ ↦ c * f (extSideOrigin center halfSide (sideIdx q.1) +
      extSideTangentParam center (sideIdx q.1) (nodeCoord q.1) • extSideTangent (sideIdx q.1) +
      σ • extSideNormal (sideIdx q.1))) 0 =
      c * deriv (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) +
      extSideTangentParam center (sideIdx q.1) (nodeCoord q.1) • extSideTangent (sideIdx q.1) +
      σ • extSideNormal (sideIdx q.1))) 0 :=
    deriv_const_mul_field (𝕜 := ℝ) (𝕜' := ℂ) c
  have h2 : iteratedDeriv 2 (fun σ : ℝ ↦ c * f (extSideOrigin center halfSide (sideIdx q.1) +
      extSideTangentParam center (sideIdx q.1) (nodeCoord q.1) • extSideTangent (sideIdx q.1) +
      σ • extSideNormal (sideIdx q.1))) 0 =
      c * iteratedDeriv 2 (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) +
      extSideTangentParam center (sideIdx q.1) (nodeCoord q.1) • extSideTangent (sideIdx q.1) +
      σ • extSideNormal (sideIdx q.1))) 0 := by
    have hfun : (fun σ : ℝ ↦ c * f (extSideOrigin center halfSide (sideIdx q.1) +
        extSideTangentParam center (sideIdx q.1) (nodeCoord q.1) • extSideTangent (sideIdx q.1) +
        σ • extSideNormal (sideIdx q.1))) =
        c • (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) +
        extSideTangentParam center (sideIdx q.1) (nodeCoord q.1) • extSideTangent (sideIdx q.1) +
        σ • extSideNormal (sideIdx q.1))) := rfl
    rw [hfun, iteratedDeriv_const_smul_field]
    rfl
  have h3 : iteratedDeriv 2 (fun σ : ℝ ↦ c * f (extSideOrigin center halfSide (sideIdx q.1) +
      σ • extSideTangent (sideIdx q.1)))
      (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)) =
      c * iteratedDeriv 2 (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) +
      σ • extSideTangent (sideIdx q.1)))
      (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)) := by
    have hfun : (fun σ : ℝ ↦ c * f (extSideOrigin center halfSide (sideIdx q.1) +
        σ • extSideTangent (sideIdx q.1))) =
        c • (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) +
        σ • extSideTangent (sideIdx q.1))) := rfl
    rw [hfun, iteratedDeriv_const_smul_field]
    rfl
  rw [h1, h2, h3]
  congr 1 <;> ring

/-- Negation equivariance of `extOpInhom`. -/
@[simp]
theorem extOpInhom_neg {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    extOpInhom k center halfSide nodeCoord sideIdx γ (-f) =
      -extOpInhom k center halfSide nodeCoord sideIdx γ f := by
  simpa using extOpInhom_smul k center halfSide nodeCoord sideIdx γ (-1 : ℂ) f

/-- Additivity of `extOpInhom` on `C²` Helmholtz source functions `f₁, f₂`. -/
theorem extOpInhom_add {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) :
    extOpInhom k center halfSide nodeCoord sideIdx γ (f₁ + f₂) =
      extOpInhom k center halfSide nodeCoord sideIdx γ f₁ +
        extOpInhom k center halfSide nodeCoord sideIdx γ f₂ := by
  ext q
  let s := sideIdx q.1
  let p₀ := extSideOrigin center halfSide s
  let n := extSideNormal s
  let τ := extSideTangent s
  let t := extSideTangentParam center s (nodeCoord q.1)
  have hray_n : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℂ}, ContDiff ℝ 2 g →
      ContDiff ℝ 2 (fun σ : ℝ ↦ g (p₀ + t • τ + σ • n)) := fun hg ↦
    hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hray_τ : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℂ}, ContDiff ℝ 2 g →
      ContDiff ℝ 2 (fun σ : ℝ ↦ g (p₀ + σ • τ)) := fun hg ↦
    hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd1 := deriv_add
    ((hray_n hf₁).differentiable (by norm_num) 0)
    ((hray_n hf₂).differentiable (by norm_num) 0)
  have hd2_n := iteratedDeriv_fun_add (x := 0) (n := 2) (hray_n hf₁).contDiffAt
    (hray_n hf₂).contDiffAt
  have hd2_τ := iteratedDeriv_fun_add (x := t) (n := 2) (hray_τ hf₁).contDiffAt
    (hray_τ hf₂).contDiffAt
  simp only [extOpInhom_apply, Pi.add_apply]
  change normalTaylorPoly4 0 0 (f₁ (p₀ + t • τ) + f₂ (p₀ + t • τ))
      (deriv (fun σ : ℝ ↦ f₁ (p₀ + t • τ + σ • n) + f₂ (p₀ + t • τ + σ • n)) 0)
      (iteratedDeriv 2 (fun σ : ℝ ↦ f₁ (p₀ + t • τ + σ • n) + f₂ (p₀ + t • τ + σ • n)) 0 -
        iteratedDeriv 2 (fun σ : ℝ ↦ f₁ (p₀ + σ • τ) + f₂ (p₀ + σ • τ)) t -
        k ^ 2 * (f₁ (p₀ + t • τ) + f₂ (p₀ + t • τ)))
      (extSideSignedDist center halfSide s (nodeCoord q.1)) =
    normalTaylorPoly4 0 0 (f₁ (p₀ + t • τ))
      (deriv (fun σ : ℝ ↦ f₁ (p₀ + t • τ + σ • n)) 0)
      (iteratedDeriv 2 (fun σ : ℝ ↦ f₁ (p₀ + t • τ + σ • n)) 0 -
        iteratedDeriv 2 (fun σ : ℝ ↦ f₁ (p₀ + σ • τ)) t - k ^ 2 * f₁ (p₀ + t • τ))
      (extSideSignedDist center halfSide s (nodeCoord q.1)) +
    normalTaylorPoly4 0 0 (f₂ (p₀ + t • τ))
      (deriv (fun σ : ℝ ↦ f₂ (p₀ + t • τ + σ • n)) 0)
      (iteratedDeriv 2 (fun σ : ℝ ↦ f₂ (p₀ + t • τ + σ • n)) 0 -
        iteratedDeriv 2 (fun σ : ℝ ↦ f₂ (p₀ + σ • τ)) t - k ^ 2 * f₂ (p₀ + t • τ))
      (extSideSignedDist center halfSide s (nodeCoord q.1))
  have hfadd1 : (fun σ : ℝ ↦ f₁ (p₀ + t • τ + σ • n) + f₂ (p₀ + t • τ + σ • n)) =
      (fun σ : ℝ ↦ f₁ (p₀ + t • τ + σ • n)) + (fun σ : ℝ ↦ f₂ (p₀ + t • τ + σ • n)) := rfl
  rw [hd2_n, hd2_τ, hfadd1, hd1, ← normalTaylorPoly4_add]
  congr 1 <;> ring

/-- Subtraction of `extOpInhom` on `C²` Helmholtz source functions. -/
theorem extOpInhom_sub {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) :
    extOpInhom k center halfSide nodeCoord sideIdx γ (f₁ - f₂) =
      extOpInhom k center halfSide nodeCoord sideIdx γ f₁ -
        extOpInhom k center halfSide nodeCoord sideIdx γ f₂ := by
  have hf₂neg : ContDiff ℝ 2 (-f₂) := hf₂.neg
  rw [sub_eq_add_neg, extOpInhom_add k center halfSide nodeCoord sideIdx γ hf₁ hf₂neg,
    extOpInhom_neg, ← sub_eq_add_neg]

/-- `ℂ`-submodule of `C²` planar Helmholtz source functions `EuclideanSpace ℝ (Fin 2) → ℂ`. -/
def contDiff2SourceSubmodule : Submodule ℂ (EuclideanSpace ℝ (Fin 2) → ℂ) where
  carrier := {f | ContDiff ℝ 2 f}
  add_mem' {f₁ f₂} hf₁ hf₂ := show ContDiff ℝ 2 (f₁ + f₂) from hf₁.add hf₂
  zero_mem' := show ContDiff ℝ 2 (0 : EuclideanSpace ℝ (Fin 2) → ℂ) from contDiff_const
  smul_mem' c f hf := by
    change ContDiff ℝ 2 (c • f)
    exact hf.const_smul c

/-- Membership characterization for `contDiff2SourceSubmodule`. -/
@[simp, grind =]
theorem mem_contDiff2SourceSubmodule {f : EuclideanSpace ℝ (Fin 2) → ℂ} :
    f ∈ contDiff2SourceSubmodule ↔ ContDiff ℝ 2 f :=
  Iff.rfl

/-- Inhomogeneous boundary extension operator `extOpInhom` bundled as a `ℂ`-linear map on
`contDiff2SourceSubmodule`. -/
noncomputable def extOpInhomLinearMap {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2))
    (halfSide : ℝ) (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4)
    (γ : Finset ι) : contDiff2SourceSubmodule →ₗ[ℂ] (↥γ → ℂ) where
  toFun f := extOpInhom k center halfSide nodeCoord sideIdx γ f.1
  map_add' f₁ f₂ := extOpInhom_add k center halfSide nodeCoord sideIdx γ
    (mem_contDiff2SourceSubmodule.mp f₁.2) (mem_contDiff2SourceSubmodule.mp f₂.2)
  map_smul' c f := extOpInhom_smul k center halfSide nodeCoord sideIdx γ c f.1

/-- Evaluation of `extOpInhomLinearMap` on a `C²` source `f`. -/
@[simp, grind =]
theorem extOpInhomLinearMap_apply {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2))
    (halfSide : ℝ) (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4)
    (γ : Finset ι) (f : contDiff2SourceSubmodule) :
    extOpInhomLinearMap k center halfSide nodeCoord sideIdx γ f =
      extOpInhom k center halfSide nodeCoord sideIdx γ f.1 :=
  rfl

/-- **Translation Invariance of `extOpHom`**: shifting both the square center `center` and all grid
node coordinates `nodeCoord` by the same translation vector `c` leaves `extOpHom` unchanged,
because `extOpHom` depends only on the relative displacement `nodeCoord q - center`. -/
@[simp]
theorem extOpHom_translate {ι : Type*} (k : ℂ) (center c : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) :
    extOpHom k (center + c) halfSide (fun i ↦ nodeCoord i + c) sideIdx γ ξ =
      extOpHom k center halfSide nodeCoord sideIdx γ ξ := by
  ext q
  have hrel : nodeCoord q.1 + c - (center + c) = nodeCoord q.1 - center :=
    add_sub_add_right_eq_sub (nodeCoord q.1) center c
  simp only [extOpHom_apply, extSideTangentParam_def, extSideSignedDist_def, hrel]

/-- **Translation Covariance of `extOpInhom`**: shifting both `center` and `nodeCoord` by `c`
matches evaluating `extOpInhom` on the translated source `fun p ↦ f (p + c)`. -/
theorem extOpInhom_translate {ι : Type*} (k : ℂ) (center c : EuclideanSpace ℝ (Fin 2))
    (halfSide : ℝ) (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    extOpInhom k (center + c) halfSide (fun i ↦ nodeCoord i + c) sideIdx γ f =
      extOpInhom k center halfSide nodeCoord sideIdx γ (fun p ↦ f (p + c)) := by
  ext q
  have hrel : nodeCoord q.1 + c - (center + c) = nodeCoord q.1 - center :=
    add_sub_add_right_eq_sub (nodeCoord q.1) center c
  have horig : ∀ s, extSideOrigin (center + c) halfSide s = extSideOrigin center halfSide s + c :=
    fun s ↦ by rw [extSideOrigin_def, extSideOrigin_def]; abel
  simp only [extOpInhom_apply, extSideTangentParam_def, extSideSignedDist_def, hrel, horig]
  have h0 : extSideOrigin center halfSide (sideIdx q.1) + c +
      ⟪nodeCoord q.1 - center, extSideTangent (sideIdx q.1)⟫_ℝ • extSideTangent (sideIdx q.1) =
      extSideOrigin center halfSide (sideIdx q.1) +
        ⟪nodeCoord q.1 - center, extSideTangent (sideIdx q.1)⟫_ℝ •
          extSideTangent (sideIdx q.1) + c := by
    abel
  have h1 : deriv (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) + c +
      ⟪nodeCoord q.1 - center, extSideTangent (sideIdx q.1)⟫_ℝ • extSideTangent (sideIdx q.1) +
      σ • extSideNormal (sideIdx q.1))) 0 =
      deriv (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) +
      ⟪nodeCoord q.1 - center, extSideTangent (sideIdx q.1)⟫_ℝ • extSideTangent (sideIdx q.1) +
      σ • extSideNormal (sideIdx q.1) + c)) 0 := by
    congr 1; funext σ; congr 1; abel
  have h2 : iteratedDeriv 2 (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) + c +
      ⟪nodeCoord q.1 - center, extSideTangent (sideIdx q.1)⟫_ℝ • extSideTangent (sideIdx q.1) +
      σ • extSideNormal (sideIdx q.1))) 0 =
      iteratedDeriv 2 (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) +
      ⟪nodeCoord q.1 - center, extSideTangent (sideIdx q.1)⟫_ℝ • extSideTangent (sideIdx q.1) +
      σ • extSideNormal (sideIdx q.1) + c)) 0 := by
    congr 1; funext σ; congr 1; abel
  have h3 : iteratedDeriv 2 (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) + c +
      σ • extSideTangent (sideIdx q.1)))
      ⟪nodeCoord q.1 - center, extSideTangent (sideIdx q.1)⟫_ℝ =
      iteratedDeriv 2 (fun σ : ℝ ↦ f (extSideOrigin center halfSide (sideIdx q.1) +
      σ • extSideTangent (sideIdx q.1) + c))
      ⟪nodeCoord q.1 - center, extSideTangent (sideIdx q.1)⟫_ℝ := by
    congr 1; funext σ; congr 1; abel
  have h0' : extSideOrigin center halfSide (sideIdx q.1) + c +
      ⟪nodeCoord q.1 - center, extSideTangent (sideIdx q.1)⟫_ℝ •
        extSideTangent (sideIdx q.1) + 0 • extSideNormal (sideIdx q.1) =
      extSideOrigin center halfSide (sideIdx q.1) +
      ⟪nodeCoord q.1 - center, extSideTangent (sideIdx q.1)⟫_ℝ •
        extSideTangent (sideIdx q.1) + c := by
    rw [zero_smul, add_zero, h0]
  rw [h1, h2, h3, h0]

/-- **Translation Covariance of `extOp`**: shifting both `center` and `nodeCoord` by `c` leaves the
Cauchy dependence unchanged and shifts the source argument by `+ c`. -/
theorem extOp_translate {ι : Type*} (k : ℂ) (center c : EuclideanSpace ℝ (Fin 2))
    (halfSide : ℝ) (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    extOp k (center + c) halfSide (fun i ↦ nodeCoord i + c) sideIdx γ ξ f =
      extOp k center halfSide nodeCoord sideIdx γ ξ (fun p ↦ f (p + c)) := by
  rw [extOp_eq_extOpHom_add_extOpInhom, extOp_eq_extOpHom_add_extOpInhom, extOpHom_translate,
    extOpInhom_translate]

/-! ### 4. Fifth-Order Boundary Extension Accuracy Theorem -/

/-- Exact four-side Cauchy trace `(u|_Γ, (∂_n u)|_Γ)` of a continuum field `u` along the four sides
of the square centered at `center` with half-side `halfSide`. -/
noncomputable def squareCauchyTrace (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ) :=
  fun s ↦
    (fun t ↦ u (extSideOrigin center halfSide s + t • extSideTangent s),
     fun t ↦ normalDeriv u (extSideNormal s)
       (extSideOrigin center halfSide s + t • extSideTangent s))

/-- Definitional unfolding of `squareCauchyTrace`. -/
theorem squareCauchyTrace_def (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (s : Fin 4) :
    squareCauchyTrace center halfSide u s =
      (fun t ↦ u (extSideOrigin center halfSide s + t • extSideTangent s),
       fun t ↦ normalDeriv u (extSideNormal s)
         (extSideOrigin center halfSide s + t • extSideTangent s)) :=
  rfl

/-- Every `C⁴` field `u` induces a smooth Cauchy trace in `smoothCauchySubmodule`. -/
theorem squareCauchyTrace_mem_smoothCauchySubmodule (center : EuclideanSpace ℝ (Fin 2))
    (halfSide : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 4 u) :
    squareCauchyTrace center halfSide u ∈ smoothCauchySubmodule := by
  intro s
  have hline : ContDiff ℝ 4 (fun t : ℝ ↦ extSideOrigin center halfSide s + t • extSideTangent s) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h1 : ContDiff ℝ 4 (squareCauchyTrace center halfSide u s).1 := hu.comp hline
  have hnd : ContDiff ℝ 2 (fun p ↦ normalDeriv u (extSideNormal s) p) := by
    have heq : (fun p ↦ normalDeriv u (extSideNormal s) p) =
        TauCeti.iteratedFDerivAlong ℝ [extSideNormal s] u := by
      funext p
      rw [normalDeriv_def, TauCeti.iteratedFDerivAlong_cons_apply,
        TauCeti.iteratedFDerivAlong_nil]
    rw [heq]
    exact hu.iteratedFDerivAlong [extSideNormal s] (by norm_num)
  exact ⟨h1, hnd.comp (hline.of_le (by norm_num))⟩

private lemma ray_point_mem_segment (p_Γ n : EuclideanSpace ℝ (Fin 2)) {ρ σ : ℝ}
    (hσ : σ ∈ uIcc 0 ρ) :
    p_Γ + σ • n ∈ segment ℝ p_Γ (p_Γ + ρ • n) := by
  rw [segment_eq_image]
  rcases eq_or_ne ρ 0 with rfl | hρ_ne
  · rw [uIcc_self, mem_singleton_iff] at hσ
    exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [hσ]⟩
  · refine ⟨σ / ρ, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hρ_ne with hneg | hpos
      · rw [uIcc_of_ge hneg.le] at hσ
        exact ⟨div_nonneg_of_nonpos hσ.2 hneg.le, (div_le_one_of_neg hneg).mpr hσ.1⟩
      · rw [uIcc_of_le hpos.le] at hσ
        exact ⟨div_nonneg hσ.1 hpos.le, (div_le_one hpos).mpr hσ.2⟩
    · have hmul : (σ / ρ) * ρ = σ := div_mul_cancel₀ σ hρ_ne
      calc
        (1 - σ / ρ) • p_Γ + (σ / ρ) • (p_Γ + ρ • n)
          = ((1 - σ / ρ) + σ / ρ) • p_Γ + ((σ / ρ) * ρ) • n := by
            rw [smul_add, smul_smul, add_smul]; abel
        _ = p_Γ + σ • n := by rw [sub_add_cancel, one_smul, hmul]

/-- **Invariant Straight-Edge Fifth-Order Accuracy**: for any `C⁵` function `u` solving
`helmholtzPdeOp k u = f` on an open set `U` containing the boundary footpoint
`p_Γ = p₀ + ⟪p - p₀, τ⟫_ℝ • τ` of an orthonormal frame `(n, τ)`, if `‖D⁵ u‖ ≤ M₅` along the normal
segment `segment ℝ p_Γ p`, then the extension error at `p` is bounded by
`(M₅ / 120) * |⟪p - p₀, n⟫_ℝ| ^ 5`. -/
theorem edgeTaylorExt_error_bound {u f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p₀ n τ p : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    (k : ℂ) (hu : ContDiff ℝ 5 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U)
    (hp_foot : p₀ + ⟪p - p₀, τ⟫_ℝ • τ ∈ U)
    (hpde : ∀ x ∈ U, helmholtzPdeOp k u x = f x)
    {M₅ : ℝ} (hM₅ : ∀ x ∈ segment ℝ (p₀ + ⟪p - p₀, τ⟫_ℝ • τ) p, ‖iteratedFDeriv ℝ 5 u x‖ ≤ M₅) :
    ‖edgeTaylorExt k f p₀ n τ (fun t ↦ u (p₀ + t • τ)) (fun t ↦ normalDeriv u n (p₀ + t • τ)) p -
        u p‖ ≤ (M₅ / 120) * |⟪p - p₀, n⟫_ℝ| ^ 5 := by
  let t := ⟪p - p₀, τ⟫_ℝ
  let ρ := ⟪p - p₀, n⟫_ℝ
  let p_Γ := p₀ + t • τ
  have hp_eq : p_Γ + ρ • n = p := orthonormal_frame_decomp hn hτ horth p₀ p
  have hpde_nhds : helmholtzPdeOp k u =ᶠ[𝓝 p_Γ] f := by
    filter_upwards [hU_open.mem_nhds hp_foot] with x hx using hpde x hx
  obtain ⟨hj0, hj1, hj2, hj3, hj4⟩ :=
    edgeNormalJets_eq_iteratedDeriv hn hτ horth k t (hu.of_le (by norm_num)) hpde_nhds
  let φ : ℝ → ℂ := fun σ ↦ u (p_Γ + σ • n)
  have hφ : ContDiff ℝ 5 φ := hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hφ_eq : (fun σ : ℝ ↦ u (p₀ + t • τ + σ • n)) = φ := rfl
  have hext_eq : edgeTaylorExt k f p₀ n τ (fun s ↦ u (p₀ + s • τ))
      (fun s ↦ normalDeriv u n (p₀ + s • τ)) p =
      normalTaylorPoly4 (φ 0) (iteratedDeriv 1 φ 0) (iteratedDeriv 2 φ 0)
        (iteratedDeriv 3 φ 0) (iteratedDeriv 4 φ 0) ρ := by
    rw [edgeTaylorExt_def, ← hj0, ← hj1, ← hj2, ← hj3, ← hj4, hφ_eq]
    rfl
  have hup_eq : u p = φ ρ := by dsimp [φ]; rw [hp_eq]
  rw [hext_eq, hup_eq]
  refine norm_normalTaylorPoly4_sub_le hφ fun σ hσ ↦ ?_
  rw [iteratedDeriv_ray_eq_along hu le_rfl p_Γ n σ]
  have hrep : ∀ w ∈ List.replicate 5 n, ‖w‖ ≤ 1 := by
    intro w hw; rw [(List.mem_replicate.mp hw).2, hn]
  have hnorm_along : ‖TauCeti.iteratedFDerivAlong ℝ (List.replicate 5 n) u (p_Γ + σ • n)‖ ≤
      ‖iteratedFDeriv ℝ 5 u (p_Γ + σ • n)‖ := by
    have hb := norm_iteratedFDeriv_along_le 0 (List.replicate 5 n)
      (by simpa [List.length_replicate] using hu) hrep (p_Γ + σ • n)
    simpa [List.length_replicate] using hb
  refine hnorm_along.trans (hM₅ (p_Γ + σ • n) ?_)
  change p_Γ + σ • n ∈ segment ℝ p_Γ p
  rw [← hp_eq]
  exact ray_point_mem_segment p_Γ n hσ

/-- **Fifth-Order Boundary Extension Accuracy Theorem (Segment Form)**: if `u` is `C⁵`, solves
`helmholtzPdeOp k u = f` on an open set `U` containing the boundary footpoint `p_Γ(q)` on side
`sideIdx q`, and satisfies `‖D⁵ u‖ ≤ M₅` along the normal segment from `p_Γ(q)` to `nodeCoord q`,
then for the exact Cauchy trace `ξ = squareCauchyTrace center halfSide u`,
`‖extOp ... ξ f q - u (nodeCoord q)‖ ≤ (M₅ / 120) * |ρ(q)| ^ 5`. -/
theorem extOp_error_bound {ι : Type*} {u f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι) (q : ↥γ)
    (hu : ContDiff ℝ 5 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U)
    (hp_foot : extSideFootpoint center halfSide (sideIdx q.1) (nodeCoord q.1) ∈ U)
    (hpde : ∀ p ∈ U, helmholtzPdeOp k u p = f p)
    {M₅ : ℝ}
    (hM₅ : ∀ p ∈ segment ℝ (extSideFootpoint center halfSide (sideIdx q.1) (nodeCoord q.1))
      (nodeCoord q.1), ‖iteratedFDeriv ℝ 5 u p‖ ≤ M₅) :
    let ξ := squareCauchyTrace center halfSide u
    let ρ := extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1)
    ‖extOp k center halfSide nodeCoord sideIdx γ ξ f q - u (nodeCoord q.1)‖ ≤
      (M₅ / 120) * |ρ| ^ 5 := by
  intro ξ ρ
  let s := sideIdx q.1
  rw [extOp_apply]
  have hfoot_eq : extSideOrigin center halfSide s +
      ⟪nodeCoord q.1 - extSideOrigin center halfSide s, extSideTangent s⟫_ℝ • extSideTangent s =
      extSideFootpoint center halfSide s (nodeCoord q.1) := by
    rw [inner_sub_extSideOrigin_tangent, extSideFootpoint_def]
  have hbound := edgeTaylorExt_error_bound (p₀ := extSideOrigin center halfSide s)
    (n := extSideNormal s) (τ := extSideTangent s) (p := nodeCoord q.1)
    (norm_extSideNormal s) (norm_extSideTangent s) (inner_extSideNormal_extSideTangent s)
    k hu hU_open (by rwa [hfoot_eq]) hpde (by rwa [hfoot_eq])
  rwa [inner_sub_extSideOrigin_normal] at hbound

/-- **Fifth-Order Boundary Extension Accuracy Theorem (Open Convex Neighborhood Form)**: if `u` is
`C⁵` and solves `helmholtzPdeOp k u = f` with `‖D⁵ u‖ ≤ M₅` on an open convex set `U` containing
both `extSideFootpoint center halfSide (sideIdx q) (nodeCoord q)` and `nodeCoord q`, then
`‖extOp ... ξ f q - u (nodeCoord q)‖ ≤ (M₅ / 120) * |ρ(q)| ^ 5`. -/
theorem extOp_error_bound_of_convex {ι : Type*} {u f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι) (q : ↥γ)
    (hu : ContDiff ℝ 5 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hp_foot : extSideFootpoint center halfSide (sideIdx q.1) (nodeCoord q.1) ∈ U)
    (hp_node : nodeCoord q.1 ∈ U)
    (hpde : ∀ p ∈ U, helmholtzPdeOp k u p = f p)
    {M₅ : ℝ} (hM₅ : ∀ p ∈ U, ‖iteratedFDeriv ℝ 5 u p‖ ≤ M₅) :
    let ξ := squareCauchyTrace center halfSide u
    let ρ := extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1)
    ‖extOp k center halfSide nodeCoord sideIdx γ ξ f q - u (nodeCoord q.1)‖ ≤
      (M₅ / 120) * |ρ| ^ 5 :=
  extOp_error_bound k center halfSide nodeCoord sideIdx γ q hu hU_open hp_foot hpde
    fun p hp ↦ hM₅ p (hU_conv.segment_subset hp_foot hp_node hp)

/-- Uniform `(M₅ * C ^ 5 / 120) * h ^ 5` boundary extension error bound at every grid boundary node
`q ∈ γ` lying within normal distance `C * h` of its assigned square side. -/
theorem extOp_error_bound_of_dist_le {ι : Type*} {u f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (hu : ContDiff ℝ 5 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hpde : ∀ p ∈ U, helmholtzPdeOp k u p = f p)
    {M₅ C h : ℝ} (_hM₅_nn : 0 ≤ M₅) (_hC : 0 ≤ C) (_hh : 0 ≤ h)
    (hM₅ : ∀ p ∈ U, ‖iteratedFDeriv ℝ 5 u p‖ ≤ M₅)
    (hγ_mem : ∀ q : ↥γ,
      extSideFootpoint center halfSide (sideIdx q.1) (nodeCoord q.1) ∈ U ∧ nodeCoord q.1 ∈ U)
    (hγ_dist : ∀ q : ↥γ,
      |extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1)| ≤ C * h) (q : ↥γ) :
    ‖extOp k center halfSide nodeCoord sideIdx γ (squareCauchyTrace center halfSide u) f q -
        u (nodeCoord q.1)‖ ≤ (M₅ * C ^ 5 / 120) * h ^ 5 := by
  have hb := extOp_error_bound_of_convex k center halfSide nodeCoord sideIdx γ q hu hU_open hU_conv
    (hγ_mem q).1 (hγ_mem q).2 hpde hM₅
  have hpow : |extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1)| ^ 5 ≤
      (C * h) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) (hγ_dist q) 5
  calc
    ‖extOp k center halfSide nodeCoord sideIdx γ (squareCauchyTrace center halfSide u) f q -
        u (nodeCoord q.1)‖
      ≤ (M₅ / 120) * |extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1)| ^ 5 := hb
    _ ≤ (M₅ / 120) * (C * h) ^ 5 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (M₅ * C ^ 5 / 120) * h ^ 5 := by ring

/-- **Asymptotic $\mathcal{O}(h^5)$ Boundary Extension Theorem**: for any `C⁵` function `u` solving
`helmholtzPdeOp k u = f` on an open neighborhood `U` of the closed square of center `center` and
half-side `halfSide ≥ 0`, and any `h`-indexed family of grid boundary nodes `nodeCoord h` on side
`sideIdx h` whose tangential coordinates satisfy `|t(h)| ≤ halfSide + C * h` and whose signed normal
distances satisfy `|ρ(h)| ≤ C * h`, if `nodeCoord h` and its footpoint lie in `U` for sufficiently
small `h > 0`, then the equation-based extension error is $\mathcal{O}(h^5)$ as $h \to 0^+$. -/
theorem extOp_error_isBigO {ι : ℝ → Type*} {u f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) {halfSide C : ℝ} (hr : 0 ≤ halfSide) (hC : 0 ≤ C)
    (nodeCoord : ∀ h : ℝ, ι h → EuclideanSpace ℝ (Fin 2))
    (sideIdx : ∀ h : ℝ, ι h → Fin 4)
    (γ : ∀ h : ℝ, Finset (ι h))
    (q : ∀ h : ℝ, ↥(γ h))
    (hu : ContDiff ℝ 5 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U)
    (hpde : ∀ p ∈ U, helmholtzPdeOp k u p = f p)
    (hfoot_mem : ∀ᶠ h : ℝ in 𝓝[>] 0,
      extSideFootpoint center halfSide (sideIdx h (q h).1) (nodeCoord h (q h).1) ∈ U)
    (htang_le : ∀ᶠ h : ℝ in 𝓝[>] 0,
      |extSideTangentParam center (sideIdx h (q h).1) (nodeCoord h (q h).1)| ≤ halfSide + C * h)
    (hdist_le : ∀ᶠ h : ℝ in 𝓝[>] 0,
      |extSideSignedDist center halfSide (sideIdx h (q h).1) (nodeCoord h (q h).1)| ≤ C * h) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h : ℝ ↦
        extOp k center halfSide (nodeCoord h) (sideIdx h) (γ h)
            (squareCauchyTrace center halfSide u) f (q h) -
          u (nodeCoord h (q h).1))
      (fun h : ℝ ↦ h ^ 5) := by
  let R : ℝ := 2 * halfSide + 2 * C + 1
  have hcont5 : Continuous (fun p ↦ ‖iteratedFDeriv ℝ 5 u p‖) :=
    (hu.continuous_iteratedFDeriv (by norm_num)).norm
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall center R).exists_bound_of_continuousOn hcont5.continuousOn
  let M₅ : ℝ := |M|
  refine Asymptotics.IsBigO.of_bound ((M₅ * C ^ 5) / 120) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hfoot_mem, htang_le, hdist_le] with
    h ⟨hh_pos, hh_le1⟩ hfoot htang hdist
  let s := sideIdx h (q h).1
  let p_Γ := extSideFootpoint center halfSide s (nodeCoord h (q h).1)
  let p_q := nodeCoord h (q h).1
  have hp_Γ_ball : p_Γ ∈ Metric.closedBall center R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : p_Γ - center = halfSide • extSideNormal s +
        (extSideTangentParam center s p_q) • extSideTangent s := by
      dsimp only [p_Γ]; rw [extSideFootpoint_def, extSideOrigin_def]; abel
    rw [hdiff]
    calc
      ‖halfSide • extSideNormal s + (extSideTangentParam center s p_q) • extSideTangent s‖
        ≤ ‖halfSide • extSideNormal s‖ +
            ‖(extSideTangentParam center s p_q) • extSideTangent s‖ := norm_add_le _ _
      _ = |halfSide| + |extSideTangentParam center s p_q| := by
        simp [norm_smul]
      _ ≤ halfSide + (halfSide + C * 1) := by
        rw [abs_of_nonneg hr]
        linarith [htang, mul_le_mul_of_nonneg_left hh_le1 hC]
      _ ≤ R := by dsimp [R]; linarith
  have hp_q_ball : p_q ∈ Metric.closedBall center R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsplit : p_q - center = (p_Γ - center) + (p_q - p_Γ) := by abel
    rw [hsplit]
    have hp_Γ_le : ‖p_Γ - center‖ ≤ 2 * halfSide + C := by
      have hdiff : p_Γ - center = halfSide • extSideNormal s +
          (extSideTangentParam center s p_q) • extSideTangent s := by
        dsimp only [p_Γ]; rw [extSideFootpoint_def, extSideOrigin_def]; abel
      rw [hdiff]
      calc
        ‖halfSide • extSideNormal s + (extSideTangentParam center s p_q) • extSideTangent s‖
          ≤ ‖halfSide • extSideNormal s‖ +
              ‖(extSideTangentParam center s p_q) • extSideTangent s‖ := norm_add_le _ _
        _ = halfSide + |extSideTangentParam center s p_q| := by
          simp [norm_smul, abs_of_nonneg hr]
        _ ≤ 2 * halfSide + C := by linarith [htang, mul_le_mul_of_nonneg_left hh_le1 hC]
    have hp_sub : ‖p_q - p_Γ‖ ≤ C := by
      rw [norm_sub_extSideFootpoint]
      linarith [hdist, mul_le_mul_of_nonneg_left hh_le1 hC]
    calc
      ‖(p_Γ - center) + (p_q - p_Γ)‖ ≤ ‖p_Γ - center‖ + ‖p_q - p_Γ‖ := norm_add_le _ _
      _ ≤ (2 * halfSide + C) + C := add_le_add hp_Γ_le hp_sub
      _ ≤ R := by dsimp [R]; linarith
  have hseg_M₅ : ∀ p ∈ segment ℝ p_Γ p_q, ‖iteratedFDeriv ℝ 5 u p‖ ≤ M₅ := fun p hp ↦ by
    have hmem : p ∈ Metric.closedBall center R :=
      (convex_closedBall center R).segment_subset hp_Γ_ball hp_q_ball hp
    simpa only [Real.norm_eq_abs, abs_norm] using (hM p hmem).trans (le_abs_self M)
  have hb := extOp_error_bound k center halfSide (nodeCoord h) (sideIdx h) (γ h) (q h) hu hU_open
    hfoot hpde hseg_M₅
  have hpow : |extSideSignedDist center halfSide s p_q| ^ 5 ≤ (C * h) ^ 5 :=
    pow_le_pow_left₀ (abs_nonneg _) hdist 5
  have hfinal :
      ‖extOp k center halfSide (nodeCoord h) (sideIdx h) (γ h)
          (squareCauchyTrace center halfSide u) f (q h) - u p_q‖ ≤
        ((M₅ * C ^ 5) / 120) * |h ^ 5| := by
    rw [abs_pow, abs_of_pos hh_pos]
    calc
      ‖extOp k center halfSide (nodeCoord h) (sideIdx h) (γ h)
          (squareCauchyTrace center halfSide u) f (q h) - u p_q‖
        ≤ (M₅ / 120) * |extSideSignedDist center halfSide s p_q| ^ 5 := hb
      _ ≤ (M₅ / 120) * (C * h) ^ 5 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((M₅ * C ^ 5) / 120) * h ^ 5 := by ring
  simpa only [Real.norm_eq_abs] using hfinal

/-- Global specialization of `extOp_error_isBigO` when `f = helmholtzPdeOp k u` on `ℝ²`: for any
`C⁵` field `u` and grid boundary node family within distance `C * h` of the square boundary, the
extension error is $\mathcal{O}(h^5)$ as $h \to 0^+$. -/
theorem extOp_error_isBigO_global {ι : ℝ → Type*} {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) {halfSide C : ℝ} (hr : 0 ≤ halfSide) (hC : 0 ≤ C)
    (nodeCoord : ∀ h : ℝ, ι h → EuclideanSpace ℝ (Fin 2))
    (sideIdx : ∀ h : ℝ, ι h → Fin 4)
    (γ : ∀ h : ℝ, Finset (ι h))
    (q : ∀ h : ℝ, ↥(γ h))
    (hu : ContDiff ℝ 5 u)
    (htang_le : ∀ᶠ h : ℝ in 𝓝[>] 0,
      |extSideTangentParam center (sideIdx h (q h).1) (nodeCoord h (q h).1)| ≤ halfSide + C * h)
    (hdist_le : ∀ᶠ h : ℝ in 𝓝[>] 0,
      |extSideSignedDist center halfSide (sideIdx h (q h).1) (nodeCoord h (q h).1)| ≤ C * h) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h : ℝ ↦
        extOp k center halfSide (nodeCoord h) (sideIdx h) (γ h)
            (squareCauchyTrace center halfSide u) (helmholtzPdeOp k u) (q h) -
          u (nodeCoord h (q h).1))
      (fun h : ℝ ↦ h ^ 5) :=
  extOp_error_isBigO k center hr hC nodeCoord sideIdx γ q hu isOpen_univ (fun _ _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ mem_univ _) htang_le hdist_le

/-- Exact zero-error benchmark on biquadratic/quartic polynomials: for any constant field `c : ℂ` on
`baseSquare = (-1, 1)²` (`center = 0`, `halfSide = 1`) with `f = helmholtzPdeOp k (fun _ ↦ c)`,
`extOp` reproduces `c` with zero truncation error at every discrete boundary node regardless of step
size. -/
theorem extOp_const_exact {ι : Type*} (k c : ℂ) (nodeCoord : ι → EuclideanSpace ℝ (Fin 2))
    (sideIdx : ι → Fin 4) (γ : Finset ι) (q : ↥γ) :
    extOp k 0 1 nodeCoord sideIdx γ
        (squareCauchyTrace 0 1 (fun _ ↦ c)) (helmholtzPdeOp k (fun _ ↦ c)) q = c := by
  have hu : ContDiff ℝ 5 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) := contDiff_const
  have hM0 : ∀ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      ‖iteratedFDeriv ℝ 5 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) p‖ ≤ 0 := fun p _ ↦ by
    rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp
  have hb := extOp_error_bound_of_convex k 0 1 nodeCoord sideIdx γ q hu isOpen_univ convex_univ
    (mem_univ _) (mem_univ _) (fun _ _ ↦ rfl) hM0
  dsimp only at hb
  rw [zero_div, zero_mul, norm_le_zero_iff, sub_eq_zero] at hb
  exact hb

end Papers.arxiv_2103_12172

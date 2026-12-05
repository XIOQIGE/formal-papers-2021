module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tee-How Loo, Avik De, "A classification of
   conformally flat generalized Ricci recurrent pseudo-Riemannian manifolds", arXiv:2107.05389
   (v1), https://arxiv.org/abs/2107.05389, DOI: https://doi.org/10.1142/S0219887822500232.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2107_05389.Section2Conformal

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Non-Lightlike Recurrence Case for Conformally Flat `(GR)_n` Pseudo-Riemannian Manifolds

Pointwise and local differential analysis of the timelike and spacelike recurrence regime
(`g(A♯, A♯) ≠ 0`) on locally conformally flat generalized Ricci recurrent pseudo-Riemannian
manifolds of dimension `n ≥ 3`, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_05389.two_mul_eps_alpha_ricciTensor_sharp_unit_eq`,
  `two_mul_eps_alpha_unit_ricciTensor_sub_eq`, `two_mul_alpha_ricciTensor_eq_of_unit_decomp`:
  pointwise Ricci identities under a unit-norm decomposition `A_x = ε α(x) U_x` with `ε² = 1` and
  `g_x(U_x♯, U_x♯) = ε`.
- `Papers.arxiv_2107_05389.oneForm_B_eq_eps_beta_smul`: collinearity `B_x = ε B_x(U_x♯) U_x` of
  the auxiliary recurrence 1-form `B` with `U` from skew-symmetrization.
- `Papers.arxiv_2107_05389.two_mul_ricciTensor_eq_of_unit_decomp`,
  `mvfderiv_scalarCurvature_eq_of_unit_decomp`, `two_mul_ricciTensor_sharp_unit_eq`: explicit
  formulas for the Ricci tensor, `dR`, and `Ric(U♯, ·)` in terms of `R` and `λ = B(U♯) / α`.
- `Papers.arxiv_2107_05389.mvfderiv_lambda_eq_zero_of_unit_decomp`,
  `scalarCurvature_add_dim_mul_lambda_eq_zero_of_unit_decomp`,
  `ricciTensor_eq_neg_lambda_mul_of_unit_decomp`: vanishing differential `dλ = 0`, refutation of
  the `R + n λ ≠ 0` branch via parallelity of `U♯`, and the resulting Einstein relation
  `Ric_x = -λ(x) g_x`.
- `Papers.arxiv_2107_05389.ricciTensor_eq_scalarCurvature_div_of_normSq_ne_zero`: at any point
  `x` where `g_x(A_x♯, A_x♯) ≠ 0`, the Ricci tensor satisfies `Ric_x = (R(x) / n) g_x`.

## Source correspondence

- `main.tex` (`arXiv:2107.05389v1`), Section 2, Case (I),
  lines 124--212:
  - Eq. (8): `two_mul_eps_alpha_ricciTensor_sharp_unit_eq`.
  - Eq. (9): `two_mul_eps_alpha_unit_ricciTensor_sub_eq`.
  - Eq. (10): `two_mul_alpha_ricciTensor_eq_of_unit_decomp`.
  - Eq. (11): `oneForm_B_eq_eps_beta_smul`.
  - Eq. (12): `two_mul_ricciTensor_eq_of_unit_decomp`.
  - Eq. (13): `mvfderiv_scalarCurvature_eq_of_unit_decomp`.
  - Eq. (14): `two_mul_ricciTensor_sharp_unit_eq`.
  - Eq. (15): `mvfderiv_lambda_eq_zero_of_unit_decomp`.
  - Subcase (a), lines 190--202: `scalarCurvature_add_dim_mul_lambda_eq_zero_of_unit_decomp`.
  - Subcase (b), lines 203--212: `ricciTensor_eq_neg_lambda_mul_of_unit_decomp` and
    `ricciTensor_eq_scalarCurvature_div_of_normSq_ne_zero`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology Papers.arxiv_2107_05389

noncomputable section

namespace Papers.arxiv_2107_05389

/-! ### 1. Pointwise Unit-Decomposition Identities -/

section PointwiseUnitDecomp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {A B U : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}

omit [T2Space M] in
private theorem sharp_eq_smul_of_eq_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} {c : ℝ}
    (hAU : A x = c • U x) :
    g.sharp x (A x) = c • g.sharp x (U x) := by
  rw [hAU, ContinuousLinearMap.toLinearMap_smul, map_smul]

omit [T2Space M] in
private theorem apply_sharp_self_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} {ε : ℝ}
    (hU_unit : g x (g.sharp x (U x)) (g.sharp x (U x)) = ε) :
    U x (g.sharp x (U x)) = ε := by
  have h : g x (g.sharp x (U x)) (g.sharp x (U x)) = U x (g.sharp x (U x)) :=
    g.apply_sharp_apply x (U x) (g.sharp x (U x))
  exact h.symm.trans hU_unit

private theorem ne_zero_of_sq_eq_one {ε : ℝ} (hε : ε ^ 2 = 1) : ε ≠ 0 := by
  rintro rfl; norm_num at hε

private theorem mul_self_eq_one_of_sq_eq_one {ε : ℝ} (hε : ε ^ 2 = 1) : ε * ε = 1 := by
  linear_combination hε

/-- Pointwise contracted Bianchi Ricci identity under `A_x = (ε α(x)) U_x`:
`2 ε α(x) Ric_x(U_x♯, v) = ε α(x) R(x) U_x(v) + (n - 2) B_x(v)`. -/
theorem two_mul_eps_alpha_ricciTensor_sharp_unit_eq
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} {α : M → ℝ} {x : M}
    (hAU : A x = (ε * α x) • U x) (v : TangentSpace I x) :
    2 * ε * α x * g.leviCivitaConnection.ricciTensor x (g.sharp x (U x)) v =
      ε * α x * g.scalarCurvature g.leviCivitaConnection x * U x v +
        ((Module.finrank ℝ E : ℝ) - 2) * B x v := by
  have h8 := two_mul_ricciTensor_sharp_eq_of_isGeneralizedRicciRecurrentEq hgr x v
  rw [sharp_eq_smul_of_eq_smul g hAU, hAU] at h8
  simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul] at h8
  linarith

/-- Pointwise antisymmetrized Ricci identity under `A_x = (ε α(x)) U_x` on a locally conformally
flat `(GR)_n` manifold of dimension `n ≥ 3`. -/
theorem two_mul_eps_alpha_unit_ricciTensor_sub_eq
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} {α : M → ℝ} {x : M}
    (hAU : A x = (ε * α x) • U x) (u v w : TangentSpace I x) :
    2 * ((Module.finrank ℝ E : ℝ) - 1) * ε * α x *
        (U x u * g.leviCivitaConnection.ricciTensor x v w -
          U x v * g.leviCivitaConnection.ricciTensor x u w) =
      ε * α x *
          (g.scalarCurvature g.leviCivitaConnection x * U x u * g x v w -
            g.scalarCurvature g.leviCivitaConnection x * U x v * g x u w) -
        ((Module.finrank ℝ E : ℝ) - 2) * B x u * g x v w +
        ((Module.finrank ℝ E : ℝ) - 2) * B x v * g x u w := by
  have h9 := oneForm_ricciTensor_sub_eq_of_isLocallyConformallyFlat hcf hn hgr x u v w
  rw [hAU] at h9
  simp only [smul_apply, smul_eq_mul] at h9
  linarith

/-- Transvecting the antisymmetrized unit Ricci identity with `U_x♯` expresses `2(n - 1) α(x) Ric_x`
as a linear combination of `g_x`, `U_x ⊗ U_x`, `B_x ⊗ U_x`, and `U_x ⊗ B_x`. -/
theorem two_mul_alpha_ricciTensor_eq_of_unit_decomp
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} (hε : ε ^ 2 = 1)
    {α : M → ℝ} {x : M} (hAU : A x = (ε * α x) • U x)
    (hU_unit : g x (g.sharp x (U x)) (g.sharp x (U x)) = ε)
    (v w : TangentSpace I x) :
    2 * ((Module.finrank ℝ E : ℝ) - 1) * α x * g.leviCivitaConnection.ricciTensor x v w =
      (α x * g.scalarCurvature g.leviCivitaConnection x -
          ((Module.finrank ℝ E : ℝ) - 2) * B x (g.sharp x (U x))) * g x v w +
        ((Module.finrank ℝ E : ℝ) - 2) *
          (ε * α x * g.scalarCurvature g.leviCivitaConnection x * U x v * U x w +
            U x w * B x v + ((Module.finrank ℝ E : ℝ) - 1) * U x v * B x w) := by
  let ξ := g.sharp x (U x)
  have hUξ : U x ξ = ε := apply_sharp_self_eq g hU_unit
  have hgξ : g x ξ w = U x w := g.apply_sharp_apply x (U x) w
  have h9b := two_mul_eps_alpha_unit_ricciTensor_sub_eq hcf hn hgr hAU ξ v w
  have h8b := two_mul_eps_alpha_ricciTensor_sharp_unit_eq hgr hAU w
  change 2 * ε * α x * g.leviCivitaConnection.ricciTensor x ξ w = _ at h8b
  rw [hUξ, hgξ] at h9b
  linear_combination h9b + ((Module.finrank ℝ E : ℝ) - 1) * U x v * h8b -
    (2 * ((Module.finrank ℝ E : ℝ) - 1) * α x * g.leviCivitaConnection.ricciTensor x v w -
      α x * g.scalarCurvature g.leviCivitaConnection x * g x v w) * hε

/-- **Collinearity of `B_x` and `U_x`**: skew-symmetrizing the unit Ricci decomposition in
dimension `n ≥ 3` yields `B_x = (ε B_x(U_x♯)) U_x`. -/
theorem oneForm_B_eq_eps_beta_smul
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} (hε : ε ^ 2 = 1)
    {α : M → ℝ} {x : M} (hAU : A x = (ε * α x) • U x)
    (hU_unit : g x (g.sharp x (U x)) (g.sharp x (U x)) = ε) :
    B x = (ε * B x (g.sharp x (U x))) • U x := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  let ξ := g.sharp x (U x)
  have hUξ : U x ξ = ε := apply_sharp_self_eq g hU_unit
  ext w
  have h10_ξw := two_mul_alpha_ricciTensor_eq_of_unit_decomp hcf hn hgr hε hAU hU_unit ξ w
  have h10_wξ := two_mul_alpha_ricciTensor_eq_of_unit_decomp hcf hn hgr hε hAU hU_unit w ξ
  rw [g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x w ξ,
    g.apply_comm x w ξ] at h10_wξ
  have hskew : ((Module.finrank ℝ E : ℝ) - 2) * ((Module.finrank ℝ E : ℝ) - 2) *
      (U x ξ * B x w - U x w * B x ξ) = 0 := by linarith
  have hrel : U x ξ * B x w - U x w * B x ξ = 0 :=
    (mul_eq_zero.mp hskew).resolve_left (mul_ne_zero hn2 hn2)
  rw [hUξ] at hrel
  simp only [smul_apply, smul_eq_mul]
  change B x w = ε * B x ξ * U x w
  linear_combination ε * hrel - B x w * hε

/-- **Rank-one perturbation form of the Ricci tensor** under a non-degenerate unit decomposition
`A_x = (ε α(x)) U_x` (`α(x) ≠ 0`):
`2(n - 1) Ric_x = (R(x) - (n - 2) λ) g_x + (n - 2)(R(x) + n λ) ε (U_x ⊗ U_x)`
with `λ = B_x(U_x♯) / α(x)`. -/
theorem two_mul_ricciTensor_eq_of_unit_decomp
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} (hε : ε ^ 2 = 1)
    {α : M → ℝ} {x : M} (hAU : A x = (ε * α x) • U x)
    (hU_unit : g x (g.sharp x (U x)) (g.sharp x (U x)) = ε) (hαx : α x ≠ 0)
    (v w : TangentSpace I x) :
    2 * ((Module.finrank ℝ E : ℝ) - 1) * g.leviCivitaConnection.ricciTensor x v w =
      (g.scalarCurvature g.leviCivitaConnection x -
          ((Module.finrank ℝ E : ℝ) - 2) * (B x (g.sharp x (U x)) / α x)) * g x v w +
        ((Module.finrank ℝ E : ℝ) - 2) *
          (g.scalarCurvature g.leviCivitaConnection x +
            (Module.finrank ℝ E : ℝ) * (B x (g.sharp x (U x)) / α x)) *
          ε * U x v * U x w := by
  have h10 := two_mul_alpha_ricciTensor_eq_of_unit_decomp hcf hn hgr hε hAU hU_unit v w
  have hB := oneForm_B_eq_eps_beta_smul hcf hn hgr hε hAU hU_unit
  set lam₀ : ℝ := B x (g.sharp x (U x)) / α x
  have hβ : B x (g.sharp x (U x)) = lam₀ * α x := (div_mul_cancel₀ _ hαx).symm
  have hBv : B x v = ε * (lam₀ * α x) * U x v := by
    have hv := congrArg (fun φ : TangentSpace I x →L[ℝ] ℝ ↦ φ v) hB
    simpa only [smul_apply, smul_eq_mul, hβ] using hv
  have hBw : B x w = ε * (lam₀ * α x) * U x w := by
    have hw := congrArg (fun φ : TangentSpace I x →L[ℝ] ℝ ↦ φ w) hB
    simpa only [smul_apply, smul_eq_mul, hβ] using hw
  rw [hBv, hBw, hβ] at h10
  apply mul_left_cancel₀ hαx
  linarith

/-- **Differential of scalar curvature** under a non-degenerate unit decomposition:
`dR_x(u) = (R(x) + n λ) α(x) ε U_x(u)` with `λ = B_x(U_x♯) / α(x)`. -/
theorem mvfderiv_scalarCurvature_eq_of_unit_decomp
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} (hε : ε ^ 2 = 1)
    {α : M → ℝ} {x : M} (hAU : A x = (ε * α x) • U x)
    (hU_unit : g x (g.sharp x (U x)) (g.sharp x (U x)) = ε) (hαx : α x ≠ 0)
    (u : TangentSpace I x) :
    mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x u =
      (g.scalarCurvature g.leviCivitaConnection x +
          (Module.finrank ℝ E : ℝ) * (B x (g.sharp x (U x)) / α x)) *
        α x * ε * U x u := by
  have h6 := mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq hgr x u
  have hB := oneForm_B_eq_eps_beta_smul hcf hn hgr hε hAU hU_unit
  set lam₀ : ℝ := B x (g.sharp x (U x)) / α x
  have hβ : B x (g.sharp x (U x)) = lam₀ * α x := (div_mul_cancel₀ _ hαx).symm
  have hBu : B x u = ε * (lam₀ * α x) * U x u := by
    have hu := congrArg (fun φ : TangentSpace I x →L[ℝ] ℝ ↦ φ u) hB
    simpa only [smul_apply, smul_eq_mul, hβ] using hu
  rw [hAU, hBu] at h6
  simp only [smul_apply, smul_eq_mul] at h6
  linarith

/-- **Contraction of the Ricci tensor with `U_x♯`** under a non-degenerate unit decomposition:
`2 Ric_x(U_x♯, v) = (R(x) + (n - 2) λ) U_x(v)` with `λ = B_x(U_x♯) / α(x)`. -/
theorem two_mul_ricciTensor_sharp_unit_eq
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} (hε : ε ^ 2 = 1)
    {α : M → ℝ} {x : M} (hAU : A x = (ε * α x) • U x)
    (hU_unit : g x (g.sharp x (U x)) (g.sharp x (U x)) = ε) (hαx : α x ≠ 0)
    (v : TangentSpace I x) :
    2 * g.leviCivitaConnection.ricciTensor x (g.sharp x (U x)) v =
      (g.scalarCurvature g.leviCivitaConnection x +
          ((Module.finrank ℝ E : ℝ) - 2) * (B x (g.sharp x (U x)) / α x)) * U x v := by
  have h8b := two_mul_eps_alpha_ricciTensor_sharp_unit_eq hgr hAU v
  have hB := oneForm_B_eq_eps_beta_smul hcf hn hgr hε hAU hU_unit
  set lam₀ : ℝ := B x (g.sharp x (U x)) / α x
  have hβ : B x (g.sharp x (U x)) = lam₀ * α x := (div_mul_cancel₀ _ hαx).symm
  have hBv : B x v = ε * (lam₀ * α x) * U x v := by
    have hv := congrArg (fun φ : TangentSpace I x →L[ℝ] ℝ ↦ φ v) hB
    simpa only [smul_apply, smul_eq_mul, hβ] using hv
  rw [hBv] at h8b
  have hε0 : ε ≠ 0 := ne_zero_of_sq_eq_one hε
  apply mul_left_cancel₀ (mul_ne_zero hε0 hαx)
  linarith

end PointwiseUnitDecomp

/-! ### 2. Local Covariant Differentiation and Subcase Analysis -/

section LocalUnitDecomp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {A B U : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}

omit [T2Space M] in
private theorem apply_cov_sharp_self_eq_zero {ε : ℝ} {x : M}
    (hU_loc : ∀ᶠ y in 𝓝 x, g y (g.sharp y (U y)) (g.sharp y (U y)) = ε)
    (u : TangentSpace I x) :
    g x (g.leviCivitaConnection (fun y ↦ g.sharp y (U y)) x u) (g.sharp x (U x)) = 0 := by
  let ξ : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (U y)
  have hξ : MDiffAt (T% ξ) x := (contMDiff_sharp_oneForm g U).mdifferentiableAt (by simp)
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hξ hξ u
  have hconst : (fun y ↦ g y (ξ y) (ξ y)) =ᶠ[𝓝 x] fun _ ↦ ε := hU_loc
  rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply, g.apply_comm x (ξ x)] at hm
  linarith

omit [T2Space M] in
private theorem contMDiffAt_lambda_of_ne_zero {α : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) ∞ α)
    {x : M} (hαx : α x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ B y (g.sharp y (U y)) / α y) x :=
  ((contMDiff_oneForm_apply B (contMDiff_sharp_oneForm g U)) x).div₀ (hα x) hαx

/-- Comparing the covariant derivative of the rank-one Ricci formula with the `(GR)_n` recurrence
equation cancels `dR` and isolates `dλ` and `∇(U ⊗ U)`. -/
private theorem neg_mvfderiv_lambda_mul_add_eq_zero
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} (hε : ε ^ 2 = 1)
    {α : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) ∞ α) {x : M}
    (hloc : ∀ᶠ y in 𝓝 x,
      A y = (ε * α y) • U y ∧ g y (g.sharp y (U y)) (g.sharp y (U y)) = ε ∧ α y ≠ 0)
    (u v w : TangentSpace I x) :
    let cov := g.leviCivitaConnection;
    let lam : M → ℝ := fun y ↦ B y (g.sharp y (U y)) / α y;
    -mvfderiv I lam x u * g x v w +
        (Module.finrank ℝ E : ℝ) * mvfderiv I lam x u * ε * U x v * U x w +
        (g.scalarCurvature cov x + (Module.finrank ℝ E : ℝ) * lam x) * ε *
          (g x (cov (fun y ↦ g.sharp y (U y)) x u) v * U x w +
            U x v * g x (cov (fun y ↦ g.sharp y (U y)) x u) w) = 0 := by
  dsimp only
  let cov := g.leviCivitaConnection
  let R := g.scalarCurvature cov
  let ξ : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (U y)
  let lam : M → ℝ := fun y ↦ B y (ξ y) / α y
  let n : ℝ := Module.finrank ℝ E
  have hn' : (3 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn2 : n - 2 ≠ 0 := by linarith
  have hε_mul : ε * ε = 1 := mul_self_eq_one_of_sq_eq_one hε
  obtain ⟨hAUx, hU_unitx, hαx⟩ := hloc.self_of_nhds
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hξd : MDiffAt (T% ξ) x := (contMDiff_sharp_oneForm g U).mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hRd : MDiffAt R x := (contMDiff_scalarCurvature g).mdifferentiableAt (by simp)
  have hlamd : MDiffAt lam x := (contMDiffAt_lambda_of_ne_zero hα hαx).mdifferentiableAt (by simp)
  have hgVWd : MDiffAt (fun y ↦ g y (V y) (W y)) x := g.mdifferentiableAt_apply hVd hWd
  have hUVd : MDiffAt (fun y ↦ U y (V y)) x := (contMDiff_oneForm_apply U hV).mdifferentiableAt
    (by simp)
  have hUWd : MDiffAt (fun y ↦ U y (W y)) x := (contMDiff_oneForm_apply U hW).mdifferentiableAt
    (by simp)
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hdUV : mvfderiv I (fun y ↦ U y (V y)) x u =
      g x (cov ξ x u) (V x) + U x (cov V x u) := by
    have hfun : (fun y ↦ U y (V y)) = fun y ↦ g y (ξ y) (V y) :=
      funext fun y ↦ (g.apply_sharp_apply y (U y) (V y)).symm
    rw [hfun, hmc.mvfderiv_eq hξd hVd u, g.apply_sharp_apply]
    rfl
  have hdUW : mvfderiv I (fun y ↦ U y (W y)) x u =
      g x (cov ξ x u) (W x) + U x (cov W x u) := by
    have hfun : (fun y ↦ U y (W y)) = fun y ↦ g y (ξ y) (W y) :=
      funext fun y ↦ (g.apply_sharp_apply y (U y) (W y)).symm
    rw [hfun, hmc.mvfderiv_eq hξd hWd u, g.apply_sharp_apply]
    rfl
  let c₁ : M → ℝ := fun y ↦ R y - (n - 2) * lam y
  let c₂ : M → ℝ := fun y ↦ (n - 2) * (R y + n * lam y) * ε
  have hc₁d : MDiffAt c₁ x := hRd.sub (mdifferentiableAt_const.mul hlamd)
  have hc₂d : MDiffAt c₂ x :=
    (mdifferentiableAt_const.mul (hRd.add (mdifferentiableAt_const.mul hlamd))).mul
      mdifferentiableAt_const
  have hdc₁ : mvfderiv I c₁ x u = mvfderiv I R x u - (n - 2) * mvfderiv I lam x u := by
    change mvfderiv I (R - (fun _ ↦ n - 2) * lam) x u = _
    rw [mvfderiv_sub hRd (mdifferentiableAt_const.mul hlamd),
      mvfderiv_mul mdifferentiableAt_const hlamd]
    simp only [mvfderiv_const, sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul,
      mul_zero, add_zero]
  have hdc₂ : mvfderiv I c₂ x u =
      (n - 2) * (mvfderiv I R x u + n * mvfderiv I lam x u) * ε := by
    have hRn : mvfderiv I (R + (fun _ ↦ n) * lam) x u =
        mvfderiv I R x u + n * mvfderiv I lam x u := by
      rw [mvfderiv_add hRd (mdifferentiableAt_const.mul hlamd),
        mvfderiv_mul mdifferentiableAt_const hlamd]
      simp only [mvfderiv_const, add_apply, smul_apply, zero_apply, smul_eq_mul, mul_zero, add_zero]
    change mvfderiv I (((fun _ ↦ n - 2) * (R + (fun _ ↦ n) * lam)) * fun _ ↦ ε) x u = _
    rw [mvfderiv_mul (mdifferentiableAt_const.mul (hRd.add (mdifferentiableAt_const.mul hlamd)))
      mdifferentiableAt_const,
      mvfderiv_mul mdifferentiableAt_const (hRd.add (mdifferentiableAt_const.mul hlamd))]
    simp only [mvfderiv_const, add_apply, smul_apply, zero_apply, smul_eq_mul, Pi.mul_apply,
      Pi.add_apply, mul_zero, zero_add, add_zero, hRn]
    ring
  have h12_ev : (fun y ↦ (2 * (n - 1)) • cov.ricciTensor y (V y) (W y)) =ᶠ[𝓝 x]
      c₁ * (fun y ↦ g y (V y) (W y)) + c₂ * ((fun y ↦ U y (V y)) * fun y ↦ U y (W y)) := by
    filter_upwards [hloc] with y ⟨hAUy, hUy, hαy⟩
    have h12 := two_mul_ricciTensor_eq_of_unit_decomp hcf hn hgr hε hAUy hUy hαy (V y) (W y)
    simp only [Pi.add_apply, Pi.mul_apply, smul_eq_mul, c₁, c₂, R, lam, ξ, n]
    linarith
  have hd_lhs : mvfderiv I (fun y ↦ (2 * (n - 1)) • cov.ricciTensor y (V y) (W y)) x u =
      2 * (n - 1) * (cov.derivRicciTensor x (V x) (W x) u +
        cov.ricciTensor x (cov V x u) (W x) + cov.ricciTensor x (V x) (cov W x u)) := by
    have hsmul := congrArg (fun L ↦ L u)
      (TauCeti.mvfderiv_const_smul_field (I := I) (fun y ↦ cov.ricciTensor y (V y) (W y)) x
        (2 * (n - 1)))
    simp only [smul_apply, smul_eq_mul] at hsmul
    change mvfderiv I (fun y ↦ (2 * (n - 1)) • cov.ricciTensor y (V y) (W y)) x u =
      2 * (n - 1) * mvfderiv I (fun y ↦ cov.ricciTensor y (V y) (W y)) x u at hsmul
    have hD : mvfderiv I (fun y ↦ cov.ricciTensor y (V y) (W y)) x u =
        cov.derivRicciTensor x (V x) (W x) u +
          cov.ricciTensor x (cov V x u) (W x) + cov.ricciTensor x (V x) (cov W x u) := by
      linarith [cov.derivRicciTensor_apply hVd hWd u]
    rw [hsmul, hD]
  have hd_rhs : mvfderiv I
      (c₁ * (fun y ↦ g y (V y) (W y)) + c₂ * ((fun y ↦ U y (V y)) * fun y ↦ U y (W y))) x u =
      (mvfderiv I R x u - (n - 2) * mvfderiv I lam x u) * g x (V x) (W x) +
        c₁ x * (g x (cov V x u) (W x) + g x (V x) (cov W x u)) +
        (n - 2) * (mvfderiv I R x u + n * mvfderiv I lam x u) * ε * U x (V x) * U x (W x) +
        c₂ x * ((g x (cov ξ x u) (V x) + U x (cov V x u)) * U x (W x) +
          U x (V x) * (g x (cov ξ x u) (W x) + U x (cov W x u))) := by
    rw [mvfderiv_add (hc₁d.mul hgVWd) (hc₂d.mul (hUVd.mul hUWd)),
      mvfderiv_mul hc₁d hgVWd, mvfderiv_mul hc₂d (hUVd.mul hUWd), mvfderiv_mul hUVd hUWd]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, hdc₁, hdc₂,
      hmc.mvfderiv_eq hVd hWd u, hdUV, hdUW]
    ring
  have hd_eq : 2 * (n - 1) * (cov.derivRicciTensor x (V x) (W x) u +
      cov.ricciTensor x (cov V x u) (W x) + cov.ricciTensor x (V x) (cov W x u)) =
      (mvfderiv I R x u - (n - 2) * mvfderiv I lam x u) * g x (V x) (W x) +
        c₁ x * (g x (cov V x u) (W x) + g x (V x) (cov W x u)) +
        (n - 2) * (mvfderiv I R x u + n * mvfderiv I lam x u) * ε * U x (V x) * U x (W x) +
        c₂ x * ((g x (cov ξ x u) (V x) + U x (cov V x u)) * U x (W x) +
          U x (V x) * (g x (cov ξ x u) (W x) + U x (cov W x u))) := by
    rw [← hd_lhs, ← hd_rhs, h12_ev.mvfderiv_eq]
  have h12_V := two_mul_ricciTensor_eq_of_unit_decomp hcf hn hgr hε hAUx hU_unitx hαx
    (cov V x u) (W x)
  have h12_W := two_mul_ricciTensor_eq_of_unit_decomp hcf hn hgr hε hAUx hU_unitx hαx
    (V x) (cov W x u)
  have h12_VW := two_mul_ricciTensor_eq_of_unit_decomp hcf hn hgr hε hAUx hU_unitx hαx (V x) (W x)
  have h13 := mvfderiv_scalarCurvature_eq_of_unit_decomp hcf hn hgr hε hAUx hU_unitx hαx u
  have hgr_x := (isGeneralizedRicciRecurrentEq_iff g A B).mp hgr x u (V x) (W x)
  have hAu : A x u = ε * α x * U x u := by
    simpa only [smul_apply, smul_eq_mul, mul_assoc] using
      congrArg (fun φ : TangentSpace I x →L[ℝ] ℝ ↦ φ u) hAUx
  have hBu : B x u = ε * (lam x * α x) * U x u := by
    have hB := congrArg (fun φ : TangentSpace I x →L[ℝ] ℝ ↦ φ u)
      (oneForm_B_eq_eps_beta_smul hcf hn hgr hε hAUx hU_unitx)
    have hβ : B x (g.sharp x (U x)) = lam x * α x := (div_mul_cancel₀ _ hαx).symm
    simpa only [smul_apply, smul_eq_mul, hβ] using hB
  change 2 * (n - 1) * cov.ricciTensor x (cov V x u) (W x) =
    c₁ x * g x (cov V x u) (W x) + c₂ x * U x (cov V x u) * U x (W x) at h12_V
  change 2 * (n - 1) * cov.ricciTensor x (V x) (cov W x u) =
    c₁ x * g x (V x) (cov W x u) + c₂ x * U x (V x) * U x (cov W x u) at h12_W
  have h20 : 2 * (n - 1) * cov.derivRicciTensor x (V x) (W x) u =
      (mvfderiv I R x u - (n - 2) * mvfderiv I lam x u) * g x (V x) (W x) +
        (n - 2) * (mvfderiv I R x u + n * mvfderiv I lam x u) * ε * U x (V x) * U x (W x) +
        (n - 2) * (R x + n * lam x) * ε *
          (g x (cov ξ x u) (V x) * U x (W x) + U x (V x) * g x (cov ξ x u) (W x)) := by
    dsimp only [c₂] at hd_eq h12_V h12_W
    linarith
  have h21 : 2 * (n - 1) * cov.derivRicciTensor x (V x) (W x) u =
      mvfderiv I R x u * (g x (V x) (W x) + (n - 2) * ε * U x (V x) * U x (W x)) := by
    change 2 * (n - 1) * cov.ricciTensor x (V x) (W x) =
      (R x - (n - 2) * lam x) * g x (V x) (W x) +
        (n - 2) * (R x + n * lam x) * ε * U x (V x) * U x (W x) at h12_VW
    change mvfderiv I R x u = (R x + n * lam x) * α x * ε * U x u at h13
    rw [hgr_x, hAu, hBu, h13]
    have hprod : ε * α x * U x u * (2 * (n - 1) * cov.ricciTensor x (V x) (W x)) =
        ε * α x * U x u * ((R x - (n - 2) * lam x) * g x (V x) (W x) +
          (n - 2) * (R x + n * lam x) * ε * U x (V x) * U x (W x)) := by
      rw [h12_VW]
    have hsq_term : (ε * ε) * ((n - 2) * (R x + n * lam x) * α x * U x u * U x (V x) * U x (W x)) =
        (n - 2) * (R x + n * lam x) * α x * U x u * U x (V x) * U x (W x) := by
      rw [hε_mul, one_mul]
    linarith
  have hmul : (n - 2) * (-mvfderiv I lam x u * g x (V x) (W x) +
      n * mvfderiv I lam x u * ε * U x (V x) * U x (W x) +
      (R x + n * lam x) * ε *
        (g x (cov ξ x u) (V x) * U x (W x) + U x (V x) * g x (cov ξ x u) (W x))) = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left hn2

/-- **Vanishing of `dλ`** under a local unit decomposition `A = (ε α) U` (`ε² = 1`, `g(U♯, U♯) = ε`,
`α ≠ 0` near `x`): for `λ(y) = B_y(U_y♯) / α(y)`, `dλ_x = 0`. -/
theorem mvfderiv_lambda_eq_zero_of_unit_decomp
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} (hε : ε ^ 2 = 1)
    {α : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) ∞ α) {x : M}
    (hloc : ∀ᶠ y in 𝓝 x,
      A y = (ε * α y) • U y ∧ g y (g.sharp y (U y)) (g.sharp y (U y)) = ε ∧ α y ≠ 0)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ B y (g.sharp y (U y)) / α y) x u = 0 := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  have hε0 : ε ≠ 0 := ne_zero_of_sq_eq_one hε
  have hε_mul : ε * ε = 1 := mul_self_eq_one_of_sq_eq_one hε
  let ξ := g.sharp x (U x)
  have hU_unitx := hloc.self_of_nhds.2.1
  have hUξ : U x ξ = ε := apply_sharp_self_eq g hU_unitx
  have hcov0 := apply_cov_sharp_self_eq_zero (hloc.mono fun _ hy ↦ hy.2.1) u
  have heq := neg_mvfderiv_lambda_mul_add_eq_zero hcf hn hgr hε hα hloc u ξ ξ
  change -mvfderiv I (fun y ↦ B y (g.sharp y (U y)) / α y) x u * g x ξ ξ +
    (Module.finrank ℝ E : ℝ) * mvfderiv I (fun y ↦ B y (g.sharp y (U y)) / α y) x u *
      ε * U x ξ * U x ξ +
    (g.scalarCurvature g.leviCivitaConnection x +
        (Module.finrank ℝ E : ℝ) * (B x (g.sharp x (U x)) / α x)) * ε *
      (g x (g.leviCivitaConnection (fun y ↦ g.sharp y (U y)) x u) ξ * U x ξ +
        U x ξ * g x (g.leviCivitaConnection (fun y ↦ g.sharp y (U y)) x u) ξ) = 0 at heq
  rw [hU_unitx, hUξ, hcov0] at heq
  have hcub : ε * ε * ε = ε := by rw [hε_mul, one_mul]
  have hlin : ((Module.finrank ℝ E : ℝ) - 1) * ε *
      mvfderiv I (fun y ↦ B y (g.sharp y (U y)) / α y) x u = 0 := by
    have hterm : (Module.finrank ℝ E : ℝ) *
        mvfderiv I (fun y ↦ B y (g.sharp y (U y)) / α y) x u * ε * ε * ε =
        (Module.finrank ℝ E : ℝ) * ε *
          mvfderiv I (fun y ↦ B y (g.sharp y (U y)) / α y) x u := by
      calc (Module.finrank ℝ E : ℝ) *
          mvfderiv I (fun y ↦ B y (g.sharp y (U y)) / α y) x u * ε * ε * ε
        _ = (Module.finrank ℝ E : ℝ) *
            mvfderiv I (fun y ↦ B y (g.sharp y (U y)) / α y) x u * (ε * ε * ε) := by ring
        _ = (Module.finrank ℝ E : ℝ) * ε *
            mvfderiv I (fun y ↦ B y (g.sharp y (U y)) / α y) x u := by rw [hcub]; ring
    linarith
  exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero hn1 hε0)

/-- If a smooth vector field `ξ` is parallel (`∇ ξ = 0`) in a neighborhood of `y`, then
`R(u, v) ξ_y = 0` and hence `Ric_y(ξ_y, v) = 0`. -/
private theorem ricciTensor_apply_eq_zero_of_eventually_cov_eq_zero
    {ξ : Π z : M, TangentSpace I z} (hξ : CMDiff ∞ (T% ξ)) {y : M}
    (hpar : ∀ᶠ z in 𝓝 y, g.leviCivitaConnection ξ z = 0) (v : TangentSpace I y) :
    g.leviCivitaConnection.ricciTensor y (ξ y) v = 0 := by
  let cov := g.leviCivitaConnection
  have hcurv (u w : TangentSpace I y) : cov.curvatureTensor y u w (ξ y) = 0 := by
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    have hzero (Z : Π z : M, TangentSpace I z) (hZ : CMDiff ∞ (T% Z)) :
        cov (fun z ↦ cov ξ z (Z z)) y = 0 := by
      have h0 : MDiffAt (T% (0 : Π z : M, TangentSpace I z)) y := by
        rw [← zero_smul ℝ ξ]
        exact mdifferentiableAt_const.smul_section (hξ.mdifferentiableAt (by simp))
      have hcongr := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((cov.contMDiff_apply hZ hξ).mdifferentiableAt (by simp)) h0 Filter.univ_mem
        (hpar.mono fun z hz ↦ by rw [hz, zero_apply]; rfl)
      have hz0 : cov (0 : Π z : M, TangentSpace I z) y = 0 := by
        simpa only [zero_smul] using
          cov.isCovariantDerivativeOnUniv.smul_const (0 : ℝ) (hξ.mdifferentiableAt (by simp))
      exact hcongr.trans hz0
    rw [cov.curvatureTensor_apply y hX hW hξ, curvatureOperator_apply, hzero W hW, hzero X hX,
      hpar.self_of_nhds]
    simp
  rw [g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm y (ξ y) v,
    cov.ricciTensor_apply]
  have hmap : ((cov.curvatureTensor y).flip v).flip (ξ y) = 0 := by
    ext u
    exact hcurv u v
  rw [hmap, map_zero]

/-- **Refutation of the `R + n λ ≠ 0` branch**: under a local unit decomposition `A = (ε α) U` near
`x`, the scalar curvature and `λ(y) = B_y(U_y♯) / α(y)` satisfy `R(x) + n λ(x) = 0`. -/
theorem scalarCurvature_add_dim_mul_lambda_eq_zero_of_unit_decomp
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} (hε : ε ^ 2 = 1)
    {α : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) ∞ α) {x : M}
    (hloc : ∀ᶠ y in 𝓝 x,
      A y = (ε * α y) • U y ∧ g y (g.sharp y (U y)) (g.sharp y (U y)) = ε ∧ α y ≠ 0) :
    g.scalarCurvature g.leviCivitaConnection x +
      (Module.finrank ℝ E : ℝ) * (B x (g.sharp x (U x)) / α x) = 0 := by
  let cov := g.leviCivitaConnection
  let R := g.scalarCurvature cov
  let ξ : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (U y)
  let lam : M → ℝ := fun y ↦ B y (ξ y) / α y
  let n : ℝ := Module.finrank ℝ E
  by_contra hne
  have hε0 : ε ≠ 0 := ne_zero_of_sq_eq_one hε
  obtain ⟨hAUx, hU_unitx, hαx⟩ := hloc.self_of_nhds
  have hR_cont : ContinuousAt R x := (contMDiff_scalarCurvature g).continuous.continuousAt
  have hlam_cont : ContinuousAt lam x := (contMDiffAt_lambda_of_ne_zero hα hαx).continuousAt
  have hne_loc : ∀ᶠ y in 𝓝 x, R y + n * lam y ≠ 0 :=
    (hR_cont.add (continuousAt_const.mul hlam_cont)).eventually_ne hne
  have hcov_zero : ∀ᶠ y in 𝓝 x, cov ξ y = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hloc, hne_loc] with y hloc_y hne_y
    ext u
    rw [zero_apply]
    refine (g.nondegenerate y).1 _ fun v ↦ ?_
    have hdlam := mvfderiv_lambda_eq_zero_of_unit_decomp hcf hn hgr hε hα hloc_y u
    have heq := neg_mvfderiv_lambda_mul_add_eq_zero hcf hn hgr hε hα hloc_y u v (ξ y)
    change -mvfderiv I lam y u * g y v (ξ y) + n * mvfderiv I lam y u * ε * U y v * U y (ξ y) +
      (R y + n * lam y) * ε *
        (g y (cov ξ y u) v * U y (ξ y) + U y v * g y (cov ξ y u) (ξ y)) = 0 at heq
    have hUξy : U y (ξ y) = ε := apply_sharp_self_eq g hloc_y.self_of_nhds.2.1
    have hcov_self := apply_cov_sharp_self_eq_zero (hloc_y.mono fun _ hz ↦ hz.2.1) u
    change g y (cov ξ y u) (ξ y) = 0 at hcov_self
    change mvfderiv I lam y u = 0 at hdlam
    rw [hdlam, hUξy, hcov_self] at heq
    have hprod : ((R y + n * lam y) * (ε * ε)) * g y (cov ξ y u) v = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hne_y (mul_ne_zero hε0 hε0))
  have hR_rel : (fun y ↦ R y + (n - 2) * lam y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hloc, eventually_eventually_nhds.2 hcov_zero] with y ⟨hAUy, hUy, hαy⟩ hpar_y
    have hRic0 : cov.ricciTensor y (ξ y) (ξ y) = 0 :=
      ricciTensor_apply_eq_zero_of_eventually_cov_eq_zero (contMDiff_sharp_oneForm g U) hpar_y (ξ y)
    have h14 := two_mul_ricciTensor_sharp_unit_eq hcf hn hgr hε hAUy hUy hαy (ξ y)
    have hUξy : U y (ξ y) = ε := apply_sharp_self_eq g hUy
    change 2 * cov.ricciTensor y (ξ y) (ξ y) = (R y + (n - 2) * lam y) * U y (ξ y) at h14
    rw [hRic0, hUξy, mul_zero] at h14
    exact (mul_eq_zero.mp h14.symm).resolve_right hε0
  have hRd : MDiffAt R x := (contMDiff_scalarCurvature g).mdifferentiableAt (by simp)
  have hlamd : MDiffAt lam x := (contMDiffAt_lambda_of_ne_zero hα hαx).mdifferentiableAt (by simp)
  have hdR0 : mvfderiv I R x (ξ x) = 0 := by
    have hm := congrArg (fun L ↦ L (ξ x)) hR_rel.mvfderiv_eq
    change mvfderiv I (R + (fun _ ↦ n - 2) * lam) x (ξ x) = mvfderiv I (fun _ ↦ (0 : ℝ)) x (ξ x)
      at hm
    rw [mvfderiv_add hRd (mdifferentiableAt_const.mul hlamd),
      mvfderiv_mul mdifferentiableAt_const hlamd, mvfderiv_const] at hm
    have hdlamx := mvfderiv_lambda_eq_zero_of_unit_decomp hcf hn hgr hε hα hloc (ξ x)
    change mvfderiv I lam x (ξ x) = 0 at hdlamx
    simp only [mvfderiv_const, add_apply, smul_apply, zero_apply, smul_eq_mul, hdlamx, mul_zero,
      add_zero] at hm
    exact hm
  have h13 := mvfderiv_scalarCurvature_eq_of_unit_decomp hcf hn hgr hε hAUx hU_unitx hαx (ξ x)
  have hUξx : U x (ξ x) = ε := apply_sharp_self_eq g hU_unitx
  change mvfderiv I R x (ξ x) = (R x + n * lam x) * α x * ε * U x (ξ x) at h13
  rw [hdR0, hUξx, mul_assoc _ ε ε, mul_self_eq_one_of_sq_eq_one hε, mul_one] at h13
  exact hne ((mul_eq_zero.mp h13.symm).resolve_right hαx)

/-- **Pointwise Einstein relation under a local unit decomposition**: near `x`, if
`A = (ε α) U` with `ε² = 1`, `g(U♯, U♯) = ε`, and `α ≠ 0`, then `Ric_x = -λ(x) g_x` where
`λ(x) = B_x(U_x♯) / α(x)`. -/
theorem ricciTensor_eq_neg_lambda_mul_of_unit_decomp
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {ε : ℝ} (hε : ε ^ 2 = 1)
    {α : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) ∞ α) {x : M}
    (hloc : ∀ᶠ y in 𝓝 x,
      A y = (ε * α y) • U y ∧ g y (g.sharp y (U y)) (g.sharp y (U y)) = ε ∧ α y ≠ 0)
    (v w : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x v w =
      -(B x (g.sharp x (U x)) / α x) * g x v w := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn1 : 2 * ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := by linarith
  obtain ⟨hAUx, hU_unitx, hαx⟩ := hloc.self_of_nhds
  have hsum := scalarCurvature_add_dim_mul_lambda_eq_zero_of_unit_decomp hcf hn hgr hε hα hloc
  have h12 := two_mul_ricciTensor_eq_of_unit_decomp hcf hn hgr hε hAUx hU_unitx hαx v w
  set lam₀ : ℝ := B x (g.sharp x (U x)) / α x
  rw [hsum, mul_zero, zero_mul, zero_mul, zero_mul, add_zero] at h12
  apply mul_left_cancel₀ hn1
  linear_combination h12 + g x v w * hsum

end LocalUnitDecomp

/-! ### 3. Main Non-Lightlike Pointwise Einstein Theorem -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Non-lightlike pointwise Einstein reduction**: on a locally conformally flat pseudo-Riemannian
manifold `(M, g)` of dimension `n ≥ 3` satisfying the generalized Ricci recurrence equation
`∇ Ric = A ⊗ Ric + B ⊗ g`, at every point `x` where `g_x(A_x♯, A_x♯) ≠ 0`, the Ricci tensor
satisfies `Ric_x(u, v) = (R(x) / n) g_x(u, v)`. -/
theorem ricciTensor_eq_scalarCurvature_div_of_normSq_ne_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnorm : g x (g.sharp x (A x)) (g.sharp x (A x)) ≠ 0)
    (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) * g x u v := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
  let s : M → ℝ := fun y ↦ g y (g.sharp y (A y)) (g.sharp y (A y))
  have hs : ContMDiff I 𝓘(ℝ) ∞ s :=
    (contMDiff_oneForm_apply A (contMDiff_sharp_oneForm g A)).congr fun y ↦
      g.apply_sharp_apply y (A y) (g.sharp y (A y))
  let ε : ℝ := if 0 < s x then 1 else -1
  have hε : ε ^ 2 = 1 := by
    dsimp only [ε]; split_ifs <;> norm_num
  have hε0 : ε ≠ 0 := ne_zero_of_sq_eq_one hε
  have hε_mul : ε * ε = 1 := mul_self_eq_one_of_sq_eq_one hε
  have hsx_pos : 0 < ε * s x := by
    dsimp only [ε]
    split_ifs with hpos
    · linarith
    · have hneg : s x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hnorm
      linarith
  let f₀ : M → ℝ := fun y ↦ ε * s y
  have hf₀ : ContMDiff I 𝓘(ℝ) ∞ f₀ := contMDiff_const.mul hs
  let W : Set M := {y | 0 < f₀ y}
  have hW_nhds : W ∈ 𝓝 x := (isOpen_Ioi.preimage hf₀.continuous).mem_nhds hsx_pos
  obtain ⟨β, hβ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hW_nhds).mem_iff.mp hW_nhds
  let ψ : M → ℝ := fun y ↦ β y * (Real.log (f₀ y) / 2)
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ := contMDiff_of_tsupport fun y hy ↦ by
    have hyW : y ∈ W := hβ (tsupport_mul_subset_left hy)
    exact β.contMDiffAt.mul (((hf₀ y).log hyW.ne').div_const 2)
  let α : M → ℝ := fun y ↦ Real.exp (ψ y)
  have hα : ContMDiff I 𝓘(ℝ) ∞ α := Real.contDiff_exp.comp_contMDiff hψ
  have hα_pos (y : M) : 0 < α y := Real.exp_pos (ψ y)
  have hc : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (ε * α y)⁻¹) :=
    (contMDiff_const.mul hα).inv₀ fun y ↦ mul_ne_zero hε0 (hα_pos y).ne'
  let U : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun y : M ↦ TangentSpace I y →L[ℝ] ℝ⟯ :=
    ⟨fun y ↦ (ε * α y)⁻¹ • A y, hc.smul_section A.contMDiff⟩
  have hloc : ∀ᶠ y in 𝓝 x,
      A y = (ε * α y) • U y ∧ g y (g.sharp y (U y)) (g.sharp y (U y)) = ε ∧ α y ≠ 0 := by
    filter_upwards [β.eventuallyEq_one, hW_nhds] with y hβy hyW
    have hεα : ε * α y ≠ 0 := mul_ne_zero hε0 (hα_pos y).ne'
    have hAUy : A y = (ε * α y) • U y := by
      change A y = (ε * α y) • ((ε * α y)⁻¹ • A y)
      rw [smul_smul, mul_inv_cancel₀ hεα, one_smul]
    have hα_sq : α y ^ 2 = ε * s y := by
      have hα_eq : α y = Real.exp (Real.log (f₀ y) / 2) := by
        simp [α, ψ, hβy]
      rw [hα_eq, sq, ← Real.exp_add, add_halves, Real.exp_log hyW]
    have hUy : g y (g.sharp y (U y)) (g.sharp y (U y)) = ε := by
      have hsharp := sharp_eq_smul_of_eq_smul g hAUy
      have hgA : g y (g.sharp y (A y)) (g.sharp y (A y)) =
          (ε * α y) ^ 2 * g y (g.sharp y (U y)) (g.sharp y (U y)) := by
        rw [hsharp]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      change s y = (ε * α y) ^ 2 * g y (g.sharp y (U y)) (g.sharp y (U y)) at hgA
      apply mul_left_cancel₀ (pow_ne_zero 2 hεα)
      calc (ε * α y) ^ 2 * g y (g.sharp y (U y)) (g.sharp y (U y))
        _ = s y := hgA.symm
        _ = (ε * ε) * s y := by rw [hε_mul, one_mul]
        _ = ε * (ε * s y) := by ring
        _ = ε * α y ^ 2 := by rw [hα_sq]
        _ = (ε * α y) ^ 2 * ε := by rw [mul_pow, hε, one_mul, mul_comm]
    exact ⟨hAUy, hUy, (hα_pos y).ne'⟩
  have hRic := ricciTensor_eq_neg_lambda_mul_of_unit_decomp hcf hn hgr hε hα hloc u v
  have hsum := scalarCurvature_add_dim_mul_lambda_eq_zero_of_unit_decomp hcf hn hgr hε hα hloc
  have hlam : -(B x (g.sharp x (U x)) / α x) =
      g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ) := by
    rw [eq_div_iff hn0]
    linarith
  rw [hRic, hlam]

end MainTheorem

end Papers.arxiv_2107_05389

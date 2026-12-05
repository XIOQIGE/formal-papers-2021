module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variational Potentials and Segment Taylor Calculus

This module develops the Gelfand-triple variational calculus, second-variation potential classes,
concrete quadratic potentials, and segment Taylor and directional mean-value identities used in
the energy stability analysis of implicit, explicit, and partially explicit time-fractional
diffusion-reaction schemes (`arXiv:2110.13248v1`).

## Main declarations

- **Second Fréchet variation**: `secondVariation`, `secondVariation_def`, `secondVariation_const`,
  `secondVariation_clm`, `secondVariation_smul`, `secondVariation_const_mul`,
  `secondVariation_neg`, `secondVariation_add`, `secondVariation_symm`.
- **Diffusion & reaction potential classes**: `IsDiffusionPotential`, `IsReactionPotential`,
  `fderiv_eq_gelfandDual`, `fderiv_apply_eq_inner`, `eq_of_isReactionPotential_of_denseRange`,
  `secondVariation_neg_b_low`.
- **Concrete quadratic potentials**: `quadraticDiffusionPotential`,
  `isDiffusionPotential_quadratic`, `instIsDiffusionPotentialQuadratic`,
  `isDiffusionPotential_half_norm_sq`, `quadraticReactionPotential`,
  `isReactionPotential_quadratic`, `instIsReactionPotentialQuadratic`.
- **Segment Taylor & directional mean-value calculus**: `smul_add_one_sub_smul_mem`,
  `exists_mem_Icc_taylor_forward`, `exists_mem_Icc_taylor_backward`,
  `exists_mem_Icc_inner_taylor_forward`, `exists_mem_Icc_inner_taylor_backward`,
  `exists_mem_Icc_fderiv_sub_eq_secondVariation`.

## Source correspondence

- Section 2 (`paper1.tex`, lines 223–252): Gelfand-triple variational
  derivatives `f = δF/δu ∈ V*`, `g = δG/δu ∈ H`, second-variation coercivity and boundedness
  assumptions (`IsDiffusionPotential`, `IsReactionPotential`), and the weighted Dirichlet quadratic
  model (`quadraticDiffusionPotential`, `isDiffusionPotential_half_norm_sq`).
- Section 3.1–3.3 (`paper1.tex`, lines 313–320, 362–369,
  451–457, 496–500): forward/backward second-order segment Taylor expansions and directional
  mean-value identity for `f`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace ContDiff

namespace Papers.arxiv_2110_13248

/-! ### 1. Second Fréchet variation -/

section SecondVariation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The second Fréchet variation `δ²F(u)` of a functional `F : V → ℝ` at `u : V`, defined as the
continuous bilinear map `fderiv ℝ (fderiv ℝ F) u : V →L[ℝ] V →L[ℝ] ℝ`. -/
def secondVariation (F : V → ℝ) (u : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ F) u

/-- Definitional unfolding of `secondVariation`. -/
theorem secondVariation_def (F : V → ℝ) (u : V) :
    secondVariation F u = fderiv ℝ (fderiv ℝ F) u :=
  (rfl)

@[simp]
theorem secondVariation_const (c : ℝ) (u : V) :
    secondVariation (fun _ : V ↦ c) u = 0 := by
  simp [secondVariation_def]

@[simp]
theorem secondVariation_clm (L : V →L[ℝ] ℝ) (u : V) :
    secondVariation (fun x ↦ L x) u = 0 := by
  have h1 : fderiv ℝ (fun x ↦ L x) = fun _ : V ↦ L := by ext x v; simp
  rw [secondVariation_def, h1, fderiv_const_apply]

@[simp]
theorem secondVariation_smul (c : ℝ) (F : V → ℝ) (u : V) :
    secondVariation (c • F) u = c • secondVariation F u := by
  rw [secondVariation_def, fderiv_const_smul_field, fderiv_const_smul_field]
  rfl

@[simp]
theorem secondVariation_const_mul (c : ℝ) (F : V → ℝ) (u : V) :
    secondVariation (fun x ↦ c * F x) u = c • secondVariation F u :=
  secondVariation_smul c F u

@[simp]
theorem secondVariation_neg (F : V → ℝ) (u : V) :
    secondVariation (-F) u = -secondVariation F u := by
  simpa using secondVariation_smul (-1 : ℝ) F u

/-- Linearity of `secondVariation` under addition of `C²` functionals. -/
theorem secondVariation_add {F₁ F₂ : V → ℝ} (hF₁ : ContDiff ℝ 2 F₁) (hF₂ : ContDiff ℝ 2 F₂)
    (u : V) :
    secondVariation (F₁ + F₂) u = secondVariation F₁ u + secondVariation F₂ u := by
  have hf₁ : Differentiable ℝ F₁ := hF₁.differentiable two_ne_zero
  have hf₂ : Differentiable ℝ F₂ := hF₂.differentiable two_ne_zero
  have hdf₁ : DifferentiableAt ℝ (fderiv ℝ F₁) u :=
    ((hF₁.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) u
  have hdf₂ : DifferentiableAt ℝ (fderiv ℝ F₂) u :=
    ((hF₂.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) u
  have hsum : fderiv ℝ (F₁ + F₂) = fderiv ℝ F₁ + fderiv ℝ F₂ := by
    ext x v; simp [fderiv_add (hf₁ x) (hf₂ x)]
  rw [secondVariation_def, hsum]
  exact fderiv_add hdf₁ hdf₂

/-- Symmetry of the second Fréchet variation of any `C²` functional:
`δ²F(u)(w, v) = δ²F(u)(v, w)`. -/
theorem secondVariation_symm {F : V → ℝ} (hF : ContDiff ℝ 2 F) (u w v : V) :
    secondVariation F u w v = secondVariation F u v w :=
  (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v

/-- Operator-norm bound `|δ²F(u)(w, v)| ≤ ‖δ²F(u)‖ * ‖w‖ * ‖v‖`. -/
theorem abs_secondVariation_le_opNorm (F : V → ℝ) (u w v : V) :
    |secondVariation F u w v| ≤ ‖secondVariation F u‖ * ‖w‖ * ‖v‖ := by
  simpa [Real.norm_eq_abs] using (secondVariation F u).le_opNorm₂ w v

end SecondVariation

/-! ### 2. Diffusion and reaction potential classes -/

section PotentialClasses

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A `C²` diffusion potential `F : V → ℝ` whose second Fréchet variation satisfies the pointwise
coercivity bound `c(u) ‖v‖² ≤ δ²F(u)(v, v)` with `c(u) ≥ 0` and the bilinear continuity bound
`|δ²F(u)(w, v)| ≤ C(u) ‖v‖ ‖w‖` with `C(u) > 0`. -/
class IsDiffusionPotential (F : V → ℝ) (c C : V → ℝ) : Prop where
  /-- Twice continuous Fréchet differentiability of `F`. -/
  contDiff : ContDiff ℝ 2 F
  /-- Pointwise nonnegativity `0 ≤ c(u)` of the lower coercivity coefficient. -/
  lower_nonneg : ∀ u, 0 ≤ c u
  /-- Pointwise positivity `0 < C(u)` of the upper continuity coefficient. -/
  upper_pos : ∀ u, 0 < C u
  /-- Pointwise coercivity `c(u) ‖v‖² ≤ δ²F(u)(v, v)` of the second variation. -/
  secondVariation_lower : ∀ u v, c u * ‖v‖ ^ 2 ≤ secondVariation F u v v
  /-- Pointwise bilinear bound `|δ²F(u)(w, v)| ≤ C(u) ‖v‖ ‖w‖` on the second variation. -/
  secondVariation_bounded : ∀ u w v, |secondVariation F u w v| ≤ C u * ‖v‖ * ‖w‖

/-- Pointwise nonnegativity `0 ≤ C(u)` of the upper continuity coefficient. -/
theorem IsDiffusionPotential.upper_nonneg {F c C : V → ℝ} (hF : IsDiffusionPotential F c C)
    (u : V) : 0 ≤ C u :=
  (hF.upper_pos u).le

/-- Nonnegativity `0 ≤ δ²F(u)(v, v)` of the quadratic form of the second variation of a diffusion
potential. -/
theorem IsDiffusionPotential.secondVariation_self_nonneg {F c C : V → ℝ}
    (hF : IsDiffusionPotential F c C) (u v : V) :
    0 ≤ secondVariation F u v v :=
  le_trans (mul_nonneg (hF.lower_nonneg u) (sq_nonneg ‖v‖)) (hF.secondVariation_lower u v)

/-- Diagonal upper bound `δ²F(u)(v, v) ≤ C(u) ‖v‖²` for a diffusion potential. -/
theorem IsDiffusionPotential.secondVariation_self_le {F c C : V → ℝ}
    (hF : IsDiffusionPotential F c C) (u v : V) :
    secondVariation F u v v ≤ C u * ‖v‖ ^ 2 := by
  simpa [sq, mul_assoc] using (le_abs_self _).trans (hF.secondVariation_bounded u v v)

/-- On a nontrivial space `V`, `c(u) ≤ C(u)` for any diffusion potential. -/
theorem IsDiffusionPotential.lower_le_upper [Nontrivial V] {F c C : V → ℝ}
    (hF : IsDiffusionPotential F c C) (u : V) : c u ≤ C u := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact le_of_mul_le_mul_right
    ((hF.secondVariation_lower u v).trans (hF.secondVariation_self_le u v))
    (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- A `C²` reaction potential `G : V → ℝ` relative to a Gelfand-triple continuous linear map
`ι : V →L[ℝ] H` into a real pivot Hilbert space `H`. Its first variation at `u` is represented in
`H` by `g(u)` through `ι.gelfandDual`, and its second variation satisfies the pivot-norm bounds
`b(u) ‖ι v‖² ≤ δ²G(u)(v, v)` with `-b_low ≤ b(u)` (`b_low > 0`) and
`|δ²G(u)(w, v)| ≤ B ‖ι v‖ ‖ι w‖` (`B > 0`). -/
class IsReactionPotential {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (G : V → ℝ) (g : V → H) (b : V → ℝ) (b_low B : ℝ) : Prop where
  /-- Twice continuous Fréchet differentiability of `G`. -/
  contDiff : ContDiff ℝ 2 G
  /-- Gelfand-triple representation `HasFDerivAt G (ι.gelfandDual (g u)) u` of the first variation
  of `G` at `u`. -/
  hasFDerivAt_gelfand : ∀ u, HasFDerivAt G (ι.gelfandDual (g u)) u
  /-- Positivity `0 < b_low` of the uniform lower-bound magnitude. -/
  b_low_pos : 0 < b_low
  /-- Uniform lower bound `-b_low ≤ b(u)` on the pointwise second-variation coefficient. -/
  lower_bound : ∀ u, -b_low ≤ b u
  /-- Positivity `0 < B` of the uniform upper continuity constant. -/
  B_pos : 0 < B
  /-- Pivot-norm lower bound `b(u) ‖ι v‖² ≤ δ²G(u)(v, v)` on the second variation. -/
  secondVariation_lower : ∀ u v, b u * ‖ι v‖ ^ 2 ≤ secondVariation G u v v
  /-- Pivot-norm bilinear bound `|δ²G(u)(w, v)| ≤ B ‖ι v‖ ‖ι w‖` on the second variation. -/
  secondVariation_bounded : ∀ u w v, |secondVariation G u w v| ≤ B * ‖ι v‖ * ‖ι w‖

section ReactionAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Fréchet derivative of a reaction potential `G` at `u` equals `ι.gelfandDual (g u)`. -/
theorem fderiv_eq_gelfandDual {ι : V →L[ℝ] H} {G : V → ℝ} {g : V → H} (b : V → ℝ)
    (b_low B : ℝ) [hG : IsReactionPotential ι G g b b_low B] (u : V) :
    fderiv ℝ G u = ι.gelfandDual (g u) :=
  (hG.hasFDerivAt_gelfand u).fderiv

/-- Evaluating the Fréchet derivative of a reaction potential `G` at `u` in direction `v` yields
the pivot inner product `⟪g u, ι v⟫_ℝ`. -/
theorem fderiv_apply_eq_inner (ι : V →L[ℝ] H) {G : V → ℝ} (g : V → H) (b : V → ℝ)
    (b_low B : ℝ) [hG : IsReactionPotential ι G g b b_low B] (u v : V) :
    fderiv ℝ G u v = ⟪g u, ι v⟫_ℝ := by
  rw [(hG.hasFDerivAt_gelfand u).fderiv, ContinuousLinearMap.gelfandDual_apply]

/-- When `ι : V →L[ℝ] H` has dense range, the pivot gradient representation `g : V → H` of a
reaction potential `G` is uniquely determined. -/
theorem eq_of_isReactionPotential_of_denseRange {ι : V →L[ℝ] H} {G : V → ℝ} {g₁ g₂ : V → H}
    {b₁ b₂ : V → ℝ} {b_low₁ B₁ b_low₂ B₂ : ℝ}
    (h₁ : IsReactionPotential ι G g₁ b₁ b_low₁ B₁)
    (h₂ : IsReactionPotential ι G g₂ b₂ b_low₂ B₂)
    (hι : DenseRange ι) : g₁ = g₂ := by
  funext u
  apply ι.gelfandDual_injective hι
  rw [← (h₁.hasFDerivAt_gelfand u).fderiv, ← (h₂.hasFDerivAt_gelfand u).fderiv]

/-- Uniform semi-coercivity lower bound `-b_low * ‖ι v‖² ≤ δ²G(u)(v, v)` on the second variation
of a reaction potential. -/
theorem secondVariation_neg_b_low {ι : V →L[ℝ] H} {G : V → ℝ} (g : V → H) (b : V → ℝ)
    {b_low : ℝ} (B : ℝ) [hG : IsReactionPotential ι G g b b_low B] (u v : V) :
    -b_low * ‖ι v‖ ^ 2 ≤ secondVariation G u v v :=
  (mul_le_mul_of_nonneg_right (hG.lower_bound u) (sq_nonneg ‖ι v‖)).trans
    (hG.secondVariation_lower u v)

end ReactionAPI

end PotentialClasses

/-! ### 3. Concrete quadratic diffusion and reaction potentials -/

section QuadraticDiffusionDef

variable {V : Type*} [NormedAddCommGroup V]

/-- The canonical quadratic diffusion potential `F(u) = (μ / 2) ‖u‖²` on a real Hilbert space `V`
(modeling `F(u) = (1 / 2) ∫_Ω κ |∇u|²` when `V` carries the weighted energy inner product and
`μ = 1`). -/
def quadraticDiffusionPotential (μ : ℝ) (u : V) : ℝ :=
  (μ / 2) * ‖u‖ ^ 2

/-- Definitional unfolding of `quadraticDiffusionPotential`. -/
theorem quadraticDiffusionPotential_def (μ : ℝ) :
    quadraticDiffusionPotential (V := V) μ = fun u : V ↦ (μ / 2) * ‖u‖ ^ 2 :=
  (rfl)

@[simp]
theorem quadraticDiffusionPotential_apply (μ : ℝ) (u : V) :
    quadraticDiffusionPotential μ u = (μ / 2) * ‖u‖ ^ 2 :=
  (rfl)

end QuadraticDiffusionDef

section QuadraticDiffusion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma hasFDerivAt_quadraticDiffusion (μ : ℝ) (u : V) :
    HasFDerivAt (fun x : V ↦ (μ / 2) * ‖x‖ ^ 2) (μ • innerSL ℝ u) u := by
  convert ((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_mul (μ / 2) using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

@[simp]
theorem fderiv_quadraticDiffusionPotential (μ : ℝ) (u : V) :
    fderiv ℝ (quadraticDiffusionPotential μ) u = μ • innerSL ℝ u :=
  (hasFDerivAt_quadraticDiffusion μ u).fderiv

private lemma secondVariation_quadraticDiffusion_apply (μ : ℝ) (u w v : V) :
    secondVariation (fun x : V ↦ (μ / 2) * ‖x‖ ^ 2) u w v = μ * ⟪w, v⟫_ℝ := by
  have hf : fderiv ℝ (fun x : V ↦ (μ / 2) * ‖x‖ ^ 2) =
      fun x : V ↦ (μ • (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)) x := by
    ext x z
    exact DFunLike.congr_fun (hasFDerivAt_quadraticDiffusion μ x).fderiv z
  rw [secondVariation_def, hf, ContinuousLinearMap.fderiv]
  change μ * (innerSL ℝ w v) = μ * ⟪w, v⟫_ℝ
  rw [innerSL_apply_apply]

@[simp]
theorem secondVariation_quadraticDiffusionPotential (μ : ℝ) (u w v : V) :
    secondVariation (quadraticDiffusionPotential μ) u w v = μ * ⟪w, v⟫_ℝ := by
  rw [quadraticDiffusionPotential_def]
  exact secondVariation_quadraticDiffusion_apply μ u w v

/-- On any real Hilbert space `V`, the quadratic energy functional `F(u) = (μ / 2) ‖u‖²` with
`μ > 0` satisfies `IsDiffusionPotential` with constant coercivity and continuity functions `c = μ`
and `C = μ`. -/
theorem isDiffusionPotential_quadratic {μ : ℝ} (hμ : 0 < μ) :
    IsDiffusionPotential (fun u : V ↦ (μ / 2) * ‖u‖ ^ 2) (fun _ ↦ μ) (fun _ ↦ μ) where
  contDiff := contDiff_const.mul (contDiff_norm_sq ℝ)
  lower_nonneg _ := hμ.le
  upper_pos _ := hμ
  secondVariation_lower u v := by
    rw [secondVariation_quadraticDiffusion_apply, real_inner_self_eq_norm_sq]
  secondVariation_bounded u w v := by
    rw [secondVariation_quadraticDiffusion_apply, abs_mul, abs_of_pos hμ]
    calc
      μ * |⟪w, v⟫_ℝ| ≤ μ * (‖w‖ * ‖v‖) := by gcongr; exact abs_real_inner_le_norm w v
      _ = μ * ‖v‖ * ‖w‖ := by ring

/-- Typeclass instance witnessing `IsDiffusionPotential` for `quadraticDiffusionPotential μ`
whenever `0 < μ`. -/
instance instIsDiffusionPotentialQuadratic (μ : ℝ) [hμ : Fact (0 < μ)] :
    IsDiffusionPotential (quadraticDiffusionPotential (V := V) μ) (fun _ ↦ μ) (fun _ ↦ μ) :=
  isDiffusionPotential_quadratic hμ.out

/-- Unit-coefficient specialization `F(u) = (1 / 2) ‖u‖²` with `c(u) = C(u) = 1`, matching the
weighted Dirichlet energy example `F(u) = (1 / 2) ∫_Ω κ |∇u|²` in Section 2 of the paper. -/
theorem isDiffusionPotential_half_norm_sq :
    IsDiffusionPotential (fun u : V ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun _ ↦ 1) (fun _ ↦ 1) := by
  simpa using isDiffusionPotential_quadratic (V := V) one_pos

end QuadraticDiffusion

section QuadraticReaction

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic reaction-source potential `G(u) = (β / 2) ‖ι u‖² - ⟪g₀, ι u⟫_ℝ` associated with
a linear reaction coefficient `β : ℝ`, source term `g₀ : H`, and Gelfand-triple map
`ι : V →L[ℝ] H`. -/
def quadraticReactionPotential (ι : V →L[ℝ] H) (β : ℝ) (g₀ : H) (u : V) : ℝ :=
  (β / 2) * ‖ι u‖ ^ 2 - ⟪g₀, ι u⟫_ℝ

/-- Definitional unfolding of `quadraticReactionPotential`. -/
theorem quadraticReactionPotential_def (ι : V →L[ℝ] H) (β : ℝ) (g₀ : H) :
    quadraticReactionPotential ι β g₀ = fun u : V ↦ (β / 2) * ‖ι u‖ ^ 2 - ⟪g₀, ι u⟫_ℝ :=
  (rfl)

@[simp]
theorem quadraticReactionPotential_apply (ι : V →L[ℝ] H) (β : ℝ) (g₀ : H) (u : V) :
    quadraticReactionPotential ι β g₀ u = (β / 2) * ‖ι u‖ ^ 2 - ⟪g₀, ι u⟫_ℝ :=
  (rfl)

private lemma hasFDerivAt_quadraticReaction (ι : V →L[ℝ] H) (β : ℝ) (g₀ : H) (u : V) :
    HasFDerivAt (fun x : V ↦ (β / 2) * ‖ι x‖ ^ 2 - ⟪g₀, ι x⟫_ℝ)
      (ι.gelfandDual (β • ι u - g₀)) u := by
  have h1 := ((ι.hasFDerivAt (x := u)).norm_sq).const_mul (β / 2)
  have h2_eq : (fun x : V ↦ ⟪g₀, ι x⟫_ℝ) = fun x : V ↦ ι.gelfandDual g₀ x := by
    ext x; rw [ContinuousLinearMap.gelfandDual_apply]
  have h2 : HasFDerivAt (fun x : V ↦ ⟪g₀, ι x⟫_ℝ) (ι.gelfandDual g₀) u := by
    rw [h2_eq]; exact (ι.gelfandDual g₀).hasFDerivAt
  convert h1.sub h2 using 1
  ext v
  simp only [ContinuousLinearMap.gelfandDual_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

private lemma secondVariation_quadraticReaction (ι : V →L[ℝ] H) (β : ℝ) (g₀ : H) (u : V) :
    secondVariation (fun x : V ↦ (β / 2) * ‖ι x‖ ^ 2 - ⟪g₀, ι x⟫_ℝ) u =
      β • (ι.gelfandDual.comp ι) := by
  have hf : fderiv ℝ (fun x : V ↦ (β / 2) * ‖ι x‖ ^ 2 - ⟪g₀, ι x⟫_ℝ) =
      fun x : V ↦ (β • (ι.gelfandDual.comp ι)) x - ι.gelfandDual g₀ := by
    ext x v
    rw [(hasFDerivAt_quadraticReaction ι β g₀ x).fderiv]
    simp [map_sub, map_smul]
  rw [secondVariation_def, hf, fderiv_sub_const, ContinuousLinearMap.fderiv]

@[simp]
theorem secondVariation_quadraticReactionPotential (ι : V →L[ℝ] H) (β : ℝ) (g₀ : H) (u w v : V) :
    secondVariation (quadraticReactionPotential ι β g₀) u w v = β * ⟪ι w, ι v⟫_ℝ := by
  rw [quadraticReactionPotential_def, secondVariation_quadraticReaction]
  simp

/-- For any `β : ℝ`, source term `g₀ : H`, and constants `b_low > 0`, `B > 0` with `-b_low ≤ β`
and `|β| ≤ B`, the quadratic functional `G(u) = (β / 2) ‖ι u‖² - ⟪g₀, ι u⟫_ℝ` satisfies
`IsReactionPotential` with pivot gradient `g(u) = β • ι u - g₀` and coefficient `b(u) = β`. -/
theorem isReactionPotential_quadratic (ι : V →L[ℝ] H) (β : ℝ) (g₀ : H) {b_low B : ℝ}
    (hb_low : 0 < b_low) (hβ : -b_low ≤ β) (hB : 0 < B) (hβB : |β| ≤ B) :
    IsReactionPotential ι (fun u : V ↦ (β / 2) * ‖ι u‖ ^ 2 - ⟪g₀, ι u⟫_ℝ)
      (fun u ↦ β • ι u - g₀) (fun _ ↦ β) b_low B where
  contDiff := (contDiff_const.mul (ι.contDiff.norm_sq ℝ)).sub (contDiff_const.inner ℝ ι.contDiff)
  hasFDerivAt_gelfand := hasFDerivAt_quadraticReaction ι β g₀
  b_low_pos := hb_low
  lower_bound _ := hβ
  B_pos := hB
  secondVariation_lower u v := by rw [secondVariation_quadraticReaction]; simp
  secondVariation_bounded u w v := by
    rw [secondVariation_quadraticReaction]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.gelfandDual_apply, smul_eq_mul, abs_mul]
    calc
      |β| * |⟪ι w, ι v⟫_ℝ| ≤ B * (‖ι w‖ * ‖ι v‖) :=
        mul_le_mul hβB (abs_real_inner_le_norm (ι w) (ι v)) (abs_nonneg _) hB.le
      _ = B * ‖ι v‖ * ‖ι w‖ := by ring

/-- Canonical typeclass instance witnessing `IsReactionPotential` for `quadraticReactionPotential`
for arbitrary `β : ℝ` and `g₀ : H` (with positive bounds `b_low = B = |β| + 1`). -/
instance instIsReactionPotentialQuadratic (ι : V →L[ℝ] H) (β : ℝ) (g₀ : H) :
    IsReactionPotential ι (quadraticReactionPotential ι β g₀) (fun u ↦ β • ι u - g₀)
      (fun _ ↦ β) (|β| + 1) (|β| + 1) :=
  isReactionPotential_quadratic ι β g₀ (by positivity)
    (by linarith [neg_abs_le β]) (by positivity) (by linarith)

end QuadraticReaction

/-! ### 4. Segment Taylor and directional mean-value calculus -/

section SegmentCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Any affine combination `θ • a + (1 - θ) • b` of vectors `a, b` in a submodule `W` belongs to
`W`. -/
theorem smul_add_one_sub_smul_mem {W : Submodule ℝ V} {a b : V} (ha : a ∈ W) (hb : b ∈ W)
    (θ : ℝ) : θ • a + (1 - θ) • b ∈ W :=
  W.add_mem (W.smul_mem θ ha) (W.smul_mem (1 - θ) hb)

private lemma hasDerivAt_lineSegment (a d : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add a

private lemma hasDerivAt_comp_lineSegment {F : V → ℝ} (hF : ContDiff ℝ 2 F) (a d : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (a + s • d)) (fderiv ℝ F (a + t • d) d) t :=
  ((hF.differentiable two_ne_zero (a + t • d)).hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_lineSegment a d t)

private lemma hasDerivAt_fderiv_comp_lineSegment {F : V → ℝ} (hF : ContDiff ℝ 2 F) (a d v : V)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (a + s • d) v)
      (secondVariation F (a + t • d) d v) t := by
  have hdf : HasFDerivAt (fderiv ℝ F) (secondVariation F (a + t • d)) (a + t • d) :=
    (((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (a + t • d)).hasFDerivAt
  have heval : HasFDerivAt (fun L : V →L[ℝ] ℝ ↦ L v) (ContinuousLinearMap.apply ℝ ℝ v)
      (fderiv ℝ F (a + t • d)) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt
  simpa [Function.comp_def] using
    (heval.comp (a + t • d) hdf).comp_hasDerivAt t (hasDerivAt_lineSegment a d t)

/-- **Forward segment Taylor expansion with Lagrange remainder**: for any `C²` functional
`F : V → ℝ` and `u₀, u₁ : V`, there exists `θ ∈ [0, 1]` such that
`F u₁ = F u₀ + DF(u₀)(u₁ - u₀) + (1 / 2) δ²F(θ u₀ + (1 - θ) u₁)(u₁ - u₀, u₁ - u₀)`. -/
theorem exists_mem_Icc_taylor_forward {F : V → ℝ} (hF : ContDiff ℝ 2 F) (u₀ u₁ : V) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      F u₁ = F u₀ + fderiv ℝ F u₀ (u₁ - u₀) +
        (1 / 2 : ℝ) * secondVariation F (θ • u₀ + (1 - θ) • u₁) (u₁ - u₀) (u₁ - u₀) := by
  set d := u₁ - u₀
  let φ : ℝ → ℝ := fun t ↦ F (u₀ + t • d)
  let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ F (u₀ + t • d) d
  let φ'' : ℝ → ℝ := fun t ↦ secondVariation F (u₀ + t • d) d d
  let h : ℝ → ℝ := fun t ↦ F u₁ - φ t - (1 - t) * φ' t
  let h' : ℝ → ℝ := fun t ↦ -(1 - t) * φ'' t
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  let g' : ℝ → ℝ := fun t ↦ -2 * (1 - t)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have h1 := hasDerivAt_comp_lineSegment hF u₀ d t
    have h2 := hasDerivAt_fderiv_comp_lineSegment hF u₀ d d t
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    convert (h1.const_sub (F u₁)).sub (h3.mul h2) using 1
    simp only [h']; ring
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    convert h3.pow 2 using 1
    simp only [g']; ring
  obtain ⟨t, ht, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h h' zero_lt_one
    (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hh_deriv t) g g'
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have hh0 : h 0 = F u₁ - F u₀ - fderiv ℝ F u₀ d := by simp [h, φ, φ']
  have hh1 : h 1 = 0 := by simp [h, φ, d]
  have hg0 : g 0 = 1 := by norm_num [g]
  have hg1 : g 1 = 0 := by norm_num [g]
  rw [hh1, hh0, hg1, hg0] at hratio
  dsimp only [h', g'] at hratio
  have hcancel : φ'' t = 2 * (F u₁ - F u₀ - fderiv ℝ F u₀ d) := mul_left_cancel₀ h1t (by linarith)
  have hseg : (1 - t) • u₀ + (1 - (1 - t)) • u₁ = u₀ + t • d := by
    simp only [d, sub_sub_cancel, smul_sub, sub_smul, one_smul]; abel
  rw [hseg]
  dsimp only [φ''] at hcancel
  linarith

/-- **Backward segment Taylor identity**: for any `C²` functional `F : V → ℝ` and `u₀, u₁ : V`,
there exists `θ ∈ [0, 1]` such that
`DF(u₁)(u₁ - u₀) = F u₁ - F u₀ + (1 / 2) δ²F(θ u₀ + (1 - θ) u₁)(u₁ - u₀, u₁ - u₀)`. -/
theorem exists_mem_Icc_taylor_backward {F : V → ℝ} (hF : ContDiff ℝ 2 F) (u₀ u₁ : V) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      fderiv ℝ F u₁ (u₁ - u₀) = F u₁ - F u₀ +
        (1 / 2 : ℝ) * secondVariation F (θ • u₀ + (1 - θ) • u₁) (u₁ - u₀) (u₁ - u₀) := by
  obtain ⟨θ', hθ', hEq⟩ := exists_mem_Icc_taylor_forward hF u₁ u₀
  refine ⟨1 - θ', ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩, ?_⟩
  have hpt : (1 - θ') • u₀ + (1 - (1 - θ')) • u₁ = θ' • u₁ + (1 - θ') • u₀ := by
    rw [sub_sub_cancel, add_comm]
  have hneg : u₀ - u₁ = -(u₁ - u₀) := (neg_sub u₁ u₀).symm
  simp only [hneg, map_neg, neg_apply, neg_neg] at hEq
  rw [hpt]; linarith

/-- **Directional mean-value theorem for the first variation**: for any `C²` functional `F : V → ℝ`
and vectors `a, b, v : V`, there exists `θ ∈ [0, 1]` such that
`DF(b)(v) - DF(a)(v) = δ²F(θ a + (1 - θ) b)(v, b - a)`. -/
theorem exists_mem_Icc_fderiv_sub_eq_secondVariation {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (a b v : V) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      fderiv ℝ F b v - fderiv ℝ F a v =
        secondVariation F (θ • a + (1 - θ) • b) v (b - a) := by
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ F (a + t • (b - a)) v
  let ψ' : ℝ → ℝ := fun t ↦ secondVariation F (a + t • (b - a)) (b - a) v
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t :=
    hasDerivAt_fderiv_comp_lineSegment hF a (b - a) v
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ_deriv t)
  refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  have hψ0 : ψ 0 = fderiv ℝ F a v := by simp [ψ]
  have hψ1 : ψ 1 = fderiv ℝ F b v := by simp [ψ]
  have hseg : (1 - t) • a + (1 - (1 - t)) • b = a + t • (b - a) := by
    simp only [sub_sub_cancel, smul_sub, sub_smul, one_smul]; abel
  rw [hψ1, hψ0, sub_zero, div_one] at hslope
  rw [hseg, secondVariation_symm hF _ v (b - a)]
  exact hslope.symm

section ReactionSegmentCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward segment Taylor identity in pivot inner-product form for a reaction potential `G`. -/
theorem exists_mem_Icc_inner_taylor_forward {ι : V →L[ℝ] H} {G : V → ℝ} {g : V → H}
    (b : V → ℝ) (b_low B : ℝ) [hG : IsReactionPotential ι G g b b_low B] (u₀ u₁ : V) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      G u₁ = G u₀ + ⟪g u₀, ι (u₁ - u₀)⟫_ℝ +
        (1 / 2 : ℝ) * secondVariation G (θ • u₀ + (1 - θ) • u₁) (u₁ - u₀) (u₁ - u₀) := by
  obtain ⟨θ, hθ, hEq⟩ := exists_mem_Icc_taylor_forward hG.contDiff u₀ u₁
  rw [fderiv_apply_eq_inner ι g b b_low B u₀ (u₁ - u₀)] at hEq
  exact ⟨θ, hθ, hEq⟩

/-- Backward segment Taylor identity in pivot inner-product form for a reaction potential `G`. -/
theorem exists_mem_Icc_inner_taylor_backward {ι : V →L[ℝ] H} {G : V → ℝ} {g : V → H}
    (b : V → ℝ) (b_low B : ℝ) [hG : IsReactionPotential ι G g b b_low B] (u₀ u₁ : V) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      ⟪g u₁, ι (u₁ - u₀)⟫_ℝ = G u₁ - G u₀ +
        (1 / 2 : ℝ) * secondVariation G (θ • u₀ + (1 - θ) • u₁) (u₁ - u₀) (u₁ - u₀) := by
  obtain ⟨θ, hθ, hEq⟩ := exists_mem_Icc_taylor_backward hG.contDiff u₀ u₁
  rw [fderiv_apply_eq_inner ι g b b_low B u₁ (u₁ - u₀)] at hEq
  exact ⟨θ, hθ, hEq⟩

end ReactionSegmentCalculus

end SegmentCalculus

end Papers.arxiv_2110_13248

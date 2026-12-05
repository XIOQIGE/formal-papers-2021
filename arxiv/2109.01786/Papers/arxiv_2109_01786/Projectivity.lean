module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.Ya. Helemskii, T. Oikhberg, "Free and
   projective generalized multinormed spaces", arXiv:2109.01786 (v1),
   https://arxiv.org/abs/2109.01786v1, DOI: https://doi.org/10.1016/j.jmaa.2022.126660. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.L1DirectSum.Defs
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2109_01786.Defs
public import Papers.arxiv_2109_01786.FreeCriterion
public import Papers.arxiv_2109_01786.FreeDuality
public import Papers.arxiv_2109_01786.Functors
public import Papers.arxiv_2109_01786.L1SumAndMin

import PaperLib.Analysis.NormedSpace.L1DirectSum.Theory

/-!
# Generalized Projectivity, Free Spaces, and Well-Composed `L`-Spaces

This module formalizes the first part of Section 3 (`\label{d:generalized projectivity}` through
`\label{t:describe_projectivity}`) of Helemskii and Oikhberg (*Free and projective generalized
multinormed spaces*, arXiv:2109.01786v1) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

We develop `□`-projective and asymptotically `□`-projective `L`-spaces for an arbitrary functor
`□ : LNor_1 → Set`, stability under retracts and near-retracts, projectivity of `□`-free `L`-spaces
and retract/near-retract characterizations of projectivity, comparisons between `⊙`- /
`⊙^0`-projectivity and metric / extreme projectivity, metric and extreme projectivity of `⊙`-free
`L`-spaces, properly presented `L`-spaces relative to finite-dimensional contractively complemented
subspaces, and the structure theorem characterizing metrically and extremely projective `L`-spaces
via well-composed `L`-spaces `⊕_1 MIN(Z_μ^*)`.

## Main declarations

- `Papers.arxiv_2109_01786.LFunctor.IsProjective`,
  `Papers.arxiv_2109_01786.LFunctor.IsAsymptoticallyProjective`: `□`-projective and
  asymptotically `□`-projective `L`-spaces.
- `Papers.arxiv_2109_01786.IsRetract.isProjective`,
  `Papers.arxiv_2109_01786.IsNearRetract.isAsymptoticallyProjective`: stability of
  `□`-projectivity under retracts and of asymptotic `□`-projectivity under near-retracts.
- `Papers.arxiv_2109_01786.FreeLSpace.isProjective`,
  `Papers.arxiv_2109_01786.IsFreeLSpace.isProjective`,
  `Papers.arxiv_2109_01786.LFunctor.IsProjective.isRetract_of_isFreeLSpace`,
  `Papers.arxiv_2109_01786.LFunctor.IsAsymptoticallyProjective.isNearRetract_of_isFreeLSpace`:
  `□`-projectivity of `□`-free `L`-spaces and realization of projective spaces as (near-)retracts
  of free spaces.
- `Papers.arxiv_2109_01786.odot_isProjective_iff_isMetricallyProjective`,
  `Papers.arxiv_2109_01786.odotOpen_isAsymptoticallyProjective_iff_isExtremelyProjective`:
  comparison of `⊙`- and `⊙^0`-projectivity with metric and extreme projectivity.
- `Papers.arxiv_2109_01786.FreeLSpace.odotOpen_isAsymptoticallyProjective`,
  `Papers.arxiv_2109_01786.FreeLSpace.isExtremelyProjective_of_odot`,
  `Papers.arxiv_2109_01786.odotFreeLSpace_isMetricallyProjective`,
  `Papers.arxiv_2109_01786.odotFreeLSpace_isExtremelyProjective`: metric and extreme
  projectivity of `⊙`-free `L`-spaces.
- `Papers.arxiv_2109_01786.FinDimComplementedSubspace`,
  `Papers.arxiv_2109_01786.allFinDimComplementedFamily`,
  `Papers.arxiv_2109_01786.IsProperlyPresentedLSpace`: canonical family of all contractively
  complemented finite-dimensional subspaces of `L` and proper presentation of `L`.
- `Papers.arxiv_2109_01786.wellComposedLSpace`, `Papers.arxiv_2109_01786.IsWellComposed`,
  `Papers.arxiv_2109_01786.odotFreeLSpace_isWellComposed`,
  `Papers.arxiv_2109_01786.IsRetract.isMetricallyProjective_of_isWellComposed`,
  `Papers.arxiv_2109_01786.IsNearRetract.isExtremelyProjective_of_isWellComposed`,
  `Papers.arxiv_2109_01786.IsMetricallyProjective.exists_isRetract_wellComposedLSpace`,
  `Papers.arxiv_2109_01786.IsExtremelyProjective.exists_isNearRetract_wellComposedLSpace`,
  `Papers.arxiv_2109_01786.exists_isLStrictlyCoisometric_wellComposedLSpace`: well-composed
  `L`-spaces and the description of metric and extreme projectivity.

## Source correspondence

- `\label{d:generalized projectivity}`: `LFunctor.IsProjective`,
  `LFunctor.IsAsymptoticallyProjective`, `LFunctor.isAsymptoticallyProjective_iff_contractive`,
  `LFunctor.IsProjective.isAsymptoticallyProjective`.
- `\label{p:retract is projective}`: `IsRetract.isProjective`,
  `IsAlmostLDirectSummand.isAsymptoticallyProjective`,
  `IsNearRetract.isAsymptoticallyProjective`.
- `\label{p:free spaces are projective}`: `FreeLSpace.isProjective`,
  `IsFreeLSpace.isProjective`, `IsRetract.isProjective_of_isFreeLSpace`,
  `IsNearRetract.isAsymptoticallyProjective_of_isFreeLSpace`,
  `LFunctor.IsProjective.isRetract_of_isFreeLSpace`,
  `LFunctor.IsAsymptoticallyProjective.isNearRetract_of_isFreeLSpace`,
  `LFunctor.IsProjective.exists_isRetract_isFreeLSpace`,
  `LFunctor.IsAsymptoticallyProjective.exists_isNearRetract_isFreeLSpace`.
- `\label{p:odot projectivity}`: `LFunctor.IsProjective.isMetricallyProjective_of_odot`,
  `LFunctor.IsAsymptoticallyProjective.isExtremelyProjective_of_odotOpen`,
  `LFunctor.IsProjective.isExtremelyProjective_of_odotOpen`,
  `odot_isProjective_iff_isMetricallyProjective`,
  `odotOpen_isAsymptoticallyProjective_iff_isExtremelyProjective`.
- `\label{t:F(M)}`: `FreeLSpace.isMetricallyProjective_of_odot`,
  `IsFreeLSpace.isMetricallyProjective_of_odot`,
  `FreeLSpace.odotOpen_isAsymptoticallyProjective`,
  `IsFreeLSpace.odotOpen_isAsymptoticallyProjective`,
  `FreeLSpace.isExtremelyProjective_of_odot`,
  `IsFreeLSpace.isExtremelyProjective_of_odot`,
  `odotFreeLSpace_odot_isProjective`, `odotFreeLSpace_isMetricallyProjective`,
  `odotFreeLSpace_odotOpen_isAsymptoticallyProjective`, `odotFreeLSpace_isExtremelyProjective`.
- `\label{p:conclusion about properly presented}`: `FinDimComplementedSubspace`,
  `allFinDimComplementedFamily`, `IsProperlyPresentedLSpace`,
  `odotPi_isLStrictlyCoisometric`, `IsMetricallyProjective.isRetract_odotFreeLSpace`,
  `IsExtremelyProjective.isNearRetract_odotFreeLSpace`,
  `IsMetricallyProjective.isRetract_allFinDimOdotFreeLSpace`,
  `IsExtremelyProjective.isNearRetract_allFinDimOdotFreeLSpace`.
- `\label{t:describe_projectivity}`: `wellComposedLSpace`, `IsWellComposed`,
  `wellComposedLSpace_isWellComposed`, `IsWellComposed.of_isLIsometric`, `isLIsometric_curryEquiv`,
  `odotFreeLSpace_isWellComposed`, `odotFreeSubspaceFamily_fiberEquiv`,
  `minLSpace_strongDual_isMetricallyProjective`,
  `minLSpace_strongDual_isExtremelyProjective`, `l1DirectSumLSpace_isMetricallyProjective`,
  `l1DirectSumLSpace_isExtremelyProjective`, `IsWellComposed.isMetricallyProjective`,
  `IsWellComposed.isExtremelyProjective`, `IsRetract.isMetricallyProjective_of_isWellComposed`,
  `IsNearRetract.isExtremelyProjective_of_isWellComposed`,
  `IsRetract.of_isLIsometric_right`, `IsNearRetract.of_isLIsometric_right`,
  `IsMetricallyProjective.exists_isRetract_wellComposedLSpace_of_family`,
  `IsMetricallyProjective.exists_isRetract_wellComposedLSpace`,
  `IsMetricallyProjective.exists_isWellComposed_isRetract`,
  `IsExtremelyProjective.exists_isNearRetract_wellComposedLSpace_of_family`,
  `IsExtremelyProjective.exists_isNearRetract_wellComposedLSpace`,
  `IsExtremelyProjective.exists_isWellComposed_isNearRetract`,
  `exists_isLStrictlyCoisometric_wellComposedLSpace_of_family`,
  `exists_isLStrictlyCoisometric_wellComposedLSpace`,
  `exists_isWellComposed_isLStrictlyCoisometric`.

## Formalization Notes

- Proposition 3.4 (`\label{p:odot projectivity}`, `main.tex` L1134–1140): in part (ii), the
  converse implication for `⊙^0` under proper presentation holds for *asymptotically*
  `⊙^0`-projective `L`-spaces (`odotOpen_isAsymptoticallyProjective_iff_isExtremelyProjective`,
  matching Theorem 3.5(ii) immediately below in `main.tex`), whereas the literal converse with
  strict `⊙^0`-projectivity fails (e.g. on `minLSpace ℝ ℝ ℝ`).
-/

public section

noncomputable section

open scoped BigOperators TensorProduct

namespace Papers.arxiv_2109_01786

open NormedSpace (L1DirectSum)

private theorem isNearRetract_of_lift_lt_one {𝕜 L P G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] [AddCommGroup P] [Module 𝕜 P]
    [AddCommGroup G] [Module 𝕜 G] {S_P : LSpace 𝕜 L P} {S_G : LSpace 𝕜 L G} {π : G →ₗ[𝕜] P}
    (hπc : IsLContractive S_G S_P π)
    (hlift : ∀ φ : P →ₗ[𝕜] P, IsLBounded S_P S_P φ → lbNorm S_P S_P φ < 1 →
      ∃ ψ : P →ₗ[𝕜] G, IsLContractive S_P S_G ψ ∧ π.comp ψ = φ) :
    IsNearRetract S_P S_G := by
  rw [isNearRetract_def]
  refine ⟨π, ?_⟩
  rw [isNearRetraction_def]
  refine ⟨hπc, fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hinv_lt : (1 + δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let c : 𝕜 := (((1 + δ)⁻¹ : ℝ) : 𝕜)
  have hcnorm : ‖c‖ = (1 + δ)⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h1δ_pos)]
  let d : 𝕜 := ((1 + δ : ℝ) : 𝕜)
  have hdnorm : ‖d‖ = 1 + δ := by rw [RCLike.norm_ofReal, abs_of_pos h1δ_pos]
  have hdc : d * c = 1 := by dsimp [d, c]; norm_cast; exact mul_inv_cancel₀ h1δ_pos.ne'
  have hφb : IsLBounded S_P S_P (c • (LinearMap.id : P →ₗ[𝕜] P)) := (isLBounded_id S_P).smul c
  have hφlt : lbNorm S_P S_P (c • (LinearMap.id : P →ₗ[𝕜] P)) < 1 := by
    rw [lbNorm_smul c (isLBounded_id S_P), hcnorm]
    exact (mul_le_of_le_one_right (inv_pos.mpr h1δ_pos).le (lbNorm_id_le S_P)).trans_lt hinv_lt
  obtain ⟨ψ, hψc, hψ_comp⟩ := hlift (c • LinearMap.id) hφb hφlt
  refine ⟨d • ψ, hψc.isLBounded.smul d, ?_, ?_⟩
  · rw [lbNorm_smul d hψc.isLBounded, hdnorm]
    exact (mul_le_of_le_one_right h1δ_pos.le hψc.lbNorm_le_one).trans_lt (by dsimp [δ]; linarith)
  · ext x
    have hx := LinearMap.congr_fun hψ_comp x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearMap.id_apply] at hx ⊢
    rw [hx, smul_smul, hdc, one_smul]

section GeneralizedProjectivity

universe u𝕜 uL uE uS uP uP₀ uM

variable {𝕜 : Type u𝕜} {L : Type uL} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- An `L`-space `P` is **`□`-projective** if every `L`-contractive operator `φ : P →ₗ[𝕜] E` lifts
to an `L`-contractive operator `ψ : P →ₗ[𝕜] G` across every `□`-admissible operator
`τ : G →ₗ[𝕜] E`. -/
def LFunctor.IsProjective (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S_P : LSpace 𝕜 L P) : Prop :=
  ∀ {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E),
    sq.IsAdmissible S_G S_E τ → IsLContractive S_P S_E φ →
      ∃ ψ : P →ₗ[𝕜] G, IsLContractive S_P S_G ψ ∧ τ.comp ψ = φ

/-- Definitional equality for `LFunctor.IsProjective`. -/
theorem LFunctor.isProjective_def (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S_P : LSpace 𝕜 L P) :
    sq.IsProjective S_P =
      (∀ {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
        (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E),
        sq.IsAdmissible S_G S_E τ → IsLContractive S_P S_E φ →
          ∃ ψ : P →ₗ[𝕜] G, IsLContractive S_P S_G ψ ∧ τ.comp ψ = φ) := by
  unfold LFunctor.IsProjective; rfl

/-- Characterization of `LFunctor.IsProjective`. -/
@[simp]
theorem LFunctor.isProjective_iff (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S_P : LSpace 𝕜 L P) :
    sq.IsProjective S_P ↔
      ∀ {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
        (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E),
        sq.IsAdmissible S_G S_E τ → IsLContractive S_P S_E φ →
          ∃ ψ : P →ₗ[𝕜] G, IsLContractive S_P S_G ψ ∧ τ.comp ψ = φ := by
  rw [LFunctor.isProjective_def]

/-- An `L`-space `P` is **asymptotically `□`-projective** if every `L`-bounded operator
`φ : P →ₗ[𝕜] E` with `‖φ‖_{Lb} < 1` lifts to an `L`-contractive operator `ψ : P →ₗ[𝕜] G` across
every `□`-admissible operator `τ : G →ₗ[𝕜] E`. -/
def LFunctor.IsAsymptoticallyProjective (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S_P : LSpace 𝕜 L P) : Prop :=
  ∀ {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E),
    sq.IsAdmissible S_G S_E τ → IsLBounded S_P S_E φ → lbNorm S_P S_E φ < 1 →
      ∃ ψ : P →ₗ[𝕜] G, IsLContractive S_P S_G ψ ∧ τ.comp ψ = φ

/-- Definitional equality for `LFunctor.IsAsymptoticallyProjective`. -/
theorem LFunctor.isAsymptoticallyProjective_def (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S_P : LSpace 𝕜 L P) :
    sq.IsAsymptoticallyProjective S_P =
      (∀ {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
        (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E),
        sq.IsAdmissible S_G S_E τ → IsLBounded S_P S_E φ → lbNorm S_P S_E φ < 1 →
          ∃ ψ : P →ₗ[𝕜] G, IsLContractive S_P S_G ψ ∧ τ.comp ψ = φ) := by
  unfold LFunctor.IsAsymptoticallyProjective; rfl

/-- Characterization of `LFunctor.IsAsymptoticallyProjective`. -/
@[simp]
theorem LFunctor.isAsymptoticallyProjective_iff (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S_P : LSpace 𝕜 L P) :
    sq.IsAsymptoticallyProjective S_P ↔
      ∀ {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
        (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E),
        sq.IsAdmissible S_G S_E τ → IsLBounded S_P S_E φ → lbNorm S_P S_E φ < 1 →
          ∃ ψ : P →ₗ[𝕜] G, IsLContractive S_P S_G ψ ∧ τ.comp ψ = φ := by
  rw [LFunctor.isAsymptoticallyProjective_def]

/-- Equivalent formulation of `LFunctor.IsAsymptoticallyProjective` replacing `IsLBounded` by
`IsLContractive`, since `IsLBounded` together with `lbNorm < 1` implies `IsLContractive`. -/
theorem LFunctor.isAsymptoticallyProjective_iff_contractive (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S_P : LSpace 𝕜 L P) :
    sq.IsAsymptoticallyProjective S_P ↔
      ∀ {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
        (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) (φ : P →ₗ[𝕜] E),
        sq.IsAdmissible S_G S_E τ → IsLContractive S_P S_E φ → lbNorm S_P S_E φ < 1 →
          ∃ ψ : P →ₗ[𝕜] G, IsLContractive S_P S_G ψ ∧ τ.comp ψ = φ := by
  rw [LFunctor.isAsymptoticallyProjective_def]
  constructor
  · intro hap G E _ _ _ _ S_G S_E τ φ hτ hφc hφlt
    exact hap S_G S_E τ φ hτ hφc.isLBounded hφlt
  · intro hap G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
    exact hap S_G S_E τ φ hτ ((isLContractive_iff S_P S_E φ).mpr ⟨hφb, hφlt.le⟩) hφlt

/-- Every `□`-projective `L`-space is asymptotically `□`-projective. -/
theorem LFunctor.IsProjective.isAsymptoticallyProjective {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hproj : sq.IsProjective S_P) : sq.IsAsymptoticallyProjective S_P := by
  rw [LFunctor.isAsymptoticallyProjective_iff_contractive]
  rw [LFunctor.isProjective_def] at hproj
  intro G E _ _ _ _ S_G S_E τ φ hτ hφc _
  exact hproj S_G S_E τ φ hτ hφc

/-- Projectivity with respect to the closed unit-ball functor `circleFunctor` agrees with metric
projectivity. -/
theorem circleFunctor_isProjective_iff {P : Type uP} [AddCommGroup P] [Module 𝕜 P]
    (S_P : LSpace 𝕜 L P) :
    (circleFunctor.{u𝕜, uL, uE} 𝕜 L).IsProjective S_P ↔
      IsMetricallyProjective.{u𝕜, uL, uP, uE, uE} S_P := by
  rw [LFunctor.isProjective_def, isMetricallyProjective_iff]
  constructor
  · intro h G E _ _ _ _ S_G S_E τ φ hτ hφ
    exact h S_G S_E τ φ ((circleFunctor_isAdmissible_iff S_G S_E τ).mpr hτ) hφ
  · intro h G E _ _ _ _ S_G S_E τ φ hτ hφ
    exact h S_G S_E τ φ ((circleFunctor_isAdmissible_iff S_G S_E τ).mp hτ) hφ

/-- Every retract of a `□`-projective `L`-space is itself `□`-projective. -/
theorem IsRetract.isProjective {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {P : Type uP} {P₀ : Type uP₀} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup P₀] [Module 𝕜 P₀]
    {S_P : LSpace 𝕜 L P} {S_P0 : LSpace 𝕜 L P₀}
    (hret : IsRetract S_P S_P0) (hp0 : sq.IsProjective S_P0) :
    sq.IsProjective S_P := by
  rw [isRetract_def] at hret
  obtain ⟨σ, hσ⟩ := hret
  rw [isRetraction_def] at hσ
  obtain ⟨hσc, ρ, hρc, hcomp⟩ := hσ
  rw [LFunctor.isProjective_def] at hp0 ⊢
  intro G E _ _ _ _ S_G S_E τ φ hτ hφc
  obtain ⟨ψ₀, hψ₀c, hψ₀_comp⟩ := hp0 S_G S_E τ (φ.comp σ) hτ (hφc.comp hσc)
  refine ⟨ψ₀.comp ρ, hψ₀c.comp hρc, ?_⟩
  rw [← LinearMap.comp_assoc, hψ₀_comp, LinearMap.comp_assoc, hcomp, LinearMap.comp_id]

private theorem isAsymptoticallyProjective_of_approx_rightInv
    {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {P : Type uP} {P₀ : Type uP₀} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup P₀] [Module 𝕜 P₀]
    {S_P : LSpace 𝕜 L P} {S_P0 : LSpace 𝕜 L P₀}
    (happrox : ∀ ε > 0, ∃ (σ : P₀ →ₗ[𝕜] P) (ρ : P →ₗ[𝕜] P₀),
      IsLContractive S_P0 S_P σ ∧ IsLBounded S_P S_P0 ρ ∧
        lbNorm S_P S_P0 ρ < 1 + ε ∧ σ.comp ρ = LinearMap.id)
    (hp0 : sq.IsAsymptoticallyProjective S_P0) :
    sq.IsAsymptoticallyProjective S_P := by
  rw [LFunctor.isAsymptoticallyProjective_def] at hp0 ⊢
  intro G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
  let μ : ℝ := (lbNorm S_P S_E φ + 1) / 2
  have hμ_gt : lbNorm S_P S_E φ < μ := by dsimp [μ]; linarith
  have hμ_lt : μ < 1 := by dsimp [μ]; linarith
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith [lbNorm_nonneg S_P S_E φ]
  have hε_pos : 0 < μ⁻¹ - 1 := by rw [sub_pos, one_lt_inv₀ hμ_pos]; exact hμ_lt
  obtain ⟨σ, ρ, hσc, hρb, hρnorm, hcomp⟩ := happrox (μ⁻¹ - 1) hε_pos
  have hρ_le : lbNorm S_P S_P0 ρ ≤ μ⁻¹ := by linarith
  let c : 𝕜 := ((μ⁻¹ : ℝ) : 𝕜)
  have hcnorm : ‖c‖ = μ⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hμ_pos)]
  let d : 𝕜 := (μ : 𝕜)
  have hdnorm : ‖d‖ = μ := by rw [RCLike.norm_ofReal, abs_of_pos hμ_pos]
  have hdc : d * c = 1 := by dsimp [d, c]; norm_cast; exact mul_inv_cancel₀ hμ_pos.ne'
  have hφσb : IsLBounded S_P0 S_E (φ.comp σ) := hφb.comp hσc.isLBounded
  have hφσ_scaled_lt : lbNorm S_P0 S_E (c • (φ.comp σ)) < 1 := by
    rw [lbNorm_smul c hφσb, hcnorm]
    have hle : lbNorm S_P0 S_E (φ.comp σ) ≤ lbNorm S_P S_E φ := by
      calc lbNorm S_P0 S_E (φ.comp σ)
          ≤ lbNorm S_P S_E φ * lbNorm S_P0 S_P σ := lbNorm_comp_le hφb hσc.isLBounded
        _ ≤ lbNorm S_P S_E φ * 1 :=
            mul_le_mul_of_nonneg_left hσc.lbNorm_le_one (lbNorm_nonneg _ _ _)
        _ = lbNorm S_P S_E φ := mul_one _
    calc μ⁻¹ * lbNorm S_P0 S_E (φ.comp σ)
        ≤ μ⁻¹ * lbNorm S_P S_E φ := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hμ_pos).le
      _ < μ⁻¹ * μ := mul_lt_mul_of_pos_left hμ_gt (inv_pos.mpr hμ_pos)
      _ = 1 := inv_mul_cancel₀ hμ_pos.ne'
  obtain ⟨ψ₀, hψ₀c, hψ₀_comp⟩ := hp0 S_G S_E τ (c • (φ.comp σ)) hτ (hφσb.smul c) hφσ_scaled_lt
  let ψ : P →ₗ[𝕜] G := d • (ψ₀.comp ρ)
  have hψ₀ρb : IsLBounded S_P S_G (ψ₀.comp ρ) := hψ₀c.isLBounded.comp hρb
  refine ⟨ψ, (isLContractive_iff S_P S_G ψ).mpr ⟨hψ₀ρb.smul d, ?_⟩, ?_⟩
  · rw [lbNorm_smul d hψ₀ρb, hdnorm]
    have hcomp_le : lbNorm S_P S_G (ψ₀.comp ρ) ≤ μ⁻¹ := by
      calc lbNorm S_P S_G (ψ₀.comp ρ)
          ≤ lbNorm S_P0 S_G ψ₀ * lbNorm S_P S_P0 ρ := lbNorm_comp_le hψ₀c.isLBounded hρb
        _ ≤ 1 * μ⁻¹ := mul_le_mul hψ₀c.lbNorm_le_one hρ_le (lbNorm_nonneg _ _ _) zero_le_one
        _ = μ⁻¹ := one_mul _
    exact (mul_le_mul_of_nonneg_left hcomp_le hμ_pos.le).trans_eq (mul_inv_cancel₀ hμ_pos.ne')
  · ext x
    have hx := LinearMap.congr_fun hψ₀_comp (ρ x)
    have hσρ : σ (ρ x) = x := LinearMap.congr_fun hcomp x
    simp only [ψ, LinearMap.comp_apply, LinearMap.smul_apply, map_smul] at hx ⊢
    rw [hx, smul_smul, hdc, one_smul, hσρ]

/-- Every almost `L`-direct summand of an asymptotically `□`-projective `L`-space is
asymptotically `□`-projective. -/
theorem IsAlmostLDirectSummand.isAsymptoticallyProjective {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {P : Type uP} {P₀ : Type uP₀} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup P₀] [Module 𝕜 P₀]
    {S_P : LSpace 𝕜 L P} {S_P0 : LSpace 𝕜 L P₀}
    (halm : IsAlmostLDirectSummand S_P S_P0) (hp0 : sq.IsAsymptoticallyProjective S_P0) :
    sq.IsAsymptoticallyProjective S_P :=
  isAsymptoticallyProjective_of_approx_rightInv (isAlmostLDirectSummand_iff.mp halm) hp0

/-- Every near-retract of an asymptotically `□`-projective `L`-space is itself asymptotically
`□`-projective. -/
theorem IsNearRetract.isAsymptoticallyProjective {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {P : Type uP} {P₀ : Type uP₀} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup P₀] [Module 𝕜 P₀]
    {S_P : LSpace 𝕜 L P} {S_P0 : LSpace 𝕜 L P₀}
    (hnear : IsNearRetract S_P S_P0) (hp0 : sq.IsAsymptoticallyProjective S_P0) :
    sq.IsAsymptoticallyProjective S_P :=
  hnear.isAlmostLDirectSummand.isAsymptoticallyProjective hp0

/-- Every `□`-free `L`-space `F^□(M)` is `□`-projective. -/
theorem FreeLSpace.isProjective {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] {S_F : LSpace 𝕜 L F} {M : Type uM}
    (d : FreeLSpace sq S_F M) : sq.IsProjective S_F := by
  rw [LFunctor.isProjective_def]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφ
  obtain ⟨hτc, hsurj⟩ := (sq.isAdmissible_iff S_G S_E τ).mp hτ
  let ρ : sq.obj S_E → sq.obj S_G := Function.surjInv hsurj
  let f_E : M → sq.obj S_E := (d.equiv S_E).symm ⟨φ, hφ⟩
  let ψ := d.equiv S_G (ρ ∘ f_E)
  refine ⟨ψ.1, ψ.2, ?_⟩
  have hnat := d.naturality τ hτc (ρ ∘ f_E)
  have hsec : sq.map τ hτc ∘ (ρ ∘ f_E) = f_E :=
    funext fun t ↦ Function.surjInv_eq hsurj (f_E t)
  rw [hsec] at hnat
  exact hnat.symm.trans (congrArg Subtype.val ((d.equiv S_E).apply_symm_apply ⟨φ, hφ⟩))

/-- Every `□`-free `L`-space is `□`-projective (`IsFreeLSpace` form). -/
theorem IsFreeLSpace.isProjective {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] {S_F : LSpace 𝕜 L F} {M : Type uM}
    (hfree : IsFreeLSpace sq S_F M) : sq.IsProjective S_F := by
  obtain ⟨d⟩ := (isFreeLSpace_iff sq S_F M).mp hfree
  exact d.isProjective

/-- A retract of a `□`-free `L`-space is `□`-projective. -/
theorem IsRetract.isProjective_of_isFreeLSpace {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {P : Type uP} {F : Type uE} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup F] [Module 𝕜 F]
    {S_P : LSpace 𝕜 L P} {S_F : LSpace 𝕜 L F} {M : Type uM}
    (hret : IsRetract S_P S_F) (hfree : IsFreeLSpace sq S_F M) :
    sq.IsProjective S_P :=
  hret.isProjective hfree.isProjective

/-- A near-retract of a `□`-free `L`-space is asymptotically `□`-projective. -/
theorem IsNearRetract.isAsymptoticallyProjective_of_isFreeLSpace
    {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {P : Type uP} {F : Type uE} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup F] [Module 𝕜 F]
    {S_P : LSpace 𝕜 L P} {S_F : LSpace 𝕜 L F} {M : Type uM}
    (hnear : IsNearRetract S_P S_F) (hfree : IsFreeLSpace sq S_F M) :
    sq.IsAsymptoticallyProjective S_P :=
  hnear.isAsymptoticallyProjective (LFunctor.IsProjective.isAsymptoticallyProjective
    hfree.isProjective)

/-- If `S_F` is `□`-free over `□ P`, then every `□`-projective `L`-space `S_P` is a retract of
`S_F`. -/
theorem LFunctor.IsProjective.isRetract_of_isFreeLSpace {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {P F : Type uE} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup F] [Module 𝕜 F]
    {S_P : LSpace 𝕜 L P} {S_F : LSpace 𝕜 L F}
    (hproj : sq.IsProjective S_P) (hfree : IsFreeLSpace sq S_F (sq.obj S_P)) :
    IsRetract S_P S_F := by
  obtain ⟨π, hπ⟩ := hfree.exists_isAdmissible
  rw [LFunctor.isProjective_def] at hproj
  obtain ⟨ψ, hψc, hcomp⟩ := hproj S_F S_P π LinearMap.id hπ (isLContractive_id S_P)
  rw [isRetract_def]
  exact ⟨π, by rw [isRetraction_def]; exact ⟨hπ.isLContractive, ψ, hψc, hcomp⟩⟩

/-- If `S_F` is `□`-free over `□ P`, then every asymptotically `□`-projective `L`-space `S_P` is a
near-retract of `S_F`. -/
theorem LFunctor.IsAsymptoticallyProjective.isNearRetract_of_isFreeLSpace
    {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {P F : Type uE} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup F] [Module 𝕜 F]
    {S_P : LSpace 𝕜 L P} {S_F : LSpace 𝕜 L F}
    (hap : sq.IsAsymptoticallyProjective S_P) (hfree : IsFreeLSpace sq S_F (sq.obj S_P)) :
    IsNearRetract S_P S_F := by
  obtain ⟨π, hπ⟩ := hfree.exists_isAdmissible
  exact isNearRetract_of_lift_lt_one hπ.isLContractive fun φ hφb hφlt ↦
    (LFunctor.isAsymptoticallyProjective_iff sq S_P).mp hap S_F S_P π φ hπ hφb hφlt

/-- If every set in `Type uS` is the base of some `□`-free `L`-space, then every `□`-projective
`L`-space is a retract of some `□`-free `L`-space. -/
theorem LFunctor.IsProjective.exists_isRetract_isFreeLSpace {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    (hex : ∀ M : Type uS, ∃ (F : Type uE) (_ : AddCommGroup F) (_ : Module 𝕜 F)
      (S_F : LSpace 𝕜 L F), IsFreeLSpace sq S_F M)
    {P : Type uE} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hproj : sq.IsProjective S_P) :
    ∃ (F : Type uE) (_ : AddCommGroup F) (_ : Module 𝕜 F) (S_F : LSpace 𝕜 L F),
      IsFreeLSpace sq S_F (sq.obj S_P) ∧ IsRetract S_P S_F := by
  obtain ⟨F, _, _, S_F, hfree⟩ := hex (sq.obj S_P)
  exact ⟨F, inferInstance, inferInstance, S_F, hfree, hproj.isRetract_of_isFreeLSpace hfree⟩

/-- If every set in `Type uS` is the base of some `□`-free `L`-space, then every asymptotically
`□`-projective `L`-space is a near-retract of some `□`-free `L`-space. -/
theorem LFunctor.IsAsymptoticallyProjective.exists_isNearRetract_isFreeLSpace
    {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    (hex : ∀ M : Type uS, ∃ (F : Type uE) (_ : AddCommGroup F) (_ : Module 𝕜 F)
      (S_F : LSpace 𝕜 L F), IsFreeLSpace sq S_F M)
    {P : Type uE} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hap : sq.IsAsymptoticallyProjective S_P) :
    ∃ (F : Type uE) (_ : AddCommGroup F) (_ : Module 𝕜 F) (S_F : LSpace 𝕜 L F),
      IsFreeLSpace sq S_F (sq.obj S_P) ∧ IsNearRetract S_P S_F := by
  obtain ⟨F, _, _, S_F, hfree⟩ := hex (sq.obj S_P)
  exact ⟨F, inferInstance, inferInstance, S_F, hfree, hap.isNearRetract_of_isFreeLSpace hfree⟩

end GeneralizedProjectivity

section OdotProjectivity

universe u𝕜 uL uΛ uE uP uM v w

variable {𝕜 : Type u𝕜} {L : Type uL} {Λ : Type uΛ}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- Every `⊙`-projective `L`-space is metrically projective. -/
theorem LFunctor.IsProjective.isMetricallyProjective_of_odot {fam : ComplementedFamily 𝕜 L Λ}
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hproj : (odotFunctor.{u𝕜, uL, uE, uΛ} fam).IsProjective S_P) :
    IsMetricallyProjective.{u𝕜, uL, uP, uE, uE} S_P := by
  rw [isMetricallyProjective_iff]
  rw [LFunctor.isProjective_def] at hproj
  intro G E _ _ _ _ S_G S_E τ φ hτ hφ
  exact hproj S_G S_E τ φ (hτ.odot_isAdmissible fam) hφ

/-- Every asymptotically `⊙^0`-projective `L`-space is extremely projective. -/
theorem LFunctor.IsAsymptoticallyProjective.isExtremelyProjective_of_odotOpen
    {fam : ComplementedFamily 𝕜 L Λ}
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hap : (odotOpenFunctor.{u𝕜, uL, uE, uΛ} fam).IsAsymptoticallyProjective S_P) :
    IsExtremelyProjective.{u𝕜, uL, uP, uE, uE} S_P := by
  rw [isExtremelyProjective_iff]
  rw [LFunctor.isAsymptoticallyProjective_def] at hap
  intro G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
  exact hap S_G S_E τ φ (hτ.odotOpen_isAdmissible fam) hφb hφlt

/-- Every `⊙^0`-projective `L`-space is extremely projective. -/
theorem LFunctor.IsProjective.isExtremelyProjective_of_odotOpen
    {fam : ComplementedFamily 𝕜 L Λ}
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hproj : (odotOpenFunctor.{u𝕜, uL, uE, uΛ} fam).IsProjective S_P) :
    IsExtremelyProjective.{u𝕜, uL, uP, uE, uE} S_P :=
  LFunctor.IsAsymptoticallyProjective.isExtremelyProjective_of_odotOpen
    hproj.isAsymptoticallyProjective

/-- When `L` is properly presented relative to `fam`, an `L`-space is `⊙`-projective if and only
if it is metrically projective. -/
theorem odot_isProjective_iff_isMetricallyProjective {fam : ComplementedFamily 𝕜 L Λ}
    (hp : fam.IsProperlyPresented) {P : Type uP} [AddCommGroup P] [Module 𝕜 P]
    (S_P : LSpace 𝕜 L P) :
    (odotFunctor.{u𝕜, uL, uE, uΛ} fam).IsProjective S_P ↔
      IsMetricallyProjective.{u𝕜, uL, uP, uE, uE} S_P := by
  refine ⟨fun h ↦ h.isMetricallyProjective_of_odot, fun hmp ↦ ?_⟩
  rw [LFunctor.isProjective_def]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφ
  exact (isMetricallyProjective_iff S_P).mp hmp S_G S_E τ φ
    ((odot_isAdmissible_iff hp S_G S_E τ).mp hτ) hφ

/-- When `L` is properly presented relative to `fam`, an `L`-space is asymptotically
`⊙^0`-projective if and only if it is extremely projective. -/
theorem odotOpen_isAsymptoticallyProjective_iff_isExtremelyProjective
    {fam : ComplementedFamily 𝕜 L Λ} (hp : fam.IsProperlyPresented)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S_P : LSpace 𝕜 L P) :
    (odotOpenFunctor.{u𝕜, uL, uE, uΛ} fam).IsAsymptoticallyProjective S_P ↔
      IsExtremelyProjective.{u𝕜, uL, uP, uE, uE} S_P := by
  refine ⟨fun h ↦ h.isExtremelyProjective_of_odotOpen, fun hep ↦ ?_⟩
  rw [LFunctor.isAsymptoticallyProjective_def]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
  exact (isExtremelyProjective_iff S_P).mp hep S_G S_E τ φ
    ((odotOpen_isAdmissible_iff hp S_G S_E τ).mp hτ) hφb hφlt

private def singleOdotOpen {fam : ComplementedFamily 𝕜 L Λ} {ν : Λ}
    {E : Type w} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (u : OdotOpenFiber fam ν S_E) (μ : Λ) : OdotOpenFiber fam μ S_E := by
  classical
  exact if h : μ = ν then h ▸ u else 0

private theorem singleOdotOpen_self {fam : ComplementedFamily 𝕜 L Λ} {ν : Λ}
    {E : Type w} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (u : OdotOpenFiber fam ν S_E) : singleOdotOpen u ν = u := by
  unfold singleOdotOpen; simp

private def liftOdotFiberNu (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    {G : Type v} {E : Type w} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    {τ : G →ₗ[𝕜] E} {hτc : IsLContractive S_G S_E τ}
    (hsurj : Function.Surjective (odotOpenMap fam τ hτc))
    (θ : ℝ) (hθ1 : θ < 1) (u : OdotFiber fam ν S_E) : OdotFiber fam ν S_G := by
  classical
  exact if h : S_E.tensorNorm (tensorEmb fam ν E u.toTensor) ≤ θ then
    let u_open : OdotOpenFiber fam ν S_E := ⟨u.toTensor, h.trans_lt hθ1⟩
    let v := Function.surjInv hsurj (singleOdotOpen u_open) ν
    ⟨v.toTensor, v.norm_lt.le⟩
  else 0

private theorem odotNuMap_liftOdotFiberNu (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    {G : Type v} {E : Type w} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    {τ : G →ₗ[𝕜] E} {hτc : IsLContractive S_G S_E τ}
    (hsurj : Function.Surjective (odotOpenMap fam τ hτc))
    (θ : ℝ) (hθ1 : θ < 1) (u : OdotFiber fam ν S_E)
    (hu : S_E.tensorNorm (tensorEmb fam ν E u.toTensor) ≤ θ) :
    odotNuMap fam ν τ hτc (liftOdotFiberNu fam ν hsurj θ hθ1 u) = u := by
  apply OdotFiber.ext
  rw [odotNuMap_apply]
  unfold liftOdotFiberNu
  split_ifs
  let u_open : OdotOpenFiber fam ν S_E := ⟨u.toTensor, hu.trans_lt hθ1⟩
  have hsec := congrArg (fun g : ∀ μ : Λ, OdotOpenFiber fam μ S_E ↦ (g ν).toTensor)
    (Function.surjInv_eq hsurj (singleOdotOpen u_open))
  rw [odotOpenMap_apply, singleOdotOpen_self] at hsec
  exact hsec

/-- Every `⊙`-free `L`-space is metrically projective. -/
theorem FreeLSpace.isMetricallyProjective_of_odot {fam : ComplementedFamily 𝕜 L Λ}
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] {S_F : LSpace 𝕜 L F} {M : Type uM}
    (d : FreeLSpace (odotFunctor.{u𝕜, uL, uE, uΛ} fam) S_F M) :
    IsMetricallyProjective.{u𝕜, uL, uE, uE, uE} S_F :=
  LFunctor.IsProjective.isMetricallyProjective_of_odot d.isProjective

/-- Every `⊙`-free `L`-space is metrically projective (`IsFreeLSpace` form). -/
theorem IsFreeLSpace.isMetricallyProjective_of_odot {fam : ComplementedFamily 𝕜 L Λ}
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] {S_F : LSpace 𝕜 L F} {M : Type uM}
    (hfree : IsFreeLSpace (odotFunctor.{u𝕜, uL, uE, uΛ} fam) S_F M) :
    IsMetricallyProjective.{u𝕜, uL, uE, uE, uE} S_F :=
  LFunctor.IsProjective.isMetricallyProjective_of_odot hfree.isProjective

/-- Every `⊙`-free `L`-space `F(M)` is asymptotically `⊙^0`-projective. -/
theorem FreeLSpace.odotOpen_isAsymptoticallyProjective {fam : ComplementedFamily 𝕜 L Λ}
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] {S_F : LSpace 𝕜 L F} {M : Type uM}
    (d : FreeLSpace (odotFunctor.{u𝕜, uL, uE, uΛ} fam) S_F M) :
    (odotOpenFunctor.{u𝕜, uL, uE, uΛ} fam).IsAsymptoticallyProjective S_F := by
  rw [LFunctor.isAsymptoticallyProjective_def]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
  have hφc : IsLContractive S_F S_E φ := (isLContractive_iff S_F S_E φ).mpr ⟨hφb, hφlt.le⟩
  obtain ⟨hτc, hsurj⟩ := ((odotOpenFunctor fam).isAdmissible_iff S_G S_E τ).mp hτ
  rw [odotOpenFunctor_map_surjective_iff] at hsurj
  let θ : ℝ := lbNorm S_F S_E φ
  let ρ : (∀ ν : Λ, OdotFiber fam ν S_E) → (∀ ν : Λ, OdotFiber fam ν S_G) :=
    fun u ν ↦ liftOdotFiberNu fam ν hsurj θ hφlt (u ν)
  let u_raw : M → (odotFunctor fam).obj S_E := (d.equiv S_E).symm ⟨φ, hφc⟩
  let u : M → ∀ ν : Λ, OdotFiber fam ν S_E := fun t ↦ odotFunctorObjEquiv fam S_E (u_raw t)
  have hu_raw : (odotFunctorObjEquiv fam S_E).symm ∘ u = u_raw :=
    funext fun t ↦ (odotFunctorObjEquiv fam S_E).symm_apply_apply (u_raw t)
  have hu_norm : odotFunNorm fam u = θ := by
    rw [← d.lbNorm_equiv_eq fam u, hu_raw]
    have heq : (d.equiv S_E u_raw).1 = φ :=
      congrArg Subtype.val ((d.equiv S_E).apply_symm_apply ⟨φ, hφc⟩)
    rw [heq]
  have hsec : ∀ t : M, odotMap fam τ hτc (ρ (u t)) = u t := fun t ↦ funext fun ν ↦ by
    rw [odotMap_apply]
    exact odotNuMap_liftOdotFiberNu fam ν hsurj θ hφlt (u t ν)
      ((le_odotFunNorm fam u t ν).trans_eq hu_norm)
  let g : M → (odotFunctor fam).obj S_G := fun t ↦ (odotFunctorObjEquiv fam S_G).symm (ρ (u t))
  let ψ := d.equiv S_G g
  refine ⟨ψ.1, ψ.2, ?_⟩
  have hnat := d.naturality τ hτc g
  have hmap_g : (odotFunctor fam).map τ hτc ∘ g = u_raw := by rw [← hu_raw]; exact funext hsec
  rw [hmap_g] at hnat
  exact hnat.symm.trans (congrArg Subtype.val ((d.equiv S_E).apply_symm_apply ⟨φ, hφc⟩))

/-- Every `⊙`-free `L`-space is asymptotically `⊙^0`-projective (`IsFreeLSpace` form). -/
theorem IsFreeLSpace.odotOpen_isAsymptoticallyProjective {fam : ComplementedFamily 𝕜 L Λ}
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] {S_F : LSpace 𝕜 L F} {M : Type uM}
    (hfree : IsFreeLSpace (odotFunctor.{u𝕜, uL, uE, uΛ} fam) S_F M) :
    (odotOpenFunctor.{u𝕜, uL, uE, uΛ} fam).IsAsymptoticallyProjective S_F := by
  obtain ⟨d⟩ := (isFreeLSpace_iff _ _ _).mp hfree
  exact d.odotOpen_isAsymptoticallyProjective

/-- Every `⊙`-free `L`-space is extremely projective. -/
theorem FreeLSpace.isExtremelyProjective_of_odot {fam : ComplementedFamily 𝕜 L Λ}
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] {S_F : LSpace 𝕜 L F} {M : Type uM}
    (d : FreeLSpace (odotFunctor.{u𝕜, uL, uE, uΛ} fam) S_F M) :
    IsExtremelyProjective.{u𝕜, uL, uE, uE, uE} S_F :=
  LFunctor.IsAsymptoticallyProjective.isExtremelyProjective_of_odotOpen
    d.odotOpen_isAsymptoticallyProjective

/-- Every `⊙`-free `L`-space is extremely projective (`IsFreeLSpace` form). -/
theorem IsFreeLSpace.isExtremelyProjective_of_odot {fam : ComplementedFamily 𝕜 L Λ}
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] {S_F : LSpace 𝕜 L F} {M : Type uM}
    (hfree : IsFreeLSpace (odotFunctor.{u𝕜, uL, uE, uΛ} fam) S_F M) :
    IsExtremelyProjective.{u𝕜, uL, uE, uE, uE} S_F :=
  LFunctor.IsAsymptoticallyProjective.isExtremelyProjective_of_odotOpen
    hfree.odotOpen_isAsymptoticallyProjective

private theorem odotFreeEquiv_lift_of_surj (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM)
    {G : Type v} {E : Type w} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    {τ : G →ₗ[𝕜] E} (hτc : IsLContractive S_G S_E τ)
    (hsurj : Function.Surjective (odotMap fam τ hτc))
    {φ : odotFreeSpace fam M →ₗ[𝕜] E} (hφ : IsLContractive (odotFreeLSpace fam M) S_E φ) :
    ∃ ψ : odotFreeSpace fam M →ₗ[𝕜] G,
      IsLContractive (odotFreeLSpace fam M) S_G ψ ∧ τ.comp ψ = φ := by
  let ρ := Function.surjInv hsurj
  let f_E := (odotFreeEquiv fam hfin M S_E).symm ⟨φ, hφ⟩
  let ψ := odotFreeEquiv fam hfin M S_G (ρ ∘ f_E)
  refine ⟨ψ.1, ψ.2, ?_⟩
  have hnat := odotFreeEquiv_natural fam hfin M τ hτc (ρ ∘ f_E)
  have hsec : odotMap fam τ hτc ∘ (ρ ∘ f_E) = f_E :=
    funext fun t ↦ Function.surjInv_eq hsurj (f_E t)
  rw [hsec] at hnat
  exact hnat.symm.trans (congrArg Subtype.val ((odotFreeEquiv fam hfin M S_E).apply_symm_apply _))

private theorem odotFreeEquiv_lift_of_openSurj (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM)
    {G : Type v} {E : Type w} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    {τ : G →ₗ[𝕜] E} (hτc : IsLContractive S_G S_E τ)
    (hsurj : Function.Surjective (odotOpenMap fam τ hτc))
    {φ : odotFreeSpace fam M →ₗ[𝕜] E} (hφb : IsLBounded (odotFreeLSpace fam M) S_E φ)
    (hφlt : lbNorm (odotFreeLSpace fam M) S_E φ < 1) :
    ∃ ψ : odotFreeSpace fam M →ₗ[𝕜] G,
      IsLContractive (odotFreeLSpace fam M) S_G ψ ∧ τ.comp ψ = φ := by
  have hφc : IsLContractive (odotFreeLSpace fam M) S_E φ :=
    (isLContractive_iff _ _ _).mpr ⟨hφb, hφlt.le⟩
  let θ : ℝ := lbNorm (odotFreeLSpace fam M) S_E φ
  let ρ : (∀ ν : Λ, OdotFiber fam ν S_E) → (∀ ν : Λ, OdotFiber fam ν S_G) :=
    fun u ν ↦ liftOdotFiberNu fam ν hsurj θ hφlt (u ν)
  let u := (odotFreeEquiv fam hfin M S_E).symm ⟨φ, hφc⟩
  have hu_norm : odotFunNorm fam u = θ := by
    rw [← lbNorm_odotFreeEquiv_eq fam hfin M S_E u]
    have heq : (odotFreeEquiv fam hfin M S_E u).1 = φ :=
      congrArg Subtype.val ((odotFreeEquiv fam hfin M S_E).apply_symm_apply ⟨φ, hφc⟩)
    rw [heq]
  have hsec : odotMap fam τ hτc ∘ (ρ ∘ u) = u := funext fun t ↦ funext fun ν ↦ by
    dsimp only [Function.comp_apply]
    rw [odotMap_apply]
    exact odotNuMap_liftOdotFiberNu fam ν hsurj θ hφlt (u t ν)
      ((le_odotFunNorm fam u t ν).trans_eq hu_norm)
  let ψ := odotFreeEquiv fam hfin M S_G (ρ ∘ u)
  refine ⟨ψ.1, ψ.2, ?_⟩
  have hnat := odotFreeEquiv_natural fam hfin M τ hτc (ρ ∘ u)
  rw [hsec] at hnat
  exact hnat.symm.trans (congrArg Subtype.val ((odotFreeEquiv fam hfin M S_E).apply_symm_apply _))

/-- When every `L^ν` is finite-dimensional, `odotFreeLSpace fam M` is `⊙`-projective across any
target universe `uE`. -/
theorem odotFreeLSpace_odot_isProjective (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM) :
    (odotFunctor.{u𝕜, uL, uE, uΛ} fam).IsProjective (odotFreeLSpace fam M) := by
  rw [LFunctor.isProjective_def]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφ
  obtain ⟨hτc, hsurj⟩ := ((odotFunctor fam).isAdmissible_iff S_G S_E τ).mp hτ
  exact odotFreeEquiv_lift_of_surj fam hfin M hτc
    ((odotFunctor_map_surjective_iff fam τ hτc).mp hsurj) hφ

/-- When every `L^ν` is finite-dimensional, `odotFreeLSpace fam M` is metrically projective across
arbitrary target universes `v, w`. -/
theorem odotFreeLSpace_isMetricallyProjective (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM) :
    IsMetricallyProjective.{u𝕜, uL, max uM uΛ uL u𝕜, v, w} (odotFreeLSpace fam M) := by
  rw [isMetricallyProjective_iff]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφ
  have hτc := ((isLStrictlyCoisometric_iff).mp hτ).1
  exact odotFreeEquiv_lift_of_surj fam hfin M hτc
    (odotMap_surjective_of_isLStrictlyCoisometric fam hτ hτc) hφ

/-- When every `L^ν` is finite-dimensional, `odotFreeLSpace fam M` is asymptotically
`⊙^0`-projective across any target universe `uE`. -/
theorem odotFreeLSpace_odotOpen_isAsymptoticallyProjective (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM) :
    (odotOpenFunctor.{u𝕜, uL, uE, uΛ} fam).IsAsymptoticallyProjective (odotFreeLSpace fam M) := by
  rw [LFunctor.isAsymptoticallyProjective_def]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
  obtain ⟨hτc, hsurj⟩ := ((odotOpenFunctor fam).isAdmissible_iff S_G S_E τ).mp hτ
  exact odotFreeEquiv_lift_of_openSurj fam hfin M hτc
    ((odotOpenFunctor_map_surjective_iff fam τ hτc).mp hsurj) hφb hφlt

/-- When every `L^ν` is finite-dimensional, `odotFreeLSpace fam M` is extremely projective across
arbitrary target universes `v, w`. -/
theorem odotFreeLSpace_isExtremelyProjective (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM) :
    IsExtremelyProjective.{u𝕜, uL, max uM uΛ uL u𝕜, v, w} (odotFreeLSpace fam M) := by
  rw [isExtremelyProjective_iff]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
  have hτc := ((isLCoisometric_iff).mp hτ).1
  exact odotFreeEquiv_lift_of_openSurj fam hfin M hτc
    (odotOpenMap_surjective_of_isLCoisometric fam hτ hτc) hφb hφlt

end OdotProjectivity

section ProperlyPresentedAndWellComposed

universe u𝕜 uL uΛ uE uG uP uM uW uι v w

/-- A finite-dimensional contractively complemented subspace `Z ≤ L`, equipped with a chosen
contractive projection `proj : L →L[𝕜] Z`. -/
structure FinDimComplementedSubspace (𝕜 : Type u𝕜) (L : Type uL)
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] where
  /-- The underlying finite-dimensional subspace `Z ≤ L`. -/
  subspace : Submodule 𝕜 L
  /-- Finite-dimensionality of `subspace`. -/
  finiteDimensional : FiniteDimensional 𝕜 subspace
  /-- Contractive continuous linear projection `L →L[𝕜] subspace`. -/
  proj : L →L[𝕜] subspace
  /-- Operator norm bound `‖proj‖ ≤ 1`. -/
  norm_proj_le : ‖proj‖ ≤ 1
  /-- Projection property: `proj` fixes elements of `subspace`. -/
  proj_coe : ∀ z : subspace, proj z = z

namespace FinDimComplementedSubspace

variable {𝕜 : Type u𝕜} {L : Type uL} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- Typeclass instance exposing finite-dimensionality of `Z.subspace`. -/
instance (Z : FinDimComplementedSubspace 𝕜 L) : FiniteDimensional 𝕜 Z.subspace :=
  Z.finiteDimensional

/-- `Z.proj` fixes every element of `Z.subspace`. -/
@[simp]
theorem proj_apply_coe (Z : FinDimComplementedSubspace 𝕜 L) (z : Z.subspace) : Z.proj z = z :=
  Z.proj_coe z

/-- Zero subspace `{0}` as a `FinDimComplementedSubspace`. -/
instance : Inhabited (FinDimComplementedSubspace 𝕜 L) :=
  ⟨{ subspace := ⊥
     finiteDimensional := inferInstance
     proj := 0
     norm_proj_le := by simp
     proj_coe := fun z ↦ Subtype.ext ((Submodule.mem_bot 𝕜).mp z.2).symm }⟩

end FinDimComplementedSubspace

/-- Canonical family of all contractively complemented finite-dimensional subspaces of `L`. -/
@[expose] def allFinDimComplementedFamily (𝕜 : Type u𝕜) (L : Type uL)
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] :
    ComplementedFamily 𝕜 L (FinDimComplementedSubspace 𝕜 L) where
  subspace Z := Z.subspace
  proj Z := Z.proj
  norm_proj_le Z := Z.norm_proj_le
  proj_apply_coe Z := Z.proj_coe

/-- Subspace projection of `allFinDimComplementedFamily`. -/
@[simp]
theorem allFinDimComplementedFamily_subspace {𝕜 : Type u𝕜} {L : Type uL}
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    (Z : FinDimComplementedSubspace 𝕜 L) :
    (allFinDimComplementedFamily 𝕜 L).subspace Z = Z.subspace :=
  rfl

/-- Projection operator of `allFinDimComplementedFamily`. -/
@[simp]
theorem allFinDimComplementedFamily_proj {𝕜 : Type u𝕜} {L : Type uL}
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    (Z : FinDimComplementedSubspace 𝕜 L) :
    (allFinDimComplementedFamily 𝕜 L).proj Z = Z.proj :=
  rfl

/-- Every subspace in `allFinDimComplementedFamily 𝕜 L` is finite-dimensional. -/
theorem allFinDimComplementedFamily_finiteDimensional (𝕜 : Type u𝕜) (L : Type uL)
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    (Z : FinDimComplementedSubspace 𝕜 L) :
    FiniteDimensional 𝕜 ((allFinDimComplementedFamily 𝕜 L).subspace Z) :=
  Z.finiteDimensional

/-- A base space `L` is **properly presented** if every finite tuple of vectors in `L` lies inside
some contractively complemented finite-dimensional subspace of `L`. -/
def IsProperlyPresentedLSpace (𝕜 : Type u𝕜) (L : Type uL)
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] : Prop :=
  (allFinDimComplementedFamily 𝕜 L).IsProperlyPresented

/-- Definitional equality for `IsProperlyPresentedLSpace`. -/
theorem isProperlyPresentedLSpace_def (𝕜 : Type u𝕜) (L : Type uL)
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] :
    IsProperlyPresentedLSpace 𝕜 L = (allFinDimComplementedFamily 𝕜 L).IsProperlyPresented := by
  unfold IsProperlyPresentedLSpace; rfl

/-- Characterization of `IsProperlyPresentedLSpace` via finite tuples in `L`. -/
@[simp]
theorem isProperlyPresentedLSpace_iff (𝕜 : Type u𝕜) (L : Type uL)
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] :
    IsProperlyPresentedLSpace 𝕜 L ↔
      ∀ (n : ℕ) (f : Fin n → L),
        ∃ Z : FinDimComplementedSubspace 𝕜 L, ∀ k : Fin n, f k ∈ Z.subspace := by
  rw [isProperlyPresentedLSpace_def, ComplementedFamily.isProperlyPresented_iff]
  rfl

variable {𝕜 : Type u𝕜} {L : Type uL} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- If `L` is properly presented relative to any finite-dimensional complemented family `fam`, then
`IsProperlyPresentedLSpace 𝕜 L` holds. -/
theorem ComplementedFamily.IsProperlyPresented.isProperlyPresentedLSpace
    {Λ : Type uΛ} {fam : ComplementedFamily 𝕜 L Λ} (hp : fam.IsProperlyPresented)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) :
    IsProperlyPresentedLSpace 𝕜 L := by
  rw [isProperlyPresentedLSpace_iff]
  rw [ComplementedFamily.isProperlyPresented_iff] at hp
  intro n f
  obtain ⟨ν, hν⟩ := hp n f
  exact ⟨⟨fam.subspace ν, hfin ν, fam.proj ν, fam.norm_proj_le ν, fam.proj_apply_coe ν⟩, hν⟩

private theorem exists_fin_sum_tmul_proj {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (u : L ⊗[𝕜] E) :
    ∃ (n : ℕ) (ξ : Fin n → L) (x : Fin n → E), u = ∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x => exact ⟨1, fun _ ↦ ξ, fun _ ↦ x, by simp⟩
  | add _ _ h₁ h₂ =>
      obtain ⟨n₁, ξ₁, x₁, rfl⟩ := h₁
      obtain ⟨n₂, ξ₂, x₂, rfl⟩ := h₂
      refine ⟨n₁ + n₂, Fin.append ξ₁ ξ₂, Fin.append x₁ x₂, ?_⟩
      simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Cross-universe strict coisometry of the canonical evaluation operator `odotPi` when `L` is
properly presented relative to `fam`. -/
theorem odotPi_isLStrictlyCoisometric {Λ : Type uΛ} (fam : ComplementedFamily 𝕜 L Λ)
    (hp : fam.IsProperlyPresented) (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    IsLStrictlyCoisometric (odotFreeLSpace fam (∀ ν : Λ, OdotFiber fam ν S_E)) S_E
      (odotPi fam hfin S_E) := by
  classical
  rw [isLStrictlyCoisometric_iff]
  refine ⟨odotPi_isLContractive fam hfin S_E, fun v hv ↦ ?_⟩
  obtain ⟨n, ξ, x, rfl⟩ := exists_fin_sum_tmul_proj v
  obtain ⟨ν, hν⟩ := (ComplementedFamily.isProperlyPresented_iff fam).mp hp n ξ
  let v₀ : fam.subspace ν ⊗[𝕜] E := ∑ k : Fin n, (⟨ξ k, hν k⟩ : fam.subspace ν) ⊗ₜ[𝕜] x k
  have hv₀_eq : tensorEmb fam ν E v₀ = ∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k := by simp [v₀, map_sum]
  have hv₀_le : S_E.tensorNorm (tensorEmb fam ν E v₀) ≤ 1 := by rwa [hv₀_eq]
  let z : ∀ μ : Λ, OdotFiber fam μ S_E := fun μ ↦ if h : μ = ν then h ▸ ⟨v₀, hv₀_le⟩ else 0
  have hzν : (z ν).toTensor = v₀ := by simp [z]
  obtain ⟨u, hu⟩ := odotPi_surjective fam hfin S_E z
  have huν := congrArg (fun g : ∀ μ : Λ, OdotFiber fam μ S_E ↦ (g ν).toTensor) hu
  rw [odotMap_apply, odotNuMap_apply, hzν] at huν
  refine ⟨tensorEmb fam ν _ (u ν).toTensor, (u ν).norm_le, ?_⟩
  rw [lTensorMap_tensorEmb, huν, hv₀_eq]

/-- When `L` is properly presented relative to a finite-dimensional family `fam`, every metrically
projective `L`-space `S_P` is a retract of the `⊙`-free `L`-space
`odotFreeLSpace fam (∀ ν, OdotFiber fam ν S_P)`. -/
theorem IsMetricallyProjective.isRetract_odotFreeLSpace {Λ : Type uΛ}
    (fam : ComplementedFamily 𝕜 L Λ) (hp : fam.IsProperlyPresented)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hmp : IsMetricallyProjective.{u𝕜, uL, uP, max uP uΛ uL u𝕜, uP} S_P) :
    IsRetract S_P (odotFreeLSpace fam (∀ ν : Λ, OdotFiber fam ν S_P)) := by
  have hπ := odotPi_isLStrictlyCoisometric fam hp hfin S_P
  obtain ⟨ρ, hρc, hcomp⟩ := (isMetricallyProjective_iff S_P).mp hmp _ S_P
    (odotPi fam hfin S_P) LinearMap.id hπ (isLContractive_id S_P)
  rw [isRetract_def]
  exact ⟨odotPi fam hfin S_P,
    by rw [isRetraction_def]; exact ⟨odotPi_isLContractive fam hfin S_P, ρ, hρc, hcomp⟩⟩

/-- When `L` is properly presented relative to a finite-dimensional family `fam`, every extremely
projective `L`-space `S_P` is a near-retract of the `⊙`-free `L`-space
`odotFreeLSpace fam (∀ ν, OdotFiber fam ν S_P)`. -/
theorem IsExtremelyProjective.isNearRetract_odotFreeLSpace {Λ : Type uΛ}
    (fam : ComplementedFamily 𝕜 L Λ) (hp : fam.IsProperlyPresented)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hep : IsExtremelyProjective.{u𝕜, uL, uP, max uP uΛ uL u𝕜, uP} S_P) :
    IsNearRetract S_P (odotFreeLSpace fam (∀ ν : Λ, OdotFiber fam ν S_P)) := by
  have hπ := (odotPi_isLStrictlyCoisometric fam hp hfin S_P).isLCoisometric
  exact isNearRetract_of_lift_lt_one (odotPi_isLContractive fam hfin S_P) fun φ hφb hφlt ↦
    (isExtremelyProjective_iff S_P).mp hep _ S_P (odotPi fam hfin S_P) φ hπ hφb hφlt

/-- Under `IsProperlyPresentedLSpace 𝕜 L`, every metrically projective `L`-space `S_P` is a
retract of the `⊙`-free `L`-space associated to `allFinDimComplementedFamily 𝕜 L`. -/
theorem IsMetricallyProjective.isRetract_allFinDimOdotFreeLSpace
    (hp : IsProperlyPresentedLSpace 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hmp : IsMetricallyProjective.{u𝕜, uL, uP, max uP uL u𝕜, uP} S_P) :
    IsRetract S_P (odotFreeLSpace (allFinDimComplementedFamily 𝕜 L)
      (∀ Z : FinDimComplementedSubspace 𝕜 L,
        OdotFiber (allFinDimComplementedFamily 𝕜 L) Z S_P)) :=
  hmp.isRetract_odotFreeLSpace (allFinDimComplementedFamily 𝕜 L)
    ((isProperlyPresentedLSpace_def 𝕜 L) ▸ hp) (allFinDimComplementedFamily_finiteDimensional 𝕜 L)

/-- Under `IsProperlyPresentedLSpace 𝕜 L`, every extremely projective `L`-space `S_P` is a
near-retract of the `⊙`-free `L`-space associated to `allFinDimComplementedFamily 𝕜 L`. -/
theorem IsExtremelyProjective.isNearRetract_allFinDimOdotFreeLSpace
    (hp : IsProperlyPresentedLSpace 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hep : IsExtremelyProjective.{u𝕜, uL, uP, max uP uL u𝕜, uP} S_P) :
    IsNearRetract S_P (odotFreeLSpace (allFinDimComplementedFamily 𝕜 L)
      (∀ Z : FinDimComplementedSubspace 𝕜 L,
        OdotFiber (allFinDimComplementedFamily 𝕜 L) Z S_P)) :=
  hep.isNearRetract_odotFreeLSpace (allFinDimComplementedFamily 𝕜 L)
    ((isProperlyPresentedLSpace_def 𝕜 L) ▸ hp) (allFinDimComplementedFamily_finiteDimensional 𝕜 L)

/-- Well-composed `L`-space structure `⊕_1 (μ : ι), MIN((Z μ)^*)` on
`L1DirectSum 𝕜 (fun μ ↦ StrongDual 𝕜 (Z μ).subspace)`. -/
def wellComposedLSpace {ι : Type uι} (Z : ι → FinDimComplementedSubspace 𝕜 L) :
    LSpace 𝕜 L (L1DirectSum 𝕜 (fun μ : ι ↦ StrongDual 𝕜 (Z μ).subspace)) :=
  l1DirectSumLSpace (fun μ : ι ↦ minLSpace 𝕜 L (StrongDual 𝕜 (Z μ).subspace))

/-- Definitional equality for `wellComposedLSpace`. -/
theorem wellComposedLSpace_def {ι : Type uι} (Z : ι → FinDimComplementedSubspace 𝕜 L) :
    wellComposedLSpace Z =
      l1DirectSumLSpace (fun μ : ι ↦ minLSpace 𝕜 L (StrongDual 𝕜 (Z μ).subspace)) := by
  unfold wellComposedLSpace; rfl

/-- An `L`-space `W` is **well-composed** (with index universe `uι`) if it is `L`-isometrically
isomorphic to `wellComposedLSpace Z` for some family `Z : ι → FinDimComplementedSubspace 𝕜 L`. -/
def IsWellComposed {W : Type uW} [AddCommGroup W] [Module 𝕜 W] (S_W : LSpace 𝕜 L W) : Prop :=
  ∃ (ι : Type uι) (Z : ι → FinDimComplementedSubspace 𝕜 L)
    (e : W ≃ₗ[𝕜] L1DirectSum 𝕜 (fun μ : ι ↦ StrongDual 𝕜 (Z μ).subspace)),
    IsLIsometric S_W (wellComposedLSpace Z) e.toLinearMap

/-- Definitional equality for `IsWellComposed`. -/
theorem isWellComposed_def {W : Type uW} [AddCommGroup W] [Module 𝕜 W] (S_W : LSpace 𝕜 L W) :
    IsWellComposed.{u𝕜, uL, uW, uι} S_W =
      (∃ (ι : Type uι) (Z : ι → FinDimComplementedSubspace 𝕜 L)
        (e : W ≃ₗ[𝕜] L1DirectSum 𝕜 (fun μ : ι ↦ StrongDual 𝕜 (Z μ).subspace)),
        IsLIsometric S_W (wellComposedLSpace Z) e.toLinearMap) := by
  unfold IsWellComposed; rfl

/-- Characterization of `IsWellComposed`. -/
@[simp]
theorem isWellComposed_iff {W : Type uW} [AddCommGroup W] [Module 𝕜 W] (S_W : LSpace 𝕜 L W) :
    IsWellComposed.{u𝕜, uL, uW, uι} S_W ↔
      ∃ (ι : Type uι) (Z : ι → FinDimComplementedSubspace 𝕜 L)
        (e : W ≃ₗ[𝕜] L1DirectSum 𝕜 (fun μ : ι ↦ StrongDual 𝕜 (Z μ).subspace)),
        IsLIsometric S_W (wellComposedLSpace Z) e.toLinearMap := by
  rw [isWellComposed_def]

/-- Every canonical `wellComposedLSpace Z` satisfies `IsWellComposed`. -/
theorem wellComposedLSpace_isWellComposed {ι : Type uι}
    (Z : ι → FinDimComplementedSubspace 𝕜 L) :
    IsWellComposed.{u𝕜, uL, max uι uL u𝕜, uι} (wellComposedLSpace Z) := by
  rw [isWellComposed_def]
  exact ⟨ι, Z, LinearEquiv.refl 𝕜 _, (isLIsometric_def _ _ _).mpr fun u ↦ by simp⟩

/-- Being well-composed is invariant under `L`-isometric linear equivalence. -/
theorem IsWellComposed.of_isLIsometric {W₁ : Type uW} {W₂ : Type uP}
    [AddCommGroup W₁] [Module 𝕜 W₁] [AddCommGroup W₂] [Module 𝕜 W₂]
    {S₁ : LSpace 𝕜 L W₁} {S₂ : LSpace 𝕜 L W₂} {e : W₁ ≃ₗ[𝕜] W₂}
    (he : IsLIsometric S₁ S₂ e.toLinearMap) (hwc : IsWellComposed.{u𝕜, uL, uP, uι} S₂) :
    IsWellComposed.{u𝕜, uL, uW, uι} S₁ := by
  obtain ⟨ι, Z, e₂, he₂⟩ := (isWellComposed_iff S₂).mp hwc
  exact (isWellComposed_iff S₁).mpr ⟨ι, Z, e.trans e₂, he₂.comp he⟩

/-- Currying `L1DirectSum.curryEquiv` is `L`-isometric between `l1DirectSumLSpace S` over a
product index `ι₁ × ι₂` and the iterated `l1DirectSumLSpace`. -/
theorem isLIsometric_curryEquiv {ι₁ : Type*} {ι₂ : Type*} {X : ι₁ × ι₂ → Type*}
    [∀ p, NormedAddCommGroup (X p)] [∀ p, NormedSpace 𝕜 (X p)]
    (S : ∀ p : ι₁ × ι₂, LSpace 𝕜 L (X p)) :
    IsLIsometric (l1DirectSumLSpace S)
      (l1DirectSumLSpace fun i ↦ l1DirectSumLSpace fun j ↦ S (i, j))
      (L1DirectSum.curryEquiv (𝕜 := 𝕜) X).toLinearEquiv.toLinearMap := by
  classical
  rw [isLIsometric_def]
  intro u
  let Y := fun i : ι₁ ↦ L1DirectSum 𝕜 (fun j : ι₂ ↦ X (i, j))
  let w := lTensorMap L (L1DirectSum.curryEquiv (𝕜 := 𝕜) X).toLinearEquiv.toLinearMap u
  have hcoord : ∀ (i : ι₁) (j : ι₂),
      L1DirectSum.tensorRightDirectSumEquiv 𝕜 L (fun k ↦ X (i, k))
        (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L Y w i) j =
      L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u (i, j) := by
    intro i j
    dsimp [w]
    induction u using TensorProduct.inductionOn with
    | tmul ξ x =>
        rw [lTensorMap_tmul, L1DirectSum.tensorRightDirectSumEquiv_tmul,
          L1DirectSum.tensorRightDirectSumEquiv_tmul, L1DirectSum.tensorRightDirectSumEquiv_tmul]
        rfl
    | add _ _ h₁ h₂ => simp only [map_add, DirectSum.add_apply, h₁, h₂]
  let d := L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u
  let s : Finset (ι₁ × ι₂) := d.support
  let s₁ : Finset ι₁ := s.image Prod.fst
  let s₂ : Finset ι₂ := s.image Prod.snd
  have hs_prod : ∀ p : ι₁ × ι₂, d p ≠ 0 → p ∈ s₁ ×ˢ s₂ := fun p hp ↦ by
    have hps : p ∈ s := DFinsupp.mem_support_iff.mpr hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hps, Finset.mem_image_of_mem _ hps⟩
  have hs₁ : ∀ i : ι₁, L1DirectSum.tensorRightDirectSumEquiv 𝕜 L Y w i ≠ 0 → i ∈ s₁ := by
    intro i hi
    by_contra hni
    apply hi
    apply (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L (fun j ↦ X (i, j))).injective
    rw [map_zero]
    ext j
    rw [DirectSum.zero_apply, hcoord i j]
    by_contra hnz
    exact hni (Finset.mem_image_of_mem Prod.fst (DFinsupp.mem_support_iff.mpr hnz))
  have hs₂ : ∀ (i : ι₁) (j : ι₂),
      L1DirectSum.tensorRightDirectSumEquiv 𝕜 L (fun k ↦ X (i, k))
        (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L Y w i) j ≠ 0 → j ∈ s₂ := fun i j hj ↦ by
    rw [hcoord i j] at hj
    exact Finset.mem_image_of_mem Prod.snd (DFinsupp.mem_support_iff.mpr hj)
  rw [l1DirectSumLSpace_tensorNorm_eq_sum_of_support_subset _ w hs₁,
    l1DirectSumLSpace_tensorNorm_eq_sum_of_support_subset S u hs_prod]
  have hinner : ∀ i ∈ s₁,
      (l1DirectSumLSpace fun j ↦ S (i, j)).tensorNorm
        (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L Y w i) =
      ∑ j ∈ s₂, (S (i, j)).tensorNorm (d (i, j)) := fun i _ ↦ by
    rw [l1DirectSumLSpace_tensorNorm_eq_sum_of_support_subset _ _ (hs₂ i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoord i j]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']

/-- Index assignment packaging `(t, ν) : M × Λ` as `FinDimComplementedSubspace 𝕜 L`. -/
@[expose] def odotFreeSubspaceFamily {Λ : Type uΛ} (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM) :
    M × Λ → FinDimComplementedSubspace 𝕜 L :=
  fun p ↦ ⟨fam.subspace p.2, hfin p.2, fam.proj p.2, fam.norm_proj_le p.2,
    fam.proj_apply_coe p.2⟩

/-- For each `ν : Λ`, the coordinate fiber `{p : M × Λ // p.2 = ν}` of `odotFreeSubspaceFamily`
is in bijection with `M`, independent of `ν`. -/
def odotFreeSubspaceFamily_fiberEquiv {Λ : Type uΛ} (M : Type uM) (ν : Λ) :
    {p : M × Λ // p.2 = ν} ≃ M where
  toFun p := p.1.1
  invFun t := ⟨(t, ν), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl

/-- Explicit `L`-isometric linear equivalence between `odotFreeLSpace fam M` and
`wellComposedLSpace (odotFreeSubspaceFamily fam hfin M)`. -/
theorem odotFreeLSpace_lIsometric_wellComposedLSpace {Λ : Type uΛ}
    (fam : ComplementedFamily 𝕜 L Λ) (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    (M : Type uM) :
    IsLIsometric (odotFreeLSpace fam M)
      (wellComposedLSpace (odotFreeSubspaceFamily fam hfin M))
      (L1DirectSum.curryEquiv (𝕜 := 𝕜)
        (fun p : M × Λ ↦ StrongDual 𝕜 (fam.subspace p.2))).symm.toLinearEquiv.toLinearMap := by
  rw [wellComposedLSpace_def]
  exact (isLIsometric_curryEquiv
    (fun p : M × Λ ↦ minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace p.2)))).symm

/-- Every `⊙`-free `L`-space `odotFreeLSpace fam M` is well-composed. -/
theorem odotFreeLSpace_isWellComposed {Λ : Type uΛ} (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM) :
    IsWellComposed.{u𝕜, uL, max uM uΛ uL u𝕜, max uM uΛ} (odotFreeLSpace fam M) := by
  rw [isWellComposed_def]
  exact ⟨M × Λ, odotFreeSubspaceFamily fam hfin M,
    (L1DirectSum.curryEquiv (𝕜 := 𝕜)
      (fun p : M × Λ ↦ StrongDual 𝕜 (fam.subspace p.2))).symm.toLinearEquiv,
    odotFreeLSpace_lIsometric_wellComposedLSpace fam hfin M⟩

/-- Any `⊙`-free `L`-space `S_F` over `M` (when `fam` is finite-dimensional) is well-composed. -/
theorem IsFreeLSpace.isWellComposed_of_odot {Λ : Type uΛ} (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {F : Type (max uM uΛ uL u𝕜)} [AddCommGroup F] [Module 𝕜 F]
    {S_F : LSpace 𝕜 L F} {M : Type uM}
    (hfree : IsFreeLSpace (odotFunctor.{u𝕜, uL, max uM uΛ uL u𝕜, uΛ} fam) S_F M) :
    IsWellComposed.{u𝕜, uL, max uM uΛ uL u𝕜, max uM uΛ} S_F := by
  obtain ⟨e, he⟩ := hfree.unique_lIsometricEquiv (odotFree_isFreeLSpace fam hfin M)
  exact (odotFreeLSpace_isWellComposed fam hfin M).of_isLIsometric he

private def singleSubspaceFamily (Z : FinDimComplementedSubspace 𝕜 L) :
    ComplementedFamily 𝕜 L PUnit.{1} where
  subspace _ := Z.subspace
  proj _ := Z.proj
  norm_proj_le _ := Z.norm_proj_le
  proj_apply_coe _ := Z.proj_coe

private theorem minLSpace_strongDual_lift_of_preimage (Z : FinDimComplementedSubspace 𝕜 L)
    {G : Type v} {E : Type w} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} {τ : G →ₗ[𝕜] E} (hτc : IsLContractive S_G S_E τ)
    (φ : StrongDual 𝕜 ((singleSubspaceFamily Z).subspace ()) →ₗ[𝕜] E)
    (hex : ∃ u : L ⊗[𝕜] G, S_G.tensorNorm u ≤ 1 ∧
      lTensorMap L τ u =
        tensorEmb (singleSubspaceFamily Z) () E
          ((iNuEquiv (singleSubspaceFamily Z) () Z.finiteDimensional E).symm φ)) :
    ∃ ψ : StrongDual 𝕜 ((singleSubspaceFamily Z).subspace ()) →ₗ[𝕜] G,
      IsLContractive (minLSpace 𝕜 L (StrongDual 𝕜 ((singleSubspaceFamily Z).subspace ()))) S_G ψ ∧
        τ.comp ψ = φ := by
  let famZ := singleSubspaceFamily Z
  have hfin : FiniteDimensional 𝕜 (famZ.subspace ()) := Z.finiteDimensional
  obtain ⟨u, hu_norm, hu_eq⟩ := hex
  let u' : famZ.subspace () ⊗[𝕜] G := tensorProj famZ () G u
  have hu'_norm : S_G.tensorNorm (tensorEmb famZ () G u') ≤ 1 :=
    (tensorNorm_tensorEmb_tensorProj_le famZ () S_G u).trans hu_norm
  have hu'_map : lTensorMap (famZ.subspace ()) τ u' = (iNuEquiv famZ () hfin E).symm φ := by
    dsimp [u']
    rw [lTensorMap_tensorProj, hu_eq, tensorProj_tensorEmb]
  let ψ := odotNuFreeEquiv famZ () hfin S_G ⟨u', hu'_norm⟩
  refine ⟨ψ.1, ψ.2, ?_⟩
  have hnat := odotNuFreeEquiv_natural famZ () hfin τ hτc ⟨u', hu'_norm⟩
  rw [← hnat, odotNuFreeEquiv_apply, odotNuMap_apply, hu'_map, ← iNuEquiv_apply famZ () hfin E]
  exact (iNuEquiv famZ () hfin E).apply_symm_apply φ

/-- For every contractively complemented finite-dimensional subspace `Z ≤ L`,
`minLSpace 𝕜 L (StrongDual 𝕜 Z.subspace)` is metrically projective across arbitrary target
universes `v, w`. -/
theorem minLSpace_strongDual_isMetricallyProjective (Z : FinDimComplementedSubspace 𝕜 L) :
    IsMetricallyProjective.{u𝕜, uL, max uL u𝕜, v, w}
      (minLSpace 𝕜 L (StrongDual 𝕜 Z.subspace)) := by
  let famZ := singleSubspaceFamily Z
  change IsMetricallyProjective.{u𝕜, uL, max uL u𝕜, v, w}
    (minLSpace 𝕜 L (StrongDual 𝕜 (famZ.subspace ())))
  rw [isMetricallyProjective_iff]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφ
  obtain ⟨hτc, hsurj⟩ := (isLStrictlyCoisometric_iff).mp hτ
  refine minLSpace_strongDual_lift_of_preimage Z hτc φ (hsurj _ ?_)
  rw [lbNorm_iNuEquiv_symm famZ () Z.finiteDimensional S_E φ]
  exact hφ.lbNorm_le_one

/-- For every contractively complemented finite-dimensional subspace `Z ≤ L`,
`minLSpace 𝕜 L (StrongDual 𝕜 Z.subspace)` is extremely projective across arbitrary target
universes `v, w`. -/
theorem minLSpace_strongDual_isExtremelyProjective (Z : FinDimComplementedSubspace 𝕜 L) :
    IsExtremelyProjective.{u𝕜, uL, max uL u𝕜, v, w}
      (minLSpace 𝕜 L (StrongDual 𝕜 Z.subspace)) := by
  let famZ := singleSubspaceFamily Z
  change IsExtremelyProjective.{u𝕜, uL, max uL u𝕜, v, w}
    (minLSpace 𝕜 L (StrongDual 𝕜 (famZ.subspace ())))
  rw [isExtremelyProjective_iff]
  intro G E _ _ _ _ S_G S_E τ φ hτ _ hφlt
  obtain ⟨hτc, hsurj⟩ := (isLCoisometric_iff).mp hτ
  have hv₀ : S_E.tensorNorm
      (tensorEmb famZ () E ((iNuEquiv famZ () Z.finiteDimensional E).symm φ)) < 1 := by
    rwa [lbNorm_iNuEquiv_symm famZ () Z.finiteDimensional S_E φ]
  obtain ⟨u, hu_lt, hu_eq⟩ := hsurj _ hv₀
  exact minLSpace_strongDual_lift_of_preimage Z hτc φ ⟨u, hu_lt.le, hu_eq⟩

private theorem lbNorm_comp_lt_one_of_isLContractive {A B C : Type*}
    [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C]
    {S_A : LSpace 𝕜 L A} {S_B : LSpace 𝕜 L B} {S_C : LSpace 𝕜 L C}
    {φ : B →ₗ[𝕜] C} (hφb : IsLBounded S_B S_C φ) (hφlt : lbNorm S_B S_C φ < 1)
    {s : A →ₗ[𝕜] B} (hsc : IsLContractive S_A S_B s) :
    IsLBounded S_A S_C (φ.comp s) ∧ lbNorm S_A S_C (φ.comp s) < 1 := by
  refine ⟨hφb.comp hsc.isLBounded, ?_⟩
  exact (lbNorm_comp_le hφb hsc.isLBounded).trans_lt
    ((mul_le_of_le_one_right (lbNorm_nonneg _ _ _) hsc.lbNorm_le_one).trans_lt hφlt)

/-- An `ℓ^1`-direct sum `l1DirectSumLSpace S` of metrically projective `L`-spaces is metrically
projective. -/
theorem l1DirectSumLSpace_isMetricallyProjective {ι : Type uι} {X : ι → Type uE}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (S : ∀ i, LSpace 𝕜 L (X i))
    (hS : ∀ i, IsMetricallyProjective.{u𝕜, uL, uE, v, w} (S i)) :
    IsMetricallyProjective.{u𝕜, uL, max uι uE, v, w} (l1DirectSumLSpace S) := by
  rw [isMetricallyProjective_iff]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφ
  have hex : ∀ i : ι, ∃ ψ_i : X i →ₗ[𝕜] G,
      IsLContractive (S i) S_G ψ_i ∧
        τ.comp ψ_i = φ.comp (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap := fun i ↦
    (isMetricallyProjective_iff (S i)).mp (hS i) S_G S_E τ
      (φ.comp (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap) hτ
      (hφ.comp (single_isLIsometric S i).isLContractive)
  choose ψ hψc hψ_eq using hex
  refine ⟨L1DirectSum.coprodLM ψ, isLContractive_coprodLM S S_G ψ hψc, ?_⟩
  rw [comp_coprodLM]
  refine L1DirectSum.linearMap_ext fun i x ↦ ?_
  rw [L1DirectSum.coprodLM_single, hψ_eq i, LinearMap.comp_apply]
  rfl

/-- An `ℓ^1`-direct sum `l1DirectSumLSpace S` of extremely projective `L`-spaces is extremely
projective. -/
theorem l1DirectSumLSpace_isExtremelyProjective {ι : Type uι} {X : ι → Type uE}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (S : ∀ i, LSpace 𝕜 L (X i))
    (hS : ∀ i, IsExtremelyProjective.{u𝕜, uL, uE, v, w} (S i)) :
    IsExtremelyProjective.{u𝕜, uL, max uι uE, v, w} (l1DirectSumLSpace S) := by
  rw [isExtremelyProjective_iff]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
  have hex : ∀ i : ι, ∃ ψ_i : X i →ₗ[𝕜] G,
      IsLContractive (S i) S_G ψ_i ∧
        τ.comp ψ_i = φ.comp (L1DirectSum.single (𝕜 := 𝕜) i).toLinearMap := fun i ↦ by
    obtain ⟨hφi_b, hφi_lt⟩ := lbNorm_comp_lt_one_of_isLContractive hφb hφlt
      (single_isLIsometric S i).isLContractive
    exact (isExtremelyProjective_iff (S i)).mp (hS i) S_G S_E τ _ hτ hφi_b hφi_lt
  choose ψ hψc hψ_eq using hex
  refine ⟨L1DirectSum.coprodLM ψ, isLContractive_coprodLM S S_G ψ hψc, ?_⟩
  rw [comp_coprodLM]
  refine L1DirectSum.linearMap_ext fun i x ↦ ?_
  rw [L1DirectSum.coprodLM_single, hψ_eq i, LinearMap.comp_apply]
  rfl

private theorem isMetricallyProjective_of_isLIsometric {W₁ : Type uW} {W₂ : Type uP}
    [AddCommGroup W₁] [Module 𝕜 W₁] [AddCommGroup W₂] [Module 𝕜 W₂]
    {S₁ : LSpace 𝕜 L W₁} {S₂ : LSpace 𝕜 L W₂} {e : W₁ ≃ₗ[𝕜] W₂}
    (he : IsLIsometric S₁ S₂ e.toLinearMap)
    (h₂ : IsMetricallyProjective.{u𝕜, uL, uP, v, w} S₂) :
    IsMetricallyProjective.{u𝕜, uL, uW, v, w} S₁ := by
  rw [isMetricallyProjective_iff]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφ
  obtain ⟨ψ₀, hψ₀c, hψ₀_eq⟩ := (isMetricallyProjective_iff S₂).mp h₂ S_G S_E τ
    (φ.comp e.symm.toLinearMap) hτ (hφ.comp he.symm.isLContractive)
  refine ⟨ψ₀.comp e.toLinearMap, hψ₀c.comp he.isLContractive, ?_⟩
  rw [← LinearMap.comp_assoc, hψ₀_eq, LinearMap.comp_assoc]
  ext x; simp

private theorem isExtremelyProjective_of_isLIsometric {W₁ : Type uW} {W₂ : Type uP}
    [AddCommGroup W₁] [Module 𝕜 W₁] [AddCommGroup W₂] [Module 𝕜 W₂]
    {S₁ : LSpace 𝕜 L W₁} {S₂ : LSpace 𝕜 L W₂} {e : W₁ ≃ₗ[𝕜] W₂}
    (he : IsLIsometric S₁ S₂ e.toLinearMap)
    (h₂ : IsExtremelyProjective.{u𝕜, uL, uP, v, w} S₂) :
    IsExtremelyProjective.{u𝕜, uL, uW, v, w} S₁ := by
  rw [isExtremelyProjective_iff]
  intro G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
  obtain ⟨hφeb, hφelt⟩ := lbNorm_comp_lt_one_of_isLContractive hφb hφlt he.symm.isLContractive
  obtain ⟨ψ₀, hψ₀c, hψ₀_eq⟩ := (isExtremelyProjective_iff S₂).mp h₂ S_G S_E τ
    (φ.comp e.symm.toLinearMap) hτ hφeb hφelt
  refine ⟨ψ₀.comp e.toLinearMap, hψ₀c.comp he.isLContractive, ?_⟩
  rw [← LinearMap.comp_assoc, hψ₀_eq, LinearMap.comp_assoc]
  ext x; simp

/-- Every well-composed `L`-space is metrically projective across arbitrary target universes
`v, w`. -/
theorem IsWellComposed.isMetricallyProjective {W : Type uW} [AddCommGroup W] [Module 𝕜 W]
    {S_W : LSpace 𝕜 L W} (hwc : IsWellComposed.{u𝕜, uL, uW, uι} S_W) :
    IsMetricallyProjective.{u𝕜, uL, uW, v, w} S_W := by
  obtain ⟨ι, Z, e, he⟩ := (isWellComposed_iff S_W).mp hwc
  refine isMetricallyProjective_of_isLIsometric he ?_
  rw [wellComposedLSpace_def]
  exact l1DirectSumLSpace_isMetricallyProjective _ fun μ ↦
    minLSpace_strongDual_isMetricallyProjective (Z μ)

/-- Every well-composed `L`-space is extremely projective across arbitrary target universes
`v, w`. -/
theorem IsWellComposed.isExtremelyProjective {W : Type uW} [AddCommGroup W] [Module 𝕜 W]
    {S_W : LSpace 𝕜 L W} (hwc : IsWellComposed.{u𝕜, uL, uW, uι} S_W) :
    IsExtremelyProjective.{u𝕜, uL, uW, v, w} S_W := by
  obtain ⟨ι, Z, e, he⟩ := (isWellComposed_iff S_W).mp hwc
  refine isExtremelyProjective_of_isLIsometric he ?_
  rw [wellComposedLSpace_def]
  exact l1DirectSumLSpace_isExtremelyProjective _ fun μ ↦
    minLSpace_strongDual_isExtremelyProjective (Z μ)

/-- Every retract of a well-composed `L`-space is metrically projective across arbitrary target
universes `v, w`. -/
theorem IsRetract.isMetricallyProjective_of_isWellComposed
    {P : Type uP} {W : Type uW} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup W] [Module 𝕜 W]
    {S_P : LSpace 𝕜 L P} {S_W : LSpace 𝕜 L W}
    (hret : IsRetract S_P S_W) (hwc : IsWellComposed.{u𝕜, uL, uW, uι} S_W) :
    IsMetricallyProjective.{u𝕜, uL, uP, v, w} S_P :=
  hret.isMetricallyProjective hwc.isMetricallyProjective

/-- Every near-retract of a well-composed `L`-space is extremely projective across arbitrary
target universes `v, w`. -/
theorem IsNearRetract.isExtremelyProjective_of_isWellComposed
    {P : Type uP} {W : Type uW} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup W] [Module 𝕜 W]
    {S_P : LSpace 𝕜 L P} {S_W : LSpace 𝕜 L W}
    (hnear : IsNearRetract S_P S_W) (hwc : IsWellComposed.{u𝕜, uL, uW, uι} S_W) :
    IsExtremelyProjective.{u𝕜, uL, uP, v, w} S_P :=
  hnear.isExtremelyProjective hwc.isExtremelyProjective

/-- Every almost `L`-direct summand of a well-composed `L`-space is extremely projective across
arbitrary target universes `v, w`. -/
theorem IsAlmostLDirectSummand.isExtremelyProjective_of_isWellComposed
    {P : Type uP} {W : Type uW} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup W] [Module 𝕜 W]
    {S_P : LSpace 𝕜 L P} {S_W : LSpace 𝕜 L W}
    (halm : IsAlmostLDirectSummand S_P S_W) (hwc : IsWellComposed.{u𝕜, uL, uW, uι} S_W) :
    IsExtremelyProjective.{u𝕜, uL, uP, v, w} S_P :=
  halm.isExtremelyProjective hwc.isExtremelyProjective

/-- Transporting `IsRetract` along an `L`-isometric linear equivalence of the ambient space. -/
theorem IsRetract.of_isLIsometric_right {E : Type uP} {G₁ : Type uG} {G₂ : Type uW}
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup G₁] [Module 𝕜 G₁] [AddCommGroup G₂] [Module 𝕜 G₂]
    {S_E : LSpace 𝕜 L E} {S₁ : LSpace 𝕜 L G₁} {S₂ : LSpace 𝕜 L G₂}
    (hret : IsRetract S_E S₁) {e : G₁ ≃ₗ[𝕜] G₂} (he : IsLIsometric S₁ S₂ e.toLinearMap) :
    IsRetract S_E S₂ := by
  rw [isRetract_def] at hret ⊢
  obtain ⟨σ, hσ⟩ := hret
  rw [isRetraction_def] at hσ
  obtain ⟨hσc, ρ, hρc, hcomp⟩ := hσ
  refine ⟨σ.comp e.symm.toLinearMap, ?_⟩
  rw [isRetraction_def]
  refine ⟨hσc.comp he.symm.isLContractive, e.toLinearMap.comp ρ, he.isLContractive.comp hρc, ?_⟩
  ext x
  have hx : σ (ρ x) = x := LinearMap.congr_fun hcomp x
  simp [hx]

/-- Transporting `IsNearRetract` along an `L`-isometric linear equivalence of the ambient space. -/
theorem IsNearRetract.of_isLIsometric_right {E : Type uP} {G₁ : Type uG} {G₂ : Type uW}
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup G₁] [Module 𝕜 G₁] [AddCommGroup G₂] [Module 𝕜 G₂]
    {S_E : LSpace 𝕜 L E} {S₁ : LSpace 𝕜 L G₁} {S₂ : LSpace 𝕜 L G₂}
    (hnear : IsNearRetract S_E S₁) {e : G₁ ≃ₗ[𝕜] G₂} (he : IsLIsometric S₁ S₂ e.toLinearMap) :
    IsNearRetract S_E S₂ := by
  rw [isNearRetract_def] at hnear ⊢
  obtain ⟨σ, hσ⟩ := hnear
  rw [isNearRetraction_def] at hσ
  obtain ⟨hσc, hinv⟩ := hσ
  refine ⟨σ.comp e.symm.toLinearMap, ?_⟩
  rw [isNearRetraction_def]
  refine ⟨hσc.comp he.symm.isLContractive, fun ε hε ↦ ?_⟩
  obtain ⟨ρ, hρb, hρlt, hcomp⟩ := hinv ε hε
  have hec := he.isLContractive
  refine ⟨e.toLinearMap.comp ρ, hec.isLBounded.comp hρb, ?_, ?_⟩
  · exact (lbNorm_comp_le hec.isLBounded hρb).trans_lt
      ((mul_le_of_le_one_left (lbNorm_nonneg _ _ _) hec.lbNorm_le_one).trans_lt hρlt)
  · ext x
    have hx : σ (ρ x) = x := LinearMap.congr_fun hcomp x
    simp [hx]

/-- When `L` is properly presented relative to a finite-dimensional family `fam`, every metrically
projective `L`-space `S_P` is a retract of some `wellComposedLSpace Z`. -/
theorem IsMetricallyProjective.exists_isRetract_wellComposedLSpace_of_family {Λ : Type uΛ}
    (fam : ComplementedFamily 𝕜 L Λ) (hp : fam.IsProperlyPresented)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hmp : IsMetricallyProjective.{u𝕜, uL, uP, max uP uΛ uL u𝕜, uP} S_P) :
    ∃ (ι : Type (max uP uΛ uL)) (Z : ι → FinDimComplementedSubspace 𝕜 L),
      IsRetract S_P (wellComposedLSpace Z) := by
  let M := ∀ ν : Λ, OdotFiber fam ν S_P
  exact ⟨M × Λ, odotFreeSubspaceFamily fam hfin M,
    (hmp.isRetract_odotFreeLSpace fam hp hfin).of_isLIsometric_right
      (odotFreeLSpace_lIsometric_wellComposedLSpace fam hfin M)⟩

/-- Under `IsProperlyPresentedLSpace 𝕜 L`, every metrically projective `L`-space `S_P` is a
retract of some `wellComposedLSpace Z`. -/
theorem IsMetricallyProjective.exists_isRetract_wellComposedLSpace
    (hp : IsProperlyPresentedLSpace 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hmp : IsMetricallyProjective.{u𝕜, uL, uP, max uP uL u𝕜, uP} S_P) :
    ∃ (ι : Type (max uP uL)) (Z : ι → FinDimComplementedSubspace 𝕜 L),
      IsRetract S_P (wellComposedLSpace Z) :=
  hmp.exists_isRetract_wellComposedLSpace_of_family (allFinDimComplementedFamily 𝕜 L)
    ((isProperlyPresentedLSpace_def 𝕜 L) ▸ hp) (allFinDimComplementedFamily_finiteDimensional 𝕜 L)

/-- Under `IsProperlyPresentedLSpace 𝕜 L`, every metrically projective `L`-space `S_P` is a
retract of some well-composed `L`-space. -/
theorem IsMetricallyProjective.exists_isWellComposed_isRetract
    (hp : IsProperlyPresentedLSpace 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hmp : IsMetricallyProjective.{u𝕜, uL, uP, max uP uL u𝕜, uP} S_P) :
    ∃ (W : Type (max uP uL u𝕜)) (_ : AddCommGroup W) (_ : Module 𝕜 W) (S_W : LSpace 𝕜 L W),
      IsWellComposed.{u𝕜, uL, max uP uL u𝕜, max uP uL} S_W ∧ IsRetract S_P S_W := by
  obtain ⟨ι, Z, hret⟩ := hmp.exists_isRetract_wellComposedLSpace hp
  exact ⟨L1DirectSum 𝕜 (fun μ : ι ↦ StrongDual 𝕜 (Z μ).subspace), inferInstance, inferInstance,
    wellComposedLSpace Z, wellComposedLSpace_isWellComposed Z, hret⟩

/-- When `L` is properly presented relative to a finite-dimensional family `fam`, every extremely
projective `L`-space `S_P` is a near-retract of some `wellComposedLSpace Z`. -/
theorem IsExtremelyProjective.exists_isNearRetract_wellComposedLSpace_of_family {Λ : Type uΛ}
    (fam : ComplementedFamily 𝕜 L Λ) (hp : fam.IsProperlyPresented)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hep : IsExtremelyProjective.{u𝕜, uL, uP, max uP uΛ uL u𝕜, uP} S_P) :
    ∃ (ι : Type (max uP uΛ uL)) (Z : ι → FinDimComplementedSubspace 𝕜 L),
      IsNearRetract S_P (wellComposedLSpace Z) := by
  let M := ∀ ν : Λ, OdotFiber fam ν S_P
  exact ⟨M × Λ, odotFreeSubspaceFamily fam hfin M,
    (hep.isNearRetract_odotFreeLSpace fam hp hfin).of_isLIsometric_right
      (odotFreeLSpace_lIsometric_wellComposedLSpace fam hfin M)⟩

/-- Under `IsProperlyPresentedLSpace 𝕜 L`, every extremely projective `L`-space `S_P` is a
near-retract of some `wellComposedLSpace Z`. -/
theorem IsExtremelyProjective.exists_isNearRetract_wellComposedLSpace
    (hp : IsProperlyPresentedLSpace 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hep : IsExtremelyProjective.{u𝕜, uL, uP, max uP uL u𝕜, uP} S_P) :
    ∃ (ι : Type (max uP uL)) (Z : ι → FinDimComplementedSubspace 𝕜 L),
      IsNearRetract S_P (wellComposedLSpace Z) :=
  hep.exists_isNearRetract_wellComposedLSpace_of_family (allFinDimComplementedFamily 𝕜 L)
    ((isProperlyPresentedLSpace_def 𝕜 L) ▸ hp) (allFinDimComplementedFamily_finiteDimensional 𝕜 L)

/-- Under `IsProperlyPresentedLSpace 𝕜 L`, every extremely projective `L`-space `S_P` is a
near-retract of some well-composed `L`-space. -/
theorem IsExtremelyProjective.exists_isWellComposed_isNearRetract
    (hp : IsProperlyPresentedLSpace 𝕜 L)
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] {S_P : LSpace 𝕜 L P}
    (hep : IsExtremelyProjective.{u𝕜, uL, uP, max uP uL u𝕜, uP} S_P) :
    ∃ (W : Type (max uP uL u𝕜)) (_ : AddCommGroup W) (_ : Module 𝕜 W) (S_W : LSpace 𝕜 L W),
      IsWellComposed.{u𝕜, uL, max uP uL u𝕜, max uP uL} S_W ∧ IsNearRetract S_P S_W := by
  obtain ⟨ι, Z, hnear⟩ := hep.exists_isNearRetract_wellComposedLSpace hp
  exact ⟨L1DirectSum 𝕜 (fun μ : ι ↦ StrongDual 𝕜 (Z μ).subspace), inferInstance, inferInstance,
    wellComposedLSpace Z, wellComposedLSpace_isWellComposed Z, hnear⟩

private theorem isLStrictlyCoisometric_comp_lIsometric {G₁ : Type uG} {G₂ : Type uW} {E : Type uE}
    [AddCommGroup G₁] [Module 𝕜 G₁] [AddCommGroup G₂] [Module 𝕜 G₂] [AddCommGroup E] [Module 𝕜 E]
    {S₁ : LSpace 𝕜 L G₁} {S₂ : LSpace 𝕜 L G₂} {S_E : LSpace 𝕜 L E}
    {π : G₂ →ₗ[𝕜] E} (hπ : IsLStrictlyCoisometric S₂ S_E π)
    {e : G₁ ≃ₗ[𝕜] G₂} (he : IsLIsometric S₁ S₂ e.toLinearMap) :
    IsLStrictlyCoisometric S₁ S_E (π.comp e.toLinearMap) := by
  rw [isLStrictlyCoisometric_iff] at hπ ⊢
  refine ⟨hπ.1.comp he.isLContractive, fun v hv ↦ ?_⟩
  obtain ⟨u₂, hu₂_norm, hu₂_eq⟩ := hπ.2 v hv
  let u₁ := lTensorMap L e.symm.toLinearMap u₂
  have heu₁ : lTensorMap L e.toLinearMap u₁ = u₂ := by
    dsimp [u₁]
    rw [← LinearMap.comp_apply, ← lTensorMap_comp]
    have heid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [heid, lTensorMap_id, LinearMap.id_apply]
  refine ⟨u₁, ?_, ?_⟩
  · rwa [← (isLIsometric_def S₁ S₂ e.toLinearMap).mp he u₁, heu₁]
  · rw [lTensorMap_comp, LinearMap.comp_apply, heu₁, hu₂_eq]

/-- When `L` is properly presented relative to a finite-dimensional family `fam`, every `L`-space
`S_E` is an `L`-strictly coisometric image of some `wellComposedLSpace Z`. -/
theorem exists_isLStrictlyCoisometric_wellComposedLSpace_of_family {Λ : Type uΛ}
    (fam : ComplementedFamily 𝕜 L Λ) (hp : fam.IsProperlyPresented)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    ∃ (ι : Type (max uE uΛ uL)) (Z : ι → FinDimComplementedSubspace 𝕜 L)
      (π : L1DirectSum 𝕜 (fun μ : ι ↦ StrongDual 𝕜 (Z μ).subspace) →ₗ[𝕜] E),
      IsLStrictlyCoisometric (wellComposedLSpace Z) S_E π := by
  let M := ∀ ν : Λ, OdotFiber fam ν S_E
  let Z := odotFreeSubspaceFamily fam hfin M
  let e₀ := (L1DirectSum.curryEquiv (𝕜 := 𝕜)
    (fun p : M × Λ ↦ StrongDual 𝕜 (fam.subspace p.2))).symm.toLinearEquiv
  have he : IsLIsometric (wellComposedLSpace Z) (odotFreeLSpace fam M) e₀.symm.toLinearMap :=
    (odotFreeLSpace_lIsometric_wellComposedLSpace fam hfin M).symm
  exact ⟨M × Λ, Z, (odotPi fam hfin S_E).comp e₀.symm.toLinearMap,
    isLStrictlyCoisometric_comp_lIsometric (odotPi_isLStrictlyCoisometric fam hp hfin S_E) he⟩

/-- When `IsProperlyPresentedLSpace 𝕜 L` holds, every `L`-space `S_E` is an `L`-strictly
coisometric image of some `wellComposedLSpace Z`. -/
theorem exists_isLStrictlyCoisometric_wellComposedLSpace (hp : IsProperlyPresentedLSpace 𝕜 L)
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    ∃ (ι : Type (max uE uL)) (Z : ι → FinDimComplementedSubspace 𝕜 L)
      (π : L1DirectSum 𝕜 (fun μ : ι ↦ StrongDual 𝕜 (Z μ).subspace) →ₗ[𝕜] E),
      IsLStrictlyCoisometric (wellComposedLSpace Z) S_E π :=
  exists_isLStrictlyCoisometric_wellComposedLSpace_of_family (allFinDimComplementedFamily 𝕜 L)
    ((isProperlyPresentedLSpace_def 𝕜 L) ▸ hp) (allFinDimComplementedFamily_finiteDimensional 𝕜 L)
    S_E

/-- When `IsProperlyPresentedLSpace 𝕜 L` holds, every `L`-space `S_E` is an `L`-strictly
coisometric image of some well-composed `L`-space. -/
theorem exists_isWellComposed_isLStrictlyCoisometric (hp : IsProperlyPresentedLSpace 𝕜 L)
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    ∃ (W : Type (max uE uL u𝕜)) (_ : AddCommGroup W) (_ : Module 𝕜 W) (S_W : LSpace 𝕜 L W)
      (π : W →ₗ[𝕜] E),
      IsWellComposed.{u𝕜, uL, max uE uL u𝕜, max uE uL} S_W ∧ IsLStrictlyCoisometric S_W S_E π := by
  obtain ⟨ι, Z, π, hπ⟩ := exists_isLStrictlyCoisometric_wellComposedLSpace hp S_E
  exact ⟨L1DirectSum 𝕜 (fun μ : ι ↦ StrongDual 𝕜 (Z μ).subspace), inferInstance, inferInstance,
    wellComposedLSpace Z, π, wellComposedLSpace_isWellComposed Z, hπ⟩

end ProperlyPresentedAndWellComposed

end Papers.arxiv_2109_01786

end

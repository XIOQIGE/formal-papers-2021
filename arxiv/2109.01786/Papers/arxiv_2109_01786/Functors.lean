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

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2109_01786.Defs

import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp

/-!
# Functors `LNor_1 → Set`, Complemented Subspace Families, and Admissibility

This module formalizes the functorial framework and admissibility criteria from Section 2 of
Helemskii and Oikhberg (*Free and projective generalized multinormed spaces*, arXiv:2109.01786v1)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2109_01786.LFunctor`, `Papers.arxiv_2109_01786.LFunctor.IsAdmissible`:
  functors `□ : LNor_1 → Set` on `L`-spaces and `□`-admissible `L`-contractive operators.
- `Papers.arxiv_2109_01786.circleMap`, `Papers.arxiv_2109_01786.circleFunctor`,
  `Papers.arxiv_2109_01786.circleFunctor_isAdmissible_iff`: the closed unit-ball functor `○`
  and characterization of `○`-admissible operators as `L`-strictly coisometric maps.
- `Papers.arxiv_2109_01786.ComplementedFamily`,
  `Papers.arxiv_2109_01786.ComplementedFamily.projEndo`,
  `Papers.arxiv_2109_01786.ComplementedFamily.top`,
  `Papers.arxiv_2109_01786.ComplementedFamily.bot`,
  `Papers.arxiv_2109_01786.ComplementedFamily.condExp`: families `(L^ν)_{ν ∈ Λ}` of
  contractively complemented subspaces of `L`, including finite-partition conditional expectation
  families on `Lp 𝕜 p μ`.
- `Papers.arxiv_2109_01786.tensorEmb`, `Papers.arxiv_2109_01786.tensorProj`,
  `Papers.arxiv_2109_01786.OdotFiber`, `Papers.arxiv_2109_01786.OdotOpenFiber`,
  `Papers.arxiv_2109_01786.odotNuFunctor`, `Papers.arxiv_2109_01786.odotFunctor`,
  `Papers.arxiv_2109_01786.odotOpenFunctor`: the subspace unit-ball functors `⊙_ν`, `⊙`, and
  `⊙^0`.
- `Papers.arxiv_2109_01786.IsLStrictlyCoisometric.odot_isAdmissible`,
  `Papers.arxiv_2109_01786.IsLCoisometric.odotOpen_isAdmissible`,
  `Papers.arxiv_2109_01786.ComplementedFamily.IsProperlyPresented`,
  `Papers.arxiv_2109_01786.odot_contractive_iff`,
  `Papers.arxiv_2109_01786.odotOpen_contractive_iff`,
  `Papers.arxiv_2109_01786.odot_isAdmissible_iff`,
  `Papers.arxiv_2109_01786.odotOpen_isAdmissible_iff`: coisometry admissibility and proper
  presentation criteria for `⊙` and `⊙^0`.

## Source correspondence

- `\label{d:admissible}`: `LFunctor`, `LFunctor.IsAdmissible`.
- `\label{e:LNor1}`: `circleMap`, `circleFunctor`, `circleFunctor_isAdmissible_iff`.
- `\label{e:contractively complemented subspaces}`: `ComplementedFamily`,
  `ComplementedFamily.condExp`, `ComplementedFamily.condExp_finiteDimensional`.
- `\label{eq:odot nu}`: `odotNuFunctor`, `odotFunctor`, `odotMap_apply`.
- `\label{p:coisometric admissible}`: `odotMap_surjective_of_isLStrictlyCoisometric`,
  `IsLStrictlyCoisometric.odot_isAdmissible`, `odotOpenMap_surjective_of_isLCoisometric`,
  `IsLCoisometric.odotOpen_isAdmissible`.
- `\label{p:odot criterion}`: `ComplementedFamily.IsProperlyPresented`, `odot_contractive_iff`,
  `odot_lbNorm_le_one_iff`, `odotOpen_contractive_iff`, `odot_isAdmissible_iff`,
  `odotOpen_isAdmissible_iff`.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal TensorProduct

namespace Papers.arxiv_2109_01786

private theorem exists_fin_sum_tmul {𝕜 L E : Type*} [CommRing 𝕜]
    [AddCommGroup L] [Module 𝕜 L] [AddCommGroup E] [Module 𝕜 E] (u : L ⊗[𝕜] E) :
    ∃ (n : ℕ) (ξ : Fin n → L) (x : Fin n → E), u = ∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x => exact ⟨1, fun _ ↦ ξ, fun _ ↦ x, by simp⟩
  | add _ _ h₁ h₂ =>
      obtain ⟨n₁, ξ₁, x₁, rfl⟩ := h₁
      obtain ⟨n₂, ξ₂, x₂, rfl⟩ := h₂
      refine ⟨n₁ + n₂, Fin.append ξ₁ ξ₂, Fin.append x₁ x₂, ?_⟩
      simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

section FunctorsAndAdmissibility

universe u𝕜 uL uE uG uS uΛ

/-- A functor `□ : LNor₁ → Set` on `L`-spaces (with underlying modules in `Type uE`). -/
structure LFunctor (𝕜 : Type u𝕜) (L : Type uL)
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] where
  /-- Object assignment sending an `L`-space `S_E` to `□(E)`. -/
  obj : ∀ {E : Type uE} [AddCommGroup E] [Module 𝕜 E], LSpace 𝕜 L E → Type uS
  /-- Morphism assignment sending an `L`-contractive operator `φ` to `□(φ)`. -/
  map : ∀ {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} (φ : G →ₗ[𝕜] E),
    IsLContractive S_G S_E φ → obj S_G → obj S_E
  /-- Functoriality on identity morphisms. -/
  map_id : ∀ {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) (x : obj S_E),
    map (LinearMap.id : E →ₗ[𝕜] E) (isLContractive_id S_E) x = x
  /-- Functoriality on composition of `L`-contractive morphisms. -/
  map_comp : ∀ {G E F : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    {S_F : LSpace 𝕜 L F} {ψ : E →ₗ[𝕜] F} {φ : G →ₗ[𝕜] E}
    (hψ : IsLContractive S_E S_F ψ) (hφ : IsLContractive S_G S_E φ) (x : obj S_G),
    map (ψ.comp φ) (hψ.comp hφ) x = map ψ hψ (map φ hφ x)

namespace LFunctor

variable {𝕜 : Type u𝕜} {L : Type uL} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- An operator `τ : G →ₗ[𝕜] E` is `□`-admissible if it is `L`-contractive and
`□(τ) : □(G) → □(E)` is surjective. -/
def IsAdmissible (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) : Prop :=
  ∃ hτ : IsLContractive S_G S_E τ, Function.Surjective (sq.map τ hτ)

/-- Definitional equality for `LFunctor.IsAdmissible`. -/
theorem isAdmissible_def (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) :
    sq.IsAdmissible S_G S_E τ =
      (∃ hτ : IsLContractive S_G S_E τ, Function.Surjective (sq.map τ hτ)) := by
  unfold IsAdmissible; rfl

/-- Characterization of `LFunctor.IsAdmissible` via `L`-contractivity and surjectivity on `□`. -/
@[simp]
theorem isAdmissible_iff (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) :
    sq.IsAdmissible S_G S_E τ ↔
      ∃ hτ : IsLContractive S_G S_E τ, Function.Surjective (sq.map τ hτ) := by
  rw [isAdmissible_def]

/-- Every `□`-admissible operator is `L`-contractive. -/
theorem IsAdmissible.isLContractive {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} {τ : G →ₗ[𝕜] E}
    (h : sq.IsAdmissible S_G S_E τ) : IsLContractive S_G S_E τ :=
  ((sq.isAdmissible_iff S_G S_E τ).mp h).1

/-- Every `□`-admissible operator induces a surjection `□(G) → □(E)`. -/
theorem IsAdmissible.surjective {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} {τ : G →ₗ[𝕜] E}
    (h : sq.IsAdmissible S_G S_E τ) : Function.Surjective (sq.map τ h.isLContractive) :=
  ((sq.isAdmissible_iff S_G S_E τ).mp h).2

end LFunctor

section CircleFunctor

variable {𝕜 : Type u𝕜} {L : Type uL} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- Morphism assignment of `○` across arbitrary universes, restricting `φ_∞` to `closedUnitBall`.
-/
def circleMap {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ) :
    S_G.closedUnitBall → S_E.closedUnitBall :=
  fun u ↦ ⟨lTensorMap L φ u.1, (S_E.mem_closedUnitBall_iff).mpr
    (((isLContractive_def S_G S_E φ).mp hφ u.1).trans ((S_G.mem_closedUnitBall_iff).mp u.2))⟩

/-- Underlying tensor value of `circleMap φ hφ u`. -/
@[simp]
theorem circleMap_apply {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ) (u : S_G.closedUnitBall) :
    (circleMap φ hφ u).1 = lTensorMap L φ u.1 := by
  unfold circleMap; rfl

/-- Surjectivity of `circleMap τ hτ` is equivalent to `τ` being `L`-strictly coisometric. -/
theorem circleMap_surjective_iff {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    {τ : G →ₗ[𝕜] E} (hτ : IsLContractive S_G S_E τ) :
    Function.Surjective (circleMap τ hτ) ↔ IsLStrictlyCoisometric S_G S_E τ := by
  rw [isLStrictlyCoisometric_iff]
  refine ⟨fun hsurj ↦ ⟨hτ, fun v hv ↦ ?_⟩, fun ⟨_, hsurj⟩ ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hsurj ⟨v, (S_E.mem_closedUnitBall_iff).mpr hv⟩
    exact ⟨u.1, (S_G.mem_closedUnitBall_iff).mp u.2, congrArg Subtype.val hu⟩
  · obtain ⟨u, hu, huv⟩ := hsurj v ((S_E.mem_closedUnitBall_iff).mp hv)
    exact ⟨⟨u, (S_G.mem_closedUnitBall_iff).mpr hu⟩, Subtype.ext huv⟩

variable (𝕜 L) in
/-- The closed unit-ball functor `○ : LNor_1 → Set` sending `S_E` to `S_E.closedUnitBall`. -/
@[expose] def circleFunctor : LFunctor.{u𝕜, uL, uE, max uL uE} 𝕜 L where
  obj S_E := S_E.closedUnitBall
  map φ hφ := circleMap φ hφ
  map_id _ _ := Subtype.ext <| by simp
  map_comp _ _ _ := Subtype.ext <| by simp [lTensorMap_comp]

/-- Equivalence identifying `(circleFunctor 𝕜 L).obj S_E` with `S_E.closedUnitBall`. -/
@[expose] def circleFunctorObjEquiv {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) :
    (circleFunctor.{u𝕜, uL, uE} 𝕜 L).obj S_E ≃ S_E.closedUnitBall :=
  Equiv.refl _

/-- Naturality of `circleFunctorObjEquiv` with respect to `circleMap`. -/
@[simp]
theorem circleFunctorObjEquiv_map {G E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ)
    (u : (circleFunctor.{u𝕜, uL, uE} 𝕜 L).obj S_G) :
    circleFunctorObjEquiv S_E ((circleFunctor 𝕜 L).map φ hφ u) =
      circleMap φ hφ (circleFunctorObjEquiv S_G u) :=
  rfl

/-- Compatibility of `(circleFunctor 𝕜 L).map` with `(circleFunctorObjEquiv _).symm`. -/
@[simp]
theorem circleFunctor_map_symm {G E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ) (u : S_G.closedUnitBall) :
    (circleFunctor 𝕜 L).map φ hφ ((circleFunctorObjEquiv S_G).symm u) =
      (circleFunctorObjEquiv S_E).symm (circleMap φ hφ u) :=
  rfl

/-- An operator `τ` is `○`-admissible if and only if it is `L`-strictly coisometric. -/
theorem circleFunctor_isAdmissible_iff {G E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (τ : G →ₗ[𝕜] E) :
    (circleFunctor 𝕜 L).IsAdmissible S_G S_E τ ↔ IsLStrictlyCoisometric S_G S_E τ := by
  rw [LFunctor.isAdmissible_iff]
  refine ⟨fun ⟨hτ, hsurj⟩ ↦ (circleMap_surjective_iff hτ).mp hsurj, fun h ↦ ?_⟩
  have hτ := ((isLStrictlyCoisometric_iff).mp h).1
  exact ⟨hτ, (circleMap_surjective_iff hτ).mpr h⟩

end CircleFunctor

section ComplementedFamilies

/-- A family `(L^ν)_{ν ∈ Λ}` of contractively complemented subspaces of `L`, equipped with
contractive linear projections `Q^ν : L →L[𝕜] L^ν`. -/
structure ComplementedFamily (𝕜 : Type u𝕜) (L : Type uL) (Λ : Type uΛ)
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] where
  /-- The `ν`-th subspace `L^ν ≤ L`. -/
  subspace : Λ → Submodule 𝕜 L
  /-- The contractive projection `Q^ν : L →L[𝕜] L^ν`. -/
  proj : ∀ ν : Λ, L →L[𝕜] subspace ν
  /-- Contractivity of `Q^ν`: `‖Q^ν‖ ≤ 1`. -/
  norm_proj_le : ∀ ν : Λ, ‖proj ν‖ ≤ 1
  /-- Projection property: `Q^ν` fixes elements of `L^ν`. -/
  proj_apply_coe : ∀ (ν : Λ) (y : subspace ν), proj ν y = y

namespace ComplementedFamily

section ProjEndo

variable {𝕜 : Type u𝕜} {L : Type uL} {Λ : Type uΛ}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- Ambient projection endomorphism `(subspace ν).subtypeL.comp (proj ν) : L →L[𝕜] L`. -/
def projEndo (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ) : L →L[𝕜] L :=
  (fam.subspace ν).subtypeL.comp (fam.proj ν)

/-- Definitional equality for `ComplementedFamily.projEndo`. -/
theorem projEndo_def (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ) :
    fam.projEndo ν = (fam.subspace ν).subtypeL.comp (fam.proj ν) := by
  unfold projEndo; rfl

/-- Pointwise evaluation of `fam.projEndo ν`. -/
@[simp]
theorem projEndo_apply (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ) (ξ : L) :
    fam.projEndo ν ξ = (fam.proj ν ξ : L) := by
  rw [projEndo_def]; rfl

/-- Operator norm bound `‖fam.projEndo ν‖ ≤ 1`. -/
theorem norm_projEndo_le (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ) : ‖fam.projEndo ν‖ ≤ 1 := by
  rw [projEndo_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (fam.subspace ν).subtypeₗᵢ.norm_toContinuousLinearMap_le
      (fam.norm_proj_le ν) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- `fam.proj ν` fixes elements of `fam.subspace ν`. -/
@[simp]
theorem proj_coe (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ) (y : fam.subspace ν) :
    fam.proj ν y = y :=
  fam.proj_apply_coe ν y

/-- `fam.projEndo ν` acts as the identity on `fam.subspace ν`. -/
theorem projEndo_apply_coe (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ) (y : fam.subspace ν) :
    fam.projEndo ν y = y := by
  simp

/-- Idempotence of `fam.projEndo ν`. -/
theorem projEndo_idem (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ) (ξ : L) :
    fam.projEndo ν (fam.projEndo ν ξ) = fam.projEndo ν ξ := by
  simp

end ProjEndo

/-- Canonical `PUnit`-indexed family consisting solely of the full space `⊤ : Submodule 𝕜 L`. -/
@[expose] def top (𝕜 : Type u𝕜) (L : Type uL) [RCLike 𝕜] [NormedAddCommGroup L]
    [NormedSpace 𝕜 L] : ComplementedFamily 𝕜 L PUnit where
  subspace _ := ⊤
  proj _ := LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨ξ, Submodule.mem_top⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun _ ↦ by simp
  norm_proj_le _ := LinearMap.mkContinuous_norm_le _ zero_le_one _
  proj_apply_coe _ _ := Subtype.ext rfl

/-- Every fiber of `ComplementedFamily.top 𝕜 L` is `⊤`. -/
@[simp]
theorem top_subspace {𝕜 : Type u𝕜} {L : Type uL}
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] (ν : PUnit) :
    (top 𝕜 L).subspace ν = ⊤ :=
  rfl

/-- The projection of `ComplementedFamily.top 𝕜 L` acts as the identity on `L`. -/
theorem top_proj_apply {𝕜 : Type u𝕜} {L : Type uL}
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] (ξ : L) :
    ((top 𝕜 L).proj () ξ : L) = ξ :=
  rfl

/-- The ambient projection endomorphism of `ComplementedFamily.top 𝕜 L` is the identity on `L`. -/
theorem top_projEndo_apply {𝕜 : Type u𝕜} {L : Type uL}
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] (ξ : L) :
    (top 𝕜 L).projEndo () ξ = ξ := by
  rw [projEndo_apply]
  rfl

/-- Trivial `PUnit`-indexed family consisting of the zero subspace `{⊥}`. -/
@[expose] def bot (𝕜 : Type u𝕜) (L : Type uL) [RCLike 𝕜] [NormedAddCommGroup L]
    [NormedSpace 𝕜 L] : ComplementedFamily 𝕜 L PUnit where
  subspace _ := ⊥
  proj _ := 0
  norm_proj_le _ := by simp
  proj_apply_coe _ y := Subtype.ext ((Submodule.mem_bot 𝕜).mp y.2).symm

/-- On `L = Lp 𝕜 p μ` for a finite measure `μ` and `1 ≤ p ≤ ∞`, sub-`σ`-algebras generated by
finite measurable partitions yield a `ComplementedFamily` of subspaces via conditional
expectation `MeasureTheory.condExpLpCLM`. -/
def condExp (𝕜 : Type u𝕜) [RCLike 𝕜] {α : Type*} [m0 : MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ComplementedFamily 𝕜 (Lp 𝕜 p μ)
      {m : MeasurableSpace α //
        m ≤ m0 ∧ ∃ (n : ℕ) (g : α → Fin n),
          @Measurable α (Fin n) m0 inferInstance g ∧
          m ≤ MeasurableSpace.comap g inferInstance} where
  subspace m := LinearMap.range (condExpLpCLM (F := 𝕜) 𝕜 p m.1 μ).toLinearMap
  proj m :=
    let Q := condExpLpCLM (F := 𝕜) 𝕜 p m.1 μ
    (Q.toLinearMap.codRestrict (LinearMap.range Q.toLinearMap) fun f ↦ ⟨f, rfl⟩).mkContinuous
      1 fun f ↦ by
        rw [one_mul]
        exact (Q.le_opNorm f).trans
          (mul_le_of_le_one_left (norm_nonneg f) (norm_condExpLpCLM_le (F := 𝕜)))
  norm_proj_le _ := LinearMap.mkContinuous_norm_le _ zero_le_one _
  proj_apply_coe m y := by
    obtain ⟨f, hf⟩ := y.2
    apply Subtype.ext
    change condExpLpCLM (F := 𝕜) 𝕜 p m.1 μ (y : Lp 𝕜 p μ) = y
    rw [← hf]
    exact condExpLpCLM_condExpLpCLM f

/-- Every subspace in `ComplementedFamily.condExp` is finite-dimensional. -/
theorem condExp_finiteDimensional (𝕜 : Type u𝕜) [RCLike 𝕜] {α : Type*} [m0 : MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (m : {m : MeasurableSpace α //
      m ≤ m0 ∧ ∃ (n : ℕ) (g : α → Fin n),
        @Measurable α (Fin n) m0 inferInstance g ∧
        m ≤ MeasurableSpace.comap g inferInstance}) :
    FiniteDimensional 𝕜 ((condExp 𝕜 μ p).subspace m) := by
  have hm : (condExp 𝕜 μ p).subspace m =
      LinearMap.range (condExpLpCLM (F := 𝕜) 𝕜 p m.1 μ).toLinearMap := by
    unfold condExp; rfl
  rw [hm]
  obtain ⟨_, _, g, hg, hmle⟩ := m.2
  exact (Submodule.fg_iff_finiteDimensional _).mp
    (hasFiniteRange_condExpLpCLM (𝕜 := 𝕜) (F := 𝕜) (p := p) (m := m.1) (μ := μ) hg hmle)

end ComplementedFamily

end ComplementedFamilies

section OdotFunctors

variable {𝕜 : Type u𝕜} {L : Type uL} {Λ : Type uΛ}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)

/-- Canonical inclusion `L^ν ⊗[𝕜] E →ₗ[𝕜] L ⊗[𝕜] E` induced by `(fam.subspace ν).subtype`. -/
def tensorEmb (E : Type uE) [AddCommGroup E] [Module 𝕜 E] :
    fam.subspace ν ⊗[𝕜] E →ₗ[𝕜] L ⊗[𝕜] E :=
  LinearMap.rTensor E (fam.subspace ν).subtype

/-- Canonical projection `L ⊗[𝕜] E →ₗ[𝕜] L^ν ⊗[𝕜] E` induced by `fam.proj ν`. -/
def tensorProj (E : Type uE) [AddCommGroup E] [Module 𝕜 E] :
    L ⊗[𝕜] E →ₗ[𝕜] fam.subspace ν ⊗[𝕜] E :=
  LinearMap.rTensor E (fam.proj ν).toLinearMap

/-- Definitional equality for `tensorEmb`. -/
theorem tensorEmb_def (E : Type uE) [AddCommGroup E] [Module 𝕜 E] :
    tensorEmb fam ν E = LinearMap.rTensor E (fam.subspace ν).subtype := by
  unfold tensorEmb; rfl

/-- Definitional equality for `tensorProj`. -/
theorem tensorProj_def (E : Type uE) [AddCommGroup E] [Module 𝕜 E] :
    tensorProj fam ν E = LinearMap.rTensor E (fam.proj ν).toLinearMap := by
  unfold tensorProj; rfl

/-- Action of `tensorEmb` on elementary tensors. -/
@[simp, grind =]
theorem tensorEmb_tmul (E : Type uE) [AddCommGroup E] [Module 𝕜 E]
    (η : fam.subspace ν) (x : E) :
    tensorEmb fam ν E (η ⊗ₜ[𝕜] x) = (η : L) ⊗ₜ[𝕜] x := by
  rw [tensorEmb_def]; rfl

/-- Action of `tensorProj` on elementary tensors. -/
@[simp, grind =]
theorem tensorProj_tmul (E : Type uE) [AddCommGroup E] [Module 𝕜 E] (ξ : L) (x : E) :
    tensorProj fam ν E (ξ ⊗ₜ[𝕜] x) = fam.proj ν ξ ⊗ₜ[𝕜] x := by
  rw [tensorProj_def]; rfl

/-- `tensorProj` is a left inverse to `tensorEmb`. -/
@[simp]
theorem tensorProj_tensorEmb (E : Type uE) [AddCommGroup E] [Module 𝕜 E]
    (u : fam.subspace ν ⊗[𝕜] E) : tensorProj fam ν E (tensorEmb fam ν E u) = u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Injectivity of `tensorEmb fam ν E`. -/
theorem tensorEmb_injective (E : Type uE) [AddCommGroup E] [Module 𝕜 E] :
    Function.Injective (tensorEmb fam ν E) := fun _ _ huv ↦ by
  simpa using congrArg (tensorProj fam ν E) huv

/-- Composing `tensorEmb` with `tensorProj` acts as `rTensor E (fam.projEndo ν)`. -/
theorem tensorEmb_tensorProj (E : Type uE) [AddCommGroup E] [Module 𝕜 E] (u : L ⊗[𝕜] E) :
    tensorEmb fam ν E (tensorProj fam ν E u) =
      LinearMap.rTensor E (fam.projEndo ν).toLinearMap u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- `tensorEmb ∘ tensorProj` is contractive with respect to `S_E.tensorNorm`. -/
theorem tensorNorm_tensorEmb_tensorProj_le {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) (u : L ⊗[𝕜] E) :
    S_E.tensorNorm (tensorEmb fam ν E (tensorProj fam ν E u)) ≤ S_E.tensorNorm u := by
  rw [tensorEmb_tensorProj]
  exact (S_E.tensorNorm_rTensor_le _ u).trans
    ((mul_le_mul_of_nonneg_right (fam.norm_projEndo_le ν) (S_E.tensorNorm_nonneg u)).trans_eq
      (one_mul _))

/-- Naturality of `tensorEmb` with respect to `lTensorMap`. -/
@[simp]
theorem lTensorMap_tensorEmb {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] (φ : G →ₗ[𝕜] E) (u : fam.subspace ν ⊗[𝕜] G) :
    lTensorMap L φ (tensorEmb fam ν G u) =
      tensorEmb fam ν E (lTensorMap (fam.subspace ν) φ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Naturality of `tensorProj` with respect to `lTensorMap`. -/
@[simp]
theorem lTensorMap_tensorProj {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] (φ : G →ₗ[𝕜] E) (u : L ⊗[𝕜] G) :
    lTensorMap (fam.subspace ν) φ (tensorProj fam ν G u) =
      tensorProj fam ν E (lTensorMap L φ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Closed unit ball fiber `B^ν_E := B(L^ν ⊗ E)` in `L^ν ⊗[𝕜] E` with respect to the ambient
`L`-norm `S_E.tensorNorm`. -/
@[ext]
structure OdotFiber {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    Type (max uL uE) where
  /-- The underlying tensor in `L^ν ⊗[𝕜] E`. -/
  toTensor : fam.subspace ν ⊗[𝕜] E
  /-- Closed unit ball norm bound `‖toTensor‖_{L ⊗ E} ≤ 1`. -/
  norm_le : S_E.tensorNorm (tensorEmb fam ν E toTensor) ≤ 1

/-- Open unit ball fiber `B^{0ν}_E := B^0(L^ν ⊗ E)` in `L^ν ⊗[𝕜] E` with respect to the ambient
`L`-norm `S_E.tensorNorm`. -/
@[ext]
structure OdotOpenFiber {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    Type (max uL uE) where
  /-- The underlying tensor in `L^ν ⊗[𝕜] E`. -/
  toTensor : fam.subspace ν ⊗[𝕜] E
  /-- Open unit ball norm bound `‖toTensor‖_{L ⊗ E} < 1`. -/
  norm_lt : S_E.tensorNorm (tensorEmb fam ν E toTensor) < 1

/-- Zero element of `OdotFiber fam ν S_E`. -/
instance {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    Zero (OdotFiber fam ν S_E) :=
  ⟨⟨0, by simp⟩⟩

/-- Underlying tensor of `0 : OdotFiber fam ν S_E`. -/
@[simp]
theorem OdotFiber.toTensor_zero {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) : (0 : OdotFiber fam ν S_E).toTensor = 0 := by
  rfl

/-- Zero element of `OdotOpenFiber fam ν S_E`. -/
instance {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    Zero (OdotOpenFiber fam ν S_E) :=
  ⟨⟨0, by simp⟩⟩

/-- Underlying tensor of `0 : OdotOpenFiber fam ν S_E`. -/
@[simp]
theorem OdotOpenFiber.toTensor_zero {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) : (0 : OdotOpenFiber fam ν S_E).toTensor = 0 := by
  rfl

/-- Morphism assignment of `⊙_ν` across arbitrary universes. -/
def odotNuMap {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ) :
    OdotFiber fam ν S_G → OdotFiber fam ν S_E :=
  fun u ↦ ⟨lTensorMap (fam.subspace ν) φ u.toTensor, by
    rw [← lTensorMap_tensorEmb]
    exact (((isLContractive_def S_G S_E φ).mp hφ) (tensorEmb fam ν G u.toTensor)).trans u.norm_le⟩

/-- Underlying tensor of `odotNuMap fam ν φ hφ u`. -/
@[simp]
theorem odotNuMap_apply {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ) (u : OdotFiber fam ν S_G) :
    (odotNuMap fam ν φ hφ u).toTensor = lTensorMap (fam.subspace ν) φ u.toTensor := by
  unfold odotNuMap; rfl

/-- Morphism assignment of `⊙` across arbitrary universes. -/
def odotMap {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ) :
    (∀ ν : Λ, OdotFiber fam ν S_G) → (∀ ν : Λ, OdotFiber fam ν S_E) :=
  fun u ν ↦ odotNuMap fam ν φ hφ (u ν)

/-- Coordinatewise action `(⊙ φ u) ν = ⊙_ν φ (u ν)` of `odotMap`. -/
@[simp]
theorem odotMap_apply {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ)
    (u : ∀ ν : Λ, OdotFiber fam ν S_G) (ν : Λ) :
    odotMap fam φ hφ u ν = odotNuMap fam ν φ hφ (u ν) := by
  unfold odotMap; rfl

/-- Morphism assignment of `⊙^0` across arbitrary universes. -/
def odotOpenMap {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ) :
    (∀ ν : Λ, OdotOpenFiber fam ν S_G) → (∀ ν : Λ, OdotOpenFiber fam ν S_E) :=
  fun u ν ↦ ⟨lTensorMap (fam.subspace ν) φ (u ν).toTensor, by
    rw [← lTensorMap_tensorEmb]
    exact (((isLContractive_def S_G S_E φ).mp hφ)
      (tensorEmb fam ν G (u ν).toTensor)).trans_lt (u ν).norm_lt⟩

/-- Underlying tensor of `odotOpenMap fam φ hφ u ν`. -/
@[simp]
theorem odotOpenMap_apply {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ)
    (u : ∀ ν : Λ, OdotOpenFiber fam ν S_G) (ν : Λ) :
    (odotOpenMap fam φ hφ u ν).toTensor = lTensorMap (fam.subspace ν) φ (u ν).toTensor := by
  unfold odotOpenMap; rfl

/-- The coordinate functor `⊙_ν : LNor₁ → Set` sending `E` to `OdotFiber fam ν S_E`. -/
@[expose] def odotNuFunctor : LFunctor.{u𝕜, uL, uE, max uL uE} 𝕜 L where
  obj S_E := OdotFiber fam ν S_E
  map φ hφ := odotNuMap fam ν φ hφ
  map_id _ _ := OdotFiber.ext <| by simp
  map_comp _ _ _ := OdotFiber.ext <| by simp [lTensorMap_comp]

/-- The closed subspace unit-ball product functor `⊙ : LNor₁ → Set` associated to `fam`. -/
@[expose] def odotFunctor : LFunctor.{u𝕜, uL, uE, max uΛ uL uE} 𝕜 L where
  obj S_E := ∀ ν : Λ, OdotFiber fam ν S_E
  map φ hφ := odotMap fam φ hφ
  map_id _ _ := funext fun _ ↦ OdotFiber.ext <| by simp
  map_comp _ _ _ := funext fun _ ↦ OdotFiber.ext <| by simp [lTensorMap_comp]

/-- The open subspace unit-ball product functor `⊙^0 : LNor₁ → Set` associated to `fam`. -/
@[expose] def odotOpenFunctor : LFunctor.{u𝕜, uL, uE, max uΛ uL uE} 𝕜 L where
  obj S_E := ∀ ν : Λ, OdotOpenFiber fam ν S_E
  map φ hφ := odotOpenMap fam φ hφ
  map_id _ _ := funext fun _ ↦ OdotOpenFiber.ext <| by simp
  map_comp _ _ _ := funext fun _ ↦ OdotOpenFiber.ext <| by simp [lTensorMap_comp]

/-- Equivalence identifying `(odotNuFunctor fam ν).obj S_E` with `OdotFiber fam ν S_E`. -/
@[expose] def odotNuFunctorObjEquiv {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) :
    (odotNuFunctor.{u𝕜, uL, uE, uΛ} fam ν).obj S_E ≃ OdotFiber fam ν S_E :=
  Equiv.refl _

/-- Equivalence identifying `(odotFunctor fam).obj S_E` with `∀ ν, OdotFiber fam ν S_E`. -/
@[expose] def odotFunctorObjEquiv {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) :
    (odotFunctor.{u𝕜, uL, uE, uΛ} fam).obj S_E ≃ ∀ ν : Λ, OdotFiber fam ν S_E :=
  Equiv.refl _

/-- Equivalence identifying `(odotOpenFunctor fam).obj S_E` with
`∀ ν, OdotOpenFiber fam ν S_E`. -/
@[expose] def odotOpenFunctorObjEquiv {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) :
    (odotOpenFunctor.{u𝕜, uL, uE, uΛ} fam).obj S_E ≃ ∀ ν : Λ, OdotOpenFiber fam ν S_E :=
  Equiv.refl _

/-- Surjectivity of `(odotFunctor fam).map` agrees with surjectivity of `odotMap`. -/
@[simp]
theorem odotFunctor_map_surjective_iff {G E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ) :
    Function.Surjective ((odotFunctor fam).map φ hφ) ↔ Function.Surjective (odotMap fam φ hφ) :=
  Iff.rfl

/-- Surjectivity of `(odotOpenFunctor fam).map` agrees with surjectivity of `odotOpenMap`. -/
@[simp]
theorem odotOpenFunctor_map_surjective_iff {G E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (φ : G →ₗ[𝕜] E) (hφ : IsLContractive S_G S_E φ) :
    Function.Surjective ((odotOpenFunctor fam).map φ hφ) ↔
      Function.Surjective (odotOpenMap fam φ hφ) :=
  Iff.rfl

end OdotFunctors

end FunctorsAndAdmissibility

section AdmissibilityAndCriterion

universe u𝕜 uL uΛ uE uG

variable {𝕜 : Type u𝕜} {L : Type uL} {Λ : Type uΛ}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

private def singleOdotFiber (fam : ComplementedFamily 𝕜 L Λ) {ν : Λ}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (u : OdotFiber fam ν S_E) (μ : Λ) : OdotFiber fam μ S_E := by
  classical
  exact if h : μ = ν then h ▸ u else 0

private theorem singleOdotFiber_self (fam : ComplementedFamily 𝕜 L Λ) {ν : Λ}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (u : OdotFiber fam ν S_E) : singleOdotFiber fam u ν = u := by
  unfold singleOdotFiber
  simp

private def singleOdotOpenFiber (fam : ComplementedFamily 𝕜 L Λ) {ν : Λ}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (u : OdotOpenFiber fam ν S_E) (μ : Λ) : OdotOpenFiber fam μ S_E := by
  classical
  exact if h : μ = ν then h ▸ u else 0

private theorem singleOdotOpenFiber_self (fam : ComplementedFamily 𝕜 L Λ) {ν : Λ}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (u : OdotOpenFiber fam ν S_E) : singleOdotOpenFiber fam u ν = u := by
  unfold singleOdotOpenFiber
  simp

/-- Cross-universe surjectivity of `odotMap` for any `L`-strictly coisometric operator. -/
theorem odotMap_surjective_of_isLStrictlyCoisometric (fam : ComplementedFamily 𝕜 L Λ)
    {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    {τ : G →ₗ[𝕜] E} (hτ : IsLStrictlyCoisometric S_G S_E τ)
    (hτc : IsLContractive S_G S_E τ := ((isLStrictlyCoisometric_iff).mp hτ).1) :
    Function.Surjective (odotMap fam τ hτc) := by
  have hsurj := ((isLStrictlyCoisometric_iff).mp hτ).2
  intro z
  have hex : ∀ ν : Λ, ∃ u : OdotFiber fam ν S_G,
      lTensorMap (fam.subspace ν) τ u.toTensor = (z ν).toTensor := fun ν ↦ by
    obtain ⟨v, hv_norm, hv_eq⟩ := hsurj (tensorEmb fam ν E (z ν).toTensor) (z ν).norm_le
    exact ⟨⟨tensorProj fam ν G v,
      (tensorNorm_tensorEmb_tensorProj_le fam ν S_G v).trans hv_norm⟩,
      by rw [lTensorMap_tensorProj, hv_eq, tensorProj_tensorEmb]⟩
  choose u hu using hex
  exact ⟨u, funext fun ν ↦ OdotFiber.ext (hu ν)⟩

/-- Every `L`-strictly coisometric operator is `⊙`-admissible. -/
theorem IsLStrictlyCoisometric.odot_isAdmissible (fam : ComplementedFamily 𝕜 L Λ)
    {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} {τ : G →ₗ[𝕜] E}
    (hτ : IsLStrictlyCoisometric S_G S_E τ) : (odotFunctor fam).IsAdmissible S_G S_E τ := by
  rw [LFunctor.isAdmissible_iff]
  have hτc := ((isLStrictlyCoisometric_iff).mp hτ).1
  exact ⟨hτc, odotMap_surjective_of_isLStrictlyCoisometric fam hτ hτc⟩

/-- Cross-universe surjectivity of `odotOpenMap` for any `L`-coisometric operator. -/
theorem odotOpenMap_surjective_of_isLCoisometric (fam : ComplementedFamily 𝕜 L Λ)
    {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    {τ : G →ₗ[𝕜] E} (hτ : IsLCoisometric S_G S_E τ)
    (hτc : IsLContractive S_G S_E τ := ((isLCoisometric_iff).mp hτ).1) :
    Function.Surjective (odotOpenMap fam τ hτc) := by
  have hsurj := ((isLCoisometric_iff).mp hτ).2
  intro z
  have hex : ∀ ν : Λ, ∃ u : OdotOpenFiber fam ν S_G,
      lTensorMap (fam.subspace ν) τ u.toTensor = (z ν).toTensor := fun ν ↦ by
    obtain ⟨v, hv_norm, hv_eq⟩ := hsurj (tensorEmb fam ν E (z ν).toTensor) (z ν).norm_lt
    exact ⟨⟨tensorProj fam ν G v,
      (tensorNorm_tensorEmb_tensorProj_le fam ν S_G v).trans_lt hv_norm⟩,
      by rw [lTensorMap_tensorProj, hv_eq, tensorProj_tensorEmb]⟩
  choose u hu using hex
  exact ⟨u, funext fun ν ↦ OdotOpenFiber.ext (hu ν)⟩

/-- Every `L`-coisometric operator is `⊙^0`-admissible. -/
theorem IsLCoisometric.odotOpen_isAdmissible (fam : ComplementedFamily 𝕜 L Λ)
    {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} {τ : G →ₗ[𝕜] E}
    (hτ : IsLCoisometric S_G S_E τ) : (odotOpenFunctor fam).IsAdmissible S_G S_E τ := by
  rw [LFunctor.isAdmissible_iff]
  have hτc := ((isLCoisometric_iff).mp hτ).1
  exact ⟨hτc, odotOpenMap_surjective_of_isLCoisometric fam hτ hτc⟩

/-- `L` is properly presented relative to `fam` if every finite tuple of vectors in `L` lies inside
a common subspace `L^ν`. -/
def ComplementedFamily.IsProperlyPresented (fam : ComplementedFamily 𝕜 L Λ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → L), ∃ ν : Λ, ∀ k : Fin n, f k ∈ fam.subspace ν

/-- Definitional equality for `ComplementedFamily.IsProperlyPresented`. -/
theorem ComplementedFamily.isProperlyPresented_def (fam : ComplementedFamily 𝕜 L Λ) :
    fam.IsProperlyPresented =
      (∀ (n : ℕ) (f : Fin n → L), ∃ ν : Λ, ∀ k : Fin n, f k ∈ fam.subspace ν) := by
  unfold IsProperlyPresented; rfl

/-- Characterization of `ComplementedFamily.IsProperlyPresented` via finite tuples. -/
@[simp]
theorem ComplementedFamily.isProperlyPresented_iff (fam : ComplementedFamily 𝕜 L Λ) :
    fam.IsProperlyPresented ↔
      ∀ (n : ℕ) (f : Fin n → L), ∃ ν : Λ, ∀ k : Fin n, f k ∈ fam.subspace ν := by
  rw [isProperlyPresented_def]

/-- Equivalent `Finset` formulation of `ComplementedFamily.IsProperlyPresented`. -/
theorem ComplementedFamily.isProperlyPresented_iff_finset (fam : ComplementedFamily 𝕜 L Λ) :
    fam.IsProperlyPresented ↔ ∀ s : Finset L, ∃ ν : Λ, ∀ ξ ∈ s, ξ ∈ fam.subspace ν := by
  rw [isProperlyPresented_def]
  refine ⟨fun h s ↦ ?_, fun h n f ↦ ?_⟩
  · let e := s.equivFin
    obtain ⟨ν, hν⟩ := h s.card (fun k ↦ (e.symm k : L))
    exact ⟨ν, fun ξ hξ ↦ by simpa using hν (e ⟨ξ, hξ⟩)⟩
  · classical
    obtain ⟨ν, hν⟩ := h (Finset.image f Finset.univ)
    exact ⟨ν, fun k ↦ hν (f k) (Finset.mem_image_of_mem f (Finset.mem_univ k))⟩

/-- Every properly presented family has a nonempty index type `Λ`. -/
theorem ComplementedFamily.IsProperlyPresented.nonempty {fam : ComplementedFamily 𝕜 L Λ}
    (h : fam.IsProperlyPresented) : Nonempty Λ := by
  rw [isProperlyPresented_def] at h
  obtain ⟨ν, _⟩ := h 0 Fin.elim0
  exact ⟨ν⟩

private theorem exists_tensorEmb_eq_of_properlyPresented {fam : ComplementedFamily 𝕜 L Λ}
    (hp : fam.IsProperlyPresented) {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (u : L ⊗[𝕜] E) : ∃ (ν : Λ) (u₀ : fam.subspace ν ⊗[𝕜] E), tensorEmb fam ν E u₀ = u := by
  obtain ⟨n, ξ, x, rfl⟩ := exists_fin_sum_tmul u
  rw [ComplementedFamily.isProperlyPresented_def] at hp
  obtain ⟨ν, hν⟩ := hp n ξ
  exact ⟨ν, ∑ k : Fin n, (⟨ξ k, hν k⟩ : fam.subspace ν) ⊗ₜ[𝕜] x k, by simp [map_sum]⟩

/-- When `fam` is properly presented, `φ : G →ₗ[𝕜] E` is `L`-contractive if and only if it maps
every `⊙`-fiber `OdotFiber fam ν S_G` into the closed unit ball of `L ⊗[𝕜] E`. -/
theorem odot_contractive_iff {fam : ComplementedFamily 𝕜 L Λ} (hp : fam.IsProperlyPresented)
    {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    IsLContractive S_G S_E φ ↔
      ∀ (u : ∀ ν : Λ, OdotFiber fam ν S_G) (ν : Λ),
        S_E.tensorNorm (tensorEmb fam ν E (lTensorMap (fam.subspace ν) φ (u ν).toTensor)) ≤ 1 := by
  constructor
  · intro hφ u ν
    rw [← lTensorMap_tensorEmb]
    exact (((isLContractive_def S_G S_E φ).mp hφ) (tensorEmb fam ν G (u ν).toTensor)).trans
      (u ν).norm_le
  · intro hwell
    rw [isLContractive_def]
    intro w
    by_cases hw0 : w = 0
    · subst hw0; simp
    · obtain ⟨ν, w₀, hw₀⟩ := exists_tensorEmb_eq_of_properlyPresented hp w
      have hpos : 0 < S_G.tensorNorm w := S_G.tensorNorm_pos hw0
      let c : 𝕜 := (((S_G.tensorNorm w)⁻¹ : ℝ) : 𝕜)
      have hcnorm : ‖c‖ = (S_G.tensorNorm w)⁻¹ := by
        rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos)]
      have hcw : S_G.tensorNorm (tensorEmb fam ν G (c • w₀)) ≤ 1 := by
        rw [map_smul, hw₀, S_G.tensorNorm_smul, hcnorm, inv_mul_cancel₀ hpos.ne']
      have hle := hwell (singleOdotFiber fam ⟨c • w₀, hcw⟩) ν
      rw [singleOdotFiber_self, LinearMap.map_smul, map_smul, ← lTensorMap_tensorEmb,
        hw₀, S_E.tensorNorm_smul, hcnorm] at hle
      exact (inv_mul_le_one₀ hpos).mp hle

/-- Reformulation of `odot_contractive_iff` in terms of `IsLBounded` and `lbNorm ≤ 1`. -/
theorem odot_lbNorm_le_one_iff {fam : ComplementedFamily 𝕜 L Λ} (hp : fam.IsProperlyPresented)
    {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    (IsLBounded S_G S_E φ ∧ lbNorm S_G S_E φ ≤ 1) ↔
      ∀ (u : ∀ ν : Λ, OdotFiber fam ν S_G) (ν : Λ),
        S_E.tensorNorm (tensorEmb fam ν E (lTensorMap (fam.subspace ν) φ (u ν).toTensor)) ≤ 1 := by
  rw [← isLContractive_iff]
  exact odot_contractive_iff hp S_G S_E φ

/-- When `fam` is properly presented, `φ : G →ₗ[𝕜] E` is `L`-contractive if and only if it maps
every `⊙^0`-fiber `OdotOpenFiber fam ν S_G` into the open unit ball of `L ⊗[𝕜] E`. -/
theorem odotOpen_contractive_iff {fam : ComplementedFamily 𝕜 L Λ}
    (hp : fam.IsProperlyPresented) {G : Type uG} {E : Type uE}
    [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    IsLContractive S_G S_E φ ↔
      ∀ (u : ∀ ν : Λ, OdotOpenFiber fam ν S_G) (ν : Λ),
        S_E.tensorNorm (tensorEmb fam ν E (lTensorMap (fam.subspace ν) φ (u ν).toTensor)) < 1 := by
  constructor
  · intro hφ u ν
    rw [← lTensorMap_tensorEmb]
    exact (((isLContractive_def S_G S_E φ).mp hφ) (tensorEmb fam ν G (u ν).toTensor)).trans_lt
      (u ν).norm_lt
  · intro hwell
    rw [isLContractive_def]
    intro w
    by_cases hw0 : w = 0
    · subst hw0; simp
    · obtain ⟨ν, w₀, hw₀⟩ := exists_tensorEmb_eq_of_properlyPresented hp w
      have hpos : 0 < S_G.tensorNorm w := S_G.tensorNorm_pos hw0
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hden : 0 < S_G.tensorNorm w + ε := add_pos hpos hε
      let c : 𝕜 := (((S_G.tensorNorm w + ε)⁻¹ : ℝ) : 𝕜)
      have hcnorm : ‖c‖ = (S_G.tensorNorm w + ε)⁻¹ := by
        rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hden)]
      have hcw : S_G.tensorNorm (tensorEmb fam ν G (c • w₀)) < 1 := by
        rw [map_smul, hw₀, S_G.tensorNorm_smul, hcnorm, inv_mul_lt_iff₀ hden, mul_one]
        linarith
      have hlt := hwell (singleOdotOpenFiber fam ⟨c • w₀, hcw⟩) ν
      rw [singleOdotOpenFiber_self, LinearMap.map_smul, map_smul, ← lTensorMap_tensorEmb,
        hw₀, S_E.tensorNorm_smul, hcnorm, inv_mul_lt_iff₀ hden, mul_one] at hlt
      exact hlt

/-- When `fam` is properly presented, `φ` is `⊙`-admissible if and only if it is `L`-strictly
coisometric. -/
theorem odot_isAdmissible_iff {fam : ComplementedFamily 𝕜 L Λ} (hp : fam.IsProperlyPresented)
    {G E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    (odotFunctor fam).IsAdmissible S_G S_E φ ↔ IsLStrictlyCoisometric S_G S_E φ := by
  refine ⟨fun hadm ↦ ?_, fun h ↦ h.odot_isAdmissible fam⟩
  rw [LFunctor.isAdmissible_iff] at hadm
  obtain ⟨hφc, hsurj⟩ := hadm
  rw [isLStrictlyCoisometric_iff]
  refine ⟨hφc, fun v hv ↦ ?_⟩
  obtain ⟨ν, v₀, hv₀⟩ := exists_tensorEmb_eq_of_properlyPresented hp v
  have hv₀_le : S_E.tensorNorm (tensorEmb fam ν E v₀) ≤ 1 := by rwa [hv₀]
  obtain ⟨u, hu⟩ := hsurj (singleOdotFiber fam ⟨v₀, hv₀_le⟩)
  let u' : ∀ μ : Λ, OdotFiber fam μ S_G := u
  have hu' : odotMap fam φ hφc u' = singleOdotFiber fam ⟨v₀, hv₀_le⟩ := hu
  have huν := congrArg (fun g : ∀ μ : Λ, OdotFiber fam μ S_E ↦ (g ν).toTensor) hu'
  rw [odotMap_apply, odotNuMap_apply, singleOdotFiber_self] at huν
  refine ⟨tensorEmb fam ν G (u' ν).toTensor, (u' ν).norm_le, ?_⟩
  rw [lTensorMap_tensorEmb, huν, hv₀]

/-- When `fam` is properly presented, `φ` is `⊙^0`-admissible if and only if it is
`L`-coisometric. -/
theorem odotOpen_isAdmissible_iff {fam : ComplementedFamily 𝕜 L Λ}
    (hp : fam.IsProperlyPresented) {G E : Type uE}
    [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (φ : G →ₗ[𝕜] E) :
    (odotOpenFunctor fam).IsAdmissible S_G S_E φ ↔ IsLCoisometric S_G S_E φ := by
  refine ⟨fun hadm ↦ ?_, fun h ↦ h.odotOpen_isAdmissible fam⟩
  rw [LFunctor.isAdmissible_iff] at hadm
  obtain ⟨hφc, hsurj⟩ := hadm
  rw [isLCoisometric_iff]
  refine ⟨hφc, fun v hv ↦ ?_⟩
  obtain ⟨ν, v₀, hv₀⟩ := exists_tensorEmb_eq_of_properlyPresented hp v
  have hv₀_lt : S_E.tensorNorm (tensorEmb fam ν E v₀) < 1 := by rwa [hv₀]
  obtain ⟨u, hu⟩ := hsurj (singleOdotOpenFiber fam ⟨v₀, hv₀_lt⟩)
  let u' : ∀ μ : Λ, OdotOpenFiber fam μ S_G := u
  have hu' : odotOpenMap fam φ hφc u' = singleOdotOpenFiber fam ⟨v₀, hv₀_lt⟩ := hu
  have huν := congrArg (fun g : ∀ μ : Λ, OdotOpenFiber fam μ S_E ↦ (g ν).toTensor) hu'
  rw [odotOpenMap_apply, singleOdotOpenFiber_self] at huν
  refine ⟨tensorEmb fam ν G (u' ν).toTensor, (u' ν).norm_lt, ?_⟩
  rw [lTensorMap_tensorEmb, huν, hv₀]

end AdmissibilityAndCriterion

end Papers.arxiv_2109_01786

end

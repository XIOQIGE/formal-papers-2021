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

public import Mathlib.Analysis.Normed.Module.Dual
public import Papers.arxiv_2109_01786.Functors
public import Papers.arxiv_2109_01786.L1SumAndMin

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Algebra.Module.Shrink
import TauCeti.Analysis.Normed.Module.TensorProduct.Approximable

/-!
# Free `L`-Spaces, Finite-Dimensional Necessity, and Singleton-Base `⊙_ν`-Duality

This module formalizes free `L`-spaces with respect to a functor `□ : LNor_1 → Set`, uniqueness
and canonical admissible quotients, the necessity of finite-dimensionality of each subspace `L^ν`
for the existence of a `⊙`-free `L`-space over a nonempty base, and the finite-dimensional tensor
duality identifying `L^ν ⊗ E` isometrically with `Lb(MIN((L^ν)^*), E)` from Section 2 of Helemskii
and Oikhberg (*Free and projective generalized multinormed spaces*, arXiv:2109.01786v1) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2109_01786.FreeLSpace`, `Papers.arxiv_2109_01786.IsFreeLSpace`:
  universal bijection and naturality structure for a `□`-free `L`-space over a base `M`, together
  with the existence predicate `IsFreeLSpace`.
- `Papers.arxiv_2109_01786.FreeLSpace.unique_lIsometricEquiv`,
  `Papers.arxiv_2109_01786.IsFreeLSpace.unique_lIsometricEquiv`: uniqueness of `□`-free
  `L`-spaces up to `L`-isometric linear equivalence.
- `Papers.arxiv_2109_01786.FreeLSpace.quotient_onto_base`,
  `Papers.arxiv_2109_01786.IsFreeLSpace.exists_isAdmissible`: `□`-admissibility of the canonical
  evaluation operator `π = I_E(id_{□ E}) : F(□ E) → E`.
- `Papers.arxiv_2109_01786.pullbackLSpace`: pullback of an `L`-space structure along a linear
  equivalence.
- `Papers.arxiv_2109_01786.finiteDimensional_of_odotFree`: if a `⊙`-free `L`-space over a
  nonempty base `M` exists, then every subspace `L^ν` in `fam` is finite-dimensional.
- `Papers.arxiv_2109_01786.wNuSub`, `Papers.arxiv_2109_01786.wNu`,
  `Papers.arxiv_2109_01786.iNuAux`, `Papers.arxiv_2109_01786.iNu`,
  `Papers.arxiv_2109_01786.iNu_isLBounded`, `Papers.arxiv_2109_01786.lbNorm_iNu_eq`:
  canonical identity tensor `w^ν` and evaluation operator `I^ν_E` with exact `lbNorm` formula.
- `Papers.arxiv_2109_01786.iNuEquiv`, `Papers.arxiv_2109_01786.odotNuFreeEquiv`,
  `Papers.arxiv_2109_01786.odotNuFree`, `Papers.arxiv_2109_01786.odotNu_isFreeLSpace`:
  isometric isomorphism `L^ν ⊗ E ≃ Lb(MIN((L^ν)^*), E)` and `⊙_ν`-freeness of `MIN((L^ν)^*)` over
  a singleton base.

## Source correspondence

- `\label{d:free space}`, `\label{eq:natural property}`, & uniqueness: `FreeLSpace`,
  `IsFreeLSpace`, `FreeLSpace.unique_lIsometricEquiv`, `IsFreeLSpace.unique_lIsometricEquiv`.
- `\label{p:quotient onto base}`: `FreeLSpace.quotient_onto_base`,
  `IsFreeLSpace.exists_isAdmissible`.
- `\label{p:must be fin dim}`: `finiteDimensional_of_odotFree`.
- `\label{eq:define w}` & `\label{p:norm est}`: `wNuSub`, `wNu`, `tensorNorm_wNu_le_one`,
  `tensorNorm_wNu_eq_one`, `iNuAux`, `iNu`, `iNu_isLBounded`, `lbNorm_iNu_eq`.
- `\label{p:isometric isomorphism}`: `iNuEquiv`, `isLBounded_of_strongDual`, `lbNorm_iNuEquiv`,
  `lbNorm_iNuEquiv_symm`.
- `\label{p:singleton base}`: `odotNuFreeEquiv`, `odotNuFree`, `odotNu_isFreeLSpace`.

## Formalization Notes

- `\label{p:must be fin dim}` (`arXiv:2109.01786v1`) requires `[Nonempty M]`: when `M` is empty,
  the zero `L`-space on `PUnit` is `⊙`-free over `M` for every complemented family `(L^ν)`
  regardless of dimension.
-/

public section

noncomputable section

open scoped BigOperators TensorProduct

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

section FreeLSpaceSection

universe u𝕜 uL uE uG uS uM uΛ uF

variable {𝕜 : Type u𝕜} {L : Type uL} [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

private def singleOdotFiber {Λ : Type uΛ} (fam : ComplementedFamily 𝕜 L Λ) {ν : Λ}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (u : OdotFiber fam ν S_E) (μ : Λ) : OdotFiber fam μ S_E := by
  classical
  exact if h : μ = ν then h ▸ u else 0

private theorem singleOdotFiber_self {Λ : Type uΛ} (fam : ComplementedFamily 𝕜 L Λ) {ν : Λ}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (u : OdotFiber fam ν S_E) : singleOdotFiber fam u ν = u := by
  unfold singleOdotFiber
  simp

/-- Universal bijection and naturality structure exhibiting `S_F` as a `□`-free `L`-space with
base `M`. -/
structure FreeLSpace (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] (S_F : LSpace 𝕜 L F) (M : Type uM) where
  /-- Universal bijection `I_E : (M → □ E) ≃ {φ : F →ₗ[𝕜] E // IsLContractive S_F S_E φ}`. -/
  equiv : ∀ {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E),
    (M → sq.obj S_E) ≃ {φ : F →ₗ[𝕜] E // IsLContractive S_F S_E φ}
  /-- Naturality relation `I_E (□ ψ ∘ f) = ψ ∘ I_G f` for every `L`-contractive `ψ : G →ₗ[𝕜] E`. -/
  naturality : ∀ {G E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (ψ : G →ₗ[𝕜] E) (hψ : IsLContractive S_G S_E ψ) (f : M → sq.obj S_G),
    (equiv S_E (sq.map ψ hψ ∘ f)).1 = ψ.comp (equiv S_G f).1

/-- Proposition asserting that `S_F` is a `□`-free `L`-space with base `M`. -/
def IsFreeLSpace (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] (S_F : LSpace 𝕜 L F) (M : Type uM) : Prop :=
  Nonempty (FreeLSpace sq S_F M)

/-- Definitional equality for `IsFreeLSpace`. -/
theorem isFreeLSpace_def (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] (S_F : LSpace 𝕜 L F) (M : Type uM) :
    IsFreeLSpace sq S_F M = Nonempty (FreeLSpace sq S_F M) := by
  unfold IsFreeLSpace; rfl

/-- Characterization of `IsFreeLSpace` as nonemptiness of `FreeLSpace`. -/
@[simp]
theorem isFreeLSpace_iff (sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L)
    {F : Type uE} [AddCommGroup F] [Module 𝕜 F] (S_F : LSpace 𝕜 L F) (M : Type uM) :
    IsFreeLSpace sq S_F M ↔ Nonempty (FreeLSpace sq S_F M) := by
  rw [isFreeLSpace_def]

/-- Uniqueness of `□`-free `L`-spaces over the same base `M` up to `L`-isometric linear
equivalence. -/
theorem FreeLSpace.unique_lIsometricEquiv {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {F₁ F₂ : Type uE} [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup F₂] [Module 𝕜 F₂]
    {S₁ : LSpace 𝕜 L F₁} {S₂ : LSpace 𝕜 L F₂} {M : Type uM}
    (d₁ : FreeLSpace sq S₁ M) (d₂ : FreeLSpace sq S₂ M) :
    ∃ e : F₁ ≃ₗ[𝕜] F₂, IsLIsometric S₁ S₂ e.toLinearMap := by
  let f₁ := (d₁.equiv S₁).symm ⟨LinearMap.id, isLContractive_id S₁⟩
  let f₂ := (d₂.equiv S₂).symm ⟨LinearMap.id, isLContractive_id S₂⟩
  let α := d₁.equiv S₂ f₂
  let β := d₂.equiv S₁ f₁
  have hf₁ : (d₁.equiv S₁ f₁).1 = LinearMap.id :=
    congrArg Subtype.val ((d₁.equiv S₁).apply_symm_apply ⟨LinearMap.id, isLContractive_id S₁⟩)
  have hf₂ : (d₂.equiv S₂ f₂).1 = LinearMap.id :=
    congrArg Subtype.val ((d₂.equiv S₂).apply_symm_apply ⟨LinearMap.id, isLContractive_id S₂⟩)
  have h1 : sq.map β.1 β.2 ∘ f₂ = f₁ := (d₂.equiv S₁).injective <| Subtype.ext <| by
    rw [d₂.naturality β.1 β.2 f₂, hf₂, LinearMap.comp_id]
  have h2 : sq.map α.1 α.2 ∘ f₁ = f₂ := (d₁.equiv S₂).injective <| Subtype.ext <| by
    rw [d₁.naturality α.1 α.2 f₁, hf₁, LinearMap.comp_id]
  have hβα : β.1.comp α.1 = LinearMap.id := by
    have h := d₁.naturality β.1 β.2 f₂
    rw [h1] at h
    exact h.symm.trans hf₁
  have hαβ : α.1.comp β.1 = LinearMap.id := by
    have h := d₂.naturality α.1 α.2 f₁
    rw [h2] at h
    exact h.symm.trans hf₂
  let e : F₁ ≃ₗ[𝕜] F₂ :=
    { toFun := α.1
      invFun := β.1
      left_inv := LinearMap.congr_fun hβα
      right_inv := LinearMap.congr_fun hαβ
      map_add' := α.1.map_add
      map_smul' := α.1.map_smul }
  refine ⟨e, (isLIsometric_def S₁ S₂ e.toLinearMap).mpr fun u ↦ le_antisymm ?_ ?_⟩
  · exact (isLContractive_def S₁ S₂ α.1).mp α.2 u
  · have hc : u = lTensorMap L β.1 (lTensorMap L α.1 u) := by
      rw [← LinearMap.comp_apply, ← lTensorMap_comp, hβα, lTensorMap_id, LinearMap.id_apply]
    conv_lhs => rw [hc]
    exact (isLContractive_def S₂ S₁ β.1).mp β.2 (lTensorMap L α.1 u)

/-- Uniqueness of `□`-free `L`-spaces up to `L`-isometric equivalence (`IsFreeLSpace` form). -/
theorem IsFreeLSpace.unique_lIsometricEquiv {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {F₁ F₂ : Type uE} [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup F₂] [Module 𝕜 F₂]
    {S₁ : LSpace 𝕜 L F₁} {S₂ : LSpace 𝕜 L F₂} {M : Type uM}
    (h₁ : IsFreeLSpace sq S₁ M) (h₂ : IsFreeLSpace sq S₂ M) :
    ∃ e : F₁ ≃ₗ[𝕜] F₂, IsLIsometric S₁ S₂ e.toLinearMap := by
  rw [isFreeLSpace_def] at h₁ h₂
  exact h₁.some.unique_lIsometricEquiv h₂.some

/-- For a `□`-free `L`-space `F(□ E)` with base `□ E`, the canonical operator
`π := I_E(id_{□ E}) : F(□ E) →ₗ[𝕜] E` is `□`-admissible. -/
theorem FreeLSpace.quotient_onto_base {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {F E : Type uE} [AddCommGroup F] [Module 𝕜 F] [AddCommGroup E] [Module 𝕜 E]
    {S_F : LSpace 𝕜 L F} {S_E : LSpace 𝕜 L E} (d : FreeLSpace sq S_F (sq.obj S_E)) :
    sq.IsAdmissible S_F S_E (d.equiv S_E id).1 := by
  let π := d.equiv S_E id
  let ψ : sq.obj S_E → sq.obj S_F := (d.equiv S_F).symm ⟨LinearMap.id, isLContractive_id S_F⟩
  have hcomp : sq.map π.1 π.2 ∘ ψ = id := (d.equiv S_E).injective <| Subtype.ext <| by
    have hψ : (d.equiv S_F ψ).1 = LinearMap.id :=
      congrArg Subtype.val ((d.equiv S_F).apply_symm_apply ⟨LinearMap.id, isLContractive_id S_F⟩)
    rw [d.naturality π.1 π.2 ψ, hψ, LinearMap.comp_id]
  rw [LFunctor.isAdmissible_iff]
  exact ⟨π.2, Function.HasRightInverse.surjective ⟨ψ, congrFun hcomp⟩⟩

/-- Every `□`-free `L`-space with base `□ E` admits a `□`-admissible operator onto `E`. -/
theorem IsFreeLSpace.exists_isAdmissible {sq : LFunctor.{u𝕜, uL, uE, uS} 𝕜 L}
    {F E : Type uE} [AddCommGroup F] [Module 𝕜 F] [AddCommGroup E] [Module 𝕜 E]
    {S_F : LSpace 𝕜 L F} {S_E : LSpace 𝕜 L E} (h : IsFreeLSpace sq S_F (sq.obj S_E)) :
    ∃ π : F →ₗ[𝕜] E, sq.IsAdmissible S_F S_E π := by
  rw [isFreeLSpace_def] at h
  exact ⟨(h.some.equiv S_E id).1, h.some.quotient_onto_base⟩

/-- Pullback of an `L`-space structure along a linear equivalence `e : G ≃ₗ[𝕜] E`. -/
def pullbackLSpace {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) (e : G ≃ₗ[𝕜] E) : LSpace 𝕜 L G where
  tensorNorm := S_E.tensorNorm.comp (lTensorMap L e.toLinearMap)
  eq_zero_of_tensorNorm_eq_zero {u} hu := by
    have hid := congrArg (lTensorMap L e.symm.toLinearMap) (S_E.eq_zero_of_tensorNorm_eq_zero hu)
    rw [← LinearMap.comp_apply, ← lTensorMap_comp] at hid
    have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
    simpa [he] using hid
  tensorNorm_rTensor_le a u := by
    change S_E.tensorNorm (lTensorMap L e.toLinearMap (LinearMap.rTensor G a.toLinearMap u)) ≤
      ‖a‖ * S_E.tensorNorm (lTensorMap L e.toLinearMap u)
    rw [lTensorMap_rTensor]
    exact S_E.tensorNorm_rTensor_le a _

/-- Tensor norm formula for `pullbackLSpace S_E e`. -/
@[simp]
theorem pullbackLSpace_tensorNorm {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G]
    [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) (e : G ≃ₗ[𝕜] E) (u : L ⊗[𝕜] G) :
    (pullbackLSpace S_E e).tensorNorm u = S_E.tensorNorm (lTensorMap L e.toLinearMap u) := by
  unfold pullbackLSpace; rfl

/-- Induced norm formula for `pullbackLSpace S_E e`. -/
@[simp]
theorem pullbackLSpace_norm [Nontrivial L] {G : Type uG} {E : Type uE}
    [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) (e : G ≃ₗ[𝕜] E) (x : G) :
    (pullbackLSpace S_E e).norm x = S_E.norm (e x) := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : L, ‖ξ‖ = 1 := by
    obtain ⟨a, ha⟩ := exists_ne (0 : L)
    refine ⟨(‖a‖⁻¹ : 𝕜) • a, ?_⟩
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr ha),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  rw [(pullbackLSpace S_E e).norm_eq_tensorNorm hξ x, pullbackLSpace_tensorNorm, lTensorMap_tmul]
  change S_E.tensorNorm (ξ ⊗ₜ[𝕜] e x) = S_E.norm (e x)
  rw [← S_E.norm_eq_tensorNorm hξ (e x)]

/-- If a `⊙`-free `L`-space with nonempty base `M` exists, then every subspace `L^ν` in `fam` is
finite-dimensional. -/
theorem finiteDimensional_of_odotFree {Λ : Type uΛ} (fam : ComplementedFamily 𝕜 L Λ)
    {F : Type uF} [AddCommGroup F] [Module 𝕜 F] (S_F : LSpace 𝕜 L F)
    {M : Type uM} [Nonempty M] (hfree : IsFreeLSpace (odotFunctor fam) S_F M) :
    ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν) := by
  rw [isFreeLSpace_def] at hfree
  obtain ⟨d⟩ := hfree
  intro ν
  by_cases hnt : Nontrivial (fam.subspace ν)
  · have : Nontrivial L := by
      obtain ⟨η, hη⟩ := exists_ne (0 : fam.subspace ν)
      exact ⟨⟨(η : L), 0, fun h0 ↦ hη (Subtype.ext h0)⟩⟩
    have : Nontrivial F := by
      have hinj : Function.Injective (fun c : 𝕜 ↦ (RCLike.re c, RCLike.im c)) :=
        fun _ _ h ↦ RCLike.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      have : Small.{0} 𝕜 := small_of_injective hinj
      have : Small.{uF} 𝕜 := small_lift.{u𝕜, uF, 0} 𝕜
      let e₀ : Shrink.{uF} 𝕜 ≃ₗ[𝕜] 𝕜 := Shrink.linearEquiv 𝕜 𝕜
      let S_E0 := pullbackLSpace (minLSpace 𝕜 L 𝕜) e₀
      obtain ⟨η₀, hη₀⟩ := exists_ne (0 : fam.subspace ν)
      have hη_pos : 0 < ‖(η₀ : L)‖ := norm_pos_iff.mpr fun h0 ↦ hη₀ (Subtype.ext h0)
      let η₁ : fam.subspace ν := (((‖(η₀ : L)‖⁻¹ : ℝ) : 𝕜)) • η₀
      have hη₁ : ‖(η₁ : L)‖ = 1 := by
        change ‖((((‖(η₀ : L)‖⁻¹ : ℝ) : 𝕜)) • (η₀ : L))‖ = 1
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hη_pos),
          inv_mul_cancel₀ hη_pos.ne']
      let f₀ : OdotFiber fam ν S_E0 := ⟨η₁ ⊗ₜ[𝕜] e₀.symm (1 : 𝕜), by simp [S_E0, hη₁]⟩
      let h : M → (odotFunctor fam).obj S_E0 := fun _ ↦ singleOdotFiber fam f₀
      let z : M → (odotFunctor fam).obj S_E0 := fun _ _ ↦ 0
      by_contra hFnot
      rw [not_nontrivial_iff_subsingleton] at hFnot
      have heq_map : d.equiv S_E0 h = d.equiv S_E0 z := Subtype.ext <| by
        ext x
        have hx0 : x = 0 := Subsingleton.elim x 0
        subst hx0
        simp
      have hcontr := congrArg (fun g : M → (odotFunctor fam).obj S_E0 ↦
        S_E0.tensorNorm (tensorEmb fam ν (Shrink.{uF} 𝕜) (g (Classical.arbitrary M) ν).toTensor))
        ((d.equiv S_E0).injective heq_map)
      dsimp [h, z] at hcontr
      rw [singleOdotFiber_self] at hcontr
      simp [f₀, S_E0, hη₁] at hcontr
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : F)
    have hx₀_pos : 0 < S_F.norm x₀ :=
      lt_of_le_of_ne (S_F.norm_nonneg x₀) (Ne.symm (mt S_F.norm_eq_zero_iff.mp hx₀))
    let f : M → (odotFunctor fam).obj S_F :=
      (d.equiv S_F).symm ⟨LinearMap.id, isLContractive_id S_F⟩
    let t₀ : M := Classical.arbitrary M
    obtain ⟨n, ξ, x, hu₀⟩ := exists_fin_sum_tmul (f t₀ ν).toTensor
    have hspan : ∀ η : fam.subspace ν, η ∈ Submodule.span 𝕜 (Set.range ξ) := by
      intro η
      by_cases hη : η = 0
      · subst hη; exact Submodule.zero_mem _
      · have hη_pos : 0 < ‖(η : L)‖ := norm_pos_iff.mpr fun h0 ↦ hη (Subtype.ext h0)
        let r : ℝ := (‖(η : L)‖ * S_F.norm x₀)⁻¹
        have hr_pos : 0 < r := inv_pos.mpr (mul_pos hη_pos hx₀_pos)
        let x' : F := (r : 𝕜) • x₀
        have hx'_ne : x' ≠ 0 := smul_ne_zero (by exact_mod_cast hr_pos.ne') hx₀
        have hx'_norm : S_F.norm x' = r * S_F.norm x₀ := by
          rw [S_F.norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
        have hball : S_F.tensorNorm (tensorEmb fam ν F (η ⊗ₜ[𝕜] x')) ≤ 1 := by
          rw [tensorEmb_tmul, S_F.tensorNorm_tmul, hx'_norm]
          exact le_of_eq (by dsimp [r]; field_simp [hη_pos.ne', hx₀_pos.ne'])
        let g : M → (odotFunctor fam).obj S_F := fun _ ↦ singleOdotFiber fam ⟨η ⊗ₜ[𝕜] x', hball⟩
        let φ := d.equiv S_F g
        have hnat := d.naturality φ.1 φ.2 f
        have hfid : (d.equiv S_F f).1 = LinearMap.id := congrArg Subtype.val
          ((d.equiv S_F).apply_symm_apply ⟨LinearMap.id, isLContractive_id S_F⟩)
        rw [hfid, LinearMap.comp_id] at hnat
        let u₀ : ∀ μ : Λ, OdotFiber fam μ S_F := f t₀
        have hν0 : odotMap fam φ.1 φ.2 u₀ ν = singleOdotFiber fam ⟨η ⊗ₜ[𝕜] x', hball⟩ ν :=
          congrArg (fun fn : M → ∀ μ : Λ, OdotFiber fam μ S_F ↦ fn t₀ ν)
            ((d.equiv S_F).injective (Subtype.ext hnat))
        rw [odotMap_apply, singleOdotFiber_self] at hν0
        have hν := congrArg OdotFiber.toTensor hν0
        rw [odotNuMap_apply] at hν
        dsimp at hν
        rw [hu₀, map_sum] at hν
        let b := Module.Basis.ofVectorSpace 𝕜 F
        have hex : ∃ i, b.repr x' i ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hx'_ne (b.repr.injective (Finsupp.ext fun i ↦ by simpa using h0 i))
        obtain ⟨i, hi⟩ := hex
        let α : F →ₗ[𝕜] 𝕜 := b.coord i
        have hα0 : α x' ≠ 0 := by simpa [α] using hi
        have happly := congrArg (fun t : fam.subspace ν ⊗[𝕜] F ↦
          TensorProduct.rid 𝕜 (fam.subspace ν) (LinearMap.lTensor (fam.subspace ν) α t)) hν
        simp only [lTensorMap_tmul, map_sum, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul] at happly
        have hη_eq : η = (α x')⁻¹ • ∑ k : Fin n, α (φ.1 (x k)) • ξ k := by
          rw [happly, smul_smul, inv_mul_cancel₀ hα0, one_smul]
        rw [hη_eq]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    have htop : Submodule.span 𝕜 (Set.range ξ) = ⊤ := eq_top_iff.mpr fun η _ ↦ hspan η
    have hfin_top : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 (fam.subspace ν)) := by
      rw [← htop]
      exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_range ξ)
    exact (LinearEquiv.ofTop (⊤ : Submodule 𝕜 (fam.subspace ν)) rfl).finiteDimensional
  · rw [not_nontrivial_iff_subsingleton] at hnt
    infer_instance

end FreeLSpaceSection

section FiniteDimDuality

universe u𝕜 uL uΛ uE uG uM

variable {𝕜 : Type u𝕜} {L : Type uL} {Λ : Type uΛ}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

private def auerbachBasis (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    Module.Basis (Fin (Module.finrank 𝕜 (fam.subspace ν))) 𝕜 (fam.subspace ν) :=
  (TauCeti.exists_isAuerbach_basis (𝕜 := 𝕜) (E := fam.subspace ν)).choose

/-- Canonical identity tensor `w^ν = ∑ k, e_k ⊗ e_k^*` in `L^ν ⊗[𝕜] (L^ν)^*` formed from an
Auerbach basis of `L^ν`. -/
def wNuSub (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    fam.subspace ν ⊗[𝕜] StrongDual 𝕜 (fam.subspace ν) :=
  ∑ k : Fin (Module.finrank 𝕜 (fam.subspace ν)),
    auerbachBasis fam ν hfin k ⊗ₜ[𝕜] ((auerbachBasis fam ν hfin).coord k).toContinuousLinearMap

/-- Canonical identity tensor `w^ν = ∑ k, (e_k : L) ⊗ e_k^*` embedded in `L ⊗[𝕜] (L^ν)^*`. -/
def wNu (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    L ⊗[𝕜] StrongDual 𝕜 (fam.subspace ν) :=
  tensorEmb fam ν (StrongDual 𝕜 (fam.subspace ν)) (wNuSub fam ν hfin)

/-- Definitional equality relating `wNu` and `wNuSub` via `tensorEmb`. -/
theorem wNu_def (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    wNu fam ν hfin =
      tensorEmb fam ν (StrongDual 𝕜 (fam.subspace ν)) (wNuSub fam ν hfin) := by
  unfold wNu; rfl

/-- `tensorEmb` maps `wNuSub` to `wNu`. -/
@[simp]
theorem tensorEmb_wNuSub (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    tensorEmb fam ν (StrongDual 𝕜 (fam.subspace ν)) (wNuSub fam ν hfin) =
      wNu fam ν hfin :=
  (wNu_def fam ν hfin).symm

private theorem wNu_eq_sum (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    wNu fam ν hfin = ∑ k : Fin (Module.finrank 𝕜 (fam.subspace ν)),
      (auerbachBasis fam ν hfin k : L) ⊗ₜ[𝕜]
        ((auerbachBasis fam ν hfin).coord k).toContinuousLinearMap := by
  unfold wNu wNuSub; simp [map_sum]

private def jOp (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ) :
    L ⊗[𝕜] StrongDual 𝕜 (fam.subspace ν) →ₗ[𝕜] (fam.subspace ν →L[𝕜] L) :=
  TensorProduct.toOperator.comp (TensorProduct.comm 𝕜 L (StrongDual 𝕜 (fam.subspace ν))).toLinearMap

private theorem jOp_tmul (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (ξ : L) (g : StrongDual 𝕜 (fam.subspace ν)) : jOp fam ν (ξ ⊗ₜ[𝕜] g) = g.smulRight ξ := by
  dsimp [jOp]
  rw [TensorProduct.toOperator_tmul]

private theorem norm_jOp (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (v : L ⊗[𝕜] StrongDual 𝕜 (fam.subspace ν)) :
    ‖jOp fam ν v‖ = (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))).tensorNorm v := by
  dsimp [jOp]
  rw [← TensorProduct.injectiveSeminorm_eq_norm_toOperator, TensorProduct.injectiveSeminorm_comm,
    minLSpace_tensorNorm]

private theorem jOp_wNu (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    jOp fam ν (wNu fam ν hfin) = (fam.subspace ν).subtypeL := by
  rw [wNu_eq_sum, map_sum]
  ext η
  simp only [sum_apply, jOp_tmul, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype]
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using
    congrArg Subtype.val ((auerbachBasis fam ν hfin).sum_repr η)

/-- Injective tensor norm bound `‖w^ν‖_{MIN} ≤ 1`. -/
theorem tensorNorm_wNu_le_one (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))).tensorNorm (wNu fam ν hfin) ≤ 1 := by
  rw [← norm_jOp fam ν, jOp_wNu]
  exact (fam.subspace ν).subtypeₗᵢ.norm_toContinuousLinearMap_le

/-- When `L^ν` is nontrivial, `‖w^ν‖_{MIN} = 1`. -/
theorem tensorNorm_wNu_eq_one (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) [Nontrivial (fam.subspace ν)] :
    (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))).tensorNorm (wNu fam ν hfin) = 1 := by
  rw [← norm_jOp fam ν, jOp_wNu]
  exact (fam.subspace ν).subtypeₗᵢ.norm_toContinuousLinearMap

/-- Canonical element `w^ν` in `OdotFiber fam ν (minLSpace 𝕜 L (StrongDual 𝕜 (L^ν)))`. -/
def wNuFiber (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    OdotFiber fam ν (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) :=
  ⟨wNuSub fam ν hfin, by
    rw [tensorEmb_wNuSub]
    exact tensorNorm_wNu_le_one fam ν hfin⟩

/-- Restriction of `I^ν_E` to `L^ν ⊗[𝕜] E →ₗ[𝕜] ((L^ν)^* →ₗ[𝕜] E)`. -/
def iNuAux (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ) (E : Type uE) [AddCommGroup E] [Module 𝕜 E] :
    fam.subspace ν ⊗[𝕜] E →ₗ[𝕜] (StrongDual 𝕜 (fam.subspace ν) →ₗ[𝕜] E) :=
  TensorProduct.lift
    { toFun := fun η ↦
        { toFun := fun x ↦
            { toFun := fun g ↦ g η • x
              map_add' := fun g₁ g₂ ↦ add_smul (g₁ η) (g₂ η) x
              map_smul' := fun c g ↦ mul_smul c (g η) x }
          map_add' := fun x₁ x₂ ↦ by ext g; exact smul_add (g η) x₁ x₂
          map_smul' := fun c x ↦ by ext g; exact smul_comm (g η) c x }
      map_add' := fun _ _ ↦ by ext x g; simp [map_add, add_smul]
      map_smul' := fun _ _ ↦ by ext x g; simp [map_smul, smul_eq_mul, mul_smul] }

/-- Action of `iNuAux` on elementary tensors. -/
@[simp]
theorem iNuAux_tmul (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E]
    (η : fam.subspace ν) (x : E) (g : StrongDual 𝕜 (fam.subspace ν)) :
    iNuAux fam ν E (η ⊗ₜ[𝕜] x) g = g η • x := by
  unfold iNuAux; rfl

/-- The canonical evaluation operator `I^ν_E : L ⊗[𝕜] E →ₗ[𝕜] ((L^ν)^* →ₗ[𝕜] E)`. -/
def iNu (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ) (E : Type uE) [AddCommGroup E] [Module 𝕜 E] :
    L ⊗[𝕜] E →ₗ[𝕜] (StrongDual 𝕜 (fam.subspace ν) →ₗ[𝕜] E) :=
  (iNuAux fam ν E).comp (tensorProj fam ν E)

/-- Definitional equality for `iNu`. -/
theorem iNu_def (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] :
    iNu fam ν E = (iNuAux fam ν E).comp (tensorProj fam ν E) := by
  unfold iNu; rfl

/-- Action of `iNu` on elementary tensors. -/
@[simp]
theorem iNu_tmul (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E]
    (ξ : L) (x : E) (g : StrongDual 𝕜 (fam.subspace ν)) :
    iNu fam ν E (ξ ⊗ₜ[𝕜] x) g = g (fam.proj ν ξ) • x := by
  rw [iNu_def]; simp

/-- Restriction of `iNu` along `tensorEmb` agrees with `iNuAux`. -/
@[simp]
theorem iNu_tensorEmb (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] (v : fam.subspace ν ⊗[𝕜] E) :
    iNu fam ν E (tensorEmb fam ν E v) = iNuAux fam ν E v := by
  rw [iNu_def]; simp

private theorem lTensorMap_iNu_wNu (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (u : L ⊗[𝕜] E) :
    lTensorMap L (iNu fam ν E u) (wNu fam ν hfin) =
      LinearMap.rTensor E (fam.projEndo ν).toLinearMap u := by
  rw [wNu_eq_sum]
  induction u using TensorProduct.inductionOn with
  | tmul ξ x =>
      simp only [map_sum, lTensorMap_tmul, iNu_tmul, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.coord_apply, LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe,
        ComplementedFamily.projEndo_apply]
      have hrep : (∑ k : Fin (Module.finrank 𝕜 (fam.subspace ν)),
          (auerbachBasis fam ν hfin).repr (fam.proj ν ξ) k •
            (auerbachBasis fam ν hfin k : L)) = (fam.proj ν ξ : L) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val ((auerbachBasis fam ν hfin).sum_repr (fam.proj ν ξ))
      calc ∑ k : Fin (Module.finrank 𝕜 (fam.subspace ν)),
            (auerbachBasis fam ν hfin k : L) ⊗ₜ[𝕜]
              ((auerbachBasis fam ν hfin).repr (fam.proj ν ξ) k • x)
          = (∑ k : Fin (Module.finrank 𝕜 (fam.subspace ν)),
              (auerbachBasis fam ν hfin).repr (fam.proj ν ξ) k •
                (auerbachBasis fam ν hfin k : L)) ⊗ₜ[𝕜] x := by
            rw [TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        _ = (fam.proj ν ξ : L) ⊗ₜ[𝕜] x := by rw [hrep]
  | add _ _ h₁ h₂ => simp only [map_add, lTensorMap_add, h₁, h₂]

private theorem lTensorMap_iNu_eq_rTensor_jOp (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (u : L ⊗[𝕜] E) (v : L ⊗[𝕜] StrongDual 𝕜 (fam.subspace ν)) :
    lTensorMap L (iNu fam ν E u) v =
      LinearMap.rTensor E ((jOp fam ν v).comp (fam.proj ν)).toLinearMap
        (LinearMap.rTensor E (fam.projEndo ν).toLinearMap u) := by
  induction v using TensorProduct.inductionOn with
  | tmul _ _ =>
      induction u using TensorProduct.inductionOn with
      | tmul _ _ =>
          simp [jOp_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add _ _ h₁ h₂ => simp only [map_add, lTensorMap_add, h₁, h₂]
  | add _ _ h₁ h₂ =>
      rw [map_add, h₁, h₂, map_add, ContinuousLinearMap.add_comp,
        ContinuousLinearMap.toLinearMap_add, LinearMap.rTensor_add, LinearMap.add_apply]

private theorem norm_jOp_comp_proj_le (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (v : L ⊗[𝕜] StrongDual 𝕜 (fam.subspace ν)) :
    ‖(jOp fam ν v).comp (fam.proj ν)‖ ≤
      (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))).tensorNorm v := by
  calc ‖(jOp fam ν v).comp (fam.proj ν)‖
      ≤ ‖jOp fam ν v‖ * ‖fam.proj ν‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))).tensorNorm v * 1 := by
        rw [norm_jOp]
        exact mul_le_mul_of_nonneg_left (fam.norm_proj_le ν) (apply_nonneg _ _)
    _ = (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))).tensorNorm v := mul_one _

private theorem tensorNorm_lTensor_iNu_le (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (u : L ⊗[𝕜] E) (v : L ⊗[𝕜] StrongDual 𝕜 (fam.subspace ν)) :
    S_E.tensorNorm (lTensorMap L (iNu fam ν E u) v) ≤
      S_E.tensorNorm (LinearMap.rTensor E (fam.projEndo ν).toLinearMap u) *
        (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))).tensorNorm v := by
  rw [lTensorMap_iNu_eq_rTensor_jOp, mul_comm]
  exact (S_E.tensorNorm_rTensor_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_jOp_comp_proj_le fam ν v) (S_E.tensorNorm_nonneg _))

/-- For every tensor `u : L ⊗[𝕜] E`, the evaluation operator `iNu fam ν E u` is `L`-bounded from
`minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))` to `S_E`. -/
theorem iNu_isLBounded (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) (u : L ⊗[𝕜] E) :
    IsLBounded (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E (iNu fam ν E u) :=
  (isLBounded_def _ _ _).mpr ⟨_, S_E.tensorNorm_nonneg _, tensorNorm_lTensor_iNu_le fam ν S_E u⟩

/-- When `L^ν` is finite-dimensional, `‖I^ν_E(u)‖_{Lb} = ‖Q^ν · u‖_{L ⊗ E}`. -/
theorem lbNorm_iNu_eq (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) (u : L ⊗[𝕜] E) :
    lbNorm (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E (iNu fam ν E u) =
      S_E.tensorNorm (LinearMap.rTensor E (fam.projEndo ν).toLinearMap u) := by
  refine le_antisymm (lbNorm_le (S_E.tensorNorm_nonneg _) (tensorNorm_lTensor_iNu_le fam ν S_E u))
    ?_
  calc S_E.tensorNorm (LinearMap.rTensor E (fam.projEndo ν).toLinearMap u)
      = S_E.tensorNorm (lTensorMap L (iNu fam ν E u) (wNu fam ν hfin)) := by
          rw [lTensorMap_iNu_wNu]
    _ ≤ lbNorm (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E (iNu fam ν E u) *
        (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))).tensorNorm (wNu fam ν hfin) :=
        tensorNorm_lTensor_le (iNu_isLBounded fam ν S_E u) _
    _ ≤ lbNorm (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E (iNu fam ν E u) * 1 :=
        mul_le_mul_of_nonneg_left (tensorNorm_wNu_le_one fam ν hfin) (lbNorm_nonneg _ _ _)
    _ = lbNorm (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E (iNu fam ν E u) := mul_one _

/-- When `L^ν` is finite-dimensional, `iNuAux` is a `𝕜`-linear equivalence
`L^ν ⊗[𝕜] E ≃ₗ[𝕜] ((L^ν)^* →ₗ[𝕜] E)`. -/
def iNuEquiv (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) (E : Type uE) [AddCommGroup E] [Module 𝕜 E] :
    (fam.subspace ν ⊗[𝕜] E) ≃ₗ[𝕜] (StrongDual 𝕜 (fam.subspace ν) →ₗ[𝕜] E) where
  toFun := iNuAux fam ν E
  invFun φ := lTensorMap (fam.subspace ν) φ (wNuSub fam ν hfin)
  left_inv v := by
    dsimp only
    apply tensorEmb_injective fam ν E
    rw [← lTensorMap_tensorEmb, tensorEmb_wNuSub, ← iNu_tensorEmb, lTensorMap_iNu_wNu,
      ← tensorEmb_tensorProj, tensorProj_tensorEmb]
  right_inv φ := by
    dsimp only
    ext g
    have hsum : ∑ k : Fin (Module.finrank 𝕜 (fam.subspace ν)),
        g (auerbachBasis fam ν hfin k) •
          ((auerbachBasis fam ν hfin).coord k).toContinuousLinearMap = g := by
      ext η
      simp only [sum_apply, smul_apply,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul]
      calc ∑ k : Fin (Module.finrank 𝕜 (fam.subspace ν)),
            g (auerbachBasis fam ν hfin k) * (auerbachBasis fam ν hfin).repr η k
          = g (∑ k : Fin (Module.finrank 𝕜 (fam.subspace ν)),
              (auerbachBasis fam ν hfin).repr η k • auerbachBasis fam ν hfin k) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [map_smul, smul_eq_mul, mul_comm]
        _ = g η := by rw [(auerbachBasis fam ν hfin).sum_repr]
    unfold wNuSub
    rw [map_sum, map_sum, LinearMap.sum_apply]
    calc ∑ k : Fin (Module.finrank 𝕜 (fam.subspace ν)),
          iNuAux fam ν E (lTensorMap (fam.subspace ν) φ
            (auerbachBasis fam ν hfin k ⊗ₜ[𝕜]
              ((auerbachBasis fam ν hfin).coord k).toContinuousLinearMap)) g
        = φ (∑ k : Fin (Module.finrank 𝕜 (fam.subspace ν)),
            g (auerbachBasis fam ν hfin k) •
              ((auerbachBasis fam ν hfin).coord k).toContinuousLinearMap) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by simp [map_smul]
      _ = φ g := by rw [hsum]
  map_add' := (iNuAux fam ν E).map_add
  map_smul' := (iNuAux fam ν E).map_smul

/-- Forward evaluation of `iNuEquiv`. -/
@[simp]
theorem iNuEquiv_apply (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] (v : fam.subspace ν ⊗[𝕜] E) :
    iNuEquiv fam ν hfin E v = iNuAux fam ν E v := by
  unfold iNuEquiv; rfl

/-- Inverse evaluation of `iNuEquiv` via `wNuSub`. -/
@[simp]
theorem iNuEquiv_symm_apply (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E]
    (φ : StrongDual 𝕜 (fam.subspace ν) →ₗ[𝕜] E) :
    (iNuEquiv fam ν hfin E).symm φ = lTensorMap (fam.subspace ν) φ (wNuSub fam ν hfin) := by
  unfold iNuEquiv; rfl

/-- When `L^ν` is finite-dimensional, every linear map `(L^ν)^* →ₗ[𝕜] E` is `L`-bounded from
`minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))` to `S_E`. -/
theorem isLBounded_of_strongDual (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (φ : StrongDual 𝕜 (fam.subspace ν) →ₗ[𝕜] E) :
    IsLBounded (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E φ := by
  have hφ : φ = iNu fam ν E (tensorEmb fam ν E ((iNuEquiv fam ν hfin E).symm φ)) := by
    rw [iNu_tensorEmb, ← iNuEquiv_apply fam ν hfin E, (iNuEquiv fam ν hfin E).apply_symm_apply]
  rw [hφ]
  exact iNu_isLBounded fam ν S_E _

/-- Isometric property `‖iNuEquiv v‖_{Lb} = ‖v‖_{L ⊗ E}` on `L^ν ⊗[𝕜] E`. -/
theorem lbNorm_iNuEquiv (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (v : fam.subspace ν ⊗[𝕜] E) :
    lbNorm (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E (iNuEquiv fam ν hfin E v) =
      S_E.tensorNorm (tensorEmb fam ν E v) := by
  rw [iNuEquiv_apply, ← iNu_tensorEmb, lbNorm_iNu_eq fam ν hfin S_E, ← tensorEmb_tensorProj,
    tensorProj_tensorEmb]

/-- Isometric property of `(iNuEquiv fam ν hfin E).symm`. -/
theorem lbNorm_iNuEquiv_symm (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (φ : StrongDual 𝕜 (fam.subspace ν) →ₗ[𝕜] E) :
    S_E.tensorNorm (tensorEmb fam ν E ((iNuEquiv fam ν hfin E).symm φ)) =
      lbNorm (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E φ := by
  conv_rhs => rw [← (iNuEquiv fam ν hfin E).apply_symm_apply φ]
  exact (lbNorm_iNuEquiv fam ν hfin S_E _).symm

/-- Cross-universe bijection identifying `OdotFiber fam ν S_E` with `L`-contractive operators
`minLSpace 𝕜 L (StrongDual 𝕜 (L^ν)) → E`. -/
def odotNuFreeEquiv (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    OdotFiber fam ν S_E ≃
      {φ : StrongDual 𝕜 (fam.subspace ν) →ₗ[𝕜] E //
        IsLContractive (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E φ} where
  toFun u := ⟨iNuEquiv fam ν hfin E u.toTensor,
    (isLContractive_iff _ _ _).mpr ⟨isLBounded_of_strongDual fam ν hfin S_E _, by
      rw [lbNorm_iNuEquiv]; exact u.norm_le⟩⟩
  invFun φ := ⟨(iNuEquiv fam ν hfin E).symm φ.1, by
    rw [lbNorm_iNuEquiv_symm]; exact φ.2.lbNorm_le_one⟩
  left_inv u := OdotFiber.ext ((iNuEquiv fam ν hfin E).symm_apply_apply u.toTensor)
  right_inv φ := Subtype.ext ((iNuEquiv fam ν hfin E).apply_symm_apply φ.1)

/-- Forward operator of `odotNuFreeEquiv`. -/
@[simp]
theorem odotNuFreeEquiv_apply (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) (u : OdotFiber fam ν S_E) :
    (odotNuFreeEquiv fam ν hfin S_E u).1 = iNuAux fam ν E u.toTensor := by
  unfold odotNuFreeEquiv; simp

/-- Inverse tensor of `odotNuFreeEquiv`. -/
@[simp]
theorem odotNuFreeEquiv_symm_apply (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (φ : {φ : StrongDual 𝕜 (fam.subspace ν) →ₗ[𝕜] E //
      IsLContractive (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E φ}) :
    ((odotNuFreeEquiv fam ν hfin S_E).symm φ).toTensor =
      lTensorMap (fam.subspace ν) φ.1 (wNuSub fam ν hfin) := by
  unfold odotNuFreeEquiv; simp

/-- Naturality of `odotNuFreeEquiv` with respect to `odotNuMap`. -/
theorem odotNuFreeEquiv_natural (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} (ψ : G →ₗ[𝕜] E) (hψ : IsLContractive S_G S_E ψ)
    (u : OdotFiber fam ν S_G) :
    (odotNuFreeEquiv fam ν hfin S_E (odotNuMap fam ν ψ hψ u)).1 =
      ψ.comp (odotNuFreeEquiv fam ν hfin S_G u).1 := by
  rw [odotNuFreeEquiv_apply, odotNuFreeEquiv_apply, odotNuMap_apply]
  ext g
  induction u.toTensor using TensorProduct.inductionOn with
  | tmul _ _ => simp [map_smul]
  | add _ _ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply] at h₁ h₂ ⊢
      rw [h₁, h₂]

/-- Free `L`-space structure exhibiting `minLSpace 𝕜 L (StrongDual 𝕜 (L^ν))` as `⊙_ν`-free over a
singleton base `PUnit`. -/
def odotNuFree (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    FreeLSpace (odotNuFunctor fam ν)
      (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) PUnit.{uM + 1} where
  equiv S_E := ((Equiv.funUnique PUnit.{uM + 1} _).trans
    (odotNuFunctorObjEquiv fam ν S_E)).trans (odotNuFreeEquiv fam ν hfin S_E)
  naturality ψ hψ f := by
    change (odotNuFreeEquiv fam ν hfin _ (odotNuMap fam ν ψ hψ (f PUnit.unit))).1 = _
    exact odotNuFreeEquiv_natural fam ν hfin ψ hψ (f PUnit.unit)

/-- When `L^ν` is finite-dimensional, `minLSpace 𝕜 L (StrongDual 𝕜 (L^ν))` is `⊙_ν`-free over a
singleton base `PUnit`. -/
theorem odotNu_isFreeLSpace (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν)) :
    IsFreeLSpace (odotNuFunctor fam ν)
      (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) PUnit.{uM + 1} :=
  ⟨odotNuFree fam ν hfin⟩

end FiniteDimDuality

end Papers.arxiv_2109_01786

end

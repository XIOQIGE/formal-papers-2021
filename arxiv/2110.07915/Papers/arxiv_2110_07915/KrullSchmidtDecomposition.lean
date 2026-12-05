module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang,
   "Centers of multilinear forms and applications", arXiv:2110.07915,
   https://arxiv.org/abs/2110.07915, DOI: https://doi.org/10.1016/j.laa.2023.05.012. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07915.DirectSumDecomposition
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Artinian.Module
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Idempotent Correspondences and Krull–Schmidt Decomposition of Multilinear Maps

Develops idempotent correspondences between direct sum decompositions and central idempotents,
primitive idempotents, local-center characterization of indecomposability, and Krull–Schmidt
uniqueness and existence of indecomposable direct sum decompositions for `d`-linear maps and forms.

## Main declarations

* `orthogonalSplittingEquivCompleteOrthogonalIdempotents`,
  `directSumDecompositionEquivCompleteOrthogonalIdempotents`,
  `binaryDirectSumEquivIdempotent`,
  `IsOrthogonalSplitting.isIndecomposable_restrictSubmodule_iff_isPrimitiveIdempotent`
* `isIndecomposable_iff_isLocalRing_center`,
  `IsCentral.isIndecomposable`, `commRingCenterOfIsLocalRing`
* `exists_equiv_eq_of_isDirectSumDecomposition_isIndecomposable`,
  `exists_isDirectSumDecomposition_isIndecomposable`

## Source correspondence (`main.tex`)

* `\label{cd}` (2), `\label{mcd}` (2): `orthogonalSplittingEquivCompleteOrthogonalIdempotents`,
  `directSumDecompositionEquivCompleteOrthogonalIdempotents`, `binaryDirectSumEquivIdempotent`,
  `IsOrthogonalSplitting.isIndecomposable_restrictSubmodule_iff_isPrimitiveIdempotent`.
* `\label{indec}` (1): `isIndecomposable_iff_isLocalRing_center`,
  `form_isIndecomposable_iff_isLocalRing_center`, `IsCentral.isIndecomposable`.
* `\label{cd}` (3), `\label{mcd}` (3):
  `exists_equiv_eq_of_isDirectSumDecomposition_isIndecomposable`,
  `exists_isDirectSumDecomposition_isIndecomposable` and their `form_*` specializations.
-/

@[expose] public section

namespace Papers.arxiv_2110_07915

open MultilinearMap

private theorem fun_comp_update {α β γ : Type*} [DecidableEq α] (f : β → γ) (g : α → β)
    (i : α) (x : β) :
    (fun t ↦ f (Function.update g i x t)) = Function.update (fun t ↦ f (g t)) i (f x) :=
  Function.comp_update f g i x

/-! ### 4. Idempotent correspondences and primitive idempotents -/

section IdempotentCorrespondence

variable {k V T : Type*} {d : ℕ} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup T] [Module k T]

/-- Every idempotent `e` in `center Θ hd` (`3 ≤ d`) decomposes `Θ` into an inner binary direct sum
on `(LinearMap.range e.1, LinearMap.ker e.1)`. -/
theorem isBinaryDirectSum_range_ker_of_isIdempotentElem_center {Θ : (Fin d → V) →ₘₗ[k] T}
    (hd : 3 ≤ d) {e : center Θ hd} (he : IsIdempotentElem e) :
    IsBinaryDirectSum Θ (LinearMap.range e.1) (LinearMap.ker e.1) := by
  have he' : IsIdempotentElem (e.1 : Module.End k V) := he.map (center Θ hd).val
  refine ⟨LinearMap.IsIdempotentElem.isCompl he', fun v ⟨r, s, hr, hs⟩ ↦ ?_⟩
  rcases eq_or_ne r s with rfl | hrs
  · exact Θ.map_coord_zero r
      ((Submodule.mem_bot k).mp ((LinearMap.IsIdempotentElem.isCompl he').inf_eq_bot ▸ ⟨hr, hs⟩))
  · calc
      Θ v = Θ (Function.update v r (e.1 (v r))) := by
        rw [(LinearMap.IsIdempotentElem.mem_range_iff he').mp hr, Function.update_eq_self]
      _ = Θ (Function.update v s (e.1 (v s))) := mem_center_iff.mp e.2 r s v
      _ = 0 := Θ.map_coord_zero s (by simp [LinearMap.mem_ker.mp hs])

/-- Equivalence between inner binary direct sum splittings of `Θ` (`3 ≤ d`) and idempotents of
`center Θ hd`. -/
noncomputable def binaryDirectSumEquivIdempotent (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    {UW : Submodule k V × Submodule k V // IsBinaryDirectSum Θ UW.1 UW.2} ≃
      {e : center Θ hd // IsIdempotentElem e} where
  toFun UW := ⟨UW.2.centerIdempotent hd, UW.2.isIdempotentElem_centerIdempotent hd⟩
  invFun e := ⟨(LinearMap.range e.1.1, LinearMap.ker e.1.1),
    isBinaryDirectSum_range_ker_of_isIdempotentElem_center hd e.2⟩
  left_inv UW := Subtype.ext <| Prod.ext
    (Submodule.range_projection UW.2.1) (Submodule.ker_projection UW.2.1)
  right_inv e := Subtype.ext <| Subtype.ext <|
    (LinearMap.IsIdempotentElem.eq_projection (e.2.map (center Θ hd).val)).symm

@[simp] theorem coe_binaryDirectSumEquivIdempotent_apply (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d)
    (UW : {UW : Submodule k V × Submodule k V // IsBinaryDirectSum Θ UW.1 UW.2}) :
    (((binaryDirectSumEquivIdempotent Θ hd UW : {e : center Θ hd // IsIdempotentElem e}) :
      center Θ hd) : Module.End k V) = UW.1.1.projection UW.1.2 UW.2.1 := rfl

@[simp] theorem coe_binaryDirectSumEquivIdempotent_symm_apply (Θ : (Fin d → V) →ₘₗ[k] T)
    (hd : 3 ≤ d) (e : {e : center Θ hd // IsIdempotentElem e}) :
    ((binaryDirectSumEquivIdempotent Θ hd).symm e : Submodule k V × Submodule k V) =
      (LinearMap.range e.1.1, LinearMap.ker e.1.1) := rfl

/-- Every `CompleteOrthogonalIdempotents` family `e : ι → center Θ hd` (`3 ≤ d`) produces an
orthogonal splitting `fun i ↦ LinearMap.range (e i).1` of `Θ`. -/
theorem isOrthogonalSplitting_range_of_completeOrthogonalIdempotents {Θ : (Fin d → V) →ₘₗ[k] T}
    {ι : Type*} [Fintype ι] (hd : 3 ≤ d) {e : ι → center Θ hd}
    (he : CompleteOrthogonalIdempotents e) :
    IsOrthogonalSplitting Θ (fun i ↦ LinearMap.range (e i).1) := by
  have he_end := he.map (center Θ hd).val.toRingHom
  have hker (i : ι) : (⨆ (j : ι) (_ : j ≠ i), LinearMap.range (e j).1) ≤ LinearMap.ker (e i).1 :=
    iSup₂_le fun j hji y hy ↦ by
      obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
      have hmul : (e i).1 * (e j).1 = 0 := congrArg Subtype.val (he.ortho hji.symm)
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hmul z
  have hindep : iSupIndep fun i ↦ LinearMap.range (e i).1 := fun i ↦
    Submodule.disjoint_def.mpr fun x hx hx' ↦ by
      have hx0 : (e i).1 x = 0 := LinearMap.mem_ker.mp (hker i hx')
      rwa [← (LinearMap.IsIdempotentElem.mem_range_iff (he_end.idem i)).mp hx]
  have htop : ⨆ i, LinearMap.range (e i).1 = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [← (by simpa using DFunLike.congr_fun he_end.complete x : ∑ i : ι, (e i).1 x = x)]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ x)
  refine ⟨⟨hindep, htop⟩, fun v ⟨r, s, i, j, hij, hr, hs⟩ ↦ ?_⟩
  have hvr : (e i).1 (v r) = v r := (LinearMap.IsIdempotentElem.mem_range_iff (he_end.idem i)).mp hr
  have hvs : (e j).1 (v s) = v s := (LinearMap.IsIdempotentElem.mem_range_iff (he_end.idem j)).mp hs
  have hortho : (e i).1 ((e j).1 (v s)) = 0 := by
    have hmul : (e i).1 * (e j).1 = 0 := congrArg Subtype.val (he.ortho hij)
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hmul (v s)
  rcases eq_or_ne r s with rfl | hrs
  · exact Θ.map_coord_zero r (by rw [← hvr, ← hvs, hortho])
  · calc
      Θ v = Θ (Function.update v r ((e i).1 (v r))) := by rw [hvr, Function.update_eq_self]
      _ = Θ (Function.update v s ((e i).1 (v s))) := mem_center_iff.mp (e i).2 r s v
      _ = 0 := Θ.map_coord_zero s (by rw [Function.update_self, ← hvs, hortho])

/-- Equivalence between `ι`-indexed orthogonal splittings of `Θ` (`3 ≤ d`) and complete families of
orthogonal idempotents in `center Θ hd`. -/
noncomputable def orthogonalSplittingEquivCompleteOrthogonalIdempotents
    (Θ : (Fin d → V) →ₘₗ[k] T) {ι : Type*} [Fintype ι] (hd : 3 ≤ d) :
    {W : ι → Submodule k V // IsOrthogonalSplitting Θ W} ≃
      {e : ι → center Θ hd // CompleteOrthogonalIdempotents e} where
  toFun W := ⟨W.2.centerIdempotent hd, W.2.completeOrthogonalIdempotents_centerIdempotent hd⟩
  invFun e := ⟨fun i ↦ LinearMap.range (e.1 i).1,
    isOrthogonalSplitting_range_of_completeOrthogonalIdempotents hd e.2⟩
  left_inv W := Subtype.ext <| funext fun i ↦ W.2.range_projection i
  right_inv e := Subtype.ext <| funext fun i ↦ Subtype.ext <| by
    classical
    have he_end := e.2.map (center Θ hd).val.toRingHom
    have hW := isOrthogonalSplitting_range_of_completeOrthogonalIdempotents hd e.2
    refine (LinearMap.IsIdempotentElem.ext_iff
      (Submodule.isIdempotentElem_projection _) (he_end.idem i)).mpr ⟨hW.range_projection i, ?_⟩
    change LinearMap.ker (hW.projection i) = LinearMap.ker (e.1 i).1
    rw [hW.ker_projection i]
    refine le_antisymm (iSup₂_le fun j hji y hy ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
      have hmul : (e.1 i).1 * (e.1 j).1 = 0 := congrArg Subtype.val (e.2.ortho hji.symm)
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hmul z
    · rw [← (by simpa using DFunLike.congr_fun he_end.complete x : ∑ j : ι, (e.1 j).1 x = x)]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
      · exact Submodule.mem_iSup_of_mem j <|
          Submodule.mem_iSup_of_mem hji (LinearMap.mem_range_self _ x)

@[simp] theorem coe_orthogonalSplittingEquivCompleteOrthogonalIdempotents_apply
    (Θ : (Fin d → V) →ₘₗ[k] T) {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (W : {W : ι → Submodule k V // IsOrthogonalSplitting Θ W}) (i : ι) :
    ((orthogonalSplittingEquivCompleteOrthogonalIdempotents Θ hd W).1 i : Module.End k V) =
      W.2.projection i := rfl

@[simp] theorem coe_orthogonalSplittingEquivCompleteOrthogonalIdempotents_symm_apply
    (Θ : (Fin d → V) →ₘₗ[k] T) {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (e : {e : ι → center Θ hd // CompleteOrthogonalIdempotents e}) (i : ι) :
    ((orthogonalSplittingEquivCompleteOrthogonalIdempotents Θ hd).symm e).1 i =
      LinearMap.range (e.1 i).1 := rfl

/-- Equivalence between `ι`-indexed direct sum decompositions of `Θ` (`3 ≤ d`, into nonzero
summands) and complete families of nonzero orthogonal idempotents in `center Θ hd`. -/
noncomputable def directSumDecompositionEquivCompleteOrthogonalIdempotents
    (Θ : (Fin d → V) →ₘₗ[k] T) {ι : Type*} [Fintype ι] (hd : 3 ≤ d) :
    {W : ι → Submodule k V // IsDirectSumDecomposition Θ W} ≃
      {e : ι → center Θ hd // CompleteOrthogonalIdempotents e ∧ ∀ i, e i ≠ 0} where
  toFun W := ⟨W.2.1.centerIdempotent hd,
    W.2.1.completeOrthogonalIdempotents_centerIdempotent hd, fun i h0 ↦
      Submodule.nontrivial_iff_ne_bot.mp (W.2.2 i) <| by
        have hp0 : W.2.1.projection i = 0 := congrArg Subtype.val h0
        rw [← W.2.1.range_projection i, hp0]; simp⟩
  invFun e := ⟨fun i ↦ LinearMap.range (e.1 i).1,
    isOrthogonalSplitting_range_of_completeOrthogonalIdempotents hd e.2.1, fun i ↦
      Submodule.nontrivial_iff_ne_bot.mpr <| LinearMap.range_eq_bot.not.mpr fun h0 ↦
        e.2.2 i (Subtype.ext h0)⟩
  left_inv W := Subtype.ext <| funext fun i ↦ W.2.1.range_projection i
  right_inv e := Subtype.ext <| funext fun i ↦ by
    have hr :=
      (orthogonalSplittingEquivCompleteOrthogonalIdempotents Θ hd).right_inv ⟨e.1, e.2.1⟩
    exact congrFun (congrArg Subtype.val hr) i

@[simp] theorem coe_directSumDecompositionEquivCompleteOrthogonalIdempotents_apply
    (Θ : (Fin d → V) →ₘₗ[k] T) {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (W : {W : ι → Submodule k V // IsDirectSumDecomposition Θ W}) (i : ι) :
    ((directSumDecompositionEquivCompleteOrthogonalIdempotents Θ hd W).1 i : Module.End k V) =
      W.2.1.projection i := rfl

@[simp] theorem coe_directSumDecompositionEquivCompleteOrthogonalIdempotents_symm_apply
    (Θ : (Fin d → V) →ₘₗ[k] T) {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (e : {e : ι → center Θ hd // CompleteOrthogonalIdempotents e ∧ ∀ i, e i ≠ 0}) (i : ι) :
    ((directSumDecompositionEquivCompleteOrthogonalIdempotents Θ hd).symm e).1 i =
      LinearMap.range (e.1 i).1 := rfl

/-- For `3 ≤ d`, `Θ` is decomposable iff `center Θ hd` contains a nontrivial idempotent. -/
theorem isDecomposable_iff_exists_isIdempotentElem_center {Θ : (Fin d → V) →ₘₗ[k] T}
    (hd : 3 ≤ d) :
    IsDecomposable Θ ↔ ∃ e : center Θ hd, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  refine ⟨fun ⟨U, W, hU, hW, hUW⟩ ↦ ⟨hUW.centerIdempotent hd,
      hUW.isIdempotentElem_centerIdempotent hd,
      fun h0 ↦ Submodule.nontrivial_iff_ne_bot.mp hU <| by
        have hp0 : U.projection W hUW.1 = 0 := congrArg Subtype.val h0
        rw [← Submodule.range_projection hUW.1, hp0]; simp,
      fun h1 ↦ Submodule.nontrivial_iff_ne_bot.mp hW <| by
        have hp1 : U.projection W hUW.1 = 1 := congrArg Subtype.val h1
        rw [← Submodule.ker_projection hUW.1, hp1]; simp [Module.End.one_eq_id]⟩,
    fun ⟨e, he, he0, he1⟩ ↦ ?_⟩
  have he' : IsIdempotentElem (e.1 : Module.End k V) := he.map (center Θ hd).val
  refine ⟨LinearMap.range e.1, LinearMap.ker e.1,
    Submodule.nontrivial_iff_ne_bot.mpr <| LinearMap.range_eq_bot.not.mpr fun h0 ↦
      he0 (Subtype.ext h0),
    Submodule.nontrivial_iff_ne_bot.mpr ?_,
    isBinaryDirectSum_range_ker_of_isIdempotentElem_center hd he⟩
  rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub he']
  exact LinearMap.range_eq_bot.not.mpr fun h1 ↦ he1 (Subtype.ext (sub_eq_zero.mp h1).symm)

/-- Over any commutative ring `k` (`3 ≤ d`), `Θ` is indecomposable iff `center Θ hd` is
nontrivial and has only idempotents `0` and `1`. -/
theorem isIndecomposable_iff_nontrivial_and_forall_isIdempotentElem_center
    {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d) :
    IsIndecomposable Θ ↔
      Nontrivial (center Θ hd) ∧ ∀ e : center Θ hd, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  have hnt : Nontrivial V ↔ Nontrivial (center Θ hd) := by
    refine ⟨fun ⟨x, y, hxy⟩ ↦ ⟨1, 0, fun h10 ↦ sub_ne_zero.mpr hxy ?_⟩, fun ⟨a, b, hab⟩ ↦ ?_⟩
    · simpa using DFunLike.congr_fun (congrArg Subtype.val h10) (x - y)
    · obtain ⟨v, hv⟩ := not_forall.mp (mt LinearMap.ext (Subtype.ext_iff.not.mp hab))
      exact ⟨a.1 v, b.1 v, hv⟩
  rw [isIndecomposable_iff, hnt, isDecomposable_iff_exists_isIdempotentElem_center hd]
  refine and_congr_right fun _ ↦ ⟨fun h e he ↦ ?_, fun h ⟨e, he, he0, he1⟩ ↦ (h e he).elim he0 he1⟩
  by_contra! hne
  exact h ⟨e, he, hne.1, hne.2⟩

/-- `k`-algebra isomorphism between the corner ring `e (center Θ hd) e` of
`e = hUW.centerIdempotent hd` (`3 ≤ d`, `Θ` jointly nondegenerate) and
`center (restrictSubmodule Θ U) hd`. -/
noncomputable def IsBinaryDirectSum.cornerAlgEquivCenterRestrict {Θ : (Fin d → V) →ₘₗ[k] T}
    {U W : Submodule k V} (hUW : IsBinaryDirectSum Θ U W) (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) :
    (hUW.isIdempotentElem_centerIdempotent hd).Corner ≃ₐ[k] center (restrictSubmodule Θ U) hd where
  toFun f := ⟨f.1.1.restrict fun x hx ↦ hUW.map_mem_of_mem_center hd hnd f.1.2 hx, fun r s u ↦ by
    simp only [restrictSubmodule_apply]
    have hupd (l : Fin d) :
        (fun t ↦ ((Function.update u l ((f.1.1.restrict
            fun x hx ↦ hUW.map_mem_of_mem_center hd hnd f.1.2 hx) (u l)) t) : V)) =
          Function.update (fun t ↦ (u t : V)) l (f.1.1 (u l : V)) :=
      fun_comp_update Subtype.val u l _
    rw [hupd r, hupd s]; exact mem_center_iff.mp f.1.2 r s (fun t ↦ (u t : V))⟩
  invFun α :=
    ⟨⟨U.subtype ∘ₗ α.1 ∘ₗ U.projectionOnto W hUW.1, fun r s v ↦ by
      let p := U.projectionOnto W hUW.1
      let q := W.projection U hUW.1.symm
      let Φ : Module.End k V := U.subtype ∘ₗ α.1 ∘ₗ p
      have hsplit (l : Fin d) :
          Θ (Function.update v l (Φ (v l))) =
            (restrictSubmodule Θ U) (Function.update (fun t ↦ p (v t)) l (α.1 (p (v l)))) := by
        have hv : Function.update v l (Φ (v l)) =
            Function.update (fun t ↦ (p (v t) : V)) l (Φ (v l)) +
              Function.update (fun t ↦ q (v t)) l 0 := by
          ext t; rcases eq_or_ne t l with rfl | htl <;>
            [simp; simp [htl, p, q, Submodule.projection_add_projection_eq_self hUW.1]]
        have hzero : Θ (Function.update (fun t ↦ q (v t)) l 0) = 0 := Θ.map_coord_zero l (by simp)
        rw [hv, hUW.map_add (by omega)
          (fun t ↦ by rcases eq_or_ne t l with rfl | htl <;> simp [Φ, *])
          (fun t ↦ by rcases eq_or_ne t l with rfl | htl <;> simp [q, *]), hzero, add_zero]
        have hsub : Function.update (fun t ↦ (p (v t) : V)) l (Φ (v l)) =
            fun t ↦ ((Function.update (fun m ↦ p (v m)) l (α.1 (p (v l))) t) : V) := by
          rw [fun_comp_update Subtype.val]; rfl
        rw [hsub, restrictSubmodule_apply]
      rw [hsplit r, hsplit s]; exact mem_center_iff.mp α.2 r s (fun t ↦ p (v t))⟩,
      (Subsemigroup.mem_corner_iff (hUW.isIdempotentElem_centerIdempotent hd)).mpr
        ⟨Subtype.ext <| LinearMap.ext fun x ↦ by
          simp [Submodule.projection_apply_of_mem_left hUW.1 (α.1 _).2],
         Subtype.ext <| LinearMap.ext fun x ↦ by
          simp [Submodule.projectionOnto_projection hUW.1 x]⟩⟩
  left_inv f := Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ congrArg
    (fun φ : Module.End k V ↦ φ x)
    (congrArg Subtype.val ((hUW.isIdempotentElem_centerIdempotent hd).corner_val_mul f))
  right_inv α := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext <| by
    simp [Submodule.projectionOnto_apply_left]
  map_mul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
  commutes' _ := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext <| by
    simp [Submodule.projection_apply_left]

/-- Under `IsBinaryDirectSum Θ U W` (`3 ≤ d`, `Θ` jointly nondegenerate), `restrictSubmodule Θ U`
is indecomposable iff `hUW.centerIdempotent hd` is a primitive idempotent of `center Θ hd`. -/
theorem IsBinaryDirectSum.isIndecomposable_restrictSubmodule_iff_isPrimitiveIdempotent
    {Θ : (Fin d → V) →ₘₗ[k] T} {U W : Submodule k V} (hUW : IsBinaryDirectSum Θ U W) (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) :
    IsIndecomposable (restrictSubmodule Θ U) ↔
      TauCeti.IsPrimitiveIdempotent (hUW.centerIdempotent hd) := by
  let e : center Θ hd := hUW.centerIdempotent hd
  let he : IsIdempotentElem e := hUW.isIdempotentElem_centerIdempotent hd
  let eqv := hUW.cornerAlgEquivCenterRestrict hd hnd
  rw [isIndecomposable_iff_nontrivial_and_forall_isIdempotentElem_center hd,
    TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq]
  have hnt : Nontrivial (center (restrictSubmodule Θ U) hd) ↔ e ≠ 0 := by
    rw [← eqv.toEquiv.nontrivial_congr]
    refine ⟨fun ⟨a, b, hab⟩ h0 ↦ hab <| Subtype.ext ?_,
      fun hne ↦ ⟨1, 0, fun h10 ↦ hne (congrArg Subtype.val h10)⟩⟩
    have hz (c : he.Corner) : c.1 = 0 := by
      have hc : (hUW.centerIdempotent hd) * c.1 = c.1 := he.mul_corner_val c
      have h0' : hUW.centerIdempotent hd = 0 := h0
      rw [h0', zero_mul] at hc; exact hc.symm
    exact (hz a).trans (hz b).symm
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨he, hnt.mp h1, fun f hf hef hfe ↦ ?_⟩,
    fun ⟨_, hne0, hprim⟩ ↦ ⟨hnt.mpr hne0, fun α hα ↦ ?_⟩⟩
  · let fc : he.Corner := ⟨f, (Subsemigroup.mem_corner_iff he).mpr ⟨hef, hfe⟩⟩
    have hfc_idem : IsIdempotentElem fc := Subtype.ext hf
    exact (h2 (eqv fc) (hfc_idem.map eqv.toRingEquiv)).imp
      (fun hz ↦ congrArg Subtype.val (eqv.injective (hz.trans (_root_.map_zero eqv).symm)))
      (fun ho ↦ congrArg Subtype.val (eqv.injective (ho.trans (_root_.map_one eqv).symm)))
  · let fc : he.Corner := eqv.symm α
    exact (hprim fc.1 (Subtype.ext_iff.mp (hα.map eqv.symm.toRingEquiv))
        (he.mul_corner_val fc) (he.corner_val_mul fc)).imp
      (fun hz ↦ eqv.symm.injective <| Subtype.ext (by simpa using hz))
      (fun ho ↦ eqv.symm.injective <| Subtype.ext (by simpa using ho))

/-- Under `IsOrthogonalSplitting Θ W` (`3 ≤ d`, `Θ` jointly nondegenerate),
`restrictSubmodule Θ (W i)` is indecomposable iff `hW.centerIdempotent hd i` is primitive. -/
theorem IsOrthogonalSplitting.isIndecomposable_restrictSubmodule_iff_isPrimitiveIdempotent
    {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*} {W : ι → Submodule k V}
    (hW : IsOrthogonalSplitting Θ W) (hd : 3 ≤ d) (hnd : IsJointNondegenerate Θ) (i : ι) :
    IsIndecomposable (restrictSubmodule Θ (W i)) ↔
      TauCeti.IsPrimitiveIdempotent (hW.centerIdempotent hd i) :=
  (hW.isBinaryDirectSum_iSup_ne i).isIndecomposable_restrictSubmodule_iff_isPrimitiveIdempotent
    hd hnd

/-- Specialization of `orthogonalSplittingEquivCompleteOrthogonalIdempotents` to forms. -/
noncomputable def formOrthogonalSplittingEquivCompleteOrthogonalIdempotents
    (Θ : (Fin d → V) →ₘₗ[k] k) {ι : Type*} [Fintype ι] (hd : 3 ≤ d) :
    {W : ι → Submodule k V // IsOrthogonalSplitting Θ W} ≃
      {e : ι → center Θ hd // CompleteOrthogonalIdempotents e} :=
  orthogonalSplittingEquivCompleteOrthogonalIdempotents Θ hd

/-- Specialization of `directSumDecompositionEquivCompleteOrthogonalIdempotents` to forms. -/
noncomputable def formDirectSumDecompositionEquivCompleteOrthogonalIdempotents
    (Θ : (Fin d → V) →ₘₗ[k] k) {ι : Type*} [Fintype ι] (hd : 3 ≤ d) :
    {W : ι → Submodule k V // IsDirectSumDecomposition Θ W} ≃
      {e : ι → center Θ hd // CompleteOrthogonalIdempotents e ∧ ∀ i, e i ≠ 0} :=
  directSumDecompositionEquivCompleteOrthogonalIdempotents Θ hd

/-- Specialization of `binaryDirectSumEquivIdempotent` to `d`-linear forms (`T = k`). -/
noncomputable def formBinaryDirectSumEquivIdempotent (Θ : (Fin d → V) →ₘₗ[k] k) (hd : 3 ≤ d) :
    {UW : Submodule k V × Submodule k V // IsBinaryDirectSum Θ UW.1 UW.2} ≃
      {e : center Θ hd // IsIdempotentElem e} :=
  binaryDirectSumEquivIdempotent Θ hd

end IdempotentCorrespondence

/-! ### 5. Local-center characterization and centrality -/

section LocalCenterRing

variable {k V T : Type*} {d : ℕ} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup T] [Module k T]

/-- Over a commutative ring `k` (`3 ≤ d`), if `center Θ hd` is local then `Θ` is indecomposable. -/
theorem isIndecomposable_of_isLocalRing_center {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    [IsLocalRing (center Θ hd)] : IsIndecomposable Θ :=
  (isIndecomposable_iff_nontrivial_and_forall_isIdempotentElem_center hd).mpr
    ⟨inferInstance, fun _ he ↦ IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he⟩

end LocalCenterRing

section LocalCenterField

variable {k V T : Type*} {d : ℕ} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup T] [Module k T]

/-- Over a field `k` (`3 ≤ d`), every central `d`-linear map is indecomposable. -/
theorem IsCentral.isIndecomposable {Θ : (Fin d → V) →ₘₗ[k] T} {hd : 3 ≤ d}
    (h : IsCentral Θ hd) : IsIndecomposable Θ := by
  obtain ⟨e⟩ := h
  have _ : IsLocalRing (center Θ hd) := e.symm.toRingEquiv.isLocalRing
  exact isIndecomposable_of_isLocalRing_center hd

/-- Over a field `k` on finite-dimensional `V` (`3 ≤ d`), `Θ` is indecomposable iff `center Θ hd`
is a local ring. -/
theorem isIndecomposable_iff_isLocalRing_center [FiniteDimensional k V]
    (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    IsIndecomposable Θ ↔ IsLocalRing (center Θ hd) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by have _ := h; exact isIndecomposable_of_isLocalRing_center hd⟩
  have hind : TauCeti.IsIndecomposableModule (center Θ hd) (center Θ hd) :=
    (TauCeti.isIndecomposableModule_self_iff (center Θ hd)).mpr
      ((isIndecomposable_iff_nontrivial_and_forall_isIdempotentElem_center hd).mp h)
  have _ : Module.Finite k (center Θ hd) :=
    inferInstanceAs (Module.Finite k (center Θ hd).toSubmodule)
  have _ : IsArtinianRing (center Θ hd) := IsArtinianRing.of_finite k (center Θ hd)
  exact TauCeti.isLocalRing_of_isIndecomposableModule_self
    (TauCeti.isFiniteLength_of_finite (center Θ hd) (center Θ hd)) hind

/-- Specialization of `isIndecomposable_iff_isLocalRing_center` to `d`-linear forms (`T = k`). -/
theorem form_isIndecomposable_iff_isLocalRing_center [FiniteDimensional k V]
    (Θ : (Fin d → V) →ₘₗ[k] k) (hd : 3 ≤ d) :
    IsIndecomposable Θ ↔ IsLocalRing (center Θ hd) :=
  isIndecomposable_iff_isLocalRing_center Θ hd

/-- Over a field `k`, whenever `center Θ hd` (`3 ≤ d`) is a local ring it is commutative. -/
theorem mul_comm_of_isLocalRing_center {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hloc : IsLocalRing (center Θ hd)) (a b : center Θ hd) : a * b = b * a := by
  have hind : IsIndecomposable Θ := let _ := hloc; isIndecomposable_of_isLocalRing_center hd
  rcases hind.isJointNondegenerate_or_eq_zero_and_finrank_eq_one (by omega) with hnd | ⟨_, hdim1⟩
  · exact center_mul_comm hd hnd a b
  · have _ : Nontrivial V := hind.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hspan : ∀ w : V, ∃ c : k, c • v = w := (finrank_eq_one_iff_of_ne_zero' v hv).mp hdim1
    obtain ⟨ca, hca⟩ := hspan (a.1 v); obtain ⟨cb, hcb⟩ := hspan (b.1 v)
    refine Subtype.ext <| LinearMap.ext fun w ↦ ?_
    obtain ⟨cw, rfl⟩ := hspan w
    calc (a * b).1 (cw • v) = cw • a.1 (b.1 v) := by simp [mul_apply_eq_comp]
      _ = (cw * cb * ca) • v := by rw [← hcb, map_smul, ← hca, smul_smul, smul_smul, mul_assoc]
      _ = (cw * ca * cb) • v := by rw [mul_right_comm cw cb ca]
      _ = cw • b.1 (a.1 v) := by rw [← hca, map_smul, ← hcb, smul_smul, smul_smul, mul_assoc]
      _ = (b * a).1 (cw • v) := by simp [mul_apply_eq_comp]

/-- Diamond-free `CommRing` instance on a local center `center Θ hd` (`3 ≤ d`) over a field `k`.
-/
@[instance_reducible] def commRingCenterOfIsLocalRing {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hloc : IsLocalRing (center Θ hd)) : CommRing (center Θ hd) :=
  { __ := (inferInstance : Ring (center Θ hd)), mul_comm := mul_comm_of_isLocalRing_center hd hloc }

end LocalCenterField

/-! ### 6. Uniqueness and existence of indecomposable direct sum decompositions -/

section UniquenessAndExistence

private theorem exists_equiv_eq_of_completeOrthogonalIdempotents_isPrimitiveIdempotent
    {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] {e : ι → R} {f : κ → R}
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f)
    (hpe : ∀ i, TauCeti.IsPrimitiveIdempotent (e i))
    (hpf : ∀ j, TauCeti.IsPrimitiveIdempotent (f j)) :
    ∃ σ : ι ≃ κ, ∀ i, e i = f (σ i) := by
  have heq {i : ι} {j : κ} (hmul : e i * f j ≠ 0) : e i = f j := by
    have hidem := (he.idem i).mul_of_commute (Commute.all (e i) (f j)) (hf.idem j)
    have he_abs : e i * (e i * f j) = e i * f j := by rw [← mul_assoc, (he.idem i).eq]
    have hf_abs : f j * (e i * f j) = e i * f j := by rw [mul_left_comm, (hf.idem j).eq]
    exact ((hpe i).eq_zero_or_eq hidem he_abs
        ((mul_comm _ _).symm.trans he_abs)).resolve_left hmul |>.symm.trans
      (((hpf j).eq_zero_or_eq hidem hf_abs ((mul_comm _ _).symm.trans hf_abs)).resolve_left hmul)
  have hex_right (i : ι) : ∃ j : κ, e i = f j := by
    have hne : ∃ j : κ, e i * f j ≠ 0 := by
      by_contra! hall
      exact (hpe i).ne_zero <| by
        calc e i = e i * ∑ j, f j := by rw [hf.complete, mul_one]
          _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ ↦ hall j
    exact ⟨hne.choose, heq hne.choose_spec⟩
  have hex_left (j : κ) : ∃ i : ι, f j = e i := by
    have hne : ∃ i : ι, e i * f j ≠ 0 := by
      by_contra! hall
      exact (hpf j).ne_zero <| by
        calc f j = (∑ i, e i) * f j := by rw [he.complete, one_mul]
          _ = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ ↦ hall i
    exact ⟨hne.choose, (heq hne.choose_spec).symm⟩
  choose σ hσ using hex_right
  choose τ hτ using hex_left
  refine ⟨⟨σ, τ, fun i ↦ ?_, fun j ↦ ?_⟩, hσ⟩
  · by_contra hne
    exact (hpe i).ne_zero <| by
      calc e i = e i * e i := (he.idem i).eq.symm
        _ = e i * e (τ (σ i)) := by rw [← hτ (σ i), ← hσ i]
        _ = 0 := he.ortho (Ne.symm hne)
  · by_contra hne
    exact (hpf j).ne_zero <| by
      calc f j = f j * f j := (hf.idem j).eq.symm
        _ = f j * f (σ (τ j)) := by rw [← hσ (τ j), ← hτ j]
        _ = 0 := hf.ortho (Ne.symm hne)

section UniquenessRing

variable {k V T : Type*} {d : ℕ} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup T] [Module k T]

/-- **Uniqueness of direct sum decompositions into indecomposables**: for a jointly nondegenerate
`d`-linear map `Θ` (`3 ≤ d`) over `k`, any two finite direct sum decompositions into indecomposables
agree up to permutation `σ : ι ≃ κ`. -/
theorem exists_equiv_eq_of_isDirectSumDecomposition_isIndecomposable
    {Θ : (Fin d → V) →ₘₗ[k] T} {ι κ : Type*} [Finite ι] [Finite κ] (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) {W : ι → Submodule k V} {W' : κ → Submodule k V}
    (hW : IsDirectSumDecomposition Θ W) (hW' : IsDirectSumDecomposition Θ W')
    (hindW : ∀ i, IsIndecomposable (restrictSubmodule Θ (W i)))
    (hindW' : ∀ j, IsIndecomposable (restrictSubmodule Θ (W' j))) :
    ∃ σ : ι ≃ κ, ∀ i, W i = W' (σ i) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  let _ : CommRing (center Θ hd) := hnd.commRingCenter hd
  obtain ⟨σ, hσ⟩ := exists_equiv_eq_of_completeOrthogonalIdempotents_isPrimitiveIdempotent
    (hW.1.completeOrthogonalIdempotents_centerIdempotent hd)
    (hW'.1.completeOrthogonalIdempotents_centerIdempotent hd)
    (fun i ↦ (hW.1.isIndecomposable_restrictSubmodule_iff_isPrimitiveIdempotent hd hnd i).mp
      (hindW i))
    (fun j ↦ (hW'.1.isIndecomposable_restrictSubmodule_iff_isPrimitiveIdempotent hd hnd j).mp
      (hindW' j))
  refine ⟨σ, fun i ↦ ?_⟩
  rw [← hW.1.range_projection i, ← hW'.1.range_projection (σ i)]
  exact congrArg (fun φ : center Θ hd ↦ LinearMap.range φ.1) (hσ i)

/-- Specialization of `exists_equiv_eq_of_isDirectSumDecomposition_isIndecomposable` to forms. -/
theorem form_exists_equiv_eq_of_isDirectSumDecomposition_isIndecomposable
    {Θ : (Fin d → V) →ₘₗ[k] k} {ι κ : Type*} [Finite ι] [Finite κ] (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) {W : ι → Submodule k V} {W' : κ → Submodule k V}
    (hW : IsDirectSumDecomposition Θ W) (hW' : IsDirectSumDecomposition Θ W')
    (hindW : ∀ i, IsIndecomposable (restrictSubmodule Θ (W i)))
    (hindW' : ∀ j, IsIndecomposable (restrictSubmodule Θ (W' j))) :
    ∃ σ : ι ≃ κ, ∀ i, W i = W' (σ i) :=
  exists_equiv_eq_of_isDirectSumDecomposition_isIndecomposable hd hnd hW hW' hindW hindW'

end UniquenessRing

section ExistenceField

variable {k V T : Type*} {d : ℕ} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup T] [Module k T]

/-- **Existence of direct sum decompositions into indecomposables**: over a field `k` on
finite-dimensional `V` (`3 ≤ d`), every jointly nondegenerate `Θ` decomposes into indecomposables.
-/
theorem exists_isDirectSumDecomposition_isIndecomposable {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) :
    ∃ (r : ℕ) (W : Fin r → Submodule k V),
      IsDirectSumDecomposition Θ W ∧ ∀ i, IsIndecomposable (restrictSubmodule Θ (W i)) := by
  have _ : Module.Finite k (center Θ hd) :=
    inferInstanceAs (Module.Finite k (center Θ hd).toSubmodule)
  have _ : IsArtinianRing (center Θ hd) := IsArtinianRing.of_finite k (center Θ hd)
  obtain ⟨r, e, he, hprim⟩ :=
    TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent (center Θ hd)
  let Wpkg := (directSumDecompositionEquivCompleteOrthogonalIdempotents Θ hd).symm
    ⟨e, he, fun i ↦ (hprim i).ne_zero⟩
  refine ⟨r, Wpkg.1, Wpkg.2, fun i ↦ ?_⟩
  rw [Wpkg.2.1.isIndecomposable_restrictSubmodule_iff_isPrimitiveIdempotent hd hnd i]
  have he_eq : Wpkg.2.1.centerIdempotent hd = e := by
    change ((directSumDecompositionEquivCompleteOrthogonalIdempotents Θ hd) Wpkg).1 = e
    rw [Equiv.apply_symm_apply]
  simpa [he_eq] using hprim i

/-- Specialization of `exists_isDirectSumDecomposition_isIndecomposable` to forms (`T = k`). -/
theorem form_exists_isDirectSumDecomposition_isIndecomposable {Θ : (Fin d → V) →ₘₗ[k] k}
    (hd : 3 ≤ d) (hnd : IsJointNondegenerate Θ) :
    ∃ (r : ℕ) (W : Fin r → Submodule k V),
      IsDirectSumDecomposition Θ W ∧ ∀ i, IsIndecomposable (restrictSubmodule Θ (W i)) :=
  exists_isDirectSumDecomposition_isIndecomposable hd hnd

end ExistenceField

end UniquenessAndExistence

end Papers.arxiv_2110_07915

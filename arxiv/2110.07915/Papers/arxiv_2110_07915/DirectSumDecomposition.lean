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

public import Mathlib.RingTheory.Idempotents
public import Papers.arxiv_2110_07915.Center

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Projection

/-!
# Direct Sum Decompositions and Indecomposability of Multilinear Maps and Forms

Develops restrictions, outer/product direct sums, orthogonal splittings, direct sum decompositions,
indecomposability, radical splitting, joint nondegeneracy of direct sums, and summand center
algebras for `d`-linear maps and forms.

## Main declarations

* `restrictSubmodule`, `outerDirectSum`, `piDirectSum`
* `IsBinaryDirectSum`, `IsOrthogonalSplitting`, `IsDirectSumDecomposition`,
  `IsDecomposable`, `IsIndecomposable`
* `exists_isCompl_jointRadical_splitting`,
  `IsIndecomposable.isJointNondegenerate_or_eq_zero_and_finrank_eq_one`
* `isJointNondegenerate_outerDirectSum`, `isJointNondegenerate_piDirectSum`,
  `IsOrthogonalSplitting.isJointNondegenerate_iff`,
  `IsOrthogonalSplitting.centerAlgEquivPi`,
  `centerOuterDirectSumAlgEquiv`, `centerPiDirectSumAlgEquiv`

## Source correspondence (`main.tex`)

* Sec. 2, `\label{mm}` (3), `\label{mm2}` (3): `IsBinaryDirectSum`, `IsOrthogonalSplitting`,
  `IsDirectSumDecomposition`, `IsDecomposable`, `IsIndecomposable`, `restrictSubmodule`,
  `outerDirectSum`, `piDirectSum`.
* `\eqref{rad}` (ll. 131–132, 326–328): `exists_isCompl_jointRadical_splitting`,
  `IsIndecomposable.isJointNondegenerate_or_eq_zero_and_finrank_eq_one`.
* Summand center algebras (Sec. 3): `IsOrthogonalSplitting.centerAlgEquivPi`,
  `centerOuterDirectSumAlgEquiv`, `centerPiDirectSumAlgEquiv`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_07915

open MultilinearMap

private theorem exists_ne_of_two_le {d : ℕ} (hd : 2 ≤ d) (r : Fin d) : ∃ s : Fin d, s ≠ r := by
  by_cases hr0 : r = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, by simp [hr0]⟩
  · exact ⟨⟨0, by omega⟩, Ne.symm hr0⟩

private theorem fun_comp_update {α β γ : Type*} [DecidableEq α] (f : β → γ) (g : α → β)
    (i : α) (x : β) :
    (fun t ↦ f (Function.update g i x t)) = Function.update (fun t ↦ f (g t)) i (f x) :=
  Function.comp_update f g i x

/-! ### 1. Restrictions, direct sums, and indecomposability -/

section DirectSumSemiring

variable {k V T : Type*} {d : ℕ} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [AddCommMonoid T] [Module k T]

/-- Restriction `Θ|_U` of a `d`-linear map `Θ : (Fin d → V) →ₘₗ[k] T` to `U : Submodule k V`. -/
def restrictSubmodule (Θ : (Fin d → V) →ₘₗ[k] T) (U : Submodule k V) : (Fin d → U) →ₘₗ[k] T :=
  Θ.compLinearMap fun _ ↦ U.subtype

theorem restrictSubmodule_def (Θ : (Fin d → V) →ₘₗ[k] T) (U : Submodule k V) :
    restrictSubmodule Θ U = Θ.compLinearMap fun _ ↦ U.subtype := rfl

@[simp, grind =] theorem restrictSubmodule_apply (Θ : (Fin d → V) →ₘₗ[k] T) (U : Submodule k V)
    (v : Fin d → U) : restrictSubmodule Θ U v = Θ (fun r ↦ (v r : V)) := rfl

@[simp] theorem zero_restrictSubmodule (U : Submodule k V) :
    restrictSubmodule (0 : (Fin d → V) →ₘₗ[k] T) U = 0 := by ext; rfl

/-- The **outer direct sum** `Δ ⊕ Θ : (Fin d → U × W) →ₘₗ[k] T` of two `d`-linear maps. -/
def outerDirectSum {U W : Type*} [AddCommMonoid U] [Module k U] [AddCommMonoid W] [Module k W]
    (Δ : (Fin d → U) →ₘₗ[k] T) (Θ : (Fin d → W) →ₘₗ[k] T) : (Fin d → U × W) →ₘₗ[k] T :=
  Δ.compLinearMap (fun _ ↦ LinearMap.fst k U W) + Θ.compLinearMap (fun _ ↦ LinearMap.snd k U W)

theorem outerDirectSum_def {U W : Type*} [AddCommMonoid U] [Module k U] [AddCommMonoid W]
    [Module k W] (Δ : (Fin d → U) →ₘₗ[k] T) (Θ : (Fin d → W) →ₘₗ[k] T) :
    outerDirectSum Δ Θ =
      Δ.compLinearMap (fun _ ↦ LinearMap.fst k U W) +
        Θ.compLinearMap (fun _ ↦ LinearMap.snd k U W) := rfl

@[simp, grind =] theorem outerDirectSum_apply {U W : Type*} [AddCommMonoid U] [Module k U]
    [AddCommMonoid W] [Module k W] (Δ : (Fin d → U) →ₘₗ[k] T) (Θ : (Fin d → W) →ₘₗ[k] T)
    (v : Fin d → U × W) : outerDirectSum Δ Θ v = Δ (Prod.fst ∘ v) + Θ (Prod.snd ∘ v) := rfl

/-- The **finite `Π`-direct sum** of a family `Θ : ∀ i, (Fin d → V i) →ₘₗ[k] T`. -/
def piDirectSum {ι : Type*} [Fintype ι] (V : ι → Type*) [∀ i, AddCommMonoid (V i)]
    [∀ i, Module k (V i)] (Θ : ∀ i, (Fin d → V i) →ₘₗ[k] T) : (Fin d → ∀ i, V i) →ₘₗ[k] T :=
  ∑ i : ι, (Θ i).compLinearMap (fun _ ↦ LinearMap.proj i)

theorem piDirectSum_def {ι : Type*} [Fintype ι] (V : ι → Type*) [∀ i, AddCommMonoid (V i)]
    [∀ i, Module k (V i)] (Θ : ∀ i, (Fin d → V i) →ₘₗ[k] T) :
    piDirectSum V Θ = ∑ i : ι, (Θ i).compLinearMap (fun _ ↦ LinearMap.proj i) := rfl

@[simp, grind =] theorem piDirectSum_apply {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (Θ : ∀ i, (Fin d → V i) →ₘₗ[k] T)
    (v : Fin d → ∀ i, V i) : piDirectSum V Θ v = ∑ i, Θ i (fun r ↦ v r i) := by
  simp [piDirectSum_def]

/-- `Θ` splits as an **inner binary direct sum** on complementary `U` and `W` when `Θ` vanishes
on every tuple with one slot in `U` and one in `W`. -/
def IsBinaryDirectSum (Θ : (Fin d → V) →ₘₗ[k] T) (U W : Submodule k V) : Prop :=
  IsCompl U W ∧ ∀ v : Fin d → V, (∃ i j : Fin d, v i ∈ U ∧ v j ∈ W) → Θ v = 0

theorem isBinaryDirectSum_def (Θ : (Fin d → V) →ₘₗ[k] T) (U W : Submodule k V) :
    IsBinaryDirectSum Θ U W ↔
      IsCompl U W ∧ ∀ v : Fin d → V, (∃ i j : Fin d, v i ∈ U ∧ v j ∈ W) → Θ v = 0 := Iff.rfl

@[simp, grind =] theorem isBinaryDirectSum_iff {Θ : (Fin d → V) →ₘₗ[k] T} {U W : Submodule k V} :
    IsBinaryDirectSum Θ U W ↔
      IsCompl U W ∧ ∀ v : Fin d → V, (∃ i j : Fin d, v i ∈ U ∧ v j ∈ W) → Θ v = 0 := Iff.rfl

theorem IsBinaryDirectSum.symm {Θ : (Fin d → V) →ₘₗ[k] T} {U W : Submodule k V}
    (h : IsBinaryDirectSum Θ U W) : IsBinaryDirectSum Θ W U :=
  ⟨h.1.symm, fun v ⟨i, j, hi, hj⟩ ↦ h.2 v ⟨j, i, hj, hi⟩⟩

theorem isBinaryDirectSum_comm {Θ : (Fin d → V) →ₘₗ[k] T} {U W : Submodule k V} :
    IsBinaryDirectSum Θ U W ↔ IsBinaryDirectSum Θ W U :=
  ⟨IsBinaryDirectSum.symm, IsBinaryDirectSum.symm⟩

/-- For `1 ≤ d`, `IsBinaryDirectSum Θ U W` gives `Θ (u + w) = Θ u + Θ w` on `U^d × W^d`. -/
theorem IsBinaryDirectSum.map_add {Θ : (Fin d → V) →ₘₗ[k] T} {U W : Submodule k V}
    (h : IsBinaryDirectSum Θ U W) (hd : 1 ≤ d) {u w : Fin d → V} (hu : ∀ r, u r ∈ U)
    (hw : ∀ r, w r ∈ W) : Θ (u + w) = Θ u + Θ w := by
  have huniv_ne : (Finset.univ : Finset (Fin d)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rw [Θ.map_add_univ u w, ← Finset.sum_subset (Finset.subset_univ {Finset.univ, ∅})
    fun s _ hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs.2
      obtain ⟨j, hj⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hs.1)
      exact h.2 _ ⟨i, j, by simpa [hi] using hu i, by simpa [hj] using hw j⟩,
    Finset.sum_pair huniv_ne]; simp

private theorem exists_split_of_sup_eq_top {U W : Submodule k V} (hsup : U ⊔ W = ⊤)
    (v : Fin d → V) : ∃ (u w : Fin d → V), (∀ r, u r ∈ U) ∧ (∀ r, w r ∈ W) ∧ u + w = v := by
  have h (r : Fin d) : ∃ p : V × V, p.1 ∈ U ∧ p.2 ∈ W ∧ p.1 + p.2 = v r := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top)
    exact ⟨(a, b), ha, hb, hab⟩
  choose p hpU hpW hp_sum using h
  exact ⟨fun r ↦ (p r).1, fun r ↦ (p r).2, hpU, hpW, funext hp_sum⟩

/-- Equivalence between `IsBinaryDirectSum` and additive splitting
`Θ (u + w) = Θ u + Θ w` on complementary submodules for `1 ≤ d`. -/
theorem isBinaryDirectSum_iff_isCompl_and_map_add {Θ : (Fin d → V) →ₘₗ[k] T}
    {U W : Submodule k V} (hd : 1 ≤ d) :
    IsBinaryDirectSum Θ U W ↔
      IsCompl U W ∧
        ∀ u w : Fin d → V, (∀ r, u r ∈ U) → (∀ r, w r ∈ W) → Θ (u + w) = Θ u + Θ w := by
  refine ⟨fun h ↦ ⟨h.1, fun u w hu hw ↦ h.map_add hd hu hw⟩, fun ⟨hUW, hadd⟩ ↦ ⟨hUW, ?_⟩⟩
  rintro v ⟨i, j, hvi, hvj⟩
  rcases eq_or_ne i j with rfl | hij
  · exact Θ.map_coord_zero i ((Submodule.mem_bot k).mp (hUW.inf_eq_bot ▸ ⟨hvi, hvj⟩))
  · obtain ⟨u₀, w₀, hu₀, hw₀, hsum₀⟩ := exists_split_of_sup_eq_top hUW.sup_eq_top v
    let u' := Function.update (Function.update u₀ i (v i)) j 0
    let w' := Function.update (Function.update w₀ i 0) j (v j)
    have hu' (r : Fin d) : u' r ∈ U := by
      rcases eq_or_ne r j with rfl | hrj <;>
        [simp [u']; rcases eq_or_ne r i with rfl | hri <;> simp [u', hu₀ r, *]]
    have hw' (r : Fin d) : w' r ∈ W := by
      rcases eq_or_ne r j with rfl | hrj <;>
        [simp [w', hvj]; rcases eq_or_ne r i with rfl | hri <;> simp [w', hw₀ r, *]]
    have hsum : u' + w' = v := by
      ext r; rcases eq_or_ne r j with rfl | hrj <;> [simp [u', w'];
        rcases eq_or_ne r i with rfl | hri <;>
          [simp [u', w', hrj]; simpa [u', w', hrj, hri] using congrFun hsum₀ r]]
    rw [← hsum, Θ.map_add_univ u' w']
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hjs : j ∈ s
    · exact Θ.map_coord_zero j (by simp [u', hjs])
    · by_cases his : i ∈ s
      · let u'' := s.piecewise u' 0
        let w'' := s.piecewise 0 w'
        have hpiece : u'' + w'' = s.piecewise u' w' := by
          ext r; by_cases hr : r ∈ s <;> simp [u'', w'', hr]
        rw [← hpiece, hadd u'' w'' (fun r ↦ by by_cases hr : r ∈ s <;> simp [u'', hr, hu' r])
          (fun r ↦ by by_cases hr : r ∈ s <;> simp [w'', hr, hw' r]),
          Θ.map_coord_zero j (by simp [u'', hjs]), Θ.map_coord_zero i (by simp [w'', his]),
          add_zero]
      · exact Θ.map_coord_zero i (by simp [w', his, hij])

/-- `Θ` admits an **orthogonal splitting** along `W : ι → Submodule k V` when `W` forms an internal
direct sum of `V` and `Θ v = 0` whenever two slots of `v` lie in distinct summands. -/
def IsOrthogonalSplitting (Θ : (Fin d → V) →ₘₗ[k] T) {ι : Type*}
    (W : ι → Submodule k V) : Prop :=
  (iSupIndep W ∧ ⨆ i, W i = ⊤) ∧
    ∀ v : Fin d → V, (∃ r s : Fin d, ∃ i j : ι, i ≠ j ∧ v r ∈ W i ∧ v s ∈ W j) → Θ v = 0

theorem isOrthogonalSplitting_def (Θ : (Fin d → V) →ₘₗ[k] T) {ι : Type*}
    (W : ι → Submodule k V) :
    IsOrthogonalSplitting Θ W ↔ (iSupIndep W ∧ ⨆ i, W i = ⊤) ∧
      ∀ v : Fin d → V, (∃ r s : Fin d, ∃ i j : ι, i ≠ j ∧ v r ∈ W i ∧ v s ∈ W j) →
        Θ v = 0 := Iff.rfl

@[simp, grind =] theorem isOrthogonalSplitting_iff {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} :
    IsOrthogonalSplitting Θ W ↔ (iSupIndep W ∧ ⨆ i, W i = ⊤) ∧
      ∀ v : Fin d → V, (∃ r s : Fin d, ∃ i j : ι, i ≠ j ∧ v r ∈ W i ∧ v s ∈ W j) →
        Θ v = 0 := Iff.rfl

theorem IsOrthogonalSplitting.iSupIndep {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) : iSupIndep W := hW.1.1

theorem IsOrthogonalSplitting.iSup_eq_top {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) : ⨆ i, W i = ⊤ := hW.1.2

theorem IsOrthogonalSplitting.map_eq_zero_of_ne {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) {v : Fin d → V} {r s : Fin d}
    {i j : ι} (hij : i ≠ j) (hr : v r ∈ W i) (hs : v s ∈ W j) : Θ v = 0 :=
  hW.2 v ⟨r, s, i, j, hij, hr, hs⟩

theorem isOrthogonalSplitting_comp_equiv {Θ : (Fin d → V) →ₘₗ[k] T} {ι κ : Type*}
    (σ : κ ≃ ι) (W : ι → Submodule k V) :
    IsOrthogonalSplitting Θ (W ∘ σ) ↔ IsOrthogonalSplitting Θ W :=
  ⟨fun h ↦ ⟨⟨h.1.1.comp' σ.surjective, by rw [← σ.iSup_comp, ← Function.comp_def, h.1.2]⟩,
      fun v ⟨r, s, i, j, hij, hri, hsj⟩ ↦ h.2 v ⟨r, s, σ.symm i, σ.symm j,
        σ.symm.injective.ne hij, by simpa using hri, by simpa using hsj⟩⟩,
    fun h ↦ ⟨⟨h.1.1.comp σ.injective, by rw [Function.comp_def, σ.iSup_comp, h.1.2]⟩,
      fun v ⟨r, s, i, j, hij, hri, hsj⟩ ↦ h.2 v ⟨r, s, σ i, σ j, σ.injective.ne hij, hri, hsj⟩⟩⟩

/-- Two-summand orthogonal splittings on `Fin 2` coincide with binary direct sums. -/
theorem isOrthogonalSplitting_fin_two_iff (Θ : (Fin d → V) →ₘₗ[k] T) (U W : Submodule k V) :
    IsOrthogonalSplitting Θ ![U, W] ↔ IsBinaryDirectSum Θ U W := by
  have hindep : iSupIndep ![U, W] ↔ Disjoint U W :=
    iSupIndep_pair (by decide : (0 : Fin 2) ≠ 1) fun k ↦ by fin_cases k <;> simp
  have hsup : (⨆ i : Fin 2, ![U, W] i) = U ⊔ W :=
    le_antisymm (iSup_le fun i ↦ by fin_cases i <;> [exact le_sup_left; exact le_sup_right])
      (sup_le (le_iSup (fun j ↦ ![U, W] j) 0) (le_iSup (fun j ↦ ![U, W] j) 1))
  rw [isOrthogonalSplitting_iff, isBinaryDirectSum_iff, hindep, hsup, isCompl_iff, codisjoint_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v ⟨r, s, hr, hs⟩ ↦ h v ⟨r, s, 0, 1, by decide, hr, hs⟩,
    fun h v ⟨r, s, i, j, hij, hr, hs⟩ ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h v ⟨_, _, ‹_›, ‹_›⟩

/-- Every summand `W i` of an orthogonal splitting forms an inner binary direct sum with
`⨆ j ≠ i, W j`. -/
theorem IsOrthogonalSplitting.isBinaryDirectSum_iSup_ne {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (i : ι) :
    IsBinaryDirectSum Θ (W i) (⨆ (j : ι) (_ : j ≠ i), W j) := by
  have hcompl : IsCompl (W i) (⨆ (j : ι) (_ : j ≠ i), W j) :=
    IsCompl.of_eq (hW.iSupIndep i).eq_bot (eq_top_iff.mpr <| by
      rw [← hW.iSup_eq_top]; refine iSup_le fun j ↦ by
        classical
        rcases eq_or_ne j i with rfl | hji <;>
          [exact le_sup_left; exact le_sup_of_le_right (le_iSup₂_of_le (a := W j) j hji le_rfl)])
  refine ⟨hcompl, fun v ⟨r, s, hr, hs⟩ ↦ ?_⟩
  rcases eq_or_ne r s with rfl | hrs
  · exact Θ.map_coord_zero r ((Submodule.mem_bot k).mp (hcompl.inf_eq_bot ▸ ⟨hr, hs⟩))
  · have hker : ⨆ (j : ι) (_ : j ≠ i), W j ≤ LinearMap.ker (Θ.toLinearMap v s) :=
      iSup₂_le fun j hji y hy ↦ by
        rw [LinearMap.mem_ker, toLinearMap_apply]
        exact hW.map_eq_zero_of_ne hji.symm (by rw [Function.update_of_ne hrs]; exact hr)
          (by rw [Function.update_self]; exact hy)
    simpa [toLinearMap_apply] using LinearMap.mem_ker.mp (hker hs)

/-- Additive expansion along a finite orthogonal splitting for `1 ≤ d`. -/
theorem IsOrthogonalSplitting.map_sum {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*} [Fintype ι]
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (hd : 1 ≤ d)
    {u : ι → Fin d → V} (hu : ∀ i r, u i r ∈ W i) :
    Θ (∑ i, u i) = ∑ i, Θ (u i) := by
  classical
  have hsum_apply : (∑ i : ι, u i) = fun r ↦ ∑ i : ι, u i r := by ext r; simp
  rw [hsum_apply, Θ.map_sum]
  let r₀ : Fin d := ⟨0, hd⟩
  let constEmb : ι ↪ (Fin d → ι) := ⟨fun i ↦ Function.const (Fin d) i, fun _ _ h ↦ congrFun h r₀⟩
  have hmap : (Finset.univ.map constEmb).sum (fun f : Fin d → ι ↦ Θ (fun r ↦ u (f r) r)) =
      ∑ i : ι, Θ (u i) := by rw [Finset.sum_map]; rfl
  rw [← hmap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ ?_).symm
  have hnot_const : ∃ s : Fin d, f s ≠ f r₀ := by
    by_contra! hconst
    exact hf (Finset.mem_map.mpr ⟨f r₀, Finset.mem_univ _, funext fun s ↦ (hconst s).symm⟩)
  obtain ⟨s, hs⟩ := hnot_const
  exact hW.map_eq_zero_of_ne hs.symm (hu (f r₀) r₀) (hu (f s) s)

/-- `W : ι → Submodule k V` is a **direct sum decomposition** of `Θ` when `W` is an orthogonal
splitting of `Θ` with all summands `W i` nontrivial. -/
def IsDirectSumDecomposition (Θ : (Fin d → V) →ₘₗ[k] T) {ι : Type*}
    (W : ι → Submodule k V) : Prop :=
  IsOrthogonalSplitting Θ W ∧ ∀ i, Nontrivial (W i)

theorem isDirectSumDecomposition_def (Θ : (Fin d → V) →ₘₗ[k] T) {ι : Type*}
    (W : ι → Submodule k V) :
    IsDirectSumDecomposition Θ W ↔ IsOrthogonalSplitting Θ W ∧ ∀ i, Nontrivial (W i) := Iff.rfl

@[simp, grind =]
theorem isDirectSumDecomposition_iff {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} :
    IsDirectSumDecomposition Θ W ↔ IsOrthogonalSplitting Θ W ∧ ∀ i, Nontrivial (W i) := Iff.rfl

theorem isDirectSumDecomposition_comp_equiv {Θ : (Fin d → V) →ₘₗ[k] T} {ι κ : Type*}
    (σ : κ ≃ ι) (W : ι → Submodule k V) :
    IsDirectSumDecomposition Θ (W ∘ σ) ↔ IsDirectSumDecomposition Θ W := by
  simp only [isDirectSumDecomposition_iff, isOrthogonalSplitting_comp_equiv, Function.comp_apply]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ by simpa using h (σ.symm i), fun h j ↦ h (σ j)⟩

/-- A `d`-linear map `Θ` is **decomposable** when `V` splits as an inner binary direct sum of two
nontrivial submodules `U` and `W`. -/
def IsDecomposable (Θ : (Fin d → V) →ₘₗ[k] T) : Prop :=
  ∃ U W : Submodule k V, Nontrivial U ∧ Nontrivial W ∧ IsBinaryDirectSum Θ U W

theorem isDecomposable_def (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsDecomposable Θ ↔
      ∃ U W : Submodule k V, Nontrivial U ∧ Nontrivial W ∧ IsBinaryDirectSum Θ U W := Iff.rfl

theorem isDecomposable_iff {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsDecomposable Θ ↔
      ∃ U W : Submodule k V, Nontrivial U ∧ Nontrivial W ∧ IsBinaryDirectSum Θ U W := Iff.rfl

/-- Equivalence between binary decomposability and admitting a `Fin r`-indexed direct sum
decomposition into `r ≥ 2` nonzero summands. -/
theorem isDecomposable_iff_exists_isDirectSumDecomposition {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsDecomposable Θ ↔
      ∃ (r : ℕ) (_ : 2 ≤ r) (W : Fin r → Submodule k V), IsDirectSumDecomposition Θ W := by
  refine ⟨fun ⟨U, W, hU, hW, hUW⟩ ↦ ⟨2, le_rfl, ![U, W],
    (isOrthogonalSplitting_fin_two_iff Θ U W).mpr hUW, fun i ↦ by fin_cases i <;> assumption⟩, ?_⟩
  rintro ⟨r, hr, W, hW, hnt⟩
  let i₀ : Fin r := ⟨0, by omega⟩
  refine ⟨W i₀, ⨆ (j : Fin r) (_ : j ≠ i₀), W j, hnt i₀, Submodule.nontrivial_iff_ne_bot.mpr ?_,
    hW.isBinaryDirectSum_iSup_ne i₀⟩
  intro hbot
  exact (Submodule.nontrivial_iff_ne_bot.mp (hnt ⟨1, by omega⟩))
    (le_bot_iff.mp (hbot ▸ le_iSup₂_of_le (⟨1, by omega⟩ : Fin r) (by simp [i₀]) le_rfl))

/-- `Θ` is **indecomposable** when `V` is nontrivial and `Θ` is not decomposable. -/
def IsIndecomposable (Θ : (Fin d → V) →ₘₗ[k] T) : Prop :=
  Nontrivial V ∧ ¬ IsDecomposable Θ

theorem isIndecomposable_def (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsIndecomposable Θ ↔ Nontrivial V ∧ ¬ IsDecomposable Θ := Iff.rfl

theorem isIndecomposable_iff {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsIndecomposable Θ ↔ Nontrivial V ∧ ¬ IsDecomposable Θ := Iff.rfl

theorem IsIndecomposable.nontrivial {Θ : (Fin d → V) →ₘₗ[k] T} (h : IsIndecomposable Θ) :
    Nontrivial V := h.1

theorem IsIndecomposable.not_isDecomposable {Θ : (Fin d → V) →ₘₗ[k] T} (h : IsIndecomposable Θ) :
    ¬ IsDecomposable Θ := h.2

theorem isBinaryDirectSum_smul_of_isUnit (Θ : (Fin d → V) →ₘₗ[k] T) {c : k} (hc : IsUnit c)
    (U W : Submodule k V) : IsBinaryDirectSum (c • Θ) U W ↔ IsBinaryDirectSum Θ U W := by
  obtain ⟨u, rfl⟩ := hc
  have hzero (t : T) : (u : k) • t = 0 ↔ t = 0 :=
    ⟨fun h ↦ by simpa [smul_smul] using congrArg (fun x ↦ (↑u⁻¹ : k) • x) h, fun h ↦ by simp [h]⟩
  simp only [isBinaryDirectSum_iff, smul_apply, hzero]

theorem isDecomposable_smul_of_isUnit (Θ : (Fin d → V) →ₘₗ[k] T) {c : k} (hc : IsUnit c) :
    IsDecomposable (c • Θ) ↔ IsDecomposable Θ := by
  simp only [isDecomposable_iff, isBinaryDirectSum_smul_of_isUnit Θ hc]

theorem isIndecomposable_smul_of_isUnit (Θ : (Fin d → V) →ₘₗ[k] T) {c : k} (hc : IsUnit c) :
    IsIndecomposable (c • Θ) ↔ IsIndecomposable Θ := by
  simp only [isIndecomposable_iff, isDecomposable_smul_of_isUnit Θ hc]

theorem isBinaryDirectSum_compMultilinearMap_of_injective {S : Type*} [AddCommMonoid S]
    [Module k S] (ψ : S →ₗ[k] T) (hψ : Function.Injective ψ) (Δ : (Fin d → V) →ₘₗ[k] S)
    (U W : Submodule k V) :
    IsBinaryDirectSum (ψ.compMultilinearMap Δ) U W ↔ IsBinaryDirectSum Δ U W := by
  have hzero (s : S) : ψ s = 0 ↔ s = 0 := by rw [← ψ.map_zero, hψ.eq_iff]
  simp only [isBinaryDirectSum_iff, LinearMap.compMultilinearMap_apply, hzero]

theorem isDecomposable_compMultilinearMap_of_injective {S : Type*} [AddCommMonoid S] [Module k S]
    (ψ : S →ₗ[k] T) (hψ : Function.Injective ψ) (Δ : (Fin d → V) →ₘₗ[k] S) :
    IsDecomposable (ψ.compMultilinearMap Δ) ↔ IsDecomposable Δ := by
  simp only [isDecomposable_iff, isBinaryDirectSum_compMultilinearMap_of_injective ψ hψ Δ]

theorem isIndecomposable_compMultilinearMap_of_injective {S : Type*} [AddCommMonoid S] [Module k S]
    (ψ : S →ₗ[k] T) (hψ : Function.Injective ψ) (Δ : (Fin d → V) →ₘₗ[k] S) :
    IsIndecomposable (ψ.compMultilinearMap Δ) ↔ IsIndecomposable Δ := by
  simp only [isIndecomposable_iff, isDecomposable_compMultilinearMap_of_injective ψ hψ Δ]

theorem isBinaryDirectSum_compLinearMap_equiv {U₀ : Type*} [AddCommMonoid U₀] [Module k U₀]
    (e : U₀ ≃ₗ[k] V) (Θ : (Fin d → V) →ₘₗ[k] T) (P Q : Submodule k U₀) :
    IsBinaryDirectSum (Θ.compLinearMap fun _ ↦ e.toLinearMap) P Q ↔
      IsBinaryDirectSum Θ (P.map e.toLinearMap) (Q.map e.toLinearMap) := by
  let o := Submodule.orderIsoMapComap e
  have hcompl : IsCompl P Q ↔ IsCompl (o P) (o Q) :=
    ⟨o.isCompl, fun h ↦ by simpa only [o.symm_apply_apply] using o.symm.isCompl h⟩
  simp only [isBinaryDirectSum_iff]
  refine and_congr hcompl ⟨fun h v ⟨i, j, hvi, hvj⟩ ↦ ?_, fun h u ⟨i, j, hui, huj⟩ ↦ ?_⟩
  · obtain ⟨p, hp, hpe⟩ := Submodule.mem_map.mp hvi
    obtain ⟨q, hq, hqe⟩ := Submodule.mem_map.mp hvj
    simpa [compLinearMap_apply] using
      h (fun r ↦ e.symm (v r)) ⟨i, j, by simpa [← hpe] using hp, by simpa [← hqe] using hq⟩
  · exact h (fun r ↦ e (u r)) ⟨i, j, Submodule.mem_map_of_mem hui, Submodule.mem_map_of_mem huj⟩

theorem isDecomposable_compLinearMap_equiv {U₀ : Type*} [AddCommMonoid U₀] [Module k U₀]
    (e : U₀ ≃ₗ[k] V) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsDecomposable (Θ.compLinearMap fun _ ↦ e.toLinearMap) ↔ IsDecomposable Θ := by
  refine ⟨fun ⟨P, Q, hP, hQ, hPQ⟩ ↦ ⟨P.map e.toLinearMap, Q.map e.toLinearMap,
      (e.submoduleMap P).symm.toEquiv.nontrivial, (e.submoduleMap Q).symm.toEquiv.nontrivial,
      (isBinaryDirectSum_compLinearMap_equiv e Θ P Q).mp hPQ⟩,
    fun ⟨U, W, hU, hW, hUW⟩ ↦ ⟨U.map e.symm.toLinearMap, W.map e.symm.toLinearMap,
      (e.symm.submoduleMap U).symm.toEquiv.nontrivial,
      (e.symm.submoduleMap W).symm.toEquiv.nontrivial, ?_⟩⟩
  rw [isBinaryDirectSum_compLinearMap_equiv]
  simpa [(by ext x; simp : (U.map e.symm.toLinearMap).map e.toLinearMap = U),
    (by ext x; simp : (W.map e.symm.toLinearMap).map e.toLinearMap = W)] using hUW

theorem isIndecomposable_compLinearMap_equiv {U₀ : Type*} [AddCommMonoid U₀] [Module k U₀]
    (e : U₀ ≃ₗ[k] V) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsIndecomposable (Θ.compLinearMap fun _ ↦ e.toLinearMap) ↔ IsIndecomposable Θ := by
  simp only [isIndecomposable_iff, e.toEquiv.nontrivial_congr,
    isDecomposable_compLinearMap_equiv e Θ]

end DirectSumSemiring

/-! ### 2. Radical splitting and indecomposable dichotomy -/

section RadicalSplittingRing

variable {k V T : Type*} {d : ℕ} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommMonoid T] [Module k T]

/-- Under `IsBinaryDirectSum Θ U W` (`1 ≤ d`), pulling `Θ` back along `U.prodEquivOfIsCompl W`
recovers `outerDirectSum (restrictSubmodule Θ U) (restrictSubmodule Θ W)`. -/
theorem IsBinaryDirectSum.compLinearMap_prodEquivOfIsCompl {Θ : (Fin d → V) →ₘₗ[k] T}
    {U W : Submodule k V} (h : IsBinaryDirectSum Θ U W) (hd : 1 ≤ d) :
    Θ.compLinearMap (fun _ ↦ (U.prodEquivOfIsCompl W h.1).toLinearMap) =
      outerDirectSum (restrictSubmodule Θ U) (restrictSubmodule Θ W) := by
  ext v
  simp only [compLinearMap_apply, LinearEquiv.coe_coe, Submodule.coe_prodEquivOfIsCompl',
    outerDirectSum_apply, restrictSubmodule_apply, Function.comp_apply]
  exact h.map_add hd (u := fun r ↦ ((v r).1 : V)) (w := fun r ↦ ((v r).2 : V))
    (fun r ↦ (v r).1.2) (fun r ↦ (v r).2.2)

theorem restrictSubmodule_jointRadical (hd : 1 ≤ d) (Θ : (Fin d → V) →ₘₗ[k] T) :
    restrictSubmodule Θ (jointRadical Θ) = 0 := by
  ext v; exact mem_jointRadical_iff.mp (v ⟨0, hd⟩).2 ⟨0, hd⟩ (fun r ↦ (v r : V)) rfl

theorem isBinaryDirectSum_jointRadical_of_isCompl (Θ : (Fin d → V) →ₘₗ[k] T) {W : Submodule k V}
    (hW : IsCompl (jointRadical Θ) W) : IsBinaryDirectSum Θ (jointRadical Θ) W :=
  ⟨hW, fun v ⟨i, _, hvi, _⟩ ↦ mem_jointRadical_iff.mp hvi i v rfl⟩

theorem quotientJointRadical_comp_quotientEquivOfIsCompl_symm (Θ : (Fin d → V) →ₘₗ[k] T)
    {W : Submodule k V} (hW : IsCompl (jointRadical Θ) W) :
    (quotientJointRadical Θ).compLinearMap
        (fun _ ↦ ((jointRadical Θ).quotientEquivOfIsCompl W hW).symm.toLinearMap) =
      restrictSubmodule Θ W := by ext w; simp

theorem isJointNondegenerate_restrictSubmodule_of_isCompl_jointRadical (Θ : (Fin d → V) →ₘₗ[k] T)
    {W : Submodule k V} (hW : IsCompl (jointRadical Θ) W) :
    IsJointNondegenerate (restrictSubmodule Θ W) := by
  rw [← quotientJointRadical_comp_quotientEquivOfIsCompl_symm Θ hW,
    isJointNondegenerate_compLinearMap_equiv]
  exact isJointNondegenerate_quotientJointRadical Θ

end RadicalSplittingRing

section RadicalSplittingField

variable {k V T : Type*} {d : ℕ} [Field k] [AddCommGroup V] [Module k V]
  [AddCommMonoid T] [Module k T]

/-- Over a field `k` (`1 ≤ d`), every `d`-linear map `Θ` admits a complement `W` to
`jointRadical Θ` splitting `Θ` into `0` on `jointRadical Θ` and a jointly nondegenerate map on `W`
isomorphic to `quotientJointRadical Θ`. -/
theorem exists_isCompl_jointRadical_splitting (hd : 1 ≤ d) (Θ : (Fin d → V) →ₘₗ[k] T) :
    ∃ W : Submodule k V,
      IsCompl (jointRadical Θ) W ∧
        IsBinaryDirectSum Θ (jointRadical Θ) W ∧
        restrictSubmodule Θ (jointRadical Θ) = 0 ∧
        IsJointNondegenerate (restrictSubmodule Θ W) ∧
        ∃ e : W ≃ₗ[k] V ⧸ jointRadical Θ,
          (quotientJointRadical Θ).compLinearMap (fun _ ↦ e.toLinearMap) =
            restrictSubmodule Θ W := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (jointRadical Θ)
  exact ⟨W, hW, isBinaryDirectSum_jointRadical_of_isCompl Θ hW, restrictSubmodule_jointRadical hd Θ,
    isJointNondegenerate_restrictSubmodule_of_isCompl_jointRadical Θ hW,
    ((jointRadical Θ).quotientEquivOfIsCompl W hW).symm,
    quotientJointRadical_comp_quotientEquivOfIsCompl_symm Θ hW⟩

/-- **Indecomposable dichotomy over a field**: for `1 ≤ d`, an indecomposable `d`-linear map `Θ`
is either jointly nondegenerate or identically zero on a one-dimensional vector space. -/
theorem IsIndecomposable.isJointNondegenerate_or_eq_zero_and_finrank_eq_one
    {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 1 ≤ d) (hΘ : IsIndecomposable Θ) :
    IsJointNondegenerate Θ ∨ (Θ = 0 ∧ Module.finrank k V = 1) := by
  rcases eq_or_ne (jointRadical Θ) ⊥ with hbot | hne_bot
  · exact Or.inl hbot
  · rcases eq_or_ne (jointRadical Θ) ⊤ with htop | hne_top
    · right
      have hzero : Θ = 0 := by
        ext v
        exact mem_jointRadical_iff.mp (htop ▸ Submodule.mem_top : v ⟨0, hd⟩ ∈ _) ⟨0, hd⟩ v rfl
      have _ := hΘ.nontrivial
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      obtain ⟨W, hUW⟩ := Submodule.exists_isCompl (Submodule.span k {x})
      have hW_bot : W = ⊥ := by
        by_contra hW_ne
        exact hΘ.not_isDecomposable ⟨Submodule.span k {x}, W,
          Submodule.nontrivial_iff_ne_bot.mpr (Submodule.span_singleton_eq_bot.not.mpr hx),
          Submodule.nontrivial_iff_ne_bot.mpr hW_ne, ⟨hUW, fun _ _ ↦ by simp [hzero]⟩⟩
      exact ⟨hzero,
        (finrank_eq_one_iff_of_ne_zero x hx).mpr (by simpa [hW_bot] using hUW.sup_eq_top)⟩
    · exfalso
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl (jointRadical Θ)
      have hW_ne : W ≠ ⊥ := fun hbot' ↦ hne_top (by simpa [hbot'] using hW.sup_eq_top)
      exact hΘ.not_isDecomposable ⟨jointRadical Θ, W, Submodule.nontrivial_iff_ne_bot.mpr hne_bot,
        Submodule.nontrivial_iff_ne_bot.mpr hW_ne, isBinaryDirectSum_jointRadical_of_isCompl Θ hW⟩

end RadicalSplittingField

/-! ### 3. Joint nondegeneracy of direct sums and summand center algebras -/

section DirectSumNondegenerate

variable {k V T : Type*} {d : ℕ} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [AddCommMonoid T] [Module k T]

/-- For `2 ≤ d`, `outerDirectSum Δ Θ` is jointly nondegenerate iff both `Δ` and `Θ` are. -/
theorem isJointNondegenerate_outerDirectSum {U W : Type*} [AddCommMonoid U] [Module k U]
    [AddCommMonoid W] [Module k W] (hd : 2 ≤ d) (Δ : (Fin d → U) →ₘₗ[k] T)
    (Θ : (Fin d → W) →ₘₗ[k] T) :
    IsJointNondegenerate (outerDirectSum Δ Θ) ↔
      IsJointNondegenerate Δ ∧ IsJointNondegenerate Θ := by
  refine ⟨fun h ↦ ⟨isJointNondegenerate_iff.mpr fun u hu ↦
      congrArg Prod.fst <| isJointNondegenerate_iff.mp h (u, (0 : W)) fun i m ↦ by
        rw [outerDirectSum_apply, Function.comp_update Prod.fst m i (u, 0), hu i _,
          Θ.map_coord_zero i (by simp), add_zero],
      isJointNondegenerate_iff.mpr fun w hw ↦
        congrArg Prod.snd <| isJointNondegenerate_iff.mp h ((0 : U), w) fun i m ↦ by
          rw [outerDirectSum_apply, Δ.map_coord_zero i (by simp),
            Function.comp_update Prod.snd m i (0, w), hw i _, zero_add]⟩,
    fun ⟨hΔ, hΘ⟩ ↦ isJointNondegenerate_iff.mpr fun x hx ↦ Prod.ext
      (isJointNondegenerate_iff.mp hΔ x.1 fun i u ↦ by
        obtain ⟨j, hji⟩ := exists_ne_of_two_le hd i
        have heval := hx i (fun r ↦ (u r, 0))
        rwa [outerDirectSum_apply, Function.comp_update Prod.fst _ i x,
          Θ.map_coord_zero j (by simp [hji]), add_zero] at heval)
      (isJointNondegenerate_iff.mp hΘ x.2 fun i w ↦ by
        obtain ⟨j, hji⟩ := exists_ne_of_two_le hd i
        have heval := hx i (fun r ↦ (0, w r))
        rwa [outerDirectSum_apply, Δ.map_coord_zero j (by simp [hji]),
          Function.comp_update Prod.snd _ i x, zero_add] at heval)⟩

/-- For `2 ≤ d` and finite `ι`, `piDirectSum V Θ` is jointly nondegenerate iff each `Θ i` is. -/
theorem isJointNondegenerate_piDirectSum {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (hd : 2 ≤ d)
    (Θ : ∀ i, (Fin d → V i) →ₘₗ[k] T) :
    IsJointNondegenerate (piDirectSum V Θ) ↔ ∀ i, IsJointNondegenerate (Θ i) := by
  classical
  refine ⟨fun h i ↦ isJointNondegenerate_iff.mpr fun u hu ↦ ?_,
    fun h ↦ isJointNondegenerate_iff.mpr fun x hx ↦ funext fun i ↦ ?_⟩
  · have hsingle : Pi.single i u = 0 := isJointNondegenerate_iff.mp h (Pi.single i u) fun r m ↦ by
      rw [piDirectSum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · rw [fun_comp_update (fun y : ∀ l, V l ↦ y j) m r (Pi.single j u)]; simp [hu r _]
      · exact (Θ j).map_coord_zero r (by simp [Pi.single_eq_of_ne hji])
    simpa using congrFun hsingle i
  · refine isJointNondegenerate_iff.mp (h i) (x i) fun r w ↦ ?_
    obtain ⟨s, hsr⟩ := exists_ne_of_two_le hd r
    have heval := hx r (fun t ↦ Pi.single i (w t))
    rw [piDirectSum_apply, Finset.sum_eq_single i] at heval
    · rw [fun_comp_update (fun y : ∀ l, V l ↦ y i) _ r x] at heval; simpa using heval
    · exact fun j _ hji ↦ (Θ j).map_coord_zero s (by simp [hsr, Pi.single_eq_of_ne hji])
    · simp

theorem IsBinaryDirectSum.isJointNondegenerate_restrictSubmodule_left
    {Θ : (Fin d → V) →ₘₗ[k] T} {U W : Submodule k V} (hUW : IsBinaryDirectSum Θ U W)
    (hnd : IsJointNondegenerate Θ) : IsJointNondegenerate (restrictSubmodule Θ U) := by
  rw [isJointNondegenerate_iff]
  intro u hu
  ext
  refine isJointNondegenerate_iff.mp hnd (u : V) fun i v ↦ ?_
  obtain ⟨u₀, w₀, hu₀, hw₀, hsum₀⟩ := exists_split_of_sup_eq_top hUW.1.sup_eq_top v
  let u' : Fin d → V := Function.update u₀ i (u : V)
  let w' : Fin d → V := Function.update w₀ i 0
  have hsum : u' + w' = Function.update v i (u : V) := by
    ext r; rcases eq_or_ne r i with rfl | hri <;>
      [simp [u', w']; simpa [u', w', hri] using congrFun hsum₀ r]
  rw [← hsum, Θ.map_add_univ u' w', Finset.sum_eq_single Finset.univ]
  · simp only [Finset.piecewise_univ]
    have hu_sub : u' = fun r ↦ ((Function.update (fun t ↦ (⟨u₀ t, hu₀ t⟩ : U)) i u r) : V) := by
      ext r; rcases eq_or_ne r i with rfl | hri <;> simp [u', *]
    rw [hu_sub]; exact hu i _
  · intro s _ hs
    obtain ⟨j, hj⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hs)
    rcases eq_or_ne j i with rfl | hji
    · exact Θ.map_coord_zero j (by simp [w', hj])
    · refine hUW.2 _ ⟨i, j, by by_cases hi : i ∈ s <;> simp [u', w', hi, u.2], ?_⟩
      simp [w', hj, hji, hw₀ j]
  · simp

theorem IsOrthogonalSplitting.isJointNondegenerate_restrictSubmodule
    {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*} {W : ι → Submodule k V}
    (hW : IsOrthogonalSplitting Θ W) (hnd : IsJointNondegenerate Θ) (i : ι) :
    IsJointNondegenerate (restrictSubmodule Θ (W i)) :=
  (hW.isBinaryDirectSum_iSup_ne i).isJointNondegenerate_restrictSubmodule_left hnd

end DirectSumNondegenerate

section SummandCenters

variable {k V T : Type*} {d : ℕ} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup T] [Module k T]

/-- Canonical projection `V →ₗ[k] V` onto `W i` along `⨆ j ≠ i, W j`. -/
noncomputable def IsOrthogonalSplitting.projection {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (i : ι) : Module.End k V :=
  (W i).projection (⨆ (j : ι) (_ : j ≠ i), W j) (hW.isBinaryDirectSum_iSup_ne i).1

theorem IsOrthogonalSplitting.projection_apply_of_mem {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) {i : ι} {x : V} (hx : x ∈ W i) :
    hW.projection i x = x := Submodule.projection_apply_of_mem_left _ hx

theorem IsOrthogonalSplitting.projection_apply_of_mem_ne {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) {i j : ι} (hij : j ≠ i) {x : V}
    (hx : x ∈ W j) : hW.projection i x = 0 :=
  Submodule.projection_apply_of_mem_right _ (le_iSup₂_of_le (a := W j) j hij le_rfl hx)

@[simp] theorem IsOrthogonalSplitting.range_projection {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (i : ι) :
    LinearMap.range (hW.projection i) = W i := Submodule.range_projection _

@[simp] theorem IsOrthogonalSplitting.ker_projection {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (i : ι) :
    LinearMap.ker (hW.projection i) = ⨆ (j : ι) (_ : j ≠ i), W j := Submodule.ker_projection _

private theorem IsOrthogonalSplitting.sum_projection_eq_id {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    [Fintype ι] {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) :
    ∑ i : ι, hW.projection i = 1 := by
  have hker : ⊤ ≤ LinearMap.ker ((∑ i : ι, hW.projection i) - LinearMap.id) := by
    rw [← hW.iSup_eq_top]
    refine iSup_le fun j x hx ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply,
      Finset.sum_eq_single j (fun i _ hij ↦ hW.projection_apply_of_mem_ne hij.symm hx) (by simp),
      hW.projection_apply_of_mem hx, sub_self]
  ext x
  simpa [sub_eq_zero] using LinearMap.mem_ker.mp (hker Submodule.mem_top)

/-- For `2 ≤ d` and finite `ι`, an orthogonal splitting `IsOrthogonalSplitting Θ W` is jointly
nondegenerate iff every summand `restrictSubmodule Θ (W i)` is jointly nondegenerate. -/
theorem IsOrthogonalSplitting.isJointNondegenerate_iff {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    [Finite ι] {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (hd : 2 ≤ d) :
    IsJointNondegenerate Θ ↔ ∀ i, IsJointNondegenerate (restrictSubmodule Θ (W i)) := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun hnd i ↦ hW.isJointNondegenerate_restrictSubmodule hnd i, fun hnd ↦ ?_⟩
  rw [Papers.arxiv_2110_07915.isJointNondegenerate_iff]
  intro u hu
  let p (i : ι) : V →ₗ[k] W i :=
    (W i).projectionOnto (⨆ (j : ι) (_ : j ≠ i), W j) (hW.isBinaryDirectSum_iSup_ne i).1
  have hu_eq : u = ∑ j : ι, (p j u : V) :=
    (DFunLike.congr_fun hW.sum_projection_eq_id u).symm.trans (by simp [LinearMap.sum_apply]; rfl)
  have hpi_zero (i : ι) : p i u = 0 := by
    refine Papers.arxiv_2110_07915.isJointNondegenerate_iff.mp (hnd i) (p i u) fun r w ↦ ?_
    obtain ⟨s, hsr⟩ := exists_ne_of_two_le hd r
    have heval := hu r (fun t ↦ (w t : V))
    rw [hu_eq, Θ.map_update_sum, Finset.sum_eq_single i] at heval
    · rw [restrictSubmodule_apply, fun_comp_update Subtype.val w r (p i u)]; exact heval
    · exact fun j _ hji ↦ hW.map_eq_zero_of_ne hji (by rw [Function.update_self]; exact (p j u).2)
        (by rw [Function.update_of_ne hsr]; exact (w s).2)
    · simp
  calc
    u = ∑ i : ι, (p i u : V) := hu_eq
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hpi_zero i]

theorem IsBinaryDirectSum.projection_mem_centerSubmodule {Θ : (Fin d → V) →ₘₗ[k] T}
    {U W : Submodule k V} (hUW : IsBinaryDirectSum Θ U W) :
    U.projection W hUW.1 ∈ centerSubmodule Θ := by
  rw [mem_centerSubmodule_iff]
  intro r s v
  rcases eq_or_ne r s with rfl | hrs
  · rfl
  · let p := U.projection W hUW.1
    let q := W.projection U hUW.1.symm
    have hsplit (a b : Fin d) (hab : a ≠ b) :
        Θ (Function.update v a (p (v a))) =
          Θ (Function.update (Function.update v a (p (v a))) b (p (v b))) := by
      have hvb : Function.update v a (p (v a)) b = p (v b) + q (v b) := by
        rw [Function.update_of_ne hab.symm, Submodule.projection_add_projection_eq_self hUW.1]
      have hv : Function.update v a (p (v a)) =
          Function.update (Function.update v a (p (v a))) b (p (v b) + q (v b)) := by
        rw [← hvb, Function.update_eq_self]
      have hzero : Θ (Function.update (Function.update v a (p (v a))) b (q (v b))) = 0 :=
        hUW.2 _ ⟨a, b, by simp [hab, p], by simp [q]⟩
      conv_lhs => rw [hv]
      rw [Θ.map_update_add, hzero, add_zero]
    rw [hsplit r s hrs, hsplit s r hrs.symm, Function.update_comm hrs]

/-- Central idempotent in `center Θ hd` (`3 ≤ d`) projecting onto `U` along `W`. -/
noncomputable def IsBinaryDirectSum.centerIdempotent {Θ : (Fin d → V) →ₘₗ[k] T}
    {U W : Submodule k V} (hUW : IsBinaryDirectSum Θ U W) (hd : 3 ≤ d) : center Θ hd :=
  ⟨U.projection W hUW.1, hUW.projection_mem_centerSubmodule⟩

@[simp] theorem IsBinaryDirectSum.coe_centerIdempotent {Θ : (Fin d → V) →ₘₗ[k] T}
    {U W : Submodule k V} (hUW : IsBinaryDirectSum Θ U W) (hd : 3 ≤ d) :
    ((hUW.centerIdempotent hd : center Θ hd) : Module.End k V) = U.projection W hUW.1 := rfl

theorem IsBinaryDirectSum.isIdempotentElem_centerIdempotent {Θ : (Fin d → V) →ₘₗ[k] T}
    {U W : Submodule k V} (hUW : IsBinaryDirectSum Θ U W) (hd : 3 ≤ d) :
    IsIdempotentElem (hUW.centerIdempotent hd) :=
  Subtype.ext (Submodule.isIdempotentElem_projection hUW.1)

theorem IsOrthogonalSplitting.projection_mem_centerSubmodule {Θ : (Fin d → V) →ₘₗ[k] T}
    {ι : Type*} {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (i : ι) :
    hW.projection i ∈ centerSubmodule Θ :=
  (hW.isBinaryDirectSum_iSup_ne i).projection_mem_centerSubmodule

/-- Central idempotents `ι → center Θ hd` (`3 ≤ d`) of an orthogonal splitting. -/
noncomputable def IsOrthogonalSplitting.centerIdempotent {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (hd : 3 ≤ d) (i : ι) :
    center Θ hd :=
  ⟨hW.projection i, hW.projection_mem_centerSubmodule i⟩

@[simp] theorem IsOrthogonalSplitting.coe_centerIdempotent {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (hd : 3 ≤ d) (i : ι) :
    ((hW.centerIdempotent hd i : center Θ hd) : Module.End k V) = hW.projection i := rfl

theorem IsOrthogonalSplitting.orthogonalIdempotents_centerIdempotent {Θ : (Fin d → V) →ₘₗ[k] T}
    {ι : Type*} {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (hd : 3 ≤ d) :
    OrthogonalIdempotents (hW.centerIdempotent hd) where
  idem _ := Subtype.ext (Submodule.isIdempotentElem_projection _)
  ortho _ _ hij := Subtype.ext <| LinearMap.ext fun x ↦
    hW.projection_apply_of_mem_ne hij.symm (Submodule.projection_apply_mem _ x)

/-- Over finite `ι` and `3 ≤ d`, the canonical projections form a `CompleteOrthogonalIdempotents`
family in `center Θ hd`. -/
theorem IsOrthogonalSplitting.completeOrthogonalIdempotents_centerIdempotent
    {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*} [Fintype ι] {W : ι → Submodule k V}
    (hW : IsOrthogonalSplitting Θ W) (hd : 3 ≤ d) :
    CompleteOrthogonalIdempotents (hW.centerIdempotent hd) where
  __ := hW.orthogonalIdempotents_centerIdempotent hd
  complete := Subtype.ext <| by simpa using hW.sum_projection_eq_id

theorem IsBinaryDirectSum.map_mem_of_mem_center {Θ : (Fin d → V) →ₘₗ[k] T} {U W : Submodule k V}
    (hUW : IsBinaryDirectSum Θ U W) (hd : 3 ≤ d) (hnd : IsJointNondegenerate Θ)
    {φ : Module.End k V} (hφ : φ ∈ center Θ hd) {x : V} (hx : x ∈ U) : φ x ∈ U := by
  have heq : φ (U.projection W hUW.1 x) = U.projection W hUW.1 (φ x) :=
    DFunLike.congr_fun (mul_comm_of_mem_center hd hnd hφ hUW.projection_mem_centerSubmodule) x
  rw [Submodule.projection_apply_of_mem_left hUW.1 hx] at heq
  rw [heq]; exact Submodule.projection_apply_mem hUW.1 (φ x)

theorem IsOrthogonalSplitting.map_mem_of_mem_center {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) {φ : Module.End k V} (hφ : φ ∈ center Θ hd) (i : ι) {x : V}
    (hx : x ∈ W i) : φ x ∈ W i :=
  (hW.isBinaryDirectSum_iSup_ne i).map_mem_of_mem_center hd hnd hφ hx

/-- `k`-algebra isomorphism decomposing `center Θ hd` (`3 ≤ d`, `Θ` jointly nondegenerate) into
`∀ i, center (restrictSubmodule Θ (W i)) hd`. -/
noncomputable def IsOrthogonalSplitting.centerAlgEquivPi {Θ : (Fin d → V) →ₘₗ[k] T} {ι : Type*}
    [Fintype ι] {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) :
    center Θ hd ≃ₐ[k] ∀ i, center (restrictSubmodule Θ (W i)) hd where
  toFun φ i := ⟨φ.1.restrict fun x hx ↦ hW.map_mem_of_mem_center hd hnd φ.2 i hx, by
    intro r s w
    simp only [restrictSubmodule_apply, fun_comp_update Subtype.val w]
    exact mem_center_iff.mp φ.2 r s (fun t ↦ (w t : V))⟩
  invFun ψ :=
    ⟨∑ i : ι, (W i).subtype ∘ₗ (ψ i).1 ∘ₗ
        (W i).projectionOnto (⨆ (j : ι) (_ : j ≠ i), W j) (hW.isBinaryDirectSum_iSup_ne i).1, by
      let p (i : ι) : V →ₗ[k] W i :=
        (W i).projectionOnto (⨆ (j : ι) (_ : j ≠ i), W j) (hW.isBinaryDirectSum_iSup_ne i).1
      let Φ : Module.End k V := ∑ i : ι, (W i).subtype ∘ₗ (ψ i).1 ∘ₗ p i
      have hΘ_expand (u : Fin d → V) :
          Θ u = ∑ i : ι, (restrictSubmodule Θ (W i)) (fun t ↦ p i (u t)) := by
        have hu_eq : u = ∑ i : ι, fun t ↦ (p i (u t) : V) := by
          ext t
          have hsum : (∑ i : ι, fun s ↦ (p i (u s) : V)) t = ∑ i : ι, hW.projection i (u t) := by
            simp [p]; rfl
          rw [hsum]
          simpa [LinearMap.sum_apply] using
            (DFunLike.congr_fun hW.sum_projection_eq_id (u t)).symm
        conv_lhs => rw [hu_eq]
        exact hW.map_sum (by omega) fun i t ↦ (p i (u t)).2
      have hpΦ (i : ι) (x : V) : p i (Φ x) = (ψ i).1 (p i x) := by
        dsimp only [Φ]
        rw [LinearMap.sum_apply, _root_.map_sum, Finset.sum_eq_single i _ (by simp)]
        · simp [p, Submodule.projectionOnto_apply_left]
        · exact fun j _ hji ↦ Submodule.projectionOnto_apply_of_mem_right _
            (le_iSup₂_of_le (a := W j) j hji le_rfl ((ψ j).1 (p j x)).2)
      intro r s v
      rw [hΘ_expand (Function.update v r (Φ (v r))), hΘ_expand (Function.update v s (Φ (v s)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fun_comp_update (p i) v r (Φ (v r)), hpΦ, fun_comp_update (p i) v s (Φ (v s)), hpΦ]
      exact mem_center_iff.mp (ψ i).2 r s (fun t ↦ p i (v t))⟩
  left_inv φ := Subtype.ext <| LinearMap.ext fun v ↦ by
    have hv : ∑ i : ι, hW.projection i v = v := by
      simpa [LinearMap.sum_apply] using DFunLike.congr_fun hW.sum_projection_eq_id v
    have hsum : (∑ i : ι, ((W i).subtype ∘ₗ
        (φ.1.restrict fun x hx ↦ hW.map_mem_of_mem_center hd hnd φ.2 i hx) ∘ₗ
        (W i).projectionOnto (⨆ (j : ι) (_ : j ≠ i), W j)
          (hW.isBinaryDirectSum_iSup_ne i).1) v) = ∑ i : ι, φ.1 (hW.projection i v) := rfl
    rw [LinearMap.sum_apply, hsum, ← _root_.map_sum φ.1, hv]
  right_inv ψ := funext fun j ↦ Subtype.ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [LinearMap.coe_restrict_apply, LinearMap.sum_apply, Finset.sum_eq_single j _ (by simp)]
    · simp [Submodule.projectionOnto_apply_left]
    · intro i _ hij
      have hzero : (W i).projectionOnto (⨆ (l : ι) (_ : l ≠ i), W l)
          (hW.isBinaryDirectSum_iSup_ne i).1 (x : V) = 0 :=
        Submodule.projectionOnto_apply_of_mem_right _
          (le_iSup₂_of_le (a := W j) j hij.symm le_rfl x.2)
      simp [hzero]
  map_mul' _ _ := funext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_add' _ _ := funext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
  commutes' _ := funext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext <| by
    simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem IsOrthogonalSplitting.coe_centerAlgEquivPi_apply {Θ : (Fin d → V) →ₘₗ[k] T}
    {ι : Type*} [Fintype ι] {W : ι → Submodule k V} (hW : IsOrthogonalSplitting Θ W) (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate Θ) (φ : center Θ hd) (i : ι) (x : W i) :
    (((hW.centerAlgEquivPi hd hnd φ i : center (restrictSubmodule Θ (W i)) hd) :
      Module.End k (W i)) x : V) = φ.1 x := rfl

/-- `k`-algebra isomorphism `center (outerDirectSum Δ Θ) hd ≃ₐ[k] center Δ hd × center Θ hd` for
`3 ≤ d` when `outerDirectSum Δ Θ` is jointly nondegenerate. -/
def centerOuterDirectSumAlgEquiv {U W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W]
    [Module k W] {Δ : (Fin d → U) →ₘₗ[k] T} {Θ : (Fin d → W) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate (outerDirectSum Δ Θ)) :
    center (outerDirectSum Δ Θ) hd ≃ₐ[k] center Δ hd × center Θ hd :=
  have he₁ : LinearMap.inl k U W ∘ₗ LinearMap.fst k U W ∈ center (outerDirectSum Δ Θ) hd := by
    intro r s v
    have hfst (l : Fin d) :
        Prod.fst ∘ Function.update v l ((LinearMap.inl k U W ∘ₗ LinearMap.fst k U W) (v l)) =
          Prod.fst ∘ v := by ext t; rcases eq_or_ne t l with rfl | htl <;> simp [*]
    rw [outerDirectSum_apply, outerDirectSum_apply, hfst r, hfst s,
      Θ.map_coord_zero r (by simp), Θ.map_coord_zero s (by simp)]
  have hfst0 (φ : center (outerDirectSum Δ Θ) hd) (y : W) : (φ.1 (0, y)).1 = 0 := by
    have h0 : (φ.1 (0 : U × W)).1 = 0 := by rw [LinearMap.map_zero]; rfl
    simpa [mul_apply_eq_comp] using (congrArg Prod.fst
      (DFunLike.congr_fun (mul_comm_of_mem_center hd hnd φ.2 he₁) (0, y))).symm.trans h0
  have hsnd0 (φ : center (outerDirectSum Δ Θ) hd) (x : U) : (φ.1 (x, 0)).2 = 0 := by
    simpa [mul_apply_eq_comp] using
      congrArg Prod.snd (DFunLike.congr_fun (mul_comm_of_mem_center hd hnd φ.2 he₁) (x, 0))
  { toFun φ :=
      (⟨LinearMap.fst k U W ∘ₗ φ.1 ∘ₗ LinearMap.inl k U W, fun r s u ↦ by
          have heval := mem_center_iff.mp φ.2 r s (fun t ↦ (u t, 0))
          have hfst (l : Fin d) :
              Prod.fst ∘ Function.update (fun t ↦ (u t, (0 : W))) l (φ.1 (u l, 0)) =
                Function.update u l (φ.1 (u l, 0)).1 := Function.comp_update Prod.fst _ _ _
          have hsnd (l : Fin d) :
              Θ (Prod.snd ∘ Function.update (fun t ↦ (u t, (0 : W))) l (φ.1 (u l, 0))) = 0 :=
            Θ.map_coord_zero l (by simp [hsnd0 φ (u l)])
          simpa only [outerDirectSum_apply, LinearMap.comp_apply, LinearMap.inl_apply,
            LinearMap.fst_apply, hfst, hsnd, add_zero] using heval⟩,
       ⟨LinearMap.snd k U W ∘ₗ φ.1 ∘ₗ LinearMap.inr k U W, fun r s w ↦ by
          have heval := mem_center_iff.mp φ.2 r s (fun t ↦ (0, w t))
          have hsnd (l : Fin d) :
              Prod.snd ∘ Function.update (fun t ↦ ((0 : U), w t)) l (φ.1 (0, w l)) =
                Function.update w l (φ.1 (0, w l)).2 := Function.comp_update Prod.snd _ _ _
          have hfst (l : Fin d) :
              Δ (Prod.fst ∘ Function.update (fun t ↦ ((0 : U), w t)) l (φ.1 (0, w l))) = 0 :=
            Δ.map_coord_zero l (by simp [hfst0 φ (w l)])
          simpa only [outerDirectSum_apply, LinearMap.comp_apply, LinearMap.inr_apply,
            LinearMap.snd_apply, hsnd, hfst, zero_add] using heval⟩)
    invFun ψ := ⟨ψ.1.1.prodMap ψ.2.1, fun r s v ↦ by
      simp only [outerDirectSum_apply, Function.comp_update Prod.fst, Function.comp_update Prod.snd,
        LinearMap.prodMap_apply]
      exact congrArg₂ (· + ·) (mem_center_iff.mp ψ.1.2 r s (Prod.fst ∘ v))
        (mem_center_iff.mp ψ.2.2 r s (Prod.snd ∘ v))⟩
    left_inv φ := Subtype.ext <| LinearMap.ext fun ⟨u, w⟩ ↦ by
      change ((φ.1 (u, 0)).1, (φ.1 (0, w)).2) = φ.1 (u, w)
      conv_rhs => rw [show (u, w) = (u, 0) + (0, w) by simp, map_add]
      exact Prod.ext (by simp [hfst0 φ w]) (by simp [hsnd0 φ u])
    right_inv _ := Prod.ext (Subtype.ext <| LinearMap.ext fun _ ↦ rfl)
      (Subtype.ext <| LinearMap.ext fun _ ↦ rfl)
    map_mul' φ₁ φ₂ := Prod.ext (Subtype.ext <| LinearMap.ext fun u ↦ by
        have heq : ((φ₂.1 (u, 0)).1, (0 : W)) = φ₂.1 (u, 0) := Prod.ext rfl (hsnd0 φ₂ u).symm
        simpa [mul_apply_eq_comp] using congrArg (fun p ↦ (φ₁.1 p).1) heq.symm)
      (Subtype.ext <| LinearMap.ext fun w ↦ by
        have heq : ((0 : U), (φ₂.1 (0, w)).2) = φ₂.1 (0, w) := Prod.ext (hfst0 φ₂ w).symm rfl
        simpa [mul_apply_eq_comp] using congrArg (fun p ↦ (φ₁.1 p).2) heq.symm)
    map_add' _ _ := Prod.ext (Subtype.ext <| LinearMap.ext fun _ ↦ rfl)
      (Subtype.ext <| LinearMap.ext fun _ ↦ rfl)
    commutes' _ := Prod.ext
      (Subtype.ext <| LinearMap.ext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one])
      (Subtype.ext <| LinearMap.ext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]) }

@[simp] theorem coe_centerOuterDirectSumAlgEquiv_symm_apply {U W : Type*} [AddCommGroup U]
    [Module k U] [AddCommGroup W] [Module k W] {Δ : (Fin d → U) →ₘₗ[k] T}
    {Θ : (Fin d → W) →ₘₗ[k] T} (hd : 3 ≤ d) (hnd : IsJointNondegenerate (outerDirectSum Δ Θ))
    (ψ : center Δ hd × center Θ hd) :
    (((centerOuterDirectSumAlgEquiv hd hnd).symm ψ : center (outerDirectSum Δ Θ) hd) :
      Module.End k (U × W)) = ψ.1.1.prodMap ψ.2.1 := rfl

/-- `k`-algebra isomorphism `center (piDirectSum V Θ) hd ≃ₐ[k] ∀ i, center (Θ i) hd` for `3 ≤ d`
when `piDirectSum V Θ` is jointly nondegenerate. -/
noncomputable def centerPiDirectSumAlgEquiv {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {Θ : ∀ i, (Fin d → V i) →ₘₗ[k] T}
    (hd : 3 ≤ d) (hnd : IsJointNondegenerate (piDirectSum V Θ)) :
    center (piDirectSum V Θ) hd ≃ₐ[k] ∀ i, center (Θ i) hd := by
  let incl : (∀ i, center (Θ i) hd) →ₐ[k] center (piDirectSum V Θ) hd :=
    { toFun ψ := ⟨LinearMap.pi fun i ↦ (ψ i).1 ∘ₗ LinearMap.proj i, by
        intro r s v
        simp only [piDirectSum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hupd (l : Fin d) :
            (fun t ↦ Function.update v l ((LinearMap.pi fun j ↦ (ψ j).1 ∘ₗ LinearMap.proj j)
              (v l)) t i) = Function.update (fun t ↦ v t i) l ((ψ i).1 (v l i)) := by
          ext t; rcases eq_or_ne t l with rfl | htl <;> simp [*]
        rw [hupd r, hupd s]
        exact mem_center_iff.mp (ψ i).2 r s (fun t ↦ v t i)⟩
      map_one' := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
      map_mul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
      map_zero' := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
      map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
      commutes' _ := Subtype.ext <| LinearMap.ext fun _ ↦ funext fun _ ↦ by
        simp [Algebra.algebraMap_eq_smul_one] }
  have hbij : Function.Bijective incl := by
    classical
    refine ⟨fun ψ₁ ψ₂ h ↦ funext fun i ↦ Subtype.ext <| LinearMap.ext fun x ↦ ?_, fun φ ↦ ?_⟩
    · simpa [incl] using congrFun (DFunLike.congr_fun (congrArg Subtype.val h) (Pi.single i x)) i
    · have he_mem (i : ι) :
          LinearMap.single k V i ∘ₗ LinearMap.proj i ∈ center (piDirectSum V Θ) hd := by
        intro r s v
        simp only [piDirectSum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases eq_or_ne j i with rfl | hji
        · have hupd (l : Fin d) :
              (fun t ↦ Function.update v l
                ((LinearMap.single k V j ∘ₗ LinearMap.proj j) (v l)) t j) = fun t ↦ v t j := by
            ext t; rcases eq_or_ne t l with rfl | htl <;> simp [*]
          rw [hupd r, hupd s]
        · rw [(Θ j).map_coord_zero r (by simp [Pi.single_eq_of_ne hji]),
            (Θ j).map_coord_zero s (by simp [Pi.single_eq_of_ne hji])]
      have hφ_off {i j : ι} (hji : j ≠ i) (x : V i) : φ.1 (Pi.single i x) j = 0 := by
        have hc := mul_comm_of_mem_center hd hnd φ.2 (he_mem i)
        simpa [Pi.single_eq_of_ne hji] using congrFun (DFunLike.congr_fun hc (Pi.single i x)) j
      let ψ (i : ι) : center (Θ i) hd :=
        ⟨LinearMap.proj i ∘ₗ φ.1 ∘ₗ LinearMap.single k V i, fun r s u ↦ by
          have heval := mem_center_iff.mp φ.2 r s (fun t ↦ Pi.single i (u t))
          rw [piDirectSum_apply, piDirectSum_apply,
            Finset.sum_eq_single i (fun j _ hji ↦ (Θ j).map_coord_zero r
              (by simp [hφ_off hji])) (by simp),
            Finset.sum_eq_single i (fun j _ hji ↦ (Θ j).map_coord_zero s
              (by simp [hφ_off hji])) (by simp)] at heval
          have hupd (l : Fin d) :
              (fun t ↦ Function.update (fun q ↦ Pi.single i (u q)) l
                (φ.1 (Pi.single i (u l))) t i) =
                Function.update u l (φ.1 (Pi.single i (u l)) i) := by
            ext t; rcases eq_or_ne t l with rfl | htl <;> simp [*]
          simpa only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.proj_apply,
            hupd] using heval⟩
      refine ⟨ψ, Subtype.ext <| LinearMap.ext fun v ↦ funext fun j ↦ ?_⟩
      change (ψ j).1 (v j) = φ.1 v j
      conv_rhs => rw [← Finset.univ_sum_single v, _root_.map_sum, Finset.sum_apply,
        Finset.sum_eq_single j (fun i _ hij ↦ hφ_off hij.symm (v i)) (by simp)]
      rfl
  exact (AlgEquiv.ofBijective incl hbij).symm

@[simp] theorem coe_centerPiDirectSumAlgEquiv_symm_apply {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {Θ : ∀ i, (Fin d → V i) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hnd : IsJointNondegenerate (piDirectSum V Θ)) (ψ : ∀ i, center (Θ i) hd)
    (v : ∀ i, V i) (i : ι) :
    (((centerPiDirectSumAlgEquiv hd hnd).symm ψ : center (piDirectSum V Θ) hd) :
      Module.End k (∀ j, V j)) v i = (ψ i : Module.End k (V i)) (v i) := rfl

@[simp] theorem coe_centerPiDirectSumAlgEquiv_apply {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {Θ : ∀ i, (Fin d → V i) →ₘₗ[k] T}
    (hd : 3 ≤ d) (hnd : IsJointNondegenerate (piDirectSum V Θ))
    (φ : center (piDirectSum V Θ) hd) (v : ∀ i, V i) (i : ι) :
    ((centerPiDirectSumAlgEquiv hd hnd φ i : center (Θ i) hd) : Module.End k (V i)) (v i) =
      (φ : Module.End k (∀ j, V j)) v i := by
  conv_rhs => rw [← (centerPiDirectSumAlgEquiv hd hnd).symm_apply_apply φ]
  rfl

end SummandCenters

end Papers.arxiv_2110_07915

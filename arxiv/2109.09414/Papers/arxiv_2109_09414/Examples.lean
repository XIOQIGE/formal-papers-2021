module

/- Source paper attribution (adapted work):
   Adapted from: Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić,
   and Svetlana Zhilina, "What does Birkhoff-James orthogonality know about the norm?",
   arXiv:2109.09414 (2021-09-20), https://arxiv.org/abs/2109.09414.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint. No endorsement by the original authors is implied. -/

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2109_09414.DiOrthograph

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Examples and Remarks on Birkhoff–James Di-Orthographs

This module formalizes the remaining examples and remarks in Section 4 of
Arambašić–Guterman–Kuzma–Rajić–Zhilina (*"What does Birkhoff-James orthogonality know about the
norm?"*, `arXiv:2109.09414`; two-dimensional `ℓᵖ` spaces are in
`Papers.arxiv_2109_09414.PlanarLp`):

1. **Dual anti-isomorphism**: for a smooth, strictly convex, reflexive normed space `X` over `𝕜`
   (`ℝ` or `ℂ`), `Papers.arxiv_2109_09414.diOrthographDualAntiIso` constructs
   `(diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 (StrongDual 𝕜 X)).reverse` sending `[x]` to
   `[dualityMap 𝕜 x]`, with a concrete witness on `EuclideanSpace ℝ (Fin 2)`
   (`Papers.arxiv_2109_09414.diOrthographDualAntiIsoEuclideanFinTwo`).
2. **Infinite out- and in-neighborhoods in dimension `≥ 3`**:
   `Papers.arxiv_2109_09414.infinite_outNeighborSet_diOrthograph` and
   `Papers.arxiv_2109_09414.infinite_inNeighborSet_diOrthograph`.
3. **Equal out-neighborhoods vs. shared supporting functionals**:
   `Papers.arxiv_2109_09414.exists_dualitySet_eq_of_outNeighborSet_eq` and
   `Papers.arxiv_2109_09414.exists_mem_lineDualitySet_of_outNeighborSet_eq` show that unit vectors
   (and lines) with equal out-neighborhoods share a supporting functional up to a unimodular scalar
   (i.e., in `lineDualitySet`), whereas
   `Papers.arxiv_2109_09414.exists_shared_dualitySet_and_outNeighborSet_ne_pi_fin_two` and
   `Papers.arxiv_2109_09414.exists_shared_lineDualitySet_and_outNeighborSet_ne_pi_fin_two` exhibit
   `x = (1, 1)` and `y = (1, 0)` in `(Fin 2 → ℝ, ‖·‖_∞)` showing the converse fails, and
   `Papers.arxiv_2109_09414.exists_outNeighborSet_eq_disjoint_dualitySet_pi_fin_two` exhibits
   `(1, 1/2)` and `(-1, 1/2)` showing the unimodular scalar cannot be dropped in
   `TauCeti.dualitySet`.

## Main declarations

* `Papers.arxiv_2109_09414.diOrthographDualAntiIso`,
  `Papers.arxiv_2109_09414.diOrthographDualAntiIso_mk`,
  `Papers.arxiv_2109_09414.diOrthographDualAntiIsoEuclideanFinTwo`: dual di-orthograph
  anti-isomorphism, evaluation on projective points, and `EuclideanSpace ℝ (Fin 2)` witness.
* `Papers.arxiv_2109_09414.infinite_outNeighborSet_diOrthograph`,
  `Papers.arxiv_2109_09414.infinite_inNeighborSet_diOrthograph`: infinitude of out- and
  in-neighborhoods when `3 ≤ Module.rank 𝕜 X`.
* `Papers.arxiv_2109_09414.exists_dualitySet_eq_of_outNeighborSet_eq`,
  `Papers.arxiv_2109_09414.exists_mem_lineDualitySet_of_outNeighborSet_eq`: equal
  out-neighborhoods imply a common supporting functional (up to unimodular scaling / in
  `lineDualitySet`).
* `Papers.arxiv_2109_09414.exists_shared_dualitySet_and_outNeighborSet_ne_pi_fin_two`,
  `Papers.arxiv_2109_09414.exists_shared_lineDualitySet_and_outNeighborSet_ne_pi_fin_two`:
  converse counterexample on `(Fin 2 → ℝ, ‖·‖_∞)` at `x = (1, 1)` and `y = (1, 0)`.
* `Papers.arxiv_2109_09414.exists_outNeighborSet_eq_disjoint_dualitySet_pi_fin_two`:
  unimodular-scaling sharpness witness on `(Fin 2 → ℝ, ‖·‖_∞)` at `x = (1, 1/2)` and
  `y = (-1, 1/2)`.

## Source correspondence (`BJDOG.tex`, Section 4, lines 602–635)

* Example 4.2 (lines 602–615): `Papers.arxiv_2109_09414.diOrthographDualAntiIso`,
  `Papers.arxiv_2109_09414.diOrthographDualAntiIso_mk`,
  `Papers.arxiv_2109_09414.diOrthographDualAntiIsoEuclideanFinTwo`.
* Remark 4.3 (lines 617–624): `Papers.arxiv_2109_09414.infinite_outNeighborSet_diOrthograph`,
  `Papers.arxiv_2109_09414.infinite_inNeighborSet_diOrthograph`.
* Example 4.4 (lines 626–632): `Papers.arxiv_2109_09414.exists_dualitySet_eq_of_outNeighborSet_eq`,
  `Papers.arxiv_2109_09414.exists_mem_lineDualitySet_of_outNeighborSet_eq`, and sharpness witness
  `Papers.arxiv_2109_09414.exists_outNeighborSet_eq_disjoint_dualitySet_pi_fin_two`.
* Remark 4.5 (lines 633–635):
  `Papers.arxiv_2109_09414.exists_shared_dualitySet_and_outNeighborSet_ne_pi_fin_two`,
  `Papers.arxiv_2109_09414.exists_shared_lineDualitySet_and_outNeighborSet_ne_pi_fin_two`.

## Formalization notes

Example 4.4 is formalized both at the projective-line level (`lineDualitySet`) and at the
unit-vector level up to a unimodular scalar (`exists_dualitySet_eq_of_outNeighborSet_eq`).
-/

public section

open Set
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2109_09414

open NormedSpace

/-! ### Dual Anti-Isomorphism -/

section ExampleFourTwo

/-- For a smooth, strictly convex, reflexive normed space `X` over `𝕜` (`ℝ` or `ℂ`), sending
`[x] ↦ [dualityMap 𝕜 x]` defines a digraph isomorphism
`(diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 (StrongDual 𝕜 X)).reverse`. -/
@[expose] noncomputable def diOrthographDualAntiIso (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X] [StrictConvexSpace ℝ X]
    (h_refl : Function.Surjective (inclusionInDoubleDual 𝕜 X)) :
    (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 (StrongDual 𝕜 X)).reverse := by
  have hsmooth_dual : IsSmoothNorm (StrongDual 𝕜 X) :=
    (strictConvexSpace_iff_isSmoothNorm_strongDual h_refl).mp ‹_›
  let ι : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜 (E := X)) h_refl
  have hι_apply : ∀ (x : X) (f : StrongDual 𝕜 X), ι x f = f x := fun _ _ ↦ rfl
  have hdual_dual : ∀ x : X, dualityMap 𝕜 (dualityMap 𝕜 x) = ι x := fun x ↦ by
    symm
    refine eq_dualityMap_of_mem_dualitySet (TauCeti.mem_dualitySet_iff.mpr ⟨?_, ?_⟩)
    · rw [hι_apply, dualityMap_apply_self, norm_dualityMap]
    · rw [ι.norm_map, norm_dualityMap]
  have hdual_inv : ∀ f : StrongDual 𝕜 X, dualityMap 𝕜 (ι.symm (dualityMap 𝕜 f)) = f := fun f ↦ by
    let x : X := ι.symm (dualityMap 𝕜 f)
    have hιx : ι x = dualityMap 𝕜 f := ι.apply_symm_apply (dualityMap 𝕜 f)
    have hnorm_x : ‖x‖ = ‖f‖ := by
      have := congrArg norm hιx; rwa [ι.norm_map, norm_dualityMap] at this
    symm
    refine eq_dualityMap_of_mem_dualitySet (TauCeti.mem_dualitySet_iff.mpr ⟨?_, hnorm_x.symm⟩)
    rw [← hι_apply x f, hιx, dualityMap_apply_self, hnorm_x]
  let toFun : ℙ 𝕜 X → ℙ 𝕜 (StrongDual 𝕜 X) :=
    Projectivization.lift
      (fun x ↦ Projectivization.mk 𝕜 (dualityMap 𝕜 x.1) (by
        rw [← norm_ne_zero_iff, norm_dualityMap, norm_ne_zero_iff]; exact x.2))
      (fun a b t ht ↦ by
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨star t, ?_⟩; rw [← dualityMap_smul, ← ht])
  let invFun : ℙ 𝕜 (StrongDual 𝕜 X) → ℙ 𝕜 X :=
    Projectivization.lift
      (fun f ↦ Projectivization.mk 𝕜 (ι.symm (dualityMap 𝕜 f.1)) (by
        rw [← norm_ne_zero_iff, ι.symm.norm_map, norm_dualityMap, norm_ne_zero_iff]; exact f.2))
      (fun a b t ht ↦ by
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨star t, ?_⟩; rw [← map_smul, ← dualityMap_smul, ← ht])
  have hto_mk : ∀ (x : X) (hx : x ≠ 0),
      toFun (Projectivization.mk 𝕜 x hx) =
        Projectivization.mk 𝕜 (dualityMap 𝕜 x)
          (by rw [← norm_ne_zero_iff, norm_dualityMap, norm_ne_zero_iff]; exact hx) :=
    fun _ _ ↦ rfl
  have hinv_mk : ∀ (f : StrongDual 𝕜 X) (hf : f ≠ 0),
      invFun (Projectivization.mk 𝕜 f hf) =
        Projectivization.mk 𝕜 (ι.symm (dualityMap 𝕜 f)) (by
          rw [← norm_ne_zero_iff, ι.symm.norm_map, norm_dualityMap, norm_ne_zero_iff]; exact hf) :=
    fun _ _ ↦ rfl
  let vertEquiv : ℙ 𝕜 X ≃ ℙ 𝕜 (StrongDual 𝕜 X) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun p ↦ by
        induction p using Projectivization.ind with | h x hx =>
        rw [hto_mk, hinv_mk]; congr 1; rw [hdual_dual, ι.symm_apply_apply]
      right_inv := fun q ↦ by
        induction q using Projectivization.ind with | h f hf =>
        rw [hinv_mk, hto_mk]; congr 1; exact hdual_inv f }
  refine ⟨vertEquiv, fun {p q} ↦ ?_⟩
  induction p using Projectivization.ind with | h x hx =>
  induction q using Projectivization.ind with | h y hy =>
  change (diOrthograph 𝕜 (StrongDual 𝕜 X)).Adj (toFun (Projectivization.mk 𝕜 y hy))
      (toFun (Projectivization.mk 𝕜 x hx)) ↔
    (diOrthograph 𝕜 X).Adj (Projectivization.mk 𝕜 x hx) (Projectivization.mk 𝕜 y hy)
  rw [hto_mk, hto_mk, diOrthograph_adj_mk, diOrthograph_adj_mk]
  have hL : IsBirkhoffOrthogonal 𝕜 (dualityMap 𝕜 y) (dualityMap 𝕜 x) ↔
      (dualityMap 𝕜 x) y = 0 := by
    rw [isBirkhoffOrthogonal_iff_exists_dualitySet]
    exact ⟨fun ⟨G, hG, hGx⟩ ↦ by
        rwa [eq_dualityMap_of_mem_dualitySet hG, hdual_dual, hι_apply] at hGx,
      fun hxy ↦ ⟨dualityMap 𝕜 (dualityMap 𝕜 y), dualityMap_mem_dualitySet 𝕜 _, by
        rwa [hdual_dual, hι_apply]⟩⟩
  have hR : IsBirkhoffOrthogonal 𝕜 x y ↔ (dualityMap 𝕜 x) y = 0 := by
    rw [isBirkhoffOrthogonal_iff_exists_dualitySet]
    exact ⟨fun ⟨f, hf, hfy⟩ ↦ (eq_dualityMap_of_mem_dualitySet hf) ▸ hfy,
      fun hxy ↦ ⟨dualityMap 𝕜 x, dualityMap_mem_dualitySet 𝕜 x, hxy⟩⟩
  exact hL.trans hR.symm

/-- Evaluating `diOrthographDualAntiIso` on a projective point `Projectivization.mk 𝕜 x hx`. -/
@[simp]
theorem diOrthographDualAntiIso_mk (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X] [StrictConvexSpace ℝ X]
    (h_refl : Function.Surjective (inclusionInDoubleDual 𝕜 X)) {x : X} (hx : x ≠ 0) :
    diOrthographDualAntiIso 𝕜 X h_refl (Projectivization.mk 𝕜 x hx) =
      Projectivization.mk 𝕜 (dualityMap 𝕜 x)
        (by rw [← norm_ne_zero_iff, norm_dualityMap, norm_ne_zero_iff]; exact hx) :=
  rfl

/-- Concrete dual anti-isomorphism witness on the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def diOrthographDualAntiIsoEuclideanFinTwo :
    (diOrthograph ℝ (EuclideanSpace ℝ (Fin 2))).Iso
      (diOrthograph ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))).reverse := by
  have : UniformConvexSpace (EuclideanSpace ℝ (Fin 2)) := InnerProductSpace.toUniformConvexSpace
  have : StrictConvexSpace ℝ (EuclideanSpace ℝ (Fin 2)) := UniformConvexSpace.toStrictConvexSpace
  exact diOrthographDualAntiIso ℝ (EuclideanSpace ℝ (Fin 2)) (fun F ↦ by
    have hinj :
        Function.Injective (inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap :=
      (inclusionInDoubleDualLi ℝ (E := EuclideanSpace ℝ (Fin 2))).injective
    have hfin : Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [ContinuousLinearMap.dual_finrank_eq, ContinuousLinearMap.dual_finrank_eq]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).mp hinj F)

end ExampleFourTwo

/-! ### Infinite Out- and In-Neighborhoods in Dimension `≥ 3` -/

section RemarkFourThree

private lemma exists_three_linearIndependent_of_rank_ge_three {𝕜 X : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (hrank : 3 ≤ Module.rank 𝕜 X) {x₀ : X} (hx₀ : x₀ ≠ 0) :
    ∃ v₁ v₂ : X, ∀ a b c : 𝕜, a • x₀ + b • v₁ + c • v₂ = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  have hv₁_ex : ∃ v₁ : X, v₁ ∉ Submodule.span 𝕜 ({x₀} : Set X) := by
    by_contra hall; push Not at hall
    have hr1 : Module.rank 𝕜 X ≤ 1 := by
      have htop : (⊤ : Submodule 𝕜 X) ≤ Submodule.span 𝕜 (({x₀} : Finset X) : Set X) :=
        fun w _ ↦ by simpa using hall w
      have := (Submodule.rank_mono htop).trans (rank_span_finset_le {x₀})
      rw [rank_top] at this; exact this.trans (by simp)
    have : (3 : Cardinal) ≤ 1 := hrank.trans hr1; norm_num at this
  obtain ⟨v₁, hv₁⟩ := hv₁_ex
  have hv₂_ex : ∃ v₂ : X, v₂ ∉ Submodule.span 𝕜 ({x₀, v₁} : Set X) := by
    by_contra hall; push Not at hall
    have hr2 : Module.rank 𝕜 X ≤ 2 := by
      have htop : (⊤ : Submodule 𝕜 X) ≤ Submodule.span 𝕜 (({x₀, v₁} : Finset X) : Set X) :=
        fun w _ ↦ by simpa using hall w
      have := (Submodule.rank_mono htop).trans (rank_span_finset_le {x₀, v₁})
      rw [rank_top] at this
      exact this.trans (by exact_mod_cast (Finset.card_le_two : ({x₀, v₁} : Finset X).card ≤ 2))
    have : (3 : Cardinal) ≤ 2 := hrank.trans hr2; norm_num at this
  obtain ⟨v₂, hv₂⟩ := hv₂_ex
  refine ⟨v₁, v₂, fun a b c habc ↦ ?_⟩
  have hc : c = 0 := by
    by_contra hc_ne; apply hv₂
    have hv₂_eq : v₂ = (-(c⁻¹ * a)) • x₀ + (-(c⁻¹ * b)) • v₁ := by
      have h1 : c • v₂ = -(a • x₀ + b • v₁) := eq_neg_of_add_eq_zero_right habc
      simpa [smul_add, smul_smul, inv_mul_cancel₀ hc_ne, smul_neg, neg_smul, add_comm] using
        congrArg (fun z : X ↦ c⁻¹ • z) h1
    rw [hv₂_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  subst hc; rw [zero_smul, add_zero] at habc
  have hb : b = 0 := by
    by_contra hb_ne; apply hv₁
    have h1 : b • v₁ = -(a • x₀) := eq_neg_of_add_eq_zero_right habc
    have hv₁_eq : v₁ = (-(b⁻¹ * a)) • x₀ := by
      simpa [smul_smul, inv_mul_cancel₀ hb_ne, smul_neg, neg_smul] using
        congrArg (fun z : X ↦ b⁻¹ • z) h1
    rw [hv₁_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  subst hb; rw [zero_smul, add_zero] at habc
  exact ⟨(smul_eq_zero.mp habc).resolve_right hx₀, rfl, rfl⟩

/-- In a normed space `X` over `𝕜` (`ℝ` or `ℂ`) with `3 ≤ Module.rank 𝕜 X`, every projective
line `x : ℙ 𝕜 X` has infinitely many out-neighbors in `diOrthograph 𝕜 X`. -/
theorem infinite_outNeighborSet_diOrthograph {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hrank : 3 ≤ Module.rank 𝕜 X) (x : ℙ 𝕜 X) :
    ((diOrthograph 𝕜 X).outNeighborSet x).Infinite := by
  obtain ⟨f, hf_mem⟩ := TauCeti.dualitySet_nonempty 𝕜 x.rep
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hfx := (TauCeti.mem_dualitySet_iff.mp hf_mem).1
    simp only [h0, zero_apply] at hfx
    exact x.rep_ne_zero (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hfx.symm)))
  obtain ⟨w₀, hw₀⟩ := DFunLike.exists_ne (f := f) (g := 0) hf_ne
  let u₀ : X := (f w₀)⁻¹ • w₀
  have hu₀_ne : u₀ ≠ 0 := smul_ne_zero (inv_ne_zero hw₀) (fun h ↦ hw₀ (by simp [h]))
  have hfu₀ : f u₀ = 1 := by
    change f ((f w₀)⁻¹ • w₀) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
  obtain ⟨u₁, u₂, hli3⟩ := exists_three_linearIndependent_of_rank_ge_three hrank hu₀_ne
  let v₁ : X := u₁ - f u₁ • u₀
  let v₂ : X := u₂ - f u₂ • u₀
  have hfv₁ : f v₁ = 0 := by simp [v₁, map_sub, map_smul, hfu₀]
  have hfv₂ : f v₂ = 0 := by simp [v₂, map_sub, map_smul, hfu₀]
  have hli2 : ∀ a b : 𝕜, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have h3 : (-(a * f u₁ + b * f u₂)) • u₀ + a • u₁ + b • u₂ = 0 := by
      have hcomm : (-(a * f u₁ + b * f u₂)) • u₀ + a • u₁ + b • u₂ =
          a • (u₁ - f u₁ • u₀) + b • (u₂ - f u₂ • u₀) := by module
      exact hcomm.trans hab
    have h := hli3 _ a b h3
    exact ⟨h.2.1, h.2.2⟩
  let g : 𝕜 → ℙ 𝕜 X := fun c ↦
    Projectivization.mk 𝕜 (v₁ + c • v₂) fun h0 ↦ one_ne_zero (hli2 1 c (by simpa using h0)).1
  have hg_inj : Function.Injective g := fun c₁ c₂ h ↦ by
    rw [Projectivization.mk_eq_mk_iff'] at h
    rcases h with ⟨a, ha⟩
    have hdiff : (a - 1) • v₁ + (a * c₂ - c₁) • v₂ = 0 := by
      rw [sub_smul, one_smul, sub_smul, ← smul_smul]
      have ha' : a • v₁ + a • c₂ • v₂ = v₁ + c₁ • v₂ := by simpa [smul_add] using ha
      calc a • v₁ - v₁ + (a • c₂ • v₂ - c₁ • v₂)
        _ = (a • v₁ + a • c₂ • v₂) - (v₁ + c₁ • v₂) := by abel
        _ = 0 := sub_eq_zero.mpr ha'
    obtain ⟨ha1, hac⟩ := hli2 (a - 1) (a * c₂ - c₁) hdiff
    have ha_eq : a = 1 := sub_eq_zero.mp ha1
    rw [ha_eq, one_mul, sub_eq_zero] at hac; exact hac.symm
  refine (Set.infinite_range_of_injective hg_inj).mono ?_
  rintro _ ⟨c, rfl⟩
  rw [Digraph.mem_outNeighborSet_iff, ← x.mk_rep, diOrthograph_adj_mk,
    isBirkhoffOrthogonal_iff_exists_dualitySet]
  exact ⟨f, hf_mem, by rw [map_add, map_smul, smul_eq_mul, hfv₁, hfv₂, mul_zero, add_zero]⟩

private lemma exists_unit_birkhoffOrthogonal_in_span_two {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x₀ w : X} (hx₀ : x₀ ≠ 0)
    (hli2 : ∀ a b : 𝕜, a • x₀ + b • w = 0 → a = 0 ∧ b = 0) :
    ∃ y : X, y ≠ 0 ∧ IsBirkhoffOrthogonal 𝕜 y x₀ ∧
      ∃ a b : 𝕜, b ≠ 0 ∧ y = a • x₀ + b • w := by
  let M : Submodule 𝕜 X := Submodule.span 𝕜 ({x₀, w} : Set X)
  let _ : NormedSpace ℝ M := NormedSpace.restrictScalars ℝ 𝕜 M
  let xM : M := ⟨x₀, Submodule.subset_span (by simp)⟩
  let wM : M := ⟨w, Submodule.subset_span (by simp)⟩
  let F : 𝕜 × 𝕜 →ₗ[𝕜] M :=
    { toFun := fun q ↦ q.1 • xM + q.2 • wM
      map_add' := fun q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul]; rfl }
  have hF_inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro ⟨a, b⟩ hab; obtain ⟨ha, hb⟩ := hli2 a b (congrArg Subtype.val hab); ext <;> simp [ha, hb]
  have hF_surj : Function.Surjective F := fun ⟨m, hm⟩ ↦ by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm; exact ⟨(a, b), Subtype.ext hab⟩
  let e : (𝕜 × 𝕜) ≃ₗ[𝕜] M := LinearEquiv.ofBijective F ⟨hF_inj, hF_surj⟩
  have _ : FiniteDimensional 𝕜 M := e.finiteDimensional
  have _ : FiniteDimensional ℝ M := (e.restrictScalars ℝ).finiteDimensional
  let f₀ : M →ₗ[𝕜] 𝕜 := (LinearMap.snd 𝕜 𝕜 𝕜).comp e.symm.toLinearMap
  let f : StrongDual 𝕜 M := ⟨f₀, f₀.continuous_of_finiteDimensional⟩
  have hxM_eq : xM = e (1, 0) := by change xM = F (1, 0); simp [F]
  have hwM_eq : wM = e (0, 1) := by change wM = F (0, 1); simp [F]
  have hfxM : f xM = 0 := by
    rw [hxM_eq]; change (LinearMap.snd 𝕜 𝕜 𝕜) (e.symm (e (1, 0))) = 0; simp
  have hfwM : f wM = 1 := by
    rw [hwM_eq]; change (LinearMap.snd 𝕜 𝕜 𝕜) (e.symm (e (0, 1))) = 1; simp
  have hf_ne : f ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hfwM, h0, zero_apply])
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hne_sp : (Metric.sphere (0 : M) 1).Nonempty := by
    have hxM_ne : xM ≠ 0 := fun h0 ↦ hx₀ (congrArg Subtype.val h0)
    refine ⟨((‖xM‖⁻¹ : ℝ) : 𝕜) • xM, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg xM)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxM_ne)]
  obtain ⟨yM, hyM_mem, hyM_max⟩ := (isCompact_sphere (0 : M) 1).exists_isMaxOn hne_sp
    (by fun_prop : Continuous fun z : M ↦ ‖f z‖).continuousOn
  have hyM_norm : ‖yM‖ = 1 := mem_sphere_zero_iff_norm.mp hyM_mem
  have hyM_ne : yM ≠ 0 := norm_ne_zero_iff.mp (by rw [hyM_norm]; exact one_ne_zero)
  have hfyM_eq : ‖f yM‖ = ‖f‖ := by
    refine le_antisymm (by simpa [hyM_norm] using f.le_opNorm yM) ?_
    refine f.opNorm_le_bound (norm_nonneg (f yM)) fun z ↦ ?_
    by_cases hz : z = 0
    · simp [hz]
    · have hz_sp : ((‖z‖⁻¹ : ℝ) : 𝕜) • z ∈ Metric.sphere (0 : M) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      have hle := isMaxOn_iff.mp hyM_max _ hz_sp
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
        at hle
      exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).mp hle |>.trans_eq (mul_comm _ _)
  have hy_orth : IsBirkhoffOrthogonal 𝕜 (yM : X) x₀ := by
    rw [isBirkhoffOrthogonal_def]; intro t
    have hle : ‖f‖ ≤ ‖f‖ * ‖yM + t • xM‖ := by
      calc ‖f‖ = ‖f yM‖ := hfyM_eq.symm
        _ = ‖f (yM + t • xM)‖ := by rw [map_add, map_smul, smul_eq_mul, hfxM, mul_zero, add_zero]
        _ ≤ ‖f‖ * ‖yM + t • xM‖ := f.le_opNorm _
    have h1 : 1 ≤ ‖yM + t • xM‖ := le_of_mul_le_mul_left (by simpa using hle) hf_pos
    calc ‖(yM : X)‖ = 1 := hyM_norm
      _ ≤ ‖yM + t • xM‖ := h1
      _ = ‖(yM : X) + t • x₀‖ := rfl
  obtain ⟨⟨a, b⟩, hab⟩ := e.surjective yM
  have hb_ne : b ≠ 0 := by
    rintro rfl
    have hy_x : yM = a • xM := by
      have : e (a, 0) = a • xM := by change F (a, 0) = a • xM; simp [F]
      exact hab.symm.trans this
    rw [hy_x, map_smul, smul_eq_mul, hfxM, mul_zero, norm_zero] at hfyM_eq
    exact hf_pos.ne' hfyM_eq.symm
  exact ⟨yM.1, fun h0 ↦ hyM_ne (Subtype.ext h0), hy_orth, a, b, hb_ne,
    by simpa [e, F, xM, wM] using congrArg Subtype.val hab.symm⟩

/-- In a normed space `X` over `𝕜` (`ℝ` or `ℂ`) with `3 ≤ Module.rank 𝕜 X`, every projective
line `x : ℙ 𝕜 X` has infinitely many in-neighbors in `diOrthograph 𝕜 X`. -/
theorem infinite_inNeighborSet_diOrthograph {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hrank : 3 ≤ Module.rank 𝕜 X) (x : ℙ 𝕜 X) :
    ((diOrthograph 𝕜 X).inNeighborSet x).Infinite := by
  let x₀ : X := x.rep
  have hx₀ : x₀ ≠ 0 := x.rep_ne_zero
  obtain ⟨v₁, v₂, hli3⟩ := exists_three_linearIndependent_of_rank_ge_three hrank hx₀
  have hpair : ∀ c : 𝕜, ∃ y : X, y ≠ 0 ∧
      IsBirkhoffOrthogonal 𝕜 y x₀ ∧
        ∃ a b : 𝕜, b ≠ 0 ∧ y = a • x₀ + b • (v₁ + c • v₂) := fun c ↦
    exists_unit_birkhoffOrthogonal_in_span_two (𝕜 := 𝕜) (w := v₁ + c • v₂) hx₀
      fun a b hab ↦ by
        have h3 : a • x₀ + b • v₁ + (b * c) • v₂ = 0 := by
          rw [smul_add, smul_smul, ← add_assoc] at hab; exact hab
        have h := hli3 a b (b * c) h3; exact ⟨h.1, h.2.1⟩
  choose y hy_ne hy_orth a b hb_ne hy_eq using hpair
  let g : 𝕜 → ℙ 𝕜 X := fun c ↦ Projectivization.mk 𝕜 (y c) (hy_ne c)
  have hg_inj : Function.Injective g := fun c₁ c₂ h ↦ by
    rw [Projectivization.mk_eq_mk_iff'] at h
    rcases h with ⟨μ, hμ⟩
    have hlin : (μ * a c₂ - a c₁) • x₀ + (μ * b c₂ - b c₁) • v₁ +
        (μ * b c₂ * c₂ - b c₁ * c₁) • v₂ = 0 := by
      have h1 : μ • (y c₂) = y c₁ := hμ
      rw [hy_eq c₂, hy_eq c₁] at h1
      have h2 : (μ * a c₂) • x₀ + (μ * b c₂) • v₁ + (μ * b c₂ * c₂) • v₂ =
          a c₁ • x₀ + b c₁ • v₁ + (b c₁ * c₁) • v₂ := by
        simpa [smul_add, smul_smul, mul_assoc, add_assoc] using h1
      rw [sub_smul, sub_smul, sub_smul]
      calc (μ * a c₂) • x₀ - a c₁ • x₀ + ((μ * b c₂) • v₁ - b c₁ • v₁) +
            ((μ * b c₂ * c₂) • v₂ - (b c₁ * c₁) • v₂)
        _ = ((μ * a c₂) • x₀ + (μ * b c₂) • v₁ + (μ * b c₂ * c₂) • v₂) -
            (a c₁ • x₀ + b c₁ • v₁ + (b c₁ * c₁) • v₂) := by abel
        _ = 0 := sub_eq_zero.mpr h2
    obtain ⟨_, hb_eq, hc_eq⟩ := hli3 _ _ _ hlin
    have hbe : μ * b c₂ = b c₁ := sub_eq_zero.mp hb_eq
    have hce : μ * b c₂ * c₂ = b c₁ * c₁ := sub_eq_zero.mp hc_eq
    rw [hbe] at hce
    exact (mul_left_cancel₀ (hb_ne c₁) hce).symm
  refine (Set.infinite_range_of_injective hg_inj).mono ?_
  rintro _ ⟨c, rfl⟩
  rw [Digraph.mem_inNeighborSet_iff, ← x.mk_rep, diOrthograph_adj_mk]
  exact hy_orth c

end RemarkFourThree

/-! ### Equal Out-Neighborhoods vs. Shared Supporting Functionals -/

section ExampleFourFourAndRemarkFourFive

/-- If two unit vectors `x, y : X` in a normed space over `𝕜` (`ℝ` or `ℂ`) have equal
out-neighborhoods in `diOrthograph 𝕜 X`, then there exist a supporting functional
`f ∈ TauCeti.dualitySet 𝕜 x` and a unimodular scalar `μ : 𝕜` (`‖μ‖ = 1`) such that
`f ∈ TauCeti.dualitySet 𝕜 (μ • y)`. -/
theorem exists_dualitySet_eq_of_outNeighborSet_eq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h_out : (diOrthograph 𝕜 X).outNeighborSet
        (Projectivization.mk 𝕜 x (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))) =
      (diOrthograph 𝕜 X).outNeighborSet
        (Projectivization.mk 𝕜 y (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)))) :
    ∃ f ∈ TauCeti.dualitySet 𝕜 x, ∃ μ : 𝕜, ‖μ‖ = 1 ∧ f ∈ TauCeti.dualitySet 𝕜 (μ • y) := by
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  obtain ⟨f, hf_mem⟩ := TauCeti.dualitySet_nonempty 𝕜 x
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf_mem
  simp only [hx, RCLike.ofReal_one, one_pow] at hfx
  rw [hx] at hfn
  by_cases hdep : ∃ ν : 𝕜, y = ν • x
  · obtain ⟨ν, rfl⟩ := hdep
    have hν : ‖ν‖ = 1 := by simpa [norm_smul, hx] using hy
    have hν_ne : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [hν]; exact one_ne_zero)
    refine ⟨f, hf_mem, ν⁻¹, by simp [norm_inv, hν], ?_⟩
    simpa [inv_smul_smul₀ hν_ne] using hf_mem
  · let z : X := y - f y • x
    have hz_ne : z ≠ 0 := fun hz0 ↦ hdep ⟨f y, sub_eq_zero.mp hz0⟩
    have hfz : f z = 0 := by
      dsimp [z]; rw [map_sub, map_smul, smul_eq_mul, hfx, mul_one, sub_self]
    have hx_adj : IsBirkhoffOrthogonal 𝕜 x z :=
      isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨f, hf_mem, hfz⟩
    have hz_mem : Projectivization.mk 𝕜 z hz_ne ∈
        (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 y hy_ne) := by
      rw [← h_out, Digraph.mem_outNeighborSet_iff, diOrthograph_adj_mk]; exact hx_adj
    rw [Digraph.mem_outNeighborSet_iff, diOrthograph_adj_mk,
      isBirkhoffOrthogonal_iff_exists_dualitySet] at hz_mem
    obtain ⟨g, hg_mem, hgz⟩ := hz_mem
    obtain ⟨hgy, hgn⟩ := TauCeti.mem_dualitySet_iff.mp hg_mem
    simp only [hy, RCLike.ofReal_one, one_pow] at hgy
    rw [hy] at hgn
    have hmul : f y * g x = 1 := by
      dsimp [z] at hgz; rw [map_sub, map_smul, smul_eq_mul, hgy] at hgz
      exact (sub_eq_zero.mp hgz).symm
    have hfy_le : ‖f y‖ ≤ 1 := by simpa [hfn, hy] using f.le_opNorm y
    have hgx_le : ‖g x‖ ≤ 1 := by simpa [hgn, hx] using g.le_opNorm x
    have hfy_norm : ‖f y‖ = 1 := by
      have hmul_norm : ‖f y‖ * ‖g x‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      nlinarith [norm_nonneg (f y), norm_nonneg (g x)]
    have hfy_ne : f y ≠ 0 := norm_ne_zero_iff.mp (by rw [hfy_norm]; exact one_ne_zero)
    refine ⟨f, hf_mem, (f y)⁻¹, by simp [norm_inv, hfy_norm], ?_⟩
    rw [TauCeti.mem_dualitySet_iff, norm_smul, norm_inv, hfy_norm, hy, inv_one, one_mul,
      RCLike.ofReal_one, one_pow, map_smul, smul_eq_mul, inv_mul_cancel₀ hfy_ne]
    exact ⟨rfl, hfn⟩

/-- On `(Fin 2 → ℝ, ‖·‖_∞)`, the unit vectors `x = (1, 1)` and `y = (1, 0)` share
`ContinuousLinearMap.proj 0 ∈ TauCeti.dualitySet ℝ x ∩ TauCeti.dualitySet ℝ y`, yet have distinct
out-neighborhoods in `diOrthograph ℝ (Fin 2 → ℝ)` (separated by `[(1, -1)]`). -/
theorem exists_shared_dualitySet_and_outNeighborSet_ne_pi_fin_two :
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1, 0]
    have hx : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
    have hy : y ≠ 0 := fun h ↦ by simpa [y] using congrFun h 0
    ∃ f : StrongDual ℝ (Fin 2 → ℝ),
      f ∈ TauCeti.dualitySet ℝ x ∧ f ∈ TauCeti.dualitySet ℝ y ∧
        (diOrthograph ℝ (Fin 2 → ℝ)).outNeighborSet (Projectivization.mk ℝ x hx) ≠
          (diOrthograph ℝ (Fin 2 → ℝ)).outNeighborSet (Projectivization.mk ℝ y hy) := by
  intro x y hx hy
  have hx_norm : ‖x‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [x]
    · simpa [x] using norm_le_pi_norm x 0
  have hy_norm : ‖y‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [y]
    · simpa [y] using norm_le_pi_norm y 0
  let f : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have hf_norm : ‖f‖ ≤ 1 := by
    refine f.opNorm_le_bound zero_le_one fun v ↦ ?_; rw [one_mul]; exact norm_le_pi_norm v 0
  have hfx : f ∈ TauCeti.dualitySet ℝ x := TauCeti.mem_dualitySet_iff_norm_le.mpr
    ⟨by simp [f, x, hx_norm], by simpa [hx_norm] using hf_norm⟩
  have hfy : f ∈ TauCeti.dualitySet ℝ y := TauCeti.mem_dualitySet_iff_norm_le.mpr
    ⟨by simp [f, y, hy_norm], by simpa [hy_norm] using hf_norm⟩
  refine ⟨f, hfx, hfy, fun heq ↦ ?_⟩
  let z : Fin 2 → ℝ := ![1, -1]
  have hz : z ≠ 0 := fun h ↦ by simpa [z] using congrFun h 0
  have hz_mem_x : Projectivization.mk ℝ z hz ∈
      (diOrthograph ℝ (Fin 2 → ℝ)).outNeighborSet (Projectivization.mk ℝ x hx) := by
    rw [Digraph.mem_outNeighborSet_iff, diOrthograph_adj_mk, isBirkhoffOrthogonal_def]
    intro c; rw [hx_norm]
    have h0 : |1 + c| ≤ ‖x + c • z‖ := by simpa [x, z] using norm_le_pi_norm (x + c • z) 0
    have h1 : |1 - c| ≤ ‖x + c • z‖ := by
      simpa [x, z, sub_eq_add_neg] using norm_le_pi_norm (x + c • z) 1
    have hle : (1 : ℝ) ≤ max |1 + c| |1 - c| := by
      rcases le_total c 0 with hc | hc
      · exact le_max_of_le_right (by linarith [le_abs_self (1 - c)])
      · exact le_max_of_le_left (by linarith [le_abs_self (1 + c)])
    exact hle.trans (max_le h0 h1)
  have hz_mem_y : Projectivization.mk ℝ z hz ∈
      (diOrthograph ℝ (Fin 2 → ℝ)).outNeighborSet (Projectivization.mk ℝ y hy) :=
    heq ▸ hz_mem_x
  rw [Digraph.mem_outNeighborSet_iff, diOrthograph_adj_mk, isBirkhoffOrthogonal_def] at hz_mem_y
  have hhalf := hz_mem_y (-((1 : ℝ) / 2)); rw [hy_norm] at hhalf
  have hle : ‖y + (-((1 : ℝ) / 2)) • z‖ ≤ (1 : ℝ) / 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by fin_cases i <;> norm_num [y, z]
  linarith

/-- If two projective lines `p, q : ℙ 𝕜 X` over `𝕜` (`ℝ` or `ℂ`) have equal out-neighborhoods
in `diOrthograph 𝕜 X`, then they share a supporting functional in `lineDualitySet`. -/
theorem exists_mem_lineDualitySet_of_outNeighborSet_eq {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℙ 𝕜 X}
    (h_out : (diOrthograph 𝕜 X).outNeighborSet p = (diOrthograph 𝕜 X).outNeighborSet q) :
    ∃ f : StrongDual 𝕜 X, f ∈ lineDualitySet 𝕜 p ∧ f ∈ lineDualitySet 𝕜 q := by
  let x : X := ((‖p.rep‖⁻¹ : ℝ) : 𝕜) • p.rep
  let y : X := ((‖q.rep‖⁻¹ : ℝ) : 𝕜) • q.rep
  have hx_pos : 0 < ‖p.rep‖ := norm_pos_iff.mpr p.rep_ne_zero
  have hy_pos : 0 < ‖q.rep‖ := norm_pos_iff.mpr q.rep_ne_zero
  have hx_norm : ‖x‖ = 1 := by
    dsimp [x]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_cancel₀ hx_pos.ne']
  have hy_norm : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_cancel₀ hy_pos.ne']
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; exact one_ne_zero)
  have hpx : Projectivization.mk 𝕜 x hx_ne = p := by
    rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨((‖p.rep‖⁻¹ : ℝ) : 𝕜), rfl⟩
  have hqy : Projectivization.mk 𝕜 y hy_ne = q := by
    rw [← q.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨((‖q.rep‖⁻¹ : ℝ) : 𝕜), rfl⟩
  have h_out' : (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 x hx_ne) =
      (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 y hy_ne) := by
    simpa [hpx, hqy] using h_out
  obtain ⟨f, hfx, μ, hμ, hfy⟩ := exists_dualitySet_eq_of_outNeighborSet_eq hx_norm hy_norm h_out'
  have hx_mem : x ∈ p.submodule := by
    rw [Projectivization.submodule_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hy_mem : μ • y ∈ q.submodule := by
    rw [Projectivization.submodule_eq]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hμy_norm : ‖μ • y‖ = 1 := by rw [norm_smul, hμ, hy_norm, mul_one]
  refine ⟨f,
    mem_lineDualitySet_iff_exists_unit_dualitySet.mpr ⟨x, hx_mem, hx_norm, hfx⟩,
    mem_lineDualitySet_iff_exists_unit_dualitySet.mpr ⟨μ • y, hy_mem, hμy_norm, hfy⟩⟩

/-- On `(Fin 2 → ℝ, ‖·‖_∞)`, the projective lines spanned by `x = (1, 1)` and `y = (1, 0)` share
a supporting functional in `lineDualitySet`, yet have distinct out-neighborhoods in
`diOrthograph ℝ (Fin 2 → ℝ)`. -/
theorem exists_shared_lineDualitySet_and_outNeighborSet_ne_pi_fin_two :
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1, 0]
    have hx : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
    have hy : y ≠ 0 := fun h ↦ by simpa [y] using congrFun h 0
    ∃ f : StrongDual ℝ (Fin 2 → ℝ),
      f ∈ lineDualitySet ℝ (Projectivization.mk ℝ x hx) ∧
      f ∈ lineDualitySet ℝ (Projectivization.mk ℝ y hy) ∧
        (diOrthograph ℝ (Fin 2 → ℝ)).outNeighborSet (Projectivization.mk ℝ x hx) ≠
          (diOrthograph ℝ (Fin 2 → ℝ)).outNeighborSet (Projectivization.mk ℝ y hy) := by
  intro x y hx hy
  obtain ⟨f, hfx, hfy, hne⟩ := exists_shared_dualitySet_and_outNeighborSet_ne_pi_fin_two
  have hx_norm : ‖x‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [x]
    · simpa [x] using norm_le_pi_norm x 0
  have hy_norm : ‖y‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [y]
    · simpa [y] using norm_le_pi_norm y 0
  have hx_mem : x ∈ (Projectivization.mk ℝ x hx).submodule := by
    rw [Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self x
  have hy_mem : y ∈ (Projectivization.mk ℝ y hy).submodule := by
    rw [Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self y
  exact ⟨f,
    mem_lineDualitySet_iff_exists_unit_dualitySet.mpr ⟨x, hx_mem, hx_norm, hfx⟩,
    mem_lineDualitySet_iff_exists_unit_dualitySet.mpr ⟨y, hy_mem, hy_norm, hfy⟩,
    hne⟩

private lemma pi_fin_two_norm_signed_half {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ‖(![s, (1 : ℝ) / 2] : Fin 2 → ℝ)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · fin_cases i
    · rcases hs with rfl | rfl <;> norm_num
    · norm_num
  · have h0 := norm_le_pi_norm (![s, (1 : ℝ) / 2] : Fin 2 → ℝ) 0
    rcases hs with rfl | rfl <;> simpa using h0

private lemma pi_fin_two_dualitySet_eq_proj_zero {s : ℝ} (hs : s = 1 ∨ s = -1) :
    TauCeti.dualitySet ℝ (![s, (1 : ℝ) / 2] : Fin 2 → ℝ) =
      {s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0} := by
  let v : Fin 2 → ℝ := ![s, (1 : ℝ) / 2]
  have hv_norm : ‖v‖ = 1 := pi_fin_two_norm_signed_half hs
  let p₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  ext f
  constructor
  · intro hf
    obtain ⟨hfv, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
    rw [hv_norm] at hfv hfn
    simp only [RCLike.ofReal_one, one_pow] at hfv
    have hdecomp (z : Fin 2 → ℝ) : z = z 0 • ![1, 0] + z 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    have hfz (z : Fin 2 → ℝ) : f z = z 0 * f ![1, 0] + z 1 * f ![0, 1] := by
      conv_lhs => rw [hdecomp z]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hfv' : s * f ![1, 0] + (1 / 2 : ℝ) * f ![0, 1] = 1 := by
      simpa [v] using (hfz v).symm.trans hfv
    have he_le (b : ℝ) (hb : |b| ≤ 1) : s * f ![1, 0] + b * f ![0, 1] ≤ 1 := by
      have he_norm : ‖(![s, b] : Fin 2 → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
          fin_cases i
          · rcases hs with rfl | rfl <;> norm_num
          · simpa using hb
      calc s * f ![1, 0] + b * f ![0, 1]
          = f ![s, b] := by simpa using (hfz ![s, b]).symm
        _ ≤ ‖f ![s, b]‖ := Real.le_norm_self _
        _ ≤ ‖f‖ * ‖(![s, b] : Fin 2 → ℝ)‖ := f.le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hfn.le he_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h1 : s * f ![1, 0] + f ![0, 1] ≤ 1 := by simpa using he_le 1 (by norm_num)
    have h2 : s * f ![1, 0] - f ![0, 1] ≤ 1 := by
      simpa [sub_eq_add_neg] using he_le (-1) (by norm_num)
    have hf01 : f ![0, 1] = 0 := by linarith
    have hsf10 : s * f ![1, 0] = 1 := by linarith
    have hf10 : f ![1, 0] = s := by rcases hs with rfl | rfl <;> linarith
    rw [Set.mem_singleton_iff]
    ext z
    rw [hfz z, hf01, hf10, mul_zero, add_zero]
    simp [smul_eq_mul, mul_comm]
  · rintro rfl
    have hp₀_norm : ‖s • p₀‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      rw [one_mul, smul_apply, ContinuousLinearMap.proj_apply,
        Real.norm_eq_abs, smul_eq_mul, abs_mul]
      have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [hs_abs, one_mul]
      exact norm_le_pi_norm w 0
    refine TauCeti.mem_dualitySet_iff_norm_le.mpr ⟨?_, ?_⟩
    · change (s • p₀) v = (‖v‖ : ℝ) ^ 2
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [hv_norm, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      simpa [v] using hss
    · change ‖s • p₀‖ ≤ ‖v‖
      rwa [hv_norm]

/-- Sharpness witness on `(Fin 2 → ℝ, ‖·‖_∞)`: the unit vectors `x = (1, 1/2)` and
`y = (-1, 1/2)` span distinct projective lines with equal out-neighborhoods in
`diOrthograph ℝ (Fin 2 → ℝ)`, yet have disjoint supporting functional sets `TauCeti.dualitySet ℝ x`
and `TauCeti.dualitySet ℝ y` (confirming that the unimodular scalar cannot be omitted). -/
theorem exists_outNeighborSet_eq_disjoint_dualitySet_pi_fin_two :
    let x : Fin 2 → ℝ := ![1, (1 : ℝ) / 2]
    let y : Fin 2 → ℝ := ![-1, (1 : ℝ) / 2]
    have hx : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
    have hy : y ≠ 0 := fun h ↦ by simpa [y] using congrFun h 0
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      Projectivization.mk ℝ x hx ≠ Projectivization.mk ℝ y hy ∧
      (diOrthograph ℝ (Fin 2 → ℝ)).outNeighborSet (Projectivization.mk ℝ x hx) =
        (diOrthograph ℝ (Fin 2 → ℝ)).outNeighborSet (Projectivization.mk ℝ y hy) ∧
      Disjoint (TauCeti.dualitySet ℝ x) (TauCeti.dualitySet ℝ y) := by
  intro x y hx hy
  have hx_norm : ‖x‖ = 1 := pi_fin_two_norm_signed_half (Or.inl rfl)
  have hy_norm : ‖y‖ = 1 := pi_fin_two_norm_signed_half (Or.inr rfl)
  refine ⟨hx_norm, hy_norm, ?_, ?_, ?_⟩
  · intro heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ x y hx hy).mp heq
    have hc0 : c * (-1 : ℝ) = 1 := by simpa [x, y] using congrFun hc 0
    have hc1 : c * ((1 : ℝ) / 2) = (1 : ℝ) / 2 := by simpa [x, y] using congrFun hc 1
    linarith
  · ext q
    rw [Digraph.mem_outNeighborSet_iff, Digraph.mem_outNeighborSet_iff, ← q.mk_rep,
      diOrthograph_adj_mk, diOrthograph_adj_mk, isBirkhoffOrthogonal_iff_exists_dualitySet,
      isBirkhoffOrthogonal_iff_exists_dualitySet]
    change (∃ f ∈ TauCeti.dualitySet ℝ (![(1 : ℝ), (1 : ℝ) / 2]), f q.rep = 0) ↔
      ∃ f ∈ TauCeti.dualitySet ℝ (![(-1 : ℝ), (1 : ℝ) / 2]), f q.rep = 0
    rw [pi_fin_two_dualitySet_eq_proj_zero (Or.inl rfl),
      pi_fin_two_dualitySet_eq_proj_zero (Or.inr rfl)]
    simp [neg_eq_zero]
  · change Disjoint (TauCeti.dualitySet ℝ (![(1 : ℝ), (1 : ℝ) / 2]))
      (TauCeti.dualitySet ℝ (![(-1 : ℝ), (1 : ℝ) / 2]))
    rw [pi_fin_two_dualitySet_eq_proj_zero (Or.inl rfl),
      pi_fin_two_dualitySet_eq_proj_zero (Or.inr rfl), Set.disjoint_singleton]
    intro h
    have h0 := congrArg (fun f : StrongDual ℝ (Fin 2 → ℝ) ↦ f ![1, 0]) h
    simp at h0
    linarith

end ExampleFourFourAndRemarkFourFive

end Papers.arxiv_2109_09414

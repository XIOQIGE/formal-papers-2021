module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Nishimura, "Hyperplane families
   creating envelopes", arXiv:2104.01574, https://arxiv.org/abs/2104.01574, DOI:
   https://doi.org/10.1088/1361-6544/ac61a0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01574.MirrorOrthotomic
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.RegularValue.Rank

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.DenseEmbedding
import TauCeti.Geometry.Manifold.ConstantRank
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Uniqueness of envelopes created by hyperplane families (Theorem 2)

This module formalizes Section 3 (Lemmas 3.1–3.4) and Theorem 2 of Takashi Nishimura's paper
*Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity 2022), characterizing
when a hyperplane family `hyperplaneFamily φ ν` creates a unique envelope, in Lean with standard
axioms.

## Main declarations

* `isCreator_eq_at_isRegularPoint`: at any regular point of `ν`, two creators of `(φ, ν)` agree.
* `lemma3_1_eq_of_isRegularPoint`: any two envelopes of `(φ, ν)` agree at every regular point of
  `ν` (Lemma 3.1).
* `lemma3_2_eq_of_dense_isRegularPoint`: when the regular points of `ν` are dense in `N`, any two
  envelopes of `(φ, ν)` coincide everywhere on `N` (Lemma 3.2).
* `theorem2_of_isCreative_and_dense`: the sufficiency direction of Theorem 2 (requiring neither
  `IsManifold` nor `T2Space`).
* `lemma3_3_rank_cutoff`, `lemma3_3_cotangent_cutoff`: when the regular points of a smooth map
  `ν : N → Sⁿ` are not dense in a Hausdorff smooth manifold `N`, the constant rank theorem and a
  smooth bump function yield a nontrivial smooth ambient vector field `η` (and corresponding
  `T*Sⁿ`-section) supported in a minimal-drop-rank open set, orthogonal to `ν` and annihilating
  `dν` everywhere (Lemma 3.3).
* `lemma3_4_perturbed_creator`, `isEnvelope_add_smul_of_isEnvelope`: adding any smooth multiple
  `β • η` to a creator produces a new creator and envelope for `(φ, ν)` (Lemma 3.4).
* `exists_uncountable_envelopes_of_not_dense`,
  `not_createsUniqueEnvelope_of_isCreative_of_not_dense`: uncountably many distinct envelopes arise
  whenever `(φ, ν)` is creative and regular points of `ν` are not dense.
* `theorem2`: on a Hausdorff smooth `n`-manifold without boundary, `CreatesUniqueEnvelope φ ν` holds
  if and only if `IsCreative φ ν` and the regular points of `ν` are dense in `N`.
* `createsUniqueEnvelope_id_sphere`, `cahn_hoffman_id_sphere`,
  `not_createsUniqueEnvelope_const_normal`: concrete non-vacuity witnesses for both outcomes of
  Theorem 2 and the classical Cahn–Hoffman vector formula (`N = Sⁿ`, `ν = id`).

## Source correspondence

* Theorem 2 and Section 3 (`\label{section4}`, `\label{lemma9}`–`\label{lemma12}`,
  `\label{theorem2}`).
-/

public section

open Bundle FiberBundle Manifold Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_01574

/-! ### "If" direction: uniqueness at regular points and dense extension (Lemmas 3.1–3.2) -/

section UniquenessIf

variable {n : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- At any regular point `x₀` of `ν`, any two creators of `hyperplaneFamily φ ν` take the exact
same value in `T*Sⁿ`. -/
theorem isCreator_eq_at_isRegularPoint {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω₁ Ω₂ : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)}
    (hΩ₁ : IsCreator φ ν Ω₁) (hΩ₂ : IsCreator φ ν Ω₂) {x₀ : N}
    (hreg : TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x₀) :
    Ω₁ x₀ = Ω₂ x₀ := by
  refine TauCeti.CotangentBundle.ext ((hΩ₁.proj_eq x₀).trans (hΩ₂.proj_eq x₀).symm) fun w ↦ ?_
  let w' : TangentSpace (𝓡 n) (ν x₀) := tangentSpaceCast (𝓡 n) (Ω₁ x₀).proj (ν x₀) w
  obtain ⟨v, hv⟩ := (TauCeti.isRegularPoint_iff.1 hreg) w'
  have h1 := hΩ₁.deriv_eq x₀ v
  have h2 := hΩ₂.deriv_eq x₀ v
  have hw₁ : tangentSpaceCast (𝓡 n) (ν x₀) (Ω₁ x₀).proj (mfderiv (𝓡 n) (𝓡 n) ν x₀ v) = w := by
    rw [hv]
    rfl
  have hw₂ : tangentSpaceCast (𝓡 n) (ν x₀) (Ω₂ x₀).proj (mfderiv (𝓡 n) (𝓡 n) ν x₀ v) =
      tangentSpaceCast (𝓡 n) (Ω₁ x₀).proj (Ω₂ x₀).proj w := by
    rw [hv]
    rfl
  rw [hw₁] at h1
  rw [hw₂] at h2
  exact h1.symm.trans h2

/-- **Lemma 3.1**: at a regular point `x₀` of `ν`, any two envelopes `f₁, f₂` created by
`hyperplaneFamily φ ν` take the same value `f₁ x₀ = f₂ x₀`. -/
theorem lemma3_1_eq_of_isRegularPoint {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f₁ f₂ : N → AmbientSpace n} (hf₁ : IsEnvelope φ ν f₁) (hf₂ : IsEnvelope φ ν f₂) {x₀ : N}
    (hreg : TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x₀) :
    f₁ x₀ = f₂ x₀ := by
  obtain ⟨Ω₂, hΩ₂, hf₂_eq⟩ := theorem1_part2 hf₂
  exact (hf₁.eq_creator_add_supportFn_of_surjective hΩ₂
    (TauCeti.isRegularPoint_iff.1 hreg)).trans (hf₂_eq x₀).symm

/-- **Lemma 3.2**: if the regular points of `ν` are dense in `N`, then any two envelopes `f₁, f₂`
created by `hyperplaneFamily φ ν` agree everywhere on `N`. -/
theorem lemma3_2_eq_of_dense_isRegularPoint {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {f₁ f₂ : N → AmbientSpace n}
    (hdense : Dense {x : N | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x})
    (hf₁ : IsEnvelope φ ν f₁) (hf₂ : IsEnvelope φ ν f₂) :
    f₁ = f₂ :=
  hdense.denseRange_val.equalizer hf₁.smooth_f.continuous hf₂.smooth_f.continuous
    (funext fun x ↦ lemma3_1_eq_of_isRegularPoint hf₁ hf₂ x.2)

/-- **Theorem 2 ("if" part)**: if `hyperplaneFamily φ ν` is creative and the set of regular points
of `ν` is dense in `N`, then `hyperplaneFamily φ ν` creates a unique envelope. -/
theorem theorem2_of_isCreative_and_dense {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    (hcre : IsCreative φ ν)
    (hdense : Dense {x : N | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x}) :
    CreatesUniqueEnvelope φ ν := by
  obtain ⟨f, hf⟩ := createsEnvelope_def.mp (theorem1_part1.mpr hcre)
  exact createsUniqueEnvelope_def.mpr
    ⟨f, hf, fun g hg ↦ lemma3_2_eq_of_dense_isRegularPoint hdense hg hf⟩

end UniquenessIf

/-! ### "Only if" direction: constant-rank cutoff and non-uniqueness (Lemmas 3.3–3.4) -/

section RankCutoffAndPerturbation

private theorem contMDiffAt_totalSpaceMk_mvfderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {ξ : M → ℝ} {y₀ : M} (hξ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ξ y₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y : M ↦ (TotalSpace.mk' (E →L[ℝ] ℝ) y (mvfderiv I ξ y) :
        TauCeti.CotangentBundle I M)) y₀ := by
  rw [TauCeti.contMDiffAt_hom_bundle_iff]
  intro v
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_proj (TangentSpace I), ?_⟩
  exact (hξ.contMDiffAt_mvfderiv_apply (p := ⟨y₀, v⟩) (by simp)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem surjective_mfderiv_of_openPartialHomeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {ψ : OpenPartialHomeomorph M E} {X₀ : M} (hX₀ : X₀ ∈ ψ.source)
    (hψ : ContMDiffOn I 𝓘(ℝ, E) ∞ ψ ψ.source)
    (hψ_symm : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ.symm ψ.target) :
    Function.Surjective (mfderiv I 𝓘(ℝ, E) ψ X₀) := by
  have hψ_at : ContMDiffAt I 𝓘(ℝ, E) ∞ ψ X₀ :=
    hψ.contMDiffAt (ψ.open_source.mem_nhds hX₀)
  have hψs_at : ContMDiffAt 𝓘(ℝ, E) I ∞ ψ.symm (ψ X₀) :=
    hψ_symm.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hX₀))
  have hψ_diff : MDifferentiableAt I 𝓘(ℝ, E) ψ (ψ.symm (ψ X₀)) := by
    rw [ψ.left_inv hX₀]
    exact hψ_at.mdifferentiableAt (by simp)
  have hψs_diff : MDifferentiableAt 𝓘(ℝ, E) I ψ.symm (ψ X₀) :=
    hψs_at.mdifferentiableAt (by simp)
  have hev : ψ ∘ ψ.symm =ᶠ[𝓝 (ψ X₀)] id := by
    filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hX₀)] with z hz
    exact ψ.right_inv hz
  intro w
  refine ⟨mfderiv 𝓘(ℝ, E) I ψ.symm (ψ X₀) w, ?_⟩
  have hcomp := mfderiv_comp_apply (ψ X₀) hψ_diff hψs_diff w
  rw [ψ.left_inv hX₀] at hcomp
  have heq := congrArg (fun L : TangentSpace 𝓘(ℝ, E) (ψ X₀) →L[ℝ]
      TangentSpace 𝓘(ℝ, E) ((ψ ∘ ψ.symm) (ψ X₀)) ↦ (L w : E)) hev.mfderiv_eq
  have hid : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id (ψ X₀) w : E) = (w : E) := by
    rw [mfderiv_id]
    rfl
  exact hcomp.symm.trans (heq.trans hid)

private theorem exists_nonzero_mem_orthogonal_of_not_surjective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E →L[ℝ] E}
    (hnot : ¬ Function.Surjective L) :
    ∃ w₀ : E, w₀ ≠ 0 ∧ w₀ ∈ (LinearMap.range L.toLinearMap)ᗮ := by
  have hne_top : LinearMap.range L.toLinearMap ≠ ⊤ := by
    intro htop
    rw [LinearMap.range_eq_top] at htop
    exact hnot htop
  have hne_bot : (LinearMap.range L.toLinearMap)ᗮ ≠ ⊥ := by
    intro hbot
    rw [Submodule.orthogonal_eq_bot_iff] at hbot
    exact hne_top hbot
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨w₀, hw₀_ne, hw₀_mem⟩

/-- **Lemma 3.3 (ambient form)**: if `ν : N → Sⁿ` is smooth on a Hausdorff smooth `n`-manifold
`N` and the regular points of `ν` are not dense in `N`, then there exist an integer `k < n`, a
nonempty open set `U_k ⊆ N` on which `ν` has constant rank `k < n`, a base point `x₀ ∈ U_k`, and
a global smooth ambient vector field `η : N → ℝⁿ⁺¹` vanishing outside `U_k`, nonzero at `x₀`,
orthogonal to `ν x` everywhere, and orthogonal to `dν_x(v)` for all `x ∈ N` and `v ∈ T_x N`. -/
theorem lemma3_3_rank_cutoff {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    {ν : N → UnitSphere n} (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν)
    (hnot : ¬ Dense {x : N | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x}) :
    ∃ (k : ℕ) (U_k : Set N) (x₀ : N) (η : N → AmbientSpace n),
      k < n ∧ IsOpen U_k ∧ x₀ ∈ U_k ∧
      (∀ x ∈ U_k, ¬ TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x ∧
        TauCeti.mfderivRank (𝓡 n) (𝓡 n) ν x = k) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ η ∧
      (∀ x, x ∉ U_k → η x = 0) ∧
      η x₀ ≠ 0 ∧
      (∀ x, ⟪η x, (ν x : AmbientSpace n)⟫_ℝ = 0) ∧
      (∀ x (v : TangentSpace (𝓡 n) x),
        ⟪η x, mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ = 0) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have _ : IsManifold (𝓡 n) 1 N := .of_le (WithTop.coe_le_coe.mpr le_top)
  have _ : IsManifold (𝓡 n) ∞ (UnitSphere n) := .of_le le_top
  have _ : IsManifold (𝓡 n) 1 (UnitSphere n) := .of_le (WithTop.coe_le_coe.mpr le_top)
  let regSet : Set N := {x : N | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x}
  let U : Set N := (closure regSet)ᶜ
  have hU_open : IsOpen U := isClosed_closure.isOpen_compl
  have hU_nonempty : U.Nonempty := by
    by_contra hU_empty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hU_empty
    exact hnot (dense_iff_closure_eq.mpr hU_empty)
  have hU_sing (x : N) (hx : x ∈ U) :
      ¬ TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x ∧
        TauCeti.mfderivRank (𝓡 n) (𝓡 n) ν x < n := by
    have hns : ¬ TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x := fun hreg ↦ hx (subset_closure hreg)
    refine ⟨hns, ?_⟩
    have hlt := TauCeti.not_isRegularPoint_iff_mfderivRank_lt.mp hns
    simpa [finrank_euclideanSpace_fin] using hlt
  let S : Set ℕ := {r : ℕ | ∃ x ∈ U, TauCeti.mfderivRank (𝓡 n) (𝓡 n) ν x = r}
  have hS_ne : S.Nonempty := by
    obtain ⟨x₁, hx₁⟩ := hU_nonempty
    exact ⟨_, x₁, hx₁, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨n, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact (hU_sing x hx).2.le
  let k : ℕ := sSup S
  obtain ⟨x₀, hx₀U, hx₀_rank⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hk_lt : k < n := by
    dsimp only [k]
    rw [← hx₀_rank]
    exact (hU_sing x₀ hx₀U).2
  have hU_le (y : N) (hy : y ∈ U) : TauCeti.mfderivRank (𝓡 n) (𝓡 n) ν y ≤ k :=
    le_csSup hS_bdd ⟨y, hy, rfl⟩
  let U_k : Set N := U ∩ {x : N | k ≤ TauCeti.mfderivRank (𝓡 n) (𝓡 n) ν x}
  have hUk_open : IsOpen U_k :=
    hU_open.inter (TauCeti.isOpen_setOf_le_mfderivRank hν (by simp) k)
  have hx₀_Uk : x₀ ∈ U_k := ⟨hx₀U, hx₀_rank.ge⟩
  have hUk_prop (x : N) (hx : x ∈ U_k) :
      ¬ TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x ∧ TauCeti.mfderivRank (𝓡 n) (𝓡 n) ν x = k :=
    ⟨(hU_sing x hx.1).1, le_antisymm (hU_le x hx.1) hx.2⟩
  have hrank_Uk (y : N) (hy : y ∈ U_k) :
      TauCeti.mfderivRank (𝓡 n) (𝓡 n) ν y ≤ TauCeti.mfderivRank (𝓡 n) (𝓡 n) ν x₀ := by
    rw [(hUk_prop y hy).2, hx₀_rank]
  obtain ⟨α₀, ψ₀, hx₀_α, hα_sub, _, _, _, _, hψ₀, hψ₀_symm, hmaps, hnormForm⟩ :=
    hν.contMDiffOn.exists_openPartialHomeomorph_comp_eq_mfderiv_comp hUk_open hx₀_Uk (by simp)
      hrank_Uk
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (tangentSpaceCastModel (𝓡 n) (ν x₀)).toContinuousLinearMap ∘L
      mfderiv (𝓡 n) (𝓡 n) ν x₀ ∘L
      (tangentSpaceCastModel (𝓡 n) x₀).symm.toContinuousLinearMap
  have hL_not_surj : ¬ Function.Surjective L := by
    intro hsurj
    apply (hU_sing x₀ hx₀U).1
    rw [TauCeti.isRegularPoint_iff]
    intro w
    obtain ⟨u, hu⟩ := hsurj (tangentSpaceCastModel (𝓡 n) (ν x₀) w)
    refine ⟨(tangentSpaceCastModel (𝓡 n) x₀).symm u, ?_⟩
    apply (tangentSpaceCastModel (𝓡 n) (ν x₀)).injective
    simpa [L] using hu
  obtain ⟨w₀, hw₀_ne, hw₀_orth⟩ := exists_nonzero_mem_orthogonal_of_not_surjective hL_not_surj
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ w₀
  let ξ : UnitSphere n → ℝ := fun X ↦ ℓ (ψ₀ X)
  have hξ_on : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ξ ψ₀.source :=
    ℓ.contDiff.contMDiff.comp_contMDiffOn hψ₀
  have hξ_at {X : UnitSphere n} (hX : X ∈ ψ₀.source) : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ ξ X :=
    hξ_on.contMDiffAt (ψ₀.open_source.mem_nhds hX)
  have hξ_mvfderiv_ne : mvfderiv (𝓡 n) ξ (ν x₀) ≠ 0 := by
    have hψ₀_surj : Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ₀ (ν x₀)) :=
      surjective_mfderiv_of_openPartialHomeomorph (hmaps hx₀_α) hψ₀ hψ₀_symm
    have hψ₀_mvsurj : Function.Surjective (mvfderiv (𝓡 n) ψ₀ (ν x₀)) := by
      intro w
      obtain ⟨u, hu⟩ := hψ₀_surj ((NormedSpace.fromTangentSpace (ψ₀ (ν x₀))).symm w)
      refine ⟨u, ?_⟩
      rw [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hu,
        ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨v, hv⟩ := hψ₀_mvsurj w₀
    have hψ₀_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ψ₀ (ν x₀) :=
      (hψ₀.contMDiffAt (ψ₀.open_source.mem_nhds (hmaps hx₀_α))).mdifferentiableAt (by simp)
    intro hzero
    have hval : mvfderiv (𝓡 n) ξ (ν x₀) v = ℓ (mvfderiv (𝓡 n) ψ₀ (ν x₀) v) :=
      ℓ.mvfderiv_comp_apply hψ₀_diff v
    rw [hzero, zero_apply, hv] at hval
    have hself : ℓ w₀ = ⟪w₀, w₀⟫_ℝ := rfl
    rw [hself, real_inner_self_eq_norm_sq, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hval
    exact hw₀_ne hval
  have hξ_comp_zero : ∀ y ∈ α₀.source, ξ (ν y) = 0 := by
    intro y hy
    change ⟪w₀, ψ₀ (ν y)⟫_ℝ = 0
    rw [hnormForm y hy, real_inner_comm]
    exact hw₀_orth _ ⟨α₀ y, rfl⟩
  let g : N → AmbientSpace n := fun y ↦ cotangentToAmbient (ν y) (mvfderiv (𝓡 n) ξ (ν y))
  have hg_at {y : N} (hy : y ∈ α₀.source) : ContMDiffAt (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ g y := by
    have hcot_at : ContMDiffAt (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
        (fun X : UnitSphere n ↦
          (TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) X (mvfderiv (𝓡 n) ξ X) :
            TauCeti.CotangentBundle (𝓡 n) (UnitSphere n))) (ν y) :=
      contMDiffAt_totalSpaceMk_mvfderiv (hξ_at (hmaps hy))
    exact ((contMDiff_cotangentToAmbient n _).comp y (hcot_at.comp y (hν y)))
  obtain ⟨b, -, hb_supp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x₀).mem_iff.mp
    (α₀.open_source.mem_nhds hx₀_α)
  let η : N → AmbientSpace n := fun y ↦ b y • g y
  have hη_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ η := by
    refine contMDiff_of_tsupport fun y hy ↦ ?_
    have hy_α : y ∈ α₀.source := hb_supp (tsupport_smul_subset_left (⇑b) g hy)
    exact b.contMDiffAt.smul (hg_at hy_α)
  have hη_outside_α : ∀ x, x ∉ α₀.source → η x = 0 := by
    intro x hx
    have hx_not_supp : x ∉ Function.support b := fun hmem ↦ hx (hb_supp (subset_closure hmem))
    rw [Function.notMem_support] at hx_not_supp
    simp [η, hx_not_supp]
  have hη_outside_Uk : ∀ x, x ∉ U_k → η x = 0 :=
    fun x hx ↦ hη_outside_α x fun hmem ↦ hx (hα_sub hmem)
  have hη_x₀ : η x₀ ≠ 0 := by
    intro h0
    have hbx₀ : b x₀ = 1 := b.eq_one
    have hgx₀ : g x₀ = 0 := by
      simpa [η, hbx₀] using h0
    have hzero : mvfderiv (𝓡 n) ξ (ν x₀) = 0 :=
      cotangentToAmbient_injective (ν x₀) (by simpa [g] using hgx₀)
    exact hξ_mvfderiv_ne hzero
  have hη_orth : ∀ x, ⟪η x, (ν x : AmbientSpace n)⟫_ℝ = 0 := by
    intro x
    dsimp only [η, g]
    rw [real_inner_smul_left, cotangentToAmbient_orthogonal, mul_zero]
  have hη_ann : ∀ x (v : TangentSpace (𝓡 n) x),
      ⟪η x, mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ = 0 := by
    intro x v
    by_cases hx : x ∈ α₀.source
    · have hcomp : mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v =
          mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) (ν x)
            (mfderiv (𝓡 n) (𝓡 n) ν x v) :=
        mvfderiv_comp_apply x
          ((contMDiff_coe_sphere (n := n) (m := ∞) (ν x)).mdifferentiableAt (by simp))
          ((hν x).mdifferentiableAt (by simp)) v
      have hpair : ⟪g x, mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ =
          mvfderiv (𝓡 n) ξ (ν x) (mfderiv (𝓡 n) (𝓡 n) ν x v) := by
        rw [hcomp]
        exact inner_cotangentToAmbient_mfderiv (ν x) (mvfderiv (𝓡 n) ξ (ν x))
          (mfderiv (𝓡 n) (𝓡 n) ν x v)
      have hξν_comp : mvfderiv (𝓡 n) (ξ ∘ ν) x v =
          mvfderiv (𝓡 n) ξ (ν x) (mfderiv (𝓡 n) (𝓡 n) ν x v) :=
        mvfderiv_comp_apply x ((hξ_at (hmaps hx)).mdifferentiableAt (by simp))
          ((hν x).mdifferentiableAt (by simp)) v
      have hev_zero : ξ ∘ ν =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [α₀.open_source.mem_nhds hx] with y hy
        exact hξ_comp_zero y hy
      have hderiv_zero : mvfderiv (𝓡 n) (ξ ∘ ν) x = 0 := by
        rw [hev_zero.mvfderiv_eq]
        exact mvfderiv_const (0 : ℝ)
      have hinner_zero : ⟪g x, mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ = 0 := by
        rw [hpair, ← hξν_comp, hderiv_zero, zero_apply]
      simp only [η, real_inner_smul_left, hinner_zero, mul_zero]
    · rw [hη_outside_α x hx, inner_zero_left]
  exact ⟨k, U_k, x₀, η, hk_lt, hUk_open, hx₀_Uk, hUk_prop, hη_smooth, hη_outside_Uk, hη_x₀,
    hη_orth, hη_ann⟩

/-- **Lemma 3.3 (cotangent-bundle form)**: under the hypotheses of `lemma3_3_rank_cutoff`, the
ambient vector field `η` induces a global smooth map `Ξ : N → T*Sⁿ` covering `ν` which vanishes
outside `U_k`, is nonzero at `x₀`, and satisfies `Ξ(x) ∘ dν_x = 0` everywhere on `N`. -/
theorem lemma3_3_cotangent_cutoff {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    {ν : N → UnitSphere n} (hν : ContMDiff (𝓡 n) (𝓡 n) ∞ ν)
    (hnot : ¬ Dense {x : N | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x}) :
    ∃ (k : ℕ) (U_k : Set N) (x₀ : N) (Ξ : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)),
      k < n ∧ IsOpen U_k ∧ x₀ ∈ U_k ∧
      (∀ x ∈ U_k, ¬ TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x ∧
        TauCeti.mfderivRank (𝓡 n) (𝓡 n) ν x = k) ∧
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ Ξ ∧
      (∀ x, (Ξ x).proj = ν x) ∧
      (∀ x, x ∉ U_k → (Ξ x).2 = 0) ∧
      (Ξ x₀).2 ≠ 0 ∧
      ∀ x (v : TangentSpace (𝓡 n) x),
        (Ξ x).2 (tangentSpaceCast (𝓡 n) (ν x) (Ξ x).proj (mfderiv (𝓡 n) (𝓡 n) ν x v)) = 0 := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  obtain ⟨k, U_k, x₀, η, hk, hUk_open, hx₀_Uk, hUk_prop, hη_smooth, hη_out, hη_x₀, hη_orth,
    hη_ann⟩ := lemma3_3_rank_cutoff hν hnot
  let Ξ : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) :=
    fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ν y)
      (ambientToCotangent (ν y) (η y))
  have hΞ_smooth : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ Ξ :=
    (contMDiff_ambientToCotangent n).comp (hν.prodMk hη_smooth)
  refine ⟨k, U_k, x₀, Ξ, hk, hUk_open, hx₀_Uk, hUk_prop, hΞ_smooth, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro x hx
    change ambientToCotangent (ν x) (η x) = 0
    rw [hη_out x hx, map_zero]
  · intro h0
    apply hη_x₀
    have hback : cotangentToAmbient (ν x₀) (Ξ x₀).2 = η x₀ :=
      cotangentToAmbient_ambientToCotangent (hη_orth x₀)
    rw [← hback, show (Ξ x₀).2 = 0 from h0, map_zero]
  · intro x v
    have hcomp : mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v =
        mvfderiv (𝓡 n) ((↑) : UnitSphere n → AmbientSpace n) (ν x)
          (mfderiv (𝓡 n) (𝓡 n) ν x v) :=
      mvfderiv_comp_apply x
        ((contMDiff_coe_sphere (n := n) (m := ∞) (ν x)).mdifferentiableAt (by simp))
        ((hν x).mdifferentiableAt (by simp)) v
    change ambientToCotangent (ν x) (η x) (mfderiv (𝓡 n) (𝓡 n) ν x v) = 0
    rw [ambientToCotangent_apply, ← hcomp, hη_ann x v]

/-- **Lemma 3.4**: adding any smooth scalar multiple `β x • η x` of a smooth ambient field
orthogonal to both `ν` and `dν` to a creator `Ω₀` of `hyperplaneFamily φ ν` produces a new
creator `Ωβ` of `hyperplaneFamily φ ν`, and therefore a perturbed envelope `f₀ + β • η`. -/
theorem lemma3_4_perturbed_creator {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    {Ω₀ : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n)} (hΩ₀ : IsCreator φ ν Ω₀)
    {η : N → AmbientSpace n} (hη_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ η)
    (hη_orth : ∀ x, ⟪η x, (ν x : AmbientSpace n)⟫_ℝ = 0)
    (hη_ann : ∀ x (v : TangentSpace (𝓡 n) x),
      ⟪η x, mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ = 0)
    {β : N → ℝ} (hβ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ β) :
    let ω₀ : N → AmbientSpace n := fun x ↦ cotangentToAmbient (Ω₀ x).proj (Ω₀ x).2
    let Ωβ : N → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) :=
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ν x)
        (ambientToCotangent (ν x) (ω₀ x + β x • η x))
    IsCreator φ ν Ωβ ∧
      (∀ x, (Ωβ x).proj = ν x) ∧
      (∀ x, cotangentToAmbient (Ωβ x).proj (Ωβ x).2 = ω₀ x + β x • η x) ∧
      IsEnvelope φ ν
        (fun x ↦ (ω₀ x + supportFn φ ν x • (ν x : AmbientSpace n)) + β x • η x) := by
  intro ω₀ Ωβ
  have hamp := isCreator_iff_ambient.mp hΩ₀
  have hω₀_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ ω₀ :=
    (contMDiff_cotangentToAmbient n).comp hΩ₀.smooth_Ω
  have hωβ_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ (fun x ↦ ω₀ x + β x • η x) :=
    hω₀_smooth.add (hβ.smul hη_smooth)
  have hωβ_orth (x : N) : ⟪ω₀ x + β x • η x, (ν x : AmbientSpace n)⟫_ℝ = 0 := by
    have h0 : ⟪ω₀ x, (ν x : AmbientSpace n)⟫_ℝ = 0 := by
      dsimp only [ω₀]
      rw [← hΩ₀.proj_eq x]
      exact cotangentToAmbient_orthogonal (Ω₀ x).proj (Ω₀ x).2
    rw [inner_add_left, h0, zero_add, real_inner_smul_left, hη_orth x, mul_zero]
  have hΩβ_smooth : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ Ωβ :=
    (contMDiff_ambientToCotangent n).comp (hΩ₀.smooth_ν.prodMk hωβ_smooth)
  have hcot_eq (x : N) : cotangentToAmbient (Ωβ x).proj (Ωβ x).2 = ω₀ x + β x • η x := by
    change cotangentToAmbient (ν x) (ambientToCotangent (ν x) (ω₀ x + β x • η x)) = _
    exact cotangentToAmbient_ambientToCotangent (hωβ_orth x)
  have hΩβ : IsCreator φ ν Ωβ := by
    refine isCreator_iff_ambient.mpr
      ⟨hΩβ_smooth, hΩ₀.smooth_ν, hΩ₀.smooth_supportFn, fun _ ↦ rfl, fun x v ↦ ?_⟩
    rw [hcot_eq x, inner_add_left, real_inner_smul_left, hη_ann x v, mul_zero, add_zero]
    exact hamp.2.2.2.2 x v
  have henv : IsEnvelope φ ν
      (fun x ↦ (ω₀ x + supportFn φ ν x • (ν x : AmbientSpace n)) + β x • η x) := by
    have heq : (fun x ↦ cotangentToAmbient (Ωβ x).proj (Ωβ x).2 +
          supportFn φ ν x • (ν x : AmbientSpace n)) =
        fun x ↦ (ω₀ x + supportFn φ ν x • (ν x : AmbientSpace n)) + β x • η x := by
      funext x
      rw [hcot_eq x]
      abel
    rw [← heq]
    exact hΩβ.envelope_isEnvelope
  exact ⟨hΩβ, fun _ ↦ rfl, hcot_eq, henv⟩

/-- Perturbing any envelope `f₀` of `hyperplaneFamily φ ν` by a smooth multiple `β • η` of an
ambient field orthogonal to `ν` and `dν` yields another envelope of `hyperplaneFamily φ ν`. -/
theorem isEnvelope_add_smul_of_isEnvelope {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} {f₀ : N → AmbientSpace n}
    (hf₀ : IsEnvelope φ ν f₀)
    {η : N → AmbientSpace n} (hη_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ η)
    (hη_orth : ∀ x, ⟪η x, (ν x : AmbientSpace n)⟫_ℝ = 0)
    (hη_ann : ∀ x (v : TangentSpace (𝓡 n) x),
      ⟪η x, mvfderiv (𝓡 n) (fun y ↦ (ν y : AmbientSpace n)) x v⟫_ℝ = 0)
    {β : N → ℝ} (hβ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ β) :
    IsEnvelope φ ν (fun x ↦ f₀ x + β x • η x) := by
  obtain ⟨Ω₀, hΩ₀, hf₀_eq⟩ := theorem1_part2 hf₀
  have hpert := (lemma3_4_perturbed_creator hΩ₀ hη_smooth hη_orth hη_ann hβ).2.2.2
  have heq : (fun x ↦ (cotangentToAmbient (Ω₀ x).proj (Ω₀ x).2 +
        supportFn φ ν x • (ν x : AmbientSpace n)) + β x • η x) =
      fun x ↦ f₀ x + β x • η x := by
    funext x
    rw [← hf₀_eq x]
  rwa [heq] at hpert

/-- If `hyperplaneFamily φ ν` is creative and the regular points of `ν` are not dense in `N`, then
there exist an envelope `f₀`, a point `x₀`, and a nonzero smooth perturbation `η` with `η x₀ ≠ 0`
generating an injective `ℝ`-family (hence uncountably many distinct) envelopes `f₀ + c • η`. -/
theorem exists_uncountable_envelopes_of_not_dense {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    (hcre : IsCreative φ ν)
    (hnot : ¬ Dense {x : N | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x}) :
    ∃ (f₀ η : N → AmbientSpace n) (x₀ : N),
      η x₀ ≠ 0 ∧
      (∀ β : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ β →
        IsEnvelope φ ν (fun x ↦ f₀ x + β x • η x)) ∧
      (∀ c : ℝ, IsEnvelope φ ν (fun x ↦ f₀ x + c • η x)) ∧
      Function.Injective (fun c : ℝ ↦ fun x ↦ f₀ x + c • η x) ∧
      Uncountable {f : N → AmbientSpace n | IsEnvelope φ ν f} := by
  obtain ⟨Ω₀, hΩ₀⟩ := isCreative_def.mp hcre
  obtain ⟨_, _, x₀, η, _, _, _, _, hη_smooth, _, hη_x₀, hη_orth, hη_ann⟩ :=
    lemma3_3_rank_cutoff hΩ₀.smooth_ν hnot
  let f₀ : N → AmbientSpace n :=
    fun x ↦ cotangentToAmbient (Ω₀ x).proj (Ω₀ x).2 + supportFn φ ν x • (ν x : AmbientSpace n)
  have hβ_env (β : N → ℝ) (hβ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ β) :
      IsEnvelope φ ν (fun x ↦ f₀ x + β x • η x) :=
    (lemma3_4_perturbed_creator hΩ₀ hη_smooth hη_orth hη_ann hβ).2.2.2
  have hc_env (c : ℝ) : IsEnvelope φ ν (fun x ↦ f₀ x + c • η x) :=
    hβ_env (fun _ ↦ c) contMDiff_const
  have hinj : Function.Injective (fun c : ℝ ↦ fun x ↦ f₀ x + c • η x) := by
    intro c₁ c₂ heq
    have hx₀ : f₀ x₀ + c₁ • η x₀ = f₀ x₀ + c₂ • η x₀ := congrFun heq x₀
    have hsmul : c₁ • η x₀ = c₂ • η x₀ := add_left_cancel hx₀
    have hsub : (c₁ - c₂) • η x₀ = 0 := by
      rw [sub_smul, hsmul, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hη0
    · exact sub_eq_zero.mp hc
    · exact (hη_x₀ hη0).elim
  have hunc : Uncountable {f : N → AmbientSpace n | IsEnvelope φ ν f} := by
    let ι : ℝ → {f : N → AmbientSpace n | IsEnvelope φ ν f} :=
      fun c ↦ ⟨fun x ↦ f₀ x + c • η x, hc_env c⟩
    have hι_inj : Function.Injective ι := by
      intro c₁ c₂ h
      exact hinj (congrArg Subtype.val h)
    exact hι_inj.uncountable
  exact ⟨f₀, η, x₀, hη_x₀, hβ_env, hc_env, hinj, hunc⟩

/-- **Theorem 2 ("only if" part, contrapositive)**: if `hyperplaneFamily φ ν` is creative and the
regular points of `ν` are not dense in `N`, then `hyperplaneFamily φ ν` does not create a unique
envelope. -/
theorem not_createsUniqueEnvelope_of_isCreative_of_not_dense {n : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n}
    (hcre : IsCreative φ ν)
    (hnot : ¬ Dense {x : N | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x}) :
    ¬ CreatesUniqueEnvelope φ ν := by
  rw [createsUniqueEnvelope_def]
  rintro ⟨f, _, huniq⟩
  obtain ⟨f₀, η, _, _, _, hc_env, hinj, _⟩ :=
    exists_uncountable_envelopes_of_not_dense hcre hnot
  have h01 : (0 : ℝ) = 1 :=
    hinj ((huniq _ (hc_env 0)).trans (huniq _ (hc_env 1)).symm)
  exact zero_ne_one h01

end RankCutoffAndPerturbation

/-! ### Main Theorem (Theorem 2) -/

section MainTheorem

/-- **Theorem 2**: on a Hausdorff smooth `n`-manifold without boundary `N`, a hyperplane family
`hyperplaneFamily φ ν` creates a unique envelope if and only if it is creative and the set of
regular points of `ν` is dense in `N`. -/
theorem theorem2 {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    {φ : N → AmbientSpace n} {ν : N → UnitSphere n} :
    CreatesUniqueEnvelope φ ν ↔
      IsCreative φ ν ∧ Dense {x : N | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν x} := by
  constructor
  · intro huniq
    have hcre : IsCreative φ ν := theorem1_part1.mp huniq.createsEnvelope
    refine ⟨hcre, ?_⟩
    by_contra hnot
    exact not_createsUniqueEnvelope_of_isCreative_of_not_dense hcre hnot huniq
  · rintro ⟨hcre, hdense⟩
    exact theorem2_of_isCreative_and_dense hcre hdense

end MainTheorem

/-! ### Intended-domain non-vacuity examples -/

section NonVacuityExamples

/-- Over `N = UnitSphere n` with `ν = id`, every smooth `φ : UnitSphere n → AmbientSpace n` creates
a unique envelope, witnessing the positive branch of Theorem 2 on `Sⁿ`. -/
theorem createsUniqueEnvelope_id_sphere {n : ℕ} (φ : UnitSphere n → AmbientSpace n)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ φ) :
    CreatesUniqueEnvelope φ id := by
  refine theorem2.mpr ⟨isCreative_id_sphere φ hφ, ?_⟩
  have huniv : {x : UnitSphere n | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) id x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, TauCeti.isRegularPoint_iff, mfderiv_id]
    exact Function.surjective_id
  rw [huniv]
  exact dense_univ

/-- **Cahn–Hoffman vector formula** (`N = Sⁿ`, `ν = id`): for any smooth
`φ : UnitSphere n → AmbientSpace n`, any envelope `f` of `hyperplaneFamily φ id` (which exists
uniquely by `createsUniqueEnvelope_id_sphere`) is given explicitly at every `x : UnitSphere n` by
`cotangentToAmbient x (mvfderiv (𝓡 n) (supportFn φ id) x) + supportFn φ id x • x`. -/
theorem cahn_hoffman_id_sphere {n : ℕ} {φ : UnitSphere n → AmbientSpace n}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ φ) {f : UnitSphere n → AmbientSpace n}
    (hf : IsEnvelope φ id f) (x : UnitSphere n) :
    f x = cotangentToAmbient x (mvfderiv (𝓡 n) (supportFn φ id) x) +
      supportFn φ id x • (x : AmbientSpace n) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (supportFn φ id) := contMDiff_supportFn hφ contMDiff_id
  let Ω : UnitSphere n → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) :=
    fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y (mvfderiv (𝓡 n) (supportFn φ id) y)
  have hΩ_smooth :
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ Ω := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    intro p₀
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨(contMDiff_proj (E := TangentSpace (𝓡 n))) p₀, ?_⟩
    exact ((hγ.contMDiff_mvfderiv_apply (by simp)) p₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hΩ : IsCreator φ id Ω :=
    ⟨hΩ_smooth, contMDiff_id, hγ, fun _ ↦ rfl, fun y v ↦ by
      change mvfderiv (𝓡 n) (supportFn φ id) y v =
        mvfderiv (𝓡 n) (supportFn φ id) y
          (tangentSpaceCast (𝓡 n) (id y) y (mfderiv (𝓡 n) (𝓡 n) id y v))
      rw [mfderiv_id]
      rfl⟩
  have hsurj : Function.Surjective (mfderiv (𝓡 n) (𝓡 n) id x) := by
    rw [mfderiv_id]
    exact Function.surjective_id
  exact hf.eq_creator_add_supportFn_of_surjective hΩ hsurj

/-- Over `N = EuclideanSpace ℝ (Fin (n + 1))` with constant normal `ν(x) = v₀` and constant base
`φ(x) = P`, `hyperplaneFamily φ ν` is creative yet does not create a unique envelope because
`ν` has no regular points. -/
theorem not_createsUniqueEnvelope_const_normal {n : ℕ} (P : AmbientSpace (n + 1))
    (v₀ : UnitSphere (n + 1)) :
    let φ : EuclideanSpace ℝ (Fin (n + 1)) → AmbientSpace (n + 1) := fun _ ↦ P
    let ν : EuclideanSpace ℝ (Fin (n + 1)) → UnitSphere (n + 1) := fun _ ↦ v₀
    IsCreative φ ν ∧
      ¬ Dense {x : EuclideanSpace ℝ (Fin (n + 1)) |
        TauCeti.IsRegularPoint (𝓡 (n + 1)) (𝓡 (n + 1)) ν x} ∧
      ¬ CreatesUniqueEnvelope φ ν := by
  intro φ ν
  let Ω : EuclideanSpace ℝ (Fin (n + 1)) →
      TauCeti.CotangentBundle (𝓡 (n + 1)) (UnitSphere (n + 1)) :=
    fun _ ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) v₀ 0
  have hcre : IsCreative φ ν := by
    refine isCreative_def.mpr ⟨Ω, contMDiff_const, contMDiff_const, ?_, fun _ ↦ rfl, fun x v ↦ ?_⟩
    · have hsupp : supportFn φ ν = fun _ ↦ ⟪P, (v₀ : AmbientSpace (n + 1))⟫_ℝ :=
        funext fun _ ↦ supportFn_apply _ _ _
      rw [hsupp]
      exact contMDiff_const
    · have hsupp : supportFn φ ν = fun _ ↦ ⟪P, (v₀ : AmbientSpace (n + 1))⟫_ℝ :=
        funext fun _ ↦ supportFn_apply _ _ _
      rw [hsupp, mvfderiv_const, zero_apply]
      simp [Ω]
  have hnot_dense : ¬ Dense {x : EuclideanSpace ℝ (Fin (n + 1)) |
      TauCeti.IsRegularPoint (𝓡 (n + 1)) (𝓡 (n + 1)) ν x} := by
    have hempty : {x : EuclideanSpace ℝ (Fin (n + 1)) |
        TauCeti.IsRegularPoint (𝓡 (n + 1)) (𝓡 (n + 1)) ν x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        TauCeti.isRegularPoint_iff]
      intro hsurj
      obtain ⟨u, hu⟩ := hsurj (EuclideanSpace.single 0 (1 : ℝ))
      have h0 : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) ν x = 0 := by
        dsimp only [ν]
        exact mfderiv_const
      rw [h0, zero_apply] at hu
      have hne : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ≠ 0 := by
        intro h0
        have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z 0) h0
        simp at h00
      exact hne hu.symm
    rw [hempty]
    exact fun hd ↦ by simpa using hd 0
  exact ⟨hcre, hnot_dense, not_createsUniqueEnvelope_of_isCreative_of_not_dense hcre hnot_dense⟩

end NonVacuityExamples

end Papers.arxiv_2104_01574

end

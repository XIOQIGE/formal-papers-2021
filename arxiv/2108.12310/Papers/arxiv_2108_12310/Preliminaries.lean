module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Intersections of various
   spectra of operator matrices", arXiv:2108.12310, https://arxiv.org/abs/2108.12310. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12310.Defs

import PaperLib.Analysis.Fredholm.Antidual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Transpose
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Operator.ClosedRange

/-!
# Preliminary Operator-Theoretic Lemmas for Upper Triangular Operator Matrices

This module proves the foundational functional-analytic lemmas of Section 2 of
`arXiv:2108.12310` on arbitrary complex Banach spaces:

1. **Left/right invertibility, regular operators, and embedding relations**: characterizations of
   left and right invertibility via complemented kernels/ranges, equivalence of $X \preceq Y$
   with right-invertible surjections $Y \to X$, strong embeddability from isomorphism up to a
   finite-dimensional subspace (`isStronglyEmbedded_or_of_isIsoUpToFiniteDim`), and equivalence
   of relative regularity with the complements condition
   (`isRelativelyRegular_iff_satisfiesComplementsCond`).
2. **Banach-transpose Fredholm duality and dual block matrix form**: nullity/deficiency swapping
   and extended-index negation for closed-range operators (`nullity_precomp_eq_deficiency`,
   `deficiency_precomp_eq_nullity`, `extendedIndex_precomp`), together with the index-reversed
   upper-triangular representation of `precomp ℂ (upperTriangularOp D A)`.

## Main declarations

- `Papers.arxiv_2108_12310.hasLeftInverse_iff_ker_eq_bot_and_closedComplemented_range`
- `Papers.arxiv_2108_12310.hasRightInverse_iff_range_eq_top_and_closedComplemented_ker`
- `Papers.arxiv_2108_12310.isEmbedded_iff_exists_hasRightInverse`
- `Papers.arxiv_2108_12310.isStronglyEmbedded_or_of_isIsoUpToFiniteDim`
- `Papers.arxiv_2108_12310.isRelativelyRegular_iff_satisfiesComplementsCond`
- `Papers.arxiv_2108_12310.nullity_precomp_eq_deficiency`,
  `Papers.arxiv_2108_12310.deficiency_precomp_eq_nullity`,
  `Papers.arxiv_2108_12310.extendedIndex_precomp`
- `Papers.arxiv_2108_12310.rightEssentialSpectrum_upperTriangularOp_eq`,
  `Papers.arxiv_2108_12310.rightWeylSpectrum_upperTriangularOp_eq`

## Source correspondence

- `main.tex` (Section 2, `arXiv:2108.12310`):
  - Left/right invertibility characterizations:
    `hasLeftInverse_iff_ker_eq_bot_and_closedComplemented_range`,
    `hasRightInverse_iff_range_eq_top_and_closedComplemented_ker`.
  - `\label{VEZA}`: `nullity_precomp_eq_deficiency`, `deficiency_precomp_eq_nullity`,
    `isLeftFredholm_iff_isRightFredholm_precomp`, `isRightFredholm_iff_isLeftFredholm_precomp`,
    `extendedIndex_precomp`.
  - `\label{DUALNA}`: `rightEssentialSpectrum_upperTriangularOp_eq`,
    `rightWeylSpectrum_upperTriangularOp_eq`.
  - `\label{UTAPANJE}` Remark: `isEmbedded_iff_exists_hasRightInverse`.
  - `\label{SLICNISU}`: `isStronglyEmbedded_or_of_isIsoUpToFiniteDim`.
  - `\label{KOMPLEMENTI}` Theorem and `\label{REGULARNISU}`:
    `isRelativelyRegular_iff_satisfiesComplementsCond`, `isTopCompl_of_innerInverse`.

## Formalization Notes

- None in this file; see `ErrataCounterexamples.lean` and `README.md#formalization-notes` for
  `\label{JAKOUTAPANJE}`.
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open ContinuousLinearMap Filter Module Submodule Topology

/-! ### 1. Left/Right Invertibility, Regularity, and Banach Embeddings -/

section InvertibilityAndRegularity

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- $T \in \mathcal{B}(X, Y)$ is left-invertible iff $\ker T = \{0\}$ and $\mathcal{R}(T)$ is
closed and topologically complemented in $Y$. -/
theorem hasLeftInverse_iff_ker_eq_bot_and_closedComplemented_range (T : X →L[ℂ] Y) :
    T.HasLeftInverse ↔ T.ker = ⊥ ∧ IsClosed (T.range : Set Y) ∧ T.range.ClosedComplemented := by
  refine ⟨fun hL ↦ ?_, fun ⟨hker, hclosed, hcomp⟩ ↦ ?_⟩
  · refine ⟨LinearMap.ker_eq_bot.mpr hL.injective, ?_, hL.closedComplemented_range⟩
    have : IsClosed (Set.range T) :=
      (AntilipschitzWith.of_le_mul_dist (K := ‖hL.leftInverse‖₊) fun x y ↦ by
        have hx : hL.leftInverse (T (x - y)) = x - y := hL.leftInverse_leftInverse (x - y)
        calc dist x y = ‖x - y‖ := dist_eq_norm x y
          _ = ‖hL.leftInverse (T (x - y))‖ := by rw [hx]
          _ ≤ ‖hL.leftInverse‖ * ‖T (x - y)‖ := hL.leftInverse.le_opNorm _
          _ = ‖hL.leftInverse‖₊ * dist (T x) (T y) := by
              rw [dist_eq_norm, coe_nnNorm, ← map_sub]).isClosed_range T.uniformContinuous
    simpa [LinearMap.coe_range] using this
  · obtain ⟨R', hR'⟩ := hcomp.exists_isTopCompl
    have : CompleteSpace T.range := hclosed.completeSpace_coe
    have hinj : Function.Injective T.rangeRestrict := by
      intro x₁ x₂ h
      have hx : x₁ - x₂ ∈ T.ker := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact congrArg Subtype.val h
      rw [hker] at hx
      exact sub_eq_zero.mp hx
    let e : X ≃L[ℂ] T.range :=
      ContinuousLinearEquiv.ofBijective T.rangeRestrict
        (LinearMap.ker_eq_bot.mpr hinj)
        (LinearMap.range_eq_top.mpr Set.rangeFactorization_surjective)
    refine ⟨e.symm.toContinuousLinearMap.comp (T.range.projectionOntoL R' hR'), fun x ↦ ?_⟩
    have hproj : T.range.projectionOntoL R' hR' (T x) = T.rangeRestrict x :=
      Submodule.projectionOntoL_apply_left hR' (T.rangeRestrict x)
    have hex : e x = T.rangeRestrict x := rfl
    change e.symm (T.range.projectionOntoL R' hR' (T x)) = x
    rw [hproj, ← hex]
    exact e.symm_apply_apply x

/-- $T \in \mathcal{B}(X, Y)$ is right-invertible iff $\mathcal{R}(T) = Y$ and $\ker T$ is
topologically complemented in $X$. -/
theorem hasRightInverse_iff_range_eq_top_and_closedComplemented_ker (T : X →L[ℂ] Y) :
    T.HasRightInverse ↔ T.range = ⊤ ∧ T.ker.ClosedComplemented := by
  refine ⟨fun hR ↦ ⟨LinearMap.range_eq_top.mpr hR.surjective,
    T.closedComplemented_ker_of_rightInverse hR.rightInverse hR.rightInverse_rightInverse⟩,
    fun ⟨hrange, hcomp⟩ ↦ ?_⟩
  obtain ⟨M, hM⟩ := hcomp.exists_isTopCompl
  have : CompleteSpace M := hM.isClosed'.completeSpace_coe
  let T_M : M →L[ℂ] Y := T.comp M.subtypeL
  have hinj : Function.Injective T_M :=
    LinearMap.injective_domRestrict_iff.mpr hM.isCompl.disjoint.symm
  have hsurj : Function.Surjective T_M := LinearMap.range_eq_top.mp <| by
    rw [toLinearMap_comp, LinearMap.range_comp, Submodule.toLinearMap_subtypeL,
      Submodule.range_subtype]
    have hmap_ker : Submodule.map (T : X →ₗ[ℂ] Y) T.ker = ⊥ := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_bot]
      exact ⟨by rintro ⟨x, hx, hxy⟩; subst hxy; exact hx,
        by rintro rfl; exact ⟨0, map_zero _, map_zero _⟩⟩
    calc Submodule.map (T : X →ₗ[ℂ] Y) M
        = Submodule.map (T : X →ₗ[ℂ] Y) (M ⊔ T.ker) := by
            rw [Submodule.map_sup, hmap_ker, sup_bot_eq]
      _ = Submodule.map (T : X →ₗ[ℂ] Y) ⊤ := by
            rw [sup_comm, hM.isCompl.sup_eq_top]
      _ = ⊤ := by
            rw [Submodule.map_top]
            exact hrange
  let e : M ≃L[ℂ] Y :=
    ContinuousLinearEquiv.ofBijective T_M
      (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨M.subtypeL.comp e.symm.toContinuousLinearMap, fun y ↦ ?_⟩
  have he : ∀ m : M, e m = T m := fun _ ↦ rfl
  change T (e.symm y) = y
  rw [← he]
  exact e.apply_symm_apply y

section SeminormedEmbed

variable {E F : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  [SeminormedAddCommGroup F] [NormedSpace ℂ F]

/-- $E \preceq F$ holds iff there exists a right-invertible bounded linear operator
$J_1 : F \to_L[\mathbb{C}] E$. -/
theorem isEmbedded_iff_exists_hasRightInverse :
    IsEmbedded E F ↔ ∃ J₁ : F →L[ℂ] E, J₁.HasRightInverse := by
  rw [isEmbedded_iff]
  exact ⟨fun ⟨J, g, hg⟩ ↦ ⟨g, J, hg⟩, fun ⟨J₁, g, hg⟩ ↦ ⟨g, J₁, hg⟩⟩

end SeminormedEmbed

omit [CompleteSpace X] [CompleteSpace Y] in
/-- If $T \in \mathcal{B}(X, Y)$ has an inner generalized inverse $T' \in \mathcal{B}(Y, X)$
satisfying $T T' T = T$, then $X = \ker T \oplus \mathcal{R}(T' T)$ and
$Y = \mathcal{R}(T) \oplus \ker(T T')$ topologically. -/
theorem isTopCompl_of_innerInverse {T : X →L[ℂ] Y} {T' : Y →L[ℂ] X}
    (h : T.comp (T'.comp T) = T) :
    T.ker.IsTopCompl (T'.comp T).range ∧ T.range.IsTopCompl (T.comp T').ker := by
  have hidem1 : IsIdempotentElem (T'.comp T) := by
    ext x
    exact congrArg T' (DFunLike.congr_fun h x)
  have hidem2 : IsIdempotentElem (T.comp T') := by
    ext y
    exact DFunLike.congr_fun h (T' y)
  have hker1 : (T'.comp T).ker = T.ker := by
    ext x
    simp only [LinearMap.mem_ker]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h1 : T (T' (T x)) = T x := DFunLike.congr_fun h x
      have hx0 : T' (T x) = 0 := hx
      change T x = 0
      rw [← h1, hx0, map_zero]
    · have hx0 : T x = 0 := hx
      change T' (T x) = 0
      rw [hx0, map_zero]
  have hrange2 : (T.comp T').range = T.range := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨T' y, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨T x, DFunLike.congr_fun h x⟩
  refine ⟨?_, ?_⟩
  · simpa only [hker1] using hidem1.isTopCompl.symm
  · simpa only [hrange2] using hidem2.isTopCompl

/-- Between complex Banach spaces, $T \in \mathcal{B}(X, Y)$ is relatively regular iff it
satisfies the complements condition. -/
theorem isRelativelyRegular_iff_satisfiesComplementsCond (T : X →L[ℂ] Y) :
    IsRelativelyRegular T ↔ SatisfiesComplementsCond T := by
  refine ⟨fun ⟨T', hT'⟩ ↦ ?_, fun ⟨hker, hclosed, hrange⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := isTopCompl_of_innerInverse hT'
    refine ⟨?_, h2.isClosed, ?_⟩
    · exact ⟨T.ker.projectionOntoL _ h1, fun x ↦ by simp⟩
    · exact ⟨T.range.projectionOntoL _ h2, fun y ↦ by simp⟩
  · obtain ⟨M, hM⟩ := hker.exists_isTopCompl
    obtain ⟨R', hR'⟩ := hrange.exists_isTopCompl
    have : CompleteSpace M := hM.isClosed'.completeSpace_coe
    have : CompleteSpace T.range := hclosed.completeSpace_coe
    let T_M : M →L[ℂ] T.range := (T.comp M.subtypeL).codRestrict T.range fun m ↦ ⟨m.1, rfl⟩
    have hinj : Function.Injective T_M := by
      intro m₁ m₂ hm
      have hsub : (m₁ : X) - (m₂ : X) ∈ T.ker ⊓ M := by
        refine ⟨?_, M.sub_mem m₁.2 m₂.2⟩
        change T ((m₁ : X) - (m₂ : X)) = 0
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hm
      rw [hM.isCompl.inf_eq_bot] at hsub
      exact Subtype.ext (sub_eq_zero.mp (by simpa using hsub))
    have hsurj : Function.Surjective T_M := by
      rintro ⟨y, x, rfl⟩
      have hx := Submodule.projectionL_add_projectionL_eq_self hM.symm x
      refine ⟨M.projectionOntoL T.ker hM.symm x, Subtype.ext ?_⟩
      have hker0 : T (T.ker.projectionL M hM x) = 0 :=
        (T.ker.projectionOntoL M hM x).2
      calc T (M.projectionL T.ker hM.symm x)
          = T (M.projectionL T.ker hM.symm x) + T (T.ker.projectionL M hM x) := by
              rw [hker0, add_zero]
        _ = T x := by rw [← map_add, hx]
    let e : M ≃L[ℂ] T.range :=
      ContinuousLinearEquiv.ofBijective T_M
        (LinearMap.ker_eq_bot.mpr hinj)
        (LinearMap.range_eq_top.mpr hsurj)
    let T' : Y →L[ℂ] X :=
      M.subtypeL.comp (e.symm.toContinuousLinearMap.comp (T.range.projectionOntoL R' hR'))
    refine ⟨T', ContinuousLinearMap.ext fun x ↦ ?_⟩
    have hproj : T.range.projectionOntoL R' hR' (T x) = T.rangeRestrict x :=
      Submodule.projectionOntoL_apply_left hR' (T.rangeRestrict x)
    have he : ∀ m : M, (e m : Y) = T m := fun _ ↦ rfl
    have happly : T' (T x) = (e.symm (T.rangeRestrict x) : X) := by
      simp [T', hproj]
    calc T (T' (T x)) = T (e.symm (T.rangeRestrict x) : X) := by rw [happly]
      _ = (e (e.symm (T.rangeRestrict x)) : Y) := (he _).symm
      _ = (T.rangeRestrict x : Y) := congrArg Subtype.val (e.apply_symm_apply _)
      _ = T x := rfl

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma isStronglyEmbedded_of_isIsoUpToFiniteDim_of_finrank_le
    {X₀ F₁ : Submodule ℂ X} {Y₀ F₂ : Submodule ℂ Y}
    (hX : X₀.IsTopCompl F₁) (hY : Y₀.IsTopCompl F₂)
    (hF₁ : FiniteDimensional ℂ F₁) (hF₂ : FiniteDimensional ℂ F₂)
    (e : X₀ ≃L[ℂ] Y₀) (hle : finrank ℂ F₁ ≤ finrank ℂ F₂) :
    IsStronglyEmbedded X Y := by
  let b₁ := Module.finBasis ℂ F₁
  let b₂ := Module.finBasis ℂ F₂
  let embFin : Fin (finrank ℂ F₁) ↪ Fin (finrank ℂ F₂) := Fin.castLEEmb hle
  let fₗ : F₁ →ₗ[ℂ] F₂ := b₁.constr ℂ fun i ↦ b₂ (embFin i)
  let gₗ : F₂ →ₗ[ℂ] F₁ := b₂.constr ℂ fun j ↦
    if h : ∃ i, embFin i = j then b₁ (Classical.choose h) else 0
  let f : F₁ →L[ℂ] F₂ := fₗ.toContinuousLinearMap
  let g : F₂ →L[ℂ] F₁ := gₗ.toContinuousLinearMap
  have hgf_comp : gₗ.comp fₗ = LinearMap.id := by
    refine b₁.ext fun i ↦ ?_
    have hex : ∃ i₀, embFin i₀ = embFin i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := embFin.injective (Classical.choose_spec hex)
    simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq, fₗ, b₁.constr_basis,
      gₗ, b₂.constr_basis, dite_eq_left_of_eq_true (eq_true hex), hch]
  have hgf : Function.LeftInverse g f := fun v ↦
    LinearMap.congr_fun hgf_comp v
  let φ : X₀ × F₁ →L[ℂ] Y₀ × F₂ := e.toContinuousLinearMap.prodMap f
  let ψ : Y₀ × F₂ →L[ℂ] X₀ × F₁ := e.symm.toContinuousLinearMap.prodMap g
  let eX := X₀.prodEquivOfIsTopCompl F₁ hX
  let eY := Y₀.prodEquivOfIsTopCompl F₂ hY
  let J : X →L[ℂ] Y := (eY.toContinuousLinearMap.comp φ).comp eX.symm.toContinuousLinearMap
  let L : Y →L[ℂ] X := (eX.toContinuousLinearMap.comp ψ).comp eY.symm.toContinuousLinearMap
  refine ⟨J, ⟨L, fun x ↦ ?_⟩, ?_⟩
  · have hφψ : ψ (φ (eX.symm x)) = eX.symm x := by
      ext <;> simp [φ, ψ, hgf _]
    change eX (ψ (eY.symm (eY (φ (eX.symm x))))) = x
    rw [eY.symm_apply_apply, hφψ, eX.apply_symm_apply]
  · have hsup : J.range ⊔ F₂ = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨⟨y₀, f₂⟩, rfl⟩ := eY.surjective y
      have hy₀ : eY (y₀, 0) ∈ J.range := by
        refine ⟨eX (e.symm y₀, 0), ?_⟩
        change eY (φ (eX.symm (eX (e.symm y₀, 0)))) = eY (y₀, 0)
        rw [eX.symm_apply_apply]
        congr 1
        ext <;> simp [φ, f]
      have hf₂ : eY (0, f₂) ∈ F₂ := by
        simp [eY, Submodule.coe_prodEquivOfIsTopCompl]
      have hsplit : eY (y₀, f₂) = eY (y₀, 0) + eY (0, f₂) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rw [hsplit]
      exact Submodule.add_mem_sup hy₀ hf₂
    let q : F₂ →ₗ[ℂ] Y ⧸ J.range := J.range.mkQ.comp F₂.subtype
    have hq_surj : Function.Surjective q := by
      intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J.range z
      have hy : y ∈ J.range ⊔ F₂ := hsup ▸ Submodule.mem_top
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
      refine ⟨⟨v, hv⟩, ?_⟩
      simp [q, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero J.range).mpr hu]
    exact Module.Finite.of_surjective q hq_surj

omit [CompleteSpace X] [CompleteSpace Y] in
/-- If two Banach spaces $X$ and $Y$ are isomorphic up to a finite-dimensional subspace, then at
least one of them is strongly embedded into the other ($X \preceq_s Y \lor Y \preceq_s X$). -/
theorem isStronglyEmbedded_or_of_isIsoUpToFiniteDim (h : IsIsoUpToFiniteDim X Y) :
    IsStronglyEmbedded X Y ∨ IsStronglyEmbedded Y X := by
  obtain ⟨X₀, F₁, Y₀, F₂, hX, hY, hF₁, hF₂, ⟨e⟩⟩ := h
  rcases le_total (finrank ℂ F₁) (finrank ℂ F₂) with hle | hge
  · exact Or.inl (isStronglyEmbedded_of_isIsoUpToFiniteDim_of_finrank_le hX hY hF₁ hF₂ e hle)
  · exact Or.inr (isStronglyEmbedded_of_isIsoUpToFiniteDim_of_finrank_le hY hX hF₂ hF₁ e.symm hge)

end InvertibilityAndRegularity

/-! ### 2. Banach Transpose Fredholm Duality and Dual Upper Triangular Matrix -/

section TransposeDuality

universe u₁ v₁ u₂ v₂

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Two continuous linear maps with linearly equivalent kernels have equal `nullity`. -/
theorem nullity_eq_of_ker_linearEquiv
    {E₁ : Type u₁} {F₁ : Type v₁} {E₂ : Type u₂} {F₂ : Type v₂}
    [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
    [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
    [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂]
    {T₁ : E₁ →L[ℂ] F₁} {T₂ : E₂ →L[ℂ] F₂}
    (e : T₁.ker ≃ₗ[ℂ] T₂.ker) :
    T₁.nullity = T₂.nullity := by
  have h1 : T₁.nullity = Cardinal.toENat (Cardinal.lift.{u₂, u₁} (Module.rank ℂ T₁.ker)) := by
    rw [T₁.nullity_def, LinearMap.nullity_def, Cardinal.toENat_lift]
  have h2 : T₂.nullity = Cardinal.toENat (Cardinal.lift.{u₁, u₂} (Module.rank ℂ T₂.ker)) := by
    rw [T₂.nullity_def, LinearMap.nullity_def, Cardinal.toENat_lift]
  rw [h1, h2]
  exact congrArg Cardinal.toENat e.lift_rank_eq

/-- Two continuous linear maps with linearly equivalent cokernels have equal `deficiency`. -/
theorem deficiency_eq_of_coker_linearEquiv
    {E₁ : Type u₁} {F₁ : Type v₁} {E₂ : Type u₂} {F₂ : Type v₂}
    [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
    [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
    [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂]
    {T₁ : E₁ →L[ℂ] F₁} {T₂ : E₂ →L[ℂ] F₂}
    (e : (F₁ ⧸ T₁.range) ≃ₗ[ℂ] (F₂ ⧸ T₂.range)) :
    T₁.deficiency = T₂.deficiency := by
  have h1 : T₁.deficiency =
      Cardinal.toENat (Cardinal.lift.{v₂, v₁} (Module.rank ℂ (F₁ ⧸ T₁.range))) := by
    rw [T₁.deficiency_def, LinearMap.deficiency_def, Cardinal.toENat_lift]
  have h2 : T₂.deficiency =
      Cardinal.toENat (Cardinal.lift.{v₁, v₂} (Module.rank ℂ (F₂ ⧸ T₂.range))) := by
    rw [T₂.deficiency_def, LinearMap.deficiency_def, Cardinal.toENat_lift]
  rw [h1, h2]
  exact congrArg Cardinal.toENat e.lift_rank_eq

private lemma not_finite_strongDual_of_not_finiteDimensional
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (hV : ¬ FiniteDimensional ℂ V) :
    ¬ Module.Finite ℂ (V →L[ℂ] ℂ) := fun hfin ↦ by
  have : Module.Finite ℂ (V →L[ℂ] ℂ) := hfin
  let φ : V →ₗ[ℂ] Module.Dual ℂ (V →L[ℂ] ℂ) :=
    (ContinuousLinearMap.coeLM ℂ).comp (NormedSpace.inclusionInDoubleDual ℂ V).toLinearMap
  have hinj : Function.Injective φ := fun x y hxy ↦
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun f ↦ LinearMap.congr_fun hxy f
  exact hV (Module.Finite.of_injective φ hinj)

private lemma finiteDimensional_strongDual_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    FiniteDimensional ℂ (StrongDual ℂ V) ↔ FiniteDimensional ℂ V := by
  refine ⟨fun h ↦ by_contra fun hV ↦ not_finite_strongDual_of_not_finiteDimensional hV h,
    fun hV ↦ Module.Finite.of_injective (ContinuousLinearMap.coeLM ℂ)
      fun _ _ h ↦ ContinuousLinearMap.coe_injective h⟩

private lemma rank_strongDual_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : Module.rank ℂ (StrongDual ℂ V) = Module.rank ℂ V := by
  let e : StrongDual ℂ V ≃ₗ[ℂ] Module.Dual ℂ V :=
    LinearEquiv.ofBijective (ContinuousLinearMap.coeLM ℂ)
      ⟨fun _ _ h ↦ ContinuousLinearMap.coe_injective h,
       fun f ↦ ⟨f.toContinuousLinearMap, rfl⟩⟩
  rw [e.rank_eq, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank, Subspace.dual_finrank_eq]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- For a closed-range bounded operator $T \in \mathcal{B}(X, Y)$ between complex Banach spaces,
$\alpha(T') = \beta(T)$. -/
theorem nullity_precomp_eq_deficiency (T : X →L[ℂ] Y) (hclosed : IsClosed (T.range : Set Y)) :
    (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).nullity = T.deficiency := by
  let : NormedAddCommGroup (Y ⧸ T.range) := Submodule.Quotient.normedAddCommGroup T.range
  let : NormedSpace ℂ (Y ⧸ T.range) := Submodule.Quotient.normedSpace T.range ℂ
  let liftDual :
      (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).ker → StrongDual ℂ (Y ⧸ T.range) :=
    fun g ↦
      { toFun := T.range.liftQ (g : StrongDual ℂ Y).toLinearMap (by
          rintro _ ⟨x, rfl⟩
          exact DFunLike.congr_fun (LinearMap.mem_ker.mp g.2) x)
        map_add' := fun a b ↦ map_add _ a b
        map_smul' := fun c a ↦ map_smul _ c a
        cont := (T.range.isQuotientMap_mkQ).continuous_iff.mpr (g : StrongDual ℂ Y).cont }
  have hker_iso :
      (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).ker ≃ₗ[ℂ]
        StrongDual ℂ (Y ⧸ T.range) :=
    LinearEquiv.ofBijective
      { toFun := liftDual
        map_add' := fun g₁ g₂ ↦ by
          ext q; obtain ⟨y, rfl⟩ := T.range.mkQ_surjective q; rfl
        map_smul' := fun c g ↦ by
          ext q; obtain ⟨y, rfl⟩ := T.range.mkQ_surjective q; rfl }
      ⟨fun g₁ g₂ h ↦ Subtype.ext <| ContinuousLinearMap.ext fun y ↦
        DFunLike.congr_fun h (T.range.mkQ y),
       fun ψ ↦ ⟨⟨ψ.comp T.range.mkQL, by
         rw [LinearMap.mem_ker]
         ext x
         change ψ (T.range.mkQL (T x)) = 0
         have hx : T.range.mkQL (T x) = 0 :=
           (Submodule.Quotient.mk_eq_zero T.range).mpr ⟨x, rfl⟩
         rw [hx, map_zero]⟩,
        by ext q; obtain ⟨y, rfl⟩ := T.range.mkQ_surjective q; rfl⟩⟩
  let P := (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)
  by_cases hcoker : T.range.CoFG
  · have : FiniteDimensional ℂ (Y ⧸ T.range) := hcoker
    rw [P.nullity_def, T.deficiency_def, LinearMap.nullity_def, LinearMap.deficiency_def,
      hker_iso.rank_eq, rank_strongDual_eq]
  · have hnfin : ¬ FiniteDimensional ℂ (Y ⧸ T.range) := hcoker
    have hnfin' : ¬ FiniteDimensional ℂ P.ker := fun hfin' ↦
      have : FiniteDimensional ℂ P.ker := hfin'
      hnfin ((finiteDimensional_strongDual_iff).mp (Module.Finite.equiv hker_iso))
    rw [(P.nullity_eq_top_iff).mpr hnfin', (T.deficiency_eq_top_iff).mpr hcoker]

/-- For a closed-range bounded operator $T \in \mathcal{B}(X, Y)$ between complex Banach spaces,
$\beta(T') = \alpha(T)$. -/
theorem deficiency_precomp_eq_nullity (T : X →L[ℂ] Y) (hclosed : IsClosed (T.range : Set Y)) :
    (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).deficiency = T.nullity := by
  let P := (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)
  have hcoker_iso : (StrongDual ℂ X ⧸ P.range) ≃ₗ[ℂ] StrongDual ℂ T.ker := by
    refine LinearEquiv.ofBijective
      (P.range.liftQ
        { toFun := fun f ↦ f.comp T.ker.subtypeL
          map_add' := fun f₁ f₂ ↦ by ext x; rfl
          map_smul' := fun c f ↦ by ext x; rfl }
        (by
          rintro _ ⟨g, rfl⟩
          ext ⟨x, hx⟩
          change g (T x) = 0
          have hx0 : T x = 0 := hx
          rw [hx0, map_zero]))
      ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_,
       fun ψ ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective P.range q
      rw [Submodule.Quotient.mk_eq_zero, T.range_precomp_eq_orthogonalBilin_ker hclosed]
      refine Submodule.mem_orthogonalBilin.mpr fun x hx ↦ ?_
      exact DFunLike.congr_fun hq ⟨x, hx⟩
    · obtain ⟨F, hF, -⟩ := exists_extension_norm_eq T.ker ψ
      refine ⟨Submodule.Quotient.mk F, ContinuousLinearMap.ext fun ⟨x, hx⟩ ↦ ?_⟩
      exact hF ⟨x, hx⟩
  by_cases hker : FiniteDimensional ℂ T.ker
  · rw [P.deficiency_def, T.nullity_def, LinearMap.deficiency_def, LinearMap.nullity_def,
      hcoker_iso.rank_eq, rank_strongDual_eq]
  · have hnfin' : ¬ P.range.CoFG := fun hcofg ↦
      hker ((finiteDimensional_strongDual_iff).mp (hcoker_iso.finiteDimensional))
    rw [(deficiency_eq_top_iff P).mpr hnfin', (nullity_eq_top_iff T).mpr hker]

/-- Between complex Banach spaces, $T \in \Phi_l(X, Y)$ iff $T' \in \Phi_r(Y', X')$. -/
theorem isLeftFredholm_iff_isRightFredholm_precomp (T : X →L[ℂ] Y) :
    IsLeftFredholm T ↔ IsRightFredholm (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) := by
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · rw [isRightFredholm_def, deficiency_precomp_eq_nullity T hL.2]
    exact hL.1
  · have : FiniteDimensional ℂ (StrongDual ℂ X ⧸
        (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).range) :=
      (isRightFredholm_iff _).mp hR
    have hclosed' : IsClosed
        ((precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).range : Set (StrongDual ℂ X)) :=
      (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).isClosed_range_of_finite_coker
    have hclosed : IsClosed (T.range : Set Y) := (isClosed_range_precomp_iff T).mp hclosed'
    refine ⟨?_, hclosed⟩
    rw [← deficiency_precomp_eq_nullity T hclosed]
    exact hR

/-- Between complex Banach spaces, $T \in \Phi_r(X, Y)$ iff $T' \in \Phi_l(Y', X')$. -/
theorem isRightFredholm_iff_isLeftFredholm_precomp (T : X →L[ℂ] Y) :
    IsRightFredholm T ↔ IsLeftFredholm (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) := by
  refine ⟨fun hR ↦ ?_, fun hL ↦ ?_⟩
  · have : FiniteDimensional ℂ (Y ⧸ T.range) := (isRightFredholm_iff T).mp hR
    have hclosed : IsClosed (T.range : Set Y) := T.isClosed_range_of_finite_coker
    refine ⟨?_, isClosed_range_precomp_of_isClosed_range T hclosed⟩
    rw [nullity_precomp_eq_deficiency T hclosed]
    exact hR
  · have hclosed : IsClosed (T.range : Set Y) := (isClosed_range_precomp_iff T).mp hL.2
    rw [isRightFredholm_def, ← nullity_precomp_eq_deficiency T hclosed]
    exact hL.1

/-- For a closed-range bounded operator $T \in \mathcal{B}(X, Y)$ between complex Banach spaces,
$\mathrm{ind}_{\mathrm{ext}}(T') = -\mathrm{ind}_{\mathrm{ext}}(T)$. -/
theorem extendedIndex_precomp (T : X →L[ℂ] Y) (hclosed : IsClosed (T.range : Set Y)) :
    (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).extendedIndex = -T.extendedIndex := by
  let P := (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)
  have hnul := nullity_precomp_eq_deficiency T hclosed
  have hdef := deficiency_precomp_eq_nullity T hclosed
  have hker_iff : FiniteDimensional ℂ P.ker ↔ T.range.CoFG := by
    rw [← P.nullity_lt_top_iff, hnul, T.deficiency_lt_top_iff]
  have hcoker_iff : P.range.CoFG ↔ FiniteDimensional ℂ T.ker := by
    rw [← P.deficiency_lt_top_iff, hdef, T.nullity_lt_top_iff]
  by_cases hker : FiniteDimensional ℂ T.ker <;> by_cases hcoker : T.range.CoFG
  · have hfred : T.IsFredholm := .of_finite_ker_coker T hker hcoker
    rw [extendedIndex_of_isFredholm hfred, extendedIndex_of_isFredholm hfred.precomp,
      index_precomp hfred]
    push_cast; rfl
  · rw [(extendedIndex_eq_bot_iff T).mpr ⟨hker, hcoker⟩,
      (extendedIndex_eq_top_iff P).mpr ⟨mt hker_iff.mp hcoker, hcoker_iff.mpr hker⟩,
      EReal.neg_bot]
  · rw [(extendedIndex_eq_top_iff T).mpr ⟨hker, hcoker⟩,
      (extendedIndex_eq_bot_iff P).mpr ⟨hker_iff.mpr hcoker, mt hcoker_iff.mp hker⟩,
      EReal.neg_top]
  · change P.extendedIndex = -T.extendedIndex
    simp [extendedIndex_def, P, hker, hcoker, mt hker_iff.mp hcoker, mt hcoker_iff.mp hker]

/-- Between complex Banach spaces, $T \in \Phi_l^-(X, Y)$ iff $T' \in \Phi_r^+(Y', X')$. -/
theorem isLeftWeyl_iff_isRightWeyl_precomp (T : X →L[ℂ] Y) :
    IsLeftWeyl T ↔ IsRightWeyl (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) := by
  rw [isLeftWeyl_iff, isRightWeyl_iff]
  refine ⟨fun ⟨hL, hle⟩ ↦ ?_, fun ⟨hR, hle⟩ ↦ ?_⟩
  · refine ⟨(isLeftFredholm_iff_isRightFredholm_precomp T).mp hL, ?_⟩
    rw [deficiency_precomp_eq_nullity T hL.2, nullity_precomp_eq_deficiency T hL.2]
    exact hle
  · have hL := (isLeftFredholm_iff_isRightFredholm_precomp T).mpr hR
    rw [deficiency_precomp_eq_nullity T hL.2, nullity_precomp_eq_deficiency T hL.2] at hle
    exact ⟨hL, hle⟩

/-- Between complex Banach spaces, $T \in \Phi_r^+(X, Y)$ iff $T' \in \Phi_l^-(Y', X')$. -/
theorem isRightWeyl_iff_isLeftWeyl_precomp (T : X →L[ℂ] Y) :
    IsRightWeyl T ↔ IsLeftWeyl (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) := by
  rw [isRightWeyl_iff, isLeftWeyl_iff]
  refine ⟨fun ⟨hR, hle⟩ ↦ ?_, fun ⟨hL, hle⟩ ↦ ?_⟩
  · have : FiniteDimensional ℂ (Y ⧸ T.range) := (isRightFredholm_iff T).mp hR
    have hclosed : IsClosed (T.range : Set Y) := T.isClosed_range_of_finite_coker
    refine ⟨(isRightFredholm_iff_isLeftFredholm_precomp T).mp hR, ?_⟩
    rw [nullity_precomp_eq_deficiency T hclosed, deficiency_precomp_eq_nullity T hclosed]
    exact hle
  · have hR := (isRightFredholm_iff_isLeftFredholm_precomp T).mpr hL
    have : FiniteDimensional ℂ (Y ⧸ T.range) := (isRightFredholm_iff T).mp hR
    have hclosed : IsClosed (T.range : Set Y) := T.isClosed_range_of_finite_coker
    rw [nullity_precomp_eq_deficiency T hclosed, deficiency_precomp_eq_nullity T hclosed] at hle
    exact ⟨hR, hle⟩

end TransposeDuality

/-! ### 3. Dual Upper Triangular Matrix Identification -/

section DualUpperTriangular

variable {n : ℕ} {X : Fin n → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]

/-- Canonical Banach isomorphism identifying `StrongDual ℂ (∀ i, X i)` with the index-reversed
product `∀ i, StrongDual ℂ (X (Fin.rev i))`. -/
noncomputable def strongDualPiRevEquiv (X : Fin n → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] :
    StrongDual ℂ (∀ i, X i) ≃L[ℂ] (∀ i, StrongDual ℂ (X (Fin.rev i))) where
  toFun f i := f.comp (ContinuousLinearMap.single ℂ X (Fin.rev i))
  invFun g := ∑ i : Fin n, (g i).comp (ContinuousLinearMap.proj (Fin.rev i))
  left_inv f := by
    ext x
    simp only [sum_apply, comp_apply, proj_apply, single_apply]
    conv_rhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    have hrev :
        (∑ i : Fin n, f (Pi.single (Fin.revPerm i) (x (Fin.revPerm i)))) =
          ∑ i : Fin n, f (Pi.single i (x i)) :=
      Equiv.sum_comp Fin.revPerm fun i ↦ f (Pi.single i (x i))
    exact hrev
  right_inv g := by
    ext i v
    simp only [comp_apply, single_apply, sum_apply, proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hrev : Fin.rev j ≠ Fin.rev i := Fin.rev_injective.ne hji
      simp [hrev]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_add' f₁ f₂ := by ext i v; rfl
  map_smul' c f := by ext i v; rfl
  continuous_toFun := continuous_pi fun i ↦
    (ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.single ℂ X (Fin.rev i))).continuous
  continuous_invFun := by
    have hsum_cont : ∀ s : Finset (Fin n),
        Continuous fun g : ∀ i, StrongDual ℂ (X (Fin.rev i)) ↦
          ∑ i ∈ s, (g i).comp (ContinuousLinearMap.proj (Fin.rev i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact
          ((ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.proj (Fin.rev a))).continuous.comp
            (continuous_apply a)).add ih
    exact hsum_cont Finset.univ

/-- The index-reversed transpose tuple $A^\# \in \mathcal{B}_n$ on
`fun i ↦ StrongDual ℂ (X (Fin.rev i))` associated to $A \in \mathcal{B}_n$. -/
noncomputable def dualUpperTriangularTuple
    (A : UpperTriangularTuple X) :
    UpperTriangularTuple (fun i ↦ StrongDual ℂ (X (Fin.rev i))) :=
  fun i j hij ↦
    (precomp ℂ (A (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)) :
      StrongDual ℂ (X (Fin.rev j)) →L[ℂ] StrongDual ℂ (X (Fin.rev i)))

/-- Under `strongDualPiRevEquiv X`, the Banach transpose `precomp ℂ (upperTriangularOp D A)` is
intertwined with `upperTriangularOp` of the reversed dual diagonals and
`dualUpperTriangularTuple A`. -/
theorem strongDualPiRevEquiv_comp_precomp_upperTriangularOp
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    (strongDualPiRevEquiv X).toContinuousLinearMap.comp
        (precomp ℂ (upperTriangularOp D A) :
          StrongDual ℂ (∀ i, X i) →L[ℂ] StrongDual ℂ (∀ i, X i)) =
      (upperTriangularOp
        (fun i ↦ (precomp ℂ (D (Fin.rev i)) :
          StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))))
        (dualUpperTriangularTuple A)).comp
        (strongDualPiRevEquiv X).toContinuousLinearMap := by
  ext f i v
  have hvec : upperTriangularOp D A (Pi.single (Fin.rev i) v) =
      Pi.single (Fin.rev i) (D (Fin.rev i) v) +
        ∑ j : Fin n, if h : i < j then
          Pi.single (Fin.rev j) (A (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr h) v)
        else 0 := by
    ext k
    simp only [upperTriangularOp_apply, Pi.add_apply]
    by_cases hki : k = Fin.rev i
    · have hsum0 :
          (∑ j : Fin n, if h : Fin.rev i < j then A (Fin.rev i) j h (Pi.single (Fin.rev i) v j)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hij
        · have hne : j ≠ Fin.rev i := hij.ne'
          simp [hne]
        · rfl
      have hsum1 :
          (∑ j : Fin n, if h : i < j then
            Pi.single (Fin.rev j) (A (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr h) v)
          else 0) (Fin.rev i) = 0 := by
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hij
        · have hne : Fin.rev i ≠ Fin.rev j := Fin.rev_injective.ne hij.ne
          simp [hne]
        · rfl
      rw [hki, Pi.single_eq_same, Pi.single_eq_same, hsum0, hsum1]
    · simp only [Pi.single_eq_of_ne hki, map_zero, zero_add]
      have h_lhs :
          (∑ m : Fin n, if h : k < m then A k m h (Pi.single (Fin.rev i) v m) else 0) =
            if h : k < Fin.rev i then A k (Fin.rev i) h v else 0 := by
        rw [Finset.sum_eq_single (Fin.rev i)]
        · simp
        · intro m _ hmi
          split_ifs with hkm
          · simp [Pi.single_eq_of_ne hmi]
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have h_rhs :
          (∑ j : Fin n, if h : i < j then
            Pi.single (Fin.rev j) (A (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr h) v)
          else 0) k =
            if h : k < Fin.rev i then A k (Fin.rev i) h v else 0 := by
        rw [Finset.sum_apply, Finset.sum_eq_single (Fin.rev k)]
        · have hrevk : Fin.rev (Fin.rev k) = k := Fin.rev_rev k
          by_cases hik : i < Fin.rev k
          · have hki' : k < Fin.rev i := by
              simpa [hrevk] using Fin.rev_lt_rev.mpr hik
            simp only [dite_eq_left hik, dite_eq_left hki']
            have h_aux : ∀ (b : Fin n) (hb : b = k) (hab : b < Fin.rev i),
                Pi.single b (A b (Fin.rev i) hab v) k = A k (Fin.rev i) (hb ▸ hab) v := by
              intro b hb hab
              subst hb
              simp
            exact h_aux (Fin.rev (Fin.rev k)) hrevk _
          · have hki' : ¬ k < Fin.rev i := fun h ↦ hik (by
              simpa [hrevk] using Fin.rev_lt_rev.mpr h)
            simp [hik, hki']
        · intro j _ hjk
          split_ifs with hij
          · have hne : k ≠ Fin.rev j := fun h ↦ hjk (by rw [h, Fin.rev_rev])
            simp [Pi.single_eq_of_ne hne]
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [h_lhs, h_rhs]
  have h_ev : ∀ (g : StrongDual ℂ (∀ i, X i)) (j : Fin n) (w : X j.rev),
      strongDualPiRevEquiv X g j w = g (Pi.single j.rev w) := fun _ _ _ ↦ rfl
  change (strongDualPiRevEquiv X (precomp ℂ (upperTriangularOp D A) f) i) v =
    (upperTriangularOp
      (fun i ↦ (precomp ℂ (D (Fin.rev i)) :
        StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))))
      (dualUpperTriangularTuple A) (strongDualPiRevEquiv X f) i) v
  simp only [upperTriangularOp_apply, dualUpperTriangularTuple, add_apply, sum_apply,
    comp_apply, precomp_apply, h_ev]
  rw [hvec, map_add, map_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs with hij
  · rfl
  · simp

private lemma isLeftFredholm_iff_of_comp_eq
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (e : E ≃L[ℂ] F)
    (hconj : e.toContinuousLinearMap.comp P = Q.comp e.toContinuousLinearMap) :
    IsLeftFredholm P ↔ IsLeftFredholm Q := by
  have hP_eq : P = (e.symm.toContinuousLinearMap.comp Q).comp e.toContinuousLinearMap := by
    ext x
    have h1 := DFunLike.congr_fun hconj x
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h1 ⊢
    rw [← h1, e.symm_apply_apply]
  have hQ_eq : Q = (e.toContinuousLinearMap.comp P).comp e.symm.toContinuousLinearMap := by
    ext y
    have h1 := DFunLike.congr_fun hconj (e.symm y)
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h1 ⊢
    exact h1.symm
  rw [isLeftFredholm_iff_isUpperSemiFredholm, isLeftFredholm_iff_isUpperSemiFredholm]
  refine ⟨fun hP ↦ ?_, fun hQ ↦ ?_⟩
  · rw [hQ_eq]
    exact e.isFredholm.isUpperSemiFredholm.comp (hP.comp e.symm.isFredholm.isUpperSemiFredholm)
  · rw [hP_eq]
    exact e.symm.isFredholm.isUpperSemiFredholm.comp (hQ.comp e.isFredholm.isUpperSemiFredholm)

/-- For any $A \in \mathcal{B}_n$, $\sigma_{re}(T_n^d(A)) = \sigma_{le}(T_n^{d'}(A^\#))$ on the
reversed dual spaces. -/
theorem rightEssentialSpectrum_upperTriangularOp_eq
    [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    rightEssentialSpectrum (upperTriangularOp D A) =
      leftEssentialSpectrum
        (upperTriangularOp
          (fun i ↦ (precomp ℂ (D (Fin.rev i)) :
            StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))))
          (dualUpperTriangularTuple A)) := by
  ext μ
  rw [mem_rightEssentialSpectrum_iff, mem_leftEssentialSpectrum_iff, not_iff_not,
    isRightFredholm_iff_isLeftFredholm_precomp]
  let e : StrongDual ℂ (∀ i, X i) ≃L[ℂ] (∀ i, StrongDual ℂ (X (Fin.rev i))) :=
    strongDualPiRevEquiv X
  have hinter : e.toContinuousLinearMap.comp
      (precomp ℂ (shiftOp (upperTriangularOp D A) μ) :
        StrongDual ℂ (∀ i, X i) →L[ℂ] StrongDual ℂ (∀ i, X i)) =
      (shiftOp
        (upperTriangularOp
          (fun i ↦ (precomp ℂ (D (Fin.rev i)) :
            StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))))
          (dualUpperTriangularTuple A)) μ).comp e.toContinuousLinearMap := by
    have hpre : (precomp ℂ (shiftOp (upperTriangularOp D A) μ) :
        StrongDual ℂ (∀ i, X i) →L[ℂ] StrongDual ℂ (∀ i, X i)) =
        μ • 1 - precomp ℂ (upperTriangularOp D A) := by
      ext f x
      simp only [precomp_apply, comp_apply, shiftOp_apply, sub_apply, smul_apply,
        one_apply_eq_self, map_sub, map_smul]
    have hcomp := strongDualPiRevEquiv_comp_precomp_upperTriangularOp D A
    ext f i v
    have h1 := DFunLike.congr_fun (congrFun (DFunLike.congr_fun hcomp f) i) v
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h1
    simp only [hpre, comp_apply, sub_apply, smul_apply, one_apply_eq_self,
      ContinuousLinearEquiv.coe_coe, shiftOp_apply, Pi.sub_apply, Pi.smul_apply]
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
    exact congrArg₂ (· - ·) rfl h1
  exact isLeftFredholm_iff_of_comp_eq e hinter

/-- For any $A \in \mathcal{B}_n$, $\sigma_{rw}(T_n^d(A)) = \sigma_{lw}(T_n^{d'}(A^\#))$ on the
reversed dual spaces. -/
theorem rightWeylSpectrum_upperTriangularOp_eq
    [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    rightWeylSpectrum (upperTriangularOp D A) =
      leftWeylSpectrum
        (upperTriangularOp
          (fun i ↦ (precomp ℂ (D (Fin.rev i)) :
            StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))))
          (dualUpperTriangularTuple A)) := by
  ext μ
  rw [mem_rightWeylSpectrum_iff, mem_leftWeylSpectrum_iff, not_iff_not,
    isRightWeyl_iff_isLeftWeyl_precomp]
  let e : StrongDual ℂ (∀ i, X i) ≃L[ℂ] (∀ i, StrongDual ℂ (X (Fin.rev i))) :=
    strongDualPiRevEquiv X
  have hconj : e.toContinuousLinearMap.comp
      (precomp ℂ (shiftOp (upperTriangularOp D A) μ) :
        StrongDual ℂ (∀ i, X i) →L[ℂ] StrongDual ℂ (∀ i, X i)) =
      (shiftOp
        (upperTriangularOp
          (fun i ↦ (precomp ℂ (D (Fin.rev i)) :
            StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))))
          (dualUpperTriangularTuple A)) μ).comp e.toContinuousLinearMap := by
    have hpre : (precomp ℂ (shiftOp (upperTriangularOp D A) μ) :
        StrongDual ℂ (∀ i, X i) →L[ℂ] StrongDual ℂ (∀ i, X i)) =
        μ • 1 - precomp ℂ (upperTriangularOp D A) := by
      ext f x
      simp only [precomp_apply, comp_apply, shiftOp_apply, sub_apply, smul_apply,
        one_apply_eq_self, map_sub, map_smul]
    have hcomp := strongDualPiRevEquiv_comp_precomp_upperTriangularOp D A
    ext f i v
    have h1 := DFunLike.congr_fun (congrFun (DFunLike.congr_fun hcomp f) i) v
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h1
    simp only [hpre, comp_apply, sub_apply, smul_apply, one_apply_eq_self,
      ContinuousLinearEquiv.coe_coe, shiftOp_apply, Pi.sub_apply, Pi.smul_apply]
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
    exact congrArg₂ (· - ·) rfl h1
  set P : StrongDual ℂ (∀ i, X i) →L[ℂ] StrongDual ℂ (∀ i, X i) :=
    precomp ℂ (shiftOp (upperTriangularOp D A) μ)
  set Q : (∀ i, StrongDual ℂ (X (Fin.rev i))) →L[ℂ] (∀ i, StrongDual ℂ (X (Fin.rev i))) :=
    shiftOp
      (upperTriangularOp
        (fun i ↦ (precomp ℂ (D (Fin.rev i)) :
          StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))))
        (dualUpperTriangularTuple A)) μ
  have hker_map : P.ker.map e.toLinearMap = Q.ker := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, coe_coe]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have h1 := DFunLike.congr_fun hconj x
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h1
      have hx0 : P x = 0 := hx
      change Q (e x) = 0
      rw [← h1, hx0, map_zero]
    · apply e.injective
      have h1 := DFunLike.congr_fun hconj (e.symm y)
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h1
      have hy0 : Q y = 0 := hy
      change e (P (e.symm y)) = e 0
      rw [h1, hy0, map_zero]
  have hrange_map : P.range.map e.toLinearMap = Q.range := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe]
    refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨P (e.symm z), ⟨e.symm z, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨e x, ?_⟩
      have h1 := DFunLike.congr_fun hconj x
      simpa [comp_apply] using h1.symm
    · have h1 := DFunLike.congr_fun hconj (e.symm z)
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h1
      change e (P (e.symm z)) = y
      rw [h1, hz]
  have hker_equiv : P.ker ≃ₗ[ℂ] Q.ker :=
    (e.toLinearEquiv.submoduleMap P.ker).trans (LinearEquiv.ofEq _ _ hker_map)
  have hcoker_equiv :
      (StrongDual ℂ (∀ i, X i) ⧸ P.range) ≃ₗ[ℂ]
        ((∀ i, StrongDual ℂ (X (Fin.rev i))) ⧸ Q.range) :=
    Submodule.Quotient.equiv P.range Q.range e.toLinearEquiv hrange_map
  have hL_iff : IsLeftFredholm P ↔ IsLeftFredholm Q :=
    isLeftFredholm_iff_of_comp_eq e hconj
  have hnul : P.nullity = Q.nullity := nullity_eq_of_ker_linearEquiv hker_equiv
  have hdef : P.deficiency = Q.deficiency := deficiency_eq_of_coker_linearEquiv hcoker_equiv
  rw [isLeftWeyl_iff, isLeftWeyl_iff, hL_iff, hnul, hdef]

end DualUpperTriangular

end Papers.arxiv_2108_12310

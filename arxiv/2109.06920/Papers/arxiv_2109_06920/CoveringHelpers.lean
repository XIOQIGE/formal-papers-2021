module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Altavilla, Samuele Mongodi, "Slice
   regular functions as covering maps and global $\star$-roots", arXiv:2109.06920,
   https://arxiv.org/abs/2109.06920, DOI: https://doi.org/10.1007/s12220-022-00945-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Covering.DoubleCover
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.Topology.Covering.ProperHomeomorph
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Local Homeomorphism, Constant-Fiber Covering, and Cayley Root Helpers

Reusable analytic, topological, and algebraic building blocks supporting the covering-map and
global $\star$-root theory of quaternionic slice regular functions:

1. **Inverse-function and linear-invertibility helpers**:
   upgrading $C^1$ maps with invertible Fréchet derivative on an open set to
   `IsLocalHomeomorphOn` via `TauCeti.ContDiffOn.exists_openPartialHomeomorph`, restricting a
   local homeomorphism between open subsets, open images under `IsLocalHomeomorphOn`, and
   determinant/kernel characterizations of `ContinuousLinearMap.IsInvertible` in finite
   dimensions.
2. **Constant-finite-fiber coverings and saturated complements**:
   proving `IsCoveringMap` (and computing `IsCoveringMap.degree`, plus the `IsDoubleCover`
   specialization) for a local homeomorphism out of a Hausdorff space whose fibers all have the same
   strictly positive finite cardinality `n`, and showing that a proper map restricts to a covering
   map on the complement of any saturated locus where it is a local homeomorphism.
3. **Cayley transform, complex $k$-th roots, and $2 \times 2$ rotation matrices**:
   bijection between $\mathbb{C} \setminus \{\pm i\}$ and $\mathbb{C} \setminus \{0, 1\}$ via the
   Cayley transform `cayleyC` and its inverse `invCayleyC`, exact cardinality `k` for $k$-th root
   fibers in $\mathbb{C}^*$ and Cayley power fibers, and algebraic identities for the $2 \times 2$
   rotation matrices `rotMat` representing complex multiplication on $\mathbb{C}^2$.

## Main declarations

* `Papers.arxiv_2109_06920.isLocalHomeomorphOn_of_contDiffOn_isInvertible`,
  `Papers.arxiv_2109_06920.isLocalHomeomorph_mapsTo_of_isLocalHomeomorphOn`,
  `Papers.arxiv_2109_06920.isOpen_image_of_isLocalHomeomorphOn`,
  `Papers.arxiv_2109_06920.isInvertible_iff_det_ne_zero`,
  `Papers.arxiv_2109_06920.isInvertible_iff_ker_eq_bot`: inverse-function theorem to
  `IsLocalHomeomorphOn` / `IsLocalHomeomorph`, open images, and finite-dimensional invertibility
  criteria.
* `Papers.arxiv_2109_06920.isCoveringMap_of_isLocalHomeomorph_of_natCard_fiber_eq`,
  `Papers.arxiv_2109_06920.degree_eq_of_natCard_fiber_eq`,
  `Papers.arxiv_2109_06920.isDoubleCover_of_isLocalHomeomorph_of_natCard_fiber_eq_two`,
  `Papers.arxiv_2109_06920.isCoveringMap_restrict_compl_preimage`,
  `Papers.arxiv_2109_06920.isCoveringMap_restrict_compl_saturation`: constant-finite-fiber
  covering
  map theorem, degree evaluation, double-cover specialization, and proper saturation restriction.
* `Papers.arxiv_2109_06920.cayleyC`, `Papers.arxiv_2109_06920.cayleyC_def`,
  `Papers.arxiv_2109_06920.invCayleyC`, `Papers.arxiv_2109_06920.invCayleyC_def`,
  `Papers.arxiv_2109_06920.cayleyC_ne_zero`, `Papers.arxiv_2109_06920.cayleyC_ne_one`,
  `Papers.arxiv_2109_06920.invCayleyC_ne_I`, `Papers.arxiv_2109_06920.invCayleyC_ne_neg_I`,
  `Papers.arxiv_2109_06920.invCayleyC_cayleyC`, `Papers.arxiv_2109_06920.cayleyC_invCayleyC`,
  `Papers.arxiv_2109_06920.bijOn_cayleyC_punctured`,
  `Papers.arxiv_2109_06920.bijOn_invCayleyC_punctured`, `Papers.arxiv_2109_06920.finite_pow_eq`,
  `Papers.arxiv_2109_06920.natCard_pow_eq_of_ne_zero`,
  `Papers.arxiv_2109_06920.finite_cayleyC_pow_fiber`,
  `Papers.arxiv_2109_06920.natCard_cayleyC_pow_fiber`,
  `Papers.arxiv_2109_06920.cayleyC_pow_ne_one_of_mem`: Cayley transform bijection on
  $\mathbb{C} \setminus \{\pm i\}$, $k$-th root fiber counts in $\mathbb{C}^*$, and Cayley power
  fibers.
* `Papers.arxiv_2109_06920.rotMat`, `Papers.arxiv_2109_06920.rotMat_def`,
  `Papers.arxiv_2109_06920.rotMat_zero_zero`, `Papers.arxiv_2109_06920.rotMat_zero_one`,
  `Papers.arxiv_2109_06920.rotMat_one_zero`, `Papers.arxiv_2109_06920.rotMat_one_one`,
  `Papers.arxiv_2109_06920.rotMat_zero`, `Papers.arxiv_2109_06920.rotMat_one`,
  `Papers.arxiv_2109_06920.rotMat_neg_one`, `Papers.arxiv_2109_06920.rotMat_neg`,
  `Papers.arxiv_2109_06920.rotMat_add`, `Papers.arxiv_2109_06920.rotMat_mul`,
  `Papers.arxiv_2109_06920.rotMat_pow`, `Papers.arxiv_2109_06920.rotMat_injective`,
  `Papers.arxiv_2109_06920.rotMat_eq_iff`, `Papers.arxiv_2109_06920.det_rotMat`,
  `Papers.arxiv_2109_06920.trace_rotMat`, `Papers.arxiv_2109_06920.map_star_rotMat`,
  `Papers.arxiv_2109_06920.rotMat_mulVec_zero`, `Papers.arxiv_2109_06920.rotMat_mulVec_one`,
  `Papers.arxiv_2109_06920.rotMat_mulVec_complex_linear`,
  `Papers.arxiv_2109_06920.rotMat_mulVec_complex_linear_parts`: $2 \times 2$ real-matrix
  representation of complex multiplication and its algebraic and action identities.

## Source correspondence

- Source paper: Amedeo Altavilla and Samuele Mongodi, *Slice regular functions as covering maps
  and global $\star$-roots* (`main_revised__2_.tex`).
- Section 3 (`\label{coversect}`, Theorem `\label{teoremacover}`):
  `Papers.arxiv_2109_06920.isLocalHomeomorphOn_of_contDiffOn_isInvertible`,
  `Papers.arxiv_2109_06920.isLocalHomeomorph_mapsTo_of_isLocalHomeomorphOn`,
  `Papers.arxiv_2109_06920.isOpen_image_of_isLocalHomeomorphOn`,
  `Papers.arxiv_2109_06920.isInvertible_iff_det_ne_zero`,
  `Papers.arxiv_2109_06920.isInvertible_iff_ker_eq_bot`,
  `Papers.arxiv_2109_06920.isCoveringMap_restrict_compl_saturation`.
- Section 4 (`\label{secpower}`, Lemma `\label{lmm_Qroots}`, Proposition `\label{prp_preimages}`,
  Theorem `\label{teo_powercover}`):
  `Papers.arxiv_2109_06920.isCoveringMap_of_isLocalHomeomorph_of_natCard_fiber_eq`,
  `Papers.arxiv_2109_06920.degree_eq_of_natCard_fiber_eq`,
  `Papers.arxiv_2109_06920.isDoubleCover_of_isLocalHomeomorph_of_natCard_fiber_eq_two`,
  `Papers.arxiv_2109_06920.cayleyC`, `Papers.arxiv_2109_06920.invCayleyC`,
  `Papers.arxiv_2109_06920.bijOn_cayleyC_punctured`,
  `Papers.arxiv_2109_06920.natCard_pow_eq_of_ne_zero`,
  `Papers.arxiv_2109_06920.natCard_cayleyC_pow_fiber`.
- Section 6 (`\label{secmonodromy}`, Proposition `\label{propautodd}`,
  Proposition 6.3, Lemma `\label{lmm_TGp}`):
  `Papers.arxiv_2109_06920.rotMat` and its ring/action API.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06920

open Filter Function Matrix Polynomial Set Topology

/-! ### 1. Inverse-function and linear-invertibility helpers -/

section InverseFunctionHelpers

/-- A $C^1$ map on an open set `U` whose Fréchet derivative is invertible at every point of `U`
is a local homeomorphism on `U`. -/
theorem isLocalHomeomorphOn_of_contDiffOn_isInvertible
    {𝕂 : Type*} [RCLike 𝕂]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕂 F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn 𝕂 1 f U)
    (hinv : ∀ x ∈ U, (fderiv 𝕂 f x).IsInvertible) :
    IsLocalHomeomorphOn f U := by
  intro x hx
  obtain ⟨e, he⟩ := hinv x hx
  obtain ⟨Θ, hΘ, hxΘ, -, -⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hf hU hx le_rfl he
  exact ⟨Θ, hxΘ, hΘ.symm⟩

/-- Restricting a map that is a local homeomorphism on an open set `U` to an open codomain set `V`
yields a global `IsLocalHomeomorph` between the subtypes `U` and `V`. -/
theorem isLocalHomeomorph_mapsTo_of_isLocalHomeomorphOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : Set.MapsTo f U V)
    (hf : IsLocalHomeomorphOn f U) :
    IsLocalHomeomorph (hmaps.restrict f U V) := by
  have hcomp : IsLocalHomeomorph (f ∘ (Subtype.val : U → X)) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr <|
      hf.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        fun x _ ↦ x.2
  have hcont : Continuous (hmaps.restrict f U V) :=
    (hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2).subtype_mk _
  exact IsLocalHomeomorph.of_comp (g := (Subtype.val : V → Y)) hcomp
    hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph hcont

/-- The image of an open set under a local homeomorphism on that set is open. -/
theorem isOpen_image_of_isLocalHomeomorphOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {U : Set X} (hU : IsOpen U) (hf : IsLocalHomeomorphOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hxU, rfl⟩
  obtain ⟨e, hxe, rfl⟩ := hf x hxU
  refine ⟨e '' (U ∩ e.source), image_mono inter_subset_left,
    e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right,
    ⟨x, ⟨hxU, hxe⟩, rfl⟩⟩

end InverseFunctionHelpers

section FiniteDimInvertibility

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [FiniteDimensional 𝕂 E]

/-- A continuous linear endomorphism of a finite-dimensional space is invertible if and only if
its determinant is nonzero. -/
theorem isInvertible_iff_det_ne_zero (L : E →L[𝕂] E) :
    L.IsInvertible ↔ LinearMap.det L.toLinearMap ≠ 0 := by
  constructor
  · rintro ⟨e, he⟩
    have hunit : IsUnit (LinearMap.det (e.toLinearEquiv : E →ₗ[𝕂] E)) :=
      LinearEquiv.isUnit_det' e.toLinearEquiv
    have hcoe : (e.toLinearEquiv : E →ₗ[𝕂] E) = L.toLinearMap := by
      ext x
      exact congrArg (fun M : E →L[𝕂] E ↦ M x) he
    rw [← hcoe]
    exact hunit.ne_zero
  · intro hdet
    exact ⟨L.toContinuousLinearEquivOfDetNeZero hdet,
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero L hdet⟩

/-- A continuous linear endomorphism of a finite-dimensional space is invertible if and only if
its kernel is trivial. -/
theorem isInvertible_iff_ker_eq_bot (L : E →L[𝕂] E) :
    L.IsInvertible ↔ LinearMap.ker L.toLinearMap = ⊥ := by
  rw [isInvertible_iff_det_ne_zero, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]

end FiniteDimInvertibility

/-! ### 2. Constant-finite-fiber coverings and proper saturation -/

section ConstantFiberCovering

/-- A local homeomorphism out of a Hausdorff space whose fibers all have the same strictly positive
finite cardinality `n` is a covering map. -/
theorem isCoveringMap_of_isLocalHomeomorph_of_natCard_fiber_eq
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {p : X → Y} {n : ℕ} (hn : 0 < n) (hp : IsLocalHomeomorph p)
    (hcard : ∀ y : Y, Nat.card (p ⁻¹' {y}) = n) :
    IsCoveringMap p := by
  intro y
  have hpos : 0 < Nat.card (p ⁻¹' {y}) := by rw [hcard y]; exact hn
  obtain ⟨⟨e₀, he₀⟩, hfin_y⟩ := Nat.card_pos_iff.mp hpos
  have hfin_set : (p ⁻¹' {y}).Finite := Set.finite_coe_iff.mp hfin_y
  have hdisc : DiscreteTopology (p ⁻¹' {y}) :=
    (hp.isLocalHomeomorphOn.isDiscrete_of_image
      (subsingleton_singleton.anti (image_preimage_subset _ _)).isDiscrete).1
  choose φ hφ using fun x : p ⁻¹' {y} ↦ hp x.1
  obtain ⟨U₀, hU₀, hdisj₀⟩ := hfin_set.t2_separation
  let U (x : p ⁻¹' {y}) : Set X := U₀ x.1 ∩ (φ x).source
  have hU_open (x : p ⁻¹' {y}) : IsOpen (U x) := (hU₀ x.1).2.inter (φ x).open_source
  have hxU (x : p ⁻¹' {y}) : x.1 ∈ U x := ⟨(hU₀ x.1).1, (hφ x).1⟩
  have hdisj : Pairwise (Disjoint on U) := fun x₁ x₂ hne ↦
    (hdisj₀ x₁.2 x₂.2 (Subtype.coe_ne_coe.mpr hne)).mono inter_subset_left inter_subset_left
  let V : Set Y := ⋂ x : p ⁻¹' {y}, p '' U x
  have hV_open : IsOpen V := isOpen_iInter_of_finite fun x ↦ by
    have heq : (φ x : X → Y) = p := (hφ x).2.symm
    rw [← heq]
    exact (φ x).isOpen_image_of_subset_source (hU_open x) inter_subset_right
  have hyV : y ∈ V := mem_iInter.mpr fun x ↦ ⟨x.1, hxU x, x.2⟩
  have hUV (x : p ⁻¹' {y}) : V ⊆ p '' U x := iInter_subset _ x
  have hexh : p ⁻¹' V ⊆ ⋃ x : p ⁻¹' {y}, U x := by
    intro z hz
    have hpos' : 0 < Nat.card (p ⁻¹' {p z}) := by rw [hcard (p z)]; exact hn
    have hfin' : Finite (p ⁻¹' {p z}) := (Nat.card_pos_iff.mp hpos').2
    have hchoose : ∀ x : p ⁻¹' {y}, ∃ w ∈ U x, p w = p z := fun x ↦ hUV x hz
    choose w hwU hwp using hchoose
    let ι : (p ⁻¹' {y}) → (p ⁻¹' {p z}) := fun x ↦ ⟨w x, hwp x⟩
    have hinj : Injective ι := by
      intro x₁ x₂ hι
      by_contra hne
      have hw_eq : w x₁ = w x₂ := congrArg Subtype.val hι
      exact (hdisj hne).le_bot ⟨hwU x₁, hw_eq ▸ hwU x₂⟩
    have : Fintype (p ⁻¹' {y}) := Fintype.ofFinite _
    have : Fintype (p ⁻¹' {p z}) := Fintype.ofFinite _
    have hcard_eq : Fintype.card (p ⁻¹' {y}) = Fintype.card (p ⁻¹' {p z}) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (hcard y).trans (hcard (p z)).symm
    have hbij : Bijective ι :=
      (Fintype.bijective_iff_injective_and_card ι).mpr ⟨hinj, hcard_eq⟩
    obtain ⟨x, hx⟩ := hbij.2 ⟨z, rfl⟩
    have hwx : w x = z := congrArg Subtype.val hx
    exact mem_iUnion.mpr ⟨x, hwx ▸ hwU x⟩
  have hNonemptyY : Nonempty (Y → X) := ⟨fun _ ↦ e₀⟩
  have hNonemptyI : Nonempty (p ⁻¹' {y}) := ⟨⟨e₀, he₀⟩⟩
  refine .of_trivialization (t := hV_open.trivializationDiscrete U V
    (fun x W hWV ↦ ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩)
    (fun x ↦ ?_)
    (fun x ↦ Set.SurjOn.mono Subset.rfl (hUV x) (surjOn_image p (U x)))
    hdisj hexh) hyV
  · convert ((φ x).isOpen_inter_preimage hW).inter (hU₀ x.1).2 using 1
    simp_rw [(hφ x).2, U]
    ac_rfl
  · have hWt : W ⊆ (φ x).target := hWV.trans <| (hUV x).trans <| by
      rw [← (φ x).image_source_eq_target, (hφ x).2]
      exact image_mono inter_subset_right
    rw [← (φ x).isOpen_symm_image_iff_of_subset_target hWt,
      (φ x).symm_image_eq_source_inter_preimage hWt, ← (hφ x).2, inter_comm]
    convert hW using 1
    ext z
    refine ⟨fun ⟨hzW, hzS⟩ ↦ ⟨hzW, ?_, hzS⟩, fun ⟨hzW, hzU⟩ ↦ ⟨hzW, hzU.2⟩⟩
    obtain ⟨u, huU, hpu⟩ := hUV x (hWV hzW)
    have hzu : u = z := (φ x).injOn huU.2 hzS (by rw [← (hφ x).2, hpu])
    exact hzu ▸ huU.1
  · convert (φ x).injOn.mono inter_subset_right
    exact (hφ x).2

/-- The locally constant covering degree of `isCoveringMap_of_isLocalHomeomorph_of_natCard_fiber_eq`
equals the constant fiber cardinality `n` everywhere. -/
theorem degree_eq_of_natCard_fiber_eq
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {p : X → Y} {n : ℕ} (hn : 0 < n) (hp : IsLocalHomeomorph p)
    (hcard : ∀ y : Y, Nat.card (p ⁻¹' {y}) = n) (y : Y) :
    (isCoveringMap_of_isLocalHomeomorph_of_natCard_fiber_eq hn hp hcard).degree y = n := by
  rw [IsCoveringMap.degree_apply, hcard y]

/-- A local homeomorphism out of a Hausdorff space whose fibers all have cardinality `2` is a
double cover. -/
theorem isDoubleCover_of_isLocalHomeomorph_of_natCard_fiber_eq_two
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {p : X → Y} (hp : IsLocalHomeomorph p)
    (hcard : ∀ y : Y, Nat.card (p ⁻¹' {y}) = 2) :
    IsDoubleCover p :=
  isDoubleCover_iff.mpr
    ⟨isCoveringMap_of_isLocalHomeomorph_of_natCard_fiber_eq two_pos hp hcard, hcard⟩

/-- A proper map `g : X → Y` out of a Hausdorff space restricts to a covering map from the
complement of any preimage `g ⁻¹' C` onto `g '' (g ⁻¹' C)ᶜ`, whenever `g` is a local homeomorphism
on `(g ⁻¹' C)ᶜ`. -/
theorem isCoveringMap_restrict_compl_preimage
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {g : X → Y} {C : Set Y} (hg_prop : IsProperMap g)
    (hg_loc : IsLocalHomeomorphOn g (g ⁻¹' C)ᶜ)
    (hmaps : Set.MapsTo g (g ⁻¹' C)ᶜ (g '' (g ⁻¹' C)ᶜ)) :
    IsCoveringMap (hmaps.restrict g (g ⁻¹' C)ᶜ (g '' (g ⁻¹' C)ᶜ)) := by
  let U : Set X := (g ⁻¹' C)ᶜ
  let V : Set Y := g '' U
  let f : U → V := hmaps.restrict g U V
  have hf_cont : Continuous f :=
    (hg_prop.continuous.comp continuous_subtype_val).subtype_mk _
  have hf_loc : IsLocalHomeomorph f := by
    classical
    refine IsLocalHomeomorph.mk f fun u ↦ ?_
    obtain ⟨e, hue, he⟩ := hg_loc u.1 u.2
    have hmem_compl : ∀ v : V, v.1 ∈ e.target → e.symm v.1 ∈ U := by
      rintro ⟨y, u₀, hu₀, rfl⟩ hy
      intro hmem
      apply hu₀
      change g u₀ ∈ C
      have hge : g (e.symm (g u₀)) = g u₀ := by
        calc
          g (e.symm (g u₀)) = e (e.symm (g u₀)) := by rw [he]
          _ = g u₀ := e.right_inv hy
      rwa [← hge]
    let ψ : OpenPartialHomeomorph U V :=
      { toFun := f
        invFun := fun v ↦ if hv : v.1 ∈ e.target then ⟨e.symm v.1, hmem_compl v hv⟩ else u
        source := Subtype.val ⁻¹' e.source
        target := Subtype.val ⁻¹' e.target
        open_source := e.open_source.preimage continuous_subtype_val
        open_target := e.open_target.preimage continuous_subtype_val
        map_source' := fun x hx ↦ by
          change (f x).1 ∈ e.target
          change g x.1 ∈ e.target
          rw [he]
          exact e.map_source hx
        map_target' := fun v (hv : v.1 ∈ e.target) ↦ by
          change (if hv' : v.1 ∈ e.target then (⟨e.symm v.1, hmem_compl v hv'⟩ : U) else u).1 ∈
            e.source
          rw [dite_eq_left hv]
          exact e.map_target hv
        left_inv' := fun x hx ↦ by
          have hfx : g x.1 ∈ e.target := by
            rw [he]
            exact e.map_source hx
          change (if hv' : (f x).1 ∈ e.target then (⟨e.symm (f x).1, hmem_compl (f x) hv'⟩ : U)
            else u) = x
          rw [dite_eq_left (show (f x).1 ∈ e.target from hfx)]
          apply Subtype.ext
          change e.symm (g x.1) = x.1
          rw [he]
          exact e.left_inv hx
        right_inv' := fun v (hv : v.1 ∈ e.target) ↦ by
          change f (if hv' : v.1 ∈ e.target then ⟨e.symm v.1, hmem_compl v hv'⟩ else u) = v
          rw [dite_eq_left hv]
          apply Subtype.ext
          change g (e.symm v.1) = v.1
          rw [he]
          exact e.right_inv hv
        continuousOn_toFun := hf_cont.continuousOn
        continuousOn_invFun := by
          rw [IsInducing.subtypeVal.continuousOn_iff]
          have hcont_t : ContinuousOn (fun v : V ↦ e.symm v.1) (Subtype.val ⁻¹' e.target) :=
            e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun _ h ↦ h
          refine hcont_t.congr fun v (hv : v.1 ∈ e.target) ↦ ?_
          change (if hv' : v.1 ∈ e.target then (⟨e.symm v.1, hmem_compl v hv'⟩ : U) else u).1 =
            e.symm v.1
          rw [dite_eq_left hv] }
    exact ⟨ψ, hue, fun _ _ ↦ rfl⟩
  have hf_prop : IsProperMap f := by
    rw [isProperMap_iff_ultrafilter]
    refine ⟨hf_cont, fun 𝒰 y hy ↦ ?_⟩
    have hy' : Tendsto g (Ultrafilter.map (Subtype.val : U → X) 𝒰) (𝓝 y.1) := by
      have hcomp : g ∘ (Subtype.val : U → X) = Subtype.val ∘ f := rfl
      rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff, hcomp]
      exact (continuous_subtype_val.tendsto y).comp hy
    obtain ⟨x, hgx, hx⟩ := hg_prop.ultrafilter_le_nhds_of_tendsto hy'
    have hxU : x ∈ U := by
      obtain ⟨x₀, hx₀U, hgx₀⟩ := y.2
      intro hxC
      apply hx₀U
      change g x₀ ∈ C
      rw [hgx₀, ← hgx]
      exact hxC
    refine ⟨⟨x, hxU⟩, Subtype.ext hgx, ?_⟩
    rw [IsInducing.subtypeVal.nhds_eq_comap]
    exact Filter.tendsto_iff_comap.mp hx
  exact hf_loc.isCoveringMap_of_isProperMap hf_prop

/-- A proper map `g : X → Y` out of a Hausdorff space restricts to a covering map on the
complement of the saturation `S = g ⁻¹' (g '' C₀)`, whenever `g` is a local homeomorphism on
`Sᶜ`. -/
theorem isCoveringMap_restrict_compl_saturation
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {g : X → Y} {C₀ : Set X} (hg_prop : IsProperMap g)
    (hg_loc : IsLocalHomeomorphOn g (g ⁻¹' (g '' C₀))ᶜ)
    (hmaps : Set.MapsTo g (g ⁻¹' (g '' C₀))ᶜ (g '' (g ⁻¹' (g '' C₀))ᶜ)) :
    IsCoveringMap (hmaps.restrict g (g ⁻¹' (g '' C₀))ᶜ (g '' (g ⁻¹' (g '' C₀))ᶜ)) :=
  isCoveringMap_restrict_compl_preimage hg_prop hg_loc hmaps

end ConstantFiberCovering

/-! ### 3. Cayley transform, complex $k$-th roots, and $2 \times 2$ rotation matrices -/

section CayleyRoots

/-- The complex Cayley transform `z ↦ (z - i) / (z + i)`. -/
noncomputable def cayleyC (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

/-- Definitional unfolding of `cayleyC`. -/
theorem cayleyC_def (z : ℂ) : cayleyC z = (z - Complex.I) / (z + Complex.I) := rfl

/-- The inverse complex Cayley transform `w ↦ i * (1 + w) / (1 - w)`. -/
noncomputable def invCayleyC (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

/-- Definitional unfolding of `invCayleyC`. -/
theorem invCayleyC_def (w : ℂ) : invCayleyC w = Complex.I * (1 + w) / (1 - w) := rfl

/-- `cayleyC z ≠ 0` whenever `z ≠ i` and `z ≠ -i`. -/
theorem cayleyC_ne_zero {z : ℂ} (hzI : z ≠ Complex.I) (hznI : z ≠ -Complex.I) :
    cayleyC z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hzI) (fun h ↦ hznI (eq_neg_of_add_eq_zero_left h))

/-- `cayleyC z ≠ 1` whenever `z ≠ -i`. -/
theorem cayleyC_ne_one {z : ℂ} (hz : z ≠ -Complex.I) : cayleyC z ≠ 1 := by
  have hden : z + Complex.I ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  intro h
  rw [cayleyC_def, div_eq_one_iff_eq hden] at h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h20 | hI
  · exact two_ne_zero h20
  · exact Complex.I_ne_zero hI

/-- `invCayleyC (cayleyC z) = z` away from the pole `-i`. -/
theorem invCayleyC_cayleyC {z : ℂ} (hz : z ≠ -Complex.I) : invCayleyC (cayleyC z) = z := by
  have hden : z + Complex.I ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  rw [invCayleyC_def, cayleyC_def]
  exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hden

/-- `cayleyC (invCayleyC w) = w` away from `w = 1`. -/
theorem cayleyC_invCayleyC {w : ℂ} (hw : w ≠ 1) : cayleyC (invCayleyC w) = w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hden : invCayleyC w + Complex.I ≠ 0 := by
    rw [invCayleyC_def]
    have heq : Complex.I * (1 + w) / (1 - w) + Complex.I = (2 * Complex.I) / (1 - w) := by
      field_simp
      ring
    rw [heq]
    exact div_ne_zero h2I h1
  rw [cayleyC_def, invCayleyC_def]
  field_simp
  ring

/-- `invCayleyC w ≠ i` whenever `w ≠ 0` and `w ≠ 1`. -/
theorem invCayleyC_ne_I {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) : invCayleyC w ≠ Complex.I := by
  intro h
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  rw [invCayleyC_def, div_eq_iff h1] at h
  have hw_zero : (2 : ℂ) * Complex.I * w = 0 := by linear_combination h
  rcases mul_eq_zero.mp hw_zero with h2I | hw'
  · exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) h2I
  · exact hw0 hw'

/-- `invCayleyC w ≠ -i` whenever `w ≠ 1`. -/
theorem invCayleyC_ne_neg_I {w : ℂ} (hw1 : w ≠ 1) : invCayleyC w ≠ -Complex.I := by
  intro h
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  rw [invCayleyC_def, div_eq_iff h1] at h
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination h
  exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) h2I

/-- The Cayley transform `cayleyC` restricts to a bijection from `ℂ \ {i, -i}` onto
`ℂ \ {0, 1}`. -/
theorem bijOn_cayleyC_punctured :
    Set.BijOn cayleyC {z : ℂ | z ≠ Complex.I ∧ z ≠ -Complex.I} {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
  refine ⟨fun z hz ↦ ⟨cayleyC_ne_zero hz.1 hz.2, cayleyC_ne_one hz.2⟩,
    ?_, fun w hw ↦ ?_⟩
  · exact TauCeti.injOn_sub_I_div_add_I.mono fun z hz ↦
      fun h ↦ hz.2 (eq_neg_of_add_eq_zero_left h)
  · exact ⟨invCayleyC w, ⟨invCayleyC_ne_I hw.1 hw.2, invCayleyC_ne_neg_I hw.2⟩,
      cayleyC_invCayleyC hw.2⟩

/-- The inverse Cayley transform `invCayleyC` restricts to a bijection from `ℂ \ {0, 1}` onto
`ℂ \ {i, -i}`. -/
theorem bijOn_invCayleyC_punctured :
    Set.BijOn invCayleyC {w : ℂ | w ≠ 0 ∧ w ≠ 1} {z : ℂ | z ≠ Complex.I ∧ z ≠ -Complex.I} :=
  bijOn_cayleyC_punctured.symm ⟨fun _ hw ↦ cayleyC_invCayleyC hw.2,
    fun _ hz ↦ invCayleyC_cayleyC hz.2⟩

/-- For `1 ≤ k` and any `w : ℂ`, the set `{u : ℂ | u ^ k = w}` is finite. -/
theorem finite_pow_eq {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    Finite {u : ℂ | u ^ k = w} := by
  by_cases hw : w = 0
  · subst hw
    have heq : {u : ℂ | u ^ k = 0} = ({0} : Set ℂ) := by
      ext u
      simp [pow_eq_zero_iff (Nat.pos_of_ne_zero (Nat.ne_of_gt hk)).ne']
    rw [heq]
    exact Set.finite_singleton 0
  · let P : ℂ[X] := Polynomial.X ^ k - Polynomial.C w
    have hdeg : P.natDegree = k := Polynomial.natDegree_X_pow_sub_C w
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hset : {u : ℂ | u ^ k = w} = (P.roots.toFinset : Set ℂ) := by
      ext u
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hPne, Polynomial.IsRoot.def, P, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    rw [hset]
    exact P.roots.toFinset.finite_toSet

/-- For `1 ≤ k` and `w ≠ 0`, there are exactly `k` complex `k`-th roots of `w`. -/
theorem natCard_pow_eq_of_ne_zero {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : w ≠ 0) :
    Nat.card {u : ℂ | u ^ k = w} = k := by
  let P : ℂ[X] := Polynomial.X ^ k - Polynomial.C w
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hsep : P.Separable := Polynomial.separable_X_pow_sub_C w hk0 hw
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hdeg : P.natDegree = k := Polynomial.natDegree_X_pow_sub_C w
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hset : {u : ℂ | u ^ k = w} = (P.roots.toFinset : Set ℂ) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hPne, Polynomial.IsRoot.def, P, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots, hdeg]

/-- For `1 ≤ k` and any `lam : ℂ`, the Cayley `k`-th power fiber in `ℂ \ {i, -i}` is finite. -/
theorem finite_cayleyC_pow_fiber {k : ℕ} (hk : 1 ≤ k) (lam : ℂ) :
    Finite {t : ℂ | t ≠ Complex.I ∧ t ≠ -Complex.I ∧ cayleyC t ^ k = cayleyC lam} := by
  have _ : Finite {u : ℂ | u ^ k = cayleyC lam} := finite_pow_eq hk (cayleyC lam)
  refine Finite.of_injective
    (fun t : {t : ℂ | t ≠ Complex.I ∧ t ≠ -Complex.I ∧ cayleyC t ^ k = cayleyC lam} ↦
      (⟨cayleyC t.1, t.2.2.2⟩ : {u : ℂ | u ^ k = cayleyC lam})) ?_
  intro t₁ t₂ h
  apply Subtype.ext
  have hcay : cayleyC t₁.1 = cayleyC t₂.1 := congrArg Subtype.val h
  exact bijOn_cayleyC_punctured.injOn ⟨t₁.2.1, t₁.2.2.1⟩ ⟨t₂.2.1, t₂.2.2.1⟩ hcay

/-- For `1 ≤ k` and `lam ∈ ℂ \ {i, -i}`, there are exactly `k` solutions `t ∈ ℂ \ {i, -i}` to
`cayleyC t ^ k = cayleyC lam`. -/
theorem natCard_cayleyC_pow_fiber {k : ℕ} (hk : 1 ≤ k) {lam : ℂ}
    (hI : lam ≠ Complex.I) (hnI : lam ≠ -Complex.I) :
    Nat.card {t : ℂ | t ≠ Complex.I ∧ t ≠ -Complex.I ∧ cayleyC t ^ k = cayleyC lam} = k := by
  have hne0 : cayleyC lam ≠ 0 := cayleyC_ne_zero hI hnI
  have hne1 : cayleyC lam ≠ 1 := cayleyC_ne_one hnI
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk
  have hmem_inv : ∀ u ∈ {u : ℂ | u ^ k = cayleyC lam},
      invCayleyC u ≠ Complex.I ∧ invCayleyC u ≠ -Complex.I ∧
        cayleyC (invCayleyC u) ^ k = cayleyC lam := by
    intro u hu
    rw [Set.mem_ofPred_eq] at hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow hk_ne] at hu
      exact hne0 hu.symm
    have hu1 : u ≠ 1 := by
      rintro rfl
      rw [one_pow] at hu
      exact hne1 hu.symm
    refine ⟨invCayleyC_ne_I hu0 hu1, invCayleyC_ne_neg_I hu1, ?_⟩
    rw [cayleyC_invCayleyC hu1]
    exact hu
  let e : {t : ℂ | t ≠ Complex.I ∧ t ≠ -Complex.I ∧ cayleyC t ^ k = cayleyC lam} ≃
      {u : ℂ | u ^ k = cayleyC lam} :=
    { toFun := fun t ↦ ⟨cayleyC t.1, t.2.2.2⟩
      invFun := fun u ↦ ⟨invCayleyC u.1, hmem_inv u.1 u.2⟩
      left_inv := fun t ↦ Subtype.ext (invCayleyC_cayleyC t.2.2.1)
      right_inv := fun u ↦ by
        apply Subtype.ext
        have hu1 : u.1 ≠ 1 := by
          intro h1
          have hp := u.2
          rw [Set.mem_ofPred_eq, h1, one_pow] at hp
          exact hne1 hp.symm
        exact cayleyC_invCayleyC hu1 }
  exact (Nat.card_congr e).trans (natCard_pow_eq_of_ne_zero hk hne0)

/-- Every point `t` in the Cayley `k`-th power fiber over `lam ≠ -i` satisfies
`cayleyC t ^ k ≠ 1`. -/
theorem cayleyC_pow_ne_one_of_mem {k : ℕ} {lam t : ℂ} (hnI : lam ≠ -Complex.I)
    (ht : t ∈ {t : ℂ | t ≠ Complex.I ∧ t ≠ -Complex.I ∧ cayleyC t ^ k = cayleyC lam}) :
    cayleyC t ^ k ≠ 1 := by
  rw [ht.2.2]
  exact cayleyC_ne_one hnI

end CayleyRoots

section RotMat

/-- The $2 \times 2$ real-entry matrix `A_z` representing multiplication by `z : ℂ` on `ℂ^2`:
`[[z.re, -z.im], [z.im, z.re]]`. -/
noncomputable def rotMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (z.re : ℂ) else -(z.im : ℂ))
    else (if j = 0 then (z.im : ℂ) else (z.re : ℂ))

/-- Definitional unfolding of `rotMat`. -/
theorem rotMat_def (z : ℂ) :
    rotMat z = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (z.re : ℂ) else -(z.im : ℂ))
      else (if j = 0 then (z.im : ℂ) else (z.re : ℂ)) :=
  rfl

/-- Top-left entry of `rotMat z`. -/
@[simp, grind =]
theorem rotMat_zero_zero (z : ℂ) : rotMat z 0 0 = (z.re : ℂ) := by simp [rotMat]

/-- Top-right entry of `rotMat z`. -/
@[simp, grind =]
theorem rotMat_zero_one (z : ℂ) : rotMat z 0 1 = -(z.im : ℂ) := by simp [rotMat]

/-- Bottom-left entry of `rotMat z`. -/
@[simp, grind =]
theorem rotMat_one_zero (z : ℂ) : rotMat z 1 0 = (z.im : ℂ) := by simp [rotMat]

/-- Bottom-right entry of `rotMat z`. -/
@[simp, grind =]
theorem rotMat_one_one (z : ℂ) : rotMat z 1 1 = (z.re : ℂ) := by simp [rotMat]

/-- `rotMat 0 = 0`. -/
@[simp]
theorem rotMat_zero : rotMat 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `rotMat 1 = 1`. -/
@[simp]
theorem rotMat_one : rotMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `rotMat (-1) = -1`. -/
theorem rotMat_neg_one : rotMat (-1) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `rotMat` commutes with negation. -/
@[simp]
theorem rotMat_neg (z : ℂ) : rotMat (-z) = -rotMat z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `rotMat` preserves addition. -/
theorem rotMat_add (z w : ℂ) : rotMat (z + w) = rotMat z + rotMat w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- `rotMat` is multiplicative: `rotMat z * rotMat w = rotMat (z * w)`. -/
theorem rotMat_mul (z w : ℂ) : rotMat z * rotMat w = rotMat (z * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `rotMat` commutes with natural-number powers. -/
theorem rotMat_pow (z : ℂ) (k : ℕ) : rotMat z ^ k = rotMat (z ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, rotMat_mul, ← pow_succ]

/-- `rotMat` is injective. -/
theorem rotMat_injective : Function.Injective rotMat := by
  intro z w h
  apply Complex.ext
  · simpa [Complex.ofReal_inj] using congrFun (congrFun h 0) 0
  · simpa [Complex.ofReal_inj] using congrFun (congrFun h 1) 0

/-- `rotMat z = rotMat w` if and only if `z = w`. -/
@[simp]
theorem rotMat_eq_iff {z w : ℂ} : rotMat z = rotMat w ↔ z = w :=
  rotMat_injective.eq_iff

/-- Determinant of `rotMat z` equals `Complex.normSq z`. -/
theorem det_rotMat (z : ℂ) : (rotMat z).det = (Complex.normSq z : ℂ) := by
  simp [Matrix.det_fin_two, Complex.normSq_apply]

/-- Trace of `rotMat z` equals `2 * z.re`. -/
theorem trace_rotMat (z : ℂ) : (rotMat z).trace = 2 * (z.re : ℂ) := by
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

/-- Entrywise complex conjugation leaves `rotMat z` invariant. -/
@[simp]
theorem map_star_rotMat (z : ℂ) : (rotMat z).map (starRingEnd ℂ) = rotMat z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- First coordinate of the action of `rotMat z` on `u : Fin 2 → ℂ`. -/
theorem rotMat_mulVec_zero (z : ℂ) (u : Fin 2 → ℂ) :
    (rotMat z *ᵥ u) 0 = (z.re : ℂ) * u 0 - (z.im : ℂ) * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Second coordinate of the action of `rotMat z` on `u : Fin 2 → ℂ`. -/
theorem rotMat_mulVec_one (z : ℂ) (u : Fin 2 → ℂ) :
    (rotMat z *ᵥ u) 1 = (z.im : ℂ) * u 0 + (z.re : ℂ) * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Action of `rotMat z` intertwines the complex linear form `u 0 + i * u 1` with multiplication
by `z`. -/
theorem rotMat_mulVec_complex_linear (z : ℂ) (u : Fin 2 → ℂ) :
    (rotMat z *ᵥ u) 0 + Complex.I * (rotMat z *ᵥ u) 1 = z * (u 0 + Complex.I * u 1) := by
  rw [rotMat_mulVec_zero, rotMat_mulVec_one]
  conv_rhs => rw [← Complex.re_add_im z]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Expanded `(z.re + i * z.im)` form of `rotMat_mulVec_complex_linear`. -/
theorem rotMat_mulVec_complex_linear_parts (z : ℂ) (u : Fin 2 → ℂ) :
    (rotMat z *ᵥ u) 0 + Complex.I * (rotMat z *ᵥ u) 1 =
      ((z.re : ℂ) + Complex.I * (z.im : ℂ)) * (u 0 + Complex.I * u 1) := by
  rw [rotMat_mulVec_complex_linear]
  conv_lhs => rw [← Complex.re_add_im z]
  ring

end RotMat

end Papers.arxiv_2109_06920

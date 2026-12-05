module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "Nonexpansive fixed point
   theorems for primitive uniform spaces", arXiv:2104.03687, https://arxiv.org/abs/2104.03687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Papers.arxiv_2104_03687.Defs
public import Papers.arxiv_2104_03687.PrimitiveUniformity

import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Convex Hulls and Locally Convex Subspace Entourages (`arXiv:2104.03687v1`)

This module formalizes Minkowski-sum convex-hull inclusions, locally convex subspace uniformities,
and the repaired convex-hull preservation of primitive nonexpansiveness from Lech Pasicki,
*Nonexpansive fixed point theorems for primitive uniform spaces* (`arXiv:2104.03687v1`).

## Main declarations

- `convexHull_subset_add_convexHull`: if $V$ is convex and $A \subseteq V + C$, then
  $\mathrm{conv}(A) \subseteq V + \mathrm{conv}(C)$ (``).
- `subspaceConvexHull`, `IsTranslationConvexSubspaceEntourage`, `locallyConvexSubspaceBase`,
  `hasBasis_uniformity_locallyConvexSubspaceBase`: subspace convex hulls, translation-invariant
  convex subspace entourages, and the canonical locally convex subspace filter basis of
  `uniformity X`.
- `multivaluedImage_subspaceConvexHull_inter_subset`,
  `multivaluedImage_subspaceConvexHull_inter_subset_locallyConvexSubspaceBase`,
  `multivaluedImage_convexHull_inter_subset`: convex-hull preservation of restricted ball-image
  inclusions (``, `\eqref{co7}`).
- `IsPrimitiveNonexpansive.subspaceConvexHull_comp`,
  `IsPrimitiveNonexpansive.subspaceConvexHull_comp_locallyConvexSubspaceBase`,
  `IsPrimitiveNonexpansive.convexHull_comp`: composing a primitive nonexpansive correspondence
  with `subspaceConvexHull X` or `convexHull ℝ` preserves primitive nonexpansiveness
  (``).
- `exists_nonconvex_isPrimitiveNonexpansive_locallyConvexSubspaceBase_Icc`: non-vacuity witness on
  $X = [0, 4] \subseteq \mathbb{R}$ with proper nonempty invariant subset $Y = [0, 2]$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.03687v1`), ``,
``, `\eqref{co7}`, and `` (lines 192–230). Both `` and
`` are formulated for translation-invariant convex subspace entourages
(`IsTranslationConvexSubspaceEntourage`) and specialized to `locallyConvexSubspaceBase`, resolving
the non-translation-invariant base obstruction documented in `Papers/arxiv_2104_03687/README.md`.
-/

public section

namespace Papers.arxiv_2104_03687

open UniformSpace
open scoped Pointwise

/-! ### Minkowski Sum and Convex Hulls -/

/-- If $V \subseteq Z$ is convex and $A \subseteq V + C$ in a module over an ordered semiring, then
$\mathrm{conv}(A) \subseteq V + \mathrm{conv}(C)$ (``). -/
theorem convexHull_subset_add_convexHull {𝕜 Z : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid Z] [Module 𝕜 Z] {A C V : Set Z} (hV : Convex 𝕜 V) (hA : A ⊆ V + C) :
    convexHull 𝕜 A ⊆ V + convexHull 𝕜 C :=
  convexHull_min (hA.trans (Set.add_subset_add_left (subset_convexHull 𝕜 C)))
    (hV.add (convex_convexHull 𝕜 C))

/-! ### Subspace Convex Hulls and Locally Convex Subspace Entourages -/

section SubspaceConvexHull

variable {Z : Type*} [AddCommMonoid Z] [Module ℝ Z]

/-- The subspace convex hull $\mathrm{conv}_X(S) = \{x \in X \mid x \in \mathrm{conv}(S)\}$ of a
subset $S \subseteq X$ inside an ambient subset $X \subseteq Z$. -/
@[expose] def subspaceConvexHull (X : Set Z) (S : Set X) : Set X :=
  Subtype.val ⁻¹' convexHull ℝ (Subtype.val '' S)

lemma subspaceConvexHull_def (X : Set Z) (S : Set X) :
    subspaceConvexHull X S = Subtype.val ⁻¹' convexHull ℝ (Subtype.val '' S) := rfl

@[simp, grind =]
lemma mem_subspaceConvexHull {X : Set Z} {S : Set X} {x : X} :
    x ∈ subspaceConvexHull X S ↔ (x : Z) ∈ convexHull ℝ (Subtype.val '' S) := Iff.rfl

/-- Every subset $S \subseteq X$ is contained in its subspace convex hull
`subspaceConvexHull X S`. -/
lemma subset_subspaceConvexHull (X : Set Z) (S : Set X) :
    S ⊆ subspaceConvexHull X S :=
  fun _ hx ↦ mem_subspaceConvexHull.mpr (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hx))

/-- When $X \subseteq Z$ is convex, pushing `subspaceConvexHull X S` into $Z$ recovers the ambient
convex hull $\mathrm{conv}(S)$. -/
theorem image_val_subspaceConvexHull_of_convex {X : Set Z} (hX : Convex ℝ X) (S : Set X) :
    Subtype.val '' subspaceConvexHull X S = convexHull ℝ (Subtype.val '' S) := by
  rw [subspaceConvexHull_def, Subtype.image_preimage_coe]
  exact Set.inter_eq_right.mpr (convexHull_min (Subtype.coe_image_subset X S) hX)

@[simp, grind =]
lemma subspaceConvexHull_nonempty_iff {X : Set Z} {S : Set X} :
    (subspaceConvexHull X S).Nonempty ↔ S.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hS ↦ hS.mono (subset_subspaceConvexHull X S)⟩
  have hne : (convexHull ℝ (Subtype.val '' S)).Nonempty := ⟨x.1, mem_subspaceConvexHull.mp hx⟩
  exact Set.image_nonempty.mp (convexHull_nonempty_iff.mp hne)

/-- Composing a multivalued mapping $F : Y \to \mathcal{P}(X)$ with `subspaceConvexHull X`
preserves nonemptiness of values. -/
theorem IsMultivaluedMap.subspaceConvexHull_comp {Y : Type*} {X : Set Z} {F : Y → Set X}
    (hF : IsMultivaluedMap F) : IsMultivaluedMap (subspaceConvexHull X ∘ F) :=
  isMultivaluedMap_iff.mpr fun y ↦ subspaceConvexHull_nonempty_iff.mpr (hF.nonempty y)

end SubspaceConvexHull

private lemma image_val_entourageSetBall_of_forall_iff {Z : Type*} [AddCommGroup Z] {X : Set Z}
    {B : Set (X × X)} {V : Set Z} (hBV : ∀ x y : X, (x, y) ∈ B ↔ (y : Z) - (x : Z) ∈ V)
    (C : Set X) :
    Subtype.val '' entourageSetBall B C = (V + Subtype.val '' C) ∩ X := by
  ext w
  simp only [Set.mem_image, mem_entourageSetBall, Set.mem_inter_iff, Set.mem_add]
  constructor
  · rintro ⟨y, ⟨c, hc, hcy⟩, rfl⟩
    exact ⟨⟨(y : Z) - (c : Z), (hBV c y).mp hcy, (c : Z), ⟨c, hc, rfl⟩, sub_add_cancel _ _⟩, y.2⟩
  · rintro ⟨⟨v, hv, _, ⟨c, hc, rfl⟩, rfl⟩, hwX⟩
    refine ⟨⟨v + (c : Z), hwX⟩, ⟨c, hc, (hBV c ⟨v + (c : Z), hwX⟩).mpr ?_⟩, rfl⟩
    simpa only [add_sub_cancel_right] using hv

section TranslationConvexSubspaceEntourage

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-- A binary relation $B \subseteq X \times X$ on $X \subseteq Z$ is a *translation-invariant
convex subspace entourage* if there exists a convex set $V \subseteq Z$ such that
$(x, y) \in B \iff y - x \in V$ for all $x, y \in X$. -/
@[expose] def IsTranslationConvexSubspaceEntourage (X : Set Z) (B : Set (X × X)) : Prop :=
  ∃ V : Set Z, Convex ℝ V ∧ ∀ x y : X, (x, y) ∈ B ↔ (y : Z) - (x : Z) ∈ V

lemma isTranslationConvexSubspaceEntourage_def (X : Set Z) (B : Set (X × X)) :
    IsTranslationConvexSubspaceEntourage X B =
      (∃ V : Set Z, Convex ℝ V ∧ ∀ x y : X, (x, y) ∈ B ↔ (y : Z) - (x : Z) ∈ V) := rfl

@[grind =]
lemma isTranslationConvexSubspaceEntourage_iff {X : Set Z} {B : Set (X × X)} :
    IsTranslationConvexSubspaceEntourage X B ↔
      ∃ V : Set Z, Convex ℝ V ∧ ∀ x y : X, (x, y) ∈ B ↔ (y : Z) - (x : Z) ∈ V := Iff.rfl

/-- Every translation-invariant convex subspace entourage $B$ on $X \subseteq Z$ admits a convex
set $V \subseteq Z$ such that the ambient image of every set ball $B(C)$ equals
$(V + C) \cap X$. -/
theorem IsTranslationConvexSubspaceEntourage.image_val_entourageSetBall {X : Set Z}
    {B : Set (X × X)} (hB : IsTranslationConvexSubspaceEntourage X B) :
    ∃ V : Set Z, Convex ℝ V ∧
      ∀ C : Set X, Subtype.val '' entourageSetBall B C = (V + Subtype.val '' C) ∩ X := by
  obtain ⟨V, hV, hBV⟩ := isTranslationConvexSubspaceEntourage_iff.mp hB
  exact ⟨V, hV, image_val_entourageSetBall_of_forall_iff hBV⟩

/-- Every translation-invariant convex subspace entourage $B$ on $X \subseteq Z$ admits a convex
set $V \subseteq Z$ such that the ambient image of every point ball $B(x)$ equals
$(V + \{x\}) \cap X$. -/
theorem IsTranslationConvexSubspaceEntourage.image_val_entouragePointBall {X : Set Z}
    {B : Set (X × X)} (hB : IsTranslationConvexSubspaceEntourage X B) :
    ∃ V : Set Z, Convex ℝ V ∧
      ∀ x : X, Subtype.val '' entouragePointBall B x = (V + {(x : Z)}) ∩ X := by
  obtain ⟨V, hV, hset⟩ := hB.image_val_entourageSetBall
  refine ⟨V, hV, fun x ↦ ?_⟩
  rw [← entourageSetBall_singleton, hset {x}, Set.image_singleton]

/-- When $X \subseteq Z$ is convex, the ambient image of every point ball of a
translation-invariant convex subspace entourage on $X$ is convex in $Z$. -/
theorem IsTranslationConvexSubspaceEntourage.convex_image_val_entouragePointBall {X : Set Z}
    {B : Set (X × X)} (hB : IsTranslationConvexSubspaceEntourage X B) (hX : Convex ℝ X) (x : X) :
    Convex ℝ (Subtype.val '' entouragePointBall B x) := by
  obtain ⟨V, hV, hpt⟩ := hB.image_val_entouragePointBall
  rw [hpt x]
  exact (hV.add (convex_singleton (x : Z))).inter hX

end TranslationConvexSubspaceEntourage

section LocallyConvexSubspaceBase

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-- The canonical locally convex subspace base on $X \subseteq Z$, consisting of all relations
$\{(x, y) \in X \times X \mid y - x \in V\}$ as $V$ ranges over convex neighborhoods of $0$ in
$Z$. -/
@[expose] def locallyConvexSubspaceBase [TopologicalSpace Z] (X : Set Z) : Set (Set (X × X)) :=
  {B : Set (X × X) | ∃ V ∈ nhds (0 : Z), Convex ℝ V ∧ B = {p : X × X | (p.2 : Z) - (p.1 : Z) ∈ V}}

lemma locallyConvexSubspaceBase_def [TopologicalSpace Z] (X : Set Z) :
    locallyConvexSubspaceBase X =
      {B : Set (X × X) |
        ∃ V ∈ nhds (0 : Z), Convex ℝ V ∧ B = {p : X × X | (p.2 : Z) - (p.1 : Z) ∈ V}} := rfl

@[simp, grind =]
lemma mem_locallyConvexSubspaceBase [TopologicalSpace Z] {X : Set Z} {B : Set (X × X)} :
    B ∈ locallyConvexSubspaceBase X ↔
      ∃ V ∈ nhds (0 : Z), Convex ℝ V ∧ B = {p : X × X | (p.2 : Z) - (p.1 : Z) ∈ V} := Iff.rfl

/-- For any topological real vector space $Z$ and $X \subseteq Z$, `locallyConvexSubspaceBase X` is
a primitive uniformity on $X$. -/
theorem isPrimitiveUniformity_locallyConvexSubspaceBase [TopologicalSpace Z] (X : Set Z) :
    IsPrimitiveUniformity (locallyConvexSubspaceBase X) := by
  rw [isPrimitiveUniformity_iff, mem_locallyConvexSubspaceBase]
  exact ⟨Set.univ, Filter.univ_mem, convex_univ, by ext; simp⟩

/-- Every member of `locallyConvexSubspaceBase X` is a translation-invariant convex subspace
entourage on $X$. -/
theorem isTranslationConvexSubspaceEntourage_of_mem_locallyConvexSubspaceBase [TopologicalSpace Z]
    {X : Set Z} {B : Set (X × X)} (hB : B ∈ locallyConvexSubspaceBase X) :
    IsTranslationConvexSubspaceEntourage X B := by
  obtain ⟨V, _, hV, rfl⟩ := mem_locallyConvexSubspaceBase.mp hB
  exact isTranslationConvexSubspaceEntourage_iff.mpr ⟨V, hV, fun _ _ ↦ Iff.rfl⟩

/-- On any locally convex uniform additive group $Z$ and subset $X \subseteq Z$,
`locallyConvexSubspaceBase X` forms a filter basis for the subspace uniformity `uniformity X`. -/
theorem hasBasis_uniformity_locallyConvexSubspaceBase [UniformSpace Z] [IsUniformAddGroup Z]
    [LocallyConvexSpace ℝ Z] (X : Set Z) :
    (uniformity X).HasBasis (fun B ↦ B ∈ locallyConvexSubspaceBase X) id := by
  have hU :
      uniformity X = Filter.comap (fun p : X × X ↦ (p.2 : Z) - (p.1 : Z)) (nhds (0 : Z)) := by
    rw [uniformity_subtype, uniformity_eq_comap_nhds_zero, Filter.comap_comap]
    rfl
  rw [hU]
  exact ((LocallyConvexSpace.convex_basis_zero ℝ Z).comap
    (fun p : X × X ↦ (p.2 : Z) - (p.1 : Z))).to_hasBasis
    (fun V ⟨hV0, hVconv⟩ ↦
      ⟨{p : X × X | (p.2 : Z) - (p.1 : Z) ∈ V},
        mem_locallyConvexSubspaceBase.mpr ⟨V, hV0, hVconv, rfl⟩, Set.Subset.rfl⟩)
    (fun _ hB ↦ by
      obtain ⟨V, hV0, hVconv, rfl⟩ := mem_locallyConvexSubspaceBase.mp hB
      exact ⟨V, ⟨hV0, hVconv⟩, Set.Subset.rfl⟩)

end LocallyConvexSubspaceBase

/-! ### Convex Hulls and Primitive Nonexpansive Mappings -/

section ConvexHullNonexpansive

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

private lemma multivaluedImage_subspaceConvexHull_subset {W : Type*} {X : Set Z} (F : W → Set X)
    (S : Set W) :
    multivaluedImage (subspaceConvexHull X ∘ F) S ⊆
      subspaceConvexHull X (multivaluedImage F S) := by
  intro u hu
  rcases mem_multivaluedImage.mp hu with ⟨z, hz, huz⟩
  refine mem_subspaceConvexHull.mpr (convexHull_mono (Set.image_mono ?_)
    (mem_subspaceConvexHull.mp huz))
  exact fun y hy ↦ mem_multivaluedImage.mpr ⟨z, hz, hy⟩

/-- If $X \subseteq Z$ is convex and every $B \in \mathcal{B}$ is a translation-invariant convex
subspace entourage on $X$, then $F(Y \cap B(x)) \subseteq B(F(x))$ implies
$(\mathrm{conv}_X \circ F)(Y \cap B(x)) \subseteq B(\mathrm{conv}_X(F(x)))$ for all
$B \in \mathcal{B}$ (``, `\eqref{co7}`). -/
theorem multivaluedImage_subspaceConvexHull_inter_subset {X : Set Z} (hX : Convex ℝ X)
    {ℬ : Set (Set (X × X))} (hℬ : ∀ B ∈ ℬ, IsTranslationConvexSubspaceEntourage X B)
    {F : X → Set X} {Y : Set X} {x : X}
    (hB : ∀ B ∈ ℬ, multivaluedImage F (Y ∩ entouragePointBall B x) ⊆ entourageSetBall B (F x)) :
    ∀ B ∈ ℬ,
      multivaluedImage (subspaceConvexHull X ∘ F) (Y ∩ entouragePointBall B x) ⊆
        entourageSetBall B (subspaceConvexHull X (F x)) := by
  intro B hB_mem u hu
  have hu' : u ∈ subspaceConvexHull X (multivaluedImage F (Y ∩ entouragePointBall B x)) :=
    multivaluedImage_subspaceConvexHull_subset F _ hu
  obtain ⟨V, hV, hB_set⟩ := (hℬ B hB_mem).image_val_entourageSetBall
  have hsub_add :
      Subtype.val '' multivaluedImage F (Y ∩ entouragePointBall B x) ⊆
        V + Subtype.val '' F x := by
    calc Subtype.val '' multivaluedImage F (Y ∩ entouragePointBall B x)
        ⊆ Subtype.val '' entourageSetBall B (F x) := Set.image_mono (hB B hB_mem)
      _ = (V + Subtype.val '' F x) ∩ X := hB_set (F x)
      _ ⊆ V + Subtype.val '' F x := Set.inter_subset_left
  have hconv_sub :
      convexHull ℝ (Subtype.val '' multivaluedImage F (Y ∩ entouragePointBall B x)) ⊆
        V + Subtype.val '' subspaceConvexHull X (F x) := by
    rw [image_val_subspaceConvexHull_of_convex hX (F x)]
    exact convexHull_subset_add_convexHull hV hsub_add
  have hu_mem :
      (u : Z) ∈ Subtype.val '' entourageSetBall B (subspaceConvexHull X (F x)) := by
    rw [hB_set (subspaceConvexHull X (F x))]
    exact ⟨hconv_sub (mem_subspaceConvexHull.mp hu'), u.2⟩
  rcases hu_mem with ⟨w, hw, hwu⟩
  exact Subtype.ext hwu ▸ hw

/-- Specialization of `multivaluedImage_subspaceConvexHull_inter_subset` to the canonical locally
convex subspace base `locallyConvexSubspaceBase X` (``, `\eqref{co7}`). -/
theorem multivaluedImage_subspaceConvexHull_inter_subset_locallyConvexSubspaceBase
    [TopologicalSpace Z] {X : Set Z} (hX : Convex ℝ X) {F : X → Set X} {Y : Set X} {x : X}
    (hB : ∀ B ∈ locallyConvexSubspaceBase X,
      multivaluedImage F (Y ∩ entouragePointBall B x) ⊆ entourageSetBall B (F x)) :
    ∀ B ∈ locallyConvexSubspaceBase X,
      multivaluedImage (subspaceConvexHull X ∘ F) (Y ∩ entouragePointBall B x) ⊆
        entourageSetBall B (subspaceConvexHull X (F x)) :=
  multivaluedImage_subspaceConvexHull_inter_subset hX
    (fun _ ↦ isTranslationConvexSubspaceEntourage_of_mem_locallyConvexSubspaceBase) hB

/-- Ambient-space convex-hull inclusion for a translation-invariant convex relation
$(u, v) \in B \iff v - u \in V$ on $Z \times Z$: if $F(Y \cap B(x)) \subseteq B(F(x))$, then
$(\mathrm{conv} \circ F)(Y \cap B(x)) \subseteq B(\mathrm{conv}(F(x)))$ (``). -/
theorem multivaluedImage_convexHull_inter_subset {V : Set Z} (hV : Convex ℝ V) {B : Set (Z × Z)}
    (hBV : ∀ u v : Z, (u, v) ∈ B ↔ v - u ∈ V) {F : Z → Set Z} {Y : Set Z} {x : Z}
    (hB : multivaluedImage F (Y ∩ entouragePointBall B x) ⊆ entourageSetBall B (F x)) :
    multivaluedImage (convexHull ℝ ∘ F) (Y ∩ entouragePointBall B x) ⊆
      entourageSetBall B (convexHull ℝ (F x)) := by
  have hset : ∀ C : Set Z, entourageSetBall B C = V + C := by
    intro C
    ext w
    simp only [mem_entourageSetBall, hBV, Set.mem_add]
    exact ⟨fun ⟨c, hc, hwc⟩ ↦ ⟨w - c, hwc, c, hc, sub_add_cancel w c⟩,
      fun ⟨v, hv, c, hc, hvc⟩ ↦ ⟨c, hc, by simpa [← hvc, add_sub_cancel_right] using hv⟩⟩
  intro u hu
  rcases mem_multivaluedImage.mp hu with ⟨z, hz, huz⟩
  have hu_hull : u ∈ convexHull ℝ (multivaluedImage F (Y ∩ entouragePointBall B x)) :=
    convexHull_mono (fun y hy ↦ mem_multivaluedImage.mpr ⟨z, hz, hy⟩) huz
  have hsub : multivaluedImage F (Y ∩ entouragePointBall B x) ⊆ V + F x := by
    rwa [← hset (F x)]
  rw [hset (convexHull ℝ (F x))]
  exact convexHull_subset_add_convexHull hV hsub hu_hull

/-- If $X \subseteq Z$ is convex, every $B \in \mathcal{B}$ is a translation-invariant convex
subspace entourage on $X$, and $F : X \to \mathcal{P}(X)$ is primitive nonexpansive with respect to
$\mathcal{B}$, then `subspaceConvexHull X ∘ F` is primitive nonexpansive with respect to
$\mathcal{B}$ (``). -/
theorem IsPrimitiveNonexpansive.subspaceConvexHull_comp {X : Set Z} (hX : Convex ℝ X)
    {ℬ : Set (Set (X × X))} (hℬ : ∀ B ∈ ℬ, IsTranslationConvexSubspaceEntourage X B)
    {F : X → Set X} (hF : IsPrimitiveNonexpansive ℬ F) :
    IsPrimitiveNonexpansive ℬ (subspaceConvexHull X ∘ F) := by
  rw [isPrimitiveNonexpansive_iff]
  intro x B hB_mem
  have hstep := multivaluedImage_subspaceConvexHull_inter_subset hX hℬ (Y := Set.univ) (x := x)
    (fun B' hB' ↦ by simpa only [Set.univ_inter] using isPrimitiveNonexpansive_iff.mp hF x B' hB')
    B hB_mem
  simpa only [Set.univ_inter, Function.comp_apply] using hstep

/-- Specialization of `IsPrimitiveNonexpansive.subspaceConvexHull_comp` to the canonical locally
convex subspace base `locallyConvexSubspaceBase X` (``). -/
theorem IsPrimitiveNonexpansive.subspaceConvexHull_comp_locallyConvexSubspaceBase
    [TopologicalSpace Z] {X : Set Z} (hX : Convex ℝ X) {F : X → Set X}
    (hF : IsPrimitiveNonexpansive (locallyConvexSubspaceBase X) F) :
    IsPrimitiveNonexpansive (locallyConvexSubspaceBase X) (subspaceConvexHull X ∘ F) :=
  hF.subspaceConvexHull_comp hX fun _ ↦
    isTranslationConvexSubspaceEntourage_of_mem_locallyConvexSubspaceBase

/-- Ambient-space convex-hull preservation of primitive nonexpansiveness on $Z$: if every
$B \in \mathcal{B}$ has the translation-invariant convex form $(u, v) \in B \iff v - u \in V$ for
some convex $V \subseteq Z$, and $F : Z \to \mathcal{P}(Z)$ is primitive nonexpansive with respect
to $\mathcal{B}$, then `convexHull ℝ ∘ F` is primitive nonexpansive with respect to $\mathcal{B}$
(``). -/
theorem IsPrimitiveNonexpansive.convexHull_comp {ℬ : Set (Set (Z × Z))}
    (hℬ : ∀ B ∈ ℬ, ∃ V : Set Z, Convex ℝ V ∧ ∀ u v : Z, (u, v) ∈ B ↔ v - u ∈ V)
    {F : Z → Set Z} (hF : IsPrimitiveNonexpansive ℬ F) :
    IsPrimitiveNonexpansive ℬ (convexHull ℝ ∘ F) := by
  rw [isPrimitiveNonexpansive_iff]
  intro x B hB_mem
  obtain ⟨V, hV, hBV⟩ := hℬ B hB_mem
  have hstep := multivaluedImage_convexHull_inter_subset hV hBV (F := F) (Y := Set.univ) (x := x)
    (by simpa only [Set.univ_inter] using isPrimitiveNonexpansive_iff.mp hF x B hB_mem)
  simpa only [Set.univ_inter, Function.comp_apply] using hstep

/-- Non-vacuity witness on the proper convex subspace $X = [0, 4] \subseteq \mathbb{R}$ with proper
nonempty invariant subset $Y = \{x \in X \mid x \le 2\}$: there exists a non-convex-valued,
multivalued, primitive nonexpansive mapping $F : X \to \mathcal{P}(X)$ with $F(Y) \subseteq Y$
with respect to `locallyConvexSubspaceBase X` satisfying both `\eqref{co7}` (``) and
primitive nonexpansiveness of `subspaceConvexHull X ∘ F` (``). -/
theorem exists_nonconvex_isPrimitiveNonexpansive_locallyConvexSubspaceBase_Icc :
    let X : Set ℝ := Set.Icc 0 4
    let Y : Set X := {x : X | (x : ℝ) ≤ 2}
    (uniformity X).HasBasis (fun B ↦ B ∈ locallyConvexSubspaceBase X) id ∧
      Y.Nonempty ∧
      Y ≠ Set.univ ∧
      ∃ F : X → Set X,
        IsMultivaluedMap F ∧
        multivaluedImage F Y ⊆ Y ∧
        (∃ x : X, ¬ Convex ℝ (Subtype.val '' F x)) ∧
        IsPrimitiveNonexpansive (locallyConvexSubspaceBase X) F ∧
        (∀ x : X, ∀ B ∈ locallyConvexSubspaceBase X,
          multivaluedImage (subspaceConvexHull X ∘ F) (Y ∩ entouragePointBall B x) ⊆
            entourageSetBall B (subspaceConvexHull X (F x))) ∧
        IsPrimitiveNonexpansive (locallyConvexSubspaceBase X) (subspaceConvexHull X ∘ F) := by
  intro X Y
  have hY_ne : Y.Nonempty := ⟨⟨0, by norm_num [X]⟩, by simp [Y]⟩
  have hY_proper : Y ≠ Set.univ := by
    intro hEq
    have h4 : (⟨4, by norm_num [X]⟩ : X) ∈ Y := hEq ▸ Set.mem_univ _
    change (4 : ℝ) ≤ 2 at h4
    linarith
  refine ⟨hasBasis_uniformity_locallyConvexSubspaceBase X, hY_ne, hY_proper, ?_⟩
  let leftPt : X → X := fun x ↦ ⟨(x : ℝ) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
  let rightPt : X → X := fun x ↦ ⟨(x : ℝ) / 2 + 1, by constructor <;> linarith [x.2.1, x.2.2]⟩
  let F : X → Set X := fun x ↦ {leftPt x, rightPt x}
  have hF_mv : IsMultivaluedMap F := isMultivaluedMap_iff.mpr fun x ↦ ⟨leftPt x, by simp [F]⟩
  have hF_inv : multivaluedImage F Y ⊆ Y := by
    intro u hu
    rcases mem_multivaluedImage.mp hu with ⟨x, hxY, hux⟩
    have hx2 : (x : ℝ) ≤ 2 := hxY
    rcases hux with rfl | rfl
    · change (x : ℝ) / 2 ≤ 2
      linarith
    · change (x : ℝ) / 2 + 1 ≤ 2
      linarith
  have hF_nonconv : ∃ x : X, ¬ Convex ℝ (Subtype.val '' F x) := by
    refine ⟨⟨0, by norm_num [X]⟩, fun hconv ↦ ?_⟩
    have h0 : (0 : ℝ) ∈ Subtype.val '' F ⟨0, by norm_num [X]⟩ :=
      ⟨leftPt ⟨0, by norm_num [X]⟩, by simp [F], by simp [leftPt]⟩
    have h1 : (1 : ℝ) ∈ Subtype.val '' F ⟨0, by norm_num [X]⟩ :=
      ⟨rightPt ⟨0, by norm_num [X]⟩, by simp [F], by simp [rightPt]⟩
    have hmid : (1 / 2 : ℝ) ∈ Subtype.val '' F ⟨0, by norm_num [X]⟩ := by
      have hm := hconv h0 h1 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num)
      simpa using hm
    rcases hmid with ⟨u, hu, hu_val⟩
    rcases hu with rfl | rfl <;> norm_num [leftPt, rightPt] at hu_val
  have hF_ne : IsPrimitiveNonexpansive (locallyConvexSubspaceBase X) F := by
    rw [isPrimitiveNonexpansive_iff_forall_subset]
    intro x B hB y hy w hw
    obtain ⟨V, hV0, hVconv, rfl⟩ := mem_locallyConvexSubspaceBase.mp hB
    have h0V : (0 : ℝ) ∈ V := mem_of_mem_nhds hV0
    have hyx : (y : ℝ) - (x : ℝ) ∈ V := mem_entouragePointBall.mp hy
    have hhalf : ((y : ℝ) - (x : ℝ)) / 2 ∈ V := by
      have hm := hVconv h0V hyx (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num)
      convert hm using 1
      ring
    rcases hw with rfl | rfl
    · refine mem_entourageSetBall.mpr ⟨leftPt x, by simp [F], ?_⟩
      change (y : ℝ) / 2 - (x : ℝ) / 2 ∈ V
      convert hhalf using 1
      ring
    · refine mem_entourageSetBall.mpr ⟨rightPt x, by simp [F], ?_⟩
      change ((y : ℝ) / 2 + 1) - ((x : ℝ) / 2 + 1) ∈ V
      convert hhalf using 1
      ring
  have hF_co7 :
      ∀ x : X, ∀ B ∈ locallyConvexSubspaceBase X,
        multivaluedImage (subspaceConvexHull X ∘ F) (Y ∩ entouragePointBall B x) ⊆
          entourageSetBall B (subspaceConvexHull X (F x)) :=
    fun x ↦ multivaluedImage_subspaceConvexHull_inter_subset_locallyConvexSubspaceBase
      (convex_Icc 0 4) fun B hB ↦
        (multivaluedImage_mono F Set.inter_subset_right).trans
          (isPrimitiveNonexpansive_iff.mp hF_ne x B hB)
  exact ⟨F, hF_mv, hF_inv, hF_nonconv, hF_ne, hF_co7,
    hF_ne.subspaceConvexHull_comp_locallyConvexSubspaceBase (convex_Icc 0 4)⟩

end ConvexHullNonexpansive

end Papers.arxiv_2104_03687

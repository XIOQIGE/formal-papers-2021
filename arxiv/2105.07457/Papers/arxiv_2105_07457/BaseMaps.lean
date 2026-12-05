module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Curi, "Constructive Strong
   Regularity and the extension property of a compactification", arXiv:2105.07457 (Ann. Pure
   Appl. Logic, 2023, DOI: https://doi.org/10.1016/j.apal.2022.103154),
   https://arxiv.org/abs/2105.07457. Original paper copyright (c) 2021-2023 Giovanni Curi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import PaperLib.Order.FormalTopology.BasicCover
public import PaperLib.Order.Frame.Regular
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Locales Constructively: Base-Level Maps, Dense Embeddings, and Scales

Formalization of Section 2 of Giovanni Curi,
*Constructive Strong Regularity and the extension property of a compactification*,
arXiv:2105.07457 (`main.tex`, lines 240--341), on canonical
`Order.Frame`, `FrameHom`, `Order.RatherBelow`, `Order.IsRegularFrame`, and
`FormalTopology.IsSuplatticeBase` carriers.

## Main declarations

- **Base-level continuous maps** (lines 258--275):
  `Papers.arxiv_2105_07457.FormalTopology.IsSuplatticeBase.mono`,
  `Papers.arxiv_2105_07457.FormalTopology.IsBasisContinuousMap`,
  `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap`,
  `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.toFrameHom`,
  `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.toFrameHom_coe_mem`,
  `Papers.arxiv_2105_07457.FormalTopology.frameHomEquivBasisContinuousMap`,
  `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.id`,
  `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.comp`,
  `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.toFrameHom_comp`,
Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.surjective_toFrameHom_iff_exists_biSup.
- **Frame-homomorphism density, embeddings, and basis characterizations** (lines 276--282):
  `Papers.arxiv_2105_07457.FrameHom.IsDense`,
  `Papers.arxiv_2105_07457.FrameHom.IsCodense`,
  `Papers.arxiv_2105_07457.FrameHom.IsDenseEmbedding`,
  `Papers.arxiv_2105_07457.FrameHom.ratherBelow_map`,
  `Papers.arxiv_2105_07457.Order.isRegularFrame_iff_basis`,
  `Papers.arxiv_2105_07457.Order.isCompactElement_top_iff_basis`.
- **Density and uniqueness lemma** (`\label{denseoneone}`, lines 285--309):
  `Papers.arxiv_2105_07457.FrameHom.map_compl_of_isDense_of_surjective`,
  `Papers.arxiv_2105_07457.FrameHom.IsDenseEmbedding.map_compl`,
  `Papers.arxiv_2105_07457.FrameHom.isCodense_of_isDense_of_isCompact_of_isRegular`,
  `Papers.arxiv_2105_07457.FrameHom.injective_of_isDense_of_isCompact_of_isRegular`,
  `Papers.arxiv_2105_07457.FrameHom.eq_of_comp_eq_of_isDense_of_isRegular`.
- **Scales and complete regularity** (lines 313--341):
  `Papers.arxiv_2105_07457.Order.FrameScale`,
  `Papers.arxiv_2105_07457.Order.ReallyInside`,
  `Papers.arxiv_2105_07457.Order.ReallyInside.mono_right`,
  `Papers.arxiv_2105_07457.Order.ReallyInside.interpolates`,
  `Papers.arxiv_2105_07457.Order.IsCompletelyRegularOnBasis`,
  `Papers.arxiv_2105_07457.Order.isCompletelyRegularOnBasis_iff_eq_sSup_reallyInside`,
  `Papers.arxiv_2105_07457.Order.IsCompletelyRegularBasis`,
  `Papers.arxiv_2105_07457.Order.IsCompletelyRegularBasis.mono`,
`Papers.arxiv_2105_07457.Order.exists_isCompletelyRegularBasis_of_isCompletelyRegularOnBasis`.
- **Nontrivial positive and sharpness witnesses**: positive witnesses on `Bool`,
  `TopologicalSpace.Opens ℝ`, and `TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)`, and sharpness
  counterexamples on `Fin 3` and `TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)`.

## Source correspondence

- `main.tex`:
  - Basis extension (line 258):
    `Papers.arxiv_2105_07457.FormalTopology.IsSuplatticeBase.mono`.
  - Continuous maps on bases (lines 263--275):
    `Papers.arxiv_2105_07457.FormalTopology.IsBasisContinuousMap`,
    `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap`,
    `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.toFrameHom`,
    `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.toFrameHom_coe_mem`,
    `Papers.arxiv_2105_07457.FormalTopology.frameHomEquivBasisContinuousMap`,
    `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.comp`,
    `Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.toFrameHom_comp`.
  - Dense maps, embeddings, compactness, regularity (lines 276--282):
    `Papers.arxiv_2105_07457.FrameHom.IsDense`,
    `Papers.arxiv_2105_07457.FrameHom.IsCodense`,
    `Papers.arxiv_2105_07457.FrameHom.IsDenseEmbedding`,
    `Papers.arxiv_2105_07457.FrameHom.ratherBelow_map`,
Papers.arxiv_2105_07457.FormalTopology.BasisContinuousMap.surjective_toFrameHom_iff_exists_biSup,
    `Papers.arxiv_2105_07457.Order.isCompactElement_top_iff_basis`,
    `Papers.arxiv_2105_07457.Order.isRegularFrame_iff_basis`.
  - Lemma `\label{denseoneone}` (lines 285--309):
    - Part i: `Papers.arxiv_2105_07457.FrameHom.map_compl_of_isDense_of_surjective`,
      `Papers.arxiv_2105_07457.FrameHom.IsDenseEmbedding.map_compl`.
    - Part ii:
      `Papers.arxiv_2105_07457.FrameHom.isCodense_of_isDense_of_isCompact_of_isRegular`,
      `Papers.arxiv_2105_07457.FrameHom.injective_of_isDense_of_isCompact_of_isRegular`.
    - Part iii: `Papers.arxiv_2105_07457.FrameHom.eq_of_comp_eq_of_isDense_of_isRegular`.
  - Scales and complete regularity (lines 313--341):
    `Papers.arxiv_2105_07457.Order.FrameScale`,
    `Papers.arxiv_2105_07457.Order.ReallyInside`,
    `Papers.arxiv_2105_07457.Order.ReallyInside.interpolates`,
    `Papers.arxiv_2105_07457.Order.ReallyInside.mono_right`,
    `Papers.arxiv_2105_07457.Order.IsCompletelyRegularOnBasis`,
    `Papers.arxiv_2105_07457.Order.IsCompletelyRegularBasis`,
`Papers.arxiv_2105_07457.Order.exists_isCompletelyRegularBasis_of_isCompletelyRegularOnBasis`
    (unlabelled Lemma, lines 331--337),
    `Papers.arxiv_2105_07457.Order.IsCompletelyRegularBasis.mono`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_07457

open FormalTopology Order

/-! ### Base-level continuous maps -/

namespace FormalTopology

section BaseMono

variable {L : Type*} [CompleteLattice L]

/-- Any superset `B'` of a suplattice base `B` of a complete lattice `L` is again a suplattice
base of `L`. -/
theorem IsSuplatticeBase.mono {B B' : Set L} (hB : IsSuplatticeBase B) (hBB' : B ⊆ B') :
    IsSuplatticeBase B' := by
  rw [isSuplatticeBase_def] at hB ⊢
  intro p
  refine le_antisymm (sSup_le fun _ ha ↦ ha.2) ?_
  calc
    p = sSup {a ∈ B | a ≤ p} := (hB p).symm
    _ ≤ sSup {a ∈ B' | a ≤ p} := sSup_le_sSup fun _ ha ↦ ⟨hBB' ha.1, ha.2⟩

end BaseMono

section IsBasisContinuousMap

variable {M L : Type*} [CompleteLattice M] [CompleteLattice L]

/-- A map `f : B → L` from a subset `B : Set M` to `L` is a *basis-level continuous map*
(representing a locale morphism into `M`) if its image joins to `⊤`, it converts binary meets in
`L` into joins over common lower bounds in `B`, and it preserves covering relations in `B`. -/
def IsBasisContinuousMap (B : Set M) (f : B → L) : Prop :=
  (⨆ a : B, f a = ⊤) ∧
    (∀ a b : B, f a ⊓ f b = ⨆ (c : B) (_ : (c : M) ≤ a ∧ (c : M) ≤ b), f c) ∧
    (∀ (a : B) (U : Set B), (a : M) ≤ ⨆ b ∈ U, (b : M) → f a ≤ ⨆ b ∈ U, f b)

/-- Unfolding equation for `FormalTopology.IsBasisContinuousMap`. -/
theorem isBasisContinuousMap_def (B : Set M) (f : B → L) :
    IsBasisContinuousMap B f =
      ((⨆ a : B, f a = ⊤) ∧
        (∀ a b : B, f a ⊓ f b = ⨆ (c : B) (_ : (c : M) ≤ a ∧ (c : M) ≤ b), f c) ∧
        (∀ (a : B) (U : Set B), (a : M) ≤ ⨆ b ∈ U, (b : M) → f a ≤ ⨆ b ∈ U, f b)) :=
  rfl

/-- Logical equivalence unfolding `FormalTopology.IsBasisContinuousMap`. -/
@[simp, grind =]
theorem isBasisContinuousMap_iff {B : Set M} {f : B → L} :
    IsBasisContinuousMap B f ↔
      (⨆ a : B, f a = ⊤) ∧
        (∀ a b : B, f a ⊓ f b = ⨆ (c : B) (_ : (c : M) ≤ a ∧ (c : M) ≤ b), f c) ∧
        (∀ (a : B) (U : Set B), (a : M) ≤ ⨆ b ∈ U, (b : M) → f a ≤ ⨆ b ∈ U, f b) :=
  Iff.rfl

/-- A basis-level continuous map joins to `⊤` across the basis. -/
theorem IsBasisContinuousMap.iSup_eq_top {B : Set M} {f : B → L}
    (hf : IsBasisContinuousMap B f) : ⨆ a : B, f a = ⊤ :=
  hf.1

/-- A basis-level continuous map satisfies `f a ⊓ f b = ⨆ c ≤ a, b, f c`. -/
theorem IsBasisContinuousMap.inf_eq {B : Set M} {f : B → L}
    (hf : IsBasisContinuousMap B f) (a b : B) :
    f a ⊓ f b = ⨆ (c : B) (_ : (c : M) ≤ a ∧ (c : M) ≤ b), f c :=
  hf.2.1 a b

/-- A basis-level continuous map respects covers `(a : M) ≤ ⨆ b ∈ U, (b : M)`. -/
theorem IsBasisContinuousMap.le_biSup {B : Set M} {f : B → L}
    (hf : IsBasisContinuousMap B f) {a : B} {U : Set B} (h : (a : M) ≤ ⨆ b ∈ U, (b : M)) :
    f a ≤ ⨆ b ∈ U, f b :=
  hf.2.2 a U h

/-- A basis-level continuous map is monotone with respect to the induced order on `B`. -/
theorem IsBasisContinuousMap.mono {B : Set M} {f : B → L}
    (hf : IsBasisContinuousMap B f) {a b : B} (hab : (a : M) ≤ b) : f a ≤ f b := by
  have hcover : (a : M) ≤ ⨆ c ∈ ({b} : Set B), (c : M) := by simpa using hab
  simpa using hf.le_biSup hcover

end IsBasisContinuousMap

/-- A bundled basis-level continuous map from a basis `B : Set M` of a frame `M` into a frame `L`,
representing a continuous map of locales from `L` to `M`. -/
structure BasisContinuousMap {M : Type*} [Order.Frame M] (B : Set M) (L : Type*)
    [Order.Frame L] where
  /-- Underlying function on the basis `B`. -/
  toFun : B → L
  /-- Proof that `toFun` satisfies the three continuity axioms on `B`. -/
  isBasisContinuousMap : IsBasisContinuousMap B toFun

namespace BasisContinuousMap

section Frame

variable {M L : Type*} [Order.Frame M] [Order.Frame L] {B : Set M}

/-- Coercion of a `BasisContinuousMap B L` to a function `B → L`. -/
instance instFunLike : FunLike (BasisContinuousMap B L) B L where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
lemma toFun_eq_coe (f : BasisContinuousMap B L) : f.toFun = f := rfl

@[simp, norm_cast]
lemma coe_mk (f : B → L) (hf : IsBasisContinuousMap B f) :
    ((mk f hf : BasisContinuousMap B L) : B → L) = f :=
  rfl

/-- Two basis-level continuous maps are equal iff they agree on every element of `B`. -/
@[ext]
theorem ext {f g : BasisContinuousMap B L} (h : ∀ a : B, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Coercion of `BasisContinuousMap B L` to `B → L` is injective. -/
theorem coe_injective : Function.Injective (fun f : BasisContinuousMap B L ↦ (f : B → L)) :=
  DFunLike.coe_injective

@[simp]
theorem iSup_eq_top (f : BasisContinuousMap B L) : ⨆ a : B, f a = ⊤ :=
  f.isBasisContinuousMap.iSup_eq_top

/-- Binary meet compatibility of a `BasisContinuousMap`. -/
theorem inf_eq (f : BasisContinuousMap B L) (a b : B) :
    f a ⊓ f b = ⨆ (c : B) (_ : (c : M) ≤ a ∧ (c : M) ≤ b), f c :=
  f.isBasisContinuousMap.inf_eq a b

/-- Covering preservation of a `BasisContinuousMap`. -/
theorem le_biSup (f : BasisContinuousMap B L) {a : B} {U : Set B}
    (h : (a : M) ≤ ⨆ b ∈ U, (b : M)) : f a ≤ ⨆ b ∈ U, f b :=
  f.isBasisContinuousMap.le_biSup h

/-- A `BasisContinuousMap` is monotone in the ambient order on `M`. -/
theorem mono (f : BasisContinuousMap B L) {a b : B} (hab : (a : M) ≤ b) : f a ≤ f b :=
  f.isBasisContinuousMap.mono hab

/-- Extend a basis-level continuous map `f : BasisContinuousMap B L` on a suplattice base `B` to
a frame homomorphism `FrameHom M L` via `a ↦ ⨆ (b : B) (_ : (b : M) ≤ a), f b`. -/
def toFrameHom (f : BasisContinuousMap B L) (hB : IsSuplatticeBase B) : FrameHom M L where
  toFun a := ⨆ (b : B) (_ : (b : M) ≤ a), f b
  map_inf' a₁ a₂ := by
    refine le_antisymm ?_ ?_
    · exact le_inf
        (iSup₂_le fun b hb ↦ le_iSup₂ (f := fun (d : B) (_ : (d : M) ≤ a₁) ↦ f d)
          b (hb.trans inf_le_left))
        (iSup₂_le fun b hb ↦ le_iSup₂ (f := fun (d : B) (_ : (d : M) ≤ a₂) ↦ f d)
          b (hb.trans inf_le_right))
    · simp_rw [iSup_inf_eq, inf_iSup_eq]
      refine iSup₂_le fun b₁ hb₁ ↦ iSup₂_le fun b₂ hb₂ ↦ ?_
      rw [f.inf_eq b₁ b₂]
      exact iSup₂_le fun c ⟨hcb₁, hcb₂⟩ ↦
        le_iSup₂ (f := fun (d : B) (_ : (d : M) ≤ a₁ ⊓ a₂) ↦ f d) c
          (le_inf (hcb₁.trans hb₁) (hcb₂.trans hb₂))
  map_top' := by
    refine le_antisymm le_top ?_
    rw [← f.iSup_eq_top]
    exact iSup_le fun b ↦ le_iSup₂ (f := fun (d : B) (_ : (d : M) ≤ ⊤) ↦ f d) b le_top
  map_sSup' U := by
    refine le_antisymm ?_ (sSup_le ?_)
    · refine iSup₂_le fun b hb ↦ ?_
      let V : Set B := {c : B | ∃ u ∈ U, (c : M) ≤ u}
      have hcov : (b : M) ≤ ⨆ c ∈ V, (c : M) := by
        refine hb.trans (sSup_le fun u hu ↦ ?_)
        have hu_eq : sSup {x ∈ B | x ≤ u} = u := by
          rw [isSuplatticeBase_def] at hB
          exact hB u
        rw [← hu_eq]
        exact sSup_le fun x ⟨hxB, hxu⟩ ↦ le_iSup₂ (f := fun (c : B) (_ : c ∈ V) ↦ (c : M))
          ⟨x, hxB⟩ ⟨u, hu, hxu⟩
      refine (f.le_biSup hcov).trans (iSup₂_le fun c ⟨u, huU, hcu⟩ ↦ ?_)
      exact (le_iSup₂ (f := fun (d : B) (_ : (d : M) ≤ u) ↦ f d) c hcu).trans
        (le_sSup ⟨u, huU, rfl⟩)
    · rintro _ ⟨u, huU, rfl⟩
      exact iSup₂_le fun b hbu ↦
        le_iSup₂ (f := fun (d : B) (_ : (d : M) ≤ sSup U) ↦ f d) b (hbu.trans (le_sSup huU))

/-- Unfolding equation for `BasisContinuousMap.toFrameHom`. -/
theorem toFrameHom_def (f : BasisContinuousMap B L) (hB : IsSuplatticeBase B) :
    ⇑(f.toFrameHom hB) = fun a : M ↦ ⨆ (b : B) (_ : (b : M) ≤ a), f b :=
  rfl

/-- Pointwise evaluation formula for `BasisContinuousMap.toFrameHom`. -/
@[grind =]
theorem toFrameHom_apply (f : BasisContinuousMap B L) (hB : IsSuplatticeBase B) (a : M) :
    f.toFrameHom hB a = ⨆ (b : B) (_ : (b : M) ≤ a), f b :=
  rfl

/-- Extending a `BasisContinuousMap` to a `FrameHom` agrees with `f` on every basic element
`(b : M)` for `b : B`. -/
@[simp]
theorem toFrameHom_coe_mem (f : BasisContinuousMap B L) (hB : IsSuplatticeBase B) (b : B) :
    f.toFrameHom hB (b : M) = f b := by
  rw [toFrameHom_apply]
  exact le_antisymm
    (iSup₂_le fun c hcb ↦ f.mono hcb)
    (le_iSup₂ (f := fun (d : B) (_ : (d : M) ≤ (b : M)) ↦ f d) b le_rfl)

/-- Variant of `toFrameHom_coe_mem` taking an ambient element `b : M` and proof `hb : b ∈ B`. -/
theorem toFrameHom_mem (f : BasisContinuousMap B L) (hB : IsSuplatticeBase B) {b : M}
    (hb : b ∈ B) : f.toFrameHom hB b = f ⟨b, hb⟩ :=
  f.toFrameHom_coe_mem hB ⟨b, hb⟩

/-- Surjectivity of `f.toFrameHom hB` holds if and only if every element of `L` is a join of
elements of the form `f b` (`b ∈ U`). -/
theorem surjective_toFrameHom_iff_exists_biSup (f : BasisContinuousMap B L)
    (hB : IsSuplatticeBase B) :
    Function.Surjective (f.toFrameHom hB) ↔ ∀ a : L, ∃ U : Set B, ⨆ b ∈ U, f b = a := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := h a
    exact ⟨{b : B | (b : M) ≤ m}, rfl⟩
  · obtain ⟨U, rfl⟩ := h a
    refine ⟨⨆ b ∈ U, (b : M), ?_⟩
    rw [map_iSup₂]
    simp_rw [f.toFrameHom_coe_mem hB]

end Frame

end BasisContinuousMap

section EquivAndComp

variable {L M N : Type*} [Order.Frame L] [Order.Frame M] [Order.Frame N]

/-- Restricting a frame homomorphism `g : FrameHom M L` to a suplattice base `B : Set M` yields a
basis-level continuous map. -/
theorem isBasisContinuousMap_of_frameHom {B : Set M} (hB : IsSuplatticeBase B)
    (g : FrameHom M L) : IsBasisContinuousMap B (fun b : B ↦ g b) := by
  rw [isSuplatticeBase_def] at hB
  refine ⟨?_, fun a b ↦ ?_, fun a U haU ↦ ?_⟩
  · have htop : sSup {x ∈ B | x ≤ ⊤} = ⊤ := hB ⊤
    have hBtop : (⨆ b : B, (b : M)) = ⊤ := by
      rw [← htop]
      refine le_antisymm (sSup_le ?_) (sSup_le fun x ⟨hxB, _⟩ ↦
        le_iSup (fun b : B ↦ (b : M)) ⟨x, hxB⟩)
      rintro _ ⟨b, rfl⟩
      exact le_sSup ⟨b.2, le_top⟩
    calc
      ⨆ b : B, g b = g (⨆ b : B, (b : M)) := (map_iSup g _).symm
      _ = g ⊤ := by rw [hBtop]
      _ = ⊤ := map_top g
  · have hinf : sSup {x ∈ B | x ≤ (a : M) ⊓ b} = (a : M) ⊓ b := hB ((a : M) ⊓ b)
    have hBinf : (a : M) ⊓ b = ⨆ (c : B) (_ : (c : M) ≤ a ∧ (c : M) ≤ b), (c : M) := by
      refine le_antisymm ?_ (iSup₂_le fun c ⟨hca, hcb⟩ ↦ le_inf hca hcb)
      rw [← hinf]
      exact sSup_le fun x ⟨hxB, hxab⟩ ↦
        le_iSup₂ (f := fun (c : B) (_ : (c : M) ≤ a ∧ (c : M) ≤ b) ↦ (c : M))
          ⟨x, hxB⟩ ⟨hxab.trans inf_le_left, hxab.trans inf_le_right⟩
    rw [← map_inf, hBinf, map_iSup]
    simp_rw [map_iSup]
  · calc
      g a ≤ g (⨆ b ∈ U, (b : M)) := OrderHomClass.mono g haU
      _ = ⨆ b ∈ U, g b := by simp_rw [map_iSup]

/-- The bijection between frame homomorphisms `FrameHom M L` and basis-level continuous maps
`BasisContinuousMap B L` for any suplattice base `B` of `M`. -/
def frameHomEquivBasisContinuousMap {B : Set M} (hB : IsSuplatticeBase B) :
    FrameHom M L ≃ BasisContinuousMap B L where
  toFun g := ⟨fun b : B ↦ g b, isBasisContinuousMap_of_frameHom hB g⟩
  invFun f := f.toFrameHom hB
  left_inv g := by
    ext a
    rw [BasisContinuousMap.toFrameHom_apply]
    rw [isSuplatticeBase_def] at hB
    have ha : (⨆ (b : B) (_ : (b : M) ≤ a), (b : M)) = a := by
      refine le_antisymm (iSup₂_le fun _ hb ↦ hb) ?_
      nth_rw 1 [← hB a]
      exact sSup_le fun x ⟨hxB, hxa⟩ ↦
        le_iSup₂ (f := fun (b : B) (_ : (b : M) ≤ a) ↦ (b : M)) ⟨x, hxB⟩ hxa
    calc
      ⨆ (b : B) (_ : (b : M) ≤ a), g b = g (⨆ (b : B) (_ : (b : M) ≤ a), (b : M)) := by
        simp_rw [map_iSup]
      _ = g a := by rw [ha]
  right_inv f := by
    ext b
    exact f.toFrameHom_coe_mem hB b

@[simp]
theorem frameHomEquivBasisContinuousMap_apply {B : Set M} (hB : IsSuplatticeBase B)
    (g : FrameHom M L) (b : B) : frameHomEquivBasisContinuousMap hB g b = g b :=
  rfl

@[simp]
theorem frameHomEquivBasisContinuousMap_symm_apply {B : Set M} (hB : IsSuplatticeBase B)
    (f : BasisContinuousMap B L) :
    (frameHomEquivBasisContinuousMap hB).symm f = f.toFrameHom hB :=
  rfl

@[simp]
theorem toFrameHom_frameHomEquivBasisContinuousMap {B : Set M} (hB : IsSuplatticeBase B)
    (g : FrameHom M L) : (frameHomEquivBasisContinuousMap hB g).toFrameHom hB = g :=
  (frameHomEquivBasisContinuousMap hB).left_inv g

@[simp]
theorem frameHomEquivBasisContinuousMap_toFrameHom {B : Set M} (hB : IsSuplatticeBase B)
    (f : BasisContinuousMap B L) : frameHomEquivBasisContinuousMap hB (f.toFrameHom hB) = f :=
  (frameHomEquivBasisContinuousMap hB).right_inv f

namespace BasisContinuousMap

/-- The identity basis-level continuous map on a suplattice base `B : Set L`. -/
def id {B : Set L} (hB : IsSuplatticeBase B) : BasisContinuousMap B L :=
  frameHomEquivBasisContinuousMap hB (FrameHom.id L)

@[simp]
theorem id_apply {B : Set L} (hB : IsSuplatticeBase B) (b : B) : id hB b = (b : L) :=
  rfl

@[simp]
theorem toFrameHom_id {B : Set L} (hB : IsSuplatticeBase B) :
    (id hB).toFrameHom hB = FrameHom.id L :=
  toFrameHom_frameHomEquivBasisContinuousMap hB (FrameHom.id L)

/-- Composition of basis-level continuous maps: given `g : BasisContinuousMap B_M L` over a
suplattice base `B_M` of `M` and `f : BasisContinuousMap B_N M`, their composition sends `a : B_N`
to `(g.toFrameHom hBM) (f a) = ⨆ (x : B_M) (_ : (x : M) ≤ f a), g x`. -/
def comp {B_M : Set M} {B_N : Set N} (hBM : IsSuplatticeBase B_M)
    (g : BasisContinuousMap B_M L) (f : BasisContinuousMap B_N M) :
    BasisContinuousMap B_N L where
  toFun a := g.toFrameHom hBM (f a)
  isBasisContinuousMap := by
    refine ⟨?_, fun a b ↦ ?_, fun a U hU ↦ ?_⟩
    · rw [← map_iSup (g.toFrameHom hBM) (fun a : B_N ↦ f a), f.iSup_eq_top, map_top]
    · rw [← map_inf (g.toFrameHom hBM), f.inf_eq a b]
      simp_rw [map_iSup]
    · calc
        g.toFrameHom hBM (f a) ≤ g.toFrameHom hBM (⨆ b ∈ U, f b) :=
          OrderHomClass.mono (g.toFrameHom hBM) (f.le_biSup hU)
        _ = ⨆ b ∈ U, g.toFrameHom hBM (f b) := by simp_rw [map_iSup]

@[simp]
theorem comp_apply {B_M : Set M} {B_N : Set N} (hBM : IsSuplatticeBase B_M)
    (g : BasisContinuousMap B_M L) (f : BasisContinuousMap B_N M) (a : B_N) :
    g.comp hBM f a = g.toFrameHom hBM (f a) :=
  rfl

/-- Explicit supremum formula for composition of basis-level continuous maps. -/
theorem comp_apply_eq_iSup {B_M : Set M} {B_N : Set N} (hBM : IsSuplatticeBase B_M)
    (g : BasisContinuousMap B_M L) (f : BasisContinuousMap B_N M) (a : B_N) :
    g.comp hBM f a = ⨆ (x : B_M) (_ : (x : M) ≤ f a), g x :=
  rfl

/-- Extending the composition `g.comp hBM f` to a `FrameHom N L` agrees with the composition of
the extended frame homomorphisms. -/
theorem toFrameHom_comp {B_M : Set M} {B_N : Set N} (hBM : IsSuplatticeBase B_M)
    (hBN : IsSuplatticeBase B_N) (g : BasisContinuousMap B_M L)
    (f : BasisContinuousMap B_N M) :
    (g.comp hBM f).toFrameHom hBN = (g.toFrameHom hBM).comp (f.toFrameHom hBN) := by
  ext c
  rw [toFrameHom_apply, FrameHom.comp_apply]
  nth_rw 2 [toFrameHom_apply]
  simp_rw [map_iSup]
  rfl

end BasisContinuousMap

/-- The bijection `frameHomEquivBasisContinuousMap` commutes with composition. -/
theorem frameHomEquivBasisContinuousMap_comp {B_M : Set M} {B_N : Set N}
    (hBM : IsSuplatticeBase B_M) (hBN : IsSuplatticeBase B_N) (ψ : FrameHom M L)
    (φ : FrameHom N M) :
    frameHomEquivBasisContinuousMap hBN (ψ.comp φ) =
      (frameHomEquivBasisContinuousMap hBM ψ).comp hBM
        (frameHomEquivBasisContinuousMap hBN φ) := by
  ext a
  simp

end EquivAndComp

end FormalTopology

/-! ### Frame-homomorphism properties and Lemma `\label{denseoneone}` -/

namespace FrameHom

section CompleteLattice

variable {L M N : Type*} [CompleteLattice L] [CompleteLattice M] [CompleteLattice N]

/-- A frame homomorphism `f : FrameHom M L` (representing a locale map `L → M`) is *dense* if
`f a = ⊥` implies `a = ⊥`. -/
def IsDense (f : FrameHom M L) : Prop := ∀ a : M, f a = ⊥ → a = ⊥

/-- Unfolding equation for `FrameHom.IsDense`. -/
theorem isDense_def (f : FrameHom M L) : IsDense f = (∀ a : M, f a = ⊥ → a = ⊥) := rfl

/-- Logical equivalence unfolding `FrameHom.IsDense`. -/
@[simp, grind =]
theorem isDense_iff {f : FrameHom M L} : IsDense f ↔ ∀ a : M, f a = ⊥ → a = ⊥ := Iff.rfl

/-- Applying `IsDense` to an element `a` with `f a = ⊥`. -/
theorem IsDense.eq_bot {f : FrameHom M L} (hf : IsDense f) {a : M} (ha : f a = ⊥) : a = ⊥ :=
  hf a ha

/-- The identity frame homomorphism is dense. -/
theorem isDense_id : IsDense (FrameHom.id L) := fun _ h ↦ h

/-- The composition of dense frame homomorphisms is dense. -/
theorem IsDense.comp {g : FrameHom M L} {f : FrameHom N M} (hg : IsDense g) (hf : IsDense f) :
    IsDense (g.comp f) :=
  fun _ ha ↦ hf _ (hg _ ha)

/-- A frame homomorphism `f : FrameHom M L` is *codense* if `f a = ⊤` implies `a = ⊤`. -/
def IsCodense (f : FrameHom M L) : Prop := ∀ a : M, f a = ⊤ → a = ⊤

/-- Unfolding equation for `FrameHom.IsCodense`. -/
theorem isCodense_def (f : FrameHom M L) : IsCodense f = (∀ a : M, f a = ⊤ → a = ⊤) := rfl

/-- Logical equivalence unfolding `FrameHom.IsCodense`. -/
@[simp, grind =]
theorem isCodense_iff {f : FrameHom M L} : IsCodense f ↔ ∀ a : M, f a = ⊤ → a = ⊤ := Iff.rfl

/-- Applying `IsCodense` to an element `a` with `f a = ⊤`. -/
theorem IsCodense.eq_top {f : FrameHom M L} (hf : IsCodense f) {a : M} (ha : f a = ⊤) : a = ⊤ :=
  hf a ha

/-- The identity frame homomorphism is codense. -/
theorem isCodense_id : IsCodense (FrameHom.id L) := fun _ h ↦ h

/-- The composition of codense frame homomorphisms is codense. -/
theorem IsCodense.comp {g : FrameHom M L} {f : FrameHom N M} (hg : IsCodense g)
    (hf : IsCodense f) : IsCodense (g.comp f) :=
  fun _ ha ↦ hf _ (hg _ ha)

/-- A frame homomorphism `f : FrameHom M L` corresponds to a *dense embedding* of locales `L → M`
if `f` is both dense (`IsDense f`) and surjective (`Function.Surjective f`). -/
def IsDenseEmbedding (f : FrameHom M L) : Prop := IsDense f ∧ Function.Surjective f

/-- Unfolding equation for `FrameHom.IsDenseEmbedding`. -/
theorem isDenseEmbedding_def (f : FrameHom M L) :
    IsDenseEmbedding f = (IsDense f ∧ Function.Surjective f) :=
  rfl

/-- Logical equivalence unfolding `FrameHom.IsDenseEmbedding`. -/
@[simp, grind =]
theorem isDenseEmbedding_iff {f : FrameHom M L} :
    IsDenseEmbedding f ↔ IsDense f ∧ Function.Surjective f :=
  Iff.rfl

/-- A dense embedding is dense. -/
theorem IsDenseEmbedding.isDense {f : FrameHom M L} (hf : IsDenseEmbedding f) : IsDense f := hf.1

/-- A dense embedding corresponds to a surjective frame homomorphism. -/
theorem IsDenseEmbedding.surjective {f : FrameHom M L} (hf : IsDenseEmbedding f) :
    Function.Surjective f :=
  hf.2

end CompleteLattice

section Frame

variable {L M N : Type*} [Order.Frame L] [Order.Frame M] [Order.Frame N]

/-- Any frame homomorphism satisfies `f aᶜ ≤ (f a)ᶜ`. -/
theorem map_compl_le (f : FrameHom M L) (a : M) : f aᶜ ≤ (f a)ᶜ :=
  le_compl_iff_disjoint_left.mpr <| disjoint_iff.mpr <| by
    rw [← map_inf, inf_compl_eq_bot, map_bot]

/-- Frame homomorphisms preserve the rather-below relation `Order.RatherBelow`. -/
theorem ratherBelow_map (f : FrameHom M L) {a b : M} (h : Order.RatherBelow a b) :
    Order.RatherBelow (f a) (f b) := by
  rw [Order.ratherBelow_iff] at h ⊢
  refine top_unique ?_
  calc
    (⊤ : L) = f ⊤ := (map_top f).symm
    _ = f (aᶜ ⊔ b) := by rw [h]
    _ = f aᶜ ⊔ f b := map_sup f aᶜ b
    _ ≤ (f a)ᶜ ⊔ f b := sup_le_sup_right (map_compl_le f a) (f b)

/-- A dense, surjective frame homomorphism (representing a dense embedding of locales) preserves
pseudocomplements. -/
theorem map_compl_of_isDense_of_surjective {f : FrameHom M L} (hd : IsDense f)
    (hs : Function.Surjective f) (a : M) : f aᶜ = (f a)ᶜ := by
  refine le_antisymm (map_compl_le f a) ?_
  obtain ⟨b, hb⟩ := hs (f a)ᶜ
  have hba : f (b ⊓ a) = ⊥ := by rw [map_inf, hb, compl_inf_eq_bot]
  have hba_bot : b ⊓ a = ⊥ := hd.eq_bot hba
  have hle : b ≤ aᶜ := le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (inf_comm b a ▸ hba_bot))
  exact hb.symm.trans_le (OrderHomClass.mono f hle)

/-- Every dense embedding `IsDenseEmbedding f` preserves pseudocomplements. -/
theorem IsDenseEmbedding.map_compl {f : FrameHom M L} (hf : IsDenseEmbedding f) (a : M) :
    f aᶜ = (f a)ᶜ :=
  map_compl_of_isDense_of_surjective hf.isDense hf.surjective a

/-- A dense frame homomorphism from a regular frame `M` into a compact frame `L`
(`IsCompactElement (⊤ : L)`) is codense. -/
theorem isCodense_of_isDense_of_isCompact_of_isRegular {f : FrameHom M L} (hd : IsDense f)
    (hL : IsCompactElement (⊤ : L)) [Order.IsRegularFrame M] : IsCodense f := by
  intro a ha
  let S : Set M := {x : M | Order.RatherBelow x a}
  have ha_eq : a = sSup S := Order.IsRegularFrame.eq_sSup_ratherBelow a
  have htop_le : (⊤ : L) ≤ sSup (f '' S) := by rw [← ha, ha_eq, map_sSup]
  obtain ⟨t, htS, htop_t⟩ :=
    (_root_.isCompactElement_iff_exists_le_sSup_of_le_sSup ⊤).mp hL _ htop_le
  classical
  have hex : ∀ y ∈ t, ∃ x ∈ S, f x = y := fun y hy ↦ htS hy
  choose g hgS hgf using hex
  let F : Finset M := t.attach.image fun y ↦ g y.1 y.2
  have hF_sub : (F : Set M) ⊆ S := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact hgS y.1 y.2
  have hF_rb : ∀ G : Finset M, (G : Set M) ⊆ S → Order.RatherBelow (G.sup id) a := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; simp
    | insert x s _ ih =>
      intro hG
      rw [Finset.sup_insert, id_eq]
      exact (hG (Finset.mem_insert_self x s)).sup_left
        (ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert x s)) hG))
  let u : M := F.sup id
  have hu_rb : Order.RatherBelow u a := hF_rb F hF_sub
  have hu_top : f u = ⊤ := top_unique <| htop_t.trans <| Finset.sup_le fun y hy ↦ by
    have hmem : g y hy ∈ F := Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach t ⟨y, hy⟩, rfl⟩
    exact (hgf y hy).symm.trans_le (OrderHomClass.mono f (Finset.le_sup (f := id) hmem))
  have huc_bot : f uᶜ = ⊥ := le_bot_iff.mp <| by
    have hle := map_compl_le f u
    rwa [hu_top, compl_top] at hle
  have hu_compl_bot : uᶜ = ⊥ := hd.eq_bot huc_bot
  rw [Order.ratherBelow_iff, hu_compl_bot, bot_sup_eq] at hu_rb
  exact hu_rb

/-- A dense frame homomorphism from a regular frame `M` into a compact frame `L` reflects order. -/
theorem le_iff_of_isDense_of_isCompact_of_isRegular {f : FrameHom M L} (hd : IsDense f)
    (hL : IsCompactElement (⊤ : L)) [Order.IsRegularFrame M] {a b : M} :
    f a ≤ f b ↔ a ≤ b := by
  refine ⟨fun hfab ↦ ?_, fun hab ↦ OrderHomClass.mono f hab⟩
  have hcod : IsCodense f := isCodense_of_isDense_of_isCompact_of_isRegular hd hL
  rw [Order.IsRegularFrame.eq_sSup_ratherBelow a]
  refine sSup_le fun x hx ↦ ?_
  have htop_M : xᶜ ⊔ a = ⊤ := Order.ratherBelow_iff.mp hx
  have htop_L : f (xᶜ ⊔ b) = ⊤ := top_unique <| by
    calc
      (⊤ : L) = f (xᶜ ⊔ a) := by rw [htop_M, map_top]
      _ = f xᶜ ⊔ f a := map_sup f xᶜ a
      _ ≤ f xᶜ ⊔ f b := sup_le_sup_left hfab (f xᶜ)
      _ = f (xᶜ ⊔ b) := (map_sup f xᶜ b).symm
  exact (Order.ratherBelow_iff.mpr (hcod.eq_top htop_L)).le

/-- A dense frame homomorphism from a regular frame `M` into a compact frame `L` is injective. -/
theorem injective_of_isDense_of_isCompact_of_isRegular {f : FrameHom M L} (hd : IsDense f)
    (hL : IsCompactElement (⊤ : L)) [Order.IsRegularFrame M] : Function.Injective f :=
  fun _ _ h ↦ le_antisymm
    ((le_iff_of_isDense_of_isCompact_of_isRegular hd hL).mp h.le)
    ((le_iff_of_isDense_of_isCompact_of_isRegular hd hL).mp h.ge)

/-- Epimorphic cancellation for dense continuous maps into regular locales: if `h : FrameHom M L`
is dense, `N` is regular, and `h.comp f = h.comp g`, then `f = g`. -/
theorem eq_of_comp_eq_of_isDense_of_isRegular {h : FrameHom M L} {f g : FrameHom N M}
    (hd : IsDense h) [Order.IsRegularFrame N] (hcomp : h.comp f = h.comp g) : f = g := by
  have hle : ∀ (f' g' : FrameHom N M), h.comp f' = h.comp g' → ∀ c : N, f' c ≤ g' c := by
    intro f' g' hfg c
    conv_lhs => rw [Order.IsRegularFrame.eq_sSup_ratherBelow c, map_sSup]
    refine sSup_le ?_
    rintro _ ⟨b, hb, rfl⟩
    have hg_top : g' bᶜ ⊔ g' c = ⊤ := by
      rw [← map_sup g' bᶜ c, Order.ratherBelow_iff.mp hb, map_top g']
    have hf_split : f' b = (f' b ⊓ g' bᶜ) ⊔ (f' b ⊓ g' c) := by
      calc
        f' b = f' b ⊓ (g' bᶜ ⊔ g' c) := by rw [hg_top, inf_top_eq]
        _ = (f' b ⊓ g' bᶜ) ⊔ (f' b ⊓ g' c) := inf_sup_left _ _ _
    have h_bot : h (f' b ⊓ g' bᶜ) = ⊥ := by
      have heq_b : h (g' bᶜ) = h (f' bᶜ) := (DFunLike.congr_fun hfg bᶜ).symm
      calc
        h (f' b ⊓ g' bᶜ) = h (f' b) ⊓ h (g' bᶜ) := map_inf h _ _
        _ = h (f' b) ⊓ h (f' bᶜ) := by rw [heq_b]
        _ = h (f' (b ⊓ bᶜ)) := by rw [← map_inf h (f' b) (f' bᶜ), ← map_inf f' b bᶜ]
        _ = ⊥ := by rw [inf_compl_eq_bot, map_bot, map_bot]
    rw [hf_split, hd.eq_bot h_bot, bot_sup_eq]
    exact inf_le_right
  ext c
  exact le_antisymm (hle f g hcomp c) (hle g f hcomp.symm c)

end Frame

end FrameHom

/-! ### Basis characterizations, scales, and complete regularity -/

namespace Order

section BasisCharacterizations

variable {L : Type*} [Order.Frame L]

/-- A frame `L` with a suplattice base `B` is regular if and only if every basic element `a ∈ B`
equals `sSup {b ∈ B | RatherBelow b a}`. -/
theorem isRegularFrame_iff_basis {B : Set L} (hB : FormalTopology.IsSuplatticeBase B) :
    IsRegularFrame L ↔ ∀ a ∈ B, a = sSup {b ∈ B | RatherBelow b a} := by
  rw [FormalTopology.isSuplatticeBase_def] at hB
  rw [isRegularFrame_iff]
  refine ⟨fun hreg a _ ↦ ?_, fun hbas x ↦ ?_⟩
  · refine le_antisymm ?_ (sSup_le fun _ hb ↦ hb.2.le)
    nth_rw 1 [hreg a]
    refine sSup_le fun x hx ↦ ?_
    rw [← hB x]
    exact sSup_le fun b ⟨hbB, hbx⟩ ↦ le_sSup ⟨hbB, hx.mono hbx le_rfl⟩
  · refine le_antisymm ?_ (sSup_le fun _ hx ↦ hx.le)
    nth_rw 1 [← hB x]
    refine sSup_le fun a ⟨haB, hax⟩ ↦ ?_
    rw [hbas a haB]
    exact sSup_le fun b ⟨_, hba⟩ ↦ le_sSup (hba.mono le_rfl hax)

/-- A frame `L` with a suplattice base `B` has compact top `⊤` if and only if every covering of
`⊤` by elements of `B` admits a finite subcover. -/
theorem isCompactElement_top_iff_basis {B : Set L} (hB : FormalTopology.IsSuplatticeBase B) :
    IsCompactElement (⊤ : L) ↔
      ∀ U : Set B, (⨆ b ∈ U, (b : L)) = ⊤ →
        ∃ F : Finset B, (F : Set B) ⊆ U ∧ (⨆ b ∈ F, (b : L)) = ⊤ := by
  rw [FormalTopology.isSuplatticeBase_def] at hB
  rw [_root_.isCompactElement_iff_exists_le_sSup_of_le_sSup]
  refine ⟨fun h U hU ↦ ?_, fun h S hS ↦ ?_⟩
  · have htop : (⊤ : L) ≤ sSup ((↑) '' U) := by rw [sSup_image]; exact hU.ge
    obtain ⟨t, htU, ht_top⟩ := h _ htop
    classical
    have hex : ∀ y ∈ t, ∃ b ∈ U, (b : L) = y := fun y hy ↦ htU hy
    choose g hgU hgb using hex
    let F : Finset B := t.attach.image fun y ↦ g y.1 y.2
    refine ⟨F, fun b hb ↦ ?_, top_unique (ht_top.trans (Finset.sup_le fun y hy ↦ ?_))⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hb
      obtain ⟨y, _, rfl⟩ := hb
      exact hgU y.1 y.2
    · have hmem : g y hy ∈ F := Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach t ⟨y, hy⟩, rfl⟩
      exact (hgb y hy).symm.trans_le (le_iSup₂ (f := fun (b : B) (_ : b ∈ F) ↦ (b : L)) _ hmem)
  · let U : Set B := {b : B | ∃ s ∈ S, (b : L) ≤ s}
    have hU : (⨆ b ∈ U, (b : L)) = ⊤ := by
      refine top_unique (hS.trans (sSup_le fun s hs ↦ ?_))
      rw [← hB s]
      exact sSup_le fun b ⟨hbB, hbs⟩ ↦
        le_iSup₂ (f := fun (c : B) (_ : c ∈ U) ↦ (c : L)) ⟨b, hbB⟩ ⟨s, hs, hbs⟩
    obtain ⟨F, hFU, hFtop⟩ := h U hU
    classical
    have hex : ∀ b ∈ F, ∃ s ∈ S, (b : L) ≤ s := fun b hb ↦ hFU hb
    choose g hgS hgb using hex
    let t : Finset L := F.attach.image fun b ↦ g b.1 b.2
    refine ⟨t, fun y hy ↦ ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨b, _, rfl⟩ := hy
      exact hgS b.1 b.2
    · rw [← hFtop]
      refine iSup₂_le fun b hb ↦ ?_
      have hmem : g b hb ∈ t := Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach F ⟨b, hb⟩, rfl⟩
      exact (hgb b hb).trans (Finset.le_sup (f := id) hmem)

end BasisCharacterizations

section Scales

variable {L : Type*} [Order.Frame L]

/-- A rational *scale* from `y` to `x` inside a subset `S : Set L` of a frame `L`: a map
`toFun : Set.Icc (0 : ℚ) 1 → L` taking values in `S`, mapping `0 ↦ y` and `1 ↦ x`, and satisfying
`RatherBelow (toFun p) (toFun q)` whenever `p < q`. -/
structure FrameScale (S : Set L) (y x : L) where
  /-- The underlying map from the rational unit interval `Set.Icc (0 : ℚ) 1` into `L`. -/
  toFun : Set.Icc (0 : ℚ) 1 → L
  /-- Every value of the scale lies in `S`. -/
  mem_set' : ∀ p : Set.Icc (0 : ℚ) 1, toFun p ∈ S
  /-- The value at `0` is `y`. -/
  map_zero' : toFun ⟨0, le_rfl, zero_le_one⟩ = y
  /-- The value at `1` is `x`. -/
  map_one' : toFun ⟨1, zero_le_one, le_rfl⟩ = x
  /-- Strictly increasing rational indices yield rather-below elements. -/
  ratherBelow' : ∀ {p q : Set.Icc (0 : ℚ) 1}, p < q → RatherBelow (toFun p) (toFun q)

namespace FrameScale

variable {S T : Set L} {y x : L}

/-- Coercion of a `FrameScale S y x` to a function `Set.Icc (0 : ℚ) 1 → L`. -/
instance instFunLike : FunLike (FrameScale S y x) (Set.Icc (0 : ℚ) 1) L where
  coe s := s.toFun
  coe_injective s t h := by cases s; cases t; congr

@[simp]
lemma toFun_eq_coe (s : FrameScale S y x) : s.toFun = s := rfl

@[simp, norm_cast]
lemma coe_mk (f : Set.Icc (0 : ℚ) 1 → L) (hm h0 h1 hrb) :
    ((mk f hm h0 h1 hrb : FrameScale S y x) : Set.Icc (0 : ℚ) 1 → L) = f :=
  rfl

/-- Two scales from `y` to `x` are equal iff they agree at every rational `p ∈ [0, 1]`. -/
@[ext]
theorem ext {s t : FrameScale S y x} (h : ∀ p : Set.Icc (0 : ℚ) 1, s p = t p) : s = t :=
  DFunLike.ext s t h

/-- Coercion of `FrameScale S y x` to functions is injective. -/
theorem coe_injective :
    Function.Injective (fun s : FrameScale S y x ↦ (s : Set.Icc (0 : ℚ) 1 → L)) :=
  DFunLike.coe_injective

/-- Every value of a scale `s : FrameScale S y x` lies in `S`. -/
theorem mem_set (s : FrameScale S y x) (p : Set.Icc (0 : ℚ) 1) : s p ∈ S := s.mem_set' p

@[simp]
theorem map_zero (s : FrameScale S y x) : s ⟨0, le_rfl, zero_le_one⟩ = y := s.map_zero'

@[simp]
theorem map_one (s : FrameScale S y x) : s ⟨1, zero_le_one, le_rfl⟩ = x := s.map_one'

/-- Strictly increasing indices in `Set.Icc (0 : ℚ) 1` produce rather-below values along `s`. -/
theorem ratherBelow (s : FrameScale S y x) {p q : Set.Icc (0 : ℚ) 1} (hpq : p < q) :
    RatherBelow (s p) (s q) :=
  s.ratherBelow' hpq

/-- A scale is monotone on `Set.Icc (0 : ℚ) 1`. -/
theorem monotone (s : FrameScale S y x) : Monotone s := fun _ _ hpq ↦
  LE.le.lt_or_eq hpq |>.elim (fun h ↦ (s.ratherBelow h).le) (fun h ↦ h ▸ le_rfl)

/-- The left endpoint `y` of a scale is rather below the right endpoint `x`. -/
theorem ratherBelow_endpoints (s : FrameScale S y x) : RatherBelow y x := by
  have h01 : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℚ) 1) < ⟨1, zero_le_one, le_rfl⟩ :=
    Subtype.mk_lt_mk.mpr zero_lt_one
  simpa using s.ratherBelow h01

/-- Transport a scale in `S` along a subset inclusion `S ⊆ T`. -/
def mapSet (hST : S ⊆ T) (s : FrameScale S y x) : FrameScale T y x where
  toFun := s
  mem_set' p := hST (s.mem_set p)
  map_zero' := s.map_zero
  map_one' := s.map_one
  ratherBelow' h := s.ratherBelow h

/-- Replace the right endpoint `s 1 = x` of a scale by `u ∈ S` whenever `x ≤ u`. -/
noncomputable def replaceEnd (s : FrameScale S y x) {u : L} (hxu : x ≤ u) (hu : u ∈ S) :
    FrameScale S y u where
  toFun p := by classical exact if p = ⟨1, zero_le_one, le_rfl⟩ then u else s p
  mem_set' p := by classical split_ifs; exacts [hu, s.mem_set p]
  map_zero' := by
    classical
    have h01 : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℚ) 1) ≠ ⟨1, zero_le_one, le_rfl⟩ :=
      fun h ↦ zero_ne_one (congrArg Subtype.val h)
    simp [h01]
  map_one' := by classical simp
  ratherBelow' {p q} hpq := by
    classical
    have hp1 : p ≠ ⟨1, zero_le_one, le_rfl⟩ := fun h ↦
      hpq.not_ge (h ▸ Subtype.mk_le_mk.mpr q.2.2)
    simp only [hp1, ↓reduceIte]
    split_ifs with hq1
    · exact (s.ratherBelow (hq1 ▸ hpq)).mono le_rfl (s.map_one.symm ▸ hxu)
    · exact s.ratherBelow hpq

/-- Replace the left endpoint `s 0 = y` of a scale by `v ∈ S` whenever `v ≤ y`. -/
noncomputable def replaceStart (s : FrameScale S y x) {v : L} (hvy : v ≤ y) (hv : v ∈ S) :
    FrameScale S v x where
  toFun p := by classical exact if p = ⟨0, le_rfl, zero_le_one⟩ then v else s p
  mem_set' p := by classical split_ifs; exacts [hv, s.mem_set p]
  map_zero' := by classical simp
  map_one' := by
    classical
    have h10 : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℚ) 1) ≠ ⟨0, le_rfl, zero_le_one⟩ :=
      fun h ↦ one_ne_zero (congrArg Subtype.val h)
    simp [h10]
  ratherBelow' {p q} hpq := by
    classical
    have hq0 : q ≠ ⟨0, le_rfl, zero_le_one⟩ := fun h ↦
      hpq.not_ge (h ▸ Subtype.mk_le_mk.mpr p.2.1)
    simp only [hq0, ↓reduceIte]
    split_ifs with hp0
    · exact (s.ratherBelow (hp0 ▸ hpq)).mono (s.map_zero.symm ▸ hvy) le_rfl
    · exact s.ratherBelow hpq

/-- `1 / 2` lies in the rational unit interval `Set.Icc (0 : ℚ) 1`. -/
theorem half_mem_Icc : (1 / 2 : ℚ) ∈ Set.Icc (0 : ℚ) 1 := by
  constructor <;> norm_num

/-- Restrict a scale `s` to `[0, 1/2]` (rescaled to `[0, 1]`), giving a scale from `y` to
`s (1/2)`. -/
def leftHalf (s : FrameScale S y x) : FrameScale S y (s ⟨1 / 2, half_mem_Icc⟩) where
  toFun p := s ⟨p.1 / 2, div_nonneg p.2.1 (by norm_num), by linarith [p.2.2]⟩
  mem_set' p := s.mem_set _
  map_zero' := by simp
  map_one' := by simp
  ratherBelow' hpq :=
    s.ratherBelow (Subtype.mk_lt_mk.mpr (by linarith [Subtype.mk_lt_mk.mp hpq]))

/-- Restrict a scale `s` to `[1/2, 1]` (rescaled to `[0, 1]`), giving a scale from `s (1/2)` to
`x`. -/
def rightHalf (s : FrameScale S y x) : FrameScale S (s ⟨1 / 2, half_mem_Icc⟩) x where
  toFun p := s ⟨(1 + p.1) / 2, by linarith [p.2.1], by linarith [p.2.2]⟩
  mem_set' p := s.mem_set _
  map_zero' := by simp
  map_one' := by simp
  ratherBelow' hpq :=
    s.ratherBelow (Subtype.mk_lt_mk.mpr (by linarith [Subtype.mk_lt_mk.mp hpq]))

end FrameScale

/-- An element `y` is *really inside* (or *completely below*) `x` relative to `S : Set L`, written
`ReallyInside S y x`, if there exists a rational scale `FrameScale S y x` from `y` to `x` taking
values in `S`. -/
def ReallyInside (S : Set L) (y x : L) : Prop := Nonempty (FrameScale S y x)

/-- Unfolding equation for `Order.ReallyInside`. -/
theorem reallyInside_def (S : Set L) (y x : L) :
    ReallyInside S y x = Nonempty (FrameScale S y x) :=
  rfl

/-- Logical equivalence unfolding `Order.ReallyInside`. -/
@[simp, grind =]
theorem reallyInside_iff {S : Set L} {y x : L} :
    ReallyInside S y x ↔ Nonempty (FrameScale S y x) :=
  Iff.rfl

/-- If `ReallyInside S y x`, then `RatherBelow y x`. -/
theorem ReallyInside.ratherBelow {S : Set L} {y x : L} (h : ReallyInside S y x) :
    RatherBelow y x :=
  let ⟨s⟩ := h
  s.ratherBelow_endpoints

/-- If `ReallyInside S y x`, then `y ≤ x`. -/
theorem ReallyInside.le {S : Set L} {y x : L} (h : ReallyInside S y x) : y ≤ x :=
  h.ratherBelow.le

/-- Monotonicity of `ReallyInside` in the ambient carrier set `S`. -/
theorem ReallyInside.mono_set {S T : Set L} {y x : L} (hST : S ⊆ T)
    (h : ReallyInside S y x) : ReallyInside T y x :=
  let ⟨s⟩ := h
  ⟨s.mapSet hST⟩

/-- Replacing `s 1` with `u ∈ S` when `b ≤ u` preserves `ReallyInside S y ·`. -/
theorem ReallyInside.mono_right {S : Set L} {y b u : L} (h : ReallyInside S y b) (hbu : b ≤ u)
    (hu : u ∈ S) : ReallyInside S y u :=
  let ⟨s⟩ := h
  ⟨s.replaceEnd hbu hu⟩

/-- Replacing `s 0` with `v ∈ S` when `v ≤ y` preserves `ReallyInside S · x`. -/
theorem ReallyInside.mono_left {S : Set L} {v y x : L} (hv : v ∈ S) (hvy : v ≤ y)
    (h : ReallyInside S y x) : ReallyInside S v x :=
  let ⟨s⟩ := h
  ⟨s.replaceStart hvy hv⟩

/-- `ReallyInside S` interpolates inside `S`: any scale from `y` to `x` yields an intermediate
element `z = s (1/2) ∈ S` with `ReallyInside S y z` and `ReallyInside S z x`. -/
theorem ReallyInside.interpolates {S : Set L} {y x : L} (h : ReallyInside S y x) :
    ∃ z ∈ S, ReallyInside S y z ∧ ReallyInside S z x := by
  obtain ⟨s⟩ := h
  exact ⟨s ⟨1 / 2, FrameScale.half_mem_Icc⟩, s.mem_set _, ⟨s.leftHalf⟩, ⟨s.rightHalf⟩⟩

/-- Constructive complete regularity on a basis `B : Set L`: there exists a family `ri : B → Set B`
such that every `a : B` is the supremum of `ri a` and every `b ∈ ri a` is really inside `a` in
`L`. -/
def IsCompletelyRegularOnBasis (B : Set L) : Prop :=
  ∃ ri : B → Set B, (∀ a : B, (a : L) = sSup ((↑) '' ri a)) ∧
    ∀ a : B, ∀ b ∈ ri a, ReallyInside Set.univ (b : L) a

/-- Unfolding equation for `Order.IsCompletelyRegularOnBasis`. -/
theorem isCompletelyRegularOnBasis_def (B : Set L) :
    IsCompletelyRegularOnBasis B =
      (∃ ri : B → Set B, (∀ a : B, (a : L) = sSup ((↑) '' ri a)) ∧
        ∀ a : B, ∀ b ∈ ri a, ReallyInside Set.univ (b : L) a) :=
  rfl

/-- Logical equivalence unfolding `Order.IsCompletelyRegularOnBasis`. -/
@[simp, grind =]
theorem isCompletelyRegularOnBasis_iff {B : Set L} :
    IsCompletelyRegularOnBasis B ↔
      ∃ ri : B → Set B, (∀ a : B, (a : L) = sSup ((↑) '' ri a)) ∧
        ∀ a : B, ∀ b ∈ ri a, ReallyInside Set.univ (b : L) a :=
  Iff.rfl

/-- For a suplattice base `B`, constructive complete regularity `IsCompletelyRegularOnBasis B` is
equivalent to `∀ a : L, a = sSup {b : L | ReallyInside Set.univ b a}`. -/
theorem isCompletelyRegularOnBasis_iff_eq_sSup_reallyInside {B : Set L}
    (hB : FormalTopology.IsSuplatticeBase B) :
    IsCompletelyRegularOnBasis B ↔ ∀ a : L, a = sSup {b : L | ReallyInside Set.univ b a} := by
  rw [FormalTopology.isSuplatticeBase_def] at hB
  refine ⟨fun ⟨ri, hri_sup, hri_scale⟩ a ↦ ?_, fun h ↦ ?_⟩
  · refine le_antisymm ?_ (sSup_le fun _ (hb : ReallyInside Set.univ _ a) ↦ hb.le)
    nth_rw 1 [← hB a]
    refine sSup_le fun b ⟨hbB, hba⟩ ↦ ?_
    have hbi : b = sSup ((↑) '' ri ⟨b, hbB⟩) := hri_sup ⟨b, hbB⟩
    rw [hbi]
    refine sSup_le ?_
    rintro _ ⟨c, hc, rfl⟩
    exact le_sSup ((hri_scale ⟨b, hbB⟩ c hc).mono_right hba (Set.mem_univ a))
  · refine ⟨fun a ↦ {b : B | ReallyInside Set.univ (b : L) a}, fun a ↦ ?_, fun _ _ hb ↦ hb⟩
    refine le_antisymm ?_ (sSup_le ?_)
    · nth_rw 1 [h (a : L)]
      refine sSup_le fun y hy ↦ ?_
      rw [← hB y]
      exact sSup_le fun b ⟨hbB, hby⟩ ↦
        le_sSup ⟨⟨b, hbB⟩, hy.mono_left (Set.mem_univ b) hby, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact ReallyInside.le hb

/-- A subset `B : Set L` is a *completely regular basis* if every `a ∈ B` equals the supremum of
those `b ∈ B` for which a scale of basic elements in `B` exists from `b` to `a`. -/
def IsCompletelyRegularBasis (B : Set L) : Prop :=
  ∀ a ∈ B, a = sSup {b ∈ B | ReallyInside B b a}

/-- Unfolding equation for `Order.IsCompletelyRegularBasis`. -/
theorem isCompletelyRegularBasis_def (B : Set L) :
    IsCompletelyRegularBasis B = (∀ a ∈ B, a = sSup {b ∈ B | ReallyInside B b a}) :=
  rfl

/-- Logical equivalence unfolding `Order.IsCompletelyRegularBasis`. -/
@[simp, grind =]
theorem isCompletelyRegularBasis_iff {B : Set L} :
    IsCompletelyRegularBasis B ↔ ∀ a ∈ B, a = sSup {b ∈ B | ReallyInside B b a} :=
  Iff.rfl

/-- Every completely regular basis satisfies `IsCompletelyRegularOnBasis`. -/
theorem IsCompletelyRegularBasis.isCompletelyRegularOnBasis {B : Set L}
    (hcr : IsCompletelyRegularBasis B) : IsCompletelyRegularOnBasis B := by
  refine ⟨fun a ↦ {b : B | ReallyInside B (b : L) a}, fun a ↦ ?_, fun _ _ hb ↦
    ReallyInside.mono_set (Set.subset_univ B) hb⟩
  have himg : ((↑) : B → L) '' {b : B | ReallyInside B (b : L) a} =
      {x ∈ B | ReallyInside B x a} := by
    ext x
    exact ⟨by rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩, fun ⟨hxB, hxa⟩ ↦ ⟨⟨x, hxB⟩, hxa, rfl⟩⟩
  rw [himg]
  exact hcr a a.2

/-- Any extension `B' ⊇ B` of a completely regular suplattice base `B` is again a completely
regular basis. -/
theorem IsCompletelyRegularBasis.mono {B B' : Set L} (hB : FormalTopology.IsSuplatticeBase B)
    (hBB' : B ⊆ B') (hcr : IsCompletelyRegularBasis B) : IsCompletelyRegularBasis B' := by
  rw [FormalTopology.isSuplatticeBase_def] at hB
  intro u huB'
  refine le_antisymm ?_ (sSup_le fun _ hv ↦ hv.2.le)
  nth_rw 1 [← hB u]
  refine sSup_le fun b ⟨hbB, hbu⟩ ↦ ?_
  rw [hcr b hbB]
  exact sSup_le fun c ⟨hcB, hcb⟩ ↦
    le_sSup ⟨hBB' hcB, (hcb.mono_set hBB').mono_right hbu huB'⟩

/-- Every locale with a completely regular suplattice base `B` (`IsCompletelyRegularOnBasis B`)
admits an extended suplattice base `B' ⊇ B` that is a completely regular basis
(`IsCompletelyRegularBasis B'`). -/
theorem exists_isCompletelyRegularBasis_of_isCompletelyRegularOnBasis {B : Set L}
    (hB : FormalTopology.IsSuplatticeBase B) (hcr : IsCompletelyRegularOnBasis B) :
    ∃ B' : Set L, B ⊆ B' ∧ FormalTopology.IsSuplatticeBase B' ∧ IsCompletelyRegularBasis B' := by
  obtain ⟨ri, hri_sup, hri_scale⟩ := hcr
  classical
  let s : ∀ (a : B) (b : B), b ∈ ri a → FrameScale Set.univ (b : L) a :=
    fun a b hb ↦ Classical.choice (hri_scale a b hb)
  let V : Set L :=
    {x : L | ∃ (a : B) (b : B) (hb : b ∈ ri a) (p : Set.Icc (0 : ℚ) 1), s a b hb p = x}
  let B' : Set L := B ∪ V
  have hBB' : B ⊆ B' := Set.subset_union_left
  refine ⟨B', hBB', FormalTopology.IsSuplatticeBase.mono hB hBB', fun u huB' ↦ ?_⟩
  refine le_antisymm ?_ (sSup_le fun _ hv ↦ hv.2.le)
  rw [FormalTopology.isSuplatticeBase_def] at hB
  nth_rw 1 [← hB u]
  refine sSup_le fun b ⟨hbB, hbu⟩ ↦ ?_
  calc
    b = (⟨b, hbB⟩ : B) := rfl
    _ = sSup ((↑) '' ri ⟨b, hbB⟩) := hri_sup ⟨b, hbB⟩
    _ ≤ sSup {v ∈ B' | ReallyInside B' v u} := by
      refine sSup_le ?_
      rintro _ ⟨c, hc, rfl⟩
      have hscale_B' : FrameScale B' (c : L) b :=
        { toFun := s ⟨b, hbB⟩ c hc
          mem_set' := fun p ↦ Or.inr ⟨⟨b, hbB⟩, c, hc, p, rfl⟩
          map_zero' := (s ⟨b, hbB⟩ c hc).map_zero
          map_one' := (s ⟨b, hbB⟩ c hc).map_one
          ratherBelow' := (s ⟨b, hbB⟩ c hc).ratherBelow }
      exact le_sSup ⟨hBB' c.2, ReallyInside.mono_right ⟨hscale_B'⟩ hbu huB'⟩

end Scales

end Order

/-! ### Positive and sharpness witnesses -/

namespace FormalTopology

/-- Positive witness: `{true}` is a proper suplattice base of the nontrivial frame `Bool`. -/
theorem isSuplatticeBase_singleton_true_bool :
    ({true} : Set Bool) ≠ Set.univ ∧ IsSuplatticeBase ({true} : Set Bool) := by
  refine ⟨fun h ↦ ?_, fun p ↦ ?_⟩
  · exact Bool.false_ne_true (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ false))
  · cases p
    · have h_empty : {a : Bool | a ∈ ({true} : Set Bool) ∧ a ≤ false} = ∅ := by
        ext a; cases a <;> simp
      rw [h_empty, sSup_empty]; rfl
    · have h_sing : {a : Bool | a ∈ ({true} : Set Bool) ∧ a ≤ true} = {true} := by
        ext a; cases a <;> simp
      rw [h_sing, sSup_singleton]

/-- Positive witness: the identity map on `{true} : Set Bool` is a `BasisContinuousMap`. -/
theorem isBasisContinuousMap_id_bool :
    IsBasisContinuousMap ({true} : Set Bool) (fun a : ({true} : Set Bool) ↦ (a : Bool)) :=
  isBasisContinuousMap_of_frameHom isSuplatticeBase_singleton_true_bool.2 (FrameHom.id Bool)

/-- Negative witness: the constant `false` map on `{true} : Set Bool` fails
`IsBasisContinuousMap`. -/
theorem not_isBasisContinuousMap_const_false_bool :
    ¬ IsBasisContinuousMap ({true} : Set Bool) (fun _ : ({true} : Set Bool) ↦ false) := by
  intro h
  have htop : (⨆ _ : ({true} : Set Bool), false) = true := h.iSup_eq_top
  simp at htop

end FormalTopology

namespace Order

/-- Positive `[Nontrivial]` witness: `Set.univ : Set Bool` satisfies
`Order.IsCompletelyRegularBasis`. -/
theorem isCompletelyRegularBasis_bool : IsCompletelyRegularBasis (Set.univ : Set Bool) := by
  intro a _
  refine le_antisymm (le_sSup ⟨Set.mem_univ a, ?_⟩) (sSup_le fun _ hb ↦ hb.2.le)
  exact ⟨⟨fun _ ↦ a, fun _ ↦ Set.mem_univ a, rfl, rfl, fun _ ↦ by
    rw [ratherBelow_iff, compl_sup_eq_top]⟩⟩

/-- Positive `[Nontrivial]` witness: `Set.univ : Set Bool` satisfies
`Order.IsCompletelyRegularOnBasis`. -/
theorem isCompletelyRegularOnBasis_bool : IsCompletelyRegularOnBasis (Set.univ : Set Bool) :=
  isCompletelyRegularBasis_bool.isCompletelyRegularOnBasis

/-- Non-tautology witness on the nontrivial three-element frame `Fin 3`: `1` is not really inside
`1` relative to any subset `S : Set (Fin 3)`. -/
theorem not_reallyInside_one_fin_three (S : Set (Fin 3)) : ¬ ReallyInside S (1 : Fin 3) 1 :=
  fun h ↦ not_ratherBelow_one_one_fin_three h.ratherBelow

/-- Negative `[Nontrivial]` witness: no suplattice base `B` of `Fin 3` satisfies
`Order.IsCompletelyRegularOnBasis B`. -/
theorem not_isCompletelyRegularOnBasis_of_isSuplatticeBase_fin_three {B : Set (Fin 3)}
    (hB : FormalTopology.IsSuplatticeBase B) : ¬ IsCompletelyRegularOnBasis B := by
  intro hcr
  rw [FormalTopology.isSuplatticeBase_def] at hB
  have h1_mem : (1 : Fin 3) ∈ B := by
    by_contra hnot
    have hle : sSup {a ∈ B | a ≤ (1 : Fin 3)} ≤ (0 : Fin 3) := sSup_le fun a ⟨haB, ha1⟩ ↦ by
      fin_cases a
      · exact le_rfl
      · exact False.elim (hnot haB)
      · exact absurd ha1 (by decide)
    rw [hB 1] at hle
    exact absurd hle (by decide)
  obtain ⟨ri, hri_sup, hri_scale⟩ := hcr
  have hle0 : sSup ((↑) '' ri ⟨1, h1_mem⟩) ≤ (0 : Fin 3) := by
    refine sSup_le ?_
    rintro _ ⟨b, hb, rfl⟩
    have hmem : (b : Fin 3) ∈ {x : Fin 3 | RatherBelow x 1} :=
      (hri_scale ⟨1, h1_mem⟩ b hb).ratherBelow
    rw [setOf_ratherBelow_one_fin_three, Set.mem_singleton_iff] at hmem
    exact hmem.le
  rw [← hri_sup ⟨1, h1_mem⟩] at hle0
  change (1 : Fin 3) ≤ 0 at hle0
  exact absurd hle0 (by decide)

/-- Negative `[Nontrivial]` witness: no suplattice base `B` of `Fin 3` satisfies
`Order.IsCompletelyRegularBasis B`. -/
theorem not_isCompletelyRegularBasis_of_isSuplatticeBase_fin_three {B : Set (Fin 3)}
    (hB : FormalTopology.IsSuplatticeBase B) : ¬ IsCompletelyRegularBasis B :=
  fun hcr ↦ not_isCompletelyRegularOnBasis_of_isSuplatticeBase_fin_three hB
    hcr.isCompletelyRegularOnBasis

/-- Positive witness on `TopologicalSpace.Opens ℝ`: open intervals form a proper completely regular
suplattice base of `TopologicalSpace.Opens ℝ`. -/
theorem isSuplatticeBase_Ioo_opens_real :
    ∃ B : Set (TopologicalSpace.Opens ℝ),
      B ≠ Set.univ ∧ FormalTopology.IsSuplatticeBase B ∧ IsCompletelyRegularBasis B := by
  let B : Set (TopologicalSpace.Opens ℝ) :=
    {U : TopologicalSpace.Opens ℝ | ∃ a b : ℝ, U = ⟨Set.Ioo a b, isOpen_Ioo⟩}
  have hB_ne : B ≠ Set.univ := by
    intro h
    let U : TopologicalSpace.Opens ℝ :=
      ⟨Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (2 : ℝ) 3, isOpen_Ioo.union isOpen_Ioo⟩
    obtain ⟨a, b, hab⟩ := h ▸ Set.mem_univ U
    have hab' : (U : Set ℝ) = Set.Ioo a b := congrArg SetLike.coe hab
    have hmem12 : (1 / 2 : ℝ) ∈ Set.Ioo a b := by
      rw [← hab']; exact Or.inl ⟨by norm_num, by norm_num⟩
    have hmem52 : (5 / 2 : ℝ) ∈ Set.Ioo a b := by
      rw [← hab']; exact Or.inr ⟨by norm_num, by norm_num⟩
    have hm32 : (3 / 2 : ℝ) ∈ U := by
      change (3 / 2 : ℝ) ∈ (U : Set ℝ)
      rw [hab']
      exact ⟨hmem12.1.trans (by norm_num), (by norm_num : (3 / 2 : ℝ) < 5 / 2).trans hmem52.2⟩
    rcases hm32 with ⟨_, h1⟩ | ⟨h2, _⟩
    · norm_num at h1
    · norm_num at h2
  have hB_base : FormalTopology.IsSuplatticeBase B := by
    intro U
    refine le_antisymm (sSup_le fun _ ha ↦ ha.2) fun x hxU ↦ ?_
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (U.isOpen.mem_nhds hxU)
    exact TopologicalSpace.Opens.mem_sSup.mpr
      ⟨⟨Set.Ioo l u, isOpen_Ioo⟩, ⟨⟨l, u, rfl⟩, hsub⟩, hlu⟩
  refine ⟨B, hB_ne, hB_base, fun U hU ↦ ?_⟩
  rcases hU with ⟨a, b, rfl⟩
  refine le_antisymm (fun x hx ↦ ?_) (sSup_le fun _ hv ↦ hv.2.le)
  let δ : ℝ := min (x - a) (b - x) / 2
  have hδ : 0 < δ := by
    dsimp [δ]; positivity [sub_pos.mpr hx.1, sub_pos.mpr hx.2]
  let a' : ℝ := a + δ
  let b' : ℝ := b - δ
  have ha'x : a' < x := by
    have : δ ≤ (x - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp [a']; linarith
  have hxb' : x < b' := by
    have : δ ≤ (b - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp [b']; linarith
  let V : TopologicalSpace.Opens ℝ := ⟨Set.Ioo a' b', isOpen_Ioo⟩
  have hs_scale : FrameScale B V ⟨Set.Ioo a b, isOpen_Ioo⟩ :=
    { toFun := fun p ↦ ⟨Set.Ioo (a' - (p.1 : ℝ) * δ) (b' + (p.1 : ℝ) * δ), isOpen_Ioo⟩
      mem_set' := fun p ↦ ⟨a' - (p.1 : ℝ) * δ, b' + (p.1 : ℝ) * δ, rfl⟩
      map_zero' := by ext y; simp [V]
      map_one' := by ext y; simp [a', b']
      ratherBelow' := fun {p q} hpq ↦ by
        rw [TopologicalSpace.Opens.ratherBelow_iff]
        have hpqR : (p.1 : ℝ) < (q.1 : ℝ) := Rat.cast_lt.mpr (Subtype.mk_lt_mk.mp hpq)
        have hcl : closure (Set.Ioo (a' - (p.1 : ℝ) * δ) (b' + (p.1 : ℝ) * δ)) ⊆
            Set.Icc (a' - (p.1 : ℝ) * δ) (b' + (p.1 : ℝ) * δ) :=
          closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc
        exact hcl.trans fun y hy ↦ ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩ }
  exact TopologicalSpace.Opens.mem_sSup.mpr ⟨V, ⟨⟨a', b', rfl⟩, ⟨hs_scale⟩⟩, ⟨ha'x, hxb'⟩⟩

/-- Positive witness on `TopologicalSpace.Opens ℝ`: explicit scale in `Opens ℝ` between
`(-1, 1)` and `(-2, 2)`. -/
theorem reallyInside_Ioo_opens_real :
    ReallyInside Set.univ
      (⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)
      (⟨Set.Ioo (-2 : ℝ) 2, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) := by
  refine ⟨⟨fun p ↦ ⟨Set.Ioo (-(1 + (p.1 : ℝ))) (1 + (p.1 : ℝ)), isOpen_Ioo⟩,
    fun _ ↦ Set.mem_univ _, by ext y; simp, ?_, fun {p q} hpq ↦ ?_⟩⟩
  · refine TopologicalSpace.Opens.ext (Set.ext fun y ↦ ?_)
    simp only [Rat.cast_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · rw [TopologicalSpace.Opens.ratherBelow_iff]
    have hpqR : (p.1 : ℝ) < (q.1 : ℝ) := Rat.cast_lt.mpr (Subtype.mk_lt_mk.mp hpq)
    have hcl : closure (Set.Ioo (-(1 + (p.1 : ℝ))) (1 + (p.1 : ℝ))) ⊆
        Set.Icc (-(1 + (p.1 : ℝ))) (1 + (p.1 : ℝ)) :=
      closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc
    exact hcl.trans fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Positive witness: `TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)` is a compact regular frame. -/
theorem isRegularFrame_and_isCompactElement_top_opens_Icc_real :
    IsRegularFrame (TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)) ∧
      IsCompactElement (⊤ : TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)) := by
  have hcs : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact ⟨TopologicalSpace.Opens.isRegularFrame_iff_regularSpace.mpr inferInstance,
    (TopologicalSpace.Opens.isCompactElement_iff _).mpr hcs.isCompact_univ⟩

end Order

namespace FrameHom

private def fin3FrameHom {L : Type*} [Order.Frame L] (fn : Fin 3 → L) (hmono : Monotone fn)
    (hbot : fn 0 = ⊥) (htop : fn 2 = ⊤) : FrameHom (Fin 3) L where
  toFun := fn
  map_inf' := hmono.map_inf
  map_top' := htop
  map_sSup' S := by
    refine le_antisymm ?_ (sSup_le ?_)
    · by_cases h2 : (2 : Fin 3) ∈ S
      · rw [le_antisymm le_top (le_sSup h2)]
        exact le_sSup ⟨2, h2, rfl⟩
      · by_cases h1 : (1 : Fin 3) ∈ S
        · have hs : sSup S = 1 := le_antisymm
            (sSup_le fun x hx ↦ by
              fin_cases x; exacts [by decide, by decide, False.elim (h2 hx)])
            (le_sSup h1)
          rw [hs]
          exact le_sSup ⟨1, h1, rfl⟩
        · have hs : sSup S = 0 := le_bot_iff.mp <| sSup_le fun x hx ↦ by
            fin_cases x; exacts [le_rfl, False.elim (h1 hx), False.elim (h2 hx)]
          rw [hs, hbot]
          exact bot_le
    · rintro _ ⟨x, hx, rfl⟩
      exact hmono (le_sSup hx)

/-- Sharpness of surjectivity in Lemma `denseoneone` (i): there is a dense frame homomorphism
`Fin 3 → Bool × Fin 3` that fails to preserve pseudocomplements. -/
theorem exists_isDense_not_map_compl_fin_three :
    ∃ (f : FrameHom (Fin 3) (Bool × Fin 3)) (a : Fin 3), IsDense f ∧ f aᶜ ≠ (f a)ᶜ := by
  let fn : Fin 3 → Bool × Fin 3 := fun
    | 0 => (false, 0)
    | 1 => (false, 2)
    | 2 => (true, 2)
  have hmono : Monotone fn := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  let f : FrameHom (Fin 3) (Bool × Fin 3) := fin3FrameHom fn hmono rfl rfl
  refine ⟨f, 1, fun a ha ↦ ?_, ?_⟩
  · change fn a = (false, (0 : Fin 3)) at ha
    fin_cases a
    · rfl
    · exact absurd (congrArg Prod.snd ha) (by decide)
    · exact absurd (congrArg Prod.fst ha) (by decide)
  · have h1c : (1 : Fin 3)ᶜ = 0 := (min_eq_bot.mp inf_compl_eq_bot).resolve_left (by decide)
    have hfc : (false, (2 : Fin 3))ᶜ = (true, (0 : Fin 3)) :=
      Prod.ext rfl ((min_eq_bot.mp inf_compl_eq_bot).resolve_left (by decide))
    change f (1 : Fin 3)ᶜ ≠ (f 1)ᶜ
    rw [h1c]
    change (false, (0 : Fin 3)) ≠ (false, (2 : Fin 3))ᶜ
    rw [hfc]
    exact fun h ↦ absurd (congrArg Prod.fst h) (by decide)

/-- Sharpness of regularity in Lemma `denseoneone` (ii): there is a dense, surjective frame
homomorphism `Fin 3 → Bool` (hence a dense embedding with compact codomain locale) that is
neither codense nor injective. -/
theorem exists_isDenseEmbedding_not_injective_fin_three :
    ∃ f : FrameHom (Fin 3) Bool,
      IsDenseEmbedding f ∧ ¬ IsCodense f ∧ ¬ Function.Injective f := by
  let fn : Fin 3 → Bool := fun
    | 0 => false
    | 1 => true
    | 2 => true
  have hmono : Monotone fn := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  let f : FrameHom (Fin 3) Bool := fin3FrameHom fn hmono rfl rfl
  refine ⟨f, ⟨fun a ha ↦ ?_, fun b ↦ ?_⟩, fun hcod ↦ ?_, fun hinj ↦ ?_⟩
  · change fn a = false at ha
    fin_cases a
    · rfl
    · exact absurd ha (by decide)
    · exact absurd ha (by decide)
  · cases b; exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
  · exact absurd (hcod 1 rfl) (by decide)
  · exact absurd (@hinj 1 2 rfl) (by decide)

/-- Sharpness of regularity in Lemma `denseoneone` (iii): when the domain of `f, g` is the
non-regular frame `Fin 3`, there exist dense `h` and `f ≠ g` with `h.comp f = h.comp g`. -/
theorem exists_comp_eq_ne_of_isDense_fin_three :
    ∃ (h : FrameHom (Fin 3) Bool) (f g : FrameHom (Fin 3) (Fin 3)),
      IsDense h ∧ h.comp f = h.comp g ∧ f ≠ g := by
  obtain ⟨h, ⟨hd, _⟩, _, _⟩ := exists_isDenseEmbedding_not_injective_fin_three
  let gn : Fin 3 → Fin 3 := fun
    | 0 => 0
    | 1 => 2
    | 2 => 2
  have hmono : Monotone gn := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  let g : FrameHom (Fin 3) (Fin 3) := fin3FrameHom gn hmono rfl rfl
  refine ⟨h, FrameHom.id (Fin 3), g, hd, ?_, fun heq ↦ ?_⟩
  · ext a
    have h12 : h 1 = h 2 := by
      rcases Bool.dichotomy (h 1) with h0 | h1t
      · exact absurd (hd 1 h0) (by decide)
      · exact h1t.trans (map_top h).symm
    fin_cases a; exacts [rfl, h12, rfl]
  · have h12 : (1 : Fin 3) = 2 := by simpa [g, fin3FrameHom, gn] using DFunLike.congr_fun heq 1
    exact absurd h12 (by decide)

/-- Sharpness of compactness in Lemma `denseoneone` (ii): the restriction frame homomorphism
`Opens (Set.Icc (0 : ℝ) 1) → Opens (Set.Ioo (0 : ℝ) 1)` has a regular domain and is dense, yet
is neither codense nor injective because `Opens (Set.Ioo (0 : ℝ) 1)` is not compact. -/
theorem exists_isDense_not_injective_opens_Icc_Ioo :
    ∃ f : FrameHom (TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1))
        (TopologicalSpace.Opens (Set.Ioo (0 : ℝ) 1)),
      IsDense f ∧ ¬ IsCodense f ∧ ¬ Function.Injective f := by
  let ι : C(Set.Ioo (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
    ⟨fun x ↦ ⟨x.1, Set.Ioo_subset_Icc_self x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let f := TopologicalSpace.Opens.comap ι
  let U01 : TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1) :=
    ⟨{x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1},
      isOpen_Ioo.preimage continuous_subtype_val⟩
  have hfU : f U01 = ⊤ :=
    TopologicalSpace.Opens.ext (Set.ext fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ hx⟩)
  refine ⟨f, fun U hU ↦ ?_, fun hcod ↦ ?_, fun hinj ↦ ?_⟩
  · refine TopologicalSpace.Opens.ext (Set.ext fun ⟨x, hx⟩ ↦ ⟨fun hxU ↦ ?_, False.elim⟩)
    obtain ⟨V, hVo, hUV⟩ := isOpen_induced_iff.mp U.isOpen
    have hxV : x ∈ V := by rw [← hUV] at hxU; exact hxU
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hVo.mem_nhds hxV)
    have hlt : max l 0 < min u 1 := lt_min
      (max_lt (hlu.1.trans hlu.2) (hx.1.trans_lt hlu.2))
      (max_lt (hlu.1.trans_le hx.2) zero_lt_one)
    let y : ℝ := (max l 0 + min u 1) / 2
    have hy_gt : max l 0 < y := by dsimp [y]; linarith
    have hy_lt : y < min u 1 := by dsimp [y]; linarith
    have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(le_max_right l 0).trans_lt hy_gt, hy_lt.trans_le (min_le_right u 1)⟩
    have hylu : y ∈ Set.Ioo l u :=
      ⟨(le_max_left l 0).trans_lt hy_gt, hy_lt.trans_le (min_le_left u 1)⟩
    have hyU : (⟨y, Set.Ioo_subset_Icc_self hy01⟩ : Set.Icc (0 : ℝ) 1) ∈ U := by
      change (⟨y, Set.Ioo_subset_Icc_self hy01⟩ : Set.Icc (0 : ℝ) 1) ∈ (U : Set _)
      rw [← hUV]
      exact hsub hylu
    have hyf : (⟨y, hy01⟩ : Set.Ioo (0 : ℝ) 1) ∈ f U := hyU
    rw [hU] at hyf
    exact hyf
  · have h0 : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ U01 :=
      (hcod U01 hfU).symm ▸ trivial
    exact lt_irrefl (0 : ℝ) h0.1
  · have h0 : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ U01 :=
      (hinj (hfU.trans (map_top f).symm)).symm ▸ trivial
    exact lt_irrefl (0 : ℝ) h0.1

end FrameHom

end Papers.arxiv_2105_07457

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

public import Papers.arxiv_2105_07457.StrongInclusion

/-!
# Compact Regular Compactifications and Extension Characterization

Formalization of the compactification theory from Section 4
(`main.tex`, lines 473--481, 597--655, 677--737, 759--833) of
Giovanni Curi, *Constructive Strong Regularity and the extension property of a compactification*,
`arXiv:2105.07457`: bundled compact regular compactifications
(`Papers.arxiv_2105_07457.Order.FrameCompactification`), the dominance preorder, hereditary strong
regularity, the round-ideal compactification and extension theorem, family
extension (`\label{extension}` and `\label{gammaext}`), constructive existence of
compactifications from strong regularity, the constructive Banaschewski isomorphism, basis
independence of the extendable class, and the characterization of
compactifications (`\label{characterization}`,
`k₁ ≤ k₂ ↔ \mathcal{C}_{k₁} ⊆ \mathcal{C}_{k₂}`).

## Main declarations

- **Compactifications and dominance preorder**:
  `Papers.arxiv_2105_07457.Order.FrameCompactification`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.Hom`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.Equiv`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.instPreorder`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.le_iff`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.hom_unique`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.le_antisymm_iff_nonempty_equiv`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.id`.
- **Hereditary strong regularity**:
  `Papers.arxiv_2105_07457.Order.IsStronglyRegularBasis.of_surjective_frameHom`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.exists_isStronglyRegularBasis`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.exists_isStronglyRegular`.
- **Round-ideal compactification**:
  `Papers.arxiv_2105_07457.Order.RoundIdeal.isDenseEmbedding_projFrameHom`,
  `Papers.arxiv_2105_07457.Order.RoundIdeal.toFrameCompactification`,
  `Papers.arxiv_2105_07457.Order.RoundIdeal.factorIdeal`,
  `Papers.arxiv_2105_07457.Order.RoundIdeal.factorHom`,
  `Papers.arxiv_2105_07457.Order.RoundIdeal.existsUnique_factor_of_isFiner`,
  `Papers.arxiv_2105_07457.Order.RoundIdeal.gammaComp`.
- **Family extension and existence**:
  `Papers.arxiv_2105_07457.Order.RoundIdeal.extension_of_family`,
  `Papers.arxiv_2105_07457.Order.RoundIdeal.isCompatible_gammaExt`,
  `Papers.arxiv_2105_07457.Order.RoundIdeal.gammaExt`,
  `Papers.arxiv_2105_07457.Order.exists_frameCompactification_of_isStronglyRegular`,
  `Papers.arxiv_2105_07457.Order.nonempty_frameCompactification_iff_exists_isStronglyRegular`.
- **Constructive Banaschewski isomorphism and basis independence**:
  `Papers.arxiv_2105_07457.Order.FrameCompactification.singleMapSubpcd`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.singleMapStrongInclusion`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.singleMapStrongInclusion_iff`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.isCompatible_singleMap`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.isFiner_singleMap_hom`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.isomRoundIdeal`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.exists_compatible_roundIdeal_equiv`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.Extendable`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.extendable_iff_of_subpcdLattice_base`.
- **Extension characterization and order equivalence**:
  `Papers.arxiv_2105_07457.Order.FrameCompactification.self_mem_extendable`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.existsUnique_factor_of_extendable`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.le_of_forall_extendable`,
  `Papers.arxiv_2105_07457.Order.FrameCompactification.le_iff_extendable_subset`.
- **Witnesses**:
  positive witnesses on `Bool` (`Papers.arxiv_2105_07457.Order.bool_compactification_witness`)
  and the non-Boolean frame `TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)`
  (`Papers.arxiv_2105_07457.Order.opens_Icc_real_compactification_witness`), and the negative
  sharpness witness on `Fin 3`
  (`Papers.arxiv_2105_07457.Order.isEmpty_frameCompactification_fin_three`).

## Source correspondence

- `main.tex` (`arXiv:2105.07457`):
  - Section 4 definition of compactification (line 473):
    `Papers.arxiv_2105_07457.Order.FrameCompactification`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.id`.
  - Hereditary strong regularity (line 481):
    `Papers.arxiv_2105_07457.Order.IsStronglyRegularBasis.of_surjective_frameHom`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.exists_isStronglyRegularBasis`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.exists_isStronglyRegular`.
  - Theorem `\label{gammacomp}` (lines 597--651):
    `Papers.arxiv_2105_07457.Order.RoundIdeal.isDenseEmbedding_projFrameHom`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.toFrameCompactification`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.existsUnique_factor_of_isFiner`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.gammaComp`.
  - Proposition `\label{extension}` (lines 677--684):
    `Papers.arxiv_2105_07457.Order.RoundIdeal.extension_of_family`.
  - Theorem `\label{gammaext}` and converse to line 481 (lines 696--737):
    `Papers.arxiv_2105_07457.Order.RoundIdeal.isCompatible_gammaExt`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.gammaExt`,
    `Papers.arxiv_2105_07457.Order.exists_frameCompactification_of_isStronglyRegular`,
    `Papers.arxiv_2105_07457.Order.nonempty_frameCompactification_iff_exists_isStronglyRegular`.
  - Theorem `\label{isom}` (lines 759--780):
    `Papers.arxiv_2105_07457.Order.FrameCompactification.isCompatible_singleMap`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.isomRoundIdeal`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.exists_compatible_roundIdeal_equiv`.
  - Basis independence of `\mathcal{C}_k` (lines 784--787):
    `Papers.arxiv_2105_07457.Order.FrameCompactification.Extendable`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.extendable_iff_of_subpcdLattice_base`.
  - Ordering on compactifications (lines 793--803):
    `Papers.arxiv_2105_07457.Order.FrameCompactification.Hom`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.Equiv`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.instPreorder`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.le_iff`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.hom_unique`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.le_antisymm_iff_nonempty_equiv`.
  - Corollary `\label{characterization}` (lines 809--814):
    `Papers.arxiv_2105_07457.Order.FrameCompactification.self_mem_extendable`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.existsUnique_factor_of_extendable`,
    `Papers.arxiv_2105_07457.Order.FrameCompactification.le_of_forall_extendable`.
  - Order equivalence `k₁ ≤ k₂ ↔ \mathcal{C}_{k₁} ⊆ \mathcal{C}_{k₂}` (lines 827--828):
    `Papers.arxiv_2105_07457.Order.FrameCompactification.le_iff_extendable_subset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_07457
open _root_.FormalTopology _root_.Order

universe u

namespace Order

private lemma sublattice_coe_sup'_eq_iSup {L : Type*} [Order.Frame L] {P : Sublattice L}
    {n : ℕ} (p : Fin (n + 1) → P) :
    ((Finset.univ.sup' Finset.univ_nonempty p : P) : L) = ⨆ i : Fin (n + 1), (p i : L) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ Subtype.coe_le_coe.mp
    (Finset.le_sup' p (Finset.mem_univ i)))
  classical
  have hle : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
      ((s.sup' hs p : P) : L) ≤ ⨆ i : Fin (n + 1), (p i : L) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using le_iSup (fun j ↦ (p j : L)) i
    | cons a s _ hs' ih =>
      rw [Finset.sup'_cons hs', Sublattice.coe_sup]
      exact sup_le (le_iSup (fun j ↦ (p j : L)) a) ih
  exact hle Finset.univ Finset.univ_nonempty

/-! ### Part 1: Compact regular compactifications and dominance preorder -/

/-- A *compact regular compactification* of a frame `L`: a compact regular frame `codomain`
together with a dense surjective frame homomorphism `hom : FrameHom codomain L` (representing a
dense embedding of locales `L → codomain`). -/
structure FrameCompactification (L : Type u) [Order.Frame L] : Type (u + 1) where
  /-- The compact regular codomain locale (as a frame). -/
  codomain : Type u
  /-- Frame structure on `codomain`. -/
  [frameCod : Order.Frame codomain]
  /-- Underlying dense surjective frame homomorphism `codomain → L`. -/
  hom : FrameHom codomain L
  /-- Proof that `hom` represents a dense embedding of locales. -/
  isDenseEmbedding : FrameHom.IsDenseEmbedding hom
  /-- Compactness of the top element `⊤ : codomain`. -/
  isCompact : IsCompactElement (⊤ : codomain)
  /-- Regularity of `codomain`. -/
  isRegular : Order.IsRegularFrame codomain

attribute [scoped instance] FrameCompactification.frameCod
attribute [scoped instance] FrameCompactification.isRegular

namespace FrameCompactification

section PreorderAndEquiv

variable {L : Type u} [Order.Frame L]

/-- A morphism `k₁.Hom k₂` between compactifications of `L`: a frame homomorphism
`toFun : FrameHom k₁.codomain k₂.codomain` (contravariantly representing a locale map
`k₂L → k₁L`) satisfying `k₂.hom ∘ toFun = k₁.hom`. -/
@[ext]
structure Hom (k₁ k₂ : FrameCompactification L) : Type u where
  /-- Underlying frame homomorphism `k₁.codomain → k₂.codomain`. -/
  toFun : FrameHom k₁.codomain k₂.codomain
  /-- Commutation with the compactification embeddings: `k₂.hom.comp toFun = k₁.hom`. -/
  comp_hom : k₂.hom.comp toFun = k₁.hom

namespace Hom

/-- `FunLike` instance coercing a compactification morphism `Hom k₁ k₂` to a function
`k₁.codomain → k₂.codomain`. -/
instance {k₁ k₂ : FrameCompactification L} : FunLike (Hom k₁ k₂) k₁.codomain k₂.codomain where
  coe h := h.toFun
  coe_injective h₁ h₂ heq := by
    cases h₁; cases h₂; congr; exact DFunLike.coe_injective heq

/-- Simplification lemma rewriting coercion of the underlying `FrameHom` to coercion of `Hom`. -/
@[simp]
theorem coe_toFun {k₁ k₂ : FrameCompactification L} (h : Hom k₁ k₂) : ⇑h.toFun = ⇑h := rfl

/-- Simplification lemma for the coercion of `Hom.mk`. -/
@[simp]
theorem coe_mk {k₁ k₂ : FrameCompactification L} (f : FrameHom k₁.codomain k₂.codomain)
    (hf : k₂.hom.comp f = k₁.hom) : ⇑(mk f hf) = ⇑f := rfl

/-- Pointwise commutation of a compactification morphism with the compactification embeddings. -/
@[simp]
theorem comp_hom_apply {k₁ k₂ : FrameCompactification L} (h : Hom k₁ k₂) (x : k₁.codomain) :
    k₂.hom (h x) = k₁.hom x :=
  DFunLike.congr_fun h.comp_hom x

/-- Identity morphism on a compactification `k`. -/
def id (k : FrameCompactification L) : Hom k k where
  toFun := FrameHom.id k.codomain
  comp_hom := FrameHom.comp_id k.hom

/-- The underlying `FrameHom` of `Hom.id` is `FrameHom.id`. -/
@[simp]
theorem toFun_id (k : FrameCompactification L) : (id k).toFun = FrameHom.id k.codomain := rfl

/-- Pointwise evaluation of `Hom.id`. -/
@[simp]
theorem id_apply (k : FrameCompactification L) (x : k.codomain) : id k x = x := rfl

/-- Composition of compactification morphisms. -/
def comp {k₁ k₂ k₃ : FrameCompactification L} (g : Hom k₂ k₃) (f : Hom k₁ k₂) : Hom k₁ k₃ where
  toFun := g.toFun.comp f.toFun
  comp_hom := by rw [← FrameHom.comp_assoc, g.comp_hom, f.comp_hom]

/-- The underlying `FrameHom` of `g.comp f` is `g.toFun.comp f.toFun`. -/
@[simp]
theorem toFun_comp {k₁ k₂ k₃ : FrameCompactification L} (g : Hom k₂ k₃) (f : Hom k₁ k₂) :
    (g.comp f).toFun = g.toFun.comp f.toFun := rfl

/-- Pointwise evaluation of `g.comp f`. -/
@[simp]
theorem comp_apply {k₁ k₂ k₃ : FrameCompactification L} (g : Hom k₂ k₃) (f : Hom k₁ k₂)
    (x : k₁.codomain) : g.comp f x = g (f x) := rfl

end Hom

/-- Any two morphisms in `k₁.Hom k₂` are equal (by `FrameHom.eq_of_comp_eq_of_isDense_of_isRegular`
applied to the dense map `k₂.hom` and regular frame `k₁.codomain`). -/
theorem hom_unique {k₁ k₂ : FrameCompactification L} (h₁ h₂ : k₁.Hom k₂) : h₁ = h₂ := by
  ext x
  have hfun : h₁.toFun = h₂.toFun :=
    FrameHom.eq_of_comp_eq_of_isDense_of_isRegular
      (FrameHom.IsDenseEmbedding.isDense k₂.isDenseEmbedding)
      (h₁.comp_hom.trans h₂.comp_hom.symm)
  exact DFunLike.congr_fun hfun x

/-- Uniqueness of morphisms in `k₁.Hom k₂` as a `Subsingleton` instance. -/
instance {k₁ k₂ : FrameCompactification L} : Subsingleton (k₁.Hom k₂) := ⟨hom_unique⟩

/-- An equivalence between compactifications `k₁` and `k₂` of `L`: an order isomorphism
`k₁.codomain ≃o k₂.codomain` commuting with `k₁.hom` and `k₂.hom`. -/
@[ext]
structure Equiv (k₁ k₂ : FrameCompactification L) : Type u where
  /-- Underlying order isomorphism `k₁.codomain ≃o k₂.codomain`. -/
  toOrderIso : k₁.codomain ≃o k₂.codomain
  /-- Commutation with the compactification embeddings: `∀ x, k₂.hom (toOrderIso x) = k₁.hom x`. -/
  comp_hom : ∀ x : k₁.codomain, k₂.hom (toOrderIso x) = k₁.hom x

namespace Equiv

/-- Reflexive compactification equivalence. -/
def refl (k : FrameCompactification L) : Equiv k k where
  toOrderIso := OrderIso.refl k.codomain
  comp_hom _ := rfl

/-- Symmetry of compactification equivalence. -/
def symm {k₁ k₂ : FrameCompactification L} (e : Equiv k₁ k₂) : Equiv k₂ k₁ where
  toOrderIso := e.toOrderIso.symm
  comp_hom y := by
    calc k₁.hom (e.toOrderIso.symm y) = k₂.hom (e.toOrderIso (e.toOrderIso.symm y)) :=
          (e.comp_hom (e.toOrderIso.symm y)).symm
      _ = k₂.hom y := by rw [e.toOrderIso.apply_symm_apply]

/-- Transitivity of compactification equivalence. -/
def trans {k₁ k₂ k₃ : FrameCompactification L} (e₁ : Equiv k₁ k₂) (e₂ : Equiv k₂ k₃) :
    Equiv k₁ k₃ where
  toOrderIso := e₁.toOrderIso.trans e₂.toOrderIso
  comp_hom x := by
    simp only [OrderIso.trans_apply]
    exact (e₂.comp_hom (e₁.toOrderIso x)).trans (e₁.comp_hom x)

/-- Reinterpret a compactification equivalence as a `FrameHom k₁.codomain k₂.codomain`. -/
def toFrameHom {k₁ k₂ : FrameCompactification L} (e : Equiv k₁ k₂) :
    FrameHom k₁.codomain k₂.codomain where
  toFun := e.toOrderIso
  map_inf' := e.toOrderIso.map_inf
  map_top' := e.toOrderIso.map_top
  map_sSup' s := by rw [e.toOrderIso.map_sSup, sSup_image]

/-- Pointwise evaluation of `Equiv.toFrameHom`. -/
@[simp]
theorem toFrameHom_apply {k₁ k₂ : FrameCompactification L} (e : Equiv k₁ k₂) (x : k₁.codomain) :
    e.toFrameHom x = e.toOrderIso x := rfl

/-- Forgetful conversion from `k₁.Equiv k₂` to `k₁.Hom k₂`. -/
def toHom {k₁ k₂ : FrameCompactification L} (e : Equiv k₁ k₂) : Hom k₁ k₂ where
  toFun := e.toFrameHom
  comp_hom := FrameHom.ext e.comp_hom

/-- Pointwise evaluation of `Equiv.toHom`. -/
@[simp]
theorem toHom_apply {k₁ k₂ : FrameCompactification L} (e : Equiv k₁ k₂) (x : k₁.codomain) :
    e.toHom x = e.toOrderIso x := rfl

end Equiv

/-- Dominance preorder on compactifications of `L`: `k₁ ≤ k₂` iff there exists a frame
homomorphism `k₁.codomain → k₂.codomain` commuting with `k₁.hom` and `k₂.hom`
(contravariantly `k₁ = h ∘ k₂` for a locale map `h : k₂L → k₁L`). -/
instance instPreorder : Preorder (FrameCompactification L) where
  le k₁ k₂ := Nonempty (Hom k₁ k₂)
  le_refl k := ⟨Hom.id k⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₂₃.some.comp h₁₂.some⟩

/-- Definitional characterization of `≤` on `FrameCompactification L`. -/
theorem le_def {k₁ k₂ : FrameCompactification L} : (k₁ ≤ k₂) = Nonempty (k₁.Hom k₂) := rfl

/-- Equivalence characterization of `≤` on `FrameCompactification L`. -/
@[simp, grind =]
theorem le_iff {k₁ k₂ : FrameCompactification L} : k₁ ≤ k₂ ↔ Nonempty (k₁.Hom k₂) := Iff.rfl

/-- Mutual dominance `k₁ ≤ k₂ ∧ k₂ ≤ k₁` holds if and only if `k₁` and `k₂` are equivalent. -/
theorem le_antisymm_iff_nonempty_equiv {k₁ k₂ : FrameCompactification L} :
    (k₁ ≤ k₂ ∧ k₂ ≤ k₁) ↔ Nonempty (k₁.Equiv k₂) := by
  refine ⟨fun ⟨⟨h₁₂⟩, ⟨h₂₁⟩⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨⟨e.toHom⟩, ⟨e.symm.toHom⟩⟩⟩
  have hid₁ : h₂₁.comp h₁₂ = Hom.id k₁ := hom_unique _ _
  have hid₂ : h₁₂.comp h₂₁ = Hom.id k₂ := hom_unique _ _
  have hleft : Function.LeftInverse h₂₁ h₁₂ := fun x ↦ by
    simpa [Hom.comp_apply, Hom.id_apply] using DFunLike.congr_fun (congrArg Hom.toFun hid₁) x
  have hright : Function.RightInverse h₂₁ h₁₂ := fun y ↦ by
    simpa [Hom.comp_apply, Hom.id_apply] using DFunLike.congr_fun (congrArg Hom.toFun hid₂) y
  refine ⟨⟨⟨⟨h₁₂, h₂₁, hleft, hright⟩, ?_⟩, h₁₂.comp_hom_apply⟩⟩
  intro a b
  refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono h₁₂.toFun h⟩
  calc a = h₂₁ (h₁₂ a) := (hleft a).symm
    _ ≤ h₂₁ (h₁₂ b) := OrderHomClass.mono h₂₁.toFun h
    _ = b := hleft b

end PreorderAndEquiv

/-- The identity compactification of a compact regular frame `L`. -/
def id (L : Type u) [Order.Frame L] [IsRegularFrame L] (htop : IsCompactElement (⊤ : L)) :
    FrameCompactification L where
  codomain := L
  hom := FrameHom.id L
  isDenseEmbedding := ⟨FrameHom.isDense_id, Function.surjective_id⟩
  isCompact := htop
  isRegular := inferInstance

/-- The codomain of `FrameCompactification.id L htop` is `L`. -/
@[simp]
theorem id_codomain (L : Type u) [Order.Frame L] [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L)) : (FrameCompactification.id L htop).codomain = L := rfl

/-- The embedding homomorphism of `FrameCompactification.id L htop` is `FrameHom.id L`. -/
@[simp]
theorem id_hom (L : Type u) [Order.Frame L] [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L)) :
    (FrameCompactification.id L htop).hom = FrameHom.id L := rfl

end FrameCompactification

/-! ### Part 2: Hereditary strong regularity (line 481) -/

section HereditaryStrongRegularity

/-- Hereditary strong regularity (line 481): if `f : FrameHom M L` is surjective (representing a
locale embedding `L → M`) and `B : Set M` is a strongly regular basis of `M`, then `f '' B` is a
strongly regular basis of `L`. -/
theorem IsStronglyRegularBasis.of_surjective_frameHom {M L : Type*} [Order.Frame M]
    [Order.Frame L] {f : FrameHom M L} (hf : Function.Surjective f) {B : Set M}
    (hB : IsStronglyRegularBasis B) : IsStronglyRegularBasis (f '' B) := by
  rw [isStronglyRegularBasis_iff] at hB ⊢
  obtain ⟨hB_base, hB_sr⟩ := hB
  refine ⟨?_, ?_⟩
  · rw [FormalTopology.isSuplatticeBase_def] at hB_base ⊢
    intro p
    refine le_antisymm (sSup_le fun _ ha ↦ ha.2) ?_
    obtain ⟨m, rfl⟩ := hf p
    conv_lhs => rw [← hB_base m, map_sSup]
    refine sSup_le ?_
    rintro _ ⟨b, ⟨hbB, hbm⟩, rfl⟩
    exact le_sSup ⟨Set.mem_image_of_mem f hbB, OrderHomClass.mono f hbm⟩
  · let Y : (f '' B) → (f '' B) → Prop := fun u v ↦
      ∃ b c : B, f b = (u : L) ∧ f c = (v : L) ∧ StrongRatherBelowOn B b c
    have hYR : Y ≤ fun u v : (f '' B) ↦ RatherBelow (u : L) (v : L) := by
      rintro u v ⟨b, c, hbu, hcv, hbc⟩
      rw [← hbu, ← hcv]
      exact FrameHom.ratherBelow_map f hbc.ratherBelow
    have hYI : IsInterpolative Y := by
      rw [isInterpolative_iff]
      rintro u v ⟨b, c, hbu, hcv, hbc⟩
      obtain ⟨d, hbd, hdc⟩ := isInterpolative_strongRatherBelowOn B b c hbc
      exact ⟨⟨f d, Set.mem_image_of_mem f d.2⟩,
        ⟨b, d, hbu, rfl, hbd⟩, ⟨d, c, rfl, hcv, hdc⟩⟩
    have hY_le : Y ≤ StrongRatherBelowOn (f '' B) := le_strongRatherBelowOn hYR hYI
    rintro ⟨_, m, hmB, rfl⟩
    refine le_antisymm ?_ (sSup_le ?_)
    · have hsr_m : m = sSup {x : M | ∃ b : B, (b : M) = x ∧ StrongRatherBelowOn B b ⟨m, hmB⟩} :=
        hB_sr ⟨m, hmB⟩
      change f m ≤ _
      conv_lhs => rw [hsr_m, map_sSup]
      refine sSup_le ?_
      rintro _ ⟨_, ⟨b, rfl, hbm⟩, rfl⟩
      exact le_sSup ⟨⟨f b, Set.mem_image_of_mem f b.2⟩, rfl,
        hY_le _ _ ⟨b, ⟨m, hmB⟩, rfl, rfl, hbm⟩⟩
    · rintro _ ⟨b, rfl, hba⟩
      exact hba.le

namespace FrameCompactification

/-- Every compactifiable frame `L` admits a strongly regular basis `B : Set L` (line 481). -/
theorem exists_isStronglyRegularBasis {L : Type u} [Order.Frame L]
    (k : FrameCompactification L) : ∃ B : Set L, IsStronglyRegularBasis B := by
  have hB_cod : IsStronglyRegularBasis (Set.univ : Set k.codomain) :=
    IsStronglyRegularBasis.of_isCompact_of_isRegular_sublattice k.isCompact
      (P := (⊤ : Sublattice k.codomain)) FormalTopology.isSuplatticeBase_univ
  exact ⟨k.hom '' Set.univ,
    IsStronglyRegularBasis.of_surjective_frameHom
      (FrameHom.IsDenseEmbedding.surjective k.isDenseEmbedding) hB_cod⟩

/-- Every compactifiable frame `L` is constructively strongly regular: it admits a suplattice base
`B : Set L` satisfying `IsStronglyRegular B` (line 481). -/
theorem exists_isStronglyRegular {L : Type u} [Order.Frame L] (k : FrameCompactification L) :
    ∃ B : Set L, FormalTopology.IsSuplatticeBase B ∧ IsStronglyRegular B := by
  obtain ⟨B, hB⟩ := k.exists_isStronglyRegularBasis
  exact ⟨B, hB.1, hB.isStronglyRegular⟩

end FrameCompactification

end HereditaryStrongRegularity

/-! ### Part 3: Round-ideal compactification and extension theorem -/

namespace RoundIdeal

section GammaComp

variable {L : Type*} [Order.Frame L]

/-- When `lhd` is compatible with `L`, `RoundIdeal.projFrameHom P lhd` is a dense embedding
(lines 620, 646--650). -/
theorem isDenseEmbedding_projFrameHom {P : SubpcdLattice L} {lhd : StrongInclusion P}
    (hcompat : P.IsCompatible lhd) : FrameHom.IsDenseEmbedding (projFrameHom P lhd) := by
  rw [FrameHom.isDenseEmbedding_iff]
  refine ⟨projFrameHom_isDense P lhd, fun z ↦ ?_⟩
  exact ⟨⨆ (a : P) (_ : (a : L) ≤ z), principal lhd a, projFrameHom_biSup_le_eq hcompat z⟩

end GammaComp

section GammaCompU

variable {L : Type u} [Order.Frame L]

/-- Bundle `(RoundIdeal P lhd, projFrameHom P lhd)` as a `FrameCompactification L` whenever
`lhd` is a compatible strong inclusion on `P : SubpcdLattice L`. -/
def toFrameCompactification {P : SubpcdLattice L} {lhd : StrongInclusion P}
    (hcompat : P.IsCompatible lhd) : FrameCompactification L where
  codomain := RoundIdeal P lhd
  hom := projFrameHom P lhd
  isDenseEmbedding := isDenseEmbedding_projFrameHom hcompat
  isCompact := isCompactElement_top
  isRegular := isRegularFrame

/-- The codomain of `RoundIdeal.toFrameCompactification hcompat` is `RoundIdeal P lhd`. -/
@[simp]
theorem toFrameCompactification_codomain {P : SubpcdLattice L} {lhd : StrongInclusion P}
    (hcompat : P.IsCompatible lhd) :
    (toFrameCompactification hcompat).codomain = RoundIdeal P lhd := rfl

/-- The embedding homomorphism of `RoundIdeal.toFrameCompactification hcompat` is
`RoundIdeal.projFrameHom P lhd`. -/
@[simp]
theorem toFrameCompactification_hom {P : SubpcdLattice L} {lhd : StrongInclusion P}
    (hcompat : P.IsCompatible lhd) :
    (toFrameCompactification hcompat).hom = projFrameHom P lhd := rfl

end GammaCompU

section GammaComp

variable {L : Type*} [Order.Frame L]

/-- Explicit factor map `M → RoundIdeal P lhd` sending `a` to
`{c : P | ∃ b : M, Order.RatherBelow b a ∧ (c : L) ≤ f b}` (`\label{gammacomp}`, line 624). -/
def factorIdeal {P : SubpcdLattice L} {lhd : StrongInclusion P}
    {M : Type*} [Order.Frame M] (hM_comp : IsCompactElement (⊤ : M)) [IsRegularFrame M]
    (f : FrameHom M L) (hfin : lhd.IsFiner f) (a : M) : RoundIdeal P lhd where
  carrier := {c : P | ∃ b : M, Order.RatherBelow b a ∧ (c : L) ≤ f b}
  lower' := fun _ _ hxy ⟨b, hba, hyb⟩ ↦ ⟨b, hba, (Subtype.coe_le_coe.mpr hxy).trans hyb⟩
  nonempty' := ⟨⊥, ⊥, Order.bot_ratherBelow a, bot_le⟩
  directed' := fun _ ⟨b₁, hb₁, hc₁⟩ _ ⟨b₂, hb₂, hc₂⟩ ↦
    ⟨_ ⊔ _, ⟨b₁ ⊔ b₂, hb₁.sup_left hb₂, by
      rw [SubpcdLattice.val_sup, map_sup]
      exact sup_le_sup hc₁ hc₂⟩, le_sup_left, le_sup_right⟩
  round' := fun c ⟨b, hba, hcb⟩ ↦ by
    obtain ⟨w, q, hbw, hwq, hqa⟩ := exists_ratherBelow_chain_of_ratherBelow_on_sublattice hM_comp
      (P := (⊤ : Sublattice M)) FormalTopology.isSuplatticeBase_univ ⟨a, trivial⟩ ⟨b, trivial⟩ hba
    have hbq : Order.RatherBelow b (q : M) := hwq.mono hbw le_rfl
    obtain ⟨p₁, p₂, hfp₁, h12, hp₂f⟩ := (StrongInclusion.isFiner_iff.mp hfin) hbq
    exact ⟨p₂, ⟨(q : M), hqa, hp₂f⟩, lhd.mono (hcb.trans hfp₁) h12 le_rfl⟩

/-- Definitional characterization of membership in `RoundIdeal.factorIdeal`. -/
@[simp, grind =]
theorem mem_factorIdeal_iff {P : SubpcdLattice L} {lhd : StrongInclusion P}
    {M : Type*} [Order.Frame M] (hM_comp : IsCompactElement (⊤ : M)) [IsRegularFrame M]
    (f : FrameHom M L) (hfin : lhd.IsFiner f) (a : M) (c : P) :
    c ∈ factorIdeal hM_comp f hfin a ↔ ∃ b : M, Order.RatherBelow b a ∧ (c : L) ≤ f b :=
  Iff.rfl

/-- Explicit factor frame homomorphism `M → RoundIdeal P lhd` for `f : FrameHom M L` satisfying
`lhd.IsFiner f` (`\label{gammacomp}`, lines 624--636). -/
def factorHom {P : SubpcdLattice L} {lhd : StrongInclusion P}
    {M : Type*} [Order.Frame M] (hM_comp : IsCompactElement (⊤ : M)) [IsRegularFrame M]
    (f : FrameHom M L) (hfin : lhd.IsFiner f) : FrameHom M (RoundIdeal P lhd) where
  toFun := factorIdeal hM_comp f hfin
  map_inf' a₁ a₂ := RoundIdeal.ext_mem_iff.mpr fun c ↦ by
    simp only [mem_inf_iff, mem_factorIdeal_iff]
    refine ⟨fun ⟨b, hb, hcb⟩ ↦
        ⟨⟨b, hb.mono le_rfl inf_le_left, hcb⟩, ⟨b, hb.mono le_rfl inf_le_right, hcb⟩⟩,
      fun ⟨⟨b₁, hb₁, hc₁⟩, ⟨b₂, hb₂, hc₂⟩⟩ ↦
        ⟨b₁ ⊓ b₂, (hb₁.mono inf_le_left le_rfl).inf_right (hb₂.mono inf_le_right le_rfl),
          by rw [map_inf]; exact le_inf hc₁ hc₂⟩⟩
  map_top' := RoundIdeal.ext_mem_iff.mpr fun c ↦ by
    simp only [mem_top, mem_factorIdeal_iff, iff_true]
    exact ⟨⊤, Order.ratherBelow_top ⊤, by rw [map_top]; exact le_top⟩
  map_sSup' U := RoundIdeal.ext_mem_iff.mpr fun c ↦ by
    rw [mem_factorIdeal_iff]
    refine ⟨fun ⟨b, hbU, hcb⟩ ↦ ?_, fun hcS ↦ ?_⟩
    · classical
      rcases exists_finset_ratherBelow_chain_of_ratherBelow_sSup hM_comp
          (P := (⊤ : Sublattice M)) FormalTopology.isSuplatticeBase_univ (U := U)
          (fun _ _ ↦ trivial) hbU with
        rfl | ⟨n, p, p', p'', hchain, hbp, _, _⟩
      · have hcb_bot : (c : L) ≤ ⊥ := by simpa [map_bot] using hcb
        have hbot : c = ⊥ := Subtype.coe_injective (le_bot_iff.mp hcb_bot)
        rw [hbot]
        exact bot_mem _
      · have hex : ∀ i : Fin (n + 1), ∃ r r' : P,
            f (p i : M) ≤ (r : L) ∧ lhd r r' ∧ (r' : L) ≤ f (p' i : M) :=
          fun i ↦ (StrongInclusion.isFiner_iff.mp hfin) (hchain i).2.1
        let r : Fin (n + 1) → P := fun i ↦ (hex i).choose
        let r' : Fin (n + 1) → P := fun i ↦ (hex i).choose_spec.choose
        have hr : ∀ i : Fin (n + 1),
            f (p i : M) ≤ (r i : L) ∧ lhd (r i) (r' i) ∧ (r' i : L) ≤ f (p' i : M) :=
          fun i ↦ (hex i).choose_spec.choose_spec
        let u : Finset P := Finset.univ.image r'
        refine mem_sSup_iff.mpr ⟨u, fun y hy ↦ ?_, ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨factorIdeal hM_comp f hfin (p'' i : M),
            ⟨(p'' i : M), (hchain i).1, rfl⟩,
            (mem_factorIdeal_iff hM_comp f hfin (p'' i : M) (r' i)).mpr
              ⟨(p' i : M), (hchain i).2.2, (hr i).2.2⟩⟩
        · have hle_sup : (c : L) ≤ ((u.sup id : P) : L) := by
            calc (c : L) ≤ f b := hcb
              _ ≤ f (⨆ i, (p i : M)) := OrderHomClass.mono f hbp
              _ = ⨆ i, f (p i : M) := map_iSup f _
              _ ≤ ((u.sup id : P) : L) := by
                refine iSup_le fun i ↦ ?_
                have hri : f (p i : M) ≤ (r' i : L) :=
                  (hr i).1.trans (Subtype.coe_le_coe.mpr (lhd.le (hr i).2.1))
                have hmem : r' i ∈ u := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
                exact hri.trans (Subtype.coe_le_coe.mpr (Finset.le_sup (f := id) hmem))
          exact Subtype.coe_le_coe.mp hle_sup
    · obtain ⟨u, hu, hcu⟩ := mem_sSup_iff.mp hcS
      have hsub : ∀ t : Finset P, (∀ y ∈ t, ∃ I ∈ factorIdeal hM_comp f hfin '' U, y ∈ I) →
          ∃ b : M, Order.RatherBelow b (sSup U) ∧ ((t.sup id : P) : L) ≤ f b := by
        classical
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨⊥, Order.bot_ratherBelow _, by simp⟩
        | insert a s _ ih =>
          intro hs
          obtain ⟨b₁, hb₁, hs₁⟩ := ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)
          obtain ⟨I, ⟨m, hmU, rfl⟩, haI⟩ := hs a (Finset.mem_insert_self a s)
          obtain ⟨b₂, hb₂m, ha₂⟩ := (mem_factorIdeal_iff hM_comp f hfin m a).mp haI
          refine ⟨b₂ ⊔ b₁, (hb₂m.mono le_rfl (le_sSup hmU)).sup_left hb₁, ?_⟩
          rw [Finset.sup_insert, id_eq, SubpcdLattice.val_sup, map_sup]
          exact sup_le_sup ha₂ hs₁
      obtain ⟨b, hbU, hbu⟩ := hsub u hu
      exact ⟨b, hbU, (Subtype.coe_le_coe.mpr hcu).trans hbu⟩

/-- Definitional equation for `Order.RoundIdeal.factorHom`. -/
theorem factorHom_def {P : SubpcdLattice L} {lhd : StrongInclusion P}
    {M : Type*} [Order.Frame M] (hM_comp : IsCompactElement (⊤ : M)) [IsRegularFrame M]
    (f : FrameHom M L) (hfin : lhd.IsFiner f) :
    ⇑(factorHom hM_comp f hfin) = factorIdeal hM_comp f hfin :=
  rfl

/-- Membership characterization for `RoundIdeal.factorHom`. -/
@[simp, grind =]
theorem mem_factorHom_iff {P : SubpcdLattice L} {lhd : StrongInclusion P}
    {M : Type*} [Order.Frame M] (hM_comp : IsCompactElement (⊤ : M)) [IsRegularFrame M]
    (f : FrameHom M L) (hfin : lhd.IsFiner f) (a : M) (c : P) :
    c ∈ factorHom hM_comp f hfin a ↔ ∃ b : M, Order.RatherBelow b a ∧ (c : L) ≤ f b :=
  Iff.rfl

/-- Factorization identity `(RoundIdeal.projFrameHom P lhd).comp (factorHom ...) = f`
(lines 638--643). -/
theorem projFrameHom_comp_factorHom {P : SubpcdLattice L} {lhd : StrongInclusion P}
    {M : Type*} [Order.Frame M] (hM_comp : IsCompactElement (⊤ : M)) [IsRegularFrame M]
    (f : FrameHom M L) (hfin : lhd.IsFiner f) :
    (projFrameHom P lhd).comp (factorHom hM_comp f hfin) = f := by
  ext a
  rw [FrameHom.comp_apply, projFrameHom_apply]
  refine le_antisymm (sSup_le fun y ⟨c, hc, hcy⟩ ↦ ?_) ?_
  · obtain ⟨b, hba, hcb⟩ := (mem_factorHom_iff hM_comp f hfin a c).mp hc
    exact hcy ▸ hcb.trans (OrderHomClass.mono f hba.le)
  · conv_lhs => rw [IsRegularFrame.eq_sSup_ratherBelow a, map_sSup]
    refine sSup_le ?_
    rintro _ ⟨b, hba, rfl⟩
    obtain ⟨w, d, hbw, hwd, hda⟩ := exists_ratherBelow_chain_of_ratherBelow_on_sublattice hM_comp
      (P := (⊤ : Sublattice M)) FormalTopology.isSuplatticeBase_univ ⟨a, trivial⟩ ⟨b, trivial⟩ hba
    have hbd : Order.RatherBelow b (d : M) := hwd.mono hbw le_rfl
    obtain ⟨p, p', hfp, hpp', hp'f⟩ := (StrongInclusion.isFiner_iff.mp hfin) hbd
    have hp'_mem : p' ∈ factorHom hM_comp f hfin a :=
      (mem_factorHom_iff hM_comp f hfin a p').mpr ⟨(d : M), hda, hp'f⟩
    exact hfp.trans ((Subtype.coe_le_coe.mpr (lhd.le hpp')).trans
      (le_sSup ⟨p', hp'_mem, rfl⟩))

/-- Existence and uniqueness of the extension along `RoundIdeal.projFrameHom P lhd` for every
`f : FrameHom M L` with compact regular domain `M` satisfying `lhd.IsFiner f`
(`\label{gammacomp}`, lines 604--643). -/
theorem existsUnique_factor_of_isFiner {P : SubpcdLattice L} {lhd : StrongInclusion P}
    (M : Type*) [Order.Frame M] (hM_comp : IsCompactElement (⊤ : M)) [IsRegularFrame M]
    (f : FrameHom M L) (hfin : lhd.IsFiner f) :
    ∃! g : FrameHom M (RoundIdeal P lhd), (projFrameHom P lhd).comp g = f := by
  refine ⟨factorHom hM_comp f hfin, projFrameHom_comp_factorHom hM_comp f hfin, fun g hg ↦ ?_⟩
  exact FrameHom.eq_of_comp_eq_of_isDense_of_isRegular (projFrameHom_isDense P lhd)
    (hg.trans (projFrameHom_comp_factorHom hM_comp f hfin).symm)

end GammaComp

section GammaCompU

variable {L : Type u} [Order.Frame L]

/-- Theorem `\label{gammacomp}` (lines 604--621): for any compatible strong inclusion `lhd` on a
sub-pcd-lattice `P` of `L`, `toFrameCompactification hcompat` is a compactification of `L` with
underlying homomorphism `projFrameHom P lhd` through which every compact-regular `f` with
`lhd.IsFiner f` factors uniquely. -/
theorem gammaComp {P : SubpcdLattice L} {lhd : StrongInclusion P} (hcompat : P.IsCompatible lhd) :
    (toFrameCompactification hcompat).hom = projFrameHom P lhd ∧
      FrameHom.IsDenseEmbedding (projFrameHom P lhd) ∧
      ∀ (M : Type*) [Order.Frame M],
        IsCompactElement (⊤ : M) → [IsRegularFrame M] →
        ∀ (f : FrameHom M L), lhd.IsFiner f →
          ∃! g : FrameHom M (toFrameCompactification hcompat).codomain,
            (toFrameCompactification hcompat).hom.comp g = f :=
  ⟨rfl, isDenseEmbedding_projFrameHom hcompat, fun M _ hM_comp _ f hfin ↦
    existsUnique_factor_of_isFiner M hM_comp f hfin⟩

end GammaCompU

/-! ### Part 4: Family extension, and existence -/

section FamilyExtension

variable {L : Type*} [Order.Frame L]

private lemma isFiner_of_ofFamily_le {ι : Type*} {M : ι → Type*}
    [∀ i, Order.Frame (M i)] [∀ i, IsRegularFrame (M i)]
    {htop : ∀ i, IsCompactElement (⊤ : M i)} {S : Set L} {B : ∀ i, Set (M i)}
    {f : ∀ i, FrameHom (M i) L} {hBsub : ∀ i, IsSublattice (B i)}
    {hBbase : ∀ i, FormalTopology.IsSuplatticeBase (B i)}
    {lhd : StrongInclusion (SubpcdLattice.familyClosure S B f)}
    (hle : StrongInclusion.ofFamily htop S B f hBsub hBbase ≤ lhd) (i : ι) :
    lhd.IsFiner (f i) := by
  rw [StrongInclusion.isFiner_iff]
  intro y x hyx
  let U : Set (M i) := {a : M i | a ∈ B i ∧ a ≤ x}
  have hxU : x = sSup U := ((hBbase i) x).symm
  have hyU : Order.RatherBelow y (sSup U) := hxU ▸ hyx
  rcases exists_finset_ratherBelow_chain_of_ratherBelow_sSup (htop i)
      (P := Sublattice.ofIsSublattice (B i) (hBsub i)) (hBbase i)
      (U := U) (fun _ ha ↦ ha.1) hyU with
    rfl | ⟨n, p, p', p'', hchain, hyp, hpp', _⟩
  · refine ⟨⊥, ⊥, ?_, lhd.bot_bot, bot_le⟩
    rw [map_bot]
    exact bot_le
  · let b₀ : Sublattice.ofIsSublattice (B i) (hBsub i) :=
      Finset.univ.sup' Finset.univ_nonempty p
    let a₀ : Sublattice.ofIsSublattice (B i) (hBsub i) :=
      Finset.univ.sup' Finset.univ_nonempty p'
    have hb₀ : (b₀ : M i) = ⨆ j : Fin (n + 1), (p j : M i) := sublattice_coe_sup'_eq_iSup p
    have ha₀ : (a₀ : M i) = ⨆ j : Fin (n + 1), (p' j : M i) := sublattice_coe_sup'_eq_iSup p'
    have ha₀x : (a₀ : M i) ≤ x := by
      rw [ha₀]
      exact iSup_le fun j ↦ (hchain j).2.2.le.trans (hchain j).1.2
    let q : SubpcdLattice.familyClosure S B f :=
      ⟨f i (b₀ : M i), SubpcdLattice.mem_familyClosure_of_apply S B f b₀.2⟩
    let q' : SubpcdLattice.familyClosure S B f :=
      ⟨f i (a₀ : M i), SubpcdLattice.mem_familyClosure_of_apply S B f a₀.2⟩
    have hrel : StrongInclusion.familyRel S B f q q' :=
      ⟨i, (b₀ : M i), (a₀ : M i), b₀.2, a₀.2, hb₀ ▸ ha₀ ▸ hpp', rfl, rfl⟩
    refine ⟨q, q', OrderHomClass.mono (f i) (hb₀ ▸ hyp), ?_, OrderHomClass.mono (f i) ha₀x⟩
    exact (StrongInclusion.le_def.mp hle) q q'
      (StrongInclusion.familyRel_le_ofFamily htop S B f hBsub hBbase q q' hrel)

/-- Proposition `\label{extension}` (lines 677--684): for any strong inclusion `lhd` on
`SubpcdLattice.familyClosure S B f` containing `StrongInclusion.ofFamily htop S B f hBsub hBbase`,
every `f i` satisfies `lhd.IsFiner (f i)` and therefore factors uniquely through
`RoundIdeal.projFrameHom (SubpcdLattice.familyClosure S B f) lhd`. -/
theorem extension_of_family {ι : Type*} {M : ι → Type*}
    [∀ i, Order.Frame (M i)] [∀ i, IsRegularFrame (M i)]
    (htop : ∀ i, IsCompactElement (⊤ : M i)) (S : Set L) (B : ∀ i, Set (M i))
    (f : ∀ i, FrameHom (M i) L) (hBsub : ∀ i, IsSublattice (B i))
    (hBbase : ∀ i, FormalTopology.IsSuplatticeBase (B i))
    (lhd : StrongInclusion (SubpcdLattice.familyClosure S B f))
    (hle : StrongInclusion.ofFamily htop S B f hBsub hBbase ≤ lhd) :
    ∀ i : ι, lhd.IsFiner (f i) ∧
      ∃! g : FrameHom (M i) (RoundIdeal (SubpcdLattice.familyClosure S B f) lhd),
        (projFrameHom (SubpcdLattice.familyClosure S B f) lhd).comp g = f i :=
  fun i ↦
    let hfin := isFiner_of_ofFamily_le hle i
    ⟨hfin, existsUnique_factor_of_isFiner (M i) (htop i) (f i) hfin⟩

/-- Part (i) of Theorem `\label{gammaext}` (lines 696--704, 730--734): on
`SubpcdLattice.closure (SubpcdLattice.familyGenSet B (fun i ↦ closure (B_M i)) f)`, the largest
interpolative strong inclusion `PcdLattice.strongInclusionLargestInterp` is compatible with `L`
whenever `B` is a strongly regular basis of `L`. -/
theorem isCompatible_gammaExt {B : Set L} (hB : IsStronglyRegularBasis B) {ι : Type*}
    {M : ι → Type*} [∀ i, Order.Frame (M i)] (B_M : ∀ i, Set (M i))
    (f : ∀ i, FrameHom (M i) L) :
    (SubpcdLattice.closure (SubpcdLattice.familyGenSet B
        (fun i ↦ (SubpcdLattice.closure (B_M i) : Set (M i))) f)).IsCompatible
      PcdLattice.strongInclusionLargestInterp := by
  let B' : ∀ i, Set (M i) := fun i ↦ (SubpcdLattice.closure (B_M i) : Set (M i))
  let P_F := SubpcdLattice.closure (SubpcdLattice.familyGenSet B B' f)
  have hsub : B ⊆ (P_F : Set L) := by
    intro b hb
    change b ∈ SubpcdLattice.familyClosure B B' f
    exact SubpcdLattice.mem_familyClosure_of_mem_set B B' f hb
  have hP_base : FormalTopology.IsSuplatticeBase (P_F : Set L) :=
    Papers.arxiv_2105_07457.FormalTopology.IsSuplatticeBase.mono hB.1 hsub
  exact SubpcdLattice.isCompatible_strongInclusionLargestInterp (hB.mono hP_base hsub)

end FamilyExtension

section FamilyExtensionU

variable {L : Type u} [Order.Frame L]

/-- Theorem `\label{gammaext}` (lines 696--737): given a strongly regular basis `B` of `L` and
any family `f i : FrameHom (M i) L` with compact regular domains `M i` and suplattice bases
`B_M i`, `PcdLattice.strongInclusionLargestInterp` on
`P_F = SubpcdLattice.closure (SubpcdLattice.familyGenSet B (fun i ↦ closure (B_M i)) f)` is
compatible with `L`, and `γL = toFrameCompactification hcompat` is a compactification of `L`
extending every `f i` uniquely. -/
theorem gammaExt {B : Set L} (hB : IsStronglyRegularBasis B)
    {ι : Type*} {M : ι → Type*} [∀ i, Order.Frame (M i)] [∀ i, IsRegularFrame (M i)]
    (hM_comp : ∀ i, IsCompactElement (⊤ : M i)) (B_M : ∀ i, Set (M i))
    (hBM_base : ∀ i, FormalTopology.IsSuplatticeBase (B_M i)) (f : ∀ i, FrameHom (M i) L) :
    (SubpcdLattice.closure (SubpcdLattice.familyGenSet B
        (fun i ↦ (SubpcdLattice.closure (B_M i) : Set (M i))) f)).IsCompatible
      PcdLattice.strongInclusionLargestInterp ∧
      ∀ i : ι, ∃! g : FrameHom (M i)
          (toFrameCompactification (isCompatible_gammaExt hB B_M f)).codomain,
        (toFrameCompactification (isCompatible_gammaExt hB B_M f)).hom.comp g = f i := by
  have hcompat := isCompatible_gammaExt hB B_M f
  refine ⟨hcompat, fun i ↦ ?_⟩
  let B' : ∀ i, Set (M i) := fun i ↦ (SubpcdLattice.closure (B_M i) : Set (M i))
  have hB'sub : ∀ i, IsSublattice (B' i) := fun i ↦ (SubpcdLattice.closure (B_M i)).isSublattice
  have hB'base : ∀ i, FormalTopology.IsSuplatticeBase (B' i) :=
    fun i ↦ SubpcdLattice.isSuplatticeBase_closure (hBM_base i)
  have hle : StrongInclusion.ofFamily hM_comp B B' f hB'sub hB'base ≤
      PcdLattice.strongInclusionLargestInterp :=
    PcdLattice.le_strongInclusionLargestInterp _
  have hext := extension_of_family hM_comp B B' f hB'sub hB'base
    PcdLattice.strongInclusionLargestInterp hle i
  rw [SubpcdLattice.familyClosure_def] at hext
  exact hext.2

end FamilyExtensionU

end RoundIdeal

/-- Converse to hereditary strong regularity (line 481): every frame `L` admitting a strongly
regular suplattice base `B` admits a `FrameCompactification L`. -/
theorem exists_frameCompactification_of_isStronglyRegular {L : Type u} [Order.Frame L]
    {B : Set L} (hB_base : FormalTopology.IsSuplatticeBase B) (hsr : IsStronglyRegular B) :
    Nonempty (FrameCompactification L) := by
  obtain ⟨B', _, hB'⟩ := exists_isStronglyRegularBasis_of_isStronglyRegular hB_base hsr
  let B_M : ∀ _ : PEmpty.{1}, Set L := fun e ↦ PEmpty.elim e
  let f : ∀ _ : PEmpty.{1}, FrameHom L L := fun e ↦ PEmpty.elim e
  exact ⟨RoundIdeal.toFrameCompactification (RoundIdeal.isCompatible_gammaExt hB' B_M f)⟩

/-- Constructive characterization of compactifiability (line 481): a frame `L` admits a compact
regular compactification if and only if it is constructively strongly regular. -/
theorem nonempty_frameCompactification_iff_exists_isStronglyRegular {L : Type u} [Order.Frame L] :
    Nonempty (FrameCompactification L) ↔
      ∃ B : Set L, FormalTopology.IsSuplatticeBase B ∧ IsStronglyRegular B :=
  ⟨fun ⟨k⟩ ↦ k.exists_isStronglyRegular,
    fun ⟨_, hB_base, hsr⟩ ↦ exists_frameCompactification_of_isStronglyRegular hB_base hsr⟩

/-! ### Part 5: Constructive Banaschewski isomorphism and basis independence -/

namespace FrameCompactification

section SingleMapAndIsom

variable {L : Type u} [Order.Frame L]

/-- The sub-pcd-lattice `P_k = \emptyset^*_{\{k\}}` generated in `L` by the image of a
sub-pcd-lattice base `B_kL : SubpcdLattice k.codomain` under `k.hom`. -/
def singleMapSubpcd (k : FrameCompactification L) (B_kL : SubpcdLattice k.codomain) :
    SubpcdLattice L :=
  SubpcdLattice.familyClosure ∅ (fun _ : Unit ↦ (B_kL : Set k.codomain)) (fun _ ↦ k.hom)

/-- Definitional equation for `FrameCompactification.singleMapSubpcd`. -/
theorem singleMapSubpcd_def (k : FrameCompactification L) (B_kL : SubpcdLattice k.codomain) :
    k.singleMapSubpcd B_kL =
      SubpcdLattice.familyClosure ∅ (fun _ : Unit ↦ (B_kL : Set k.codomain)) (fun _ ↦ k.hom) :=
  rfl

/-- The single-map strong inclusion `\lhd_k` on `k.singleMapSubpcd B_kL` generated by `k.hom`
and a sub-pcd-lattice suplattice base `B_kL` of `k.codomain`. -/
def singleMapStrongInclusion (k : FrameCompactification L) (B_kL : SubpcdLattice k.codomain)
    (hBase : FormalTopology.IsSuplatticeBase (B_kL : Set k.codomain)) :
    StrongInclusion (k.singleMapSubpcd B_kL) :=
  StrongInclusion.ofSingleMap k.isCompact ∅ (B_kL : Set k.codomain) k.hom
    B_kL.isSublattice hBase

/-- Definitional equation for `FrameCompactification.singleMapStrongInclusion`. -/
theorem singleMapStrongInclusion_def (k : FrameCompactification L)
    (B_kL : SubpcdLattice k.codomain)
    (hBase : FormalTopology.IsSuplatticeBase (B_kL : Set k.codomain)) :
    k.singleMapStrongInclusion B_kL hBase =
      StrongInclusion.ofSingleMap k.isCompact ∅ (B_kL : Set k.codomain) k.hom
        B_kL.isSublattice hBase :=
  rfl

/-- Explicit characterization of `k.singleMapStrongInclusion B_kL hBase`. -/
@[simp, grind =]
theorem singleMapStrongInclusion_iff (k : FrameCompactification L)
    (B_kL : SubpcdLattice k.codomain)
    (hBase : FormalTopology.IsSuplatticeBase (B_kL : Set k.codomain))
    (x y : k.singleMapSubpcd B_kL) :
    k.singleMapStrongInclusion B_kL hBase x y ↔
      ∃ b a : k.codomain, b ∈ B_kL ∧ a ∈ B_kL ∧ Order.RatherBelow b a ∧
        (x : L) ≤ k.hom b ∧ k.hom a ≤ (y : L) :=
  StrongInclusion.ofSingleMap_iff k.isCompact ∅ k.hom B_kL.isSubPcdLattice hBase x y

/-- Compatibility of `\lhd_k` on `P_k` for any sub-pcd-lattice suplattice base `B_kL` of
`k.codomain` (lines 767--769). -/
theorem isCompatible_singleMap (k : FrameCompactification L) (B_kL : SubpcdLattice k.codomain)
    (hBase : FormalTopology.IsSuplatticeBase (B_kL : Set k.codomain)) :
    (k.singleMapSubpcd B_kL).IsCompatible (k.singleMapStrongInclusion B_kL hBase) := by
  rw [SubpcdLattice.isCompatible_iff]
  refine ⟨?_, fun a ↦ le_antisymm ?_ (sSup_le ?_)⟩
  · rw [FormalTopology.isSuplatticeBase_def]
    intro x
    refine le_antisymm (sSup_le fun _ ha ↦ ha.2) ?_
    obtain ⟨y, rfl⟩ := (FrameHom.IsDenseEmbedding.surjective k.isDenseEmbedding) x
    have hy : y = sSup {b ∈ (B_kL : Set k.codomain) | b ≤ y} := (hBase y).symm
    conv_lhs => rw [hy, map_sSup]
    refine sSup_le ?_
    rintro _ ⟨b, ⟨hbB, hby⟩, rfl⟩
    exact le_sSup ⟨SubpcdLattice.mem_familyClosure_of_apply ∅
      (fun _ : Unit ↦ (B_kL : Set k.codomain)) (fun _ ↦ k.hom) (i := ()) hbB,
      OrderHomClass.mono k.hom hby⟩
  · obtain ⟨y, hy⟩ := (FrameHom.IsDenseEmbedding.surjective k.isDenseEmbedding) (a : L)
    have hy_eq : y = sSup {b ∈ (B_kL : Set k.codomain) | b ≤ y} := (hBase y).symm
    have hreg := (isRegularFrame_iff_basis hBase).mp k.isRegular
    conv_lhs => rw [← hy, hy_eq, map_sSup]
    refine sSup_le ?_
    rintro _ ⟨b, ⟨hbB, hby⟩, rfl⟩
    conv_lhs => rw [hreg b hbB, map_sSup]
    refine sSup_le ?_
    rintro _ ⟨c, ⟨hcB, hcb⟩, rfl⟩
    let c' : k.singleMapSubpcd B_kL := ⟨k.hom c, SubpcdLattice.mem_familyClosure_of_apply ∅
      (fun _ : Unit ↦ (B_kL : Set k.codomain)) (fun _ ↦ k.hom) (i := ()) hcB⟩
    let b' : k.singleMapSubpcd B_kL := ⟨k.hom b, SubpcdLattice.mem_familyClosure_of_apply ∅
      (fun _ : Unit ↦ (B_kL : Set k.codomain)) (fun _ ↦ k.hom) (i := ()) hbB⟩
    have hc'b' : (k.singleMapStrongInclusion B_kL hBase) c' b' :=
      StrongInclusion.familyRel_le_ofFamily (fun _ ↦ k.isCompact) ∅
        (fun _ : Unit ↦ (B_kL : Set k.codomain)) (fun _ ↦ k.hom)
        (fun _ ↦ B_kL.isSublattice) (fun _ ↦ hBase) c' b'
        ⟨(), c, b, hcB, hbB, hcb, rfl, rfl⟩
    have hb'a : b' ≤ a := Subtype.coe_le_coe.mp (hy ▸ OrderHomClass.mono k.hom hby)
    exact le_sSup ⟨c', rfl, (k.singleMapStrongInclusion B_kL hBase).mono le_rfl hc'b' hb'a⟩
  · rintro _ ⟨b, rfl, hba⟩
    exact Subtype.coe_le_coe.mpr ((k.singleMapStrongInclusion B_kL hBase).le hba)

/-- The canonical strong inclusion `k.singleMapStrongInclusion B_kL hBase` is finer than
`k.hom⁻ × k.hom⁻[≺]`. -/
theorem isFiner_singleMap_hom (k : FrameCompactification L) (B_kL : SubpcdLattice k.codomain)
    (hBase : FormalTopology.IsSuplatticeBase (B_kL : Set k.codomain)) :
    (k.singleMapStrongInclusion B_kL hBase).IsFiner k.hom := by
  have hle : StrongInclusion.ofFamily (fun _ ↦ k.isCompact) ∅
      (fun _ : Unit ↦ (B_kL : Set k.codomain)) (fun _ ↦ k.hom)
      (fun _ ↦ B_kL.isSublattice) (fun _ ↦ hBase) ≤
      k.singleMapStrongInclusion B_kL hBase := le_rfl
  exact RoundIdeal.isFiner_of_ofFamily_le hle ()

/-- Constructive Banaschewski isomorphism (`\label{isom}`, lines 759--780): for any compactification
`k` of `L` and any sub-pcd-lattice suplattice base `B_kL` of `k.codomain`, `k` is equivalent to the
round-ideal compactification over `(k.singleMapSubpcd B_kL,
k.singleMapStrongInclusion B_kL hBase)`. -/
noncomputable def isomRoundIdeal (k : FrameCompactification L) (B_kL : SubpcdLattice k.codomain)
    (hBase : FormalTopology.IsSuplatticeBase (B_kL : Set k.codomain)) :
    k.Equiv (RoundIdeal.toFrameCompactification (k.isCompatible_singleMap B_kL hBase)) := by
  let P_k := k.singleMapSubpcd B_kL
  let lhd_k := k.singleMapStrongInclusion B_kL hBase
  have hfin : lhd_k.IsFiner k.hom := k.isFiner_singleMap_hom B_kL hBase
  let g : FrameHom k.codomain (RoundIdeal P_k lhd_k) :=
    RoundIdeal.factorHom k.isCompact k.hom hfin
  have hg_comp : (RoundIdeal.projFrameHom P_k lhd_k).comp g = k.hom :=
    RoundIdeal.projFrameHom_comp_factorHom k.isCompact k.hom hfin
  have hg_dense : FrameHom.IsDense g := by
    rw [FrameHom.isDense_iff]
    intro x hx
    have hx' : k.hom x = ⊥ := by
      rw [← hg_comp, FrameHom.comp_apply, hx, map_bot]
    exact FrameHom.IsDense.eq_bot (FrameHom.IsDenseEmbedding.isDense k.isDenseEmbedding) hx'
  have hg_le_iff : ∀ {a b : k.codomain}, g a ≤ g b ↔ a ≤ b :=
    FrameHom.le_iff_of_isDense_of_isCompact_of_isRegular hg_dense RoundIdeal.isCompactElement_top
  have hg_inj : Function.Injective g :=
    FrameHom.injective_of_isDense_of_isCompact_of_isRegular hg_dense RoundIdeal.isCompactElement_top
  have hg_principal : ∀ a : P_k,
      ∃ x : k.codomain, g x = RoundIdeal.principal lhd_k a := by
    intro a
    let U : Set k.codomain := {a' : k.codomain | a' ∈ B_kL ∧ k.hom a' ≤ (a : L)}
    refine ⟨sSup U, le_antisymm ?_ ?_⟩
    · rw [map_sSup, sSup_image]
      refine iSup₂_le fun a' ha'U c hc ↦ ?_
      rw [RoundIdeal.mem_principal_iff]
      obtain ⟨b, hba', hcb⟩ := (RoundIdeal.mem_factorHom_iff k.isCompact k.hom hfin a' c).mp hc
      have hba'_sup : Order.RatherBelow b (sSup ({a'} : Set k.codomain)) := by simpa using hba'
      rcases exists_finset_ratherBelow_chain_of_ratherBelow_sSup k.isCompact
          (P := B_kL.toSublattice) hBase (Set.singleton_subset_iff.mpr ha'U.1) hba'_sup with
        rfl | ⟨n, p, p', _, hchain, hbp, hpp', _⟩
      · have hcb_bot : (c : L) ≤ ⊥ := by simpa [map_bot] using hcb
        have hc_bot : c = ⊥ := Subtype.coe_injective (le_bot_iff.mp hcb_bot)
        rw [hc_bot]
        exact lhd_k.bot_left a
      · let q := Finset.univ.sup' Finset.univ_nonempty p
        let q' := Finset.univ.sup' Finset.univ_nonempty p'
        have hsup_eq : ∀ (r : Fin (n + 1) → B_kL.toSublattice),
            ((Finset.univ.sup' Finset.univ_nonempty r : B_kL.toSublattice) : k.codomain) =
              ⨆ i : Fin (n + 1), (r i : k.codomain) := fun r ↦ by
          refine le_antisymm ?_ (iSup_le fun i ↦ Subtype.coe_le_coe.mp
            (Finset.le_sup' r (Finset.mem_univ i)))
          classical
          have hle : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
              ((s.sup' hs r : B_kL.toSublattice) : k.codomain) ≤
                ⨆ i : Fin (n + 1), (r i : k.codomain) := by
            intro s hs
            induction hs using Finset.Nonempty.cons_induction with
            | singleton i => simpa using le_iSup (fun j ↦ (r j : k.codomain)) i
            | cons x s _ hs' ih =>
              rw [Finset.sup'_cons hs', Sublattice.coe_sup]
              exact sup_le (le_iSup (fun j ↦ (r j : k.codomain)) x) ih
          exact hle Finset.univ Finset.univ_nonempty
        have hq : (q : k.codomain) = ⨆ i, (p i : k.codomain) := hsup_eq p
        have hq' : (q' : k.codomain) = ⨆ i, (p' i : k.codomain) := hsup_eq p'
        have hq'_le : (q' : k.codomain) ≤ a' := by
          rw [hq']
          refine iSup_le fun i ↦ (hchain i).2.2.le.trans ?_
          rw [← Set.mem_singleton_iff.mp (hchain i).1]
        let r : P_k := ⟨k.hom q, SubpcdLattice.mem_familyClosure_of_apply ∅
          (fun _ : Unit ↦ (B_kL : Set k.codomain)) (fun _ ↦ k.hom) (i := ()) q.2⟩
        let r' : P_k := ⟨k.hom q', SubpcdLattice.mem_familyClosure_of_apply ∅
          (fun _ : Unit ↦ (B_kL : Set k.codomain)) (fun _ ↦ k.hom) (i := ()) q'.2⟩
        have hrr' : lhd_k r r' :=
          StrongInclusion.familyRel_le_ofFamily (fun _ ↦ k.isCompact) ∅
            (fun _ : Unit ↦ (B_kL : Set k.codomain)) (fun _ ↦ k.hom)
            (fun _ ↦ B_kL.isSublattice) (fun _ ↦ hBase) r r'
            ⟨(), q, q', q.2, q'.2, hq ▸ hq' ▸ hpp', rfl, rfl⟩
        have hcr : c ≤ r := Subtype.coe_le_coe.mp (hcb.trans (OrderHomClass.mono k.hom (hq ▸ hbp)))
        have hr'a : r' ≤ a := Subtype.coe_le_coe.mp
          ((OrderHomClass.mono k.hom hq'_le).trans ha'U.2)
        exact lhd_k.mono hcr hrr' hr'a
    · intro d hd
      rw [RoundIdeal.mem_principal_iff] at hd
      rw [singleMapStrongInclusion_iff k B_kL hBase] at hd
      obtain ⟨b', a', hb'B, ha'B, hb'a', hdb', ha'a⟩ := hd
      have ha'U : a' ∈ U := ⟨ha'B, ha'a⟩
      have hdga' : d ∈ g a' :=
        (RoundIdeal.mem_factorHom_iff k.isCompact k.hom hfin a' d).mpr ⟨b', hb'a', hdb'⟩
      exact OrderHomClass.mono g (le_sSup ha'U) hdga'
  have hg_surj : Function.Surjective g := by
    intro I
    let S : Set k.codomain := {x : k.codomain | g x ≤ I}
    refine ⟨sSup S, le_antisymm ?_ ?_⟩
    · rw [map_sSup]
      refine sSup_le ?_
      rintro _ ⟨x, hxS, rfl⟩
      exact hxS
    · have hbase_I := RoundIdeal.isSuplatticeBase_range_principal (lhd := lhd_k) I
      conv_lhs => rw [← hbase_I]
      refine sSup_le ?_
      rintro _ ⟨⟨a, rfl⟩, hpaI⟩
      obtain ⟨x, hx⟩ := hg_principal a
      have hxS : x ∈ S := by
        change g x ≤ I
        rw [hx]
        exact hpaI
      rw [← hx]
      exact OrderHomClass.mono g (le_sSup hxS)
  exact ⟨⟨Equiv.ofBijective g ⟨hg_inj, hg_surj⟩, fun {a b} ↦ hg_le_iff⟩,
    fun x ↦ DFunLike.congr_fun hg_comp x⟩

/-- Existential form of Theorem `\label{isom}` (lines 759--761): every compactification `k` of
`L` is equivalent to `(RoundIdeal P lhd, projFrameHom P lhd)` for some sub-pcd-lattice `P` of
`L` and compatible strong inclusion `lhd` on `P`. -/
theorem exists_compatible_roundIdeal_equiv (k : FrameCompactification L) :
    ∃ (P : SubpcdLattice L) (lhd : StrongInclusion P) (hcompat : P.IsCompatible lhd),
      Nonempty (k.Equiv (RoundIdeal.toFrameCompactification hcompat)) :=
  ⟨k.singleMapSubpcd ⊤, k.singleMapStrongInclusion ⊤ FormalTopology.isSuplatticeBase_univ,
    k.isCompatible_singleMap ⊤ FormalTopology.isSuplatticeBase_univ,
    ⟨k.isomRoundIdeal ⊤ FormalTopology.isSuplatticeBase_univ⟩⟩

/-- Extendability class `\mathcal{C}_k` (lines 599--600, 784--787): a frame homomorphism
`f : FrameHom M L` belongs to `k.Extendable` if `M` is compact and regular and the canonical
single-map strong inclusion on `k.singleMapSubpcd ⊤` is finer than `f⁻ × f⁻[≺]`. -/
def Extendable (k : FrameCompactification L) {M : Type u} [Order.Frame M]
    (f : FrameHom M L) : Prop :=
  IsCompactElement (⊤ : M) ∧ IsRegularFrame M ∧
    (k.singleMapStrongInclusion (⊤ : SubpcdLattice k.codomain)
      FormalTopology.isSuplatticeBase_univ).IsFiner f

/-- Definitional unfolding of `FrameCompactification.Extendable`. -/
theorem extendable_def (k : FrameCompactification L) {M : Type u} [Order.Frame M]
    (f : FrameHom M L) :
    k.Extendable f = (IsCompactElement (⊤ : M) ∧ IsRegularFrame M ∧
      (k.singleMapStrongInclusion (⊤ : SubpcdLattice k.codomain)
        FormalTopology.isSuplatticeBase_univ).IsFiner f) :=
  rfl

/-- Logical equivalence unfolding `FrameCompactification.Extendable`. -/
@[simp, grind =]
theorem extendable_iff (k : FrameCompactification L) {M : Type u} [Order.Frame M]
    (f : FrameHom M L) :
    k.Extendable f ↔ IsCompactElement (⊤ : M) ∧ IsRegularFrame M ∧
      (k.singleMapStrongInclusion (⊤ : SubpcdLattice k.codomain)
        FormalTopology.isSuplatticeBase_univ).IsFiner f :=
  Iff.rfl

private lemma isFiner_singleMap_of_isFiner {k : FrameCompactification L}
    {B₁ B₂ : SubpcdLattice k.codomain}
    (hBase₁ : FormalTopology.IsSuplatticeBase (B₁ : Set k.codomain))
    (hBase₂ : FormalTopology.IsSuplatticeBase (B₂ : Set k.codomain))
    {M : Type*} [Order.Frame M] {f : FrameHom M L}
    (hfin : (k.singleMapStrongInclusion B₁ hBase₁).IsFiner f) :
    (k.singleMapStrongInclusion B₂ hBase₂).IsFiner f := by
  rw [StrongInclusion.isFiner_iff] at hfin ⊢
  intro y x hyx
  obtain ⟨p, p', hfp, hpp', hp'f⟩ := hfin hyx
  rw [singleMapStrongInclusion_iff k B₁ hBase₁] at hpp'
  obtain ⟨b', a', _, _, hb'a', hpb', ha'p'⟩ := hpp'
  let U : Set k.codomain := {u : k.codomain | u ∈ B₂ ∧ u ≤ a'}
  have ha'U : a' = sSup U := (hBase₂ a').symm
  rcases exists_finset_ratherBelow_chain_of_ratherBelow_sSup k.isCompact
      (P := B₂.toSublattice) hBase₂ (U := U) (fun _ hu ↦ hu.1) (ha'U ▸ hb'a') with
    rfl | ⟨n, r, r', _, hchain, hbr, hrr', _⟩
  · refine ⟨⊥, ⊥, ?_, (k.singleMapStrongInclusion B₂ hBase₂).bot_bot, ?_⟩
    · calc f y ≤ (p : L) := hfp
        _ ≤ k.hom ⊥ := hpb'
        _ = ⊥ := map_bot k.hom
        _ = ((⊥ : k.singleMapSubpcd B₂) : L) := rfl
    · exact bot_le
  · let b := Finset.univ.sup' Finset.univ_nonempty r
    let a := Finset.univ.sup' Finset.univ_nonempty r'
    have hb : (b : k.codomain) = ⨆ i, (r i : k.codomain) := sublattice_coe_sup'_eq_iSup r
    have ha : (a : k.codomain) = ⨆ i, (r' i : k.codomain) := sublattice_coe_sup'_eq_iSup r'
    have ha_le : (a : k.codomain) ≤ a' := by
      rw [ha]
      exact iSup_le fun i ↦ (hchain i).2.2.le.trans (hchain i).1.2
    let q : k.singleMapSubpcd B₂ := ⟨k.hom b, SubpcdLattice.mem_familyClosure_of_apply ∅
      (fun _ : Unit ↦ (B₂ : Set k.codomain)) (fun _ ↦ k.hom) (i := ()) b.2⟩
    let q' : k.singleMapSubpcd B₂ := ⟨k.hom a, SubpcdLattice.mem_familyClosure_of_apply ∅
      (fun _ : Unit ↦ (B₂ : Set k.codomain)) (fun _ ↦ k.hom) (i := ()) a.2⟩
    refine ⟨q, q', ?_, ?_, ?_⟩
    · exact hfp.trans (hpb'.trans (OrderHomClass.mono k.hom (hb ▸ hbr)))
    · exact StrongInclusion.familyRel_le_ofFamily (fun _ ↦ k.isCompact) ∅
        (fun _ : Unit ↦ (B₂ : Set k.codomain)) (fun _ ↦ k.hom)
        (fun _ ↦ B₂.isSublattice) (fun _ ↦ hBase₂) q q'
        ⟨(), b, a, b.2, a.2, hb ▸ ha ▸ hrr', rfl, rfl⟩
    · exact ((OrderHomClass.mono k.hom ha_le).trans ha'p').trans hp'f

/-- Basis independence of `\mathcal{C}_k` (lines 784--787): `k.Extendable f` holds if and only
if `M` is compact and regular and `(k.singleMapStrongInclusion B_kL hBase).IsFiner f` for any
sub-pcd-lattice suplattice base `B_kL` of `k.codomain`. -/
theorem extendable_iff_of_subpcdLattice_base (k : FrameCompactification L)
    (B_kL : SubpcdLattice k.codomain)
    (hBase : FormalTopology.IsSuplatticeBase (B_kL : Set k.codomain))
    {M : Type u} [Order.Frame M] (f : FrameHom M L) :
    k.Extendable f ↔ IsCompactElement (⊤ : M) ∧ IsRegularFrame M ∧
      (k.singleMapStrongInclusion B_kL hBase).IsFiner f := by
  rw [extendable_iff]
  refine ⟨fun ⟨hc, hr, hfin⟩ ↦ ⟨hc, hr, isFiner_singleMap_of_isFiner _ hBase hfin⟩,
    fun ⟨hc, hr, hfin⟩ ↦ ⟨hc, hr, isFiner_singleMap_of_isFiner hBase _ hfin⟩⟩

end SingleMapAndIsom

/-! ### Part 6: Characterization of compactifications -/

section Characterization

variable {L : Type u} [Order.Frame L]

/-- Every compactification `k` belongs to its own extendable class `\mathcal{C}_k` (line 813). -/
theorem self_mem_extendable (k : FrameCompactification L) : k.Extendable k.hom := by
  rw [extendable_iff]
  refine ⟨k.isCompact, k.isRegular, ?_⟩
  rw [StrongInclusion.isFiner_iff]
  intro y x hyx
  let q : k.singleMapSubpcd ⊤ := ⟨k.hom y, SubpcdLattice.mem_familyClosure_of_apply ∅
    (fun _ : Unit ↦ ((⊤ : SubpcdLattice k.codomain) : Set k.codomain)) (fun _ ↦ k.hom)
    (i := ()) (SubpcdLattice.mem_top y)⟩
  let q' : k.singleMapSubpcd ⊤ := ⟨k.hom x, SubpcdLattice.mem_familyClosure_of_apply ∅
    (fun _ : Unit ↦ ((⊤ : SubpcdLattice k.codomain) : Set k.codomain)) (fun _ ↦ k.hom)
    (i := ()) (SubpcdLattice.mem_top x)⟩
  refine ⟨q, q', le_rfl, ?_, le_rfl⟩
  exact StrongInclusion.familyRel_le_ofFamily (fun _ ↦ k.isCompact) ∅
    (fun _ : Unit ↦ ((⊤ : SubpcdLattice k.codomain) : Set k.codomain)) (fun _ ↦ k.hom)
    (fun _ ↦ (⊤ : SubpcdLattice k.codomain).isSublattice)
    (fun _ ↦ FormalTopology.isSuplatticeBase_univ) q q'
    ⟨(), y, x, SubpcdLattice.mem_top y, SubpcdLattice.mem_top x, hyx, rfl, rfl⟩

/-- Corollary `\label{characterization}` (extension part, lines 809--811): every frame homomorphism
`f : FrameHom M L` satisfying `k.Extendable f` factors uniquely through `k.hom`. -/
theorem existsUnique_factor_of_extendable (k : FrameCompactification L) {M : Type u}
    [Order.Frame M] (f : FrameHom M L) (hf : k.Extendable f) :
    ∃! g : FrameHom M k.codomain, k.hom.comp g = f := by
  rw [extendable_iff] at hf
  rcases hf with ⟨hM_comp, hM_reg, hfin⟩
  obtain ⟨g₀, hg₀, _⟩ := RoundIdeal.existsUnique_factor_of_isFiner M hM_comp f hfin
  let e := (k.isomRoundIdeal ⊤ FormalTopology.isSuplatticeBase_univ).symm
  let g : FrameHom M k.codomain := e.toFrameHom.comp g₀
  have hg_comp : k.hom.comp g = f := by
    ext a
    calc k.hom (g a) = k.hom (e.toOrderIso (g₀ a)) := rfl
      _ = (RoundIdeal.toFrameCompactification
            (k.isCompatible_singleMap ⊤ FormalTopology.isSuplatticeBase_univ)).hom (g₀ a) :=
          e.comp_hom (g₀ a)
      _ = f a := DFunLike.congr_fun hg₀ a
  refine ⟨g, hg_comp, fun g' hg' ↦ ?_⟩
  exact FrameHom.eq_of_comp_eq_of_isDense_of_isRegular
    (FrameHom.IsDenseEmbedding.isDense k.isDenseEmbedding)
    (hg'.trans hg_comp.symm)

/-- Corollary `\label{characterization}` (minimality part, lines 810--814): `k` is the minimal
compactification of `L` extending every `f` in `k.Extendable`. -/
theorem le_of_forall_extendable (k k' : FrameCompactification L)
    (h : ∀ {M : Type u} [Order.Frame M] (f : FrameHom M L),
      k.Extendable f → ∃ g : FrameHom M k'.codomain, k'.hom.comp g = f) :
    k ≤ k' := by
  obtain ⟨g, hg⟩ := h k.hom k.self_mem_extendable
  exact le_iff.mpr ⟨⟨g, hg⟩⟩

/-- Order characterization of compactifications (lines 827--828):
`k₁ ≤ k₂ ↔ ∀ {M : Type u} [Order.Frame M] (f : FrameHom M L), k₁.Extendable f → k₂.Extendable f`. -/
theorem le_iff_extendable_subset (k₁ k₂ : FrameCompactification L) :
    k₁ ≤ k₂ ↔ ∀ {M : Type u} [Order.Frame M] (f : FrameHom M L),
      k₁.Extendable f → k₂.Extendable f := by
  refine ⟨fun hle {M} _ f hf ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨h⟩ := le_iff.mp hle
    rw [extendable_iff] at hf ⊢
    rcases hf with ⟨hM_comp, hM_reg, hfin⟩
    refine ⟨hM_comp, hM_reg, ?_⟩
    rw [StrongInclusion.isFiner_iff] at hfin ⊢
    intro y x hyx
    obtain ⟨p, p', hfp, hpp', hp'f⟩ := hfin hyx
    rw [singleMapStrongInclusion_iff k₁ ⊤ FormalTopology.isSuplatticeBase_univ] at hpp'
    obtain ⟨b, a, _, _, hba, hpb, hap'⟩ := hpp'
    let q : k₂.singleMapSubpcd ⊤ := ⟨k₂.hom (h b), SubpcdLattice.mem_familyClosure_of_apply ∅
      (fun _ : Unit ↦ ((⊤ : SubpcdLattice k₂.codomain) : Set k₂.codomain)) (fun _ ↦ k₂.hom)
      (i := ()) (SubpcdLattice.mem_top (h b))⟩
    let q' : k₂.singleMapSubpcd ⊤ := ⟨k₂.hom (h a), SubpcdLattice.mem_familyClosure_of_apply ∅
      (fun _ : Unit ↦ ((⊤ : SubpcdLattice k₂.codomain) : Set k₂.codomain)) (fun _ ↦ k₂.hom)
      (i := ()) (SubpcdLattice.mem_top (h a))⟩
    have hqb : (q : L) = k₁.hom b := h.comp_hom_apply b
    have hqa : (q' : L) = k₁.hom a := h.comp_hom_apply a
    refine ⟨q, q', hfp.trans (hpb.trans hqb.symm.le), ?_, hqa.le.trans (hap'.trans hp'f)⟩
    exact StrongInclusion.familyRel_le_ofFamily (fun _ ↦ k₂.isCompact) ∅
      (fun _ : Unit ↦ ((⊤ : SubpcdLattice k₂.codomain) : Set k₂.codomain)) (fun _ ↦ k₂.hom)
      (fun _ ↦ (⊤ : SubpcdLattice k₂.codomain).isSublattice)
      (fun _ ↦ FormalTopology.isSuplatticeBase_univ) q q'
      ⟨(), h b, h a, SubpcdLattice.mem_top _, SubpcdLattice.mem_top _,
        FrameHom.ratherBelow_map h.toFun hba, rfl, rfl⟩
  · obtain ⟨g, hg, _⟩ :=
      k₂.existsUnique_factor_of_extendable k₁.hom (hsub k₁.hom k₁.self_mem_extendable)
    exact le_iff.mpr ⟨⟨g, hg⟩⟩

end Characterization

end FrameCompactification

/-! ### Part 7: Nontrivial positive and sharpness witnesses -/

section CompactificationWitnesses

/-- Positive witness on `Bool`: `FrameCompactification.id Bool` extends every compact-regular
homomorphism in its extendable class (for example `FrameHom.id Bool` and `Prod.fst` from
`Bool × Bool`), and satisfies the order equivalence `le_iff_extendable_subset` with the round-ideal
compactification of `Bool`. -/
theorem bool_compactification_witness :
    let kId : FrameCompactification Bool :=
      FrameCompactification.id Bool (IsCompactElement.of_wellFoundedGT (⊤ : Bool))
    let kR : FrameCompactification Bool :=
      RoundIdeal.toFrameCompactification bool_compatible_and_roundIdeal_iso.1
    let fstHom : FrameHom (Bool × Bool) Bool :=
      { toFun := Prod.fst
        map_inf' := fun _ _ ↦ rfl
        map_top' := rfl
        map_sSup' := fun s ↦ le_antisymm
          ((sSup_le fun p hp ↦
            ⟨le_sSup (α := Bool) ⟨p, hp, rfl⟩, le_top⟩ :
              sSup s ≤ (sSup (Prod.fst '' s), true)).1)
          (sSup_le fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ ((le_sSup hp).1 : p.1 ≤ (sSup s).1)) }
    kId.Extendable fstHom ∧
      (∃! g : FrameHom (Bool × Bool) kId.codomain, kId.hom.comp g = fstHom) ∧
      (kId ≤ kR ∧ kR ≤ kId) ∧
      (kId ≤ kR ↔ ∀ {M : Type} [Order.Frame M] (f : FrameHom M Bool),
        kId.Extendable f → kR.Extendable f) := by
  intro kId kR fstHom
  have hcomp_prod : IsCompactElement (⊤ : Bool × Bool) :=
    IsCompactElement.of_wellFoundedGT (⊤ : Bool × Bool)
  have hfst_ext : kId.Extendable fstHom := by
    rw [FrameCompactification.extendable_iff]
    refine ⟨hcomp_prod, inferInstance, ?_⟩
    rw [StrongInclusion.isFiner_iff]
    intro y x hyx
    let q : kId.singleMapSubpcd ⊤ := ⟨fstHom y, SubpcdLattice.mem_familyClosure_of_apply ∅
      (fun _ : Unit ↦ ((⊤ : SubpcdLattice kId.codomain) : Set kId.codomain))
      (fun _ ↦ kId.hom) (i := ()) (SubpcdLattice.mem_top _)⟩
    let q' : kId.singleMapSubpcd ⊤ := ⟨fstHom x, SubpcdLattice.mem_familyClosure_of_apply ∅
      (fun _ : Unit ↦ ((⊤ : SubpcdLattice kId.codomain) : Set kId.codomain))
      (fun _ ↦ kId.hom) (i := ()) (SubpcdLattice.mem_top _)⟩
    refine ⟨q, q', le_rfl, ?_, le_rfl⟩
    exact StrongInclusion.familyRel_le_ofFamily (fun _ ↦ kId.isCompact) ∅
      (fun _ : Unit ↦ ((⊤ : SubpcdLattice kId.codomain) : Set kId.codomain)) (fun _ ↦ kId.hom)
      (fun _ ↦ (⊤ : SubpcdLattice kId.codomain).isSublattice)
      (fun _ ↦ FormalTopology.isSuplatticeBase_univ) q q'
      ⟨(), fstHom y, fstHom x, SubpcdLattice.mem_top _, SubpcdLattice.mem_top _,
        FrameHom.ratherBelow_map fstHom hyx, rfl, rfl⟩
  have hfac := kId.existsUnique_factor_of_extendable fstHom hfst_ext
  have heq_idR : kId ≤ kR ∧ kR ≤ kId := by
    let iniHom : FrameHom Bool kR.codomain :=
      { toFun := fun b ↦ if b then ⊤ else ⊥
        map_inf' := fun a b ↦ by cases a <;> cases b <;> simp
        map_top' := rfl
        map_sSup' := fun s ↦ by
          refine le_antisymm ?_ (sSup_le ?_)
          · by_cases ht : true ∈ s
            · exact le_top.trans (le_sSup ⟨true, ht, rfl⟩)
            · have hs_sub : ∀ x ∈ s, x = false := fun x hx ↦
                Bool.eq_false_iff.mpr fun hxt ↦ ht (hxt ▸ hx)
              have hs_bot : sSup s = false := le_bot_iff.mp (sSup_le fun x hx ↦ (hs_sub x hx).le)
              rw [hs_bot]
              exact bot_le
          · rintro _ ⟨b, hb, rfl⟩
            cases b
            · exact bot_le
            · have hs_top : sSup s = true := top_unique (le_sSup hb)
              rw [hs_top] }
    have hcomp_ini : kR.hom.comp iniHom = kId.hom := by
      ext b
      cases b
      · exact map_bot kR.hom
      · exact map_top kR.hom
    have hcomp_id : kId.hom.comp kR.hom = kR.hom := FrameHom.id_comp kR.hom
    exact ⟨FrameCompactification.le_iff.mpr ⟨⟨iniHom, hcomp_ini⟩⟩,
      FrameCompactification.le_iff.mpr ⟨⟨kR.hom, hcomp_id⟩⟩⟩
  exact ⟨hfst_ext, hfac, heq_idR, FrameCompactification.le_iff_extendable_subset kId kR⟩

/-- Positive non-Boolean witness on `TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)`: the identity
compactification `kI01` is genuinely non-Boolean, satisfies `kI01.self_mem_extendable`, and is
equivalent via `isomRoundIdeal` to its round-ideal compactification. -/
theorem opens_Icc_real_compactification_witness :
    let X := Set.Icc (0 : ℝ) 1
    let hcr := isRegularFrame_and_isCompactElement_top_opens_Icc_real
    let kI01 : FrameCompactification (TopologicalSpace.Opens X) :=
      @FrameCompactification.id (TopologicalSpace.Opens X) _ hcr.1 hcr.2
    (∃ U : TopologicalSpace.Opens X, U ⊔ Uᶜ ≠ ⊤) ∧
      kI01.Extendable kI01.hom ∧
      Nonempty (kI01.Equiv (RoundIdeal.toFrameCompactification
        (kI01.isCompatible_singleMap ⊤ FormalTopology.isSuplatticeBase_univ))) := by
  intro X hcr kI01
  let U : TopologicalSpace.Opens X :=
    ⟨{x : X | (x : ℝ) < 1 / 2}, isOpen_Iio.preimage continuous_subtype_val⟩
  have hnonbool : U ⊔ Uᶜ ≠ ⊤ := by
    intro htop
    have hx : (⟨1 / 2, by norm_num, by norm_num⟩ : X) ∈ U ⊔ Uᶜ := htop ▸ trivial
    rcases hx with hxU | hxUc
    · change (1 / 2 : ℝ) < 1 / 2 at hxU
      exact lt_irrefl _ hxU
    · have hdisj : Uᶜ ⊓ U = ⊥ := compl_inf_eq_bot
      have hxV : (⟨1 / 2, by norm_num, by norm_num⟩ : X) ∈ ((Uᶜ : TopologicalSpace.Opens X) :
          Set X) := hxUc
      obtain ⟨W, hWo, hVW⟩ := isOpen_induced_iff.mp (Uᶜ : TopologicalSpace.Opens X).isOpen
      have h12W : (1 / 2 : ℝ) ∈ W := by rw [← hVW] at hxV; exact hxV
      obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hWo.mem_nhds h12W)
      let y : ℝ := (max l 0 + 1 / 2) / 2
      have hyl : l < y := by
        have hlt : max l 0 < 1 / 2 := max_lt hlu.1 (by norm_num)
        dsimp [y]
        linarith [le_max_left l 0]
      have hy0 : 0 ≤ y := by dsimp [y]; linarith [le_max_right l 0]
      have hy12 : y < 1 / 2 := by
        have hlt : max l 0 < 1 / 2 := max_lt hlu.1 (by norm_num)
        dsimp [y]
        linarith
      have hy1 : y ≤ 1 := by linarith
      let y' : X := ⟨y, hy0, hy1⟩
      have hy'V : y' ∈ (Uᶜ : TopologicalSpace.Opens X) := by
        change y' ∈ ((Uᶜ : TopologicalSpace.Opens X) : Set X)
        rw [← hVW]
        exact hsub ⟨hyl, hy12.trans hlu.2⟩
      have hy'U : y' ∈ U := hy12
      have hy'bot : y' ∈ (⊥ : TopologicalSpace.Opens X) := hdisj ▸ ⟨hy'V, hy'U⟩
      exact hy'bot
  exact ⟨⟨U, hnonbool⟩, kI01.self_mem_extendable,
    ⟨kI01.isomRoundIdeal ⊤ FormalTopology.isSuplatticeBase_univ⟩⟩

/-- Negative sharpness witness on `Fin 3`: the non-strongly-regular frame `Fin 3` admits no
compact regular compactification (`IsEmpty (FrameCompactification (Fin 3))`), by hereditary
strong regularity (`FrameCompactification.exists_isStronglyRegular`) and
`not_isStronglyRegular_of_isSuplatticeBase_fin_three`. -/
theorem isEmpty_frameCompactification_fin_three : IsEmpty (FrameCompactification (Fin 3)) :=
  ⟨fun k ↦
    let ⟨_, hB_base, hsr⟩ := k.exists_isStronglyRegular
    not_isStronglyRegular_of_isSuplatticeBase_fin_three hB_base hsr⟩

end CompactificationWitnesses

end Order
end Papers.arxiv_2105_07457

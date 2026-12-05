module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Mohua Banerjee,
   "Topological Representation of Double Boolean Algebras", arXiv:2103.11387,
   https://arxiv.org/abs/2103.11387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.ObjectOrientedConcept
public import PaperLib.Order.DoubleBooleanAlgebra.PrimeIdeal
public import Mathlib.Order.Atoms

public import Mathlib.Data.Set.Finite.Basic

/-!
# Classical Representation Results for Double Boolean Algebras

Formalization of Section 2.5 (`Representation results`) of Prosenjit Howlader and Mohua Banerjee,
*Topological Representation of Double Boolean Algebras* (`arXiv:2103.11387`, `2021-03-21`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_11387.standardProtoconceptHom`,
  `standardProtoconceptHom_isQuasiInjective`: Wille's quasi-embedding
  $x \mapsto (F_x, I_x)$ of an arbitrary double Boolean algebra $\mathbf{D}$ into
  $\underline{\mathfrak{P}}(\mathbb{K}(\mathbf{D}))$.
- `standardOOProtoconceptHom`, `standardOOProtoconceptHom_isQuasiInjective`: Howlader–Banerjee's
  quasi-embedding $x \mapsto (F_{\neg x}, I_x)$ of $\mathbf{D}$ into
  $\underline{\mathfrak{R}}(\mathbb{K}^c(\mathbf{D}))$.
- `atomCoatomRel`, `complAtomCoatomRel`, `principalAtomFilter`, `principalCoatomIdeal`,
  `primaryFilterEquivAtom`, `primaryIdealEquivCoatom`: the atom-coatom context
  $\mathbb{K}_{\mathcal{AC}}$ and its complement $\mathbb{K}^c_{\mathcal{AC}}$, together with the
  bijections between primary filters (resp. primary ideals) of a finite dBa and atoms of
  $\mathbf{D}_\sqcap$ (resp. coatoms of $\mathbf{D}_\sqcup$).
- `finiteProtoconceptHom`, `finiteProtoconceptHom_isQuasiInjective`, `finitePureIsoSemiconcept`:
  Wille's finite representation theorem — quasi-embedding of a finite dBa into
  $\underline{\mathfrak{P}}(\mathbb{K}_{\mathcal{AC}})$ and isomorphism
  $\mathbf{D}_p \cong \underline{\mathfrak{H}}(\mathbb{K}_{\mathcal{AC}})$.
- `finiteOOProtoconceptHom`, `finiteOOProtoconceptHom_isQuasiInjective`,
  `finitePureIsoOOSemiconcept`: object-oriented finite representation corollary — quasi-embedding
  into $\underline{\mathfrak{R}}(\mathbb{K}^c_{\mathcal{AC}})$ and isomorphism
  $\mathbf{D}_p \cong \mathcal{S}(\mathbb{K}^c_{\mathcal{AC}})$.
- `pureSemiconceptHom`, `pureSemiconceptHom_injective`: Balbiani's embedding
  $x \mapsto (F_x, I_x)$ of a pure dBa into $\underline{\mathfrak{H}}(\mathbb{K}(\mathbf{D}))$.
- `pureOOSemiconceptHom`, `pureOOSemiconceptHom_injective`: Howlader–Banerjee's embedding
  $x \mapsto (F_{\neg x}, I_x)$ of a pure dBa into $\mathcal{S}(\mathbb{K}^c(\mathbf{D}))$.

## Source correspondence

- `main.tex` (`arXiv:2103.11387`, `2021-03-21`), §2.5:
  - `Theorem \ref{protoembedding}`: `standardProtoconceptHom`,
    `standardProtoconceptHom_isQuasiInjective`.
  - `Theorem \ref{object-proto}`: `standardOOProtoconceptHom`,
    `standardOOProtoconceptHom_isQuasiInjective`.
  - Finite primary filter/ideal characterization: `primaryFilterEquivAtom`,
    `primaryIdealEquivCoatom`, `exists_atom_eq_primaryFilter`, `exists_coatom_eq_primaryIdeal`.
  - `Theorem \ref{finite cas rep}`: `atomCoatomRel`, `finiteProtoconceptHom`,
    `finiteProtoconceptHom_isQuasiInjective`, `finitePureIsoSemiconcept`.
  - `Corollary \ref{finite rep object}`: `complAtomCoatomRel`, `finiteOOProtoconceptHom`,
    `finiteOOProtoconceptHom_isQuasiInjective`, `finitePureIsoOOSemiconcept`.
  - `Theorem \ref{semiconceptembedding}`: `pureSemiconceptHom`, `pureSemiconceptHom_injective`.
  - `Theorem \ref{representation pdba}`: `pureOOSemiconceptHom`,
    `pureOOSemiconceptHom_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11387

open Set Function Order Concept
open Order.DoubleBooleanAlgebra (PrimaryFilter PrimaryIdeal standardRel complStandardRel
  InfSubalgebra SupSubalgebra PureSubalgebra IsPure toInfSubalgebra toSupSubalgebra)
open scoped Order.DoubleBooleanAlgebra

/-! ### Standard protoconcept and object-oriented protoconcept representations -/

section StandardRepresentation

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Order separation in `InfSubalgebra D` via primary-filter basic sets:
$x_\sqcap \le y_\sqcap \iff F_x \subseteq F_y$. -/
theorem toInfSubalgebra_le_iff_basicSet_subset (x y : D) :
    toInfSubalgebra x ≤ toInfSubalgebra y ↔
      PrimaryFilter.basicSet x ⊆ PrimaryFilter.basicSet y := by
  constructor
  · intro h F hx
    have hxy : x ⊓ x ⊑ y ⊓ y := (DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE _ _).mp h
    exact F.mem_of_dbaLE (DoubleBooleanAlgebra.dbaLE_trans hxy
      (DoubleBooleanAlgebra.inf_dbaLE_left y y)) (F.infPart_mem_iff.mpr hx)
  · intro h
    by_contra hle
    let a : InfSubalgebra D := toInfSubalgebra x
    let b : InfSubalgebra D := toInfSubalgebra y
    have hne : a ⊓ bᶜ ≠ ⊥ := fun hbot ↦ hle <| by
      calc a = a ⊓ (b ⊔ bᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
        _ = (a ⊓ b) ⊔ (a ⊓ bᶜ) := inf_sup_left a b bᶜ
        _ = a ⊓ b := by rw [hbot, sup_bot_eq]
        _ ≤ b := inf_le_right
    have hprop : (DoubleBooleanAlgebra.Filter.generate {(a ⊓ bᶜ).1}).IsProper := by
      rw [DoubleBooleanAlgebra.Filter.isProper_iff_bot_notMem]
      intro hbot
      have hle' : (a ⊓ bᶜ).1 ⊓ (a ⊓ bᶜ).1 ⊑ (⊥ : D) :=
        (Set.ext_iff.mp (DoubleBooleanAlgebra.Filter.generate_singleton (a ⊓ bᶜ).1) ⊥).mp hbot
      rw [(a ⊓ bᶜ).2] at hle'
      have hle_bot : a ⊓ bᶜ ≤ (⊥ : InfSubalgebra D) :=
        (DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE _ _).mpr hle'
      exact hne (le_bot_iff.mp hle_bot)
    obtain ⟨G, hG⟩ := hprop.exists_le_primaryFilter
    have hmem : (a ⊓ bᶜ).1 ∈ G :=
      hG (DoubleBooleanAlgebra.Filter.subset_generate _ (Set.mem_singleton _))
    have hcoe : (a ⊓ bᶜ).1 = x ⊓ DoubleBooleanAlgebra.neg y := by
      simp only [a, b, DoubleBooleanAlgebra.InfSubalgebra.coe_inf,
        DoubleBooleanAlgebra.InfSubalgebra.coe_compl, DoubleBooleanAlgebra.toInfSubalgebra_coe,
        DoubleBooleanAlgebra.neg_inf_self, DoubleBooleanAlgebra.inf_self_inf]
    rw [hcoe, PrimaryFilter.inf_mem_iff] at hmem
    exact (G.neg_mem_iff.mp hmem.2) (h hmem.1)

/-- Order separation in `SupSubalgebra D` via primary-ideal basic sets:
$x_\sqcup \le y_\sqcup \iff I_y \subseteq I_x$. -/
theorem toSupSubalgebra_le_iff_basicSet_subset (x y : D) :
    toSupSubalgebra x ≤ toSupSubalgebra y ↔
      PrimaryIdeal.basicSet y ⊆ PrimaryIdeal.basicSet x := by
  constructor
  · intro h I hy
    have hxy : x ⊔ x ⊑ y ⊔ y := (DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE _ _).mp h
    exact I.mem_of_dbaLE (DoubleBooleanAlgebra.dbaLE_trans
      (DoubleBooleanAlgebra.dbaLE_sup_left x x) hxy) (I.supPart_mem_iff.mpr hy)
  · intro h
    by_contra hle
    let a : SupSubalgebra D := toSupSubalgebra x
    let b : SupSubalgebra D := toSupSubalgebra y
    have hne : b ⊔ aᶜ ≠ ⊤ := fun htop ↦ hle <| by
      calc a = a ⊓ (b ⊔ aᶜ) := by rw [htop, inf_top_eq]
        _ = (a ⊓ b) ⊔ (a ⊓ aᶜ) := inf_sup_left a b aᶜ
        _ = a ⊓ b := by rw [inf_compl_eq_bot, sup_bot_eq]
        _ ≤ b := inf_le_right
    have hprop : (DoubleBooleanAlgebra.Ideal.generate {(b ⊔ aᶜ).1}).IsProper := by
      rw [DoubleBooleanAlgebra.Ideal.isProper_iff_top_notMem]
      intro htop
      have hle' : (⊤ : D) ⊑ (b ⊔ aᶜ).1 ⊔ (b ⊔ aᶜ).1 :=
        (Set.ext_iff.mp (DoubleBooleanAlgebra.Ideal.generate_singleton (b ⊔ aᶜ).1) ⊤).mp htop
      rw [(b ⊔ aᶜ).2] at hle'
      have htop_le : (⊤ : SupSubalgebra D) ≤ b ⊔ aᶜ :=
        (DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE _ _).mpr hle'
      exact hne (top_le_iff.mp htop_le)
    obtain ⟨J, hJ⟩ := hprop.exists_le_primaryIdeal
    have hmem : (b ⊔ aᶜ).1 ∈ J :=
      hJ (DoubleBooleanAlgebra.Ideal.subset_generate _ (Set.mem_singleton _))
    have hcoe : (b ⊔ aᶜ).1 = y ⊔ DoubleBooleanAlgebra.opp x := by
      simp only [a, b, DoubleBooleanAlgebra.SupSubalgebra.coe_sup,
        DoubleBooleanAlgebra.SupSubalgebra.coe_compl, DoubleBooleanAlgebra.toSupSubalgebra_coe,
        DoubleBooleanAlgebra.opp_sup_self, DoubleBooleanAlgebra.sup_self_sup]
    rw [hcoe, PrimaryIdeal.sup_mem_iff] at hmem
    exact (J.opp_mem_iff.mp hmem.2) (h hmem.1)

/-- Wille's quasi-order characterized via primary-filter and primary-ideal basic sets:
$x \sqsubseteq y \iff F_x \subseteq F_y \land I_y \subseteq I_x$. -/
theorem dbaLE_iff_basicSet_subset (x y : D) :
    x ⊑ y ↔
      PrimaryFilter.basicSet x ⊆ PrimaryFilter.basicSet y ∧
      PrimaryIdeal.basicSet y ⊆ PrimaryIdeal.basicSet x := by
  rw [DoubleBooleanAlgebra.dbaLE_iff_infPart_and_supPart,
    toInfSubalgebra_le_iff_basicSet_subset, toSupSubalgebra_le_iff_basicSet_subset]

/-- Wille's standard protoconcept representation homomorphism
$h : \mathbf{D} \to \underline{\mathfrak{P}}(\mathbb{K}(\mathbf{D}))$ sending
$x \mapsto (F_x, I_x)$. -/
def standardProtoconceptHom :
    DoubleBooleanHom D (Protoconcept (PrimaryFilter D) (PrimaryIdeal D) standardRel) where
  toFun x :=
    { extent := PrimaryFilter.basicSet x
      intent := PrimaryIdeal.basicSet x
      lowerPolar_upperPolar_extent := by
        rw [PrimaryFilter.upperPolar_basicSet, PrimaryIdeal.lowerPolar_basicSet,
          PrimaryIdeal.lowerPolar_basicSet, DoubleBooleanAlgebra.sup_self_idem,
          PrimaryFilter.basicSet_infPart, DoubleBooleanAlgebra.inf_self_sup_self] }
  map_inf' x y := Protoconcept.ext (PrimaryFilter.basicSet_inter_inf x y).symm <| by
    dsimp only [Protoconcept.inf_intent]
    rw [PrimaryFilter.basicSet_inter_inf, PrimaryFilter.upperPolar_basicSet,
      DoubleBooleanAlgebra.inf_idem_inf, PrimaryIdeal.basicSet_supPart]
  map_sup' x y := Protoconcept.ext
    (by
      dsimp only [Protoconcept.sup_extent]
      rw [PrimaryIdeal.basicSet_inter_sup, PrimaryIdeal.lowerPolar_basicSet,
        DoubleBooleanAlgebra.sup_idem_sup, PrimaryFilter.basicSet_infPart])
    (PrimaryIdeal.basicSet_inter_sup x y).symm
  map_neg' x := Protoconcept.ext (PrimaryFilter.basicSet_compl x).symm <| by
    dsimp only [Protoconcept.neg_intent]
    rw [PrimaryFilter.basicSet_compl, PrimaryFilter.upperPolar_basicSet,
      DoubleBooleanAlgebra.neg_inf_neg_self, PrimaryIdeal.basicSet_supPart]
  map_opp' x := Protoconcept.ext
    (by
      dsimp only [Protoconcept.opp_extent]
      rw [PrimaryIdeal.basicSet_compl, PrimaryIdeal.lowerPolar_basicSet,
        DoubleBooleanAlgebra.opp_sup_opp_self, PrimaryFilter.basicSet_infPart])
    (PrimaryIdeal.basicSet_compl x).symm
  map_top' := Protoconcept.ext PrimaryFilter.basicSet_top PrimaryIdeal.basicSet_top
  map_bot' := Protoconcept.ext PrimaryFilter.basicSet_bot PrimaryIdeal.basicSet_bot

@[simp, grind =] theorem standardProtoconceptHom_apply_extent (x : D) :
    (standardProtoconceptHom x).extent = PrimaryFilter.basicSet x := rfl

@[simp, grind =] theorem standardProtoconceptHom_apply_intent (x : D) :
    (standardProtoconceptHom x).intent = PrimaryIdeal.basicSet x := rfl

/-- Wille's protoconcept representation theorem: `standardProtoconceptHom` is a quasi-injective
dBa homomorphism from `D` to $\underline{\mathfrak{P}}(\mathbb{K}(\mathbf{D}))$. -/
theorem standardProtoconceptHom_isQuasiInjective :
    (standardProtoconceptHom (D := D)).IsQuasiInjective := fun x y ↦ by
  rw [Protoconcept.dbaLE_iff, standardProtoconceptHom_apply_extent,
    standardProtoconceptHom_apply_extent, standardProtoconceptHom_apply_intent,
    standardProtoconceptHom_apply_intent, dbaLE_iff_basicSet_subset]

/-- Canonical isomorphism between classical protoconcepts of `standardRel` and object-oriented
protoconcepts of `complStandardRel`. -/
private def standardProtoIsoOO :
    DoubleBooleanIso
      (Protoconcept (PrimaryFilter D) (PrimaryIdeal D) standardRel)
      (ObjOrientedProtoconcept (PrimaryFilter D) (PrimaryIdeal D) complStandardRel) :=
  Protoconcept.isoObjOrientedProtoconceptCompl.trans <|
    ObjOrientedProtoconcept.isoOfContextIso (Equiv.refl _) (Equiv.refl _)
      (fun F I ↦ (DoubleBooleanAlgebra.complStandardRel_iff_not_standardRel F I).symm)

private theorem standardProtoIsoOO_apply_standardProtoconceptHom (x : D) :
    (standardProtoIsoOO (standardProtoconceptHom x)).extent =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) ∧
    (standardProtoIsoOO (standardProtoconceptHom x)).intent = PrimaryIdeal.basicSet x := by
  refine ⟨?_, ?_⟩
  · change id '' (PrimaryFilter.basicSet x)ᶜ = _
    rw [image_id, PrimaryFilter.basicSet_compl]
  · change id '' PrimaryIdeal.basicSet x = _
    rw [image_id]

/-- Howlader–Banerjee's object-oriented protoconcept representation homomorphism
$h : \mathbf{D} \to \underline{\mathfrak{R}}(\mathbb{K}^c(\mathbf{D}))$ sending
$x \mapsto (F_{\neg x}, I_x)$. -/
def standardOOProtoconceptHom :
    DoubleBooleanHom D
      (ObjOrientedProtoconcept (PrimaryFilter D) (PrimaryIdeal D) complStandardRel) where
  toFun x :=
    { extent := PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x)
      intent := PrimaryIdeal.basicSet x
      propPos_objNec_extent := by
        have h := (standardProtoIsoOO (standardProtoconceptHom x)).propPos_objNec_extent
        have ⟨he, hi⟩ := standardProtoIsoOO_apply_standardProtoconceptHom x
        rwa [he, hi] at h }
  map_inf' x y := by
    have h : ∀ z : D,
        (⟨PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg z), PrimaryIdeal.basicSet z,
          by
            have h' := (standardProtoIsoOO (standardProtoconceptHom z)).propPos_objNec_extent
            have ⟨he, hi⟩ := standardProtoIsoOO_apply_standardProtoconceptHom z
            rwa [he, hi] at h'⟩ :
          ObjOrientedProtoconcept (PrimaryFilter D) (PrimaryIdeal D) complStandardRel) =
        standardProtoIsoOO (standardProtoconceptHom z) := fun z ↦
      ObjOrientedProtoconcept.ext (standardProtoIsoOO_apply_standardProtoconceptHom z).1.symm
        (standardProtoIsoOO_apply_standardProtoconceptHom z).2.symm
    rw [h (x ⊓ y), h x, h y, DoubleBooleanHom.map_inf, DoubleBooleanIso.map_inf]
  map_sup' x y := by
    have h : ∀ z : D,
        (⟨PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg z), PrimaryIdeal.basicSet z,
          by
            have h' := (standardProtoIsoOO (standardProtoconceptHom z)).propPos_objNec_extent
            have ⟨he, hi⟩ := standardProtoIsoOO_apply_standardProtoconceptHom z
            rwa [he, hi] at h'⟩ :
          ObjOrientedProtoconcept (PrimaryFilter D) (PrimaryIdeal D) complStandardRel) =
        standardProtoIsoOO (standardProtoconceptHom z) := fun z ↦
      ObjOrientedProtoconcept.ext (standardProtoIsoOO_apply_standardProtoconceptHom z).1.symm
        (standardProtoIsoOO_apply_standardProtoconceptHom z).2.symm
    rw [h (x ⊔ y), h x, h y, DoubleBooleanHom.map_sup, DoubleBooleanIso.map_sup]
  map_neg' x := by
    have h : ∀ z : D,
        (⟨PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg z), PrimaryIdeal.basicSet z,
          by
            have h' := (standardProtoIsoOO (standardProtoconceptHom z)).propPos_objNec_extent
            have ⟨he, hi⟩ := standardProtoIsoOO_apply_standardProtoconceptHom z
            rwa [he, hi] at h'⟩ :
          ObjOrientedProtoconcept (PrimaryFilter D) (PrimaryIdeal D) complStandardRel) =
        standardProtoIsoOO (standardProtoconceptHom z) := fun z ↦
      ObjOrientedProtoconcept.ext (standardProtoIsoOO_apply_standardProtoconceptHom z).1.symm
        (standardProtoIsoOO_apply_standardProtoconceptHom z).2.symm
    rw [h (DoubleBooleanAlgebra.neg x), h x, DoubleBooleanHom.map_neg, DoubleBooleanIso.map_neg]
  map_opp' x := by
    have h : ∀ z : D,
        (⟨PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg z), PrimaryIdeal.basicSet z,
          by
            have h' := (standardProtoIsoOO (standardProtoconceptHom z)).propPos_objNec_extent
            have ⟨he, hi⟩ := standardProtoIsoOO_apply_standardProtoconceptHom z
            rwa [he, hi] at h'⟩ :
          ObjOrientedProtoconcept (PrimaryFilter D) (PrimaryIdeal D) complStandardRel) =
        standardProtoIsoOO (standardProtoconceptHom z) := fun z ↦
      ObjOrientedProtoconcept.ext (standardProtoIsoOO_apply_standardProtoconceptHom z).1.symm
        (standardProtoIsoOO_apply_standardProtoconceptHom z).2.symm
    rw [h (DoubleBooleanAlgebra.opp x), h x, DoubleBooleanHom.map_opp, DoubleBooleanIso.map_opp]
  map_top' := by
    refine ObjOrientedProtoconcept.ext ?_ PrimaryIdeal.basicSet_top
    change PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg ⊤) = ∅
    rw [DoubleBooleanAlgebra.neg_top, PrimaryFilter.basicSet_bot]
  map_bot' :=
    ObjOrientedProtoconcept.ext PrimaryFilter.basicSet_neg_bot PrimaryIdeal.basicSet_bot

@[simp, grind =] theorem standardOOProtoconceptHom_apply_extent (x : D) :
    (standardOOProtoconceptHom x).extent =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) := rfl

@[simp, grind =] theorem standardOOProtoconceptHom_apply_intent (x : D) :
    (standardOOProtoconceptHom x).intent = PrimaryIdeal.basicSet x := rfl

/-- Factorization of `standardOOProtoconceptHom` through `standardProtoconceptHom`. -/
private theorem standardOOProtoconceptHom_eq_iso_apply (x : D) :
    standardOOProtoconceptHom x = standardProtoIsoOO (standardProtoconceptHom x) :=
  ObjOrientedProtoconcept.ext (standardProtoIsoOO_apply_standardProtoconceptHom x).1.symm
    (standardProtoIsoOO_apply_standardProtoconceptHom x).2.symm

/-- Howlader–Banerjee's object-oriented protoconcept representation theorem:
`standardOOProtoconceptHom` is a quasi-injective dBa homomorphism from `D` to
$\underline{\mathfrak{R}}(\mathbb{K}^c(\mathbf{D}))$. -/
theorem standardOOProtoconceptHom_isQuasiInjective :
    (standardOOProtoconceptHom (D := D)).IsQuasiInjective := fun x y ↦ by
  rw [standardOOProtoconceptHom_eq_iso_apply x, standardOOProtoconceptHom_eq_iso_apply y,
    DoubleBooleanIso.map_dbaLE_iff]
  exact standardProtoconceptHom_isQuasiInjective x y

end StandardRepresentation

/-! ### Finite double Boolean algebras: atoms, coatoms, and representation -/

section FiniteRepresentation

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Incidence relation of the atom-coatom context
$\mathbb{K}_{\mathcal{AC}} = (\mathcal{A}(\mathbf{D}_\sqcap), \mathcal{C}(\mathbf{D}_\sqcup),
\sqsubseteq)$: $a \mathrel{R} b \iff a \sqsubseteq b$. -/
def atomCoatomRel :
    { a : InfSubalgebra D // IsAtom a } → { b : SupSubalgebra D // IsCoatom b } → Prop :=
  fun a b ↦ a.1.1 ⊑ b.1.1

theorem atomCoatomRel_def :
    (atomCoatomRel (D := D)) = fun a b ↦ a.1.1 ⊑ b.1.1 := rfl

@[simp, grind =] theorem atomCoatomRel_iff
    (a : { a : InfSubalgebra D // IsAtom a }) (b : { b : SupSubalgebra D // IsCoatom b }) :
    atomCoatomRel a b ↔ a.1.1 ⊑ b.1.1 := Iff.rfl

/-- Complementary incidence relation of the atom-coatom context $\mathbb{K}^c_{\mathcal{AC}}$:
$a \mathrel{R^c} b \iff a \not\sqsubseteq b$. -/
def complAtomCoatomRel :
    { a : InfSubalgebra D // IsAtom a } → { b : SupSubalgebra D // IsCoatom b } → Prop :=
  fun a b ↦ ¬ atomCoatomRel a b

theorem complAtomCoatomRel_def :
    (complAtomCoatomRel (D := D)) = fun a b ↦ ¬ atomCoatomRel a b := rfl

@[simp, grind =] theorem complAtomCoatomRel_iff
    (a : { a : InfSubalgebra D // IsAtom a }) (b : { b : SupSubalgebra D // IsCoatom b }) :
    complAtomCoatomRel a b ↔ ¬ (a.1.1 ⊑ b.1.1) := Iff.rfl

/-- Comparison of an element of `InfSubalgebra D` with an arbitrary `x : D` under `⊑`:
$a \sqsubseteq x \iff a \le_{D_\sqcap} x_\sqcap$. -/
theorem infSubalgebra_dbaLE_iff (a : InfSubalgebra D) (x : D) :
    a.1 ⊑ x ↔ a ≤ toInfSubalgebra x := by
  constructor
  · intro h
    have hinf := ((DoubleBooleanAlgebra.dbaLE_iff_infPart_and_supPart a.1 x).mp h).1
    have ha : toInfSubalgebra a.1 = a := Subtype.ext a.2
    rwa [ha] at hinf
  · intro h
    exact DoubleBooleanAlgebra.dbaLE_trans
      ((DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE a (toInfSubalgebra x)).mp h)
      (DoubleBooleanAlgebra.inf_dbaLE_left x x)

/-- Comparison of an arbitrary `x : D` with an element of `SupSubalgebra D` under `⊑`:
$x \sqsubseteq b \iff x_\sqcup \le_{D_\sqcup} b$. -/
theorem dbaLE_supSubalgebra_iff (b : SupSubalgebra D) (x : D) :
    x ⊑ b.1 ↔ toSupSubalgebra x ≤ b := by
  constructor
  · intro h
    have hsup := ((DoubleBooleanAlgebra.dbaLE_iff_infPart_and_supPart x b.1).mp h).2
    have hb : toSupSubalgebra b.1 = b := Subtype.ext b.2
    rwa [hb] at hsup
  · intro h
    exact DoubleBooleanAlgebra.dbaLE_trans
      (DoubleBooleanAlgebra.dbaLE_sup_left x x)
      ((DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE (toSupSubalgebra x) b).mp h)

/-- The principal primary filter $\{x \in D \mid a \sqsubseteq x\}$ determined by an atom
$a \in \mathcal{A}(\mathbf{D}_\sqcap)$. -/
def principalAtomFilter (a : { a : InfSubalgebra D // IsAtom a }) : PrimaryFilter D where
  toFilter :=
    { carrier := { x : D | a.1.1 ⊑ x }
      nonempty' := ⟨⊤, DoubleBooleanAlgebra.dbaLE_top _⟩
      inf_mem' {x y} hx hy := by
        have h : a.1.1 ⊓ a.1.1 ⊑ x ⊓ y := DoubleBooleanAlgebra.inf_dbaLE_inf hx hy
        rwa [a.1.2] at h
      mem_of_dbaLE' {_ _} hxy hx := DoubleBooleanAlgebra.dbaLE_trans hx hxy }
  isPrimary := by
    rw [DoubleBooleanAlgebra.Filter.isPrimary_iff,
      DoubleBooleanAlgebra.Filter.isProper_iff_bot_notMem]
    refine ⟨fun hbot ↦ a.2.ne_bot (le_bot_iff.mp <|
      (DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE a.1 ⊥).mpr hbot), fun x ↦ ?_⟩
    change a.1.1 ⊑ x ∨ a.1.1 ⊑ DoubleBooleanAlgebra.neg x
    rw [infSubalgebra_dbaLE_iff, infSubalgebra_dbaLE_iff]
    have hcompl : toInfSubalgebra (DoubleBooleanAlgebra.neg x) = (toInfSubalgebra x)ᶜ :=
      Subtype.ext (by
        simp only [DoubleBooleanAlgebra.toInfSubalgebra_coe,
          DoubleBooleanAlgebra.InfSubalgebra.coe_compl, DoubleBooleanAlgebra.neg_inf_neg_self,
          DoubleBooleanAlgebra.neg_inf_self])
    rw [hcompl]
    rcases a.2.le_iff.mp (inf_le_left : a.1 ⊓ toInfSubalgebra x ≤ a.1) with hbot | heq
    · exact Or.inr (Disjoint.le_compl_right (disjoint_iff.mpr hbot))
    · exact Or.inl (heq ▸ inf_le_right)

@[simp, grind =] theorem mem_principalAtomFilter (a : { a : InfSubalgebra D // IsAtom a })
    (x : D) : x ∈ principalAtomFilter a ↔ a.1.1 ⊑ x := Iff.rfl

/-- The principal primary ideal $\{x \in D \mid x \sqsubseteq b\}$ determined by a coatom
$b \in \mathcal{C}(\mathbf{D}_\sqcup)$. -/
def principalCoatomIdeal (b : { b : SupSubalgebra D // IsCoatom b }) : PrimaryIdeal D where
  toIdeal :=
    { carrier := { x : D | x ⊑ b.1.1 }
      nonempty' := ⟨⊥, DoubleBooleanAlgebra.bot_dbaLE _⟩
      sup_mem' {x y} hx hy := by
        have h : x ⊔ y ⊑ b.1.1 ⊔ b.1.1 := DoubleBooleanAlgebra.sup_dbaLE_sup hx hy
        rwa [b.1.2] at h
      mem_of_dbaLE' {_ _} hxy hy := DoubleBooleanAlgebra.dbaLE_trans hxy hy }
  isPrimary := by
    rw [DoubleBooleanAlgebra.Ideal.isPrimary_iff,
      DoubleBooleanAlgebra.Ideal.isProper_iff_top_notMem]
    refine ⟨fun htop ↦ b.2.1 (top_le_iff.mp <|
      (DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE ⊤ b.1).mpr htop), fun x ↦ ?_⟩
    change x ⊑ b.1.1 ∨ DoubleBooleanAlgebra.opp x ⊑ b.1.1
    rw [dbaLE_supSubalgebra_iff, dbaLE_supSubalgebra_iff]
    have hcompl : toSupSubalgebra (DoubleBooleanAlgebra.opp x) = (toSupSubalgebra x)ᶜ :=
      Subtype.ext (by
        simp only [DoubleBooleanAlgebra.toSupSubalgebra_coe,
          DoubleBooleanAlgebra.SupSubalgebra.coe_compl, DoubleBooleanAlgebra.opp_sup_opp_self,
          DoubleBooleanAlgebra.opp_sup_self])
    rw [hcompl]
    rcases eq_or_lt_of_le (le_sup_left : b.1 ≤ b.1 ⊔ toSupSubalgebra x) with heq | hlt
    · exact Or.inl (heq ▸ le_sup_right)
    · have htop : b.1 ⊔ toSupSubalgebra x = ⊤ := b.2.2 _ hlt
      refine Or.inr ?_
      calc (toSupSubalgebra x)ᶜ = (toSupSubalgebra x)ᶜ ⊓ (b.1 ⊔ toSupSubalgebra x) := by
            rw [htop, inf_top_eq]
        _ = ((toSupSubalgebra x)ᶜ ⊓ b.1) ⊔ ((toSupSubalgebra x)ᶜ ⊓ toSupSubalgebra x) :=
            inf_sup_left _ _ _
        _ = (toSupSubalgebra x)ᶜ ⊓ b.1 := by rw [compl_inf_eq_bot, sup_bot_eq]
        _ ≤ b.1 := inf_le_right

@[simp, grind =] theorem mem_principalCoatomIdeal (b : { b : SupSubalgebra D // IsCoatom b })
    (x : D) : x ∈ principalCoatomIdeal b ↔ x ⊑ b.1.1 := Iff.rfl

private theorem finset_inf_mem_primaryFilter (F : PrimaryFilter D) (s : Finset (InfSubalgebra D))
    (hs : ∀ u ∈ s, u.1 ∈ F) : (s.inf id : InfSubalgebra D).1 ∈ F := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.inf_empty, DoubleBooleanAlgebra.InfSubalgebra.coe_top_eq_neg_bot]
    exact F.neg_bot_mem
  | insert u t _ ih =>
    rw [Finset.inf_insert, id_eq, DoubleBooleanAlgebra.InfSubalgebra.coe_inf]
    exact F.inf_mem_iff.mpr
      ⟨hs u (Finset.mem_insert_self u t), ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)⟩

private theorem finset_sup_mem_primaryIdeal (I : PrimaryIdeal D) (s : Finset (SupSubalgebra D))
    (hs : ∀ v ∈ s, v.1 ∈ I) : (s.sup id : SupSubalgebra D).1 ∈ I := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sup_empty, DoubleBooleanAlgebra.SupSubalgebra.coe_bot_eq_opp_top]
    exact I.opp_top_mem
  | insert v t _ ih =>
    rw [Finset.sup_insert, id_eq, DoubleBooleanAlgebra.SupSubalgebra.coe_sup]
    exact I.sup_mem_iff.mpr
      ⟨hs v (Finset.mem_insert_self v t), ih fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)⟩

/-- In a finite double Boolean algebra, the primary filters are in bijection with the atoms of
the Boolean algebra $\mathbf{D}_\sqcap$, with inverse $a \mapsto \{x \in D \mid a \sqsubseteq x\}$.
-/
noncomputable def primaryFilterEquivAtom [Finite D] :
    PrimaryFilter D ≃ { a : InfSubalgebra D // IsAtom a } where
  toFun F :=
    have : Finite (InfSubalgebra D) := Subtype.finite
    let hs := Set.toFinite (F.toFilter.toInfPFilter : Set (InfSubalgebra D))
    let s := hs.toFinset
    let a : InfSubalgebra D := s.inf id
    ⟨a, by
      have haF : a.1 ∈ F := finset_inf_mem_primaryFilter F s fun u hu ↦ hs.mem_toFinset.mp hu
      have ha_le : ∀ u : InfSubalgebra D, u.1 ∈ F → a ≤ u := fun u hu ↦
        Finset.inf_le (hs.mem_toFinset.mpr hu)
      refine ⟨fun hbot ↦ by simp [hbot] at haF, fun u hua ↦ ?_⟩
      have hu_not : u.1 ∉ F := fun huF ↦ (not_le_of_gt hua) (ha_le u huF)
      have huc : (uᶜ : InfSubalgebra D).1 ∈ F := by
        rw [DoubleBooleanAlgebra.InfSubalgebra.coe_compl]
        exact F.neg_mem_iff.mpr hu_not
      have hle_c : u ≤ uᶜ := le_trans hua.le (ha_le uᶜ huc)
      exact le_bot_iff.mp (by simpa [inf_compl_eq_bot] using le_inf le_rfl hle_c)⟩
  invFun := principalAtomFilter
  left_inv F := by
    have : Finite (InfSubalgebra D) := Subtype.finite
    apply PrimaryFilter.ext
    ext x
    let hs := Set.toFinite (F.toFilter.toInfPFilter : Set (InfSubalgebra D))
    let s := hs.toFinset
    let a : InfSubalgebra D := s.inf id
    have haF : a.1 ∈ F := finset_inf_mem_primaryFilter F s fun u hu ↦ hs.mem_toFinset.mp hu
    change a.1 ⊑ x ↔ x ∈ F
    refine ⟨fun hax ↦ F.mem_of_dbaLE hax haF, fun hx ↦ ?_⟩
    rw [infSubalgebra_dbaLE_iff]
    exact Finset.inf_le (hs.mem_toFinset.mpr (F.infPart_mem_iff.mpr hx))
  right_inv a := by
    have : Finite (InfSubalgebra D) := Subtype.finite
    apply Subtype.ext
    let F := principalAtomFilter a
    let hs := Set.toFinite (F.toFilter.toInfPFilter : Set (InfSubalgebra D))
    let s := hs.toFinset
    change s.inf id = a.1
    refine le_antisymm ?_ ?_
    · exact Finset.inf_le (hs.mem_toFinset.mpr (DoubleBooleanAlgebra.dbaLE_refl a.1.1))
    · refine Finset.le_inf fun u hu ↦ ?_
      have huF : a.1.1 ⊑ u.1 := hs.mem_toFinset.mp hu
      exact (DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE _ _).mpr huF

@[simp, grind =] theorem primaryFilterEquivAtom_symm_apply [Finite D]
    (a : { a : InfSubalgebra D // IsAtom a }) :
    primaryFilterEquivAtom.symm a = principalAtomFilter a := rfl

/-- Membership characterization of a primary filter of a finite dBa via its generating atom:
$x \in F \iff a_F \sqsubseteq x$. -/
theorem mem_primaryFilter_iff_atom_dbaLE [Finite D] (F : PrimaryFilter D) (x : D) :
    x ∈ F ↔ (primaryFilterEquivAtom F).1.1 ⊑ x := by
  have h : principalAtomFilter (primaryFilterEquivAtom F) = F :=
    primaryFilterEquivAtom.symm_apply_apply F
  conv_lhs => rw [← h]
  exact mem_principalAtomFilter _ x

/-- Every primary filter of a finite dBa has the form $\{x \in D \mid a \sqsubseteq x\}$ for an
atom $a \in \mathcal{A}(\mathbf{D}_\sqcap)$. -/
theorem exists_atom_eq_primaryFilter [Finite D] (F : PrimaryFilter D) :
    ∃ a : { a : InfSubalgebra D // IsAtom a }, (F : Set D) = { x : D | a.1.1 ⊑ x } :=
  ⟨primaryFilterEquivAtom F, Set.ext fun x ↦ mem_primaryFilter_iff_atom_dbaLE F x⟩

/-- In a finite double Boolean algebra, the primary ideals are in bijection with the coatoms of
the Boolean algebra $\mathbf{D}_\sqcup$, with inverse $b \mapsto \{x \in D \mid x \sqsubseteq b\}$.
-/
noncomputable def primaryIdealEquivCoatom [Finite D] :
    PrimaryIdeal D ≃ { b : SupSubalgebra D // IsCoatom b } where
  toFun I :=
    have : Finite (SupSubalgebra D) := Subtype.finite
    let hs := Set.toFinite (I.toIdeal.toSupIdeal : Set (SupSubalgebra D))
    let s := hs.toFinset
    let b : SupSubalgebra D := s.sup id
    ⟨b, by
      have hbI : b.1 ∈ I := finset_sup_mem_primaryIdeal I s fun v hv ↦ hs.mem_toFinset.mp hv
      have hle_b : ∀ v : SupSubalgebra D, v.1 ∈ I → v ≤ b := fun v hv ↦
        Finset.le_sup (f := id) (hs.mem_toFinset.mpr hv)
      refine ⟨fun htop ↦ by simp [htop] at hbI, fun v hbv ↦ ?_⟩
      have hv_not : v.1 ∉ I := fun hvI ↦ (not_le_of_gt hbv) (hle_b v hvI)
      have hvc : (vᶜ : SupSubalgebra D).1 ∈ I := by
        rw [DoubleBooleanAlgebra.SupSubalgebra.coe_compl]
        exact I.opp_mem_iff.mpr hv_not
      have hvc_le : vᶜ ≤ v := le_trans (hle_b vᶜ hvc) hbv.le
      exact top_le_iff.mp (by simpa [sup_compl_eq_top] using sup_le le_rfl hvc_le)⟩
  invFun := principalCoatomIdeal
  left_inv I := by
    have : Finite (SupSubalgebra D) := Subtype.finite
    apply PrimaryIdeal.ext
    ext x
    let hs := Set.toFinite (I.toIdeal.toSupIdeal : Set (SupSubalgebra D))
    let s := hs.toFinset
    let b : SupSubalgebra D := s.sup id
    have hbI : b.1 ∈ I := finset_sup_mem_primaryIdeal I s fun v hv ↦ hs.mem_toFinset.mp hv
    change x ⊑ b.1 ↔ x ∈ I
    refine ⟨fun hxb ↦ I.mem_of_dbaLE hxb hbI, fun hx ↦ ?_⟩
    rw [dbaLE_supSubalgebra_iff]
    exact Finset.le_sup (f := id) (hs.mem_toFinset.mpr (I.supPart_mem_iff.mpr hx))
  right_inv b := by
    have : Finite (SupSubalgebra D) := Subtype.finite
    apply Subtype.ext
    let I := principalCoatomIdeal b
    let hs := Set.toFinite (I.toIdeal.toSupIdeal : Set (SupSubalgebra D))
    let s := hs.toFinset
    change s.sup id = b.1
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun v hv ↦ ?_
      have hvI : v.1 ⊑ b.1.1 := hs.mem_toFinset.mp hv
      exact (DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE _ _).mpr hvI
    · exact Finset.le_sup (f := id) (hs.mem_toFinset.mpr (DoubleBooleanAlgebra.dbaLE_refl b.1.1))

@[simp, grind =] theorem primaryIdealEquivCoatom_symm_apply [Finite D]
    (b : { b : SupSubalgebra D // IsCoatom b }) :
    primaryIdealEquivCoatom.symm b = principalCoatomIdeal b := rfl

/-- Membership characterization of a primary ideal of a finite dBa via its generating coatom:
$x \in I \iff x \sqsubseteq b_I$. -/
theorem mem_primaryIdeal_iff_dbaLE_coatom [Finite D] (I : PrimaryIdeal D) (x : D) :
    x ∈ I ↔ x ⊑ (primaryIdealEquivCoatom I).1.1 := by
  have h : principalCoatomIdeal (primaryIdealEquivCoatom I) = I :=
    primaryIdealEquivCoatom.symm_apply_apply I
  conv_lhs => rw [← h]
  exact mem_principalCoatomIdeal _ x

/-- Every primary ideal of a finite dBa has the form $\{x \in D \mid x \sqsubseteq b\}$ for a
coatom $b \in \mathcal{C}(\mathbf{D}_\sqcup)$. -/
theorem exists_coatom_eq_primaryIdeal [Finite D] (I : PrimaryIdeal D) :
    ∃ b : { b : SupSubalgebra D // IsCoatom b }, (I : Set D) = { x : D | x ⊑ b.1.1 } :=
  ⟨primaryIdealEquivCoatom I, Set.ext fun x ↦ mem_primaryIdeal_iff_dbaLE_coatom I x⟩

/-- Context isomorphism incidence bridge between Wille's standard context $\mathbb{K}(\mathbf{D})$
and the finite atom-coatom context $\mathbb{K}_{\mathcal{AC}}$. -/
theorem standardRel_iff_atomCoatomRel [Finite D] (F : PrimaryFilter D) (I : PrimaryIdeal D) :
    standardRel F I ↔
      atomCoatomRel (primaryFilterEquivAtom F) (primaryIdealEquivCoatom I) := by
  rw [DoubleBooleanAlgebra.standardRel_def, atomCoatomRel_iff]
  constructor
  · rintro ⟨x, hxF, hxI⟩
    exact DoubleBooleanAlgebra.dbaLE_trans
      ((mem_primaryFilter_iff_atom_dbaLE F x).mp hxF)
      ((mem_primaryIdeal_iff_dbaLE_coatom I x).mp hxI)
  · intro hab
    exact ⟨(primaryFilterEquivAtom F).1.1,
      (mem_primaryFilter_iff_atom_dbaLE F _).mpr (DoubleBooleanAlgebra.dbaLE_refl _),
      (mem_primaryIdeal_iff_dbaLE_coatom I _).mpr hab⟩

private theorem upperPolar_image_equiv {α₁ β₁ α₂ β₂ : Type*}
    {r₁ : α₁ → β₁ → Prop} {r₂ : α₂ → β₂ → Prop}
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂) (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y)) (A : Set α₁) :
    upperPolar r₂ (eα '' A) = eβ '' upperPolar r₁ A := by
  ext y₂
  obtain ⟨y₁, rfl⟩ := eβ.surjective y₂
  simp only [mem_upperPolar_iff, mem_image]
  refine ⟨fun h ↦ ⟨y₁, fun x₁ hx₁ ↦ (hr x₁ y₁).mpr (h ⟨x₁, hx₁, rfl⟩), rfl⟩, ?_⟩
  rintro ⟨y₁', hy₁', hEq⟩ x₂ ⟨x₁, hx₁, rfl⟩
  have hy : y₁' = y₁ := eβ.injective hEq
  subst hy
  exact (hr x₁ y₁').mp (hy₁' hx₁)

private theorem lowerPolar_image_equiv {α₁ β₁ α₂ β₂ : Type*}
    {r₁ : α₁ → β₁ → Prop} {r₂ : α₂ → β₂ → Prop}
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂) (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y)) (B : Set β₁) :
    lowerPolar r₂ (eβ '' B) = eα '' lowerPolar r₁ B :=
  upperPolar_image_equiv eβ eα (fun y x ↦ hr x y) B

/-- Transport of classical protoconcept algebras along a context isomorphism. -/
private def protoconceptIsoOfContextIso {α₁ β₁ α₂ β₂ : Type*}
    {r₁ : α₁ → β₁ → Prop} {r₂ : α₂ → β₂ → Prop}
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂) (hr : ∀ x y, r₁ x y ↔ r₂ (eα x) (eβ y)) :
    DoubleBooleanIso (Protoconcept α₁ β₁ r₁) (Protoconcept α₂ β₂ r₂) where
  toFun p :=
    { extent := eα '' p.extent
      intent := eβ '' p.intent
      lowerPolar_upperPolar_extent := by
        rw [upperPolar_image_equiv eα eβ hr, lowerPolar_image_equiv eα eβ hr,
          lowerPolar_image_equiv eα eβ hr, p.lowerPolar_upperPolar_extent] }
  invFun q :=
    { extent := eα.symm '' q.extent
      intent := eβ.symm '' q.intent
      lowerPolar_upperPolar_extent := by
        have hr' : ∀ x y, r₂ x y ↔ r₁ (eα.symm x) (eβ.symm y) := fun x y ↦ by
          simpa only [Equiv.apply_symm_apply] using (hr (eα.symm x) (eβ.symm y)).symm
        rw [upperPolar_image_equiv eα.symm eβ.symm hr',
          lowerPolar_image_equiv eα.symm eβ.symm hr',
          lowerPolar_image_equiv eα.symm eβ.symm hr', q.lowerPolar_upperPolar_extent] }
  left_inv p := Protoconcept.ext (by simp [image_image]) (by simp [image_image])
  right_inv q := Protoconcept.ext (by simp [image_image]) (by simp [image_image])
  map_inf' p q := Protoconcept.ext (image_inter eα.injective)
    (by dsimp; rw [← image_inter eα.injective, upperPolar_image_equiv eα eβ hr])
  map_sup' p q := Protoconcept.ext
    (by dsimp; rw [← image_inter eβ.injective, lowerPolar_image_equiv eα eβ hr])
    (image_inter eβ.injective)
  map_neg' p := Protoconcept.ext (eα.image_compl _)
    (by dsimp; rw [← eα.image_compl, upperPolar_image_equiv eα eβ hr])
  map_opp' p := Protoconcept.ext
    (by dsimp; rw [← eβ.image_compl, lowerPolar_image_equiv eα eβ hr])
    (eβ.image_compl _)
  map_top' := Protoconcept.ext
    (by dsimp; rw [image_univ]; exact eα.surjective.range_eq) (image_empty _)
  map_bot' := Protoconcept.ext (image_empty _)
    (by dsimp; rw [image_univ]; exact eβ.surjective.range_eq)

private noncomputable def finiteStandardProtoconceptIso [Finite D] :
    DoubleBooleanIso
      (Protoconcept (PrimaryFilter D) (PrimaryIdeal D) standardRel)
      (Protoconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
        atomCoatomRel) :=
  protoconceptIsoOfContextIso primaryFilterEquivAtom primaryIdealEquivCoatom
    standardRel_iff_atomCoatomRel

private theorem finiteStandardProtoconceptIso_apply [Finite D] (x : D) :
    (finiteStandardProtoconceptIso (standardProtoconceptHom x)).extent =
      { a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ x } ∧
    (finiteStandardProtoconceptIso (standardProtoconceptHom x)).intent =
      { b : { b : SupSubalgebra D // IsCoatom b } | x ⊑ b.1.1 } := by
  refine ⟨?_, ?_⟩
  · ext a
    change a ∈ primaryFilterEquivAtom '' PrimaryFilter.basicSet x ↔ a.1.1 ⊑ x
    rw [Equiv.image_eq_preimage_symm]
    exact mem_principalAtomFilter a x
  · ext b
    change b ∈ primaryIdealEquivCoatom '' PrimaryIdeal.basicSet x ↔ x ⊑ b.1.1
    rw [Equiv.image_eq_preimage_symm]
    exact mem_principalCoatomIdeal b x

private theorem atomCoatom_protoconcept_eq [Finite D] (x : D) :
    lowerPolar atomCoatomRel
      (upperPolar atomCoatomRel
        { a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ x }) =
    lowerPolar atomCoatomRel
      { b : { b : SupSubalgebra D // IsCoatom b } | x ⊑ b.1.1 } := by
  have h := (finiteStandardProtoconceptIso (standardProtoconceptHom x)).lowerPolar_upperPolar_extent
  have ⟨he, hi⟩ := finiteStandardProtoconceptIso_apply x
  rwa [he, hi] at h

/-- Wille's finite protoconcept representation homomorphism
$h : \mathbf{D} \to \underline{\mathfrak{P}}(\mathbb{K}_{\mathcal{AC}})$ sending
$x \mapsto (\{a \in \mathcal{A}(\mathbf{D}_\sqcap) \mid a \sqsubseteq x\},
\{b \in \mathcal{C}(\mathbf{D}_\sqcup) \mid x \sqsubseteq b\})$. -/
def finiteProtoconceptHom [Finite D] :
    DoubleBooleanHom D
      (Protoconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
        atomCoatomRel) where
  toFun x :=
    { extent := { a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ x }
      intent := { b : { b : SupSubalgebra D // IsCoatom b } | x ⊑ b.1.1 }
      lowerPolar_upperPolar_extent := by exact atomCoatom_protoconcept_eq x }
  map_inf' x y := by
    have h : ∀ z : D,
        (⟨{ a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ z },
          { b : { b : SupSubalgebra D // IsCoatom b } | z ⊑ b.1.1 },
          atomCoatom_protoconcept_eq z⟩ :
          Protoconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
            atomCoatomRel) =
        finiteStandardProtoconceptIso (standardProtoconceptHom z) := fun z ↦
      Protoconcept.ext (finiteStandardProtoconceptIso_apply z).1.symm
        (finiteStandardProtoconceptIso_apply z).2.symm
    rw [h (x ⊓ y), h x, h y, DoubleBooleanHom.map_inf, DoubleBooleanIso.map_inf]
  map_sup' x y := by
    have h : ∀ z : D,
        (⟨{ a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ z },
          { b : { b : SupSubalgebra D // IsCoatom b } | z ⊑ b.1.1 },
          atomCoatom_protoconcept_eq z⟩ :
          Protoconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
            atomCoatomRel) =
        finiteStandardProtoconceptIso (standardProtoconceptHom z) := fun z ↦
      Protoconcept.ext (finiteStandardProtoconceptIso_apply z).1.symm
        (finiteStandardProtoconceptIso_apply z).2.symm
    rw [h (x ⊔ y), h x, h y, DoubleBooleanHom.map_sup, DoubleBooleanIso.map_sup]
  map_neg' x := by
    have h : ∀ z : D,
        (⟨{ a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ z },
          { b : { b : SupSubalgebra D // IsCoatom b } | z ⊑ b.1.1 },
          atomCoatom_protoconcept_eq z⟩ :
          Protoconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
            atomCoatomRel) =
        finiteStandardProtoconceptIso (standardProtoconceptHom z) := fun z ↦
      Protoconcept.ext (finiteStandardProtoconceptIso_apply z).1.symm
        (finiteStandardProtoconceptIso_apply z).2.symm
    rw [h (DoubleBooleanAlgebra.neg x), h x, DoubleBooleanHom.map_neg, DoubleBooleanIso.map_neg]
  map_opp' x := by
    have h : ∀ z : D,
        (⟨{ a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ z },
          { b : { b : SupSubalgebra D // IsCoatom b } | z ⊑ b.1.1 },
          atomCoatom_protoconcept_eq z⟩ :
          Protoconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
            atomCoatomRel) =
        finiteStandardProtoconceptIso (standardProtoconceptHom z) := fun z ↦
      Protoconcept.ext (finiteStandardProtoconceptIso_apply z).1.symm
        (finiteStandardProtoconceptIso_apply z).2.symm
    rw [h (DoubleBooleanAlgebra.opp x), h x, DoubleBooleanHom.map_opp, DoubleBooleanIso.map_opp]
  map_top' := by
    have h :
        (⟨{ a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ (⊤ : D) },
          { b : { b : SupSubalgebra D // IsCoatom b } | (⊤ : D) ⊑ b.1.1 },
          atomCoatom_protoconcept_eq ⊤⟩ :
          Protoconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
            atomCoatomRel) =
        finiteStandardProtoconceptIso (standardProtoconceptHom ⊤) :=
      Protoconcept.ext (finiteStandardProtoconceptIso_apply (⊤ : D)).1.symm
        (finiteStandardProtoconceptIso_apply (⊤ : D)).2.symm
    rw [h, DoubleBooleanHom.map_top, DoubleBooleanIso.map_top]
  map_bot' := by
    have h :
        (⟨{ a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ (⊥ : D) },
          { b : { b : SupSubalgebra D // IsCoatom b } | (⊥ : D) ⊑ b.1.1 },
          atomCoatom_protoconcept_eq ⊥⟩ :
          Protoconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
            atomCoatomRel) =
        finiteStandardProtoconceptIso (standardProtoconceptHom ⊥) :=
      Protoconcept.ext (finiteStandardProtoconceptIso_apply (⊥ : D)).1.symm
        (finiteStandardProtoconceptIso_apply (⊥ : D)).2.symm
    rw [h, DoubleBooleanHom.map_bot, DoubleBooleanIso.map_bot]

@[simp, grind =] theorem finiteProtoconceptHom_apply_extent [Finite D] (x : D) :
    (finiteProtoconceptHom x).extent =
      { a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ x } := rfl

@[simp, grind =] theorem finiteProtoconceptHom_apply_intent [Finite D] (x : D) :
    (finiteProtoconceptHom x).intent =
      { b : { b : SupSubalgebra D // IsCoatom b } | x ⊑ b.1.1 } := rfl

private theorem finiteProtoconceptHom_eq_iso_apply [Finite D] (x : D) :
    finiteProtoconceptHom x = finiteStandardProtoconceptIso (standardProtoconceptHom x) :=
  Protoconcept.ext (finiteStandardProtoconceptIso_apply x).1.symm
    (finiteStandardProtoconceptIso_apply x).2.symm

/-- Wille's finite protoconcept representation theorem (part 1): `finiteProtoconceptHom` is a
quasi-injective dBa homomorphism from `D` to $\underline{\mathfrak{P}}(\mathbb{K}_{\mathcal{AC}})$.
-/
theorem finiteProtoconceptHom_isQuasiInjective [Finite D] :
    (finiteProtoconceptHom (D := D)).IsQuasiInjective := fun x y ↦ by
  rw [finiteProtoconceptHom_eq_iso_apply x, finiteProtoconceptHom_eq_iso_apply y,
    DoubleBooleanIso.map_dbaLE_iff]
  exact standardProtoconceptHom_isQuasiInjective x y

private theorem atom_le_finset_sup_iff {B : Type*} [BooleanAlgebra B]
    (s : Finset { a : B // IsAtom a }) (a : { a : B // IsAtom a }) :
    a.1 ≤ s.sup Subtype.val ↔ a ∈ s := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, iff_false]
    exact fun h ↦ a.2.ne_bot (le_bot_iff.mp h)
  | insert c t _ ih =>
    rw [Finset.sup_insert, Finset.mem_insert]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have ha_eq : a.1 = (a.1 ⊓ c.1) ⊔ (a.1 ⊓ t.sup Subtype.val) := by
        rw [← inf_sup_left, inf_eq_left.mpr h]
      rcases a.2.le_iff.mp (inf_le_left : a.1 ⊓ c.1 ≤ a.1) with hbot | htop
      · rw [hbot, bot_sup_eq] at ha_eq
        exact Or.inr (ih.mp (ha_eq ▸ inf_le_right))
      · have hac : a.1 ≤ c.1 := htop ▸ inf_le_right
        exact Or.inl (Subtype.ext ((c.2.le_iff_eq a.2.ne_bot).mp hac))
    · rcases h with rfl | ht
      · exact le_sup_left
      · exact le_trans (ih.mpr ht) le_sup_right

private theorem finset_inf_le_coatom_iff {B : Type*} [BooleanAlgebra B]
    (s : Finset { b : B // IsCoatom b }) (b : { b : B // IsCoatom b }) :
    s.inf Subtype.val ≤ b.1 ↔ b ∈ s := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.inf_empty, Finset.notMem_empty, iff_false]
    exact fun h ↦ b.2.1 (top_le_iff.mp h)
  | insert c t _ ih =>
    rw [Finset.inf_insert, Finset.mem_insert]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hb_eq : b.1 = (b.1 ⊔ c.1) ⊓ (b.1 ⊔ t.inf Subtype.val) := by
        rw [← sup_inf_left, sup_eq_left.mpr h]
      rcases eq_or_lt_of_le (le_sup_left : b.1 ≤ b.1 ⊔ c.1) with heq | hlt
      · have hcb : c.1 ≤ b.1 := heq ▸ le_sup_right
        rcases eq_or_lt_of_le hcb with hEq | hlt'
        · exact Or.inl (Subtype.ext hEq.symm)
        · exact absurd (c.2.2 b.1 hlt') b.2.1
      · have htop : b.1 ⊔ c.1 = ⊤ := b.2.2 _ hlt
        rw [htop, top_inf_eq] at hb_eq
        exact Or.inr (ih.mp (hb_eq ▸ le_sup_right))
    · rcases h with rfl | ht
      · exact inf_le_left
      · exact le_trans inf_le_right (ih.mpr ht)

/-- Restriction of `finiteProtoconceptHom` to the largest pure subalgebra $\mathbf{D}_p$, landing
in the semiconcept algebra $\underline{\mathfrak{H}}(\mathbb{K}_{\mathcal{AC}})$. -/
def finitePureSemiconceptHom [Finite D] :
    DoubleBooleanHom (PureSubalgebra D)
      (Semiconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
        atomCoatomRel) where
  toFun x :=
    { extent := { a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ x.1 }
      intent := { b : { b : SupSubalgebra D // IsCoatom b } | x.1 ⊑ b.1.1 }
      upperPolar_eq_or_lowerPolar_eq := by
        rcases x.2 with hx | hx
        · left
          have h := congrArg Protoconcept.intent
            (by rw [← finiteProtoconceptHom.map_inf, hx] :
              finiteProtoconceptHom x.1 ⊓ finiteProtoconceptHom x.1 = finiteProtoconceptHom x.1)
          simpa only [Protoconcept.inf_intent, inter_self, finiteProtoconceptHom_apply_extent,
            finiteProtoconceptHom_apply_intent] using h
        · right
          have h := congrArg Protoconcept.extent
            (by rw [← finiteProtoconceptHom.map_sup, hx] :
              finiteProtoconceptHom x.1 ⊔ finiteProtoconceptHom x.1 = finiteProtoconceptHom x.1)
          simpa only [Protoconcept.sup_extent, inter_self, finiteProtoconceptHom_apply_extent,
            finiteProtoconceptHom_apply_intent] using h }
  map_inf' x y := Semiconcept.toProtoconcept_injective (finiteProtoconceptHom.map_inf x.1 y.1)
  map_sup' x y := Semiconcept.toProtoconcept_injective (finiteProtoconceptHom.map_sup x.1 y.1)
  map_neg' x := Semiconcept.toProtoconcept_injective (finiteProtoconceptHom.map_neg x.1)
  map_opp' x := Semiconcept.toProtoconcept_injective (finiteProtoconceptHom.map_opp x.1)
  map_top' := Semiconcept.toProtoconcept_injective finiteProtoconceptHom.map_top
  map_bot' := Semiconcept.toProtoconcept_injective finiteProtoconceptHom.map_bot

/-- `finitePureSemiconceptHom` is bijective for every finite double Boolean algebra `D`. -/
theorem finitePureSemiconceptHom_bijective [Finite D] :
    Bijective (finitePureSemiconceptHom (D := D)) := by
  refine ⟨?_, ?_⟩
  · refine DoubleBooleanHom.injective_of_isQuasiInjective fun x y ↦ ?_
    rw [DoubleBooleanAlgebra.PureSubalgebra.dbaLE_iff, Semiconcept.dbaLE_iff]
    have h := finiteProtoconceptHom_isQuasiInjective x.1 y.1
    rwa [Protoconcept.dbaLE_iff] at h
  · intro s
    rcases s.upperPolar_eq_or_lowerPolar_eq with hup | hlo
    · have : Finite (InfSubalgebra D) := Subtype.finite
      let sA := (Set.toFinite s.extent).toFinset
      let x₀ : InfSubalgebra D := sA.sup Subtype.val
      let x : PureSubalgebra D := ⟨x₀.1, Or.inl x₀.2⟩
      have hext : (finitePureSemiconceptHom x).extent = s.extent := by
        ext a
        change a.1.1 ⊑ x₀.1 ↔ a ∈ s.extent
        have hle : a.1.1 ⊑ x₀.1 ↔ a.1 ≤ x₀ :=
          (DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE a.1 x₀).symm
        rw [hle, atom_le_finset_sup_iff, Set.Finite.mem_toFinset]
      have hint : (finitePureSemiconceptHom x).intent = s.intent := by
        have hidem : finitePureSemiconceptHom x ⊓ finitePureSemiconceptHom x =
            finitePureSemiconceptHom x := by
          rw [← finitePureSemiconceptHom.map_inf]
          exact congrArg finitePureSemiconceptHom (Subtype.ext x₀.2)
        have h := congrArg Semiconcept.intent hidem
        simp only [Semiconcept.inf_intent, inter_self, hext, hup] at h
        exact h.symm
      exact ⟨x, Semiconcept.ext hext hint⟩
    · have : Finite (SupSubalgebra D) := Subtype.finite
      let sB := (Set.toFinite s.intent).toFinset
      let y₀ : SupSubalgebra D := sB.inf Subtype.val
      let y : PureSubalgebra D := ⟨y₀.1, Or.inr y₀.2⟩
      have hint : (finitePureSemiconceptHom y).intent = s.intent := by
        ext b
        change y₀.1 ⊑ b.1.1 ↔ b ∈ s.intent
        have hle : y₀.1 ⊑ b.1.1 ↔ y₀ ≤ b.1 :=
          (DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE y₀ b.1).symm
        rw [hle, finset_inf_le_coatom_iff, Set.Finite.mem_toFinset]
      have hext : (finitePureSemiconceptHom y).extent = s.extent := by
        have hidem : finitePureSemiconceptHom y ⊔ finitePureSemiconceptHom y =
            finitePureSemiconceptHom y := by
          rw [← finitePureSemiconceptHom.map_sup]
          exact congrArg finitePureSemiconceptHom (Subtype.ext y₀.2)
        have h := congrArg Semiconcept.extent hidem
        simp only [Semiconcept.sup_extent, inter_self, hint, hlo] at h
        exact h.symm
      exact ⟨y, Semiconcept.ext hext hint⟩

/-- Wille's finite protoconcept representation theorem (part 2): for a finite double Boolean
algebra `D`, the largest pure subalgebra $\mathbf{D}_p$ is isomorphic to
$\underline{\mathfrak{H}}(\mathbb{K}_{\mathcal{AC}})$. -/
noncomputable def finitePureIsoSemiconcept [Finite D] :
    DoubleBooleanIso (PureSubalgebra D)
      (Semiconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
        atomCoatomRel) :=
  DoubleBooleanIso.ofBijective finitePureSemiconceptHom finitePureSemiconceptHom_bijective

@[simp, grind =] theorem finitePureIsoSemiconcept_apply_extent [Finite D]
    (x : PureSubalgebra D) :
    (finitePureIsoSemiconcept x).extent =
      { a : { a : InfSubalgebra D // IsAtom a } | a.1.1 ⊑ x.1 } := rfl

@[simp, grind =] theorem finitePureIsoSemiconcept_apply_intent [Finite D]
    (x : PureSubalgebra D) :
    (finitePureIsoSemiconcept x).intent =
      { b : { b : SupSubalgebra D // IsCoatom b } | x.1 ⊑ b.1.1 } := rfl

/-- Finite object-oriented protoconcept representation homomorphism
$h : \mathbf{D} \to \underline{\mathfrak{R}}(\mathbb{K}^c_{\mathcal{AC}})$ sending
$x \mapsto (\{a \in \mathcal{A}(\mathbf{D}_\sqcap) \mid a \not\sqsubseteq x\},
\{b \in \mathcal{C}(\mathbf{D}_\sqcup) \mid x \sqsubseteq b\})$. -/
def finiteOOProtoconceptHom [Finite D] :
    DoubleBooleanHom D
      (ObjOrientedProtoconcept { a : InfSubalgebra D // IsAtom a }
        { b : SupSubalgebra D // IsCoatom b } complAtomCoatomRel) :=
  Protoconcept.isoObjOrientedProtoconceptCompl.toHom.comp finiteProtoconceptHom

@[simp, grind =] theorem finiteOOProtoconceptHom_apply_extent [Finite D] (x : D) :
    (finiteOOProtoconceptHom x).extent =
      { a : { a : InfSubalgebra D // IsAtom a } | ¬ (a.1.1 ⊑ x) } := rfl

@[simp, grind =] theorem finiteOOProtoconceptHom_apply_intent [Finite D] (x : D) :
    (finiteOOProtoconceptHom x).intent =
      { b : { b : SupSubalgebra D // IsCoatom b } | x ⊑ b.1.1 } := rfl

/-- Finite object-oriented representation corollary (part 1): `finiteOOProtoconceptHom` is a
quasi-injective dBa homomorphism from `D` to
$\underline{\mathfrak{R}}(\mathbb{K}^c_{\mathcal{AC}})$. -/
theorem finiteOOProtoconceptHom_isQuasiInjective [Finite D] :
    (finiteOOProtoconceptHom (D := D)).IsQuasiInjective := fun x y ↦ by
  change x ⊑ y ↔
    Protoconcept.isoObjOrientedProtoconceptCompl (finiteProtoconceptHom x) ⊑
      Protoconcept.isoObjOrientedProtoconceptCompl (finiteProtoconceptHom y)
  rw [DoubleBooleanIso.map_dbaLE_iff]
  exact finiteProtoconceptHom_isQuasiInjective x y

/-- Finite object-oriented representation corollary (part 2): for a finite double Boolean
algebra `D`, the largest pure subalgebra $\mathbf{D}_p$ is isomorphic to
$\mathcal{S}(\mathbb{K}^c_{\mathcal{AC}})$. -/
noncomputable def finitePureIsoOOSemiconcept [Finite D] :
    DoubleBooleanIso (PureSubalgebra D)
      (ObjOrientedSemiconcept { a : InfSubalgebra D // IsAtom a }
        { b : SupSubalgebra D // IsCoatom b } complAtomCoatomRel) :=
  finitePureIsoSemiconcept.trans Semiconcept.isoObjOrientedSemiconceptCompl

@[simp, grind =] theorem finitePureIsoOOSemiconcept_apply_extent [Finite D]
    (x : PureSubalgebra D) :
    (finitePureIsoOOSemiconcept x).extent =
      { a : { a : InfSubalgebra D // IsAtom a } | ¬ (a.1.1 ⊑ x.1) } := rfl

@[simp, grind =] theorem finitePureIsoOOSemiconcept_apply_intent [Finite D]
    (x : PureSubalgebra D) :
    (finitePureIsoOOSemiconcept x).intent =
      { b : { b : SupSubalgebra D // IsCoatom b } | x.1 ⊑ b.1.1 } := rfl

/-- For a finite contextual double Boolean algebra `D`, `finiteProtoconceptHom` is injective. -/
theorem finiteProtoconceptHom_injective [Finite D] [DoubleBooleanAlgebra.IsContextual D] :
    Injective (finiteProtoconceptHom (D := D)) :=
  DoubleBooleanHom.injective_of_isQuasiInjective finiteProtoconceptHom_isQuasiInjective

/-- For a finite contextual double Boolean algebra `D`, `finiteOOProtoconceptHom` is injective. -/
theorem finiteOOProtoconceptHom_injective [Finite D] [DoubleBooleanAlgebra.IsContextual D] :
    Injective (finiteOOProtoconceptHom (D := D)) :=
  DoubleBooleanHom.injective_of_isQuasiInjective finiteOOProtoconceptHom_isQuasiInjective

/-- For a finite fully contextual double Boolean algebra `D`, `finiteProtoconceptHom` is a dBa
isomorphism onto $\underline{\mathfrak{P}}(\mathbb{K}_{\mathcal{AC}})$. -/
noncomputable def finiteFullyContextualIsoProtoconcept [Finite D]
    [DoubleBooleanAlgebra.IsFullyContextual D] :
    DoubleBooleanIso D
      (Protoconcept { a : InfSubalgebra D // IsAtom a } { b : SupSubalgebra D // IsCoatom b }
        atomCoatomRel) := by
  refine DoubleBooleanIso.ofBijective finiteProtoconceptHom
    ⟨finiteProtoconceptHom_injective, fun p ↦ ?_⟩
  have hp_inf : (p ⊓ p) ⊓ (p ⊓ p) = p ⊓ p := DoubleBooleanAlgebra.inf_idem_inf p p
  have hp_sup : (p ⊔ p) ⊔ (p ⊔ p) = p ⊔ p := DoubleBooleanAlgebra.sup_idem_sup p p
  let sInf : Semiconcept _ _ atomCoatomRel :=
    ⟨p.extent, upperPolar atomCoatomRel p.extent, Or.inl rfl⟩
  let sSup : Semiconcept _ _ atomCoatomRel :=
    ⟨lowerPolar atomCoatomRel p.intent, p.intent, Or.inr rfl⟩
  obtain ⟨x, hx⟩ := finitePureSemiconceptHom_bijective.2 sInf
  obtain ⟨y, hy⟩ := finitePureSemiconceptHom_bijective.2 sSup
  have hpx : finiteProtoconceptHom x.1 = p ⊓ p := by
    apply Protoconcept.ext
    · exact (congrArg Semiconcept.extent hx).trans (inter_self p.extent).symm
    · simp only [Protoconcept.inf_intent, inter_self]
      exact congrArg Semiconcept.intent hx
  have hpy : finiteProtoconceptHom y.1 = p ⊔ p := by
    apply Protoconcept.ext
    · simp only [Protoconcept.sup_extent, inter_self]
      exact congrArg Semiconcept.extent hy
    · exact (congrArg Semiconcept.intent hy).trans (inter_self p.intent).symm
  have hx_inf : x.1 ⊓ x.1 = x.1 := by
    apply finiteProtoconceptHom_injective
    rw [finiteProtoconceptHom.map_inf, hpx, hp_inf]
  have hy_sup : y.1 ⊔ y.1 = y.1 := by
    apply finiteProtoconceptHom_injective
    rw [finiteProtoconceptHom.map_sup, hpy, hp_sup]
  have hcompat : x.1 ⊔ x.1 = y.1 ⊓ y.1 := by
    apply finiteProtoconceptHom_injective
    rw [finiteProtoconceptHom.map_sup, finiteProtoconceptHom.map_inf, hpx, hpy]
    exact DoubleBooleanAlgebra.inf_self_sup_self p
  obtain ⟨d, ⟨hd_inf, hd_sup⟩, _⟩ :=
    DoubleBooleanAlgebra.IsFullyContextual.exists_unique_of_eq hx_inf hy_sup hcompat
  refine ⟨d, Protoconcept.ext ?_ ?_⟩
  · have hde := congrArg Protoconcept.extent (finiteProtoconceptHom.map_inf d d)
    rw [hd_inf, hpx] at hde
    simpa only [Protoconcept.inf_extent, inter_self] using hde.symm
  · have hdi := congrArg Protoconcept.intent (finiteProtoconceptHom.map_sup d d)
    rw [hd_sup, hpy] at hdi
    simpa only [Protoconcept.sup_intent, inter_self] using hdi.symm

/-- For a finite fully contextual double Boolean algebra `D`, `finiteOOProtoconceptHom` is a dBa
isomorphism onto $\underline{\mathfrak{R}}(\mathbb{K}^c_{\mathcal{AC}})$. -/
noncomputable def finiteFullyContextualIsoOOProtoconcept [Finite D]
    [DoubleBooleanAlgebra.IsFullyContextual D] :
    DoubleBooleanIso D
      (ObjOrientedProtoconcept { a : InfSubalgebra D // IsAtom a }
        { b : SupSubalgebra D // IsCoatom b } complAtomCoatomRel) :=
  finiteFullyContextualIsoProtoconcept.trans Protoconcept.isoObjOrientedProtoconceptCompl

end FiniteRepresentation

/-! ### Representation of pure double Boolean algebras -/

section PureRepresentation

variable {D : Type*} [DoubleBooleanAlgebra D] [IsPure D]

/-- Balbiani's semiconcept representation homomorphism
$h : \mathbf{D} \to \underline{\mathfrak{H}}(\mathbb{K}(\mathbf{D}))$ for a pure dBa, sending
$x \mapsto (F_x, I_x)$. -/
def pureSemiconceptHom :
    DoubleBooleanHom D (Semiconcept (PrimaryFilter D) (PrimaryIdeal D) standardRel) where
  toFun x :=
    { extent := PrimaryFilter.basicSet x
      intent := PrimaryIdeal.basicSet x
      upperPolar_eq_or_lowerPolar_eq := by
        rcases DoubleBooleanAlgebra.IsPure.inf_self_or_sup_self x with hx | hx
        · left
          rw [PrimaryFilter.upperPolar_basicSet, hx, PrimaryIdeal.basicSet_supPart]
        · right
          rw [PrimaryIdeal.lowerPolar_basicSet, hx, PrimaryFilter.basicSet_infPart] }
  map_inf' x y := Semiconcept.toProtoconcept_injective (standardProtoconceptHom.map_inf x y)
  map_sup' x y := Semiconcept.toProtoconcept_injective (standardProtoconceptHom.map_sup x y)
  map_neg' x := Semiconcept.toProtoconcept_injective (standardProtoconceptHom.map_neg x)
  map_opp' x := Semiconcept.toProtoconcept_injective (standardProtoconceptHom.map_opp x)
  map_top' := Semiconcept.toProtoconcept_injective standardProtoconceptHom.map_top
  map_bot' := Semiconcept.toProtoconcept_injective standardProtoconceptHom.map_bot

@[simp, grind =] theorem pureSemiconceptHom_apply_extent (x : D) :
    (pureSemiconceptHom x).extent = PrimaryFilter.basicSet x := rfl

@[simp, grind =] theorem pureSemiconceptHom_apply_intent (x : D) :
    (pureSemiconceptHom x).intent = PrimaryIdeal.basicSet x := rfl

/-- `pureSemiconceptHom` is quasi-injective. -/
theorem pureSemiconceptHom_isQuasiInjective :
    (pureSemiconceptHom (D := D)).IsQuasiInjective := fun x y ↦ by
  rw [Semiconcept.dbaLE_iff, pureSemiconceptHom_apply_extent, pureSemiconceptHom_apply_extent,
    pureSemiconceptHom_apply_intent, pureSemiconceptHom_apply_intent, dbaLE_iff_basicSet_subset]

/-- Balbiani's pure dBa representation theorem: `pureSemiconceptHom` is an injective dBa
homomorphism from a pure dBa `D` to $\underline{\mathfrak{H}}(\mathbb{K}(\mathbf{D}))$. -/
theorem pureSemiconceptHom_injective : Injective (pureSemiconceptHom (D := D)) :=
  DoubleBooleanHom.injective_of_isQuasiInjective pureSemiconceptHom_isQuasiInjective

/-- Canonical isomorphism between classical semiconcepts of `standardRel` and object-oriented
semiconcepts of `complStandardRel`. -/
private def standardSemiIsoOO :
    DoubleBooleanIso
      (Semiconcept (PrimaryFilter D) (PrimaryIdeal D) standardRel)
      (ObjOrientedSemiconcept (PrimaryFilter D) (PrimaryIdeal D) complStandardRel) :=
  Semiconcept.isoObjOrientedSemiconceptCompl.trans <|
    ObjOrientedSemiconcept.isoOfContextIso (Equiv.refl _) (Equiv.refl _)
      (fun F I ↦ (DoubleBooleanAlgebra.complStandardRel_iff_not_standardRel F I).symm)

private theorem standardSemiIsoOO_apply_pureSemiconceptHom (x : D) :
    (standardSemiIsoOO (pureSemiconceptHom x)).extent =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) ∧
    (standardSemiIsoOO (pureSemiconceptHom x)).intent = PrimaryIdeal.basicSet x := by
  refine ⟨?_, ?_⟩
  · change id '' (PrimaryFilter.basicSet x)ᶜ = _
    rw [image_id, PrimaryFilter.basicSet_compl]
  · change id '' PrimaryIdeal.basicSet x = _
    rw [image_id]

private theorem pureOOSemiconcept_cond (x : D) :
    objNec complStandardRel (PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x)) =
      PrimaryIdeal.basicSet x ∨
    propPos complStandardRel (PrimaryIdeal.basicSet x) =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) := by
  have h := (standardSemiIsoOO (pureSemiconceptHom x)).objNec_eq_or_propPos_eq
  have ⟨he, hi⟩ := standardSemiIsoOO_apply_pureSemiconceptHom x
  rwa [he, hi] at h

/-- Howlader–Banerjee's object-oriented semiconcept representation homomorphism
$h : \mathbf{D} \to \mathcal{S}(\mathbb{K}^c(\mathbf{D}))$ for a pure dBa, sending
$x \mapsto (F_{\neg x}, I_x)$. -/
def pureOOSemiconceptHom :
    DoubleBooleanHom D
      (ObjOrientedSemiconcept (PrimaryFilter D) (PrimaryIdeal D) complStandardRel) where
  toFun x :=
    { extent := PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x)
      intent := PrimaryIdeal.basicSet x
      objNec_eq_or_propPos_eq := by exact pureOOSemiconcept_cond x }
  map_inf' x y := ObjOrientedSemiconcept.toProtoconcept_injective
    (standardOOProtoconceptHom.map_inf x y)
  map_sup' x y := ObjOrientedSemiconcept.toProtoconcept_injective
    (standardOOProtoconceptHom.map_sup x y)
  map_neg' x := ObjOrientedSemiconcept.toProtoconcept_injective
    (standardOOProtoconceptHom.map_neg x)
  map_opp' x := ObjOrientedSemiconcept.toProtoconcept_injective
    (standardOOProtoconceptHom.map_opp x)
  map_top' := ObjOrientedSemiconcept.toProtoconcept_injective standardOOProtoconceptHom.map_top
  map_bot' := ObjOrientedSemiconcept.toProtoconcept_injective standardOOProtoconceptHom.map_bot

@[simp, grind =] theorem pureOOSemiconceptHom_apply_extent (x : D) :
    (pureOOSemiconceptHom x).extent =
      PrimaryFilter.basicSet (DoubleBooleanAlgebra.neg x) := rfl

@[simp, grind =] theorem pureOOSemiconceptHom_apply_intent (x : D) :
    (pureOOSemiconceptHom x).intent = PrimaryIdeal.basicSet x := rfl

private theorem pureOOSemiconceptHom_eq_iso_apply (x : D) :
    pureOOSemiconceptHom x = standardSemiIsoOO (pureSemiconceptHom x) :=
  ObjOrientedSemiconcept.ext (standardSemiIsoOO_apply_pureSemiconceptHom x).1.symm
    (standardSemiIsoOO_apply_pureSemiconceptHom x).2.symm

/-- `pureOOSemiconceptHom` is quasi-injective. -/
theorem pureOOSemiconceptHom_isQuasiInjective :
    (pureOOSemiconceptHom (D := D)).IsQuasiInjective := fun x y ↦ by
  rw [pureOOSemiconceptHom_eq_iso_apply x, pureOOSemiconceptHom_eq_iso_apply y,
    DoubleBooleanIso.map_dbaLE_iff]
  exact pureSemiconceptHom_isQuasiInjective x y

/-- Howlader–Banerjee's pure dBa object-oriented representation theorem: `pureOOSemiconceptHom`
is an injective dBa homomorphism from a pure dBa `D` to
$\mathcal{S}(\mathbb{K}^c(\mathbf{D}))$. -/
theorem pureOOSemiconceptHom_injective : Injective (pureOOSemiconceptHom (D := D)) :=
  DoubleBooleanHom.injective_of_isQuasiInjective pureOOSemiconceptHom_isQuasiInjective

end PureRepresentation

end Papers.arxiv_2103_11387

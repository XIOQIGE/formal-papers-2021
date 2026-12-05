module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó, "On
   Small Types in Univalent Foundations", arXiv:2111.00482 (v5),
   https://arxiv.org/abs/2111.00482, DOI: https://doi.org/10.46298/lmcs-19(2:8)2023. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2111_00482.DeltaCompletePosets

/-!
# Retract Lemmas and Largeness of Complete Posets (`arXiv:2111.00482v5`, Sections 4.3–4.4)

This module formalizes Sections 4.3 and 4.4 ("Retract Lemmas" and "Small Completeness with
Resizing") of Tom de Jong and Martín Hötzel Escardó, *On Small Types in Univalent Foundations*
(`arXiv:2111.00482v5`), keeping every proof constructive (all non-`DedekindReal` declarations avoid
`Classical.choice`, while the `DedekindReal` declarations depend on `Classical.choice` transitively
via Mathlib's `Rat` instances):

- The map $\Delta_{x,y} : \Omega_{\mathcal{V}} \to X$ (`deltaMap`), locally small posets
  (`LocallySmallOrder`) with examples $\Omega_{\mathcal{V}}$, $\Omega_{\lnot\lnot,\mathcal{V}}$,
  and $\mathcal{P}_{\mathcal{V}}(X)$ (for $X : \mathcal{V}$).
- The two Retract Lemmas: nontriviality of a locally small $\delta_{\mathcal{V}}$-complete poset
  is equivalent to $\Omega_{\lnot\lnot,\mathcal{V}} \hookrightarrow \Omega_{\mathcal{V}} \to X$
  being a section; positivity ($x \ll_{\delta} y$) is equivalent to $\Delta_{x,z}$ being a section
  for every $z \sqsupseteq y$.
- Main largeness and resizing equivalences: existence of a nontrivial (resp. positive) small
  $\delta_{\mathcal{V}}$-complete poset is equivalent to
  $\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{V}}$ (resp.
  $\Omega\text{-}\mathrm{Resizing}_{\mathcal{V}}$).
- Closure of decidable equality and $\lnot\lnot$-stable equality under retracts, concrete
  constructive examples of $\lnot\lnot$-stable equality ($\mathbb{N}$, $\mathbb{N} \to \mathbb{N}$,
  $\mathbb{N} \to \mathbb{N} \to \mathbb{N}$, the constructive Dedekind real numbers
  `DedekindReal`, and $\Omega_{\lnot\lnot,\mathcal{U}}$), exact equivalences between
  nontrivial/positive locally small $\delta_{\mathcal{V}}$-complete posets with decidable or
  $\lnot\lnot$-stable equality and (weak) excluded middle in $\mathcal{V}$, and constructive
  derivations of excluded middle from positive locally small $\delta_{\mathcal{V}}$-complete or
  bounded complete structures on those examples.
- Specialization of all four equivalences to $\mathcal{V}$-sup-lattices, $\mathcal{V}$-bounded
  complete posets, and $\mathcal{V}$-dcpos.
- Propositionally truncated ("unspecified") nontriviality and positivity, proving that the
  resizing equivalences persist via univalence (`subsingleton_smallQuot_of_isUnivalentId`) and
  that the decidable-equality equivalences persist directly.

## Main declarations

All declarations below live in `Papers.arxiv_2111_00482`:

- `deltaMap`, `LocallySmallOrder`
- `retraction_omegaNotNot_of_nontrivial`, `nontrivial_iff_deltaMap_omegaNotNot_isSection`
- `retraction_omega_of_strictlyBelow`, `positive_iff_forall_deltaMap_isSection`
- `SmallPoset`, `IsSmallPoset`
- `exists_nontrivial_small_deltaComplete_iff_omegaNotNotResizing`
- `exists_positive_small_deltaComplete_iff_omegaResizing`
- `decidableEq_of_retraction`, `notNotStableEq_of_retraction`
- `hasNotNotStableEq_nat`, `hasNotNotStableEq_fun_of_hasNotNotStableEq`
- `hasNotNotStableEq_nat_arrow`, `hasNotNotStableEq_nat_arrow2`, `OmegaNotNot.hasNotNotStableEq`
- `DedekindReal`, `DedekindReal.ofRat`, `DedekindReal.zero_ne_one`
- `DedekindReal.hasNotNotStableEq`
- `exists_nontrivial_locallySmall_decidableEq_iff_weakExcludedMiddle`
- `exists_positive_locallySmall_notNotStableEq_iff_excludedMiddleOmega`
- `exists_positive_locallySmall_decidableEq_iff_excludedMiddleOmegaType`
- `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_nat`
- `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_nat_arrow`
- `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_nat_arrow2`
- `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_dedekindReal`
- `excludedMiddleOmega_of_positive_locallySmall_boundedComplete_dedekindReal`
- `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_omegaNotNot`
- `excludedMiddleOmega_of_positive_omegaNotNot`, `OmegaNotNot.positivePoset_of_excludedMiddleOmega`
- `IsUnspecifiedNontrivial`, `IsUnspecifiedPositive`
- `smallQuot_omegaNotNot_of_unspecifiedNontrivial`, `smallQuot_omega_of_unspecifiedPositive`
- `exists_unspecifiedNontrivial_small_iff_smallQuot_omegaNotNot`
- `exists_unspecifiedPositive_small_iff_smallQuot_omega`

## Source correspondence

- Section 4.3 (Def 4.17 ($\Delta_{x,y}$), Def 4.18 (Locally smallness), Exs 4.19, Lem 4.20,
  Lem 4.21): `deltaMap`, `LocallySmallOrder`, `Omega.locallySmallOrder`,
  `OmegaNotNot.locallySmallOrder`, `Powerset.locallySmallOrder`,
  `retraction_omegaNotNot_of_nontrivial`, `nontrivial_iff_deltaMap_omegaNotNot_isSection`,
  `retraction_omega_of_strictlyBelow`, `positive_iff_forall_deltaMap_isSection`.
- Section 4.4 (Def 4.22 (Smallness), Thm 4.23, Lem 4.24, Exs 4.25, Thm 4.26, Thm 4.27 and its
  constructive consequences, Cor 4.28, Def 4.29, Thm 4.30, Thm 4.31): `SmallPoset`,
  `IsSmallPoset`, `omegaNotNotSmall_of_nontrivial_small`,
  `omegaSmall_of_positive_small`, `exists_nontrivial_small_deltaComplete_iff_omegaNotNotResizing`,
  `exists_positive_small_deltaComplete_iff_omegaResizing`, `decidableEq_of_retraction`,
  `notNotStableEq_of_retraction`, `hasNotNotStableEq_nat`,
  `hasNotNotStableEq_fun_of_hasNotNotStableEq`, `hasNotNotStableEq_nat_arrow`,
  `hasNotNotStableEq_nat_arrow2`, `OmegaNotNot.hasNotNotStableEq`, `DedekindReal`,
  `DedekindReal.ofRat`, `DedekindReal.zero_ne_one`, `DedekindReal.hasNotNotStableEq`,
  `exists_nontrivial_locallySmall_decidableEq_iff_weakExcludedMiddle`,
  `exists_positive_locallySmall_notNotStableEq_iff_excludedMiddleOmega`,
  `exists_positive_locallySmall_decidableEq_iff_excludedMiddleOmegaType`,
  `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_nat`,
  `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_nat_arrow`,
  `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_nat_arrow2`,
  `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_dedekindReal`,
  `excludedMiddleOmega_of_positive_locallySmall_boundedComplete_dedekindReal`,
  `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_omegaNotNot`,
  `excludedMiddleOmega_of_positive_omegaNotNot`,
  `OmegaNotNot.positivePoset_of_excludedMiddleOmega`, Corollary 4.28 specializations,
  `IsUnspecifiedNontrivial`, `IsUnspecifiedPositive`,
  `smallQuot_omegaNotNot_of_unspecifiedNontrivial`, `smallQuot_omega_of_unspecifiedPositive`,
  `exists_unspecifiedNontrivial_small_iff_smallQuot_omegaNotNot`,
  `exists_unspecifiedPositive_small_iff_smallQuot_omega`,
  `exists_unspecifiedNontrivial_locallySmall_decidableEq_iff_weakExcludedMiddle`,
  `exists_unspecifiedPositive_locallySmall_decidableEq_iff_excludedMiddleOmegaType`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_00482

universe v u w

/-! ### Section 4.3: Retract Lemmas -/

/-- For a $\delta_{\mathcal{V}}$-complete poset $(X, \sqsubseteq)$ and $x \sqsubseteq y$, the
map $\Delta_{x,y} : \Omega_{\mathcal{V}} \to X$ assigns $P \mapsto \bigvee \delta_{x,y,P}$. -/
def deltaMap {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) (P : Omega.{v}) : X :=
  (dc.deltaSup hxy P.Carrier).1

/-- Lower bound $x \sqsubseteq \Delta_{x,y}(P)$. -/
lemma left_le_deltaMap {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) (P : Omega.{v}) :
    x ≤ deltaMap dc hxy P :=
  le_deltaSup_left dc hxy P.Carrier

/-- Upper bound $\Delta_{x,y}(P) \sqsubseteq y$. -/
lemma deltaMap_le_right {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) (P : Omega.{v}) :
    deltaMap dc hxy P ≤ y :=
  deltaSup_le_right dc hxy P.Carrier

/-- If $\lnot P$, then $\Delta_{x,y}(P) = x$. -/
lemma deltaMap_eq_left_of_not {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) {P : Omega.{v}} (hP : ¬ P.Holds) :
    deltaMap dc hxy P = x :=
  deltaSup_eq_left_of_isEmpty dc hxy P.Carrier (fun h ↦ hP ((Omega.nonempty_carrier_iff P).mp h))

/-- If $P$ holds, then $\Delta_{x,y}(P) = y$. -/
lemma deltaMap_eq_right_of_holds {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) {P : Omega.{v}} (hP : P.Holds) :
    deltaMap dc hxy P = y :=
  deltaSup_eq_right_of_nonempty dc hxy P.Carrier ((Omega.nonempty_carrier_iff P).mpr hP)

@[simp]
lemma deltaMap_false {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) :
    deltaMap dc hxy Omega.false = x :=
  deltaMap_eq_left_of_not dc hxy Omega.holds_false.mp

@[simp]
lemma deltaMap_true {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) :
    deltaMap dc hxy Omega.true = y :=
  deltaMap_eq_right_of_holds dc hxy (Omega.holds_true.mpr trivial)

/-- A poset $(X, \sqsubseteq)$ is *locally $\mathcal{V}$-small* if its order relation has
$\mathcal{V}$-small values: a subsingleton-valued relation
${\sqsubseteq_{\mathcal{V}}} : X \to X \to \mathcal{V}$ equivalent to ${\sqsubseteq}$. -/
structure LocallySmallOrder (X : Type u) [PartialOrder X] : Type (max u (v + 1)) where
  /-- The $\mathcal{V}$-small order relation $x \sqsubseteq_{\mathcal{V}} y$. -/
  rel : X → X → Type v
  /-- Each value $x \sqsubseteq_{\mathcal{V}} y$ is a subsingleton. -/
  subsingleton : ∀ x y : X, Subsingleton (rel x y)
  /-- Equivalence $(x \sqsubseteq y) \simeq (x \sqsubseteq_{\mathcal{V}} y)$. -/
  equiv : ∀ x y : X, PLift (x ≤ y) ≃ rel x y

/-- View the locally $\mathcal{V}$-small order relation $x \sqsubseteq_{\mathcal{V}} y$ as an
element of $\Omega_{\mathcal{V}}$. -/
def LocallySmallOrder.leOmega {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (x y : X) : Omega.{v} :=
  have : Subsingleton (ls.rel x y) := ls.subsingleton x y
  Omega.ofType (ls.rel x y)

@[simp]
lemma LocallySmallOrder.holds_leOmega {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (x y : X) :
    (ls.leOmega x y).Holds ↔ x ≤ y := by
  have : Subsingleton (ls.rel x y) := ls.subsingleton x y
  change Nonempty (ls.rel x y) ↔ x ≤ y
  constructor
  · rintro ⟨r⟩
    exact ((ls.equiv x y).symm r).down
  · intro h
    exact ⟨ls.equiv x y ⟨h⟩⟩

/-- $\Omega_{\mathcal{V}}$ is locally $\mathcal{V}$-small. -/
def Omega.locallySmallOrder : LocallySmallOrder.{v, v + 1} Omega.{v} where
  rel P Q := P.Carrier → Q.Carrier
  subsingleton _ _ := inferInstance
  equiv _ _ :=
    equivOfSubsingleton
      (fun h hp ↦ Omega.toCarrier (h.down (Omega.ofCarrier hp)))
      (fun f ↦ ⟨fun hp ↦ Omega.ofCarrier (f (Omega.toCarrier hp))⟩)

/-- $\Omega_{\lnot\lnot,\mathcal{V}}$ is locally $\mathcal{V}$-small. -/
def OmegaNotNot.locallySmallOrder : LocallySmallOrder.{v, v + 1} OmegaNotNot.{v} where
  rel P Q := P.1.Carrier → Q.1.Carrier
  subsingleton _ _ := inferInstance
  equiv _ _ :=
    equivOfSubsingleton
      (fun h hp ↦ Omega.toCarrier (h.down (Omega.ofCarrier hp)))
      (fun f ↦ ⟨fun hp ↦ Omega.ofCarrier (f (Omega.toCarrier hp))⟩)

/-- For $X : \mathcal{V}$, the powerset $\mathcal{P}_{\mathcal{V}}(X)$ is locally
$\mathcal{V}$-small. -/
def Powerset.locallySmallOrder {X : Type v} :
    LocallySmallOrder.{v, v + 1} (Powerset.{v, v} X) where
  rel A B := ∀ x : X, (A x).Carrier → (B x).Carrier
  subsingleton _ _ := ⟨fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
  equiv A B :=
    have : Subsingleton (∀ x : X, (A x).Carrier → (B x).Carrier) :=
      ⟨fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
    equivOfSubsingleton
      (fun h x ha ↦ Omega.toCarrier (h.down x (Omega.ofCarrier ha)))
      (fun f ↦ ⟨fun x ha ↦ Omega.ofCarrier (f x (Omega.toCarrier ha))⟩)

/-- If $(X, \sqsubseteq)$ is a locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete
poset and $x \sqsubseteq y$ with $x \neq y$, then $\Omega_{\lnot\lnot,\mathcal{V}}$ is a
retract of $X$ via $P \mapsto \Delta_{x,y}(P)$ and
$z \mapsto (z \not\sqsubseteq_{\mathcal{V}} x)$. -/
def retraction_omegaNotNot_of_nontrivial {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) (hne : x ≠ y) :
    Retraction OmegaNotNot.{v} X where
  sectionMap P := deltaMap dc hxy P.1
  retraction z := OmegaNotNot.ofNot (ls.leOmega z x)
  retraction_section P := by
    apply OmegaNotNot.ext
    rw [OmegaNotNot.holds_ofNot, ls.holds_leOmega]
    constructor
    · intro hnot
      refine P.2 fun hnp ↦ hnot ?_
      rw [deltaMap_eq_left_of_not dc hxy hnp]
    · intro hp hle
      rw [deltaMap_eq_right_of_holds dc hxy hp] at hle
      exact hne (le_antisymm hxy hle)

/-- Retraction of a nontrivial locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete
poset onto $\Omega_{\lnot\lnot,\mathcal{V}}$, packaged on a `NontrivialPoset` witness. -/
def retraction_omegaNotNot_of_nontrivialPoset {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    (np : NontrivialPoset X) : Retraction OmegaNotNot.{v} X :=
  retraction_omegaNotNot_of_nontrivial ls dc np.le np.ne

/-- If
$\Omega_{\lnot\lnot,\mathcal{V}} \hookrightarrow \Omega_{\mathcal{V}} \xrightarrow{\Delta_{x,y}} X$
is a section, then $x \neq y$. -/
theorem ne_of_deltaMap_omegaNotNot_isSection {X : Type u} [PartialOrder X]
    (dc : DeltaComplete.{v, u} X) {x y : X} (hxy : x ≤ y)
    (hs : IsSection (fun P : OmegaNotNot.{v} ↦ deltaMap dc hxy P.1)) :
    x ≠ y := by
  intro heq
  have h0 : hs.1 x = OmegaNotNot.false :=
    (congrArg hs.1 (deltaMap_false dc hxy).symm).trans (hs.2 OmegaNotNot.false)
  have h1 : hs.1 y = OmegaNotNot.true :=
    (congrArg hs.1 (deltaMap_true dc hxy).symm).trans (hs.2 OmegaNotNot.true)
  exact OmegaNotNot.false_ne_true (h0.symm.trans ((congrArg hs.1 heq).trans h1))

/-- In a locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset, $x \sqsubseteq y$
witnesses nontriviality ($x \neq y$) if and only if
$\Omega_{\lnot\lnot,\mathcal{V}} \hookrightarrow \Omega_{\mathcal{V}} \xrightarrow{\Delta_{x,y}} X$
is a section. -/
theorem nontrivial_iff_deltaMap_omegaNotNot_isSection {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) :
    x ≠ y ↔ Nonempty (IsSection (fun P : OmegaNotNot.{v} ↦ deltaMap dc hxy P.1)) := by
  constructor
  · intro hne
    let R := retraction_omegaNotNot_of_nontrivial ls dc hxy hne
    exact ⟨⟨R.retraction, R.retraction_section⟩⟩
  · rintro ⟨hs⟩
    exact ne_of_deltaMap_omegaNotNot_isSection dc hxy hs

/-- If $x$ is strictly below $y$ in a locally $\mathcal{V}$-small
$\delta_{\mathcal{V}}$-complete poset, then for every $z \sqsupseteq y$,
$\Omega_{\mathcal{V}}$ is a retract of $X$ via $\Delta_{x,z}$ and
$w \mapsto (z \sqsubseteq_{\mathcal{V}} w)$. -/
def retraction_omega_of_strictlyBelow {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    {x y : X} (hsb : StrictlyBelow dc x y) {z : X} (hyz : y ≤ z) :
    Retraction Omega.{v} X where
  sectionMap := deltaMap dc (hsb.le.trans hyz)
  retraction w := ls.leOmega z w
  retraction_section P := by
    apply Omega.ext
    rw [ls.holds_leOmega]
    constructor
    · intro hle
      have heq : z = deltaMap dc (hsb.le.trans hyz) P :=
        le_antisymm hle (deltaMap_le_right dc (hsb.le.trans hyz) P)
      exact hsb.2 z hyz P heq
    · intro hp
      rw [deltaMap_eq_right_of_holds dc (hsb.le.trans hyz) hp]

/-- Retraction of a positive locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset
onto $\Omega_{\mathcal{V}}$, specialized to $z = y$ on a `PositivePoset` witness. -/
def retraction_omega_of_positivePoset {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    (pp : PositivePoset X dc) : Retraction Omega.{v} X :=
  retraction_omega_of_strictlyBelow ls dc pp.strictlyBelow le_rfl

/-- If $x \sqsubseteq y$ and $\Delta_{x,z}$ is a section for every $z \sqsupseteq y$, then $x$
is strictly below $y$. -/
theorem strictlyBelow_of_forall_deltaMap_isSection {X : Type u} [PartialOrder X]
    (dc : DeltaComplete.{v, u} X) {x y : X} (hxy : x ≤ y)
    (hs : ∀ (z : X) (hyz : y ≤ z), Nonempty (IsSection (deltaMap dc (hxy.trans hyz)))) :
    StrictlyBelow dc x y := by
  refine ⟨hxy, fun z hyz P heq ↦ ?_⟩
  obtain ⟨⟨r, hr⟩⟩ := hs z hyz
  have h1 : Omega.true = r z := by
    rw [← deltaMap_true dc (hxy.trans hyz)]
    exact (hr Omega.true).symm
  have h2 : r z = P := by
    rw [heq]
    exact hr P
  exact (Omega.eq_true_iff P).mp (h1.trans h2).symm

/-- In a locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset, $x \sqsubseteq y$
witnesses positivity ($x \ll_{\delta} y$) if and only if for every $z \sqsupseteq y$, the map
$\Delta_{x,z} : \Omega_{\mathcal{V}} \to X$ is a section. -/
theorem positive_iff_forall_deltaMap_isSection {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) :
    StrictlyBelow dc x y ↔
      ∀ (z : X) (hyz : y ≤ z), Nonempty (IsSection (deltaMap dc (hxy.trans hyz))) := by
  constructor
  · intro hsb z hyz
    let R := retraction_omega_of_strictlyBelow ls dc hsb hyz
    exact ⟨⟨R.retraction, R.retraction_section⟩⟩
  · exact strictlyBelow_of_forall_deltaMap_isSection dc hxy

/-! ### Section 4.4: Small Completeness with Resizing -/

/-- Type-level smallness of a poset: $(X, \sqsubseteq)$ is $\mathcal{V}$-small if it is locally
$\mathcal{V}$-small and its carrier is $\mathcal{V}$-small. -/
structure SmallPoset (X : Type u) [PartialOrder X] : Type (max u (v + 1)) where
  /-- Local $\mathcal{V}$-smallness of the order relation. -/
  locallySmall : LocallySmallOrder.{v, u} X
  /-- $\mathcal{V}$-smallness witness for the carrier $X$. -/
  smallCarrier : SmallType.{v, u} X

/-- Propositional smallness of a poset: $(X, \sqsubseteq)$ is $\mathcal{V}$-small if it is
locally $\mathcal{V}$-small and its carrier satisfies `Small.{v} X`. -/
def IsSmallPoset (X : Type u) [PartialOrder X] : Prop :=
  Nonempty (LocallySmallOrder.{v, u} X) ∧ Small.{v} X

/-- Inhabitedness of `SmallPoset X` coincides with the propositional predicate `IsSmallPoset X`. -/
theorem nonempty_smallPoset_iff_isSmallPoset (X : Type u) [PartialOrder X] :
    Nonempty (SmallPoset.{v, u} X) ↔ IsSmallPoset.{v, u} X := by
  constructor
  · rintro ⟨sp⟩
    exact ⟨⟨sp.locallySmall⟩, (nonempty_smallType_iff_small X).mp ⟨sp.smallCarrier⟩⟩
  · rintro ⟨⟨ls⟩, hX⟩
    obtain ⟨w⟩ := (nonempty_smallType_iff_small X).mpr hX
    exact ⟨⟨ls, w⟩⟩

/-- Constructive closure of `SmallType` under retracts of sets: if $X$ is a retract of $Y$ and
$Y' \simeq Y$, then $X \simeq \{ a : Y' \mid s(r(e(a))) = e(a) \}$. -/
def smallTypeOfRetraction {X : Type w} {Y : Type u}
    (S : Retraction X Y) (hY : SmallType.{v, u} Y) : SmallType.{v, w} X :=
  ⟨{ a : hY.1 // S.sectionMap (S.retraction (hY.2 a)) = hY.2 a },
    { toFun := fun p ↦ S.retraction (hY.2 p.1)
      invFun := fun x ↦
        ⟨hY.2.symm (S.sectionMap x), by rw [hY.2.apply_symm_apply, S.retraction_section]⟩
      left_inv := fun p ↦ Subtype.ext (by dsimp; rw [p.2, hY.2.symm_apply_apply])
      right_inv := fun x ↦ by dsimp; rw [hY.2.apply_symm_apply, S.retraction_section] }⟩

/-- From any nontrivial $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset (in any
carrier universe), $\Omega_{\lnot\lnot,\mathcal{V}}$ is constructively $\mathcal{V}$-small. -/
def omegaNotNotSmall_of_nontrivial_small {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (hX : SmallType.{v, u} X)
    (dc : DeltaComplete.{v, u} X) (np : NontrivialPoset X) :
    SmallType.{v, v + 1} OmegaNotNot.{v} :=
  smallTypeOfRetraction (retraction_omegaNotNot_of_nontrivialPoset ls dc np) hX

/-- From any positive $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset (in any carrier
universe), $\Omega_{\mathcal{V}}$ is constructively $\mathcal{V}$-small. -/
def omegaSmall_of_positive_small {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (hX : SmallType.{v, u} X)
    (dc : DeltaComplete.{v, u} X) (pp : PositivePoset X dc) :
    SmallType.{v, v + 1} Omega.{v} :=
  smallTypeOfRetraction (retraction_omega_of_positivePoset ls dc pp) hX

/-- Under $\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{V}}$,
$\Omega_{\lnot\lnot,\mathcal{V}}$ is a $\mathcal{V}$-small poset. -/
def OmegaNotNot.smallPoset_of_resizing (h : OmegaNotNotResizingSingle.{v}) :
    SmallPoset.{v, v + 1} OmegaNotNot.{v} where
  locallySmall := OmegaNotNot.locallySmallOrder
  smallCarrier := h

/-- Under $\Omega\text{-}\mathrm{Resizing}_{\mathcal{V}}$, $\Omega_{\mathcal{V}}$ is a
$\mathcal{V}$-small poset. -/
def Omega.smallPoset_of_resizing (h : OmegaResizingSingle.{v}) :
    SmallPoset.{v, v + 1} Omega.{v} where
  locallySmall := Omega.locallySmallOrder
  smallCarrier := h

/-- There is a nontrivial small $\delta_{\mathcal{V}}$-complete poset if and only if
$\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{V}}$ holds. -/
theorem exists_nontrivial_small_deltaComplete_iff_omegaNotNotResizing :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X),
      IsSmallPoset.{v, v + 1} X ∧ Nonempty (DeltaComplete.{v, v + 1} X) ∧
        Nonempty (NontrivialPoset X)) ↔
      OmegaNotNotResizingSingleProp.{v} := by
  constructor
  · rintro ⟨X, _, ⟨⟨ls⟩, hX⟩, ⟨dc⟩, ⟨np⟩⟩
    obtain ⟨w⟩ := (nonempty_smallType_iff_small X).mpr hX
    exact (nonempty_smallType_iff_small OmegaNotNot.{v}).mp
      ⟨omegaNotNotSmall_of_nontrivial_small ls w dc np⟩
  · intro hRes
    exact ⟨OmegaNotNot.{v}, inferInstance, ⟨⟨OmegaNotNot.locallySmallOrder⟩, hRes⟩,
      ⟨OmegaNotNot.deltaComplete⟩, ⟨OmegaNotNot.nontrivialPoset⟩⟩

/-- There is a positive small $\delta_{\mathcal{V}}$-complete poset if and only if
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{V}}$ holds. -/
theorem exists_positive_small_deltaComplete_iff_omegaResizing :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (dc : DeltaComplete.{v, v + 1} X),
      IsSmallPoset.{v, v + 1} X ∧ Nonempty (PositivePoset X dc)) ↔
      OmegaResizingSingleProp.{v} := by
  constructor
  · rintro ⟨X, _, dc, ⟨⟨ls⟩, hX⟩, ⟨pp⟩⟩
    obtain ⟨w⟩ := (nonempty_smallType_iff_small X).mpr hX
    exact (nonempty_smallType_iff_small Omega.{v}).mp
      ⟨omegaSmall_of_positive_small ls w dc pp⟩
  · intro hRes
    exact ⟨Omega.{v}, inferInstance, Omega.deltaComplete,
      ⟨⟨Omega.locallySmallOrder⟩, hRes⟩, ⟨Omega.positivePoset⟩⟩

/-! #### Retract Closure of Equality Properties and (Weak) Excluded Middle -/

/-- A type $X$ has $\lnot\lnot$-stable equality if $\lnot\lnot(x_1 = x_2) \to x_1 = x_2$ for all
$x_1, x_2 : X$. -/
def HasNotNotStableEq (X : Type u) : Prop :=
  ∀ x₁ x₂ : X, ¬¬ (x₁ = x₂) → x₁ = x₂

/-- Propositional decidable equality on $X$: $x_1 = x_2 \vee x_1 \neq x_2$ for all
$x_1, x_2 : X$. -/
def HasDecidableEqProp (X : Type u) : Prop :=
  ∀ x₁ x₂ : X, x₁ = x₂ ∨ x₁ ≠ x₂

/-- Types with decidable equality are constructively closed under retracts. -/
def decidableEq_of_retraction {X : Type u} {Y : Type w} (S : Retraction X Y) [DecidableEq Y] :
    DecidableEq X :=
  fun x₁ x₂ ↦
    match decEq (S.sectionMap x₁) (S.sectionMap x₂) with
    | isTrue h => isTrue (S.sectionMap_injective h)
    | isFalse h => isFalse fun hx ↦ h (congrArg S.sectionMap hx)

/-- Types with $\lnot\lnot$-stable equality are closed under retracts. -/
theorem notNotStableEq_of_retraction {X : Type u} {Y : Type w} (S : Retraction X Y)
    (hY : HasNotNotStableEq Y) : HasNotNotStableEq X :=
  fun x₁ x₂ hnn ↦
    S.sectionMap_injective <| hY (S.sectionMap x₁) (S.sectionMap x₂) fun hne ↦
      hnn fun hx ↦ hne (congrArg S.sectionMap hx)

/-- Decidable equality implies propositional decidable equality. -/
theorem hasDecidableEqProp_of_decidableEq {X : Type u} (hDec : DecidableEq X) :
    HasDecidableEqProp X :=
  fun x₁ x₂ ↦ match hDec x₁ x₂ with | isTrue h => Or.inl h | isFalse h => Or.inr h

/-- Propositional decidable equality implies $\lnot\lnot$-stable equality. -/
theorem hasNotNotStableEq_of_decidableEqProp {X : Type u} (h : HasDecidableEqProp X) :
    HasNotNotStableEq X :=
  fun x₁ x₂ hnn ↦ (h x₁ x₂).elim id fun hne ↦ False.elim (hnn hne)

/-- Type-level decidable equality implies $\lnot\lnot$-stable equality. -/
theorem hasNotNotStableEq_of_decidableEq {X : Type u} (hDec : DecidableEq X) :
    HasNotNotStableEq X :=
  hasNotNotStableEq_of_decidableEqProp (hasDecidableEqProp_of_decidableEq hDec)

/-- The natural numbers $\mathbb{N}$ constructively have $\lnot\lnot$-stable equality from
decidable equality. -/
theorem hasNotNotStableEq_nat : HasNotNotStableEq ℕ :=
  hasNotNotStableEq_of_decidableEq instDecidableEqNat

/-- Dependent function types whose codomains have $\lnot\lnot$-stable equality constructively have
$\lnot\lnot$-stable equality via function extensionality. -/
theorem hasNotNotStableEq_fun_of_hasNotNotStableEq {A : Type u} {B : A → Type w}
    (hB : ∀ a : A, HasNotNotStableEq (B a)) : HasNotNotStableEq (∀ a : A, B a) :=
  fun f g hnn ↦ funext fun a ↦ hB a (f a) (g a) fun hne ↦ hnn fun hfg ↦ hne (congrFun hfg a)

/-- The function type $\mathbb{N} \to \mathbb{N}$ constructively has $\lnot\lnot$-stable
equality. -/
theorem hasNotNotStableEq_nat_arrow : HasNotNotStableEq (ℕ → ℕ) :=
  hasNotNotStableEq_fun_of_hasNotNotStableEq fun _ ↦ hasNotNotStableEq_nat

/-- The function type $\mathbb{N} \to \mathbb{N} \to \mathbb{N}$ constructively has
$\lnot\lnot$-stable equality. -/
theorem hasNotNotStableEq_nat_arrow2 : HasNotNotStableEq (ℕ → ℕ → ℕ) :=
  hasNotNotStableEq_fun_of_hasNotNotStableEq fun _ ↦ hasNotNotStableEq_nat_arrow

/-- The type $\Omega_{\lnot\lnot,\mathcal{U}}$ of $\lnot\lnot$-stable propositions in any
universe $\mathcal{U}$ constructively has $\lnot\lnot$-stable equality. -/
theorem OmegaNotNot.hasNotNotStableEq : HasNotNotStableEq OmegaNotNot.{u} := by
  intro P Q hnn
  apply OmegaNotNot.ext
  constructor
  · intro hp
    exact Q.2 fun hnq ↦ hnn fun heq ↦ hnq (heq ▸ hp)
  · intro hq
    exact P.2 fun hnp ↦ hnn fun heq ↦ hnp (heq.symm ▸ hq)

/-- Constructive two-sided Dedekind real numbers via inhabited, rounded, disjoint, and located
lower and upper rational cuts in $\Omega_{\mathcal{U}_0}$. -/
@[ext]
structure DedekindReal : Type 1 where
  /-- The lower cut $L : \mathbb{Q} \to \Omega_{\mathcal{U}_0}$. -/
  lower : ℚ → Omega.{0}
  /-- The upper cut $U : \mathbb{Q} \to \Omega_{\mathcal{U}_0}$. -/
  upper : ℚ → Omega.{0}
  /-- The lower cut is inhabited. -/
  lower_inhabited : ∃ q : ℚ, (lower q).Holds
  /-- The upper cut is inhabited. -/
  upper_inhabited : ∃ q : ℚ, (upper q).Holds
  /-- Roundedness of the lower cut: $q \in L \iff \exists r > q,\, r \in L$. -/
  lower_rounded : ∀ q : ℚ, (lower q).Holds ↔ ∃ r : ℚ, q < r ∧ (lower r).Holds
  /-- Roundedness of the upper cut: $q \in U \iff \exists r < q,\, r \in U$. -/
  upper_rounded : ∀ q : ℚ, (upper q).Holds ↔ ∃ r : ℚ, r < q ∧ (upper r).Holds
  /-- Disjointness: $q \in L$ and $r \in U$ imply $q < r$. -/
  disjoint : ∀ q r : ℚ, (lower q).Holds → (upper r).Holds → q < r
  /-- Locatedness: for every $q < r$, either $q \in L$ or $r \in U$. -/
  located : ∀ q r : ℚ, q < r → (lower q).Holds ∨ (upper r).Holds

private lemma rat_lt_midpoint {a b : ℚ} (h : a < b) : a < (a + b) / 2 :=
  calc
    a = (a + a) * 2⁻¹ := by
      rw [← div_eq_mul_inv, ← mul_two, mul_div_cancel_right₀ a two_ne_zero]
    _ < (a + b) * 2⁻¹ :=
      mul_lt_mul_of_pos_right (add_lt_add_right h a) (inv_pos.mpr zero_lt_two)
    _ = (a + b) / 2 := (div_eq_mul_inv _ _).symm

private lemma rat_midpoint_lt {a b : ℚ} (h : a < b) : (a + b) / 2 < b :=
  calc
    (a + b) / 2 = (a + b) * 2⁻¹ := div_eq_mul_inv _ _
    _ < (b + b) * 2⁻¹ :=
      mul_lt_mul_of_pos_right (add_lt_add_left h b) (inv_pos.mpr zero_lt_two)
    _ = b := by
      rw [← div_eq_mul_inv, ← mul_two, mul_div_cancel_right₀ b two_ne_zero]

/-- Embed a rational number $x : \mathbb{Q}$ as a constructive Dedekind real number. -/
def DedekindReal.ofRat (x : ℚ) : DedekindReal where
  lower q := Omega.ofType (PLift (q < x))
  upper q := Omega.ofType (PLift (x < q))
  lower_inhabited := ⟨x - 1, (Omega.holds_ofType _).mpr ⟨⟨sub_one_lt x⟩⟩⟩
  upper_inhabited := ⟨x + 1, (Omega.holds_ofType _).mpr ⟨⟨lt_add_one x⟩⟩⟩
  lower_rounded q := by
    simp only [Omega.holds_ofType]
    constructor
    · rintro ⟨⟨hqx⟩⟩
      exact ⟨(q + x) / 2, rat_lt_midpoint hqx, ⟨⟨rat_midpoint_lt hqx⟩⟩⟩
    · rintro ⟨r, hqr, ⟨⟨hrx⟩⟩⟩
      exact ⟨⟨lt_trans hqr hrx⟩⟩
  upper_rounded q := by
    simp only [Omega.holds_ofType]
    constructor
    · rintro ⟨⟨hxq⟩⟩
      exact ⟨(x + q) / 2, rat_midpoint_lt hxq, ⟨⟨rat_lt_midpoint hxq⟩⟩⟩
    · rintro ⟨r, hrq, ⟨⟨hxr⟩⟩⟩
      exact ⟨⟨lt_trans hxr hrq⟩⟩
  disjoint q r hq hr := by
    simp only [Omega.holds_ofType] at hq hr
    obtain ⟨⟨hqx⟩⟩ := hq
    obtain ⟨⟨hxr⟩⟩ := hr
    exact lt_trans hqx hxr
  located q r hqr := by
    simp only [Omega.holds_ofType]
    exact if hqx : q < x then Or.inl ⟨⟨hqx⟩⟩ else Or.inr ⟨⟨lt_of_le_of_lt (not_lt.mp hqx) hqr⟩⟩

/-- Lower cut membership of `DedekindReal.ofRat x`. -/
@[simp]
lemma DedekindReal.holds_ofRat_lower (x q : ℚ) :
    ((DedekindReal.ofRat x).lower q).Holds ↔ q < x := by
  simp only [DedekindReal.ofRat, Omega.holds_ofType]
  exact ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Upper cut membership of `DedekindReal.ofRat x`. -/
@[simp]
lemma DedekindReal.holds_ofRat_upper (x q : ℚ) :
    ((DedekindReal.ofRat x).upper q).Holds ↔ x < q := by
  simp only [DedekindReal.ofRat, Omega.holds_ofType]
  exact ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Non-degeneracy witness for `DedekindReal`: `0 ≠ 1`. -/
theorem DedekindReal.zero_ne_one : DedekindReal.ofRat 0 ≠ DedekindReal.ofRat 1 := by
  intro h
  have hlt : ((DedekindReal.ofRat 0).lower 0).Holds := by
    rw [h, DedekindReal.holds_ofRat_lower]
    exact zero_lt_one
  exact lt_irrefl (0 : ℚ) ((DedekindReal.holds_ofRat_lower 0 0).mp hlt)

/-- The type of constructive Dedekind real numbers constructively has $\lnot\lnot$-stable
equality. -/
theorem DedekindReal.hasNotNotStableEq : HasNotNotStableEq DedekindReal := by
  intro x y hnn
  apply DedekindReal.ext <;> funext q <;> apply Omega.ext
  · constructor
    · intro hxq
      obtain ⟨r, hqr, hxr⟩ := (x.lower_rounded q).mp hxq
      rcases y.located q r hqr with hyq | hyr
      · exact hyq
      · exact False.elim (hnn fun heq ↦ lt_irrefl r (y.disjoint r r (heq ▸ hxr) hyr))
    · intro hyq
      obtain ⟨r, hqr, hyr⟩ := (y.lower_rounded q).mp hyq
      rcases x.located q r hqr with hxq | hxr
      · exact hxq
      · exact False.elim (hnn fun heq ↦ lt_irrefl r (x.disjoint r r (heq.symm ▸ hyr) hxr))
  · constructor
    · intro hxq
      obtain ⟨r, hrq, hxr⟩ := (x.upper_rounded q).mp hxq
      rcases y.located r q hrq with hyr | hyq
      · exact False.elim (hnn fun heq ↦ lt_irrefl r (y.disjoint r r hyr (heq ▸ hxr)))
      · exact hyq
    · intro hyq
      obtain ⟨r, hrq, hyr⟩ := (y.upper_rounded q).mp hyq
      rcases x.located r q hrq with hxr | hxq
      · exact False.elim (hnn fun heq ↦ lt_irrefl r (x.disjoint r r hxr (heq.symm ▸ hyr)))
      · exact hxq

/-- Decidable equality on $\Omega_{\lnot\lnot,\mathcal{V}}$ yields decidability of all
$\lnot\lnot$-stable propositions in $\mathcal{V}$. -/
def notNotStableDecidable_of_decidableEq_omegaNotNot (h : DecidableEq OmegaNotNot.{v}) :
    NotNotStableDecidable.{v} :=
  fun P ↦
    match h P OmegaNotNot.true with
    | isTrue heq =>
      Sum.inl (Omega.toCarrier ((Omega.eq_true_iff P.1).mp (congrArg Subtype.val heq)))
    | isFalse hne =>
      Sum.inr fun hp ↦
        False.elim (hne (Subtype.ext ((Omega.eq_true_iff P.1).mpr (Omega.ofCarrier hp))))

/-- Decidable equality on $\Omega_{\lnot\lnot,\mathcal{V}}$ yields weak excluded middle in
$\mathcal{V}$. -/
def weakExcludedMiddle_of_decidableEq_omegaNotNot (h : DecidableEq OmegaNotNot.{v}) :
    WeakExcludedMiddleType.{v} :=
  weakExcludedMiddleTypeEquivNotNotStableDecidable.symm
    (notNotStableDecidable_of_decidableEq_omegaNotNot h)

/-- Weak excluded middle in $\mathcal{V}$ constructively gives decidable equality on
$\Omega_{\lnot\lnot,\mathcal{V}}$. -/
def decidableEq_omegaNotNot_of_weakExcludedMiddle (wem : WeakExcludedMiddleType.{v}) :
    DecidableEq OmegaNotNot.{v} :=
  let e := omegaNotNotEquivBoolOfWeakExcludedMiddle wem
  fun P Q ↦
    match decEq (e.symm P) (e.symm Q) with
    | isTrue h => isTrue (e.symm.injective h)
    | isFalse h => isFalse fun hPQ ↦ h (congrArg e.symm hPQ)

/-- $\Omega_{\lnot\lnot,\mathcal{V}}$ has decidable equality if and only if weak excluded middle
holds in $\mathcal{V}$. -/
theorem nonempty_decidableEq_omegaNotNot_iff_weakExcludedMiddle :
    Nonempty (DecidableEq OmegaNotNot.{v}) ↔ Nonempty WeakExcludedMiddleType.{v} :=
  ⟨fun ⟨h⟩ ↦ ⟨weakExcludedMiddle_of_decidableEq_omegaNotNot h⟩,
   fun ⟨wem⟩ ↦ ⟨decidableEq_omegaNotNot_of_weakExcludedMiddle wem⟩⟩

/-- From any nontrivial locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset with
decidable equality (in any carrier universe), weak excluded middle holds in $\mathcal{V}$. -/
def weakExcludedMiddle_of_nontrivial_locallySmall_decidableEq {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    (np : NontrivialPoset X) [DecidableEq X] :
    WeakExcludedMiddleType.{v} :=
  weakExcludedMiddle_of_decidableEq_omegaNotNot
    (decidableEq_of_retraction (retraction_omegaNotNot_of_nontrivialPoset ls dc np))

/-- There is a nontrivial locally small $\delta_{\mathcal{V}}$-complete poset with decidable
equality if and only if weak excluded middle holds in $\mathcal{V}$. -/
theorem exists_nontrivial_locallySmall_decidableEq_iff_weakExcludedMiddle :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (DeltaComplete.{v, v + 1} X) ∧
        Nonempty (NontrivialPoset X) ∧ Nonempty (DecidableEq X)) ↔
      Nonempty WeakExcludedMiddleType.{v} := by
  constructor
  · rintro ⟨X, _, ⟨ls⟩, ⟨dc⟩, ⟨np⟩, ⟨hDec⟩⟩
    exact ⟨@weakExcludedMiddle_of_nontrivial_locallySmall_decidableEq X _ ls dc np hDec⟩
  · rintro ⟨wem⟩
    exact ⟨OmegaNotNot.{v}, inferInstance, ⟨OmegaNotNot.locallySmallOrder⟩,
      ⟨OmegaNotNot.deltaComplete⟩, ⟨OmegaNotNot.nontrivialPoset⟩,
      ⟨decidableEq_omegaNotNot_of_weakExcludedMiddle wem⟩⟩

/-- $\lnot\lnot$-stable equality on $\Omega_{\mathcal{V}}$ implies `ExcludedMiddleOmega`
constructively. -/
theorem excludedMiddleOmega_of_notNotStableEq_omega (h : HasNotNotStableEq Omega.{v}) :
    ExcludedMiddleOmega.{v} := by
  rw [excludedMiddleOmega_iff_notNotStableOmega]
  intro P hnn
  have hnnEq : ¬¬ (P = Omega.true) := fun hne ↦ hnn fun hp ↦ hne ((Omega.eq_true_iff P).mpr hp)
  exact (Omega.eq_true_iff P).mp (h P Omega.true hnnEq)

/-- `ExcludedMiddleOmega` constructively yields propositional decidable equality on
$\Omega_{\mathcal{V}}$. -/
theorem hasDecidableEqProp_omega_of_excludedMiddleOmega (em : ExcludedMiddleOmega.{v}) :
    HasDecidableEqProp Omega.{v} := by
  intro P Q
  cases em P with
  | inl hp =>
    cases em Q with
    | inl hq => exact Or.inl (Omega.ext ⟨fun _ ↦ hq, fun _ ↦ hp⟩)
    | inr hnq => exact Or.inr fun h ↦ hnq (h ▸ hp)
  | inr hnp =>
    cases em Q with
    | inl hq => exact Or.inr fun h ↦ hnp (h.symm ▸ hq)
    | inr hnq =>
      exact Or.inl (Omega.ext ⟨fun hp ↦ False.elim (hnp hp), fun hq ↦ False.elim (hnq hq)⟩)

/-- Decidable equality on $\Omega_{\mathcal{V}}$ constructively yields `ExcludedMiddleOmegaType`. -/
def excludedMiddleOmegaType_of_decidableEq_omega (h : DecidableEq Omega.{v}) :
    ExcludedMiddleOmegaType.{v} :=
  fun P ↦
    match h P Omega.true with
    | isTrue heq => Sum.inl (Omega.toCarrier ((Omega.eq_true_iff P).mp heq))
    | isFalse hne =>
      Sum.inr fun hp ↦ False.elim (hne ((Omega.eq_true_iff P).mpr (Omega.ofCarrier hp)))

/-- `ExcludedMiddleOmegaType` constructively yields decidable equality on $\Omega_{\mathcal{V}}$. -/
def decidableEq_omega_of_excludedMiddleOmegaType (em : ExcludedMiddleOmegaType.{v}) :
    DecidableEq Omega.{v} :=
  fun P Q ↦
    match em P, em Q with
    | Sum.inl hp, Sum.inl hq =>
      isTrue (Omega.ext ⟨fun _ ↦ Omega.ofCarrier hq, fun _ ↦ Omega.ofCarrier hp⟩)
    | Sum.inl hp, Sum.inr hnq =>
      isFalse fun h ↦ PEmpty.elim (hnq (Omega.toCarrier (h ▸ Omega.ofCarrier hp)))
    | Sum.inr hnp, Sum.inl hq =>
      isFalse fun h ↦ PEmpty.elim (hnp (Omega.toCarrier (h.symm ▸ Omega.ofCarrier hq)))
    | Sum.inr hnp, Sum.inr hnq =>
      isTrue (Omega.ext ⟨fun hp ↦ PEmpty.elim (hnp (Omega.toCarrier hp)),
        fun hq ↦ PEmpty.elim (hnq (Omega.toCarrier hq))⟩)

/-- `ExcludedMiddleType` constructively yields decidable equality on $\Omega_{\mathcal{V}}$. -/
def decidableEq_omega_of_excludedMiddleType (em : ExcludedMiddleType.{v}) :
    DecidableEq Omega.{v} :=
  decidableEq_omega_of_excludedMiddleOmegaType fun P ↦ em P.Carrier

/-- $\Omega_{\mathcal{V}}$ has decidable equality if and only if `ExcludedMiddleOmegaType`
holds. -/
theorem nonempty_decidableEq_omega_iff_excludedMiddleOmegaType :
    Nonempty (DecidableEq Omega.{v}) ↔ Nonempty ExcludedMiddleOmegaType.{v} :=
  ⟨fun ⟨h⟩ ↦ ⟨excludedMiddleOmegaType_of_decidableEq_omega h⟩,
   fun ⟨em⟩ ↦ ⟨decidableEq_omega_of_excludedMiddleOmegaType em⟩⟩

/-- From any positive locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset with
$\lnot\lnot$-stable equality (in any carrier universe), `ExcludedMiddleOmega` holds in
$\mathcal{V}$. -/
theorem excludedMiddleOmega_of_positive_locallySmall_notNotStableEq {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    (pp : PositivePoset X dc) (hEq : HasNotNotStableEq X) :
    ExcludedMiddleOmega.{v} :=
  excludedMiddleOmega_of_notNotStableEq_omega
    (notNotStableEq_of_retraction (retraction_omega_of_positivePoset ls dc pp) hEq)

/-- From any positive locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset with
decidable equality (in any carrier universe), `ExcludedMiddleOmegaType` holds in
$\mathcal{V}$. -/
def excludedMiddleOmegaType_of_positive_locallySmall_decidableEq {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    (pp : PositivePoset X dc) [DecidableEq X] :
    ExcludedMiddleOmegaType.{v} :=
  excludedMiddleOmegaType_of_decidableEq_omega
    (decidableEq_of_retraction (retraction_omega_of_positivePoset ls dc pp))

/-- There is a positive locally small $\delta_{\mathcal{V}}$-complete poset with
$\lnot\lnot$-stable equality if and only if excluded middle (`ExcludedMiddleOmega`) holds in
$\mathcal{V}$. -/
theorem exists_positive_locallySmall_notNotStableEq_iff_excludedMiddleOmega :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (dc : DeltaComplete.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (PositivePoset X dc) ∧
        HasNotNotStableEq X) ↔
      ExcludedMiddleOmega.{v} := by
  constructor
  · rintro ⟨X, _, dc, ⟨ls⟩, ⟨pp⟩, hEq⟩
    exact excludedMiddleOmega_of_positive_locallySmall_notNotStableEq ls dc pp hEq
  · intro em
    exact ⟨Omega.{v}, inferInstance, Omega.deltaComplete, ⟨Omega.locallySmallOrder⟩,
      ⟨Omega.positivePoset⟩,
      hasNotNotStableEq_of_decidableEqProp (hasDecidableEqProp_omega_of_excludedMiddleOmega em)⟩

/-- There is a positive locally small $\delta_{\mathcal{V}}$-complete poset with propositional
decidable equality if and only if excluded middle (`ExcludedMiddleOmega`) holds in
$\mathcal{V}$. -/
theorem exists_positive_locallySmall_decidableEqProp_iff_excludedMiddleOmega :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (dc : DeltaComplete.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (PositivePoset X dc) ∧
        HasDecidableEqProp X) ↔
      ExcludedMiddleOmega.{v} := by
  constructor
  · rintro ⟨X, _, dc, ⟨ls⟩, ⟨pp⟩, hDec⟩
    exact excludedMiddleOmega_of_positive_locallySmall_notNotStableEq ls dc pp
      (hasNotNotStableEq_of_decidableEqProp hDec)
  · intro em
    exact ⟨Omega.{v}, inferInstance, Omega.deltaComplete, ⟨Omega.locallySmallOrder⟩,
      ⟨Omega.positivePoset⟩, hasDecidableEqProp_omega_of_excludedMiddleOmega em⟩

/-- Existence of a positive locally small $\delta_{\mathcal{V}}$-complete poset with
$\lnot\lnot$-stable equality is equivalent to existence of one with propositional decidable
equality. -/
theorem exists_positive_locallySmall_notNotStableEq_iff_decidableEqProp :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (dc : DeltaComplete.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (PositivePoset X dc) ∧
        HasNotNotStableEq X) ↔
      (∃ (X : Type (v + 1)) (_ : PartialOrder X) (dc : DeltaComplete.{v, v + 1} X),
        Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (PositivePoset X dc) ∧
          HasDecidableEqProp X) :=
  exists_positive_locallySmall_notNotStableEq_iff_excludedMiddleOmega.trans
    exists_positive_locallySmall_decidableEqProp_iff_excludedMiddleOmega.symm

/-- There is a positive locally small $\delta_{\mathcal{V}}$-complete poset with type-level
decidable equality if and only if `ExcludedMiddleOmegaType` holds in $\mathcal{V}$. -/
theorem exists_positive_locallySmall_decidableEq_iff_excludedMiddleOmegaType :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (dc : DeltaComplete.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (PositivePoset X dc) ∧
        Nonempty (DecidableEq X)) ↔
      Nonempty ExcludedMiddleOmegaType.{v} := by
  constructor
  · rintro ⟨X, _, dc, ⟨ls⟩, ⟨pp⟩, ⟨hDec⟩⟩
    exact ⟨@excludedMiddleOmegaType_of_positive_locallySmall_decidableEq X _ ls dc pp hDec⟩
  · rintro ⟨em⟩
    exact ⟨Omega.{v}, inferInstance, Omega.deltaComplete, ⟨Omega.locallySmallOrder⟩,
      ⟨Omega.positivePoset⟩, ⟨decidableEq_omega_of_excludedMiddleOmegaType em⟩⟩

/-- Constructively, if $\mathbb{N}$ can be equipped with the structure of a positive locally
$\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset, then excluded middle holds in
$\mathcal{V}$. -/
theorem excludedMiddleOmega_of_positive_locallySmall_deltaComplete_nat
    {po : PartialOrder ℕ} (ls : LocallySmallOrder.{v, 0} ℕ)
    (dc : DeltaComplete.{v, 0} ℕ) (pp : PositivePoset ℕ dc) :
    ExcludedMiddleOmega.{v} :=
  @excludedMiddleOmega_of_positive_locallySmall_notNotStableEq.{v, 0}
    ℕ po ls dc pp hasNotNotStableEq_nat

/-- Constructively, if $\mathbb{N} \to \mathbb{N}$ can be equipped with the structure of a
positive locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset, then excluded middle
holds in $\mathcal{V}$. -/
theorem excludedMiddleOmega_of_positive_locallySmall_deltaComplete_nat_arrow
    {po : PartialOrder (ℕ → ℕ)} (ls : LocallySmallOrder.{v, 0} (ℕ → ℕ))
    (dc : DeltaComplete.{v, 0} (ℕ → ℕ)) (pp : PositivePoset (ℕ → ℕ) dc) :
    ExcludedMiddleOmega.{v} :=
  @excludedMiddleOmega_of_positive_locallySmall_notNotStableEq.{v, 0}
    (ℕ → ℕ) po ls dc pp hasNotNotStableEq_nat_arrow

/-- Constructively, if $\mathbb{N} \to \mathbb{N} \to \mathbb{N}$ can be equipped with the
structure of a positive locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset, then
excluded middle holds in $\mathcal{V}$. -/
theorem excludedMiddleOmega_of_positive_locallySmall_deltaComplete_nat_arrow2
    {po : PartialOrder (ℕ → ℕ → ℕ)} (ls : LocallySmallOrder.{v, 0} (ℕ → ℕ → ℕ))
    (dc : DeltaComplete.{v, 0} (ℕ → ℕ → ℕ)) (pp : PositivePoset (ℕ → ℕ → ℕ) dc) :
    ExcludedMiddleOmega.{v} :=
  @excludedMiddleOmega_of_positive_locallySmall_notNotStableEq.{v, 0}
    (ℕ → ℕ → ℕ) po ls dc pp hasNotNotStableEq_nat_arrow2

/-- Constructively, if the type of Dedekind real numbers can be equipped with the structure of a
positive locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset, then excluded middle
holds in $\mathcal{V}$. -/
theorem excludedMiddleOmega_of_positive_locallySmall_deltaComplete_dedekindReal
    {po : PartialOrder DedekindReal} (ls : LocallySmallOrder.{v, 1} DedekindReal)
    (dc : DeltaComplete.{v, 1} DedekindReal) (pp : PositivePoset DedekindReal dc) :
    ExcludedMiddleOmega.{v} :=
  @excludedMiddleOmega_of_positive_locallySmall_notNotStableEq.{v, 1}
    DedekindReal po ls dc pp DedekindReal.hasNotNotStableEq

/-- Constructively, if the type of Dedekind real numbers can be equipped with the structure of a
positive locally $\mathcal{V}$-small $\mathcal{V}$-bounded complete poset, then excluded middle
holds in $\mathcal{V}$. -/
theorem excludedMiddleOmega_of_positive_locallySmall_boundedComplete_dedekindReal
    {po : PartialOrder DedekindReal} (ls : LocallySmallOrder.{v, 1} DedekindReal)
    (bc : BoundedComplete.{v, 1} DedekindReal)
    (pp : PositivePoset DedekindReal bc.toDeltaComplete) :
    ExcludedMiddleOmega.{v} :=
  excludedMiddleOmega_of_positive_locallySmall_deltaComplete_dedekindReal
    ls bc.toDeltaComplete pp

/-- Constructively, if $\Omega_{\lnot\lnot,\mathcal{U}}$ can be equipped with the structure of a
positive locally $\mathcal{V}$-small $\delta_{\mathcal{V}}$-complete poset, then excluded middle
holds in $\mathcal{V}$. -/
theorem excludedMiddleOmega_of_positive_locallySmall_deltaComplete_omegaNotNot
    {po : PartialOrder OmegaNotNot.{u}}
    (ls : LocallySmallOrder.{v, u + 1} OmegaNotNot.{u})
    (dc : DeltaComplete.{v, u + 1} OmegaNotNot.{u})
    (pp : PositivePoset OmegaNotNot.{u} dc) :
    ExcludedMiddleOmega.{v} :=
  @excludedMiddleOmega_of_positive_locallySmall_notNotStableEq.{v, u + 1}
    OmegaNotNot.{u} po ls dc pp OmegaNotNot.hasNotNotStableEq

/-- Constructively, if $\Omega_{\lnot\lnot,\mathcal{V}}$ with its standard
$\delta_{\mathcal{V}}$-complete poset structure is positive, then excluded middle holds in
$\mathcal{V}$. -/
theorem excludedMiddleOmega_of_positive_omegaNotNot
    (pp : PositivePoset OmegaNotNot.{v} OmegaNotNot.deltaComplete) :
    ExcludedMiddleOmega.{v} :=
  excludedMiddleOmega_of_positive_locallySmall_deltaComplete_omegaNotNot
    OmegaNotNot.locallySmallOrder OmegaNotNot.deltaComplete pp

/-- Under excluded middle (`ExcludedMiddleOmega`), $\Omega_{\lnot\lnot,\mathcal{V}}$ is
constructively a positive poset, witnessed by
$\mathsf{0}_{\mathcal{V}} \ll_{\delta} \mathsf{1}_{\mathcal{V}}$. -/
def OmegaNotNot.positivePoset_of_excludedMiddleOmega (em : ExcludedMiddleOmega.{v}) :
    PositivePoset OmegaNotNot.{v} OmegaNotNot.deltaComplete where
  lo := OmegaNotNot.false
  hi := OmegaNotNot.true
  strictlyBelow :=
    (strictlyBelow_iff_le_and_ne_of_excludedMiddleOmega
      OmegaNotNot.deltaComplete em OmegaNotNot.false OmegaNotNot.true).mpr
      ⟨bot_le, OmegaNotNot.false_ne_true⟩

/-! #### Corollary 4.28: Specializations to Sup-Lattices, Bounded Complete Posets, and DCPOs -/

/-- There is a nontrivial small $\mathcal{V}$-sup-lattice if and only if
$\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{V}}$ holds. -/
theorem exists_nontrivial_small_supLattice_iff_omegaNotNotResizing :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X),
      IsSmallPoset.{v, v + 1} X ∧ Nonempty (SupLattice.{v, v + 1} X) ∧
        Nonempty (NontrivialPoset X)) ↔
      OmegaNotNotResizingSingleProp.{v} := by
  constructor
  · rintro ⟨X, _, hSmall, ⟨sl⟩, hnt⟩
    exact exists_nontrivial_small_deltaComplete_iff_omegaNotNotResizing.mp
      ⟨X, inferInstance, hSmall, ⟨sl.toDeltaComplete⟩, hnt⟩
  · intro hRes
    exact ⟨OmegaNotNot.{v}, inferInstance, ⟨⟨OmegaNotNot.locallySmallOrder⟩, hRes⟩,
      ⟨OmegaNotNot.supLattice⟩, ⟨OmegaNotNot.nontrivialPoset⟩⟩

/-- There is a nontrivial small $\mathcal{V}$-bounded complete poset if and only if
$\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{V}}$ holds. -/
theorem exists_nontrivial_small_boundedComplete_iff_omegaNotNotResizing :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X),
      IsSmallPoset.{v, v + 1} X ∧ Nonempty (BoundedComplete.{v, v + 1} X) ∧
        Nonempty (NontrivialPoset X)) ↔
      OmegaNotNotResizingSingleProp.{v} := by
  constructor
  · rintro ⟨X, _, hSmall, ⟨bc⟩, hnt⟩
    exact exists_nontrivial_small_deltaComplete_iff_omegaNotNotResizing.mp
      ⟨X, inferInstance, hSmall, ⟨bc.toDeltaComplete⟩, hnt⟩
  · intro hRes
    exact ⟨OmegaNotNot.{v}, inferInstance, ⟨⟨OmegaNotNot.locallySmallOrder⟩, hRes⟩,
      ⟨OmegaNotNot.supLattice.toBoundedComplete⟩, ⟨OmegaNotNot.nontrivialPoset⟩⟩

/-- There is a nontrivial small $\mathcal{V}$-dcpo if and only if
$\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{V}}$ holds. -/
theorem exists_nontrivial_small_dcpo_iff_omegaNotNotResizing :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X),
      IsSmallPoset.{v, v + 1} X ∧ Nonempty (DCPO.{v, v + 1} X) ∧
        Nonempty (NontrivialPoset X)) ↔
      OmegaNotNotResizingSingleProp.{v} := by
  constructor
  · rintro ⟨X, _, hSmall, ⟨D⟩, hnt⟩
    exact exists_nontrivial_small_deltaComplete_iff_omegaNotNotResizing.mp
      ⟨X, inferInstance, hSmall, ⟨D.toDeltaComplete⟩, hnt⟩
  · intro hRes
    exact ⟨OmegaNotNot.{v}, inferInstance, ⟨⟨OmegaNotNot.locallySmallOrder⟩, hRes⟩,
      ⟨OmegaNotNot.supLattice.toDCPO⟩, ⟨OmegaNotNot.nontrivialPoset⟩⟩

/-- There is a positive small $\mathcal{V}$-sup-lattice if and only if
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{V}}$ holds. -/
theorem exists_positive_small_supLattice_iff_omegaResizing :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (sl : SupLattice.{v, v + 1} X),
      IsSmallPoset.{v, v + 1} X ∧ Nonempty (PositivePoset X sl.toDeltaComplete)) ↔
      OmegaResizingSingleProp.{v} := by
  constructor
  · rintro ⟨X, _, sl, hSmall, hpp⟩
    exact exists_positive_small_deltaComplete_iff_omegaResizing.mp
      ⟨X, inferInstance, sl.toDeltaComplete, hSmall, hpp⟩
  · intro hRes
    exact ⟨Omega.{v}, inferInstance, Omega.supLattice,
      ⟨⟨Omega.locallySmallOrder⟩, hRes⟩, ⟨Omega.positivePoset⟩⟩

/-- There is a positive small $\mathcal{V}$-bounded complete poset if and only if
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{V}}$ holds. -/
theorem exists_positive_small_boundedComplete_iff_omegaResizing :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (bc : BoundedComplete.{v, v + 1} X),
      IsSmallPoset.{v, v + 1} X ∧ Nonempty (PositivePoset X bc.toDeltaComplete)) ↔
      OmegaResizingSingleProp.{v} := by
  constructor
  · rintro ⟨X, _, bc, hSmall, hpp⟩
    exact exists_positive_small_deltaComplete_iff_omegaResizing.mp
      ⟨X, inferInstance, bc.toDeltaComplete, hSmall, hpp⟩
  · intro hRes
    have hEq : Omega.supLattice.{v}.toBoundedComplete.toDeltaComplete = Omega.deltaComplete :=
      Subsingleton.elim _ _
    exact ⟨Omega.{v}, inferInstance, Omega.supLattice.toBoundedComplete,
      ⟨⟨Omega.locallySmallOrder⟩, hRes⟩, ⟨hEq ▸ Omega.positivePoset⟩⟩

/-- There is a positive small $\mathcal{V}$-dcpo if and only if
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{V}}$ holds. -/
theorem exists_positive_small_dcpo_iff_omegaResizing :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (D : DCPO.{v, v + 1} X),
      IsSmallPoset.{v, v + 1} X ∧ Nonempty (PositivePoset X D.toDeltaComplete)) ↔
      OmegaResizingSingleProp.{v} := by
  constructor
  · rintro ⟨X, _, D, hSmall, hpp⟩
    exact exists_positive_small_deltaComplete_iff_omegaResizing.mp
      ⟨X, inferInstance, D.toDeltaComplete, hSmall, hpp⟩
  · intro hRes
    have hEq : Omega.supLattice.{v}.toDCPO.toDeltaComplete = Omega.deltaComplete :=
      Subsingleton.elim _ _
    exact ⟨Omega.{v}, inferInstance, Omega.supLattice.toDCPO,
      ⟨⟨Omega.locallySmallOrder⟩, hRes⟩, ⟨hEq ▸ Omega.positivePoset⟩⟩

/-- There is a nontrivial locally small $\mathcal{V}$-sup-lattice with decidable equality if and
only if weak excluded middle holds in $\mathcal{V}$. -/
theorem exists_nontrivial_locallySmall_supLattice_decidableEq_iff_weakExcludedMiddle :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (SupLattice.{v, v + 1} X) ∧
        Nonempty (NontrivialPoset X) ∧ Nonempty (DecidableEq X)) ↔
      Nonempty WeakExcludedMiddleType.{v} := by
  constructor
  · rintro ⟨X, _, hls, ⟨sl⟩, hnt, hDec⟩
    exact exists_nontrivial_locallySmall_decidableEq_iff_weakExcludedMiddle.mp
      ⟨X, inferInstance, hls, ⟨sl.toDeltaComplete⟩, hnt, hDec⟩
  · rintro ⟨wem⟩
    exact ⟨OmegaNotNot.{v}, inferInstance, ⟨OmegaNotNot.locallySmallOrder⟩,
      ⟨OmegaNotNot.supLattice⟩, ⟨OmegaNotNot.nontrivialPoset⟩,
      ⟨decidableEq_omegaNotNot_of_weakExcludedMiddle wem⟩⟩

/-- There is a nontrivial locally small $\mathcal{V}$-bounded complete poset with decidable
equality if and only if weak excluded middle holds in $\mathcal{V}$. -/
theorem exists_nontrivial_locallySmall_boundedComplete_decidableEq_iff_weakExcludedMiddle :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (BoundedComplete.{v, v + 1} X) ∧
        Nonempty (NontrivialPoset X) ∧ Nonempty (DecidableEq X)) ↔
      Nonempty WeakExcludedMiddleType.{v} := by
  constructor
  · rintro ⟨X, _, hls, ⟨bc⟩, hnt, hDec⟩
    exact exists_nontrivial_locallySmall_decidableEq_iff_weakExcludedMiddle.mp
      ⟨X, inferInstance, hls, ⟨bc.toDeltaComplete⟩, hnt, hDec⟩
  · rintro ⟨wem⟩
    exact ⟨OmegaNotNot.{v}, inferInstance, ⟨OmegaNotNot.locallySmallOrder⟩,
      ⟨OmegaNotNot.supLattice.toBoundedComplete⟩, ⟨OmegaNotNot.nontrivialPoset⟩,
      ⟨decidableEq_omegaNotNot_of_weakExcludedMiddle wem⟩⟩

/-- There is a nontrivial locally small $\mathcal{V}$-dcpo with decidable equality if and only
if weak excluded middle holds in $\mathcal{V}$. -/
theorem exists_nontrivial_locallySmall_dcpo_decidableEq_iff_weakExcludedMiddle :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (DCPO.{v, v + 1} X) ∧
        Nonempty (NontrivialPoset X) ∧ Nonempty (DecidableEq X)) ↔
      Nonempty WeakExcludedMiddleType.{v} := by
  constructor
  · rintro ⟨X, _, hls, ⟨D⟩, hnt, hDec⟩
    exact exists_nontrivial_locallySmall_decidableEq_iff_weakExcludedMiddle.mp
      ⟨X, inferInstance, hls, ⟨D.toDeltaComplete⟩, hnt, hDec⟩
  · rintro ⟨wem⟩
    exact ⟨OmegaNotNot.{v}, inferInstance, ⟨OmegaNotNot.locallySmallOrder⟩,
      ⟨OmegaNotNot.supLattice.toDCPO⟩, ⟨OmegaNotNot.nontrivialPoset⟩,
      ⟨decidableEq_omegaNotNot_of_weakExcludedMiddle wem⟩⟩

/-- There is a positive locally small $\mathcal{V}$-sup-lattice with type-level decidable
equality if and only if `ExcludedMiddleOmegaType` holds in $\mathcal{V}$. -/
theorem exists_positive_locallySmall_supLattice_decidableEq_iff_excludedMiddleOmegaType :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (sl : SupLattice.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧
        Nonempty (PositivePoset X sl.toDeltaComplete) ∧ Nonempty (DecidableEq X)) ↔
      Nonempty ExcludedMiddleOmegaType.{v} := by
  constructor
  · rintro ⟨X, _, sl, hls, hpp, hDec⟩
    exact exists_positive_locallySmall_decidableEq_iff_excludedMiddleOmegaType.mp
      ⟨X, inferInstance, sl.toDeltaComplete, hls, hpp, hDec⟩
  · rintro ⟨em⟩
    exact ⟨Omega.{v}, inferInstance, Omega.supLattice, ⟨Omega.locallySmallOrder⟩,
      ⟨Omega.positivePoset⟩, ⟨decidableEq_omega_of_excludedMiddleOmegaType em⟩⟩

/-- There is a positive locally small $\mathcal{V}$-bounded complete poset with type-level
decidable equality if and only if `ExcludedMiddleOmegaType` holds in $\mathcal{V}$. -/
theorem exists_positive_locallySmall_boundedComplete_decidableEq_iff_excludedMiddleOmegaType :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (bc : BoundedComplete.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧
        Nonempty (PositivePoset X bc.toDeltaComplete) ∧ Nonempty (DecidableEq X)) ↔
      Nonempty ExcludedMiddleOmegaType.{v} := by
  constructor
  · rintro ⟨X, _, bc, hls, hpp, hDec⟩
    exact exists_positive_locallySmall_decidableEq_iff_excludedMiddleOmegaType.mp
      ⟨X, inferInstance, bc.toDeltaComplete, hls, hpp, hDec⟩
  · rintro ⟨em⟩
    have hEq : Omega.supLattice.{v}.toBoundedComplete.toDeltaComplete = Omega.deltaComplete :=
      Subsingleton.elim _ _
    exact ⟨Omega.{v}, inferInstance, Omega.supLattice.toBoundedComplete,
      ⟨Omega.locallySmallOrder⟩, ⟨hEq ▸ Omega.positivePoset⟩,
      ⟨decidableEq_omega_of_excludedMiddleOmegaType em⟩⟩

/-- There is a positive locally small $\mathcal{V}$-dcpo with type-level decidable equality if
and only if `ExcludedMiddleOmegaType` holds in $\mathcal{V}$. -/
theorem exists_positive_locallySmall_dcpo_decidableEq_iff_excludedMiddleOmegaType :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (D : DCPO.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧
        Nonempty (PositivePoset X D.toDeltaComplete) ∧ Nonempty (DecidableEq X)) ↔
      Nonempty ExcludedMiddleOmegaType.{v} := by
  constructor
  · rintro ⟨X, _, D, hls, hpp, hDec⟩
    exact exists_positive_locallySmall_decidableEq_iff_excludedMiddleOmegaType.mp
      ⟨X, inferInstance, D.toDeltaComplete, hls, hpp, hDec⟩
  · rintro ⟨em⟩
    have hEq : Omega.supLattice.{v}.toDCPO.toDeltaComplete = Omega.deltaComplete :=
      Subsingleton.elim _ _
    exact ⟨Omega.{v}, inferInstance, Omega.supLattice.toDCPO,
      ⟨Omega.locallySmallOrder⟩, ⟨hEq ▸ Omega.positivePoset⟩,
      ⟨decidableEq_omega_of_excludedMiddleOmegaType em⟩⟩

/-- There is a positive locally small $\mathcal{V}$-sup-lattice with $\lnot\lnot$-stable
equality if and only if `ExcludedMiddleOmega` holds in $\mathcal{V}$. -/
theorem exists_positive_locallySmall_supLattice_notNotStableEq_iff_excludedMiddleOmega :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (sl : SupLattice.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧
        Nonempty (PositivePoset X sl.toDeltaComplete) ∧ HasNotNotStableEq X) ↔
      ExcludedMiddleOmega.{v} := by
  constructor
  · rintro ⟨X, _, sl, hls, hpp, hEq⟩
    exact exists_positive_locallySmall_notNotStableEq_iff_excludedMiddleOmega.mp
      ⟨X, inferInstance, sl.toDeltaComplete, hls, hpp, hEq⟩
  · intro em
    exact ⟨Omega.{v}, inferInstance, Omega.supLattice, ⟨Omega.locallySmallOrder⟩,
      ⟨Omega.positivePoset⟩,
      hasNotNotStableEq_of_decidableEqProp (hasDecidableEqProp_omega_of_excludedMiddleOmega em)⟩

/-- There is a positive locally small $\mathcal{V}$-bounded complete poset with
$\lnot\lnot$-stable equality if and only if `ExcludedMiddleOmega` holds in $\mathcal{V}$. -/
theorem exists_positive_locallySmall_boundedComplete_notNotStableEq_iff_excludedMiddleOmega :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (bc : BoundedComplete.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧
        Nonempty (PositivePoset X bc.toDeltaComplete) ∧ HasNotNotStableEq X) ↔
      ExcludedMiddleOmega.{v} := by
  constructor
  · rintro ⟨X, _, bc, hls, hpp, hEq⟩
    exact exists_positive_locallySmall_notNotStableEq_iff_excludedMiddleOmega.mp
      ⟨X, inferInstance, bc.toDeltaComplete, hls, hpp, hEq⟩
  · intro em
    have hEq : Omega.supLattice.{v}.toBoundedComplete.toDeltaComplete = Omega.deltaComplete :=
      Subsingleton.elim _ _
    exact ⟨Omega.{v}, inferInstance, Omega.supLattice.toBoundedComplete,
      ⟨Omega.locallySmallOrder⟩, ⟨hEq ▸ Omega.positivePoset⟩,
      hasNotNotStableEq_of_decidableEqProp (hasDecidableEqProp_omega_of_excludedMiddleOmega em)⟩

/-- There is a positive locally small $\mathcal{V}$-dcpo with $\lnot\lnot$-stable equality if
and only if `ExcludedMiddleOmega` holds in $\mathcal{V}$. -/
theorem exists_positive_locallySmall_dcpo_notNotStableEq_iff_excludedMiddleOmega :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (D : DCPO.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧
        Nonempty (PositivePoset X D.toDeltaComplete) ∧ HasNotNotStableEq X) ↔
      ExcludedMiddleOmega.{v} := by
  constructor
  · rintro ⟨X, _, D, hls, hpp, hEq⟩
    exact exists_positive_locallySmall_notNotStableEq_iff_excludedMiddleOmega.mp
      ⟨X, inferInstance, D.toDeltaComplete, hls, hpp, hEq⟩
  · intro em
    have hEq : Omega.supLattice.{v}.toDCPO.toDeltaComplete = Omega.deltaComplete :=
      Subsingleton.elim _ _
    exact ⟨Omega.{v}, inferInstance, Omega.supLattice.toDCPO,
      ⟨Omega.locallySmallOrder⟩, ⟨hEq ▸ Omega.positivePoset⟩,
      hasNotNotStableEq_of_decidableEqProp (hasDecidableEqProp_omega_of_excludedMiddleOmega em)⟩

/-! #### Unspecified (Propositionally Truncated) Nontriviality and Positivity -/

/-- A poset $(X, \sqsubseteq)$ is *nontrivial in an unspecified way* if
$\|\mathrm{NontrivialPoset}\,X\|$ is inhabited. -/
def IsUnspecifiedNontrivial (X : Type u) [PartialOrder X] : Type u :=
  Trunc (NontrivialPoset X)

/-- Unspecified nontriviality is a proposition (subsingleton). -/
instance instSubsingletonIsUnspecifiedNontrivial {X : Type u} [PartialOrder X] :
    Subsingleton (IsUnspecifiedNontrivial X) :=
  inferInstanceAs (Subsingleton (Trunc (NontrivialPoset X)))

/-- A $\delta_{\mathcal{V}}$-complete poset $(X, \sqsubseteq)$ is *positive in an unspecified
way* if $\|\mathrm{PositivePoset}\,X\,dc\|$ is inhabited. -/
def IsUnspecifiedPositive {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X) : Type u :=
  Trunc (PositivePoset X dc)

/-- Unspecified positivity is a proposition (subsingleton). -/
instance instSubsingletonIsUnspecifiedPositive {X : Type u} [PartialOrder X]
    (dc : DeltaComplete.{v, u} X) : Subsingleton (IsUnspecifiedPositive dc) :=
  inferInstanceAs (Subsingleton (Trunc (PositivePoset X dc)))

/-- Exact constructive equivalence between `IsUnspecifiedNontrivial X` and the iterated
truncated existential $\exists_{x : X} \exists_{y : X} ((x \sqsubseteq y) \times (x \neq y))$. -/
def isUnspecifiedNontrivialEquivMereExists (X : Type u) [PartialOrder X] :
    IsUnspecifiedNontrivial X ≃
      MereExists fun x : X ↦ MereExists fun y : X ↦ ULift.{u} (PLift (x ≤ y ∧ x ≠ y)) :=
  equivOfSubsingleton
    (truncElim fun np ↦ MereExists.mk np.lo (MereExists.mk np.hi ⟨⟨np.le, np.ne⟩⟩))
    (fun h ↦ h.elim fun x hy ↦ hy.elim fun y hxy ↦
      Trunc.mk ⟨x, y, hxy.down.down.1, hxy.down.down.2⟩)

/-- Under univalence (`IsUnivalentId idToEquiv`), `SmallQuot idToEquiv OmegaNotNot.{v}` is a
subsingleton, so any small $\delta_{\mathcal{V}}$-complete poset that is nontrivial in an
unspecified way constructively yields an element of `SmallQuot idToEquiv OmegaNotNot.{v}`. -/
def smallQuot_omegaNotNot_of_unspecifiedNontrivial
    {IdV : Type v → Type v → Type (v + 1)}
    {idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂)}
    (hUniv : IsUnivalentId idToEquiv)
    {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (hX : SmallType.{v, u} X)
    (dc : DeltaComplete.{v, u} X) (hnt : IsUnspecifiedNontrivial X) :
    SmallQuot idToEquiv OmegaNotNot.{v} :=
  have : Subsingleton (SmallQuot idToEquiv OmegaNotNot.{v}) :=
    subsingleton_smallQuot_of_isUnivalentId hUniv OmegaNotNot.{v}
  truncElim
    (fun np ↦ SmallQuot.mk idToEquiv (omegaNotNotSmall_of_nontrivial_small ls hX dc np))
    hnt

/-- Under univalence (`IsUnivalentId idToEquiv`), `SmallQuot idToEquiv Omega.{v}` is a
subsingleton, so any small $\delta_{\mathcal{V}}$-complete poset that is positive in an
unspecified way constructively yields an element of `SmallQuot idToEquiv Omega.{v}`. -/
def smallQuot_omega_of_unspecifiedPositive
    {IdV : Type v → Type v → Type (v + 1)}
    {idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂)}
    (hUniv : IsUnivalentId idToEquiv)
    {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (hX : SmallType.{v, u} X)
    (dc : DeltaComplete.{v, u} X) (hp : IsUnspecifiedPositive dc) :
    SmallQuot idToEquiv Omega.{v} :=
  have : Subsingleton (SmallQuot idToEquiv Omega.{v}) :=
    subsingleton_smallQuot_of_isUnivalentId hUniv Omega.{v}
  truncElim
    (fun pp ↦ SmallQuot.mk idToEquiv (omegaSmall_of_positive_small ls hX dc pp))
    hp

/-- Assuming univalence (`IsUnivalentId idToEquiv`), there is a small
$\delta_{\mathcal{V}}$-complete poset that is nontrivial in an unspecified way if and only if
`SmallQuot idToEquiv OmegaNotNot.{v}` is inhabited (equivalently
$\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{V}}$). -/
theorem exists_unspecifiedNontrivial_small_iff_smallQuot_omegaNotNot
    {IdV : Type v → Type v → Type (v + 1)}
    {idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂)}
    (hUniv : IsUnivalentId idToEquiv) :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X),
      IsSmallPoset.{v, v + 1} X ∧ Nonempty (DeltaComplete.{v, v + 1} X) ∧
        Nonempty (IsUnspecifiedNontrivial X)) ↔
      Nonempty (SmallQuot idToEquiv OmegaNotNot.{v}) := by
  constructor
  · rintro ⟨X, _, ⟨⟨ls⟩, hX⟩, ⟨dc⟩, ⟨hnt⟩⟩
    obtain ⟨w⟩ := (nonempty_smallType_iff_small X).mpr hX
    exact ⟨smallQuot_omegaNotNot_of_unspecifiedNontrivial hUniv ls w dc hnt⟩
  · intro hq
    have hRes : Small.{v} OmegaNotNot.{v} := (nonempty_smallQuot_iff_small idToEquiv _).mp hq
    exact ⟨OmegaNotNot.{v}, inferInstance, ⟨⟨OmegaNotNot.locallySmallOrder⟩, hRes⟩,
      ⟨OmegaNotNot.deltaComplete⟩, ⟨Trunc.mk OmegaNotNot.nontrivialPoset⟩⟩

/-- Assuming univalence (`IsUnivalentId idToEquiv`), there is a small
$\delta_{\mathcal{V}}$-complete poset that is positive in an unspecified way if and only if
`SmallQuot idToEquiv Omega.{v}` is inhabited (equivalently
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{V}}$). -/
theorem exists_unspecifiedPositive_small_iff_smallQuot_omega
    {IdV : Type v → Type v → Type (v + 1)}
    {idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂)}
    (hUniv : IsUnivalentId idToEquiv) :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (dc : DeltaComplete.{v, v + 1} X),
      IsSmallPoset.{v, v + 1} X ∧ Nonempty (IsUnspecifiedPositive dc)) ↔
      Nonempty (SmallQuot idToEquiv Omega.{v}) := by
  constructor
  · rintro ⟨X, _, dc, ⟨⟨ls⟩, hX⟩, ⟨hp⟩⟩
    obtain ⟨w⟩ := (nonempty_smallType_iff_small X).mpr hX
    exact ⟨smallQuot_omega_of_unspecifiedPositive hUniv ls w dc hp⟩
  · intro hq
    have hRes : Small.{v} Omega.{v} := (nonempty_smallQuot_iff_small idToEquiv _).mp hq
    exact ⟨Omega.{v}, inferInstance, Omega.deltaComplete,
      ⟨⟨Omega.locallySmallOrder⟩, hRes⟩, ⟨Trunc.mk Omega.positivePoset⟩⟩

/-- Since `WeakExcludedMiddleType` is a subsingleton, truncation elimination directly yields
weak excluded middle from an unspecified-nontrivial locally small $\delta_{\mathcal{V}}$-complete
poset with decidable equality. -/
def weakExcludedMiddle_of_unspecifiedNontrivial_locallySmall_decidableEq
    {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    (hnt : IsUnspecifiedNontrivial X) [DecidableEq X] :
    WeakExcludedMiddleType.{v} :=
  truncElim (fun np ↦ weakExcludedMiddle_of_nontrivial_locallySmall_decidableEq ls dc np) hnt

/-- There is a locally small $\delta_{\mathcal{V}}$-complete poset with decidable equality that
is nontrivial in an unspecified way if and only if weak excluded middle holds in
$\mathcal{V}$. -/
theorem exists_unspecifiedNontrivial_locallySmall_decidableEq_iff_weakExcludedMiddle :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (DeltaComplete.{v, v + 1} X) ∧
        Nonempty (IsUnspecifiedNontrivial X) ∧ Nonempty (DecidableEq X)) ↔
      Nonempty WeakExcludedMiddleType.{v} := by
  constructor
  · rintro ⟨X, _, ⟨ls⟩, ⟨dc⟩, ⟨hnt⟩, ⟨hDec⟩⟩
    exact ⟨@weakExcludedMiddle_of_unspecifiedNontrivial_locallySmall_decidableEq X _ ls dc hnt hDec⟩
  · rintro ⟨wem⟩
    exact ⟨OmegaNotNot.{v}, inferInstance, ⟨OmegaNotNot.locallySmallOrder⟩,
      ⟨OmegaNotNot.deltaComplete⟩, ⟨Trunc.mk OmegaNotNot.nontrivialPoset⟩,
      ⟨decidableEq_omegaNotNot_of_weakExcludedMiddle wem⟩⟩

/-- Since `ExcludedMiddleOmegaType` is a subsingleton, truncation elimination directly yields
`ExcludedMiddleOmegaType` from an unspecified-positive locally small
$\delta_{\mathcal{V}}$-complete poset with decidable equality. -/
def excludedMiddleOmegaType_of_unspecifiedPositive_locallySmall_decidableEq
    {X : Type u} [PartialOrder X]
    (ls : LocallySmallOrder.{v, u} X) (dc : DeltaComplete.{v, u} X)
    (hp : IsUnspecifiedPositive dc) [DecidableEq X] :
    ExcludedMiddleOmegaType.{v} :=
  truncElim (fun pp ↦ excludedMiddleOmegaType_of_positive_locallySmall_decidableEq ls dc pp) hp

/-- There is a locally small $\delta_{\mathcal{V}}$-complete poset with decidable equality that
is positive in an unspecified way if and only if `ExcludedMiddleOmegaType` holds in
$\mathcal{V}$. -/
theorem exists_unspecifiedPositive_locallySmall_decidableEq_iff_excludedMiddleOmegaType :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (dc : DeltaComplete.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (IsUnspecifiedPositive dc) ∧
        Nonempty (DecidableEq X)) ↔
      Nonempty ExcludedMiddleOmegaType.{v} := by
  constructor
  · rintro ⟨X, _, dc, ⟨ls⟩, ⟨hp⟩, ⟨hDec⟩⟩
    exact ⟨@excludedMiddleOmegaType_of_unspecifiedPositive_locallySmall_decidableEq
      X _ ls dc hp hDec⟩
  · rintro ⟨em⟩
    exact ⟨Omega.{v}, inferInstance, Omega.deltaComplete, ⟨Omega.locallySmallOrder⟩,
      ⟨Trunc.mk Omega.positivePoset⟩, ⟨decidableEq_omega_of_excludedMiddleOmegaType em⟩⟩

/-- There is a locally small $\delta_{\mathcal{V}}$-complete poset with $\lnot\lnot$-stable
equality that is positive in an unspecified way if and only if `ExcludedMiddleOmega` holds in
$\mathcal{V}$. -/
theorem exists_unspecifiedPositive_locallySmall_notNotStableEq_iff_excludedMiddleOmega :
    (∃ (X : Type (v + 1)) (_ : PartialOrder X) (dc : DeltaComplete.{v, v + 1} X),
      Nonempty (LocallySmallOrder.{v, v + 1} X) ∧ Nonempty (IsUnspecifiedPositive dc) ∧
        HasNotNotStableEq X) ↔
      ExcludedMiddleOmega.{v} := by
  constructor
  · rintro ⟨X, _, dc, ⟨ls⟩, ⟨hp⟩, hEq⟩
    exact Quot.inductionOn hp fun pp ↦
      excludedMiddleOmega_of_positive_locallySmall_notNotStableEq ls dc pp hEq
  · intro em
    exact ⟨Omega.{v}, inferInstance, Omega.deltaComplete, ⟨Omega.locallySmallOrder⟩,
      ⟨Trunc.mk Omega.positivePoset⟩,
      hasNotNotStableEq_of_decidableEqProp (hasDecidableEqProp_omega_of_excludedMiddleOmega em)⟩

end Papers.arxiv_2111_00482

end

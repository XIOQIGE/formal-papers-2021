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

public import Mathlib.Logic.Small.Defs
public import Papers.arxiv_2111_00482.Foundations

/-!
# Small Types, Impredicativity, and Excluded Middle (`arXiv:2111.00482v5`, Sections 2.1–2.2)

This module formalizes Sections 2.1 and 2.2 ("The Notion of a Small Type" and "Impredicativity
and Excluded Middle") of Tom de Jong and Martín Hötzel Escardó, *On Small Types in Univalent
Foundations* (`arXiv:2111.00482v5`):

- Type-level smallness `SmallType` (bridged to Mathlib's `Small`), closure under standard type
  formers, local smallness `LocallySmall`, and proof that every small type is locally small and
  $\Omega_{\mathcal{U}}$ is locally $\mathcal{U}$-small.
- Impredicativity axioms (`PropositionalResizing`, `OmegaResizing`, `OmegaNotNotResizing`,
  `OmegaResizingSingle`, `OmegaNotNotResizingSingle`) and their mutual implications.
- Excluded middle and weak excluded middle in a universe $\mathcal{U}$, their equivalences with
  double-negation elimination, decidability of $\lnot\lnot$-stable propositions, and De Morgan's
  law, and the derivation of ($\Omega_{\lnot\lnot}$-) $\Omega$-resizing to $\mathcal{U}_0$ from
  (weak) excluded middle.

## Main declarations

- `Papers.arxiv_2111_00482.SmallType`
- `Papers.arxiv_2111_00482.nonempty_smallType_iff_small`
- `Papers.arxiv_2111_00482.LocallySmall`
- `Papers.arxiv_2111_00482.IsLocallySmall`
- `Papers.arxiv_2111_00482.PropositionalResizing`
- `Papers.arxiv_2111_00482.OmegaResizing`
- `Papers.arxiv_2111_00482.OmegaNotNotResizing`
- `Papers.arxiv_2111_00482.smallType_omegaCarrier_of_omegaSmall`
- `Papers.arxiv_2111_00482.propositionalResizing_of_omegaResizing`
- `Papers.arxiv_2111_00482.omegaResizing_succ_of_propositionalResizing_both`
- `Papers.arxiv_2111_00482.ExcludedMiddleType`
- `Papers.arxiv_2111_00482.WeakExcludedMiddleType`
- `Papers.arxiv_2111_00482.omegaResizing_zero_of_excludedMiddle`
- `Papers.arxiv_2111_00482.omegaNotNotResizing_zero_of_weakExcludedMiddle`

## Source correspondence

- Section 2.1 (Smallness, Local smallness, Examples): `SmallType`, `nonempty_smallType_iff_small`,
  `LocallySmall`, `IsLocallySmall`, `SmallType.toLocallySmall`, `Omega.locallySmall`.
- Section 2.2 (Impredicativity axioms, Proposition 2.5,
  (Weak) excluded middle, Proposition 2.7): `PropositionalResizing`,
  `OmegaResizing`, `OmegaNotNotResizing`, `OmegaResizingSingle`, `OmegaNotNotResizingSingle`,
  `smallType_omegaCarrier_of_omegaSmall`, `propositionalResizing_of_omegaResizing`,
  `omegaSmall_succ_of_smallType_omegaCarrier_both`,
  `omegaResizing_succ_of_propositionalResizing_both`, `ExcludedMiddleType`,
  `WeakExcludedMiddleType`, `omegaResizing_zero_of_excludedMiddle`,
  `omegaNotNotResizing_zero_of_weakExcludedMiddle`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_00482

universe v u w

/-! ### Section 2.1: The Notion of a Small Type and Local Smallness -/

/-- A type $X : \mathcal{U}$ is $\mathcal{V}$-small if it is equipped with a type
$Y : \mathcal{V}$ and an equivalence $Y \simeq X$, i.e.
$X\;\mathrm{is}\;\mathcal{V}\text{-}\mathrm{small} :\equiv \Sigma_{Y : \mathcal{V}} (Y \simeq X)$.
Universe parameters: target small universe `v` first, carrier universe `u` second. -/
def SmallType (X : Type u) : Type (max (v + 1) u) :=
  Σ Y : Type v, Y ≃ X

/-- Inhabitedness of `SmallType.{v, u} X` coincides with Mathlib's `Small.{v} X`. -/
theorem nonempty_smallType_iff_small (X : Type u) :
    Nonempty (SmallType.{v, u} X) ↔ Small.{v} X :=
  ⟨fun ⟨⟨_, e⟩⟩ ↦ Small.mk' e.symm, fun ⟨⟨Y, ⟨e⟩⟩⟩ ↦ ⟨⟨Y, e.symm⟩⟩⟩

namespace SmallType

/-- Construct a `SmallType` witness from an equivalence $Y \simeq X$. -/
def mkOfEquiv {X : Type u} (Y : Type v) (e : Y ≃ X) : SmallType.{v, u} X :=
  ⟨Y, e⟩

/-- Every type $X : \mathcal{U}$ is $\mathcal{U}$-small via the identity equivalence. -/
def refl (X : Type u) : SmallType.{u, u} X :=
  ⟨X, Equiv.refl X⟩

/-- Transport a `SmallType` witness across an equivalence $X \simeq X'$. -/
def ofEquiv {X : Type u} {X' : Type w} (w : SmallType.{v, u} X) (e : X ≃ X') :
    SmallType.{v, w} X' :=
  ⟨w.1, w.2.trans e⟩

/-- A subsingleton type $P : \mathcal{U}$ is $\mathcal{V}$-small if it is logically equivalent
to a subsingleton type $Q : \mathcal{V}$. -/
def ofSubsingletonIff {P : Type u} [Subsingleton P] (Q : Type v) [Subsingleton Q]
    (f : Q → P) (g : P → Q) : SmallType.{v, u} P :=
  ⟨Q, equivOfSubsingleton f g⟩

/-- Product of $\mathcal{V}$-small types is $\mathcal{V}$-small. -/
def prod {X : Type u} {Y : Type w} (wx : SmallType.{v, u} X) (wy : SmallType.{v, w} Y) :
    SmallType.{v, max u w} (X × Y) :=
  ⟨wx.1 × wy.1, wx.2.prodCongr wy.2⟩

/-- Dependent sum of a $\mathcal{V}$-small family over a $\mathcal{V}$-small base is
$\mathcal{V}$-small. -/
def sigma {X : Type u} {Y : X → Type w} (wx : SmallType.{v, u} X)
    (wy : ∀ x : X, SmallType.{v, w} (Y x)) :
    SmallType.{v, max u w} (Σ x : X, Y x) :=
  ⟨Σ a : wx.1, (wy (wx.2 a)).1,
    { toFun := fun ⟨a, b⟩ ↦ ⟨wx.2 a, (wy (wx.2 a)).2 b⟩
      invFun := fun ⟨x, y⟩ ↦
        ⟨wx.2.symm x, (wy (wx.2 (wx.2.symm x))).2.symm ((wx.2.apply_symm_apply x).symm ▸ y)⟩
      left_inv := fun ⟨a, b⟩ ↦ by
        have h : ∀ {a' : wx.1} (_ : a' = a) (hEq' : wx.2 a' = wx.2 a),
            HEq ((wy (wx.2 a')).2.symm (hEq'.symm ▸ (wy (wx.2 a)).2 b)) b := by
          rintro a' rfl _
          exact heq_of_eq ((wy (wx.2 a')).2.left_inv b)
        exact Sigma.ext (wx.2.left_inv a)
          (h (wx.2.left_inv a) (wx.2.apply_symm_apply (wx.2 a)))
      right_inv := fun ⟨x, y⟩ ↦ by
        have h : ∀ {x' : X} (hEq : x' = x),
            HEq ((wy x').2 ((wy x').2.symm (hEq.symm ▸ y))) y := by
          rintro x' rfl
          exact heq_of_eq ((wy x').2.right_inv y)
        exact Sigma.ext (wx.2.apply_symm_apply x) (h (wx.2.apply_symm_apply x)) }⟩

/-- Propositional truncation of a $\mathcal{V}$-small type is $\mathcal{V}$-small. -/
def trunc {X : Type u} (w : SmallType.{v, u} X) : SmallType.{v, u} (Trunc X) :=
  ⟨Trunc w.1, equivOfSubsingleton (Trunc.map w.2) (Trunc.map w.2.symm)⟩

/-- Function space between $\mathcal{V}$-small types is $\mathcal{V}$-small. -/
def arrow {X : Type u} {Y : Type w} (wx : SmallType.{v, u} X) (wy : SmallType.{v, w} Y) :
    SmallType.{v, max u w} (X → Y) :=
  ⟨wx.1 → wy.1,
    { toFun := fun f x ↦ wy.2 (f (wx.2.symm x))
      invFun := fun g a ↦ wy.2.symm (g (wx.2 a))
      left_inv := fun f ↦ funext fun a ↦
        (wy.2.left_inv (f (wx.2.symm (wx.2 a)))).trans (congrArg f (wx.2.left_inv a))
      right_inv := fun g ↦ funext fun x ↦
        (wy.2.right_inv (g (wx.2 (wx.2.symm x)))).trans (congrArg g (wx.2.right_inv x)) }⟩

/-- Lift a $\mathcal{V}$-small type witness to a higher universe
$\mathcal{V} \sqcup \mathcal{W}$. -/
def lift {X : Type u} (wx : SmallType.{v, u} X) : SmallType.{max v w, u} X :=
  ⟨ULift.{w, v} wx.1, Equiv.ulift.trans wx.2⟩

end SmallType

/-- Local smallness: a type $X : \mathcal{U}$ is locally $\mathcal{V}$-small if the identity type
`ULift (PLift (x = y))` is $\mathcal{V}$-small for every $x, y : X$. -/
def LocallySmall (X : Type u) : Type (max (v + 1) u) :=
  ∀ x y : X, SmallType.{v, u} (ULift.{u} (PLift (x = y)))

/-- Propositional assertion that a type $X : \mathcal{U}$ is locally $\mathcal{V}$-small. -/
def IsLocallySmall (X : Type u) : Prop :=
  ∀ x y : X, Small.{v} (ULift.{u} (PLift (x = y)))

lemma LocallySmall.isLocallySmall {X : Type u} (h : LocallySmall.{v, u} X) :
    IsLocallySmall.{v, u} X :=
  fun x y ↦ (nonempty_smallType_iff_small _).mp ⟨h x y⟩

/-- Every $\mathcal{V}$-small type is constructively locally $\mathcal{V}$-small. -/
def SmallType.toLocallySmall {X : Type u} (w : SmallType.{v, u} X) :
    LocallySmall.{v, u} X :=
  fun x y ↦
    ⟨ULift.{v} (PLift (w.2.symm x = w.2.symm y)),
      equivOfSubsingleton
        (fun h ↦ ⟨⟨w.2.symm.injective h.down.down⟩⟩)
        (fun h ↦ ⟨⟨congrArg w.2.symm h.down.down⟩⟩)⟩

/-- Every $\mathcal{V}$-small type (in Mathlib's `Small` sense) is locally $\mathcal{V}$-small. -/
theorem isLocallySmall_of_small {X : Type u} (h : Small.{v} X) :
    IsLocallySmall.{v, u} X :=
  let ⟨w⟩ := (nonempty_smallType_iff_small X).mpr h
  w.toLocallySmall.isLocallySmall

/-- The type $\Omega_{\mathcal{U}}$ lives in $\mathcal{U}^+$, but is constructively locally
$\mathcal{U}$-small by propositional extensionality. -/
def Omega.locallySmall : LocallySmall.{u, u + 1} Omega.{u} :=
  fun P Q ↦
    ⟨P.Carrier ≃ Q.Carrier,
      (Omega.carrierEquivEquivEq P Q).trans
        { toFun := fun h ↦ ⟨h⟩
          invFun := fun h ↦ h.down
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }⟩

/-- Propositional local $\mathcal{U}$-smallness of $\Omega_{\mathcal{U}}$. -/
theorem Omega.isLocallySmall : IsLocallySmall.{u, u + 1} Omega.{u} :=
  Omega.locallySmall.isLocallySmall

/-- The type $\Omega_{\lnot\lnot,\mathcal{U}}$ is constructively locally $\mathcal{U}$-small. -/
def OmegaNotNot.locallySmall : LocallySmall.{u, u + 1} OmegaNotNot.{u} :=
  fun P Q ↦
    ⟨P.1.Carrier ≃ Q.1.Carrier,
      equivOfSubsingleton
        (fun e ↦ ⟨⟨Subtype.ext ((Omega.carrierEquivEquivEq P.1 Q.1 e).down)⟩⟩)
        (fun h ↦ (Omega.carrierEquivEquivEq P.1 Q.1).symm ⟨congrArg Subtype.val h.down.down⟩)⟩

/-- If every fiber $Y(x)$ is locally $\mathcal{V}$-small and $X : \mathcal{U}$, then the dependent
function type $\Pi_{x : X} Y(x)$ is constructively locally $(\mathcal{U} \sqcup \mathcal{V})$-small
by function extensionality. -/
def LocallySmall.pi {X : Type u} {Y : X → Type w}
    (hY : ∀ x : X, LocallySmall.{v, w} (Y x)) :
    LocallySmall.{max u v, max u w} (∀ x : X, Y x) :=
  fun f g ↦
    have : ∀ x, Subsingleton (hY x (f x) (g x)).1 := fun x ↦ (hY x (f x) (g x)).2.subsingleton
    ⟨∀ x : X, (hY x (f x) (g x)).1,
      equivOfSubsingleton
        (fun h ↦ ⟨⟨funext fun x ↦ ((hY x (f x) (g x)).2 (h x)).down.down⟩⟩)
        (fun h x ↦ (hY x (f x) (g x)).2.symm ⟨⟨congrFun h.down.down x⟩⟩)⟩

/-! ### Section 2.2: Impredicativity and Excluded Middle -/

/-- $\mathrm{Propositional\text{-}Resizing}_{\mathcal{U},\mathcal{V}}$: every subsingleton type
$P : \mathcal{U}$ is $\mathcal{V}$-small. (Universe parameters: target `v` first, source `u`
second.) -/
def PropositionalResizing : Prop :=
  ∀ (P : Type u) [Subsingleton P], Small.{v} P

/-- $\Omega\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{V}}$: the type $\Omega_{\mathcal{U}}$
of all propositions in $\mathcal{U}$ is $\mathcal{V}$-small. -/
def OmegaResizing : Prop :=
  Small.{v} Omega.{u}

/-- $\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{V}}$: the type
$\Omega_{\lnot\lnot,\mathcal{U}}$ of all $\lnot\lnot$-stable propositions in $\mathcal{U}$ is
$\mathcal{V}$-small. -/
def OmegaNotNotResizing : Prop :=
  Small.{v} OmegaNotNot.{u}

/-- Single-universe $\Omega\text{-}\mathrm{Resizing}_{\mathcal{U}}$ at the type level. -/
def OmegaResizingSingle : Type (u + 1) :=
  SmallType.{u, u + 1} Omega.{u}

/-- Single-universe $\Omega\text{-}\mathrm{Resizing}_{\mathcal{U}}$ as a `Prop`. -/
def OmegaResizingSingleProp : Prop :=
  OmegaResizing.{u, u}

/-- Single-universe $\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{U}}$ at the type
level. -/
def OmegaNotNotResizingSingle : Type (u + 1) :=
  SmallType.{u, u + 1} OmegaNotNot.{u}

/-- Single-universe $\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{U}}$ as a `Prop`. -/
def OmegaNotNotResizingSingleProp : Prop :=
  OmegaNotNotResizing.{u, u}

/-- Constructive derivation of $\mathcal{V}$-smallness of $P.\mathrm{Carrier}$ for any
$P : \Omega_{\mathcal{U}}$ from a $\mathcal{V}$-smallness witness for
$\Omega_{\mathcal{U}}$. -/
def smallType_omegaCarrier_of_omegaSmall (h : SmallType.{v, u + 1} Omega.{u})
    (P : Omega.{u}) : SmallType.{v, u} P.Carrier :=
  let hLoc := h.toLocallySmall P Omega.true
  ⟨hLoc.1, hLoc.2.trans <| equivOfSubsingleton
    (fun hEq ↦ ⟨⟨(Omega.eq_true_iff P).mp hEq.down.down⟩⟩)
    (fun hp ↦ ⟨⟨(Omega.eq_true_iff P).mpr hp.down.down⟩⟩)⟩

/-- From a $\mathcal{V}$-smallness witness for $\Omega_{\mathcal{U}}$, every subsingleton type
$P : \mathcal{U}$ is $\mathcal{V}$-small. -/
noncomputable def smallType_subsingleton_of_omegaSmall (h : SmallType.{v, u + 1} Omega.{u})
    (P : Type u) [Subsingleton P] : SmallType.{v, u} P :=
  (smallType_omegaCarrier_of_omegaSmall h (Omega.ofType P)).ofEquiv
    (Omega.equivCarrierOfType P).symm

/-- $\Omega\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{V}}$ implies
$\mathrm{Propositional\text{-}Resizing}_{\mathcal{U},\mathcal{V}}$ for all universes
$\mathcal{U}$ and $\mathcal{V}$. -/
theorem propositionalResizing_of_omegaResizing (h : OmegaResizing.{v, u}) :
    PropositionalResizing.{v, u} := by
  obtain ⟨w⟩ := (nonempty_smallType_iff_small Omega.{u}).mpr h
  intro P _
  exact (nonempty_smallType_iff_small P).mp ⟨smallType_subsingleton_of_omegaSmall w P⟩

/-- Constructive resizing of $\Omega_{\mathcal{U}}$ into $\mathcal{V}^+$ given bidirectional
constructive propositional resizing between $\mathcal{U}$ and $\mathcal{V}$. -/
def omegaSmall_succ_of_smallType_omegaCarrier_both
    (huv : ∀ P : Omega.{u}, SmallType.{v, u} P.Carrier)
    (hvu : ∀ Q : Omega.{v}, SmallType.{u, v} Q.Carrier) :
    SmallType.{v + 1, u + 1} Omega.{u} :=
  let toV : Omega.{u} → Omega.{v} := fun P ↦
    have : Subsingleton (huv P).1 := (huv P).2.subsingleton
    Omega.ofType (huv P).1
  let toU : Omega.{v} → Omega.{u} := fun Q ↦
    have : Subsingleton (hvu Q).1 := (hvu Q).2.subsingleton
    Omega.ofType (hvu Q).1
  have hToV : ∀ P : Omega.{u}, (toV P).Holds ↔ P.Holds := fun P ↦ by
    dsimp only [toV]
    rw [Omega.holds_ofType]
    exact (huv P).2.nonempty_congr.trans (Omega.nonempty_carrier_iff P)
  have hToU : ∀ Q : Omega.{v}, (toU Q).Holds ↔ Q.Holds := fun Q ↦ by
    dsimp only [toU]
    rw [Omega.holds_ofType]
    exact (hvu Q).2.nonempty_congr.trans (Omega.nonempty_carrier_iff Q)
  ⟨Omega.{v},
    { toFun := toU
      invFun := toV
      left_inv := fun Q ↦ Omega.ext ((hToV _).trans (hToU Q))
      right_inv := fun P ↦ Omega.ext ((hToU _).trans (hToV P)) }⟩

private noncomputable def resizeOmega (h : PropositionalResizing.{v, u}) (P : Omega.{u}) :
    Omega.{v} :=
  let w := ((nonempty_smallType_iff_small P.Carrier).mpr (h P.Carrier)).some
  have : Subsingleton w.1 := w.2.subsingleton
  Omega.ofType w.1

private lemma holds_resizeOmega (h : PropositionalResizing.{v, u}) (P : Omega.{u}) :
    (resizeOmega h P).Holds ↔ P.Holds := by
  dsimp [resizeOmega]
  rw [Omega.holds_ofType]
  exact ((nonempty_smallType_iff_small P.Carrier).mpr (h P.Carrier)).some.2.nonempty_congr.trans
    (Omega.nonempty_carrier_iff P)

/-- The conjunction of $\mathrm{Propositional\text{-}Resizing}_{\mathcal{U},\mathcal{V}}$ and
$\mathrm{Propositional\text{-}Resizing}_{\mathcal{V},\mathcal{U}}$ implies
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{V}^+}$ for all universes
$\mathcal{U}$ and $\mathcal{V}$. -/
theorem omegaResizing_succ_of_propositionalResizing_both
    (huv : PropositionalResizing.{v, u}) (hvu : PropositionalResizing.{u, v}) :
    OmegaResizing.{v + 1, u} :=
  (nonempty_smallType_iff_small Omega.{u}).mp
    ⟨⟨Omega.{v},
      { toFun := resizeOmega hvu
        invFun := resizeOmega huv
        left_inv := fun Q ↦
          Omega.ext ((holds_resizeOmega huv _).trans (holds_resizeOmega hvu Q))
        right_inv := fun P ↦
          Omega.ext ((holds_resizeOmega hvu _).trans (holds_resizeOmega huv P)) }⟩⟩

/-- For any subsingleton type $P : \mathcal{U}$, the sum $P + (P \to \mathsf{0}_{\mathcal{U}})$ is
itself a subsingleton. -/
scoped instance instSubsingletonSumNot (P : Type u) [Subsingleton P] :
    Subsingleton (P ⊕ (P → PEmpty.{u + 1})) where
  allEq x y := by
    cases x with
    | inl p₁ =>
      cases y with
      | inl p₂ => exact congrArg Sum.inl (Subsingleton.elim p₁ p₂)
      | inr np => exact PEmpty.elim (np p₁)
    | inr np₁ =>
      cases y with
      | inl p₂ => exact PEmpty.elim (np₁ p₂)
      | inr np₂ => exact congrArg Sum.inr (Subsingleton.elim np₁ np₂)

/-- Excluded middle in a universe $\mathcal{U}$: for every subsingleton $P : \mathcal{U}$,
either $P$ or $\lnot P$ holds. -/
def ExcludedMiddleType : Type (u + 1) :=
  ∀ (P : Type u) [Subsingleton P], P ⊕ (P → PEmpty.{u + 1})

instance instSubsingletonExcludedMiddleType : Subsingleton ExcludedMiddleType.{u} where
  allEq f g := funext fun P ↦ funext fun _ ↦ Subsingleton.elim (f P) (g P)

/-- Excluded middle formulated on $\Omega_{\mathcal{U}}$. -/
def ExcludedMiddleOmega : Prop :=
  ∀ P : Omega.{u}, P.Holds ∨ ¬ P.Holds

/-- Constructive excluded middle formulated on `Omega.Carrier`. -/
def ExcludedMiddleOmegaType : Type (u + 1) :=
  ∀ P : Omega.{u}, P.Carrier ⊕ (P.Carrier → PEmpty.{u + 1})

instance instSubsingletonExcludedMiddleOmegaType : Subsingleton ExcludedMiddleOmegaType.{u} where
  allEq f g := funext fun P ↦ Subsingleton.elim (f P) (g P)

/-- Constructive equivalence between `ExcludedMiddleType` and double-negation elimination on all
subsingleton types in $\mathcal{U}$. -/
def excludedMiddleTypeEquivDoubleNegElim :
    ExcludedMiddleType.{u} ≃ (∀ (P : Type u) [Subsingleton P], IsNotNotStableType P) :=
  have : Subsingleton (∀ (P : Type u) [Subsingleton P], IsNotNotStableType P) :=
    ⟨fun f g ↦ funext fun P ↦ funext fun _ ↦ Subsingleton.elim (f P) (g P)⟩
  equivOfSubsingleton
    (fun em P _ hnn ↦
      match em P with
      | Sum.inl p => p
      | Sum.inr np => PEmpty.elim (hnn np))
    (fun dne P hP ↦
      have : Subsingleton P := hP
      dne (P ⊕ (P → PEmpty.{u + 1})) fun h ↦
        h (Sum.inr fun p ↦ h (Sum.inl p)))

/-- Constructive equivalence between `ExcludedMiddleOmega` and double-negation stability of all
propositions in $\Omega_{\mathcal{U}}$. -/
theorem excludedMiddleOmega_iff_notNotStableOmega :
    ExcludedMiddleOmega.{u} ↔ ∀ P : Omega.{u}, IsNotNotStableOmega P := by
  constructor
  · intro em P hnn
    cases em P with
    | inl hp => exact hp
    | inr hnp => exact False.elim (hnn hnp)
  · intro dne P
    have hOr : (Omega.ofProp (P.Holds ∨ ¬ P.Holds)).Holds :=
      dne (Omega.ofProp (P.Holds ∨ ¬ P.Holds)) fun hNot ↦
        hNot ((Omega.holds_ofProp _).mpr (Or.inr fun hp ↦
          hNot ((Omega.holds_ofProp _).mpr (Or.inl hp))))
    exact (Omega.holds_ofProp _).mp hOr

/-- Type-level excluded middle in $\mathcal{U}$ implies `ExcludedMiddleOmega` in $\mathcal{U}$. -/
theorem excludedMiddleOmega_of_type (em : ExcludedMiddleType.{u}) : ExcludedMiddleOmega.{u} :=
  fun P ↦ match em P.Carrier with
    | Sum.inl hp => Or.inl hp.down.down
    | Sum.inr hnp => Or.inr fun hp ↦ PEmpty.elim (hnp ⟨⟨hp⟩⟩)

/-- Weak excluded middle in a universe $\mathcal{U}$: for every subsingleton $P : \mathcal{U}$,
either $\lnot P$ or $\lnot\lnot P$ holds. -/
def WeakExcludedMiddleType : Type (u + 1) :=
  ∀ (P : Type u) [Subsingleton P],
    (P → PEmpty.{u + 1}) ⊕ ((P → PEmpty.{u + 1}) → PEmpty.{u + 1})

instance instSubsingletonWeakExcludedMiddleType : Subsingleton WeakExcludedMiddleType.{u} where
  allEq f g := funext fun P ↦ funext fun _ ↦ Subsingleton.elim (f P) (g P)

/-- Weak excluded middle formulated on $\Omega_{\mathcal{U}}$. -/
def WeakExcludedMiddleOmega : Prop :=
  ∀ P : Omega.{u}, ¬ P.Holds ∨ ¬¬ P.Holds

/-- `ExcludedMiddleOmega` in $\mathcal{U}$ implies `WeakExcludedMiddleOmega` in $\mathcal{U}$. -/
theorem weakExcludedMiddleOmega_of_excludedMiddleOmega (em : ExcludedMiddleOmega.{u}) :
    WeakExcludedMiddleOmega.{u} :=
  fun P ↦ (em P).elim (fun hp ↦ Or.inr fun hnp ↦ hnp hp) Or.inl

/-- Type-level excluded middle implies type-level weak excluded middle constructively. -/
def weakExcludedMiddleType_of_excludedMiddleType (em : ExcludedMiddleType.{u}) :
    WeakExcludedMiddleType.{u} :=
  fun P _ ↦ match em P with
    | Sum.inl hp => Sum.inr fun np ↦ np hp
    | Sum.inr hnp => Sum.inl hnp

/-- Decidability of all $\lnot\lnot$-stable propositions in $\mathcal{U}$. -/
def NotNotStableDecidable : Type (u + 1) :=
  ∀ P : OmegaNotNot.{u}, P.1.Carrier ⊕ (P.1.Carrier → PEmpty.{u + 1})

instance instSubsingletonNotNotStableDecidable :
    Subsingleton NotNotStableDecidable.{u} where
  allEq f g := funext fun P ↦ Subsingleton.elim (f P) (g P)

/-- De Morgan's Law in universe $\mathcal{U}$: for all propositions $P, Q : \Omega_{\mathcal{U}}$,
$\lnot(P \wedge Q)$ implies $\lnot P \vee \lnot Q$. -/
def DeMorgansLawOmega : Prop :=
  ∀ P Q : Omega.{u}, ¬ (P.Holds ∧ Q.Holds) → ¬ P.Holds ∨ ¬ Q.Holds

/-- Weak excluded middle says precisely that $\lnot\lnot$-stable propositions are decidable. -/
def weakExcludedMiddleTypeEquivNotNotStableDecidable :
    WeakExcludedMiddleType.{u} ≃ NotNotStableDecidable.{u} :=
  equivOfSubsingleton
    (fun wem P ↦
      match wem P.1.Carrier with
      | Sum.inl hnp => Sum.inr hnp
      | Sum.inr hnnp =>
        Sum.inl (Omega.toCarrier (P.2 fun hnp ↦
          PEmpty.elim (hnnp fun x ↦ False.elim (hnp x.down.down)))))
    (fun dec P hP ↦
      have : Subsingleton P := hP
      match dec (OmegaNotNot.ofNot (Omega.ofType P)) with
      | Sum.inl hnp =>
        Sum.inl fun p ↦ False.elim ((Omega.holds_not (Omega.ofType P)).mp hnp.down.down ⟨p⟩)
      | Sum.inr hnnp =>
        Sum.inr fun np ↦
          hnnp (Omega.toCarrier
            ((Omega.holds_not (Omega.ofType P)).mpr fun ⟨p⟩ ↦ PEmpty.elim (np p))))

/-- Weak excluded middle in $\mathcal{U}$ is equivalent to De Morgan's Law in $\mathcal{U}$. -/
theorem weakExcludedMiddleOmega_iff_deMorgansLawOmega :
    WeakExcludedMiddleOmega.{u} ↔ DeMorgansLawOmega.{u} := by
  constructor
  · intro wem P Q hPQ
    cases wem P with
    | inl hnp => exact Or.inl hnp
    | inr hnnp =>
      exact Or.inr fun hq ↦ hnnp fun hp ↦ hPQ ⟨hp, hq⟩
  · intro dm P
    rcases dm P (Omega.not P) (fun ⟨hp, hnp⟩ ↦ ((Omega.holds_not P).mp hnp) hp) with hnp | hnnp
    · exact Or.inl hnp
    · exact Or.inr fun hnp ↦ hnnp ((Omega.holds_not P).mpr hnp)

/-- Under excluded middle in $\mathcal{U}$, $\Omega_{\mathcal{U}}$ is constructively equivalent
to `Bool : Type 0`. -/
def omegaEquivBoolOfExcludedMiddle (em : ExcludedMiddleType.{u}) :
    Bool ≃ Omega.{u} where
  toFun b := match b with | true => Omega.true | false => Omega.false
  invFun P :=
    match em P.Carrier with
    | Sum.inl _ => true
    | Sum.inr _ => false
  left_inv b := by
    cases b
    · dsimp
      cases em Omega.false.Carrier with
      | inl hp => exact False.elim (Omega.holds_false.mp hp.down.down)
      | inr _ => rfl
    · dsimp
      cases em Omega.true.Carrier with
      | inl _ => rfl
      | inr hnp => exact PEmpty.elim (hnp ⟨⟨Omega.holds_true.mpr trivial⟩⟩)
  right_inv P := by
    dsimp
    cases em P.Carrier with
    | inl hp =>
      exact ((Omega.eq_true_iff P).mpr hp.down.down).symm
    | inr hnp =>
      exact ((Omega.eq_false_iff P).mpr (fun hp ↦ PEmpty.elim (hnp ⟨⟨hp⟩⟩))).symm

/-- Excluded middle in $\mathcal{U}$ implies
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{U}_0}$ (type-level witness). -/
def omegaSmallZero_of_excludedMiddle (em : ExcludedMiddleType.{u}) :
    SmallType.{0, u + 1} Omega.{u} :=
  ⟨Bool, omegaEquivBoolOfExcludedMiddle em⟩

/-- Excluded middle in $\mathcal{U}$ implies
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{U}_0}$. -/
theorem omegaResizing_zero_of_excludedMiddle (em : ExcludedMiddleType.{u}) :
    OmegaResizing.{0, u} :=
  (nonempty_smallType_iff_small Omega.{u}).mp ⟨omegaSmallZero_of_excludedMiddle em⟩

/-- Under weak excluded middle in $\mathcal{U}$, $\Omega_{\lnot\lnot,\mathcal{U}}$ is
constructively equivalent to `Bool : Type 0`. -/
def omegaNotNotEquivBoolOfWeakExcludedMiddle (wem : WeakExcludedMiddleType.{u}) :
    Bool ≃ OmegaNotNot.{u} where
  toFun b := match b with | true => OmegaNotNot.true | false => OmegaNotNot.false
  invFun P :=
    match weakExcludedMiddleTypeEquivNotNotStableDecidable wem P with
    | Sum.inl _ => true
    | Sum.inr _ => false
  left_inv b := by
    cases b
    · dsimp
      cases weakExcludedMiddleTypeEquivNotNotStableDecidable wem OmegaNotNot.false with
      | inl hp => exact False.elim (Omega.holds_false.mp hp.down.down)
      | inr _ => rfl
    · dsimp
      cases weakExcludedMiddleTypeEquivNotNotStableDecidable wem OmegaNotNot.true with
      | inl _ => rfl
      | inr hnp => exact PEmpty.elim (hnp ⟨⟨Omega.holds_true.mpr trivial⟩⟩)
  right_inv P := by
    dsimp
    cases weakExcludedMiddleTypeEquivNotNotStableDecidable wem P with
    | inl hp =>
      exact Subtype.ext ((Omega.eq_true_iff P.1).mpr hp.down.down).symm
    | inr hnp =>
      exact Subtype.ext
        ((Omega.eq_false_iff P.1).mpr (fun hp ↦ PEmpty.elim (hnp ⟨⟨hp⟩⟩))).symm

/-- Weak excluded middle in $\mathcal{U}$ implies
$\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{U}_0}$ (type-level
witness). -/
def omegaNotNotSmallZero_of_weakExcludedMiddle (wem : WeakExcludedMiddleType.{u}) :
    SmallType.{0, u + 1} OmegaNotNot.{u} :=
  ⟨Bool, omegaNotNotEquivBoolOfWeakExcludedMiddle wem⟩

/-- Weak excluded middle in $\mathcal{U}$ implies
$\Omega_{\lnot\lnot}\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{U}_0}$. -/
theorem omegaNotNotResizing_zero_of_weakExcludedMiddle (wem : WeakExcludedMiddleType.{u}) :
    OmegaNotNotResizing.{0, u} :=
  (nonempty_smallType_iff_small OmegaNotNot.{u}).mp
    ⟨omegaNotNotSmallZero_of_weakExcludedMiddle wem⟩

end Papers.arxiv_2111_00482

end

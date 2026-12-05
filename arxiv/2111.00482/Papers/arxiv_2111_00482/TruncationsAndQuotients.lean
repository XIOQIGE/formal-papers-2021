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

public import Papers.arxiv_2111_00482.UnivalenceAndRetracts

/-!
# Propositional Truncations, Images, and Set Quotients (`arXiv:2111.00482v5`, Sections 3.1–3.2)

This module formalizes the Section 3 preamble, Section 3.1 ("Propositional Truncations and
Propositional Resizing"), and Section 3.2 ("Set Quotients from Propositional Truncations") of
Tom de Jong and Martín Hötzel Escardó, *On Small Types in Univalent Foundations*
(`arXiv:2111.00482v5`):

- Universe-polymorphic propositional truncations `PropTrunc` (Definition 3.1 and Remark 3.2),
  uniqueness of factorizations and uniqueness of propositional truncations up to unique
  equivalence, together with canonical instances from Mathlib's `Trunc` ($F(\mathcal{U}) =
  \mathcal{U}$), the lifted truncation ($F(\mathcal{U}) = \mathcal{U}_1 \sqcup \mathcal{U}$),
  and Kraus et al.'s fixed-point truncation for weakly constant endomaps.
- Voevodsky's impredicative propositional truncation `VoevodskyTrunc` (Definition 3.3),
  same-universe elimination and functoriality (Example 3.4), resizing of `VoevodskyTrunc` from
  any universe-preserving `PropTrunc` with elimination into $\mathcal{U}^+$ (Proposition 3.5),
  and the v5 proposition deriving the full universal property of `VoevodskyTrunc` from
  propositional resizing into $\mathcal{U}_0$ (`propTruncOfResizingZero`,
  `nonempty_propTrunc_of_propositionalResizingZero`).
- Images (`MapImage` and truncation-parameterized `MapImageF`), surjections (`IsHoTTSurjection`
  and `IsHoTTSurjectionF`), corestrictions (`corestriction` and `corestrictionF`), surjectivity of
  corestrictions (`corestrictionF_isHoTTSurjectionF'`), and image induction.
- Type-valued equivalence relations (`TypeEquivRel`), Voevodsky's resizing-free set quotient
  construction (`SetQuotient` and arbitrary-universe `SetQuotientF`), set-ness via the canonical
  embedding into $X \to \Omega_{\mathcal{V}}$, set quotient induction, effectiveness of $\eta$ and
  $\eta_F$, the universe-polymorphic universal property (`setQuotient_universal_property` and
  `setQuotientF_universal_property` for arbitrary truncation universe assignment $F$), contractible
  vs. traditional unique existence, and the connection between small set quotients and
  propositional / $\Omega$-resizing (Proposition 3.21(i)–(ii) for arbitrary universe $\mathcal{U}$).

## Main declarations

- `Papers.arxiv_2111_00482.PropTrunc`
- `Papers.arxiv_2111_00482.truncPropTrunc`
- `Papers.arxiv_2111_00482.shiftedTruncPropTrunc`
- `Papers.arxiv_2111_00482.fixedPointPropTrunc`
- `Papers.arxiv_2111_00482.VoevodskyTrunc`
- `Papers.arxiv_2111_00482.VoevodskyTrunc.propTruncOfResizingZero`
- `Papers.arxiv_2111_00482.VoevodskyTrunc.nonempty_propTrunc_of_propositionalResizingZero`
- `Papers.arxiv_2111_00482.voevodskyTruncSmall_of_propTrunc`
- `Papers.arxiv_2111_00482.MapImage`
- `Papers.arxiv_2111_00482.MapImageF`
- `Papers.arxiv_2111_00482.IsHoTTSurjection`
- `Papers.arxiv_2111_00482.corestriction_isHoTTSurjection`
- `Papers.arxiv_2111_00482.corestrictionF_isHoTTSurjectionF'`
- `Papers.arxiv_2111_00482.image_induction_of_isHoTTSurjection`
- `Papers.arxiv_2111_00482.TypeEquivRel`
- `Papers.arxiv_2111_00482.SetQuotient`
- `Papers.arxiv_2111_00482.SetQuotientF`
- `Papers.arxiv_2111_00482.setQuotient_induction`
- `Papers.arxiv_2111_00482.setQuotientF_induction`
- `Papers.arxiv_2111_00482.quotEta_effective_iff`
- `Papers.arxiv_2111_00482.quotEtaF_effective_iff`
- `Papers.arxiv_2111_00482.setQuotient_universal_property`
- `Papers.arxiv_2111_00482.setQuotientF_universal_property`
- `Papers.arxiv_2111_00482.setQuotient_small_of_omegaResizing`
- `Papers.arxiv_2111_00482.smallType_omegaCarrier_of_bool_setQuotient_small`
- `Papers.arxiv_2111_00482.propositionalResizing_of_bool_setQuotient_small`

## Source correspondence

- Section 3 preamble (Def 3.1, Rem 3.2, Kraus et al. Cor 4.4): `PropTrunc`,
  `PropTrunc.lift_toTrunc`, `PropTrunc.lift_unique`, `PropTrunc.equiv`, `PropTrunc.uniqueEquiv`,
  `truncPropTrunc`, `shiftedTruncPropTrunc`, `fixedPointPropTrunc`.
- Section 3.1 (Def 3.3, Ex 3.4, Prop 3.5, Prop 3.6 on $\mathrm{Propositional\text{-}
  Resizing}_{\mathcal{U},\mathcal{U}_0}$): `VoevodskyTrunc`,
  `instSubsingletonVoevodskyTrunc`, `voevodskyTruncMk`, `VoevodskyTrunc.elimSameUniverse`,
  `VoevodskyTrunc.mapSameUniverse`, `VoevodskyTrunc.propTruncOfResizing`,
  `VoevodskyTrunc.propTruncOfResizingZero`,
  `VoevodskyTrunc.nonempty_propTrunc_of_propositionalResizingZero`,
  `VoevodskyTrunc.exists_unique_of_propositionalResizingZero`,
  `voevodskyTruncSmall_of_propTrunc`, `voevodskyTruncSmallType`, `voevodskyTrunc_small`.
- Section 3.2.1 (Def 3.7, Rem 3.8, Lemma 3.9, Lemma 3.10):
  `MapImage`, `MapImageF`, `IsHoTTSurjection`, `IsHoTTSurjectionF`, `corestriction`,
  `corestrictionF`, `MapImage.ext`, `MapImageF.ext`, `mapImage_fst_isHoTTEmbedding`,
  `mapImageF_fst_isHoTTEmbedding`, `corestriction_isHoTTSurjection`,
  `corestrictionF_isHoTTSurjectionF`, `corestrictionF_isHoTTSurjectionF'`,
  `image_induction_of_isHoTTSurjection`, `imageF_induction_of_isHoTTSurjectionF`,
  `imageF_inductionProp_of_isHoTTSurjectionF`, `isHoTTSurjection_of_image_induction`.
- Section 3.2.2 (Def 3.11, Def 3.12, Rem 3.13, Lem 3.14, Def 3.15, Lem 3.16, Def 3.17, Lem 3.18,
  Thm 3.19, Rem 3.20, Prop 3.21(i)–(ii)): `TypeEquivRel`, `relClassMap`,
  `SetQuotient`, `SetQuotientF`, `SetQuotient.ext`, `SetQuotientF.ext`,
  `setQuotient_fst_isHoTTEmbedding`, `setQuotientF_fst_isHoTTEmbedding`,
  `setQuotientF_subsingleton_eq`, `quotEta`, `quotEtaF`, `quotEtaF_isHoTTSurjectionF`,
  `setQuotient_induction`, `setQuotientF_induction`, `setQuotientF_inductionProp`,
  `RespectsEquivRel`, `quotEta_respects`, `quotEtaF_respects`, `quotEta_effective_iff`,
  `quotEtaF_effective_iff`, `quotEta_effective_equiv`, `quotEtaF_effective_equiv`,
  `SetQuotientAuxFamily`, `SetQuotientAuxFamilyF`, `subsingleton_setQuotientAuxFamily`,
  `subsingleton_setQuotientAuxFamilyF`, `setQuotientDesc`, `setQuotientFDesc`,
  `setQuotientDesc_quotEta`, `setQuotientFDesc_quotEtaF`, `setQuotient_universal_property`,
  `setQuotientF_universal_property`, `setQuotientF_shifted_universal_property`,
  `unique_sigma_iff_existsUnique_of_subsingleton`, `setQuotientSmallType_of_omegaSmall`,
  `setQuotient_small_of_omegaResizing`, `boolOrPropEquivRel`,
  `subsingleton_setQuotient_boolOrPropEquivRel_iff`,
  `smallType_omegaCarrier_of_bool_setQuotient_small`,
  `propositionalResizing_of_bool_setQuotient_small`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_00482

universe v u w t s w' t' w_aux t_aux

/-! ### Section 3 Preamble: Propositional Truncations (Definition 3.1 & Remark 3.2) -/

/-- A propositional truncation (subsingleton reflection) of a type $X : \mathcal{U}$ into a
subsingleton carrier in universe $\mathcal{V}$, with universal elimination into subsingletons in
universe $\mathcal{W}$. -/
structure PropTrunc (X : Type u) : Type (max (v + 1) u (w + 1)) where
  /-- The underlying subsingleton carrier $\lVert X \rVert : \mathcal{V}$. -/
  Carrier : Type v
  /-- Witness that `Carrier` is a subsingleton. -/
  isSubsingleton : Subsingleton Carrier
  /-- The canonical inclusion $\lvert - \rvert : X \to \lVert X \rVert$. -/
  toTrunc : X → Carrier
  /-- Universal elimination into any subsingleton type $P : \mathcal{W}$. -/
  lift : ∀ {P : Type w} [Subsingleton P], (X → P) → (Carrier → P)

namespace PropTrunc

/-- The carrier of any `PropTrunc` is a subsingleton. -/
instance instSubsingletonCarrier {X : Type u} (T : PropTrunc.{v, u, w} X) :
    Subsingleton T.Carrier :=
  T.isSubsingleton

/-- Every lifted map $\bar{f} : \lVert X \rVert \to P$ commutes with $\lvert - \rvert$ up to
propositional equality, because $P$ is a subsingleton. -/
@[simp]
lemma lift_toTrunc {X : Type u} (T : PropTrunc.{v, u, w} X) {P : Type w} [Subsingleton P]
    (f : X → P) (x : X) : T.lift f (T.toTrunc x) = f x :=
  Subsingleton.elim _ _

/-- The factorization $\bar{f} : \lVert X \rVert \to P$ of $f : X \to P$ through
$\lvert - \rvert$ is unique (by function extensionality and subsingleton-ness of $P$). -/
@[instance_reducible]
def lift_unique {X : Type u} (T : PropTrunc.{v, u, w} X) {P : Type w} [Subsingleton P]
    (f : X → P) : Unique { g : T.Carrier → P // ∀ x : X, g (T.toTrunc x) = f x } where
  default := ⟨T.lift f, T.lift_toTrunc f⟩
  uniq _ := Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)

/-- Dependent elimination out of `PropTrunc` into any subsingleton-valued family in $\mathcal{W}$,
derived constructively from non-dependent elimination and subsingleton-ness of `T.Carrier`. -/
def ind {X : Type u} (T : PropTrunc.{v, u, w} X) (P : T.Carrier → Type w)
    [∀ y, Subsingleton (P y)] (h : ∀ x : X, P (T.toTrunc x)) (y : T.Carrier) : P y :=
  T.lift (fun x : X ↦ (Subsingleton.elim (T.toTrunc x) y) ▸ h x) y

/-- Dependent elimination out of `PropTrunc` into any `Prop`-valued predicate. -/
theorem indProp {X : Type u} (T : PropTrunc.{v, u, w} X) (P : T.Carrier → Prop)
    (h : ∀ x : X, P (T.toTrunc x)) (y : T.Carrier) : P y :=
  (T.ind (fun z ↦ ULift.{w} (PLift (P z))) (fun x ↦ ⟨⟨h x⟩⟩) y).down.down

/-- Any two propositional truncations of $X$ whose elimination universes match each other's
carrier universes are constructively equivalent. -/
def equiv {X : Type u} (T₁ : PropTrunc.{v, u, w} X) (T₂ : PropTrunc.{w, u, v} X) :
    T₁.Carrier ≃ T₂.Carrier :=
  equivOfSubsingleton (T₁.lift T₂.toTrunc) (T₂.lift T₁.toTrunc)

@[simp]
lemma equiv_toTrunc {X : Type u} (T₁ : PropTrunc.{v, u, w} X) (T₂ : PropTrunc.{w, u, v} X)
    (x : X) : T₁.equiv T₂ (T₁.toTrunc x) = T₂.toTrunc x :=
  Subsingleton.elim _ _

/-- A propositional truncation of $X$ is unique up to unique equivalence commuting with
`toTrunc`. -/
@[instance_reducible]
def uniqueEquiv {X : Type u} (T₁ : PropTrunc.{v, u, w} X) (T₂ : PropTrunc.{w, u, v} X) :
    Unique { e : T₁.Carrier ≃ T₂.Carrier // ∀ x : X, e (T₁.toTrunc x) = T₂.toTrunc x } where
  default := ⟨T₁.equiv T₂, T₁.equiv_toTrunc T₂⟩
  uniq _ := Subtype.ext (Equiv.ext fun _ ↦ Subsingleton.elim _ _)

/-- Functorial action of propositional truncations on maps $f : X \to Y$. -/
def map {X : Type u} {Y : Type t} (T₁ : PropTrunc.{v, u, w} X) (T₂ : PropTrunc.{w, t, s} Y)
    (f : X → Y) : T₁.Carrier → T₂.Carrier :=
  T₁.lift (T₂.toTrunc ∘ f)

@[simp]
lemma map_toTrunc {X : Type u} {Y : Type t} (T₁ : PropTrunc.{v, u, w} X)
    (T₂ : PropTrunc.{w, t, s} Y) (f : X → Y) (x : X) :
    T₁.map T₂ f (T₁.toTrunc x) = T₂.toTrunc (f x) :=
  Subsingleton.elim _ _

end PropTrunc

/-- Canonical universe-preserving propositional truncation ($F(\mathcal{U}) = \mathcal{U}$)
backed by Mathlib's `Trunc`. -/
def truncPropTrunc (X : Type u) : PropTrunc.{u, u, w} X where
  Carrier := Trunc X
  isSubsingleton := inferInstance
  toTrunc := Trunc.mk
  lift := @fun _ _ f ↦ truncElim f

/-- Shifted propositional truncation ($F(\mathcal{U}) = \mathcal{U}_1 \sqcup \mathcal{U}$),
lifting `Trunc X` to `Type (max 1 u)`. -/
def shiftedTruncPropTrunc (X : Type u) : PropTrunc.{max 1 u, u, w} X where
  Carrier := ULift.{1, u} (Trunc X)
  isSubsingleton := inferInstance
  toTrunc x := ULift.up (Trunc.mk x)
  lift := @fun _ _ f z ↦ truncElim f z.down

/-- Fixed-point propositional truncation of a type $X$ equipped with a weakly constant
endofunction $f : X \to X$, constructed without primitive propositional truncations. -/
def fixedPointPropTrunc {X : Type u} (f : X → X) (hf : IsWeaklyConstant f) :
    PropTrunc.{u, u, w} X where
  Carrier := FixedPointTrunc f
  isSubsingleton := subsingleton_fixedPointTrunc hf
  toTrunc := fixedPointTruncMk hf
  lift := @fun _ _ g ↦ fixedPointTruncLift g

/-! ### Section 3.1: Propositional Truncations and Propositional Resizing -/

/-- Voevodsky's impredicative propositional truncation:
$\lVert X \rVert_{\mathrm{V}} :\equiv \Pi_{P : \mathcal{U}}
(\mathrm{is\text{-}subsingleton}(P) \to (X \to P) \to P) : \mathcal{U}^+$. -/
def VoevodskyTrunc (X : Type u) : Type (u + 1) :=
  ∀ (P : Type u), Subsingleton P → (X → P) → P

/-- By function extensionality, `VoevodskyTrunc X` is a subsingleton for every type $X$. -/
instance instSubsingletonVoevodskyTrunc (X : Type u) : Subsingleton (VoevodskyTrunc X) where
  allEq Φ Ψ :=
    funext fun P ↦ funext fun hP ↦ funext fun f ↦ hP.allEq (Φ P hP f) (Ψ P hP f)

/-- Canonical map $\lvert - \rvert_{\mathrm{V}} : X \to \lVert X \rVert_{\mathrm{V}}$. -/
def voevodskyTruncMk {X : Type u} (x : X) : VoevodskyTrunc X :=
  fun _ _ f ↦ f x

namespace VoevodskyTrunc

/-- Elimination out of `VoevodskyTrunc X` into a subsingleton $P$ in the same universe
$\mathcal{U}$ as $X$. -/
def elimSameUniverse {X : Type u} {P : Type u} [Subsingleton P]
    (f : X → P) (Φ : VoevodskyTrunc X) : P :=
  Φ P inferInstance f

@[simp]
lemma elimSameUniverse_mk {X : Type u} {P : Type u} [Subsingleton P]
    (f : X → P) (x : X) : elimSameUniverse f (voevodskyTruncMk x) = f x :=
  rfl

/-- `VoevodskyTrunc X` satisfies the propositional truncation universal property for target
subsingletons in the same universe $\mathcal{U}$ as $X$. -/
def propTruncSameUniverse (X : Type u) : PropTrunc.{u + 1, u, u} X where
  Carrier := VoevodskyTrunc X
  isSubsingleton := inferInstance
  toTrunc := voevodskyTruncMk
  lift := @fun _ _ f ↦ elimSameUniverse f

/-- Same-universe functoriality of `VoevodskyTrunc`: precomposition lifts any map
$f : X \to Y$ between types in the same universe $\mathcal{U}$. -/
def mapSameUniverse {X Y : Type u} (f : X → Y) : VoevodskyTrunc X → VoevodskyTrunc Y :=
  fun Φ P hP g ↦ Φ P hP (g ∘ f)

@[simp]
lemma mapSameUniverse_mk {X Y : Type u} (f : X → Y) (x : X) :
    mapSameUniverse f (voevodskyTruncMk x) = voevodskyTruncMk (f x) :=
  rfl

@[simp]
lemma mapSameUniverse_id (X : Type u) :
    mapSameUniverse (id : X → X) = id :=
  rfl

lemma mapSameUniverse_comp {X Y Z : Type u} (f : X → Y) (g : Y → Z) :
    mapSameUniverse (g ∘ f) = mapSameUniverse g ∘ mapSameUniverse f :=
  rfl

/-- In the presence of constructive propositional resizing from $\mathcal{W}$ to $\mathcal{U}$,
`VoevodskyTrunc X` acquires universal elimination into subsingletons in $\mathcal{W}$. -/
def propTruncOfResizing {X : Type u}
    (hResize : ∀ (P : Type w) [Subsingleton P], SmallType.{u, w} P) :
    PropTrunc.{u + 1, u, w} X where
  Carrier := VoevodskyTrunc X
  isSubsingleton := inferInstance
  toTrunc := voevodskyTruncMk
  lift := @fun P _ f Φ ↦
    let w := hResize P
    have : Subsingleton w.1 := w.2.subsingleton
    w.2 (Φ w.1 inferInstance (w.2.symm ∘ f))

/-- In the presence of constructive propositional resizing from $\mathcal{W}$ to
$\mathcal{U}_0$, `VoevodskyTrunc X` acquires universal elimination into subsingletons in
$\mathcal{W}$ by lifting `wRes.1 : Type 0` to `Type u` via `ULift.{u, 0}`. -/
def propTruncOfResizingZero {X : Type u}
    (hResize : ∀ (P : Type w) [Subsingleton P], SmallType.{0, w} P) :
    PropTrunc.{u + 1, u, w} X where
  Carrier := VoevodskyTrunc X
  isSubsingleton := inferInstance
  toTrunc := voevodskyTruncMk
  lift := @fun P _ f Φ ↦
    let wRes := hResize P
    let e : ULift.{u, 0} wRes.1 ≃ P := Equiv.ulift.trans wRes.2
    have : Subsingleton (ULift.{u, 0} wRes.1) := e.subsingleton
    e (Φ (ULift.{u, 0} wRes.1) inferInstance (e.symm ∘ f))

/-- If $\mathrm{Propositional\text{-}Resizing}_{\mathcal{W},\mathcal{U}_0}$ holds, then
`VoevodskyTrunc X` yields a propositional truncation eliminating into $\mathcal{W}$. -/
theorem nonempty_propTrunc_of_propositionalResizingZero {X : Type u}
    (hResize : PropositionalResizing.{0, w}) :
    Nonempty (PropTrunc.{u + 1, u, w} X) :=
  ⟨propTruncOfResizingZero fun P _ ↦
    Classical.choice ((nonempty_smallType_iff_small P).mpr (hResize P))⟩

/-- Constructive `Prop`-level universal property of `VoevodskyTrunc X` into any universe
$\mathcal{W}$ under $\mathrm{Propositional\text{-}Resizing}_{\mathcal{W},\mathcal{U}_0}$: every
$f : X \to P$ into a subsingleton $P : \mathcal{W}$ factors uniquely through
`voevodskyTruncMk`. -/
theorem exists_unique_of_propositionalResizingZero {X : Type u}
    (hResize : PropositionalResizing.{0, w}) {P : Type w} [Subsingleton P] (f : X → P) :
    ∃! g : VoevodskyTrunc X → P, ∀ x : X, g (voevodskyTruncMk x) = f x := by
  obtain ⟨wRes⟩ := (nonempty_smallType_iff_small P).mpr (hResize P)
  let e : ULift.{u, 0} wRes.1 ≃ P := Equiv.ulift.trans wRes.2
  have : Subsingleton (ULift.{u, 0} wRes.1) := e.subsingleton
  refine ⟨fun Φ ↦ e (Φ (ULift.{u, 0} wRes.1) inferInstance (e.symm ∘ f)), ?_, ?_⟩
  · intro x
    exact Subsingleton.elim _ _
  · intro g _
    funext Φ
    exact Subsingleton.elim _ _

end VoevodskyTrunc

/-- If $X : \mathcal{U}$ admits a propositional truncation in $\mathcal{U}$ with universal
elimination into $\mathcal{U}^+$, then `VoevodskyTrunc X` is constructively
$\mathcal{U}$-small. -/
def voevodskyTruncSmall_of_propTrunc {X : Type u} (T : PropTrunc.{u, u, u + 1} X) :
    SmallType.{u, u + 1} (VoevodskyTrunc X) :=
  SmallType.ofSubsingletonIff T.Carrier
    (T.lift voevodskyTruncMk)
    (fun Φ ↦ Φ T.Carrier T.isSubsingleton T.toTrunc)

/-- Using Mathlib's universe-preserving `Trunc`, `VoevodskyTrunc X` is constructively
$\mathcal{U}$-small for every $X : \mathcal{U}$. -/
def voevodskyTruncSmallType (X : Type u) : SmallType.{u, u + 1} (VoevodskyTrunc X) :=
  voevodskyTruncSmall_of_propTrunc (truncPropTrunc.{u, u + 1} X)

/-- Propositional smallness of Voevodsky's truncation: `VoevodskyTrunc X` is `Small.{u}` for
every $X : \mathcal{U}$. -/
theorem voevodskyTrunc_small (X : Type u) : Small.{u} (VoevodskyTrunc X) :=
  (nonempty_smallType_iff_small (VoevodskyTrunc X)).mp ⟨voevodskyTruncSmallType X⟩

/-! ### Section 3.2.1: Images and Surjections -/

/-- The image $\mathrm{im}(f) :\equiv \Sigma_{y : Y} \exists_{x : X} (f(x) = y)$ of a function
$f : X \to Y$ using universe-preserving propositional truncations. -/
def MapImage {X : Type u} {Y : Type v} (f : X → Y) : Type (max u v) :=
  Σ y : Y, Trunc (HoTTFiber f y)

/-- The image $\mathrm{im}_F(f) :\equiv \Sigma_{y : Y} \lVert \mathrm{fib}_f(y) \rVert_F$
parameterized by an arbitrary family of propositional truncations `T` taking values in universe
$\mathcal{W}$. -/
def MapImageF {X : Type u} {Y : Type v} (f : X → Y)
    (T : ∀ y : Y, PropTrunc.{w, u, t} (HoTTFiber f y)) : Type (max v w) :=
  Σ y : Y, (T y).Carrier

/-- Any truncation-parameterized image `MapImageF f T` whose truncations eliminate into
$\mathcal{U}$ is constructively equivalent to `MapImage f`. -/
def mapImageFEquivMapImage {X : Type u} {Y : Type v} (f : X → Y)
    (T : ∀ y : Y, PropTrunc.{w, u, u} (HoTTFiber f y)) :
    MapImageF f T ≃ MapImage f where
  toFun p := ⟨p.1, ((T p.1).equiv (truncPropTrunc.{u, w} (HoTTFiber f p.1))) p.2⟩
  invFun p := ⟨p.1, ((T p.1).equiv (truncPropTrunc.{u, w} (HoTTFiber f p.1))).symm p.2⟩
  left_inv p := by
    cases p with | mk y t =>
      exact congrArg (Sigma.mk y)
        (((T y).equiv (truncPropTrunc.{u, w} (HoTTFiber f y))).left_inv t)
  right_inv p := by
    cases p with | mk y t =>
      exact congrArg (Sigma.mk y)
        (((T y).equiv (truncPropTrunc.{u, w} (HoTTFiber f y))).right_inv t)

/-- A function $f : X \to Y$ is a HoTT surjection if every fiber $\mathrm{fib}_f(y)$ is merely
inhabited. -/
def IsHoTTSurjection {X : Type u} {Y : Type v} (f : X → Y) : Type (max u v) :=
  ∀ y : Y, Trunc (HoTTFiber f y)

/-- Truncation-parameterized surjectivity with respect to a family `T` of propositional
truncations. -/
def IsHoTTSurjectionF {X : Type u} {Y : Type v} (f : X → Y)
    (T : ∀ y : Y, PropTrunc.{w, u, t} (HoTTFiber f y)) : Type (max v w) :=
  ∀ y : Y, (T y).Carrier

/-- Propositional surjectivity (`IsHoTTSurjection f`) is a subsingleton. -/
instance instSubsingletonIsHoTTSurjection {X : Type u} {Y : Type v} (f : X → Y) :
    Subsingleton (IsHoTTSurjection f) where
  allEq _ _ := funext fun _ ↦ Subsingleton.elim _ _

/-- Truncation-parameterized surjectivity (`IsHoTTSurjectionF f T`) is a subsingleton. -/
instance instSubsingletonIsHoTTSurjectionF {X : Type u} {Y : Type v} (f : X → Y)
    (T : ∀ y : Y, PropTrunc.{w, u, t} (HoTTFiber f y)) :
    Subsingleton (IsHoTTSurjectionF f T) where
  allEq _ _ := funext fun _ ↦ Subsingleton.elim _ _

/-- Inhabitedness of `IsHoTTSurjection f` is equivalent to `Function.Surjective f`. -/
theorem nonempty_isHoTTSurjection_iff_surjective {X : Type u} {Y : Type v} (f : X → Y) :
    Nonempty (IsHoTTSurjection f) ↔ Function.Surjective f := by
  constructor
  · rintro ⟨h⟩ y
    exact Quot.inductionOn (h y) fun ⟨x, hx⟩ ↦ ⟨x, hx⟩
  · intro h
    have hFib : ∀ y : Y, Nonempty (Trunc (HoTTFiber f y)) := fun y ↦
      let ⟨x, hx⟩ := h y
      ⟨Trunc.mk ⟨x, hx⟩⟩
    exact ⟨fun y ↦ Classical.choice (hFib y)⟩

/-- The corestriction $X \to \mathrm{im}(f)$ of $f : X \to Y$, mapping $x$ to
$(f(x), \lvert (x, \mathrm{refl}) \rvert)$. -/
def corestriction {X : Type u} {Y : Type v} (f : X → Y) (x : X) : MapImage f :=
  ⟨f x, Trunc.mk ⟨x, rfl⟩⟩

/-- Corestriction into the truncation-parameterized image `MapImageF f T`. -/
def corestrictionF {X : Type u} {Y : Type v} (f : X → Y)
    (T : ∀ y : Y, PropTrunc.{w, u, t} (HoTTFiber f y)) (x : X) : MapImageF f T :=
  ⟨f x, (T (f x)).toTrunc ⟨x, rfl⟩⟩

/-- Extensionality for elements of `MapImage f`: two image elements are equal iff their
underlying values in $Y$ coincide. -/
@[ext]
lemma MapImage.ext {X : Type u} {Y : Type v} {f : X → Y} {p q : MapImage f}
    (h : p.1 = q.1) : p = q := by
  cases p
  cases q
  cases h
  exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)

/-- Extensionality for elements of `MapImageF f T`. -/
@[ext]
lemma MapImageF.ext {X : Type u} {Y : Type v} {f : X → Y}
    {T : ∀ y : Y, PropTrunc.{w, u, t} (HoTTFiber f y)} {p q : MapImageF f T}
    (h : p.1 = q.1) : p = q := by
  cases p
  cases q
  cases h
  exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)

/-- The first projection $\mathrm{fst} : \mathrm{im}(f) \to Y$ is a HoTT embedding. -/
theorem mapImage_fst_isHoTTEmbedding {X : Type u} {Y : Type v} (f : X → Y) :
    IsHoTTEmbedding (Sigma.fst : MapImage f → Y) := by
  rw [isHoTTEmbedding_iff_subsingleton_fiber]
  intro y
  refine ⟨fun ⟨_, hp⟩ ⟨_, hq⟩ ↦ ?_⟩
  apply Subtype.ext
  exact MapImage.ext (hp.trans hq.symm)

/-- The first projection $\mathrm{fst} : \mathrm{im}_F(f) \to Y$ is a HoTT embedding. -/
theorem mapImageF_fst_isHoTTEmbedding {X : Type u} {Y : Type v} (f : X → Y)
    (T : ∀ y : Y, PropTrunc.{w, u, t} (HoTTFiber f y)) :
    IsHoTTEmbedding (Sigma.fst : MapImageF f T → Y) := by
  rw [isHoTTEmbedding_iff_subsingleton_fiber]
  intro y
  refine ⟨fun ⟨_, hp⟩ ⟨_, hq⟩ ↦ ?_⟩
  apply Subtype.ext
  exact MapImageF.ext (hp.trans hq.symm)

/-- Every corestriction $X \to \mathrm{im}(f)$ is a HoTT surjection. -/
def corestriction_isHoTTSurjection {X : Type u} {Y : Type v} (f : X → Y) :
    IsHoTTSurjection (corestriction f) :=
  fun ⟨_, h⟩ ↦ truncElim (fun ⟨x, hx⟩ ↦ Trunc.mk ⟨x, MapImage.ext hx⟩) h

/-- Truncation-parameterized surjectivity of corestrictions: `corestrictionF f T` is surjective
with respect to any target family `T'` whose carrier universe matches the elimination universe of
`T`. -/
def corestrictionF_isHoTTSurjectionF {X : Type u} {Y : Type v} (f : X → Y)
    (T : ∀ y : Y, PropTrunc.{w, u, t} (HoTTFiber f y))
    (T' : ∀ p : MapImageF f T, PropTrunc.{t, u, w} (HoTTFiber (corestrictionF f T) p)) :
    IsHoTTSurjectionF (corestrictionF f T) T' :=
  fun ⟨y, h⟩ ↦
    (T y).lift (fun ⟨x, hx⟩ ↦ (T' ⟨y, h⟩).toTrunc ⟨x, MapImageF.ext hx⟩) h

/-- Truncation-parameterized surjectivity of corestrictions with an independent elimination
universe `t'` for the target truncation family `T'`. -/
def corestrictionF_isHoTTSurjectionF' {X : Type u} {Y : Type v} (f : X → Y)
    (T : ∀ y : Y, PropTrunc.{w, u, w'} (HoTTFiber f y))
    (T' : ∀ p : MapImageF f T, PropTrunc.{w', u, t'} (HoTTFiber (corestrictionF f T) p)) :
    IsHoTTSurjectionF (corestrictionF f T) T' :=
  fun ⟨y, h⟩ ↦
    (T y).lift (fun ⟨x, hx⟩ ↦ (T' ⟨y, h⟩).toTrunc ⟨x, MapImageF.ext hx⟩) h

/-- Image induction (forward direction): if $f : X \to Y$ is a HoTT surjection, then any
subsingleton-valued family $P : Y \to \mathcal{W}$ (with $\mathcal{W}$ arbitrary) that holds on
$f(x)$ for all $x : X$ holds for all $y : Y$. -/
def image_induction_of_isHoTTSurjection {X : Type u} {Y : Type v} {f : X → Y}
    (hf : IsHoTTSurjection f) (P : Y → Type w) [∀ y, Subsingleton (P y)]
    (h : ∀ x : X, P (f x)) (y : Y) : P y :=
  truncElim (fun ⟨x, hx⟩ ↦ hx ▸ h x) (hf y)

/-- `Prop`-valued specialization of image induction for a HoTT surjection. -/
theorem image_inductionProp_of_isHoTTSurjection {X : Type u} {Y : Type v} {f : X → Y}
    (hf : IsHoTTSurjection f) (P : Y → Prop) (h : ∀ x : X, P (f x)) (y : Y) : P y :=
  (image_induction_of_isHoTTSurjection hf (fun z ↦ PLift (P z)) (fun x ↦ ⟨h x⟩) y).down

/-- Truncation-parameterized image induction into an arbitrary universe $\mathcal{T}$. -/
def imageF_induction_of_isHoTTSurjectionF {X : Type u} {Y : Type v} {f : X → Y}
    {T : ∀ y : Y, PropTrunc.{w, u, t} (HoTTFiber f y)} (hf : IsHoTTSurjectionF f T)
    (P : Y → Type t) [∀ y, Subsingleton (P y)] (h : ∀ x : X, P (f x)) (y : Y) : P y :=
  (T y).lift (fun ⟨x, hx⟩ ↦ hx ▸ h x) (hf y)

/-- `Prop`-valued specialization of truncation-parameterized image induction. -/
theorem imageF_inductionProp_of_isHoTTSurjectionF {X : Type u} {Y : Type v} {f : X → Y}
    {T : ∀ y : Y, PropTrunc.{w, u, t} (HoTTFiber f y)} (hf : IsHoTTSurjectionF f T)
    (P : Y → Prop) (h : ∀ x : X, P (f x)) (y : Y) : P y :=
  (imageF_induction_of_isHoTTSurjectionF hf (fun z ↦ ULift.{t} (PLift (P z)))
    (fun x ↦ ⟨⟨h x⟩⟩) y).down.down

/-- Converse of image induction: if the image induction principle holds for the specific fiber
family $P(y) :\equiv \exists_{x : X} (f(x) = y)$, then $f$ is a HoTT surjection. -/
def isHoTTSurjection_of_image_induction {X : Type u} {Y : Type v} (f : X → Y)
    (hInd : (∀ x : X, Trunc (HoTTFiber f (f x))) → ∀ y : Y, Trunc (HoTTFiber f y)) :
    IsHoTTSurjection f :=
  hInd fun x ↦ Trunc.mk ⟨x, rfl⟩

/-! ### Section 3.2.2: Set Quotients -/

/-- A $\mathcal{V}$-valued equivalence relation on a type $X : \mathcal{U}$: a
subsingleton-valued, reflexive, symmetric, transitive binary type family
$X \to X \to \mathcal{V}$. -/
structure TypeEquivRel (X : Type u) : Type (max (v + 1) u) where
  /-- The underlying binary type family $x \approx y : \mathcal{V}$. -/
  rel : X → X → Type v
  /-- Each relation type $x \approx y$ is a subsingleton. -/
  subsingleton : ∀ x y : X, Subsingleton (rel x y)
  /-- Reflexivity: $x \approx x$. -/
  refl : ∀ x : X, rel x x
  /-- Symmetry: $(x \approx y) \to (y \approx x)$. -/
  symm : ∀ {x y : X}, rel x y → rel y x
  /-- Transitivity: $(x \approx y) \to (y \approx z) \to (x \approx z)$. -/
  trans : ∀ {x y z : X}, rel x y → rel y z → rel x z

namespace TypeEquivRel

/-- Every relation type `R.rel x y` of a `TypeEquivRel` is a subsingleton. -/
instance instSubsingletonRel {X : Type u} (R : TypeEquivRel.{v, u} X) (x y : X) :
    Subsingleton (R.rel x y) :=
  R.subsingleton x y

end TypeEquivRel

/-- The equivalence-class map $e_\approx : X \to (X \to \Omega_{\mathcal{V}})$ sending $x$ to
$y \mapsto (x \approx y)$. -/
def relClassMap {X : Type u} (R : TypeEquivRel.{v, u} X) (x : X) : X → Omega.{v} :=
  fun y ↦ Omega.ofType (R.rel x y)

/-- Voevodsky's set quotient $X / {\approx} :\equiv \mathrm{im}(e_\approx) : \mathcal{U} \sqcup
\mathcal{V}^+$ constructed without propositional resizing. -/
def SetQuotient {X : Type u} (R : TypeEquivRel.{v, u} X) : Type (max u (v + 1)) :=
  MapImage (relClassMap R)

/-- Truncation-parameterized set quotient $X /_F {\approx} :\equiv \mathrm{im}_F(e_\approx)$
living in universe $\mathcal{U} \sqcup \mathcal{V}^+ \sqcup \mathcal{W}$. -/
def SetQuotientF {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, t} (HoTTFiber (relClassMap R) c)) :
    Type (max u (v + 1) w) :=
  MapImageF (relClassMap R) T

/-- Extensionality for `SetQuotient R`: two equivalence classes are equal iff their underlying
predicates in $X \to \Omega_{\mathcal{V}}$ agree. -/
@[ext]
lemma SetQuotient.ext {X : Type u} {R : TypeEquivRel.{v, u} X} {q₁ q₂ : SetQuotient R}
    (h : q₁.1 = q₂.1) : q₁ = q₂ :=
  MapImage.ext h

/-- The first projection $\mathrm{fst} : X / {\approx} \to (X \to \Omega_{\mathcal{V}})$ is a
HoTT embedding, exhibiting $X / {\approx}$ as a subtype of the set
$X \to \Omega_{\mathcal{V}}$. -/
theorem setQuotient_fst_isHoTTEmbedding {X : Type u} (R : TypeEquivRel.{v, u} X) :
    IsHoTTEmbedding (Sigma.fst : SetQuotient R → (X → Omega.{v})) :=
  mapImage_fst_isHoTTEmbedding (relClassMap R)

/-- The set quotient $X / {\approx}$ is a set (all identity types are subsingletons). -/
theorem setQuotient_subsingleton_eq {X : Type u} (R : TypeEquivRel.{v, u} X)
    (q₁ q₂ : SetQuotient R) : Subsingleton (q₁ = q₂) :=
  inferInstance

/-- The canonical quotient projection $\eta : X \to X / {\approx}$, defined as the
corestriction of $e_\approx$. -/
def quotEta {X : Type u} (R : TypeEquivRel.{v, u} X) : X → SetQuotient R :=
  corestriction (relClassMap R)

/-- The canonical quotient projection $\eta : X \to X / {\approx}$ is a HoTT surjection. -/
def quotEta_isHoTTSurjection {X : Type u} (R : TypeEquivRel.{v, u} X) :
    IsHoTTSurjection (quotEta R) :=
  corestriction_isHoTTSurjection (relClassMap R)

/-- Set quotient induction: every subsingleton-valued family $P : X / {\approx} \to \mathcal{W}$
(with $\mathcal{W}$ arbitrary) that holds on $\eta(x)$ for every $x : X$ holds on every
$q : X / {\approx}$. -/
def setQuotient_induction {X : Type u} (R : TypeEquivRel.{v, u} X)
    (P : SetQuotient R → Type w) [∀ q, Subsingleton (P q)]
    (h : ∀ x : X, P (quotEta R x)) (q : SetQuotient R) : P q :=
  image_induction_of_isHoTTSurjection (quotEta_isHoTTSurjection R) P h q

/-- `Prop`-valued specialization of set quotient induction. -/
theorem setQuotient_inductionProp {X : Type u} (R : TypeEquivRel.{v, u} X)
    (P : SetQuotient R → Prop) (h : ∀ x : X, P (quotEta R x)) (q : SetQuotient R) : P q :=
  image_inductionProp_of_isHoTTSurjection (quotEta_isHoTTSurjection R) P h q

/-- A map $f : X \to A$ respects the equivalence relation $R$ if $x \approx y$ implies
$f(x) = f(y)$ for all $x, y : X$. -/
def RespectsEquivRel {X : Type u} {A : Type w} (R : TypeEquivRel.{v, u} X) (f : X → A) : Prop :=
  ∀ x y : X, R.rel x y → f x = f y

/-- Characterization of equality in $X / {\approx}$: $\eta(x) = \eta(y)$ if and only if
$x \approx z \iff y \approx z$ for every $z : X$. -/
lemma quotEta_eq_iff_rel_iff {X : Type u} (R : TypeEquivRel.{v, u} X) (x y : X) :
    quotEta R x = quotEta R y ↔ ∀ z : X, Nonempty (R.rel x z) ↔ Nonempty (R.rel y z) := by
  constructor
  · intro h z
    have hFun : relClassMap R x z = relClassMap R y z :=
      congrFun (congrArg Sigma.fst h) z
    simpa [relClassMap, Omega.eq_iff_holds_iff] using hFun
  · intro h
    apply MapImage.ext
    funext z
    exact Omega.ext (h z)

/-- The quotient map $\eta : X \to X / {\approx}$ respects the equivalence relation $R$. -/
theorem quotEta_respects {X : Type u} (R : TypeEquivRel.{v, u} X) :
    RespectsEquivRel R (quotEta R) := by
  intro x y hxy
  rw [quotEta_eq_iff_rel_iff]
  intro z
  exact ⟨fun ⟨hxz⟩ ↦ ⟨R.trans (R.symm hxy) hxz⟩, fun ⟨hyz⟩ ↦ ⟨R.trans hxy hyz⟩⟩

/-- Effectiveness of the set quotient $X / {\approx}$ (`Prop` form): $x \approx y$ is inhabited
iff $\eta(x) = \eta(y)$. -/
theorem quotEta_effective_iff {X : Type u} (R : TypeEquivRel.{v, u} X) (x y : X) :
    Nonempty (R.rel x y) ↔ quotEta R x = quotEta R y := by
  constructor
  · rintro ⟨hxy⟩
    exact quotEta_respects R x y hxy
  · intro h
    exact ((quotEta_eq_iff_rel_iff R x y).mp h y).mpr ⟨R.refl y⟩

/-- Effectiveness of the set quotient $X / {\approx}$ (type-level equivalence form):
$x \approx y \simeq \mathrm{PLift}(\eta(x) = \eta(y))$. -/
noncomputable def quotEta_effective_equiv {X : Type u} (R : TypeEquivRel.{v, u} X) (x y : X) :
    R.rel x y ≃ PLift (quotEta R x = quotEta R y) :=
  equivOfSubsingleton
    (fun hxy ↦ ⟨quotEta_respects R x y hxy⟩)
    (fun h ↦ ((quotEta_effective_iff R x y).mpr h.down).some)

/-- Auxiliary type family $B(x') :\equiv \Sigma_{a : A} \exists_{x : X} ((\eta(x) = x') \times
(f(x) = a))$ used in the resizing-free construction of quotient descent. -/
def SetQuotientAuxFamily {X : Type u} {A : Type w} (R : TypeEquivRel.{v, u} X)
    (f : X → A) (q : SetQuotient R) : Type (max u w) :=
  Σ a : A, MereExists fun x : X ↦ PLift (quotEta R x = q ∧ f x = a)

/-- `SetQuotientAuxFamily R f q` is a subsingleton for every $q : X / {\approx}$ whenever $f$
respects $R$ (proved constructively without `Classical.choice`). -/
theorem subsingleton_setQuotientAuxFamily {X : Type u} {A : Type w} (R : TypeEquivRel.{v, u} X)
    {f : X → A} (hf : RespectsEquivRel R f) (q : SetQuotient R) :
    Subsingleton (SetQuotientAuxFamily R f q) := by
  refine setQuotient_inductionProp R (fun q' ↦ Subsingleton (SetQuotientAuxFamily R f q')) ?_ q
  intro x
  refine ⟨fun ⟨a, p⟩ ⟨b, q'⟩ ↦ ?_⟩
  have hfa : f x = a := by
    refine Quot.inductionOn p ?_
    rintro ⟨x₁, ⟨hEta, hfx⟩⟩
    obtain ⟨hRel⟩ := (quotEta_effective_iff R x₁ x).mpr hEta
    exact (hf x₁ x hRel).symm.trans hfx
  have hfb : f x = b := by
    refine Quot.inductionOn q' ?_
    rintro ⟨x₂, ⟨hEta, hfx⟩⟩
    obtain ⟨hRel⟩ := (quotEta_effective_iff R x₂ x).mpr hEta
    exact (hf x₂ x hRel).symm.trans hfx
  have hab : a = b := hfa.symm.trans hfb
  cases hab
  exact congrArg (Sigma.mk a) (Subsingleton.elim _ _)

/-- Constructive universal descent map $\bar{f} : X / {\approx} \to A$ into any target type
$A : \mathcal{W}$ in an arbitrary universe $\mathcal{W}$. -/
def setQuotientDesc {X : Type u} {A : Type w} (R : TypeEquivRel.{v, u} X)
    (f : X → A) (hf : RespectsEquivRel R f) (q : SetQuotient R) : A :=
  have : ∀ q', Subsingleton (SetQuotientAuxFamily R f q') :=
    subsingleton_setQuotientAuxFamily R hf
  (setQuotient_induction R (SetQuotientAuxFamily R f)
    (fun x ↦ ⟨f x, MereExists.mk x ⟨⟨rfl, rfl⟩⟩⟩) q).1

/-- Computation rule $\bar{f}(\eta(x)) = f(x)$ for `setQuotientDesc`. -/
@[simp]
lemma setQuotientDesc_quotEta {X : Type u} {A : Type w} (R : TypeEquivRel.{v, u} X)
    (f : X → A) (hf : RespectsEquivRel R f) (x : X) :
    setQuotientDesc R f hf (quotEta R x) = f x := by
  have hSub : Subsingleton (SetQuotientAuxFamily R f (quotEta R x)) :=
    subsingleton_setQuotientAuxFamily R hf (quotEta R x)
  exact congrArg Sigma.fst (hSub.allEq _ ⟨f x, MereExists.mk x ⟨⟨rfl, rfl⟩⟩⟩)

/-- Universal property of the set quotient: for every set $A : \mathcal{W}$ in an arbitrary
universe $\mathcal{W}$ and every $f : X \to A$ respecting $R$, there is a unique function
$\bar{f} : X / {\approx} \to A$ such that $\bar{f} \circ \eta = f$. -/
@[instance_reducible]
def setQuotient_universal_property {X : Type u} {A : Type w} (R : TypeEquivRel.{v, u} X)
    (f : X → A) (hf : RespectsEquivRel R f) :
    Unique { g : SetQuotient R → A // ∀ x : X, g (quotEta R x) = f x } where
  default := ⟨setQuotientDesc R f hf, setQuotientDesc_quotEta R f hf⟩
  uniq g := by
    apply Subtype.ext
    funext q
    refine setQuotient_inductionProp R (fun q' ↦ g.1 q' = setQuotientDesc R f hf q') ?_ q
    intro x
    rw [g.2 x, setQuotientDesc_quotEta]

/-! #### `SetQuotientF` API for Arbitrary Truncation Universe Assignment $F$ -/

section SetQuotientFAPI

/-- Extensionality for `SetQuotientF R T`: two equivalence classes are equal iff their
underlying predicates in $X \to \Omega_{\mathcal{V}}$ agree. -/
@[ext]
lemma SetQuotientF.ext {X : Type u} {R : TypeEquivRel.{v, u} X}
    {T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, t} (HoTTFiber (relClassMap R) c)}
    {q₁ q₂ : SetQuotientF R T} (h : q₁.1 = q₂.1) : q₁ = q₂ :=
  MapImageF.ext h

/-- The first projection $\mathrm{fst} : X /_F {\approx} \to (X \to \Omega_{\mathcal{V}})$ is a
HoTT embedding, exhibiting `SetQuotientF R T` as a subtype of $X \to \Omega_{\mathcal{V}}$. -/
theorem setQuotientF_fst_isHoTTEmbedding {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, t} (HoTTFiber (relClassMap R) c)) :
    IsHoTTEmbedding (Sigma.fst : SetQuotientF R T → (X → Omega.{v})) :=
  mapImageF_fst_isHoTTEmbedding (relClassMap R) T

/-- The truncation-parameterized set quotient `SetQuotientF R T` is a set (all identity types
are subsingletons). -/
theorem setQuotientF_subsingleton_eq {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, t} (HoTTFiber (relClassMap R) c))
    (q₁ q₂ : SetQuotientF R T) : Subsingleton (q₁ = q₂) :=
  inferInstance

/-- The canonical quotient projection $\eta_F : X \to X /_F {\approx}$, defined as the
corestriction of $e_\approx$ into `SetQuotientF R T`. -/
def quotEtaF {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, t} (HoTTFiber (relClassMap R) c)) :
    X → SetQuotientF R T :=
  corestrictionF (relClassMap R) T

/-- The canonical quotient projection $\eta_F : X \to X /_F {\approx}$ is a HoTT surjection
with respect to any target truncation family `T'` whose carrier universe `w'` matches the
elimination universe of `T`, with an independent elimination universe `t'`. -/
def quotEtaF_isHoTTSurjectionF {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, w'} (HoTTFiber (relClassMap R) c))
    (T' : ∀ q : SetQuotientF R T, PropTrunc.{w', u, t'} (HoTTFiber (quotEtaF R T) q)) :
    IsHoTTSurjectionF (quotEtaF R T) T' :=
  corestrictionF_isHoTTSurjectionF' (relClassMap R) T T'

/-- Set quotient induction for `SetQuotientF R T`: any subsingleton-valued family
$P : X /_F {\approx} \to \mathcal{T}'$ in an arbitrary universe $\mathcal{T}'$ that holds on
$\eta_F(x)$ for every $x : X$ holds on every $q : X /_F {\approx}$. -/
def setQuotientF_induction {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, w'} (HoTTFiber (relClassMap R) c))
    (T' : ∀ q : SetQuotientF R T, PropTrunc.{w', u, t'} (HoTTFiber (quotEtaF R T) q))
    (P : SetQuotientF R T → Type t') [∀ q, Subsingleton (P q)]
    (h : ∀ x : X, P (quotEtaF R T x)) (q : SetQuotientF R T) : P q :=
  imageF_induction_of_isHoTTSurjectionF (quotEtaF_isHoTTSurjectionF R T T') P h q

/-- `Prop`-valued specialization of set quotient induction for `SetQuotientF R T`. -/
theorem setQuotientF_inductionProp {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, w'} (HoTTFiber (relClassMap R) c))
    (T' : ∀ q : SetQuotientF R T, PropTrunc.{w', u, t'} (HoTTFiber (quotEtaF R T) q))
    (P : SetQuotientF R T → Prop) (h : ∀ x : X, P (quotEtaF R T x))
    (q : SetQuotientF R T) : P q :=
  (setQuotientF_induction R T T' (fun z ↦ ULift.{t'} (PLift (P z)))
    (fun x ↦ ⟨⟨h x⟩⟩) q).down.down

/-- Characterization of equality in $X /_F {\approx}$: $\eta_F(x) = \eta_F(y)$ if and only if
$x \approx z \iff y \approx z$ for every $z : X$. -/
lemma quotEtaF_eq_iff_rel_iff {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, t} (HoTTFiber (relClassMap R) c))
    (x y : X) :
    quotEtaF R T x = quotEtaF R T y ↔
      ∀ z : X, Nonempty (R.rel x z) ↔ Nonempty (R.rel y z) := by
  constructor
  · intro h z
    have hFun : relClassMap R x z = relClassMap R y z :=
      congrFun (congrArg Sigma.fst h) z
    simpa [relClassMap, Omega.eq_iff_holds_iff] using hFun
  · intro h
    apply MapImageF.ext
    funext z
    exact Omega.ext (h z)

/-- The quotient map $\eta_F : X \to X /_F {\approx}$ respects the equivalence relation $R$. -/
theorem quotEtaF_respects {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, t} (HoTTFiber (relClassMap R) c)) :
    RespectsEquivRel R (quotEtaF R T) := by
  intro x y hxy
  rw [quotEtaF_eq_iff_rel_iff]
  intro z
  exact ⟨fun ⟨hxz⟩ ↦ ⟨R.trans (R.symm hxy) hxz⟩, fun ⟨hyz⟩ ↦ ⟨R.trans hxy hyz⟩⟩

/-- Effectiveness of `SetQuotientF R T` (`Prop` form): $x \approx y$ is inhabited iff
$\eta_F(x) = \eta_F(y)$. -/
theorem quotEtaF_effective_iff {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, t} (HoTTFiber (relClassMap R) c))
    (x y : X) :
    Nonempty (R.rel x y) ↔ quotEtaF R T x = quotEtaF R T y := by
  constructor
  · rintro ⟨hxy⟩
    exact quotEtaF_respects R T x y hxy
  · intro h
    exact ((quotEtaF_eq_iff_rel_iff R T x y).mp h y).mpr ⟨R.refl y⟩

/-- Effectiveness of `SetQuotientF R T` (type-level equivalence form):
$x \approx y \simeq \mathrm{PLift}(\eta_F(x) = \eta_F(y))$. -/
noncomputable def quotEtaF_effective_equiv {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, t} (HoTTFiber (relClassMap R) c))
    (x y : X) :
    R.rel x y ≃ PLift (quotEtaF R T x = quotEtaF R T y) :=
  equivOfSubsingleton
    (fun hxy ↦ ⟨quotEtaF_respects R T x y hxy⟩)
    (fun h ↦ ((quotEtaF_effective_iff R T x y).mpr h.down).some)

/-- Auxiliary type family $B_F(x') :\equiv \Sigma_{a : A} \lVert \Sigma_{x : X}
((\eta_F(x) = x') \times (f(x) = a)) \rVert_{\mathrm{aux}}$ parameterized by an auxiliary
propositional truncation family `T_aux`. -/
def SetQuotientAuxFamilyF {X : Type u} {A : Type s} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, w'} (HoTTFiber (relClassMap R) c))
    (f : X → A)
    (T_aux : ∀ (q : SetQuotientF R T) (a : A),
      PropTrunc.{w_aux, u, t_aux} (Σ x : X, PLift (quotEtaF R T x = q ∧ f x = a)))
    (q : SetQuotientF R T) : Type (max s w_aux) :=
  Σ a : A, (T_aux q a).Carrier

/-- `SetQuotientAuxFamilyF R T f T_aux q` is a subsingleton for every $q : X /_F {\approx}$
whenever $f$ respects $R$ (proved constructively without `Classical.choice`). -/
theorem subsingleton_setQuotientAuxFamilyF {X : Type u} {A : Type s}
    (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, w'} (HoTTFiber (relClassMap R) c))
    (T' : ∀ q : SetQuotientF R T, PropTrunc.{w', u, t'} (HoTTFiber (quotEtaF R T) q))
    {f : X → A} (hf : RespectsEquivRel R f)
    (T_aux : ∀ (q : SetQuotientF R T) (a : A),
      PropTrunc.{w_aux, u, t_aux} (Σ x : X, PLift (quotEtaF R T x = q ∧ f x = a)))
    (q : SetQuotientF R T) :
    Subsingleton (SetQuotientAuxFamilyF R T f T_aux q) := by
  refine setQuotientF_inductionProp R T T'
    (fun q' ↦ Subsingleton (SetQuotientAuxFamilyF R T f T_aux q')) ?_ q
  intro x
  refine ⟨fun ⟨a, p⟩ ⟨b, q'⟩ ↦ ?_⟩
  have hfa : f x = a := by
    refine (T_aux (quotEtaF R T x) a).indProp (fun _ ↦ f x = a) ?_ p
    rintro ⟨x₁, ⟨hEta, hfx⟩⟩
    obtain ⟨hRel⟩ := (quotEtaF_effective_iff R T x₁ x).mpr hEta
    exact (hf x₁ x hRel).symm.trans hfx
  have hfb : f x = b := by
    refine (T_aux (quotEtaF R T x) b).indProp (fun _ ↦ f x = b) ?_ q'
    rintro ⟨x₂, ⟨hEta, hfx⟩⟩
    obtain ⟨hRel⟩ := (quotEtaF_effective_iff R T x₂ x).mpr hEta
    exact (hf x₂ x hRel).symm.trans hfx
  have hab : a = b := hfa.symm.trans hfb
  cases hab
  exact congrArg (Sigma.mk a) (Subsingleton.elim _ _)

/-- Constructive universal descent map $\bar{f}_F : X /_F {\approx} \to A$ into any target
type $A : \mathcal{S}$ in an arbitrary universe $\mathcal{S}$. -/
def setQuotientFDesc {X : Type u} {A : Type s} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, w'} (HoTTFiber (relClassMap R) c))
    (T' : ∀ q : SetQuotientF R T,
      PropTrunc.{w', u, max s w_aux} (HoTTFiber (quotEtaF R T) q))
    (f : X → A) (hf : RespectsEquivRel R f)
    (T_aux : ∀ (q : SetQuotientF R T) (a : A),
      PropTrunc.{w_aux, u, t_aux} (Σ x : X, PLift (quotEtaF R T x = q ∧ f x = a)))
    (q : SetQuotientF R T) : A :=
  have : ∀ q', Subsingleton (SetQuotientAuxFamilyF R T f T_aux q') :=
    subsingleton_setQuotientAuxFamilyF R T T' hf T_aux
  (setQuotientF_induction R T T' (SetQuotientAuxFamilyF R T f T_aux)
    (fun x ↦ ⟨f x, (T_aux (quotEtaF R T x) (f x)).toTrunc ⟨x, ⟨rfl, rfl⟩⟩⟩) q).1

/-- Computation rule $\bar{f}_F(\eta_F(x)) = f(x)$ for `setQuotientFDesc`. -/
@[simp]
lemma setQuotientFDesc_quotEtaF {X : Type u} {A : Type s} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, w'} (HoTTFiber (relClassMap R) c))
    (T' : ∀ q : SetQuotientF R T,
      PropTrunc.{w', u, max s w_aux} (HoTTFiber (quotEtaF R T) q))
    (f : X → A) (hf : RespectsEquivRel R f)
    (T_aux : ∀ (q : SetQuotientF R T) (a : A),
      PropTrunc.{w_aux, u, t_aux} (Σ x : X, PLift (quotEtaF R T x = q ∧ f x = a)))
    (x : X) :
    setQuotientFDesc R T T' f hf T_aux (quotEtaF R T x) = f x := by
  have hSub : Subsingleton (SetQuotientAuxFamilyF R T f T_aux (quotEtaF R T x)) :=
    subsingleton_setQuotientAuxFamilyF R T T' hf T_aux (quotEtaF R T x)
  exact congrArg Sigma.fst
    (hSub.allEq _ ⟨f x, (T_aux (quotEtaF R T x) (f x)).toTrunc ⟨x, ⟨rfl, rfl⟩⟩⟩)

/-- Universal property of `SetQuotientF R T` for an arbitrary truncation universe assignment $F$:
for every set $A : \mathcal{S}$ in an arbitrary universe $\mathcal{S}$ and every $f : X \to A$
respecting $R$, there is a unique function $\bar{f}_F : X /_F {\approx} \to A$ such that
$\bar{f}_F \circ \eta_F = f$, without assuming propositional resizing. -/
@[instance_reducible]
def setQuotientF_universal_property {X : Type u} {A : Type s} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, w'} (HoTTFiber (relClassMap R) c))
    (T' : ∀ q : SetQuotientF R T,
      PropTrunc.{w', u, max s w_aux} (HoTTFiber (quotEtaF R T) q))
    (f : X → A) (hf : RespectsEquivRel R f)
    (T_aux : ∀ (q : SetQuotientF R T) (a : A),
      PropTrunc.{w_aux, u, t_aux} (Σ x : X, PLift (quotEtaF R T x = q ∧ f x = a))) :
    Unique { g : SetQuotientF R T → A // ∀ x : X, g (quotEtaF R T x) = f x } where
  default :=
    ⟨setQuotientFDesc R T T' f hf T_aux, setQuotientFDesc_quotEtaF R T T' f hf T_aux⟩
  uniq g := by
    apply Subtype.ext
    funext q
    refine setQuotientF_inductionProp R T T'
      (fun q' ↦ g.1 q' = setQuotientFDesc R T T' f hf T_aux q') ?_ q
    intro x
    rw [g.2 x, setQuotientFDesc_quotEtaF]

/-- Specialization of `setQuotientF_universal_property` to the shifted propositional truncation
$F(\mathcal{U}) = \mathcal{U}_1 \sqcup \mathcal{U}$, where the fixed quotient
`SetQuotientF R T` satisfies the universal property into any universe $\mathcal{S}$. -/
@[instance_reducible]
def setQuotientF_shifted_universal_property {X : Type u} {A : Type s}
    (R : TypeEquivRel.{v, u} X) (f : X → A) (hf : RespectsEquivRel R f) :
    let T := fun c ↦ shiftedTruncPropTrunc.{u, max 1 u} (HoTTFiber (relClassMap R) c)
    Unique { g : SetQuotientF R T → A // ∀ x : X, g (quotEtaF R T x) = f x } :=
  let T := fun c ↦ shiftedTruncPropTrunc.{u, max 1 u} (HoTTFiber (relClassMap R) c)
  setQuotientF_universal_property R T
    (fun q ↦ shiftedTruncPropTrunc.{u, max s (max 1 u)} (HoTTFiber (quotEtaF R T) q))
    f hf
    (fun q a ↦ shiftedTruncPropTrunc.{u, 0} (Σ x : X, PLift (quotEtaF R T x = q ∧ f x = a)))

end SetQuotientFAPI

/-- When $P : X \to \mathcal{V}$ is subsingleton-valued, contractibility of
$\Sigma_{x : X} P(x)$ is constructively equivalent to traditional unique existence. -/
def uniqueSigmaEquiv_of_subsingleton {X : Type u} (P : X → Type v) [∀ x, Subsingleton (P x)] :
    Unique (Σ x : X, P x) ≃ Σ x : X, P x × PLift (∀ y : X, P y → y = x) :=
  have : Subsingleton (Σ x : X, P x × PLift (∀ y : X, P y → y = x)) :=
    ⟨fun ⟨x₁, p₁, h₁⟩ ⟨x₂, p₂, h₂⟩ ↦ by
      have hEq : x₁ = x₂ := h₂.down x₁ p₁
      cases hEq
      have hp : p₁ = p₂ := Subsingleton.elim p₁ p₂
      cases hp
      have hh : h₁ = h₂ := Subsingleton.elim h₁ h₂
      cases hh
      rfl⟩
  equivOfSubsingleton
    (fun u ↦ ⟨u.default.1, u.default.2, ⟨fun y py ↦ congrArg Sigma.fst (u.uniq ⟨y, py⟩)⟩⟩)
    (fun ⟨x, px, hUniq⟩ ↦
      { default := ⟨x, px⟩
        uniq := fun ⟨y, py⟩ ↦ by
          have hyx : y = x := hUniq.down y py
          cases hyx
          exact congrArg (Sigma.mk _) (Subsingleton.elim _ _) })

/-- For a subsingleton-valued family $P : X \to \mathcal{V}$, contractibility of
$\Sigma_{x : X} P(x)$ is equivalent to traditional unique existence. -/
theorem unique_sigma_iff_existsUnique_of_subsingleton {X : Type u} (P : X → Type v)
    [∀ x, Subsingleton (P x)] :
    Nonempty (Unique (Σ x : X, P x)) ↔ ∃! x : X, Nonempty (P x) := by
  constructor
  · rintro ⟨u⟩
    refine ⟨u.default.1, ⟨u.default.2⟩, fun y ⟨py⟩ ↦ ?_⟩
    exact congrArg Sigma.fst (u.uniq ⟨y, py⟩)
  · rintro ⟨x, ⟨px⟩, hUniq⟩
    refine ⟨{
      default := ⟨x, px⟩
      uniq := fun ⟨y, py⟩ ↦ by
        have hyx : y = x := hUniq y ⟨py⟩
        cases hyx
        exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)
    }⟩

/-- Constructively, if $\Omega_{\mathcal{V}}$ is $\mathcal{U}$-small, then the set quotient
$X / {\approx}$ is $\mathcal{U}$-small for every $X : \mathcal{U}$ and every
$\mathcal{V}$-valued equivalence relation $R$ on $X$. -/
def setQuotientSmallType_of_omegaSmall (h : SmallType.{u, v + 1} Omega.{v})
    {X : Type u} (R : TypeEquivRel.{v, u} X) :
    SmallType.{u, max u (v + 1)} (SetQuotient R) :=
  SmallType.sigma (SmallType.arrow (SmallType.refl X) h)
    (fun c ↦ SmallType.refl (Trunc (HoTTFiber (relClassMap R) c)))

/-- $\Omega\text{-}\mathrm{Resizing}_{\mathcal{V},\mathcal{U}}$ implies that $X / {\approx}$ is
$\mathcal{U}$-small for any $X : \mathcal{U}$ and any $\mathcal{V}$-valued equivalence relation
on $X$. -/
theorem setQuotient_small_of_omegaResizing (h : OmegaResizing.{u, v})
    {X : Type u} (R : TypeEquivRel.{v, u} X) :
    Small.{u} (SetQuotient R) := by
  obtain ⟨w⟩ := (nonempty_smallType_iff_small Omega.{v}).mpr h
  exact (nonempty_smallType_iff_small (SetQuotient R)).mp
    ⟨setQuotientSmallType_of_omegaSmall w R⟩

/-- The $\mathcal{V}$-valued equivalence relation $x \approx_P y :\equiv (x = y) \vee P$ on
$\mathsf{2} : \mathcal{U}_0$ associated to a type $P : \mathcal{V}$. -/
def boolOrPropEquivRel (P : Type v) : TypeEquivRel.{v, 0} Bool where
  rel x y := MereOr (PLift (x = y)) P
  subsingleton _ _ := inferInstance
  refl _ := MereOr.inl ⟨rfl⟩
  symm h := h.elim (fun hxy ↦ MereOr.inl ⟨hxy.down.symm⟩) MereOr.inr
  trans hxy hyz :=
    hxy.elim (fun h₁ ↦ hyz.elim (fun h₂ ↦ MereOr.inl ⟨h₁.down.trans h₂.down⟩) MereOr.inr)
      MereOr.inr

/-- The set quotient $\mathsf{2} / {\approx_P}$ is a subsingleton if and only if $P$ holds. -/
theorem subsingleton_setQuotient_boolOrPropEquivRel_iff (P : Type v) :
    Subsingleton (SetQuotient (boolOrPropEquivRel P)) ↔ Nonempty P := by
  constructor
  · intro hSub
    have hEq : quotEta (boolOrPropEquivRel P) false = quotEta (boolOrPropEquivRel P) true :=
      hSub.allEq _ _
    have hRel : Nonempty (MereOr (PLift (false = true)) P) :=
      (quotEta_effective_iff (boolOrPropEquivRel P) false true).mpr hEq
    rcases MereOr.nonempty_iff.mp hRel with hft | hp
    · exact hft.elim fun h ↦ Bool.noConfusion h.down
    · exact hp
  · rintro ⟨hp⟩
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    refine setQuotient_inductionProp (boolOrPropEquivRel P) (fun q ↦ q = q₂) ?_ q₁
    intro b₁
    refine setQuotient_inductionProp (boolOrPropEquivRel P)
      (fun q ↦ quotEta (boolOrPropEquivRel P) b₁ = q) ?_ q₂
    intro b₂
    exact quotEta_respects (boolOrPropEquivRel P) b₁ b₂ (MereOr.inr hp)

/-- Constructively on `Omega.Carrier` (without `Classical.choice`), if every
$\mathcal{V}$-valued set quotient of $\mathsf{2}$ is $\mathcal{U}$-small, then `P.Carrier` is
$\mathcal{U}$-small for every $P : \Omega_{\mathcal{V}}$. -/
def smallType_omegaCarrier_of_bool_setQuotient_small
    (h : ∀ R : TypeEquivRel.{v, 0} Bool, SmallType.{u, v + 1} (SetQuotient R))
    (P : Omega.{v}) : SmallType.{u, v} P.Carrier :=
  let w := h (boolOrPropEquivRel P.Carrier)
  have : Subsingleton (∀ y₁ y₂ : w.1, PLift (y₁ = y₂)) :=
    ⟨fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
  SmallType.ofSubsingletonIff (∀ y₁ y₂ : w.1, PLift (y₁ = y₂))
    (fun hSub ↦
      have hQSub : Subsingleton (SetQuotient (boolOrPropEquivRel P.Carrier)) :=
        ⟨fun q₁ q₂ ↦ by
          have hEq := (hSub (w.2.symm q₁) (w.2.symm q₂)).down
          simpa using congrArg w.2 hEq⟩
      Omega.toCarrier ((Omega.nonempty_carrier_iff P).mp
        ((subsingleton_setQuotient_boolOrPropEquivRel_iff P.Carrier).mp hQSub)))
    (fun hp y₁ y₂ ↦
      have hQSub := (subsingleton_setQuotient_boolOrPropEquivRel_iff P.Carrier).mpr ⟨hp⟩
      ⟨w.2.injective (hQSub.allEq (w.2 y₁) (w.2 y₂))⟩)

/-- If the set quotient $\mathsf{2} / {\approx}$ is $\mathcal{U}$-small for every
$\mathcal{V}$-valued equivalence relation on $\mathsf{2}$, then
$\mathrm{Propositional\text{-}Resizing}_{\mathcal{V},\mathcal{U}}$ holds. -/
theorem propositionalResizing_of_bool_setQuotient_small
    (h : ∀ R : TypeEquivRel.{v, 0} Bool, Small.{u} (SetQuotient R)) :
    PropositionalResizing.{u, v} := by
  intro P _
  obtain ⟨w⟩ := (nonempty_smallType_iff_small _).mpr (h (boolOrPropEquivRel P))
  have : Subsingleton (∀ y₁ y₂ : w.1, PLift (y₁ = y₂)) :=
    ⟨fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
  refine (nonempty_smallType_iff_small P).mp ⟨SmallType.ofSubsingletonIff
    (∀ y₁ y₂ : w.1, PLift (y₁ = y₂)) ?_ ?_⟩
  · intro hSub
    have hQSub : Subsingleton (SetQuotient (boolOrPropEquivRel P)) :=
      ⟨fun q₁ q₂ ↦ by
        have hEq := (hSub (w.2.symm q₁) (w.2.symm q₂)).down
        simpa using congrArg w.2 hEq⟩
    exact ((subsingleton_setQuotient_boolOrPropEquivRel_iff P).mp hQSub).some
  · intro hp y₁ y₂
    have hQSub := (subsingleton_setQuotient_boolOrPropEquivRel_iff P).mpr ⟨hp⟩
    exact ⟨w.2.injective (hQSub.allEq (w.2 y₁) (w.2 y₂))⟩

end Papers.arxiv_2111_00482

end

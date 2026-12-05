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

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2111_00482.SmallTypes

/-!
# Smallness, Univalence, and Retracts (`arXiv:2111.00482v5`, Sections 2.3–2.4)

This module formalizes Sections 2.3 and 2.4 ("Smallness and Univalence" and "Small Types and
Retracts") of Tom de Jong and Martín Hötzel Escardó, *On Small Types in Univalent Foundations*
(`arXiv:2111.00482v5`):

- Universe identity systems `idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂)`, the path space
  `SmallId` between witnesses of $X\;\mathrm{is}\;\mathcal{V}\text{-}\mathrm{small}$, the
  univalent smallness quotient `SmallQuot`, and concrete instantiations on both the univalent
  equivalence identity system and Lean's non-univalent equality identity system.
- Univalence of $\mathcal{V}$ implies contractibility of `SmallId` (both the equivalence-inverse
  witness `smallId_unique_of_isUnivalentId` and the general-universe form
  `nonempty_unique_smallId_of_isUnivalentId`, as well as subsingleton-ness of `SmallQuot`), and
  contractibility of `SmallId` for every $X : \mathcal{U}$ is equivalent to univalence of
  $\mathcal{U}$.
- Sections, retractions (`Retraction`), HoTT embeddings (`IsHoTTEmbedding`), and embedded
  retracts (`EmbeddedRetract`), together with their 1-type (groupoid) counterparts on Mathlib's
  `CategoryTheory.Groupoid` where non-set 1-types exist (e.g., the delooping
  `SingleObj (Equiv.Perm Bool)`).
- Characterization of embeddings via subsingleton fibers, Shulman's theorem that if every section
  of 1-groupoids is an embedding then every 1-groupoid is a set (with a concrete non-set
  counterexample showing sections into non-sets need not be embeddings), and the fact that every
  section into a set is an embedding.
- Small maps (`SmallMap`, `IsSmallMap`), equivalence of smallness of $X$ with smallness of
  $X \to \mathsf{1}$, and equivalence between smallness of $X$ and smallness of $f : X \to Y$ when
  $Y$ is small (`smallType_of_smallMap`, `smallMap_of_smallType`,
  `isSmallMap_iff_small_of_small`).
- Theorem 2.13: every section into a $\mathcal{V}$-small type is
  $\mathcal{V}$-small and $\mathcal{V}$-small types are closed under arbitrary retracts via
  Shulman's quasi-idempotent splitting (`QuasiIdempotentSplitting`,
  `retractionEquivQuasiIdempotentSplitting`, `smallType_quasiIdempotentSplitting`,
  `smallType_of_retraction`, `smallMap_of_retraction`, `isSmallMap_of_retraction`,
  `small_of_retract`), alongside the earlier embedded-retract and set-retract results discussed in
  Remark 2.14.

## Main declarations

- `Papers.arxiv_2111_00482.SmallId`
- `Papers.arxiv_2111_00482.IsUnivalentId`
- `Papers.arxiv_2111_00482.SmallQuot`
- `Papers.arxiv_2111_00482.smallId_unique_of_isUnivalentId`
- `Papers.arxiv_2111_00482.nonempty_unique_smallId_of_isUnivalentId`
- `Papers.arxiv_2111_00482.subsingleton_smallQuot_of_isUnivalentId`
- `Papers.arxiv_2111_00482.smallId_unique_iff_isUnivalentId`
- `Papers.arxiv_2111_00482.Retraction`
- `Papers.arxiv_2111_00482.HoTTFiber`
- `Papers.arxiv_2111_00482.IsHoTTEmbedding`
- `Papers.arxiv_2111_00482.EmbeddedRetract`
- `Papers.arxiv_2111_00482.isHoTTEmbedding_iff_subsingleton_fiber`
- `Papers.arxiv_2111_00482.isSetGroupoid_of_every_section_embedding`
- `Papers.arxiv_2111_00482.isGroupoidEmbedding_of_section_of_isSetGroupoid`
- `Papers.arxiv_2111_00482.SmallMap`
- `Papers.arxiv_2111_00482.smallTypeEquivSmallMapToPUnit`
- `Papers.arxiv_2111_00482.smallType_of_smallMap`
- `Papers.arxiv_2111_00482.smallMap_of_smallType`
- `Papers.arxiv_2111_00482.isSmallMap_iff_small_of_small`
- `Papers.arxiv_2111_00482.QuasiIdempotentSplitting`
- `Papers.arxiv_2111_00482.retractionEquivQuasiIdempotentSplitting`
- `Papers.arxiv_2111_00482.smallType_quasiIdempotentSplitting`
- `Papers.arxiv_2111_00482.smallType_of_retraction`
- `Papers.arxiv_2111_00482.smallMap_of_retraction`
- `Papers.arxiv_2111_00482.isSmallMap_of_retraction`
- `Papers.arxiv_2111_00482.small_of_retract`
- `Papers.arxiv_2111_00482.smallMap_of_embeddedRetract`
- `Papers.arxiv_2111_00482.smallType_of_embeddedRetract`
- `Papers.arxiv_2111_00482.smallType_of_retract_of_set`

## Source correspondence

- Section 2.3 (Proposition 2.8, Proposition 2.9): `SmallId`, `IsUnivalentId`, `SmallQuot`,
  `smallId_unique_of_isUnivalentId`, `nonempty_unique_smallId_of_isUnivalentId`,
  `subsingleton_smallQuot_of_isUnivalentId`, `smallId_unique_iff_isUnivalentId`.
- Section 2.4 (Lemma 2.12, Theorem 2.13, Remark 2.14):
  `Retraction`, `IsSection`, `IsRetractOf`, `HoTTFiber`, `IsHoTTEmbedding`, `EmbeddedRetract`,
  `IsEmbeddedRetractOf`, `isHoTTEmbedding_iff_subsingleton_fiber`, `GroupoidRetraction`,
  `IsSetGroupoid`, `isSetGroupoid_of_every_section_embedding`,
  `isGroupoidEmbedding_of_section_of_isSetGroupoid`, `SmallMap`, `IsSmallMap`,
  `smallTypeEquivSmallMapToPUnit`, `small_iff_isSmallMap_to_punit`, `smallType_of_smallMap`,
  `hottFiber_equiv_of_smallType`, `smallMap_of_smallType`, `isSmallMap_iff_small_of_small`,
  `QuasiIdempotentSplitting`, `Retraction.quasiIdempotentRetraction`,
  `QuasiIdempotentSplitting.valZero`, `Retraction.quasiIdempotentSplittingRetraction`,
  `retractionEquivQuasiIdempotentSplitting`, `smallType_quasiIdempotentSplitting`,
  `smallType_of_retraction`, `smallMap_of_retraction`, `isSmallMap_of_retraction`,
  `small_of_retract`, `smallMap_of_embeddedRetract`, `smallType_of_embeddedRetract`,
  `smallType_of_retract_of_set`, `small_of_retract_of_set`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_00482

open CategoryTheory

universe v u w

/-! ### Section 2.3: Smallness and Univalence -/

/-- The path space between two smallness witnesses
$w_1, w_2 : \Sigma_{Y : \mathcal{V}} (Y \simeq X)$ with respect to a universe identity family
`IdV` and its canonical map `idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂)`.
Following the HoTT characterization of paths in $\Sigma_{Y : \mathcal{V}} (Y \simeq X)$, a path
from $(Y_1, e_1)$ to $(Y_2, e_2)$ is a universe path $p : \mathrm{Id}_{\mathcal{V}}(Y_1, Y_2)$
such that $\mathrm{idToEquiv}(p)$ composed with $e_2$ equals $e_1$. -/
def SmallId {IdV : Type v → Type v → Type (v + 1)}
    (idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂))
    {X : Type u} (w₁ w₂ : SmallType.{v, u} X) : Type (v + 1) :=
  { p : IdV w₁.1 w₂.1 // (idToEquiv w₁.1 w₂.1 p).trans w₂.2 = w₁.2 }

/-- A universe identity system `idToEquiv` is univalent if `idToEquiv Y₁ Y₂` is bijective
for all $Y_1, Y_2 : \mathcal{V}$. -/
def IsUnivalentId {IdV : Type v → Type v → Type (v + 1)}
    (idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂)) : Prop :=
  ∀ Y₁ Y₂ : Type v, Function.Bijective (idToEquiv Y₁ Y₂)

/-- The canonical univalent universe identity system on `Type v`, given by `Equiv` lifted to
`Type (v + 1)`. -/
def EquivId (Y₁ Y₂ : Type v) : Type (v + 1) :=
  ULift.{v + 1, v} (Y₁ ≃ Y₂)

/-- The canonical `idToEquiv` map for `EquivId` is univalent. -/
theorem isUnivalentId_equivId :
    IsUnivalentId.{v} (IdV := EquivId.{v}) (fun _ _ e ↦ e.down) :=
  fun _ _ ↦ ⟨fun _ _ h ↦ ULift.ext h, fun e ↦ ⟨⟨e⟩, rfl⟩⟩

/-- Lean's propositional equality on `Type v` is not univalent (witnessed by `Bool.not` on
`ULift.{v} Bool`). -/
theorem not_isUnivalentId_eq :
    ¬ IsUnivalentId.{v} (IdV := fun Y₁ Y₂ : Type v ↦ ULift.{v + 1} (PLift (Y₁ = Y₂)))
      (fun _ _ h ↦ Equiv.cast h.down.down) := by
  intro hUniv
  let B : Type v := ULift.{v} Bool
  let swap : B ≃ B :=
    { toFun := fun b ↦ ⟨!b.down⟩
      invFun := fun b ↦ ⟨!b.down⟩
      left_inv := fun ⟨b⟩ ↦ congrArg ULift.up (Bool.not_not b)
      right_inv := fun ⟨b⟩ ↦ congrArg ULift.up (Bool.not_not b) }
  obtain ⟨p, hp⟩ := (hUniv B B).2 swap
  have hRefl : Equiv.cast p.down.down = Equiv.refl B := by
    ext x
    rfl
  have hEq : Equiv.refl B = swap := hRefl.symm.trans hp
  have hFalse : (Equiv.refl B) ⟨false⟩ = swap ⟨false⟩ := Equiv.congr_fun hEq ⟨false⟩
  have hVal : false = true := congrArg ULift.down hFalse
  exact Bool.noConfusion hVal

/-- Smallness witnesses modulo universe identifications `SmallId idToEquiv`: in a univalent
universe this quotient is a subsingleton, whereas without univalence distinct witnesses need not
be identified. -/
def SmallQuot {IdV : Type v → Type v → Type (v + 1)}
    (idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂))
    (X : Type u) : Type (max (v + 1) u) :=
  Quot (fun w₁ w₂ : SmallType.{v, u} X ↦ Nonempty (SmallId idToEquiv w₁ w₂))

/-- Canonical map from a smallness witness to `SmallQuot`. -/
def SmallQuot.mk {IdV : Type v → Type v → Type (v + 1)}
    (idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂))
    {X : Type u} (w : SmallType.{v, u} X) : SmallQuot idToEquiv X :=
  Quot.mk _ w

/-- Inhabitedness of `SmallQuot idToEquiv X` is equivalent to `Small.{v} X`. -/
theorem nonempty_smallQuot_iff_small {IdV : Type v → Type v → Type (v + 1)}
    (idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂)) (X : Type u) :
    Nonempty (SmallQuot idToEquiv X) ↔ Small.{v} X := by
  rw [← nonempty_smallType_iff_small]
  exact ⟨fun ⟨q⟩ ↦ Quot.inductionOn q (fun w ↦ ⟨w⟩), fun ⟨w⟩ ↦ ⟨SmallQuot.mk idToEquiv w⟩⟩

/-- If `idToEquiv` is univalent (as an equivalence), then the identification space `SmallId`
between any two $\mathcal{V}$-smallness witnesses of $X : \mathcal{U}$ is contractible
(`Unique`). -/
@[instance_reducible]
def smallId_unique_of_isUnivalentId {IdV : Type v → Type v → Type (v + 1)}
    (idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂))
    (hUniv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ ≃ (Y₁ ≃ Y₂))
    (hCompat : ∀ Y₁ Y₂ p, hUniv Y₁ Y₂ p = idToEquiv Y₁ Y₂ p)
    {X : Type u} (w₁ w₂ : SmallType.{v, u} X) :
    Unique (SmallId idToEquiv w₁ w₂) where
  default :=
    ⟨(hUniv w₁.1 w₂.1).symm (w₁.2.trans w₂.2.symm), by
      rw [← hCompat, Equiv.apply_symm_apply]
      ext y
      simp⟩
  uniq s := by
    apply Subtype.ext
    apply (hUniv w₁.1 w₂.1).injective
    rw [hCompat, Equiv.apply_symm_apply]
    have hs := s.2
    ext y
    have h1 := Equiv.congr_fun hs y
    simpa using congrArg w₂.2.symm h1

/-- If `idToEquiv` is univalent (`IsUnivalentId`), then the identification space `SmallId`
between any two $\mathcal{V}$-smallness witnesses of $X : \mathcal{U}$ is contractible
(`Nonempty (Unique ...)`), for arbitrary universes `u, v` and without requiring an equivalence
inverse to `idToEquiv`. -/
theorem nonempty_unique_smallId_of_isUnivalentId {IdV : Type v → Type v → Type (v + 1)}
    {idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂)}
    (hUniv : IsUnivalentId.{v} idToEquiv) {X : Type u} (w₁ w₂ : SmallType.{v, u} X) :
    Nonempty (Unique (SmallId idToEquiv w₁ w₂)) := by
  have hBij := hUniv w₁.1 w₂.1
  obtain ⟨p₀, hp₀⟩ := hBij.2 (w₁.2.trans w₂.2.symm)
  refine ⟨{
    default := ⟨p₀, by
      rw [hp₀]
      ext y
      simp⟩
    uniq := fun s ↦ by
      rcases s with ⟨p, hp⟩
      apply Subtype.ext
      apply hBij.1
      rw [hp₀]
      ext y
      have h1 := Equiv.congr_fun hp y
      simpa using congrArg w₂.2.symm h1
  }⟩

/-- If `idToEquiv` is univalent (`IsUnivalentId`), then `SmallQuot idToEquiv X` is a subsingleton
for every type $X : \mathcal{U}$. -/
theorem subsingleton_smallQuot_of_isUnivalentId {IdV : Type v → Type v → Type (v + 1)}
    {idToEquiv : ∀ Y₁ Y₂ : Type v, IdV Y₁ Y₂ → (Y₁ ≃ Y₂)}
    (hUniv : IsUnivalentId idToEquiv) (X : Type u) :
    Subsingleton (SmallQuot idToEquiv X) where
  allEq q₁ q₂ := by
    refine Quot.inductionOn q₁ (fun w₁ ↦ Quot.inductionOn q₂ (fun w₂ ↦ ?_))
    obtain ⟨p, hp⟩ := (hUniv w₁.1 w₂.1).2 (w₁.2.trans w₂.2.symm)
    refine Quot.sound ⟨⟨p, ?_⟩⟩
    rw [hp]
    ext y
    simp

/-- The identification space between any two $\mathcal{U}$-smallness witnesses of $X$ is
contractible for every $X : \mathcal{U}$ if and only if the universe $\mathcal{U}$ is
univalent. -/
theorem smallId_unique_iff_isUnivalentId {IdU : Type u → Type u → Type (u + 1)}
    (idToEquiv : ∀ Y₁ Y₂ : Type u, IdU Y₁ Y₂ → (Y₁ ≃ Y₂)) :
    (∀ (X : Type u) (w₁ w₂ : SmallType.{u, u} X), Nonempty (Unique (SmallId idToEquiv w₁ w₂))) ↔
      IsUnivalentId idToEquiv := by
  constructor
  · intro h Y₁ Y₂
    constructor
    · intro p₁ p₂ hp
      obtain ⟨u⟩ := h Y₂ ⟨Y₁, idToEquiv Y₁ Y₂ p₁⟩ ⟨Y₂, Equiv.refl Y₂⟩
      let s₁ : SmallId idToEquiv ⟨Y₁, idToEquiv Y₁ Y₂ p₁⟩ ⟨Y₂, Equiv.refl Y₂⟩ :=
        ⟨p₁, Equiv.trans_refl _⟩
      let s₂ : SmallId idToEquiv ⟨Y₁, idToEquiv Y₁ Y₂ p₁⟩ ⟨Y₂, Equiv.refl Y₂⟩ :=
        ⟨p₂, (Equiv.trans_refl _).trans hp.symm⟩
      exact congrArg Subtype.val ((u.uniq s₁).trans (u.uniq s₂).symm)
    · intro e
      obtain ⟨u⟩ := h Y₂ ⟨Y₁, e⟩ ⟨Y₂, Equiv.refl Y₂⟩
      exact ⟨u.default.1, (Equiv.trans_refl _).symm.trans u.default.2⟩
  · intro hUniv X w₁ w₂
    exact nonempty_unique_smallId_of_isUnivalentId hUniv w₁ w₂

/-! ### Section 2.4: Small Types, Embeddings, and Retracts -/

/-- A section-retraction pair exhibiting $X$ as a retract of $Y$: a section $s : X \to Y$ together
with a retraction $r : Y \to X$ satisfying $r(s(x)) = x$ for all $x : X$. -/
structure Retraction (X : Type u) (Y : Type v) : Type (max u v) where
  /-- The section map $s : X \to Y$. -/
  sectionMap : X → Y
  /-- The retraction map $r : Y \to X$. -/
  retraction : Y → X
  /-- Left-inverse identity $r(s(x)) = x$. -/
  retraction_section : ∀ x : X, retraction (sectionMap x) = x

/-- A map $s : X \to Y$ is a section if it has a left inverse $r : Y \to X$. -/
def IsSection {X : Type u} {Y : Type v} (s : X → Y) : Type (max u v) :=
  { r : Y → X // ∀ x : X, r (s x) = x }

/-- $X$ is a retract of $Y$ if there is a section-retraction pair between $X$ and $Y$. -/
def IsRetractOf (X : Type u) (Y : Type v) : Prop :=
  Nonempty (Retraction X Y)

lemma Retraction.sectionMap_injective {X : Type u} {Y : Type v} (S : Retraction X Y) :
    Function.Injective S.sectionMap :=
  Function.LeftInverse.injective S.retraction_section

/-- The homotopy fiber $\mathrm{fib}_f(y) :\equiv \Sigma_{x : X} (f(x) = y)$ of $f : X \to Y$
over $y : Y$. -/
def HoTTFiber {X : Type u} {Y : Type v} (f : X → Y) (y : Y) : Type u :=
  { x : X // f x = y }

/-- A function $f : X \to Y$ is a HoTT embedding if
$\mathrm{ap}_f : (x_1 = x_2) \to (f(x_1) = f(x_2))$ is bijective for all $x_1, x_2 : X$. -/
def IsHoTTEmbedding {X : Type u} {Y : Type v} (f : X → Y) : Prop :=
  ∀ x₁ x₂ : X, Function.Bijective (fun p : x₁ = x₂ ↦ congrArg f p)

/-- A section-embedding (embedded retract): a section $s : X \to Y$ that is moreover a HoTT
embedding. -/
structure EmbeddedRetract (X : Type u) (Y : Type v) : Type (max u v)
    extends Retraction X Y where
  /-- The section map is a HoTT embedding. -/
  isEmbedding : IsHoTTEmbedding sectionMap

/-- $X$ is an embedded retract of $Y$ if there is a section-embedding from $X$ to $Y$. -/
def IsEmbeddedRetractOf (X : Type u) (Y : Type v) : Prop :=
  Nonempty (EmbeddedRetract X Y)

/-- A function $f : X \to Y$ is a HoTT embedding if and only if all of its fibers
$\mathrm{fib}_f(y)$ are subsingletons. -/
theorem isHoTTEmbedding_iff_subsingleton_fiber {X : Type u} {Y : Type v} (f : X → Y) :
    IsHoTTEmbedding f ↔ ∀ y : Y, Subsingleton (HoTTFiber f y) := by
  constructor
  · intro hf y
    refine ⟨fun ⟨x₁, p₁⟩ ⟨x₂, p₂⟩ ↦ ?_⟩
    obtain ⟨q, _⟩ := (hf x₁ x₂).2 (p₁.trans p₂.symm)
    cases q
    exact rfl
  · intro hFib x₁ x₂
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun p ↦ ?_⟩
    have hEq : (⟨x₁, p⟩ : HoTTFiber f (f x₂)) = ⟨x₂, rfl⟩ :=
      (hFib (f x₂)).allEq ⟨x₁, p⟩ ⟨x₂, rfl⟩
    exact ⟨congrArg Subtype.val hEq, Subsingleton.elim _ _⟩

/-- Every section into a Lean type (which is a set) is a HoTT embedding. -/
theorem isHoTTEmbedding_of_retraction {X : Type u} {Y : Type v} (S : Retraction X Y) :
    IsHoTTEmbedding S.sectionMap := by
  rw [isHoTTEmbedding_iff_subsingleton_fiber]
  intro y
  refine ⟨fun ⟨x₁, p₁⟩ ⟨x₂, p₂⟩ ↦ ?_⟩
  have hx : x₁ = x₂ :=
    (S.retraction_section x₁).symm.trans
      ((congrArg S.retraction (p₁.trans p₂.symm)).trans (S.retraction_section x₂))
  cases hx
  exact rfl

/-- Promote any `Retraction X Y` to an `EmbeddedRetract X Y` (since every Lean type is a set). -/
def Retraction.toEmbeddedRetract {X : Type u} {Y : Type v} (S : Retraction X Y) :
    EmbeddedRetract X Y :=
  ⟨S, isHoTTEmbedding_of_retraction S⟩

/-! #### 1-Types (Groupoids): Non-Trivial Characterization of Sections, Embeddings, and Sets -/

/-- A 1-groupoid `G` is a 0-type (set) if every morphism space $x \longrightarrow y$ is a
subsingleton. -/
def IsSetGroupoid (G : Type u) [Groupoid.{v} G] : Prop :=
  ∀ x y : G, Subsingleton (x ⟶ y)

/-- A section-retraction pair between 1-groupoids: functors $s : A \to B$ and $r : B \to A$ with
a natural isomorphism $s \ggg r \cong \mathrm{id}_A$. -/
structure GroupoidRetraction (A : Type u) (B : Type w) [Groupoid.{v} A] [Groupoid.{v} B] where
  /-- The section functor $s : A \to B$. -/
  sectionFunctor : A ⥤ B
  /-- The retraction functor $r : B \to A$. -/
  retractionFunctor : B ⥤ A
  /-- Homotopy witness $r \circ s \cong \mathrm{id}_A$. -/
  retraction_section : sectionFunctor ⋙ retractionFunctor ≅ 𝟭 A

/-- A functor $f : A \to B$ between 1-groupoids is an embedding if its action on morphism spaces
$(x \longrightarrow y) \to (f(x) \longrightarrow f(y))$ is bijective (fully faithful). -/
def IsGroupoidEmbedding {A : Type u} {B : Type w} [Groupoid.{v} A] [Groupoid.{v} B]
    (f : A ⥤ B) : Prop :=
  Nonempty f.FullyFaithful

@[instance_reducible]
private def discreteGroupoid (α : Type u) : Groupoid.{u} (Discrete α) where
  inv f := Discrete.eqToHom (Discrete.eq_of_hom f).symm
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- If every section of 1-groupoids in universe `u` is an embedding (fully faithful), then every
1-groupoid in universe `u` is a set (0-type), following Shulman's point-section argument via
$\mathsf{1} \to G$. -/
theorem isSetGroupoid_of_every_section_embedding
    (h : ∀ (A B : Type u) [Groupoid.{u} A] [Groupoid.{u} B] (S : GroupoidRetraction A B),
      IsGroupoidEmbedding S.sectionFunctor)
    (G : Type u) [Groupoid.{u} G] : IsSetGroupoid G := by
  intro x y
  refine ⟨fun p q ↦ ?_⟩
  let s : Discrete PUnit.{u + 1} ⥤ G := Discrete.functor (fun _ ↦ x)
  let r : G ⥤ Discrete PUnit.{u + 1} :=
    { obj := fun _ ↦ ⟨PUnit.unit⟩
      map := fun _ ↦ 𝟙 (Discrete.mk PUnit.unit) }
  let iso : s ⋙ r ≅ 𝟭 (Discrete PUnit.{u + 1}) :=
    Discrete.natIso (fun _ ↦ Iso.refl _)
  let ret : @GroupoidRetraction (Discrete PUnit.{u + 1}) G (discreteGroupoid PUnit.{u + 1}) _ :=
    @GroupoidRetraction.mk (Discrete PUnit.{u + 1}) G (discreteGroupoid PUnit.{u + 1}) _ s r iso
  obtain ⟨ff⟩ := @h (Discrete PUnit.{u + 1}) G (discreteGroupoid PUnit.{u + 1}) _ ret
  have hLoopSub : Subsingleton (x ⟶ x) :=
    (ff.homEquiv (X := Discrete.mk PUnit.unit) (Y := Discrete.mk PUnit.unit)).symm.subsingleton
  have hLoop : p ≫ Groupoid.inv q = 𝟙 x := hLoopSub.allEq _ _
  calc p = p ≫ (Groupoid.inv q ≫ q) := by simp
    _ = (p ≫ Groupoid.inv q) ≫ q := by rw [Category.assoc]
    _ = 𝟙 x ≫ q := by rw [hLoop]
    _ = q := by simp

/-- Every section functor into a set (0-type) 1-groupoid is an embedding (fully faithful). -/
theorem isGroupoidEmbedding_of_section_of_isSetGroupoid
    {A : Type u} {B : Type w} [Groupoid.{v} A] [Groupoid.{v} B]
    (S : GroupoidRetraction A B) (hB : IsSetGroupoid B) :
    IsGroupoidEmbedding S.sectionFunctor := by
  have hRetrFaith : S.sectionFunctor.Faithful := by
    have hComp : (S.sectionFunctor ⋙ S.retractionFunctor).Faithful :=
      Functor.Faithful.of_iso S.retraction_section.symm
    exact Functor.Faithful.of_comp (F := S.sectionFunctor) (G := S.retractionFunctor)
  have hA : IsSetGroupoid A := fun x y ↦
    ⟨fun p q ↦ S.sectionFunctor.map_injective ((hB _ _).allEq _ _)⟩
  refine ⟨{
    preimage := fun {x y} g ↦
      S.retraction_section.inv.app x ≫ S.retractionFunctor.map g ≫ S.retraction_section.hom.app y
    map_preimage := fun _ ↦ (hB _ _).allEq _ _
    preimage_map := fun _ ↦ (hA _ _).allEq _ _
  }⟩

/-- Concrete non-set 1-groupoid in universe `u`: the delooping $B(\mathrm{Sym}(\mathsf{2}))$ has
non-subsingleton loop space, witnessing that sections into non-sets need not be embeddings. -/
theorem not_isSetGroupoid_singleObj_permBool :
    ¬ IsSetGroupoid (SingleObj (ULift.{u} (Equiv.Perm Bool))) := by
  intro hSet
  let swap : Equiv.Perm Bool :=
    { toFun := (!·)
      invFun := (!·)
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  let g₁ : SingleObj.star (ULift.{u} (Equiv.Perm Bool)) ⟶
      SingleObj.star (ULift.{u} (Equiv.Perm Bool)) := ULift.up (1 : Equiv.Perm Bool)
  let g₂ : SingleObj.star (ULift.{u} (Equiv.Perm Bool)) ⟶
      SingleObj.star (ULift.{u} (Equiv.Perm Bool)) := ULift.up swap
  have hEq : g₁ = g₂ := (hSet _ _).allEq g₁ g₂
  have hVal : (1 : Equiv.Perm Bool) false = swap false :=
    congrArg (fun e : ULift.{u} (Equiv.Perm Bool) ↦ e.down false) hEq
  exact Bool.noConfusion hVal

/-! #### Small Maps and Closure of Small Types under Arbitrary Retracts -/

/-- A map $f : X \to Y$ is $\mathcal{V}$-small (data level) if every homotopy fiber
$\mathrm{fib}_f(y)$ is $\mathcal{V}$-small. -/
def SmallMap {X : Type u} {Y : Type w} (f : X → Y) : Type (max (v + 1) u w) :=
  ∀ y : Y, SmallType.{v, u} (HoTTFiber f y)

/-- Propositional assertion that a map $f : X \to Y$ is $\mathcal{V}$-small. -/
def IsSmallMap {X : Type u} {Y : Type w} (f : X → Y) : Prop :=
  ∀ y : Y, Small.{v} (HoTTFiber f y)

/-- Total-space equivalence $X \simeq \Sigma_{y : Y} \mathrm{fib}_f(y)$ for any map
$f : X \to Y$. -/
def sigmaHoTTFiberEquiv {X : Type u} {Y : Type w} (f : X → Y) :
    X ≃ Σ y : Y, HoTTFiber f y where
  toFun x := ⟨f x, ⟨x, rfl⟩⟩
  invFun s := s.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl

/-- A type $X$ is $\mathcal{V}$-small if and only if the unique map
$X \to \mathsf{1}_{\mathcal{U}_0}$ is $\mathcal{V}$-small (data-level equivalence). -/
def smallTypeEquivSmallMapToPUnit (X : Type u) :
    SmallType.{v, u} X ≃ SmallMap.{v, u, 0} (fun _ : X ↦ PUnit.unit) where
  toFun w _ :=
    w.ofEquiv
      { toFun := fun x ↦ ⟨x, rfl⟩
        invFun := fun s ↦ s.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, rfl⟩ ↦ rfl }
  invFun h :=
    (h PUnit.unit).ofEquiv
      { toFun := fun s ↦ s.1
        invFun := fun x ↦ ⟨x, rfl⟩
        left_inv := fun ⟨_, rfl⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  left_inv w := by
    rcases w with ⟨Y, e⟩
    rfl
  right_inv h := by
    funext u
    cases u
    dsimp
    cases h PUnit.unit
    rfl

/-- Propositional equivalence: $X$ is $\mathcal{V}$-small if and only if the unique map
$X \to \mathsf{1}_{\mathcal{U}_0}$ is $\mathcal{V}$-small. -/
theorem small_iff_isSmallMap_to_punit (X : Type u) :
    Small.{v} X ↔ IsSmallMap.{v, u, 0} (fun _ : X ↦ PUnit.unit) := by
  constructor
  · intro h u
    obtain ⟨w⟩ := (nonempty_smallType_iff_small X).mpr h
    exact (nonempty_smallType_iff_small _).mp ⟨smallTypeEquivSmallMapToPUnit X w u⟩
  · intro h
    obtain ⟨w⟩ := (nonempty_smallType_iff_small _).mpr (h PUnit.unit)
    exact (nonempty_smallType_iff_small X).mp ⟨(smallTypeEquivSmallMapToPUnit X).symm fun _ ↦ w⟩

/-- If $f : X \to Y$ is a $\mathcal{V}$-small map and the codomain $Y$ is $\mathcal{V}$-small,
then so is $X$. -/
def smallType_of_smallMap {X : Type u} {Y : Type w} {f : X → Y}
    (hf : SmallMap.{v, u, w} f) (hY : SmallType.{v, w} Y) :
    SmallType.{v, u} X :=
  (SmallType.sigma hY hf).ofEquiv (sigmaHoTTFiberEquiv f).symm

/-- For $\mathcal{V}$-small types $X$ and $Y$ witnessed by $\varphi : X' \simeq X$ and
$\psi : Y' \simeq Y$, the homotopy fiber $\mathrm{fib}_f(y)$ of any map $f : X \to Y$ is
constructively equivalent to
$\Sigma_{x' : X'} (\psi^{-1}(f(\varphi(x'))) = \psi^{-1}(y))$. -/
def hottFiber_equiv_of_smallType {X : Type u} {Y : Type w} (f : X → Y)
    (wX : SmallType.{v, u} X) (wY : SmallType.{v, w} Y) (y : Y) :
    HoTTFiber f y ≃
      Σ x' : wX.1, ULift.{v} (PLift (wY.2.symm (f (wX.2 x')) = wY.2.symm y)) where
  toFun s := ⟨wX.2.symm s.1, ⟨⟨by rw [wX.2.apply_symm_apply, s.2]⟩⟩⟩
  invFun s := ⟨wX.2 s.1, wY.2.symm.injective s.2.down.down⟩
  left_inv s := Subtype.ext (wX.2.apply_symm_apply s.1)
  right_inv := fun ⟨x', ⟨⟨h⟩⟩⟩ ↦ by
    have hSub : ∀ {a₁ a₂ : wX.1} (_ : a₁ = a₂)
        (b₁ : ULift.{v} (PLift (wY.2.symm (f (wX.2 a₁)) = wY.2.symm y)))
        (b₂ : ULift.{v} (PLift (wY.2.symm (f (wX.2 a₂)) = wY.2.symm y))),
        HEq b₁ b₂ := by
      rintro a _ rfl ⟨⟨_⟩⟩ ⟨⟨_⟩⟩
      rfl
    exact Sigma.ext (wX.2.left_inv x') (hSub (wX.2.left_inv x') _ _)

/-- If both $X$ and $Y$ are $\mathcal{V}$-small, then every map $f : X \to Y$ is constructively
$\mathcal{V}$-small. -/
def smallMap_of_smallType {X : Type u} {Y : Type w} (f : X → Y)
    (wX : SmallType.{v, u} X) (wY : SmallType.{v, w} Y) :
    SmallMap.{v, u, w} f :=
  fun y ↦
    ⟨Σ x' : wX.1, ULift.{v} (PLift (wY.2.symm (f (wX.2 x')) = wY.2.symm y)),
      (hottFiber_equiv_of_smallType f wX wY y).symm⟩

/-- If $Y$ is $\mathcal{V}$-small, then a map $f : X \to Y$ is $\mathcal{V}$-small if and only if
$X$ is $\mathcal{V}$-small. -/
theorem isSmallMap_iff_small_of_small {X : Type u} {Y : Type w} (f : X → Y)
    (hY : Small.{v} Y) :
    IsSmallMap.{v, u, w} f ↔ Small.{v} X := by
  obtain ⟨wY⟩ := (nonempty_smallType_iff_small Y).mpr hY
  constructor
  · intro hf
    have hf' : SmallMap.{v, u, w} f :=
      fun y ↦ ((nonempty_smallType_iff_small _).mpr (hf y)).some
    exact (nonempty_smallType_iff_small X).mp ⟨smallType_of_smallMap hf' wY⟩
  · intro hX y
    obtain ⟨wX⟩ := (nonempty_smallType_iff_small X).mpr hX
    exact (nonempty_smallType_iff_small _).mp ⟨smallMap_of_smallType f wX wY y⟩

/-! #### Shulman's Quasi-Idempotent Splitting and Closure under Arbitrary Retracts -/

/-- Shulman's splitting of a quasi-idempotent endomap $f : Y \to Y$, defined as
$\Sigma_{\sigma : \mathbb{N} \to Y} \Pi_{n : \mathbb{N}} (f(\sigma(n + 1)) = \sigma(n))$. -/
def QuasiIdempotentSplitting {Y : Type w} (f : Y → Y) : Type w :=
  { σ : ℕ → Y // ∀ n : ℕ, f (σ (n + 1)) = σ n }

/-- The section map $s' : A \to Y$ of Shulman's splitting, evaluating a sequence at $0$. -/
def QuasiIdempotentSplitting.valZero {Y : Type w} {f : Y → Y}
    (σ : QuasiIdempotentSplitting f) : Y :=
  σ.1 0

/-- Given a retraction pair $s : X \to Y$ and $r : Y \to X$, the map
$r' : Y \to \mathrm{QuasiIdempotentSplitting}(s \circ r)$ sending $y$ to the constant sequence
$n \mapsto s(r(y))$. -/
def Retraction.quasiIdempotentRetraction {X : Type u} {Y : Type w} (S : Retraction X Y)
    (y : Y) : QuasiIdempotentSplitting (S.sectionMap ∘ S.retraction) :=
  ⟨fun _ ↦ S.sectionMap (S.retraction y),
    fun _ ↦ congrArg S.sectionMap (S.retraction_section (S.retraction y))⟩

/-- Every sequence in Shulman's splitting of $s \circ r$ is constant and equal to
$s(r(\sigma_0))$. -/
lemma quasiIdempotentSplitting_eq_const {X : Type u} {Y : Type w} (S : Retraction X Y)
    (σ : QuasiIdempotentSplitting (S.sectionMap ∘ S.retraction)) (n : ℕ) :
    S.sectionMap (S.retraction σ.valZero) = σ.1 n := by
  have hStep : ∀ k : ℕ, σ.1 k = σ.1 (k + 1) := fun k ↦
    calc
      σ.1 k = S.sectionMap (S.retraction (σ.1 (k + 1))) := (σ.2 k).symm
      _ = S.sectionMap (S.retraction (S.sectionMap (S.retraction (σ.1 (k + 2))))) :=
        congrArg (S.sectionMap ∘ S.retraction) (σ.2 (k + 1)).symm
      _ = S.sectionMap (S.retraction (σ.1 (k + 2))) :=
        congrArg S.sectionMap (S.retraction_section (S.retraction (σ.1 (k + 2))))
      _ = σ.1 (k + 1) := σ.2 (k + 1)
  have hConst : ∀ m : ℕ, σ.1 0 = σ.1 m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact ih.trans (hStep m)
  calc
    S.sectionMap (S.retraction σ.valZero)
      = S.sectionMap (S.retraction (σ.1 1)) := congrArg (S.sectionMap ∘ S.retraction) (hStep 0)
    _ = σ.1 0 := σ.2 0
    _ = σ.1 n := hConst n

/-- Shulman's splitting exhibits `QuasiIdempotentSplitting (S.sectionMap ∘ S.retraction)` as a
retract of $Y$ via `valZero` and `quasiIdempotentRetraction`. -/
def Retraction.quasiIdempotentSplittingRetraction {X : Type u} {Y : Type w}
    (S : Retraction X Y) :
    Retraction (QuasiIdempotentSplitting (S.sectionMap ∘ S.retraction)) Y where
  sectionMap := QuasiIdempotentSplitting.valZero
  retraction := S.quasiIdempotentRetraction
  retraction_section σ := Subtype.ext (funext (quasiIdempotentSplitting_eq_const S σ))

/-- Any retraction $S$ exhibiting $X$ as a retract of $Y$ induces an equivalence between $X$ and
Shulman's quasi-idempotent splitting of $s \circ r : Y \to Y$, given by $x \mapsto r'(s(x))$ and
$a \mapsto r(s'(a))$. -/
def retractionEquivQuasiIdempotentSplitting {X : Type u} {Y : Type w} (S : Retraction X Y) :
    X ≃ QuasiIdempotentSplitting (S.sectionMap ∘ S.retraction) where
  toFun x := S.quasiIdempotentRetraction (S.sectionMap x)
  invFun a := S.retraction a.valZero
  left_inv x := by
    dsimp [Retraction.quasiIdempotentRetraction, QuasiIdempotentSplitting.valZero]
    rw [S.retraction_section, S.retraction_section]
  right_inv a := by
    apply Subtype.ext
    funext n
    dsimp [Retraction.quasiIdempotentRetraction]
    rw [S.retraction_section]
    exact quasiIdempotentSplitting_eq_const S a n

/-- If $Y$ is $\mathcal{V}$-small, then for any endomap $f : Y \to Y$, Shulman's splitting
`QuasiIdempotentSplitting f` is constructively $\mathcal{V}$-small. -/
def smallType_quasiIdempotentSplitting {Y : Type w} (f : Y → Y)
    (wY : SmallType.{v, w} Y) :
    SmallType.{v, w} (QuasiIdempotentSplitting f) :=
  let f' : wY.1 → wY.1 := fun y' ↦ wY.2.symm (f (wY.2 y'))
  ⟨QuasiIdempotentSplitting f',
    { toFun := fun σ ↦
        ⟨fun n ↦ wY.2 (σ.1 n), fun n ↦ by
          have h := congrArg wY.2 (σ.2 n)
          dsimp [f'] at h
          rwa [wY.2.apply_symm_apply] at h⟩
      invFun := fun τ ↦
        ⟨fun n ↦ wY.2.symm (τ.1 n), fun n ↦ by
          dsimp [f']
          rw [wY.2.apply_symm_apply, τ.2 n]⟩
      left_inv := fun σ ↦ Subtype.ext (funext fun n ↦ wY.2.left_inv (σ.1 n))
      right_inv := fun τ ↦ Subtype.ext (funext fun n ↦ wY.2.right_inv (τ.1 n)) }⟩

/-- If $X$ is a retract of $Y$ and $Y$ is $\mathcal{V}$-small, then $X$ is constructively
$\mathcal{V}$-small via Shulman's quasi-idempotent splitting. -/
def smallType_of_retraction {X : Type u} {Y : Type w}
    (S : Retraction X Y) (hY : SmallType.{v, w} Y) :
    SmallType.{v, u} X :=
  (smallType_quasiIdempotentSplitting (S.sectionMap ∘ S.retraction) hY).ofEquiv
    (retractionEquivQuasiIdempotentSplitting S).symm

/-- Every section into a $\mathcal{V}$-small type is constructively $\mathcal{V}$-small. -/
def smallMap_of_retraction {X : Type u} {Y : Type w}
    (S : Retraction X Y) (hY : SmallType.{v, w} Y) :
    SmallMap.{v, u, w} S.sectionMap :=
  smallMap_of_smallType S.sectionMap (smallType_of_retraction S hY) hY

/-- Propositional form: every section into a $\mathcal{V}$-small type is $\mathcal{V}$-small. -/
theorem isSmallMap_of_retraction {X : Type u} {Y : Type w}
    (S : Retraction X Y) (hY : Small.{v} Y) :
    IsSmallMap.{v, u, w} S.sectionMap := by
  obtain ⟨wY⟩ := (nonempty_smallType_iff_small Y).mpr hY
  intro y
  exact (nonempty_smallType_iff_small _).mp ⟨smallMap_of_retraction S wY y⟩

/-- Closure of `Small` under arbitrary retracts: if $X$ is a retract of $Y$ and $Y$ is
$\mathcal{V}$-small, then $X$ is $\mathcal{V}$-small. -/
theorem small_of_retract {X : Type u} {Y : Type w}
    (hRet : IsRetractOf X Y) (hY : Small.{v} Y) :
    Small.{v} X := by
  obtain ⟨S⟩ := hRet
  obtain ⟨wY⟩ := (nonempty_smallType_iff_small Y).mpr hY
  exact (nonempty_smallType_iff_small X).mp ⟨smallType_of_retraction S wY⟩

/-! #### Embedded Retracts and Retracts of Sets -/

/-- For a section-embedding $s : X \to Y$ with retraction $r : Y \to X$, the fiber
$\mathrm{fib}_s(y)$ is constructively equivalent to $s(r(y)) = y$. -/
def hottFiber_equiv_eq_of_embeddedRetract {X : Type u} {Y : Type w}
    (S : EmbeddedRetract X Y) (y : Y) :
    HoTTFiber S.sectionMap y ≃ ULift.{w} (PLift (S.sectionMap (S.retraction y) = y)) :=
  have : Subsingleton (HoTTFiber S.sectionMap y) :=
    (isHoTTEmbedding_iff_subsingleton_fiber S.sectionMap).mp S.isEmbedding y
  equivOfSubsingleton
    (fun ⟨x, hx⟩ ↦
      ⟨⟨(congrArg S.sectionMap (congrArg S.retraction hx)).symm.trans
        ((congrArg S.sectionMap (S.retraction_section x)).trans hx)⟩⟩)
    (fun h ↦ ⟨S.retraction y, h.down.down⟩)

/-- If $s : X \to Y$ is a section-embedding and $Y$ is $\mathcal{V}$-small, then $s$ is a
$\mathcal{V}$-small map regardless of the universe of $X$. -/
def smallMap_of_embeddedRetract {X : Type u} {Y : Type w}
    (S : EmbeddedRetract X Y) (hY : SmallType.{v, w} Y) :
    SmallMap.{v, u, w} S.sectionMap :=
  fun y ↦
    (hY.toLocallySmall (S.sectionMap (S.retraction y)) y).ofEquiv
      (hottFiber_equiv_eq_of_embeddedRetract S y).symm

/-- If $X$ is an embedded retract of $Y$ and $Y$ is $\mathcal{V}$-small, then so is $X$. -/
def smallType_of_embeddedRetract {X : Type u} {Y : Type w}
    (S : EmbeddedRetract X Y) (hY : SmallType.{v, w} Y) :
    SmallType.{v, u} X :=
  smallType_of_smallMap (smallMap_of_embeddedRetract S hY) hY

/-- If $X$ is a retract of a set $Y$ and $Y$ is $\mathcal{V}$-small, then so is $X$. -/
def smallType_of_retract_of_set {X : Type u} {Y : Type w}
    (S : Retraction X Y) (hY : SmallType.{v, w} Y) :
    SmallType.{v, u} X :=
  smallType_of_embeddedRetract S.toEmbeddedRetract hY

/-- Propositional closure of `Small` under retracts of sets. -/
theorem small_of_retract_of_set {X : Type u} {Y : Type w}
    (S : Retraction X Y) (hY : Small.{v} Y) :
    Small.{v} X :=
  let ⟨w⟩ := (nonempty_smallType_iff_small Y).mpr hY
  (nonempty_smallType_iff_small X).mp ⟨smallType_of_retract_of_set S w⟩

end Papers.arxiv_2111_00482

end

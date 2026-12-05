module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Coarse selectors of
   graphs", arXiv:2104.10654, https://arxiv.org/abs/2104.10654. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.Coarse.Maps
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Coarse Asymorphisms and the Hyperballean Coarse Structure

Coarse asymorphisms (`IsAsymorphism`), the large-subspace characterization of coarse equivalence,
and the hyperballean coarse space `NonemptySet X` (`exp X`) with its agreement with
`Metric.hausdorffEDist` from Igor Protasov, *Coarse selectors of graphs* (`arXiv:2104.10654`),
Section 1 (`main.tex:135-156`), formalized in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_10654.IsAsymorphism`, `Papers.arxiv_2104_10654.isAsymorphism_equiv_iff`,
  `Papers.arxiv_2104_10654.isAsymorphism_ofPseudoMetricSpace_equiv_iff`,
  `Papers.arxiv_2104_10654.isCoarselyEquivalent_iff_exists_isCoarselyDense_asymorphism`.
- `Papers.arxiv_2104_10654.NonemptySet`, `Papers.arxiv_2104_10654.expRel`,
  `Papers.arxiv_2104_10654.instCoarseSpaceNonemptySet`,
  `Papers.arxiv_2104_10654.NonemptySet.map`,
  `Papers.arxiv_2104_10654.isControlled_nonemptySet_ofPseudoMetricSpace_iff`,
  `Papers.arxiv_2104_10654.isControlled_nonemptySet_ofPseudoMetricSpace_iff_hausdorffEDist`.

## Source correspondence

- Paper: Igor Protasov, *Coarse selectors of graphs*, `arXiv:2104.10654` (`main.tex`).
- Section 1, asymorphisms and large-subspace equivalence (`main.tex:135-148`): `IsAsymorphism`,
  `isAsymorphism_equiv_iff`, `isCoarselyEquivalent_iff_exists_isCoarselyDense_asymorphism`.
- Section 1, hyperballean `exp X` (`main.tex:150-156`) & Section 2, Hausdorff metric
  (`main.tex:275-286`): `NonemptySet`, `expRel`, `instCoarseSpaceNonemptySet`,
  `isControlled_nonemptySet_ofPseudoMetricSpace_iff_hausdorffEDist`.
-/

@[expose] public section

namespace Papers.arxiv_2104_10654

open Function Set CoarseSpace
open scoped SetRel NNReal ENNReal

section Asymorphism

variable {X Y Z : Type*} [CoarseSpace X] [CoarseSpace Y] [CoarseSpace Z]

/-- `f : X → Y` is an **asymorphism** if `f` is bijective and a coarse embedding. -/
def IsAsymorphism (f : X → Y) : Prop := Function.Bijective f ∧ IsCoarseEmbedding f

theorem isAsymorphism_def (f : X → Y) :
    IsAsymorphism f ↔ Function.Bijective f ∧ IsCoarseEmbedding f := .rfl

theorem isAsymorphism_iff {f : X → Y} :
    IsAsymorphism f ↔ Function.Bijective f ∧ IsCoarseEmbedding f := .rfl

/-- Every asymorphism is bijective. -/
theorem IsAsymorphism.bijective {f : X → Y} (hf : IsAsymorphism f) : Function.Bijective f := hf.1

/-- Every asymorphism is injective. -/
theorem IsAsymorphism.injective {f : X → Y} (hf : IsAsymorphism f) : Function.Injective f := hf.1.1

/-- Every asymorphism is surjective. -/
theorem IsAsymorphism.surjective {f : X → Y} (hf : IsAsymorphism f) : Function.Surjective f :=
  hf.1.2

/-- Every asymorphism is a coarse embedding. -/
theorem IsAsymorphism.isCoarseEmbedding {f : X → Y} (hf : IsAsymorphism f) :
    IsCoarseEmbedding f := hf.2

/-- Every asymorphism is bornologous. -/
theorem IsAsymorphism.isBornologous {f : X → Y} (hf : IsAsymorphism f) : IsBornologous f :=
  hf.2.isBornologous

/-- Every asymorphism is coarsely proper. -/
theorem IsAsymorphism.isCoarselyProper {f : X → Y} (hf : IsAsymorphism f) : IsCoarselyProper f :=
  hf.2.isCoarselyProper

/-- Every asymorphism is a coarse map. -/
theorem IsAsymorphism.isCoarseMap {f : X → Y} (hf : IsAsymorphism f) : IsCoarseMap f :=
  hf.2.isCoarseMap

/-- Every asymorphism is a coarse equivalence. -/
theorem IsAsymorphism.isCoarseEquiv {f : X → Y} (hf : IsAsymorphism f) : IsCoarseEquiv f :=
  isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense.mpr
    ⟨hf.isCoarseEmbedding, hf.surjective.range_eq ▸ isCoarselyDense_univ⟩

/-- The identity map on any coarse space is an asymorphism. -/
protected theorem IsAsymorphism.id : IsAsymorphism (id : X → X) := ⟨bijective_id, .id⟩

/-- Composition of asymorphisms is an asymorphism. -/
protected theorem IsAsymorphism.comp {g : Y → Z} {f : X → Y} (hg : IsAsymorphism g)
    (hf : IsAsymorphism f) : IsAsymorphism (g ∘ f) :=
  ⟨hg.bijective.comp hf.bijective, hg.isCoarseEmbedding.comp hf.isCoarseEmbedding⟩

/-- An equivalence `e : X ≃ Y` is an asymorphism iff both `e` and `e.symm` are bornologous. -/
theorem isAsymorphism_equiv_iff {e : X ≃ Y} :
    IsAsymorphism e ↔ IsBornologous e ∧ IsBornologous e.symm := by
  refine ⟨fun he ↦ ⟨he.isBornologous, fun F hF ↦ ?_⟩,
    fun ⟨he, hsym⟩ ↦ ⟨e.bijective, he, fun F hF ↦ ?_⟩⟩
  · refine (he.isCoarseEmbedding.preimage_isControlled hF).mono ?_
    rintro _ ⟨⟨y₁, y₂⟩, hy, rfl⟩; change (e (e.symm y₁), e (e.symm y₂)) ∈ F
    simpa only [Equiv.apply_symm_apply] using hy
  · exact (hsym hF).mono fun ⟨x₁, x₂⟩ hx ↦
      ⟨(e x₁, e x₂), hx, Prod.ext (e.symm_apply_apply x₁) (e.symm_apply_apply x₂)⟩

/-- Symmetry of asymorphisms: if `e : X ≃ Y` is an asymorphism, then `e.symm` is an asymorphism. -/
theorem IsAsymorphism.symm_equiv {e : X ≃ Y} (he : IsAsymorphism e) : IsAsymorphism e.symm :=
  isAsymorphism_equiv_iff.mpr (isAsymorphism_equiv_iff.mp he).symm

/-- **Large-Subspace Characterization of Coarse Equivalence**: `X` and `Y` are coarsely equivalent
iff there exist coarsely dense subsets `S ⊆ X` and `T ⊆ Y` and an asymorphism `e : S ≃ T`. -/
theorem isCoarselyEquivalent_iff_exists_isCoarselyDense_asymorphism :
    IsCoarselyEquivalent X Y ↔
      ∃ (S : Set X) (T : Set Y) (e : S ≃ T),
        IsCoarselyDense S ∧ IsCoarselyDense T ∧ IsAsymorphism e := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨S, T, e, hS, hT, he⟩ ↦ ?_⟩
  · classical
    let T : Set Y := Set.range f
    let g : T → X := fun y ↦ Classical.choose y.2
    have hg : ∀ y : T, f (g y) = y.1 := fun y ↦ Classical.choose_spec y.2
    let S : Set X := Set.range g
    let e : S ≃ T :=
      { toFun := fun x ↦ ⟨f x.1, x.1, rfl⟩
        invFun := fun y ↦ ⟨g y, y, rfl⟩
        left_inv := fun ⟨_, y, hy⟩ ↦ Subtype.ext (by simp only [← hy, hg y])
        right_inv := fun y ↦ Subtype.ext (hg y) }
    have hS_dense : IsCoarselyDense S :=
      ⟨Prod.map f f ⁻¹' SetRel.id, hf.isCoarseEmbedding.preimage_isControlled isControlled_id,
        eq_univ_of_forall fun x ↦ ⟨g ⟨f x, x, rfl⟩, ⟨⟨f x, x, rfl⟩, rfl⟩, hg ⟨f x, x, rfl⟩⟩⟩
    have he_emb : IsCoarseEmbedding e := by
      refine isCoarseEmbedding_iff_eq_comap.mpr ?_
      change comap Subtype.val ‹CoarseSpace X› = comap e (comap Subtype.val ‹CoarseSpace Y›)
      have hcomp : (Subtype.val : T → Y) ∘ e = f ∘ (Subtype.val : S → X) := rfl
      rw [comap_comp, hcomp, ← comap_comp, ← isCoarseEmbedding_iff_eq_comap.mp hf.isCoarseEmbedding]
    exact ⟨S, T, e, hS_dense, hf.isCoarselyDense_range, e.bijective, he_emb⟩
  · exact ((isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr hS).isCoarselyEquivalent.symm.trans
      he.isCoarseEquiv.isCoarselyEquivalent).trans
      (isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr hT).isCoarselyEquivalent

end Asymorphism

section MetricAsymorphism

/-- Metric characterization of bijective asymorphisms under `CoarseSpace.ofPseudoMetricSpace`. -/
theorem isAsymorphism_ofPseudoMetricSpace_equiv_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ Y} :
    @IsAsymorphism X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) e ↔
      (∀ R ≥ 0, ∃ S ≥ 0, ∀ x x' : X, dist x x' ≤ R → dist (e x) (e x') ≤ S) ∧
        (∀ R ≥ 0, ∃ S ≥ 0, ∀ y y' : Y, dist y y' ≤ R → dist (e.symm y) (e.symm y') ≤ S) := by
  rw [@isAsymorphism_equiv_iff X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y),
    isBornologous_ofPseudoMetricSpace_iff, isBornologous_ofPseudoMetricSpace_iff]

end MetricAsymorphism

/-- The type of nonempty subsets of `X`, serving as the carrier of the hyperballean
$\mathrm{exp}\, X$ when `X` is equipped with a `CoarseSpace` structure. -/
structure NonemptySet (X : Type*) where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Proof that `carrier` is nonempty. -/
  nonempty' : carrier.Nonempty

section NonemptySetAPI

variable {X Y Z : Type*}

/-- `SetLike` instance coercing `A : NonemptySet X` to `(A : Set X) = A.carrier`. -/
instance NonemptySet.instSetLike : SetLike (NonemptySet X) X :=
  ⟨NonemptySet.carrier, fun A B h ↦ by cases A; cases B; congr⟩

@[simp] theorem NonemptySet.carrier_eq_coe (A : NonemptySet X) : A.carrier = (A : Set X) := rfl

@[simp, norm_cast] theorem NonemptySet.coe_mk (s : Set X) (hs : s.Nonempty) :
    ((⟨s, hs⟩ : NonemptySet X) : Set X) = s := rfl

@[simp, grind =] theorem NonemptySet.mem_mk {s : Set X} {hs : s.Nonempty} {x : X} :
    x ∈ (⟨s, hs⟩ : NonemptySet X) ↔ x ∈ s := .rfl

/-- Two nonempty subsets of `X` are equal iff they contain the same elements. -/
@[ext] theorem NonemptySet.ext {A B : NonemptySet X} (h : ∀ x : X, x ∈ A ↔ x ∈ B) : A = B :=
  SetLike.ext h

/-- The underlying `Set X` of any `A : NonemptySet X` is nonempty. -/
@[simp] theorem NonemptySet.nonempty (A : NonemptySet X) : (A : Set X).Nonempty := A.nonempty'

/-- The singleton `{x}` packaged as an element of `NonemptySet X`. -/
def NonemptySet.singleton (x : X) : NonemptySet X := ⟨{x}, singleton_nonempty x⟩

theorem NonemptySet.singleton_def (x : X) :
    NonemptySet.singleton x = ⟨{x}, singleton_nonempty x⟩ := rfl

@[simp, norm_cast] theorem NonemptySet.coe_singleton (x : X) :
    (NonemptySet.singleton x : Set X) = {x} := rfl

@[simp, grind =] theorem NonemptySet.mem_singleton_iff {x y : X} :
    y ∈ NonemptySet.singleton x ↔ y = x := Set.mem_singleton_iff

/-- `NonemptySet X` is inhabited whenever `X` is inhabited, witnessed by `{default}`. -/
instance NonemptySet.instInhabited [Inhabited X] : Inhabited (NonemptySet X) := ⟨.singleton default⟩

/-- The unordered pair `{x, y}` packaged as an element of `NonemptySet X`. -/
def NonemptySet.pair (x y : X) : NonemptySet X := ⟨{x, y}, insert_nonempty x {y}⟩

theorem NonemptySet.pair_def (x y : X) : NonemptySet.pair x y = ⟨{x, y}, insert_nonempty x {y}⟩ :=
  rfl

@[simp, norm_cast] theorem NonemptySet.coe_pair (x y : X) :
    (NonemptySet.pair x y : Set X) = {x, y} := rfl

@[simp, grind =] theorem NonemptySet.mem_pair_iff {a x y : X} :
    a ∈ NonemptySet.pair x y ↔ a = x ∨ a = y := by simp [NonemptySet.pair]

@[simp] theorem NonemptySet.pair_self (x : X) : NonemptySet.pair x x = .singleton x := by ext; simp

/-- Commutativity of `NonemptySet.pair`. -/
theorem NonemptySet.pair_comm (x y : X) : NonemptySet.pair x y = .pair y x := by ext; simp [or_comm]

/-- Direct-image functor `NonemptySet.map f : NonemptySet X → NonemptySet Y` (`A ↦ f '' A`). -/
def NonemptySet.map (f : X → Y) (A : NonemptySet X) : NonemptySet Y := ⟨f '' A, A.nonempty.image f⟩

theorem NonemptySet.map_def (f : X → Y) (A : NonemptySet X) :
    A.map f = ⟨f '' A, A.nonempty.image f⟩ := rfl

@[simp, norm_cast] theorem NonemptySet.coe_map (f : X → Y) (A : NonemptySet X) :
    (A.map f : Set Y) = f '' A := rfl

@[simp, grind =] theorem NonemptySet.mem_map_iff {f : X → Y} {A : NonemptySet X} {y : Y} :
    y ∈ A.map f ↔ ∃ x ∈ A, f x = y := Set.mem_image f A y

@[simp] theorem NonemptySet.map_id (A : NonemptySet X) : A.map id = A := by ext; simp

/-- Covariant composition law for `NonemptySet.map`. -/
theorem NonemptySet.map_comp (g : Y → Z) (f : X → Y) (A : NonemptySet X) :
    (A.map f).map g = A.map (g ∘ f) := by ext; simp

@[simp] theorem NonemptySet.map_singleton (f : X → Y) (x : X) :
    (NonemptySet.singleton x).map f = .singleton (f x) := by ext; simp [eq_comm]

@[simp] theorem NonemptySet.map_pair (f : X → Y) (x y : X) :
    (NonemptySet.pair x y).map f = .pair (f x) (f y) := by ext; simp [eq_comm]

/-- Equivalence `NonemptySet X ≃ NonemptySet Y` induced by an equivalence `e : X ≃ Y`. -/
def NonemptySet.equivCongr (e : X ≃ Y) : NonemptySet X ≃ NonemptySet Y :=
  ⟨NonemptySet.map e, NonemptySet.map e.symm, fun A ↦ by ext; simp, fun B ↦ by ext; simp⟩

@[simp] theorem NonemptySet.equivCongr_apply (e : X ≃ Y) (A : NonemptySet X) :
    NonemptySet.equivCongr e A = A.map e := rfl

@[simp] theorem NonemptySet.equivCongr_symm (e : X ≃ Y) :
    (NonemptySet.equivCongr e).symm = NonemptySet.equivCongr e.symm := rfl

end NonemptySetAPI

section Hyperballean

variable {X Y : Type*}

/-- Exponential relation $\mathrm{exp}\, E$ on `NonemptySet X`: `(A, B) ∈ expRel E` iff
`A ⊆ E.image B` and `B ⊆ E.image A`. -/
def expRel (E : SetRel X X) : SetRel (NonemptySet X) (NonemptySet X) :=
  { p | (p.1 : Set X) ⊆ E.image (p.2 : Set X) ∧ (p.2 : Set X) ⊆ E.image (p.1 : Set X) }

theorem expRel_def (E : SetRel X X) : expRel E =
    { p | (p.1 : Set X) ⊆ E.image (p.2 : Set X) ∧ (p.2 : Set X) ⊆ E.image (p.1 : Set X) } := rfl

@[simp, grind =] theorem mem_expRel_iff {E : SetRel X X} {p : NonemptySet X × NonemptySet X} :
    p ∈ expRel E ↔
      (p.1 : Set X) ⊆ E.image (p.2 : Set X) ∧ (p.2 : Set X) ⊆ E.image (p.1 : Set X) := .rfl

/-- Diagonal containment for `expRel`: `SetRel.id ⊆ expRel SetRel.id`. -/
theorem id_subset_expRel_id :
    (SetRel.id : SetRel (NonemptySet X) (NonemptySet X)) ⊆ expRel SetRel.id := by
  intro ⟨A, B⟩ hAB; rw [SetRel.mem_id.mp hAB, mem_expRel_iff, SetRel.image_id]
  exact ⟨Subset.rfl, Subset.rfl⟩

/-- Monotonicity of `expRel` with respect to relation inclusion. -/
@[gcongr] theorem expRel_mono {E₁ E₂ : SetRel X X} (h : E₁ ⊆ E₂) : expRel E₁ ⊆ expRel E₂ :=
  fun _ hp ↦ ⟨hp.1.trans (SetRel.image_subset_image_left h),
    hp.2.trans (SetRel.image_subset_image_left h)⟩

/-- Every exponential relation `expRel E` is symmetric (`(expRel E).inv = expRel E`). -/
@[simp] theorem expRel_inv_eq_self (E : SetRel X X) : (expRel E).inv = expRel E := by
  ext ⟨A, B⟩; exact and_comm

/-- Composition law: `expRel E₁ ○ expRel E₂ ⊆ expRel ((E₁ ○ E₂) ∪ (E₂ ○ E₁))`. -/
theorem expRel_comp_subset (E₁ E₂ : SetRel X X) :
    expRel E₁ ○ expRel E₂ ⊆ expRel ((E₁ ○ E₂) ∪ (E₂ ○ E₁)) := by
  rintro ⟨A, C⟩ ⟨B, ⟨hAB, hBA⟩, ⟨hBC, hCB⟩⟩
  refine ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · rcases hAB ha with ⟨b, hbB, hba⟩; rcases hBC hbB with ⟨c, hcC, hcb⟩
    exact ⟨c, hcC, Or.inr ⟨b, hcb, hba⟩⟩
  · rcases hCB hc with ⟨b, hbB, hbc⟩; rcases hBA hbB with ⟨a, haA, hab⟩
    exact ⟨a, haA, Or.inl ⟨b, hab, hbc⟩⟩

/-- Canonical **hyperballean** `CoarseSpace (NonemptySet X)` instance ($\mathrm{exp}\, X$). -/
instance instCoarseSpaceNonemptySet [CoarseSpace X] : CoarseSpace (NonemptySet X) :=
  ofIsControlled { U | ∃ E : SetRel X X, IsControlled E ∧ U ⊆ expRel E }
    ⟨SetRel.id, isControlled_id, id_subset_expRel_id⟩
    (fun _ _ ⟨E, hE, hU⟩ hFU ↦ ⟨E, hE, hFU.trans hU⟩)
    (fun _ _ ⟨E₁, hE₁, hU₁⟩ ⟨E₂, hE₂, hU₂⟩ ↦ ⟨E₁ ∪ E₂, hE₁.union hE₂,
      union_subset (hU₁.trans (expRel_mono subset_union_left))
        (hU₂.trans (expRel_mono subset_union_right))⟩)
    (fun _ ⟨E, hE, hU⟩ ↦ ⟨E, hE, fun _ hp ↦ (expRel_inv_eq_self E).le (hU hp)⟩)
    (fun _ _ ⟨E₁, hE₁, hU₁⟩ ⟨E₂, hE₂, hU₂⟩ ↦
      ⟨(E₁ ○ E₂) ∪ (E₂ ○ E₁), (hE₁.comp hE₂).union (hE₂.comp hE₁),
        (SetRel.comp_subset_comp hU₁ hU₂).trans (expRel_comp_subset E₁ E₂)⟩)

/-- Controlled-set characterization of the hyperballean `CoarseSpace (NonemptySet X)`. -/
theorem isControlled_nonemptySet_iff [CoarseSpace X]
    {U : SetRel (NonemptySet X) (NonemptySet X)} :
    IsControlled U ↔ ∃ E : SetRel X X, IsControlled E ∧ U ⊆ expRel E := .rfl

/-- For every controlled `E : SetRel X X`, `expRel E` is controlled in `NonemptySet X`. -/
theorem isControlled_expRel [CoarseSpace X] {E : SetRel X X} (hE : IsControlled E) :
    IsControlled (expRel E) := ⟨E, hE, Subset.rfl⟩

/-- The singleton inclusion `NonemptySet.singleton : X → NonemptySet X` is a coarse embedding. -/
theorem isCoarseEmbedding_singleton [CoarseSpace X] :
    IsCoarseEmbedding (NonemptySet.singleton : X → NonemptySet X) := by
  refine ⟨fun E hE ↦ ⟨E ∪ E.inv, hE.union hE.inv, ?_⟩, fun U ⟨E, hE, hU⟩ ↦ hE.mono ?_⟩
  · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    exact ⟨singleton_subset_iff.mpr ⟨y, rfl, Or.inr hxy⟩,
      singleton_subset_iff.mpr ⟨x, rfl, Or.inl hxy⟩⟩
  · rintro ⟨x, y⟩ hxy
    rcases (hU hxy).2 (mem_singleton y) with ⟨z, hz, hzy⟩; rwa [mem_singleton_iff.mp hz] at hzy

/-- If `f : X → Y` is bornologous, then `NonemptySet.map f` is bornologous on hyperballeans. -/
theorem isBornologous_nonemptySetMap [CoarseSpace X] [CoarseSpace Y] {f : X → Y}
    (hf : IsBornologous f) : IsBornologous (NonemptySet.map f) := by
  rintro U ⟨E, hE, hU⟩; refine ⟨Prod.map f f '' E, hf hE, ?_⟩
  rintro _ ⟨⟨A, B⟩, hp, rfl⟩; rcases hU hp with ⟨hAB, hBA⟩
  exact ⟨by rintro _ ⟨a, haA, rfl⟩; rcases hAB haA with ⟨b, hbB, hba⟩
            exact ⟨f b, mem_image_of_mem f hbB, (b, a), hba, rfl⟩,
    by rintro _ ⟨b, hbB, rfl⟩; rcases hBA hbB with ⟨a, haA, hab⟩
       exact ⟨f a, mem_image_of_mem f haA, (a, b), hab, rfl⟩⟩

/-- If `f : X → Y` is a coarse embedding, then `NonemptySet.map f` is a coarse embedding. -/
theorem isCoarseEmbedding_nonemptySetMap [CoarseSpace X] [CoarseSpace Y] {f : X → Y}
    (hf : IsCoarseEmbedding f) : IsCoarseEmbedding (NonemptySet.map f) := by
  refine ⟨isBornologous_nonemptySetMap hf.isBornologous, fun V ⟨F, hF, hV⟩ ↦
    ⟨Prod.map f f ⁻¹' F, hf.preimage_isControlled hF, fun ⟨A, B⟩ hAB ↦ ?_⟩⟩
  rcases hV hAB with ⟨hAB_im, hBA_im⟩
  exact ⟨fun a haA ↦ let ⟨_, ⟨b, hbB, rfl⟩, hba⟩ := hAB_im (mem_image_of_mem f haA); ⟨b, hbB, hba⟩,
    fun b hbB ↦ let ⟨_, ⟨a, haA, rfl⟩, hab⟩ := hBA_im (mem_image_of_mem f hbB); ⟨a, haA, hab⟩⟩

/-- If `f : X → Y` is an asymorphism, then `NonemptySet.map f` is an asymorphism. -/
theorem IsAsymorphism.nonemptySetMap [CoarseSpace X] [CoarseSpace Y] {f : X → Y}
    (hf : IsAsymorphism f) : IsAsymorphism (NonemptySet.map f) :=
  ⟨(NonemptySet.equivCongr (Equiv.ofBijective f hf.bijective)).bijective,
    isCoarseEmbedding_nonemptySetMap hf.isCoarseEmbedding⟩

/-- If `e : X ≃ Y` is an asymorphism, then `NonemptySet.equivCongr e` is an asymorphism. -/
theorem IsAsymorphism.nonemptySetEquiv [CoarseSpace X] [CoarseSpace Y] {e : X ≃ Y}
    (he : IsAsymorphism e) : IsAsymorphism (NonemptySet.equivCongr e) := he.nonemptySetMap

end Hyperballean

section HyperballeanMetric

/-- Hausdorff `PseudoEMetricSpace` structure on `NonemptySet X` induced by `Metric.hausdorffEDist`
(defined explicitly rather than as a global instance to avoid diamonds). -/
@[instance_reducible] noncomputable def NonemptySet.pseudoEMetricSpace (X : Type*)
    [PseudoEMetricSpace X] : PseudoEMetricSpace (NonemptySet X) :=
  { edist A B := Metric.hausdorffEDist (A : Set X) (B : Set X)
    edist_self _ := Metric.hausdorffEDist_self
    edist_comm _ _ := Metric.hausdorffEDist_comm
    edist_triangle _ _ _ := Metric.hausdorffEDist_triangle }

/-- On `PseudoEMetricSpace X`, the hyperballean of `ofPseudoEMetricSpace X` equals
`ofPseudoEMetricSpace` for `Metric.hausdorffEDist`. -/
theorem instCoarseSpaceNonemptySet_ofPseudoEMetricSpace_eq (X : Type*) [PseudoEMetricSpace X] :
    @instCoarseSpaceNonemptySet X (ofPseudoEMetricSpace X) =
      @ofPseudoEMetricSpace (NonemptySet X) (NonemptySet.pseudoEMetricSpace X) := by
  ext U
  rw [@isControlled_nonemptySet_iff X (ofPseudoEMetricSpace X),
    @isControlled_ofPseudoEMetricSpace_iff (NonemptySet X) (NonemptySet.pseudoEMetricSpace X)]
  refine ⟨fun ⟨E, ⟨R, hR⟩, hU⟩ ↦ ⟨R, fun ⟨A, B⟩ hp ↦ ?_⟩, fun ⟨R, hR⟩ ↦ ?_⟩
  · rcases hU hp with ⟨hAB, hBA⟩
    refine Metric.hausdorffEDist_le_of_mem_edist (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · rcases hAB ha with ⟨b, hbB, hba⟩; exact ⟨b, hbB, by rw [edist_comm]; exact hR (b, a) hba⟩
    · rcases hBA hb with ⟨a, haA, hab⟩; exact ⟨a, haA, by rw [edist_comm]; exact hR (a, b) hab⟩
  · refine ⟨{ q : X × X | edist q.1 q.2 ≤ (R + 1 : ℝ≥0) }, ⟨R + 1, fun _ hq ↦ hq⟩,
      fun ⟨A, B⟩ hp ↦ ?_⟩
    have hlt : Metric.hausdorffEDist (A : Set X) (B : Set X) < ((R + 1 : ℝ≥0) : ℝ≥0∞) :=
      (hR (A, B) hp).trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_one R))
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rcases Metric.exists_edist_lt_of_hausdorffEDist_lt ha hlt with ⟨b, hbB, hab⟩
      exact ⟨b, hbB, by change edist b a ≤ _; rw [edist_comm]; exact hab.le⟩
    · have hlt' : Metric.hausdorffEDist (B : Set X) (A : Set X) < ((R + 1 : ℝ≥0) : ℝ≥0∞) := by
        rwa [Metric.hausdorffEDist_comm]
      rcases Metric.exists_edist_lt_of_hausdorffEDist_lt hb hlt' with ⟨a, haA, hba⟩
      exact ⟨a, haA, by change edist a b ≤ _; rw [edist_comm]; exact hba.le⟩

/-- On any `PseudoMetricSpace X`, the hyperballean of `ofPseudoMetricSpace X` coincides with the
extended-metric coarse structure induced by `Metric.hausdorffEDist`. -/
theorem instCoarseSpaceNonemptySet_ofPseudoMetricSpace_eq (X : Type*) [PseudoMetricSpace X] :
    @instCoarseSpaceNonemptySet X (ofPseudoMetricSpace X) =
      @ofPseudoEMetricSpace (NonemptySet X) (NonemptySet.pseudoEMetricSpace X) := by
  rw [ofPseudoMetricSpace_eq_ofPseudoEMetricSpace,
    instCoarseSpaceNonemptySet_ofPseudoEMetricSpace_eq]

/-- Metric point-set characterization of controlled relations in the hyperballean of
`ofPseudoMetricSpace X`. -/
theorem isControlled_nonemptySet_ofPseudoMetricSpace_iff {X : Type*} [PseudoMetricSpace X]
    {U : SetRel (NonemptySet X) (NonemptySet X)} :
    @IsControlled (NonemptySet X) (@instCoarseSpaceNonemptySet X (ofPseudoMetricSpace X)) U ↔
      ∃ R ≥ 0, ∀ p ∈ U,
        (∀ a ∈ p.1, ∃ b ∈ p.2, dist a b ≤ R) ∧ (∀ b ∈ p.2, ∃ a ∈ p.1, dist a b ≤ R) := by
  rw [@isControlled_nonemptySet_iff X (ofPseudoMetricSpace X)]
  refine ⟨fun ⟨E, ⟨R, hR₀, hR⟩, hU⟩ ↦ ⟨R, hR₀, fun ⟨A, B⟩ hp ↦ ?_⟩,
    fun ⟨R, hR₀, hR⟩ ↦ ⟨{ q : X × X | dist q.1 q.2 ≤ R },
      isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun _ hq ↦ hq⟩, fun ⟨A, B⟩ hp ↦ ?_⟩⟩
  · rcases hU hp with ⟨hAB, hBA⟩
    exact ⟨fun a ha ↦ let ⟨b, hbB, hba⟩ := hAB ha
        ⟨b, hbB, by rw [dist_comm]; exact hR (b, a) hba⟩,
      fun b hb ↦ let ⟨a, haA, hab⟩ := hBA hb; ⟨a, haA, hR (a, b) hab⟩⟩
  · rcases hR (A, B) hp with ⟨hAB, hBA⟩
    exact ⟨fun a ha ↦ let ⟨b, hbB, hab⟩ := hAB a ha
        ⟨b, hbB, by change dist b a ≤ R; rw [dist_comm]; exact hab⟩,
      fun b hb ↦ let ⟨a, haA, hab⟩ := hBA b hb; ⟨a, haA, hab⟩⟩

/-- Hausdorff extended-distance characterization of controlled relations in the hyperballean of
`ofPseudoMetricSpace X` via `Metric.hausdorffEDist`. -/
theorem isControlled_nonemptySet_ofPseudoMetricSpace_iff_hausdorffEDist {X : Type*}
    [PseudoMetricSpace X] {U : SetRel (NonemptySet X) (NonemptySet X)} :
    @IsControlled (NonemptySet X) (@instCoarseSpaceNonemptySet X (ofPseudoMetricSpace X)) U ↔
      ∃ R : ℝ≥0, ∀ p ∈ U, Metric.hausdorffEDist (p.1 : Set X) (p.2 : Set X) ≤ R := by
  rw [instCoarseSpaceNonemptySet_ofPseudoMetricSpace_eq]; rfl

end HyperballeanMetric

end Papers.arxiv_2104_10654
